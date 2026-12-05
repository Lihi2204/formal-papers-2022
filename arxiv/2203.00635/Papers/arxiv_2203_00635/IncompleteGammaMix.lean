module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.GGSM

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Incomplete Gamma Distribution, GGSM Representation, and Power Moments

Complete formalization under standard Lean axioms of the incomplete gamma (`IGa`) distribution
$\mathrm{IGa}(\beta, \gamma, p, \eta)$, its normalizing constants $K^*_{\beta,\gamma,p,\eta}$ and
$K_{\beta,\gamma,p,\eta}$ and small-$(\eta - 1)$ asymptotics, its generalized gamma scale mixture
(`GGSM`) representation (Lemma 2.2), and its real-power moments from `arXiv:2203.00635v1`.
The companion simulation algorithms (`IGa1`, `IGa2`, `M0`–`M3`, `BD`) and Remark 1 are formalized
in `Papers.arxiv_2203_00635.IncompleteGammaSim`.

## Main declarations

- **Incomplete gamma function & normalizing constants**:
  `Papers.arxiv_2203_00635.regularizedGamma_eq_setIntegral_Ioo`,
  `Papers.arxiv_2203_00635.regularizedGamma_eq_cdf_gammaMeasure`,
  `Papers.arxiv_2203_00635.igaConstKStar_eq_setIntegral_Ioo`,
  `Papers.arxiv_2203_00635.igaConstKStar_pos`,
  `Papers.arxiv_2203_00635.igaConstK_pos`,
  `Papers.arxiv_2203_00635.tendsto_igaConstKStar_div`.
- **GGSM representation and moments of `IGa`**:
  `Papers.arxiv_2203_00635.integral_igaMixPDF_eq_one`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_igaMixMeasure`,
  `Papers.arxiv_2203_00635.igaPDF_eq_setIntegral_ggaPDF_mul_igaMixPDF`,
  `Papers.arxiv_2203_00635.igaPDF_eq_ggsmPDF`,
  `Papers.arxiv_2203_00635.igaMeasure_eq_ggsmMeasure`,
  `Papers.arxiv_2203_00635.isProbabilityMeasure_igaMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_igaMeasure`,
  `Papers.arxiv_2203_00635.integral_rpow_of_hasLaw_igaMeasure`.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.1 (,
  , , ,
  , L155–194) and §6 (, L1006–1014).

## Formalization notes

None in this module; see `Papers/arxiv_2203_00635/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Scaled Lower Incomplete Gamma and Normalizing Constants $K^*, K$ -/

/-- Integrability of $x^{\gamma - 1} e^{-x}$ on $(0, u)$ when $\gamma > 0$. -/
theorem integrableOn_rpow_sub_one_mul_exp_neg {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (γ - 1) * Real.exp (-x)) (Ioo 0 u) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [Ioo_eq_empty (not_lt.mpr hu)]
    exact integrableOn_empty
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mp
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 u)

/-- Integral representation $G_\gamma(u) = \Gamma(\gamma)^{-1} \int_0^u x^{\gamma - 1} e^{-x}\,dx$
for $u \ge 0$. -/
theorem regularizedGamma_eq_setIntegral_Ioo (γ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.regularizedGamma γ u =
      (Real.Gamma γ)⁻¹ * ∫ x in Ioo 0 u, x ^ (γ - 1) * Real.exp (-x) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu,
    intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo, div_eq_inv_mul]

/-- For $\gamma > 0$, `TauCeti.regularizedGamma γ` coincides with the cumulative distribution
function of $\mathrm{Ga}(\gamma, 1)$. -/
theorem regularizedGamma_eq_cdf_gammaMeasure {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    TauCeti.regularizedGamma γ u =
      ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure γ 1) u := by
  have _ : IsProbabilityMeasure (ggaMeasure γ 1 1) :=
    isProbabilityMeasure_ggaMeasure hγ one_pos one_pos
  have hint := TauCeti.Probability.integrable_of_eq_withDensity (ggaMeasure_eq_withDensity γ 1 1)
    (measurable_ggaPDF γ 1 1).aemeasurable (ae_of_all _ (ggaPDF_nonneg γ 1 1))
  rw [← ggaMeasure_one_eq_gammaMeasure hγ one_pos, cdf_eq_real, ggaMeasure_eq_withDensity,
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ (ggaPDF_nonneg γ 1 1))
      measurableSet_Iic hint.integrableOn.aemeasurable]
  rcases le_or_gt u 0 with hu | hu
  · rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right γ hu,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ggaPDF_of_nonpos ((mem_Iic.mp hx).trans hu)]
  · rw [regularizedGamma_eq_setIntegral_Ioo γ hu.le, ← Iic_union_Ioc_eq_Iic hu.le,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ggaPDF_of_nonpos (mem_Iic.mp hx),
      zero_add, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [ggaPDF_of_pos hγ one_pos one_pos hx.1, div_one, Real.one_rpow, Real.rpow_one, mul_one]
    ring

private theorem image_inv_Ioo_one {η : ℝ} (hη : 1 < η) :
    (fun y : ℝ ↦ y⁻¹) '' Ioo (1 : ℝ) η = Ioo (1 / η) 1 := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  ext x
  simp only [mem_image, mem_Ioo, one_div]
  constructor
  · rintro ⟨y, ⟨hy1, hyη⟩, rfl⟩
    exact ⟨inv_strictAnti₀ (zero_lt_one.trans hy1) hyη, inv_lt_one_of_one_lt₀ hy1⟩
  · rintro ⟨hx1, hx2⟩
    have hx0 : 0 < x := (inv_pos.mpr hη0).trans hx1
    refine ⟨x⁻¹, ⟨(one_lt_inv₀ hx0).mpr hx2, ?_⟩, inv_inv x⟩
    have h := inv_strictAnti₀ (inv_pos.mpr hη0) hx1
    rwa [inv_inv] at h

/-- Change-of-variables representation
$K^*_{\beta,\gamma,p,\eta} = \int_1^\eta (x - 1)^{\gamma - 1} x^{\beta / p - \gamma}\,dx$
for $\eta > 1$. -/
theorem igaConstKStar_eq_setIntegral_Ioo (β γ p : ℝ) {η : ℝ} (hη : 1 < η) :
    igaConstKStar β γ p η =
      ∫ x in Ioo (1 : ℝ) η, (x - 1) ^ (γ - 1) * x ^ (β / p - γ) := by
  rw [igaConstKStar_def, ← image_inv_Ioo_one hη]
  have hderiv : ∀ x ∈ Ioo (1 : ℝ) η,
      HasDerivWithinAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) (Ioo 1 η) x :=
    fun x hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx.1).ne').hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ ↦ y⁻¹) (Ioo (1 : ℝ) η) := fun _ _ _ _ h ↦ inv_inj.mp h
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x := zero_lt_one.trans hx.1
  have hx1 : 0 < x - 1 := sub_pos.mpr hx.1
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_pow]
  have hsub : 1 - x⁻¹ = (x - 1) / x := by field_simp [hx0.ne']
  have hpow1 : ((x - 1) / x) ^ (γ - 1) = (x - 1) ^ (γ - 1) * x ^ (1 - γ) := by
    rw [Real.div_rpow hx1.le hx0.le, div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    congr 2; ring
  have hpow2 : (x⁻¹) ^ (-β / p - 1) = x ^ (β / p + 1) := by
    rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; ring
  have hpow3 : (|x| ^ 2)⁻¹ = x ^ (-2 : ℝ) := by
    rw [abs_of_pos hx0, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le]
    norm_num
  rw [hsub, hpow1, hpow2, hpow3]
  calc x ^ (-2 : ℝ) * ((x - 1) ^ (γ - 1) * x ^ (1 - γ) * x ^ (β / p + 1))
      = (x - 1) ^ (γ - 1) * (x ^ (-2 : ℝ) * x ^ (1 - γ) * x ^ (β / p + 1)) := by ring
    _ = (x - 1) ^ (γ - 1) * x ^ (β / p - γ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2; ring

private theorem setIntegral_sub_one_rpow_Ioo {γ η : ℝ} (hγ : 0 < γ) (hη : 1 ≤ η) :
    IntegrableOn (fun x : ℝ ↦ (x - 1) ^ (γ - 1)) (Ioo (1 : ℝ) η) ∧
      ∫ x in Ioo (1 : ℝ) η, (x - 1) ^ (γ - 1) = (η - 1) ^ γ / γ := by
  have hii_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 (η - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hii_x : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ (γ - 1)) volume 1 η := by
    simpa [sub_self] using hii_u.comp_sub_right 1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hη).mp hii_x, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη]
  have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (γ - 1)) 1 (a := 1)
    (b := η)
  rw [sub_self, integral_rpow (Or.inl (by linarith : -1 < γ - 1)),
    Real.zero_rpow (by linarith : γ - 1 + 1 ≠ 0), sub_zero] at hcomp
  simpa [sub_add_cancel] using hcomp

private theorem rpow_mem_Icc_min_max_of_mem_Ioo {η : ℝ} (r : ℝ) {x : ℝ} (hx : x ∈ Ioo 1 η) :
    min 1 (η ^ r) ≤ x ^ r ∧ x ^ r ≤ max 1 (η ^ r) := by
  have hη0 : 0 ≤ x := (zero_lt_one.trans hx.1).le
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨(min_le_left _ _).trans ?_, (Real.rpow_le_rpow hη0 hx.2.le hr).trans (le_max_right _ _)⟩
    simpa using Real.rpow_le_rpow zero_le_one hx.1.le hr
  · refine ⟨(min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx.1) hx.2.le hr.le),
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hx.1.le hr.le).trans ?_⟩
    rw [Real.one_rpow]; exact le_max_left _ _

/-- Integrability of $(x - 1)^{\gamma - 1} x^{\beta / p - \gamma}$ on $(1, \eta)$ for $\gamma > 0$
and $\eta > 1$. -/
theorem integrableOn_igaConstKStar_Ioo (β : ℝ) {γ : ℝ} (p : ℝ) {η : ℝ} (hγ : 0 < γ)
    (hη : 1 < η) :
    IntegrableOn (fun x : ℝ ↦ (x - 1) ^ (γ - 1) * x ^ (β / p - γ)) (Ioo (1 : ℝ) η) := by
  have hbase := (setIntegral_sub_one_rpow_Ioo hγ hη.le).1
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (x - 1) ^ (γ - 1) * x ^ (β / p - γ)) (volume.restrict (Ioo 1 η)) :=
    (by fun_prop : Measurable fun x : ℝ ↦ (x - 1) ^ (γ - 1) * x ^ (β / p - γ)).aestronglyMeasurable
  refine (hbase.mul_const (max 1 (η ^ (β / p - γ)))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1 : 0 ≤ (x - 1) ^ (γ - 1) := Real.rpow_nonneg (sub_pos.mpr hx.1).le _
  have h2 : 0 ≤ x ^ (β / p - γ) := Real.rpow_nonneg (zero_lt_one.trans hx.1).le _
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul_of_nonneg_left (rpow_mem_Icc_min_max_of_mem_Ioo _ hx).2 h1

private theorem igaConstKStar_bounds (β : ℝ) {γ : ℝ} (p : ℝ) {η : ℝ} (hγ : 0 < γ) (hη : 1 < η) :
    min 1 (η ^ (β / p - γ)) * ((η - 1) ^ γ / γ) ≤ igaConstKStar β γ p η ∧
      igaConstKStar β γ p η ≤ max 1 (η ^ (β / p - γ)) * ((η - 1) ^ γ / γ) := by
  obtain ⟨hbase_int, hbase_eq⟩ := setIntegral_sub_one_rpow_Ioo hγ hη.le
  have hint := integrableOn_igaConstKStar_Ioo β p hγ hη
  rw [igaConstKStar_eq_setIntegral_Ioo β γ p hη]
  constructor
  · calc min 1 (η ^ (β / p - γ)) * ((η - 1) ^ γ / γ)
        = ∫ x in Ioo (1 : ℝ) η, min 1 (η ^ (β / p - γ)) * (x - 1) ^ (γ - 1) := by
          rw [integral_const_mul, hbase_eq]
      _ ≤ ∫ x in Ioo (1 : ℝ) η, (x - 1) ^ (γ - 1) * x ^ (β / p - γ) := by
          refine setIntegral_mono_on (hbase_int.const_mul _) hint measurableSet_Ioo fun x hx ↦ ?_
          rw [mul_comm _ (x ^ (β / p - γ))]
          exact mul_le_mul_of_nonneg_right (rpow_mem_Icc_min_max_of_mem_Ioo _ hx).1
            (Real.rpow_nonneg (sub_pos.mpr hx.1).le _)
  · calc ∫ x in Ioo (1 : ℝ) η, (x - 1) ^ (γ - 1) * x ^ (β / p - γ)
        ≤ ∫ x in Ioo (1 : ℝ) η, max 1 (η ^ (β / p - γ)) * (x - 1) ^ (γ - 1) := by
          refine setIntegral_mono_on hint (hbase_int.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
          rw [mul_comm _ ((x - 1) ^ (γ - 1))]
          exact mul_le_mul_of_nonneg_left (rpow_mem_Icc_min_max_of_mem_Ioo _ hx).2
            (Real.rpow_nonneg (sub_pos.mpr hx.1).le _)
      _ = max 1 (η ^ (β / p - γ)) * ((η - 1) ^ γ / γ) := by
          rw [integral_const_mul, hbase_eq]

/-- Strict positivity of $K^*_{\beta,\gamma,p,\eta}$ for $\gamma > 0$ and $\eta > 1$. -/
theorem igaConstKStar_pos (β : ℝ) {γ : ℝ} (p : ℝ) {η : ℝ} (hγ : 0 < γ) (hη : 1 < η) :
    0 < igaConstKStar β γ p η := by
  have hmin : 0 < min 1 (η ^ (β / p - γ)) :=
    lt_min one_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hη) _)
  have hfac : 0 < (η - 1) ^ γ / γ := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hη) γ) hγ
  exact (mul_pos hmin hfac).trans_le (igaConstKStar_bounds β p hγ hη).1

/-- Strict positivity of $K_{\beta,\gamma,p,\eta}$ for $\gamma > 0$, $p > 0$, $\eta > 1$, and
$\beta < p\gamma$. -/
theorem igaConstK_pos {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ) :
    0 < igaConstK β γ p η := by
  have hshape : 0 < γ - β / p := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  rw [igaConstK_def]
  exact mul_pos (div_pos (Real.Gamma_pos_of_pos hshape) (mul_pos hp (Real.Gamma_pos_of_pos hγ)))
    (igaConstKStar_pos β p hγ hη)

/-- Right-limit asymptotics $K^*_{\beta,\gamma,p,\eta} / ((\eta - 1)^\gamma / \gamma) \to 1$ as
$\eta \downarrow 1$ for $\gamma > 0$. -/
theorem tendsto_igaConstKStar_div (β : ℝ) {γ : ℝ} (p : ℝ) (hγ : 0 < γ) :
    Tendsto (fun η ↦ igaConstKStar β γ p η / ((η - 1) ^ γ / γ)) (𝓝[>] 1) (𝓝 1) := by
  set r := β / p - γ
  have hrpow : Tendsto (fun η : ℝ ↦ η ^ r) (𝓝[>] 1) (𝓝 1) := by
    have hcont : ContinuousAt (fun η : ℝ ↦ η ^ r) 1 :=
      Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlow : Tendsto (fun η : ℝ ↦ min (1 : ℝ) (η ^ r)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hrpow
  have hhigh : Tendsto (fun η : ℝ ↦ max (1 : ℝ) (η ^ r)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hrpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have hfac : 0 < (η - 1) ^ γ / γ := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hη) γ) hγ
    exact (le_div_iff₀ hfac).mpr (igaConstKStar_bounds β p hγ hη).1
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have hfac : 0 < (η - 1) ^ γ / γ := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hη) γ) hγ
    exact (div_le_iff₀ hfac).mpr (igaConstKStar_bounds β p hγ hη).2

/-! ### Section 2: GGSM Representation and Moments of the `IGa` Distribution -/

/-- Pointwise nonnegativity of `igaMixPDF`. -/
theorem igaMixPDF_nonneg (β γ p η θ : ℝ) : 0 ≤ igaMixPDF β γ p η θ := by
  rw [igaMixPDF_apply]; split_ifs with h
  · obtain ⟨hγ, hp, hη, _, hθ1, _⟩ := h
    have hθ0 : 0 < θ := zero_lt_one.trans hθ1
    have hθp1 : 0 < θ ^ p - 1 := sub_pos.mpr (by simpa using Real.rpow_lt_rpow zero_le_one hθ1 hp)
    exact mul_nonneg
      (mul_nonneg (div_nonneg hp.le (igaConstKStar_pos β p hγ hη).le) (Real.rpow_nonneg hθp1.le _))
      (Real.rpow_nonneg hθ0.le _)
  · exact le_rfl

/-- Measurability of `igaMixPDF β γ p η`. -/
theorem measurable_igaMixPDF (β γ p η : ℝ) : Measurable (igaMixPDF β γ p η) := by
  rw [igaMixPDF_def]
  by_cases h : 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ
  · obtain ⟨hγ, hp, hη, hβ⟩ := h
    have heq : (fun θ ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 1 < θ ∧ θ < η ^ (1 / p) then
          (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1) else 0) =
        (Ioo 1 (η ^ (1 / p))).indicator fun θ ↦
          (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1) := by
      ext θ; simp [indicator, mem_Ioo, hγ, hp, hη, hβ]
    rw [heq]
    exact (by fun_prop : Measurable fun θ : ℝ ↦
      (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) *
        θ ^ (p + β - p * γ - 1)).indicator measurableSet_Ioo
  · have heq : (fun θ : ℝ ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 1 < θ ∧ θ < η ^ (1 / p) then
          (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1) else 0) =
        0 := by
      ext θ; simp only [Pi.zero_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩).elim
    rw [heq]; exact measurable_const

private theorem image_rpow_Ioo_one {p η : ℝ} (hp : 0 < p) (hη : 1 < η) :
    (fun θ : ℝ ↦ θ ^ p) '' Ioo (1 : ℝ) (η ^ (1 / p)) = Ioo (1 : ℝ) η := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  ext x
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    have h1 : 1 < θ ^ p := by simpa using Real.rpow_lt_rpow zero_le_one hθ1 hp
    have h2 : θ ^ p < η := by
      calc θ ^ p < (η ^ (1 / p)) ^ p := Real.rpow_lt_rpow (zero_lt_one.trans hθ1).le hθ2 hp
        _ = η := by rw [← Real.rpow_mul hη0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    exact ⟨h1, h2⟩
  · rintro ⟨hx1, hx2⟩
    have hx0 : 0 < x := zero_lt_one.trans hx1
    refine ⟨x ^ (1 / p), ⟨?_, Real.rpow_lt_rpow hx0.le hx2 (one_div_pos.mpr hp)⟩, ?_⟩
    · simpa using Real.rpow_lt_rpow zero_le_one hx1 (one_div_pos.mpr hp)
    · rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hp.ne', Real.rpow_one]

private theorem injOn_rpow_Ioo_one {p : ℝ} (hp : 0 < p) (b : ℝ) :
    InjOn (fun θ : ℝ ↦ θ ^ p) (Ioo (1 : ℝ) b) := by
  intro x hx y hy hxy
  dsimp only at hxy
  have hx0 : 0 < x := zero_lt_one.trans hx.1
  have hy0 : 0 < y := zero_lt_one.trans hy.1
  calc x = (x ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (y ^ p) ^ (1 / p) := by rw [hxy]
    _ = y := by rw [← Real.rpow_mul hy0.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The mixing density `igaMixPDF β γ p η` integrates to `1` over `ℝ` for valid parameters. -/
theorem integral_igaMixPDF_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    ∫ θ, igaMixPDF β γ p η θ = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 (η ^ (1 / p))) fun θ hθ ↦ by
    rw [igaMixPDF_apply, ite_eq_right_iff]
    rintro ⟨_, _, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim]
  have hcongr : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)),
      igaMixPDF β γ p η θ =
        (igaConstKStar β γ p η)⁻¹ *
          (|p * θ ^ (p - 1)| * ((θ ^ p - 1) ^ (γ - 1) * (θ ^ p) ^ (β / p - γ))) := by
    intro θ hθ
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    rw [igaMixPDF_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hθ.1, hθ.2⟩).elim,
      abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hθ0 _)), ← Real.rpow_mul hθ0.le]
    have hexp : θ ^ (p - 1) * θ ^ (p * (β / p - γ)) = θ ^ (p + β - p * γ - 1) := by
      rw [← Real.rpow_add hθ0]; congr 1; field_simp [hp.ne']; ring
    calc p / igaConstKStar β γ p η * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1)
        = (igaConstKStar β γ p η)⁻¹ * (p * (θ ^ p - 1) ^ (γ - 1) *
            (θ ^ (p - 1) * θ ^ (p * (β / p - γ)))) := by rw [hexp]; ring
      _ = (igaConstKStar β γ p η)⁻¹ *
            (p * θ ^ (p - 1) * ((θ ^ p - 1) ^ (γ - 1) * θ ^ (p * (β / p - γ)))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
  have hderiv : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)),
      HasDerivWithinAt (fun y : ℝ ↦ y ^ p) (p * θ ^ (p - 1)) (Ioo 1 (η ^ (1 / p))) θ :=
    fun θ hθ ↦ (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hθ.1).ne')).hasDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (injOn_rpow_Ioo_one hp _) (fun x : ℝ ↦ (x - 1) ^ (γ - 1) * x ^ (β / p - γ))
  rw [image_rpow_Ioo_one hp hη] at hjac
  simp only [smul_eq_mul] at hjac
  rw [← hjac, ← igaConstKStar_eq_setIntegral_Ioo β γ p hη,
    inv_mul_cancel₀ (igaConstKStar_pos β p hγ hη).ne']

/-- Set integral of `igaMixPDF β γ p η` over `(1, ∞)` equals `1`. -/
theorem setIntegral_igaMixPDF_Ioi_one_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) :
    ∫ θ in Ioi (1 : ℝ), igaMixPDF β γ p η θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
    rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩; exact (hθ h1).elim]
  exact integral_igaMixPDF_eq_one hγ hp hη hβ

/-- Set integral of `igaMixPDF β γ p η` over `(0, ∞)` equals `1`. -/
theorem setIntegral_igaMixPDF_Ioi_zero_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) :
    ∫ θ in Ioi (0 : ℝ), igaMixPDF β γ p η θ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
    rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩
    exact (hθ (zero_lt_one.trans h1)).elim]
  exact integral_igaMixPDF_eq_one hγ hp hη hβ

private theorem integrable_of_nonneg_of_integral_eq_one {f : ℝ → ℝ}
    (hint : ∫ x, f x = 1) : Integrable f volume := by
  by_contra hni; rw [integral_undef hni] at hint; exact zero_ne_one hint

/-- For valid parameters, `igaMixMeasure β γ p η` is a probability measure. -/
theorem isProbabilityMeasure_igaMixMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    IsProbabilityMeasure (igaMixMeasure β γ p η) := by
  have hmass := integral_igaMixPDF_eq_one hγ hp hη hβ
  have hint := integrable_of_nonneg_of_integral_eq_one hmass
  refine ⟨?_⟩
  rw [igaMixMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (igaMixPDF_nonneg β γ p η)),
    hmass, ENNReal.ofReal_one]

/-- Pointwise nonnegativity of `igaPDF`. -/
theorem igaPDF_nonneg (β γ p η u : ℝ) : 0 ≤ igaPDF β γ p η u := by
  rw [igaPDF_apply]; split_ifs with h
  · obtain ⟨hγ, hp, hη, hβ, hu⟩ := h
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (igaConstK_pos hγ hp hη hβ).le)
      (TauCeti.regularizedGamma_nonneg _ _)) (Real.exp_nonneg _)) (Real.rpow_nonneg hu.le _)
  · exact le_rfl

/-- Measurability of `igaPDF β γ p η`. -/
theorem measurable_igaPDF (β γ p η : ℝ) : Measurable (igaPDF β γ p η) := by
  rw [igaPDF_def]
  by_cases h : 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ
  · obtain ⟨hγ, hp, hη, hβ⟩ := h
    have hreg : Measurable fun u : ℝ ↦ TauCeti.regularizedGamma γ (u ^ p * (η - 1)) :=
      TauCeti.measurable_regularizedGamma.comp
        (by fun_prop : Measurable fun u : ℝ ↦ (γ, u ^ p * (η - 1)))
    have heq : (fun u ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u then
          (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
            Real.exp (-(u ^ p)) * u ^ (-1 - β) else 0) =
        (Ioi 0).indicator fun u ↦
          (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
            Real.exp (-(u ^ p)) * u ^ (-1 - β) := by
      ext u; simp [indicator, mem_Ioi, hγ, hp, hη, hβ]
    rw [heq]
    have hker : Measurable fun u : ℝ ↦
        (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
          Real.exp (-(u ^ p)) * u ^ (-1 - β) :=
      ((measurable_const.mul hreg).mul
        (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-(u ^ p)))).mul
          (by fun_prop : Measurable fun u : ℝ ↦ u ^ (-1 - β))
    exact hker.indicator measurableSet_Ioi
  · have heq : (fun u : ℝ ↦ if 0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u then
          (igaConstK β γ p η)⁻¹ * TauCeti.regularizedGamma γ (u ^ p * (η - 1)) *
            Real.exp (-(u ^ p)) * u ^ (-1 - β) else 0) = 0 := by
      ext u; simp only [Pi.zero_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩).elim
    rw [heq]; exact measurable_const

/-- GGSM integral representation of `igaPDF` on $(0, \infty)$ via the substitution
$\theta^p = x u^{-p} + 1$. -/
theorem igaPDF_eq_setIntegral_ggaPDF_mul_igaMixPDF {β γ p η u : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) (hu : 0 < u) :
    igaPDF β γ p η u =
      ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        ggaPDF (p * γ - β) p (θ ^ p) u * igaMixPDF β γ p η θ := by
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  have hKstar_ne : igaConstKStar β γ p η ≠ 0 := (igaConstKStar_pos β p hγ hη).ne'
  have hΓγ_ne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hshape : 0 < p * γ - β := sub_pos.mpr hβ
  have hΓsh_ne : Real.Gamma (γ - β / p) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)))).ne'
  rw [igaPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hu⟩).elim,
    regularizedGamma_eq_setIntegral_Ioo γ (mul_pos hup hη1).le]
  set f : ℝ → ℝ := fun θ ↦ u ^ p * (θ ^ p - 1)
  have hf_img : f '' Ioo (1 : ℝ) (η ^ (1 / p)) = Ioo 0 (u ^ p * (η - 1)) := by
    have himg1 := image_rpow_Ioo_one hp hη
    ext x; simp only [f, mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hθp : θ ^ p ∈ Ioo (1 : ℝ) η := himg1 ▸ mem_image_of_mem _ hθ
      exact ⟨mul_pos hup (sub_pos.mpr hθp.1), mul_lt_mul_of_pos_left (sub_lt_sub_right hθp.2 1) hup⟩
    · rintro ⟨hx0, hx1⟩
      have hmem : x / u ^ p + 1 ∈ Ioo (1 : ℝ) η :=
        ⟨by linarith [div_pos hx0 hup], by linarith [(div_lt_iff₀' hup).mpr hx1]⟩
      rw [← himg1] at hmem
      rcases hmem with ⟨θ, hθ, hθeq⟩
      dsimp only at hθeq
      refine ⟨θ, hθ, ?_⟩
      rw [hθeq]; field_simp [hup.ne']; ring
  have hf_inj : InjOn f (Ioo (1 : ℝ) (η ^ (1 / p))) := by
    intro x hx y hy hxy
    have hsub : x ^ p - 1 = y ^ p - 1 := mul_left_cancel₀ hup.ne' hxy
    exact injOn_rpow_Ioo_one hp _ hx hy (by linarith)
  have hf_deriv : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)),
      HasDerivWithinAt f (u ^ p * (p * θ ^ (p - 1))) (Ioo 1 (η ^ (1 / p))) θ :=
    fun θ hθ ↦ ((Real.hasDerivAt_rpow_const
      (Or.inl (zero_lt_one.trans hθ.1).ne')).sub_const 1 |>.const_mul (u ^ p)).hasDerivWithinAt
  rw [← hf_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hf_deriv hf_inj]
  have hpull : (igaConstK β γ p η)⁻¹ *
      ((Real.Gamma γ)⁻¹ * ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        |u ^ p * (p * θ ^ (p - 1))| • ((f θ) ^ (γ - 1) * Real.exp (-f θ))) *
      Real.exp (-(u ^ p)) * u ^ (-1 - β) =
      ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        (igaConstK β γ p η)⁻¹ * (Real.Gamma γ)⁻¹ * Real.exp (-(u ^ p)) * u ^ (-1 - β) *
          (|u ^ p * (p * θ ^ (p - 1))| * ((f θ) ^ (γ - 1) * Real.exp (-f θ))) := by
    simp only [smul_eq_mul]
    calc (igaConstK β γ p η)⁻¹ *
          ((Real.Gamma γ)⁻¹ * ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
            |u ^ p * (p * θ ^ (p - 1))| * ((f θ) ^ (γ - 1) * Real.exp (-f θ))) *
          Real.exp (-(u ^ p)) * u ^ (-1 - β)
        = ((igaConstK β γ p η)⁻¹ * (Real.Gamma γ)⁻¹ * Real.exp (-(u ^ p)) * u ^ (-1 - β)) *
            ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
              |u ^ p * (p * θ ^ (p - 1))| * ((f θ) ^ (γ - 1) * Real.exp (-f θ)) := by ring
      _ = ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
            (igaConstK β γ p η)⁻¹ * (Real.Gamma γ)⁻¹ * Real.exp (-(u ^ p)) * u ^ (-1 - β) *
              (|u ^ p * (p * θ ^ (p - 1))| * ((f θ) ^ (γ - 1) * Real.exp (-f θ))) :=
          (integral_const_mul _ _).symm
  rw [hpull]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have hθp1 : 0 < θ ^ p - 1 := sub_pos.mpr (by simpa using Real.rpow_lt_rpow zero_le_one hθ.1 hp)
  have hdiv_sh : (p * γ - β) / p = γ - β / p := by field_simp [hp.ne']
  rw [abs_of_pos (mul_pos hup (mul_pos hp (Real.rpow_pos_of_pos hθ0 _))),
    ggaPDF_of_pos hshape hp (Real.rpow_pos_of_pos hθ0 p) hu, hdiv_sh,
    igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hθ.1, hθ.2⟩).elim,
    igaConstK_def]
  have hf_pow : (f θ) ^ (γ - 1) = u ^ (p * γ - p) * (θ ^ p - 1) ^ (γ - 1) := by
    dsimp [f]
    rw [Real.mul_rpow hup.le hθp1.le, ← Real.rpow_mul hu.le]
    congr 2; ring
  have hf_exp : Real.exp (-(u ^ p)) * Real.exp (-f θ) = Real.exp (-(u ^ p * θ ^ p)) := by
    dsimp [f]
    rw [← Real.exp_add]; congr 1; ring
  have hu_comb : u ^ (-1 - β) * u ^ p * u ^ (p * γ - p) = u ^ (p * γ - β - 1) := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
  have hθ_comb : (θ ^ p) ^ (γ - β / p) * θ ^ (p + β - p * γ - 1) = θ ^ (p - 1) := by
    rw [← Real.rpow_mul hθ0.le, ← Real.rpow_add hθ0]
    congr 1; field_simp [hp.ne']; ring
  rw [hf_pow]
  calc (Real.Gamma (γ - β / p) / (p * Real.Gamma γ) * igaConstKStar β γ p η)⁻¹ *
        (Real.Gamma γ)⁻¹ * Real.exp (-(u ^ p)) * u ^ (-1 - β) *
        (u ^ p * (p * θ ^ (p - 1)) *
          (u ^ (p * γ - p) * (θ ^ p - 1) ^ (γ - 1) * Real.exp (-f θ)))
      = ((Real.Gamma (γ - β / p) / (p * Real.Gamma γ) * igaConstKStar β γ p η)⁻¹ *
          (Real.Gamma γ)⁻¹ * p) * (u ^ (-1 - β) * u ^ p * u ^ (p * γ - p)) *
          θ ^ (p - 1) * (θ ^ p - 1) ^ (γ - 1) *
          (Real.exp (-(u ^ p)) * Real.exp (-f θ)) := by ring
    _ = (p / Real.Gamma (γ - β / p) * (p / igaConstKStar β γ p η)) *
          u ^ (p * γ - β - 1) * ((θ ^ p) ^ (γ - β / p) * θ ^ (p + β - p * γ - 1)) *
          (θ ^ p - 1) ^ (γ - 1) * Real.exp (-(u ^ p * θ ^ p)) := by
        rw [hu_comb, ← hθ_comb, hf_exp]
        congr 4
        field_simp [hp.ne', hΓγ_ne, hΓsh_ne, hKstar_ne]
    _ = p * (θ ^ p) ^ (γ - β / p) / Real.Gamma (γ - β / p) * u ^ (p * γ - β - 1) *
          Real.exp (-(u ^ p * θ ^ p)) *
          (p / igaConstKStar β γ p η * (θ ^ p - 1) ^ (γ - 1) *
            θ ^ (p + β - p * γ - 1)) := by ring

/-- Global GGSM density identity `igaPDF β γ p η u = ggsmPDF (p * γ - β) p (igaMixPDF β γ p η) u`.
-/
theorem igaPDF_eq_ggsmPDF {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) (u : ℝ) :
    igaPDF β γ p η u = ggsmPDF (p * γ - β) p (igaMixPDF β γ p η) u := by
  rcases le_or_gt u 0 with hu | hu
  · have hn : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u) :=
      fun hh ↦ not_lt_of_ge hu hh.2.2.2.2
    rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hn hh).elim, ggsmPDF_of_nonpos _ hu]
  · rw [igaPDF_eq_setIntegral_ggaPDF_mul_igaMixPDF hγ hp hη hβ hu, ggsmPDF_apply,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    by_cases hθ : θ ∈ Ioo (1 : ℝ) (η ^ (1 / p))
    · rw [indicator_of_mem hθ, indicator_of_mem (zero_lt_one.trans hθ.1)]
    · rw [indicator_of_notMem hθ]
      by_cases hθ0 : 0 < θ
      · rw [indicator_of_mem hθ0, igaMixPDF_apply,
          ite_eq_right_iff.mpr fun hh ↦ (hθ ⟨hh.2.2.2.2.1, hh.2.2.2.2.2⟩).elim, mul_zero]
      · rw [indicator_of_notMem hθ0]

/-- Measure-level GGSM identity
`igaMeasure β γ p η = ggsmMeasure (p * γ - β) p (igaMixPDF β γ p η)`. -/
theorem igaMeasure_eq_ggsmMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    igaMeasure β γ p η = ggsmMeasure (p * γ - β) p (igaMixPDF β γ p η) := by
  rw [igaMeasure_def, ggsmMeasure_def]; congr 1; ext u
  rw [igaPDF_eq_ggsmPDF hγ hp hη hβ u]

/-- For valid parameters, `igaMeasure β γ p η` is a probability measure. -/
theorem isProbabilityMeasure_igaMeasure {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    IsProbabilityMeasure (igaMeasure β γ p η) := by
  rw [igaMeasure_eq_ggsmMeasure hγ hp hη hβ]
  exact isProbabilityMeasure_ggsmMeasure (sub_pos.mpr hβ) hp (measurable_igaMixPDF β γ p η)
    (igaMixPDF_nonneg β γ p η) (setIntegral_igaMixPDF_Ioi_zero_eq_one hγ hp hη hβ)

/-- The `IGa` density integrates to `1` over `ℝ` for valid parameters. -/
theorem integral_igaPDF_eq_one {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    ∫ u, igaPDF β γ p η u = 1 := by
  simp_rw [igaPDF_eq_ggsmPDF hγ hp hη hβ]
  exact integral_ggsmPDF_eq_one (sub_pos.mpr hβ) hp (measurable_igaMixPDF β γ p η)
    (igaMixPDF_nonneg β γ p η) (setIntegral_igaMixPDF_Ioi_zero_eq_one hγ hp hη hβ)

private theorem integrableOn_ggaPDF_mul_igaMixPDF {β γ p η u : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) (hu : 0 < u) :
    IntegrableOn (fun θ ↦ ggaPDF (p * γ - β) p (θ ^ p) u * igaMixPDF β γ p η θ)
      (Ioo (1 : ℝ) (η ^ (1 / p))) := by
  have hshape : 0 < p * γ - β := sub_pos.mpr hβ
  have hm_int : IntegrableOn (igaMixPDF β γ p η) (Ioo (1 : ℝ) (η ^ (1 / p))) :=
    (integrable_of_nonneg_of_integral_eq_one (integral_igaMixPDF_eq_one hγ hp hη hβ)).integrableOn
  set C := p * (η ^ (1 / p)) ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) *
    u ^ (p * γ - β - 1)
  have hmeas : AEStronglyMeasurable
      (fun θ ↦ (p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) *
        Real.exp (-(u ^ p * θ ^ p))) * igaMixPDF β γ p η θ)
      (volume.restrict (Ioo (1 : ℝ) (η ^ (1 / p)))) :=
    ((by fun_prop : Measurable fun θ : ℝ ↦
      p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) *
        Real.exp (-(u ^ p * θ ^ p))).mul (measurable_igaMixPDF β γ p η)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable
      (fun θ ↦ ggaPDF (p * γ - β) p (θ ^ p) u * igaMixPDF β γ p η θ)
      (volume.restrict (Ioo (1 : ℝ) (η ^ (1 / p)))) := by
    refine hmeas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    rw [ggaPDF_of_pos hshape hp (Real.rpow_pos_of_pos hθ0 p) hu, ← Real.rpow_mul hθ0.le,
      mul_div_cancel₀ _ hp.ne']
  refine (hm_int.const_mul C).mono' hmeas' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  rw [Real.norm_of_nonneg (mul_nonneg (ggaPDF_nonneg _ _ _ _) (igaMixPDF_nonneg _ _ _ _ _)),
    ggaPDF_of_pos hshape hp (Real.rpow_pos_of_pos hθ0 p) hu, ← Real.rpow_mul hθ0.le,
    mul_div_cancel₀ _ hp.ne']
  have hexp1 : Real.exp (-(u ^ p * θ ^ p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (Real.rpow_nonneg hu.le p) (Real.rpow_nonneg hθ0.le p)))
  have hθle : θ ^ (p * γ - β) ≤ (η ^ (1 / p)) ^ (p * γ - β) :=
    Real.rpow_le_rpow hθ0.le hθ.2.le hshape.le
  have hbound : p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) *
      Real.exp (-(u ^ p * θ ^ p)) ≤ C := by
    have hc1 : 0 ≤ p / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) :=
      mul_nonneg (div_nonneg hp.le (Real.Gamma_pos_of_pos (div_pos hshape hp)).le)
        (Real.rpow_nonneg hu.le _)
    calc p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) *
          Real.exp (-(u ^ p * θ ^ p))
        ≤ p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) * 1 :=
          mul_le_mul_of_nonneg_left hexp1
            (by positivity [Real.Gamma_pos_of_pos (div_pos hshape hp)])
      _ = (p / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1)) * θ ^ (p * γ - β) := by ring
      _ ≤ (p / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1)) *
            (η ^ (1 / p)) ^ (p * γ - β) := mul_le_mul_of_nonneg_left hθle hc1
      _ = C := by ring
  exact mul_le_mul_of_nonneg_right hbound (igaMixPDF_nonneg _ _ _ _ _)

private theorem lintegral_rpow_mul_igaPDF {β γ p η ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) (hξ : β - p * γ < ξ) :
    ∫⁻ u, ENNReal.ofReal (igaPDF β γ p η u * u ^ ξ) =
      ENNReal.ofReal (igaConstK (β - ξ) γ p η / igaConstK β γ p η) := by
  have hshape : 0 < p * γ - β := sub_pos.mpr hβ
  have hβξ : β - ξ < p * γ := by linarith
  have hξ_sh : -(p * γ - β) < ξ := by linarith
  have hcompl : ∫⁻ u in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (igaPDF β γ p η u * u ^ ξ) = 0 := by
    have h0 : ∀ u ∈ (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (igaPDF β γ p η u * u ^ ξ) = 0 := by
      intro u hu
      rw [mem_compl_iff, mem_Ioi] at hu
      have hn : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u) := fun hh ↦ hu hh.2.2.2.2
      rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hn hh).elim, zero_mul, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl h0, lintegral_zero]
  rw [← lintegral_add_compl _ measurableSet_Ioi, hcompl, add_zero]
  set J := Ioo (1 : ℝ) (η ^ (1 / p))
  set K : ℝ → ℝ → ℝ := fun u θ ↦
    p * θ ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * u ^ (p * γ - β - 1) *
      Real.exp (-(u ^ p * θ ^ p)) * igaMixPDF β γ p η θ * u ^ ξ
  have hstep1 : ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (igaPDF β γ p η u * u ^ ξ) =
        ∫⁻ θ in J, ENNReal.ofReal (K u θ) := by
    intro u hu
    rw [igaPDF_eq_setIntegral_ggaPDF_mul_igaMixPDF hγ hp hη hβ hu, ← integral_mul_const,
      ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_ggaPDF_mul_igaMixPDF hγ hp hη hβ hu).mul_const _)
        (ae_of_all _ fun θ ↦ mul_nonneg
          (mul_nonneg (ggaPDF_nonneg _ _ _ _) (igaMixPDF_nonneg _ _ _ _ _))
          (Real.rpow_nonneg hu.le ξ))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    dsimp [K]
    rw [ggaPDF_of_pos hshape hp (Real.rpow_pos_of_pos hθ0 p) hu, ← Real.rpow_mul hθ0.le,
      mul_div_cancel₀ _ hp.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  have hK_meas : AEMeasurable (Function.uncurry fun u θ : ℝ ↦ ENNReal.ofReal (K u θ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict J)) := by
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    dsimp [Function.uncurry, K]
    exact (((by fun_prop : Measurable fun q : ℝ × ℝ ↦
      p * q.2 ^ (p * γ - β) / Real.Gamma ((p * γ - β) / p) * q.1 ^ (p * γ - β - 1) *
        Real.exp (-(q.1 ^ p * q.2 ^ p))).mul
          ((measurable_igaMixPDF β γ p η).comp measurable_snd)).mul
            (by fun_prop : Measurable fun q : ℝ × ℝ ↦ q.1 ^ ξ))
  rw [lintegral_lintegral_swap hK_meas]
  have hslice : ∀ θ ∈ J,
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (K u θ)) =
        ENNReal.ofReal (Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) *
          (igaConstKStar (β - ξ) γ p η / igaConstKStar β γ p η) *
          igaMixPDF (β - ξ) γ p η θ) := by
    intro θ hθ
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    have hθp : 0 < θ ^ p := Real.rpow_pos_of_pos hθ0 p
    have hm_nn : 0 ≤ igaMixPDF β γ p η θ := igaMixPDF_nonneg _ _ _ _ _
    have hcongr_u : ∀ u ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (K u θ) =
          ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) *
            ENNReal.ofReal (igaMixPDF β γ p η θ) := by
      intro u hu
      have hK_eq : K u θ =
          ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ * igaMixPDF β γ p η θ := by
        dsimp [K]
        rw [ggaPDF_of_pos hshape hp hθp hu, ← Real.rpow_mul hθ0.le, mul_div_cancel₀ _ hp.ne']
        ring
      rw [hK_eq, ENNReal.ofReal_mul (mul_nonneg (ggaPDF_nonneg _ _ _ _) (Real.rpow_nonneg hu.le ξ))]
    have hg_meas : Measurable fun u : ℝ ↦
        ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) :=
      ENNReal.measurable_ofReal.comp ((measurable_ggaPDF _ _ _).mul (by fun_prop))
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_u, lintegral_mul_const _ hg_meas]
    have hcompl_g : ∫⁻ u in (Ioi (0 : ℝ))ᶜ,
        ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) = 0 := by
      have h0 : ∀ u ∈ (Ioi (0 : ℝ))ᶜ,
          ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) = 0 := by
        intro u hu; rw [mem_compl_iff, mem_Ioi, not_lt] at hu
        rw [ggaPDF_of_nonpos hu, zero_mul, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi.compl h0, lintegral_zero]
    have hfull_g : (∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ)) =
        ∫⁻ u, ENNReal.ofReal (ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) := by
      rw [← lintegral_add_compl (μ := volume) _ measurableSet_Ioi, hcompl_g, add_zero]
    have hint_g : Integrable (fun u : ℝ ↦ ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ) volume := by
      have h1 := (integrable_rpow_ggaMeasure_iff hshape hp hθp ξ).mpr hξ_sh
      rw [ggaMeasure_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_ggaPDF _ _ _).aemeasurable (ae_of_all _ (ggaPDF_nonneg _ _ _))] at h1
      simpa [smul_eq_mul] using h1
    have hnn_g : ∀ u : ℝ, 0 ≤ ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ := by
      intro u; rcases le_or_gt u 0 with hu | hu
      · rw [ggaPDF_of_nonpos hu, zero_mul]
      · exact mul_nonneg (ggaPDF_nonneg _ _ _ _) (Real.rpow_nonneg hu.le ξ)
    have hint_val : ∫ u, ggaPDF (p * γ - β) p (θ ^ p) u * u ^ ξ =
        Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) * θ ^ (-ξ) := by
      have hmom := integral_rpow_ggaMeasure_rpow (θ := θ) hshape hp hθ0 hξ_sh
      rw [ggaMeasure_eq_withDensity, TauCeti.Probability.integral_withDensity_ofReal
        (measurable_ggaPDF _ _ _).aemeasurable (ae_of_all _ (ggaPDF_nonneg _ _ _))] at hmom
      simpa [smul_eq_mul] using hmom
    rw [hfull_g, ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hnn_g), hint_val,
      ← ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos (div_pos (by linarith) hp)).le
        (Real.Gamma_pos_of_pos (div_pos hshape hp)).le |> fun h ↦
          mul_nonneg h (Real.rpow_nonneg hθ0.le _))]
    congr 1
    rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hθ.1, hθ.2⟩).elim,
      igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβξ, hθ.1, hθ.2⟩).elim]
    have hKstar_ξ : igaConstKStar (β - ξ) γ p η ≠ 0 := (igaConstKStar_pos (β - ξ) p hγ hη).ne'
    have hθ_exp : θ ^ (-ξ) * θ ^ (p + β - p * γ - 1) = θ ^ (p + (β - ξ) - p * γ - 1) := by
      rw [← Real.rpow_add hθ0]; congr 1; ring
    calc Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) * θ ^ (-ξ) *
          (p / igaConstKStar β γ p η * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1))
        = Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) *
            (p / igaConstKStar β γ p η) * (θ ^ p - 1) ^ (γ - 1) *
            (θ ^ (-ξ) * θ ^ (p + β - p * γ - 1)) := by ring
      _ = Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) *
            (igaConstKStar (β - ξ) γ p η / igaConstKStar β γ p η) *
            (p / igaConstKStar (β - ξ) γ p η * (θ ^ p - 1) ^ (γ - 1) *
              θ ^ (p + (β - ξ) - p * γ - 1)) := by
          rw [hθ_exp]; field_simp [hKstar_ξ]
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice]
  set C0 := Real.Gamma ((p * γ - β + ξ) / p) / Real.Gamma ((p * γ - β) / p) *
    (igaConstKStar (β - ξ) γ p η / igaConstKStar β γ p η)
  have hC0 : 0 ≤ C0 := mul_nonneg
    (div_nonneg (Real.Gamma_pos_of_pos (div_pos (by linarith) hp)).le
      (Real.Gamma_pos_of_pos (div_pos hshape hp)).le)
    (div_nonneg (igaConstKStar_pos (β - ξ) p hγ hη).le (igaConstKStar_pos β p hγ hη).le)
  simp_rw [ENNReal.ofReal_mul hC0]
  have hm_meas_ofReal : Measurable fun x : ℝ ↦ ENNReal.ofReal (igaMixPDF (β - ξ) γ p η x) :=
    ENNReal.measurable_ofReal.comp (measurable_igaMixPDF _ _ _ _)
  rw [lintegral_const_mul _ hm_meas_ofReal]
  have hm_int : IntegrableOn (igaMixPDF (β - ξ) γ p η) J :=
    (integrable_of_nonneg_of_integral_eq_one (integral_igaMixPDF_eq_one hγ hp hη hβξ)).integrableOn
  have hm_eq1 : ∫ θ in J, igaMixPDF (β - ξ) γ p η θ = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
      rw [igaMixPDF_apply, ite_eq_right_iff]
      rintro ⟨_, _, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim]
    exact integral_igaMixPDF_eq_one hγ hp hη hβξ
  rw [← ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ (igaMixPDF_nonneg _ _ _ _)),
    hm_eq1, ENNReal.ofReal_one, mul_one]
  congr 1
  dsimp [C0]
  rw [igaConstK_def, igaConstK_def]
  have hsh1 : (p * γ - β + ξ) / p = γ - (β - ξ) / p := by field_simp [hp.ne']; ring
  have hsh2 : (p * γ - β) / p = γ - β / p := by field_simp [hp.ne']
  have hΓ_ne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  have hΓ2_ne : Real.Gamma (γ - β / p) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)))).ne'
  have hK_ne : igaConstKStar β γ p η ≠ 0 := (igaConstKStar_pos β p hγ hη).ne'
  rw [hsh1, hsh2]
  field_simp [hp.ne', hΓ_ne, hΓ2_ne, hK_ne]

/-- Integrability of $u^\xi$ under `igaMeasure β γ p η` for $\xi > \beta - p\gamma$. -/
theorem integrable_rpow_igaMeasure {β γ p η ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) (hξ : β - p * γ < ξ) :
    Integrable (fun u : ℝ ↦ u ^ ξ) (igaMeasure β γ p η) := by
  rw [igaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_igaPDF β γ p η).aemeasurable (ae_of_all _ (igaPDF_nonneg β γ p η))]
  simp only [smul_eq_mul]
  refine ⟨((measurable_igaPDF β γ p η).mul
    (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnn : ∀ u : ℝ, 0 ≤ igaPDF β γ p η u * u ^ ξ := by
    intro u; rcases le_or_gt u 0 with hu | hu
    · have hn : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u) :=
        fun hh ↦ not_lt_of_ge hu hh.2.2.2.2
      rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hn hh).elim, zero_mul]
    · exact mul_nonneg (igaPDF_nonneg _ _ _ _ _) (Real.rpow_nonneg hu.le ξ)
  simp_rw [Real.norm_of_nonneg (hnn _)]
  rw [lintegral_rpow_mul_igaPDF hγ hp hη hβ hξ]
  exact ENNReal.ofReal_lt_top

/-- Closed-form real-power moment identity
$\int u^\xi\,d\mathrm{IGa}(\beta,\gamma,p,\eta) =
K_{\beta-\xi,\gamma,p,\eta} / K_{\beta,\gamma,p,\eta}$ for $\xi > \beta - p\gamma$. -/
theorem integral_rpow_igaMeasure {β γ p η ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) (hξ : β - p * γ < ξ) :
    ∫ u, u ^ ξ ∂igaMeasure β γ p η = igaConstK (β - ξ) γ p η / igaConstK β γ p η := by
  have hint := integrable_rpow_igaMeasure hγ hp hη hβ hξ
  rw [igaMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_igaPDF β γ p η).aemeasurable (ae_of_all _ (igaPDF_nonneg β γ p η))] at hint
  simp only [smul_eq_mul] at hint
  have hnn : ∀ u : ℝ, 0 ≤ igaPDF β γ p η u * u ^ ξ := by
    intro u; rcases le_or_gt u 0 with hu | hu
    · have hn : ¬ (0 < γ ∧ 0 < p ∧ 1 < η ∧ β < p * γ ∧ 0 < u) := fun hh ↦ not_lt_of_ge hu hh.2.2.2.2
      rw [igaPDF_apply, ite_eq_right_iff.mpr fun hh ↦ (hn hh).elim, zero_mul]
    · exact mul_nonneg (igaPDF_nonneg _ _ _ _ _) (Real.rpow_nonneg hu.le ξ)
  rw [igaMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_igaPDF β γ p η).aemeasurable (ae_of_all _ (igaPDF_nonneg β γ p η))]
  simp only [smul_eq_mul]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [lintegral_rpow_mul_igaPDF hγ hp hη hβ hξ] at hofReal
  have hquot_nn : 0 ≤ igaConstK (β - ξ) γ p η / igaConstK β γ p η :=
    div_nonneg (igaConstK_pos hγ hp hη (by linarith)).le (igaConstK_pos hγ hp hη hβ).le
  have hint_nn : 0 ≤ ∫ u, igaPDF β γ p η u * u ^ ξ := integral_nonneg hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hquot_nn).mp hofReal

/-- Random-variable expectation $\mathbb{E}[W^\xi] = K_{\beta-\xi,\gamma,p,\eta} /
K_{\beta,\gamma,p,\eta}$ for $W \sim \mathrm{IGa}(\beta,\gamma,p,\eta)$ and $\xi > \beta - p\gamma$.
-/
theorem integral_rpow_of_hasLaw_igaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {β γ p η ξ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (hξ : β - p * γ < ξ) (hW : HasLaw W (igaMeasure β γ p η) P) :
    ∫ ω, (W ω) ^ ξ ∂P = igaConstK (β - ξ) γ p η / igaConstK β γ p η := by
  have hf : AEStronglyMeasurable (fun u : ℝ ↦ u ^ ξ) (igaMeasure β γ p η) :=
    (by fun_prop : Measurable fun u : ℝ ↦ u ^ ξ).aestronglyMeasurable
  exact (hW.integral_comp hf).trans (integral_rpow_igaMeasure hγ hp hη hβ hξ)

end Papers.arxiv_2203_00635
