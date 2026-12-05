module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2205_01199.AsymptoticsHelpers
public import Papers.arxiv_2205_01199.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Special Random Assignment Process with Polynomial-Tail Coefficient Distributions

This module formalizes Section 3.3 of Lifshits and Tadevosian (`arXiv:2205.01199`), where $\gamma$
is supported on $(0, \infty)$ with density $q(y) \sim a y^{-\alpha}$ as $y \to \infty$ ($a > 0$,
$\alpha > 1$):

1. $\Lambda(\rho) = \int_0^\infty \exp(-\rho y^{-1}) q(y)\, dy \sim a \Gamma(\alpha - 1)
   \rho^{-(\alpha - 1)}$ as $\rho \to \infty$.
2. $g(p) \sim \frac{|\log p|}{\alpha - 1}$ as $p \to 0^+$, and $g$ is slowly varying at $0^+$.

## Main declarations

- `Papers.arxiv_2205_01199.laplaceInv_polyTail_eq_integral`: integral representation of
  $\Lambda(\rho)$ against the density $q$.
- `Papers.arxiv_2205_01199.laplaceInv_polyTail_isEquivalent`: asymptotic
  $\Lambda(\rho) \sim a \Gamma(\alpha - 1) \rho^{-(\alpha - 1)}$ as $\rho \to \infty$.
- `Papers.arxiv_2205_01199.tailQuantile_polyTail_isEquivalent`: asymptotic
  $g(p) \sim |\log p| / (\alpha - 1)$ as $p \to 0^+$.
- `Papers.arxiv_2205_01199.tailQuantile_polyTail_isSlowlyVaryingAtZero`: slow variation at
  $0^+$ of $g(p)$.

## Source correspondence

- `main.tex` lines 258–295 (Section 3.3, `\label{asymp_pt}`).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory Set Topology

/-- Integral formula `main.tex:267` for $\Lambda(\rho)$ when $\mu$ has density $q$ on
$(0, \infty)$. -/
theorem laplaceInv_polyTail_eq_integral {μ : Measure ℝ} {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ y > 0, 0 ≤ q y)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0)))
    (ρ : ℝ) :
    laplaceInv μ ρ = ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹) * q y := by
  rw [laplaceInv_def, hμ_eq, restrict_withDensity measurableSet_Ioi]
  let f : ℝ → NNReal := fun y ↦ (if 0 < y then q y else 0).toNNReal
  have hf_eq : (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then q y else 0)) =
      fun y ↦ (f y : ENNReal) := by
    ext y
    have hnn : 0 ≤ (if 0 < y then q y else 0) := by
      split_ifs with hy
      · exact hq_nonneg y hy
      · exact le_rfl
    dsimp only [f]
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]
    congr 1
    ext
    simp [Real.coe_toNNReal _ hnn]
  have hf_meas : Measurable f := (hq_meas.ite measurableSet_Ioi measurable_const).real_toNNReal
  rw [hf_eq, integral_withDensity_eq_integral_smul hf_meas]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy_pos : 0 < y := hy
  dsimp only [f]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy_pos)), NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (hq_nonneg y hy_pos), mul_comm]

private lemma integrableOn_gamma_sub_one {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 2)) (Set.Ioi 0) := by
  have hconv := Real.GammaIntegral_convergent (sub_pos.mpr hα)
  refine hconv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  ring_nf

private lemma polyTail_change_of_variables {ρ : ℝ} (q : ℝ → ℝ) (hρ : 0 < ρ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹) * q y =
      ∫ u in Set.Ioi (0 : ℝ),
        (ρ / u ^ 2) * (Real.exp (-u) * q (ρ / u)) := by
  let f : ℝ → ℝ := fun u ↦ ρ / u
  have hf_img : f '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos hρ hu
    · intro hy
      refine ⟨ρ / y, div_pos hρ hy, ?_⟩
      field_simp [hρ.ne', hy.ne']
  have hf_inj : InjOn f (Set.Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ h
    dsimp only [f] at h
    have hu₁_ne : u₁ ≠ 0 := ne_of_gt hu₁
    have hu₂_ne : u₂ ≠ 0 := ne_of_gt hu₂
    field_simp [hρ.ne', hu₁_ne, hu₂_ne] at h
    exact h.symm
  have hf_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (-ρ / u ^ 2) (Set.Ioi 0) u := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu
    have hd : HasDerivAt (fun x : ℝ ↦ ρ * x⁻¹) (-ρ / u ^ 2) u := by
      have h1 := (hasDerivAt_inv hu_ne).const_mul ρ
      convert h1 using 1
      ring
    simpa [f, div_eq_mul_inv] using hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹) * q y)
  rw [hf_img] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hu
  have habs : |-ρ / u ^ 2| = ρ / u ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos hρ, abs_of_pos (sq_pos_of_pos hu_pos)]
  have hexp : -ρ * (f u)⁻¹ = -u := by
    dsimp only [f]
    field_simp [hρ.ne', hu_pos.ne']
  rw [habs, smul_eq_mul, hexp]

private lemma polyTail_measure_Ioi_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ} (hq_meas : Measurable q)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0))) :
    0 < μ (Set.Ioi 0) := by
  have hcompl : μ (Set.Iic 0) = 0 := by
    rw [hμ_eq, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff' measurableSet_Iic
        ((hq_meas.ite measurableSet_Ioi measurable_const).ennreal_ofReal.aemeasurable)]
    filter_upwards with y hy
    have hy_le : y ≤ 0 := hy
    rw [ite_eq_right_iff.mpr (fun h0 ↦ False.elim (not_lt.mpr hy_le h0)), ENNReal.ofReal_zero]
  have hsum : μ (Set.Iic 0) + μ (Set.Ioi 0) = μ Set.univ := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
  rw [hcompl, zero_add, measure_univ] at hsum
  rw [hsum]
  exact zero_lt_one

/-- Laplace transform asymptotic `main.tex:277` for polynomial-tail densities:
if $q(y) \sim a y^{-\alpha}$ as $y \to \infty$ with $a > 0$ and $\alpha > 1$, then
$\Lambda(\rho) \sim a \Gamma(\alpha - 1) \rho^{-(\alpha - 1)}$ as $\rho \to \infty$. -/
theorem laplaceInv_polyTail_isEquivalent {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ y > 0, 0 ≤ q y)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0)))
    {a α : ℝ} (ha : 0 < a) (hα : 1 < α)
    (hq_asymp : q ~[atTop] fun y : ℝ ↦ a * y ^ (-α)) :
    laplaceInv μ ~[atTop] fun ρ : ℝ ↦ (a * Real.Gamma (α - 1)) * ρ ^ (-(α - 1)) := by
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hGamma_pos : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos hα1_pos
  have hb_pos : 0 < a * Real.Gamma (α - 1) := mul_pos ha hGamma_pos
  have hq_lim : Tendsto (fun y : ℝ ↦ y ^ α * q y) atTop (𝓝 a) := by
    have hdiv : Tendsto (fun y : ℝ ↦ q y / (a * y ^ (-α))) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hq_asymp
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (mul_pos ha (Real.rpow_pos_of_pos hy (-α))).ne'
    have hmul : Tendsto (fun y : ℝ ↦ a * (q y / (a * y ^ (-α)))) atTop (𝓝 a) := by
      simpa using hdiv.const_mul a
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hpow_ne : y ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hy (-α)).ne'
    rw [Real.rpow_neg hy.le] at hpow_ne ⊢
    field_simp [ha.ne', (Real.rpow_pos_of_pos hy α).ne']
  obtain ⟨Y₀, hY₀_all⟩ := eventually_atTop.mp ((eventually_gt_atTop (1 : ℝ)).and
    (hq_lim.eventually (Ioo_mem_nhds (by linarith : a / 2 < a) (by linarith : a < 2 * a))))
  have hY₀_gt0 : 0 < Y₀ := zero_lt_one.trans (hY₀_all Y₀ le_rfl).1
  have h_int_q_ioo : ∀ Y : ℝ, 0 < Y → IntegrableOn q (Set.Ioo 0 Y) := by
    intro Y hY
    have h_meas_ioo : μ (Set.Ioo 0 Y) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    refine ⟨hq_meas.aestronglyMeasurable, ?_⟩
    have h_nn : ∫⁻ y in Set.Ioo (0 : ℝ) Y, ‖q y‖ₑ = μ (Set.Ioo 0 Y) := by
      rw [hμ_eq, withDensity_apply _ measurableSet_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy.1)),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hq_nonneg y hy.1)]
    rw [hasFiniteIntegral_def, h_nn]
    exact lt_of_le_of_lt h_meas_ioo ENNReal.one_lt_top
  have h_int_q_le : ∀ Y : ℝ, 0 < Y → ∫ y in Set.Ioo (0 : ℝ) Y, q y ≤ 1 := by
    intro Y hY
    have h_meas_ioo : μ (Set.Ioo 0 Y) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
    have h_eq_lint : ∫⁻ y in Set.Ioo (0 : ℝ) Y, ENNReal.ofReal (q y) = μ (Set.Ioo 0 Y) := by
      rw [hμ_eq, withDensity_apply _ measurableSet_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy.1))]
    rw [integral_eq_lintegral_of_nonneg_ae
      (eventually_of_mem (ae_restrict_mem measurableSet_Ioo) fun y hy ↦ hq_nonneg y hy.1)
      (h_int_q_ioo Y hY).1, h_eq_lint]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h_meas_ioo)
  have h_int_exp_q : ∀ ρ : ℝ, 0 < ρ →
      IntegrableOn (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹) * q y) (Set.Ioi 0) := by
    intro ρ hρ
    have h_lint_le : ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-ρ * y⁻¹) * q y) ≤ 1 := by
      have h_meas_univ : volume.withDensity
          (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then q y else 0)) (Set.Ioi 0) ≤ 1 := by
        rw [← hμ_eq]
        exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
      rw [withDensity_apply _ measurableSet_Ioi] at h_meas_univ
      refine (setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_).trans h_meas_univ
      have hy_pos : 0 < y := hy
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy_pos))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le1 : Real.exp (-ρ * y⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (inv_nonneg.mpr hy_pos.le))
      nlinarith [hq_nonneg y hy_pos]
    refine ⟨(by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-ρ * y⁻¹)).aestronglyMeasurable.mul
      hq_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have h_nn : ∫⁻ y in Set.Ioi (0 : ℝ), ‖Real.exp (-ρ * y⁻¹) * q y‖ₑ =
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * y⁻¹) * q y) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hq_nonneg y hy))]
    rw [h_nn]
    exact lt_of_le_of_lt h_lint_le ENNReal.one_lt_top
  let F : ℝ → ℝ → ℝ := fun ρ u ↦
    if u ≤ ρ / Y₀ then Real.exp (-u) * u ^ (α - 2) * ((ρ / u) ^ α * q (ρ / u)) else 0
  have hF_dom : Tendsto (fun ρ : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F ρ u) atTop
      (𝓝 (a * Real.Gamma (α - 1))) := by
    have h_lim_eq : a * Real.Gamma (α - 1) =
        ∫ u in Set.Ioi (0 : ℝ), a * (Real.exp (-u) * u ^ (α - 2)) := by
      rw [integral_const_mul, Real.Gamma_eq_integral hα1_pos]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      ring_nf
    rw [h_lim_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (2 * a) * (Real.exp (-u) * u ^ (α - 2))) ?_ ?_
      ((integrableOn_gamma_sub_one hα).const_mul (2 * a)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
      have hm1 : Measurable (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 2) *
          ((ρ / u) ^ α * q (ρ / u))) := by
        refine ((measurable_id.neg.exp).mul (measurable_id.pow_const (α - 2))).mul ?_
        exact ((measurable_const.div measurable_id).pow_const α).mul
          (hq_meas.comp (measurable_const.div measurable_id))
      exact (hm1.ite measurableSet_Iic measurable_const).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      dsimp only [F]
      split_ifs with hle
      · have h_ge_Y₀ : Y₀ ≤ ρ / u := (le_div_iff₀ hu_pos).mpr
          (by simpa [mul_comm] using (le_div_iff₀ hY₀_gt0).mp hle)
        have h_qb := (hY₀_all (ρ / u) h_ge_Y₀).2
        have h_nonneg : 0 ≤ Real.exp (-u) * u ^ (α - 2) * ((ρ / u) ^ α * q (ρ / u)) := by
          refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)) ?_
          exact mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.le hu_pos.le) _)
            (hq_nonneg _ (div_pos hρ hu_pos))
        rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
        calc
          Real.exp (-u) * u ^ (α - 2) * ((ρ / u) ^ α * q (ρ / u))
              ≤ Real.exp (-u) * u ^ (α - 2) * (2 * a) :=
                mul_le_mul_of_nonneg_left h_qb.2.le
                  (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _))
          _ = 2 * a * (Real.exp (-u) * u ^ (α - 2)) := by ring
      · rw [Real.norm_eq_abs, abs_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have h_div_top : Tendsto (fun ρ : ℝ ↦ ρ / u) atTop atTop :=
        tendsto_id.atTop_div_const hu_pos
      have h_lim_u : Tendsto (fun ρ : ℝ ↦
          Real.exp (-u) * u ^ (α - 2) * ((ρ / u) ^ α * q (ρ / u))) atTop
          (𝓝 (a * (Real.exp (-u) * u ^ (α - 2)))) := by
        have h1 : Tendsto (fun ρ : ℝ ↦
            (Real.exp (-u) * u ^ (α - 2)) * ((ρ / u) ^ α * q (ρ / u))) atTop
            (𝓝 ((Real.exp (-u) * u ^ (α - 2)) * a)) :=
          (hq_lim.comp h_div_top).const_mul (Real.exp (-u) * u ^ (α - 2))
        rwa [mul_comm (Real.exp (-u) * u ^ (α - 2)) a] at h1
      refine h_lim_u.congr' ?_
      filter_upwards [eventually_ge_atTop (u * Y₀)] with ρ hρ
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((le_div_iff₀ hY₀_gt0).mpr hρ)))]
  have h_split_eq : ∀ ρ : ℝ, 0 < ρ →
      ρ ^ (α - 1) * laplaceInv μ ρ - ∫ u in Set.Ioi (0 : ℝ), F ρ u =
        ρ ^ (α - 1) * ∫ y in Set.Ioo (0 : ℝ) Y₀, Real.exp (-ρ * y⁻¹) * q y := by
    intro ρ hρ
    rw [laplaceInv_polyTail_eq_integral hq_meas hq_nonneg hμ_eq ρ,
      polyTail_change_of_variables q hρ]
    have h_int_tot : IntegrableOn (fun u : ℝ ↦ (ρ / u ^ 2) * (Real.exp (-u) * q (ρ / u)))
        (Set.Ioi 0) := by
      let f : ℝ → ℝ := fun u ↦ ρ / u
      have hf_img : f '' Set.Ioi 0 = Set.Ioi 0 := by
        ext y
        simp only [mem_image, mem_Ioi, f]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact div_pos hρ hu
        · intro hy; refine ⟨ρ / y, div_pos hρ hy, ?_⟩; field_simp [hρ.ne', hy.ne']
      have hf_inj : InjOn f (Set.Ioi 0) := by
        intro u₁ hu₁ u₂ hu₂ h; dsimp only [f] at h
        have hu₁_ne : u₁ ≠ 0 := ne_of_gt hu₁
        have hu₂_ne : u₂ ≠ 0 := ne_of_gt hu₂
        field_simp [hρ.ne', hu₁_ne, hu₂_ne] at h; exact h.symm
      have hf_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt f (-ρ / u ^ 2) (Set.Ioi 0) u := by
        intro u hu
        have hd : HasDerivAt (fun x : ℝ ↦ ρ * x⁻¹) (-ρ / u ^ 2) u := by
          convert (hasDerivAt_inv (ne_of_gt hu)).const_mul ρ using 1; ring
        simpa [f, div_eq_mul_inv] using hd.hasDerivWithinAt
      have h_int_y := h_int_exp_q ρ hρ
      rw [← hf_img] at h_int_y
      have h_pull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hf_deriv hf_inj (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹) * q y)).mp h_int_y
      refine h_pull.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hu
      have habs : |-ρ / u ^ 2| = ρ / u ^ 2 := by
        rw [abs_div, abs_neg, abs_of_pos hρ, abs_of_pos (sq_pos_of_pos hu_pos)]
      have hexp : -ρ * (f u)⁻¹ = -u := by
        dsimp only [f]; field_simp [hρ.ne', hu_pos.ne']
      dsimp only
      rw [habs, smul_eq_mul, hexp]
    have h_int_F : IntegrableOn (F ρ) (Set.Ioi 0) := by
      refine Integrable.mono' (h_int_tot.const_mul (ρ ^ (α - 1))) ?_ ?_
      · have hm1 : Measurable (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 2) *
            ((ρ / u) ^ α * q (ρ / u))) :=
          ((measurable_id.neg.exp).mul (measurable_id.pow_const (α - 2))).mul
            (((measurable_const.div measurable_id).pow_const α).mul
              (hq_meas.comp (measurable_const.div measurable_id)))
        exact (hm1.ite measurableSet_Iic measurable_const).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu
        dsimp only [F]
        split_ifs with hle
        · have h_eq_term : Real.exp (-u) * u ^ (α - 2) * ((ρ / u) ^ α * q (ρ / u)) =
              ρ ^ (α - 1) * ((ρ / u ^ 2) * (Real.exp (-u) * q (ρ / u))) := by
            rw [Real.div_rpow hρ.le hu_pos.le,
              show ρ ^ (α - 1) = ρ ^ α * ρ⁻¹ by
                rw [Real.rpow_sub hρ, Real.rpow_one, div_eq_mul_inv],
              show u ^ (α - 2) = u ^ α * (u ^ 2)⁻¹ by
                rw [Real.rpow_sub hu_pos, div_eq_mul_inv]; norm_num]
            field_simp [hρ.ne', hu_pos.ne']
          rw [h_eq_term, Real.norm_eq_abs, abs_of_nonneg]
          refine mul_nonneg (Real.rpow_nonneg hρ.le _)
            (mul_nonneg (div_nonneg hρ.le (sq_nonneg u))
              (mul_nonneg (Real.exp_pos _).le (hq_nonneg _ (div_pos hρ hu_pos))))
        · rw [Real.norm_eq_abs, abs_zero]
          refine mul_nonneg (Real.rpow_nonneg hρ.le _)
            (mul_nonneg (div_nonneg hρ.le (sq_nonneg u))
              (mul_nonneg (Real.exp_pos _).le (hq_nonneg _ (div_pos hρ hu_pos))))
    rw [← integral_const_mul, ← integral_sub (h_int_tot.const_mul (ρ ^ (α - 1))) h_int_F]
    let f : ℝ → ℝ := fun u ↦ ρ / u
    have hf_img : f '' Set.Ioi (ρ / Y₀) = Set.Ioo (0 : ℝ) Y₀ := by
      ext y
      simp only [mem_image, mem_Ioi, mem_Ioo, f]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu_pos : 0 < u := (div_pos hρ hY₀_gt0).trans hu
        refine ⟨div_pos hρ hu_pos, ?_⟩
        rw [div_lt_iff₀ hu_pos]
        have h1 := (div_lt_iff₀ hY₀_gt0).mp hu
        linarith
      · rintro ⟨hy0, hyY⟩
        refine ⟨ρ / y, ?_, ?_⟩
        · rw [div_lt_div_iff₀ hY₀_gt0 hy0]
          exact mul_lt_mul_of_pos_left hyY hρ
        · field_simp [hρ.ne', hy0.ne']
    have hf_inj : InjOn f (Set.Ioi (ρ / Y₀)) := by
      intro u₁ hu₁ u₂ hu₂ h
      dsimp only [f] at h
      have hu₁_ne : u₁ ≠ 0 := ne_of_gt ((div_pos hρ hY₀_gt0).trans hu₁)
      have hu₂_ne : u₂ ≠ 0 := ne_of_gt ((div_pos hρ hY₀_gt0).trans hu₂)
      field_simp [hρ.ne', hu₁_ne, hu₂_ne] at h
      exact h.symm
    have hf_deriv : ∀ u ∈ Set.Ioi (ρ / Y₀),
        HasDerivWithinAt f (-ρ / u ^ 2) (Set.Ioi (ρ / Y₀)) u := by
      intro u hu
      have hu_pos : 0 < u := (div_pos hρ hY₀_gt0).trans hu
      have hd : HasDerivAt (fun x : ℝ ↦ ρ * x⁻¹) (-ρ / u ^ 2) u := by
        convert (hasDerivAt_inv hu_pos.ne').const_mul ρ using 1; ring
      simpa [f, div_eq_mul_inv] using hd.hasDerivWithinAt
    have hcov2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
      (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹) * q y)
    rw [hf_img] at hcov2
    rw [hcov2, ← integral_const_mul]
    have h_union : Set.Ioi (0 : ℝ) = Set.Ioc 0 (ρ / Y₀) ∪ Set.Ioi (ρ / Y₀) :=
      (Set.Ioc_union_Ioi_eq_Ioi (div_nonneg hρ.le hY₀_gt0.le)).symm
    have h_disj : Disjoint (Set.Ioc (0 : ℝ) (ρ / Y₀)) (Set.Ioi (ρ / Y₀)) :=
      Set.Ioc_disjoint_Ioi le_rfl
    have h_diff_int : IntegrableOn (fun u : ℝ ↦
        ρ ^ (α - 1) * ((ρ / u ^ 2) * (Real.exp (-u) * q (ρ / u))) - F ρ u) (Set.Ioi 0) :=
      (h_int_tot.const_mul (ρ ^ (α - 1))).sub h_int_F
    rw [h_union, setIntegral_union h_disj measurableSet_Ioi
      (h_diff_int.mono_set (by rw [h_union]; exact Set.subset_union_left))
      (h_diff_int.mono_set (by rw [h_union]; exact Set.subset_union_right))]
    have h_left_zero : ∫ u in Set.Ioc (0 : ℝ) (ρ / Y₀),
        (ρ ^ (α - 1) * ((ρ / u ^ 2) * (Real.exp (-u) * q (ρ / u))) - F ρ u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hu_pos : 0 < u := hu.1
      dsimp only [F]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu.2)), sub_eq_zero,
        Real.div_rpow hρ.le hu_pos.le,
        show ρ ^ (α - 1) = ρ ^ α * ρ⁻¹ by
          rw [Real.rpow_sub hρ, Real.rpow_one, div_eq_mul_inv],
        show u ^ (α - 2) = u ^ α * (u ^ 2)⁻¹ by
          rw [Real.rpow_sub hu_pos, div_eq_mul_inv]; norm_num]
      field_simp [hρ.ne', hu_pos.ne']
    rw [h_left_zero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_gt : ρ / Y₀ < u := hu
    have hu_pos : 0 < u := (div_pos hρ hY₀_gt0).trans hu_gt
    dsimp only [F]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hu_gt) h)), sub_zero]
    have habs : |-ρ / u ^ 2| = ρ / u ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos hρ, abs_of_pos (sq_pos_of_pos hu_pos)]
    have hexp : -ρ * (f u)⁻¹ = -u := by
      dsimp only [f]; field_simp [hρ.ne', hu_pos.ne']
    rw [habs, smul_eq_mul, hexp]
  have h_rem_zero : Tendsto (fun ρ : ℝ ↦
      ρ ^ (α - 1) * ∫ y in Set.Ioo (0 : ℝ) Y₀, Real.exp (-ρ * y⁻¹) * q y) atTop (𝓝 0) := by
    have h_dom_lim : Tendsto (fun ρ : ℝ ↦ ρ ^ (α - 1) * Real.exp (-ρ / Y₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun u : ℝ ↦ u ^ (Nat.ceil (α - 1)) * Real.exp (-u)) atTop (𝓝 0) := by
          refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (Nat.ceil (α - 1)) one_ne_zero).comp
            Real.tendsto_exp_atTop).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
          dsimp only [Function.comp_apply]
          rw [Real.log_exp, one_mul, add_zero, div_eq_mul_inv, ← Real.exp_neg]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
          hnat ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hu.le (Nat.le_ceil _)
      have h_scale := (h1.comp (tendsto_id.atTop_div_const hY₀_gt0)).const_mul (Y₀ ^ (α - 1))
      rw [mul_zero] at h_scale
      refine h_scale.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.div_rpow hρ.le hY₀_gt0.le, neg_div]
      field_simp [(Real.rpow_pos_of_pos hY₀_gt0 (α - 1)).ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      h_dom_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      refine mul_nonneg (Real.rpow_nonneg hρ.le _) ?_
      refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le (hq_nonneg y hy.1)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ.le _)
      calc
        ∫ y in Set.Ioo (0 : ℝ) Y₀, Real.exp (-ρ * y⁻¹) * q y
            ≤ ∫ y in Set.Ioo (0 : ℝ) Y₀, Real.exp (-ρ / Y₀) * q y := by
              refine setIntegral_mono_on
                ((h_int_exp_q ρ hρ).mono_set Set.Ioo_subset_Ioi_self)
                ((h_int_q_ioo Y₀ hY₀_gt0).const_mul _) measurableSet_Ioo fun y hy ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (hq_nonneg y hy.1)
              rw [Real.exp_le_exp, ← div_eq_mul_inv, neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left hρ.le hy.1 hy.2.le
        _ ≤ Real.exp (-ρ / Y₀) * 1 := by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (h_int_q_le Y₀ hY₀_gt0) (Real.exp_pos _).le
        _ = Real.exp (-ρ / Y₀) := mul_one _
  have h_prod_lim : Tendsto (fun ρ : ℝ ↦ ρ ^ (α - 1) * laplaceInv μ ρ) atTop
      (𝓝 (a * Real.Gamma (α - 1))) := by
    have h_sum := hF_dom.add h_rem_zero
    rw [add_zero] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    linarith [h_split_eq ρ hρ]
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (mul_pos hb_pos (Real.rpow_pos_of_pos hρ (-(α - 1)))).ne'
  · have h_div := h_prod_lim.div_const (a * Real.Gamma (α - 1))
    rw [div_self hb_pos.ne'] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    dsimp only [Pi.div_apply]
    rw [Real.rpow_neg hρ.le]
    field_simp [hb_pos.ne', (Real.rpow_pos_of_pos hρ (α - 1)).ne']

/-- Tail quantile asymptotic `main.tex:289` for polynomial-tail densities:
$g(p) \sim \frac{|\log p|}{\alpha - 1}$ as $p \to 0^+$. -/
theorem tailQuantile_polyTail_isEquivalent {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ y > 0, 0 ≤ q y)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0)))
    {a α : ℝ} (ha : 0 < a) (hα : 1 < α)
    (hq_asymp : q ~[atTop] fun y : ℝ ↦ a * y ^ (-α)) :
    tailQuantile μ ~[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ |Real.log p| / (α - 1) := by
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hb_pos : 0 < a * Real.Gamma (α - 1) := mul_pos ha (Real.Gamma_pos_of_pos hα1_pos)
  exact tailQuantile_isEquivalent_rpow μ (polyTail_measure_Ioi_pos hq_meas hμ_eq) hb_pos hα1_pos
    (laplaceInv_polyTail_isEquivalent hq_meas hq_nonneg hμ_eq ha hα hq_asymp)

/-- Slow variation at $0^+$ of $g(p)$ for polynomial-tail densities. -/
theorem tailQuantile_polyTail_isSlowlyVaryingAtZero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ} (hq_meas : Measurable q) (hq_nonneg : ∀ y > 0, 0 ≤ q y)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0)))
    {a α : ℝ} (ha : 0 < a) (hα : 1 < α)
    (hq_asymp : q ~[atTop] fun y : ℝ ↦ a * y ^ (-α)) :
    IsSlowlyVaryingAtZero (tailQuantile μ) :=
  isSlowlyVaryingAtZero_of_isEquivalent (isSlowlyVaryingAtZero_abs_log_div (sub_pos.mpr hα))
    (tailQuantile_polyTail_isEquivalent hq_meas hq_nonneg hμ_eq ha hα hq_asymp)

end Papers.arxiv_2205_01199
