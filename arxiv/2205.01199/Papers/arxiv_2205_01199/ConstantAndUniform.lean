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
public import Papers.arxiv_2205_01199.AsymptoticsHelpers
public import Papers.arxiv_2205_01199.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Special Random Assignment Process for Constant and Uniform Coefficient Distributions

This module formalizes Sections 3.1 and 3.4 of Lifshits and Tadevosian (`arXiv:2205.01199`):

1. **Constant $\gamma \equiv c$ ($c > 0$, Section 3.1)**:
   - $\Lambda(\rho) = \exp(-\rho / c)$,
   - $g(p) = \log(1 + c |\log p|) \sim \log |\log p|$ as $p \to 0^+$,
   - $g$ is slowly varying at $0^+$.
2. **Uniform $\gamma \sim U[0, 1]$ (Section 3.4)**:
   - $\Lambda(\rho) = \int_0^1 \exp(-\rho y^{-1})\, dy \sim \exp(-\rho) / \rho$
     as $\rho \to \infty$,
   - $g(p) \sim \log |\log p|$ as $p \to 0^+$,
   - $g$ is slowly varying at $0^+$.

## Main declarations

- `Papers.arxiv_2205_01199.laplaceInv_dirac`: exact Laplace transform
  $\Lambda(\rho) = \exp(-\rho / c)$ for $\gamma \equiv c > 0$.
- `Papers.arxiv_2205_01199.tailQuantile_dirac`: closed-form tail quantile
  $g(p) = \log(1 + c |\log p|)$ for $\gamma \equiv c > 0$ and $p \in (0, 1)$.
- `Papers.arxiv_2205_01199.tailQuantile_dirac_isEquivalent` and
  `Papers.arxiv_2205_01199.tailQuantile_dirac_isSlowlyVaryingAtZero`: small-$p$ asymptotic
  $g(p) \sim \log |\log p|$ and slow variation at $0^+$ in the constant case.
- `Papers.arxiv_2205_01199.laplaceInv_uniform_eq_integral` and
  `Papers.arxiv_2205_01199.laplaceInv_uniform_isEquivalent`: integral representation and
  $\Lambda(\rho) \sim \exp(-\rho) / \rho$ as $\rho \to \infty$ for $\gamma \sim U[0, 1]$.
- `Papers.arxiv_2205_01199.tailQuantile_uniform_isEquivalent` and
  `Papers.arxiv_2205_01199.tailQuantile_uniform_isSlowlyVaryingAtZero`: small-$p$ asymptotic
  $g(p) \sim \log |\log p|$ and slow variation at $0^+$ in the uniform case.

## Source correspondence

- `main.tex` lines 193–212 (Section 3.1, `\label{asymp_c}`) and
  lines 297–330 (Section 3.4, `\label{asymp_u}` at lines 320–323).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Section 3.1: Constant $\gamma \equiv c$ -/

/-- Laplace transform `main.tex:195` for a point mass $\gamma \equiv c > 0$:
$\Lambda(\rho) = \exp(-\rho / c)$. -/
theorem laplaceInv_dirac {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    laplaceInv (Measure.dirac c) ρ = Real.exp (-ρ / c) := by
  rw [laplaceInv_def, setIntegral_dirac,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_Ioi.mpr hc))), div_eq_mul_inv]

/-- Closed-form tail quantile `main.tex:206` for $\gamma \equiv c > 0$ and $p \in (0, 1)$:
$g(p) = \log(1 + c |\log p|)$. -/
theorem tailQuantile_dirac {c : ℝ} (hc : 0 < c) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    tailQuantile (Measure.dirac c) p = Real.log (1 + c * |Real.log p|) := by
  have hμ : 0 < (Measure.dirac c) (Set.Ioi 0) := by
    rw [Measure.dirac_apply_of_mem hc]
    exact zero_lt_one
  have hr_nonneg : 0 ≤ Real.log (1 + c * |Real.log p|) :=
    Real.log_nonneg (by linarith [mul_nonneg hc.le (abs_nonneg (Real.log p))])
  refine tailQuantile_eq_of_laplaceInv_eq (Measure.dirac c) hμ hr_nonneg ?_
  have hpos : 0 < 1 + c * |Real.log p| := by
    linarith [mul_nonneg hc.le (abs_nonneg (Real.log p))]
  rw [laplaceInv_dirac hc, Real.exp_log hpos, add_sub_cancel_left,
    neg_div, mul_div_cancel_left₀ _ hc.ne', abs_of_neg (Real.log_neg hp0 hp1), neg_neg,
    Real.exp_log hp0]

/-- Tail quantile asymptotic `main.tex:206` for $\gamma \equiv c > 0$:
$g(p) \sim \log |\log p|$ as $p \to 0^+$. -/
theorem tailQuantile_dirac_isEquivalent {c : ℝ} (hc : 0 < c) :
    tailQuantile (Measure.dirac c) ~[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ Real.log |Real.log p| := by
  have hμ : 0 < (Measure.dirac c) (Set.Ioi 0) := by
    rw [Measure.dirac_apply_of_mem hc]
    exact zero_lt_one
  have hL : laplaceInv (Measure.dirac c) ~[atTop]
      fun ρ : ℝ ↦ 1 * ρ ^ (0 : ℝ) * Real.exp (-c⁻¹ * ρ ^ (1 : ℝ)) := by
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    rw [laplaceInv_dirac hc, Real.rpow_zero, Real.rpow_one, one_mul, one_mul,
      div_eq_mul_inv, neg_mul, mul_comm, neg_mul]
  simpa using tailQuantile_isEquivalent_stretchedExp (Measure.dirac c) hμ
    zero_lt_one (inv_pos.mpr hc) zero_lt_one hL

/-- Slow variation at $0^+$ of $g(p)$ for constant $\gamma \equiv c > 0$. -/
theorem tailQuantile_dirac_isSlowlyVaryingAtZero {c : ℝ} (hc : 0 < c) :
    IsSlowlyVaryingAtZero (tailQuantile (Measure.dirac c)) :=
  isSlowlyVaryingAtZero_of_isEquivalent isSlowlyVaryingAtZero_log_abs_log
    (tailQuantile_dirac_isEquivalent hc)

/-! ### Section 3.4: Uniform $\gamma \sim U[0, 1]$ -/

/-- Integral representation `main.tex:303` for $\Lambda(\rho)$ when $\gamma \sim U[0, 1]$:
$\Lambda(\rho) = \int_0^1 \exp(-\rho y^{-1})\, dy$. -/
theorem laplaceInv_uniform_eq_integral (ρ : ℝ) :
    laplaceInv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ρ =
      ∫ y in Set.Ioo (0 : ℝ) 1, Real.exp (-ρ * y⁻¹) := by
  rw [laplaceInv_def, TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul, Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm,
    Set.Ioc_inter_Ioi, max_eq_left le_rfl, integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) := by
  have hconv := Real.GammaIntegral_convergent zero_lt_one
  refine hconv.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp

private lemma integral_exp_neg_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
  have h1 := Real.Gamma_eq_integral zero_lt_one
  rw [Real.Gamma_one] at h1
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp

private lemma laplaceInv_uniform_eq_shifted_integral {ρ : ℝ} (hρ : 0 < ρ) :
    laplaceInv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ρ =
      (Real.exp (-ρ) / ρ) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * ((1 + u / ρ) ^ 2)⁻¹ := by
  rw [laplaceInv_uniform_eq_integral]
  let f₁ : ℝ → ℝ := fun v ↦ v⁻¹
  have hf₁_img : f₁ '' Set.Ioi 1 = Set.Ioo (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo, f₁]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hv), inv_lt_one_of_one_lt₀ hv⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨y⁻¹, (one_lt_inv₀ hy0).mpr hy1, inv_inv y⟩
  have hf₁_inj : InjOn f₁ (Set.Ioi 1) := fun _ _ _ _ h ↦ inv_inj.mp h
  have hf₁_deriv : ∀ v ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt f₁ (-(v ^ 2)⁻¹) (Set.Ioi 1) v := by
    intro v hv
    exact (hasDerivAt_inv (zero_lt_one.trans hv).ne').hasDerivWithinAt
  have hcov1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf₁_deriv hf₁_inj
    (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹))
  rw [hf₁_img] at hcov1
  let f₂ : ℝ → ℝ := fun u ↦ 1 + u / ρ
  have hf₂_img : f₂ '' Set.Ioi 0 = Set.Ioi 1 := by
    ext v
    simp only [mem_image, mem_Ioi, f₂]
    constructor
    · rintro ⟨u, hu, rfl⟩
      linarith [div_pos hu hρ]
    · intro hv
      refine ⟨ρ * (v - 1), mul_pos hρ (sub_pos.mpr hv), ?_⟩
      field_simp [hρ.ne']
      ring
  have hf₂_inj : InjOn f₂ (Set.Ioi 0) := by
    intro u₁ _ u₂ _ h
    dsimp only [f₂] at h
    have hdiv : u₁ / ρ = u₂ / ρ := by linarith
    exact (div_left_inj₀ hρ.ne').mp hdiv
  have hf₂_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f₂ (ρ⁻¹) (Set.Ioi 0) u := by
    intro u _
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x / ρ) ρ⁻¹ u := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const ρ).const_add (1 : ℝ)
    exact hd.hasDerivWithinAt
  have hcov2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf₂_deriv hf₂_inj
    (fun v : ℝ ↦ |-(v ^ 2)⁻¹| • Real.exp (-ρ * (f₁ v)⁻¹))
  rw [hf₂_img] at hcov2
  rw [hcov1, hcov2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := hu
  have hv_pos : 0 < 1 + u / ρ := by linarith [div_pos hu_pos hρ]
  have habs1 : |-(f₂ u ^ 2)⁻¹| = ((1 + u / ρ) ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv_pos))]
  have habs2 : |ρ⁻¹| = ρ⁻¹ := abs_of_pos (inv_pos.mpr hρ)
  have hinv1 : (f₁ (f₂ u))⁻¹ = 1 + u / ρ := inv_inv (1 + u / ρ)
  have hexp : Real.exp (-ρ * (1 + u / ρ)) = Real.exp (-ρ) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hρ.ne']
    ring
  rw [habs2, habs1, hinv1, smul_eq_mul, smul_eq_mul, hexp, div_eq_mul_inv]
  ring

/-- Laplace transform asymptotic `main.tex:310` for $\gamma \sim U[0, 1]$:
$\Lambda(\rho) \sim \exp(-\rho) / \rho$ as $\rho \to \infty$. -/
theorem laplaceInv_uniform_isEquivalent :
    laplaceInv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ~[atTop]
      fun ρ : ℝ ↦ Real.exp (-ρ) / ρ := by
  have hdom : Tendsto (fun ρ : ℝ ↦
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * ((1 + u / ρ) ^ 2)⁻¹) atTop (𝓝 1) := by
    refine (tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-u))
      ?_ ?_ integrableOn_exp_neg_Ioi ?_).trans_eq (congrArg 𝓝 integral_exp_neg_Ioi)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
      exact (by fun_prop : Measurable fun u : ℝ ↦
        Real.exp (-u) * ((1 + u / ρ) ^ 2)⁻¹).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have hbase : 1 ≤ 1 + u / ρ := by linarith [div_pos hu_pos hρ]
      have hsq : 1 ≤ (1 + u / ρ) ^ 2 := by nlinarith
      have hinv_nonneg : 0 ≤ ((1 + u / ρ) ^ 2)⁻¹ :=
        inv_nonneg.mpr (zero_le_one.trans hsq)
      have hinv_le : ((1 + u / ρ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hinv_nonneg)]
      calc
        Real.exp (-u) * ((1 + u / ρ) ^ 2)⁻¹ ≤ Real.exp (-u) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
        _ = Real.exp (-u) := mul_one _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hdiv : Tendsto (fun ρ : ℝ ↦ u / ρ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hbase : Tendsto (fun ρ : ℝ ↦ 1 + u / ρ) atTop (𝓝 1) := by
        simpa using hdiv.const_add (1 : ℝ)
      have hinv : Tendsto (fun ρ : ℝ ↦ ((1 + u / ρ) ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using (hbase.pow 2).inv₀ (by norm_num)
      simpa using hinv.const_mul (Real.exp (-u))
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (div_pos (Real.exp_pos _) hρ).ne'
  · refine hdom.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    dsimp only [Pi.div_apply]
    rw [laplaceInv_uniform_eq_shifted_integral hρ,
      mul_div_cancel_left₀ _ (div_pos (Real.exp_pos _) hρ).ne']

/-- Tail quantile asymptotic `main.tex:320-323` (`\label{asymp_u}`) for $\gamma \sim U[0, 1]$:
$g(p) \sim \log |\log p|$ as $p \to 0^+$. -/
theorem tailQuantile_uniform_isEquivalent :
    tailQuantile (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ~[𝓝[>] (0 : ℝ)]
      fun p : ℝ ↦ Real.log |Real.log p| := by
  have hμ : 0 < TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Set.Ioi 0) := by
    have hici : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Set.Ici 0) = 1 := by
      rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one le_rfl]
      simp
    have hsing : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 {0} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hsub : ({(0 : ℝ)} ∩ Set.Ioc 0 1) ⊆ ({(0 : ℝ)} : Set ℝ) := Set.inter_subset_left
      have hvol : volume ({(0 : ℝ)} ∩ Set.Ioc 0 1) = 0 :=
        measure_mono_null hsub (measure_singleton (0 : ℝ))
      rw [hvol, mul_zero]
    have hunion : ({(0 : ℝ)} : Set ℝ) ∪ Set.Ioi 0 = Set.Ici 0 :=
      Set.singleton_union.trans Set.insert_Ioi
    rw [← hunion, measure_union (by simp) measurableSet_Ioi, hsing, zero_add] at hici
    rw [hici]
    exact zero_lt_one
  have hL : laplaceInv (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ~[atTop]
      fun ρ : ℝ ↦ 1 * ρ ^ (-1 : ℝ) * Real.exp (-1 * ρ ^ (1 : ℝ)) := by
    refine laplaceInv_uniform_isEquivalent.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [Real.rpow_neg_one, Real.rpow_one, one_mul, neg_one_mul, div_eq_mul_inv, mul_comm]
  simpa using tailQuantile_isEquivalent_stretchedExp
    (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) hμ zero_lt_one zero_lt_one zero_lt_one hL

/-- Slow variation at $0^+$ of $g(p)$ for uniform $\gamma \sim U[0, 1]$. -/
theorem tailQuantile_uniform_isSlowlyVaryingAtZero :
    IsSlowlyVaryingAtZero (tailQuantile (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)) :=
  isSlowlyVaryingAtZero_of_isEquivalent isSlowlyVaryingAtZero_log_abs_log
    tailQuantile_uniform_isEquivalent

end Papers.arxiv_2205_01199
