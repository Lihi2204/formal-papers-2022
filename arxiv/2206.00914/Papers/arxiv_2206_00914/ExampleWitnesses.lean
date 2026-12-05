module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.Examples
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Non-Vacuity Witnesses for Concrete Models and Cutoff Interactions

This module provides concrete non-degenerate joint witnesses instantiating:
- `ovScaledMomentumBalance_witness`: Section 5.1 finite-`ε` momentum balance on
  `triangularKernel 1` and `bandoOptimalSpeed`.
- `genFTLRefInteraction_cutoff_eq_weak_witness`: Section 4 strong-to-weak cutoff change of
  variables on `genFTLRefInteraction 1 1` and `nonMonokineticHeadwayDist 1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : 0 < Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y := by
    have hs := Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
    rw [Real.sinh_sub] at hs
    linarith
  linarith


private lemma ovGain_intervalIntegrable {a vOpt : ℝ} (ha1 : a < 1) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g (ovInverseVel a vOpt v))
      volume 0 1 := by
  have h1ane : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hg_int : Integrable ((Icc (0 : ℝ) 1).indicator g) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg).congr_set_ae
      Ioc_ae_eq_Icc.symm).integrable_indicator measurableSet_Icc
  have h1 := (hg_int.intervalIntegrable
    (a := -a * vOpt / (1 - a)) (b := (1 - a * vOpt) / (1 - a))).comp_mul_left
    (c := 1 / (1 - a))
  have hlo : (-a * vOpt / (1 - a)) / (1 / (1 - a)) = -a * vOpt := by field_simp [h1ane]
  have hhi : ((1 - a * vOpt) / (1 - a)) / (1 / (1 - a)) = 1 - a * vOpt := by field_simp [h1ane]
  rw [hlo, hhi] at h1
  have h2 := h1.comp_sub_right (a * vOpt)
  have h0' : -a * vOpt + a * vOpt = 0 := by ring
  have h1' : (1 - a * vOpt) + a * vOpt = 1 := by ring
  rw [h0', h1'] at h2
  have h3 := h2.const_mul (1 / (1 - a))
  have heq :
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g ((1 / (1 - a)) * (v - a * vOpt))) =
      (fun v ↦ (1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator g (ovInverseVel a vOpt v)) := by
    ext v; congr 2; simp only [ovInverseVel_apply]; field_simp [h1ane]; ring
  rw [heq] at h3
  exact h3

private lemma bandoOptimalSpeed_measurable : Measurable bandoOptimalSpeed := by
  have htanh : Measurable Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').measurable
  exact (htanh.comp (measurable_const.div (measurable_const.add measurable_id))).div_const _

private lemma integrable_of_bounded_Icc {f : ℝ → ℝ} {M : ℝ} (hm : Measurable f)
    (hsupp : ∀ x : ℝ, x ∉ Icc (0 : ℝ) 1 → f x = 0) (hbnd : ∀ x : ℝ, ‖f x‖ ≤ M) :
    Integrable f volume := by
  have hsub : Function.support f ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
    by_contra fun hnot ↦ hx (hsupp x hnot)
  rw [← integrableOn_iff_integrable_of_support_subset hsub]
  exact Measure.integrableOn_of_bounded (by simp [Real.volume_Icc])
    hm.aestronglyMeasurable (M := M) (ae_of_all _ hbnd)

private lemma bandoOptimalSpeed_lt_two_thirds {ρ : ℝ} (hρ : 1 ≤ ρ) :
    bandoOptimalSpeed ρ < 2 / 3 := by
  have ht_le : Real.tanh (1 / (1 + ρ)) ≤ Real.tanh (1 / 2) :=
    strictMono_tanh.monotone (by rw [div_le_div_iff₀ (by linarith) two_pos]; linarith)
  have ht1_pos : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half_sq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have ht_half_eq : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, ← hexp_half_sq]
    field_simp [(Real.exp_pos _).ne']
  have ht_half_lt : Real.tanh (1 / 2) < 1 / 2 := by
    rw [ht_half_eq, div_lt_iff₀ (by linarith)]; linarith
  have ht1_eq : Real.tanh 1 = (Real.exp 1 ^ 2 - 1) / (Real.exp 1 ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [(Real.exp_pos 1).ne']
  have ht1_gt : (3 / 4 : ℝ) < Real.tanh 1 := by
    rw [ht1_eq, lt_div_iff₀ (by positivity)]
    have hsq : (7.29 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    linarith
  rw [bandoOptimalSpeed_def]
  calc
    Real.tanh (1 / (1 + ρ)) / Real.tanh 1 ≤ Real.tanh (1 / 2) / Real.tanh 1 :=
      div_le_div_of_nonneg_right ht_le ht1_pos.le
    _ < (1 / 2) / (3 / 4) := by
      rw [div_lt_div_iff₀ ht1_pos (by norm_num)]
      nlinarith [ht_half_lt, ht1_gt, tanh_nonneg_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = 2 / 3 := by norm_num

/-- Non-degenerate joint witness instantiating `ovScaledMomentumBalance` on the triangular kernel
`triangularKernel 1`, Bando optimal speed `bandoOptimalSpeed`, `a = 1 / 2`, `ε = 1`, `x₀ = 0`,
`t₀ = 0`, and non-monokinetic initial profile `g(x, v) = (2 + cos x)(2 v)`. -/
theorem ovScaledMomentumBalance_witness :
    let B := triangularKernel 1
    let V := bandoOptimalSpeed
    let a : ℝ := 1 / 2
    let eps : ℝ := 1
    let g : ℝ → ℝ → ℝ := fun x v ↦ (2 + Real.cos x) * (2 * v)
    let fEps : ℝ → ℝ → ℝ → ℝ := fun x v t ↦
      g x v + t * (ovKineticOperator B V a g x v - v * deriv (fun z ↦ g z v) x)
    velDensity (fun y v ↦ fEps y v 0) 0 = 3 ∧
      velMeanSpeed (fun y v ↦ fEps y v 0) 0 = 2 / 3 ∧
      velEnergy (fun y v ↦ fEps y v 0) 0 = 1 / 2 ∧
      deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) 0) 0 +
          deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v 0) y) 0 =
        (a / (2 * eps)) * velDensity (fun y v ↦ fEps y v 0) 0 *
          ((convolution (reflectKernel B)
              (fun y ↦ velDensity (fun z v ↦ fEps z v 0) y *
                V (velDensity (fun z v ↦ fEps z v 0) y))
              (ContinuousLinearMap.mul ℝ ℝ) volume) 0 -
           (convolution (reflectKernel B)
              (fun y ↦ velDensity (fun z v ↦ fEps z v 0) y)
              (ContinuousLinearMap.mul ℝ ℝ) volume) 0 *
             velMeanSpeed (fun y v ↦ fEps y v 0) 0) ∧
      deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) 0) 0 +
        deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v 0) y) 0 ≠ 0 := by
  intro B V a eps g fEps
  have hB : IsForwardLookingKernel B 1 1 := (triangularKernel_isForwardLookingKernel zero_lt_one).1
  have hV : IsOptimalSpeed V := bandoOptimalSpeed_isOptimalSpeed
  have hf_t0 : (fun y w ↦ fEps y w 0) = g := by ext y w; simp [fEps]
  have hρ_eq : ∀ y : ℝ, velDensity g y = 2 + Real.cos y := fun y ↦ by
    rw [velDensity_def]
    have hfun : (fun v ↦ g y v) = (fun v ↦ (2 * (2 + Real.cos y)) * v) := by
      ext v; simp only [g]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  have hρ_ge_one : ∀ y : ℝ, 1 ≤ velDensity g y := fun y ↦ by
    rw [hρ_eq y]; linarith [Real.neg_one_le_cos y]
  have hρ_le_three : ∀ y : ℝ, velDensity g y ≤ 3 := fun y ↦ by
    rw [hρ_eq y]; linarith [Real.cos_le_one y]
  have hρ_nn : ∀ xStar : ℝ, 0 ≤ velDensity (fun y w ↦ fEps y w 0) xStar := fun xStar ↦ by
    rw [hf_t0]; linarith [hρ_ge_one xStar]
  have hρ0 : velDensity (fun y w ↦ fEps y w 0) 0 = 3 := by
    rw [hf_t0, hρ_eq 0, Real.cos_zero]; norm_num
  have hmom0 : velMomentum (fun y w ↦ fEps y w 0) 0 = 2 := by
    rw [hf_t0, velMomentum_def]
    have hfun : (fun v ↦ v * g 0 v) = (fun v ↦ 6 * v ^ 2) := by ext v; simp [g]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hsec0 : velSecondMoment (fun y w ↦ fEps y w 0) 0 = 3 / 2 := by
    rw [hf_t0, velSecondMoment_def]
    have hfun : (fun v ↦ v ^ 2 * g 0 v) = (fun v ↦ 6 * v ^ 3) := by ext v; simp [g]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hu0 : velMeanSpeed (fun y w ↦ fEps y w 0) 0 = 2 / 3 := by rw [velMeanSpeed_def, hmom0, hρ0]
  have hE0 : velEnergy (fun y w ↦ fEps y w 0) 0 = 1 / 2 := by
    rw [velEnergy_def, hsec0, hρ0]; norm_num
  have hρx : velDensity (fun y w ↦ fEps y w 0) 0 ≠ 0 := by rw [hρ0]; norm_num
  have hdg : ∀ y v : ℝ, HasDerivAt (fun z ↦ g z v) ((-Real.sin y) * (2 * v)) y := fun y v ↦ by
    simpa only [zero_add] using ((Real.hasDerivAt_cos y).const_add 2).mul_const (2 * v)
  have hdg0 : ∀ v : ℝ, deriv (fun z ↦ g z v) 0 = 0 := fun v ↦ by simpa using (hdg 0 v).deriv
  let K : ℝ → ℝ → ℝ → ℝ := fun v xStar vStar ↦
    B (xStar - 0) * ((1 / (1 - a)) *
      (Icc (0 : ℝ) 1).indicator (g 0) (ovInverseVel a (V (velDensity g xStar)) v) *
        g xStar vStar - g 0 v * g xStar vStar)
  have hρ_cont : Continuous (fun y ↦ velDensity g y) := by
    rw [show velDensity g = fun y ↦ 2 + Real.cos y from funext hρ_eq]
    exact continuous_const.add Real.continuous_cos
  have hK_meas : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.1.2 p.2) := by
    have hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
      (continuous_const.add (Real.continuous_cos.comp continuous_fst)).mul
        (continuous_const.mul continuous_snd)
    have hv : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
    have hx : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := measurable_snd.comp measurable_fst
    have hVρ : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ V (velDensity g p.1.2)) :=
      bandoOptimalSpeed_measurable.comp (hρ_cont.measurable.comp hx)
    have hinv : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
        ovInverseVel a (V (velDensity g p.1.2)) p.1.1) := by
      simp only [ovInverseVel_apply]; exact hv.sub (measurable_const.mul (hVρ.sub hv))
    have hg0 : Measurable (g 0) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).measurable
    have hgStar : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.2 p.2) :=
      hg_cont.measurable.comp (hx.prodMk measurable_snd)
    exact (hB.2.2.1.comp (hx.sub measurable_const)).mul
      (((measurable_const.mul ((hg0.indicator measurableSet_Icc).comp hinv)).mul hgStar).sub
        ((hg0.comp hv).mul hgStar))
  have hJ_sm :
      StronglyMeasurable (fun p : ℝ × ℝ ↦ ∫ vStar in (0 : ℝ)..1, K p.1 p.2 vStar) := by
    rw [show (fun p : ℝ × ℝ ↦ ∫ vStar in (0 : ℝ)..1, K p.1 p.2 vStar) =
        fun p : ℝ × ℝ ↦ ∫ vStar in Ioc (0 : ℝ) 1, K p.1 p.2 vStar from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    exact hK_meas.stronglyMeasurable.integral_prod_right'
  have hQ_sm : StronglyMeasurable (fun v : ℝ ↦ ovKineticOperator B V a g 0 v) := by
    rw [show (fun v : ℝ ↦ ovKineticOperator B V a g 0 v) =
        fun v ↦ (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, K v xStar vStar from
      funext fun v ↦ ovKineticOperator_def B V a g 0 v]
    exact hJ_sm.integral_prod_right'.const_mul _
  have hK_zero : ∀ v xStar vStar : ℝ, xStar ∉ Icc (0 : ℝ) 1 → K v xStar vStar = 0 := by
    intro v xStar vStar hx
    have hB0 : B (xStar - 0) = 0 := hB.2.2.2.2.1 (xStar - 0) (by simpa using hx)
    simp only [K, hB0, zero_mul]
  have hg_le : ∀ xStar y : ℝ, y ∈ Icc (0 : ℝ) 1 → |g xStar y| ≤ 6 := by
    intro xStar y hy
    rw [show g xStar y = (2 + Real.cos xStar) * (2 * y) from rfl, abs_mul]
    have h1 : |2 + Real.cos xStar| ≤ 3 :=
      abs_le.mpr ⟨by linarith [Real.neg_one_le_cos xStar], by linarith [Real.cos_le_one xStar]⟩
    have h2 : |2 * y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hK_le : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ xStar : ℝ, ∀ vStar ∈ Ioc (0 : ℝ) 1,
      ‖K v xStar vStar‖ ≤ 108 := by
    intro v hv xStar vStar hvStar
    rw [Real.norm_eq_abs, abs_mul]
    have hB1 : |B (xStar - 0)| ≤ 1 := by
      rw [abs_of_nonneg (hB.2.2.2.1 _)]; exact hB.2.2.2.2.2 _
    have hind_le : |(Icc (0 : ℝ) 1).indicator (g 0)
        (ovInverseVel a (V (velDensity g xStar)) v)| ≤ 6 := by
      by_cases hy : ovInverseVel a (V (velDensity g xStar)) v ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy]; exact hg_le 0 _ hy
      · rw [Set.indicator_of_notMem hy, abs_zero]; norm_num
    have h1 := mul_le_mul hind_le (hg_le xStar vStar ⟨hvStar.1.le, hvStar.2⟩)
      (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (hg_le 0 v ⟨hv.1.le, hv.2⟩)
      (hg_le xStar vStar ⟨hvStar.1.le, hvStar.2⟩) (abs_nonneg _) (by norm_num)
    have ha2 : |1 / (1 - a)| = 2 := by dsimp [a]; norm_num
    have hterm : |1 / (1 - a) * (Icc (0 : ℝ) 1).indicator (g 0)
          (ovInverseVel a (V (velDensity g xStar)) v) * g xStar vStar -
        g 0 v * g xStar vStar| ≤ 108 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (1 / (1 - a) * _) (g xStar vStar), abs_mul (1 / (1 - a)), abs_mul (g 0 v), ha2,
        mul_assoc]
      linarith
    exact (mul_le_mul hB1 hterm (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hJ_le : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ xStar : ℝ,
      ‖∫ vStar in (0 : ℝ)..1, K v xStar vStar‖ ≤ 108 := fun v hv xStar ↦ by
    simpa [abs_one, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 108) fun vStar hvStar ↦
        hK_le v hv xStar vStar (by rwa [Set.uIoc_of_le zero_le_one] at hvStar)
  have hJ_zero : ∀ v xStar : ℝ, xStar ∉ Icc (0 : ℝ) 1 →
      (∫ vStar in (0 : ℝ)..1, K v xStar vStar) = 0 := fun v xStar hx ↦ by
    simp [hK_zero v xStar _ hx]
  have hQ_le : ∀ v ∈ Ioc (0 : ℝ) 1, ‖ovKineticOperator B V a g 0 v‖ ≤ 54 := by
    intro v hv
    rw [ovKineticOperator_def]
    have hind : (fun xStar ↦ ∫ vStar in (0 : ℝ)..1, K v xStar vStar) =
        (Icc (0 : ℝ) 1).indicator (fun xStar ↦ ∫ vStar in (0 : ℝ)..1, K v xStar vStar) := by
      ext xStar
      by_cases hx : xStar ∈ Icc (0 : ℝ) 1 <;> simp [hx, hJ_zero v xStar]
    have heq : (∫ xStar : ℝ, ∫ vStar in (0 : ℝ)..1, K v xStar vStar) =
        ∫ xStar in (0 : ℝ)..1, ∫ vStar in (0 : ℝ)..1, K v xStar vStar := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc, ← hind]
    have hnorm : ‖∫ xStar in (0 : ℝ)..1, ∫ vStar in (0 : ℝ)..1, K v xStar vStar‖ ≤ 108 := by
      simpa [abs_one, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := 108) fun xStar _ ↦ hJ_le v hv xStar
    rw [norm_mul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, heq]
    linarith
  have hdt_eq : ∀ v τ : ℝ, deriv (fun τ' ↦ fEps 0 v τ') τ = ovKineticOperator B V a g 0 v := by
    intro v τ
    have hd : HasDerivAt (fun τ' ↦ fEps 0 v τ')
        (ovKineticOperator B V a g 0 v - v * deriv (fun z ↦ g z v) 0) τ := by
      simpa [fEps] using ((hasDerivAt_id τ).mul_const
        (ovKineticOperator B V a g 0 v - v * deriv (fun z ↦ g z v) 0)).const_add (g 0 v)
    rw [hd.deriv, hdg0 v, mul_zero, sub_zero]
  have hf_t_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps 0 v τ) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun τ ↦ by
      rw [show (fun v ↦ fEps 0 v τ) = fun v ↦ g 0 v + τ * ovKineticOperator B V a g 0 v from
        funext fun v ↦ by simp [fEps, hdg0 v]]
      exact (continuous_const.mul (continuous_const.mul
        continuous_id)).aestronglyMeasurable.add (hQ_sm.aestronglyMeasurable.const_mul τ)
  have hf0 : IntervalIntegrable (fun v ↦ fEps 0 v 0) volume 0 1 := by
    rw [show (fun v ↦ fEps 0 v 0) = g 0 from funext fun v ↦ by simp [fEps]]
    exact (continuous_const.mul (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hdt_meas : AEStronglyMeasurable (fun v ↦ deriv (fun τ ↦ fEps 0 v τ) 0)
      (volume.restrict (Ioc 0 1)) := by
    simp_rw [hdt_eq]; exact hQ_sm.aestronglyMeasurable
  have hdt_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ (univ : Set ℝ), ‖deriv (fun τ' ↦ fEps 0 v τ') τ‖ ≤ (54 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    intro τ _; rw [hdt_eq v τ]; exact hQ_le v hv
  have hdt_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ τ ∈ (univ : Set ℝ), DifferentiableAt ℝ (fun τ' ↦ fEps 0 v τ') τ :=
    ae_of_all _ fun v τ _ ↦ by
      simp [fEps]
  have hx_meas : ∀ᶠ y in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun v ↦ fEps y v 0) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun y ↦ by
      rw [show (fun v ↦ fEps y v 0) = g y from funext fun v ↦ by simp [fEps]]
      exact (continuous_const.mul (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hdx_eq : ∀ y v : ℝ, deriv (fun z ↦ fEps z v 0) y = (-Real.sin y) * (2 * v) := by
    intro y v
    simp only [fEps, zero_mul, add_zero]
    exact (hdg y v).deriv
  have hdx_meas : AEStronglyMeasurable (fun v ↦ deriv (fun z ↦ fEps z v 0) 0)
      (volume.restrict (Ioc 0 1)) := by
    simp_rw [hdx_eq, Real.sin_zero, neg_zero, zero_mul]; exact aestronglyMeasurable_const
  have hdx_bound : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ (univ : Set ℝ), ‖deriv (fun z ↦ fEps z v 0) y‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    intro y _
    rw [hdx_eq y v, Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_mul (Real.abs_sin_le_one y) (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdx_diff : ∀ᵐ v ∂(volume.restrict (Ioc 0 1)),
      ∀ y ∈ (univ : Set ℝ), DifferentiableAt ℝ (fun z ↦ fEps z v 0) y :=
    ae_of_all _ fun v y _ ↦ by
      simp only [fEps, zero_mul, add_zero]; exact (hdg y v).differentiableAt
  have hgain : ∀ xStar : ℝ, IntervalIntegrable (fun v ↦ v * ((1 / (1 - a)) *
      (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
        (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w 0) xStar)) v))) volume 0 1 := by
    intro xStar; rw [hf_t0]
    exact (ovGain_intervalIntegrable (by norm_num : a < 1)
      (by simpa [hf_t0] using hf0)).continuousOn_mul continuousOn_id
  have hswap1 : Integrable (Function.uncurry fun v xStar : ℝ ↦ v * ∫ vStar in (0 : ℝ)..1,
      B (xStar - 0) * ((1 / (1 - a)) * (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
        (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w 0) xStar)) v) *
        fEps xStar vStar 0 - fEps 0 v 0 * fEps xStar vStar 0))
      ((volume.restrict (uIoc 0 1)).prod volume) := by
    have hf0_row : (fun w ↦ fEps 0 w 0) = g 0 := funext fun w ↦ by simp [fEps]
    have hf_pt : ∀ y w : ℝ, fEps y w 0 = g y w := fun y w ↦ by simp [fEps]
    rw [hf_t0, hf0_row]; simp_rw [hf_pt]
    let μ : Measure (ℝ × ℝ) := (volume.restrict (uIoc (0 : ℝ) 1)).prod volume
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 * ∫ vStar in (0 : ℝ)..1, K p.1 p.2 vStar
    change Integrable F μ
    have hsupp : Function.support F ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun p hp ↦ ⟨mem_univ _,
      by_contra fun hx ↦ hp (by simp [F, hJ_zero p.1 p.2 hx])⟩
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    have hfin : μ (univ ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.prod_prod, Measure.restrict_apply_univ, uIoc_of_le zero_le_one,
        Real.volume_Ioc, Real.volume_Icc]
      norm_num
    refine Measure.integrableOn_of_bounded hfin
      (measurable_fst.stronglyMeasurable.mul hJ_sm).aestronglyMeasurable (M := 108) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Ioc (0 : ℝ) 1 := by
      rw [← uIoc_of_le zero_le_one]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ae_restrict_of_ae hae] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩) (hJ_le p.1 hp p.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hswap2 : ∀ xStar : ℝ, Integrable (fun p : ℝ × ℝ ↦ p.1 * (B (xStar - 0) * ((1 / (1 - a)) *
      (Icc (0 : ℝ) 1).indicator (fun w ↦ fEps 0 w 0)
        (ovInverseVel a (V (velDensity (fun y w ↦ fEps y w 0) xStar)) p.1) *
        fEps xStar p.2 0 - fEps 0 p.1 0 * fEps xStar p.2 0)))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    intro xStar
    have hf0_row : (fun w ↦ fEps 0 w 0) = g 0 := funext fun w ↦ by simp [fEps]
    have hf_pt : ∀ y w : ℝ, fEps y w 0 = g y w := fun y w ↦ by simp [fEps]
    rw [hf_t0, hf0_row]; simp_rw [hf_pt]
    let ν : Measure (ℝ × ℝ) :=
      (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))
    let G : ℝ × ℝ → ℝ := fun p ↦ p.1 * K p.1 xStar p.2
    change Integrable G ν
    have hG_m : Measurable G := measurable_fst.mul
      (hK_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have hfin : ν univ ≠ ⊤ := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num
    rw [← integrableOn_univ]
    refine Measure.integrableOn_of_bounded hfin hG_m.aestronglyMeasurable (M := 108) ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂ν, p.1 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂ν, p.2 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ae_restrict_of_ae (hae1.and hae2)] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [hp1.1], hp1.2⟩) (hK_le p.1 hp1 xStar p.2 hp2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hInt1 : Integrable (fun xStar ↦ B (xStar - 0) * velDensity (fun y w ↦ fEps y w 0) xStar *
      V (velDensity (fun y w ↦ fEps y w 0) xStar)) volume := by
    rw [hf_t0]
    refine integrable_of_bounded_Icc (M := 3)
      (((hB.2.2.1.comp (measurable_id.sub measurable_const)).mul hρ_cont.measurable).mul
        (bandoOptimalSpeed_measurable.comp hρ_cont.measurable))
      (fun xStar hx ↦ by
        have hB0 : B (xStar - 0) = 0 := hB.2.2.2.2.1 (xStar - 0) (by simpa using hx)
        rw [hB0, zero_mul, zero_mul])
      (fun xStar ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hB.2.2.2.1 _)]
        have hρnn : 0 ≤ velDensity g xStar := by linarith [hρ_ge_one xStar]
        have hVm := hV (velDensity g xStar) hρnn
        rw [abs_of_nonneg hρnn, abs_of_nonneg hVm.1]
        have h1 : B (xStar - 0) * velDensity g xStar ≤ 3 :=
          (mul_le_mul (hB.2.2.2.2.2 _) (hρ_le_three xStar) hρnn zero_le_one).trans_eq
            (by norm_num)
        exact (mul_le_mul h1 hVm.2 hVm.1 (by norm_num)).trans_eq (mul_one _))
  have hInt2 : Integrable
      (fun xStar ↦ B (xStar - 0) * velDensity (fun y w ↦ fEps y w 0) xStar) volume := by
    rw [hf_t0]
    refine integrable_of_bounded_Icc (M := 3)
      ((hB.2.2.1.comp (measurable_id.sub measurable_const)).mul hρ_cont.measurable)
      (fun xStar hx ↦ by
        have hB0 : B (xStar - 0) = 0 := hB.2.2.2.2.1 (xStar - 0) (by simpa using hx)
        rw [hB0, zero_mul])
      (fun xStar ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.2.2.1 _)]
        have hρnn : 0 ≤ velDensity g xStar := by linarith [hρ_ge_one xStar]
        rw [abs_of_nonneg hρnn]
        exact (mul_le_mul (hB.2.2.2.2.2 _) (hρ_le_three xStar) hρnn zero_le_one).trans_eq
          (by norm_num))
  have hpde : ∀ v ∈ Ioc (0 : ℝ) 1,
      deriv (fun τ ↦ fEps 0 v τ) 0 + v * deriv (fun y ↦ fEps y v 0) 0 =
        (1 / eps) * ovKineticOperator B V a (fun y w ↦ fEps y w 0) 0 v := fun v _ ↦ by
    rw [hdt_eq v 0, hdx_eq 0 v, Real.sin_zero, neg_zero, zero_mul, mul_zero, add_zero, hf_t0]
    dsimp [eps]; ring
  have hbal := ovScaledMomentumBalance fEps (by norm_num : 0 ≤ a) (by norm_num : a < 1)
    (by norm_num : eps ≠ 0) hV hρ_nn hρx univ_mem hf_t_meas hf0 hdt_meas hdt_bound
    intervalIntegrable_const hdt_diff univ_mem hx_meas hdx_meas hdx_bound
    intervalIntegrable_const hdx_diff hgain hswap1 hswap2 hInt1 hInt2 hpde
  have hne0 : deriv (fun τ ↦ velMomentum (fun y v ↦ fEps y v τ) 0) 0 +
      deriv (fun y ↦ velSecondMoment (fun z v ↦ fEps z v 0) y) 0 ≠ 0 := by
    rw [hbal, hρ0, hu0]
    simp only [reflectKernel_convolution_apply]
    have hsub_int : (∫ xStar : ℝ, B (xStar - 0) * velDensity (fun z v ↦ fEps z v 0) xStar) *
          (2 / 3 : ℝ) - (∫ xStar : ℝ, B (xStar - 0) * (velDensity (fun z v ↦ fEps z v 0) xStar *
          V (velDensity (fun z v ↦ fEps z v 0) xStar))) =
        ∫ xStar : ℝ, B (xStar - 0) * velDensity g xStar * (2 / 3 - V (velDensity g xStar)) := by
      have h1' : (∫ xStar : ℝ, B (xStar - 0) * (velDensity (fun z v ↦ fEps z v 0) xStar *
            V (velDensity (fun z v ↦ fEps z v 0) xStar))) =
          ∫ xStar : ℝ, B (xStar - 0) * velDensity g xStar * V (velDensity g xStar) := by
        rw [hf_t0]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      have h2' : (∫ xStar : ℝ, B (xStar - 0) * velDensity (fun z v ↦ fEps z v 0) xStar) *
            (2 / 3 : ℝ) = ∫ xStar : ℝ, B (xStar - 0) * velDensity g xStar * (2 / 3) := by
        rw [hf_t0, ← integral_mul_const]
      rw [h1', h2', ← integral_sub (by simpa [hf_t0] using hInt2.mul_const _)
        (by simpa [hf_t0] using hInt1)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    set c : ℝ := (2 / 3 - bandoOptimalSpeed 1) / 2
    have hc : 0 < c := by dsimp [c]; linarith [bandoOptimalSpeed_lt_two_thirds le_rfl]
    have hlow : (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ c) ≤
        fun xStar ↦ B (xStar - 0) * velDensity g xStar * (2 / 3 - V (velDensity g xStar)) := by
      intro xStar
      have hVle : V (velDensity g xStar) ≤ bandoOptimalSpeed 1 := by
        by_cases hle : velDensity g xStar = 1
        · rw [hle]
        · exact (bandoOptimalSpeed_strictAntiOn (by norm_num : (1 : ℝ) ∈ Ici 0)
            (show velDensity g xStar ∈ Ici 0 from zero_le_one.trans (hρ_ge_one xStar))
            (lt_of_le_of_ne (hρ_ge_one xStar) (Ne.symm hle))).le
      have hgap : 2 * c ≤ 2 / 3 - V (velDensity g xStar) := by dsimp [c]; linarith
      by_cases hx : xStar ∈ Icc (0 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hx]
        have hB_half : (1 / 2 : ℝ) ≤ B (xStar - 0) := by
          have hmem : xStar - 0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simp only [B, triangularKernel_def, hmem, ↓reduceIte]; linarith [hx.2]
        have h1 : (1 / 2 : ℝ) ≤ B (xStar - 0) * velDensity g xStar := by
          calc (1 / 2 : ℝ) = (1 / 2) * 1 := by ring
            _ ≤ B (xStar - 0) * velDensity g xStar :=
              mul_le_mul hB_half (hρ_ge_one xStar) zero_le_one (hB.2.2.2.1 _)
        calc c = (1 / 2) * (2 * c) := by ring
          _ ≤ (B (xStar - 0) * velDensity g xStar) * (2 / 3 - V (velDensity g xStar)) :=
            mul_le_mul h1 hgap (by linarith [hc])
              (mul_nonneg (hB.2.2.2.1 _) (by linarith [hρ_ge_one xStar]))
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (mul_nonneg (hB.2.2.2.1 _) (by linarith [hρ_ge_one xStar]))
          (by linarith [bandoOptimalSpeed_lt_two_thirds (hρ_ge_one xStar)])
    have hInt_diff : Integrable
        (fun xStar ↦ B (xStar - 0) * velDensity g xStar * (2 / 3 - V (velDensity g xStar)))
        volume := by
      have h2' : Integrable (fun xStar ↦ B (xStar - 0) * velDensity g xStar * (2 / 3)) volume := by
        simpa [hf_t0] using hInt2.mul_const (2 / 3 : ℝ)
      have h1' : Integrable (fun xStar ↦ B (xStar - 0) * velDensity g xStar *
          V (velDensity g xStar)) volume := by
        simpa [hf_t0, mul_assoc] using hInt1
      exact (h2'.sub h1').congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply, mul_sub])
    have hmono := integral_mono
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      hInt_diff hlow
    have heval : (∫ xStar : ℝ, (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ c) xStar) = c / 2 := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_const]
      norm_num; ring
    have hdiff_neg :
        (∫ xStar : ℝ, B (xStar - 0) * (velDensity (fun z v ↦ fEps z v 0) xStar *
            V (velDensity (fun z v ↦ fEps z v 0) xStar))) -
          (∫ xStar : ℝ, B (xStar - 0) * velDensity (fun z v ↦ fEps z v 0) xStar) *
            (2 / 3 : ℝ) < 0 := by linarith
    have hcoef_pos : 0 < (a / (2 * eps)) * 3 := by dsimp [a, eps]; norm_num
    exact (mul_neg_of_pos_of_neg hcoef_pos hdiff_neg).ne
  exact ⟨hρ0, hu0, hE0, hbal, hne0⟩


/-- Non-degenerate witness instantiating `genFTLRefInteraction_integral_mul_cutoff_eq_weak`
with `λ = 1 / 2`, `B = triangularKernel 1`, `f = nonMonokineticHeadwayDist 1`, `φ ≡ 1`, `x = 0`,
verifying all integrability and Fubini hypotheses and showing mass conservation (`∫ Q = 0`) for
a non-monokinetic headway distribution (`ρ = 1`, `E = 4 / 3`). -/
theorem genFTLRefInteraction_cutoff_eq_weak_witness :
    let B := triangularKernel 1
    let f := nonMonokineticHeadwayDist 1
    let lam : ℝ := 1 / 2
    headwayDensity f 0 = 1 ∧
      headwayEnergy f 0 = 4 / 3 ∧
      (∫ s in Ioi (0 : ℝ),
        (1 : ℝ) * genFTLCutoffOperator B (genFTLRefInteraction 1 1 lam)
          (genFTLRefInvS lam) (genFTLRefJac lam) lam f 0 s) =
        genFTLCutoffWeakOperator B (genFTLRefInteraction 1 1 lam) lam f (fun _ ↦ 1) 0 ∧
      (∫ s in Ioi (0 : ℝ),
        (1 : ℝ) * genFTLCutoffOperator B (genFTLRefInteraction 1 1 lam)
          (genFTLRefInvS lam) (genFTLRefJac lam) lam f 0 s) = 0 := by
  intro B f lam
  have hm := nonMonokineticHeadwayDist_moments (ρ₀ := 1) (x := 0) one_ne_zero
  have hlam0 : 0 < lam := by dsimp [lam]; norm_num
  have hlam1 : lam ≤ 1 := by dsimp [lam]; norm_num
  have hB : IsForwardLookingKernel B 1 1 := (triangularKernel_isForwardLookingKernel zero_lt_one).1
  let psi : ℝ → ℝ := genFTLRefInteraction 1 1 lam
  have hpsi_eq : psi = fun r ↦ (lam * r) / (1 + lam * r) := by
    ext r; simp only [psi, genFTLRefInteraction_def, Real.rpow_one]
  have hpsi_bounds : ∀ r : ℝ, 0 ≤ r → 0 ≤ psi r ∧ psi r < 1 := fun r hr ↦ by
    have hden : 0 < 1 + lam * r := by nlinarith
    rw [hpsi_eq]
    exact ⟨div_nonneg (mul_nonneg hlam0.le hr) hden.le, (div_lt_one hden).mpr (by linarith)⟩
  have hjac_ge : ∀ w ∈ Ioi (0 : ℝ), (1 / 2 : ℝ) ≤ genFTLRefJac lam w := fun w hw ↦ by
    have hw0 : 0 < w := hw
    have hmul : 0 ≤ lam * w := mul_nonneg hlam0.le hw0.le
    have hden : 1 ≤ (1 + lam * w) ^ 2 := by nlinarith
    have hd_le : genFTLRefDeriv lam w ≤ 1 / 2 := by
      rw [genFTLRefDeriv_def, div_le_iff₀ (by positivity)]; dsimp [lam]; nlinarith
    rw [genFTLRefJac_def, abs_of_pos (one_sub_genFTLRefDeriv_pos hlam0 hlam1 hw)]
    linarith
  have hf_def : ∀ y s : ℝ, f y s = if s ∈ Ioc (0 : ℝ) 2 then (1 / 2 : ℝ) else 0 := fun _ _ ↦ rfl
  have hf_bound : ∀ y s : ℝ, 0 ≤ f y s ∧ f y s ≤ 1 / 2 ∧ (s ∉ Ioc (0 : ℝ) 2 → f y s = 0) :=
    fun y s ↦ by
      rw [hf_def]
      by_cases hs : s ∈ Ioc (0 : ℝ) 2
      · simp [hs]
      · simp [hs]
  let gainFn : ℝ → ℝ → ℝ := fun s sStar ↦
    (if 0 ≤ s then 1 else 0) * (1 / genFTLRefJac lam (genFTLRefInvS lam s sStar)) *
      (Ioi (0 : ℝ)).indicator (f 0) (genFTLRefInvS lam s sStar)
  have hgain_bound : ∀ s sStar : ℝ, 0 ≤ gainFn s sStar ∧ gainFn s sStar ≤ 1 := by
    intro s sStar; dsimp only [gainFn]
    by_cases hw : genFTLRefInvS lam s sStar ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hw]
      have hj_pos : 0 < genFTLRefJac lam (genFTLRefInvS lam s sStar) := by linarith [hjac_ge _ hw]
      have hinvj_le : 1 / genFTLRefJac lam (genFTLRefInvS lam s sStar) ≤ 2 := by
        rw [div_le_iff₀ hj_pos]; linarith [hjac_ge _ hw]
      have hite_nn : 0 ≤ if 0 ≤ s then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hite_le : (if 0 ≤ s then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have hfb := hf_bound 0 (genFTLRefInvS lam s sStar)
      refine ⟨mul_nonneg (mul_nonneg hite_nn (div_nonneg zero_le_one hj_pos.le)) hfb.1, ?_⟩
      have h1 : (if 0 ≤ s then (1 : ℝ) else 0) *
          (1 / genFTLRefJac lam (genFTLRefInvS lam s sStar)) ≤ 2 := by
        nlinarith [div_nonneg zero_le_one hj_pos.le]
      nlinarith
    · rw [Set.indicator_of_notMem hw, mul_zero]; norm_num
  have hgain_supp : ∀ sStar ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioc (0 : ℝ) 3 →
      gainFn s sStar = 0 := by
    intro sStar hsStar s hs_pos hs_not
    have hs3 : 3 < s := by by_contra hle; exact hs_not ⟨hs_pos, not_lt.mp hle⟩
    dsimp only [gainFn]
    by_cases hw : genFTLRefInvS lam s sStar ∈ Ioi (0 : ℝ)
    · by_cases hw2 : genFTLRefInvS lam s sStar ∈ Ioc (0 : ℝ) 2
      · have hlt3 : s < 3 := by
          have h1 := hpsi_bounds sStar (le_of_lt hsStar)
          have h2 := hpsi_bounds (genFTLRefInvS lam s sStar) (le_of_lt hw)
          have hd : genFTLDirectHeadway psi (genFTLRefInvS lam s sStar) sStar = s :=
            genFTLRefInvS_right hlam0 hw
          have hlt : genFTLDirectHeadway psi (genFTLRefInvS lam s sStar) sStar < 3 := by
            rw [genFTLDirectHeadway_apply]; linarith [hw2.2, h1.2, h2.1]
          rw [hd] at hlt
          linarith
        linarith
      · rw [Set.indicator_of_mem hw, (hf_bound 0 _).2.2 hw2, mul_zero]
    · rw [Set.indicator_of_notMem hw, mul_zero]
  have hf_m : ∀ y : ℝ, Measurable (f y) := fun _ ↦
    measurable_const.ite measurableSet_Ioc measurable_const
  have hpsi_m : Measurable psi := by
    rw [hpsi_eq]
    exact (measurable_const.mul measurable_id).div
      (measurable_const.add (measurable_const.mul measurable_id))
  have hinv_m : Measurable (fun q : ℝ × ℝ ↦ genFTLRefInvS lam q.1 q.2) := by
    have hu : Measurable (fun q : ℝ × ℝ ↦ q.1 - psi q.2) :=
      measurable_fst.sub (hpsi_m.comp measurable_snd)
    have hb : Measurable (fun q : ℝ × ℝ ↦ 1 - lam - lam * (q.1 - psi q.2)) :=
      measurable_const.sub (measurable_const.mul hu)
    exact Measurable.ite (measurableSet_lt measurable_const hu)
      (((hb.neg).add (Real.continuous_sqrt.measurable.comp
        ((hb.pow_const 2).add (measurable_const.mul hu)))).div_const _)
      measurable_const
  have hjac_m : Measurable (genFTLRefJac lam) :=
    continuous_abs.measurable.comp (measurable_const.sub (measurable_const.div
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const 2)))
  have hgainFn_m : Measurable (fun q : ℝ × ℝ ↦ gainFn q.1 q.2) :=
    ((Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const measurable_const).mul
      (measurable_const.div (hjac_m.comp hinv_m))).mul
      (((hf_m 0).indicator measurableSet_Ioi).comp hinv_m)
  have hdirect_m : Measurable (fun q : ℝ × ℝ ↦ genFTLDirectHeadway psi q.1 q.2) :=
    (measurable_fst.add (hpsi_m.comp measurable_snd)).sub (hpsi_m.comp measurable_fst)
  have hlossFn_m : Measurable (fun q : ℝ × ℝ ↦
      (if 0 ≤ genFTLDirectHeadway psi q.1 q.2 then (1 : ℝ) else 0) * f 0 q.1) :=
    (Measurable.ite (measurableSet_le measurable_const hdirect_m) measurable_const
      measurable_const).mul ((hf_m 0).comp measurable_fst)
  have hgain : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn (fun s ↦ (1 : ℝ) * gainFn s sStar)
      (Ioi (0 : ℝ)) volume := by
    intro sStar hsStar; simp_rw [one_mul]
    have hind : (Ioi (0 : ℝ)).indicator (fun s ↦ gainFn s sStar) =
        (Ioc (0 : ℝ) 3).indicator (fun s ↦ gainFn s sStar) := by
      ext s
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · by_cases hs3 : s ∈ Ioc (0 : ℝ) 3 <;> simp [hs0, hs3, hgain_supp sStar hsStar s]
      · have hs3 : s ∉ Ioc (0 : ℝ) 3 := fun h ↦ hs0 h.1
        simp [hs0, hs3]
    rw [← integrable_indicator_iff measurableSet_Ioi, hind,
      integrable_indicator_iff measurableSet_Ioc]
    exact Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
      (hgainFn_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (M := 1)
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgain_bound s sStar).1]
        exact (hgain_bound s sStar).2)
  have hloss : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn (fun s ↦ (1 : ℝ) *
      ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f 0 s)) (Ioi (0 : ℝ)) volume := by
    intro sStar _; simp_rw [one_mul]
    have hind : (Ioi (0 : ℝ)).indicator (fun s ↦
        (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) * f 0 s) =
        (Ioc (0 : ℝ) 2).indicator (fun s ↦
        (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) * f 0 s) := by
      ext s
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · by_cases hs2 : s ∈ Ioc (0 : ℝ) 2 <;> simp [hs0, hs2, (hf_bound 0 s).2.2]
      · have hs2 : s ∉ Ioc (0 : ℝ) 2 := fun h ↦ hs0 h.1
        simp [hs0, hs2]
    rw [← integrable_indicator_iff measurableSet_Ioi, hind,
      integrable_indicator_iff measurableSet_Ioc]
    refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc])
      (hlossFn_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (M := 1 / 2) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul]
    have hite : |(if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hfb : |f 0 s| ≤ 1 / 2 := by rw [abs_of_nonneg (hf_bound 0 s).1]; exact (hf_bound 0 s).2.1
    exact (mul_le_mul hite hfb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hpost : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn (fun s ↦
      (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * (1 : ℝ) * f 0 s)
      (Ioi (0 : ℝ)) volume := fun sStar hsStar ↦ by simpa [mul_one] using hloss sStar hsStar
  let K : ℝ → ℝ → ℝ → ℝ := fun s xStar sStar ↦
    B (xStar - 0) * (gainFn s sStar * f xStar sStar -
      (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f 0 s * f xStar sStar)
  have hK_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.1.2 p.2) := by
    have hs : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
    have hx : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := measurable_snd.comp measurable_fst
    have hfs : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.2 p.2) :=
      Measurable.ite (measurableSet_Ioc.preimage measurable_snd) measurable_const measurable_const
    exact (hB.2.2.1.comp (hx.sub measurable_const)).mul
      (((hgainFn_m.comp (hs.prodMk measurable_snd)).mul hfs).sub
        ((hlossFn_m.comp (hs.prodMk measurable_snd)).mul hfs))
  have hK_bound : ∀ s xStar sStar : ℝ, ‖K s xStar sStar‖ ≤ 3 / 4 := fun s xStar sStar ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hB1 : |B (xStar - 0)| ≤ 1 := by rw [abs_of_nonneg (hB.2.2.2.1 _)]; exact hB.2.2.2.2.2 _
    have hg := hgain_bound s sStar
    have h0 := hf_bound 0 s
    have hx := hf_bound xStar sStar
    have hite_nn : 0 ≤ if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    have hite_le : (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hdiff : |gainFn s sStar * f xStar sStar -
        (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f 0 s * f xStar sStar| ≤
          3 / 4 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hg.1 hx.1),
        abs_of_nonneg (mul_nonneg (mul_nonneg hite_nn h0.1) hx.1)]
      have h1 : gainFn s sStar * f xStar sStar ≤ 1 / 2 :=
        (mul_le_mul hg.2 hx.2.1 hx.1 zero_le_one).trans_eq (one_mul _)
      have h2a : (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) * f 0 s ≤ 1 / 2 :=
        (mul_le_mul hite_le h0.2.1 h0.1 zero_le_one).trans_eq (one_mul _)
      have h2 : (if 0 ≤ genFTLDirectHeadway psi s sStar then (1 : ℝ) else 0) * f 0 s *
          f xStar sStar ≤ 1 / 4 :=
        (mul_le_mul h2a hx.2.1 hx.1 (by norm_num)).trans_eq (by norm_num)
      linarith
    exact (mul_le_mul hB1 hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hK_zero_s : ∀ s xStar sStar : ℝ, 0 < s → s ∉ Ioc (0 : ℝ) 3 → 0 < sStar →
      K s xStar sStar = 0 := fun s xStar sStar hs0 hs3 hsStar0 ↦ by
    have hs2 : s ∉ Ioc (0 : ℝ) 2 := fun h ↦ hs3 ⟨h.1, h.2.trans (by norm_num)⟩
    simp [K, hgain_supp sStar hsStar0 s hs0 hs3, (hf_bound 0 s).2.2 hs2]
  have hK_zero_sStar : ∀ s xStar sStar : ℝ, sStar ∉ Ioc (0 : ℝ) 2 → K s xStar sStar = 0 :=
    fun s xStar sStar hsStar ↦ by simp [K, (hf_bound xStar sStar).2.2 hsStar]
  have hswap1 : Integrable (Function.uncurry fun s xStar : ℝ ↦
      (1 : ℝ) * ∫ sStar in Ioi (0 : ℝ), B (xStar - 0) * (gainFn s sStar * f xStar sStar -
        (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f 0 s * f xStar sStar))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
    let F : ℝ × ℝ → ℝ := fun p ↦ (1 : ℝ) * ∫ sStar in Ioi (0 : ℝ), K p.1 p.2 sStar
    change Integrable F μ
    have hF_sm : StronglyMeasurable F :=
      stronglyMeasurable_const.mul (hK_m.stronglyMeasurable.integral_prod_right')
    have hJ_eq : ∀ s xStar : ℝ, (∫ sStar in Ioi (0 : ℝ), K s xStar sStar) =
        ∫ sStar in (0 : ℝ)..2, K s xStar sStar := fun s xStar ↦ by
      have hind : (Ioi (0 : ℝ)).indicator (fun sStar ↦ K s xStar sStar) =
          (Ioc (0 : ℝ) 2).indicator (fun sStar ↦ K s xStar sStar) := by
        ext sStar
        by_cases h1 : sStar ∈ Ioi (0 : ℝ)
        · by_cases h2 : sStar ∈ Ioc (0 : ℝ) 2 <;> simp [h1, h2, hK_zero_sStar s xStar sStar]
        · have h2 : sStar ∉ Ioc (0 : ℝ) 2 := fun h ↦ h1 h.1; simp [h1, h2]
      rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hset : IntegrableOn F (Ioc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1) μ := by
      have hfin : μ (Ioc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1) ≠ ⊤ := by
        have hinter : Ioc (0 : ℝ) 3 ∩ Ioi 0 = Ioc 0 3 := inter_eq_left.mpr fun _ h ↦ h.1
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
          hinter, Real.volume_Ioc, Real.volume_Icc]
        norm_num
      refine Measure.integrableOn_of_bounded hfin hF_sm.aestronglyMeasurable (M := 3 / 2) ?_
      filter_upwards with p
      dsimp only [F]
      rw [Real.norm_eq_abs, one_mul, hJ_eq]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
        (C := 3 / 4) fun sStar _ ↦ hK_bound p.1 p.2 sStar).trans_eq (by norm_num)
    refine (hset.integrable_indicator (measurableSet_Ioc.prod measurableSet_Icc)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp1
    by_cases hmem : p ∈ Ioc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]; symm
      rw [mem_prod, not_and_or] at hmem
      rcases hmem with h1 | h2
      · have hzero : (∫ sStar in Ioi (0 : ℝ), K p.1 p.2 sStar) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun sStar hsStar ↦
            hK_zero_s p.1 p.2 sStar hp1 h1 hsStar
        simp [F, hzero]
      · have hB0 : B (p.2 - 0) = 0 := hB.2.2.2.2.1 (p.2 - 0) (by simpa using h2)
        have hzero : (∫ sStar in Ioi (0 : ℝ), K p.1 p.2 sStar) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun sStar _ ↦ ?_
          simp only [K, hB0, zero_mul]
        simp [F, hzero]
  have hswap2 : ∀ xStar : ℝ, Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (B (xStar - 0) *
      (gainFn p.1 p.2 * f xStar p.2 -
        (if 0 ≤ genFTLDirectHeadway psi p.1 p.2 then 1 else 0) * f 0 p.1 * f xStar p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro xStar
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let G : ℝ × ℝ → ℝ := fun p ↦ (1 : ℝ) * K p.1 xStar p.2
    change Integrable G ν
    have hG_m : Measurable G := measurable_const.mul
      (hK_m.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have hset : IntegrableOn G (Ioc (0 : ℝ) 3 ×ˢ Ioc (0 : ℝ) 2) ν := by
      have hfin : ν (Ioc (0 : ℝ) 3 ×ˢ Ioc (0 : ℝ) 2) ≠ ⊤ := by
        have hinter3 : Ioc (0 : ℝ) 3 ∩ Ioi 0 = Ioc 0 3 := inter_eq_left.mpr fun _ h ↦ h.1
        have hinter2 : Ioc (0 : ℝ) 2 ∩ Ioi 0 = Ioc 0 2 := inter_eq_left.mpr fun _ h ↦ h.1
        rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
          Measure.restrict_apply measurableSet_Ioc, hinter3, hinter2,
          Real.volume_Ioc, Real.volume_Ioc]
        norm_num
      exact Measure.integrableOn_of_bounded hfin hG_m.aestronglyMeasurable (M := 3 / 4)
        (ae_of_all _ fun p ↦ by
          dsimp only [G]; rw [Real.norm_eq_abs, one_mul]; exact hK_bound p.1 xStar p.2)
    refine (hset.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp1 hp2
    by_cases hmem : p ∈ Ioc (0 : ℝ) 3 ×ˢ Ioc (0 : ℝ) 2
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]; symm
      rw [mem_prod, not_and_or] at hmem
      rcases hmem with h1 | h2
      · simp [G, hK_zero_s p.1 xStar p.2 hp1 h1 hp2]
      · simp [G, hK_zero_sStar p.1 xStar p.2 h2]
  have hcov := genFTLRefInteraction_integral_mul_cutoff_eq_weak (B := B) (f := f) (φ := fun _ ↦ 1)
    (x := 0) hlam0 hlam1 hgain hloss hpost hswap1 hswap2
  have hzero : genFTLCutoffWeakOperator B (genFTLRefInteraction 1 1 lam) lam f (fun _ ↦ 1) 0 =
    0 := by
    simp [genFTLCutoffWeakOperator_def]
  exact ⟨hm.1, hm.2.2.1, hcov, hcov.trans hzero⟩


end Papers.arxiv_2206_00914
