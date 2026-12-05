/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.GlobalNegInnerKernel
public import Papers.arxiv_2208_11864.LuxemburgNormAPI

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Global Nonpositive-Inner-Product ($b \le 0$) Potential Boundedness

Formalizes the modular and Luxemburg norm boundedness of the global nonpositive-inner-product part
of the Gaussian Riesz potential on $L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$ from Section 2 (lines
783–807) of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».globalNegInnerOp`,
  `Papers.«arxiv-2208.11864».global_neg_inner_potential_modular_bound`,
  `Papers.«arxiv-2208.11864».global_neg_inner_potential_bounded`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 783–807 (`\label{desint}` and downstream global $b \le 0$ bound):
    `globalNegInnerOp`, `global_neg_inner_potential_modular_bound`,
    `global_neg_inner_potential_bounded`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set Filter

section GlobalNegativeInnerPotential

/-- Global nonpositive-inner-product part of the Gaussian Riesz potential:
$\int_{B_h(x)^c \cap E_x^c} N_{\beta/2}(x, y) f(y)\,dy$. -/
@[expose] noncomputable def globalNegInnerOp (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x, gaussianRieszKernel d β x y * f y

/-- Definitional unfolding of `globalNegInnerOp`. -/
lemma globalNegInnerOp_def (d : ℕ) (β : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalNegInnerOp d β f x =
      ∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        gaussianRieszKernel d β x y * f y := rfl

private lemma measurableSet_negInnerSlice (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x) :=
  (Metric.isOpen_ball.measurableSet.compl).inter
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

private lemma measurableSet_negInnerProd (d : ℕ) :
    MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ (hyperbolicBall d q.1)ᶜ ∩ globalNegInnerSet d q.1} := by
  have hball : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ hyperbolicBall d q.1} := by
    simp_rw [hyperbolicBall_def, Metric.mem_ball, dist_eq_norm]
    exact measurableSet_lt (continuous_snd.sub continuous_fst).norm.measurable
      (measurable_const.mul ((measurable_hyperbolicRadius d).comp measurable_fst))
  have hneg : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      q.2 ∈ globalNegInnerSet d q.1} := by
    simp_rw [globalNegInnerSet_def, Set.mem_ofPred_eq]
    exact measurableSet_le (continuous_fst.inner continuous_snd).measurable measurable_const
  exact hball.compl.inter hneg

private lemma globalNegInnerOp_aestronglyMeasurable {d : ℕ} (β : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (globalNegInnerOp d β f) volume := by
  have hk_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β q.1 q.2) volume := aemeasurable_gaussianRieszKernel_fn
  have h_ind_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1}.indicator
          (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) q) (volume.prod volume) :=
    (hk_meas.mul hf_meas.comp_snd).indicator (measurableSet_negInnerProd d)
  refine h_ind_meas.integral_prod_right'.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1}.indicator
        (fun r ↦ gaussianRieszKernel d β r.1 r.2 * f r.2) (x, y)) =
      ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x).indicator
        (fun y ↦ gaussianRieszKernel d β x y * f y) := by
    ext y
    by_cases hy : y ∈ (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
        (show (x, y) ∈ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1} from hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
        (show (x, y) ∉ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1} from hy)]
  rw [hrew, integral_indicator (measurableSet_negInnerSlice d x), globalNegInnerOp_def]

private lemma integrable_exp_neg_mul_norm_mul_abs {d : ℕ} {pMin : ℝ} (hpMin : 1 < pMin)
    {p f : EuclideanSpace ℝ (Fin d) → ℝ} (hp_bd : ∀ y, pMin ≤ p y)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 - (1 - 1 / pMin) / 2) * ‖y‖ ^ 2) * |f y|) volume := by
  let ε : ℝ := (1 - 1 / pMin) / 2
  let qMin : ℝ := pMin / (pMin - 1)
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hconj : pMin.HolderConjugate qMin := (Real.holderConjugate_iff_eq_conjExponent hpMin).mpr rfl
  let epsTilde : ℝ := 1 - ε - 1 / pMin
  have hepsTilde_pos : 0 < epsTilde := by
    have h1p : 0 < 1 - 1 / pMin := sub_pos.mpr ((div_lt_one hpMin_pos).mpr hpMin)
    rw [show epsTilde = (1 - 1 / pMin) / 2 by dsimp [epsTilde, ε]; ring]; exact half_pos h1p
  have hqMin_pos : 0 < qMin := div_pos hpMin_pos (sub_pos.mpr hpMin)
  have hint_g : Integrable (gaussianDensity d) volume :=
    integrable_of_integral_eq_one (integral_gaussianDensity_eq_one d)
  have hint_f_pMin : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)) volume := by
    refine ((hf_int.add hint_g).const_mul (Real.pi ^ ((d : ℝ) / 2))).mono'
      (((hf_meas.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable).mul
        (Real.continuous_exp.comp
          (continuous_norm.pow 2).neg).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ |f y| ^ pMin * Real.exp (-‖y‖ ^ 2) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hpi_cancel : Real.pi ^ ((d : ℝ) / 2) * gaussianDensity d y = Real.exp (-‖y‖ ^ 2) := by
      rw [gaussianDensity_def, ← mul_assoc, ← Real.rpow_add Real.pi_pos,
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have hpow_le : |f y| ^ pMin ≤ |f y| ^ p y + 1 := by
      by_cases hfy1 : 1 ≤ |f y|
      · linarith [Real.rpow_le_rpow_of_exponent_le hfy1 (hp_bd y)]
      · push Not at hfy1
        linarith [Real.rpow_le_one (abs_nonneg _) hfy1.le hpMin_pos.le,
          Real.rpow_nonneg (abs_nonneg (f y)) (p y)]
    calc |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)
        ≤ (|f y| ^ p y + 1) * Real.exp (-‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = Real.pi ^ ((d : ℝ) / 2) *
            (|f y| ^ p y * gaussianDensity d y + gaussianDensity d y) := by
          rw [← hpi_cancel]; ring
  have hint_tail_q : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(epsTilde * qMin) * ‖y‖ ^ 2)) volume := by
    have hnorm_sq : ∀ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := fun y ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hprod : Integrable (fun y : Fin d → ℝ ↦
        ∏ i : Fin d, Real.exp (-(epsTilde * qMin) * (y i) ^ 2)) volume :=
      Integrable.fintype_prod (fun (_ : Fin d) ↦
        integrable_exp_neg_mul_sq (mul_pos hepsTilde_pos hqMin_pos))
    have hmp := (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(epsTilde * qMin) * ‖y‖ ^ 2))
    refine hmp.mp (hprod.congr (Eventually.of_forall fun y ↦ ?_))
    dsimp only [Function.comp_def, MeasurableEquiv.coe_toLp]
    rw [hnorm_sq, Finset.mul_sum, Real.exp_sum]
  refine ((hint_f_pMin.div_const pMin).add (hint_tail_q.div_const qMin)).mono'
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).measurable.aestronglyMeasurable.mul
      hf_meas.norm) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  have hyoung := hconj.mul_le_rpow_div_add_rpow_div
    (mul_nonneg (abs_nonneg (f y)) (Real.exp_pos (-‖y‖ ^ 2 / pMin)).le)
    (Real.exp_pos (-epsTilde * ‖y‖ ^ 2)).le
  have hleft : |f y| * Real.exp (-‖y‖ ^ 2 / pMin) * Real.exp (-epsTilde * ‖y‖ ^ 2) =
      Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y| := by
    rw [mul_assoc, ← Real.exp_add, show -‖y‖ ^ 2 / pMin + -epsTilde * ‖y‖ ^ 2 =
      -(1 - ε) * ‖y‖ ^ 2 by dsimp [epsTilde]; ring]
    ring
  have hp_rpow :
      (|f y| * Real.exp (-‖y‖ ^ 2 / pMin)) ^ pMin = |f y| ^ pMin * Real.exp (-‖y‖ ^ 2) := by
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp [hpMin_pos.ne']
  have hq_rpow : (Real.exp (-epsTilde * ‖y‖ ^ 2)) ^ qMin =
      Real.exp (-(epsTilde * qMin) * ‖y‖ ^ 2) := by rw [← Real.exp_mul]; congr 1; ring
  rwa [hleft, hp_rpow, hq_rpow] at hyoung

private lemma global_neg_inner_ae_integrable_of_modular_le_one (d : ℕ) [NeZero d]
    {β pMin pMax : ℝ} (hβ : 1 ≤ β) (hpMin : 1 < pMin)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_bd : ∀ x, p x ∈ Set.Icc pMin pMax)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)) ∧
      Integrable (fun y ↦ |gaussianRieszKernel d β x y| * |f y|)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  let ε : ℝ := (1 - 1 / pMin) / 2
  have h1p : 0 < 1 - 1 / pMin := sub_pos.mpr ((div_lt_one hpMin_pos).mpr hpMin)
  have hε0 : 0 < ε := half_pos h1p
  have hε1 : ε < 1 :=
    (half_lt_self h1p).trans_le (by linarith [show 0 ≤ 1 / pMin by positivity])
  obtain ⟨C_k, _, hk_bnd⟩ := global_neg_inner_gaussianRieszKernel_bound d hβ_pos hε0 hε1
  have hk_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β q.1 q.2) volume := aemeasurable_gaussianRieszKernel_fn
  have hmaj_y_int := integrable_exp_neg_mul_norm_mul_abs hpMin (fun y ↦ (hp_bd y).1) hf_meas hf_int
  filter_upwards [hk_meas.prodMk_left] with x hsec
  have hmaj_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) volume := by
    simpa only [mul_assoc] using hmaj_y_int.const_mul (‖x‖ + 1)
  have hset_meas := measurableSet_negInnerSlice d x
  have habs_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ |gaussianRieszKernel d β x y| * |f y|)
      (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)) := by
    refine (hmaj_int.restrict.const_mul C_k).mono' (hsec.norm.mul hf_meas.norm).restrict ?_
    filter_upwards [ae_restrict_mem hset_meas] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    calc |gaussianRieszKernel d β x y| * |f y|
        ≤ (C_k * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2)) * |f y| :=
          mul_le_mul_of_nonneg_right (hk_bnd x y hy.1 hy.2) (abs_nonneg _)
      _ = C_k * ((‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) := by ring
  refine ⟨?_, habs_int⟩
  refine habs_int.mono' (hsec.mul hf_meas).restrict (Eventually.of_forall fun y ↦ ?_)
  simp [Real.norm_eq_abs]

/-- **Global nonpositive-inner-product ($b \le 0$) potential modular bound**
(Section 2, lines 783–807): for $d \ge 1$, $\beta \ge 1$,
$1 < p_{\min} \le p(x) \le p_{\max} < \infty$, and
$\int_{\mathbb{R}^d} |f(y)|^{p(y)} \gamma_d(dy) \le 1$,
$\int_{\mathbb{R}^d} \bigl(\int_{B_h(x)^c \cap E_x^c} |N_{\beta/2}(x, y)| |f(y)|\,dy\bigr)^{p(x)}
\gamma_d(dx) \le C$. -/
theorem global_neg_inner_potential_modular_bound (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : EuclideanSpace ℝ (Fin d) → ℝ),
        AEStronglyMeasurable p volume → (∀ x, p x ∈ Set.Icc pMin pMax) →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          AEStronglyMeasurable f volume →
          Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume →
          (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) ≤ 1 →
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
              |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume ∧
          (∫ x : EuclideanSpace ℝ (Fin d),
            (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
              |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) ≤ C := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  let ε : ℝ := (1 - 1 / pMin) / 2
  have h1p : 0 < 1 - 1 / pMin := sub_pos.mpr ((div_lt_one hpMin_pos).mpr hpMin)
  have hε0 : 0 < ε := half_pos h1p
  have hε_lt : ε < 1 - 1 / pMin := half_lt_self h1p
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (by linarith [show 0 ≤ 1 / pMin by positivity])
  obtain ⟨C_k, hC_k, hk_bnd⟩ := global_neg_inner_gaussianRieszKernel_bound d hβ_pos hε0 hε1
  obtain ⟨C_m, hC_m, hm_bnd⟩ := global_neg_inner_modular_bound d hpMin hpMax hε0 hε_lt
  refine ⟨max 1 (C_k ^ pMax) * C_m, by positivity,
    fun p hp_meas hp_bd f hf_meas hf_int hf_mod ↦ ?_⟩
  obtain ⟨hmod_int, hmod_le⟩ := hm_bnd p hp_meas hp_bd f hf_meas hf_int hf_mod
  have hk_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β q.1 q.2) volume := aemeasurable_gaussianRieszKernel_fn
  have houter_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume := by
    have h_ind_meas : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1}.indicator
            (fun r ↦ |gaussianRieszKernel d β r.1 r.2| * |f r.2|) q) (volume.prod volume) :=
      (hk_meas.norm.mul hf_meas.norm.comp_snd).indicator (measurableSet_negInnerProd d)
    have hint_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) volume := by
      refine h_ind_meas.integral_prod_right'.congr (Eventually.of_forall fun x ↦ ?_)
      have hset_meas := measurableSet_negInnerSlice d x
      dsimp only
      have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
          {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1}.indicator
            (fun r ↦ |gaussianRieszKernel d β r.1 r.2| * |f r.2|) (x, y)) =
          ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x).indicator
            (fun y ↦ |gaussianRieszKernel d β x y| * |f y|) := by
        ext y
        by_cases hy : y ∈ (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem
            (show (x, y) ∈ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1} from hy)]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem
            (show (x, y) ∉ {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              r.2 ∈ (hyperbolicBall d r.1)ᶜ ∩ globalNegInnerSet d r.1} from hy)]
      rw [hrew, integral_indicator hset_meas]
    exact ((hint_meas.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable).mul
      (measurable_gaussianDensity d).aestronglyMeasurable
  have hmaj_y_int := integrable_exp_neg_mul_norm_mul_abs hpMin (fun y ↦ (hp_bd y).1) hf_meas hf_int
  have hpt_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x ≤
      max 1 (C_k ^ pMax) *
        ((∫ y : EuclideanSpace ℝ (Fin d),
          (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x) := by
    filter_upwards [hk_meas.prodMk_left] with x hsec
    have hmaj_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) volume := by
      simpa only [mul_assoc] using hmaj_y_int.const_mul (‖x‖ + 1)
    have hset_meas := measurableSet_negInnerSlice d x
    have hlhs_int : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ |gaussianRieszKernel d β x y| * |f y|)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)) := by
      refine (hmaj_int.restrict.const_mul C_k).mono' (hsec.norm.mul hf_meas.norm).restrict ?_
      filter_upwards [ae_restrict_mem hset_meas] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      calc |gaussianRieszKernel d β x y| * |f y|
          ≤ (C_k * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2)) * |f y| :=
            mul_le_mul_of_nonneg_right (hk_bnd x y hy.1 hy.2) (abs_nonneg _)
        _ = C_k * ((‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) := by ring
    have hinner_le : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ≤
        C_k * ∫ y : EuclideanSpace ℝ (Fin d),
          (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y| := by
      calc (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
              |gaussianRieszKernel d β x y| * |f y|)
          ≤ ∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
              C_k * ((‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) := by
            refine setIntegral_mono_on hlhs_int (hmaj_int.restrict.const_mul C_k) hset_meas
              fun y hy ↦ ?_
            calc |gaussianRieszKernel d β x y| * |f y|
                ≤ (C_k * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2)) * |f y| :=
                  mul_le_mul_of_nonneg_right (hk_bnd x y hy.1 hy.2) (abs_nonneg _)
              _ = _ := by ring
        _ ≤ ∫ y : EuclideanSpace ℝ (Fin d),
              C_k * ((‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) :=
            setIntegral_le_integral (hmaj_int.const_mul C_k)
              (Eventually.of_forall fun _ ↦ by positivity)
        _ = C_k * ∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y| := integral_const_mul _ _
    have hlhs_nn : 0 ≤ ∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y| :=
      setIntegral_nonneg hset_meas fun _ _ ↦ by positivity
    have hrhs_nn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin d),
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y| :=
      integral_nonneg fun _ ↦ by positivity
    have hpx_nn : 0 ≤ p x := (hpMin_pos.trans_le (hp_bd x).1).le
    have hpow_le : (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x ≤
        max 1 (C_k ^ pMax) * (∫ y : EuclideanSpace ℝ (Fin d),
          (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x := by
      calc _ ≤ (C_k * ∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x :=
            Real.rpow_le_rpow hlhs_nn hinner_le hpx_nn
        _ = C_k ^ p x * (∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x :=
            Real.mul_rpow hC_k.le hrhs_nn
        _ ≤ max 1 (C_k ^ pMax) * (∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hrhs_nn _)
            by_cases hCk1 : 1 ≤ C_k
            · exact (Real.rpow_le_rpow_of_exponent_le hCk1 (hp_bd x).2).trans (le_max_right _ _)
            · push Not at hCk1
              exact (Real.rpow_le_one hC_k.le hCk1.le hpx_nn).trans (le_max_left _ _)
    calc (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
            |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x
        ≤ (max 1 (C_k ^ pMax) * (∫ y : EuclideanSpace ℝ (Fin d),
            (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x) * gaussianDensity d x :=
          mul_le_mul_of_nonneg_right hpow_le (gaussianDensity_pos d x).le
      _ = _ := by ring
  have houter_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x) volume := by
    refine (hmod_int.const_mul (max 1 (C_k ^ pMax))).mono' houter_meas ?_
    filter_upwards [hpt_ae] with x _
    have hnn : 0 ≤ (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
        |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x :=
      mul_nonneg (Real.rpow_nonneg (setIntegral_nonneg (measurableSet_negInnerSlice d x)
        fun _ _ ↦ by positivity) _) (gaussianDensity_pos d x).le
    rwa [Real.norm_of_nonneg hnn]
  refine ⟨houter_int, ?_⟩
  calc (∫ x : EuclideanSpace ℝ (Fin d),
        (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
          |gaussianRieszKernel d β x y| * |f y|) ^ p x * gaussianDensity d x)
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          max 1 (C_k ^ pMax) * ((∫ y : EuclideanSpace ℝ (Fin d),
            (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x) :=
        integral_mono_ae houter_int (hmod_int.const_mul _) hpt_ae
    _ = max 1 (C_k ^ pMax) * ∫ x : EuclideanSpace ℝ (Fin d),
          (∫ y : EuclideanSpace ℝ (Fin d),
            (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x :=
        integral_const_mul _ _
    _ ≤ max 1 (C_k ^ pMax) * C_m := mul_le_mul_of_nonneg_left hmod_le (by positivity)

/-- **Global nonpositive-inner-product ($b \le 0$) potential boundedness** on
$L^{p(\cdot)}(\mathbb{R}^d, \gamma_d)$: for $d \ge 1$, $\beta \ge 1$, and a measurable exponent
$p$ with $1 < p_{\min} \le p(x) \le p_{\max} < \infty$, the operator `globalNegInnerOp d β` is
a.e. well-defined and bounded on `MeasureTheory.MemVarLp p · (gaussianMeasure d)`. -/
theorem global_neg_inner_potential_bounded (d : ℕ) [NeZero d] {β pMin pMax : ℝ}
    (hβ : 1 ≤ β) (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : AEMeasurable p volume)
    (hbd : ∀ x, p x ∈ Set.Icc pMin pMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.MemVarLp p f (gaussianMeasure d) →
      (∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
          (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x))) ∧
      MeasureTheory.MemVarLp p (globalNegInnerOp d β f) (gaussianMeasure d) ∧
      MeasureTheory.varLpNorm p (globalNegInnerOp d β f) (gaussianMeasure d) ≤
        C * MeasureTheory.varLpNorm p f (gaussianMeasure d) := by
  have hp_gm : MeasureTheory.IsBoundedExponent p (gaussianMeasure d) pMin pMax :=
    isBoundedExponent_gaussianMeasure hpMin.le hpMax hp_meas hbd
  obtain ⟨C_mod, hC_mod, hmod⟩ :=
    global_neg_inner_potential_modular_bound d hβ hpMin hpMax
  have hnorm_bd := varLpNorm_gaussianMeasure_homogeneous_le hp_gm (globalNegInnerOp d β)
    (fun f _ hf0 ↦ Eventually.of_forall fun x ↦ by
      rw [globalNegInnerOp_def]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae (hf0.mono fun y hy ↦ by simp [hy])))
    (fun f hf ↦ globalNegInnerOp_aestronglyMeasurable β
      (aestronglyMeasurable_gaussianMeasure_iff.mp hf.1))
    (fun f r hr _ ↦ Eventually.of_forall fun x ↦ by
      rw [globalNegInnerOp_def, globalNegInnerOp_def]
      have heq : (fun y ↦ gaussianRieszKernel d β x y * f y) =
          (fun y ↦ r * (gaussianRieszKernel d β x y * (f y / r))) := by
        ext y; field_simp [hr.ne']
      rw [heq, integral_const_mul, abs_mul, abs_of_pos hr])
    (fun g hg_meas hg_int hg_le1 ↦ by
      obtain ⟨habs_int, habs_le⟩ :=
        hmod p hp_meas.aestronglyMeasurable hbd g hg_meas hg_int hg_le1
      have hT_meas := globalNegInnerOp_aestronglyMeasurable β hg_meas
      have hpt : ∀ x, |globalNegInnerOp d β g x| ^ p x * gaussianDensity d x ≤
          (∫ y in (hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x,
            |gaussianRieszKernel d β x y| * |g y|) ^ p x * gaussianDensity d x := by
        intro x
        have hpx_nn : 0 ≤ p x := (zero_lt_one.trans hpMin).le.trans (hbd x).1
        refine mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) ?_ hpx_nn) (gaussianDensity_pos d x).le
        rw [globalNegInnerOp_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        exact Eventually.of_forall fun y ↦ by dsimp only; rw [Real.norm_eq_abs, abs_mul]
      have hT_int : Integrable (fun x ↦ |globalNegInnerOp d β g x| ^ p x * gaussianDensity d x)
          volume := by
        refine habs_int.mono'
          ((hT_meas.norm.aemeasurable.pow hp_meas).aestronglyMeasurable.mul
            (measurable_gaussianDensity d).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (gaussianDensity_pos d x).le)]
        exact hpt x
      refine ⟨hT_int, (integral_mono hT_int habs_int hpt).trans habs_le⟩)
  refine ⟨max 1 C_mod, by positivity, fun f hf ↦ ?_⟩
  have hint_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      Integrable (fun y ↦ gaussianRieszKernel d β x y * f y)
        (volume.restrict ((hyperbolicBall d x)ᶜ ∩ globalNegInnerSet d x)) := by
    by_cases hf0 : MeasureTheory.varLpNorm p f (gaussianMeasure d) = 0
    · have hae0 : f =ᵐ[volume] 0 := ae_gaussianMeasure_iff.mp
        ((MeasureTheory.varLpNorm_eq_zero_iff_ae_eq_zero hp_gm hf).mp hf0)
      refine Eventually.of_forall fun x ↦ ?_
      exact (integrable_zero _ _ _).congr (ae_restrict_of_ae (hae0.mono fun y hy ↦ by simp [hy]))
    · set r : ℝ := MeasureTheory.varLpNorm p f (gaussianMeasure d)
      have hr_pos : 0 < r := lt_of_le_of_ne (MeasureTheory.varLpNorm_nonneg _ _ _) (Ne.symm hf0)
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y / r
      have hg_mem : MeasureTheory.MemVarLp p g (gaussianMeasure d) := by
        rw [show g = r⁻¹ • f from by ext y; simp [g, div_eq_mul_inv, mul_comm]]
        exact hf.const_smul hp_gm.ae_pos r⁻¹
      have hg_meas : AEStronglyMeasurable g volume :=
        aestronglyMeasurable_gaussianMeasure_iff.mp hg_mem.1
      have hg_rpow_int : Integrable (fun y ↦ |g y| ^ p y) (gaussianMeasure d) := by
        simpa only [Real.norm_eq_abs] using
          ((MeasureTheory.memVarLp_iff_integrable_rpow hp_gm).mp hg_mem).2
      have hg_int : Integrable (fun y ↦ |g y| ^ p y * gaussianDensity d y) volume := by
        rw [gaussianMeasure_def, integrable_withDensity_iff
          (measurable_gaussianDensity d).ennreal_ofReal] at hg_rpow_int
        · refine hg_rpow_int.congr (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [ENNReal.toReal_ofReal (gaussianDensity_pos d y).le, mul_comm]
        · exact ae_of_all _ fun y ↦ ENNReal.ofReal_lt_top
      refine (global_neg_inner_ae_integrable_of_modular_le_one d hβ hpMin hbd hg_meas
        hg_int).mono fun x hx ↦ ?_
      have heq : (fun y ↦ gaussianRieszKernel d β x y * f y) =
          (fun y ↦ r * (gaussianRieszKernel d β x y * g y)) := by
        ext y; dsimp [g]; field_simp [hr_pos.ne']
      rw [heq]
      exact hx.1.const_mul r
  exact ⟨hint_ae, hnorm_bd f hf⟩

end GlobalNegativeInnerPotential

end Papers.arxiv_2208_11864
