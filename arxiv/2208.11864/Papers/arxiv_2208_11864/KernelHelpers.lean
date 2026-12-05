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

public import Papers.arxiv_2208_11864.KernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shared Analytic Helpers for Gaussian Riesz Kernel Integration

Elementary `Set.Ioo 0 1` splitting, $-\log\sqrt{1 - u}$ regularity, exponential change of
variables $u = 1 - e^{-2s}$, and joint kernel measurability helpers used across the local and
global Section 2 estimates of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».log_sqrt_one_sub_pos`,
  `Papers.«arxiv-2208.11864».continuousOn_neg_log_sqrt_rpow`,
  `Papers.«arxiv-2208.11864».neg_log_sqrt_one_sub_le`,
  `Papers.«arxiv-2208.11864».exp_neg_div_mul_rpow_inv_le`,
  `Papers.«arxiv-2208.11864».integrable_neg_log_sqrt_mul_exp_div`,
  `Papers.«arxiv-2208.11864».integrable_gamma_neg_log_sqrt`,
  `Papers.«arxiv-2208.11864».one_div_sqrt_two_le_sqrt_one_sub`.
- `Papers.«arxiv-2208.11864».integrable_Ioo_split_half`,
  `Papers.«arxiv-2208.11864».split_Ioo_one_half_integral_mono`,
  `Papers.«arxiv-2208.11864».expChangeVar`,
  `Papers.«arxiv-2208.11864».ae_ne_of_neZero`,
  `Papers.«arxiv-2208.11864».aemeasurable_gaussianRieszKernel_fn`.

## Source correspondence

- Supports `KernelRepresentation.lean`, `LocalKernelIntegration.lean`,
  `GlobalNegInnerKernel.lean`, and `GlobalNegInner.lean` for Section 2 of
  `main.tex`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set Filter Topology
open scoped ENNReal

section KernelAnalyticHelpers

lemma log_sqrt_one_sub_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < -Real.log (Real.sqrt (1 - u)) := by
  have hlt : Real.sqrt (1 - u) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  linarith [Real.log_neg (Real.sqrt_pos.mpr (by linarith)) hlt]

lemma continuousOn_neg_log_sqrt_rpow (γ : ℝ) :
    ContinuousOn (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ γ) (Set.Ioo 0 1) :=
  ((ContinuousOn.log ((continuous_const.sub continuous_id).sqrt).continuousOn fun u
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hu.2)).ne').neg).rpow_const
    fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl (log_sqrt_one_sub_pos hu.1 hu.2).ne'

lemma neg_log_sqrt_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (Real.sqrt (1 - u)) ≤ u := by
  have hexp : Real.exp (-2 * u) ≤ 1 - u := by
    have hb : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - 2 * u by linarith) (show 0 ≤ 2 * u by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg_one, Real.exp_zero] at hc
    rw [show -(2 * u) = -2 * u by ring] at hc; nlinarith
  have hl : -2 * u ≤ Real.log (1 - u) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith : 0 < 1 - u)]; linarith

lemma exp_neg_div_mul_rpow_inv_le {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → Real.exp (-c / u) / u ^ k ≤ C := by
  obtain ⟨C, hC, hdec⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2 * k) (c := c) (by positivity) hc
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have h1 := hdec (1 / Real.sqrt u) (by positivity)
  have hsq : (1 / Real.sqrt u) ^ 2 = 1 / u := by rw [div_pow, one_pow, Real.sq_sqrt hu.le]
  have hrpow : (1 / Real.sqrt u) ^ (2 * k) = (u ^ k)⁻¹ := by
    rw [one_div, Real.inv_rpow (Real.sqrt_nonneg u), Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
    congr 2; ring
  rw [hsq, hrpow, show -c * (1 / u) = -c / u by ring] at h1
  linarith [show Real.exp (-c / u) / u ^ k = (u ^ k)⁻¹ * Real.exp (-c / u) by ring]

lemma integrable_neg_log_sqrt_mul_exp_div {γ k c : ℝ} (hγ : -1 < γ) (hk : 0 ≤ k)
    (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ ((-Real.log (Real.sqrt (1 - u))) ^ γ / u ^ k) * Real.exp (-c / u))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨K, _, hdec⟩ := exp_neg_div_mul_rpow_inv_le hc hk
  have hint_g : Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ γ)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [add_sub_cancel_right] using lemma_gamma_log_sqrt_integrable (α := γ + 1) (by linarith)
  have hcont : ContinuousOn (fun u : ℝ ↦
      ((-Real.log (Real.sqrt (1 - u))) ^ γ / u ^ k) * Real.exp (-c / u)) (Set.Ioo 0 1) :=
    ((continuousOn_neg_log_sqrt_rpow γ).div
      (continuous_id.continuousOn.rpow_const fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦
        Or.inl hu.1.ne')
      fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos hu.1 _).ne').mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuous_id.continuousOn
        fun u (hu : u ∈ Set.Ioo (0 : ℝ) 1) ↦ hu.1.ne'))
  refine (hint_g.const_mul K).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hL := (log_sqrt_one_sub_pos hu.1 hu.2).le
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hL _)
    (Real.rpow_nonneg hu.1.le _)) (Real.exp_pos _).le)]
  calc ((-Real.log (Real.sqrt (1 - u))) ^ γ / u ^ k) * Real.exp (-c / u)
      = (-Real.log (Real.sqrt (1 - u))) ^ γ * (Real.exp (-c / u) / u ^ k) := by ring
    _ ≤ (-Real.log (Real.sqrt (1 - u))) ^ γ * K :=
        mul_le_mul_of_nonneg_left (hdec u hu.1) (Real.rpow_nonneg hL _)
    _ = K * (-Real.log (Real.sqrt (1 - u))) ^ γ := mul_comm _ _

private lemma Ioo_zero_half_disjoint_Ico :
    Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2) 1) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx.2 hy.1

private lemma Ico_half_one_subset_Ioo : Set.Ico (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
  fun _ hu ↦ ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2⟩

private lemma Ioo_zero_half_subset_Ioo : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
  Set.Ioo_subset_Ioo le_rfl (by norm_num)

private lemma Ioo_half_one_subset_Ioo : Set.Ioo ((1 : ℝ) / 2) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
  Set.Ioo_subset_Ioo (by norm_num) le_rfl

lemma integrable_Ioo_split_half {f g₁ g₂ : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo 0 1)) (hf_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f u)
    (hg1 : Integrable g₁ (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))))
    (hg2 : Integrable g₂ (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)))
    (h1 : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), f u ≤ g₁ u)
    (h2 : ∀ u ∈ Set.Ico ((1 : ℝ) / 2) 1, f u ≤ g₂ u) :
    Integrable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  change IntegrableOn f (Set.Ioo (0 : ℝ) 1)
  rw [← Set.Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine hg1.mono' ((hf_cont.mono Ioo_zero_half_subset_Ioo).aestronglyMeasurable
      measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn u (Ioo_zero_half_subset_Ioo hu))]; exact h1 u hu
  · have hg2_ico : Integrable g₂ (volume.restrict (Set.Ico (1 / 2 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]; exact hg2
    refine hg2_ico.mono' ((hf_cont.mono Ico_half_one_subset_Ioo).aestronglyMeasurable
      measurableSet_Ico) ((ae_restrict_mem measurableSet_Ico).mono fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn u (Ico_half_one_subset_Ioo hu))]; exact h2 u hu

lemma split_Ioo_one_half_integral_mono {g h₁ h₂ : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hh1 : Integrable h₁ (volume.restrict (Set.Ioo (0 : ℝ) (1 / 2))))
    (hh2 : Integrable h₂ (volume.restrict (Set.Ioo ((1 : ℝ) / 2) 1)))
    (hle1 : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), g u ≤ h₁ u)
    (hle2 : ∀ u ∈ Set.Ioo ((1 : ℝ) / 2) 1, g u ≤ h₂ u) :
    ∫ u in Set.Ioo (0 : ℝ) 1, g u ≤
      (∫ u in Set.Ioo (0 : ℝ) (1 / 2), h₁ u) + ∫ u in Set.Ioo ((1 : ℝ) / 2) 1, h₂ u := by
  have h1 := hg.mono_measure (Measure.restrict_mono Ioo_zero_half_subset_Ioo le_rfl)
  have h2 := hg.mono_measure (Measure.restrict_mono Ico_half_one_subset_Ioo le_rfl)
  rw [← Set.Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    setIntegral_union Ioo_zero_half_disjoint_Ico measurableSet_Ico h1 h2]
  refine add_le_add (setIntegral_mono_on h1 hh1 measurableSet_Ioo hle1) ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  exact setIntegral_mono_on
    (hg.mono_measure (Measure.restrict_mono Ioo_half_one_subset_Ioo le_rfl))
    hh2 measurableSet_Ioo hle2

lemma ae_ne_of_neZero {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume, y ≠ x := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have _inst : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0,
    fun h ↦ by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h⟩⟩
  rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton x

lemma aemeasurable_gaussianRieszKernel_fn {d : ℕ} {β : ℝ} :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianRieszKernel d β p.1 p.2) volume := by
  let P := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let F : P × ℝ → ℝ := fun q ↦ q.2 ^ (β / 2 - 1) *
    (Real.exp (-‖q.1.2 - Real.exp (-q.2) • q.1.1‖ ^ 2 / (1 - Real.exp (-2 * q.2))) /
      (1 - Real.exp (-2 * q.2)) ^ ((d : ℝ) / 2) - Real.exp (-‖q.1.2‖ ^ 2))
  have hF_meas : Measurable F := by
    have h2 : Measurable (fun q : P × ℝ ↦ q.1.2 - Real.exp (-q.2) • q.1.1) :=
      (continuous_snd.comp continuous_fst).measurable.sub
        (((Real.continuous_exp.comp continuous_neg).measurable.comp measurable_snd).smul
          (continuous_fst.comp continuous_fst).measurable)
    have h3 : Measurable (fun q : P × ℝ ↦ 1 - Real.exp (-2 * q.2)) :=
      (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable.comp measurable_snd
    exact (measurable_snd.pow_const _).mul
      ((Real.measurable_exp.comp ((h2.norm.pow_const 2).neg.div h3)).div (h3.pow_const _) |>.sub
        (Real.measurable_exp.comp
          ((continuous_snd.comp continuous_fst).measurable.norm.pow_const 2).neg))
  have hm_prod : StronglyMeasurable
      (fun q : P × ℝ ↦ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)}.indicator F q) :=
    (hF_meas.indicator (measurableSet_Ioi.preimage measurable_snd)).stronglyMeasurable
  have hint_all := (hm_prod.aestronglyMeasurable
    (μ := volume.prod (volume.restrict (Set.Ioi 0)))).integral_prod_right'
  let c₀ : ℝ := (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (β / 2))⁻¹
  refine ((aestronglyMeasurable_const (b := c₀)).mul hint_all).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.mul_apply]; rw [gaussianRieszKernel_def]; congr 1
  have hrew : (fun t : ℝ ↦ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)}.indicator F (p, t)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t ↦ F (p, t)) := by
    ext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show (p, t) ∈ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)} from ht)]
    · rw [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (show (p, t) ∉ {r : P × ℝ | r.2 ∈ Set.Ioi (0 : ℝ)} from ht)]
  rw [hrew, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]

/-- Exponential change of variables $u(s) = 1 - e^{-2s}$ mapping $(0, \infty)$ onto $(0, 1)$. -/
@[expose] noncomputable def expChangeVar (s : ℝ) : ℝ := 1 - Real.exp (-2 * s)

/-- Definitional unfolding of `expChangeVar`. -/
lemma expChangeVar_def (s : ℝ) : expChangeVar s = 1 - Real.exp (-2 * s) := rfl

lemma hasDerivWithinAt_expChangeVar (s : ℝ) :
    HasDerivWithinAt expChangeVar (2 * Real.exp (-2 * s)) (Set.Ioi 0) s := by
  have hm : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
    simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
  exact (((hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_exp _).comp s hm)).congr_deriv
    (by ring)).hasDerivWithinAt

lemma injOn_expChangeVar : Set.InjOn expChangeVar (Set.Ioi 0) := fun s₁ _ s₂ _ h ↦ by
  rw [expChangeVar_def, expChangeVar_def] at h
  linarith [Real.exp_injective (by linarith : Real.exp (-2 * s₁) = Real.exp (-2 * s₂))]

lemma image_expChangeVar_Ioi : expChangeVar '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, expChangeVar]
  refine ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
    by linarith [Real.exp_pos (-2 * s)]⟩, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  have hlog : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  refine ⟨-Real.log (1 - u) / 2, by linarith, ?_⟩
  rw [show -2 * (-Real.log (1 - u) / 2) = Real.log (1 - u) by ring, Real.exp_log (by linarith)]
  ring

/-- Shifted-index form of Lemma 2.2 (`\label{lemgamma}`, `lemma_gamma_log_sqrt_integrable`):
for every $\gamma > -1$, $u \mapsto (-\log\sqrt{1 - u})^\gamma$ is integrable on $(0, 1)$. -/
lemma integrable_gamma_neg_log_sqrt {γ : ℝ} (hγ : -1 < γ) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ γ)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  simpa [add_sub_cancel_right] using lemma_gamma_log_sqrt_integrable (α := γ + 1) (by linarith)

lemma integrable_neg_log_sqrt_div_sqrt_one_sub {β : ℝ} (hβ : 0 < β) :
    Integrable (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have himg := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun s _ ↦ hasDerivWithinAt_expChangeVar s) injOn_expChangeVar
    (fun u : ℝ ↦ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u))
  rw [image_expChangeVar_Ioi] at himg
  refine himg.mpr (((Real.GammaIntegral_convergent (by positivity : 0 < β / 2 + 1)).const_mul
    2).congr (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only; rw [expChangeVar_def]
  have hsqrt : Real.sqrt (1 - (1 - Real.exp (-2 * s))) = Real.exp (-s) := by
    rw [show 1 - (1 - Real.exp (-2 * s)) = Real.exp (-2 * s) by ring,
      Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hlog : -Real.log (Real.sqrt (1 - (1 - Real.exp (-2 * s)))) = s := by
    rw [hsqrt, Real.log_exp]; ring
  rw [abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _)), smul_eq_mul, hlog, hsqrt,
    add_sub_cancel_right, show Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [(Real.exp_pos (-s)).ne']

lemma neg_log_sqrt_le_half {u : ℝ} (hu0 : 0 < u) (hu_le : u ≤ 1 / 2) {β : ℝ} (hβ : 0 < β) :
    (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) ≤ (-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2) :=
  Real.rpow_le_rpow (log_sqrt_one_sub_pos hu0 (by linarith)).le
    (by
      have hsqrt := Real.sqrt_le_sqrt (by linarith : 1 - (1 / 2 : ℝ) ≤ 1 - u)
      linarith [Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hsqrt])
    (half_pos hβ).le

/-- Lower bound $1 / \sqrt{2} \le \sqrt{1 - u}$ for $u \le 1 / 2$. -/
lemma one_div_sqrt_two_le_sqrt_one_sub {u : ℝ} (hu : u ≤ 1 / 2) :
    1 / Real.sqrt 2 ≤ Real.sqrt (1 - u) := by
  rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt (by norm_num; linarith)

end KernelAnalyticHelpers

end Papers.arxiv_2208_11864
