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

public import Papers.arxiv_2208_11864.KernelRepresentation

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrated Global Nonpositive-Inner-Product ($b \le 0$) Kernel Bound

Formalizes the integrated kernel bound in the global nonpositive-inner-product regime
($b = 2\langle x, y\rangle \le 0$, $y \notin B_h(x)$) from Section 2 (lines 621–782,
`\label{desint}`) of Navas, Pineda, and Urbina (`arXiv:2208.11864`):

- `globalNegInnerSet`: the region $E_x^c = \{y \in \mathbb{R}^d : \langle x, y\rangle \le 0\}$.
- `global_neg_inner_gaussianRieszKernel_bound`: for $d \ge 1$, $\beta > 0$, $0 < \epsilon < 1$,
  $y \notin B_h(x)$, and $\langle x, y\rangle \le 0$,
  $|N_{\beta/2}(x, y)| \le C (\|x\| + 1) e^{-(1 - \epsilon)\|y\|^2}$.

## Main declarations

- `Papers.«arxiv-2208.11864».globalNegInnerSet`,
  `Papers.«arxiv-2208.11864».global_neg_inner_gaussianRieszKernel_bound`.

## Source correspondence

- `main.tex`:
  - Lines 621–782 (`\label{desint}`): `globalNegInnerSet`,
    `global_neg_inner_gaussianRieszKernel_bound`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set Filter Topology

section GlobalNegativeInnerIntegration

/-- Nonpositive-inner-product region $E_x^c = \{y \in \mathbb{R}^d : \langle x, y\rangle \le 0\}$
corresponding to $b = 2\langle x, y\rangle \le 0$ (Section 2, line 621). -/
@[expose] noncomputable def globalNegInnerSet (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | inner ℝ x y ≤ 0}

/-- Definitional unfolding of `globalNegInnerSet`. -/
lemma globalNegInnerSet_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    globalNegInnerSet d x = {y | inner ℝ x y ≤ 0} := rfl

private noncomputable def invShiftChangeVar (a s : ℝ) : ℝ := a / (s + a)

private lemma hasDerivWithinAt_invShiftChangeVar {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivWithinAt (invShiftChangeVar a) (-(a / (s + a) ^ 2)) (Set.Ioi 0) s := by
  have hden' : HasDerivAt (fun r : ℝ ↦ r + a) 1 s := by
    simpa using (hasDerivAt_id s).add_const a
  exact (((hasDerivAt_const s a).div hden' (by linarith : s + a ≠ 0)).congr_deriv
    (by ring)).hasDerivWithinAt

private lemma injOn_invShiftChangeVar {a : ℝ} (ha : 0 < a) :
    Set.InjOn (invShiftChangeVar a) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h; dsimp only [invShiftChangeVar] at h
  have h1 : 0 < s₁ + a := by linarith [Set.mem_Ioi.mp hs₁]
  have h2 : 0 < s₂ + a := by linarith [Set.mem_Ioi.mp hs₂]
  nlinarith [(div_eq_div_iff h1.ne' h2.ne').mp h]

private lemma image_invShiftChangeVar_Ioi {a : ℝ} (ha : 0 < a) :
    invShiftChangeVar a '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, invShiftChangeVar]
  refine ⟨fun ⟨s, hs, h⟩ ↦
      h ▸ ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    fun ⟨ht0, ht1⟩ ↦ ⟨a * (1 / t - 1), ?_, ?_⟩⟩
  · have : 1 < 1 / t := (one_lt_div ht0).mpr ht1; nlinarith
  · field_simp [ht0.ne']; ring

private lemma integral_Ioo_zero_one_exp_neg_div_rpow_le (d : ℕ) [NeZero d] {c : ℝ}
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, (d : ℝ) / 2 ≤ a →
      ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1) ≤
        C * Real.exp (-c * a) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let I_half : ℝ := ∫ s in Set.Ioi (0 : ℝ), s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(c * s))
  let I_d : ℝ := ∫ s in Set.Ioi (0 : ℝ), s ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s))
  let I_exp : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(c * s))
  have hint_half : Integrable (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(c * s)))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 : ℝ) / 2 - 1) (b := c)
      (by norm_num) zero_lt_one hc
    exact h1.congr_fun (fun s _ ↦ by simp [Real.rpow_one, neg_mul]) measurableSet_Ioi
  have hint_exp : Integrable (fun s : ℝ ↦ Real.exp (-(c * s))) (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := c)
      (by norm_num) zero_lt_one hc
    exact h1.congr_fun (fun s _ ↦ by simp [Real.rpow_zero, neg_mul]) measurableSet_Ioi
  have hint_d : Integrable (fun s : ℝ ↦ s ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s)))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (d : ℝ) / 2 - 1) (b := c)
      (by linarith) zero_lt_one hc
    exact h1.congr_fun (fun s _ ↦ by simp [Real.rpow_one, neg_mul]) measurableSet_Ioi
  have hI_half_nn : 0 ≤ I_half := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  have hI_d_nn : 0 ≤ I_d := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  have hI_exp_nn : 0 ≤ I_exp := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  let C : ℝ := max 1 (2 ^ ((d : ℝ) / 2) * I_half +
    2 ^ ((d : ℝ) / 2 - 1) * ((2 / (d : ℝ)) ^ ((d : ℝ) / 2) * I_d + (2 / (d : ℝ)) * I_exp))
  refine ⟨C, by positivity, fun a ha ↦ ?_⟩
  have ha_pos : 0 < a := by linarith
  let F : ℝ → ℝ := fun t ↦ Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1)
  have heq_img := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun s hs ↦ hasDerivWithinAt_invShiftChangeVar ha_pos (Set.mem_Ioi.mp hs).le)
    (injOn_invShiftChangeVar ha_pos) F
  rw [image_invShiftChangeVar_Ioi ha_pos] at heq_img
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      |(-(a / (s + a) ^ 2))| • F (invShiftChangeVar a s) =
        (Real.exp (-c * a) / a ^ ((d : ℝ) / 2)) *
          (Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1)) := by
    intro s hs; have hden_pos : 0 < s + a := by linarith [Set.mem_Ioi.mp hs]
    rw [abs_neg, abs_of_pos (div_pos ha_pos (sq_pos_of_pos hden_pos)), smul_eq_mul]
    dsimp [F, invShiftChangeVar]
    have hexp_eq :
        Real.exp (-c * a / (a / (s + a))) = Real.exp (-c * a) * Real.exp (-(c * s)) := by
      rw [← Real.exp_add]; congr 1; field_simp [ha_pos.ne']; ring
    have hpow_div : (a / (s + a)) ^ ((d : ℝ) / 2 + 1) =
        a ^ ((d : ℝ) / 2 + 1) / (s + a) ^ ((d : ℝ) / 2 + 1) :=
      Real.div_rpow ha_pos.le hden_pos.le _
    have ha_pow : a ^ ((d : ℝ) / 2 + 1) = a ^ ((d : ℝ) / 2) * a := Real.rpow_add_one ha_pos.ne' _
    have hpow_sub : (s + a) ^ ((d : ℝ) / 2 + 1) = (s + a) ^ ((d : ℝ) / 2 - 1) * (s + a) ^ 2 := by
      rw [← Real.rpow_natCast (s + a) 2, ← Real.rpow_add hden_pos]; congr 1; norm_num; ring
    have ha1 : 0 < a ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ha_pos _
    have hden1 : 0 < (s + a) ^ ((d : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hden_pos _
    rw [hexp_eq, hpow_div, ha_pow, hpow_sub]
    field_simp [ha_pos.ne', hden_pos.ne', ha1.ne', hden1.ne']
  have heq_s : (∫ t in Set.Ioo (0 : ℝ) 1, F t) =
      (Real.exp (-c * a) / a ^ ((d : ℝ) / 2)) *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1) := by
    rw [heq_img, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  change ∫ t in Set.Ioo (0 : ℝ) 1, F t ≤ _
  rw [heq_s]
  by_cases hd1 : d = 1
  · have hd1' : (d : ℝ) = 1 := by exact_mod_cast hd1
    have ha_ge : (1 / 2 : ℝ) ≤ a := by linarith [hd1' ▸ ha]
    have hpt1 : ∀ s ∈ Set.Ioi (0 : ℝ),
        Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1) ≤
          s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(c * s)) := fun s hs ↦ by
      have hs0 : 0 < s := hs
      have hr := Real.rpow_le_rpow_of_nonpos hs0 (by linarith : s ≤ s + a)
        (by norm_num : (1 : ℝ) / 2 - 1 ≤ 0)
      calc Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1)
          ≤ Real.exp (-(c * s)) * s ^ ((1 : ℝ) / 2 - 1) :=
            mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
        _ = s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(c * s)) := mul_comm _ _
    have hint_dom : Integrable (fun s : ℝ ↦ Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1))
        (volume.restrict (Set.Ioi 0)) := by
      refine hint_half.mono'
        (show Measurable (fun s : ℝ ↦ Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1)) from
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
            ((continuous_id.add continuous_const).measurable.pow_const _)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsa_pos : 0 < s + a := by linarith [Set.mem_Ioi.mp hs]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hsa_pos.le _))]
      exact hpt1 s hs
    have hint_le : (∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1)) ≤ I_half :=
      setIntegral_mono_on hint_dom hint_half measurableSet_Ioi hpt1
    have ha_inv : a ^ (-((1 : ℝ) / 2)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_neg ha_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos ha_pos _),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha_pos.le]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    rw [hd1']
    calc (Real.exp (-c * a) / a ^ ((1 : ℝ) / 2)) *
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(c * s)) * (s + a) ^ ((1 : ℝ) / 2 - 1)
        ≤ (Real.exp (-c * a) * a ^ (-((1 : ℝ) / 2))) * I_half := by
          rw [div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
          exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (Real.exp (-c * a) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * I_half := by gcongr
      _ = (2 ^ ((d : ℝ) / 2) * I_half) * Real.exp (-c * a) := by rw [hd1']; ring
      _ ≤ C * Real.exp (-c * a) := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)) (Real.exp_pos _).le
  · have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) (Ne.symm hd1)
    have hexp_nn : 0 ≤ (d : ℝ) / 2 - 1 := by linarith
    have hint_rhs : Integrable (fun s : ℝ ↦ (2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
        (s ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s)) +
          a ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s)))) (volume.restrict (Set.Ioi 0)) :=
      (hint_d.add (hint_exp.const_mul _)).const_mul _
    have hpt_add : ∀ s ∈ Set.Ioi (0 : ℝ), Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (s ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s)) +
          a ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s))) := by
      intro s hs; have hs0 : 0 < s := hs
      have hmax : (s + a) ^ ((d : ℝ) / 2 - 1) ≤
          (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (s ^ ((d : ℝ) / 2 - 1) + a ^ ((d : ℝ) / 2 - 1)) := by
        calc (s + a) ^ ((d : ℝ) / 2 - 1) ≤ (2 * max s a) ^ ((d : ℝ) / 2 - 1) :=
              Real.rpow_le_rpow (by linarith) (by linarith [le_max_left s a, le_max_right s a])
                hexp_nn
          _ = (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (max s a) ^ ((d : ℝ) / 2 - 1) :=
              Real.mul_rpow (by norm_num) (le_max_of_le_right ha_pos.le)
          _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (s ^ ((d : ℝ) / 2 - 1) + a ^ ((d : ℝ) / 2 - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
              rcases le_total s a with hsa | hsa
              · rw [max_eq_right hsa]; linarith [Real.rpow_nonneg hs0.le ((d : ℝ) / 2 - 1)]
              · rw [max_eq_left hsa]; linarith [Real.rpow_nonneg ha_pos.le ((d : ℝ) / 2 - 1)]
      nlinarith [Real.exp_pos (-(c * s))]
    have hint_dom : Integrable (fun s : ℝ ↦ Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1))
        (volume.restrict (Set.Ioi 0)) := by
      refine hint_rhs.mono'
        (show Measurable (fun s : ℝ ↦ Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1)) from
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
            ((continuous_id.add continuous_const).measurable.pow_const _)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hs]) _))]
      exact hpt_add s hs
    have hint_le : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1)) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (I_d + a ^ ((d : ℝ) / 2 - 1) * I_exp) := by
      calc _ ≤ ∫ s in Set.Ioi (0 : ℝ), (2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
              (s ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s)) +
                a ^ ((d : ℝ) / 2 - 1) * Real.exp (-(c * s))) :=
            setIntegral_mono_on hint_dom hint_rhs measurableSet_Ioi hpt_add
        _ = (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (I_d + a ^ ((d : ℝ) / 2 - 1) * I_exp) := by
            rw [integral_const_mul, integral_add hint_d (hint_exp.const_mul _), integral_const_mul]
    have ha_pow_le : a ^ (-((d : ℝ) / 2)) ≤ (2 / (d : ℝ)) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_neg ha_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos ha_pos _),
        ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ)) ha_pos.le]
      exact Real.one_le_rpow (by rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith)
        (by positivity)
    have ha_inv_le : a⁻¹ ≤ 2 / (d : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ ha_pos, div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    have ha_cancel : a ^ (-((d : ℝ) / 2)) * a ^ ((d : ℝ) / 2 - 1) = a⁻¹ := by
      rw [← Real.rpow_add ha_pos, show -((d : ℝ) / 2) + ((d : ℝ) / 2 - 1) = -1 by ring,
        Real.rpow_neg_one]
    calc (Real.exp (-c * a) / a ^ ((d : ℝ) / 2)) *
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(c * s)) * (s + a) ^ ((d : ℝ) / 2 - 1)
        ≤ Real.exp (-c * a) * a ^ (-((d : ℝ) / 2)) *
            ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (I_d + a ^ ((d : ℝ) / 2 - 1) * I_exp)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg ha_pos.le]
          exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Real.exp (-c * a) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
            (a ^ (-((d : ℝ) / 2)) * I_d + a⁻¹ * I_exp) := by
          calc _ = Real.exp (-c * a) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
                (a ^ (-((d : ℝ) / 2)) * I_d +
                  (a ^ (-((d : ℝ) / 2)) * a ^ ((d : ℝ) / 2 - 1)) * I_exp) := by ring
            _ = _ := by rw [ha_cancel]
      _ ≤ Real.exp (-c * a) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
            ((2 / (d : ℝ)) ^ ((d : ℝ) / 2) * I_d + (2 / (d : ℝ)) * I_exp) := by gcongr
      _ = ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) *
            ((2 / (d : ℝ)) ^ ((d : ℝ) / 2) * I_d + (2 / (d : ℝ)) * I_exp)) *
              Real.exp (-c * a) := by ring
      _ ≤ C * Real.exp (-c * a) := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)) (Real.exp_pos _).le

private lemma integrable_exp_neg_div_rpow {d : ℕ} {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨B, _, hB⟩ := exp_neg_div_mul_rpow_inv_le (c := c * a) (k := (d : ℝ) / 2 + 1)
    (mul_pos hc ha) (by positivity)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))
      (Set.Ioo 0 1) :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuous_id.continuousOn
      fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ht.1.ne')).div
      (continuous_id.continuousOn.rpow_const fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne')
      fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos ht.1 _).ne'
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))]
  simpa [neg_mul] using hB t ht.1

private lemma global_neg_inner_tail_Ioo_bound (d : ℕ) {β c a K_c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (ha_pos : 0 < a)
    (hdec_c : ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1) ≤
      K_c * Real.exp (-c * a)) :
    ∫ t in Set.Ioo (0 : ℝ) 1,
      ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) * Real.exp (-c * a / t) ≤
      ((-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2) * K_c + 2 ^ ((d : ℝ) / 2 + 1) *
          ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)) *
        Real.exp (-c * a) := by
  let M_half : ℝ := (-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2)
  have hM_half_nn : 0 ≤ M_half :=
    Real.rpow_nonneg (log_sqrt_one_sub_pos (by norm_num) (by norm_num)).le _
  have hint_gamma := integrable_gamma_neg_log_sqrt (γ := β / 2) (by linarith)
  let J_gamma : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := integrable_exp_neg_div_rpow hc ha_pos
  have hint_g : Integrable (fun t : ℝ ↦
      ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
        Real.exp (-c * a / t)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-c * a / t)) =
        (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-(c * a) / t)) from funext fun t ↦ by congr 2; ring]
    exact integrable_neg_log_sqrt_mul_exp_div (γ := β / 2) (k := (d : ℝ) / 2 + 1) (by linarith)
      (by positivity) (mul_pos hc ha_pos)
  have hsub_0h : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo le_rfl (by norm_num)
  have hsub_h1 : Set.Ioo ((1 : ℝ) / 2) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hsplit := split_Ioo_one_half_integral_mono hint_g
    ((hdom.mono_measure (Measure.restrict_mono hsub_0h le_rfl)).const_mul M_half)
    ((hint_gamma.mono_measure (Measure.restrict_mono hsub_h1 le_rfl)).const_mul
      (2 ^ ((d : ℝ) / 2 + 1) * Real.exp (-c * a)))
    (fun t ht ↦ by
      have hLm := neg_log_sqrt_le_half ht.1 ht.2.le hβ
      have htp_nn : 0 ≤ t ^ ((d : ℝ) / 2 + 1) := Real.rpow_nonneg ht.1.le _
      calc _ ≤ (M_half / t ^ ((d : ℝ) / 2 + 1)) * Real.exp (-c * a / t) := by gcongr
        _ = _ := by ring)
    (fun t ht ↦ by
      have ht1 := hsub_h1 ht; have hL := (log_sqrt_one_sub_pos ht1.1 ht1.2).le
      have hexp_le : Real.exp (-c * a / t) ≤ Real.exp (-c * a) := by
        refine Real.exp_le_exp.mpr ?_; rw [div_le_iff₀ ht1.1]
        have hca : 0 < c * a := mul_pos hc ha_pos; nlinarith [ht.2]
      have hpow_ge : (1 / 2 : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ t ^ ((d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow (by norm_num) ht.1.le (by positivity)
      have h2p : 0 < (1 / 2 : ℝ) ^ ((d : ℝ) / 2 + 1) := by positivity
      calc _ ≤ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
            (1 / 2 : ℝ) ^ ((d : ℝ) / 2 + 1)) * Real.exp (-c * a) := by gcongr
        _ = _ := by rw [one_div, Real.inv_rpow (by norm_num), div_inv_eq_mul]; ring)
  have hp1 : (∫ t in Set.Ioo (0 : ℝ) (1 / 2),
        M_half * (Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))) ≤
      M_half * K_c * Real.exp (-c * a) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))
      (Filter.Eventually.of_forall hsub_0h)) hM_half_nn).trans
      ((mul_le_mul_of_nonneg_left hdec_c hM_half_nn).trans_eq (by ring))
  have hp2 : (∫ t in Set.Ioo ((1 : ℝ) / 2) 1,
        (2 ^ ((d : ℝ) / 2 + 1) * Real.exp (-c * a)) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)) ≤
      2 ^ ((d : ℝ) / 2 + 1) * J_gamma * Real.exp (-c * a) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_gamma
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        Real.rpow_nonneg (log_sqrt_one_sub_pos ht.1 ht.2).le _)
      (Filter.Eventually.of_forall hsub_h1)) (by positivity)).trans_eq (by ring)
  calc ∫ t in Set.Ioo (0 : ℝ) 1,
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-c * a / t)
      ≤ M_half * K_c * Real.exp (-c * a) +
          2 ^ ((d : ℝ) / 2 + 1) * J_gamma * Real.exp (-c * a) := hsplit.trans (add_le_add hp1 hp2)
    _ = (M_half * K_c + 2 ^ ((d : ℝ) / 2 + 1) * J_gamma) * Real.exp (-c * a) := by ring

private lemma global_neg_inner_I_Ioo_bound (d : ℕ) {β c a K_c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (ha_pos : 0 < a)
    (hdec_c : ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1) ≤
      K_c * Real.exp (-c * a)) :
    Integrable (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t) ≤
      ((-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2) * Real.sqrt 2 * K_c +
        2 ^ (((d : ℝ) + 1) / 2) * ∫ t in Set.Ioo ((1 : ℝ) / 2) 1,
          (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) *
        Real.exp (-c * a) := by
  let M_half : ℝ := (-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2)
  have hM_half_nn : 0 ≤ M_half :=
    Real.rpow_nonneg (log_sqrt_one_sub_pos (by norm_num) (by norm_num)).le _
  have hint_half := lemma_log_sqrt_integral_half_one hβ
  have hdom : Integrable (fun t : ℝ ↦ Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := integrable_exp_neg_div_rpow hc ha_pos
  have hsub_0h : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo le_rfl (by norm_num)
  have hsub_ico : ∀ t ∈ Set.Ico ((1 : ℝ) / 2) 1, t ∈ Set.Ioo (0 : ℝ) 1 := fun _ h ↦
    ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩
  have hpt1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t) ≤
      (M_half * Real.sqrt 2) * (Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1)) := by
    intro t ht; have ht0 : 0 < t := ht.1
    have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub ht.2.le
    have hpow_le : t ^ ((d : ℝ) / 2 + 1) ≤ t ^ (((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith [ht.2]) (by linarith)
    have hdt : 0 < t ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos ht0 _
    have hLm := neg_log_sqrt_le_half ht0 ht.2.le hβ
    calc _ ≤ (M_half / (t ^ ((d : ℝ) / 2 + 1) * (1 / Real.sqrt 2))) * Real.exp (-c * a / t) := by
          gcongr
      _ = M_half * Real.sqrt 2 * (Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1)) := by
          rw [one_div, div_mul_eq_div_div, div_inv_eq_mul]; ring
  have hpt2_exp : ∀ t ∈ Set.Ico ((1 : ℝ) / 2) 1,
      ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t) ≤
      (2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a)) *
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := by
    intro t ht; have ht1 := hsub_ico t ht
    have hL := (log_sqrt_one_sub_pos ht1.1 ht1.2).le
    have hexp_le : Real.exp (-c * a / t) ≤ Real.exp (-c * a) := by
      refine Real.exp_le_exp.mpr ?_; rw [div_le_iff₀ ht1.1]
      have hca : 0 < c * a := mul_pos hc ha_pos; nlinarith [ht.2]
    have hpow_ge : (1 / 2 : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ t ^ (((d : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by norm_num) ht.1 (by positivity)
    have h1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    have h2p : 0 < (1 / 2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by positivity
    calc _ ≤ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
          ((1 / 2 : ℝ) ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a) := by
          gcongr
      _ = _ := by
          rw [one_div, Real.inv_rpow (by norm_num), div_mul_eq_div_div, div_inv_eq_mul]; ring
  have hexp_ca_le1 : Real.exp (-c * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hc ha_pos])
  have hpt2_le1 : ∀ t ∈ Set.Ico ((1 : ℝ) / 2) 1,
      ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t) ≤
      2 ^ (((d : ℝ) + 1) / 2) *
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := fun t ht ↦ by
    have ht1 := hsub_ico t ht
    have hnn : 0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t) :=
      div_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos ht1.1 ht1.2).le _)
        (Real.sqrt_nonneg _)
    calc _ ≤ (2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a)) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := hpt2_exp t ht
      _ ≤ (2 ^ (((d : ℝ) + 1) / 2) * 1) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := by gcongr
      _ = _ := by rw [mul_one]
  have hcont : ContinuousOn (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
      (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t)) (Set.Ioo 0 1) :=
    ((continuousOn_neg_log_sqrt_rpow (β / 2)).div
      ((continuous_id.continuousOn.rpow_const fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦
          Or.inl ht.1.ne').mul
        ((continuous_const.sub continuous_id).sqrt).continuousOn)
      fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ mul_ne_zero (Real.rpow_pos_of_pos ht.1 _).ne'
        (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne').mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        continuous_id.continuousOn fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ht.1.ne'))
  have hint_g : Integrable (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
      (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrable_Ioo_split_half hcont
      (fun t ht ↦ by have hL := (log_sqrt_one_sub_pos ht.1 ht.2).le; have := ht.1; positivity)
      ((hdom.mono_measure (Measure.restrict_mono hsub_0h le_rfl)).const_mul
        (M_half * Real.sqrt 2))
      (hint_half.const_mul (2 ^ (((d : ℝ) + 1) / 2))) hpt1 hpt2_le1
  refine ⟨hint_g, ?_⟩
  have hsplit := split_Ioo_one_half_integral_mono hint_g
    ((hdom.mono_measure (Measure.restrict_mono hsub_0h le_rfl)).const_mul
      (M_half * Real.sqrt 2))
    (hint_half.const_mul (2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a))) hpt1
    fun t ht ↦ hpt2_exp t ⟨ht.1.le, ht.2⟩
  have hp1 : (∫ t in Set.Ioo (0 : ℝ) (1 / 2), M_half * Real.sqrt 2 *
        (Real.exp (-c * a / t) / t ^ ((d : ℝ) / 2 + 1))) ≤
      M_half * Real.sqrt 2 * K_c * Real.exp (-c * a) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))
      (Filter.Eventually.of_forall hsub_0h)) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hdec_c (by positivity)).trans_eq (by ring))
  have hp2 : (∫ t in Set.Ioo ((1 : ℝ) / 2) 1,
        (2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a)) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t))) =
      2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a) *
        ∫ t in Set.Ioo ((1 : ℝ) / 2) 1,
          (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t) :=
    integral_const_mul _ _
  calc ∫ t in Set.Ioo (0 : ℝ) 1, ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
        (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) * Real.exp (-c * a / t)
      ≤ M_half * Real.sqrt 2 * K_c * Real.exp (-c * a) +
          2 ^ (((d : ℝ) + 1) / 2) * Real.exp (-c * a) *
            ∫ t in Set.Ioo ((1 : ℝ) / 2) 1,
              (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t) := by
        linarith [hsplit, hp1, hp2]
    _ = _ := by ring

/-- **Integrated global $b \le 0$ kernel bound** (Section 2, lines 625–782, `\label{desint}`):
for $d \ge 1$, $\beta > 0$, $0 < \epsilon < 1$, $y \notin B_h(x)$, and $\langle x, y\rangle \le 0$,
$|N_{\beta/2}(x, y)| \le C (\|x\| + 1) e^{-(1 - \epsilon)\|y\|^2}$. -/
theorem global_neg_inner_gaussianRieszKernel_bound (d : ℕ) [NeZero d] {β ε : ℝ}
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      y ∉ hyperbolicBall d x → inner ℝ x y ≤ 0 →
      |gaussianRieszKernel d β x y| ≤ C * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hle_terms⟩ := abs_gaussianRieszKernel_le_terms d hβ
  obtain ⟨C_I, hC_I, hI_bnd⟩ := global_neg_inner_I_integrand_bound (d := d) hβ hε0 hε1
  obtain ⟨C_II, hC_II, hII_bnd⟩ := global_neg_inner_II_integrand_bound (d := d) hβ hε0 hε1
  have h1e : 0 < 1 - ε := sub_pos.mpr hε1
  obtain ⟨K_1e, hK_1e, hdec_1e⟩ := integral_Ioo_zero_one_exp_neg_div_rpow_le d h1e
  obtain ⟨K_1, hK_1, hdec_1⟩ := integral_Ioo_zero_one_exp_neg_div_rpow_le d zero_lt_one
  let M_half : ℝ := (-Real.log (Real.sqrt (1 - 1 / 2))) ^ (β / 2)
  let J_half : ℝ := ∫ u in Set.Ioo ((1 : ℝ) / 2) 1,
    (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / Real.sqrt (1 - u)
  let J_gamma : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - u))) ^ (β / 2)
  have hM_half_nn : 0 ≤ M_half :=
    Real.rpow_nonneg (log_sqrt_one_sub_pos (by norm_num) (by norm_num)).le _
  have hJ_half_nn : 0 ≤ J_half := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    div_nonneg (Real.rpow_nonneg (log_sqrt_one_sub_pos
      ((by norm_num : (0 : ℝ) < 1 / 2).trans hu.1) hu.2).le _) (Real.sqrt_nonneg _)
  have hJ_gamma_nn : 0 ≤ J_gamma := setIntegral_nonneg measurableSet_Ioo fun u hu ↦
    Real.rpow_nonneg (log_sqrt_one_sub_pos hu.1 hu.2).le _
  let K_I : ℝ := C_I * (M_half * Real.sqrt 2 * K_1e + 2 ^ (((d : ℝ) + 1) / 2) * J_half)
  let K_II : ℝ := C_II * (M_half * K_1e + 2 ^ ((d : ℝ) / 2 + 1) * J_gamma)
  let K_III : ℝ := ((d : ℝ) / 2) * (M_half * K_1 + 2 ^ ((d : ℝ) / 2 + 1) * J_gamma)
  let C : ℝ := C₀ * max 1 (K_I + K_II + K_III)
  refine ⟨C, by positivity, fun x y hy hinner ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exfalso; apply hy
    rw [hyperbolicBall_def, Metric.mem_ball, dist_self]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    exact mul_pos hd_pos (hyperbolicRadius_pos x)
  obtain ⟨hI_int, hII_int, hIII_int⟩ := integrableOn_kernelTerms_of_ne hβ hxy
  have ha_ge := global_neg_inner_a_ge_half_dim hy hinner
  let a : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < (d : ℝ) / 2 := by
      have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d); positivity
    linarith
  have hexp_cancel_1e : Real.exp ((1 - ε) * ‖x‖ ^ 2) * Real.exp (-(1 - ε) * a) =
      Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have hexp_cancel_1 : Real.exp (‖x‖ ^ 2) * Real.exp (-a) ≤ Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add, show ‖x‖ ^ 2 + -a = -‖y‖ ^ 2 by dsimp [a]; ring]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
  have hI_le : kernelTermI d β x y ≤ K_I * ‖x‖ * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
    obtain ⟨hgI_int, hgI_le⟩ := global_neg_inner_I_Ioo_bound d hβ h1e ha_pos (hdec_1e a ha_ge)
    rw [kernelTermI_def]
    calc _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (C_I * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2)) *
            (((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
              (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
              Real.exp (-(1 - ε) * a / t)) := by
          refine setIntegral_mono_on hI_int (hgI_int.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
          have hrew1 : ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
              (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / Real.sqrt (1 - t)) =
            ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
              Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
              (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) := by
            rw [Real.rpow_add_one ht.1.ne']
            field_simp [(Real.rpow_pos_of_pos ht.1 ((d : ℝ) / 2)).ne', ht.1.ne']
          rw [hrew1]
          calc _ ≤ C_I * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
                ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
                  (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
                Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := hI_bnd x y hinner t ht.1 ht.2
            _ = _ := by dsimp [a]; ring
      _ = (C_I * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2)) * ∫ t in Set.Ioo (0 : ℝ) 1,
            ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
              (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
              Real.exp (-(1 - ε) * a / t) := integral_const_mul _ _
      _ ≤ (C_I * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2)) *
            ((M_half * Real.sqrt 2 * K_1e + 2 ^ (((d : ℝ) + 1) / 2) * J_half) *
              Real.exp (-(1 - ε) * a)) := mul_le_mul_of_nonneg_left hgI_le (by positivity)
      _ = K_I * ‖x‖ * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
          rw [← hexp_cancel_1e]; dsimp [K_I]; ring
  have hII_le : kernelTermII d β x y ≤ K_II * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
    have hint_g2 : Integrable (fun t : ℝ ↦
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-(1 - ε) * a / t)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [show (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-(1 - ε) * a / t)) =
          (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-((1 - ε) * a) / t)) from funext fun t ↦ by congr 2; ring]
      exact integrable_neg_log_sqrt_mul_exp_div (γ := β / 2) (k := (d : ℝ) / 2 + 1) (by linarith)
        (by positivity) (mul_pos h1e ha_pos)
    rw [kernelTermII_def]
    calc _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (C_II * Real.exp ((1 - ε) * ‖x‖ ^ 2)) *
            (((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-(1 - ε) * a / t)) := by
          refine setIntegral_mono_on hII_int (hint_g2.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
          calc _ = ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
                  Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
                  (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)) := by
                rw [Real.rpow_add_one ht.1.ne']
                field_simp [(Real.rpow_pos_of_pos ht.1 ((d : ℝ) / 2)).ne', ht.1.ne']
            _ ≤ C_II * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
                  ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
                  Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := hII_bnd x y hinner t ht.1 ht.2
            _ = _ := by dsimp [a]; ring
      _ = (C_II * Real.exp ((1 - ε) * ‖x‖ ^ 2)) * ∫ t in Set.Ioo (0 : ℝ) 1,
            ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-(1 - ε) * a / t) := integral_const_mul _ _
      _ ≤ (C_II * Real.exp ((1 - ε) * ‖x‖ ^ 2)) *
            ((M_half * K_1e + 2 ^ ((d : ℝ) / 2 + 1) * J_gamma) * Real.exp (-(1 - ε) * a)) :=
          mul_le_mul_of_nonneg_left
            (global_neg_inner_tail_Ioo_bound d hβ h1e ha_pos (hdec_1e a ha_ge)) (by positivity)
      _ = K_II * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by rw [← hexp_cancel_1e]; dsimp [K_II]; ring
  have hIII_le : kernelTermIII d β x y ≤ K_III * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
    have hint_g3 : Integrable (fun t : ℝ ↦
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-1 * a / t)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [show (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-1 * a / t)) =
          (fun t : ℝ ↦ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
            Real.exp (-a / t)) from funext fun t ↦ by congr 2; ring]
      exact integrable_neg_log_sqrt_mul_exp_div (γ := β / 2) (k := (d : ℝ) / 2 + 1) (by linarith)
        (by positivity) ha_pos
    rw [kernelTermIII_def]
    calc _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (((d : ℝ) / 2) * Real.exp (‖x‖ ^ 2)) *
            (((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-1 * a / t)) := by
          refine setIntegral_mono_on hIII_int (hint_g3.const_mul _) measurableSet_Ioo fun t ht ↦ ?_
          have hnorm := global_neg_inner_norm_sq_ge hinner ht.1.le ht.2.le
          have hexp_le : Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) ≤
              Real.exp (‖x‖ ^ 2) * Real.exp (-1 * a / t) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [div_le_iff₀ ht.1]
            have hmul : (‖x‖ ^ 2 + -1 * a / t) * t = -(‖y‖ ^ 2 + (1 - t) * ‖x‖ ^ 2) := by
              dsimp [a]; field_simp [ht.1.ne']; ring
            rw [hmul]; linarith
          have ht0 : 0 < t := ht.1; have hL := (log_sqrt_one_sub_pos ht0 ht.2).le
          have hupow : t ^ ((d : ℝ) / 2 + 1) = t ^ ((d : ℝ) / 2) * t := Real.rpow_add_one ht0.ne' _
          have hdt : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
          have hcoeff_nn : 0 ≤ ((d : ℝ) / 2) *
              ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) :=
            mul_nonneg (by positivity)
              (div_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg ht0.le _))
          calc ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
                Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) * ((d : ℝ) / (2 * t))
              = ((d : ℝ) / 2) *
                  ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
                  Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) := by
                rw [hupow]; field_simp [hdt.ne', ht0.ne']
            _ ≤ ((d : ℝ) / 2) *
                  ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
                  (Real.exp (‖x‖ ^ 2) * Real.exp (-1 * a / t)) :=
                mul_le_mul_of_nonneg_left hexp_le hcoeff_nn
            _ = _ := by ring
      _ = (((d : ℝ) / 2) * Real.exp (‖x‖ ^ 2)) * ∫ t in Set.Ioo (0 : ℝ) 1,
            ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
              Real.exp (-1 * a / t) := integral_const_mul _ _
      _ ≤ (((d : ℝ) / 2) * Real.exp (‖x‖ ^ 2)) *
            ((M_half * K_1 + 2 ^ ((d : ℝ) / 2 + 1) * J_gamma) * Real.exp (-1 * a)) :=
          mul_le_mul_of_nonneg_left
            (global_neg_inner_tail_Ioo_bound d hβ zero_lt_one ha_pos (hdec_1 a ha_ge))
            (by positivity)
      _ = K_III * (Real.exp (‖x‖ ^ 2) * Real.exp (-a)) := by dsimp [K_III]; simp; ring
      _ ≤ K_III * Real.exp (-(1 - ε) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_cancel_1 (by positivity)
  have hsum : kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y ≤
      (K_I + K_II + K_III) * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
    have h1 : K_I * ‖x‖ + (K_II + K_III) ≤ (K_I + K_II + K_III) * (‖x‖ + 1) := by
      nlinarith [norm_nonneg x, show 0 ≤ K_I by positivity, show 0 ≤ K_II by positivity,
        show 0 ≤ K_III by positivity]
    calc kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y
        ≤ (K_I * ‖x‖ + (K_II + K_III)) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
          linarith [hI_le, hII_le, hIII_le]
      _ ≤ (K_I + K_II + K_III) * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by
          nlinarith [(Real.exp_pos (-(1 - ε) * ‖y‖ ^ 2)).le]
  calc |gaussianRieszKernel d β x y|
      ≤ C₀ * (kernelTermI d β x y + kernelTermII d β x y + kernelTermIII d β x y) :=
        hle_terms x y hxy
    _ ≤ C₀ * ((K_I + K_II + K_III) * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum hC₀.le
    _ ≤ C₀ * (max 1 (K_I + K_II + K_III) * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2)) := by
        gcongr; exact le_max_right _ _
    _ = C * (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) := by dsimp [C]; ring

end GlobalNegativeInnerIntegration

end Papers.arxiv_2208_11864
