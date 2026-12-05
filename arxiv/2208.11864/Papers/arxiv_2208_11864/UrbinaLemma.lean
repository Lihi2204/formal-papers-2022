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

public import Papers.arxiv_2208_11864.PerezMinimum

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Urbina's Lemma 4.36 Uniform Exponential-Radial Integral Bound

Formalizes Urbina's uniform integral estimate on $(0, 1)$ used for the positive-inner-product
($b = 2\langle x, y\rangle > 0$) Gaussian Riesz potential kernel in Section 2 (line 918) of Navas,
Pineda, and Urbina (`arXiv:2208.11864`): for every $\delta < 0$,
$\int_0^1 \frac{e^{\delta u(t; x, y)}}{t\sqrt{1 - t}}\,dt \le C_\delta e^{\delta u(t_0; x, y)}$
uniformly over $x \ne y$ with $b(x, y) > 0$ and $y \notin B_h(x)$.

## Main declarations

- `Papers.«arxiv-2208.11864».urbina_lemma_4_36_integral`.

## Source correspondence

- `main.tex`:
  - Section 2, line 918 (citing Urbina 2019 Lemma 4.36): `urbina_lemma_4_36_integral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set

section UrbinaLemma

private lemma one_div_sqrt_two_le_sqrt_one_sub {t : ℝ} (ht : t ≤ 1 / 2) :
    1 / Real.sqrt 2 ≤ Real.sqrt (1 - t) := by
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 - t) * 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (1 - t) * Real.sqrt 2 := Real.sqrt_mul (by linarith) 2

private lemma integrableOn_Ioo_inv_sqrt_one_sub :
    IntegrableOn (fun t : ℝ ↦ (Real.sqrt (1 - t))⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Set.Ioo 0 1) t :=
    fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) |>.congr_deriv
      (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ 1 - x) (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ by linarith
  have himg : (fun x : ℝ ↦ 1 - x) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨_, ht, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hs ↦ ⟨1 - s, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hcomp := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)))
  rw [himg] at hcomp
  refine (hcomp.mp h1).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  simp only [abs_neg, abs_one, one_smul]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [ht.2])]

private lemma real_mul_exp_neg_le_one {z : ℝ} : z * Real.exp (-z) ≤ 1 := by
  calc z * Real.exp (-z) ≤ Real.exp z * Real.exp (-z) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp z]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma setIntegral_Ioo_le_of_le_add {f g₁ g₂ : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)))
    (hf_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f t)
    (hg₁ : IntegrableOn g₁ (Set.Ioo 0 1) volume)
    (hg₂ : IntegrableOn g₂ (Set.Ioo 0 1) volume)
    (hdom : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t ≤ g₁ t + g₂ t) :
    IntegrableOn f (Set.Ioo 0 1) volume ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤
        (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) := by
  have hint : IntegrableOn f (Set.Ioo 0 1) volume :=
    (hg₁.add hg₂).mono' hf_meas ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (hf_nn t ht)]; exact hdom t ht)
  refine ⟨hint, ?_⟩
  calc ∫ t in Set.Ioo (0 : ℝ) 1, f t
      ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (g₁ t + g₂ t) :=
        setIntegral_mono_on hint (hg₁.add hg₂) measurableSet_Ioo hdom
    _ = (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) :=
        integral_add hg₁ hg₂

private lemma integrable_exp_neg_div_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / a)) (Set.Ioi 0) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / a)) = a := by
  have hneg : -a⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr ha)
  have heq : (fun t : ℝ ↦ Real.exp (-t / a)) = (fun t : ℝ ↦ Real.exp (-a⁻¹ * t)) := by
    ext t; congr 1; field_simp [ha.ne']
  rw [heq, integral_exp_mul_Ioi hneg 0]
  refine ⟨integrableOn_exp_mul_Ioi hneg 0, ?_⟩
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, inv_inv]

/-- **Urbina's Lemma 4.36 uniform integral bound** (line 918): for $d \ge 1$ and $\delta < 0$,
there exists $C > 0$ (depending only on $\delta$) such that for all $x \ne y$ with $b(x, y) > 0$
and $y \notin B_h(x)$,
$\int_0^1 \frac{e^{\delta u(t; x, y)}}{t\sqrt{1 - t}}\,dt \le C e^{\delta u(t_0; x, y)}$. -/
theorem urbina_lemma_4_36_integral {d : ℕ} [NeZero d] {δ : ℝ} (hδ : δ < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      IntegrableOn (fun t : ℝ ↦ Real.exp (δ * perezU x y t) / (t * Real.sqrt (1 - t)))
        (Set.Ioo 0 1) volume ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (δ * perezU x y t) / (t * Real.sqrt (1 - t))) ≤
        C * Real.exp (δ * perezU x y (perezT0 x y)) := by
  let c : ℝ := -δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  let I_sqrt : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, (Real.sqrt (1 - t))⁻¹
  have hI_sqrt_nn : 0 ≤ I_sqrt := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity
  let C : ℝ := 2 * Real.sqrt 2 / c + 8 * I_sqrt + 4 * Real.sqrt 2 + 8 * Real.sqrt 2 / c
  refine ⟨C, by positivity, fun x y hb hxy hy ↦ ?_⟩
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have ht₀_lt1 : t₀ < 1 := perezT0_lt_one hb hxy
  let f : ℝ → ℝ :=
    fun t ↦ Real.exp (δ * (perezU x y t - perezU x y t₀)) / (t * Real.sqrt (1 - t))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)) := by
    have hcont_u : ContinuousOn (perezU x y) (Set.Ioo 0 1) :=
      ContinuousOn.div ((continuous_const.sub (((continuous_const.sub continuous_id).sqrt).smul
        continuous_const)).norm.pow 2).continuousOn continuous_id.continuousOn fun _ ht ↦ ht.1.ne'
    have hcont : ContinuousOn f (Set.Ioo 0 1) :=
      ContinuousOn.div (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hcont_u.sub continuousOn_const)))
        (continuous_id.continuousOn.mul ((continuous_const.sub continuous_id).sqrt).continuousOn)
        fun _ ht ↦ mul_ne_zero ht.1.ne' (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hf_le_exp : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hquad := perezU_sub_perezU_perezT0_ge hb hxy hy ht0 ht.2
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [c]; nlinarith))
      (by positivity)
  have hhead_bound : ∀ t ∈ Set.Ioo (0 : ℝ) (t₀ / 2), f t ≤ 4 * Real.sqrt 2 / (c * t₀) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub (t := t) (by linarith [ht.2, ht₀_lt1])
    have hgap : (t₀ / 2) ^ 2 ≤ (t - t₀) ^ 2 := by nlinarith [ht.2]
    have hquad_t : t₀ / (4 * t) ≤ (t - t₀) ^ 2 / (t * t₀) := by
      calc t₀ / (4 * t) = (t₀ / 2) ^ 2 / (t * t₀) := by field_simp [ht0.ne', ht₀_pos.ne']; ring
        _ ≤ (t - t₀) ^ 2 / (t * t₀) := div_le_div_of_nonneg_right hgap (by positivity)
    have hexp_le :
        Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) ≤ Real.exp (-(c * t₀ / (4 * t))) := by
      refine Real.exp_le_exp.mpr ?_
      have : c * (t₀ / (4 * t)) = c * t₀ / (4 * t) := by ring
      nlinarith
    have hze : (c * t₀ / (4 * t)) * Real.exp (-(c * t₀ / (4 * t))) ≤ 1 := real_mul_exp_neg_le_one
    calc f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) :=
          hf_le_exp t ⟨ht0, ht.2.trans (by linarith)⟩
      _ ≤ Real.exp (-(c * t₀ / (4 * t))) / (t * (1 / Real.sqrt 2)) :=
          div_le_div₀ (by positivity) hexp_le (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_ge ht0.le)
      _ = (4 * Real.sqrt 2 / (c * t₀)) *
            ((c * t₀ / (4 * t)) * Real.exp (-(c * t₀ / (4 * t)))) := by
          field_simp [hc.ne', ht₀_pos.ne', ht0.ne']
      _ ≤ 4 * Real.sqrt 2 / (c * t₀) := mul_le_of_le_one_right (by positivity) hze
  let g₁ : ℝ → ℝ := (Set.Ioo 0 (t₀ / 2)).indicator (fun _ ↦ 4 * Real.sqrt 2 / (c * t₀))
  have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 1) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ioo
  have hg₁_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) ≤ 2 * Real.sqrt 2 / c := by
    calc ∫ t in Set.Ioo (0 : ℝ) 1, g₁ t
        = ∫ t in Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo 0 (t₀ / 2), 4 * Real.sqrt 2 / (c * t₀) := by
          dsimp [g₁]; rw [setIntegral_indicator measurableSet_Ioo]
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) (t₀ / 2), 4 * Real.sqrt 2 / (c * t₀) :=
          setIntegral_mono_set (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
            (Filter.Eventually.of_forall Set.inter_subset_right)
      _ = 2 * Real.sqrt 2 / c := by
          rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          field_simp [hc.ne', ht₀_pos.ne']; ring
  have hf_bound : IntegrableOn f (Set.Ioo 0 1) volume ∧ (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤ C := by
    by_cases ht₀_ge : 1 / 4 ≤ t₀
    · let g₂ : ℝ → ℝ := (Set.Ici (t₀ / 2)).indicator (fun t ↦ 8 * (Real.sqrt (1 - t))⁻¹)
      have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 1) volume :=
        (integrableOn_Ioo_inv_sqrt_one_sub.const_mul 8).indicator measurableSet_Ici
      obtain ⟨hf_int, hf_le⟩ := setIntegral_Ioo_le_of_le_add hf_meas
        (fun t ht ↦ by have ht0 : 0 < t := ht.1; dsimp [f]; positivity) hg₁_int hg₂_int
        fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        by_cases hlt : t < t₀ / 2
        · dsimp [g₁]; rw [Set.indicator_of_mem (s := Set.Ioo 0 (t₀ / 2)) ⟨ht0, hlt⟩]
          have hg₂_nn : 0 ≤ g₂ t := by
            dsimp [g₂]; rw [Set.indicator_apply]; split_ifs <;> positivity
          linarith [hhead_bound t ⟨ht0, hlt⟩]
        · push Not at hlt
          have hg₁_nn : 0 ≤ g₁ t := by
            dsimp [g₁]; rw [Set.indicator_apply]; split_ifs <;> positivity
          dsimp [g₂]; rw [Set.indicator_of_mem (s := Set.Ici (t₀ / 2)) hlt]
          have h1t_pos : 0 < 1 - t := by linarith [ht.2]
          have hft_le : f t ≤ 8 * (Real.sqrt (1 - t))⁻¹ := by
            calc f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) :=
                  hf_le_exp t ht
              _ ≤ 1 / (t * Real.sqrt (1 - t)) :=
                  div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by
                    have : 0 ≤ c * ((t - t₀) ^ 2 / (t * t₀)) := by positivity
                    linarith)) (by positivity)
              _ ≤ 1 / ((1 / 8) * Real.sqrt (1 - t)) :=
                  div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
              _ = 8 * (Real.sqrt (1 - t))⁻¹ := by
                  field_simp [(Real.sqrt_pos.mpr h1t_pos).ne']
          linarith
      have hg₂_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) ≤ 8 * I_sqrt := by
        calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂ t
            ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 8 * (Real.sqrt (1 - t))⁻¹ :=
              integral_mono hg₂_int (integrableOn_Ioo_inv_sqrt_one_sub.const_mul 8)
                fun t ↦ by
                  dsimp [g₂]; rw [Set.indicator_apply]; split_ifs
                  · exact le_rfl
                  · exact mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = 8 * I_sqrt := integral_const_mul _ _
      exact ⟨hf_int, hf_le.trans (by
        dsimp [C]
        linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (Real.sqrt_nonneg 2)) hc.le,
          show 0 ≤ 4 * Real.sqrt 2 by positivity])⟩
    · push Not at ht₀_ge
      let g₂a : ℝ → ℝ := (Set.Icc (t₀ / 2) (2 * t₀)).indicator (fun _ ↦ 2 * Real.sqrt 2 / t₀)
      let g₂b : ℝ → ℝ := (Set.Ioc (2 * t₀) (1 / 2)).indicator
        (fun t ↦ (Real.sqrt 2 / (2 * t₀)) * Real.exp (-t / (4 * t₀ / c)))
      let g₂c : ℝ → ℝ := (Set.Ioi (1 / 2)).indicator (fun t ↦ 2 * (Real.sqrt (1 - t))⁻¹)
      have hg₂a_int : IntegrableOn g₂a (Set.Ioo 0 1) volume :=
        (integrableOn_const (C := 2 * Real.sqrt 2 / t₀) (s := Set.Ioo (0 : ℝ) 1)
          (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Icc
      have hg₂b_base := integrable_exp_neg_div_Ioi (by positivity : 0 < 4 * t₀ / c)
      have hg₂b_full : IntegrableOn
          (fun t : ℝ ↦ (Real.sqrt 2 / (2 * t₀)) * Real.exp (-t / (4 * t₀ / c)))
          (Set.Ioo 0 1) volume :=
        (hg₂b_base.1.mono_set Set.Ioo_subset_Ioi_self).const_mul _
      have hg₂b_int : IntegrableOn g₂b (Set.Ioo 0 1) volume :=
        hg₂b_full.indicator measurableSet_Ioc
      have hg₂c_int : IntegrableOn g₂c (Set.Ioo 0 1) volume :=
        (integrableOn_Ioo_inv_sqrt_one_sub.const_mul 2).indicator measurableSet_Ioi
      obtain ⟨hf_int, hf_le⟩ := setIntegral_Ioo_le_of_le_add hf_meas
        (fun t ht ↦ by have ht0 : 0 < t := ht.1; dsimp [f]; positivity) hg₁_int
        (hg₂a_int.add (hg₂b_int.add hg₂c_int)) fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have hg₁_nn : 0 ≤ g₁ t := by
          dsimp [g₁]; rw [Set.indicator_apply]; split_ifs <;> positivity
        have hg₂a_nn : 0 ≤ g₂a t := by
          dsimp [g₂a]; rw [Set.indicator_apply]; split_ifs <;> positivity
        have hg₂b_nn : 0 ≤ g₂b t := by
          dsimp [g₂b]; rw [Set.indicator_apply]; split_ifs <;> positivity
        have hg₂c_nn : 0 ≤ g₂c t := by
          dsimp [g₂c]; rw [Set.indicator_apply]; split_ifs <;> positivity
        by_cases h1 : t < t₀ / 2
        · dsimp [g₁]; rw [Set.indicator_of_mem (s := Set.Ioo 0 (t₀ / 2)) ⟨ht0, h1⟩]
          linarith [hhead_bound t ⟨ht0, h1⟩]
        · push Not at h1
          by_cases h2 : t ≤ 2 * t₀
          · dsimp [g₂a]
            rw [Set.indicator_of_mem (s := Set.Icc (t₀ / 2) (2 * t₀)) ⟨h1, h2⟩]
            have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub (t := t) (by linarith)
            have hft_le : f t ≤ 2 * Real.sqrt 2 / t₀ := by
              calc f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) :=
                    hf_le_exp t ht
                _ ≤ 1 / ((t₀ / 2) * (1 / Real.sqrt 2)) :=
                    div_le_div₀ (by positivity) (Real.exp_le_one_iff.mpr (by
                      have : 0 ≤ c * ((t - t₀) ^ 2 / (t * t₀)) := by positivity
                      linarith)) (by positivity) (mul_le_mul h1 hsqrt_ge (by positivity) ht0.le)
                _ = 2 * Real.sqrt 2 / t₀ := by field_simp [ht₀_pos.ne']
            linarith
          · push Not at h2
            by_cases h3 : t ≤ 1 / 2
            · dsimp [g₂b]; rw [Set.indicator_of_mem (s := Set.Ioc (2 * t₀) (1 / 2)) ⟨h2, h3⟩]
              have hsqrt_ge := one_div_sqrt_two_le_sqrt_one_sub (t := t) h3
              have hgap : (t / 2) ^ 2 ≤ (t - t₀) ^ 2 := by nlinarith
              have hquad_t : t / (4 * t₀) ≤ (t - t₀) ^ 2 / (t * t₀) := by
                calc t / (4 * t₀) = (t / 2) ^ 2 / (t * t₀) := by
                      field_simp [ht0.ne', ht₀_pos.ne']; ring
                  _ ≤ (t - t₀) ^ 2 / (t * t₀) := div_le_div_of_nonneg_right hgap (by positivity)
              have hexp_le : Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) ≤
                  Real.exp (-t / (4 * t₀ / c)) := by
                refine Real.exp_le_exp.mpr ?_
                have : -t / (4 * t₀ / c) = -(c * (t / (4 * t₀))) := by
                  field_simp [hc.ne', ht₀_pos.ne']
                nlinarith
              have hft_le : f t ≤ (Real.sqrt 2 / (2 * t₀)) * Real.exp (-t / (4 * t₀ / c)) := by
                calc f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) :=
                      hf_le_exp t ht
                  _ ≤ Real.exp (-t / (4 * t₀ / c)) / ((2 * t₀) * (1 / Real.sqrt 2)) :=
                      div_le_div₀ (by positivity) hexp_le (by positivity)
                        (mul_le_mul h2.le hsqrt_ge (by positivity) ht0.le)
                  _ = (Real.sqrt 2 / (2 * t₀)) * Real.exp (-t / (4 * t₀ / c)) := by
                      field_simp [ht₀_pos.ne']
              linarith
            · push Not at h3
              dsimp [g₂c]; rw [Set.indicator_of_mem (s := Set.Ioi (1 / 2)) h3]
              have h1t_pos : 0 < 1 - t := by linarith [ht.2]
              have hft_le : f t ≤ 2 * (Real.sqrt (1 - t))⁻¹ := by
                calc f t ≤ Real.exp (-c * ((t - t₀) ^ 2 / (t * t₀))) / (t * Real.sqrt (1 - t)) :=
                      hf_le_exp t ht
                  _ ≤ 1 / ((1 / 2) * Real.sqrt (1 - t)) :=
                      div_le_div₀ (by positivity) (Real.exp_le_one_iff.mpr (by
                        have : 0 ≤ c * ((t - t₀) ^ 2 / (t * t₀)) := by positivity
                        linarith)) (by positivity)
                        (mul_le_mul_of_nonneg_right h3.le (Real.sqrt_nonneg _))
                  _ = 2 * (Real.sqrt (1 - t))⁻¹ := by
                      field_simp [(Real.sqrt_pos.mpr h1t_pos).ne']
              linarith
      have hg₂a_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂a t) ≤ 4 * Real.sqrt 2 := by
        calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂a t
            = ∫ t in Set.Ioo (0 : ℝ) 1 ∩ Set.Icc (t₀ / 2) (2 * t₀),
                2 * Real.sqrt 2 / t₀ := by
              dsimp [g₂a]; rw [setIntegral_indicator measurableSet_Icc]
          _ ≤ ∫ t in Set.Icc (t₀ / 2) (2 * t₀), 2 * Real.sqrt 2 / t₀ :=
              setIntegral_mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne))
                (Filter.Eventually.of_forall fun _ ↦ by positivity)
                (Filter.Eventually.of_forall Set.inter_subset_right)
          _ ≤ 4 * Real.sqrt 2 := by
              rw [setIntegral_const, measureReal_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
              have heq : (2 * t₀ - t₀ / 2) * (2 * Real.sqrt 2 / t₀) = 3 * Real.sqrt 2 := by
                field_simp [ht₀_pos.ne']; ring
              linarith [Real.sqrt_nonneg 2]
      have hg₂b_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂b t) ≤ 2 * Real.sqrt 2 / c := by
        calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂b t
            ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
                (Real.sqrt 2 / (2 * t₀)) * Real.exp (-t / (4 * t₀ / c)) :=
              integral_mono hg₂b_int hg₂b_full fun t ↦ by
                dsimp [g₂b]; rw [Set.indicator_apply]; split_ifs
                · exact le_rfl
                · exact mul_nonneg (by positivity) (Real.exp_pos _).le
          _ = (Real.sqrt 2 / (2 * t₀)) *
                ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-t / (4 * t₀ / c)) := integral_const_mul _ _
          _ ≤ (Real.sqrt 2 / (2 * t₀)) *
                ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / (4 * t₀ / c)) :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hg₂b_base.1
                  (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
                  (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self)) (by positivity)
          _ = 2 * Real.sqrt 2 / c := by
              rw [hg₂b_base.2]; field_simp [hc.ne', ht₀_pos.ne']; ring
      have hg₂c_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂c t) ≤ 2 * I_sqrt := by
        calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂c t
            ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 2 * (Real.sqrt (1 - t))⁻¹ :=
              integral_mono hg₂c_int (integrableOn_Ioo_inv_sqrt_one_sub.const_mul 2) fun t ↦ by
                dsimp [g₂c]; rw [Set.indicator_apply]; split_ifs
                · exact le_rfl
                · exact mul_nonneg zero_le_two (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = 2 * I_sqrt := integral_const_mul _ _
      have hsplit_sum : (∫ t in Set.Ioo (0 : ℝ) 1, (g₂a + (g₂b + g₂c)) t) =
          (∫ t in Set.Ioo (0 : ℝ) 1, g₂a t) +
            ((∫ t in Set.Ioo (0 : ℝ) 1, g₂b t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂c t)) := by
        calc ∫ t in Set.Ioo (0 : ℝ) 1, (g₂a + (g₂b + g₂c)) t
            = (∫ t in Set.Ioo (0 : ℝ) 1, g₂a t) +
                ∫ t in Set.Ioo (0 : ℝ) 1, (g₂b t + g₂c t) :=
              integral_add hg₂a_int (hg₂b_int.add hg₂c_int)
          _ = (∫ t in Set.Ioo (0 : ℝ) 1, g₂a t) +
                ((∫ t in Set.Ioo (0 : ℝ) 1, g₂b t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂c t)) := by
              rw [integral_add hg₂b_int hg₂c_int]
      have hsum_ub : (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤
          2 * Real.sqrt 2 / c + (4 * Real.sqrt 2 + (2 * Real.sqrt 2 / c + 2 * I_sqrt)) := by
        linarith [hf_le, hsplit_sum, hg₁_le, hg₂a_le, hg₂b_le, hg₂c_le]
      have hdiv_le : 2 * Real.sqrt 2 / c ≤ 8 * Real.sqrt 2 / c :=
        div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg 2]) hc.le
      refine ⟨hf_int, hsum_ub.trans ?_⟩
      dsimp [C]
      linarith [hdiv_le, hI_sqrt_nn]
  have heq_mul : (fun t : ℝ ↦ Real.exp (δ * perezU x y t) / (t * Real.sqrt (1 - t))) =
      (fun t : ℝ ↦ Real.exp (δ * perezU x y t₀) * f t) := by
    ext t; dsimp [f]
    have hexp : δ * perezU x y t = δ * perezU x y t₀ + δ * (perezU x y t - perezU x y t₀) := by
      ring
    rw [hexp, Real.exp_add, mul_div_assoc]
  rw [heq_mul]
  refine ⟨hf_bound.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hf_bound.2 (Real.exp_pos _).le

end UrbinaLemma

end Papers.arxiv_2208_11864
