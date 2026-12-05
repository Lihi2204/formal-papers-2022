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

public import Papers.arxiv_2208_11864.UrbinaLemma
public import Papers.arxiv_2208_11864.GlobalPosInnerTerms

/-!
# Global Positive-Inner-Product ($b > 0$) Kernel Bounds

Formalizes the bound for term $I$ via Urbina's Lemma 4.36 and combines terms $I$, $II$, $III$
with `abs_gaussianRieszKernel_le_posInnerTerms` to obtain the global $b > 0$ pointwise kernel
estimates in both the small-norm regime (`‖x‖ ≤ 1 ∨ ‖x - y‖ < 1`) and the large-norm regime
(`1 ≤ ‖x‖ ∧ 1 ≤ ‖x - y‖`) from Section 2 (lines 880–960) of Navas, Pineda, and Urbina
(`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».global_pos_inner_kernel_bound_small`,
  `Papers.«arxiv-2208.11864».global_pos_inner_kernel_bound_large`,
  `Papers.«arxiv-2208.11864».global_pos_inner_gaussianRieszKernel_bound_small`,
  `Papers.«arxiv-2208.11864».global_pos_inner_gaussianRieszKernel_bound_large`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 880–960: `global_pos_inner_kernel_bound_small`,
    `global_pos_inner_kernel_bound_large`, `global_pos_inner_gaussianRieszKernel_bound_small`,
    `global_pos_inner_gaussianRieszKernel_bound_large`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set

section GlobalPositiveInnerKernel

variable {d : ℕ}

private lemma half_inv_sqrt_two_le_sqrt_one_sub {t : ℝ} (ht : t ≤ 1 / 2) :
    1 / Real.sqrt 2 ≤ Real.sqrt (1 - t) := by
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((1 - t) * 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (1 - t) * Real.sqrt 2 := Real.sqrt_mul (by linarith) 2

private lemma global_pos_inner_term_I_raw_bound [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β) (hε0 : 0 < ε)
    (hε_lt : ε < 1 / (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      0 ≤ posInnerTermI d β x y ∧
        posInnerTermI d β x y ≤
          C * ‖x‖ * (1 + perezT0 x y * perezT0 x y ^ (-(d : ℝ) / 2)) *
            Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hε1 : ε < 1 := hε_lt.trans_le (div_le_one_of_le₀ hd_ge1 (by positivity))
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε1
  obtain ⟨C₁, hC₁, hdec1⟩ := exp_rpow_mul_exp_neg_sq_le (α := 1) (c := ε) zero_le_one hε0
  obtain ⟨Cd, hCd, hperez⟩ := perez_exp_div_rpow_le (d := d)
  have hint_hi : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
      Real.sqrt (1 - t)) (Set.Ioo (1 / 2) 1) volume :=
    lemma_log_sqrt_integral_half_one (by linarith)
  have hint_0h : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t)
      (Set.Ioo 0 (1 / 2)) volume := lemma_log_sqrt_integral_zero_half (by linarith)
  let M_hi : ℝ := ∫ t in Set.Ioo (1 / 2 : ℝ) 1,
    (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)
  let M_0h : ℝ := ∫ t in Set.Ioo (0 : ℝ) (1 / 2),
    (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t
  have hM_hi_pos : 0 < M_hi := by
    let c : ℝ := (Real.log 2) ^ (β / 2)
    have hc : 0 < c := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
    have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo (3 / 4) 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hsub : Set.Ioo (3 / 4 : ℝ) 1 ⊆ Set.Ioo (1 / 2) 1 := Set.Ioo_subset_Ioo (by norm_num) le_rfl
    have h1 : (∫ _ in Set.Ioo (3 / 4 : ℝ) 1, c) ≤
        ∫ t in Set.Ioo (3 / 4 : ℝ) 1,
          (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t) := by
      refine setIntegral_mono_on hint_c (hint_hi.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t
      have hsq_lt : Real.sqrt (1 - t) ≤ 1 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [ht.1]
      have hlog : Real.log 2 ≤ -Real.log (Real.sqrt (1 - t)) := by
        have hle := Real.log_le_log hsq_pos hsq_lt
        have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        linarith
      calc c ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) :=
            Real.rpow_le_rpow (Real.log_nonneg one_le_two) hlog (by positivity)
        _ ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t) :=
            le_div_self (rpow_neg_log_sqrt_nonneg (by linarith [ht.1]) ht.2) hsq_pos (by linarith)
    have h2 : (∫ t in Set.Ioo (3 / 4 : ℝ) 1,
          (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) ≤ M_hi :=
      setIntegral_mono_set hint_hi
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          div_nonneg (rpow_neg_log_sqrt_nonneg (by linarith [ht.1]) ht.2) (Real.sqrt_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have h3 : (∫ _ in Set.Ioo (3 / 4 : ℝ) 1, c) = (1 / 4) * c := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
    linarith
  have hM_0h_nn : 0 ≤ M_0h := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    div_nonneg (rpow_neg_log_sqrt_nonneg ht.1.le (by linarith [ht.2])) ht.1.le
  let η : ℝ := 2 / (d : ℝ) - ε
  have hη_pos : 0 < η := by
    have h1 : 1 / (d : ℝ) < 2 / (d : ℝ) := div_lt_div_of_pos_right one_lt_two (by positivity)
    dsimp [η]; linarith
  obtain ⟨Cu, hCu, hurb⟩ := urbina_lemma_4_36_integral (d := d) (δ := -η) (by linarith)
  let C_hi : ℝ := C₁ * (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * M_hi
  let C_low : ℝ := max (C₁ * Real.sqrt 2 * M_0h) (C₁ * Cd ^ (((d : ℝ) - 2) / (d : ℝ)) * Cu)
  let C : ℝ := C_hi + C_low
  have hae_half : ∀ᵐ t : ℝ, t ≠ 1 / 2 := compl_mem_ae_iff.mpr (measure_singleton _)
  refine ⟨C, by positivity, fun x y hb hxy hy ↦ ?_⟩
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have hsub_hi : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have hsub_0h : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo le_rfl (by norm_num)
  let K_hi : ℝ := C₁ * ‖x‖ * (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * Real.exp (-(1 - ε) * perezU x y t₀)
  let g_hi : ℝ → ℝ := (Set.Ioo (1 / 2) 1).indicator
    (fun t ↦ K_hi * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)))
  have hg_hi_int : IntegrableOn g_hi (Set.Ioo 0 1) volume :=
    integrableOn_Ioo_indicator_of_subset (hint_hi.const_mul K_hi)
  have hg_hi_le : (∫ t in Set.Ioo (0 : ℝ) 1, g_hi t) ≤
      C_hi * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := by
    rw [integral_Ioo_indicator_of_subset hsub_hi, integral_const_mul]
    dsimp [C_hi, K_hi, M_hi]; ring_nf; exact le_rfl
  have hcore_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
        (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤
      C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-(1 - ε) * perezU x y t) / (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hL_nn := rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2
    have hstep1 : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) *
        Real.exp (-ε * perezU x y t) ≤ C₁ := by
      have h1 := hdec1 (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) (by positivity)
      have hsq : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) ^ 2 = perezU x y t := by
        rw [div_pow, Real.sq_sqrt ht0.le, perezU_def]
      rwa [Real.rpow_one, hsq] at h1
    have hsplit_exp : Real.exp (-perezU x y t) =
        Real.exp (-ε * perezU x y t) * Real.exp (-(1 - ε) * perezU x y t) := by
      rw [← Real.exp_add]; congr 1; ring
    have ht_pow : t ^ (((d : ℝ) + 1) / 2) = t ^ ((d : ℝ) / 2) * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
    have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsqrt_1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    have ht_p : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
    calc (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
            (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t)))
        = ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-(1 - ε) * perezU x y t) /
              (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) *
          ((‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) * Real.exp (-ε * perezU x y t)) := by
          rw [hsplit_exp, ht_pow]
          field_simp [ht0.ne', hsqrt_t.ne', hsqrt_1t.ne', ht_p.ne']
          rw [Real.sq_sqrt ht0.le]; ring
      _ ≤ ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-(1 - ε) * perezU x y t) /
              (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) *
          C₁ := mul_le_mul_of_nonneg_left hstep1
            (mul_nonneg (norm_nonneg x) (mul_nonneg hL_nn (by positivity)))
      _ = _ := by ring
  have hhi_bound : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
        (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤
      K_hi * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hquad := perezU_sub_perezU_perezT0_ge hb hxy hy ht0 ht.2
    have hu_ge : perezU x y t₀ ≤ perezU x y t := by
      have : 0 ≤ (1 / 4) * ((t - t₀) ^ 2 / (t * t₀)) := by positivity
      linarith
    have hexp_le :
        Real.exp (-(1 - ε) * perezU x y t) ≤ Real.exp (-(1 - ε) * perezU x y t₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht_pow : (t ^ (((d : ℝ) + 1) / 2))⁻¹ ≤ (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by
      have h1 : (1 / 2 : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ t ^ (((d : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow (by norm_num) ht.1.le (by positivity)
      have h2 : ((1 / 2 : ℝ) ^ (((d : ℝ) + 1) / 2))⁻¹ = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by
        rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
      rw [← h2]; exact inv_anti₀ (by positivity) h1
    have hL_nn := rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2
    have hsqrt_1t_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    calc _ ≤ C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-(1 - ε) * perezU x y t) /
              (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) :=
          hcore_pt t ⟨ht0, ht.2⟩
      _ = C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) *
            (Real.exp (-(1 - ε) * perezU x y t) * (t ^ (((d : ℝ) + 1) / 2))⁻¹) := by
          field_simp [(Real.rpow_pos_of_pos ht0 _).ne', hsqrt_1t_ne]
      _ ≤ C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) *
            (Real.exp (-(1 - ε) * perezU x y t₀) * (2 : ℝ) ^ (((d : ℝ) + 1) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_le ht_pow (by positivity) (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg hC₁.le (norm_nonneg x))
              (div_nonneg hL_nn (Real.sqrt_nonneg _)))
      _ = K_hi * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / Real.sqrt (1 - t)) := by
          dsimp [K_hi]; ring
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
        (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ((measurable_neg_log_sqrt β).mul ?_).mul ?_
    · exact ((Real.continuous_exp.comp_continuousOn (measurable_perezU x y).neg).div
        (continuous_id.continuousOn.rpow_const (fun t ht ↦ Or.inl ht.1.ne'))
        (fun t ht ↦ (Real.rpow_pos_of_pos ht.1 _).ne')).aestronglyMeasurable measurableSet_Ioo
    · exact (ContinuousOn.div (s := Set.Ioo (0 : ℝ) 1)
        (((continuous_const.sub (((continuous_const.sub continuous_id).sqrt).smul
          continuous_const)).norm.mul
            (continuous_const : Continuous (fun _ : ℝ ↦ ‖x‖))).continuousOn)
        (continuous_id.continuousOn.mul ((continuous_const.sub continuous_id).sqrt).continuousOn)
        fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ mul_ne_zero ht.1.ne'
          (Real.sqrt_pos.mpr
            (by change 0 < 1 - t; exact sub_pos.mpr ht.2)).ne').aestronglyMeasurable
        measurableSet_Ioo
  have hpos_nonneg : 0 ≤ posInnerTermI d β x y := by
    rw [posInnerTermI_def]
    refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      exact mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2) (by positivity))
        (by positivity)
  have hint_le_add_ae : ∀ {g₁ g₂ : ℝ → ℝ},
      IntegrableOn g₁ (Set.Ioo 0 1) volume → IntegrableOn g₂ (Set.Ioo 0 1) volume →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ 1 / 2 →
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤ g₁ t + g₂ t) →
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t)))) ≤
        (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) := by
    intro g₁ g₂ hg₁ hg₂ hdom
    have hdom_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤ g₁ t + g₂ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_half] with t ht hne
      exact hdom t ht hne
    have hint_f : IntegrableOn
        (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))))
        (Set.Ioo 0 1) volume := by
      refine (hg₁.add hg₂).mono' hmeas_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hdom_ae] with t ht hle
      have ht0 : 0 < t := ht.1
      have hnn : 0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) :=
        mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2) (by positivity))
          (by positivity)
      rw [Real.norm_of_nonneg hnn]
      exact hle
    calc ∫ t in Set.Ioo (0 : ℝ) 1,
          (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
            (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t)))
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (g₁ t + g₂ t) :=
          integral_mono_ae hint_f (hg₁.add hg₂) hdom_ae
      _ = (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) :=
          integral_add hg₁ hg₂
  by_cases hd1 : d = 1
  · subst hd1
    let K_low : ℝ := C₁ * Real.sqrt 2 * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀)
    let g_low : ℝ → ℝ := (Set.Ioo 0 (1 / 2)).indicator
      (fun t ↦ K_low * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t))
    have hg_low_int : IntegrableOn g_low (Set.Ioo 0 1) volume :=
      integrableOn_Ioo_indicator_of_subset (hint_0h.const_mul K_low)
    have hbound := hint_le_add_ae hg_low_int hg_hi_int fun t ht hne ↦ by
      have ht0 : 0 < t := ht.1
      by_cases ht_half : t < 1 / 2
      · have hg_hi_nn : 0 ≤ g_hi t := by
          dsimp [g_hi]; rw [Set.indicator_apply]; split_ifs
          · exact mul_nonneg (by positivity)
              (div_nonneg (rpow_neg_log_sqrt_nonneg ht0.le ht.2) (Real.sqrt_nonneg _))
          · exact le_rfl
        dsimp [g_low]; rw [Set.indicator_of_mem (s := Set.Ioo 0 (1 / 2)) ⟨ht0, ht_half⟩]
        have hquad := perezU_sub_perezU_perezT0_ge hb hxy hy ht0 ht.2
        have hu_ge : perezU x y t₀ ≤ perezU x y t := by
          have : 0 ≤ (1 / 4) * ((t - t₀) ^ 2 / (t * t₀)) := by positivity
          linarith
        have hexp_le :
            Real.exp (-(1 - ε) * perezU x y t) ≤ Real.exp (-(1 - ε) * perezU x y t₀) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hsqrt_ge := half_inv_sqrt_two_le_sqrt_one_sub (t := t) ht_half.le
        have ht_pow : t ^ (((1 : ℝ) + 1) / 2) = t := by
          have h1 : ((1 : ℝ) + 1) / 2 = 1 := by ring
          rw [h1, Real.rpow_one]
        have hL_nn := rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2
        have hstep : C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-(1 - ε) * perezU x y t) /
                (t ^ (((1 : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) ≤
            K_low * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by
          rw [ht_pow]
          calc C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
                  (Real.exp (-(1 - ε) * perezU x y t) / (t * Real.sqrt (1 - t))))
              ≤ C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
                  (Real.exp (-(1 - ε) * perezU x y t₀) / (t * (1 / Real.sqrt 2)))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hL_nn)
                  (by positivity)
                exact div_le_div₀ (by positivity) hexp_le (by positivity)
                  (mul_le_mul_of_nonneg_left hsqrt_ge ht0.le)
            _ = K_low * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by
                dsimp [K_low]; field_simp [ht0.ne']
        have hc1 := hcore_pt t ht; norm_num at hc1
        have hc1' : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-perezU x y t) / Real.sqrt t) *
              (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤
            C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-(1 - ε) * perezU x y t) / (t * Real.sqrt (1 - t)))) := by
          simpa [Real.sqrt_eq_rpow] using hc1
        have hstep' : C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-(1 - ε) * perezU x y t) / (t * Real.sqrt (1 - t)))) ≤
            K_low * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by
          simpa [ht_pow] using hstep
        have hmain_le : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-perezU x y t) / t ^ (((1 : ℕ) : ℝ) / 2)) *
              (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤
            K_low * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by
          have hs1 : t ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt t := by
            rw [Nat.cast_one, Real.sqrt_eq_rpow]
          rw [hs1]; exact hc1'.trans hstep'
        linarith
      · push Not at ht_half
        have hgt : 1 / 2 < t := lt_of_le_of_ne ht_half (Ne.symm hne)
        have hg_low_nn : 0 ≤ g_low t := by
          dsimp [g_low]; rw [Set.indicator_apply]; split_ifs
          · exact mul_nonneg (by positivity)
              (div_nonneg (rpow_neg_log_sqrt_nonneg ht0.le ht.2) ht0.le)
          · exact le_rfl
        dsimp [g_hi]; rw [Set.indicator_of_mem (s := Set.Ioo (1 / 2) 1) ⟨hgt, ht.2⟩]
        exact (hhi_bound t ⟨hgt, ht.2⟩).trans (le_add_of_nonneg_left hg_low_nn)
    refine ⟨hpos_nonneg, ?_⟩
    rw [posInnerTermI_def]
    have hg_low_le : (∫ t in Set.Ioo (0 : ℝ) 1, g_low t) ≤
        C_low * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := by
      rw [integral_Ioo_indicator_of_subset hsub_0h, integral_const_mul]
      calc K_low * M_0h =
            (C₁ * Real.sqrt 2 * M_0h) * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := by
            dsimp [K_low]; ring
        _ ≤ C_low * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (Real.exp_pos _).le
    have hsum_le : (C_low + C_hi) * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) ≤
        C * ‖x‖ * (1 + t₀ * t₀ ^ (-((1 : ℕ) : ℝ) / 2)) *
          Real.exp (-(1 - ε) * perezU x y t₀) := by
      have hc_le : C_low + C_hi ≤ C * (1 + t₀ * t₀ ^ (-((1 : ℕ) : ℝ) / 2)) := by
        have : 0 ≤ t₀ * t₀ ^ (-((1 : ℕ) : ℝ) / 2) := by positivity
        have : C_low + C_hi = C := by dsimp [C]; ring
        nlinarith [show 0 ≤ C by positivity]
      calc (C_low + C_hi) * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀)
          = ((C_low + C_hi) * ‖x‖) * Real.exp (-(1 - ε) * perezU x y t₀) := by ring
        _ ≤ (C * (1 + t₀ * t₀ ^ (-((1 : ℕ) : ℝ) / 2)) * ‖x‖) *
              Real.exp (-(1 - ε) * perezU x y t₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _))
              (Real.exp_pos _).le
        _ = _ := by ring
    calc _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, g_low t) + (∫ t in Set.Ioo (0 : ℝ) 1, g_hi t) := hbound
      _ ≤ C_low * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) +
            C_hi * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := add_le_add hg_low_le hg_hi_le
      _ = (C_low + C_hi) * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := by ring
      _ ≤ C * ‖x‖ * (1 + t₀ * t₀ ^ (-((1 : ℕ) : ℝ) / 2)) *
            Real.exp (-(1 - ε) * perezU x y t₀) := hsum_le
  · have hd2 : 2 ≤ d := by have : d ≠ 0 := NeZero.ne d; omega
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hα_nn : 0 ≤ ((d : ℝ) - 2) / (d : ℝ) := div_nonneg (by linarith) (by positivity)
    have hurb_xy := hurb x y hb hxy hy
    let K_low : ℝ := C₁ * ‖x‖ * Cd ^ (((d : ℝ) - 2) / (d : ℝ)) *
      (Real.exp (-(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t₀) * t₀ ^ (-((d : ℝ) - 2) / 2))
    let g_low : ℝ → ℝ := (Set.Ioo 0 (1 / 2)).indicator
      (fun t ↦ K_low * (Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t))))
    have hg_low_int : IntegrableOn g_low (Set.Ioo 0 1) volume :=
      integrableOn_Ioo_indicator_of_subset ((hurb_xy.1.mono_set hsub_0h).const_mul K_low)
    have hbound := hint_le_add_ae hg_low_int hg_hi_int fun t ht hne ↦ by
      have ht0 : 0 < t := ht.1
      by_cases ht_half : t < 1 / 2
      · have hg_hi_nn : 0 ≤ g_hi t := by
          dsimp [g_hi]; rw [Set.indicator_apply]; split_ifs
          · exact mul_nonneg (by positivity)
              (div_nonneg (rpow_neg_log_sqrt_nonneg ht0.le ht.2) (Real.sqrt_nonneg _))
          · exact le_rfl
        dsimp [g_low]; rw [Set.indicator_of_mem (s := Set.Ioo 0 (1 / 2)) ⟨ht0, ht_half⟩]
        have hlog_rpow : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) ≤ Real.sqrt t := by
          have h1 : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) ≤ t ^ (β / 2) :=
            Real.rpow_le_rpow (neg_log_sqrt_one_sub_nonneg ht0.le ht.2)
              (neg_log_sqrt_one_sub_le_self ht0.le ht_half.le) (by positivity)
          have h2 : t ^ (β / 2) ≤ t ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by linarith)
          conv_rhs => rw [Real.sqrt_eq_rpow]
          exact h1.trans h2
        have hp_pow := Real.rpow_le_rpow (by positivity)
          (hperez x y hb hxy hy t ht0 ht.2) hα_nn
        rw [Real.div_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _),
          Real.mul_rpow hCd.le (by positivity),
          Real.div_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht₀_pos.le _),
          ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht₀_pos.le]
          at hp_pow
        have hd_ne : (d : ℝ) ≠ 0 := by positivity
        have hexp_l : -perezU x y t * (((d : ℝ) - 2) / (d : ℝ)) =
            -(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t := by ring
        have hexp_r : -perezU x y t₀ * (((d : ℝ) - 2) / (d : ℝ)) =
            -(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t₀ := by ring
        have ht_exp_l : (d : ℝ) / 2 * (((d : ℝ) - 2) / (d : ℝ)) = ((d : ℝ) - 2) / 2 := by
          field_simp [hd_ne]
        rw [hexp_l, hexp_r, ht_exp_l] at hp_pow
        have hsplit_e : Real.exp (-(1 - ε) * perezU x y t) =
            Real.exp (-(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t) *
              Real.exp (-η * perezU x y t) := by
          rw [← Real.exp_add]; congr 1; dsimp [η]; field_simp [hd_ne]; ring
        have ht_split : t ^ ((d : ℝ) / 2) = t ^ (((d : ℝ) - 2) / 2) * t := by
          rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
        have ht_p_sub : 0 < t ^ (((d : ℝ) - 2) / 2) := Real.rpow_pos_of_pos ht0 _
        have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
        have hsqrt_1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
        have ht_pow1 : t ^ (((d : ℝ) + 1) / 2) = t ^ ((d : ℝ) / 2) * Real.sqrt t := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
        have hstep : C₁ * ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (Real.exp (-(1 - ε) * perezU x y t) /
                (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) ≤
            K_low * (Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t))) := by
          calc _ ≤ C₁ * ‖x‖ * (Real.sqrt t *
                  (Real.exp (-(1 - ε) * perezU x y t) /
                    (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hlog_rpow (by positivity)) (by positivity)
            _ = C₁ * ‖x‖ * (Real.exp (-(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t) /
                  t ^ (((d : ℝ) - 2) / 2)) *
                  (Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t))) := by
                rw [ht_pow1, ht_split, hsplit_e]
                field_simp [ht0.ne', hsqrt_t.ne', hsqrt_1t.ne', ht_p_sub.ne']
            _ ≤ C₁ * ‖x‖ * (Cd ^ (((d : ℝ) - 2) / (d : ℝ)) *
                  (Real.exp (-(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t₀) /
                    t₀ ^ (((d : ℝ) - 2) / 2))) *
                  (Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp_pow (by positivity)) (by positivity)
            _ = _ := by
                dsimp [K_low]
                rw [div_eq_mul_inv (a := Real.exp _), ← Real.rpow_neg ht₀_pos.le]
                have hneg : -(((d : ℝ) - 2) / 2) = -((d : ℝ) - 2) / 2 := by ring
                rw [hneg]; ring
        linarith [hcore_pt t ht]
      · push Not at ht_half
        have hgt : 1 / 2 < t := lt_of_le_of_ne ht_half (Ne.symm hne)
        have hg_low_nn : 0 ≤ g_low t := by
          dsimp [g_low]; rw [Set.indicator_apply]; split_ifs
          · exact mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le (by positivity))
          · exact le_rfl
        dsimp [g_hi]; rw [Set.indicator_of_mem (s := Set.Ioo (1 / 2) 1) ⟨hgt, ht.2⟩]
        linarith [hhi_bound t ⟨hgt, ht.2⟩]
    refine ⟨hpos_nonneg, ?_⟩
    rw [posInnerTermI_def]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hexp_t₀_id : Real.exp (-(((d : ℝ) - 2) / (d : ℝ)) * perezU x y t₀) *
          Real.exp (-η * perezU x y t₀) = Real.exp (-(1 - ε) * perezU x y t₀) := by
      rw [← Real.exp_add]; congr 1; dsimp [η]; field_simp [hd_ne]; ring
    have ht₀_id : t₀ ^ (-((d : ℝ) - 2) / 2) = t₀ * t₀ ^ (-(d : ℝ) / 2) := by
      calc t₀ ^ (-((d : ℝ) - 2) / 2) = t₀ ^ (1 + -(d : ℝ) / 2) := by congr 1; ring
        _ = t₀ ^ (1 : ℝ) * t₀ ^ (-(d : ℝ) / 2) := Real.rpow_add ht₀_pos _ _
        _ = t₀ * t₀ ^ (-(d : ℝ) / 2) := by rw [Real.rpow_one]
    have hg_low_le : (∫ t in Set.Ioo (0 : ℝ) 1, g_low t) ≤
        C_low * ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) := by
      rw [integral_Ioo_indicator_of_subset hsub_0h, integral_const_mul]
      have hint_sub : (∫ t in Set.Ioo (0 : ℝ) (1 / 2),
            Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t))) ≤
          Cu * Real.exp (-η * perezU x y t₀) :=
        (setIntegral_mono_set hurb_xy.1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
            have ht0 : 0 < t := ht.1; positivity)
          (Filter.Eventually.of_forall hsub_0h)).trans hurb_xy.2
      calc K_low * (∫ t in Set.Ioo (0 : ℝ) (1 / 2),
              Real.exp (-η * perezU x y t) / (t * Real.sqrt (1 - t)))
          ≤ K_low * (Cu * Real.exp (-η * perezU x y t₀)) :=
            mul_le_mul_of_nonneg_left hint_sub (by positivity)
        _ = (C₁ * Cd ^ (((d : ℝ) - 2) / (d : ℝ)) * Cu) * ‖x‖ *
              (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) := by
            dsimp [K_low]; rw [← hexp_t₀_id, ← ht₀_id]; ring
        _ ≤ C_low * ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
              (Real.exp_pos _).le
    have hsum_le : C_low * ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) +
          C_hi * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) ≤
        C * ‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) := by
      have hc1 : C_hi ≤ C := by dsimp [C]; linarith [show 0 ≤ C_low by positivity]
      have hc2 : C_low ≤ C := by dsimp [C]; linarith [show 0 ≤ C_hi by positivity]
      have h1 : C_low * (t₀ * t₀ ^ (-(d : ℝ) / 2)) + C_hi ≤
          C * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) := by
        have : 0 ≤ t₀ * t₀ ^ (-(d : ℝ) / 2) := by positivity
        nlinarith
      calc C_low * ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) +
              C_hi * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀)
          = (C_low * (t₀ * t₀ ^ (-(d : ℝ) / 2)) + C_hi) * ‖x‖ *
              Real.exp (-(1 - ε) * perezU x y t₀) := by ring
        _ ≤ C * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) * ‖x‖ *
              Real.exp (-(1 - ε) * perezU x y t₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (Real.exp_pos _).le
        _ = _ := by ring
    calc _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, g_low t) + (∫ t in Set.Ioo (0 : ℝ) 1, g_hi t) := hbound
      _ ≤ C_low * ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) +
            C_hi * ‖x‖ * Real.exp (-(1 - ε) * perezU x y t₀) := add_le_add hg_low_le hg_hi_le
      _ ≤ C * ‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) * Real.exp (-(1 - ε) * perezU x y t₀) :=
          hsum_le

/-- **Global $b > 0$ sum bound in the small-norm regime** (`‖x‖ ≤ 1 ∨ ‖x - y‖ < 1`,
line 957). -/
theorem global_pos_inner_kernel_bound_small [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β) (hε0 : 0 < ε)
    (hε_lt : ε < min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      (‖x‖ ≤ 1 ∨ ‖x - y‖ < 1) →
      |posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y| ≤
        C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hε_d : ε < 1 / (d : ℝ) := hε_lt.trans_le (min_le_left _ _)
  have hε1 : ε < 1 := hε_d.trans_le (div_le_one_of_le₀ hd_ge1 (by positivity))
  obtain ⟨CI, hCI, hI⟩ := global_pos_inner_term_I_raw_bound (d := d) hβ hε0 hε_d
  obtain ⟨CII, hCII, hII⟩ := global_pos_inner_term_II_bound (d := d) hβ hε0 hε_lt
  obtain ⟨CIII, hCIII, hIII⟩ := global_pos_inner_term_III_bound (d := d) hβ hε0 hε1
  refine ⟨5 * CI + CII + CIII, by positivity, fun x y hb hxy hy hcase ↦ ?_⟩
  obtain ⟨hI_nn, hI_le⟩ := hI x y hb hxy hy
  obtain ⟨hII_nn, hII_le⟩ := hII x y hb hxy hy
  obtain ⟨hIII_nn, hIII_le⟩ := hIII x y hb hxy hy
  rw [abs_of_nonneg (by linarith)]
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have ht₀_lt1 : t₀ < 1 := perezT0_lt_one hb hxy
  have ht₀_pow := perezT0_rpow_neg_half_le hb hxy hy
  have hadd_ge1 := norm_add_ge_one_of_not_mem_hyperbolicBall hb hy
  have hadd_pow_ge1 : 1 ≤ ‖x + y‖ ^ d := one_le_pow₀ hadd_ge1
  have hI_factor : ‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) ≤ 5 * ‖x + y‖ ^ d := by
    rcases hcase with hx1 | hsub1
    · have h1 : 1 + t₀ * t₀ ^ (-(d : ℝ) / 2) ≤ 2 * ‖x + y‖ ^ d := by
        have : t₀ * t₀ ^ (-(d : ℝ) / 2) ≤ 1 * ‖x + y‖ ^ d :=
          mul_le_mul ht₀_lt1.le ht₀_pow (by positivity) zero_le_one
        linarith
      calc ‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2))
          ≤ 1 * (2 * ‖x + y‖ ^ d) := mul_le_mul hx1 h1 (by positivity) zero_le_one
        _ ≤ 5 * ‖x + y‖ ^ d := by linarith
    · have hx_le_add := norm_le_norm_add_of_perezB_pos hb
      have hx_le_pow : ‖x‖ ≤ ‖x + y‖ ^ d :=
        hx_le_add.trans (le_self_pow₀ hadd_ge1 (NeZero.ne d))
      have hadd_pos : 0 < ‖x + y‖ := zero_lt_one.trans_le hadd_ge1
      have hxt0 : ‖x‖ * t₀ ≤ 4 := by
        calc ‖x‖ * t₀ ≤ ‖x‖ * (4 * (‖x - y‖ / ‖x + y‖)) :=
              mul_le_mul_of_nonneg_left (perezT0_le_four_norm_div hb hxy) (norm_nonneg _)
          _ = 4 * (‖x‖ / ‖x + y‖) * ‖x - y‖ := by ring
          _ ≤ 4 * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one hadd_pos).mpr hx_le_add)
                (by norm_num)) hsub1.le (norm_nonneg _) (by norm_num)
          _ = 4 := by ring
      have hxt0_pow : ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) ≤ 4 * ‖x + y‖ ^ d := by
        calc ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) = (‖x‖ * t₀) * t₀ ^ (-(d : ℝ) / 2) := by ring
          _ ≤ 4 * ‖x + y‖ ^ d := mul_le_mul hxt0 ht₀_pow (by positivity) (by norm_num)
      linarith [show ‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2)) =
        ‖x‖ + ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) by ring]
  have hI_final : posInnerTermI d β x y ≤
      (5 * CI) * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y t₀) := by
    calc posInnerTermI d β x y
        ≤ CI * (‖x‖ * (1 + t₀ * t₀ ^ (-(d : ℝ) / 2))) *
            Real.exp (-(1 - ε) * perezU x y t₀) := by convert hI_le using 1; ring
      _ ≤ CI * (5 * ‖x + y‖ ^ d) * Real.exp (-(1 - ε) * perezU x y t₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI_factor hCI.le)
            (Real.exp_pos _).le
      _ = _ := by ring
  linarith

/-- **Global $b > 0$ sum bound in the large-norm regime** (`1 ≤ ‖x‖ ∧ 1 ≤ ‖x - y‖`,
line 959). -/
theorem global_pos_inner_kernel_bound_large [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β) (hε0 : 0 < ε)
    (hε_lt : ε < min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      1 ≤ ‖x‖ → 1 ≤ ‖x - y‖ →
      |posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y| ≤
        C * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hε_d : ε < 1 / (d : ℝ) := hε_lt.trans_le (min_le_left _ _)
  have hε1 : ε < 1 := hε_d.trans_le (div_le_one_of_le₀ hd_ge1 (by positivity))
  obtain ⟨CI, hCI, hI⟩ := global_pos_inner_term_I_raw_bound (d := d) hβ hε0 hε_d
  obtain ⟨CII, hCII, hII⟩ := global_pos_inner_term_II_bound (d := d) hβ hε0 hε_lt
  obtain ⟨CIII, hCIII, hIII⟩ := global_pos_inner_term_III_bound (d := d) hβ hε0 hε1
  refine ⟨2 * CI + CII + CIII, by positivity, fun x y hb hxy hy hx1 _ ↦ ?_⟩
  obtain ⟨hI_nn, hI_le⟩ := hI x y hb hxy hy
  obtain ⟨hII_nn, hII_le⟩ := hII x y hb hxy hy
  obtain ⟨hIII_nn, hIII_le⟩ := hIII x y hb hxy hy
  rw [abs_of_nonneg (by linarith)]
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have ht₀_lt1 : t₀ < 1 := perezT0_lt_one hb hxy
  have ht₀_pow := perezT0_rpow_neg_half_le hb hxy hy
  have hx_le_add := norm_le_norm_add_of_perezB_pos hb
  have hadd_ge1 : 1 ≤ ‖x + y‖ := hx1.trans hx_le_add
  have hpow_le : ‖x + y‖ ^ d ≤ ‖x + y‖ ^ (d + 1) := pow_le_pow_right₀ hadd_ge1 (Nat.le_succ d)
  have hx_le_pow : ‖x‖ ≤ ‖x + y‖ ^ (d + 1) :=
    hx_le_add.trans (le_self_pow₀ hadd_ge1 (Nat.succ_ne_zero d))
  have hxt0_pow : ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) ≤ ‖x + y‖ ^ (d + 1) := by
    have hxt0 : ‖x‖ * t₀ ≤ ‖x + y‖ := by nlinarith [norm_nonneg x]
    calc ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2)) = (‖x‖ * t₀) * t₀ ^ (-(d : ℝ) / 2) := by ring
      _ ≤ ‖x + y‖ * ‖x + y‖ ^ d := mul_le_mul hxt0 ht₀_pow (by positivity) (norm_nonneg _)
      _ = ‖x + y‖ ^ (d + 1) := by ring
  have hI_final : posInnerTermI d β x y ≤
      (2 * CI) * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y t₀) := by
    calc posInnerTermI d β x y
        ≤ CI * (‖x‖ + ‖x‖ * (t₀ * t₀ ^ (-(d : ℝ) / 2))) *
            Real.exp (-(1 - ε) * perezU x y t₀) := by convert hI_le using 1; ring
      _ ≤ CI * (2 * ‖x + y‖ ^ (d + 1)) * Real.exp (-(1 - ε) * perezU x y t₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hCI.le) (Real.exp_pos _).le
      _ = _ := by ring
  have hII_final := hII_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le hCII.le) (Real.exp_pos _).le)
  have hIII_final := hIII_le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le hCIII.le) (Real.exp_pos _).le)
  linarith

/-- **Global $b > 0$ Gaussian Riesz kernel bound in the small-norm regime**
(`‖x‖ ≤ 1 ∨ ‖x - y‖ < 1`). -/
theorem global_pos_inner_gaussianRieszKernel_bound_small [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β)
    (hε0 : 0 < ε)
    (hε_lt : ε < min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      (‖x‖ ≤ 1 ∨ ‖x - y‖ < 1) →
      |gaussianRieszKernel d β x y| ≤
        C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨C₀, hC₀, hk⟩ := abs_gaussianRieszKernel_le_posInnerTerms d hβ_pos
  obtain ⟨C₁, hC₁, hsm⟩ := global_pos_inner_kernel_bound_small (d := d) hβ hε0 hε_lt
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun x y hb hxy hy hcase ↦ ?_⟩
  calc |gaussianRieszKernel d β x y|
      ≤ C₀ * (posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y) :=
        hk x y hxy
    _ ≤ C₀ * |posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hC₀.le
    _ ≤ C₀ * (C₁ * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y))) :=
        mul_le_mul_of_nonneg_left (hsm x y hb hxy hy hcase) hC₀.le
    _ = (C₀ * C₁) * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by ring

/-- **Global $b > 0$ Gaussian Riesz kernel bound in the large-norm regime**
(`1 ≤ ‖x‖ ∧ 1 ≤ ‖x - y‖`). -/
theorem global_pos_inner_gaussianRieszKernel_bound_large [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β)
    (hε0 : 0 < ε)
    (hε_lt : ε < min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      1 ≤ ‖x‖ → 1 ≤ ‖x - y‖ →
      |gaussianRieszKernel d β x y| ≤
        C * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨C₀, hC₀, hk⟩ := abs_gaussianRieszKernel_le_posInnerTerms d hβ_pos
  obtain ⟨C₁, hC₁, hlg⟩ := global_pos_inner_kernel_bound_large (d := d) hβ hε0 hε_lt
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun x y hb hxy hy hx1 hsub1 ↦ ?_⟩
  calc |gaussianRieszKernel d β x y|
      ≤ C₀ * (posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y) :=
        hk x y hxy
    _ ≤ C₀ * |posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hC₀.le
    _ ≤ C₀ * (C₁ * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y (perezT0 x y))) :=
        mul_le_mul_of_nonneg_left (hlg x y hb hxy hy hx1 hsub1) hC₀.le
    _ = (C₀ * C₁) * ‖x + y‖ ^ (d + 1) * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by ring

end GlobalPositiveInnerKernel

end Papers.arxiv_2208_11864
