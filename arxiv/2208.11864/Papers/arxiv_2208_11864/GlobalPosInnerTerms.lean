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
public import Papers.arxiv_2208_11864.KernelRepresentation

/-!
# Global Positive-Inner-Product ($b > 0$) Radial Terms $I$, $II$, $III$

Defines `posInnerTermI`, `posInnerTermII`, and `posInnerTermIII` on $(0, 1)$, proves their
exact coincidence with `kernelTermI`, `kernelTermII`, and `kernelTermIII` (yielding
`abs_gaussianRieszKernel_le_posInnerTerms`), and establishes the bounds for terms $II$ and $III$
in the global $b > 0$ regime (Section 2, lines 814–880) of Navas, Pineda, and Urbina
(`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».posInnerTermI`,
  `Papers.«arxiv-2208.11864».posInnerTermII`,
  `Papers.«arxiv-2208.11864».posInnerTermIII`.
- `Papers.«arxiv-2208.11864».posInnerTermI_eq_kernelTermI`,
  `Papers.«arxiv-2208.11864».posInnerTermII_eq_kernelTermII`,
  `Papers.«arxiv-2208.11864».posInnerTermIII_eq_kernelTermIII`,
  `Papers.«arxiv-2208.11864».abs_gaussianRieszKernel_le_posInnerTerms`.
- `Papers.«arxiv-2208.11864».neg_log_sqrt_one_sub_nonneg`,
  `Papers.«arxiv-2208.11864».rpow_neg_log_sqrt_nonneg`,
  `Papers.«arxiv-2208.11864».neg_log_sqrt_one_sub_le_self`,
  `Papers.«arxiv-2208.11864».measurable_neg_log_sqrt`,
  `Papers.«arxiv-2208.11864».measurable_perezU`,
  `Papers.«arxiv-2208.11864».integrableOn_Ioo_indicator_of_subset`,
  `Papers.«arxiv-2208.11864».integral_Ioo_indicator_of_subset`.
- `Papers.«arxiv-2208.11864».global_pos_inner_term_II_bound`,
  `Papers.«arxiv-2208.11864».global_pos_inner_term_III_bound`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 628, 677, 721, 814–880: `posInnerTermI`, `posInnerTermII`,
    `posInnerTermIII`, `global_pos_inner_term_II_bound`, `global_pos_inner_term_III_bound`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set

section GlobalPositiveInnerTerms

variable {d : ℕ}

/-- First radial kernel integral $I(x, y)$ on $(0, 1)$ (line 628). -/
@[expose] noncomputable def posInnerTermI (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1,
    (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
      (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
      (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t)))

/-- Definitional unfolding of `posInnerTermI`. -/
lemma posInnerTermI_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermI d β x y =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) := rfl

/-- Second radial kernel integral $II(x, y)$ on $(0, 1)$ (line 677). -/
@[expose] noncomputable def posInnerTermII (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1,
    (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
      (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
      (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2))

/-- Definitional unfolding of `posInnerTermII`. -/
lemma posInnerTermII_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermII d β x y =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)) := rfl

/-- Third radial kernel integral $III(x, y)$ on $(0, 1)$ (line 721). -/
@[expose] noncomputable def posInnerTermIII (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1,
    (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
      (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
      ((d : ℝ) / (2 * t))

/-- Definitional unfolding of `posInnerTermIII`. -/
lemma posInnerTermIII_def (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermIII d β x y =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          ((d : ℝ) / (2 * t)) := rfl

/-- Exact equality `posInnerTermI d β x y = kernelTermI d β x y`. -/
lemma posInnerTermI_eq_kernelTermI (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermI d β x y = kernelTermI d β x y := by
  rw [posInnerTermI_def, kernelTermI_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hpow : t ^ ((d : ℝ) / 2 + 1) = t ^ ((d : ℝ) / 2) * t := Real.rpow_add_one ht0.ne' _
  have hdt_ne : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  have hsq_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  rw [perezU_def, hpow]
  field_simp [ht0.ne', hdt_ne, hsq_ne]

/-- Exact equality `posInnerTermII d β x y = kernelTermII d β x y`. -/
lemma posInnerTermII_eq_kernelTermII (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermII d β x y = kernelTermII d β x y := by
  rw [posInnerTermII_def, kernelTermII_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have hpow : t ^ ((d : ℝ) / 2 + 1) = t ^ ((d : ℝ) / 2) * t := Real.rpow_add_one ht0.ne' _
  have hdt_ne : t ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  rw [perezU_def, hpow]
  field_simp [ht0.ne', hdt_ne]

/-- Exact equality `posInnerTermIII d β x y = kernelTermIII d β x y`. -/
lemma posInnerTermIII_eq_kernelTermIII (d : ℕ) (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    posInnerTermIII d β x y = kernelTermIII d β x y := by
  rw [posInnerTermIII_def, kernelTermIII_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [perezU_def, neg_div]
  ring

/-- Pointwise bound on `|gaussianRieszKernel d β x y|` by a constant multiple of
`posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y`. -/
theorem abs_gaussianRieszKernel_le_posInnerTerms (d : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      |gaussianRieszKernel d β x y| ≤
        C * (posInnerTermI d β x y + posInnerTermII d β x y + posInnerTermIII d β x y) := by
  obtain ⟨C, hC, hle⟩ := abs_gaussianRieszKernel_le_terms d hβ
  refine ⟨C, hC, fun x y hxy ↦ ?_⟩
  rw [posInnerTermI_eq_kernelTermI, posInnerTermII_eq_kernelTermII,
    posInnerTermIII_eq_kernelTermIII]
  exact hle x y hxy

/-- Nonnegativity of $-\log \sqrt{1 - t}$ on $[0, 1)$. -/
lemma neg_log_sqrt_one_sub_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ -Real.log (Real.sqrt (1 - t)) := by
  have h1t : 0 < 1 - t := by linarith
  have hsq_le1 : Real.sqrt (1 - t) ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; linarith
  linarith [Real.log_nonpos (Real.sqrt_pos.mpr h1t).le hsq_le1]

/-- Nonnegativity of $(-\log \sqrt{1 - t})^{\beta / 2}$ on $[0, 1)$. -/
lemma rpow_neg_log_sqrt_nonneg {β t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) :=
  Real.rpow_nonneg (neg_log_sqrt_one_sub_nonneg ht0 ht1) _

/-- Linear upper bound $-\log \sqrt{1 - t} \le t$ on $[0, 1/2]$. -/
lemma neg_log_sqrt_one_sub_le_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (Real.sqrt (1 - t)) ≤ t := by
  have h1t : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hexp_le : Real.exp (-2 * t) ≤ 1 - t := by
    have hinv1 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ := inv_anti₀ (by linarith) hexp
    have hinv2 : (1 + 2 * t)⁻¹ ≤ 1 - t := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have heq : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    linarith
  rw [Real.sqrt_eq_rpow, Real.log_rpow h1t]
  have hlog : -2 * t ≤ Real.log (1 - t) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h1
  linarith

/-- Measurability of $t \mapsto (-\log \sqrt{1 - t})^{\beta / 2}$ on $(0, 1)$. -/
lemma measurable_neg_log_sqrt (β : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2))
      (volume.restrict (Set.Ioo 0 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2))
      (Set.Ioo 0 1) := by
    refine ContinuousOn.rpow_const ?_ (fun t ht ↦ Or.inl ?_)
    · refine ContinuousOn.neg (ContinuousOn.log ?_ (fun t ht ↦ ?_))
      · exact ((continuous_const.sub continuous_id).sqrt).continuousOn
      · exact (Real.sqrt_pos.mpr (by linarith [ht.2])).ne'
    · have hlt : Real.sqrt (1 - t) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith [ht.1]
      linarith [Real.log_neg (Real.sqrt_pos.mpr (by linarith [ht.2])) hlt]
  exact hcont.aestronglyMeasurable measurableSet_Ioo

/-- Continuity of `perezU x y` on $(0, 1)$. -/
lemma measurable_perezU (x y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (perezU x y) (Set.Ioo 0 1) :=
  ContinuousOn.div ((continuous_const.sub (((continuous_const.sub continuous_id).sqrt).smul
    continuous_const)).norm.pow 2).continuousOn continuous_id.continuousOn fun _ ht ↦ ht.1.ne'

/-- Indicator integrability transfer on $(0, 1)$ from an open subinterval $(a, b)$. -/
lemma integrableOn_Ioo_indicator_of_subset {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume) :
    IntegrableOn ((Set.Ioo a b).indicator f) (Set.Ioo 0 1) volume :=
  (hf.integrable_indicator measurableSet_Ioo).integrableOn

/-- Indicator integral reduction on $(0, 1)$ when $(a, b) \subseteq (0, 1)$. -/
lemma integral_Ioo_indicator_of_subset {a b : ℝ} {f : ℝ → ℝ}
    (hsub : Set.Ioo a b ⊆ Set.Ioo 0 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioo a b).indicator f t = ∫ t in Set.Ioo a b, f t := by
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]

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

private lemma integral_Ioo_rpow_pos {p : ℝ} (hp : -1 < p) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, t ^ p := by
  let c : ℝ := min 1 ((1 / 2 : ℝ) ^ p)
  have hc : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hint_full : IntegrableOn (fun t : ℝ ↦ t ^ p) (Set.Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo (1 / 2) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have h1 : (∫ _ in Set.Ioo (1 / 2 : ℝ) 1, c) ≤ ∫ t in Set.Ioo (1 / 2 : ℝ) 1, t ^ p := by
    refine setIntegral_mono_on hint_c (hint_full.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
    by_cases hp0 : 0 ≤ p
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1.le hp0)
    · push Not at hp0
      have hle1 : (1 : ℝ) ≤ t ^ p := by
        simpa using Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2.le hp0.le
      exact (min_le_left _ _).trans hle1
  have h2 : (∫ t in Set.Ioo (1 / 2 : ℝ) 1, t ^ p) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ p :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _)
      (Filter.Eventually.of_forall hsub)
  have h3 : (∫ _ in Set.Ioo (1 / 2 : ℝ) 1, c) = (1 / 2) * c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  linarith

private lemma integral_Ioo_rpow_neg_log_sqrt_pos {β : ℝ} (hβ : 0 ≤ β) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) := by
  let c : ℝ := (Real.log 2) ^ (β / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hint_full : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2))
      (Set.Ioo 0 1) volume :=
    IntegrableOn.congr_fun (lemma_gamma_log_sqrt_integrable (α := β / 2 + 1) (by linarith))
      (fun _ _ ↦ by ring_nf) measurableSet_Ioo
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo (3 / 4) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsub : Set.Ioo (3 / 4 : ℝ) 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo (by norm_num) le_rfl
  have h1 : (∫ _ in Set.Ioo (3 / 4 : ℝ) 1, c) ≤
      ∫ t in Set.Ioo (3 / 4 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) := by
    refine setIntegral_mono_on hint_c (hint_full.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsq_lt : Real.sqrt (1 - t) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [ht.1]
    have hlog : Real.log 2 ≤ -Real.log (Real.sqrt (1 - t)) := by
      have hle := Real.log_le_log (Real.sqrt_pos.mpr h1t) hsq_lt
      have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith
    exact Real.rpow_le_rpow (Real.log_nonneg one_le_two) hlog (by positivity)
  have h2 : (∫ t in Set.Ioo (3 / 4 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ rpow_neg_log_sqrt_nonneg ht.1.le ht.2)
      (Filter.Eventually.of_forall hsub)
  have h3 : (∫ _ in Set.Ioo (3 / 4 : ℝ) 1, c) = (1 / 4) * c := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  linarith

/-- **Global $b > 0$ bound for integral $II$** (lines 814–873). -/
theorem global_pos_inner_term_II_bound [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β) (hε0 : 0 < ε)
    (hε_lt : ε < min (1 / (d : ℝ)) ((2 / (d : ℝ)) * (β / 2 - min (β / 4) (1 / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      0 ≤ posInnerTermII d β x y ∧
        posInnerTermII d β x y ≤
          C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  have hε1 : ε < 1 :=
    (hε_lt.trans_le (min_le_left _ _)).trans_le (div_le_one_of_le₀ hd_ge1 (by positivity))
  have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hr_pos : 0 < min (β / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hε_sub : ε * (d : ℝ) / 2 < β / 2 - min (β / 4) (1 / 2) := by
    have h1 := hε_lt.trans_le (min_le_right _ _)
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨C₁, hC₁, hdec1⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2) (c := ε) (by norm_num) hε0
  obtain ⟨Cd, hCd, hperez⟩ := perez_exp_div_rpow_le (d := d)
  let M_low : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (β / 2 - ε * (d : ℝ) / 2 - 1)
  let M_hi : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)
  have hint_low : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - ε * (d : ℝ) / 2 - 1))
      (Set.Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hint_hi : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2))
      (Set.Ioo 0 1) volume :=
    IntegrableOn.congr_fun (lemma_gamma_log_sqrt_integrable (α := β / 2 + 1) (by linarith))
      (fun _ _ ↦ by ring_nf) measurableSet_Ioo
  have hM_low_pos : 0 < M_low := integral_Ioo_rpow_pos (by linarith)
  have hM_hi_nn : 0 ≤ M_hi :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦ rpow_neg_log_sqrt_nonneg ht.1.le ht.2
  let C : ℝ :=
    ((1 / 2) * C₁ * Cd ^ (1 - ε)) * (M_low + (2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * M_hi)
  refine ⟨C, by positivity, fun x y hb hxy hy ↦ ?_⟩
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have ht₀_lt1 : t₀ < 1 := perezT0_lt_one hb hxy
  let K : ℝ := (1 / 2) * C₁ * Cd ^ (1 - ε) * (Real.exp (-(1 - ε) * perezU x y t₀) * ‖x + y‖ ^ d)
  have hK_nn : 0 ≤ K := by positivity
  let g₁ : ℝ → ℝ := (Set.Ioc 0 (1 / 2)).indicator
    (fun t ↦ K * t ^ (β / 2 - ε * (d : ℝ) / 2 - 1))
  let g₂ : ℝ → ℝ := (Set.Ioi (1 / 2)).indicator
    (fun t ↦ K * ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)))
  have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 1) volume :=
    (hint_low.const_mul K).indicator measurableSet_Ioc
  have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 1) volume :=
    ((hint_hi.const_mul ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1))).const_mul K).indicator measurableSet_Ioi
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
        (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ((measurable_neg_log_sqrt β).mul ?_).mul ?_
    · exact ((Real.continuous_exp.comp_continuousOn (measurable_perezU x y).neg).div
        (continuous_id.continuousOn.rpow_const (fun t ht ↦ Or.inl ht.1.ne'))
        (fun t ht ↦ (Real.rpow_pos_of_pos ht.1 _).ne')).aestronglyMeasurable measurableSet_Ioo
    · exact (ContinuousOn.div (s := Set.Ioo (0 : ℝ) 1)
        ((continuous_const.sub (((continuous_const.sub continuous_id).sqrt).smul
          continuous_const)).norm.pow 2).continuousOn
        (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
        fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦
          mul_ne_zero two_ne_zero (pow_ne_zero 2 ht.1.ne')).aestronglyMeasurable
        measurableSet_Ioo
  obtain ⟨_, hbound⟩ := setIntegral_Ioo_le_of_le_add hmeas_int
    (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      exact mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2) (by positivity))
        (by positivity))
    hg₁_int hg₂_int fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hL_nn := rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2
    have hstep1 : (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) * Real.exp (-ε * perezU x y t) ≤ C₁ := by
      have h1 := hdec1 (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) (by positivity)
      have hsq : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) ^ 2 = perezU x y t := by
        rw [div_pow, Real.sq_sqrt ht0.le, perezU_def]
      rwa [Real.rpow_two, hsq] at h1
    have hstep2 : Real.exp (-(1 - ε) * perezU x y t) / t ^ ((d : ℝ) / 2) ≤
        Cd ^ (1 - ε) * (Real.exp (-(1 - ε) * perezU x y t₀) / t₀ ^ ((d : ℝ) / 2)) *
          t ^ (-ε * (d : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) (hperez x y hb hxy hy t ht0 ht.2) h1e_pos.le
      rw [Real.div_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _),
        Real.mul_rpow hCd.le (by positivity),
        Real.div_rpow (Real.exp_pos _).le (Real.rpow_nonneg ht₀_pos.le _),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht₀_pos.le]
        at hpow
      have hexp_l : -perezU x y t * (1 - ε) = -(1 - ε) * perezU x y t := by ring
      have hexp_r : -perezU x y t₀ * (1 - ε) = -(1 - ε) * perezU x y t₀ := by ring
      rw [hexp_l, hexp_r] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht0.le (-ε * (d : ℝ) / 2))
      have hlhs : Real.exp (-(1 - ε) * perezU x y t) / t ^ ((d : ℝ) / 2 * (1 - ε)) *
          t ^ (-ε * (d : ℝ) / 2) = Real.exp (-(1 - ε) * perezU x y t) / t ^ ((d : ℝ) / 2) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (Real.rpow_pos_of_pos ht0 _).ne'
          (Real.rpow_pos_of_pos ht0 _).ne', mul_assoc, ← Real.rpow_add ht0]
        congr 2; ring
      rw [hlhs] at hmul
      refine hmul.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity))
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos ht₀_pos _)
        (Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_lt1.le (by nlinarith))
    have ht₀_bound := perezT0_rpow_neg_half_le hb hxy hy
    have hsplit_exp : Real.exp (-perezU x y t) =
        Real.exp (-ε * perezU x y t) * Real.exp (-(1 - ε) * perezU x y t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcore : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
          (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)) ≤
        K * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t ^ (-ε * (d : ℝ) / 2 - 1)) := by
      have hid1 : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
            (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) *
            (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)) =
          (1 / 2) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t⁻¹ *
            ((‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) * Real.exp (-ε * perezU x y t)) *
            (Real.exp (-(1 - ε) * perezU x y t) / t ^ ((d : ℝ) / 2)) := by
        rw [hsplit_exp]; field_simp [ht0.ne']
      rw [hid1]
      have hmul1 : (1 / 2) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t⁻¹ *
            ((‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) * Real.exp (-ε * perezU x y t)) *
            (Real.exp (-(1 - ε) * perezU x y t) / t ^ ((d : ℝ) / 2)) ≤
          (1 / 2) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t⁻¹ * C₁ *
            (Cd ^ (1 - ε) * (Real.exp (-(1 - ε) * perezU x y t₀) * ‖x + y‖ ^ d) *
              t ^ (-ε * (d : ℝ) / 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) ?_
          (by positivity) (by positivity)
        refine hstep2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (by positivity)) (by positivity))
        rw [div_eq_mul_inv (a := Real.exp (-(1 - ε) * perezU x y t₀)), ← Real.rpow_neg ht₀_pos.le]
        have hneg : -((d : ℝ) / 2) = -(d : ℝ) / 2 := by ring
        rw [hneg]; exact mul_le_mul_of_nonneg_left ht₀_bound (Real.exp_pos _).le
      have htpow_eq : t⁻¹ * t ^ (-ε * (d : ℝ) / 2) = t ^ (-ε * (d : ℝ) / 2 - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
      calc _ ≤ _ := hmul1
        _ = K * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
              (t⁻¹ * t ^ (-ε * (d : ℝ) / 2))) := by dsimp [K]; ring
        _ = _ := by rw [htpow_eq]
    by_cases ht_half : t ≤ 1 / 2
    · dsimp [g₁]; rw [Set.indicator_of_mem (s := Set.Ioc 0 (1 / 2)) ⟨ht0, ht_half⟩]
      have hg₂_nn : 0 ≤ g₂ t := by
        dsimp [g₂]; rw [Set.indicator_apply]; split_ifs <;> positivity
      have hlog_le : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) ≤ t ^ (β / 2) :=
        Real.rpow_le_rpow (neg_log_sqrt_one_sub_nonneg ht0.le ht.2)
          (neg_log_sqrt_one_sub_le_self ht0.le ht_half) (by positivity)
      have hlow : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t ^ (-ε * (d : ℝ) / 2 - 1) ≤
          t ^ (β / 2 - ε * (d : ℝ) / 2 - 1) := by
        calc (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t ^ (-ε * (d : ℝ) / 2 - 1)
            ≤ t ^ (β / 2) * t ^ (-ε * (d : ℝ) / 2 - 1) :=
              mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg ht0.le _)
          _ = t ^ (β / 2 - ε * (d : ℝ) / 2 - 1) := by rw [← Real.rpow_add ht0]; congr 1; ring
      linarith [hcore.trans (mul_le_mul_of_nonneg_left hlow hK_nn)]
    · push Not at ht_half
      have hg₁_nn : 0 ≤ g₁ t := by
        dsimp [g₁]; rw [Set.indicator_apply]; split_ifs <;> positivity
      dsimp [g₂]; rw [Set.indicator_of_mem (s := Set.Ioi (1 / 2)) ht_half]
      have ht_pow : t ^ (-ε * (d : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) := by
        have h1 : (1 / 2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) ≤ t ^ (ε * (d : ℝ) / 2 + 1) :=
          Real.rpow_le_rpow (by norm_num) ht_half.le (by positivity)
        have h2 : ((1 / 2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1))⁻¹ = (2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) := by
          rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
        have h3 : t ^ (-ε * (d : ℝ) / 2 - 1) = (t ^ (ε * (d : ℝ) / 2 + 1))⁻¹ := by
          rw [← Real.rpow_neg ht0.le]; congr 1; ring
        rw [h3, ← h2]; exact inv_anti₀ (by positivity) h1
      have hhi : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) * t ^ (-ε * (d : ℝ) / 2 - 1) ≤
          (2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) := by
        nlinarith
      linarith [hcore.trans (mul_le_mul_of_nonneg_left hhi hK_nn)]
  have hg₁_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) ≤ K * M_low := by
    calc ∫ t in Set.Ioo (0 : ℝ) 1, g₁ t
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, K * t ^ (β / 2 - ε * (d : ℝ) / 2 - 1) :=
          setIntegral_mono_on hg₁_int (hint_low.const_mul K) measurableSet_Ioo fun t ht ↦ by
            dsimp [g₁]; rw [Set.indicator_apply]; split_ifs
            · exact le_rfl
            · exact mul_nonneg hK_nn (Real.rpow_nonneg ht.1.le _)
      _ = K * M_low := integral_const_mul _ _
  have hg₂_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) ≤
      K * ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * M_hi) := by
    calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂ t
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            K * ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)) :=
          setIntegral_mono_on hg₂_int ((hint_hi.const_mul _).const_mul K) measurableSet_Ioo
            fun t ht ↦ by
              dsimp [g₂]; rw [Set.indicator_apply]; split_ifs
              · exact le_rfl
              · exact mul_nonneg hK_nn
                  (mul_nonneg (by positivity) (rpow_neg_log_sqrt_nonneg ht.1.le ht.2))
      _ = K * ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * M_hi) := by
          rw [integral_const_mul, integral_const_mul]
  rw [posInnerTermII_def]
  refine ⟨setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    exact mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2) (by positivity))
      (by positivity), ?_⟩
  calc _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) := hbound
      _ ≤ K * M_low + K * ((2 : ℝ) ^ (ε * (d : ℝ) / 2 + 1) * M_hi) := add_le_add hg₁_le hg₂_le
      _ = C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y t₀) := by dsimp [C, K]; ring

/-- **Global $b > 0$ bound for integral $III$** (lines 875–880). -/
theorem global_pos_inner_term_III_bound [NeZero d] {β ε : ℝ} (hβ : 1 ≤ β) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      0 ≤ posInnerTermIII d β x y ∧
        posInnerTermIII d β x y ≤
          C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y (perezT0 x y)) := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd_ge1
  obtain ⟨Cd, hCd, hperez⟩ := perez_exp_div_rpow_le (d := d)
  have hint_0h : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t)
      (Set.Ioo 0 (1 / 2)) volume := lemma_log_sqrt_integral_zero_half (by linarith)
  have hint_hi : IntegrableOn (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2))
      (Set.Ioo 0 1) volume :=
    IntegrableOn.congr_fun (lemma_gamma_log_sqrt_integrable (α := β / 2 + 1) (by linarith))
      (fun _ _ ↦ by ring_nf) measurableSet_Ioo
  let M₁ : ℝ := ∫ t in Set.Ioo (0 : ℝ) (1 / 2), (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t
  let M₂ : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)
  have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    div_nonneg (rpow_neg_log_sqrt_nonneg ht.1.le (by linarith [ht.2])) ht.1.le
  have hM₂_pos : 0 < M₂ := integral_Ioo_rpow_neg_log_sqrt_pos (by linarith)
  have hM_sum : 0 < M₁ + 2 * M₂ := by linarith
  let C : ℝ := ((d : ℝ) / 2 * Cd) * (M₁ + 2 * M₂)
  refine ⟨C, by positivity, fun x y hb hxy hy ↦ ?_⟩
  set t₀ := perezT0 x y
  have ht₀_pos : 0 < t₀ := perezT0_pos hb hxy
  have hu₀_nn : 0 ≤ perezU x y t₀ := by rw [perezU_def]; positivity
  let K : ℝ := ((d : ℝ) / 2 * Cd) * (Real.exp (-(1 - ε) * perezU x y t₀) * ‖x + y‖ ^ d)
  have hK_nn : 0 ≤ K := by positivity
  let g₁ : ℝ → ℝ := (Set.Ioo 0 (1 / 2)).indicator
    (fun t ↦ K * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t))
  let g₂ : ℝ → ℝ := (Set.Ici (1 / 2)).indicator
    (fun t ↦ K * (2 * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)))
  have hsub_0h : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo le_rfl (by norm_num)
  have hg₁_int : IntegrableOn g₁ (Set.Ioo 0 1) volume :=
    integrableOn_Ioo_indicator_of_subset (hint_0h.const_mul K)
  have hg₂_int : IntegrableOn g₂ (Set.Ioo 0 1) volume :=
    ((hint_hi.const_mul 2).const_mul K).indicator measurableSet_Ici
  have hmeas_int : AEStronglyMeasurable
      (fun t : ℝ ↦ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
        (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) * ((d : ℝ) / (2 * t)))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ((measurable_neg_log_sqrt β).mul ?_).mul ?_
    · exact ((Real.continuous_exp.comp_continuousOn (measurable_perezU x y).neg).div
        (continuous_id.continuousOn.rpow_const (fun t ht ↦ Or.inl ht.1.ne'))
        (fun t ht ↦ (Real.rpow_pos_of_pos ht.1 _).ne')).aestronglyMeasurable measurableSet_Ioo
    · exact (continuousOn_const.div (s := Set.Ioo (0 : ℝ) 1)
        (continuousOn_const.mul continuous_id.continuousOn)
        fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦
          mul_ne_zero two_ne_zero ht.1.ne').aestronglyMeasurable measurableSet_Ioo
  obtain ⟨_, hbound⟩ := setIntegral_Ioo_le_of_le_add hmeas_int
    (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      exact mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2) (by positivity))
        (by positivity))
    hg₁_int hg₂_int fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hL_nn := rpow_neg_log_sqrt_nonneg (β := β) ht0.le ht.2
    have hexp_t₀ : Real.exp (-perezU x y t₀) * t₀ ^ (-(d : ℝ) / 2) ≤
        Real.exp (-(1 - ε) * perezU x y t₀) * ‖x + y‖ ^ d :=
      mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
        (perezT0_rpow_neg_half_le hb hxy hy) (by positivity) (Real.exp_pos _).le
    have hp : Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2) ≤
        Cd * (Real.exp (-perezU x y t₀) * t₀ ^ (-(d : ℝ) / 2)) := by
      have hp0 := hperez x y hb hxy hy t ht0 ht.2
      rw [div_eq_mul_inv (a := Real.exp (-perezU x y t₀)), ← Real.rpow_neg ht₀_pos.le] at hp0
      have hneg : -((d : ℝ) / 2) = -(d : ℝ) / 2 := by ring
      rwa [hneg] at hp0
    have hcore : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) *
          (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) * ((d : ℝ) / (2 * t)) ≤
        K * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by
      calc _ = ((d : ℝ) / 2) * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) *
              (Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)) := by ring
        _ ≤ ((d : ℝ) / 2) * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) *
              (Cd * (Real.exp (-perezU x y t₀) * t₀ ^ (-(d : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ ((d : ℝ) / 2) * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) *
              (Cd * (Real.exp (-(1 - ε) * perezU x y t₀) * ‖x + y‖ ^ d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_t₀ hCd.le) (by positivity)
        _ = K * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t) := by dsimp [K]; ring
    by_cases ht_half : t < 1 / 2
    · dsimp [g₁]; rw [Set.indicator_of_mem (s := Set.Ioo 0 (1 / 2)) ⟨ht0, ht_half⟩]
      have hg₂_nn : 0 ≤ g₂ t := by
        dsimp [g₂]; rw [Set.indicator_apply]; split_ifs <;> positivity
      linarith
    · push Not at ht_half
      have hg₁_nn : 0 ≤ g₁ t := by
        dsimp [g₁]; rw [Set.indicator_apply]; split_ifs <;> positivity
      dsimp [g₂]; rw [Set.indicator_of_mem (s := Set.Ici (1 / 2)) ht_half]
      have hdiv_le : (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ≤
          2 * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) := by rw [div_le_iff₀ ht0]; nlinarith
      linarith [hcore.trans (mul_le_mul_of_nonneg_left hdiv_le hK_nn)]
  have hg₁_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) ≤ K * M₁ := by
    rw [integral_Ioo_indicator_of_subset hsub_0h, integral_const_mul]
  have hg₂_le : (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) ≤ K * (2 * M₂) := by
    calc ∫ t in Set.Ioo (0 : ℝ) 1, g₂ t
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1, K * (2 * (-Real.log (Real.sqrt (1 - t))) ^ (β / 2)) :=
          setIntegral_mono_on hg₂_int ((hint_hi.const_mul 2).const_mul K) measurableSet_Ioo
            fun t ht ↦ by
              dsimp [g₂]; rw [Set.indicator_apply]; split_ifs
              · exact le_rfl
              · exact mul_nonneg hK_nn
                  (mul_nonneg zero_le_two (rpow_neg_log_sqrt_nonneg ht.1.le ht.2))
      _ = K * (2 * M₂) := by rw [integral_const_mul, integral_const_mul]
  rw [posInnerTermIII_def]
  refine ⟨setIntegral_nonneg measurableSet_Ioo fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    exact mul_nonneg (mul_nonneg (rpow_neg_log_sqrt_nonneg ht0.le ht.2) (by positivity))
      (by positivity), ?_⟩
  calc _ ≤ (∫ t in Set.Ioo (0 : ℝ) 1, g₁ t) + (∫ t in Set.Ioo (0 : ℝ) 1, g₂ t) := hbound
      _ ≤ K * M₁ + K * (2 * M₂) := add_le_add hg₁_le hg₂_le
      _ = C * ‖x + y‖ ^ d * Real.exp (-(1 - ε) * perezU x y t₀) := by dsimp [C, K]; ring

end GlobalPositiveInnerTerms

end Papers.arxiv_2208_11864
