module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi, "On the degree of
   approximation of continuous functions by a linear transformation of their Fourier series",
   arXiv:2202.00148, https://arxiv.org/abs/2202.00148, DOI: https://doi.org/10.46298/cm.9273.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xhevat Z. Krasniqi,
"On the degree of approximation of continuous functions by a linear transformation of their Fourier
series", arXiv:2202.00148 (v2), https://arxiv.org/abs/2202.00148 (Communications in Mathematics 30
(2022), no. 1, 37-53, DOI: 10.46298/cm.9273). Original paper copyright (c) 2022 Xhevat Z. Krasniqi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2202_00148.VariationClasses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Integral and Trigonometric Kernel Bounds

This module formalizes Section 2 (Auxiliary Results, Lemmas 6–9) of Xhevat Z. Krasniqi, *On the
degree of approximation of continuous functions by a linear transformation of their Fourier series*
(`arXiv:2202.00148v2`), including Chandra's mediate-function integral estimates for `t⁻¹ ω(t, f)`
and `ω(t, f)`, Lenski–Szal's weighted Dirichlet kernel bound, and Krasniqi's weighted
rest-bounded-variation and head-bounded-variation upper bounds for the matrix kernel `K_n(t)`.

## Main declarations

* `Papers.arxiv_2202_00148.integral_inv_mul_modulusOfContinuity_le_on`,
  `Papers.arxiv_2202_00148.integral_inv_mul_modulusOfContinuity_le_local`: integrability and
  `O(v * H(v))` growth of `∫_0^v t⁻¹ ω(t, f) dt` under mediate-function hypotheses (Chandra).
* `Papers.arxiv_2202_00148.integral_modulusOfContinuity_pi_div_le_on`: `O(m⁻² H(π / m))` bound
  on `∫_0^{π / m} ω(t, f) dt`.
* `Papers.arxiv_2202_00148.abs_sum_rpow_mul_dirichletHalf_le`: Lenski–Szal `O((m + 1)^β / t²)`
  bound for `∑_{j=0}^m (j + 1)^β sin((j + 1/2) t) / (2 sin(t / 2))`.
* `Papers.arxiv_2202_00148.abs_matrixKernel_le_inv_mul_rowPartialSum`,
  `Papers.arxiv_2202_00148.abs_matrixKernel_le_diag_div_sq`,
  `Papers.arxiv_2202_00148.abs_matrixKernel_le_zero_div_sq_of_isWeightedRowRBVRow`:
  `O(t⁻¹ A_{n,⌊π/t⌋})`, `O(a_{n,n} / t²)`, and `O(a_{n,0} / t²)` bounds for `|K_n(t)|`.

## Source correspondence

* `648-Krasniqi-1.tex` (Section 2, lines 136–241, and Section 3,
  lines 406–424):
  * Lemma 6 (, Chandra [CH2]) — `integral_inv_mul_modulusOfContinuity_le_on`,
    `integral_inv_mul_modulusOfContinuity_le_local`.
  * Lemma 7 — `integral_modulusOfContinuity_pi_div_le_on`.
  * Lemma 8 (, Lenski–Szal [LS]) — `abs_sum_rpow_mul_dirichletHalf_le`.
  * Lemma 9 (, `\eqref{eq27}`, `\eqref{eq28}`) and companion bound in
    Theorem 13 — `abs_matrixKernel_le_inv_mul_rowPartialSum`, `abs_matrixKernel_le_diag_div_sq`,
    `abs_matrixKernel_le_zero_div_sq_of_isWeightedRowRBVRow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_00148

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Chandra's Mediate-Function Integral Estimates (Lemmas 6 and 7) -/

private def tailModulusIntegral (f : C(Circle2Pi, ℝ)) (t : ℝ) : ℝ :=
  ∫ s in t..Real.pi, modulusOfContinuity f s / s ^ 2

private lemma tailModulusIntegral_nonneg (f : C(Circle2Pi, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 Real.pi) : 0 ≤ tailModulusIntegral f t :=
  intervalIntegral.integral_nonneg ht.2 fun s _ ↦
    div_nonneg (modulusOfContinuity_nonneg f s) (sq_nonneg s)

private lemma tailModulusIntegral_sub (f : C(Circle2Pi, ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    tailModulusIntegral f a - tailModulusIntegral f b =
      ∫ s in a..b, modulusOfContinuity f s / s ^ 2 := by
  have h₁ := intervalIntegrable_modulusOfContinuity_div_sq f ha (lt_of_lt_of_le ha hab)
  have h₂ := intervalIntegrable_modulusOfContinuity_div_sq f (lt_of_lt_of_le ha hab) Real.pi_pos
  have hadd := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  change (∫ s in a..b, _) + tailModulusIntegral f b = tailModulusIntegral f a at hadd
  linarith

private lemma tailModulusIntegral_antitoneOn (f : C(Circle2Pi, ℝ)) :
    AntitoneOn (tailModulusIntegral f) (Set.Ioc 0 Real.pi) := fun a ha b hb hab ↦ by
  have hsub := tailModulusIntegral_sub f ha.1 hab
  have hnonneg : 0 ≤ ∫ s in a..b, modulusOfContinuity f s / s ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦
      div_nonneg (modulusOfContinuity_nonneg f s) (sq_nonneg s)
  linarith

private lemma intervalIntegrable_tailModulusIntegral (f : C(Circle2Pi, ℝ)) {ε v : ℝ}
    (hε : 0 < ε) (hεv : ε ≤ v) (hv : v ≤ Real.pi) :
    IntervalIntegrable (tailModulusIntegral f) MeasureTheory.volume ε v := by
  refine ((tailModulusIntegral_antitoneOn f).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le hεv]
  exact fun t ht ↦ ⟨lt_of_lt_of_le hε ht.1, ht.2.trans hv⟩

private lemma integral_tailModulusIntegral_eq (f : C(Circle2Pi, ℝ)) {ε v : ℝ}
    (hε : 0 < ε) (hεv : ε < v) (hv : v ≤ Real.pi) :
    ∫ t in ε..v, tailModulusIntegral f t =
      (∫ s in ε..v, (s - ε) * (modulusOfContinuity f s / s ^ 2)) +
        (v - ε) * tailModulusIntegral f v := by
  set g : ℝ → ℝ := fun s ↦ modulusOfContinuity f s / s ^ 2
  have hg_int : IntervalIntegrable g MeasureTheory.volume ε v :=
    intervalIntegrable_modulusOfContinuity_div_sq f hε (hε.trans hεv)
  have hg_on : IntegrableOn g (Set.Ioc ε v) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hεv.le).mp hg_int
  have hsplit : ∀ t ∈ Set.Ioc ε v,
      tailModulusIntegral f t = (∫ s in t..v, g s) + tailModulusIntegral f v := fun t ht ↦ by
    have hsub := tailModulusIntegral_sub f (hε.trans ht.1) ht.2
    linarith
  have hint₁ : IntervalIntegrable (fun t ↦ ∫ s in t..v, g s) MeasureTheory.volume ε v := by
    refine ((intervalIntegrable_tailModulusIntegral f hε hεv.le hv).sub
      (intervalIntegrable_const (c := tailModulusIntegral f v))).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hεv.le] at ht
    linarith [hsplit t ht]
  calc
    ∫ t in ε..v, tailModulusIntegral f t
        = ∫ t in ε..v, ((∫ s in t..v, g s) + tailModulusIntegral f v) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hεv.le] at ht
            rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · have hsub := tailModulusIntegral_sub f hε hεv.le; linarith
            · exact hsplit t ⟨hlt, ht.2⟩
    _ = (∫ t in ε..v, ∫ s in t..v, g s) + ∫ _ in ε..v, tailModulusIntegral f v :=
          intervalIntegral.integral_add hint₁ intervalIntegrable_const
    _ = (∫ s in ε..v, (s - ε) * g s) + (v - ε) * tailModulusIntegral f v := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1
          set μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc ε v)
          have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
          set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
          have hS : MeasurableSet S := (isOpen_lt continuous_fst continuous_snd).measurableSet
          have hprod : Integrable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod μ) := by
            simpa using (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mul_prod
              hg_on
          have hswap := MeasureTheory.integral_integral_swap
            (f := fun t s ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, s)) (hprod.indicator hS)
          rw [intervalIntegral.integral_of_le hεv.le]
          have hlhs : (∫ t in Set.Ioc ε v, ∫ s in t..v, g s) =
              ∫ t, ∫ s, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, s) ∂μ ∂μ := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            rw [intervalIntegral.integral_of_le ht.2]
            have hslice : (fun s ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, s)) =
                (Set.Ioi t).indicator g := by
              ext s
              simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi, S]
            dsimp only [μ]
            rw [hslice, integral_indicator measurableSet_Ioi, Measure.restrict_restrict
              measurableSet_Ioi]
            congr 2
            refine Set.ext fun x ↦ ?_
            simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
            exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ⟨ht.1.trans h₁, h₂⟩⟩, fun ⟨h₁, ⟨_, h₂⟩⟩ ↦ ⟨h₁, h₂⟩⟩
          have hrhs : (∫ s, ∫ t, S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, s) ∂μ ∂μ) =
              ∫ s in ε..v, (s - ε) * g s := by
            rw [intervalIntegral.integral_of_le hεv.le]
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            have hslice : (fun t ↦ S.indicator (fun p : ℝ × ℝ ↦ g p.2) (t, s)) =
                (Set.Iio s).indicator (fun _ ↦ g s) := by
              ext t
              simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio, S]
            rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict
              measurableSet_Iio, setIntegral_const, smul_eq_mul]
            have hinter : Set.Iio s ∩ Set.Ioc ε v = Set.Ioo ε s := by
              refine Set.ext fun x ↦ ?_
              simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
              exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁, h₂.le.trans hs.2⟩⟩
            rw [hinter, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1.le)]
          rw [hlhs, hswap, hrhs]

private lemma intervalIntegrable_inv_mul_modulusOfContinuity (f : C(Circle2Pi, ℝ)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s ↦ s⁻¹ * modulusOfContinuity f s) MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ fun s hs ↦ ((lt_min ha hb).trans_le hs.1).ne'
  simpa only [mul_comm] using (intervalIntegrable_modulusOfContinuity f a b).mul_continuousOn hcont

private lemma integral_inv_mul_modulusOfContinuity_le_eps_add (f : C(Circle2Pi, ℝ))
    {H : ℝ → ℝ} {δ₀ C₁ C₂ ε v : ℝ} (hδ₀ : δ₀ ≤ Real.pi)
    (hC₁ : 0 < C₁) (hup : ∀ u ∈ Set.Ioc 0 δ₀, tailModulusIntegral f u ≤ C₁ * H u)
    (hH_nn : ∀ u ∈ Set.Ioc 0 δ₀, 0 ≤ H u)
    (hH_int : IntervalIntegrable H MeasureTheory.volume 0 v)
    (hint : ∫ u in (0 : ℝ)..v, H u ≤ C₂ * (v * H v))
    (hε : 0 < ε) (hεv : ε < v) (hv : v ≤ δ₀) :
    ∫ s in ε..v, s⁻¹ * modulusOfContinuity f s ≤
      C₁ * (ε * H ε) + (C₁ * C₂) * (v * H v) := by
  have hv_pos : 0 < v := hε.trans hεv
  have hv_pi : v ≤ Real.pi := hv.trans hδ₀
  have hinv_int := intervalIntegrable_inv_mul_modulusOfContinuity f hε hv_pos
  have hdiv_int := intervalIntegrable_modulusOfContinuity_div_sq f hε hv_pos
  have hid : (∫ s in ε..v, (s - ε) * (modulusOfContinuity f s / s ^ 2)) =
      (∫ s in ε..v, s⁻¹ * modulusOfContinuity f s) - ε * (tailModulusIntegral f ε -
        tailModulusIntegral f v) := by
    rw [tailModulusIntegral_sub f hε hεv.le, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hinv_int (hdiv_int.const_mul ε)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hεv.le] at hs
    have hs_ne : s ≠ 0 := (lt_of_lt_of_le hε hs.1).ne'
    field_simp [hs_ne]
  have hfub := integral_tailModulusIntegral_eq f hε hεv hv_pi
  have heq : (∫ s in ε..v, s⁻¹ * modulusOfContinuity f s) =
      ε * tailModulusIntegral f ε - v * tailModulusIntegral f v +
        ∫ t in ε..v, tailModulusIntegral f t := by linarith
  have hterm₁ : ε * tailModulusIntegral f ε ≤ C₁ * (ε * H ε) :=
    (mul_le_mul_of_nonneg_left (hup ε ⟨hε, hεv.le.trans hv⟩) hε.le).trans_eq (by ring)
  have hterm₂ : 0 ≤ v * tailModulusIntegral f v :=
    mul_nonneg hv_pos.le (tailModulusIntegral_nonneg f ⟨hv_pos, hv_pi⟩)
  have hsub_εv : Set.uIcc ε v ⊆ Set.uIcc 0 v := by
    rw [Set.uIcc_of_le hεv.le, Set.uIcc_of_le hv_pos.le]
    exact Set.Icc_subset_Icc hε.le le_rfl
  have hH_εv : IntervalIntegrable H MeasureTheory.volume ε v := hH_int.mono_set hsub_εv
  have hterm₃ : ∫ t in ε..v, tailModulusIntegral f t ≤ (C₁ * C₂) * (v * H v) := by
    have hle₁ : ∫ t in ε..v, tailModulusIntegral f t ≤ ∫ t in ε..v, C₁ * H t :=
      intervalIntegral.integral_mono_on hεv.le
        (intervalIntegrable_tailModulusIntegral f hε hεv.le hv_pi) (hH_εv.const_mul C₁) fun t ht ↦
          hup t ⟨lt_of_lt_of_le hε ht.1, ht.2.trans hv⟩
    have hsub_0ε : Set.uIcc 0 ε ⊆ Set.uIcc 0 v := by
      rw [Set.uIcc_of_le hε.le, Set.uIcc_of_le hv_pos.le]
      exact Set.Icc_subset_Icc le_rfl hεv.le
    have hH_0ε : IntervalIntegrable H MeasureTheory.volume 0 ε := hH_int.mono_set hsub_0ε
    have hnonneg_0ε : 0 ≤ ∫ u in (0 : ℝ)..ε, H u := by
      rw [intervalIntegral.integral_of_le hε.le]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        hH_nn u ⟨hu.1, hu.2.trans (hεv.le.trans hv)⟩
    have hle₂ : ∫ t in ε..v, H t ≤ ∫ u in (0 : ℝ)..v, H u := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hH_0ε hH_εv]
    calc
      ∫ t in ε..v, tailModulusIntegral f t ≤ C₁ * ∫ t in ε..v, H t := by
        simpa [intervalIntegral.integral_const_mul] using hle₁
      _ ≤ C₁ * ∫ u in (0 : ℝ)..v, H u := mul_le_mul_of_nonneg_left hle₂ hC₁.le
      _ ≤ C₁ * (C₂ * (v * H v)) := mul_le_mul_of_nonneg_left hint hC₁.le
      _ = (C₁ * C₂) * (v * H v) := by ring
  linarith

private lemma exists_mul_lt_of_intervalIntegrable {H : ℝ → ℝ} {v ε₀ η : ℝ}
    (hH_nn : ∀ u ∈ Set.Ioc 0 v, 0 ≤ H u)
    (hH_int : IntervalIntegrable H MeasureTheory.volume 0 v)
    (hε₀_pos : 0 < ε₀) (hε₀v : ε₀ < v) (hη : 0 < η) :
    ∃ ε ∈ Set.Ioo 0 ε₀, ε * H ε < η := by
  by_contra! hall
  have hv_pos : 0 < v := hε₀_pos.trans hε₀v
  set M : ℝ := max 0 (∫ u in (0 : ℝ)..v, H u)
  set δ : ℝ := ε₀ * Real.exp (-(M + 1) / η)
  have hM : 0 ≤ M := le_max_left _ _
  have hexp_lt : Real.exp (-(M + 1) / η) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) hη
  have hδ_pos : 0 < δ := mul_pos hε₀_pos (Real.exp_pos _)
  have hδ_lt : δ < ε₀ := by simpa [δ] using mul_lt_mul_of_pos_left hexp_lt hε₀_pos
  have hinv_int : IntervalIntegrable (fun u : ℝ ↦ η * u⁻¹) MeasureTheory.volume δ ε₀ :=
    ((continuousOn_id.inv₀ fun u hu ↦ by
      rw [Set.uIcc_of_le hδ_lt.le] at hu
      exact (lt_of_lt_of_le hδ_pos hu.1).ne').intervalIntegrable).const_mul η
  have hsub_δε₀ : Set.uIcc δ ε₀ ⊆ Set.uIcc 0 v := by
    rw [Set.uIcc_of_le hδ_lt.le, Set.uIcc_of_le hv_pos.le]
    exact Set.Icc_subset_Icc hδ_pos.le hε₀v.le
  have hH_δε₀ : IntervalIntegrable H MeasureTheory.volume δ ε₀ := hH_int.mono_set hsub_δε₀
  have hle₁ : ∫ u in δ..ε₀, η * u⁻¹ ≤ ∫ u in δ..ε₀, H u := by
    rw [intervalIntegral.integral_of_le hδ_lt.le, intervalIntegral.integral_of_le hδ_lt.le]
    refine setIntegral_mono_ae_restrict hinv_int.1 hH_δε₀.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      compl_mem_ae_iff.mpr (measure_singleton ε₀)] with u hu hu_ne
    have hu_pos : 0 < u := hδ_pos.trans hu.1
    have hu_mem : u ∈ Set.Ioo 0 ε₀ := ⟨hu_pos, lt_of_le_of_ne hu.2 hu_ne⟩
    rw [← div_eq_mul_inv, div_le_iff₀ hu_pos, mul_comm]
    exact hall u hu_mem
  have hsub_0δ : Set.uIcc 0 δ ⊆ Set.uIcc 0 v := by
    rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le hv_pos.le]
    exact Set.Icc_subset_Icc le_rfl (hδ_lt.le.trans hε₀v.le)
  have hsub_ε₀v : Set.uIcc ε₀ v ⊆ Set.uIcc 0 v := by
    rw [Set.uIcc_of_le hε₀v.le, Set.uIcc_of_le hv_pos.le]
    exact Set.Icc_subset_Icc hε₀_pos.le le_rfl
  have hsub_δv : Set.uIcc δ v ⊆ Set.uIcc 0 v := by
    rw [Set.uIcc_of_le (hδ_lt.trans hε₀v).le, Set.uIcc_of_le hv_pos.le]
    exact Set.Icc_subset_Icc hδ_pos.le le_rfl
  have hnn_0δ : 0 ≤ ∫ u in (0 : ℝ)..δ, H u := by
    rw [intervalIntegral.integral_of_le hδ_pos.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      hH_nn u ⟨hu.1, hu.2.trans (hδ_lt.le.trans hε₀v.le)⟩
  have hnn_ε₀v : 0 ≤ ∫ u in ε₀..v, H u := by
    rw [intervalIntegral.integral_of_le hε₀v.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      hH_nn u ⟨hε₀_pos.trans hu.1, hu.2⟩
  have hle₂ : ∫ u in δ..ε₀, H u ≤ ∫ u in (0 : ℝ)..v, H u := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hH_int.mono_set hsub_0δ) (hH_int.mono_set hsub_δv)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      hH_δε₀ (hH_int.mono_set hsub_ε₀v)
    linarith
  have hlog : ∫ u in δ..ε₀, η * u⁻¹ = M + 1 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos hε₀_pos]
    have hdiv : ε₀ / δ = Real.exp ((M + 1) / η) := by
      dsimp only [δ]
      rw [div_mul_eq_div_div, div_self hε₀_pos.ne', one_div, ← Real.exp_neg, neg_div, neg_neg]
    rw [hdiv, Real.log_exp]; field_simp [hη.ne']
  linarith [le_max_right (0 : ℝ) (∫ u in (0 : ℝ)..v, H u)]

/-- **Lemma 6 (Chandra)** on `(0, δ₀]`: under `IsMediateUpperBoundOn f H δ₀` and
`IsMediateIntegralBoundOn H δ₀`, `t⁻¹ * ω(t, f)` is interval-integrable on `0..v` and
`∫_0^v t⁻¹ * ω(t, f) dt ≤ C * (v * H v)` uniformly for `v ∈ (0, δ₀]`. -/
theorem integral_inv_mul_modulusOfContinuity_le_on {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc 0 Real.pi)
    (hup : IsMediateUpperBoundOn f H δ₀) (hint : IsMediateIntegralBoundOn H δ₀) :
    (∀ v ∈ Set.Ioc 0 δ₀,
      IntervalIntegrable (fun t ↦ t⁻¹ * modulusOfContinuity f t) MeasureTheory.volume 0 v) ∧
      ∃ C > 0, ∀ v ∈ Set.Ioc 0 δ₀,
        ∫ t in (0 : ℝ)..v, t⁻¹ * modulusOfContinuity f t ≤ C * (v * H v) := by
  rw [isMediateUpperBoundOn_def] at hup
  rw [isMediateIntegralBoundOn_def] at hint
  obtain ⟨C₁, hC₁, hup_bound⟩ := hup
  obtain ⟨hH_nn, hH_int, C₂, hC₂, hint_bound⟩ := hint
  set φ : ℝ → ℝ := fun t ↦ t⁻¹ * modulusOfContinuity f t
  have hφ_nonneg : ∀ {t : ℝ}, 0 < t → 0 ≤ φ t := fun ht ↦
    mul_nonneg (inv_nonneg.mpr ht.le) (modulusOfContinuity_nonneg f _)
  have h_eps₀ : ∀ v ∈ Set.Ioc 0 δ₀, ∀ ε₀ ∈ Set.Ioo 0 v,
      ∫ s in ε₀..v, φ s ≤ (C₁ * C₂) * (v * H v) := by
    intro v hv ε₀ hε₀
    by_contra! hgt
    set Δ : ℝ := (∫ s in ε₀..v, φ s) - (C₁ * C₂) * (v * H v)
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    set η : ℝ := Δ / (2 * C₁)
    have hη : 0 < η := div_pos hΔ (by positivity)
    obtain ⟨ε, hε_mem, hε_lt⟩ := exists_mul_lt_of_intervalIntegrable
      (fun u hu ↦ hH_nn u ⟨hu.1, hu.2.trans hv.2⟩) (hH_int v hv) hε₀.1 hε₀.2 hη
    have hstep := integral_inv_mul_modulusOfContinuity_le_eps_add f hδ₀.2 hC₁
      (fun u hu ↦ hup_bound u hu) hH_nn (hH_int v hv) (hint_bound v hv)
      hε_mem.1 (hε_mem.2.trans hε₀.2) hv.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_mul_modulusOfContinuity f hε_mem.1 hε₀.1)
      (intervalIntegrable_inv_mul_modulusOfContinuity f hε₀.1 hv.1)
    have hnonneg_εε₀ : 0 ≤ ∫ s in ε..ε₀, φ s :=
      intervalIntegral.integral_nonneg hε_mem.2.le fun s hs ↦
        hφ_nonneg (lt_of_lt_of_le hε_mem.1 hs.1)
    have hC₁_lt : C₁ * (ε * H ε) < Δ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hε_lt hC₁
      have hη_eq : C₁ * η = Δ / 2 := by dsimp only [η]; field_simp [hC₁.ne']
      linarith
    linarith
  have h_on : ∀ v ∈ Set.Ioc 0 δ₀, IntegrableOn φ (Set.Ioc 0 v) MeasureTheory.volume := by
    intro v hv
    set a : ℕ → ℝ := fun k ↦ v / ((k : ℝ) + 2)
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ div_pos hv.1 (by positivity)
    have ha_lt : ∀ k : ℕ, a k < v := fun k ↦
      div_lt_self hv.1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (l := atTop) (a := a) (b := fun _ ↦ v) (I := (C₁ * C₂) * (v * H v))
      (fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_lt k).le).mp
        (intervalIntegrable_inv_mul_modulusOfContinuity f (ha_pos k) hv.1))
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      tendsto_const_nhds
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hcongr : ∫ x in Set.Ioc (a k) v, ‖φ x‖ = ∫ x in (a k)..v, φ x := by
      rw [intervalIntegral.integral_of_le (ha_lt k).le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (hφ_nonneg ((ha_pos k).trans hx.1))]
    rw [hcongr]
    exact h_eps₀ v hv (a k) ⟨ha_pos k, ha_lt k⟩
  refine ⟨fun v hv ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1.le).mpr (h_on v hv),
    C₁ * C₂, mul_pos hC₁ hC₂, fun v hv ↦ ?_⟩
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1.le).mpr (h_on v hv)
  have hcont_right : ContinuousOn (fun x : ℝ ↦ ∫ t in v..x, φ t) (Set.Icc 0 v) := by
    simpa only [Set.uIcc_of_le hv.1.le] using
      intervalIntegral.continuousOn_primitive_interval' hφ_int Set.right_mem_uIcc
  have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in x..v, φ t) (Set.Icc 0 v) :=
    hcont_right.neg.congr fun x _ ↦ intervalIntegral.integral_symm v x
  set a : ℕ → ℝ := fun k ↦ v / ((k : ℝ) + 2)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ div_pos hv.1 (by positivity)
  have ha_lt : ∀ k : ℕ, a k < v := fun k ↦
    div_lt_self hv.1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha_mem : ∀ k : ℕ, a k ∈ Set.Icc 0 v := fun k ↦ ⟨(ha_pos k).le, (ha_lt k).le⟩
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun k : ℕ ↦ ∫ t in (a k)..v, φ t) atTop (𝓝 (∫ t in (0 : ℝ)..v, φ t)) :=
    (hcont 0 ⟨le_rfl, hv.1.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Filter.Eventually.of_forall ha_mem⟩)
  exact le_of_tendsto' hlim fun k ↦ h_eps₀ v hv (a k) ⟨ha_pos k, ha_lt k⟩

/-- Local (`v → 0⁺`) version of **Lemma 6 (Chandra)**. -/
theorem integral_inv_mul_modulusOfContinuity_le_local {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    (hup : IsLocalMediateUpperBound f H) (hint : IsLocalMediateIntegralBound H) :
    ∃ δ₀ > 0,
      (∀ v ∈ Set.Ioc 0 δ₀,
        IntervalIntegrable (fun t ↦ t⁻¹ * modulusOfContinuity f t) MeasureTheory.volume 0 v) ∧
      ∃ C > 0, ∀ v ∈ Set.Ioc 0 δ₀,
        ∫ t in (0 : ℝ)..v, t⁻¹ * modulusOfContinuity f t ≤ C * (v * H v) := by
  rw [isLocalMediateUpperBound_def] at hup
  rw [isLocalMediateIntegralBound_def] at hint
  obtain ⟨δ₁, hδ₁, hup₁⟩ := hup
  obtain ⟨δ₂, hδ₂, hint₂⟩ := hint
  refine ⟨min (min δ₁ δ₂) Real.pi, lt_min (lt_min hδ₁ hδ₂) Real.pi_pos, ?_⟩
  exact integral_inv_mul_modulusOfContinuity_le_on
    ⟨lt_min (lt_min hδ₁ hδ₂) Real.pi_pos, min_le_right _ _⟩
    (hup₁.mono ((min_le_left _ _).trans (min_le_left _ _)))
    (hint₂.mono ((min_le_left _ _).trans (min_le_right _ _)))

/-- **Lemma 7**: under `IsMediateUpperBoundOn f H δ₀` and `IsMediateIntegralBoundOn H δ₀`,
`∫_0^{π / m} ω(t, f) dt ≤ C * (m⁻² * H(π / m))` whenever `0 < m` and `π / m ≤ δ₀`. -/
theorem integral_modulusOfContinuity_pi_div_le_on {f : C(Circle2Pi, ℝ)} {H : ℝ → ℝ}
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioc 0 Real.pi)
    (hup : IsMediateUpperBoundOn f H δ₀) (hint : IsMediateIntegralBoundOn H δ₀) :
    ∃ C > 0, ∀ m : ℕ, 0 < m → Real.pi / (m : ℝ) ≤ δ₀ →
      ∫ t in (0 : ℝ)..(Real.pi / (m : ℝ)), modulusOfContinuity f t ≤
        C * (((m : ℝ)⁻¹) ^ 2 * H (Real.pi / (m : ℝ))) := by
  obtain ⟨hint_inv, C₀, hC₀, hbound⟩ := integral_inv_mul_modulusOfContinuity_le_on hδ₀ hup hint
  refine ⟨C₀ * Real.pi ^ 2, mul_pos hC₀ (sq_pos_of_pos Real.pi_pos), fun m hm hm_le ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set v : ℝ := Real.pi / (m : ℝ)
  have hv_pos : 0 < v := div_pos Real.pi_pos hm_pos
  have hv_mem : v ∈ Set.Ioc 0 δ₀ := ⟨hv_pos, hm_le⟩
  have hle₁ : ∫ t in (0 : ℝ)..v, modulusOfContinuity f t ≤
      ∫ t in (0 : ℝ)..v, v * (t⁻¹ * modulusOfContinuity f t) := by
    refine intervalIntegral.integral_mono_on hv_pos.le
      (intervalIntegrable_modulusOfContinuity f 0 v)
      ((hint_inv v hv_mem).const_mul v) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [modulusOfContinuity_zero]
    · calc
        modulusOfContinuity f t = t * (t⁻¹ * modulusOfContinuity f t) := by
          field_simp [ht_pos.ne']
        _ ≤ v * (t⁻¹ * modulusOfContinuity f t) :=
          mul_le_mul_of_nonneg_right ht.2
            (mul_nonneg (inv_nonneg.mpr ht_pos.le) (modulusOfContinuity_nonneg f t))
  calc
    ∫ t in (0 : ℝ)..v, modulusOfContinuity f t
        ≤ v * ∫ t in (0 : ℝ)..v, t⁻¹ * modulusOfContinuity f t := by
          simpa [intervalIntegral.integral_const_mul] using hle₁
    _ ≤ v * (C₀ * (v * H v)) := mul_le_mul_of_nonneg_left (hbound v hv_mem) hv_pos.le
    _ = (C₀ * Real.pi ^ 2) * (((m : ℝ)⁻¹) ^ 2 * H v) := by
          dsimp only [v]; field_simp [hm_pos.ne']

/-! ### 2. Lenski–Szal Weighted Dirichlet Kernel Bound (Lemma 8) -/

private lemma sum_dirichletHalf_eq_one_sub_cos (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    (∑ r ∈ Finset.range (j + 1),
      Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) =
      (1 - Real.cos (((j : ℝ) + 1) * t)) / (4 * Real.sin (t / 2) ^ 2) := by
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hden_pos : 0 < 4 * Real.sin (t / 2) ^ 2 := by positivity
  rw [eq_div_iff hden_pos.ne', Finset.sum_mul]
  have hterm : ∀ r ∈ Finset.range (j + 1),
      (Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) * (4 * Real.sin (t / 2) ^ 2) =
        Real.cos ((r : ℝ) * t) - Real.cos (((r + 1 : ℕ) : ℝ) * t) := fun r _ ↦ by
    have hmul : (Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) *
        (4 * Real.sin (t / 2) ^ 2) =
          2 * Real.sin (((r : ℝ) + 1 / 2) * t) * Real.sin (t / 2) := by
      field_simp [hsin_pos.ne']; ring
    rw [hmul, Real.two_mul_sin_mul_sin]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun r : ℕ ↦ Real.cos ((r : ℝ) * t)) (j + 1)]
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Nat.cast_add, Nat.cast_one]

private lemma sum_dirichletHalf_nonneg (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    0 ≤ ∑ r ∈ Finset.range (j + 1),
      Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)) := by
  rw [sum_dirichletHalf_eq_one_sub_cos j ht]
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

private lemma sum_dirichletHalf_le_pi_sq_div (j : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    (∑ r ∈ Finset.range (j + 1),
      Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) ≤
      Real.pi ^ 2 / (2 * t ^ 2) := by
  rw [sum_dirichletHalf_eq_one_sub_cos j ht]
  have hj : (2 / Real.pi) * (t / 2) ≤ Real.sin (t / 2) :=
    Real.mul_le_sin (by linarith [ht.1]) (by linarith [ht.2])
  have hsin_ge : t / Real.pi ≤ Real.sin (t / 2) := by
    have hdiv : (2 / Real.pi) * (t / 2) = t / Real.pi := by field_simp [Real.pi_ne_zero]
    linarith
  have hsq : t ^ 2 / Real.pi ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    have hnonneg : 0 ≤ t / Real.pi := div_nonneg ht.1.le Real.pi_pos.le
    simpa [div_pow] using pow_le_pow_left₀ hnonneg hsin_ge 2
  have hden_pos : 0 < 4 * (t ^ 2 / Real.pi ^ 2) := by
    have := ht.1; have := Real.pi_pos; positivity
  have hnum : 1 - Real.cos (((j : ℝ) + 1) * t) ≤ 2 := by
    linarith [Real.neg_one_le_cos (((j : ℝ) + 1) * t)]
  calc
    (1 - Real.cos (((j : ℝ) + 1) * t)) / (4 * Real.sin (t / 2) ^ 2)
        ≤ 2 / (4 * Real.sin (t / 2) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 2 / (4 * (t ^ 2 / Real.pi ^ 2)) :=
          div_le_div_of_nonneg_left zero_le_two hden_pos
            (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ = Real.pi ^ 2 / (2 * t ^ 2) := by
          field_simp [Real.pi_ne_zero, ht.1.ne']; norm_num

private lemma abel_sum_range_forward (b d : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), b j * d j =
      b m * (∑ r ∈ Finset.range (m + 1), d r) -
        ∑ j ∈ Finset.range m, (b (j + 1) - b j) * (∑ r ∈ Finset.range (j + 1), d r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun j ↦ b j * d j) (m + 1), ih,
      Finset.sum_range_succ d (m + 1),
      Finset.sum_range_succ (fun j ↦ (b (j + 1) - b j) * (∑ r ∈ Finset.range (j + 1), d r)) m]
    ring

/-- **Lemma 8 (Lenski–Szal)**: for `β ≥ 0` and `t ∈ (0, π]`,
`|∑_{j = 0}^m (j + 1)^β * sin((j + 1/2) t) / (2 sin(t / 2))| ≤ π^2 * (m + 1)^β / t^2`. -/
theorem abs_sum_rpow_mul_dirichletHalf_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 Real.pi) :
    |∑ j ∈ Finset.range (m + 1),
      ((j : ℝ) + 1) ^ β * (Real.sin (((j : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
      Real.pi ^ 2 * ((m : ℝ) + 1) ^ β / t ^ 2 := by
  set b : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) ^ β
  set d : ℕ → ℝ := fun r ↦ Real.sin (((r : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))
  set D : ℕ → ℝ := fun j ↦ ∑ r ∈ Finset.range (j + 1), d r
  set M : ℝ := Real.pi ^ 2 / (2 * t ^ 2)
  have hM_nonneg : 0 ≤ M := by have := ht.1; positivity
  have hb_nonneg : ∀ j : ℕ, 0 ≤ b j := fun j ↦ Real.rpow_nonneg (by positivity) β
  have hb0 : b 0 = 1 := by simp [b]
  have hb_diff_nonneg : ∀ j : ℕ, 0 ≤ b (j + 1) - b j := fun j ↦
    sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hβ)
  have hsum_diff : ∑ j ∈ Finset.range m, (b (j + 1) - b j) * M = (b m - b 0) * M := by
    rw [← Finset.sum_mul, Finset.sum_range_sub b m]
  have hsplit : ∑ j ∈ Finset.range (m + 1), b j * d j =
      b m * D m - ∑ j ∈ Finset.range m, (b (j + 1) - b j) * D j :=
    abel_sum_range_forward b d m
  have hupper : b m * D m - ∑ j ∈ Finset.range m, (b (j + 1) - b j) * D j ≤
      Real.pi ^ 2 * b m / t ^ 2 := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, (b (j + 1) - b j) * D j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb_diff_nonneg j) (sum_dirichletHalf_nonneg j ht)
    have h2 : b m * D m ≤ b m * M :=
      mul_le_mul_of_nonneg_left (sum_dirichletHalf_le_pi_sq_div m ht) (hb_nonneg m)
    have h3 : b m * M ≤ Real.pi ^ 2 * b m / t ^ 2 := by
      have htwo : Real.pi ^ 2 * b m / t ^ 2 = 2 * (b m * M) := by dsimp only [M]; ring
      linarith [mul_nonneg (hb_nonneg m) hM_nonneg]
    linarith
  have hlower : -(Real.pi ^ 2 * b m / t ^ 2) ≤
      b m * D m - ∑ j ∈ Finset.range m, (b (j + 1) - b j) * D j := by
    have h1 : 0 ≤ b m * D m := mul_nonneg (hb_nonneg m) (sum_dirichletHalf_nonneg m ht)
    have h2 : ∑ j ∈ Finset.range m, (b (j + 1) - b j) * D j ≤
        ∑ j ∈ Finset.range m, (b (j + 1) - b j) * M :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (sum_dirichletHalf_le_pi_sq_div j ht) (hb_diff_nonneg j)
    have h3 : (b m - b 0) * M ≤ Real.pi ^ 2 * b m / t ^ 2 := by
      have hbm : (b m - b 0) * M ≤ b m * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
      have htwo : Real.pi ^ 2 * b m / t ^ 2 = 2 * (b m * M) := by dsimp only [M]; ring
      linarith [mul_nonneg (hb_nonneg m) hM_nonneg]
    linarith
  rw [hsplit]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-! ### 3. Weighted Variation Bounds for the Matrix Kernel (Lemma 9) -/

private lemma abel_sum_range_backward (u d : ℕ → ℝ) (q : ℕ) :
    ∑ k ∈ Finset.range (q + 1), u k * d k =
      u q * (∑ j ∈ Finset.range (q + 1), d j) +
        ∑ k ∈ Finset.range q, (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ (fun k ↦ u k * d k) (q + 1), ih,
      Finset.sum_range_succ d (q + 1),
      Finset.sum_range_succ
        (fun k ↦ (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j)) q]
    ring

private lemma abel_sum_Ico_succ (u d : ℕ → ℝ) {τ q : ℕ} (h : τ + 1 ≤ q) :
    ∑ k ∈ Finset.Ico (τ + 1) (q + 1), u k * d k =
      u q * (∑ j ∈ Finset.range (q + 1), d j) -
        u (τ + 1) * (∑ j ∈ Finset.range (τ + 1), d j) +
        ∑ k ∈ Finset.Ico (τ + 1) q, (u k - u (k + 1)) * (∑ j ∈ Finset.range (k + 1), d j) := by
  induction q, h using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      Finset.sum_range_succ]
    ring
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hq,
      Finset.sum_range_succ d (q + 1)]
    ring

private lemma entry_le_sum_Ico_weightedTerm {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n m : ℕ} (hmn : m ≤ n) :
    a n m ≤ ∑ i ∈ Finset.Ico m (n + 1), weightedTerm β a n i := by
  rw [isNonnegMatrix_def] at hnn
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
  set u : ℕ → ℝ := fun i ↦ a n i / ((i : ℝ) + 1) ^ β
  have htel : ∑ i ∈ Finset.Ico m (n + 1), (u i - u (i + 1)) = u m := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hmn),
      Finset.sum_range_sub' u (n + 1), Finset.sum_range_sub' u m]
    have hu_succ : u (n + 1) = 0 := by simp [u, hlt.succ_eq_zero n]
    linarith
  have hum_nonneg : 0 ≤ u m := div_nonneg (hnn n m) hm_pos.le
  calc
    a n m = ((m : ℝ) + 1) ^ β * |u m| := by
      rw [abs_of_nonneg hum_nonneg]; dsimp only [u]; field_simp [hm_pos.ne']
    _ = ((m : ℝ) + 1) ^ β * |∑ i ∈ Finset.Ico m (n + 1), (u i - u (i + 1))| := by rw [htel]
    _ ≤ ((m : ℝ) + 1) ^ β * ∑ i ∈ Finset.Ico m (n + 1), |u i - u (i + 1)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm_pos.le
    _ = ∑ i ∈ Finset.Ico m (n + 1), ((m : ℝ) + 1) ^ β * |u i - u (i + 1)| := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.Ico m (n + 1), weightedTerm β a n i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
      rw [weightedTerm_def]
      have hcast : ((i + 1 : ℕ) : ℝ) + 1 = (i : ℝ) + 2 := by push_cast; ring
      simpa only [u, hcast] using mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hmi) hβ)
        (abs_nonneg _)

private lemma abs_dirichletHalf_le_pi_div_two_mul_inv (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))| ≤ (Real.pi / 2) * t⁻¹ := by
  have hsin_pos : 0 < 2 * Real.sin (t / 2) :=
    mul_pos zero_lt_two
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos]))
  have hj : (2 / Real.pi) * (t / 2) ≤ Real.sin (t / 2) :=
    Real.mul_le_sin (by linarith [ht.1]) (by linarith [ht.2])
  have hden_pos : 0 < 2 * ((2 / Real.pi) * (t / 2)) := by
    have := ht.1; have := Real.pi_pos; positivity
  have hinv : (2 * Real.sin (t / 2))⁻¹ ≤ (Real.pi / 2) * t⁻¹ := by
    refine (inv_anti₀ hden_pos (mul_le_mul_of_nonneg_left hj zero_le_two)).trans_eq ?_
    field_simp [Real.pi_ne_zero, ht.1.ne']
  rw [abs_div, abs_of_pos hsin_pos, div_eq_mul_inv]
  exact (mul_le_of_le_one_left (inv_nonneg.mpr hsin_pos.le) (Real.abs_sin_le_one _)).trans hinv

/-- **Lemma 9 (Part 1, `\eqref{eq27}`)**: for `β ≥ 0` and a lower-triangular nonnegative matrix `a`
satisfying the fixed-row weighted rest-bounded-variation condition at row `n`,
`|K_n(t)| ≤ C * (t⁻¹ * A_{n,⌊π/t⌋})` uniformly for `t ∈ (0, π]`. -/
theorem abs_matrixKernel_le_inv_mul_rowPartialSum {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n : ℕ}
    (hrbv : IsWeightedRowRBVRow β a n) :
    ∃ C > 0, ∀ t ∈ Set.Ioc 0 Real.pi,
      |matrixKernel a n t| ≤ C * (t⁻¹ * rowPartialSum a n ⌊Real.pi / t⌋₊) := by
  rw [isWeightedRowRBVRow_def] at hrbv
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  obtain ⟨K, hK, hrbv_bound⟩ := hrbv
  refine ⟨Real.pi / 2 + 3 * Real.pi * K ^ 2, by positivity, fun t ht ↦ ?_⟩
  set τ : ℕ := ⌊Real.pi / t⌋₊
  have hrbv_Ico : ∀ m ≤ n, ∑ k ∈ Finset.Ico m (n + 1), weightedTerm β a n k ≤ K * a n m :=
    fun m hm ↦ (tsum_weightedTerm_eq_sum_Ico hlt β n m) ▸ (hrbv_bound m hm).2
  rcases le_or_gt n τ with hnτ | hτn
  · rw [matrixKernel_def]
    have hle₁ : |∑ k ∈ Finset.range (n + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          ∑ k ∈ Finset.range (n + 1), a n k * ((Real.pi / 2) * t⁻¹) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hnn_entry n k)]
      exact mul_le_mul_of_nonneg_left
        (abs_dirichletHalf_le_pi_div_two_mul_inv k ht) (hnn_entry n k)
    have hle₂ : ∑ k ∈ Finset.range (n + 1), a n k ≤ rowPartialSum a n τ := by
      rw [rowPartialSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnτ))
        fun k _ _ ↦ hnn_entry n k
    have h3 : 0 ≤ 3 * Real.pi * K ^ 2 := by have := Real.pi_pos; positivity
    have hle₃ : (Real.pi / 2) * (t⁻¹ * rowPartialSum a n τ) ≤
        (Real.pi / 2 + 3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (inv_nonneg.mpr ht.1.le) (rowPartialSum_nonneg hnn n τ))
    calc
      |∑ k ∈ Finset.range (n + 1),
          a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))|
          ≤ (Real.pi / 2) * (t⁻¹ * ∑ k ∈ Finset.range (n + 1), a n k) := by
            rw [← Finset.sum_mul] at hle₁; linarith
      _ ≤ (Real.pi / 2) * (t⁻¹ * rowPartialSum a n τ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle₂ (inv_nonneg.mpr ht.1.le))
              (by positivity)
      _ ≤ (Real.pi / 2 + 3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) := hle₃
  · have hτ_succ_n : τ + 1 ≤ n := Nat.succ_le_of_lt hτn
    rw [matrixKernel_def, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hτn.le)]
    have hhead : |∑ k ∈ Finset.range (τ + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          (Real.pi / 2) * (t⁻¹ * rowPartialSum a n τ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ k ∈ Finset.range (τ + 1),
          |a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
            ∑ k ∈ Finset.range (τ + 1), a n k * ((Real.pi / 2) * t⁻¹) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hnn_entry n k)]
        exact mul_le_mul_of_nonneg_left
          (abs_dirichletHalf_le_pi_div_two_mul_inv k ht) (hnn_entry n k)
      rw [← Finset.sum_mul, ← rowPartialSum_def] at hsum
      linarith
    set u : ℕ → ℝ := fun k ↦ a n k / ((k : ℝ) + 1) ^ β
    set d : ℕ → ℝ := fun k ↦
      ((k : ℝ) + 1) ^ β * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))
    set D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), d j
    have hud : ∀ k : ℕ, u k * d k =
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := fun k ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      dsimp only [u, d]; field_simp [hpos.ne']
    have hab := abel_sum_Ico_succ u d hτ_succ_n
    have hD_bound : ∀ m : ℕ, |D m| ≤ Real.pi ^ 2 * ((m : ℝ) + 1) ^ β / t ^ 2 :=
      fun m ↦ abs_sum_rpow_mul_dirichletHalf_le hβ m ht
    have hun_bound : |u n * D n| ≤ Real.pi ^ 2 * (a n n / t ^ 2) := by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
      rw [abs_mul]
      calc
        |u n| * |D n|
            ≤ (a n n / ((n : ℝ) + 1) ^ β) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ β / t ^ 2) := by
              rw [abs_of_nonneg (div_nonneg (hnn_entry n n) hpos.le)]
              exact mul_le_mul_of_nonneg_left (hD_bound n) (div_nonneg (hnn_entry n n) hpos.le)
        _ = Real.pi ^ 2 * (a n n / t ^ 2) := by field_simp [hpos.ne', ht.1.ne']
    have huτ_bound : |u (τ + 1) * D τ| ≤ Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) := by
      have hpos₂ : (0 : ℝ) < (((τ + 1 : ℕ) : ℝ) + 1) ^ β :=
        Real.rpow_pos_of_pos (by positivity) β
      have hrpow_le : ((τ : ℝ) + 1) ^ β ≤ (((τ + 1 : ℕ) : ℝ) + 1) ^ β :=
        Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hβ
      rw [abs_mul, abs_of_nonneg (div_nonneg (hnn_entry n (τ + 1)) hpos₂.le)]
      calc
        (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) * |D τ|
            ≤ (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) *
                (Real.pi ^ 2 * ((τ : ℝ) + 1) ^ β / t ^ 2) :=
              mul_le_mul_of_nonneg_left (hD_bound τ) (div_nonneg (hnn_entry n (τ + 1)) hpos₂.le)
        _ ≤ (a n (τ + 1) / (((τ + 1 : ℕ) : ℝ) + 1) ^ β) *
              (Real.pi ^ 2 * (((τ + 1 : ℕ) : ℝ) + 1) ^ β / t ^ 2) := by
            have hnn_entry' := hnn_entry n (τ + 1)
            gcongr
        _ = Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) := by field_simp [hpos₂.ne', ht.1.ne']
    have hmid_bound : |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
        (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul, weightedTerm_def]
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      calc
        |u k - u (k + 1)| * |D k|
            ≤ |u k - u (k + 1)| * (Real.pi ^ 2 * ((k : ℝ) + 1) ^ β / t ^ 2) :=
              mul_le_mul_of_nonneg_left (hD_bound k) (abs_nonneg _)
        _ = (Real.pi ^ 2 / t ^ 2) *
              (((k : ℝ) + 1) ^ β *
                |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β|) := by
              dsimp only [u]; rw [hcast]; ring
    have htail_Ico : ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k ≤ K * a n τ := by
      have hsub : ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k ≤
          ∑ k ∈ Finset.Ico τ (n + 1), weightedTerm β a n k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico (Nat.le_succ τ) (Nat.le_succ n))
          fun k _ _ ↦ weightedTerm_nonneg β a n k
      exact hsub.trans (hrbv_Ico τ hτn.le)
    have ha_succ_le : a n (τ + 1) ≤ K * a n τ := by
      have h1 := entry_le_sum_Ico_weightedTerm hβ hlt hnn hτ_succ_n
      have h2 : ∑ i ∈ Finset.Ico (τ + 1) (n + 1), weightedTerm β a n i ≤
          ∑ i ∈ Finset.Ico τ (n + 1), weightedTerm β a n i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_succ τ) le_rfl)
          fun i _ _ ↦ weightedTerm_nonneg β a n i
      exact h1.trans (h2.trans (hrbv_Ico τ hτn.le))
    have hann_le : a n n ≤ K * a n τ := by
      have h1 : a n n ≤ ∑ i ∈ Finset.Ico τ (n + 1), weightedTerm β a n i := by
        rw [← abs_of_nonneg (hnn_entry n n), ← weightedTerm_diag_of_isLowerTriangular hlt β n]
        exact Finset.single_le_sum (fun i _ ↦ weightedTerm_nonneg β a n i)
          (Finset.mem_Ico.mpr ⟨hτn.le, Nat.lt_succ_self n⟩)
      exact h1.trans (hrbv_Ico τ hτn.le)
    have haτ_le : ((τ : ℝ) + 1) * a n τ ≤ K * rowPartialSum a n τ := by
      have hterm : ∀ k ∈ Finset.range (τ + 1), a n τ ≤ K * a n k := fun k hk ↦ by
        have hkτ : k ≤ τ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have h1 := entry_le_sum_Ico_weightedTerm hβ hlt hnn hτn.le
        have h2 : ∑ i ∈ Finset.Ico τ (n + 1), weightedTerm β a n i ≤
            ∑ i ∈ Finset.Ico k (n + 1), weightedTerm β a n i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hkτ le_rfl)
            fun i _ _ ↦ weightedTerm_nonneg β a n i
        exact h1.trans (h2.trans (hrbv_Ico k (hkτ.trans hτn.le)))
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← Finset.mul_sum, ← rowPartialSum_def] at hsum
      exact hsum
    have hfl : Real.pi / t < (τ : ℝ) + 1 := Nat.lt_floor_add_one (Real.pi / t)
    have htail : |∑ k ∈ Finset.Ico (τ + 1) (n + 1),
        a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))| ≤
          (3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) := by
      have hcongr : ∑ k ∈ Finset.Ico (τ + 1) (n + 1),
          a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) =
            ∑ k ∈ Finset.Ico (τ + 1) (n + 1), u k * d k :=
        Finset.sum_congr rfl fun k _ ↦ (hud k).symm
      rw [hcongr, hab]
      have htri : |u n * D n - u (τ + 1) * D τ +
          ∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
            |u n * D n| + |u (τ + 1) * D τ| +
              |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| :=
        (abs_add_le _ _).trans (by linarith [abs_sub (u n * D n) (u (τ + 1) * D τ)])
      have hsum3 : |u n * D n| + |u (τ + 1) * D τ| +
          |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k| ≤
            3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) := by
        have hb1 : Real.pi ^ 2 * (a n n / t ^ 2) ≤ Real.pi ^ 2 * (K * a n τ / t ^ 2) := by
          gcongr
        have hb2 : Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) ≤ Real.pi ^ 2 * (K * a n τ / t ^ 2) := by
          gcongr
        have hb3 : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k ≤
            (Real.pi ^ 2 / t ^ 2) * (K * a n τ) := by
          gcongr
        calc
          |u n * D n| + |u (τ + 1) * D τ| +
              |∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k|
              ≤ Real.pi ^ 2 * (a n n / t ^ 2) + Real.pi ^ 2 * (a n (τ + 1) / t ^ 2) +
                  (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.Ico (τ + 1) n, weightedTerm β a n k := by
                linarith
          _ ≤ Real.pi ^ 2 * (K * a n τ / t ^ 2) + Real.pi ^ 2 * (K * a n τ / t ^ 2) +
                (Real.pi ^ 2 / t ^ 2) * (K * a n τ) := by linarith
          _ = 3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) := by ring
      have hpi_inv : Real.pi / t ^ 2 ≤ ((τ : ℝ) + 1) * t⁻¹ := by
        have hmul : Real.pi ≤ ((τ : ℝ) + 1) * t := ((div_lt_iff₀ ht.1).mp hfl).le
        calc
          Real.pi / t ^ 2 = Real.pi * (t ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (((τ : ℝ) + 1) * t) * (t ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (sq_nonneg t))
          _ = ((τ : ℝ) + 1) * t⁻¹ := by field_simp [ht.1.ne']
      calc
        |u n * D n - u (τ + 1) * D τ +
            ∑ k ∈ Finset.Ico (τ + 1) n, (u k - u (k + 1)) * D k|
            ≤ 3 * Real.pi ^ 2 * K * (a n τ / t ^ 2) := htri.trans hsum3
        _ = (3 * Real.pi * K) * ((Real.pi / t ^ 2) * a n τ) := by ring
        _ ≤ (3 * Real.pi * K) * ((((τ : ℝ) + 1) * t⁻¹) * a n τ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpi_inv (hnn_entry n τ)) (by positivity)
        _ = (3 * Real.pi * K) * (t⁻¹ * (((τ : ℝ) + 1) * a n τ)) := by ring
        _ ≤ (3 * Real.pi * K) * (t⁻¹ * (K * rowPartialSum a n τ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left haτ_le (inv_nonneg.mpr ht.1.le)) (by positivity)
        _ = (3 * Real.pi * K ^ 2) * (t⁻¹ * rowPartialSum a n τ) := by ring
    exact (abs_add_le _ _).trans (by linarith)

private lemma abs_matrixKernel_le_pi_sq_mul_diag_add_head {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ}
    {n : ℕ} (hann : 0 ≤ a n n) {t : ℝ} (ht : t ∈ Set.Ioc 0 Real.pi) :
    |matrixKernel a n t| ≤
      Real.pi ^ 2 * (a n n / t ^ 2) +
        (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k := by
  set u : ℕ → ℝ := fun k ↦ a n k / ((k : ℝ) + 1) ^ β
  set d : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 1) ^ β * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2)))
  set D : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), d j
  have hud : ∀ k : ℕ, u k * d k =
      a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) := fun k ↦ by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    dsimp only [u, d]; field_simp [hpos.ne']
  have hab := abel_sum_range_backward u d n
  have hD_bound : ∀ m : ℕ, |D m| ≤ Real.pi ^ 2 * ((m : ℝ) + 1) ^ β / t ^ 2 :=
    fun m ↦ abs_sum_rpow_mul_dirichletHalf_le hβ m ht
  have hun_bound : |u n * D n| ≤ Real.pi ^ 2 * (a n n / t ^ 2) := by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) β
    rw [abs_mul, abs_of_nonneg (div_nonneg hann hpos.le)]
    calc
      (a n n / ((n : ℝ) + 1) ^ β) * |D n|
          ≤ (a n n / ((n : ℝ) + 1) ^ β) * (Real.pi ^ 2 * ((n : ℝ) + 1) ^ β / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hD_bound n) (div_nonneg hann hpos.le)
      _ = Real.pi ^ 2 * (a n n / t ^ 2) := by field_simp [hpos.ne', ht.1.ne']
  have hmid_bound : |∑ k ∈ Finset.range n, (u k - u (k + 1)) * D k| ≤
      (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul, weightedTerm_def]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    calc
      |u k - u (k + 1)| * |D k|
          ≤ |u k - u (k + 1)| * (Real.pi ^ 2 * ((k : ℝ) + 1) ^ β / t ^ 2) :=
            mul_le_mul_of_nonneg_left (hD_bound k) (abs_nonneg _)
      _ = (Real.pi ^ 2 / t ^ 2) *
            (((k : ℝ) + 1) ^ β *
              |a n k / ((k : ℝ) + 1) ^ β - a n (k + 1) / ((k : ℝ) + 2) ^ β|) := by
            dsimp only [u]; rw [hcast]; ring
  rw [matrixKernel_def]
  have hcongr : ∑ k ∈ Finset.range (n + 1),
      a n k * (Real.sin (((k : ℝ) + 1 / 2) * t) / (2 * Real.sin (t / 2))) =
        ∑ k ∈ Finset.range (n + 1), u k * d k :=
    Finset.sum_congr rfl fun k _ ↦ (hud k).symm
  rw [hcongr, hab]
  exact (abs_add_le _ _).trans (add_le_add hun_bound hmid_bound)

/-- **Lemma 9 (Part 2, `\eqref{eq28}`)**: for `β ≥ 0`, `a_{n,n} ≥ 0`, and a sequence `{a_{n,k}}`
satisfying the fixed-row weighted head-bounded-variation condition at row `n`,
`|K_n(t)| ≤ C * (a_{n,n} / t^2)` uniformly for `t ∈ (0, π]`. -/
theorem abs_matrixKernel_le_diag_div_sq {β : ℝ} (hβ : 0 ≤ β) {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hann : 0 ≤ a n n) (hhbv : IsWeightedRowHBVRow β a n) :
    ∃ C > 0, ∀ t ∈ Set.Ioc 0 Real.pi,
      |matrixKernel a n t| ≤ C * (a n n / t ^ 2) := by
  rw [isWeightedRowHBVRow_def] at hhbv
  obtain ⟨K, hK, hhbv_bound⟩ := hhbv
  refine ⟨Real.pi ^ 2 * (1 + K), by positivity, fun t ht ↦ ?_⟩
  have hhead_le : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k ≤
      (Real.pi ^ 2 / t ^ 2) * (K * a n n) :=
    mul_le_mul_of_nonneg_left (hhbv_bound n le_rfl) (by positivity)
  calc
    |matrixKernel a n t|
        ≤ Real.pi ^ 2 * (a n n / t ^ 2) +
            (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k :=
          abs_matrixKernel_le_pi_sq_mul_diag_add_head hβ hann ht
    _ ≤ Real.pi ^ 2 * (a n n / t ^ 2) + (Real.pi ^ 2 / t ^ 2) * (K * a n n) := by linarith
    _ = (Real.pi ^ 2 * (1 + K)) * (a n n / t ^ 2) := by ring

/-- Companion bound from **Lemma 9** (used in Theorem 13): for `β ≥ 0` and a lower-triangular
nonnegative matrix `a` satisfying the fixed-row weighted rest-bounded-variation condition at row
`n`, `|K_n(t)| ≤ C * (a_{n,0} / t^2)` uniformly for `t ∈ (0, π]`. -/
theorem abs_matrixKernel_le_zero_div_sq_of_isWeightedRowRBVRow {β : ℝ} (hβ : 0 ≤ β)
    {a : ℕ → ℕ → ℝ} (hlt : IsLowerTriangular a) (hnn : IsNonnegMatrix a) {n : ℕ}
    (hrbv : IsWeightedRowRBVRow β a n) :
    ∃ C > 0, ∀ t ∈ Set.Ioc 0 Real.pi,
      |matrixKernel a n t| ≤ C * (a n 0 / t ^ 2) := by
  rw [isWeightedRowRBVRow_def] at hrbv
  have hnn_entry := (isNonnegMatrix_def a).mp hnn
  obtain ⟨K, hK, hrbv_bound⟩ := hrbv
  have hsum_zero : ∑ k ∈ Finset.range (n + 1), weightedTerm β a n k ≤ K * a n 0 := by
    have h0 := (tsum_weightedTerm_eq_sum_Ico hlt β n 0) ▸ (hrbv_bound 0 (Nat.zero_le n)).2
    rwa [Nat.Ico_zero_eq_range] at h0
  have hann_le : a n n ≤ K * a n 0 := by
    have hdiag : a n n ≤ ∑ k ∈ Finset.range (n + 1), weightedTerm β a n k := by
      rw [← abs_of_nonneg (hnn_entry n n), ← weightedTerm_diag_of_isLowerTriangular hlt β n]
      exact Finset.single_le_sum (fun k _ ↦ weightedTerm_nonneg β a n k)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hdiag.trans hsum_zero
  have hhead_le : ∑ k ∈ Finset.range n, weightedTerm β a n k ≤ K * a n 0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun k _ _ ↦ weightedTerm_nonneg β a n k).trans hsum_zero
  refine ⟨2 * Real.pi ^ 2 * K, by positivity, fun t ht ↦ ?_⟩
  have h1 : Real.pi ^ 2 * (a n n / t ^ 2) ≤ Real.pi ^ 2 * ((K * a n 0) / t ^ 2) := by gcongr
  have h2 : (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k ≤
      (Real.pi ^ 2 / t ^ 2) * (K * a n 0) :=
    mul_le_mul_of_nonneg_left hhead_le (by positivity)
  calc
    |matrixKernel a n t|
        ≤ Real.pi ^ 2 * (a n n / t ^ 2) +
            (Real.pi ^ 2 / t ^ 2) * ∑ k ∈ Finset.range n, weightedTerm β a n k :=
          abs_matrixKernel_le_pi_sq_mul_diag_add_head hβ (hnn_entry n n) ht
    _ ≤ Real.pi ^ 2 * ((K * a n 0) / t ^ 2) + (Real.pi ^ 2 / t ^ 2) * (K * a n 0) := by linarith
    _ = (2 * Real.pi ^ 2 * K) * (a n 0 / t ^ 2) := by ring

end Papers.arxiv_2202_00148
