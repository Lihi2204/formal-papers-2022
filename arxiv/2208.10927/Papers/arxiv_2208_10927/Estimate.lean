module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Cook, Suzanne Lenhart, William
   Hager, Guoxun Chen, "Optimally Controlling Nutrition and Propulsion Force in a Long Distance
   Running Race", arXiv:2208.10927, https://arxiv.org/abs/2208.10927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10927.OptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Section 4.2 Integral Estimate, Counterexample, and Joint Benchmark Non-Vacuity

Repaired Cauchy–Schwarz integral-difference estimate for the Section 4.2 existence proof, compiling
counterexample to the raw omitted-factor inequality at line 764, and joint Kipchoge marathon
existence witness over `{0, fourGel}` from Cook, Lenhart, Hager, and Chen (`arXiv:2208.10927`).

## Main declarations

* `runnerFatIntegral_sub_le_repaired`: sharp Cauchy–Schwarz estimate keeping the `|a|` factor,
  the `1 - glyc(V)` terms inside the `L²` norm, and `V₂ * (1 - glyc(V₂))` in the weak term.
* `sec42_displayed_ineq_counterexample`: compiling counterexample showing the raw line 764
  inequality fails on the exact Kipchoge standing parameters (`τ = 1/60`, `a = 1/1000`,
  `c₃ = 1/55`, `c₄ = 1/6`, `d = 5/1000`, `E_G0 = 144`, `E_F0 = 3439`, `f_max = 36000`, `T = 120`)
  with smooth `glyc ∈ [0.1, 1)` and admissible controls `f₁, f₂`.
* `kipchoge_exists_optimal_runner_force`: intended-domain non-vacuity witness for
  `exists_optimal_runner_strategy_and_force` with strictly positive optimal distance.

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 4.2 (displayed inequality, line 764): `runnerFatIntegral_sub_le_repaired`,
    `sec42_displayed_ineq_counterexample`.
  * Section 4.1 & Section 6.1:
    `kipchoge_exists_optimal_runner_force`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4.2 displayed inequality, line 764).
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Repaired Section 4.2 integral estimate and counterexample to omitted-factor display -/

section Section42Estimate

private lemma memLp_two_of_ae_mem_Icc_est {f_max T : ℝ} {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  refine MemLp.of_bound hm f_max (hb.mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg ht.1]; exact ht.2

private lemma intervalIntegrable_of_integrableOn_Icc_zero {g : ℝ → ℝ} {T t : ℝ}
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

private lemma abs_integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ r, u r * v r ∂μ| ≤
      Real.sqrt (∫ r, u r ^ 2 ∂μ) * Real.sqrt (∫ r, v r ^ 2 ∂μ) := by
  have hu2 : Integrable (fun r ↦ u r ^ 2) μ := hu.integrable_sq
  have hv2 : Integrable (fun r ↦ v r ^ 2) μ := hv.integrable_sq
  have huv : Integrable (fun r ↦ u r * v r) μ := hu.integrable_mul hv
  set A : ℝ := ∫ r, u r ^ 2 ∂μ
  set B : ℝ := ∫ r, v r ^ 2 ∂μ
  set C : ℝ := ∫ r, u r * v r ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : C ^ 2 ≤ A * B := by
    have hpoly : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B := fun s ↦ by
      have hnn : 0 ≤ ∫ r, (s ^ 2 * u r ^ 2 - 2 * s * (u r * v r) + v r ^ 2) ∂μ :=
        integral_nonneg fun r ↦ by
          have : s ^ 2 * u r ^ 2 - 2 * s * (u r * v r) + v r ^ 2 = (s * u r - v r) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
      have h_sub : Integrable (fun r ↦ s ^ 2 * u r ^ 2 - 2 * s * (u r * v r)) μ :=
        (hu2.const_mul (s ^ 2)).sub (huv.const_mul (2 * s))
      rwa [integral_add h_sub hv2, integral_sub (hu2.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul] at hnn
    rcases hA.eq_or_lt with hA0 | hA_pos
    · by_contra hgt
      push Not at hgt
      rw [← hA0, zero_mul] at hgt
      have hC_ne : C ≠ 0 := fun h0 ↦ by simp [h0] at hgt
      have hp := hpoly ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub] at hp
      have hdiv : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_ne]
      linarith
    · have hp := hpoly (C / A)
      have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hp
      linarith
  have hsqrt : |C| ≤ Real.sqrt (A * B) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hA] at hsqrt

/-- **Repaired Cauchy–Schwarz integral-difference estimate for Section 4.2.**
For any `0 ≤ t ≤ T`, continuous `glyc`, `L²([0, T])` forces `f₁, f₂`, and continuous trajectories
`V₁, V₂` on `[0, T]`, setting `W v := v * (1 - glyc v)` gives
`|∫ r in 0..t, a * f₁ r * W (V₁ r) - ∫ r in 0..t, a * f₂ r * W (V₂ r)| ≤
  |a| * (√(∫ r in Icc 0 t, f₁ r ^ 2) * √(∫ r in Icc 0 t, (W (V₁ r) - W (V₂ r)) ^ 2) +
    |∫ r in 0..t, W (V₂ r) * (f₁ r - f₂ r)|)`. -/
theorem runnerFatIntegral_sub_le_repaired
    {a t T : ℝ} {glyc f₁ f₂ V₁ V₂ : ℝ → ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hglyc : Continuous glyc)
    (hf₁ : MemLp f₁ 2 (volume.restrict (Icc 0 T)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc 0 T)))
    (hV₁ : ContinuousOn V₁ (Icc 0 T)) (hV₂ : ContinuousOn V₂ (Icc 0 T)) :
    let W : ℝ → ℝ := fun v ↦ v * (1 - glyc v)
    |(∫ r in (0 : ℝ)..t, a * f₁ r * W (V₁ r)) - (∫ r in (0 : ℝ)..t, a * f₂ r * W (V₂ r))| ≤
      |a| * (Real.sqrt (∫ r in Icc 0 t, f₁ r ^ 2) *
          Real.sqrt (∫ r in Icc 0 t, (W (V₁ r) - W (V₂ r)) ^ 2) +
        |∫ r in (0 : ℝ)..t, W (V₂ r) * (f₁ r - f₂ r)|) := by
  intro W
  have hT : 0 ≤ T := ht0.trans htT
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htT
  have hf₁_int : IntegrableOn f₁ (Icc 0 T) := hf₁.integrable one_le_two
  have hf₂_int : IntegrableOn f₂ (Icc 0 T) := hf₂.integrable one_le_two
  have hW_cont : Continuous W := continuous_id.mul (continuous_const.sub hglyc)
  have hWV₁_cont : ContinuousOn (fun r ↦ W (V₁ r)) (Icc 0 T) := hW_cont.comp_continuousOn hV₁
  have hWV₂_cont : ContinuousOn (fun r ↦ W (V₂ r)) (Icc 0 T) := hW_cont.comp_continuousOn hV₂
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, htT⟩
  have hi1 : IntervalIntegrable (fun r ↦ a * f₁ r * W (V₁ r)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      ((IntegrableOn.mul_continuousOn (hf₁_int.const_mul a) hWV₁_cont isCompact_Icc).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Icc) ht_mem
  have hi2 : IntervalIntegrable (fun r ↦ a * f₂ r * W (V₂ r)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      ((IntegrableOn.mul_continuousOn (hf₂_int.const_mul a) hWV₂_cont isCompact_Icc).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Icc) ht_mem
  have hi_mid : IntervalIntegrable (fun r ↦ f₁ r * (W (V₁ r) - W (V₂ r))) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      (hf₁_int.mul_continuousOn (hWV₁_cont.sub hWV₂_cont) isCompact_Icc) ht_mem
  have hi_weak : IntervalIntegrable (fun r ↦ W (V₂ r) * (f₁ r - f₂ r)) volume 0 t :=
    intervalIntegrable_of_integrableOn_Icc_zero
      ((IntegrableOn.mul_continuousOn (hf₁_int.sub hf₂_int) hWV₂_cont isCompact_Icc).congr_fun
        (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Icc) ht_mem
  have hdecomp : (∫ r in (0 : ℝ)..t, a * f₁ r * W (V₁ r)) -
      (∫ r in (0 : ℝ)..t, a * f₂ r * W (V₂ r)) =
      a * ((∫ r in (0 : ℝ)..t, f₁ r * (W (V₁ r) - W (V₂ r))) +
        ∫ r in (0 : ℝ)..t, W (V₂ r) * (f₁ r - f₂ r)) := by
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add hi_mid hi_weak,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hdecomp, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg a)
  have hf₁_t : MemLp f₁ 2 (volume.restrict (Icc 0 t)) :=
    hf₁.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hdiff_t : MemLp (fun r ↦ W (V₁ r) - W (V₂ r)) 2 (volume.restrict (Icc 0 t)) := by
    have : IsFiniteMeasure (volume.restrict (Icc 0 t)) := ⟨by simp⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hWV₁_cont.sub hWV₂_cont).mono hsub)
    exact MemLp.of_bound
      (((hWV₁_cont.sub hWV₂_cont).mono hsub).aestronglyMeasurable measurableSet_Icc)
      (max M 0) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact (hM r hr).trans (le_max_left M 0))
  rw [intervalIntegral.integral_of_le ht0, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact abs_integral_mul_le_sqrt_mul_sqrt hf₁_t hdiff_t

private noncomputable def ceV₁ : ℝ := 25 * (1 - Real.exp (-60))

private noncomputable def ceGlyc (v : ℝ) : ℝ :=
  1 / 10 + (9 / 10) * (1 / (1 + Real.exp (-30000 * (v - (ceV₁ + 1 / 2000)))))

private noncomputable def ceForce (c r : ℝ) : ℝ :=
  if r ≤ 1 then 1500 else if r ≤ 2 then c else 0

private lemma ceV₁_bounds : (24 : ℝ) ≤ ceV₁ ∧ ceV₁ < 25 := by
  have hexp60 : (61 : ℝ) ≤ Real.exp 60 := by linarith [Real.add_one_le_exp (60 : ℝ)]
  have hexp_n60_pos : 0 < Real.exp (-60) := Real.exp_pos _
  have hexp_n60_le : Real.exp (-60) ≤ 1 / 25 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  dsimp [ceV₁]
  exact ⟨by linarith, by linarith⟩

private lemma ceGlyc_contDiff : ContDiff ℝ ⊤ ceGlyc := by
  have hex : ContDiff ℝ ⊤ (fun v : ℝ ↦ 1 + Real.exp (-30000 * (v - (ceV₁ + 1 / 2000)))) :=
    contDiff_const.add
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.div hex fun _ ↦ by positivity))

private lemma ceGlyc_strictMono : StrictMono ceGlyc := fun x y hxy ↦ by
  dsimp [ceGlyc]
  have hlt : Real.exp (-30000 * (y - (ceV₁ + 1 / 2000))) <
      Real.exp (-30000 * (x - (ceV₁ + 1 / 2000))) := Real.exp_lt_exp.mpr (by linarith)
  have hinv : 1 / (1 + Real.exp (-30000 * (x - (ceV₁ + 1 / 2000)))) <
      1 / (1 + Real.exp (-30000 * (y - (ceV₁ + 1 / 2000)))) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

private lemma ceGlyc_mem_Ico (v : ℝ) : ceGlyc v ∈ Ico (1 / 10 : ℝ) 1 := by
  dsimp [ceGlyc]
  have hex : 0 < Real.exp (-30000 * (v - (ceV₁ + 1 / 2000))) := Real.exp_pos _
  have hfrac_pos : 0 < 1 / (1 + Real.exp (-30000 * (v - (ceV₁ + 1 / 2000)))) := by positivity
  have hfrac_lt : 1 / (1 + Real.exp (-30000 * (v - (ceV₁ + 1 / 2000)))) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma ceForce_aestronglyMeasurable (c : ℝ) :
    AEStronglyMeasurable (ceForce c) (volume.restrict (Icc 0 kipchogeHorizon)) :=
  (Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable

private lemma ceForce_box {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1501) :
    ∀ᵐ t ∂volume.restrict (Icc 0 kipchogeHorizon), ceForce c t ∈ Icc (0 : ℝ) kipchogeMaxForce :=
  Eventually.of_forall fun t ↦ by
    dsimp [ceForce]; rw [kipchogeMaxForce_def]
    split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma ceForce_admissible {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1501) :
    IsAdmissibleRunnerForce kipchogeTau kipchogeUnitConv kipchogeMassConv kipchogeUptakeRate
      kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0 kipchogeMaxForce
      kipchogeHorizon ceGlyc 0 (ceForce c) := by
  let f := ceForce c
  have hfL : MemLp f 2 (volume.restrict (Icc 0 kipchogeHorizon)) :=
    memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable c) (ceForce_box hc0 hc1)
  have hfb := ceForce_box hc0 hc1
  have hf_nn : ∀ r, 0 ≤ f r := fun r ↦ by dsimp [f, ceForce]; split_ifs <;> linarith
  have hf_ub : ∀ r, f r ≤ if r ≤ 2 then 1501 else 0 := fun r ↦ by
    dsimp [f, ceForce]; split_ifs <;> linarith
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) kipchogeHorizon)) := ⟨by simp⟩
  have hf_int : IntegrableOn f (Icc 0 kipchogeHorizon) := hfL.integrable one_le_two
  have hT120 : (0 : ℝ) ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hV_cont := continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf_int
  have hV_le2 : ∀ r ∈ Icc (0 : ℝ) 2, runnerVelocity kipchogeTau 0 f r ≤ 26 := fun r hr ↦ by
    have hf2 : IntegrableOn f (Icc 0 2) :=
      hf_int.mono_set (Icc_subset_Icc_right (by norm_num [kipchogeHorizon_def]))
    have hle := runnerVelocity_le_of_ae_le hτ le_rfl (by norm_num : (0 : ℝ) ≤ 1501) hf2
      (Eventually.of_forall fun s ↦ by
        by_cases hs2 : s ≤ 2
        · simpa [hs2] using hf_ub s
        · exact le_trans (by simpa [hs2] using hf_ub s) (by norm_num)) r hr
    rw [zero_add, kipchogeTau_def] at hle
    rw [kipchogeTau_def]
    linarith
  have hwork_le : ∀ r ∈ Icc (0 : ℝ) kipchogeHorizon,
      kipchogeUnitConv * f r * runnerVelocity kipchogeTau 0 f r ≤
        if r ≤ 2 then 40 else 0 := fun r hr ↦ by
    have hV_nn := runnerVelocity_nonneg (τ := kipchogeTau) (T := kipchogeHorizon) le_rfl
      (Eventually.of_forall hf_nn) r hr
    rw [kipchogeUnitConv_def]
    by_cases hr2 : r ≤ 2
    · have hfr := hf_ub r
      simp only [hr2, ↓reduceIte] at hfr ⊢
      have hVr := hV_le2 r ⟨hr.1, hr2⟩
      have hf_r0 := hf_nn r
      nlinarith
    · have hfr := hf_ub r
      simp only [hr2, ↓reduceIte] at hfr ⊢
      have hfr0 : f r = 0 := le_antisymm hfr (hf_nn r)
      simp [hfr0]
  have hi40 : ∀ a b : ℝ, a ≤ b →
      IntervalIntegrable (fun r : ℝ ↦ if r ≤ 2 then (40 : ℝ) else 0) volume a b :=
    fun a b hab ↦ by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
      have hm : AEStronglyMeasurable (fun r : ℝ ↦ if r ≤ 2 then (40 : ℝ) else 0)
          (volume.restrict (Icc a b)) :=
        (Measurable.ite measurableSet_Iic measurable_const
          measurable_const).aestronglyMeasurable
      refine ((continuousOn_const (c := (40 : ℝ))).integrableOn_Icc (a := a) (b := b)).mono' hm
        (Eventually.of_forall fun r ↦ ?_)
      split_ifs <;> norm_num
  have h_int40 : ∀ t ∈ Icc (0 : ℝ) kipchogeHorizon,
      (∫ r in (0 : ℝ)..t, (if r ≤ 2 then (40 : ℝ) else 0)) ≤ 80 := by
    intro t ht
    by_cases ht2 : t ≤ 2
    · have heq : (∫ r in (0 : ℝ)..t, (if r ≤ 2 then (40 : ℝ) else 0)) =
          ∫ _ in (0 : ℝ)..t, (40 : ℝ) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le ht.1] at hr; simp [hr.2.trans ht2]
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; linarith
    · have h2t : (2 : ℝ) ≤ t := le_of_not_ge ht2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hi40 0 2 (by norm_num)) (hi40 2 t h2t)
      have h02 : (∫ r in (0 : ℝ)..2, (if r ≤ 2 then (40 : ℝ) else 0)) = 80 := by
        have heq : (∫ r in (0 : ℝ)..2, (if r ≤ 2 then (40 : ℝ) else 0)) =
            ∫ _ in (0 : ℝ)..2, (40 : ℝ) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by norm_num)] at hr; simp [hr.2]
        rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num
      have h2t0 : (∫ r in (2 : ℝ)..t, (if r ≤ 2 then (40 : ℝ) else 0)) = 0 := by
        have heq : (∫ r in (2 : ℝ)..t, (if r ≤ 2 then (40 : ℝ) else 0)) =
            ∫ _ in (2 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
          rw [uIoc_of_le h2t] at hr; simp [not_le.mpr hr.1]
        rw [heq, intervalIntegral.integral_zero]
      linarith
  refine ⟨hfL, hfb, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hiF : IntervalIntegrable (fun r ↦ kipchogeUnitConv * f r *
        runnerVelocity kipchogeTau 0 f r * (1 - ceGlyc (runnerVelocity kipchogeTau 0 f r)))
        volume 0 t := by
      have hcont : ContinuousOn (fun r ↦ runnerVelocity kipchogeTau 0 f r *
          (1 - ceGlyc (runnerVelocity kipchogeTau 0 f r))) (Icc 0 kipchogeHorizon) :=
        hV_cont.mul ((continuousOn_const (c := (1 : ℝ))).sub
          (ceGlyc_contDiff.continuous.comp_continuousOn hV_cont))
      exact intervalIntegrable_of_integrableOn_Icc_zero
        ((IntegrableOn.mul_continuousOn (hf_int.const_mul kipchogeUnitConv) hcont
          isCompact_Icc).congr_fun (fun _ _ ↦ by ring) measurableSet_Icc) ht
    have hbd := intervalIntegral.integral_mono_on ht.1 hiF (hi40 0 t ht.1) fun r hr ↦ by
      have hrm : r ∈ Icc 0 kipchogeHorizon := ⟨hr.1, hr.2.trans ht.2⟩
      have hw := hwork_le r hrm
      have hV_nn := runnerVelocity_nonneg (τ := kipchogeTau) (T := kipchogeHorizon) le_rfl
        (Eventually.of_forall hf_nn) r hrm
      have hwnn : 0 ≤ kipchogeUnitConv * f r * runnerVelocity kipchogeTau 0 f r := by
        rw [kipchogeUnitConv_def]; exact mul_nonneg (mul_nonneg (by norm_num) (hf_nn r)) hV_nn
      have hg := ceGlyc_mem_Ico (runnerVelocity kipchogeTau 0 f r)
      nlinarith only [hw, hwnn, hg.1, hg.2]
    rw [runnerFatEnergy_apply, kipchogeInitFat_def]; linarith [h_int40 t ht]
  · have hG_ii : IntervalIntegrable (fun r ↦ kipchogeUnitConv * f r *
        runnerVelocity kipchogeTau 0 f r * ceGlyc (runnerVelocity kipchogeTau 0 f r))
        volume 0 t :=
      intervalIntegrable_of_integrableOn_Icc_zero
        ((IntegrableOn.mul_continuousOn (hf_int.const_mul kipchogeUnitConv)
          (hV_cont.mul (ceGlyc_contDiff.continuous.comp_continuousOn hV_cont))
          isCompact_Icc).congr_fun
            (fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)
            measurableSet_Icc) ht
    have hbd := intervalIntegral.integral_mono_on ht.1 hG_ii (hi40 0 t ht.1) fun r hr ↦ by
      have hrm : r ∈ Icc 0 kipchogeHorizon := ⟨hr.1, hr.2.trans ht.2⟩
      have hw := hwork_le r hrm
      have hV_nn := runnerVelocity_nonneg (τ := kipchogeTau) (T := kipchogeHorizon) le_rfl
        (Eventually.of_forall hf_nn) r hrm
      have hwnn : 0 ≤ kipchogeUnitConv * f r * runnerVelocity kipchogeTau 0 f r := by
        rw [kipchogeUnitConv_def]; exact mul_nonneg (mul_nonneg (by norm_num) (hf_nn r)) hV_nn
      have hg := ceGlyc_mem_Ico (runnerVelocity kipchogeTau 0 f r)
      nlinarith only [hw, hwnn, hg.1, hg.2]
    rw [runnerGlycogenEnergy_apply, kipchogeInitGlycogen_def]
    have hzero : (∫ r in (0 : ℝ)..t, kipchogeMassConv * nutritionUptake kipchogeUptakeRate
          (runnerNutrition kipchogeLossRate kipchogeUptakeRate 0 0 r) -
        kipchogeUnitConv * f r * runnerVelocity kipchogeTau 0 f r *
          ceGlyc (runnerVelocity kipchogeTau 0 f r)) =
        -(∫ r in (0 : ℝ)..t, kipchogeUnitConv * f r * runnerVelocity kipchogeTau 0 f r *
          ceGlyc (runnerVelocity kipchogeTau 0 f r)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        simp only [runnerNutrition_zero_source, mul_zero, nutritionUptake_apply, zero_sub]
    rw [hzero]; linarith [h_int40 t ht]

private lemma ce_hi_pw (c a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ Real.exp (60 * s) * ceForce c s) volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
  have hm : AEStronglyMeasurable (fun s ↦ Real.exp (60 * s) * ceForce c s)
      (volume.restrict (Icc a b)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable
  refine ((continuousOn_const (c := Real.exp (60 * b) * max 1500 |c|)).integrableOn_Icc
      (a := a) (b := b)).mono' hm
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) ?_ (abs_nonneg _)
    (Real.exp_pos _).le
  dsimp [ceForce]; split_ifs
  · simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1500)] using le_max_left (1500 : ℝ) |c|
  · exact le_max_right _ _
  · simpa only [abs_zero] using le_trans (by norm_num) (le_max_left (1500 : ℝ) |c|)

private lemma ce_int_exp60 (a b : ℝ) :
    ∫ s in a..b, Real.exp (60 * s) = (Real.exp (60 * b) - Real.exp (60 * a)) / 60 := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun u ↦ Real.exp (60 * u) / 60) (Real.exp (60 * r)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (60 * u)) (Real.exp (60 * r) * 60) r := by
      simpa using ((hasDerivAt_id' r).const_mul (60 : ℝ)).exp
    exact (h1.div_const 60).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r ↦ Real.exp (60 * r)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring

private lemma ce_int_exp60_01 (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, Real.exp (60 * s) * ceForce c s) = 25 * (Real.exp (60 * t) - 1) := by
  have heq : (∫ s in (0 : ℝ)..t, Real.exp (60 * s) * ceForce c s) =
      ∫ s in (0 : ℝ)..t, Real.exp (60 * s) * 1500 := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; simp [ceForce, hs.2.trans ht.2]
  rw [heq, intervalIntegral.integral_mul_const, ce_int_exp60, mul_zero, Real.exp_zero]; ring

private lemma ceVelocity_split (c : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    runnerVelocity kipchogeTau 0 (ceForce c) r =
      if r ≤ 1 then 25 * (1 - Real.exp (-60 * r))
      else ceV₁ * Real.exp (-60 * (r - 1)) + (c / 60) * (1 - Real.exp (-60 * (r - 1))) := by
  have hexp_n (x : ℝ) : Real.exp (-x / (1 / 60 : ℝ)) = Real.exp (-60 * x) := by congr 1; ring
  have hexp_p (x : ℝ) : Real.exp (x / (1 / 60 : ℝ)) = Real.exp (60 * x) := by congr 1; ring
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte, runnerVelocity_apply, kipchogeTau_def, zero_add, hexp_n, hexp_p]
    rw [ce_int_exp60_01 c ⟨hr.1, hr1⟩]
    have hexp : Real.exp (-60 * r) * Real.exp (60 * r) = 1 := by
      rw [← Real.exp_add, show -60 * r + 60 * r = 0 by ring, Real.exp_zero]
    calc Real.exp (-60 * r) * (25 * (Real.exp (60 * r) - 1))
      _ = 25 * (Real.exp (-60 * r) * Real.exp (60 * r) - Real.exp (-60 * r)) := by ring
      _ = 25 * (1 - Real.exp (-60 * r)) := by rw [hexp]
  · simp only [hr1, ↓reduceIte, runnerVelocity_apply, kipchogeTau_def, zero_add, hexp_n, hexp_p]
    have h1r : (1 : ℝ) ≤ r := le_of_not_ge hr1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (ce_hi_pw c 0 1 zero_le_one) (ce_hi_pw c 1 r h1r)
    have htail : (∫ s in (1 : ℝ)..r, Real.exp (60 * s) * ceForce c s) =
        c * ((Real.exp (60 * r) - Real.exp 60) / 60) := by
      have heq : (∫ s in (1 : ℝ)..r, Real.exp (60 * s) * ceForce c s) =
          ∫ s in (1 : ℝ)..r, Real.exp (60 * s) * c := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le h1r] at hs
        simp [ceForce, not_le.mpr hs.1, hs.2.trans hr.2]
      rw [heq, intervalIntegral.integral_mul_const, ce_int_exp60, mul_one]; ring
    rw [← hsplit, ce_int_exp60_01 c ⟨zero_le_one, le_rfl⟩, mul_one, htail]
    have hexp1 : Real.exp (-60 * r) * Real.exp 60 = Real.exp (-60 * (r - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpr : Real.exp (-60 * r) * Real.exp (60 * r) = 1 := by
      rw [← Real.exp_add, show -60 * r + 60 * r = 0 by ring, Real.exp_zero]
    have hexp_n60 : Real.exp (-60) * Real.exp (-60 * (r - 1)) = Real.exp (-60 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-60 * r) *
          (25 * (Real.exp 60 - 1) + c * ((Real.exp (60 * r) - Real.exp 60) / 60))
      _ = (25 - c / 60) * (Real.exp (-60 * r) * Real.exp 60) - 25 * Real.exp (-60 * r) +
            (c / 60) * (Real.exp (-60 * r) * Real.exp (60 * r)) := by ring
      _ = (25 - c / 60) * Real.exp (-60 * (r - 1)) -
            25 * (Real.exp (-60) * Real.exp (-60 * (r - 1))) + (c / 60) * 1 := by
          rw [hexp1, hexpr, hexp_n60]
      _ = ceV₁ * Real.exp (-60 * (r - 1)) + (c / 60) * (1 - Real.exp (-60 * (r - 1))) := by
          dsimp [ceV₁]; ring

private lemma ceVelocity_tail (c : ℝ) {r : ℝ} (hr2 : 2 ≤ r) :
    runnerVelocity kipchogeTau 0 (ceForce c) r =
      runnerVelocity kipchogeTau 0 (ceForce c) 2 * Real.exp (-60 * (r - 2)) := by
  have hexp_n (x : ℝ) : Real.exp (-x / (1 / 60 : ℝ)) = Real.exp (-60 * x) := by congr 1; ring
  have hexp_p (x : ℝ) : Real.exp (x / (1 / 60 : ℝ)) = Real.exp (60 * x) := by congr 1; ring
  simp only [runnerVelocity_apply, kipchogeTau_def, zero_add, hexp_n, hexp_p]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ce_hi_pw c 0 2 (by norm_num)) (ce_hi_pw c 2 r hr2)
  have hzero : (∫ s in (2 : ℝ)..r, Real.exp (60 * s) * ceForce c s) = 0 := by
    have heq : (∫ s in (2 : ℝ)..r, Real.exp (60 * s) * ceForce c s) =
        ∫ _ in (2 : ℝ)..r, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hr2] at hs
      have h2s : ¬ s ≤ 2 := not_le.mpr hs.1
      have h1s : ¬ s ≤ 1 := not_le.mpr (by linarith [hs.1])
      simp [ceForce, h1s, h2s]
    rw [heq, intervalIntegral.integral_zero]
  rw [← hsplit, hzero, add_zero]
  have hexp : Real.exp (-60 * r) = Real.exp (-60 * (r - 2)) * Real.exp (-60 * 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma ceVelocity_1_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r =
      if r ≤ 1 then 25 * (1 - Real.exp (-60 * r))
      else ceV₁ + (1 / 600) * (1 - Real.exp (-60 * (r - 1))) := by
  have h := ceVelocity_split (60 * ceV₁ + 1 / 10) hr
  by_cases hr1 : r ≤ 1 <;> simp [hr1] at h ⊢ <;> linarith

private lemma ceVelocity_2_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r =
      if r ≤ 1 then 25 * (1 - Real.exp (-60 * r)) else ceV₁ := by
  have h := ceVelocity_split (60 * ceV₁) hr
  by_cases hr1 : r ≤ 1 <;> simp [hr1] at h ⊢ <;> linarith

private lemma ce_norm_f1_le :
    Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon, ceForce (60 * ceV₁ + 1 / 10) r ^ 2) ≤ 2200 := by
  let f₁ := ceForce (60 * ceV₁ + 1 / 10)
  have hf₁_memLp : MemLp f₁ 2 (volume.restrict (Icc 0 kipchogeHorizon)) :=
    memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))
  have hi_f1sq : IntegrableOn (fun r ↦ f₁ r ^ 2) (Icc 0 kipchogeHorizon) :=
    hf₁_memLp.integrable_sq
  have hi_bd : IntegrableOn (fun r : ℝ ↦ if r ≤ 2 then (1501 : ℝ) ^ 2 else 0)
      (Icc 0 kipchogeHorizon) := by
    have hm : AEStronglyMeasurable (fun r : ℝ ↦ if r ≤ 2 then (1501 : ℝ) ^ 2 else 0)
        (volume.restrict (Icc 0 kipchogeHorizon)) :=
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
    refine ((continuousOn_const (c := (1501 : ℝ) ^ 2)).integrableOn_Icc).mono' hm
      (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  have hle_sq : ∫ r in Icc (0 : ℝ) kipchogeHorizon, f₁ r ^ 2 ≤
      ∫ r in Icc (0 : ℝ) kipchogeHorizon, (if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) := by
    refine integral_mono hi_f1sq hi_bd fun r ↦ ?_
    dsimp [f₁, ceForce]
    by_cases hr1 : r ≤ 1
    · simp [hr1, hr1.trans (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
    · by_cases hr2 : r ≤ 2
      · simp only [hr1, hr2, ↓reduceIte]
        have h0 : 0 ≤ 60 * ceV₁ + 1 / 10 := by linarith [ceV₁_bounds.1]
        have h1 : 60 * ceV₁ + 1 / 10 ≤ 1501 := by linarith [ceV₁_bounds.2]
        nlinarith only [h0, h1]
      · simp [hr1, hr2]
  have hT120 : (0 : ℝ) ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hbd_val : (∫ r in Icc (0 : ℝ) kipchogeHorizon, (if r ≤ 2 then (1501 : ℝ) ^ 2 else 0)) =
      2 * 1501 ^ 2 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT120]
    have hi_c : ∀ a b : ℝ, a ≤ b →
        IntervalIntegrable (fun r : ℝ ↦ if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) volume a b :=
      fun a b hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (((continuousOn_const (c := (1501 : ℝ) ^ 2)).integrableOn_Icc (a := a) (b := b)).mono'
          (Measurable.ite measurableSet_Iic measurable_const
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num))
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hi_c 0 2 (by norm_num)) (hi_c 2 kipchogeHorizon (by norm_num [kipchogeHorizon_def]))
    have h02 : (∫ r in (0 : ℝ)..2, if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) = 2 * 1501 ^ 2 := by
      have heq : (∫ r in (0 : ℝ)..2, if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) =
          ∫ _ in (0 : ℝ)..2, (1501 : ℝ) ^ 2 := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hr; simp [hr.2]
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2T : (∫ r in (2 : ℝ)..kipchogeHorizon, if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) = 0 := by
      have heq : (∫ r in (2 : ℝ)..kipchogeHorizon, if r ≤ 2 then (1501 : ℝ) ^ 2 else 0) =
          ∫ _ in (2 : ℝ)..kipchogeHorizon, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le (by norm_num [kipchogeHorizon_def])] at hr; simp [not_le.mpr hr.1]
      rw [heq, intervalIntegral.integral_zero]
    linarith
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

private lemma ce_norm_Vdiff_le :
    let V₁ := runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10))
    let V₂ := runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁))
    Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon, (V₁ r - V₂ r) ^ 2) ≤ 1 / 500 := by
  intro V₁ V₂
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) kipchogeHorizon)) := ⟨by simp⟩
  have hf₁_int : IntegrableOn (ceForce (60 * ceV₁ + 1 / 10)) (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hf₂_int : IntegrableOn (ceForce (60 * ceV₁)) (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hT120 : (0 : ℝ) ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hV₁_cont : ContinuousOn V₁ (Icc 0 kipchogeHorizon) :=
    continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf₁_int
  have hV₂_cont : ContinuousOn V₂ (Icc 0 kipchogeHorizon) :=
    continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf₂_int
  have hdiff_int : IntegrableOn (fun r ↦ (V₁ r - V₂ r) ^ 2) (Icc 0 kipchogeHorizon) :=
    ((hV₁_cont.sub hV₂_cont).pow 2).integrableOn_Icc
  have hdiff_ii : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ kipchogeHorizon →
      IntervalIntegrable (fun r ↦ (V₁ r - V₂ r) ^ 2) volume a b := fun a b ha0 hab hbT ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hdiff_int.mono_set (Icc_subset_Icc ha0 hbT))
  have h2diff : |V₁ 2 - V₂ 2| ≤ 1 / 600 := by
    have h2m : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, le_rfl⟩
    change |runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) 2 -
      runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) 2| ≤ 1 / 600
    rw [ceVelocity_1_eq h2m, ceVelocity_2_eq h2m]
    simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
    have h2m1 : -60 * ((2 : ℝ) - 1) = -60 := by norm_num
    have h1 : 0 ≤ 1 - Real.exp (-60) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : (-60 : ℝ) ≤ 0)]
    have h2 : 1 - Real.exp (-60) ≤ 1 := by linarith [Real.exp_pos (-60)]
    rw [h2m1, add_sub_cancel_left, abs_of_nonneg (by nlinarith only [h1])]
    nlinarith only [h2]
  have h_01 : (∫ r in (0 : ℝ)..1, (V₁ r - V₂ r) ^ 2) = 0 := by
    have heq : (∫ r in (0 : ℝ)..1, (V₁ r - V₂ r) ^ 2) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr
      have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨hr.1, hr.2.trans (by norm_num)⟩
      change (runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r -
        runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r) ^ 2 = 0
      rw [ceVelocity_1_eq hrm, ceVelocity_2_eq hrm]; simp [hr.2]
    rw [heq, intervalIntegral.integral_zero]
  have h_12 : (∫ r in (1 : ℝ)..2, (V₁ r - V₂ r) ^ 2) ≤ 1 / 360000 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      (hdiff_ii 1 2 (by norm_num) (by norm_num) (by norm_num [kipchogeHorizon_def]))
      (intervalIntegrable_const (c := (1 / 360000 : ℝ))) fun r hr ↦ by
        have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr.1], hr.2⟩
        change (runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r -
          runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r) ^ 2 ≤ 1 / 360000
        rw [ceVelocity_1_eq hrm, ceVelocity_2_eq hrm]
        by_cases hr1 : r ≤ 1
        · simp [hr1]
        · simp only [hr1, ↓reduceIte, add_sub_cancel_left]
          have he1 : 0 ≤ 1 - Real.exp (-60 * (r - 1)) := by
            linarith [Real.exp_le_one_iff.mpr (by linarith [hr.1] : -60 * (r - 1) ≤ 0)]
          have he2 : 1 - Real.exp (-60 * (r - 1)) ≤ 1 := by
            linarith [Real.exp_pos (-60 * (r - 1))]
          nlinarith only [he1, he2]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h_2a : (∫ r in (2 : ℝ)..(21 / 10 : ℝ), (V₁ r - V₂ r) ^ 2) ≤ 1 / 3600000 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 21 / 10)
      (hdiff_ii 2 (21 / 10) (by norm_num) (by norm_num) (by norm_num [kipchogeHorizon_def]))
      (intervalIntegrable_const (c := (1 / 360000 : ℝ))) fun r hr ↦ by
        have ht1 := ceVelocity_tail (60 * ceV₁ + 1 / 10) hr.1
        have ht2 := ceVelocity_tail (60 * ceV₁) hr.1
        have hle : |V₁ r - V₂ r| ≤ 1 / 600 := by
          change |runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r -
            runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r| ≤ 1 / 600
          rw [ht1, ht2, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hex1 : Real.exp (-60 * (r - 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hr.1])
          exact (mul_le_mul h2diff hex1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
        rw [← sq_abs]; nlinarith only [hle, abs_nonneg (V₁ r - V₂ r)]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h_aT : (∫ r in (21 / 10 : ℝ)..kipchogeHorizon, (V₁ r - V₂ r) ^ 2) ≤ 1 / 3600000 := by
    have hexp6 : (64 : ℝ) ≤ Real.exp 6 := by
      have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 6
      rw [h6]
      exact (by norm_num : (64 : ℝ) = 2 ^ 6).symm ▸ pow_le_pow_left₀ (by norm_num) hexp_ge2 6
    have hmono := intervalIntegral.integral_mono_on
      (by norm_num [kipchogeHorizon_def] : (21 / 10 : ℝ) ≤ kipchogeHorizon)
      (hdiff_ii (21 / 10) kipchogeHorizon (by norm_num)
        (by norm_num [kipchogeHorizon_def]) le_rfl)
      (intervalIntegrable_const (c := (1 / (360000 * 4096) : ℝ))) fun r hr ↦ by
        have hr2 : 2 ≤ r := by linarith [hr.1]
        have ht1 := ceVelocity_tail (60 * ceV₁ + 1 / 10) hr2
        have ht2 := ceVelocity_tail (60 * ceV₁) hr2
        have hex_le : Real.exp (-60 * (r - 2)) ≤ 1 / 64 := by
          rw [show -60 * (r - 2) = -(60 * (r - 2)) by ring, Real.exp_neg]
          exact inv_le_of_inv_le₀ (by norm_num)
            (le_trans (by norm_num) (hexp6.trans (Real.exp_le_exp.mpr (by linarith [hr.1]))))
        have hle : |V₁ r - V₂ r| ≤ (1 / 600) * (1 / 64) := by
          change |runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r -
            runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r| ≤ (1 / 600) * (1 / 64)
          rw [ht1, ht2, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul h2diff hex_le (Real.exp_pos _).le (by norm_num)
        rw [← sq_abs]; nlinarith only [hle, abs_nonneg (V₁ r - V₂ r)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, kipchogeHorizon_def] at hmono
    rw [kipchogeHorizon_def]; linarith
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hdiff_ii 0 1 le_rfl (by norm_num) (by norm_num [kipchogeHorizon_def]))
    (hdiff_ii 1 2 (by norm_num) (by norm_num) (by norm_num [kipchogeHorizon_def]))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hdiff_ii 2 (21 / 10) (by norm_num) (by norm_num) (by norm_num [kipchogeHorizon_def]))
    (hdiff_ii (21 / 10) kipchogeHorizon (by norm_num)
      (by norm_num [kipchogeHorizon_def]) le_rfl)
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hdiff_ii 0 2 le_rfl (by norm_num) (by norm_num [kipchogeHorizon_def]))
    (hdiff_ii 2 kipchogeHorizon (by norm_num) (by norm_num [kipchogeHorizon_def]) le_rfl)
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT120]
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

private lemma ce_weak_le :
    let f₁ := ceForce (60 * ceV₁ + 1 / 10)
    let f₂ := ceForce (60 * ceV₁)
    let V₂ := runnerVelocity kipchogeTau 0 f₂
    |∫ r in (0 : ℝ)..2, V₂ r * (f₁ r - f₂ r)| ≤ 5 / 2 := by
  intro f₁ f₂ V₂
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) kipchogeHorizon)) := ⟨by simp⟩
  have hf₁_int : IntegrableOn f₁ (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hf₂_int : IntegrableOn f₂ (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hT120 : (0 : ℝ) ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hV₂_cont : ContinuousOn V₂ (Icc 0 kipchogeHorizon) :=
    continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf₂_int
  have hi_all : IntegrableOn (fun r ↦ V₂ r * (f₁ r - f₂ r)) (Icc 0 kipchogeHorizon) :=
    (IntegrableOn.mul_continuousOn (hf₁_int.sub hf₂_int) hV₂_cont isCompact_Icc).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Icc
  have hi01 : IntervalIntegrable (fun r ↦ V₂ r * (f₁ r - f₂ r)) volume 0 1 :=
    intervalIntegrable_of_integrableOn_Icc_zero hi_all
      ⟨by norm_num, by norm_num [kipchogeHorizon_def]⟩
  have hi12 : IntervalIntegrable (fun r ↦ V₂ r * (f₁ r - f₂ r)) volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hi_all.mono_set (Icc_subset_Icc (by norm_num) (by norm_num [kipchogeHorizon_def])))
  have h01_zero : (∫ r in (0 : ℝ)..1, V₂ r * (f₁ r - f₂ r)) = 0 := by
    have heq : (∫ r in (0 : ℝ)..1, V₂ r * (f₁ r - f₂ r)) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hr; simp [f₁, f₂, ceForce, hr.2]
    rw [heq, intervalIntegral.integral_zero]
  have h12_val : (∫ r in (1 : ℝ)..2, V₂ r * (f₁ r - f₂ r)) = ceV₁ / 10 := by
    have heq : (∫ r in (1 : ℝ)..2, V₂ r * (f₁ r - f₂ r)) = ∫ _ in (1 : ℝ)..2, ceV₁ / 10 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at hr
      have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr.1], hr.2⟩
      have hnr : ¬ r ≤ 1 := not_le.mpr hr.1
      change runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r * (f₁ r - f₂ r) = ceV₁ / 10
      rw [ceVelocity_2_eq hrm]
      simp [f₁, f₂, ceForce, hnr, hr.2]; ring
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have htot := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
  rw [← htot, h01_zero, zero_add, h12_val, abs_of_nonneg (by linarith [ceV₁_bounds.1])]
  linarith [ceV₁_bounds.2]

private lemma ce_lhs_ge :
    let f₁ := ceForce (60 * ceV₁ + 1 / 10)
    let f₂ := ceForce (60 * ceV₁)
    let V₁ := runnerVelocity kipchogeTau 0 f₁
    let V₂ := runnerVelocity kipchogeTau 0 f₂
    (27 : ℝ) ≤ |(∫ r in (0 : ℝ)..2, (kipchogeUnitConv * f₁ r * V₁ r) * (1 - ceGlyc (V₁ r))) -
      (∫ r in (0 : ℝ)..2, (kipchogeUnitConv * f₂ r * V₂ r) * (1 - ceGlyc (V₂ r)))| := by
  intro f₁ f₂ V₁ V₂
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) kipchogeHorizon)) := ⟨by simp⟩
  have hf₁_int : IntegrableOn f₁ (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hf₂_int : IntegrableOn f₂ (Icc 0 kipchogeHorizon) :=
    (memLp_two_of_ae_mem_Icc_est (ceForce_aestronglyMeasurable _)
      (ceForce_box (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]))).integrable
      one_le_two
  have hT120 : (0 : ℝ) ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hV₁_cont : ContinuousOn V₁ (Icc 0 kipchogeHorizon) :=
    continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf₁_int
  have hV₂_cont : ContinuousOn V₂ (Icc 0 kipchogeHorizon) :=
    continuousOn_runnerVelocity (V₀ := 0) hT120 hτ hf₂_int
  let g1 : ℝ → ℝ := fun r ↦ (kipchogeUnitConv * f₁ r * V₁ r) * (1 - ceGlyc (V₁ r))
  let g2 : ℝ → ℝ := fun r ↦ (kipchogeUnitConv * f₂ r * V₂ r) * (1 - ceGlyc (V₂ r))
  have hg1_int : IntegrableOn g1 (Icc 0 kipchogeHorizon) := by
    have hcont : ContinuousOn (fun r ↦ V₁ r * (1 - ceGlyc (V₁ r))) (Icc 0 kipchogeHorizon) :=
      hV₁_cont.mul ((continuousOn_const (c := (1 : ℝ))).sub
        (ceGlyc_contDiff.continuous.comp_continuousOn hV₁_cont))
    exact (IntegrableOn.mul_continuousOn (hf₁_int.const_mul kipchogeUnitConv) hcont
      isCompact_Icc).congr_fun (fun _ _ ↦ by dsimp [g1]; ring) measurableSet_Icc
  have hg2_int : IntegrableOn g2 (Icc 0 kipchogeHorizon) := by
    have hcont : ContinuousOn (fun r ↦ V₂ r * (1 - ceGlyc (V₂ r))) (Icc 0 kipchogeHorizon) :=
      hV₂_cont.mul ((continuousOn_const (c := (1 : ℝ))).sub
        (ceGlyc_contDiff.continuous.comp_continuousOn hV₂_cont))
    exact (IntegrableOn.mul_continuousOn (hf₂_int.const_mul kipchogeUnitConv) hcont
      isCompact_Icc).congr_fun (fun _ _ ↦ by dsimp [g2]; ring) measurableSet_Icc
  have hg_ii : ∀ {g : ℝ → ℝ}, IntegrableOn g (Icc 0 kipchogeHorizon) → ∀ {a b : ℝ},
      0 ≤ a → a ≤ b → b ≤ 2 → IntervalIntegrable g volume a b := by
    intro g hg a b hab0 hab hab2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hg.mono_set (Icc_subset_Icc hab0 (hab2.trans (by norm_num [kipchogeHorizon_def]))))
  have h01_eq : (∫ r in (0 : ℝ)..1, g1 r) = ∫ r in (0 : ℝ)..1, g2 r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hr
    have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨hr.1, by linarith [hr.2]⟩
    dsimp [g1, g2, V₁, V₂]
    rw [ceVelocity_1_eq hrm, ceVelocity_2_eq hrm]
    simp [f₁, f₂, ceForce, hr.2]
  have hI2_ge : (30 : ℝ) ≤ ∫ r in (1 : ℝ)..2, g2 r := by
    have hexp15 : (32768 : ℝ) ≤ Real.exp 15 := by
      have h15 : Real.exp 15 = (Real.exp 1) ^ 15 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 15
      rw [h15]
      exact (by norm_num : (32768 : ℝ) = 2 ^ 15).symm ▸ pow_le_pow_left₀ (by norm_num) hexp_ge2 15
    have hglyc_v1 : (8 / 9 : ℝ) ≤ 1 - ceGlyc ceV₁ := by
      dsimp [ceGlyc]
      have he : Real.exp (-30000 * (ceV₁ - (ceV₁ + 1 / 2000))) = Real.exp 15 := by congr 1; ring
      rw [he]
      have hfrac : 1 / (1 + Real.exp 15) ≤ 1 / 32769 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hpt : (30 : ℝ) ≤ (kipchogeUnitConv * (60 * ceV₁) * ceV₁) * (1 - ceGlyc ceV₁) := by
      rw [kipchogeUnitConv_def]
      have hvv : (34 : ℝ) ≤ (1 / 1000 : ℝ) * (60 * ceV₁) * ceV₁ := by
        nlinarith only [ceV₁_bounds.1]
      nlinarith only [hvv, hglyc_v1]
    have heq : ∫ r in (1 : ℝ)..2, g2 r =
        ∫ _ in (1 : ℝ)..2, (kipchogeUnitConv * (60 * ceV₁) * ceV₁) * (1 - ceGlyc ceV₁) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at hr
      have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr.1], hr.2⟩
      have hnr : ¬ r ≤ 1 := not_le.mpr hr.1
      dsimp [g2, V₂]; rw [ceVelocity_2_eq hrm]; simp [f₂, ceForce, hnr, hr.2]
    rw [heq, intervalIntegral.integral_const, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul,
      one_mul]
    exact hpt
  have hI1_le : (∫ r in (1 : ℝ)..2, g1 r) ≤ 3 := by
    let m : ℝ := 1 + 1 / 30
    have hg1_a : IntervalIntegrable g1 volume 1 m :=
      hg_ii hg1_int (by norm_num) (by norm_num [m]) (by norm_num [m])
    have hg1_b : IntervalIntegrable g1 volume m 2 :=
      hg_ii hg1_int (by norm_num [m]) (by norm_num [m]) (by norm_num)
    have hwork_bd : ∀ r ∈ Ioc (1 : ℝ) 2,
        0 ≤ kipchogeUnitConv * f₁ r * V₁ r ∧ kipchogeUnitConv * f₁ r * V₁ r ≤ 45 := by
      intro r hr
      have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr.1], hr.2⟩
      have hnr : ¬ r ≤ 1 := not_le.mpr hr.1
      have hf1_eq : f₁ r = 60 * ceV₁ + 1 / 10 := by simp [f₁, ceForce, hnr, hr.2]
      have hV1_e : V₁ r = ceV₁ + (1 / 600) * (1 - Real.exp (-60 * (r - 1))) := by
        dsimp [V₁]; rw [ceVelocity_1_eq hrm]; simp [hnr]
      have hexp0 : 0 < Real.exp (-60 * (r - 1)) := Real.exp_pos _
      have hexp1 : Real.exp (-60 * (r - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [hr.1])
      have hV1_lo : 0 ≤ V₁ r := by linarith only [ceV₁_bounds.1, hV1_e, hexp1]
      have hV1_hi : V₁ r ≤ 26 := by linarith only [ceV₁_bounds.2, hV1_e, hexp0]
      have hf1_lo : 0 ≤ f₁ r := by linarith only [ceV₁_bounds.1, hf1_eq]
      have hf1_hi : f₁ r ≤ 1501 := by linarith only [ceV₁_bounds.2, hf1_eq]
      rw [kipchogeUnitConv_def]
      refine ⟨mul_nonneg (mul_nonneg (by norm_num) hf1_lo) hV1_lo, ?_⟩
      calc (1 / 1000 : ℝ) * f₁ r * V₁ r
          ≤ (1 / 1000 : ℝ) * 1501 * 26 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf1_hi (by norm_num)) hV1_hi hV1_lo
              (by norm_num)
        _ ≤ 45 := by norm_num
    have h_part1 : (∫ r in (1 : ℝ)..m, g1 r) ≤ 3 / 2 := by
      have hne1_a : ∀ᵐ r ∂volume.restrict (Icc (1 : ℝ) m), r ≠ 1 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hmono : (∫ r in (1 : ℝ)..m, g1 r) ≤ ∫ _ in (1 : ℝ)..m, (45 : ℝ) := by
        refine intervalIntegral.integral_mono_ae_restrict (by norm_num [m]) hg1_a
          intervalIntegrable_const ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hne1_a] with r hne hr
        have hgt : 1 < r := lt_of_le_of_ne hr.1 (Ne.symm (hne hr))
        have hw := hwork_bd r ⟨hgt, by dsimp [m] at hr; linarith [hr.2]⟩
        have hg_m := ceGlyc_mem_Ico (V₁ r)
        dsimp [g1]
        have h1g : 1 - ceGlyc (V₁ r) ≤ 1 := by linarith only [hg_m.1]
        exact mul_le_of_le_one_right hw.1 h1g |>.trans hw.2
      have hbd : (m - 1) * (45 : ℝ) ≤ 3 / 2 := by dsimp [m]; norm_num
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans hbd
    have h_part2 : (∫ r in m..2, g1 r) ≤ 1 := by
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 2
        rw [h2]
        exact (by norm_num : (4 : ℝ) = 2 ^ 2).symm ▸ pow_le_pow_left₀ (by norm_num) hexp_ge2 2
      have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
        have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
          simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 8
        rw [h8]
        exact (by norm_num : (256 : ℝ) = 2 ^ 8).symm ▸ pow_le_pow_left₀ (by norm_num) hexp_ge2 8
      have hmono : (∫ r in m..2, g1 r) ≤ ∫ _ in m..2, (45 * (1 / 256 : ℝ)) := by
        refine intervalIntegral.integral_mono_ae_restrict (by norm_num [m]) hg1_b
          intervalIntegrable_const ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun r hr ↦ ?_
        have hr12 : r ∈ Ioc (1 : ℝ) 2 := ⟨by dsimp [m] at hr; linarith [hr.1], hr.2⟩
        have hw := hwork_bd r hr12
        have hrm : r ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hr12.1], hr12.2⟩
        have hnr : ¬ r ≤ 1 := not_le.mpr hr12.1
        have hV1_e : V₁ r = ceV₁ + (1 / 600) * (1 - Real.exp (-60 * (r - 1))) := by
          dsimp [V₁]; rw [ceVelocity_1_eq hrm]; simp [hnr]
        have hexp_n2 : Real.exp (-60 * (r - 1)) ≤ 1 / 4 := by
          have h2le : 2 ≤ 60 * (r - 1) := by dsimp [m] at hr; linarith [hr.1]
          rw [show -60 * (r - 1) = -(60 * (r - 1)) by ring, Real.exp_neg]
          exact inv_le_of_inv_le₀ (by norm_num)
            (le_trans (by norm_num) (hexp2.trans (Real.exp_le_exp.mpr h2le)))
        have hshift : (8 : ℝ) ≤ 30000 * (V₁ r - (ceV₁ + 1 / 2000)) := by
          linarith only [hV1_e, hexp_n2]
        have hexp_tail : Real.exp (-30000 * (V₁ r - (ceV₁ + 1 / 2000))) ≤ 1 / 256 := by
          rw [show -30000 * (V₁ r - (ceV₁ + 1 / 2000)) =
              -(30000 * (V₁ r - (ceV₁ + 1 / 2000))) by ring, Real.exp_neg]
          exact inv_le_of_inv_le₀ (by norm_num)
            (le_trans (by norm_num) (hexp8.trans (Real.exp_le_exp.mpr hshift)))
        have h1g : 1 - ceGlyc (V₁ r) ≤ 1 / 256 := by
          dsimp [ceGlyc]
          set e := Real.exp (-30000 * (V₁ r - (ceV₁ + 1 / 2000)))
          have he0 : 0 < e := Real.exp_pos _
          have hfrac : 1 - (1 / 10 + (9 / 10) * (1 / (1 + e))) = (9 / 10) * (e / (1 + e)) := by
            field_simp; ring
          rw [hfrac]
          have he_le : e / (1 + e) ≤ e := div_le_self he0.le (by linarith)
          nlinarith only [hexp_tail, he_le, he0]
        dsimp [g1]
        exact mul_le_mul hw.2 h1g (by linarith only [(ceGlyc_mem_Ico (V₁ r)).2]) (by norm_num)
      have hbd : (2 - m) * (45 * (1 / 256 : ℝ)) ≤ 1 := by dsimp [m]; norm_num
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact hmono.trans hbd
    rw [← intervalIntegral.integral_add_adjacent_intervals hg1_a hg1_b]
    exact (add_le_add h_part1 h_part2).trans (by norm_num)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_ii hg1_int (a := 0) (b := 1) le_rfl (by norm_num) (by norm_num))
    (hg_ii hg1_int (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_ii hg2_int (a := 0) (b := 1) le_rfl (by norm_num) (by norm_num))
    (hg_ii hg2_int (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
  have hdiff_eq : (∫ r in (0 : ℝ)..2, g1 r) - (∫ r in (0 : ℝ)..2, g2 r) =
      (∫ r in (1 : ℝ)..2, g1 r) - ∫ r in (1 : ℝ)..2, g2 r := by
    rw [← hs1, ← hs2, h01_eq]; ring
  rw [hdiff_eq, abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- **Counterexample to the raw Section 4.2 displayed inequality (line 764) on the exact
Kipchoge marathon standing parameters.**
With `kipchogeTau`, `kipchogeUnitConv = 1 / 1000`, `kipchogeMassConv`, `kipchogeUptakeRate`,
`kipchogeLossRate`, `kipchogeInitGlycogen = 144`, `kipchogeInitFat = 3439`, `kipchogeMaxForce`,
`kipchogeHorizon = 120`, rest initial state `V(0) = 0`, `N(0) = 0`, `s = 0`, and a smooth `C^∞`
strictly increasing `glyc : ℝ → [1/10, 1)`, there exist admissible controls
`f₁, f₂ ∈ admissibleRunnerForces` solving the paper's ODE whose fat-expenditure integral difference
at `t = 2` strictly exceeds `‖f₁‖_{L²[0, T]} * ‖V₁ - V₂‖_{L²[0, T]} + |∫₀² V₂ * (f₁ - f₂)|`. -/
theorem sec42_displayed_ineq_counterexample :
    ∃ (glyc f₁ f₂ : ℝ → ℝ),
      ContDiff ℝ ⊤ glyc ∧ StrictMono glyc ∧ (∀ v, glyc v ∈ Ico (1 / 10 : ℝ) 1) ∧
      IsAdmissibleRunnerForce kipchogeTau kipchogeUnitConv kipchogeMassConv kipchogeUptakeRate
        kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0 kipchogeMaxForce
        kipchogeHorizon glyc 0 f₁ ∧
      IsAdmissibleRunnerForce kipchogeTau kipchogeUnitConv kipchogeMassConv kipchogeUptakeRate
        kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0 kipchogeMaxForce
        kipchogeHorizon glyc 0 f₂ ∧
      let V₁ := runnerVelocity kipchogeTau 0 f₁
      let V₂ := runnerVelocity kipchogeTau 0 f₂
      Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon, f₁ r ^ 2) *
          Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon, (V₁ r - V₂ r) ^ 2) +
        |∫ r in (0 : ℝ)..2, V₂ r * (f₁ r - f₂ r)| <
      |(∫ r in (0 : ℝ)..2, (kipchogeUnitConv * f₁ r * V₁ r) * (1 - glyc (V₁ r))) -
        (∫ r in (0 : ℝ)..2, (kipchogeUnitConv * f₂ r * V₂ r) * (1 - glyc (V₂ r)))| := by
  refine ⟨ceGlyc, ceForce (60 * ceV₁ + 1 / 10), ceForce (60 * ceV₁),
    ceGlyc_contDiff, ceGlyc_strictMono, ceGlyc_mem_Ico,
    ceForce_admissible (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]),
    ceForce_admissible (by linarith [ceV₁_bounds.1]) (by linarith [ceV₁_bounds.2]), ?_⟩
  have h1 : Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon, ceForce (60 * ceV₁ + 1 / 10) r ^ 2) *
      Real.sqrt (∫ r in Icc (0 : ℝ) kipchogeHorizon,
        (runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁ + 1 / 10)) r -
          runnerVelocity kipchogeTau 0 (ceForce (60 * ceV₁)) r) ^ 2) ≤ 2200 * (1 / 500) :=
    mul_le_mul ce_norm_f1_le ce_norm_Vdiff_le (Real.sqrt_nonneg _) (by norm_num)
  linarith [h1, ce_weak_le, ce_lhs_ge]

/-- **Joint intended-domain non-vacuity witness (`kipchoge_exists_optimal_runner_force`).**
On the world-record marathon benchmark parameters (`kipchoge*`) with `glycGood kipchogeVVO2Max` and
the finite two-strategy set `{0, fourGel}` (zero intake vs. four `200`-Calorie gels), both
`exists_optimal_runner_force` and `exists_optimal_runner_strategy_and_force` yield admissible
solutions achieving strictly positive distance (bounded below by the admissible constant force `200`
from `kipchoge_const_force_admissible`). -/
theorem kipchoge_exists_optimal_runner_force :
    let glyc := glycGood kipchogeVVO2Max
    let fourGel : ℝ → ℝ := fun t ↦
      if t ∈ Icc 20 21 ∨ t ∈ Icc 46 47 ∨ t ∈ Icc 71 72 ∨ t ∈ Icc 97 98 then 836 else 0
    let S : Finset (ℝ → ℝ) := Finset.cons 0 {fourGel}
      (fun h ↦ absurd (congrFun (Finset.mem_singleton.mp h) 20) (by norm_num [fourGel]))
    ∃ s_star ∈ S,
      ∃ f_star ∈ admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
          kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
          kipchogeMaxForce kipchogeHorizon glyc s_star,
        0 < runnerDistance kipchogeTau 0 kipchogeHorizon f_star ∧
        (∀ s ∈ S, ∀ f ∈ admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
            kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
            kipchogeMaxForce kipchogeHorizon glyc s,
          runnerDistance kipchogeTau 0 kipchogeHorizon f ≤
            runnerDistance kipchogeTau 0 kipchogeHorizon f_star) := by
  intro glyc fourGel S
  have hT : 0 ≤ kipchogeHorizon := by norm_num [kipchogeHorizon_def]
  have hτ : 0 < kipchogeTau := by norm_num [kipchogeTau_def]
  have hcont : Continuous glyc := by
    dsimp [glyc]; rw [glycGood_def]; exact continuous_glycVLa zero_lt_one kipchogeVVO2Max
  have h4_int : IntegrableOn fourGel (Icc 0 kipchogeHorizon) := by
    have hm_set : MeasurableSet
        (Icc (20 : ℝ) 21 ∪ Icc 46 47 ∪ Icc 71 72 ∪ Icc 97 98) :=
      ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union measurableSet_Icc
    have h4_eq : fourGel =
        fun t ↦ if t ∈ (Icc (20 : ℝ) 21 ∪ Icc 46 47 ∪ Icc 71 72 ∪ Icc 97 98)
          then 836 else 0 := by ext t; simp [fourGel, or_assoc]
    have hm : AEStronglyMeasurable fourGel (volume.restrict (Icc 0 kipchogeHorizon)) := by
      rw [h4_eq]
      exact (Measurable.ite hm_set measurable_const measurable_const).aestronglyMeasurable
    refine ((continuousOn_const (c := (836 : ℝ))).integrableOn_Icc).mono' hm
      (Eventually.of_forall fun t ↦ ?_)
    dsimp [fourGel]; split_ifs <;> norm_num
  have h4_nn : ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ fourGel r :=
    Eventually.of_forall fun r ↦ by dsimp [fourGel]; split_ifs <;> norm_num
  have hS_int : ∀ s ∈ S, IntegrableOn s (Icc 0 kipchogeHorizon) := by
    intro s hs; simp only [S, Finset.mem_cons, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact integrableOn_zero
    · exact h4_int
  have hS_nn : ∀ s ∈ S, ∀ᵐ r ∂volume.restrict (Icc 0 kipchogeHorizon), 0 ≤ s r := by
    intro s hs; simp only [S, Finset.mem_cons, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · exact h4_nn
  obtain ⟨s_star, hs_star, f_star, hf_star, hmax⟩ := exists_optimal_runner_strategy_and_force
    (τ := kipchogeTau) (a := kipchogeUnitConv) (c₃ := kipchogeMassConv)
    (c₄ := kipchogeUptakeRate) (d := kipchogeLossRate) (V₀ := 0)
    (E_G0 := kipchogeInitGlycogen) (E_F0 := kipchogeInitFat) (N₀ := 0)
    (f_max := kipchogeMaxForce) (T := kipchogeHorizon) (glyc := glyc) (S := S)
    ⟨0, Finset.mem_cons_self _ _⟩ hT hτ (by norm_num [kipchogeMaxForce_def])
    (by norm_num [kipchogeMassConv_def]) (by norm_num [kipchogeUptakeRate_def])
    le_rfl (by norm_num [kipchogeInitGlycogen_def]) (by norm_num [kipchogeInitFat_def])
    le_rfl hcont hS_int hS_nn
  have h200 := kipchoge_const_force_admissible
  have h200_mem : (fun _ : ℝ ↦ (200 : ℝ)) ∈
      admissibleRunnerForces kipchogeTau kipchogeUnitConv kipchogeMassConv
        kipchogeUptakeRate kipchogeLossRate 0 kipchogeInitGlycogen kipchogeInitFat 0
        kipchogeMaxForce kipchogeHorizon glyc 0 := by
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) kipchogeHorizon)) := ⟨by simp⟩
    refine ⟨MemLp.of_bound aestronglyMeasurable_const 200
        (Eventually.of_forall fun _ ↦ by norm_num),
      Eventually.of_forall fun _ ↦ ⟨by norm_num, by norm_num [kipchogeMaxForce_def]⟩,
      fun t ht ↦ (h200.2.2.2 t ht).le, fun t ht ↦ (h200.2.2.1 t ht).le⟩
  have h200_pos : 0 < runnerDistance kipchogeTau 0 kipchogeHorizon (fun _ ↦ 200) := by
    rw [runnerDistance_apply]
    set V200 := runnerVelocity kipchogeTau 0 (fun _ ↦ 200)
    have hV_cont : ContinuousOn V200 (Icc 0 kipchogeHorizon) :=
      continuousOn_runnerVelocity (V₀ := 0) hT hτ
        (continuousOn_const (c := (200 : ℝ))).integrableOn_Icc
    have hV_ii : IntervalIntegrable V200 volume 0 kipchogeHorizon :=
      hV_cont.intervalIntegrable_of_Icc (μ := volume) hT
    have hV_ii1 : IntervalIntegrable V200 volume 0 1 :=
      hV_ii.mono_set (uIcc_subset_uIcc_left (by norm_num [kipchogeHorizon_def]))
    have hV_ii2 : IntervalIntegrable V200 volume 1 kipchogeHorizon :=
      hV_ii.mono_set (uIcc_subset_uIcc_right (by norm_num [kipchogeHorizon_def]))
    have hV_01 : 0 ≤ ∫ r in (0 : ℝ)..1, V200 r :=
      intervalIntegral.integral_nonneg (by norm_num) fun r hr ↦
        runnerVelocity_nonneg (τ := kipchogeTau) (T := kipchogeHorizon) le_rfl
          (Eventually.of_forall fun _ ↦ by norm_num) r
          ⟨hr.1, hr.2.trans (by norm_num [kipchogeHorizon_def])⟩
    have hexp_n1 : Real.exp (-1) ≤ 1 / 2 := by
      have h2 : (1 / 2 : ℝ)⁻¹ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) h2
    have hV_12 : (kipchogeHorizon - 1) * 1 ≤ ∫ r in (1 : ℝ)..kipchogeHorizon, V200 r := by
      have hmono : (∫ _ in (1 : ℝ)..kipchogeHorizon, (1 : ℝ)) ≤
          ∫ r in (1 : ℝ)..kipchogeHorizon, V200 r :=
        intervalIntegral.integral_mono_on (by norm_num [kipchogeHorizon_def])
          intervalIntegrable_const hV_ii2 fun r hr ↦ by
            have hVc : V200 r = 200 * (1 / 60) * (1 - Real.exp (-r / (1 / 60))) := by
              simpa only [V200, kipchogeTau_def] using
                runnerVelocity_const_zero_init (by norm_num : (1 / 60 : ℝ) ≠ 0) 200 r
            have hexp_r : Real.exp (-r / (1 / 60)) ≤ 1 / 2 := by
              have hle : -r / (1 / 60) ≤ -1 := by linarith [hr.1]
              exact (Real.exp_le_exp.mpr hle).trans hexp_n1
            linarith
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hV_ii1 hV_ii2
    rw [kipchogeHorizon_def] at hsplit hV_12 ⊢
    linarith
  have h0_mem : (0 : ℝ → ℝ) ∈ S := Finset.mem_cons_self _ _
  exact ⟨s_star, hs_star, f_star, hf_star, lt_of_lt_of_le h200_pos (hmax 0 h0_mem _ h200_mem), hmax⟩

end Section42Estimate

end Papers.arxiv_2208_10927
