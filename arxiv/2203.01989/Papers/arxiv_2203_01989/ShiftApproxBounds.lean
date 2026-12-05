module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.ApproxBounds

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Shifted-Difference `L^p` Approximation Bounds and Function-Space Identifications

This module establishes the universal `L^p(T2)` shifted-difference approximation error bound for
double even-type delayed arithmetic means, continuity and `L^p` membership of the double Fourier
means and approximation errors, the `H_p^{(v, v)}` approximation error bound, and the exact
identification between the classical Hölder class `H_{(α, β)}` and the generalized Hölder space
`H_∞^{(t^α, t^β)}`.

## Main declarations

* `evenShiftApproxConst`, `evenShiftApproxConst_def`, `evenShiftApproxConst_pos`: universal
  positive constant `(2304 / π ^ 2) * evenSegConst ^ 2` independent of `a, b, m, n, f`.
* `lpNorm2D_shiftDiff2D_evenApproxErr_le`: `L^p(T2)` bound for
  `shiftDiff2D z₁ z₂ (evenApproxErr f m (2 * a) n (2 * b))`.
* `continuous_periodicLift2D`, `continuous_doubleFourierPartialSum`,
  `continuous_doubleFourierCesaroMean`, `continuous_doubleFourierDelayedMean`,
  `continuous_evenApproxErr`, `continuous_approxErr`: continuity of periodic lifts, Fourier sums,
  delayed means, and approximation errors.
* `memLp_doubleFourierDelayedMean`, `memLp_evenApproxErr`, `memLp_approxErr`: `L^p(T2)`
  membership of Fourier delayed means and approximation errors.
* `holderModulusSeminorm_evenApproxErr_le`, `memGeneralizedHolder_evenApproxErr`,
  `holderModulusNorm_evenApproxErr_le`: `H_p^{(v, v)}` error bounds (Theorem 2).
* `inHolderClass_iff_memGeneralizedHolder_top`, `holderClassNorm_eq_holderModulusNorm_top`:
  equivalence and exact norm equality between `H_{(α, β)}` and `H_∞^{(t^α, t^β)}`.

## Source correspondence

Corresponds to Section 4 (eqs. (14)–(23), `the01`, and Corollary 2, lines 639–1889) and Section 5
(Theorem 2, , lines 1938–1959) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Universal Shift-Difference Approximation Bound -/

/-- Universal positive constant `C = (2304 / π^2) * evenSegConst^2` in the `L^p`
shift-difference error bound for double even-type delayed arithmetic means. -/
def evenShiftApproxConst : ℝ := (2304 / Real.pi ^ 2) * evenSegConst ^ 2

theorem evenShiftApproxConst_def :
    evenShiftApproxConst = (2304 / Real.pi ^ 2) * evenSegConst ^ 2 := by rfl

theorem evenShiftApproxConst_pos : 0 < evenShiftApproxConst := by
  have hC := evenSegConst_pos
  have hpi := Real.pi_pos
  rw [evenShiftApproxConst_def]
  positivity

private lemma segRatioArg_nonneg {m : ℕ} (hm : 0 < m) (ω v : ModulusOfContinuity)
    (i : Fin 6) {t : ℝ} (ht : t ∈ Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    0 ≤ segRatioArg ω v (Real.pi / m) i t := by
  obtain ⟨hh_pos, _⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0] at ht
    simp only [segRatioArg_0]
    exact div_nonneg (ω.nonneg (hh_pos.trans ht.1).le) (v.nonneg (hh_pos.trans ht.1).le)
  · simp only [segRatioArg_1]
    exact div_nonneg (ω.nonneg hh_pos.le) (v.nonneg hh_pos.le)
  · simp only [fullSegA_2] at ht
    simp only [segRatioArg_2]
    exact div_nonneg (ω.nonneg (by linarith [ht.1, hh_pos]))
      (v.nonneg (by linarith [ht.1, hh_pos]))
  · simp only [fullSegA_3] at ht
    simp only [segRatioArg_3]
    exact div_nonneg (ω.nonneg (by linarith [ht.1, hh_pos]))
      (v.nonneg (by linarith [ht.1, hh_pos]))
  · simp only [fullSegA_4] at ht
    simp only [segRatioArg_4]
    exact div_nonneg (ω.nonneg (by linarith [ht.1, hh_pos]))
      (v.nonneg (by linarith [ht.1, hh_pos]))
  · simp only [segRatioArg_5]
    exact div_nonneg (ω.nonneg hh_pos.le) (v.nonneg hh_pos.le)

private lemma integrableOn_ratio_segMeasBound {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (i : Fin 6) {K : ℝ} (hK : 0 ≤ K) :
    IntegrableOn (fun t ↦ K * segRatioArg ω v (Real.pi / m) i t * segMeasBound m a i t)
      (Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) := by
  have hpi := Real.pi_pos
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  have hbdd : ∀ᵐ t ∂volume.restrict (Ioc (fullSegA h i) (fullSegB h i)),
      ‖K * segRatioArg ω v h i t‖ ≤ K * (ω (2 * Real.pi) / v (2 * Real.pi)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hr_nn : 0 ≤ segRatioArg ω v h i t := segRatioArg_nonneg hm ω v i ht
    have hr_le : segRatioArg ω v h i t ≤ ω (2 * Real.pi) / v (2 * Real.pi) := by
      have hs : (∀ s ∈ Ioc 0 (2 * Real.pi), ω s / v s ≤ ω (2 * Real.pi) / v (2 * Real.pi)) :=
        fun s hs ↦ hmono hs ⟨Real.two_pi_pos, le_rfl⟩ hs.2
      rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [fullSegA_0, fullSegB_0] at ht
        simp only [segRatioArg_0]
        exact hs t ⟨hh_pos.trans ht.1, by linarith [ht.2]⟩
      · simp only [segRatioArg_1]
        exact hs h ⟨hh_pos, by linarith⟩
      · simp only [fullSegA_2, fullSegB_2] at ht
        simp only [segRatioArg_2]
        exact hs (t + h) ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
      · simp only [fullSegA_3, fullSegB_3] at ht
        simp only [segRatioArg_3]
        exact hs (t + h) ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
      · simp only [fullSegA_4, fullSegB_4] at ht
        simp only [segRatioArg_4]
        exact hs (t + h) ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
      · simp only [segRatioArg_5]
        exact hs h ⟨hh_pos, by linarith⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hr_nn)]
    exact mul_le_mul_of_nonneg_left hr_le hK
  have hmeas : AEStronglyMeasurable (fun t ↦ K * segRatioArg ω v h i t)
      (volume.restrict (Ioc (fullSegA h i) (fullSegB h i))) := by
    have hcont_ratio : ContinuousOn (fun t ↦ ω t / v t) (Icc h (2 * Real.pi)) := by
      refine (ω.continuousOn.mono fun t (ht : t ∈ Icc h (2 * Real.pi)) ↦
          hh_pos.le.trans ht.1).div
        (v.continuousOn.mono fun t (ht : t ∈ Icc h (2 * Real.pi)) ↦
          hh_pos.le.trans ht.1) fun t ht ↦ ?_
      exact (v.pos_of_pos (lt_of_lt_of_le hh_pos ht.1)).ne'
    rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [fullSegA_0, fullSegB_0, segRatioArg_0]
      exact (continuousOn_const.mul
        (hcont_ratio.mono fun t (ht : t ∈ Icc h Real.pi) ↦ ⟨ht.1, by linarith [ht.2]⟩)
        ).aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · simp only [segRatioArg_1]; exact aestronglyMeasurable_const
    · simp only [fullSegA_2, fullSegB_2, segRatioArg_2]
      exact (continuousOn_const.mul
        (hcont_ratio.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1, hh_pos],
            by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · simp only [fullSegA_3, fullSegB_3, segRatioArg_3]
      exact (continuousOn_const.mul
        (hcont_ratio.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1, hh_pos],
            by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · simp only [fullSegA_4, fullSegB_4, segRatioArg_4]
      exact (continuousOn_const.mul
        (hcont_ratio.comp (continuous_id.add continuous_const).continuousOn
          fun t ht ↦ ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1, hh_pos],
            by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · simp only [segRatioArg_5]; exact aestronglyMeasurable_const
  exact (segMeasBound_integrableOn hm ha i).bdd_mul hmeas hbdd

/-- Universal `L^p(T2)` shift-difference bound for double even-type delayed arithmetic means:
`‖Δ_{(z₁, z₂)} D_{m, 2am; n, 2bn}(f)‖_p` is bounded by
`C * A(f; ω, ω) * (v |z₁| + v |z₂|) * (ω(π/m)/v(π/m) + ω(π/n)/v(π/n))` with
`C = evenShiftApproxConst` independent of `a, b, m, n, z₁, z₂, f`. -/
theorem lpNorm2D_shiftDiff2D_evenApproxErr_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b)
    (z₁ z₂ : ℝ) :
    lpNorm2D (shiftDiff2D z₁ z₂ (evenApproxErr f m (2 * a) n (2 * b))) p ≤
      evenShiftApproxConst * holderModulusSeminorm f p ω ω *
        (v |z₁| + v |z₂|) *
        (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  have hpi := Real.pi_pos
  have hfLp := (memGeneralizedHolder_def _ _ _ _).mp hf |>.1
  have hfInt : Integrable f haarT2 := hfLp.integrable hp
  set h₁ := Real.pi / m
  set h₂ := Real.pi / n
  set A := holderModulusSeminorm f p ω ω
  have hA : 0 ≤ A := holderModulusSeminorm_nonneg f p ω ω
  have hvz_nn : 0 ≤ v |z₁| + v |z₂| :=
    add_nonneg (v.nonneg (abs_nonneg z₁)) (v.nonneg (abs_nonneg z₂))
  obtain ⟨hh₁_pos, hh₁_le⟩ := seg_step_facts hm
  obtain ⟨hh₂_pos, hh₂_le⟩ := seg_step_facts hn
  have h2a : 0 < 2 * a := by omega
  have h2b : 0 < 2 * b := by omega
  let G : T2 → ℝ → ℝ → ℝ := fun z' s₁ s₂ ↦ HShiftDiff f z' z₁ z₂ s₁ s₂
  let piece (i j : Fin 6) (z : T2) : ℝ :=
    ∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
      ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
        segComb2D h₁ h₂ G i j z t₁ t₂ *
          measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂
  have h_ae_eq : shiftDiff2D z₁ z₂ (evenApproxErr f m (2 * a) n (2 * b)) =ᵐ[haarT2]
      fun z ↦ (4 / ((m : ℝ) * n * Real.pi ^ 2)) * ∑ i : Fin 6, ∑ j : Fin 6, piece i j z := by
    filter_upwards [ae_integrable_HShiftDiff_box hfInt z₁ z₂] with z hz
    rw [shiftDiff2D_evenApproxErr_eq_integral hfInt hm hn h2a h2b z₁ z₂ z]
    simp_rw [evenDelayedKernel_eq_K1D m a n b]
    rw [double_kernel_integral_eq hm ha hn hb hz]
    have hseg : ∀ (i j : Fin 6) (t₁ t₂ : ℝ),
        fullSegOp (Real.pi / m)
          (fun s₁ ↦
            fullSegOp (Real.pi / n) (fun s₂ ↦ HShiftDiff f z z₁ z₂ s₁ s₂) j t₂) i t₁ =
        segComb2D h₁ h₂ G i j z t₁ t₂ :=
      fun i j t₁ t₂ ↦ (segComb2D_def h₁ h₂ G i j z t₁ t₂).symm
    simp_rw [hseg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have ha₁b₁ : fullSegA h₁ i ≤ fullSegB h₁ i := fullSegA_le_fullSegB hm i
    have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
    dsimp only [h₁, h₂, piece, G]
    rw [intervalIntegral.integral_of_le ha₁b₁, intervalIntegral.integral_of_le ha₁b₁]
    refine integral_congr_ae ?_
    filter_upwards [fullSegW_ae_eq_measSegW hm ha i] with t₁ ht₁
    rw [intervalIntegral.integral_of_le ha₂b₂, intervalIntegral.integral_of_le ha₂b₂]
    refine integral_congr_ae ?_
    filter_upwards [fullSegW_ae_eq_measSegW hn hb j] with t₂ ht₂
    rw [ht₁, ht₂]
  have h_ptwise (i j : Fin 6) {t₁ t₂ : ℝ}
      (ht₁ : t₁ ∈ Ioo (fullSegA h₁ i) (fullSegB h₁ i))
      (ht₂ : t₂ ∈ Ioo (fullSegA h₂ j) (fullSegB h₂ j)) :
      lpNorm2D (fun z ↦ segComb2D h₁ h₂ G i j z t₁ t₂) p ≤
        16 * A * (v |z₁| + v |z₂|) *
          (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂) := by
    have hr₁_nn : 0 ≤ segRatioArg ω v h₁ i t₁ :=
      segRatioArg_nonneg hm ω v i ⟨ht₁.1, ht₁.2.le⟩
    have hr₂_nn : 0 ≤ segRatioArg ω v h₂ j t₂ :=
      segRatioArg_nonneg hn ω v j ⟨ht₂.1, ht₂.2.le⟩
    by_cases hi1 : i = 1
    · subst hi1
      by_cases hj1 : j = 1
      · subst hj1
        have heq : (fun z ↦ segComb2D h₁ h₂ G 1 1 z t₁ t₂) =
            fun z ↦ HShiftDiff f z z₁ z₂ t₁ t₂ - HShiftDiff f z z₁ z₂ (t₁ + h₁) t₂ -
              HShiftDiff f z z₁ z₂ t₁ (t₂ + h₂) + HShiftDiff f z z₁ z₂ (t₁ + h₁) (t₂ + h₂) := by
          ext z; simp only [segComb2D_def, fullSegOp_1, G]; ring
        rw [heq]
        simpa only [segRatioArg_1] using
          le2_iv_mixed hmono hp hf hh₁_pos hh₁_le hh₂_pos hh₂_le t₁ t₂ z₁ z₂
      · have heq : (fun z ↦ segComb2D h₁ h₂ G 1 j z t₁ t₂) =
            fun z ↦ HShiftDiff f z z₁ z₂ t₁ (segArg h₂ j t₂) -
              HShiftDiff f z z₁ z₂ (t₁ + h₁) (segArg h₂ j t₂) := by
          rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hj1 | (ext z; simp [segComb2D_def, G])
        have h1 := le2_iv_sub_fst hmono hp hf hh₁_pos hh₁_le hh₂_pos hh₂_le
          t₁ (segArg h₂ j t₂) z₁ z₂
        have hrat₂ := ratio_h_le_segRatioArg hn hmono j ht₂
        rw [heq]
        have hstep : 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) ≤
            16 * A * (v |z₁| + v |z₂|) *
              (segRatioArg ω v h₁ 1 t₁ + segRatioArg ω v h₂ j t₂) := by
          simp only [segRatioArg_1]
          have hadd : ω h₁ / v h₁ + ω h₂ / v h₂ ≤
              ω h₁ / v h₁ + segRatioArg ω v h₂ j t₂ := add_le_add le_rfl hrat₂
          have hmul : 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) ≤
              8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + segRatioArg ω v h₂ j t₂) := by
            gcongr
          have h_nn : 0 ≤ A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + segRatioArg ω v h₂ j t₂) :=
            mul_nonneg (mul_nonneg hA hvz_nn)
              (add_nonneg (div_nonneg (ω.nonneg hh₁_pos.le) (v.nonneg hh₁_pos.le)) hr₂_nn)
          linarith
        exact h1.trans hstep
    · by_cases hj1 : j = 1
      · subst hj1
        have heq : (fun z ↦ segComb2D h₁ h₂ G i 1 z t₁ t₂) =
            fun z ↦ HShiftDiff f z z₁ z₂ (segArg h₁ i t₁) t₂ -
              HShiftDiff f z z₁ z₂ (segArg h₁ i t₁) (t₂ + h₂) := by
          rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hi1 | (ext z; simp [segComb2D_def, G])
        have h1 := le2_iv_sub_snd hmono hp hf hh₁_pos hh₁_le hh₂_pos hh₂_le
          (segArg h₁ i t₁) t₂ z₁ z₂
        have hrat₁ := ratio_h_le_segRatioArg hm hmono i ht₁
        rw [heq]
        have hstep : 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) ≤
            16 * A * (v |z₁| + v |z₂|) *
              (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ 1 t₂) := by
          simp only [segRatioArg_1]
          have hadd : ω h₁ / v h₁ + ω h₂ / v h₂ ≤
              segRatioArg ω v h₁ i t₁ + ω h₂ / v h₂ := add_le_add hrat₁ le_rfl
          have hmul : 8 * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) ≤
              8 * A * (v |z₁| + v |z₂|) * (segRatioArg ω v h₁ i t₁ + ω h₂ / v h₂) := by
            gcongr
          have h_nn : 0 ≤ A * (v |z₁| + v |z₂|) * (segRatioArg ω v h₁ i t₁ + ω h₂ / v h₂) :=
            mul_nonneg (mul_nonneg hA hvz_nn)
              (add_nonneg hr₁_nn (div_nonneg (ω.nonneg hh₂_pos.le) (v.nonneg hh₂_pos.le)))
          linarith
        exact h1.trans hstep
      · have heq : (fun z ↦ segComb2D h₁ h₂ G i j z t₁ t₂) =
            fun z ↦ HShiftDiff f z z₁ z₂ (segArg h₁ i t₁) (segArg h₂ j t₂) := by
          rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases fin6_eq_num (i := j) with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hi1 | exact absurd rfl hj1 | (ext z; simp [segComb2D_def, G])
        have hs₁ := segArg_mem_Ioc hm i ht₁
        have hs₂ := segArg_mem_Ioc hn j ht₂
        have h1 := le2_iii hmono hp hf hs₁.1 hs₁.2 hs₂.1 hs₂.2 z₁ z₂
        have hrat₁ := ratio_segArg_le_segRatioArg hm hmono i ht₁
        have hrat₂ := ratio_segArg_le_segRatioArg hn hmono j ht₂
        rw [heq]
        have hstep : 4 * A * (v |z₁| + v |z₂|) *
              (ω (segArg h₁ i t₁) / v (segArg h₁ i t₁) +
                ω (segArg h₂ j t₂) / v (segArg h₂ j t₂)) ≤
            16 * A * (v |z₁| + v |z₂|) *
              (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂) := by
          have hadd : ω (segArg h₁ i t₁) / v (segArg h₁ i t₁) +
              ω (segArg h₂ j t₂) / v (segArg h₂ j t₂) ≤
              segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂ := add_le_add hrat₁ hrat₂
          have hmul : 4 * A * (v |z₁| + v |z₂|) *
                (ω (segArg h₁ i t₁) / v (segArg h₁ i t₁) +
                  ω (segArg h₂ j t₂) / v (segArg h₂ j t₂)) ≤
              4 * A * (v |z₁| + v |z₂|) *
                (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂) := by
            gcongr
          have h_nn : 0 ≤ A * (v |z₁| + v |z₂|) *
              (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂) :=
            mul_nonneg (mul_nonneg hA hvz_nn) (add_nonneg hr₁_nn hr₂_nn)
          linarith
        exact h1.trans hstep
  have hC_pos := evenSegConst_pos
  set K := 16 * A * (v |z₁| + v |z₂|)
  have hK_nn : 0 ≤ K := by positivity
  have h_piece_bound_mem (i j : Fin 6) :
      MemLp (piece i j) p haarT2 ∧
      lpNorm2D (piece i j) p ≤
        16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
          (ω h₁ / v h₁ + ω h₂ / v h₂) := by
    have ha₁b₁ : fullSegA h₁ i ≤ fullSegB h₁ i := fullSegA_le_fullSegB hm i
    have ha₂b₂ : fullSegA h₂ j ≤ fullSegB h₂ j := fullSegA_le_fullSegB hn j
    let g : T2 → ℝ → ℝ → ℝ := fun z t₁ t₂ ↦
      segComb2D h₁ h₂ G i j z t₁ t₂ *
        measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂
    let hdom : ℝ → ℝ → ℝ := fun t₁ t₂ ↦
      (K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) * segMeasBound n b j t₂ +
      segMeasBound m a i t₁ * (K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂)
    have hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
        (haarT2.prod volume) := by
      have h1 := segComb2D_aemeas (G := G)
        (aemeas_HShiftDiff hfLp.aestronglyMeasurable z₁ z₂) h₁ h₂ i j
      have h2 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ measSegW (a := a) hm i q.2.1)
          (haarT2.prod volume) :=
        ((measurable_measSegW (a := a) hm i).comp
          (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ measSegW (a := b) hn j q.2.2)
          (haarT2.prod volume) :=
        ((measurable_measSegW (a := b) hn j).comp
          (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    have hg_memLp : ∀ t₁ t₂ : ℝ, MemLp (fun z ↦ g z t₁ t₂) p haarT2 := by
      intro t₁ t₂
      have h1 := segComb2D_memLp (fun s₁ s₂ ↦ memLp_HShiftDiff hfLp z₁ z₂ s₁ s₂) h₁ h₂ i j t₁ t₂
      have heq : (fun z ↦ g z t₁ t₂) =
          (measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂) •
            fun z ↦ segComb2D h₁ h₂ G i j z t₁ t₂ := by
        ext z; simp only [g, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact h1.const_smul _
    have hbound : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (fullSegA h₁ i) (fullSegB h₁ i) →
        t₂ ∈ Ioo (fullSegA h₂ j) (fullSegB h₂ j) →
        lpNorm2D (fun z ↦ g z t₁ t₂) p ≤ hdom t₁ t₂ := by
      intro t₁ t₂ ht₁ ht₂
      have heq : (fun z ↦ g z t₁ t₂) =
          fun z ↦ (measSegW (a := a) hm i t₁ * measSegW (a := b) hn j t₂) *
            segComb2D h₁ h₂ G i j z t₁ t₂ := by
        ext z; dsimp only [g]; ring
      rw [heq, lpNorm2D_const_mul, abs_mul]
      have hw₁ := abs_measSegW_le (a := a) hm i t₁
      have hw₂ := abs_measSegW_le (a := b) hn j t₂
      have hcomb := h_ptwise i j ht₁ ht₂
      have hw_nn : 0 ≤ |measSegW (a := a) hm i t₁| * |measSegW (a := b) hn j t₂| := by positivity
      have hb₁_nn : 0 ≤ segMeasBound m a i t₁ := segMeasBound_nonneg m a i t₁
      have hb₂_nn : 0 ≤ segMeasBound n b j t₂ := segMeasBound_nonneg n b j t₂
      calc
        |measSegW (a := a) hm i t₁| * |measSegW (a := b) hn j t₂| *
            lpNorm2D (fun z ↦ segComb2D h₁ h₂ G i j z t₁ t₂) p ≤
            (segMeasBound m a i t₁ * segMeasBound n b j t₂) *
              (K * (segRatioArg ω v h₁ i t₁ + segRatioArg ω v h₂ j t₂)) := by
          gcongr
          exact lpNorm2D_nonneg _ p
        _ = hdom t₁ t₂ := by dsimp only [hdom, K]; ring
    have hint_r₁ := integrableOn_ratio_segMeasBound hm ha hmono i hK_nn
    have hint_r₂ := integrableOn_ratio_segMeasBound hn hb hmono j hK_nn
    have hdom_int : IntegrableOn (fun q : ℝ × ℝ ↦ hdom q.1 q.2)
        (Ioc (fullSegA h₁ i) (fullSegB h₁ i) ×ˢ Ioc (fullSegA h₂ j) (fullSegB h₂ j)) := by
      have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [IntegrableOn, hvol2, ← Measure.prod_restrict]
      exact (hint_r₁.mul_prod (segMeasBound_integrableOn hn hb j)).add
        ((segMeasBound_integrableOn hm ha i).mul_prod hint_r₂)
    have hmem := memLp_rect ha₁b₁ ha₂b₂ hp hg_meas hg_memLp hbound hdom_int
    have hmink := minkowski_rect ha₁b₁ ha₂b₂ hp hg_meas hg_memLp hbound hdom_int
    have hdom_eval : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
          ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, hdom t₁ t₂) ≤
        K * evenSegConst ^ 2 * ((m : ℝ) * n) * (ω h₁ / v h₁ + ω h₂ / v h₂) := by
      have hinner_eval (t₁ : ℝ) :
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, hdom t₁ t₂) =
          (K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) *
            (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) +
          segMeasBound m a i t₁ *
            (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂) := by
        dsimp only [hdom]
        have h1 : IntervalIntegrable
            (fun t₂ ↦ (K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) *
              segMeasBound n b j t₂) volume (fullSegA h₂ j) (fullSegB h₂ j) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂b₂).mpr
            (segMeasBound_integrableOn hn hb j)).const_mul _
        have h2 : IntervalIntegrable
            (fun t₂ ↦ segMeasBound m a i t₁ *
              (K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂))
            volume (fullSegA h₂ j) (fullSegB h₂ j) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂b₂).mpr hint_r₂).const_mul _
        rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      simp_rw [hinner_eval]
      have houter1 : IntervalIntegrable
          (fun t₁ ↦ (K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) *
            ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂)
          volume (fullSegA h₁ i) (fullSegB h₁ i) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mpr hint_r₁).mul_const _
      have houter2 : IntervalIntegrable
          (fun t₁ ↦ segMeasBound m a i t₁ *
            ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂)
          volume (fullSegA h₁ i) (fullSegB h₁ i) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁b₁).mpr
          (segMeasBound_integrableOn hm ha i)).mul_const _
      rw [intervalIntegral.integral_add houter1 houter2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      have hI1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
            K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) ≤
          K * (evenSegConst * (m : ℝ) * (ω h₁ / v h₁)) := by
        have hpull : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
              K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) =
            K * ∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
              segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₁ _ ↦ by ring)
        rw [hpull]
        gcongr
        exact integral_ratio_segMeasBound_le hm ha hmono i
      have hI2 : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
            K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂) ≤
          K * (evenSegConst * (n : ℝ) * (ω h₂ / v h₂)) := by
        have hpull : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂) =
            K * ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
              segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ by ring)
        rw [hpull]
        gcongr
        exact integral_ratio_segMeasBound_le hn hb hmono j
      have hJ1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i, segMeasBound m a i t₁) ≤
          evenSegConst * (m : ℝ) := integral_segMeasBound_le hm ha i
      have hJ2 : (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) ≤
          evenSegConst * (n : ℝ) := integral_segMeasBound_le hn hb j
      have hJ2_nn : 0 ≤ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂ := by
        rw [intervalIntegral.integral_of_le ha₂b₂]
        exact setIntegral_nonneg measurableSet_Ioc fun t₂ _ ↦ segMeasBound_nonneg n b j t₂
      have hI2_nn : 0 ≤ ∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
          K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂ := by
        rw [intervalIntegral.integral_of_le ha₂b₂]
        refine setIntegral_nonneg measurableSet_Ioc fun t₂ ht₂ ↦ ?_
        exact mul_nonneg (mul_nonneg hK_nn (segRatioArg_nonneg hn ω v j ht₂))
          (segMeasBound_nonneg n b j t₂)
      have hr₁h_nn : 0 ≤ ω h₁ / v h₁ :=
        div_nonneg (ω.nonneg hh₁_pos.le) (v.nonneg hh₁_pos.le)
      have hr₂h_nn : 0 ≤ ω h₂ / v h₂ :=
        div_nonneg (ω.nonneg hh₂_pos.le) (v.nonneg hh₂_pos.le)
      have hprod1 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i,
            K * segRatioArg ω v h₁ i t₁ * segMeasBound m a i t₁) *
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j, segMeasBound n b j t₂) ≤
          (K * (evenSegConst * (m : ℝ) * (ω h₁ / v h₁))) * (evenSegConst * (n : ℝ)) :=
        mul_le_mul hI1 hJ2 hJ2_nn (by positivity)
      have hprod2 : (∫ t₁ in fullSegA h₁ i..fullSegB h₁ i, segMeasBound m a i t₁) *
          (∫ t₂ in fullSegA h₂ j..fullSegB h₂ j,
            K * segRatioArg ω v h₂ j t₂ * segMeasBound n b j t₂) ≤
          (evenSegConst * (m : ℝ)) * (K * (evenSegConst * (n : ℝ) * (ω h₂ / v h₂))) :=
        mul_le_mul hJ1 hI2 hI2_nn (by positivity)
      nlinarith
    exact ⟨hmem, hmink.trans hdom_eval⟩
  have h_piece_memLp (i j : Fin 6) : MemLp (piece i j) p haarT2 := (h_piece_bound_mem i j).1
  have h_piece_bound (i j : Fin 6) :
      lpNorm2D (piece i j) p ≤
        16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
          (ω h₁ / v h₁ + ω h₂ / v h₂) :=
    (h_piece_bound_mem i j).2
  have hcongr : lpNorm2D (shiftDiff2D z₁ z₂ (evenApproxErr f m (2 * a) n (2 * b))) p =
      lpNorm2D (fun z ↦ (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p := by
    rw [lpNorm2D_def, lpNorm2D_def, eLpNorm_congr_ae h_ae_eq]
  rw [hcongr, lpNorm2D_const_mul, abs_of_nonneg (by positivity)]
  have hsum_le : lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
      36 * (16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
        (ω h₁ / v h₁ + ω h₂ / v h₂)) := by
    calc
      lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
          ∑ i : Fin 6, ∑ j : Fin 6, lpNorm2D (piece i j) p :=
        lpNorm2D_sum_fin6_sq hp h_piece_memLp
      _ ≤ ∑ _ : Fin 6, ∑ _ : Fin 6,
            (16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
              (ω h₁ / v h₁ + ω h₂ / v h₂)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_piece_bound i j
      _ = 36 * (16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
            (ω h₁ / v h₁ + ω h₂ / v h₂)) := by
        simp [Finset.sum_const, Finset.card_univ]; ring
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        lpNorm2D (fun z ↦ ∑ i : Fin 6, ∑ j : Fin 6, piece i j z) p ≤
        (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
          (36 * (16 * A * (v |z₁| + v |z₂|) * evenSegConst ^ 2 * ((m : ℝ) * n) *
            (ω h₁ / v h₁ + ω h₂ / v h₂))) := by
      gcongr
    _ = evenShiftApproxConst * A * (v |z₁| + v |z₂|) * (ω h₁ / v h₁ + ω h₂ / v h₂) := by
      rw [evenShiftApproxConst_def]
      field_simp [hm0, hn0, hpi0]
      ring

/-! ### 2. Continuity, `MemLp`, and `H_p^{(v, v)}` Error Bound -/

/-- Lifting a continuous doubly `2π`-periodic function `f : ℝ → ℝ → ℝ` produces a continuous
function on `T2`. -/
theorem continuous_periodicLift2D {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hx : ∀ x y, f (x + 2 * Real.pi) y = f x y)
    (hy : ∀ x y, f x (y + 2 * Real.pi) = f x y) :
    Continuous (periodicLift2D f hx hy) := by
  have hq := (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (2 * Real.pi))).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
      (N := AddSubgroup.zmultiples (2 * Real.pi)))
  rw [← hq.continuous_comp_iff]
  have hcomp : periodicLift2D f hx hy ∘
      Prod.map QuotientAddGroup.mk QuotientAddGroup.mk =
      fun p : ℝ × ℝ ↦ f p.1 p.2 := by
    ext p
    have hmk : Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))
        (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) p = mkT2 p.1 p.2 :=
      (mkT2_def p.1 p.2).symm
    simp only [Function.comp_apply, hmk]
    exact periodicLift2D_mkT2 f hx hy p.1 p.2
  rw [hcomp]
  exact hf

/-- Every rectangular Fourier partial sum `doubleFourierPartialSum f m n` is continuous on `T2`. -/
theorem continuous_doubleFourierPartialSum (f : T2 → ℝ) (m n : ℕ) :
    Continuous (doubleFourierPartialSum f m n) := by
  have hq := (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (2 * Real.pi))).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
      (N := AddSubgroup.zmultiples (2 * Real.pi)))
  rw [← hq.continuous_comp_iff]
  have hcomp : doubleFourierPartialSum f m n ∘
      Prod.map QuotientAddGroup.mk QuotientAddGroup.mk =
      fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        fourierLambda k l * (
          fourierCoeffA f k l * Real.cos (k * p.1) * Real.cos (l * p.2) +
          fourierCoeffB f k l * Real.sin (k * p.1) * Real.cos (l * p.2) +
          fourierCoeffC f k l * Real.cos (k * p.1) * Real.sin (l * p.2) +
          fourierCoeffD f k l * Real.sin (k * p.1) * Real.sin (l * p.2)) := by
    ext p
    have hmk : Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))
        (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) p = mkT2 p.1 p.2 :=
      (mkT2_def p.1 p.2).symm
    simp only [Function.comp_apply, hmk]
    exact doubleFourierPartialSum_mkT2 f m n p.1 p.2
  rw [hcomp]
  refine continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
  fun_prop

/-- Every double Cesàro mean `doubleFourierCesaroMean f m n` is continuous on `T2`. -/
theorem continuous_doubleFourierCesaroMean (f : T2 → ℝ) (m n : ℤ) :
    Continuous (doubleFourierCesaroMean f m n) := by
  have heq : doubleFourierCesaroMean f m n =
      if 0 ≤ m ∧ 0 ≤ n then
        fun z ↦ (1 / (((m.toNat + 1 : ℕ) : ℝ) * ((n.toNat + 1 : ℕ) : ℝ))) *
          ∑ k ∈ Finset.range (m.toNat + 1), ∑ l ∈ Finset.range (n.toNat + 1),
            doubleFourierPartialSum f k l z
      else 0 := by
    ext z
    rw [doubleFourierCesaroMean_def, seqCesaroMean_def]
    split_ifs <;> rfl
  rw [heq]
  split_ifs
  · refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ ?_)
    intro l _
    exact continuous_doubleFourierPartialSum f k l
  · exact continuous_const

/-- Every double delayed arithmetic mean `doubleFourierDelayedMean f m k n l` is continuous
on `T2`. -/
theorem continuous_doubleFourierDelayedMean (f : T2 → ℝ) (m k n l : ℕ) :
    Continuous (doubleFourierDelayedMean f m k n l) := by
  have heq : doubleFourierDelayedMean f m k n l =
      fun z ↦
        (1 + (m : ℝ) / k) * (1 + (n : ℝ) / l) *
          doubleFourierCesaroMean f (m + k - 1) (n + l - 1) z -
        (1 + (m : ℝ) / k) * ((n : ℝ) / l) *
          doubleFourierCesaroMean f (m + k - 1) (n - 1) z -
        ((m : ℝ) / k) * (1 + (n : ℝ) / l) *
          doubleFourierCesaroMean f (m - 1) (n + l - 1) z +
        (((m : ℝ) * n) / ((k : ℝ) * l)) *
          doubleFourierCesaroMean f (m - 1) (n - 1) z := by
    ext z
    rw [doubleFourierDelayedMean_def, seqDelayedMean_def]
    simp only [doubleFourierCesaroMean_def]
  rw [heq]
  have h1 := continuous_doubleFourierCesaroMean f (m + k - 1) (n + l - 1)
  have h2 := continuous_doubleFourierCesaroMean f (m + k - 1) (n - 1)
  have h3 := continuous_doubleFourierCesaroMean f (m - 1) (n + l - 1)
  have h4 := continuous_doubleFourierCesaroMean f (m - 1) (n - 1)
  exact (((continuous_const.mul h1).sub (continuous_const.mul h2)).sub
    (continuous_const.mul h3)).add (continuous_const.mul h4)

/-- For continuous `f`, the even-type approximation error `evenApproxErr f m r n q` is
continuous on `T2`. -/
theorem continuous_evenApproxErr {f : T2 → ℝ} (hf : Continuous f) (m r n q : ℕ) :
    Continuous (evenApproxErr f m r n q) := by
  have heq : evenApproxErr f m r n q =
      fun z ↦ doubleFourierDelayedMean f m (r * m) n (q * n) z - f z := by
    ext z; exact evenApproxErr_def f m r n q z
  rw [heq]
  exact (continuous_doubleFourierDelayedMean f m (r * m) n (q * n)).sub hf

/-- For continuous `f`, the second-type approximation error `approxErr f m n` is continuous
on `T2`. -/
theorem continuous_approxErr {f : T2 → ℝ} (hf : Continuous f) (m n : ℕ) :
    Continuous (approxErr f m n) := by
  have heq : approxErr f m n =
      fun z ↦ doubleFourierDelayedMean f m (2 * m) n (2 * n) z - f z := by
    ext z; exact approxErr_def f m n z
  rw [heq]
  exact (continuous_doubleFourierDelayedMean f m (2 * m) n (2 * n)).sub hf

private lemma continuous_memLp {g : T2 → ℝ} (hg : Continuous g) (p : ℝ≥0∞) :
    MemLp g p haarT2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun z ↦ hC z (mem_univ z))

/-- Every double delayed arithmetic mean `doubleFourierDelayedMean f m k n l` belongs to
`L^p(T2)` for all `p : ℝ≥0∞`. -/
theorem memLp_doubleFourierDelayedMean (f : T2 → ℝ) (p : ℝ≥0∞) (m k n l : ℕ) :
    MemLp (doubleFourierDelayedMean f m k n l) p haarT2 :=
  continuous_memLp (continuous_doubleFourierDelayedMean f m k n l) p

/-- If `f ∈ L^p(T2)`, then `evenApproxErr f m r n q ∈ L^p(T2)`. -/
theorem memLp_evenApproxErr {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2) (m r n q : ℕ) :
    MemLp (evenApproxErr f m r n q) p haarT2 := by
  have heq : evenApproxErr f m r n q =
      fun z ↦ doubleFourierDelayedMean f m (r * m) n (q * n) z - f z := by
    ext z; exact evenApproxErr_def f m r n q z
  rw [heq]
  exact (memLp_doubleFourierDelayedMean f p m (r * m) n (q * n)).sub hf

/-- If `f ∈ L^p(T2)`, then `approxErr f m n ∈ L^p(T2)`. -/
theorem memLp_approxErr {f : T2 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p haarT2) (m n : ℕ) :
    MemLp (approxErr f m n) p haarT2 := by
  have heq : approxErr f m n =
      fun z ↦ doubleFourierDelayedMean f m (2 * m) n (2 * n) z - f z := by
    ext z; exact approxErr_def f m n z
  rw [heq]
  exact (memLp_doubleFourierDelayedMean f p m (2 * m) n (2 * n)).sub hf

private lemma mem_holderQuotientSet_evenApproxErr_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b)
    {r : ℝ} (hr : r ∈ holderQuotientSet (evenApproxErr f m (2 * a) n (2 * b)) p v v) :
    r ≤ evenShiftApproxConst * holderModulusSeminorm f p ω ω *
      (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  rw [holderQuotientSet_def] at hr
  rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  have hden : 0 < v |t₁| + v |t₂| :=
    add_pos (v.pos_of_pos (abs_pos.mpr ht₁)) (v.pos_of_pos (abs_pos.mpr ht₂))
  rw [div_le_iff₀ hden]
  have h1 := lpNorm2D_shiftDiff2D_evenApproxErr_le hmono hp hf hm ha hn hb t₁ t₂
  nlinarith [mul_le_mul_of_nonneg_right
    (le_rfl : evenShiftApproxConst * holderModulusSeminorm f p ω ω *
      (v |t₁| + v |t₂|) *
      (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) ≤ _)
    le_rfl]

/-- `H_p^{(v, v)}` seminorm bound for double even-type delayed arithmetic means. -/
theorem holderModulusSeminorm_evenApproxErr_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b) :
    holderModulusSeminorm (evenApproxErr f m (2 * a) n (2 * b)) p v v ≤
      evenShiftApproxConst * holderModulusSeminorm f p ω ω *
        (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  rw [holderModulusSeminorm_def]
  have hne : (holderQuotientSet (evenApproxErr f m (2 * a) n (2 * b)) p v v).Nonempty := by
    refine ⟨lpNorm2D (shiftDiff2D 1 1 (evenApproxErr f m (2 * a) n (2 * b))) p /
      (v |1| + v |1|), ?_⟩
    rw [holderQuotientSet_def]
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  refine csSup_le hne fun r hr ↦ ?_
  exact mem_holderQuotientSet_evenApproxErr_le hmono hp hf hm ha hn hb hr

/-- Double even-type delayed approximation error preserves `H_p^{(v, v)}` membership
whenever `t ↦ ω t / v t` is nondecreasing on `(0, 2π]`. -/
theorem memGeneralizedHolder_evenApproxErr {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b) :
    MemGeneralizedHolder (evenApproxErr f m (2 * a) n (2 * b)) p v v := by
  rw [memGeneralizedHolder_def]
  have hfLp := (memGeneralizedHolder_def _ _ _ _).mp hf |>.1
  refine ⟨memLp_evenApproxErr hfLp m (2 * a) n (2 * b), ?_⟩
  refine ⟨evenShiftApproxConst * holderModulusSeminorm f p ω ω *
    (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)), ?_⟩
  intro r hr
  exact mem_holderQuotientSet_evenApproxErr_le hmono hp hf hm ha hn hb hr

/-- `H_p^{(v, v)}` full norm error bound for double even-type delayed arithmetic means. -/
theorem holderModulusNorm_evenApproxErr_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m a n b : ℕ} (hm : 0 < m) (ha : 0 < a) (hn : 0 < n) (hb : 0 < b) :
    holderModulusNorm (evenApproxErr f m (2 * a) n (2 * b)) p v v ≤
      (evenApproxConst * v Real.pi + evenShiftApproxConst) *
        holderModulusSeminorm f p ω ω *
        (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  rw [holderModulusNorm_def]
  have h1 := lpNorm2D_evenApproxErr_le hp hf hm ha hn hb
  have h2 := holderModulusSeminorm_evenApproxErr_le hmono hp hf hm ha hn hb
  obtain ⟨hh₁_pos, hh₁_le⟩ := seg_step_facts hm
  obtain ⟨hh₂_pos, hh₂_le⟩ := seg_step_facts hn
  have hv₁_pos : 0 < v (Real.pi / m) := v.pos_of_pos hh₁_pos
  have hv₂_pos : 0 < v (Real.pi / n) := v.pos_of_pos hh₂_pos
  have hv₁_le : v (Real.pi / m) ≤ v Real.pi := v.le_of_le hh₁_pos.le hh₁_le
  have hv₂_le : v (Real.pi / n) ≤ v Real.pi := v.le_of_le hh₂_pos.le hh₂_le
  have hr₁_nn : 0 ≤ ω (Real.pi / m) / v (Real.pi / m) :=
    div_nonneg (ω.nonneg hh₁_pos.le) hv₁_pos.le
  have hr₂_nn : 0 ≤ ω (Real.pi / n) / v (Real.pi / n) :=
    div_nonneg (ω.nonneg hh₂_pos.le) hv₂_pos.le
  have hω₁ : ω (Real.pi / m) ≤ v Real.pi * (ω (Real.pi / m) / v (Real.pi / m)) := by
    calc
      ω (Real.pi / m) = v (Real.pi / m) * (ω (Real.pi / m) / v (Real.pi / m)) :=
        (mul_div_cancel₀ _ hv₁_pos.ne').symm
      _ ≤ v Real.pi * (ω (Real.pi / m) / v (Real.pi / m)) := by gcongr
  have hω₂ : ω (Real.pi / n) ≤ v Real.pi * (ω (Real.pi / n) / v (Real.pi / n)) := by
    calc
      ω (Real.pi / n) = v (Real.pi / n) * (ω (Real.pi / n) / v (Real.pi / n)) :=
        (mul_div_cancel₀ _ hv₂_pos.ne').symm
      _ ≤ v Real.pi * (ω (Real.pi / n) / v (Real.pi / n)) := by gcongr
  have hCA_nn : 0 ≤ evenApproxConst * holderModulusSeminorm f p ω ω :=
    mul_nonneg evenApproxConst_pos.le (holderModulusSeminorm_nonneg f p ω ω)
  have hsum : ω (Real.pi / m) + ω (Real.pi / n) ≤
      v Real.pi * (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
    linarith
  have h1' : lpNorm2D (evenApproxErr f m (2 * a) n (2 * b)) p ≤
      evenApproxConst * v Real.pi * holderModulusSeminorm f p ω ω *
        (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
    calc
      lpNorm2D (evenApproxErr f m (2 * a) n (2 * b)) p ≤
          evenApproxConst * holderModulusSeminorm f p ω ω *
            (ω (Real.pi / m) + ω (Real.pi / n)) := h1
      _ ≤ evenApproxConst * holderModulusSeminorm f p ω ω *
            (v Real.pi *
              (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n))) :=
        mul_le_mul_of_nonneg_left hsum hCA_nn
      _ = evenApproxConst * v Real.pi * holderModulusSeminorm f p ω ω *
            (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by ring
  linarith

/-! ### 3. Identification Between `H_{(α, β)}` and `H_∞^{(t^α, t^β)}` -/

private lemma continuous_shiftDiff2D {f : T2 → ℝ} (hf : Continuous f) (t₁ t₂ : ℝ) :
    Continuous (shiftDiff2D t₁ t₂ f) := by
  have heq : shiftDiff2D t₁ t₂ f = fun z ↦ f (z + mkT2 t₁ t₂) - f z := by
    ext z; exact shiftDiff2D_apply t₁ t₂ f z
  rw [heq]
  exact (hf.comp (continuous_id.add continuous_const)).sub hf

private lemma abs_le_lpNorm2D_top_of_continuous {g : T2 → ℝ} (hg : Continuous g) (z : T2) :
    |g z| ≤ lpNorm2D g ⊤ := by
  rw [lpNorm2D_top_eq_supNorm2D hg, supNorm2D_def]
  have hbdd : BddAbove ((fun z' : T2 ↦ |g z'|) '' univ) :=
    (isCompact_univ.image hg.abs).bddAbove
  exact le_csSup hbdd ⟨z, mem_univ z, rfl⟩

private lemma exists_abs_eq_lpNorm2D_top_of_continuous {g : T2 → ℝ} (hg : Continuous g) :
    ∃ z₀ : T2, |g z₀| = lpNorm2D g ⊤ := by
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.abs.continuousOn
  refine ⟨z₀, le_antisymm (abs_le_lpNorm2D_top_of_continuous hg z₀) ?_⟩
  rw [lpNorm2D_top_eq_supNorm2D hg, supNorm2D_def]
  refine csSup_le (univ_nonempty.image _) ?_
  rintro _ ⟨z, _, rfl⟩
  exact hz₀ (mem_univ z)

/-- A continuous function `f : T2 → ℝ` belongs to the classical Hölder class `H_{(α, β)}`
if and only if it belongs to the generalized Hölder space `H_∞^{(t^α, t^β)}`. -/
theorem inHolderClass_iff_memGeneralizedHolder_top {f : T2 → ℝ}
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf : Continuous f) :
    InHolderClass f α β ↔
      MemGeneralizedHolder f ⊤
        (ModulusOfContinuity.pow α hα0 hα1)
        (ModulusOfContinuity.pow β hβ0 hβ1) := by
  let ω₁ := ModulusOfContinuity.pow α hα0 hα1
  let ω₂ := ModulusOfContinuity.pow β hβ0 hβ1
  constructor
  · intro hIn
    rw [inHolderClass_def] at hIn
    rcases hIn with ⟨_, C, hC, hbound⟩
    rw [memGeneralizedHolder_def]
    refine ⟨continuous_memLp hf ⊤, C, ?_⟩
    rintro r hr
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    have hden : 0 < ω₁ |t₁| + ω₂ |t₂| :=
      add_pos (ω₁.pos_of_pos (abs_pos.mpr ht₁)) (ω₂.pos_of_pos (abs_pos.mpr ht₂))
    rw [div_le_iff₀ hden]
    obtain ⟨z₀, hz₀⟩ :=
      exists_abs_eq_lpNorm2D_top_of_continuous (continuous_shiftDiff2D hf t₁ t₂)
    rw [← hz₀]
    simpa only [ω₁, ω₂, ModulusOfContinuity.pow_apply] using hbound z₀ t₁ t₂
  · intro hMem
    rw [inHolderClass_def]
    refine ⟨hf, max 1 (holderModulusSeminorm f ⊤ ω₁ ω₂), by positivity, fun z t₁ t₂ ↦ ?_⟩
    have h1 := lpNorm2D_shiftDiff2D_le_of_mem_all le_top hMem t₁ t₂
    have h2 := abs_le_lpNorm2D_top_of_continuous (continuous_shiftDiff2D hf t₁ t₂) z
    have hpow : 0 ≤ |t₁| ^ α + |t₂| ^ β :=
      add_nonneg (Real.rpow_nonneg (abs_nonneg t₁) α) (Real.rpow_nonneg (abs_nonneg t₂) β)
    have hmax : holderModulusSeminorm f ⊤ ω₁ ω₂ ≤
        max 1 (holderModulusSeminorm f ⊤ ω₁ ω₂) := le_max_right _ _
    simp only [ModulusOfContinuity.pow_apply] at h1
    calc
      |shiftDiff2D t₁ t₂ f z| ≤ lpNorm2D (shiftDiff2D t₁ t₂ f) ⊤ := h2
      _ ≤ holderModulusSeminorm f ⊤ ω₁ ω₂ * (|t₁| ^ α + |t₂| ^ β) := h1
      _ ≤ max 1 (holderModulusSeminorm f ⊤ ω₁ ω₂) * (|t₁| ^ α + |t₂| ^ β) := by gcongr

/-- For continuous `f : T2 → ℝ`, the classical Hölder norm `‖f‖_{α, β}` equals the
generalized Hölder norm `‖f‖_∞^{(t^α, t^β)}`. -/
theorem holderClassNorm_eq_holderModulusNorm_top {f : T2 → ℝ}
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hf : Continuous f) :
    holderClassNorm f α β =
      holderModulusNorm f ⊤
        (ModulusOfContinuity.pow α hα0 hα1)
        (ModulusOfContinuity.pow β hβ0 hβ1) := by
  let ω₁ := ModulusOfContinuity.pow α hα0 hα1
  let ω₂ := ModulusOfContinuity.pow β hβ0 hβ1
  rw [holderClassNorm_def, holderModulusNorm_def, holderModulusSeminorm_def,
    lpNorm2D_top_eq_supNorm2D hf]
  congr 1
  let S₁ := holderClassQuotientSet f α β
  let S₂ := holderQuotientSet f ⊤ ω₁ ω₂
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro r hr
    dsimp only [S₂] at hr
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    obtain ⟨z₀, hz₀⟩ :=
      exists_abs_eq_lpNorm2D_top_of_continuous (continuous_shiftDiff2D hf t₁ t₂)
    dsimp only [S₁]
    rw [holderClassQuotientSet_def]
    refine ⟨z₀, t₁, t₂, ht₁, ht₂, ?_⟩
    simp only [ω₁, ω₂, ModulusOfContinuity.pow_apply, hz₀]
  have hS₁_le : ∀ r₁ ∈ S₁, ∃ r₂ ∈ S₂, r₁ ≤ r₂ := by
    intro r₁ hr₁
    dsimp only [S₁] at hr₁
    rw [holderClassQuotientSet_def] at hr₁
    rcases hr₁ with ⟨z, t₁, t₂, ht₁, ht₂, rfl⟩
    refine ⟨lpNorm2D (shiftDiff2D t₁ t₂ f) ⊤ / (ω₁ |t₁| + ω₂ |t₂|), ?_, ?_⟩
    · dsimp only [S₂]
      rw [holderQuotientSet_def]; exact ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    · have hden : 0 < |t₁| ^ α + |t₂| ^ β :=
        add_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht₁) α)
          (Real.rpow_pos_of_pos (abs_pos.mpr ht₂) β)
      simp only [ω₁, ω₂, ModulusOfContinuity.pow_apply]
      exact div_le_div_of_nonneg_right
        (abs_le_lpNorm2D_top_of_continuous (continuous_shiftDiff2D hf t₁ t₂) z) hden.le
  have hS₂_ne : S₂.Nonempty := by
    refine ⟨lpNorm2D (shiftDiff2D 1 1 f) ⊤ / (ω₁ |1| + ω₂ |1|), ?_⟩
    dsimp only [S₂]
    rw [holderQuotientSet_def]
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  have hS₁_ne : S₁.Nonempty := hS₂_ne.mono hS₂_sub
  by_cases hbdd : BddAbove S₂
  · have hbdd₁ : BddAbove S₁ := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M, fun r₁ hr₁ ↦ ?_⟩
      obtain ⟨r₂, hr₂, hr₁₂⟩ := hS₁_le r₁ hr₁
      exact hr₁₂.trans (hM hr₂)
    refine le_antisymm ?_ (csSup_le_csSup hbdd₁ hS₂_ne hS₂_sub)
    refine csSup_le hS₁_ne fun r₁ hr₁ ↦ ?_
    obtain ⟨r₂, hr₂, hr₁₂⟩ := hS₁_le r₁ hr₁
    exact hr₁₂.trans (le_csSup hbdd hr₂)
  · have hnbdd₁ : ¬BddAbove S₁ := fun h ↦ hbdd (h.mono hS₂_sub)
    rw [Real.sSup_of_not_bddAbove hnbdd₁, Real.sSup_of_not_bddAbove hbdd]

end Papers.arxiv_2203_01989
