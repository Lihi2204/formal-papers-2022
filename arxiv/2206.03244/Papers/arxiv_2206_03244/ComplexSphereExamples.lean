module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.RealLineExamples

/-!
# Example 4.7: Radial-Pull ALR-Maps for Arbitrary Nonempty Compacts in `ℂ`

This module constructs the planar ALR-map used in Example 4.7 of
Magdalena Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v1`):

1. **Left-apex ALR-map on the closed unit disc (`discLeftApexALR`)**:
   Conjugates a half-plane drift-repulsion map
   `w ↦ ⟨max 1 (w.re - 1 + |w.im|), 2 * |w.im| + max 0 (2 - w.re)⟩` via `z ↦ z⁻¹` and
   retraction onto `Metric.closedBall (1 / 2 : ℂ) (1 / 2)` (rescaled to `Metric.closedBall 0 1`),
   yielding `discLeftApexALR : C(ℂ, ℂ)` with `‖discLeftApexALR w‖ ≤ 1`, `fixedPoints = {-1}`,
   local repellor `-1`, and all orbits converging to `-1`.
2. **Rightmost-topmost apex (`apexOfCompacts`) and radial-pull ALR-map (`complexRadialPullALR`)**:
   For any `A : NonemptyCompacts ℂ`, `a₀ := apexOfCompacts A` maximizes `Re z` (and then `Im z`)
   on `A`, so the closed disc `Metric.closedBall (a₀ + 1 / 8) (1 / 8)` meets `A` solely at `a₀`.
   Blending `discLeftApexALR` on `Metric.closedBall (a₀ + 1 / 8) (1 / 8)` with a radial pull
   toward `c := a₀ + 1 / 8` outside yields `complexRadialPullALR A : C(ℂ, ℂ)` with
   `fixedPoints = A` and `IsALRMap`.

## Main declarations

- `Papers.arxiv_2206_03244.apexOfCompacts`,
  `Papers.arxiv_2206_03244.apexOfCompacts_mem`,
  `Papers.arxiv_2206_03244.apexOfCompacts_mem_closedBall_iff`,
  `Papers.arxiv_2206_03244.mem_of_norm_sub_apex_center_le`
- `Papers.arxiv_2206_03244.complexRadialPullALR`,
  `Papers.arxiv_2206_03244.fixedPoints_complexRadialPullALR`,
  `Papers.arxiv_2206_03244.isALRMap_complexRadialPullALR`

## Source correspondence

- `arXiv:2206.03244v1`, Section 4, Example 4.7:
  `apexOfCompacts`, `complexRadialPullALR`, `fixedPoints_complexRadialPullALR`,
  `isALRMap_complexRadialPullALR`.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

section ComplexRadialPull

private noncomputable def discHalfRetract (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + (min 1 ((1 / 2 : ℝ) / max (1 / 2 : ℝ) ‖z - (1 / 2 : ℂ)‖)) • (z - (1 / 2 : ℂ))

private lemma discHalfRetract_continuous : Continuous discHalfRetract := by
  have hden : ∀ z : ℂ, max (1 / 2 : ℝ) ‖z - (1 / 2 : ℂ)‖ ≠ 0 := fun z ↦
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)).ne'
  unfold discHalfRetract
  fun_prop (disch := assumption)

private lemma discHalfRetract_zero : discHalfRetract 0 = 0 := by
  dsimp only [discHalfRetract]
  norm_num

private lemma discHalfRetract_mem (z : ℂ) : ‖discHalfRetract z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  dsimp only [discHalfRetract]
  rw [add_sub_cancel_left, norm_smul]
  have hmax_pos : (0 : ℝ) < max (1 / 2) ‖z - (1 / 2 : ℂ)‖ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hmin_nn : 0 ≤ min 1 ((1 / 2 : ℝ) / max (1 / 2 : ℝ) ‖z - (1 / 2 : ℂ)‖) :=
    le_min zero_le_one (div_nonneg (by norm_num) hmax_pos.le)
  rw [Real.norm_of_nonneg hmin_nn]
  rcases le_or_gt ‖z - (1 / 2 : ℂ)‖ (1 / 2) with h1 | h1
  · calc min 1 ((1 / 2 : ℝ) / max (1 / 2) ‖z - (1 / 2 : ℂ)‖) * ‖z - (1 / 2 : ℂ)‖
        ≤ 1 * (1 / 2) := mul_le_mul (min_le_left 1 _) h1 (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  · have hmax : max (1 / 2 : ℝ) ‖z - (1 / 2 : ℂ)‖ = ‖z - (1 / 2 : ℂ)‖ := max_eq_right h1.le
    rw [hmax]
    calc min 1 ((1 / 2 : ℝ) / ‖z - (1 / 2 : ℂ)‖) * ‖z - (1 / 2 : ℂ)‖
        ≤ ((1 / 2 : ℝ) / ‖z - (1 / 2 : ℂ)‖) * ‖z - (1 / 2 : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (min_le_right 1 _) (norm_nonneg _)
      _ = 1 / 2 := div_mul_cancel₀ _ (by linarith)

private lemma discHalfRetract_eq_self {z : ℂ} (hz : ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2) :
    discHalfRetract z = z := by
  dsimp only [discHalfRetract]
  rw [max_eq_left hz]
  norm_num

private lemma re_inv_ge_one_of_norm_sub_half_le {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2) : 1 ≤ (z⁻¹).re := by
  have hsq : ‖z - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (z - 1 / 2)]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hns : Complex.normSq z ≤ z.re := by
    rw [Complex.normSq_apply]
    have hre : (z - (1 / 2 : ℂ)).re = z.re - 1 / 2 := by simp
    have him : (z - (1 / 2 : ℂ)).im = z.im := by simp
    rw [hre, him] at hsq
    nlinarith
  rw [Complex.inv_re]
  exact (one_le_div (Complex.normSq_pos.mpr hz0)).mpr hns

private lemma norm_inv_sub_half_le_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) :
    ‖w⁻¹ - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw; norm_num at hw
  have heq : w⁻¹ - (1 / 2 : ℂ) = (2 - w) / (2 * w) := by
    field_simp [hw0]
  have hsq : ‖2 - w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hre : (2 - w).re = 2 - w.re := by simp
    have him : (2 - w).im = -w.im := by simp
    rw [hre, him]
    nlinarith
  have hnorm_le : ‖2 - w‖ ≤ ‖w‖ := by nlinarith [norm_nonneg (2 - w), norm_nonneg w]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [heq, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  linarith

private noncomputable def hpStep (w : ℂ) : ℂ :=
  ⟨max 1 (w.re - 1 + |w.im|), 2 * |w.im| + max 0 (2 - w.re)⟩

private lemma hpStep_continuous : Continuous hpStep :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.max ((Complex.continuous_re.sub continuous_const).add
      (continuous_abs.comp Complex.continuous_im))).prodMk
      ((continuous_const.mul (continuous_abs.comp Complex.continuous_im)).add
        (continuous_const.max (continuous_const.sub Complex.continuous_re))))).congr
    fun _ ↦ Complex.ext rfl rfl

private lemma one_le_hpStep_re (w : ℂ) : 1 ≤ (hpStep w).re :=
  le_max_left 1 _

private lemma hpStep_ne_zero (w : ℂ) : hpStep w ≠ 0 := fun h ↦ by
  have h1 := one_le_hpStep_re w
  rw [h] at h1
  norm_num at h1

private lemma hpStep_im_nonneg (w : ℂ) : 0 ≤ (hpStep w).im :=
  add_nonneg (mul_nonneg (by norm_num) (abs_nonneg w.im)) (le_max_left 0 _)

private lemma hpStep_ne_self {w : ℂ} : hpStep w ≠ w := by
  intro heq
  have him : (hpStep w).im = w.im := congrArg Complex.im heq
  have hre : (hpStep w).re = w.re := congrArg Complex.re heq
  have hw_im_nn : 0 ≤ w.im := by rw [← him]; exact hpStep_im_nonneg w
  have him' : 2 * |w.im| + max 0 (2 - w.re) = w.im := him
  have hre' : max 1 (w.re - 1 + |w.im|) = w.re := hre
  rw [abs_of_nonneg hw_im_nn] at him' hre'
  have him0 : w.im = 0 := by linarith [le_max_left (0 : ℝ) (2 - w.re)]
  have h2_le : 2 ≤ w.re := by linarith [le_max_right (0 : ℝ) (2 - w.re)]
  rw [him0, add_zero, max_eq_right (by linarith)] at hre'
  linarith

private lemma hpStep_norm_ge {w : ℂ} (hw : 1 ≤ w.re) : ‖w‖ - 1 ≤ ‖hpStep w‖ := by
  have hw_le : ‖w‖ ≤ w.re + |w.im| := by
    have hsq : ‖w‖ ^ 2 ≤ (w.re + |w.im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_abs w.im, abs_nonneg w.im]
    nlinarith [norm_nonneg w, abs_nonneg w.im]
  have hre_ge : w.re - 1 + |w.im| ≤ (hpStep w).re := le_max_right 1 _
  have hre_le_norm : (hpStep w).re ≤ ‖hpStep w‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm (hpStep w))
  linarith

private lemma hpStep_iterate_inv_tendsto {w : ℂ} (hw : 1 ≤ w.re) :
    Tendsto (fun n ↦ (hpStep^[n] w)⁻¹) atTop (𝓝 0) := by
  let w_seq : ℕ → ℂ := fun n ↦ hpStep^[n] w
  have hw_re : ∀ n : ℕ, 1 ≤ (w_seq n).re := fun n ↦ by
    cases n with
    | zero => exact hw
    | succ n =>
      dsimp only [w_seq]
      rw [iterate_succ_apply']
      exact one_le_hpStep_re _
  have hex_im_ne : ∃ N : ℕ, (w_seq N).im ≠ 0 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ n : ℕ, 2 ≤ (w_seq n).re := fun n ↦ by
      have him := hall (n + 1)
      dsimp only [w_seq] at him
      rw [iterate_succ_apply'] at him
      change 2 * |(w_seq n).im| + max 0 (2 - (w_seq n).re) = 0 at him
      linarith [abs_nonneg (w_seq n).im, le_max_right (0 : ℝ) (2 - (w_seq n).re)]
    have hdec : ∀ n : ℕ, (w_seq n).re = w.re - (n : ℝ) := fun n ↦ by
      induction n with
      | zero => simp [w_seq]
      | succ n ih =>
        have hstep : w_seq (n + 1) = hpStep (w_seq n) := iterate_succ_apply' hpStep n w
        have himn : (w_seq n).im = 0 := hall n
        have h2n : 2 ≤ (w_seq n).re := hge2 n
        have hre_n : (hpStep (w_seq n)).re = (w_seq n).re - 1 := by
          dsimp only [hpStep]
          rw [himn, abs_zero, add_zero, max_eq_right (by linarith)]
        rw [hstep, hre_n, ih]
        push_cast
        ring
    obtain ⟨N, hN⟩ := exists_nat_gt w.re
    linarith [hge2 N, hdec N]
  obtain ⟨N, hN⟩ := hex_im_ne
  set c : ℝ := |(w_seq N).im|
  have hc_pos : 0 < c := abs_pos.mpr hN
  have him_exp : ∀ k : ℕ, (2 : ℝ) ^ k * c ≤ |(w_seq (N + k)).im| := fun k ↦ by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      have hstep : w_seq (N + (k + 1)) = hpStep (w_seq (N + k)) := by
        dsimp only [w_seq]; rw [← add_assoc, iterate_succ_apply']
      have him_ge : 2 * |(w_seq (N + k)).im| ≤ |(w_seq (N + (k + 1))).im| := by
        rw [hstep]
        exact (le_add_of_nonneg_right (le_max_left 0 _)).trans (le_abs_self _)
      rw [pow_succ']
      linarith
  have hnorm_tend : Tendsto (fun n ↦ ‖w_seq n‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat N]
    refine tendsto_atTop_mono (fun k ↦ ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hc_pos)
    rw [add_comm k N]
    exact (him_exp k).trans (Complex.abs_im_le_norm _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv]
  exact tendsto_inv_atTop_zero.comp hnorm_tend

private noncomputable def discHalfMap (z : ℂ) : ℂ :=
  if discHalfRetract z = 0 then 0 else (hpStep ((discHalfRetract z)⁻¹))⁻¹

private lemma discHalfMap_apply_ne {z : ℂ} (hz : discHalfRetract z ≠ 0) :
    discHalfMap z = (hpStep ((discHalfRetract z)⁻¹))⁻¹ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

private lemma discHalfMap_zero : discHalfMap 0 = 0 := by
  simp [discHalfMap, discHalfRetract_zero]

private lemma discHalfMap_mem (z : ℂ) : ‖discHalfMap z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  by_cases hz : discHalfRetract z = 0
  · simp [discHalfMap, hz]
  · rw [discHalfMap_apply_ne hz]
    exact norm_inv_sub_half_le_of_one_le_re (one_le_hpStep_re _)

private lemma discHalfMap_norm_le_two_mul {z : ℂ} (hz : ‖discHalfRetract z‖ ≤ 1 / 2) :
    ‖discHalfMap z‖ ≤ 2 * ‖discHalfRetract z‖ := by
  by_cases hr0 : discHalfRetract z = 0
  · simp [discHalfMap, hr0]
  · rw [discHalfMap_apply_ne hr0, norm_inv]
    have hr_pos : 0 < ‖discHalfRetract z‖ := norm_pos_iff.mpr hr0
    have hre1 : 1 ≤ ((discHalfRetract z)⁻¹).re :=
      re_inv_ge_one_of_norm_sub_half_le hr0 (discHalfRetract_mem z)
    have hinv_ge : 2 ≤ ‖(discHalfRetract z)⁻¹‖ := by
      rw [norm_inv, inv_eq_one_div, le_div_iff₀ hr_pos]
      linarith
    have hhp_ge : ‖(discHalfRetract z)⁻¹‖ / 2 ≤ ‖hpStep ((discHalfRetract z)⁻¹)‖ := by
      linarith [hpStep_norm_ge hre1]
    have hhp_pos : 0 < ‖hpStep ((discHalfRetract z)⁻¹)‖ :=
      norm_pos_iff.mpr (hpStep_ne_zero _)
    calc ‖hpStep ((discHalfRetract z)⁻¹)‖⁻¹
        ≤ (‖(discHalfRetract z)⁻¹‖ / 2)⁻¹ :=
          (inv_le_inv₀ hhp_pos (by linarith)).mpr hhp_ge
      _ = 2 * ‖discHalfRetract z‖ := by
          rw [inv_div, norm_inv, div_inv_eq_mul]

private lemma discHalfMap_continuous : Continuous discHalfMap := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hr0 : discHalfRetract z₀ = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hmap0 : discHalfMap z₀ = 0 := by simp [discHalfMap, hr0]
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp
      discHalfRetract_continuous.continuousAt (min (1 / 2) (ε / 2))
      (lt_min (by norm_num) (half_pos hε))
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hlt := hδ_spec hz
    rw [dist_eq_norm, hr0, sub_zero] at hlt
    rw [dist_eq_norm, hmap0, sub_zero]
    have h1 : ‖discHalfRetract z‖ ≤ 1 / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
    have h2 : ‖discHalfRetract z‖ < ε / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
    linarith [discHalfMap_norm_le_two_mul h1]
  · have hopen : IsOpen {z : ℂ | discHalfRetract z ≠ 0} :=
      isOpen_ne.preimage discHalfRetract_continuous
    have h_on : ContinuousOn (fun z : ℂ ↦ (hpStep ((discHalfRetract z)⁻¹))⁻¹)
        {z : ℂ | discHalfRetract z ≠ 0} := by
      refine ContinuousOn.inv₀ (hpStep_continuous.continuousOn.comp
        (ContinuousOn.inv₀ discHalfRetract_continuous.continuousOn fun _ hz ↦ hz)
        (Set.mapsTo_univ _ _)) fun _ _ ↦ hpStep_ne_zero _
    exact (h_on.continuousAt (hopen.mem_nhds hr0)).congr
      (Filter.eventually_of_mem (hopen.mem_nhds hr0) fun z hz ↦ (discHalfMap_apply_ne hz).symm)

private noncomputable def discLeftApexALR : C(ℂ, ℂ) where
  toFun w := -1 + (2 : ℝ) • discHalfMap ((1 / 2 : ℝ) • (w + 1))
  continuous_toFun := by
    exact continuous_const.add ((continuous_const : Continuous (fun _ : ℂ ↦ (2 : ℝ))).smul
      (discHalfMap_continuous.comp
        ((continuous_const : Continuous (fun _ : ℂ ↦ (1 / 2 : ℝ))).smul
          (continuous_id.add continuous_const))))

private lemma discLeftApexALR_norm_le (w : ℂ) : ‖discLeftApexALR w‖ ≤ 1 := by
  dsimp only [discLeftApexALR, ContinuousMap.coe_mk]
  set z := discHalfMap ((1 / 2 : ℝ) • (w + 1))
  have heq : -1 + (2 : ℝ) • z = (2 : ℝ) • (z - (1 / 2 : ℂ)) := by
    rw [smul_sub, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [discHalfMap_mem ((1 / 2 : ℝ) • (w + 1))]

private lemma discLeftApexALR_neg_one : discLeftApexALR (-1) = -1 := by
  dsimp only [discLeftApexALR, ContinuousMap.coe_mk]
  simp [discHalfMap_zero]

private lemma fixedPoints_discLeftApexALR :
    fixedPoints (⇑discLeftApexALR) = {-1} := by
  ext w
  simp only [mem_fixedPoints_iff, mem_singleton_iff]
  constructor
  · intro hw
    set z : ℂ := (1 / 2 : ℝ) • (w + 1)
    have hfz : discHalfMap z = z := by
      have h0 : -1 + (2 : ℝ) • discHalfMap z = w := hw
      have h1 : (2 : ℝ) • discHalfMap z = w + 1 := by
        rw [← h0, add_comm (-1 : ℂ), add_assoc, neg_add_cancel, add_zero]
      have h2 := congrArg ((1 / 2 : ℝ) • ·) h1
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h2
    have hz_ball : ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
      rw [← hfz]; exact discHalfMap_mem z
    have hret : discHalfRetract z = z := discHalfRetract_eq_self hz_ball
    by_cases hz0 : z = 0
    · have hw1 : w + 1 = 0 := smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) (by
        simpa [z] using hz0)
      exact eq_neg_of_add_eq_zero_left hw1
    · exfalso
      have hz_inv : z = (hpStep (z⁻¹))⁻¹ := by
        have hdm := discHalfMap_apply_ne (by rw [hret]; exact hz0)
        rwa [hret, hfz] at hdm
      have hhp : hpStep (z⁻¹) = z⁻¹ := by
        have h1 := congrArg Inv.inv hz_inv.symm
        rwa [inv_inv] at h1
      exact hpStep_ne_self hhp
  · rintro rfl; exact discLeftApexALR_neg_one

private lemma isLocalRepellor_discLeftApexALR :
    IsLocalRepellor (⇑discLeftApexALR) (-1) := by
  let z_seq : ℕ → ℂ := fun n ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)
  let u_seq : ℕ → ℂ := fun n ↦ -1 + (2 : ℝ) • z_seq n
  have hz_step : ∀ n : ℕ, discHalfMap (z_seq (n + 1)) = z_seq n := fun n ↦ by
    have hz_ne : z_seq (n + 1) ≠ 0 := by
      dsimp only [z_seq]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have hz_ball : ‖z_seq (n + 1) - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
      have hsub : z_seq (n + 1) - (1 / 2 : ℂ) =
          (((((n + 1 : ℕ) + 2 : ℝ)⁻¹ - 1 / 2 : ℝ) : ℝ) : ℂ) := by
        dsimp only [z_seq]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hle : (((n + 1 : ℕ) + 2 : ℝ)⁻¹) ≤ 1 / 2 :=
        (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by push_cast; linarith)
      constructor <;> linarith
    have hret : discHalfRetract (z_seq (n + 1)) = z_seq (n + 1) :=
      discHalfRetract_eq_self hz_ball
    rw [discHalfMap_apply_ne (by rw [hret]; exact hz_ne), hret]
    have hinv : (z_seq (n + 1))⁻¹ = (((n + 3 : ℝ) : ℂ)) := by
      dsimp only [z_seq]
      rw [← Complex.ofReal_inv, inv_inv]
      push_cast; ring_nf
    have hhp : hpStep (((n + 3 : ℝ) : ℂ)) = (((n + 2 : ℝ) : ℂ)) := by
      apply Complex.ext
      · change max 1 ((((n : ℝ) + 3) - 1 + |(0 : ℝ)|)) = (n : ℝ) + 2
        rw [abs_zero, add_zero, max_eq_right (by linarith)]
        ring
      · change 2 * |(0 : ℝ)| + max 0 (2 - ((n : ℝ) + 3)) = 0
        rw [abs_zero, mul_zero, zero_add, max_eq_left (by linarith)]
    rw [hinv, hhp]
    dsimp only [z_seq]
    rw [Complex.ofReal_inv]
  refine ⟨u_seq, discLeftApexALR_neg_one, ?_, ?_, ?_⟩
  · have hz_tend : Tendsto z_seq atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim := (Complex.continuous_ofReal.tendsto 0).comp hreal
      rw [Complex.ofReal_zero] at hlim
      exact hlim
    have hcont : Continuous (fun z : ℂ ↦ -1 + (2 : ℝ) • z) := by fun_prop
    have hlim := (hcont.tendsto 0).comp hz_tend
    have h0 : (-1 + (2 : ℝ) • (0 : ℂ)) = -1 := by simp
    rw [h0] at hlim
    exact hlim
  · rw [fixedPoints_discLeftApexALR, mem_singleton_iff]
    intro hfix
    have hre := congrArg Complex.re hfix
    dsimp only [u_seq, z_seq] at hre
    simp at hre
  · intro n
    dsimp only [discLeftApexALR, ContinuousMap.coe_mk, u_seq]
    have heq : (1 / 2 : ℝ) • (-1 + (2 : ℝ) • z_seq (n + 1) + 1) = z_seq (n + 1) := by
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [heq, hz_step n]

private lemma discLeftApexALR_iterate_tendsto (w : ℂ) :
    Tendsto (fun n ↦ (⇑discLeftApexALR)^[n] w) atTop (𝓝 (-1)) := by
  let z : ℂ := (1 / 2 : ℝ) • (w + 1)
  have hconj : ∀ n : ℕ, (⇑discLeftApexALR)^[n] w = -1 + (2 : ℝ) • (discHalfMap^[n] z) := fun n ↦ by
    induction n with
    | zero =>
      dsimp only [z]
      rw [iterate_zero, id_eq, iterate_zero, id_eq, smul_smul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      ring
    | succ n ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply']
      dsimp only [discLeftApexALR, ContinuousMap.coe_mk]
      have heq : (1 / 2 : ℝ) • (-1 + (2 : ℝ) • discHalfMap^[n] z + 1) = discHalfMap^[n] z := by
        rw [Complex.real_smul, Complex.real_smul]
        push_cast
        ring
      rw [heq]
  have hz_tend : Tendsto (fun n ↦ discHalfMap^[n] z) atTop (𝓝 0) := by
    by_cases hzero : ∃ N : ℕ, discHalfMap^[N] z = 0
    · obtain ⟨N, hN⟩ := hzero
      have hconst : ∀ n ≥ N, discHalfMap^[n] z = 0 := fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => simpa using hN
        | succ k ih =>
          rw [← add_assoc, iterate_succ_apply', ih (Nat.le_add_right N k), discHalfMap_zero]
      exact tendsto_atTop_of_eventually_const hconst
    · push Not at hzero
      have hz1_ball : ‖discHalfMap z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := discHalfMap_mem z
      have hz1_ne : discHalfMap z ≠ 0 := by simpa using hzero 1
      let w₁ : ℂ := (discHalfMap z)⁻¹
      have hw₁_re : 1 ≤ w₁.re := re_inv_ge_one_of_norm_sub_half_le hz1_ne hz1_ball
      have horb : ∀ k : ℕ, discHalfMap^[k + 1] z = (hpStep^[k] w₁)⁻¹ := fun k ↦ by
        induction k with
        | zero => simp [w₁]
        | succ k ih =>
          have hk_ne : discHalfMap^[k + 1] z ≠ 0 := hzero (k + 1)
          have hk_ball : ‖discHalfMap^[k + 1] z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
            rw [iterate_succ_apply']; exact discHalfMap_mem _
          have hret : discHalfRetract (discHalfMap^[k + 1] z) = discHalfMap^[k + 1] z :=
            discHalfRetract_eq_self hk_ball
          rw [iterate_succ_apply', discHalfMap_apply_ne (by rw [hret]; exact hk_ne), hret, ih,
            inv_inv, iterate_succ_apply']
      rw [← tendsto_add_atTop_iff_nat 1]
      simp_rw [horb]
      exact hpStep_iterate_inv_tendsto hw₁_re
  have hcont : Continuous (fun u : ℂ ↦ -1 + (2 : ℝ) • u) := by fun_prop
  have hlim := (hcont.tendsto 0).comp hz_tend
  have h0 : (-1 + (2 : ℝ) • (0 : ℂ)) = -1 := by simp
  rw [h0] at hlim
  simp_rw [hconj]
  exact hlim

/-- Lexicographic rightmost-topmost point of a nonempty compact subset `A ⊆ ℂ`. -/
noncomputable def apexOfCompacts (A : NonemptyCompacts ℂ) : ℂ :=
  let M := sSup (Complex.re '' (A : Set ℂ))
  let S_top : Set ℂ := (A : Set ℂ) ∩ {z : ℂ | z.re = M}
  have hS_comp : IsCompact S_top :=
    A.isCompact.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hS_ne : S_top.Nonempty := by
    obtain ⟨z, hzA, hzM⟩ :=
      (A.isCompact.image Complex.continuous_re).sSup_mem (A.nonempty.image _)
    exact ⟨z, hzA, hzM⟩
  (hS_comp.exists_isMaxOn hS_ne Complex.continuous_im.continuousOn).choose

lemma apexOfCompacts_mem (A : NonemptyCompacts ℂ) :
    apexOfCompacts A ∈ (A : Set ℂ) := by
  dsimp only [apexOfCompacts]
  exact ((A.isCompact.inter_right
      (isClosed_eq Complex.continuous_re continuous_const)).exists_isMaxOn
    (by
      obtain ⟨z, hzA, hzM⟩ :=
        (A.isCompact.image Complex.continuous_re).sSup_mem (A.nonempty.image _)
      exact ⟨z, hzA, hzM⟩)
    Complex.continuous_im.continuousOn).choose_spec.1.1

lemma apexOfCompacts_re_max (A : NonemptyCompacts ℂ) {z : ℂ} (hz : z ∈ (A : Set ℂ)) :
    z.re ≤ (apexOfCompacts A).re := by
  dsimp only [apexOfCompacts]
  have hspec :=
    ((A.isCompact.inter_right
        (isClosed_eq Complex.continuous_re continuous_const)).exists_isMaxOn
      (by
        obtain ⟨w, hwA, hwM⟩ :=
          (A.isCompact.image Complex.continuous_re).sSup_mem (A.nonempty.image _)
        exact ⟨w, hwA, hwM⟩)
      Complex.continuous_im.continuousOn).choose_spec.1.2
  rw [hspec]
  exact le_csSup (A.isCompact.image Complex.continuous_re).bddAbove (mem_image_of_mem _ hz)

lemma apexOfCompacts_mem_closedBall_iff (A : NonemptyCompacts ℂ) {z : ℂ} (hz : z ∈ (A : Set ℂ)) :
    1 / 8 ≤ ‖z - (apexOfCompacts A + (1 / 8 : ℂ))‖ ∧
      (‖z - (apexOfCompacts A + (1 / 8 : ℂ))‖ = 1 / 8 ↔ z = apexOfCompacts A) := by
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  have hre_le : z.re ≤ a₀.re := apexOfCompacts_re_max A hz
  have hre_abs : 1 / 8 ≤ ‖z - c‖ := by
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm (z - c)
    have h2 : (z - c).re = z.re - (a₀.re + 1 / 8) := by dsimp only [c]; simp
    rw [h2, abs_of_nonpos (by linarith)] at h1; linarith
  refine ⟨hre_abs, ⟨fun hnorm ↦ ?_, fun hza ↦ by rw [hza]; dsimp only [c]; norm_num⟩⟩
  have hre_eq : z.re = a₀.re := by
    have h1 : |(z - c).re| ≤ ‖z - c‖ := Complex.abs_re_le_norm (z - c)
    have h2 : (z - c).re = z.re - (a₀.re + 1 / 8) := by dsimp only [c]; simp
    rw [h2, abs_of_nonpos (by linarith)] at h1
    linarith
  have him_sq : (z.im - a₀.im) ^ 2 ≤ 0 := by
    have h1 : ‖z - c‖ ^ 2 = (z - c).re ^ 2 + (z - c).im ^ 2 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply, sq]
    have h2 : (z - c).re = -1 / 8 := by dsimp only [c]; simp [hre_eq]; ring
    have h3 : (z - c).im = z.im - a₀.im := by dsimp only [c]; simp
    rw [h2, h3] at h1; nlinarith
  exact Complex.ext hre_eq (by nlinarith)

lemma mem_of_norm_sub_apex_center_le (A : NonemptyCompacts ℂ) {z : ℂ}
    (hzA : z ∈ (A : Set ℂ)) (hle : ‖z - (apexOfCompacts A + (1 / 8 : ℂ))‖ ≤ 1 / 8) :
    z = apexOfCompacts A :=
  (apexOfCompacts_mem_closedBall_iff A hzA).2.mp
    (le_antisymm hle (apexOfCompacts_mem_closedBall_iff A hzA).1)

/-- **Example 4.7 (ALR-map on `ℂ` with `fixedPoints = A`)**: Given any `A : NonemptyCompacts ℂ`,
`complexRadialPullALR A` pulls points outside `D₀' = Metric.closedBall (a₀ + 1 / 8) (1 / 8)`
radially toward `c := a₀ + 1 / 8` while acting as the disc-apex ALR-map on `D₀'`, so
`fixedPoints = A` and `IsALRMap`. -/
noncomputable def complexRadialPullALR (A : NonemptyCompacts ℂ) : C(ℂ, ℂ) where
  toFun z :=
    let a₀ := apexOfCompacts A
    let c := a₀ + (1 / 8 : ℂ)
    let d := Metric.infDist z (A : Set ℂ)
    let α := d / (1 + d)
    let r_new := max (1 / 8 : ℝ) (‖z - c‖ - α / 2)
    let ψ := c + (r_new / max (1 / 8 : ℝ) ‖z - c‖) • (z - c)
    let hFull := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)))
    let χ := max 0 (min 1 (2 - 8 * ‖z - c‖))
    let β := if z = a₀ then 0 else d / (d + max 0 (‖z - c‖ - 1 / 8))
    let γ := χ * β
    (1 - γ) • ψ + γ • hFull
  continuous_toFun := by
    classical
    let a₀ := apexOfCompacts A
    let c := a₀ + (1 / 8 : ℂ)
    have hd_cont : Continuous (fun z : ℂ ↦ Metric.infDist z (A : Set ℂ)) :=
      Metric.continuous_infDist_pt (A : Set ℂ)
    have hd_nn : ∀ z : ℂ, 0 ≤ Metric.infDist z (A : Set ℂ) := fun _ ↦ Metric.infDist_nonneg
    have hden1 : ∀ z : ℂ, 1 + Metric.infDist z (A : Set ℂ) ≠ 0 := fun z ↦ by linarith [hd_nn z]
    have hden2 : ∀ z : ℂ, max (1 / 8 : ℝ) ‖z - c‖ ≠ 0 := fun z ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_max_left _ _)).ne'
    have hα_cont : Continuous (fun z : ℂ ↦
        Metric.infDist z (A : Set ℂ) / (1 + Metric.infDist z (A : Set ℂ))) :=
      hd_cont.div (continuous_const.add hd_cont) hden1
    have hr_cont : Continuous (fun z : ℂ ↦
        max (1 / 8 : ℝ) (‖z - c‖ -
          (Metric.infDist z (A : Set ℂ) / (1 + Metric.infDist z (A : Set ℂ))) / 2)) :=
      continuous_const.max
        ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
          (hα_cont.div_const 2))
    have hden2_cont : Continuous (fun z : ℂ ↦ max (1 / 8 : ℝ) ‖z - c‖) :=
      continuous_const.max (continuous_norm.comp (continuous_id.sub continuous_const))
    have hψ_cont : Continuous (fun z : ℂ ↦
        c + (max (1 / 8 : ℝ) (‖z - c‖ - (Metric.infDist z (A : Set ℂ) /
          (1 + Metric.infDist z (A : Set ℂ))) / 2) / max (1 / 8 : ℝ) ‖z - c‖) • (z - c)) :=
      continuous_const.add
        ((hr_cont.div hden2_cont hden2).smul (continuous_id.sub continuous_const))
    have hh_cont : Continuous (fun z : ℂ ↦
        c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)))) :=
      continuous_const.add
        ((continuous_const : Continuous (fun _ : ℂ ↦ (1 / 8 : ℝ))).smul
          (discLeftApexALR.continuous.comp
            ((continuous_const : Continuous (fun _ : ℂ ↦ (8 : ℝ))).smul
              (continuous_id.sub continuous_const))))
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hz₀ : z₀ = a₀
    · rw [hz₀, Metric.continuousAt_iff]
      intro ε hε
      have hh_a₀ : c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (a₀ - c))) = a₀ := by
        have hsub : (8 : ℝ) • (a₀ - c) = -1 := by
          dsimp only [c]; rw [sub_add_cancel_left]; norm_num
        rw [hsub, discLeftApexALR_neg_one]; dsimp only [c]; norm_num
      have hψ_a₀ : c + (max (1 / 8 : ℝ) (‖a₀ - c‖ - (Metric.infDist a₀ (A : Set ℂ) /
          (1 + Metric.infDist a₀ (A : Set ℂ))) / 2) / max (1 / 8 : ℝ) ‖a₀ - c‖) •
          (a₀ - c) = a₀ := by
        have hd0 : Metric.infDist a₀ (A : Set ℂ) = 0 :=
          (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mp (apexOfCompacts_mem A)
        have hn : ‖a₀ - c‖ = 1 / 8 := by dsimp only [c]; norm_num
        simp [hd0, hn]
      have hval_a₀ :
          (let a₀ := apexOfCompacts A
           let c := a₀ + (1 / 8 : ℂ)
           let d := Metric.infDist a₀ (A : Set ℂ)
           let α := d / (1 + d)
           let r_new := max (1 / 8 : ℝ) (‖a₀ - c‖ - α / 2)
           let ψ := c + (r_new / max (1 / 8 : ℝ) ‖a₀ - c‖) • (a₀ - c)
           let hFull := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (a₀ - c)))
           let χ := max 0 (min 1 (2 - 8 * ‖a₀ - c‖))
           let β := if a₀ = a₀ then 0 else d / (d + max 0 (‖a₀ - c‖ - 1 / 8))
           let γ := χ * β
           (1 - γ) • ψ + γ • hFull) = a₀ := by
        dsimp only
        simp only [ite_true, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact hψ_a₀
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.continuousAt_iff.mp hψ_cont.continuousAt (ε / 2) (by linarith)
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ :=
        Metric.continuousAt_iff.mp hh_cont.continuousAt (ε / 2) (by linarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz ↦ ?_⟩
      have hz1 := hδ₁_spec (lt_of_lt_of_le hz (min_le_left _ _))
      have hz2 := hδ₂_spec (lt_of_lt_of_le hz (min_le_right _ _))
      rw [dist_eq_norm, hψ_a₀] at hz1
      rw [dist_eq_norm, hh_a₀] at hz2
      rw [dist_eq_norm]
      set γ := max (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖)) *
        (if z = a₀ then 0 else Metric.infDist z (A : Set ℂ) /
          (Metric.infDist z (A : Set ℂ) + max 0 (‖z - c‖ - 1 / 8)))
      have hγ_nn : 0 ≤ γ := by
        dsimp only [γ]; refine mul_nonneg (le_max_left 0 _) ?_
        split_ifs
        · exact le_rfl
        · exact div_nonneg (hd_nn z) (add_nonneg (hd_nn z) (le_max_left 0 _))
      have hγ_le1 : γ ≤ 1 := by
        dsimp only [γ]
        have hχ1 : max (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖)) ≤ 1 :=
          max_le zero_le_one (min_le_left 1 _)
        have hβ1 : (if z = a₀ then (0 : ℝ) else Metric.infDist z (A : Set ℂ) /
            (Metric.infDist z (A : Set ℂ) + max 0 (‖z - c‖ - 1 / 8))) ≤ 1 := by
          split_ifs
          · exact zero_le_one
          · exact div_le_one_of_le₀ (le_add_of_nonneg_right (le_max_left 0 _))
              (add_nonneg (hd_nn z) (le_max_left 0 _))
        nlinarith [le_max_left (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖))]
      set ψz := c + (max (1 / 8 : ℝ) (‖z - c‖ - (Metric.infDist z (A : Set ℂ) /
        (1 + Metric.infDist z (A : Set ℂ))) / 2) / max (1 / 8 : ℝ) ‖z - c‖) • (z - c)
      set hz' := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)))
      have hdiff : ((1 - γ) • ψz + γ • hz') - a₀ =
          (1 - γ) • (ψz - a₀) + γ • (hz' - a₀) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
      rw [hval_a₀]
      change ‖((1 - γ) • ψz + γ • hz') - a₀‖ < ε
      rw [hdiff]
      calc ‖(1 - γ) • (ψz - a₀) + γ • (hz' - a₀)‖
          ≤ ‖(1 - γ) • (ψz - a₀)‖ + ‖γ • (hz' - a₀)‖ := norm_add_le _ _
        _ = (1 - γ) * ‖ψz - a₀‖ + γ * ‖hz' - a₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hγ_nn]
        _ ≤ 1 * ‖ψz - a₀‖ + 1 * ‖hz' - a₀‖ := by
          nlinarith [norm_nonneg (ψz - a₀), norm_nonneg (hz' - a₀)]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    · have h_open : IsOpen {z : ℂ | z ≠ a₀} := isOpen_ne
      have hden_ne : ∀ z ∈ {z : ℂ | z ≠ a₀},
          Metric.infDist z (A : Set ℂ) + max 0 (‖z - c‖ - 1 / 8) ≠ 0 := by
        intro z hz heq
        have hd0 : Metric.infDist z (A : Set ℂ) = 0 := by
          linarith [hd_nn z, le_max_left (0 : ℝ) (‖z - c‖ - 1 / 8)]
        have hm0 : max (0 : ℝ) (‖z - c‖ - 1 / 8) = 0 := by
          linarith [hd_nn z, le_max_left (0 : ℝ) (‖z - c‖ - 1 / 8)]
        have hzA : z ∈ (A : Set ℂ) :=
          (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr hd0
        exact hz (mem_of_norm_sub_apex_center_le A hzA (by linarith [max_eq_left_iff.mp hm0]))
      have hχ_cont : Continuous (fun z : ℂ ↦ max (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖))) :=
        continuous_const.max
          (continuous_const.min
            (continuous_const.sub
              (continuous_const.mul
                (continuous_norm.comp (continuous_id.sub continuous_const)))))
      have hβ_on : ContinuousOn (fun z : ℂ ↦
          Metric.infDist z (A : Set ℂ) /
            (Metric.infDist z (A : Set ℂ) + max 0 (‖z - c‖ - 1 / 8))) {z : ℂ | z ≠ a₀} :=
        hd_cont.continuousOn.div
          (hd_cont.add (continuous_const.max
            ((continuous_norm.comp (continuous_id.sub continuous_const)).sub
              continuous_const))).continuousOn
          hden_ne
      have hγ_on : ContinuousOn (fun z : ℂ ↦
          max (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖)) *
            (Metric.infDist z (A : Set ℂ) /
              (Metric.infDist z (A : Set ℂ) + max 0 (‖z - c‖ - 1 / 8)))) {z : ℂ | z ≠ a₀} :=
        hχ_cont.continuousOn.mul hβ_on
      have h_on : ContinuousOn (fun z : ℂ ↦
          let d := Metric.infDist z (A : Set ℂ)
          let α := d / (1 + d)
          let r_new := max (1 / 8 : ℝ) (‖z - c‖ - α / 2)
          let ψ := c + (r_new / max (1 / 8 : ℝ) ‖z - c‖) • (z - c)
          let hFull := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)))
          let χ := max 0 (min 1 (2 - 8 * ‖z - c‖))
          let β := d / (d + max 0 (‖z - c‖ - 1 / 8))
          let γ := χ * β
          (1 - γ) • ψ + γ • hFull) {z : ℂ | z ≠ a₀} :=
        ((continuousOn_const.sub hγ_on).smul hψ_cont.continuousOn).add
          (hγ_on.smul hh_cont.continuousOn)
      exact (h_on.continuousAt (h_open.mem_nhds hz₀)).congr
        (Filter.eventually_of_mem (h_open.mem_nhds hz₀) fun z hz ↦ by
          dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz])

/-- The fixed-point set of `complexRadialPullALR A` is `(A : Set ℂ)`. -/
theorem fixedPoints_complexRadialPullALR (A : NonemptyCompacts ℂ) :
    fixedPoints (⇑(complexRadialPullALR A)) = (A : Set ℂ) := by
  classical
  let a₀ := apexOfCompacts A
  let c := a₀ + (1 / 8 : ℂ)
  ext z
  simp only [mem_fixedPoints_iff]
  constructor
  · intro hz
    by_contra hzA
    have hd_pos : 0 < Metric.infDist z (A : Set ℂ) := by
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z) (s := (A : Set ℂ))) with hd0 | hd_pos
      · exact False.elim (hzA ((A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr hd0.symm))
      · exact hd_pos
    have hza : z ≠ a₀ := fun h ↦ hzA (h ▸ apexOfCompacts_mem A)
    let d := Metric.infDist z (A : Set ℂ)
    let α := d / (1 + d)
    let r_new := max (1 / 8 : ℝ) (‖z - c‖ - α / 2)
    let ψ := c + (r_new / max (1 / 8 : ℝ) ‖z - c‖) • (z - c)
    let hFull := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)))
    let χ := max 0 (min 1 (2 - 8 * ‖z - c‖))
    let β := if z = a₀ then 0 else d / (d + max 0 (‖z - c‖ - 1 / 8))
    let γ := χ * β
    have hβ_pos : 0 < β := by
      dsimp only [β]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hza]
      exact div_pos hd_pos (by linarith [le_max_left (0 : ℝ) (‖z - c‖ - 1 / 8)])
    have hβ_le1 : β ≤ 1 := by
      dsimp only [β]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hza]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (le_max_left 0 _))
        (by linarith [le_max_left (0 : ℝ) (‖z - c‖ - 1 / 8)])
    rcases le_or_gt ‖z - c‖ (1 / 8) with hball | hout
    · have hχ1 : χ = 1 := by
        dsimp only [χ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hβ1 : β = 1 := by
        dsimp only [β]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hza, max_eq_left (by linarith), add_zero,
          div_self hd_pos.ne']
      have hγ1 : γ = 1 := by dsimp only [γ]; rw [hχ1, hβ1, one_mul]
      have hfix_h : hFull = z := by
        have hz' : (1 - γ) • ψ + γ • hFull = z := hz
        rwa [hγ1, sub_self, zero_smul, zero_add, one_smul] at hz'
      have hfix_disc : (8 : ℝ) • (z - c) ∈ fixedPoints (⇑discLeftApexALR) := by
        change discLeftApexALR ((8 : ℝ) • (z - c)) = (8 : ℝ) • (z - c)
        have h1 : (1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c)) = z - c :=
          eq_sub_of_add_eq' hfix_h
        have h2 := congrArg ((8 : ℝ) • ·) h1
        rw [smul_smul] at h2; norm_num at h2; exact h2
      rw [fixedPoints_discLeftApexALR, mem_singleton_iff] at hfix_disc
      have hza_eq : z = a₀ := by
        have h1 : z - c = -(1 / 8 : ℂ) := by
          have h2 := congrArg ((1 / 8 : ℝ) • ·) hfix_disc
          rw [smul_smul] at h2; norm_num at h2; exact h2
        dsimp only [c] at h1
        exact (sub_eq_iff_eq_add.mp h1).trans (by ring)
      exact hza hza_eq
    · have hγ_nn : 0 ≤ γ := mul_nonneg (le_max_left 0 _) hβ_pos.le
      have hγ_le1 : γ ≤ 1 := by
        have hχ1 : χ ≤ 1 := max_le zero_le_one (min_le_left 1 _)
        dsimp only [γ]; nlinarith [le_max_left (0 : ℝ) (min 1 (2 - 8 * ‖z - c‖))]
      have h1mγ : 0 ≤ 1 - γ := by linarith
      have hα_pos : 0 < α := div_pos hd_pos (by linarith)
      have hr_new_lt : r_new < ‖z - c‖ := max_lt hout (by linarith)
      have hmax_eq : max (1 / 8 : ℝ) ‖z - c‖ = ‖z - c‖ := max_eq_right hout.le
      have hψ_norm : ‖ψ - c‖ < ‖z - c‖ := by
        dsimp only [ψ]; rw [add_sub_cancel_left, hmax_eq, norm_smul,
          Real.norm_of_nonneg (div_nonneg (le_trans (by norm_num) (le_max_left _ _))
            (by linarith)), div_mul_cancel₀ _ (by linarith)]
        exact hr_new_lt
      have hh_norm : ‖hFull - c‖ < ‖z - c‖ := by
        dsimp only [hFull]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 : (1 / 8 : ℝ) * ‖discLeftApexALR ((8 : ℝ) • (z - c))‖ ≤ 1 / 8 :=
          mul_le_of_le_one_right (by norm_num) (discLeftApexALR_norm_le _)
        exact lt_of_le_of_lt h1 hout
      have hz' : (1 - γ) • ψ + γ • hFull = z := hz
      have hdiff : ((1 - γ) • ψ + γ • hFull) - c = (1 - γ) • (ψ - c) + γ • (hFull - c) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
      have hle1 : (1 - γ) * ‖ψ - c‖ ≤ (1 - γ) * ‖z - c‖ :=
        mul_le_mul_of_nonneg_left hψ_norm.le h1mγ
      have hle2 : γ * ‖hFull - c‖ ≤ γ * ‖z - c‖ :=
        mul_le_mul_of_nonneg_left hh_norm.le hγ_nn
      have hstrict : (1 - γ) * ‖ψ - c‖ < (1 - γ) * ‖z - c‖ ∨
          γ * ‖hFull - c‖ < γ * ‖z - c‖ := by
        rcases eq_or_lt_of_le hγ_nn with h0 | hpos
        · left; rw [← h0, sub_zero, one_mul, one_mul]; exact hψ_norm
        · right; exact mul_lt_mul_of_pos_left hh_norm hpos
      have hnorm_lt : ‖z - c‖ < ‖z - c‖ := by
        calc ‖z - c‖ = ‖((1 - γ) • ψ + γ • hFull) - c‖ := by rw [hz']
          _ = ‖(1 - γ) • (ψ - c) + γ • (hFull - c)‖ := by rw [hdiff]
          _ ≤ ‖(1 - γ) • (ψ - c)‖ + ‖γ • (hFull - c)‖ := norm_add_le _ _
          _ = (1 - γ) * ‖ψ - c‖ + γ * ‖hFull - c‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mγ, Real.norm_of_nonneg hγ_nn]
          _ < (1 - γ) * ‖z - c‖ + γ * ‖z - c‖ := by
            rcases hstrict with hs1 | hs2
            · linarith [hs1, hle2]
            · linarith [hle1, hs2]
          _ = ‖z - c‖ := by ring
      exact lt_irrefl _ hnorm_lt
  · intro hzA
    have hd0 : Metric.infDist z (A : Set ℂ) = 0 :=
      (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mp hzA
    have hge : 1 / 8 ≤ ‖z - c‖ := (apexOfCompacts_mem_closedBall_iff A hzA).1
    have hmax_eq : max (1 / 8 : ℝ) ‖z - c‖ = ‖z - c‖ := max_eq_right hge
    have hne : ‖z - c‖ ≠ 0 := by linarith
    dsimp only [complexRadialPullALR, ContinuousMap.coe_mk]
    rcases eq_or_ne z a₀ with hza_eq | hza
    · subst hza_eq
      change (1 - _ * (if a₀ = a₀ then 0 else _)) • _ + (_ * (if a₀ = a₀ then 0 else _)) • _ = a₀
      simp only [ite_true, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
      rw [hd0, zero_div, zero_div, sub_zero, hmax_eq, div_self hne, one_smul, add_sub_cancel]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hza, hd0, zero_div, mul_zero, sub_zero,
        one_smul, zero_smul, add_zero, zero_div, zero_div, sub_zero, hmax_eq, div_self hne,
        one_smul, add_sub_cancel]

private lemma complexRadialPullALR_eq_on_disc (A : NonemptyCompacts ℂ) {z : ℂ}
    (hzc : ‖z - (apexOfCompacts A + (1 / 8 : ℂ))‖ ≤ 1 / 8) :
    complexRadialPullALR A z =
      (apexOfCompacts A + (1 / 8 : ℂ)) +
        ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - (apexOfCompacts A + (1 / 8 : ℂ))))) := by
  classical
  let a₀ := apexOfCompacts A
  let c := a₀ + (1 / 8 : ℂ)
  rcases eq_or_ne z a₀ with hza_eq | hza
  · rw [hza_eq]
    have hsub : (8 : ℝ) • (a₀ - c) = -1 := by
      dsimp only [c]; rw [sub_add_cancel_left]; norm_num
    have hh_a₀ : c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (a₀ - c))) = a₀ := by
      rw [hsub, discLeftApexALR_neg_one]; dsimp only [c]; norm_num
    have hfix : complexRadialPullALR A a₀ = a₀ := by
      rw [← mem_fixedPoints_iff, fixedPoints_complexRadialPullALR]; exact apexOfCompacts_mem A
    rw [hfix, hh_a₀]
  · have hzA : z ∉ (A : Set ℂ) := fun hzA ↦ hza (mem_of_norm_sub_apex_center_le A hzA hzc)
    have hd_pos : 0 < Metric.infDist z (A : Set ℂ) := by
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z) (s := (A : Set ℂ))) with hd0 | hd_pos
      · exact False.elim
          (hzA ((A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr hd0.symm))
      · exact hd_pos
    dsimp only [complexRadialPullALR, ContinuousMap.coe_mk]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hza, min_eq_left (by linarith),
      max_eq_right zero_le_one, max_eq_left (by linarith), add_zero, div_self hd_pos.ne',
      one_mul, sub_self, zero_smul, zero_add, one_smul]

private lemma complexRadialPullALR_outside_bounds (A : NonemptyCompacts ℂ) {w : ℂ}
    (hwc : 1 / 8 < ‖w - (apexOfCompacts A + (1 / 8 : ℂ))‖) :
    let c := apexOfCompacts A + (1 / 8 : ℂ)
    let d := Metric.infDist w (A : Set ℂ)
    let α := d / (1 + d)
    let χ := max 0 (min 1 (2 - 8 * ‖w - c‖))
    let β := d / (d + max 0 (‖w - c‖ - 1 / 8))
    let γ := χ * β
    0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ α ∧
    ‖complexRadialPullALR A w - c‖ ≤
      (1 - γ) * max (1 / 8 : ℝ) (‖w - c‖ - α / 2) + γ * (1 / 8) ∧
    ‖complexRadialPullALR A w - w‖ ≤
      (1 - γ) * min (‖w - c‖ - 1 / 8) (α / 2) + γ * (‖w - c‖ + 1 / 8) := by
  classical
  set a₀ := apexOfCompacts A
  set c := a₀ + (1 / 8 : ℂ)
  have hwa : w ≠ a₀ := fun h ↦ by rw [h] at hwc; dsimp only [c] at hwc; norm_num at hwc
  set d := Metric.infDist w (A : Set ℂ)
  set α := d / (1 + d)
  set r_new := max (1 / 8 : ℝ) (‖w - c‖ - α / 2)
  set ψ := c + (r_new / max (1 / 8 : ℝ) ‖w - c‖) • (w - c)
  set hFull := c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (w - c)))
  set χ := max 0 (min 1 (2 - 8 * ‖w - c‖))
  set β := d / (d + max 0 (‖w - c‖ - 1 / 8))
  set γ := χ * β
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hα_nn : 0 ≤ α := div_nonneg hd_nn (by linarith)
  have hχ_nn : 0 ≤ χ := le_max_left 0 _
  have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hβ_nn : 0 ≤ β := div_nonneg hd_nn (by linarith [le_max_left (0 : ℝ) (‖w - c‖ - 1 / 8)])
  have hβ_le1 : β ≤ 1 := div_le_one_of_le₀
    (le_add_of_nonneg_right (le_max_left 0 _))
    (by linarith [le_max_left (0 : ℝ) (‖w - c‖ - 1 / 8)])
  have hγ_nn : 0 ≤ γ := mul_nonneg hχ_nn hβ_nn
  have hγ_le1 : γ ≤ 1 := by nlinarith
  have hmax_eq : max (1 / 8 : ℝ) ‖w - c‖ = ‖w - c‖ := max_eq_right hwc.le
  have hr_new_nn : 0 ≤ r_new := le_trans (by norm_num) (le_max_left _ _)
  have hφ_eq : complexRadialPullALR A w = (1 - γ) • ψ + γ • hFull := by
    change (1 - χ * (if w = a₀ then 0 else β)) • ψ +
      (χ * (if w = a₀ then 0 else β)) • hFull = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwa]
  have hψ_norm : ‖ψ - c‖ = r_new := by
    dsimp only [ψ]
    rw [add_sub_cancel_left, hmax_eq, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr_new_nn (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hh_norm : ‖hFull - c‖ ≤ 1 / 8 := by
    dsimp only [hFull]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (discLeftApexALR_norm_le _)
  refine ⟨hγ_nn, hγ_le1, hα_nn, ?_, ?_⟩
  · rw [hφ_eq]
    have hdiff : ((1 - γ) • ψ + γ • hFull) - c = (1 - γ) • (ψ - c) + γ • (hFull - c) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
    rw [hdiff]
    calc ‖(1 - γ) • (ψ - c) + γ • (hFull - c)‖
        ≤ ‖(1 - γ) • (ψ - c)‖ + ‖γ • (hFull - c)‖ := norm_add_le _ _
      _ = (1 - γ) * r_new + γ * ‖hFull - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hγ_nn, hψ_norm]
      _ ≤ (1 - γ) * r_new + γ * (1 / 8) := by nlinarith
  · rw [hφ_eq]
    have hdiff : ((1 - γ) • ψ + γ • hFull) - w =
        (1 - γ) • (ψ - w) + γ • (hFull - w) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
    have hψw : ψ - w = ((r_new - ‖w - c‖) / ‖w - c‖) • (w - c) := by
      dsimp only [ψ]
      have h1 : c + (r_new / max (1 / 8 : ℝ) ‖w - c‖) • (w - c) - w =
          (r_new / ‖w - c‖ - 1) • (w - c) := by
        rw [hmax_eq, sub_smul, one_smul]; abel
      rw [h1]; congr 1; field_simp [show ‖w - c‖ ≠ 0 by linarith]
    have hr_new_le : r_new ≤ ‖w - c‖ := max_le hwc.le (by linarith)
    have hψw_norm : ‖ψ - w‖ = min (‖w - c‖ - 1 / 8) (α / 2) := by
      rw [hψw, norm_smul,
        Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
        ← neg_div, div_mul_cancel₀ _ (by linarith), neg_sub]
      dsimp only [r_new]
      rcases le_total (1 / 8 : ℝ) (‖w - c‖ - α / 2) with hle | hge
      · rw [max_eq_right hle, min_eq_right (by linarith)]; ring
      · rw [max_eq_left hge, min_eq_left (by linarith)]
    have hhw_norm : ‖hFull - w‖ ≤ ‖w - c‖ + 1 / 8 := by
      have h1 : hFull - w = (hFull - c) - (w - c) := by abel
      rw [h1]
      calc ‖(hFull - c) - (w - c)‖ ≤ ‖hFull - c‖ + ‖w - c‖ := norm_sub_le _ _
        _ ≤ 1 / 8 + ‖w - c‖ := add_le_add hh_norm le_rfl
        _ = ‖w - c‖ + 1 / 8 := add_comm _ _
    rw [hdiff]
    calc ‖(1 - γ) • (ψ - w) + γ • (hFull - w)‖
        ≤ ‖(1 - γ) • (ψ - w)‖ + ‖γ • (hFull - w)‖ := norm_add_le _ _
      _ = (1 - γ) * min (‖w - c‖ - 1 / 8) (α / 2) + γ * ‖hFull - w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg hγ_nn, hψw_norm]
      _ ≤ (1 - γ) * min (‖w - c‖ - 1 / 8) (α / 2) + γ * (‖w - c‖ + 1 / 8) := by
        nlinarith

/-- Radius bound for `complexRadialPullALR A` around the disc center `apexOfCompacts A + 1 / 8`. -/
lemma complexRadialPullALR_norm_sub_le (A : NonemptyCompacts ℂ) (w : ℂ) :
    ‖complexRadialPullALR A w - (apexOfCompacts A + (1 / 8 : ℂ))‖ ≤
      max (1 / 8 : ℝ) ‖w - (apexOfCompacts A + (1 / 8 : ℂ))‖ := by
  set c := apexOfCompacts A + (1 / 8 : ℂ)
  rcases le_or_gt ‖w - c‖ (1 / 8) with hball | hout
  · rw [complexRadialPullALR_eq_on_disc A hball, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    have h1 : (1 / 8 : ℝ) * ‖discLeftApexALR ((8 : ℝ) • (w - c))‖ ≤ 1 / 8 :=
      mul_le_of_le_one_right (by norm_num) (discLeftApexALR_norm_le _)
    exact h1.trans (le_max_left _ _)
  · obtain ⟨hγ0, hγ1, hα0, hle, _⟩ := complexRadialPullALR_outside_bounds A hout
    have hmax_le : max (1 / 8 : ℝ) (‖w - c‖ -
        (Metric.infDist w (A : Set ℂ) / (1 + Metric.infDist w (A : Set ℂ))) / 2) ≤ ‖w - c‖ :=
      max_le hout.le (by linarith)
    exact (hle.trans (by nlinarith)).trans (le_max_right _ _)

/-- `complexRadialPullALR A` is an ALR-map on `ℂ` with local repellor `apexOfCompacts A`. -/
theorem isALRMap_complexRadialPullALR (A : NonemptyCompacts ℂ) :
    IsALRMap (⇑(complexRadialPullALR A)) := by
  classical
  let φ := complexRadialPullALR A
  let a₀ := apexOfCompacts A
  let c := a₀ + (1 / 8 : ℂ)
  have hφ_on_disc : ∀ z : ℂ, ‖z - c‖ ≤ 1 / 8 →
      φ z = c + ((1 / 8 : ℝ) • discLeftApexALR ((8 : ℝ) • (z - c))) := fun z hz ↦
    complexRadialPullALR_eq_on_disc A hz
  refine ⟨?_, ?_⟩
  · rw [isAttractingMap_iff_of_t2Space]
    refine ⟨φ.continuous, fun z ↦ ?_⟩
    let z_seq : ℕ → ℂ := fun n ↦ (⇑φ)^[n] z
    by_cases henter : ∃ N : ℕ, ‖z_seq N - c‖ ≤ 1 / 8
    · obtain ⟨N, hN⟩ := henter
      have hdisc_inv : ∀ k : ℕ,
          z_seq (N + k) =
            c + ((1 / 8 : ℝ) • ((⇑discLeftApexALR)^[k] ((8 : ℝ) • (z_seq N - c)))) := by
        intro k
        induction k with
        | zero => simp [z_seq]
        | succ k ih =>
          have hmem_k : ‖z_seq (N + k) - c‖ ≤ 1 / 8 := by
            rw [ih, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
            rcases k with _ | k
            · simpa using hN
            · rw [iterate_succ_apply']
              exact mul_le_of_le_one_right (by norm_num) (discLeftApexALR_norm_le _)
          have hstep : z_seq (N + (k + 1)) = φ (z_seq (N + k)) := by
            dsimp only [z_seq]; rw [← add_assoc, iterate_succ_apply']
          rw [hstep, hφ_on_disc _ hmem_k, ih, add_sub_cancel_left, smul_smul,
            show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul, iterate_succ_apply']
      refine ⟨a₀, ?_⟩
      rw [← tendsto_add_atTop_iff_nat N]
      have heq : (fun k ↦ (⇑φ)^[k + N] z) =
          fun k ↦ c + ((1 / 8 : ℝ) • ((⇑discLeftApexALR)^[k] ((8 : ℝ) • (z_seq N - c)))) :=
        funext fun k ↦ by change z_seq (k + N) = _; rw [add_comm k N]; exact hdisc_inv k
      rw [heq]
      have hmap_cont : Continuous (fun x : ℂ ↦ c + (1 / 8 : ℝ) • x) := by fun_prop
      have hlim := (hmap_cont.tendsto (-1)).comp
        (discLeftApexALR_iterate_tendsto ((8 : ℝ) • (z_seq N - c)))
      have ha₀_eq : c + (1 / 8 : ℝ) • (-1 : ℂ) = a₀ := by dsimp only [c]; norm_num
      rwa [ha₀_eq] at hlim
    · push Not at henter
      have hstep_r : ∀ w : ℂ, 1 / 8 < ‖w - c‖ →
          let d := Metric.infDist w (A : Set ℂ)
          let α := d / (1 + d)
          let χ := max 0 (min 1 (2 - 8 * ‖w - c‖))
          let β := d / (d + max 0 (‖w - c‖ - 1 / 8))
          let γ := χ * β
          0 ≤ γ ∧ γ ≤ 1 ∧ 0 ≤ α ∧
          ‖φ w - c‖ ≤ (1 - γ) * max (1 / 8 : ℝ) (‖w - c‖ - α / 2) + γ * (1 / 8) ∧
          ‖φ w - w‖ ≤ (1 - γ) * min (‖w - c‖ - 1 / 8) (α / 2) + γ * (‖w - c‖ + 1 / 8) :=
        fun _ hw ↦ complexRadialPullALR_outside_bounds A hw
      let r : ℕ → ℝ := fun n ↦ ‖z_seq n - c‖
      have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ by
        obtain ⟨hγ0, hγ1, hα0, hle, _⟩ := hstep_r (z_seq n) (henter n)
        have hrn : 1 / 8 < r n := henter n
        have hmax_le_rn : max (1 / 8 : ℝ)
            (r n - (Metric.infDist (z_seq n) (A : Set ℂ) /
              (1 + Metric.infDist (z_seq n) (A : Set ℂ))) / 2) ≤ r n :=
          max_le hrn.le (by linarith)
        dsimp only [r, z_seq] at hle hrn ⊢
        rw [iterate_succ_apply']
        nlinarith
      have hr_bdd : BddBelow (range r) := ⟨1 / 8, by rintro _ ⟨n, rfl⟩; exact (henter n).le⟩
      set r_lim : ℝ := ⨅ n, r n
      have hr_tend : Tendsto r atTop (𝓝 r_lim) := tendsto_atTop_ciInf hr_anti hr_bdd
      have hr_lim_ge : 1 / 8 ≤ r_lim := le_ciInf fun n ↦ (henter n).le
      rcases eq_or_lt_of_le hr_lim_ge with hr_eq | hr_gt
      · refine ⟨a₀, ?_⟩
        by_contra hnot_conv
        rw [Metric.tendsto_atTop] at hnot_conv
        push Not at hnot_conv
        obtain ⟨ε, hε, h_inf⟩ := hnot_conv
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          (hr_tend.eventually (gt_mem_nhds (by linarith : r_lim < 1 / 4)))
        let sub : ℕ → ℕ := Nat.rec (Nat.find (h_inf N₀)) fun _ cur ↦
          Nat.find (h_inf (cur + 1))
        have hsub_ge_N₀ : ∀ k : ℕ, N₀ ≤ sub k := fun k ↦ by
          induction k with
          | zero => exact (Nat.find_spec (h_inf N₀)).1
          | succ k ih => exact le_trans (by omega) (Nat.find_spec (h_inf (sub k + 1))).1
        have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun k ↦
          Nat.lt_of_succ_le (Nat.find_spec (h_inf (sub k + 1))).1
        have hsub_far : ∀ k : ℕ, ε ≤ dist (z_seq (sub k)) a₀ := fun k ↦ by
          induction k with
          | zero => exact (Nat.find_spec (h_inf N₀)).2
          | succ k _ => exact (Nat.find_spec (h_inf (sub k + 1))).2
        have hmem_ball : ∀ k : ℕ, z_seq (sub k) ∈ Metric.closedBall c (1 / 4) := fun k ↦ by
          rw [mem_closedBall, dist_eq_norm]
          exact (hr_anti (hsub_ge_N₀ k)).trans (hN₀ N₀ le_rfl).le
        obtain ⟨L, _, sub₂, hsub₂_mono, hsub₂_tend⟩ :=
          (isCompact_closedBall c (1 / 4)).tendsto_subseq hmem_ball
        have hL_norm : ‖L - c‖ = 1 / 8 := by
          have h1 : Tendsto (fun k ↦ r (sub (sub₂ k))) atTop (𝓝 ‖L - c‖) :=
            ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto L).comp hsub₂_tend
          have h2 : Tendsto (fun k ↦ r (sub (sub₂ k))) atTop (𝓝 (1 / 8)) := by
            rw [hr_eq]
            exact hr_tend.comp ((hsub_mono.comp hsub₂_mono).tendsto_atTop)
          exact tendsto_nhds_unique h1 h2
        have hL_ne : L ≠ a₀ := by
          have hdist_lim : Tendsto (fun k ↦ dist (z_seq (sub (sub₂ k))) a₀) atTop (𝓝 (dist L a₀)) :=
            ((continuous_id.dist continuous_const).tendsto L).comp hsub₂_tend
          have hdist_ge : ε ≤ dist L a₀ :=
            ge_of_tendsto' hdist_lim fun k ↦ hsub_far (sub₂ k)
          intro hLa; rw [hLa, dist_self] at hdist_ge; linarith
        have hLA : L ∉ (A : Set ℂ) := fun hLA ↦
          hL_ne (mem_of_norm_sub_apex_center_le A hLA hL_norm.le)
        set dL : ℝ := Metric.infDist L (A : Set ℂ)
        have hdL : 0 < dL := by
          rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := L) (s := (A : Set ℂ))) with hd0 | hp
          · exact False.elim
              (hLA ((A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr hd0.symm))
          · exact hp
        set α₀ : ℝ := (dL / 2) / (1 + dL / 2)
        have hα₀_pos : 0 < α₀ := div_pos (by linarith) (by linarith)
        have hd_cont_L : ContinuousAt (fun w : ℂ ↦ Metric.infDist w (A : Set ℂ)) L :=
          (Metric.continuous_infDist_pt (A : Set ℂ)).continuousAt
        obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
          ((hd_cont_L.tendsto.comp hsub₂_tend).eventually
            (lt_mem_nhds (by linarith : dL / 2 < Metric.infDist L (A : Set ℂ))))
        obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
          ((hr_tend.comp ((hsub_mono.comp hsub₂_mono).tendsto_atTop)).eventually
            (gt_mem_nhds (by linarith : r_lim < 1 / 8 + α₀ / 2)))
        let K := max K₁ K₂
        let n := sub (sub₂ K)
        have hd_n : dL / 2 < Metric.infDist (z_seq n) (A : Set ℂ) := hK₁ K (le_max_left _ _)
        have hr_n : r n < 1 / 8 + α₀ / 2 := hK₂ K (le_max_right _ _)
        have hα_n_ge : α₀ ≤ Metric.infDist (z_seq n) (A : Set ℂ) /
            (1 + Metric.infDist (z_seq n) (A : Set ℂ)) := by
          dsimp only [α₀]
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have hmax_eighth : max (1 / 8 : ℝ)
            (r n - (Metric.infDist (z_seq n) (A : Set ℂ) /
              (1 + Metric.infDist (z_seq n) (A : Set ℂ))) / 2) = 1 / 8 :=
          max_eq_left (by linarith)
        obtain ⟨hγ0, hγ1, _, hle_n, _⟩ := hstep_r (z_seq n) (henter n)
        have hr_succ_le : r (n + 1) ≤ 1 / 8 := by
          rw [hmax_eighth] at hle_n
          dsimp only [r, z_seq] at hle_n ⊢
          rw [iterate_succ_apply']
          nlinarith
        exact not_lt_of_ge hr_succ_le (henter (n + 1))
      · set η : ℝ := r_lim - 1 / 8
        have hη_pos : 0 < η := sub_pos.mpr hr_gt
        set C : ℝ := 1 + 1 / (4 * η)
        have hC_ge1 : 1 ≤ C := by
          dsimp only [C]; linarith [one_div_pos.mpr (by linarith : 0 < 4 * η)]
        have hstep_cauchy : ∀ n : ℕ, dist (z_seq (n + 1)) (z_seq n) ≤ C * (r n - r (n + 1)) := by
          intro n
          obtain ⟨hγ0, hγ1, hα0, hle_c, hle_d⟩ := hstep_r (z_seq n) (henter n)
          set α := Metric.infDist (z_seq n) (A : Set ℂ) /
            (1 + Metric.infDist (z_seq n) (A : Set ℂ))
          set γ := max 0 (min 1 (2 - 8 * ‖z_seq n - c‖)) *
            (Metric.infDist (z_seq n) (A : Set ℂ) /
              (Metric.infDist (z_seq n) (A : Set ℂ) + max 0 (‖z_seq n - c‖ - 1 / 8)))
          have hrn_ge : r_lim ≤ r n := ciInf_le hr_bdd n
          have hη_le : η ≤ r n - 1 / 8 := by dsimp only [η]; linarith
          have hplus_le : r n + 1 / 8 ≤ C * (r n - 1 / 8) := by
            have h1 : 1 / 4 ≤ (1 / (4 * η)) * (r n - 1 / 8) := by
              rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
            dsimp only [C]; linarith
          have hmax_sub : max (1 / 8 : ℝ) (r n - α / 2) =
              r n - min (r n - 1 / 8) (α / 2) := by
            rcases le_total (1 / 8 : ℝ) (r n - α / 2) with hle | hge
            · rw [max_eq_right hle, min_eq_right (by linarith)]
            · rw [max_eq_left hge, min_eq_left (by linarith)]; ring
          have hΔ_le : (1 - γ) * min (r n - 1 / 8) (α / 2) + γ * (r n - 1 / 8) ≤
              r n - r (n + 1) := by
            have hle_c' : r (n + 1) ≤ (1 - γ) * max (1 / 8 : ℝ) (r n - α / 2) + γ * (1 / 8) := by
              dsimp only [r, z_seq, α, γ] at hle_c ⊢
              rw [iterate_succ_apply']; exact hle_c
            rw [hmax_sub] at hle_c'; linarith
          have hmin_nn : 0 ≤ min (r n - 1 / 8) (α / 2) :=
            le_min (by linarith [henter n]) (by linarith)
          have h1mγ : 0 ≤ 1 - γ := by linarith
          have hdist_le : dist (z_seq (n + 1)) (z_seq n) ≤
              (1 - γ) * min (r n - 1 / 8) (α / 2) + γ * (r n + 1 / 8) := by
            rw [dist_eq_norm]
            dsimp only [r, z_seq, α, γ] at hle_d ⊢
            rw [iterate_succ_apply']; exact hle_d
          have hterm1 : (1 - γ) * min (r n - 1 / 8) (α / 2) ≤
              C * ((1 - γ) * min (r n - 1 / 8) (α / 2)) :=
            le_mul_of_one_le_left (mul_nonneg h1mγ hmin_nn) hC_ge1
          have hterm2 : γ * (r n + 1 / 8) ≤ γ * (C * (r n - 1 / 8)) :=
            mul_le_mul_of_nonneg_left hplus_le hγ0
          calc dist (z_seq (n + 1)) (z_seq n)
              ≤ (1 - γ) * min (r n - 1 / 8) (α / 2) + γ * (r n + 1 / 8) := hdist_le
            _ ≤ C * ((1 - γ) * min (r n - 1 / 8) (α / 2)) + γ * (C * (r n - 1 / 8)) :=
              add_le_add hterm1 hterm2
            _ = C * ((1 - γ) * min (r n - 1 / 8) (α / 2) + γ * (r n - 1 / 8)) := by ring
            _ ≤ C * (r n - r (n + 1)) := mul_le_mul_of_nonneg_left hΔ_le (by linarith)
        have htele : ∀ m k : ℕ, dist (z_seq m) (z_seq (m + k)) ≤ C * (r m - r (m + k)) := by
          intro m k
          induction k with
          | zero => simp
          | succ k ih =>
            calc dist (z_seq m) (z_seq (m + (k + 1)))
                ≤ dist (z_seq m) (z_seq (m + k)) + dist (z_seq (m + k)) (z_seq (m + k + 1)) :=
                  dist_triangle _ _ _
              _ = dist (z_seq m) (z_seq (m + k)) + dist (z_seq (m + k + 1)) (z_seq (m + k)) := by
                  rw [dist_comm (z_seq (m + k))]
              _ ≤ C * (r m - r (m + k)) + C * (r (m + k) - r (m + k + 1)) :=
                  add_le_add ih (hstep_cauchy (m + k))
              _ = C * (r m - r (m + (k + 1))) := by rw [← add_assoc]; ring
        have hcauchy : CauchySeq z_seq := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          have hC_pos : 0 < C := by linarith
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr_tend.cauchySeq (ε / C) (div_pos hε hC_pos)
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rcases le_total m n with hmn | hnm
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
            have h1 := hN m hm (m + k) (le_trans hm (Nat.le_add_right m k))
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_anti (Nat.le_add_right m k)))] at h1
            calc dist (z_seq m) (z_seq (m + k))
                ≤ C * (r m - r (m + k)) := htele m k
              _ < C * (ε / C) := mul_lt_mul_of_pos_left h1 hC_pos
              _ = ε := mul_div_cancel₀ _ hC_pos.ne'
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
            have h1 := hN n hn (n + k) (le_trans hn (Nat.le_add_right n k))
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hr_anti (Nat.le_add_right n k)))] at h1
            rw [dist_comm]
            calc dist (z_seq n) (z_seq (n + k))
                ≤ C * (r n - r (n + k)) := htele n k
              _ < C * (ε / C) := mul_lt_mul_of_pos_left h1 hC_pos
              _ = ε := mul_div_cancel₀ _ hC_pos.ne'
        obtain ⟨L, hL_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
        refine ⟨L, hL_tend⟩
  · obtain ⟨u_seq, _, hu_tend, hu0_nfix, hu_step⟩ := isLocalRepellor_discLeftApexALR
    let x_seq : ℕ → ℂ := fun n ↦ c + ((1 / 8 : ℝ) • u_seq n)
    have hx_disc : ∀ n : ℕ, ‖x_seq n - c‖ ≤ 1 / 8 := fun n ↦ by
      dsimp only [x_seq]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hnorm : ‖u_seq n‖ ≤ 1 := by rw [← hu_step n]; exact discLeftApexALR_norm_le _
      exact mul_le_of_le_one_right (by norm_num) hnorm
    have ha₀_eq : c + ((1 / 8 : ℝ) • (-1 : ℂ)) = a₀ := by dsimp only [c]; norm_num
    refine ⟨a₀, x_seq, ?_, ?_, ?_, ?_⟩
    · rw [fixedPoints_complexRadialPullALR]; exact apexOfCompacts_mem A
    · rw [← ha₀_eq]
      exact ((continuous_const.add
          ((continuous_const : Continuous (fun _ : ℂ ↦ (1 / 8 : ℝ))).smul
            continuous_id)).tendsto (-1)).comp hu_tend
    · intro hfix
      have h1 : φ (x_seq 0) = x_seq 0 := hfix.eq
      rw [hφ_on_disc _ (hx_disc 0)] at h1
      dsimp only [x_seq] at h1
      rw [add_sub_cancel_left, smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul] at h1
      exact hu0_nfix (smul_right_injective ℂ (by norm_num : (1 / 8 : ℝ) ≠ 0) (add_left_cancel h1))
    · intro n
      rw [hφ_on_disc _ (hx_disc (n + 1))]
      dsimp only [x_seq]
      rw [add_sub_cancel_left, smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul,
        hu_step n]

end ComplexRadialPull

end Papers.arxiv_2206_03244
