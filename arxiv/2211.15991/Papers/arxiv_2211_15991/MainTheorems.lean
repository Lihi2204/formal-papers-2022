module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Betsakos, Alexander Yu. Solynin,
   "Temperature on rods with Robin boundary conditions", arXiv:2211.15991,
   https://arxiv.org/abs/2211.15991. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15991.EdgeGap
public import Papers.arxiv_2211_15991.MaxOscInterval
public import Papers.arxiv_2211_15991.SingleInterval

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Main Extremal Theorems for the One-Dimensional Robin Problem

Formalizes the sharp bounds and extremal heat-source characterizations for the temperature
oscillation, fixed-spot temperature, and endpoint-referenced temperature gap, together with the
explicit half-rod unit-heating solution, from Section 1 of Dimitrios Betsakos and Alexander Yu.
Solynin, *Temperature on rods with Robin boundary conditions*
(`arXiv:2211.15991`).

## Main declarations

* **Fixed-spot temperature bounds and extremizers**:
  `Papers.arxiv_2211_15991.theorem_2_right`, `Papers.arxiv_2211_15991.theorem_2_left`,
  `Papers.arxiv_2211_15991.theorem_2`, `Papers.arxiv_2211_15991.theorem_2_of_isRobinSol`.
* **Endpoint-referenced temperature gap bounds and extremizers**:
  `Papers.arxiv_2211_15991.theorem_3_le`, `Papers.arxiv_2211_15991.theorem_3`,
  `Papers.arxiv_2211_15991.theorem_3_of_isRobinSol`.
* **Global temperature oscillation bounds and extremizers**:
  `Papers.arxiv_2211_15991.theorem_1`, `Papers.arxiv_2211_15991.theorem_1_of_isRobinSol`.
* **Half-rod unit-heating solution**:
  `Papers.arxiv_2211_15991.problem_1_crit`, `Papers.arxiv_2211_15991.problem_1`.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 1
(`lines 282–423`):
-  and equation `(1.5)` (`lines 282–296`):
  `Papers.arxiv_2211_15991.theorem_1`, `Papers.arxiv_2211_15991.theorem_1_of_isRobinSol`.
- Half-rod oscillation solution (`Problem 1`, `lines 318–343`):
  `Papers.arxiv_2211_15991.problem_1_crit`, `Papers.arxiv_2211_15991.problem_1`.
-  and equation `(1.6)` (`lines 364–388`):
  `Papers.arxiv_2211_15991.theorem_2_right`, `Papers.arxiv_2211_15991.theorem_2_left`,
  `Papers.arxiv_2211_15991.theorem_2`, `Papers.arxiv_2211_15991.theorem_2_of_isRobinSol`.
-  and equation `(1.7)` (`lines 404–423`):
  `Papers.arxiv_2211_15991.theorem_3_le`, `Papers.arxiv_2211_15991.theorem_3`,
  `Papers.arxiv_2211_15991.theorem_3_of_isRobinSol`.

## Formalization Notes

1. In `Problem 1` (`lines 329–334`), the piecewise definition of `a_g` writes overlapping branch
   conditions `0 < \alpha \le 2/(\sqrt{3}\pi)` and `\alpha \ge 2/(\sqrt{3}\pi)` (both expressions
   agree at the threshold). We use the strict cut `\alpha \le 2/(\sqrt{3}\pi)` matching
   `Papers.arxiv_2211_15991.maxOscCenter_eq_ite`.
2. In `Theorem 2` (`lines 382` and `387`), `c\alpha` is a typo for `c_\alpha`, and the right-hand
   and left-hand bounds depend on the repaired sign in `Papers.arxiv_2211_15991.maxSpotTemp`
   (`(2.4)`, `SingleInterval.lean` erratum 1). In `line 1297`, `(1.7)` is a typo for `(1.6)`.
3. In `Theorem 3` (`lines 404–423`), the source states `x_0 \in [-\pi, \pi]` and claims equality
   holds in `(1.7)` iff `f = f_e` a.e. on `[-\pi, \pi]`. At `x_0 = -\pi`, both sides of `(1.7)`
   vanish for every `f \in \mathcal{F}(m, M, s)`, so uniqueness fails there; the inequality holds on
   `[-\pi, \pi]` (`Papers.arxiv_2211_15991.theorem_3_le`) and the equality characterization holds
   on `(-\pi, \pi]` (`Papers.arxiv_2211_15991.theorem_3`). It also depends on the repaired
   `Papers.arxiv_2211_15991.maxEdgeGap` (`(3.5)`, `EdgeGap.lean` erratum 2).
4. In `Theorem 1` (`lines 282–296`), the bound and extremizer depend on the repaired
   `Papers.arxiv_2211_15991.maxOscCenter` and `Papers.arxiv_2211_15991.maxOscTheta`
   (`MaxOscInterval.lean` errata). Rather than the source's Vitali density-point and
   step-approximation argument (`lines 1122–1454`, where Lemma 5's proof has gaps), all three
   main theorems are proved directly from the Green's function bathtub inequality.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory
open scoped Pointwise

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma heat_halfLength_mem_Ioo {m M s : ℝ} (hms : m < s) (hsM : s < M) :
    Real.pi * (s - m) / (M - m) ∈ Set.Ioo 0 Real.pi := by
  have hMm : 0 < M - m := sub_pos.mpr (hms.trans hsM)
  refine ⟨div_pos (mul_pos Real.pi_pos (sub_pos.mpr hms)) hMm, ?_⟩
  rw [div_lt_iff₀ hMm]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hsM m) Real.pi_pos

private lemma mul_heat_halfLength_eq {m M s : ℝ} (hms : m < s) (hsM : s < M) :
    (M - m) * (Real.pi * (s - m) / (M - m)) = Real.pi * (s - m) := by
  have hMm : M - m ≠ 0 := (sub_pos.mpr (hms.trans hsM)).ne'
  rw [mul_div_cancel₀ _ hMm]

private lemma bathtub_unimodal {K : ℝ → ℝ} {m M s a l x₀ : ℝ} {f : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Set.Icc (-Real.pi) Real.pi))
    (hK_mono : StrictMonoOn K (Set.Icc (-Real.pi) x₀))
    (hK_anti : StrictAntiOn K (Set.Icc x₀ Real.pi))
    (hm : 0 ≤ m) (hmM : m ≤ M)
    (hl : 0 < l) (hla : -Real.pi ≤ a - l) (hua : a + l ≤ Real.pi)
    (hs : (M - m) * l = Real.pi * (s - m))
    (hx_left : a - l < x₀) (hx_right : x₀ ≤ a + l)
    (hthresh : K (a - l) = K (a + l) ∨ (a + l = Real.pi ∧ K (a - l) ≤ K (a + l)))
    (hf : IsHeatSource m M s f) :
    let f_ext : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a l).indicator 1 y
    (∫ y in Set.Icc (-Real.pi) Real.pi, K y * f y ≤
      ∫ y in Set.Icc (-Real.pi) Real.pi, K y * f_ext y) ∧
    (∫ y in Set.Icc (-Real.pi) Real.pi, K y * f y =
      ∫ y in Set.Icc (-Real.pi) Real.pi, K y * f_ext y ↔
      f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_ext) := by
  dsimp only
  let I : Set ℝ := Set.Icc (-Real.pi) Real.pi
  let f_ext : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a l).indicator 1 y
  let μ : ℝ := K (a - l)
  let g : ℝ → ℝ := fun y ↦ (K y - μ) * (f_ext y - f y)
  have hf_ext : IsHeatSource m M s f_ext :=
    isHeatSource_const_add_mul_indicator_heatInterval hm hmM hl.le hla hua hs
  have hpi : -Real.pi ≤ Real.pi := neg_pi_le_pi
  have hK_cont' : ContinuousOn K (uIcc (-Real.pi) Real.pi) := by
    rwa [uIcc_of_le hpi]
  have hf_I : IntegrableOn f I volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hf.intervalIntegrable
  have hf_ext_I : IntegrableOn f_ext I volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp hf_ext.intervalIntegrable
  have hKf_I : IntegrableOn (fun y ↦ K y * f y) I volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp
      (hf.intervalIntegrable.continuousOn_mul hK_cont')
  have hKf_ext_I : IntegrableOn (fun y ↦ K y * f_ext y) I volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp
      (hf_ext.intervalIntegrable.continuousOn_mul hK_cont')
  have hg_I : IntegrableOn g I volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpi).mp
      ((hf_ext.intervalIntegrable.sub hf.intervalIntegrable).continuousOn_mul
        (hK_cont'.sub continuousOn_const))
  have hg_int_eq :
      ∫ y in I, g y = (∫ y in I, K y * f_ext y) - (∫ y in I, K y * f y) := by
    calc
      ∫ y in I, g y
          = ∫ y in I, (K y * f_ext y - K y * f y) - (μ * f_ext y - μ * f y) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [g]; ring
      _ = (∫ y in I, K y * f_ext y - K y * f y) - (∫ y in I, μ * f_ext y - μ * f y) :=
        MeasureTheory.integral_sub (hKf_ext_I.sub hKf_I)
          ((hf_ext_I.const_mul μ).sub (hf_I.const_mul μ))
      _ = ((∫ y in I, K y * f_ext y) - (∫ y in I, K y * f y)) -
            ((∫ y in I, μ * f_ext y) - (∫ y in I, μ * f y)) := by
        rw [MeasureTheory.integral_sub hKf_ext_I hKf_I,
          MeasureTheory.integral_sub (hf_ext_I.const_mul μ) (hf_I.const_mul μ)]
      _ = (∫ y in I, K y * f_ext y) - (∫ y in I, K y * f y) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          hf_ext.integral_eq hm, hf.integral_eq hm]
        ring
  have hK_lt_or_gt : ∀ y ∈ I, y ≠ a - l → y ≠ a + l →
      (y ∈ heatInterval a l → μ < K y) ∧ (y ∉ heatInterval a l → K y < μ) := by
    intro y hy hne1 hne2
    have haL : a - l ∈ Set.Icc (-Real.pi) x₀ := ⟨hla, hx_left.le⟩
    have haR : a + l ∈ Set.Icc x₀ Real.pi := ⟨hx_right, hua⟩
    constructor
    · intro hy_in
      rw [mem_heatInterval] at hy_in
      have hy_gt : a - l < y := lt_of_le_of_ne hy_in.1 hne1.symm
      have hy_lt : y < a + l := lt_of_le_of_ne hy_in.2 hne2
      rcases le_or_gt y x₀ with hyx | hyx
      · exact hK_mono haL ⟨hy.1, hyx⟩ hy_gt
      · have hle_mu : μ ≤ K (a + l) := hthresh.elim le_of_eq fun h ↦ h.2
        exact hle_mu.trans_lt (hK_anti ⟨hyx.le, hy.2⟩ haR hy_lt)
    · intro hy_out
      rw [mem_heatInterval, not_and_or, not_le, not_le] at hy_out
      rcases hy_out with hy_lt | hy_gt
      · exact hK_mono ⟨hy.1, hy_lt.le.trans hx_left.le⟩ haL hy_lt
      · have hpi_or : K (a - l) = K (a + l) := by
          rcases hthresh with h | ⟨hapi, _⟩
          · exact h
          · exfalso; linarith [hy.2]
        have hlt := hK_anti haR ⟨hx_right.trans hy_gt.le, hy.2⟩ hy_gt
        rwa [← hpi_or] at hlt
  have hne1 : ∀ᵐ y ∂volume.restrict I, y ≠ a - l :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hne2 : ∀ᵐ y ∂volume.restrict I, y ≠ a + l :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hg_ae : ∀ᵐ y ∂volume.restrict I, 0 ≤ g y ∧ (g y = 0 ↔ f y = f_ext y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne1, hne2, hf.ae_bounds]
      with y hy h1 h2 hbd
    obtain ⟨hpos_in, hneg_out⟩ := hK_lt_or_gt y hy h1 h2
    by_cases hy_in : y ∈ heatInterval a l
    · have hKpos : 0 < K y - μ := sub_pos.mpr (hpos_in hy_in)
      have hfext_y : f_ext y = M := by
        dsimp only [f_ext]
        rw [Set.indicator_of_mem hy_in, Pi.one_apply, mul_one]
        ring
      have hdiff_nn : 0 ≤ f_ext y - f y := by linarith [hbd.2]
      refine ⟨mul_nonneg hKpos.le hdiff_nn, ?_⟩
      dsimp only [g]
      rw [mul_eq_zero, or_iff_right hKpos.ne', sub_eq_zero, eq_comm]
    · have hKneg : K y - μ < 0 := sub_neg.mpr (hneg_out hy_in)
      have hfext_y : f_ext y = m := by
        dsimp only [f_ext]
        rw [Set.indicator_of_notMem hy_in, mul_zero, add_zero]
      have hdiff_np : f_ext y - f y ≤ 0 := by linarith [hbd.1]
      refine ⟨mul_nonneg_of_nonpos_of_nonpos hKneg.le hdiff_np, ?_⟩
      dsimp only [g]
      rw [mul_eq_zero, or_iff_right hKneg.ne, sub_eq_zero, eq_comm]
  have hg_nonneg : ∀ᵐ y ∂volume.restrict I, 0 ≤ g y := hg_ae.mono fun _ h ↦ h.1
  have h_nonneg_int : 0 ≤ ∫ y in I, g y := MeasureTheory.integral_nonneg_of_ae hg_nonneg
  refine ⟨by linarith [hg_int_eq], ?_⟩
  rw [eq_comm (a := ∫ y in I, K y * f y), ← sub_eq_zero, ← hg_int_eq,
    MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_I]
  constructor
  · intro hg0
    filter_upwards [hg0, hg_ae] with y hy0 hy_eq
    exact hy_eq.2.mp hy0
  · intro hff
    filter_upwards [hff, hg_ae] with y hy_eq h_iff
    exact h_iff.2.mpr hy_eq

/-! ### Fixed-spot temperature bounds and extremizers -/

/-- Sharp upper bound and extremal characterization for `robinSol α f x₀` at a fixed spot
`x₀ ∈ [0, π]` over admissible heat sources `IsHeatSource m M s f`. -/
theorem theorem_2_right {α m M s x₀ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hf : IsHeatSource m M s f) :
    let l := Real.pi * (s - m) / (M - m)
    let a_m := maxSpotCenter α x₀ l
    let f_pos : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_m l).indicator 1 y
    robinSol α f x₀ ≤ unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l ∧
      (robinSol α f x₀ = unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_pos) := by
  intro l a_m f_pos
  have hl : l ∈ Set.Ioo 0 Real.pi := heat_halfLength_mem_Ioo hms hsM
  have hs : (M - m) * l = Real.pi * (s - m) := mul_heat_halfLength_eq hms hsM
  have hmM : m ≤ M := (hms.trans hsM).le
  have hx₀_Icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hx₀.1], hx₀.2⟩
  have ham_mem : a_m ∈ Set.Icc (-Real.pi + l) (Real.pi - l) :=
    maxSpotCenter_mem_Icc hα hx₀ hl
  have hthresh : robinGreen α x₀ (a_m - l) = robinGreen α x₀ (a_m + l) ∨
      (a_m + l = Real.pi ∧ robinGreen α x₀ (a_m - l) ≤ robinGreen α x₀ (a_m + l)) := by
    by_cases hlt : x₀ * (1 - l * robinParam α) < Real.pi - l
    · exact Or.inl (robinGreen_maxSpotCenter_sub_eq hα hx₀ hl hlt)
    · have hle : Real.pi - l ≤ x₀ * (1 - l * robinParam α) := le_of_not_gt hlt
      have ham_eq : a_m = Real.pi - l := by
        dsimp only [a_m]; rw [maxSpotCenter_def, min_eq_right hle]
      right
      refine ⟨by linarith, ?_⟩
      rw [ham_eq, show Real.pi - l - l = Real.pi - 2 * l by ring,
        show Real.pi - l + l = Real.pi by ring]
      exact robinGreen_maxSpotCenter_pi_ge hα hx₀ hl hle
  have hK_cont : ContinuousOn (fun y ↦ robinGreen α x₀ y) (Set.Icc (-Real.pi) Real.pi) :=
    ((continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)).continuousOn
  have hbat := bathtub_unimodal hK_cont
    (strictMonoOn_robinGreen_left hα hx₀_Icc)
    (strictAntiOn_robinGreen_right hα hx₀_Icc)
    hm hmM hl.1 (by linarith [ham_mem.1]) (by linarith [ham_mem.2]) hs
    (maxSpotCenter_sub_lt_x₀ hα hx₀ hl) (x₀_le_maxSpotCenter_add hα hx₀ hl) hthresh hf
  dsimp only at hbat
  have hf_pos_is : IsHeatSource m M s f_pos :=
    isHeatSource_const_add_mul_indicator_heatInterval hm hmM hl.1.le
      (by linarith [ham_mem.1]) (by linarith [ham_mem.2]) hs
  have hf_pos_eval :
      robinSol α f_pos x₀ = unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l := by
    have hfun : f_pos = fun y ↦ m * (1 : ℝ) + (M - m) * (heatInterval a_m l).indicator 1 y := by
      ext y; dsimp only [f_pos]; ring
    have hind_int : IntervalIntegrable ((heatInterval a_m l).indicator (1 : ℝ → ℝ))
        volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi, heatInterval_def]
      refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Icc])
        (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Icc (a_m - l) (a_m + l) <;> simp [hy]
    rw [hfun, robinSol_const_mul_add_const_mul α m (M - m) intervalIntegrable_const hind_int x₀,
      ← unitRodTemp_eq_robinSol_one hα hx₀_Icc, ← spotTempFn_def,
      spotTempFn_maxSpotCenter_eq_maxSpotTemp hα hx₀ hl, mul_comm m (unitRodTemp α x₀)]
  rw [← robinSol_eq_setIntegral_Icc, ← robinSol_eq_setIntegral_Icc, hf_pos_eval] at hbat
  exact hbat

/-- Sharp lower bound and extremal characterization for `robinSol α f x₀` at a fixed spot
`x₀ ∈ [0, π]` over admissible heat sources `IsHeatSource m M s f`. -/
theorem theorem_2_left {α m M s x₀ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hf : IsHeatSource m M s f) :
    let l_neg := Real.pi - Real.pi * (s - m) / (M - m)
    let a_neg := maxSpotCenter α x₀ l_neg
    let f_neg : ℝ → ℝ := fun y ↦ M - (M - m) * (heatInterval a_neg l_neg).indicator 1 y
    unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg ≤ robinSol α f x₀ ∧
      (unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg = robinSol α f x₀ ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_neg) := by
  intro l_neg a_neg f_neg
  have hMm : M - m ≠ 0 := (sub_pos.mpr (hms.trans hsM)).ne'
  have hl_eq : Real.pi * (m + M - s - m) / (M - m) = l_neg := by
    dsimp only [l_neg]
    field_simp [hMm]
    ring
  have hx₀_Icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hx₀.1], hx₀.2⟩
  have hcomp := theorem_2_right hα hm (by linarith : m < m + M - s)
    (by linarith : m + M - s < M) hx₀ (hf.complement hm)
  dsimp only at hcomp
  rw [hl_eq] at hcomp
  have hg_sol :
      robinSol α (fun y ↦ m + M - f y) x₀ = (m + M) * unitRodTemp α x₀ - robinSol α f x₀ := by
    have hsub : (fun y ↦ m + M - f y) = (fun _ ↦ m + M) - f := rfl
    have hsmul : (fun _ : ℝ ↦ m + M) = (m + M) • (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext y; simp
    rw [hsub, robinSol_sub α intervalIntegrable_const hf.intervalIntegrable x₀,
      hsmul, robinSol_smul, ← unitRodTemp_eq_robinSol_one hα hx₀_Icc]
  rw [hg_sol] at hcomp
  refine ⟨by linarith [hcomp.1], ?_⟩
  have hiff_eq :
      unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg = robinSol α f x₀ ↔
        (m + M) * unitRodTemp α x₀ - robinSol α f x₀ =
          unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l_neg := by
    constructor <;> intro h <;> linarith
  rw [hiff_eq, hcomp.2]
  constructor <;> intro hae <;> filter_upwards [hae] with y hy <;> dsimp only [f_neg] at hy ⊢ <;>
    linarith

/-- Sharp two-sided bounds and extremal characterizations for `robinSol α f x₀` at a fixed spot
`x₀ ∈ [0, π]` over admissible heat sources `IsHeatSource m M s f`. -/
theorem theorem_2 {α m M s x₀ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hf : IsHeatSource m M s f) :
    let l := Real.pi * (s - m) / (M - m)
    let l_neg := Real.pi - l
    let a_m := maxSpotCenter α x₀ l
    let a_neg := maxSpotCenter α x₀ l_neg
    let f_pos : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_m l).indicator 1 y
    let f_neg : ℝ → ℝ := fun y ↦ M - (M - m) * (heatInterval a_neg l_neg).indicator 1 y
    (unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg ≤ robinSol α f x₀ ∧
      robinSol α f x₀ ≤ unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l) ∧
    (unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg = robinSol α f x₀ ↔
      f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_neg) ∧
    (robinSol α f x₀ = unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l ↔
      f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_pos) := by
  have hL := theorem_2_left hα hm hms hsM hx₀ hf
  have hR := theorem_2_right hα hm hms hsM hx₀ hf
  exact ⟨⟨hL.1, hR.1⟩, hL.2, hR.2⟩

/-- Fixed-spot temperature bounds and extremal characterizations for any classical Robin solution
`IsRobinSol α f u` at `x₀ ∈ [0, π]`. -/
theorem theorem_2_of_isRobinSol {α m M s x₀ : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hx₀ : x₀ ∈ Set.Icc 0 Real.pi) (hf : IsHeatSource m M s f)
    (hu : IsRobinSol α f u) :
    let l := Real.pi * (s - m) / (M - m)
    let l_neg := Real.pi - l
    let a_m := maxSpotCenter α x₀ l
    let a_neg := maxSpotCenter α x₀ l_neg
    let f_pos : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_m l).indicator 1 y
    let f_neg : ℝ → ℝ := fun y ↦ M - (M - m) * (heatInterval a_neg l_neg).indicator 1 y
    (unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg ≤ u x₀ ∧
      u x₀ ≤ unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l) ∧
    (unitRodTemp α x₀ * M - (M - m) * maxSpotTemp α x₀ l_neg = u x₀ ↔
      f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_neg) ∧
    (u x₀ = unitRodTemp α x₀ * m + (M - m) * maxSpotTemp α x₀ l ↔
      f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_pos) := by
  have hx₀_Icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hx₀.1], hx₀.2⟩
  have heq : u x₀ = robinSol α f x₀ :=
    eqOn_robinSol_of_isRobinSol hα hf.intervalIntegrable hu hx₀_Icc
  dsimp only
  rw [heq]
  exact theorem_2 hα hm hms hsM hx₀ hf

/-! ### Endpoint-referenced temperature gap bounds and extremizers -/

private lemma robinSol_extremal_sub_neg_pi {α m M s x₀ a : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    let l := Real.pi * (s - m) / (M - m)
    let f_a : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a l).indicator 1 y
    robinSol α f_a x₀ - robinSol α f_a (-Real.pi) =
      m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * edgeGapFn α x₀ l a := by
  intro l f_a
  have hpi_mem : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨le_rfl, neg_pi_le_pi⟩
  have hind_int : IntervalIntegrable ((heatInterval a l).indicator (1 : ℝ → ℝ))
      volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi, heatInterval_def]
    refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Icc])
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Icc (a - l) (a + l) <;> simp [hy]
  have hfun : f_a = fun y ↦ m * (1 : ℝ) + (M - m) * (heatInterval a l).indicator 1 y := by
    ext y; dsimp only [f_a]; ring
  rw [hfun, robinSol_const_mul_add_const_mul α m (M - m) intervalIntegrable_const hind_int x₀,
    robinSol_const_mul_add_const_mul α m (M - m) intervalIntegrable_const hind_int (-Real.pi),
    ← unitRodTemp_eq_robinSol_one hα hx₀, ← unitRodTemp_eq_robinSol_one hα hpi_mem, edgeGapFn_def]
  ring

/-- Sharp upper bound and extremal characterization for the endpoint-referenced temperature gap
`robinSol α f x₀ - robinSol α f (-π)` for `x₀ ∈ (-π, π]` over `IsHeatSource m M s f`. -/
theorem theorem_3 {α m M s x₀ : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s)
    (hsM : s < M) (hf : IsHeatSource m M s f) :
    let l := Real.pi * (s - m) / (M - m)
    let a_e := edgeGapCenter α x₀ l
    let f_e : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_e l).indicator 1 y
    robinSol α f x₀ - robinSol α f (-Real.pi) ≤
        m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x₀ l ∧
      (robinSol α f x₀ - robinSol α f (-Real.pi) =
          m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x₀ l ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_e) := by
  intro l a_e f_e
  have hl : l ∈ Set.Ioo 0 Real.pi := heat_halfLength_mem_Ioo hms hsM
  have hs : (M - m) * l = Real.pi * (s - m) := mul_heat_halfLength_eq hms hsM
  have hmM : m ≤ M := (hms.trans hsM).le
  have hx₀_Icc : x₀ ∈ Set.Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self hx₀
  have hae_mem : a_e ∈ Set.Icc (-Real.pi + l) (Real.pi - l) :=
    edgeGapCenter_mem_Icc hα hl hx₀_Icc
  let K : ℝ → ℝ := fun y ↦ robinGreen α x₀ y - robinGreen α (-Real.pi) y
  have hK_cont : ContinuousOn K (Set.Icc (-Real.pi) Real.pi) :=
    (((continuous_robinGreen α).comp (continuous_const.prodMk continuous_id)).sub
      ((continuous_robinGreen α).comp (continuous_const.prodMk continuous_id))).continuousOn
  have hthresh : K (a_e - l) = K (a_e + l) ∨
      (a_e + l = Real.pi ∧ K (a_e - l) ≤ K (a_e + l)) := by
    by_cases hlt : x₀ + l - l * robinParam α * (Real.pi + x₀) < Real.pi - l
    · exact Or.inl (robinGreen_sub_edgeGapCenter_eq hα hl hx₀ hlt)
    · have hle : Real.pi - l ≤ x₀ + l - l * robinParam α * (Real.pi + x₀) := le_of_not_gt hlt
      have hae_eq : a_e = Real.pi - l := (edgeGapCenter_eq_pi_sub_iff α x₀ l).mpr hle
      right
      refine ⟨by linarith, ?_⟩
      dsimp only [K]
      rw [hae_eq, show Real.pi - l - l = Real.pi - 2 * l by ring,
        show Real.pi - l + l = Real.pi by ring]
      exact robinGreen_sub_edgeGapCenter_pi_ge hα hl hx₀ hle
  have hbat := bathtub_unimodal hK_cont
    (strictMonoOn_robinGreen_sub_left hα hx₀)
    (strictAntiOn_robinGreen_sub_right hα hx₀)
    hm hmM hl.1 (by linarith [hae_mem.1]) (by linarith [hae_mem.2]) hs
    (edgeGapCenter_sub_lt hα hl hx₀) (le_edgeGapCenter_add hα hl hx₀) hthresh hf
  dsimp only at hbat
  have hf_e_is : IsHeatSource m M s f_e :=
    isHeatSource_const_add_mul_indicator_heatInterval hm hmM hl.1.le
      (by linarith [hae_mem.1]) (by linarith [hae_mem.2]) hs
  have h_split : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (-Real.pi) Real.pi →
      ∫ y in Set.Icc (-Real.pi) Real.pi, K y * g y = robinSol α g x₀ - robinSol α g (-Real.pi) := by
    intro g hg
    have hg1 := (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi).mp
      (intervalIntegrable_robinGreen_mul α hg x₀)
    have hg2 := (intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi).mp
      (intervalIntegrable_robinGreen_mul α hg (-Real.pi))
    have hfun : (fun y ↦ K y * g y) =
        fun y ↦ robinGreen α x₀ y * g y - robinGreen α (-Real.pi) y * g y := by
      ext y; dsimp only [K]; ring
    rw [hfun, MeasureTheory.integral_sub hg1 hg2,
      ← robinSol_eq_setIntegral_Icc, ← robinSol_eq_setIntegral_Icc]
  have hf_e_eval :
      robinSol α f_e x₀ - robinSol α f_e (-Real.pi) =
        m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x₀ l := by
    rw [robinSol_extremal_sub_neg_pi hα hx₀_Icc,
      edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl hx₀_Icc]
  rw [h_split hf.intervalIntegrable, h_split hf_e_is.intervalIntegrable, hf_e_eval] at hbat
  exact hbat

/-- Upper bound for the endpoint-referenced temperature gap `robinSol α f x₀ - robinSol α f (-π)`
holding on the full closed rod `x₀ ∈ [-π, π]`. -/
theorem theorem_3_le {α m M s x₀ : ℝ} {f : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s)
    (hsM : s < M) (hf : IsHeatSource m M s f) :
    robinSol α f x₀ - robinSol α f (-Real.pi) ≤
      m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) +
        (M - m) * maxEdgeGap α x₀ (Real.pi * (s - m) / (M - m)) := by
  rcases eq_or_lt_of_le hx₀.1 with rfl | hgt
  · have hl := heat_halfLength_mem_Ioo hms hsM
    rw [sub_self, sub_self, mul_zero, zero_add, maxEdgeGap_neg_pi α hl.2.le, mul_zero]
  · exact (theorem_3 ⟨hgt, hx₀.2⟩ hα hm hms hsM hf).1

/-- Endpoint-referenced temperature gap bound and extremal characterization for any classical Robin
solution `IsRobinSol α f u` at `x₀ ∈ (-π, π]`. -/
theorem theorem_3_of_isRobinSol {α m M s x₀ : ℝ} {f u : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (-Real.pi) Real.pi) (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s)
    (hsM : s < M) (hf : IsHeatSource m M s f) (hu : IsRobinSol α f u) :
    let l := Real.pi * (s - m) / (M - m)
    let a_e := edgeGapCenter α x₀ l
    let f_e : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_e l).indicator 1 y
    u x₀ - u (-Real.pi) ≤
        m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x₀ l ∧
      (u x₀ - u (-Real.pi) =
          m * (unitRodTemp α x₀ - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x₀ l ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_e) := by
  have heq := eqOn_robinSol_of_isRobinSol hα hf.intervalIntegrable hu
  have hpi_mem : -Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨le_rfl, neg_pi_le_pi⟩
  dsimp only
  rw [heq (Ioc_subset_Icc_self hx₀), heq hpi_mem]
  exact theorem_3 hx₀ hα hm hms hsM hf

/-! ### Global temperature oscillation bounds and extremizers -/

private lemma rodOsc_robinSol_extremal {α m M s a : ℝ} (hms : m < s) (hsM : s < M) :
    let l := Real.pi * (s - m) / (M - m)
    let δ := m / (M - m)
    let f_a : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a l).indicator 1 y
    rodOsc (robinSol α f_a) = (M - m) * rodOsc (bgSol α δ a l) := by
  intro l δ f_a
  have hMm : 0 < M - m := sub_pos.mpr (hms.trans hsM)
  have hsmul : f_a = (M - m) • bgSource δ a l := by
    ext y
    dsimp only [f_a, δ]
    rw [Pi.smul_apply, smul_eq_mul, bgSource_apply, mul_add, mul_div_cancel₀ _ hMm.ne']
  have hsol : robinSol α f_a = fun x ↦ (M - m) * bgSol α δ a l x := by
    ext x
    rw [hsmul, robinSol_smul, bgSol_def]
  rw [hsol, rodOsc_const_mul, abs_of_pos hMm]

private lemma ae_eq_Icc_comp_neg {f g : ℝ → ℝ}
    (h : (fun x ↦ f (-x)) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g) :
    f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] (fun x ↦ g (-x)) := by
  have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
  have hae : ∀ᵐ x, x ∈ Set.Icc (-Real.pi) Real.pi → f (-x) = g x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp h
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx hmem
  have hres := hx ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  rwa [neg_neg] at hres

private lemma theorem_1_of_left_le_right {α m M s : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hf : IsHeatSource m M s f)
    (h_end : robinSol α f (-Real.pi) ≤ robinSol α f Real.pi) :
    let l := Real.pi * (s - m) / (M - m)
    let δ := m / (M - m)
    let a_g := maxOscCenter α l δ
    let f₀ : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_g l).indicator 1 y
    rodOsc (robinSol α f) ≤ (M - m) * maxOscTheta α l δ ∧
      (rodOsc (robinSol α f) = (M - m) * maxOscTheta α l δ →
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f₀ ∨
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] (fun x ↦ f₀ (-x))) := by
  intro l δ a_g f₀
  have hMm : 0 < M - m := sub_pos.mpr (hms.trans hsM)
  have hl : l ∈ Set.Ioo 0 Real.pi := heat_halfLength_mem_Ioo hms hsM
  have hs : (M - m) * l = Real.pi * (s - m) := mul_heat_halfLength_eq hms hsM
  have hδ : 0 ≤ δ := div_nonneg hm hMm.le
  have hmin : IsMinOn (robinSol α f) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) := by
    intro x hx
    have hpt := min_endpoint_le_robinSol hα hf.intervalIntegrable (hf.ae_nonneg hm) hx
    rwa [min_eq_left h_end] at hpt
  obtain ⟨x_max, hx_max, hmax⟩ := exists_isMaxOn_robinSol hα hf.intervalIntegrable
  have hosc_eq : rodOsc (robinSol α f) = robinSol α f x_max - robinSol α f (-Real.pi) :=
    rodOsc_eq_sub hx_max hmax ⟨le_rfl, neg_pi_le_pi⟩ hmin
  rcases eq_or_lt_of_le hx_max.1 with h_eq | h_gt
  · have hosc_zero : rodOsc (robinSol α f) = 0 := by rw [hosc_eq, h_eq, sub_self]
    have hpos : 0 < (M - m) * maxOscTheta α l δ :=
      mul_pos hMm (maxOscTheta_pos hα hl hδ)
    exact ⟨by linarith, fun h ↦ absurd h (by linarith)⟩
  · have hx_ioc : x_max ∈ Set.Ioc (-Real.pi) Real.pi := ⟨h_gt, hx_max.2⟩
    let a_e := edgeGapCenter α x_max l
    let f_e : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_e l).indicator 1 y
    have hae_mem : a_e ∈ Set.Icc (-Real.pi + l) (Real.pi - l) :=
      edgeGapCenter_mem_Icc hα hl hx_max
    have hf_e_is : IsHeatSource m M s f_e :=
      isHeatSource_const_add_mul_indicator_heatInterval hm (hms.trans hsM).le hl.1.le
        (by linarith [hae_mem.1]) (by linarith [hae_mem.2]) hs
    have hthm3 := theorem_3 hx_ioc hα hm hms hsM hf
    dsimp only at hthm3
    have hstep1 :
        rodOsc (robinSol α f) ≤
          m * (unitRodTemp α x_max - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x_max l :=
      hosc_eq ▸ hthm3.1
    have hstep2 :
        m * (unitRodTemp α x_max - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x_max l =
          robinSol α f_e x_max - robinSol α f_e (-Real.pi) := by
      rw [robinSol_extremal_sub_neg_pi hα hx_max,
        edgeGapFn_edgeGapCenter_eq_maxEdgeGap hα hl hx_max]
    have hstep3 : robinSol α f_e x_max - robinSol α f_e (-Real.pi) ≤ rodOsc (robinSol α f_e) :=
      sub_le_rodOsc (continuousOn_robinSol hα hf_e_is.intervalIntegrable) hx_max
        ⟨le_rfl, neg_pi_le_pi⟩
    have hstep4 : rodOsc (robinSol α f_e) = (M - m) * rodOsc (bgSol α δ a_e l) :=
      rodOsc_robinSol_extremal hms hsM
    have hstep5 : (M - m) * rodOsc (bgSol α δ a_e l) ≤ (M - m) * maxOscTheta α l δ :=
      mul_le_mul_of_nonneg_left (rodOsc_bgSol_le_maxOscTheta_full hα hδ hl a_e hae_mem) hMm.le
    refine ⟨by linarith, fun heq_osc ↦ ?_⟩
    have heq_3 :
        robinSol α f x_max - robinSol α f (-Real.pi) =
          m * (unitRodTemp α x_max - unitRodTemp α (-Real.pi)) + (M - m) * maxEdgeGap α x_max l :=
      by linarith [hosc_eq, hthm3.1]
    have hfe_ae : f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f_e := hthm3.2.mp heq_3
    have heq_theta : rodOsc (bgSol α δ a_e l) = maxOscTheta α l δ :=
      mul_left_cancel₀ hMm.ne' (by linarith [hstep1, hstep2, hstep3, hstep4, hstep5])
    rcases (rodOsc_bgSol_eq_maxOscTheta_iff_full hα hδ hl hae_mem).mp heq_theta with
      ha_pos | ha_neg
    · left
      have hfun : f_e = f₀ := by
        ext y
        dsimp only [f_e, f₀]
        rw [ha_pos]
      rwa [← hfun]
    · right
      have hfun : f_e = fun x ↦ f₀ (-x) := by
        ext y
        dsimp only [f_e, f₀]
        have hmem : y ∈ heatInterval a_e l ↔ -y ∈ heatInterval a_g l := by
          rw [ha_neg, neg_mem_heatInterval]
        by_cases hy : y ∈ heatInterval a_e l
        · simp [hy, hmem.mp hy]
        · simp [hy, mt hmem.mpr hy]
      rwa [← hfun]

/-- Sharp upper bound and extremal characterization for the temperature oscillation
`rodOsc (robinSol α f)` over admissible heat sources `IsHeatSource m M s f`. -/
theorem theorem_1 {α m M s : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hf : IsHeatSource m M s f) :
    let l := Real.pi * (s - m) / (M - m)
    let δ := m / (M - m)
    let a_g := maxOscCenter α l δ
    let f₀ : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_g l).indicator 1 y
    rodOsc (robinSol α f) ≤ (M - m) * maxOscTheta α l δ ∧
      (rodOsc (robinSol α f) = (M - m) * maxOscTheta α l δ ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f₀ ∨
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] (fun x ↦ f₀ (-x))) := by
  intro l δ a_g f₀
  have hMm : 0 < M - m := sub_pos.mpr (hms.trans hsM)
  have hl : l ∈ Set.Ioo 0 Real.pi := heat_halfLength_mem_Ioo hms hsM
  have hδ : 0 ≤ δ := div_nonneg hm hMm.le
  have hf₀_osc : rodOsc (robinSol α f₀) = (M - m) * maxOscTheta α l δ := by
    have h1 : rodOsc (robinSol α f₀) = (M - m) * rodOsc (bgSol α δ a_g l) :=
      rodOsc_robinSol_extremal hms hsM
    rw [h1, rodOsc_bgSol_maxOscCenter hα hl hδ]
  have h_le_and_imp :
      rodOsc (robinSol α f) ≤ (M - m) * maxOscTheta α l δ ∧
      (rodOsc (robinSol α f) = (M - m) * maxOscTheta α l δ →
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f₀ ∨
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] (fun x ↦ f₀ (-x))) := by
    rcases le_total (robinSol α f (-Real.pi)) (robinSol α f Real.pi) with h_lr | h_rl
    · exact theorem_1_of_left_le_right hα hm hms hsM hf h_lr
    · let f_refl : ℝ → ℝ := fun y ↦ f (-y)
      have hsol_refl : robinSol α f_refl = fun x ↦ robinSol α f (-x) := by
        ext x; exact robinSol_comp_neg α f x
      have hosc_refl : rodOsc (robinSol α f_refl) = rodOsc (robinSol α f) := by
        rw [hsol_refl, rodOsc_comp_neg]
      have hend_refl : robinSol α f_refl (-Real.pi) ≤ robinSol α f_refl Real.pi := by
        rw [hsol_refl]; simpa using h_rl
      have hmain := theorem_1_of_left_le_right hα hm hms hsM hf.comp_neg hend_refl
      dsimp only at hmain
      rw [hosc_refl] at hmain
      refine ⟨hmain.1, fun heq ↦ ?_⟩
      rcases hmain.2 heq with h1 | h2
      · right; exact ae_eq_Icc_comp_neg h1
      · left
        have hcomp := ae_eq_Icc_comp_neg h2
        simpa [neg_neg] using hcomp
  refine ⟨h_le_and_imp.1, ⟨h_le_and_imp.2, ?_⟩⟩
  rintro (h1 | h2)
  · have hsol : robinSol α f = robinSol α f₀ := funext fun x ↦ robinSol_congr_ae α h1 x
    rw [hsol, hf₀_osc]
  · have hsol : robinSol α f = fun x ↦ robinSol α f₀ (-x) := by
      ext x
      rw [robinSol_congr_ae α h2 x, robinSol_comp_neg]
    rw [hsol, rodOsc_comp_neg, hf₀_osc]

/-- Temperature oscillation bound and extremal characterization for any classical Robin solution
`IsRobinSol α f u`. -/
theorem theorem_1_of_isRobinSol {α m M s : ℝ} {f u : ℝ → ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hms : m < s) (hsM : s < M)
    (hf : IsHeatSource m M s f) (hu : IsRobinSol α f u) :
    let l := Real.pi * (s - m) / (M - m)
    let δ := m / (M - m)
    let a_g := maxOscCenter α l δ
    let f₀ : ℝ → ℝ := fun y ↦ m + (M - m) * (heatInterval a_g l).indicator 1 y
    rodOsc u ≤ (M - m) * maxOscTheta α l δ ∧
      (rodOsc u = (M - m) * maxOscTheta α l δ ↔
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] f₀ ∨
        f =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] (fun x ↦ f₀ (-x))) := by
  have himg : u '' Set.Icc (-Real.pi) Real.pi = robinSol α f '' Set.Icc (-Real.pi) Real.pi :=
    (eqOn_robinSol_of_isRobinSol hα hf.intervalIntegrable hu).image_eq
  have hosc : rodOsc u = rodOsc (robinSol α f) := by
    rw [rodOsc_def, rodOsc_def, himg]
  dsimp only
  rw [hosc]
  exact theorem_1 hα hm hms hsM hf

/-! ### Half-rod unit-heating solution -/

/-- Explicit critical Robin parameter `2 / (√3 * π)` and piecewise optimal interval center for
uniform unit heating on a half-rod (`l = π / 2`, `δ = 0`). -/
theorem problem_1_crit {α : ℝ} (hα : 0 < α) :
    maxOscAlphaCrit (Real.pi / 2) 0 = 2 / (Real.sqrt 3 * Real.pi) ∧
    maxOscCenter α (Real.pi / 2) 0 =
      (if α ≤ 2 / (Real.sqrt 3 * Real.pi) then Real.pi / 2
      else (Real.pi / 2) /
        ((1 + α * Real.pi) * (Real.pi * robinParam α - Real.pi ^ 2 * robinParam α ^ 2 / 4))) ∧
    (α ≤ 2 / (Real.sqrt 3 * Real.pi) →
      heatInterval (maxOscCenter α (Real.pi / 2) 0) (Real.pi / 2) = Set.Icc 0 Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hlt_crit : (0 : ℝ) * (Real.pi - Real.pi / 2) < (1 + 0) * (Real.pi / 2) := by
    linarith [Real.pi_pos]
  have hcrit : maxOscAlphaCrit (Real.pi / 2) 0 = 2 / (Real.sqrt 3 * Real.pi) := by
    rw [maxOscAlphaCrit_of_lt hlt_crit, maxOscAlphaRoot_def]
    have hrad :
        Real.sqrt ((1 + 0) * (Real.pi ^ 2 * 0 + 9 * Real.pi ^ 2 -
          16 * Real.pi * (Real.pi / 2) + 8 * (Real.pi / 2) ^ 2)) = Real.sqrt 3 * Real.pi := by
      rw [show (1 + (0 : ℝ)) * (Real.pi ^ 2 * 0 + 9 * Real.pi ^ 2 -
          16 * Real.pi * (Real.pi / 2) + 8 * (Real.pi / 2) ^ 2) = 3 * Real.pi ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
    rw [hrad]
    have hnum :
        -2 * Real.pi ^ 2 * 0 + 3 * Real.pi * 0 * (Real.pi / 2) - Real.pi * (Real.pi / 2) +
          2 * (Real.pi / 2) ^ 2 + Real.pi / 2 * (Real.sqrt 3 * Real.pi) =
          Real.sqrt 3 * Real.pi ^ 2 / 2 := by ring
    have hden :
        2 * (Real.pi ^ 3 * 0 - Real.pi ^ 2 * 0 * (Real.pi / 2) +
          2 * Real.pi ^ 2 * (Real.pi / 2) - 3 * Real.pi * (Real.pi / 2) ^ 2 +
          (Real.pi / 2) ^ 3) = 3 * Real.pi ^ 3 / 4 := by ring
    rw [hnum, hden]
    field_simp [hpi, hsqrt3]
    rw [hsq3]
    ring
  have hcenter :
      maxOscCenter α (Real.pi / 2) 0 =
        if α ≤ 2 / (Real.sqrt 3 * Real.pi) then Real.pi / 2
        else (Real.pi / 2) /
          ((1 + α * Real.pi) *
            (Real.pi * robinParam α - Real.pi ^ 2 * robinParam α ^ 2 / 4)) := by
    rw [maxOscCenter_eq_ite hα hl le_rfl, hcrit]
    simp only [hlt_crit, true_and]
    split_ifs with h
    · ring
    · rw [maxOscCandCenter_def]
      ring_nf
  refine ⟨hcrit, hcenter, fun hle ↦ ?_⟩
  rw [hcenter, ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot, heatInterval_def]
  simp only [sub_self]
  congr 1
  ring

private lemma ae_eq_set_iff_indicator_ae_eq_Icc {A B : Set ℝ}
    (hA : A ⊆ Set.Icc (-Real.pi) Real.pi) (hB : B ⊆ Set.Icc (-Real.pi) Real.pi) :
    A.indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] B.indicator 1 ↔
      A =ᵐ[volume] B := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc, ae_eq_set,
    measure_eq_zero_iff_ae_notMem, measure_eq_zero_iff_ae_notMem, ← Filter.eventually_and]
  have hpt : ∀ x, (x ∈ Set.Icc (-Real.pi) Real.pi →
      A.indicator (1 : ℝ → ℝ) x = B.indicator 1 x) ↔ (x ∉ A \ B ∧ x ∉ B \ A) := by
    intro x
    by_cases hxI : x ∈ Set.Icc (-Real.pi) Real.pi
    · by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxI, hxA, hxB]
    · have hxA : x ∉ A := fun h ↦ hxI (hA h)
      have hxB : x ∉ B := fun h ↦ hxI (hB h)
      simp [hxI, hxA, hxB]
  constructor <;> intro h <;> filter_upwards [h] with x hx
  · exact (hpt x).mp hx
  · exact (hpt x).mpr hx

/-- Solution to the half-rod unit-heating oscillation problem: for any null-measurable
`E ⊆ [-π, π]` of measure `π`, `rodOsc (robinSol α (E.indicator 1))` is maximized uniquely up to
null sets by `E_star = I(maxOscCenter α (π/2) 0, π/2)` and its reflection `-E_star`. -/
theorem problem_1 {α : ℝ} (hα : 0 < α) {E : Set ℝ}
    (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (-Real.pi) Real.pi)
    (hE_vol : volume.real E = Real.pi) :
    let E_star := heatInterval (maxOscCenter α (Real.pi / 2) 0) (Real.pi / 2)
    E_star ⊆ Set.Icc (-Real.pi) Real.pi ∧
    volume.real E_star = Real.pi ∧
    rodOsc (robinSol α (E.indicator 1)) ≤ rodOsc (robinSol α (E_star.indicator 1)) ∧
    (rodOsc (robinSol α (E.indicator 1)) = rodOsc (robinSol α (E_star.indicator 1)) ↔
      E =ᵐ[volume] E_star ∨ E =ᵐ[volume] -E_star) := by
  intro E_star
  have hl : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have ha_mem := maxOscCenter_mem hα hl le_rfl
  have ha_pos : 0 < maxOscCenter α (Real.pi / 2) 0 := ha_mem.1.1
  have ha_le : maxOscCenter α (Real.pi / 2) 0 ≤ Real.pi - Real.pi / 2 := Set.mem_Iic.mp ha_mem.2
  have hE_star_sub : E_star ⊆ Set.Icc (-Real.pi) Real.pi := by
    refine heatInterval_subset_Icc ?_ ?_
    · linarith [Real.pi_pos]
    · linarith
  have hE_star_vol : volume.real E_star = Real.pi := by
    rw [volume_real_heatInterval (half_pos Real.pi_pos).le]
    ring
  have hneg_sub : Neg.neg ⁻¹' E_star ⊆ Set.Icc (-Real.pi) Real.pi := by
    intro x hx
    have hmem := hE_star_sub hx
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have h_isHeat : ∀ {S : Set ℝ}, NullMeasurableSet S volume → S ⊆ Set.Icc (-Real.pi) Real.pi →
      volume.real S = Real.pi → IsHeatSource 0 1 (1 / 2) (S.indicator 1) := by
    intro S hS_meas hS_sub hS_vol
    refine isHeatSource_of_ae_bounds_of_nonneg le_rfl ?_ ?_ ?_
    · exact aestronglyMeasurable_const.indicator₀
        (hS_meas.mono_ac Measure.absolutelyContinuous_restrict)
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    · have hind : (Set.Icc (-Real.pi) Real.pi).indicator (S.indicator (1 : ℝ → ℝ)) =
          S.indicator 1 := by
        ext x
        by_cases hx : x ∈ S
        · simp [hx, hS_sub hx]
        · simp [hx]
      rw [← MeasureTheory.integral_indicator measurableSet_Icc, hind,
        MeasureTheory.integral_indicator₀ hS_meas]
      simpa [hS_vol] using (by ring : Real.pi = 2 * Real.pi * (1 / 2))
  have hfE : IsHeatSource 0 1 (1 / 2) (E.indicator 1) := h_isHeat hE_meas hE_sub hE_vol
  have hfE_star : IsHeatSource 0 1 (1 / 2) (E_star.indicator 1) :=
    h_isHeat
      (by dsimp only [E_star]; rw [heatInterval_def]; exact measurableSet_Icc.nullMeasurableSet)
      hE_star_sub hE_star_vol
  have hthm1 := theorem_1 hα le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hfE
  have hthm1_star := theorem_1 hα le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hfE_star
  dsimp only at hthm1 hthm1_star
  have hl_val : Real.pi * (1 / 2 - 0) / (1 - 0) = Real.pi / 2 := by ring
  have hδ_val : (0 : ℝ) / (1 - 0) = 0 := by ring
  have hf0_eq :
      ∀ y, (0 : ℝ) + (1 - 0) * (heatInterval (maxOscCenter α (Real.pi * (1 / 2 - 0) / (1 - 0))
        (0 / (1 - 0))) (Real.pi * (1 / 2 - 0) / (1 - 0))).indicator 1 y =
      E_star.indicator 1 y := by
    intro y
    rw [hl_val, hδ_val]
    ring
  simp_rw [hf0_eq] at hthm1 hthm1_star
  have hosc_star :
      rodOsc (robinSol α (E_star.indicator 1)) =
        (1 - 0) * maxOscTheta α (Real.pi * (1 / 2 - 0) / (1 - 0)) (0 / (1 - 0)) :=
    hthm1_star.2.mpr (Or.inl Filter.EventuallyEq.rfl)
  have hneg_ind :
      (fun x ↦ E_star.indicator (1 : ℝ → ℝ) (-x)) = (Neg.neg ⁻¹' E_star).indicator 1 := by
    ext x
    by_cases hx : -x ∈ E_star <;> simp [hx]
  rw [← hosc_star, hneg_ind,
    ae_eq_set_iff_indicator_ae_eq_Icc hE_sub hE_star_sub,
    ae_eq_set_iff_indicator_ae_eq_Icc hE_sub hneg_sub] at hthm1
  exact ⟨hE_star_sub, hE_star_vol, hthm1⟩

end Papers.arxiv_2211_15991
