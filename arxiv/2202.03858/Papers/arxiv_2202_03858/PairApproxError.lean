module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03858.SupportingHyperplanes

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two-Hyperplane Intersection and Subinterval Approximation Error

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
intersection point $(x', y')$ of two adjacent supporting hyperplanes to $\log(1 + x)$, the exact
closed-form subinterval supremum error $e_1(\chi)$, its right-hand limit $\lim_{x \to x_0^+} e_1(x)
= 0$, and its strict monotonicity from Section 4.1 of Chung-Han Hsieh, *On Solving Robust
Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `hyperplaneIntersectX`, `hyperplaneIntersectY`, `pairApproxError`.
- `div_le_log_div_and_log_div_le`, `one_add_hyperplaneIntersectX_eq`,
  `hyperplaneIntersectX_mem_Ioo`, `logSupportingHyperplane_hyperplaneIntersectX_eq`,
  `pairApproxError_pos`, `abs_hyperplaneIntersectY_sub_log_eq`.
- `abs_log_sub_min_logSupportingHyperplane_le`, `isMaxOn_two_hyperplane_error`,
  `sSup_two_hyperplane_error_eq_pairApproxError`.
- `tendsto_pairApproxError_nhdsNE`, `tendsto_pairApproxError_nhdsGT`,
  `strictMonoOn_pairApproxError`, `tendsto_pairApproxError_atTop`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 4.1 (, `lines 1069–1195`,
    , , and
    ): `hyperplaneIntersectX`, `hyperplaneIntersectY`,
    `pairApproxError`, `div_le_log_div_and_log_div_le`,
    `sSup_two_hyperplane_error_eq_pairApproxError`,
    `tendsto_pairApproxError_nhdsGT`, `strictMonoOn_pairApproxError`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### Private real-analytic foundation -/

private noncomputable def logResidual (u : ℝ) : ℝ := u - Real.log u - 1

private lemma logResidual_one : logResidual 1 = 0 := by simp [logResidual]

private lemma logResidual_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ logResidual u := by
  have h := Real.log_le_sub_one_of_pos hu
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma logResidual_pos_of_ne_one {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < logResidual u := by
  have h := Real.log_lt_sub_one_of_pos hu hne
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma logResidual_eq_zero_iff {u : ℝ} (hu : 0 < u) : logResidual u = 0 ↔ u = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ logResidual_one⟩
  by_contra hne
  exact (logResidual_pos_of_ne_one hu hne).ne' h0

private lemma hasDerivAt_logResidual {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt logResidual (1 - u⁻¹) u := by
  unfold logResidual
  simpa using ((hasDerivAt_id u).sub (Real.hasDerivAt_log hu)).sub_const 1

private lemma continuousOn_logResidual_Ioi : ContinuousOn logResidual (Set.Ioi 0) :=
  fun _ hu ↦ ((hasDerivAt_logResidual (ne_of_gt hu)).continuousAt).continuousWithinAt

private lemma strictAntiOn_logResidual_Ioc : StrictAntiOn logResidual (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (continuousOn_logResidual_Ioi.mono Set.Ioc_subset_Ioi_self) fun u hu ↦ ?_
  rw [interior_Ioc] at hu
  rw [(hasDerivAt_logResidual (ne_of_gt hu.1)).deriv]
  linarith [one_lt_inv₀ hu.1 |>.mpr hu.2]

private lemma strictMonoOn_logResidual_Ici : StrictMonoOn logResidual (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (continuousOn_logResidual_Ioi.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hupos : 0 < u := lt_trans zero_lt_one hu
  rw [(hasDerivAt_logResidual (ne_of_gt hupos)).deriv]
  linarith [inv_lt_one_of_one_lt₀ hu]

private lemma half_sub_log_two_le_logResidual {u : ℝ} (hu : 0 < u) :
    u / 2 - Real.log 2 ≤ logResidual u := by
  have hlog : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
  rw [Real.log_div (ne_of_gt hu) two_ne_zero] at hlog
  unfold logResidual
  linarith

private lemma tendsto_logResidual_atTop :
    Filter.Tendsto logResidual Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun u ↦ u / 2 + -Real.log 2) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with u hu
    simpa [sub_eq_add_neg] using half_sub_log_two_le_logResidual hu
  · exact (Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 2)
      Filter.tendsto_id).atTop_add tendsto_const_nhds

private noncomputable def ratioLogMap (t : ℝ) : ℝ := t / (t - 1) * Real.log t

private lemma div_le_log_and_log_le_sub_one {z : ℝ} (hz : 0 < z) :
    (z - 1) / z ≤ Real.log z ∧ Real.log z ≤ z - 1 := by
  refine ⟨?_, Real.log_le_sub_one_of_pos hz⟩
  have hinv : Real.log z⁻¹ ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hinv
  have hrew : z⁻¹ - 1 = -((z - 1) / z) := by field_simp [ne_of_gt hz]; ring
  linarith

private lemma div_lt_log_and_log_lt_sub_one {z : ℝ} (hz : 0 < z) (hne : z ≠ 1) :
    (z - 1) / z < Real.log z ∧ Real.log z < z - 1 := by
  refine ⟨?_, Real.log_lt_sub_one_of_pos hz hne⟩
  have hinv : Real.log z⁻¹ < z⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hz) (inv_ne_one.mpr hne)
  rw [Real.log_inv] at hinv
  have hrew : z⁻¹ - 1 = -((z - 1) / z) := by field_simp [ne_of_gt hz]; ring
  linarith

private lemma one_lt_ratioLogMap {t : ℝ} (ht : 1 < t) : 1 < ratioLogMap t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  have hprod := mul_lt_mul_of_pos_left (div_lt_log_and_log_lt_sub_one ht0 (ne_of_gt ht)).1
    (div_pos ht0 ht1)
  have hcancel : t / (t - 1) * ((t - 1) / t) = 1 := by field_simp [ne_of_gt ht0, ne_of_gt ht1]
  unfold ratioLogMap
  linarith

private lemma ratioLogMap_le_self {t : ℝ} (ht : 1 < t) : ratioLogMap t ≤ t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  calc
    ratioLogMap t = t / (t - 1) * Real.log t := rfl
    _ ≤ t / (t - 1) * (t - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht0) (div_nonneg ht0.le ht1.le)
    _ = t := div_mul_cancel₀ t (ne_of_gt ht1)

private lemma abs_ratioLogMap_sub_one_le {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    |ratioLogMap t - 1| ≤ |t - 1| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht1 : t - 1 < 0 := sub_neg.mpr hlt
    have hneg : t / (t - 1) < 0 := div_neg_of_pos_of_neg ht ht1
    obtain ⟨hlo, hhi⟩ := div_le_log_and_log_le_sub_one ht
    have hub : ratioLogMap t ≤ 1 := by
      have hmul := mul_le_mul_of_nonpos_left hlo hneg.le
      have hcancel : t / (t - 1) * ((t - 1) / t) = 1 := by field_simp [ne_of_gt ht, ne_of_lt ht1]
      unfold ratioLogMap; linarith
    have hlb : t ≤ ratioLogMap t := by
      have hmul := mul_le_mul_of_nonpos_left hhi hneg.le
      have hcancel : t / (t - 1) * (t - 1) = t := div_mul_cancel₀ t (ne_of_lt ht1)
      unfold ratioLogMap; linarith
    rw [abs_of_nonpos (by linarith), abs_of_neg ht1]; linarith
  · rw [abs_of_pos (by linarith [one_lt_ratioLogMap hgt]), abs_of_pos (sub_pos.mpr hgt)]
    linarith [ratioLogMap_le_self hgt]

private lemma log_lt_ratioLogMap {t : ℝ} (ht : 1 < t) : Real.log t < ratioLogMap t := by
  have hgt : 1 < t / (t - 1) := (one_lt_div (sub_pos.mpr ht)).mpr (by linarith)
  have hlog : 0 < Real.log t := Real.log_pos ht
  unfold ratioLogMap
  nlinarith

private lemma hasDerivAt_ratioLogMap {t : ℝ} (ht : 1 < t) :
    HasDerivAt ratioLogMap ((t - 1 - Real.log t) / (t - 1) ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hquot : HasDerivAt (fun s ↦ s / (s - 1) * Real.log s)
      (((1 * (t - 1) - t * 1) / (t - 1) ^ 2) * Real.log t + t / (t - 1) * t⁻¹) t :=
    ((hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) ht1).mul (Real.hasDerivAt_log ht0)
  refine hquot.congr_deriv ?_
  field_simp [ht0, ht1]
  ring

private lemma continuousOn_ratioLogMap_Ioi : ContinuousOn ratioLogMap (Set.Ioi 1) :=
  fun _ ht ↦ ((hasDerivAt_ratioLogMap ht).continuousAt).continuousWithinAt

private lemma strictMonoOn_ratioLogMap_Ioi : StrictMonoOn ratioLogMap (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) continuousOn_ratioLogMap_Ioi fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_ratioLogMap ht).deriv]
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hnum : 0 < t - 1 - Real.log t := by
    linarith [Real.log_lt_sub_one_of_pos ht0 (ne_of_gt ht)]
  exact div_pos hnum (sq_pos_of_pos (sub_pos.mpr ht))

private lemma tendsto_ratioLogMap_atTop :
    Filter.Tendsto ratioLogMap Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := Real.log) ?_ Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_gt_atTop 1] with t ht
  exact (log_lt_ratioLogMap ht).le

private lemma log_two_bounds : (3 : ℝ) / 5 < Real.log 2 ∧ Real.log 2 < 4 / 5 := by
  constructor
  · have h54 : (1 : ℝ) / 5 < Real.log (5 / 4) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)).1]
    have h65 : (1 : ℝ) / 6 < Real.log (6 / 5) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num)).1]
    have h43 : (1 : ℝ) / 4 < Real.log (4 / 3) := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)).1]
    have hlog : Real.log 2 = Real.log (5 / 4) + Real.log (6 / 5) + Real.log (4 / 3) := by
      rw [show (2 : ℝ) = 5 / 4 * (6 / 5) * (4 / 3) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  · have h98 : Real.log (9 / 8) < (1 : ℝ) / 8 := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 9 / 8) (by norm_num)).2]
    have h43 : Real.log (4 / 3) < (1 : ℝ) / 3 := by
      linarith [(div_lt_log_and_log_lt_sub_one (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)).2]
    have hlog : Real.log 2 = Real.log (9 / 8) + Real.log (4 / 3) + Real.log (4 / 3) := by
      rw [show (2 : ℝ) = 9 / 8 * (4 / 3) * (4 / 3) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith


private lemma logSupportingHyperplane_sub_log_eq_logResidual {z x : ℝ}
    (hz : -1 < z) (hx : -1 < x) :
    logSupportingHyperplane z x - Real.log (1 + x) = logResidual ((1 + x) / (1 + z)) := by
  have hz1 : 0 < 1 + z := by linarith
  have hx1 : 0 < 1 + x := by linarith
  rw [logSupportingHyperplane_eq_div_add_log_sub_one hz]
  unfold logResidual
  rw [Real.log_div (ne_of_gt hx1) (ne_of_gt hz1)]; ring


/-! ### Two-hyperplane intersection, subinterval error formula, and monotonicity -/

/-- Abscissa $x' = (b(\chi) - b(x_0)) / (a(x_0) - a(\chi))$ of the intersection point of the
supporting hyperplanes at $x_0$ and $\chi$. -/
noncomputable def hyperplaneIntersectX (x₀ χ : ℝ) : ℝ :=
  (logTangentIntercept χ - logTangentIntercept x₀) / (logTangentSlope x₀ - logTangentSlope χ)

lemma hyperplaneIntersectX_def :
    hyperplaneIntersectX = fun x₀ χ ↦
      (logTangentIntercept χ - logTangentIntercept x₀) /
        (logTangentSlope x₀ - logTangentSlope χ) := by rfl

@[simp, grind =]
lemma hyperplaneIntersectX_apply (x₀ χ : ℝ) :
    hyperplaneIntersectX x₀ χ =
      (logTangentIntercept χ - logTangentIntercept x₀) /
        (logTangentSlope x₀ - logTangentSlope χ) := by rfl

/-- Ordinate $y' = h_{x_0}(x')$ of the intersection point of the supporting hyperplanes at $x_0$
and $\chi$. -/
noncomputable def hyperplaneIntersectY (x₀ χ : ℝ) : ℝ :=
  logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ)

lemma hyperplaneIntersectY_def :
    hyperplaneIntersectY =
      fun x₀ χ ↦ logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ) := by rfl

@[simp, grind =]
lemma hyperplaneIntersectY_apply (x₀ χ : ℝ) :
    hyperplaneIntersectY x₀ χ = logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ) := by rfl

/-- Closed-form maximum approximation error on $[x_0, \chi]$ between $\log(1 + x)$ and the
minimum of the two supporting hyperplanes at $x_0$ and $\chi$. -/
noncomputable def pairApproxError (x₀ χ : ℝ) : ℝ :=
  (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) -
    Real.log ((1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀))) - 1

lemma pairApproxError_def :
    pairApproxError = fun x₀ χ ↦
      (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) -
        Real.log ((1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀))) - 1 := by rfl

@[simp, grind =]
lemma pairApproxError_apply (x₀ χ : ℝ) :
    pairApproxError x₀ χ =
      (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) -
        Real.log ((1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀))) - 1 := by rfl

private lemma pairApproxError_eq_comp {x₀ χ : ℝ} (hx₀ : -1 < x₀) :
    pairApproxError x₀ χ = logResidual (ratioLogMap ((1 + χ) / (1 + x₀))) := by
  have hx₀1 : 1 + x₀ ≠ 0 := by linarith
  have hsub : (1 + χ) / (1 + x₀) - 1 = (χ - x₀) / (1 + x₀) := by field_simp [hx₀1]; ring
  have hdiv : ((1 + χ) / (1 + x₀)) / ((1 + χ) / (1 + x₀) - 1) = (1 + χ) / (χ - x₀) := by
    rw [hsub, div_div_div_cancel_right₀ hx₀1]
  simp only [pairApproxError_apply, logResidual, ratioLogMap, hdiv]

/-- Two-sided rational bounds $(x - x_0) / (1 + x) \le \log((1 + x) / (1 + x_0)) \le
(x - x_0) / (1 + x_0)$ for $-1 < x_0 < x$. -/
theorem div_le_log_div_and_log_div_le {x₀ x : ℝ} (hx₀ : -1 < x₀) (hxx₀ : x₀ < x) :
    (x - x₀) / (1 + x) ≤ Real.log ((1 + x) / (1 + x₀)) ∧
      Real.log ((1 + x) / (1 + x₀)) ≤ (x - x₀) / (1 + x₀) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hx1 : 0 < 1 + x := by linarith
  obtain ⟨hlo, hhi⟩ := div_le_log_and_log_le_sub_one (div_pos hx1 hx₀1)
  have h1 : ((1 + x) / (1 + x₀) - 1) / ((1 + x) / (1 + x₀)) = (x - x₀) / (1 + x) := by
    field_simp [ne_of_gt hx₀1, ne_of_gt hx1]; ring
  have h2 : (1 + x) / (1 + x₀) - 1 = (x - x₀) / (1 + x₀) := by field_simp [ne_of_gt hx₀1]; ring
  exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩

private lemma div_lt_log_div_and_log_div_lt {x₀ x : ℝ} (hx₀ : -1 < x₀) (hxx₀ : x₀ < x) :
    (x - x₀) / (1 + x) < Real.log ((1 + x) / (1 + x₀)) ∧
      Real.log ((1 + x) / (1 + x₀)) < (x - x₀) / (1 + x₀) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hgt1 : 1 < (1 + x) / (1 + x₀) := (one_lt_div hx₀1).mpr (by linarith)
  obtain ⟨hlo, hhi⟩ := div_lt_log_and_log_lt_sub_one (div_pos hx1 hx₀1) (ne_of_gt hgt1)
  have h1 : ((1 + x) / (1 + x₀) - 1) / ((1 + x) / (1 + x₀)) = (x - x₀) / (1 + x) := by
    field_simp [ne_of_gt hx₀1, ne_of_gt hx1]; ring
  have h2 : (1 + x) / (1 + x₀) - 1 = (x - x₀) / (1 + x₀) := by field_simp [ne_of_gt hx₀1]; ring
  exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩

/-- Explicit shifted formula for the intersection abscissa $x'$ of the supporting hyperplanes at
$x_0$ and $\chi$ when $-1 < x_0 < \chi$. -/
theorem one_add_hyperplaneIntersectX_eq {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    1 + hyperplaneIntersectX x₀ χ =
      (1 + x₀) * (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hχ1 : 0 < 1 + χ := by linarith
  have hdiff : χ - x₀ ≠ 0 := by linarith
  have hslope : logTangentSlope x₀ - logTangentSlope χ =
      (χ - x₀) / ((1 + x₀) * (1 + χ)) := by
    simp only [logTangentSlope_apply]; field_simp [ne_of_gt hx₀1, ne_of_gt hχ1]; ring
  have hint : logTangentIntercept χ - logTangentIntercept x₀ =
      Real.log ((1 + χ) / (1 + x₀)) - (logTangentSlope x₀ - logTangentSlope χ) := by
    simp only [logTangentIntercept_apply, logTangentSlope_apply]
    rw [Real.log_div (ne_of_gt hχ1) (ne_of_gt hx₀1)]
    field_simp [ne_of_gt hx₀1, ne_of_gt hχ1]; ring
  have hsl_ne : logTangentSlope x₀ - logTangentSlope χ ≠ 0 := by
    rw [hslope]
    exact div_ne_zero hdiff (mul_ne_zero (ne_of_gt hx₀1) (ne_of_gt hχ1))
  rw [hyperplaneIntersectX_apply, hint, sub_div, div_self hsl_ne, hslope]
  field_simp [ne_of_gt hx₀1, ne_of_gt hχ1, hdiff]; ring

/-- For $-1 < x_0 < \chi$, the intersection abscissa lies strictly inside $(x_0, \chi)$. -/
theorem hyperplaneIntersectX_mem_Ioo {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    x₀ < hyperplaneIntersectX x₀ χ ∧ hyperplaneIntersectX x₀ χ < χ := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hχ1 : 0 < 1 + χ := by linarith
  have hdiff : 0 < χ - x₀ := by linarith
  have hcoef : 0 < (1 + x₀) * (1 + χ) / (χ - x₀) := div_pos (mul_pos hx₀1 hχ1) hdiff
  obtain ⟨hlo, hhi⟩ := div_lt_log_div_and_log_div_lt hx₀ hχ
  have h1 := one_add_hyperplaneIntersectX_eq hx₀ hχ
  constructor
  · have hm := mul_lt_mul_of_pos_left hlo hcoef
    have hc : (1 + x₀) * (1 + χ) / (χ - x₀) * ((χ - x₀) / (1 + χ)) = 1 + x₀ := by
      field_simp [ne_of_gt hx₀1, ne_of_gt hχ1, ne_of_gt hdiff]
    linarith
  · have hm := mul_lt_mul_of_pos_left hhi hcoef
    have hc : (1 + x₀) * (1 + χ) / (χ - x₀) * ((χ - x₀) / (1 + x₀)) = 1 + χ := by
      field_simp [ne_of_gt hx₀1, ne_of_gt hχ1, ne_of_gt hdiff]
    linarith

/-- At the intersection abscissa $x'$, the two supporting hyperplanes at $x_0$ and $\chi$ take
equal values. -/
theorem logSupportingHyperplane_hyperplaneIntersectX_eq {x₀ χ : ℝ}
    (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ) =
      logSupportingHyperplane χ (hyperplaneIntersectX x₀ χ) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hχ1 : 0 < 1 + χ := by linarith
  have hsl_ne : logTangentSlope x₀ - logTangentSlope χ ≠ 0 := by
    simp only [logTangentSlope_apply]
    intro heq
    have h1 : 1 / (1 + x₀) = 1 / (1 + χ) := sub_eq_zero.mp heq
    field_simp [ne_of_gt hx₀1, ne_of_gt hχ1] at h1
    linarith
  simp only [logSupportingHyperplane_apply, hyperplaneIntersectX_apply]
  have hcancel := mul_div_cancel₀ (logTangentIntercept χ - logTangentIntercept x₀) hsl_ne
  linarith

/-- For $-1 < x_0 < \chi$, the two-hyperplane approximation error is strictly positive. -/
theorem pairApproxError_pos {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    0 < pairApproxError x₀ χ := by
  have ht : 1 < (1 + χ) / (1 + x₀) := (one_lt_div (by linarith)).mpr (by linarith)
  have hu : 1 < ratioLogMap ((1 + χ) / (1 + x₀)) := one_lt_ratioLogMap ht
  rw [pairApproxError_eq_comp hx₀]
  exact logResidual_pos_of_ne_one (by linarith) (ne_of_gt hu)

private lemma hyperplaneIntersectY_sub_log_eq {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    hyperplaneIntersectY x₀ χ - Real.log (1 + hyperplaneIntersectX x₀ χ) =
      pairApproxError x₀ χ := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hχ1 : 0 < 1 + χ := by linarith
  have hdiff : 0 < χ - x₀ := by linarith
  have hratio_pos : 0 < (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) :=
    mul_pos (div_pos hχ1 hdiff) (Real.log_pos ((one_lt_div hx₀1).mpr (by linarith)))
  have h1x' := one_add_hyperplaneIntersectX_eq hx₀ hχ
  have hdivx' : (1 + hyperplaneIntersectX x₀ χ) / (1 + x₀) =
      (1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀)) := by
    rw [h1x']; field_simp [ne_of_gt hx₀1]
  have hlogx' : Real.log (1 + hyperplaneIntersectX x₀ χ) =
      Real.log (1 + x₀) +
        Real.log ((1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀))) := by
    have hmul : 1 + hyperplaneIntersectX x₀ χ =
        (1 + x₀) * ((1 + χ) / (χ - x₀) * Real.log ((1 + χ) / (1 + x₀))) := by rw [h1x']; ring
    rw [hmul, Real.log_mul (ne_of_gt hx₀1) (ne_of_gt hratio_pos)]
  rw [hyperplaneIntersectY_apply, logSupportingHyperplane_eq_div_add_log_sub_one hx₀,
    hdivx', hlogx', pairApproxError_apply]; ring

/-- The absolute vertical gap between the intersection ordinate $y'$ and $\log(1 + x')$ equals
`pairApproxError x₀ χ`. -/
theorem abs_hyperplaneIntersectY_sub_log_eq {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    |hyperplaneIntersectY x₀ χ - Real.log (1 + hyperplaneIntersectX x₀ χ)| =
      pairApproxError x₀ χ := by
  rw [hyperplaneIntersectY_sub_log_eq hx₀ hχ, abs_of_pos (pairApproxError_pos hx₀ hχ)]

private lemma two_hyperplane_error_at_intersect {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    |Real.log (1 + hyperplaneIntersectX x₀ χ) -
        min (logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ))
          (logSupportingHyperplane χ (hyperplaneIntersectX x₀ χ))| =
      pairApproxError x₀ χ := by
  rw [← logSupportingHyperplane_hyperplaneIntersectX_eq hx₀ hχ, min_self,
    abs_sub_comm, ← hyperplaneIntersectY_apply, abs_hyperplaneIntersectY_sub_log_eq hx₀ hχ]

/-- Pointwise bound on $[x_0, \chi]$ for the approximation error between $\log(1 + x)$ and the
minimum of the two endpoint supporting hyperplanes. -/
theorem abs_log_sub_min_logSupportingHyperplane_le {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ χ) :
    |Real.log (1 + x) - min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x)| ≤
      pairApproxError x₀ χ := by
  have hχ_gt : -1 < χ := lt_trans hx₀ hχ
  have hx_gt : -1 < x := lt_of_lt_of_le hx₀ hx.1
  have hmin_ge : Real.log (1 + x) ≤
      min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x) :=
    le_min (log_one_add_le_logSupportingHyperplane hx₀ hx_gt)
      (log_one_add_le_logSupportingHyperplane hχ_gt hx_gt)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin_ge)]
  obtain ⟨hx'_gt, hx'_lt⟩ := hyperplaneIntersectX_mem_Ioo hx₀ hχ
  have hx'_ge_neg : -1 < hyperplaneIntersectX x₀ χ := lt_trans hx₀ hx'_gt
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have hχ1 : 0 < 1 + χ := by linarith
  by_cases hle : x ≤ hyperplaneIntersectX x₀ χ
  · calc
      min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x) - Real.log (1 + x) ≤
          logSupportingHyperplane x₀ x - Real.log (1 + x) :=
        sub_le_sub_right (min_le_left _ _) _
      _ = logResidual ((1 + x) / (1 + x₀)) :=
        logSupportingHyperplane_sub_log_eq_logResidual hx₀ hx_gt
      _ ≤ logResidual ((1 + hyperplaneIntersectX x₀ χ) / (1 + x₀)) :=
        strictMonoOn_logResidual_Ici.monotoneOn ((one_le_div hx₀1).mpr (by linarith [hx.1]))
          ((one_le_div hx₀1).mpr (by linarith)) (div_le_div_of_nonneg_right (by linarith) hx₀1.le)
      _ = logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ) -
          Real.log (1 + hyperplaneIntersectX x₀ χ) :=
        (logSupportingHyperplane_sub_log_eq_logResidual hx₀ hx'_ge_neg).symm
      _ = pairApproxError x₀ χ := hyperplaneIntersectY_sub_log_eq hx₀ hχ
  · push Not at hle
    calc
      min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x) - Real.log (1 + x) ≤
          logSupportingHyperplane χ x - Real.log (1 + x) :=
        sub_le_sub_right (min_le_right _ _) _
      _ = logResidual ((1 + x) / (1 + χ)) :=
        logSupportingHyperplane_sub_log_eq_logResidual hχ_gt hx_gt
      _ ≤ logResidual ((1 + hyperplaneIntersectX x₀ χ) / (1 + χ)) :=
        strictAntiOn_logResidual_Ioc.antitoneOn
          ⟨div_pos (by linarith) hχ1, (div_le_one hχ1).mpr (by linarith)⟩
          ⟨div_pos (by linarith) hχ1, (div_le_one hχ1).mpr (by linarith [hx.2])⟩
          (div_le_div_of_nonneg_right (by linarith) hχ1.le)
      _ = logSupportingHyperplane χ (hyperplaneIntersectX x₀ χ) -
          Real.log (1 + hyperplaneIntersectX x₀ χ) :=
        (logSupportingHyperplane_sub_log_eq_logResidual hχ_gt hx'_ge_neg).symm
      _ = logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ) -
          Real.log (1 + hyperplaneIntersectX x₀ χ) := by
        rw [← logSupportingHyperplane_hyperplaneIntersectX_eq hx₀ hχ]
      _ = pairApproxError x₀ χ := hyperplaneIntersectY_sub_log_eq hx₀ hχ

/-- On $[x_0, \chi]$, the two-hyperplane approximation error attains its maximum at the
intersection abscissa `hyperplaneIntersectX x₀ χ`. -/
theorem isMaxOn_two_hyperplane_error {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    IsMaxOn
      (fun x ↦
        |Real.log (1 + x) - min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x)|)
      (Set.Icc x₀ χ) (hyperplaneIntersectX x₀ χ) := by
  intro x hx
  change |Real.log (1 + x) - min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x)| ≤
    |Real.log (1 + hyperplaneIntersectX x₀ χ) -
      min (logSupportingHyperplane x₀ (hyperplaneIntersectX x₀ χ))
        (logSupportingHyperplane χ (hyperplaneIntersectX x₀ χ))|
  rw [two_hyperplane_error_at_intersect hx₀ hχ]
  exact abs_log_sub_min_logSupportingHyperplane_le hx₀ hχ hx

/-- The supremum over $x \in [x_0, \chi]$ of the two-hyperplane approximation error equals
`pairApproxError x₀ χ`. -/
theorem sSup_two_hyperplane_error_eq_pairApproxError {x₀ χ : ℝ} (hx₀ : -1 < x₀) (hχ : x₀ < χ) :
    sSup ((fun x ↦
        |Real.log (1 + x) - min (logSupportingHyperplane x₀ x) (logSupportingHyperplane χ x)|) ''
      Set.Icc x₀ χ) = pairApproxError x₀ χ := by
  obtain ⟨hx'_gt, hx'_lt⟩ := hyperplaneIntersectX_mem_Ioo hx₀ hχ
  refine IsGreatest.csSup_eq ⟨⟨hyperplaneIntersectX x₀ χ, ⟨hx'_gt.le, hx'_lt.le⟩,
    two_hyperplane_error_at_intersect hx₀ hχ⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact abs_log_sub_min_logSupportingHyperplane_le hx₀ hχ hx

/-- As $x \to x_0$ through $x \ne x_0$ (for $x_0 > -1$), `pairApproxError x₀ x` converges to $0$. -/
theorem tendsto_pairApproxError_nhdsNE {x₀ : ℝ} (hx₀ : -1 < x₀) :
    Filter.Tendsto (pairApproxError x₀) (nhdsWithin x₀ {x₀}ᶜ) (nhds 0) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have ht_lim : Filter.Tendsto (fun x ↦ (1 + x) / (1 + x₀)) (nhdsWithin x₀ {x₀}ᶜ) (nhds 1) := by
    have hcont : Continuous (fun x ↦ (1 + x) / (1 + x₀)) := by fun_prop
    have h : Filter.Tendsto (fun x ↦ (1 + x) / (1 + x₀))
        (nhdsWithin x₀ {x₀}ᶜ) (nhds ((1 + x₀) / (1 + x₀))) :=
      (hcont.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [div_self (ne_of_gt hx₀1)] at h
  have hratio_lim : Filter.Tendsto (fun x ↦ ratioLogMap ((1 + x) / (1 + x₀)))
      (nhdsWithin x₀ {x₀}ᶜ) (nhds 1) := by
    rw [Metric.tendsto_nhds] at ht_lim ⊢
    intro δ hδ
    filter_upwards [ht_lim δ hδ, nhdsWithin_le_nhds (Ioi_mem_nhds hx₀), self_mem_nhdsWithin]
      with x hdist (hx_gt : -1 < x) (hx_ne : x ≠ x₀)
    have ht_pos : 0 < (1 + x) / (1 + x₀) := div_pos (by linarith) hx₀1
    have ht_ne : (1 + x) / (1 + x₀) ≠ 1 := fun heq ↦
      hx_ne (add_left_cancel ((div_eq_one_iff_eq (ne_of_gt hx₀1)).mp heq))
    rw [Real.dist_eq] at hdist ⊢
    exact (abs_ratioLogMap_sub_one_le ht_pos ht_ne).trans_lt hdist
  have hpsi_cont : ContinuousAt logResidual 1 :=
    (hasDerivAt_logResidual one_ne_zero).continuousAt
  have hcomp := hpsi_cont.tendsto.comp hratio_lim
  rw [logResidual_one, Function.comp_def] at hcomp
  have hfeq : pairApproxError x₀ = fun x ↦ logResidual (ratioLogMap ((1 + x) / (1 + x₀))) :=
    funext fun _ ↦ pairApproxError_eq_comp hx₀
  rwa [hfeq]

/-- Right-hand limit $\lim_{x \to x_0^+} e_1(x) = 0$ for $x_0 > -1$. -/
theorem tendsto_pairApproxError_nhdsGT {x₀ : ℝ} (hx₀ : -1 < x₀) :
    Filter.Tendsto (pairApproxError x₀) (nhdsWithin x₀ (Set.Ioi x₀)) (nhds 0) :=
  (tendsto_pairApproxError_nhdsNE hx₀).mono_left
    (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)

/-- For fixed $x_0 > -1$, the subinterval error $x \mapsto \mathrm{pairApproxError}(x_0, x)$ is
strictly increasing on $(x_0, \infty)$. -/
theorem strictMonoOn_pairApproxError {x₀ : ℝ} (hx₀ : -1 < x₀) :
    StrictMonoOn (pairApproxError x₀) (Set.Ioi x₀) := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [pairApproxError_eq_comp hx₀, pairApproxError_eq_comp hx₀]
  have ht₁ : 1 < (1 + x₁) / (1 + x₀) := (one_lt_div hx₀1).mpr (by linarith [Set.mem_Ioi.mp hx₁])
  have ht₂ : 1 < (1 + x₂) / (1 + x₀) := (one_lt_div hx₀1).mpr (by linarith [Set.mem_Ioi.mp hx₂])
  have hu_lt : ratioLogMap ((1 + x₁) / (1 + x₀)) < ratioLogMap ((1 + x₂) / (1 + x₀)) :=
    strictMonoOn_ratioLogMap_Ioi ht₁ ht₂ (div_lt_div_of_pos_right (by linarith) hx₀1)
  exact strictMonoOn_logResidual_Ici (one_lt_ratioLogMap ht₁).le
    (one_lt_ratioLogMap ht₂).le hu_lt

/-- For fixed $x_0 > -1$, `pairApproxError x₀ x` diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_pairApproxError_atTop {x₀ : ℝ} (hx₀ : -1 < x₀) :
    Filter.Tendsto (pairApproxError x₀) Filter.atTop Filter.atTop := by
  have hx₀1 : 0 < 1 + x₀ := by linarith
  have ht_top : Filter.Tendsto (fun x ↦ (1 + x) / (1 + x₀)) Filter.atTop Filter.atTop :=
    (tendsto_const_nhds.add_atTop Filter.tendsto_id).atTop_div_const hx₀1
  have hcomp := tendsto_logResidual_atTop.comp (tendsto_ratioLogMap_atTop.comp ht_top)
  rw [Function.comp_def, Function.comp_def] at hcomp
  have hfeq : pairApproxError x₀ = fun x ↦ logResidual (ratioLogMap ((1 + x) / (1 + x₀))) :=
    funext fun _ ↦ pairApproxError_eq_comp hx₀
  rwa [hfeq]

end Papers.arxiv_2202_03858
