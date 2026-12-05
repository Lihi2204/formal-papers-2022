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

public import Papers.arxiv_2202_03858.PairApproxError

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Unique Partition Step Parameters and Iterative Affine Update Formula

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
unique error-matching step parameters $(\alpha^*(\varepsilon), \beta^*(\varepsilon))$ and the
iterative partition-point recurrence $x_{i+1} = (1 + \alpha^*) x_i + \alpha^*$ from Section 4.1
(Remark 4.1) and Section 4.2 (Lemma 4.2) of Chung-Han Hsieh, *On Solving Robust Log-Optimal
Portfolio: A Supporting Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `existsUnique_beta_gt_one`, `existsUnique_alpha_pos_of_beta_gt_one`,
  `existsUnique_alpha_beta_pair`.
- `optimalBeta`, `optimalBeta_def`, `optimalBeta_spec`, `optimalBeta_gt_one`,
  `optimalBeta_sub_log_sub_one`, `optimalBeta_eq_iff`.
- `optimalAlpha`, `optimalAlpha_def`, `optimalAlpha_spec`, `optimalAlpha_pos`,
  `optimalAlpha_log_eq_optimalBeta`, `optimalAlpha_eq_iff`.
- `pairApproxError_eq_iff_affine`, `existsUnique_pairApproxError_eq`,
  `pairApproxError_le_iff_affine`, `iterative_successive_partition_point`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 4.1 Remark (`lines 1200–1203`) and Section 4.2
    (, , `lines 1207–1278`):
    `existsUnique_beta_gt_one`, `existsUnique_alpha_pos_of_beta_gt_one`,
    `existsUnique_alpha_beta_pair`, `optimalBeta`, `optimalAlpha`,
    `pairApproxError_eq_iff_affine`, `existsUnique_pairApproxError_eq`,
    `pairApproxError_le_iff_affine`, `iterative_successive_partition_point`.
-/

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### Private real-analytic foundation -/

private noncomputable def logResidual (u : ℝ) : ℝ := u - Real.log u - 1

private lemma logResidual_one : logResidual 1 = 0 := by simp [logResidual]

private lemma logResidual_pos_of_ne_one {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    0 < logResidual u := by
  have h := Real.log_lt_sub_one_of_pos hu hne
  linarith [show logResidual u = u - Real.log u - 1 from rfl]

private lemma hasDerivAt_logResidual {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt logResidual (1 - u⁻¹) u := by
  unfold logResidual
  simpa using ((hasDerivAt_id u).sub (Real.hasDerivAt_log hu)).sub_const 1

private lemma continuousOn_logResidual_Ioi : ContinuousOn logResidual (Set.Ioi 0) :=
  fun _ hu ↦ ((hasDerivAt_logResidual (ne_of_gt hu)).continuousAt).continuousWithinAt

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

private noncomputable def ratioLogMap (t : ℝ) : ℝ := t / (t - 1) * Real.log t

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

private lemma pairApproxError_eq_comp {x₀ χ : ℝ} (hx₀ : -1 < x₀) :
    pairApproxError x₀ χ = logResidual (ratioLogMap ((1 + χ) / (1 + x₀))) := by
  have hx₀1 : 1 + x₀ ≠ 0 := by linarith
  have hsub : (1 + χ) / (1 + x₀) - 1 = (χ - x₀) / (1 + x₀) := by field_simp [hx₀1]; ring
  have hdiv : ((1 + χ) / (1 + x₀)) / ((1 + χ) / (1 + x₀) - 1) = (1 + χ) / (χ - x₀) := by
    rw [hsub, div_div_div_cancel_right₀ hx₀1]
  simp only [pairApproxError_apply, logResidual, ratioLogMap, hdiv]

/-! ### Unique step parameters $(\alpha^*(\varepsilon), \beta^*(\varepsilon))$ and affine update -/

/-- For every $\varepsilon > 0$, there exists a unique $\beta > 1$ satisfying
$\beta - \log \beta - 1 = \varepsilon$. -/
theorem existsUnique_beta_gt_one {ε : ℝ} (hε : 0 < ε) :
    ∃! β : ℝ, 1 < β ∧ β - Real.log β - 1 = ε := by
  let bHi : ℝ := max 2 (2 * (ε + Real.log 2) + 2)
  have hbHi_ge2 : 2 ≤ bHi := le_max_left _ _
  have hbHi_bound : 2 * (ε + Real.log 2) + 2 ≤ bHi := le_max_right _ _
  have h1_lt_bHi : 1 < bHi := by linarith
  have hval_lo : logResidual 1 ≤ ε := by rw [logResidual_one]; exact hε.le
  have hval_hi : ε ≤ logResidual bHi := by
    linarith [half_sub_log_two_le_logResidual (by linarith : 0 < bHi)]
  have hcont : ContinuousOn logResidual (Set.Icc 1 bHi) :=
    continuousOn_logResidual_Ioi.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc h1_lt_bHi.le hcont ⟨hval_lo, hval_hi⟩
  have hβ_gt1 : 1 < β := lt_of_le_of_ne hβ_mem.1 fun h1 ↦ by
    rw [← h1, logResidual_one] at hβ_eq; linarith
  refine ⟨β, ⟨hβ_gt1, hβ_eq⟩, ?_⟩
  rintro β' ⟨hβ'_gt1, hβ'_eq⟩
  exact strictMonoOn_logResidual_Ici.injOn hβ'_gt1.le hβ_gt1.le (hβ'_eq.trans hβ_eq.symm)

/-- For every $\beta > 1$, there exists a unique $\alpha > 0$ solving
$((1 + \alpha) / \alpha) \log(1 + \alpha) = \beta$. -/
theorem existsUnique_alpha_pos_of_beta_gt_one {β : ℝ} (hβ : 1 < β) :
    ∃! α : ℝ, 0 < α ∧ (1 + α) / α * Real.log (1 + α) = β := by
  let aLo : ℝ := (β - 1) / 2
  let aHi : ℝ := Real.exp β
  have haLo_pos : 0 < aLo := by unfold aLo; linarith
  have hβ_lt_exp : β < aHi := by unfold aHi; linarith [Real.add_one_le_exp β]
  have haLo_le_aHi : aLo ≤ aHi := by unfold aLo; linarith
  have hmap_eq : ∀ α : ℝ, (1 + α) / α * Real.log (1 + α) = ratioLogMap (1 + α) := fun α ↦ by
    unfold ratioLogMap; rw [add_sub_cancel_left]
  have hcont : ContinuousOn (fun α ↦ ratioLogMap (1 + α)) (Set.Icc aLo aHi) :=
    continuousOn_ratioLogMap_Ioi.comp (by fun_prop) fun α hα ↦ by change 1 < 1 + α; linarith [hα.1]
  have hlo : ratioLogMap (1 + aLo) ≤ β := by
    have h2 := ratioLogMap_le_self (by linarith : 1 < 1 + aLo)
    unfold aLo at h2; linarith
  have hhi : β ≤ ratioLogMap (1 + aHi) := by
    have h1 : 1 < 1 + aHi := by linarith [Real.exp_pos β]
    have h3 : Real.log aHi < Real.log (1 + aHi) := Real.log_lt_log (Real.exp_pos β) (by linarith)
    unfold aHi at h3; rw [Real.log_exp] at h3
    linarith [log_lt_ratioLogMap h1]
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc haLo_le_aHi hcont ⟨hlo, hhi⟩
  have hα_pos : 0 < α := lt_of_lt_of_le haLo_pos hα_mem.1
  refine ⟨α, ⟨hα_pos, (hmap_eq α).trans hα_eq⟩, ?_⟩
  rintro α' ⟨hα'_pos, hα'_eq⟩
  have hinj : 1 + α' = 1 + α :=
    strictMonoOn_ratioLogMap_Ioi.injOn (by change 1 < 1 + α'; linarith)
      (by change 1 < 1 + α; linarith) (((hmap_eq α').symm.trans hα'_eq).trans hα_eq.symm)
  linarith

/-- For every $\varepsilon > 0$, there exists a unique positive pair $(\alpha, \beta)$ solving
$\beta - \log \beta - 1 = \varepsilon$ and $((1 + \alpha) / \alpha) \log(1 + \alpha) = \beta$. -/
theorem existsUnique_alpha_beta_pair {ε : ℝ} (hε : 0 < ε) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧ 0 < p.2 ∧ p.2 - Real.log p.2 - 1 = ε ∧
        (1 + p.1) / p.1 * Real.log (1 + p.1) = p.2 := by
  obtain ⟨β, ⟨hβ_gt1, hβ_eq⟩, hβ_uniq⟩ := existsUnique_beta_gt_one hε
  obtain ⟨α, ⟨hα_pos, hα_eq⟩, hα_uniq⟩ := existsUnique_alpha_pos_of_beta_gt_one hβ_gt1
  refine ⟨(α, β), ⟨hα_pos, by linarith, hβ_eq, hα_eq⟩, ?_⟩
  rintro ⟨α', β'⟩ ⟨hα'_pos, _, hβ'_eq, hα'_eq⟩
  have hβ'_gt1 : 1 < β' := by
    have h2 : ratioLogMap (1 + α') = β' := by
      unfold ratioLogMap; rw [add_sub_cancel_left]; exact hα'_eq
    exact h2 ▸ one_lt_ratioLogMap (by linarith)
  have hβ_same : β' = β := hβ_uniq β' ⟨hβ'_gt1, hβ'_eq⟩
  subst hβ_same
  have hα_same : α' = α := hα_uniq α' ⟨hα'_pos, hα'_eq⟩
  subst hα_same
  rfl

/-- Unique solution $\beta^*(\varepsilon) > 1$ to $\beta - \log \beta - 1 = \varepsilon$ for
$\varepsilon > 0$ (defaulting to $1$ when $\varepsilon \le 0$). -/
noncomputable def optimalBeta (ε : ℝ) : ℝ :=
  if hε : 0 < ε then (existsUnique_beta_gt_one hε).choose else 1

lemma optimalBeta_def (ε : ℝ) :
    optimalBeta ε = if hε : 0 < ε then (existsUnique_beta_gt_one hε).choose else 1 := by rfl

/-- Defining specification of `optimalBeta ε` for $\varepsilon > 0$. -/
theorem optimalBeta_spec {ε : ℝ} (hε : 0 < ε) :
    1 < optimalBeta ε ∧ optimalBeta ε - Real.log (optimalBeta ε) - 1 = ε := by
  simp only [optimalBeta_def, hε, ↓reduceDIte]
  exact (existsUnique_beta_gt_one hε).choose_spec.1

/-- For $\varepsilon > 0$, `optimalBeta ε` strictly exceeds $1$. -/
theorem optimalBeta_gt_one {ε : ℝ} (hε : 0 < ε) : 1 < optimalBeta ε := (optimalBeta_spec hε).1

/-- Defining equation `optimalBeta ε - Real.log (optimalBeta ε) - 1 = ε` for $\varepsilon > 0$. -/
theorem optimalBeta_sub_log_sub_one {ε : ℝ} (hε : 0 < ε) :
    optimalBeta ε - Real.log (optimalBeta ε) - 1 = ε := (optimalBeta_spec hε).2

/-- Uniqueness characterization of `optimalBeta ε` among $\beta > 1$ for $\varepsilon > 0$. -/
theorem optimalBeta_eq_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 1 < β) :
    optimalBeta ε = β ↔ β - Real.log β - 1 = ε :=
  ⟨fun h ↦ h ▸ optimalBeta_sub_log_sub_one hε,
    fun heq ↦ (existsUnique_beta_gt_one hε).unique (optimalBeta_spec hε) ⟨hβ, heq⟩⟩

/-- Unique positive step multiplier $\alpha^*(\varepsilon) > 0$ solving
$((1 + \alpha) / \alpha) \log(1 + \alpha) = \beta^*(\varepsilon)$ for $\varepsilon > 0$
(defaulting to $0$ when $\varepsilon \le 0$). -/
noncomputable def optimalAlpha (ε : ℝ) : ℝ :=
  if hε : 0 < ε then (existsUnique_alpha_pos_of_beta_gt_one (optimalBeta_gt_one hε)).choose else 0

lemma optimalAlpha_def (ε : ℝ) :
    optimalAlpha ε =
      if hε : 0 < ε then
        (existsUnique_alpha_pos_of_beta_gt_one (optimalBeta_gt_one hε)).choose
      else 0 := by rfl

/-- Defining specification of `optimalAlpha ε` for $\varepsilon > 0$. -/
theorem optimalAlpha_spec {ε : ℝ} (hε : 0 < ε) :
    0 < optimalAlpha ε ∧
      (1 + optimalAlpha ε) / optimalAlpha ε * Real.log (1 + optimalAlpha ε) = optimalBeta ε := by
  simp only [optimalAlpha_def, hε, ↓reduceDIte]
  exact (existsUnique_alpha_pos_of_beta_gt_one (optimalBeta_gt_one hε)).choose_spec.1

/-- For $\varepsilon > 0$, `optimalAlpha ε` is strictly positive. -/
theorem optimalAlpha_pos {ε : ℝ} (hε : 0 < ε) : 0 < optimalAlpha ε := (optimalAlpha_spec hε).1

/-- Defining equation relating `optimalAlpha ε` and `optimalBeta ε` for $\varepsilon > 0$. -/
theorem optimalAlpha_log_eq_optimalBeta {ε : ℝ} (hε : 0 < ε) :
    (1 + optimalAlpha ε) / optimalAlpha ε * Real.log (1 + optimalAlpha ε) = optimalBeta ε :=
  (optimalAlpha_spec hε).2

/-- Uniqueness characterization of `optimalAlpha ε` among $\alpha > 0$ for $\varepsilon > 0$. -/
theorem optimalAlpha_eq_iff {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    optimalAlpha ε = α ↔ (1 + α) / α * Real.log (1 + α) = optimalBeta ε :=
  ⟨fun h ↦ h ▸ optimalAlpha_log_eq_optimalBeta hε, fun heq ↦
    (existsUnique_alpha_pos_of_beta_gt_one (optimalBeta_gt_one hε)).unique
      (optimalAlpha_spec hε) ⟨hα, heq⟩⟩

/-- For $\varepsilon > 0$ and $-1 < x_i < x_{\mathrm{Next}}$, the two-hyperplane error equals
$\varepsilon$ if and only if $x_{\mathrm{Next}}$ is given by the affine update
$(1 + \alpha^*(\varepsilon)) x_i + \alpha^*(\varepsilon)$. -/
theorem pairApproxError_eq_iff_affine {ε x_i xNext : ℝ} (hε : 0 < ε)
    (hxi : -1 < x_i) (hxNext : x_i < xNext) :
    pairApproxError x_i xNext = ε ↔
      xNext = (1 + optimalAlpha ε) * x_i + optimalAlpha ε := by
  have hxi1 : 0 < 1 + x_i := by linarith
  let α : ℝ := (xNext - x_i) / (1 + x_i)
  have hα_pos : 0 < α := div_pos (by linarith) hxi1
  have h1α : 1 + α = (1 + xNext) / (1 + x_i) := by unfold α; field_simp [ne_of_gt hxi1]; ring
  have hβ_gt1 : 1 < ratioLogMap ((1 + xNext) / (1 + x_i)) :=
    one_lt_ratioLogMap ((one_lt_div hxi1).mpr (by linarith))
  have hratio_eq : ratioLogMap ((1 + xNext) / (1 + x_i)) = (1 + α) / α * Real.log (1 + α) := by
    rw [← h1α]; unfold ratioLogMap; rw [add_sub_cancel_left]
  calc
    pairApproxError x_i xNext = ε ↔
        logResidual (ratioLogMap ((1 + xNext) / (1 + x_i))) = ε := by
      rw [pairApproxError_eq_comp hxi]
    _ ↔ optimalBeta ε = ratioLogMap ((1 + xNext) / (1 + x_i)) :=
      (optimalBeta_eq_iff hε hβ_gt1).symm
    _ ↔ (1 + α) / α * Real.log (1 + α) = optimalBeta ε := by rw [hratio_eq, eq_comm]
    _ ↔ optimalAlpha ε = α := (optimalAlpha_eq_iff hε hα_pos).symm
    _ ↔ xNext = (1 + optimalAlpha ε) * x_i + optimalAlpha ε := by
      unfold α; rw [eq_div_iff (ne_of_gt hxi1)]; constructor <;> intro h <;> linarith

/-- For fixed $x_0 > -1$ and every target tolerance $\varepsilon > 0$, there exists a unique
$x > x_0$ with `pairApproxError x₀ x = ε`. -/
theorem existsUnique_pairApproxError_eq {x₀ ε : ℝ} (hx₀ : -1 < x₀) (hε : 0 < ε) :
    ∃! x : ℝ, x₀ < x ∧ pairApproxError x₀ x = ε := by
  let xStar : ℝ := (1 + optimalAlpha ε) * x₀ + optimalAlpha ε
  have hxStar_gt : x₀ < xStar := by
    have hdiff : xStar - x₀ = optimalAlpha ε * (1 + x₀) := by unfold xStar; ring
    linarith [mul_pos (optimalAlpha_pos hε) (by linarith : 0 < 1 + x₀)]
  refine ⟨xStar, ⟨hxStar_gt, (pairApproxError_eq_iff_affine hε hx₀ hxStar_gt).mpr rfl⟩, ?_⟩
  rintro x ⟨hx_gt, hx_err⟩
  exact (pairApproxError_eq_iff_affine hε hx₀ hx_gt).mp hx_err

/-- Inequality characterization of the subinterval error bound: for $\varepsilon > 0$ and
$-1 < x_i < x_{\mathrm{Next}}$, `pairApproxError x_i xNext ≤ ε` holds if and only if
$x_{\mathrm{Next}} \le (1 + \alpha^*(\varepsilon)) x_i + \alpha^*(\varepsilon)$. -/
theorem pairApproxError_le_iff_affine {ε x_i xNext : ℝ} (hε : 0 < ε)
    (hxi : -1 < x_i) (hxNext : x_i < xNext) :
    pairApproxError x_i xNext ≤ ε ↔
      xNext ≤ (1 + optimalAlpha ε) * x_i + optimalAlpha ε := by
  let xStar : ℝ := (1 + optimalAlpha ε) * x_i + optimalAlpha ε
  have hxStar_gt : x_i < xStar := by
    have hdiff : xStar - x_i = optimalAlpha ε * (1 + x_i) := by unfold xStar; ring
    linarith [mul_pos (optimalAlpha_pos hε) (by linarith : 0 < 1 + x_i)]
  have hxStar_err : pairApproxError x_i xStar = ε :=
    (pairApproxError_eq_iff_affine hε hxi hxStar_gt).mpr rfl
  nth_rw 1 [← hxStar_err]
  exact (strictMonoOn_pairApproxError hxi).le_iff_le hxNext hxStar_gt

/-- Iterative affine formula expressing any successive partition point $x_{\mathrm{Next}} > x_i$
with subinterval error $\varepsilon > 0$ above $x_i > x_0 > -1$ in terms of the unique constants
`optimalAlpha ε` and `optimalBeta ε`. -/
theorem iterative_successive_partition_point {ε x₀ x_i xNext : ℝ}
    (hε : 0 < ε) (hx₀ : -1 < x₀) (hxi : x₀ < x_i) (hxNext : x_i < xNext)
    (herr : pairApproxError x_i xNext = ε) :
    xNext = (1 + optimalAlpha ε) * x_i + optimalAlpha ε ∧
      0 < optimalAlpha ε ∧
      (1 + optimalAlpha ε) / optimalAlpha ε * Real.log (1 + optimalAlpha ε) = optimalBeta ε ∧
      optimalBeta ε - Real.log (optimalBeta ε) - 1 = ε :=
  ⟨(pairApproxError_eq_iff_affine hε (lt_trans hx₀ hxi) hxNext).mp herr,
    optimalAlpha_pos hε, optimalAlpha_log_eq_optimalBeta hε, optimalBeta_sub_log_sub_one hε⟩

end Papers.arxiv_2202_03858
