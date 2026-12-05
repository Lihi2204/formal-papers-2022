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

public import Papers.arxiv_2211_15991.RobinProblem

/-!
# Maximal Temperature Gap for a Single Interval

Evaluates `u_J` and `osc(u_J)` for `J = δ + χ_{I(a, l)}`, determines the optimal center
`a_g(α, l, δ)` and transitional Robin parameter `α_g(l, δ)`, and establishes monotonicity, unique
maximality, and continuity in `l` of the maximal single-interval temperature gap `Θ_α(l, δ)`.

## Main declarations

* `Papers.arxiv_2211_15991.bgSource`, `Papers.arxiv_2211_15991.bgSol`,
  `Papers.arxiv_2211_15991.bgSol_eq`, `Papers.arxiv_2211_15991.bgSol_comp_neg`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_neg`, `Papers.arxiv_2211_15991.bgSol_neg_pi`,
  `Papers.arxiv_2211_15991.bgSol_pos_pi`, `Papers.arxiv_2211_15991.bgSol_left_le_right`,
  `Papers.arxiv_2211_15991.bgSol_left_eq_right_iff`,
  `Papers.arxiv_2211_15991.bgSol_isMinOn_left`: source, solution, endpoints, and minimum.
* `Papers.arxiv_2211_15991.maxOscH`, `Papers.arxiv_2211_15991.bgSol_isMaxOn_of_le`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_of_le`, `Papers.arxiv_2211_15991.bgSol_isMaxOn_of_gt`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_of_gt`,
  `Papers.arxiv_2211_15991.maxOscH_lt_rodOsc_bgSol`,
  `Papers.arxiv_2211_15991.maxOscH_eq_of_crit_eq`: piecewise oscillation and left-peak correction.
* `Papers.arxiv_2211_15991.maxOscCandCenter`, `Papers.arxiv_2211_15991.maxOscCandCenter_pos`,
  `Papers.arxiv_2211_15991.maxOscCandCenter_mul_lt`,
  `Papers.arxiv_2211_15991.maxOscAlphaRoot`, `Papers.arxiv_2211_15991.maxOscAlphaRoot_pos`,
  `Papers.arxiv_2211_15991.maxOscAlphaRoot_sq_eq`,
  `Papers.arxiv_2211_15991.maxOscCandCenter_lt_sub_iff`,
  `Papers.arxiv_2211_15991.maxOscCandCenter_eq_sub_iff`,
  `Papers.arxiv_2211_15991.sub_lt_maxOscCandCenter_iff`,
  `Papers.arxiv_2211_15991.maxOscCandCenter_lt_sub_of_le`,
  `Papers.arxiv_2211_15991.maxOscAlphaCrit`, `Papers.arxiv_2211_15991.maxOscCenter`,
  `Papers.arxiv_2211_15991.maxOscCenter_eq_ite`:
  candidate center, transitional parameter, and optimal center.
* `Papers.arxiv_2211_15991.maxOscTheta`, `Papers.arxiv_2211_15991.maxOscTheta_eq_maxOscH`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_maxOscCenter`,
  `Papers.arxiv_2211_15991.maxOscTheta_pos`,
  `Papers.arxiv_2211_15991.strictMonoOn_rodOsc_bgSol_left`,
  `Papers.arxiv_2211_15991.strictAntiOn_rodOsc_bgSol_right`,
  `Papers.arxiv_2211_15991.strictMonoOn_rodOsc_bgSol_of_le`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_le_maxOscTheta`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_eq_maxOscTheta_iff`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_le_maxOscTheta_full`,
  `Papers.arxiv_2211_15991.rodOsc_bgSol_eq_maxOscTheta_iff_full`,
  `Papers.arxiv_2211_15991.continuousOn_maxOscTheta`:
  maximal gap `Θ_α(l, δ)`, monotonicity, and continuity.

## Source correspondence

Covers `BetsakosSolynin2022-11-20.tex` Section 4 (`lines 803–956`).

## Formalization Notes

* `(4.3)`–`(4.5)`: `u_J` peaks at `x₀ = a(1 - l c_α)/(1 + δ)` only when `a(δ + l c_α) ≤ l(1 + δ)`;
  for `l(1 + δ) < a(δ + l c_α)` (`0 < δ`), it peaks at `x_left = l(1 - a c_α)/δ` with
  `osc(u_J) = (π δ + l(1 - a c_α))^2 / (2 δ) > H_α(a, l, δ)`.
* `(4.9)`: first branch omits `α ≤ α_g`; repaired as `min a₀ (π - l)`.
* `(4.11)`–`(4.12)`: at `(1 + δ) l = δ(π - l)`, `α_g = 0`, so `(4.11)` holds for `α > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2211_15991

open Set MeasureTheory

/-! ### Background-plus-interval heat source and solution -/

/-- The background-plus-interval heat source `J(x) = δ + χ_{I(a, l)}(x)`. -/
noncomputable def bgSource (δ a l : ℝ) : ℝ → ℝ := fun x ↦ δ + (heatInterval a l).indicator 1 x

/-- Definitional unfolding of `bgSource`. -/
theorem bgSource_def (δ a l : ℝ) :
    bgSource δ a l = fun x ↦ δ + (heatInterval a l).indicator 1 x := rfl

/-- Evaluation of `bgSource δ a l` at a point `x`. -/
@[simp]
theorem bgSource_apply (δ a l x : ℝ) :
    bgSource δ a l x = δ + (heatInterval a l).indicator 1 x := rfl

/-- Reflection identity `bgSource δ (-a) l (-x) = bgSource δ a l x`. -/
theorem bgSource_comp_neg (δ a l x : ℝ) : bgSource δ (-a) l (-x) = bgSource δ a l x := by
  have hiff : -x ∈ heatInterval (-a) l ↔ x ∈ heatInterval a l := by
    rw [neg_mem_heatInterval, neg_neg]
  by_cases hx : x ∈ heatInterval a l <;> [simp [hx, hiff.mpr hx]; simp [hx, mt hiff.mp hx]]

private lemma intervalIntegrable_indicator_heatInterval (a l : ℝ) :
    IntervalIntegrable ((heatInterval a l).indicator (1 : ℝ → ℝ)) volume (-Real.pi) Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos]), heatInterval_def]
  refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Icc])
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Icc (a - l) (a + l) <;> simp [hx]

/-- Interval integrability of `bgSource δ a l` on `[-π, π]`. -/
theorem intervalIntegrable_bgSource (δ a l : ℝ) :
    IntervalIntegrable (bgSource δ a l) volume (-Real.pi) Real.pi := by
  change IntervalIntegrable ((fun _ ↦ δ) + (heatInterval a l).indicator 1) volume (-Real.pi) Real.pi
  exact intervalIntegrable_const.add (intervalIntegrable_indicator_heatInterval a l)

/-- Almost-everywhere nonnegativity of `bgSource δ a l` on `[-π, π]` when `0 ≤ δ`. -/
theorem bgSource_nonneg_ae {δ : ℝ} (hδ : 0 ≤ δ) (a l : ℝ) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ bgSource δ a l x :=
  Filter.Eventually.of_forall fun x ↦ by
    rw [bgSource_apply]; exact add_nonneg hδ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

/-- Temperature profile `u_J` for `J = δ + χ_{I(a, l)}`. -/
noncomputable def bgSol (α δ a l x : ℝ) : ℝ := robinSol α (bgSource δ a l) x

/-- Definitional unfolding of `bgSol`. -/
theorem bgSol_def (α δ a l x : ℝ) : bgSol α δ a l x = robinSol α (bgSource δ a l) x := rfl

/-- Decomposition of `bgSol` into the uniform background term and the single-interval term. -/
theorem bgSol_eq {α : ℝ} (δ a l : ℝ) {x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    bgSol α δ a l x = δ * (-(1 / 2 : ℝ) * x ^ 2 + Real.pi / α + Real.pi ^ 2 / 2) +
      robinSol α ((heatInterval a l).indicator 1) x := by
  rw [bgSol_def]
  have hfun : bgSource δ a l = fun y ↦ δ * (1 : ℝ) + 1 * (heatInterval a l).indicator 1 y := by
    ext y; rw [bgSource_apply]; ring
  rw [hfun, robinSol_const_mul_add_const_mul α δ 1 intervalIntegrable_const
    (intervalIntegrable_indicator_heatInterval a l) x, one_mul, robinSol_one hα hx]

/-- Reflection symmetry `bgSol α δ (-a) l (-x) = bgSol α δ a l x`. -/
@[simp]
theorem bgSol_comp_neg (α δ a l x : ℝ) : bgSol α δ (-a) l (-x) = bgSol α δ a l x := by
  rw [bgSol_def, bgSol_def, ← robinSol_comp_neg]; congr 1; ext y; exact bgSource_comp_neg δ a l y

/-- Reflection invariance `rodOsc (bgSol α δ (-a) l) = rodOsc (bgSol α δ a l)`. -/
@[simp]
theorem rodOsc_bgSol_neg (α δ a l : ℝ) : rodOsc (bgSol α δ (-a) l) = rodOsc (bgSol α δ a l) := by
  rw [show bgSol α δ (-a) l = fun x ↦ bgSol α δ a l (-x) by
    ext x; rw [← neg_neg x, bgSol_comp_neg, neg_neg], rodOsc_comp_neg]

private lemma inv_mul_robinParam {α : ℝ} (hα : 0 < α) :
    α⁻¹ * robinParam α = 1 - Real.pi * robinParam α := by
  rw [one_sub_pi_mul_robinParam hα, robinParam_def]
  field_simp [hα.ne', show 1 + α * Real.pi ≠ 0 by positivity]

private lemma mul_robinParam_lt_one_of_le {α a l : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ≤ Real.pi - l) : a * robinParam α < 1 := by
  have hc := robinParam_pos hα
  exact ((mul_le_mul_of_nonneg_right ha hc.le).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [hl.1]) hc)).trans (pi_mul_robinParam_lt_one hα)

private lemma bgSol_of_le {α δ a l x : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) (hx : x ∈ Set.Icc (-Real.pi) (a - l)) :
    bgSol α δ a l x = -(δ / 2) * x ^ 2 + l * (1 - a * robinParam α) * x +
      δ * (Real.pi / α + Real.pi ^ 2 / 2) + l * ((robinParam α)⁻¹ - a) := by
  rw [bgSol_eq δ a l hα ⟨hx.1, hx.2.trans (by linarith [ha.2, hl.1])⟩,
    robinSol_indicator_heatInterval_of_le hα hl.1.le (by linarith [hl.2, ha.1])
      (by linarith [ha.2]) hx.2]; ring

private lemma bgSol_of_mem {α δ a l x : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) (hx : x ∈ Set.Icc (a - l) (a + l)) :
    bgSol α δ a l x = -((1 + δ) / 2) * x ^ 2 + a * (1 - l * robinParam α) * x +
      δ * (Real.pi / α + Real.pi ^ 2 / 2) + l / robinParam α - (a ^ 2 + l ^ 2) / 2 := by
  rw [bgSol_eq δ a l hα ⟨by linarith [hl.2, ha.1, hx.1], by linarith [ha.2, hx.2]⟩,
    robinSol_indicator_heatInterval_of_mem hα (by linarith [hl.2, ha.1]) (by linarith [ha.2])
      hx.1 hx.2]; ring

private lemma bgSol_of_ge {α δ a l x : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) (hx : x ∈ Set.Icc (a + l) Real.pi) :
    bgSol α δ a l x = -(δ / 2) * x ^ 2 - l * (1 + a * robinParam α) * x +
      δ * (Real.pi / α + Real.pi ^ 2 / 2) + l * ((robinParam α)⁻¹ + a) := by
  rw [bgSol_eq δ a l hα ⟨by linarith [hl.2, ha.1, hl.1, hx.1], hx.2⟩,
    robinSol_indicator_heatInterval_of_ge hα hl.1.le (by linarith [hl.2, ha.1])
      (by linarith [ha.2]) hx.1]; ring

/-! ### Endpoint values and minimum on `[-π, π]` -/

/-- Exact left-endpoint value `bgSol α δ a l (-π) = α⁻¹ (π δ + l (1 - a c_α))`. -/
theorem bgSol_neg_pi {α δ a l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) :
    bgSol α δ a l (-Real.pi) = α⁻¹ * (Real.pi * δ + l * (1 - a * robinParam α)) := by
  rw [bgSol_of_le hα hl ha ⟨le_rfl, by linarith [hl.2, ha.1]⟩, inv_robinParam hα, div_eq_mul_inv]
  linear_combination l * a * inv_mul_robinParam hα

/-- Exact right-endpoint value `bgSol α δ a l π = α⁻¹ (π δ + l (1 + a c_α))`. -/
theorem bgSol_pos_pi {α δ a l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) :
    bgSol α δ a l Real.pi = α⁻¹ * (Real.pi * δ + l * (1 + a * robinParam α)) := by
  rw [bgSol_of_ge hα hl ha ⟨by linarith [ha.2], le_rfl⟩, inv_robinParam hα, div_eq_mul_inv]
  linear_combination -l * a * inv_mul_robinParam hα

/-- The left endpoint temperature is at most the right endpoint temperature for `a ∈ [0, π - l]`. -/
theorem bgSol_left_le_right {α δ a l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) : bgSol α δ a l (-Real.pi) ≤ bgSol α δ a l Real.pi := by
  rw [bgSol_neg_pi hα hl ha, bgSol_pos_pi hα hl ha]
  have hc := robinParam_pos hα
  linarith [show 0 ≤ 2 * α⁻¹ * l * robinParam α * a by positivity [hl.1, ha.1]]

/-- Endpoint equality `bgSol α δ a l (-π) = bgSol α δ a l π` holds iff `a = 0`. -/
theorem bgSol_left_eq_right_iff {α δ a l : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (ha : a ∈ Set.Icc 0 (Real.pi - l)) :
    bgSol α δ a l (-Real.pi) = bgSol α δ a l Real.pi ↔ a = 0 := by
  rw [bgSol_neg_pi hα hl ha, bgSol_pos_pi hα hl ha]
  have hc := robinParam_pos hα
  have hcoef : 2 * α⁻¹ * l * robinParam α ≠ 0 := by positivity [hl.1]
  exact ⟨fun heq ↦ (mul_eq_zero.mp (by linarith : 2 * α⁻¹ * l * robinParam α * a = 0)).resolve_left
    hcoef, fun ha0 ↦ by rw [ha0]; ring⟩

/-- The background-plus-interval temperature profile achieves its minimum on `[-π, π]` at `-π`. -/
theorem bgSol_isMinOn_left {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l)) :
    IsMinOn (bgSol α δ a l) (Set.Icc (-Real.pi) Real.pi) (-Real.pi) := by
  intro x hx
  have hmin := min_endpoint_le_robinSol hα (intervalIntegrable_bgSource δ a l)
    (bgSource_nonneg_ae hδ a l) hx
  change min (bgSol α δ a l (-Real.pi)) (bgSol α δ a l Real.pi) ≤ bgSol α δ a l x at hmin
  rwa [min_eq_left (bgSol_left_le_right hα hl ha)] at hmin

/-! ### Exact piecewise oscillation and `maxOscH` -/

/-- The candidate oscillation expression `H_α(a, l, δ)` when `bgSol` peaks in `I(a, l)`. -/
noncomputable def maxOscH (α a l δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 - l * robinParam α) ^ 2 / (1 + δ) - 1) * a ^ 2 +
    (l / (1 + α * Real.pi)) * a + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2

/-- Definitional unfolding of `maxOscH`. -/
theorem maxOscH_def (α a l δ : ℝ) :
    maxOscH α a l δ = (1 / 2 : ℝ) * ((1 - l * robinParam α) ^ 2 / (1 + δ) - 1) * a ^ 2 +
      (l / (1 + α * Real.pi)) * a + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 := rfl

/-- Evaluation of `maxOscH` at `a = 0`. -/
@[simp]
theorem maxOscH_zero (α l δ : ℝ) :
    maxOscH α 0 l δ = Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 := by rw [maxOscH_def]; ring

private lemma bgSol_le_at_knot_right {α δ a l x : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hx : x ∈ Set.Icc (a + l) Real.pi) : bgSol α δ a l x ≤ bgSol α δ a l (a + l) := by
  rw [bgSol_of_ge hα hl ha hx, bgSol_of_ge hα hl ha ⟨le_rfl, by linarith [ha.2]⟩]
  have hc := robinParam_pos hα
  have hslope : 0 ≤ l * (1 + δ) + a * (δ + l * robinParam α) := by positivity [hl.1, ha.1]
  linarith [mul_nonneg hslope (sub_nonneg.mpr hx.1),
    show 0 ≤ (δ / 2) * (x - (a + l)) ^ 2 by positivity]

private lemma bgSol_mid_le_vertex {α δ a l x : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hx : x ∈ Set.Icc (a - l) (a + l))
    (hx₀ : a * (1 - l * robinParam α) / (1 + δ) ∈ Set.Icc (a - l) (a + l)) :
    bgSol α δ a l x ≤ bgSol α δ a l (a * (1 - l * robinParam α) / (1 + δ)) := by
  let x₀ := a * (1 - l * robinParam α) / (1 + δ)
  rw [bgSol_of_mem hα hl ha hx, bgSol_of_mem hα hl ha hx₀]
  have hid : -((1 + δ) / 2) * x ^ 2 + a * (1 - l * robinParam α) * x +
        δ * (Real.pi / α + Real.pi ^ 2 / 2) + l / robinParam α - (a ^ 2 + l ^ 2) / 2 -
      (-((1 + δ) / 2) * x₀ ^ 2 + a * (1 - l * robinParam α) * x₀ +
        δ * (Real.pi / α + Real.pi ^ 2 / 2) + l / robinParam α - (a ^ 2 + l ^ 2) / 2) =
      -((1 + δ) / 2) * (x - x₀) ^ 2 := by
    dsimp only [x₀]; field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
  linarith [show 0 ≤ ((1 + δ) / 2) * (x - x₀) ^ 2 by positivity]

private lemma bgSol_mid_vertex_mem {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : a * (δ + l * robinParam α) ≤ l * (1 + δ)) :
    a * (1 - l * robinParam α) / (1 + δ) ∈ Set.Icc (a - l) (a + l) := by
  have h1δ : 0 < 1 + δ := by linarith
  have hc := robinParam_pos hα
  have hlc_lt := (mul_lt_mul_of_pos_right hl.2 hc).trans (pi_mul_robinParam_lt_one hα)
  exact ⟨(le_div_iff₀ h1δ).mpr (by linarith),
    (div_le_iff₀ h1δ).mpr (by nlinarith [ha.1, hl.1, mul_pos hl.1 hc])⟩

/-- In the interior-peak regime `a(δ + l c_α) ≤ l(1 + δ)`, `bgSol` attains its maximum on
`[-π, π]` at `x₀ = a(1 - l c_α) / (1 + δ)`. -/
theorem bgSol_isMaxOn_of_le {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : a * (δ + l * robinParam α) ≤ l * (1 + δ)) :
    IsMaxOn (bgSol α δ a l) (Set.Icc (-Real.pi) Real.pi)
      (a * (1 - l * robinParam α) / (1 + δ)) := by
  have hx₀_mem := bgSol_mid_vertex_mem hα hδ hl ha hcrit
  intro x hx
  rcases le_total x (a - l) with hxL | hxL
  · have hstep1 : bgSol α δ a l x ≤ bgSol α δ a l (a - l) := by
      rw [bgSol_of_le hα hl ha ⟨hx.1, hxL⟩,
        bgSol_of_le hα hl ha ⟨by linarith [hl.2, ha.1], le_rfl⟩]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcrit) (sub_nonpos.mpr hxL),
        show 0 ≤ (δ / 2) * (x - (a - l)) ^ 2 by positivity]
    exact hstep1.trans (bgSol_mid_le_vertex hα hδ hl ha ⟨le_rfl, by linarith [hl.1]⟩ hx₀_mem)
  · rcases le_total x (a + l) with hxM | hxR
    · exact bgSol_mid_le_vertex hα hδ hl ha ⟨hxL, hxM⟩ hx₀_mem
    · exact (bgSol_le_at_knot_right hα hδ hl ha ⟨hxR, hx.2⟩).trans
        (bgSol_mid_le_vertex hα hδ hl ha ⟨by linarith [hl.1], le_rfl⟩ hx₀_mem)

/-- In the interior-peak regime `a(δ + l c_α) ≤ l(1 + δ)`, `rodOsc (bgSol α δ a l)` equals
`maxOscH α a l δ`. -/
theorem rodOsc_bgSol_of_le {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : a * (δ + l * robinParam α) ≤ l * (1 + δ)) :
    rodOsc (bgSol α δ a l) = maxOscH α a l δ := by
  let x₀ := a * (1 - l * robinParam α) / (1 + δ)
  have hx₀_mem : x₀ ∈ Set.Icc (a - l) (a + l) := bgSol_mid_vertex_mem hα hδ hl ha hcrit
  rw [rodOsc_eq_sub ⟨by linarith [hl.2, ha.1, hx₀_mem.1], by linarith [ha.2, hx₀_mem.2]⟩
    (bgSol_isMaxOn_of_le hα hδ hl ha hcrit) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    (bgSol_isMinOn_left hα hδ hl ha), bgSol_of_mem hα hl ha hx₀_mem, bgSol_neg_pi hα hl ha,
    div_eq_mul_inv l (robinParam α), inv_robinParam hα, maxOscH_def]
  dsimp only [x₀]; rw [robinParam_def]
  field_simp [hα.ne', show (1 : ℝ) + δ ≠ 0 by linarith, show 1 + α * Real.pi ≠ 0 by positivity]
  ring

private lemma pos_delta_of_crit_lt {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : l * (1 + δ) < a * (δ + l * robinParam α)) : 0 < δ := by
  by_contra hnot
  have hδ0 : δ = 0 := le_antisymm (le_of_not_gt hnot) hδ
  rw [hδ0, zero_add, add_zero, mul_one] at hcrit
  have hc := robinParam_pos hα
  nlinarith [mul_le_mul_of_nonneg_right ha.2 (mul_nonneg hl.1.le hc.le),
    mul_lt_mul_of_pos_right (by linarith [hl.1] : Real.pi - l < Real.pi) (mul_pos hl.1 hc),
    mul_lt_mul_of_pos_left (pi_mul_robinParam_lt_one hα) hl.1]

private lemma bgSol_left_vertex_mem {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : l * (1 + δ) < a * (δ + l * robinParam α)) :
    l * (1 - a * robinParam α) / δ ∈ Set.Icc (-Real.pi) (a - l) :=
  ⟨by have := div_pos (mul_pos hl.1 (sub_pos.mpr (mul_robinParam_lt_one_of_le hα hl ha.2))) hδ
      linarith [Real.pi_pos], ((div_lt_iff₀ hδ).mpr (by linarith)).le⟩

/-- In the left-peak regime `l(1 + δ) < a(δ + l c_α)` (forcing `0 < δ`), `bgSol` attains its
maximum on `[-π, π]` at `x_left = l(1 - a c_α) / δ ∈ (0, a - l)`. -/
theorem bgSol_isMaxOn_of_gt {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : l * (1 + δ) < a * (δ + l * robinParam α)) :
    IsMaxOn (bgSol α δ a l) (Set.Icc (-Real.pi) Real.pi) (l * (1 - a * robinParam α) / δ) := by
  have hδ_pos := pos_delta_of_crit_lt hα hδ hl ha hcrit
  let xL := l * (1 - a * robinParam α) / δ
  have hxL_mem := bgSol_left_vertex_mem hα hδ_pos hl ha hcrit
  have hleft_le_xL : ∀ x ∈ Set.Icc (-Real.pi) (a - l), bgSol α δ a l x ≤ bgSol α δ a l xL := by
    intro x hx; rw [bgSol_of_le hα hl ha hx, bgSol_of_le hα hl ha hxL_mem]
    have hid : -(δ / 2) * x ^ 2 + l * (1 - a * robinParam α) * x +
          δ * (Real.pi / α + Real.pi ^ 2 / 2) + l * ((robinParam α)⁻¹ - a) -
        (-(δ / 2) * xL ^ 2 + l * (1 - a * robinParam α) * xL +
          δ * (Real.pi / α + Real.pi ^ 2 / 2) + l * ((robinParam α)⁻¹ - a)) =
        -(δ / 2) * (x - xL) ^ 2 := by dsimp only [xL]; field_simp [hδ_pos.ne']; ring
    linarith [show 0 ≤ (δ / 2) * (x - xL) ^ 2 by positivity]
  have hmid_le_knotL : ∀ x ∈ Set.Icc (a - l) (a + l), bgSol α δ a l x ≤ bgSol α δ a l (a - l) := by
    intro x hx; rw [bgSol_of_mem hα hl ha hx, bgSol_of_mem hα hl ha ⟨le_rfl, by linarith [hl.1]⟩]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcrit.le) (sub_nonneg.mpr hx.1),
      show 0 ≤ ((1 + δ) / 2) * (x - (a - l)) ^ 2 by positivity]
  have hknotL : a - l ∈ Set.Icc (-Real.pi) (a - l) := ⟨by linarith [hl.2, ha.1], le_rfl⟩
  intro x hx
  rcases le_total x (a - l) with hxL | hxL
  · exact hleft_le_xL x ⟨hx.1, hxL⟩
  · rcases le_total x (a + l) with hxM | hxR
    · exact (hmid_le_knotL x ⟨hxL, hxM⟩).trans (hleft_le_xL (a - l) hknotL)
    · exact (bgSol_le_at_knot_right hα hδ hl ha ⟨hxR, hx.2⟩).trans
        ((hmid_le_knotL (a + l) ⟨by linarith [hl.1], le_rfl⟩).trans (hleft_le_xL (a - l) hknotL))

/-- In the left-peak regime `l(1 + δ) < a(δ + l c_α)`, `rodOsc (bgSol α δ a l)` equals
`(π δ + l(1 - a c_α))^2 / (2 δ)`. -/
theorem rodOsc_bgSol_of_gt {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : l * (1 + δ) < a * (δ + l * robinParam α)) :
    rodOsc (bgSol α δ a l) = (Real.pi * δ + l * (1 - a * robinParam α)) ^ 2 / (2 * δ) := by
  have hδ_pos := pos_delta_of_crit_lt hα hδ hl ha hcrit
  have hxL_left := bgSol_left_vertex_mem hα hδ_pos hl ha hcrit
  rw [rodOsc_eq_sub ⟨hxL_left.1, hxL_left.2.trans (by linarith [ha.2, hl.1])⟩
    (bgSol_isMaxOn_of_gt hα hδ hl ha hcrit) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    (bgSol_isMinOn_left hα hδ hl ha), bgSol_of_le hα hl ha hxL_left, bgSol_neg_pi hα hl ha,
    inv_robinParam hα, robinParam_def]
  field_simp [hδ_pos.ne', hα.ne', show 1 + α * Real.pi ≠ 0 by positivity]; ring

private lemma div_sub_maxOscH_eq {α a l δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    (Real.pi * δ + l * (1 - a * robinParam α)) ^ 2 / (2 * δ) - maxOscH α a l δ =
      (a * (δ + l * robinParam α) - l * (1 + δ)) ^ 2 / (2 * δ * (1 + δ)) := by
  have h1δ : 1 + δ ≠ 0 := by linarith
  have hden : 1 + α * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  rw [maxOscH_def, robinParam_def]; field_simp [hδ.ne', h1δ, hden]; ring

/-- In the left-peak regime `l(1 + δ) < a(δ + l c_α)`, `maxOscH α a l δ` strictly
underestimates `rodOsc (bgSol α δ a l)`. -/
theorem maxOscH_lt_rodOsc_bgSol {α δ a l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l))
    (hcrit : l * (1 + δ) < a * (δ + l * robinParam α)) :
    maxOscH α a l δ < rodOsc (bgSol α δ a l) := by
  have hδ_pos := pos_delta_of_crit_lt hα hδ hl ha hcrit
  rw [rodOsc_bgSol_of_gt hα hδ hl ha hcrit]
  have hdiff := div_sub_maxOscH_eq (a := a) (l := l) hα hδ_pos
  linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hcrit)) (by positivity : 0 < 2 * δ * (1 + δ))]

/-- Agreement of `maxOscH` and the left-peak formula on `a(δ + l c_α) = l(1 + δ)`. -/
theorem maxOscH_eq_of_crit_eq {α a l δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hcrit : a * (δ + l * robinParam α) = l * (1 + δ)) :
    maxOscH α a l δ = (Real.pi * δ + l * (1 - a * robinParam α)) ^ 2 / (2 * δ) := by
  have hdiff := div_sub_maxOscH_eq (a := a) (l := l) hα hδ
  rw [hcrit, sub_self, zero_pow two_ne_zero, zero_div] at hdiff; linarith

/-! ### Candidate center `a_0` -/

/-- Candidate maximizing center `a_0` for `maxOscH` over `[0, π - l]`. -/
noncomputable def maxOscCandCenter (α l δ : ℝ) : ℝ :=
  (1 + δ) * l / ((1 + α * Real.pi) * (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2))

/-- Definitional unfolding of `maxOscCandCenter`. -/
theorem maxOscCandCenter_def (α l δ : ℝ) :
    maxOscCandCenter α l δ = (1 + δ) * l /
      ((1 + α * Real.pi) * (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2)) := rfl

/-- Positivity of the denominator factor `δ + 2 l c_α - l^2 c_α^2`. -/
theorem maxOscCandCenter_denom_pos {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : 0 < δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2 := by
  have hc := robinParam_pos hα
  have hlc_lt := (mul_lt_mul_of_pos_right hl.2 hc).trans (pi_mul_robinParam_lt_one hα)
  linarith [mul_pos (mul_pos hl.1 hc) (by linarith : 0 < 2 - l * robinParam α),
    show l * robinParam α * (2 - l * robinParam α) =
      2 * l * robinParam α - l ^ 2 * robinParam α ^ 2 by ring]

/-- Strict positivity of the candidate center `a_0(α, l, δ)`. -/
theorem maxOscCandCenter_pos {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : 0 < maxOscCandCenter α l δ := by
  rw [maxOscCandCenter_def]
  exact div_pos (mul_pos (by linarith) hl.1)
    (mul_pos (by positivity [Real.pi_pos]) (maxOscCandCenter_denom_pos hα hl hδ))

/-- Crucial invariant: `a_0(δ + l c_α) < l(1 + δ)`, so `a_0` stays in the interior-peak regime. -/
theorem maxOscCandCenter_mul_lt {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : maxOscCandCenter α l δ * (δ + l * robinParam α) < l * (1 + δ) := by
  rw [maxOscCandCenter_def]
  have hD := maxOscCandCenter_denom_pos hα hl hδ
  have hc := robinParam_pos hα
  have hlc_lt := (mul_lt_mul_of_pos_right hl.2 hc).trans (pi_mul_robinParam_lt_one hα)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (by positivity [Real.pi_pos]) hD)]
  have hgap_pos : 0 < (1 + α * Real.pi) *
      (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2) - (δ + l * robinParam α) := by
    rw [show (1 + α * Real.pi) * (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2) -
        (δ + l * robinParam α) = α * Real.pi * (δ + 2 * l * robinParam α -
        l ^ 2 * robinParam α ^ 2) + l * robinParam α * (1 - l * robinParam α) by ring]
    exact add_pos (mul_pos (mul_pos hα Real.pi_pos) hD)
      (mul_pos (mul_pos hl.1 hc) (sub_pos.mpr hlc_lt))
  nlinarith [mul_pos hl.1 (by linarith : 0 < 1 + δ)]

private lemma maxOscQuad_denom_pos {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) :
    0 < (Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ := by
  have h1 : 0 < Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2 := by
    have hpi : 0 ≤ Real.pi ^ 2 * δ := by positivity
    linarith [mul_pos hl.1 (by linarith [hl.1, hl.2] : 0 < 2 * Real.pi - l),
      show l * (2 * Real.pi - l) = 2 * Real.pi * l - l ^ 2 by ring]
  have h2 : 0 < 2 * (Real.pi * δ + l) * α := by positivity [hl.1, Real.pi_pos]
  nlinarith [sq_pos_of_pos hα]

private lemma maxOscQuad_denom_eq {α l δ : ℝ} (hα : 0 < α) :
    (1 + α * Real.pi) ^ 2 * (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2) =
      (Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ := by
  rw [robinParam_def]; field_simp [show 1 + α * Real.pi ≠ 0 by positivity [Real.pi_pos]]; ring

private lemma maxOscCandCenter_sub_eq_quad {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) :
    ((Real.pi - l) - maxOscCandCenter α l δ) *
      ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ) =
      (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
          3 * Real.pi * l ^ 2 + l ^ 3) * α ^ 2 +
        (2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2) * α +
        (δ * (Real.pi - l) - (1 + δ) * l) := by
  rw [show maxOscCandCenter α l δ = (1 + δ) * l * (1 + α * Real.pi) /
      ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ) by
    rw [maxOscCandCenter_def, ← maxOscQuad_denom_eq hα]
    field_simp [show 1 + α * Real.pi ≠ 0 by positivity [Real.pi_pos],
      (maxOscCandCenter_denom_pos hα hl hδ).ne'],
    sub_mul, div_mul_cancel₀ _ (maxOscQuad_denom_pos hα hl hδ).ne']; ring

private lemma maxOscH_eq_sub_D {α a l δ : ℝ} (h1δ : 1 + δ ≠ 0) :
    maxOscH α a l δ =
      -((δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2) / (2 * (1 + δ))) * a ^ 2 +
        (l / (1 + α * Real.pi)) * a + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 := by
  rw [maxOscH_def]; field_simp [h1δ]; ring

private lemma maxOscH_sub_candCenter {α a l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) :
    maxOscH α a l δ = maxOscH α (maxOscCandCenter α l δ) l δ -
      ((δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2) / (2 * (1 + δ))) *
        (a - maxOscCandCenter α l δ) ^ 2 := by
  have h1δ : 1 + δ ≠ 0 := by linarith
  rw [maxOscH_eq_sub_D h1δ, maxOscH_eq_sub_D h1δ, maxOscCandCenter_def]
  field_simp [h1δ, show 1 + α * Real.pi ≠ 0 by positivity [Real.pi_pos],
    (maxOscCandCenter_denom_pos hα hl hδ).ne']; ring

private lemma strictMonoOn_maxOscH_left {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) :
    StrictMonoOn (fun a ↦ maxOscH α a l δ) (Set.Iic (maxOscCandCenter α l δ)) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rw [maxOscH_sub_candCenter (a := a₁) hα hl hδ, maxOscH_sub_candCenter (a := a₂) hα hl hδ]
  have hD := div_pos (maxOscCandCenter_denom_pos hα hl hδ) (by linarith : 0 < 2 * (1 + δ))
  have hle2 : a₂ - maxOscCandCenter α l δ ≤ 0 := sub_nonpos.mpr ha₂
  nlinarith [show (a₂ - maxOscCandCenter α l δ) ^ 2 < (a₁ - maxOscCandCenter α l δ) ^ 2 by
    nlinarith]

private lemma strictAntiOn_maxOscH_right {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) :
    StrictAntiOn (fun a ↦ maxOscH α a l δ) (Set.Ici (maxOscCandCenter α l δ)) := by
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rw [maxOscH_sub_candCenter (a := a₁) hα hl hδ, maxOscH_sub_candCenter (a := a₂) hα hl hδ]
  have hD := div_pos (maxOscCandCenter_denom_pos hα hl hδ) (by linarith : 0 < 2 * (1 + δ))
  have hle1 : 0 ≤ a₁ - maxOscCandCenter α l δ := sub_nonneg.mpr ha₁
  nlinarith [show (a₁ - maxOscCandCenter α l δ) ^ 2 < (a₂ - maxOscCandCenter α l δ) ^ 2 by
    nlinarith]

/-! ### Transitional Robin parameter `α_0`, `α_g`, and optimal center `a_g` -/

/-- Positive transitional Robin parameter `α_0(l, δ)` where `a_0(α, l, δ) = π - l`. -/
noncomputable def maxOscAlphaRoot (l δ : ℝ) : ℝ :=
  (-2 * Real.pi ^ 2 * δ + 3 * Real.pi * δ * l - Real.pi * l + 2 * l ^ 2 + l * Real.sqrt
      ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2))) /
    (2 * (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
      3 * Real.pi * l ^ 2 + l ^ 3))

/-- Definitional unfolding of `maxOscAlphaRoot`. -/
theorem maxOscAlphaRoot_def (l δ : ℝ) :
    maxOscAlphaRoot l δ =
      (-2 * Real.pi ^ 2 * δ + 3 * Real.pi * δ * l - Real.pi * l + 2 * l ^ 2 + l * Real.sqrt
          ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2))) /
        (2 * (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
          3 * Real.pi * l ^ 2 + l ^ 3)) := rfl

/-- Positivity of the denominator in `maxOscAlphaRoot l δ` for `l ∈ (0, π)` and `0 ≤ δ`. -/
theorem maxOscAlphaRoot_denom_pos {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    0 < 2 * (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
      3 * Real.pi * l ^ 2 + l ^ 3) := by
  rw [show Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
      3 * Real.pi * l ^ 2 + l ^ 3 =
    (Real.pi - l) * (Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) by ring]
  have h1 : 0 < Real.pi - l := sub_pos.mpr hl.2
  have h2 : 0 < Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2 := by
    have hpi : 0 ≤ Real.pi ^ 2 * δ := by positivity
    linarith [mul_pos hl.1 (by linarith [hl.1, hl.2] : 0 < 2 * Real.pi - l),
      show l * (2 * Real.pi - l) = 2 * Real.pi * l - l ^ 2 by ring]
  positivity

private lemma maxOscQuadA_pos {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    0 < Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
      3 * Real.pi * l ^ 2 + l ^ 3 := by
  linarith [maxOscAlphaRoot_denom_pos hl hδ]

/-- Positivity of the radicand inside `maxOscAlphaRoot l δ` for `0 ≤ δ`. -/
theorem maxOscAlphaRoot_radicand_pos (l : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < (1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2) := by
  rw [show Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2 =
    Real.pi ^ 2 * δ + 8 * (l - Real.pi) ^ 2 + Real.pi ^ 2 by ring]
  exact mul_pos (by linarith) (by positivity [Real.pi_pos])

private lemma maxOscQuad_disc_sq (l : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2) ^ 2 -
      4 * (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
          3 * Real.pi * l ^ 2 + l ^ 3) * (δ * (Real.pi - l) - (1 + δ) * l) =
      (l * Real.sqrt ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 -
        16 * Real.pi * l + 8 * l ^ 2))) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (maxOscAlphaRoot_radicand_pos l hδ).le]; ring

private lemma quad_root_eq_zero {A B C R : ℝ} (hA : A ≠ 0) (hdisc : B ^ 2 - 4 * A * C = R ^ 2) :
    A * ((-B + R) / (2 * A)) ^ 2 + B * ((-B + R) / (2 * A)) + C = 0 := by
  calc A * ((-B + R) / (2 * A)) ^ 2 + B * ((-B + R) / (2 * A)) + C
      = (R ^ 2 - (B ^ 2 - 4 * A * C)) / (4 * A) := by field_simp [hA]; ring
    _ = 0 := by rw [hdisc, sub_self, zero_div]

private lemma quad_factor_roots {A B C R α : ℝ} (hA : A ≠ 0) (hdisc : B ^ 2 - 4 * A * C = R ^ 2) :
    A * α ^ 2 + B * α + C = A * (α - (-B - R) / (2 * A)) * (α - (-B + R) / (2 * A)) := by
  calc A * α ^ 2 + B * α + C
      = A * α ^ 2 + B * α + (B ^ 2 - R ^ 2) / (4 * A) := by rw [← hdisc]; field_simp [hA]; ring
    _ = A * (α - (-B - R) / (2 * A)) * (α - (-B + R) / (2 * A)) := by field_simp [hA]; ring

/-- Strict positivity of `maxOscAlphaRoot l δ` when `δ(π - l) < (1 + δ) l`. -/
theorem maxOscAlphaRoot_pos {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ)
    (hcrit : δ * (Real.pi - l) < (1 + δ) * l) : 0 < maxOscAlphaRoot l δ := by
  rw [maxOscAlphaRoot_def]
  let B := 2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2
  let R := l * Real.sqrt
    ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2))
  have hdisc := maxOscQuad_disc_sq l hδ
  have hAC := mul_neg_of_pos_of_neg (maxOscQuadA_pos hl hδ) (sub_neg.mpr hcrit)
  have hB_lt_R : B < R := (abs_lt_of_sq_lt_sq' (by dsimp only [B, R]; linarith)
    (mul_nonneg hl.1.le (Real.sqrt_nonneg _))).2
  exact div_pos (by dsimp only [B, R] at hB_lt_R; linarith) (maxOscAlphaRoot_denom_pos hl hδ)

/-- `maxOscAlphaRoot l δ` solves the quadratic equation characterizing `a_0(α, l, δ) = π - l`. -/
theorem maxOscAlphaRoot_sq_eq {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    (Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * (maxOscAlphaRoot l δ) ^ 2 +
      ((2 * (Real.pi * δ + l) * (Real.pi - l) - Real.pi * l * (1 + δ)) / (Real.pi - l)) *
        maxOscAlphaRoot l δ + (δ - (1 + δ) * l / (Real.pi - l)) = 0 := by
  let A := Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
    3 * Real.pi * l ^ 2 + l ^ 3
  let B := 2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2
  let C := δ * (Real.pi - l) - (1 + δ) * l
  let R := l * Real.sqrt
    ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2))
  have hclear : A * (maxOscAlphaRoot l δ) ^ 2 + B * maxOscAlphaRoot l δ + C = 0 := by
    rw [show maxOscAlphaRoot l δ = (-B + R) / (2 * A) by rw [maxOscAlphaRoot_def]; ring]
    exact quad_root_eq_zero (maxOscQuadA_pos hl hδ).ne' (maxOscQuad_disc_sq l hδ)
  have hpl : Real.pi - l ≠ 0 := (sub_pos.mpr hl.2).ne'
  rw [show (Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * (maxOscAlphaRoot l δ) ^ 2 +
      ((2 * (Real.pi * δ + l) * (Real.pi - l) - Real.pi * l * (1 + δ)) / (Real.pi - l)) *
        maxOscAlphaRoot l δ + (δ - (1 + δ) * l / (Real.pi - l)) =
      (Real.pi - l)⁻¹ * (A * (maxOscAlphaRoot l δ) ^ 2 + B * maxOscAlphaRoot l δ + C) by
    dsimp only [A, B, C]; field_simp [hpl]; ring, hclear, mul_zero]

private lemma maxOscQuadB_pos_of_le {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ)
    (hle : (1 + δ) * l ≤ δ * (Real.pi - l)) :
    0 < 2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2 := by
  have hpi_le := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have h3 := mul_pos (by positivity [hl.1, Real.pi_pos] : 0 < Real.pi * δ + 2 * l)
    (sub_pos.mpr hl.2)
  linarith [show 2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2 =
    2 * (Real.pi * δ + l) * (Real.pi - l) - Real.pi * l * (1 + δ) by ring]

private lemma maxOscCandCenter_sub_factor {α l δ : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    ∃ r₁ < (0 : ℝ),
      ((Real.pi - l) - maxOscCandCenter α l δ) *
        ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ) =
      (Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
          3 * Real.pi * l ^ 2 + l ^ 3) * (α - r₁) * (α - maxOscAlphaRoot l δ) := by
  let A := Real.pi ^ 3 * δ - Real.pi ^ 2 * δ * l + 2 * Real.pi ^ 2 * l -
    3 * Real.pi * l ^ 2 + l ^ 3
  let B := 2 * Real.pi ^ 2 * δ - 3 * Real.pi * δ * l + Real.pi * l - 2 * l ^ 2
  let C := δ * (Real.pi - l) - (1 + δ) * l
  let R := l * Real.sqrt
    ((1 + δ) * (Real.pi ^ 2 * δ + 9 * Real.pi ^ 2 - 16 * Real.pi * l + 8 * l ^ 2))
  have hA := maxOscQuadA_pos hl hδ
  have hR : 0 ≤ R := mul_nonneg hl.1.le (Real.sqrt_nonneg _)
  have hdisc := maxOscQuad_disc_sq l hδ
  let r₁ := (-B - R) / (2 * A)
  have hr₁_neg : r₁ < 0 := by
    rw [div_neg_iff]; right; refine ⟨?_, by linarith⟩
    by_cases hC : C < 0
    · linarith [(abs_lt_of_sq_lt_sq' (by dsimp only [A, B, C, R] at hA hC hdisc ⊢; nlinarith :
        B ^ 2 < R ^ 2) hR).1]
    · have hB := maxOscQuadB_pos_of_le hl hδ (by dsimp only [C] at hC; linarith)
      dsimp only [B, R] at hB hR ⊢; linarith
  refine ⟨r₁, hr₁_neg, (maxOscCandCenter_sub_eq_quad hα hl hδ).trans ?_⟩
  rw [show maxOscAlphaRoot l δ = (-B + R) / (2 * A) by rw [maxOscAlphaRoot_def]; ring]
  exact quad_factor_roots hA.ne' hdisc

/-- For `0 < α`, `l ∈ (0, π)`, `0 ≤ δ`: `a_0(α, l, δ) < π - l ↔ maxOscAlphaRoot l δ < α`. -/
theorem maxOscCandCenter_lt_sub_iff {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : maxOscCandCenter α l δ < Real.pi - l ↔ maxOscAlphaRoot l δ < α := by
  have hQ := maxOscQuad_denom_pos hα hl hδ
  have hA := maxOscQuadA_pos hl hδ
  obtain ⟨r₁, hr₁, heq⟩ := maxOscCandCenter_sub_factor hα hl hδ
  have har : 0 < α - r₁ := by linarith
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hpos := mul_pos (sub_pos.mpr hlt) hQ; rw [heq] at hpos
    linarith [(mul_pos_iff.mp hpos).elim (fun x ↦ x.2)
      (fun x ↦ absurd x.1 (not_lt.mpr (mul_pos hA har).le))]
  · have hpos := mul_pos (mul_pos hA har) (sub_pos.mpr hlt); rw [← heq] at hpos
    linarith [(mul_pos_iff.mp hpos).elim (fun x ↦ x.1) (fun x ↦ absurd x.2 (not_lt.mpr hQ.le))]

/-- For `0 < α`, `l ∈ (0, π)`, `0 ≤ δ`: `a_0(α, l, δ) = π - l ↔ α = maxOscAlphaRoot l δ`. -/
theorem maxOscCandCenter_eq_sub_iff {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : maxOscCandCenter α l δ = Real.pi - l ↔ α = maxOscAlphaRoot l δ := by
  have hQ := (maxOscQuad_denom_pos hα hl hδ).ne'
  have hA := (maxOscQuadA_pos hl hδ).ne'
  obtain ⟨r₁, hr₁, heq⟩ := maxOscCandCenter_sub_factor hα hl hδ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := heq.symm; rw [h, sub_self, zero_mul] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (mul_ne_zero hA (by linarith : α - r₁ ≠ 0))]
  · subst h; rw [sub_self, mul_zero] at heq
    linarith [(mul_eq_zero.mp heq).resolve_right hQ]

/-- For `0 < α`, `l ∈ (0, π)`, `0 ≤ δ`: `π - l < a_0(α, l, δ) ↔ α < maxOscAlphaRoot l δ`. -/
theorem sub_lt_maxOscCandCenter_iff {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : Real.pi - l < maxOscCandCenter α l δ ↔ α < maxOscAlphaRoot l δ := by
  rw [← not_le, ← not_le]; refine not_congr ?_
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, maxOscCandCenter_lt_sub_iff hα hl hδ,
    maxOscCandCenter_eq_sub_iff hα hl hδ]; tauto

/-- When `(1 + δ) l ≤ δ(π - l)`, `a_0(α, l, δ) < π - l` holds for every `α > 0`. -/
theorem maxOscCandCenter_lt_sub_of_le {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) (hle : (1 + δ) * l ≤ δ * (Real.pi - l)) :
    maxOscCandCenter α l δ < Real.pi - l := by
  have hQ := maxOscQuad_denom_pos hα hl hδ
  have hpos : 0 < (Real.pi - l - maxOscCandCenter α l δ) *
      ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ) := by
    rw [maxOscCandCenter_sub_eq_quad hα hl hδ]
    nlinarith [maxOscQuadA_pos hl hδ, maxOscQuadB_pos_of_le hl hδ hle, sub_nonneg.mpr hle,
      sq_pos_of_pos hα]
  linarith [(mul_pos_iff.mp hpos).elim (fun x ↦ x.1) (fun x ↦ absurd x.2 (not_lt.mpr hQ.le))]

/-- Critical Robin parameter `α_g(l, δ)` separating boundary and interior maximizers. -/
noncomputable def maxOscAlphaCrit (l δ : ℝ) : ℝ :=
  if δ * (Real.pi - l) < (1 + δ) * l then maxOscAlphaRoot l δ else 0

/-- Definitional unfolding of `maxOscAlphaCrit`. -/
theorem maxOscAlphaCrit_def (l δ : ℝ) :
    maxOscAlphaCrit l δ =
      if δ * (Real.pi - l) < (1 + δ) * l then maxOscAlphaRoot l δ else 0 := rfl

/-- Evaluation of `maxOscAlphaCrit` in the transitional regime `δ(π - l) < (1 + δ) l`. -/
@[simp]
theorem maxOscAlphaCrit_of_lt {l δ : ℝ} (h : δ * (Real.pi - l) < (1 + δ) * l) :
    maxOscAlphaCrit l δ = maxOscAlphaRoot l δ := ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Vanishing of `maxOscAlphaCrit` when `(1 + δ) l ≤ δ(π - l)`. -/
@[simp]
theorem maxOscAlphaCrit_of_le {l δ : ℝ} (h : (1 + δ) * l ≤ δ * (Real.pi - l)) :
    maxOscAlphaCrit l δ = 0 := ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Nonnegativity of `maxOscAlphaCrit l δ` for `l ∈ (0, π)` and `0 ≤ δ`. -/
theorem maxOscAlphaCrit_nonneg {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    0 ≤ maxOscAlphaCrit l δ := by
  by_cases h : δ * (Real.pi - l) < (1 + δ) * l
  · simp [h, (maxOscAlphaRoot_pos hl hδ h).le]
  · simp [not_lt.mp h]

/-- Characterization of `0 < maxOscAlphaCrit l δ` for `l ∈ (0, π)` and `0 ≤ δ`. -/
theorem maxOscAlphaCrit_pos_iff {l δ : ℝ} (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    0 < maxOscAlphaCrit l δ ↔ δ * (Real.pi - l) < (1 + δ) * l := by
  by_cases h : δ * (Real.pi - l) < (1 + δ) * l <;> simp [h, not_lt.mp, maxOscAlphaRoot_pos hl hδ]

private lemma not_crit_and_le_iff_lt {α l δ : ℝ} (hα : 0 < α) :
    ¬ (δ * (Real.pi - l) < (1 + δ) * l ∧ α ≤ maxOscAlphaCrit l δ) ↔ maxOscAlphaCrit l δ < α := by
  refine ⟨fun h ↦ ?_, fun h h1 ↦ by linarith⟩
  by_cases h1 : δ * (Real.pi - l) < (1 + δ) * l
  · exact not_le.mp fun hle ↦ h ⟨h1, hle⟩
  · rw [maxOscAlphaCrit_of_le (not_lt.mp h1)]; exact hα

/-- Optimal single-interval center `a_g(α, l, δ) = min(a_0(α, l, δ), π - l)`. -/
noncomputable def maxOscCenter (α l δ : ℝ) : ℝ := min (maxOscCandCenter α l δ) (Real.pi - l)

/-- Definitional unfolding of `maxOscCenter`. -/
theorem maxOscCenter_def (α l δ : ℝ) :
    maxOscCenter α l δ = min (maxOscCandCenter α l δ) (Real.pi - l) := rfl

/-- Piecewise characterization of `maxOscCenter` matching repaired equation `(4.9)`. -/
theorem maxOscCenter_eq_ite {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    maxOscCenter α l δ =
      if δ * (Real.pi - l) < (1 + δ) * l ∧ α ≤ maxOscAlphaCrit l δ then Real.pi - l
      else maxOscCandCenter α l δ := by
  rw [maxOscCenter_def]
  split_ifs with h
  · rw [maxOscAlphaCrit_of_lt h.1] at h
    exact h.2.lt_or_eq.elim
      (fun hlt ↦ min_eq_right ((sub_lt_maxOscCandCenter_iff hα hl hδ).mpr hlt).le)
      (fun heq ↦ by rw [(maxOscCandCenter_eq_sub_iff hα hl hδ).mpr heq, min_self])
  · rw [not_crit_and_le_iff_lt hα] at h
    by_cases h1 : δ * (Real.pi - l) < (1 + δ) * l
    · rw [maxOscAlphaCrit_of_lt h1] at h
      exact min_eq_left ((maxOscCandCenter_lt_sub_iff hα hl hδ).mpr h).le
    · exact min_eq_left (maxOscCandCenter_lt_sub_of_le hα hl hδ (not_lt.mp h1)).le

/-- Evaluation of `maxOscCenter` in the boundary-maximizer regime. -/
theorem maxOscCenter_of_le {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) (h1 : δ * (Real.pi - l) < (1 + δ) * l) (h2 : α ≤ maxOscAlphaCrit l δ) :
    maxOscCenter α l δ = Real.pi - l := by
  rw [maxOscCenter_eq_ite hα hl hδ, ite_eq_left_iff]; exact fun hnot ↦ absurd ⟨h1, h2⟩ hnot

/-- Evaluation of `maxOscCenter` in the interior-maximizer regime `maxOscAlphaCrit l δ < α`. -/
@[simp]
theorem maxOscCenter_of_crit_lt {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) (h : maxOscAlphaCrit l δ < α) :
    maxOscCenter α l δ = maxOscCandCenter α l δ := by
  rw [maxOscCenter_eq_ite hα hl hδ, ite_eq_right_iff]
  exact fun h1 ↦ absurd h1 ((not_crit_and_le_iff_lt hα).mpr h)

/-- Domain bounds `a_g ∈ (0, π) ∩ (-∞, π - l]` for `maxOscCenter α l δ`. -/
theorem maxOscCenter_mem {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    maxOscCenter α l δ ∈ Set.Ioo 0 Real.pi ∩ Set.Iic (Real.pi - l) := by
  rw [maxOscCenter_def]
  exact ⟨⟨lt_min (maxOscCandCenter_pos hα hl hδ) (sub_pos.mpr hl.2),
    (min_le_right _ _).trans_lt (by linarith [hl.1])⟩, min_le_right _ _⟩

/-- The optimal center `a_g` always lies strictly inside the interior-peak regime. -/
theorem maxOscCenter_mul_lt {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    maxOscCenter α l δ * (δ + l * robinParam α) < l * (1 + δ) := by
  have hc := robinParam_pos hα
  exact (mul_le_mul_of_nonneg_right (by rw [maxOscCenter_def]; exact min_le_left _ _)
    (by positivity [hl.1])).trans_lt (maxOscCandCenter_mul_lt hα hl hδ)

/-! ### Maximal single-interval temperature gap `Θ_α(l, δ)` and monotonicity -/

/-- Maximal temperature gap `Θ_α(l, δ)` over single-interval profiles of half-length `l`. -/
noncomputable def maxOscTheta (α l δ : ℝ) : ℝ :=
  if δ * (Real.pi - l) < (1 + δ) * l ∧ α ≤ maxOscAlphaCrit l δ then
    (1 / 2 : ℝ) * ((l ^ 2 * robinParam α ^ 2 - 2 * l * robinParam α - δ) * (Real.pi - l) ^ 2 /
      (1 + δ)) + l * (Real.pi - l) / (1 + α * Real.pi) + Real.pi * l + Real.pi ^ 2 * δ / 2 -
      l ^ 2 / 2
  else
    (1 / 2 : ℝ) * ((1 + δ) * l ^ 2 / ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 +
      2 * (Real.pi * δ + l) * α + δ)) + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2

/-- Definitional unfolding of `maxOscTheta`. -/
theorem maxOscTheta_def (α l δ : ℝ) :
    maxOscTheta α l δ = if δ * (Real.pi - l) < (1 + δ) * l ∧ α ≤ maxOscAlphaCrit l δ then
      (1 / 2 : ℝ) * ((l ^ 2 * robinParam α ^ 2 - 2 * l * robinParam α - δ) * (Real.pi - l) ^ 2 /
        (1 + δ)) + l * (Real.pi - l) / (1 + α * Real.pi) + Real.pi * l + Real.pi ^ 2 * δ / 2 -
        l ^ 2 / 2
    else (1 / 2 : ℝ) * ((1 + δ) * l ^ 2 / ((Real.pi ^ 2 * δ + 2 * Real.pi * l - l ^ 2) * α ^ 2 +
      2 * (Real.pi * δ + l) * α + δ)) + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 := rfl

/-- Evaluation of `maxOscTheta` in the boundary-maximizer regime. -/
theorem maxOscTheta_of_le {α l δ : ℝ} (h1 : δ * (Real.pi - l) < (1 + δ) * l)
    (h2 : α ≤ maxOscAlphaCrit l δ) : maxOscTheta α l δ = (1 / 2 : ℝ) * ((l ^ 2 * robinParam α ^ 2 -
      2 * l * robinParam α - δ) * (Real.pi - l) ^ 2 / (1 + δ)) + l * (Real.pi - l) /
      (1 + α * Real.pi) + Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 := by
  rw [maxOscTheta_def, ite_eq_left_iff]; exact fun hnot ↦ absurd ⟨h1, h2⟩ hnot

/-- Evaluation of `maxOscTheta` in the interior-maximizer regime `maxOscAlphaCrit l δ < α`. -/
@[simp]
theorem maxOscTheta_of_crit_lt {α l δ : ℝ} (hα : 0 < α) (h : maxOscAlphaCrit l δ < α) :
    maxOscTheta α l δ = (1 / 2 : ℝ) * ((1 + δ) * l ^ 2 / ((Real.pi ^ 2 * δ + 2 * Real.pi * l -
      l ^ 2) * α ^ 2 + 2 * (Real.pi * δ + l) * α + δ)) + Real.pi * l + Real.pi ^ 2 * δ / 2 -
      l ^ 2 / 2 := by
  rw [maxOscTheta_def, ite_eq_right_iff]
  exact fun h1 ↦ absurd h1 ((not_crit_and_le_iff_lt hα).mpr h)

/-- Evaluation of `maxOscTheta α l δ` as `maxOscH α (maxOscCenter α l δ) l δ`. -/
theorem maxOscTheta_eq_maxOscH {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : maxOscTheta α l δ = maxOscH α (maxOscCenter α l δ) l δ := by
  have h1δ : 1 + δ ≠ 0 := by linarith
  have h1α : 1 + α * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  rw [maxOscTheta_def, maxOscCenter_eq_ite hα hl hδ]
  split_ifs with h
  · rw [maxOscH_def]; field_simp [h1δ, h1α]; ring
  · rw [show maxOscH α (maxOscCandCenter α l δ) l δ = (1 / 2 : ℝ) * ((1 + δ) * l ^ 2 /
        ((1 + α * Real.pi) ^ 2 * (δ + 2 * l * robinParam α - l ^ 2 * robinParam α ^ 2))) +
        Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 by
      rw [maxOscH_eq_sub_D h1δ, maxOscCandCenter_def]
      field_simp [h1δ, h1α, (maxOscCandCenter_denom_pos hα hl hδ).ne']; ring,
      maxOscQuad_denom_eq hα]

/-- The temperature oscillation at `maxOscCenter α l δ` equals `maxOscTheta α l δ`. -/
theorem rodOsc_bgSol_maxOscCenter {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi)
    (hδ : 0 ≤ δ) : rodOsc (bgSol α δ (maxOscCenter α l δ) l) = maxOscTheta α l δ := by
  have hmem := maxOscCenter_mem hα hl hδ
  rw [rodOsc_bgSol_of_le hα hδ hl ⟨hmem.1.1.le, hmem.2⟩ (maxOscCenter_mul_lt hα hl hδ).le,
    maxOscTheta_eq_maxOscH hα hl hδ]

/-- Strict positivity of `maxOscTheta α l δ` for `0 < α`, `l ∈ (0, π)`, and `0 ≤ δ`. -/
theorem maxOscTheta_pos {α l δ : ℝ} (hα : 0 < α) (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) :
    0 < maxOscTheta α l δ := by
  rw [maxOscTheta_eq_maxOscH hα hl hδ]
  have h0_lt := strictMonoOn_maxOscH_left hα hl hδ (maxOscCandCenter_pos hα hl hδ).le
    (by rw [maxOscCenter_def]; exact min_le_left _ _) (maxOscCenter_mem hα hl hδ).1.1
  have h0_pos : 0 < maxOscH α 0 l δ := by
    rw [maxOscH_zero]
    linarith [mul_pos hl.1 (by linarith [hl.1, hl.2] : 0 < Real.pi - l / 2),
      show 0 ≤ Real.pi ^ 2 * δ / 2 by positivity,
      show l * (Real.pi - l / 2) + Real.pi ^ 2 * δ / 2 =
        Real.pi * l + Real.pi ^ 2 * δ / 2 - l ^ 2 / 2 by ring]
  exact h0_pos.trans h0_lt

private lemma maxOscCandCenter_lt_sub_of_crit_lt {α l δ : ℝ} (hα : 0 < α)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hδ : 0 ≤ δ) (hcrit : maxOscAlphaCrit l δ < α) :
    maxOscCandCenter α l δ < Real.pi - l := by
  by_cases h : δ * (Real.pi - l) < (1 + δ) * l
  · rw [maxOscAlphaCrit_of_lt h] at hcrit; exact (maxOscCandCenter_lt_sub_iff hα hl hδ).mpr hcrit
  · exact maxOscCandCenter_lt_sub_of_le hα hl hδ (not_lt.mp h)

/-- When `α > α_g(l, δ)`, `a ↦ rodOsc (bgSol α δ a l)` is strictly increasing on
`[0, a_0(α, l, δ)]`. -/
theorem strictMonoOn_rodOsc_bgSol_left {α δ l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hcrit : maxOscAlphaCrit l δ < α) :
    StrictMonoOn (fun a ↦ rodOsc (bgSol α δ a l)) (Set.Icc 0 (maxOscCandCenter α l δ)) := by
  have ha₀_lt := maxOscCandCenter_lt_sub_of_crit_lt hα hl hδ hcrit
  have hnonneg : 0 ≤ δ + l * robinParam α := by positivity [hl.1, robinParam_pos hα]
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rw [rodOsc_bgSol_of_le hα hδ hl ⟨ha₁.1, ha₁.2.trans ha₀_lt.le⟩
      ((mul_le_mul_of_nonneg_right ha₁.2 hnonneg).trans_lt (maxOscCandCenter_mul_lt hα hl hδ)).le,
    rodOsc_bgSol_of_le hα hδ hl ⟨ha₂.1, ha₂.2.trans ha₀_lt.le⟩
      ((mul_le_mul_of_nonneg_right ha₂.2 hnonneg).trans_lt (maxOscCandCenter_mul_lt hα hl hδ)).le]
  exact strictMonoOn_maxOscH_left hα hl hδ ha₁.2 ha₂.2 h12

private lemma rodOsc_bgSol_gt_strictAnti_step {α δ l a₁ a₂ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha₂ : a₂ ≤ Real.pi - l) (h12 : a₁ < a₂) :
    (Real.pi * δ + l * (1 - a₂ * robinParam α)) ^ 2 / (2 * δ) <
      (Real.pi * δ + l * (1 - a₁ * robinParam α)) ^ 2 / (2 * δ) := by
  have hc := robinParam_pos hα
  have hpos2 : 0 < Real.pi * δ + l * (1 - a₂ * robinParam α) := by
    linarith [mul_pos Real.pi_pos hδ,
      mul_pos hl.1 (sub_pos.mpr (mul_robinParam_lt_one_of_le hα hl ha₂))]
  have hlt : Real.pi * δ + l * (1 - a₂ * robinParam α) <
      Real.pi * δ + l * (1 - a₁ * robinParam α) := by
    linarith [mul_pos (mul_pos hl.1 (sub_pos.mpr h12)) hc]
  exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) hlt) (by positivity)

/-- `a ↦ rodOsc (bgSol α δ a l)` is strictly decreasing on `[a_0(α, l, δ), π - l]`. -/
theorem strictAntiOn_rodOsc_bgSol_right {α δ l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    StrictAntiOn (fun a ↦ rodOsc (bgSol α δ a l))
      (Set.Icc (maxOscCandCenter α l δ) (Real.pi - l)) := by
  have ha₀_pos := maxOscCandCenter_pos hα hl hδ
  have hdenom : 0 < δ + l * robinParam α := by positivity [hl.1, robinParam_pos hα]
  let ac := l * (1 + δ) / (δ + l * robinParam α)
  have hac_eq : ac * (δ + l * robinParam α) = l * (1 + δ) := div_mul_cancel₀ _ hdenom.ne'
  have ha₀_lt_ac := (lt_div_iff₀ hdenom).mpr (maxOscCandCenter_mul_lt hα hl hδ)
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rcases le_or_gt a₂ ac with ha₂_le | hac_lt₂
  · have hc₂ : a₂ * (δ + l * robinParam α) ≤ l * (1 + δ) := by
      nlinarith [mul_le_mul_of_nonneg_right ha₂_le hdenom.le, hac_eq]
    rw [rodOsc_bgSol_of_le hα hδ hl ⟨ha₀_pos.le.trans ha₁.1, ha₁.2⟩
        ((mul_le_mul_of_nonneg_right h12.le hdenom.le).trans hc₂),
      rodOsc_bgSol_of_le hα hδ hl ⟨ha₀_pos.le.trans ha₂.1, ha₂.2⟩ hc₂]
    exact strictAntiOn_maxOscH_right hα hl hδ ha₁.1 ha₂.1 h12
  · have hδ_pos := pos_delta_of_crit_lt hα hδ hl ⟨ha₀_pos.le.trans ha₂.1, ha₂.2⟩
      ((div_lt_iff₀ hdenom).mp hac_lt₂)
    rw [rodOsc_bgSol_of_gt hα hδ hl ⟨ha₀_pos.le.trans ha₂.1, ha₂.2⟩
      ((div_lt_iff₀ hdenom).mp hac_lt₂)]
    rcases le_or_gt ac a₁ with hac_le₁ | ha₁_lt_ac
    · rw [hac_le₁.eq_or_lt.elim
        (fun h ↦ by rw [rodOsc_bgSol_of_le hα hδ hl ⟨ha₀_pos.le.trans ha₁.1, ha₁.2⟩
                      (by rw [← h, hac_eq])]; exact maxOscH_eq_of_crit_eq hα hδ_pos
                      (by rw [← h, hac_eq]))
        (fun h ↦ rodOsc_bgSol_of_gt hα hδ hl ⟨ha₀_pos.le.trans ha₁.1, ha₁.2⟩
          ((div_lt_iff₀ hdenom).mp h))]
      exact rodOsc_bgSol_gt_strictAnti_step hα hδ_pos hl ha₂.2 h12
    · have hstep1 := rodOsc_bgSol_gt_strictAnti_step hα hδ_pos hl ha₂.2 hac_lt₂
      rw [← maxOscH_eq_of_crit_eq hα hδ_pos hac_eq] at hstep1
      rw [rodOsc_bgSol_of_le hα hδ hl ⟨ha₀_pos.le.trans ha₁.1, ha₁.2⟩
        (by nlinarith [mul_le_mul_of_nonneg_right ha₁_lt_ac.le hdenom.le, hac_eq])]
      exact hstep1.trans (strictAntiOn_maxOscH_right hα hl hδ ha₁.1 ha₀_lt_ac.le ha₁_lt_ac)

/-- When `0 < α ≤ α_g(l, δ)`, `a ↦ rodOsc (bgSol α δ a l)` is strictly increasing on
`[0, π - l]`. -/
theorem strictMonoOn_rodOsc_bgSol_of_le {α δ l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (hcrit : α ≤ maxOscAlphaCrit l δ) :
    StrictMonoOn (fun a ↦ rodOsc (bgSol α δ a l)) (Set.Icc 0 (Real.pi - l)) := by
  have hlt := (maxOscAlphaCrit_pos_iff hl hδ).mp (hα.trans_le hcrit)
  have hle_a₀ : Real.pi - l ≤ maxOscCandCenter α l δ := by
    rw [maxOscAlphaCrit_of_lt hlt] at hcrit
    exact hcrit.lt_or_eq.elim (fun h ↦ ((sub_lt_maxOscCandCenter_iff hα hl hδ).mpr h).le)
      (fun h ↦ ((maxOscCandCenter_eq_sub_iff hα hl hδ).mpr h).ge)
  have hnonneg : 0 ≤ δ + l * robinParam α := by positivity [hl.1, robinParam_pos hα]
  intro a₁ ha₁ a₂ ha₂ h12; dsimp only
  rw [rodOsc_bgSol_of_le hα hδ hl ha₁
      ((mul_le_mul_of_nonneg_right (ha₁.2.trans hle_a₀) hnonneg).trans_lt
        (maxOscCandCenter_mul_lt hα hl hδ)).le,
    rodOsc_bgSol_of_le hα hδ hl ha₂
      ((mul_le_mul_of_nonneg_right (ha₂.2.trans hle_a₀) hnonneg).trans_lt
        (maxOscCandCenter_mul_lt hα hl hδ)).le]
  exact strictMonoOn_maxOscH_left hα hl hδ (ha₁.2.trans hle_a₀) (ha₂.2.trans hle_a₀) h12

/-- Repaired global maximum `(4.10)` on `[0, π - l]`:
`rodOsc (bgSol α δ a l) ≤ maxOscTheta α l δ`. -/
theorem rodOsc_bgSol_le_maxOscTheta {α δ l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    ∀ a ∈ Set.Icc 0 (Real.pi - l), rodOsc (bgSol α δ a l) ≤ maxOscTheta α l δ := by
  intro a ha; rw [← rodOsc_bgSol_maxOscCenter hα hl hδ]
  rcases lt_or_ge (maxOscAlphaCrit l δ) α with h | hle
  · rw [maxOscCenter_of_crit_lt hα hl hδ h]
    rcases le_total a (maxOscCandCenter α l δ) with hle | hge
    · exact (strictMonoOn_rodOsc_bgSol_left hα hδ hl h).monotoneOn
        ⟨ha.1, hle⟩ ⟨(maxOscCandCenter_pos hα hl hδ).le, le_rfl⟩ hle
    · exact (strictAntiOn_rodOsc_bgSol_right hα hδ hl).antitoneOn
        ⟨le_rfl, (maxOscCandCenter_lt_sub_of_crit_lt hα hl hδ h).le⟩ ⟨hge, ha.2⟩ hge
  · rw [maxOscCenter_of_le hα hl hδ ((maxOscAlphaCrit_pos_iff hl hδ).mp (hα.trans_le hle)) hle]
    exact (strictMonoOn_rodOsc_bgSol_of_le hα hδ hl hle).monotoneOn
      ha ⟨by linarith [hl.2], le_rfl⟩ ha.2

/-- Equality characterization on `[0, π - l]`:
`rodOsc (bgSol α δ a l) = maxOscTheta α l δ ↔ a = maxOscCenter α l δ`. -/
theorem rodOsc_bgSol_eq_maxOscTheta_iff {α δ l a : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc 0 (Real.pi - l)) :
    rodOsc (bgSol α δ a l) = maxOscTheta α l δ ↔ a = maxOscCenter α l δ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, rodOsc_bgSol_maxOscCenter hα hl hδ]⟩
  by_contra hne; rw [← rodOsc_bgSol_maxOscCenter hα hl hδ] at heq
  rcases lt_or_ge (maxOscAlphaCrit l δ) α with h | hle
  · rw [maxOscCenter_of_crit_lt hα hl hδ h] at heq hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [strictMonoOn_rodOsc_bgSol_left hα hδ hl h ⟨ha.1, hlt.le⟩
        ⟨(maxOscCandCenter_pos hα hl hδ).le, le_rfl⟩ hlt]
    · linarith [strictAntiOn_rodOsc_bgSol_right hα hδ hl
        ⟨le_rfl, (maxOscCandCenter_lt_sub_of_crit_lt hα hl hδ h).le⟩ ⟨hgt.le, ha.2⟩ hgt]
  · rw [maxOscCenter_of_le hα hl hδ ((maxOscAlphaCrit_pos_iff hl hδ).mp (hα.trans_le hle)) hle]
      at heq hne
    linarith [strictMonoOn_rodOsc_bgSol_of_le hα hδ hl hle ha
      ⟨by linarith [hl.2], le_rfl⟩ (lt_of_le_of_ne ha.2 hne)]

/-- Global maximum over `[-π + l, π - l]`: `rodOsc (bgSol α δ a l) ≤ maxOscTheta α l δ`. -/
theorem rodOsc_bgSol_le_maxOscTheta_full {α δ l : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) :
    ∀ a ∈ Set.Icc (-Real.pi + l) (Real.pi - l), rodOsc (bgSol α δ a l) ≤ maxOscTheta α l δ := by
  intro a ha
  rcases le_total 0 a with ha0 | ha0
  · exact rodOsc_bgSol_le_maxOscTheta hα hδ hl a ⟨ha0, ha.2⟩
  · rw [← rodOsc_bgSol_neg]
    exact rodOsc_bgSol_le_maxOscTheta hα hδ hl (-a) ⟨by linarith, by linarith [ha.1]⟩

/-- Full-rod equality characterization on `[-π + l, π - l]`:
`rodOsc (bgSol α δ a l) = maxOscTheta α l δ` iff `a = a_g` or `a = -a_g`. -/
theorem rodOsc_bgSol_eq_maxOscTheta_iff_full {α δ l a : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ)
    (hl : l ∈ Set.Ioo 0 Real.pi) (ha : a ∈ Set.Icc (-Real.pi + l) (Real.pi - l)) :
    rodOsc (bgSol α δ a l) = maxOscTheta α l δ ↔
      a = maxOscCenter α l δ ∨ a = -maxOscCenter α l δ := by
  have hpos := (maxOscCenter_mem hα hl hδ).1.1
  rcases le_total 0 a with ha0 | ha0
  · rw [rodOsc_bgSol_eq_maxOscTheta_iff hα hδ hl ⟨ha0, ha.2⟩]
    exact ⟨Or.inl, fun h ↦ h.elim id fun _ ↦ by linarith⟩
  · rw [← rodOsc_bgSol_neg,
      rodOsc_bgSol_eq_maxOscTheta_iff hα hδ hl ⟨by linarith, by linarith [ha.1]⟩]
    exact ⟨fun h ↦ Or.inr (by linarith), fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

/-- Continuity of `l ↦ maxOscTheta α l δ` on `(0, π)` for fixed `α > 0` and `δ ≥ 0`. -/
theorem continuousOn_maxOscTheta {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    ContinuousOn (fun l ↦ maxOscTheta α l δ) (Set.Ioo 0 Real.pi) := by
  have hcont_cand : ContinuousOn (fun l ↦ maxOscCandCenter α l δ) (Set.Ioo 0 Real.pi) := by
    intro l hl
    rw [show (fun x ↦ maxOscCandCenter α x δ) = fun x ↦ (1 + δ) * x / ((1 + α * Real.pi) *
        (δ + 2 * x * robinParam α - x ^ 2 * robinParam α ^ 2)) from
      funext fun x ↦ maxOscCandCenter_def α x δ]
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul continuousAt_id).div (by fun_prop)
      (mul_pos (by positivity [Real.pi_pos]) (maxOscCandCenter_denom_pos hα hl hδ)).ne'
  have hcont_center : ContinuousOn (fun l ↦ maxOscCenter α l δ) (Set.Ioo 0 Real.pi) :=
    (hcont_cand.inf (continuous_const.sub continuous_id).continuousOn).congr
      fun l _ ↦ maxOscCenter_def α l δ
  have hcont_H : ContinuousOn (fun l ↦ maxOscH α (maxOscCenter α l δ) l δ) (Set.Ioo 0 Real.pi) := by
    rw [show (fun l ↦ maxOscH α (maxOscCenter α l δ) l δ) = fun l ↦
        (1 / 2 : ℝ) * ((1 - l * robinParam α) ^ 2 / (1 + δ) - 1) * (maxOscCenter α l δ) ^ 2 +
          (l / (1 + α * Real.pi)) * maxOscCenter α l δ + Real.pi * l + Real.pi ^ 2 * δ / 2 -
          l ^ 2 / 2 from funext fun l ↦ maxOscH_def α (maxOscCenter α l δ) l δ]
    fun_prop
  exact hcont_H.congr fun l hl ↦ maxOscTheta_eq_maxOscH hα hl hδ

end Papers.arxiv_2211_15991
