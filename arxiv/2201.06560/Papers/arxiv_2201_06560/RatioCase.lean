module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Rosenthal, Jeffrey S. Rosenthal,
   "Optimal Strategies and Rules for the Game of Horse", arXiv:2201.06560,
   https://arxiv.org/abs/2201.06560. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2201_06560.GameModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousOn

/-!
# Ratio Model `p₂ = p₁ / r` in the Game of Horse

This module formalizes the ratio parameterization `p₂ = p₁ / r` (`r > 0`) for unequal players in
the game of Horse, comparing Pops Rules (PR) and Traditional Rules (TR).

## Main declarations

- `Papers.arxiv_2201_06560.ratioDomain`: the valid open parameter interval `(0, min 1 r)` for
  `p₁` ensuring both `p₁ ∈ (0, 1)` and `p₂ = p₁ / r ∈ (0, 1)`.
- `Papers.arxiv_2201_06560.prScoreProb_ratio`, `Papers.arxiv_2201_06560.trScoreProb_ratio`:
  closed-form scoring probabilities `B(p₁, p₁ / r) = p₁ - p₁² / r` and
  `A(p₁, p₁ / r) = (p₁ - p₁² / r) / (1 - p₁² / r)`.
- `Papers.arxiv_2201_06560.hasDerivAt_trScoreProb_ratio`: derivative
  `d/dp₁ A(p₁, p₁ / r) = r (p₁² - 2 p₁ + r) / (p₁² - r)²`.
- `Papers.arxiv_2201_06560.strictMonoOn_prScoreProb_ratio_ge_two`,
  `Papers.arxiv_2201_06560.isMaxOn_prScoreProb_ratio_lt_two`: PR optimization (`p₁ ↗ 1` for
  `r ≥ 2`; `p₁ = r / 2` with `p₂ = 1 / 2` for `0 < r < 2`).
- `Papers.arxiv_2201_06560.strictMonoOn_trScoreProb_ratio_ge_one`,
  `Papers.arxiv_2201_06560.isMaxOn_trScoreProb_ratio_lt_one`: TR optimization (`p₁ ↗ 1` for
  `r ≥ 1`; `p₁ = 1 - √(1 - r)` for `0 < r < 1`).
- `Papers.arxiv_2201_06560.pr_opt_lt_tr_opt_ratio_lt_one`,
  `Papers.arxiv_2201_06560.pr_opt_lt_one_ratio`: strict inequality showing PR favors more
  difficult shots (smaller `p₁`) than TR for `r ∈ (0, 2)` (whereas for `r ≥ 2`, both rules
  favor `p₁ ↗ 1`).
- `Papers.arxiv_2201_06560.example_ratio_gt_one`,
  `Papers.arxiv_2201_06560.example_ratio_lt_one`: numerical examples `r = 1.1` and `r = 0.8`.

## Source correspondence

- `horse.tex` (`arXiv:2201.06560`), Section "Unequal Players",
  subsection "Ratio case" (lines 338–392) and summary table rows 4–6 (lines 417–427).

## Formalization Notes

See `README.md#formalization-notes` for the `r ≥ 2` boundary qualification against the prose
in `horse.tex`, lines 383–384 and 435–438, witnessed by
`Papers.arxiv_2201_06560.ratio_ge_two_both_unbounded_opt`.
-/

namespace Papers.arxiv_2201_06560

open Filter Topology

public section

/-- Valid open parameter domain `(0, min 1 r)` for Player One's shot-success probability `p₁` in
the ratio model `p₂ = p₁ / r` (`r > 0`), ensuring `p₁ ∈ (0, 1)` and `p₂ = p₁ / r ∈ (0, 1)`. -/
@[nolint defsWithUnderscore]
def ratioDomain (r : ℝ) : Set ℝ :=
  Set.Ioo 0 (min 1 r)

theorem ratioDomain_def (r : ℝ) :
    ratioDomain r = Set.Ioo 0 (min 1 r) := by rfl

/-- Characterization of `p₁ ∈ ratioDomain r` for `r > 0`: both `p₁` and `p₁ / r` lie in
`(0, 1)`. -/
theorem mem_ratioDomain_iff {r p₁ : ℝ} (hr : 0 < r) :
    p₁ ∈ ratioDomain r ↔ p₁ ∈ Set.Ioo 0 1 ∧ p₁ / r ∈ Set.Ioo 0 1 := by
  rw [ratioDomain_def, Set.mem_Ioo, Set.mem_Ioo, Set.mem_Ioo, lt_min_iff,
    div_pos_iff_of_pos_right hr, div_lt_one hr]
  tauto

/-- For every `r > 0`, the valid parameter domain `ratioDomain r` is nonempty. -/
theorem ratioDomain_nonempty {r : ℝ} (hr : 0 < r) :
    (ratioDomain r).Nonempty := by
  have hmin : 0 < min 1 r := lt_min zero_lt_one hr
  exact ⟨min 1 r / 2, by rw [ratioDomain_def, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩⟩

/-- When `r ≥ 1`, `ratioDomain r` simplifies to `(0, 1)`. -/
theorem ratioDomain_eq_of_ge_one {r : ℝ} (hr : 1 ≤ r) :
    ratioDomain r = Set.Ioo 0 1 := by
  rw [ratioDomain_def, min_eq_left hr]

/-- When `r < 1`, `ratioDomain r` simplifies to `(0, r)`. -/
theorem ratioDomain_eq_of_lt_one {r : ℝ} (hr : r < 1) :
    ratioDomain r = Set.Ioo 0 r := by
  rw [ratioDomain_def, min_eq_right hr.le]

/-- Closed-form scoring probability under Pops Rules along `p₂ = p₁ / r`:
`B(p₁, p₁ / r) = p₁ - p₁² / r`. -/
theorem prScoreProb_ratio (r p₁ : ℝ) :
    prScoreProb p₁ (p₁ / r) = p₁ - p₁ ^ 2 / r := by
  rw [prScoreProb_def]
  ring

/-- Closed-form scoring probability under Traditional Rules along `p₂ = p₁ / r`:
`A(p₁, p₁ / r) = (p₁ - p₁² / r) / (1 - p₁² / r)`. -/
theorem trScoreProb_ratio (r p₁ : ℝ) :
    trScoreProb p₁ (p₁ / r) = (p₁ - p₁ ^ 2 / r) / (1 - p₁ ^ 2 / r) := by
  rw [trScoreProb_def]
  congr 1 <;> ring

/-- On `ratioDomain r`, `p₁² < r`. -/
theorem sq_lt_of_mem_ratioDomain {r p₁ : ℝ} (hp₁ : p₁ ∈ ratioDomain r) :
    p₁ ^ 2 < r := by
  rw [ratioDomain_def, Set.mem_Ioo, lt_min_iff] at hp₁
  rcases hp₁ with ⟨hp₀, hp₁, hpr⟩
  nlinarith

/-- On `ratioDomain r`, the denominator factor `p₁² - r` is nonzero. -/
theorem sq_sub_ne_zero_of_mem_ratioDomain {r p₁ : ℝ} (hp₁ : p₁ ∈ ratioDomain r) :
    p₁ ^ 2 - r ≠ 0 :=
  sub_ne_zero.mpr (sq_lt_of_mem_ratioDomain hp₁).ne

/-- Derivative of `p₁ ↦ A(p₁, p₁ / r)` for fixed `r ≠ 0` away from `p₁² = r`:
`d/dp₁ A(p₁, p₁ / r) = r (p₁² - 2 p₁ + r) / (p₁² - r)²`. -/
theorem hasDerivAt_trScoreProb_ratio {r p₁ : ℝ} (hr : r ≠ 0) (hden : p₁ ^ 2 - r ≠ 0) :
    HasDerivAt (fun x ↦ trScoreProb x (x / r))
      (r * (p₁ ^ 2 - 2 * p₁ + r) / (p₁ ^ 2 - r) ^ 2) p₁ := by
  have heq : (fun x ↦ trScoreProb x (x / r)) = fun x ↦ (x - x ^ 2 / r) / (1 - x ^ 2 / r) :=
    funext (trScoreProb_ratio r)
  rw [heq]
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p₁) p₁ := by
    simpa using hasDerivAt_pow 2 p₁
  have hsq_div : HasDerivAt (fun x : ℝ ↦ x ^ 2 / r) (2 * p₁ / r) p₁ :=
    HasDerivAt.div_const hsq r
  have hnum : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / r) (1 - 2 * p₁ / r) p₁ :=
    HasDerivAt.sub (hasDerivAt_id p₁) hsq_div
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / r) (0 - 2 * p₁ / r) p₁ :=
    HasDerivAt.sub (hasDerivAt_const p₁ 1) hsq_div
  have hden_ne : 1 - p₁ ^ 2 / r ≠ 0 := by
    intro h0
    apply hden
    have hmul : (1 - p₁ ^ 2 / r) * r = 0 := by rw [h0, zero_mul]
    field_simp [hr] at hmul
    linarith
  have hdiv := HasDerivAt.div hnum hden_deriv hden_ne
  convert hdiv using 1
  rw [div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 hden_ne)]
  field_simp [hr]
  ring

/-- Under Pops Rules, when `r ≥ 2`, `B(p₁, p₁ / r)` is strictly increasing on `ratioDomain r`. -/
theorem strictMonoOn_prScoreProb_ratio_ge_two {r : ℝ} (hr : 2 ≤ r) :
    StrictMonoOn (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (ratioDomain r) := by
  intro a ha b hb hab
  dsimp only
  have hr₀ : 0 < r := by linarith
  rw [ratioDomain_eq_of_ge_one (by linarith)] at ha hb
  rw [prScoreProb_ratio, prScoreProb_ratio, ← sub_pos]
  have hdiff : (b - b ^ 2 / r) - (a - a ^ 2 / r) = (b - a) * (r - (a + b)) / r := by
    field_simp [hr₀.ne']
    ring
  rw [hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hab) (by linarith [ha.2, hb.2])) hr₀

/-- Under Pops Rules, when `r ≥ 2`, `B(p₁, p₁ / r)` attains no maximum on `ratioDomain r`. -/
theorem no_maxOn_prScoreProb_ratio_ge_two {r : ℝ} (hr : 2 ≤ r) :
    ¬ ∃ p₁ ∈ ratioDomain r, IsMaxOn (fun x ↦ prScoreProb x (x / r)) (ratioDomain r) p₁ := by
  rintro ⟨p₁, hp₁, hmax⟩
  have hdom : ratioDomain r = Set.Ioo 0 1 := ratioDomain_eq_of_ge_one (by linarith)
  rw [hdom, Set.mem_Ioo] at hp₁
  have hq : (p₁ + 1) / 2 ∈ ratioDomain r := by
    rw [hdom, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hp₁' : p₁ ∈ ratioDomain r := by
    rw [hdom, Set.mem_Ioo]
    exact hp₁
  have hlt : prScoreProb p₁ (p₁ / r) < prScoreProb ((p₁ + 1) / 2) (((p₁ + 1) / 2) / r) :=
    strictMonoOn_prScoreProb_ratio_ge_two hr hp₁' hq (by linarith)
  exact not_lt_of_ge (hmax hq) hlt

/-- Under Pops Rules, `B(p₁, p₁ / r)` tends to `1 - 1 / r` as `p₁ ↗ 1`. -/
theorem tendsto_prScoreProb_ratio_nhdsWithin_one (r : ℝ) :
    Tendsto (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1 / r)) := by
  have heq : (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) = fun p₁ ↦ p₁ - p₁ ^ 2 / r :=
    funext (prScoreProb_ratio r)
  rw [heq]
  have hcont : Continuous fun p₁ : ℝ ↦ p₁ - p₁ ^ 2 / r := by fun_prop
  have hlim : Tendsto (fun p₁ : ℝ ↦ p₁ - p₁ ^ 2 / r) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 : ℝ) - 1 ^ 2 / r)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)
  simpa using hlim

/-- When `0 < r < 2`, the PR optimal shot probability `p₁ = r / 2` lies in `ratioDomain r`. -/
theorem half_r_mem_ratioDomain {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    r / 2 ∈ ratioDomain r := by
  rw [ratioDomain_def, Set.mem_Ioo, lt_min_iff]
  exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩

/-- At `p₁ = r / 2` (`r ≠ 0`), Player Two's shot probability is `p₂ = p₁ / r = 1 / 2`. -/
theorem half_r_div_self {r : ℝ} (hr : r ≠ 0) :
    (r / 2) / r = 1 / 2 := by
  field_simp [hr]

/-- Under Pops Rules, for `r > 0`, any `p₁ ≠ r / 2` yields strictly lower scoring probability than
`p₁ = r / 2`. -/
theorem prScoreProb_ratio_lt_of_ne {r p₁ : ℝ} (hr₀ : 0 < r) (hp₁ : p₁ ≠ r / 2) :
    prScoreProb p₁ (p₁ / r) < prScoreProb (r / 2) ((r / 2) / r) := by
  rw [prScoreProb_ratio, prScoreProb_ratio, ← sub_pos]
  have hdiff : (r / 2 - (r / 2) ^ 2 / r) - (p₁ - p₁ ^ 2 / r) = (p₁ - r / 2) ^ 2 / r := by
    field_simp [hr₀.ne']
    ring
  rw [hdiff]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp₁)) hr₀

/-- Under Pops Rules, when `0 < r`, `B(p₁, p₁ / r) ≤ B(r / 2, (r / 2) / r)` on `ratioDomain r`
(for `0 < r < 2`, `r / 2 ∈ ratioDomain r` by `half_r_mem_ratioDomain`; for `r ≥ 2`,
`r / 2 ∉ ratioDomain r` and `B` is strictly increasing on `ratioDomain r = (0, 1)`). -/
theorem isMaxOn_prScoreProb_ratio_lt_two {r : ℝ} (hr₀ : 0 < r) :
    IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ / r)) (ratioDomain r) (r / 2) := by
  intro p₁ _
  rw [Set.mem_ofPred_eq]
  by_cases hp₁ : p₁ = r / 2
  · rw [hp₁]
  · exact (prScoreProb_ratio_lt_of_ne hr₀ hp₁).le

private lemma trScoreProb_ratio_sub_identity (r a b : ℝ) (hr : r ≠ 0) (ha : a ^ 2 - r ≠ 0)
    (hb : b ^ 2 - r ≠ 0) :
    trScoreProb b (b / r) - trScoreProb a (a / r) =
      r * (b - a) * ((1 - a) * (1 - b) + (r - 1)) / ((r - a ^ 2) * (r - b ^ 2)) := by
  rw [trScoreProb_ratio, trScoreProb_ratio]
  have hra : r - a ^ 2 ≠ 0 := by intro h; exact ha (by linarith)
  have hrb : r - b ^ 2 ≠ 0 := by intro h; exact hb (by linarith)
  have h1a : 1 - a ^ 2 / r ≠ 0 := by
    intro h0
    apply hra
    have hmul : (1 - a ^ 2 / r) * r = 0 := by rw [h0, zero_mul]
    field_simp [hr] at hmul
    linarith
  have h1b : 1 - b ^ 2 / r ≠ 0 := by
    intro h0
    apply hrb
    have hmul : (1 - b ^ 2 / r) * r = 0 := by rw [h0, zero_mul]
    field_simp [hr] at hmul
    linarith
  field_simp [hr, hra, hrb, h1a, h1b]
  ring

/-- Under Traditional Rules, when `r ≥ 1`, `A(p₁, p₁ / r)` is strictly increasing on
`ratioDomain r`. -/
theorem strictMonoOn_trScoreProb_ratio_ge_one {r : ℝ} (hr : 1 ≤ r) :
    StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (ratioDomain r) := by
  intro a ha b hb hab
  dsimp only
  have hr₀ : 0 < r := by linarith
  have ha_sq : a ^ 2 < r := sq_lt_of_mem_ratioDomain ha
  have hb_sq : b ^ 2 < r := sq_lt_of_mem_ratioDomain hb
  rw [ratioDomain_eq_of_ge_one hr, Set.mem_Ioo] at ha hb
  rw [← sub_pos, trScoreProb_ratio_sub_identity r a b hr₀.ne'
    (sub_ne_zero.mpr ha_sq.ne) (sub_ne_zero.mpr hb_sq.ne)]
  have hnum : 0 < r * (b - a) * ((1 - a) * (1 - b) + (r - 1)) := by
    have h1 : 0 < (1 - a) * (1 - b) := mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
    exact mul_pos (mul_pos hr₀ (sub_pos.mpr hab)) (by linarith)
  have hden : 0 < (r - a ^ 2) * (r - b ^ 2) :=
    mul_pos (sub_pos.mpr ha_sq) (sub_pos.mpr hb_sq)
  exact div_pos hnum hden

/-- Under Traditional Rules, when `r ≥ 1`, `A(p₁, p₁ / r)` attains no maximum on `ratioDomain r`. -/
theorem no_maxOn_trScoreProb_ratio_ge_one {r : ℝ} (hr : 1 ≤ r) :
    ¬ ∃ p₁ ∈ ratioDomain r, IsMaxOn (fun x ↦ trScoreProb x (x / r)) (ratioDomain r) p₁ := by
  rintro ⟨p₁, hp₁, hmax⟩
  have hdom : ratioDomain r = Set.Ioo 0 1 := ratioDomain_eq_of_ge_one hr
  rw [hdom, Set.mem_Ioo] at hp₁
  have hq : (p₁ + 1) / 2 ∈ ratioDomain r := by
    rw [hdom, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hp₁' : p₁ ∈ ratioDomain r := by
    rw [hdom, Set.mem_Ioo]
    exact hp₁
  have hlt : trScoreProb p₁ (p₁ / r) < trScoreProb ((p₁ + 1) / 2) (((p₁ + 1) / 2) / r) :=
    strictMonoOn_trScoreProb_ratio_ge_one hr hp₁' hq (by linarith)
  exact not_lt_of_ge (hmax hq) hlt

/-- Under Traditional Rules, when `r ≥ 1`, `A(p₁, p₁ / r)` tends to `1 / 2` if `r = 1` and to `1`
if `r > 1` as `p₁ ↗ 1`. -/
theorem tendsto_trScoreProb_ratio_nhdsWithin_one {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (if r = 1 then 1 / 2 else 1)) := by
  split_ifs with hr1
  · subst hr1
    have hcongr : (fun p₁ ↦ trScoreProb p₁ (p₁ / 1)) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun p₁ ↦ p₁ / (1 + p₁) := by
      filter_upwards [self_mem_nhdsWithin] with p₁ hp₁
      rw [Set.mem_Iio] at hp₁
      rw [trScoreProb_ratio]
      have hne1 : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
      have hden : 1 - p₁ ^ 2 / 1 = (1 - p₁) * (1 + p₁) := by ring
      have hnum : p₁ - p₁ ^ 2 / 1 = (1 - p₁) * p₁ := by ring
      rw [hden, hnum, mul_div_mul_left _ _ hne1]
    have hcont : ContinuousAt (fun p₁ : ℝ ↦ p₁ / (1 + p₁)) 1 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hlim : Tendsto (fun p₁ : ℝ ↦ p₁ / (1 + p₁)) (nhdsWithin 1 (Set.Iio 1))
        (nhds ((1 : ℝ) / (1 + 1))) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    have hlim' : Tendsto (fun p₁ : ℝ ↦ p₁ / (1 + p₁)) (nhdsWithin 1 (Set.Iio 1))
        (nhds (1 / 2)) := by
      convert hlim using 2
      norm_num
    exact hlim'.congr' hcongr.symm
  · have hr_gt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
    have heq : (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) = fun p₁ ↦ (p₁ - p₁ ^ 2 / r) / (1 - p₁ ^ 2 / r) :=
      funext (trScoreProb_ratio r)
    rw [heq]
    have hden_ne : (1 : ℝ) - 1 ^ 2 / r ≠ 0 := by
      intro h0
      have hmul : ((1 : ℝ) - 1 ^ 2 / r) * r = 0 := by rw [h0, zero_mul]
      field_simp [show r ≠ 0 by linarith] at hmul
      linarith
    have hcont : ContinuousAt (fun p₁ : ℝ ↦ (p₁ - p₁ ^ 2 / r) / (1 - p₁ ^ 2 / r)) 1 := by
      fun_prop (disch := exact hden_ne)
    have hlim : Tendsto (fun p₁ : ℝ ↦ (p₁ - p₁ ^ 2 / r) / (1 - p₁ ^ 2 / r))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (((1 : ℝ) - 1 ^ 2 / r) / (1 - 1 ^ 2 / r))) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    have h1 : (1 - r⁻¹) / (1 - r⁻¹) = 1 := div_self (by simpa using hden_ne)
    simpa [h1] using hlim

/-- Quadratic root characterization of the critical points `p₁² - 2 p₁ + r = 0` for `r ≤ 1`:
`p₁ = 1 - √(1 - r)` or `p₁ = 1 + √(1 - r)`. -/
theorem trScoreProb_ratio_deriv_numerator_eq_zero_iff {r p₁ : ℝ} (hr : r ≤ 1) :
    p₁ ^ 2 - 2 * p₁ + r = 0 ↔ p₁ = 1 - Real.sqrt (1 - r) ∨ p₁ = 1 + Real.sqrt (1 - r) := by
  have hsq : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr)
  have hfac : p₁ ^ 2 - 2 * p₁ + r =
      (p₁ - (1 - Real.sqrt (1 - r))) * (p₁ - (1 + Real.sqrt (1 - r))) := by
    nlinarith
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- When `0 < r < 1`, the interior critical point `1 - √(1 - r)` lies in `ratioDomain r`. -/
theorem one_sub_sqrt_one_sub_mem_ratioDomain {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    1 - Real.sqrt (1 - r) ∈ ratioDomain r := by
  rw [ratioDomain_eq_of_lt_one hr₁, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hlt : Real.sqrt (1 - r) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    linarith
  · have hlt : 1 - r < Real.sqrt (1 - r) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      nlinarith
    linarith

/-- When `r < 1`, the larger quadratic root `1 + √(1 - r)` satisfies `1 < 1 + √(1 - r)` and hence
lies outside `ratioDomain r`. -/
theorem one_add_sqrt_one_sub_not_mem_ratioDomain {r : ℝ} (hr₁ : r < 1) :
    1 + Real.sqrt (1 - r) ∉ ratioDomain r := by
  rw [ratioDomain_def, Set.mem_Ioo, lt_min_iff]
  have hgt : 1 < 1 + Real.sqrt (1 - r) := by
    linarith [Real.sqrt_pos.mpr (sub_pos.mpr hr₁)]
  exact fun h ↦ not_lt_of_gt hgt h.2.1

/-- Under Traditional Rules, for `0 < r < 1`, any `p₁ ∈ ratioDomain r` with
`p₁ ≠ 1 - √(1 - r)` achieves strictly lower scoring probability than `1 - √(1 - r)`. -/
theorem trScoreProb_ratio_lt_of_ne {r p₁ : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hp₁ : p₁ ∈ ratioDomain r) (hne : p₁ ≠ 1 - Real.sqrt (1 - r)) :
    trScoreProb p₁ (p₁ / r) <
      trScoreProb (1 - Real.sqrt (1 - r)) ((1 - Real.sqrt (1 - r)) / r) := by
  set p_opt := 1 - Real.sqrt (1 - r)
  have hp_opt : p_opt ∈ ratioDomain r := one_sub_sqrt_one_sub_mem_ratioDomain hr₀ hr₁
  have hp₁_sq : p₁ ^ 2 < r := sq_lt_of_mem_ratioDomain hp₁
  have hp_opt_sq : p_opt ^ 2 < r := sq_lt_of_mem_ratioDomain hp_opt
  rw [← sub_pos, trScoreProb_ratio_sub_identity r p₁ p_opt hr₀.ne'
    (sub_ne_zero.mpr hp₁_sq.ne) (sub_ne_zero.mpr hp_opt_sq.ne)]
  have hsqrt_sq : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hr₁.le)
  have hsqrt_pos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (sub_pos.mpr hr₁)
  have hsq_pos : 0 < (p_opt - p₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hnum_id : (1 - p₁) * (1 - p_opt) + (r - 1) = (p_opt - p₁) * Real.sqrt (1 - r) := by
    dsimp [p_opt]
    nlinarith
  have hnum : 0 < r * (p_opt - p₁) * ((1 - p₁) * (1 - p_opt) + (r - 1)) := by
    rw [hnum_id]
    have hmul : r * (p_opt - p₁) * ((p_opt - p₁) * Real.sqrt (1 - r)) =
        r * ((p_opt - p₁) ^ 2 * Real.sqrt (1 - r)) := by ring
    rw [hmul]
    exact mul_pos hr₀ (mul_pos hsq_pos hsqrt_pos)
  have hden : 0 < (r - p₁ ^ 2) * (r - p_opt ^ 2) :=
    mul_pos (sub_pos.mpr hp₁_sq) (sub_pos.mpr hp_opt_sq)
  exact div_pos hnum hden

/-- Under Traditional Rules, when `0 < r < 1`, `A(p₁, p₁ / r)` is maximized on `ratioDomain r` at
`p₁ = 1 - √(1 - r)`. -/
theorem isMaxOn_trScoreProb_ratio_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ / r)) (ratioDomain r) (1 - Real.sqrt (1 - r)) := by
  intro p₁ hp₁
  rw [Set.mem_ofPred_eq]
  by_cases hne : p₁ = 1 - Real.sqrt (1 - r)
  · rw [hne]
  · exact (trScoreProb_ratio_lt_of_ne hr₀ hr₁ hp₁ hne).le

/-- When `0 < r < 1`, the PR optimal shot probability `r / 2` is strictly smaller than the TR
optimal shot probability `1 - √(1 - r)`. -/
theorem pr_opt_lt_tr_opt_ratio_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r / 2 < 1 - Real.sqrt (1 - r) := by
  have hsqrt : Real.sqrt (1 - r) < 1 - r / 2 := by
    refine (Real.sqrt_lt' (by linarith)).mpr ?_
    nlinarith
  linarith

/-- When `r < 2`, the PR optimal shot probability `r / 2` is strictly less than `1` (the
limiting TR optimal shot probability `p₁ ↗ 1` for `1 ≤ r < 2`). -/
theorem pr_opt_lt_one_ratio {r : ℝ} (hr₂ : r < 2) :
    r / 2 < 1 := by
  linarith

/-- Numerical example at `r = 1.1 = 11 / 10`: under PR the optimal `p₁` is `0.55 = 11 / 20`,
while under TR `A(p₁, p₁ / (11 / 10))` is strictly increasing on `(0, 1)` with limit `1` as
`p₁ ↗ 1`. -/
theorem example_ratio_gt_one :
    (11 / 10 : ℝ) / 2 = 11 / 20 ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ / (11 / 10))) (ratioDomain (11 / 10)) (11 / 20) ∧
      StrictMonoOn (fun p₁ ↦ trScoreProb p₁ (p₁ / (11 / 10))) (Set.Ioo 0 1) ∧
      Tendsto (fun p₁ ↦ trScoreProb p₁ (p₁ / (11 / 10))) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hval : (11 / 10 : ℝ) / 2 = 11 / 20 := by norm_num
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [← hval]
    exact isMaxOn_prScoreProb_ratio_lt_two (by norm_num)
  · rw [← ratioDomain_eq_of_ge_one (show (1 : ℝ) ≤ 11 / 10 by norm_num)]
    exact strictMonoOn_trScoreProb_ratio_ge_one (by norm_num)
  · have h := tendsto_trScoreProb_ratio_nhdsWithin_one (show (1 : ℝ) ≤ 11 / 10 by norm_num)
    simpa [show (11 / 10 : ℝ) ≠ 1 by norm_num] using h

/-- Numerical example at `r = 0.8 = 4 / 5`: under PR the optimal `p₁` is `0.40 = 2 / 5`, while
under TR the optimal `p₁` is `1 - √(1 / 5)`, which lies within `1 / 200` of `0.55 = 11 / 20`. -/
theorem example_ratio_lt_one :
    (4 / 5 : ℝ) / 2 = 2 / 5 ∧
      IsMaxOn (fun p₁ ↦ prScoreProb p₁ (p₁ / (4 / 5))) (ratioDomain (4 / 5)) (2 / 5) ∧
      IsMaxOn (fun p₁ ↦ trScoreProb p₁ (p₁ / (4 / 5))) (ratioDomain (4 / 5))
        (1 - Real.sqrt (1 / 5)) ∧
      |1 - Real.sqrt (1 / 5) - 11 / 20| < 1 / 200 := by
  have hval : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
  have hsub : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [← hval]
    exact isMaxOn_prScoreProb_ratio_lt_two (by norm_num)
  · rw [← hsub]
    exact isMaxOn_trScoreProb_ratio_lt_one (by norm_num) (by norm_num)
  · have hlo : (89 / 200 : ℝ) < Real.sqrt (1 / 5) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : Real.sqrt (1 / 5) < (91 / 200 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [abs_lt]
    constructor <;> linarith

end

end Papers.arxiv_2201_06560
