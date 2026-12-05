module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Trivedi, Ram Singh, Anushaya
   Mohapatra, "The evolutionary stability of partial migration with Allee effects",
   arXiv:2203.00321 (v1), https://arxiv.org/abs/2203.00321. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00321.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Fertility Benchmarks, Root Counts, and Intended-Domain Witnesses

Beverton–Holt decreasing non-migrant fertility, concrete saturating-predator Allee benchmarks,
exact positive equilibrium root counts across the zero-state threshold `φ₁`, joint intended-domain
carrying-capacity witnesses, literal display-formula discrepancy proofs, and smooth asymptotic
fertility counterexamples without eventual subcriticality for the partial-migration model of
Trivedi, Singh, and Mohapatra (`arXiv:2203.00321v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_00321.bevertonHoltFertility`,
  `Papers.arxiv_2203_00321.isDecreasingFertility_bevertonHoltFertility`,
  `Papers.arxiv_2203_00321.nonMigrantCarryingCapacity_bevertonHoltFertility`: Beverton–Holt
  decreasing fertility `f_N(z) = a / (1 + k z)` and closed-form carrying capacity
  `x̃_N = (s_N a - 1) / k`.
* `Papers.arxiv_2203_00321.not_isMigrantAlleeFertility_example1_literal`,
  `Papers.arxiv_2203_00321.example1_literal_discrepancy`,
  `Papers.arxiv_2203_00321.example1_satisfies_hypotheses`,
  `Papers.arxiv_2203_00321.example1_unique_pos_root_of_lt_phiThreshold`,
  `Papers.arxiv_2203_00321.example1_two_pos_roots_of_phiThreshold_lt`: first benchmark
  parameter regime (`f_M(z) = 7 z / (1 + z)²`, `f_N(z) = 3 / (1 + z)`), literal typo refutation,
  exact carrying capacities, and positive root counts across `φ₁ = 31 / 51`.
* `Papers.arxiv_2203_00321.not_isMigrantAlleeFertility_example2_literal`,
  `Papers.arxiv_2203_00321.example2_literal_discrepancy`,
  `Papers.arxiv_2203_00321.example2_migrantCarryingCapacity_mem_Ioo`,
  `Papers.arxiv_2203_00321.example2_satisfies_all_main_theorem_hypotheses`,
  `Papers.arxiv_2203_00321.example2_unique_pos_root_of_lt_phiThreshold`,
  `Papers.arxiv_2203_00321.example2_two_pos_roots_of_phiThreshold_lt`: second benchmark
  parameter regime (`f_M(z) = 8 z / (1 + z)²`, `f_N(z) = 9 / (1 + (6 / 5) z)`), literal typo
  refutation, positive root counts across `φ₁ = 38 / 63`, and joint intended-domain verification
  of all standing hypotheses together with `q x̂_M < x̃_N` and `p x̃_N < x̂_M`.
* `Papers.arxiv_2203_00321.exists_decreasing_without_subcritical_no_carryingCapacity`,
  `Papers.arxiv_2203_00321.exists_allee_without_subcritical_no_carryingCapacity`: smooth
  fertility functions satisfying all local derivative and persistence conditions except eventual
  subcriticality that fail to admit carrying-capacity solutions `s_N f_N(z) = 1` or
  `s_M f_M(z) = 1` above `C₀`.

## Source correspondence

Corresponds to `PM-Allee-Effect-Ess-V2.tex` (`arXiv:2203.00321v1`),
Section 2 numerical benchmarks (lines 304–345, ):
* First benchmark (`f_M(z) = 7 z / (1 + z)²`, `f_N(z) = 3 / (1 + z)`):
  `bevertonHoltFertility`, `isDecreasingFertility_bevertonHoltFertility`,
  `not_isMigrantAlleeFertility_example1_literal`, `example1_literal_discrepancy`,
  `example1_satisfies_hypotheses`, `example1_unique_pos_root_of_lt_phiThreshold`,
  `example1_two_pos_roots_of_phiThreshold_lt`.
* Second benchmark (`f_M(z) = 8 z / (1 + z)²`, `f_N(z) = 9 / (1 + (6 / 5) z)`):
  `not_isMigrantAlleeFertility_example2_literal`, `example2_literal_discrepancy`,
  `example2_migrantCarryingCapacity_mem_Ioo`, `example2_satisfies_all_main_theorem_hypotheses`,
  `example2_unique_pos_root_of_lt_phiThreshold`, `example2_two_pos_roots_of_phiThreshold_lt`.

## Formalization Notes

Documents and formalizes counterexamples for (1) eventual subcriticality in `(H1)`/`(H2)`
(`exists_allee_without_subcritical_no_carryingCapacity`,
`exists_decreasing_without_subcritical_no_carryingCapacity`) and (2) the omitted numerator factor
`z` in the displayed formulas `7 / (1 + z)²` and `8 / (1 + z)²` (`example1_literal_discrepancy`,
`example2_literal_discrepancy`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_00321

/-! ### 1. Beverton–Holt Decreasing Fertility and Carrying Capacity -/

/-- Beverton–Holt decreasing fertility function `f_N(z) = a / (1 + k z)`. -/
noncomputable def bevertonHoltFertility (a k z : ℝ) : ℝ := a / (1 + k * z)

theorem bevertonHoltFertility_def :
    bevertonHoltFertility = fun (a k z : ℝ) ↦ a / (1 + k * z) := by rfl

@[simp, grind =]
theorem bevertonHoltFertility_apply (a k z : ℝ) :
    bevertonHoltFertility a k z = a / (1 + k * z) := by rfl

private lemma hasDerivAt_bevertonHoltFertility {a k z : ℝ} (hkz : 1 + k * z ≠ 0) :
    HasDerivAt (bevertonHoltFertility a k) (-a * k / (1 + k * z) ^ 2) z := by
  have hlin : HasDerivAt (fun w ↦ 1 + k * w) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).const_add 1
  have hdiv := (hasDerivAt_const z a).div hlin hkz
  refine (hdiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by simp [bevertonHoltFertility_apply])).congr_deriv ?_
  ring

private lemma hasDerivAt_mul_bevertonHoltFertility {a k z : ℝ} (hkz : 1 + k * z ≠ 0) :
    HasDerivAt (fun w ↦ w * bevertonHoltFertility a k w) (a / (1 + k * z) ^ 2) z := by
  have hlin : HasDerivAt (fun w ↦ 1 + k * w) k z := by
    simpa using ((hasDerivAt_id z).const_mul k).const_add 1
  have hnum : HasDerivAt (fun w ↦ w * a) a z := by simpa using (hasDerivAt_id z).mul_const a
  have hdiv := hnum.div hlin hkz
  refine (hdiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by
      simp [bevertonHoltFertility_apply, mul_div_assoc])).congr_deriv ?_
  ring

/-- For `a > 0`, `k > 0`, `s_N ∈ (0, 1]`, and `1 < s_N a`, the Beverton–Holt function
`f_N(z) = a / (1 + k z)` satisfies `IsDecreasingFertility`. -/
theorem isDecreasingFertility_bevertonHoltFertility {a k sN : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hsN : sN ∈ Set.Ioc 0 1) (h0 : 1 < sN * a) :
    IsDecreasingFertility (bevertonHoltFertility a k) sN where
  hsN := hsN
  hpos := fun z hz ↦ by
    rw [bevertonHoltFertility_apply]
    exact div_pos ha (by nlinarith)
  hsmooth := fun z hz ↦ by
    rw [bevertonHoltFertility_def]
    exact contDiffAt_const.div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by nlinarith)
  hderiv_neg := fun z hz ↦ by
    rw [(hasDerivAt_bevertonHoltFertility (by nlinarith)).deriv]
    exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (by nlinarith) 2)
  htotal_deriv_pos := fun z hz ↦ by
    rw [(hasDerivAt_mul_bevertonHoltFertility (by nlinarith)).deriv]
    exact div_pos ha (pow_pos (by nlinarith) 2)
  hzero_persist := by simp [bevertonHoltFertility_apply, h0]
  heventually_subcritical := ⟨sN * a / k, div_pos (by linarith) hk, by
    rw [bevertonHoltFertility_apply, mul_div_cancel₀ _ hk.ne', ← mul_div_assoc,
      div_lt_one (by linarith)]
    linarith⟩

/-- Explicit carrying capacity `x̃_N = (s_N a - 1) / k` of the Beverton–Holt fertility
`f_N(z) = a / (1 + k z)`. -/
theorem nonMigrantCarryingCapacity_bevertonHoltFertility {a k sN : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hsN : sN ∈ Set.Ioc 0 1) (h0 : 1 < sN * a) :
    nonMigrantCarryingCapacity (bevertonHoltFertility a k) sN = (sN * a - 1) / k := by
  have hH2 := isDecreasingFertility_bevertonHoltFertility ha hk hsN h0
  refine (eq_nonMigrantCarryingCapacity_of_nonneg hH2 (div_nonneg (by linarith) hk.le) ?_).symm
  rw [bevertonHoltFertility_apply, mul_div_cancel₀ _ hk.ne']
  have hsa : sN * a ≠ 0 := by linarith
  field_simp [hsa]; ring

/-! ### 2. Cubic Reduction and Positive Root-Count Engine -/

private lemma hasDerivAt_const_div_one_add_sq {a z : ℝ} (h1z : 1 + z ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ a / (1 + w) ^ 2) (-2 * a / (1 + z) ^ 3) z := by
  have hden : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ 2) (2 * (1 + z)) z :=
    (((hasDerivAt_id z).const_add 1).fun_pow 2).congr_deriv (by dsimp only [id]; ring)
  refine ((hasDerivAt_const z a).div hden (pow_ne_zero 2 h1z)).congr_deriv ?_
  field_simp [h1z]; ring

private lemma not_isMigrantAlleeFertility_const_div_one_add_sq {a sM C₀ : ℝ} (ha : 1 ≤ a) :
    ¬ IsMigrantAlleeFertility (fun z : ℝ ↦ a / (1 + z) ^ 2) sM C₀ := by
  intro h
  have h0 := h.fM_zero_lt_one
  norm_num at h0
  linarith

private lemma cubic_eq_zero_unique_pos_of_c0_nonneg {c₃ c₂ c₁ c₀ r₃ x : ℝ}
    (hc₃ : c₃ < 0) (hc₁ : 0 < c₁) (hc₀ : 0 ≤ c₀) (hr₃ : 0 < r₃)
    (hPr₃ : c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀ = 0)
    (hx : 0 < x) (hPx : c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ = 0) :
    x = r₃ := by
  set b₁ := c₃ * r₃ + c₂
  set b₀ := c₃ * r₃ ^ 2 + c₂ * r₃ + c₁
  have hrb₀ : r₃ * b₀ + c₀ = 0 := by
    calc r₃ * b₀ + c₀ = c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀ := by ring
      _ = 0 := hPr₃
  have hb₀ : b₀ ≤ 0 := by nlinarith
  have hb₁ : b₁ < 0 := by nlinarith [show r₃ * b₁ + c₁ = b₀ by ring]
  have hfac : (x - r₃) * (c₃ * x ^ 2 + b₁ * x + b₀) = 0 := by
    calc (x - r₃) * (c₃ * x ^ 2 + b₁ * x + b₀)
        = (c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) -
            (c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀) := by ring
      _ = 0 := by rw [hPx, hPr₃, sub_self]
  have hquad_neg : c₃ * x ^ 2 + b₁ * x + b₀ < 0 := by
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    nlinarith
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · linarith
  · linarith

private lemma cubic_eq_zero_subthreshold_unique {c₃ c₂ c₁ c₀ r₃ x y : ℝ}
    (hc₃ : c₃ < 0) (hc₁ : 0 < c₁) (hr₃ : 0 < r₃)
    (hPr₃ : c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀ = 0)
    (hx : 0 < x) (hxr : x ≠ r₃) (hPx : c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ = 0)
    (hy : 0 < y) (hyr : y ≠ r₃) (hPy : c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ = 0) :
    x = y := by
  rcases le_or_gt 0 c₀ with hc₀ | hc₀
  · exact False.elim (hxr (cubic_eq_zero_unique_pos_of_c0_nonneg hc₃ hc₁ hc₀ hr₃ hPr₃ hx hPx))
  · set b₁ := c₃ * r₃ + c₂
    set b₀ := c₃ * r₃ ^ 2 + c₂ * r₃ + c₁
    have hrb₀ : r₃ * b₀ + c₀ = 0 := by
      calc r₃ * b₀ + c₀ = c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀ := by ring
        _ = 0 := hPr₃
    have hb₀ : 0 < b₀ := by nlinarith
    have hfac_x : (x - r₃) * (c₃ * x ^ 2 + b₁ * x + b₀) = 0 := by
      calc (x - r₃) * (c₃ * x ^ 2 + b₁ * x + b₀)
          = (c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) -
              (c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀) := by ring
        _ = 0 := by rw [hPx, hPr₃, sub_self]
    have hfac_y : (y - r₃) * (c₃ * y ^ 2 + b₁ * y + b₀) = 0 := by
      calc (y - r₃) * (c₃ * y ^ 2 + b₁ * y + b₀)
          = (c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) -
              (c₃ * r₃ ^ 3 + c₂ * r₃ ^ 2 + c₁ * r₃ + c₀) := by ring
        _ = 0 := by rw [hPy, hPr₃, sub_self]
    have hQx : c₃ * x ^ 2 + b₁ * x + b₀ = 0 :=
      (mul_eq_zero.mp hfac_x).resolve_left (sub_ne_zero.mpr hxr)
    have hQy : c₃ * y ^ 2 + b₁ * y + b₀ = 0 :=
      (mul_eq_zero.mp hfac_y).resolve_left (sub_ne_zero.mpr hyr)
    have hlin_x : c₃ * x + b₁ < 0 := by
      have hmul : x * (c₃ * x + b₁) + b₀ = 0 := by
        calc x * (c₃ * x + b₁) + b₀ = c₃ * x ^ 2 + b₁ * x + b₀ := by ring
          _ = 0 := hQx
      nlinarith
    have hlin_xy : c₃ * (x + y) + b₁ < 0 := by nlinarith
    have hdiff : (x - y) * (c₃ * (x + y) + b₁) = 0 := by
      calc (x - y) * (c₃ * (x + y) + b₁)
          = (c₃ * x ^ 2 + b₁ * x + b₀) - (c₃ * y ^ 2 + b₁ * y + b₀) := by ring
        _ = 0 := by rw [hQx, hQy, sub_self]
    rcases mul_eq_zero.mp hdiff with hxy | hsum
    · linarith
    · linarith

private lemma qPhi_predation_bevertonHolt_eq_one_iff {a B k sM sN p q φ x : ℝ}
    (hsM : 0 < sM) (hsN : 0 < sN) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (hφ : φ ∈ Set.Icc 0 1) (hx : 0 ≤ x) :
    qPhi (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN p q φ x = 1 ↔
      (-(d1 sM sN p φ ^ 2 * k * d2 sM sN q φ)) * x ^ 3 +
        (φ * sM * a * d1 sM sN p φ * k * d2 sM sN q φ +
          (1 - φ) * sN * B * d1 sM sN p φ ^ 2 -
          (d1 sM sN p φ ^ 2 + 2 * d1 sM sN p φ * k * d2 sM sN q φ)) * x ^ 2 +
        (d1 sM sN p φ * (φ * sM * a + 2 * (1 - φ) * sN * B - 2) - k * d2 sM sN q φ) * x +
        ((1 - φ) * sN * B - 1) = 0 := by
  set D₁ := d1 sM sN p φ
  set D₂ := d2 sM sN q φ
  have hD₁ : 0 < D₁ := d1_pos hsM hsN hp hφ
  have hD₂ : 0 < D₂ := d2_pos hsM hsN hq hφ
  have hden1 : 1 + D₁ * x ≠ 0 := by nlinarith
  have hkD₂x : 0 ≤ k * (D₂ * x) := mul_nonneg hk.le (mul_nonneg hD₂.le hx)
  have hden2 : 1 + k * (D₂ * x) ≠ 0 := by linarith
  have hprod : (1 + D₁ * x) ^ 2 * (1 + k * (D₂ * x)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hden1) hden2
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right hprod, qPhi_apply, predationAlleeFertility_apply,
    bevertonHoltFertility_apply]
  have hid :
      (φ * sM * (a * (D₁ * x) / (1 + D₁ * x) ^ 2) +
          (1 - φ) * sN * (B / (1 + k * (D₂ * x))) - 1) *
        ((1 + D₁ * x) ^ 2 * (1 + k * (D₂ * x))) =
      (-(D₁ ^ 2 * k * D₂)) * x ^ 3 +
        (φ * sM * a * D₁ * k * D₂ + (1 - φ) * sN * B * D₁ ^ 2 -
          (D₁ ^ 2 + 2 * D₁ * k * D₂)) * x ^ 2 +
        (D₁ * (φ * sM * a + 2 * (1 - φ) * sN * B - 2) - k * D₂) * x +
        ((1 - φ) * sN * B - 1) := by
    field_simp [hden1, hden2]; ring
  rw [hid]

private lemma isSubthresholdUniqueness_predation_bevertonHolt {a B k sM sN p q : ℝ}
    (hH1 : IsMigrantAlleeFertility (predationAlleeFertility a 1) sM 1)
    (hH2 : IsDecreasingFertility (bevertonHoltFertility B k) sN)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hk : 0 < k)
    (hc0_lt : 1 < p * nonMigrantCarryingCapacity (bevertonHoltFertility B k) sN)
    (hq_sM : q * sM < sN) (hp_sN : p * sN < sM)
    (hc1_pos : ∀ φ ∈ Set.Ioo 0 1,
      0 < d1 sM sN p φ * (φ * sM * a + 2 * (1 - φ) * sN * B - 2) - k * d2 sM sN q φ) :
    IsSubthresholdUniqueness (predationAlleeFertility a 1) (bevertonHoltFertility B k)
      sM sN p q 1 where
  hp := hp
  hq := hq
  hc0_lt := hc0_lt
  hq_sM := hq_sM
  hp_sN := hp_sN
  hsubthreshold_unique := by
    intro φ hφ x hx y hy hqx hqy
    have hφIcc : φ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hφ
    have hfN_c0 : 1 < sN * bevertonHoltFertility B k (1 / p) :=
      (one_lt_mul_fN_div_iff_c0_lt_mul_carryingCapacity hH2 zero_le_one hp.1).mpr hc0_lt
    obtain ⟨r₃, ⟨hr₃_gt, hqr₃⟩, _⟩ := existsUnique_qPhi_eq_one_gt_crit hH1 hH2 hp.1 hq.1
      hfN_c0 hq_sM hp_sN hφ
    have hD₁ : 0 < d1 sM sN p φ := d1_pos hH1.sM_pos hH2.sN_pos hp.1 hφIcc
    have hD₂ : 0 < d2 sM sN q φ := d2_pos hH1.sM_pos hH2.sN_pos hq.1 hφIcc
    have hr₃_pos : 0 < r₃ := lt_trans (div_pos zero_lt_one hD₁) hr₃_gt
    have hc₃ : -(d1 sM sN p φ ^ 2 * k * d2 sM sN q φ) < 0 := neg_lt_zero.mpr (by positivity)
    have hPr₃ := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos hp.1 hq.1 hk
      hφIcc hr₃_pos.le).mp hqr₃
    have hPx := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos hp.1 hq.1 hk
      hφIcc hx.1.le).mp hqx
    have hPy := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos hp.1 hq.1 hk
      hφIcc hy.1.le).mp hqy
    exact cubic_eq_zero_subthreshold_unique hc₃ (hc1_pos φ hφ) hr₃_pos hPr₃
      hx.1 (lt_trans hx.2 hr₃_gt).ne hPx hy.1 (lt_trans hy.2 hr₃_gt).ne hPy

private lemma unique_pos_root_of_lt_phiThreshold_predation_bevertonHolt {a B k sM sN p q φ : ℝ}
    (hH1 : IsMigrantAlleeFertility (predationAlleeFertility a 1) sM 1)
    (hH2 : IsDecreasingFertility (bevertonHoltFertility B k) sN)
    (hH3 : IsSubthresholdUniqueness (predationAlleeFertility a 1) (bevertonHoltFertility B k)
      sM sN p q 1)
    (hk : 0 < k)
    (hc1_pos : ∀ ψ ∈ Set.Ioo 0 1,
      0 < d1 sM sN p ψ * (ψ * sM * a + 2 * (1 - ψ) * sN * B - 2) - k * d2 sM sN q ψ)
    (hφ : φ ∈ Set.Ico 0
      (phiThreshold (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN)) :
    1 < r0 (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN p q 0 φ ∧
      (∃! x, 0 < x ∧
        qPhi (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN p q φ x = 1) ∧
      (∃! x, 0 ≤ x ∧
        fPhiM (predationAlleeFertility a 1) sM sN p φ x =
          fPhiN (bevertonHoltFertility B k) sM sN q φ x) := by
  set fM := predationAlleeFertility a 1
  set fN := bevertonHoltFertility B k
  have hr0_gt : 1 < r0 fM fN sM sN p q 0 φ := origin_r0_gt_one_of_lt_phiThreshold hH1 hH2 hφ.2
  have hφ_lt_one : φ < 1 := lt_trans hφ.2 (phiThreshold_mem_Ioo hH1 hH2).2
  have hpos_uniq : ∃! x, 0 < x ∧ qPhi fM fN sM sN p q φ x = 1 := by
    rcases eq_or_lt_of_le hφ.1 with rfl | hφ_pos
    · refine ⟨nonMigrantCarryingCapacity fN sN / sN, ?_, ?_⟩
      · refine ⟨div_pos (nonMigrantCarryingCapacity_pos hH2) hH2.sN_pos, ?_⟩
        rw [qPhi_apply, d2_zero, mul_div_cancel₀ _ hH2.sN_pos.ne']
        simp [mul_fN_nonMigrantCarryingCapacity hH2]
      · rintro y ⟨hy_pos, hqy⟩
        rw [qPhi_apply, d2_zero] at hqy
        simp only [zero_mul, zero_add, sub_zero, one_mul] at hqy
        have hsy := eq_nonMigrantCarryingCapacity_of_nonneg hH2
          (mul_pos hH2.sN_pos hy_pos).le hqy
        exact (eq_div_iff hH2.sN_pos.ne').mpr (by linarith)
    · have hφIoo : φ ∈ Set.Ioo 0 1 := ⟨hφ_pos, hφ_lt_one⟩
      have hφIcc : φ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hφIoo
      set r₃ := upperEggEquilibrium fM fN sM sN p q 1 φ
      have hr₃_pos : 0 < r₃ := upperEggEquilibrium_pos hH1 hH2 hH3 hφIoo
      have hqr₃ : qPhi fM fN sM sN p q φ r₃ = 1 := qPhi_upperEggEquilibrium hH1 hH2 hH3 hφIoo
      refine ⟨r₃, ⟨hr₃_pos, hqr₃⟩, fun y ⟨hy_pos, hqy⟩ ↦ ?_⟩
      have hc₃ : -(d1 sM sN p φ ^ 2 * k * d2 sM sN q φ) < 0 := by
        have hD₁ := d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos hφIcc
        have hD₂ := d2_pos hH1.sM_pos hH2.sN_pos hH3.q_pos hφIcc
        exact neg_lt_zero.mpr (by positivity)
      have hc₀ : 0 ≤ (1 - φ) * sN * B - 1 := by
        have hr0_eq : r0 fM fN sM sN p q 0 φ = (1 - φ) * sN * B := by
          simp [fM, fN, r0_apply]; ring
        linarith
      have hPr₃ := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos
        hH3.p_pos hH3.q_pos hk hφIcc hr₃_pos.le).mp hqr₃
      have hPy := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos
        hH3.p_pos hH3.q_pos hk hφIcc hy_pos.le).mp hqy
      exact cubic_eq_zero_unique_pos_of_c0_nonneg hc₃ (hc1_pos φ hφIoo) hc₀ hr₃_pos hPr₃
        hy_pos hPy
  refine ⟨hr0_gt, hpos_uniq, ?_⟩
  obtain ⟨x, ⟨hx_pos, hqx⟩, hx_uniq⟩ := hpos_uniq
  have hf_iff : ∀ y, fPhiM fM sM sN p φ y = fPhiN fN sM sN q φ y ↔
      qPhi fM fN sM sN p q φ y = 1 := fun y ↦ by
    constructor <;> intro h <;>
      linarith [qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ y]
  refine ⟨x, ⟨hx_pos.le, (hf_iff x).mpr hqx⟩, fun y ⟨hy_nn, hfy⟩ ↦ ?_⟩
  have hqy : qPhi fM fN sM sN p q φ y = 1 := (hf_iff y).mp hfy
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    rw [h0, qPhi_at_zero] at hqy
    linarith
  exact hx_uniq y ⟨lt_of_le_of_ne hy_nn hy_ne.symm, hqy⟩

private lemma two_pos_roots_of_phiThreshold_lt_predation_bevertonHolt {a B k sM sN p q φ : ℝ}
    (hH1 : IsMigrantAlleeFertility (predationAlleeFertility a 1) sM 1)
    (hH2 : IsDecreasingFertility (bevertonHoltFertility B k) sN)
    (hH3 : IsSubthresholdUniqueness (predationAlleeFertility a 1) (bevertonHoltFertility B k)
      sM sN p q 1)
    (hk : 0 < k)
    (hc1_pos : ∀ ψ ∈ Set.Ioo 0 1,
      0 < d1 sM sN p ψ * (ψ * sM * a + 2 * (1 - ψ) * sN * B - 2) - k * d2 sM sN q ψ)
    (hφ : φ ∈ Set.Ioc
      (phiThreshold (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN) 1) :
    r0 (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN p q 0 φ < 1 ∧
      ∃ r₁ r₂, 0 < r₁ ∧ r₁ < 1 / d1 sM sN p φ ∧ 1 / d1 sM sN p φ < r₂ ∧
        {x : ℝ | 0 < x ∧
          qPhi (predationAlleeFertility a 1) (bevertonHoltFertility B k) sM sN p q φ x = 1} =
          {r₁, r₂} ∧
        {x : ℝ | 0 ≤ x ∧
          fPhiM (predationAlleeFertility a 1) sM sN p φ x =
            fPhiN (bevertonHoltFertility B k) sM sN q φ x} = {r₁, r₂} := by
  set fM := predationAlleeFertility a 1
  set fN := bevertonHoltFertility B k
  have hr0_lt : r0 fM fN sM sN p q 0 φ < 1 := origin_r0_lt_one_of_phiThreshold_lt hH1 hH2 hφ.1
  have hφ_pos : 0 < φ := lt_trans (phiThreshold_mem_Ioo hH1 hH2).1 hφ.1
  have hf_eq_set :
      {x : ℝ | 0 ≤ x ∧ fPhiM fM sM sN p φ x = fPhiN fN sM sN q φ x} =
        {x : ℝ | 0 < x ∧ qPhi fM fN sM sN p q φ x = 1} := by
    ext x
    simp only [Set.mem_ofPred]
    constructor
    · rintro ⟨hx_nn, hfx⟩
      have hqx : qPhi fM fN sM sN p q φ x = 1 := by
        linarith [qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ x]
      have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, qPhi_at_zero] at hqx; linarith
      exact ⟨lt_of_le_of_ne hx_nn hx_ne.symm, hqx⟩
    · rintro ⟨hx_pos, hqx⟩
      exact ⟨hx_pos.le, by linarith [qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ x]⟩
  refine ⟨hr0_lt, ?_⟩
  rcases lt_or_eq_of_le hφ.2 with hφ_lt_one | rfl
  · have hφIoo : φ ∈ Set.Ioo 0 1 := ⟨hφ_pos, hφ_lt_one⟩
    have hφIcc : φ ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hφIoo
    have hD₁ : 0 < d1 sM sN p φ := d1_pos hH1.sM_pos hH2.sN_pos hH3.p_pos hφIcc
    have hD₂ : 0 < d2 sM sN q φ := d2_pos hH1.sM_pos hH2.sN_pos hH3.q_pos hφIcc
    set x₀ := 1 / d1 sM sN p φ
    set r₂ := upperEggEquilibrium fM fN sM sN p q 1 φ
    have hx₀_pos : 0 < x₀ := div_pos zero_lt_one hD₁
    have hx₀_lt_r₂ : x₀ < r₂ := crit_lt_upperEggEquilibrium hH1 hH2 hH3 hφIoo
    have hr₂_pos : 0 < r₂ := lt_trans hx₀_pos hx₀_lt_r₂
    have hqr₂ : qPhi fM fN sM sN p q φ r₂ = 1 := qPhi_upperEggEquilibrium hH1 hH2 hH3 hφIoo
    have hq_zero : qPhi fM fN sM sN p q φ 0 < 1 := by rwa [qPhi_at_zero]
    have hq_x₀ : 1 < qPhi fM fN sM sN p q φ x₀ := by
      linarith [fPhiM_lt_fPhiN_at_crit hH1 hH2 hH3.p_pos hH3.q_pos
        (hH3.one_lt_mul_fN_c0_div_p hH1 hH2) hH3.hq_sM hH3.hp_sN hφIoo,
        qPhi_sub_one_eq_fPhiN_sub_fPhiM fM fN sM sN p q φ x₀]
    have hcont : ContinuousOn (qPhi fM fN sM sN p q φ) (Set.Icc 0 x₀) := fun x hx ↦
      (hasDerivAt_qPhi hH1 hH2 hH3.p_pos hH3.q_pos hφIcc hx.1).continuousAt.continuousWithinAt
    obtain ⟨r₁, hr₁Icc, hqr₁⟩ := intermediate_value_Icc hx₀_pos.le hcont ⟨hq_zero.le, hq_x₀.le⟩
    have hr₁_ne_zero : r₁ ≠ 0 := fun h0 ↦ hq_zero.ne (h0 ▸ hqr₁)
    have hr₁_ne_x₀ : r₁ ≠ x₀ := fun hx ↦ hq_x₀.ne' (hx ▸ hqr₁)
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁Icc.1 hr₁_ne_zero.symm
    have hr₁_lt_x₀ : r₁ < x₀ := lt_of_le_of_ne hr₁Icc.2 hr₁_ne_x₀
    have hset : {x : ℝ | 0 < x ∧ qPhi fM fN sM sN p q φ x = 1} = {r₁, r₂} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx_pos, hqx⟩
        by_cases hxr₂ : x = r₂
        · exact Or.inr hxr₂
        · left
          have hc₃ : -(d1 sM sN p φ ^ 2 * k * d2 sM sN q φ) < 0 :=
            neg_lt_zero.mpr (by positivity)
          have hPr₂ := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos
            hH3.p_pos hH3.q_pos hk hφIcc hr₂_pos.le).mp hqr₂
          have hPr₁ := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos
            hH3.p_pos hH3.q_pos hk hφIcc hr₁_pos.le).mp hqr₁
          have hPx := (qPhi_predation_bevertonHolt_eq_one_iff hH1.sM_pos hH2.sN_pos
            hH3.p_pos hH3.q_pos hk hφIcc hx_pos.le).mp hqx
          exact cubic_eq_zero_subthreshold_unique hc₃ (hc1_pos φ hφIoo) hr₂_pos hPr₂
            hx_pos hxr₂ hPx hr₁_pos (lt_trans hr₁_lt_x₀ hx₀_lt_r₂).ne hPr₁
      · rintro (rfl | rfl)
        · exact ⟨hr₁_pos, hqr₁⟩
        · exact ⟨hr₂_pos, hqr₂⟩
    exact ⟨r₁, r₂, hr₁_pos, hr₁_lt_x₀, hx₀_lt_r₂, hset, hf_eq_set.trans hset⟩
  · set r₁ := migrantAlleeThreshold fM sM 1 / sM
    set r₂ := migrantCarryingCapacity fM sM 1 / sM
    have hr₁_pos : 0 < r₁ := div_pos (migrantAlleeThreshold_pos hH1) hH1.sM_pos
    have hr₁_lt : r₁ < 1 / d1 sM sN p 1 := by
      rw [d1_one]
      exact div_lt_div_of_pos_right (migrantAlleeThreshold_lt_c0 hH1) hH1.sM_pos
    have hr₂_gt : 1 / d1 sM sN p 1 < r₂ := by
      rw [d1_one]
      exact div_lt_div_of_pos_right (c0_lt_migrantCarryingCapacity hH1) hH1.sM_pos
    have hset : {x : ℝ | 0 < x ∧ qPhi fM fN sM sN p q 1 x = 1} = {r₁, r₂} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx_pos, hqx⟩
        rw [qPhi_apply, d1_one] at hqx
        simp only [one_mul, sub_self, zero_mul, add_zero] at hqx
        have hmem : sM * x ∈ {z : ℝ | 0 ≤ z ∧ sM * fM z = 1} :=
          ⟨(mul_pos hH1.sM_pos hx_pos).le, hqx⟩
        rw [migrant_roots_eq_pair hH1, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl ((eq_div_iff hH1.sM_pos.ne').mpr (by linarith))
        · exact Or.inr ((eq_div_iff hH1.sM_pos.ne').mpr (by linarith))
      · rintro (rfl | rfl)
        · refine ⟨hr₁_pos, ?_⟩
          rw [qPhi_apply, d1_one, mul_div_cancel₀ _ hH1.sM_pos.ne']
          simp [mul_fM_migrantAlleeThreshold hH1]
        · refine ⟨lt_trans hr₁_pos (lt_trans hr₁_lt hr₂_gt), ?_⟩
          rw [qPhi_apply, d1_one, mul_div_cancel₀ _ hH1.sM_pos.ne']
          simp [mul_fM_migrantCarryingCapacity hH1]
    exact ⟨r₁, r₂, hr₁_pos, hr₁_lt, hr₂_gt, hset, hf_eq_set.trans hset⟩

/-! ### 3. First Concrete Benchmark Regime (`f_M(z) = 7 z / (1 + z)²`, `f_N(z) = 3 / (1 + z)`) -/

/-- The literal decreasing expression `z ↦ 7 / (1 + z)²` fails `IsMigrantAlleeFertility` for
every survival probability `s_M` and putative unimodal peak `C₀`. -/
theorem not_isMigrantAlleeFertility_example1_literal {sM C₀ : ℝ} :
    ¬ IsMigrantAlleeFertility (fun z : ℝ ↦ 7 / (1 + z) ^ 2) sM C₀ :=
  not_isMigrantAlleeFertility_const_div_one_add_sq (by norm_num)

/-- Discrepancy summary for the literal expression `z ↦ 7 / (1 + z)²`: it fails
`IsMigrantAlleeFertility`, has strictly negative derivative `-14 / (1 + z)³` on `[0, ∞)`, and
yields a negative origin threshold `-31 / 47 < 0`. -/
theorem example1_literal_discrepancy :
    (∀ sM C₀, ¬ IsMigrantAlleeFertility (fun z : ℝ ↦ 7 / (1 + z) ^ 2) sM C₀) ∧
      (∀ z ≥ 0, deriv (fun w : ℝ ↦ 7 / (1 + w) ^ 2) z = -14 / (1 + z) ^ 3 ∧
        deriv (fun w : ℝ ↦ 7 / (1 + w) ^ 2) z < 0) ∧
      phiThreshold (fun z : ℝ ↦ 7 / (1 + z) ^ 2) (bevertonHoltFertility 3 1) (7 / 10) (17 / 20) =
        -31 / 47 := by
  refine ⟨fun _ _ ↦ not_isMigrantAlleeFertility_example1_literal, fun z hz ↦ ?_, ?_⟩
  · have hder := (hasDerivAt_const_div_one_add_sq (a := 7) (z := z) (by linarith)).deriv
    have hval : (-2 : ℝ) * 7 / (1 + z) ^ 3 = -14 / (1 + z) ^ 3 := by ring
    rw [hder, hval]
    exact ⟨rfl, div_neg_of_neg_of_pos (by norm_num) (pow_pos (by linarith) 3)⟩
  · rw [phiThreshold_def, bevertonHoltFertility_apply]
    norm_num

private lemma example1_c1_pos (φ : ℝ) (hφ : φ ∈ Set.Ioo 0 1) :
    0 < d1 (7 / 10) (17 / 20) (4 / 5) φ *
        (φ * (7 / 10) * 7 + 2 * (1 - φ) * (17 / 20) * 3 - 2) -
      1 * d2 (7 / 10) (17 / 20) (4 / 5) φ := by
  rw [d1_apply, d2_apply]
  have hid :
      (φ * (7 / 10) + 4 / 5 * (1 - φ) * (17 / 20)) *
          (φ * (7 / 10) * 7 + 2 * (1 - φ) * (17 / 20) * 3 - 2) -
        1 * (4 / 5 * φ * (7 / 10) + (1 - φ) * (17 / 20)) =
      (-2 * φ ^ 2 + 108 * φ + 629) / 500 := by ring
  rw [hid]
  have hφ2 : φ ^ 2 < 1 := by nlinarith [hφ.1, hφ.2]
  linarith [hφ.1]

/-- Complete hypothesis and parameter verification for the first saturating-predator Allee
benchmark `f_M(z) = 7 z / (1 + z)²`, `f_N(z) = 3 / (1 + z)`, `s_M = 7 / 10`, `s_N = 17 / 20`,
`p = 4 / 5`, `q = 4 / 5`, with threshold `φ₁ = 31 / 51`, non-migrant carrying capacity
`x̃_N = 31 / 20`, migrant Allee threshold `x̃_M = 2 / 5`, and migrant carrying capacity
`x̂_M = 5 / 2`. -/
theorem example1_satisfies_hypotheses :
    IsMigrantAlleeFertility (predationAlleeFertility 7 1) (7 / 10) 1 ∧
      IsDecreasingFertility (bevertonHoltFertility 3 1) (17 / 20) ∧
      phiThreshold (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
        (7 / 10) (17 / 20) = 31 / 51 ∧
      nonMigrantCarryingCapacity (bevertonHoltFertility 3 1) (17 / 20) = 31 / 20 ∧
      migrantAlleeThreshold (predationAlleeFertility 7 1) (7 / 10) 1 = 2 / 5 ∧
      migrantCarryingCapacity (predationAlleeFertility 7 1) (7 / 10) 1 = 5 / 2 ∧
      IsSubthresholdUniqueness (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
        (7 / 10) (17 / 20) (4 / 5) (4 / 5) 1 := by
  have hH1 : IsMigrantAlleeFertility (predationAlleeFertility 7 1) (7 / 10) 1 :=
    isMigrantAlleeFertility_predationAlleeFertility zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hH2 : IsDecreasingFertility (bevertonHoltFertility 3 1) (17 / 20) :=
    isDecreasingFertility_bevertonHoltFertility (by norm_num) zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hxN : nonMigrantCarryingCapacity (bevertonHoltFertility 3 1) (17 / 20) = 31 / 20 := by
    rw [nonMigrantCarryingCapacity_bevertonHoltFertility (by norm_num) zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hphi : phiThreshold (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
      (7 / 10) (17 / 20) = 31 / 51 := by
    rw [phiThreshold_def, predationAlleeFertility_apply, bevertonHoltFertility_apply]
    norm_num
  have hxtildeM : migrantAlleeThreshold (predationAlleeFertility 7 1) (7 / 10) 1 = 2 / 5 :=
    (eq_migrantAlleeThreshold_of_mem_Icc hH1 ⟨by norm_num, by norm_num⟩
      (by rw [predationAlleeFertility_apply]; norm_num)).symm
  have hxhatM : migrantCarryingCapacity (predationAlleeFertility 7 1) (7 / 10) 1 = 5 / 2 :=
    (eq_migrantCarryingCapacity_of_ge hH1 (by norm_num)
      (by rw [predationAlleeFertility_apply]; norm_num)).symm
  have hH3 : IsSubthresholdUniqueness (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
      (7 / 10) (17 / 20) (4 / 5) (4 / 5) 1 :=
    isSubthresholdUniqueness_predation_bevertonHolt hH1 hH2 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ zero_lt_one (by rw [hxN]; norm_num) (by norm_num) (by norm_num)
      example1_c1_pos
  exact ⟨hH1, hH2, hphi, hxN, hxtildeM, hxhatM, hH3⟩

/-- For every `φ ∈ [0, 31 / 51)` in the first benchmark regime, `R₀(0, φ) > 1`, the equation
`Q_φ(x) = 1` admits a unique positive solution, and the curves `F_φ^M` and `F_φ^N` intersect at a
unique nonnegative point. -/
theorem example1_unique_pos_root_of_lt_phiThreshold {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (31 / 51)) :
    1 < r0 (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
        (7 / 10) (17 / 20) (4 / 5) (4 / 5) 0 φ ∧
      (∃! x, 0 < x ∧ qPhi (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
        (7 / 10) (17 / 20) (4 / 5) (4 / 5) φ x = 1) ∧
      (∃! x, 0 ≤ x ∧ fPhiM (predationAlleeFertility 7 1) (7 / 10) (17 / 20) (4 / 5) φ x =
        fPhiN (bevertonHoltFertility 3 1) (7 / 10) (17 / 20) (4 / 5) φ x) := by
  obtain ⟨hH1, hH2, hphi, _, _, _, hH3⟩ := example1_satisfies_hypotheses
  exact unique_pos_root_of_lt_phiThreshold_predation_bevertonHolt hH1 hH2 hH3 zero_lt_one
    example1_c1_pos (by rwa [hphi])

/-- For every `φ ∈ (31 / 51, 1]` in the first benchmark regime, `R₀(0, φ) < 1`, the equation
`Q_φ(x) = 1` admits exactly two positive solutions separated by `1 / d₁(φ)`, and the curves
`F_φ^M` and `F_φ^N` intersect at those exact two points on `[0, ∞)`. -/
theorem example1_two_pos_roots_of_phiThreshold_lt {φ : ℝ} (hφ : φ ∈ Set.Ioc (31 / 51) 1) :
    r0 (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
        (7 / 10) (17 / 20) (4 / 5) (4 / 5) 0 φ < 1 ∧
      ∃ r₁ r₂, 0 < r₁ ∧ r₁ < 1 / d1 (7 / 10) (17 / 20) (4 / 5) φ ∧
        1 / d1 (7 / 10) (17 / 20) (4 / 5) φ < r₂ ∧
        {x : ℝ | 0 < x ∧ qPhi (predationAlleeFertility 7 1) (bevertonHoltFertility 3 1)
          (7 / 10) (17 / 20) (4 / 5) (4 / 5) φ x = 1} = {r₁, r₂} ∧
        {x : ℝ | 0 ≤ x ∧ fPhiM (predationAlleeFertility 7 1) (7 / 10) (17 / 20) (4 / 5) φ x =
          fPhiN (bevertonHoltFertility 3 1) (7 / 10) (17 / 20) (4 / 5) φ x} = {r₁, r₂} := by
  obtain ⟨hH1, hH2, hphi, _, _, _, hH3⟩ := example1_satisfies_hypotheses
  exact two_pos_roots_of_phiThreshold_lt_predation_bevertonHolt hH1 hH2 hH3 zero_lt_one
    example1_c1_pos (by rwa [hphi])

/-! ### 4. Second Concrete Benchmark Regime and Joint Intended-Domain Witness -/

/-- The literal decreasing expression `z ↦ 8 / (1 + z)²` fails `IsMigrantAlleeFertility` for
every survival probability `s_M` and putative unimodal peak `C₀`. -/
theorem not_isMigrantAlleeFertility_example2_literal {sM C₀ : ℝ} :
    ¬ IsMigrantAlleeFertility (fun z : ℝ ↦ 8 / (1 + z) ^ 2) sM C₀ :=
  not_isMigrantAlleeFertility_const_div_one_add_sq (by norm_num)

/-- Discrepancy summary for the literal expression `z ↦ 8 / (1 + z)²`: it fails
`IsMigrantAlleeFertility`, has strictly negative derivative `-16 / (1 + z)³` on `[0, ∞)`, and
yields a negative origin threshold `-2 / 3 < 0`. -/
theorem example2_literal_discrepancy :
    (∀ sM C₀, ¬ IsMigrantAlleeFertility (fun z : ℝ ↦ 8 / (1 + z) ^ 2) sM C₀) ∧
      (∀ z ≥ 0, deriv (fun w : ℝ ↦ 8 / (1 + w) ^ 2) z = -16 / (1 + z) ^ 3 ∧
        deriv (fun w : ℝ ↦ 8 / (1 + w) ^ 2) z < 0) ∧
      phiThreshold (fun z : ℝ ↦ 8 / (1 + z) ^ 2) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) = -2 / 3 := by
  refine ⟨fun _ _ ↦ not_isMigrantAlleeFertility_example2_literal, fun z hz ↦ ?_, ?_⟩
  · have hder := (hasDerivAt_const_div_one_add_sq (a := 8) (z := z) (by linarith)).deriv
    have hval : (-2 : ℝ) * 8 / (1 + z) ^ 3 = -16 / (1 + z) ^ 3 := by ring
    rw [hder, hval]
    exact ⟨rfl, div_neg_of_neg_of_pos (by norm_num) (pow_pos (by linarith) 3)⟩
  · rw [phiThreshold_def, bevertonHoltFertility_apply]
    norm_num

private lemma example2_c1_pos (φ : ℝ) (hφ : φ ∈ Set.Ioo 0 1) :
    0 < d1 (3 / 5) (7 / 25) (9 / 10) φ *
        (φ * (3 / 5) * 8 + 2 * (1 - φ) * (7 / 25) * 9 - 2) -
      6 / 5 * d2 (3 / 5) (7 / 25) (9 / 20) φ := by
  rw [d1_apply, d2_apply]
  have hid :
      (φ * (3 / 5) + 9 / 10 * (1 - φ) * (7 / 25)) *
          (φ * (3 / 5) * 8 + 2 * (1 - φ) * (7 / 25) * 9 - 2) -
        6 / 5 * (9 / 20 * φ * (3 / 5) + (1 - φ) * (7 / 25)) =
      (-1044 * φ ^ 2 + 12618 * φ + 5376) / 12500 := by ring
  rw [hid]
  have hφ2 : φ ^ 2 < 1 := by nlinarith [hφ.1, hφ.2]
  linarith [hφ.1]

/-- Rational enclosure `2 < x̂_M < 5 / 2` for the migrant carrying capacity in the second
benchmark regime `f_M(z) = 8 z / (1 + z)²`, `s_M = 3 / 5`, `C₀ = 1`. -/
theorem example2_migrantCarryingCapacity_mem_Ioo :
    migrantCarryingCapacity (predationAlleeFertility 8 1) (3 / 5) 1 ∈ Set.Ioo 2 (5 / 2) := by
  have hH1 : IsMigrantAlleeFertility (predationAlleeFertility 8 1) (3 / 5) 1 :=
    isMigrantAlleeFertility_predationAlleeFertility zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  set xhatM := migrantCarryingCapacity (predationAlleeFertility 8 1) (3 / 5) 1
  have hxhat_ge : (1 : ℝ) ≤ xhatM := (c0_lt_migrantCarryingCapacity hH1).le
  have hroot := mul_fM_migrantCarryingCapacity hH1
  have hf_xhat : predationAlleeFertility 8 1 xhatM = 5 / 3 := by linarith
  constructor
  · by_contra! hle
    have hge_val : predationAlleeFertility 8 1 2 ≤ predationAlleeFertility 8 1 xhatM :=
      hH1.strictAntiOn_Ici.antitoneOn hxhat_ge (by norm_num) hle
    rw [hf_xhat, predationAlleeFertility_apply] at hge_val
    norm_num at hge_val
  · by_contra! hge
    have hle_val : predationAlleeFertility 8 1 xhatM ≤ predationAlleeFertility 8 1 (5 / 2) :=
      hH1.strictAntiOn_Ici.antitoneOn (by norm_num) hxhat_ge hge
    rw [hf_xhat, predationAlleeFertility_apply] at hle_val
    norm_num at hle_val

/-- Joint intended-domain witness: the second saturating-predator benchmark
`f_M(z) = 8 z / (1 + z)²`, `f_N(z) = 9 / (1 + (6 / 5) z)`, `s_M = 3 / 5`, `s_N = 7 / 25`,
`p = 9 / 10`, `q = 9 / 20` simultaneously satisfies `IsMigrantAlleeFertility`,
`IsDecreasingFertility`, `phiThreshold = 38 / 63`, `nonMigrantCarryingCapacity = 19 / 15`,
`IsSubthresholdUniqueness`, `q x̂_M < x̃_N`, and `p x̃_N < x̂_M`. -/
theorem example2_satisfies_all_main_theorem_hypotheses :
    IsMigrantAlleeFertility (predationAlleeFertility 8 1) (3 / 5) 1 ∧
      IsDecreasingFertility (bevertonHoltFertility 9 (6 / 5)) (7 / 25) ∧
      phiThreshold (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) = 38 / 63 ∧
      nonMigrantCarryingCapacity (bevertonHoltFertility 9 (6 / 5)) (7 / 25) = 19 / 15 ∧
      IsSubthresholdUniqueness (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) (9 / 10) (9 / 20) 1 ∧
      9 / 20 * migrantCarryingCapacity (predationAlleeFertility 8 1) (3 / 5) 1 <
        nonMigrantCarryingCapacity (bevertonHoltFertility 9 (6 / 5)) (7 / 25) ∧
      9 / 10 * nonMigrantCarryingCapacity (bevertonHoltFertility 9 (6 / 5)) (7 / 25) <
        migrantCarryingCapacity (predationAlleeFertility 8 1) (3 / 5) 1 := by
  have hH1 : IsMigrantAlleeFertility (predationAlleeFertility 8 1) (3 / 5) 1 :=
    isMigrantAlleeFertility_predationAlleeFertility zero_lt_one
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hH2 : IsDecreasingFertility (bevertonHoltFertility 9 (6 / 5)) (7 / 25) :=
    isDecreasingFertility_bevertonHoltFertility (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hxN : nonMigrantCarryingCapacity (bevertonHoltFertility 9 (6 / 5)) (7 / 25) = 19 / 15 := by
    rw [nonMigrantCarryingCapacity_bevertonHoltFertility (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hphi : phiThreshold (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
      (3 / 5) (7 / 25) = 38 / 63 := by
    rw [phiThreshold_def, predationAlleeFertility_apply, bevertonHoltFertility_apply]
    norm_num
  have hH3 : IsSubthresholdUniqueness (predationAlleeFertility 8 1)
      (bevertonHoltFertility 9 (6 / 5)) (3 / 5) (7 / 25) (9 / 10) (9 / 20) 1 :=
    isSubthresholdUniqueness_predation_bevertonHolt hH1 hH2 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by rw [hxN]; norm_num) (by norm_num) (by norm_num)
      example2_c1_pos
  obtain ⟨hxhat_gt, hxhat_lt⟩ := example2_migrantCarryingCapacity_mem_Ioo
  refine ⟨hH1, hH2, hphi, hxN, hH3, ?_, ?_⟩
  · rw [hxN]; linarith
  · rw [hxN]; linarith

/-- For every `φ ∈ [0, 38 / 63)` in the second benchmark regime, `R₀(0, φ) > 1`, the equation
`Q_φ(x) = 1` admits a unique positive solution, and the curves `F_φ^M` and `F_φ^N` intersect at a
unique nonnegative point. -/
theorem example2_unique_pos_root_of_lt_phiThreshold {φ : ℝ} (hφ : φ ∈ Set.Ico 0 (38 / 63)) :
    1 < r0 (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) (9 / 10) (9 / 20) 0 φ ∧
      (∃! x, 0 < x ∧ qPhi (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) (9 / 10) (9 / 20) φ x = 1) ∧
      (∃! x, 0 ≤ x ∧ fPhiM (predationAlleeFertility 8 1) (3 / 5) (7 / 25) (9 / 10) φ x =
        fPhiN (bevertonHoltFertility 9 (6 / 5)) (3 / 5) (7 / 25) (9 / 20) φ x) := by
  obtain ⟨hH1, hH2, hphi, _, hH3, _, _⟩ := example2_satisfies_all_main_theorem_hypotheses
  exact unique_pos_root_of_lt_phiThreshold_predation_bevertonHolt hH1 hH2 hH3 (by norm_num)
    example2_c1_pos (by rwa [hphi])

/-- For every `φ ∈ (38 / 63, 1]` in the second benchmark regime, `R₀(0, φ) < 1`, the equation
`Q_φ(x) = 1` admits exactly two positive solutions separated by `1 / d₁(φ)`, and the curves
`F_φ^M` and `F_φ^N` intersect at those exact two points on `[0, ∞)`. -/
theorem example2_two_pos_roots_of_phiThreshold_lt {φ : ℝ} (hφ : φ ∈ Set.Ioc (38 / 63) 1) :
    r0 (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
        (3 / 5) (7 / 25) (9 / 10) (9 / 20) 0 φ < 1 ∧
      ∃ r₁ r₂, 0 < r₁ ∧ r₁ < 1 / d1 (3 / 5) (7 / 25) (9 / 10) φ ∧
        1 / d1 (3 / 5) (7 / 25) (9 / 10) φ < r₂ ∧
        {x : ℝ | 0 < x ∧ qPhi (predationAlleeFertility 8 1) (bevertonHoltFertility 9 (6 / 5))
          (3 / 5) (7 / 25) (9 / 10) (9 / 20) φ x = 1} = {r₁, r₂} ∧
        {x : ℝ | 0 ≤ x ∧ fPhiM (predationAlleeFertility 8 1) (3 / 5) (7 / 25) (9 / 10) φ x =
          fPhiN (bevertonHoltFertility 9 (6 / 5)) (3 / 5) (7 / 25) (9 / 20) φ x} = {r₁, r₂} := by
  obtain ⟨hH1, hH2, hphi, _, hH3, _, _⟩ := example2_satisfies_all_main_theorem_hypotheses
  exact two_pos_roots_of_phiThreshold_lt_predation_bevertonHolt hH1 hH2 hH3 (by norm_num)
    example2_c1_pos (by rwa [hphi])

/-! ### 5. Smooth Fertility Counterexamples Without Eventual Subcriticality -/

/-- Without eventual subcriticality (`∃ z > 0, s_N f_N(z) < 1`), a smooth strictly decreasing
fertility function `f_N : [0, ∞) → (0, ∞)` with `(z f_N(z))' > 0` and `1 < s_N f_N(0)` need not
admit any carrying-capacity solution `s_N f_N(z) = 1`. -/
theorem exists_decreasing_without_subcritical_no_carryingCapacity :
    ∃ (fN : ℝ → ℝ) (sN : ℝ),
      sN ∈ Set.Ioc 0 1 ∧
      (∀ z ≥ 0, 0 < fN z) ∧
      (∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fN z) ∧
      (∀ z ≥ 0, deriv fN z < 0) ∧
      (∀ z ≥ 0, 0 < deriv (fun w ↦ w * fN w) z) ∧
      1 < sN * fN 0 ∧
      ¬ ∃ z ≥ 0, sN * fN z = 1 := by
  refine ⟨fun z ↦ 2 + bevertonHoltFertility 1 1 z, 1, ⟨zero_lt_one, le_rfl⟩, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro z hz
    dsimp only
    rw [bevertonHoltFertility_apply]
    have hpos : 0 < 1 / (1 + 1 * z) := div_pos zero_lt_one (by linarith)
    linarith
  · intro z hz
    rw [bevertonHoltFertility_def]
    exact contDiffAt_const.add
      (contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
        (by linarith))
  · intro z hz
    have hder : HasDerivAt (fun w ↦ 2 + bevertonHoltFertility 1 1 w)
        (-1 * 1 / (1 + 1 * z) ^ 2) z := by
      simpa using (hasDerivAt_bevertonHoltFertility (a := 1) (k := 1) (z := z)
        (by linarith)).const_add 2
    rw [hder.deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (by linarith) 2)
  · intro z hz
    have h1 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
    have h2 := hasDerivAt_mul_bevertonHoltFertility (a := 1) (k := 1) (z := z) (by linarith)
    have hsum : HasDerivAt (fun w ↦ w * (2 + bevertonHoltFertility 1 1 w))
        (2 + 1 / (1 + 1 * z) ^ 2) z :=
      (h1.add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp only [Pi.add_apply]; ring)
    rw [hsum.deriv]
    have hpos : 0 < 1 / (1 + 1 * z) ^ 2 := div_pos zero_lt_one (pow_pos (by linarith) 2)
    linarith
  · dsimp only; rw [bevertonHoltFertility_apply]; norm_num
  · rintro ⟨z, hz, hroot⟩
    dsimp only at hroot
    rw [bevertonHoltFertility_apply, one_mul] at hroot
    have hpos : 0 < 1 / (1 + 1 * z) := div_pos zero_lt_one (by linarith)
    linarith

private lemma hasDerivAt_asymptoticAllee {z : ℝ} (h1z : 1 + z ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ (2 * w ^ 2 + 5 * w) / (1 + w) ^ 2) ((5 - z) / (1 + z) ^ 3) z := by
  have hnum : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 2 + 5 * w) (4 * z + 5) z := by
    have hsq : HasDerivAt (fun w : ℝ ↦ 2 * w ^ 2) (2 * (2 * z)) z :=
      (((hasDerivAt_id z).fun_pow 2).const_mul 2).congr_deriv (by dsimp only [id]; ring)
    have hlin : HasDerivAt (fun w : ℝ ↦ 5 * w) 5 z := by simpa using (hasDerivAt_id z).const_mul 5
    exact (hsq.add hlin).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ 2) (2 * (1 + z)) z :=
    (((hasDerivAt_id z).const_add 1).fun_pow 2).congr_deriv (by dsimp only [id]; ring)
  refine (hnum.div hden (pow_ne_zero 2 h1z)).congr_deriv ?_
  field_simp [h1z]; ring

private lemma hasDerivAt_mul_asymptoticAllee {z : ℝ} (h1z : 1 + z ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ w * ((2 * w ^ 2 + 5 * w) / (1 + w) ^ 2))
      ((2 * z ^ 3 + 6 * z ^ 2 + 10 * z) / (1 + z) ^ 3) z := by
  have hdiff := (hasDerivAt_id z).mul (hasDerivAt_asymptoticAllee h1z)
  refine (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [id]; field_simp [h1z]; ring

/-- Without eventual subcriticality (`∃ z > C₀, s_M f_M(z) < 1`), a smooth unimodal Allee
fertility function `f_M : [0, ∞) → [0, ∞)` satisfying all local unimodality, Allee-threshold, peak
supercriticality, and `(z f_M(z))' > 0` conditions need not admit any carrying-capacity root
`z > C₀` of `s_M f_M(z) = 1` (admitting only a single nonnegative root rather than two). -/
theorem exists_allee_without_subcritical_no_carryingCapacity :
    ∃ (fM : ℝ → ℝ) (sM C₀ : ℝ),
      sM ∈ Set.Ioc 0 1 ∧
      0 < C₀ ∧
      (∀ z ≥ 0, 0 ≤ fM z) ∧
      (∀ z ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) fM z) ∧
      (∀ z > 0, deriv fM z = 0 ↔ z = C₀) ∧
      (∀ z ∈ Set.Ioo 0 C₀, 0 < deriv fM z) ∧
      (∀ z > C₀, deriv fM z < 0) ∧
      (∃ A > 0, (∀ z ∈ Set.Ico 0 A, fM z < 1) ∧ ∃ z > A, 1 < fM z) ∧
      1 < sM * fM C₀ ∧
      (∀ z > 0, 0 < deriv (fun w ↦ w * fM w) z) ∧
      (¬ ∃ z > C₀, sM * fM z = 1) ∧
      ∃! z, 0 ≤ z ∧ sM * fM z = 1 := by
  set fM : ℝ → ℝ := fun z ↦ (2 * z ^ 2 + 5 * z) / (1 + z) ^ 2
  refine ⟨fM, 1, 5, ⟨zero_lt_one, le_rfl⟩, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change 0 ≤ (2 * z ^ 2 + 5 * z) / (1 + z) ^ 2
    positivity
  · intro z hz
    exact ((contDiffAt_const.mul (contDiffAt_id.pow 2)).add
      (contDiffAt_const.mul contDiffAt_id)).div
      ((contDiffAt_const.add contDiffAt_id).pow 2) (pow_ne_zero 2 (by linarith))
  · intro z hz
    rw [(hasDerivAt_asymptoticAllee (by linarith)).deriv, div_eq_zero_iff]
    have hden : (1 + z) ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
    simp only [hden, or_false]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · intro z hz
    rw [(hasDerivAt_asymptoticAllee (by linarith [hz.1])).deriv]
    exact div_pos (by linarith [hz.2]) (pow_pos (by linarith [hz.1]) 3)
  · intro z hz
    rw [(hasDerivAt_asymptoticAllee (by linarith)).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (by linarith) 3)
  · refine ⟨1 / 6, by norm_num, fun z hz ↦ ?_, ⟨5, by norm_num, ?_⟩⟩
    · change (2 * z ^ 2 + 5 * z) / (1 + z) ^ 2 < 1
      rw [div_lt_one (pow_pos (by linarith [hz.1]) 2)]
      nlinarith [hz.1, hz.2]
    · change 1 < (2 * (5 : ℝ) ^ 2 + 5 * 5) / (1 + 5) ^ 2
      norm_num
  · change 1 < 1 * ((2 * (5 : ℝ) ^ 2 + 5 * 5) / (1 + 5) ^ 2)
    norm_num
  · intro z hz
    rw [(hasDerivAt_mul_asymptoticAllee (by linarith)).deriv]
    positivity
  · rintro ⟨z, hz, hroot⟩
    change 1 * ((2 * z ^ 2 + 5 * z) / (1 + z) ^ 2) = 1 at hroot
    rw [one_mul, div_eq_one_iff_eq (pow_ne_zero 2 (by linarith))] at hroot
    nlinarith
  · have hcont : ContinuousOn fM (Set.Icc 0 5) := fun z hz ↦
      (hasDerivAt_asymptoticAllee (by linarith [hz.1])).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn fM (Set.Icc 0 5) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 5) hcont ?_
      rw [interior_Icc]
      intro z hz
      rw [(hasDerivAt_asymptoticAllee (by linarith [hz.1])).deriv]
      exact div_pos (by linarith [hz.2]) (pow_pos (by linarith [hz.1]) 3)
    obtain ⟨z₀, hz₀Icc, hz₀1⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5) hcont
      ⟨by change (2 * (0 : ℝ) ^ 2 + 5 * 0) / (1 + 0) ^ 2 ≤ 1; norm_num,
       by change 1 ≤ (2 * (5 : ℝ) ^ 2 + 5 * 5) / (1 + 5) ^ 2; norm_num⟩
    refine ⟨z₀, ⟨hz₀Icc.1, by simp [hz₀1]⟩, ?_⟩
    rintro y ⟨hy0, hy1⟩
    rw [one_mul] at hy1
    have hy_le : y ≤ 5 := by
      by_contra! hgt
      change (2 * y ^ 2 + 5 * y) / (1 + y) ^ 2 = 1 at hy1
      rw [div_eq_one_iff_eq (pow_ne_zero 2 (by linarith))] at hy1
      nlinarith
    exact hmono.injOn ⟨hy0, hy_le⟩ hz₀Icc (hy1.trans hz₀1.symm)

end Papers.arxiv_2203_00321
