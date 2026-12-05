module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12023.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Parameter Settings, Regime Incompatibility, and Sharpness Counterexamples

Analysis of the asymptotic parameter conditions for Csetnek–Karapetyants (`arXiv:2207.12023`):
regularity and calculus formulas for the polynomial time-scaling schedule `t ↦ b₀ * t ^ n` and
polynomial Tikhonov schedule `t ↦ eps₀ / t ^ d` on `[t₀, ∞)`, mutual incompatibility between the
fast-rate integrability hypothesis `condIntT` and the strong-convergence hypotheses `condA2` and
`condA2_2`, joint verification of the fast-convergence and strong-convergence parameter hypotheses
for polynomial schedules (both for `α > 3` and for `α = 3`), and concrete counterexamples
recording boundary and threshold discrepancies in the informal summary conditions.

## Main declarations

* `Papers.arxiv_2207_12023.polyScale_pos`, `monotoneOn_polyScale`,
  `differentiableWithinAt_polyScale`, `derivWithin_polyScale`: positivity, monotonicity, and
  within-interval derivative formulas for `t ↦ b₀ * t ^ n` on `[t₀, ∞)`.
* `Papers.arxiv_2207_12023.polyTikhonov_pos`, `antitoneOn_polyTikhonov`,
  `differentiableWithinAt_polyTikhonov`, `derivWithin_polyTikhonov`,
  `tendsto_polyTikhonov_atTop`, `condA0_polyTikhonov_of_bdd`: positivity, antitonicity,
  within-interval derivative, vanishing limit, and `condA0` verification for `t ↦ eps₀ / t ^ d`.
* `Papers.arxiv_2207_12023.not_condIntT_and_condA2`,
  `Papers.arxiv_2207_12023.not_condIntT_and_condA2_2`: mutual incompatibility of fast-rate
  and strong-convergence Tikhonov regimes.
* `Papers.arxiv_2207_12023.polynomial_fastRates_explicit_t0`,
  `Papers.arxiv_2207_12023.polynomial_fastRates_exists_t0`: polynomial parameter regimes
  satisfying `condA9`, `condIntT`, `condTbt`, and `condA6`.
* `Papers.arxiv_2207_12023.polynomial_strongConv_exists_t0`,
  `Papers.arxiv_2207_12023.polynomial_strongConv_alpha_eq_three_exists_t0`: polynomial
  parameter regimes satisfying the strong-convergence hypotheses for `α > 3` and `α = 3`.
* `Papers.arxiv_2207_12023.counterexample_sec51_small_t0`,
  `counterexample_sec51_boundary_t0`, `counterexample_sec52_d_eq_one`,
  `counterexample_sec52_d_eq_two_small_eps`, `counterexample_sec52_n_eq_zero_small_b`,
  `counterexample_sec52_n_eq_zero_b_le_one`, `counterexample_sec53_d_eq_one`,
  `counterexample_sec53_b_eq_one`: concrete sharpness counterexamples to the informal summary
  bounds.

## Source correspondence

* `...tex` (`arXiv:2207.12023`):
  * Section 4, Remark 2 (lines 950–954): `not_condIntT_and_condA2`, `not_condIntT_and_condA2_2`.
  * Section 5 intro (line 1123): polynomial parameter calculus lemmas.
  * Section 5.1 (lines 1125–1180): `polynomial_fastRates_explicit_t0`,
    `polynomial_fastRates_exists_t0`, `counterexample_sec51_small_t0`,
    `counterexample_sec51_boundary_t0`.
  * Section 5.2 (lines 1182–1263): `polynomial_strongConv_exists_t0`,
    `counterexample_sec52_d_eq_one`, `counterexample_sec52_d_eq_two_small_eps`,
    `counterexample_sec52_n_eq_zero_small_b`, `counterexample_sec52_n_eq_zero_b_le_one`.
  * Section 5.3 (lines 1275–1340): `polynomial_strongConv_alpha_eq_three_exists_t0`,
    `counterexample_sec53_d_eq_one`, `counterexample_sec53_b_eq_one`.

## Formalization Notes

* Section 5.1 (lines 1173–1178): the summary omits `t₀ ≥ 1` (needed when using `d ≥ β ε / 2` to
  deduce `condA9` at `a = 1`), uses a non-strict inequality in the `t₀` threshold for `condA6`
  (leaving no positive margin `δ > 0` at equality), and writes `1 / b ^ (1 / n)` (ill-defined at
  `n = 0`). Formalization notes and counterexamples: `counterexample_sec51_small_t0`,
  `counterexample_sec51_boundary_t0`, `polynomial_fastRates_explicit_t0`, and
  `polynomial_fastRates_exists_t0`.
* Section 5.2 (lines 1252–1262): the summary allows `d = 1` with `β > 0` (violating `condA5` for
  every `t₀ > 0`), omits the compatibility bound `2 α (α - 3) + 6 α β ≤ 9 ε` at `d = 2` (needed
  for `condA2` since `t ^ 2 ε(t)` is constant), and omits the `n = 0` bounds on `b` (`b ≥ 1 / 2`
  and `b > 1` when `β > 0`). Formalization notes and counterexamples:
  `counterexample_sec52_d_eq_one`, `counterexample_sec52_d_eq_two_small_eps`,
  `counterexample_sec52_n_eq_zero_small_b`, `counterexample_sec52_n_eq_zero_b_le_one`, and
  `polynomial_strongConv_exists_t0`.
* Section 5.3 (lines 1329–1339): the summary allows `d = 1` with `β > 0` (violating `condA5_5`
  for every `t₀ > 0`) and allows `b = 1` when `β > 0` (violating `condA3_3` for every `t₀ > 0`
  and constant bounded `λ`). Formalization notes and counterexamples:
  `counterexample_sec53_d_eq_one`, `counterexample_sec53_b_eq_one`, and
  `polynomial_strongConv_alpha_eq_three_exists_t0`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2207_12023

section PolynomialCalculus

/-- Positivity of the polynomial time-scaling function `t ↦ b₀ * t ^ n` on `[t₀, ∞)` when
`b₀ > 0` and `t₀ > 0`. -/
theorem polyScale_pos {b₀ n t₀ t : ℝ} (hb₀ : 0 < b₀) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 < b₀ * t ^ n :=
  mul_pos hb₀ (Real.rpow_pos_of_pos (ht₀.trans_le ht) n)

/-- Nonnegativity of `t ↦ b₀ * t ^ n` on `[t₀, ∞)` when `b₀ ≥ 0` and `t₀ ≥ 0`. -/
theorem polyScale_nonneg {b₀ n t₀ t : ℝ} (hb₀ : 0 ≤ b₀) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    0 ≤ b₀ * t ^ n :=
  mul_nonneg hb₀ (Real.rpow_nonneg (ht₀.trans ht) n)

/-- Monotonicity of `t ↦ b₀ * t ^ n` on `[t₀, ∞)` for `b₀ ≥ 0`, `n ≥ 0`, and `t₀ ≥ 0`. -/
theorem monotoneOn_polyScale {b₀ n t₀ : ℝ} (hb₀ : 0 ≤ b₀) (hn : 0 ≤ n) (ht₀ : 0 ≤ t₀) :
    MonotoneOn (fun t : ℝ ↦ b₀ * t ^ n) (Ici t₀) :=
  fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ht₀.trans hx) hxy hn) hb₀

/-- Within-interval derivative of `t ↦ b₀ * t ^ n` on `[t₀, ∞)` for `t₀ > 0`. -/
theorem hasDerivWithinAt_polyScale (b₀ n : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ b₀ * s ^ n) (b₀ * n * t ^ (n - 1)) (Ici t₀) t := by
  have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
  have hd := ((Real.hasDerivAt_rpow_const (p := n) (Or.inl ht_ne)).const_mul b₀).hasDerivWithinAt
    (s := Ici t₀)
  rwa [← mul_assoc] at hd

/-- Within-interval differentiability of `t ↦ b₀ * t ^ n` on `[t₀, ∞)` for `t₀ > 0`. -/
theorem differentiableWithinAt_polyScale (b₀ n : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    DifferentiableWithinAt ℝ (fun s : ℝ ↦ b₀ * s ^ n) (Ici t₀) t :=
  (hasDerivWithinAt_polyScale b₀ n ht₀ ht).differentiableWithinAt

/-- Formula for `derivWithin (fun s ↦ b₀ * s ^ n) (Ici t₀) t` when `0 < t₀ ≤ t`. -/
theorem derivWithin_polyScale (b₀ n : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ b₀ * s ^ n) (Ici t₀) t = b₀ * n * t ^ (n - 1) :=
  (hasDerivWithinAt_polyScale b₀ n ht₀ ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- Positivity of the polynomial Tikhonov weight `t ↦ eps₀ / t ^ d` on `[t₀, ∞)` when
`eps₀ > 0` and `t₀ > 0`. -/
theorem polyTikhonov_pos {eps₀ d t₀ t : ℝ} (heps₀ : 0 < eps₀) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    0 < eps₀ / t ^ d :=
  div_pos heps₀ (Real.rpow_pos_of_pos (ht₀.trans_le ht) d)

/-- Antitonicity of `t ↦ eps₀ / t ^ d` on `[t₀, ∞)` for `eps₀ ≥ 0`, `d ≥ 0`, and `t₀ > 0`. -/
theorem antitoneOn_polyTikhonov {eps₀ d t₀ : ℝ} (heps₀ : 0 ≤ eps₀) (hd : 0 ≤ d) (ht₀ : 0 < t₀) :
    AntitoneOn (fun t : ℝ ↦ eps₀ / t ^ d) (Ici t₀) :=
  fun _ hx _ _ hxy ↦
    div_le_div_of_nonneg_left heps₀ (Real.rpow_pos_of_pos (ht₀.trans_le hx) d)
      (Real.rpow_le_rpow (ht₀.le.trans hx) hxy hd)

/-- Within-interval derivative of `t ↦ eps₀ / t ^ d` on `[t₀, ∞)` for `t₀ > 0`. -/
theorem hasDerivWithinAt_polyTikhonov (eps₀ d : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ eps₀ / s ^ d) (-d * eps₀ / t ^ (d + 1)) (Ici t₀) t := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have h0 : HasDerivAt (fun s : ℝ ↦ eps₀ * s ^ (-d)) (eps₀ * (-d * t ^ (-d - 1))) t :=
    (Real.hasDerivAt_rpow_const (p := -d) (Or.inl ht_pos.ne')).const_mul eps₀
  have heq : (fun s : ℝ ↦ eps₀ * s ^ (-d)) =ᶠ[𝓝 t] (fun s : ℝ ↦ eps₀ / s ^ d) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [Real.rpow_neg hs.le, div_eq_mul_inv]
  have hval : eps₀ * (-d * t ^ (-d - 1)) = -d * eps₀ / t ^ (d + 1) := by
    have hexp : -d - 1 = -(d + 1) := by ring
    rw [hexp, Real.rpow_neg ht_pos.le, div_eq_mul_inv]
    ring
  rw [← hval]
  exact (h0.congr_of_eventuallyEq heq.symm).hasDerivWithinAt

/-- Within-interval differentiability of `t ↦ eps₀ / t ^ d` on `[t₀, ∞)` for `t₀ > 0`. -/
theorem differentiableWithinAt_polyTikhonov (eps₀ d : ℝ) {t₀ t : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    DifferentiableWithinAt ℝ (fun s : ℝ ↦ eps₀ / s ^ d) (Ici t₀) t :=
  (hasDerivWithinAt_polyTikhonov eps₀ d ht₀ ht).differentiableWithinAt

/-- Formula for `derivWithin (fun s ↦ eps₀ / s ^ d) (Ici t₀) t` when `0 < t₀ ≤ t`. -/
theorem derivWithin_polyTikhonov (eps₀ d : ℝ) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    derivWithin (fun s : ℝ ↦ eps₀ / s ^ d) (Ici t₀) t = -d * eps₀ / t ^ (d + 1) :=
  (hasDerivWithinAt_polyTikhonov eps₀ d ht₀ ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- For `d > 0`, the polynomial Tikhonov weight `t ↦ eps₀ / t ^ d` converges to `0` at `+∞`. -/
theorem tendsto_polyTikhonov_atTop (eps₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ eps₀ / t ^ d) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ eps₀ * t ^ (-d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hd).const_mul eps₀
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.rpow_neg ht.le, div_eq_mul_inv]

/-- If `lam` is bounded in absolute value on `[t₀, ∞)` and `d > 0`, then `condA0` holds for
`lam` and `t ↦ eps₀ / t ^ d`. -/
theorem condA0_polyTikhonov_of_bdd {lam : ℝ → ℝ} {t₀ M : ℝ} (eps₀ : ℝ) {d : ℝ}
    (hbdd : ∀ t ≥ t₀, |lam t| ≤ M) (hd : 0 < d) :
    condA0 lam (fun t ↦ eps₀ / t ^ d) := by
  rw [condA0_iff]
  have hM : 0 ≤ |M| := abs_nonneg M
  have hlim : Tendsto (fun t : ℝ ↦ |M| * (|eps₀| / t ^ d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_polyTikhonov_atTop |eps₀| hd).const_mul |M|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
  have ht₀' : t₀ ≤ t := (le_max_left t₀ 1).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right t₀ 1).trans ht)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht_pos d)]
  exact mul_le_mul_of_nonneg_right ((hbdd t ht₀').trans (le_abs_self M))
    (div_nonneg (abs_nonneg eps₀) (Real.rpow_nonneg ht_pos.le d))

end PolynomialCalculus

section RegimeIncompatibility

/-- For `t₀ > 0`, `α > 3`, and `β ≥ 0`, no function `eps : ℝ → ℝ` can simultaneously satisfy the
fast-rate integrability condition `condIntT t₀ eps` and the strong-convergence inequality
`condA2 t₀ α β eps`. -/
theorem not_condIntT_and_condA2 {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β)
    (eps : ℝ → ℝ) :
    ¬ (condIntT t₀ eps ∧ condA2 t₀ α β eps) := by
  rintro ⟨hint, hA2⟩
  rw [condIntT_iff] at hint
  rw [condA2_iff] at hA2
  let c : ℝ := 2 * α * (α - 3) + 6 * α * β
  have hc : 0 < c := by
    dsimp only [c]
    nlinarith
  have hint_Ioi : IntegrableOn (fun t ↦ t * eps t) (Ioi t₀) :=
    hint.mono_set Ioi_subset_Ici_self
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (c / 9) * t ^ (-1 : ℝ))
      (volume.restrict (Ioi t₀)) := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      (fun t ht ↦ Or.inl (ht₀.trans ht).ne'))
  have hdom : IntegrableOn (fun t : ℝ ↦ (c / 9) * t ^ (-1 : ℝ)) (Ioi t₀) := by
    refine hint_Ioi.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht_pos : 0 < t := ht₀.trans ht
    have h1 : c ≤ 9 * t ^ 2 * eps t := by
      have := hA2 t ht.le
      dsimp only [c]
      linarith
    have h2 : (c / 9) * t ^ (-1 : ℝ) ≤ t * eps t := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      linarith
    have hnn : 0 ≤ (c / 9) * t ^ (-1 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le (-1))
    rw [Real.norm_of_nonneg hnn]
    exact h2
  have hc9 : c / 9 ≠ 0 := by positivity
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi t₀) := by
    refine IntegrableOn.congr_fun (hdom.const_mul (c / 9)⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ hc9, one_mul]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1)) hrpow

/-- For `t₀ > 0`, no function `eps : ℝ → ℝ` can simultaneously satisfy `condIntT t₀ eps` and
`condA2_2 eps`. -/
theorem not_condIntT_and_condA2_2 {t₀ : ℝ} (ht₀ : 0 < t₀) (eps : ℝ → ℝ) :
    ¬ (condIntT t₀ eps ∧ condA2_2 eps) := by
  rintro ⟨hint, hA2_2⟩
  rw [condIntT_iff] at hint
  rw [condA2_2_iff, tendsto_atTop] at hA2_2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hA2_2 1)
  let T : ℝ := max t₀ T₁
  have hT_pos : 0 < T := ht₀.trans_le (le_max_left t₀ T₁)
  have hint_Ioi : IntegrableOn (fun t ↦ t * eps t) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ici (le_max_left t₀ T₁))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-1 : ℝ)) (volume.restrict (Ioi T)) :=
    (ContinuousOn.rpow_const continuousOn_id
      (fun t ht ↦ Or.inl (hT_pos.trans ht).ne')).aestronglyMeasurable measurableSet_Ioi
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi T) := by
    refine hint_Ioi.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht_pos : 0 < t := hT_pos.trans ht
    have h1 : 1 ≤ t ^ 2 * eps t := hT₁ t ((le_max_right t₀ T₁).trans ht.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-1)), Real.rpow_neg_one,
      inv_eq_one_div, div_le_iff₀ ht_pos]
    nlinarith
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1)) hrpow

end RegimeIncompatibility

section PolynomialHelpers

private lemma polyScale_combo_eq {b₀ n t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (c : ℝ) :
    c * t * (b₀ * t ^ n) - t ^ 2 * derivWithin (fun s ↦ b₀ * s ^ n) (Ici t₀) t =
      (c - n) * b₀ * t ^ (n + 1) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [derivWithin_polyScale b₀ n ht₀ ht]
  have h1 : c * t * (b₀ * t ^ n) = c * b₀ * t ^ (n + 1) := by
    rw [Real.rpow_add_one ht_pos.ne' n]
    ring
  have h2 : t ^ 2 * (b₀ * n * t ^ (n - 1)) = n * b₀ * t ^ (n + 1) := by
    have ha : t ^ n = t ^ (n - 1) * t := by
      simpa only [sub_add_cancel] using Real.rpow_add_one ht_pos.ne' (n - 1)
    rw [Real.rpow_add_one ht_pos.ne' n, ha]
    ring
  rw [h1, h2]
  ring

private lemma condA6_polyScale_of_lt {t₀ α β n b₀ : ℝ}
    (hα : 3 < α) (hβ : 0 ≤ β) (hn0 : 0 ≤ n) (hb₀ : 0 < b₀) (ht₀_pos : 0 < t₀)
    (hstrict : β * (α - 2) < (α - 3 - n) * b₀ * t₀ ^ (n + 1)) :
    condA6 t₀ α β (fun t ↦ b₀ * t ^ n) := by
  rw [condA6_iff]
  let B₀ : ℝ := b₀ * t₀ ^ (n + 1)
  have hB₀ : 0 < B₀ := mul_pos hb₀ (Real.rpow_pos_of_pos ht₀_pos (n + 1))
  let δ : ℝ := ((α - 3 - n) * B₀ - β * (α - 2)) / (2 * B₀)
  have hδ_pos : 0 < δ := div_pos (by dsimp only [B₀]; linarith) (by positivity)
  have hδ_lt : δ < α - 3 := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hβ (by linarith : 0 ≤ α - 2)]
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀_pos.trans_le ht
  have hcomb := polyScale_combo_eq (b₀ := b₀) (n := n) ht₀_pos ht (α - 3)
  have hbt : δ * t * (b₀ * t ^ n) = δ * (b₀ * t ^ (n + 1)) := by
    rw [Real.rpow_add_one ht_pos.ne' n]
    ring
  rw [hbt]
  have hsub : 0 < α - 3 - n - δ := by
    have : 2 * B₀ * (α - 3 - n - δ) = (α - 3 - n) * B₀ + β * (α - 2) := by
      dsimp only [δ]
      field_simp
      ring
    nlinarith [mul_nonneg hβ (by linarith : 0 ≤ α - 2)]
  have hB_le : B₀ ≤ b₀ * t ^ (n + 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀_pos.le ht (by linarith)) hb₀.le
  have hbase : β * (α - 2) ≤ (α - 3 - n - δ) * B₀ := by
    have : 2 * ((α - 3 - n - δ) * B₀ - β * (α - 2)) = (α - 3 - n) * B₀ - β * (α - 2) := by
      dsimp only [δ]
      field_simp
      ring
    dsimp only [B₀] at this ⊢
    linarith
  linarith [mul_le_mul_of_nonneg_left hB_le hsub.le]

private lemma condA9_polyTikhonov_of_le {t₀ β a eps₀ d : ℝ} (ht₀ : 0 < t₀)
    (hle : ∀ t ≥ t₀, a * β * eps₀ ^ 2 ≤ 2 * d * eps₀ * t ^ (d - 1)) :
    condA9 t₀ β a (fun t ↦ eps₀ / t ^ d) := by
  rw [condA9_iff]
  intro t ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  rw [derivWithin_polyTikhonov eps₀ d ht₀ ht]
  have hdp1 : 0 < t ^ (d + 1) := Real.rpow_pos_of_pos ht_pos (d + 1)
  have hd_pos : 0 < t ^ d := Real.rpow_pos_of_pos ht_pos d
  have hsq : (t ^ d) ^ 2 = t ^ (d - 1) * t ^ (d + 1) := by
    rw [sq, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    ring_nf
  have hdiv : a * β * (eps₀ / t ^ d) ^ 2 ≤ 2 * d * eps₀ / t ^ (d + 1) := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hd_pos) hdp1, hsq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle t ht) hdp1.le
  have hlhs : 2 * (-d * eps₀ / t ^ (d + 1)) = -(2 * d * eps₀ / t ^ (d + 1)) := by ring
  linarith

private lemma condIntT_polyTikhonov {t₀ d : ℝ} (eps₀ : ℝ) (ht₀ : 0 < t₀) (hd : 2 < d) :
    condIntT t₀ (fun t ↦ eps₀ / t ^ d) := by
  rw [condIntT_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  have hint : IntegrableOn (fun t : ℝ ↦ eps₀ * t ^ (1 - d)) (Ioi t₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - d < -1) ht₀).const_mul eps₀
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have ht_pos : 0 < t := ht₀.trans ht
  rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_one, Real.rpow_neg ht_pos.le,
    div_eq_mul_inv]
  ring

private lemma condIntT0_poly_of_one_le {t₀ b₀ n eps₀ d : ℝ} (ht₀ : 0 < t₀) (hn0 : 0 ≤ n)
    (hd1 : 1 ≤ d) :
    condIntT0 t₀ (fun t ↦ b₀ * t ^ n) (fun t ↦ eps₀ / t ^ d) := by
  rw [condIntT0_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  have hint : IntegrableOn (fun t : ℝ ↦ (eps₀ / b₀) * t ^ (-(d + n + 1))) (Ioi t₀) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(d + n + 1) < -1) ht₀).const_mul (eps₀ / b₀)
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have ht_pos : 0 < t := ht₀.trans ht
  have h1 : t * (b₀ * t ^ n) = b₀ * t ^ (n + 1) := by
    rw [Real.rpow_add_one ht_pos.ne' n]
    ring
  rw [h1, Real.rpow_neg ht_pos.le]
  have h2 : t ^ (d + n + 1) = t ^ d * t ^ (n + 1) := by
    rw [add_assoc, Real.rpow_add ht_pos]
  rw [h2]
  ring

private lemma tendsto_tikhonov_integral_ratio {t₀ β eps₀ d q : ℝ} (ht₀ : 1 ≤ t₀) (hβ : 0 ≤ β)
    (heps₀ : 0 < eps₀) (hd1 : 1 < d) (hdq : d < q) :
    Tendsto
      (fun t ↦ (β / (t ^ q * (eps₀ / t ^ d))) * ∫ s in t₀..t, s ^ q * (eps₀ / s ^ d) ^ 2)
      atTop (𝓝 0) := by
  let p : ℝ := q - d
  have hp : 0 < p := sub_pos.mpr hdq
  let δ : ℝ := min ((d - 1) / 2) (p / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_d : δ < d - 1 := (min_le_left _ _).trans_lt (by linarith)
  have hδ_p : δ < p := (min_le_right _ _).trans_lt (by linarith)
  have hpδ : 0 < p - δ := sub_pos.mpr hδ_p
  have hupper_lim : Tendsto (fun t : ℝ ↦ (β * eps₀ / (p - δ)) * t ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop hδ).const_mul (β * eps₀ / (p - δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht_pos : 0 < t := (zero_lt_one.trans_le ht₀).trans_le ht
    have hpre : 0 ≤ β / (t ^ q * (eps₀ / t ^ d)) :=
      div_nonneg hβ (mul_nonneg (Real.rpow_nonneg ht_pos.le q)
        (polyTikhonov_pos heps₀ (zero_lt_one.trans_le ht₀) ht).le)
    have hint_nn : 0 ≤ ∫ s in t₀..t, s ^ q * (eps₀ / s ^ d) ^ 2 :=
      intervalIntegral.integral_nonneg ht (fun s hs ↦
        mul_nonneg (Real.rpow_nonneg ((zero_lt_one.trans_le ht₀).trans_le hs.1).le q)
          (sq_nonneg _))
    exact mul_nonneg hpre hint_nn
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
    have ht_pos : 0 < t := ht₀_pos.trans_le ht
    have hcont_id : ContinuousOn (fun s : ℝ ↦ s) (Icc t₀ t) := continuousOn_id
    have hcont1 : ContinuousOn (fun s : ℝ ↦ s ^ q * (eps₀ / s ^ d) ^ 2) (uIcc t₀ t) := by
      have hc : ContinuousOn (fun s : ℝ ↦ s ^ q * (eps₀ / s ^ d) ^ 2) (Icc t₀ t) :=
        (hcont_id.rpow_const (fun s hs ↦ Or.inl (ht₀_pos.trans_le hs.1).ne')).mul
          ((continuousOn_const.div
            (hcont_id.rpow_const (fun s hs ↦ Or.inl (ht₀_pos.trans_le hs.1).ne'))
            (fun s hs ↦ (Real.rpow_pos_of_pos (ht₀_pos.trans_le hs.1) d).ne')).pow 2)
      rwa [uIcc_of_le ht]
    have hcont2 : ContinuousOn (fun s : ℝ ↦ eps₀ ^ 2 * s ^ (p - 1 - δ)) (uIcc t₀ t) := by
      have hc : ContinuousOn (fun s : ℝ ↦ eps₀ ^ 2 * s ^ (p - 1 - δ)) (Icc t₀ t) :=
        continuousOn_const.mul
          (hcont_id.rpow_const (fun s hs ↦ Or.inl (ht₀_pos.trans_le hs.1).ne'))
      rwa [uIcc_of_le ht]
    have hmono : ∀ s ∈ Icc t₀ t,
        s ^ q * (eps₀ / s ^ d) ^ 2 ≤ eps₀ ^ 2 * s ^ (p - 1 - δ) := by
      intro s hs
      have hs1 : 1 ≤ s := ht₀.trans hs.1
      have hs_pos : 0 < s := zero_lt_one.trans_le hs1
      have hrew : s ^ q * (eps₀ / s ^ d) ^ 2 = eps₀ ^ 2 * s ^ (p - d) := by
        have hsd : (s ^ d) ^ 2 = s ^ (2 * d) := by
          rw [sq, ← Real.rpow_add hs_pos]
          ring_nf
        have hqp : q - 2 * d = p - d := by
          dsimp only [p]
          ring
        rw [div_pow, hsd, mul_div_left_comm, ← Real.rpow_sub hs_pos, hqp]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) (sq_nonneg eps₀)
    have hint_le : (∫ s in t₀..t, s ^ q * (eps₀ / s ^ d) ^ 2) ≤
        eps₀ ^ 2 * ((t ^ (p - δ) - t₀ ^ (p - δ)) / (p - δ)) := by
      have hle1 := intervalIntegral.integral_mono_on ht (hcont1.intervalIntegrable (μ := volume))
        (hcont2.intervalIntegrable (μ := volume)) hmono
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < p - 1 - δ))] at hle1
      have hexp : p - 1 - δ + 1 = p - δ := by ring
      rwa [hexp] at hle1
    have hint_le2 : (∫ s in t₀..t, s ^ q * (eps₀ / s ^ d) ^ 2) ≤
        eps₀ ^ 2 * (t ^ (p - δ) / (p - δ)) := by
      refine hint_le.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg eps₀))
      rw [sub_div]
      linarith [div_pos (Real.rpow_pos_of_pos ht₀_pos (p - δ)) hpδ]
    have hpre_eq : β / (t ^ q * (eps₀ / t ^ d)) = (β / eps₀) * t ^ (-p) := by
      have hqd : t ^ q * (eps₀ / t ^ d) = eps₀ * t ^ p := by
        dsimp only [p]
        rw [mul_div_left_comm, ← Real.rpow_sub ht_pos]
      rw [hqd, div_mul_eq_div_div, div_eq_mul_inv, Real.rpow_neg ht_pos.le]
    have hpre_nn : 0 ≤ β / (t ^ q * (eps₀ / t ^ d)) := by
      rw [hpre_eq]
      exact mul_nonneg (div_nonneg hβ heps₀.le) (Real.rpow_nonneg ht_pos.le (-p))
    calc
      (β / (t ^ q * (eps₀ / t ^ d))) * ∫ s in t₀..t, s ^ q * (eps₀ / s ^ d) ^ 2
          ≤ (β / (t ^ q * (eps₀ / t ^ d))) * (eps₀ ^ 2 * (t ^ (p - δ) / (p - δ))) :=
            mul_le_mul_of_nonneg_left hint_le2 hpre_nn
      _ = ((β / eps₀) * eps₀ ^ 2 / (p - δ)) * (t ^ (-p) * t ^ (p - δ)) := by
            rw [hpre_eq]
            ring
      _ = (β * eps₀ / (p - δ)) * t ^ (-δ) := by
            have heps_ne : eps₀ ≠ 0 := heps₀.ne'
            have hpow : t ^ (-p) * t ^ (p - δ) = t ^ (-δ) := by
              rw [← Real.rpow_add ht_pos]
              ring_nf
            rw [hpow]
            field_simp

end PolynomialHelpers

section FastRatesSetting

/-- Explicit polynomial fast-rate setting: if `3 < α`, `0 ≤ β`, `0 ≤ n`, `0 < b₀`, `0 < eps₀`,
`2 < d`, `β * eps₀ / 2 ≤ d`, `1 ≤ t₀`, `β / t₀ ≤ b₀ * t₀ ^ n`,
`β * (α - 2) < (α - 3 - n) * b₀ * t₀ ^ (n + 1)` (which in particular forces `n < α - 3`), and
`1 < b₀ * t₀ ^ n`, then `a = 1`, `b(t) = b₀ * t ^ n`, and `ε(t) = eps₀ / t ^ d` jointly satisfy
`condA9`, `condIntT`, `condTbt`, and `condA6` on `[t₀, ∞)`. -/
theorem polynomial_fastRates_explicit_t0 {α β n b₀ eps₀ d t₀ : ℝ}
    (hα : 3 < α) (hβ : 0 ≤ β) (hn0 : 0 ≤ n)
    (hb₀ : 0 < b₀) (heps₀ : 0 < eps₀) (hd : 2 < d) (hdβ : β * eps₀ / 2 ≤ d)
    (ht₀ : 1 ≤ t₀) (htbt1 : β / t₀ ≤ b₀ * t₀ ^ n)
    (hA6_t0 : β * (α - 2) < (α - 3 - n) * b₀ * t₀ ^ (n + 1))
    (htbt2 : 1 < b₀ * t₀ ^ n) :
    condA9 t₀ β 1 (fun t ↦ eps₀ / t ^ d) ∧
      condIntT t₀ (fun t ↦ eps₀ / t ^ d) ∧
      condTbt t₀ β 1 (fun t ↦ b₀ * t ^ n) ∧
      condA6 t₀ α β (fun t ↦ b₀ * t ^ n) := by
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀
  refine ⟨?_, condIntT_polyTikhonov eps₀ ht₀_pos hd, ?_,
    condA6_polyScale_of_lt hα hβ hn0 hb₀ ht₀_pos hA6_t0⟩
  · refine condA9_polyTikhonov_of_le ht₀_pos (fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := ht₀.trans ht
    have hpow : 1 ≤ t ^ (d - 1) := Real.one_le_rpow ht1 (by linarith)
    have h1 : 1 * β * eps₀ ^ 2 ≤ 2 * d * eps₀ := by nlinarith
    have h2 : 2 * d * eps₀ ≤ 2 * d * eps₀ * t ^ (d - 1) :=
      le_mul_of_one_le_right (by positivity) hpow
    linarith
  · rw [condTbt_iff]
    exact ⟨htbt1, by simpa only [div_one] using htbt2⟩

/-- Existence of a valid threshold `t₀ ≥ 1` and parameter `a ≥ 1` for the polynomial fast-rate
setting: for any `3 < α`, `0 ≤ β`, `0 ≤ n < α - 3`, `0 < b₀`, `0 < eps₀`, and `2 < d`, there
exist `t₀ ≥ 1` and `a ≥ 1` such that `condA9`, `condIntT`, `condTbt`, and `condA6` all hold on
`[t₀, ∞)`. -/
theorem polynomial_fastRates_exists_t0 {α β n b₀ eps₀ d : ℝ}
    (hα : 3 < α) (hβ : 0 ≤ β) (hn0 : 0 ≤ n) (hn : n < α - 3)
    (hb₀ : 0 < b₀) (heps₀ : 0 < eps₀) (hd : 2 < d) :
    ∃ t₀ ≥ 1, ∃ a ≥ 1,
      condA9 t₀ β a (fun t ↦ eps₀ / t ^ d) ∧
        condIntT t₀ (fun t ↦ eps₀ / t ^ d) ∧
        condTbt t₀ β a (fun t ↦ b₀ * t ^ n) ∧
        condA6 t₀ α β (fun t ↦ b₀ * t ^ n) := by
  let a : ℝ := max 1 (2 / b₀)
  have ha1 : 1 ≤ a := le_max_left 1 (2 / b₀)
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  let t₁ : ℝ := max 1 (β / b₀)
  let t₂ : ℝ := max (β * (α - 2) / ((α - 3 - n) * b₀) + 1) (a * β * eps₀ / (2 * d))
  let t₀ : ℝ := max t₁ t₂
  have ht₀1 : 1 ≤ t₀ := (le_max_left 1 (β / b₀)).trans (le_max_left t₁ t₂)
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀1
  refine ⟨t₀, ht₀1, a, ha1, ?_, condIntT_polyTikhonov eps₀ ht₀_pos hd, ?_, ?_⟩
  · refine condA9_polyTikhonov_of_le ht₀_pos (fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := ht₀1.trans ht
    have ht_dm1 : t₀ ≤ t ^ (d - 1) := by
      calc
        t₀ ≤ t := ht
        _ = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (d - 1) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have ht₀_a9 : a * β * eps₀ / (2 * d) ≤ t₀ :=
      (le_max_right _ _).trans (le_max_right t₁ t₂)
    have hmul : a * β * eps₀ ≤ 2 * d * t₀ := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp ht₀_a9
      linarith
    have hmul2 : a * β * eps₀ ≤ 2 * d * t ^ (d - 1) :=
      hmul.trans (mul_le_mul_of_nonneg_left ht_dm1 (by positivity))
    nlinarith
  · rw [condTbt_iff]
    have ht₀_pow : 1 ≤ t₀ ^ n := Real.one_le_rpow ht₀1 hn0
    refine ⟨?_, ?_⟩
    · have ht₀_b : β / b₀ ≤ t₀ := (le_max_right 1 (β / b₀)).trans (le_max_left t₁ t₂)
      have hβ_le : β ≤ b₀ * t₀ := by
        have := (div_le_iff₀ hb₀).mp ht₀_b
        linarith
      rw [div_le_iff₀ ht₀_pos]
      nlinarith
    · have ha_b : 2 / b₀ ≤ a := le_max_right 1 (2 / b₀)
      have hinv : 1 / a ≤ b₀ / 2 := by
        rw [div_le_div_iff₀ ha_pos (by norm_num)]
        have := (div_le_iff₀ hb₀).mp ha_b
        linarith
      nlinarith
  · have ht₀_np1 : t₀ ≤ t₀ ^ (n + 1) := by
      calc
        t₀ = t₀ ^ (1 : ℝ) := (Real.rpow_one t₀).symm
        _ ≤ t₀ ^ (n + 1) := Real.rpow_le_rpow_of_exponent_le ht₀1 (by linarith)
    have ht₀_a6 : β * (α - 2) / ((α - 3 - n) * b₀) + 1 ≤ t₀ :=
      (le_max_left _ _).trans (le_max_right t₁ t₂)
    have hden : 0 < (α - 3 - n) * b₀ := mul_pos (by linarith) hb₀
    have hstrict : β * (α - 2) < (α - 3 - n) * b₀ * t₀ ^ (n + 1) := by
      have h1 : β * (α - 2) + (α - 3 - n) * b₀ ≤ (α - 3 - n) * b₀ * t₀ := by
        have := (div_le_iff₀ hden).mp (by linarith : β * (α - 2) / ((α - 3 - n) * b₀) ≤ t₀ - 1)
        nlinarith
      nlinarith
    exact condA6_polyScale_of_lt hα hβ hn0 hb₀ ht₀_pos hstrict

/-- Counterexample showing that without `1 ≤ t₀`, the polynomial parameters
`(α, β, b₀, n, eps₀, d, t₀) = (5, 6, 100, 1, 1, 3, 1 / 2)` satisfy all inequalities in the
informal fast-rate summary yet violate `condA9` for every `a ≥ 1`. -/
theorem counterexample_sec51_small_t0 :
    ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 5 - 3) ∧
      ((2 : ℝ) < 3 ∧ (6 : ℝ) * 1 / 2 ≤ 3) ∧
      (0 : ℝ) < 1 / 2 ∧
      max ((6 / 100 : ℝ) ^ (1 / (1 + 1 : ℝ)))
        ((6 * (5 - 2) / (100 * (5 - 3 - 1)) : ℝ) ^ (1 / (1 + 1 : ℝ))) ≤ 1 / 2 ∧
      1 / (100 : ℝ) ^ (1 / (1 : ℝ)) < 1 / 2 ∧
      ∀ a ≥ 1, ¬ condA9 (1 / 2) 6 a (fun t ↦ (1 : ℝ) / t ^ (3 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hhalf : (1 / (1 + 1 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, max_le_iff]
    exact ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · norm_num
  · intro a ha hA9
    rw [condA9_iff] at hA9
    have h := hA9 (1 / 2) (le_refl _)
    rw [derivWithin_polyTikhonov 1 3 (by norm_num : (0 : ℝ) < 1 / 2) (le_refl _)] at h
    norm_num at h
    linarith

/-- Counterexample showing that at the boundary `t₀ = 1` of the non-strict threshold inequality,
the polynomial parameters `(α, β, b₀, n, eps₀, d, t₀) = (5, 2, 6, 1, 1, 3, 1)` satisfy all
inequalities in the informal fast-rate summary yet violate `condA6`. -/
theorem counterexample_sec51_boundary_t0 :
    ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 5 - 3) ∧
      ((2 : ℝ) < 3 ∧ (2 : ℝ) * 1 / 2 ≤ 3) ∧
      max ((2 / 6 : ℝ) ^ (1 / (1 + 1 : ℝ)))
        ((2 * (5 - 2) / (6 * (5 - 3 - 1)) : ℝ) ^ (1 / (1 + 1 : ℝ))) ≤ 1 ∧
      1 / (6 : ℝ) ^ (1 / (1 : ℝ)) < 1 ∧
      ¬ condA6 1 5 2 (fun t ↦ 6 * t ^ (1 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · have hhalf : (1 / (1 + 1 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, max_le_iff]
    exact ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩
  · intro hA6
    rw [condA6_iff] at hA6
    obtain ⟨δ, ⟨hδ_pos, _⟩, hδ⟩ := hA6
    have h1 := hδ 1 (le_refl 1)
    rw [derivWithin_polyScale 6 1 zero_lt_one (le_refl 1)] at h1
    norm_num at h1
    linarith

end FastRatesSetting

section StrongConvergenceSetting

/-- Polynomial strong-convergence setting for `α > 3`: under `0 ≤ β`, `0 ≤ n ≤ (α - 3) / 3`,
`0 < b₀`, `0 < eps₀`, `1 ≤ d ≤ 2`, the boundary compatibility hypotheses `d = 1 → β = 0`,
`d = 2 → 2 * α * (α - 3) + 6 * α * β ≤ 9 * eps₀`, `n = 0 → 1 / 2 ≤ b₀`, and
`n = 0 → 0 < β → 1 < b₀`, and for any `lam : ℝ → ℝ` monotone on `[1, ∞)`, there exist `t₀ ≥ 1`
and `a ≥ 1` such that `1 / 2 + β / t₀ ≤ b₀ * t₀ ^ n`, `condTbt`, `condA6_0`, `condA9`,
`condIntT0`, `condA10`, `condA2`, `condA3`, and `condA5` all hold on `[t₀, ∞)`. -/
theorem polynomial_strongConv_exists_t0 {α β n b₀ eps₀ d : ℝ} {lam : ℝ → ℝ}
    (hα : 3 < α) (hβ : 0 ≤ β) (hn0 : 0 ≤ n) (hn : n ≤ (α - 3) / 3)
    (hb₀ : 0 < b₀) (heps₀ : 0 < eps₀) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hd1_β : d = 1 → β = 0)
    (hd2_eps : d = 2 → 2 * α * (α - 3) + 6 * α * β ≤ 9 * eps₀)
    (hn0_half : n = 0 → 1 / 2 ≤ b₀)
    (hn0_b : n = 0 → 0 < β → 1 < b₀)
    (hlam : MonotoneOn lam (Ici 1)) :
    ∃ t₀ ≥ 1, ∃ a ≥ 1,
      1 / 2 + β / t₀ ≤ b₀ * t₀ ^ n ∧
        condTbt t₀ β a (fun t ↦ b₀ * t ^ n) ∧
        condA6_0 t₀ α β (fun t ↦ b₀ * t ^ n) ∧
        condA9 t₀ β a (fun t ↦ eps₀ / t ^ d) ∧
        condIntT0 t₀ (fun t ↦ b₀ * t ^ n) (fun t ↦ eps₀ / t ^ d) ∧
        condA10 t₀ α β (fun t ↦ b₀ * t ^ n) ∧
        condA2 t₀ α β (fun t ↦ eps₀ / t ^ d) ∧
        condA3 t₀ α β lam (fun t ↦ b₀ * t ^ n) ∧
        condA5 t₀ α β (fun t ↦ eps₀ / t ^ d) := by
  -- 1. Threshold T_b for 1 / 2 + β / t ≤ b₀ * t ^ n and condA3
  have hex_b : ∃ T_b ≥ 1, (∀ t ≥ T_b, 1 / 2 + β / t ≤ b₀ * t ^ n) ∧
      ∀ t ≥ T_b, condA3 t α β lam (fun s ↦ b₀ * s ^ n) := by
    rcases eq_or_lt_of_le hn0 with rfl | hn_pos
    · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · refine ⟨1, le_refl 1, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
        · simpa only [zero_div, add_zero, Real.rpow_zero, mul_one] using hn0_half rfl
        · rw [condA3_iff]
          intro s hs
          have hs_pos : 0 < s := (zero_lt_one.trans_le ht).trans_le hs
          have hdl : 0 ≤ derivWithin lam (Ici t) s :=
            monotoneOn_derivWithin_nonneg (hlam.mono (Ici_subset_Ici.mpr ht)) s
          simp only [Real.rpow_zero, mul_one]
          have hsb : 0 ≤ s * b₀ := by positivity
          nlinarith
      · have hb1 : 1 < b₀ := hn0_b rfl hβ_pos
        let C : ℝ := 3 * (α + 3) * β ^ 2 + α ^ 2 * β
        let T_b : ℝ := max (max 1 (β / (b₀ - 1 / 2)))
          (max (β / b₀) (C / (18 * β * (b₀ - 1))))
        have hTb1 : 1 ≤ T_b := (le_max_left _ _).trans (le_max_left _ _)
        refine ⟨T_b, hTb1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht_pos : 0 < t := (zero_lt_one.trans_le hTb1).trans_le ht
          have ht_half : β / (b₀ - 1 / 2) ≤ t :=
            ((le_max_right _ _).trans (le_max_left _ _)).trans ht
          simp only [Real.rpow_zero, mul_one]
          rw [← le_sub_iff_add_le', div_le_iff₀ ht_pos]
          have := (div_le_iff₀ (by linarith : 0 < b₀ - 1 / 2)).mp ht_half
          linarith
        · rw [condA3_iff]
          intro s hs
          have ht1 : 1 ≤ t := hTb1.trans ht
          have hs_Tb : T_b ≤ s := ht.trans hs
          have hdl : 0 ≤ derivWithin lam (Ici t) s :=
            monotoneOn_derivWithin_nonneg (hlam.mono (Ici_subset_Ici.mpr ht1)) s
          have hs_b : β ≤ b₀ * s := by
            have h1 : β / b₀ ≤ s :=
              ((le_max_left _ _).trans (le_max_right _ _)).trans hs_Tb
            have := (div_le_iff₀ hb₀).mp h1
            linarith
          have hs_C : C ≤ 18 * β * (b₀ - 1) * s := by
            have h1 : C / (18 * β * (b₀ - 1)) ≤ s :=
              ((le_max_right _ _).trans (le_max_right _ _)).trans hs_Tb
            have hden : 0 < 18 * β * (b₀ - 1) := by nlinarith
            have := (div_le_iff₀ hden).mp h1
            linarith
          simp only [Real.rpow_zero, mul_one]
          have hmul1 : (β - b₀ * s) * derivWithin lam (Ici t) s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hdl
          dsimp only [C] at hs_C
          linarith
    · have htend : Tendsto (fun t : ℝ ↦ t ^ n) atTop atTop := tendsto_rpow_atTop hn_pos
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
        (tendsto_atTop.mp htend (max ((1 / 2 + β) / b₀) (2 / b₀)))
      let C : ℝ := 3 * (α + 3) * β ^ 2 + α ^ 2 * β
      let T_b : ℝ := max (max 1 T₁) (if 0 < β then max β (C / (18 * β)) else 1)
      have hTb1 : 1 ≤ T_b := (le_max_left 1 T₁).trans (le_max_left _ _)
      refine ⟨T_b, hTb1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have ht1 : 1 ≤ t := hTb1.trans ht
        have ht_pos : 0 < t := zero_lt_one.trans_le ht1
        have hpow : (1 / 2 + β) / b₀ ≤ t ^ n :=
          (le_max_left _ _).trans (hT₁ t (((le_max_right 1 T₁).trans (le_max_left _ _)).trans ht))
        have hmul : 1 / 2 + β ≤ b₀ * t ^ n := by
          have := (div_le_iff₀ hb₀).mp hpow
          linarith
        have hβdiv : β / t ≤ β := div_le_self hβ ht1
        linarith
      · rw [condA3_iff]
        intro s hs
        have ht1 : 1 ≤ t := hTb1.trans ht
        have hs_Tb : T_b ≤ s := ht.trans hs
        have hs_pos : 0 < s := (zero_lt_one.trans_le ht1).trans_le hs
        have hdl : 0 ≤ derivWithin lam (Ici t) s :=
          monotoneOn_derivWithin_nonneg (hlam.mono (Ici_subset_Ici.mpr ht1)) s
        rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hbs : 0 ≤ s * (b₀ * s ^ n) :=
            mul_nonneg hs_pos.le (mul_nonneg hb₀.le (Real.rpow_nonneg hs_pos.le n))
          nlinarith
        · have hpow2 : 2 / b₀ ≤ s ^ n :=
            (le_max_right _ _).trans
              (hT₁ s (((le_max_right 1 T₁).trans (le_max_left _ _)).trans hs_Tb))
          have hbs2 : 2 ≤ b₀ * s ^ n := by
            have := (div_le_iff₀ hb₀).mp hpow2
            linarith
          have hs_if : max β (C / (18 * β)) ≤ s := by
            have h := (le_max_right _ _).trans hs_Tb
            simpa only [hβ_pos, ↓reduceIte] using h
          have hs_β : β ≤ s := (le_max_left _ _).trans hs_if
          have hs_C : C ≤ 18 * β * s := by
            have := (div_le_iff₀ (by positivity : 0 < 18 * β)).mp ((le_max_right _ _).trans hs_if)
            linarith
          have hcoeff_dl : (β - s * (b₀ * s ^ n)) * derivWithin lam (Ici t) s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hdl
          have hcoeff_t : 18 * β * (1 - b₀ * s ^ n) * s ≤ -18 * β * s := by
            calc
              18 * β * (1 - b₀ * s ^ n) * s = (1 - b₀ * s ^ n) * (18 * β * s) := by ring
              _ ≤ (-1) * (18 * β * s) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = -18 * β * s := by ring
          dsimp only [C] at hs_C
          linarith
  obtain ⟨T_b, hTb1, hTb_half, hTb_A3⟩ := hex_b
  -- 2. Threshold T_a9 for condA9 with a = 3
  have hex_a9 : ∃ T_a9 ≥ 1, ∀ t₀ ≥ T_a9, condA9 t₀ β 3 (fun t ↦ eps₀ / t ^ d) := by
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · refine ⟨1, le_refl 1, fun t₀ ht₀ ↦ ?_⟩
      rw [hd1_β rfl]
      refine condA9_polyTikhonov_of_le (zero_lt_one.trans_le ht₀) (fun t ht ↦ ?_)
      have ht_pos : 0 < t := (zero_lt_one.trans_le ht₀).trans_le ht
      norm_num
      positivity
    · obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
        (tendsto_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hd_gt1)) (3 * β * eps₀ / (2 * d)))
      refine ⟨max 1 T₂, le_max_left 1 T₂, fun t₀ ht₀ ↦ ?_⟩
      refine condA9_polyTikhonov_of_le ((zero_lt_one.trans_le (le_max_left 1 T₂)).trans_le ht₀)
        (fun t ht ↦ ?_)
      have hpow : 3 * β * eps₀ / (2 * d) ≤ t ^ (d - 1) :=
        hT₂ t (((le_max_right 1 T₂).trans ht₀).trans ht)
      have hmul : 3 * β * eps₀ ≤ 2 * d * t ^ (d - 1) := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp hpow
        linarith
      nlinarith
  obtain ⟨T_a9, hTa9_1, hTa9⟩ := hex_a9
  -- 3. Threshold T_a2 for condA2
  have hex_a2 : ∃ T_a2 ≥ 1, ∀ t₀ ≥ T_a2, condA2 t₀ α β (fun t ↦ eps₀ / t ^ d) := by
    rcases eq_or_lt_of_le hd2 with rfl | hd_lt2
    · refine ⟨1, le_refl 1, fun t₀ ht₀ ↦ ?_⟩
      rw [condA2_iff]
      intro t ht
      have ht_pos : 0 < t := (zero_lt_one.trans_le ht₀).trans_le ht
      rw [Real.rpow_two]
      have hcancel : 9 * t ^ 2 * (eps₀ / t ^ 2) = 9 * eps₀ := by
        field_simp [ht_pos.ne']
      linarith [hd2_eps rfl]
    · obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
        (tendsto_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hd_lt2))
          ((2 * α * (α - 3) + 6 * α * β) / (9 * eps₀)))
      refine ⟨max 1 T₃, le_max_left 1 T₃, fun t₀ ht₀ ↦ ?_⟩
      rw [condA2_iff]
      intro t ht
      have ht_pos : 0 < t := ((zero_lt_one.trans_le (le_max_left 1 T₃)).trans_le ht₀).trans_le ht
      have hpow : (2 * α * (α - 3) + 6 * α * β) / (9 * eps₀) ≤ t ^ (2 - d) :=
        hT₃ t (((le_max_right 1 T₃).trans ht₀).trans ht)
      have hmul : 2 * α * (α - 3) + 6 * α * β ≤ 9 * eps₀ * t ^ (2 - d) := by
        have := (div_le_iff₀ (by positivity : 0 < 9 * eps₀)).mp hpow
        linarith
      have hrew : 9 * t ^ 2 * (eps₀ / t ^ d) = 9 * eps₀ * t ^ (2 - d) := by
        rw [Real.rpow_sub ht_pos, Real.rpow_two]
        ring
      linarith
  obtain ⟨T_a2, hTa2_1, hTa2⟩ := hex_a2
  -- 4. Combine thresholds with condA6_0 threshold
  have hn_lt : n < α - 3 := by linarith
  let T_a6 : ℝ := max 1 (β * (α - 2) / ((α - 3 - n) * b₀))
  let t₀ : ℝ := max (max T_b T_a9) (max T_a2 T_a6)
  have ht₀_Tb : T_b ≤ t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ht₀_Ta9 : T_a9 ≤ t₀ := (le_max_right _ _).trans (le_max_left _ _)
  have ht₀_Ta2 : T_a2 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_Ta6 : T_a6 ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have ht₀1 : 1 ≤ t₀ := hTb1.trans ht₀_Tb
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀1
  have hhalf_t0 : 1 / 2 + β / t₀ ≤ b₀ * t₀ ^ n := hTb_half t₀ ht₀_Tb
  refine ⟨t₀, ht₀1, 3, by norm_num, hhalf_t0, ?_, ?_, hTa9 t₀ ht₀_Ta9,
    condIntT0_poly_of_one_le ht₀_pos hn0 hd1, ?_, hTa2 t₀ ht₀_Ta2, hTb_A3 t₀ ht₀_Tb, ?_⟩
  · rw [condTbt_iff]
    have hβ_nn : 0 ≤ β / t₀ := div_nonneg hβ ht₀_pos.le
    exact ⟨by linarith, by linarith⟩
  · rw [condA6_0_iff]
    intro t ht
    have ht1 : 1 ≤ t := ht₀1.trans ht
    have hcomb := polyScale_combo_eq (b₀ := b₀) (n := n) ht₀_pos ht (α - 3)
    have hpow : t₀ ≤ t ^ (n + 1) := by
      calc
        t₀ ≤ t := ht
        _ = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (n + 1) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have ht_a6 : β * (α - 2) / ((α - 3 - n) * b₀) ≤ t₀ :=
      (le_max_right 1 _).trans ht₀_Ta6
    have hden : 0 < (α - 3 - n) * b₀ := mul_pos (by linarith) hb₀
    have hmul : β * (α - 2) ≤ (α - 3 - n) * b₀ * t₀ := by
      have := (div_le_iff₀ hden).mp ht_a6
      linarith
    have hstep : (α - 3 - n) * b₀ * t₀ ≤ (α - 3 - n) * b₀ * t ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hpow hden.le
    linarith
  · rw [condA10_iff]
    intro t ht
    have ht_pos : 0 < t := ht₀_pos.trans_le ht
    have hcomb := polyScale_combo_eq (b₀ := b₀) (n := n) ht₀_pos ht (α / 3 - 1)
    have hnn1 : 0 ≤ (α / 3 - 1 - n) * b₀ * t ^ (n + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hb₀.le) (Real.rpow_nonneg ht_pos.le (n + 1))
    have hnn2 : 0 ≤ α * β / 3 := by positivity
    linarith
  · rw [condA5_iff]
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · rw [hd1_β rfl]
      simp only [zero_div, zero_mul, tendsto_const_nhds]
    · exact tendsto_tikhonov_integral_ratio ht₀1 hβ heps₀ hd_gt1 (by linarith)

/-- Counterexample showing that in the strong-convergence setting (`α > 3`), taking `d = 1` with
`β = 1 > 0` (`α = 6, β = 1, eps₀ = 1, d = 1`) satisfies all bounds in the informal summary yet
violates `condA5` for every `t₀ > 0`. -/
theorem counterexample_sec52_d_eq_one :
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (6 - 3) / 3 ∧ (3 : ℝ) < 6) ∧
      (max (1 : ℝ) (1 * 1 / 2) ≤ 1 ∧ (1 : ℝ) ≤ 2) ∧
      ∀ t₀ > 0, ¬ condA5 t₀ 6 1 (fun t ↦ 1 / t ^ (1 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, fun t₀ ht₀ hA5 ↦ ?_⟩
  rw [condA5_iff] at hA5
  have hev_lt : ∀ᶠ t : ℝ in atTop,
      (1 / (t ^ ((6 : ℝ) / 3 + 1) * (1 / t ^ (1 : ℝ)))) *
        (∫ s in t₀..t, s ^ ((6 : ℝ) / 3 + 1) * (1 / s ^ (1 : ℝ)) ^ 2) < 3 / 8 :=
    (tendsto_order.mp hA5).2 (3 / 8) (by norm_num)
  have hev_ge : ∀ᶠ t : ℝ in atTop, 2 * t₀ ≤ t := eventually_ge_atTop (2 * t₀)
  obtain ⟨t, ht_lt, ht2⟩ := (hev_lt.and hev_ge).exists
  have ht_pos : 0 < t := by linarith
  have ht₀_le : t₀ ≤ t := by linarith
  have hexp3 : ((6 : ℝ) / 3 + 1) = (3 : ℕ) := by norm_num
  have hint_eq : (∫ s in t₀..t, s ^ ((6 : ℝ) / 3 + 1) * (1 / s ^ (1 : ℝ)) ^ 2) =
      (t ^ 2 - t₀ ^ 2) / 2 := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ ((6 : ℝ) / 3 + 1) * (1 / s ^ (1 : ℝ)) ^ 2)
        (fun s : ℝ ↦ s) (uIcc t₀ t) := by
      rw [uIcc_of_le ht₀_le]
      intro s hs
      dsimp only
      have hs_ne : s ≠ 0 := (ht₀.trans_le hs.1).ne'
      rw [hexp3, Real.rpow_natCast, Real.rpow_one]
      field_simp [hs_ne]
    rw [intervalIntegral.integral_congr hcongr, integral_id]
  have hpre_eq : 1 / (t ^ ((6 : ℝ) / 3 + 1) * (1 / t ^ (1 : ℝ))) = 1 / t ^ 2 := by
    rw [hexp3, Real.rpow_natCast, Real.rpow_one]
    field_simp [ht_pos.ne']
  rw [hint_eq, hpre_eq] at ht_lt
  have hge : 3 / 8 ≤ (1 / t ^ 2) * ((t ^ 2 - t₀ ^ 2) / 2) := by
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Counterexample showing that in the strong-convergence setting (`α > 3`), taking `d = 2` with
`2 * α * (α - 3) + 6 * α * β > 9 * eps₀` (`α = 6, β = 1, eps₀ = 2, d = 2`) satisfies all bounds
in the informal summary yet violates `condA2` for every `t₀ > 0`. -/
theorem counterexample_sec52_d_eq_two_small_eps :
    (3 : ℝ) < 6 ∧
      (max (1 : ℝ) (1 * 2 / 2) ≤ 2 ∧ (2 : ℝ) ≤ 2) ∧
      ∀ t₀ > 0, ¬ condA2 t₀ 6 1 (fun t ↦ 2 / t ^ (2 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, fun t₀ ht₀ hA2 ↦ ?_⟩
  rw [condA2_iff] at hA2
  have h := hA2 t₀ (le_refl t₀)
  rw [Real.rpow_two] at h
  have hcancel : 9 * t₀ ^ 2 * (2 / t₀ ^ 2) = 18 := by
    field_simp [ht₀.ne']
    ring
  linarith

/-- Counterexample showing that in the strong-convergence setting (`α > 3`) with `n = 0`, taking
`b₀ = 1 / 4 < 1 / 2` (`α = 4, β = 0, b₀ = 1 / 4, n = 0, eps₀ = 1, d = 2`) satisfies all bounds
in the informal summary (and `d = 2` compatibility) yet violates `1 / 2 + β / t₀ ≤ b(t₀)` for
every `t₀ > 0`. -/
theorem counterexample_sec52_n_eq_zero_small_b :
    ((0 : ℝ) < 1 / 4 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (4 - 3) / 3 ∧ (3 : ℝ) < 4) ∧
      ((0 : ℝ) < 1 ∧ max (1 : ℝ) (0 * 1 / 2) ≤ 2 ∧ (2 : ℝ) ≤ 2) ∧
      ((2 : ℝ) * 4 * (4 - 3) + 6 * 4 * 0 ≤ 9 * 1) ∧
      ∀ t₀ > 0, ¬ (1 / 2 + (0 : ℝ) / t₀ ≤ (1 / 4 : ℝ) * t₀ ^ (0 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun t₀ _ hle ↦ ?_⟩
  rw [zero_div, add_zero, Real.rpow_zero, mul_one] at hle
  norm_num at hle

/-- Counterexample showing that in the strong-convergence setting (`α > 3`) with `n = 0` and
`β > 0`, taking `b₀ = 1` (`α = 4, β = 1 / 2, b₀ = 1, n = 0, eps₀ = 3, d = 2`) with constant
bounded `lam = fun _ ↦ 1` satisfies all bounds in the informal summary (and `1 / 2 ≤ b₀`, plus
`d = 2` compatibility) yet violates `condA3` for every `t₀ > 0`. -/
theorem counterexample_sec52_n_eq_zero_b_le_one :
    ((0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (4 - 3) / 3 ∧ (3 : ℝ) < 4) ∧
      ((0 : ℝ) < 3 ∧ max (1 : ℝ) ((1 / 2) * 3 / 2) ≤ 2 ∧ (2 : ℝ) ≤ 2) ∧
      ((2 : ℝ) * 4 * (4 - 3) + 6 * 4 * (1 / 2) ≤ 9 * 3) ∧
      ((1 / 2 : ℝ) ≤ 1) ∧
      ∀ t₀ > 0, ¬ condA3 t₀ 4 (1 / 2) (fun _ ↦ 1) (fun t ↦ (1 : ℝ) * t ^ (0 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun t₀ _ hA3 ↦ ?_⟩
  rw [condA3_iff] at hA3
  have h := hA3 t₀ (le_refl t₀)
  have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici t₀) t₀ = 0 :=
    (hasDerivWithinAt_const t₀ (Ici t₀) (1 : ℝ)).derivWithin
      (uniqueDiffOn_Ici t₀ t₀ (le_refl t₀))
  rw [hd, Real.rpow_zero, mul_one] at h
  linarith

end StrongConvergenceSetting

section AlphaEqThreeSetting

/-- Polynomial strong-convergence setting for the critical case `α = 3`: under `0 ≤ β`,
`1 ≤ bVal`, `0 < β → 1 < bVal`, `0 < eps₀`, `1 ≤ d < 2`, `d = 1 → β = 0`, and for any
`lam : ℝ → ℝ` monotone on `[1, ∞)`, there exist `t₀ ≥ 1` and `a ≥ 1` such that
`1 / 2 + β / t₀ ≤ bVal`, `condTbt`, `condA9`, `IntegrableOn (fun t ↦ (eps₀ / t ^ d) / t) (Ici t₀)`,
`condA2_2`, `condA3_3`, and `condA5_5` all hold on `[t₀, ∞)`. -/
theorem polynomial_strongConv_alpha_eq_three_exists_t0 {β bVal eps₀ d : ℝ} {lam : ℝ → ℝ}
    (hβ : 0 ≤ β) (hb1 : 1 ≤ bVal) (hb_strict : 0 < β → 1 < bVal)
    (heps₀ : 0 < eps₀) (hd1 : 1 ≤ d) (hd2 : d < 2) (hd1_β : d = 1 → β = 0)
    (hlam : MonotoneOn lam (Ici 1)) :
    ∃ t₀ ≥ 1, ∃ a ≥ 1,
      1 / 2 + β / t₀ ≤ bVal ∧
        condTbt t₀ β a (fun _ ↦ bVal) ∧
        condA9 t₀ β a (fun t ↦ eps₀ / t ^ d) ∧
        IntegrableOn (fun t ↦ (eps₀ / t ^ d) / t) (Ici t₀) ∧
        condA2_2 (fun t ↦ eps₀ / t ^ d) ∧
        condA3_3 t₀ β bVal lam ∧
        condA5_5 t₀ β (fun t ↦ eps₀ / t ^ d) := by
  -- 1. Threshold T_a9 for condA9 with a = 2
  have hex_a9 : ∃ T_a9 ≥ 1, ∀ t₀ ≥ T_a9, condA9 t₀ β 2 (fun t ↦ eps₀ / t ^ d) := by
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · refine ⟨1, le_refl 1, fun t₀ ht₀ ↦ ?_⟩
      rw [hd1_β rfl]
      refine condA9_polyTikhonov_of_le (zero_lt_one.trans_le ht₀) (fun t ht ↦ ?_)
      have ht_pos : 0 < t := (zero_lt_one.trans_le ht₀).trans_le ht
      norm_num
      positivity
    · obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
        (tendsto_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hd_gt1)) (2 * β * eps₀ / (2 * d)))
      refine ⟨max 1 T₂, le_max_left 1 T₂, fun t₀ ht₀ ↦ ?_⟩
      refine condA9_polyTikhonov_of_le ((zero_lt_one.trans_le (le_max_left 1 T₂)).trans_le ht₀)
        (fun t ht ↦ ?_)
      have hpow : 2 * β * eps₀ / (2 * d) ≤ t ^ (d - 1) :=
        hT₂ t (((le_max_right 1 T₂).trans ht₀).trans ht)
      have hmul : 2 * β * eps₀ ≤ 2 * d * t ^ (d - 1) := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp hpow
        linarith
      nlinarith
  obtain ⟨T_a9, hTa9_1, hTa9⟩ := hex_a9
  -- 2. Threshold T_a3 for condA3_3
  let T_a3 : ℝ := if 0 < β then max 1 (max β ((2 * β ^ 2 + β) / (2 * β * (bVal - 1)))) else 1
  have hTa3_1 : 1 ≤ T_a3 := by
    dsimp only [T_a3]
    split_ifs
    · exact le_max_left 1 _
    · exact le_refl 1
  let t₀ : ℝ := max (max 1 (2 * β)) (max T_a9 T_a3)
  have ht₀1 : 1 ≤ t₀ := (le_max_left 1 (2 * β)).trans (le_max_left _ _)
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀1
  have ht₀_2β : 2 * β ≤ t₀ := (le_max_right 1 (2 * β)).trans (le_max_left _ _)
  have ht₀_Ta9 : T_a9 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_Ta3 : T_a3 ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hhalf_b : 1 / 2 + β / t₀ ≤ bVal := by
    have hdiv : β / t₀ ≤ 1 / 2 := (div_le_iff₀ ht₀_pos).mpr (by linarith)
    linarith
  refine ⟨t₀, ht₀1, 2, by norm_num, hhalf_b, ?_, hTa9 t₀ ht₀_Ta9, ?_, ?_, ?_, ?_⟩
  · rw [condTbt_iff]
    have hβ_nn : 0 ≤ β / t₀ := div_nonneg hβ ht₀_pos.le
    exact ⟨by linarith, by linarith⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hint : IntegrableOn (fun t : ℝ ↦ eps₀ * t ^ (-(d + 1))) (Ioi t₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(d + 1) < -1) ht₀_pos).const_mul eps₀
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    have ht_pos : 0 < t := ht₀_pos.trans ht
    rw [Real.rpow_neg ht_pos.le, Real.rpow_add_one ht_pos.ne' d]
    ring
  · rw [condA2_2_iff]
    have htend : Tendsto (fun t : ℝ ↦ eps₀ * t ^ (2 - d)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hd2)).const_mul_atTop heps₀
    refine htend.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.rpow_sub ht, Real.rpow_two]
    ring
  · rw [condA3_3_iff]
    intro t ht
    have ht_pos : 0 < t := ht₀_pos.trans_le ht
    have hdl : 0 ≤ derivWithin lam (Ici t₀) t :=
      monotoneOn_derivWithin_nonneg (hlam.mono (Ici_subset_Ici.mpr ht₀1)) t
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have hbt : 0 ≤ bVal * t := by positivity
      nlinarith
    · have hb_gt1 : 1 < bVal := hb_strict hβ_pos
      have ht_max : max β ((2 * β ^ 2 + β) / (2 * β * (bVal - 1))) ≤ t := by
        have h : T_a3 ≤ t := ht₀_Ta3.trans ht
        dsimp only [T_a3] at h
        simp only [hβ_pos, ↓reduceIte] at h
        exact (le_max_right 1 _).trans h
      have ht_β : β ≤ bVal * t := by
        have := (le_max_left _ _).trans ht_max
        nlinarith
      have ht_C : 2 * β ^ 2 + β ≤ 2 * β * (bVal - 1) * t := by
        have hden : 0 < 2 * β * (bVal - 1) := by nlinarith
        have := (div_le_iff₀ hden).mp ((le_max_right _ _).trans ht_max)
        linarith
      have hdl_le : (β - bVal * t) * derivWithin lam (Ici t₀) t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hdl
      linarith
  · rw [condA5_5_iff]
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · rw [hd1_β rfl]
      simp only [zero_div, zero_mul, tendsto_const_nhds]
    · have hlim := tendsto_tikhonov_integral_ratio (q := 2) ht₀1 hβ heps₀ hd_gt1 hd2
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hint_eq : (∫ s in t₀..t, s ^ (2 : ℝ) * (eps₀ / s ^ d) ^ 2) =
          ∫ s in t₀..t, s ^ 2 * (eps₀ / s ^ d) ^ 2 :=
        intervalIntegral.integral_congr (fun s _ ↦ by rw [Real.rpow_two])
      rw [Real.rpow_two, hint_eq]

/-- Counterexample showing that for `α = 3`, taking `d = 1` with `β = 1 > 0` (`bVal = 2, eps₀ = 1`)
satisfies all bounds in the informal summary yet violates `condA5_5` for every `t₀ > 0`. -/
theorem counterexample_sec53_d_eq_one :
    (1 : ℝ) ≤ 2 ∧
      (max (1 : ℝ) (1 * 1 / 2) ≤ 1 ∧ (1 : ℝ) < 2) ∧
      ∀ t₀ > 0, ¬ condA5_5 t₀ 1 (fun t ↦ 1 / t ^ (1 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, fun t₀ ht₀ hA55 ↦ ?_⟩
  rw [condA5_5_iff] at hA55
  have hev_lt : ∀ᶠ t : ℝ in atTop,
      (1 / (t ^ 2 * (1 / t ^ (1 : ℝ)))) *
        (∫ s in t₀..t, s ^ 2 * (1 / s ^ (1 : ℝ)) ^ 2) < 1 / 2 :=
    (tendsto_order.mp hA55).2 (1 / 2) (by norm_num)
  have hev_ge : ∀ᶠ t : ℝ in atTop, 2 * t₀ ≤ t := eventually_ge_atTop (2 * t₀)
  obtain ⟨t, ht_lt, ht2⟩ := (hev_lt.and hev_ge).exists
  have ht_pos : 0 < t := by linarith
  have ht₀_le : t₀ ≤ t := by linarith
  have hint_eq : (∫ s in t₀..t, s ^ 2 * (1 / s ^ (1 : ℝ)) ^ 2) = t - t₀ := by
    have hcongr : EqOn (fun s : ℝ ↦ s ^ 2 * (1 / s ^ (1 : ℝ)) ^ 2)
        (fun _ : ℝ ↦ (1 : ℝ)) (uIcc t₀ t) := by
      rw [uIcc_of_le ht₀_le]
      intro s hs
      dsimp only
      have hs_ne : s ≠ 0 := (ht₀.trans_le hs.1).ne'
      rw [Real.rpow_one]
      field_simp [hs_ne]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  have hpre_eq : 1 / (t ^ 2 * (1 / t ^ (1 : ℝ))) = 1 / t := by
    rw [Real.rpow_one]
    field_simp [ht_pos.ne']
  rw [hint_eq, hpre_eq] at ht_lt
  have hge : 1 / 2 ≤ (1 / t) * (t - t₀) := by
    rw [one_div_mul_eq_div, le_div_iff₀ ht_pos]
    linarith
  linarith

/-- Counterexample showing that for `α = 3`, taking `bVal = 1` with `β = 1 > 0` and constant
bounded `lam = fun _ ↦ 1` satisfies `1 ≤ bVal` yet violates `condA3_3` for every `t₀ > 0`. -/
theorem counterexample_sec53_b_eq_one :
    (1 : ℝ) ≤ 1 ∧
      ∀ t₀ > 0, ¬ condA3_3 t₀ 1 1 (fun _ ↦ 1) := by
  refine ⟨le_refl 1, fun t₀ _ hA33 ↦ ?_⟩
  rw [condA3_3_iff] at hA33
  have h := hA33 t₀ (le_refl t₀)
  have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici t₀) t₀ = 0 :=
    (hasDerivWithinAt_const t₀ (Ici t₀) (1 : ℝ)).derivWithin
      (uniqueDiffOn_Ici t₀ t₀ (le_refl t₀))
  rw [hd] at h
  linarith

end AlphaEqThreeSetting

end Papers.arxiv_2207_12023
end
