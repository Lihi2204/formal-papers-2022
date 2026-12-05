module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v1),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00707.ModifiedSphericalBesselKBranches

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Even-Order Branch Structure, Worked $k_2$ Example, and Canonical Branches (`arXiv:2207.00707v1`)

Even-order negative local maximum `kNegExtrema`, 3-branch monotonicity, 4-regime solution counts,
the `n = 2` worked example, and the unconditional general-`n` canonical branch partition from
Section 5 (, Bullets 4 & 6, Proposition 4, and L1361–1380) of
`arXiv:2207.00707v1`:

1. **Even-order negative extremum and 3-branch structure (Bullets 4 & 6, L1237, L1240–1242)**:
   for even `n`, `k_n(x) < 0` on `(-∞, 0)` with a unique critical point `kNegExtrema n hn < 0`,
   strictly increasing on `(-∞, kNegExtrema n hn]` (branch `b = -1`) and strictly decreasing on
   `[kNegExtrema n hn, 0)` (branch `b = 0`), yielding 1 positive solution for `c₀ > 0`,
   0 solutions for `k_n(x_{n,-1}) < c₀ ≤ 0`, 1 solution `x_{n,-1}` for `c₀ = k_n(x_{n,-1})`,
   and 2 negative solutions for `c₀ < k_n(x_{n,-1})`.
2. **Worked example (`n = 2`, L1361–1380)**: exact root localization and `branchInverse`
   characterization for `(1/x + 3/x^2 + 3/x^3) e^{-x} = 3 / (3 log 2 - π)` with
   `kNegExtrema 2` localized in `(-1.78325, -1.78324)`.
3. **Canonical branch partition and Proposition 4 (, L1304–1325)**:
   unconditional general-`n` partition `kBranchInterval` and active branch set `kActiveBranches`
   covering `ℝ \ {0}` with pairwise disjoint injective branches, instantiating
   `prop4_branch_solutions` (`prop4_canonical_branch_solutions`, `prop4_canonical_unique_branch`).

## Main declarations

* `modifiedSphericalBesselK_neg_of_even_of_neg`, `existsUnique_kNegExtrema_of_even`,
  `kNegExtrema`, `kNegExtrema_lt_zero`, `deriv_modifiedSphericalBesselK_kNegExtrema`,
  `kNegExtrema_eq_of_deriv_eq_zero`, `modifiedSphericalBesselK_kNegExtrema_neg`.
* `modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema`,
  `modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema`.
* `solutionSet_modifiedSphericalBesselK_even_of_pos`,
  `solutionSet_modifiedSphericalBesselK_even_of_between`,
  `solutionSet_modifiedSphericalBesselK_even_of_eq_max`,
  `solutionSet_modifiedSphericalBesselK_even_of_lt_max`.
* `k2_example_no_pos_root`, `k2_example_two_neg_roots`,
  `deriv_modifiedSphericalBesselK_two_eq`, `kNegExtrema_two_mem_Ioo`,
  `k2_example_exact_branchInverse_solutions`.
* `kBranchInterval`, `kBranchInterval_def`, `kActiveBranches`, `kActiveBranches_def`,
  `iUnion_kBranchInterval`, `pairwise_disjoint_kBranchInterval`, `injOn_kBranchInterval`,
  `prop4_canonical_branch_solutions`, `prop4_canonical_unique_branch`.

## Source correspondence

* `GeneralizedLambertWAndDottie3.tex` (`arXiv:2207.00707v1`):
  - Section 5, Bullets 4 & 6 (L1237, L1240–1242): `existsUnique_kNegExtrema_of_even`,
    `kNegExtrema`, `solutionSet_modifiedSphericalBesselK_even_*`.
  - Section 5, Proposition 4 (L1304–1325): `kBranchInterval`, `kActiveBranches`,
    `prop4_canonical_branch_solutions`, `prop4_canonical_unique_branch`.
  - Section 5, Worked example (L1361–1380): `k2_example_no_pos_root`,
    `k2_example_two_neg_roots`, `kNegExtrema_two_mem_Ioo`,
    `k2_example_exact_branchInverse_solutions`.

## Formalization Notes

See `Papers/arxiv_2207_00707/Errata.lean` and `README.md`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### Even-`n` unique negative extremum, 3-branch monotonicity,
  and solution counts (Bullets 4 & 6) -/

private lemma modifiedSphericalBesselK_neg_of_even_two_mul :
    ∀ (m : ℕ) {x : ℝ}, x < 0 → modifiedSphericalBesselK (2 * m) x < 0
  | 0, x, hx => by
      rw [Nat.mul_zero, modifiedSphericalBesselK_zero_eq]
      exact mul_neg_of_neg_of_pos (one_div_neg.mpr hx) (Real.exp_pos (-x))
  | m + 1, x, hx => by
      have ih : ∀ y < 0, modifiedSphericalBesselK (2 * m) y < 0 :=
        fun _ hy ↦ modifiedSphericalBesselK_neg_of_even_two_mul m hy
      obtain ⟨a, ha_le, ha_lt⟩ := ((tendsto_atBot.mp
        (tendsto_modifiedSphericalBesselK_atBot (2 * (m + 1)))
        (modifiedSphericalBesselK (2 * (m + 1)) x - 1)).and (eventually_lt_atBot x)).exists
      obtain ⟨b, hb_le, hb_mem⟩ := ((tendsto_atBot.mp
        (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even (even_two_mul (m + 1)))
        (modifiedSphericalBesselK (2 * (m + 1)) x - 1)).and (Ioo_mem_nhdsLT hx)).exists
      obtain ⟨c, hc_Ioo, hloc, hc_ge⟩ := exists_interior_isMaxOn_Icc ha_lt hb_mem.1 hb_mem.2
        (by linarith) (by linarith)
      have hc_lt0 : c < 0 := lt_trans hc_Ioo.2 hb_mem.2
      refine lt_of_le_of_lt hc_ge ?_
      by_contra hnonneg
      push Not at hnonneg
      have hd_succ := deriv_modifiedSphericalBesselK_succ (2 * m + 1) hc_lt0.ne
      have heq_idx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [heq_idx, hloc.deriv_eq_zero] at hd_succ
      have hk2m1 : 0 ≤ modifiedSphericalBesselK (2 * m + 1) c := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg
          (div_neg_of_pos_of_neg (by positivity : (0 : ℝ) < (2 * m + 1 : ℕ) + 2) hc_lt0).le hnonneg]
      have hrec := modifiedSphericalBesselK_add_two (2 * m) hc_lt0.ne
      rw [heq_idx] at hrec
      have hk2m := ih c hc_lt0
      nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (div_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ) + 3) hc_lt0).le
        hk2m1]

/-- For every even `n` and `x < 0`, `k_n(x) < 0`. -/
theorem modifiedSphericalBesselK_neg_of_even_of_neg {n : ℕ} (hn : Even n) {x : ℝ} (hx : x < 0) :
    modifiedSphericalBesselK n x < 0 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul]
  exact modifiedSphericalBesselK_neg_of_even_two_mul m hx

/-- **Section 5, Bullet 4 (`L1237, L1242`)**: for every even `n`, `k_n` has a unique critical
point `x < 0` on `(-∞, 0)`. -/
theorem existsUnique_kNegExtrema_of_even {n : ℕ} (hn : Even n) :
    ∃! x : ℝ, x < 0 ∧ deriv (modifiedSphericalBesselK n) x = 0 := by
  obtain ⟨a, ha_le, ha_lt⟩ := ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n)
    (modifiedSphericalBesselK n (-1) - 1)).and (eventually_lt_atBot (-1 : ℝ))).exists
  obtain ⟨b, hb_le, hb_mem⟩ := ((tendsto_atBot.mp
    (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even hn)
    (modifiedSphericalBesselK n (-1) - 1)).and (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0))).exists
  obtain ⟨x₀, hx₀_Ioo, hloc₀, _⟩ := exists_interior_isMaxOn_Icc ha_lt hb_mem.1 hb_mem.2
    (by linarith) (by linarith)
  have hx₀_lt0 : x₀ < 0 := lt_trans hx₀_Ioo.2 hb_mem.2
  refine ⟨x₀, ⟨hx₀_lt0, hloc₀.deriv_eq_zero⟩, ?_⟩
  rintro y ⟨hy_lt0, hy_deriv⟩
  by_contra hne
  have hno_pair : ∀ p q : ℝ, p < q → q < 0 →
      deriv (modifiedSphericalBesselK n) p = 0 →
      deriv (modifiedSphericalBesselK n) q = 0 → False := by
    intro p q hpq hq0 hdp hdq
    have hcurv_neg : ∀ z < 0, deriv (modifiedSphericalBesselK n) z = 0 →
        deriv (deriv (modifiedSphericalBesselK n)) z < 0 := fun z hz hdz ↦ by
      rw [deriv_deriv_modifiedSphericalBesselK_eq_of_deriv_eq_zero hz.ne hdz]
      exact mul_neg_of_pos_of_neg (by positivity)
        (modifiedSphericalBesselK_neg_of_even_of_neg hn hz)
    obtain ⟨_, ⟨v, hv, hfv⟩⟩ := modifiedSphericalBesselK_exists_lt_both_of_deriv2_neg
      (lt_trans hpq hq0) hdp (hcurv_neg p (lt_trans hpq hq0) hdp) (sub_pos.mpr hpq)
    obtain ⟨⟨u, hu, hfu⟩, _⟩ := modifiedSphericalBesselK_exists_lt_both_of_deriv2_neg
      hq0 hdq (hcurv_neg q hq0 hdq) (sub_pos.mpr hpq)
    have hv_lt_q : v < q := lt_of_lt_of_le hv.2 (by linarith [min_le_right (0 : ℝ) (p + (q - p))])
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨p, left_mem_Icc.mpr hpq.le⟩
      (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hq0)
    have hm_ne_p : m ≠ p := fun h ↦ by
      have hle : modifiedSphericalBesselK n m ≤ modifiedSphericalBesselK n v :=
        hm_min ⟨hv.1.le, hv_lt_q.le⟩
      rw [h] at hle
      linarith
    have hm_ne_q : m ≠ q := fun h ↦ by
      have hle : modifiedSphericalBesselK n m ≤ modifiedSphericalBesselK n u :=
        hm_min ⟨(by linarith [hu.1] : p ≤ u), hu.2.le⟩
      rw [h] at hle
      linarith
    have hm_Ioo : m ∈ Ioo p q :=
      ⟨lt_of_le_of_ne hm_mem.1 hm_ne_p.symm, lt_of_le_of_ne hm_mem.2 hm_ne_q⟩
    have hm_lt0 : m < 0 := lt_trans hm_Ioo.2 hq0
    have hloc_m := hm_min.isLocalMin (Icc_mem_nhds hm_Ioo.1 hm_Ioo.2)
    have hd2 := modifiedSphericalBesselK_deriv2_nonneg_of_isLocalMin hm_lt0 hloc_m
    linarith [hcurv_neg m hm_lt0 hloc_m.deriv_eq_zero]
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · exact hno_pair y x₀ hyx hx₀_lt0 hy_deriv hloc₀.deriv_eq_zero
  · exact hno_pair x₀ y hxy hy_lt0 hloc₀.deriv_eq_zero hy_deriv

/-- For even `n`, the unique negative local maximum abscissa `x_{n, -1} < 0` of `k_n` on
`(-∞, 0)`. -/
def kNegExtrema (n : ℕ) (hn : Even n) : ℝ :=
  Classical.choose (existsUnique_kNegExtrema_of_even hn)

/-- The extremum `kNegExtrema n hn` is strictly negative. -/
theorem kNegExtrema_lt_zero {n : ℕ} (hn : Even n) : kNegExtrema n hn < 0 :=
  (Classical.choose_spec (existsUnique_kNegExtrema_of_even hn)).1.1

/-- The derivative of `k_n` vanishes at `kNegExtrema n hn`. -/
theorem deriv_modifiedSphericalBesselK_kNegExtrema {n : ℕ} (hn : Even n) :
    deriv (modifiedSphericalBesselK n) (kNegExtrema n hn) = 0 :=
  (Classical.choose_spec (existsUnique_kNegExtrema_of_even hn)).1.2

/-- Uniqueness of the negative critical point `kNegExtrema n hn` for even `n`. -/
theorem kNegExtrema_eq_of_deriv_eq_zero {n : ℕ} (hn : Even n) {x : ℝ} (hx : x < 0)
    (hderiv : deriv (modifiedSphericalBesselK n) x = 0) :
    x = kNegExtrema n hn :=
  (Classical.choose_spec (existsUnique_kNegExtrema_of_even hn)).2 x ⟨hx, hderiv⟩

/-- The maximum value `k_n(kNegExtrema n hn)` is strictly negative. -/
theorem modifiedSphericalBesselK_kNegExtrema_neg {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselK n (kNegExtrema n hn) < 0 :=
  modifiedSphericalBesselK_neg_of_even_of_neg hn (kNegExtrema_lt_zero hn)

private lemma deriv_modifiedSphericalBesselK_pos_of_lt_kNegExtrema {n : ℕ} (hn : Even n) {x : ℝ}
    (hx : x < kNegExtrema n hn) : 0 < deriv (modifiedSphericalBesselK n) x := by
  set x₀ := kNegExtrema n hn
  have hx₀ : x₀ < 0 := kNegExtrema_lt_zero hn
  obtain ⟨a, ha_le, ha_lt⟩ := ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n)
    (modifiedSphericalBesselK n x₀ - 1)).and (eventually_lt_atBot x₀)).exists
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (modifiedSphericalBesselK n)
    (deriv (modifiedSphericalBesselK n)) ha_lt
    (continuousOn_k_of_neg n fun _ ht ↦ ht.2.trans_lt hx₀)
    (fun _ ht ↦ hasDerivAt_k_neg n (ht.2.trans hx₀))
  have hdc : 0 < deriv (modifiedSphericalBesselK n) c := by
    rw [hsl]
    exact div_pos (sub_pos.mpr (by linarith)) (sub_pos.mpr ha_lt)
  exact (deriv_modifiedSphericalBesselK_same_sign_on_Ioo (a := min x a - 1) (b := x₀) hx₀.le
    (fun _ ht hdz ↦ ht.2.ne (kNegExtrema_eq_of_deriv_eq_zero hn (lt_trans ht.2 hx₀) hdz))
    ⟨by linarith [min_le_right x a, hc.1], hc.2⟩ ⟨by linarith [min_le_left x a], hx⟩).mp hdc

private lemma deriv_modifiedSphericalBesselK_neg_of_gt_kNegExtrema {n : ℕ} (hn : Even n) {x : ℝ}
    (hx : x ∈ Ioo (kNegExtrema n hn) 0) : deriv (modifiedSphericalBesselK n) x < 0 := by
  set x₀ := kNegExtrema n hn
  have hx₀ : x₀ < 0 := kNegExtrema_lt_zero hn
  obtain ⟨b, hb_le, hb_mem⟩ := ((tendsto_atBot.mp
    (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even hn)
    (modifiedSphericalBesselK n x₀ - 1)).and (Ioo_mem_nhdsLT hx₀)).exists
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (modifiedSphericalBesselK n)
    (deriv (modifiedSphericalBesselK n)) hb_mem.1
    (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hb_mem.2)
    (fun _ ht ↦ hasDerivAt_k_neg n (lt_trans ht.2 hb_mem.2))
  have hdc_neg : deriv (modifiedSphericalBesselK n) c < 0 := by
    rw [hsl]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hb_mem.1)
  by_contra hge
  push Not at hge
  have hgt_x : 0 < deriv (modifiedSphericalBesselK n) x :=
    lt_of_le_of_ne hge fun h ↦ hx.1.ne' (kNegExtrema_eq_of_deriv_eq_zero hn hx.2 h.symm)
  have hpos_c := (deriv_modifiedSphericalBesselK_same_sign_on_Ioo le_rfl
    (fun _ ht hdz ↦ ht.1.ne' (kNegExtrema_eq_of_deriv_eq_zero hn ht.2 hdz))
    ⟨hc.1, lt_trans hc.2 hb_mem.2⟩ hx).mpr hgt_x
  linarith

/-- **Section 5, Bullet 4 (`L1237`)**: for even `n`, `k_n` is strictly increasing on
`(-∞, kNegExtrema n hn]` (branch `b = -1`). -/
theorem modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema {n : ℕ} (hn : Even n) :
    StrictMonoOn (modifiedSphericalBesselK n) (Iic (kNegExtrema n hn)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _)
    (continuousOn_k_of_neg n fun _ hx ↦ lt_of_le_of_lt hx (kNegExtrema_lt_zero hn))
    fun _ hx ↦ by
      rw [interior_Iic] at hx
      exact deriv_modifiedSphericalBesselK_pos_of_lt_kNegExtrema hn hx

/-- **Section 5, Bullet 4 (`L1237`)**: for even `n`, `k_n` is strictly decreasing on
`[kNegExtrema n hn, 0)` (branch `b = 0`). -/
theorem modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema {n : ℕ} (hn : Even n) :
    StrictAntiOn (modifiedSphericalBesselK n) (Ico (kNegExtrema n hn) 0) :=
  strictAntiOn_of_deriv_neg (convex_Ico _ 0)
    (continuousOn_k_of_neg n fun _ hx ↦ hx.2)
    fun _ hx ↦ by
      rw [interior_Ico] at hx
      exact deriv_modifiedSphericalBesselK_neg_of_gt_kNegExtrema hn hx

private lemma modifiedSphericalBesselK_image_Iic_kNegExtrema {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselK n '' Iic (kNegExtrema n hn) =
      Iic (modifiedSphericalBesselK n (kNegExtrema n hn)) := by
  set x₀ := kNegExtrema n hn
  ext c₀
  simp only [mem_image, mem_Iic]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema hn).monotoneOn hx le_rfl hx
  rcases eq_or_lt_of_le hc₀ with rfl | hlt
  · exact ⟨x₀, le_rfl, rfl⟩
  · obtain ⟨a, ha_le, ha_lt⟩ := ((tendsto_atBot.mp (tendsto_modifiedSphericalBesselK_atBot n)
      (c₀ - 1)).and (eventually_lt_atBot x₀)).exists
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc ha_lt.le
      (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 (kNegExtrema_lt_zero hn))
      ⟨(by linarith : modifiedSphericalBesselK n a ≤ c₀), hlt.le⟩
    exact ⟨x, hx.2, hxeq⟩

private lemma modifiedSphericalBesselK_image_Ioo_kNegExtrema {n : ℕ} (hn : Even n) :
    modifiedSphericalBesselK n '' Ioo (kNegExtrema n hn) 0 =
      Iio (modifiedSphericalBesselK n (kNegExtrema n hn)) := by
  set x₀ := kNegExtrema n hn
  have hx₀ : x₀ < 0 := kNegExtrema_lt_zero hn
  ext c₀
  simp only [mem_image, mem_Ioo, mem_Iio]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hn
      ⟨le_rfl, hx₀⟩ ⟨hx.1.le, hx.2⟩ hx.1
  obtain ⟨b, hb_le, hb_mem⟩ := ((tendsto_atBot.mp
    (tendsto_modifiedSphericalBesselK_nhdsLT_zero_of_even hn) (c₀ - 1)).and
    (Ioo_mem_nhdsLT hx₀)).exists
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' hb_mem.1.le
    (continuousOn_k_of_neg n fun _ ht ↦ lt_of_le_of_lt ht.2 hb_mem.2)
    ⟨(by linarith : modifiedSphericalBesselK n b ≤ c₀), hc₀.le⟩
  have hx_gt : x₀ < x := lt_of_le_of_ne hx.1 fun h ↦ by subst h; linarith
  exact ⟨x, ⟨hx_gt, lt_of_le_of_lt hx.2 hb_mem.2⟩, hxeq⟩

/-- **Section 5, Bullet 6 (`L1240–1242`, `c₀ > 0`)**: for even `n` and `c₀ > 0`, `k_n(x) = c₀`
has the unique nonzero solution `branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀ > 0` on
branch `1`. -/
theorem solutionSet_modifiedSphericalBesselK_even_of_pos {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : 0 < c₀) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} =
      {branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀} ∧
      0 < branchInverse (modifiedSphericalBesselK n) (Ioi 0) c₀ := by
  have hc_pos : c₀ ∈ modifiedSphericalBesselK n '' Ioi 0 := by
    rw [modifiedSphericalBesselK_image_Ioi n]
    exact hc
  refine ⟨?_, branchInverse_mem hc_pos⟩
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨(branchInverse_mem hc_pos).ne', apply_branchInverse hc_pos⟩⟩
  rintro ⟨hx0, hxeq⟩
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · linarith [modifiedSphericalBesselK_neg_of_even_of_neg hn hxneg]
  · exact ((branchInverse_eq_iff_of_strictAntiOn
      (modifiedSphericalBesselK_strictAntiOn_Ioi n) hc_pos hxpos).mpr hxeq).symm

/-- **Section 5, Bullet 6 (`L1240–1242`, `k_n(x_{n,-1}) < c₀ ≤ 0`)**: for even `n` and
`modifiedSphericalBesselK n (kNegExtrema n hn) < c₀ ≤ 0`, `k_n(x) = c₀` has no nonzero real
solution. -/
theorem solutionSet_modifiedSphericalBesselK_even_of_between {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc₁ : modifiedSphericalBesselK n (kNegExtrema n hn) < c₀) (hc₂ : c₀ ≤ 0) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hx0 hxeq
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · rcases le_total x (kNegExtrema n hn) with hle | hge
    · have := (modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema hn).monotoneOn hle le_rfl hle
      linarith
    · have := (modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hn).antitoneOn
        ⟨le_rfl, kNegExtrema_lt_zero hn⟩ ⟨hge, hxneg⟩ hge
      linarith
  · linarith [modifiedSphericalBesselK_pos_of_pos n hxpos]

/-- **Section 5, Bullet 6 (`L1240–1242`, `c₀ = k_n(x_{n,-1})`)**: for even `n` and
`c₀ = modifiedSphericalBesselK n (kNegExtrema n hn)`, `k_n(x) = c₀` has the unique nonzero
solution `kNegExtrema n hn` on branch `-1`. -/
theorem solutionSet_modifiedSphericalBesselK_even_of_eq_max {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : c₀ = modifiedSphericalBesselK n (kNegExtrema n hn)) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} = {kNegExtrema n hn} := by
  subst hc
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨(kNegExtrema_lt_zero hn).ne, rfl⟩⟩
  rintro ⟨hx0, hxeq⟩
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · rcases lt_trichotomy x (kNegExtrema n hn) with hlt | rfl | hgt
    · have := modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema hn hlt.le le_rfl hlt
      linarith
    · rfl
    · have := modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hn
        ⟨le_rfl, kNegExtrema_lt_zero hn⟩ ⟨hgt.le, hxneg⟩ hgt
      linarith
  · linarith [modifiedSphericalBesselK_pos_of_pos n hxpos,
      modifiedSphericalBesselK_kNegExtrema_neg hn]

/-- **Section 5, Bullet 6 (`L1240–1242`, `c₀ < k_n(x_{n,-1})`)**: for even `n` and
`c₀ < modifiedSphericalBesselK n (kNegExtrema n hn)`, `k_n(x) = c₀` has two distinct nonzero
solutions on branches `-1` (`Iic (kNegExtrema n hn)`) and `0` (`Ioo (kNegExtrema n hn) 0`). -/
theorem solutionSet_modifiedSphericalBesselK_even_of_lt_max {n : ℕ} (hn : Even n) {c₀ : ℝ}
    (hc : c₀ < modifiedSphericalBesselK n (kNegExtrema n hn)) :
    {x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK n x = c₀} =
      {branchInverse (modifiedSphericalBesselK n) (Iic (kNegExtrema n hn)) c₀,
        branchInverse (modifiedSphericalBesselK n) (Ioo (kNegExtrema n hn) 0) c₀} ∧
      branchInverse (modifiedSphericalBesselK n) (Iic (kNegExtrema n hn)) c₀ <
        kNegExtrema n hn ∧
      branchInverse (modifiedSphericalBesselK n) (Ioo (kNegExtrema n hn) 0) c₀ ∈
        Ioo (kNegExtrema n hn) 0 := by
  have hc_m1 : c₀ ∈ modifiedSphericalBesselK n '' Iic (kNegExtrema n hn) := by
    rw [modifiedSphericalBesselK_image_Iic_kNegExtrema hn]
    exact hc.le
  have hc_0 : c₀ ∈ modifiedSphericalBesselK n '' Ioo (kNegExtrema n hn) 0 := by
    rw [modifiedSphericalBesselK_image_Ioo_kNegExtrema hn]
    exact hc
  have hr1_lt : branchInverse (modifiedSphericalBesselK n) (Iic (kNegExtrema n hn)) c₀ <
      kNegExtrema n hn := lt_of_le_of_ne (branchInverse_mem hc_m1) fun h ↦ by
    have heq := apply_branchInverse hc_m1
    rw [h] at heq
    linarith
  have hr2_mem : branchInverse (modifiedSphericalBesselK n) (Ioo (kNegExtrema n hn) 0) c₀ ∈
      Ioo (kNegExtrema n hn) 0 := branchInverse_mem hc_0
  have hanti_Ioo :=
    (modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hn).mono Ioo_subset_Ico_self
  refine ⟨?_, hr1_lt, hr2_mem⟩
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx0, hxeq⟩
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · rcases le_or_gt x (kNegExtrema n hn) with hle | hgt
      · exact Or.inl ((branchInverse_eq_iff_of_strictMonoOn
          (modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema hn) hc_m1 hle).mpr hxeq).symm
      · exact Or.inr ((branchInverse_eq_iff_of_strictAntiOn hanti_Ioo hc_0 ⟨hgt, hxneg⟩).mpr
          hxeq).symm
    · linarith [modifiedSphericalBesselK_pos_of_pos n hxpos,
        modifiedSphericalBesselK_kNegExtrema_neg hn]
  · rintro (rfl | rfl)
    · exact ⟨(lt_trans hr1_lt (kNegExtrema_lt_zero hn)).ne, apply_branchInverse hc_m1⟩
    · exact ⟨hr2_mem.2.ne, apply_branchInverse hc_0⟩

/-! ### Worked example (`n = 2`, Section 5, L1361–1380) -/

/-- **Worked Example (`n = 2`, L1361–1380)**: the target constant
`c₀ = 3 / (3 log 2 - π)` is strictly negative, so `(1/x + 3/x^2 + 3/x^3) e^{-x} = c₀` has no
positive real solution (no solution on branch `b = 1`). -/
theorem k2_example_no_pos_root :
    let c₀ : ℝ := 3 / (3 * Real.log 2 - Real.pi)
    c₀ < 0 ∧ ∀ x : ℝ, 0 < x →
      (1 / x + 3 / x ^ 2 + 3 / x ^ 3) * Real.exp (-x) ≠ c₀ := by
  intro c₀
  have hlog : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hden : 3 * Real.log 2 - Real.pi < 0 := by linarith
  have hc₀ : c₀ < 0 := div_neg_of_pos_of_neg (by norm_num) hden
  refine ⟨hc₀, fun x hx heq ↦ ?_⟩
  have heq' : modifiedSphericalBesselK 2 x = c₀ := by
    rw [modifiedSphericalBesselK_two_eq hx.ne']
    linarith
  linarith [modifiedSphericalBesselK_pos_of_pos 2 hx]

/-- **Worked Example (`n = 2`, L1361–1380)**: `(1/x + 3/x^2 + 3/x^3) e^{-x} = 3 / (3 log 2 - π)`
admits two negative real solutions: one in `(-∞, -1.78324]` (branch `b = -1`) and one in
`(-1.78324, 0)` (branch `b = 0`). -/
theorem k2_example_two_neg_roots :
    let c₀ : ℝ := 3 / (3 * Real.log 2 - Real.pi)
    (∃ x₁ ∈ Iic (-1.78324 : ℝ),
      (1 / x₁ + 3 / x₁ ^ 2 + 3 / x₁ ^ 3) * Real.exp (-x₁) = c₀) ∧
    (∃ x₂ ∈ Ioo (-1.78324 : ℝ) 0,
      (1 / x₂ + 3 / x₂ ^ 2 + 3 / x₂ ^ 3) * Real.exp (-x₂) = c₀) := by
  intro c₀
  have hlog_gt : (0.69 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (0.69 : ℝ) < 2 := by
      have h13 : (Real.exp (0.69 : ℝ)) ^ 13 = Real.exp 8.97 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he9 : Real.exp 8.97 < 8192 := by
        have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
        have hpow : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 := by gcongr
        have hexp9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
          rw [← Real.exp_nat_mul]
          norm_num
        calc Real.exp 8.97 < Real.exp 9 := Real.exp_lt_exp.mpr (by norm_num)
          _ = (Real.exp 1) ^ 9 := hexp9
          _ < (2.7182818286 : ℝ) ^ 9 := hpow
          _ < 8192 := by norm_num
      have h2_13 : (2 : ℝ) ^ 13 = 8192 := by norm_num
      by_contra! hge
      have hpow : (2 : ℝ) ^ 13 ≤ (Real.exp (0.69 : ℝ)) ^ 13 :=
        pow_le_pow_left₀ (by norm_num) hge 13
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hlog_lt : Real.log 2 < (0.70 : ℝ) := by
    have h2 : (2 : ℝ) < Real.exp (0.70 : ℝ) := by
      have h10 : (2 : ℝ) ^ 10 < (Real.exp (0.70 : ℝ)) ^ 10 := by
        rw [← Real.exp_nat_mul]
        have he7 : (1024 : ℝ) < Real.exp 7 := by
          have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have hpow : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := by gcongr
          calc (1024 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
            _ < (Real.exp 1) ^ 7 := hpow
            _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
        have h2_10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
        have h7_eq : ((10 : ℕ) : ℝ) * 0.70 = 7 := by norm_num
        rw [h7_eq]
        linarith
      by_contra! hle
      have hpow : (Real.exp (0.70 : ℝ)) ^ 10 ≤ (2 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle 10
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hc₀_gt : (-2.89 : ℝ) < c₀ := by
    have hden_lt : 3 * Real.log 2 - Real.pi < -1.0415 := by linarith
    have hden_gt : -1.0716 < 3 * Real.log 2 - Real.pi := by linarith
    dsimp [c₀]
    rw [lt_div_iff_of_neg (by linarith)]
    nlinarith
  have hc₀_lt : c₀ < (-2.79 : ℝ) := by
    have hden_lt : 3 * Real.log 2 - Real.pi < -1.0415 := by linarith
    have hden_gt : -1.0716 < 3 * Real.log 2 - Real.pi := by linarith
    dsimp [c₀]
    rw [div_lt_iff_of_neg (by linarith)]
    nlinarith
  have hcont : ContinuousOn (modifiedSphericalBesselK 2) (Icc (-4 : ℝ) (-0.5 : ℝ)) := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.2]
    exact (hasDerivAt_modifiedSphericalBesselK 2 hx0).continuousAt.continuousWithinAt
  have hk_left : modifiedSphericalBesselK 2 (-4 : ℝ) < c₀ := by
    have hm4 : (-4 : ℝ) ≠ 0 := by norm_num
    rw [modifiedSphericalBesselK_two_eq hm4]
    have he4 : (54 : ℝ) < Real.exp 4 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      calc (54 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := hpow
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hq : 3 / (-4 : ℝ) ^ 3 + 3 / (-4 : ℝ) ^ 2 + 1 / (-4 : ℝ) = -7 / 64 := by norm_num
    rw [show -(-4 : ℝ) = 4 by norm_num, hq]
    linarith
  have hk_mid : c₀ < modifiedSphericalBesselK 2 (-1.78324 : ℝ) := by
    have hmid : (-1.78324 : ℝ) ≠ 0 := by norm_num
    rw [modifiedSphericalBesselK_two_eq hmid]
    have he2 : Real.exp 1.78324 < (7.4 : ℝ) := by
      have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have hpow : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by gcongr
      calc Real.exp 1.78324 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        _ = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (2.7182818286 : ℝ) ^ 2 := hpow
        _ < 7.4 := by norm_num
    have hq_gt : (-0.15 : ℝ) <
        3 / (-1.78324 : ℝ) ^ 3 + 3 / (-1.78324 : ℝ) ^ 2 + 1 / (-1.78324 : ℝ) := by norm_num
    have hq_neg :
        3 / (-1.78324 : ℝ) ^ 3 + 3 / (-1.78324 : ℝ) ^ 2 + 1 / (-1.78324 : ℝ) < 0 := by norm_num
    have hexp_pos : 0 < Real.exp (-(-1.78324 : ℝ)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(-1.78324 : ℝ)) < 7.4 := by
      simpa [show -(-1.78324 : ℝ) = 1.78324 by norm_num] using he2
    nlinarith
  have hk_right : modifiedSphericalBesselK 2 (-0.5 : ℝ) < c₀ := by
    have hhalf : (-0.5 : ℝ) ≠ 0 := by norm_num
    rw [modifiedSphericalBesselK_two_eq hhalf]
    have he05 : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith [Real.add_one_le_exp (0.5 : ℝ)]
    have hq : 3 / (-0.5 : ℝ) ^ 3 + 3 / (-0.5 : ℝ) ^ 2 + 1 / (-0.5 : ℝ) = -14 := by norm_num
    rw [show -(-0.5 : ℝ) = 0.5 by norm_num, hq]
    linarith
  obtain ⟨x₁, hx₁Icc, hx₁eq⟩ := intermediate_value_Icc (by norm_num : (-4 : ℝ) ≤ -1.78324)
    (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨hk_left.le, hk_mid.le⟩
  obtain ⟨x₂, hx₂Icc, hx₂eq⟩ := intermediate_value_Icc' (by norm_num : (-1.78324 : ℝ) ≤ -0.5)
    (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨hk_right.le, hk_mid.le⟩
  have hx₁_ne : x₁ ≠ 0 := by linarith [hx₁Icc.2]
  have hx₂_ne : x₂ ≠ 0 := by linarith [hx₂Icc.2]
  have hx₂_gt : (-1.78324 : ℝ) < x₂ := by
    refine lt_of_le_of_ne hx₂Icc.1 ?_
    rintro rfl
    linarith
  refine ⟨⟨x₁, hx₁Icc.2, ?_⟩, ⟨x₂, ⟨hx₂_gt, by linarith [hx₂Icc.2]⟩, ?_⟩⟩
  · rw [modifiedSphericalBesselK_two_eq hx₁_ne] at hx₁eq
    linarith
  · rw [modifiedSphericalBesselK_two_eq hx₂_ne] at hx₂eq
    linarith

/-- Closed form for `deriv (modifiedSphericalBesselK 2) x` on `x ≠ 0`. -/
theorem deriv_modifiedSphericalBesselK_two_eq {x : ℝ} (hx : x ≠ 0) :
    deriv (modifiedSphericalBesselK 2) x =
      -((x ^ 3 + 4 * x ^ 2 + 9 * x + 9) / x ^ 4) * Real.exp (-x) := by
  rw [deriv_modifiedSphericalBesselK 2 hx, modifiedSphericalBesselK_two_eq hx,
    modifiedSphericalBesselK_three_eq hx]
  push_cast
  field_simp [hx]
  ring

/-- Localization of the unique negative local maximum abscissa `kNegExtrema 2` of `k_2` inside
`(-1.78325, -1.78324)`. -/
theorem kNegExtrema_two_mem_Ioo :
    kNegExtrema 2 (by norm_num) ∈ Ioo (-178325 / 100000 : ℝ) (-178324 / 100000 : ℝ) := by
  have hev : Even 2 := by norm_num
  have hda : 0 < deriv (modifiedSphericalBesselK 2) (-178325 / 100000 : ℝ) := by
    rw [deriv_modifiedSphericalBesselK_two_eq (by norm_num)]
    exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (by norm_num) (by norm_num))) (Real.exp_pos _)
  have hdb : deriv (modifiedSphericalBesselK 2) (-178324 / 100000 : ℝ) < 0 := by
    rw [deriv_modifiedSphericalBesselK_two_eq (by norm_num)]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (by norm_num) (by norm_num)))
      (Real.exp_pos _)
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    change kNegExtrema 2 hev ≤ -178325 / 100000 at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 := deriv_modifiedSphericalBesselK_kNegExtrema hev
      rw [heq] at h0
      linarith
    · linarith [deriv_modifiedSphericalBesselK_neg_of_gt_kNegExtrema hev ⟨hlt, by norm_num⟩]
  · by_contra hge
    push Not at hge
    change -178324 / 100000 ≤ kNegExtrema 2 hev at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have h0 := deriv_modifiedSphericalBesselK_kNegExtrema hev
      rw [← heq] at h0
      linarith
    · linarith [deriv_modifiedSphericalBesselK_pos_of_lt_kNegExtrema hev hlt]

/-- **Strengthened Worked Example (`n = 2`, L1374–1380)**: for `c₀ = 3 / (3 log 2 - π)`, every
nonzero real solution to `(1/x + 3/x^2 + 3/x^3) e^{-x} = c₀` equals either
`branchInverse (modifiedSphericalBesselK 2) (Iic (kNegExtrema 2 _)) c₀` (`≤ -1.78324`, branch `-1`)
or `branchInverse (modifiedSphericalBesselK 2) (Ioo (kNegExtrema 2 _) 0) c₀` (`∈ (-1.78324, 0)`,
branch `0`), and both are distinct solutions. -/
theorem k2_example_exact_branchInverse_solutions :
    let c₀ : ℝ := 3 / (3 * Real.log 2 - Real.pi)
    let r₁ : ℝ :=
      branchInverse (modifiedSphericalBesselK 2) (Iic (kNegExtrema 2 (by norm_num))) c₀
    let r₂ : ℝ :=
      branchInverse (modifiedSphericalBesselK 2) (Ioo (kNegExtrema 2 (by norm_num)) 0) c₀
    r₁ ≤ -1.78324 ∧ r₂ ∈ Ioo (-1.78324 : ℝ) 0 ∧ r₁ ≠ r₂ ∧
      ∀ x : ℝ, x ≠ 0 →
        ((1 / x + 3 / x ^ 2 + 3 / x ^ 3) * Real.exp (-x) = c₀ ↔ x = r₁ ∨ x = r₂) := by
  intro c₀ r₁ r₂
  have hev : Even 2 := by norm_num
  obtain ⟨_, x₂, hx₂, hx₂eq⟩ := k2_example_two_neg_roots
  have hk2_x₂ : modifiedSphericalBesselK 2 x₂ = c₀ := by
    rw [modifiedSphericalBesselK_two_eq hx₂.2.ne]
    linarith
  have hmax_lt : kNegExtrema 2 hev < -1.78324 := by linarith [kNegExtrema_two_mem_Ioo.2]
  have hx₂_gt_max : kNegExtrema 2 hev < x₂ := lt_trans hmax_lt hx₂.1
  have hc₀_lt_max : c₀ < modifiedSphericalBesselK 2 (kNegExtrema 2 hev) := by
    rw [← hk2_x₂]
    exact modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hev
      ⟨le_rfl, kNegExtrema_lt_zero hev⟩ ⟨hx₂_gt_max.le, hx₂.2⟩ hx₂_gt_max
  obtain ⟨hsol_set, hr₁_lt_max, hr₂_mem_max⟩ :=
    solutionSet_modifiedSphericalBesselK_even_of_lt_max hev hc₀_lt_max
  have hr₂_eq_x₂ : r₂ = x₂ :=
    (branchInverse_eq_iff_of_strictAntiOn
      ((modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hev).mono Ioo_subset_Ico_self)
      ⟨x₂, ⟨hx₂_gt_max, hx₂.2⟩, hk2_x₂⟩ ⟨hx₂_gt_max, hx₂.2⟩).mpr hk2_x₂
  refine ⟨(lt_trans hr₁_lt_max hmax_lt).le, hr₂_eq_x₂ ▸ hx₂,
    ne_of_lt (lt_trans hr₁_lt_max hr₂_mem_max.1), fun x hx0 ↦ ?_⟩
  have hmem_iff : x ∈ ({x : ℝ | x ≠ 0 ∧ modifiedSphericalBesselK 2 x = c₀} : Set ℝ) ↔
      x ∈ ({r₁, r₂} : Set ℝ) := by rw [hsol_set]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hmem_iff
  rw [modifiedSphericalBesselK_two_eq hx0] at hmem_iff
  exact ⟨fun heq ↦ hmem_iff.mp ⟨hx0, by linarith⟩,
    fun hor ↦ by have h := (hmem_iff.mpr hor).2; linarith⟩

/-! ### Canonical branch partition and Proposition 4 instantiation -/

/-- Canonical branch interval of `modifiedSphericalBesselK n` on `ℝ \ {0}` indexed by `b : ℤ`:
for even `n`, branches `-1, 0, 1` are `(-∞, kNegExtrema n hn]`, `(kNegExtrema n hn, 0)`, and
`(0, ∞)`; for odd `n`, branches `0, 1` are `(-∞, 0)` and `(0, ∞)`. -/
def kBranchInterval (n : ℕ) (b : ℤ) : Set ℝ :=
  if hn : Even n then
    if b = -1 then Iic (kNegExtrema n hn)
    else if b = 0 then Ioo (kNegExtrema n hn) 0
    else if b = 1 then Ioi 0
    else ∅
  else
    if b = 0 then Iio 0 else if b = 1 then Ioi 0 else ∅

/-- Definitional unfolding of `kBranchInterval`. -/
theorem kBranchInterval_def (n : ℕ) (b : ℤ) :
    kBranchInterval n b =
      if hn : Even n then
        if b = -1 then Iic (kNegExtrema n hn)
        else if b = 0 then Ioo (kNegExtrema n hn) 0
        else if b = 1 then Ioi 0
        else ∅
      else if b = 0 then Iio 0 else if b = 1 then Ioi 0 else ∅ := by
  unfold kBranchInterval; rfl

/-- Active real branch indices of `modifiedSphericalBesselK n`: `{-1, 0, 1}` when `n` is even,
and `{0, 1}` when `n` is odd. -/
def kActiveBranches (n : ℕ) : Set ℤ :=
  if Even n then {-1, 0, 1} else {0, 1}

/-- Definitional unfolding of `kActiveBranches`. -/
theorem kActiveBranches_def (n : ℕ) :
    kActiveBranches n = if Even n then {-1, 0, 1} else {0, 1} := by
  unfold kActiveBranches; rfl

private lemma kBranchInterval_eq_empty_of_not_mem {n : ℕ} {b : ℤ} (hb : b ∉ kActiveBranches n) :
    kBranchInterval n b = ∅ := by
  unfold kActiveBranches at hb; unfold kBranchInterval
  split_ifs at hb ⊢ <;> simp_all

/-- The canonical branch intervals `kBranchInterval n b` cover `ℝ \ {0}` for every `n : ℕ`. -/
theorem iUnion_kBranchInterval (n : ℕ) :
    ({x : ℝ | x ≠ 0} : Set ℝ) ⊆ ⋃ b : ℤ, kBranchInterval n b := by
  intro x hx; simp only [mem_iUnion]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · by_cases hn : Even n
    · rcases le_or_gt x (kNegExtrema n hn) with hle | hgt
      · exact ⟨-1, by simp [kBranchInterval, hn, hle]⟩
      · exact ⟨0, by simp [kBranchInterval, hn, hgt, hx_neg]⟩
    · exact ⟨0, by simp [kBranchInterval, hn, hx_neg]⟩
  · exact ⟨1, by by_cases hn : Even n <;> simp [kBranchInterval, hn, hx_pos]⟩

/-- The canonical branch intervals `kBranchInterval n b` are pairwise disjoint for every
`n : ℕ`. -/
theorem pairwise_disjoint_kBranchInterval (n : ℕ) :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (kBranchInterval n b₁) (kBranchInterval n b₂) := by
  intro b₁ b₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  unfold kBranchInterval at hx₁ hx₂
  by_cases hn : Even n
  · have hx₀ : kNegExtrema n hn < 0 := kNegExtrema_lt_zero hn
    split_ifs at hx₁ hx₂ <;> first
      | exact False.elim hx₁ | exact False.elim hx₂ | exact hne (by omega)
      | (simp only [mem_Iic, mem_Ioo, mem_Ioi] at hx₁ hx₂; linarith)
  · split_ifs at hx₁ hx₂ <;> first
      | exact False.elim hx₁ | exact False.elim hx₂ | exact hne (by omega)
      | (simp only [mem_Iio, mem_Ioi] at hx₁ hx₂; linarith)

/-- `modifiedSphericalBesselK n` is injective on each canonical branch interval
`kBranchInterval n b` for every `n : ℕ` and `b : ℤ`. -/
theorem injOn_kBranchInterval (n : ℕ) (b : ℤ) :
    Set.InjOn (modifiedSphericalBesselK n) (kBranchInterval n b) := by
  unfold kBranchInterval
  split_ifs with hn hbm1 hb0 hb1 hb0' hb1'
  · exact (modifiedSphericalBesselK_strictMonoOn_Iic_kNegExtrema hn).injOn
  · exact ((modifiedSphericalBesselK_strictAntiOn_Ico_kNegExtrema hn).mono
      Ioo_subset_Ico_self).injOn
  · exact (modifiedSphericalBesselK_strictAntiOn_Ioi n).injOn
  · exact Set.injOn_empty _
  · exact (modifiedSphericalBesselK_strictMonoOn_Iio_of_odd
      (Nat.not_even_iff_odd.mp hn)).injOn
  · exact (modifiedSphericalBesselK_strictAntiOn_Ioi n).injOn
  · exact Set.injOn_empty _

/-- **Proposition 4 (, Eq. 22) canonical branch characterization**: for
every `n : ℕ` and `x ≠ 0`, `q_n(x) e^{-x} = c₀` holds if and only if there is an active branch
`b ∈ kActiveBranches n` with `c₀ ∈ modifiedSphericalBesselK n '' kBranchInterval n b` and
`x = branchInverse (modifiedSphericalBesselK n) (kBranchInterval n b) c₀`. -/
theorem prop4_canonical_branch_solutions (n : ℕ) {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (modifiedSphericalBesselKPoly n) x * Real.exp (-x) = c₀ ↔
      ∃ b ∈ kActiveBranches n,
        c₀ ∈ modifiedSphericalBesselK n '' kBranchInterval n b ∧
          x = branchInverse (modifiedSphericalBesselK n) (kBranchInterval n b) c₀ := by
  rw [prop4_branch_solutions n (iUnion_kBranchInterval n) (injOn_kBranchInterval n) hx]
  refine ⟨?_, fun ⟨b, _, hc₀, h⟩ ↦ ⟨b, hc₀, h⟩⟩
  rintro ⟨b, hc₀, rfl⟩
  by_cases hb : b ∈ kActiveBranches n
  · exact ⟨b, hb, hc₀, rfl⟩
  · rw [kBranchInterval_eq_empty_of_not_mem hb, image_empty] at hc₀; exact False.elim hc₀

/-- Uniqueness of the canonical branch index `b : ℤ` representing a solution via
`branchInverse (modifiedSphericalBesselK n) (kBranchInterval n b) c₀`. -/
theorem prop4_canonical_unique_branch (n : ℕ) {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ modifiedSphericalBesselK n '' kBranchInterval n b₁)
    (hc₂ : c₀ ∈ modifiedSphericalBesselK n '' kBranchInterval n b₂)
    (heq : branchInverse (modifiedSphericalBesselK n) (kBranchInterval n b₁) c₀ =
      branchInverse (modifiedSphericalBesselK n) (kBranchInterval n b₂) c₀) :
    b₁ = b₂ :=
  unique_branch_of_pairwise_disjoint (pairwise_disjoint_kBranchInterval n) hc₁ hc₂ heq

end Papers.arxiv_2207_00707

