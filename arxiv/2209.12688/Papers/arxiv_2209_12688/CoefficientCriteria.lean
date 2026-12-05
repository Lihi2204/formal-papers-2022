module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Obradovic, N. Tuneski, "Univalency of
   certain transform of univalent functions", arXiv:2209.12688,
   https://arxiv.org/abs/2209.12688. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12688.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coefficient Criteria and Class $\mathcal{S}^+$ Transform Radius (`arXiv:2209.12688`)

This module formalizes the sufficient Taylor coefficient criterion for bounded turning,
starlikeness, and membership in $\mathcal{U}$, the exact inverse-coefficient characterization of
the class $\mathcal{S}^+$, and the sharp radius of membership in $\mathcal{U}$ for the
Obradović–Tuneski transform $g(z) = ((z / f(z)) - 1) / (-a_2)$ when $f \in \mathcal{S}^+$ from
M. Obradović and N. Tuneski, *"Univalency of certain transform of univalent functions"*
(`arXiv:2209.12688`, proved under standard Lean axioms).

## Main declarations

* `lemma1_boundedTurning`, `lemma1_logDeriv_sub_one_lt`, `lemma1_starlike`,
  `lemma1_isAksentievClassU`, `lemma1`: under $\sum_{n=2}^\infty n |a_n| \le 1$, any
  $f \in \mathcal{A}$ satisfies $|f'(z) - 1| < 1$, $|z f'(z) / f(z) - 1| < 1$ (so
  $f \in \mathcal{S}^\star$), and $f \in \mathcal{U}$ on $\mathbb{D}$.
* `isClassSPlus_coeff_sum_le_one`, `isClassSPlus_of_coeff_sum_le_one`,
  `isClassSPlus_iff_coeff_sum_le_one`: characterization
  $f \in \mathcal{S}^+ \iff \sum_{n=2}^\infty (n - 1) b_n \le 1$.
* `theorem2`: for $f \in \mathcal{S}^+$ with $a_2 \ne 0$, the transform
  $g = \mathrm{obradovicTuneskiTransform}\ f$ belongs to $\mathcal{U}$ on $|z| < |a_2| / 2$.
* `theorem2Extremal`, `isClassSPlus_theorem2Extremal`,
  `obradovicTuneskiTransform_theorem2Extremal`, `theorem2_bestPossible`: the extremal family
  $f_1(z) = z / (1 + b z + z^2)$ ($0 < b \le 2$) establishing sharpness of the radius $|a_2| / 2$.

## Source correspondence

In `main.tex`:

* `\label{le_1}`, `\label{eq 7}` (`main.tex:310-326`): `lemma1_boundedTurning`,
  `lemma1_logDeriv_sub_one_lt`, `lemma1_starlike`, `lemma1_isAksentievClassU`, `lemma1`.
* `\label{eq 9}` (`main.tex:330-340`): `isClassSPlus_coeff_sum_le_one`,
  `isClassSPlus_of_coeff_sum_le_one`, `isClassSPlus_iff_coeff_sum_le_one`.
* `\label{th 2}`, `\label{eq 10}` (`main.tex:344-376`): `theorem2`, `theorem2Extremal`,
  `isClassSPlus_theorem2Extremal`, `obradovicTuneskiTransform_theorem2Extremal`,
  `deriv_obradovicTuneskiTransform_theorem2Extremal_neg_half`, `theorem2_bestPossible`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set PaperLib
open scoped Topology

namespace Papers.arxiv_2209_12688

/-! ### Taylor coefficient criterion for bounded turning, $\mathcal{S}^\star$, and $\mathcal{U}$ -/

section Lemma1

private lemma hasSum_deriv_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (k + 1) * z ^ k)
      (deriv f z) := by
  refine (Complex.hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hz).congr_fun fun k ↦ ?_
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk]

private lemma hasSum_dslope_sub_one_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (dslope f 0 z - 1) := by
  have h0 := (hasSum_nat_add_iff' 1).mpr
    (Complex.hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_dslope hz)
  simp only [Finset.sum_range_one, pow_zero, mul_one, Complex.taylorCoeffZero_zero,
    hf.dslope_zero] at h0
  refine h0.congr_fun fun n ↦ ?_
  rw [hf.taylorCoeffZero_dslope (n + 1)]

private lemma hasSum_deriv_sub_one_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  have h0 := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_taylorCoeffZero hf.differentiableOn hz)
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, pow_zero, mul_one,
    Complex.taylorCoeffZero_one, hf.deriv_zero] at h0
  exact h0

private lemma summable_norm_coeff_of_weighted {f : ℂ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖)) :
    Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  nlinarith [norm_nonneg (Complex.taylorCoeffZero f (n + 2))]

private lemma tsum_norm_coeff_le_half {f : ℂ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1 / 2 := by
  have hs := summable_norm_coeff_of_weighted hsum
  have h2 : 2 * (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖) ≤
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    rw [← tsum_mul_left]
    refine (hs.mul_left 2).tsum_le_tsum (fun n ↦ ?_) hsum
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  linarith

private lemma norm_pow_succ_series_le {c : ℕ → ℂ} (hc : Summable (fun n : ℕ ↦ ‖c n‖))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) w) :
    ‖w‖ ≤ ∑' n : ℕ, ‖c n‖ := by
  rw [mem_ball_zero_iff] at hz
  have hdom : ∀ n : ℕ, ‖c n * z ^ (n + 1)‖ ≤ ‖c n‖ := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)
  have hcs : Summable (fun n : ℕ ↦ ‖c n * z ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hc
  rw [← hw.tsum_eq]
  exact (norm_tsum_le_tsum_norm hcs).trans (hcs.tsum_le_tsum hdom hc)

private lemma norm_pow_succ_series_lt_of_exists_ne_zero {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖)) {i : ℕ} (hi : c i ≠ 0)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) w) :
    ‖w‖ < ∑' n : ℕ, ‖c n‖ := by
  rw [mem_ball_zero_iff] at hz
  have hdom : ∀ n : ℕ, ‖c n * z ^ (n + 1)‖ ≤ ‖c n‖ := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)
  have hcs : Summable (fun n : ℕ ↦ ‖c n * z ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hc
  have hstrict : ‖c i * z ^ (i + 1)‖ < ‖c i‖ := by
    rw [norm_mul, norm_pow]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hi)
      (pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero i))
  rw [← hw.tsum_eq]
  exact (norm_tsum_le_tsum_norm hcs).trans_lt
    (Summable.tsum_lt_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hdom hstrict hc)

private lemma one_sub_tsum_le_norm_dslope {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ ‖dslope f 0 z‖ := by
  have hs := summable_norm_coeff_of_weighted hsum
  have hle := norm_pow_succ_series_le hs hz (hasSum_dslope_sub_one_of_isNormalizedAnalytic hf hz)
  have htri : (1 : ℝ) ≤ ‖dslope f 0 z‖ + ‖dslope f 0 z - 1‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖dslope f 0 z - (dslope f 0 z - 1)‖ := by ring_nf
      _ ≤ ‖dslope f 0 z‖ + ‖dslope f 0 z - 1‖ := norm_sub_le _ _
  linarith

private lemma dslope_ne_zero_of_weighted_sum_le_one {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := by
  have h1 := one_sub_tsum_le_norm_dslope hf hsum hz
  have h2 := tsum_norm_coeff_le_half hsum hle
  exact norm_pos_iff.mp (by linarith)

/-- If $f \in \mathcal{A}$ satisfies $\sum_{n=2}^\infty n |a_n| \le 1$, then $f$ has bounded
turning $|f'(z) - 1| < 1$ on the unit disc $\mathbb{D}$. -/
theorem lemma1_boundedTurning {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    IsBoundedTurningOnBall 1 f := by
  rw [isBoundedTurningOnBall_iff]
  refine ⟨zero_lt_one, le_rfl, hf, fun z hz ↦ ?_⟩
  let c : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2)
  have hcnorm : (fun n : ℕ ↦ ‖c n‖) =
      fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n; dsimp [c]; rw [norm_mul, Complex.norm_natCast]
  have hcs : Summable (fun n : ℕ ↦ ‖c n‖) := hcnorm ▸ hsum
  have hser := hasSum_deriv_sub_one_of_isNormalizedAnalytic hf hz
  by_cases hall : ∀ n : ℕ, c n = 0
  · have hzero : deriv f z - 1 = 0 := by
      have hz0 : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2) * z ^ (n + 1)) =
          fun _ ↦ 0 := by
        ext n
        change c n * z ^ (n + 1) = 0
        rw [hall n, zero_mul]
      exact hser.unique (hz0 ▸ hasSum_zero)
    rw [hzero, norm_zero]
    exact zero_lt_one
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    calc ‖deriv f z - 1‖ < ∑' n : ℕ, ‖c n‖ :=
          norm_pow_succ_series_lt_of_exists_ne_zero hcs hi hz hser
      _ = ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by rw [hcnorm]
      _ ≤ 1 := hle

/-- If $f \in \mathcal{A}$ satisfies $\sum_{n=2}^\infty n |a_n| \le 1$, then
$|\mathrm{logDerivNormalized}\ f(z) - 1| < 1$ on $\mathbb{D}$ and $|z f'(z) / f(z) - 1| < 1$ on
$\mathbb{D} \setminus \{0\}$. -/
theorem lemma1_logDeriv_sub_one_lt {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.logDerivNormalized f z - 1‖ < 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ ‖z * deriv f z / f z - 1‖ < 1 := by
  have hs := summable_norm_coeff_of_weighted hsum
  let c : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero f (n + 2)
  have hcnorm : (fun n : ℕ ↦ ‖c n‖) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n; dsimp [c]; rw [norm_mul, Complex.norm_natCast]
  have hcs : Summable (fun n : ℕ ↦ ‖c n‖) := by
    rw [hcnorm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have hn : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ n + 2 by omega)
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hctsum : (∑' n : ℕ, ‖c n‖) ≤
      1 - ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    have hadd : (∑' n : ℕ, ‖c n‖) + (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖) =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
      rw [← hcs.tsum_add hs]
      congr 1; ext n; rw [congrFun hcnorm n]; push_cast; ring
    linarith
  have hquot : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(deriv f z - dslope f 0 z) / dslope f 0 z‖ < 1 := by
    intro z hz
    have hdne := dslope_ne_zero_of_weighted_sum_le_one hf hsum hle hz
    have hdpos : 0 < ‖dslope f 0 z‖ := norm_pos_iff.mpr hdne
    have hser : HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) (deriv f z - dslope f 0 z) := by
      have h1 := hasSum_deriv_sub_one_of_isNormalizedAnalytic hf hz
      have h2 := hasSum_dslope_sub_one_of_isNormalizedAnalytic hf hz
      have hsub := h1.sub h2
      rw [sub_sub_sub_cancel_right] at hsub
      refine hsub.congr_fun fun n ↦ ?_
      dsimp [c]; push_cast; ring
    rw [norm_div, div_lt_one hdpos]
    by_cases hall : ∀ n : ℕ, c n = 0
    · have hzero : deriv f z - dslope f 0 z = 0 :=
        hser.unique (by simp [hall])
      rw [hzero, norm_zero]
      exact hdpos
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hlt := norm_pow_succ_series_lt_of_exists_ne_zero hcs hi hz hser
      have hdlo := one_sub_tsum_le_norm_dslope hf hsum hz
      linarith
  have hpunct : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      f z ≠ 0 ∧ ‖z * deriv f z / f z - 1‖ < 1 := by
    intro z hz hz0
    have hdne := dslope_ne_zero_of_weighted_sum_le_one hf hsum hle hz
    have hfz : f z ≠ 0 := by
      rw [hf.eq_mul_dslope z]
      exact mul_ne_zero hz0 hdne
    refine ⟨hfz, ?_⟩
    have heq : z * deriv f z / f z - 1 = (deriv f z - dslope f 0 z) / dslope f 0 z := by
      rw [hf.dslope_eq_div hz0]
      field_simp [hz0, hfz]
    rw [heq]
    exact hquot z hz
  refine ⟨fun z hz ↦ ?_, hpunct⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [Complex.logDerivNormalized_zero, sub_self, norm_zero]
    exact zero_lt_one
  · obtain ⟨hfz, hlt⟩ := hpunct z hz hz0
    have hdiff_z : DifferentiableAt ℂ f z :=
      hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    rwa [Complex.logDerivNormalized_eq_mul_deriv_div hdiff_z hf.map_zero hz0 hfz]

/-- If $f \in \mathcal{A}$ satisfies $\sum_{n=2}^\infty n |a_n| \le 1$, then
$f \in \mathcal{S}^\star$ (`Complex.IsStarlikeUnivalent f`). -/
theorem lemma1_starlike {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    Complex.IsStarlikeUnivalent f := by
  have hbd := (lemma1_logDeriv_sub_one_lt hf hsum hle).2
  have hball := isStarlikeOnBall_of_norm_logDeriv_sub_one_lt zero_lt_one le_rfl hf hbd
  simpa using ((isStarlikeOnBall_iff 1 f).mp hball).2.2.2

/-- If $f \in \mathcal{A}$ satisfies $\sum_{n=2}^\infty n |a_n| \le 1$, then $f \in \mathcal{U}$
(`Complex.IsAksentievClassU f`). -/
theorem lemma1_isAksentievClassU {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    Complex.IsAksentievClassU f := by
  have hs := summable_norm_coeff_of_weighted hsum
  have hS_half := tsum_norm_coeff_le_half hsum hle
  let S : ℝ := ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖
  let c : ℕ → ℂ := fun n ↦ (n : ℂ) * Complex.taylorCoeffZero f (n + 2)
  have hcnorm : (fun n : ℕ ↦ ‖c n‖) =
      fun n : ℕ ↦ (n : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
    ext n; dsimp [c]; rw [norm_mul, Complex.norm_natCast]
  have hcs : Summable (fun n : ℕ ↦ ‖c n‖) := by
    rw [hcnorm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    have hn : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hctsum : (∑' n : ℕ, ‖c n‖) ≤ 1 - 2 * S := by
    have hadd : (∑' n : ℕ, ‖c n‖) + 2 * S =
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖ := by
      dsimp [S]
      rw [← tsum_mul_left, ← hcs.tsum_add (hs.mul_left 2)]
      congr 1; ext n; rw [congrFun hcnorm n]; push_cast; ring
    linarith
  refine isAksentievClassU_iff_uOperator.mpr
    ⟨hf, fun z hz ↦ dslope_ne_zero_of_weighted_sum_le_one hf hsum hle hz, fun z hz ↦ ?_⟩
  have hdne := dslope_ne_zero_of_weighted_sum_le_one hf hsum hle hz
  have hd_sq_pos : 0 < ‖dslope f 0 z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdne)
  have hu_eq : uOperator f z = (deriv f z - (dslope f 0 z) ^ 2) / (dslope f 0 z) ^ 2 := by
    rw [uOperator_apply]
    field_simp [hdne]
  rw [hu_eq, norm_div, norm_pow, div_lt_one hd_sq_pos]
  let δ : ℂ := dslope f 0 z - 1
  have hser_d := hasSum_dslope_sub_one_of_isNormalizedAnalytic hf hz
  have hser_f := hasSum_deriv_sub_one_of_isNormalizedAnalytic hf hz
  by_cases hall : ∀ n : ℕ, Complex.taylorCoeffZero f (n + 2) = 0
  · have hδ0 : δ = 0 :=
      hser_d.unique (by simp [hall])
    have hf0 : deriv f z - 1 = 0 :=
      hser_f.unique (by simp [hall])
    have hd1 : dslope f 0 z = 1 := sub_eq_zero.mp hδ0
    have hdf1 : deriv f z = 1 := sub_eq_zero.mp hf0
    rw [hd1, hdf1, one_pow, sub_self, norm_zero]
    rw [hd1] at hd_sq_pos
    exact hd_sq_pos
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hδ_lt : ‖δ‖ < S := norm_pow_succ_series_lt_of_exists_ne_zero hs hi hz hser_d
    have hS_nonneg : 0 ≤ S := by linarith [norm_nonneg δ]
    have hser_c : HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) ((deriv f z - 1) - 2 * δ) := by
      refine (hser_f.sub (hser_d.mul_left 2)).congr_fun fun n ↦ ?_
      dsimp [c]; push_cast; ring
    have hc_le : ‖(deriv f z - 1) - 2 * δ‖ ≤ 1 - 2 * S :=
      (norm_pow_succ_series_le hcs hz hser_c).trans hctsum
    have halg : deriv f z - (dslope f 0 z) ^ 2 = ((deriv f z - 1) - 2 * δ) - δ ^ 2 := by
      dsimp [δ]; ring
    have hnum_le : ‖deriv f z - (dslope f 0 z) ^ 2‖ ≤ (1 - S) ^ 2 := by
      rw [halg]
      have hsq : ‖δ ^ 2‖ ≤ S ^ 2 := by
        rw [norm_pow]
        nlinarith [norm_nonneg δ]
      have htri := norm_sub_le ((deriv f z - 1) - 2 * δ) (δ ^ 2)
      nlinarith
    have htri_d : (1 : ℝ) ≤ ‖dslope f 0 z‖ + ‖δ‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖dslope f 0 z - δ‖ := by dsimp [δ]; ring_nf
        _ ≤ ‖dslope f 0 z‖ + ‖δ‖ := norm_sub_le _ _
    have hd_gt : 1 - S < ‖dslope f 0 z‖ := by linarith
    have h1S_pos : 0 < 1 - S := by linarith [hS_half]
    have hsq_lt : (1 - S) ^ 2 < ‖dslope f 0 z‖ ^ 2 := by nlinarith
    exact hnum_le.trans_lt hsq_lt

/-- Combined sufficient Taylor coefficient criterion: if $f \in \mathcal{A}$ satisfies
$\sum_{n=2}^\infty n |a_n| \le 1$, then $f$ has bounded turning on $\mathbb{D}$, satisfies
$|z f'(z) / f(z) - 1| < 1$ on $\mathbb{D} \setminus \{0\}$ (so $f \in \mathcal{S}^\star$), and
belongs to $\mathcal{U}$. -/
theorem lemma1 {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero f (n + 2)‖) ≤ 1) :
    IsBoundedTurningOnBall 1 f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ ‖z * deriv f z / f z - 1‖ < 1) ∧
      Complex.IsStarlikeUnivalent f ∧
      Complex.IsAksentievClassU f :=
  ⟨lemma1_boundedTurning hf hsum hle,
    (lemma1_logDeriv_sub_one_lt hf hsum hle).2,
    lemma1_starlike hf hsum hle,
    lemma1_isAksentievClassU hf hsum hle⟩

end Lemma1

/-! ### Coefficient characterization of the class $\mathcal{S}^+$ -/

section ClassSPlusCharacterization

/-- Forward direction of the inverse-coefficient characterization of $\mathcal{S}^+$: if
$f \in \mathcal{S}^+$ (`IsClassSPlus f`), then $\sum_{n=2}^\infty (n - 1) b_n \le 1$ where
$b_n = \mathrm{Re}(\mathrm{taylorCoeffZero}\ (\mathrm{invRatio}\ f)\ n)$. -/
theorem isClassSPlus_coeff_sum_le_one {f : ℂ → ℂ} (hf : IsClassSPlus f) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re) ≤ 1 := by
  let q : ℂ → ℂ := invRatio f
  let b : ℕ → ℝ := fun n ↦ (Complex.taylorCoeffZero q n).re
  have hfA : Complex.IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    fun _ hw ↦ dslope_ne_zero_of_isSchlicht hf.isSchlicht hw
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := differentiableOn_invRatio hfA hne
  have hprod_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z * q z = z := fun z hz ↦ by
    dsimp [q]
    rw [invRatio_apply, hfA.eq_mul_dslope z, mul_assoc, mul_inv_cancel₀ (hne z hz), mul_one]
  have hderiv_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z * q z ^ 2 = q z - z * deriv q z := by
    intro z hz
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hdf : HasDerivAt f (deriv f z) z :=
      (hfA.differentiableOn.differentiableAt hnhds).hasDerivAt
    have hdq : HasDerivAt q (deriv q z) z := (hq_diff.differentiableAt hnhds).hasDerivAt
    have hmul : HasDerivAt (fun w ↦ f w * q w) (deriv f z * q z + f z * deriv q z) z :=
      hdf.mul hdq
    have hid : HasDerivAt (fun w ↦ f w * q w) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with w hw using hprod_eq w hw
    have h1 : deriv f z * q z + f z * deriv q z = 1 := hmul.unique hid
    calc deriv f z * q z ^ 2
        = (deriv f z * q z + f z * deriv q z) * q z - (f z * q z) * deriv q z := by ring
      _ = 1 * q z - z * deriv q z := by rw [h1, hprod_eq z hz]
      _ = q z - z * deriv q z := by ring
  have hser_real : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * b (n + 2) * r ^ (n + 2))
        (1 - (deriv f (r : ℂ) * q (r : ℂ) ^ 2).re) ∧
      (deriv f (r : ℂ) * q (r : ℂ) ^ 2).im = 0 := by
    intro r hr
    have hrz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have hq1 := (hasSum_nat_add_iff' 1).mpr (hf.hasSum_invRatio hrz)
    simp only [Finset.sum_range_one, Nat.zero_add, pow_one] at hq1
    have hdq0 := (hasSum_deriv_taylorCoeffZero hq_diff hrz).mul_left (r : ℂ)
    have hdq1 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (b (k + 1) : ℂ) * (r : ℂ) ^ (k + 1))
        ((r : ℂ) * deriv q (r : ℂ)) := by
      refine hdq0.congr_fun fun k ↦ ?_
      have hb_eq : Complex.taylorCoeffZero q (k + 1) = (b (k + 1) : ℂ) :=
        hf.coeff_eq_ofReal (show 1 ≤ k + 1 by omega)
      rw [hb_eq, pow_succ]
      ring
    have hdq2 := (hasSum_nat_add_iff' 1).mpr hdq1
    simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, one_mul, pow_one] at hdq2
    have hdiff_ser : HasSum
        (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) * b (n + 2) * r ^ (n + 2) : ℝ) : ℂ))
        (1 - deriv f (r : ℂ) * q (r : ℂ) ^ 2) := by
      have hsub := hdq2.sub hq1
      have hval : ((r : ℂ) * deriv q (r : ℂ) - (b 1 : ℂ) * (r : ℂ)) -
          (q (r : ℂ) - 1 - (b 1 : ℂ) * (r : ℂ)) =
          1 - deriv f (r : ℂ) * q (r : ℂ) ^ 2 := by
        rw [hderiv_rel (r : ℂ) hrz]
        ring
      rw [hval] at hsub
      refine hsub.congr_fun fun n ↦ ?_
      dsimp [b, q]
      push_cast
      ring
    have hre := Complex.reCLM.hasSum hdiff_ser
    have him := Complex.imCLM.hasSum hdiff_ser
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.sub_re, Complex.one_re] at hre
    simp only [Complex.imCLM_apply, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
      zero_sub] at him
    exact ⟨hre, neg_eq_zero.mp (him.unique hasSum_zero)⟩
  let g : ℝ → ℝ := fun r ↦ (deriv f (r : ℂ) * q (r : ℂ) ^ 2).re
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := by
    have hmaps : MapsTo (fun r : ℝ ↦ (r : ℂ)) (Set.Ico 0 1) (Metric.ball 0 1) := fun r hr ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have hdf_cont : ContinuousOn (deriv f) (Metric.ball 0 1) :=
      (hfA.differentiableOn.deriv isOpen_ball).continuousOn
    have hprod_cont : ContinuousOn (fun z : ℂ ↦ deriv f z * q z ^ 2) (Metric.ball 0 1) :=
      hdf_cont.mul (hq_diff.continuousOn.pow 2)
    exact Complex.continuous_re.comp_continuousOn
      (hprod_cont.comp Complex.continuous_ofReal.continuousOn hmaps)
  have hg_ne : ∀ r ∈ Set.Ico (0 : ℝ) 1, g r ≠ 0 := by
    intro r hr hgr0
    have hrz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have him0 : (deriv f (r : ℂ) * q (r : ℂ) ^ 2).im = 0 := (hser_real r hr).2
    have hw0 : deriv f (r : ℂ) * q (r : ℂ) ^ 2 = 0 := Complex.ext hgr0 him0
    have hdf_ne : deriv f (r : ℂ) ≠ 0 := by
      have hlo := (Complex.norm_deriv_bounds_of_isSchlicht hf.isSchlicht hrz).1
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1] at hlo
      have hpos : 0 < (1 - r) / (1 + r) ^ 3 :=
        div_pos (sub_pos.mpr hr.2) (pow_pos (by linarith [hr.1]) 3)
      exact norm_pos_iff.mp (hpos.trans_le hlo)
    have hq_ne : q (r : ℂ) ≠ 0 := inv_ne_zero (hne (r : ℂ) hrz)
    exact mul_ne_zero hdf_ne (pow_ne_zero 2 hq_ne) hw0
  have hg0 : g 0 = 1 := by
    simp only [g, q, Complex.ofReal_zero, hfA.deriv_zero,
      invRatio_zero_of_deriv_zero_eq_one hfA.deriv_zero]
    norm_num
  have hg_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < g r := by
    intro r hr
    by_contra! hle0
    have hlt0 : g r < 0 := lt_of_le_of_ne hle0 (hg_ne r hr)
    have hsub : Set.Icc 0 r ⊆ Set.Ico 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩
    have hmem : (0 : ℝ) ∈ Set.Icc (g r) (g 0) := ⟨hlt0.le, by rw [hg0]; exact zero_le_one⟩
    obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc' hr.1 (hg_cont.mono hsub) hmem
    exact hg_ne c (hsub hc_mem) hgc
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * b (n + 2) := fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (hf.coeff_re_nonneg (show 1 ≤ n + 2 by omega))
  have hfin_le : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * b (n + 2)) ≤ 1 := by
    intro N
    let seq : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
    have hseq_mem : ∀ m : ℕ, seq m ∈ Set.Ico (0 : ℝ) 1 := fun m ↦ by
      have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hinv_pos : 0 < ((m : ℝ) + 2)⁻¹ := inv_pos.mpr (by linarith)
      have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_tend : Tendsto seq atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub hinv
    let poly : ℝ → ℝ := fun r ↦
      ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * b (n + 2) * r ^ (n + 2)
    have hpoly_cont : Continuous poly := by
      dsimp [poly]
      induction (Finset.range N) using Finset.induction with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_const.mul (continuous_pow (a + 2)))).add ih
    have hpoly_tend : Tendsto (poly ∘ seq) atTop (𝓝 (poly 1)) :=
      (hpoly_cont.tendsto 1).comp hseq_tend
    have hpoly_le : ∀ m : ℕ, (poly ∘ seq) m ≤ 1 := fun m ↦ by
      have hm := hseq_mem m
      have hhs := (hser_real (seq m) hm).1
      have hsum_le := hhs.summable.sum_le_tsum (Finset.range N) fun k _ ↦
        mul_nonneg (hterm_nonneg k) (pow_nonneg hm.1 _)
      rw [hhs.tsum_eq] at hsum_le
      have hgp := hg_pos (seq m) hm
      dsimp [poly, Function.comp]
      linarith
    have h1 := le_of_tendsto hpoly_tend (Eventually.of_forall hpoly_le)
    simpa [poly] using h1
  exact ⟨summable_of_sum_range_le hterm_nonneg hfin_le,
    Real.tsum_le_of_sum_range_le hterm_nonneg hfin_le⟩

/-- Backward direction of the inverse-coefficient characterization of $\mathcal{S}^+$: if
$f \in \mathcal{A}$ has nonvanishing difference quotient $\Delta_0 f$ on $\mathbb{D}$ and
$z / f(z) = 1 + \sum_{n=1}^\infty b_n z^n$ with real $b_n \ge 0$ and
$\sum_{n=2}^\infty (n - 1) b_n \le 1$, then $f \in \mathcal{S}^+$. -/
theorem isClassSPlus_of_coeff_sum_le_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hre : ∀ n : ℕ, 1 ≤ n →
      (Complex.taylorCoeffZero (invRatio f) n).im = 0 ∧
        0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re))
    (hle : (∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re) ≤ 1) :
    IsClassSPlus f := by
  rw [isClassSPlus_iff]
  refine ⟨Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hf, ?_⟩, hre⟩
  let q : ℂ → ℂ := invRatio f
  let b : ℕ → ℝ := fun n ↦ (Complex.taylorCoeffZero q n).re
  have hb_ofReal : ∀ n : ℕ, 1 ≤ n → Complex.taylorCoeffZero q n = (b n : ℂ) :=
    fun n hn ↦ Complex.ext rfl (hre n hn).1
  have hb_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ b n := fun n hn ↦ (hre n hn).2
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := differentiableOn_invRatio hf hne
  have hser_tail : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (b (n + 2) : ℂ) * z ^ (n + 2)) (q z - 1 - (b 1 : ℂ) * z) := by
    intro z hz
    have h0 := (hasSum_nat_add_iff' 2).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hq_diff hz)
    dsimp [q] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one, taylorCoeffZero_invRatio_zero hf] at h0
    rw [show Complex.taylorCoeffZero (invRatio f) 1 = (b 1 : ℂ) from hb_ofReal 1 le_rfl] at h0
    have hval : invRatio f z - (1 + (b 1 : ℂ) * z) = invRatio f z - 1 - (b 1 : ℂ) * z := by ring
    rw [hval] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [show Complex.taylorCoeffZero (invRatio f) (n + 2) = (b (n + 2) : ℂ) from
      hb_ofReal (n + 2) (show 1 ≤ n + 2 by omega)]
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne_z
  have hzero_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0 := fun z hz ↦ by
    rw [hf.eq_mul_dslope z, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (hne z hz), fun h ↦ Or.inl h⟩
  have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by
    have hfz₂ : f z₂ = 0 := heq.symm.trans ((hzero_iff z₁ hz₁).mpr h0)
    exact hne_z (h0.trans ((hzero_iff z₂ hz₂).mp hfz₂).symm)
  have hz₂0 : z₂ ≠ 0 := fun h0 ↦ by
    have hfz₁ : f z₁ = 0 := heq.trans ((hzero_iff z₂ hz₂).mpr h0)
    exact hne_z (((hzero_iff z₁ hz₁).mp hfz₁).trans h0.symm)
  have hfz₁ : f z₁ ≠ 0 := mt (hzero_iff z₁ hz₁).mp hz₁0
  have hsub_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne_z
  have hq_diff_val : q z₁ - q z₂ = (z₁ - z₂) / f z₁ := by
    dsimp [q]
    rw [invRatio_eq_div hf hz₁0, invRatio_eq_div hf hz₂0, ← heq, sub_div]
  have hs₁ := hser_tail z₁ hz₁
  have hs₂ := hser_tail z₂ hz₂
  have hs_comb := ((hs₁.sub hs₂).mul_right (z₁ / (z₁ - z₂))).sub hs₁
  have hrhs : (((q z₁ - 1 - (b 1 : ℂ) * z₁) - (q z₂ - 1 - (b 1 : ℂ) * z₂)) *
      (z₁ / (z₁ - z₂))) - (q z₁ - 1 - (b 1 : ℂ) * z₁) = 1 := by
    have h1 : (q z₁ - 1 - (b 1 : ℂ) * z₁) - (q z₂ - 1 - (b 1 : ℂ) * z₂) =
        (q z₁ - q z₂) - (b 1 : ℂ) * (z₁ - z₂) := by ring
    rw [h1, hq_diff_val]
    have h2 : ((z₁ - z₂) / f z₁ - (b 1 : ℂ) * (z₁ - z₂)) * (z₁ / (z₁ - z₂)) =
        z₁ / f z₁ - (b 1 : ℂ) * z₁ := by
      field_simp [hsub_ne, hfz₁]
    rw [h2, ← invRatio_eq_div hf hz₁0]
    dsimp [q]
    ring
  rw [hrhs] at hs_comb
  have hs_one : HasSum (fun n : ℕ ↦ (b (n + 2) : ℂ) *
      ∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)) 1 := by
    refine hs_comb.congr_fun fun n ↦ ?_
    have hgeom : z₁ ^ (n + 2) - z₂ ^ (n + 2) =
        (∑ k ∈ Finset.range (n + 2), z₁ ^ k * z₂ ^ (n + 1 - k)) * (z₁ - z₂) := by
      simpa using (geom_sum₂_mul z₁ z₂ (n + 2)).symm
    have hdiv : (z₁ ^ (n + 2) - z₂ ^ (n + 2)) * (z₁ / (z₁ - z₂)) =
        z₁ * ∑ k ∈ Finset.range (n + 2), z₁ ^ k * z₂ ^ (n + 1 - k) := by
      rw [hgeom]
      field_simp [hsub_ne]
    have hsplit : z₁ * (∑ k ∈ Finset.range (n + 2), z₁ ^ k * z₂ ^ (n + 1 - k)) =
        (∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)) + z₁ ^ (n + 2) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one,
        ← pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← pow_succ']
    symm
    calc ((b (n + 2) : ℂ) * z₁ ^ (n + 2) - (b (n + 2) : ℂ) * z₂ ^ (n + 2)) *
            (z₁ / (z₁ - z₂)) - (b (n + 2) : ℂ) * z₁ ^ (n + 2)
        = (b (n + 2) : ℂ) * ((z₁ ^ (n + 2) - z₂ ^ (n + 2)) * (z₁ / (z₁ - z₂))) -
            (b (n + 2) : ℂ) * z₁ ^ (n + 2) := by ring
      _ = (b (n + 2) : ℂ) * ((∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)) +
            z₁ ^ (n + 2)) - (b (n + 2) : ℂ) * z₁ ^ (n + 2) := by rw [hdiv, hsplit]
      _ = (b (n + 2) : ℂ) * ∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k) := by
          ring
  rw [mem_ball_zero_iff] at hz₁ hz₂
  have hsum_norm_lt : ∀ n : ℕ,
      ‖∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖ < ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hlt_each : ∀ k ∈ Finset.range (n + 1), ‖z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖ < 1 := by
      intro k _
      calc ‖z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖
          = ‖z₁‖ ^ (k + 1) * ‖z₂‖ ^ (n + 1 - k) := by rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ‖z₁‖ ^ (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z₂) hz₂.le) (by positivity)
        _ < 1 := by
            rw [mul_one]
            exact pow_lt_one₀ (norm_nonneg z₁) hz₁ (Nat.succ_ne_zero k)
    calc ‖∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖ := norm_sum_le _ _
      _ < ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one hlt_each
      _ = ((n + 1 : ℕ) : ℝ) := by simp
  let u : ℕ → ℝ := fun n ↦
    ‖(b (n + 2) : ℂ) * ∑ k ∈ Finset.range (n + 1), z₁ ^ (k + 1) * z₂ ^ (n + 1 - k)‖
  have hu_le : ∀ n : ℕ, u n ≤ ((n + 1 : ℕ) : ℝ) * b (n + 2) := fun n ↦ by
    have hbn := hb_nonneg (n + 2) (show 1 ≤ n + 2 by omega)
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbn]
    nlinarith [hsum_norm_lt n]
  have hu_sum : Summable u :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_le hsum
  have hone_le : (1 : ℝ) ≤ ∑' n : ℕ, u n := by
    have h1 := norm_tsum_le_tsum_norm hu_sum
    rw [hs_one.tsum_eq, norm_one] at h1
    exact h1
  by_cases hall : ∀ n : ℕ, b (n + 2) = 0
  · have hu0 : (∑' n : ℕ, u n) = 0 := by
      have heq0 : u = fun _ ↦ 0 := by ext n; simp [u, hall n]
      rw [heq0, tsum_zero]
    linarith
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hbi_pos : 0 < b (i + 2) :=
      lt_of_le_of_ne (hb_nonneg (i + 2) (show 1 ≤ i + 2 by omega)) (Ne.symm hi)
    have hu_lt : u i < ((i + 1 : ℕ) : ℝ) * b (i + 2) := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hbi_pos.le]
      nlinarith [hsum_norm_lt i]
    have htsum_lt := Summable.tsum_lt_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hu_le hu_lt hsum
    linarith

/-- Equivalence characterizing $\mathcal{S}^+$ among normalized analytic functions with
nonvanishing $\Delta_0 f$ and nonnegative real inverse-ratio Taylor coefficients:
$f \in \mathcal{S}^+ \iff \sum_{n=2}^\infty (n - 1) b_n \le 1$. -/
theorem isClassSPlus_iff_coeff_sum_le_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hre : ∀ n : ℕ, 1 ≤ n →
      (Complex.taylorCoeffZero (invRatio f) n).im = 0 ∧
        0 ≤ (Complex.taylorCoeffZero (invRatio f) n).re) :
    IsClassSPlus f ↔
      Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re) ∧
      (∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re) ≤ 1 :=
  ⟨isClassSPlus_coeff_sum_le_one, fun h ↦ isClassSPlus_of_coeff_sum_le_one hf hne hre h.1 h.2⟩

end ClassSPlusCharacterization

/-! ### Radius of membership in $\mathcal{U}$ for $f \in \mathcal{S}^+$ and sharpness -/

section Theorem2

/-- If $f \in \mathcal{S}^+$ has $a_2 = f''(0) / 2 \ne 0$, then the Obradović–Tuneski transform
$g(z) = ((z / f(z)) - 1) / (-a_2)$ belongs to the class $\mathcal{U}$ in the disc
$|z| < |a_2| / 2$. -/
theorem theorem2 {f : ℂ → ℂ} (hf : IsClassSPlus f) (ha₂ : Complex.taylorCoeffZero f 2 ≠ 0) :
    IsAksentievClassUOnBall (‖Complex.taylorCoeffZero f 2‖ / 2)
      (obradovicTuneskiTransform f) := by
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let b₁ : ℝ := (Complex.taylorCoeffZero (invRatio f) 1).re
  let r : ℝ := ‖a₂‖ / 2
  let g : ℂ → ℂ := obradovicTuneskiTransform f
  have hb₁_eq : ‖a₂‖ = b₁ := hf.norm_a2_eq_coeff_one
  have ha₂_pos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  have hb₁_pos : 0 < b₁ := hb₁_eq ▸ ha₂_pos
  have ha₂_le_two : ‖a₂‖ ≤ 2 := by
    have hbieb := Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf.isSchlicht
    simpa [a₂, Complex.taylorCoeffZero_def, show (2 : ℕ).factorial = 2 by rfl] using hbieb
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    fun _ hw ↦ dslope_ne_zero_of_isSchlicht hf.isSchlicht hw
  have hgA : Complex.IsNormalizedAnalytic g :=
    isNormalizedAnalytic_obradovicTuneskiTransform hf.isNormalizedAnalytic hne ha₂
  rw [isAksentievClassUOnBall_iff]
  refine ⟨hr0, hr1, hgA, ?_⟩
  let h : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * g ((r : ℂ) * w)
  have hhA : Complex.IsNormalizedAnalytic h := isNormalizedAnalytic_rescale hr0 hr1 hgA
  obtain ⟨hS_sum, hS_le⟩ := isClassSPlus_coeff_sum_le_one hf
  have hdom : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖ ≤
        ((n + 1 : ℕ) : ℝ) * (Complex.taylorCoeffZero (invRatio f) (n + 2)).re := by
    intro n
    let bn : ℝ := (Complex.taylorCoeffZero (invRatio f) (n + 2)).re
    have hbn_nonneg : 0 ≤ bn := hf.coeff_re_nonneg (show 1 ≤ n + 2 by omega)
    have hbn_eq : Complex.taylorCoeffZero (invRatio f) (n + 2) = (bn : ℂ) :=
      hf.coeff_eq_ofReal (show 1 ≤ n + 2 by omega)
    have hcoeff : Complex.taylorCoeffZero h (n + 2) =
        ((bn : ℂ) / (-a₂)) * (r : ℂ) ^ (n + 1) := by
      dsimp [h]
      rw [taylorCoeffZero_rescale_succ hr0 hr1 hgA (n + 1),
        taylorCoeffZero_obradovicTuneskiTransform_add_two hf.isNormalizedAnalytic hne n, hbn_eq]
    have hnorm : ‖Complex.taylorCoeffZero h (n + 2)‖ = (bn / b₁) * r ^ (n + 1) := by
      rw [hcoeff, norm_mul, norm_div, norm_neg, norm_pow, hb₁_eq, Complex.norm_real,
        Real.norm_of_nonneg hbn_nonneg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hr_pow : r ^ (n + 1) ≤ r := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1)
    have hn_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n + 2 ≤ 2 * (n + 1) by omega)
    have hr_b₁ : 2 * r / b₁ = 1 := by
      dsimp [r]; rw [hb₁_eq]; field_simp [hb₁_pos.ne']
    rw [hnorm]
    calc ((n + 2 : ℕ) : ℝ) * ((bn / b₁) * r ^ (n + 1))
        ≤ (2 * ((n + 1 : ℕ) : ℝ)) * ((bn / b₁) * r) := by
          refine mul_le_mul hn_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hr_pow (div_nonneg hbn_nonneg hb₁_pos.le)
      _ = (2 * r / b₁) * (((n + 1 : ℕ) : ℝ) * bn) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * bn := by rw [hr_b₁, one_mul]
  have hh_sum : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hS_sum
  have hh_le : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖Complex.taylorCoeffZero h (n + 2)‖) ≤ 1 :=
    (hh_sum.tsum_le_tsum hdom hS_sum).trans hS_le
  exact lemma1_isAksentievClassU hhA hh_sum hh_le

/-- The extremal family $f_1(z) = z / (1 + b z + z^2)$ ($0 < b \le 2$), for which
$z / f_1(z) = 1 + b z + z^2$ and $g_1(z) = z + b^{-1} z^2$. -/
@[expose] noncomputable def theorem2Extremal (b : ℝ) (z : ℂ) : ℂ :=
  z / (1 + (b : ℂ) * z + z ^ 2)

/-- Definitional formula for `theorem2Extremal`. -/
theorem theorem2Extremal_def (b : ℝ) :
    theorem2Extremal b = fun z ↦ z / (1 + (b : ℂ) * z + z ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `theorem2Extremal`. -/
@[simp, grind =]
theorem theorem2Extremal_apply (b : ℝ) (z : ℂ) :
    theorem2Extremal b z = z / (1 + (b : ℂ) * z + z ^ 2) := by
  rfl

private lemma denom_theorem2Extremal_ne_zero {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + (b : ℂ) * z + z ^ 2 ≠ 0 := by
  rw [mem_ball_zero_iff] at hz
  intro h0
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at h0
  have hz_inv : z + z⁻¹ = -(b : ℂ) := by
    have hdiv : (1 + (b : ℂ) * z + z ^ 2) / z = 0 := by rw [h0, zero_div]
    have hcalc : (1 + (b : ℂ) * z + z ^ 2) / z = z + z⁻¹ + (b : ℂ) := by field_simp [hz0]; ring
    rw [hcalc] at hdiv
    linear_combination hdiv
  have him : (z + z⁻¹).im = (-(b : ℂ)).im := congrArg Complex.im hz_inv
  rw [Complex.add_im, Complex.inv_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at him
  have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hnsq_lt : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
  have him0 : z.im = 0 := by
    have hmul : z.im * (Complex.normSq z - 1) = 0 := by
      have h1 : (z.im + -z.im / Complex.normSq z) * Complex.normSq z = 0 := by
        rw [him, zero_mul]
      have h2 : (z.im + -z.im / Complex.normSq z) * Complex.normSq z =
          z.im * (Complex.normSq z - 1) := by
        field_simp [hnsq_pos.ne']
        ring
      rwa [h2] at h1
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hnsq_lt.ne)
  let x : ℝ := z.re
  have hzx : z = (x : ℂ) := Complex.ext rfl him0
  have hx_abs : |x| < 1 := by
    rwa [hzx, Complex.norm_real, Real.norm_eq_abs] at hz
  obtain ⟨hx_lo, hx_hi⟩ := abs_lt.mp hx_abs
  have hre_eq : 1 + b * x + x ^ 2 = 0 := by
    exact_mod_cast (by rwa [hzx] at h0 : 1 + (b : ℂ) * (x : ℂ) + (x : ℂ) ^ 2 = 0)
  rcases le_total 0 x with hx0 | hx0
  · nlinarith
  · have hsq : 0 < (1 + x) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith

private lemma isNormalizedAnalytic_theorem2Extremal {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    Complex.IsNormalizedAnalytic (theorem2Extremal b) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (theorem2Extremal b) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        invRatio (theorem2Extremal b) z = 1 + (b : ℂ) * z + z ^ 2 := by
  let q : ℂ → ℂ := fun z ↦ 1 + (b : ℂ) * z + z ^ 2
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 :=
    fun _ hz ↦ denom_theorem2Extremal_ne_zero hb0 hb2 hz
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_const 1).add ((differentiableOn_const (b : ℂ)).mul differentiableOn_id)).add
      (differentiableOn_id.pow 2)
  have hf_diff : DifferentiableOn ℂ (theorem2Extremal b) (Metric.ball 0 1) :=
    differentiableOn_id.div hq_diff hq_ne
  have hf0 : theorem2Extremal b 0 = 0 := by simp [theorem2Extremal_apply]
  have hderiv0 : deriv (theorem2Extremal b) 0 = 1 := by
    have hq0 : q 0 = 1 := by simp [q]
    have hdq0 : DifferentiableAt ℂ q 0 :=
      hq_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hd : HasDerivAt (theorem2Extremal b)
        ((1 * q 0 - (0 : ℂ) * deriv q 0) / q 0 ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div hdq0.hasDerivAt (by simp)
    rw [hd.deriv, hq0]
    ring
  have hfA : Complex.IsNormalizedAnalytic (theorem2Extremal b) :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hf_diff, hf0, hderiv0⟩
  have hdslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (theorem2Extremal b) 0 z = (q z)⁻¹ := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hfA.dslope_zero]; simp [q]
    · rw [hfA.dslope_eq_div hz0, theorem2Extremal_apply]
      have hne := hq_ne z hz
      dsimp [q] at hne ⊢
      field_simp [hz0, hne]
  refine ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hdslope z hz]
    exact inv_ne_zero (hq_ne z hz)
  · rw [invRatio_apply, hdslope z hz, inv_inv]

/-- For $0 < b \le 2$, the extremal function $f_1(z) = z / (1 + b z + z^2)$ belongs to
$\mathcal{S}^+$ with second Taylor coefficient $a_2 = -b$ and $|a_2| = b$. -/
theorem isClassSPlus_theorem2Extremal {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 2) :
    IsClassSPlus (theorem2Extremal b) ∧
      Complex.taylorCoeffZero (theorem2Extremal b) 2 = -(b : ℂ) ∧
      ‖Complex.taylorCoeffZero (theorem2Extremal b) 2‖ = b := by
  obtain ⟨hfA, hne, hinv⟩ := isNormalizedAnalytic_theorem2Extremal hb0.le hb2
  let p : ℕ → ℂ := fun m ↦ if m = 0 then 1 else if m = 1 then (b : ℂ) else if m = 2 then 1 else 0
  have hsum_p : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ p m * z ^ m) (invRatio (theorem2Extremal b) z) := by
    intro z hz
    rw [hinv z hz]
    have hfsum : HasSum (fun m : ℕ ↦ p m * z ^ m) (∑ m ∈ Finset.range 3, p m * z ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        have hm3 : 3 ≤ m := not_lt.mp (Finset.mem_range.not.mp hm)
        simp [p, show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
    have hval : ∑ m ∈ Finset.range 3, p m * z ^ m = 1 + (b : ℂ) * z + z ^ 2 := by
      simp [Finset.sum_range_succ, p]
    rwa [hval] at hfsum
  have hcoeff : ∀ m : ℕ, Complex.taylorCoeffZero (invRatio (theorem2Extremal b)) m = p m :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum_p
  have hre : ∀ n : ℕ, 1 ≤ n →
      (Complex.taylorCoeffZero (invRatio (theorem2Extremal b)) n).im = 0 ∧
        0 ≤ (Complex.taylorCoeffZero (invRatio (theorem2Extremal b)) n).re := by
    intro n hn
    rw [hcoeff n]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [p, hb0.le]
    · rcases eq_or_ne n 2 with rfl | hn2
      · simp [p]
      · simp [p, show n ≠ 0 by omega, hn1, hn2]
  have hser : HasSum
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        (Complex.taylorCoeffZero (invRatio (theorem2Extremal b)) (n + 2)).re) 1 := by
    have hsingle : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 :=
      hasSum_single 0 fun n hn ↦ by simp [hn]
    refine hsingle.congr_fun fun n ↦ ?_
    rw [hcoeff (n + 2)]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [p]
    · simp [p, show n + 2 ≠ 1 by omega, hn0]
  have hfS : IsClassSPlus (theorem2Extremal b) :=
    isClassSPlus_of_coeff_sum_le_one hfA hne hre hser.summable hser.tsum_eq.le
  have ha₂ : Complex.taylorCoeffZero (theorem2Extremal b) 2 = -(b : ℂ) := by
    have h1 := taylorCoeffZero_invRatio_one hfA
    rw [hcoeff 1] at h1
    simp only [p, one_ne_zero, ↓reduceIte] at h1
    linear_combination h1
  have hnorm : ‖Complex.taylorCoeffZero (theorem2Extremal b) 2‖ = b := by
    rw [ha₂, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0.le]
  exact ⟨hfS, ha₂, hnorm⟩

/-- On $\mathbb{D}$, the Obradović–Tuneski transform of $f_1(z) = z / (1 + b z + z^2)$
($0 < b \le 2$) equals $g_1(z) = z + b^{-1} z^2$. -/
theorem obradovicTuneskiTransform_theorem2Extremal {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    obradovicTuneskiTransform (theorem2Extremal b) z = z + (b : ℂ)⁻¹ * z ^ 2 := by
  obtain ⟨_, _, hinv⟩ := isNormalizedAnalytic_theorem2Extremal hb0.le hb2
  have ha₂ := (isClassSPlus_theorem2Extremal hb0 hb2).2.1
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  rw [obradovicTuneskiTransform_apply, hinv z hz, ha₂, neg_neg]
  field_simp [hbC]
  ring

/-- For $0 < b < 2$, the derivative of the extremal transform $g_1(z) = z + b^{-1} z^2$ vanishes
at $z = -b / 2 \in \mathbb{D}$. -/
theorem deriv_obradovicTuneskiTransform_theorem2Extremal_neg_half {b : ℝ}
    (hb0 : 0 < b) (hb2 : b < 2) :
    deriv (obradovicTuneskiTransform (theorem2Extremal b)) (-(b : ℂ) / 2) = 0 := by
  have hz : -(b : ℂ) / 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0.le,
      RCLike.norm_ofNat]
    linarith
  have hev : obradovicTuneskiTransform (theorem2Extremal b) =ᶠ[𝓝 (-(b : ℂ) / 2)]
      fun z : ℂ ↦ z + (b : ℂ)⁻¹ * z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z hw using
      obradovicTuneskiTransform_theorem2Extremal hb0 hb2.le hw
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun z : ℂ ↦ z + (b : ℂ)⁻¹ * z ^ 2)
      (1 + (b : ℂ)⁻¹ * (((2 : ℕ) : ℂ) * (-(b : ℂ) / 2) ^ (2 - 1) * 1)) (-(b : ℂ) / 2) :=
    (hasDerivAt_id _).add (((hasDerivAt_id _).pow 2).const_mul (b : ℂ)⁻¹)
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  rw [hd.deriv]
  field_simp [hbC]
  ring

/-- Sharpness of the radius $|a_2| / 2$ for $\mathcal{S}^+$: for $0 < b \le 2$, the transform of
`theorem2Extremal b` belongs to $\mathcal{U}$ on $|z| < b / 2$, fails to be univalent on every
larger disc $|z| < R$ with $b / 2 < R \le 1$, and belongs to `IsAksentievClassUOnBall R` for no
$R > b / 2$. -/
theorem theorem2_bestPossible {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 2) :
    IsAksentievClassUOnBall (b / 2) (obradovicTuneskiTransform (theorem2Extremal b)) ∧
      (∀ R : ℝ, b / 2 < R → R ≤ 1 →
        ¬ Set.InjOn (obradovicTuneskiTransform (theorem2Extremal b)) (Metric.ball 0 R)) ∧
      (∀ R : ℝ, b / 2 < R →
        ¬ IsAksentievClassUOnBall R (obradovicTuneskiTransform (theorem2Extremal b))) := by
  obtain ⟨hfS, ha₂, hnorm⟩ := isClassSPlus_theorem2Extremal hb0 hb2
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have ha₂_ne : Complex.taylorCoeffZero (theorem2Extremal b) 2 ≠ 0 := by
    rw [ha₂]; exact neg_ne_zero.mpr hbC
  have hmem : IsAksentievClassUOnBall (b / 2)
      (obradovicTuneskiTransform (theorem2Extremal b)) := by
    have h := theorem2 hfS ha₂_ne
    rwa [hnorm] at h
  have hnot_inj : ∀ R : ℝ, b / 2 < R → R ≤ 1 →
      ¬ Set.InjOn (obradovicTuneskiTransform (theorem2Extremal b)) (Metric.ball 0 R) := by
    intro R hR_gt hR1 hinj
    let δ : ℝ := min (b / 2) (R - b / 2) / 2
    have hmin_pos : 0 < min (b / 2) (R - b / 2) := lt_min (by linarith) (by linarith)
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt_b : δ < b / 2 := by
      have h1 : min (b / 2) (R - b / 2) ≤ b / 2 := min_le_left _ _
      dsimp [δ]; linarith
    have hδ_lt_R : δ < R - b / 2 := by
      have h1 : min (b / 2) (R - b / 2) ≤ R - b / 2 := min_le_right _ _
      dsimp [δ]; linarith
    let z₁ : ℂ := -((b / 2 + δ : ℝ) : ℂ)
    let z₂ : ℂ := -((b / 2 - δ : ℝ) : ℂ)
    have hz₁_R : z₁ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [z₁]
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hz₂_R : z₂ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [z₂]
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hz₁_1 : z₁ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 hz₁_R
    have hz₂_1 : z₂ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 hz₂_R
    have hval : obradovicTuneskiTransform (theorem2Extremal b) z₁ =
        obradovicTuneskiTransform (theorem2Extremal b) z₂ := by
      rw [obradovicTuneskiTransform_theorem2Extremal hb0 hb2 hz₁_1,
        obradovicTuneskiTransform_theorem2Extremal hb0 hb2 hz₂_1]
      dsimp [z₁, z₂]
      push_cast
      field_simp [hbC]
      ring
    have hz_eq : z₁ = z₂ := hinj hz₁_R hz₂_R hval
    have hre_eq := congrArg Complex.re hz_eq
    simp only [z₁, z₂, Complex.neg_re, Complex.ofReal_re] at hre_eq
    linarith
  refine ⟨hmem, hnot_inj, fun R hR_gt hU ↦ ?_⟩
  exact hnot_inj R hR_gt ((isAksentievClassUOnBall_iff R _).mp hU).2.1 hU.injOn

end Theorem2

end Papers.arxiv_2209_12688
