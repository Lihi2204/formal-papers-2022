module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization

import PaperLib.Analysis.SpecialFunctions.LogSine
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Clausen Functions and the Dirichlet Beta Function (`arXiv:2201.09262`, Section 2)

Formalization of the first half of Section 2 (`\label{Preliminaries}`,
`main.tex` lines 221–230) of Li Lai, Cezar Lupu, and Derek Orr,
*Elementary proofs of Zagier's formula for multiple zeta values and its odd variant*
(`arXiv:2201.09262`), proved under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2201_09262`.

## Main declarations

- **One-dimensional Clausen function**: `clausen`, `clausen_def`, `clausen_zero_left`,
  `clausen_one`, `clausen_add_two`, `clausen_of_two_le`, `clausen_neg`, `clausen_add_two_pi`,
  `clausen_zero_right_eq_mzv`, `clausen_zero_right`
- **Real and complex Dirichlet beta functions**: `dirichletBeta`, `dirichletBeta_def`,
  `summable_dirichletBeta_pair`, `tendsto_sum_dirichletBeta`, `hasSum_dirichletBeta`,
  `dirichletBeta_eq_tsum`, `complexDirichletBeta`, `complexDirichletBeta_def`,
  `summable_complexDirichletBeta_pair`, `tendsto_sum_complexDirichletBeta`,
  `hasSum_complexDirichletBeta`, `complexDirichletBeta_eq_tsum`, `complexDirichletBeta_ofReal`
- **Integral and series representations, Erratum 1, and particular values**:
  `clausen_two_eq_neg_integral_log_abs_two_sin_half`,
  `clausen_two_eq_neg_integral_log_two_sin_half`, `clausen_two_mul`, `clausen_two_mul_add_one`,
  `clausen_even_source_exponent_counterexample`, `clausen_two_mul_pi`,
  `clausen_two_mul_add_one_pi_eq_mzv`, `clausen_two_mul_add_one_pi`, `clausen_two_mul_pi_div_two`,
  `clausen_two_mul_add_one_pi_div_two_eq_mzv`, `clausen_two_mul_add_one_pi_div_two`

## Source correspondence

`main.tex` (Section 2 `\label{Preliminaries}`, lines 221–230):
- Lines 223–225: `clausen`, `clausen_two_eq_neg_integral_log_two_sin_half`,
  `clausen_two_eq_neg_integral_log_abs_two_sin_half`, `clausen_two_mul`, `clausen_two_mul_add_one`.
- Lines 227–230: `dirichletBeta`, `tendsto_sum_dirichletBeta`, `hasSum_dirichletBeta`,
  `dirichletBeta_eq_tsum`, `complexDirichletBeta`, `tendsto_sum_complexDirichletBeta`,
  `hasSum_complexDirichletBeta`, `complexDirichletBeta_eq_tsum`, `complexDirichletBeta_ofReal`,
  `clausen_two_mul_pi`, `clausen_two_mul_add_one_pi`, `clausen_two_mul_pi_div_two`,
  `clausen_two_mul_add_one_pi_div_two`.

## Formalization Notes

1. **Line 225 ($\mathrm{Cl}_{2m}(\theta)$ series exponent)**: The source prints $k^{2m+1}$ instead
   of $k^{2m}$ in $\mathrm{Cl}_{2m}(\theta) = \sum_{k=1}^\infty \sin(k\theta) / k^{2m+1}$,
   contradicting both line 224 ($\mathrm{Cl}_2$) and line 229
   ($\mathrm{Cl}_{2m}(\pi/2) = \beta(2m)$). Refuted at $m = 1, \theta = \pi / 2$ by
   `clausen_even_source_exponent_counterexample`, and repaired in `clausen_two_mul`.
-/

public section

namespace Papers.arxiv_2201_09262

open Filter Finset MeasureTheory MultipleZeta Set
open scoped Topology

/-! ### 1. One-Dimensional Clausen Function -/

section Clausen

/-- One-dimensional Clausen function $\mathrm{Cl}_n(\theta)$, with $\mathrm{Cl}_0(\theta) = 0$,
$\mathrm{Cl}_1(\theta) = -\log |2 \sin(\theta / 2)|$, and $\mathrm{Cl}_n(\theta) =
\mathrm{multipleClausen}\,[n]\,\theta$ for $n \ge 2$. -/
noncomputable def clausen (n : ℕ) (θ : ℝ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => -Real.log |2 * Real.sin (θ / 2)|
  | k + 2 => Real.multipleClausen [k + 2] θ

/-- Explicit piecewise definition of `clausen`. -/
theorem clausen_def (n : ℕ) (θ : ℝ) :
    clausen n θ =
      match n with
      | 0 => 0
      | 1 => -Real.log |2 * Real.sin (θ / 2)|
      | k + 2 => Real.multipleClausen [k + 2] θ := by rfl

/-- The order-zero Clausen function vanishes identically. -/
@[simp, grind =]
theorem clausen_zero_left (θ : ℝ) : clausen 0 θ = 0 := by rfl

/-- Order-one Clausen function $\mathrm{Cl}_1(\theta) = -\log |2 \sin(\theta / 2)|$. -/
@[simp, grind =]
theorem clausen_one (θ : ℝ) : clausen 1 θ = -Real.log |2 * Real.sin (θ / 2)| := by rfl

/-- For order $k + 2$, `clausen (k + 2) θ` agrees with `Real.multipleClausen [k + 2] θ`. -/
@[simp, grind =]
theorem clausen_add_two (k : ℕ) (θ : ℝ) :
    clausen (k + 2) θ = Real.multipleClausen [k + 2] θ := by rfl

/-- For $n \ge 2$, `clausen n θ` agrees with `Real.multipleClausen [n] θ`. -/
theorem clausen_of_two_le {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    clausen n θ = Real.multipleClausen [n] θ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Reflection symmetry of the one-dimensional Clausen function:
$\mathrm{Cl}_n(-\theta) = -(-1)^n \mathrm{Cl}_n(\theta)$ for all $n \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem clausen_neg (n : ℕ) (θ : ℝ) :
    clausen n (-θ) = -(-1 : ℝ) ^ n * clausen n θ := by
  match n with
  | 0 => simp
  | 1 => simp only [clausen_one, neg_div, Real.sin_neg, mul_neg, abs_neg, pow_one]; ring
  | k + 2 => rw [clausen_add_two, clausen_add_two, Real.multipleClausen_neg, List.sum_singleton]

/-- $2\pi$-periodicity of `clausen`: $\mathrm{Cl}_n(\theta + 2\pi) = \mathrm{Cl}_n(\theta)$. -/
@[simp]
theorem clausen_add_two_pi (n : ℕ) (θ : ℝ) :
    clausen n (θ + 2 * Real.pi) = clausen n θ := by
  match n with
  | 0 => rfl
  | 1 =>
    simp only [clausen_one]
    rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi, mul_neg, abs_neg]
  | k + 2 => exact Real.multipleClausen_add_two_pi [k + 2] θ

/-- Evaluation of `clausen` at $\theta = 0$ in terms of `MultipleZeta.mzv`:
$\mathrm{Cl}_n(0) = \zeta(n)$ for odd $n \ge 2$, and $0$ otherwise. -/
theorem clausen_zero_right_eq_mzv (n : ℕ) :
    clausen n 0 = if 2 ≤ n ∧ Odd n then MultipleZeta.mzv [n] else 0 := by
  match n with
  | 0 | 1 => simp
  | k + 2 =>
    rw [clausen_add_two, Real.multipleClausen_zero, List.sum_singleton, MultipleZeta.mzv_def,
      List.reverse_singleton]
    rcases Nat.even_or_odd (k + 2) with he | ho
    · simp [he, Nat.not_odd_iff_even.mpr he]
    · simp [show 2 ≤ k + 2 by omega, ho, Nat.not_even_iff_odd.mpr ho]

/-- Evaluation of `clausen` at $\theta = 0$ in terms of `riemannZeta`:
$\mathrm{Cl}_n(0) = \mathrm{Re}\,\zeta(n)$ for odd $n \ge 2$, and $0$ otherwise. -/
@[simp, grind =]
theorem clausen_zero_right (n : ℕ) :
    clausen n 0 = if 2 ≤ n ∧ Odd n then (riemannZeta n).re else 0 := by
  rw [clausen_zero_right_eq_mzv]
  split_ifs with h
  · exact MultipleZeta.mzv_singleton_eq_riemannZeta_re h.1
  · rfl

end Clausen

/-! ### 2. Real and Complex Dirichlet Beta Functions -/

section DirichletBeta

/-- Real Dirichlet beta function
$\beta(s) = \sum_{k=0}^\infty \bigl((4k+1)^{-s} - (4k+3)^{-s}\bigr)$, defined by pairing
consecutive even and odd terms of $\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$ so that the defining
`tsum` converges unconditionally for all $s > 0$. -/
noncomputable def dirichletBeta (s : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s)

/-- Explicit series definition of `dirichletBeta`. -/
theorem dirichletBeta_def (s : ℝ) :
    dirichletBeta s =
      ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by rfl

private lemma dirichletBeta_pair_nonneg {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 ≤ 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) s)
    (Real.rpow_le_rpow (by positivity) (by linarith) hs.le))

/-- Unconditional summability of the paired series defining `dirichletBeta s` for all $s > 0$. -/
theorem summable_dirichletBeta_pair {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ ↦ 1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by
  have hdom : Summable (fun k : ℕ ↦ 2 * s * (1 / ((k : ℝ) + 1) ^ (s + 1))) :=
    (((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s + 1)).comp_injective
      (add_left_injective 1)).congr fun k ↦ by simp).mul_left (2 * s)
  refine Summable.of_nonneg_of_le (dirichletBeta_pair_nonneg hs) (fun k ↦ ?_) hdom
  let a : ℝ := 4 * (k : ℝ) + 1
  let b : ℝ := 4 * (k : ℝ) + 3
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc a b) :=
    continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ha_pos.trans_le ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun u : ℝ ↦ u ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
    fun t ht ↦ by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -s) (Or.inl (ha_pos.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-s))
    (fun t : ℝ ↦ (-s) * t ^ (-s - 1)) hab hcont hderiv
  rw [show b - a = 2 by dsimp only [a, b]; ring, eq_div_iff (two_ne_zero' ℝ)] at hslope
  have hc_pos : 0 < c := ha_pos.trans hc.1
  have hdiff : 1 / a ^ s - 1 / b ^ s = 2 * s * c ^ (-(s + 1)) := by
    rw [one_div, ← Real.rpow_neg ha_pos.le, one_div, ← Real.rpow_neg (ha_pos.trans hab).le,
      show -(s + 1) = -s - 1 by ring]
    linarith
  have hc_le : c ^ (-(s + 1)) ≤ 1 / ((k : ℝ) + 1) ^ (s + 1) := by
    rw [Real.rpow_neg hc_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity)
        (by dsimp only [a] at hc; linarith [hc.1, Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  change 1 / a ^ s - 1 / b ^ s ≤ _
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left hc_le (by positivity)

private lemma sum_range_two_mul_dirichletBeta (s : ℝ) (M : ℕ) :
    (∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s) =
      ∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) ^ s - 1 / (4 * (k : ℝ) + 3) ^ s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      (even_two_mul M).neg_one_pow, (odd_two_mul_add_one M).neg_one_pow]
    push_cast; ring_nf

/-- For every $s > 0$, the partial sums $\sum_{n=0}^{N-1} (-1)^n / (2n + 1)^s$ converge to
`dirichletBeta s` as $N \to \infty$. -/
theorem tendsto_sum_dirichletBeta {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s)
      atTop (𝓝 (dirichletBeta s)) := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s
  have heven : Tendsto (fun M : ℕ ↦ S (2 * M)) atTop (𝓝 (dirichletBeta s)) := by
    simp_rw [S, sum_range_two_mul_dirichletBeta, dirichletBeta_def]
    exact (summable_dirichletBeta_pair hs).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun M : ℕ ↦ (-1 : ℝ) ^ (2 * M) / (2 * ((2 * M : ℕ) : ℝ) + 1) ^ s)
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun M : ℕ ↦ 4 * (M : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_rpow_atTop hs).comp hlin)).congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    simp only [Function.comp_apply, (even_two_mul M).neg_one_pow]
    congr 2; push_cast; ring
  have hodd : Tendsto (fun M : ℕ ↦ S (2 * M + 1)) atTop (𝓝 (dirichletBeta s)) := by
    simpa only [add_zero] using
      (heven.add hrem).congr fun M ↦ (Finset.sum_range_succ _ (2 * M)).symm
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact hM₁ m (by omega)
  · exact hM₂ m (by omega)

/-- For $s > 1$, the alternating series $\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$ has unconditional
sum `dirichletBeta s`. -/
theorem hasSum_dirichletBeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s) (dirichletBeta s) := by
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s) := by
    have hdom : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s) :=
      ((Real.summable_one_div_nat_rpow.mpr hs).comp_injective (add_left_injective 1)).congr
        fun n ↦ by simp
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) s)]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) s)
      (Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    (tendsto_sum_dirichletBeta (zero_lt_one.trans hs))]
  exact hsum.hasSum

/-- For $s > 1$, `dirichletBeta s` equals the unconditional `tsum`
$\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$. -/
theorem dirichletBeta_eq_tsum {s : ℝ} (hs : 1 < s) :
    dirichletBeta s = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ s :=
  (hasSum_dirichletBeta hs).tsum_eq.symm

/-- Complex Dirichlet beta function
$\beta(s) = \sum_{k=0}^\infty \bigl((4k+1)^{-s} - (4k+3)^{-s}\bigr)$, defined by pairing
consecutive even and odd terms of $\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$ so that the defining
`tsum` converges unconditionally for all $s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$. -/
noncomputable def complexDirichletBeta (s : ℂ) : ℂ :=
  ∑' k : ℕ, (1 / ((4 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℕ) : ℂ) ^ s)

/-- Explicit series definition of `complexDirichletBeta`. -/
theorem complexDirichletBeta_def (s : ℂ) :
    complexDirichletBeta s =
      ∑' k : ℕ, (1 / ((4 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℕ) : ℂ) ^ s) := by rfl

/-- Unconditional summability of the paired series defining `complexDirichletBeta s` for all
$s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$. -/
theorem summable_complexDirichletBeta_pair {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦
      1 / ((4 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℕ) : ℂ) ^ s) := by
  have hs_ne : s ≠ 0 := by intro h; simp [h] at hs
  have hdom : Summable (fun k : ℕ ↦ 2 * ‖s‖ * (1 / ((k : ℝ) + 1) ^ (s.re + 1))) :=
    (((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s.re + 1)).comp_injective
      (add_left_injective 1)).congr fun k ↦ by simp).mul_left (2 * ‖s‖)
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  let a : ℝ := 4 * (k : ℝ) + 1
  let b : ℝ := 4 * (k : ℝ) + 3
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have ha_cast : ((4 * k + 1 : ℕ) : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  have hb_cast : ((4 * k + 3 : ℕ) : ℂ) = (b : ℂ) := by dsimp only [b]; push_cast; rfl
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_ofReal_cpow_const (ha_pos.trans_le ht.1).ne' (neg_ne_zero.mpr hs_ne)
  have hcont : ContinuousOn (fun t : ℝ ↦ (-s) * (t : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    refine continuousOn_const.mul (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hab] at ht
    exact (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
      (Or.inr (ha_pos.trans_le ht.1).ne')).continuousWithinAt
  have hftc : ∫ t in a..b, (-s) * (t : ℂ) ^ (-s - 1) = (b : ℂ) ^ (-s) - (a : ℂ) ^ (-s) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hdiff : 1 / ((4 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℕ) : ℂ) ^ s =
      -∫ t in a..b, (-s) * (t : ℂ) ^ (-s - 1) := by
    rw [hftc, ha_cast, hb_cast, one_div, one_div, ← Complex.cpow_neg, ← Complex.cpow_neg]
    ring
  rw [hdiff, norm_neg]
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (1 / ((k : ℝ) + 1) ^ (s.re + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht_pos : 0 < t := ha_pos.trans ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.sub_re,
      Complex.neg_re, Complex.one_re, show -s.re - 1 = -(s.re + 1) by ring,
      Real.rpow_neg ht_pos.le, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity)
        (by dsimp only [a] at ht; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [show |b - a| = 2 by dsimp only [a, b]; norm_num] at hint_le
  linarith

private lemma sum_range_two_mul_complexDirichletBeta (s : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.range (2 * M), (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s) =
      ∑ k ∈ Finset.range M,
        (1 / ((4 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((4 * k + 3 : ℕ) : ℂ) ^ s) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      (even_two_mul M).neg_one_pow, (odd_two_mul_add_one M).neg_one_pow,
      show 2 * (2 * M) + 1 = 4 * M + 1 by omega,
      show 2 * (2 * M + 1) + 1 = 4 * M + 3 by omega]
    ring

/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$, the partial sums
$\sum_{n=0}^{N-1} (-1)^n / (2n + 1)^s$ converge to `complexDirichletBeta s` as $N \to \infty$. -/
theorem tendsto_sum_complexDirichletBeta {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 (complexDirichletBeta s)) := by
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s
  have heven : Tendsto (fun M : ℕ ↦ S (2 * M)) atTop (𝓝 (complexDirichletBeta s)) := by
    simp_rw [S, sum_range_two_mul_complexDirichletBeta, complexDirichletBeta_def]
    exact (summable_complexDirichletBeta_pair hs).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun M : ℕ ↦ (-1 : ℂ) ^ (2 * M) / ((2 * (2 * M) + 1 : ℕ) : ℂ) ^ s)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlin : Tendsto (fun M : ℕ ↦ 4 * (M : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_rpow_atTop hs).comp hlin)).congr' (Filter.Eventually.of_forall fun M ↦ ?_)
    simp only [Function.comp_apply, norm_div, (even_two_mul M).neg_one_pow, norm_one]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 2; push_cast; ring
  have hodd : Tendsto (fun M : ℕ ↦ S (2 * M + 1)) atTop (𝓝 (complexDirichletBeta s)) := by
    simpa only [add_zero] using
      (heven.add hrem).congr fun M ↦ (Finset.sum_range_succ _ (2 * M)).symm
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂ + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact hM₁ m (by omega)
  · exact hM₂ m (by omega)

/-- For $\mathrm{Re}\,s > 1$, the alternating series $\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$ has
unconditional sum `complexDirichletBeta s`. -/
theorem hasSum_complexDirichletBeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s)
      (complexDirichletBeta s) := by
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s) := by
    have hdom : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s.re) :=
      ((Real.summable_one_div_nat_rpow.mpr hs).comp_injective (add_left_injective 1)).congr
        fun n ↦ by simp
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat
    (tendsto_sum_complexDirichletBeta (zero_lt_one.trans hs))]
  exact hsum.hasSum

/-- For $\mathrm{Re}\,s > 1$, `complexDirichletBeta s` equals the unconditional `tsum`
$\sum_{n=0}^\infty (-1)^n / (2n + 1)^s$. -/
theorem complexDirichletBeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    complexDirichletBeta s = ∑' n : ℕ, (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) ^ s :=
  (hasSum_complexDirichletBeta hs).tsum_eq.symm

/-- On the real axis, `complexDirichletBeta` coincides with `dirichletBeta`. -/
@[simp]
theorem complexDirichletBeta_ofReal (s : ℝ) :
    complexDirichletBeta (s : ℂ) = (dirichletBeta s : ℂ) := by
  rw [complexDirichletBeta_def, dirichletBeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  have hcast : ∀ m : ℕ, (((m : ℝ) ^ s : ℝ) : ℂ) = ((m : ℕ) : ℂ) ^ (s : ℂ) := fun m ↦ by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast]
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one,
    show (4 * (k : ℝ) + 1 : ℝ) = ((4 * k + 1 : ℕ) : ℝ) by push_cast; rfl,
    show (4 * (k : ℝ) + 3 : ℝ) = ((4 * k + 3 : ℕ) : ℝ) by push_cast; rfl,
    hcast (4 * k + 1), hcast (4 * k + 3)]

end DirichletBeta

/-! ### 3. Integral and Series Representations, Erratum 1, and Particular Values -/

section RepresentationsAndValues

private lemma norm_one_sub_exp_I_mul (t : ℝ) :
    ‖1 - Complex.exp (Complex.I * t)‖ = |2 * Real.sin (t / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * t)‖ ^ 2 = |2 * Real.sin (t / 2)| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub, sq_abs]
    have hcos := Real.cos_two_mul (t / 2)
    have hsin := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos hsin
    rw [hcos, hsin]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * t)), abs_nonneg (2 * Real.sin (t / 2))]

private lemma intervalIntegrable_ofReal_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hf).ofReal)

private lemma clausen_two_eq_logSine_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    clausen 2 θ = Real.logSine 2 0 θ := by
  have hid := MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta 0 hθ
  simp only [List.replicate_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at hid
  have him := congrArg Complex.im hid
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  rw [clausen_add_two, Real.multipleClausen_of_even (by simp : Even ([2] : List ℕ).sum), him]
  let g : ℝ → ℂ := fun t ↦ Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t)))
  have hg_re : ∀ t : ℝ, (g t).re = Complex.arg (1 - Complex.exp (Complex.I * t)) := fun t ↦ by
    simp [g, Complex.log_im]
  have hg_im : ∀ t : ℝ, (g t).im = -Real.log |2 * Real.sin (t / 2)| := fun t ↦ by
    simp [g, Complex.log_re, norm_one_sub_exp_I_mul]
  have hint_re : IntervalIntegrable (fun t : ℝ ↦ (g t).re) volume 0 θ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.1]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.arg (1 - Complex.exp (Complex.I * t)))
        (volume.restrict (Set.Ioo 0 θ)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      have ht' : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨ht.1, ht.2.trans_le hθ.2⟩
      have hslit : 1 - Complex.exp (Complex.I * t) ∈ Complex.slitPlane := by
        left
        rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ),
          Complex.exp_ofReal_mul_I_re]
        have hsin_pos : 0 < Real.sin (t / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [ht'.1]) (by linarith [ht'.2])
        have hcos := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at hcos
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      exact (ContinuousAt.comp (f := fun u : ℝ ↦ 1 - Complex.exp (Complex.I * u))
        (Complex.continuousAt_arg hslit) (by fun_prop)).continuousWithinAt
    simp_rw [hg_re]
    exact (integrableOn_const (C := Real.pi) (hs := measure_Ioo_lt_top.ne)).mono' hmeas
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact Complex.abs_arg_le_pi _)
  have hint_im : IntervalIntegrable (fun t : ℝ ↦ (g t).im) volume 0 θ := by
    simp_rw [hg_im]
    exact ((Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 θ).congr
      fun t _ ↦ by simp).neg
  have hint_g : IntervalIntegrable g volume 0 θ := by
    have hsplit : g = fun t : ℝ ↦ ((g t).re : ℂ) + ((g t).im : ℂ) * Complex.I :=
      funext fun t ↦ (Complex.re_add_im (g t)).symm
    rw [hsplit]
    exact (intervalIntegrable_ofReal_of_le hθ.1 hint_re).add
      ((intervalIntegrable_ofReal_of_le hθ.1 hint_im).mul_const Complex.I)
  have him_int := Complex.imCLM.intervalIntegral_comp_comm hint_g
  simp only [Complex.imCLM_apply] at him_int
  change (∫ t in (0 : ℝ)..θ, g t).im = _
  rw [← him_int]
  simp only [hg_im, intervalIntegral.integral_neg, Real.logSine_def, Nat.reduceSub, pow_zero,
    one_mul, pow_one]

/-- Integral representation of $\mathrm{Cl}_2(\theta)$ for all $\theta \in \mathbb{R}$:
$\mathrm{Cl}_2(\theta) = -\int_0^\theta \log |2 \sin(t / 2)|\,dt$. -/
theorem clausen_two_eq_neg_integral_log_abs_two_sin_half (θ : ℝ) :
    clausen 2 θ = -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin (t / 2)| := by
  have h2pi_zero : Real.logSine 2 0 (2 * Real.pi) = 0 := by
    rw [← clausen_two_eq_logSine_of_mem_Icc ⟨by positivity, le_rfl⟩,
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, clausen_add_two_pi, clausen_zero_right]
    simp
  have hpi_zero : Real.logSine 2 0 Real.pi = 0 := by linarith [Real.logSine_zero_two_pi 2]
  have hper_int : ∀ (m : ℤ) (σ : ℝ), Real.logSine 2 0 (σ + m * (2 * Real.pi)) =
      Real.logSine 2 0 σ := fun m σ ↦ by
    have hq := Real.logSine_quasiperiodic (by decide : 0 < 2) m (-σ)
    simp only [zero_add, Finset.sum_range_one, tsub_zero, pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, Real.logSine_zero_two_pi_mul, hpi_zero, mul_zero, zero_sub] at hq
    rw [Real.logSine_neg] at hq
    norm_num at hq
    rw [show σ + (m : ℝ) * (2 * Real.pi) = 2 * (m : ℝ) * Real.pi + σ by ring, hq]
  have hcl_per : ∀ (m : ℤ) (σ : ℝ), clausen 2 (σ + m * (2 * Real.pi)) = clausen 2 σ := by
    intro m
    induction m using Int.induction_on with
    | zero => intro σ; simp
    | succ m ih =>
      intro σ; push_cast; rw [add_mul, one_mul, ← add_assoc, clausen_add_two_pi]; exact ih σ
    | pred m ih =>
      intro σ; push_cast at ih ⊢
      have h1 := clausen_add_two_pi 2 (σ + (-(m : ℝ) - 1) * (2 * Real.pi))
      rw [show σ + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = σ + -(m : ℝ) * (2 * Real.pi)
        by ring] at h1
      exact h1.symm.trans (ih σ)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    dsimp only [r, k]
    linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))]
  have hr1 : r ≤ 2 * Real.pi := by
    dsimp only [r, k]
    linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
  have hmain : clausen 2 θ = Real.logSine 2 0 θ := by
    rw [show θ = r + (k : ℝ) * (2 * Real.pi) by dsimp only [r]; ring, hcl_per k r, hper_int k r]
    exact clausen_two_eq_logSine_of_mem_Icc ⟨hr0, hr1⟩
  rw [hmain, Real.logSine_def]; simp

/-- Integral representation of $\mathrm{Cl}_2(\theta)$ on $[0, 2\pi]$:
$\mathrm{Cl}_2(\theta) = -\int_0^\theta \log(2 \sin(t / 2))\,dt$. -/
theorem clausen_two_eq_neg_integral_log_two_sin_half {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    clausen 2 θ = -∫ t in (0 : ℝ)..θ, Real.log (2 * Real.sin (t / 2)) := by
  rw [clausen_two_eq_logSine_of_mem_Icc hθ, Real.logSine_eq_of_mem_Icc 2 0 hθ]; simp

/-- Trigonometric sine series for even-order Clausen functions ($m \ge 1$):
$\mathrm{Cl}_{2m}(\theta) = \sum_{k=0}^\infty \sin((k + 1)\theta) / (k + 1)^{2m}$. -/
theorem clausen_two_mul {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    clausen (2 * m) θ = ∑' k : ℕ, Real.sin ((k + 1 : ℝ) * θ) / (k + 1 : ℝ) ^ (2 * m) := by
  rw [clausen_of_two_le (by omega), Real.multipleClausen_singleton (by omega),
    ite_eq_left (even_two_mul m)]

/-- Trigonometric cosine series for odd-order Clausen functions ($m \ge 1$):
$\mathrm{Cl}_{2m+1}(\theta) = \sum_{k=0}^\infty \cos((k + 1)\theta) / (k + 1)^{2m+1}$. -/
theorem clausen_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    clausen (2 * m + 1) θ =
      ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * θ) / (k + 1 : ℝ) ^ (2 * m + 1) := by
  rw [clausen_of_two_le (by omega), Real.multipleClausen_singleton (by omega),
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]

private lemma summable_inv_add_one_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : ℕ ↦ 1 / (k + 1 : ℝ) ^ n) :=
  (((Real.summable_one_div_nat_pow (p := n)).mpr (by omega)).comp_injective
    (add_left_injective 1)).congr fun k ↦ by simp

private lemma tsum_div_pow_split_parity (g : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hg : ∀ k : ℕ, |g k| ≤ 1) :
    (∑' k : ℕ, g k / (k + 1 : ℝ) ^ n) =
      (∑' j : ℕ, g (2 * j) / ((2 * j : ℕ) + 1 : ℝ) ^ n) +
        ∑' j : ℕ, g (2 * j + 1) / ((2 * j + 1 : ℕ) + 1 : ℝ) ^ n := by
  let f : ℕ → ℝ := fun k ↦ g k / (k + 1 : ℝ) ^ n
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_inv_add_one_pow hn) fun k ↦ ?_
    have hk_pos : 0 < (k + 1 : ℝ) ^ n := pow_pos (by positivity) n
    dsimp only [f]; rw [Real.norm_eq_abs, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (hg k) hk_pos.le
  have he : Summable (fun j : ℕ ↦ f (2 * j)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  exact (tsum_even_add_odd he ho).symm

private lemma tsum_sin_pi_div_two_div_pow {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, Real.sin ((k + 1 : ℝ) * (Real.pi / 2)) / (k + 1 : ℝ) ^ n) =
      dirichletBeta n := by
  rw [tsum_div_pow_split_parity (fun k ↦ Real.sin ((k + 1 : ℝ) * (Real.pi / 2))) hn
      (fun _ ↦ Real.abs_sin_le_one _),
    dirichletBeta_eq_tsum (by exact_mod_cast (by omega : 1 < n))]
  have ho_eq : (∑' j : ℕ, Real.sin (((2 * j + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2)) /
      ((2 * j + 1 : ℕ) + 1 : ℝ) ^ n) = 0 :=
    (tsum_congr fun j ↦ by
      rw [show ((2 * j + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2) = ((j + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_nat_mul_pi, zero_div]).trans tsum_zero
  rw [ho_eq, add_zero]
  refine tsum_congr fun j ↦ ?_
  rw [show ((2 * j : ℕ) + 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 + (j : ℝ) * Real.pi by
    push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, Real.rpow_natCast]
  congr 2; push_cast; ring

/-- Counterexample showing that replacing the denominator exponent $2m$ by $2m + 1$ in the sine
series for $\mathrm{Cl}_{2m}(\theta)$ fails at $m = 1, \theta = \pi / 2$:
$\sum_{k=0}^\infty \sin((k + 1)\pi / 2) / (k + 1)^3 \ne \beta(2)$. -/
theorem clausen_even_source_exponent_counterexample :
    (∑' k : ℕ, Real.sin ((k + 1 : ℝ) * (Real.pi / 2)) / (k + 1 : ℝ) ^ (2 * 1 + 1)) ≠
      dirichletBeta (2 * 1) := by
  have hLHS : (∑' k : ℕ, Real.sin ((k + 1 : ℝ) * (Real.pi / 2)) / (k + 1 : ℝ) ^ (2 * 1 + 1)) =
      dirichletBeta 3 := by simpa using tsum_sin_pi_div_two_div_pow (n := 3) (by decide)
  rw [hLHS, show (2 : ℝ) * 1 = 2 by norm_num]
  let S2 : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ (2 : ℝ)
  have hS2_le : ∀ M : ℕ, S2 (2 * M + 3) ≤ 209 / 225 := fun M ↦ by
    induction M with
    | zero =>
      dsimp only [S2]; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    | succ M ih =>
      dsimp only [S2] at ih ⊢
      rw [show 2 * (M + 1) + 3 = (2 * M + 3) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * M + 3) = -1 from
          (show Odd (2 * M + 3) from ⟨M + 1, by omega⟩).neg_one_pow,
        show (-1 : ℝ) ^ (2 * M + 3 + 1) = 1 from
          (show Even (2 * M + 3 + 1) from ⟨M + 2, by omega⟩).neg_one_pow,
        neg_div, show 2 * M + 3 + 1 = 2 * M + 4 by omega]
      have hle_term : 1 / (2 * ((2 * M + 4 : ℕ) : ℝ) + 1) ^ (2 : ℝ) ≤
          1 / (2 * ((2 * M + 3 : ℕ) : ℝ) + 1) ^ (2 : ℝ) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by norm_num))
      linarith
  have ht2 : Tendsto (fun M : ℕ ↦ S2 (2 * M + 3)) atTop (𝓝 (dirichletBeta 2)) :=
    (tendsto_sum_dirichletBeta (by norm_num : (0 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun M : ℕ ↦ show M ≤ 2 * M + 3 by omega) tendsto_id)
  have hbeta2_le : dirichletBeta 2 ≤ 209 / 225 := le_of_tendsto' ht2 hS2_le
  have hbeta3_ge : 26 / 27 ≤ dirichletBeta 3 := by
    rw [dirichletBeta_def]
    have h0 := (summable_dirichletBeta_pair (by norm_num : (0 : ℝ) < 3)).le_tsum 0
      fun k _ ↦ dirichletBeta_pair_nonneg (by norm_num : (0 : ℝ) < 3) k
    have hval : (1 / (4 * ((0 : ℕ) : ℝ) + 1) ^ (3 : ℝ) -
        1 / (4 * ((0 : ℕ) : ℝ) + 3) ^ (3 : ℝ)) = 26 / 27 := by norm_num
    linarith
  linarith

/-- Particular value $\mathrm{Cl}_{2m}(\pi) = 0$ for all $m \in \mathbb{N}$. -/
theorem clausen_two_mul_pi (m : ℕ) : clausen (2 * m) Real.pi = 0 := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · rw [clausen_two_mul hm Real.pi]
    exact (tsum_congr fun k ↦ by
      rw [show (k + 1 : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; rfl,
        Real.sin_nat_mul_pi, zero_div]).trans tsum_zero

private lemma tsum_odd_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    (∑' j : ℕ, 1 / (2 * (j : ℝ) + 1) ^ n) =
      (1 - 1 / (2 : ℝ) ^ n) * MultipleZeta.mzv [n] := by
  have hsplit : MultipleZeta.mzv [n] =
      (∑' j : ℕ, 1 / ((2 * j : ℕ) + 1 : ℝ) ^ n) +
        ∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) + 1 : ℝ) ^ n := by
    rw [MultipleZeta.mzv_singleton]
    exact tsum_div_pow_split_parity (fun _ ↦ 1) hn (fun _ ↦ by norm_num)
  have ho_eq : (∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) + 1 : ℝ) ^ n) =
      (1 / (2 : ℝ) ^ n) * MultipleZeta.mzv [n] := by
    rw [MultipleZeta.mzv_singleton, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show ((2 * j + 1 : ℕ) + 1 : ℝ) = 2 * ((j : ℝ) + 1) by push_cast; ring,
      mul_pow, one_div_mul_one_div]
  have he_eq : (∑' j : ℕ, 1 / ((2 * j : ℕ) + 1 : ℝ) ^ n) =
      ∑' j : ℕ, 1 / (2 * (j : ℝ) + 1) ^ n := tsum_congr fun j ↦ by push_cast; rfl
  rw [he_eq, ho_eq] at hsplit
  linarith

/-- Particular value $\mathrm{Cl}_{2m+1}(\pi) = -((4^m - 1) / 4^m)\,\zeta(2m + 1)$ for $m \ge 1$,
stated in terms of `MultipleZeta.mzv`. -/
theorem clausen_two_mul_add_one_pi_eq_mzv {m : ℕ} (hm : 1 ≤ m) :
    clausen (2 * m + 1) Real.pi =
      -((4 : ℝ) ^ m - 1) * MultipleZeta.mzv [2 * m + 1] / (4 : ℝ) ^ m := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  rw [clausen_two_mul_add_one hm Real.pi,
    tsum_div_pow_split_parity (fun k ↦ Real.cos ((k + 1 : ℝ) * Real.pi)) hn
      (fun _ ↦ Real.abs_cos_le_one _)]
  have he_eq : (∑' j : ℕ, Real.cos (((2 * j : ℕ) + 1 : ℝ) * Real.pi) /
      ((2 * j : ℕ) + 1 : ℝ) ^ (2 * m + 1)) =
      -(∑' j : ℕ, 1 / (2 * (j : ℝ) + 1) ^ (2 * m + 1)) := by
    rw [← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    rw [show ((2 * j : ℕ) + 1 : ℝ) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi by push_cast; rfl,
      Real.cos_nat_mul_pi, (odd_two_mul_add_one j).neg_one_pow, neg_div]
    congr 2; push_cast; rfl
  have ho_eq : (∑' j : ℕ, Real.cos (((2 * j + 1 : ℕ) + 1 : ℝ) * Real.pi) /
      ((2 * j + 1 : ℕ) + 1 : ℝ) ^ (2 * m + 1)) =
      (1 / (2 : ℝ) ^ (2 * m + 1)) * MultipleZeta.mzv [2 * m + 1] := by
    rw [MultipleZeta.mzv_singleton, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show ((2 * j + 1 : ℕ) + 1 : ℝ) * Real.pi = ((2 * (j + 1) : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.cos_nat_mul_pi, (even_two_mul (j + 1)).neg_one_pow,
      show ((2 * j + 1 : ℕ) + 1 : ℝ) = 2 * ((j : ℝ) + 1) by push_cast; ring,
      mul_pow, one_div_mul_one_div]
  rw [he_eq, ho_eq, tsum_odd_inv_pow hn,
    show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
    pow_succ (2 : ℝ) (2 * m)]
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  field_simp [h2ne]; ring

/-- Particular value $\mathrm{Cl}_{2m+1}(\pi) = -((4^m - 1) / 4^m)\,\mathrm{Re}\,\zeta(2m + 1)$
for $m \ge 1$. -/
theorem clausen_two_mul_add_one_pi {m : ℕ} (hm : 1 ≤ m) :
    clausen (2 * m + 1) Real.pi =
      -((4 : ℝ) ^ m - 1) * (riemannZeta (2 * m + 1 : ℕ)).re / (4 : ℝ) ^ m := by
  rw [clausen_two_mul_add_one_pi_eq_mzv hm,
    MultipleZeta.mzv_singleton_eq_riemannZeta_re (by omega)]

/-- Particular value $\mathrm{Cl}_{2m}(\pi / 2) = \beta(2m)$ for $m \ge 1$. -/
theorem clausen_two_mul_pi_div_two {m : ℕ} (hm : 1 ≤ m) :
    clausen (2 * m) (Real.pi / 2) = dirichletBeta (2 * m) := by
  rw [clausen_two_mul hm (Real.pi / 2), tsum_sin_pi_div_two_div_pow (by omega : 2 ≤ 2 * m)]
  congr 1; push_cast; rfl

/-- Particular value $\mathrm{Cl}_{2m+1}(\pi / 2) = -((4^m - 1) / 2^{4m+1})\,\zeta(2m + 1)$ for
$m \ge 1$, stated in terms of `MultipleZeta.mzv`. -/
theorem clausen_two_mul_add_one_pi_div_two_eq_mzv {m : ℕ} (hm : 1 ≤ m) :
    clausen (2 * m + 1) (Real.pi / 2) =
      -((4 : ℝ) ^ m - 1) * MultipleZeta.mzv [2 * m + 1] / (2 : ℝ) ^ (4 * m + 1) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  rw [clausen_two_mul_add_one hm (Real.pi / 2),
    tsum_div_pow_split_parity (fun k ↦ Real.cos ((k + 1 : ℝ) * (Real.pi / 2))) hn
      (fun _ ↦ Real.abs_cos_le_one _)]
  have he_eq : (∑' j : ℕ, Real.cos (((2 * j : ℕ) + 1 : ℝ) * (Real.pi / 2)) /
      ((2 * j : ℕ) + 1 : ℝ) ^ (2 * m + 1)) = 0 :=
    (tsum_congr fun j ↦ by
      rw [show ((2 * j : ℕ) + 1 : ℝ) * (Real.pi / 2) = Real.pi / 2 + (j : ℝ) * Real.pi by
        push_cast; ring, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero,
        zero_div]).trans tsum_zero
  have ho_eq : (∑' j : ℕ, Real.cos (((2 * j + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2)) /
      ((2 * j + 1 : ℕ) + 1 : ℝ) ^ (2 * m + 1)) =
      (1 / (2 : ℝ) ^ (2 * m + 1)) * clausen (2 * m + 1) Real.pi := by
    rw [clausen_two_mul_add_one hm Real.pi, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show ((2 * j + 1 : ℕ) + 1 : ℝ) * (Real.pi / 2) = (j + 1 : ℝ) * Real.pi by push_cast; ring,
      show ((2 * j + 1 : ℕ) + 1 : ℝ) = 2 * (j + 1 : ℝ) by push_cast; ring, mul_pow]
    have h1 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    have h2 : (j + 1 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [he_eq, zero_add, ho_eq, clausen_two_mul_add_one_pi_eq_mzv hm]
  have hpow : (2 : ℝ) ^ (4 * m + 1) = (2 : ℝ) ^ (2 * m + 1) * (4 : ℝ) ^ m := by
    rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul],
      ← pow_add, show 2 * m + 1 + 2 * m = 4 * m + 1 by omega]
  rw [hpow]
  have h1 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
  have h2 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h1, h2]

/-- Particular value $\mathrm{Cl}_{2m+1}(\pi / 2) =
-((4^m - 1) / 2^{4m+1})\,\mathrm{Re}\,\zeta(2m + 1)$ for $m \ge 1$. -/
theorem clausen_two_mul_add_one_pi_div_two {m : ℕ} (hm : 1 ≤ m) :
    clausen (2 * m + 1) (Real.pi / 2) =
      -((4 : ℝ) ^ m - 1) * (riemannZeta (2 * m + 1 : ℕ)).re / (2 : ℝ) ^ (4 * m + 1) := by
  rw [clausen_two_mul_add_one_pi_div_two_eq_mzv hm,
    MultipleZeta.mzv_singleton_eq_riemannZeta_re (by omega)]

end RepresentationsAndValues

end Papers.arxiv_2201_09262
