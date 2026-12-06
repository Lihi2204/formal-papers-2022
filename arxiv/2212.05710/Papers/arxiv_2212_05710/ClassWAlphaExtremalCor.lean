module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "The sharp refined
   Bohr-Rogosinski inequalities for certain classes of harmonic mappings", arXiv:2212.05710,
   https://arxiv.org/abs/2212.05710. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05710.ClassWAlphaThm

import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import PaperLib.Analysis.Complex.PositiveRealPart
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Extremal Mapping, Sharpness, and Small-$N$ Corollaries for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$

This module formalizes the sharpness of Theorem 2.3 via the extremal mapping
$$f^*_\alpha(z) = z + \sum_{n=2}^\infty \frac{2 z^n}{\alpha n^2 + (1 - \alpha) n}$$
and Corollary 2.3(i)–(iv) ($N = 1, 2, 3, 4$) of Molla Basir Ahamed,
*The sharp refined Bohr-Rogosinski inequalities for certain classes of harmonic mappings*
(`arXiv:2212.05710`).
-/

public section

namespace Papers.arxiv_2212_05710

open Complex Filter Metric Set Topology
open scoped BigOperators Nat

/-! ### Extremal Mapping $f^*_\alpha$ and Sharpness of Theorem 2.3 -/

section ExtremalWAlpha

/-- Analytic part of the extremal mapping
$f^*_\alpha(z) = z + \sum_{n=2}^\infty \frac{2 z^n}{\alpha n^2 + (1 - \alpha) n}$. -/
@[expose] noncomputable def extremalWAlphaFst (α : ℝ) (z : ℂ) : ℂ :=
  z + ∑' k : ℕ,
    ((2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) * z ^ (k + 2)

/-- Co-analytic part $g^*_\alpha(z) = 0$ of the extremal mapping $f^*_\alpha$. -/
@[expose] def extremalWAlphaSnd (_ : ℂ) : ℂ := 0

/-- Term-by-term complex derivative of `w ↦ ∑' k, c k * w ^ (k + 2)` on `ball (0 : ℂ) 1` for
uniformly bounded real coefficients `c`. -/
lemma hasDerivAt_tsum_complex_pow_add_two {c : ℕ → ℝ} {C : ℝ} (hC : ∀ k : ℕ, |c k| ≤ C)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ, (c k : ℂ) * w ^ (k + 2))
      (∑' k : ℕ, (c k : ℂ) * (((k + 2 : ℕ) : ℂ) * z ^ (k + 1))) z := by
  have hC0 : 0 ≤ C := (abs_nonneg (c 0)).trans (hC 0)
  rw [mem_ball_zero_iff] at hz
  set q : ℝ := (‖z‖ + 1) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith [norm_nonneg z]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hz_lt_q : ‖z‖ < q := by dsimp only [q]; linarith
  let u : ℕ → ℝ := fun k ↦ C * (((k : ℝ) + 2) * q ^ (k + 1))
  have hu : Summable u := (summable_nat_add_two_mul_pow hq0 hq1).mul_left C
  have hg : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) q →
      HasDerivAt (fun s : ℂ ↦ (c k : ℂ) * s ^ (k + 2))
        ((c k : ℂ) * (((k + 2 : ℕ) : ℂ) * w ^ (k + 1))) w := by
    intro k w _
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 2) w).const_mul (c k : ℂ)
  have hg' : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) q →
      ‖(c k : ℂ) * (((k + 2 : ℕ) : ℂ) * w ^ (k + 1))‖ ≤ u k := by
    intro k w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
    push_cast
    dsimp only [u]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpow0 : 0 ≤ ((k : ℝ) + 2) * ‖w‖ ^ (k + 1) :=
      mul_nonneg (add_nonneg hk (by norm_num)) (pow_nonneg (norm_nonneg w) _)
    exact mul_le_mul (hC k)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le (k + 1))
        (add_nonneg hk (by norm_num)))
      hpow0 hC0
  have h0_sum : Summable (fun k : ℕ ↦ (c k : ℂ) * (0 : ℂ) ^ (k + 2)) := by
    convert summable_zero (α := ℂ) (β := ℕ) using 1
    ext k; simp
  have hq_pos : 0 < q := by dsimp only [q]; linarith [norm_nonneg z]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball (0 : ℂ) q).isPreconnected hg hg' (mem_ball_self hq_pos) h0_sum
    (mem_ball_zero_iff.mpr hz_lt_q)

/-- Term-by-term complex derivative of `w ↦ ∑' k, c k * w ^ (k + 1)` on `ball (0 : ℂ) 1` for
uniformly bounded real coefficients `c`. -/
lemma hasDerivAt_tsum_complex_pow_add_one {c : ℕ → ℝ} {C : ℝ} (hC : ∀ k : ℕ, |c k| ≤ C)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ, (c k : ℂ) * w ^ (k + 1))
      (∑' k : ℕ, (c k : ℂ) * (((k + 1 : ℕ) : ℂ) * z ^ k)) z := by
  have hC0 : 0 ≤ C := (abs_nonneg (c 0)).trans (hC 0)
  rw [mem_ball_zero_iff] at hz
  set q : ℝ := (‖z‖ + 1) / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith [norm_nonneg z]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hz_lt_q : ‖z‖ < q := by dsimp only [q]; linarith
  have hq_base : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * q ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_two_mul_pow hq0 hq1).mul_left 2)
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpow : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
    nlinarith
  let u : ℕ → ℝ := fun k ↦ C * (((k : ℝ) + 1) * q ^ k)
  have hu : Summable u := hq_base.mul_left C
  have hg : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) q →
      HasDerivAt (fun s : ℂ ↦ (c k : ℂ) * s ^ (k + 1))
        ((c k : ℂ) * (((k + 1 : ℕ) : ℂ) * w ^ k)) w := by
    intro k w _
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 1) w).const_mul (c k : ℂ)
  have hg' : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) q →
      ‖(c k : ℂ) * (((k + 1 : ℕ) : ℂ) * w ^ k)‖ ≤ u k := by
    intro k w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
    push_cast
    dsimp only [u]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpow0 : 0 ≤ ((k : ℝ) + 1) * ‖w‖ ^ k :=
      mul_nonneg (add_nonneg hk zero_le_one) (pow_nonneg (norm_nonneg w) _)
    exact mul_le_mul (hC k)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le k)
        (add_nonneg hk zero_le_one))
      hpow0 hC0
  have h0_sum : Summable (fun k : ℕ ↦ (c k : ℂ) * (0 : ℂ) ^ (k + 1)) := by
    convert summable_zero (α := ℂ) (β := ℕ) using 1
    ext k; simp
  have hq_pos : 0 < q := by dsimp only [q]; linarith [norm_nonneg z]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball (0 : ℂ) q).isPreconnected hg hg' (mem_ball_self hq_pos) h0_sum
    (mem_ball_zero_iff.mpr hz_lt_q)

/-- Uniform coefficient bound `|2 / (α * (k + 2)^2 + (1 - α) * (k + 2))| ≤ 2` for `0 ≤ α`. -/
lemma abs_extremalWAlpha_coeff_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    |2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))| ≤ 2 := by
  have hd_pos := wAlpha_shift_denom_pos hα k
  have hd_ge := add_two_le_wAlpha_shift_denom hα k
  rw [abs_of_pos (div_pos (by norm_num) hd_pos), div_le_iff₀ hd_pos]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- First derivative of `extremalWAlphaFst α` on `ball (0 : ℂ) 1` for `0 ≤ α`. -/
lemma deriv_extremalWAlphaFst {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalWAlphaFst α) z =
      1 + ∑' k : ℕ,
        ((2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          (((k + 2 : ℕ) : ℂ) * z ^ (k + 1)) := by
  have htot := (hasDerivAt_id z).add
    (hasDerivAt_tsum_complex_pow_add_two (abs_extremalWAlpha_coeff_le hα) hz)
  exact htot.deriv

/-- Second derivative of `extremalWAlphaFst α` on `ball (0 : ℂ) 1` for `0 ≤ α`. -/
lemma deriv_deriv_extremalWAlphaFst {α : ℝ} (hα : 0 ≤ α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (deriv (extremalWAlphaFst α)) z =
      ∑' k : ℕ,
        ((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * z ^ k) := by
  have heq : EqOn (deriv (extremalWAlphaFst α))
      (fun w : ℂ ↦ 1 + ∑' k : ℕ,
        ((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          w ^ (k + 1)) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [deriv_extremalWAlphaFst hα hw]
    congr 1
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  rw [Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
  have hc_bound : ∀ k : ℕ,
      |2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))| ≤ 2 := by
    intro k
    have hd_pos := wAlpha_shift_denom_pos hα k
    have hd_ge := add_two_le_wAlpha_shift_denom hα k
    rw [abs_of_pos (div_pos (by positivity) hd_pos), div_le_iff₀ hd_pos]
    linarith
  have htot := (hasDerivAt_const z (1 : ℂ)).add
    (hasDerivAt_tsum_complex_pow_add_one hc_bound hz)
  change deriv ((fun _ : ℂ ↦ (1 : ℂ)) + _) z = _
  simpa [zero_add] using htot.deriv

/-- Differential equation `h*_α'(z) + α z h*_α''(z) = (1 + z) / (1 - z)` on `ball (0 : ℂ) 1`
for `0 ≤ α`. -/
theorem deriv_add_smul_deriv_deriv_extremalWAlphaFst {α : ℝ} (hα : 0 ≤ α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalWAlphaFst α) z + (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z =
      Complex.cayleyCaratheodoryKernel z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hs_geom : Summable (fun k : ℕ ↦ (2 : ℂ) * z ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ ↦ z ^ k) := summable_geometric_of_norm_lt_one hz1
    have h2 : Summable (fun k : ℕ ↦ z ^ (k + 1)) := by
      simpa [pow_succ'] using h1.mul_left z
    simpa [mul_assoc] using h2.mul_left (2 : ℂ)
  have hs1 : Summable (fun k : ℕ ↦
      ((2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
        (((k + 2 : ℕ) : ℂ) * z ^ (k + 1))) := by
    refine Summable.of_norm_bounded hs_geom.norm fun k ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, norm_pow,
      Complex.norm_ofNat, ← mul_assoc]
    have hd_pos := wAlpha_shift_denom_pos hα k
    have hd_ge := add_two_le_wAlpha_shift_denom hα k
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hd_pos)]
    have hcoeff :
        2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * ((k + 2 : ℕ) : ℝ) ≤ 2 := by
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    gcongr
  have hs2 : Summable (fun k : ℕ ↦
      (α : ℂ) * z *
        (((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * z ^ k))) := by
    refine Summable.of_norm_bounded hs_geom.norm fun k ↦ ?_
    have hd_pos := wAlpha_shift_denom_pos hα k
    have hterm : (α : ℂ) * z *
        (((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          (((k + 1 : ℕ) : ℂ) * z ^ k)) =
        ((2 * α * ((k : ℝ) + 2) * ((k : ℝ) + 1) /
          (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) * z ^ (k + 1) := by
      push_cast
      rw [pow_succ' z k]
      ring
    rw [hterm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, norm_pow]
    have hnonneg : 0 ≤ 2 * α * ((k : ℝ) + 2) * ((k : ℝ) + 1) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      positivity
    rw [abs_of_nonneg hnonneg]
    have hcoeff : 2 * α * ((k : ℝ) + 2) * ((k : ℝ) + 1) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      have hid : α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) =
          α * ((k : ℝ) + 2) * ((k : ℝ) + 1) + ((k : ℝ) + 2) := by ring
      rw [hid]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    gcongr
  rw [deriv_extremalWAlphaFst hα hz, deriv_deriv_extremalWAlphaFst hα hz, ← tsum_mul_left,
    add_assoc, ← hs1.tsum_add hs2]
  have hsum_eq :
      (∑' k : ℕ,
        (((2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
            (((k + 2 : ℕ) : ℂ) * z ^ (k + 1)) +
          (α : ℂ) * z *
            (((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
              (((k + 1 : ℕ) : ℂ) * z ^ k)))) =
      ∑' k : ℕ, (2 : ℂ) * z ^ (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    have hd_pos := wAlpha_shift_denom_pos hα k
    have h1 : ((2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
          (((k + 2 : ℕ) : ℂ) * z ^ (k + 1)) +
        (α : ℂ) * z *
          (((2 * ((k : ℝ) + 2) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) *
            (((k + 1 : ℕ) : ℂ) * z ^ k)) =
        (((2 * ((k : ℝ) + 2) + 2 * α * ((k : ℝ) + 2) * ((k : ℝ) + 1)) /
          (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) : ℝ) : ℂ) * z ^ (k + 1) := by
      push_cast
      rw [pow_succ' z k]
      ring
    have hcoeff_one : (2 * ((k : ℝ) + 2) + 2 * α * ((k : ℝ) + 2) * ((k : ℝ) + 1)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) = 2 := by
      rw [div_eq_iff hd_pos.ne']
      ring
    rw [h1, hcoeff_one]
    push_cast
    ring
  rw [hsum_eq, tsum_mul_left]
  have hgeom_val : (∑' k : ℕ, z ^ (k + 1)) = z / (1 - z) := by
    have h1 : (∑' k : ℕ, z ^ (k + 1)) = z * ∑' k : ℕ, z ^ k := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_succ' z k]
    rw [h1, tsum_geometric_of_norm_lt_one hz1]
    ring
  have h1z : (1 - z : ℂ) ≠ 0 := by
    intro h
    have hz_eq : z = 1 := sub_eq_zero.mp (by linear_combination -h)
    rw [hz_eq, norm_one] at hz1
    exact lt_irrefl 1 hz1
  rw [hgeom_val, Complex.cayleyCaratheodoryKernel_apply]
  field_simp [h1z]
  ring

/-- The extremal pair `(extremalWAlphaFst α, extremalWAlphaSnd)` belongs to
$\mathcal{W}^0_{\mathcal{H}}(\alpha)$ for every `0 ≤ α`. -/
theorem isClassWAlpha_extremalWAlpha {α : ℝ} (hα : 0 ≤ α) :
    IsClassWAlpha α (extremalWAlphaFst α) extremalWAlphaSnd := by
  have hdiff : DifferentiableOn ℂ (extremalWAlphaFst α) (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hasDerivAt_id z).add
      (hasDerivAt_tsum_complex_pow_add_two
        (abs_extremalWAlpha_coeff_le hα) hz)).differentiableAt.differentiableWithinAt
  have h0 : extremalWAlphaFst α 0 = 0 := by simp [extremalWAlphaFst]
  have hd0 : deriv (extremalWAlphaFst α) 0 = 1 := by
    rw [deriv_extremalWAlphaFst hα (mem_ball_self zero_lt_one)]
    simp
  have hg0 : ∀ z : ℂ, deriv extremalWAlphaSnd z = 0 := fun z ↦ by
    change deriv (fun _ : ℂ ↦ (0 : ℂ)) z = 0
    simp
  have hgg0 : deriv (deriv extremalWAlphaSnd) 0 = 0 := by
    have heq : EqOn (deriv extremalWAlphaSnd) (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
      fun z _ ↦ hg0 z
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq)]
    simp
  refine ⟨⟨⟨hdiff, differentiableOn_const 0, h0, hd0, rfl⟩, hg0 0⟩, ?_⟩
  intro z hz
  have hggz : deriv (deriv extremalWAlphaSnd) z = 0 := by
    have heq : EqOn (deriv extremalWAlphaSnd) (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
      fun w _ ↦ hg0 w
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq)]
    simp
  rw [hg0 z, hggz, mul_zero, add_zero, norm_zero,
    deriv_add_smul_deriv_deriv_extremalWAlphaFst hα hz]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- Maclaurin coefficients of `extremalWAlphaFst α` for `n ≥ 2`:
`taylorCoeffZero (extremalWAlphaFst α) n = 2 / (α n^2 + (1 - α) n)`. -/
theorem taylorCoeffZero_extremalWAlphaFst_of_two_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    taylorCoeffZero (extremalWAlphaFst α) n =
      ((2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) : ℝ) : ℂ) := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hode : EqOn
      (fun z : ℂ ↦ deriv (extremalWAlphaFst α) z +
        (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z)
      Complex.cayleyCaratheodoryKernel (ball (0 : ℂ) 1) :=
    fun _ hz ↦ deriv_add_smul_deriv_deriv_extremalWAlphaFst hα hz
  have hit_eq : iteratedDeriv (n - 1)
      (fun z : ℂ ↦ deriv (extremalWAlphaFst α) z +
        (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z) 0 =
      iteratedDeriv (n - 1) Complex.cayleyCaratheodoryKernel 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (n - 1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hode)
  have hf_an : AnalyticOnNhd ℂ (extremalWAlphaFst α) (ball (0 : ℂ) 1) :=
    fun w hw ↦ (isClassWAlpha_extremalWAlpha hα).1.1.1.analyticAt (isOpen_ball.mem_nhds hw)
  have hadd_it := iteratedDeriv_add (n := n - 1) (x := (0 : ℂ))
    (hf_an.deriv 0 (mem_ball_self zero_lt_one)).contDiffAt
    (((analyticAt_const (v := (α : ℂ))).mul analyticAt_id).mul
      (hf_an.deriv.deriv 0 (mem_ball_self zero_lt_one))).contDiffAt
  have hit_lhs : taylorCoeffZero (deriv (extremalWAlphaFst α)) (n - 1) +
      taylorCoeffZero (fun z : ℂ ↦ (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z) (n - 1) =
      2 := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← add_div]
    change (iteratedDeriv (n - 1) (deriv (extremalWAlphaFst α)) 0 +
      iteratedDeriv (n - 1) ((fun x : ℂ ↦ (α : ℂ)) * id *
        deriv (deriv (extremalWAlphaFst α))) 0) / ((n - 1).factorial : ℂ) = 2
    rw [← hadd_it]
    change iteratedDeriv (n - 1)
      (fun z : ℂ ↦ deriv (extremalWAlphaFst α) z +
        (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z) 0 /
      ((n - 1).factorial : ℂ) = 2
    rw [hit_eq, iteratedDeriv_cayleyCaratheodoryKernel_zero hm1]
  have hmul_alpha :
      taylorCoeffZero (fun z : ℂ ↦ (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z) (n - 1) =
      (α : ℂ) *
        taylorCoeffZero (fun z : ℂ ↦ z * deriv (deriv (extremalWAlphaFst α)) z) (n - 1) := by
    rw [taylorCoeffZero_def, taylorCoeffZero_def]
    have heq_f : (fun z : ℂ ↦ (α : ℂ) * z * deriv (deriv (extremalWAlphaFst α)) z) =
        fun z : ℂ ↦ (α : ℂ) * (z * deriv (deriv (extremalWAlphaFst α)) z) := by
      ext z; ring
    rw [heq_f, iteratedDeriv_const_mul_field (α : ℂ), mul_div_assoc]
  have hidx1 : (n - 2) + 1 = n - 1 := by omega
  have hidx2 : (n - 1) + 1 = n := by omega
  rw [hmul_alpha, ← hidx1,
    taylorCoeffZero_id_mul_succ hf_an.deriv.deriv.differentiableOn] at hit_lhs
  rw [taylorCoeffZero_deriv, hidx1, hidx2] at hit_lhs
  rw [taylorCoeffZero_deriv, hidx1] at hit_lhs
  rw [taylorCoeffZero_deriv, hidx2] at hit_lhs
  have hcast_c : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  rw [hcast_c] at hit_lhs
  have hden_pos : 0 < α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) := by
    have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ n) 0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [Nat.cast_zero, zero_add] at h1
    linarith
  have hden_c : ((α : ℂ) * (n : ℂ) ^ 2 + (1 - (α : ℂ)) * (n : ℂ)) ≠ 0 := by
    have : ((α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    simpa using this
  have hlin_c : (n : ℂ) * taylorCoeffZero (extremalWAlphaFst α) n +
      (α : ℂ) * (((n : ℂ) - 1) * ((n : ℂ) * taylorCoeffZero (extremalWAlphaFst α) n)) =
      ((α : ℂ) * (n : ℂ) ^ 2 + (1 - (α : ℂ)) * (n : ℂ)) *
        taylorCoeffZero (extremalWAlphaFst α) n := by ring
  rw [hlin_c] at hit_lhs
  calc taylorCoeffZero (extremalWAlphaFst α) n
      = (((α : ℂ) * (n : ℂ) ^ 2 + (1 - (α : ℂ)) * (n : ℂ)) *
          taylorCoeffZero (extremalWAlphaFst α) n) /
          ((α : ℂ) * (n : ℂ) ^ 2 + (1 - (α : ℂ)) * (n : ℂ)) := by
        rw [mul_div_cancel_left₀ _ hden_c]
    _ = 2 / ((α : ℂ) * (n : ℂ) ^ 2 + (1 - (α : ℂ)) * (n : ℂ)) := by rw [hit_lhs]
    _ = ((2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) : ℝ) : ℂ) := by
        simp [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]

/-- Nonnegativity of the radial lower-bound series
`r + ∑' k, 2 * (-1)^(k + 1) / (α * (k + 2)^2 + (1 - α) * (k + 2)) * r^(k + 2)`
for `0 ≤ α` and `0 ≤ r < 1`. -/
lemma radial_lower_WAlpha_nonneg {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
  let a : ℕ → ℝ := fun k ↦ 2 * (-1 : ℝ) ^ (k + 1) /
    (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2)
  have hs_a : Summable a := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left 1) fun k ↦ ?_
    dsimp only [a]
    have hd_pos := wAlpha_shift_denom_pos hα k
    have hd_ge := add_two_le_wAlpha_shift_denom hα k
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hd_pos,
      abs_of_nonneg (pow_nonneg hr0 _)]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one hd_pos]; linarith
    have hpow : r ^ (k + 2) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    nlinarith [pow_nonneg hr0 (k + 2)]
  rw [← hs_a.sum_add_tsum_nat_add 1]
  have hs_tail : Summable (fun k : ℕ ↦ a (k + 1)) := (summable_nat_add_iff 1).mpr hs_a
  have hev : Summable (fun j : ℕ ↦ a (2 * j + 1)) :=
    hs_tail.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun j : ℕ ↦ a (2 * j + 2)) :=
    hs_tail.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hpair_eq : (∑' k : ℕ, a (k + 1)) = ∑' j : ℕ, (a (2 * j + 1) + a (2 * j + 2)) := by
    rw [hev.tsum_add hodd]
    have hpart : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, (a (2 * j + 1) + a (2 * j + 2)) =
          ∑ k ∈ Finset.range (2 * n), a (k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have ht1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (a (2 * j + 1) + a (2 * j + 2)))
        atTop (𝓝 ((∑' j : ℕ, a (2 * j + 1)) + (∑' j : ℕ, a (2 * j + 2)))) := by
      rw [← hev.tsum_add hodd]
      exact (hev.add hodd).hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (2 * n), a (k + 1))
        atTop (𝓝 (∑' k : ℕ, a (k + 1))) :=
      hs_tail.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    simp_rw [hpart] at ht1
    exact (tendsto_nhds_unique ht1 ht2).symm
  have hpair_nonneg : 0 ≤ ∑' j : ℕ, (a (2 * j + 1) + a (2 * j + 2)) := by
    refine tsum_nonneg fun j ↦ ?_
    dsimp only [a]
    have hd1 : 0 < α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3) := by
      convert wAlpha_shift_denom_pos hα (2 * j + 1) using 2 <;> push_cast <;> ring
    have hd2 : 0 < α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4) := by
      convert wAlpha_shift_denom_pos hα (2 * j + 2) using 2 <;> push_cast <;> ring
    have hs1 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hs2 : (-1 : ℝ) ^ (2 * j + 2 + 1) = -1 := by
      rw [show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul]; norm_num
    have h1 : 2 * (-1 : ℝ) ^ (2 * j + 1 + 1) /
        (α * ((2 * j + 1 : ℕ) + 2 : ℝ) ^ 2 + (1 - α) * ((2 * j + 1 : ℕ) + 2 : ℝ)) *
        r ^ (2 * j + 1 + 2) =
        2 * r ^ (2 * j + 3) / (α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3)) := by
      rw [hs1]; push_cast; ring
    have h2 : 2 * (-1 : ℝ) ^ (2 * j + 2 + 1) /
        (α * ((2 * j + 2 : ℕ) + 2 : ℝ) ^ 2 + (1 - α) * ((2 * j + 2 : ℕ) + 2 : ℝ)) *
        r ^ (2 * j + 2 + 2) =
        -(2 * r ^ (2 * j + 4) / (α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4))) := by
      rw [hs2]; push_cast; ring
    rw [h1, h2]
    have hd_le : α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3) ≤
        α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hr_pow : r ^ (2 * j + 4) ≤ r ^ (2 * j + 3) :=
      pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hdiv_le : 2 * r ^ (2 * j + 4) /
        (α * ((2 * j : ℝ) + 4) ^ 2 + (1 - α) * ((2 * j : ℝ) + 4)) ≤
        2 * r ^ (2 * j + 3) / (α * ((2 * j : ℝ) + 3) ^ 2 + (1 - α) * ((2 * j : ℝ) + 3)) :=
      div_le_div₀ (by positivity) (by gcongr) hd1 hd_le
    linarith
  have hhead : 0 ≤ r + a 0 := by
    dsimp only [a]
    norm_num
    have hden0 : α * 4 + (1 - α) * 2 = 2 * (α + 1) := by ring
    rw [hden0]
    have heq : r + -2 / (2 * (α + 1)) * r ^ 2 = r * (1 - r / (α + 1)) := by
      field_simp [(by linarith : α + 1 ≠ 0)]
      ring
    rw [heq]
    have hrat : r / (α + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
  rw [Finset.sum_range_one, hpair_eq]
  linarith

/-- Exact boundary distance `d(f^*_α(0), ∂f^*_α(𝔻)) = d_α` (`lowerDistWAlpha α`) for
`0 ≤ α < 1`. -/
theorem boundaryDistAtZero_extremalWAlpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) =
      lowerDistWAlpha α := by
  have hf := isClassWAlpha_extremalWAlpha hα0
  refine boundaryDistAtZero_eq_of_sphere_inf_eq
    (L_fn := fun r ↦ r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2))
    (fun r hr ↦ ?_) (tendsto_radial_lower_WAlpha hα0)
  refine le_antisymm ?_ ?_
  · have hneg_mem : (-(r : ℂ)) ∈ sphere (0 : ℂ) r := by
      simp [Real.norm_of_nonneg hr.1.le]
    have hbdd : BddBelow
        ((fun z : ℂ ↦ ‖harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd z -
          harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd 0‖) '' sphere (0 : ℂ) r) := by
      refine ⟨0, fun _ hmem ↦ ?_⟩
      obtain ⟨_, _, rfl⟩ := hmem
      exact norm_nonneg _
    have hle := csInf_le hbdd ⟨-(r : ℂ), hneg_mem, rfl⟩
    dsimp only at hle
    have hval : harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd (-(r : ℂ)) -
        harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd 0 =
        -(((r + ∑' k : ℕ, 2 * (-1 : ℝ) ^ (k + 1) /
          (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) : ℝ) : ℂ)) := by
      simp only [harmonicMap_apply, extremalWAlphaFst, extremalWAlphaSnd, map_zero, add_zero]
      push_cast
      have hterm : (∑' k : ℕ,
          (2 / ((α : ℂ) * ((k : ℂ) + 2) ^ 2 + (1 - (α : ℂ)) * ((k : ℂ) + 2))) *
            (-(r : ℂ)) ^ (k + 2)) =
          -(∑' k : ℕ, (2 * (-1 : ℂ) ^ (k + 1) /
            ((α : ℂ) * ((k : ℂ) + 2) ^ 2 + (1 - (α : ℂ)) * ((k : ℂ) + 2)) *
            (r : ℂ) ^ (k + 2))) := by
        rw [← tsum_neg]
        refine tsum_congr fun k ↦ ?_
        have hpow : (-(r : ℂ)) ^ (k + 2) = (-1 : ℂ) ^ (k + 2) * (r : ℂ) ^ (k + 2) := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hsign : (-1 : ℂ) ^ (k + 2) = -((-1 : ℂ) ^ (k + 1)) := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
        rw [hpow, hsign]
        ring
      rw [hterm]
      simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, add_zero, sub_zero]
      ring
    have hnonneg := radial_lower_WAlpha_nonneg hα0 hr.1.le hr.2
    rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hle
    exact hle
  · have hne : ((fun z : ℂ ↦ ‖harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd z -
        harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd 0‖) '' sphere (0 : ℂ) r).Nonempty := by
      refine ⟨_, (r : ℂ), ?_, rfl⟩
      simp [Real.norm_of_nonneg hr.1.le]
    refine le_csInf hne fun _ hmem ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hmem
    dsimp only
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr.2
    have hlow := hf.radial_lower_le_norm_harmonicMap hα0 hα1 hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at hlow
    rwa [hf.1.harmonicMap_zero, sub_zero]

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f^*_α` at `z = (r : ℂ)` when `3 ≤ N`
(so `t = (N - 1) / 2 ≥ 1`, separating the $n = 1$ summand $(|a_1| + |b_1|)^2 = 1$). -/
theorem refinedBohrRogosinskiSum_extremalWAlpha_of_three_le
    {α : ℝ} (hα : 0 ≤ α) {m N : ℕ} (hN : 3 ≤ N) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m N (r : ℂ) r =
      phiWAlpha N m α μ lam ((N - 1) / 2) r + lowerDistWAlpha α := by
  set t : ℕ := (N - 1) / 2
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  have ht0 : t ≠ 0 := by omega
  have hf := isClassWAlpha_extremalWAlpha hα
  have hfz : ‖harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd (r : ℂ)‖ =
      upperBoundWAlpha α r := by
    have hnonneg : 0 ≤ upperBoundWAlpha α r := by
      rw [upperBoundWAlpha_def]
      refine add_nonneg hr0 (tsum_nonneg fun k ↦ ?_)
      exact mul_nonneg (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le)
        (pow_nonneg hr0 _)
    have hval : harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd (r : ℂ) =
        ((upperBoundWAlpha α r : ℝ) : ℂ) := by
      simp only [harmonicMap_apply, extremalWAlphaFst, extremalWAlphaSnd, upperBoundWAlpha_def,
        map_zero, add_zero]
      push_cast
      rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcoeff_norm : ∀ n : ℕ, 2 ≤ n →
      ‖taylorCoeffZero (extremalWAlphaFst α) n‖ + ‖taylorCoeffZero extremalWAlphaSnd n‖ =
        2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) := by
    intro n hn
    have hg0 : taylorCoeffZero extremalWAlphaSnd n = 0 := by
      unfold extremalWAlphaSnd
      simp [taylorCoeffZero_def]
    have hden_pos : 0 < α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) := by
      have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ n) 0
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      simp only [Nat.cast_zero, zero_add] at h1
      linarith
    rw [taylorCoeffZero_extremalWAlphaFst_of_two_le hα hn, hg0, norm_zero, add_zero,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by norm_num) hden_pos.le)]
  have hlin :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalWAlphaFst α) (k + N)‖ +
        ‖taylorCoeffZero extremalWAlphaSnd (k + N)‖) * r ^ (k + N)) =
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) *
        r ^ (k + N) := by
    refine tsum_congr fun k ↦ ?_
    rw [hcoeff_norm (k + N) (by omega)]
    push_cast
    ring
  have hmu_fin :
      (∑ n ∈ Finset.Icc 1 t,
        (‖taylorCoeffZero (extremalWAlphaFst α) n‖ +
          ‖taylorCoeffZero extremalWAlphaSnd n‖) ^ 2) =
      1 + 4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 t)
      (fun n ↦ (‖taylorCoeffZero (extremalWAlphaFst α) n‖ +
        ‖taylorCoeffZero extremalWAlphaSnd n‖) ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩)
    have herase : (Finset.Icc 1 t).erase 1 = Finset.Icc 2 t := by
      ext n; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at hsplit
    have hn1 : (‖taylorCoeffZero (extremalWAlphaFst α) 1‖ +
        ‖taylorCoeffZero extremalWAlphaSnd 1‖) ^ 2 = 1 := by
      simp [hf.1.taylorCoeffZero_fst_one, hf.1.taylorCoeffZero_snd_one]
    have hrest : ∑ n ∈ Finset.Icc 2 t,
        (‖taylorCoeffZero (extremalWAlphaFst α) n‖ +
          ‖taylorCoeffZero extremalWAlphaSnd n‖) ^ 2 =
        4 * ∑ n ∈ Finset.Icc 2 t, 1 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have h2n : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hcoeff_norm n h2n, div_pow]
      ring
    linarith
  have hlam_sum :
      (∑' k : ℕ, (‖taylorCoeffZero (extremalWAlphaFst α) (k + t + 1)‖ +
        ‖taylorCoeffZero extremalWAlphaSnd (k + t + 1)‖) ^ 2 * r ^ (2 * (k + t + 1))) =
      4 * ∑' k : ℕ, r ^ (2 * (k + (t + 1))) /
        (α * ((k : ℝ) + ((t : ℝ) + 1)) ^ 2 + (1 - α) * ((k : ℝ) + ((t : ℝ) + 1))) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hcoeff_norm (k + t + 1) (by omega)]
    push_cast
    rw [div_pow]
    ring
  rw [refinedBohrRogosinskiSum_def, phiWAlpha_def]
  dsimp only
  rw [show (N - 1) / 2 = t from rfl, hfz, hlin, hmu_fin, hlam_sum]
  simp only [ht0, ↓reduceIte]
  ring

/-- **Sharpness of Theorem 2.3** ($N \ge 3$): For $0 \le \alpha < 1$, $\mu, \lambda \ge 0$,
$1 \le m$, and $3 \le N$, the extremal mapping $f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$
attains equality at $r = R^{m, N, t}_{3, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ for every
$r \in (R^{m, N, t}_{3, \mu, \lambda}(\alpha), 1)$. -/
theorem sharpness_refinedBohrRogosinskiSum_WAlpha
    {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 3 ≤ N) :
    let R := bohrRadiusWAlpha N m α μ lam ((N - 1) / 2)
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m N (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m N (r : ℂ) r := by
  intro R
  set t : ℕ := (N - 1) / 2
  obtain ⟨hR_Ioo, hR_eq⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ N) hm hα0 hμ hlam t
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 hN μ lam hR_Ioo.1.le hR_Ioo.2,
      hR_eq, zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiWAlpha (by omega : 2 ≤ N) hm hα0 hμ hlam t) hR_Ioo hR_eq).2 r hr
    rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 hN μ lam
      (hR_Ioo.1.trans hr.1).le hr.2, hdist]
    linarith

end ExtremalWAlpha

/-! ### Small-$N$ Refined Bohr–Rogosinski Inequalities for $\mathcal{W}^0_{\mathcal{H}}(\alpha)$
(Corollary 2.3) -/

section CorollaryWAlpha

/-- Auxiliary functional $\mathcal{C}_{m, N}(r)$ in Corollary 2.3. -/
@[expose] noncomputable def CAlpha (α : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  (upperBoundWAlpha α r) ^ m +
    (∑' k : ℕ, 2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)) -
    lowerDistWAlpha α

/-- Definitional expansion of `CAlpha`. -/
theorem CAlpha_def (α : ℝ) (m N : ℕ) (r : ℝ) :
    CAlpha α m N r =
      (upperBoundWAlpha α r) ^ m +
        (∑' k : ℕ,
            2 / (α * ((k : ℝ) + (N : ℝ)) ^ 2 + (1 - α) * ((k : ℝ) + (N : ℝ))) * r ^ (k + N)) -
        lowerDistWAlpha α :=
  rfl

/-- Determining function for Corollary 2.3(i) ($N = 1, t = 0$), separating the $n = 1$ linear
summand $(|a_1| + |b_1|) r = r$ and the $n = 1$ quadratic summand $(|a_1| + |b_1|)^2 r^2 = r^2$. -/
@[expose] noncomputable def phiWAlphaN1 (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  r + CAlpha α m 2 r + lam * (1 + r / (1 - r)) *
    (r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2)

/-- Definitional expansion of `phiWAlphaN1`. -/
theorem phiWAlphaN1_def (α : ℝ) (m : ℕ) (lam r : ℝ) :
    phiWAlphaN1 α m lam r =
      r + CAlpha α m 2 r + lam * (1 + r / (1 - r)) *
        (r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
          (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) :=
  rfl

/-- Determining function for Corollary 2.3(ii) ($N = 2, t = 0$), separating the $n = 1$ quadratic
summand $(|a_1| + |b_1|)^2 r^2 = r^2$. -/
@[expose] noncomputable def phiWAlphaN2 (α : ℝ) (m : ℕ) (lam r : ℝ) : ℝ :=
  CAlpha α m 2 r + lam * (1 + r / (1 - r)) *
    (r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2)

/-- Definitional expansion of `phiWAlphaN2`. -/
theorem phiWAlphaN2_def (α : ℝ) (m : ℕ) (lam r : ℝ) :
    phiWAlphaN2 α m lam r =
      CAlpha α m 2 r + lam * (1 + r / (1 - r)) *
        (r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
          (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) :=
  rfl

/-- Determining function for Corollary 2.3(iii) ($N = 3, t = 1$), with the repaired factor
$\mu$ in front of $\frac{r^3}{1 - r}$. -/
noncomputable def phiWAlphaN3 (α : ℝ) (m : ℕ) (μ lam r : ℝ) : ℝ :=
  CAlpha α m 3 r + μ * (r ^ 3 / (1 - r)) +
    lam * (1 + r / (1 - r)) *
      ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2

/-- Determining function for Corollary 2.3(iv) ($N = 4, t = 1$), with the repaired factor
$\mu$ in front of $\frac{r^4}{1 - r}$. -/
noncomputable def phiWAlphaN4 (α : ℝ) (m : ℕ) (μ lam r : ℝ) : ℝ :=
  CAlpha α m 4 r + μ * (r ^ 4 / (1 - r)) +
    lam * (1 + r / (1 - r)) *
      ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2

/-- The unique root $R^{m, 1, 0}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.3(i). -/
noncomputable def bohrRadiusWAlphaN1 (α : ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN1 α m lam r = 0

/-- The unique root $R^{m, 2, 0}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.3(ii). -/
noncomputable def bohrRadiusWAlphaN2 (α : ℝ) (m : ℕ) (lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN2 α m lam r = 0

/-- The unique root $R^{m, 3, 1}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.3(iii). -/
noncomputable def bohrRadiusWAlphaN3 (α : ℝ) (m : ℕ) (μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN3 α m μ lam r = 0

/-- The unique root $R^{m, 4, 1}_{3, \mu, \lambda}(\alpha) \in (0, 1)$ in Corollary 2.3(iv). -/
noncomputable def bohrRadiusWAlphaN4 (α : ℝ) (m : ℕ) (μ lam : ℝ) : ℝ :=
  Classical.epsilon fun r : ℝ ↦ r ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN4 α m μ lam r = 0

/-- Algebraic relation between `phiWAlphaN2` and `phiWAlpha 2 m α 0 lam 1`. -/
lemma phiWAlphaN2_eq_phiWAlpha (α : ℝ) (m : ℕ) (lam x : ℝ) :
    phiWAlphaN2 α m lam x = phiWAlpha 2 m α 0 lam 1 x + lam * (1 + x / (1 - x)) * x ^ 2 := by
  rw [phiWAlpha_def]
  unfold phiWAlphaN2 CAlpha
  have hemp : Finset.Icc 2 1 = ∅ := by decide
  rw [hemp]
  simp only [Nat.cast_ofNat, one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
    mul_one, zero_mul, Nat.cast_one]
  have hts : (∑' k : ℕ, 4 * x ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) =
      4 * ∑' k : ℕ, x ^ (2 * (k + (1 + 1))) /
        (α * ((k : ℝ) + (1 + 1)) ^ 2 + (1 - α) * ((k : ℝ) + (1 + 1))) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [hts]
  ring

/-- Identity equating `phiWAlphaN3` with `phiWAlpha 3 m α μ lam 1`. -/
lemma phiWAlphaN3_eq_phiWAlpha (α : ℝ) (m : ℕ) (μ lam x : ℝ) :
    phiWAlphaN3 α m μ lam x = phiWAlpha 3 m α μ lam 1 x := by
  rw [phiWAlpha_def]
  unfold phiWAlphaN3 CAlpha
  have hemp : Finset.Icc 2 1 = ∅ := by decide
  rw [hemp]
  simp only [one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
    mul_one, Nat.cast_one, add_assoc]
  have hts : (∑' k : ℕ, 4 * x ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) =
      4 * ∑' k : ℕ, x ^ (2 * (k + (1 + 1))) /
        (α * ((k : ℝ) + (1 + 1)) ^ 2 + (1 - α) * ((k : ℝ) + (1 + 1))) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1; ext k; ring
  rw [hts]
  ring

/-- Identity equating `phiWAlphaN4` with `phiWAlpha 4 m α μ lam 1`. -/
lemma phiWAlphaN4_eq_phiWAlpha (α : ℝ) (m : ℕ) (μ lam x : ℝ) :
    phiWAlphaN4 α m μ lam x = phiWAlpha 4 m α μ lam 1 x := by
  rw [phiWAlpha_def]
  unfold phiWAlphaN4 CAlpha
  have hemp : Finset.Icc 2 1 = ∅ := by decide
  rw [hemp]
  simp only [one_ne_zero, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero,
    mul_one, Nat.cast_one, add_assoc]
  have hts : (∑' k : ℕ, 4 * x ^ (2 * (k + 2)) /
        (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) =
      4 * ∑' k : ℕ, x ^ (2 * (k + (1 + 1))) /
        (α * ((k : ℝ) + (1 + 1)) ^ 2 + (1 - α) * ((k : ℝ) + (1 + 1))) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1; ext k; ring
  rw [hts]
  ring

/-- Continuity of `phiWAlphaN2 α m lam` on `[0, 1)` for `0 ≤ α`. -/
lemma continuousOn_phiWAlphaN2 {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (lam : ℝ) :
    ContinuousOn (phiWAlphaN2 α m lam) (Ico 0 1) := by
  have heq : phiWAlphaN2 α m lam =
      fun x ↦ phiWAlpha 2 m α 0 lam 1 x + lam * (1 + x / (1 - x)) * x ^ 2 := by
    ext x; exact phiWAlphaN2_eq_phiWAlpha α m lam x
  rw [heq]
  have h1r : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ≠ 0 := fun x hx ↦ by linarith [hx.2]
  exact (continuousOn_phiWAlpha (by omega : 2 ≤ 2) m hα 0 lam 1).add
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.div (continuous_const.sub continuous_id).continuousOn h1r))).mul
      (continuous_pow 2).continuousOn)

/-- Continuity of `phiWAlphaN1 α m lam` on `[0, 1)` for `0 ≤ α`. -/
lemma continuousOn_phiWAlphaN1 {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (lam : ℝ) :
    ContinuousOn (phiWAlphaN1 α m lam) (Ico 0 1) := by
  have heq : phiWAlphaN1 α m lam = fun x ↦ x + phiWAlphaN2 α m lam x := by
    ext x; unfold phiWAlphaN1 phiWAlphaN2; ring
  rw [heq]
  exact continuousOn_id.add (continuousOn_phiWAlphaN2 hα m lam)

/-- Strict monotonicity of `phiWAlphaN2 α m lam` on `[0, 1)` for `1 ≤ m`, `0 ≤ α`, `0 ≤ lam`. -/
lemma strictMonoOn_phiWAlphaN2 {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (phiWAlphaN2 α m lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [phiWAlphaN2_eq_phiWAlpha, phiWAlphaN2_eq_phiWAlpha]
  have h1 := strictMonoOn_phiWAlpha (by omega : 2 ≤ 2) hm hα le_rfl hlam 1 hr₁ hr₂ hlt
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have hr₂0 : 0 ≤ r₂ := hr₂.1
  have hrat_le : 1 + r₁ / (1 - r₁) ≤ 1 + r₂ / (1 - r₂) := by
    have h1r₂ : 0 < 1 - r₂ := by linarith [hr₂.2]
    gcongr
  have hrat_nonneg : 0 ≤ 1 + r₁ / (1 - r₁) :=
    add_nonneg zero_le_one (div_nonneg hr₁0 (by linarith [hr₁.2]))
  have hsq_le : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  have hextra : lam * (1 + r₁ / (1 - r₁)) * r₁ ^ 2 ≤ lam * (1 + r₂ / (1 - r₂)) * r₂ ^ 2 := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul hrat_le hsq_le (sq_nonneg r₁) (hrat_nonneg.trans hrat_le)) hlam
  linarith

/-- Strict monotonicity of `phiWAlphaN1 α m lam` on `[0, 1)` for `1 ≤ m`, `0 ≤ α`, `0 ≤ lam`. -/
lemma strictMonoOn_phiWAlphaN1 {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (phiWAlphaN1 α m lam) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hm2 := strictMonoOn_phiWAlphaN2 hα hlam hm hr₁ hr₂ hlt
  have h1 : phiWAlphaN1 α m lam r₁ = r₁ + phiWAlphaN2 α m lam r₁ := by
    unfold phiWAlphaN1 phiWAlphaN2; ring
  have h2 : phiWAlphaN1 α m lam r₂ = r₂ + phiWAlphaN2 α m lam r₂ := by
    unfold phiWAlphaN1 phiWAlphaN2; ring
  linarith

private lemma phiWAlphaN2_zero_neg {α : ℝ} (hα : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ) :
    phiWAlphaN2 α m lam 0 < 0 := by
  rw [phiWAlphaN2_eq_phiWAlpha]
  rw [phiWAlpha_def, upperBoundWAlpha_def]
  have hm0 : m ≠ 0 := by omega
  have ht0 : ∀ k : ℕ, 2 * (k + (1 + 1)) ≠ 0 := fun _ ↦ by omega
  simp only [Nat.cast_ofNat, zero_pow (Nat.succ_ne_zero _), zero_pow hm0,
    zero_pow (ht0 _), zero_div, mul_zero, zero_mul, tsum_zero,
    one_ne_zero, ↓reduceIte, add_zero, sub_zero, zero_sub]
  linarith [(lowerDistWAlpha_pos_and_lt_one hα).1]

/-- Existence and uniqueness of `bohrRadiusWAlphaN2 α m lam ∈ (0, 1)` in Corollary 2.3(ii). -/
theorem existsUnique_bohrRadiusWAlphaN2 {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN2 α m lam R = 0 := by
  set R₀ := bohrRadiusWAlpha 2 m α 0 lam 1
  obtain ⟨hR₀, hroot₀⟩ := bohrRadiusWAlpha_spec (by omega : 2 ≤ 2) hm hα le_rfl hlam 1
  have hnonneg : 0 ≤ phiWAlphaN2 α m lam R₀ := by
    rw [phiWAlphaN2_eq_phiWAlpha, hroot₀, zero_add]
    have hR₀0 : 0 ≤ R₀ := hR₀.1.le
    exact mul_nonneg
      (mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hR₀0 (by linarith [hR₀.2]))))
      (sq_nonneg R₀)
  have hneg := phiWAlphaN2_zero_neg hα hm lam
  have hcont : ContinuousOn (phiWAlphaN2 α m lam) (Icc 0 R₀) :=
    (continuousOn_phiWAlphaN2 hα m lam).mono (Icc_subset_Ico_right hR₀.2)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hR₀.1.le hcont ⟨hneg.le, hnonneg⟩
  have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, hR_Icc.2.trans_lt hR₀.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_phiWAlphaN2 hα hlam hm
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
    linarith
  · rfl
  · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
    linarith

/-- Specification of `bohrRadiusWAlphaN2 α m lam`. -/
theorem bohrRadiusWAlphaN2_spec {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    bohrRadiusWAlphaN2 α m lam ∈ Ioo (0 : ℝ) 1 ∧
      phiWAlphaN2 α m lam (bohrRadiusWAlphaN2 α m lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusWAlphaN2 hα hlam hm).exists

/-- Existence and uniqueness of `bohrRadiusWAlphaN1 α m lam ∈ (0, 1)` in Corollary 2.3(i). -/
theorem existsUnique_bohrRadiusWAlphaN1 {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN1 α m lam R = 0 := by
  set R₂ := bohrRadiusWAlphaN2 α m lam
  obtain ⟨hR₂, hroot₂⟩ := bohrRadiusWAlphaN2_spec hα hlam hm
  have hpos : 0 < phiWAlphaN1 α m lam R₂ := by
    have hrel : phiWAlphaN1 α m lam R₂ = R₂ + phiWAlphaN2 α m lam R₂ := by
      unfold phiWAlphaN1 phiWAlphaN2; ring
    linarith [hR₂.1]
  have hneg : phiWAlphaN1 α m lam 0 < 0 := by
    have hrel : phiWAlphaN1 α m lam 0 = phiWAlphaN2 α m lam 0 := by
      unfold phiWAlphaN1 phiWAlphaN2; ring
    rw [hrel]
    exact phiWAlphaN2_zero_neg hα hm lam
  have hcont : ContinuousOn (phiWAlphaN1 α m lam) (Icc 0 R₂) :=
    (continuousOn_phiWAlphaN1 hα m lam).mono (Icc_subset_Ico_right hR₂.2)
  obtain ⟨R, hR_Icc, hR_eq⟩ := intermediate_value_Icc hR₂.1.le hcont ⟨hneg.le, hpos.le⟩
  have hR_ne0 : R ≠ 0 := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_neR₂ : R ≠ R₂ := fun h ↦ by rw [h] at hR_eq; linarith
  have hR_Ioo : R ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hR_Icc.1 hR_ne0.symm, (lt_of_le_of_ne hR_Icc.2 hR_neR₂).trans hR₂.2⟩
  refine ⟨R, ⟨hR_Ioo, hR_eq⟩, fun R' ⟨hR'_Ioo, hR'_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_phiWAlphaN1 hα hlam hm
  rcases lt_trichotomy R' R with hlt | rfl | hgt
  · have := hmono (Ioo_subset_Ico_self hR'_Ioo) (Ioo_subset_Ico_self hR_Ioo) hlt
    linarith
  · rfl
  · have := hmono (Ioo_subset_Ico_self hR_Ioo) (Ioo_subset_Ico_self hR'_Ioo) hgt
    linarith

/-- Specification of `bohrRadiusWAlphaN1 α m lam`. -/
theorem bohrRadiusWAlphaN1_spec {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    bohrRadiusWAlphaN1 α m lam ∈ Ioo (0 : ℝ) 1 ∧
      phiWAlphaN1 α m lam (bohrRadiusWAlphaN1 α m lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusWAlphaN1 hα hlam hm).exists

/-- Existence and uniqueness of `bohrRadiusWAlphaN3 α m μ lam ∈ (0, 1)` in Corollary 2.3(iii). -/
theorem existsUnique_bohrRadiusWAlphaN3 {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN3 α m μ lam R = 0 := by
  simp_rw [phiWAlphaN3_eq_phiWAlpha]
  exact existsUnique_bohrRadiusWAlpha (by omega : 2 ≤ 3) hm hα hμ hlam 1

/-- Specification of `bohrRadiusWAlphaN3 α m μ lam`. -/
theorem bohrRadiusWAlphaN3_spec {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    bohrRadiusWAlphaN3 α m μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiWAlphaN3 α m μ lam (bohrRadiusWAlphaN3 α m μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusWAlphaN3 hα hμ hlam hm).exists

/-- Existence and uniqueness of `bohrRadiusWAlphaN4 α m μ lam ∈ (0, 1)` in Corollary 2.3(iv). -/
theorem existsUnique_bohrRadiusWAlphaN4 {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! R : ℝ, R ∈ Ioo (0 : ℝ) 1 ∧ phiWAlphaN4 α m μ lam R = 0 := by
  simp_rw [phiWAlphaN4_eq_phiWAlpha]
  exact existsUnique_bohrRadiusWAlpha (by omega : 2 ≤ 4) hm hα hμ hlam 1

/-- Specification of `bohrRadiusWAlphaN4 α m μ lam`. -/
theorem bohrRadiusWAlphaN4_spec {α μ lam : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    bohrRadiusWAlphaN4 α m μ lam ∈ Ioo (0 : ℝ) 1 ∧
      phiWAlphaN4 α m μ lam (bohrRadiusWAlphaN4 α m μ lam) = 0 :=
  Classical.epsilon_spec (existsUnique_bohrRadiusWAlphaN4 hα hμ hlam hm).exists

private lemma summable_wAlpha_tail2 {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2)) := by
  have hden_ge : ∀ k : ℕ, (1 : ℝ) ≤ α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) := by
    intro k
    have h1 := add_two_le_wAlpha_shift_denom hα k
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine Summable.of_nonneg_of_le (fun k ↦ by
    have : 0 ≤ α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2) := by linarith [hden_ge k]
    positivity) (fun k ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left 2)
  have hdg := hden_ge k
  have hcoeff : 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpow : r ^ (k + 2) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  nlinarith [pow_nonneg hr0 (k + 2)]

private lemma IsClassWAlpha.tail2_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2)) ≤
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
  have hs_rhs := summable_wAlpha_tail2 hα hr0 hr1
  have hterm : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) ≤
        2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le hα (by omega : 2 ≤ k + 2)
    push_cast at hc
    gcongr
  exact Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hs_rhs) hs_rhs

private lemma IsClassWAlpha.quad_tail_zero_le {α : ℝ} (hα : 0 ≤ α) {h g : ℂ → ℂ}
    (hf : IsClassWAlpha α h g) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) ≤
    r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * r ^ (2 * (k + 2)) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) := by
    have h1 := (summable_pow_sq_div_wAlpha_denom_sq hα (by omega : 1 ≤ 2) hr0 hr1.le).mul_left 4
    refine h1.congr fun k ↦ ?_
    push_cast; ring
  have hterm_tail : ∀ k : ℕ,
      (‖taylorCoeffZero h (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) ≤
      4 * r ^ (2 * (k + 2)) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
    intro k
    have hc := hf.norm_taylorCoeffZero_add_le hα (by omega : 2 ≤ k + 1 + 0 + 1)
    push_cast at hc
    have hidx : k + 1 + 0 + 1 = k + 2 := by omega
    have hden : (k : ℝ) + 1 + 0 + 1 = (k : ℝ) + 2 := by ring
    rw [hidx] at hc ⊢
    rw [hden] at hc
    calc (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) ^ 2 * r ^ (2 * (k + 2))
        ≤ (2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2))) ^ 2 *
            r ^ (2 * (k + 2)) := by gcongr
      _ = 4 * r ^ (2 * (k + 2)) /
            (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
          rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero h (k + 0 + 1)‖ +
      ‖taylorCoeffZero g (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_tail hmaj_tail
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  have htail_le := Summable.tsum_le_tsum hterm_tail ((summable_nat_add_iff 1).mpr hs_all) hmaj_tail
  linarith

/-- **Corollary 2.3(i)** ($N = 1$, repaired $n = 1$ summands): For
$f \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$, $\lambda \ge 0$, and
$1 \le m$, we have $S^f_{\mu, \lambda, m, 1}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 1, 0}_{3, \mu, \lambda}(\alpha)$. -/
theorem cor_2_3_N1 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusWAlphaN1 α m lam) :
    refinedBohrRogosinskiSum h g μ lam m 1 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN1_spec hα0 hlam hm
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundWAlpha α r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hα0 hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have hmaj2 := summable_wAlpha_tail2 hα0 hr0 hr1
  have hs1 : Summable (fun k : ℕ ↦
      (‖taylorCoeffZero h (k + 1)‖ + ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj2
    have hc := hf.norm_taylorCoeffZero_add_le hα0 (by omega : 2 ≤ k + 1 + 1)
    push_cast at hc
    have hidx : k + 1 + 1 = k + 2 := by omega
    have hden : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hidx] at hc ⊢
    rw [hden] at hc
    gcongr
  have hlin1 :
      (∑' k : ℕ, (‖taylorCoeffZero h (k + 1)‖ + ‖taylorCoeffZero g (k + 1)‖) * r ^ (k + 1)) ≤
      r + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    have htail2 := hf.tail2_le hα0 hr0 hr1
    have heq : (∑' k : ℕ, (‖taylorCoeffZero h (k + 1 + 1)‖ +
        ‖taylorCoeffZero g (k + 1 + 1)‖) * r ^ (k + 1 + 1)) =
        ∑' k : ℕ, (‖taylorCoeffZero h (k + 2)‖ + ‖taylorCoeffZero g (k + 2)‖) * r ^ (k + 2) := by
      congr 1
    rw [heq] at htail2
    linarith
  have hquad := hf.quad_tail_zero_le hα0 hr0 hr1
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  have hmono_R := (strictMonoOn_phiWAlphaN1 hα0 hlam hm).monotoneOn ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hdist := hf.boundaryDistAtZero_ge hα0 hα1
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiWAlphaN1 CAlpha at hmono_R hroot
  simp only [Nat.cast_ofNat] at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hquad hfac_lam]

/-- **Corollary 2.3(ii)** ($N = 2$, repaired $n = 1$ quadratic summand): For
$f \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with $0 \le \alpha < 1$, $\lambda \ge 0$, and
$1 \le m$, we have $S^f_{\mu, \lambda, m, 2}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 2, 0}_{3, \mu, \lambda}(\alpha)$. -/
theorem cor_2_3_N2 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusWAlphaN2 α m lam) :
    refinedBohrRogosinskiSum h g μ lam m 2 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN2_spec hα0 hlam hm
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr1
  have hfz_pow : ‖harmonicMap h g z‖ ^ m ≤ (upperBoundWAlpha α r) ^ m := by
    have h1 := hf.norm_harmonicMap_le hα0 hz_ball
    rw [mem_sphere_zero_iff_norm.mp hz] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 m
  have htail2 := hf.tail2_le hα0 hr0 hr1
  have hquad := hf.quad_tail_zero_le hα0 hr0 hr1
  have hfac_lam : 0 ≤ lam * (1 + r / (1 - r)) :=
    mul_nonneg hlam (add_nonneg zero_le_one (div_nonneg hr0 (by linarith)))
  have hmono_R := (strictMonoOn_phiWAlphaN2 hα0 hlam hm).monotoneOn ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hdist := hf.boundaryDistAtZero_ge hα0 hα1
  have hdiv : (2 - 1) / 2 = 0 := by decide
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  unfold phiWAlphaN2 CAlpha at hmono_R hroot
  simp only [Nat.cast_ofNat] at hmono_R hroot
  linarith [mul_le_mul_of_nonneg_left hquad hfac_lam]

/-- **Corollary 2.3(iii)** ($N = 3$): For $f \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 3}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 3, 1}_{3, \mu, \lambda}(\alpha)$. -/
theorem cor_2_3_N3 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusWAlphaN3 α m μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 3 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN3_spec hα0 hμ hlam hm
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hsub := hf.refinedBohrRogosinskiSum_sub_le_phiWAlpha (m := m) (N := 3) hα0 hμ hlam
    (by omega : 2 ≤ 3) hz hr0 hr1
  have h1 : (3 - 1 : ℕ) / 2 = 1 := by norm_num
  rw [h1] at hsub
  have hmono : phiWAlpha 3 m α μ lam 1 r ≤ phiWAlpha 3 m α μ lam 1 (bohrRadiusWAlphaN3 α m μ lam) :=
    (strictMonoOn_phiWAlpha (by omega : 2 ≤ 3) hm hα0 hμ hlam 1).monotoneOn
      ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hroot' : phiWAlpha 3 m α μ lam 1 (bohrRadiusWAlphaN3 α m μ lam) = 0 := by
    rw [← phiWAlphaN3_eq_phiWAlpha]; exact hroot
  have hdist := hf.boundaryDistAtZero_ge hα0 hα1
  linarith

/-- **Corollary 2.3(iv)** ($N = 4$): For $f \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ with
$0 \le \alpha < 1$, $\mu, \lambda \ge 0$, and $1 \le m$, we have
$S^f_{\mu, \lambda, m, 4}(z, r) \le d(f(0), \partial f(\mathbb{D}))$ for all
$|z| = r \le R^{m, 4, 1}_{3, \mu, \lambda}(\alpha)$. -/
theorem cor_2_3_N4 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) {h g : ℂ → ℂ} (hf : IsClassWAlpha α h g)
    {z : ℂ} {r : ℝ} (hz : z ∈ sphere (0 : ℂ) r) (hr0 : 0 ≤ r)
    (hrR : r ≤ bohrRadiusWAlphaN4 α m μ lam) :
    refinedBohrRogosinskiSum h g μ lam m 4 z r ≤ boundaryDistAtZero (harmonicMap h g) := by
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN4_spec hα0 hμ hlam hm
  have hr1 : r < 1 := hrR.trans_lt hR.2
  have hsub := hf.refinedBohrRogosinskiSum_sub_le_phiWAlpha (m := m) (N := 4) hα0 hμ hlam
    (by omega : 2 ≤ 4) hz hr0 hr1
  have h1 : (4 - 1 : ℕ) / 2 = 1 := by norm_num
  rw [h1] at hsub
  have hmono : phiWAlpha 4 m α μ lam 1 r ≤ phiWAlpha 4 m α μ lam 1 (bohrRadiusWAlphaN4 α m μ lam) :=
    (strictMonoOn_phiWAlpha (by omega : 2 ≤ 4) hm hα0 hμ hlam 1).monotoneOn
      ⟨hr0, hr1⟩ ⟨hR.1.le, hR.2⟩ hrR
  have hroot' : phiWAlpha 4 m α μ lam 1 (bohrRadiusWAlphaN4 α m μ lam) = 0 := by
    rw [← phiWAlphaN4_eq_phiWAlpha]; exact hroot
  have hdist := hf.boundaryDistAtZero_ge hα0 hα1
  linarith

/-! ### Exact Extremal Evaluations and Sharpness of Corollary 2.3 -/

private lemma extremalWAlpha_norm_at_real {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r) :
    ‖harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd (r : ℂ)‖ = upperBoundWAlpha α r := by
  have hnonneg : 0 ≤ upperBoundWAlpha α r := by
    rw [upperBoundWAlpha_def]
    refine add_nonneg hr0 (tsum_nonneg fun k ↦ ?_)
    exact mul_nonneg (div_nonneg (by norm_num) (wAlpha_shift_denom_pos hα k).le)
      (pow_nonneg hr0 _)
  have hval : harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd (r : ℂ) =
      ((upperBoundWAlpha α r : ℝ) : ℂ) := by
    simp only [harmonicMap_apply, extremalWAlphaFst, extremalWAlphaSnd, upperBoundWAlpha_def,
      map_zero, add_zero]
    push_cast
    rfl
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hnonneg]

private lemma extremalWAlpha_coeff_norm_of_two_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero (extremalWAlphaFst α) n‖ + ‖taylorCoeffZero extremalWAlphaSnd n‖ =
      2 / (α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ)) := by
  have hg0 : taylorCoeffZero extremalWAlphaSnd n = 0 := by
    unfold extremalWAlphaSnd
    simp [taylorCoeffZero_def]
  have hden_pos : 0 < α * (n : ℝ) ^ 2 + (1 - α) * (n : ℝ) := by
    have h1 := add_le_wAlpha_general_denom hα (by omega : 1 ≤ n) 0
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [Nat.cast_zero, zero_add] at h1
    linarith
  rw [taylorCoeffZero_extremalWAlphaFst_of_two_le hα hn, hg0, norm_zero, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by norm_num) hden_pos.le)]

private lemma extremalWAlpha_quad_tail_zero_eq {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (‖taylorCoeffZero (extremalWAlphaFst α) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalWAlphaSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) =
    r ^ 2 + ∑' k : ℕ, 4 * r ^ (2 * (k + 2)) /
      (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
  have hf := isClassWAlpha_extremalWAlpha hα
  have hmaj_tail : Summable (fun k : ℕ ↦
      4 * r ^ (2 * (k + 2)) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2) := by
    have h1 := (summable_pow_sq_div_wAlpha_denom_sq hα (by omega : 1 ≤ 2) hr0 hr1.le).mul_left 4
    refine h1.congr fun k ↦ ?_
    push_cast; ring
  have hterm_eq : ∀ k : ℕ,
      (‖taylorCoeffZero (extremalWAlphaFst α) (k + 1 + 0 + 1)‖ +
        ‖taylorCoeffZero extremalWAlphaSnd (k + 1 + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 1 + 0 + 1)) =
      4 * r ^ (2 * (k + 2)) / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) ^ 2 := by
    intro k
    have hidx : k + 1 + 0 + 1 = k + 2 := by omega
    rw [hidx, extremalWAlpha_coeff_norm_of_two_le hα (by omega : 2 ≤ k + 2)]
    push_cast
    rw [div_pow]; ring
  have hs_all : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalWAlphaFst α) (k + 0 + 1)‖ +
      ‖taylorCoeffZero extremalWAlphaSnd (k + 0 + 1)‖) ^ 2 * r ^ (2 * (k + 0 + 1))) := by
    rw [← summable_nat_add_iff 1]
    exact hmaj_tail.congr fun k ↦ (hterm_eq k).symm
  rw [← hs_all.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
    hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, one_pow, mul_one, one_mul]
  congr 1
  exact tsum_congr hterm_eq

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f^*_α` at `z = (r : ℂ)` for $N = 1$. -/
theorem refinedBohrRogosinskiSum_extremalWAlpha_N1 {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 1 (r : ℂ) r =
      phiWAlphaN1 α m lam r + lowerDistWAlpha α := by
  have hf := isClassWAlpha_extremalWAlpha hα
  have hmaj2 := summable_wAlpha_tail2 hα hr0 hr1
  have hs1 : Summable (fun k : ℕ ↦ (‖taylorCoeffZero (extremalWAlphaFst α) (k + 1)‖ +
      ‖taylorCoeffZero extremalWAlphaSnd (k + 1)‖) * r ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hmaj2.congr fun k ↦ ?_
    have hidx : k + 1 + 1 = k + 2 := by omega
    rw [hidx, extremalWAlpha_coeff_norm_of_two_le hα (by omega : 2 ≤ k + 2)]
    push_cast; rfl
  have htail1 : (∑' k : ℕ, (‖taylorCoeffZero (extremalWAlphaFst α) (k + 1)‖ +
      ‖taylorCoeffZero extremalWAlphaSnd (k + 1)‖) * r ^ (k + 1)) =
      r + ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    rw [← hs1.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, zero_add, hf.1.taylorCoeffZero_fst_one,
      hf.1.taylorCoeffZero_snd_one, norm_one, norm_zero, add_zero, pow_one, one_mul]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hidx : k + 1 + 1 = k + 2 := by omega
    rw [hidx, extremalWAlpha_coeff_norm_of_two_le hα (by omega : 2 ≤ k + 2)]
    push_cast; rfl
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  simp only [Nat.sub_self, Nat.zero_div, ↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalWAlpha_norm_at_real hα hr0, htail1, extremalWAlpha_quad_tail_zero_eq hα hr0 hr1]
  unfold phiWAlphaN1 CAlpha
  simp only [Nat.cast_ofNat]
  ring

/-- Exact evaluation of `refinedBohrRogosinskiSum` on `f^*_α` at `z = (r : ℂ)` for $N = 2$. -/
theorem refinedBohrRogosinskiSum_extremalWAlpha_N2 {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (μ lam : ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 2 (r : ℂ) r =
      phiWAlphaN2 α m lam r + lowerDistWAlpha α := by
  have hdiv : (2 - 1) / 2 = 0 := by decide
  have htail2 : (∑' k : ℕ, (‖taylorCoeffZero (extremalWAlphaFst α) (k + 2)‖ +
      ‖taylorCoeffZero extremalWAlphaSnd (k + 2)‖) * r ^ (k + 2)) =
      ∑' k : ℕ, 2 / (α * ((k : ℝ) + 2) ^ 2 + (1 - α) * ((k : ℝ) + 2)) * r ^ (k + 2) := by
    refine tsum_congr fun k ↦ ?_
    rw [extremalWAlpha_coeff_norm_of_two_le hα (by omega : 2 ≤ k + 2)]
    push_cast; rfl
  rw [refinedBohrRogosinskiSum_def]
  dsimp only
  rw [hdiv]
  simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
  rw [extremalWAlpha_norm_at_real hα hr0, htail2, extremalWAlpha_quad_tail_zero_eq hα hr0 hr1]
  unfold phiWAlphaN2 CAlpha
  simp only [Nat.cast_ofNat]
  ring

/-- **Sharpness of Corollary 2.3(i)** ($N = 1$):
$f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 1, 0}_{3, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_3_N1 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusWAlphaN1 α m lam
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 1 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 1 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN1_spec hα0 hlam hm
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalWAlpha_N1 hα0 m μ lam hR.1.le hR.2, hroot, zero_add,
      hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiWAlphaN1 hα0 hlam hm) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalWAlpha_N1 hα0 m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.3(ii)** ($N = 2$):
$f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 2, 0}_{3, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_3_N2 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hlam : 0 ≤ lam)
    {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusWAlphaN2 α m lam
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 2 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 2 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN2_spec hα0 hlam hm
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalWAlpha_N2 hα0 m μ lam hR.1.le hR.2, hroot, zero_add,
      hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiWAlphaN2 hα0 hlam hm) hR hroot).2 r hr
    rw [refinedBohrRogosinskiSum_extremalWAlpha_N2 hα0 m μ lam (hR.1.trans hr.1).le hr.2, hdist]
    linarith

/-- **Sharpness of Corollary 2.3(iii)** ($N = 3$):
$f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 3, 1}_{3, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_3_N3 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusWAlphaN3 α m μ lam
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 3 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 3 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN3_spec hα0 hμ hlam hm
  have hroot' : phiWAlpha 3 m α μ lam 1 R = 0 := by
    rw [← phiWAlphaN3_eq_phiWAlpha]; exact hroot
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hdiv : (3 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 3) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiWAlpha (by omega : 2 ≤ 3) hm hα0 hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 3) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

/-- **Sharpness of Corollary 2.3(iv)** ($N = 4$):
$f^*_\alpha \in \mathcal{W}^0_{\mathcal{H}}(\alpha)$ attains equality at
$r = R^{m, 4, 1}_{3, \mu, \lambda}(\alpha)$ and strictly exceeds
$d(f^*_\alpha(0), \partial f^*_\alpha(\mathbb{D}))$ for every $r \in (R, 1)$. -/
theorem sharpness_cor_2_3_N4 {α μ lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) {m : ℕ} (hm : 1 ≤ m) :
    let R := bohrRadiusWAlphaN4 α m μ lam
    refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 4 (R : ℂ) R =
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) ∧
    ∀ r ∈ Ioo R 1,
      boundaryDistAtZero (harmonicMap (extremalWAlphaFst α) extremalWAlphaSnd) <
        refinedBohrRogosinskiSum (extremalWAlphaFst α) extremalWAlphaSnd μ lam m 4 (r : ℂ) r := by
  intro R
  obtain ⟨hR, hroot⟩ := bohrRadiusWAlphaN4_spec hα0 hμ hlam hm
  have hroot' : phiWAlpha 4 m α μ lam 1 R = 0 := by
    rw [← phiWAlphaN4_eq_phiWAlpha]; exact hroot
  have hdist := boundaryDistAtZero_extremalWAlpha hα0 hα1
  have hdiv : (4 - 1) / 2 = 1 := by decide
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 4) μ lam
      hR.1.le hR.2, hdiv, hroot', zero_add, hdist]
  · have hpos := (nonpos_and_pos_of_strictMono_root
      (strictMonoOn_phiWAlpha (by omega : 2 ≤ 4) hm hα0 hμ hlam 1) hR hroot').2 r hr
    rw [refinedBohrRogosinskiSum_extremalWAlpha_of_three_le hα0 (by omega : 3 ≤ 4) μ lam
      (hR.1.trans hr.1).le hr.2, hdiv, hdist]
    linarith

end CorollaryWAlpha

end Papers.arxiv_2212_05710
