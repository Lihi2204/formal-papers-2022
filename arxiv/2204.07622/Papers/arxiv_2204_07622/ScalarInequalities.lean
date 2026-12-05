module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Furuichi, Mohammad Sababheh, Hamid
   Reza Moradi, "Operator inequalities via the triangle inequality", arXiv:2204.07622 (v1),
   https://arxiv.org/abs/2204.07622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Triangle Refinements, Angles, and Auxiliary Functions

This module formalizes Section 1 and Section 2.1 of Furuichi–Sababheh–Moradi (`arXiv:2204.07622v1`),
along with the monotonicity of the auxiliary scalar functions `mu` and `gamma` and explicit
counterexamples for two identities stated in Remark 2.3.

## Main declarations

* `Papers.arxiv_2204_07622.minWeight`, `Papers.arxiv_2204_07622.refined_jensen_le`,
  `Papers.arxiv_2204_07622.hermite_hadamard_bounds`
* `Papers.arxiv_2204_07622.convexOn_univ_norm_add_mul`,
  `Papers.arxiv_2204_07622.norm_half_add_le_integral_and_le_half_add_norm`,
  `Papers.arxiv_2204_07622.norm_add_le_two_mul_integral_and_le_add_norm`,
  `Papers.arxiv_2204_07622.norm_convex_combo_le_sub_two_mul_minWeight`,
  `Papers.arxiv_2204_07622.reverse_triangle_sub_div_two_mul_minWeight_le`
* `Papers.arxiv_2204_07622.innerAngle`, `Papers.arxiv_2204_07622.realInnerAngle`,
  `Papers.arxiv_2204_07622.mu`,
  `Papers.arxiv_2204_07622.norm_inner_le_integral_mul_norm_and_le`,
  `Papers.arxiv_2204_07622.norm_inner_le_mu_mul_norm`,
  `Papers.arxiv_2204_07622.abs_cos_le_mu_and_mu_le_one`
* `Papers.arxiv_2204_07622.mu_eq_abs_sin_cot_sq_log`,
  `Papers.arxiv_2204_07622.mu_eq_cos_cot_log`,
  `Papers.arxiv_2204_07622.two_mul_div_sq_add_one_lt_log`,
  `Papers.arxiv_2204_07622.strictAntiOn_mu_Icc_zero_pi_div_two`,
  `Papers.arxiv_2204_07622.strictMonoOn_mu_Icc_pi_div_two_pi`,
  `Papers.arxiv_2204_07622.hasDerivAt_mu`, `Papers.arxiv_2204_07622.half_le_mu_and_mu_le_one`
* `Papers.arxiv_2204_07622.gamma`, `Papers.arxiv_2204_07622.gamma_nonneg_and_le_abs_cos`,
  `Papers.arxiv_2204_07622.isGreatest_gamma_Ioo`,
  `Papers.arxiv_2204_07622.reverse_cauchy_schwarz_gamma`,
  `Papers.arxiv_2204_07622.antitoneOn_gamma_Icc_zero_pi_div_two`,
  `Papers.arxiv_2204_07622.monotoneOn_gamma_Icc_pi_div_two_pi`,
  `Papers.arxiv_2204_07622.hasDerivAt_gamma`
* `Papers.arxiv_2204_07622.gamma_sup_ne_cos_at_pi`,
  `Papers.arxiv_2204_07622.exists_complex_inner_ne_norm_mul_cos_innerAngle`

## Source correspondence

Read against `main.tex` (`arXiv:2204.07622v1`):

* Section 1 (Eq. (1.2)–(1.4)): `minWeight`, `refined_jensen_le`, `hermite_hadamard_bounds`,
  `norm_add_le_two_mul_integral_and_le_add_norm`.
* Section 2.1 (Theorem 2.1, Corollary 2.1, Eq. (2.1), Remark 2.1):
  `convexOn_univ_norm_add_mul`, `norm_half_add_le_integral_and_le_half_add_norm`,
  `innerAngle`, `abs_cos_innerAngle_mul_norm`, `norm_inner_le_integral_mul_norm_and_le`,
  `abs_cos_le_mu_and_mu_le_one`.
* Closed-form and monotonicity of `mu` (Lemma 2.1, Eq. (2.2), Proposition 2.1, Corollary 2.2,
  Corollary 2.3): `mu_eq_abs_sin_cot_sq_log`, `mu_eq_cos_cot_log`,
  `two_mul_div_sq_add_one_le_log`, `two_mul_div_sq_add_one_lt_log`,
  `log_le_two_mul_div_sq_add_one`, `antitoneOn_mu_Icc_zero_pi_div_two`,
  `strictAntiOn_mu_Icc_zero_pi_div_two`, `monotoneOn_mu_Icc_pi_div_two_pi`,
  `strictMonoOn_mu_Icc_pi_div_two_pi`, `hasDerivAt_mu`, `half_le_mu_and_mu_le_one`,
  `mu_le_of_lt_on_Icc_zero_pi_div_two`, `mu_le_of_lt_on_Icc_pi_div_two_pi`.
* Reverse triangle inequality and `gamma` (Theorem 2.3, Remark 2.3, Eq. (2.3), Proposition 2.2):
  `norm_convex_combo_le_sub_two_mul_minWeight`, `reverse_triangle_sub_div_two_mul_minWeight_le`,
  `gamma`, `gamma_nonneg_and_le_abs_cos`, `isGreatest_gamma_Ioo`,
  `innerAngle_eq_zero_or_pi_imp_norm_inner_eq`, `realInnerAngle_eq_zero_or_pi_imp_norm_inner_eq`,
  `reverse_cauchy_schwarz_gamma`, `antitoneOn_gamma_Icc_zero_pi_div_two`,
  `monotoneOn_gamma_Icc_pi_div_two_pi`, `gamma_mem_Icc_zero_one`, `hasDerivAt_gamma`.

## Formalization notes

Two statements in Remark 2.3 (`main.tex`, lines 334 and 357 of
`arXiv:2204.07622v1`) require refinement over `ℂ` and on `[0, π]` (see also
`Papers/arxiv_2204_07622/README.md`):

1. The identity `max_t γ_t(θ) = cos θ` omits the absolute value when `θ ∈ (π / 2, π]`; the
   actual maximum over `t ∈ (0, 1)` is `|cos θ|` (`isGreatest_gamma_Ioo`), with an explicit
   counterexample at `θ = π` in `gamma_sup_ne_cos_at_pi`.
2. The justification `⟪x, y⟫ = ‖x‖ ‖y‖ cos ∠_{x,y}` does not hold in general over `ℂ` because
   `∠_{x,y}` is defined using `‖⟪x, y⟫‖`, whereas `⟪x, y⟫` may be negative or non-real
   (`exists_complex_inner_ne_norm_mul_cos_innerAngle`).
-/

@[expose] public section

namespace Papers.arxiv_2204_07622

open scoped InnerProductSpace

/-! ### Section 1: Weight `minWeight` and Convexity Refinements -/

/-- The midpoint-distance weight `min t (1 - t)` appearing in refined Jensen and reverse
triangle inequalities. -/
def minWeight (t : ℝ) : ℝ := min t (1 - t)

/-- Unfolding lemma for `minWeight`. -/
theorem minWeight_def (t : ℝ) : minWeight t = min t (1 - t) := by rfl

@[simp]
lemma minWeight_zero : minWeight 0 = 0 := by
  simp [minWeight]

@[simp]
lemma minWeight_one : minWeight 1 = 0 := by
  simp [minWeight]

@[simp]
lemma minWeight_inv_two : minWeight 2⁻¹ = 2⁻¹ := by
  norm_num [minWeight]

/-- Midpoint evaluation `minWeight (1 / 2) = 1 / 2`. -/
lemma minWeight_half : minWeight (1 / 2) = 1 / 2 := by
  norm_num [minWeight]

/-- Symmetry of `minWeight` under `t ↦ 1 - t`. -/
lemma minWeight_one_sub (t : ℝ) : minWeight (1 - t) = minWeight t := by
  simp [minWeight, min_comm]

/-- Nonnegativity of `minWeight` on `[0, 1]`. -/
lemma minWeight_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ minWeight t :=
  le_min ht.1 (sub_nonneg.mpr ht.2)

/-- Strict positivity of `minWeight` on `(0, 1)`. -/
lemma minWeight_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 0 < minWeight t :=
  lt_min ht.1 (sub_pos.mpr ht.2)

/-- Upper bound `2 * minWeight t ≤ 1` for all `t : ℝ`. -/
lemma two_mul_minWeight_le_one (t : ℝ) : 2 * minWeight t ≤ 1 := by
  rw [minWeight_def]
  linarith [min_le_left t (1 - t), min_le_right t (1 - t)]

/-- Refined Jensen inequality with midpoint correction term on a convex subset `J ⊆ ℝ`. -/
theorem refined_jensen_le {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) {a b t : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (ht : t ∈ Set.Icc 0 1) :
    f ((1 - t) * a + t * b) + 2 * minWeight t * ((f a + f b) / 2 - f ((a + b) / 2)) ≤
      (1 - t) * f a + t * f b := by
  have hmid : (a + b) / 2 ∈ J := by
    have hconv := hf.1 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa [smul_eq_mul, add_div, div_eq_inv_mul, mul_add] using hconv
  rcases le_total t (1 / 2) with hle | hge
  · have hmin : minWeight t = t := min_eq_left (by linarith)
    have h1 : 0 ≤ 1 - 2 * t := by linarith
    have h2 : 0 ≤ 2 * t := by linarith [ht.1]
    have hsum : (1 - 2 * t) + 2 * t = 1 := by ring
    have hineq := hf.2 ha hmid h1 h2 hsum
    simp only [smul_eq_mul] at hineq
    have hx : (1 - 2 * t) * a + 2 * t * ((a + b) / 2) = (1 - t) * a + t * b := by ring
    rw [hx] at hineq
    rw [hmin]
    linarith
  · have hmin : minWeight t = 1 - t := min_eq_right (by linarith)
    have h1 : 0 ≤ 2 * (1 - t) := by linarith [ht.2]
    have h2 : 0 ≤ 2 * t - 1 := by linarith
    have hsum : 2 * (1 - t) + (2 * t - 1) = 1 := by ring
    have hineq := hf.2 hmid hb h1 h2 hsum
    simp only [smul_eq_mul] at hineq
    have hx : 2 * (1 - t) * ((a + b) / 2) + (2 * t - 1) * b = (1 - t) * a + t * b := by ring
    rw [hx] at hineq
    rw [hmin]
    linarith

/-- Hermite–Hadamard double inequality for convex interval-integrable functions on `[a, b]`. -/
theorem hermite_hadamard_bounds {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hint : IntervalIntegrable f MeasureTheory.volume a b) :
    f ((a + b) / 2) ≤ (1 / (b - a)) * (∫ t in a..b, f t) ∧
      (1 / (b - a)) * (∫ t in a..b, f t) ≤ (f a + f b) / 2 := by
  simpa only [one_div] using TauCeti.hermiteHadamard_bounds_of_intervalIntegrable hab hf hint

/-! ### Section 2: Scalar Triangle Inequality Refinements -/

/-- Convexity of `t ↦ ‖a + t * b‖` on `ℝ` for arbitrary complex numbers `a, b`. -/
theorem convexOn_univ_norm_add_mul (a b : ℂ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ ‖a + (t : ℂ) * b‖) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hsum : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
  have hcomb : a + (((u • x + v • y : ℝ) : ℂ)) * b =
      (u : ℂ) * (a + (x : ℂ) * b) + (v : ℂ) * (a + (y : ℂ) * b) := by
    simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    calc
      a + (↑u * ↑x + ↑v * ↑y) * b = (↑u + ↑v) * a + (↑u * ↑x + ↑v * ↑y) * b := by
        rw [hsum, one_mul]
      _ = ↑u * (a + ↑x * b) + ↑v * (a + ↑y * b) := by ring
  dsimp only
  rw [hcomb]
  calc
    ‖(u : ℂ) * (a + (x : ℂ) * b) + (v : ℂ) * (a + (y : ℂ) * b)‖
        ≤ ‖(u : ℂ) * (a + (x : ℂ) * b)‖ + ‖(v : ℂ) * (a + (y : ℂ) * b)‖ := norm_add_le _ _
    _ = u * ‖a + (x : ℂ) * b‖ + v * ‖a + (y : ℂ) * b‖ := by
      simp [Complex.norm_real, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]

/-- Integral refinement of the triangle inequality for two complex numbers. -/
theorem norm_half_add_le_integral_and_le_half_add_norm (c d : ℂ) :
    ‖(c + d) / 2‖ ≤ (∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖) ∧
      (∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖) ≤ (‖c‖ + ‖d‖) / 2 := by
  let f : ℝ → ℝ := fun s ↦ ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖
  have hf_eq : f = fun s : ℝ ↦ ‖d + (s : ℂ) * (c - d)‖ := by
    ext s; dsimp only [f]; congr 1; ring
  have hf_conv : ConvexOn ℝ (Set.Icc 0 1) f := by
    rw [hf_eq]
    exact (convexOn_univ_norm_add_mul d (c - d)).subset (Set.subset_univ _) (convex_Icc 0 1)
  have hf_cont : Continuous f := by
    continuity
  have hhh := hermite_hadamard_bounds (zero_lt_one' ℝ) hf_conv (hf_cont.intervalIntegrable 0 1)
  have hmid : f ((0 + 1) / 2) = ‖(c + d) / 2‖ := by
    simp only [f]
    congr 1
    push_cast
    ring
  have havg : (f 0 + f 1) / 2 = (‖c‖ + ‖d‖) / 2 := by
    simp only [f]
    norm_num
    ring
  simpa only [hmid, havg, sub_zero, div_one, one_mul] using hhh

/-- Lower bound in the integral refinement of the triangle inequality. -/
theorem norm_half_add_le_integral (c d : ℂ) :
    ‖(c + d) / 2‖ ≤ ∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖ :=
  (norm_half_add_le_integral_and_le_half_add_norm c d).1

/-- Upper bound in the integral refinement of the triangle inequality. -/
theorem integral_norm_combo_le_half_add_norm (c d : ℂ) :
    (∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖) ≤ (‖c‖ + ‖d‖) / 2 :=
  (norm_half_add_le_integral_and_le_half_add_norm c d).2

/-- Doubled integral refinement of the triangle inequality `‖c + d‖ ≤ ‖c‖ + ‖d‖`. -/
theorem norm_add_le_two_mul_integral_and_le_add_norm (c d : ℂ) :
    ‖c + d‖ ≤ 2 * (∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖) ∧
      2 * (∫ s in (0 : ℝ)..1, ‖(s : ℂ) * c + (1 - (s : ℂ)) * d‖) ≤ ‖c‖ + ‖d‖ := by
  obtain ⟨h1, h2⟩ := norm_half_add_le_integral_and_le_half_add_norm c d
  have hnorm : ‖c + d‖ = 2 * ‖(c + d) / 2‖ := by
    rw [norm_div, Complex.norm_ofNat]
    ring
  exact ⟨by linarith, by linarith⟩

/-- Refined convex combination triangle inequality with midpoint defect. -/
theorem norm_convex_combo_le_sub_two_mul_minWeight (c d : ℂ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ‖(1 - (t : ℂ)) * c + (t : ℂ) * d‖ ≤
      (1 - t) * ‖c‖ + t * ‖d‖ - 2 * minWeight t * ((‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖) := by
  let f : ℝ → ℝ := fun s ↦ ‖c + (s : ℂ) * (d - c)‖
  have hconv : ConvexOn ℝ Set.univ f := convexOn_univ_norm_add_mul c (d - c)
  have hj := refined_jensen_le hconv (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ht
  have hf0 : f 0 = ‖c‖ := by simp [f]
  have hf1 : f 1 = ‖d‖ := by simp [f]
  have hfmid : f ((0 + 1) / 2) = ‖(c + d) / 2‖ := by
    simp only [f]
    congr 1
    push_cast
    ring
  have hft : f ((1 - t) * 0 + t * 1) = ‖(1 - (t : ℂ)) * c + (t : ℂ) * d‖ := by
    simp only [f]
    congr 1
    push_cast
    ring
  rw [hf0, hf1, hfmid, hft] at hj
  linarith

/-- Reverse triangle inequality obtained by rearranging the midpoint defect bound for `t ∈ (0, 1)`.
-/
theorem reverse_triangle_sub_div_two_mul_minWeight_le (c d : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (‖c‖ + ‖d‖) / 2 -
        (1 / (2 * minWeight t)) * ((1 - t) * ‖c‖ + t * ‖d‖ - ‖(1 - (t : ℂ)) * c + (t : ℂ) * d‖) ≤
      ‖(c + d) / 2‖ := by
  have hpos : 0 < 2 * minWeight t := by linarith [minWeight_pos ht]
  have hle := norm_convex_combo_le_sub_two_mul_minWeight c d ⟨ht.1.le, ht.2.le⟩
  have hdiv :
      (1 / (2 * minWeight t)) * (2 * minWeight t * ((‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖)) ≤
        (1 / (2 * minWeight t)) *
          ((1 - t) * ‖c‖ + t * ‖d‖ - ‖(1 - (t : ℂ)) * c + (t : ℂ) * d‖) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hpos.le)
  have hcancel :
      (1 / (2 * minWeight t)) * (2 * minWeight t * ((‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖)) =
        (‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖ := by
    calc
      (1 / (2 * minWeight t)) * (2 * minWeight t * ((‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖)) =
          ((1 / (2 * minWeight t)) * (2 * minWeight t)) * ((‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖) := by
        ring
      _ = (‖c‖ + ‖d‖) / 2 - ‖(c + d) / 2‖ := by
        rw [one_div_mul_cancel hpos.ne', one_mul]
  linarith

/-! ### Section 3: Inner-Product Angles, `mu`, and Refined Cauchy–Schwarz -/

/-- The angle between two vectors `x, y` in a complex inner product space, defined via
`arccos (‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖))`. -/
noncomputable def innerAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ℝ :=
  Real.arccos (‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖))

/-- Unfolding lemma for `innerAngle`. -/
theorem innerAngle_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    innerAngle x y = Real.arccos (‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖)) := by rfl

/-- Symmetry of `innerAngle`. -/
theorem innerAngle_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    innerAngle x y = innerAngle y x := by
  simp only [innerAngle_def, norm_inner_symm, mul_comm ‖x‖ ‖y‖]

/-- Nonnegativity of `innerAngle`. -/
theorem innerAngle_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    0 ≤ innerAngle x y := by
  rw [innerAngle_def]
  exact Real.arccos_nonneg _

/-- Upper bound `innerAngle x y ≤ π / 2`. -/
theorem innerAngle_le_pi_div_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : innerAngle x y ≤ Real.pi / 2 := by
  rw [innerAngle_def]
  exact Real.arccos_le_pi_div_two.mpr
    (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Upper bound `innerAngle x y ≤ π`. -/
theorem innerAngle_le_pi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    innerAngle x y ≤ Real.pi := by
  rw [innerAngle_def]
  exact Real.arccos_le_pi _

/-- Cosine of `innerAngle x y`. -/
theorem cos_innerAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    Real.cos (innerAngle x y) = ‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖) := by
  rw [innerAngle_def, Real.cos_arccos]
  · have hnonneg : 0 ≤ ‖⟪x, y⟫_ℂ‖ / (‖x‖ * ‖y‖) :=
      div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith
  · exact div_le_one_of_le₀ (norm_inner_le_norm x y) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Product identity `cos (innerAngle x y) * ‖x‖ * ‖y‖ = ‖⟪x, y⟫_ℂ‖`. -/
theorem cos_innerAngle_mul_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : Real.cos (innerAngle x y) * ‖x‖ * ‖y‖ = ‖⟪x, y⟫_ℂ‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)
  rw [cos_innerAngle, mul_assoc, div_mul_cancel₀ _ hxy]

/-- Absolute cosine product identity `|cos (innerAngle x y)| * ‖x‖ * ‖y‖ = ‖⟪x, y⟫_ℂ‖`. -/
theorem abs_cos_innerAngle_mul_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : |Real.cos (innerAngle x y)| * ‖x‖ * ‖y‖ = ‖⟪x, y⟫_ℂ‖ := by
  have hcos : 0 ≤ Real.cos (innerAngle x y) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨(innerAngle_nonneg x y).trans' (by linarith [Real.pi_pos]), innerAngle_le_pi_div_two x y⟩
  rw [abs_of_nonneg hcos, cos_innerAngle_mul_norm]

/-- Zero `innerAngle` implies Cauchy–Schwarz equality. -/
theorem innerAngle_eq_zero_imp_norm_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (h : innerAngle x y = 0) :
    ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
  have := cos_innerAngle_mul_norm x y
  rw [h, Real.cos_zero, one_mul] at this
  exact this.symm

/-- Characterization of orthogonality as `innerAngle x y = π / 2`. -/
theorem innerAngle_eq_pi_div_two_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : innerAngle x y = Real.pi / 2 ↔ ⟪x, y⟫_ℂ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [innerAngle]
  by_cases hy : y = 0
  · subst hy; simp [innerAngle]
  have hxy : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)
  rw [innerAngle_def, Real.arccos_eq_pi_div_two]
  simp [hxy]

/-- Real-part inner angle `arccos (Re ⟪x, y⟫_ℂ / (‖x‖ * ‖y‖))`. -/
noncomputable def realInnerAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ℝ :=
  Real.arccos (RCLike.re ⟪x, y⟫_ℂ / (‖x‖ * ‖y‖))

/-- Unfolding lemma for `realInnerAngle`. -/
theorem realInnerAngle_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : realInnerAngle x y = Real.arccos (RCLike.re ⟪x, y⟫_ℂ / (‖x‖ * ‖y‖)) := by rfl

/-- Range `[0, π]` of `realInnerAngle`. -/
theorem realInnerAngle_mem_Icc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : realInnerAngle x y ∈ Set.Icc 0 Real.pi := by
  rw [realInnerAngle_def]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Cosine of `realInnerAngle x y`. -/
theorem cos_realInnerAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    Real.cos (realInnerAngle x y) = RCLike.re ⟪x, y⟫_ℂ / (‖x‖ * ‖y‖) := by
  have hre : |RCLike.re ⟪x, y⟫_ℂ| ≤ ‖x‖ * ‖y‖ :=
    (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
  have hden : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [realInnerAngle_def, Real.cos_arccos]
  · by_cases h0 : ‖x‖ * ‖y‖ = 0
    · simp [h0]
    · rw [le_div_iff₀ (lt_of_le_of_ne hden (Ne.symm h0))]
      linarith [(abs_le.mp hre).1]
  · exact div_le_one_of_le₀ (abs_le.mp hre).2 hden

/-- Product identity for `cos (realInnerAngle x y)`. -/
theorem cos_realInnerAngle_mul_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : Real.cos (realInnerAngle x y) * ‖x‖ * ‖y‖ = RCLike.re ⟪x, y⟫_ℂ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hxy : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)
  rw [cos_realInnerAngle, mul_assoc, div_mul_cancel₀ _ hxy]

/-- Absolute cosine product identity for `realInnerAngle x y`. -/
theorem abs_cos_realInnerAngle_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) :
    |Real.cos (realInnerAngle x y)| * ‖x‖ * ‖y‖ = |RCLike.re ⟪x, y⟫_ℂ| := by
  have h := congrArg abs (cos_realInnerAngle_mul_norm x y)
  simpa [abs_mul, abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)] using h

/-- Endpoint `innerAngle` values `0` or `π` imply Cauchy–Schwarz equality. -/
theorem innerAngle_eq_zero_or_pi_imp_norm_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (h : innerAngle x y = 0 ∨ innerAngle x y = Real.pi) :
    ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
  rcases h with h0 | hpi
  · exact innerAngle_eq_zero_imp_norm_inner_eq h0
  · linarith [innerAngle_le_pi_div_two x y, Real.pi_pos]

/-- Endpoint `realInnerAngle` values `0` or `π` imply Cauchy–Schwarz equality. -/
theorem realInnerAngle_eq_zero_or_pi_imp_norm_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (h : realInnerAngle x y = 0 ∨ realInnerAngle x y = Real.pi) :
    ‖⟪x, y⟫_ℂ‖ = ‖x‖ * ‖y‖ := by
  have habs : |Real.cos (realInnerAngle x y)| = 1 := by
    rcases h with h0 | hpi
    · simp [h0]
    · simp [hpi]
  have hre : ‖x‖ * ‖y‖ = |RCLike.re ⟪x, y⟫_ℂ| := by
    simpa [habs] using abs_cos_realInnerAngle_mul_norm x y
  exact le_antisymm (norm_inner_le_norm x y) (hre.trans_le (Complex.abs_re_le_norm _))

/-- Auxiliary function `μ(θ) = ∫₀¹ |t e^{iθ} + (1 - t) e^{-iθ}| dt`. -/
noncomputable def mu (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ‖(t : ℂ) * Complex.exp (θ * Complex.I) + (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖

/-- Unfolding lemma for `mu`. -/
theorem mu_def (θ : ℝ) :
    mu θ =
      ∫ t in (0 : ℝ)..1,
        ‖(t : ℂ) * Complex.exp (θ * Complex.I) + (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖ :=
  by rfl

private lemma exp_ofReal_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_ofReal_mul_I (θ : ℝ) :
    Complex.exp (-((θ : ℂ) * Complex.I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have heq : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma norm_exp_add_exp_neg_div_two (θ : ℝ) :
    ‖(Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2‖ = |Real.cos θ| := by
  have hcos :
      (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2 = (Real.cos θ : ℂ) := by
    rw [exp_ofReal_mul_I, exp_neg_ofReal_mul_I]
    ring
  rw [hcos, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_mul_I_eq_one (θ : ℝ) : ‖Complex.exp (θ * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_neg_mul_I_eq_one (θ : ℝ) : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  have : -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

/-- Scalar inequality `|cos θ| ≤ μ(θ) ≤ 1` for every `θ : ℝ`. -/
theorem abs_cos_le_mu_and_mu_le_one (θ : ℝ) : |Real.cos θ| ≤ mu θ ∧ mu θ ≤ 1 := by
  have h := norm_half_add_le_integral_and_le_half_add_norm
    (Complex.exp (θ * Complex.I)) (Complex.exp (-(θ * Complex.I)))
  rw [norm_exp_add_exp_neg_div_two, norm_exp_mul_I_eq_one, norm_exp_neg_mul_I_eq_one] at h
  norm_num at h
  simpa only [mu_def] using h

/-- Integral refinement of the Cauchy–Schwarz inequality. -/
theorem norm_inner_le_integral_mul_norm_and_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) :
    ‖⟪x, y⟫_ℂ‖ ≤
        (∫ t in (0 : ℝ)..1,
          ‖(t : ℂ) * Complex.exp (innerAngle x y * Complex.I) +
            (1 - (t : ℂ)) * Complex.exp (-(innerAngle x y * Complex.I))‖) * ‖x‖ * ‖y‖ ∧
      (∫ t in (0 : ℝ)..1,
          ‖(t : ℂ) * Complex.exp (innerAngle x y * Complex.I) +
            (1 - (t : ℂ)) * Complex.exp (-(innerAngle x y * Complex.I))‖) * ‖x‖ * ‖y‖ ≤
        ‖x‖ * ‖y‖ := by
  obtain ⟨h1, h2⟩ := abs_cos_le_mu_and_mu_le_one (innerAngle x y)
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have h1' := mul_le_mul_of_nonneg_right h1 hxy
  have h2' := mul_le_mul_of_nonneg_right h2 hxy
  rw [← mul_assoc, ← mul_assoc, abs_cos_innerAngle_mul_norm] at h1'
  rw [one_mul, ← mul_assoc] at h2'
  simpa only [mu_def] using ⟨h1', h2'⟩

/-- Refined Cauchy–Schwarz inequality in terms of `mu` and `innerAngle`. -/
theorem norm_inner_le_mu_mul_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : ‖⟪x, y⟫_ℂ‖ ≤ mu (innerAngle x y) * ‖x‖ * ‖y‖ :=
  (norm_inner_le_integral_mul_norm_and_le x y).1

/-- Refined real-part Cauchy–Schwarz inequality in terms of `mu` and `realInnerAngle`. -/
theorem abs_re_inner_le_mu_realInnerAngle_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) :
    |RCLike.re ⟪x, y⟫_ℂ| ≤ mu (realInnerAngle x y) * ‖x‖ * ‖y‖ := by
  have h1 := (abs_cos_le_mu_and_mu_le_one (realInnerAngle x y)).1
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  have h1' := mul_le_mul_of_nonneg_right h1 hxy
  rw [← mul_assoc, ← mul_assoc, abs_cos_realInnerAngle_mul_norm] at h1'
  exact h1'

/-! ### Section 4: Closed-Form, Monotonicity, and Bounds of `mu` -/

/-- Trigonometric norm identity `|t e^{iθ} + (1 - t) e^{-iθ}| = √(cos² θ + (2t - 1)² sin² θ)`. -/
theorem norm_exp_combo_eq_sqrt (t θ : ℝ) :
    ‖(t : ℂ) * Complex.exp (θ * Complex.I) + (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖ =
      √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2) := by
  have hcomb :
      (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
          (1 - (t : ℂ)) * Complex.exp (-((θ : ℂ) * Complex.I)) =
        (Real.cos θ : ℂ) + (((2 * t - 1) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [exp_ofReal_mul_I, exp_neg_ofReal_mul_I]
    push_cast
    ring
  rw [hcomb, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im]
  ring_nf

/-- Algebraic identity rewriting `cos² θ + (2t - 1)² sin² θ` as `1 - 4 t (1 - t) sin² θ`. -/
theorem cos_sq_add_two_mul_sub_one_sq_sin_sq (t θ : ℝ) :
    Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2 = 1 - 4 * t * (1 - t) * Real.sin θ ^ 2 := by
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Integral representation of `mu θ` via `√(cos² θ + (2t - 1)² sin² θ)`. -/
theorem mu_eq_integral_sqrt (θ : ℝ) :
    mu θ = ∫ t in (0 : ℝ)..1, √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2) := by
  simp_rw [mu_def, norm_exp_combo_eq_sqrt]

/-- Periodicity of `mu` with period `π`. -/
theorem mu_periodic : Function.Periodic mu Real.pi := by
  intro θ
  simp only [mu_eq_integral_sqrt, Real.cos_add_pi, Real.sin_add_pi, neg_sq]

/-- Evenness of `mu`. -/
theorem mu_neg (θ : ℝ) : mu (-θ) = mu θ := by
  simp only [mu_eq_integral_sqrt, Real.cos_neg, Real.sin_neg, neg_sq]

/-- Continuity of `mu` on `ℝ`. -/
theorem continuous_mu : Continuous mu := by
  have h :
      Continuous (fun θ : ℝ ↦
        ∫ t in (0 : ℝ)..1, √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2)) := by
    fun_prop
  simpa only [← mu_eq_integral_sqrt] using h

/-- Value of `mu` when `sin θ = 0`. -/
theorem mu_of_sin_eq_zero {θ : ℝ} (h : Real.sin θ = 0) : mu θ = |Real.cos θ| := by
  simp [mu_eq_integral_sqrt, h, Real.sqrt_sq_eq_abs]

@[simp]
lemma mu_zero : mu 0 = 1 := by
  simp [mu_of_sin_eq_zero]

@[simp]
lemma mu_pi : mu Real.pi = 1 := by
  simp [mu_of_sin_eq_zero]

/-- Value `mu (n * π) = 1` for every integer `n`. -/
lemma mu_int_mul_pi (n : ℤ) : mu (n * Real.pi) = 1 := by
  rw [mu_of_sin_eq_zero (Real.sin_int_mul_pi n), Real.cos_int_mul_pi]
  simp

@[simp]
lemma mu_pi_div_two : mu (Real.pi / 2) = 1 / 2 := by
  rw [mu_eq_integral_sqrt]
  simp only [Real.cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_pi_div_two, one_pow, mul_one, zero_add, Real.sqrt_sq_eq_abs]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ |2 * t - 1|) MeasureTheory.volume 0 (1 / 2) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (1 / 2)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ |2 * t - 1|) MeasureTheory.volume (1 / 2) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft :
      ∫ t in (0 : ℝ)..(1 / 2), |2 * t - 1| = ∫ t in (0 : ℝ)..(1 / 2), (1 - 2 * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [abs_of_nonpos (by linarith [ht.2])]
    ring
  have hright :
      ∫ t in (1 / 2 : ℝ)..1, |2 * t - 1| = ∫ t in (1 / 2 : ℝ)..1, (2 * t - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]
  rw [hleft, hright, intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id]
  norm_num

private lemma antideriv_sqrt_sq_add_sq {c s : ℝ} (hc : 0 < c) :
    HasDerivAt
      (fun u : ℝ ↦
        (1 / 2 : ℝ) * (u * √(u ^ 2 + c ^ 2) + c ^ 2 * Real.log (u + √(u ^ 2 + c ^ 2))))
      (√(s ^ 2 + c ^ 2)) s := by
  have hpos_rad : 0 < s ^ 2 + c ^ 2 := by positivity
  have hlt : |s| < √(s ^ 2 + c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (lt_add_of_pos_right _ (sq_pos_of_pos hc))
  have hpos_log : 0 < s + √(s ^ 2 + c ^ 2) := by
    linarith [neg_abs_le s]
  have hinner : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).add_const (c ^ 2))
  have hsqrt : HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + c ^ 2)) (s / √(s ^ 2 + c ^ 2)) s := by
    refine (hinner.sqrt hpos_rad.ne').congr_deriv ?_
    have hsqrt_ne : √(s ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_rad).ne'
    field_simp [hsqrt_ne]
  have hprod :
      HasDerivAt (fun u : ℝ ↦ u * √(u ^ 2 + c ^ 2))
        (1 * √(s ^ 2 + c ^ 2) + s * (s / √(s ^ 2 + c ^ 2))) s :=
    (hasDerivAt_id s).mul hsqrt
  have hlog :
      HasDerivAt (fun u : ℝ ↦ c ^ 2 * Real.log (u + √(u ^ 2 + c ^ 2)))
        (c ^ 2 * ((1 + s / √(s ^ 2 + c ^ 2)) / (s + √(s ^ 2 + c ^ 2)))) s :=
    (((hasDerivAt_id s).add hsqrt).log hpos_log.ne').const_mul (c ^ 2)
  have hsum := (hprod.add hlog).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  have hsqrt_ne : √(s ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_rad).ne'
  have hlog_ne : s + √(s ^ 2 + c ^ 2) ≠ 0 := hpos_log.ne'
  have hsq : √(s ^ 2 + c ^ 2) ^ 2 = s ^ 2 + c ^ 2 := Real.sq_sqrt hpos_rad.le
  field_simp [hsqrt_ne, hlog_ne]
  nlinarith [hsq]

private lemma abs_sin_lt_one_of_cos_ne_zero {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    |Real.sin θ| < 1 := by
  have hsq : Real.sin θ ^ 2 < 1 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_ne_zero hc]
  rw [← Real.sqrt_sq_eq_abs]
  calc
    √(Real.sin θ ^ 2) < √1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    _ = 1 := Real.sqrt_one

/-- Closed-form logarithmic expression for `mu θ` when `sin θ ≠ 0` and `cos θ ≠ 0`. -/
theorem mu_eq_abs_sin_cot_sq_log {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    mu θ =
      1 / 2 +
        (1 / 4) * |Real.sin θ| * Real.cot θ ^ 2 *
          Real.log ((1 + |Real.sin θ|) / (1 - |Real.sin θ|)) := by
  have hc_pos : 0 < |Real.cot θ| :=
    abs_pos.mpr (by rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero hc hs)
  have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hs
  have hsin_lt := abs_sin_lt_one_of_cos_ne_zero hc
  have h1m : 0 < 1 - |Real.sin θ| := sub_pos.mpr hsin_lt
  have h1p : 0 < 1 + |Real.sin θ| := by positivity
  let c : ℝ := |Real.cot θ|
  have hc_sq : c ^ 2 = Real.cot θ ^ 2 := sq_abs _
  have htrans :
      mu θ = (|Real.sin θ| / 2) * ∫ s in (-1 : ℝ)..1, √(s ^ 2 + c ^ 2) := by
    rw [mu_eq_integral_sqrt]
    have hcomp :=
      intervalIntegral.integral_comp_mul_sub
        (f := fun s : ℝ ↦ √(Real.cos θ ^ 2 + s ^ 2 * Real.sin θ ^ 2))
        (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (d := 1) (by norm_num)
    simp only [mul_zero, zero_sub, mul_one] at hcomp
    norm_num at hcomp
    have hsub :
        (∫ t in (0 : ℝ)..1, √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2)) =
          (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, √(Real.cos θ ^ 2 + s ^ 2 * Real.sin θ ^ 2) := by
      rw [← hcomp]
    rw [hsub]
    have hfact : ∀ s : ℝ,
        √(Real.cos θ ^ 2 + s ^ 2 * Real.sin θ ^ 2) = |Real.sin θ| * √(s ^ 2 + c ^ 2) := by
      intro s
      have heq : Real.cos θ ^ 2 + s ^ 2 * Real.sin θ ^ 2 = Real.sin θ ^ 2 * (s ^ 2 + c ^ 2) := by
        rw [hc_sq, Real.cot_eq_cos_div_sin]
        field_simp [hs]
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    simp_rw [hfact, intervalIntegral.integral_const_mul]
    ring
  rw [htrans]
  let F : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (u * √(u ^ 2 + c ^ 2) + c ^ 2 * Real.log (u + √(u ^ 2 + c ^ 2)))
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (√(s ^ 2 + c ^ 2)) s := fun s _ ↦
    antideriv_sqrt_sq_add_sq hc_pos
  have hint : IntervalIntegrable (fun s : ℝ ↦ √(s ^ 2 + c ^ 2)) MeasureTheory.volume (-1) 1 :=
    (Continuous.intervalIntegrable (by continuity) (-1) 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrad : √((1 : ℝ) ^ 2 + c ^ 2) = 1 / |Real.sin θ| := by
    have h1c : (1 : ℝ) ^ 2 + c ^ 2 = 1 / Real.sin θ ^ 2 := by
      rw [hc_sq, Real.cot_eq_cos_div_sin]
      field_simp [hs]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1c, one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, one_div]
  have hrad_neg : √((-1 : ℝ) ^ 2 + c ^ 2) = 1 / |Real.sin θ| := by
    simpa only [neg_sq] using hrad
  have hlog_pos1 : 0 < 1 + 1 / |Real.sin θ| := by positivity
  have hlog_pos2 : 0 < -1 + 1 / |Real.sin θ| := by
    have : 1 < 1 / |Real.sin θ| := (one_lt_div hsin_pos).mpr hsin_lt
    linarith
  have hlog_eq :
      Real.log (1 + 1 / |Real.sin θ|) - Real.log (-1 + 1 / |Real.sin θ|) =
        Real.log ((1 + |Real.sin θ|) / (1 - |Real.sin θ|)) := by
    rw [← Real.log_div hlog_pos1.ne' hlog_pos2.ne']
    congr 1
    rw [div_eq_div_iff hlog_pos2.ne' h1m.ne']
    field_simp [hsin_pos.ne']
    ring
  dsimp only [F]
  rw [hrad, hrad_neg]
  have hF :
      (1 / 2) * (1 * (1 / |Real.sin θ|) + c ^ 2 * Real.log (1 + 1 / |Real.sin θ|)) -
          (1 / 2) * (-1 * (1 / |Real.sin θ|) + c ^ 2 * Real.log (-1 + 1 / |Real.sin θ|)) =
        1 / |Real.sin θ| +
          (1 / 2) * c ^ 2 *
            (Real.log (1 + 1 / |Real.sin θ|) - Real.log (-1 + 1 / |Real.sin θ|)) := by
    ring
  rw [hF, hlog_eq, hc_sq]
  field_simp [hsin_pos.ne']
  ring

/-- Logarithmic formula for `mu θ` in terms of `cos θ`, `cot θ`, and `sin θ`. -/
theorem mu_eq_cos_cot_log {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    mu θ =
      (1 / 4) *
        (2 + Real.cos θ * Real.cot θ * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))) := by
  rw [mu_eq_abs_sin_cot_sq_log hs hc]
  have hsin_lt := abs_sin_lt_one_of_cos_ne_zero hc
  have h1p : 0 < 1 + Real.sin θ := by linarith [neg_abs_le (Real.sin θ)]
  have h1m : 0 < 1 - Real.sin θ := by linarith [le_abs_self (Real.sin θ)]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have habs : |Real.sin θ| = -Real.sin θ := abs_of_neg hneg
    rw [habs]
    have hlog :
        Real.log ((1 + -Real.sin θ) / (1 - -Real.sin θ)) =
          -Real.log ((1 + Real.sin θ) / (1 - Real.sin θ)) := by
      rw [← Real.log_inv]
      congr 1
      field_simp [h1p.ne', h1m.ne']
      ring
    rw [hlog, Real.cot_eq_cos_div_sin]
    field_simp [hs]
    ring
  · have habs : |Real.sin θ| = Real.sin θ := abs_of_pos hpos
    rw [habs, Real.cot_eq_cos_div_sin]
    field_simp [hs]
    ring

/-- Strict logarithmic lower bound `2x / (x² + 1) < log ((1 + x) / (1 - x))` for `x ∈ (0, 1)`. -/
theorem two_mul_div_sq_add_one_lt_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x / (x ^ 2 + 1) < Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / (1 - u)) - 2 * u / (u ^ 2 + 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log ?_ (fun u hu ↦ ?_)
      · exact (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun u hu ↦ by linarith [hu.2])
      · have h1 : 0 < 1 + u := by linarith [hu.1]
        have h2 : 0 < 1 - u := by linarith [hu.2]
        exact (div_pos h1 h2).ne'
    · exact (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_pow 2).add continuousOn_const) (fun u _ ↦ by positivity)
  have hg_deriv : ∀ u ∈ Set.Ioo 0 x,
      HasDerivAt g (8 * u ^ 2 / ((1 - u ^ 2) * (u ^ 2 + 1) ^ 2)) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hquot : HasDerivAt (fun v : ℝ ↦ (1 + v) / (1 - v)) (2 / (1 - u) ^ 2) u := by
      convert h1.div h2 h1m.ne' using 1
      ring
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log ((1 + v) / (1 - v)))
        ((2 / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
      hquot.log (div_pos h1p h1m).ne'
    have hn : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hd : HasDerivAt (fun v : ℝ ↦ v ^ 2 + 1) (2 * u) u := by
      convert (hasDerivAt_pow 2 u).add_const 1 using 1
      ring
    have hrat : HasDerivAt (fun v : ℝ ↦ 2 * v / (v ^ 2 + 1))
        ((2 * (u ^ 2 + 1) - (2 * u) * (2 * u)) / (u ^ 2 + 1) ^ 2) u := by
      convert hn.div hd (by positivity) using 1
    convert hlog.sub hrat using 1
    have hsq_ne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    field_simp [h1p.ne', h1m.ne', hsq_ne]
    ring
  have hg_mono : StrictMonoOn g (Set.Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont
    intro u hu
    rw [interior_Icc] at hu
    rw [(hg_deriv u hu).deriv]
    have hu_pos : 0 < u := hu.1
    have h1m_sq : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    positivity
  have hlt : g 0 < g x := hg_mono (Set.left_mem_Icc.mpr hx0.le) (Set.right_mem_Icc.mpr hx0.le) hx0
  rw [hg0] at hlt
  exact sub_pos.mp hlt

/-- Weak logarithmic lower bound `2x / (x² + 1) ≤ log ((1 + x) / (1 - x))` for `x ∈ [0, 1)`. -/
theorem two_mul_div_sq_add_one_le_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x / (x ^ 2 + 1) ≤ Real.log ((1 + x) / (1 - x)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact (two_mul_div_sq_add_one_lt_log hpos hx1).le

/-- Reversed logarithmic bound `log ((1 + x) / (1 - x)) ≤ 2x / (x² + 1)` for `x ∈ (-1, 0]`. -/
theorem log_le_two_mul_div_sq_add_one {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (x ^ 2 + 1) := by
  have h := two_mul_div_sq_add_one_le_log (x := -x) (by linarith) (by linarith)
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 + -x) / (1 - -x)) = -Real.log ((1 + x) / (1 - x)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp [h1p.ne', h1m.ne']
    ring
  have hrat : 2 * (-x) / ((-x) ^ 2 + 1) = -(2 * x / (x ^ 2 + 1)) := by ring
  linarith

/-- Derivative formula for `mu` at points where `sin θ ≠ 0` and `cos θ ≠ 0`. -/
theorem hasDerivAt_mu {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    HasDerivAt mu
      (Real.cos θ / (8 * Real.sin θ ^ 2) *
        (4 * Real.sin θ -
          2 * (Real.sin θ ^ 2 + 1) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))))
      θ := by
  have hsin_lt := abs_sin_lt_one_of_cos_ne_zero hc
  have h1p : 0 < 1 + Real.sin θ := by linarith [neg_abs_le (Real.sin θ)]
  have h1m : 0 < 1 - Real.sin θ := by linarith [le_abs_self (Real.sin θ)]
  let g : ℝ → ℝ := fun φ ↦
    (1 / 4 : ℝ) * (2 + Real.cos φ * Real.cot φ * Real.log ((1 + Real.sin φ) / (1 - Real.sin φ)))
  have h_eq : mu =ᶠ[nhds θ] g := by
    have hopen : IsOpen {φ : ℝ | Real.sin φ ≠ 0 ∧ Real.cos φ ≠ 0} :=
      (Real.continuous_sin.isOpen_preimage _ isOpen_ne).inter
        (Real.continuous_cos.isOpen_preimage _ isOpen_ne)
    filter_upwards [hopen.mem_nhds ⟨hs, hc⟩] with φ hφ
    exact mu_eq_cos_cot_log hφ.1 hφ.2
  have hcos_sq :
      HasDerivAt (fun φ : ℝ ↦ Real.cos φ ^ 2 / Real.sin φ)
        ((-Real.cos θ * (Real.sin θ ^ 2 + 1)) / Real.sin θ ^ 2) θ := by
    have hnum : HasDerivAt (fun φ : ℝ ↦ Real.cos φ ^ 2) (-2 * Real.cos θ * Real.sin θ) θ := by
      have hd := (Real.hasDerivAt_cos θ).pow 2
      convert hd using 1
      ring
    have hd := hnum.div (Real.hasDerivAt_sin θ) hs
    convert hd using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hs]
    nlinarith [hsc]
  have hquot :
      HasDerivAt (fun φ : ℝ ↦ (1 + Real.sin φ) / (1 - Real.sin φ))
        (2 * Real.cos θ / (1 - Real.sin θ) ^ 2) θ := by
    have h1 : HasDerivAt (fun φ : ℝ ↦ 1 + Real.sin φ) (Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).const_add 1
    have h2 : HasDerivAt (fun φ : ℝ ↦ 1 - Real.sin φ) (-Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).const_sub 1
    have hd := h1.div h2 h1m.ne'
    convert hd using 1
    field_simp [h1m.ne']
    ring
  have hlog :
      HasDerivAt (fun φ : ℝ ↦ Real.log ((1 + Real.sin φ) / (1 - Real.sin φ)))
        (2 / Real.cos θ) θ := by
    have hd := hquot.log (div_pos h1p h1m).ne'
    convert hd using 1
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [h1p.ne', h1m.ne', hc]
    nlinarith [hsc]
  have hprod_eq :
      (fun φ : ℝ ↦ Real.cos φ * Real.cot φ * Real.log ((1 + Real.sin φ) / (1 - Real.sin φ))) =
        fun φ : ℝ ↦
          (Real.cos φ ^ 2 / Real.sin φ) * Real.log ((1 + Real.sin φ) / (1 - Real.sin φ)) := by
    ext φ
    rw [Real.cot_eq_cos_div_sin]
    ring
  have hprod :
      HasDerivAt
        (fun φ : ℝ ↦ Real.cos φ * Real.cot φ * Real.log ((1 + Real.sin φ) / (1 - Real.sin φ)))
        (((-Real.cos θ * (Real.sin θ ^ 2 + 1)) / Real.sin θ ^ 2) *
            Real.log ((1 + Real.sin θ) / (1 - Real.sin θ)) +
          (Real.cos θ ^ 2 / Real.sin θ) * (2 / Real.cos θ)) θ := by
    rw [hprod_eq]
    exact hcos_sq.mul hlog
  have hg : HasDerivAt g
      (Real.cos θ / (8 * Real.sin θ ^ 2) *
        (4 * Real.sin θ -
          2 * (Real.sin θ ^ 2 + 1) * Real.log ((1 + Real.sin θ) / (1 - Real.sin θ))))
      θ := by
    have hd := (hprod.const_add 2).const_mul (1 / 4 : ℝ)
    convert hd using 1
    field_simp [hs, hc]
    ring
  exact hg.congr_of_eventuallyEq h_eq

/-- Strict monotonicity (decreasing) of `mu` on `[0, π / 2]`. -/
theorem strictAntiOn_mu_Icc_zero_pi_div_two : StrictAntiOn mu (Set.Icc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [mu_eq_integral_sqrt, mu_eq_integral_sqrt]
  simp_rw [cos_sq_add_two_mul_sub_one_sq_sin_sq]
  have hsin_nonneg : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsin_lt : Real.sin θ₁ < Real.sin θ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ₁.1, Real.pi_pos]) hθ₂.2 hlt
  have hsin_sq_lt : Real.sin θ₁ ^ 2 < Real.sin θ₂ ^ 2 := by nlinarith
  let g₁ : ℝ → ℝ := fun t ↦ √(1 - 4 * t * (1 - t) * Real.sin θ₁ ^ 2)
  let g₂ : ℝ → ℝ := fun t ↦ √(1 - 4 * t * (1 - t) * Real.sin θ₂ ^ 2)
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g₂ t ≤ g₁ t := fun t ht ↦ by
    apply Real.sqrt_le_sqrt
    have h4 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    nlinarith
  have hmid : g₂ (1 / 2) < g₁ (1 / 2) := by
    apply Real.sqrt_lt_sqrt
    · have hsin2_le : Real.sin θ₂ ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ₂, sq_nonneg (Real.cos θ₂)]
      nlinarith
    · norm_num
      exact hsin_sq_lt
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) hle
    ⟨1 / 2, by norm_num, hmid⟩

/-- Antitonicity of `mu` on `[0, π / 2]`. -/
theorem antitoneOn_mu_Icc_zero_pi_div_two : AntitoneOn mu (Set.Icc 0 (Real.pi / 2)) :=
  strictAntiOn_mu_Icc_zero_pi_div_two.antitoneOn

private lemma mu_pi_sub (θ : ℝ) : mu (Real.pi - θ) = mu θ := by
  have heq : Real.pi - θ = -θ + Real.pi := by ring
  rw [heq, mu_periodic, mu_neg]

/-- Strict monotonicity (increasing) of `mu` on `[π / 2, π]`. -/
theorem strictMonoOn_mu_Icc_pi_div_two_pi : StrictMonoOn mu (Set.Icc (Real.pi / 2) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [← mu_pi_sub θ₁, ← mu_pi_sub θ₂]
  apply strictAntiOn_mu_Icc_zero_pi_div_two
  · exact ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  · exact ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
  · linarith

/-- Monotonicity of `mu` on `[π / 2, π]`. -/
theorem monotoneOn_mu_Icc_pi_div_two_pi : MonotoneOn mu (Set.Icc (Real.pi / 2) Real.pi) :=
  strictMonoOn_mu_Icc_pi_div_two_pi.monotoneOn

/-- Global bounds `1 / 2 ≤ μ(θ) ≤ 1` for all `θ : ℝ`. -/
theorem half_le_mu_and_mu_le_one (θ : ℝ) : 1 / 2 ≤ mu θ ∧ mu θ ≤ 1 := by
  refine ⟨?_, (abs_cos_le_mu_and_mu_le_one θ).2⟩
  let k : ℤ := ⌊θ / Real.pi⌋
  let φ : ℝ := θ - k * Real.pi
  have hk1 : (k : ℝ) ≤ θ / Real.pi := Int.floor_le _
  have hk2 : θ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hφ0 : 0 ≤ φ := by nlinarith [Real.pi_pos, (le_div_iff₀ Real.pi_pos).mp hk1]
  have hφpi : φ ≤ Real.pi := by nlinarith [Real.pi_pos, (div_lt_iff₀ Real.pi_pos).mp hk2]
  have hper : mu θ = mu φ := by
    have hθ : θ = φ + (k : ℝ) * Real.pi := by simp [φ]
    rw [hθ]
    exact mu_periodic.int_mul k φ
  rw [hper]
  rcases le_total φ (Real.pi / 2) with hle | hge
  · have h := antitoneOn_mu_Icc_zero_pi_div_two ⟨hφ0, hle⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hle
    simpa [mu_pi_div_two] using h
  · have h := monotoneOn_mu_Icc_pi_div_two_pi ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hge, hφpi⟩ hge
    simpa [mu_pi_div_two] using h

/-- Upper bound `μ(θ) ≤ μ(θ₁)` when `0 ≤ θ₁ < θ < θ₂ ≤ π / 2`. -/
theorem mu_le_of_lt_on_Icc_zero_pi_div_two {θ₁ θ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h12 : θ₁ < θ)
    (h23 : θ < θ₂) (h3 : θ₂ ≤ Real.pi / 2) : mu θ ≤ mu θ₁ :=
  antitoneOn_mu_Icc_zero_pi_div_two ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩ h12.le

/-- Upper bound `μ(θ) ≤ μ(θ₂)` when `π / 2 ≤ θ₁ < θ < θ₂ ≤ π`. -/
theorem mu_le_of_lt_on_Icc_pi_div_two_pi {θ₁ θ θ₂ : ℝ} (h1 : Real.pi / 2 ≤ θ₁) (h12 : θ₁ < θ)
    (h23 : θ < θ₂) (h3 : θ₂ ≤ Real.pi) : mu θ ≤ mu θ₂ :=
  monotoneOn_mu_Icc_pi_div_two_pi ⟨by linarith, by linarith⟩ ⟨by linarith, h3⟩ h23.le

/-! ### Section 5: Function `gamma`, Reverse Cauchy–Schwarz, Monotonicity, and Errata -/

/-- Auxiliary function `γ_t(θ)` appearing in the reverse Cauchy–Schwarz inequality. -/
noncomputable def gamma (t θ : ℝ) : ℝ :=
  1 -
    (1 / (2 * minWeight t)) *
      (1 - ‖(t : ℂ) * Complex.exp (θ * Complex.I) + (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖)

/-- Unfolding lemma for `gamma`. -/
theorem gamma_def (t θ : ℝ) :
    gamma t θ =
      1 -
        (1 / (2 * minWeight t)) *
          (1 -
            ‖(t : ℂ) * Complex.exp (θ * Complex.I) +
              (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖) :=
  by rfl

/-- Trigonometric square-root representation of `gamma t θ`. -/
theorem gamma_eq_sqrt (t θ : ℝ) :
    gamma t θ =
      1 -
        (1 / (2 * minWeight t)) * (1 - √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2)) := by
  rw [gamma_def, norm_exp_combo_eq_sqrt]

/-- Symmetry `gamma t θ = gamma (1 - t) θ`. -/
theorem gamma_symm_weight (t θ : ℝ) : gamma t θ = gamma (1 - t) θ := by
  rw [gamma_eq_sqrt, gamma_eq_sqrt, minWeight_one_sub]
  have hsq : (2 * (1 - t) - 1) ^ 2 = (2 * t - 1) ^ 2 := by ring
  rw [hsq]

/-- Periodicity of `gamma t` in `θ` with period `π`. -/
theorem gamma_periodic (t : ℝ) : Function.Periodic (gamma t) Real.pi := by
  intro θ
  simp only [gamma_eq_sqrt, Real.cos_add_pi, Real.sin_add_pi, neg_sq]

@[simp]
lemma gamma_zero_angle (t : ℝ) : gamma t 0 = 1 := by
  simp [gamma_eq_sqrt]

@[simp]
lemma gamma_pi (t : ℝ) : gamma t Real.pi = 1 := by
  simp [gamma_eq_sqrt]

private lemma one_sub_abs_two_mul_sub_one (t : ℝ) :
    1 - |2 * t - 1| = 2 * minWeight t := by
  rcases le_total t (1 / 2) with hle | hge
  · have hmin : minWeight t = t := min_eq_left (by linarith)
    rw [hmin, abs_of_nonpos (by linarith)]
    ring
  · have hmin : minWeight t = 1 - t := min_eq_right (by linarith)
    rw [hmin, abs_of_nonneg (by linarith)]
    ring

/-- Value `gamma t (π / 2) = 0` for `t ∈ (0, 1)`. -/
lemma gamma_pi_div_two {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : gamma t (Real.pi / 2) = 0 := by
  rw [gamma_eq_sqrt]
  simp only [Real.cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_pi_div_two, one_pow, mul_one, zero_add, Real.sqrt_sq_eq_abs]
  rw [one_sub_abs_two_mul_sub_one t]
  have hpos : minWeight t ≠ 0 := (minWeight_pos ht).ne'
  field_simp [hpos]
  ring

@[simp]
lemma gamma_inv_two (θ : ℝ) : gamma 2⁻¹ θ = |Real.cos θ| := by
  rw [gamma_eq_sqrt, minWeight_inv_two]
  norm_num [Real.sqrt_sq_eq_abs]

/-- Midpoint weight evaluation `γ_{1/2}(θ) = |cos θ|`. -/
lemma gamma_half (θ : ℝ) : gamma (1 / 2) θ = |Real.cos θ| := by
  simpa only [one_div] using gamma_inv_two θ

/-- Bounds `0 ≤ γ_t(θ) ≤ |cos θ|` for `t ∈ (0, 1)`. -/
theorem gamma_nonneg_and_le_abs_cos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (θ : ℝ) :
    0 ≤ gamma t θ ∧ gamma t θ ≤ |Real.cos θ| := by
  have hmin_pos : 0 < 2 * minWeight t := by linarith [minWeight_pos ht]
  refine ⟨?_, ?_⟩
  · rw [gamma_eq_sqrt]
    have h4 : 0 < 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    have hle_rad : (2 * t - 1) ^ 2 ≤ Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2 := by
      have h1 : (2 * t - 1) ^ 2 + 4 * t * (1 - t) = 1 := by ring
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (Real.cos θ)]
    have hle_abs : |2 * t - 1| ≤ √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle_rad
    have h1_sub : 1 - √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2) ≤ 2 * minWeight t := by
      rw [← one_sub_abs_two_mul_sub_one t]
      linarith
    have hdiv_le :
        (1 / (2 * minWeight t)) * (1 - √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2)) ≤
          1 := by
      rw [one_div, inv_mul_le_one₀ hmin_pos]
      exact h1_sub
    linarith
  · have hrev := reverse_triangle_sub_div_two_mul_minWeight_le
      (Complex.exp (-(θ * Complex.I))) (Complex.exp (θ * Complex.I)) ht
    rw [norm_exp_neg_mul_I_eq_one, norm_exp_mul_I_eq_one] at hrev
    have havg :
        ‖(Complex.exp (-(θ * Complex.I)) + Complex.exp (θ * Complex.I)) / 2‖ = |Real.cos θ| := by
      rw [add_comm]
      exact norm_exp_add_exp_neg_div_two θ
    have hcomb :
        (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I)) + (t : ℂ) * Complex.exp (θ * Complex.I) =
          (t : ℂ) * Complex.exp (θ * Complex.I) + (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I)) :=
      add_comm _ _
    rw [havg, hcomb] at hrev
    have hlhs :
        gamma t θ =
          (1 + 1) / 2 -
            (1 / (2 * minWeight t)) *
              ((1 - t) * 1 + t * 1 -
                ‖(t : ℂ) * Complex.exp (θ * Complex.I) +
                  (1 - (t : ℂ)) * Complex.exp (-(θ * Complex.I))‖) := by
      rw [gamma_def]
      ring
    linarith

/-- Maximum of `t ↦ γ_t(θ)` over `t ∈ (0, 1)` is `|cos θ|`, attained at `t = 1 / 2`. -/
theorem isGreatest_gamma_Ioo (θ : ℝ) :
    IsGreatest (Set.image (fun t ↦ gamma t θ) (Set.Ioo 0 1)) |Real.cos θ| := by
  refine ⟨⟨1 / 2, by norm_num, gamma_half θ⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (gamma_nonneg_and_le_abs_cos ht θ).2

/-- On `θ ∈ [0, π / 2]`, the maximum of `t ↦ γ_t(θ)` over `t ∈ (0, 1)` equals `cos θ`. -/
theorem isGreatest_gamma_Ioo_eq_cos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    IsGreatest (Set.image (fun t ↦ gamma t θ) (Set.Ioo 0 1)) (Real.cos θ) := by
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  simpa only [abs_of_nonneg hcos] using isGreatest_gamma_Ioo θ

/-- Counterexample showing that at `θ = π ∈ [0, π]`,
`sup_{t ∈ (0, 1)} γ_t(π) = 1 ≠ -1 = cos π`. -/
theorem gamma_sup_ne_cos_at_pi :
    Real.pi ∈ Set.Icc (0 : ℝ) Real.pi ∧
      sSup (Set.image (fun t ↦ gamma t Real.pi) (Set.Ioo 0 1)) = 1 ∧
        Real.cos Real.pi = -1 ∧
          sSup (Set.image (fun t ↦ gamma t Real.pi) (Set.Ioo 0 1)) ≠ Real.cos Real.pi := by
  have hmem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hsup : sSup (Set.image (fun t ↦ gamma t Real.pi) (Set.Ioo 0 1)) = 1 := by
    have hgr := isGreatest_gamma_Ioo Real.pi
    simp only [Real.cos_pi, abs_neg, abs_one] at hgr
    exact hgr.csSup_eq
  refine ⟨hmem, hsup, Real.cos_pi, ?_⟩
  rw [hsup, Real.cos_pi]
  norm_num

/-- Counterexample showing that in `ℂ²`, `⟪x, y⟫_ℂ` need not equal
`‖x‖ * ‖y‖ * cos (innerAngle x y)`. -/
theorem exists_complex_inner_ne_norm_mul_cos_innerAngle :
    ∃ x y : EuclideanSpace ℂ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧ ⟪x, y⟫_ℂ ≠ (‖x‖ * ‖y‖ * Real.cos (innerAngle x y) : ℝ) := by
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let y : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (-1 : ℂ)
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [x] at h0
  have hy0 : y ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [y] at h0
  have hinner : ⟪x, y⟫_ℂ = (-1 : ℂ) := by
    simp [x, y, PiLp.inner_apply]
  have hxnorm : ‖x‖ = 1 := by
    simp [x, PiLp.norm_single]
  have hynorm : ‖y‖ = 1 := by
    simp [y, PiLp.norm_single]
  have hcos : Real.cos (innerAngle x y) = 1 := by
    rw [cos_innerAngle, hinner, hxnorm, hynorm]
    norm_num
  refine ⟨x, y, hx0, hy0, ?_⟩
  rw [hinner, hxnorm, hynorm, hcos]
  norm_num

/-- Reverse Cauchy–Schwarz inequality in terms of `gamma` and `innerAngle`. -/
theorem reverse_cauchy_schwarz_gamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 ≤ gamma t (innerAngle x y) * ‖x‖ * ‖y‖ ∧
      gamma t (innerAngle x y) * ‖x‖ * ‖y‖ ≤ ‖⟪x, y⟫_ℂ‖ := by
  obtain ⟨h0, h1⟩ := gamma_nonneg_and_le_abs_cos ht (innerAngle x y)
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  refine ⟨by rw [mul_assoc]; exact mul_nonneg h0 hxy, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right h1 hxy
  rw [← mul_assoc, ← mul_assoc, abs_cos_innerAngle_mul_norm] at hmul
  exact hmul

/-- Reverse Cauchy–Schwarz inequality in terms of `gamma` and `realInnerAngle`. -/
theorem reverse_cauchy_schwarz_gamma_realInnerAngle {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 ≤ gamma t (realInnerAngle x y) * ‖x‖ * ‖y‖ ∧
      gamma t (realInnerAngle x y) * ‖x‖ * ‖y‖ ≤ |RCLike.re ⟪x, y⟫_ℂ| := by
  obtain ⟨h0, h1⟩ := gamma_nonneg_and_le_abs_cos ht (realInnerAngle x y)
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  refine ⟨by rw [mul_assoc]; exact mul_nonneg h0 hxy, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right h1 hxy
  rw [← mul_assoc, ← mul_assoc, abs_cos_realInnerAngle_mul_norm] at hmul
  exact hmul

/-- Monotonicity (decreasing) of `gamma t` on `[0, π / 2]` for `t ∈ (0, 1)`. -/
theorem antitoneOn_gamma_Icc_zero_pi_div_two {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    AntitoneOn (gamma t) (Set.Icc 0 (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  simp only [gamma_eq_sqrt, cos_sq_add_two_mul_sub_one_sq_sin_sq]
  have hmin_pos : 0 < 1 / (2 * minWeight t) :=
    one_div_pos.mpr (by linarith [minWeight_pos ht])
  have h4 : 0 < 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
  have hsin_nonneg : 0 ≤ Real.sin θ₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ₁.1 (by linarith [hθ₁.2, Real.pi_pos])
  have hsin_le : Real.sin θ₁ ≤ Real.sin θ₂ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ₁.1, Real.pi_pos]) hθ₂.2 hle
  have hsin_sq : Real.sin θ₁ ^ 2 ≤ Real.sin θ₂ ^ 2 := by nlinarith
  have hsqrt :
      √(1 - 4 * t * (1 - t) * Real.sin θ₂ ^ 2) ≤ √(1 - 4 * t * (1 - t) * Real.sin θ₁ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hmul :
      (1 / (2 * minWeight t)) * (1 - √(1 - 4 * t * (1 - t) * Real.sin θ₁ ^ 2)) ≤
        (1 / (2 * minWeight t)) * (1 - √(1 - 4 * t * (1 - t) * Real.sin θ₂ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hmin_pos.le
  linarith

private lemma gamma_pi_sub (t θ : ℝ) : gamma t (Real.pi - θ) = gamma t θ := by
  have heq : Real.pi - θ = -θ + Real.pi := by ring
  rw [heq, gamma_periodic]
  simp [gamma_eq_sqrt, Real.cos_neg, Real.sin_neg]

/-- Monotonicity (increasing) of `gamma t` on `[π / 2, π]` for `t ∈ (0, 1)`. -/
theorem monotoneOn_gamma_Icc_pi_div_two_pi {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    MonotoneOn (gamma t) (Set.Icc (Real.pi / 2) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [← gamma_pi_sub t θ₁, ← gamma_pi_sub t θ₂]
  apply antitoneOn_gamma_Icc_zero_pi_div_two ht
  · exact ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩
  · exact ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
  · linarith

/-- Range bounds `0 ≤ γ_t(θ) ≤ 1` for `t ∈ (0, 1)` and all `θ : ℝ`. -/
theorem gamma_mem_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (θ : ℝ) :
    0 ≤ gamma t θ ∧ gamma t θ ≤ 1 := by
  obtain ⟨h0, h1⟩ := gamma_nonneg_and_le_abs_cos ht θ
  exact ⟨h0, h1.trans (Real.abs_cos_le_one θ)⟩

/-- Derivative formula for `gamma t` wherever `cos² θ + (2t - 1)² sin² θ ≠ 0`. -/
theorem hasDerivAt_gamma {t θ : ℝ}
    (hpos : Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2 ≠ 0) :
    HasDerivAt (gamma t)
      (-(t * (1 - t) * Real.sin (2 * θ)) /
        (minWeight t * √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2)))
      θ := by
  have hfun :
      gamma t = fun φ : ℝ ↦
        1 - (1 / (2 * minWeight t)) * (1 - √(1 - 4 * t * (1 - t) * Real.sin φ ^ 2)) := by
    ext φ
    rw [gamma_eq_sqrt, cos_sq_add_two_mul_sub_one_sq_sin_sq]
  rw [hfun]
  have hrad_ne : 1 - 4 * t * (1 - t) * Real.sin θ ^ 2 ≠ 0 := by
    rwa [← cos_sq_add_two_mul_sub_one_sq_sin_sq]
  have hsin_sq : HasDerivAt (fun φ : ℝ ↦ Real.sin φ ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    have hd := (Real.hasDerivAt_sin θ).pow 2
    convert hd using 1
    ring
  have hrad :
      HasDerivAt (fun φ : ℝ ↦ 1 - 4 * t * (1 - t) * Real.sin φ ^ 2)
        (-(4 * t * (1 - t) * (2 * Real.sin θ * Real.cos θ))) θ := by
    simpa using (hsin_sq.const_mul (4 * t * (1 - t))).const_sub 1
  have hsqrt :
      HasDerivAt (fun φ : ℝ ↦ √(1 - 4 * t * (1 - t) * Real.sin φ ^ 2))
        (-(4 * t * (1 - t) * (2 * Real.sin θ * Real.cos θ)) /
          (2 * √(1 - 4 * t * (1 - t) * Real.sin θ ^ 2))) θ :=
    hrad.sqrt hrad_ne
  have hfull := ((hsqrt.const_sub 1).const_mul (1 / (2 * minWeight t))).const_sub 1
  convert hfull using 1
  rw [← cos_sq_add_two_mul_sub_one_sq_sin_sq, Real.sin_two_mul]
  by_cases hm : minWeight t = 0
  · simp [hm]
  · have hsqrt_ne : √(Real.cos θ ^ 2 + (2 * t - 1) ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) hpos.symm)
    field_simp [hm, hsqrt_ne]
    ring

end Papers.arxiv_2204_07622
