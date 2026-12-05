module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ilmun Kim,
"Comments on \"Testing Conditional Independence of Discrete Distributions\"",
arXiv:2207.02819 (v1), https://arxiv.org/abs/2207.02819.
Original paper copyright (c) 2022 Ilmun Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2207_02819.TruncatedPoissonMoments

/-!
# Corrected Variance Bound for Capped Truncated Poisson Weights

This module completes the proof of Lemma 1 (, the correction of Claim 2.2
of Canonne, Diakonikolas, Kane, and Stewart, 2018) in `arXiv:2207.02819v1`:

- Pointwise quadratic increment bounds
  `(poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤ 4 * a * b * (x - y) ^ 2` for all
  `x, y ≥ 4` and `a, b ≥ 2`, covering all nine regions $(\mathrm{I})_1, \dots, (\mathrm{I})_9$
  when `4 ≤ a ≤ b`, the linear regime `2 ≤ a, b < 4`, and the four regions
  $(\mathrm{I})_{1'}, \dots, (\mathrm{I})_{4'}$ when `2 ≤ a < 4 ≤ b`.
- Upper bound on the interior double-tail variance term `poissonVarTermI r a b` for `a, b ≥ 2`,
  combined with `poissonVarTermII_le` and `poissonVarTermIII_le` to establish the `a, b ≥ 2`
  regime of Lemma 1 (`variance_poissonTruncWeight_le_of_two_le`).
- Reduction for `0 ≤ a < 2 ≤ b` (`variance_poissonTruncWeight_le_of_lt_two_ge_two`) and
  `0 ≤ a, b < 2` (`variance_poissonTruncWeight_le_of_lt_two_lt_two`).
- The full corrected variance-to-expectation inequality (`poissonWeightScaleFactor`,
  `variance_poissonTruncWeight_poissonMeasure_le`, `variance_poissonTruncWeight_of_hasLaw_le`,
  `exists_const_variance_poissonTruncWeight_le`, and
  `exists_const_variance_poissonTruncWeight_hasLaw_le`): there exists an absolute constant
  `C > 0` such that for all `r : ℝ≥0` and `0 ≤ a ≤ b`,
  `Var[X_{a,b}] ≤ C * max (a * b) (max (√a * b) (√(a * b))) * E[X_{a,b}]`.

## Main declarations

- `poissonTruncWeight_sub_sq_le_of_four_le`, `poissonTruncWeight_sub_sq_le_of_lt_four_lt_four`,
  `poissonTruncWeight_sub_sq_le_of_lt_four_ge_four`, `poissonTruncWeight_sub_sq_le`.
- `poissonVarTermI_le`, `variance_poissonTruncWeight_le_of_two_le`,
  `mul_integral_poissonTruncWeight_two_eq`, `mul_integral_poissonTruncWeight_two_ne_of_pos`,
  `exists_counterexample_section32_scaling_identity`,
  `variance_poissonTruncWeight_le_of_lt_two_ge_two`,
  `variance_poissonTruncWeight_le_of_lt_two_lt_two`.
- `poissonWeightScaleFactor`, `poissonWeightScaleFactor_def`,
  `poissonWeightScaleFactor_nonneg`, `poissonWeightScaleFactor_eq_mul_of_two_le`.
- `variance_poissonTruncWeight_poissonMeasure_le`, `variance_poissonTruncWeight_of_hasLaw_le`,
  `exists_const_variance_poissonTruncWeight_le`,
  `exists_const_variance_poissonTruncWeight_hasLaw_le`.

## Source correspondence

Formalizes Section 2 and Sections 3.1–3.2
of `main.tex` (`arXiv:2207.02819v1`):

- Section 3.1, 9-region analysis for `b ≥ a ≥ 4`, cases
  `2 ≤ a, b < 4` and `2 ≤ a < 4 ≤ b`, and variance bound for `a ≥ 2`:
  `poissonTruncWeight_sub_sq_le_of_four_le`, `poissonTruncWeight_sub_sq_le_of_lt_four_lt_four`,
  `poissonTruncWeight_sub_sq_le_of_lt_four_ge_four`, `poissonTruncWeight_sub_sq_le`,
  `poissonVarTermI_le`, `variance_poissonTruncWeight_le_of_two_le`.
- Section 3.2, analysis for `0 ≤ a < 2`: `mul_integral_poissonTruncWeight_two_eq`,
  `mul_integral_poissonTruncWeight_two_ne_of_pos`,
  `exists_counterexample_section32_scaling_identity`,
  `variance_poissonTruncWeight_le_of_lt_two_ge_two`,
  `variance_poissonTruncWeight_le_of_lt_two_lt_two`.
- Section 2, main corrected lemma: `poissonWeightScaleFactor`,
  `poissonWeightScaleFactor_eq_mul_of_two_le`, `variance_poissonTruncWeight_poissonMeasure_le`,
  `variance_poissonTruncWeight_of_hasLaw_le`, `exists_const_variance_poissonTruncWeight_le`,
  `exists_const_variance_poissonTruncWeight_hasLaw_le`.

## Formalization notes

- Section 3.2 (`main.tex:458`, `arXiv:2207.02819v1`) displays
  `a * b * E[X_{2,b}] = √a * b * E[X_{a,b}]` for `0 ≤ a < 2 ≤ b`. Because
  `X_{a,b} = (√a / √2) * X_{2,b}`, the exact scaling identity carries an extra factor of `√2`
  (`mul_integral_poissonTruncWeight_two_eq`), and the literal equality without `√2` fails under
  all standing hypotheses whenever `0 < r`, `0 < a < 2 ≤ b`
  (`mul_integral_poissonTruncWeight_two_ne_of_pos`,
  `exists_counterexample_section32_scaling_identity`). Absorbing `√2 ≤ 2` into the absolute
  constant preserves Lemma 1 intact.
-/

public section

namespace Papers.arxiv_2207_02819

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section

/-! ### Algebraic increment lemmas for truncated square-root weights -/

private lemma sq_sub_sq_le_four_mul {x y a b : ℝ}
    (hx₀ : 0 ≤ x) (hy₀ : 0 ≤ y) (hxa : x ≤ a) (hya : y ≤ a) (hab : a ≤ b) :
    (x ^ 2 - y ^ 2) ^ 2 ≤ 4 * a * b * (x - y) ^ 2 := by
  have hsum : (x + y) ^ 2 ≤ 4 * a * b := by
    have h1 : x + y ≤ 2 * a := by linarith
    have h2 : (x + y) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  calc
    (x ^ 2 - y ^ 2) ^ 2 = (x + y) ^ 2 * (x - y) ^ 2 := by ring
    _ ≤ (4 * a * b) * (x - y) ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ = 4 * a * b * (x - y) ^ 2 := by ring

private lemma sq_sub_mul_sqrt_le_four_mul {x y a b : ℝ}
    (hx₀ : 0 ≤ x) (hxa : x ≤ a) (hay : a ≤ y) (hyb : y ≤ b) :
    (x ^ 2 - y * √(a * y)) ^ 2 ≤ 4 * a * b * (x - y) ^ 2 := by
  have ha₀ : 0 ≤ a := hx₀.trans hxa
  have hy₀ : 0 ≤ y := ha₀.trans hay
  have hxy : x ≤ y := hxa.trans hay
  have hsqrt_ge : x ≤ √(a * y) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsqrt_le_y : √(a * y) ≤ y := by
    refine Real.sqrt_le_iff.mpr ⟨hy₀, ?_⟩
    nlinarith
  have hsqrt_le_ab : √(a * y) ≤ √(a * b) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hyb ha₀)
  have hx_le_ab : x ≤ √(a * b) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hab : a ≤ b := hay.trans hyb
    nlinarith
  have hdiff_nonneg : 0 ≤ y * √(a * y) - x ^ 2 := by
    nlinarith [mul_nonneg hx₀ (hx₀.trans hsqrt_ge)]
  have hdiff_le : y * √(a * y) - x ^ 2 ≤ (x + √(a * y)) * (y - x) := by
    have hid : y * √(a * y) - x ^ 2 = x * (√(a * y) - x) + √(a * y) * (y - x) := by ring
    rw [hid]
    have h1 : x * (√(a * y) - x) ≤ x * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hx₀
    linarith
  have hsum_le : (x + √(a * y)) ^ 2 ≤ 4 * a * b := by
    have h1 : x + √(a * y) ≤ 2 * √(a * b) := by linarith
    have h2 : (x + √(a * y)) ^ 2 ≤ (2 * √(a * b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (a * y)]) h1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha₀ (ha₀.trans (hay.trans hyb)))] at h2
    linarith
  calc
    (x ^ 2 - y * √(a * y)) ^ 2 = (y * √(a * y) - x ^ 2) ^ 2 := by ring
    _ ≤ ((x + √(a * y)) * (y - x)) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    _ = (x + √(a * y)) ^ 2 * (x - y) ^ 2 := by ring
    _ ≤ (4 * a * b) * (x - y) ^ 2 := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 4 * a * b * (x - y) ^ 2 := by ring

private lemma sq_sub_mul_sqrt_ab_le_four_mul {x y a b : ℝ}
    (hx₀ : 0 ≤ x) (hxa : x ≤ a) (hab : a ≤ b) (hby : b ≤ y) :
    (x ^ 2 - y * √(a * b)) ^ 2 ≤ 4 * a * b * (x - y) ^ 2 := by
  have ha₀ : 0 ≤ a := hx₀.trans hxa
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have hx_le_ab : x ≤ √(a * b) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hab_le_y : √(a * b) ≤ y := by
    refine Real.sqrt_le_iff.mpr ⟨hb₀.trans hby, ?_⟩
    nlinarith
  have hdiff_nonneg : 0 ≤ y * √(a * b) - x ^ 2 := by
    nlinarith
  have hdiff_le : y * √(a * b) - x ^ 2 ≤ (x + √(a * b)) * (y - x) := by
    have hid : y * √(a * b) - x ^ 2 = x * (√(a * b) - x) + √(a * b) * (y - x) := by ring
    rw [hid]
    have h1 : x * (√(a * b) - x) ≤ x * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith) hx₀
    linarith
  have hsum_le : (x + √(a * b)) ^ 2 ≤ 4 * a * b := by
    have h1 : x + √(a * b) ≤ 2 * √(a * b) := by linarith
    have h2 : (x + √(a * b)) ^ 2 ≤ (2 * √(a * b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg (a * b)]) h1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha₀ hb₀)] at h2
    linarith
  calc
    (x ^ 2 - y * √(a * b)) ^ 2 = (y * √(a * b) - x ^ 2) ^ 2 := by ring
    _ ≤ ((x + √(a * b)) * (y - x)) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    _ = (x + √(a * b)) ^ 2 * (x - y) ^ 2 := by ring
    _ ≤ (4 * a * b) * (x - y) ^ 2 := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
    _ = 4 * a * b * (x - y) ^ 2 := by ring

private lemma mul_sqrt_self_sub_sq_le_four_mul {x y b : ℝ}
    (hx₀ : 0 ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    (x * √x - y * √y) ^ 2 ≤ 4 * b * (x - y) ^ 2 := by
  have hy₀ : 0 ≤ y := hx₀.trans hxy
  have hb₀ : 0 ≤ b := hy₀.trans hyb
  have hsx_le_sy : √x ≤ √y := Real.sqrt_le_sqrt hxy
  have hsy_le_sb : √y ≤ √b := Real.sqrt_le_sqrt hyb
  have hsx_le_sb : √x ≤ √b := hsx_le_sy.trans hsy_le_sb
  have hdiff_eq : y * √y - x * √x = (√y - √x) * (y + √x * √y + x) := by
    have h1 : √y * √y = y := Real.mul_self_sqrt hy₀
    have h2 : √x * √x = x := Real.mul_self_sqrt hx₀
    calc
      y * √y - x * √x = (√y * √y) * √y - (√x * √x) * √x := by rw [h1, h2]
      _ = (√y - √x) * (√y * √y + √x * √y + √x * √x) := by ring
      _ = (√y - √x) * (y + √x * √y + x) := by rw [h1, h2]
  have hprod_eq : (√y - √x) * (√y + √x) = y - x := by
    calc
      (√y - √x) * (√y + √x) = √y * √y - √x * √x := by ring
      _ = y - x := by rw [Real.mul_self_sqrt hy₀, Real.mul_self_sqrt hx₀]
  have hquad_le : y + √x * √y + x ≤ 2 * √b * (√y + √x) := by
    have hy1 : y ≤ √b * √y := by
      calc
        y = √y * √y := (Real.mul_self_sqrt hy₀).symm
        _ ≤ √b * √y := mul_le_mul_of_nonneg_right hsy_le_sb (Real.sqrt_nonneg _)
    have hxy1 : √x * √y ≤ √b * √x := by
      have : √y * √x ≤ √b * √x := mul_le_mul_of_nonneg_right hsy_le_sb (Real.sqrt_nonneg _)
      linarith [show √x * √y = √y * √x by ring]
    have hx1 : x ≤ √b * √x := by
      calc
        x = √x * √x := (Real.mul_self_sqrt hx₀).symm
        _ ≤ √b * √x := mul_le_mul_of_nonneg_right hsx_le_sb (Real.sqrt_nonneg _)
    linarith
  have hdiff_nonneg : 0 ≤ y * √y - x * √x := by
    rw [hdiff_eq]
    exact mul_nonneg (sub_nonneg.mpr hsx_le_sy) (by positivity)
  have hdiff_le : y * √y - x * √x ≤ 2 * √b * (y - x) := by
    rw [hdiff_eq]
    calc
      (√y - √x) * (y + √x * √y + x)
          ≤ (√y - √x) * (2 * √b * (√y + √x)) :=
            mul_le_mul_of_nonneg_left hquad_le (sub_nonneg.mpr hsx_le_sy)
      _ = 2 * √b * ((√y - √x) * (√y + √x)) := by ring
      _ = 2 * √b * (y - x) := by rw [hprod_eq]
  calc
    (x * √x - y * √y) ^ 2 = (y * √y - x * √x) ^ 2 := by ring
    _ ≤ (2 * √b * (y - x)) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    _ = 4 * (√b) ^ 2 * (x - y) ^ 2 := by ring
    _ = 4 * b * (x - y) ^ 2 := by rw [Real.sq_sqrt hb₀]

private lemma mul_sqrt_self_sub_mul_sqrt_sq_le_four_mul {x y b : ℝ}
    (hx₀ : 0 ≤ x) (hxb : x ≤ b) (hby : b ≤ y) :
    (x * √x - y * √b) ^ 2 ≤ 4 * b * (x - y) ^ 2 := by
  have hb₀ : 0 ≤ b := hx₀.trans hxb
  have hy₀ : 0 ≤ y := hb₀.trans hby
  have hsx_le_sb : √x ≤ √b := Real.sqrt_le_sqrt hxb
  have hsb_le_sy : √b ≤ √y := Real.sqrt_le_sqrt hby
  have hbx_le_b : √b * √x ≤ b := by
    calc
      √b * √x ≤ √b * √b := mul_le_mul_of_nonneg_left hsx_le_sb (Real.sqrt_nonneg _)
      _ = b := Real.mul_self_sqrt hb₀
  have hdiff_eq : y * √b - x * √x = √x * (√b * √x - x) + √b * (y - x) := by
    calc
      y * √b - x * √x = √b * x - x * √x + √b * (y - x) := by ring
      _ = √b * (√x * √x) - x * √x + √b * (y - x) := by rw [Real.mul_self_sqrt hx₀]
      _ = √x * (√b * √x - x) + √b * (y - x) := by ring
  have hdiff_nonneg : 0 ≤ y * √b - x * √x := by
    nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg x]
  have hdiff_le : y * √b - x * √x ≤ 2 * √b * (y - x) := by
    rw [hdiff_eq]
    have h1 : √x * (√b * √x - x) ≤ √b * (y - x) := by
      have hnonneg : 0 ≤ √b * √x - x := by
        have : √x * √x ≤ √b * √x := mul_le_mul_of_nonneg_right hsx_le_sb (Real.sqrt_nonneg _)
        linarith [Real.mul_self_sqrt hx₀]
      exact mul_le_mul hsx_le_sb (by linarith) hnonneg (Real.sqrt_nonneg _)
    linarith
  calc
    (x * √x - y * √b) ^ 2 = (y * √b - x * √x) ^ 2 := by ring
    _ ≤ (2 * √b * (y - x)) ^ 2 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    _ = 4 * (√b) ^ 2 * (x - y) ^ 2 := by ring
    _ = 4 * b * (x - y) ^ 2 := by rw [Real.sq_sqrt hb₀]

/-! ### Pointwise quadratic increment bounds for `poissonTruncWeight` when `a, b ≥ 2` -/

private lemma poissonTruncWeight_of_ge_of_le_of_le {a b : ℝ} {x : ℕ} (hx : 4 ≤ x)
    (hxa : (x : ℝ) ≤ a) (hxb : (x : ℝ) ≤ b) :
    poissonTruncWeight a b x = (x : ℝ) ^ 2 := by
  rw [poissonTruncWeight_of_ge hx, min_eq_left hxa, min_eq_left hxb,
    Real.sqrt_mul_self (Nat.cast_nonneg x)]
  ring

private lemma poissonTruncWeight_of_ge_of_ge_of_le {a b : ℝ} {x : ℕ} (hx : 4 ≤ x)
    (hax : a ≤ (x : ℝ)) (hxb : (x : ℝ) ≤ b) :
    poissonTruncWeight a b x = (x : ℝ) * √(a * (x : ℝ)) := by
  rw [poissonTruncWeight_of_ge hx, min_eq_right hax, min_eq_left hxb]

private lemma poissonTruncWeight_of_ge_of_ge_of_ge {a b : ℝ} {x : ℕ} (hx : 4 ≤ x)
    (hax : a ≤ (x : ℝ)) (hbx : b ≤ (x : ℝ)) :
    poissonTruncWeight a b x = (x : ℝ) * √(a * b) := by
  rw [poissonTruncWeight_of_ge hx, min_eq_right hax, min_eq_right hbx]

private lemma poissonTruncWeight_sub_sq_le_of_four_le_of_le {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b)
    {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) (hxy : (x : ℝ) ≤ (y : ℝ)) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy₀ : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  by_cases hxa : (x : ℝ) ≤ a
  · by_cases hya : (y : ℝ) ≤ a
    · rw [poissonTruncWeight_of_ge_of_le_of_le hx hxa (hxa.trans hab),
        poissonTruncWeight_of_ge_of_le_of_le hy hya (hya.trans hab)]
      exact sq_sub_sq_le_four_mul hx₀ hy₀ hxa hya hab
    · push Not at hya
      by_cases hyb : (y : ℝ) ≤ b
      · rw [poissonTruncWeight_of_ge_of_le_of_le hx hxa (hxa.trans hab),
          poissonTruncWeight_of_ge_of_ge_of_le hy hya.le hyb]
        exact sq_sub_mul_sqrt_le_four_mul hx₀ hxa hya.le hyb
      · push Not at hyb
        rw [poissonTruncWeight_of_ge_of_le_of_le hx hxa (hxa.trans hab),
          poissonTruncWeight_of_ge_of_ge_of_ge hy (hab.trans hyb.le) hyb.le]
        exact sq_sub_mul_sqrt_ab_le_four_mul hx₀ hxa hab hyb.le
  · push Not at hxa
    by_cases hxb : (x : ℝ) ≤ b
    · by_cases hyb : (y : ℝ) ≤ b
      · rw [poissonTruncWeight_of_ge_of_ge_of_le hx hxa.le hxb,
          poissonTruncWeight_of_ge_of_ge_of_le hy (hxa.le.trans hxy) hyb,
          Real.sqrt_mul ha₀ (x : ℝ), Real.sqrt_mul ha₀ (y : ℝ)]
        have hid : ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √(y : ℝ))) ^ 2 =
            a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by
          calc
            ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √(y : ℝ))) ^ 2
                = (√a) ^ 2 * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by ring
            _ = a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by rw [Real.sq_sqrt ha₀]
        rw [hid]
        calc
          a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2
              ≤ a * (4 * b * ((x : ℝ) - (y : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_sqrt_self_sub_sq_le_four_mul hx₀ hxy hyb) ha₀
          _ = 4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
      · push Not at hyb
        rw [poissonTruncWeight_of_ge_of_ge_of_le hx hxa.le hxb,
          poissonTruncWeight_of_ge_of_ge_of_ge hy (hab.trans hyb.le) hyb.le,
          Real.sqrt_mul ha₀ (x : ℝ), Real.sqrt_mul ha₀ b]
        have hid : ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √b)) ^ 2 =
            a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by
          calc
            ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √b)) ^ 2
                = (√a) ^ 2 * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by ring
            _ = a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by rw [Real.sq_sqrt ha₀]
        rw [hid]
        calc
          a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2
              ≤ a * (4 * b * ((x : ℝ) - (y : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_sqrt_self_sub_mul_sqrt_sq_le_four_mul hx₀ hxb hyb.le) ha₀
          _ = 4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
    · push Not at hxb
      rw [poissonTruncWeight_of_ge_of_ge_of_ge hx (hab.trans hxb.le) hxb.le,
        poissonTruncWeight_of_ge_of_ge_of_ge hy (hab.trans (hxb.le.trans hxy)) (hxb.le.trans hxy)]
      have hid : ((x : ℝ) * √(a * b) - (y : ℝ) * √(a * b)) ^ 2 =
          a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
        calc
          ((x : ℝ) * √(a * b) - (y : ℝ) * √(a * b)) ^ 2
              = (√(a * b)) ^ 2 * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
          _ = a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by rw [Real.sq_sqrt (mul_nonneg ha₀ hb₀)]
      rw [hid]
      nlinarith [mul_nonneg ha₀ hb₀, sq_nonneg ((x : ℝ) - (y : ℝ))]

/-- Pointwise quadratic increment bound for `poissonTruncWeight a b` on `{x ≥ 4, y ≥ 4}` when
`4 ≤ a ≤ b` (covering all nine regions $(\mathrm{I})_1, \dots, (\mathrm{I})_9$). -/
theorem poissonTruncWeight_sub_sq_le_of_four_le {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b)
    {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact poissonTruncWeight_sub_sq_le_of_four_le_of_le ha hab hx hy hxy
  · have hsym := poissonTruncWeight_sub_sq_le_of_four_le_of_le ha hab hy hx hyx
    linarith [show (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 =
        (poissonTruncWeight a b y - poissonTruncWeight a b x) ^ 2 by ring,
      show ((x : ℝ) - (y : ℝ)) ^ 2 = ((y : ℝ) - (x : ℝ)) ^ 2 by ring]

/-- Pointwise quadratic increment bound for `poissonTruncWeight a b` on `{x ≥ 4, y ≥ 4}` when
`0 ≤ a ≤ 4` and `0 ≤ b ≤ 4`. -/
theorem poissonTruncWeight_sub_sq_le_of_lt_four_lt_four {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 4)
    (hb₀ : 0 ≤ b) (hb : b ≤ 4) {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rw [poissonTruncWeight_eq_sqrt_mul_poissonTruncId ha hb x,
    poissonTruncWeight_eq_sqrt_mul_poissonTruncId ha hb y,
    poissonTruncId_of_ge hx, poissonTruncId_of_ge hy]
  have hid : (√(a * b) * (x : ℝ) - √(a * b) * (y : ℝ)) ^ 2 =
      a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
    calc
      (√(a * b) * (x : ℝ) - √(a * b) * (y : ℝ)) ^ 2
          = (√(a * b)) ^ 2 * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
      _ = a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by rw [Real.sq_sqrt (mul_nonneg ha₀ hb₀)]
  rw [hid]
  nlinarith [mul_nonneg ha₀ hb₀, sq_nonneg ((x : ℝ) - (y : ℝ))]

private lemma poissonTruncWeight_sub_sq_le_of_lt_four_ge_four_of_le {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 4) (hb : 4 ≤ b) {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y)
    (hxy : (x : ℝ) ≤ (y : ℝ)) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have hb₀ : 0 ≤ b := by linarith
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy₀ : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hax : a ≤ (x : ℝ) := ha.trans (by exact_mod_cast hx)
  have hay : a ≤ (y : ℝ) := ha.trans (by exact_mod_cast hy)
  by_cases hxb : (x : ℝ) ≤ b
  · by_cases hyb : (y : ℝ) ≤ b
    · rw [poissonTruncWeight_of_ge_of_ge_of_le hx hax hxb,
        poissonTruncWeight_of_ge_of_ge_of_le hy hay hyb,
        Real.sqrt_mul ha₀ (x : ℝ), Real.sqrt_mul ha₀ (y : ℝ)]
      have hid : ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √(y : ℝ))) ^ 2 =
          a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by
        calc
          ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √(y : ℝ))) ^ 2
              = (√a) ^ 2 * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by ring
          _ = a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2 := by rw [Real.sq_sqrt ha₀]
      rw [hid]
      calc
        a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √(y : ℝ)) ^ 2
            ≤ a * (4 * b * ((x : ℝ) - (y : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_sqrt_self_sub_sq_le_four_mul hx₀ hxy hyb) ha₀
        _ = 4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
    · push Not at hyb
      rw [poissonTruncWeight_of_ge_of_ge_of_le hx hax hxb,
        poissonTruncWeight_of_ge_of_ge_of_ge hy hay hyb.le,
        Real.sqrt_mul ha₀ (x : ℝ), Real.sqrt_mul ha₀ b]
      have hid : ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √b)) ^ 2 =
          a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by
        calc
          ((x : ℝ) * (√a * √(x : ℝ)) - (y : ℝ) * (√a * √b)) ^ 2
              = (√a) ^ 2 * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by ring
          _ = a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2 := by rw [Real.sq_sqrt ha₀]
      rw [hid]
      calc
        a * ((x : ℝ) * √(x : ℝ) - (y : ℝ) * √b) ^ 2
            ≤ a * (4 * b * ((x : ℝ) - (y : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_sqrt_self_sub_mul_sqrt_sq_le_four_mul hx₀ hxb hyb.le) ha₀
        _ = 4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
  · push Not at hxb
    rw [poissonTruncWeight_of_ge_of_ge_of_ge hx hax hxb.le,
      poissonTruncWeight_of_ge_of_ge_of_ge hy hay (hxb.le.trans hxy)]
    have hid : ((x : ℝ) * √(a * b) - (y : ℝ) * √(a * b)) ^ 2 =
        a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
      calc
        ((x : ℝ) * √(a * b) - (y : ℝ) * √(a * b)) ^ 2
            = (√(a * b)) ^ 2 * ((x : ℝ) - (y : ℝ)) ^ 2 := by ring
        _ = a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by rw [Real.sq_sqrt (mul_nonneg ha₀ hb₀)]
    rw [hid]
    nlinarith [mul_nonneg ha₀ hb₀, sq_nonneg ((x : ℝ) - (y : ℝ))]

/-- Pointwise quadratic increment bound for `poissonTruncWeight a b` on `{x ≥ 4, y ≥ 4}` when
`0 ≤ a ≤ 4 ≤ b` (covering the four regions $(\mathrm{I})_{1'}, \dots, (\mathrm{I})_{4'}$). -/
theorem poissonTruncWeight_sub_sq_le_of_lt_four_ge_four {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 4)
    (hb : 4 ≤ b) {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact poissonTruncWeight_sub_sq_le_of_lt_four_ge_four_of_le ha₀ ha hb hx hy hxy
  · have hsym := poissonTruncWeight_sub_sq_le_of_lt_four_ge_four_of_le ha₀ ha hb hy hx hyx
    linarith [show (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 =
        (poissonTruncWeight a b y - poissonTruncWeight a b x) ^ 2 by ring,
      show ((x : ℝ) - (y : ℝ)) ^ 2 = ((y : ℝ) - (x : ℝ)) ^ 2 by ring]

private lemma poissonTruncWeight_sub_sq_le_of_ordered {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := ha₀.trans hab
  by_cases ha4 : a ≤ 4
  · by_cases hb4 : b ≤ 4
    · exact poissonTruncWeight_sub_sq_le_of_lt_four_lt_four ha₀ ha4 hb₀ hb4 hx hy
    · push Not at hb4
      exact poissonTruncWeight_sub_sq_le_of_lt_four_ge_four ha₀ ha4 hb4.le hx hy
  · push Not at ha4
    exact poissonTruncWeight_sub_sq_le_of_four_le ha4.le hab hx hy

/-- Unified pointwise quadratic increment bound for `poissonTruncWeight a b` on `{x ≥ 4, y ≥ 4}`
valid for all `a, b ≥ 2`. -/
theorem poissonTruncWeight_sub_sq_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y : ℕ} (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (poissonTruncWeight a b x - poissonTruncWeight a b y) ^ 2 ≤
      4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rcases le_total a b with hab | hba
  · exact poissonTruncWeight_sub_sq_le_of_ordered ha hab hx hy
  · rw [poissonTruncWeight_comm a b x, poissonTruncWeight_comm a b y]
    linarith [poissonTruncWeight_sub_sq_le_of_ordered hb hba hx hy,
      show 4 * a * b * ((x : ℝ) - (y : ℝ)) ^ 2 = 4 * b * a * ((x : ℝ) - (y : ℝ)) ^ 2 by ring]

/-! ### Variance-to-expectation bounds in the regimes `a, b ≥ 2` and `0 ≤ a < 2` -/

/-- Upper bound on the interior double-tail variance term `poissonVarTermI r a b` for all
Poisson rates `r : ℝ≥0` and thresholds `a, b ≥ 2`. -/
theorem poissonVarTermI_le {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    poissonVarTermI r a b ≤ 56 * a * b * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hK : 0 ≤ 4 * a * b := by positivity
  have hI : poissonVarTermI r a b ≤ (4 * a * b) * (2 * Var[poissonTruncId; Po(r)]) :=
    poissonVarTermI_le_of_pointwise hK fun _ _ hx hy ↦ poissonTruncWeight_sub_sq_le ha hb hx hy
  have hvar : Var[poissonTruncId; Po(r)] ≤ 7 * ∫ x, poissonTruncId x ∂Po(r) :=
    variance_poissonTruncId_poissonMeasure_le r
  have hint : ∫ x, poissonTruncId x ∂Po(r) ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    integral_poissonTruncId_le_integral_poissonTruncWeight r (by linarith) (by linarith)
  nlinarith

/-- Corrected variance-to-expectation inequality in the regime `a, b ≥ 2`:
`Var[poissonTruncWeight a b; Po(r)] ≤ (28 + 115200 * exp 16) * (a * b) * E[poissonTruncWeight a b]`.
-/
theorem variance_poissonTruncWeight_le_of_two_le {r : ℝ≥0} {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Var[poissonTruncWeight a b; Po(r)] ≤
      (28 + 115200 * exp 16) * (a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hsplit := two_mul_variance_poissonTruncWeight_eq_add_terms r a b
  have hI := poissonVarTermI_le (r := r) ha hb
  have hII := poissonVarTermII_le (r := r) ha hb
  have hIII := poissonVarTermIII_le (r := r) ha hb
  have hsqrt_le_ab : √(a * b) ≤ a * b := by
    have h4 : (4 : ℝ) ≤ a * b := by nlinarith
    have h2 : (2 : ℝ) ≤ √(a * b) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hsq : √(a * b) * √(a * b) = a * b := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hint_nonneg : 0 ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    integral_nonneg (poissonTruncWeight_nonneg a b)
  have hII' : poissonVarTermII r a b ≤
      (115200 * exp 16) * (a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    hII.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le_ab (by positivity)) hint_nonneg)
  have hIII' : poissonVarTermIII r a b ≤
      (115200 * exp 16) * (a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    hIII.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_le_ab (by positivity)) hint_nonneg)
  linarith

/-- Exact scaling identity for Section 3.2 (`main.tex:458`) when
`0 ≤ a ≤ 2` and `0 ≤ b`: `a * b * E[X_{2,b}] = √2 * (√a * b * E[X_{a,b}])`. -/
theorem mul_integral_poissonTruncWeight_two_eq (r : ℝ≥0) {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 2) (hb₀ : 0 ≤ b) :
    a * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r) =
      √2 * (√a * b * ∫ x, poissonTruncWeight a b x ∂Po(r)) := by
  rw [integral_poissonTruncWeight_of_le_two r ha₀ ha hb₀]
  have hsqrt2_ne : (√2 : ℝ) ≠ 0 := by positivity
  calc
    a * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r)
        = (√a * √a) * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r) := by
          rw [Real.mul_self_sqrt ha₀]
    _ = √2 * (√a * b * ((√a / √2) * ∫ x, poissonTruncWeight 2 b x ∂Po(r))) := by
          field_simp [hsqrt2_ne]

/-- Under all standing hypotheses of Section 3.2 (`0 < r`, `0 < a`, `a ≤ 2 ≤ b`), the displayed
equality `a * b * E[X_{2,b}] = √a * b * E[X_{a,b}]` in `main.tex:458` fails because the exact
ratio between the two sides is `√2 ≠ 1`. -/
theorem mul_integral_poissonTruncWeight_two_ne_of_pos {r : ℝ≥0} (hr : 0 < r) {a b : ℝ}
    (ha₀ : 0 < a) (ha : a ≤ 2) (hb : 2 ≤ b) :
    a * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r) ≠
      √a * b * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hb₀ : 0 ≤ b := by linarith
  have hmin : 0 < min ((r : ℝ) * √(min (r : ℝ) 2 * min (r : ℝ) b)) ((r : ℝ) ^ 4) := by
    refine lt_min ?_ (pow_pos hr 4)
    have h02 : 0 < min (r : ℝ) 2 := lt_min hr (by norm_num)
    have h0b : 0 < min (r : ℝ) b := lt_min hr (by linarith)
    exact mul_pos hr (Real.sqrt_pos.mpr (mul_pos h02 h0b))
  have hint2_pos : 0 < ∫ x, poissonTruncWeight 2 b x ∂Po(r) :=
    lt_of_lt_of_le (mul_pos (by positivity) hmin)
      (expectation_poissonTruncWeight_ge le_rfl hb)
  have hinta_pos : 0 < ∫ x, poissonTruncWeight a b x ∂Po(r) := by
    rw [integral_poissonTruncWeight_of_le_two r ha₀.le ha hb₀]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr ha₀) (by positivity)) hint2_pos
  have hrhs_pos : 0 < √a * b * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr ha₀) (by linarith)) hinta_pos
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [mul_integral_poissonTruncWeight_two_eq r ha₀.le ha hb₀]
  exact ne_of_gt (by nlinarith)

/-- Concrete counterexample under all standing hypotheses of Section 3.2 (`0 < r`,
`0 ≤ a < 2 ≤ b`) refuting the literal displayed equality in
`main.tex:458` (`arXiv:2207.02819v1`). -/
theorem exists_counterexample_section32_scaling_identity :
    ∃ (r : ℝ≥0) (a b : ℝ), 0 < r ∧ 0 ≤ a ∧ a < 2 ∧ 2 ≤ b ∧
      a * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r) ≠
        √a * b * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  ⟨1, 1, 2, one_pos, zero_le_one, by norm_num, le_rfl,
    mul_integral_poissonTruncWeight_two_ne_of_pos one_pos one_pos (by norm_num) le_rfl⟩

/-- Corrected variance-to-expectation inequality in the regime `0 ≤ a ≤ 2 ≤ b`, with constant
`2 * (28 + 115200 * exp 16)` and scale factor `√a * b`. -/
theorem variance_poissonTruncWeight_le_of_lt_two_ge_two {r : ℝ≥0} {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 2) (hb : 2 ≤ b) :
    Var[poissonTruncWeight a b; Po(r)] ≤
      2 * (28 + 115200 * exp 16) * (√a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hb₀ : 0 ≤ b := by linarith
  have hvar2 := variance_poissonTruncWeight_le_of_two_le (r := r) le_rfl hb
  rw [variance_poissonTruncWeight_of_le_two r ha₀ ha hb₀]
  have hint_nonneg : 0 ≤ √a * b * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg a) hb₀)
      (integral_nonneg (poissonTruncWeight_nonneg a b))
  have hsqrt2_le_two : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    (a / 2) * Var[poissonTruncWeight 2 b; Po(r)]
        ≤ (a / 2) * ((28 + 115200 * exp 16) * (2 * b) * ∫ x, poissonTruncWeight 2 b x ∂Po(r)) :=
          mul_le_mul_of_nonneg_left hvar2 (by positivity)
    _ = (28 + 115200 * exp 16) * (a * b * ∫ x, poissonTruncWeight 2 b x ∂Po(r)) := by ring
    _ = (28 + 115200 * exp 16) * (√2 * (√a * b * ∫ x, poissonTruncWeight a b x ∂Po(r))) := by
          rw [mul_integral_poissonTruncWeight_two_eq r ha₀ ha hb₀]
    _ ≤ (28 + 115200 * exp 16) * (2 * (√a * b * ∫ x, poissonTruncWeight a b x ∂Po(r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt2_le_two hint_nonneg) (by positivity)
    _ = 2 * (28 + 115200 * exp 16) * (√a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by ring

/-- Corrected variance-to-expectation inequality in the regime `0 ≤ a, b ≤ 2`:
`Var[poissonTruncWeight a b; Po(r)] ≤ 7 * √(a * b) * E[poissonTruncWeight a b]`. -/
theorem variance_poissonTruncWeight_le_of_lt_two_lt_two {r : ℝ≥0} {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha : a ≤ 2) (hb₀ : 0 ≤ b) (hb : b ≤ 2) :
    Var[poissonTruncWeight a b; Po(r)] ≤
      7 * √(a * b) * ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have ha4 : a ≤ 4 := ha.trans (by norm_num)
  have hb4 : b ≤ 4 := hb.trans (by norm_num)
  rw [variance_poissonTruncWeight_of_le_four r ha₀ ha4 hb₀ hb4,
    integral_poissonTruncWeight_of_le_four r ha4 hb4]
  have hvar := variance_poissonTruncId_poissonMeasure_le r
  have hab_nonneg : 0 ≤ a * b := mul_nonneg ha₀ hb₀
  calc
    a * b * Var[poissonTruncId; Po(r)]
        ≤ a * b * (7 * ∫ x, poissonTruncId x ∂Po(r)) :=
          mul_le_mul_of_nonneg_left hvar hab_nonneg
    _ = 7 * (√(a * b) * √(a * b)) * ∫ x, poissonTruncId x ∂Po(r) := by
          rw [Real.mul_self_sqrt hab_nonneg]; ring
    _ = 7 * √(a * b) * (√(a * b) * ∫ x, poissonTruncId x ∂Po(r)) := by ring

/-! ### Main Lemma 1: Corrected variance bound -/

/-- The scale factor $\max\{ab, \sqrt{a}b, \sqrt{ab}\}$ appearing in the corrected variance bound
for `poissonTruncWeight a b` when $0 \le a \le b$. -/
def poissonWeightScaleFactor (a b : ℝ) : ℝ :=
  max (a * b) (max (√a * b) (√(a * b)))

/-- Definitional unfolding of `poissonWeightScaleFactor`. -/
theorem poissonWeightScaleFactor_def (a b : ℝ) :
    poissonWeightScaleFactor a b = max (a * b) (max (√a * b) (√(a * b))) := by
  rfl

/-- Nonnegativity of `poissonWeightScaleFactor a b`. -/
theorem poissonWeightScaleFactor_nonneg (a b : ℝ) :
    0 ≤ poissonWeightScaleFactor a b :=
  le_trans (Real.sqrt_nonneg (a * b)) ((le_max_right _ _).trans (le_max_right _ _))

/-- Whenever `2 ≤ a` and `2 ≤ b`, `poissonWeightScaleFactor a b` simplifies to `a * b`. -/
theorem poissonWeightScaleFactor_eq_mul_of_two_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    poissonWeightScaleFactor a b = a * b := by
  rw [poissonWeightScaleFactor_def]
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hsqrta : √a ≤ a := by
    refine Real.sqrt_le_iff.mpr ⟨ha₀, ?_⟩
    nlinarith
  have h1 : √a * b ≤ a * b := mul_le_mul_of_nonneg_right hsqrta hb₀
  have h2 : √(a * b) ≤ a * b := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha₀ hb₀, ?_⟩
    have hab4 : (4 : ℝ) ≤ a * b := by nlinarith
    nlinarith
  exact max_eq_left (max_le h1 h2)

/-- Explicit corrected variance-to-expectation bound under `Po(r)`
for all `r : ℝ≥0` and `0 ≤ a ≤ b`, with constant `2 * (28 + 115200 * exp 16)`. -/
theorem variance_poissonTruncWeight_poissonMeasure_le (r : ℝ≥0) {a b : ℝ}
    (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    Var[poissonTruncWeight a b; Po(r)] ≤
      2 * (28 + 115200 * exp 16) * poissonWeightScaleFactor a b *
        ∫ x, poissonTruncWeight a b x ∂Po(r) := by
  have hint_nonneg : 0 ≤ ∫ x, poissonTruncWeight a b x ∂Po(r) :=
    integral_nonneg (poissonTruncWeight_nonneg a b)
  have hC_pos : 0 < 2 * (28 + 115200 * exp 16) := by positivity
  by_cases ha2 : 2 ≤ a
  · have hb2 : 2 ≤ b := ha2.trans hab
    have hbase := variance_poissonTruncWeight_le_of_two_le (r := r) ha2 hb2
    have hfac : a * b ≤ poissonWeightScaleFactor a b := le_max_left _ _
    have hconst : (28 + 115200 * exp 16) * (a * b) ≤
        2 * (28 + 115200 * exp 16) * poissonWeightScaleFactor a b := by
      have h1 : (28 + 115200 * exp 16) * (a * b) ≤
          2 * (28 + 115200 * exp 16) * (a * b) := by
        nlinarith [mul_nonneg ha₀ (ha₀.trans hab), exp_pos (16 : ℝ)]
      exact h1.trans (mul_le_mul_of_nonneg_left hfac hC_pos.le)
    exact hbase.trans (mul_le_mul_of_nonneg_right hconst hint_nonneg)
  · push Not at ha2
    by_cases hb2 : 2 ≤ b
    · have hbase := variance_poissonTruncWeight_le_of_lt_two_ge_two (r := r) ha₀ ha2.le hb2
      have hfac : √a * b ≤ poissonWeightScaleFactor a b :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac hC_pos.le) hint_nonneg)
    · push Not at hb2
      have hbase := variance_poissonTruncWeight_le_of_lt_two_lt_two (r := r) ha₀ ha2.le
        (ha₀.trans hab) hb2.le
      have hfac : √(a * b) ≤ poissonWeightScaleFactor a b :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hconst : 7 * √(a * b) ≤
          2 * (28 + 115200 * exp 16) * poissonWeightScaleFactor a b := by
        have h7 : 7 * √(a * b) ≤ 2 * (28 + 115200 * exp 16) * √(a * b) := by
          nlinarith [Real.sqrt_nonneg (a * b), one_le_exp (by norm_num : (0 : ℝ) ≤ 16)]
        exact h7.trans (mul_le_mul_of_nonneg_left hfac hC_pos.le)
      exact hbase.trans (mul_le_mul_of_nonneg_right hconst hint_nonneg)

/-- Law-transferred corrected variance-to-expectation bound for any
Poisson random variable `X` of rate `r` under `P` and thresholds `0 ≤ a ≤ b`. -/
theorem variance_poissonTruncWeight_of_hasLaw_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} {a b : ℝ}
    (hX : HasLaw X Po(r) P) (ha₀ : 0 ≤ a) (hab : a ≤ b) :
    Var[fun ω ↦ poissonTruncWeight a b (X ω); P] ≤
      2 * (28 + 115200 * exp 16) * poissonWeightScaleFactor a b *
        ∫ ω, poissonTruncWeight a b (X ω) ∂P := by
  rw [variance_poissonTruncWeight_of_hasLaw hX, integral_poissonTruncWeight_of_hasLaw hX]
  exact variance_poissonTruncWeight_poissonMeasure_le r ha₀ hab

/-- Existential statement of Lemma 1 (, Correction of Claim 2.2) on
`poissonMeasure r`: there exists an absolute constant `C > 0` such that for all `r : ℝ≥0` and
`b ≥ a ≥ 0`,
`Var[X_{a,b}] ≤ C * max {ab, √a b, √(ab)} * E[X_{a,b}]`. -/
theorem exists_const_variance_poissonTruncWeight_le :
    ∃ C > (0 : ℝ), ∀ (r : ℝ≥0) (a b : ℝ), 0 ≤ a → a ≤ b →
      Var[poissonTruncWeight a b; Po(r)] ≤
        C * max (a * b) (max (√a * b) (√(a * b))) * ∫ x, poissonTruncWeight a b x ∂Po(r) :=
  ⟨2 * (28 + 115200 * exp 16), by positivity, fun r _ _ ha₀ hab ↦
    variance_poissonTruncWeight_poissonMeasure_le r ha₀ hab⟩

/-- Random-variable (`HasLaw`) existential statement of Lemma 1 (,
Correction of Claim 2.2): there exists an absolute constant `C > 0` such that for every Poisson
random variable `X` of rate `r` and thresholds `b ≥ a ≥ 0`,
`Var[X_{a,b}] ≤ C * max {ab, √a b, √(ab)} * E[X_{a,b}]`. -/
theorem exists_const_variance_poissonTruncWeight_hasLaw_le :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
      (r : ℝ≥0) (a b : ℝ), HasLaw X Po(r) P → 0 ≤ a → a ≤ b →
        Var[fun ω ↦ poissonTruncWeight a b (X ω); P] ≤
          C * max (a * b) (max (√a * b) (√(a * b))) *
            ∫ ω, poissonTruncWeight a b (X ω) ∂P :=
  ⟨2 * (28 + 115200 * exp 16), by positivity, fun _ _ _ hX ha₀ hab ↦
    variance_poissonTruncWeight_of_hasLaw_le hX ha₀ hab⟩

end

end Papers.arxiv_2207_02819
