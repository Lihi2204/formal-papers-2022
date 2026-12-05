module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expressions for the exact curved surface area of a hemiellipsoid via
   Mellin-Barnes type contour integration", arXiv:2210.02858 (v1),
   https://arxiv.org/abs/2210.02858. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2210_02858.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2210_02858.AnalyticContinuation
import Papers.arxiv_2210_02858.FormulaEquivalences
import Papers.arxiv_2210_02858.HemiellipsoidArea
import Papers.arxiv_2210_02858.HemiellipsoidClosedForms

/-!
# Special Cases: Ellipsoid, Oblate Spheroid, Prolate Spheroid, and Sphere (`arXiv:2210.02858v1`)

This module formalizes the special ${}_2F_1$ identities  and  from
Section 1 and all six total curved surface area specializations `(i)`–`(vi)` in Section 4 of
Pathan, Qureshi, and Majid (`arXiv:2210.02858v1`):
* **Section 1**: closed forms for
  ${}_2F_1(\frac{1}{2}, 2; \frac{3}{2}; z)$ and ${}_2F_1(\frac{3}{2}, 2; \frac{5}{2}; z)$
  in terms of $\tanh^{-1}(\sqrt{z}) / \sqrt{z}$ for $0 < z < 1$.
* **Section 4(i)**: total curved surface area of a triaxial ellipsoid along
  the $z$-axis (`ellipsoidTotalArea_eq_S1`).
* **Section 4(ii)** (, , and logarithmic form): total curved
  surface area of an oblate spheroid ($b = a > c > 0$) in terms of ${}_2F_1$, $\tanh^{-1}$, and
  $\ln$.
* **Section 4(iii)**: total curved surface area of a
  triaxial ellipsoid along the $x$-axis in Cases I and II.
* **Section 4(iv)** (, , , and $\sin^{-1}$
  form): total curved surface area of a prolate spheroid ($c = b < a$) in terms of ${}_2F_1$,
  complex $\tanh^{-1}$, $\tan^{-1}$, and $\sin^{-1}$.
* **Section 4(v)**: Case II prolate
  spheroid formulas ($2 < a^2 / b^2$).
* **Section 4(vi)**: total curved surface area $4\pi a^2$ of a sphere ($b = c = a > 0$).
* **Non-vacuity witnesses**: explicit rational scalene ellipsoids `(5, 4, 3)` (Case I) and
  `(3, 2, 1)` (Case II) and prolate spheroids `(5, 4)` and `(3, 2)` verifying joint consistency
  of all hypotheses.

## Main declarations

* `Papers.arxiv_2210_02858.ordinaryHypergeometric_half_two_three_half_eq_artanh`.
* `Papers.arxiv_2210_02858.ordinaryHypergeometric_three_half_two_five_half_eq_artanh`.
* `Papers.arxiv_2210_02858.complexArtanh`: complex inverse hyperbolic tangent on `ℂ`.
* `Papers.arxiv_2210_02858.ellipsoidTotalArea_eq_S1`.
* `Papers.arxiv_2210_02858.oblateSpheroidTotalArea_eq_hypergeom`.
* `Papers.arxiv_2210_02858.oblateSpheroidTotalArea_eq_artanh`.
* `Papers.arxiv_2210_02858.oblateSpheroidTotalArea_eq_log` (Section 4(ii), log form).
* `Papers.arxiv_2210_02858.ellipsoidTotalArea_eq_S2`.
* `Papers.arxiv_2210_02858.ellipsoidTotalArea_eq_S3`.
* `Papers.arxiv_2210_02858.prolateSpheroidTotalArea_eq_hypergeom_caseOne`.
* `Papers.arxiv_2210_02858.prolateSpheroidFormS2_eq_artanh_complex`.
* `Papers.arxiv_2210_02858.prolateSpheroidTotalArea_eq_arctan`.
* `Papers.arxiv_2210_02858.prolateSpheroidTotalArea_eq_arcsin` (Section 4(iv), arcsin form).
* `Papers.arxiv_2210_02858.prolateSpheroidTotalArea_eq_hypergeom_caseTwo`.
* `Papers.arxiv_2210_02858.prolateSpheroidFormS3_eq_artanh_complex`.
* `Papers.arxiv_2210_02858.prolateSpheroidTotalArea_eq_arctan_caseTwo`.
* `Papers.arxiv_2210_02858.sphereTotalArea_eq` (Section 4(vi)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_02858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology Real

/-! ### 1. Hypergeometric Identities  and  -/

section HypergeomIdentities

private lemma ordinaryHypergeometric_symm (a b c z : ℝ) :
    ordinaryHypergeometric a b c z = ordinaryHypergeometric b a c z := by
  unfold ordinaryHypergeometric
  rw [ordinaryHypergeometricSeries_symm]

private lemma ascPochhammer_half_div_three_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) =
        (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (1 / 2 + (n : ℝ)) :=
      ascPochhammer_succ_eval n (1 / 2 : ℝ)
    have h2 : (ascPochhammer ℝ (n + 1)).eval (3 / 2 : ℝ) =
        (ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (3 / 2 + (n : ℝ)) :=
      ascPochhammer_succ_eval n (3 / 2 : ℝ)
    have hne1 : 3 / 2 + (n : ℝ) ≠ 0 := by positivity
    have hne2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hne3 : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [h1, h2, mul_div_mul_comm, ih]
    push_cast
    field_simp [hne1, hne2, hne3]
    ring

private lemma ascPochhammer_three_half_div_five_half (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) / (ascPochhammer ℝ n).eval (5 / 2 : ℝ) =
      3 / (2 * (n : ℝ) + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ascPochhammer ℝ (n + 1)).eval (3 / 2 : ℝ) =
        (ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (3 / 2 + (n : ℝ)) :=
      ascPochhammer_succ_eval n (3 / 2 : ℝ)
    have h2 : (ascPochhammer ℝ (n + 1)).eval (5 / 2 : ℝ) =
        (ascPochhammer ℝ n).eval (5 / 2 : ℝ) * (5 / 2 + (n : ℝ)) :=
      ascPochhammer_succ_eval n (5 / 2 : ℝ)
    have hne1 : 5 / 2 + (n : ℝ) ≠ 0 := by positivity
    have hne2 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have hne3 : 2 * ((n + 1 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
    rw [h1, h2, mul_div_mul_comm, ih]
    push_cast
    field_simp [hne1, hne2, hne3]
    ring

private lemma ascPochhammer_two_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) / (n ! : ℝ) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmul : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) :=
      (div_eq_iff hne).mp ih
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, hmul]
    push_cast
    field_simp [hne, hne1]
    ring

private lemma hasSum_pow_div_two_mul_add_one {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (2 * (n : ℝ) + 1))
      (Real.artanh (Real.sqrt z) / Real.sqrt z) := by
  let x : ℝ := Real.sqrt z
  have hx0 : 0 < x := Real.sqrt_pos.mpr hz0
  have hx1 : x < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hlog := Real.hasSum_log_sub_log_of_abs_lt_one hx_abs
  have hdiv : Real.log (1 + x) - Real.log (1 - x) = 2 * Real.artanh x := by
    rw [Real.artanh_eq_half_log ⟨by linarith, hx1.le⟩,
      ← Real.log_div (by linarith) (by linarith)]
    ring
  rw [hdiv] at hlog
  have hmul := hlog.mul_left ((2 * x)⁻¹)
  have hval : (2 * x)⁻¹ * (2 * Real.artanh x) = Real.artanh x / x := by
    field_simp [hx0.ne']
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hpow : x ^ (2 * n + 1) = x * z ^ n := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hz0.le]
    ring
  rw [hpow]
  field_simp [hx0.ne']

/-- **Prudnikov–Brychkov–Marichev Identity ** (`arXiv:2210.02858v1`, Section 1):
for `0 < z < 1`,
$${}_2F_1\!\left(\frac{1}{2}, 2; \frac{3}{2}; z\right)
  = \frac{1}{2}\left[\frac{1}{1 - z} + \frac{\tanh^{-1}(\sqrt{z})}{\sqrt{z}}\right].$$ -/
theorem ordinaryHypergeometric_half_two_three_half_eq_artanh {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) (2 : ℝ) (3 / 2 : ℝ) z =
      (1 / 2) * (1 / (1 - z) + Real.artanh (Real.sqrt z) / Real.sqrt z) := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hgeom := hasSum_geometric_of_lt_one hz0.le hz1
  rw [← one_div] at hgeom
  have hartanh := hasSum_pow_div_two_mul_add_one hz0 hz1
  have hsum := (hgeom.add hartanh).mul_left (1 / 2 : ℝ)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hterm : ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (2 : ℝ) * ((ascPochhammer ℝ n).eval (3 / 2 : ℝ))⁻¹) • z ^ n =
      ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
        ((ascPochhammer ℝ n).eval (2 : ℝ) / (n ! : ℝ)) * z ^ n := by
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hterm, ascPochhammer_half_div_three_half, ascPochhammer_two_div_factorial]
  have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- **Prudnikov–Brychkov–Marichev Identity ** (`arXiv:2210.02858v1`, Section 1):
for `0 < z < 1`,
$${}_2F_1\!\left(\frac{3}{2}, 2; \frac{5}{2}; z\right)
  = \frac{3}{2z}\left[\frac{1}{1 - z} - \frac{\tanh^{-1}(\sqrt{z})}{\sqrt{z}}\right].$$ -/
theorem ordinaryHypergeometric_three_half_two_five_half_eq_artanh
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ordinaryHypergeometric (3 / 2 : ℝ) (2 : ℝ) (5 / 2 : ℝ) z =
      (3 / (2 * z)) * (1 / (1 - z) - Real.artanh (Real.sqrt z) / Real.sqrt z) := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  have hgeom := hasSum_geometric_of_lt_one hz0.le hz1
  rw [← one_div] at hgeom
  have hgeom_shift : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (1 / (1 - z) - 1) := by
    rw [hasSum_nat_add_iff 1]
    simpa using hgeom
  let f : ℕ → ℝ := fun n ↦ z ^ n / (2 * (n : ℝ) + 1)
  have hartanh : HasSum f (Real.artanh (Real.sqrt z) / Real.sqrt z) :=
    hasSum_pow_div_two_mul_add_one hz0 hz1
  have hartanh_shift : HasSum (fun n : ℕ ↦ f (n + 1))
      (Real.artanh (Real.sqrt z) / Real.sqrt z - 1) := by
    rw [hasSum_nat_add_iff 1]
    simpa [f] using hartanh
  have hsum := (hgeom_shift.sub hartanh_shift).mul_left (3 / (2 * z))
  have hsub_val : (3 / (2 * z)) *
      ((1 / (1 - z) - 1) - (Real.artanh (Real.sqrt z) / Real.sqrt z - 1)) =
      (3 / (2 * z)) * (1 / (1 - z) - Real.artanh (Real.sqrt z) / Real.sqrt z) := by ring
  rw [hsub_val] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hterm : ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) *
      (ascPochhammer ℝ n).eval (2 : ℝ) * ((ascPochhammer ℝ n).eval (5 / 2 : ℝ))⁻¹) • z ^ n =
      ((ascPochhammer ℝ n).eval (3 / 2 : ℝ) / (ascPochhammer ℝ n).eval (5 / 2 : ℝ)) *
        ((ascPochhammer ℝ n).eval (2 : ℝ) / (n ! : ℝ)) * z ^ n := by
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hterm, ascPochhammer_three_half_div_five_half, ascPochhammer_two_div_factorial]
  dsimp [f]
  have hne1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hne2 : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp [hz0.ne', hne1, hne2]
  ring

end HypergeomIdentities

/-! ### 2. Total Curved Surface Areas of Ellipsoid, Spheroids, and Sphere (Section 4) -/

section SpecialAreaFormulas

/-- **Section 4(i)** ( of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0`, the total
curved surface area of the complete ellipsoid `x²/a² + y²/b² + z²/c² = 1` along the `z`-axis is
`2 * ellipsoidAreaFormS1 a b c`. -/
theorem ellipsoidTotalArea_eq_S1 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c) :
    ellipsoidTotalArea a b c =
      (4 * Real.pi * b ^ 2 * c ^ 2 / a ^ 2) *
        Hypergeometric.appellF1 2 (1 / 2) (1 / 2) (3 / 2)
          (1 - b ^ 2 / a ^ 2) (1 - c ^ 2 / a ^ 2) := by
  rw [ellipsoidTotalArea_def, hemiellipsoidAreaZ_eq ha hb hc, ellipsoidAreaFormS1_def]
  ring

/-- **Section 4(ii), Hypergeometric Form** ( of `arXiv:2210.02858v1`):
for `a > c > 0`, the total curved surface area of the oblate spheroid
`(x² + y²)/a² + z²/c² = 1` (`b = a`) is
`4 π c² ₂F₁(2, 1/2; 3/2; 1 - c²/a²)`. -/
theorem oblateSpheroidTotalArea_eq_hypergeom {a c : ℝ} (hca : c < a) (hc : 0 < c) :
    ellipsoidTotalArea a a c =
      4 * Real.pi * c ^ 2 *
        ordinaryHypergeometric (2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (1 - c ^ 2 / a ^ 2) := by
  have ha : 0 < a := lt_trans hc hca
  rw [ellipsoidTotalArea_eq_S1 le_rfl hca.le hc, div_self (sq_pos_of_pos ha).ne', sub_self,
    Hypergeometric.appellF1_zero_left]
  generalize ordinaryHypergeometric (2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (1 - c ^ 2 / a ^ 2) = H
  field_simp [ha.ne']

/-- **Section 4(ii), Inverse Hyperbolic Tangent Form** ( of `arXiv:2210.02858v1`):
for `a > c > 0`, the total curved surface area of the oblate spheroid `(x² + y²)/a² + z²/c² = 1` is
$$2\pi a^2 \left(1 + \frac{c^2 \tanh^{-1}(\sqrt{1 - c^2/a^2})}{a\sqrt{a^2 - c^2}}\right).$$ -/
theorem oblateSpheroidTotalArea_eq_artanh {a c : ℝ} (hca : c < a) (hc : 0 < c) :
    ellipsoidTotalArea a a c =
      2 * Real.pi * a ^ 2 *
        (1 + c ^ 2 * Real.artanh (Real.sqrt (1 - c ^ 2 / a ^ 2)) /
          (a * Real.sqrt (a ^ 2 - c ^ 2))) := by
  have ha : 0 < a := lt_trans hc hca
  have hz0 : 0 < 1 - c ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos ha)]
    nlinarith
  have hz1 : 1 - c ^ 2 / a ^ 2 < 1 := by
    have : 0 < c ^ 2 / a ^ 2 := by positivity
    linarith
  rw [oblateSpheroidTotalArea_eq_hypergeom hca hc, ordinaryHypergeometric_symm,
    ordinaryHypergeometric_half_two_three_half_eq_artanh hz0 hz1]
  have h1z : 1 - (1 - c ^ 2 / a ^ 2) = c ^ 2 / a ^ 2 := by ring
  have hsq_z : Real.sqrt (1 - c ^ 2 / a ^ 2) = Real.sqrt (a ^ 2 - c ^ 2) / a := by
    have hsub : 1 - c ^ 2 / a ^ 2 = (a ^ 2 - c ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le]
  rw [h1z, hsq_z]
  have hsq_ne : Real.sqrt (a ^ 2 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [ha.ne', hc.ne', hsq_ne]
  ring

/-- **Section 4(ii), Logarithmic Form** (`arXiv:2210.02858v1`, line 720): for `a > c > 0`,
the total curved surface area of the oblate spheroid `(x² + y²)/a² + z²/c² = 1` equals
$$2\pi a^2 + \frac{\pi c^2}{\sqrt{1 - c^2/a^2}}
  \ln\left(\frac{1 + \sqrt{1 - c^2/a^2}}{1 - \sqrt{1 - c^2/a^2}}\right).$$ -/
theorem oblateSpheroidTotalArea_eq_log {a c : ℝ} (hca : c < a) (hc : 0 < c) :
    ellipsoidTotalArea a a c =
      2 * Real.pi * a ^ 2 +
        (Real.pi * c ^ 2 / Real.sqrt (1 - c ^ 2 / a ^ 2)) *
          Real.log ((1 + Real.sqrt (1 - c ^ 2 / a ^ 2)) /
            (1 - Real.sqrt (1 - c ^ 2 / a ^ 2))) := by
  have ha : 0 < a := lt_trans hc hca
  have hnonneg : 0 ≤ Real.sqrt (1 - c ^ 2 / a ^ 2) := Real.sqrt_nonneg _
  have hx_mem : Real.sqrt (1 - c ^ 2 / a ^ 2) ∈ Set.Icc (-1) 1 := by
    refine ⟨by linarith, Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩⟩
    have : 0 ≤ c ^ 2 / a ^ 2 := by positivity
    linarith
  have hsq_z : Real.sqrt (1 - c ^ 2 / a ^ 2) = Real.sqrt (a ^ 2 - c ^ 2) / a := by
    have hsub : 1 - c ^ 2 / a ^ 2 = (a ^ 2 - c ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    rw [hsub, Real.sqrt_div (by nlinarith), Real.sqrt_sq ha.le]
  rw [oblateSpheroidTotalArea_eq_artanh hca hc, Real.artanh_eq_half_log hx_mem, hsq_z]
  have hsq_ne : Real.sqrt (a ^ 2 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [ha.ne', hsq_ne]

/-- **Section 4(iii), Case I** ( of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0`
with `a² / b² < 2`, the total curved surface area of the ellipsoid along the `x`-axis is
`2 * ellipsoidAreaFormS2 a b c`. -/
theorem ellipsoidTotalArea_eq_S2 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hcase : a ^ 2 / b ^ 2 < 2) :
    ellipsoidTotalArea a b c = 2 * ellipsoidAreaFormS2 a b c := by
  rw [ellipsoidTotalArea_def, hemiellipsoidAreaZ_eq ha hb hc,
    ellipsoidAreaFormS1_eq_S2 ha hb hc hcase]

/-- **Section 4(iii), Case II** ( of `arXiv:2210.02858v1`): for `a ≥ b ≥ c > 0`
with `2 < a² / b²`, the total curved surface area of the ellipsoid along the `x`-axis is
`2 * ellipsoidAreaFormS3 a b c`. -/
theorem ellipsoidTotalArea_eq_S3 {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 < c)
    (hcase : 2 < a ^ 2 / b ^ 2) :
    ellipsoidTotalArea a b c = 2 * ellipsoidAreaFormS3 a b c := by
  rw [ellipsoidTotalArea_def, hemiellipsoidAreaZ_eq ha hb hc,
    ellipsoidAreaFormS1_eq_S3 ha hb hc hcase]

/-- **Section 4(iv), Case I Hypergeometric Form** ( of `arXiv:2210.02858v1`):
for `a > b > 0` with `a² / b² < 2`, the total curved surface area of the prolate spheroid
`x²/a² + (y² + z²)/b² = 1` (`c = b`) is `4 π a² ₂F₁(2, 1/2; 3/2; 1 - a²/b²)`. -/
theorem prolateSpheroidTotalArea_eq_hypergeom_caseOne {a b : ℝ}
    (hba : b < a) (hb : 0 < b) (hcase : a ^ 2 / b ^ 2 < 2) :
    ellipsoidTotalArea a b b =
      4 * Real.pi * a ^ 2 *
        ordinaryHypergeometric (2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (1 - a ^ 2 / b ^ 2) := by
  rw [ellipsoidTotalArea_eq_S2 hba.le le_rfl hb hcase, ellipsoidAreaFormS2_def,
    div_self (sq_pos_of_pos hb).ne', sub_self, Hypergeometric.appellF1_zero_left]
  generalize ordinaryHypergeometric (2 : ℝ) (1 / 2 : ℝ) (3 / 2 : ℝ) (1 - a ^ 2 / b ^ 2) = H
  field_simp [hb.ne']
  ring

/-- Complex inverse hyperbolic tangent `atanh z = -i arctan(i z)` on `ℂ`. -/
def complexArtanh (z : ℂ) : ℂ :=
  -Complex.I * Complex.arctan (Complex.I * z)

/-- Definitional expansion of `complexArtanh`. -/
theorem complexArtanh_def (z : ℂ) :
    complexArtanh z = -Complex.I * Complex.arctan (Complex.I * z) :=
  rfl

/-- Principal imaginary-axis identity `atanh(i y) = i arctan(y)` for `y : ℝ`. -/
theorem complexArtanh_I_mul_ofReal (y : ℝ) :
    complexArtanh (Complex.I * (y : ℂ)) = Complex.I * (Real.arctan y : ℂ) := by
  rw [complexArtanh_def, ← mul_assoc, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_arctan, Real.arctan_neg, Complex.ofReal_neg]
  ring

/-- **Section 4(iv), Inverse Tangent Form** ( of `arXiv:2210.02858v1`):
for all `a > b > 0` (covering both Cases I and II), the total curved surface area of the prolate
spheroid `x²/a² + (y² + z²)/b² = 1` is
$$2\pi b^2\left(1 + \frac{a^2 \tan^{-1}(\sqrt{(a^2 - b^2)/b^2})}{b\sqrt{a^2 - b^2}}\right).$$ -/
theorem prolateSpheroidTotalArea_eq_arctan {a b : ℝ} (hba : b < a) (hb : 0 < b) :
    ellipsoidTotalArea a b b =
      2 * Real.pi * b ^ 2 *
        (1 + a ^ 2 * Real.arctan (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2)) /
          (b * Real.sqrt (a ^ 2 - b ^ 2))) := by
  have ha : 0 < a := lt_trans hb hba
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  rw [ellipsoidTotalArea_def, hemiellipsoidAreaZ_eq_hemiellipsoidAreaX ha hb hb,
    hemiellipsoidAreaX_def]
  change 2 * graphSurfaceArea (openEllipseDisk b b)
      (fun p : ℝ × ℝ ↦ a * Real.sqrt (1 - (p.1 / b) ^ 2 - (p.2 / b) ^ 2)) = _
  rw [hemiellipsoidGraphArea_eq_single_integral hb hb ha]
  have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1,
      s ^ (-(1 / 2 : ℝ)) * (b ^ 2 * (1 - s) + b ^ 2 * (1 - s) + 2 * a ^ 2 * s) /
        ((b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) *
          (b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ)) =
      2 * ∫ s in Set.Ioo (0 : ℝ) 1,
        s ^ (-(1 / 2 : ℝ)) / (b ^ 2 + (a ^ 2 - b ^ 2) * s) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rcases Set.mem_Ioo.mp hs with ⟨_, hs1⟩
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have hden_pos : 0 < b ^ 2 * (1 - s) + a ^ 2 * s := by positivity
    have hden_eq : b ^ 2 * (1 - s) + a ^ 2 * s = b ^ 2 + (a ^ 2 - b ^ 2) * s := by ring
    have hpow3 : (b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) *
        (b ^ 2 * (1 - s) + a ^ 2 * s) ^ (3 / 2 : ℝ) =
        (b ^ 2 * (1 - s) + a ^ 2 * s) ^ 3 := by
      rw [← Real.rpow_add hden_pos, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hnum : b ^ 2 * (1 - s) + b ^ 2 * (1 - s) + 2 * a ^ 2 * s =
        2 * (b ^ 2 * (1 - s) + a ^ 2 * s) := by ring
    rw [hnum, hpow3, hden_eq]
    field_simp [(by positivity : b ^ 2 + (a ^ 2 - b ^ 2) * s ≠ 0)]
  rw [hcongr]
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (2 * u) (Set.Ioo (0 : ℝ) 1) u := by
    intro u _
    convert ((hasDerivAt_id' u).pow 2).hasDerivWithinAt using 1
    ring
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h := congr_arg Real.sqrt hEq
    rwa [Real.sqrt_sq (Set.mem_Ioo.mp hu₁).1.le, Real.sqrt_sq (Set.mem_Ioo.mp hu₂).1.le] at h
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hu0, by nlinarith⟩
    · rintro ⟨hs0, hs1⟩
      refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩
      rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hg_deriv hg_inj
    (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) / (b ^ 2 + (a ^ 2 - b ^ 2) * s) ^ 2)
  rw [hg_img] at hchg
  have hcongr_u : ∫ u in Set.Ioo (0 : ℝ) 1,
      |2 * u| • (g u ^ (-(1 / 2 : ℝ)) / (b ^ 2 + (a ^ 2 - b ^ 2) * g u) ^ 2) =
      2 * ∫ u in Set.Ioo (0 : ℝ) 1, 1 / (b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := (Set.mem_Ioo.mp hu).1
    have hupow : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le,
        show (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    simp only [smul_eq_mul, g, abs_of_pos (by positivity : 0 < 2 * u), hupow]
    field_simp [hu0.ne']
  rw [hchg, hcongr_u, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  let c₀ : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr hab_diff
  have hc₀_sq : c₀ ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hab_diff.le
  let F : ℝ → ℝ := fun u ↦
    u / (2 * b ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2)) +
      Real.arctan (u * c₀ / b) / (2 * b ^ 3 * c₀)
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / (b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2) ^ 2) u := by
    intro u _
    have hden : b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / (2 * b ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * x ^ 2)))
        ((1 * (2 * b ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2)) -
          u * (2 * b ^ 2 * (0 + (a ^ 2 - b ^ 2) * (2 * u)))) /
          (2 * b ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * u ^ 2)) ^ 2) u := by
      refine (hasDerivAt_id u).div ?_ (by positivity)
      simpa using (((hasDerivAt_id u).pow 2).const_mul (a ^ 2 - b ^ 2) |>.const_add (b ^ 2)
        |>.const_mul (2 * b ^ 2))
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.arctan (x * c₀ / b) / (2 * b ^ 3 * c₀))
        ((1 / (1 + (u * c₀ / b) ^ 2) * (1 * c₀ / b)) / (2 * b ^ 3 * c₀)) u := by
      refine ((Real.hasDerivAt_arctan (u * c₀ / b)).comp u
        (((hasDerivAt_id u).mul_const c₀).div_const b)).div_const (2 * b ^ 3 * c₀)
    convert hd1.add hd2 using 1
    have hsq : (u * c₀ / b) ^ 2 = (a ^ 2 - b ^ 2) * u ^ 2 / b ^ 2 := by
      rw [div_pow, mul_pow, hc₀_sq]
      ring
    rw [hsq]
    field_simp [hb.ne', hc₀.ne', hden]
    ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((Continuous.div continuous_const (by fun_prop) fun u ↦ by positivity).intervalIntegrable 0 1)
  rw [hint_eq]
  dsimp [F]
  have hsq_ratio : Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2) = 1 * c₀ / b := by
    rw [Real.sqrt_div hab_diff.le, Real.sqrt_sq hb.le, one_mul]
  rw [hsq_ratio, show Real.sqrt (a ^ 2 - b ^ 2) = c₀ from rfl]
  simp only [one_pow, mul_one, zero_mul, zero_div, Real.arctan_zero, add_zero, sub_zero]
  have hb2a : b ^ 2 + (a ^ 2 - b ^ 2) = a ^ 2 := by ring
  rw [hb2a]
  field_simp [ha.ne', hb.ne', hc₀.ne']

/-- **Section 4(iv), Complex Inverse Hyperbolic Tangent Form** ( of
`arXiv:2210.02858v1`): for a prolate spheroid with `a > b > 0` and `a² / b² < 2` (Case I,
where `1 - a² / b² = -((a² - b²) / b²) < 0` and `w = i √((a² - b²) / b²)` satisfies
`w² = 1 - a² / b²`),
$$2\hat{S}_2(a, b, b)
  = 2\pi b^2\left(1 + \frac{a^2 \tanh^{-1}(w)}{b^2 w}\right).$$ -/
theorem prolateSpheroidFormS2_eq_artanh_complex {a b : ℝ}
    (hba : b < a) (hb : 0 < b) (hcase : a ^ 2 / b ^ 2 < 2) :
    let w : ℂ := Complex.I * ↑(Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2))
    ((2 * ellipsoidAreaFormS2 a b b : ℝ) : ℂ) =
      2 * ↑Real.pi * (b : ℂ) ^ 2 *
        (1 + (a : ℂ) ^ 2 * complexArtanh w / ((b : ℂ) ^ 2 * w)) := by
  dsimp only
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hS2 : (2 * ellipsoidAreaFormS2 a b b : ℝ) =
      2 * Real.pi * b ^ 2 *
        (1 + a ^ 2 * Real.arctan (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2)) /
          (b * Real.sqrt (a ^ 2 - b ^ 2))) :=
    (ellipsoidTotalArea_eq_S2 hba.le le_rfl hb hcase).symm.trans
      (prolateSpheroidTotalArea_eq_arctan hba hb)
  have hS2C : ((2 * ellipsoidAreaFormS2 a b b : ℝ) : ℂ) =
      2 * ↑Real.pi * (b : ℂ) ^ 2 *
        (1 + (a : ℂ) ^ 2 * ↑(Real.arctan (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2))) /
          ((b : ℂ) * ↑(Real.sqrt (a ^ 2 - b ^ 2)))) := by
    exact_mod_cast hS2
  have hsq_ratio : (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2) : ℂ) =
      ↑(Real.sqrt (a ^ 2 - b ^ 2)) / (b : ℂ) := by
    have h : Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) / b := by
      rw [Real.sqrt_div hab_diff.le, Real.sqrt_sq hb.le]
    exact_mod_cast h
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hsqC : (↑(Real.sqrt (a ^ 2 - b ^ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hab_diff).ne'
  rw [hS2C, complexArtanh_I_mul_ofReal, hsq_ratio]
  field_simp [Complex.I_ne_zero, hbC, hsqC]

/-- **Section 4(iv), Inverse Sine Form** (`arXiv:2210.02858v1`, line 763): for all `a > b > 0`,
the total curved surface area of the prolate spheroid `x²/a² + (y² + z²)/b² = 1` equals
$$2\pi b^2 + \frac{2\pi a b}{\sqrt{1 - b^2/a^2}} \sin^{-1}\!\left(\sqrt{1 - b^2/a^2}\right).$$ -/
theorem prolateSpheroidTotalArea_eq_arcsin {a b : ℝ} (hba : b < a) (hb : 0 < b) :
    ellipsoidTotalArea a b b =
      2 * Real.pi * b ^ 2 +
        (2 * Real.pi * a * b / Real.sqrt (1 - b ^ 2 / a ^ 2)) *
          Real.arcsin (Real.sqrt (1 - b ^ 2 / a ^ 2)) := by
  have ha : 0 < a := lt_trans hb hba
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  rw [prolateSpheroidTotalArea_eq_arctan hba hb, Real.arctan_eq_arcsin]
  have h1x : 1 + (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2)) ^ 2 = a ^ 2 / b ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hb.ne']
    ring
  have hsub : 1 - b ^ 2 / a ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by
    field_simp [ha.ne']
  have harg : Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2) /
      Real.sqrt (1 + (Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2)) ^ 2) =
      Real.sqrt (1 - b ^ 2 / a ^ 2) := by
    rw [h1x, hsub, Real.sqrt_div hab_diff.le, Real.sqrt_sq hb.le,
      Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq hb.le,
      Real.sqrt_div hab_diff.le, Real.sqrt_sq ha.le]
    field_simp [ha.ne', hb.ne']
  have hden : Real.sqrt (1 - b ^ 2 / a ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) / a := by
    rw [hsub, Real.sqrt_div hab_diff.le, Real.sqrt_sq ha.le]
  rw [harg, hden]
  have hsq_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab_diff).ne'
  field_simp [ha.ne', hb.ne', hsq_ne]

/-- **Section 4(v), Case II Hypergeometric Form** ( of `arXiv:2210.02858v1`):
for `a > b > 0` with `2 < a² / b²`, the total curved surface area of the prolate spheroid
`x²/a² + (y² + z²)/b² = 1` (`c = b`) is
$$\frac{\pi^2 a^2 b}{\sqrt{a^2 - b^2}}
  - \frac{4\pi a^2 b^4}{3(a^2 - b^2)^2}
    {}_2F_1\!\left(2, \frac{3}{2}; \frac{5}{2}; \frac{b^2}{b^2 - a^2}\right).$$ -/
theorem prolateSpheroidTotalArea_eq_hypergeom_caseTwo {a b : ℝ}
    (hba : b < a) (hb : 0 < b) (hcase : 2 < a ^ 2 / b ^ 2) :
    ellipsoidTotalArea a b b =
      Real.pi ^ 2 * a ^ 2 * b / Real.sqrt (a ^ 2 - b ^ 2) -
        (4 * Real.pi * a ^ 2 * b ^ 4 / (3 * (a ^ 2 - b ^ 2) ^ 2)) *
          ordinaryHypergeometric (2 : ℝ) (3 / 2 : ℝ) (5 / 2 : ℝ) (b ^ 2 / (b ^ 2 - a ^ 2)) := by
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab_diff).ne'
  rw [ellipsoidTotalArea_eq_S3 hba.le le_rfl hb hcase]
  simp only [ellipsoidAreaFormS3_def, sub_self, zero_div, Hypergeometric.appellF1_zero_right,
    ordinaryHypergeometric_zero, mul_one]
  generalize ordinaryHypergeometric (2 : ℝ) (3 / 2 : ℝ) (5 / 2 : ℝ) (b ^ 2 / (b ^ 2 - a ^ 2)) = H
  field_simp [hb.ne', hab_diff.ne', hsq_ne]
  ring

/-- **Section 4(v), Inverse Tangent Form** ( of `arXiv:2210.02858v1`):
for all `a > b > 0` (including Case II, `2 < a² / b²`), the total curved surface area of the
prolate spheroid `x²/a² + (y² + z²)/b² = 1` equals
$$2\pi b^2\left(1 + \frac{\pi a^2}{2b\sqrt{a^2 - b^2}}
  - \frac{a^2 \tan^{-1}(\sqrt{b^2/(a^2 - b^2)})}{b\sqrt{a^2 - b^2}}\right).$$ -/
theorem prolateSpheroidTotalArea_eq_arctan_caseTwo {a b : ℝ} (hba : b < a) (hb : 0 < b) :
    ellipsoidTotalArea a b b =
      2 * Real.pi * b ^ 2 *
        (1 + Real.pi * a ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2)) -
          a ^ 2 * Real.arctan (Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2))) /
            (b * Real.sqrt (a ^ 2 - b ^ 2))) := by
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hab_diff).ne'
  let x : ℝ := Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2))
  have hx0 : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hxinv : Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2) = x⁻¹ := by
    dsimp [x]
    rw [Real.sqrt_div hab_diff.le, Real.sqrt_sq hb.le, Real.sqrt_div (sq_nonneg b),
      Real.sqrt_sq hb.le, inv_div]
  rw [prolateSpheroidTotalArea_eq_arctan hba hb, hxinv, Real.arctan_inv_of_pos hx0]
  dsimp [x]
  field_simp [hb.ne', hsq_ne]
  ring

/-- **Section 4(v), Complex Inverse Hyperbolic Tangent Form** ( of
`arXiv:2210.02858v1`): for a prolate spheroid with `a > b > 0` and `2 < a² / b²` (Case II,
where `b² / (b² - a²) = -(b² / (a² - b²)) < 0` and `w = i √(b² / (a² - b²))` satisfies
`w² = b² / (b² - a²)`),
$$2\hat{S}_3(a, b, b)
  = \frac{\pi^2 a^2 b}{\sqrt{a^2 - b^2}}
    - \frac{2\pi a^2 b^2}{a^2 - b^2}\left(\frac{b^2 - a^2}{a^2}
      + \frac{\tanh^{-1}(w)}{w}\right).$$ -/
theorem prolateSpheroidFormS3_eq_artanh_complex {a b : ℝ}
    (hba : b < a) (hb : 0 < b) (hcase : 2 < a ^ 2 / b ^ 2) :
    let w : ℂ := Complex.I * ↑(Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2)))
    ((2 * ellipsoidAreaFormS3 a b b : ℝ) : ℂ) =
      ↑Real.pi ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) / ↑(Real.sqrt (a ^ 2 - b ^ 2)) -
        (2 * ↑Real.pi * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) *
          (((b : ℂ) ^ 2 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2 + complexArtanh w / w) := by
  dsimp only
  have ha : 0 < a := lt_trans hb hba
  have hab_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hS3 : (2 * ellipsoidAreaFormS3 a b b : ℝ) =
      2 * Real.pi * b ^ 2 *
        (1 + Real.pi * a ^ 2 / (2 * b * Real.sqrt (a ^ 2 - b ^ 2)) -
          a ^ 2 * Real.arctan (Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2))) /
            (b * Real.sqrt (a ^ 2 - b ^ 2))) :=
    (ellipsoidTotalArea_eq_S3 hba.le le_rfl hb hcase).symm.trans
      (prolateSpheroidTotalArea_eq_arctan_caseTwo hba hb)
  have hS3C : ((2 * ellipsoidAreaFormS3 a b b : ℝ) : ℂ) =
      2 * ↑Real.pi * (b : ℂ) ^ 2 *
        (1 + ↑Real.pi * (a : ℂ) ^ 2 / (2 * (b : ℂ) * ↑(Real.sqrt (a ^ 2 - b ^ 2))) -
          (a : ℂ) ^ 2 * ↑(Real.arctan (Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2)))) /
            ((b : ℂ) * ↑(Real.sqrt (a ^ 2 - b ^ 2)))) := by
    exact_mod_cast hS3
  have hsq_ratio : (Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2)) : ℂ) =
      (b : ℂ) / ↑(Real.sqrt (a ^ 2 - b ^ 2)) := by
    have h : Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2)) = b / Real.sqrt (a ^ 2 - b ^ 2) := by
      rw [Real.sqrt_div (sq_nonneg b), Real.sqrt_sq hb.le]
    exact_mod_cast h
  have hsq_sq : (↑(Real.sqrt (a ^ 2 - b ^ 2)) : ℂ) ^ 2 = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hab_diff.le
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have habC : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hab_diff.ne'
  have hsqC : (↑(Real.sqrt (a ^ 2 - b ^ 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hab_diff).ne'
  rw [hS3C, complexArtanh_I_mul_ofReal, hsq_ratio]
  field_simp [Complex.I_ne_zero, haC, hbC, habC, hsqC]
  ring_nf
  rw [hsq_sq]
  ring

/-- **Section 4(vi), Sphere** (`arXiv:2210.02858v1`, line 791): for `a > 0`, the total curved
surface area of the sphere `x² + y² + z² = a²` (`b = c = a`) is `4 π a²`. -/
theorem sphereTotalArea_eq {a : ℝ} (ha : 0 < a) :
    ellipsoidTotalArea a a a = 4 * Real.pi * a ^ 2 := by
  rw [ellipsoidTotalArea_eq_S1 le_rfl le_rfl ha, div_self (sq_pos_of_pos ha).ne', sub_self,
    Hypergeometric.appellF1_zero_zero]
  field_simp [ha.ne']

end SpecialAreaFormulas

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Intended-domain non-vacuity witness (Case I)**: the scalene triaxial ellipsoid
`(a, b, c) = (5, 4, 3)` and Case I prolate spheroid `(a, b) = (5, 4)` satisfy `a > b > c > 0`
and `a² / b² = 25 / 16 < 2`, so all hypotheses of Theorems 1–6 (Case I) and Section 4(iv) are
jointly inhabited on genuinely non-degenerate objects. -/
theorem witness_caseOne_nondegenerate :
    let a : ℝ := 5
    let b : ℝ := 4
    let c : ℝ := 3
    let w : ℂ := Complex.I * ↑(Real.sqrt ((a ^ 2 - b ^ 2) / b ^ 2))
    b < a ∧ c < b ∧ 0 < c ∧ a ^ 2 / b ^ 2 < 2 ∧
      hemiellipsoidAreaZ a b c = ellipsoidAreaFormS1 a b c ∧
      hemiellipsoidAreaX a b c = ellipsoidAreaFormS2 a b c ∧
      ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS2 a b c ∧
      ((2 * ellipsoidAreaFormS2 a b b : ℝ) : ℂ) =
        2 * ↑Real.pi * (b : ℂ) ^ 2 *
          (1 + (a : ℂ) ^ 2 * complexArtanh w / ((b : ℂ) ^ 2 * w)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hemiellipsoidAreaZ_eq (by norm_num) (by norm_num) (by norm_num),
    hemiellipsoidAreaX_eq_caseOne (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ellipsoidAreaFormS1_eq_S2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prolateSpheroidFormS2_eq_artanh_complex (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Intended-domain non-vacuity witness (Case II)**: the elongated scalene triaxial ellipsoid
`(a, b, c) = (3, 2, 1)` and Case II prolate spheroid `(a, b) = (3, 2)` satisfy `a > b > c > 0`
and `a² / b² = 9 / 4 > 2`, so all hypotheses of Theorems 4–6 (Case II) and Section 4(v) are
jointly inhabited on genuinely non-degenerate objects. -/
theorem witness_caseTwo_nondegenerate :
    let a : ℝ := 3
    let b : ℝ := 2
    let c : ℝ := 1
    let w : ℂ := Complex.I * ↑(Real.sqrt (b ^ 2 / (a ^ 2 - b ^ 2)))
    b < a ∧ c < b ∧ 0 < c ∧ 2 < a ^ 2 / b ^ 2 ∧
      hemiellipsoidAreaZ a b c = ellipsoidAreaFormS1 a b c ∧
      hemiellipsoidAreaX a b c = ellipsoidAreaFormS3 a b c ∧
      ellipsoidAreaFormS1 a b c = ellipsoidAreaFormS3 a b c ∧
      ((2 * ellipsoidAreaFormS3 a b b : ℝ) : ℂ) =
        ↑Real.pi ^ 2 * (a : ℂ) ^ 2 * (b : ℂ) / ↑(Real.sqrt (a ^ 2 - b ^ 2)) -
          (2 * ↑Real.pi * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) *
            (((b : ℂ) ^ 2 - (a : ℂ) ^ 2) / (a : ℂ) ^ 2 + complexArtanh w / w) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hemiellipsoidAreaZ_eq (by norm_num) (by norm_num) (by norm_num),
    hemiellipsoidAreaX_eq_caseTwo (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ellipsoidAreaFormS1_eq_S3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    prolateSpheroidFormS3_eq_artanh_complex (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuityWitnesses

end Papers.arxiv_2210_02858
