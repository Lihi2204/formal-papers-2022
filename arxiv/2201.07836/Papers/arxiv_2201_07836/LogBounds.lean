module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2201_07836.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gauss Theta Recurrence and Certified Dyadic-Atanh Rational Log Brackets

This module formalizes under standard Lean axioms the Gauss theta formal power-series identity and
linear recurrence for the overpartition function $\overline{p}(n)$, certified dyadic-atanh rational
and fixed-point integer brackets for $\log x$ and $\log n$, and outward-rounded second-difference
transfer lemmas used in the finite-range verifications for Gargi Mukherjee, *Log-convexity and the
overpartition function* (`arXiv:2201.07836`).

## Main declarations

- `Papers.arxiv_2201_07836.overpartitionSeries_mul_rescale_neg_one_ramanujanPhi`,
  `Papers.arxiv_2201_07836.overpartitionSeries_int_mul_rescale_neg_one_ramanujanPhi`,
  `Papers.arxiv_2201_07836.overpartitionCount_add_two_mul_sum_eq_zero`,
  `Papers.arxiv_2201_07836.overpartitionCount_eq_neg_two_mul_sum`: Gauss theta reciprocal power
  series identity $\bigl(\sum_{n \ge 0} \overline{p}(n) X^n\bigr) \varphi(-X) = 1$ and the signed
  square recurrence for $\overline{p}(n)$.
- `Papers.arxiv_2201_07836.atanhPoly`, `Papers.arxiv_2201_07836.log_two_bounds`,
  `Papers.arxiv_2201_07836.abs_log_sub_atanhPoly_le`,
  `Papers.arxiv_2201_07836.log_bounds_of_dyadic_bracket`: four-term inverse hyperbolic tangent
  polynomial, ten-digit rational bounds on $\log 2$, truncation bound on
  $\bigl|\frac{m - 1}{m + 1}\bigr| \le \frac{1}{5}$, and dyadic-atanh enclosure for $\log x$.
- `Papers.arxiv_2201_07836.log2Fuel`, `Papers.arxiv_2201_07836.dyadicExp`,
  `Papers.arxiv_2201_07836.atanhIntLo`, `Papers.arxiv_2201_07836.atanhIntHi`,
  `Papers.arxiv_2201_07836.logIntLower`, `Papers.arxiv_2201_07836.logIntUpper`,
  `Papers.arxiv_2201_07836.logInt_bounds`, `Papers.arxiv_2201_07836.logNatLower`,
  `Papers.arxiv_2201_07836.logNatUpper`, `Papers.arxiv_2201_07836.logNat_bounds`: computable
  outward-rounded fixed-point integer and rational brackets (with denominator $10^9$) for $\log x$
  and $\log n$.
- `Papers.arxiv_2201_07836.tripleNum`,
  `Papers.arxiv_2201_07836.fwdDiff_two_div_pos_of_tripleNum`,
  `Papers.arxiv_2201_07836.fwdDiff_two_div_le_of_bounds`,
  `Papers.arxiv_2201_07836.heronSqrt`, `Papers.arxiv_2201_07836.stepCor3Upper`,
  `Papers.arxiv_2201_07836.cor3_upper_of_stepCor3Upper`: exact integer-numerator and Heron
  square-root transfer lemmas converting decidable certificate checks into real second-difference
  inequalities.

## Source correspondence

Source file: `main.tex`:

- Section 1, lines 140–142:
  `overpartitionSeries_mul_rescale_neg_one_ramanujanPhi`,
  `overpartitionSeries_int_mul_rescale_neg_one_ramanujanPhi`,
  `overpartitionCount_add_two_mul_sum_eq_zero`, `overpartitionCount_eq_neg_two_mul_sum`.
- Section 1, lines 192–207: certified rational
  logarithm and second-difference bracket infrastructure supporting the finite-range checks.

## Formalization Notes

None.
-/

@[expose] public section

open scoped PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2201_07836

/-! ### 1. Gauss Theta Power-Series Identity and Overpartition Recurrence -/

/-- Reciprocal formal power series identity
$\bigl(\sum_{n \ge 0} \overline{p}(n) X^n\bigr) \varphi(-X) = 1$ in $R\llbracket X \rrbracket$
over any commutative ring $R$. -/
theorem overpartitionSeries_mul_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R *
        PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set E2 := PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R)
  have hP : PowerSeries.pentagonalSeries R =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) * E2 :=
    (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := R)).symm
  have hphi : PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R) =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 * E2 :=
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod (R := R)
  have hsq : PowerSeries.rescale (-1 : R) (PowerSeries.ramanujanPhi R) * E2 =
      PowerSeries.pentagonalSeries R ^ 2 := by
    rw [hphi, hP]; ring
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  rw [one_mul, mul_assoc, hsq, Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq]

/-- Integer specialization $\bigl(\sum_{n \ge 0} \overline{p}(n) X^n\bigr) \varphi(-X) = 1$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem overpartitionSeries_int_mul_rescale_neg_one_ramanujanPhi :
    Nat.Partition.overpartitionSeries ℤ *
        PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) = 1 :=
  overpartitionSeries_mul_rescale_neg_one_ramanujanPhi ℤ

private lemma neg_one_pow_sq_int (k : ℕ) : (-1 : ℤ) ^ (k ^ 2) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [(show Even ((m + m) ^ 2) from ⟨2 * m ^ 2, by ring⟩).neg_one_pow,
      (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow]
  · rw [(show Odd ((2 * m + 1) ^ 2) from ⟨2 * m ^ 2 + 2 * m, by ring⟩).neg_one_pow,
      (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow]

/-- Homogeneous Gauss theta recurrence for the overpartition function: for every $n \ge 1$,
$\overline{p}(n) + 2 \sum_{k = 1}^{\lfloor \sqrt{n} \rfloor} (-1)^k \overline{p}(n - k^2) = 0$. -/
theorem overpartitionCount_add_two_mul_sum_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (Nat.Partition.overpartitionCount n : ℤ) +
      2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ k * (Nat.Partition.overpartitionCount (n - k ^ 2) : ℤ) = 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n)
    overpartitionSeries_int_mul_rescale_neg_one_ramanujanPhi
  rw [PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect] at hcoeff
  have hsimp_range :
      (∑ b ∈ Finset.range (n + 1),
          (Nat.Partition.overpartitionSeries ℤ).coeff (n + 1 - 1 - b) *
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)).coeff
              (n - (n + 1 - 1 - b))) =
        (Nat.Partition.overpartitionCount n : ℤ) +
          ∑ b ∈ Finset.Icc 1 n,
            (Nat.Partition.overpartitionCount (n - b) : ℤ) *
              ((-1 : ℤ) ^ b * if Nat.sqrt b ^ 2 = b then 2 else 0) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    · simp [PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_le : b ≤ n := (Finset.mem_Icc.mp hb).2
      have hb_ne : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
      have hidx : n - (n - b) = b := by omega
      rw [Nat.add_sub_cancel, hidx, Nat.Partition.coeff_overpartitionSeries,
        PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi, ite_eq_right hb_ne]
  rw [hsimp_range] at hcoeff
  have hsq_sum :
      (∑ b ∈ Finset.Icc 1 n,
          (Nat.Partition.overpartitionCount (n - b) : ℤ) *
            ((-1 : ℤ) ^ b * if Nat.sqrt b ^ 2 = b then 2 else 0)) =
        2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n),
          (-1 : ℤ) ^ k * (Nat.Partition.overpartitionCount (n - k ^ 2) : ℤ) := by
    rw [Finset.mul_sum]
    have hsub : (Finset.Icc 1 (Nat.sqrt n)).image (fun k ↦ k ^ 2) ⊆ Finset.Icc 1 n := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨by nlinarith [hk.1], by rw [sq]; exact Nat.le_sqrt.mp hk.2⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Nat.pow_left_injective (by decide : 2 ≠ 0) h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsqk : Nat.sqrt (k ^ 2) ^ 2 = k ^ 2 := by
        rw [show k ^ 2 = k * k from sq k, Nat.sqrt_eq, ← sq]
      rw [ite_eq_left hsqk, neg_one_pow_sq_int]; ring
    · intro b hb hnot
      have hnsq : Nat.sqrt b ^ 2 ≠ b := by
        intro hsq; apply hnot
        refine Finset.mem_image.mpr ⟨Nat.sqrt b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsq⟩
        · have hb1 := (Finset.mem_Icc.mp hb).1
          by_contra h0
          have hs0 : Nat.sqrt b = 0 := by omega
          rw [hs0] at hsq; omega
        · exact Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hb).2
      rw [ite_eq_right hnsq, mul_zero, mul_zero]
  rw [hsq_sum] at hcoeff
  exact hcoeff

/-- Explicit recurrence formula
$\overline{p}(n) = -2 \sum_{k = 1}^{\lfloor \sqrt{n} \rfloor} (-1)^k \overline{p}(n - k^2)$
for every $n \ge 1$. -/
theorem overpartitionCount_eq_neg_two_mul_sum {n : ℕ} (hn : 1 ≤ n) :
    (Nat.Partition.overpartitionCount n : ℤ) =
      -2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n),
        (-1 : ℤ) ^ k * (Nat.Partition.overpartitionCount (n - k ^ 2) : ℤ) := by
  linarith [overpartitionCount_add_two_mul_sum_eq_zero hn]

/-! ### 2. Certified Dyadic-Atanh Rational Brackets for `Real.log` -/

/-- Four-term inverse hyperbolic tangent polynomial
$P(y) = 2\bigl(y + \frac{y^3}{3} + \frac{y^5}{5} + \frac{y^7}{7}\bigr)$ approximating
$\log\bigl(\frac{1 + y}{1 - y}\bigr)$ around $y = 0$. -/
def atanhPoly {R : Type*} [DivisionRing R] (y : R) : R :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)

/-- Definitional equation for `atanhPoly`. -/
theorem atanhPoly_def {R : Type*} [DivisionRing R] (y : R) :
    atanhPoly y = 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) := rfl

/-- Evaluation of `atanhPoly` at $0$. -/
@[simp, grind =]
theorem atanhPoly_zero {R : Type*} [DivisionRing R] : atanhPoly (0 : R) = 0 := by
  simp [atanhPoly_def]

/-- Odd symmetry of `atanhPoly` over a field. -/
@[simp, grind =]
theorem atanhPoly_neg {K : Type*} [Field K] (y : K) : atanhPoly (-y) = -atanhPoly y := by
  rw [atanhPoly_def, atanhPoly_def]; ring

private lemma atanhPoly_mono : Monotone (atanhPoly : ℝ → ℝ) := fun a b hab ↦ by
  have h3 : a ^ 3 ≤ b ^ 3 := (Odd.strictMono_pow ⟨1, rfl⟩).monotone hab
  have h5 : a ^ 5 ≤ b ^ 5 := (Odd.strictMono_pow ⟨2, rfl⟩).monotone hab
  have h7 : a ^ 7 ≤ b ^ 7 := (Odd.strictMono_pow ⟨3, rfl⟩).monotone hab
  rw [atanhPoly_def, atanhPoly_def]; linarith

/-- Certified ten-digit rational bracket
$0.6931471805 < \log 2 < 0.6931471806$. -/
theorem log_two_bounds :
    (6931471805 : ℝ) / 10 ^ 10 < Real.log 2 ∧ Real.log 2 < (6931471806 : ℝ) / 10 ^ 10 := by
  have hdiv : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  have hlo := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) 11
  have hhi := Real.log_div_le_sum_range_add (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1) 11
  rw [hdiv] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith

private lemma half_log_div_sub_sum_four_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 5) :
    0 ≤ 1 / 2 * Real.log ((1 + z) / (1 - z)) - atanhPoly z / 2 ∧
      1 / 2 * Real.log ((1 + z) / (1 - z)) - atanhPoly z / 2 ≤ 1 / 16000000 := by
  have hsum_eq : ∀ t : ℝ,
      (∑ i ∈ Finset.range 4, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) = atanhPoly t / 2 := by
    intro t; simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanhPoly_def]; ring
  have hnonneg : 0 ≤ 1 / 2 * Real.log ((1 + z) / (1 - z)) - atanhPoly z / 2 := by
    have h := Real.sum_range_le_log_div hz0 (by linarith : z < 1) 4
    rw [hsum_eq] at h; linarith
  refine ⟨hnonneg, ?_⟩
  let F : ℝ → ℝ := fun t ↦
    1 / 2 * Real.log ((1 + t) / (1 - t)) -
      ∑ i ∈ Finset.range 4, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  let G : ℝ → ℝ := fun t ↦ (25 / 216 : ℝ) * t ^ 9 - F t
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt G ((25 / 24 : ℝ) * t ^ 8 - (t ^ 2) ^ 4 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2, hz1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (25 / 216 : ℝ) * s ^ 9) ((25 / 24 : ℝ) * t ^ 8) t := by
      convert (hasDerivAt_pow 9 t).const_mul (25 / 216 : ℝ) using 1; ring
    exact hd1.sub (Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 4 ht1 ht2)
  have hG_mono : MonotoneOn G (Set.Icc 0 z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_deriv t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have htsq : t ^ 2 ≤ 1 / 25 := by nlinarith [ht.2, hz1]
    have hden : 24 / 25 ≤ 1 - t ^ 2 := by linarith
    have ht8 : 0 ≤ t ^ 8 := by positivity
    have hdiv_le : (t ^ 2) ^ 4 / (1 - t ^ 2) ≤ (25 / 24 : ℝ) * t ^ 8 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - t ^ 2)]
      have hpow : (t ^ 2) ^ 4 = t ^ 8 := by ring
      rw [hpow]; nlinarith
    linarith
  have hG0 : G 0 ≤ G z := hG_mono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hG0_val : G 0 = 0 := by simp [G, F, hsum_eq]
  have hz9 : z ^ 9 ≤ (1 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ hz0 hz1 9
  have hFz : 1 / 2 * Real.log ((1 + z) / (1 - z)) - atanhPoly z / 2 ≤ (25 / 216 : ℝ) * z ^ 9 := by
    have hGz : G z = (25 / 216 : ℝ) * z ^ 9 -
        (1 / 2 * Real.log ((1 + z) / (1 - z)) - atanhPoly z / 2) := by
      simp only [G, F, hsum_eq]
    linarith
  linarith

/-- Four-term inverse hyperbolic tangent truncation error bound: for every $m > 0$ with
$\bigl|\frac{m - 1}{m + 1}\bigr| \le \frac{1}{5}$,
$\bigl|\log m - P\bigl(\frac{m - 1}{m + 1}\bigr)\bigr| \le \frac{1}{8\,000\,000}$. -/
theorem abs_log_sub_atanhPoly_le {m : ℝ} (hm : 0 < m)
    (hy : |(m - 1) / (m + 1)| ≤ 1 / 5) :
    |Real.log m - atanhPoly ((m - 1) / (m + 1))| ≤ 1 / 8000000 := by
  set y := (m - 1) / (m + 1)
  have hm1 : 0 < m + 1 := by linarith
  have hratio : (1 + y) / (1 - y) = m := by
    have h1 : 1 + y = 2 * m / (m + 1) := by
      rw [show y = (m - 1) / (m + 1) from rfl]; field_simp; ring
    have h2 : 1 - y = 2 / (m + 1) := by
      rw [show y = (m - 1) / (m + 1) from rfl]; field_simp; ring
    rw [h1, h2]; field_simp [hm1.ne']
  rw [← hratio]
  rcases le_or_gt 0 y with hy0 | hy_neg
  · have hy1 : y ≤ 1 / 5 := (le_abs_self y).trans hy
    obtain ⟨h1, h2⟩ := half_log_div_sub_sum_four_bounds hy0 hy1
    rw [abs_le]; constructor <;> linarith
  · set z := -y
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 / 5 := by have habs : |y| = z := abs_of_neg hy_neg; linarith
    obtain ⟨h1, h2⟩ := half_log_div_sub_sum_four_bounds hz0 hz1
    have hy_eq : y = -z := by ring
    have hlog_neg : Real.log ((1 + y) / (1 - y)) = -Real.log ((1 + z) / (1 - z)) := by
      have hinv : (1 + y) / (1 - y) = ((1 + z) / (1 - z))⁻¹ := by
        rw [hy_eq]; field_simp [show 1 + z ≠ 0 by linarith, show 1 - z ≠ 0 by linarith]; ring
      rw [hinv, Real.log_inv]
    have hpoly_neg : atanhPoly y = -atanhPoly z := by rw [hy_eq, atanhPoly_neg]
    rw [hlog_neg, hpoly_neg, abs_le]; constructor <;> linarith

/-- Dyadic-atanh rational bracket theorem for $\log x$: if $\frac{2}{3} \le m_{\mathrm{lo}}$,
$m_{\mathrm{hi}} \le \frac{3}{2}$, and $m_{\mathrm{lo}} 2^e \le x \le m_{\mathrm{hi}} 2^e$, then
$\log x$ is enclosed within explicit rational combinations of $e$ and `atanhPoly`. -/
theorem log_bounds_of_dyadic_bracket {x : ℝ} (e : ℕ) {m_lo m_hi : ℚ}
    (hlo : (2 : ℚ) / 3 ≤ m_lo) (hhi : m_hi ≤ 3 / 2)
    (hx_lo : (m_lo : ℝ) * 2 ^ e ≤ x) (hx_hi : x ≤ (m_hi : ℝ) * 2 ^ e) :
    (e : ℝ) * (6931471805 / 10 ^ 10) +
        atanhPoly (((m_lo : ℝ) - 1) / ((m_lo : ℝ) + 1)) - 1 / 8000000 ≤ Real.log x ∧
      Real.log x ≤ (e : ℝ) * (6931471806 / 10 ^ 10) +
        atanhPoly (((m_hi : ℝ) - 1) / ((m_hi : ℝ) + 1)) + 1 / 8000000 := by
  have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hmlo_cast : (2 : ℝ) / 3 ≤ (m_lo : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hlo
  have hmhi_cast : (m_hi : ℝ) ≤ 3 / 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hhi
  have hmlo_le_mhi : (m_lo : ℝ) ≤ (m_hi : ℝ) :=
    le_of_mul_le_mul_right (hx_lo.trans hx_hi) h2e
  have hmlo_pos : (0 : ℝ) < (m_lo : ℝ) := by linarith
  have hmhi_pos : (0 : ℝ) < (m_hi : ℝ) := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hmlo_pos h2e) hx_lo
  have hy_bound : ∀ m : ℝ, 2 / 3 ≤ m → m ≤ 3 / 2 → |(m - 1) / (m + 1)| ≤ 1 / 5 := by
    intro m hm1 hm2; rw [abs_le]
    have hm_den : 0 < m + 1 := by linarith
    exact ⟨(le_div_iff₀ hm_den).mpr (by linarith), (div_le_iff₀ hm_den).mpr (by linarith)⟩
  have h_err_lo := (abs_le.mp (abs_log_sub_atanhPoly_le hmlo_pos
    (hy_bound (m_lo : ℝ) hmlo_cast (hmlo_le_mhi.trans hmhi_cast)))).1
  have h_err_hi := (abs_le.mp (abs_log_sub_atanhPoly_le hmhi_pos
    (hy_bound (m_hi : ℝ) (hmlo_cast.trans hmlo_le_mhi) hmhi_cast))).2
  have hlog_lo : Real.log (m_lo : ℝ) + (e : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (mul_pos hmlo_pos h2e) hx_lo
    rwa [Real.log_mul hmlo_pos.ne' h2e.ne', Real.log_pow] at h
  have hlog_hi : Real.log x ≤ Real.log (m_hi : ℝ) + (e : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hx_pos hx_hi
    rwa [Real.log_mul hmhi_pos.ne' h2e.ne', Real.log_pow] at h
  have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have h2_lo : (e : ℝ) * (6931471805 / 10 ^ 10) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1.le he_nonneg
  have h2_hi : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (6931471806 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left log_two_bounds.2.le he_nonneg
  constructor <;> linarith

/-! #### Fixed-Point Integer Brackets Rounded Outward to Denominator $10^9$ -/

/-- Fuel-bounded binary logarithm computing $\lfloor \log_2 x \rfloor$ for $1 \le x < 2^{s + 1}$. -/
def log2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, x =>
    match Nat.blt x 2 with
    | true => 0
    | false => Nat.add (log2Fuel s (Nat.div x 2)) 1

private lemma log2Fuel_spec :
    ∀ (s : ℕ) {x : ℕ}, 1 ≤ x → x < 2 ^ (s + 1) →
      2 ^ log2Fuel s x ≤ x ∧ x < 2 ^ (log2Fuel s x + 1)
  | 0, x, hx1, hx2 => by
    simp only [log2Fuel, zero_add, pow_one, pow_zero] at hx2 ⊢; omega
  | s + 1, x, hx1, hx2 => by
    rw [log2Fuel]
    cases hblt : Nat.blt x 2
    · have hx2_ge : 2 ≤ x := by
        by_contra hlt
        have ht : Nat.blt x 2 = true := Nat.blt_eq.mpr (by omega)
        exact Bool.false_ne_true (hblt.symm.trans ht)
      dsimp only
      have hx_div1 : 1 ≤ Nat.div x 2 := by change 1 ≤ x / 2; omega
      have hx_div2 : Nat.div x 2 < 2 ^ (s + 1) := by
        change x / 2 < 2 ^ (s + 1)
        have hpow : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
        omega
      obtain ⟨h1, h2⟩ := log2Fuel_spec s hx_div1 hx_div2
      have hadd : Nat.add (log2Fuel s (Nat.div x 2)) 1 = log2Fuel s (Nat.div x 2) + 1 := rfl
      have hdiv_eq : Nat.div x 2 = x / 2 := rfl
      rw [hadd]; rw [hdiv_eq] at h1 h2 ⊢
      refine ⟨?_, ?_⟩
      · calc 2 ^ (log2Fuel s (x / 2) + 1) = 2 * 2 ^ log2Fuel s (x / 2) := by ring
          _ ≤ 2 * (x / 2) := by omega
          _ ≤ x := by omega
      · calc x ≤ 2 * (x / 2) + 1 := by omega
          _ < 2 * 2 ^ (log2Fuel s (x / 2) + 1) := by omega
          _ = 2 ^ (log2Fuel s (x / 2) + 1 + 1) := by ring
    · have hxlt : x < 2 := Nat.blt_eq.mp hblt
      dsimp only; simp only [pow_zero, zero_add, pow_one]; omega

/-- Dyadic exponent $e$ normalizing $x / 2^e$ into $[\frac{2}{3}, \frac{3}{2}]$ for
$1 \le x < 2^{68}$. -/
def dyadicExp (x : ℕ) : ℕ :=
  let l := log2Fuel 67 x
  match Nat.ble (Nat.mul 4 (Nat.pow 2 l)) (Nat.mul 3 x) with
  | true => Nat.add l 1
  | false => l

private lemma dyadicExp_spec {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 2 ^ 68) :
    (2 : ℚ) / 3 ≤ (x : ℚ) / 2 ^ dyadicExp x ∧ (x : ℚ) / 2 ^ dyadicExp x ≤ 3 / 2 := by
  obtain ⟨hl1, hl2⟩ := log2Fuel_spec 67 hx1 hx2
  set l := log2Fuel 67 x
  have h2l_pos : (0 : ℚ) < (2 : ℚ) ^ l := by positivity
  rw [dyadicExp]
  cases hcmp : Nat.ble (Nat.mul 4 (Nat.pow 2 l)) (Nat.mul 3 x)
  · have hgt : 3 * x < 4 * 2 ^ l := by
      by_contra hge
      have ht : Nat.ble (4 * 2 ^ l) (3 * x) = true := Nat.ble_eq.mpr (by omega)
      exact Bool.false_ne_true (hcmp.symm.trans ht)
    have hcmp_q : 3 * (x : ℚ) < (4 : ℚ) * 2 ^ l := by exact_mod_cast hgt
    have hl1_q : (2 : ℚ) ^ l ≤ (x : ℚ) := by exact_mod_cast hl1
    exact ⟨(le_div_iff₀ h2l_pos).mpr (by linarith), (div_le_iff₀ h2l_pos).mpr (by linarith)⟩
  · have hle : 4 * 2 ^ l ≤ 3 * x := Nat.ble_eq.mp hcmp
    have hadd : Nat.add l 1 = l + 1 := rfl
    rw [hadd]
    have h2l1_pos : (0 : ℚ) < (2 : ℚ) ^ (l + 1) := by positivity
    have hcmp_q : (4 : ℚ) * 2 ^ l ≤ 3 * (x : ℚ) := by exact_mod_cast hle
    have hl2_q : (x : ℚ) < (2 : ℚ) ^ (l + 1) := by exact_mod_cast hl2
    have hpow : (2 : ℚ) ^ (l + 1) = 2 * (2 : ℚ) ^ l := by ring
    exact ⟨(le_div_iff₀ h2l1_pos).mpr (by linarith), (div_le_iff₀ h2l1_pos).mpr (by linarith)⟩

private lemma int_ediv_scale_bounds (A B S : ℤ) (hB : 0 < B) (hS : 0 < S) :
    ((A / B : ℤ) : ℝ) / (S : ℝ) ≤ (A : ℝ) / ((B : ℝ) * (S : ℝ)) ∧
      (A : ℝ) / ((B : ℝ) * (S : ℝ)) ≤ ((A / B + 1 : ℤ) : ℝ) / (S : ℝ) := by
  have hBS : (0 : ℝ) < (B : ℝ) * (S : ℝ) := mul_pos (Int.cast_pos.mpr hB) (Int.cast_pos.mpr hS)
  have hS' : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hdiv := Int.mul_ediv_add_emod A B
  have hmod0 := Int.emod_nonneg A hB.ne'
  have hmod1 := Int.emod_lt_of_pos A hB
  have hlo : B * (A / B) ≤ A := by linarith
  have hhi : A ≤ B * (A / B + 1) := by linarith
  constructor
  · rw [div_le_div_iff₀ hS' hBS]
    have hcast : ((B * (A / B) : ℤ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hlo
    push_cast at hcast ⊢; nlinarith
  · rw [div_le_div_iff₀ hBS hS']
    have hcast : (A : ℝ) ≤ ((B * (A / B + 1) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast at hcast ⊢; nlinarith

/-- Fixed-point downward-rounded integer approximation (scaled by $10^9$) to
`atanhPoly (u / 10 ^ 9)`. -/
def atanhIntLo (u : ℤ) : ℤ :=
  let s : ℤ := 10 ^ 9
  2 * u + 2 * u ^ 3 / (3 * s ^ 2) + 2 * u ^ 5 / (5 * s ^ 4) + 2 * u ^ 7 / (7 * s ^ 6)

/-- Fixed-point upward-rounded integer approximation (scaled by $10^9$) to
`atanhPoly (u / 10 ^ 9)`. -/
def atanhIntHi (u : ℤ) : ℤ :=
  let s : ℤ := 10 ^ 9
  2 * u + (2 * u ^ 3 / (3 * s ^ 2) + 1) + (2 * u ^ 5 / (5 * s ^ 4) + 1) +
    (2 * u ^ 7 / (7 * s ^ 6) + 1)

private lemma atanhInt_bounds (u : ℤ) :
    (atanhIntLo u : ℝ) / 10 ^ 9 ≤ atanhPoly ((u : ℝ) / 10 ^ 9) ∧
      atanhPoly ((u : ℝ) / 10 ^ 9) ≤ (atanhIntHi u : ℝ) / 10 ^ 9 := by
  let s : ℤ := 10 ^ 9
  have hs : 0 < s := by decide
  have h3 := int_ediv_scale_bounds (2 * u ^ 3) (3 * s ^ 2) s (by positivity) hs
  have h5 := int_ediv_scale_bounds (2 * u ^ 5) (5 * s ^ 4) s (by positivity) hs
  have h7 := int_ediv_scale_bounds (2 * u ^ 7) (7 * s ^ 6) s (by positivity) hs
  have hpoly : atanhPoly ((u : ℝ) / 10 ^ 9) =
      (2 * (u : ℝ)) / (s : ℝ) +
        ((2 * u ^ 3 : ℤ) : ℝ) / (((3 * s ^ 2 : ℤ) : ℝ) * (s : ℝ)) +
        ((2 * u ^ 5 : ℤ) : ℝ) / (((5 * s ^ 4 : ℤ) : ℝ) * (s : ℝ)) +
        ((2 * u ^ 7 : ℤ) : ℝ) / (((7 * s ^ 6 : ℤ) : ℝ) * (s : ℝ)) := by
    rw [atanhPoly_def]
    have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
    push_cast; rw [hs_val]; ring
  have hlo_eq : (atanhIntLo u : ℝ) / 10 ^ 9 =
      (2 * (u : ℝ)) / (s : ℝ) +
        ((2 * u ^ 3 / (3 * s ^ 2) : ℤ) : ℝ) / (s : ℝ) +
        ((2 * u ^ 5 / (5 * s ^ 4) : ℤ) : ℝ) / (s : ℝ) +
        ((2 * u ^ 7 / (7 * s ^ 6) : ℤ) : ℝ) / (s : ℝ) := by
    change (((2 * u + 2 * u ^ 3 / (3 * s ^ 2) + 2 * u ^ 5 / (5 * s ^ 4) +
      2 * u ^ 7 / (7 * s ^ 6) : ℤ) : ℝ) / 10 ^ 9) = _
    have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
    rw [← hs_val]; push_cast; ring
  have hhi_eq : (atanhIntHi u : ℝ) / 10 ^ 9 =
      (2 * (u : ℝ)) / (s : ℝ) +
        ((2 * u ^ 3 / (3 * s ^ 2) + 1 : ℤ) : ℝ) / (s : ℝ) +
        ((2 * u ^ 5 / (5 * s ^ 4) + 1 : ℤ) : ℝ) / (s : ℝ) +
        ((2 * u ^ 7 / (7 * s ^ 6) + 1 : ℤ) : ℝ) / (s : ℝ) := by
    change (((2 * u + (2 * u ^ 3 / (3 * s ^ 2) + 1) + (2 * u ^ 5 / (5 * s ^ 4) + 1) +
      (2 * u ^ 7 / (7 * s ^ 6) + 1) : ℤ) : ℝ) / 10 ^ 9) = _
    have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
    rw [← hs_val]; push_cast; ring
  rw [hpoly, hlo_eq, hhi_eq]
  exact ⟨by linarith [h3.1, h5.1, h7.1], by linarith [h3.2, h5.2, h7.2]⟩

/-- Outward-rounded fixed-point integer lower bound (scaled by $10^9$) for $\log x$. -/
def logIntLower (x : ℕ) : ℤ :=
  let e := dyadicExp x
  let twoE : ℤ := (2 : ℤ) ^ e
  let s : ℤ := 10 ^ 9
  let ylo : ℤ := ((x : ℤ) - twoE) * s / ((x : ℤ) + twoE)
  ((e : ℤ) * 6931471805) / 10 + atanhIntLo ylo - 125

/-- Outward-rounded fixed-point integer upper bound (scaled by $10^9$) for $\log x$. -/
def logIntUpper (x : ℕ) : ℤ :=
  let e := dyadicExp x
  let twoE : ℤ := (2 : ℤ) ^ e
  let s : ℤ := 10 ^ 9
  let yhi : ℤ := ((x : ℤ) - twoE) * s / ((x : ℤ) + twoE) + 1
  ((e : ℤ) * 6931471806) / 10 + 1 + atanhIntHi yhi + 125

/-- Soundness of the fixed-point integer brackets `logIntLower` and `logIntUpper` for
$1 \le x < 2^{68}$. -/
theorem logInt_bounds {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 2 ^ 68) :
    (logIntLower x : ℝ) / 10 ^ 9 ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (logIntUpper x : ℝ) / 10 ^ 9 := by
  set e := dyadicExp x
  set m : ℚ := (x : ℚ) / 2 ^ e
  obtain ⟨hmlo, hmhi⟩ := dyadicExp_spec hx1 hx2
  have hm_eq : (m : ℝ) * 2 ^ e = (x : ℝ) := by
    have h2e : (2 : ℝ) ^ e ≠ 0 := by positivity
    push_cast [m]; exact div_mul_cancel₀ (x : ℝ) h2e
  obtain ⟨hbr_lo, hbr_hi⟩ := log_bounds_of_dyadic_bracket e hmlo hmhi hm_eq.le hm_eq.ge
  have hy_eq : ((m : ℝ) - 1) / ((m : ℝ) + 1) =
      ((x : ℝ) - (2 : ℝ) ^ e) / ((x : ℝ) + (2 : ℝ) ^ e) := by
    have h2e : (2 : ℝ) ^ e ≠ 0 := by positivity
    have hden : (x : ℝ) + (2 : ℝ) ^ e ≠ 0 := by positivity
    push_cast [m]; field_simp
  rw [hy_eq] at hbr_lo hbr_hi
  let s : ℤ := 10 ^ 9
  have hs : 0 < s := by decide
  let twoE : ℤ := (2 : ℤ) ^ e
  have hB : 0 < (x : ℤ) + twoE := by positivity
  have hy_div := int_ediv_scale_bounds (((x : ℤ) - twoE) * s) ((x : ℤ) + twoE) s hB hs
  have hy_simp : ((((x : ℤ) - twoE) * s : ℤ) : ℝ) / ((((x : ℤ) + twoE : ℤ) : ℝ) * (s : ℝ)) =
      ((x : ℝ) - (2 : ℝ) ^ e) / ((x : ℝ) + (2 : ℝ) ^ e) := by
    have hs_ne : (s : ℝ) ≠ 0 := by norm_num [s]
    push_cast [twoE]; exact mul_div_mul_right _ _ hs_ne
  rw [hy_simp] at hy_div
  have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
  rw [hs_val] at hy_div
  let ylo : ℤ := ((x : ℤ) - twoE) * s / ((x : ℤ) + twoE)
  have hpoly_lo : (atanhIntLo ylo : ℝ) / 10 ^ 9 ≤
      atanhPoly (((x : ℝ) - (2 : ℝ) ^ e) / ((x : ℝ) + (2 : ℝ) ^ e)) :=
    (atanhInt_bounds ylo).1.trans (atanhPoly_mono hy_div.1)
  have hpoly_hi : atanhPoly (((x : ℝ) - (2 : ℝ) ^ e) / ((x : ℝ) + (2 : ℝ) ^ e)) ≤
      (atanhIntHi (ylo + 1) : ℝ) / 10 ^ 9 :=
    (atanhPoly_mono hy_div.2).trans (atanhInt_bounds (ylo + 1)).2
  have he_div_lo := (int_ediv_scale_bounds ((e : ℤ) * 6931471805) 10 s (by decide) hs).1
  have he_div_hi := (int_ediv_scale_bounds ((e : ℤ) * 6931471806) 10 s (by decide) hs).2
  rw [hs_val] at he_div_lo he_div_hi
  have he_rhs_lo : (((e : ℤ) * 6931471805 : ℤ) : ℝ) / ((10 : ℤ) * (10 : ℝ) ^ 9) =
      (e : ℝ) * (6931471805 / 10 ^ 10) := by push_cast; ring
  have he_rhs_hi : (((e : ℤ) * 6931471806 : ℤ) : ℝ) / ((10 : ℤ) * (10 : ℝ) ^ 9) =
      (e : ℝ) * (6931471806 / 10 ^ 10) := by push_cast; ring
  rw [he_rhs_lo] at he_div_lo; rw [he_rhs_hi] at he_div_hi
  have herr : (125 : ℝ) / 10 ^ 9 = 1 / 8000000 := by norm_num
  have hlo_expand : (logIntLower x : ℝ) / 10 ^ 9 =
      (((e : ℤ) * 6931471805 / 10 : ℤ) : ℝ) / 10 ^ 9 +
        (atanhIntLo ylo : ℝ) / 10 ^ 9 - (125 : ℝ) / 10 ^ 9 := by
    change ((((e : ℤ) * 6931471805 / 10 + atanhIntLo ylo - 125 : ℤ) : ℝ) / 10 ^ 9) = _
    push_cast; ring
  have hhi_expand : (logIntUpper x : ℝ) / 10 ^ 9 =
      (((e : ℤ) * 6931471806 / 10 + 1 : ℤ) : ℝ) / 10 ^ 9 +
        (atanhIntHi (ylo + 1) : ℝ) / 10 ^ 9 + (125 : ℝ) / 10 ^ 9 := by
    change ((((e : ℤ) * 6931471806 / 10 + 1 + atanhIntHi (ylo + 1) + 125 : ℤ) : ℝ) / 10 ^ 9) = _
    push_cast; ring
  rw [hlo_expand, hhi_expand, herr]
  exact ⟨by linarith [hbr_lo, hpoly_lo, he_div_lo], by linarith [hbr_hi, hpoly_hi, he_div_hi]⟩

/-- Certified rational lower bound (with denominator $10^9$) for $\log n$. -/
def logNatLower (n : ℕ) : ℚ := (logIntLower n : ℚ) / 10 ^ 9

/-- Definitional equation for `logNatLower`. -/
theorem logNatLower_def (n : ℕ) : logNatLower n = (logIntLower n : ℚ) / 10 ^ 9 := rfl

/-- Certified rational upper bound (with denominator $10^9$) for $\log n$. -/
def logNatUpper (n : ℕ) : ℚ := (logIntUpper n : ℚ) / 10 ^ 9

/-- Definitional equation for `logNatUpper`. -/
theorem logNatUpper_def (n : ℕ) : logNatUpper n = (logIntUpper n : ℚ) / 10 ^ 9 := rfl

/-- Soundness of the rational brackets `logNatLower` and `logNatUpper` for $1 \le n \le 305$. -/
theorem logNat_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 305) :
    (logNatLower n : ℝ) ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (logNatUpper n : ℝ) := by
  have hn68 : n < 2 ^ 68 := lt_of_le_of_lt hn2 (by decide)
  obtain ⟨h1, h2⟩ := logInt_bounds hn1 hn68
  rw [logNatLower_def, logNatUpper_def]; push_cast; exact ⟨h1, h2⟩

/-! ### 3. Second-Difference Certificate Transfer Infrastructure -/

/-- Scaled integer numerator clearing denominators $(n - 1) n (n + 1) \cdot 10^9$ in a centered
second forward difference of $g(k) / k$. -/
def tripleNum (n : ℕ) (vPrev vCur vNext : ℤ) : ℤ :=
  let nz : ℤ := n
  nz * (nz - 1) * vNext + nz * (nz + 1) * vPrev - 2 * (nz - 1) * (nz + 1) * vCur

/-- Definitional equation for `tripleNum`. -/
theorem tripleNum_def (n : ℕ) (vPrev vCur vNext : ℤ) :
    tripleNum n vPrev vCur vNext =
      (n : ℤ) * ((n : ℤ) - 1) * vNext + (n : ℤ) * ((n : ℤ) + 1) * vPrev -
        2 * ((n : ℤ) - 1) * ((n : ℤ) + 1) * vCur := rfl

private lemma tripleNum_div_eq (n : ℕ) (hn : 2 ≤ n) (vPrev vCur vNext : ℤ) :
    (tripleNum n vPrev vCur vNext : ℝ) /
        (((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * 10 ^ 9) =
      (vNext : ℝ) / 10 ^ 9 / ((n + 1 : ℕ) : ℝ) +
        (vPrev : ℝ) / 10 ^ 9 / ((n - 1 : ℕ) : ℝ) -
        2 * ((vCur : ℝ) / 10 ^ 9 / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hadd_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [tripleNum_def, hsub_cast, hadd_cast]; push_cast
  have hm_ne : (n : ℝ) - 1 ≠ 0 := by rw [← hsub_cast]; exact hm_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hp_ne : (n : ℝ) + 1 ≠ 0 := by rw [← hadd_cast]; exact hp_pos.ne'
  field_simp

/-- Strict positivity of $\Delta^2 (g(k) / k)(n - 1)$ from outward-rounded $10^9$-scaled brackets
and positivity of `tripleNum`. -/
theorem fwdDiff_two_div_pos_of_tripleNum {g : ℕ → ℝ} {fLo fHi : ℕ → ℤ} {n : ℕ}
    (hn : 2 ≤ n)
    (hprev : (fLo (n - 1) : ℝ) / 10 ^ 9 ≤ g (n - 1))
    (hcur : g n ≤ (fHi n : ℝ) / 10 ^ 9)
    (hnext : (fLo (n + 1) : ℝ) / 10 ^ 9 ≤ g (n + 1))
    (hnum : 0 < tripleNum n (fLo (n - 1)) (fHi n) (fLo (n + 1))) :
    0 < ((fwdDiff 1)^[2] (fun k : ℕ ↦ g k / (k : ℝ))) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_pred hn1]
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 := div_le_div_of_nonneg_right hnext hp_pos.le
  have hd2 := div_le_div_of_nonneg_right hprev hm_pos.le
  have hd3 := div_le_div_of_nonneg_right hcur hn_pos.le
  have hnum_cast : (0 : ℝ) < (tripleNum n (fLo (n - 1)) (fHi n) (fLo (n + 1)) : ℝ) := by
    exact_mod_cast hnum
  have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * 10 ^ 9 := by
    positivity
  have hfrac_pos := div_pos hnum_cast hden_pos
  have hident := tripleNum_div_eq n hn (fLo (n - 1)) (fHi n) (fLo (n + 1))
  linarith

/-- Upper bound on $\Delta^2 (g(k) / k)(n - 1)$ in terms of `tripleNum` and outward-rounded
$10^9$-scaled brackets. -/
theorem fwdDiff_two_div_le_of_bounds {g : ℕ → ℝ} {fLo fHi : ℕ → ℤ} {n : ℕ}
    (hn : 2 ≤ n)
    (hprev : g (n - 1) ≤ (fHi (n - 1) : ℝ) / 10 ^ 9)
    (hcur : (fLo n : ℝ) / 10 ^ 9 ≤ g n)
    (hnext : g (n + 1) ≤ (fHi (n + 1) : ℝ) / 10 ^ 9) :
    ((fwdDiff 1)^[2] (fun k : ℕ ↦ g k / (k : ℝ))) (n - 1) ≤
      (tripleNum n (fHi (n - 1)) (fLo n) (fHi (n + 1)) : ℝ) /
        (((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * 10 ^ 9) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_pred hn1]
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 := div_le_div_of_nonneg_right hnext hp_pos.le
  have hd2 := div_le_div_of_nonneg_right hprev hm_pos.le
  have hd3 := div_le_div_of_nonneg_right hcur hn_pos.le
  have hident := tripleNum_div_eq n hn (fHi (n - 1)) (fLo n) (fHi (n + 1))
  linarith

/-- Computable Heron square-root iteration producing an upward-rounded integer approximation to
$\sqrt{x}$. -/
def heronSqrt : ℕ → ℕ → ℕ → ℕ
  | 0, _, q => Nat.add q 1
  | s + 1, x, q =>
    let q' := Nat.div (Nat.add q (Nat.div x q)) 2
    match Nat.beq q' 0 with
    | true => heronSqrt s x 0
    | false => heronSqrt s x q'

/-- Decidable certificate step checking $\Delta^2 \log r_0(n - 1) <
\log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$ from adjacent overpartition values. -/
def stepCor3Upper (n pPrev pCur pNext : ℕ) : Bool :=
  let hiPrev := logIntUpper pPrev
  let loCur := logIntLower pCur
  let hiNext := logIntUpper pNext
  let q := heronSqrt 8 (Nat.mul n (Nat.pow 2 30)) (Nat.pow 2 20)
  let s : ℤ := 10 ^ 9
  let aNum : ℤ := 3 * 3141592 * 2 ^ 15
  let bDen : ℤ := 4 * 10 ^ 6 * (n : ℤ) ^ 2 * (q : ℤ)
  let qy : ℤ := (aNum * s) / (aNum + 2 * bDen)
  let rhsLo : ℤ := 2 * qy + 2 * qy ^ 3 / (3 * s ^ 2)
  let nz : ℤ := n
  decide (n * 2 ^ 30 ≤ q * q) &&
    decide (tripleNum n hiPrev loCur hiNext < (nz - 1) * nz * (nz + 1) * rhsLo)

private lemma rpow_five_halves_eq_sq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 2, ← Real.rpow_add' hx (by norm_num)]; norm_num

/-- Soundness of the decidable certificate `stepCor3Upper`: if `stepCor3Upper` evaluates to `true`
at $n \ge 2$ and the three adjacent overpartition counts lie below $2^{68}$, then
$\Delta^2 \log r_0(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$. -/
theorem cor3_upper_of_stepCor3Upper {n : ℕ} (hn1 : 2 ≤ n)
    (hp_prev : Nat.Partition.overpartitionCount (n - 1) < 2 ^ 68)
    (hp_cur : Nat.Partition.overpartitionCount n < 2 ^ 68)
    (hp_next : Nat.Partition.overpartitionCount (n + 1) < 2 ^ 68)
    (hok : stepCor3Upper n (Nat.Partition.overpartitionCount (n - 1))
      (Nat.Partition.overpartitionCount n)
      (Nat.Partition.overpartitionCount (n + 1)) = true) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  let fLo : ℕ → ℤ := fun k ↦ logIntLower (Nat.Partition.overpartitionCount k)
  let fHi : ℕ → ℤ := fun k ↦ logIntUpper (Nat.Partition.overpartitionCount k)
  let g : ℕ → ℝ := fun k ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ)
  rw [stepCor3Upper, Bool.and_eq_true] at hok
  set q := heronSqrt 8 (Nat.mul n (Nat.pow 2 30)) (Nat.pow 2 20)
  have hsq_nat : n * 2 ^ 30 ≤ q * q := of_decide_eq_true hok.1
  have hlt_int := of_decide_eq_true hok.2
  have hq_pos_nat : 0 < q := by
    by_contra hq0
    have hq_zero : q = 0 := by omega
    rw [hq_zero] at hsq_nat; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (q : ℝ) / 2 ^ 15 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [div_pow, ← pow_mul]
    have hcast : ((n * 2 ^ 30 : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast hsq_nat
    push_cast at hcast; linarith
  let aNum : ℤ := 3 * 3141592 * 2 ^ 15
  let bDen : ℤ := 4 * 10 ^ 6 * (n : ℤ) ^ 2 * (q : ℤ)
  let s : ℤ := 10 ^ 9
  let qy : ℤ := (aNum * s) / (aNum + 2 * bDen)
  let rhsLo : ℤ := 2 * qy + 2 * qy ^ 3 / (3 * s ^ 2)
  have hbDen_pos : 0 < bDen := by dsimp only [bDen]; positivity
  have hx_ge : (aNum : ℝ) / (bDen : ℝ) ≤ 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
    rw [rpow_five_halves_eq_sq_mul_sqrt hn_pos.le]
    have hpi : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by
      have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
    have hden1 : (0 : ℝ) < (bDen : ℝ) := Int.cast_pos.mpr hbDen_pos
    have hden2 : (0 : ℝ) < 4 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul1 : (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) ≤
        (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * ((q : ℝ) / 2 ^ 15))) := by
      have ha : (0 : ℝ) ≤ (aNum : ℝ) * (4 * (n : ℝ) ^ 2) := by
        have : (0 : ℝ) ≤ (aNum : ℝ) := by norm_num [aNum]
        positivity
      calc (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)))
          = ((aNum : ℝ) * (4 * (n : ℝ) ^ 2)) * Real.sqrt (n : ℝ) := by ring
        _ ≤ ((aNum : ℝ) * (4 * (n : ℝ) ^ 2)) * ((q : ℝ) / 2 ^ 15) :=
            mul_le_mul_of_nonneg_left hsqrt_le ha
        _ = (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * ((q : ℝ) / 2 ^ 15))) := by ring
    have heq_mid : (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * ((q : ℝ) / 2 ^ 15))) =
        (3 * ((3141592 : ℝ) / 10 ^ 6)) * (bDen : ℝ) := by push_cast [aNum, bDen]; ring
    have hmul2 : (3 * ((3141592 : ℝ) / 10 ^ 6)) * (bDen : ℝ) ≤ (3 * Real.pi) * (bDen : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hden1.le
    calc (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)))
        ≤ (aNum : ℝ) * (4 * ((n : ℝ) ^ 2 * ((q : ℝ) / 2 ^ 15))) := hmul1
      _ = (3 * ((3141592 : ℝ) / 10 ^ 6)) * (bDen : ℝ) := heq_mid
      _ ≤ (3 * Real.pi) * (bDen : ℝ) := hmul2
  let u : ℝ := (aNum : ℝ) / (bDen : ℝ)
  have hu_pos : 0 < u := div_pos (by norm_num [aNum]) (Int.cast_pos.mpr hbDen_pos)
  let y : ℝ := u / (u + 2)
  have hy_eq : y = (aNum : ℝ) / ((aNum + 2 * bDen : ℤ) : ℝ) := by
    have hb_ne : (bDen : ℝ) ≠ 0 := (Int.cast_pos.mpr hbDen_pos).ne'
    have hden_ne : (aNum : ℝ) + 2 * (bDen : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (aNum : ℝ) + 2 * (bDen : ℝ) := by
        have : (0 : ℝ) < (aNum : ℝ) := by norm_num [aNum]
        have : (0 : ℝ) < (bDen : ℝ) := Int.cast_pos.mpr hbDen_pos
        linarith
      exact this.ne'
    dsimp only [y, u]; push_cast; field_simp
  have hqy_nonneg : 0 ≤ qy := Int.ediv_nonneg (by positivity) (by positivity)
  have hqy_le : (qy : ℝ) / 10 ^ 9 ≤ y := by
    have h := (int_ediv_scale_bounds (aNum * s) (aNum + 2 * bDen) s (by positivity) (by decide)).1
    have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
    have hsimp : (((aNum * s : ℤ) : ℝ)) / (((aNum + 2 * bDen : ℤ) : ℝ) * (s : ℝ)) = y := by
      rw [hy_eq]; push_cast; exact mul_div_mul_right _ _ (by norm_num [s])
    rw [hsimp, hs_val] at h; exact h
  have hy_lt_one : y < 1 := by dsimp only [y]; rw [div_lt_one (by linarith)]; linarith
  have hlog_u : (rhsLo : ℝ) / 10 ^ 9 ≤ Real.log (1 + u) := by
    have hdiv_u : (1 + y) / (1 - y) = 1 + u := by
      dsimp only [y]; have hu2 : u + 2 ≠ 0 := by linarith
      field_simp; ring
    have hsum2 := Real.sum_range_le_log_div (by positivity : 0 ≤ y) hy_lt_one 2
    rw [hdiv_u] at hsum2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hsum2; norm_num at hsum2
    have hqy_pow : ((qy : ℝ) / 10 ^ 9) ^ 3 ≤ y ^ 3 :=
      pow_le_pow_left₀ (by positivity) hqy_le 3
    have h3_div := (int_ediv_scale_bounds (2 * qy ^ 3) (3 * s ^ 2) s (by positivity) (by decide)).1
    have hs_val : (s : ℝ) = 10 ^ 9 := by norm_num [s]
    have h3_rhs : ((2 * qy ^ 3 : ℤ) : ℝ) / (((3 * s ^ 2 : ℤ) : ℝ) * (s : ℝ)) =
        2 * ((qy : ℝ) / 10 ^ 9) ^ 3 / 3 := by push_cast; rw [hs_val]; ring
    rw [h3_rhs, hs_val] at h3_div
    have hrhs_expand : (rhsLo : ℝ) / 10 ^ 9 =
        2 * ((qy : ℝ) / 10 ^ 9) + ((2 * qy ^ 3 / (3 * s ^ 2) : ℤ) : ℝ) / 10 ^ 9 := by
      change ((2 * qy + 2 * qy ^ 3 / (3 * s ^ 2) : ℤ) : ℝ) / 10 ^ 9 = _; push_cast; ring
    linarith
  have hlog_mono : Real.log (1 + u) ≤ Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) :=
    Real.log_le_log (by linarith) (add_le_add_right hx_ge 1)
  have hd2_le := fwdDiff_two_div_le_of_bounds (g := g) (fLo := fLo) (fHi := fHi) hn1
    (logInt_bounds (overpartitionCount_pos (n - 1)) hp_prev).2
    (logInt_bounds (overpartitionCount_pos n) hp_cur).1
    (logInt_bounds (overpartitionCount_pos (n + 1)) hp_next).2
  have hstrict : (tripleNum n (fHi (n - 1)) (fLo n) (fHi (n + 1)) : ℝ) /
      (((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * 10 ^ 9) < (rhsLo : ℝ) / 10 ^ 9 := by
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hlt_real : (tripleNum n (fHi (n - 1)) (fLo n) (fHi (n + 1)) : ℝ) <
        ((((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * rhsLo : ℤ) : ℝ) := by exact_mod_cast hlt_int
    have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hadd_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hcast_prod : ((((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) + 1) * rhsLo : ℤ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * (rhsLo : ℝ) := by
      rw [hsub_cast, hadd_cast]; push_cast; ring
    rw [hcast_prod] at hlt_real; linarith
  have hzero_div :
      ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) =
        ((fwdDiff 1)^[2]
          (fun k : ℕ ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) / (k : ℝ))) (n - 1) := by
    simpa using fwdDiff_two_log_overpartitionRoot_eq_sub (α := 0) hn1
  rw [hzero_div]; linarith

end Papers.arxiv_2201_07836
