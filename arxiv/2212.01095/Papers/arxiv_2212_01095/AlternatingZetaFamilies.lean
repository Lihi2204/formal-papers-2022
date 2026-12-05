module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.PolynomialMultipliers
public import Papers.arxiv_2212_01095.MultiplierSeries
public import Papers.arxiv_2212_01095.ZetaFamilies

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp

/-!
# Alternating Zeta Families 6–8 and All 10 Section 3 Examples

Alternating polynomial-multiplier continued-fraction families $R_6$, $R_7$, and $R_8$ of Corollary
3.3 (`main.tex` lines 346–351) together with all $10$ concrete continued fractions of Section 3
(`main.tex` lines 356–368), for Henri Cohen, *Elementary Continued Fractions for Linear
Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`), formalized under standard Lean axioms.

## Main declarations

- `zetaQuotR6`, `zetaQuotR7`, `zetaQuotR8`, `zetaQuotR6_eq_map`, `zetaQuotR7_eq_map`,
  `zetaQuotR8_eq_map`: quotient polynomials $R_6$, $R_7$, and $R_8$ for Corollary 3.3.
- `convergesTo_corollary_family6`, `hasBidegreeAtMost_corollary_family6`,
  `convergesTo_corollary_family7`, `hasBidegreeAtMost_corollary_family7`,
  `convergesTo_corollary_family8`, `hasBidegreeAtMost_corollary_family8`: convergence and bidegree
  bounds for all three alternating infinite families of Corollary 3.3 (for all $k \in \mathbb{N}$).
- `convergesTo_example_zeta_four_add_four_zeta_two` through
  `convergesTo_example_127_zeta_eight_sub_124_zeta_six_add_64_zeta_two`
  (with `hasBidegreeAtMost_*` bounds): all $10$ concrete Section 3 continued-fraction examples
  (`main.tex` lines 357–368), proved from Families 1–8 and Proposition 3.1 (5).

## Source correspondence

- `main.tex` lines 346–351 (Section 3, Corollary 3.3, Families 6–8): `zetaQuotR6`..`zetaQuotR8`,
  `convergesTo_corollary_family6`..`convergesTo_corollary_family8`,
  `hasBidegreeAtMost_corollary_family6`..`hasBidegreeAtMost_corollary_family8`.
- `main.tex` lines 356–368 (Section 3, all $10$ concrete continued-fraction examples):
  `convergesTo_example_zeta_four_add_four_zeta_two`,
  `convergesTo_example_twenty_seven_zeta_two_sub_three_zeta_six_sub_zeta_eight`,
  `convergesTo_example_zeta_five_add_three_zeta_three`,
  `convergesTo_example_four_zeta_three_sub_zeta_seven`,
  `convergesTo_example_zeta_three_sub_zeta_five`,
  `convergesTo_example_four_zeta_five_add_eleven_zeta_three`,
  `convergesTo_example_three_zeta_three_add_sixteen_log_two`,
  `convergesTo_example_fifteen_zeta_five_add_forty_eight_zeta_three_add_256_log_two`,
  `convergesTo_example_sixty_four_log_two_sub_fifteen_zeta_five`,
  `convergesTo_example_127_zeta_eight_sub_124_zeta_six_add_64_zeta_two`, and their
  `hasBidegreeAtMost_*` bounds.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Alternating Quotient Polynomials and Telescoping Helper -/

/-- Partial-denominator polynomial $R_6(x) = (x^{2k + 1}(2x + 1) - (x - 1)^{2k + 1}(2x - 3)) /
(2x - 1)$ for the sixth continued-fraction family of Corollary 3.3. -/
noncomputable def zetaQuotR6 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (2 * k + 1) * (2 * X + 1) -
    (X - 1) ^ (2 * k + 1) * (2 * X - 3)) / (2 * X - 1)

/-- Definitional unfolding of `zetaQuotR6`. -/
theorem zetaQuotR6_def (k : ℕ) :
    zetaQuotR6 k =
      ((X : Polynomial ℝ) ^ (2 * k + 1) * (2 * X + 1) -
        (X - 1) ^ (2 * k + 1) * (2 * X - 3)) / (2 * X - 1) := by rfl

/-- Identification of `zetaQuotR6 k` with the real-mapped multiplier quotient for
$P(X) = 2X - 1$ at exponent $2k + 1$ and $\varepsilon = -1$. -/
theorem zetaQuotR6_eq_map (k : ℕ) :
    zetaQuotR6 k = (multiplierQuot (2 * k + 1) (-1) (2 * X - 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_odd_two_X_sub_one (k := 2 * k + 1) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR6_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp, Rat.cast_neg,
    Rat.cast_one, map_neg, map_one, neg_one_mul]
  congr 1; ring

/-- Partial-denominator polynomial
$R_7(x) = (x^{4k + 1}(2x^2 + 2x + 1) - (x - 1)^{4k + 1}(2x^2 - 6x + 5)) / (2x^2 - 2x + 1)$
for the seventh continued-fraction family of Corollary 3.3. -/
noncomputable def zetaQuotR7 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (4 * k + 1) * (2 * X ^ 2 + 2 * X + 1) -
    (X - 1) ^ (4 * k + 1) * (2 * X ^ 2 - 6 * X + 5)) / (2 * X ^ 2 - 2 * X + 1)

/-- Definitional unfolding of `zetaQuotR7`. -/
theorem zetaQuotR7_def (k : ℕ) :
    zetaQuotR7 k =
      ((X : Polynomial ℝ) ^ (4 * k + 1) * (2 * X ^ 2 + 2 * X + 1) -
        (X - 1) ^ (4 * k + 1) * (2 * X ^ 2 - 6 * X + 5)) / (2 * X ^ 2 - 2 * X + 1) := by rfl

/-- Identification of `zetaQuotR7 k` with the real-mapped multiplier quotient for
$P(X) = 2X^2 - 2X + 1$ at exponent $4k + 1$ and $\varepsilon = -1$. -/
theorem zetaQuotR7_eq_map (k : ℕ) :
    zetaQuotR7 k =
      (multiplierQuot (4 * k + 1) (-1) (2 * X ^ 2 - 2 * X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_four_one (k := 4 * k + 1) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR7_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, add_comp, sub_comp, mul_comp,
    pow_comp, ofNat_comp, X_comp, one_comp, Rat.cast_neg, Rat.cast_one, map_neg, map_one,
    neg_one_mul]
  congr 1; ring

/-- Partial-denominator polynomial
$R_8(x) = (x^{6k + 2}(x^2 + x + 1) - (x - 1)^{6k + 2}(x^2 - 3x + 3)) / (x^2 - x + 1)$
for the eighth continued-fraction family of Corollary 3.3. -/
noncomputable def zetaQuotR8 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (6 * k + 2) * (X ^ 2 + X + 1) -
    (X - 1) ^ (6 * k + 2) * (X ^ 2 - 3 * X + 3)) / (X ^ 2 - X + 1)

/-- Definitional unfolding of `zetaQuotR8`. -/
theorem zetaQuotR8_def (k : ℕ) :
    zetaQuotR8 k =
      ((X : Polynomial ℝ) ^ (6 * k + 2) * (X ^ 2 + X + 1) -
        (X - 1) ^ (6 * k + 2) * (X ^ 2 - 3 * X + 3)) / (X ^ 2 - X + 1) := by rfl

/-- Identification of `zetaQuotR8 k` with the real-mapped multiplier quotient for
$P(X) = X^2 - X + 1$ at exponent $6k + 2$ and $\varepsilon = -1$. -/
theorem zetaQuotR8_eq_map (k : ℕ) :
    zetaQuotR8 k = (multiplierQuot (6 * k + 2) (-1) (X ^ 2 - X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_six_two (k := 6 * k + 2) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR8_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, add_comp, sub_comp, pow_comp, X_comp, one_comp, Rat.cast_neg, Rat.cast_one,
    map_neg, map_one, neg_one_mul]
  congr 1; ring

private lemma eval_nat_cast' (F : Polynomial ℚ) (n : ℕ) :
    ((F.eval (n : ℚ) : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  change algebraMap ℚ ℝ (F.eval (n : ℚ)) =
    (F.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ (n : ℚ))
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma alt_series_telescoping_step {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (hmult : IsPolyMultiplier m (-1) P)
    (g : ℕ → ℝ) (U : Polynomial ℝ) (L : ℝ)
    (hU : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree)
    (hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop (nhds L))
    (hid : ∀ n : ℕ, 1 ≤ n → ∀ Pn Pn1 : ℝ,
      Pn = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) →
      Pn1 = (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) →
      Pn ≠ 0 → Pn1 ≠ 0 →
      (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ m * Pn * Pn1) =
        g n + ((-1 : ℝ) ^ (n - 1) * U.eval (n : ℝ) / Pn1 -
          (-1 : ℝ) ^ n * U.eval ((n - 1 : ℕ) : ℝ) / Pn)) :
    multiplierSeriesAlt m P = L + U.eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
  refine alt_series_eq_of_telescoping hm2 hmult g U L hU hg fun n hn ↦ ?_
  have hPn : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) ≠ 0 := by
    rw [← eval_nat_cast' P n]; exact_mod_cast hmult.eval_int_ne_zero hm (Or.inr rfl) (n : ℤ)
  have hPn1 : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    rw [← eval_nat_cast' P (n + 1)]
    exact_mod_cast hmult.eval_int_ne_zero hm (Or.inr rfl) ((n + 1 : ℕ) : ℤ)
  exact hid n hn _ _ rfl rfl hPn hPn1

/-! ### 2. Alternating Families 6–8 of Corollary 3.3 -/

/-! #### Family 6 (`main.tex` lines 346–347) -/

/-- For all $k \in \mathbb{N}$, the polynomial continued fraction
$[[2^{4k}, R_6(n)], [-2^{2k}, n^{4k + 2}]]$ converges to
$\sum_{j = 0}^k 2^{4j} \zeta^*(2(k - j) + 1)$. -/
theorem convergesTo_corollary_family6 (k : ℕ) :
    ConvergesTo
      (polyCF ((2 : ℝ) ^ (4 * k)) (zetaQuotR6 k) (-((2 : ℝ) ^ (2 * k)))
        ((X : Polynomial ℝ) ^ (4 * k + 2)))
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (k - j) + 1)) := by
  let P : Polynomial ℚ := 2 * X - 1
  have hmult : IsPolyMultiplier (2 * k + 1) (-1) P := isPolyMultiplier_odd_two_X_sub_one (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]; norm_num
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]; dsimp [P]
    compute_degree!
  have hS : multiplierSeriesAlt (2 * k + 1) P =
      (2 : ℝ) ^ (2 * k) -
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (k - j) + 1)) / (2 : ℝ) ^ (2 * k) := by
    let g : ℕ → ℝ := fun n ↦
      -(∑ j ∈ Finset.range (k + 1),
        (4 : ℝ) ^ j * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * (k - j) + 1)))
    have hsum_L : -(∑ j ∈ Finset.range (k + 1),
          (4 : ℝ) ^ j * (cohenZetaStar (2 * (k - j) + 1) / (2 : ℝ) ^ (2 * (k - j)))) =
        -((∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (k - j) + 1)) / (2 : ℝ) ^ (2 * k)) := by
      rw [Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) by rw [pow_mul]; norm_num,
        show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * (k - j)) by
          rw [← pow_add, show 2 * j + 2 * (k - j) = 2 * k by omega],
        show (2 : ℝ) ^ (4 * j) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * j) by
          rw [← pow_add, show 2 * j + 2 * j = 4 * j by omega]]
      field_simp
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds (-((∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (k - j) + 1)) / (2 : ℝ) ^ (2 * k)))) := by
      rw [← hsum_L]
      refine (tendsto_finset_sum (Finset.range (k + 1)) fun j _ ↦
        tendsto_const_nhds.mul (by
          simpa using tendsto_alternating_sum_cohenZetaStar
            (k := 2 * (k - j) + 1) (by omega))).neg.congr fun N ↦ ?_
      dsimp only [g]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    have htele := alt_series_telescoping_step (m := 2 * k + 1) (by omega)
      (by rw [show P.natDegree = 1 from by dsimp [P]; compute_degree!]; omega) hmult
      g (C ((4 : ℝ) ^ k)) _
      (Or.inr (by rw [natDegree_C, hPdeg]; omega)) hg
      (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) = 2 * (n : ℝ) - 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
          simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub (4 * (n : ℝ) ^ 2) (k + 1)
        have hg_eq : g n =
            (-1 : ℝ) ^ (n - 1) *
              (-(∑ j ∈ Finset.range (k + 1), (4 * (n : ℝ) ^ 2) ^ j)) /
              (n : ℝ) ^ (2 * k + 1) := by
          dsimp only [g]
          rw [mul_neg, neg_div, neg_inj, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [mul_pow, ← pow_mul,
            show (n : ℝ) ^ (2 * k + 1) = (n : ℝ) ^ (2 * j) * (n : ℝ) ^ (2 * (k - j) + 1) by
              rw [← pow_add, show 2 * j + (2 * (k - j) + 1) = 2 * k + 1 by omega]]
          field_simp [hn0]
        have hpow_neg : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1, pow_succ]
          ring
        have hpow4 : (4 * (n : ℝ) ^ 2) ^ (k + 1) =
            4 * (4 : ℝ) ^ k * ((n : ℝ) ^ (2 * k + 1) * (n : ℝ)) := by
          rw [mul_pow, pow_succ', ← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        rw [hg_eq, hpow_neg]
        set S_sum := ∑ j ∈ Finset.range (k + 1), (4 * (n : ℝ) ^ 2) ^ j
        set Nm := (n : ℝ) ^ (2 * k + 1)
        rw [hpow4] at hgeom
        have hP_pos : Pn = 2 * (n : ℝ) - 1 := hPne.trans hP_eval
        have hP1_pos : Pn1 = 2 * (n : ℝ) + 1 := hPn1e.trans hP1_eval
        have hn_pos : Nm ≠ 0 := pow_ne_zero _ hn0
        have hstep1 : (-1 : ℝ) ^ (n - 1) =
            (-1 : ℝ) ^ (n - 1) * ((1 - 4 * (n : ℝ) ^ 2) * S_sum +
              4 * (4 : ℝ) ^ k * (Nm * (n : ℝ))) := by
          linear_combination -((-1 : ℝ) ^ (n - 1) * hgeom)
        have hstep2 : ((-1 : ℝ) ^ (n - 1) * ((1 - 4 * (n : ℝ) ^ 2) * S_sum +
              4 * (4 : ℝ) ^ k * (Nm * (n : ℝ)))) / (Nm * Pn * Pn1) =
            (-1 : ℝ) ^ (n - 1) * -S_sum / Nm +
              ((-1 : ℝ) ^ (n - 1) * (4 : ℝ) ^ k / Pn1 -
                -((-1 : ℝ) ^ (n - 1)) * (4 : ℝ) ^ k / Pn) := by
          field_simp [hn_pos, hPn, hPn1]
          rw [hP_pos, hP1_pos]
          ring
        rw [← hstep1] at hstep2
        exact hstep2)
    rw [eval_C, hP1, div_one, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num]
      at htele
    linarith
  rw [zetaQuotR6_eq_map, show 4 * k + 2 = 2 * (2 * k + 1) by omega]
  refine convergesTo_alt_shift_scale (m := 2 * k + 1) (by omega)
    (by rw [show P.natDegree = 1 from by dsimp [P]; compute_degree!]; omega) hmult
    ((2 : ℝ) ^ (4 * k)) (-((2 : ℝ) ^ (2 * k))) hP1 ?_
  rw [hS, mul_sub, show (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * k) by
    rw [← pow_add, show 2 * k + 2 * k = 4 * k by omega]]
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  field_simp [h2k]
  ring

/-- Bidegree bound $(2k + 1, 4k + 2)$ (in fact $(2k, 4k + 2)$) for the sixth family of Corollary
3.3. -/
theorem hasBidegreeAtMost_corollary_family6 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((2 : ℝ) ^ (4 * k)) (zetaQuotR6 k) (-((2 : ℝ) ^ (2 * k)))
        ((X : Polynomial ℝ) ^ (4 * k + 2)))
      (2 * k) (4 * k + 2) := by
  have h := isPolyMultiplier_odd_two_X_sub_one (k := 2 * k + 1) (by omega)
  rw [zetaQuotR6_eq_map]
  exact hasBidegreeAtMost_polyCF _ _
    (Polynomial.natDegree_map_le.trans
      (by simpa using natDegree_multiplierQuot_neg_one_le h))
    (natDegree_X_pow _).le

/-! #### Family 7 (`main.tex` lines 348–349) -/

/-- For all $k \in \mathbb{N}$, the polynomial continued fraction
$[[(-1)^k 2^{6k - 1}, R_7(n)], [2^{4k}, n^{8k + 2}]]$ converges to
$\sum_{j = 0}^k (-64)^j \zeta^*(4(k - j) + 1)$. Here `(2 : ℝ) ^ (6 * (k : ℤ) - 1)` gives $1/2$
at $k = 0$ and $2^{6k - 1}$ for $k \ge 1$. -/
theorem convergesTo_corollary_family7 (k : ℕ) :
    ConvergesTo
      (polyCF ((-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * (k : ℤ) - 1)) (zetaQuotR7 k) ((2 : ℝ) ^ (4 * k))
        ((X : Polynomial ℝ) ^ (8 * k + 2)))
      (∑ j ∈ Finset.range (k + 1), (-64 : ℝ) ^ j * cohenZetaStar (4 * (k - j) + 1)) := by
  let P : Polynomial ℚ := 2 * X ^ 2 - 2 * X + 1
  have hmult : IsPolyMultiplier (4 * k + 1) (-1) P := isPolyMultiplier_mod_four_one (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]; dsimp [P]
    compute_degree!
  let U : Polynomial ℝ := C (-(-4 : ℝ) ^ k) * (X + C (1 / 2 : ℝ))
  have hU_deg : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree :=
    Or.inr (by rw [hPdeg]; exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by compute_degree!))
  have hS : multiplierSeriesAlt (4 * k + 1) P =
      (∑ j ∈ Finset.range (k + 1), (-64 : ℝ) ^ j * cohenZetaStar (4 * (k - j) + 1)) /
          (2 : ℝ) ^ (4 * k) -
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * (k : ℤ) - 1) / (2 : ℝ) ^ (4 * k) := by
    let g : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (4 * (k - j) + 1))
    have hsum_L : (∑ j ∈ Finset.range (k + 1),
          (-4 : ℝ) ^ j * (cohenZetaStar (4 * (k - j) + 1) / (2 : ℝ) ^ (4 * (k - j)))) =
        (∑ j ∈ Finset.range (k + 1), (-64 : ℝ) ^ j * cohenZetaStar (4 * (k - j) + 1)) /
          (2 : ℝ) ^ (4 * k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ (4 * j) * (2 : ℝ) ^ (4 * (k - j)) by
          rw [← pow_add, show 4 * j + 4 * (k - j) = 4 * k by omega],
        show (-64 : ℝ) ^ j = (-4 : ℝ) ^ j * (2 : ℝ) ^ (4 * j) by
          rw [show (2 : ℝ) ^ (4 * j) = (16 : ℝ) ^ j by rw [pow_mul]; norm_num, ← mul_pow]; norm_num]
      field_simp
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds ((∑ j ∈ Finset.range (k + 1), (-64 : ℝ) ^ j * cohenZetaStar (4 * (k - j) + 1)) /
          (2 : ℝ) ^ (4 * k))) := by
      rw [← hsum_L]
      refine (tendsto_finset_sum (Finset.range (k + 1)) fun j _ ↦
        tendsto_const_nhds.mul (by
          simpa using tendsto_alternating_sum_cohenZetaStar
            (k := 4 * (k - j) + 1) (by omega))).congr fun N ↦ ?_
      dsimp only [g]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    have htele := alt_series_telescoping_step (m := 4 * k + 1) (by omega)
      (by rw [show P.natDegree = 2 from by dsimp [P]; compute_degree!]; omega) hmult
      g U _ hU_deg hg (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by simp [P]; ring
        have hU_eval : U.eval (n : ℝ) = -(-4 : ℝ) ^ k * ((n : ℝ) + 1 / 2) := by
          simp [U]
        have hUm_eval : U.eval ((n - 1 : ℕ) : ℝ) = -(-4 : ℝ) ^ k * ((n : ℝ) - 1 / 2) := by
          simp only [U, eval_mul, eval_C, eval_add, eval_X, Nat.cast_sub hn, Nat.cast_one]; ring
        rw [hU_eval, hUm_eval]
        have hgeom := geom_sum_one_sub (-4 * (n : ℝ) ^ 4) (k + 1)
        have hg_eq : g n =
            (-1 : ℝ) ^ (n - 1) * (∑ j ∈ Finset.range (k + 1), (-4 * (n : ℝ) ^ 4) ^ j) /
              (n : ℝ) ^ (4 * k + 1) := by
          dsimp only [g]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [mul_pow, ← pow_mul,
            show (n : ℝ) ^ (4 * k + 1) = (n : ℝ) ^ (4 * j) * (n : ℝ) ^ (4 * (k - j) + 1) by
              rw [← pow_add, show 4 * j + (4 * (k - j) + 1) = 4 * k + 1 by omega]]
          field_simp [hn0]
        have hpow_neg : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1, pow_succ]
          ring
        have hpow4 : (-4 * (n : ℝ) ^ 4) ^ (k + 1) =
            -4 * (-4 : ℝ) ^ k * ((n : ℝ) ^ (4 * k + 1) * (n : ℝ) ^ 3) := by
          rw [mul_pow, pow_succ', ← pow_mul,
            show 4 * (k + 1) = (4 * k + 1) + 3 by omega, pow_add]
        rw [hg_eq, hpow_neg]
        set S_sum := ∑ j ∈ Finset.range (k + 1), (-4 * (n : ℝ) ^ 4) ^ j
        set Nm := (n : ℝ) ^ (4 * k + 1)
        rw [hpow4] at hgeom
        have hP_pos : Pn = 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 := hPne.trans hP_eval
        have hP1_pos : Pn1 = 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := hPn1e.trans hP1_eval
        have hn_pos : Nm ≠ 0 := pow_ne_zero _ hn0
        have hstep1 : (-1 : ℝ) ^ (n - 1) =
            (-1 : ℝ) ^ (n - 1) * ((1 + 4 * (n : ℝ) ^ 4) * S_sum -
              4 * (-4 : ℝ) ^ k * (Nm * (n : ℝ) ^ 3)) := by
          linear_combination -((-1 : ℝ) ^ (n - 1) * hgeom)
        have hstep2 : ((-1 : ℝ) ^ (n - 1) * ((1 + 4 * (n : ℝ) ^ 4) * S_sum -
              4 * (-4 : ℝ) ^ k * (Nm * (n : ℝ) ^ 3))) / (Nm * Pn * Pn1) =
            (-1 : ℝ) ^ (n - 1) * S_sum / Nm +
              ((-1 : ℝ) ^ (n - 1) * (-(-4 : ℝ) ^ k * ((n : ℝ) + 1 / 2)) / Pn1 -
                -((-1 : ℝ) ^ (n - 1)) * (-(-4 : ℝ) ^ k * ((n : ℝ) - 1 / 2)) / Pn) := by
          field_simp [hn_pos, hPn, hPn1]
          rw [hP_pos, hP1_pos]
          ring
        rw [← hstep1] at hstep2
        exact hstep2)
    have hU0 : U.eval 0 = -((-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * (k : ℤ) - 1) / (2 : ℝ) ^ (4 * k)) := by
      have hU0_val : U.eval 0 = -(-4 : ℝ) ^ k * (1 / 2 : ℝ) := by simp [U]
      have hpow4 : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) := by
        rw [show (-4 : ℝ) = -1 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul]
      have hzpow : (2 : ℝ) ^ (6 * (k : ℤ) - 1) = (2 : ℝ) ^ (6 * k) / 2 := by
        rw [zpow_sub₀ (by norm_num), zpow_one,
          show (6 * (k : ℤ) : ℤ) = ((6 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have h4k : (2 : ℝ) ^ (6 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (4 * k) := by
        rw [← pow_add, show 2 * k + 4 * k = 6 * k by omega]
      rw [hU0_val, hpow4, hzpow, h4k]
      have h2k : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
      field_simp [h2k]
    rw [hP1, div_one, hU0] at htele
    rw [htele]; ring
  rw [zetaQuotR7_eq_map, show 8 * k + 2 = 2 * (4 * k + 1) by omega]
  refine convergesTo_alt_shift_scale (m := 4 * k + 1) (by omega)
    (by rw [show P.natDegree = 2 from by dsimp [P]; compute_degree!]; omega) hmult
    ((-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * (k : ℤ) - 1)) ((2 : ℝ) ^ (4 * k)) hP1 ?_
  rw [hS]
  have h2k : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
  field_simp [h2k]
  ring

/-- Bidegree bound $(4k, 8k + 2)$ for the seventh family of Corollary 3.3. -/
theorem hasBidegreeAtMost_corollary_family7 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((-1 : ℝ) ^ k * (2 : ℝ) ^ (6 * (k : ℤ) - 1)) (zetaQuotR7 k) ((2 : ℝ) ^ (4 * k))
        ((X : Polynomial ℝ) ^ (8 * k + 2)))
      (4 * k) (8 * k + 2) := by
  have h := isPolyMultiplier_mod_four_one (k := 4 * k + 1) (by omega)
  rw [zetaQuotR7_eq_map]
  exact hasBidegreeAtMost_polyCF _ _
    (Polynomial.natDegree_map_le.trans
      (by simpa using natDegree_multiplierQuot_neg_one_le h))
    (natDegree_X_pow _).le

/-! #### Family 8 (`main.tex` lines 350–351) -/

/-- For all $k \in \mathbb{N}$, the polynomial continued fraction
$[[2^{6k}, R_8(n)], [2^{6k + 1}, n^{12k + 4}]]$ converges to
$\sum_{j = 0}^k 2^{6j}(\zeta^*(6(k - j) + 2) - 4\zeta^*(6(k - j)))$. -/
theorem convergesTo_corollary_family8 (k : ℕ) :
    ConvergesTo
      (polyCF ((2 : ℝ) ^ (6 * k)) (zetaQuotR8 k) ((2 : ℝ) ^ (6 * k + 1))
        ((X : Polynomial ℝ) ^ (12 * k + 4)))
      (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (6 * j) *
        (cohenZetaStar (6 * (k - j) + 2) - 4 * cohenZetaStar (6 * (k - j)))) := by
  let P : Polynomial ℚ := X ^ 2 - X + 1
  have hmult : IsPolyMultiplier (6 * k + 2) (-1) P := isPolyMultiplier_mod_six_two (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]; dsimp [P]
    compute_degree!
  have hS : multiplierSeriesAlt (6 * k + 2) P =
      (∑ j ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (6 * j) * (cohenZetaStar (6 * (k - j) + 2) - 4 * cohenZetaStar (6 * (k - j)))) /
          (2 : ℝ) ^ (6 * k + 1) - 1 / 2 := by
    let g : ℕ → ℝ := fun n ↦
      (∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (6 * (k - j) + 2) -
          (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (6 * (k - j)))) +
        (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ 2
    have hL_eq : (∑ j ∈ Finset.range k,
          (cohenZetaStar (6 * (k - j) + 2) / (2 : ℝ) ^ (6 * (k - j) + 1) -
            cohenZetaStar (6 * (k - j)) / (2 : ℝ) ^ (6 * (k - j) - 1))) +
          cohenZetaStar 2 / 2 =
        (∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (6 * j) *
            (cohenZetaStar (6 * (k - j) + 2) - 4 * cohenZetaStar (6 * (k - j)))) /
          (2 : ℝ) ^ (6 * k + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, cohenZetaStar_zero, mul_zero, sub_zero,
        zero_add, add_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show (2 : ℝ) ^ (6 * k + 1) = (2 : ℝ) ^ (6 * j) * (2 : ℝ) ^ (6 * (k - j) + 1) by
            rw [← pow_add, show 6 * j + (6 * (k - j) + 1) = 6 * k + 1 by omega],
          show (2 : ℝ) ^ (6 * (k - j) + 1) = 4 * (2 : ℝ) ^ (6 * (k - j) - 1) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add,
              show 2 + (6 * (k - j) - 1) = 6 * (k - j) + 1 by omega]]
        field_simp
      · rw [pow_succ', show (2 : ℝ) * (2 : ℝ) ^ (6 * k) = (2 : ℝ) ^ (6 * k) * 2 by ring]
        field_simp
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds ((∑ j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ (6 * j) *
            (cohenZetaStar (6 * (k - j) + 2) - 4 * cohenZetaStar (6 * (k - j)))) /
          (2 : ℝ) ^ (6 * k + 1))) := by
      rw [← hL_eq]
      refine ((tendsto_finset_sum (Finset.range k) fun j hj ↦
        (by
          simpa using (tendsto_alternating_sum_cohenZetaStar
            (k := 6 * (k - j) + 2) (by omega)).sub
            (tendsto_alternating_sum_cohenZetaStar
              (k := 6 * (k - j)) (by have := Finset.mem_range.mp hj; omega)))).add
        (by
          simpa using tendsto_alternating_sum_cohenZetaStar (k := 2) (by omega))).congr
          fun N ↦ ?_
      dsimp only [g]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_sub_distrib]
    have htele := alt_series_telescoping_step (m := 6 * k + 2) (by omega)
      (by rw [show P.natDegree = 2 from by dsimp [P]; compute_degree!]; omega) hmult
      g (C (-1 / 2 : ℝ)) _ (Or.inr (by rw [natDegree_C, hPdeg]; omega)) hg
      (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            (n : ℝ) ^ 2 - (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            (n : ℝ) ^ 2 + (n : ℝ) + 1 := by simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub ((n : ℝ) ^ 6) k
        have hg_eq : g n =
            (-1 : ℝ) ^ (n - 1) *
              ((1 - (n : ℝ) ^ 2) * (∑ j ∈ Finset.range k, ((n : ℝ) ^ 6) ^ j) + (n : ℝ) ^ (6 * k)) /
              (n : ℝ) ^ (6 * k + 2) := by
          dsimp only [g]
          rw [mul_add, add_div]
          congr 1
          · rw [show ((-1 : ℝ) ^ (n - 1) * ((1 - (n : ℝ) ^ 2) *
                ∑ j ∈ Finset.range k, ((n : ℝ) ^ 6) ^ j)) =
                ∑ j ∈ Finset.range k,
                  (-1 : ℝ) ^ (n - 1) * ((1 - (n : ℝ) ^ 2) * ((n : ℝ) ^ 6) ^ j) by
                  rw [Finset.mul_sum, Finset.mul_sum],
              Finset.sum_div]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j < k := Finset.mem_range.mp hj
            rw [← pow_mul,
              show (n : ℝ) ^ (6 * k + 2) = (n : ℝ) ^ (6 * j) * (n : ℝ) ^ (6 * (k - j) + 2) by
                rw [← pow_add, show 6 * j + (6 * (k - j) + 2) = 6 * k + 2 by omega],
              show (n : ℝ) ^ (6 * (k - j) + 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ (6 * (k - j)) by
                rw [← pow_add, add_comm]]
            field_simp [hn0]
          · rw [show (n : ℝ) ^ (6 * k + 2) = (n : ℝ) ^ (6 * k) * (n : ℝ) ^ 2 by rw [pow_add]]
            field_simp [hn0]
        have hpow_neg : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
          have hn1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hn1, pow_succ]
          ring
        have hpow6 : ((n : ℝ) ^ 6) ^ k = (n : ℝ) ^ (6 * k) := by rw [← pow_mul]
        rw [hg_eq, hpow_neg]
        set S_sum := ∑ j ∈ Finset.range k, ((n : ℝ) ^ 6) ^ j
        set Nm := (n : ℝ) ^ (6 * k + 2)
        rw [hpow6] at hgeom
        have hP_pos : Pn = (n : ℝ) ^ 2 - (n : ℝ) + 1 := hPne.trans hP_eval
        have hP1_pos : Pn1 = (n : ℝ) ^ 2 + (n : ℝ) + 1 := hPn1e.trans hP1_eval
        have hn_pos : Nm ≠ 0 := pow_ne_zero _ hn0
        have hstep1 : (-1 : ℝ) ^ (n - 1) =
            (-1 : ℝ) ^ (n - 1) * ((1 - (n : ℝ) ^ 6) * S_sum + (n : ℝ) ^ (6 * k)) := by
          linear_combination -((-1 : ℝ) ^ (n - 1) * hgeom)
        have hstep2 : ((-1 : ℝ) ^ (n - 1) * ((1 - (n : ℝ) ^ 6) * S_sum + (n : ℝ) ^ (6 * k))) /
                (Nm * Pn * Pn1) =
            (-1 : ℝ) ^ (n - 1) * ((1 - (n : ℝ) ^ 2) * S_sum + (n : ℝ) ^ (6 * k)) / Nm +
              ((-1 : ℝ) ^ (n - 1) * (-1 / 2 : ℝ) / Pn1 -
                -((-1 : ℝ) ^ (n - 1)) * (-1 / 2 : ℝ) / Pn) := by
          field_simp [hn_pos, hPn, hPn1]
          rw [hP_pos, hP1_pos, show Nm = (n : ℝ) ^ (6 * k) * (n : ℝ) ^ 2 by
            dsimp [Nm]; rw [pow_add]]
          ring
        rw [← hstep1] at hstep2
        exact hstep2)
    rw [eval_C, hP1, div_one] at htele; linarith
  rw [zetaQuotR8_eq_map, show 12 * k + 4 = 2 * (6 * k + 2) by omega]
  refine convergesTo_alt_shift_scale (m := 6 * k + 2) (by omega)
    (by rw [show P.natDegree = 2 from by dsimp [P]; compute_degree!]; omega) hmult
    ((2 : ℝ) ^ (6 * k)) ((2 : ℝ) ^ (6 * k + 1)) hP1 ?_
  rw [hS, mul_sub]
  have h2k : (2 : ℝ) ^ (6 * k + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2k, pow_succ', show (2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 2) =
    (2 : ℝ) ^ (6 * k) by ring]
  ring

/-- Bidegree bound $(6k + 1, 12k + 4)$ for the eighth family of Corollary 3.3. -/
theorem hasBidegreeAtMost_corollary_family8 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((2 : ℝ) ^ (6 * k)) (zetaQuotR8 k) ((2 : ℝ) ^ (6 * k + 1))
        ((X : Polynomial ℝ) ^ (12 * k + 4)))
      (6 * k + 1) (12 * k + 4) := by
  have h := isPolyMultiplier_mod_six_two (k := 6 * k + 2) (by omega)
  rw [zetaQuotR8_eq_map]
  exact hasBidegreeAtMost_polyCF _ _
    (Polynomial.natDegree_map_le.trans
      (by simpa using natDegree_multiplierQuot_neg_one_le h))
    (natDegree_X_pow _).le

/-! ### 3. All 10 Concrete Section 3 Continued-Fraction Examples (`main.tex` lines 357–368) -/

private lemma poly_div_eq_of_mul_eq {d q n : Polynomial ℝ} (hd : d ≠ 0) (h : n = d * q) :
    n / d = q := by
  rw [h]; exact mul_left_cancel₀ hd ((EuclideanDomain.mul_div_cancel' hd ⟨q, rfl⟩).symm ▸ rfl)

private lemma zetaQuotR1_two :
    zetaQuotR1 2 = 2 * X ^ 4 - 4 * X ^ 3 + 10 * X ^ 2 - 8 * X + 3 := by
  rw [zetaQuotR1_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 1 (`main.tex` line 357):
$\zeta(4) + 4\zeta(2) = [[8, 2n^4 - 4n^3 + 10n^2 - 8n + 3], [-1, -n^8]]$. -/
theorem convergesTo_example_zeta_four_add_four_zeta_two :
    ConvergesTo
      (polyCF (8 : ℝ) (2 * X ^ 4 - 4 * X ^ 3 + 10 * X ^ 2 - 8 * X + 3) (-1) (-X ^ 8))
      (cohenZeta 4 + 4 * cohenZeta 2) := by
  have h := convergesTo_corollary_family1 (k := 2) (by omega)
  rw [zetaQuotR1_two] at h
  have ha0 : ((2 : ℝ) ^ (2 * 2 - 1)) = 8 := by norm_num
  have hpow : 4 * 2 = 8 := rfl
  have hlim : (∑ j ∈ Finset.range 2, (2 : ℝ) ^ (2 * j) * cohenZeta (2 * (2 - j))) =
      cohenZeta 4 + 4 * cohenZeta 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.sub_zero, one_mul, mul_zero, Nat.reduceSub, Nat.reduceMul]
    ring
  rw [ha0, hpow, hlim] at h
  exact h

/-- Bidegree $(4, 8)$ bound for Example 1 ($\zeta(4) + 4\zeta(2)$). -/
theorem hasBidegreeAtMost_example_zeta_four_add_four_zeta_two :
    HasBidegreeAtMost
      (polyCF (8 : ℝ) (2 * X ^ 4 - 4 * X ^ 3 + 10 * X ^ 2 - 8 * X + 3) (-1) (-X ^ 8)) 4 8 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

private lemma zetaQuotR2_one :
    zetaQuotR2 1 = 2 * X ^ 8 - 8 * X ^ 7 + 46 * X ^ 6 - 110 * X ^ 5 + 178 * X ^ 4 -
      182 * X ^ 3 + 118 * X ^ 2 - 44 * X + 7 := by
  rw [zetaQuotR2_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 2 (`main.tex` lines 358–359):
$27\zeta(2) - 3\zeta(6) - \zeta(8) = [[81/2, R(n)], [-1, -n^{16}]]$ with
$R(n) = 2n^8 - 8n^7 + 46n^6 - 110n^5 + 178n^4 - 182n^3 + 118n^2 - 44n + 7$. -/
theorem convergesTo_example_twenty_seven_zeta_two_sub_three_zeta_six_sub_zeta_eight :
    ConvergesTo
      (polyCF (81 / 2 : ℝ)
        (2 * X ^ 8 - 8 * X ^ 7 + 46 * X ^ 6 - 110 * X ^ 5 + 178 * X ^ 4 - 182 * X ^ 3 +
          118 * X ^ 2 - 44 * X + 7)
        (-1) (-X ^ 16))
      (27 * cohenZeta 2 - 3 * cohenZeta 6 - cohenZeta 8) := by
  have h := (convergesTo_corollary_family2 1).polyCF_neg
  rw [zetaQuotR2_one] at h
  have ha0 : -(-(-3 : ℝ) ^ (3 * 1 + 1) / 2) = 81 / 2 := by norm_num
  have hpow : 12 * 1 + 4 = 16 := rfl
  have hlim : -(∑ j ∈ Finset.range (1 + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (1 - j) + 2) + 3 * cohenZeta (6 * (1 - j)))) =
      27 * cohenZeta 2 - 3 * cohenZeta 6 - cohenZeta 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  rwa [ha0, hpow, hlim] at h

/-- Bidegree $(8, 16)$ bound for Example 2 ($27\zeta(2) - 3\zeta(6) - \zeta(8)$). -/
theorem hasBidegreeAtMost_example_twenty_seven_zeta_two_sub_three_zeta_six_sub_zeta_eight :
    HasBidegreeAtMost
      (polyCF (81 / 2 : ℝ)
        (2 * X ^ 8 - 8 * X ^ 7 + 46 * X ^ 6 - 110 * X ^ 5 + 178 * X ^ 4 - 182 * X ^ 3 +
          118 * X ^ 2 - 44 * X + 7)
        (-1) (-X ^ 16))
      8 16 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

private lemma zetaQuotR3_zero :
    zetaQuotR3 0 = 2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 23 * X - 7 := by
  rw [zetaQuotR3_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 3 (`main.tex` line 360):
$\zeta(5) + 3\zeta(3) = [[9/2, 2n^5 - 5n^4 + 22n^3 - 28n^2 + 23n - 7], [1, -n^{10}]]$. -/
theorem convergesTo_example_zeta_five_add_three_zeta_three :
    ConvergesTo
      (polyCF (9 / 2 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 23 * X - 7) 1
        (-X ^ 10))
      (cohenZeta 5 + 3 * cohenZeta 3) := by
  have h := convergesTo_corollary_family3 0
  rw [zetaQuotR3_zero] at h
  have ha0 : (-3 : ℝ) ^ (3 * 0 + 2) / 2 = 9 / 2 := by norm_num
  have hpow : 12 * 0 + 10 = 10 := rfl
  have hlim : (∑ j ∈ Finset.range (0 + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (0 - j) + 5) + 3 * cohenZeta (6 * (0 - j) + 3))) =
      cohenZeta 5 + 3 * cohenZeta 3 := by simp
  rwa [ha0, hpow, hlim] at h

/-- Bidegree $(5, 10)$ bound for Example 3 ($\zeta(5) + 3\zeta(3)$). -/
theorem hasBidegreeAtMost_example_zeta_five_add_three_zeta_three :
    HasBidegreeAtMost
      (polyCF (9 / 2 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 23 * X - 7) 1
        (-X ^ 10))
      5 10 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

private lemma zetaQuotR4_one :
    zetaQuotR4 1 = 2 * X ^ 7 - 7 * X ^ 6 + 37 * X ^ 5 - 75 * X ^ 4 + 99 * X ^ 3 -
      77 * X ^ 2 + 31 * X - 5 := by
  rw [zetaQuotR4_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 4 (`main.tex` line 361):
$4\zeta(3) - \zeta(7) = [[4, R(n)], [-1, -n^{14}]]$ with
$R(n) = 2n^7 - 7n^6 + 37n^5 - 75n^4 + 99n^3 - 77n^2 + 31n - 5$. -/
theorem convergesTo_example_four_zeta_three_sub_zeta_seven :
    ConvergesTo
      (polyCF (4 : ℝ)
        (2 * X ^ 7 - 7 * X ^ 6 + 37 * X ^ 5 - 75 * X ^ 4 + 99 * X ^ 3 - 77 * X ^ 2 + 31 * X - 5)
        (-1) (-X ^ 14))
      (4 * cohenZeta 3 - cohenZeta 7) := by
  have h := (convergesTo_corollary_family4_repaired 1).polyCF_neg
  rw [zetaQuotR4_one] at h
  have ha0 : -((-4 : ℝ) ^ 1) = 4 := by norm_num
  have hpow : 8 * 1 + 6 = 14 := rfl
  have hlim : -(∑ j ∈ Finset.range (1 + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (1 - j) + 3)) =
      4 * cohenZeta 3 - cohenZeta 7 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  rwa [ha0, hpow, hlim] at h

/-- Bidegree $(7, 14)$ bound for Example 4 ($4\zeta(3) - \zeta(7)$). -/
theorem hasBidegreeAtMost_example_four_zeta_three_sub_zeta_seven :
    HasBidegreeAtMost
      (polyCF (4 : ℝ)
        (2 * X ^ 7 - 7 * X ^ 6 + 37 * X ^ 5 - 75 * X ^ 4 + 99 * X ^ 3 - 77 * X ^ 2 + 31 * X - 5)
        (-1) (-X ^ 14))
      7 14 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

private lemma zetaQuotR5_zero :
    zetaQuotR5 0 = 2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 15 * X - 3 := by
  rw [zetaQuotR5_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 5 (`main.tex` line 362):
$\zeta(3) - \zeta(5) = [[1/2, 2n^5 - 5n^4 + 22n^3 - 28n^2 + 15n - 3], [-1, -n^{10}]]$. -/
theorem convergesTo_example_zeta_three_sub_zeta_five :
    ConvergesTo
      (polyCF (1 / 2 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 15 * X - 3) (-1)
        (-X ^ 10))
      (cohenZeta 3 - cohenZeta 5) := by
  have h := (convergesTo_corollary_family5_repaired 0).polyCF_neg
  rw [zetaQuotR5_zero] at h
  have ha0 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hpow : 12 * 0 + 10 = 10 := rfl
  have hlim : -(∑ j ∈ Finset.range (0 + 1),
        (cohenZeta (6 * (0 - j) + 5) - cohenZeta (6 * (0 - j) + 3))) =
      cohenZeta 3 - cohenZeta 5 := by simp
  rwa [ha0, hpow, hlim] at h

/-- Bidegree $(5, 10)$ bound for Example 5 ($\zeta(3) - \zeta(5)$). -/
theorem hasBidegreeAtMost_example_zeta_three_sub_zeta_five :
    HasBidegreeAtMost
      (polyCF (1 / 2 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 15 * X - 3) (-1)
        (-X ^ 10))
      5 10 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

/-- Example 6 (`main.tex` line 363, from Proposition 3.1 (5)):
$4\zeta(5) + 11\zeta(3) = [[273/16, 2n^5 - 5n^4 + 42n^3 - 58n^2 + 45n - 13], [4, -n^{10}]]$. -/
theorem convergesTo_example_four_zeta_five_add_eleven_zeta_three :
    ConvergesTo
      (polyCF (273 / 16 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13) 4
        (-X ^ 10))
      (4 * cohenZeta 5 + 11 * cohenZeta 3) := by
  let P : Polynomial ℚ := 5 * X ^ 4 - 10 * X ^ 3 + 19 * X ^ 2 - 14 * X + 4
  have hmult : IsPolyMultiplier 5 1 P := isPolyMultiplier_five_deg_four
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 4 := by simp [P]; norm_num
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]; dsimp [P]
    compute_degree!
  let U : Polynomial ℝ := C (1 / 256 : ℝ) * (110 * X ^ 2 + 110 * X + 273)
  have hU_deg : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree :=
    Or.inr (by rw [hPdeg]; exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by compute_degree!))
  let g : ℕ → ℝ := fun n ↦ 1 / (16 * (n : ℝ) ^ 5) + 11 / (64 * (n : ℝ) ^ 3)
  have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
      (nhds ((1 / 16 : ℝ) * cohenZeta 5 + (11 / 64 : ℝ) * cohenZeta 3)) := by
    refine ((tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta (by omega : 2 ≤ 5))).add
      (tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta (by omega : 2 ≤ 3)))).congr
      fun N ↦ ?_
    dsimp only [g]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ by ring
  have htele := pos_series_eq_of_telescoping (m := 5) (by omega) hmult g U _ hU_deg hg
    (fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPn : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) ≠ 0 := by
        rw [← eval_nat_cast' P n]
        exact_mod_cast hmult.eval_int_ne_zero (by omega) (Or.inl rfl) (n : ℤ)
      have hPn1 : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) ≠ 0 := by
        rw [← eval_nat_cast' P (n + 1)]
        exact_mod_cast hmult.eval_int_ne_zero (by omega) (Or.inl rfl) ((n + 1 : ℕ) : ℤ)
      have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
          5 * (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 19 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 4 := by
        simp [P]
      have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
          5 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 + 19 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 4 := by
        simp [P]; ring
      have hU_eval : U.eval (n : ℝ) = (110 * (n : ℝ) ^ 2 + 110 * (n : ℝ) + 273) / 256 := by
        simp [U]; ring
      have hUm_eval : U.eval ((n - 1 : ℕ) : ℝ) =
          (110 * (n : ℝ) ^ 2 - 110 * (n : ℝ) + 273) / 256 := by
        simp only [U, eval_mul, eval_C, eval_add, eval_ofNat, eval_pow, eval_X,
          Nat.cast_sub hn, Nat.cast_one]
        ring
      set Pn := (P.map (algebraMap ℚ ℝ)).eval (n : ℝ)
      set Pn1 := (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)
      change 1 / ((n : ℝ) ^ 5 * Pn * Pn1) =
        g n + (U.eval (n : ℝ) / Pn1 - U.eval ((n - 1 : ℕ) : ℝ) / Pn)
      rw [hU_eval, hUm_eval]
      dsimp only [g]
      field_simp [hn0, hPn, hPn1]
      rw [show Pn = 5 * (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 19 * (n : ℝ) ^ 2 - 14 * (n : ℝ) + 4
          from hP_eval,
        show Pn1 = 5 * (n : ℝ) ^ 4 + 10 * (n : ℝ) ^ 3 + 19 * (n : ℝ) ^ 2 + 14 * (n : ℝ) + 4
          from hP1_eval]
      ring)
  have hU0 : U.eval 0 = 273 / 256 := by simp [U]; norm_num
  rw [hU0, hP1] at htele
  have hbase := convergesTo_multiplierCF_pos (k := 5) (by omega) (by omega) hmult
  rw [multiplierCFPos_def, hP1] at hbase
  have hR_eq : (multiplierQuot 5 1 P).map (algebraMap ℚ ℝ) =
      2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13 := by
    rw [map_multiplierQuot_eq_div hmult]
    have hP_ne : P.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero hmult.ne_zero
    have hnum : (X : Polynomial ℝ) ^ 5 * (P.map (algebraMap ℚ ℝ)).comp (X + 1) +
        C ((1 : ℚ) : ℝ) * (X - 1) ^ 5 * (P.map (algebraMap ℚ ℝ)).comp (X - 1) =
        (P.map (algebraMap ℚ ℝ)) *
          (2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13) := by
      simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_X, add_comp, sub_comp, mul_comp, pow_comp,
        ofNat_comp, X_comp, Rat.cast_one, map_one, one_mul]
      ring
    exact poly_div_eq_of_mul_eq hP_ne hnum
  rw [hR_eq, show (1 : ℝ) / (4 : ℝ) ^ 2 = 1 / 16 by norm_num,
    show 2 * 5 = 10 by omega] at hbase
  have hscaled0 := hbase.polyCF_mul_scale 64
  rw [mul_zero, show (64 : ℝ) * (1 / 16) = 4 by norm_num] at hscaled0
  have hdens : ∀ᶠ N in Filter.atTop,
      (polyCF (0 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13) 4
        (-X ^ 10)).dens N ≠ 0 := by
    filter_upwards [hbase.eventually_dens_ne_zero (by
      have hm := (summable_multiplierSeries_pos (k := 5) (P := P) (by omega) hmult.ne_zero).hasSum
      have hpos : 0 < multiplierSeriesPos 5 P := by
        rw [multiplierSeriesPos_def]
        have hterm0 : (0 : ℝ) < 1 / (((0 + 1 : ℕ) : ℝ) ^ 5 *
            (P.map (algebraMap ℚ ℝ)).eval ((0 + 1 : ℕ) : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((0 + 2 : ℕ) : ℝ)) := by
          simp [P]; norm_num
        refine lt_of_lt_of_le hterm0 (ge_of_tendsto hm.tendsto_sum_nat ?_)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hsum_le : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 5 *
              (P.map (algebraMap ℚ ℝ)).eval ((0 + 1 : ℕ) : ℝ) *
              (P.map (algebraMap ℚ ℝ)).eval ((0 + 2 : ℕ) : ℝ)) ≤
            ∑ i ∈ Finset.range N, 1 / (((i + 1 : ℕ) : ℝ) ^ 5 *
              (P.map (algebraMap ℚ ℝ)).eval ((i + 1 : ℕ) : ℝ) *
              (P.map (algebraMap ℚ ℝ)).eval ((i + 2 : ℕ) : ℝ)) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ 1 / (((i + 1 : ℕ) : ℝ) ^ 5 *
            (P.map (algebraMap ℚ ℝ)).eval ((i + 1 : ℕ) : ℝ) *
            (P.map (algebraMap ℚ ℝ)).eval ((i + 2 : ℕ) : ℝ))) (fun m _ ↦ by
              have h1 : 0 < (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) := by
                simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
                  Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X, eval_add,
                  eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
                have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                push_cast
                nlinarith [sq_nonneg ((m : ℝ) ^ 2), sq_nonneg (m : ℝ)]
              have h2 : 0 < (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ) := by
                simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
                  Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_X, eval_add,
                  eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
                have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                push_cast
                nlinarith [sq_nonneg ((m : ℝ) ^ 2), sq_nonneg (m : ℝ)]
              positivity) (Finset.mem_range.mpr hN)
        exact hsum_le
      exact hpos.ne')] with N hN
    have hmul_dens := polyCF_mul_dens (64 : ℝ) (0 : ℝ)
      (2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13) (1 / 16) (-X ^ 10) N
    rw [mul_zero, show (64 : ℝ) * (1 / 16) = 4 by norm_num] at hmul_dens
    rwa [hmul_dens]
  have hshifted := hscaled0.polyCF_add (273 / 16) 0 hdens
  rw [add_zero, htele] at hshifted
  have hval : (273 / 16 : ℝ) + 64 * ((1 / 16 : ℝ) * cohenZeta 5 + (11 / 64 : ℝ) * cohenZeta 3 -
      273 / 256 / 4) = 4 * cohenZeta 5 + 11 * cohenZeta 3 := by ring
  rwa [hval] at hshifted

/-- Bidegree $(5, 10)$ bound for Example 6 ($4\zeta(5) + 11\zeta(3)$). -/
theorem hasBidegreeAtMost_example_four_zeta_five_add_eleven_zeta_three :
    HasBidegreeAtMost
      (polyCF (273 / 16 : ℝ) (2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13) 4
        (-X ^ 10))
      5 10 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by rw [natDegree_neg]; compute_degree!)

private lemma zetaQuotR6_one :
    zetaQuotR6 1 = 5 * X ^ 2 - 5 * X + 3 := by
  rw [zetaQuotR6_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 7 (`main.tex` line 364):
$3\zeta(3) + 16\log 2 = [[16, 5n^2 - 5n + 3], [-4, n^6]]$. -/
theorem convergesTo_example_three_zeta_three_add_sixteen_log_two :
    ConvergesTo (polyCF (16 : ℝ) (5 * X ^ 2 - 5 * X + 3) (-4) (X ^ 6))
      (3 * cohenZeta 3 + 16 * Real.log 2) := by
  have h := convergesTo_corollary_family6 1
  rw [zetaQuotR6_one] at h
  have ha0 : (2 : ℝ) ^ (4 * 1) = 16 := by norm_num
  have hb0 : -((2 : ℝ) ^ (2 * 1)) = -4 := by norm_num
  have hpow : 4 * 1 + 2 = 6 := rfl
  have hlim : (∑ j ∈ Finset.range (1 + 1), (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (1 - j) + 1)) =
      3 * cohenZeta 3 + 16 * Real.log 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add, cohenZetaStar_one,
      cohenZetaStar_of_two_le (by omega : 2 ≤ 3)]
    norm_num
  rwa [ha0, hb0, hpow, hlim] at h

/-- Bidegree $(2, 6)$ bound for Example 7 ($3\zeta(3) + 16\log 2$). -/
theorem hasBidegreeAtMost_example_three_zeta_three_add_sixteen_log_two :
    HasBidegreeAtMost (polyCF (16 : ℝ) (5 * X ^ 2 - 5 * X + 3) (-4) (X ^ 6)) 2 6 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by compute_degree!)

private lemma zetaQuotR6_two :
    zetaQuotR6 2 = 7 * X ^ 4 - 14 * X ^ 3 + 18 * X ^ 2 - 11 * X + 3 := by
  rw [zetaQuotR6_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 8 (`main.tex` line 365):
$15\zeta(5) + 48\zeta(3) + 256\log 2 = [[256, 7n^4 - 14n^3 + 18n^2 - 11n + 3], [-16, n^{10}]]$. -/
theorem convergesTo_example_fifteen_zeta_five_add_forty_eight_zeta_three_add_256_log_two :
    ConvergesTo (polyCF (256 : ℝ) (7 * X ^ 4 - 14 * X ^ 3 + 18 * X ^ 2 - 11 * X + 3) (-16) (X ^ 10))
      (15 * cohenZeta 5 + 48 * cohenZeta 3 + 256 * Real.log 2) := by
  have h := convergesTo_corollary_family6 2
  rw [zetaQuotR6_two] at h
  have ha0 : (2 : ℝ) ^ (4 * 2) = 256 := by norm_num
  have hb0 : -((2 : ℝ) ^ (2 * 2)) = -16 := by norm_num
  have hpow : 4 * 2 + 2 = 10 := rfl
  have hlim : (∑ j ∈ Finset.range (2 + 1), (2 : ℝ) ^ (4 * j) * cohenZetaStar (2 * (2 - j) + 1)) =
      15 * cohenZeta 5 + 48 * cohenZeta 3 + 256 * Real.log 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add, cohenZetaStar_one,
      cohenZetaStar_of_two_le (by omega : 2 ≤ 5),
      cohenZetaStar_of_two_le (by omega : 2 ≤ 3)]
    norm_num; ring
  rwa [ha0, hb0, hpow, hlim] at h

/-- Bidegree $(4, 10)$ bound for Example 8 ($15\zeta(5) + 48\zeta(3) + 256\log 2$). -/
theorem hasBidegreeAtMost_example_fifteen_zeta_five_add_forty_eight_zeta_three_add_256_log_two :
    HasBidegreeAtMost
      (polyCF (256 : ℝ) (7 * X ^ 4 - 14 * X ^ 3 + 18 * X ^ 2 - 11 * X + 3) (-16) (X ^ 10))
      4 10 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by compute_degree!)

private lemma zetaQuotR7_one :
    zetaQuotR7 1 = 9 * X ^ 4 - 18 * X ^ 3 + 30 * X ^ 2 - 21 * X + 5 := by
  rw [zetaQuotR7_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 9 (`main.tex` line 366):
$64\log 2 - 15\zeta(5) = [[32, 9n^4 - 18n^3 + 30n^2 - 21n + 5], [-16, n^{10}]]$. -/
theorem convergesTo_example_sixty_four_log_two_sub_fifteen_zeta_five :
    ConvergesTo
      (polyCF (32 : ℝ) (9 * X ^ 4 - 18 * X ^ 3 + 30 * X ^ 2 - 21 * X + 5) (-16) (X ^ 10))
      (64 * Real.log 2 - 15 * cohenZeta 5) := by
  have h := (convergesTo_corollary_family7 1).polyCF_neg
  rw [zetaQuotR7_one] at h
  have ha0 : -((-1 : ℝ) ^ 1 * (2 : ℝ) ^ (6 * ((1 : ℕ) : ℤ) - 1)) = 32 := by norm_num
  have hb0 : -((2 : ℝ) ^ (4 * 1)) = -16 := by norm_num
  have hpow : 8 * 1 + 2 = 10 := rfl
  have hlim : -(∑ j ∈ Finset.range (1 + 1),
        (-64 : ℝ) ^ j * cohenZetaStar (4 * (1 - j) + 1)) =
      64 * Real.log 2 - 15 * cohenZeta 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add, cohenZetaStar_one,
      cohenZetaStar_of_two_le (by omega : 2 ≤ 5)]
    norm_num; ring
  rw [ha0, hb0, hpow, hlim] at h; exact h

/-- Bidegree $(4, 10)$ bound for Example 9 ($64\log 2 - 15\zeta(5)$). -/
theorem hasBidegreeAtMost_example_sixty_four_log_two_sub_fifteen_zeta_five :
    HasBidegreeAtMost
      (polyCF (32 : ℝ) (9 * X ^ 4 - 18 * X ^ 3 + 30 * X ^ 2 - 21 * X + 5) (-16) (X ^ 10))
      4 10 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by compute_degree!)

private lemma zetaQuotR8_one :
    zetaQuotR8 1 =
      12 * X ^ 7 - 42 * X ^ 6 + 110 * X ^ 5 - 170 * X ^ 4 + 154 * X ^ 3 - 82 * X ^ 2 +
        24 * X - 3 := by
  rw [zetaQuotR8_def]
  exact poly_div_eq_of_mul_eq (by
    intro h0; have := congrArg (eval 0) h0; norm_num at this) (by ring)

/-- Example 10 (`main.tex` lines 367–368):
$127\zeta(8) - 124\zeta(6) + 64\zeta(2) = [[64, R(n)], [128, n^{16}]]$ with
$R(n) = 12n^7 - 42n^6 + 110n^5 - 170n^4 + 154n^3 - 82n^2 + 24n - 3$. -/
theorem convergesTo_example_127_zeta_eight_sub_124_zeta_six_add_64_zeta_two :
    ConvergesTo
      (polyCF (64 : ℝ)
        (12 * X ^ 7 - 42 * X ^ 6 + 110 * X ^ 5 - 170 * X ^ 4 + 154 * X ^ 3 - 82 * X ^ 2 +
          24 * X - 3)
        128 (X ^ 16))
      (127 * cohenZeta 8 - 124 * cohenZeta 6 + 64 * cohenZeta 2) := by
  have h := convergesTo_corollary_family8 1
  rw [zetaQuotR8_one] at h
  have ha0 : (2 : ℝ) ^ (6 * 1) = 64 := by norm_num
  have hb0 : (2 : ℝ) ^ (6 * 1 + 1) = 128 := by norm_num
  have hpow : 12 * 1 + 4 = 16 := rfl
  have hlim : (∑ j ∈ Finset.range (1 + 1), (2 : ℝ) ^ (6 * j) *
        (cohenZetaStar (6 * (1 - j) + 2) - 4 * cohenZetaStar (6 * (1 - j)))) =
      127 * cohenZeta 8 - 124 * cohenZeta 6 + 64 * cohenZeta 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, mul_zero, zero_add, cohenZetaStar_zero,
      cohenZetaStar_of_two_le (by omega : 2 ≤ 8),
      cohenZetaStar_of_two_le (by omega : 2 ≤ 6),
      cohenZetaStar_of_two_le (by omega : 2 ≤ 2)]
    norm_num; ring
  rwa [ha0, hb0, hpow, hlim] at h

/-- Bidegree $(7, 16)$ bound for Example 10 ($127\zeta(8) - 124\zeta(6) + 64\zeta(2)$). -/
theorem hasBidegreeAtMost_example_127_zeta_eight_sub_124_zeta_six_add_64_zeta_two :
    HasBidegreeAtMost
      (polyCF (64 : ℝ)
        (12 * X ^ 7 - 42 * X ^ 6 + 110 * X ^ 5 - 170 * X ^ 4 + 154 * X ^ 3 - 82 * X ^ 2 +
          24 * X - 3)
        128 (X ^ 16))
      7 16 :=
  hasBidegreeAtMost_polyCF _ _ (by compute_degree!) (by compute_degree!)

end Papers.arxiv_2212_01095
