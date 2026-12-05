module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01776.KneserSierpinski
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running `D_4` Example, Footnote 4 Witness, and Corollary 1 (`t = 15`)

This module formalizes the concrete instantiations of Theorem 1 in Igor S. Sergeev,
*Notes on the complexity of coverings for Kronecker powers of symmetric matrices*
(`arXiv:2212.01776`, original Russian text):

* The running `D_4` (`t = 2`) example (`main.tex` lines 193–199, 324–329, 343–346, 360–364).
* The formal counterexample to footnote 4's claim about compactness and `χ_F(x) → +∞`
  (`main.tex` lines 312–316).
* The `t = 15` numerical verification (`σ(F_{15}) < 442412`, `λ_{F_{15}} < -0.04`) and
  **Corollary 1** (`Следствие 1`, `main.tex` lines 823–829):
  `SUM_2(D_{2^n}) ⪯ (2^n)^{log_{2^{15}} σ(F_{15})} ≺ (2^n)^{1.251}`.
* A non-degenerate joint-hypothesis witness for `theorem_main_semiring` over `ℤ`.

## Main results

* `Papers.arxiv_2212_01776.kneserSierpinski_bound_from_D4`: running `D_4` bound
  `L_2(D_{2^n}) ⪯ (2^n)^{log_4(4 + √3)} ≺ (2^n)^{1.26}`.
* `Papers.arxiv_2212_01776.footnote_four_counterexample`: refutation of footnote 4 on `G_2`.
* `Papers.arxiv_2212_01776.corol_kneserSierpinski`,
  `Papers.arxiv_2212_01776.corol_kneserSierpinski_isBigO`,
  `Papers.arxiv_2212_01776.corol_kneserSierpinski_isLittleO`, and
  `Papers.arxiv_2212_01776.corol_kneserSierpinski_explicit_1251`: **Corollary 1**
  (`Следствие 1`).
* `Papers.arxiv_2212_01776.theorem_main_semiring_witness_int`: concrete witness for
  `theorem_main_semiring` over `ℤ`.
-/

public section

namespace Papers.arxiv_2212_01776

open Finset Filter Topology Asymptotics Matrix

/-! ### Rational radical helper bounds -/

private theorem sqrt_le_of_sq_ge {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : (n : ℝ) ≤ q ^ 2) :
    Real.sqrt (n : ℝ) ≤ q :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hq)

private theorem le_sqrt_of_sq_le {n : ℕ} {q : ℝ} (hq : 0 ≤ q) (h : q ^ 2 ≤ (n : ℝ)) :
    q ≤ Real.sqrt (n : ℝ) :=
  (Real.sqrt_sq hq).symm.trans_le (Real.sqrt_le_sqrt h)

private theorem rpow_inv_le_of_pow_ge {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m)
    (h : x ≤ q ^ m) : x ^ (1 / (m : ℝ)) ≤ q := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := Real.rpow_le_rpow hx h (div_nonneg zero_le_one hmR.le)
  rw [← Real.rpow_natCast q m, ← Real.rpow_mul hq, mul_one_div_cancel hmR.ne', Real.rpow_one] at h1
  exact h1

private theorem le_rpow_inv_of_pow_le {x q : ℝ} (hq : 0 ≤ q) {m : ℕ} (hm : 0 < m)
    (h : q ^ m ≤ x) : q ≤ x ^ (1 / (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := Real.rpow_le_rpow (pow_nonneg hq m) h (div_nonneg zero_le_one hmR.le)
  rw [← Real.rpow_natCast q m, ← Real.rpow_mul hq, mul_one_div_cancel hmR.ne', Real.rpow_one] at h1
  exact h1

/-! ### Running example `D_4` (`t = 2`) and Footnote 4 counterexample -/

/-- `σ(F_2) = 4 + √3` (`main.tex` line 196). -/
theorem coveringSpectralWeight_greedyCovering_two :
    coveringSpectralWeight (greedyCovering 2) = 4 + Real.sqrt 3 := by
  rw [coveringSpectralWeight_greedyCovering 2]
  have hIcc : Finset.Icc 0 (2 / 2) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hs0 : binomTailSum 2 0 = 4 := by decide
  have hs1 : binomTailSum 2 1 = 3 := by decide
  have hs11 : binomTailSum 1 1 = 1 := by decide
  have hs12 : binomTailSum 1 2 = 0 := by decide
  simp only [Nat.sub_zero, hs0, hs1, hs11, hs12]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]
  ring

/-- `σ(G_2) = 3 + 2√2` (`main.tex` line 198). -/
theorem coveringSpectralWeight_columnCovering_two :
    coveringSpectralWeight (columnCovering 2) = 3 + 2 * Real.sqrt 2 := by
  rw [coveringSpectralWeight_columnCovering 2]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `μ_{G_2} = 4 / (3 + 2√2)` (`main.tex` line 344). -/
theorem muCoeff_columnCovering_two :
    muCoeff (columnCovering 2) = 4 / (3 + 2 * Real.sqrt 2) := by
  rw [muCoeff_columnCovering 2, div_pow]
  have hsq : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hsq]; norm_num

/-- `χ_{F_2}(x) = 2 · 4^x + √3 · 3^{-x} - 2 - √3` (`main.tex` lines 326–327). -/
theorem charFun_greedyCovering_two (x : ℝ) :
    charFun (greedyCovering 2) x =
      2 * (4 : ℝ) ^ x + Real.sqrt 3 * (3 : ℝ) ^ (-x) - 2 - Real.sqrt 3 := by
  rw [charFun_greedyCovering 2 x, coveringSpectralWeight_greedyCovering_two]
  have hIcc : Finset.Icc 0 (2 / 2) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hs0 : binomTailSum 2 0 = 4 := by decide
  have hs1 : binomTailSum 2 1 = 3 := by decide
  have hs11 : binomTailSum 1 1 = 1 := by decide
  simp only [Nat.sub_zero, hs0, hs1, hs11]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h4]
  ring

/-- `χ_{F_2}(-3/10) < 0` (`main.tex` lines 328, 362). -/
theorem charFun_greedyCovering_two_neg_03 : charFun (greedyCovering 2) (-3 / 10 : ℝ) < 0 := by
  rw [charFun_greedyCovering_two]
  have h4 : (4 : ℝ) ^ (-3 / 10 : ℝ) ≤ 33 / 50 := by
    have heq : (4 : ℝ) ^ (-3 / 10 : ℝ) = ((8 : ℝ) ^ (1 / 5 : ℝ))⁻¹ := by
      have h4eq : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      have h8eq : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
      rw [h4eq, h8eq, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; norm_num
    rw [heq]
    have h8lo : (50 / 33 : ℝ) ≤ (8 : ℝ) ^ (1 / 5 : ℝ) :=
      le_rpow_inv_of_pow_le (by norm_num) (by norm_num : 0 < 5) (by norm_num)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 50 / 33) h8lo
    simpa using hinv
  have h3p : (3 : ℝ) ^ (-(-3 / 10 : ℝ)) ≤ 1391 / 1000 := by
    have heq : (3 : ℝ) ^ (-(-3 / 10 : ℝ)) = (27 : ℝ) ^ (1 / 10 : ℝ) := by
      have h27 : (27 : ℝ) = 3 ^ (3 : ℝ) := by norm_num
      rw [h27, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    rw [heq]
    exact rpow_inv_le_of_pow_ge (by norm_num) (by norm_num) (by norm_num : 0 < 10) (by norm_num)
  have hs3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 :=
    le_sqrt_of_sq_le (n := 3) (by norm_num) (by norm_num)
  have hs3_hi : Real.sqrt 3 ≤ 1733 / 1000 :=
    sqrt_le_of_sq_ge (n := 3) (by norm_num) (by norm_num)
  have h3p_pos : 0 ≤ (3 : ℝ) ^ (-(-3 / 10 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hprod : Real.sqrt 3 * (3 : ℝ) ^ (-(-3 / 10 : ℝ)) ≤ (1733 / 1000) * (1391 / 1000) :=
    mul_le_mul hs3_hi h3p h3p_pos (by norm_num)
  linarith

/-- `F_2` is compact (`main.tex` line 325). -/
theorem isCompact_greedyCovering_two : IsCompact (greedyCovering 2) :=
  ⟨-3 / 10, by norm_num, charFun_greedyCovering_two_neg_03⟩

/-- `F_2` is two-sided (contains the `1 × 3` row rectangle for `u = ∅`). -/
theorem twoSided_greedyCovering_two :
    ∃ R ∈ greedyCovering 2, R.rows.card < R.cols.card := by
  have hu : 2 * (∅ : Finset (Fin 2)).card + 1 ≤ 2 := by simp
  refine ⟨greedyRowRect 2 ∅ hu, greedyRowRect_mem_greedyCovering 2 ∅ hu, ?_⟩
  simp only [greedyRowRect_rows_card, greedyRowRect_cols_card, card_empty, Nat.sub_zero,
    Nat.zero_add]
  decide

/-- `λ_{F_2} < -0.3` (`main.tex` line 362). -/
theorem lambdaRoot_greedyCovering_two_lt : lambdaRoot (greedyCovering 2) < -3 / 10 :=
  ((charFun_lt_zero_iff isCompact_greedyCovering_two twoSided_greedyCovering_two (-3 / 10)).mp
    charFun_greedyCovering_two_neg_03).1

/-- `log_4(4 + √3) < 1.26` (`main.tex` line 363). -/
theorem logb_four_four_add_sqrt_three_lt : Real.logb 4 (4 + Real.sqrt 3) < 126 / 100 := by
  have hs3_hi : Real.sqrt 3 ≤ 1733 / 1000 :=
    sqrt_le_of_sq_ge (n := 3) (by norm_num) (by norm_num)
  have hlt : 4 + Real.sqrt 3 < (4 : ℝ) ^ (126 / 100 : ℝ) := by
    have hpow : (4 : ℝ) ^ (126 / 100 : ℝ) = 4 * (2 ^ 13 : ℝ) ^ (1 / 25 : ℝ) := by
      have h4eq : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      have h213 : (2 ^ 13 : ℝ) = (2 : ℝ) ^ (13 : ℝ) := by norm_num
      rw [h213, ← Real.rpow_mul (by norm_num), h4eq, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; norm_num
    rw [hpow]
    have hlo : (5733 / 4000 : ℝ) < (2 ^ 13 : ℝ) ^ (1 / 25 : ℝ) := by
      have hle := le_rpow_inv_of_pow_le (x := (2 ^ 13 : ℝ)) (q := 5734 / 4000) (by norm_num)
        (by norm_num : 0 < 25) (by norm_num)
      linarith
    linarith
  have hpos : 0 < 4 + Real.sqrt 3 := by positivity
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 4) hpos]
  exact hlt

/-- Running `D_4` example bound (`main.tex` lines 360–364): for every covering mode
`L ∈ {SUM, OR, XOR}`, `L_2(D_{2^n}) ⪯ (2^n)^{log_4(4 + √3)} ≺ (2^n)^{1.26}`. -/
theorem kneserSierpinski_bound_from_D4 (mode : CoveringMode) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kneserSierpinskiMatrix n) : ℝ) ≤
        C * ((2 ^ n : ℕ) : ℝ) ^ Real.logb 4 (4 + Real.sqrt 3) := by
  have hσle : coveringSpectralWeight (greedyCovering 2) ≤
      coveringSpectralWeight (columnCovering 2) := by
    rw [coveringSpectralWeight_greedyCovering_two, coveringSpectralWeight_columnCovering_two]
    have hs3 : Real.sqrt 3 ≤ 1733 / 1000 := sqrt_le_of_sq_ge (n := 3) (by norm_num) (by norm_num)
    have hs2 : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 :=
      le_sqrt_of_sq_le (n := 2) (by norm_num) (by norm_num)
    linarith
  have hcond : coveringSpectralWeight (columnCovering 2) /
      coveringSpectralWeight (greedyCovering 2) <
      (muCoeff (columnCovering 2)) ^ (2 * lambdaRoot (greedyCovering 2)) := by
    have hμ_pos : 0 < muCoeff (columnCovering 2) :=
      muCoeff_pos (isCompact_columnCovering (by norm_num : 1 ≤ 2)).nonempty
    have hμ_lt1 : muCoeff (columnCovering 2) < 1 :=
      muCoeff_lt_one_of_compact (isCompact_columnCovering (by norm_num : 1 ≤ 2))
    have hmono : (muCoeff (columnCovering 2)) ^ (-3 / 5 : ℝ) <
        (muCoeff (columnCovering 2)) ^ (2 * lambdaRoot (greedyCovering 2)) :=
      Real.rpow_lt_rpow_of_exponent_gt hμ_pos hμ_lt1
        (by linarith [lambdaRoot_greedyCovering_two_lt])
    refine lt_trans ?_ hmono
    rw [coveringSpectralWeight_columnCovering_two, coveringSpectralWeight_greedyCovering_two,
      muCoeff_columnCovering_two]
    have hs2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 :=
      le_sqrt_of_sq_le (n := 2) (by norm_num) (by norm_num)
    have hs2_hi : Real.sqrt 2 ≤ 1415 / 1000 :=
      sqrt_le_of_sq_ge (n := 2) (by norm_num) (by norm_num)
    have hs3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 :=
      le_sqrt_of_sq_le (n := 3) (by norm_num) (by norm_num)
    have hden_pos : (0 : ℝ) < 4 + Real.sqrt 3 := by positivity
    have hlhs : (3 + 2 * Real.sqrt 2) / (4 + Real.sqrt 3) < 6 / 5 := by
      rw [div_lt_iff₀ hden_pos]; linarith
    have hbase : (7 / 5 : ℝ) ≤ (3 + 2 * Real.sqrt 2) / 4 := by linarith
    have hrhs_eq : (4 / (3 + 2 * Real.sqrt 2)) ^ (-3 / 5 : ℝ) =
        ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) := by
      rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hrhs_eq]
    have hrhs_ge : (6 / 5 : ℝ) ≤ ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) := by
      have h1 : (7 / 5 : ℝ) ^ (3 / 5 : ℝ) ≤ ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hbase (by norm_num)
      have h2 : (6 / 5 : ℝ) ≤ (7 / 5 : ℝ) ^ (3 / 5 : ℝ) := by
        have heq : (7 / 5 : ℝ) ^ (3 / 5 : ℝ) = ((343 / 125 : ℝ)) ^ (1 / 5 : ℝ) := by
          have : (343 / 125 : ℝ) = (7 / 5 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]
          congr 1; norm_num
        rw [heq]
        exact le_rpow_inv_of_pow_le (by norm_num) (by norm_num : 0 < 5) (by norm_num)
      exact h2.trans h1
    exact lt_of_lt_of_le hlhs hrhs_ge
  obtain ⟨C₀, hC₀, hblk⟩ := theorem_main (isSymm_kneserSierpinskiMatrix 2)
    ((isCovering_sum_greedyCovering 2).of_sum mode) isCompact_greedyCovering_two
    twoSided_greedyCovering_two
    ((isCovering_sum_columnCovering 2).of_sum mode) (isCompact_columnCovering (by norm_num))
    (isOneSided_columnCovering 2) hσle hcond
  have hcard4 : (Fintype.card (Finset (Fin 2)) : ℝ) = 4 := by
    rw [Fintype.card_finset, Fintype.card_fin]; norm_num
  rw [hcard4, coveringSpectralWeight_greedyCovering_two] at hblk
  have hlog_nonneg : 0 ≤ Real.logb 4 (4 + Real.sqrt 3) :=
    Real.logb_nonneg (by norm_num) (by linarith [Real.sqrt_nonneg 3])
  exact kneserSierpinskiMatrix_lift_of_block (t := 2) (by norm_num) hlog_nonneg hC₀ hblk

/-- **Footnote 4 counterexample** (`main.tex` lines 312–316): the column covering `G_2` of `D_4`
is a compact `SUM`-covering containing rectangles with `b_i < a_i`, yet `χ_{G_2}(x) < 0` for
every `x < 0`, `χ_{G_2}(x) → 1 - (3 + 2√2) < 0` as `x → -∞` (rather than `+∞`), and `χ_{G_2}`
has no negative real root. -/
theorem footnote_four_counterexample :
    IsCovering .sum (kneserSierpinskiMatrix 2) (columnCovering 2) ∧
    IsCompact (columnCovering 2) ∧
    (∃ R ∈ columnCovering 2, R.cols.card < R.rows.card) ∧
    (∀ x < 0, charFun (columnCovering 2) x < 0) ∧
    Tendsto (charFun (columnCovering 2)) atBot (𝓝 (1 - (3 + 2 * Real.sqrt 2))) ∧
    (¬ ∃ r < 0, charFun (columnCovering 2) r = 0) := by
  have hcov := isCovering_sum_columnCovering 2
  have hcomp := isCompact_columnCovering (t := 2) (by norm_num)
  have hone := isOneSided_columnCovering 2
  have hlt_all : ∀ x < 0, charFun (columnCovering 2) x < 0 :=
    fun x hx ↦ charFun_lt_zero_of_isOneSided hcomp hone hx
  have hno_root : ¬ ∃ r < 0, charFun (columnCovering 2) r = 0 := by
    rintro ⟨r, hr, hzero⟩
    exact (hlt_all r hr).ne hzero
  have htend : Tendsto (charFun (columnCovering 2)) atBot (𝓝 (1 - (3 + 2 * Real.sqrt 2))) := by
    have hformula : ∀ x : ℝ, charFun (columnCovering 2) x =
        2 * (4 : ℝ) ^ x + 2 * Real.sqrt 2 * (2 : ℝ) ^ x + 1 - (3 + 2 * Real.sqrt 2) := by
      intro x
      rw [charFun_columnCovering 2 x, coveringSpectralWeight_columnCovering_two]
      have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [h4]
      ring
    rw [show charFun (columnCovering 2) = fun x : ℝ ↦
        2 * (4 : ℝ) ^ x + 2 * Real.sqrt 2 * (2 : ℝ) ^ x + 1 - (3 + 2 * Real.sqrt 2) from
      funext hformula]
    have h4lim : Tendsto (fun x : ℝ ↦ (4 : ℝ) ^ x) atBot (𝓝 0) := by
      have := tendsto_rpow_atTop_of_base_lt_one (1 / 4 : ℝ) (by norm_num) (by norm_num)
      have hcomp' := this.comp tendsto_neg_atBot_atTop
      refine hcomp'.congr fun x ↦ ?_
      rw [Function.comp_apply, one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have h2lim : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atBot (𝓝 0) := by
      have := tendsto_rpow_atTop_of_base_lt_one (1 / 2 : ℝ) (by norm_num) (by norm_num)
      have hcomp' := this.comp tendsto_neg_atBot_atTop
      refine hcomp'.congr fun x ↦ ?_
      rw [Function.comp_apply, one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
    have hsum := (((tendsto_const_nhds (x := (2 : ℝ)).mul h4lim).add
      (tendsto_const_nhds (x := 2 * Real.sqrt 2).mul h2lim)).add
      (tendsto_const_nhds (x := (1 : ℝ)))).sub (tendsto_const_nhds (x := 3 + 2 * Real.sqrt 2))
    simpa using hsum
  exact ⟨hcov, hcomp, hcomp.exists_gt, hlt_all, htend, hno_root⟩

/-! ### `t = 15` numerical verification and **Corollary 1** (`main.tex` lines 823–829) -/

private theorem binomTailSum_15_vals :
    binomTailSum 15 0 = 32768 ∧ binomTailSum 15 1 = 32767 ∧
    binomTailSum 14 1 = 16383 ∧ binomTailSum 14 2 = 16369 ∧
    binomTailSum 13 2 = 8178 ∧ binomTailSum 13 3 = 8100 ∧
    binomTailSum 12 3 = 4017 ∧ binomTailSum 12 4 = 3797 ∧
    binomTailSum 11 4 = 1816 ∧ binomTailSum 11 5 = 1486 ∧
    binomTailSum 10 5 = 638 ∧ binomTailSum 10 6 = 386 ∧
    binomTailSum 9 6 = 130 ∧ binomTailSum 9 7 = 46 ∧
    binomTailSum 8 7 = 9 ∧ binomTailSum 8 8 = 1 := by
  decide

private theorem choose_15_vals :
    Nat.choose 15 0 = 1 ∧ Nat.choose 15 1 = 15 ∧ Nat.choose 15 2 = 105 ∧
    Nat.choose 15 3 = 455 ∧ Nat.choose 15 4 = 1365 ∧ Nat.choose 15 5 = 3003 ∧
    Nat.choose 15 6 = 5005 ∧ Nat.choose 15 7 = 6435 := by
  decide

private theorem sum_Icc_0_7 (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 0 7, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  have hIcc : Finset.Icc 0 7 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

/-- `σ(F_{15}) < 442412` (`main.tex` line 825). -/
theorem coveringSpectralWeight_greedyCovering_15_lt :
    coveringSpectralWeight (greedyCovering 15) < 442412 := by
  rw [coveringSpectralWeight_greedyCovering 15]
  change (∑ k ∈ Finset.Icc 0 7, _) < 442412
  rw [sum_Icc_0_7]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := choose_15_vals
  obtain ⟨s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b⟩ :=
    binomTailSum_15_vals
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd,
    s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b]
  have ha0 : Real.sqrt (32768 : ℕ) ≤ 9050967 / 50000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb0 : Real.sqrt (32767 : ℕ) ≤ 9050829 / 50000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha1 : Real.sqrt (16383 : ℕ) ≤ 1279961 / 10000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb1 : Real.sqrt (16369 : ℕ) ≤ 639707 / 5000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha2 : Real.sqrt (8178 : ℕ) ≤ 904323 / 10000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb2 : Real.sqrt (8100 : ℕ) ≤ 90 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha3 : Real.sqrt (4017 : ℕ) ≤ 6337981 / 100000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb3 : Real.sqrt (3797 : ℕ) ≤ 6161981 / 100000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha4 : Real.sqrt (1816 : ℕ) ≤ 266341 / 6250 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb4 : Real.sqrt (1486 : ℕ) ≤ 963717 / 25000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha5 : Real.sqrt (638 : ℕ) ≤ 2525867 / 100000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb5 : Real.sqrt (386 : ℕ) ≤ 1964689 / 100000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha6 : Real.sqrt (130 : ℕ) ≤ 71261 / 6250 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb6 : Real.sqrt (46 : ℕ) ≤ 678233 / 100000 :=
    sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have ha7 : Real.sqrt (9 : ℕ) ≤ 3 := sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  have hb7 : Real.sqrt (1 : ℕ) ≤ 1 := sqrt_le_of_sq_ge (by norm_num) (by norm_num)
  norm_num at ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6 ha7 hb7 ⊢
  linarith

/-- Lower bound `442399 < σ(F_{15})`. -/
theorem coveringSpectralWeight_greedyCovering_15_gt :
    442399 < coveringSpectralWeight (greedyCovering 15) := by
  rw [coveringSpectralWeight_greedyCovering 15]
  change 442399 < (∑ k ∈ Finset.Icc 0 7, _)
  rw [sum_Icc_0_7]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := choose_15_vals
  obtain ⟨s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b⟩ :=
    binomTailSum_15_vals
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd,
    s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b]
  have ha0 : 181019 / 1000 ≤ Real.sqrt (32768 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb0 : 22627 / 125 ≤ Real.sqrt (32767 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha1 : 31999 / 250 ≤ Real.sqrt (16383 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb1 : 127941 / 1000 ≤ Real.sqrt (16369 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha2 : 11304 / 125 ≤ Real.sqrt (8178 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb2 : 90 ≤ Real.sqrt (8100 : ℕ) := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha3 : 63379 / 1000 ≤ Real.sqrt (4017 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb3 : 61619 / 1000 ≤ Real.sqrt (3797 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha4 : 21307 / 500 ≤ Real.sqrt (1816 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb4 : 9637 / 250 ≤ Real.sqrt (1486 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha5 : 12629 / 500 ≤ Real.sqrt (638 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb5 : 9823 / 500 ≤ Real.sqrt (386 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha6 : 11401 / 1000 ≤ Real.sqrt (130 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb6 : 3391 / 500 ≤ Real.sqrt (46 : ℕ) :=
    le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have ha7 : 3 ≤ Real.sqrt (9 : ℕ) := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hb7 : 1 ≤ Real.sqrt (1 : ℕ) := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  norm_num at ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 ha5 hb5 ha6 hb6 ha7 hb7 ⊢
  linarith

private theorem term_chi_neg_inv25_le {a b : ℕ} {al ua bh vb : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hal : 0 ≤ al) (hua : 1 ≤ ua) (hbh : 0 ≤ bh) (hvb : 1 ≤ vb)
    (hsq_a : al ^ 2 ≤ (a : ℝ)) (h25_a : ua ^ 25 ≤ (a : ℝ))
    (hsq_b : (b : ℝ) ≤ bh ^ 2) (h25_b : (b : ℝ) ≤ vb ^ 25) :
    (Real.sqrt (a : ℝ) * (a : ℝ) ^ (-1 / 25 : ℝ) +
      Real.sqrt (b : ℝ) * (b : ℝ) ^ (-(-1 / 25 : ℝ))) -
      (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ≤
      al * (1 / ua - 1) + bh * (vb - 1) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsqa : al ≤ Real.sqrt (a : ℝ) := le_sqrt_of_sq_le hal hsq_a
  have hsqb : Real.sqrt (b : ℝ) ≤ bh := sqrt_le_of_sq_ge hbh hsq_b
  have hroota : ua ≤ (a : ℝ) ^ (1 / 25 : ℝ) :=
    le_rpow_inv_of_pow_le (by linarith) (by norm_num : 0 < 25) h25_a
  have hrootb : (b : ℝ) ^ (1 / 25 : ℝ) ≤ vb :=
    rpow_inv_le_of_pow_ge hb_pos.le (by linarith) (by norm_num : 0 < 25) h25_b
  have ha_neg : (a : ℝ) ^ (-1 / 25 : ℝ) ≤ 1 / ua := by
    rw [show (-1 / 25 : ℝ) = -(1 / 25 : ℝ) by norm_num, Real.rpow_neg ha_pos.le, one_div ua]
    exact inv_anti₀ (by linarith) hroota
  have hb_pos_exp : (b : ℝ) ^ (-(-1 / 25 : ℝ)) ≤ vb := by
    simpa [show -(-1 / 25 : ℝ) = 1 / 25 by norm_num] using hrootb
  have h1 : Real.sqrt (a : ℝ) * ((a : ℝ) ^ (-1 / 25 : ℝ) - 1) ≤ al * (1 / ua - 1) := by
    have hdiff_le : (a : ℝ) ^ (-1 / 25 : ℝ) - 1 ≤ 1 / ua - 1 := by linarith
    have hnonpos : 1 / ua - 1 ≤ 0 := by
      have : 1 / ua ≤ 1 := (div_le_one (by linarith)).mpr hua
      linarith
    have hstep1 : Real.sqrt (a : ℝ) * ((a : ℝ) ^ (-1 / 25 : ℝ) - 1) ≤
        Real.sqrt (a : ℝ) * (1 / ua - 1) :=
      mul_le_mul_of_nonneg_left hdiff_le (Real.sqrt_nonneg _)
    have hstep2 : Real.sqrt (a : ℝ) * (1 / ua - 1) ≤ al * (1 / ua - 1) := by nlinarith
    exact hstep1.trans hstep2
  have h2 : Real.sqrt (b : ℝ) * ((b : ℝ) ^ (-(-1 / 25 : ℝ)) - 1) ≤ bh * (vb - 1) := by
    have hdiff_le : (b : ℝ) ^ (-(-1 / 25 : ℝ)) - 1 ≤ vb - 1 := by linarith
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hdiff_nonneg : 0 ≤ (b : ℝ) ^ (-(-1 / 25 : ℝ)) - 1 := by
      have := Real.one_le_rpow hb_ge1 (show (0 : ℝ) ≤ -(-1 / 25 : ℝ) by norm_num)
      linarith
    exact mul_le_mul hsqb hdiff_le hdiff_nonneg hbh
  linarith

/-- `χ_{F_{15}}(-0.04) < 0` (`main.tex` line 825). -/
theorem charFun_greedyCovering_15_neg_004 :
    charFun (greedyCovering 15) (-1 / 25 : ℝ) < 0 := by
  rw [charFun_greedyCovering 15 (-1 / 25), coveringSpectralWeight_greedyCovering 15]
  change (∑ k ∈ Finset.Icc 0 7, _) - (∑ k ∈ Finset.Icc 0 7, _) < 0
  rw [← Finset.sum_sub_distrib, sum_Icc_0_7]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := choose_15_vals
  obtain ⟨s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b⟩ :=
    binomTailSum_15_vals
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd,
    s0a, s0b, s1a, s1b, s2a, s2b, s3a, s3b, s4a, s4b, s5a, s5b, s6a, s6b, s7a, s7b,
    show 2 * 0 + 1 ≤ 15 by norm_num, show 2 * 1 + 1 ≤ 15 by norm_num,
    show 2 * 2 + 1 ≤ 15 by norm_num, show 2 * 3 + 1 ≤ 15 by norm_num,
    show 2 * 4 + 1 ≤ 15 by norm_num, show 2 * 5 + 1 ≤ 15 by norm_num,
    show 2 * 6 + 1 ≤ 15 by norm_num, show 2 * 7 + 1 ≤ 15 by norm_num, ↓reduceIte]
  have h0 := term_chi_neg_inv25_le (a := 32768) (b := 32767)
    (al := 90509 / 500) (ua := 757 / 500) (bh := 90509 / 500) (vb := 379 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := term_chi_neg_inv25_le (a := 16383) (b := 16369)
    (al := 31999 / 250) (ua := 737 / 500) (bh := 63971 / 500) (vb := 369 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := term_chi_neg_inv25_le (a := 8178) (b := 8100)
    (al := 11304 / 125) (ua := 179 / 125) (bh := 90) (vb := 717 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := term_chi_neg_inv25_le (a := 4017) (b := 3797)
    (al := 31689 / 500) (ua := 174 / 125) (bh := 3081 / 50) (vb := 174 / 125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := term_chi_neg_inv25_le (a := 1816) (b := 1486)
    (al := 21307 / 500) (ua := 27 / 20) (bh := 771 / 20) (vb := 67 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := term_chi_neg_inv25_le (a := 638) (b := 386)
    (al := 12629 / 500) (ua := 647 / 500) (bh := 2456 / 125) (vb := 127 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := term_chi_neg_inv25_le (a := 130) (b := 46)
    (al := 57 / 5) (ua := 607 / 500) (bh := 848 / 125) (vb := 583 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := term_chi_neg_inv25_le (a := 9) (b := 1)
    (al := 3) (ua := 109 / 100) (bh := 1) (vb := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith

/-- `F_{15}` is compact. -/
theorem isCompact_greedyCovering_15 : IsCompact (greedyCovering 15) :=
  ⟨-1 / 25, by norm_num, charFun_greedyCovering_15_neg_004⟩

/-- `F_{15}` is two-sided (contains the `1 × 32767` row rectangle for `u = ∅`). -/
theorem twoSided_greedyCovering_15 :
    ∃ R ∈ greedyCovering 15, R.rows.card < R.cols.card := by
  have hu : 2 * (∅ : Finset (Fin 15)).card + 1 ≤ 15 := by simp
  refine ⟨greedyRowRect 15 ∅ hu, greedyRowRect_mem_greedyCovering 15 ∅ hu, ?_⟩
  simp only [greedyRowRect_rows_card, greedyRowRect_cols_card, card_empty, Nat.sub_zero,
    Nat.zero_add, binomTailSum_15_vals.2.1]
  norm_num

/-- `λ_{F_{15}} < -0.04` (`main.tex` line 825). -/
theorem lambdaRoot_greedyCovering_15_lt : lambdaRoot (greedyCovering 15) < -1 / 25 :=
  ((charFun_lt_zero_iff isCompact_greedyCovering_15 twoSided_greedyCovering_15 (-1 / 25)).mp
    charFun_greedyCovering_15_neg_004).1

/-- `log_{2^{15}} σ(F_{15}) < 1.251` (`main.tex` line 828). -/
theorem logb_spectralWeight_greedyCovering_15_lt :
    Real.logb ((2 ^ 15 : ℕ) : ℝ) (coveringSpectralWeight (greedyCovering 15)) < 1251 / 1000 := by
  have hpos : 0 < coveringSpectralWeight (greedyCovering 15) :=
    coveringSpectralWeight_pos isCompact_greedyCovering_15.nonempty
  have hbase : (1 : ℝ) < ((2 ^ 15 : ℕ) : ℝ) := by norm_num
  rw [Real.logb_lt_iff_lt_rpow hbase hpos]
  have hlt1 : coveringSpectralWeight (greedyCovering 15) < 442412 :=
    coveringSpectralWeight_greedyCovering_15_lt
  have hlt2 : (442412 : ℝ) < ((2 ^ 15 : ℕ) : ℝ) ^ (1251 / 1000 : ℝ) := by
    have hmono : (2 : ℝ) ^ ((319 : ℝ) / 17) ≤ ((2 ^ 15 : ℕ) : ℝ) ^ (1251 / 1000 : ℝ) := by
      have heq : ((2 ^ 15 : ℕ) : ℝ) ^ (1251 / 1000 : ℝ) = (2 : ℝ) ^ (15 * (1251 / 1000 : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 15,
          ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hstrict : (442412 : ℝ) < (2 : ℝ) ^ ((319 : ℝ) / 17) := by
      have heq : (2 : ℝ) ^ ((319 : ℝ) / 17) = (2 ^ 18 : ℝ) * (2 ^ 13 : ℝ) ^ (1 / 17 : ℝ) := by
        have h1 : (2 ^ 18 : ℝ) = (2 : ℝ) ^ (18 : ℝ) := by norm_num
        have h2 : (2 ^ 13 : ℝ) = (2 : ℝ) ^ (13 : ℝ) := by norm_num
        rw [h1, h2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; norm_num
      rw [heq]
      have hlo : (442413 / 2 ^ 18 : ℝ) ≤ (2 ^ 13 : ℝ) ^ (1 / 17 : ℝ) :=
        le_rpow_inv_of_pow_le (by norm_num) (by norm_num : 0 < 17) (by norm_num)
      linarith
    exact lt_of_lt_of_le hstrict hmono
  exact hlt1.trans hlt2

/-- **Corollary 1** (`Следствие 1`, `main.tex` lines 827–829):
for every covering mode `L ∈ {SUM, OR, XOR}` (in particular `SUM`),
`L_2(D_{2^n}) ≤ C · (2^n)^{log_{2^{15}} σ(F_{15})}`. -/
theorem corol_kneserSierpinski (mode : CoveringMode) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kneserSierpinskiMatrix n) : ℝ) ≤
        C * ((2 ^ n : ℕ) : ℝ) ^
          Real.logb ((2 ^ 15 : ℕ) : ℝ) (coveringSpectralWeight (greedyCovering 15)) := by
  have hs2_lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 :=
    le_sqrt_of_sq_le (n := 2) (by norm_num) (by norm_num)
  have hs2_hi : Real.sqrt 2 ≤ 14143 / 10000 :=
    sqrt_le_of_sq_ge (n := 2) (by norm_num) (by norm_num)
  have hσG_lo : (551000 : ℝ) < coveringSpectralWeight (columnCovering 15) := by
    rw [coveringSpectralWeight_columnCovering 15]
    have hpow : ((14142 / 10000 : ℝ) + 1) ^ 15 ≤ (Real.sqrt 2 + 1) ^ 15 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 15
    linarith [show (551000 : ℝ) < ((14142 / 10000 : ℝ) + 1) ^ 15 by norm_num]
  have hσG_hi : coveringSpectralWeight (columnCovering 15) ≤ ((14143 / 10000 : ℝ) + 1) ^ 15 := by
    rw [coveringSpectralWeight_columnCovering 15]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 15
  have hσle : coveringSpectralWeight (greedyCovering 15) ≤
      coveringSpectralWeight (columnCovering 15) := by
    linarith [coveringSpectralWeight_greedyCovering_15_lt]
  have hcond : coveringSpectralWeight (columnCovering 15) /
      coveringSpectralWeight (greedyCovering 15) <
      (muCoeff (columnCovering 15)) ^ (2 * lambdaRoot (greedyCovering 15)) := by
    have hμ_pos : 0 < muCoeff (columnCovering 15) :=
      muCoeff_pos (isCompact_columnCovering (by norm_num : 1 ≤ 15)).nonempty
    have hμ_lt1 : muCoeff (columnCovering 15) < 1 :=
      muCoeff_lt_one_of_compact (isCompact_columnCovering (by norm_num : 1 ≤ 15))
    have hmono : (muCoeff (columnCovering 15)) ^ (-2 / 25 : ℝ) <
        (muCoeff (columnCovering 15)) ^ (2 * lambdaRoot (greedyCovering 15)) :=
      Real.rpow_lt_rpow_of_exponent_gt hμ_pos hμ_lt1
        (by linarith [lambdaRoot_greedyCovering_15_lt])
    refine lt_trans ?_ hmono
    have hlhs : coveringSpectralWeight (columnCovering 15) /
        coveringSpectralWeight (greedyCovering 15) ≤
        ((14143 / 10000 : ℝ) + 1) ^ 15 / 442399 := by
      exact div_le_div₀ (by positivity) hσG_hi (by norm_num)
        coveringSpectralWeight_greedyCovering_15_gt.le
    have hrhs_eq : (muCoeff (columnCovering 15)) ^ (-2 / 25 : ℝ) =
        ((Real.sqrt 2 + 1) / 2) ^ (6 / 5 : ℝ) := by
      rw [muCoeff_columnCovering 15, ← Real.rpow_natCast _ 15, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, show (15 : ℝ) * (-2 / 25 : ℝ) = -(6 / 5 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hrhs_eq]
    have hrhs_ge : (((14142 / 10000 : ℝ) + 1) / 2) ^ (6 / 5 : ℝ) ≤
        ((Real.sqrt 2 + 1) / 2) ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have hgap : ((14143 / 10000 : ℝ) + 1) ^ 15 / 442399 <
        (((14142 / 10000 : ℝ) + 1) / 2) ^ (6 / 5 : ℝ) := by
      have heq : (((14142 / 10000 : ℝ) + 1) / 2) ^ (6 / 5 : ℝ) =
          ((((14142 / 10000 : ℝ) + 1) / 2) ^ 6) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
        congr 1; norm_num
      rw [heq]
      have hmid : ((14143 / 10000 : ℝ) + 1) ^ 15 / 442399 < 125 / 100 := by norm_num
      have hmid2 : (125 / 100 : ℝ) ≤
          ((((14142 / 10000 : ℝ) + 1) / 2) ^ 6) ^ (1 / 5 : ℝ) :=
        le_rpow_inv_of_pow_le (by norm_num) (by norm_num : 0 < 5) (by norm_num)
      exact lt_of_lt_of_le hmid hmid2
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hgap hrhs_ge)
  obtain ⟨C₀, hC₀, hblk⟩ := theorem_main (isSymm_kneserSierpinskiMatrix 15)
    ((isCovering_sum_greedyCovering 15).of_sum mode) isCompact_greedyCovering_15
    twoSided_greedyCovering_15
    ((isCovering_sum_columnCovering 15).of_sum mode) (isCompact_columnCovering (by norm_num))
    (isOneSided_columnCovering 15) hσle hcond
  have hcard15 : (Fintype.card (Finset (Fin 15)) : ℝ) = ((2 ^ 15 : ℕ) : ℝ) := by
    rw [Fintype.card_finset, Fintype.card_fin]
  rw [hcard15] at hblk
  have hlog_nonneg :
      0 ≤ Real.logb ((2 ^ 15 : ℕ) : ℝ) (coveringSpectralWeight (greedyCovering 15)) :=
    Real.logb_nonneg (by norm_num) (by linarith [coveringSpectralWeight_greedyCovering_15_gt])
  exact kneserSierpinskiMatrix_lift_of_block (t := 15) (by norm_num) hlog_nonneg hC₀ hblk

/-- `BigO` form of **Corollary 1** (`SUM_2(D_{2^n}) ⪯ (2^n)^{log_{2^{15}} σ(F_{15})}`). -/
theorem corol_kneserSierpinski_isBigO :
    (fun n : ℕ ↦ (matrixComplexity .sum (kneserSierpinskiMatrix n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) ^
        Real.logb ((2 ^ 15 : ℕ) : ℝ) (coveringSpectralWeight (greedyCovering 15))) := by
  obtain ⟨C, _, hC⟩ := corol_kneserSierpinski .sum
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hC n

/-- Strict `LittleO` form of **Corollary 1** (`SUM_2(D_{2^n}) ≺ (2^n)^{1.251}`,
`main.tex` line 828). -/
theorem corol_kneserSierpinski_isLittleO :
    (fun n : ℕ ↦ (matrixComplexity .sum (kneserSierpinskiMatrix n) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) ^ (1251 / 1000 : ℝ)) := by
  set α := Real.logb ((2 ^ 15 : ℕ) : ℝ) (coveringSpectralWeight (greedyCovering 15))
  have hα_lt : α < 1251 / 1000 := logb_spectralWeight_greedyCovering_15_lt
  have hpow_o : (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) ^ α) =o[atTop]
      (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) ^ (1251 / 1000 : ℝ)) := by
    rw [isLittleO_iff_tendsto' (Eventually.of_forall fun n h0 ↦
      absurd h0 (Real.rpow_pos_of_pos (by positivity) _).ne')]
    have hq_lt1 : (2 : ℝ) ^ (α - 1251 / 1000) < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show α - 1251 / 1000 < 0 by linarith)
      simpa using this
    have hq_nonneg : 0 ≤ (2 : ℝ) ^ (α - 1251 / 1000) := Real.rpow_nonneg (by norm_num) _
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
    refine htend.congr fun n ↦ ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_sub (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (α - 1251 / 1000)) n,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  exact corol_kneserSierpinski_isBigO.trans_isLittleO hpow_o

/-- Explicit constant-factor bound `SUM_2(D_{2^n}) ≤ C · (2^n)^{1.251}` (`main.tex` abstract
and Corollary 1). -/
theorem corol_kneserSierpinski_explicit_1251 :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity .sum (kneserSierpinskiMatrix n) : ℝ) ≤
        C * ((2 ^ n : ℕ) : ℝ) ^ (1251 / 1000 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := corol_kneserSierpinski .sum
  refine ⟨C, hC, fun n ↦ (hbound n).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  refine Real.rpow_le_rpow_of_exponent_le ?_ logb_spectralWeight_greedyCovering_15_lt.le
  exact_mod_cast Nat.one_le_two_pow

/-! ### Non-vacuity witness for `theorem_main_semiring` over `ℤ` -/

private def rectToIntWeighted {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Rectangle α β) : WeightedRectangle α β ℤ where
  rows := R.rows
  cols := R.cols
  rows_nonempty := R.rows_nonempty
  cols_nonempty := R.cols_nonempty
  rowVec i := if i ∈ R.rows then 1 else 0
  colVec j := if j ∈ R.cols then 1 else 0
  rowVec_eq_zero i hi := by simp [hi]
  colVec_eq_zero j hj := by simp [hj]

private theorem isSemiringCovering_of_isCovering_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Matrix α β Bool} {F : Finset (Rectangle α β)} (hF : IsCovering .sum A F) :
    IsSemiringCovering (A.map fun b ↦ if b = true then (1 : ℤ) else 0)
      (F.toList.map rectToIntWeighted) := by
  classical
  rw [isSemiringCovering_iff]
  ext i j
  have hsum : ∀ (L : List (Rectangle α β)),
      ((L.map rectToIntWeighted).map WeightedRectangle.toMatrix).sum i j =
        (L.map fun R ↦ if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℤ) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons R Rs ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
      congr 1
      rw [WeightedRectangle.toMatrix_apply]
      unfold rectToIntWeighted
      by_cases hi : i ∈ R.rows <;> by_cases hj : j ∈ R.cols <;> simp [hi, hj]
  rw [hsum]
  have hfin : (F.toList.map fun R ↦ if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℤ) else 0).sum =
      ∑ R ∈ F, if i ∈ R.rows ∧ j ∈ R.cols then (1 : ℤ) else 0 := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList F)]
    simp [Finset.toList_toFinset]
  rw [hfin]
  have hint := (isCovering_sum_iff_int_sum A F).mp hF i j
  simpa only [Rectangle.toBoolMatrix_apply, decide_eq_true_eq, Matrix.map_apply] using hint

/-- Non-degenerate joint-hypothesis witness for `theorem_main_semiring` over `ℤ`, instantiated on
the integer-lifted `4 × 4` Kneser–Sierpiński matrix `D_4`. -/
theorem theorem_main_semiring_witness_int :
    ∃ C > 0, ∀ n : ℕ,
      (semiringComplexity
        (((kneserSierpinskiMatrix 2).map fun b ↦ if b = true then (1 : ℤ) else 0).kroneckerPow n) :
          ℝ) ≤ C * (((4 ^ n : ℕ) : ℝ)) ^ Real.logb 4 (4 + Real.sqrt 3) := by
  classical
  let A : Matrix (Finset (Fin 2)) (Finset (Fin 2)) ℤ :=
    (kneserSierpinskiMatrix 2).map fun b ↦ if b = true then (1 : ℤ) else 0
  let F : List (WeightedRectangle (Finset (Fin 2)) (Finset (Fin 2)) ℤ) :=
    (greedyCovering 2).toList.map rectToIntWeighted
  let G : List (WeightedRectangle (Finset (Fin 2)) (Finset (Fin 2)) ℤ) :=
    (columnCovering 2).toList.map rectToIntWeighted
  have hSymm : A.IsSymm := by
    ext u v
    have hs : kneserSierpinskiMatrix 2 v u = kneserSierpinskiMatrix 2 u v :=
      congrFun (congrFun (isSymm_kneserSierpinskiMatrix 2).eq u) v
    simp [A, hs]
  have hFcov : IsSemiringCovering A F :=
    isSemiringCovering_of_isCovering_sum (isCovering_sum_greedyCovering 2)
  have hGcov : IsSemiringCovering A G :=
    isSemiringCovering_of_isCovering_sum (isCovering_sum_columnCovering 2)
  have hdimsF : (F.map fun R ↦ (R.rows.card, R.cols.card)) =
      (greedyCovering 2).toList.map fun R ↦ (R.rows.card, R.cols.card) := by
    simp [F, rectToIntWeighted]
  have hdimsG : (G.map fun R ↦ (R.rows.card, R.cols.card)) =
      (columnCovering 2).toList.map fun R ↦ (R.rows.card, R.cols.card) := by
    simp [G, rectToIntWeighted]
  have hσF : semiringCoveringSpectralWeight F = coveringSpectralWeight (greedyCovering 2) := by
    rw [semiringCoveringSpectralWeight_eq_dimSpectralWeight, hdimsF,
      ← coveringSpectralWeight_eq_dimSpectralWeight]
  have hσG : semiringCoveringSpectralWeight G = coveringSpectralWeight (columnCovering 2) := by
    rw [semiringCoveringSpectralWeight_eq_dimSpectralWeight, hdimsG,
      ← coveringSpectralWeight_eq_dimSpectralWeight]
  have hχF : ∀ x, semiringCharFun F x = charFun (greedyCovering 2) x := fun x ↦ by
    rw [semiringCharFun_eq_dimCharFun, hdimsF, ← charFun_eq_dimCharFun]
  have hμG : semiringMuCoeff G = muCoeff (columnCovering 2) := by
    rw [semiringMuCoeff_eq_dimMuCoeff, hdimsG, ← muCoeff_eq_dimMuCoeff]
  have hFcomp : IsSemiringCompact F := by
    refine ⟨-3 / 10, by norm_num, ?_⟩
    rw [hχF]; exact charFun_greedyCovering_two_neg_03
  have hGone : IsSemiringOneSided G := by
    intro R hR
    obtain ⟨R₀, hR₀, rfl⟩ := List.mem_map.mp hR
    exact isOneSided_columnCovering 2 R₀ (Finset.mem_toList.mp hR₀)
  have hGgt : ∃ R ∈ G, R.cols.card < R.rows.card := by
    obtain ⟨R₀, hR₀, hlt⟩ := (isCompact_columnCovering (t := 2) (by norm_num)).exists_gt
    exact ⟨rectToIntWeighted R₀, List.mem_map.mpr ⟨R₀, Finset.mem_toList.mpr hR₀, rfl⟩, hlt⟩
  have hσle : semiringCoveringSpectralWeight F ≤ semiringCoveringSpectralWeight G := by
    rw [hσF, hσG, coveringSpectralWeight_greedyCovering_two,
      coveringSpectralWeight_columnCovering_two]
    have hs3 : Real.sqrt 3 ≤ 1733 / 1000 := sqrt_le_of_sq_ge (n := 3) (by norm_num) (by norm_num)
    have hs2 : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 :=
      le_sqrt_of_sq_le (n := 2) (by norm_num) (by norm_num)
    linarith
  have hcond : ∃ lam < 0, semiringCharFun F lam < 0 ∧
      semiringCoveringSpectralWeight G / semiringCoveringSpectralWeight F <
        (semiringMuCoeff G) ^ (2 * lam) := by
    refine ⟨-3 / 10, by norm_num, by rw [hχF]; exact charFun_greedyCovering_two_neg_03, ?_⟩
    rw [hσF, hσG, hμG, coveringSpectralWeight_columnCovering_two,
      coveringSpectralWeight_greedyCovering_two, muCoeff_columnCovering_two]
    have hs2_lo : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 :=
      le_sqrt_of_sq_le (n := 2) (by norm_num) (by norm_num)
    have hs2_hi : Real.sqrt 2 ≤ 1415 / 1000 :=
      sqrt_le_of_sq_ge (n := 2) (by norm_num) (by norm_num)
    have hs3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 :=
      le_sqrt_of_sq_le (n := 3) (by norm_num) (by norm_num)
    have hlhs : (3 + 2 * Real.sqrt 2) / (4 + Real.sqrt 3) < 6 / 5 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hrhs_eq : (4 / (3 + 2 * Real.sqrt 2)) ^ (2 * (-3 / 10 : ℝ)) =
        ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) := by
      rw [show 2 * (-3 / 10 : ℝ) = -(3 / 5 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hrhs_eq]
    have hrhs_ge : (6 / 5 : ℝ) ≤ ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) := by
      have h1 : (7 / 5 : ℝ) ^ (3 / 5 : ℝ) ≤ ((3 + 2 * Real.sqrt 2) / 4) ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      have h2 : (6 / 5 : ℝ) ≤ (7 / 5 : ℝ) ^ (3 / 5 : ℝ) := by
        have heq : (7 / 5 : ℝ) ^ (3 / 5 : ℝ) = ((343 / 125 : ℝ)) ^ (1 / 5 : ℝ) := by
          have : (343 / 125 : ℝ) = (7 / 5 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]
          congr 1; norm_num
        rw [heq]
        exact le_rpow_inv_of_pow_le (by norm_num) (by norm_num : 0 < 5) (by norm_num)
      exact h2.trans h1
    exact lt_of_lt_of_le hlhs hrhs_ge
  obtain ⟨C, hC, hbound⟩ := theorem_main_semiring hSymm hFcov hFcomp hGcov hGone hGgt hσle hcond
  have hcard4 : Fintype.card (Finset (Fin 2)) = 4 := by
    rw [Fintype.card_finset, Fintype.card_fin]; norm_num
  rw [hcard4, hσF, coveringSpectralWeight_greedyCovering_two] at hbound
  exact ⟨C, hC, fun n ↦ by simpa [A] using hbound n⟩

end Papers.arxiv_2212_01776
