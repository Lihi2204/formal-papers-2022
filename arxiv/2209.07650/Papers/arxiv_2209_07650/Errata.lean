module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2209_07650.HypothesisTesting

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2209.07650v1`)

This module records machine-checked Lean 4 counterexamples on genuine canonical carriers
(`Convexity.StdSimplex`, `multinomialMeasure`, `categoricalMeasure`, `gaussianReal`) for the six
typographical and formula discrepancies in the compiled source
`main.tex` (`arXiv:2209.07650v1`):

1. **Eq. (5) (`main.tex:174`)**: missing minus sign on the off-diagonal multinomial Pearson
   correlation `ϱ(N_l, N_j)` (`erratum_eq5_multinomial_corr`).
2. **`Eq:ExactVarH` (`main.tex:247`)**: off-diagonal trinomial factor inside Hutcheson and
   Shenton's exact finite-sample variance printed as
   `p_l^{n-a-b-1} (1 - p_l)^{a+1} (1 - p_l p_j)^b` instead of
   `p_l^{n-a-b-1} p_j^{a+1} (1 - p_l - p_j)^b` (`erratum_exactEntropyVar`).
3. **Eqs. (14)–(15) (`main.tex:213, 257–258`)**: Basharin's first-order mean and variance
   approximations mixing base-2 `ln 2` denominators with natural-log `H(p)` in nats on a
   non-extremal full-support distribution (`erratum_eq14_basharin_mean`,
   `erratum_eq15_basharin_var`).
4. **Eq. (18) (`main.tex:314`)**: off-diagonal entry of `D_p - p pᵀ` printed as `+p_l p_j`
   instead of `-p_l p_j` (`erratum_eq18_multinomial_cov_matrix`).
5. **Section 4 (`main.tex:424`)**: half-perturbed distribution `P_H` repeating the midpoint index
   `l = k/2` across both halves (`erratum_sec4_half_perturbed_overlap`,
   `erratum_sec4_half_perturbed_overwrite`).
6. **Section 5 (`main.tex:611, 628–630, 633, 640–641`)**: symmetric interval probability formula
   `2 Φ((η - μ_W)/σ_W) - 1` under `H_0 : H(p_x) = H(p_y)` with unequal sample sizes `n_x ≠ n_y`
   (`erratum_sec5_interval_prob_asymmetric`), un-absoluted bilateral `p`-value `2(1 - Φ(ϵ))`
   exceeding `1` for `ϵ < 0` (`erratum_sec5_bilateral_pvalue_neg`), and plug-in `p̂` inside the
   mean parameter `μ_{n, p̂}` causing `√n (H(p̂_n) - μ_{n, p̂_n})` to collapse asymptotically to
   `N(0, 0)` (`pluginCenteredEntropy`, `erratum_sec5_plugin_mean_degenerate`,
   `exists_erratum_sec5_plugin_mean_witness`) as well as shifting finite-sample Gaussian locations
   (`erratum_sec5_plugin_mean_finite_sample`).
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_07650

section ErrataCounterexamples

/-- Underlying weight vector `(1/2, 1/3, 1/6)` for `errataSimplex3`. -/
def errataSimplex3Weights : Fin 3 → ℝ≥0 :=
  ![1 / 2, 1 / 3, 1 / 6]

/-- Non-uniform full-support probability simplex `(1/2, 1/3, 1/6)` over `Fin 3`. -/
def errataSimplex3 : Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm errataSimplex3Weights
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    simp [Fin.sum_univ_three, errataSimplex3Weights]
    norm_num

@[simp]
private lemma errataSimplex3_0 : (errataSimplex3.weights 0 : ℝ) = 1 / 2 := by
  simp [errataSimplex3, errataSimplex3Weights]

@[simp]
private lemma errataSimplex3_1 : (errataSimplex3.weights 1 : ℝ) = 1 / 3 := by
  simp [errataSimplex3, errataSimplex3Weights]

@[simp]
private lemma errataSimplex3_2 : (errataSimplex3.weights 2 : ℝ) = 1 / 6 := by
  simp [errataSimplex3, errataSimplex3Weights]

private lemma errataSimplex3_pos (l : Fin 3) : 0 < (errataSimplex3.weights l : ℝ) := by
  fin_cases l <;> norm_num

private lemma errataSimplex3_lt_one (l : Fin 3) : (errataSimplex3.weights l : ℝ) < 1 := by
  fin_cases l <;> norm_num

private lemma errataSimplex3_ge_sixth (l : Fin 3) :
    (1 / 6 : ℝ) ≤ (errataSimplex3.weights l : ℝ) := by
  fin_cases l <;> norm_num

/-- Strict positivity `0 < H(p)` on the non-extremal simplex `errataSimplex3`. -/
theorem simplexShannonEntropy_errataSimplex3_pos :
    0 < simplexShannonEntropy errataSimplex3 := by
  have hne_dirac : ¬ ∃ l₀ : Fin 3, (errataSimplex3.weights l₀ : ℝ) = 1 := by
    rintro ⟨l₀, hl₀⟩
    linarith [errataSimplex3_lt_one l₀]
  exact lt_of_le_of_ne (simplexShannonEntropy_nonneg errataSimplex3)
    (Ne.symm ((simplexShannonEntropy_eq_zero_iff errataSimplex3).not.mpr hne_dirac))

/-- Strict upper bound `H(p) < ln 3` on the non-extremal simplex `errataSimplex3`. -/
theorem simplexShannonEntropy_errataSimplex3_lt_log_three :
    simplexShannonEntropy errataSimplex3 < Real.log 3 := by
  have hne_unif : ¬ ∀ l : Fin 3,
      (errataSimplex3.weights l : ℝ) = (Fintype.card (Fin 3) : ℝ)⁻¹ := by
    intro h
    have h0 := h 0
    rw [errataSimplex3_0, Fintype.card_fin] at h0
    norm_num at h0
  have hle := simplexShannonEntropy_le_log_card errataSimplex3
  have hne := (simplexShannonEntropy_eq_log_card_iff errataSimplex3).not.mpr hne_unif
  simpa [Fintype.card_fin] using lt_of_le_of_ne hle hne

/-! ### 1. Eq. (5) (`main.tex:174`): Missing Minus Sign on Multinomial Correlation -/

/-- Unsigned square-root ratio `√((p_l p_j) / ((1 - p_l)(1 - p_j)))` omitting the leading negative
sign of the off-diagonal multinomial Pearson correlation. -/
def printedMultinomialCorr {ι : Type*} (p : Convexity.StdSimplex ℝ≥0 ι) (l j : ι) : ℝ :=
  √(((p.weights l : ℝ) * (p.weights j : ℝ)) /
    ((1 - (p.weights l : ℝ)) * (1 - (p.weights j : ℝ))))

/-- Definitional unfolding of `printedMultinomialCorr`. -/
lemma printedMultinomialCorr_def {ι : Type*} (p : Convexity.StdSimplex ℝ≥0 ι) (l j : ι) :
    printedMultinomialCorr p l j =
      √(((p.weights l : ℝ) * (p.weights j : ℝ)) /
        ((1 - (p.weights l : ℝ)) * (1 - (p.weights j : ℝ)))) := rfl

/-- On `p = (1/2, 1/3, 1/6)` over `Fin 3` and any positive sample size `n > 0`, the true
off-diagonal Pearson correlation between multinomial cell counts `0` and `1` equals `-√(1/2) < 0`
and is strictly less than (hence unequal to) `printedMultinomialCorr errataSimplex3 0 1`. -/
theorem erratum_eq5_multinomial_corr {n : ℕ} (hn : 0 < n) :
    cov[fun k : Fin 3 → ℕ ↦ (k 0 : ℝ), fun k : Fin 3 → ℕ ↦ (k 1 : ℝ);
        multinomialMeasure n errataSimplex3] /
      √(Var[fun k : Fin 3 → ℕ ↦ (k 0 : ℝ); multinomialMeasure n errataSimplex3] *
        Var[fun k : Fin 3 → ℕ ↦ (k 1 : ℝ); multinomialMeasure n errataSimplex3]) <
      printedMultinomialCorr errataSimplex3 0 1 ∧
    cov[fun k : Fin 3 → ℕ ↦ (k 0 : ℝ), fun k : Fin 3 → ℕ ↦ (k 1 : ℝ);
        multinomialMeasure n errataSimplex3] /
      √(Var[fun k : Fin 3 → ℕ ↦ (k 0 : ℝ); multinomialMeasure n errataSimplex3] *
        Var[fun k : Fin 3 → ℕ ↦ (k 1 : ℝ); multinomialMeasure n errataSimplex3]) ≠
      printedMultinomialCorr errataSimplex3 0 1 := by
  have htrue := multinomialCount_corr_of_ne hn errataSimplex3 (by decide : (0 : Fin 3) ≠ 1)
    (errataSimplex3_pos 0) (errataSimplex3_lt_one 0)
    (errataSimplex3_pos 1) (errataSimplex3_lt_one 1)
  have hpos : 0 < printedMultinomialCorr errataSimplex3 0 1 := by
    rw [printedMultinomialCorr_def]
    exact Real.sqrt_pos.mpr (by norm_num)
  rw [htrue, ← printedMultinomialCorr_def]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. `Eq:ExactVarH` (`main.tex:247`): Misprinted Trinomial Factor in Exact Variance -/

/-- Candidate finite-sample entropy variance formula replacing the off-diagonal trinomial factor
`p_l^{n-a-b-1} p_j^{a+1} (1 - p_l - p_j)^b` by
`p_l^{n-a-b-1} (1 - p_l)^{a+1} (1 - p_l p_j)^b`. -/
def printedExactEntropyVar {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  (∑ a ∈ Finset.range (n - 1),
      ((n - 1).choose a : ℝ) *
        (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
        ∑ b ∈ Finset.Icc (a + 1) (n - 1),
          ((n - 1).choose b : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ (n - b) * (1 - (p.weights l : ℝ)) ^ b) *
            Real.log (((n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) ^ 2) -
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      ∑ b ∈ Finset.range (n - 2),
        ((n - 2).choose b : ℝ) *
          ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
            ((n - b - 2).choose a : ℝ) *
              (∑ x ∈ (Finset.univ : Finset ι).offDiag,
                (p.weights x.1 : ℝ) ^ (n - a - b - 1) *
                  (1 - (p.weights x.1 : ℝ)) ^ (a + 1) *
                  (1 - (p.weights x.1 : ℝ) * (p.weights x.2 : ℝ)) ^ b) *
              Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2

/-- Definitional unfolding of `printedExactEntropyVar`. -/
lemma printedExactEntropyVar_def {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    printedExactEntropyVar n p =
      (∑ a ∈ Finset.range (n - 1),
          ((n - 1).choose a : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
            ∑ b ∈ Finset.Icc (a + 1) (n - 1),
              ((n - 1).choose b : ℝ) *
                (∑ l : ι, (p.weights l : ℝ) ^ (n - b) * (1 - (p.weights l : ℝ)) ^ b) *
                Real.log (((n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) ^ 2) -
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ∑ b ∈ Finset.range (n - 2),
            ((n - 2).choose b : ℝ) *
              ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
                ((n - b - 2).choose a : ℝ) *
                  (∑ x ∈ (Finset.univ : Finset ι).offDiag,
                    (p.weights x.1 : ℝ) ^ (n - a - b - 1) *
                      (1 - (p.weights x.1 : ℝ)) ^ (a + 1) *
                      (1 - (p.weights x.1 : ℝ) * (p.weights x.2 : ℝ)) ^ b) *
                  Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 := rfl

/-- For sample size `n = 3` and `p = (1/2, 1/3, 1/6)` on `Fin 3`, the difference
`Var[H(p̂); multinomialMeasure 3 p] - printedExactEntropyVar 3 p` equals `(4 / 27) * (ln 2)^2 > 0`,
so `printedExactEntropyVar 3 p` strictly underestimates the true finite-sample variance. -/
theorem erratum_exactEntropyVar :
    printedExactEntropyVar 3 errataSimplex3 <
      Var[fun k : Fin 3 → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq 3 k);
        multinomialMeasure 3 errataSimplex3] ∧
    printedExactEntropyVar 3 errataSimplex3 ≠
      Var[fun k : Fin 3 → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq 3 k);
        multinomialMeasure 3 errataSimplex3] := by
  rw [variance_finiteShannonEntropy_multinomialFreq 3 errataSimplex3,
    exactEntropyVar_def, printedExactEntropyVar_def]
  simp only [Nat.reduceSub, Nat.reduceDiv, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, pow_zero, mul_one, Nat.cast_ofNat,
    div_one]
  have hoff_true :
      (∑ x ∈ (Finset.univ : Finset (Fin 3)).offDiag,
        (errataSimplex3.weights x.1 : ℝ) ^ 2 * (errataSimplex3.weights x.2 : ℝ)) =
      2 / 9 := by
    have hsum :
        (∑ l : Fin 3,
          (errataSimplex3.weights l : ℝ) ^ 2 * (errataSimplex3.weights l : ℝ)) +
        (∑ x ∈ (Finset.univ : Finset (Fin 3)).offDiag,
          (errataSimplex3.weights x.1 : ℝ) ^ 2 * (errataSimplex3.weights x.2 : ℝ)) =
        ∑ l : Fin 3, ∑ j : Fin 3,
          (errataSimplex3.weights l : ℝ) ^ 2 * (errataSimplex3.weights j : ℝ) := by
      classical
      rw [← Fintype.sum_prod_type' (fun l j : Fin 3 ↦
            (errataSimplex3.weights l : ℝ) ^ 2 * (errataSimplex3.weights j : ℝ)),
        ← Finset.univ_product_univ,
        ← Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))
          (fun x ↦ x.1 = x.2)]
      congr 1
    simp only [Fin.sum_univ_three, errataSimplex3_0, errataSimplex3_1, errataSimplex3_2] at hsum
    norm_num at hsum
    linarith
  have hoff_printed :
      (∑ x ∈ (Finset.univ : Finset (Fin 3)).offDiag,
        (errataSimplex3.weights x.1 : ℝ) ^ 2 * (1 - (errataSimplex3.weights x.1 : ℝ))) =
      4 / 9 := by
    have hsum :
        (∑ l : Fin 3,
          (errataSimplex3.weights l : ℝ) ^ 2 * (1 - (errataSimplex3.weights l : ℝ))) +
        (∑ x ∈ (Finset.univ : Finset (Fin 3)).offDiag,
          (errataSimplex3.weights x.1 : ℝ) ^ 2 * (1 - (errataSimplex3.weights x.1 : ℝ))) =
        ∑ l : Fin 3, ∑ _ : Fin 3,
          (errataSimplex3.weights l : ℝ) ^ 2 * (1 - (errataSimplex3.weights l : ℝ)) := by
      classical
      rw [← Fintype.sum_prod_type' (fun l _ : Fin 3 ↦
            (errataSimplex3.weights l : ℝ) ^ 2 * (1 - (errataSimplex3.weights l : ℝ))),
        ← Finset.univ_product_univ,
        ← Finset.sum_filter_add_sum_filter_not
          ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))
          (fun x ↦ x.1 = x.2)]
      congr 1
    simp only [Fin.sum_univ_three, errataSimplex3_0, errataSimplex3_1, errataSimplex3_2] at hsum
    norm_num at hsum
    linarith
  rw [hoff_true, hoff_printed]
  have hlog2_sq_pos : 0 < Real.log 2 ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Eqs. (14)–(15) (`main.tex:213, 257–258`): Mixed Base-2 and Natural-Log Basharin -/

/-- First-order mean expression `H(p) - (k - 1) / (2 * n * ln 2)` mixing natural-logarithm Shannon
entropy `H(p)` in nats with the base-2 denominator `2 * n * ln 2`. -/
def printedBasharinMean {ι : Type*} [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) * Real.log 2)

/-- Definitional unfolding of `printedBasharinMean`. -/
lemma printedBasharinMean_def {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    printedBasharinMean n p =
      simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ) * Real.log 2) := rfl

/-- First-order variance expression `((∑_l p_l (ln p_l / ln 2)^2) - H(p)^2) / n` mixing squared
log-probabilities in bits² with `H(p)^2` in nats². -/
def printedBasharinVar {ι : Type*} [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  ((∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) / Real.log 2) ^ 2) -
    simplexShannonEntropy p ^ 2) / (n : ℝ)

/-- Definitional unfolding of `printedBasharinVar`. -/
lemma printedBasharinVar_def {ι : Type*} [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    printedBasharinVar n p =
      ((∑ l : ι, (p.weights l : ℝ) * (Real.log (p.weights l : ℝ) / Real.log 2) ^ 2) -
        simplexShannonEntropy p ^ 2) / (n : ℝ) := rfl

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) h2e

/-- On the non-extremal full-support simplex `errataSimplex3` (`0 < H(p) < ln 3`) and every sample
size `n > 0`, `printedBasharinMean n errataSimplex3` is strictly less than (and unequal to) both
`basharinMeanNat n errataSimplex3` and `basharinMeanBits n errataSimplex3`. -/
theorem erratum_eq14_basharin_mean {n : ℕ} (hn : 0 < n) :
    0 < simplexShannonEntropy errataSimplex3 ∧
    simplexShannonEntropy errataSimplex3 < Real.log 3 ∧
    printedBasharinMean n errataSimplex3 < basharinMeanNat n errataSimplex3 ∧
    printedBasharinMean n errataSimplex3 < basharinMeanBits n errataSimplex3 ∧
    printedBasharinMean n errataSimplex3 ≠ basharinMeanNat n errataSimplex3 ∧
    printedBasharinMean n errataSimplex3 ≠ basharinMeanBits n errataSimplex3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  have hHp_pos : 0 < simplexShannonEntropy errataSimplex3 :=
    simplexShannonEntropy_errataSimplex3_pos
  have hHp_lt : simplexShannonEntropy errataSimplex3 < Real.log 3 :=
    simplexShannonEntropy_errataSimplex3_lt_log_three
  have hlt_nat : printedBasharinMean n errataSimplex3 < basharinMeanNat n errataSimplex3 := by
    rw [printedBasharinMean_def, basharinMeanNat_def, Fintype.card_fin]
    have hden_lt : 2 * (n : ℝ) * Real.log 2 < 2 * (n : ℝ) := by nlinarith
    have hdiv_lt : (((3 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) <
        (((3 : ℕ) : ℝ) - 1) / (2 * (n : ℝ) * Real.log 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lt
    linarith
  have hlt_bits : printedBasharinMean n errataSimplex3 < basharinMeanBits n errataSimplex3 := by
    rw [printedBasharinMean_def, basharinMeanBits_def]
    have hH_lt : simplexShannonEntropy errataSimplex3 <
        simplexShannonEntropy errataSimplex3 / Real.log 2 := by
      rw [lt_div_iff₀ hlog2_pos]
      nlinarith
    linarith
  exact ⟨hHp_pos, hHp_lt, hlt_nat, hlt_bits, hlt_nat.ne, hlt_bits.ne⟩

/-- On the non-extremal full-support simplex `errataSimplex3` (`0 < H(p) < ln 3`) and every sample
size `n > 0`, `printedBasharinVar n errataSimplex3` strictly exceeds (and is unequal to) both
`basharinVarNat n errataSimplex3` and `basharinVarBits n errataSimplex3`. -/
theorem erratum_eq15_basharin_var {n : ℕ} (hn : 0 < n) :
    0 < simplexShannonEntropy errataSimplex3 ∧
    simplexShannonEntropy errataSimplex3 < Real.log 3 ∧
    basharinVarNat n errataSimplex3 < printedBasharinVar n errataSimplex3 ∧
    basharinVarBits n errataSimplex3 < printedBasharinVar n errataSimplex3 ∧
    printedBasharinVar n errataSimplex3 ≠ basharinVarNat n errataSimplex3 ∧
    printedBasharinVar n errataSimplex3 ≠ basharinVarBits n errataSimplex3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  have hlog2_sq_pos : 0 < Real.log 2 ^ 2 := sq_pos_of_pos hlog2_pos
  have hlog2_sq_lt : Real.log 2 ^ 2 < 1 := by nlinarith
  have hHp_pos : 0 < simplexShannonEntropy errataSimplex3 :=
    simplexShannonEntropy_errataSimplex3_pos
  have hHp_lt : simplexShannonEntropy errataSimplex3 < Real.log 3 :=
    simplexShannonEntropy_errataSimplex3_lt_log_three
  let S : ℝ := ∑ l : Fin 3,
    (errataSimplex3.weights l : ℝ) * Real.log (errataSimplex3.weights l : ℝ) ^ 2
  have hS_div :
      (∑ l : Fin 3, (errataSimplex3.weights l : ℝ) *
        (Real.log (errataSimplex3.weights l : ℝ) / Real.log 2) ^ 2) =
      S / Real.log 2 ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [Fin.sum_univ_three, errataSimplex3_0, errataSimplex3_1, errataSimplex3_2]
    have h0 : 0 < (1 / 2 : ℝ) * Real.log (1 / 2) ^ 2 := by
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hlog_half, neg_sq]
      exact mul_pos (by norm_num) hlog2_sq_pos
    have h1 : 0 ≤ (1 / 3 : ℝ) * Real.log (1 / 3) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 6 : ℝ) * Real.log (1 / 6) ^ 2 := by positivity
    linarith
  have hlt_nat : basharinVarNat n errataSimplex3 < printedBasharinVar n errataSimplex3 := by
    rw [basharinVarNat_def, printedBasharinVar_def, hS_div]
    change (S - simplexShannonEntropy errataSimplex3 ^ 2) / (n : ℝ) <
      (S / Real.log 2 ^ 2 - simplexShannonEntropy errataSimplex3 ^ 2) / (n : ℝ)
    refine div_lt_div_of_pos_right ?_ hn_pos
    have hS_lt : S < S / Real.log 2 ^ 2 := by
      rw [lt_div_iff₀ hlog2_sq_pos]
      nlinarith
    linarith
  have hlt_bits : basharinVarBits n errataSimplex3 < printedBasharinVar n errataSimplex3 := by
    rw [basharinVarBits_def, printedBasharinVar_def]
    refine div_lt_div_of_pos_right ?_ hn_pos
    have hH_sq_lt : simplexShannonEntropy errataSimplex3 ^ 2 <
        (simplexShannonEntropy errataSimplex3 / Real.log 2) ^ 2 := by
      rw [div_pow, lt_div_iff₀ hlog2_sq_pos]
      have hHp_sq_pos : 0 < simplexShannonEntropy errataSimplex3 ^ 2 := sq_pos_of_pos hHp_pos
      nlinarith
    linarith
  exact ⟨hHp_pos, hHp_lt, hlt_nat, hlt_bits, hlt_nat.ne', hlt_bits.ne'⟩

/-! ### 4. Eq. (18) (`main.tex:314`): Missing Minus Sign on Off-Diagonal Multinomial Covariance -/

/-- Candidate multinomial covariance matrix entry assigning `+p_l p_j` (without a minus sign) to
off-diagonal pairs `l ≠ j` and `p_l (1 - p_l)` on the diagonal. -/
def printedMultinomialCovMatrix {ι : Type*} [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (l j : ι) : ℝ :=
  if l = j then (p.weights l : ℝ) * (1 - (p.weights l : ℝ))
  else (p.weights l : ℝ) * (p.weights j : ℝ)

/-- Definitional unfolding of `printedMultinomialCovMatrix`. -/
lemma printedMultinomialCovMatrix_def {ι : Type*} [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (l j : ι) :
    printedMultinomialCovMatrix p l j =
      if l = j then (p.weights l : ℝ) * (1 - (p.weights l : ℝ))
      else (p.weights l : ℝ) * (p.weights j : ℝ) := rfl

/-- On `p = (1/2, 1/3, 1/6)` over `Fin 3`, the true off-diagonal covariance matrix entry
`(D_p - p pᵀ)_{0,1} = -1/6 < 0` is strictly less than and unequal to
`printedMultinomialCovMatrix errataSimplex3 0 1 = 1/6`. -/
theorem erratum_eq18_multinomial_cov_matrix :
    multinomialCovMatrix errataSimplex3 0 1 <
      printedMultinomialCovMatrix errataSimplex3 0 1 ∧
    multinomialCovMatrix errataSimplex3 0 1 ≠
      printedMultinomialCovMatrix errataSimplex3 0 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [multinomialCovMatrix_offDiag errataSimplex3 h01, printedMultinomialCovMatrix_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h h01, errataSimplex3_0, errataSimplex3_1]
  constructor <;> norm_num

/-! ### 5. Section 4 (`main.tex:424`): Overlapping Midpoint Index `ℓ = k/2` in `P_H` -/

/-- For any even support size `k = 2 * m` (`0 < m`) and perturbation `0 < ε`, summing `1/k - ε`
over `ℓ ∈ {1, ..., m}` and `1/k + ε` over the overlapping midpoint range `ℓ ∈ {m, ..., 2m}` yields
`1 + 1/(2m) + ε > 1`, failing probability normalization. -/
theorem erratum_sec4_half_perturbed_overlap {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    1 < (∑ _ ∈ Finset.Icc 1 m, (((2 * m : ℕ) : ℝ)⁻¹ - ε)) +
        (∑ _ ∈ Finset.Icc m (2 * m), (((2 * m : ℕ) : ℝ)⁻¹ + ε)) ∧
    (∑ _ ∈ Finset.Icc 1 m, (((2 * m : ℕ) : ℝ)⁻¹ - ε)) +
        (∑ _ ∈ Finset.Icc m (2 * m), (((2 * m : ℕ) : ℝ)⁻¹ + ε)) ≠ 1 := by
  have hc1 : (Finset.Icc 1 m).card = m := by simp
  have hc2 : (Finset.Icc m (2 * m)).card = m + 1 := by
    simp
    omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum :
      (∑ _ ∈ Finset.Icc 1 m, (((2 * m : ℕ) : ℝ)⁻¹ - ε)) +
        (∑ _ ∈ Finset.Icc m (2 * m), (((2 * m : ℕ) : ℝ)⁻¹ + ε)) =
      1 + ((2 * m : ℕ) : ℝ)⁻¹ + ε := by
    rw [Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [hsum]
  have hinv_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ)⁻¹ := by positivity
  exact ⟨by linarith, by linarith⟩

/-- For any even support size `k = 2 * m` (`0 < m`) and perturbation `0 < ε`, assigning
`1/(2m) - ε` to `ℓ < m` and `1/(2m) + ε` to `m ≤ ℓ` on `{1, ..., 2m}` (overwriting the midpoint
index `m`) yields total mass `1 + 2 * ε > 1`. -/
theorem erratum_sec4_half_perturbed_overwrite {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    1 < (∑ ℓ ∈ Finset.Icc 1 (2 * m),
        if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) ∧
    (∑ ℓ ∈ Finset.Icc 1 (2 * m),
        if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) ≠ 1 := by
  have hsplit : Finset.Icc 1 (2 * m) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (2 * m) := by
    ext ℓ
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (2 * m)) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : (∑ ℓ ∈ Finset.Icc 1 (m - 1),
      if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) =
      ((m - 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ)⁻¹ - ε) := by
    have hite : ∀ ℓ ∈ Finset.Icc 1 (m - 1),
        (if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) =
        ((2 * m : ℕ) : ℝ)⁻¹ - ε := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl hite, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hhigh : (∑ ℓ ∈ Finset.Icc m (2 * m),
      if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) =
      ((m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ)⁻¹ + ε) := by
    have hite : ∀ ℓ ∈ Finset.Icc m (2 * m),
        (if ℓ < m then ((2 * m : ℕ) : ℝ)⁻¹ - ε else ((2 * m : ℕ) : ℝ)⁻¹ + ε) =
        ((2 * m : ℕ) : ℝ)⁻¹ + ε := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      split_ifs <;> first | rfl | omega
    rw [Finset.sum_congr rfl hite, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hc : 2 * m + 1 - m = m + 1 := by omega
    rw [hc]
  have hm1R : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum :
      ((m - 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ)⁻¹ - ε) +
        ((m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ)⁻¹ + ε) = 1 + 2 * ε := by
    rw [hm1R]
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [hlow, hhigh, hsum]
  exact ⟨by linarith, by linarith⟩

/-! ### 6. Section 5 (`main.tex:611, 628–630, 633, 640–641`): Hypothesis Testing Formulas -/

/-- Symmetric Gaussian interval expression `2 Φ((η - μ_W) / √v_W) - 1`, which omits the second
term `Φ((η + μ_W) / √v_W)` and equals `Pr(|W| ≤ η)` only when `μ_W = 0`. -/
def printedTwoSampleGaussianIntervalProb (μW : ℝ) (vW : ℝ≥0) (η : ℝ) : ℝ :=
  2 * ProbabilityTheory.cdf (gaussianReal 0 1) ((η - μW) / √(vW : ℝ)) - 1

/-- Definitional unfolding of `printedTwoSampleGaussianIntervalProb`. -/
lemma printedTwoSampleGaussianIntervalProb_def (μW : ℝ) (vW : ℝ≥0) (η : ℝ) :
    printedTwoSampleGaussianIntervalProb μW vW η =
      2 * ProbabilityTheory.cdf (gaussianReal 0 1) ((η - μW) / √(vW : ℝ)) - 1 := rfl

/-- Un-absoluted two-sided Gaussian tail expression `2(1 - Φ(ε))`, omitting the absolute value
around `ε`. -/
def printedTwoSampleBilateralPValue (ε : ℝ) : ℝ :=
  2 * (1 - ProbabilityTheory.cdf (gaussianReal 0 1) ε)

/-- Definitional unfolding of `printedTwoSampleBilateralPValue`. -/
lemma printedTwoSampleBilateralPValue_def (ε : ℝ) :
    printedTwoSampleBilateralPValue ε =
      2 * (1 - ProbabilityTheory.cdf (gaussianReal 0 1) ε) := rfl

/-- Under equal population entropies `H(px) = H(py)` on the full-support non-extremal simplex
`px = py = errataSimplex3` (`0 < H(px) < ln 3`) with unequal sample sizes `nx = 4`, `ny = 8`, and
half-width `η = 1`, the bias-corrected mean difference `μ_W = twoSampleCorrectedMean 4 px 8 py` is
strictly negative while `v_W = twoSampleEntropyVarNNReal 4 px 8 py ≠ 0`, so the true Gaussian
interval probability `twoSampleGaussianIntervalProb μ_W v_W 1` is strictly less than (and unequal
to) `printedTwoSampleGaussianIntervalProb μ_W v_W 1`. -/
theorem erratum_sec5_interval_prob_asymmetric :
    let px : Convexity.StdSimplex ℝ≥0 (Fin 3) := errataSimplex3
    let py : Convexity.StdSimplex ℝ≥0 (Fin 3) := errataSimplex3
    0 < simplexShannonEntropy px ∧
    simplexShannonEntropy px < Real.log 3 ∧
    simplexShannonEntropy px = simplexShannonEntropy py ∧
    twoSampleCorrectedMean 4 px 8 py < 0 ∧
    twoSampleCorrectedMean 4 px 8 py ≠ 0 ∧
    twoSampleEntropyVarNNReal 4 px 8 py ≠ 0 ∧
    twoSampleGaussianIntervalProb (twoSampleCorrectedMean 4 px 8 py)
        (twoSampleEntropyVarNNReal 4 px 8 py) 1 <
      printedTwoSampleGaussianIntervalProb (twoSampleCorrectedMean 4 px 8 py)
        (twoSampleEntropyVarNNReal 4 px 8 py) 1 ∧
    printedTwoSampleGaussianIntervalProb (twoSampleCorrectedMean 4 px 8 py)
        (twoSampleEntropyVarNNReal 4 px 8 py) 1 ≠
      twoSampleGaussianIntervalProb (twoSampleCorrectedMean 4 px 8 py)
        (twoSampleEntropyVarNNReal 4 px 8 py) 1 := by
  intro px py
  have hHp_pos : 0 < simplexShannonEntropy px := simplexShannonEntropy_errataSimplex3_pos
  have hHp_lt : simplexShannonEntropy px < Real.log 3 :=
    simplexShannonEntropy_errataSimplex3_lt_log_three
  have hmean_val : twoSampleCorrectedMean 4 px 8 py = -637 / 3072 := by
    dsimp only [px, py]
    rw [twoSampleCorrectedMean_def, correctedEntropyMean_def, correctedEntropyMean_def]
    simp only [Fin.sum_univ_three, errataSimplex3_0, errataSimplex3_1, errataSimplex3_2,
      Fintype.card_fin]
    ring
  have hmean_lt : twoSampleCorrectedMean 4 px 8 py < 0 := by
    rw [hmean_val]
    norm_num
  have hrate_pos : 0 < asymptoticEntropyRateVar errataSimplex3 :=
    asymptoticEntropyRateVar_pos_of_pos_of_ne (l := 0) (j := 1)
      (errataSimplex3_pos 0) (errataSimplex3_pos 1)
      (by rw [errataSimplex3_0, errataSimplex3_1]; norm_num)
  have hvW_pos : 0 < (twoSampleEntropyVarNNReal 4 px 8 py : ℝ) := by
    dsimp only [px, py]
    rw [coe_twoSampleEntropyVarNNReal, twoSampleEntropyVar_def, asymptoticEntropyVar_def,
      asymptoticEntropyVar_def]
    exact add_pos (div_pos hrate_pos (by norm_num)) (div_pos hrate_pos (by norm_num))
  have hvW_ne : twoSampleEntropyVarNNReal 4 px 8 py ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact hvW_pos.ne'
  let μW : ℝ := twoSampleCorrectedMean 4 px 8 py
  let vW : ℝ≥0 := twoSampleEntropyVarNNReal 4 px 8 py
  have hprob_lt : twoSampleGaussianIntervalProb μW vW 1 <
      printedTwoSampleGaussianIntervalProb μW vW 1 := by
    rw [twoSampleGaussianIntervalProb_eq_cdf μW hvW_ne (by norm_num : (0 : ℝ) ≤ 1),
      printedTwoSampleGaussianIntervalProb_def]
    have hsqrt_pos : 0 < √(vW : ℝ) := Real.sqrt_pos.mpr hvW_pos
    have harg_lt : (1 + μW) / √(vW : ℝ) < (1 - μW) / √(vW : ℝ) :=
      div_lt_div_of_pos_right (by dsimp only [μW]; linarith) hsqrt_pos
    have hcdf_lt :
        ProbabilityTheory.cdf (gaussianReal 0 1) ((1 + μW) / √(vW : ℝ)) <
          ProbabilityTheory.cdf (gaussianReal 0 1) ((1 - μW) / √(vW : ℝ)) :=
      TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero harg_lt
    linarith
  exact ⟨hHp_pos, hHp_lt, rfl, hmean_lt, hmean_lt.ne, hvW_ne, hprob_lt, hprob_lt.ne'⟩

/-- For any negative test statistic `ε < 0`, `printedTwoSampleBilateralPValue ε = 2(1 - Φ(ε))`
strictly exceeds `1` (hence is not a valid `p`-value) and strictly exceeds
`twoSampleBilateralPValue ε = 2(1 - Φ(|ε|)) ≤ 1`. -/
theorem erratum_sec5_bilateral_pvalue_neg {ε : ℝ} (hε : ε < 0) :
    1 < printedTwoSampleBilateralPValue ε ∧
    twoSampleBilateralPValue ε < printedTwoSampleBilateralPValue ε ∧
    printedTwoSampleBilateralPValue ε ≠ twoSampleBilateralPValue ε := by
  have hlt : ProbabilityTheory.cdf (gaussianReal 0 1) ε < 1 / 2 := by
    have h0 : ProbabilityTheory.cdf (gaussianReal 0 1) 0 = 1 / 2 :=
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
    rw [← h0]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hε
  have hgt1 : 1 < printedTwoSampleBilateralPValue ε := by
    rw [printedTwoSampleBilateralPValue_def]
    linarith
  have hle1 : twoSampleBilateralPValue ε ≤ 1 := twoSampleBilateralPValue_le_one ε
  exact ⟨hgt1, by linarith, by linarith⟩

/-- Empirical category counts over `Finset.range n` partition the `n` sample indices and sum to
`n`. -/
theorem sum_empiricalCounts_range {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (X : ℕ → Ω → ι) (ω : Ω) :
    ∑ l : ι, ((Finset.range n).filter fun m ↦ X m ω = l).card = n := by
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun l : ι ↦
        (Finset.range n).filter fun m ↦ X m ω = l) = Finset.range n := by
      ext m
      simp
    rw [hunion, Finset.card_range]
  · intro l₁ _ l₂ _ hne
    exact Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
      hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)

/-- Rescaled empirical Shannon entropy centered at the plug-in bias-corrected mean parameter
`μ_{n, p̂_n}`: equals `0` when `n = 0`, and `√n * (H(p̂_n) - correctedEntropyMean n p̂_n)` when
`0 < n`, where `p̂_n` is the empirical count simplex of the first `n` observations `X m ω` on
`Fin 3`. -/
def pluginCenteredEntropy {Ω : Type*} (n : ℕ) (X : ℕ → Ω → Fin 3) (ω : Ω) : ℝ :=
  if hn : 0 < n then
    let phat : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
      countSimplex hn (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)
        (sum_empiricalCounts_range n X ω)
    √(n : ℝ) * (simplexShannonEntropy phat - correctedEntropyMean n phat)
  else 0

/-- Definitional unfolding of `pluginCenteredEntropy`. -/
theorem pluginCenteredEntropy_def {Ω : Type*} (n : ℕ) (X : ℕ → Ω → Fin 3) (ω : Ω) :
    pluginCenteredEntropy n X ω =
      if hn : 0 < n then
        let phat : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
          countSimplex hn (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)
            (sum_empiricalCounts_range n X ω)
        √(n : ℝ) * (simplexShannonEntropy phat - correctedEntropyMean n phat)
      else 0 := rfl

private lemma abs_pluginCenteredEntropy_le_of_freq_ge {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (X : ℕ → Ω → Fin 3) (ω : Ω)
    (hge : ∀ l : Fin 3,
      (1 / 12 : ℝ) ≤
        multinomialFreq n (fun j ↦ ((Finset.range n).filter fun m ↦ X m ω = j).card) l) :
    |pluginCenteredEntropy n X ω| ≤ 506 / √(n : ℝ) := by
  rw [pluginCenteredEntropy_def, dite_eq_left hn]
  set phat : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    countSimplex hn (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)
      (sum_empiricalCounts_range n X ω)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hw_ge : ∀ l : Fin 3, (1 / 12 : ℝ) ≤ (phat.weights l : ℝ) := by
    intro l
    simpa [phat] using hge l
  have hinv_nonneg : ∀ l : Fin 3, 0 ≤ (phat.weights l : ℝ)⁻¹ :=
    fun l ↦ inv_nonneg.mpr (phat.weights l).coe_nonneg
  have hinv_le : ∀ l : Fin 3, (phat.weights l : ℝ)⁻¹ ≤ 12 := by
    intro l
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 12) (hw_ge l)
    norm_num at h
    exact h
  have hsum_inv_nonneg : 0 ≤ ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹ :=
    Finset.sum_nonneg fun l _ ↦ hinv_nonneg l
  have hsum_inv_le : ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹ ≤ 36 := by
    rw [Fin.sum_univ_three]
    linarith [hinv_le 0, hinv_le 1, hinv_le 2]
  have hterm3_abs : ∀ l : Fin 3,
      |(phat.weights l : ℝ)⁻¹ - (phat.weights l : ℝ)⁻¹ ^ 2| ≤ 156 := by
    intro l
    have h0 := hinv_nonneg l
    have h12 := hinv_le l
    have hsq : (phat.weights l : ℝ)⁻¹ ^ 2 ≤ 144 := by nlinarith
    rw [abs_le]
    exact ⟨by linarith, by nlinarith⟩
  have hsum3_abs :
      |∑ l : Fin 3, ((phat.weights l : ℝ)⁻¹ - (phat.weights l : ℝ)⁻¹ ^ 2)| ≤ 468 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hterm3_abs 0, hterm3_abs 1, hterm3_abs 2]
  have hcancel :
      simplexShannonEntropy phat - correctedEntropyMean n phat =
        1 / (n : ℝ) - (1 - ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2) -
          (∑ l : Fin 3, ((phat.weights l : ℝ)⁻¹ - (phat.weights l : ℝ)⁻¹ ^ 2)) /
            (12 * (n : ℝ) ^ 3) := by
    rw [correctedEntropyMean_def, Fintype.card_fin]
    have h2 : (((3 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
      norm_num
    rw [h2]
    ring
  have hn_le2 : (n : ℝ) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
  have hn_le3 : (n : ℝ) ≤ 12 * (n : ℝ) ^ 3 := by nlinarith
  have hb1 : |(1 : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    rw [abs_of_pos (by positivity)]
  have hb2 :
      |(1 - ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2)| ≤ 37 / (n : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * (n : ℝ) ^ 2)]
    have hnum : |1 - ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹| ≤ 37 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hn_pos hn_le2)
  have hb3 :
      |(∑ l : Fin 3, ((phat.weights l : ℝ)⁻¹ - (phat.weights l : ℝ)⁻¹ ^ 2)) /
          (12 * (n : ℝ) ^ 3)| ≤ 468 / (n : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * (n : ℝ) ^ 3)]
    exact (div_le_div_of_nonneg_right hsum3_abs (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) hn_pos hn_le3)
  have hdiff_le : |simplexShannonEntropy phat - correctedEntropyMean n phat| ≤ 506 / (n : ℝ) := by
    rw [hcancel]
    have htri1 := abs_sub
      (1 / (n : ℝ) - (1 - ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2))
      ((∑ l : Fin 3, ((phat.weights l : ℝ)⁻¹ - (phat.weights l : ℝ)⁻¹ ^ 2)) / (12 * (n : ℝ) ^ 3))
    have htri2 := abs_sub (1 / (n : ℝ))
      ((1 - ∑ l : Fin 3, (phat.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2))
    have hsum506 : (1 : ℝ) / (n : ℝ) + 37 / (n : ℝ) + 468 / (n : ℝ) = 506 / (n : ℝ) := by ring
    linarith
  rw [abs_mul, abs_of_pos hsqrt_pos]
  calc
    √(n : ℝ) * |simplexShannonEntropy phat - correctedEntropyMean n phat|
        ≤ √(n : ℝ) * (506 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_le hsqrt_pos.le
    _ = 506 / √(n : ℝ) := by
          have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          rw [eq_div_iff hsqrt_pos.ne']
          calc
            √(n : ℝ) * (506 / (n : ℝ)) * √(n : ℝ)
                = (√(n : ℝ) * √(n : ℝ)) * (506 / (n : ℝ)) := by ring
            _ = (n : ℝ) * (506 / (n : ℝ)) := by rw [hsq]
            _ = 506 := mul_div_cancel₀ 506 hn_pos.ne'

/-- For i.i.d. categorical observations `X : ℕ → Ω → Fin 3` with marginal law
`categoricalMeasure errataSimplex3`, every empirical cell frequency is strictly positive with
probability tending to `1`, yet centering `H(p̂_n)` at the plug-in mean `μ_{n, p̂_n}` cancels
`H(p̂_n)` identically so `pluginCenteredEntropy n X` converges in probability to `0` and in
distribution to the degenerate point mass `gaussianReal 0 0` rather than the non-degenerate
asymptotic normal law `gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3)`. -/
theorem erratum_sec5_plugin_mean_degenerate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 3}
    (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure errataSimplex3) P) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ∀ l : Fin 3,
        0 < multinomialFreq n
          (fun j ↦ ((Finset.range n).filter fun m ↦ X m ω = j).card) l})
      atTop (𝓝 1) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |pluginCenteredEntropy n X ω|})
        atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) ∧
    0 < asymptoticEntropyRateVarNNReal errataSimplex3 ∧
    gaussianReal 0 0 ≠ gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3) ∧
    ¬ TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3)) := by
  let p := errataSimplex3
  let _ : IsProbabilityMeasure (multivariateGaussian 0 (multinomialCovMatrix p)) :=
    IsGaussian.toIsProbabilityMeasure _
  let N : ℕ → Ω → (Fin 3 → ℕ) :=
    fun n ω j ↦ ((Finset.range n).filter fun m ↦ X m ω = j).card
  have hN_aem : ∀ n : ℕ, AEMeasurable (N n) P :=
    fun n ↦ (hasLaw_empiricalCounts_multinomialMeasure p hindep hX n).aemeasurable
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hclt := tendstoInDistribution_multinomialFreq_clt p hindep hX
  have hbad : Tendsto (fun n : ℕ ↦ P.real {ω | (1 / 12 : ℝ) ≤
      ‖multinomialFreqEuclidean n (N n ω) - simplexToEuclidean p‖}) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hclt
      (by norm_num : (0 : ℝ) < 1 / 12)
    exact h
  have hcoord_ge : ∀ {n : ℕ} {ω : Ω},
      ‖multinomialFreqEuclidean n (N n ω) - simplexToEuclidean p‖ < 1 / 12 →
        ∀ l : Fin 3, (1 / 12 : ℝ) ≤ multinomialFreq n (N n ω) l := by
    intro n ω hnorm l
    have hle : |multinomialFreq n (N n ω) l - (p.weights l : ℝ)| ≤
        ‖multinomialFreqEuclidean n (N n ω) - simplexToEuclidean p‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, multinomialFreqEuclidean_apply,
        simplexToEuclidean_apply] using
        PiLp.norm_apply_le (multinomialFreqEuclidean n (N n ω) - simplexToEuclidean p) l
    have hlt12 : |multinomialFreq n (N n ω) l - (p.weights l : ℝ)| < 1 / 12 := hle.trans_lt hnorm
    have hp6 : (1 / 6 : ℝ) ≤ (p.weights l : ℝ) := errataSimplex3_ge_sixth l
    linarith [(abs_lt.mp hlt12).1]
  have hpos_prob : Tendsto (fun n : ℕ ↦ P.real {ω | ∀ l : Fin 3,
      0 < multinomialFreq n (N n ω) l}) atTop (𝓝 1) := by
    have hcompl_zero : Tendsto (fun n : ℕ ↦ P.real ({ω | ∀ l : Fin 3,
        0 < multinomialFreq n (N n ω) l})ᶜ) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hbad
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
      by_contra! hnorm
      exact hω fun l ↦ lt_of_lt_of_le (by norm_num) (hcoord_ge hnorm l)
    have hlim : Tendsto (fun n : ℕ ↦ 1 - P.real ({ω | ∀ l : Fin 3,
        0 < multinomialFreq n (N n ω) l})ᶜ) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hcompl_zero
    rw [sub_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have hS : MeasurableSet {k : Fin 3 → ℕ | ∀ l : Fin 3, 0 < multinomialFreq n k l} :=
      MeasurableSet.of_discrete
    have hnull : NullMeasurableSet {ω | ∀ l : Fin 3, 0 < multinomialFreq n (N n ω) l} P :=
      (hN_aem n).nullMeasurable hS
    rw [measureReal_compl₀ hnull, probReal_univ]
    ring
  have hprob_zero : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |pluginCenteredEntropy n X ω|}) atTop (𝓝 0) := by
    intro ε hε
    have hbound_lim : Tendsto (fun n : ℕ ↦ 506 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hr).const_mul (506 : ℝ)
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 506 / √(n : ℝ) < ε := by
      refine (eventually_ge_atTop 1).and ?_
      filter_upwards [hbound_lim.eventually (gt_mem_nhds hε)] with n hn
      simpa [div_eq_mul_inv] using hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hev.mono fun n ⟨hn1, h506⟩ ↦ ?_)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hnorm
    have hle := abs_pluginCenteredEntropy_le_of_freq_ge hn1 X ω (hcoord_ge hnorm)
    linarith
  have hplugin_aem : ∀ n : ℕ, AEMeasurable (pluginCenteredEntropy n X) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : pluginCenteredEntropy 0 X = fun _ ↦ 0 := by
        ext ω
        simp [pluginCenteredEntropy_def]
      rw [h0]
      exact aemeasurable_const
    · let g : (Fin 3 → ℕ) → ℝ := fun k ↦
        if hk : ∑ l : Fin 3, k l = n then
          let phat := countSimplex hn k hk
          √(n : ℝ) * (simplexShannonEntropy phat - correctedEntropyMean n phat)
        else 0
      have hg_meas : Measurable g := Measurable.of_discrete
      have h_eq : pluginCenteredEntropy n X = fun ω ↦ g (N n ω) := by
        ext ω
        dsimp only [g, N]
        rw [pluginCenteredEntropy_def, dite_eq_left hn,
          dite_eq_left (sum_empiricalCounts_range n X ω)]
      rw [h_eq]
      exact hg_meas.comp_aemeasurable (hN_aem n)
  have hzero_td : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.map_const, measure_univ, ProbabilityTheory.gaussianReal_zero_var]
  have htd_deg : TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hzero_td hplugin_aem
      fun ε hε ↦ ?_
    simpa only [Real.dist_eq, sub_zero] using hprob_zero hε
  have hv_pos_real : 0 < asymptoticEntropyRateVar p :=
    asymptoticEntropyRateVar_pos_of_pos_of_ne (l := 0) (j := 1)
      (errataSimplex3_pos 0) (errataSimplex3_pos 1)
      (by rw [errataSimplex3_0, errataSimplex3_1]; norm_num)
  have hv_pos : 0 < asymptoticEntropyRateVarNNReal p := by
    rwa [← NNReal.coe_pos, coe_asymptoticEntropyRateVarNNReal]
  have hmeas_ne : gaussianReal 0 0 ≠ gaussianReal 0 (asymptoticEntropyRateVarNNReal p) := by
    intro heq
    have h0 : (gaussianReal 0 0).real ({0} : Set ℝ) = 1 := by
      rw [ProbabilityTheory.gaussianReal_zero_var, Measure.real,
        Measure.dirac_apply' 0 (measurableSet_singleton 0), Set.indicator_of_mem rfl,
        Pi.one_apply, ENNReal.toReal_one]
    have hv_ne : asymptoticEntropyRateVarNNReal p ≠ 0 := hv_pos.ne'
    have _ : NullSingletonClass (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
    have h1 : (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)).real ({0} : Set ℝ) = 0 := by
      simp [Measure.real]
    rw [heq] at h0
    linarith
  have hnot_td : ¬ TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) := by
    intro htd_pos
    have hlim_eq := tendsto_nhds_unique
      (htd_deg.tendsto.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl)
      htd_pos.tendsto
    have hmap_eq : (gaussianReal 0 0).map (id : ℝ → ℝ) =
        (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)).map (id : ℝ → ℝ) :=
      congrArg ProbabilityMeasure.toMeasure hlim_eq
    rw [Measure.map_id, Measure.map_id] at hmap_eq
    exact hmeas_ne hmap_eq
  exact ⟨hpos_prob, fun hε ↦ hprob_zero hε, htd_deg, hv_pos, hmeas_ne, hnot_td⟩

/-- Concrete probability space `(Ω, P)` and i.i.d. sequence `X : ℕ → Ω → Fin 3` with marginal law
`categoricalMeasure errataSimplex3` witnessing that `pluginCenteredEntropy n X` converges in
distribution to `gaussianReal 0 0` and does not converge in distribution to
`gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3)`. -/
theorem exists_erratum_sec5_plugin_mean_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Fin 3),
      iIndepFun X P ∧
      (∀ m : ℕ, HasLaw (X m) (categoricalMeasure errataSimplex3) P) ∧
      TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) ∧
      ¬ TendstoInDistribution (fun n ω ↦ pluginCenteredEntropy n X ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 (asymptoticEntropyRateVarNNReal errataSimplex3)) := by
  let Ω₀ : Type := ℕ → Fin 3
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure errataSimplex3)
  let X₀ : ℕ → Ω₀ → Fin 3 := fun m ω ↦ ω m
  have hindep₀ : iIndepFun X₀ P₀ :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : Fin 3) ↦ x) fun _ ↦ measurable_id
  have hX₀ : ∀ m : ℕ, HasLaw (X₀ m) (categoricalMeasure errataSimplex3) P₀ := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ categoricalMeasure errataSimplex3) m⟩
  obtain ⟨_, _, htd_deg, _, _, hnot_td⟩ := erratum_sec5_plugin_mean_degenerate hindep₀ hX₀
  exact ⟨Ω₀, inferInstance, P₀, inferInstance, X₀, hindep₀, hX₀, htd_deg, hnot_td⟩

/-- For `n = 4` on `Fin 3` with population law `p = (1/2, 1/3, 1/6)` and full-support empirical
count vector `k = ![1, 1, 2]` (`p̂ = (1/4, 1/4, 1/2)`, every cell strictly positive),
`correctedEntropyMean 4 p < correctedEntropyMean 4 p̂` (no zero denominators occur) and the
resulting non-degenerate Gaussian distributions differ:
`gaussianReal (correctedEntropyMean 4 p̂) (correctedEntropyVarNNReal 4 p) ≠`
`gaussianReal (correctedEntropyMean 4 p) (correctedEntropyVarNNReal 4 p)`. -/
theorem erratum_sec5_plugin_mean_finite_sample :
    let p : Convexity.StdSimplex ℝ≥0 (Fin 3) := errataSimplex3
    let k : Fin 3 → ℕ := ![1, 1, 2]
    let phat : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
      countSimplex (by decide : 0 < 4) k (by simp [Fin.sum_univ_three, k])
    (∀ l : Fin 3, 0 < (phat.weights l : ℝ)) ∧
    correctedEntropyMean 4 p < correctedEntropyMean 4 phat ∧
    correctedEntropyMean 4 phat ≠ correctedEntropyMean 4 p ∧
    gaussianReal (correctedEntropyMean 4 phat) (correctedEntropyVarNNReal 4 p) ≠
      gaussianReal (correctedEntropyMean 4 p) (correctedEntropyVarNNReal 4 p) := by
  intro p k phat
  have hpos : ∀ l : Fin 3, 0 < (phat.weights l : ℝ) := by
    intro l
    dsimp only [phat]
    rw [countSimplex_apply, multinomialFreq_def]
    simp only [k]
    fin_cases l <;> norm_num
  have hlog4 : Real.log ((1 / 4 : ℝ)) = -2 * Real.log 2 := by
    have h : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [h, Real.log_zpow]
    ring
  have hlog2 : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog3 : Real.log ((1 / 3 : ℝ)) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  have hlog6 : Real.log ((1 / 6 : ℝ)) = -(Real.log 2 + Real.log 3) := by
    rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hphat : correctedEntropyMean 4 phat = (3 / 2 : ℝ) * Real.log 2 - 127 / 384 := by
    rw [correctedEntropyMean_def, simplexShannonEntropy_def]
    simp only [phat, countSimplex_apply, multinomialFreq_def,
      Fin.sum_univ_three, Fintype.card_fin, k]
    norm_num
    rw [hlog4, hlog2]
    ring
  have hp : correctedEntropyMean 4 p =
      (2 / 3 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 3 - 135 / 384 := by
    rw [correctedEntropyMean_def, simplexShannonEntropy_def]
    simp only [p, Fin.sum_univ_three, errataSimplex3_0, errataSimplex3_1, errataSimplex3_2,
      Fintype.card_fin]
    rw [hlog2, hlog3, hlog6]
    ring
  have hlog_pos : 0 < 5 * Real.log 2 - 3 * Real.log 3 := by
    have hdiv : 5 * Real.log 2 - 3 * Real.log 3 = Real.log (32 / 27) := by
      rw [show (5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 5) by rw [Real.log_pow]; norm_num,
        show (3 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
        ← Real.log_div (by positivity) (by positivity)]
      norm_num
    rw [hdiv]
    exact Real.log_pos (by norm_num)
  have hlt : correctedEntropyMean 4 p < correctedEntropyMean 4 phat := by
    rw [hp, hphat]
    linarith
  have hv_ne : correctedEntropyVarNNReal 4 p ≠ 0 := by
    have hne01 : (p.weights 0 : ℝ) ≠ (p.weights 1 : ℝ) := by
      simp only [p, errataSimplex3_0, errataSimplex3_1]
      norm_num
    have hvar_pos : 0 < asymptoticEntropyRateVar p :=
      asymptoticEntropyRateVar_pos_of_pos_of_ne (l := 0) (j := 1)
        (errataSimplex3_pos 0) (errataSimplex3_pos 1) hne01
    rw [← NNReal.coe_ne_zero, coe_correctedEntropyVarNNReal, asymptoticEntropyVar_def]
    exact (div_pos hvar_pos (by norm_num)).ne'
  have hgauss_ne :
      gaussianReal (correctedEntropyMean 4 phat) (correctedEntropyVarNNReal 4 p) ≠
        gaussianReal (correctedEntropyMean 4 p) (correctedEntropyVarNNReal 4 p) := by
    intro hmeas
    have hcdf := congrArg (fun μ ↦ ProbabilityTheory.cdf μ (correctedEntropyMean 4 p)) hmeas
    rw [TauCeti.Probability.cdf_gaussianReal_self _ hv_ne] at hcdf
    have hlt_cdf :
        ProbabilityTheory.cdf
          (gaussianReal (correctedEntropyMean 4 phat) (correctedEntropyVarNNReal 4 p))
          (correctedEntropyMean 4 p) < 1 / 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self (correctedEntropyMean 4 phat) hv_ne]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal
        (correctedEntropyMean 4 phat) hv_ne hlt
    linarith
  exact ⟨hpos, hlt, hlt.ne', hgauss_ne⟩

end ErrataCounterexamples

end Papers.arxiv_2209_07650

end
