module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2209_07650.ShannonEntropy
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Probability.Distributions.Binomial
import TauCeti.Probability.Distributions.Multinomial.Aggregation
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Exact Finite-Sample Expectation of Empirical Entropy (`arXiv:2209.07650`, Section 3.2a)

This module formalizes Hutcheson and Shenton's exact finite-sample expectation formula for
empirical Shannon entropy under the multinomial model (`Eq:ExactMeanH`), defines the repaired
exact finite-sample variance formula (`Eq:ExactVarH`), and establishes the diagonal and
off-diagonal multinomial log-moment reductions needed to prove the exact variance identity.

## Main declarations

- `Papers.arxiv_2209_07650.exactEntropyMean`: Hutcheson–Shenton exact expectation
  `E[H(p̂)] = ln n - ∑_{j=1}^{n-1} C(n-1, n-j) ln(n - j + 1) ∑_l p_l^{n-j+1} (1 - p_l)^{j-1}`.
- `Papers.arxiv_2209_07650.integral_finiteShannonEntropy_multinomialFreq`: proof that
  `∫ k, H(k / n) ∂multinomialMeasure n p = exactEntropyMean n p` for every `n : ℕ`.
- `Papers.arxiv_2209_07650.exactEntropyVar`,
  `Papers.arxiv_2209_07650.exactEntropyVar_zero`,
  `Papers.arxiv_2209_07650.exactEntropyVar_one`,
  `Papers.arxiv_2209_07650.exactEntropyVar_two`: repaired Hutcheson–Shenton exact
  variance expression and small-sample specializations.
- `Papers.arxiv_2209_07650.integral_sq_diag_multinomialMeasure`,
  `Papers.arxiv_2209_07650.integral_mul_log_pair_multinomialMeasure`,
  `Papers.arxiv_2209_07650.sum_binom_simplex_eq_one`: multinomial diagonal and pair
  log-moment reductions.

## Source correspondence

- `main.tex` (`\label{Sec:Exact}`, lines 227–250):
  - Exact expectation `\label{Eq:ExactMeanH}` (lines 234–237): `exactEntropyMean`,
    `exactEntropyMean_zero`, `exactEntropyMean_one`,
    `integral_finiteShannonEntropy_multinomialFreq`.
  - Repaired exact variance `\label{Eq:ExactVarH}` (lines 239–249): `exactEntropyVar`,
    `exactEntropyVar_zero`, `exactEntropyVar_one`, `exactEntropyVar_two`.

## Formalization Notes

- In `Eq:ExactVarH` (`main.tex:247`), the off-diagonal trinomial factor inside the second sum is
  printed as `p_\ell^{n-a-b-1} (1 - p_\ell)^{a+1} (1 - p_\ell p_j)^b` instead of
  `p_\ell^{n-a-b-1} p_j^{a+1} (1 - p_\ell - p_j)^b`; `exactEntropyVar` uses the corrected
  trinomial factor.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_07650

section ExactMoments

variable {ι : Type*}

/-- Sum of simplex weights in `ℝ` equals `1`. -/
lemma sum_coe_weights_simplex [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ l : ι, (p.weights l : ℝ) = 1 := by
  have h : (∑ l : ι, p.weights l) = 1 := by simp
  exact_mod_cast h

/-- **Exact finite-sample expectation of empirical Shannon entropy** (`Eq:ExactMeanH`, Hutcheson &
Shenton 1974):
`E[H(p̂)] = ln n - ∑_{j=1}^{n-1} C(n-1, n-j) ln(n - j + 1) ∑_l p_l^{n-j+1} (1 - p_l)^{j-1}`. -/
def exactEntropyMean [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  Real.log n - ∑ j ∈ Finset.Icc 1 (n - 1),
    ((Nat.choose (n - 1) (n - j) : ℝ) * Real.log (n - j + 1 : ℕ) *
      ∑ l : ι, (p.weights l : ℝ) ^ (n - j + 1) * (1 - (p.weights l : ℝ)) ^ (j - 1))

/-- Definitional unfolding of `exactEntropyMean`. -/
@[grind =]
lemma exactEntropyMean_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyMean n p =
      Real.log n - ∑ j ∈ Finset.Icc 1 (n - 1),
        ((Nat.choose (n - 1) (n - j) : ℝ) * Real.log (n - j + 1 : ℕ) *
          ∑ l : ι, (p.weights l : ℝ) ^ (n - j + 1) * (1 - (p.weights l : ℝ)) ^ (j - 1)) :=
  rfl

/-- At `n = 0`, `exactEntropyMean 0 p = 0`. -/
@[simp]
lemma exactEntropyMean_zero [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyMean 0 p = 0 := by
  simp [exactEntropyMean_def]

/-- At `n = 1`, `exactEntropyMean 1 p = 0`. -/
@[simp]
lemma exactEntropyMean_one [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyMean 1 p = 0 := by
  simp [exactEntropyMean_def]

private lemma integral_mul_log_multinomialMeasure [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    ∫ k : ι → ℕ, (k l : ℝ) * Real.log (k l : ℝ) ∂multinomialMeasure n p =
      ∑ m ∈ Finset.Iic n,
        ((n.choose m : ℝ) * (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
          ((m : ℝ) * Real.log (m : ℝ)) := by
  have hm_meas : Measurable (fun k : ι → ℕ ↦ k l) := measurable_pi_apply l
  have hf_meas : Measurable (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) :=
    measurable_of_countable _
  have heq :
      (∫ k : ι → ℕ, (k l : ℝ) * Real.log (k l : ℝ) ∂multinomialMeasure n p) =
        ∫ m : ℕ, (m : ℝ) * Real.log (m : ℝ) ∂((multinomialMeasure n p).map fun k ↦ k l) := by
    rw [integral_map hm_meas.aemeasurable hf_meas.aestronglyMeasurable]
  rw [heq, map_eval_multinomialMeasure n p l, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [smul_eq_mul, Convexity.StdSimplex.coe_multinomialCellProbability]

/-- **Exact finite-sample expectation theorem** (`Eq:ExactMeanH`):
for every sample size `n : ℕ` and simplex `p : Convexity.StdSimplex ℝ≥0 ι`,
`E[H(p̂); multinomialMeasure n p] = exactEntropyMean n p`. -/
theorem integral_finiteShannonEntropy_multinomialFreq [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∫ k : ι → ℕ, InformationTheory.finiteShannonEntropy (multinomialFreq n k)
        ∂multinomialMeasure n p =
      exactEntropyMean n p := by
  let μ := multinomialMeasure n p
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure n p
  have hsum_meas : MeasurableSet {k : ι → ℕ | ∑ l : ι, k l = n} :=
    (measurable_of_countable _) (measurableSet_singleton n)
  have hae_sum : ∀ᵐ k ∂μ, ∑ l : ι, k l = n := by
    have hcompl : μ {k : ι → ℕ | ∑ l : ι, k l = n}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hsum_meas).mpr (multinomialMeasure_sum_eq n p)
    rw [ae_iff]
    exact hcompl
  have hae : (fun k : ι → ℕ ↦ InformationTheory.finiteShannonEntropy (multinomialFreq n k)) =ᵐ[μ]
      fun k ↦ Real.log n - (n : ℝ)⁻¹ * ∑ l : ι, (k l : ℝ) * Real.log (k l : ℝ) := by
    filter_upwards [hae_sum] with k hk
    exact finiteShannonEntropy_multinomialFreq_eq hk
  rw [integral_congr_ae hae]
  rcases le_or_gt n 1 with hn1 | hn2
  · have hzero : (fun k : ι → ℕ ↦
        Real.log n - (n : ℝ)⁻¹ * ∑ l : ι, (k l : ℝ) * Real.log (k l : ℝ)) =ᵐ[μ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_sum] with k hk
      have hlogn : Real.log n = 0 := by interval_cases n <;> simp
      have hterm0 : ∀ l : ι, (k l : ℝ) * Real.log (k l : ℝ) = 0 := by
        intro l
        have hkle : k l ≤ n :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hk.le
        have hkl1 : k l ≤ 1 := hkle.trans hn1
        interval_cases hkl : k l <;> simp
      simp [hlogn, hterm0]
    rw [integral_congr_ae hzero, integral_zero]
    interval_cases n
    · exact (exactEntropyMean_zero p).symm
    · exact (exactEntropyMean_one p).symm
  · have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hint_sum : Integrable (fun k : ι → ℕ ↦ ∑ l : ι, (k l : ℝ) * Real.log (k l : ℝ)) μ :=
      integrable_multinomialMeasure _ n p
    rw [integral_sub (integrable_const _) (hint_sum.const_mul _), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ integrable_multinomialMeasure _ n p]
    dsimp only [μ]
    simp_rw [integral_mul_log_multinomialMeasure n p]
    have hsplit : ∀ l : ι,
        (n : ℝ)⁻¹ * ∑ m ∈ Finset.Iic n,
          ((n.choose m : ℝ) * (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
            ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose (n - 1) (n - j) : ℝ) * Real.log (n - j + 1 : ℕ) *
            ((p.weights l : ℝ) ^ (n - j + 1) * (1 - (p.weights l : ℝ)) ^ (j - 1)) := by
      intro l
      rw [Finset.mul_sum]
      have hIcc2 : ∑ m ∈ Finset.Iic n,
          (n : ℝ)⁻¹ *
            (((n.choose m : ℝ) * (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
              ((m : ℝ) * Real.log (m : ℝ))) =
          ∑ m ∈ Finset.Icc 2 n,
            ((Nat.choose (n - 1) (m - 1) : ℝ) * Real.log (m : ℕ) *
              ((p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m))) := by
        have hsub : Finset.Icc 2 n ⊆ Finset.Iic n := by
          intro m hm
          rw [Finset.mem_Icc] at hm
          exact Finset.mem_Iic.mpr hm.2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hm1 : 1 ≤ m := le_trans (by decide) hm.1
          have hchoose : m * n.choose m = n * (n - 1).choose (m - 1) := by
            have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
            rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hm1] at h
            linarith
          have hchooseR : (m : ℝ) * (n.choose m : ℝ) = (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) := by
            exact_mod_cast hchoose
          calc
            (n : ℝ)⁻¹ *
                (((n.choose m : ℝ) * (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) *
                  ((m : ℝ) * Real.log (m : ℝ)))
                = (n : ℝ)⁻¹ * ((m : ℝ) * (n.choose m : ℝ)) * Real.log (m : ℝ) *
                    ((p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) := by ring
            _ = (n : ℝ)⁻¹ * ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ)) * Real.log (m : ℝ) *
                    ((p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m)) := by
                  rw [hchooseR]
            _ = ((Nat.choose (n - 1) (m - 1) : ℝ) * Real.log (m : ℕ) *
                    ((p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m))) := by
                  rw [inv_mul_cancel_left₀ hnR_pos.ne']
        · intro m hmIic hmnot
          rw [Finset.mem_Iic] at hmIic
          rw [Finset.mem_Icc, not_and_or] at hmnot
          have hmle1 : m ≤ 1 := by
            rcases hmnot with hm2 | hmn
            · exact Nat.lt_succ_iff.mp (lt_of_not_ge hm2)
            · exact (hmn hmIic).elim
          interval_cases m <;> simp
      rw [hIcc2]
      refine Finset.sum_bij' (fun m _ ↦ n + 1 - m) (fun j _ ↦ n + 1 - j)
        (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_Icc] at hm ⊢
        omega
      · rw [Finset.mem_Icc] at hj ⊢
        omega
      · rw [Finset.mem_Icc] at hm
        omega
      · rw [Finset.mem_Icc] at hj
        omega
      · rw [Finset.mem_Icc] at hm
        have hm_sub : n - (n + 1 - m) = m - 1 := by omega
        have hm_add : m - 1 + 1 = m := by omega
        have hn_sub : n + 1 - m - 1 = n - m := by omega
        rw [hm_sub, hm_add, hn_sub]
    rw [Finset.mul_sum]
    simp_rw [hsplit]
    rw [one_mul, Finset.sum_comm, exactEntropyMean_def]
    exact congrArg (Real.log n - ·)
      (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Finset.univ _ _).symm)

/-- **Repaired exact finite-sample variance of empirical Shannon entropy** (`Eq:ExactVarH`,
Hutcheson & Shenton 1974):
`Var[H(p̂)] = ∑_{a=0}^{n-2} C(n-1, a) ∑_l p_l^{n-a} (1 - p_l)^a`
`  * [∑_{b=a+1}^{n-1} C(n-1, b) ∑_m p_m^{n-b} (1 - p_m)^b (ln((n-a)/(n-b)))^2]`
`- ((n-1)/n) ∑_{b=0}^{n-3} C(n-2, b)`
`  * [∑_{a=0}^{⌊(n-b-2)/2⌋} C(n-b-2, a) ∑_{l ≠ j} p_l^{n-a-b-1} p_j^{a+1} (1 - p_l - p_j)^b`
`      * (ln((n-a-b-1)/(a+1)))^2]`.
Repairs the printed typo `(1 - p_l)^{a+1} (1 - p_l p_j)^b` in `main.tex:247` with the true
trinomial factor `p_j^{a+1} (1 - p_l - p_j)^b`. -/
def exactEntropyVar [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  (∑ a ∈ Finset.range (n - 1),
      (Nat.choose (n - 1) a : ℝ) *
        (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
        ∑ b ∈ Finset.Icc (a + 1) (n - 1),
          (Nat.choose (n - 1) b : ℝ) *
            (∑ m : ι, (p.weights m : ℝ) ^ (n - b) * (1 - (p.weights m : ℝ)) ^ b) *
            Real.log (((n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) ^ 2) -
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      ∑ b ∈ Finset.range (n - 2),
        (Nat.choose (n - 2) b : ℝ) *
          ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
            (Nat.choose (n - b - 2) a : ℝ) *
              (∑ x ∈ (Finset.univ : Finset ι).offDiag,
                (p.weights x.1 : ℝ) ^ (n - a - b - 1) *
                  (p.weights x.2 : ℝ) ^ (a + 1) *
                  (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) *
              Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2

/-- Definitional unfolding of `exactEntropyVar`. -/
@[grind =]
lemma exactEntropyVar_def [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyVar n p =
      (∑ a ∈ Finset.range (n - 1),
          (Nat.choose (n - 1) a : ℝ) *
            (∑ l : ι, (p.weights l : ℝ) ^ (n - a) * (1 - (p.weights l : ℝ)) ^ a) *
            ∑ b ∈ Finset.Icc (a + 1) (n - 1),
              (Nat.choose (n - 1) b : ℝ) *
                (∑ m : ι, (p.weights m : ℝ) ^ (n - b) * (1 - (p.weights m : ℝ)) ^ b) *
                Real.log (((n - a : ℕ) : ℝ) / ((n - b : ℕ) : ℝ)) ^ 2) -
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ∑ b ∈ Finset.range (n - 2),
            (Nat.choose (n - 2) b : ℝ) *
              ∑ a ∈ Finset.range ((n - b - 2) / 2 + 1),
                (Nat.choose (n - b - 2) a : ℝ) *
                  (∑ x ∈ (Finset.univ : Finset ι).offDiag,
                    (p.weights x.1 : ℝ) ^ (n - a - b - 1) *
                      (p.weights x.2 : ℝ) ^ (a + 1) *
                      (1 - (p.weights x.1 : ℝ) - (p.weights x.2 : ℝ)) ^ b) *
                  Real.log (((n - a - b - 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ^ 2 :=
  rfl

/-- At `n = 0`, `exactEntropyVar 0 p = 0`. -/
@[simp]
lemma exactEntropyVar_zero [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyVar 0 p = 0 := by
  simp [exactEntropyVar_def]

/-- At `n = 1`, `exactEntropyVar 1 p = 0`. -/
@[simp]
lemma exactEntropyVar_one [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyVar 1 p = 0 := by
  simp [exactEntropyVar_def]

/-- Closed-form expression for `exactEntropyVar 2 p`: at `n = 2`, only `a = 0, b = 1` contributes
and the trinomial sum vanishes. -/
lemma exactEntropyVar_two [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    exactEntropyVar 2 p =
      (∑ l : ι, (p.weights l : ℝ) ^ 2) *
        (∑ m : ι, (p.weights m : ℝ) * (1 - (p.weights m : ℝ))) *
        Real.log 2 ^ 2 := by
  simp [exactEntropyVar_def, mul_assoc]

private def pairRestMap [DecidableEq ι] (l j : ι) (x : ι) : Fin 3 :=
  if x = l then 0 else if x = j then 1 else 2

private lemma filter_pairRestMap_zero [Fintype ι] [DecidableEq ι] (l j : ι) :
    Finset.univ.filter (fun x ↦ pairRestMap l j x = 0) = {l} := by
  ext x
  by_cases h1 : x = l <;> by_cases h2 : x = j <;> simp [pairRestMap, h1, h2]

private lemma filter_pairRestMap_one [Fintype ι] [DecidableEq ι] {l j : ι} (hlj : l ≠ j) :
    Finset.univ.filter (fun x ↦ pairRestMap l j x = 1) = {j} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  dsimp only [pairRestMap]
  split_ifs with h1 h2
  · simp [h1, hlj]
  · simp [h2]
  · simp [h2]

private lemma weights_map_pairRestMap [Finite ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) {l j : ι} (hlj : l ≠ j) :
    ((p.map (pairRestMap l j)).weights 0 : ℝ) = (p.weights l : ℝ) ∧
      ((p.map (pairRestMap l j)).weights 1 : ℝ) = (p.weights j : ℝ) ∧
      ((p.map (pairRestMap l j)).weights 2 : ℝ) =
        1 - (p.weights l : ℝ) - (p.weights j : ℝ) := by
  have := Fintype.ofFinite ι
  have hsum : ∑ i : Fin 3, ((p.map (pairRestMap l j)).weights i : ℝ) = 1 :=
    sum_coe_weights_simplex (p.map (pairRestMap l j))
  have h0 : ((p.map (pairRestMap l j)).weights 0 : ℝ) = (p.weights l : ℝ) := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, NNReal.coe_sum,
      apply_ite NNReal.toReal, NNReal.coe_zero]
    rw [← Finset.sum_filter, filter_pairRestMap_zero]
    simp
  have h1 : ((p.map (pairRestMap l j)).weights 1 : ℝ) = (p.weights j : ℝ) := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, NNReal.coe_sum,
      apply_ite NNReal.toReal, NNReal.coe_zero]
    rw [← Finset.sum_filter, filter_pairRestMap_one hlj]
    simp
  refine ⟨h0, h1, ?_⟩
  rw [Fin.sum_univ_three, h0, h1] at hsum
  linarith

private lemma sum_piAntidiag_finThree (n : ℕ) (f : (Fin 3 → ℕ) → ℝ) :
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n, f k =
      ∑ b ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - b + 1),
        f ![n - b - s, s, b] := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun k _ ↦ ⟨k 2, k 1⟩)
    (fun bs _ ↦ ![n - bs.1 - bs.2, bs.2, bs.1])
    (fun k hk ↦ ?_) (fun bs hbs ↦ ?_) (fun k hk ↦ ?_) (fun bs _ ↦ ?_) (fun k hk ↦ ?_)
  · have hsum : k 0 + k 1 + k 2 = n := by
      simpa [Fin.sum_univ_three, add_assoc] using (Finset.mem_piAntidiag.mp hk).1
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    omega
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hbs
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    omega
  · have hsum : k 0 + k 1 + k 2 = n := by
      simpa [Fin.sum_univ_three, add_assoc] using (Finset.mem_piAntidiag.mp hk).1
    funext i
    (fin_cases i <;> simp); omega
  · rcases bs with ⟨b, s⟩
    rfl
  · have hsum : k 0 + k 1 + k 2 = n := by
      simpa [Fin.sum_univ_three, add_assoc] using (Finset.mem_piAntidiag.mp hk).1
    congr 1
    funext i
    (fin_cases i <;> simp); omega

private lemma multinomial_finThree_eq (n b s : ℕ) (hb : b ≤ n) (hs : s ≤ n - b) :
    Nat.multinomial Finset.univ ![n - b - s, s, b] =
      n.choose b * (n - b).choose s := by
  have h1 :
      Nat.factorial (n - b - s) * Nat.factorial s * Nat.factorial b *
          Nat.multinomial Finset.univ ![n - b - s, s, b] =
        Nat.factorial n := by
    have h := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) ![n - b - s, s, b]
    rw [Fin.sum_univ_three, Fin.prod_univ_three] at h
    have hsum : n - b - s + s + b = n := by omega
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hsum, mul_assoc] using h
  have h2 :
      Nat.factorial (n - b - s) * Nat.factorial s * Nat.factorial b *
          (n.choose b * (n - b).choose s) =
        Nat.factorial n := by
    have hcb := Nat.choose_mul_factorial_mul_factorial hb
    have hcs := Nat.choose_mul_factorial_mul_factorial hs
    calc
      Nat.factorial (n - b - s) * Nat.factorial s * Nat.factorial b *
          (n.choose b * (n - b).choose s)
          = (Nat.factorial b *
              (n.choose b * ((n - b).choose s * Nat.factorial s * Nat.factorial (n - b - s)))) := by
            ring
      _ = Nat.factorial b * (n.choose b * Nat.factorial (n - b)) := by rw [hcs]
      _ = n.choose b * Nat.factorial b * Nat.factorial (n - b) := by ring
      _ = Nat.factorial n := hcb
  exact Nat.mul_left_cancel (by positivity) (h1.trans h2.symm)

/-- Pascal-type identity used to combine diagonal and off-diagonal log-squared multinomial
moments. -/
lemma mul_choose_add_mul_choose_eq (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) :
    m * (n - 1).choose (m - 1) + (n - 1) * (n - 2).choose (m - 1) =
      n * (n - 1).choose (m - 1) := by
  have h1 : (n - 1) * (n - 2).choose (m - 1) = m * (n - 1).choose m := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (m - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show m - 1 + 1 = m by omega] at h
    linarith
  have h2 : m * (n - 1).choose (m - 1) + m * (n - 1).choose m = m * n.choose m := by
    have hsucc := Nat.choose_succ_succ (n - 1) (m - 1)
    simp only [Nat.succ_eq_add_one] at hsucc
    rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at hsucc
    rw [← mul_add, hsucc]
  have h3 : m * n.choose m = n * (n - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega] at h
    linarith
  rw [h1, h2, h3]

/-- Binomial-coefficient reindexing identity
`C(n, b) C(n - b, u - b) = C(n, u) C(u, b)`. -/
lemma choose_mul_choose_eq_choose_mul_choose (n b u : ℕ) (hbu : b ≤ u) (hun : u ≤ n) :
    n.choose b * (n - b).choose (u - b) = n.choose u * u.choose b := by
  have hpos : Nat.factorial (n - u) * Nat.factorial (u - b) * Nat.factorial b > 0 := by
    positivity
  refine Nat.mul_left_cancel hpos ?_
  have hcb := Nat.choose_mul_factorial_mul_factorial (hbu.trans hun)
  have hcub := Nat.choose_mul_factorial_mul_factorial (show u - b ≤ n - b by omega)
  have hcu := Nat.choose_mul_factorial_mul_factorial hun
  have hub := Nat.choose_mul_factorial_mul_factorial hbu
  have hsub : n - b - (u - b) = n - u := by omega
  rw [hsub] at hcub
  calc
    (Nat.factorial (n - u) * Nat.factorial (u - b) * Nat.factorial b) *
        (n.choose b * (n - b).choose (u - b))
        = Nat.factorial b * (n.choose b *
            ((n - b).choose (u - b) * Nat.factorial (u - b) * Nat.factorial (n - u))) := by ring
    _ = Nat.factorial b * (n.choose b * Nat.factorial (n - b)) := by rw [hcub]
    _ = n.choose b * Nat.factorial b * Nat.factorial (n - b) := by ring
    _ = Nat.factorial n := hcb
    _ = n.choose u * Nat.factorial u * Nat.factorial (n - u) := hcu.symm
    _ = Nat.factorial (n - u) *
          (n.choose u * (u.choose b * Nat.factorial b * Nat.factorial (u - b))) := by
          rw [hub]; ring
    _ = (Nat.factorial (n - u) * Nat.factorial (u - b) * Nat.factorial b) *
          (n.choose u * u.choose b) := by ring

/-- Diagonal second log-moment under `multinomialMeasure n p`. -/
lemma integral_sq_diag_multinomialMeasure [Fintype ι]
    (n : ℕ) (hn : 2 ≤ n) (p : Convexity.StdSimplex ℝ≥0 ι) (l : ι) :
    (n : ℝ)⁻¹ ^ 2 *
        ∫ k : ι → ℕ, ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2 ∂multinomialMeasure n p =
      ∑ m ∈ Finset.Icc 2 n,
        (((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
          (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
          Real.log (m : ℝ) ^ 2) := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hm_meas : Measurable (fun k : ι → ℕ ↦ k l) := measurable_pi_apply l
  have hf_meas : Measurable (fun m : ℕ ↦ ((m : ℝ) * Real.log (m : ℝ)) ^ 2) :=
    measurable_of_countable _
  rw [show (∫ k : ι → ℕ, ((k l : ℝ) * Real.log (k l : ℝ)) ^ 2 ∂multinomialMeasure n p) =
      ∫ m : ℕ, ((m : ℝ) * Real.log (m : ℝ)) ^ 2 ∂((multinomialMeasure n p).map fun k ↦ k l) from
    (integral_map hm_meas.aemeasurable hf_meas.aestronglyMeasurable).symm]
  rw [map_eval_multinomialMeasure n p l, ProbabilityTheory.integral_binomial]
  simp only [smul_eq_mul, Convexity.StdSimplex.coe_multinomialCellProbability]
  rw [Finset.mul_sum]
  have hsub : Finset.Icc 2 n ⊆ Finset.Iic n := fun m hm ↦
    Finset.mem_Iic.mpr (Finset.mem_Icc.mp hm).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans (by decide) (Finset.mem_Icc.mp hm).1
    have hchoose : m * n.choose m = n * (n - 1).choose (m - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hm1] at h
      linarith
    have hchooseR : (m : ℝ) * (n.choose m : ℝ) = (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) := by
      exact_mod_cast hchoose
    calc
      (n : ℝ)⁻¹ ^ 2 *
          ((n.choose m : ℝ) * (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
            ((m : ℝ) * Real.log (m : ℝ)) ^ 2)
          = (n : ℝ)⁻¹ ^ 2 * (m : ℝ) * ((m : ℝ) * (n.choose m : ℝ)) *
              (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
              Real.log (m : ℝ) ^ 2 := by ring
      _ = (n : ℝ)⁻¹ ^ 2 * (m : ℝ) * ((n : ℝ) * ((n - 1).choose (m - 1) : ℝ)) *
              (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
              Real.log (m : ℝ) ^ 2 := by rw [hchooseR]
      _ = ((m : ℝ) / (n : ℝ)) * ((n - 1).choose (m - 1) : ℝ) *
              (p.weights l : ℝ) ^ m * (1 - (p.weights l : ℝ)) ^ (n - m) *
              Real.log (m : ℝ) ^ 2 := by
            field_simp [hnR_pos.ne']
  · intro m hmIic hmnot
    rw [Finset.mem_Iic] at hmIic
    rw [Finset.mem_Icc, not_and_or] at hmnot
    have hmle1 : m ≤ 1 := by
      rcases hmnot with hm2 | hmn
      · exact Nat.lt_succ_iff.mp (lt_of_not_ge hm2)
      · exact (hmn hmIic).elim
    interval_cases m <;> simp

/-- Off-diagonal cross log-moment under `multinomialMeasure n p` for distinct indices `l ≠ j`. -/
lemma integral_mul_log_pair_multinomialMeasure [Fintype ι]
    (n : ℕ) (hn : 2 ≤ n) (p : Convexity.StdSimplex ℝ≥0 ι) {l j : ι} (hlj : l ≠ j) :
    (n : ℝ)⁻¹ ^ 2 *
        ∫ k : ι → ℕ,
          ((k l : ℝ) * Real.log (k l : ℝ)) * ((k j : ℝ) * Real.log (k j : ℝ))
          ∂multinomialMeasure n p =
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ∑ b ∈ Finset.range (n - 2), (Nat.choose (n - 2) b : ℝ) *
          ∑ a ∈ Finset.range (n - b - 1), (Nat.choose (n - b - 2) a : ℝ) *
            (p.weights l : ℝ) ^ (n - a - b - 1) * (p.weights j : ℝ) ^ (a + 1) *
            (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
  let := Classical.decEq ι
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let q : Convexity.StdSimplex ℝ≥0 (Fin 3) := p.map (pairRestMap l j)
  obtain ⟨hq0, hq1, hq2⟩ := weights_map_pairRestMap p hlj
  let F : (Fin 3 → ℕ) → ℝ := fun c ↦
    ((c 0 : ℝ) * Real.log (c 0 : ℝ)) * ((c 1 : ℝ) * Real.log (c 1 : ℝ))
  have hcomp : (fun k : ι → ℕ ↦
      ((k l : ℝ) * Real.log (k l : ℝ)) * ((k j : ℝ) * Real.log (k j : ℝ))) =
      fun k ↦ F (FunOnFinite.map (pairRestMap l j) k) := by
    ext k
    have hc0 : FunOnFinite.map (pairRestMap l j) k 0 = k l := by
      rw [FunOnFinite.map_apply_apply, filter_pairRestMap_zero]
      simp
    have hc1 : FunOnFinite.map (pairRestMap l j) k 1 = k j := by
      rw [FunOnFinite.map_apply_apply, filter_pairRestMap_one hlj]
      simp
    simp only [F, hc0, hc1]
  have hint_map :
      ∫ k : ι → ℕ, F (FunOnFinite.map (pairRestMap l j) k) ∂multinomialMeasure n p =
        ∫ c : Fin 3 → ℕ, F c ∂multinomialMeasure n q := by
    rw [← map_funOnFinite_map_multinomialMeasure (pairRestMap l j) n p]
    exact (integral_map (FunOnFinite.continuous_map ℕ (pairRestMap l j)).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable).symm
  rw [hcomp, hint_map, integral_multinomialMeasure F n q]
  simp_rw [smul_eq_mul, multinomialWeightReal_def, Fin.prod_univ_three, ← mul_assoc]
  have hpi_eq :
      @Finset.piAntidiag (Fin 3) ℕ (fun a b ↦ Classical.propDecidable (a = b)) _ _ _
        Finset.univ n =
      Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n := by
    congr!
  rw [hpi_eq, sum_piAntidiag_finThree]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, F]
  rw [Finset.mul_sum]
  have hb_sub : Finset.range (n - 2) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hb_sub]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    rw [Finset.mul_sum]
    have hreindex :
        ∑ s ∈ Finset.range (n - b + 1),
          (n : ℝ)⁻¹ ^ 2 *
            ((Nat.multinomial Finset.univ ![n - b - s, s, b] : ℝ) *
              (q.weights 0 : ℝ) ^ (n - b - s) *
              (q.weights 1 : ℝ) ^ s * (q.weights 2 : ℝ) ^ b *
              (((n - b - s : ℕ) : ℝ) * Real.log ((n - b - s : ℕ) : ℝ) *
                ((s : ℝ) * Real.log (s : ℝ)))) =
        ∑ a ∈ Finset.range (n - b - 1),
          (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            ((n - 2).choose b : ℝ) * ((n - b - 2).choose a : ℝ) *
            (p.weights l : ℝ) ^ (n - a - b - 1) * (p.weights j : ℝ) ^ (a + 1) *
            (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
            Real.log ((n - a - b - 1 : ℕ) : ℝ) * Real.log ((a + 1 : ℕ) : ℝ) := by
      have hIcc_sub : Finset.Icc 1 (n - b - 1) ⊆ Finset.range (n - b + 1) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hIcc_sub]
      · refine Finset.sum_bij' (fun s _ ↦ s - 1) (fun a _ ↦ a + 1)
          (fun s hs ↦ ?_) (fun a ha ↦ ?_) (fun s hs ↦ ?_) (fun a ha ↦ ?_) (fun s hs ↦ ?_)
        · rw [Finset.mem_Icc] at hs
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at ha
          rw [Finset.mem_Icc]
          omega
        · rw [Finset.mem_Icc] at hs
          omega
        · rw [Finset.mem_range] at ha
          omega
        · rw [Finset.mem_Icc] at hs
          have hs_le : s ≤ n - b := by omega
          have hmult := multinomial_finThree_eq n b s (by omega) hs_le
          have hc1 : s * (n - b).choose s = (n - b) * (n - b - 1).choose (s - 1) := by
            have h := Nat.add_one_mul_choose_eq (n - b - 1) (s - 1)
            rw [show n - b - 1 + 1 = n - b by omega, show s - 1 + 1 = s by omega] at h
            linarith
          have hc2 : (n - b - s) * (n - b - 1).choose (s - 1) =
              (n - b - 1) * (n - b - 2).choose (s - 1) := by
            by_cases htop : s = n - b - 1
            · subst htop
              have hzero : n - b - (n - b - 1) = 1 := by omega
              have hsub_eq : n - b - 1 - 1 = n - b - 2 := by omega
              have hsym1 : (n - b - 1).choose (n - b - 2) = (n - b - 1).choose 1 := by
                rw [← Nat.choose_symm (by omega)]
                congr 1
                omega
              rw [hzero, one_mul, hsub_eq, hsym1, Nat.choose_one_right, Nat.choose_self, mul_one]
            · have hsym1 : (n - b - 1).choose (s - 1) =
                  (n - b - 1).choose ((n - b - 1) - (s - 1)) :=
                (Nat.choose_symm (by omega)).symm
              have hsym2 : (n - b - 2).choose (s - 1) =
                  (n - b - 2).choose ((n - b - 2) - (s - 1)) :=
                (Nat.choose_symm (by omega)).symm
              have hadd := Nat.add_one_mul_choose_eq (n - b - 2) (n - b - 1 - s)
              rw [show n - b - 2 + 1 = n - b - 1 by omega,
                show n - b - 1 - s + 1 = n - b - s by omega] at hadd
              rw [hsym1, hsym2, show (n - b - 1) - (s - 1) = n - b - s by omega,
                show (n - b - 2) - (s - 1) = n - b - 1 - s by omega]
              linarith
          have hc3 : (n - b) * (n - b - 1) * n.choose b =
              n * (n - 1) * (n - 2).choose b := by
            have hsymn : n.choose b = n.choose (n - b) := (Nat.choose_symm (by omega)).symm
            have hsym2 : (n - 2).choose b = (n - 2).choose (n - 2 - b) :=
              (Nat.choose_symm (by omega)).symm
            have hb1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - b)
            have hb2 := Nat.add_one_mul_choose_eq (n - 2) (n - 2 - b)
            rw [show n - 1 + 1 = n by omega, show n - 1 - b + 1 = n - b by omega] at hb1
            rw [show n - 2 + 1 = n - 1 by omega, show n - 2 - b + 1 = n - 1 - b by omega] at hb2
            have hsub : n - b - 1 = n - 1 - b := by omega
            rw [hsymn]
            calc
              (n - b) * (n - b - 1) * n.choose (n - b)
                  = (n - b - 1) * (n.choose (n - b) * (n - b)) := by ring
              _ = (n - b - 1) * (n * (n - 1).choose (n - 1 - b)) := by rw [← hb1]
              _ = n * ((n - 1).choose (n - 1 - b) * (n - 1 - b)) := by rw [hsub]; ring
              _ = n * ((n - 1) * (n - 2).choose (n - 2 - b)) := by rw [← hb2]
              _ = n * (n - 1) * (n - 2).choose (n - 2 - b) := by ring
              _ = n * (n - 1) * (n - 2).choose b := by rw [← hsym2]
          have hcombNat :
              Nat.multinomial Finset.univ ![n - b - s, s, b] * (n - b - s) * s =
                n * (n - 1) * (n - 2).choose b * (n - b - 2).choose (s - 1) := by
            calc
              Nat.multinomial Finset.univ ![n - b - s, s, b] * (n - b - s) * s
                  = n.choose b * (n - b - s) * (s * (n - b).choose s) := by
                      rw [hmult]; ring
              _ = n.choose b * (n - b) * ((n - b - s) * (n - b - 1).choose (s - 1)) := by
                    rw [hc1]; ring
              _ = ((n - b) * (n - b - 1) * n.choose b) * (n - b - 2).choose (s - 1) := by
                    rw [hc2]; ring
              _ = n * (n - 1) * (n - 2).choose b * (n - b - 2).choose (s - 1) := by
                    rw [hc3]
          have hcombR :
              (Nat.multinomial Finset.univ ![n - b - s, s, b] : ℝ) *
                  ((n - b - s : ℕ) : ℝ) * (s : ℝ) =
                (n : ℝ) * ((n - 1 : ℕ) : ℝ) *
                  ((n - 2).choose b : ℝ) * ((n - b - 2).choose (s - 1) : ℝ) := by
            exact_mod_cast hcombNat
          have hsub1 : n - (s - 1) - b - 1 = n - b - s := by omega
          have hsub2 : s - 1 + 1 = s := by omega
          rw [hq0, hq1, hq2, hsub1, hsub2]
          calc
            (n : ℝ)⁻¹ ^ 2 *
                ((Nat.multinomial Finset.univ ![n - b - s, s, b] : ℝ) *
                  (p.weights l : ℝ) ^ (n - b - s) *
                  (p.weights j : ℝ) ^ s *
                  (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
                  (((n - b - s : ℕ) : ℝ) * Real.log ((n - b - s : ℕ) : ℝ) *
                    ((s : ℝ) * Real.log (s : ℝ))))
                = (n : ℝ)⁻¹ ^ 2 *
                    ((Nat.multinomial Finset.univ ![n - b - s, s, b] : ℝ) *
                      ((n - b - s : ℕ) : ℝ) * (s : ℝ)) *
                    (p.weights l : ℝ) ^ (n - b - s) *
                    (p.weights j : ℝ) ^ s *
                    (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
                    Real.log ((n - b - s : ℕ) : ℝ) *
                    Real.log (s : ℝ) := by ring
            _ = (n : ℝ)⁻¹ ^ 2 *
                    ((n : ℝ) * ((n - 1 : ℕ) : ℝ) *
                      ((n - 2).choose b : ℝ) * ((n - b - 2).choose (s - 1) : ℝ)) *
                    (p.weights l : ℝ) ^ (n - b - s) *
                    (p.weights j : ℝ) ^ s *
                    (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
                    Real.log ((n - b - s : ℕ) : ℝ) *
                    Real.log (s : ℝ) := by
                      rw [hcombR]
            _ = (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
                    ((n - 2).choose b : ℝ) * ((n - b - 2).choose (s - 1) : ℝ) *
                    (p.weights l : ℝ) ^ (n - b - s) *
                    (p.weights j : ℝ) ^ s *
                    (1 - (p.weights l : ℝ) - (p.weights j : ℝ)) ^ b *
                    Real.log ((n - b - s : ℕ) : ℝ) *
                    Real.log (s : ℝ) := by
                      field_simp [hnR_pos.ne']
      · intro s hsRange hsNotIcc
        rw [Finset.mem_range] at hsRange
        rw [Finset.mem_Icc, not_and_or] at hsNotIcc
        rcases hsNotIcc with hs0 | hsTop
        · have hs_eq0 : s = 0 := by omega
          rw [hs_eq0]
          simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
        · have hs_eqTop : s = n - b := by omega
          have hzero : n - b - s = 0 := by omega
          rw [hzero]
          simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
    rw [hreindex]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  · intro b hbRange hbNot
    rw [Finset.mem_range] at hbRange hbNot
    have hb_ge : n - 2 ≤ b := le_of_not_gt hbNot
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hcases : s = 0 ∨ s = 1 ∨ n - b - s = 0 := by omega
    rcases hcases with rfl | rfl | h0
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
    · simp only [Nat.cast_one, Real.log_one, mul_zero]
    · rw [h0]
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero]

/-- Binomial normalization identity
`∑_{a=0}^m C(m, a) ∑_l p_l^{m+1-a} (1 - p_l)^a = 1`. -/
lemma sum_binom_simplex_eq_one [Fintype ι]
    (m : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ a ∈ Finset.range (m + 1),
      (m.choose a : ℝ) * ∑ l : ι, (p.weights l : ℝ) ^ (m + 1 - a) * (1 - (p.weights l : ℝ)) ^ a =
    1 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ l : ι,
      (∑ a ∈ Finset.range (m + 1),
        (m.choose a : ℝ) * ((p.weights l : ℝ) ^ (m + 1 - a) * (1 - (p.weights l : ℝ)) ^ a)) =
      (p.weights l : ℝ) := by
    intro l
    have hpow := (add_pow (1 - (p.weights l : ℝ)) (p.weights l : ℝ) m).symm
    rw [sub_add_cancel, one_pow] at hpow
    calc
      ∑ a ∈ Finset.range (m + 1),
          (m.choose a : ℝ) * ((p.weights l : ℝ) ^ (m + 1 - a) * (1 - (p.weights l : ℝ)) ^ a)
          = (p.weights l : ℝ) * ∑ a ∈ Finset.range (m + 1),
              (1 - (p.weights l : ℝ)) ^ a * (p.weights l : ℝ) ^ (m - a) * (m.choose a : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.mem_range] at ha
            have hsub : m + 1 - a = (m - a) + 1 := by omega
            rw [hsub, pow_succ']
            ring
      _ = (p.weights l : ℝ) * 1 := by
            rw [hpow]
      _ = (p.weights l : ℝ) := mul_one _
  simp_rw [hterm]
  exact sum_coe_weights_simplex p

end ExactMoments

end Papers.arxiv_2209_07650

end
