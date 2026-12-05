module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Bancal, Pavel Sekatski, "Simple
   Buehler-optimal confidence intervals on the average success probability of independent
   Bernoulli trials", arXiv:2212.12558v1, https://arxiv.org/abs/2212.12558v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12558.AlphaDagQuarter
public import Papers.arxiv_2212_12558.ConfidenceIntervals
public import Papers.arxiv_2212_12558.LinearBounds
public import Papers.arxiv_2212_12558.Optimality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Simple Confidence Bounds, Illustrations, and Sequential Sampling

This module formalizes Corollary 1 (`\label{simpleBound}`), the Figure 1 benchmark properties
(`\label{fig1}`), and Section 6.1 (sequential sampling with and without independence) of Bancal and
Sekatski (2022, `arXiv:2212.12558`):

- Corollary 1 (`\label{simpleBound}`): validity of the simple confidence intervals
  `1 - \alpha ≤ P(\hat q^g_\alpha(n\bar T, n) ≤ \bar q)` (`\label{eq:confIntSimple1}`) and
  `1 - \alpha ≤ P(\bar q ≤ 1 - \hat q^g_\alpha(n - n\bar T, n))` (`\label{eq:confIntSimple2}`),
  and equality `\hat q^g = \hat q^f` whenever `n\bar T ≤ 1`, `\alpha ≤ \alpha^*(n\bar T, n)`, or
  `\alpha ≤ 1/4` (using `one_fourth_le_alphaStar` from `AlphaDagQuarter`).
- Section 6 / Figure 1 (`\label{fig1}`): general positivity
  `0 < \hat q^g_\alpha(k, n) ≤ \hat q^f_\alpha(k, n)` for `1 ≤ k ≤ n` and `0 < \alpha ≤ 1`; the
  `n = 20, \alpha = 0.05` evaluation
  `\hat q^f_{1/20}(1, 20) = \hat q^g_{1/20}(1, 20) = 1/400 > \hat q^1 = 0 > \hat q^H`; and the
  `n = 100, k = 10` comparison showing `\hat q^H_\alpha(10, 100) ≤ 0 ↔ \alpha ≤ \exp(-2)`.
- Section 6.1 (`main.tex:909-924`): definitions `pathwiseCondSuccessProb` and `seqCondMean` of the
  pathwise conditional probability `q_i = P(T_i = 1 \mid T_0 = t_0, \dots, T_{i-1} = t_{i-1})`
  and its pathwise average `\bar q`; validity under independent sequential sampling; and an explicit
  4-point discrete counterexample (`n = 3, \alpha = 1/4`) refuting the Section 6.1 claim that
  `\hat q^f_\alpha` and `\hat q^g_\alpha` remain valid for non-independent sequential sampling.

## Main declarations

- `Papers.«arxiv-2212.12558».qHatG_le_mean_poissonBinomial`,
  `Papers.«arxiv-2212.12558».iIndepFun.qHatG_le_mean_prob`,
  `Papers.«arxiv-2212.12558».mean_le_one_sub_qHatG_poissonBinomial`,
  `Papers.«arxiv-2212.12558».iIndepFun.mean_le_one_sub_qHatG_prob`: validity of `\hat q^g`
  (Corollary 1, `\label{simpleBound}`, `\label{eq:confIntSimple1}`, `\label{eq:confIntSimple2}`).
- `Papers.«arxiv-2212.12558».qHatG_eq_qHatF_of_le_quarter`,
  `Papers.«arxiv-2212.12558».qHatG_eq_qHatF_of_conditions`,
  `Papers.«arxiv-2212.12558».one_sub_qHatG_eq_one_sub_qHatF_of_conditions`: agreement between
  `\hat q^g` and `\hat q^f` for `k ≤ 1`, `\alpha ≤ \alpha^*`, or `\alpha ≤ 1/4`.
- `Papers.«arxiv-2212.12558».qHatG_pos`, `Papers.«arxiv-2212.12558».qHatF_pos`,
  `Papers.«arxiv-2212.12558».fig1_a_one_twenty`,
  `Papers.«arxiv-2212.12558».fig1_b_hoeffding_nonpos_iff`,
  `Papers.«arxiv-2212.12558».fig1_b_hoeffding_neg_witness`,
  `Papers.«arxiv-2212.12558».fig1_b_pos`: Figure 1 quantitative properties.
- `Papers.«arxiv-2212.12558».pathwiseCondSuccessProb`, `Papers.«arxiv-2212.12558».seqCondMean`,
  `Papers.«arxiv-2212.12558».iIndepFun.ae_seqCondMean_eq`,
  `Papers.«arxiv-2212.12558».iIndepFun.qHatF_le_seqCondMean_prob`,
  `Papers.«arxiv-2212.12558».iIndepFun.qHatG_le_seqCondMean_prob`: independent sequential sampling
  (`main.tex:910`).
- `Papers.«arxiv-2212.12558».sequential_dependent_counterexample` and
  `Papers.«arxiv-2212.12558».exists_sequential_dependent_counterexample`: refutation of the
  non-independent sequential extension claimed in Section 6.1 (`main.tex:912-924`).

## Source correspondence

From `main.tex` (`arXiv:2212.12558`):
- Section 5 (`\label{simpleBound}`, `\label{eq:confIntSimple1}`, `\label{eq:confIntSimple2}`):
  `qHatG_le_mean_poissonBinomial`, `iIndepFun.qHatG_le_mean_prob`,
  `mean_le_one_sub_qHatG_poissonBinomial`, `iIndepFun.mean_le_one_sub_qHatG_prob`,
  `qHatG_eq_qHatF_of_le_quarter`, `qHatG_eq_qHatF_of_conditions`,
  `one_sub_qHatG_eq_one_sub_qHatF_of_conditions`.
- Section 6 (`\label{fig1}`): `qHatG_pos`, `qHatF_pos`, `fig1_a_one_twenty`,
  `fig1_b_hoeffding_nonpos_iff`, `fig1_b_hoeffding_neg_witness`, `fig1_b_pos`.
- Section 6.1 (`main.tex:909-924`): `pathwiseCondSuccessProb`, `seqCondMean`,
  `iIndepFun.ae_seqCondMean_eq`, `iIndepFun.qHatF_le_seqCondMean_prob`,
  `iIndepFun.qHatG_le_seqCondMean_prob`, `sequential_dependent_counterexample`,
  `exists_sequential_dependent_counterexample`.

## Formalization notes

Section 6.1 (`main.tex:912-924`) claims that for non-independent
sequential Bernoulli trials `T_0, ..., T_{n-1}`, defining pathwise conditional probabilities
`q_i = P(T_i = 1 | T_0 = t_0, ..., T_{i-1} = t_{i-1})` allows `\hat q^f_\alpha` and
`\hat q^g_\alpha` to yield valid confidence intervals for the pathwise average `\bar q`. This is
refuted at `n = 3, \alpha = 1/4` by `sequential_dependent_counterexample` (and
`exists_sequential_dependent_counterexample`), where coverage equals `147 / 200 < 3 / 4`; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2212_12558

/-! ### Corollary 1 (`\label{simpleBound}`, `\label{eq:confIntSimple1}`,
`\label{eq:confIntSimple2}`) -/

/-- Lower one-sided confidence interval of Corollary 1 (`\label{simpleBound}`,
`\label{eq:confIntSimple1}`) in Poisson–binomial measure form:
`1 - α ≤ P(\hat q^g_\alpha(n\bar T, n) ≤ \bar q)`. -/
theorem qHatG_le_mean_poissonBinomial {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | qHatG α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  let n := Fintype.card ι
  set q : ℝ := (∑ i, (p i : ℝ)) / n
  have hlow := qHatF_le_mean_poissonBinomial hι p hα0 hα1
  have hinter : (poissonBinomialMeasure p).real ({k : ℕ | qHatF α k n ≤ q} ∩ Iic n) =
      (poissonBinomialMeasure p).real {k : ℕ | qHatF α k n ≤ q} := by
    have hcard1 : poissonBinomialMeasure p (Iic n) = 1 := poissonBinomialMeasure_Iic_card p
    have hcompl0 : poissonBinomialMeasure p (Iic n)ᶜ = 0 := by
      rw [measure_compl .of_discrete (measure_ne_top _ _), hcard1, measure_univ, tsub_self]
    have hdiff0 : poissonBinomialMeasure p ({k : ℕ | qHatF α k n ≤ q} \ Iic n) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hcompl0
    have hsplit := measure_inter_add_sdiff {k : ℕ | qHatF α k n ≤ q}
      (measurableSet_Iic (a := n)) (μ := poissonBinomialMeasure p)
    rw [hdiff0, add_zero] at hsplit
    rw [measureReal_def, measureReal_def, hsplit]
  have hsub : {k : ℕ | qHatF α k n ≤ q} ∩ Iic n ⊆ {k : ℕ | qHatG α k n ≤ q} := by
    rintro k ⟨hkf, hkn⟩
    simp only [Set.mem_ofPred_eq, mem_Iic] at hkf hkn ⊢
    exact (qHatG_le_qHatF hα1 hι hkn).trans hkf
  have hmono : (poissonBinomialMeasure p).real ({k : ℕ | qHatF α k n ≤ q} ∩ Iic n) ≤
      (poissonBinomialMeasure p).real {k : ℕ | qHatG α k n ≤ q} :=
    measureReal_mono hsub
  rw [hinter] at hmono
  exact hlow.trans hmono

/-- Lower one-sided confidence interval of Corollary 1 (`\label{simpleBound}`,
`\label{eq:confIntSimple1}`) for independent Bernoulli random variables `X_i` with
`HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.qHatG_le_mean_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real
      {ω | qHatG α (∑ i, X i ω) (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | qHatG α (∑ i, X i ω) (Fintype.card ι) ≤
        (∑ i, (p i : ℝ)) / Fintype.card ι} =
      (poissonBinomialMeasure p).real
        {k : ℕ | qHatG α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact qHatG_le_mean_poissonBinomial hι p hα0 hα1

/-- Upper one-sided confidence interval of Corollary 1 (`\label{simpleBound}`,
`\label{eq:confIntSimple2}`) in Poisson–binomial measure form:
`1 - α ≤ P(\bar q ≤ 1 - \hat q^g_\alpha(n - n\bar T, n))`. -/
theorem mean_le_one_sub_qHatG_poissonBinomial {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatG α (Fintype.card ι - k) (Fintype.card ι)} := by
  have hlow := mean_le_one_sub_qHatF_poissonBinomial hι p hα0 hα1
  have hsub : {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatF α (Fintype.card ι - k) (Fintype.card ι)} ⊆
      {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatG α (Fintype.card ι - k) (Fintype.card ι)} := by
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    linarith [qHatG_le_qHatF hα1 hι (Nat.sub_le (Fintype.card ι) k)]
  exact hlow.trans (measureReal_mono hsub)

/-- Upper one-sided confidence interval of Corollary 1 (`\label{simpleBound}`,
`\label{eq:confIntSimple2}`) for independent Bernoulli random variables `X_i` with
`HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.mean_le_one_sub_qHatG_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real
      {ω | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatG α (Fintype.card ι - ∑ i, X i ω) (Fintype.card ι)} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatG α (Fintype.card ι - ∑ i, X i ω) (Fintype.card ι)} =
      (poissonBinomialMeasure p).real
        {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
          1 - qHatG α (Fintype.card ι - k) (Fintype.card ι)} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact mean_le_one_sub_qHatG_poissonBinomial hι p hα0 hα1

/-- Agreement of `\hat q^g_\alpha(k, n)` and `\hat q^f_\alpha(k, n)` for all `0 ≤ \alpha ≤ 1/4`
(`k ≤ n`, `1 ≤ n`; Corollary 1, `\label{simpleBound}`). -/
theorem qHatG_eq_qHatF_of_le_quarter {α : ℝ} (hα0 : 0 ≤ α) (hαq : α ≤ 1 / 4)
    {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    qHatG α k n = qHatF α k n := by
  by_cases hk1 : k ≤ 1
  · exact qHatG_eq_qHatF_of_le_one hα0 (by linarith) hn hk1
  · have hstar : 1 / 4 ≤ alphaStar k n := one_fourth_le_alphaStar (by omega) hkn
    exact qHatG_eq_qHatF_of_le_alphaStar hn hkn (hαq.trans hstar)

/-- Full agreement clause of Corollary 1 (`\label{simpleBound}`): `\hat q^g_\alpha(k, n)` equals
`\hat q^f_\alpha(k, n)` whenever `k ≤ 1`, `\alpha ≤ \alpha^*(k, n)`, or `\alpha ≤ 1/4`. -/
theorem qHatG_eq_qHatF_of_conditions {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (hcond : k ≤ 1 ∨ α ≤ alphaStar k n ∨ α ≤ 1 / 4) :
    qHatG α k n = qHatF α k n := by
  rcases hcond with hk1 | hstar | hq
  · exact qHatG_eq_qHatF_of_le_one hα0 hα1 hn hk1
  · exact qHatG_eq_qHatF_of_le_alphaStar hn hkn hstar
  · exact qHatG_eq_qHatF_of_le_quarter hα0 hq hn hkn

/-- Upper-interval agreement clause of Corollary 1 (`\label{simpleBound}`):
`1 - \hat q^g_\alpha(n - k, n) = 1 - \hat q^f_\alpha(n - k, n)` whenever `n - k ≤ 1`,
`\alpha ≤ \alpha^*(n - k, n)`, or `\alpha ≤ 1/4`. -/
theorem one_sub_qHatG_eq_one_sub_qHatF_of_conditions {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {k n : ℕ} (hn : 1 ≤ n)
    (hcond : n - k ≤ 1 ∨ α ≤ alphaStar (n - k) n ∨ α ≤ 1 / 4) :
    1 - qHatG α (n - k) n = 1 - qHatF α (n - k) n := by
  rw [qHatG_eq_qHatF_of_conditions hα0 hα1 hn (Nat.sub_le n k) hcond]

/-! ### Quantitative properties and Figure 1 illustrations (`\label{fig1}`, Section 6) -/

/-- Whenever at least one trial succeeds (`1 ≤ k ≤ n`) and `0 < α`, the simple lower
confidence bound `\hat q^g_\alpha(k, n)` is strictly positive (`main.tex:905`). -/
theorem qHatG_pos {α : ℝ} (hα0 : 0 < α) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < qHatG α k n := by
  have hn : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [qHatG_one_eq hn hα0.le]
    exact div_pos hα0 hn_pos
  · by_cases hlt : α < alphaStar k n
    · rw [qHatG_of_pos_of_lt hk hlt]
      have ha : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hb : (0 : ℝ) < (n : ℝ) - k + 1 := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hkn
        linarith
      exact (inverseRegularizedIncompleteBeta_mem_Ioo ha hb hα0
        (hlt.trans (alphaStar_lt_one hk hkn))).1
    · have hle : alphaStar k n ≤ α := not_lt.mp hlt
      rw [qHatG_of_pos_of_le hk hle]
      have h1m_pos : 0 < 1 - alphaStar k n := sub_pos.mpr (alphaStar_lt_one hk hkn)
      have hfrac : (1 - α) / (1 - alphaStar k n) ≤ 1 :=
        (div_le_one h1m_pos).mpr (by linarith)
      have hk_gt : (1 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hdiv : ((k : ℝ) - (1 - α) / (1 - alphaStar k n)) / n =
          (k : ℝ) / n - (1 - α) / ((n : ℝ) * (1 - alphaStar k n)) := by
        field_simp [hn_pos.ne', h1m_pos.ne']
      rw [← hdiv]
      exact div_pos (by linarith) hn_pos

/-- Whenever at least one trial succeeds (`1 ≤ k ≤ n`) and `0 < α ≤ 1`, the Buehler-optimal lower
confidence bound `\hat q^f_\alpha(k, n)` is strictly positive (`main.tex:905`). -/
theorem qHatF_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < qHatF α k n :=
  (qHatG_pos hα0 hk hkn).trans_le (qHatG_le_qHatF hα1 (hk.trans hkn) hkn)

/-- Figure 1(a) benchmarks (`n = 20, \alpha = 1/20`, `main.tex:904`): `\hat q^g = \hat q^f` across
all `k ≤ 20`, with single-success evaluation
`\hat q^f_{1/20}(1, 20) = \hat q^g_{1/20}(1, 20) = 1 / 400`, while `\hat q^1_{1/20}(1, 20) = 0`
and `\hat q^H_{1/20}(1, 20) < 0`. -/
theorem fig1_a_one_twenty :
    (∀ k ≤ 20, qHatG (1 / 20) k 20 = qHatF (1 / 20) k 20) ∧
    qHatF (1 / 20) 1 20 = 1 / 400 ∧
    qHatG (1 / 20) 1 20 = 1 / 400 ∧
    qHatOne (1 / 20) 1 20 = 0 ∧
    qHatH (1 / 20) 1 20 < 0 := by
  have hg1 : qHatG (1 / 20) 1 20 = 1 / 400 := by
    rw [qHatG_one_eq (by norm_num) (by norm_num)]
    norm_num
  have hf1 : qHatF (1 / 20) 1 20 = 1 / 400 := by
    rw [← qHatG_eq_qHatF_of_le_one (by norm_num) (by norm_num) (by norm_num) le_rfl, hg1]
  have hh1 : qHatH (1 / 20) 1 20 < 0 := by
    rw [qHatH_def]
    have hlog20 : 1 < Real.log 20 := by
      have hexp : Real.exp 1 < 20 := Real.exp_one_lt_three.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hneg_log : -Real.log (1 / 20) = Real.log 20 := by
      rw [one_div, Real.log_inv, neg_neg]
    have harg : (1 / 20 : ℝ) ^ 2 < -Real.log (1 / 20) / (2 * (20 : ℕ)) := by
      rw [hneg_log]
      norm_num
      linarith
    have hsqrt : (1 / 20 : ℝ) < Real.sqrt (-Real.log (1 / 20) / (2 * (20 : ℕ))) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) harg
    norm_num at hsqrt ⊢
    linarith
  refine ⟨fun k hk ↦ qHatG_eq_qHatF_of_le_quarter (by norm_num) (by norm_num) (by norm_num) hk,
    hf1, hg1, qHatOne_of_le_one (1 / 20) le_rfl 20, hh1⟩

/-- Figure 1(b) threshold (`n = 100, k = 10`, `main.tex:905`): Hoeffding's bound
`\hat q^H_\alpha(10, 100)` is nonpositive iff `0 < \alpha ≤ \exp(-2)` (for `0 < α ≤ 1`). -/
theorem fig1_b_hoeffding_nonpos_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    qHatH α 10 100 ≤ 0 ↔ α ≤ Real.exp (-2) := by
  rw [qHatH_def]
  have h100 : (((10 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) = 1 / 10 := by norm_num
  have h200 : 2 * ((100 : ℕ) : ℝ) = 200 := by norm_num
  rw [h100, h200]
  have hsqrt_iff : 1 / 10 ≤ Real.sqrt (-Real.log α / 200) ↔ 2 ≤ -Real.log α := by
    have hnonneg : 0 ≤ -Real.log α / 200 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hα0.le hα1)) (by norm_num)
    constructor
    · intro h
      have hsq := pow_le_pow_left₀ (by norm_num) h 2
      rw [Real.sq_sqrt hnonneg] at hsq
      linarith
    · intro h
      have harg : (1 / 10 : ℝ) ^ 2 ≤ -Real.log α / 200 := by linarith
      simpa using Real.sqrt_le_sqrt harg
  have hlog_iff : Real.log α ≤ -2 ↔ α ≤ Real.exp (-2) := Real.log_le_iff_le_exp hα0
  constructor
  · intro hq
    exact hlog_iff.mp (by linarith [hsqrt_iff.mp (by linarith)])
  · intro hα
    have h1 := hsqrt_iff.mpr (by linarith [hlog_iff.mpr hα])
    linarith

/-- Figure 1(b) numerical confirmation (`main.tex:905`): `0.1353 < \exp(-2) < 0.1354` (justifying
`\alpha \lesssim 0.14`) and concrete non-trivial Hoeffding failure `\hat q^H_{1/8}(10, 100) < 0`. -/
theorem fig1_b_hoeffding_neg_witness :
    (0.1353 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 0.1354 ∧ qHatH (1 / 8) 10 100 < 0 := by
  have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hlow : (0.1353 : ℝ) < Real.exp (-2) := by
    rw [hexp2]
    nlinarith [Real.exp_neg_one_gt_d9]
  have hhigh : Real.exp (-2) < 0.1354 := by
    rw [hexp2]
    nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1)]
  have hh : qHatH (1 / 8) 10 100 < 0 := by
    rw [qHatH_def]
    have hneg : -Real.log (1 / 8) = 3 * Real.log 2 := by
      rw [one_div, Real.log_inv, neg_neg, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.log_pow]
      ring
    have harg : (1 / 10 : ℝ) ^ 2 < -Real.log (1 / 8) / (2 * ((100 : ℕ) : ℝ)) := by
      rw [hneg]
      linarith [Real.log_two_gt_d9]
    have hsqrt : (1 / 10 : ℝ) < Real.sqrt (-Real.log (1 / 8) / (2 * ((100 : ℕ) : ℝ))) := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) harg
    norm_num at hsqrt ⊢
    linarith
  exact ⟨hlow, hhigh, hh⟩

/-- Figure 1(b) positivity (`main.tex:905`): for `n = 100, k = 10` and every `0 < \alpha ≤ 1`,
both `\hat q^g_\alpha(10, 100)` and `\hat q^f_\alpha(10, 100)` are strictly positive. -/
theorem fig1_b_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < qHatG α 10 100 ∧ 0 < qHatF α 10 100 :=
  ⟨qHatG_pos hα0 (by norm_num) (by norm_num), qHatF_pos hα0 hα1 (by norm_num) (by norm_num)⟩

/-! ### Section 6.1: Sequential sampling with and without independence (`main.tex:909-924`) -/

/-- Pathwise conditional success probability
`q_i(\omega) = P(T_i = 1 \mid T_0 = T_0(\omega), \dots, T_{i-1} = T_{i-1}(\omega))`
at round `i : Fin n` along realization `\omega : \Omega` (`main.tex:922`). -/
def pathwiseCondSuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℕ) (i : Fin n) (ω : Ω) : ℝ :=
  P.real {ω' | (∀ j : Fin n, j < i → X j ω' = X j ω) ∧ X i ω' = 1} /
    P.real {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω}

/-- Definitional unfolding of `pathwiseCondSuccessProb`. -/
lemma pathwiseCondSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℕ) (i : Fin n) (ω : Ω) :
    pathwiseCondSuccessProb P X i ω =
      P.real {ω' | (∀ j : Fin n, j < i → X j ω' = X j ω) ∧ X i ω' = 1} /
        P.real {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} := by
  rw [pathwiseCondSuccessProb]

/-- Pathwise average conditional success probability
`\bar q(\omega) = \frac{1}{n} \sum_{i=0}^{n-1} q_i(\omega)` along a single realization `\omega`
(`main.tex:920-924`). -/
def seqCondMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℕ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, pathwiseCondSuccessProb P X i ω) / n

/-- Definitional unfolding of `seqCondMean`. -/
lemma seqCondMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℕ) (ω : Ω) :
    seqCondMean P X ω = (∑ i : Fin n, pathwiseCondSuccessProb P X i ω) / n := by
  rw [seqCondMean]

section SequentialHelpers

private lemma bernoulliMeasure_real_singleton_one (p : unitInterval) :
    (Ber((1 : ℕ), 0, p)).real ({1} : Set ℕ) = (p : ℝ) := by
  rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem p .of_discrete (by simp) (by simp)]
  simp

private lemma ae_seqCondProb_eq_of_iIndepFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℕ} {p : Fin n → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (i : Fin n) :
    ∀ᵐ ω ∂P, pathwiseCondSuccessProb P X i ω = (p i : ℝ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Finset (Fin n) := Finset.univ.filter (· < i)
  let π : Ω → (S → ℕ) := fun ω j ↦ X j.1 ω
  let bad : Set (S → ℕ) := {t : S → ℕ | P (π ⁻¹' {t}) = 0}
  have hbad_null : P (π ⁻¹' bad) = 0 := by
    have hsub : π ⁻¹' bad ⊆ ⋃ t ∈ bad, π ⁻¹' {t} := by
      intro ω hω
      exact Set.mem_biUnion hω rfl
    have hbi : P (⋃ t ∈ bad, π ⁻¹' {t}) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff (Set.to_countable bad)).mpr fun _ ht ↦ ht
    exact measure_mono_null hsub hbi
  have hnot_bad : ∀ᵐ ω ∂P, π ω ∉ bad := by
    rw [ae_iff]
    have hset : {ω | ¬ π ω ∉ bad} = π ⁻¹' bad := by
      ext ω
      simp [Set.mem_preimage]
    rw [hset]
    exact hbad_null
  refine hnot_bad.mono fun ω hω ↦ ?_
  have hpref_ne : P {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} ≠ 0 := by
    have heq : {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} = π ⁻¹' {π ω} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, S, π,
        Subtype.forall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    exact hω
  have hpref_real_ne : P.real {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} ≠ 0 := by
    rw [measureReal_def]
    intro h0
    have htop : P {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} ≠ ⊤ := measure_ne_top _ _
    exact hpref_ne ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right htop)
  have hdisj : Disjoint S {i} := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hind_pair : IndepFun π (X i) P := by
    have hfin := hindep.indepFun_finset₀ S {i} hdisj (fun j ↦ (hX j).aemeasurable)
    have hm1 : Measurable (fun f : (j : S) → ℕ ↦ f) := measurable_id
    have hm2 :
        Measurable (fun f : (j : ({i} : Finset (Fin n))) → ℕ ↦
          f ⟨i, Finset.mem_singleton_self i⟩) :=
      measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin n)))
    exact hfin.comp hm1 hm2
  have hinter_meas : P ({ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} ∩ {ω' | X i ω' = 1}) =
      P {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} * P {ω' | X i ω' = 1} := by
    have hA_eq : {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} = π ⁻¹' {π ω} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, S, π,
        Subtype.forall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hB_eq : {ω' | X i ω' = 1} = X i ⁻¹' {1} := rfl
    rw [hA_eq, hB_eq]
    exact hind_pair.measure_inter_preimage_eq_mul {π ω} {1} MeasurableSet.of_discrete
      MeasurableSet.of_discrete
  have hXi_real : P.real {ω' | X i ω' = 1} = (p i : ℝ) := by
    have heq : P {ω' | X i ω' = 1} = Ber((1 : ℕ), 0, p i) {1} := by
      rw [← (hX i).map_eq, Measure.map_apply_of_aemeasurable (hX i).aemeasurable .of_discrete]
      rfl
    rw [measureReal_def, heq, ← measureReal_def, bernoulliMeasure_real_singleton_one]
  rw [pathwiseCondSuccessProb_def]
  have hnum_eq : {ω' | (∀ j : Fin n, j < i → X j ω' = X j ω) ∧ X i ω' = 1} =
      {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω} ∩ {ω' | X i ω' = 1} := rfl
  rw [hnum_eq, measureReal_def, hinter_meas, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hXi_real, mul_div_cancel_left₀ _ hpref_real_ne]

end SequentialHelpers

/-- Under independent sequential Bernoulli sampling `X_i` with `HasLaw (X i) Ber(1, 0, p i) P`
(`1 ≤ n`), the pathwise conditional average `seqCondMean P X` agrees `P`-almost everywhere with
the unconditional average success probability `(∑ i, (p i : ℝ)) / n` (`main.tex:910`). -/
theorem iIndepFun.ae_seqCondMean_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℕ} {p : Fin n → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) :
    seqCondMean P X =ᵐ[P] fun _ ↦ (∑ i, (p i : ℝ)) / n := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, pathwiseCondSuccessProb P X i ω = (p i : ℝ) :=
    ae_all_iff.mpr fun i ↦ ae_seqCondProb_eq_of_iIndepFun hindep hX i
  refine hall.mono fun ω hω ↦ ?_
  rw [seqCondMean_def]
  simp_rw [hω]

/-- Independent sequential validity of `\hat q^f_\alpha` with respect to `seqCondMean`
(`main.tex:910`): for `1 ≤ n` and `α ∈ [0, 1]`,
`1 - \alpha ≤ P(\hat q^f_\alpha(n\bar T, n) ≤ \bar q(\omega))`. -/
theorem iIndepFun.qHatF_le_seqCondMean_prob {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℕ} {p : Fin n → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcov := iIndepFun.qHatF_le_mean_prob hindep hX (by simp; omega) hα0 hα1
  simp only [Fintype.card_fin] at hcov
  have hae := iIndepFun.ae_seqCondMean_eq hindep hX
  have hnull : P ({ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
      {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro ω hω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hω ⊢
    intro heq
    linarith [hω.1, hω.2, heq]
  have hle : P.real {ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} ≤
      P.real {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω} := by
    have hsub : {ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} ⊆
        {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω} ∪
          ({ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
            {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω}) :=
      fun ω hω ↦ by by_cases h : ω ∈ {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω} <;>
        [exact Or.inl h; exact Or.inr ⟨hω, h⟩]
    have h1 := measureReal_mono hsub (μ := P)
    have h2 := measureReal_union_le
      {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω}
      ({ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
        {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω}) (μ := P)
    have h0 : P.real ({ω | qHatF α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
        {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω}) = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    linarith
  exact hcov.trans hle

/-- Independent sequential validity of `\hat q^g_\alpha` with respect to `seqCondMean`
(`main.tex:910`): for `1 ≤ n` and `α ∈ [0, 1]`,
`1 - \alpha ≤ P(\hat q^g_\alpha(n\bar T, n) ≤ \bar q(\omega))`. -/
theorem iIndepFun.qHatG_le_seqCondMean_prob {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℕ} {p : Fin n → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcov := iIndepFun.qHatG_le_mean_prob hindep hX (by simp; omega) hα0 hα1
  simp only [Fintype.card_fin] at hcov
  have hae := iIndepFun.ae_seqCondMean_eq hindep hX
  have hnull : P ({ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
      {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro ω hω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hω ⊢
    intro heq
    linarith [hω.1, hω.2, heq]
  have hle : P.real {ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} ≤
      P.real {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω} := by
    have hsub : {ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} ⊆
        {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω} ∪
          ({ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
            {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω}) :=
      fun ω hω ↦ by by_cases h : ω ∈ {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω} <;>
        [exact Or.inl h; exact Or.inr ⟨hω, h⟩]
    have h1 := measureReal_mono hsub (μ := P)
    have h2 := measureReal_union_le
      {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω}
      ({ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
        {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω}) (μ := P)
    have h0 : P.real ({ω | qHatG α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} \
        {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω}) = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    linarith
  exact hcov.trans hle

section DependentCounterexample

private lemma regularizedIncompleteBeta_two_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta 2 2 x = 3 * x ^ 2 - 2 * x ^ 3 := by
  have hstep := regularizedIncompleteBeta_add_one_left one_pos (by norm_num : (0 : ℝ) < 2) hx0 hx1
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hstep
  rw [hstep, regularizedIncompleteBeta_one_left (by norm_num) hx0 hx1, beta_one_left (by norm_num)]
  simp only [Real.rpow_one, Real.rpow_two]
  ring

private lemma seqMeasure_apply_fin4 (E : Set (Fin 4)) :
    (((25 / 200 : ℝ≥0∞) • Measure.dirac (0 : Fin 4) +
      (28 / 200 : ℝ≥0∞) • Measure.dirac (1 : Fin 4) +
      (42 / 200 : ℝ≥0∞) • Measure.dirac (2 : Fin 4) +
      (105 / 200 : ℝ≥0∞) • Measure.dirac (3 : Fin 4)) E).toReal =
      E.indicator (fun _ ↦ (25 / 200 : ℝ)) 0 +
      E.indicator (fun _ ↦ (28 / 200 : ℝ)) 1 +
      E.indicator (fun _ ↦ (42 / 200 : ℝ)) 2 +
      E.indicator (fun _ ↦ (105 / 200 : ℝ)) 3 := by
  have hadd :
      ((25 / 200 : ℝ≥0∞) • Measure.dirac (0 : Fin 4) +
        (28 / 200 : ℝ≥0∞) • Measure.dirac (1 : Fin 4) +
        (42 / 200 : ℝ≥0∞) • Measure.dirac (2 : Fin 4) +
        (105 / 200 : ℝ≥0∞) • Measure.dirac (3 : Fin 4)) E =
        E.indicator (fun _ ↦ (25 / 200 : ℝ≥0∞)) 0 +
        E.indicator (fun _ ↦ (28 / 200 : ℝ≥0∞)) 1 +
        E.indicator (fun _ ↦ (42 / 200 : ℝ≥0∞)) 2 +
        E.indicator (fun _ ↦ (105 / 200 : ℝ≥0∞)) 3 := by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    have hind : ∀ (c : ℝ≥0∞) (a : Fin 4), c * E.indicator 1 a = E.indicator (fun _ ↦ c) a := by
      intro c a
      by_cases ha : a ∈ E <;> simp [ha]
    rw [hind, hind, hind, hind]
  have hne : ∀ (a : Fin 4) (c : ℝ≥0∞), c ≠ ⊤ → E.indicator (fun _ ↦ c) a ≠ ⊤ := by
    intro a c hc
    by_cases ha : a ∈ E <;> simp [ha, hc]
  have hne0 : E.indicator (fun _ ↦ (25 / 200 : ℝ≥0∞)) 0 ≠ ⊤ :=
    hne 0 _ (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hne1 : E.indicator (fun _ ↦ (28 / 200 : ℝ≥0∞)) 1 ≠ ⊤ :=
    hne 1 _ (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hne2 : E.indicator (fun _ ↦ (42 / 200 : ℝ≥0∞)) 2 ≠ ⊤ :=
    hne 2 _ (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hne3 : E.indicator (fun _ ↦ (105 / 200 : ℝ≥0∞)) 3 ≠ ⊤ :=
    hne 3 _ (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hne01 : E.indicator (fun _ ↦ (25 / 200 : ℝ≥0∞)) 0 +
      E.indicator (fun _ ↦ (28 / 200 : ℝ≥0∞)) 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne0, hne1⟩
  have hne012 : E.indicator (fun _ ↦ (25 / 200 : ℝ≥0∞)) 0 +
      E.indicator (fun _ ↦ (28 / 200 : ℝ≥0∞)) 1 +
      E.indicator (fun _ ↦ (42 / 200 : ℝ≥0∞)) 2 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne01, hne2⟩
  rw [hadd, ENNReal.toReal_add hne012 hne3, ENNReal.toReal_add hne01 hne2,
    ENNReal.toReal_add hne0 hne1]
  have hreal : ∀ (a : Fin 4) (c : ℝ≥0∞) (r : ℝ), c.toReal = r →
      (E.indicator (fun _ ↦ c) a).toReal = E.indicator (fun _ ↦ r) a := by
    intro a c r hr
    by_cases ha : a ∈ E <;> simp [ha, hr]
  rw [hreal 0 (25 / 200 : ℝ≥0∞) (25 / 200) (by simp [ENNReal.toReal_div]),
    hreal 1 (28 / 200 : ℝ≥0∞) (28 / 200) (by simp [ENNReal.toReal_div]),
    hreal 2 (42 / 200 : ℝ≥0∞) (42 / 200) (by simp [ENNReal.toReal_div]),
    hreal 3 (105 / 200 : ℝ≥0∞) (105 / 200) (by simp [ENNReal.toReal_div])]

private lemma seqMeasure_real_ofPred (p : Fin 4 → Prop) [DecidablePred p] :
    (((25 / 200 : ℝ≥0∞) • Measure.dirac (0 : Fin 4) +
      (28 / 200 : ℝ≥0∞) • Measure.dirac (1 : Fin 4) +
      (42 / 200 : ℝ≥0∞) • Measure.dirac (2 : Fin 4) +
      (105 / 200 : ℝ≥0∞) • Measure.dirac (3 : Fin 4)).real {ω | p ω}) =
      (if p 0 then (25 / 200 : ℝ) else 0) +
      (if p 1 then (28 / 200 : ℝ) else 0) +
      (if p 2 then (42 / 200 : ℝ) else 0) +
      (if p 3 then (105 / 200 : ℝ) else 0) := by
  rw [measureReal_def, seqMeasure_apply_fin4]
  have h : ∀ (a : Fin 4) (r : ℝ),
      ({ω | p ω} : Set (Fin 4)).indicator (fun _ ↦ r) a = if p a then r else 0 := by
    intro a r
    by_cases ha : p a <;> simp [ha]
  rw [h 0, h 1, h 2, h 3]

end DependentCounterexample

/-- **Explicit Section 6.1 counterexample (`main.tex:912-924`)**: on the 4-outcome sequential
process `Ω = Fin 4` supporting `(1, 0, 0), (0, 1, 1), (0, 1, 0), (0, 0, 0)` with probabilities
`25/200, 28/200, 42/200, 105/200` and confidence parameter `α = 1/4`, every realization has
strictly positive prefix probabilities across all three rounds,
`\hat q^f_{1/4}(k, 3) = \hat q^g_{1/4}(k, 3)`
for every `k ≤ 3`, yet `q̄(0) = 1/24 < 1/12 = \hat q^f_{1/4}(1, 3)` and
`q̄(1) = 37/120 < I⁻¹_{1/4}(2, 2) = \hat q^f_{1/4}(2, 3)`, reducing empirical coverage to
`147/200 < 3/4 = 1 - 1/4`. -/
theorem sequential_dependent_counterexample :
    let P : Measure (Fin 4) :=
      (25 / 200 : ℝ≥0∞) • Measure.dirac 0 +
      (28 / 200 : ℝ≥0∞) • Measure.dirac 1 +
      (42 / 200 : ℝ≥0∞) • Measure.dirac 2 +
      (105 / 200 : ℝ≥0∞) • Measure.dirac 3
    let X : Fin 3 → Fin 4 → ℕ := fun i ω ↦
      match ω, i with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0
    IsProbabilityMeasure P ∧
    (∀ i, Measurable (X i)) ∧
    (∀ i ω, X i ω = 0 ∨ X i ω = 1) ∧
    (∀ ω i, 0 < P.real {ω' | ∀ j : Fin 3, j < i → X j ω' = X j ω}) ∧
    (∀ k ≤ 3, qHatF (1 / 4) k 3 = qHatG (1 / 4) k 3) ∧
    seqCondMean P X 0 < qHatF (1 / 4) (∑ i, X i 0) 3 ∧
    seqCondMean P X 1 < qHatF (1 / 4) (∑ i, X i 1) 3 ∧
    P.real {ω | qHatF (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = 147 / 200 ∧
    P.real {ω | qHatG (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = 147 / 200 ∧
    P.real {ω | qHatF (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} < 1 - (1 / 4 : ℝ) ∧
    P.real {ω | qHatG (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} < 1 - (1 / 4 : ℝ) := by
  intro P X
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hu : P Set.univ = 1 := by
      have hreal : P.real Set.univ = 1 := by
        rw [measureReal_def, seqMeasure_apply_fin4 Set.univ]
        simp only [Set.indicator_univ]
        norm_num
      have hne : P Set.univ ≠ ⊤ := by
        simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
          (Set.mem_univ _), mul_one, ne_eq, ENNReal.add_eq_top, not_or]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> exact ENNReal.div_ne_top (by norm_num) (by norm_num)
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_one_iff _).mp hreal
    exact hu
  have hX_meas : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  have hX_val : ∀ i ω, X i ω = 0 ∨ X i ω = 1 := by
    intro i ω
    fin_cases ω <;> fin_cases i <;> decide
  have hpref_pos : ∀ ω i, 0 < P.real {ω' | ∀ j : Fin 3, j < i → X j ω' = X j ω} := by
    intro ω i
    have hsub : ({ω} : Set (Fin 4)) ⊆ {ω' | ∀ j : Fin 3, j < i → X j ω' = X j ω} := by
      rintro ω' hω' _ _
      rw [Set.mem_singleton_iff.mp hω']
    have hpos : 0 < P.real ({ω} : Set (Fin 4)) := by
      rw [measureReal_def, seqMeasure_apply_fin4]
      have hnn : ∀ (w a : Fin 4) (c : ℝ), 0 ≤ c →
          0 ≤ ({w} : Set (Fin 4)).indicator (fun _ ↦ c) a :=
        fun _ a _ hc ↦ Set.indicator_nonneg (fun _ _ ↦ hc) a
      rcases (by decide : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) ω with
        rfl | rfl | rfl | rfl
      · rw [Set.indicator_of_mem (Set.mem_singleton (0 : Fin 4))]
        linarith [hnn 0 1 (28 / 200) (by norm_num), hnn 0 2 (42 / 200) (by norm_num),
          hnn 0 3 (105 / 200) (by norm_num)]
      · rw [Set.indicator_of_mem (Set.mem_singleton (1 : Fin 4))]
        linarith [hnn 1 0 (25 / 200) (by norm_num), hnn 1 2 (42 / 200) (by norm_num),
          hnn 1 3 (105 / 200) (by norm_num)]
      · rw [Set.indicator_of_mem (Set.mem_singleton (2 : Fin 4))]
        linarith [hnn 2 0 (25 / 200) (by norm_num), hnn 2 1 (28 / 200) (by norm_num),
          hnn 2 3 (105 / 200) (by norm_num)]
      · rw [Set.indicator_of_mem (Set.mem_singleton (3 : Fin 4))]
        linarith [hnn 3 0 (25 / 200) (by norm_num), hnn 3 1 (28 / 200) (by norm_num),
          hnn 3 2 (42 / 200) (by norm_num)]
    exact hpos.trans_le (measureReal_mono hsub)
  have hagree : ∀ k ≤ 3, qHatF (1 / 4) k 3 = qHatG (1 / 4) k 3 := fun k hk ↦
    (qHatG_eq_qHatF_of_le_quarter (by norm_num) (by norm_num) (by norm_num) hk).symm
  have hq0 : seqCondMean P X 0 = 1 / 24 := by
    rw [seqCondMean_def, Fin.sum_univ_three]
    have h0 : pathwiseCondSuccessProb P X 0 0 = 1 / 8 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
      norm_num
    have h1 : pathwiseCondSuccessProb P X 1 0 = 0 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
    have h2 : pathwiseCondSuccessProb P X 2 0 = 0 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [Fin.forall_fin_succ, X]
    rw [h0, h1, h2]
    norm_num
  have hq1 : seqCondMean P X 1 = 37 / 120 := by
    rw [seqCondMean_def, Fin.sum_univ_three]
    have h0 : pathwiseCondSuccessProb P X 0 1 = 1 / 8 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
      norm_num
    have h1 : pathwiseCondSuccessProb P X 1 1 = 2 / 5 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
      norm_num
    have h2 : pathwiseCondSuccessProb P X 2 1 = 2 / 5 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [Fin.forall_fin_succ, X]
      norm_num
    rw [h0, h1, h2]
    norm_num
  have hq2 : seqCondMean P X 2 = 37 / 120 := by
    rw [seqCondMean_def, Fin.sum_univ_three]
    have h0 : pathwiseCondSuccessProb P X 0 2 = 1 / 8 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
      norm_num
    have h1 : pathwiseCondSuccessProb P X 1 2 = 2 / 5 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [X]
      norm_num
    have h2 : pathwiseCondSuccessProb P X 2 2 = 2 / 5 := by
      rw [pathwiseCondSuccessProb_def, seqMeasure_real_ofPred, seqMeasure_real_ofPred]
      simp [Fin.forall_fin_succ, X]
      norm_num
    rw [h0, h1, h2]
    norm_num
  have hsum0 : ∑ i, X i 0 = 1 := by simp [Fin.sum_univ_three, X]
  have hsum1 : ∑ i, X i 1 = 2 := by simp [Fin.sum_univ_three, X]
  have hsum2 : ∑ i, X i 2 = 1 := by simp [Fin.sum_univ_three, X]
  have hsum3 : ∑ i, X i 3 = 0 := by simp [Fin.sum_univ_three, X]
  have hhat1 : qHatF (1 / 4) 1 3 = 1 / 12 := by
    rw [hagree 1 (by norm_num), qHatG_one_eq (by norm_num) (by norm_num)]
    norm_num
  have halphaStar23 : alphaStar 2 3 = 7 / 27 := by
    rw [alphaStar_def]
    norm_num
    rw [regularizedIncompleteBeta_two_two (by norm_num) (by norm_num)]
    norm_num
  have hhat2 : qHatF (1 / 4) 2 3 = inverseRegularizedIncompleteBeta 2 2 (1 / 4) := by
    rw [hagree 2 (by norm_num), qHatG_of_pos_of_lt (by norm_num) (by rw [halphaStar23]; norm_num)]
    norm_num
  have hfail0 : seqCondMean P X 0 < qHatF (1 / 4) (∑ i, X i 0) 3 := by
    rw [hq0, hsum0, hhat1]
    norm_num
  have hfail1 : seqCondMean P X 1 < qHatF (1 / 4) (∑ i, X i 1) 3 := by
    rw [hq1, hsum1, hhat2]
    have hbeta37 : regularizedIncompleteBeta 2 2 (37 / 120) = 391534 / 1728000 := by
      rw [regularizedIncompleteBeta_two_two (by norm_num) (by norm_num)]
      norm_num
    have hmono := strictMonoOn_inverseRegularizedIncompleteBeta (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2)
    have hlt_inv := hmono (a := 391534 / 1728000) ⟨by norm_num, by norm_num⟩
      (b := 1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [← hbeta37, inverseRegularizedIncompleteBeta_regularizedIncompleteBeta
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at hlt_inv
    exact hlt_inv
  have hok2 : qHatF (1 / 4) (∑ i, X i 2) 3 ≤ seqCondMean P X 2 := by
    rw [hsum2, hhat1, hq2]
    norm_num
  have hok3 : qHatF (1 / 4) (∑ i, X i 3) 3 ≤ seqCondMean P X 3 := by
    rw [hsum3, qHatF_zero, seqCondMean_def]
    refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by norm_num)
    rw [pathwiseCondSuccessProb_def]
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  have hsetF : {ω : Fin 4 | qHatF (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = {2, 3} := by
    ext ω
    fin_cases ω
    · simpa [not_le] using hfail0
    · simpa [not_le] using hfail1
    · simpa using hok2
    · simpa using hok3
  have hsetG : {ω : Fin 4 | qHatG (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = {2, 3} := by
    rw [← hsetF]
    ext ω
    have hle3 : ∑ i, X i ω ≤ 3 := by
      calc ∑ i : Fin 3, X i ω ≤ ∑ _ : Fin 3, (1 : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ by rcases hX_val i ω with h | h <;> omega
        _ = 3 := by simp
    simp only [Set.mem_ofPred_eq, hagree _ hle3]
  have h23 : ({2, 3} : Set (Fin 4)) = {ω : Fin 4 | ω = 2 ∨ ω = 3} := by
    ext ω
    simp [Set.mem_ofPred_eq]
  have hcovF : P.real {ω | qHatF (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = 147 / 200 := by
    rw [hsetF, h23, seqMeasure_real_ofPred]
    simp
    norm_num
  have hcovG : P.real {ω | qHatG (1 / 4) (∑ i, X i ω) 3 ≤ seqCondMean P X ω} = 147 / 200 := by
    rw [hsetG, h23, seqMeasure_real_ofPred]
    simp
    norm_num
  exact ⟨hprob, hX_meas, hX_val, hpref_pos, hagree, hfail0, hfail1, hcovF, hcovG,
    by rw [hcovF]; norm_num, by rw [hcovG]; norm_num⟩

/-- Existential form of the Section 6.1 counterexample (`main.tex:912-924`): without independence,
there exist `n ≥ 1`, `α ∈ (0, 1)`, a probability space `(Ω, P)`, and sequential `{0, 1}`-valued
trials `X : Fin n → Ω → ℕ` with strictly positive prefix probabilities everywhere such that both
`\hat q^f_\alpha` and `\hat q^g_\alpha` fail to cover `seqCondMean P X` with probability `1 - α`. -/
theorem exists_sequential_dependent_counterexample :
    ∃ (n : ℕ) (_ : 1 ≤ n) (α : ℝ) (_ : 0 < α) (_ : α < 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℕ),
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω = 0 ∨ X i ω = 1) ∧
      (∀ ω i, 0 < P.real {ω' | ∀ j : Fin n, j < i → X j ω' = X j ω}) ∧
      P.real {ω | qHatF α (∑ i, X i ω) n ≤ seqCondMean P X ω} < 1 - α ∧
      P.real {ω | qHatG α (∑ i, X i ω) n ≤ seqCondMean P X ω} < 1 - α := by
  let P : Measure (Fin 4) :=
    (25 / 200 : ℝ≥0∞) • Measure.dirac 0 +
    (28 / 200 : ℝ≥0∞) • Measure.dirac 1 +
    (42 / 200 : ℝ≥0∞) • Measure.dirac 2 +
    (105 / 200 : ℝ≥0∞) • Measure.dirac 3
  let X : Fin 3 → Fin 4 → ℕ := fun i ω ↦
    match ω, i with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0
  obtain ⟨hprob, hX_meas, hX_val, hpref_pos, _, _, _, _, _, hltF, hltG⟩ :=
    sequential_dependent_counterexample
  exact ⟨3, by norm_num, 1 / 4, by norm_num, by norm_num, Fin 4, inferInstance, P, hprob, X,
    hX_meas, hX_val, hpref_pos, hltF, hltG⟩

end Papers.arxiv_2212_12558
