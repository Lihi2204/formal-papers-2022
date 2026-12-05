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

public import Papers.arxiv_2212_12558.InverseCdf

/-!
# Buehler-Optimal One-Sided Confidence Intervals

This module formalizes Section 3 of Bancal and Sekatski (2022, `arXiv:2212.12558`):

- Lemma 3 (`\label{lem:lemma}`): `1 - α ≤ P(α ≤ f_{\bar q}(n\bar T - 1, n))`.
- Theorem 1 (`\label{mainResult}`): both the lower confidence interval (`\label{eq:confInt1}`)
  `1 - α ≤ P(\hat q^f_\alpha(n\bar T, n) ≤ \bar q)` and the symmetric upper confidence interval
  (`\label{eq:confInt2}`) `1 - α ≤ P(\bar q ≤ 1 - \hat q^f_\alpha(n - n\bar T, n))`, proved both
  on `poissonBinomialMeasure` and for arbitrary independent Bernoulli random variables `X_i`
  (`ProbabilityTheory.iIndepFun`).

## Main declarations

- `Papers.«arxiv-2212.12558».one_sub_le_poissonBinomial_prob_alpha_le_fBound` and
  `Papers.«arxiv-2212.12558».iIndepFun.one_sub_le_prob_alpha_le_fBound`: Lemma 3
  (`\label{lem:lemma}`).
- `Papers.«arxiv-2212.12558».qHatF_le_mean_poissonBinomial`,
  `Papers.«arxiv-2212.12558».iIndepFun.qHatF_le_mean_prob`: lower confidence interval of Theorem 1
  (`\label{eq:confInt1}`).
- `Papers.«arxiv-2212.12558».mean_le_one_sub_qHatF_poissonBinomial`,
  `Papers.«arxiv-2212.12558».iIndepFun.mean_le_one_sub_qHatF_prob`: upper confidence interval of
  Theorem 1 (`\label{eq:confInt2}`).

## Source correspondence

From `main.tex` (`arXiv:2212.12558`, Section 3):
- `\label{lem:lemma}`: `one_sub_le_poissonBinomial_prob_alpha_le_fBound`,
  `iIndepFun.one_sub_le_prob_alpha_le_fBound`.
- `\label{mainResult}`, `\label{eq:confInt1}`: `qHatF_le_mean_poissonBinomial`,
  `iIndepFun.qHatF_le_mean_prob`.
- `\label{mainResult}`, `\label{eq:confInt2}`: `mean_le_one_sub_qHatF_poissonBinomial`,
  `iIndepFun.mean_le_one_sub_qHatF_prob`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2212_12558

/-! ### Symmetry helper for complementary Poisson–binomial laws -/

section Helpers

private lemma poissonBinomialMeasure_preimage_sub {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (E : Set ℕ) :
    poissonBinomialMeasure p ((fun k ↦ Fintype.card ι - k) ⁻¹' E) =
      poissonBinomialMeasure (fun i ↦ σ (p i)) E := by
  classical
  rw [poissonBinomialMeasure_apply, poissonBinomialMeasure_apply]
  have hw : ∀ s : Finset ι,
      poissonBinomialWeight p s = poissonBinomialWeight (fun i ↦ σ (p i)) sᶜ := by
    intro s
    rw [poissonBinomialWeight_def, poissonBinomialWeight_def, compl_compl, mul_comm]
    simp
  refine Finset.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ ?_ ?_
  · intro s
    simp only [Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Finset.card_compl]
  · intro s _
    simp only [Equiv.coe_fn_mk, hw s]

end Helpers

/-! ### Lemma 3 (`\label{lem:lemma}`) -/

/-- Lemma 3 (`\label{lem:lemma}`): for every nonempty finite index type `ι`, trial probabilities
`p : ι → unitInterval`, and `α ∈ [0, 1]`,
`1 - α ≤ (poissonBinomialMeasure p).real {k | α ≤ fBound ((∑ i, (p i : ℝ)) / |ι|) (k - 1) |ι|}`.
-/
theorem one_sub_le_poissonBinomial_prob_alpha_le_fBound {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | α ≤ fBound ((∑ i, (p i : ℝ)) / Fintype.card ι) ((k : ℤ) - 1) (Fintype.card ι)} := by
  let n := Fintype.card ι
  set q : ℝ := (∑ i, (p i : ℝ)) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hι
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) hn_pos.le
  have hq1 : q ≤ 1 := by
    rw [div_le_one hn_pos]
    calc ∑ i, (p i : ℝ) ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (p i).2.2
      _ = n := by simp [n]
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · have huniv : {k : ℕ | (0 : ℝ) ≤ fBound q ((k : ℤ) - 1) n} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fBound_nonneg q ((k : ℤ) - 1) n
    rw [huniv, sub_zero, probReal_univ]
  · rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
    · rw [sub_self]
      exact measureReal_nonneg
    · let S : Finset ℤ := (Finset.Icc (-1 : ℤ) ((n : ℤ) - 1)).filter (fun d ↦ α ≤ fBound q d n)
      have hm1 : (-1 : ℤ) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        rw [fBound_neg_one hq0]
        exact hα1
      let dStar : ℤ := S.max' ⟨-1, hm1⟩
      have hdStar_mem : dStar ∈ S := Finset.max'_mem S ⟨-1, hm1⟩
      have hdStar_bounds : -1 ≤ dStar ∧ dStar ≤ (n : ℤ) - 1 :=
        Finset.mem_Icc.mp (Finset.mem_filter.mp hdStar_mem).1
      have hdStar_ge : α ≤ fBound q dStar n := (Finset.mem_filter.mp hdStar_mem).2
      have hdStar_succ_le : fBound q (dStar + 1) n ≤ α := by
        rcases eq_or_lt_of_le hdStar_bounds.2 with htop | hlt
        · have hsucc : dStar + 1 = (n : ℤ) := by omega
          rw [hsucc, fBound_self hq1]
          exact hα0
        · by_contra hnot
          have hgt : α ≤ fBound q (dStar + 1) n := (not_le.mp hnot).le
          have hmem : dStar + 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, hgt⟩
          have hle := Finset.le_max' S (dStar + 1) hmem
          omega
      let dPlus : ℕ := (dStar + 1).toNat
      have hdPlus_cast : (dPlus : ℤ) = dStar + 1 := Int.toNat_of_nonneg (by omega)
      have hdPlus_le : dPlus ≤ n := by omega
      have hsub : Iic dPlus ⊆ {k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} := by
        intro k hk
        simp only [mem_Iic, Set.mem_ofPred_eq] at hk ⊢
        have hmono := fBound_antitone_d hι hq0 hq1 (by omega : -1 ≤ (k : ℤ) - 1)
          (by omega : (k : ℤ) - 1 ≤ dStar) (by omega : dStar ≤ n)
        exact hdStar_ge.trans hmono
      have hlow := one_sub_fBound_le_poissonBinomial_real_Iic hι p hdPlus_le
      have hmono_meas : (poissonBinomialMeasure p).real (Iic dPlus) ≤
          (poissonBinomialMeasure p).real {k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} :=
        measureReal_mono hsub
      rw [hdPlus_cast] at hlow
      linarith

/-- Random-variable version of Lemma 3 (`\label{lem:lemma}`) for independent Bernoulli trials
`X_i` with `HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.one_sub_le_prob_alpha_le_fBound {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | α ≤ fBound ((∑ i, (p i : ℝ)) / Fintype.card ι)
      ((∑ i, X i ω : ℤ) - 1) (Fintype.card ι)} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | α ≤ fBound ((∑ i, (p i : ℝ)) / Fintype.card ι)
        ((∑ i, X i ω : ℤ) - 1) (Fintype.card ι)} =
      (poissonBinomialMeasure p).real
        {k : ℕ | α ≤
          fBound ((∑ i, (p i : ℝ)) / Fintype.card ι) ((k : ℤ) - 1) (Fintype.card ι)} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    simp only [Set.preimage_ofPred_eq, Nat.cast_sum]
  rw [hmeas]
  exact one_sub_le_poissonBinomial_prob_alpha_le_fBound hι p hα0 hα1

/-! ### Theorem 1 (`\label{mainResult}`, `\label{eq:confInt1}`, `\label{eq:confInt2}`) -/

/-- Lower one-sided confidence interval of Theorem 1 (`\label{mainResult}`, `\label{eq:confInt1}`)
in Poisson–binomial measure form: `1 - α ≤ P(\hat q^f_\alpha(n\bar T, n) ≤ \bar q)`. -/
theorem qHatF_le_mean_poissonBinomial {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | qHatF α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  let n := Fintype.card ι
  set q : ℝ := (∑ i, (p i : ℝ)) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hι
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i _ ↦ (p i).2.1) hn_pos.le
  have hlem3 := one_sub_le_poissonBinomial_prob_alpha_le_fBound hι p hα0 hα1
  have hinter : (poissonBinomialMeasure p).real
      ({k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} ∩ Iic n) =
      (poissonBinomialMeasure p).real {k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} := by
    have hcard1 : poissonBinomialMeasure p (Iic n) = 1 := poissonBinomialMeasure_Iic_card p
    have hcompl0 : poissonBinomialMeasure p (Iic n)ᶜ = 0 := by
      rw [measure_compl .of_discrete (measure_ne_top _ _), hcard1, measure_univ, tsub_self]
    have hdiff0 : poissonBinomialMeasure p ({k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} \ Iic n) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hcompl0
    have hsplit := measure_inter_add_sdiff {k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n}
      (measurableSet_Iic (a := n)) (μ := poissonBinomialMeasure p)
    rw [hdiff0, add_zero] at hsplit
    rw [measureReal_def, measureReal_def, hsplit]
  have hsub : {k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} ∩ Iic n ⊆
      {k : ℕ | qHatF α k n ≤ q} := by
    rintro k ⟨hkα, hkn⟩
    simp only [Set.mem_ofPred_eq, mem_Iic] at hkα hkn ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [qHatF_zero]
      exact hq0
    · rw [qHatF_def]
      exact alpha_le_fBound_iff hι (by omega) (by omega) hα0 hq0 hkα
  have hmono : (poissonBinomialMeasure p).real ({k : ℕ | α ≤ fBound q ((k : ℤ) - 1) n} ∩ Iic n) ≤
      (poissonBinomialMeasure p).real {k : ℕ | qHatF α k n ≤ q} :=
    measureReal_mono hsub
  rw [hinter] at hmono
  exact hlem3.trans hmono

/-- Lower one-sided confidence interval of Theorem 1 (`\label{mainResult}`, `\label{eq:confInt1}`)
for independent Bernoulli random variables `X_i` with `HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.qHatF_le_mean_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real
      {ω | qHatF α (∑ i, X i ω) (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | qHatF α (∑ i, X i ω) (Fintype.card ι) ≤
        (∑ i, (p i : ℝ)) / Fintype.card ι} =
      (poissonBinomialMeasure p).real
        {k : ℕ | qHatF α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact qHatF_le_mean_poissonBinomial hι p hα0 hα1

/-- Upper one-sided confidence interval of Theorem 1 (`\label{mainResult}`, `\label{eq:confInt2}`)
in Poisson–binomial measure form:
`1 - α ≤ P(\bar q ≤ 1 - \hat q^f_\alpha(n - n\bar T, n))`. -/
theorem mean_le_one_sub_qHatF_poissonBinomial {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatF α (Fintype.card ι - k) (Fintype.card ι)} := by
  let n := Fintype.card ι
  let pComp : ι → unitInterval := fun i ↦ σ (p i)
  have hsum_comp : (∑ i, (pComp i : ℝ)) / n = 1 - (∑ i, (p i : ℝ)) / n := by
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hι).ne'
    have hsum : ∑ i, (pComp i : ℝ) = (n : ℝ) - ∑ i, (p i : ℝ) := by
      simp only [pComp, unitInterval.coe_symm_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, n]
    rw [hsum, sub_div, div_self hn0]
  have hlow := qHatF_le_mean_poissonBinomial hι pComp hα0 hα1
  rw [hsum_comp] at hlow
  have hpre : (fun k ↦ Fintype.card ι - k) ⁻¹'
      {k : ℕ | qHatF α k n ≤ 1 - (∑ i, (p i : ℝ)) / n} =
      {k : ℕ | (∑ i, (p i : ℝ)) / n ≤ 1 - qHatF α (n - k) n} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hmeas_eq : (poissonBinomialMeasure p).real
      {k : ℕ | (∑ i, (p i : ℝ)) / n ≤ 1 - qHatF α (n - k) n} =
      (poissonBinomialMeasure pComp).real
        {k : ℕ | qHatF α k n ≤ 1 - (∑ i, (p i : ℝ)) / n} := by
    rw [← hpre, measureReal_def, poissonBinomialMeasure_preimage_sub p, measureReal_def]
  rw [hmeas_eq]
  exact hlow

/-- Upper one-sided confidence interval of Theorem 1 (`\label{mainResult}`, `\label{eq:confInt2}`)
for independent Bernoulli random variables `X_i` with `HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.mean_le_one_sub_qHatF_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real
      {ω | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatF α (Fintype.card ι - ∑ i, X i ω) (Fintype.card ι)} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
        1 - qHatF α (Fintype.card ι - ∑ i, X i ω) (Fintype.card ι)} =
      (poissonBinomialMeasure p).real
        {k : ℕ | (∑ i, (p i : ℝ)) / Fintype.card ι ≤
          1 - qHatF α (Fintype.card ι - k) (Fintype.card ι)} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact mean_le_one_sub_qHatF_poissonBinomial hι p hα0 hα1

end Papers.arxiv_2212_12558
