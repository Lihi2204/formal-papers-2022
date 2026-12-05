module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Jothishwaran, Abhishek Chakraborty,
   Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay, "A quantum algorithm to
   estimate the closeness to the Strict Avalanche criterion in Boolean functions",
   arXiv:2211.15356, https://arxiv.org/abs/2211.15356. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15356.AlternativeQuantum
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis, Hoeffding's Inequality, and Theorem 2

Formalization of Section 6 of `arXiv:2211.15356` (`main.tex:520-613`):

* **Proposition 1 (Hoeffding's inequality, `main.tex:538-540`)**:
  `hoeffding_literal_refuted` disproves the literal missing-square bound `exp(-2mt² / (b - a))`;
  `hoeffding_repaired` and `hoeffding_pmf_repaired` prove the sharp Hoeffding inequality with
  `(b - a)²` in the denominator via Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`
  and `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`.
* **Section 6.1 (Classical algorithm, Algorithm 1 & Eq. `\label{class_sample complexity}`,
  `main.tex:542-553`)**: defines `classicalBiasEstimator`, proves unbiasedness, disproves literal
  Eq. (12) (`classical_hoeffding_literal_refuted`), and proves the repaired concentration and
  sample-complexity bounds (`classical_hoeffding_repaired`, `classical_sample_complexity_repaired`).
* **Section 6.2 (Theorem 2, `main.tex:560-578`)**: unconditionally
  proves the paper's headline sample-complexity theorem both on general probability spaces
  (`theorem2_sample_complexity_measure`) and directly on `m` independent executions of
  `qsacCircuit F i` (`theorem2_qsac_sample_complexity`), together with the `n`-independent
  sample-complexity threshold `q = ⌈log(2 / δ) / (2t²)⌉` (`qsac_sample_complexity_bound`,
  `qsac_isSampleComplexity`).
* **Section 6.2–6.3 (Complexity comparisons & non-vacuity)**: proves the oracle-call hierarchy
  `n < 2n < 5n` comparing QSAC, Direct, and Forrelation circuits, and provides an unconditional
  non-degenerate witness (`qsac_nonvacuity_witness`) at `n = 3`.
-/

public section

namespace Papers.arxiv_2211_15356

open Cslib Cslib.BitString Cslib.Probability Cslib.Quantum Finset MeasureTheory ProbabilityTheory

/-! ### Helper exponential and probability inequalities -/

/-- Elementary lower bound `2 ≤ exp 1` derived from `1 + 1 ≤ exp 1`. -/
private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- Complement probability bound on a probability measure without measurability assumptions on `S`:
if `Sᶜ ⊆ A ∪ B`, then `1 - μ.real A - μ.real B ≤ μ.real S`. -/
private theorem one_sub_le_measureReal_of_compl_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S A B : Set Ω} (hsub : Sᶜ ⊆ A ∪ B) :
    1 - μ.real A - μ.real B ≤ μ.real S := by
  have huniv : (1 : ℝ) ≤ μ.real S + μ.real A + μ.real B := by
    have h1 : μ Set.univ ≤ μ S + (μ A + μ B) := by
      calc μ Set.univ
        _ = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
        _ ≤ μ S + μ (A ∪ B) := add_le_add le_rfl (measure_mono hsub)
        _ ≤ μ S + (μ A + μ B) := add_le_add le_rfl (measure_union_le A B)
    have hne : μ S + (μ A + μ B) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S,
        ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩⟩
    have h2 := ENNReal.toReal_mono hne h1
    rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ S)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩),
      ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at h2
    simp only [Measure.real]
    linarith
  linarith

/-- Any PMF outer measure is bounded above by `1`. -/
private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp
  exact (p.toOuterMeasure.mono (Set.subset_univ S)).trans_eq huniv

/-- Complement probability identity for a PMF:
`(p.toOuterMeasure S).toReal + (p.toOuterMeasure Sᶜ).toReal = 1`. -/
private theorem pmf_toOuterMeasure_add_compl {α : Type*} (p : PMF α) (S : Set α) :
    (p.toOuterMeasure S).toReal + (p.toOuterMeasure Sᶜ).toReal = 1 := by
  have hsum : p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have hpt : ∀ x : α, S.indicator p x + Sᶜ.indicator p x = p x := by
      intro x
      by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
    simp [hpt]
  have hneS : p.toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p S)
  have hneC : p.toOuterMeasure Sᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p Sᶜ)
  have h := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_add hneS hneC, ENNReal.toReal_one] at h

/-! ### Proposition 1: Hoeffding's inequality (`\label{inequality}`, `main.tex:538-540`) -/

/-- Compiling disproof of the literal missing-square inequality in Proposition 1
(`\label{inequality}`, `main.tex:538-540`): for a uniform `{0, 10}`-valued random variable `X`
(range `[0, 10]`, mean `5`), `m = 1` sample, and error margin `t = 4`, the event
`X - 4 ≤ 5 ≤ X + 4` has probability `0`, strictly less than the literal bound
`1 - 2 exp(-2 · 1 · 4² / (10 - 0))`. -/
theorem hoeffding_literal_refuted :
    let p : PMF Bool := PMF.uniformOfFintype Bool
    let X : Bool → ℝ := fun b ↦ if b then 10 else 0
    (∀ ω : Bool, X ω ∈ Set.Icc (0 : ℝ) 10) ∧
      (∑ ω : Bool, (p ω).toReal * X ω = 5) ∧
      ((p.toOuterMeasure {ω : Bool | X ω - 4 ≤ 5 ∧ 5 ≤ X ω + 4}).toReal <
        1 - 2 * Real.exp (-2 * (1 : ℝ) * (4 : ℝ) ^ 2 / (10 - 0))) := by
  intro p X
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    cases ω <;> simp [X]
  · simp [p, X, PMF.uniformOfFintype_apply]
    norm_num
  · have hempty : {ω : Bool | X ω - 4 ≤ 5 ∧ 5 ≤ X ω + 4} = ∅ := by
      ext ω
      cases ω <;> simp [X] <;> norm_num
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    have hexp_gt : (2 : ℝ) < Real.exp (32 / 10 : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
      have h2 : (1 : ℝ) ≤ Real.exp (2 / 10 : ℝ) := Real.one_le_exp (by norm_num)
      have hsplit : Real.exp (32 / 10 : ℝ) =
          Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (2 / 10 : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        norm_num
      rw [hsplit]
      have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      have hcb : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith [Real.exp_pos (2 / 10 : ℝ)]
    have hneg : -2 * (1 : ℝ) * (4 : ℝ) ^ 2 / (10 - 0) = -(32 / 10 : ℝ) := by norm_num
    rw [hneg, Real.exp_neg]
    have hpos : 0 < Real.exp (32 / 10 : ℝ) := Real.exp_pos _
    have hlt : 2 * (Real.exp (32 / 10 : ℝ))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hpos]
      exact hexp_gt
    linarith

/-- Sharp repaired Proposition 1 (Hoeffding's inequality, `main.tex:538-540`,
with `(b - a)²` in the denominator): for `m ≥ 1` independent random variables `X_1, …, X_m` in
`[a, b]` (`a < b`) with common expectation `mean`,
`Pr[X̄ - t ≤ mean ≤ X̄ + t] ≥ 1 - 2 exp(-2 m t² / (b - a)²)`. -/
theorem hoeffding_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {a b mean t : ℝ} (hab : a < b) (ht : 0 ≤ t)
    {X : Fin m → Ω → ℝ} (hmeas : ∀ k, AEMeasurable (X k) μ) (hindep : iIndepFun X μ)
    (hrange : ∀ k, ∀ᵐ ω ∂μ, X k ω ∈ Set.Icc a b) (hmean : ∀ k, ∫ ω, X k ω ∂μ = mean) :
    1 - 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      μ.real {ω | (∑ k : Fin m, X k ω) / (m : ℝ) - t ≤ mean ∧
        mean ≤ (∑ k : Fin m, X k ω) / (m : ℝ) + t} := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hba : 0 < b - a := sub_pos.mpr hab
  let Y : Fin m → Ω → ℝ := fun k ω ↦ X k ω - mean
  let Z : Fin m → Ω → ℝ := fun k ω ↦ mean - X k ω
  let c : NNReal := (‖b - a‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = (b - a) ^ 2 / 4 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos hba]
    ring
  have hY_subG : ∀ k : Fin m, HasSubgaussianMGF (Y k) c μ := by
    intro k
    have h := hasSubgaussianMGF_of_mem_Icc (hmeas k) (hrange k)
    simpa [Y, hmean k] using h
  have hZ_subG : ∀ k : Fin m, HasSubgaussianMGF (Z k) c μ := by
    intro k
    have hneg_meas : AEMeasurable (fun ω ↦ -X k ω) μ := (hmeas k).neg
    have hneg_range : ∀ᵐ ω ∂μ, -X k ω ∈ Set.Icc (-b) (-a) := by
      filter_upwards [hrange k] with ω hω
      exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
    have h := hasSubgaussianMGF_of_mem_Icc hneg_meas hneg_range
    have hneg_mean : ∫ ω, -X k ω ∂μ = -mean := by
      rw [integral_neg, hmean k]
    have hsub : (fun ω ↦ -X k ω - ∫ ω', -X k ω' ∂μ) = Z k := by
      funext ω
      rw [hneg_mean]
      simp [Z, add_comm, sub_eq_add_neg]
    have hdiff : -a - -b = b - a := by ring
    rw [hsub, hdiff] at h
    exact h
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ x - mean) (fun _ ↦ measurable_sub_const mean)
  have hZ_indep : iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ mean - x) (fun _ ↦ measurable_const_sub mean)
  have hexp_eq : -((m : ℝ) * t) ^ 2 / (2 * ((m : ℝ) * (c : ℝ))) =
      -2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    rw [hc_coe]
    field_simp [hmR.ne', hba.ne']
    ring
  have hY_tail : μ.real {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Y k ω} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (s := Finset.univ)
      (fun k _ ↦ hY_subG k) (mul_nonneg hmR.le ht)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast] at h
    rwa [hexp_eq] at h
  have hZ_tail : μ.real {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Z k ω} ≤
      Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep (s := Finset.univ)
      (fun k _ ↦ hZ_subG k) (mul_nonneg hmR.le ht)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast] at h
    rwa [hexp_eq] at h
  have hsub : {ω | (∑ k : Fin m, X k ω) / (m : ℝ) - t ≤ mean ∧
      mean ≤ (∑ k : Fin m, X k ω) / (m : ℝ) + t}ᶜ ⊆
      {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Y k ω} ∪ {ω | (m : ℝ) * t ≤ ∑ k : Fin m, Z k ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
    have hsumY : ∑ k : Fin m, Y k ω = (∑ k : Fin m, X k ω) - (m : ℝ) * mean := by
      simp [Y, Finset.sum_sub_distrib]
    have hsumZ : ∑ k : Fin m, Z k ω = (m : ℝ) * mean - (∑ k : Fin m, X k ω) := by
      simp [Z, Finset.sum_sub_distrib]
    rcases hω with hlt | hlt
    · left
      simp only [Set.mem_ofPred_eq, hsumY]
      have h1 : (m : ℝ) * (mean + t) < (m : ℝ) * ((∑ k : Fin m, X k ω) / (m : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) hmR
      rw [mul_div_cancel₀ _ hmR.ne'] at h1
      linarith
    · right
      simp only [Set.mem_ofPred_eq, hsumZ]
      have h1 : (m : ℝ) * ((∑ k : Fin m, X k ω) / (m : ℝ) + t) < (m : ℝ) * mean :=
        mul_lt_mul_of_pos_left hlt hmR
      rw [mul_add, mul_div_cancel₀ _ hmR.ne'] at h1
      linarith
  linarith [one_sub_le_measureReal_of_compl_subset_union (μ := μ) hsub, hY_tail, hZ_tail]

/-- Finite-PMF specialization of repaired Proposition 1 using
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`: for `m ≥ 1` i.i.d. draws from a finite PMF `p`
and a score function taking values in `[a, b]` on `p.support` (`a < b`),
`Pr[X̄ - t ≤ μ ≤ X̄ + t] ≥ 1 - 2 exp(-2 m t² / (b - a)²)`. -/
theorem hoeffding_pmf_repaired {α : Type*} [Fintype α] (p : PMF α) (score : α → ℝ)
    {m : ℕ} (hm : 0 < m) {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t)
    (hrange : ∀ x ∈ p.support, score x ∈ Set.Icc a b) :
    let mean : ℝ := ∑ x : α, (p x).toReal * score x
    1 - 2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure
        {ω : Fin m → α | (∑ k : Fin m, score (ω k)) / (m : ℝ) - t ≤ mean ∧
          mean ≤ (∑ k : Fin m, score (ω k)) / (m : ℝ) + t}).toReal := by
  intro mean
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbound := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge (fun _ : Fin m ↦ p)
    (fun _ x ↦ score x - a) (bound := b - a) (ε := (m : ℝ) * t) hba.le
    (fun _ x hx ↦ ⟨by linarith [(hrange x hx).1], by linarith [(hrange x hx).2]⟩)
    (mul_nonneg hmR.le ht)
  have hmean_shift : ∑ _k : Fin m, ∑ x : α, (p x).toReal * (score x - a) =
      (m : ℝ) * (mean - a) := by
    have hone : ∑ x : α, (p x).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    have hinner : ∑ x : α, (p x).toReal * (score x - a) = mean - a := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul, mean]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {ω : Fin m → α | (∑ k : Fin m, score (ω k)) / (m : ℝ) - t ≤ mean ∧
      mean ≤ (∑ k : Fin m, score (ω k)) / (m : ℝ) + t}ᶜ ⊆
      {ω : Fin m → α | (m : ℝ) * t ≤ |(∑ k : Fin m, (score (ω k) - a)) -
        ∑ _k : Fin m, ∑ x : α, (p x).toReal * (score x - a)|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
    simp only [Set.mem_ofPred_eq, hmean_shift]
    have hdiff : (∑ k : Fin m, (score (ω k) - a)) - (m : ℝ) * (mean - a) =
        (m : ℝ) * ((∑ k : Fin m, score (ω k)) / (m : ℝ) - mean) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hmR.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos hmR]
    have habs : t ≤ |(∑ k : Fin m, score (ω k)) / (m : ℝ) - mean| := by
      rw [le_abs]
      rcases hω with hlt | hlt
      · left; linarith
      · right; linarith
    exact mul_le_mul_of_nonneg_left habs hmR.le
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure
      {ω : Fin m → α | (∑ k : Fin m, score (ω k)) / (m : ℝ) - t ≤ mean ∧
        mean ≤ (∑ k : Fin m, score (ω k)) / (m : ℝ) + t}ᶜ).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2) := by
    have hne : (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p)).toOuterMeasure
        {ω : Fin m → α | (m : ℝ) * t ≤ |(∑ k : Fin m, (score (ω k) - a)) -
          ∑ _k : Fin m, ∑ x : α, (p x).toReal * (score x - a)|} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
    have hle := ENNReal.toReal_mono hne ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub)
    have hexp : -2 * ((m : ℝ) * t) ^ 2 / ((Fintype.card (Fin m) : ℝ) * (b - a) ^ 2) =
        -2 * (m : ℝ) * t ^ 2 / (b - a) ^ 2 := by
      simp only [Fintype.card_fin]
      field_simp [hmR.ne', hba.ne']
    rw [hexp] at hbound
    exact hle.trans hbound
  linarith [pmf_toOuterMeasure_add_compl (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ p))
    {ω : Fin m → α | (∑ k : Fin m, score (ω k)) / (m : ℝ) - t ≤ mean ∧
      mean ≤ (∑ k : Fin m, score (ω k)) / (m : ℝ) + t}, hmono]

/-! ### Section 6.1: Classical algorithm complexity (Algorithm 1 & Eq. (12)) -/

/-- Classical bias estimator `ε̃_a = (2ⁿ / m) ∑_{k = 1}^m f(x^{(k)}) f(x^{(k)} + a)` from
Algorithm 1 Steps 3–4 (`\label{algo-class}`, `main.tex:285-288`). -/
noncomputable def classicalBiasEstimator {n m : ℕ} (F : BooleanFunction n) (a : BitString n)
    (xs : Fin m → BitString n) : ℝ :=
  (∑ k : Fin m, (2 : ℝ) ^ n * (charForm F (xs k) * charForm F (xs k + a))) / (m : ℝ)

/-- Algorithm 1's estimator equals `2ⁿ` times the sample mean of `f(x) f(x + a)` (`main.tex:288`).
-/
theorem classicalBiasEstimator_eq_two_pow_mul_mean {n m : ℕ} (F : BooleanFunction n)
    (a : BitString n) (xs : Fin m → BitString n) :
    classicalBiasEstimator F a xs =
      (2 : ℝ) ^ n * ((∑ k : Fin m, charForm F (xs k) * charForm F (xs k + a)) / (m : ℝ)) := by
  rw [classicalBiasEstimator, ← Finset.mul_sum, mul_div_assoc]

/-- The single-sample scaled derivative `2ⁿ f(x) f(x + a)` has uniform expectation equal to the
autocorrelation `f̆(a)`. -/
theorem classical_single_sample_expect {n : ℕ} (F : BooleanFunction n) (a : BitString n) :
    ∑ x : BitString n,
        ((PMF.uniformOfFintype (BitString n) x).toReal) *
          ((2 : ℝ) ^ n * (charForm F x * charForm F (x + a))) =
      autocorr F a := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have hpmf : ∀ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal =
      ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  simp only [hpmf, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  rw [autocorr_eq_sum]

/-- Compiling disproof of literal Eq. `\label{class_sample complexity}` (`main.tex:546-548`), which
writes `exp(-2mt² / 2^{n+1})` without squaring `b - a = 2^{n+1}`: for `n = 2`, the SAC function
`sacExample`, `a = e_0`, `m = 1`, and `t = 3`, `|ε̃_a - ε_a| = 4 > 3` identically (probability `0`),
whereas `1 - 2 exp(-2 · 1 · 3² / 2³) = 1 - 2 exp(-9/4) > 0`. -/
theorem classical_hoeffding_literal_refuted :
    let F : BooleanFunction 2 := sacExample (n := 2) le_rfl
    let a : BitString 2 := unitVec 0
    autocorr F a = 0 ∧
      ((PMF.uniformOfFintype (Fin 1 → BitString 2)).toOuterMeasure
        {xs | classicalBiasEstimator F a xs - 3 ≤ autocorr F a ∧
          autocorr F a ≤ classicalBiasEstimator F a xs + 3}).toReal <
      1 - 2 * Real.exp (-2 * (1 : ℝ) * (3 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 1)) := by
  intro F a
  have hauto : autocorr F a = 0 :=
    (satisfiesSAC_iff_autocorr_unitVec_eq_zero F).mp (satisfiesSAC_sacExample (n := 2) le_rfl) 0
  refine ⟨hauto, ?_⟩
  have hempty : {xs : Fin 1 → BitString 2 |
      classicalBiasEstimator F a xs - 3 ≤ autocorr F a ∧
      autocorr F a ≤ classicalBiasEstimator F a xs + 3} = ∅ := by
    ext xs
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hauto]
    rw [classicalBiasEstimator]
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one]
    have habs : |(2 : ℝ) ^ 2 * (charForm F (xs 0) * charForm F (xs 0 + a))| = 4 := by
      rw [abs_mul, abs_mul, abs_charForm, abs_charForm, mul_one, mul_one]
      norm_num
    intro ⟨h1, h2⟩
    have hle : |(2 : ℝ) ^ 2 * (charForm F (xs 0) * charForm F (xs 0 + a))| ≤ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hexp_gt : (2 : ℝ) < Real.exp (9 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
    have h2 : (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
    have hsplit : Real.exp (9 / 4 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 4 : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num
    rw [hsplit]
    have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hneg : -2 * (1 : ℝ) * (3 : ℝ) ^ 2 / (2 : ℝ) ^ (2 + 1) = -(9 / 4 : ℝ) := by norm_num
  rw [hneg, Real.exp_neg]
  have hpos : 0 < Real.exp (9 / 4 : ℝ) := Real.exp_pos _
  have hlt : 2 * (Real.exp (9 / 4 : ℝ))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hpos]
    exact hexp_gt
  linarith

/-- Sharp repaired Eq. `\label{class_sample complexity}` (`main.tex:546-548`): with `(b - a)² =
(2^{n+1})² = 2^{2n+2}` in the Hoeffding denominator, `m ≥ 1` i.i.d. uniform samples satisfy
`Pr[ε̃_a - t ≤ ε_a ≤ ε̃_a + t] ≥ 1 - 2 exp(-m t² / 2^{2n+1})`. -/
theorem classical_hoeffding_repaired {n m : ℕ} (hm : 0 < m) (F : BooleanFunction n)
    (a : BitString n) {t : ℝ} (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1)) ≤
      ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {xs | classicalBiasEstimator F a xs - t ≤ autocorr F a ∧
          autocorr F a ≤ classicalBiasEstimator F a xs + t}).toReal := by
  let score : BitString n → ℝ := fun x ↦ (2 : ℝ) ^ n * (charForm F x * charForm F (x + a))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hab : -((2 : ℝ) ^ n) < (2 : ℝ) ^ n := by linarith
  have hrange : ∀ x ∈ (PMF.uniformOfFintype (BitString n)).support,
      score x ∈ Set.Icc (-((2 : ℝ) ^ n)) ((2 : ℝ) ^ n) := by
    intro x _
    have habs : |score x| = (2 : ℝ) ^ n := by
      simp [score, abs_mul, abs_of_pos hpow_pos]
    exact abs_le.mp habs.le
  have h := hoeffding_pmf_repaired (PMF.uniformOfFintype (BitString n)) score hm hab ht hrange
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at h
  have hexp_eq : -2 * (m : ℝ) * t ^ 2 / ((2 : ℝ) ^ n - -(2 : ℝ) ^ n) ^ 2 =
      -(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1) := by
    have hdenom : ((2 : ℝ) ^ n - -(2 : ℝ) ^ n) ^ 2 = 2 * (2 : ℝ) ^ (2 * n + 1) := by
      have hsq : (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n) ^ 2 := by
        rw [pow_succ, mul_comm 2 n, pow_mul]
        ring
      rw [hsq]
      ring
    rw [hdenom]
    have hne : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
    field_simp [hne]
  rw [hexp_eq] at h
  dsimp only [score] at h
  rw [classical_single_sample_expect] at h
  exact h

/-- Repaired classical sample complexity (`main.tex:550`): `m ≥ (2^{2n+1} / t²) log(2 / δ)`
samples suffice to guarantee error at most `t` with confidence at least `1 - δ`. -/
theorem classical_sample_complexity_repaired {n m : ℕ} (hm : 0 < m) (F : BooleanFunction n)
    (a : BitString n) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hsample : (2 : ℝ) ^ (2 * n + 1) / t ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 - δ ≤
      ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {xs | classicalBiasEstimator F a xs - t ≤ autocorr F a ∧
          autocorr F a ≤ classicalBiasEstimator F a xs + t}).toReal := by
  have hbase := classical_hoeffding_repaired hm F a ht.le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n + 1) := by positivity
  have ht2_pos : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht
  have hexp_le : 2 * Real.exp (-(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1)) ≤ δ := by
    have hmul : Real.log (2 / δ) ≤ (m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hsample (div_nonneg ht2_pos.le hpow_pos.le)
      have hlhs : (2 : ℝ) ^ (2 * n + 1) / t ^ 2 * Real.log (2 / δ) *
          (t ^ 2 / (2 : ℝ) ^ (2 * n + 1)) = Real.log (2 / δ) := by
        field_simp [hpow_pos.ne', ht2_pos.ne']
      rw [hlhs] at h1
      simpa [mul_div_assoc] using h1
    have hneg : -(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1) ≤ -Real.log (2 / δ) := by
      have : -(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1) =
          -((m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1)) := by ring
      linarith
    have h2 : Real.exp (-(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1)) ≤ δ / 2 := by
      calc Real.exp (-(m : ℝ) * t ^ 2 / (2 : ℝ) ^ (2 * n + 1))
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ)]
        _ = δ / 2 := by field_simp [hδ.ne']
    linarith
  linarith

/-! ### Section 6.2: Theorem 2 (`\label{sample_complexity}`, `main.tex:560-578`) -/

/-- Theorem 2 (`\label{sample_complexity}`, `main.tex:560-574`, general probability-space form):
for `m ≥ 1` independent `{0, 1}`-valued random variables `ε_1, …, ε_m` each taking value `1` with
probability `p_i`, their sample mean `X^i = (1 / m) ∑_{k=1}^m ε_k` satisfies
`Pr[X^i - t ≤ p_i ≤ X^i + t] ≥ 1 - 2 exp(-2 m t²)` for every `t > 0`. -/
theorem theorem2_sample_complexity_measure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) {p t : ℝ} (ht : 0 < t)
    {ε : Fin m → Ω → ℝ} (hmeas : ∀ k, Measurable (ε k)) (hindep : iIndepFun ε μ)
    (h01 : ∀ k, ∀ᵐ ω ∂μ, ε k ω = 0 ∨ ε k ω = 1)
    (hprob : ∀ k, μ.real {ω | ε k ω = 1} = p) :
    1 - 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) ≤
      μ.real {ω | (∑ k : Fin m, ε k ω) / (m : ℝ) - t ≤ p ∧
        p ≤ (∑ k : Fin m, ε k ω) / (m : ℝ) + t} := by
  have hrange : ∀ k, ∀ᵐ ω ∂μ, ε k ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    filter_upwards [h01 k] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hmean : ∀ k, ∫ ω, ε k ω ∂μ = p := by
    intro k
    have hae : ε k =ᵐ[μ] Set.indicator {ω | ε k ω = 1} (1 : Ω → ℝ) := by
      filter_upwards [h01 k] with ω hω
      rcases hω with h0 | h1
      · simp [Set.indicator, h0]
      · simp [Set.indicator, h1]
    have hms : MeasurableSet {ω | ε k ω = 1} := measurableSet_eq_fun (hmeas k) measurable_const
    rw [integral_congr_ae hae, integral_indicator_one hms, hprob k]
  have h := hoeffding_repaired hm (a := 0) (b := 1) (mean := p) zero_lt_one ht.le
    (fun k ↦ (hmeas k).aemeasurable) hindep hrange hmean
  simpa using h

/-- Sample mean `X^i = (1 / m) ∑_{k=1}^m ε^{(i)}_k` of `m` independent target-qubit measurements
of `qsacCircuit F i` (Eq. `\label{sample_mean}`, `main.tex:564`). -/
noncomputable def qsacSampleMean {n m : ℕ} (ω : Fin m → BitString (n + 1)) : ℝ :=
  (∑ k : Fin m, bitVal ℝ (ω k (Fin.last n))) / (m : ℝ)

/-- Expansion of `qsacSampleMean`. -/
theorem qsacSampleMean_eq_div_sum {n m : ℕ} (ω : Fin m → BitString (n + 1)) :
    qsacSampleMean ω = (∑ k : Fin m, bitVal ℝ (ω k (Fin.last n))) / (m : ℝ) := by
  rfl

/-- Theorem 2 (`\label{sample_complexity}`, `main.tex:560-574`, concrete QSAC circuit form):
measuring `m ≥ 1` independent runs of `qsacCircuit F i` yields empirical mean `X^i` satisfying
`Pr[X^i - t ≤ p_i ≤ X^i + t] ≥ 1 - 2 exp(-2 m t²)`, where `p_i = qsacProbOne F i`. -/
theorem theorem2_qsac_sample_complexity {n m : ℕ} (hm : 0 < m) (F : BooleanFunction n) (i : Fin n)
    {t : ℝ} (ht : 0 < t) :
    1 - 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦
          (qsacCircuit F i).measure (fun _ ↦ false))).toOuterMeasure
        {ω | qsacSampleMean ω - t ≤ qsacProbOne F i ∧
          qsacProbOne F i ≤ qsacSampleMean ω + t}).toReal := by
  let p : PMF (BitString (n + 1)) := (qsacCircuit F i).measure (fun _ ↦ false)
  let score : BitString (n + 1) → ℝ := fun z ↦ bitVal ℝ (z (Fin.last n))
  have hrange : ∀ z ∈ p.support, score z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z _
    cases h : z (Fin.last n) <;> simp [score, h]
  have h := hoeffding_pmf_repaired p score hm zero_lt_one ht.le hrange
  have hmean : ∑ z : BitString (n + 1), (p z).toReal * score z = qsacProbOne F i :=
    qsacExpect_eq_qsacProbOne F i
  dsimp only at h
  rw [hmean] at h
  have h1 : (1 - 0 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, div_one] at h
  exact h

/-- Sample complexity bound for the QSAC algorithm (`main.tex:576-578`): for any `t > 0`,
`δ > 0`, and `m ≥ log(2 / δ) / (2t²)` (`m ≥ 1`), independent of the input dimension `n`, the
QSAC sample mean lies within `t` of `p_i` with probability at least `1 - δ`. -/
theorem qsac_sample_complexity_bound {n m : ℕ} (hm : 0 < m) (F : BooleanFunction n) (i : Fin n)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hsample : Real.log (2 / δ) / (2 * t ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin m ↦
          (qsacCircuit F i).measure (fun _ ↦ false))).toOuterMeasure
        {ω | qsacSampleMean ω - t ≤ qsacProbOne F i ∧
          qsacProbOne F i ≤ qsacSampleMean ω + t}).toReal := by
  have hbase := theorem2_qsac_sample_complexity hm F i ht
  have h2t2 : 0 < 2 * t ^ 2 := by positivity
  have hexp_le : 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ := by
    have hmul : Real.log (2 / δ) ≤ 2 * (m : ℝ) * t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsample h2t2.le
      rw [div_mul_cancel₀ _ h2t2.ne'] at h1
      linarith
    have h2 : Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ / 2 := by
      calc Real.exp (-2 * (m : ℝ) * t ^ 2)
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
        _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ)]
        _ = δ / 2 := by field_simp [hδ.ne']
    linarith
  linarith

/-- Under Definition 2 (`\label{sample}`, `main.tex:530-532`), the exact sampling complexity for
the QSAC Hoeffding tail bound `m ↦ 2 exp(-2 m t²)` at confidence parameter `δ ∈ (0, 1]` is
`⌈log(2 / δ) / (2t²)⌉` (`main.tex:578`). -/
theorem qsac_isSampleComplexity {t δ : ℝ} (ht : 0 < t) (hδ0 : 0 < δ) :
    IsSampleComplexity (fun m : ℕ ↦ 2 * Real.exp (-2 * (m : ℝ) * t ^ 2)) δ
      (Nat.ceil (Real.log (2 / δ) / (2 * t ^ 2))) := by
  have h2t2 : 0 < 2 * t ^ 2 := by positivity
  have hiff : ∀ m : ℕ, 2 * Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ ↔
      Real.log (2 / δ) / (2 * t ^ 2) ≤ (m : ℝ) := by
    intro m
    constructor
    · intro h
      have h1 : Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ / 2 := by linarith
      have hneg : -2 * (m : ℝ) * t ^ 2 = -(2 * (m : ℝ) * t ^ 2) := by ring
      have h2 : 2 / δ ≤ Real.exp (2 * (m : ℝ) * t ^ 2) := by
        rw [hneg, Real.exp_neg] at h1
        have hinv := (inv_le_comm₀ (Real.exp_pos _) (div_pos hδ0 (by norm_num))).mp h1
        simpa [inv_div] using hinv
      have hlog : Real.log (2 / δ) ≤ 2 * (m : ℝ) * t ^ 2 := by
        have := Real.log_le_log (div_pos (by norm_num) hδ0) h2
        rwa [Real.log_exp] at this
      rw [div_le_iff₀ h2t2]
      linarith
    · intro h
      have hmul : Real.log (2 / δ) ≤ 2 * (m : ℝ) * t ^ 2 := by
        have h1 := (div_le_iff₀ h2t2).mp h
        linarith
      have h2 : Real.exp (-2 * (m : ℝ) * t ^ 2) ≤ δ / 2 := by
        calc Real.exp (-2 * (m : ℝ) * t ^ 2)
          _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
          _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
          _ = δ / 2 := by field_simp [hδ0.ne']
      linarith
  rw [isSampleComplexity_iff]
  refine ⟨(hiff _).mpr (Nat.le_ceil _), fun m hm ↦ Nat.ceil_le.mpr ((hiff m).mp hm)⟩

/-! ### Section 6.3: Algorithm comparison (Table 1) and non-vacuity witness -/

/-- Total oracle query comparison across all `n` iterations (Table 1,
`main.tex:598-604`): for all `n ≥ 1`, QSAC makes `n` oracle queries, strictly fewer than the
direct (`2n`) and Forrelation (`5n`) algorithms. -/
theorem qsac_query_comparison {n : ℕ} (hn : 1 ≤ n) :
    n * (qsacTimeComplexity n).oracleCalls = n ∧
      n * (directTimeComplexity n).oracleCalls = 2 * n ∧
      n * (forrelationTimeComplexity n).oracleCalls = 5 * n ∧
      n * (qsacTimeComplexity n).oracleCalls < n * (directTimeComplexity n).oracleCalls ∧
      n * (directTimeComplexity n).oracleCalls < n * (forrelationTimeComplexity n).oracleCalls := by
  simp only [qsacTimeComplexity_oracleCalls, directTimeComplexity_oracleCalls,
    forrelationTimeComplexity_oracleCalls]
  omega

/-- Concrete non-degenerate joint non-vacuity witness at `n = 3`: `sacExample` on `𝔽₂³` satisfies
SAC, yields exact QSAC probability `1/2`, direct zero-probability `0`, Forrelation zero-probability
`1`, and satisfies the sample-complexity confidence bound `1 - 1/4 = 3/4` at `m = 10`, `t = 1/2`,
`δ = 1/4`. -/
theorem qsac_nonvacuity_witness :
    let F : BooleanFunction 3 := sacExample (n := 3) (by omega)
    SatisfiesSAC F ∧
      qsacProbOne F 0 = 1 / 2 ∧
      directZeroProb F 0 = 0 ∧
      forrelationZeroProb F 0 = 1 ∧
      (3 / 4 : ℝ) ≤
        ((Cslib.Probability.PMF.pi (fun _ : Fin 10 ↦
            (qsacCircuit F 0).measure (fun _ ↦ false))).toOuterMeasure
          {ω | qsacSampleMean ω - (1 / 2 : ℝ) ≤ qsacProbOne F 0 ∧
            qsacProbOne F 0 ≤ qsacSampleMean ω + (1 / 2 : ℝ)}).toReal := by
  intro F
  have hsac : SatisfiesSAC F := satisfiesSAC_sacExample (n := 3) (by omega)
  have hp : qsacProbOne F 0 = 1 / 2 := (satisfiesSAC_iff_qsacProbOne_eq_half F).mp hsac 0
  have hd : directZeroProb F 0 = 0 := (satisfiesSAC_iff_directZeroProb_eq_zero F).mp hsac 0
  have hf : forrelationZeroProb F 0 = 1 := forrelationZeroProb_eq_one_of_sac hsac 0
  refine ⟨hsac, hp, hd, hf, ?_⟩
  have hlog : Real.log (2 / (1 / 4 : ℝ)) / (2 * (1 / 2 : ℝ) ^ 2) ≤ (10 : ℝ) := by
    have h8 : Real.log 8 ≤ 5 := by
      have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
        have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
        have h3 : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
        have hsplit : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          norm_num
        linarith
      have hexp5 : (8 : ℝ) ≤ Real.exp 5 :=
        hexp3.trans (Real.exp_le_exp.mpr (by norm_num))
      have h := Real.log_le_log (by norm_num) hexp5
      rwa [Real.log_exp] at h
    have hdiv : (2 : ℝ) / (1 / 4 : ℝ) = 8 := by norm_num
    rw [hdiv]
    have hsimp : Real.log 8 / (2 * (1 / 2 : ℝ) ^ 2) = 2 * Real.log 8 := by ring
    linarith
  have hbound := qsac_sample_complexity_bound (n := 3) (m := 10) (by omega) F 0
    (t := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by simpa using hlog)
  linarith

end Papers.arxiv_2211_15356
