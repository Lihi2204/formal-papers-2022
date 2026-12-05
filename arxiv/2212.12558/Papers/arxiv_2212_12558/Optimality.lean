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

public import Papers.arxiv_2212_12558.ConfidenceIntervals
public import Papers.arxiv_2212_12558.LinearBounds

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Buehler Optimality and Comparison with Binomial and Hoeffding Bounds

This module formalizes Section 4 (Proposition 2 and comparisons with `\hat q^0` and `\hat q^1`)
together with Hoeffding's 1963 confidence interval `\hat q^H` (`\label{eq:Hoeffding}`) from
Section 1 of Bancal and Sekatski (2022, `arXiv:2212.12558`):

- Monotonicity of `\hat q^f_\alpha(k, n)` in `k` (`qHatF_mono_k`).
- Proposition 2 (`main.tex:441-494`): `\hat q^f_\alpha(n\bar T, n)` is the largest monotonically
  increasing lower confidence bound (and `1 - \hat q^f_\alpha(n - n\bar T, n)` is the smallest
  monotonically increasing upper confidence bound) valid at confidence level `1 - \alpha` across
  all independent Bernoulli trials (`qHatF_buehler_optimal`,
  `qHatF_buehler_optimal_of_iIndepFun`, `one_sub_qHatF_buehler_optimal`).
- Clopper–Pearson comparison (`main.tex:496-497`): `\hat q^0_\alpha(1, n) = 1 - (1 - \alpha)^{1/n}`
  strictly exceeds `\hat q^f_\alpha(1, n) = \alpha / n` for `2 ≤ n`, `0 < \alpha < 1`, refuting
  validity of `\hat q^0` for heterogeneous trials (`qHatZero_one_eq`,
  `qHatF_one_lt_qHatZero_one`, `exists_not_valid_qHatZero`).
- Shifted Clopper–Pearson comparison (`\label{eq:MunichBound}`, `main.tex:498-504`):
  `\lim_{\alpha \to 1^-} \hat q^1_\alpha(k, n) = 1` for `2 ≤ k ≤ n`, together with failure of
  `\hat q^1` for large `\alpha` when `n ≥ 3` (`tendsto_qHatOne`, `exists_not_valid_qHatOne`,
  `not_valid_qHatOne_three`).
- Hoeffding's 1963 confidence interval (`\label{eq:Hoeffding}`, `main.tex:179-182`):
  `1 - \alpha ≤ P(\hat q^H_\alpha(n\bar T, n) ≤ \bar q)` for `0 < \alpha ≤ 1`
  (`iIndepFun.qHatH_le_mean_prob`, `qHatH_le_mean_poissonBinomial`).

## Main declarations

- `Papers.«arxiv-2212.12558».qHatF_mono_k`: monotonicity of `\hat q^f_\alpha(k, n)` in `k`.
- `Papers.«arxiv-2212.12558».qHatF_buehler_optimal`,
  `Papers.«arxiv-2212.12558».qHatF_buehler_optimal_of_iIndepFun`, and
  `Papers.«arxiv-2212.12558».one_sub_qHatF_buehler_optimal`: Proposition 2 (Buehler optimality).
- `Papers.«arxiv-2212.12558».qHatZero_one_eq`,
  `Papers.«arxiv-2212.12558».qHatF_one_lt_qHatZero_one`,
  and `Papers.«arxiv-2212.12558».exists_not_valid_qHatZero`: invalidity of `\hat q^0`.
- `Papers.«arxiv-2212.12558».tendsto_qHatOne`, `Papers.«arxiv-2212.12558».exists_not_valid_qHatOne`,
  and `Papers.«arxiv-2212.12558».not_valid_qHatOne_three`: large-`\alpha` failure of `\hat q^1`.
- `Papers.«arxiv-2212.12558».iIndepFun.qHatH_le_mean_prob` and
  `Papers.«arxiv-2212.12558».qHatH_le_mean_poissonBinomial`: validity of Hoeffding's `\hat q^H`.

## Source correspondence

From `main.tex` (`arXiv:2212.12558`):
- Section 1 (`\label{eq:Hoeffding}`): `iIndepFun.qHatH_le_mean_prob`,
  `qHatH_le_mean_poissonBinomial`.
- Section 4 (`Proposition 2`, `\label{eq:qprime}`): `qHatF_mono_k`, `qHatF_buehler_optimal`,
  `qHatF_buehler_optimal_of_iIndepFun`, `one_sub_qHatF_buehler_optimal`.
- Section 4 (`\label{eq:MunichBound}`): `qHatZero_one_eq`, `qHatF_one_lt_qHatZero_one`,
  `exists_not_valid_qHatZero`, `tendsto_qHatOne`, `exists_not_valid_qHatOne`,
  `not_valid_qHatOne_three`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_12558

/-! ### Monotonicity of `\hat q^f` and Buehler optimality (Proposition 2) -/

/-- Monotonicity of `\hat q^f_\alpha(k, n)` in the success count `0 ≤ k ≤ n` for `1 ≤ n` and
`\alpha ∈ [0, 1]`. -/
theorem qHatF_mono_k {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (fun k : ℕ ↦ qHatF α k n) (Iic n) := by
  intro k₁ hk₁ k₂ hk₂ hle
  simp only [mem_Iic] at hk₁ hk₂
  dsimp only
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁_pos
  · rw [qHatF_zero]
    exact qHatF_nonneg α hn
  · let d₁ : ℤ := (k₁ : ℤ) - 1
    let d₂ : ℤ := (k₂ : ℤ) - 1
    have hd1_0 : 0 ≤ d₁ := by omega
    have hd1_n : d₁ ≤ (n : ℤ) - 1 := by omega
    have hd2_0 : 0 ≤ d₂ := by omega
    have hd2_n : d₂ ≤ (n : ℤ) - 1 := by omega
    rw [qHatF_def, qHatF_def]
    change fTilde α d₁ n ≤ fTilde α d₂ n
    obtain ⟨hm₁, heq₁⟩ := fBound_fTilde_eq hn hd1_0 hd1_n hα0 hα1
    obtain ⟨hm₂, heq₂⟩ := fBound_fTilde_eq hn hd2_0 hd2_n hα0 hα1
    by_contra hnot
    have hlt : fTilde α d₂ n < fTilde α d₁ n := lt_of_not_ge hnot
    have hq2_mem : fTilde α d₂ n ∈ Icc (0 : ℝ) (((d₁ : ℝ) + 1) / n) :=
      ⟨hm₂.1, hlt.le.trans hm₁.2⟩
    have hstrict := strictMonoOn_fBound hn hd1_0 hd1_n hq2_mem hm₁ hlt
    have hant := fBound_antitone_d hn hm₂.1 (hm₂.2.trans ((div_le_one (Nat.cast_pos.mpr hn)).mpr
      (by exact_mod_cast (by omega : d₂ + 1 ≤ n))))
      (by omega : -1 ≤ d₁) (by omega : d₁ ≤ d₂) (by omega : d₂ ≤ n)
    linarith

private lemma poissonBinomialMeasure_preimage_sub_opt {ι : Type*} [Fintype ι]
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

/-- **Proposition 2 (Lower Buehler optimality of `\hat q^f_\alpha`)**: for `1 ≤ n` and
`0 ≤ \alpha < 1`, any estimator `qEst : ℕ → ℝ` that is monotonically increasing on `{0, ..., n}`
and satisfies `1 - \alpha ≤ P(qEst(n\bar T) ≤ \bar q)` for all `p : Fin n → unitInterval` satisfies
`qEst k ≤ \hat q^f_\alpha(k, n)` for every `0 ≤ k ≤ n`. -/
theorem qHatF_buehler_optimal {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (qEst : ℕ → ℝ) (hqEst_mono : MonotoneOn qEst (Iic n))
    (hqEst_valid : ∀ p : Fin n → unitInterval,
      1 - α ≤ (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ (∑ i, (p i : ℝ)) / n})
    {k : ℕ} (hkn : k ≤ n) :
    qEst k ≤ qHatF α k n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [qHatF_zero]
    by_contra hnot
    have hgt : 0 < qEst 0 := lt_of_not_ge hnot
    have hv := hqEst_valid 0
    have hmean0 : (∑ i : Fin n, (((0 : Fin n → unitInterval) i) : ℝ)) / n = 0 := by simp
    rw [hmean0] at hv
    have hsub : {m : ℕ | qEst m ≤ 0} ⊆ ({0} : Set ℕ)ᶜ := by
      intro m hm h0
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm h0
      subst h0
      linarith
    have hle_compl : (poissonBinomialMeasure (0 : Fin n → unitInterval)).real
        {m : ℕ | qEst m ≤ 0} ≤
        (poissonBinomialMeasure (0 : Fin n → unitInterval)).real ({0}ᶜ : Set ℕ) :=
      measureReal_mono hsub
    have hIic0 : (poissonBinomialMeasure (0 : Fin n → unitInterval)).real (Iic 0) = 1 :=
      poissonBinomialMeasure_real_Iic_eq_one_of_upper_le 0 (by simp)
    have h0_eq : (Iic (0 : ℕ) : Set ℕ) = {0} := by ext m; simp
    rw [h0_eq] at hIic0
    have hcompl0 : (poissonBinomialMeasure (0 : Fin n → unitInterval)).real ({0}ᶜ : Set ℕ) = 0 := by
      rw [measureReal_compl .of_discrete, probReal_univ, hIic0, sub_self]
    linarith
  · have hq_top : qEst n ≤ 1 := by
      have hv := hqEst_valid 1
      have hmean1 : (∑ i : Fin n, (((1 : Fin n → unitInterval) i) : ℝ)) / n = 1 := by
        simp [div_self hn_pos.ne']
      rw [hmean1] at hv
      by_contra hnot
      have hgt : 1 < qEst n := lt_of_not_ge hnot
      have hsub : {m : ℕ | qEst m ≤ 1} ⊆ ({n} : Set ℕ)ᶜ := by
        intro m hm hn_eq
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm hn_eq
        subst hn_eq
        linarith
      have hle_compl : (poissonBinomialMeasure (1 : Fin n → unitInterval)).real
          {m : ℕ | qEst m ≤ 1} ≤
          (poissonBinomialMeasure (1 : Fin n → unitInterval)).real ({n}ᶜ : Set ℕ) :=
        measureReal_mono hsub
      have hlt_n : (poissonBinomialMeasure (1 : Fin n → unitInterval)).real (Iic (n - 1)) = 0 :=
        poissonBinomialMeasure_real_Iic_eq_zero_of_lt_lower 1 (by simp; omega)
      have hcard_n : (poissonBinomialMeasure (1 : Fin n → unitInterval)).real (Iic n) = 1 := by
        rw [measureReal_def]
        simpa [Fintype.card_fin] using congrArg ENNReal.toReal
          (poissonBinomialMeasure_Iic_card (1 : Fin n → unitInterval))
      have hsplit : (Iic n : Set ℕ) = Iic (n - 1) ∪ {n} := by
        ext m; simp only [mem_Iic, mem_union, mem_singleton_iff]; omega
      have hdisj : Disjoint (Iic (n - 1)) ({n} : Set ℕ) :=
        Set.disjoint_singleton_right.mpr (by simp; omega)
      rw [hsplit, measureReal_union hdisj .of_discrete, hlt_n, zero_add] at hcard_n
      have hcompl0 : (poissonBinomialMeasure (1 : Fin n → unitInterval)).real ({n}ᶜ : Set ℕ) =
          0 := by
        rw [measureReal_compl .of_discrete, probReal_univ, hcard_n, sub_self]
      linarith
    set y : ℝ := qEst k
    have hy1 : y ≤ 1 := (hqEst_mono hkn (by simp) hkn).trans hq_top
    by_cases hy0 : y ≤ 0
    · exact hy0.trans (qHatF_nonneg α hn)
    · have hy0_pos : 0 < y := lt_of_not_ge hy0
      by_contra hnot
      have hlt_hat : qHatF α k n < y := lt_of_not_ge hnot
      have hhat_nonneg : 0 ≤ qHatF α k n := qHatF_nonneg α hn
      let δ : ℝ := (y - qHatF α k n) / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hδ_lt : δ < y := by dsimp [δ]; linarith
      let q : ℝ := y - δ
      have hq0 : 0 ≤ q := by dsimp [q]; linarith
      have hq1 : q ≤ 1 := by dsimp [q]; linarith
      have hq_lt_y : q < y := by dsimp [q]; linarith
      have hhat_lt_q : qHatF α k n < q := by dsimp [q, δ]; linarith
      obtain ⟨p, hp_sum, hp_val⟩ :=
        exists_poissonBinomial_real_Iic_eq_one_sub_fBound hn (by omega : k - 1 ≤ n) hq0 hq1
      have hv := hqEst_valid p
      rw [hp_sum] at hv
      have hinter : (poissonBinomialMeasure p).real ({m : ℕ | qEst m ≤ q} ∩ Iic n) =
          (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ q} := by
        have hcompl : poissonBinomialMeasure p (Iic n)ᶜ = 0 := by
          rw [measure_compl .of_discrete (measure_ne_top _ _)]
          have hcard1 : poissonBinomialMeasure p (Iic n) = 1 := by
            simpa [Fintype.card_fin] using poissonBinomialMeasure_Iic_card p
          rw [hcard1, measure_univ, tsub_self]
        have hdiff0 : poissonBinomialMeasure p ({m : ℕ | qEst m ≤ q} \ Iic n) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) hcompl
        have hsplit := measure_inter_add_sdiff {m : ℕ | qEst m ≤ q}
          (measurableSet_Iic (a := n)) (μ := poissonBinomialMeasure p)
        rw [hdiff0, add_zero] at hsplit
        rw [measureReal_def, measureReal_def, hsplit]
      have hsub : {m : ℕ | qEst m ≤ q} ∩ Iic n ⊆ Iic (k - 1) := by
        rintro m ⟨hmq, hmn⟩
        simp only [mem_ofPred_eq, mem_Iic] at hmq hmn ⊢
        by_contra hm_ge
        have hkm : k ≤ m := by omega
        have hle := hqEst_mono hkn hmn hkm
        linarith
      have hle_tail : (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ q} ≤
          (poissonBinomialMeasure p).real (Iic (k - 1)) := by
        rw [← hinter]
        exact measureReal_mono hsub
      rw [hp_val] at hle_tail
      have hf_le : fBound q ((k - 1 : ℕ) : ℤ) n ≤ α := by linarith
      have hcast_d : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hcast_d] at hf_le
      have hq_bound : q ≤ ((k : ℝ)) / n := by
        by_contra hnot_q
        have hq_gt : (k : ℝ) / n < q := lt_of_not_ge hnot_q
        have hle_f : (((k : ℤ) - 1 : ℤ) : ℝ) ≤ (n : ℝ) * q - 1 := by
          have := (div_lt_iff₀' hn_pos).mp hq_gt
          push_cast; linarith
        rw [fBound_of_le hle_f] at hf_le
        linarith
      have hq_bound' : q ≤ ((((k : ℤ) - 1 : ℤ) : ℝ) + 1) / n := by
        push_cast; simpa using hq_bound
      have hd0 : 0 ≤ (k : ℤ) - 1 := by omega
      have hdn : (k : ℤ) - 1 ≤ (n : ℤ) - 1 := by omega
      have hmono := monotoneOn_fTilde hn hd0 hdn
        ⟨fBound_nonneg q ((k : ℤ) - 1) n, fBound_le_one q ((k : ℤ) - 1) n⟩
        ⟨hα0, hα1.le⟩ hf_le
      dsimp only at hmono
      rw [fTilde_fBound_eq hn hd0 hdn hq0 hq_bound', ← qHatF_def] at hmono
      linarith

/-- Independent random-variable formulation of Proposition 2 (Buehler optimality of
`\hat q^f_\alpha`): if `qEst` is monotonically increasing on `{0, ..., n}` and achieves coverage
`1 - \alpha` across all probability spaces and independent Bernoulli families, then
`qEst k ≤ \hat q^f_\alpha(k, n)` for `0 ≤ k ≤ n`. -/
theorem qHatF_buehler_optimal_of_iIndepFun.{u}
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (qEst : ℕ → ℝ) (hqEst_mono : MonotoneOn qEst (Iic n))
    (hqEst_valid : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℕ)
      (p : Fin n → unitInterval),
      iIndepFun X P → (∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) →
      1 - α ≤ P.real {ω | qEst (∑ i, X i ω) ≤ (∑ i, (p i : ℝ)) / n})
    {k : ℕ} (hkn : k ≤ n) :
    qEst k ≤ qHatF α k n := by
  refine qHatF_buehler_optimal hn hα0 hα1 qEst hqEst_mono (fun p ↦ ?_) hkn
  let μ : Fin n → Measure ℕ := fun i ↦ Ber((1 : ℕ), 0, p i)
  let P₀ : Measure (Fin n → ℕ) := Measure.pi μ
  let e : ULift.{u} (Fin n → ℕ) ≃ᵐ (Fin n → ℕ) := MeasurableEquiv.ulift
  let P : Measure (ULift.{u} (Fin n → ℕ)) := P₀.map e.symm
  let X : Fin n → ULift.{u} (Fin n → ℕ) → ℕ := fun i ω ↦ (e ω) i
  have hm_eval : ∀ i : Fin n, Measurable (fun x : Fin n → ℕ ↦ x i) := fun i ↦ measurable_pi_apply i
  have hcoord : ∀ i : Fin n, HasLaw (fun x : Fin n → ℕ ↦ x i) (μ i) P₀ := fun i ↦
    (measurePreserving_eval μ i).hasLaw
  have hm_X : ∀ i : Fin n, Measurable (X i) := fun i ↦ (hm_eval i).comp e.measurable
  have hX : ∀ i : Fin n, HasLaw (X i) (μ i) P := fun i ↦ by
    refine ⟨(hm_X i).aemeasurable, ?_⟩
    dsimp only [P]
    rw [Measure.map_map (hm_X i) e.symm.measurable]
    have hcomp : (X i ∘ e.symm) = fun x : Fin n → ℕ ↦ x i := by
      funext x; simp [X]
    rw [hcomp, (hcoord i).map_eq]
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
    have h1 : P.map (fun ω i ↦ X i ω) = P₀ := by
      have hm_fun : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hm_X
      dsimp only [P]
      rw [Measure.map_map hm_fun e.symm.measurable]
      have hcomp : (fun ω : ULift.{u} (Fin n → ℕ) ↦ fun i : Fin n ↦ X i ω) ∘ e.symm = id := by
        funext x i; simp [X]
      rw [hcomp, Measure.map_id]
    have h2 : Measure.pi (fun i ↦ P.map (X i)) = Measure.pi μ := by
      congr 1; funext i; exact (hX i).map_eq
    rw [h1, h2]
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hv := hqEst_valid (ULift.{u} (Fin n → ℕ)) P X p hindep hX
  have hmeas_eq : P.real {ω | qEst (∑ i, X i ω) ≤ (∑ i, (p i : ℝ)) / n} =
      (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ (∑ i, (p i : ℝ)) / n} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rwa [← hmeas_eq]

/-- **Proposition 2 (Upper Buehler optimality, `main.tex:494`)**: for `1 ≤ n` and `0 ≤ \alpha < 1`,
any estimator `qUp : ℕ → ℝ` that is monotonically increasing on `{0, ..., n}` and satisfies
`1 - \alpha ≤ P(\bar q ≤ qUp(n\bar T))` for all `p : Fin n → unitInterval` satisfies
`1 - \hat q^f_\alpha(n - k, n) ≤ qUp k` for every `0 ≤ k ≤ n`. -/
theorem one_sub_qHatF_buehler_optimal {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (qUp : ℕ → ℝ) (hqUp_mono : MonotoneOn qUp (Iic n))
    (hqUp_valid : ∀ p : Fin n → unitInterval,
      1 - α ≤ (poissonBinomialMeasure p).real {m : ℕ | (∑ i, (p i : ℝ)) / n ≤ qUp m})
    {k : ℕ} (hkn : k ≤ n) :
    1 - qHatF α (n - k) n ≤ qUp k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let qEst : ℕ → ℝ := fun m ↦ 1 - qUp (n - m)
  have hqEst_mono : MonotoneOn qEst (Iic n) := by
    intro m₁ hm₁ m₂ hm₂ hle
    simp only [mem_Iic] at hm₁ hm₂
    dsimp [qEst]
    linarith [hqUp_mono (by simp only [mem_Iic]; omega) (by simp only [mem_Iic]; omega)
      (by omega : n - m₂ ≤ n - m₁)]
  have hqEst_valid : ∀ p : Fin n → unitInterval,
      1 - α ≤ (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ (∑ i, (p i : ℝ)) / n} := by
    intro p
    let pComp : Fin n → unitInterval := fun i ↦ σ (p i)
    have hsum_comp : (∑ i, (pComp i : ℝ)) / n = 1 - (∑ i, (p i : ℝ)) / n := by
      have hsum : ∑ i, (pComp i : ℝ) = (n : ℝ) - ∑ i, (p i : ℝ) := by
        simp only [pComp, unitInterval.coe_symm_eq, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum, sub_div, div_self hn_pos.ne']
    have hv := hqUp_valid pComp
    rw [hsum_comp] at hv
    have hpre : (fun m ↦ Fintype.card (Fin n) - m) ⁻¹'
        {m : ℕ | 1 - (∑ i, (p i : ℝ)) / n ≤ qUp m} =
        {m : ℕ | qEst m ≤ (∑ i, (p i : ℝ)) / n} := by
      ext m
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin, qEst]
      constructor <;> intro h <;> linarith
    have hmeas_eq : (poissonBinomialMeasure p).real {m : ℕ | qEst m ≤ (∑ i, (p i : ℝ)) / n} =
        (poissonBinomialMeasure pComp).real {m : ℕ | 1 - (∑ i, (p i : ℝ)) / n ≤ qUp m} := by
      rw [← hpre, measureReal_def, poissonBinomialMeasure_preimage_sub_opt p, measureReal_def]
    rw [hmeas_eq]
    exact hv
  have hopt := qHatF_buehler_optimal hn hα0 hα1 qEst hqEst_mono hqEst_valid (by omega : n - k ≤ n)
  dsimp [qEst] at hopt
  rw [Nat.sub_sub_self hkn] at hopt
  linarith

/-! ### Clopper–Pearson `\hat q^0`, shifted `\hat q^1`, and Hoeffding `\hat q^H` -/

/-- Closed form `\hat q^0_\alpha(1, n) = 1 - (1 - \alpha)^{1/n}` for `1 ≤ n` and
`\alpha ∈ (0, 1)` (`main.tex:496`). -/
theorem qHatZero_one_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    qHatZero α 1 n = 1 - (1 - α) ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1m_lt : 1 - α < 1 := by linarith
  let x : ℝ := 1 - (1 - α) ^ ((1 : ℝ) / n)
  have hpow_pos : 0 < (1 - α) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos h1m_pos _
  have hpow_lt : (1 - α) ^ ((1 : ℝ) / n) < 1 :=
    Real.rpow_lt_one h1m_pos.le h1m_lt (by positivity)
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hbeta : regularizedIncompleteBeta 1 (n : ℝ) x = α := by
    rw [regularizedIncompleteBeta_one_left hn_pos hx0.le hx1.le]
    have h1mx : 1 - x = (1 - α) ^ ((1 : ℝ) / n) := by dsimp [x]; ring
    rw [h1mx, ← Real.rpow_mul h1m_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    ring
  rw [qHatZero_def, Nat.cast_one, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, ← hbeta,
    inverseRegularizedIncompleteBeta_regularizedIncompleteBeta one_pos hn_pos hx0 hx1]
  rw [hbeta]

/-- Strict Clopper–Pearson exceedance at `k = 1` (`main.tex:496`): for `2 ≤ n` and
`\alpha ∈ (0, 1)`, `\hat q^f_\alpha(1, n) = \alpha / n < \hat q^0_\alpha(1, n)`. -/
theorem qHatF_one_lt_qHatZero_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    qHatF α 1 n < qHatZero α 1 n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [← qHatG_eq_qHatF_of_le_one hα0.le hα1.le hn1 le_rfl, qHatG_one_eq hn1 hα0.le,
    qHatZero_one_eq hn1 hα0 hα1]
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1a_pos : 0 < 1 - α / n := by
    have : α / n < 1 := (div_lt_one hn_pos).mpr (hα1.trans_le (by exact_mod_cast hn1))
    linarith
  have hbern : 1 + ((n - 1 : ℕ) : ℝ) * (-α / n) ≤ (1 + (-α / n)) ^ (n - 1) := by
    refine one_add_mul_le_pow ?_ (n - 1)
    have hle : α / n ≤ 1 := (div_le_one hn_pos).mpr (hα1.le.trans (by exact_mod_cast hn1))
    rw [neg_div]
    linarith
  have hmul : 1 - α < (1 - α / n) ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hsplit : (1 - α / n) ^ n = (1 - α / n) * (1 - α / n) ^ (n - 1) := by
      nth_rw 2 [hn_eq]
      rw [pow_succ']
    have hneg_eq : 1 + (-α / n) = 1 - α / n := by ring
    rw [hneg_eq] at hbern
    have hprod := mul_le_mul_of_nonneg_left hbern h1a_pos.le
    rw [← hsplit] at hprod
    have hexpand : (1 - α / n) * (1 + ((n - 1 : ℕ) : ℝ) * (-α / n)) =
        1 - α + (((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) * α ^ 2 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      field_simp [hn_pos.ne']
      ring
    have hpos_rem : 0 < (((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2) * α ^ 2 := by
      have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    linarith
  have hrpow : (1 - α) ^ ((1 : ℝ) / n) < 1 - α / n := by
    have hpow_lt := Real.rpow_lt_rpow h1m_pos.le
      (by simpa [Real.rpow_natCast] using hmul : 1 - α < (1 - α / n) ^ (n : ℝ))
      (one_div_pos.mpr hn_pos)
    rwa [← Real.rpow_mul h1a_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hpow_lt
  linarith

/-- Invalidity of the Clopper–Pearson bound `\hat q^0_\alpha` for heterogeneous Bernoulli trials
(`main.tex:496`): for every `2 ≤ n` and `0 < \alpha < 1`, there exists `p : Fin n → unitInterval`
such that `P(\hat q^0_\alpha(n\bar T, n) ≤ \bar q) < 1 - \alpha`. -/
theorem exists_not_valid_qHatZero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ p : Fin n → unitInterval,
      (poissonBinomialMeasure p).real {k : ℕ | qHatZero α k n ≤ (∑ i, (p i : ℝ)) / n} < 1 - α := by
  have hn1 : 1 ≤ n := by omega
  let _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlt := qHatF_one_lt_qHatZero_one hn hα0 hα1
  rw [← qHatG_eq_qHatF_of_le_one hα0.le hα1.le hn1 le_rfl, qHatG_one_eq hn1 hα0.le] at hlt
  let r : ℝ := qHatZero α 1 n
  have hα_lt_nr : α < n * r := (div_lt_iff₀' hn_pos).mp hlt
  let b : ℝ := min ((n : ℝ) * r) 1
  have hα_lt_b : α < b := lt_min hα_lt_nr hα1
  let q : ℝ := (α + b) / 2
  have hq_gt_α : α < q := by dsimp [q]; linarith
  have hq_lt_b : q < b := by dsimp [q]; linarith
  have hq_lt_1 : q < 1 := hq_lt_b.trans_le (min_le_right _ _)
  have hq_lt_nr : q < n * r := hq_lt_b.trans_le (min_le_left _ _)
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hq_lt_1.le⟩
  let p : Fin n → unitInterval := fun i ↦ if i = 0 then ⟨q, hq_mem⟩ else 0
  refine ⟨p, ?_⟩
  have hsum : (∑ i, (p i : ℝ)) / n = q / n := by
    have h0 : ∑ i : Fin n, (p i : ℝ) = q := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (p i : ℝ)) (Finset.mem_univ 0)]
      have hrem : ∑ i ∈ Finset.univ.erase 0, (p i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [p, (Finset.mem_erase.mp hi).1]
      rw [hrem, add_zero]
      simp [p]
    rw [h0]
  rw [hsum]
  have hsub : {k : ℕ | qHatZero α k n ≤ q / n} ⊆ ({0} : Set ℕ) ∪ {k : ℕ | 2 ≤ k} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at hk ⊢
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · exfalso
      have : q / n < r := (div_lt_iff₀' hn_pos).mpr (by simpa [mul_comm] using hq_lt_nr)
      linarith
    · exact Or.inr (by omega)
  have hge2_zero : (poissonBinomialMeasure p).real {k : ℕ | 2 ≤ k} = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _), measure_eq_zero_iff_ae_notMem,
      ae_iff_of_countable]
    intro k hk hk2
    have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff p k).mp hk
    have hsub_nz : Finset.univ.filter (fun i ↦ p i ≠ 0) ⊆ {0} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      by_contra hi0
      have hpi : p i = 0 := by simp only [p, ite_eq_right_iff]; exact fun h ↦ absurd h hi0
      exact hi hpi
    have hcard_le : (Finset.univ.filter (fun i ↦ p i ≠ 0)).card ≤ 1 :=
      (Finset.card_le_card hsub_nz).trans (Finset.card_singleton (0 : Fin n)).le
    simp only [Set.mem_ofPred_eq] at hk2
    omega
  have h0_val : (poissonBinomialMeasure p).real {0} = 1 - q := by
    rw [poissonBinomialMeasure_real_singleton]
    have hpow0 : (Finset.univ.powersetCard 0 : Finset (Finset (Fin n))) = {∅} := by
      ext s; simp [Finset.powersetCard_zero]
    rw [hpow0, Finset.sum_singleton, poissonBinomialWeight_def, NNReal.coe_mul,
      Finset.prod_empty, NNReal.coe_one, one_mul, Finset.compl_empty, NNReal.coe_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have hrem1 : ∏ i ∈ Finset.univ.erase (0 : Fin n),
        (unitInterval.toNNReal (σ (p i)) : ℝ) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [p, (Finset.mem_erase.mp hi).1]
    rw [hrem1, mul_one]
    simp [p, unitInterval.coe_symm_eq]
  have hmono := measureReal_mono hsub (μ := poissonBinomialMeasure p)
  have hunion : (poissonBinomialMeasure p).real (({0} : Set ℕ) ∪ {k : ℕ | 2 ≤ k}) ≤
      (poissonBinomialMeasure p).real {0} + (poissonBinomialMeasure p).real {k : ℕ | 2 ≤ k} :=
    measureReal_union_le _ _
  linarith

/-- Limit of the shifted binomial bound `\lim_{\alpha \to 1^-} \hat q^1_\alpha(k, n) = 1` for
`2 ≤ k ≤ n` (`main.tex:504`). -/
theorem tendsto_qHatOne {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun α ↦ qHatOne α k n) (𝓝[<] 1) (𝓝 1) := by
  have ha : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - k + 2 := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hlim := tendsto_inverseRegularizedIncompleteBeta_one ha hb
  refine hlim.congr fun α ↦ ?_
  exact (qHatOne_of_two_le α hk n).symm

/-- Asymptotic invalidity of `\hat q^1` as `\alpha \to 1^-` for any `n ≥ 3` (`main.tex:504`). -/
theorem exists_not_valid_qHatOne {n : ℕ} (hn : 3 ≤ n) :
    ∃ α₀ < (1 : ℝ), ∀ α ∈ Ioo α₀ 1, ∃ p : Fin n → unitInterval,
      (poissonBinomialMeasure p).real {m : ℕ | qHatOne α m n ≤ (∑ i, (p i : ℝ)) / n} < 1 - α := by
  have hlim := tendsto_qHatOne (k := 2) (n := n) le_rfl (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2n_lt : (2 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n))
  have hev : ∀ᶠ α in 𝓝[<] 1, (2 : ℝ) / n < qHatOne α 2 n :=
    hlim.eventually (Ioi_mem_nhds h2n_lt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  let α₀ : ℝ := max 0 (1 - δ)
  have hα₀_lt : α₀ < 1 := max_lt zero_lt_one (by linarith)
  refine ⟨α₀, hα₀_lt, fun α hα ↦ ?_⟩
  have hq_gt : (2 : ℝ) / n < qHatOne α 2 n := by
    apply hmem
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα.2), neg_sub]
      linarith [le_max_right (0 : ℝ) (1 - δ), hα.1]
    · exact hα.2
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 2)
  have hA_card : A.card = 2 := by
    have hA_eq : A = Finset.univ.image (Fin.castLE (by omega : 2 ≤ n)) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hA_eq, Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  let p : Fin n → unitInterval := fun i ↦ if i ∈ A then 1 else 0
  refine ⟨p, ?_⟩
  have hsum : (∑ i, (p i : ℝ)) / n = 2 / n := by
    have hA_sum : ∑ i : Fin n, (p i : ℝ) = 2 := by
      rw [← Finset.sum_add_sum_compl A (fun i ↦ (p i : ℝ))]
      have h1 : ∑ i ∈ A, (p i : ℝ) = 2 := by
        calc ∑ i ∈ A, (p i : ℝ) = ∑ _ ∈ A, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [p, hi]
          _ = (A.card : ℝ) := by simp
          _ = 2 := by rw [hA_card]; norm_num
      have h2 : ∑ i ∈ Aᶜ, (p i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [p, Finset.mem_compl.mp hi]
      rw [h1, h2, add_zero]
    rw [hA_sum]
  rw [hsum]
  have hmeas0 : (poissonBinomialMeasure p).real {m : ℕ | qHatOne α m n ≤ 2 / n} = 0 := by
    rw [measureReal_eq_zero_iff (measure_ne_top _ _), measure_eq_zero_iff_ae_notMem,
      ae_iff_of_countable]
    intro m hm hmq
    have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff p m).mp hm
    have h1_eq : Finset.univ.filter (fun i ↦ p i = 1) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
      split_ifs with hi <;> simp [hi]
    have hnz_eq : Finset.univ.filter (fun i ↦ p i ≠ 0) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
      split_ifs with hi <;> simp [hi]
    rw [h1_eq, hnz_eq, hA_card] at hsupp
    have hm2 : m = 2 := by omega
    subst hm2
    simp only [Set.mem_ofPred_eq] at hmq
    linarith
  rw [hmeas0]
  linarith [hα.2]

/-- Explicit `n = 3, \alpha = 53 / 54` counterexample to `\hat q^1` validity. -/
theorem not_valid_qHatOne_three :
    let p : Fin 3 → unitInterval := ![1, 1, 0]
    (2 : ℝ) / 3 < qHatOne (53 / 54) 2 3 ∧
      (poissonBinomialMeasure p).real {m : ℕ | qHatOne (53 / 54) m 3 ≤ (∑ i, (p i : ℝ)) / 3} = 0 ∧
      (poissonBinomialMeasure p).real {m : ℕ | qHatOne (53 / 54) m 3 ≤ (∑ i, (p i : ℝ)) / 3} <
        1 - (53 / 54 : ℝ) := by
  intro p
  have hq : (2 : ℝ) / 3 < qHatOne (53 / 54) 2 3 := by
    rw [qHatOne_of_two_le (53 / 54) le_rfl 3]
    have ha : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have hb : ((3 : ℕ) : ℝ) - (2 : ℕ) + 2 = 3 := by norm_num
    rw [ha, hb]
    have hbeta : regularizedIncompleteBeta 1 3 (2 / 3) = 26 / 27 := by
      rw [regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hmono := strictMonoOn_inverseRegularizedIncompleteBeta one_pos (by norm_num : (0 : ℝ) < 3)
    have hlt_inv := hmono (a := 26 / 27) ⟨by norm_num, by norm_num⟩
      (b := 53 / 54) ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [← hbeta, inverseRegularizedIncompleteBeta_regularizedIncompleteBeta one_pos
      (by norm_num) (by norm_num) (by norm_num)] at hlt_inv
    exact hlt_inv
  have hsum : (∑ i, (p i : ℝ)) / 3 = 2 / 3 := by
    simp [p, Fin.sum_univ_three]
    norm_num
  have hmeas0 : (poissonBinomialMeasure p).real
      {m : ℕ | qHatOne (53 / 54) m 3 ≤ (∑ i, (p i : ℝ)) / 3} = 0 := by
    rw [hsum, measureReal_eq_zero_iff (measure_ne_top _ _), measure_eq_zero_iff_ae_notMem,
      ae_iff_of_countable]
    intro m hm hmq
    have hsupp := (poissonBinomialMeasure_singleton_ne_zero_iff p m).mp hm
    have h1_card : (Finset.univ.filter (fun i : Fin 3 ↦ p i = 1)).card = 2 := by
      have heq : Finset.univ.filter (fun i : Fin 3 ↦ p i = 1) = {0, 1} := by
        ext i; fin_cases i <;> simp [p]
      rw [heq]; decide
    have hnz_card : (Finset.univ.filter (fun i : Fin 3 ↦ p i ≠ 0)).card = 2 := by
      have heq : Finset.univ.filter (fun i : Fin 3 ↦ p i ≠ 0) = {0, 1} := by
        ext i; fin_cases i <;> simp [p]
      rw [heq]; decide
    rw [h1_card, hnz_card] at hsupp
    have hm2 : m = 2 := by omega
    subst hm2
    simp only [Set.mem_ofPred_eq] at hmq
    linarith
  exact ⟨hq, hmeas0, by rw [hmeas0]; norm_num⟩

/-- **Hoeffding's 1963 confidence interval (`\label{eq:Hoeffding}`, `main.tex:179-182`)** for
independent Bernoulli random variables `X_i` with `HasLaw (X i) Ber(1, 0, p i) P`:
`1 - \alpha ≤ P(\hat q^H_\alpha(n\bar T, n) ≤ \bar q)` for `0 < \alpha ≤ 1` (`1 ≤ |ι|`). -/
theorem iIndepFun.qHatH_le_mean_prob {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real
      {ω | qHatH α (∑ i, X i ω) (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hι
  let Y : ι → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  let Z : ι → Ω → ℝ := fun i ω ↦ Y i ω - P[Y i]
  have hY_law : ∀ i : ι, HasLaw (Y i) Ber((1 : ℝ), 0, p i) P := fun i ↦
    (hasLaw_natCast_bernoulliMeasure (p i)).comp (hX i)
  have hY_mean : ∀ i : ι, P[Y i] = (p i : ℝ) := fun i ↦
    integral_of_hasLaw_bernoulliMeasure (hY_law i)
  have hY_Icc : ∀ i : ι, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1 := by
    intro i
    have hmem : ∀ᵐ x ∂Ber((1 : ℝ), 0, p i), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hle : ({x : ℝ | x ∉ Icc (0 : ℝ) 1} : Set ℝ) ⊆ ({0, 1} : Set ℝ)ᶜ := by
        intro x hx h01
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx h01
        rcases h01 with rfl | rfl <;> norm_num at hx
      have hs : MeasurableSet ({0, 1} : Set ℝ) :=
        (measurableSet_singleton (1 : ℝ)).insert 0
      have h01 : Ber((1 : ℝ), 0, p i) ({0, 1} : Set ℝ)ᶜ = 0 := by
        rw [measure_compl hs (measure_ne_top _ _)]
        have huniv : Ber((1 : ℝ), 0, p i) ({0, 1} : Set ℝ) = 1 :=
          bernoulliMeasure_apply_of_mem_of_mem (p i) hs (by simp) (by simp)
        rw [huniv, measure_univ, tsub_self]
      exact measure_mono_null hle h01
    exact (hY_law i).ae_iff measurableSet_Icc.mem |>.mpr hmem
  have hsubG : ∀ i ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (Z i) ((1 / 2 : ℝ≥0) ^ 2) P :=
    fun i _ ↦ by
      have hsg := hasSubgaussianMGF_of_mem_Icc (hY_law i).aemeasurable (hY_Icc i)
      rw [sub_zero, nnNorm_one] at hsg
      exact hsg
  have hindep_Z : iIndepFun Z P := by
    have h1 : iIndepFun Y P := by
      simpa [Y, Function.comp_def] using
        hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
    simpa [Z, Function.comp_def] using
      h1.comp (fun i x ↦ x - P[Y i]) (fun i ↦ measurable_id.sub_const _)
  let ε : ℝ := (n : ℝ) * Real.sqrt (-Real.log α / (2 * n))
  have hε0 : 0 ≤ ε := mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_Z hsubG hε0
  have hsum_c :
      ((∑ _ ∈ (Finset.univ : Finset ι), ((1 / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ) = (n : ℝ) / 4 := by
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hneg_log_nonneg : 0 ≤ -Real.log α := neg_nonneg.mpr (Real.log_nonpos hα0.le hα1)
  have hexp_eq :
      Real.exp (-ε ^ 2 / (2 * ((∑ _ ∈ (Finset.univ : Finset ι), ((1 / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ))) =
        α := by
    rw [hsum_c]
    have hε_sq : ε ^ 2 = (n : ℝ) ^ 2 * (-Real.log α / (2 * n)) := by
      dsimp [ε]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hneg_log_nonneg (by positivity))]
    rw [hε_sq]
    have harg : -((n : ℝ) ^ 2 * (-Real.log α / (2 * n))) / (2 * ((n : ℝ) / 4)) = Real.log α := by
      field_simp [hn_pos.ne']
      ring
    rw [harg, Real.exp_log hα0]
  rw [hexp_eq] at hhoeff
  have hset_eq : {ω | (∑ i, (p i : ℝ)) / n < qHatH α (∑ i, X i ω) n} ⊆
      {ω | ε ≤ ∑ i ∈ (Finset.univ : Finset ι), Z i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, qHatH_def] at hω ⊢
    have hZ_sum : ∑ i : ι, Z i ω = (∑ i, (X i ω : ℝ)) - ∑ i, (p i : ℝ) := by
      simp only [Z, Y, Finset.sum_sub_distrib, hY_mean]
    rw [hZ_sum]
    have hlt_sub : Real.sqrt (-Real.log α / (2 * n)) <
        ((∑ i, (X i ω : ℝ)) - ∑ i, (p i : ℝ)) / n := by
      rw [Nat.cast_sum] at hω
      rw [sub_div]
      linarith
    have hmul_lt := (lt_div_iff₀' hn_pos).mp hlt_sub
    dsimp [ε]
    linarith
  have hupper : P.real {ω | (∑ i, (p i : ℝ)) / n < qHatH α (∑ i, X i ω) n} ≤ α :=
    (measureReal_mono hset_eq).trans hhoeff
  have huniv_eq : (Set.univ : Set Ω) =
      {ω | qHatH α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} ∪
        {ω | (∑ i, (p i : ℝ)) / n < qHatH α (∑ i, X i ω) n} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    exact le_or_gt _ _
  have huniv_le : (1 : ℝ) ≤
      P.real {ω | qHatH α (∑ i, X i ω) n ≤ (∑ i, (p i : ℝ)) / n} +
        P.real {ω | (∑ i, (p i : ℝ)) / n < qHatH α (∑ i, X i ω) n} := by
    have h1 : (1 : ℝ) = P.real Set.univ := probReal_univ.symm
    rw [h1, huniv_eq]
    exact measureReal_union_le _ _
  linarith

/-- **Hoeffding's 1963 confidence interval (`\label{eq:Hoeffding}`)** in Poisson–binomial measure
form: `1 - \alpha ≤ P(\hat q^H_\alpha(n\bar T, n) ≤ \bar q)` for `0 < \alpha ≤ 1` (`1 ≤ |ι|`). -/
theorem qHatH_le_mean_poissonBinomial {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ (poissonBinomialMeasure p).real
      {k : ℕ | qHatH α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
  let μ : ι → Measure ℕ := fun i ↦ Ber((1 : ℕ), 0, p i)
  let P : Measure (ι → ℕ) := Measure.pi μ
  let X : ι → (ι → ℕ) → ℕ := fun i ω ↦ ω i
  have hindep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hX : ∀ i : ι, HasLaw (X i) (μ i) P := fun i ↦ (measurePreserving_eval μ i).hasLaw
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hv := iIndepFun.qHatH_le_mean_prob hindep hX hι hα0 hα1
  have hmeas_eq : P.real {ω | qHatH α (∑ i, X i ω) (Fintype.card ι) ≤
        (∑ i, (p i : ℝ)) / Fintype.card ι} =
      (poissonBinomialMeasure p).real
        {k : ℕ | qHatH α k (Fintype.card ι) ≤ (∑ i, (p i : ℝ)) / Fintype.card ι} := by
    rw [← hlaw.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rwa [← hmeas_eq]

end Papers.arxiv_2212_12558
