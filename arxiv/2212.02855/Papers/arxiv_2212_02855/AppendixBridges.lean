module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Concentration.ConditionalChernoff
public import PaperLib.Probability.Martingale.VanRyzin
public import Papers.arxiv_2212_02855.Algorithm

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Azuma

/-!
# Appendix Probabilistic Inequalities and Moment Helpers

This module formalizes the auxiliary concentration inequalities and online-learning regret bounds
of Zhang and Cheung (`arXiv:2212.02855v1`, Appendix A and Appendix C.6), together with the
fourth-moment and Paley–Zygmund helpers needed for the empirical LP and phase analyses:

- **Azuma–Hoeffding & oscillation Hoeffding**: `azuma_hoeffding_avg_abs_prob`,
  `hasSubgaussianMGF_sum_range_of_condMGF`, `oscillation_condHoeffding_ge_le`,
  `oscillation_condHoeffding_le_neg_le`, `oscillation_condHoeffding_indep_ge_le`, and
  `oscillation_condHoeffding_indep_le_neg_le`.
- **Multiplicative Chernoff & Anytime MWU**: `prop_multi_Chernoff_upper`,
  `prop_multi_Chernoff_lower`, `prop_MWU_of_mem_Icc`, `prop_MWU`, `lem_multi_AZ_upper`,
  `lem_multi_AZ_lower`, and `lem_multi_AZ_lower_inter`.
- **Fourth-moment & Paley–Zygmund helpers**: `three_sq_le_two_abs_add_pow_four`,
  `paley_zygmund_second_moment_prob`, `integral_sum_sq_eq_of_iIndepFun`, and
  `integral_sum_pow_four_le_of_iIndepFun`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Appendix A (`lines 760–788`).
  - Section 4.2 & Appendix C.6 (`lines 627–641`, `1100–1211`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

/-! ### Azuma–Hoeffding and Oscillation Conditional Hoeffding Inequalities -/

section HoeffdingAndOscillation

/-- **Proposition `prop:hoeffding` (`iMWU_v7.tex`, lines 760–765)**:
Two-sided Azuma–Hoeffding inequality for the average `(1 / N) ∑_{n < N} X_n` of a bounded
martingale difference sequence over `N ≥ 1` rounds. -/
theorem azuma_hoeffding_avg_abs_prob {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (N : ℕ) (hN : 1 ≤ N) (h_adap : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (X t))
    (h_bdd : ∀ t < N, ∀ᵐ ω ∂P, |X t ω| ≤ B)
    (h_mart : ∀ t < N, P[X t | ℱ t] =ᵐ[P] 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) <
        |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)|} ≤ δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let D : ℕ → Ω → ℝ := fun t ω ↦ if t < N then X t ω else 0
  have hD_adap : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ↦ by
    by_cases ht : t < N
    · simpa [D, ht] using h_adap t ht
    · simpa [D, ht] using
        (stronglyMeasurable_const : StronglyMeasurable[ℱ (t + 1)] (fun _ ↦ (0 : ℝ)))
  have hD_bdd : ∀ t, ∀ᵐ ω ∂P, |D t ω| ≤ B := fun t ↦ by
    by_cases ht : t < N
    · simpa [D, ht] using h_bdd t ht
    · exact ae_of_all _ fun _ ↦ by simpa [D, ht] using hB
  have hD_mart : ∀ t, P[D t | ℱ t] =ᵐ[P] 0 := fun t ↦ by
    by_cases ht : t < N
    · have hEq : D t = X t := funext fun ω ↦ by simp [D, ht]
      rw [hEq]; exact h_mart t ht
    · have hEq : D t = 0 := funext fun ω ↦ by simp [D, ht]
      rw [hEq, condExp_zero]
  have hsum : ∀ ω, ∑ t ∈ Finset.range N, D t ω = ∑ t ∈ Finset.range N, X t ω := fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ by simp [D, Finset.mem_range.mp ht]
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : ∀ᵐ ω ∂P, ∑ t ∈ Finset.range N, D t ω = 0 := by
      have hall := (ae_ball_iff (Finset.range N).countable_toSet).mpr fun t _ ↦ hD_bdd t
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun t ht ↦ by simpa using hω t ht
    have hnull : P {ω | (0 : ℝ) * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) <
        |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h0
      rw [hsum ω] at h0
      rw [h0, zero_div, abs_zero, zero_mul] at hω
      exact lt_irrefl 0 hω
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · set eps : ℝ := (N : ℝ) * (B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)))
    have hlog_pos : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have heps : 0 ≤ eps := by positivity
    have haz := azuma_hoeffding_abs_ge_le_of_const_bound hD_adap hB hD_bdd hD_mart N heps
    have hsub : {ω | B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) <
        |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)|} ⊆
        {ω | eps ≤ |∑ t ∈ Finset.range N, D t ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [← hsum ω, abs_div, abs_of_pos hNpos, lt_div_iff₀ hNpos] at hω
      exact le_of_lt (by simpa [eps, mul_comm, mul_left_comm, mul_assoc] using hω)
    have hexp_eq : -eps ^ 2 / (2 * (N : ℝ) * B ^ 2) = -Real.log (2 / δ) := by
      have hsq : Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) ^ 2 =
          2 * Real.log (2 / δ) / (N : ℝ) := Real.sq_sqrt (by positivity)
      dsimp only [eps]
      rw [mul_pow, mul_pow, hsq]
      field_simp [hNpos.ne', hBpos.ne']
    refine (measureReal_mono hsub).trans (haz.trans_eq ?_)
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
    field_simp

/-- High-probability (`1 - δ`) complement form of `azuma_hoeffding_avg_abs_prob`. -/
theorem azuma_hoeffding_avg_abs_prob_compl {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m₀} {X : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (N : ℕ) (hN : 1 ≤ N) (h_adap : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (X t))
    (h_bdd : ∀ t < N, ∀ᵐ ω ∂P, |X t ω| ≤ B)
    (h_mart : ∀ t < N, P[X t | ℱ t] =ᵐ[P] 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)| ≤
        B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ))} := by
  have hmeas : MeasurableSet {ω | |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)| ≤
      B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ))} := by
    have hsum_m : Measurable (fun ω ↦ ∑ t ∈ Finset.range N, X t ω) :=
      (Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        (h_adap t (Finset.mem_range.mp ht)).mono (ℱ.le _)).measurable
    exact (continuous_abs.measurable.comp (hsum_m.div_const (N : ℝ))) measurableSet_Iic
  have hc : {ω | |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)| ≤
      B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ))}ᶜ =
      {ω | B * Real.sqrt (2 * Real.log (2 / δ) / (N : ℝ)) <
        |(∑ t ∈ Finset.range N, X t ω) / (N : ℝ)|} := by ext ω; simp
  have hle := azuma_hoeffding_avg_abs_prob hB N hN h_adap h_bdd h_mart hδ0 hδ1
  rw [← hc, measureReal_compl hmeas, probReal_univ] at hle; linarith

/-- Sub-Gaussian MGF bound for a finite sum of martingale increments whose conditional MGF at
each step `t < n` is bounded by `exp ((c t : ℝ) * u ^ 2 / 2)`. -/
theorem hasSubgaussianMGF_sum_range_of_condMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    {c : ℕ → ℝ≥0} (n : ℕ) (h_adap : ∀ t < n, StronglyMeasurable[ℱ (t + 1)] (D t))
    (h_bdd : ∀ t < n, ∃ M : ℝ, ∀ᵐ ω ∂μ, |D t ω| ≤ M)
    (h_mgf : ∀ t < n, ∀ u : ℝ,
      μ[fun ω ↦ Real.exp (u * D t ω) | ℱ t] ≤ᵐ[μ] fun _ ↦ Real.exp ((c t : ℝ) * u ^ 2 / 2)) :
    HasSubgaussianMGF (fun ω ↦ ∑ t ∈ Finset.range n, D t ω) (∑ t ∈ Finset.range n, c t) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS := ih (fun t ht ↦ h_adap t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ h_bdd t (Nat.lt_succ_of_lt ht))
      (fun t ht u ↦ h_mgf t (Nat.lt_succ_of_lt ht) u)
    set S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range n, D t ω
    have hSm : StronglyMeasurable[ℱ n] S :=
      Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        (h_adap t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))).mono
          (ℱ.mono (Finset.mem_range.mp ht))
    obtain ⟨M, hM⟩ := h_bdd n (Nat.lt_succ_self n)
    have hM0 : 0 ≤ M := by
      have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
      obtain ⟨ω, hω⟩ := hM.exists; exact (abs_nonneg _).trans hω
    have hD_meas : AEStronglyMeasurable (D n) μ :=
      ((h_adap n (Nat.lt_succ_self n)).mono (ℱ.le _)).aestronglyMeasurable
    have hWint : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * D n ω)) μ := fun u ↦ by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable (hD_meas.const_mul u))
        (Real.exp (|u| * M)) ?_
      filter_upwards [hM] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg u))
    have hZW : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * S ω) * Real.exp (u * D n ω)) μ :=
      fun u ↦ by
        refine (hS.integrable_exp_mul u).mul_bdd (c := Real.exp (|u| * M))
          (Real.continuous_exp.comp_aestronglyMeasurable (hD_meas.const_mul u))
          (hM.mono fun ω hω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg u))
    have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.range (n + 1), D t ω) = fun ω ↦ S ω + D n ω := by
      ext ω; rw [Finset.sum_range_succ]
    rw [hsum_eq, Finset.sum_range_succ]
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · simpa only [mul_add, Real.exp_add] using hZW u
    · rw [mgf]; simp_rw [mul_add, Real.exp_add]
      have hZ_sm : AEStronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (u * S ω)) μ :=
        Real.continuous_exp.comp_aestronglyMeasurable (hSm.aestronglyMeasurable.const_mul u)
      calc
        ∫ ω, Real.exp (u * S ω) * Real.exp (u * D n ω) ∂μ
          ≤ Real.exp ((c n : ℝ) * u ^ 2 / 2) * ∫ ω, Real.exp (u * S ω) ∂μ :=
            TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le n) hZ_sm
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hS.integrable_exp_mul u)
              (hWint u) (hZW u) (h_mgf n (Nat.lt_succ_self n) u)
        _ ≤ Real.exp ((c n : ℝ) * u ^ 2 / 2) *
              Real.exp (((∑ t ∈ Finset.range n, c t : ℝ≥0) : ℝ) * u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (hS.mgf_le u) (Real.exp_pos _).le
        _ = Real.exp (((∑ t ∈ Finset.range n, c t + c n : ℝ≥0) : ℝ) * u ^ 2 / 2) := by
            rw [← Real.exp_add]; push_cast; ring_nf

/-- Conditional Hoeffding upper-tail bound under step-wise oscillation `≤ C` (variance proxy
`(C / 2) ^ 2` per step). -/
theorem oscillation_condHoeffding_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (N : ℕ) (h_adap : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (D t))
    (h_bdd : ∀ t < N, ∃ M : ℝ, ∀ᵐ ω ∂μ, |D t ω| ≤ M)
    (h_mgf : ∀ t < N, ∀ u : ℝ,
      μ[fun ω ↦ Real.exp (u * D t ω) | ℱ t] ≤ᵐ[μ] fun _ ↦ Real.exp ((C / 2) ^ 2 * u ^ 2 / 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range N, D t ω} ≤
      Real.exp (-ε ^ 2 / (2 * (N : ℝ) * (C / 2) ^ 2)) := by
  let c₀ : ℝ≥0 := ⟨(C / 2) ^ 2, sq_nonneg _⟩
  have hsub := hasSubgaussianMGF_sum_range_of_condMGF N h_adap h_bdd (c := fun _ ↦ c₀) h_mgf
  have htail := hsub.measure_ge_le hε
  have hc₀ : ((∑ _t ∈ Finset.range N, c₀ : ℝ≥0) : ℝ) = (N : ℝ) * (C / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  rw [hc₀, ← mul_assoc] at htail
  exact htail

/-- Conditional Hoeffding lower-tail bound under step-wise oscillation `≤ C`. -/
theorem oscillation_condHoeffding_le_neg_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (N : ℕ) (h_adap : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (D t))
    (h_bdd : ∀ t < N, ∃ M : ℝ, ∀ᵐ ω ∂μ, |D t ω| ≤ M)
    (h_mgf : ∀ t < N, ∀ u : ℝ,
      μ[fun ω ↦ Real.exp (u * D t ω) | ℱ t] ≤ᵐ[μ] fun _ ↦ Real.exp ((C / 2) ^ 2 * u ^ 2 / 2))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∑ t ∈ Finset.range N, D t ω ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * (N : ℝ) * (C / 2) ^ 2)) := by
  have hsub := oscillation_condHoeffding_ge_le hC N (D := fun t ω ↦ -D t ω)
    (fun t ht ↦ (h_adap t ht).neg) (fun t ht ↦ by obtain ⟨M, hM⟩ := h_bdd t ht; exact ⟨M, by
      filter_upwards [hM] with ω hω; simpa only [abs_neg] using hω⟩)
    (fun t ht u ↦ by
      have hmgf' := h_mgf t ht (-u)
      have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
      rw [hsq] at hmgf'
      simpa only [mul_neg, neg_mul] using hmgf') hε
  refine le_of_eq_of_le ?_ hsub
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, le_neg]

/-- Quantile oscillation conditional Hoeffding bound for martingale differences
`f t (X t ω, Y t ω) - ∫ y, f t (X t ω, y) ∂(P.map (Y t))` where `X t` is `ℱ t`-measurable,
`Y t` is `ℱ (t + 1)`-measurable and independent of `ℱ t`, and `f t (x, ·)` has oscillation
`≤ C`. Handles `C = 0` cleanly. -/
theorem oscillation_condHoeffding_indep_ge_le {Ω β : Type*} {α : ℕ → Type*}
    {mΩ : MeasurableSpace Ω} [mβ : MeasurableSpace β] [∀ t, MeasurableSpace (α t)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ∀ t, Ω → α t} {Y : ℕ → Ω → β} {f : ∀ t, α t × β → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (N : ℕ) (hX : ∀ t < N, Measurable[ℱ t] (X t)) (hY : ∀ t < N, Measurable[ℱ (t + 1)] (Y t))
    (hIndep : ∀ t < N, Indep (mβ.comap (Y t)) (ℱ t) P)
    (hf_meas : ∀ t < N, StronglyMeasurable (f t))
    (hf_bdd : ∀ t < N, ∃ B : ℝ, ∀ x y, |f t (x, y)| ≤ B)
    (hf_osc : ∀ t < N, ∀ x y₁ y₂, |f t (x, y₁) - f t (x, y₂)| ≤ C)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let D : ℕ → Ω → ℝ := fun t ω ↦
      f t (X t ω, Y t ω) - ∫ y, f t (X t ω, y) ∂(P.map (Y t))
    P.real {ω | (N : ℝ) * (C * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ)))) <
        ∑ t ∈ Finset.range N, D t ω} ≤ δ := by
  intro D
  have hD_adap : ∀ t < N, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ht ↦ by
    have hX1 : Measurable[ℱ (t + 1)] (X t) := (hX t ht).mono (ℱ.mono (Nat.le_succ t)) le_rfl
    have h1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ f t (X t ω, Y t ω)) :=
      (hf_meas t ht).comp_measurable (hX1.prodMk (hY t ht))
    have h2 : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ ∫ y, f t (X t ω, y) ∂(P.map (Y t))) :=
      ((hf_meas t ht).integral_prod_right').comp_measurable hX1
    exact h1.sub h2
  have hD_bdd : ∀ t < N, ∀ ω, |D t ω| ≤ C := fun t ht ω ↦ by
    have hYt : Measurable (Y t) := (hY t ht).mono (ℱ.le _) le_rfl
    have hprob : IsProbabilityMeasure (P.map (Y t)) :=
      (Measure.isProbabilityMeasure_map_iff hYt.aemeasurable).mpr inferInstance
    obtain ⟨B, hB⟩ := hf_bdd t ht
    have hint : Integrable (fun y ↦ f t (X t ω, y)) (P.map (Y t)) :=
      Integrable.of_bound ((hf_meas t ht).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB (X t ω) y)
    have hsub : D t ω = ∫ y, (f t (X t ω, Y t ω) - f t (X t ω, y)) ∂(P.map (Y t)) := by
      rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
    rw [hsub]
    calc
      |∫ y, (f t (X t ω, Y t ω) - f t (X t ω, y)) ∂(P.map (Y t))|
        ≤ ∫ y, |f t (X t ω, Y t ω) - f t (X t ω, y)| ∂(P.map (Y t)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, C ∂(P.map (Y t)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const C) (ae_of_all _ fun y ↦ hf_osc t ht (X t ω) (Y t ω) y)
      _ = C := by simp
  rcases hC.eq_or_lt with rfl | hCpos
  · have hnull : P {ω | (N : ℝ) * ((0 : ℝ) * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ)))) <
        ∑ t ∈ Finset.range N, D t ω} = 0 := by
      have h0 : ∀ ω, ∑ t ∈ Finset.range N, D t ω = 0 := fun ω ↦
        Finset.sum_eq_zero fun t ht ↦ abs_nonpos_iff.mp (hD_bdd t (Finset.mem_range.mp ht) ω)
      have he : {ω | (N : ℝ) * ((0 : ℝ) * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ)))) <
          ∑ t ∈ Finset.range N, D t ω} = ∅ := by
        ext ω; simp [h0 ω]
      rw [he, measure_empty]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have he : {ω | ((0 : ℕ) : ℝ) * (C * Real.sqrt (Real.log (1 / δ) / (2 * ((0 : ℕ) : ℝ)))) <
          ∑ t ∈ Finset.range 0, D t ω} = ∅ := by ext ω; simp
      rw [he, measureReal_empty]; exact hδ0.le
    · have hmgf : ∀ t < N, ∀ u : ℝ,
          P[fun ω ↦ Real.exp (u * D t ω) | ℱ t] ≤ᵐ[P]
            fun _ ↦ Real.exp ((C / 2) ^ 2 * u ^ 2 / 2) := fun t ht u ↦ by
        have hYt : Measurable (Y t) := (hY t ht).mono (ℱ.le _) le_rfl
        have hprob : IsProbabilityMeasure (P.map (Y t)) :=
          (Measure.isProbabilityMeasure_map_iff hYt.aemeasurable).mpr inferInstance
        let g : α t × β → ℝ := fun p ↦
          Real.exp (u * (f t p - ∫ y, f t (p.1, y) ∂(P.map (Y t))))
        have hg_sm : StronglyMeasurable g :=
          Real.continuous_exp.comp_stronglyMeasurable
            (((hf_meas t ht).sub (((hf_meas t ht).integral_prod_right').comp_measurable
              measurable_fst)).const_mul u)
        have hg_int : Integrable (fun ω ↦ g (X t ω, Y t ω)) P :=
          Integrable.of_bound (hg_sm.comp_measurable
            (((hX t ht).mono (ℱ.le _) le_rfl).prodMk hYt)).aestronglyMeasurable
            (Real.exp (|u| * C)) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
              exact (le_abs_self _).trans (by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD_bdd t ht ω) (abs_nonneg _)))
        have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
          (ℱ.le t) (hX t ht) hYt (hIndep t ht) hg_sm hg_int
        refine hce.le.trans (ae_of_all _ fun ω ↦ ?_)
        have hXm : AEMeasurable (fun y ↦ f t (X t ω, y)) (P.map (Y t)) :=
          ((hf_meas t ht).comp_measurable (measurable_const.prodMk measurable_id)).aemeasurable
        exact MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
          (P.map (Y t)) hXm (hf_osc t ht (X t ω)) u
      set eps : ℝ := (N : ℝ) * (C * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ))))
      have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
      have heps : 0 ≤ eps := by positivity
      have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      have hexp : -eps ^ 2 / (2 * (N : ℝ) * (C / 2) ^ 2) = -Real.log (1 / δ) := by
        have hsq : Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ))) ^ 2 =
            Real.log (1 / δ) / (2 * (N : ℝ)) := Real.sq_sqrt (by positivity)
        dsimp only [eps]
        rw [mul_pow, mul_pow, hsq]
        field_simp [hNreal.ne', hCpos.ne']
      have hbound := oscillation_condHoeffding_ge_le hC N hD_adap
        (fun t ht ↦ ⟨C, ae_of_all _ (hD_bdd t ht)⟩) hmgf heps
      refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
        (hbound.trans_eq ?_)
      rw [hexp, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]

/-- Lower-tail quantile version of `oscillation_condHoeffding_indep_ge_le`. -/
theorem oscillation_condHoeffding_indep_le_neg_le {Ω β : Type*} {α : ℕ → Type*}
    {mΩ : MeasurableSpace Ω} [mβ : MeasurableSpace β] [∀ t, MeasurableSpace (α t)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ∀ t, Ω → α t} {Y : ℕ → Ω → β} {f : ∀ t, α t × β → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (N : ℕ) (hX : ∀ t < N, Measurable[ℱ t] (X t)) (hY : ∀ t < N, Measurable[ℱ (t + 1)] (Y t))
    (hIndep : ∀ t < N, Indep (mβ.comap (Y t)) (ℱ t) P)
    (hf_meas : ∀ t < N, StronglyMeasurable (f t))
    (hf_bdd : ∀ t < N, ∃ B : ℝ, ∀ x y, |f t (x, y)| ≤ B)
    (hf_osc : ∀ t < N, ∀ x y₁ y₂, |f t (x, y₁) - f t (x, y₂)| ≤ C)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let D : ℕ → Ω → ℝ := fun t ω ↦
      f t (X t ω, Y t ω) - ∫ y, f t (X t ω, y) ∂(P.map (Y t))
    P.real {ω | ∑ t ∈ Finset.range N, D t ω <
        -((N : ℝ) * (C * Real.sqrt (Real.log (1 / δ) / (2 * (N : ℝ)))))} ≤ δ := by
  intro D
  have h := oscillation_condHoeffding_indep_ge_le hC N hX hY hIndep (f := fun t p ↦ -f t p)
    (fun t ht ↦ (hf_meas t ht).neg) (fun t ht ↦ by obtain ⟨B, hB⟩ := hf_bdd t ht; exact ⟨B,
      fun x y ↦ by simpa only [abs_neg] using hB x y⟩)
    (fun t ht x y₁ y₂ ↦ by
      simpa only [neg_sub_neg, abs_sub_comm] using hf_osc t ht x y₂ y₁) hδ0 hδ1
  refine le_of_eq_of_le ?_ h
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, D, integral_neg, sub_neg_eq_add]
  have hsum : ∑ t ∈ Finset.range N, (-f t (X t ω, Y t ω) + ∫ y, f t (X t ω, y) ∂P.map (Y t)) =
      -(∑ t ∈ Finset.range N, (f t (X t ω, Y t ω) - ∫ y, f t (X t ω, y) ∂P.map (Y t))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsum, lt_neg]

end HoeffdingAndOscillation

/-! ### Multiplicative Chernoff, Anytime MWU, and Conditional Chernoff Wrappers -/

section MultiplicativeChernoffAndMWU

/-- **Proposition `prop:multi_Chernoff` upper tail (`iMWU_v7.tex`, lines 767–773)**, supporting
all `B ≥ 0` and `0 < δ ≤ 1`. -/
theorem prop_multi_Chernoff_upper {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 ≤ B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (∑ i ∈ s, P[X i]) +
        2 * Real.sqrt (B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) < ∑ i ∈ s, X i ω} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun i hi ↦ le_antisymm (hω i hi).2 (hω i hi).1
    have hmean : ∑ i ∈ s, P[X i] = 0 := Finset.sum_eq_zero fun i hi ↦
      integral_eq_zero_of_ae ((h_mem i hi).mono fun _ h ↦ le_antisymm h.2 h.1)
    have hnull : P {ω | (∑ i ∈ s, P[X i]) + 2 * Real.sqrt (0 * (∑ i ∈ s, P[X i]) *
        Real.log (1 / δ)) + 2 * 0 * Real.log (1 / δ) < ∑ i ∈ s, X i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq, hmean] at hω ⊢
      intro h0; rw [h0] at hω; norm_num at hω
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · exact h_indep.measureReal_sum_gt_add_sqrt_add_le hX hBpos h_mem hδ0 hδ1

/-- **Proposition `prop:multi_Chernoff` lower tail (`iMWU_v7.tex`, lines 767–773)**, supporting
all `B ≥ 0` and `0 < δ ≤ 1`. -/
theorem prop_multi_Chernoff_lower {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) {B : ℝ} (hB : 0 ≤ B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∑ i ∈ s, X i ω < (∑ i ∈ s, P[X i]) -
        Real.sqrt (2 * B * (∑ i ∈ s, P[X i]) * Real.log (1 / δ))} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun i hi ↦ le_antisymm (hω i hi).2 (hω i hi).1
    have hmean : ∑ i ∈ s, P[X i] = 0 := Finset.sum_eq_zero fun i hi ↦
      integral_eq_zero_of_ae ((h_mem i hi).mono fun _ h ↦ le_antisymm h.2 h.1)
    have hnull : P {ω | ∑ i ∈ s, X i ω < (∑ i ∈ s, P[X i]) -
        Real.sqrt (2 * 0 * (∑ i ∈ s, P[X i]) * Real.log (1 / δ))} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq, hmean] at hω ⊢
      intro h0; rw [h0] at hω; norm_num at hω
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · exact h_indep.measureReal_sum_lt_sub_sqrt_le hX hBpos h_mem hδ0 hδ1

/-- **Proposition `prop:MWU` (`iMWU_v7.tex`, lines 778–788)** generalized to arbitrary bounded
loss intervals `[a, b]` of width `b - a ≤ W`. -/
theorem prop_MWU_of_mem_Icc {E : Type*} [Fintype E] [Nonempty E] {τ : ℕ} (hτ : 1 ≤ τ)
    {a b W B : ℝ} (hab : a ≤ b) (hW : b - a ≤ W) (hB : 0 < B)
    {ℓ : ℕ → E → ℝ} (hℓ : ∀ s < τ, ∀ e, ℓ s e ∈ Set.Icc a b) (e : E) :
    let p := scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)
    (∑ s ∈ Finset.range τ, ∑ e' : E, (p s e').toReal * ℓ s e') / (τ : ℝ) -
        (B + W ^ 2 / (4 * B)) * Real.sqrt (Real.log (Fintype.card E) / (τ : ℝ)) ≤
      (∑ s ∈ Finset.range τ, ℓ s e) / (τ : ℝ) := by
  intro p
  by_cases hE : 2 ≤ Fintype.card E
  · have hreg := externalRegret_le_iff.mp
      (externalRegret_scheduledHedgeForecaster_anytimeHedgeRate_le_of_mem_Icc hτ hE hab hW hB hℓ) e
    have hτpos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
    have hL : 0 ≤ Real.log (Fintype.card E) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card E))
    have hdiv : (cumLearnerLoss ℓ p τ - cumExpertLoss ℓ τ e) / (τ : ℝ) ≤
        (B + W ^ 2 / (4 * B)) * Real.sqrt ((τ : ℝ) * Real.log (Fintype.card E)) / (τ : ℝ) :=
      div_le_div_of_nonneg_right hreg hτpos.le
    have hsqrt : Real.sqrt ((τ : ℝ) * Real.log (Fintype.card E)) / (τ : ℝ) =
        Real.sqrt (Real.log (Fintype.card E) / (τ : ℝ)) := by
      rw [Real.sqrt_mul hτpos.le, Real.sqrt_div hL]
      have hsq : Real.sqrt (τ : ℝ) * Real.sqrt (τ : ℝ) = (τ : ℝ) := Real.mul_self_sqrt hτpos.le
      have hne : Real.sqrt (τ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hτpos).ne'
      calc
        Real.sqrt (τ : ℝ) * Real.sqrt (Real.log (Fintype.card E)) / (τ : ℝ)
          = Real.sqrt (τ : ℝ) * Real.sqrt (Real.log (Fintype.card E)) /
              (Real.sqrt (τ : ℝ) * Real.sqrt (τ : ℝ)) := by rw [hsq]
        _ = Real.sqrt (Real.log (Fintype.card E)) / Real.sqrt (τ : ℝ) := by field_simp [hne]
    rw [sub_div, mul_div_assoc, hsqrt, cumLearnerLoss_def, cumExpertLoss_def] at hdiv
    linarith
  · have hcard1 : Fintype.card E = 1 := by have := Fintype.card_pos (α := E); omega
    have hsub : Subsingleton E := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hstep : ∀ s : ℕ, ∑ e' : E, (p s e').toReal * ℓ s e' = ℓ s e := fun s ↦ by
      rw [Finset.sum_eq_single e (fun e' _ hne ↦ absurd (Subsingleton.elim e' e) hne)
        (fun hm ↦ (hm (Finset.mem_univ e)).elim)]
      have hp1 : (p s e).toReal = 1 := by
        have hsum : ∑ e' : E, (p s e').toReal = 1 := by
          have h1 : ∑ e' : E, p s e' = 1 := (tsum_fintype _).symm.trans (p s).tsum_coe
          rw [← ENNReal.toReal_sum fun e' _ ↦ (p s).apply_ne_top e', h1, ENNReal.toReal_one]
        rwa [Finset.sum_eq_single e (fun e' _ hne ↦ absurd (Subsingleton.elim e' e) hne)
          (fun hm ↦ (hm (Finset.mem_univ e)).elim)] at hsum
      rw [hp1, one_mul]
    simp_rw [hstep, hcard1, Nat.cast_one, Real.log_one, zero_div, Real.sqrt_zero, mul_zero,
      sub_zero]
    exact le_rfl

/-- **Proposition `prop:MWU` (`iMWU_v7.tex`, lines 778–788)**: symmetric `[-B, B]` version. -/
theorem prop_MWU {E : Type*} [Fintype E] [Nonempty E] {τ : ℕ} (hτ : 1 ≤ τ)
    {B : ℝ} (hB : 0 < B) {ℓ : ℕ → E → ℝ}
    (hℓ : ∀ s < τ, ∀ e, ℓ s e ∈ Set.Icc (-B) B) (e : E) :
    let p := scheduledHedgeForecaster (uniformPMF E) ℓ (anytimeHedgeRate (Fintype.card E) B)
    (∑ s ∈ Finset.range τ, ∑ e' : E, (p s e').toReal * ℓ s e') / (τ : ℝ) -
        2 * B * Real.sqrt (Real.log (Fintype.card E) / (τ : ℝ)) ≤
      (∑ s ∈ Finset.range τ, ℓ s e) / (τ : ℝ) := by
  intro p
  have h := prop_MWU_of_mem_Icc hτ (a := -B) (b := B) (W := 2 * B) (by linarith)
    (by linarith) hB hℓ e
  have hcoeff : B + (2 * B) ^ 2 / (4 * B) = 2 * B := by field_simp [hB.ne']; ring
  simpa only [hcoeff] using h

/-- **Lemma `lem:multi_AZ_full` upper tail (`iMWU_v7.tex`, lines 1100–1115)**. -/
theorem lem_multi_AZ_upper {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ}
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 ≤ B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_plus δ_plus δ : ℝ} (hμ : 0 ≤ μ_plus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_plus : P.real {ω | μ_plus < P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} ≤ δ_plus) :
    P.real {ω | μ_plus + 2 * Real.sqrt (B * μ_plus * Real.log (1 / δ)) +
        2 * B * Real.log (1 / δ) < ∑ i ∈ s, X i ω} ≤ δ + δ_plus := by
  rcases hB.eq_or_lt with rfl | hBpos
  · have hδnn : 0 ≤ δ_plus := measureReal_nonneg.trans hδ_plus
    have hzero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun i hi ↦ le_antisymm (hω i hi).2 (hω i hi).1
    have hnull : P {ω | μ_plus + 2 * Real.sqrt (0 * μ_plus * Real.log (1 / δ)) +
        2 * 0 * Real.log (1 / δ) < ∑ i ∈ s, X i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro h0; rw [h0] at hω; norm_num at hω; linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact add_nonneg hδ0.le hδnn
  · exact h_indep.measureReal_sum_gt_add_sqrt_add_le_add hX hBpos h_mem hμ hδ0 hδ1 hδ_plus

/-- **Lemma `lem:multi_AZ` / `lem:multi_AZ_full` lower tail (`iMWU_v7.tex`, lines 627–641,
1100–1115)**. -/
theorem lem_multi_AZ_lower {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hm' : m' ≤ mΩ} {X : ι → Ω → ℝ}
    (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι} (hX : ∀ i ∈ s, Measurable (X i))
    {B : ℝ} (hB : 0 ≤ B) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B)
    {μ_minus δ_minus δ : ℝ} (hμ : 0 ≤ μ_minus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_minus : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ≤ δ_minus) :
    P.real {ω | ∑ i ∈ s, X i ω < μ_minus - Real.sqrt (2 * B * μ_minus * Real.log (1 / δ))} ≤
      δ + δ_minus := by
  rcases hB.eq_or_lt with rfl | hBpos
  · have hδnn : 0 ≤ δ_minus := measureReal_nonneg.trans hδ_minus
    have hzero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun i hi ↦ le_antisymm (hω i hi).2 (hω i hi).1
    have hce0 : P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (condExp_congr_ae hzero).trans (EventuallyEq.of_eq (condExp_const hm' (0 : ℝ)))
    have hS : {ω | ∑ i ∈ s, X i ω < μ_minus - Real.sqrt (2 * 0 * μ_minus * Real.log (1 / δ))} ⊆
        {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} ∪
          {ω | ∑ i ∈ s, X i ω ≠ 0} ∪
          {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≠ 0} := by
      intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_cases h1 : ∑ i ∈ s, X i ω = 0
      · by_cases h2 : P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω = 0
        · left; left; rw [h1] at hω; rw [h2]; norm_num at hω; exact hω
        · right; exact h2
      · left; right; exact h1
    have hnull1 : P.real {ω | ∑ i ∈ s, X i ω ≠ 0} = 0 := by
      rw [measureReal_def, ae_iff.1 hzero, ENNReal.toReal_zero]
    have hnull2 : P.real {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≠ 0} = 0 := by
      have h0 : P {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≠ 0} = 0 := ae_iff.1 hce0
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    refine (measureReal_mono hS).trans ((measureReal_union_le _ _).trans ?_)
    have h12 := measureReal_union_le (μ := P)
      {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω < μ_minus} {ω | ∑ i ∈ s, X i ω ≠ 0}
    linarith [hδ0]
  · exact h_indep.measureReal_sum_lt_sub_sqrt_le_add hX hBpos h_mem hμ hδ0 hδ1 hδ_minus

/-- Fixed `m'`-measurable intersection form of the conditional multiplicative Chernoff lower-tail
bound, allowing a single good event `A` to be union-bounded across multiple `(i, ℓ)` instances. -/
theorem lem_multi_AZ_lower_inter {Ω ι : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {hm' : m' ≤ mΩ}
    {X : ι → Ω → ℝ} (h_indep : iCondIndepFun m' hm' X P) {s : Finset ι}
    (hX : ∀ i ∈ s, Measurable (X i)) {B : ℝ} (hB : 0 ≤ B)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc 0 B) {A : Set Ω} (hA : MeasurableSet[m'] A)
    {μ_minus δ : ℝ} (hμ : 0 ≤ μ_minus) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (h_cond : ∀ᵐ ω ∂(P.restrict A), μ_minus ≤ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω) :
    P.real (A ∩ {ω | ∑ i ∈ s, X i ω <
        μ_minus - Real.sqrt (2 * B * μ_minus * Real.log (1 / δ))}) ≤ δ := by
  have hS_nn : ∀ᵐ ω ∂P, 0 ≤ ∑ i ∈ s, X i ω := by
    have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
    exact hall.mono fun ω hω ↦ Finset.sum_nonneg fun i hi ↦ (hω i hi).1
  rcases hB.eq_or_lt with rfl | hBpos
  · have hzero : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
      exact hall.mono fun ω hω ↦ Finset.sum_eq_zero fun i hi ↦ le_antisymm (hω i hi).2 (hω i hi).1
    have hce0 : P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (condExp_congr_ae hzero).trans (EventuallyEq.of_eq (condExp_const hm' (0 : ℝ)))
    have hnull : P (A ∩ {ω | ∑ i ∈ s, X i ω <
        μ_minus - Real.sqrt (2 * 0 * μ_minus * Real.log (1 / δ))}) = 0 := by
      by_cases hμ0 : μ_minus = 0
      · refine measure_mono_null (fun ω ⟨_, hω⟩ ↦ ?_) (ae_iff.1 hzero)
        simp only [Set.mem_ofPred_eq, hμ0] at hω ⊢
        intro h0; rw [h0] at hω; norm_num at hω
      · have hμpos : 0 < μ_minus := lt_of_le_of_ne hμ (Ne.symm hμ0)
        have hAE : P A = 0 := by
          have hsub : A ⊆ (A ∩ {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≠ 0}) ∪
              {ω | ω ∈ A ∧ ¬ μ_minus ≤ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} := by
            intro ω hωA
            by_cases hce : P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω = 0
            · right; exact ⟨hωA, by rw [hce]; linarith⟩
            · left; exact ⟨hωA, hce⟩
          have h1 : P (A ∩ {ω | P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω ≠ 0}) = 0 :=
            measure_mono_null Set.inter_subset_right (ae_iff.1 hce0)
          have h2 : P {ω | ω ∈ A ∧ ¬ μ_minus ≤ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω} = 0 := by
            rw [ae_restrict_iff' (hm' _ hA)] at h_cond
            exact measure_mono_null (fun ω hω ↦
              show ¬ (ω ∈ A → μ_minus ≤ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω) from
                fun h ↦ hω.2 (h hω.1)) (ae_iff.1 h_cond)
          exact measure_mono_null hsub (measure_union_null h1 h2)
        exact measure_mono_null Set.inter_subset_left hAE
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
  · rcases hμ.eq_or_lt with rfl | hμpos
    · have hnull : P (A ∩ {ω | ∑ i ∈ s, X i ω <
          0 - Real.sqrt (2 * B * 0 * Real.log (1 / δ))}) = 0 := by
        refine measure_mono_null (fun ω ⟨_, hω⟩ ↦ ?_) (ae_iff.1 hS_nn)
        simp only [Set.mem_ofPred_eq, mul_zero, zero_mul, Real.sqrt_zero, sub_zero] at hω ⊢
        exact not_le.mpr hω
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
    · rcases hδ1.eq_or_lt with rfl | hδlt
      · exact measureReal_le_one
      · set L : ℝ := Real.log (1 / δ)
        have hLpos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδlt)
        set eps : ℝ := Real.sqrt (2 * B * L / μ_minus)
        have heps_pos : 0 < eps := Real.sqrt_pos.mpr (by positivity)
        have hthr : μ_minus - Real.sqrt (2 * B * μ_minus * L) = (1 - eps) * μ_minus := by
          have hmul : eps * μ_minus = Real.sqrt (2 * B * μ_minus * L) := by
            calc
              eps * μ_minus = Real.sqrt (2 * B * L / μ_minus) * Real.sqrt (μ_minus ^ 2) := by
                rw [Real.sqrt_sq hμpos.le]
              _ = Real.sqrt (2 * B * L / μ_minus * μ_minus ^ 2) :=
                (Real.sqrt_mul (by positivity) _).symm
              _ = Real.sqrt (2 * B * μ_minus * L) := by congr 1; field_simp [hμpos.ne']
          linarith
        rcases le_or_gt 1 eps with heps1 | heps1
        · have hneg : (1 - eps) * μ_minus ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr heps1) hμpos.le
          have hnull : P (A ∩ {ω | ∑ i ∈ s, X i ω <
              μ_minus - Real.sqrt (2 * B * μ_minus * L)}) = 0 := by
            refine measure_mono_null (fun ω ⟨_, hω⟩ ↦ ?_) (ae_iff.1 hS_nn)
            simp only [Set.mem_ofPred_eq, hthr] at hω ⊢; linarith
          rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hδ0.le
        · set t : ℝ := Real.log (1 - eps)
          have h1e : 0 < 1 - eps := sub_pos.mpr heps1
          have ht_neg : t < 0 := Real.log_neg h1e (by linarith)
          have hexp_np : Real.exp t - 1 ≤ 0 := by
            rw [Real.exp_log h1e]; linarith
          have hS_meas : Measurable (fun ω ↦ ∑ i ∈ s, X i ω) := Finset.measurable_sum s hX
          have hX_div_int : ∀ i ∈ s, Integrable (fun ω ↦ X i ω / B) P := fun i hi ↦
            (Integrable.of_mem_Icc 0 B (hX i hi).aemeasurable (h_mem i hi)).div_const B
          have hsum_fn : (∑ i ∈ s, fun ω ↦ X i ω / B) = fun ω ↦ ∑ i ∈ s, X i ω / B := by
            ext ω; simp [Finset.sum_apply]
          have hsum_div : (fun ω ↦ ∑ i ∈ s, X i ω / B) = B⁻¹ • (fun ω ↦ ∑ i ∈ s, X i ω) := by
            ext ω; simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
            rw [← Finset.sum_mul, mul_comm]
          have hsum_ce : (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) =ᵐ[P]
              fun ω ↦ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω / B := by
            have h1 : (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) =ᵐ[P]
                P[fun ω ↦ ∑ i ∈ s, X i ω / B | m'] := by
              have h := (condExp_finsetSum hX_div_int m').symm
              rw [hsum_fn] at h
              filter_upwards [h] with ω hω
              simpa [Finset.sum_apply] using hω
            have h2 : P[fun ω ↦ ∑ i ∈ s, X i ω / B | m'] =ᵐ[P]
                fun ω ↦ P[fun ω' ↦ ∑ i ∈ s, X i ω' | m'] ω / B := by
              rw [hsum_div]
              filter_upwards [condExp_smul (m := m') (μ := P) B⁻¹ (fun ω ↦ ∑ i ∈ s, X i ω)]
                with ω hω
              simpa [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hω
            exact h1.trans h2
          have hmgf_raw := h_indep.setIntegral_exp_mul_sum_div_le s hX hBpos h_mem hA t
          have hsum_mem : ∀ᵐ ω ∂P, (∑ i ∈ s, X i ω) ∈ Set.Icc 0 (s.card * B) := by
            have hall := (ae_ball_iff s.countable_toSet).mpr h_mem
            exact hall.mono fun ω hω ↦ ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1,
              by simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) B fun i hi ↦ (hω i hi).2⟩
          have hint_lhs : Integrable (fun ω ↦ Real.exp (t * (∑ i ∈ s, X i ω / B))) P := by
            refine Integrable.of_bound
              ((Real.measurable_exp.comp ((Finset.measurable_sum s fun i hi ↦
                (hX i hi).div_const B).const_mul t)).aestronglyMeasurable)
              1 (hsum_mem.mono fun ω hω ↦ ?_)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, ← Finset.sum_div]
            exact mul_nonpos_of_nonpos_of_nonneg ht_neg.le (div_nonneg hω.1 hBpos.le)
          have hint_rhs : Integrable (fun ω ↦
              Real.exp ((Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω)) P := by
            have hce_meas : Measurable (fun ω ↦ ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) :=
              Finset.measurable_sum s fun i _ ↦
                ((stronglyMeasurable_condExp (m := m') (μ := P)
                  (f := fun ω' ↦ X i ω' / B)).mono hm').measurable
            have hbdd_i : ∀ i ∈ s, ∀ᵐ ω ∂P, |P[fun ω' ↦ X i ω' / B | m'] ω| ≤ 1 := fun i hi ↦
              ae_bdd_abs_condExp_of_ae_bdd_abs ((h_mem i hi).mono fun ω hω ↦ by
                rw [abs_of_nonneg (div_nonneg hω.1 hBpos.le)]
                exact (div_le_one hBpos).mpr hω.2)
            refine Integrable.of_bound
              (Real.measurable_exp.comp (hce_meas.const_mul _)).aestronglyMeasurable
              (Real.exp (|Real.exp t - 1| * (s.card : ℝ)))
              (((ae_ball_iff s.countable_toSet).mpr hbdd_i).mono fun ω hω ↦ ?_)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
            exact (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum hω).trans (by simp))) (abs_nonneg _))
          have hbound_ae : ∀ᵐ ω ∂P.restrict A,
              Real.exp ((Real.exp t - 1) * ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) ≤
                Real.exp ((Real.exp t - 1) * (μ_minus / B)) := by
            filter_upwards [ae_restrict_of_ae hsum_ce, h_cond] with ω hω_eq hω_cond
            rw [hω_eq, Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hω_cond hBpos.le) hexp_np
          have hmgf : ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤
              P.real A * Real.exp ((Real.exp t - 1) * (μ_minus / B)) := by
            calc
              ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P
                ≤ ∫ ω in A, Real.exp ((Real.exp t - 1) *
                    ∑ i ∈ s, P[fun ω' ↦ X i ω' / B | m'] ω) ∂P := hmgf_raw
              _ ≤ ∫ _ω in A, Real.exp ((Real.exp t - 1) * (μ_minus / B)) ∂P :=
                  setIntegral_mono_ae_restrict hint_rhs.integrableOn integrableOn_const hbound_ae
              _ = P.real A * Real.exp ((Real.exp t - 1) * (μ_minus / B)) := by
                  rw [setIntegral_const, smul_eq_mul]
          set E : Set Ω := A ∩ {ω | ∑ i ∈ s, X i ω < (1 - eps) * μ_minus}
          have hE_meas : MeasurableSet E := (hm' _ hA).inter (hS_meas measurableSet_Iio)
          have h1 : P.real E = ∫ _ω in E, (1 : ℝ) ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
          have h2 : ∫ _ω in E, (1 : ℝ) ∂P ≤
              ∫ ω in E, Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P := by
            refine setIntegral_mono_on integrableOn_const (hint_lhs.const_mul _).integrableOn
              hE_meas fun ω hω ↦ ?_
            calc
              (1 : ℝ) = Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                  Real.exp (t * ((1 - eps) * μ_minus / B)) := by
                rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
              _ ≤ Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                  Real.exp (t * (∑ i ∈ s, X i ω / B)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
                rw [← Finset.sum_div]
                exact mul_le_mul_of_nonpos_left
                  (div_le_div_of_nonneg_right hω.2.le hBpos.le) ht_neg.le
          have h3 : ∫ ω in E, Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P ≤
              Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                ∫ ω in A, Real.exp (t * (∑ i ∈ s, X i ω / B)) ∂P := by
            rw [← integral_const_mul]
            refine setIntegral_mono_set (hint_lhs.const_mul _).integrableOn
              (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (Eventually.of_forall Set.inter_subset_left)
          have hPE : P.real E ≤ Real.exp (-(μ_minus / B) * bennettRate (-eps)) := by
            have h4 : P.real E ≤ Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                (P.real A * Real.exp ((Real.exp t - 1) * (μ_minus / B))) :=
              h1 ▸ h2.trans (h3.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le))
            have h5 : Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                (P.real A * Real.exp ((Real.exp t - 1) * (μ_minus / B))) ≤
                Real.exp (-t * ((1 - eps) * μ_minus / B)) *
                  Real.exp ((Real.exp t - 1) * (μ_minus / B)) := by
              gcongr; exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one
            refine (h4.trans h5).trans_eq ?_
            rw [← Real.exp_add]; congr 1
            dsimp only [t]
            rw [Real.exp_log h1e, bennettRate_def (-eps), (sub_eq_add_neg 1 eps).symm]
            ring
          have hrate := sq_div_two_le_bennettRate_neg heps_pos.le heps1
          have hexp_eq : -(μ_minus / B) * (eps ^ 2 / 2) = -L := by
            have hsq : eps ^ 2 = 2 * B * L / μ_minus := Real.sq_sqrt (by positivity)
            rw [hsq]; field_simp [hBpos.ne', hμpos.ne']
          have hfin : Real.exp (-(μ_minus / B) * bennettRate (-eps)) ≤ δ := by
            have hneg : -(μ_minus / B) * bennettRate (-eps) ≤ -(μ_minus / B) * (eps ^ 2 / 2) := by
              have := mul_le_mul_of_nonneg_left hrate (div_nonneg hμpos.le hBpos.le)
              linarith
            calc
              Real.exp (-(μ_minus / B) * bennettRate (-eps))
                ≤ Real.exp (-(μ_minus / B) * (eps ^ 2 / 2)) := Real.exp_le_exp.mpr hneg
              _ = Real.exp (-L) := by rw [hexp_eq]
              _ = δ := by dsimp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
          simpa only [E, hthr] using hPE.trans hfin

end MultiplicativeChernoffAndMWU

/-! ### Fourth-Moment and Paley–Zygmund Concentration Helpers -/

section FourthMomentAndPaleyZygmund

/-- Deterministic quartic-to-absolute-value lower bound:
`3 * z ^ 2 ≤ 2 * s * |z| + z ^ 4 / s ^ 2` for every `s > 0` and `z : ℝ`. -/
theorem three_sq_le_two_abs_add_pow_four {s : ℝ} (hs : 0 < s) (z : ℝ) :
    3 * z ^ 2 ≤ 2 * s * |z| + z ^ 4 / s ^ 2 := by
  set x : ℝ := |z| / s
  have hx : 0 ≤ x := div_nonneg (abs_nonneg z) hs.le
  have hpoly : 0 ≤ (x - 1) ^ 2 * (x ^ 2 + 2 * x) := mul_nonneg (sq_nonneg _) (by positivity)
  have hexp : 3 * x ^ 2 ≤ 2 * x + x ^ 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hexp (sq_nonneg s)
  have hL : 3 * x ^ 2 * s ^ 2 = 3 * z ^ 2 := by
    dsimp only [x]; rw [div_pow]; field_simp [hs.ne']; rw [sq_abs]
  have hR : (2 * x + x ^ 4) * s ^ 2 = 2 * s * |z| + z ^ 4 / s ^ 2 := by
    have h4 : |z| ^ 4 = z ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    dsimp only [x]; rw [div_pow, h4]; field_simp [hs.ne']
  linarith

/-- Second-moment Paley–Zygmund lower tail probability bound for nonnegative `L²` variables:
`(∫ Y - θ) ^ 2 / ∫ Y ^ 2 ≤ P.real {ω | θ < Y ω}` whenever `0 ≤ θ ≤ ∫ Y` and `0 < ∫ Y ^ 2`. -/
theorem paley_zygmund_second_moment_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_int : Integrable Y P)
    (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P) (hY_nn : 0 ≤ᵐ[P] Y)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθY : θ ≤ ∫ ω, Y ω ∂P) (hY2_pos : 0 < ∫ ω, Y ω ^ 2 ∂P) :
    (∫ ω, Y ω ∂P - θ) ^ 2 / ∫ ω, Y ω ^ 2 ∂P ≤ P.real {ω | θ < Y ω} := by
  set S : Set Ω := {ω | θ < Y ω}
  have hS_null : NullMeasurableSet S P := hY_int.aemeasurable.nullMeasurable measurableSet_Ioi
  let g : Ω → ℝ := S.indicator (fun _ ↦ 1)
  have hg_aem : AEStronglyMeasurable g P := aestronglyMeasurable_const.indicator₀ hS_null
  have hg_int : Integrable g P := (integrable_const (1 : ℝ)).indicator₀ hS_null
  have hYg_int : Integrable (fun ω ↦ Y ω * g ω) P := by
    refine hY_int.mono (hY_int.aestronglyMeasurable.mul hg_aem) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hg1 : |g ω| ≤ 1 := by by_cases h : ω ∈ S <;> simp [g, h]
    exact mul_le_of_le_one_right (abs_nonneg _) hg1
  have hpt : ∀ᵐ ω ∂P, Y ω - θ ≤ Y ω * g ω := hY_nn.mono fun ω hω ↦ by
    by_cases h : ω ∈ S
    · simp only [g, h, Set.indicator_of_mem, mul_one]; linarith
    · have hg0 : g ω = 0 := Set.indicator_of_notMem h _
      have hle : Y ω ≤ θ := not_lt.mp h
      rw [hg0, mul_zero]; linarith
  have hint_le : ∫ ω, Y ω ∂P - θ ≤ ∫ ω, Y ω * g ω ∂P := by
    calc
      ∫ ω, Y ω ∂P - θ = ∫ ω, (Y ω - θ) ∂P := by
        rw [integral_sub hY_int (integrable_const θ), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, Y ω * g ω ∂P := integral_mono_ae (hY_int.sub (integrable_const θ)) hYg_int hpt
  have hg_sq : (fun ω ↦ g ω ^ 2) = g := funext fun ω ↦ by
    by_cases h : ω ∈ S <;> simp [g, h]
  have hint_g : ∫ ω, g ω ∂P = P.real S := by
    rw [integral_indicator₀ hS_null, setIntegral_const, smul_eq_mul, mul_one]
  set a : ℝ := ∫ ω, g ω ∂P
  set b : ℝ := ∫ ω, Y ω * g ω ∂P
  have hcs : b ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂P) * a := by
    have hquad_int : Integrable (fun ω ↦ (a * Y ω - b * g ω) ^ 2) P := by
      have hid : (fun ω ↦ (a * Y ω - b * g ω) ^ 2) =
          fun ω ↦ a ^ 2 * Y ω ^ 2 - 2 * a * b * (Y ω * g ω) + b ^ 2 * g ω := by
        ext ω; have hg2 : g ω ^ 2 = g ω := congrFun hg_sq ω; ring_nf; rw [hg2]
      rw [hid]
      exact ((hY_sq.const_mul _).sub (hYg_int.const_mul _)).add (hg_int.const_mul _)
    have hnn : 0 ≤ ∫ ω, (a * Y ω - b * g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (a * Y ω - b * g ω) ^ 2 ∂P =
        a ^ 2 * ∫ ω, Y ω ^ 2 ∂P - 2 * a * b * b + b ^ 2 * a := by
      have hid : (fun ω ↦ (a * Y ω - b * g ω) ^ 2) =
          fun ω ↦ (a ^ 2 * Y ω ^ 2 - 2 * a * b * (Y ω * g ω)) + b ^ 2 * g ω := by
        ext ω; have hg2 : g ω ^ 2 = g ω := congrFun hg_sq ω; ring_nf; rw [hg2]
      have hf1 : Integrable (fun ω ↦ a ^ 2 * Y ω ^ 2 - 2 * a * b * (Y ω * g ω)) P :=
        (hY_sq.const_mul _).sub (hYg_int.const_mul _)
      rw [hid, integral_add hf1 (hg_int.const_mul _),
        integral_sub (hY_sq.const_mul _) (hYg_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hexp] at hnn
    have ha_nn : 0 ≤ a := hint_g ▸ measureReal_nonneg
    rcases ha_nn.eq_or_lt with ha0 | hapos
    · have hb0 : b = 0 := by
        have hg0 : g =ᵐ[P] 0 := by
          rw [← integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ by
            by_cases h : ω ∈ S <;> simp [g, h]) hg_int]
          exact ha0.symm
        exact integral_eq_zero_of_ae (hg0.mono fun ω hω ↦ by simp [hω])
      rw [hb0, ← ha0]; norm_num
    · have hfact : a * (a * ∫ ω, Y ω ^ 2 ∂P - b ^ 2) ≥ 0 := by linarith
      have hfac := nonneg_of_mul_nonneg_right hfact hapos
      linarith
  have hdiff_nn : 0 ≤ ∫ ω, Y ω ∂P - θ := sub_nonneg.mpr hθY
  have hsq_le : (∫ ω, Y ω ∂P - θ) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂P) * P.real S :=
    (pow_le_pow_left₀ hdiff_nn hint_le 2).trans (hint_g ▸ hcs)
  exact (div_le_iff₀' hY2_pos).mpr hsq_le

/-- Second moment of a sum of independent centered bounded variables. -/
theorem integral_sum_sq_eq_of_iIndepFun {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ι → Ω → ℝ} (h_indep : iIndepFun f P) (s : Finset ι)
    (hf_meas : ∀ t ∈ s, Measurable (f t)) {B : ℝ}
    (hf_bdd : ∀ t ∈ s, ∀ᵐ ω ∂P, |f t ω| ≤ B) (hf_mean : ∀ t ∈ s, ∫ ω, f t ω ∂P = 0) :
    ∫ ω, (∑ t ∈ s, f t ω) ^ 2 ∂P = ∑ t ∈ s, ∫ ω, f t ω ^ 2 ∂P := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hf_int : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω ↦ f a ω * f b ω) P := fun a ha b hb ↦ by
    have hA : AEStronglyMeasurable (fun ω ↦ f a ω * f b ω) P :=
      ((hf_meas a ha).mul (hf_meas b hb)).aestronglyMeasurable
    have hB0 : 0 ≤ B := by
      have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
      obtain ⟨ω, hω⟩ := (hf_bdd a ha).exists; exact (abs_nonneg _).trans hω
    refine Integrable.of_bound hA (B ^ 2) ?_
    filter_upwards [hf_bdd a ha, hf_bdd b hb] with ω haω hbω
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul haω hbω (abs_nonneg _) hB0
  have hexp : (fun ω ↦ (∑ t ∈ s, f t ω) ^ 2) =
      fun ω ↦ ∑ a ∈ s, ∑ b ∈ s, f a ω * f b ω := by
    ext ω; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_finsetSum s fun a ha ↦ integrable_finsetSum s fun b hb ↦ hf_int a ha b hb]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_finsetSum s fun b hb ↦ hf_int a ha b hb]
  rw [Finset.sum_eq_single a]
  · simp only [sq]
  · intro b hb hba
    have hind : f a ⟂ᵢ[P] f b := h_indep.indepFun (Ne.symm hba)
    rw [hind.integral_fun_mul_eq_mul_integral (hf_meas a ha).aestronglyMeasurable
      (hf_meas b hb).aestronglyMeasurable, hf_mean a ha, zero_mul]
  · intro hna; exact absurd ha hna

private lemma integral_quad_zero_of_notMem {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ι → Ω → ℝ} (h_indep : iIndepFun f P) {s : Finset ι}
    (hf_meas : ∀ t, Measurable (f t)) (hf_mean : ∀ t ∈ s, ∫ ω, f t ω ∂P = 0)
    {a b c d : ι} (ha : a ∈ s) (hnot : a ≠ b ∧ a ≠ c ∧ a ≠ d) :
    ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P = 0 := by
  classical
  have hmem : a ∉ ({b, c, d} : Finset ι) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnot
  have hind := h_indep.indepFun_finset ({a} : Finset ι) ({b, c, d} : Finset ι)
    (Finset.disjoint_singleton_left.mpr hmem) hf_meas
  let g₁ : (({a} : Finset ι) → ℝ) → ℝ := fun z ↦ z ⟨a, Finset.mem_singleton_self a⟩
  let g₂ : (({b, c, d} : Finset ι) → ℝ) → ℝ := fun z ↦
    z ⟨b, Finset.mem_insert_self b _⟩ *
      z ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_self c _)⟩ *
      z ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
  have hg₁ : Measurable g₁ := by fun_prop
  have hg₂ : Measurable g₂ := by fun_prop
  have hind' : (f a) ⟂ᵢ[P] (fun ω ↦ f b ω * f c ω * f d ω) :=
    hind.comp hg₁ hg₂
  have hm1 : AEStronglyMeasurable (f a) P := (hf_meas a).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ f b ω * f c ω * f d ω) P :=
    (((hf_meas b).mul (hf_meas c)).mul (hf_meas d)).aestronglyMeasurable
  have hmul : (fun ω ↦ f a ω * f b ω * f c ω * f d ω) =
      fun ω ↦ f a ω * (f b ω * f c ω * f d ω) := funext fun ω ↦ by ring
  rw [hmul, hind'.integral_fun_mul_eq_mul_integral hm1 hm2, hf_mean a ha, zero_mul]

private noncomputable def quadBound {ι : Type*} [DecidableEq ι] (F4 F2 : ι → ℝ)
    (a b c d : ι) : ℝ :=
  (if a = b ∧ b = c ∧ c = d then F4 a else 0) +
  (if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0) +
  (if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0) +
  (if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0)

private lemma quadBound_nonneg {ι : Type*} [DecidableEq ι] {F4 F2 : ι → ℝ}
    (h4 : ∀ t, 0 ≤ F4 t) (h2 : ∀ t, 0 ≤ F2 t) (a b c d : ι) :
    0 ≤ quadBound F4 F2 a b c d := by
  dsimp only [quadBound]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    split_ifs <;> first | exact le_rfl | exact h4 _ | exact mul_nonneg (h2 _) (h2 _)

private lemma quad_integral_le_bound {Ω ι : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ι → Ω → ℝ} (h_indep : iIndepFun f P)
    {s : Finset ι} (hf_meas : ∀ t, Measurable (f t))
    (hf_mean : ∀ t ∈ s, ∫ ω, f t ω ∂P = 0)
    {a b c d : ι} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P ≤
      quadBound (fun t ↦ ∫ ω, f t ω ^ 4 ∂P) (fun t ↦ ∫ ω, f t ω ^ 2 ∂P) a b c d := by
  let F4 : ι → ℝ := fun t ↦ ∫ ω, f t ω ^ 4 ∂P
  let F2 : ι → ℝ := fun t ↦ ∫ ω, f t ω ^ 2 ∂P
  have h4_nn : ∀ t, 0 ≤ F4 t := fun t ↦ integral_nonneg fun ω ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  have h2_nn : ∀ t, 0 ≤ F2 t := fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpair : ∀ {u v : ι}, u ≠ v → ∫ ω, f u ω ^ 2 * f v ω ^ 2 ∂P = F2 u * F2 v := fun huv ↦
    IndepFun.integral_fun_mul_eq_mul_integral
      ((h_indep.indepFun huv).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2))
      ((hf_meas _).pow_const 2).aestronglyMeasurable
      ((hf_meas _).pow_const 2).aestronglyMeasurable
  by_cases ha3 : a ≠ b ∧ a ≠ c ∧ a ≠ d
  · exact le_of_eq_of_le (integral_quad_zero_of_notMem h_indep hf_meas hf_mean ha ha3)
      (quadBound_nonneg h4_nn h2_nn a b c d)
  · by_cases hb3 : b ≠ a ∧ b ≠ c ∧ b ≠ d
    · have hswap : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P =
          ∫ ω, f b ω * f a ω * f c ω * f d ω ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      exact hswap.trans_le (le_of_eq_of_le
        (integral_quad_zero_of_notMem h_indep hf_meas hf_mean hb hb3)
        (quadBound_nonneg h4_nn h2_nn a b c d))
    · by_cases hc3 : c ≠ a ∧ c ≠ b ∧ c ≠ d
      · have hswap : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P =
            ∫ ω, f c ω * f a ω * f b ω * f d ω ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
        exact hswap.trans_le (le_of_eq_of_le
          (integral_quad_zero_of_notMem h_indep hf_meas hf_mean hc hc3)
          (quadBound_nonneg h4_nn h2_nn a b c d))
      · by_cases hd3 : d ≠ a ∧ d ≠ b ∧ d ≠ c
        · have hswap : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P =
              ∫ ω, f d ω * f a ω * f b ω * f c ω ∂P :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
          exact hswap.trans_le (le_of_eq_of_le
            (integral_quad_zero_of_notMem h_indep hf_meas hf_mean hd hd3)
            (quadBound_nonneg h4_nn h2_nn a b c d))
        · by_cases h1 : a = b ∧ c = d
          · by_cases hac : a = c
            · have hg : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P = F4 a :=
                integral_congr_ae (ae_of_all _ fun ω ↦ by rw [← h1.1, ← h1.2, ← hac]; ring)
              have hbd : F4 a ≤ quadBound F4 F2 a b c d := by
                dsimp only [quadBound]
                have heq : (if a = b ∧ b = c ∧ c = d then F4 a else 0) = F4 a :=
                  ite_eq_left_iff.mpr fun h ↦
                    absurd ⟨h1.1, h1.1.symm.trans hac, h1.2⟩ h
                have hn1 : 0 ≤ if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                have hn2 : 0 ≤ if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                have hn3 : 0 ≤ if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                rw [heq]; linarith
              exact hg.le.trans hbd
            · have hg : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P = F2 a * F2 c := by
                have heq : (fun ω ↦ f a ω * f b ω * f c ω * f d ω) =
                    fun ω ↦ f a ω ^ 2 * f c ω ^ 2 := funext fun ω ↦ by
                  rw [← h1.1, ← h1.2]; ring
                rw [heq]; exact hpair hac
              have hbd : F2 a * F2 c ≤ quadBound F4 F2 a b c d := by
                dsimp only [quadBound]
                have heq : (if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0) = F2 a * F2 c :=
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, hac⟩ h
                have hn0 : 0 ≤ if a = b ∧ b = c ∧ c = d then F4 a else 0 := by
                  split_ifs <;> first | exact le_rfl | exact h4_nn _
                have hn2 : 0 ≤ if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                have hn3 : 0 ≤ if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                rw [heq]; linarith
              exact hg.le.trans hbd
          · by_cases h2 : a = c ∧ b = d
            · have hab : a ≠ b := fun h ↦ h1 ⟨h, h2.1.symm.trans (h.trans h2.2)⟩
              have hg : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P = F2 a * F2 b := by
                have heq : (fun ω ↦ f a ω * f b ω * f c ω * f d ω) =
                    fun ω ↦ f a ω ^ 2 * f b ω ^ 2 := funext fun ω ↦ by
                  rw [← h2.1, ← h2.2]; ring
                rw [heq]; exact hpair hab
              have hbd : F2 a * F2 b ≤ quadBound F4 F2 a b c d := by
                dsimp only [quadBound]
                have heq : (if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0) = F2 a * F2 b :=
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨h2.1, h2.2, hab⟩ h
                have hn0 : 0 ≤ if a = b ∧ b = c ∧ c = d then F4 a else 0 := by
                  split_ifs <;> first | exact le_rfl | exact h4_nn _
                have hn1 : 0 ≤ if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                have hn3 : 0 ≤ if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0 := by
                  split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                rw [heq]; linarith
              exact hg.le.trans hbd
            · by_cases h3 : a = d ∧ b = c
              · have hab : a ≠ b := fun h ↦ h1 ⟨h, h3.2.symm.trans (h.symm.trans h3.1)⟩
                have hg : ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P = F2 a * F2 b := by
                  have heq : (fun ω ↦ f a ω * f b ω * f c ω * f d ω) =
                      fun ω ↦ f a ω ^ 2 * f b ω ^ 2 := funext fun ω ↦ by
                    rw [← h3.1, ← h3.2]; ring
                  rw [heq]; exact hpair hab
                have hbd : F2 a * F2 b ≤ quadBound F4 F2 a b c d := by
                  dsimp only [quadBound]
                  have heq : (if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0) = F2 a * F2 b :=
                    ite_eq_left_iff.mpr fun h ↦ absurd ⟨h3.1, h3.2, hab⟩ h
                  have hn0 : 0 ≤ if a = b ∧ b = c ∧ c = d then F4 a else 0 := by
                    split_ifs <;> first | exact le_rfl | exact h4_nn _
                  have hn1 : 0 ≤ if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0 := by
                    split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                  have hn2 : 0 ≤ if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0 := by
                    split_ifs <;> first | exact le_rfl | exact mul_nonneg (h2_nn _) (h2_nn _)
                  rw [heq]; linarith
                exact hg.le.trans hbd
              · exfalso
                rw [not_and_or, not_and_or, ne_eq, ne_eq, ne_eq, not_not, not_not, not_not]
                  at ha3 hb3 hc3 hd3
                rcases ha3 with rfl | rfl | rfl
                · have hcd : c ≠ d := fun h ↦ h1 ⟨rfl, h⟩
                  have hc_eq : c = a := by
                    rcases hc3 with hca | hcb | hcd'
                    · exact hca
                    · exact hcb
                    · exact absurd hcd' hcd
                  have hd_eq : d = a := by
                    rcases hd3 with hda | hdb | hdc
                    · exact hda
                    · exact hdb
                    · exact absurd hdc.symm hcd
                  exact hcd (hc_eq.trans hd_eq.symm)
                · have hbd : b ≠ d := fun h ↦ h2 ⟨rfl, h⟩
                  have hb_eq : b = a := by
                    rcases hb3 with hba | hbc | hbd'
                    · exact hba
                    · exact hbc
                    · exact absurd hbd' hbd
                  have hd_eq : d = a := by
                    rcases hd3 with hda | hdb | hdc
                    · exact hda
                    · exact absurd hdb.symm hbd
                    · exact hdc
                  exact hbd (hb_eq.trans hd_eq.symm)
                · have hbc : b ≠ c := fun h ↦ h3 ⟨rfl, h⟩
                  have hb_eq : b = a := by
                    rcases hb3 with hba | hbc' | hbd'
                    · exact hba
                    · exact absurd hbc' hbc
                    · exact hbd'
                  have hc_eq : c = a := by
                    rcases hc3 with hca | hcb | hcd'
                    · exact hca
                    · exact absurd hcb.symm hbc
                    · exact hcd'
                  exact hbc (hb_eq.trans hc_eq.symm)

private lemma sum4_quadBound_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {F4 F2 : ι → ℝ} (h2_nn : ∀ t, 0 ≤ F2 t) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, quadBound F4 F2 a b c d ≤
      ∑ t ∈ s, F4 t + 3 * (∑ t ∈ s, F2 t) ^ 2 := by
  have hpairSum : ∀ u ∈ s, ∑ v ∈ s, (if u = v then F2 u else 0) = F2 u := fun u hu ↦ by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hvu)
      (fun hnu ↦ absurd hu hnu), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have h1 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if a = b ∧ b = c ∧ c = d then F4 a else 0) = ∑ t ∈ s, F4 t := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba]) (fun hna ↦ absurd ha hna),
      Finset.sum_eq_single a (fun c _ hca ↦ by simp [Ne.symm hca]) (fun hna ↦ absurd ha hna),
      Finset.sum_eq_single a (fun d _ hda ↦ by simp [Ne.symm hda]) (fun hna ↦ absurd ha hna)]
    simp
  have h2 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0) ≤ (∑ t ∈ s, F2 t) ^ 2 := by
    calc
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, (if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
            (if a = b then F2 a else 0) * (if c = d then F2 c else 0) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
          by_cases hab : a = b <;> by_cases hcd : c = d
          · subst hab; subst hcd; simp only [true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (h2_nn _) (h2_nn _)
          · simp [hab, hcd]
          · simp [hab, hcd]
          · simp [hab, hcd]
      _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (if a = b then F2 a else 0) * F2 c := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c hc ↦ ?_
          rw [← Finset.mul_sum, hpairSum c hc]
      _ = ∑ a ∈ s, ∑ b ∈ s, (if a = b then F2 a else 0) * ∑ c ∈ s, F2 c :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ s, F2 a * ∑ c ∈ s, F2 c := Finset.sum_congr rfl fun a ha ↦ by
          rw [← Finset.sum_mul, hpairSum a ha]
      _ = (∑ t ∈ s, F2 t) ^ 2 := by rw [← Finset.sum_mul, sq]
  have h3 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0) ≤ (∑ t ∈ s, F2 t) ^ 2 := by
    calc
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, (if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
            (if a = c then F2 a else 0) * (if b = d then F2 b else 0) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
          by_cases hac : a = c <;> by_cases hbd : b = d
          · subst hac; subst hbd; simp only [true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (h2_nn _) (h2_nn _)
          · simp [hac, hbd]
          · simp [hac, hbd]
          · simp [hac, hbd]
      _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, (if a = c then F2 a else 0) * F2 b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.mul_sum, hpairSum b hb]
      _ = ∑ a ∈ s, ∑ b ∈ s, F2 a * F2 b := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_mul, hpairSum a ha]
      _ = (∑ t ∈ s, F2 t) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h4 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
      if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0) ≤ (∑ t ∈ s, F2 t) ^ 2 := by
    calc
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, (if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0)
        ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s,
            (if a = d then F2 a else 0) * (if b = c then F2 b else 0) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
          by_cases had : a = d <;> by_cases hbc : b = c
          · subst had; subst hbc; simp only [true_and, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (h2_nn _) (h2_nn _)
          · simp [had, hbc]
          · simp [had, hbc]
          · simp [had, hbc]
      _ = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, F2 a * (if b = c then F2 b else 0) := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.sum_mul, hpairSum a ha]
      _ = ∑ a ∈ s, ∑ b ∈ s, F2 a * F2 b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
          rw [← Finset.mul_sum, hpairSum b hb]
      _ = (∑ t ∈ s, F2 t) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hsplit : ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, quadBound F4 F2 a b c d =
      (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, if a = b ∧ b = c ∧ c = d then F4 a else 0) +
      (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, if a = b ∧ c = d ∧ a ≠ c then F2 a * F2 c else 0) +
      (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, if a = c ∧ b = d ∧ a ≠ b then F2 a * F2 b else 0) +
      (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, if a = d ∧ b = c ∧ a ≠ b then F2 a * F2 b else 0) := by
    simp only [quadBound, Finset.sum_add_distrib]
  rw [hsplit, h1]; linarith

/-- Fourth moment bound for a finite sum of independent centered bounded variables:
`∫ (∑ t ∈ s, f t)^4 ≤ ∑ t ∈ s, ∫ (f t)^4 + 3 * (∑ t ∈ s, ∫ (f t)^2)^2`. -/
theorem integral_sum_pow_four_le_of_iIndepFun {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ι → Ω → ℝ} (h_indep : iIndepFun f P)
    (s : Finset ι) (hf_meas : ∀ t, Measurable (f t)) {B : ℝ}
    (hf_bdd : ∀ t ∈ s, ∀ᵐ ω ∂P, |f t ω| ≤ B) (hf_mean : ∀ t ∈ s, ∫ ω, f t ω ∂P = 0) :
    ∫ ω, (∑ t ∈ s, f t ω) ^ 4 ∂P ≤
      ∑ t ∈ s, ∫ ω, f t ω ^ 4 ∂P + 3 * (∑ t ∈ s, ∫ ω, f t ω ^ 2 ∂P) ^ 2 := by
  classical
  by_cases hs : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hB0 : 0 ≤ B := by
    obtain ⟨t, ht⟩ := hs
    have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, hω⟩ := (hf_bdd t ht).exists; exact (abs_nonneg _).trans hω
  have hf_int4 : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
      Integrable (fun ω ↦ f a ω * f b ω * f c ω * f d ω) P := fun a ha b hb c hc d hd ↦ by
    have hA : AEStronglyMeasurable (fun ω ↦ f a ω * f b ω * f c ω * f d ω) P :=
      ((((hf_meas a).mul (hf_meas b)).mul (hf_meas c)).mul (hf_meas d)).aestronglyMeasurable
    refine Integrable.of_bound hA (B ^ 4) ?_
    filter_upwards [hf_bdd a ha, hf_bdd b hb, hf_bdd c hc, hf_bdd d hd] with ω haω hbω hcω hdω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, show B ^ 4 = B * B * B * B by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul haω hbω (abs_nonneg _) hB0) hcω (abs_nonneg _)
      (mul_nonneg hB0 hB0)) hdω (abs_nonneg _) (mul_nonneg (mul_nonneg hB0 hB0) hB0)
  have hexp : (fun ω ↦ (∑ t ∈ s, f t ω) ^ 4) =
      fun ω ↦ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a ω * f b ω * f c ω * f d ω := by
    ext ω; rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hexp, integral_finsetSum s fun a ha ↦ integrable_finsetSum s fun b hb ↦
    integrable_finsetSum s fun c hc ↦ integrable_finsetSum s fun d hd ↦
      hf_int4 a ha b hb c hc d hd]
  have hsum_push : ∑ a ∈ s, ∫ ω, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a ω * f b ω * f c ω * f d ω ∂P =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∫ ω, f a ω * f b ω * f c ω * f d ω ∂P := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_finsetSum s fun b hb ↦ integrable_finsetSum s fun c hc ↦
      integrable_finsetSum s fun d hd ↦ hf_int4 a ha b hb c hc d hd]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [integral_finsetSum s fun c hc ↦ integrable_finsetSum s fun d hd ↦
      hf_int4 a ha b hb c hc d hd]
    refine Finset.sum_congr rfl fun c hc ↦
      integral_finsetSum s fun d hd ↦ hf_int4 a ha b hb c hc d hd
  rw [hsum_push]
  refine (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
    Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun d hd ↦
      quad_integral_le_bound h_indep hf_meas hf_mean ha hb hc hd).trans ?_
  exact sum4_quadBound_le s fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _

end FourthMomentAndPaleyZygmund

end Papers.arxiv_2212_02855
