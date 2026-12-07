module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_08548.RiskReformulation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 1 Discrepancy Counterexamples and Non-Degenerate TQCQP Witness

This module provides explicit finite-probability counterexamples documenting three
algebraic/dimensional discrepancies in the published statement of Proposition 1 (Section 3,
eq. (10), `main.tex:246–281`, and Appendix 6.1, `main.tex:667–808`) of `arXiv:2204.08548v1`,
together with a concrete non-degenerate `Fin 3 × Fin 3` witness establishing joint satisfiability
of Proposition 1 and Lemma 1.

## Main declarations

- `Papers.arxiv_2204_08548.prop1_state_threshold_trace_sq_counterexample`: finite `Fin 2`
  Rademacher counterexample showing `tr(Q_s W Q_s W) ≠ (tr(Q_s W))²`.
- `Papers.arxiv_2204_08548.prop1_output_linear_term_and_sign_counterexample`: finite `Fin 2`
  counterexample showing the omitted `8 x_tᵀ Cᵀ Q_o P Q_o ε̄` term and the sign discrepancy on
  `8 N tr(Cᵀ Q_o P Q_o C W)`.
- `Papers.arxiv_2204_08548.prop1_combined_cov_dimension_remark`: `n = 2, q = 1` dimension
  check showing `(C H)ᵀ` vs `(H C)ᵀ` in `P`.
- `Papers.arxiv_2204_08548.exists_nondegenerate_tqcqp_witness`: concrete non-degenerate
  `Fin 3 × Fin 3` witness with `N = 2` and skewed correlated `Fin 2` noise.

## Source correspondence

Corresponds to Section 3 (Proposition 1, eq. (10)) and Appendix 6.1 (eqs. (22)–(39)) of
`arXiv:2204.08548v1`, documenting the following adjustments:

- In `arXiv:2204.08548v1` Proposition 1 and Appendix 6.1,
  `E[δ_tᵀ Q_s W Q_s δ_t]` is evaluated as `(tr(Q_s W))²` instead of `tr(Q_s W Q_s W)`, producing
  `+ 4 N (tr(Q_s W))²` in `ε̄_s` instead of `+ 4 N tr(Q_s W Q_s W)`
  (`prop1_state_threshold_trace_sq_counterexample`).
- In eq. (10) (`main.tex:265`), the output constraint omits `8 x_tᵀ Cᵀ Q_o P Q_o ε̄`, and in both
  eq. (10) (`main.tex:275`) and Appendix 6.1 (`main.tex:808`) the constant
  `-8 N tr(Cᵀ Q_o P Q_o C W)` has inverted sign `-` instead of `+` in `ε̄_o`
  (`prop1_output_linear_term_and_sign_counterexample`).
- In Proposition 1 (`main.tex:273`), `P` prints `(H C)ᵀ` instead of `(C H)ᵀ`
  (`prop1_combined_cov_dimension_remark`).
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section DiscrepancyWitnesses

private noncomputable def uniformFin4 : Measure (Fin 4) :=
  (1 / 4 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

private lemma isProb_uniformFin4 : IsProbabilityMeasure uniformFin4 := by
  refine ⟨?_⟩
  simp only [uniformFin4, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformFin4 (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂uniformFin4 = (1 / 4 : ℝ) * (f 0 + f 1 + f 2 + f 3) := by
  simp only [uniformFin4, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private noncomputable def uniformFin3 : Measure (Fin 3) :=
  (1 / 3 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private lemma isProb_uniformFin3 : IsProbabilityMeasure uniformFin3 := by
  refine ⟨?_⟩
  simp only [uniformFin3, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformFin3 (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂uniformFin3 = (1 / 3 : ℝ) * (f 0 + f 1 + f 2) := by
  simp only [uniformFin3, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac, integral_dirac]

private lemma iIndep_option_two_steps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m₁ m₂ : MeasurableSpace Ω}
    (hind : ProbabilityTheory.Indep m₁ m₂ μ) (mFam : Option ℕ → MeasurableSpace Ω)
    (h1 : mFam (some 1) ≤ m₁) (h2 : mFam (some 2) ≤ m₂)
    (hbot : ∀ k : Option ℕ, k ≠ some 1 → k ≠ some 2 → mFam k = ⊥) :
    ProbabilityTheory.iIndep mFam μ := by
  rw [ProbabilityTheory.iIndep_iff]
  intro s f hf
  by_cases hempty : ∃ k ∈ s, k ≠ some 1 ∧ k ≠ some 2 ∧ f k = ∅
  · obtain ⟨k, hks, hk1, hk2, hfk⟩ := hempty
    have hinter : (⋂ i ∈ s, f i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have := Set.mem_iInter₂.mp hω k hks; simp [hfk] at this
    have hprod : (∏ i ∈ s, μ (f i)) = 0 :=
      Finset.prod_eq_zero hks (by simp [hfk])
    rw [hinter, measure_empty, hprod]
  · have huniv : ∀ k ∈ s, k ≠ some 1 → k ≠ some 2 → f k = Set.univ := fun k hks hk1 hk2 ↦ by
      have hm := hf k hks
      rw [hbot k hk1 hk2, MeasurableSpace.measurableSet_bot_iff] at hm
      rcases hm with h0 | h1'
      · exfalso; exact hempty ⟨k, hks, hk1, hk2, h0⟩
      · exact h1'
    have hsub_inter : (⋂ i ∈ s, f i) =
        (if some 1 ∈ s then f (some 1) else Set.univ) ∩
          (if some 2 ∈ s then f (some 2) else Set.univ) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h
        constructor <;> split_ifs with hs <;> simp_all
      · rintro ⟨h1ω, h2ω⟩ i his
        by_cases hi1 : i = some 1
        · subst hi1; simp_all
        · by_cases hi2 : i = some 2
          · subst hi2; simp_all
          · rw [huniv i his hi1 hi2]; trivial
    have hsub_prod : (∏ i ∈ s, μ (f i)) =
        (if some 1 ∈ s then μ (f (some 1)) else 1) *
          (if some 2 ∈ s then μ (f (some 2)) else 1) := by
      have hterm : ∀ i ∈ s, μ (f i) =
          if i = some 1 ∨ i = some 2 then μ (f i) else 1 := fun i his ↦ by
        split_ifs with h
        · rfl
        · push Not at h; rw [huniv i his h.1 h.2, measure_univ]
      rw [Finset.prod_congr rfl hterm]
      by_cases hs1 : some 1 ∈ s <;> by_cases hs2 : some 2 ∈ s
      · simp only [hs1, hs2, ↓reduceIte]
        have h12 : ({some 1, some 2} : Finset (Option ℕ)) ⊆ s := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [← Finset.prod_sdiff h12, Finset.prod_pair (by decide)]
        have hsd : (∏ x ∈ s \ {some 1, some 2},
            if x = some 1 ∨ x = some 2 then μ (f x) else 1) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [hx.2.1, hx.2.2]
        simp [hsd]
      · simp only [hs1, hs2, ↓reduceIte, mul_one]
        have hs1' : ({some 1} : Finset (Option ℕ)) ⊆ s := Finset.singleton_subset_iff.mpr hs1
        rw [← Finset.prod_sdiff hs1', Finset.prod_singleton]
        have hsd : (∏ x ∈ s \ {some 1},
            if x = some 1 ∨ x = some 2 then μ (f x) else 1) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
            have hx2 : x ≠ some 2 := fun h ↦ hs2 (h ▸ hx.1)
            simp [hx.2, hx2]
        simp [hsd]
      · simp only [hs1, hs2, ↓reduceIte, one_mul]
        have hs2' : ({some 2} : Finset (Option ℕ)) ⊆ s := Finset.singleton_subset_iff.mpr hs2
        rw [← Finset.prod_sdiff hs2', Finset.prod_singleton]
        have hsd : (∏ x ∈ s \ {some 2},
            if x = some 1 ∨ x = some 2 then μ (f x) else 1) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
            have hx1 : x ≠ some 1 := fun h ↦ hs1 (h ▸ hx.1)
            simp [hx1, hx.2]
        simp [hsd]
      · simp only [hs1, hs2, ↓reduceIte, one_mul]
        exact Finset.prod_eq_one fun x hx ↦ by
          have hx1 : x ≠ some 1 := fun h ↦ hs1 (h ▸ hx)
          have hx2 : x ≠ some 2 := fun h ↦ hs2 (h ▸ hx)
          simp [hx1, hx2]
    rw [hsub_inter, hsub_prod]
    by_cases hs1 : some 1 ∈ s <;> by_cases hs2 : some 2 ∈ s
    · simp only [hs1, hs2, ↓reduceIte]
      exact (ProbabilityTheory.Indep_iff _ _ _).mp hind _ _
        (h1 _ (hf _ hs1)) (h2 _ (hf _ hs2))
    · simp [hs1, hs2]
    · simp [hs1, hs2]
    · simp [hs1, hs2]

private lemma comap_const_eq_bot {Ω α : Type*} [MeasurableSpace α] (c : α) :
    MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance = ⊥ := by
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
  constructor
  · rintro ⟨t, _, rfl⟩; by_cases h : c ∈ t <;> [right; left] <;> ext ω <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨∅, MeasurableSet.empty, by simp⟩
    · exact ⟨Set.univ, MeasurableSet.univ, by simp⟩

private def rad4 : Fin 4 → Fin 2 → ℝ := fun ω i ↦
  if i = 0 then (if ω.1 < 2 then 1 else -1) else (if ω.1 % 2 = 0 then 1 else -1)

private lemma rad4_sq_norm (ω : Fin 4) : quadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) (rad4 ω) = 2 := by
  fin_cases ω <;> simp [quadForm_def, rad4, dotProduct, Matrix.one_mulVec] <;> norm_num

private lemma rad4_mean : vecMean uniformFin4 rad4 = 0 := by
  have := isProb_uniformFin4
  ext i
  rw [vecMean_apply Integrable.of_finite i, integral_uniformFin4]
  fin_cases i <;> simp [rad4]

private lemma rad4_cov : covMatrix uniformFin4 rad4 = 1 := by
  have := isProb_uniformFin4
  ext i j
  simp only [covMatrix_apply, centeredVec_of_vecMean_eq_zero rad4_mean, integral_uniformFin4]
  fin_cases i <;> fin_cases j <;> simp [rad4] <;> norm_num

private lemma rad4_third : thirdMomentVec uniformFin4 1 rad4 = 0 := by
  have := isProb_uniformFin4
  have hL4 : HasFiniteFourthMoment uniformFin4 rad4 :=
    hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩
  ext i
  rw [thirdMomentVec_apply 1 hL4 i]
  simp only [centeredVec_of_vecMean_eq_zero rad4_mean, rad4_sq_norm, integral_uniformFin4]
  fin_cases i <;> simp [rad4]

private lemma rad4_fourth : fourthCentralQuad uniformFin4 1 rad4 = 0 := by
  have := isProb_uniformFin4
  simp only [fourthCentralQuad_def, centeredVec_of_vecMean_eq_zero rad4_mean, rad4_cov,
    rad4_sq_norm, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]

/-- Counterexample 1 for Proposition 1 (Section 3, eq. (10); Appendix 6.1): on a genuine
`Fin 2` Rademacher system with `Q_s = I_2, W = I_2, N = 1`, `tr(Q_s W Q_s W) = 2 ≠ 4 =`
`(tr(Q_s W))²`, so the published state threshold `ε_s - N m_w + 4 N (tr(Q_s W))²` disagrees with
`stateRiskCost ≤ ε_s` and exceeds the true threshold by `8 N = 8`. -/
theorem prop1_state_threshold_trace_sq_counterexample :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B C Qs : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (ε u : ℕ → Ω → Fin 2 → ℝ)
      (W : Matrix (Fin 2) (Fin 2) ℝ) (Mw : Fin 2 → ℝ) (mw εs : ℝ),
      Qs.IsSymm ∧
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (ε t)) ∧
      MemLp x₀ 2 μ ∧ (∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment μ (w t)) ∧
      IsNoiseProcessIndependent μ x₀ w ε ∧
      IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u 1 ∧
      (∀ t ∈ Set.Icc 1 1, covMatrix μ (w t) = W) ∧
      (∀ t ∈ Set.Icc 1 1, thirdMomentVec μ Qs (w t) = Mw) ∧
      (∀ t ∈ Set.Icc 1 1, fourthCentralQuad μ Qs (w t) = mw) ∧
      (Qs * W * Qs * W).trace = 2 ∧ ((Qs * W).trace) ^ 2 = 4 ∧
      ¬ (stateRiskCost μ (extFiltration (stateProcess A B x₀ w u)
        (outputProcess C (stateProcess A B x₀ w u) ε) u) Qs (stateProcess A B x₀ w u) 1 ≤ εs) ∧
      ¬ (tqcqpStateConstraint μ Qs W Mw (stateProcess A B x₀ w u) 1 ≤
        tqcqpStateThreshold εs mw Qs W 1) ∧
      (tqcqpStateConstraint μ Qs W Mw (stateProcess A B x₀ w u) 1 ≤
        εs - (1 : ℝ) * mw + 4 * (1 : ℝ) * ((Qs * W).trace) ^ 2) := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  have : IsProbabilityMeasure uniformFin4 := isProb_uniformFin4
  let w : ℕ → Fin 4 → Fin 2 → ℝ := fun t ↦ if t = 1 then rad4 else 0
  have hind : IsNoiseProcessIndependent uniformFin4 (0 : Fin 4 → Fin 2 → ℝ) w
      (0 : ℕ → Fin 4 → Fin 2 → ℝ) := by
    rw [isNoiseProcessIndependent_iff]
    refine iIndep_option_two_steps (m₁ := ⊤) (m₂ := ⊥)
      (ProbabilityTheory.indep_bot_right _) _ le_top ?_ fun k hk1 _ ↦ ?_
    · change MeasurableSpace.comap (fun ω : Fin 4 ↦ (w 2 ω, (0 : ℕ → Fin 4 → Fin 2 → ℝ) 2 ω))
        inferInstance ≤ ⊥
      rw [show (fun ω : Fin 4 ↦ (w 2 ω, (0 : ℕ → Fin 4 → Fin 2 → ℝ) 2 ω)) =
        fun _ ↦ (0, 0) from by ext ω <;> simp [w]]
      exact (comap_const_eq_bot _).le
    · cases k with
      | none => exact comap_const_eq_bot _
      | some t =>
        have ht1 : t ≠ 1 := fun h ↦ hk1 (congrArg some h)
        change MeasurableSpace.comap (fun ω : Fin 4 ↦ (w t ω, (0 : ℕ → Fin 4 → Fin 2 → ℝ) t ω))
          inferInstance = ⊥
        rw [show (fun ω : Fin 4 ↦ (w t ω, (0 : ℕ → Fin 4 → Fin 2 → ℝ) t ω)) =
          fun _ ↦ (0, 0) from by ext ω <;> simp [w, ht1]]
        exact comap_const_eq_bot _
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Z2 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let u0 : ℕ → Fin 4 → Fin 2 → ℝ := 0
  have hu : IsAdmissibleControl uniformFin4
      (outputProcess I2 (stateProcess Z2 Z2 0 w u0) 0) u0 1 := fun t _ ↦ by
    change StronglyMeasurable[obsFiltration _ _ t] (fun _ : Fin 4 ↦ (0 : Fin 2 → ℝ)) ∧
      MemLp (fun _ : Fin 4 ↦ (0 : Fin 2 → ℝ)) 2 uniformFin4
    exact ⟨stronglyMeasurable_const, memLp_const (0 : Fin 2 → ℝ)⟩
  have hwL4 : ∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment uniformFin4 (w t) := fun t ht ↦ by
    obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
    exact hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩
  have hx1 : ∀ ω, stateProcess Z2 Z2 0 w u0 1 ω = rad4 ω := fun ω ↦ by
    simp [stateProcess_succ, Z2, w, u0]
  have hrisk0 : stateRiskCost uniformFin4 (extFiltration (stateProcess Z2 Z2 0 w u0)
      (outputProcess I2 (stateProcess Z2 Z2 0 w u0) 0) u0) I2
      (stateProcess Z2 Z2 0 w u0) 1 = 0 := by
    have hs := stateRiskCost_eq_tqcqp Z2 Z2 I2 Matrix.isSymm_one (measurable_of_finite _)
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
      (ε := (0 : ℕ → Fin 4 → Fin 2 → ℝ)) MemLp.zero hwL4 hind hu
      I2 (0 : Fin 2 → ℝ) 0
      (fun t ht ↦ by obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
                     simp [w, rad4_cov, I2])
      (fun t ht ↦ by obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
                     simp [w, rad4_third])
      (fun t ht ↦ by obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
                     simp [w, rad4_fourth])
    have htqcqp : tqcqpStateConstraint uniformFin4 I2 I2 0 (stateProcess Z2 Z2 0 w u0) 1 = 8 := by
      simp only [tqcqpStateConstraint_def, Finset.Icc_self, Finset.sum_singleton, I2, hx1,
        Matrix.one_mul, Matrix.one_mulVec, dotProduct_zero, mul_zero, add_zero, rad4_sq_norm,
        integral_const, probReal_univ, one_smul]
      norm_num
    rw [hs, htqcqp]; norm_num
  have htqcqp8 : tqcqpStateConstraint uniformFin4 I2 I2 0 (stateProcess Z2 Z2 0 w u0) 1 = 8 := by
    simp only [tqcqpStateConstraint_def, Finset.Icc_self, Finset.sum_singleton, I2, hx1,
      Matrix.one_mul, Matrix.one_mulVec, dotProduct_zero, mul_zero, add_zero, rad4_sq_norm,
      integral_const, probReal_univ, one_smul]
    norm_num
  refine ⟨Fin 4, ⊤, uniformFin4, isProb_uniformFin4, Z2, Z2, I2, I2, 0, w, 0, u0, I2, 0, 0, -4,
    Matrix.isSymm_one, measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ ↦ measurable_of_finite _, MemLp.zero, hwL4, hind, hu,
    fun t ht ↦ by
      obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
      simp [w, rad4_cov, I2],
    fun t ht ↦ by
      obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
      simp [w, rad4_third, I2],
    fun t ht ↦ by
      obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
      simp [w, rad4_fourth, I2],
    by simp [I2], by simp [I2]; norm_num, by rw [hrisk0]; norm_num,
    by rw [htqcqp8]; simp [I2, tqcqpStateThreshold_def]; norm_num,
    by rw [htqcqp8]; simp [I2]; norm_num⟩

/-- Counterexample 2 for Proposition 1 (Section 3, eq. (10); Appendix 6.1): on a genuine `Fin 2`
dynamical system with `C = Q_o = W = I_2, E = H = 0, ε̄ = (1, 0), N = 1`, (a) for deterministic
`u_0 = (1, 0)` the omitted `8 x_1ᵀ Cᵀ Q_o P Q_o ε̄` term equals `8 ≠ 0`, and (b) for `u_0 = 0`
the `-8 N tr(Cᵀ Q_o P Q_o C W)` sign discrepancy shifts the published `ε̄_o` by `16 tr(...) = 32`,
making `outputRiskCost ≤ 10` (`4 ≤ 10`) hold while the published TQCQP (`8 ≤ -18`) fails. -/
theorem prop1_output_linear_term_and_sign_counterexample :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B C Qo : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (ε u₀ u₁ : ℕ → Ω → Fin 2 → ℝ)
      (εbar : Fin 2 → ℝ) (W H E P : Matrix (Fin 2) (Fin 2) ℝ) (M : Fin 2 → ℝ) (mwε : ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ),
      Qo.IsSymm ∧
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (ε t)) ∧
      MemLp x₀ 2 μ ∧ (∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment μ (w t)) ∧
      (∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment μ (ε t)) ∧
      IsNoiseProcessIndependent μ x₀ w ε ∧
      IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u₀) ε) u₀ 1 ∧
      IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u₁) ε) u₁ 1 ∧
      P = combinedNoiseCov C W H E ∧
      (∀ t ∈ Set.Icc 1 1, vecMean μ (ε t) = εbar) ∧
      (∀ t ∈ Set.Icc 1 1, covMatrix μ (w t) = W) ∧
      (∀ t ∈ Set.Icc 1 1, covMatrix μ (ε t) = E) ∧
      (∀ t ∈ Set.Icc 1 1, crossCovMatrix μ (w t) (ε t) = H) ∧
      (∀ t ∈ Set.Icc 1 1, combinedThirdMomentVec μ C Qo (w t) (ε t) = M) ∧
      (∀ t ∈ Set.Icc 1 1, combinedFourthCentralQuad μ C Qo (w t) (ε t) = mwε) ∧
      (∀ t ∈ Set.Icc 1 1, zetaSecondMoment μ C (w t) (ε t) = Z) ∧
      8 * ∫ ω, (stateProcess A B x₀ w u₁ 1 ω) ⬝ᵥ (Cᵀ *ᵥ (Qo *ᵥ (P *ᵥ (Qo *ᵥ εbar)))) ∂μ = 8 ∧
      (Cᵀ * Qo * P * Qo * C * W).trace = 2 ∧
      (outputRiskCost μ (extFiltration (stateProcess A B x₀ w u₀)
        (outputProcess C (stateProcess A B x₀ w u₀) ε) u₀) Qo
        (outputProcess C (stateProcess A B x₀ w u₀) ε) 1 ≤ 10) ∧
      (tqcqpOutputConstraint μ Qo C P M εbar (stateProcess A B x₀ w u₀) 1 ≤
        tqcqpOutputThreshold 10 mwε Qo P C W Z M εbar 1) ∧
      ¬ (tqcqpOutputConstraint μ Qo C P M εbar (stateProcess A B x₀ w u₀) 1 ≤
        10 - (1 : ℝ) * mwε - 4 * (1 : ℝ) * (εbar ⬝ᵥ (Qo *ᵥ M)) -
          8 * (1 : ℝ) * (Cᵀ * Qo * P * Qo * C * W).trace -
          4 * (1 : ℝ) * (Qo * P * Qo * Z).trace) := by
  let _ : MeasurableSpace (Fin 4) := ⊤
  have : IsProbabilityMeasure uniformFin4 := isProb_uniformFin4
  let w : ℕ → Fin 4 → Fin 2 → ℝ := fun t ↦ if t = 1 then rad4 else 0
  let εbar : Fin 2 → ℝ := ![1, 0]
  let ε : ℕ → Fin 4 → Fin 2 → ℝ := fun _ _ ↦ εbar
  let u₀ : ℕ → Fin 4 → Fin 2 → ℝ := 0
  let u₁ : ℕ → Fin 4 → Fin 2 → ℝ := fun _ _ ↦ εbar
  have hind : IsNoiseProcessIndependent uniformFin4 (0 : Fin 4 → Fin 2 → ℝ) w ε := by
    rw [isNoiseProcessIndependent_iff]
    refine iIndep_option_two_steps (m₁ := ⊤) (m₂ := ⊥)
      (ProbabilityTheory.indep_bot_right _) _ le_top ?_ fun k hk1 _ ↦ ?_
    · change MeasurableSpace.comap (fun ω : Fin 4 ↦ (w 2 ω, ε 2 ω)) inferInstance ≤ ⊥
      rw [show (fun ω : Fin 4 ↦ (w 2 ω, ε 2 ω)) = fun _ ↦ (0, εbar) from by
        ext ω <;> simp [w, ε]]
      exact (comap_const_eq_bot _).le
    · cases k with
      | none => exact comap_const_eq_bot _
      | some t =>
        have ht1 : t ≠ 1 := fun h ↦ hk1 (congrArg some h)
        change MeasurableSpace.comap (fun ω : Fin 4 ↦ (w t ω, ε t ω)) inferInstance = ⊥
        rw [show (fun ω : Fin 4 ↦ (w t ω, ε t ω)) = fun _ ↦ (0, εbar) from by
          ext ω <;> simp [w, ht1, ε]]
        exact comap_const_eq_bot _
  have hu0 : IsAdmissibleControl uniformFin4
      (outputProcess 1 (stateProcess 0 1 0 w u₀) ε) u₀ 1 :=
    fun t _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩
  have hu1 : IsAdmissibleControl uniformFin4
      (outputProcess 1 (stateProcess 0 1 0 w u₁) ε) u₁ 1 :=
    fun t _ ↦ ⟨stronglyMeasurable_const, memLp_const _⟩
  have hwL4 : ∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment uniformFin4 (w t) := fun t ht ↦ by
    obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
    exact hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩
  have hεL4 : ∀ t ∈ Set.Icc 1 1, HasFiniteFourthMoment uniformFin4 (ε t) := fun _ _ ↦
    hasFiniteFourthMoment_const εbar
  have hε_mean : ∀ t ∈ Set.Icc 1 1, vecMean uniformFin4 (ε t) = εbar := fun _ _ ↦ by
    simp [vecMean_def, ε]
  have hε_cov : ∀ t ∈ Set.Icc 1 1, covMatrix uniformFin4 (ε t) = 0 := fun _ _ ↦ by
    ext i j; simp [covMatrix_apply, centeredVec_def, vecMean_def, ε]
  have hw_cov : ∀ t ∈ Set.Icc 1 1, covMatrix uniformFin4 (w t) = 1 := fun t ht ↦ by
    obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
    simp [w, rad4_cov]
  have hwε_cross : ∀ t ∈ Set.Icc 1 1, crossCovMatrix uniformFin4 (w t) (ε t) = 0 := fun _ _ ↦ by
    ext i j; simp [crossCovMatrix_apply, centeredVec_def, vecMean_def, ε]
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      combinedNoiseCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 := by
    simp [combinedNoiseCov_def]
  have hp_eq : ∀ t ∈ Set.Icc 1 1, combinedNoise uniformFin4 1 (w t) (ε t) = rad4 := fun t ht ↦ by
    obtain rfl : t = 1 := by have := ht.1; have := ht.2; omega
    ext ω i; simp [combinedNoise_def, w, ε, centeredVec_of_vecMean_eq_zero rad4_mean,
      centeredVec_def, vecMean_def]
  have hp_third : ∀ t ∈ Set.Icc 1 1,
      combinedThirdMomentVec uniformFin4 1 1 (w t) (ε t) = 0 := fun t ht ↦ by
    rw [combinedThirdMomentVec_def, hp_eq t ht]; exact rad4_third
  have hp_fourth : ∀ t ∈ Set.Icc 1 1,
      combinedFourthCentralQuad uniformFin4 1 1 (w t) (ε t) = 0 := fun t ht ↦ by
    rw [combinedFourthCentralQuad_def, hp_eq t ht]; exact rad4_fourth
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec εbar εbar + 1
  have hZ : ∀ t ∈ Set.Icc 1 1, zetaSecondMoment uniformFin4 1 (w t) (ε t) = Z := fun t ht ↦ by
    rw [zetaSecondMoment_eq 1 (hwL4 t ht).memLp_two (ε t), hε_mean t ht, hw_cov t ht]
    simp [Z]
  have hx1_u0 : ∀ ω, stateProcess (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 w u₀ 1 ω = rad4 ω :=
    fun ω ↦ by simp [stateProcess_succ, w, u₀]
  have hx1_u1 : ∀ ω, stateProcess (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 w u₁ 1 ω = εbar + rad4 ω :=
    fun ω ↦ by simp [stateProcess_succ, w, u₁]
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hlin8 : 8 * ∫ ω, (stateProcess (0 : Matrix (Fin 2) (Fin 2) ℝ) I2 0 w u₁ 1 ω) ⬝ᵥ
      (I2ᵀ *ᵥ (I2 *ᵥ (I2 *ᵥ (I2 *ᵥ εbar)))) ∂uniformFin4 = 8 := by
    simp only [I2, Matrix.transpose_one, Matrix.one_mulVec, hx1_u1, add_dotProduct]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    have hr0 : ∫ ω, rad4 ω ⬝ᵥ εbar ∂uniformFin4 = 0 := by
      rw [integral_uniformFin4]; simp [rad4, εbar, dotProduct]
    rw [integral_const, probReal_univ, one_smul, hr0, add_zero]
    simp [εbar, dotProduct]
  have htqcqp_u0 : tqcqpOutputConstraint uniformFin4 I2 I2 I2 0 εbar
      (stateProcess (0 : Matrix (Fin 2) (Fin 2) ℝ) I2 0 w u₀) 1 = 8 := by
    simp only [tqcqpOutputConstraint_def, Finset.Icc_self, Finset.sum_singleton, I2, hx1_u0,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_mulVec, zero_add]
    have hpt : ∀ ω, 4 * quadForm 1 (rad4 ω) + 4 * (rad4 ω ⬝ᵥ ((2 : ℝ) • εbar)) =
        8 + 8 * (rad4 ω ⬝ᵥ εbar) := fun ω ↦ by
      rw [rad4_sq_norm ω, dotProduct_smul, smul_eq_mul]; ring
    simp_rw [hpt]
    rw [integral_add (integrable_const _) (Integrable.of_finite), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hr0 : ∫ ω, rad4 ω ⬝ᵥ εbar ∂uniformFin4 = 0 := by
      rw [integral_uniformFin4]; simp [rad4, εbar, dotProduct]
    rw [hr0]; norm_num
  have hrisk_u0 : outputRiskCost uniformFin4 (extFiltration (stateProcess 0 I2 0 w u₀)
      (outputProcess I2 (stateProcess 0 I2 0 w u₀) ε) u₀) I2
      (outputProcess I2 (stateProcess 0 I2 0 w u₀) ε) 1 = 4 := by
    have ho := outputRiskCost_eq_tqcqp 0 I2 I2 Matrix.isSymm_one (measurable_of_finite _)
      (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _) MemLp.zero hwL4 hεL4
      hind hu0 εbar I2 0 0 I2 0 0 Z hε_mean hw_cov hε_cov hwε_cross hP hp_third hp_fourth hZ
    have htrZ : (I2 * I2 * I2 * Z).trace = 3 := by
      simp [I2, Z, Matrix.trace, εbar]; norm_num
    rw [ho, htqcqp_u0, htrZ]
    simp; norm_num
  have htrZ : (I2 * I2 * I2 * Z).trace = 3 := by
    simp [I2, Z, Matrix.trace, εbar]; norm_num
  have hZ_tr : Z.trace = 3 := by simpa [I2] using htrZ
  refine ⟨Fin 4, ⊤, uniformFin4, isProb_uniformFin4, 0, I2, I2, I2, 0, w, ε, u₀, u₁, εbar,
    I2, 0, 0, I2, 0, 0, Z, Matrix.isSymm_one, measurable_of_finite _,
    fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _, MemLp.zero, hwL4, hεL4,
    hind, hu0, hu1, hP, hε_mean, hw_cov, hε_cov, hwε_cross, hp_third, hp_fourth, hZ, hlin8,
    by simp [I2], by rw [hrisk_u0]; norm_num,
    by rw [htqcqp_u0]; simp [I2, tqcqpOutputThreshold_def, hZ_tr]; norm_num,
    by rw [htqcqp_u0]; simp only [I2, htrZ]; norm_num⟩

/-- Dimension consistency remark for Proposition 1 (Section 3, `main.tex:273`): when `n ≠ q`
(here `n = 2`, `q = 1`), `combinedNoiseCov` uses `(C * H)ᵀ` of size `1 × 1` matching
`covMatrix μ (combinedNoise μ C w ε)`, whereas `H * C` has size `2 × 2`. -/
theorem prop1_combined_cov_dimension_remark :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 1) ℝ) (E : Matrix (Fin 1) (Fin 1) ℝ)
      (w : Ω → Fin 2 → ℝ) (ε : Ω → Fin 1 → ℝ),
      H ≠ 0 ∧
      covMatrix μ w = W ∧ crossCovMatrix μ w ε = H ∧ covMatrix μ ε = E ∧
      covMatrix μ (combinedNoise μ C w ε) = combinedNoiseCov C W H E ∧
      (combinedNoiseCov C W H E) 0 0 = 9 ∧
      (H * C) 0 0 = 2 ∧ (H * C) 1 1 = 0 := by
  let _ : MeasurableSpace Bool := ⊤
  let μB : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hμB : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp only [μB, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have heval : ∀ f : Bool → ℝ, ∫ b, f b ∂μB = (1 / 2 : ℝ) * (f true + f false) := fun f ↦ by
    simp only [μB, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 1
  let w : Bool → Fin 2 → ℝ := fun b i ↦ if i = 0 then (if b then 1 else -1) else 0
  let ε : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
  have hw0 : vecMean μB w = 0 := by
    ext i; rw [vecMean_apply Integrable.of_finite i, heval]; fin_cases i <;> simp [w]
  have hε0 : vecMean μB ε = 0 := by
    ext i; rw [vecMean_apply Integrable.of_finite i, heval]; simp [ε]
  let W := covMatrix μB w
  let H := crossCovMatrix μB w ε
  let E := covMatrix μB ε
  have hH_val : H = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
    ext i j
    rw [Matrix.of_apply]
    simp only [H, crossCovMatrix_apply, centeredVec_of_vecMean_eq_zero hw0,
      centeredVec_of_vecMean_eq_zero hε0, heval]
    fin_cases i <;> simp [w, ε]; norm_num
  have hW_val : W = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j
    rw [Matrix.of_apply]
    simp only [W, covMatrix_apply, centeredVec_of_vecMean_eq_zero hw0, heval]
    fin_cases i <;> fin_cases j <;> simp [w]; norm_num
  have hE_val : E = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [E, covMatrix_apply, centeredVec_of_vecMean_eq_zero hε0, heval, ε]; norm_num
  have hcomb : covMatrix μB (combinedNoise μB C w ε) = combinedNoiseCov C W H E :=
    covMatrix_combinedNoise_eq μB C (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
      (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
        ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
  have h00 : (combinedNoiseCov C W H E) 0 0 = 9 := by
    rw [combinedNoiseCov_def, hW_val, hH_val, hE_val]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two]
    simp [C]
    norm_num
  have hHC00 : (H * C) 0 0 = 2 := by
    rw [hH_val]; simp [C, Matrix.mul_apply]
  have hHC11 : (H * C) 1 1 = 0 := by
    rw [hH_val]; simp [C, Matrix.mul_apply]
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have := congrFun (congrFun h0 0) 0; rw [hH_val] at this; simp at this
  exact ⟨Bool, ⊤, μB, hμB, C, W, H, E, w, ε, hH_ne, rfl, rfl, rfl, hcomb, h00, hHC00, hHC11⟩

private def skew3 : Fin 3 → Fin 2 → ℝ := fun i j ↦
  if i = 0 then (if j = 0 then 2 else 0)
  else if i = 1 then (if j = 0 then -1 else 1)
  else (if j = 0 then -1 else -1)

/-- Concrete non-degenerate intended-domain witness on `Fin 3 × Fin 3` with `N = 2`, skewed
correlated `Fin 2` noise (`Mw ≠ 0`, `M ≠ 0`, `H ≠ 0`, `mw > 0`, `mwε > 0`, `w̄ ≠ 0`, `ε̄ ≠ 0`),
feedback control `u`, positive definite `Q_{μ_{s,o}}`, and joint satisfaction of Proposition 1 and
Lemma 1. -/
theorem exists_nondegenerate_tqcqp_witness :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B C Q R Qs Qo : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w ε u : ℕ → Ω → Fin 2 → ℝ)
      (wbar εbar : Fin 2 → ℝ) (W H E P : Matrix (Fin 2) (Fin 2) ℝ)
      (Mw : Fin 2 → ℝ) (mw : ℝ) (M : Fin 2 → ℝ) (mwε : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ)
      (εs εo μs μo : ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ Q.PosSemidef ∧ R.PosDef ∧ Qs.IsSymm ∧ Qo.IsSymm ∧
      W ≠ 0 ∧ H ≠ 0 ∧ E ≠ 0 ∧ wbar ≠ 0 ∧ εbar ≠ 0 ∧ Mw ≠ 0 ∧ M ≠ 0 ∧ 0 < mw ∧ 0 < mwε ∧
      0 < μs ∧ 0 < μo ∧
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (ε t)) ∧
      MemLp x₀ 2 μ ∧ (∀ t ∈ Set.Icc 1 2, HasFiniteFourthMoment μ (w t)) ∧
      (∀ t ∈ Set.Icc 1 2, HasFiniteFourthMoment μ (ε t)) ∧
      IsNoiseProcessIndependent μ x₀ w ε ∧
      IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u 2 ∧
      (∀ t ∈ Set.Icc 1 2, vecMean μ (w t) = wbar) ∧
      (∀ t ∈ Set.Icc 1 2, vecMean μ (ε t) = εbar) ∧
      (∀ t ∈ Set.Icc 1 2, covMatrix μ (w t) = W) ∧
      (∀ t ∈ Set.Icc 1 2, covMatrix μ (ε t) = E) ∧
      (∀ t ∈ Set.Icc 1 2, crossCovMatrix μ (w t) (ε t) = H) ∧
      P = combinedNoiseCov C W H E ∧
      (∀ t ∈ Set.Icc 1 2, thirdMomentVec μ Qs (w t) = Mw) ∧
      (∀ t ∈ Set.Icc 1 2, fourthCentralQuad μ Qs (w t) = mw) ∧
      (∀ t ∈ Set.Icc 1 2, combinedThirdMomentVec μ C Qo (w t) (ε t) = M) ∧
      (∀ t ∈ Set.Icc 1 2, combinedFourthCentralQuad μ C Qo (w t) (ε t) = mwε) ∧
      (∀ t ∈ Set.Icc 1 2, zetaSecondMoment μ C (w t) (ε t) = Z) ∧
      (inflatedStateWeight Q Qs Qo C W P μs μo).PosSemidef ∧
      stateRiskCost μ (extFiltration (stateProcess A B x₀ w u)
        (outputProcess C (stateProcess A B x₀ w u) ε) u) Qs (stateProcess A B x₀ w u) 2 =
        tqcqpStateConstraint μ Qs W Mw (stateProcess A B x₀ w u) 2 +
          2 * mw - 8 * (Qs * W * Qs * W).trace ∧
      outputRiskCost μ (extFiltration (stateProcess A B x₀ w u)
        (outputProcess C (stateProcess A B x₀ w u) ε) u) Qo
        (outputProcess C (stateProcess A B x₀ w u) ε) 2 =
        tqcqpOutputConstraint μ Qo C P M εbar (stateProcess A B x₀ w u) 2 +
          2 * mwε + 8 * (εbar ⬝ᵥ (Qo *ᵥ M)) -
          16 * (Cᵀ * Qo * P * Qo * C * W).trace + 8 * (Qo * P * Qo * Z).trace ∧
      variationalLagrangian
        (fun u' ↦ lqCost μ Q R (stateProcess A B x₀ w u') u' 2)
        (fun u' ↦ tqcqpStateConstraint μ Qs W Mw (stateProcess A B x₀ w u') 2)
        (fun u' ↦ tqcqpOutputConstraint μ Qo C P M εbar (stateProcess A B x₀ w u') 2)
        (tqcqpStateThreshold εs mw Qs W 2) (tqcqpOutputThreshold εo mwε Qo P C W Z M εbar 2)
        u μs μo =
        (∫ ω, (dpTerminalCost (inflatedStateWeight Q Qs Qo C W P μs μo)
          (riskLinearWeight Qs Qo C P Mw M εbar μs μo) (stateProcess A B x₀ w u 2 ω) +
          ∑ t ∈ Finset.range 2, dpStageCost (inflatedStateWeight Q Qs Qo C W P μs μo)
            (riskLinearWeight Qs Qo C P Mw M εbar μs μo) R
            (stateProcess A B x₀ w u t ω) (u t ω) +
          dpInitialAdjust Q (inflatedStateWeight Q Qs Qo C W P μs μo)
            (riskLinearWeight Qs Qo C P Mw M εbar μs μo) (stateProcess A B x₀ w u 0 ω)) ∂μ) +
        (-μs * tqcqpStateThreshold εs mw Qs W 2 -
          μo * tqcqpOutputThreshold εo mwε Qo P C W Z M εbar 2) := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  have : IsProbabilityMeasure uniformFin3 := isProb_uniformFin3
  let μ : Measure (Fin 3 × Fin 3) := uniformFin3.prod uniformFin3
  have : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Qs : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Qo : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x₀ : Fin 3 × Fin 3 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let wbar : Fin 2 → ℝ := ![1, 0]
  let εbar : Fin 2 → ℝ := ![0, 1]
  let wBase : Fin 3 → Fin 2 → ℝ := fun i ↦ wbar + skew3 i
  let εBase : Fin 3 → Fin 2 → ℝ := fun i ↦ εbar + (1 / 2 : ℝ) • skew3 i
  let w : ℕ → Fin 3 × Fin 3 → Fin 2 → ℝ := fun t ω ↦
    if t = 1 then wBase ω.1 else if t = 2 then wBase ω.2 else 0
  let ε : ℕ → Fin 3 × Fin 3 → Fin 2 → ℝ := fun t ω ↦
    if t = 1 then εBase ω.1 else if t = 2 then εBase ω.2 else 0
  let u₀_val : Fin 2 → ℝ := ![1, 0]
  let u : ℕ → Fin 3 × Fin 3 → Fin 2 → ℝ := fun t ω ↦
    if t = 0 then u₀_val
    else if t = 1 then (1 / 2 : ℝ) • (C *ᵥ (A *ᵥ x₀ ω + B *ᵥ u₀_val + w 1 ω) + ε 1 ω)
    else 0
  have hind : IsNoiseProcessIndependent μ x₀ w ε := by
    rw [isNoiseProcessIndependent_iff]
    have hprod_indep : ProbabilityTheory.IndepFun (Prod.fst : Fin 3 × Fin 3 → Fin 3) Prod.snd μ :=
      ProbabilityTheory.indepFun_prod measurable_id measurable_id
    have hind_σ := (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp hprod_indep
    refine iIndep_option_two_steps hind_σ _ ?_ ?_ fun k hk1 hk2 ↦ ?_
    · change MeasurableSpace.comap ((fun i ↦ (wBase i, εBase i)) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    · change MeasurableSpace.comap (fun ω : Fin 3 × Fin 3 ↦ (w 2 ω, ε 2 ω)) inferInstance ≤ _
      rw [show (fun ω : Fin 3 × Fin 3 ↦ (w 2 ω, ε 2 ω)) =
        (fun i ↦ (wBase i, εBase i)) ∘ Prod.snd from by ext ω <;> simp [w, ε],
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    · cases k with
      | none => exact comap_const_eq_bot _
      | some t =>
        have ht1 : t ≠ 1 := fun h ↦ hk1 (congrArg some h)
        have ht2 : t ≠ 2 := fun h ↦ hk2 (congrArg some h)
        change MeasurableSpace.comap (fun ω : Fin 3 × Fin 3 ↦ (w t ω, ε t ω)) inferInstance = ⊥
        rw [show (fun ω : Fin 3 × Fin 3 ↦ (w t ω, ε t ω)) = fun _ ↦ (0, 0) from by
          ext ω <;> simp [w, ε, ht1, ht2]]
        exact comap_const_eq_bot _
  have hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u 2 := by
    intro t ht
    have hL2 : MemLp (u t) 2 μ :=
      (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
        ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · refine ⟨?_, hL2⟩
      have hu0 : u 0 = fun _ ↦ u₀_val := by ext ω i; simp [u]
      rw [hu0]; exact stronglyMeasurable_const
    · refine ⟨?_, hL2⟩
      have hu1_eq : u 1 = fun ω ↦ (1 / 2 : ℝ) •
          outputProcess C (stateProcess A B x₀ w u) ε 1 ω := by
        ext ω i; simp [u, outputProcess_apply, stateProcess_succ]; ring
      rw [hu1_eq]
      exact (stronglyMeasurable_obsFiltration_output _ u le_rfl).const_smul (1 / 2 : ℝ)
  have hf3_eval : ∀ g : Fin 3 × Fin 3 → ℝ, ∫ ω, g ω ∂μ =
      (1 / 9 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, g (a, b) := fun g ↦ by
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformFin3, Fin.sum_univ_three]
    ring
  have hf_fst : ∀ g : Fin 3 → ℝ, ∫ ω : Fin 3 × Fin 3, g ω.1 ∂μ = ∫ a : Fin 3, g a ∂uniformFin3 :=
    fun g ↦ by
      rw [hf3_eval, integral_uniformFin3]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, Fin.sum_univ_three]
      ring
  have hf_snd : ∀ g : Fin 3 → ℝ, ∫ ω : Fin 3 × Fin 3, g ω.2 ∂μ = ∫ b : Fin 3, g b ∂uniformFin3 :=
    fun g ↦ by
      rw [hf3_eval, integral_uniformFin3]
      simp only [Fin.sum_univ_three]
      ring
  have hskew_mean : ∀ j, ∫ a, skew3 a j ∂uniformFin3 = 0 := fun j ↦ by
    rw [integral_uniformFin3]; fin_cases j <;> simp [skew3]; norm_num
  have hw1_pt : ∀ ω : Fin 3 × Fin 3, w 1 ω = wBase ω.1 := fun ω ↦ by ext i; simp [w]
  have hw2_pt : ∀ ω : Fin 3 × Fin 3, w 2 ω = wBase ω.2 := fun ω ↦ by ext i; simp [w]
  have hε1_pt : ∀ ω : Fin 3 × Fin 3, ε 1 ω = εBase ω.1 := fun ω ↦ by ext i; simp [ε]
  have hε2_pt : ∀ ω : Fin 3 × Fin 3, ε 2 ω = εBase ω.2 := fun ω ↦ by ext i; simp [ε]
  have hw_mean : ∀ t ∈ Set.Icc 1 2, vecMean μ (w t) = wbar := fun t ht ↦ by
    ext j; rw [vecMean_apply Integrable.of_finite j]
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · simp_rw [hw1_pt]
      rw [hf_fst (fun a ↦ wBase a j),
        show (fun a ↦ wBase a j) = fun a ↦ wbar j + skew3 a j from rfl,
        integral_add (integrable_const _) Integrable.of_finite, integral_const, hskew_mean j]
      simp
    · simp_rw [hw2_pt]
      rw [hf_snd (fun b ↦ wBase b j),
        show (fun b ↦ wBase b j) = fun b ↦ wbar j + skew3 b j from rfl,
        integral_add (integrable_const _) Integrable.of_finite, integral_const, hskew_mean j]
      simp
  have hε_mean : ∀ t ∈ Set.Icc 1 2, vecMean μ (ε t) = εbar := fun t ht ↦ by
    ext j; rw [vecMean_apply Integrable.of_finite j]
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · simp_rw [hε1_pt]
      rw [hf_fst (fun a ↦ εBase a j),
        show (fun a ↦ εBase a j) = fun a ↦ εbar j + (1 / 2 : ℝ) * skew3 a j from rfl,
        integral_add (integrable_const _) Integrable.of_finite, integral_const, integral_const_mul,
        hskew_mean j]
      simp
    · simp_rw [hε2_pt]
      rw [hf_snd (fun b ↦ εBase b j),
        show (fun b ↦ εBase b j) = fun b ↦ εbar j + (1 / 2 : ℝ) * skew3 b j from rfl,
        integral_add (integrable_const _) Integrable.of_finite, integral_const, integral_const_mul,
        hskew_mean j]
      simp
  let W := covMatrix μ (w 1)
  let H := crossCovMatrix μ (w 1) (ε 1)
  let E := covMatrix μ (ε 1)
  let P := combinedNoiseCov C W H E
  let Mw := thirdMomentVec μ Qs (w 1)
  let mw := fourthCentralQuad μ Qs (w 1)
  let M := combinedThirdMomentVec μ C Qo (w 1) (ε 1)
  let mwε := combinedFourthCentralQuad μ C Qo (w 1) (ε 1)
  let Z := zetaSecondMoment μ C (w 1) (ε 1)
  have hw_cov : ∀ t ∈ Set.Icc 1 2, covMatrix μ (w t) = W := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · ext i j
      simp only [W, covMatrix_apply, centeredVec_def, hw_mean 1 (by simp), hw_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt]
      have h1 := hf_fst (fun a ↦ (wBase a - wbar) i * (wBase a - wbar) j)
      have h2 := hf_snd (fun b ↦ (wBase b - wbar) i * (wBase b - wbar) j)
      exact h2.trans h1.symm
  have hε_cov : ∀ t ∈ Set.Icc 1 2, covMatrix μ (ε t) = E := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · ext i j
      simp only [E, covMatrix_apply, centeredVec_def, hε_mean 1 (by simp), hε_mean 2 (by simp)]
      simp_rw [hε1_pt, hε2_pt]
      have h1 := hf_fst (fun a ↦ (εBase a - εbar) i * (εBase a - εbar) j)
      have h2 := hf_snd (fun b ↦ (εBase b - εbar) i * (εBase b - εbar) j)
      exact h2.trans h1.symm
  have hwε_cross : ∀ t ∈ Set.Icc 1 2, crossCovMatrix μ (w t) (ε t) = H := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · ext i j
      simp only [H, crossCovMatrix_apply, centeredVec_def, hw_mean 1 (by simp),
        hw_mean 2 (by simp), hε_mean 1 (by simp), hε_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt, hε1_pt, hε2_pt]
      have h1 := hf_fst (fun a ↦ (wBase a - wbar) i * (εBase a - εbar) j)
      have h2 := hf_snd (fun b ↦ (wBase b - wbar) i * (εBase b - εbar) j)
      exact h2.trans h1.symm
  have hwL4 : ∀ t ∈ Set.Icc 1 2, HasFiniteFourthMoment μ (w t) := fun _ _ ↦
    hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩
  have hεL4 : ∀ t ∈ Set.Icc 1 2, HasFiniteFourthMoment μ (ε t) := fun _ _ ↦
    hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩
  have hw_third : ∀ t ∈ Set.Icc 1 2, thirdMomentVec μ Qs (w t) = Mw := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · ext i
      dsimp only [Mw]
      rw [thirdMomentVec_apply Qs (hwL4 2 ht) i, thirdMomentVec_apply Qs (hwL4 1 (by simp)) i]
      simp only [centeredVec_def, hw_mean 1 (by simp), hw_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt]
      have h1 := hf_fst (fun a ↦ (wBase a - wbar) i * quadForm Qs (wBase a - wbar))
      have h2 := hf_snd (fun b ↦ (wBase b - wbar) i * quadForm Qs (wBase b - wbar))
      exact h2.trans h1.symm
  have hw_fourth : ∀ t ∈ Set.Icc 1 2, fourthCentralQuad μ Qs (w t) = mw := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · dsimp only [mw]
      rw [fourthCentralQuad_def, fourthCentralQuad_def, hw_cov 2 ht, hw_cov 1 (by simp)]
      simp only [centeredVec_def, hw_mean 1 (by simp), hw_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt]
      have h1 := hf_fst (fun a ↦ (quadForm Qs (wBase a - wbar) - (Qs * W).trace) ^ 2)
      have h2 := hf_snd (fun b ↦ (quadForm Qs (wBase b - wbar) - (Qs * W).trace) ^ 2)
      exact h2.trans h1.symm
  have hp_third : ∀ t ∈ Set.Icc 1 2, combinedThirdMomentVec μ C Qo (w t) (ε t) = M := fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · have hp1L4 : HasFiniteFourthMoment μ (combinedNoise μ C (w 1) (ε 1)) :=
        ((hwL4 1 (by simp)).centeredVec.mulVec C).add (hεL4 1 (by simp)).centeredVec
      have hp2L4 : HasFiniteFourthMoment μ (combinedNoise μ C (w 2) (ε 2)) :=
        ((hwL4 2 ht).centeredVec.mulVec C).add (hεL4 2 ht).centeredVec
      have hp1_0 := vecMean_combinedNoise μ C (hwL4 1 (by simp)).integrable
        (hεL4 1 (by simp)).integrable
      have hp2_0 := vecMean_combinedNoise μ C (hwL4 2 ht).integrable (hεL4 2 ht).integrable
      ext i
      dsimp only [M]
      rw [combinedThirdMomentVec_def, combinedThirdMomentVec_def,
        thirdMomentVec_apply Qo hp2L4 i, thirdMomentVec_apply Qo hp1L4 i,
        centeredVec_of_vecMean_eq_zero hp1_0, centeredVec_of_vecMean_eq_zero hp2_0,
        combinedNoise_def, combinedNoise_def]
      simp only [centeredVec_def, hw_mean 1 (by simp), hw_mean 2 (by simp),
        hε_mean 1 (by simp), hε_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt, hε1_pt, hε2_pt]
      have h1 := hf_fst (fun a ↦ (C *ᵥ (wBase a - wbar) + (εBase a - εbar)) i *
        quadForm Qo (C *ᵥ (wBase a - wbar) + (εBase a - εbar)))
      have h2 := hf_snd (fun b ↦ (C *ᵥ (wBase b - wbar) + (εBase b - εbar)) i *
        quadForm Qo (C *ᵥ (wBase b - wbar) + (εBase b - εbar)))
      exact h2.trans h1.symm
  have hp_fourth : ∀ t ∈ Set.Icc 1 2, combinedFourthCentralQuad μ C Qo (w t) (ε t) = mwε :=
    fun t ht ↦ by
    rcases (by have := ht.1; have := ht.2; omega : t = 1 ∨ t = 2) with rfl | rfl
    · rfl
    · have hp1_0 := vecMean_combinedNoise μ C (hwL4 1 (by simp)).integrable
        (hεL4 1 (by simp)).integrable
      have hp2_0 := vecMean_combinedNoise μ C (hwL4 2 ht).integrable (hεL4 2 ht).integrable
      have hp1_cov : covMatrix μ (combinedNoise μ C (w 1) (ε 1)) = P := by
        rw [covMatrix_combinedNoise_eq μ C (hwL4 1 (by simp)).memLp_two
          (hεL4 1 (by simp)).memLp_two]
      have hp2_cov : covMatrix μ (combinedNoise μ C (w 2) (ε 2)) = P := by
        rw [covMatrix_combinedNoise_eq μ C (hwL4 2 ht).memLp_two (hεL4 2 ht).memLp_two,
          hw_cov 2 ht, hε_cov 2 ht, hwε_cross 2 ht]
      dsimp only [mwε]
      rw [combinedFourthCentralQuad_def, combinedFourthCentralQuad_def,
        fourthCentralQuad_def, fourthCentralQuad_def, hp1_cov, hp2_cov,
        centeredVec_of_vecMean_eq_zero hp1_0, centeredVec_of_vecMean_eq_zero hp2_0,
        combinedNoise_def, combinedNoise_def]
      simp only [centeredVec_def, hw_mean 1 (by simp), hw_mean 2 (by simp),
        hε_mean 1 (by simp), hε_mean 2 (by simp)]
      simp_rw [hw1_pt, hw2_pt, hε1_pt, hε2_pt]
      have h1 := hf_fst (fun a ↦
        (quadForm Qo (C *ᵥ (wBase a - wbar) + (εBase a - εbar)) - (Qo * P).trace) ^ 2)
      have h2 := hf_snd (fun b ↦
        (quadForm Qo (C *ᵥ (wBase b - wbar) + (εBase b - εbar)) - (Qo * P).trace) ^ 2)
      exact h2.trans h1.symm
  have hZ : ∀ t ∈ Set.Icc 1 2, zetaSecondMoment μ C (w t) (ε t) = Z := fun t ht ↦ by
    dsimp only [Z]
    rw [zetaSecondMoment_eq C (hwL4 t ht).memLp_two (ε t), hε_mean t ht, hw_cov t ht]
    rw [zetaSecondMoment_eq C (hwL4 1 (by simp)).memLp_two (ε 1), hε_mean 1 (by simp)]
  have hW_val : W 0 0 = 2 := by
    dsimp only [W]
    rw [covMatrix_apply, centeredVec_def, hw_mean 1 (by simp)]
    simp_rw [hw1_pt]
    have h1 := hf_fst (fun a ↦ (wBase a - wbar) 0 * (wBase a - wbar) 0)
    rw [h1, integral_uniformFin3]
    simp [wBase, skew3]; norm_num
  have hH_val : H 0 0 = 1 := by
    dsimp only [H]
    rw [crossCovMatrix_apply, centeredVec_def, centeredVec_def, hw_mean 1 (by simp),
      hε_mean 1 (by simp)]
    simp_rw [hw1_pt, hε1_pt]
    have h1 := hf_fst (fun a ↦ (wBase a - wbar) 0 * (εBase a - εbar) 0)
    rw [h1, integral_uniformFin3]
    simp [wBase, εBase, skew3]; norm_num
  have hE_val : E 0 0 = 1 / 2 := by
    dsimp only [E]
    rw [covMatrix_apply, centeredVec_def, hε_mean 1 (by simp)]
    simp_rw [hε1_pt]
    have h1 := hf_fst (fun a ↦ (εBase a - εbar) 0 * (εBase a - εbar) 0)
    rw [h1, integral_uniformFin3]
    simp [εBase, skew3]; norm_num
  have hMw_val : Mw 0 = 4 / 3 := by
    dsimp only [Mw]
    rw [thirdMomentVec_apply Qs (hwL4 1 (by simp)) 0, centeredVec_def, hw_mean 1 (by simp)]
    simp_rw [hw1_pt]
    have h1 := hf_fst (fun a ↦ (wBase a - wbar) 0 * quadForm Qs (wBase a - wbar))
    rw [h1, integral_uniformFin3]
    simp [wBase, skew3, Qs, quadForm_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hM_val : M 0 = 9 / 2 := by
    have hp1L4 : HasFiniteFourthMoment μ (combinedNoise μ C (w 1) (ε 1)) :=
      ((hwL4 1 (by simp)).centeredVec.mulVec C).add (hεL4 1 (by simp)).centeredVec
    have hp1_0 := vecMean_combinedNoise μ C (hwL4 1 (by simp)).integrable
      (hεL4 1 (by simp)).integrable
    dsimp only [M]
    rw [combinedThirdMomentVec_def, thirdMomentVec_apply Qo hp1L4 0,
      centeredVec_of_vecMean_eq_zero hp1_0, combinedNoise_def, centeredVec_def, centeredVec_def,
      hw_mean 1 (by simp), hε_mean 1 (by simp)]
    simp_rw [hw1_pt, hε1_pt]
    have h1 := hf_fst (fun a ↦ (C *ᵥ (wBase a - wbar) + (εBase a - εbar)) 0 *
      quadForm Qo (C *ᵥ (wBase a - wbar) + (εBase a - εbar)))
    rw [h1, integral_uniformFin3]
    simp [C, Qo, wBase, εBase, skew3, quadForm_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hmw_pos : 0 < mw := by
    have hW11 : W 1 1 = 2 / 3 := by
      dsimp only [W]
      rw [covMatrix_apply, centeredVec_def, hw_mean 1 (by simp)]
      simp_rw [hw1_pt]
      have h1 := hf_fst (fun a ↦ (wBase a - wbar) 1 * (wBase a - wbar) 1)
      rw [h1, integral_uniformFin3]; simp [wBase, skew3]; norm_num
    have h1 := hf_fst (fun a ↦ (quadForm Qs (wBase a - wbar) - (Qs * W).trace) ^ 2)
    have hmw_eq : mw = ∫ a, (quadForm Qs (wBase a - wbar) - (Qs * W).trace) ^ 2 ∂uniformFin3 := by
      dsimp only [mw]
      rw [fourthCentralQuad_def, centeredVec_def, hw_mean 1 (by simp)]
      simp_rw [hw1_pt]
      exact h1
    rw [hmw_eq, integral_uniformFin3]
    have htr : (Qs * W).trace = 8 / 3 := by
      simp only [Qs, Matrix.one_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hW_val,
        hW11]
      norm_num
    rw [htr]
    simp [wBase, skew3, Qs, quadForm_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hmwε_pos : 0 < mwε := by
    have hp1_0 := vecMean_combinedNoise μ C (hwL4 1 (by simp)).integrable
      (hεL4 1 (by simp)).integrable
    have hp1_cov : covMatrix μ (combinedNoise μ C (w 1) (ε 1)) = P :=
      covMatrix_combinedNoise_eq μ C (hwL4 1 (by simp)).memLp_two (hεL4 1 (by simp)).memLp_two
    have hP00 : P 0 0 = 9 / 2 := by
      simp [P, combinedNoiseCov_def, C, hW_val, hH_val, hE_val]; norm_num
    have hP11 : P 1 1 = 3 / 2 := by
      have hW11 : W 1 1 = 2 / 3 := by
        dsimp only [W]
        rw [covMatrix_apply, centeredVec_def, hw_mean 1 (by simp)]
        simp_rw [hw1_pt]
        have h1 := hf_fst (fun a ↦ (wBase a - wbar) 1 * (wBase a - wbar) 1)
        rw [h1, integral_uniformFin3]; simp [wBase, skew3]; norm_num
      have hH11 : H 1 1 = 1 / 3 := by
        dsimp only [H]
        rw [crossCovMatrix_apply, centeredVec_def, centeredVec_def, hw_mean 1 (by simp),
          hε_mean 1 (by simp)]
        simp_rw [hw1_pt, hε1_pt]
        have h1 := hf_fst (fun a ↦ (wBase a - wbar) 1 * (εBase a - εbar) 1)
        rw [h1, integral_uniformFin3]; simp [wBase, εBase, skew3]; norm_num
      have hE11 : E 1 1 = 1 / 6 := by
        dsimp only [E]
        rw [covMatrix_apply, centeredVec_def, hε_mean 1 (by simp)]
        simp_rw [hε1_pt]
        have h1 := hf_fst (fun a ↦ (εBase a - εbar) 1 * (εBase a - εbar) 1)
        rw [h1, integral_uniformFin3]; simp [εBase, skew3]; norm_num
      simp [P, combinedNoiseCov_def, C, hW11, hH11, hE11]; norm_num
    have htr : (Qo * P).trace = 6 := by
      simp only [Qo, Matrix.one_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hP00,
        hP11]
      norm_num
    have h1 := hf_fst (fun a ↦
      (quadForm Qo (C *ᵥ (wBase a - wbar) + (εBase a - εbar)) - (Qo * P).trace) ^ 2)
    have hmwε_eq : mwε = ∫ a,
        (quadForm Qo (C *ᵥ (wBase a - wbar) + (εBase a - εbar)) - (Qo * P).trace) ^ 2
        ∂uniformFin3 := by
      dsimp only [mwε]
      rw [combinedFourthCentralQuad_def, fourthCentralQuad_def, hp1_cov,
        centeredVec_of_vecMean_eq_zero hp1_0, combinedNoise_def, centeredVec_def,
        centeredVec_def, hw_mean 1 (by simp), hε_mean 1 (by simp)]
      simp_rw [hw1_pt, hε1_pt]
      exact h1
    rw [hmwε_eq, integral_uniformFin3, htr]
    simp [C, Qo, wBase, εBase, skew3, quadForm_def, dotProduct, Matrix.one_mulVec]; norm_num
  have hxL2 := memLp_stateProcess A B C
    (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
    (fun t ht ↦ (hwL4 t ht).memLp_two) hu_adm
  have hs := stateRiskCost_eq_tqcqp A B C Matrix.isSymm_one (measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
    hwL4 hind hu_adm W Mw mw hw_cov hw_third hw_fourth
  have ho := outputRiskCost_eq_tqcqp A B C Matrix.isSymm_one (measurable_of_finite _)
    (fun _ ↦ measurable_of_finite _) (fun _ ↦ measurable_of_finite _)
    (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two
    hwL4 hεL4 hind hu_adm εbar W H E P M mwε Z hε_mean hw_cov hε_cov hwε_cross rfl
    hp_third hp_fourth hZ
  have hlag := variationalLagrangian_eq_dp_form Q Qs Qo C R W P Mw M εbar
    (tqcqpStateThreshold 100 mw Qs W 2) (tqcqpOutputThreshold 100 mwε Qo P C W Z M εbar 2)
    1 2 (stateProcess A B x₀ w) u 2 hxL2 (fun t ht ↦ (hu_adm t ht).2)
  have hQ_psd : Q.PosSemidef := Matrix.PosSemidef.one
  have hR_pd : R.PosDef := Matrix.PosDef.one
  have hW_psd : W.PosSemidef := posSemidef_covMatrix (hwL4 1 (by simp)).memLp_two
  have hP_psd : P.PosSemidef := posSemidef_combinedNoiseCov C
    (hwL4 1 (by simp)).memLp_two (hεL4 1 (by simp)).memLp_two
  have hQμ_psd := posSemidef_inflatedStateWeight (Q := Q) (Qs := Qs) (Qo := Qo) (μs := 1) (μo := 2)
    C hQ_psd Matrix.isSymm_one Matrix.isSymm_one hW_psd hP_psd (by norm_num) (by norm_num)
  have hone_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp at this
  refine ⟨Fin 3 × Fin 3, Prod.instMeasurableSpace, μ, inferInstance, A, B, C, Q, R, Qs, Qo,
    x₀, w, ε, u, wbar, εbar, W, H, E, P, Mw, mw, M, mwε, Z, 100, 100, 1, 2,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp [A] at this,
    hone_ne, hone_ne, hQ_psd, hR_pd, Matrix.isSymm_one, Matrix.isSymm_one,
    fun h ↦ by have := congrFun (congrFun h 0) 0; rw [hW_val] at this; norm_num at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; rw [hH_val] at this; norm_num at this,
    fun h ↦ by have := congrFun (congrFun h 0) 0; rw [hE_val] at this; norm_num at this,
    fun h ↦ by have := congrFun h 0; simp [wbar] at this,
    fun h ↦ by have := congrFun h 1; simp [εbar] at this,
    fun h ↦ by have := congrFun h 0; rw [hMw_val] at this; norm_num at this,
    fun h ↦ by have := congrFun h 0; rw [hM_val] at this; norm_num at this,
    hmw_pos, hmwε_pos, by norm_num, by norm_num,
    measurable_of_finite _, fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    (hasFiniteFourthMoment_iff_integrable_sq_norm.mpr
      ⟨(measurable_of_finite _).aemeasurable, Integrable.of_finite⟩).memLp_two,
    hwL4, hεL4, hind, hu_adm, hw_mean, hε_mean, hw_cov, hε_cov, hwε_cross, rfl,
    hw_third, hw_fourth, hp_third, hp_fourth, hZ, hQμ_psd,
    by rw [hs]; norm_num, by rw [ho]; norm_num, hlag⟩

end DiscrepancyWitnesses

end Papers.arxiv_2204_08548
