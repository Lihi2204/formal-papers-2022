module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Quasi-limiting estimates for periodic absorbed Markov chains", arXiv:2211.02706,
   https://arxiv.org/abs/2211.02706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2211_02706.QuasiLimiting

/-! # Total-Variation Quasi-Limiting Characterization (Remark 4, `\label{rem:QLD}`)

Strengthens Remark 4 (`\label{rem:QLD}`, `note_periodic_2022_10_21.tex` lines 559–601) by proving
the total-variation convergence statements for the conditional distributions
`condLaw P m μ = ((measureAct P m μ) Set.univ)⁻¹ • measureAct P m μ`:

- `thm_QLD_tv_tendsto`: for every probability measure `μ` with
  `∀ i, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))` and
  `0 < ∑ i, μ|_{A_i} P_{t - i} η`, and every residue class `j : Fin t`,
  `tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j) → 0` as `n → ∞`.
- `rem_QLD_tv_convergence_iff`: under the same assumptions, the conditional distributions
  `condLaw P m μ` converge in total variation to a quasi-stationary distribution `νQS` as `m → ∞`
  if and only if `θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η` is independent
  of `i : Fin t` (and in that case the unique limit is `periodicQSD P t ν (θ₀ ^ t)`).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E] {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}

/-- The conditional distribution `ℙ_μ(X_m ∈ · | m < τ_∂) = (μ P_m(E))⁻¹ • (μ P_m)` on `E`. -/
noncomputable def condLaw (P : Kernel E E) (m : ℕ) (μ : Measure E) : Measure E :=
  ((measureAct P m μ) Set.univ)⁻¹ • measureAct P m μ

/-- Definitional equality for `condLaw`. -/
theorem condLaw_def (P : Kernel E E) (m : ℕ) (μ : Measure E) :
    condLaw P m μ = ((measureAct P m μ) Set.univ)⁻¹ • measureAct P m μ := by rfl

private theorem integrable_finset_sum_qlc {ι : Type*} (s : Finset ι) (μ : Measure E)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨(hfa.add ih'.1).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha]), ?_⟩
    calc
      ∫ x, (∑ i ∈ insert a s, f i x) ∂μ = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
        simp_rw [Finset.sum_insert ha]
      _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ := integral_add hfa ih'.1
      _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by rw [ih'.2, Finset.sum_insert ha]

private theorem tvDist_le_of_abs_integral_sub_le_qlc (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {B : ℝ}
    (h : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂| ≤ B) :
    tvDist μ₁ μ₂ ≤ B := by
  rw [tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun P ↦ ?_
  let sgn : Subtype (MeasurableSet (α := E)) → ℝ :=
    fun p ↦ if 0 ≤ μ₁.real p.1 - μ₂.real p.1 then 1 else -1
  let f : E → ℝ := fun x ↦ ∑ p ∈ P.parts, p.1.indicator (fun _ ↦ sgn p) x
  have hf_meas : Measurable f :=
    Finset.measurable_sum P.parts fun p _ ↦ measurable_const.indicator p.2
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    by_cases hex : ∃ p ∈ P.parts, x ∈ p.1
    · rcases hex with ⟨p₀, hp₀, hxp₀⟩
      have hsingle : f x = sgn p₀ := by
        dsimp [f]; rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hxp₀ _
        · intro q hq hqp
          refine Set.indicator_of_notMem (fun hxq ↦ ?_) _
          exact Set.disjoint_left.mp
            (P.pairwiseDisjoint_apply (fun _ _ ↦ rfl) rfl hp₀ hq hqp.symm) hxp₀ hxq
        · exact fun hnot ↦ (hnot hp₀).elim
      rw [hsingle]; dsimp [sgn]; split_ifs <;> simp
    · push Not at hex
      rw [show f x = 0 from Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (hex p hp) _,
        abs_zero]
      exact zero_le_one
  have hint : ∀ (ν₀ : Measure E) [IsFiniteMeasure ν₀],
      ∫ x, f x ∂ν₀ = ∑ p ∈ P.parts, sgn p * ν₀.real p.1 := fun ν₀ _ ↦ by
    rw [(integrable_finset_sum_qlc P.parts ν₀
      (fun p : Subtype (MeasurableSet (α := E)) ↦ p.1.indicator (fun _ ↦ sgn p))
      (fun p _ ↦ (integrable_const (sgn p)).indicator p.2)).2]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [integral_indicator p.2, measureReal_def, mul_comm]
  have hdiff : (∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂ =
      ∑ p ∈ P.parts, |μ₁.real p.1 - μ₂.real p.1| := by
    rw [hint μ₁, hint μ₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub]; dsimp [sgn]
    split_ifs with hnonneg
    · rw [one_mul, abs_of_nonneg hnonneg]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hnonneg)]
  rw [← hdiff]
  exact (le_abs_self _).trans (h f hf_meas hf_bdd)

private theorem isFiniteMeasure_condLaw (hP : IsSubMarkovKernel P) (m : ℕ) (μ : Measure E)
    [IsFiniteMeasure μ] : IsFiniteMeasure (condLaw P m μ) := by
  have : IsFiniteMeasure (measureAct P m μ) := hP.isFiniteMeasure_measureAct m μ
  constructor
  rw [condLaw_def, smul_apply, smul_eq_mul]
  by_cases h0 : (measureAct P m μ) Set.univ = 0
  · rw [h0, mul_zero]; exact ENNReal.zero_lt_top
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]; exact ENNReal.one_lt_top

private theorem integral_measureAct_of_bdd_qlc (hP : IsSubMarkovKernel P) (m : ℕ) (μ : Measure E)
    [IsFiniteMeasure μ] {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂(measureAct P m μ) = measureSemigrpPair P m μ f := by
  have : IsFiniteMeasure (measureAct P m μ) := hP.isFiniteMeasure_measureAct m μ
  have hInt : Integrable f (measureAct P m μ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall hf_bdd)
  exact (measureSemigrpPair_eq_integral_measureAct m μ hInt).symm

private theorem integral_condLaw_eq_condSemigrpPair
    (hP : IsSubMarkovKernel P) (m : ℕ) {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂(condLaw P m μ) = condSemigrpPair P m μ f := by
  have : IsFiniteMeasure (measureAct P m μ) := hP.isFiniteMeasure_measureAct m μ
  have huniv_eq : (measureAct P m μ).real Set.univ = measureSemigrpPair P m μ (fun _ ↦ (1 : ℝ)) :=
    (hP.measureSemigrpPair_const_one m μ).symm
  have hpair_f : ∫ x, f x ∂(measureAct P m μ) = measureSemigrpPair P m μ f :=
    integral_measureAct_of_bdd_qlc hP m μ hf_meas hf_bdd
  rw [condLaw_def, condSemigrpPair_def, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, huniv_eq, smul_eq_mul, hpair_f, inv_mul_eq_div]

private theorem integral_periodicLimitMeasure_eq_periodicLimitPair
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {μ : Measure E}
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)
    (j : Fin t) {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    ∫ x, f x ∂(periodicLimitMeasure P t A η ν μ j) = periodicLimitPair P t A η ν μ j f := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  have hP := hQ.periodic.subMarkov
  let w : Fin t → ℝ := fun i ↦ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  have hw_nn : ∀ i : Fin t, 0 ≤ w i := fun i ↦ by
    dsimp [w]; rw [measureSemigrpPair_def]; exact integral_nonneg (semigrpOp_nonneg _ hQ.eta_nonneg)
  have hD_pos : 0 < ∑ i : Fin t, w i * (measureAct P (i.1 + j.1) ν).real Set.univ := by
    have hlow : ∀ i : Fin t, 0 < (measureAct P (i.1 + j.1) ν).real Set.univ := fun i ↦ by
      rw [← hP.measureSemigrpPair_const_one]
      have hle : i.1 + j.1 ≤ 2 * t := by have := i.2; have := j.2; omega
      have hact_le : measureSemigrpPair P (2 * t) ν (fun _ ↦ (1 : ℝ)) ≤
          measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) := by
        rw [measureSemigrpPair_def, measureSemigrpPair_def]
        exact integral_mono
          (Integrable.of_bound
            (measurable_semigrpOp P (2 * t) measurable_const).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ (fun _ ↦ zero_le_one) x)]
              exact hP.semigrpOp_const_one_le_one _ x))
          (Integrable.of_bound
            (measurable_semigrpOp P (i.1 + j.1) measurable_const).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ (fun _ ↦ zero_le_one) x)]
              exact hP.semigrpOp_const_one_le_one _ x))
          fun x ↦ hP.semigrpOp_const_one_anti hle x
      have h2t : 0 < measureSemigrpPair P (2 * t) ν (fun _ ↦ (1 : ℝ)) := by
        rw [hP.measureSemigrpPair_const_one, hQ.measureAct_mul_t_nu 2, measureReal_def, smul_apply,
          smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ (θ₀ ^ t) ^ 2), measure_univ,
          ENNReal.toReal_one, mul_one]
        exact pow_pos (pow_pos hQ.theta0_pos t) 2
      exact h2t.trans_le hact_le
    rcases (by
      by_contra! hle
      exact not_le_of_gt hEta_pos (Finset.sum_nonpos fun i _ ↦ hle i) :
      ∃ i₀ : Fin t, 0 < w i₀) with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le (mul_pos hi₀ (hlow i₀))
      (Finset.single_le_sum (f := fun i : Fin t ↦ w i * (measureAct P (i.1 + j.1) ν).real Set.univ)
        (fun i _ ↦ mul_nonneg (hw_nn i) (hlow i).le) (Finset.mem_univ i₀))
  have hInt_i : ∀ i : Fin t,
      Integrable f (ENNReal.ofReal (w i) • measureAct P (i.1 + j.1) ν) := fun i ↦ by
    have : IsFiniteMeasure (measureAct P (i.1 + j.1) ν) := hP.isFiniteMeasure_measureAct _ ν
    exact (Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Eventually.of_forall hf_bdd)).smul_measure ENNReal.ofReal_ne_top
  have hsum_int : ∀ (s : Finset (Fin t)),
      Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • measureAct P (i.1 + j.1) ν) ∧
        ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • measureAct P (i.1 + j.1) ν) =
          ∑ i ∈ s, w i * measureSemigrpPair P (i.1 + j.1) ν f := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨(hInt_i a).add_measure ih.1, ?_⟩
      rw [integral_add_measure (hInt_i a) ih.1, ih.2, integral_smul_measure,
        ENNReal.toReal_ofReal (hw_nn a), smul_eq_mul,
        integral_measureAct_of_bdd_qlc hP (a.1 + j.1) ν hf_meas hf_bdd]
  rw [periodicLimitMeasure_def, periodicLimitPair_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hD_pos.le), smul_eq_mul, (hsum_int Finset.univ).2,
    inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hP.measureSemigrpPair_const_one]

private theorem isProbabilityMeasure_periodicLimitMeasure
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {μ : Measure E}
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)
    (j : Fin t) : IsProbabilityMeasure (periodicLimitMeasure P t A η ν μ j) := by
  have h1 := integral_periodicLimitMeasure_eq_periodicLimitPair hQ hEta_pos j
    (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by simp)
  have hpair1 : periodicLimitPair P t A η ν μ j (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [periodicLimitPair_def]
    have hD_pos : 0 < ∑ i : Fin t,
        measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
          measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) := by
      have : IsProbabilityMeasure ν := hQ.isProb_nu
      have hP := hQ.periodic.subMarkov
      have hw_nn : ∀ i : Fin t,
          0 ≤ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η := fun i ↦ by
        rw [measureSemigrpPair_def]; exact integral_nonneg (semigrpOp_nonneg _ hQ.eta_nonneg)
      have hlow : ∀ i : Fin t,
          0 < measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)) := fun i ↦ by
        have hle : i.1 + j.1 ≤ 2 * t := by have := i.2; have := j.2; omega
        have h2t : 0 < measureSemigrpPair P (2 * t) ν (fun _ ↦ (1 : ℝ)) := by
          rw [hP.measureSemigrpPair_const_one, hQ.measureAct_mul_t_nu 2, measureReal_def,
            smul_apply, smul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity : 0 ≤ (θ₀ ^ t) ^ 2), measure_univ,
            ENNReal.toReal_one, mul_one]
          exact pow_pos (pow_pos hQ.theta0_pos t) 2
        refine h2t.trans_le ?_
        rw [measureSemigrpPair_def, measureSemigrpPair_def]
        exact integral_mono
          (Integrable.of_bound
            (measurable_semigrpOp P (2 * t) measurable_const).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ (fun _ ↦ zero_le_one) x)]
              exact hP.semigrpOp_const_one_le_one _ x))
          (Integrable.of_bound
            (measurable_semigrpOp P (i.1 + j.1) measurable_const).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (semigrpOp_nonneg _ (fun _ ↦ zero_le_one) x)]
              exact hP.semigrpOp_const_one_le_one _ x))
          fun x ↦ hP.semigrpOp_const_one_anti hle x
      rcases (by
        by_contra! hle
        exact not_le_of_gt hEta_pos (Finset.sum_nonpos fun i _ ↦ hle i) :
        ∃ i₀ : Fin t, 0 < measureSemigrpPair P (t - i₀.1) (μ.restrict (A i₀)) η) with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (mul_pos hi₀ (hlow i₀))
        (Finset.single_le_sum
          (f := fun i : Fin t ↦ measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
            measureSemigrpPair P (i.1 + j.1) ν (fun _ ↦ (1 : ℝ)))
          (fun i _ ↦ mul_nonneg (hw_nn i) (hlow i).le) (Finset.mem_univ i₀))
    exact div_self hD_pos.ne'
  have hreal1 : (periodicLimitMeasure P t A η ν μ j).real Set.univ = 1 := by
    simpa [hpair1] using h1
  have hne_top : periodicLimitMeasure P t A η ν μ j Set.univ ≠ ⊤ := by
    have : IsProbabilityMeasure ν := hQ.isProb_nu
    have hP := hQ.periodic.subMarkov
    rw [periodicLimitMeasure_def, smul_apply]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hsum_app : ∀ (s : Finset (Fin t)),
        (∑ i ∈ s, ENNReal.ofReal (measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) •
          measureAct P (i.1 + j.1) ν) Set.univ ≠ ⊤ := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have : IsFiniteMeasure (measureAct P (a.1 + j.1) ν) := hP.isFiniteMeasure_measureAct _ ν
        rw [Finset.sum_insert ha, add_apply]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (measure_ne_top _ _), ih⟩
    exact hsum_app Finset.univ
  constructor
  rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, hreal1, ENNReal.ofReal_one]

/-- **Total-Variation Convergence Along Periodic Residue Classes** (from Theorem 3.2):
For every probability measure `μ` satisfying `hIntV` and `hEta_pos`, and every residue class
`j : Fin t`, the conditional laws `condLaw P (n * t + j.1) μ` converge in total variation to
`periodicLimitMeasure P t A η ν μ j` as `n → ∞`. -/
theorem thm_QLD_tv_tendsto
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i)))
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η)
    (j : Fin t) :
    Tendsto (fun n : ℕ ↦
        tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (periodicLimitMeasure P t A η ν μ j) :=
    isProbabilityMeasure_periodicLimitMeasure hQ hEta_pos j
  rcases thm_QLD_periodic_large_n hQ with ⟨C', hC'_nonneg, hlarge⟩
  let S_V : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V
  let S_η : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η
  let cP : ℝ := cPrimeQ t V ν θ₀ C_Q α etaRatioBound
  have hα_zero : Tendsto (fun n : ℕ ↦ α ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le hQ.alpha_lt_one
  have h_hyp_ev : ∀ᶠ n : ℕ in atTop,
      cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η) ≤ 1 / 2 := by
    have hzero : Tendsto (fun n : ℕ ↦ cP * (θ₀ ^ (4 * t))⁻¹ * α ^ n * (S_V / S_η)) atTop (𝓝 0) := by
      simpa using ((hα_zero.const_mul (cP * (θ₀ ^ (4 * t))⁻¹)).mul_const (S_V / S_η))
    exact hzero.eventually (Iic_mem_nhds (by norm_num))
  have h_err_zero : Tendsto (fun n : ℕ ↦ C' * α ^ n * (S_V / S_η)) atTop (𝓝 0) := by
    simpa using ((hα_zero.const_mul C').mul_const (S_V / S_η))
  have hle : ∀ᶠ n : ℕ in atTop,
      tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j) ≤
        C' * α ^ n * (S_V / S_η) := by
    filter_upwards [eventually_ge_atTop 1, h_hyp_ev] with n hn hhyp
    have : IsFiniteMeasure (condLaw P (n * t + j.1) μ) :=
      isFiniteMeasure_condLaw hQ.periodic.subMarkov (n * t + j.1) μ
    refine tvDist_le_of_abs_integral_sub_le_qlc _ _ fun f hf_meas hf_bdd ↦ ?_
    rw [integral_condLaw_eq_condSemigrpPair hQ.periodic.subMarkov (n * t + j.1) hf_meas hf_bdd,
      integral_periodicLimitMeasure_eq_periodicLimitPair hQ hEta_pos j hf_meas hf_bdd]
    exact hlarge μ hIntV hEta_pos n hn hhyp f (hQ.memBV_of_abs_le_one hf_meas hf_bdd) j
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) hle h_err_zero

/-- **Remark 4 (`\label{rem:QLD}`, `note_periodic_2022_10_21.tex` lines 559–601):
Total-Variation Convergence Characterization**:
Under `HasAperiodicQEstimate`, for any probability measure `μ` with
`∀ i, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))` and
`0 < ∑ i, μ|_{A_i} P_{t - i} η`, the conditional distributions `condLaw P m μ` converge in total
variation as `m → ∞` to a quasi-stationary distribution `νQS` (equivalently, to any finite measure)
if and only if `θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η` is independent of
`i : Fin t`. Moreover, whenever convergence holds, the limit is necessarily
`periodicQSD P t ν (θ₀ ^ t)` with survival parameter `θ₀`. -/
theorem rem_QLD_tv_convergence_iff
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i)))
    (hEta_pos : 0 < ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η) :
    (∃ (νQS : Measure E) (θ : ℝ),
        IsQSD P νQS θ ∧ Tendsto (fun m : ℕ ↦ tvDist (condLaw P m μ) νQS) atTop (𝓝 0)) ↔
      (∀ i k : Fin t,
        θ₀ ^ i.1 * measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η =
          θ₀ ^ k.1 * measureSemigrpPair P (t - k.1) (μ.restrict (A k)) η) := by
  have ht : 0 < t := hQ.periodic.period_pos
  have hrem := rem_QLD_characterization hQ hEta_pos
  constructor
  · rintro ⟨νQS, θ, hQSD, htend⟩
    have : IsProbabilityMeasure νQS := hQSD.isProb
    have h_eq_νQS : ∀ j : Fin t, periodicLimitMeasure P t A η ν μ j = νQS := fun j ↦ by
      have : IsProbabilityMeasure (periodicLimitMeasure P t A η ν μ j) :=
        isProbabilityMeasure_periodicLimitMeasure hQ hEta_pos j
      have hsub1 : Tendsto (fun n : ℕ ↦
          tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j)) atTop (𝓝 0) :=
        thm_QLD_tv_tendsto hQ hIntV hEta_pos j
      have hidx : Tendsto (fun n : ℕ ↦ n * t + j.1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
          have : b ≤ n * t := hn.trans (Nat.le_mul_of_pos_right n ht)
          omega⟩
      have hsub2 : Tendsto (fun n : ℕ ↦ tvDist (condLaw P (n * t + j.1) μ) νQS) atTop (𝓝 0) :=
        htend.comp hidx
      have hdist0 : tvDist (periodicLimitMeasure P t A η ν μ j) νQS = 0 := by
        refine le_antisymm ?_ tvDist_nonneg
        have htri : ∀ n : ℕ, tvDist (periodicLimitMeasure P t A η ν μ j) νQS ≤
            tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j) +
              tvDist (condLaw P (n * t + j.1) μ) νQS := fun n ↦ by
          have : IsFiniteMeasure (condLaw P (n * t + j.1) μ) :=
            isFiniteMeasure_condLaw hQ.periodic.subMarkov (n * t + j.1) μ
          rw [tvDist_comm (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j)]
          exact tvDist_triangle _ _ _
        have hsum0 : Tendsto (fun n : ℕ ↦
            tvDist (condLaw P (n * t + j.1) μ) (periodicLimitMeasure P t A η ν μ j) +
              tvDist (condLaw P (n * t + j.1) μ) νQS) atTop (𝓝 0) := by
          simpa using hsub1.add hsub2
        exact ge_of_tendsto hsum0 (Eventually.of_forall htri)
      exact tvDist_eq_zero_iff.mp hdist0
    exact hrem.2.1.mp fun j₁ j₂ ↦ (h_eq_νQS j₁).trans (h_eq_νQS j₂).symm
  · intro hindep
    have hall : ∀ j : Fin t, periodicLimitMeasure P t A η ν μ j = periodicQSD P t ν (θ₀ ^ t) :=
      hrem.1.mp (hrem.2.1.mpr hindep)
    have hQSD : IsQSD P (periodicQSD P t ν (θ₀ ^ t)) θ₀ := by
      have h := (prop_one_to_one_QSD_converse hQ.periodic hQ.isQSDOnA0_nu).1
      have hrpow : (θ₀ ^ t) ^ (t : ℝ)⁻¹ = θ₀ := by
        rw [← Real.rpow_natCast θ₀ t, ← Real.rpow_mul hQ.theta0_pos.le,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht.ne'), Real.rpow_one]
      rwa [hrpow] at h
    refine ⟨periodicQSD P t ν (θ₀ ^ t), θ₀, hQSD, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hN : ∀ j : Fin t, ∃ N : ℕ, ∀ n ≥ N,
        tvDist (condLaw P (n * t + j.1) μ) (periodicQSD P t ν (θ₀ ^ t)) < ε := fun j ↦ by
      have hj := thm_QLD_tv_tendsto hQ hIntV hEta_pos j
      rw [hall j, Metric.tendsto_atTop] at hj
      rcases hj ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn ↦ by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at this⟩
    choose N hN using hN
    let Nmax : ℕ := Finset.univ.sup N
    refine ⟨Nmax * t, fun m hm ↦ ?_⟩
    let j : Fin t := ⟨m % t, Nat.mod_lt m ht⟩
    have hm_eq : (m / t) * t + j.1 = m := by
      dsimp [j]; rw [Nat.mul_comm]; exact Nat.div_add_mod m t
    have hq_ge : N j ≤ m / t :=
      (Finset.le_sup (f := N) (Finset.mem_univ j)).trans ((Nat.le_div_iff_mul_le ht).mpr hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg, ← hm_eq]
    exact hN j (m / t) hq_ge

end Papers.arxiv_2211_02706
