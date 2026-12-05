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


public import Papers.arxiv_2211_02706.Defs
public import Papers.arxiv_2211_02706.QuasiStationary
public import Papers.arxiv_2211_02706.PeriodicSemigroup

/-!
# Quasi-Ergodic Measure, Trajectory Expectations, and Section 6 Bounds

This module formalizes Remark 5 (`\label{rem:QED=proba}`, `quasiErgodicPair`, `rem_QED_is_prob`),
trajectory expectations (`empiricalAvg`, `condEmpiricalExpectation`,
`setIntegral_empiricalAvg_div_eq_condEmpiricalExpectation`), and the semigroup estimates supporting
Theorem 6.1 and Corollary 6.2 of Nicolas Champagnat and Denis Villemonais,
*Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`, Section 6).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]
variable {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}

/-- Integrability and linearity of finite sums of integrable real-valued functions. -/
theorem integrable_and_integral_finset_sum_qe {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hI, hE⟩
    have haI := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨haI.add hI, by rw [integral_add haI hI, hE]⟩

/-! ### Part 1: Remark 5 (`\label{rem:QED=proba}`) and Cyclic Shift Invariance -/

/-- The quasi-ergodic expectation functional
`\nu_{\text{QE}}(f) = \frac{\theta_0^{-t}}{t} \sum_{\ell = 0}^{t - 1} \nu P_\ell(f P_{t-\ell}\eta)`
(Section 6, Theorem 6.1 and Remark 5, lines 816–828). -/
noncomputable def quasiErgodicPair (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) (f : E → ℝ) : ℝ :=
  (θ₀ ^ t)⁻¹ / (t : ℝ) *
    ∑ l ∈ Finset.range t, measureSemigrpPair P l ν (fun y ↦ f y * semigrpOp P (t - l) η y)

/-- Definitional equality for `quasiErgodicPair`. -/
theorem quasiErgodicPair_def (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) (f : E → ℝ) :
    quasiErgodicPair P t θ₀ ν η f =
      (θ₀ ^ t)⁻¹ / (t : ℝ) *
        ∑ l ∈ Finset.range t,
          measureSemigrpPair P l ν (fun y ↦ f y * semigrpOp P (t - l) η y) := by rfl

private theorem finset_sum_measure_apply_qe {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (B : Set E) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem integral_finset_sum_measure_qe {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    {f : E → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) ∧ (∫ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hI, hE⟩
    have haI := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨haI.add_measure hI, by rw [integral_add_measure haI hI, hE]⟩

private theorem measureSemigrpPair_semigrpOp_eta_eq
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {k : ℕ} (hk : k ≤ t) :
    measureSemigrpPair P k ν (semigrpOp P (t - k) η) = θ₀ ^ t := by
  have hadd : k + (t - k) = t := Nat.add_sub_of_le hk
  have hcongr : semigrpOp P k (semigrpOp P (t - k) η) = fun x ↦ θ₀ ^ t * η x := funext fun x ↦ by
    rw [← semigrpOp_add_steps k (t - k) (hadd.symm ▸ hQ.integrable_eta_pow t x), hadd,
      ← qStepOp_one, hQ.qStepOp_one_eta x]
  rw [measureSemigrpPair_def, hcongr, integral_const_mul, hQ.integral_eta_nu, mul_one]

private theorem integrable_semigrpOp_eta_measureAct_nu
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {k : ℕ} (hk : k ≤ t) :
    Integrable (semigrpOp P (t - k) η) (measureAct P k ν) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have hadd : k + (t - k) = t := Nat.add_sub_of_le hk
  have hm := measurable_semigrpOp P (t - k) hQ.measurable_eta
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun y ↦ semigrpOp_nonneg _ hQ.eta_nonneg y),
    measureAct_def, Measure.lintegral_bind (P ^ k).measurable.aemeasurable
      hm.ennreal_ofReal.aemeasurable]
  have hpt : (fun x ↦ ∫⁻ y, ENNReal.ofReal (semigrpOp P (t - k) η y) ∂(P ^ k) x) =
      fun x ↦ ENNReal.ofReal (θ₀ ^ t * η x) := funext fun x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_semigrpOp_of_add k (t - k) (hadd.symm ▸ hQ.integrable_eta_pow t x))
      (Eventually.of_forall fun y ↦ semigrpOp_nonneg _ hQ.eta_nonneg y), ← semigrpOp_def,
      ← semigrpOp_add_steps k (t - k) (hadd.symm ▸ hQ.integrable_eta_pow t x), hadd,
      ← qStepOp_one, hQ.qStepOp_one_eta x]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (hQ.integrable_eta_nu.const_mul (θ₀ ^ t))
    (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg hQ.theta0_pos.le t) (hQ.eta_nonneg x))]
  exact ENNReal.ofReal_lt_top

private theorem integrable_mul_semigrpOp_eta_measureAct_nu
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {k : ℕ} (hk : k ≤ t)
    {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    Integrable (fun y ↦ f y * semigrpOp P (t - k) η y) (measureAct P k ν) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  exact ((integrable_semigrpOp_eta_measureAct_nu hQ hk).const_mul M).mono'
    (hf_meas.mul (measurable_semigrpOp P (t - k) hQ.measurable_eta)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (semigrpOp_nonneg _ hQ.eta_nonneg y)]
      exact mul_le_mul_of_nonneg_right (hf_bdd y) (semigrpOp_nonneg _ hQ.eta_nonneg y))

private theorem integrable_and_integral_periodicComponentMeasure_qe
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {k : ℕ} (hk : k ≤ t)
    {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    Integrable f (periodicComponentMeasure P t θ₀ ν η k) ∧
      (∫ x, f x ∂(periodicComponentMeasure P t θ₀ ν η k)) =
        (θ₀ ^ t)⁻¹ * measureSemigrpPair P k ν (fun y ↦ f y * semigrpOp P (t - k) η y) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have hm := (measurable_semigrpOp P (t - k) hQ.measurable_eta).ennreal_ofReal
  have hlt : ∀ᵐ x ∂(measureAct P k ν), ENNReal.ofReal (semigrpOp P (t - k) η x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hIm := integrable_mul_semigrpOp_eta_measureAct_nu hQ hk hf_meas hf_bdd
  have hcg : (fun x ↦ (ENNReal.ofReal (semigrpOp P (t - k) η x)).toReal • f x) =
      fun y ↦ f y * semigrpOp P (t - k) η y := funext fun y ↦ by
    rw [ENNReal.toReal_ofReal (semigrpOp_nonneg _ hQ.eta_nonneg y), smul_eq_mul, mul_comm]
  refine ⟨by rw [periodicComponentMeasure_def]; exact ((integrable_withDensity_iff_integrable_smul₀'
      hm.aemeasurable hlt).mpr (by rwa [hcg])).smul_measure ENNReal.ofReal_ne_top, by
    rw [periodicComponentMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t)), smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hm hlt, hcg,
      ← measureSemigrpPair_eq_integral_measureAct k ν hIm]⟩

/-- In Remark 5, `\sum_{k=0}^{t-1} \nu P_k(P_{t-k}\eta) = t \theta_0^t`
(`note_periodic_2022_10_21.tex`, line 826). -/
theorem sum_measureSemigrpPair_semigrpOp_eta
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    (∑ k ∈ Finset.range t, measureSemigrpPair P k ν (semigrpOp P (t - k) η)) =
      (t : ℝ) * θ₀ ^ t := by
  rw [Finset.sum_congr rfl fun k hk ↦
      measureSemigrpPair_semigrpOp_eta_eq hQ (Finset.mem_range.mp hk).le,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- In Remark 5, `\nu_{\text{QE}}(\mathbbm{1}_E) = 1` (`note_periodic_2022_10_21.tex`, line 826). -/
theorem quasiErgodicPair_const_one
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    quasiErgodicPair P t θ₀ ν η (fun _ ↦ (1 : ℝ)) = 1 := by
  simp_rw [quasiErgodicPair_def, one_mul, sum_measureSemigrpPair_semigrpOp_eta hQ]
  field_simp [Nat.cast_ne_zero.mpr hQ.periodic.period_pos.ne', pow_ne_zero t hQ.theta0_pos.ne']

/-- The quasi-ergodic measure `quasiErgodicMeasure P t θ₀ ν η` is a probability measure on `E`
(Remark 5, `note_periodic_2022_10_21.tex`, lines 826–828). -/
theorem isProbabilityMeasure_quasiErgodicMeasure
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) := by
  constructor
  rw [quasiErgodicMeasure_def, smul_apply, finset_sum_measure_apply_qe, smul_eq_mul]
  have hcomp : ∀ k ∈ Finset.range t, periodicComponentMeasure P t θ₀ ν η k Set.univ = 1 :=
    fun k hk ↦ by
      have hk_le : k ≤ t := (Finset.mem_range.mp hk).le
      have hInt := integrable_semigrpOp_eta_measureAct_nu hQ hk_le
      rw [periodicComponentMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hInt
          (Eventually.of_forall fun y ↦ semigrpOp_nonneg _ hQ.eta_nonneg y),
        ← measureSemigrpPair_eq_integral_measureAct k ν hInt,
        measureSemigrpPair_semigrpOp_eta_eq hQ hk_le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t)),
        inv_mul_cancel₀ (pow_ne_zero t hQ.theta0_pos.ne'), ENNReal.ofReal_one]
  rw [Finset.sum_congr rfl hcomp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg t)),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hQ.periodic.period_pos.ne'), ENNReal.ofReal_one]

/-- For every bounded measurable function `f : E → ℝ`, integrating `f` against
`quasiErgodicMeasure P t θ₀ ν η` equals `quasiErgodicPair P t θ₀ ν η f`. -/
theorem integral_quasiErgodicMeasure
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂(quasiErgodicMeasure P t θ₀ ν η)) = quasiErgodicPair P t θ₀ ν η f := by
  rw [quasiErgodicMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg t)), smul_eq_mul,
    (integral_finset_sum_measure_qe (Finset.range t)
      (fun k ↦ periodicComponentMeasure P t θ₀ ν η k) fun k hk ↦
        (integrable_and_integral_periodicComponentMeasure_qe hQ
          (Finset.mem_range.mp hk).le hf_meas hf_bdd).1).2,
    Finset.sum_congr rfl fun k hk ↦ (integrable_and_integral_periodicComponentMeasure_qe hQ
      (Finset.mem_range.mp hk).le hf_meas hf_bdd).2,
    ← Finset.mul_sum, quasiErgodicPair_def]; ring

/-- **Remark 5 (`\label{rem:QED=proba}`, `note_periodic_2022_10_21.tex` lines 824–829)**:
Under `HasAperiodicQEstimate`, `\sum_{k=0}^{t-1} \nu P_k(P_{t-k}\eta) = t \theta_0^t`,
`quasiErgodicPair P t θ₀ ν η (fun _ ↦ 1) = 1`, `quasiErgodicMeasure P t θ₀ ν η` is a probability
measure, and its integral on every bounded measurable function `f : E → ℝ` equals
`quasiErgodicPair P t θ₀ ν η f`. -/
theorem rem_QED_is_prob (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ((∑ k ∈ Finset.range t, measureSemigrpPair P k ν (semigrpOp P (t - k) η)) =
      (t : ℝ) * θ₀ ^ t) ∧
    quasiErgodicPair P t θ₀ ν η (fun _ ↦ (1 : ℝ)) = 1 ∧
    IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) ∧
    ∀ (f : E → ℝ), Measurable f → (∃ M : ℝ, ∀ x : E, |f x| ≤ M) →
      (∫ x, f x ∂(quasiErgodicMeasure P t θ₀ ν η)) = quasiErgodicPair P t θ₀ ν η f :=
  ⟨sum_measureSemigrpPair_semigrpOp_eta hQ, quasiErgodicPair_const_one hQ,
    isProbabilityMeasure_quasiErgodicMeasure hQ,
    fun _ hf ⟨_, hM⟩ ↦ integral_quasiErgodicMeasure hQ hf hM⟩

private def cyclicShiftEquiv (hP : IsPeriodicSubMarkov P t A) (i : Fin t) : Fin t ≃ Fin t where
  toFun j := cyclicIndex hP (i.1 + j.1)
  invFun k := cyclicIndex hP (k.1 + (t - i.1))
  left_inv j := by
    ext; rw [val_cyclicIndex, val_cyclicIndex, Nat.mod_add_mod,
      show i.1 + j.1 + (t - i.1) = j.1 + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  right_inv k := by
    ext; rw [val_cyclicIndex, val_cyclicIndex, Nat.add_mod_mod,
      show i.1 + (k.1 + (t - i.1)) = k.1 + t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

private theorem etaStep_term_eq_cyclic
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i j : Fin t)
    {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν
        (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) =
      (θ₀ ^ t)⁻¹ * measureSemigrpPair P ((i.1 + j.1) % t) ν
        (fun y ↦ f y * semigrpOp P (t - (i.1 + j.1) % t) η y) := by
  have hi := i.2; have hj := j.2; have hθ_ne : θ₀ ^ t ≠ 0 := pow_ne_zero t hQ.theta0_pos.ne'
  have hpull : measureSemigrpPair P (i.1 + j.1) ν
      (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) =
      (θ₀ ^ (2 * t - i.1 - j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν
        (fun y ↦ f y * semigrpOp P (2 * t - i.1 - j.1) η y) := by
    rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← semigrpOp_const_mul]
      exact semigrpOp_congr_ae (Eventually.of_forall fun y ↦ by
        change f y * etaStep P θ₀ η _ y = _; rw [etaStep_def]; ring))
  have hpc : (θ₀ ^ (i.1 + j.1))⁻¹ * (θ₀ ^ (2 * t - i.1 - j.1))⁻¹ = (θ₀ ^ t)⁻¹ * (θ₀ ^ t)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add,
      show i.1 + j.1 + (2 * t - i.1 - j.1) = t + t by omega]
  rw [hpull, ← mul_assoc, hpc]
  by_cases hij : i.1 + j.1 < t
  · rw [Nat.mod_eq_of_lt hij]
    have hstep : ∀ y, semigrpOp P (2 * t - i.1 - j.1) η y =
        θ₀ ^ t * semigrpOp P (t - (i.1 + j.1)) η y := fun y ↦ by
      rw [show 2 * t - i.1 - j.1 = (t - (i.1 + j.1)) + t by omega,
        semigrpOp_add_steps (t - (i.1 + j.1)) t (hQ.integrable_eta_pow _ y),
        show semigrpOp P t η = fun z ↦ θ₀ ^ t * η z from
          funext fun z ↦ by rw [← qStepOp_one, hQ.qStepOp_one_eta z], semigrpOp_const_mul]
    have hpm : measureSemigrpPair P (i.1 + j.1) ν
        (fun y ↦ f y * semigrpOp P (2 * t - i.1 - j.1) η y) =
        θ₀ ^ t * measureSemigrpPair P (i.1 + j.1) ν
          (fun y ↦ f y * semigrpOp P (t - (i.1 + j.1)) η y) := by
      rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← semigrpOp_const_mul]
        exact semigrpOp_congr_ae (Eventually.of_forall fun y ↦ by
          change f y * semigrpOp P _ η y = _; rw [hstep y]; ring))
    rw [hpm, mul_assoc (θ₀ ^ t)⁻¹, inv_mul_cancel_left₀ hθ_ne]
  · let k : ℕ := i.1 + j.1 - t
    rw [Nat.mod_eq_sub_mod (not_lt.mp hij), Nat.mod_eq_of_lt (show k < t by dsimp [k]; omega),
      show 2 * t - i.1 - j.1 = t - k by dsimp [k]; omega,
      show i.1 + j.1 = t + k by dsimp [k]; omega]
    have hIk := integrable_mul_semigrpOp_eta_measureAct_nu hQ (by omega : k ≤ t) hf_meas hf_bdd
    have hact : measureAct P (t + k) ν = ENNReal.ofReal (θ₀ ^ t) • measureAct P k ν := by
      rw [← measureAct_add P t k ν, hQ.measureAct_t_nu, measureAct_smul]
    have hItk : Integrable (fun y ↦ f y * semigrpOp P (t - k) η y) (measureAct P (t + k) ν) := by
      rw [hact]; exact hIk.smul_measure ENNReal.ofReal_ne_top
    rw [measureSemigrpPair_eq_integral_measureAct (t + k) ν hItk, hact, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hQ.theta0_pos.le t), smul_eq_mul,
      ← measureSemigrpPair_eq_integral_measureAct k ν hIk,
      mul_assoc (θ₀ ^ t)⁻¹, inv_mul_cancel_left₀ hθ_ne]

/-- **Cyclic shift invariance identity (`note_periodic_2022_10_21.tex` lines 850–856)**:
For every `i : Fin t` and bounded measurable `f : E → ℝ`,
`\sum_{j=0}^{t-1} \theta_0^{-(i+j)} \nu P_{i+j}(f \eta_{2t - i - j})
  = \theta_0^{-t} \sum_{k=0}^{t-1} \nu P_k(f P_{t - k}\eta)`. -/
theorem sum_etaStep_measureSemigrpPair_eq
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t)
    {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    (∑ j : Fin t, (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν
        (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)) =
      (θ₀ ^ t)⁻¹ * ∑ k ∈ Finset.range t,
        measureSemigrpPair P k ν (fun y ↦ f y * semigrpOp P (t - k) η y) := by
  let G : ℕ → ℝ := fun k ↦ measureSemigrpPair P k ν (fun y ↦ f y * semigrpOp P (t - k) η y)
  simp_rw [fun j : Fin t ↦ etaStep_term_eq_cyclic hQ i j hf_meas hf_bdd, ← Finset.mul_sum]
  congr 1; change (∑ j : Fin t, G (cyclicShiftEquiv hQ.periodic i j).1) = _
  rw [Equiv.sum_comp (cyclicShiftEquiv hQ.periodic i) (fun k : Fin t ↦ G k.1),
    Fin.sum_univ_eq_sum_range G t]

/-! ### Part 2: Trajectory Expectations and Theorem 6.1 (`\label{thm:QED-periodic}`) -/

/-- The trajectory empirical average `\frac{1}{N + 1} \sum_{m = 0}^N f(X_m(\omega))` on
`PathSpace E` (with `f(\partial) = 0`, Section 6, line 814). -/
noncomputable def empiricalAvg (f : E → ℝ) (N : ℕ) (ω : PathSpace E) : ℝ :=
  ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1), Option.elim (ω m) 0 f

omit [MeasurableSpace E] in
/-- Definitional equality for `empiricalAvg`. -/
theorem empiricalAvg_def (f : E → ℝ) (N : ℕ) (ω : PathSpace E) :
    empiricalAvg f N ω =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1), Option.elim (ω m) 0 f := by rfl

/-- The semigroup representation of the conditional empirical expectation
`\mathbb{E}_\mu[\frac{1}{N + 1} \sum_{m = 0}^N f(X_m) \mid N < \tau_\partial]`
(Section 6, Theorem 6.1, lines 814–816 & 868–874). -/
noncomputable def condEmpiricalExpectation (P : Kernel E E) (μ : Measure E) (f : E → ℝ)
    (N : ℕ) : ℝ :=
  (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1),
      measureSemigrpPair P m μ (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y)) /
    measureSemigrpPair P N μ (fun _ ↦ (1 : ℝ))

/-- Definitional equality for `condEmpiricalExpectation`. -/
theorem condEmpiricalExpectation_def (P : Kernel E E) (μ : Measure E) (f : E → ℝ) (N : ℕ) :
    condEmpiricalExpectation P μ f N =
      (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1),
          measureSemigrpPair P m μ (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y)) /
        measureSemigrpPair P N μ (fun _ ↦ (1 : ℝ)) := by rfl

/-- Measurability of `Option.elim · 0 f` when `f : E → ℝ` is measurable. -/
theorem measurable_optionElim_zero {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun z : Option E ↦ Option.elim z 0 f) := by rw [Option.measurable_iff]; exact hf

omit [MeasurableSpace E] in
/-- Pointwise bound `|Option.elim z 0 f| ≤ |M|` for `f` bounded by `M`. -/
theorem abs_optionElim_le {f : E → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (z : Option E) :
    |Option.elim z 0 f| ≤ |M| := by
  rcases z with _ | x; · simp
  · exact (hM x).trans (le_abs_self M)

/-- Pointwise bound `|semigrpOp P m f x| ≤ |M|` for sub-Markov `P` and `|f| ≤ M`. -/
theorem abs_semigrpOp_le_of_bdd (hP : IsSubMarkovKernel P) (m : ℕ) {f : E → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) (x : E) :
    |semigrpOp P m f x| ≤ |M| := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  calc |semigrpOp P m f x| ≤ semigrpOp P m (fun y ↦ |f y|) x := abs_semigrpOp_le P m f x
    _ ≤ semigrpOp P m (fun _ ↦ |M|) x := semigrpOp_mono (hP.integrable_of_bdd m x hf_meas
        hf_bdd).norm (hP.integrable_of_bdd m x measurable_const (M := |M|) (fun _ ↦ by simp))
        (fun y ↦ (hf_bdd y).trans (le_abs_self M))
    _ = |M| * semigrpOp P m (fun _ ↦ (1 : ℝ)) x := by
        simpa using semigrpOp_const_mul P m |M| (fun _ ↦ (1 : ℝ)) x
    _ ≤ |M| := by
        simpa using mul_le_mul_of_nonneg_left (hP.semigrpOp_const_one_le_one m x) (abs_nonneg M)

/-- Pointwise bound `|f x * semigrpOp P s 1 x| ≤ 1` when `|f| ≤ 1`. -/
theorem abs_mul_semigrpOp_one_le (hP : IsSubMarkovKernel P) (s : ℕ) {f : E → ℝ}
    (hf_bdd : ∀ x, |f x| ≤ 1) (y : E) :
    |f y * semigrpOp P s (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
  have h1 := semigrpOp_nonneg (P := P) s (fun _ ↦ zero_le_one) y
  rw [abs_mul, abs_of_nonneg h1]
  exact (mul_le_of_le_one_left h1 (hf_bdd y)).trans (hP.semigrpOp_const_one_le_one s y)

/-- Pointwise bound `|semigrpOp P r (f · P_s 1) x| ≤ 1` when `|f| ≤ 1`. -/
theorem abs_semigrpOp_mul_semigrpOp_one_le_one (hP : IsSubMarkovKernel P) (r s : ℕ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) (x : E) :
    |semigrpOp P r (fun y ↦ f y * semigrpOp P s (fun _ ↦ (1 : ℝ)) y) x| ≤ 1 := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  have hm : Measurable (fun y ↦ f y * semigrpOp P s (fun _ ↦ (1 : ℝ)) y) :=
    hf_meas.mul (measurable_semigrpOp P s measurable_const)
  simpa using abs_semigrpOp_le_of_bdd hP r hm (abs_mul_semigrpOp_one_le hP s hf_bdd) x

private theorem setIntegral_lt_tauPartial_eval_self (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] (m : ℕ) {h : E → ℝ} (hh_meas : Measurable h) {M : ℝ}
    (hh_bdd : ∀ x, |h x| ≤ M) :
    (∫ ω in {ω : PathSpace E | (m : ℕ∞) < tauPartial ω},
        Option.elim (ω m) 0 h ∂(probMeasure P hP μ)) = measureSemigrpPair P m μ h := by
  have : IsFiniteMeasure (measureAct P m μ) := hP.isFiniteMeasure_measureAct m μ
  have hI : Integrable h (measureAct P m μ) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable M (Eventually.of_forall hh_bdd)
  have hg := measurable_optionElim_zero hh_meas
  calc _ = ∫ z, Option.elim z 0 h ∂(((probMeasure P hP μ).restrict
            {ω : PathSpace E | (m : ℕ∞) < tauPartial ω}).map (fun ω ↦ ω m)) :=
          (integral_map (f := fun z : Option E ↦ Option.elim z 0 h)
            (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m).aemeasurable
            hg.aestronglyMeasurable).symm
    _ = ∫ z, Option.elim z 0 h ∂((measureAct P m μ).map Option.some) := by
          rw [probMeasure_restrict_lt_tauPartial_map_eval hP μ m]
    _ = ∫ x, h x ∂(measureAct P m μ) :=
          integral_map Option.measurable_some.aemeasurable hg.aestronglyMeasurable
    _ = measureSemigrpPair P m μ h := (measureSemigrpPair_eq_integral_measureAct m μ hI).symm

private theorem integral_prefix_mul_shift_probMeasure (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] (m : ℕ) {φ : (Fin (m + 1) → Option E) → ℝ} (hφ_meas : Measurable φ)
    {M₁ : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ M₁) {ψ : (ℕ → Option E) → ℝ} (hψ_meas : Measurable ψ)
    {M₂ : ℝ} (hψ_bdd : ∀ ω, |ψ ω| ≤ M₂) :
    (∫ ω : ℕ → Option E, φ (fun i : Fin (m + 1) ↦ ω i.1) * ψ ((shift (Option E))^[m] ω)
        ∂(probMeasure P hP μ)) =
      ∫ ω : ℕ → Option E, φ (fun i : Fin (m + 1) ↦ ω i.1) *
        (∫ y, ψ y ∂@markovChainLaw (Option E) _ (Measure.dirac (ω m))
          (extKernel P) hP.isMarkovKernel_extKernel) ∂(probMeasure P hP μ) := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel
  let P_law : Measure (ℕ → Option E) :=
    @markovChainLaw (Option E) _ (μ.map Option.some) (extKernel P) hP.isMarkovKernel_extKernel
  let pre_m : (ℕ → Option E) → (Fin (m + 1) → Option E) := fun ω i ↦ ω i.1
  let sh_m : (ℕ → Option E) → (ℕ → Option E) := (shift (Option E))^[m]
  let K : Kernel (Fin (m + 1) → Option E) (ℕ → Option E) :=
    (extKernel P).markovChainKernel.comap (fun w ↦ w (Fin.last m)) (measurable_pi_apply _)
  have hpre : Measurable pre_m := by fun_prop
  have hsh : Measurable sh_m := measurable_shift_iterate m
  have hjoint : P_law.map (fun ω ↦ (pre_m ω, sh_m ω)) = (P_law.map pre_m) ⊗ₘ K :=
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (μ.map Option.some) (extKernel P) m
  let F : (Fin (m + 1) → Option E) × (ℕ → Option E) → ℝ := fun p ↦ φ p.1 * ψ p.2
  have hF_m : Measurable F := (hφ_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)
  have hF_int : Integrable F ((P_law.map pre_m) ⊗ₘ K) :=
    Integrable.of_bound hF_m.aestronglyMeasurable (|M₁| * |M₂|) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hφ_bdd p.1).trans (le_abs_self M₁))
        ((hψ_bdd p.2).trans (le_abs_self M₂)) (abs_nonneg _) (abs_nonneg _))
  rw [probMeasure_def]
  calc _ = ∫ p, F p ∂(P_law.map (fun ω ↦ (pre_m ω, sh_m ω))) :=
          (integral_map (hpre.prodMk hsh).aemeasurable (hjoint ▸ hF_int.1)).symm
    _ = ∫ p, F p ∂((P_law.map pre_m) ⊗ₘ K) := by rw [hjoint]
    _ = ∫ u, (∫ y, F (u, y) ∂K u) ∂(P_law.map pre_m) := Measure.integral_compProd hF_int
    _ = ∫ ω, (∫ y, F (pre_m ω, y) ∂K (pre_m ω)) ∂P_law :=
          integral_map hpre.aemeasurable hF_int.integral_compProd.1
    _ = _ := by simp [F, integral_const_mul, K, Kernel.comap_apply, pre_m, P_law]

omit [MeasurableSpace E] in
private theorem lt_tauPartial_iff_split (ω : ℕ → Option E) {m N : ℕ} (hmN : m ≤ N) :
    (N : ℕ∞) < tauPartial ω ↔
      (m : ℕ∞) < tauPartial ω ∧ ((N - m : ℕ) : ℕ∞) < tauPartial ((shift (Option E))^[m] ω) := by
  rw [lt_tauPartial_iff, lt_tauPartial_iff, lt_tauPartial_iff]
  refine ⟨fun h ↦ ⟨fun k hkm ↦ h k (hkm.trans hmN), fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ k hkN ↦ ?_⟩
  · rw [shift_iterate_apply]; exact h (j + m) (by omega)
  · by_cases hkm : k ≤ m
    · exact h1 k hkm
    · have h2' := h2 (k - m) (by omega)
      rwa [shift_iterate_apply, Nat.sub_add_cancel (by omega)] at h2'

private theorem setIntegral_lt_tauPartial_prefix_mul_end (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] {k L : ℕ} (hkL : k ≤ L) {Φ : (Fin (k + 1) → Option E) → ℝ}
    (hΦ_meas : Measurable Φ) {M₁ : ℝ} (hΦ_bdd : ∀ u, |Φ u| ≤ M₁)
    {g : E → ℝ} (hg_meas : Measurable g) {M₂ : ℝ} (hg_bdd : ∀ x, |g x| ≤ M₂) :
    (∫ ω in {ω : PathSpace E | (L : ℕ∞) < tauPartial ω},
        Φ (fun i : Fin (k + 1) ↦ ω i.1) * Option.elim (ω L) 0 g ∂(probMeasure P hP μ)) =
      ∫ ω in {ω : PathSpace E | (k : ℕ∞) < tauPartial ω},
        Φ (fun i : Fin (k + 1) ↦ ω i.1) *
          Option.elim (ω k) 0 (semigrpOp P (L - k) g) ∂(probMeasure P hP μ) := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  let T : ℕ → Set (PathSpace E) := fun r ↦ {ω : PathSpace E | (r : ℕ∞) < tauPartial ω}
  let S_k : Set (Fin (k + 1) → Option E) :=
    ⋂ i : Fin (k + 1), (fun u : Fin (k + 1) → Option E ↦ u i) ⁻¹' ({none} : Set (Option E))ᶜ
  have hSk_m : MeasurableSet S_k :=
    MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) Option.measurableSet_none.compl
  let φ : (Fin (k + 1) → Option E) → ℝ := S_k.indicator Φ
  let ψ : (ℕ → Option E) → ℝ := (T (L - k)).indicator (fun y ↦ Option.elim (y (L - k)) 0 g)
  have hmem_Sk : ∀ ω : ℕ → Option E, (fun i : Fin (k + 1) ↦ ω i.1) ∈ S_k ↔ ω ∈ T k := fun ω ↦ by
    simp only [S_k, T, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, lt_tauPartial_iff, Fin.forall_iff, Nat.lt_succ_iff]
  have hφ_b : ∀ u, |φ u| ≤ |M₁| := fun u ↦ by
    dsimp only [φ]; by_cases hu : u ∈ S_k
    · rw [Set.indicator_of_mem hu]; exact (hΦ_bdd u).trans (le_abs_self M₁)
    · rw [Set.indicator_of_notMem hu, abs_zero]; exact abs_nonneg M₁
  have hψ_m : Measurable ψ :=
    ((measurable_optionElim_zero hg_meas).comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) (L - k))).indicator
      (measurableSet_lt_tauPartial (L - k))
  have hψ_b : ∀ y, |ψ y| ≤ |M₂| := fun y ↦ by
    dsimp only [ψ]; by_cases hy : y ∈ T (L - k)
    · rw [Set.indicator_of_mem hy]; exact abs_optionElim_le hg_bdd _
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg M₂
  have hprod : (T L).indicator (fun ω ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) * Option.elim (ω L) 0 g) =
      fun ω : ℕ → Option E ↦ φ (fun i : Fin (k + 1) ↦ ω i.1) * ψ ((shift (Option E))^[k] ω) := by
    ext ω; by_cases hL : ω ∈ T L
    · rcases (lt_tauPartial_iff_split ω hkL).mp hL with ⟨hk, hsh⟩
      dsimp only [φ, ψ]
      rw [Set.indicator_of_mem hL, Set.indicator_of_mem ((hmem_Sk ω).mpr hk),
        Set.indicator_of_mem hsh, shift_iterate_apply, Nat.sub_add_cancel hkL]
    · rw [Set.indicator_of_notMem hL]; by_cases hk : ω ∈ T k
      · dsimp only [ψ]; rw [Set.indicator_of_notMem
          (fun hsh ↦ hL ((lt_tauPartial_iff_split ω hkL).mpr ⟨hk, hsh⟩)), mul_zero]
      · dsimp only [φ]; rw [Set.indicator_of_notMem (fun h ↦ hk ((hmem_Sk ω).mp h)), zero_mul]
  change (∫ ω in T L, Φ (fun i : Fin (k + 1) ↦ ω i.1) * Option.elim (ω L) 0 g
    ∂(probMeasure P hP μ)) = _
  rw [← integral_indicator (measurableSet_lt_tauPartial L), hprod,
    integral_prefix_mul_shift_probMeasure hP μ k (hΦ_meas.indicator hSk_m) hφ_b hψ_m hψ_b]
  have hrhs : (fun ω : ℕ → Option E ↦ φ (fun i : Fin (k + 1) ↦ ω i.1) *
        (∫ y, ψ y ∂@markovChainLaw (Option E) _ (Measure.dirac (ω k))
          (extKernel P) hP.isMarkovKernel_extKernel)) =
      (T k).indicator (fun ω ↦ Φ (fun i : Fin (k + 1) ↦ ω i.1) *
        Option.elim (ω k) 0 (semigrpOp P (L - k) g)) := by
    ext ω; by_cases hk : ω ∈ T k
    · rw [Set.indicator_of_mem hk]; dsimp only [φ]; rw [Set.indicator_of_mem ((hmem_Sk ω).mpr hk)]
      rcases hωk : ω k with _ | x
      · exact (((lt_tauPartial_iff ω k).mp hk k le_rfl) hωk).elim
      · simp only [Option.elim_some]; congr 1
        rw [(probX_def P hP (some x)).symm.trans (probMeasure_dirac P hP x).symm]
        dsimp only [ψ]
        rw [integral_indicator (measurableSet_lt_tauPartial (L - k)),
          setIntegral_lt_tauPartial_eval_self hP (Measure.dirac x) (L - k) hg_meas hg_bdd,
          measureSemigrpPair_def,
          integral_dirac' _ x (measurable_semigrpOp P (L - k) hg_meas).stronglyMeasurable]
    · dsimp only [φ]
      rw [Set.indicator_of_notMem (fun h ↦ hk ((hmem_Sk ω).mp h)), Set.indicator_of_notMem hk,
        zero_mul]
  rw [hrhs, integral_indicator (measurableSet_lt_tauPartial k)]

private theorem setIntegral_lt_tauPartial_mul_eval_end (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] {n m : ℕ} (hnm : n ≤ m) {f g : E → ℝ} (hf_meas : Measurable f)
    {M₁ : ℝ} (hf_bdd : ∀ x, |f x| ≤ M₁) (hg_meas : Measurable g) {M₂ : ℝ}
    (hg_bdd : ∀ x, |g x| ≤ M₂) :
    (∫ ω in {ω : PathSpace E | (m : ℕ∞) < tauPartial ω},
        Option.elim (ω n) 0 f * Option.elim (ω m) 0 g ∂(probMeasure P hP μ)) =
      measureSemigrpPair P n μ (fun x ↦ f x * semigrpOp P (m - n) g x) := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  let Φ : (Fin (n + 1) → Option E) → ℝ := fun u ↦ Option.elim (u (Fin.last n)) 0 f
  have h1 := setIntegral_lt_tauPartial_prefix_mul_end hP μ hnm (Φ := Φ)
    ((measurable_optionElim_zero hf_meas).comp (measurable_pi_apply (Fin.last n)))
    (fun u ↦ abs_optionElim_le hf_bdd _) hg_meas hg_bdd
  have hcg : (fun ω : PathSpace E ↦ Option.elim (ω n) 0 f *
        Option.elim (ω n) 0 (semigrpOp P (m - n) g)) =
      fun ω ↦ Option.elim (ω n) 0 (fun x ↦ f x * semigrpOp P (m - n) g x) :=
    funext fun ω ↦ by rcases ω n with _ | x <;> simp
  have hfg_m : Measurable (fun x ↦ f x * semigrpOp P (m - n) g x) :=
    hf_meas.mul (measurable_semigrpOp P (m - n) hg_meas)
  have hfg_b : ∀ x, |f x * semigrpOp P (m - n) g x| ≤ |M₁| * |M₂| := fun x ↦ by
    rw [abs_mul]; exact mul_le_mul ((hf_bdd x).trans (le_abs_self M₁))
      (abs_semigrpOp_le_of_bdd hP (m - n) hg_meas hg_bdd x) (abs_nonneg _) (abs_nonneg _)
  change (∫ ω : PathSpace E in _, Φ (fun i : Fin (n + 1) ↦ ω i.1) * Option.elim (ω m) 0 g ∂_) = _
  rw [h1]; dsimp only [Φ, Fin.val_last]; rw [hcg]
  exact setIntegral_lt_tauPartial_eval_self hP μ n hfg_m hfg_b

private theorem setIntegral_lt_tauPartial_eval_le (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] {m N : ℕ} (hmN : m ≤ N) {f : E → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
        Option.elim (ω m) 0 f ∂(probMeasure P hP μ)) =
      measureSemigrpPair P m μ (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) := by
  have hcongr : ∀ᵐ ω ∂((probMeasure P hP μ).restrict
      {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}),
      Option.elim (ω m) 0 f = Option.elim (ω m) 0 f * Option.elim (ω N) 0 (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_lt_tauPartial N)] with ω hω
    rcases hωN : ω N with _ | y
    · exact (((lt_tauPartial_iff ω N).mp hω N le_rfl) hωN).elim
    · simp
  rw [integral_congr_ae hcongr]
  exact setIntegral_lt_tauPartial_mul_eval_end hP μ hmN hf_meas hf_bdd measurable_const
    (M₂ := 1) (fun _ ↦ by simp)

/-- Two-time trajectory expectation before absorption `N < τ_∂`. -/
theorem setIntegral_lt_tauPartial_mul_eval_le (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] {n m N : ℕ} (hnm : n ≤ m) (hmN : m ≤ N) {g : E → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1) :
    (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
        Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂(probMeasure P hP μ)) =
      measureSemigrpPair P n μ (fun x ↦ g x * semigrpOp P (m - n)
        (fun y ↦ g y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x) := by
  have : IsFiniteKernel P := hP.isFiniteKernel
  let i_n : Fin (m + 1) := ⟨n, Nat.lt_succ_of_le hnm⟩
  let Φ : (Fin (m + 1) → Option E) → ℝ :=
    fun u ↦ Option.elim (u i_n) 0 g * Option.elim (u (Fin.last m)) 0 g
  have hΦ_m : Measurable Φ :=
    ((measurable_optionElim_zero hg_meas).comp (measurable_pi_apply i_n)).mul
      ((measurable_optionElim_zero hg_meas).comp (measurable_pi_apply (Fin.last m)))
  have hΦ_b : ∀ u, |Φ u| ≤ 1 := fun u ↦ by
    dsimp only [Φ]; rw [abs_mul]
    have hb : ∀ z : Option E, |Option.elim z 0 g| ≤ 1 := fun z ↦ by
      simpa using abs_optionElim_le hg_bdd z
    exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcg1 : ∀ᵐ ω ∂((probMeasure P hP μ).restrict {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}),
      Option.elim (ω n) 0 g * Option.elim (ω m) 0 g =
        Φ (fun i : Fin (m + 1) ↦ ω i.1) * Option.elim (ω N) 0 (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_lt_tauPartial N)] with ω hω
    rcases hωN : ω N with _ | y
    · exact (((lt_tauPartial_iff ω N).mp hω N le_rfl) hωN).elim
    · simp [Φ, i_n]
  rw [integral_congr_ae hcg1, setIntegral_lt_tauPartial_prefix_mul_end hP μ hmN hΦ_m hΦ_b
    measurable_const (M₂ := 1) (fun _ ↦ by simp)]
  have hcg2 : (fun ω : PathSpace E ↦ Φ (fun i : Fin (m + 1) ↦ ω i.1) *
        Option.elim (ω m) 0 (semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)))) =
      fun ω ↦ Option.elim (ω n) 0 g *
        Option.elim (ω m) 0 (fun y ↦ g y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) :=
    funext fun ω ↦ by
      dsimp only [Φ, i_n, Fin.val_last]; rcases ω m with _ | y <;> simp [mul_assoc]
  rw [hcg2]
  exact setIntegral_lt_tauPartial_mul_eval_end hP μ hnm hg_meas hg_bdd
    (hg_meas.mul (measurable_semigrpOp P (N - m) measurable_const))
    (abs_mul_semigrpOp_one_le hP (N - m) hg_bdd)

/-- **Trajectory bridge lemma for `condEmpiricalExpectation`**:
For any finite measure `μ : Measure E` and bounded measurable `f : E → ℝ`, the conditional
trajectory expectation of `empiricalAvg f N` given `{ω | (N : ℕ∞) < tauPartial ω}` under
`probMeasure P hP μ` coincides with `condEmpiricalExpectation P μ f N`. -/
theorem setIntegral_empiricalAvg_div_eq_condEmpiricalExpectation (hP : IsSubMarkovKernel P)
    (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ M) (N : ℕ) :
    (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
        empiricalAvg f N ω ∂(probMeasure P hP μ)) /
      (probMeasure P hP μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω} =
    condEmpiricalExpectation P μ f N := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel
  have : IsFiniteMeasure (probMeasure P hP μ) := by rw [probMeasure_def]; infer_instance
  rw [condEmpiricalExpectation_def]; congr 1
  · simp_rw [empiricalAvg_def]; rw [integral_const_mul]; congr 1
    rw [(integrable_and_integral_finset_sum_qe (Finset.range (N + 1))
      (f := fun m (a : PathSpace E) ↦ Option.elim (a m) 0 f) fun m _ ↦
      Integrable.of_bound ((measurable_optionElim_zero hf_meas).comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m)).aestronglyMeasurable |M|
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_optionElim_le hf_bdd _)).2]
    exact Finset.sum_congr rfl fun m hm ↦
      setIntegral_lt_tauPartial_eval_le hP μ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        hf_meas hf_bdd
  · rw [measureReal_def, probMeasure_lt_tauPartial hP μ N, ← measureReal_def,
      hP.measureSemigrpPair_const_one N μ]

/-! ### Part 2b: Proof of Theorem 6.1 (`\label{thm:QED-periodic}`, `\eqref{eq:QED-periodic}`) -/

/-- `|quasiErgodicPair P t θ₀ ν η f| ≤ 1` when `|f| ≤ 1`. -/
theorem abs_quasiErgodicPair_le_one
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    |quasiErgodicPair P t θ₀ ν η f| ≤ 1 := by
  have : IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) :=
    isProbabilityMeasure_quasiErgodicMeasure hQ
  rw [← integral_quasiErgodicMeasure hQ hf_meas hf_bdd]
  calc |∫ x, f x ∂(quasiErgodicMeasure P t θ₀ ν η)| ≤
          ∫ x, |f x| ∂(quasiErgodicMeasure P t θ₀ ν η) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _x, (1 : ℝ) ∂(quasiErgodicMeasure P t θ₀ ν η) := integral_mono
        (Integrable.of_bound hf_meas.norm.aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by simpa using hf_bdd x)) (integrable_const 1) hf_bdd
    _ = 1 := by simp

/-- `|condEmpiricalExpectation P μ f N| ≤ 1` when `|f| ≤ 1`. -/
theorem abs_condEmpiricalExpectation_le_one (hP : IsSubMarkovKernel P) (μ : Measure E)
    [IsFiniteMeasure μ] {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) (N : ℕ) :
    |condEmpiricalExpectation P μ f N| ≤ 1 := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel
  have : IsFiniteMeasure (probMeasure P hP μ) := by rw [probMeasure_def]; infer_instance
  rw [← setIntegral_empiricalAvg_div_eq_condEmpiricalExpectation hP μ hf_meas hf_bdd N]
  let S : Set (PathSpace E) := {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}
  by_cases hS0 : (probMeasure P hP μ).real S = 0
  · rw [hS0, div_zero, abs_zero]; exact zero_le_one
  · have hS_pos : 0 < (probMeasure P hP μ).real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hS0)
    have havg_m : Measurable (empiricalAvg f N) := by
      unfold empiricalAvg; exact measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        (measurable_optionElim_zero hf_meas).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m))
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have havg_b : ∀ ω : PathSpace E, |empiricalAvg f N ω| ≤ 1 := fun ω ↦ by
      rw [empiricalAvg_def, abs_mul, abs_inv, abs_of_pos hN1_pos, inv_mul_le_iff₀ hN1_pos, mul_one]
      have hterm : ∀ m ∈ Finset.range (N + 1), |Option.elim (ω m) 0 f| ≤ 1 := fun m _ ↦ by
        simpa using abs_optionElim_le hf_bdd (ω m)
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
    rw [abs_div, abs_of_pos hS_pos, div_le_one hS_pos]
    have hnorm : |∫ ω in S, empiricalAvg f N ω ∂(probMeasure P hP μ)| ≤
        ∫ ω in S, |empiricalAvg f N ω| ∂(probMeasure P hP μ) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (empiricalAvg f N)
    exact hnorm.trans ((integral_mono (Integrable.of_bound havg_m.norm.aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by simpa using havg_b ω)) (integrable_const 1)
        havg_b).trans_eq (by simp))

private theorem semigrpOp_eta_le_mul_V_on_A0
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (m : ℕ) {x : E}
    (hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩) :
    semigrpOp P m η x ≤ etaRatioBound * V x := by
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  by_cases hmod : m % t = 0
  · rw [(Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm, ← qStepOp_def,
      hQ.qStepOp_eta (m / t) x]
    exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ (pow_nonneg hQ.theta0_pos.le t)
      (pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one) (n := m / t))
      (hQ.eta_nonneg x)).trans (by rw [one_mul])).trans (hQ.eta_le_mul_V x hx)
  · rw [hQ.periodic.semigrpOp_eq_zero_of_support m i₀ i₀ hx hQ.eta_eq_zero_outside
      (by change 0 ≠ (0 + m) % t; simpa using Ne.symm hmod)]
    exact mul_nonneg hQ.etaRatioBound_nonneg (hQ.V_nonneg x)

/-- Scaled product `B⁻¹ * (f * η_l)` belongs to `memBV` when `|f| ≤ 1`. -/
theorem memBV_mul_etaStep_scaled
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (l : ℕ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    memBV P t A V (fun y ↦ ((θ₀ ^ l)⁻¹ * etaRatioBound)⁻¹ * (f y * etaStep P θ₀ η l y)) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  let B : ℝ := (θ₀ ^ l)⁻¹ * etaRatioBound
  have hB_pos : 0 < B := mul_pos (inv_pos.mpr (pow_pos hQ.theta0_pos l)) hQ.etaRatioBound_pos
  have hηl_m : Measurable (etaStep P θ₀ η l) := by
    rw [funext (etaStep_def P θ₀ η l)]
    exact measurable_const.mul (measurable_semigrpOp P l hQ.measurable_eta)
  have hηl_nn : ∀ y, 0 ≤ etaStep P θ₀ η l y := fun y ↦ by
    rw [etaStep_def]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le l))
      (semigrpOp_nonneg l hQ.eta_nonneg y)
  have hηl_int : ∀ m x, Integrable (etaStep P θ₀ η l) ((P ^ m) x) := fun m x ↦ by
    rw [funext (etaStep_def P θ₀ η l)]
    exact (integrable_semigrpOp_of_add m l (hQ.integrable_eta_pow (m + l) x)).const_mul _
  have hg_m : Measurable (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y)) :=
    measurable_const.mul (hf_meas.mul hηl_m)
  have hg_le : ∀ y, |B⁻¹ * (f y * etaStep P θ₀ η l y)| ≤ B⁻¹ * etaStep P θ₀ η l y := fun y ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hB_pos), abs_of_nonneg (hηl_nn y)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hηl_nn y) (hf_bdd y))
      (inv_nonneg.mpr hB_pos.le)
  have hg_int : ∀ m x, Integrable (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y)) ((P ^ m) x) :=
    fun m x ↦ ((hηl_int m x).const_mul B⁻¹).mono' hg_m.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_le y)
  rw [memBV_iff]; refine ⟨hQ.periodic.period_pos, hg_m, hg_int, fun r x hx ↦ ?_⟩
  have hind : ∀ y, |(A r).indicator (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y)) y| ≤
      B⁻¹ * etaStep P θ₀ η l y := fun y ↦ by
    by_cases hy : y ∈ A r
    · rw [Set.indicator_of_mem hy]; exact hg_le y
    · rw [Set.indicator_of_notMem hy, abs_zero]
      exact mul_nonneg (inv_nonneg.mpr hB_pos.le) (hηl_nn y)
  calc _ ≤ semigrpOp P r.1 (fun y ↦ B⁻¹ * etaStep P θ₀ η l y) x :=
        (abs_semigrpOp_le P r.1 _ x).trans (semigrpOp_mono
          ((hg_int r.1 x).indicator (hQ.periodic.measurableSet_part r)).norm
          ((hηl_int r.1 x).const_mul B⁻¹) hind)
    _ = B⁻¹ * (θ₀ ^ l)⁻¹ * semigrpOp P (r.1 + l) η x := by
        rw [semigrpOp_const_mul, funext (etaStep_def P θ₀ η l), semigrpOp_const_mul,
          ← semigrpOp_add_steps r.1 l (hQ.integrable_eta_pow (r.1 + l) x), mul_assoc]
    _ ≤ B⁻¹ * (θ₀ ^ l)⁻¹ * (etaRatioBound * V x) :=
        mul_le_mul_of_nonneg_left (semigrpOp_eta_le_mul_V_on_A0 hQ (r.1 + l) hx)
          (mul_nonneg (inv_nonneg.mpr hB_pos.le) (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le l)))
    _ = V x := by
        rw [show B⁻¹ * (θ₀ ^ l)⁻¹ * (etaRatioBound * V x) = (B⁻¹ * B) * V x from by dsimp [B]; ring,
          inv_mul_cancel₀ hB_pos.ne', one_mul]

/-- Periodicity of `θ₀ ^ (-m) * ν P_m 1` modulo `t`. -/
theorem inv_pow_mul_measureSemigrpPair_nu_mod
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (c : ℕ) :
    (θ₀ ^ c)⁻¹ * measureSemigrpPair P c ν (fun _ ↦ (1 : ℝ)) =
      (θ₀ ^ (c % t))⁻¹ * measureSemigrpPair P (c % t) ν (fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let q : ℕ := c / t; let r : ℕ := c % t
  have hc : q * t + r = c := by dsimp [q, r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hact : measureAct P c ν = ENNReal.ofReal ((θ₀ ^ t) ^ q) • measureAct P r ν := by
    rw [← hc, ← measureAct_add P (q * t) r ν, hQ.measureAct_mul_t_nu q, measureAct_smul]
  rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one c ν,
    hQ.periodic.subMarkov.measureSemigrpPair_const_one r ν, measureReal_def, hact, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg (pow_nonneg hQ.theta0_pos.le t) q), ← measureReal_def, ← mul_assoc]
  rw [show (θ₀ ^ c)⁻¹ * (θ₀ ^ t) ^ q = (θ₀ ^ r)⁻¹ from by
    rw [← hc, pow_add, mul_inv, ← pow_mul, Nat.mul_comm t q, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero (q * t) hQ.theta0_pos.ne'), one_mul]]

/-- Uniform bounds `θ₀ ^ (2t) ≤ θ₀ ^ (-d) * ν P_d 1 ≤ θ₀ ^ (-2t)` for `d ≤ 2t`. -/
theorem pow_two_mul_le_inv_pow_mul_measureSemigrpPair_nu
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {d : ℕ} (hd : d ≤ 2 * t) :
    θ₀ ^ (2 * t) ≤ (θ₀ ^ d)⁻¹ * measureSemigrpPair P d ν (fun _ ↦ (1 : ℝ)) ∧
      (θ₀ ^ d)⁻¹ * measureSemigrpPair P d ν (fun _ ↦ (1 : ℝ)) ≤ (θ₀ ^ (2 * t))⁻¹ := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  have : IsFiniteMeasure (measureAct P d ν) := hQ.periodic.subMarkov.isFiniteMeasure_measureAct d ν
  constructor
  · have h1 : 1 ≤ (θ₀ ^ d)⁻¹ :=
      (one_le_inv₀ (pow_pos hQ.theta0_pos d)).mpr (pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one)
    have h2 : θ₀ ^ (2 * t) ≤ measureSemigrpPair P d ν (fun _ ↦ (1 : ℝ)) := by
      rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one, measureReal_def]
      refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
      calc ENNReal.ofReal (θ₀ ^ (2 * t)) = (measureAct P (2 * t) ν) Set.univ := by
            rw [hQ.measureAct_mul_t_nu 2, smul_apply, measure_univ, smul_eq_mul, mul_one,
              ← pow_mul, Nat.mul_comm t 2]
        _ = (measureAct P (2 * t - d) (measureAct P d ν)) Set.univ := by
            rw [measureAct_add, Nat.add_sub_of_le hd]
        _ ≤ (measureAct P d ν) Set.univ := hQ.periodic.subMarkov.measureAct_univ_le _ _
    exact (one_mul _).symm.trans_le (mul_le_mul h1 h2 (pow_nonneg hQ.theta0_pos.le _)
      (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le d)))
  · have h1 := inv_anti₀ (pow_pos hQ.theta0_pos _)
      (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one hd)
    have h2 : measureSemigrpPair P d ν (fun _ ↦ (1 : ℝ)) ≤ 1 := by
      rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using hQ.periodic.subMarkov.measureAct_univ_le d ν)
    have h2_nn : 0 ≤ measureSemigrpPair P d ν (fun _ ↦ (1 : ℝ)) := by
      rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one]
      exact measureReal_nonneg
    exact (mul_le_mul h1 h2 h2_nn (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))).trans
      (mul_one _).le

/-- Uniform Lyapunov bound on `θ₀ ^ (-m) * P_m (P_{t - r} V)`. -/
theorem inv_pow_mul_semigrpOp_V_le
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (m : ℕ) (i : Fin t)
    {x : E} (hx : x ∈ A i) :
    (θ₀ ^ m)⁻¹ * semigrpOp P m (semigrpOp P (t - (cyclicIndex hQ.periodic (i.1 + m)).1) V) x ≤
      (θ₀ ^ t)⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q) * semigrpOp P (t - i.1) V x := by
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  let r : Fin t := cyclicIndex hQ.periodic (i.1 + m)
  have hr : r.1 = (i.1 + m) % t := val_cyclicIndex hQ.periodic (i.1 + m)
  have hi_lt := i.2; have hr_lt := r.2
  let l : ℕ := (i.1 + m) / t
  have hdiv : l * t + r.1 = i.1 + m := by dsimp [l]; rw [hr, Nat.mul_comm, Nat.div_add_mod]
  have hpow_le : (θ₀ ^ m)⁻¹ ≤ (θ₀ ^ t)⁻¹ * (θ₀ ^ (l * t))⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.add_comm t (l * t)]
    exact inv_anti₀ (pow_pos hQ.theta0_pos _)
      (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (by omega))
  have hcompl_ti : ((P ^ (t - i.1)) x) (A i₀)ᶜ = 0 := by
    have hidx : cyclicIndex hQ.periodic (i.1 + (t - i.1)) = i₀ := by
      ext; simp [i₀, val_cyclicIndex, Nat.add_sub_of_le hi_lt.le, Nat.mod_self]
    rw [← hidx]; exact hQ.periodic.pow_apply_compl_cyclicIndex (t - i.1) i hx
  have hV_A0 : ∀ z ∈ A i₀, (θ₀ ^ (l * t))⁻¹ * semigrpOp P (l * t) V z ≤
      (etaRatioBound * (∫ y, V y ∂ν) + C_Q) * V z := fun z hz ↦ by
    have hq := hQ.q_estimate V hQ.measurable_V
      (fun y _ ↦ by rw [abs_of_nonneg (hQ.V_nonneg y)]) l z hz
    rw [qStepOp_def] at hq
    have h1 := (le_abs_self _).trans hq
    have hVnu : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hQ.V_nonneg
    have h2 := mul_le_mul_of_nonneg_right (hQ.eta_le_mul_V z hz) hVnu
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_one₀ hQ.alpha_pos.le hQ.alpha_lt_one.le (n := l)) hQ.C_Q_nonneg) (hQ.V_nonneg z)
    linarith
  rw [← semigrpOp_add_steps m (t - r.1) (hQ.integrable_V_pow _ x),
    show m + (t - r.1) = (t - i.1) + l * t by omega,
    semigrpOp_add_steps (t - i.1) (l * t) (hQ.integrable_V_pow _ x)]
  calc _ ≤ (θ₀ ^ t)⁻¹ * semigrpOp P (t - i.1)
            (fun z ↦ (θ₀ ^ (l * t))⁻¹ * semigrpOp P (l * t) V z) x := by
          rw [semigrpOp_const_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow_le
            (semigrpOp_nonneg _ (fun z ↦ semigrpOp_nonneg _ hQ.V_nonneg z) x)
    _ ≤ (θ₀ ^ t)⁻¹ * semigrpOp P (t - i.1)
          (fun z ↦ (etaRatioBound * (∫ y, V y ∂ν) + C_Q) * V z) x := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t))
        rw [semigrpOp_def, semigrpOp_def]
        exact integral_mono_ae ((integrable_semigrpOp_of_add (t - i.1) (l * t)
          (hQ.integrable_V_pow _ x)).const_mul _) ((hQ.integrable_V_pow (t - i.1) x).const_mul _)
          (by filter_upwards [ae_iff.mpr hcompl_ti] with z hz; exact hV_A0 z hz)
    _ = _ := by rw [semigrpOp_const_mul, mul_assoc]

/-- Pointwise domination `etaStep P θ₀ η d x ≤ θ₀ ^ (-t) * etaRatioBound * P_d V x`. -/
theorem etaStep_le_mul_V_step
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {k : ℕ} (hk : k ≤ t) (x : E) :
    etaStep P θ₀ η k x ≤ (θ₀ ^ t)⁻¹ * etaRatioBound * semigrpOp P k V x := by
  have hstep : semigrpOp P k η x ≤ etaRatioBound * semigrpOp P k V x := by
    rw [← semigrpOp_const_mul]
    exact semigrpOp_mono (hQ.integrable_eta_pow k x) ((hQ.integrable_V_pow k x).const_mul _)
      hQ.eta_le_mul_V_all
  rw [etaStep_def, mul_assoc]
  exact mul_le_mul (inv_anti₀ (pow_pos hQ.theta0_pos _)
      (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one hk))
    hstep (semigrpOp_nonneg _ hQ.eta_nonneg x) (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t))

/-- Nonnegativity of `etaStep P θ₀ η d x` under `HasAperiodicQEstimate`. -/
theorem etaStep_nonneg
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (k : ℕ) (x : E) :
    0 ≤ etaStep P θ₀ η k x := by
  rw [etaStep_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le k))
    (semigrpOp_nonneg k hQ.eta_nonneg x)

/-- Uniform bound on `θ₀ ^ (-L) * P_L 1` in terms of `P_{t - i} V`. -/
theorem inv_pow_mul_semigrpOp_const_one_le
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t) {x : E}
    (hx : x ∈ A i) {L : ℕ} (hL1 : 1 ≤ L / t) :
    (θ₀ ^ L)⁻¹ * semigrpOp P L (fun _ ↦ (1 : ℝ)) x ≤
      ((θ₀ ^ (2 * t))⁻¹ * etaRatioBound + cPrimeQ t V ν θ₀ C_Q α etaRatioBound) *
        semigrpOp P (t - i.1) V x := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  let k : Fin t := ⟨L % t, Nat.mod_lt L hQ.periodic.period_pos⟩
  have hL_eq : L / t * t + k.1 = L := by dsimp [k]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hthm := thm_eta_periodic_sharp hQ hQ.memBV_const_one hL1 k i hx
  rw [hL_eq] at hthm
  have hV_nn : 0 ≤ semigrpOp P (t - i.1) V x := semigrpOp_nonneg _ hQ.V_nonneg x
  have h3 : measureSemigrpPair P (i.1 + k.1) ν (fun _ ↦ (1 : ℝ)) ≤ 1 := by
    rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using hQ.periodic.subMarkov.measureAct_univ_le (i.1 + k.1) ν)
  have h3_nn : 0 ≤ measureSemigrpPair P (i.1 + k.1) ν (fun _ ↦ (1 : ℝ)) := by
    rw [hQ.periodic.subMarkov.measureSemigrpPair_const_one]; exact measureReal_nonneg
  have hstep : semigrpOp P (t - i.1) η x ≤ etaRatioBound * semigrpOp P (t - i.1) V x := by
    rw [← semigrpOp_const_mul]
    exact semigrpOp_mono (hQ.integrable_eta_pow _ x) ((hQ.integrable_V_pow _ x).const_mul _)
      hQ.eta_le_mul_V_all
  have h12 : (θ₀ ^ (t + k.1))⁻¹ * semigrpOp P (t - i.1) η x ≤
      (θ₀ ^ (2 * t))⁻¹ * (etaRatioBound * semigrpOp P (t - i.1) V x) :=
    mul_le_mul (inv_anti₀ (pow_pos hQ.theta0_pos _) (pow_le_pow_of_le_one hQ.theta0_pos.le
      hQ.theta0_le_one (by have := k.2; omega))) hstep (semigrpOp_nonneg _ hQ.eta_nonneg x)
      (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))
  have hlim : (θ₀ ^ (t + k.1))⁻¹ * semigrpOp P (t - i.1) η x *
      measureSemigrpPair P (i.1 + k.1) ν (fun _ ↦ (1 : ℝ)) ≤
      (θ₀ ^ (2 * t))⁻¹ * etaRatioBound * semigrpOp P (t - i.1) V x :=
    (mul_le_mul h12 h3 h3_nn (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))
      (mul_nonneg hQ.etaRatioBound_nonneg hV_nn))).trans_eq (by rw [mul_one, mul_assoc])
  have herr : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (L / t - 1) * semigrpOp P (t - i.1) V x ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - i.1) V x :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_one₀ hQ.alpha_pos.le hQ.alpha_lt_one.le) hQ.cPrimeQ_nonneg) hV_nn).trans
      (by rw [mul_one])
  have := (le_abs_self _).trans hthm; linarith

/-- Rewrite and uniform lower bound for the periodic denominator weight. -/
theorem measure_denom_eq_and_lower
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (μ : Measure E) (k : Fin t) :
    ((θ₀ ^ (t + k.1))⁻¹ * ∑ i : Fin t,
        measureSemigrpPair P (t - i.1) (μ.restrict (A i)) η *
          measureSemigrpPair P (i.1 + k.1) ν (fun _ ↦ (1 : ℝ))) =
      (∑ i : Fin t, (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) *
        ((θ₀ ^ (k.1 + i.1))⁻¹ * measureSemigrpPair P (k.1 + i.1) ν (fun _ ↦ (1 : ℝ)))) ∧
    θ₀ ^ (2 * t) * (∑ i : Fin t, ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) ≤
      ∑ i : Fin t, (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) *
        ((θ₀ ^ (k.1 + i.1))⁻¹ * measureSemigrpPair P (k.1 + i.1) ν (fun _ ↦ (1 : ℝ))) := by
  constructor
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : (θ₀ ^ (t + k.1))⁻¹ = (θ₀ ^ (t - i.1))⁻¹ * (θ₀ ^ (k.1 + i.1))⁻¹ := by
      rw [← mul_inv, ← pow_add, show (t - i.1) + (k.1 + i.1) = t + k.1 by have := i.2; omega]
    rw [hp, Nat.add_comm i.1 k.1, funext (etaStep_def P θ₀ η (t - i.1)), integral_const_mul,
      ← measureSemigrpPair_def]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_two_mul_le_inv_pow_mul_measureSemigrpPair_nu hQ (by have := k.2; have := i.2; omega)).1
      (integral_nonneg (etaStep_nonneg hQ (t - i.1)))

omit [MeasurableSpace E] in
/-- Period-block decomposition of `∑ m ∈ Ico t ((r + 1) * t), a m`. -/
theorem sum_Ico_mul_period_eq (a : ℕ → ℝ) (r : ℕ) :
    (∑ m ∈ Finset.Ico t ((r + 1) * t), a m) =
      ∑ q ∈ Finset.Ico 1 (r + 1), ∑ j : Fin t, a (q * t + j.1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Finset.sum_Ico_consecutive a (Nat.le_mul_of_pos_left t (Nat.succ_pos r))
        (Nat.mul_le_mul_right t (Nat.le_succ (r + 1))), ih,
      Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le r))]
    congr 1; rw [show (r + 1 + 1) * t = (r + 1) * t + t by ring, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range (fun j ↦ a ((r + 1) * t + j)) t]

omit [MeasurableSpace E] in
/-- Geometric series bound `∑ r ∈ range K, α ^ r ≤ (1 - α)⁻¹` for `0 ≤ α < 1`. -/
theorem geom_sum_range_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (K : ℕ) :
    (∑ r ∈ Finset.range K, α ^ r) ≤ (1 - α)⁻¹ := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα1
  exact ((mul_inv_cancel_right₀ hpos.ne' _).symm.trans_le (mul_le_mul_of_nonneg_right
    (by linarith [geom_sum_mul_neg α K, pow_nonneg hα0 K]) (inv_nonneg.mpr hpos.le))).trans
    (one_mul _).le


end Papers.arxiv_2211_02706
