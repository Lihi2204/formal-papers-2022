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
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Papers.arxiv_2211_02706.Defs
public import Papers.arxiv_2211_02706.QuasiStationary
public import Papers.arxiv_2211_02706.PeriodicSemigroup
/-! # Ergodic Behavior of the `Q`-Process of Periodic Markov Chains (Section 5, Theorem 5.1)
Formalizes Section 5 (Theorem 5.1, `\label{cor:Q-proc-periodic}`, lines 678–799) of Champagnat
and Villemonais (`arXiv:2211.02706`): `periodicHarmonic`, `qProcSemigrpOp`, `qProcStepOp`,
`qProcKernel`, `thm_Q_process_semigroup`, `qProbX`, `qMartingaleDensity`,
`thm_Q_process_penalization_tendsto`, `thm_Q_process_exponential_contraction`,
`thm_Q_process_unrescaled_factor_counterexample`, `thm_Q_process_tv_tendsto`, and
`thm_Q_process_unique_invariant`. -/
public section
namespace Papers.arxiv_2211_02706
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
variable {E : Type*} [MeasurableSpace E] {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
/-- The global periodic eigenfunction `H(x) = ∑_{i=0}^{t-1} 1_{A_i}(x) η_{t - i}(x)` on `E`. -/
noncomputable def periodicHarmonic (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ)
    (x : E) : ℝ := ∑ i : Fin t, (A i).indicator (etaStep P θ₀ η (t - i.1)) x
/-- Definitional equality for `periodicHarmonic`. -/
theorem periodicHarmonic_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) (x :
    E) : periodicHarmonic P t A θ₀ η x = ∑ i : Fin t, (A i).indicator (etaStep P θ₀ η (t - i.1)) x
    := by rfl
/-- Measurability of `etaStep P θ₀ η k` when `η` is measurable. -/
theorem measurable_etaStep (P : Kernel E E) (θ₀ : ℝ) {η : E → ℝ} (hη :
    Measurable η) (k : ℕ) : Measurable (etaStep P θ₀ η k) := by
  rw [funext (etaStep_def P θ₀ η k)]; exact measurable_const.mul (measurable_semigrpOp P k hη)
/-- Under `HasAperiodicQEstimate`, `etaStep P θ₀ η k` is nonnegative everywhere on `E`. -/
theorem HasAperiodicQEstimate.etaStep_nonneg (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (k : ℕ) (x : E) : 0 ≤ etaStep P θ₀ η k x := by
  rw [etaStep_def]; exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le k))
    (semigrpOp_nonneg k hQ.eta_nonneg x)
/-- Under `HasAperiodicQEstimate`, `etaStep P θ₀ η k` is integrable under every `(P ^ m) x`. -/
theorem HasAperiodicQEstimate.integrable_etaStep_pow (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q
    α etaRatioBound) (k m : ℕ) (x : E) : Integrable (etaStep P θ₀ η k) ((P ^ m) x) := by
  rw [funext (etaStep_def P θ₀ η k)]; exact (integrable_semigrpOp_of_add m k (hQ.integrable_eta_pow
    (m + k) x)).const_mul (θ₀ ^ k)⁻¹
private theorem integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (μ : Measure E) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ (∫ x, (∑ i ∈ s, f i
    x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with ⟨hInt, hEq⟩; have haInt := hf a
      (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨haInt.add hInt, by rw [integral_add haInt hInt, hEq]⟩
/-- On the partition class `A i`, `periodicHarmonic P t A θ₀ η x = etaStep P θ₀ η (t - i.1) x`. -/
theorem IsPeriodicSubMarkov.periodicHarmonic_of_mem (hP : IsPeriodicSubMarkov P t A) (θ₀ : ℝ) (η : E
    → ℝ) {i : Fin t} {x : E} (hx : x ∈ A i) : periodicHarmonic P t A θ₀ η x = etaStep P θ₀ η (t -
    i.1) x := by
  rw [periodicHarmonic_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · exact fun j _ hji ↦ Set.indicator_of_notMem (fun hxj ↦ hji (hP.mem_unique hxj hx)) _
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
/-- Under `HasAperiodicQEstimate`, `periodicHarmonic P t A θ₀ η` is measurable on `E`. -/
theorem HasAperiodicQEstimate.measurable_periodicHarmonic (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) : Measurable (periodicHarmonic P t A θ₀ η) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel; unfold periodicHarmonic; exact
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_etaStep P θ₀ hQ.measurable_eta (t -
    i.1)).indicator (hQ.periodic.measurableSet_part i)
/-- Under `HasAperiodicQEstimate`, `periodicHarmonic P t A θ₀ η` is nonnegative on `E`. -/
theorem HasAperiodicQEstimate.periodicHarmonic_nonneg (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q
    α etaRatioBound) (x : E) : 0 ≤ periodicHarmonic P t A θ₀ η x := by
  rcases hQ.periodic.exists_mem x with ⟨i, hi⟩; rw [hQ.periodic.periodicHarmonic_of_mem θ₀ η hi];
    exact hQ.etaStep_nonneg (t - i.1) x
/-- Under `HasAperiodicQEstimate`, `periodicHarmonic P t A θ₀ η` is integrable under `(P ^ m) x`. -/
theorem HasAperiodicQEstimate.integrable_periodicHarmonic_pow (hQ : HasAperiodicQEstimate P t A V η
    ν θ₀ C_Q α etaRatioBound) (m : ℕ) (x : E) : Integrable (periodicHarmonic P t A θ₀ η) ((P ^ m) x)
    := by
  unfold periodicHarmonic; exact (integrable_finset_sum_aux Finset.univ ((P ^ m) x) (fun i : Fin t ↦
    (A i).indicator (etaStep P θ₀ η (t - i.1))) (fun i _ ↦ (hQ.integrable_etaStep_pow (t - i.1) m
    x).indicator (hQ.periodic.measurableSet_part i))).1
/-- For `x ∈ A i`, `x ∈ posEtaSet P t A η` if and only if `0 < semigrpOp P (t - i.1) η x`. -/
theorem IsPeriodicSubMarkov.mem_posEtaSet_iff_of_mem (hP : IsPeriodicSubMarkov P t A) (η : E → ℝ) {i
    : Fin t} {x : E} (hx : x ∈ A i) : x ∈ posEtaSet P t A η ↔ 0 < semigrpOp P (t - i.1) η x := by
  rw [mem_posEtaSet_iff]; exact ⟨fun ⟨j, hxj, hpos⟩ ↦ hP.mem_unique hx hxj ▸ hpos, fun hpos ↦ ⟨i,
    hx, hpos⟩⟩
/-- Under `HasAperiodicQEstimate`, `x ∈ posEtaSet P t A η ↔ 0 < periodicHarmonic P t A θ₀ η x`. -/
theorem HasAperiodicQEstimate.mem_posEtaSet_iff_periodicHarmonic_pos (hQ : HasAperiodicQEstimate P t
    A V η ν θ₀ C_Q α etaRatioBound) (x : E) : x ∈ posEtaSet P t A η ↔ 0 < periodicHarmonic P t A θ₀
    η x := by
  rcases hQ.periodic.exists_mem x with ⟨i, hi⟩; rw [hQ.periodic.mem_posEtaSet_iff_of_mem η hi,
    hQ.periodic.periodicHarmonic_of_mem θ₀ η hi, etaStep_def, mul_pos_iff_of_pos_left (inv_pos.mpr
    (pow_pos hQ.theta0_pos (t - i.1)))]
/-- Under `HasAperiodicQEstimate`, `x ∉ posEtaSet P t A η ↔ periodicHarmonic P t A θ₀ η x = 0`. -/
theorem HasAperiodicQEstimate.notMem_posEtaSet_iff_periodicHarmonic_eq_zero (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (x : E) : x ∉ posEtaSet P t A η ↔
    periodicHarmonic P t A θ₀ η x = 0 := by
  rw [hQ.mem_posEtaSet_iff_periodicHarmonic_pos, not_lt]; exact ⟨fun h ↦ le_antisymm h
    (hQ.periodicHarmonic_nonneg x), fun h ↦ h.le⟩
/-- Under `HasAperiodicQEstimate`, the positive locus `posEtaSet P t A η` is measurable. -/
theorem HasAperiodicQEstimate.measurableSet_posEtaSet (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q
    α etaRatioBound) : MeasurableSet (posEtaSet P t A η) := by
  have h : posEtaSet P t A η = periodicHarmonic P t A θ₀ η ⁻¹' Set.Ioi 0 := Set.ext
    hQ.mem_posEtaSet_iff_periodicHarmonic_pos; rw [h]; exact hQ.measurable_periodicHarmonic
    measurableSet_Ioi
/-- Periodicity of the rescaled functions `η_k`: `etaStep P θ₀ η (k + t) x = etaStep P θ₀ η k x`. -/
theorem HasAperiodicQEstimate.etaStep_add_period (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (k : ℕ) (x : E) : etaStep P θ₀ η (k + t) x = etaStep P θ₀ η k x := by
  rw [etaStep_def, etaStep_def, semigrpOp_add_steps k t (hQ.integrable_eta_pow (k + t) x)]
  have hcongr : semigrpOp P t η = fun y ↦ θ₀ ^ t * η y :=
    funext fun y ↦ by rw [← qStepOp_one, hQ.qStepOp_one_eta y]
  rw [hcongr, semigrpOp_const_mul, pow_add, mul_inv, ← mul_assoc, mul_assoc (θ₀ ^ k)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero t hQ.theta0_pos.ne'), mul_one]
/-- On `A_0`, `periodicHarmonic P t A θ₀ η x = η x`. -/
theorem HasAperiodicQEstimate.periodicHarmonic_eq_eta_of_mem_A0 (hQ : HasAperiodicQEstimate P t A V
    η ν θ₀ C_Q α etaRatioBound) {x : E} (hx : x ∈ A ⟨0, hQ.periodic.period_pos⟩) : periodicHarmonic
    P t A θ₀ η x = η x := by
  rw [hQ.periodic.periodicHarmonic_of_mem θ₀ η hx, Nat.sub_zero, ← Nat.zero_add t,
    hQ.etaStep_add_period 0 x, etaStep_zero P θ₀ hQ.measurable_eta x]
/-- For `i : Fin t`, `j < t`, and `y ∈ A (cyclicIndex hQ.periodic (i.1 + j))`, `etaStep P θ₀. -/
theorem HasAperiodicQEstimate.etaStep_two_mul_sub_eq_periodicHarmonic (hQ : HasAperiodicQEstimate P
    t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t) {j : ℕ} (hj : j < t) {y : E} (hy : y ∈ A
    (cyclicIndex hQ.periodic (i.1 + j))) : etaStep P θ₀ η (2 * t - i.1 - j) y = periodicHarmonic P t
    A θ₀ η y := by
  let r := cyclicIndex hQ.periodic (i.1 + j); have hr : r.1 = (i.1 + j) % t := val_cyclicIndex
    hQ.periodic (i.1 + j); have hi : i.1 < t := i.2; rw [hQ.periodic.periodicHarmonic_of_mem θ₀ η
    hy]; by_cases hij : i.1 + j < t
  · have hr_eq : r.1 = i.1 + j := by rw [hr, Nat.mod_eq_of_lt hij]
    rw [show 2 * t - i.1 - j = (t - r.1) + t by omega, hQ.etaStep_add_period (t - r.1) y]
  · have hr_eq : r.1 = i.1 + j - t := by
      rw [hr, Nat.mod_eq_sub_mod (not_lt.mp hij)]; exact Nat.mod_eq_of_lt (by omega)
    rw [show 2 * t - i.1 - j = t - r.1 by omega]
/-- Action of `P_m` on `etaStep`: `semigrpOp P m (etaStep P θ₀ η k) x = θ₀^m * etaStep ...`. -/
theorem HasAperiodicQEstimate.semigrpOp_etaStep (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (m k : ℕ) (x : E) : semigrpOp P m (etaStep P θ₀ η k) x = θ₀ ^ m * etaStep P θ₀ η
    (m + k) x := by
  have h1 : semigrpOp P m (etaStep P θ₀ η k) x = (θ₀ ^ k)⁻¹ * semigrpOp P (m + k) η x := by
    rw [funext (etaStep_def P θ₀ η k), semigrpOp_const_mul, ← semigrpOp_add_steps m k
      (hQ.integrable_eta_pow (m + k) x)]
  rw [h1, etaStep_def, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero m
    hQ.theta0_pos.ne')]
/-- One-step global eigenfunction property of `periodicHarmonic`. -/
theorem HasAperiodicQEstimate.semigrpOp_one_periodicHarmonic (hQ : HasAperiodicQEstimate P t A V η ν
    θ₀ C_Q α etaRatioBound) (x : E) : semigrpOp P 1 (periodicHarmonic P t A θ₀ η) x = θ₀ *
    periodicHarmonic P t A θ₀ η x := by
  rcases hQ.periodic.exists_mem x with ⟨i, hi⟩; let r := cyclicIndex hQ.periodic (i.1 + 1)
  have hcongr : semigrpOp P 1 (periodicHarmonic P t A θ₀ η) x = semigrpOp P 1 (etaStep P θ₀ η (t -
    r.1)) x := by
    refine semigrpOp_congr_ae ?_
    filter_upwards [ae_iff.mpr (hQ.periodic.pow_apply_compl_cyclicIndex 1 i hi)] with y hy; exact
      hQ.periodic.periodicHarmonic_of_mem θ₀ η hy
  rw [hcongr, hQ.semigrpOp_etaStep 1 (t - r.1) x, pow_one, hQ.periodic.periodicHarmonic_of_mem θ₀ η
    hi]; congr 1; have hr : r.1 = (i.1 + 1) % t := val_cyclicIndex hQ.periodic (i.1 + 1); have hi_lt
    : i.1 < t := i.2; by_cases hi1 : i.1 + 1 < t
  · have hr_eq : r.1 = i.1 + 1 := by rw [hr, Nat.mod_eq_of_lt hi1]
    rw [show 1 + (t - r.1) = t - i.1 by omega]
  · have h_eq : i.1 + 1 = t := by omega
    have hr_eq : r.1 = 0 := by rw [hr, h_eq, Nat.mod_self]
    rw [hr_eq, Nat.sub_zero, show t - i.1 = 1 by omega, hQ.etaStep_add_period 1 x]
/-- **Global Multi-Step Eigenfunction Property of `periodicHarmonic`**: `semigrpOp P m. -/
theorem HasAperiodicQEstimate.semigrpOp_periodicHarmonic (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) (m : ℕ) (x : E) : semigrpOp P m (periodicHarmonic P t A θ₀ η) x = θ₀ ^ m *
    periodicHarmonic P t A θ₀ η x := by
  induction m generalizing x with
  | zero => rw [semigrpOp_zero P hQ.measurable_periodicHarmonic x, pow_zero, one_mul]
  | succ m ih =>
    rw [semigrpOp_add_steps m 1 (hQ.integrable_periodicHarmonic_pow (m + 1) x), funext
      hQ.semigrpOp_one_periodicHarmonic, semigrpOp_const_mul, ih x, pow_succ]; ring
/-- The `Q`-process semigroup operator `\widetilde{P}_{n t + j} \varphi(x)` defined literally. -/
noncomputable def qProcSemigrpOp (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ)
    (n j : ℕ) (φ : E → ℝ) (x : E) : ℝ := ∑ i : Fin t, (A i ∩ posEtaSet P t A η).indicator (fun z ↦
    (θ₀ ^ (n * t + j))⁻¹ * semigrpOp P (n * t + j) (fun y ↦ φ y * etaStep P θ₀ η (2 * t - i.1 - j)
    y) z / etaStep P θ₀ η (t - i.1) z) x
/-- Definitional equality for `qProcSemigrpOp`. -/
theorem qProcSemigrpOp_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) (n j :
    ℕ) (φ : E → ℝ) (x : E) : qProcSemigrpOp P t A θ₀ η n j φ x = ∑ i : Fin t, (A i ∩ posEtaSet P t A
    η).indicator (fun z ↦ (θ₀ ^ (n * t + j))⁻¹ * semigrpOp P (n * t + j) (fun y ↦ φ y * etaStep P θ₀
    η (2 * t - i.1 - j) y) z / etaStep P θ₀ η (t - i.1) z) x := by rfl
/-- The uniform step-`m` Doob `h`-transform operator on `E`: on `posEtaSet P t A η`, `(θ₀ ^. -/
noncomputable def qProcStepOp (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) (m :
    ℕ) (φ : E → ℝ) (x : E) : ℝ := @ite _ (x ∈ posEtaSet P t A η) (Classical.propDecidable _) ((θ₀ ^
    m)⁻¹ * semigrpOp P m (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) x / periodicHarmonic P t A θ₀
    η x) (φ x)
/-- Definitional equality for `qProcStepOp`. -/
theorem qProcStepOp_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) (m : ℕ) (φ
    : E → ℝ) (x : E) [Decidable (x ∈ posEtaSet P t A η)] : qProcStepOp P t A θ₀ η m φ x = if x ∈
    posEtaSet P t A η then (θ₀ ^ m)⁻¹ * semigrpOp P m (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y)
    x / periodicHarmonic P t A θ₀ η x else φ x := by unfold qProcStepOp; congr
/-- Evaluation of `qProcSemigrpOp` at `x ∈ A i ∩ posEtaSet P t A η`. -/
theorem IsPeriodicSubMarkov.qProcSemigrpOp_of_mem (hP : IsPeriodicSubMarkov P t A) (θ₀ : ℝ) (η : E →
    ℝ) (n j : ℕ) (φ : E → ℝ) {i : Fin t} {x : E} (hxi : x ∈ A i) (hx : x ∈ posEtaSet P t A η) :
    qProcSemigrpOp P t A θ₀ η n j φ x = (θ₀ ^ (n * t + j))⁻¹ * semigrpOp P (n * t + j) (fun y ↦ φ y
    * etaStep P θ₀ η (2 * t - i.1 - j) y) x / etaStep P θ₀ η (t - i.1) x := by
  rw [qProcSemigrpOp_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem (Set.mem_inter hxi hx) _
  · exact fun k _ hki ↦ Set.indicator_of_notMem (fun hxk ↦ hki (hP.mem_unique
      (Set.mem_of_mem_inter_left hxk) hxi)) _
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
/-- On `posEtaSet P t A η`, `qProcSemigrpOp P t A θ₀ η n j.1 φ x` coincides with `qProcStepOp. -/
theorem HasAperiodicQEstimate.qProcSemigrpOp_eq_qProcStepOp (hQ : HasAperiodicQEstimate P t A V η ν
    θ₀ C_Q α etaRatioBound) (n : ℕ) (j : Fin t) (φ : E → ℝ) {x : E} (hx : x ∈ posEtaSet P t A η) :
    qProcSemigrpOp P t A θ₀ η n j.1 φ x = qProcStepOp P t A θ₀ η (n * t + j.1) φ x := by
  classical
  rcases hQ.periodic.exists_mem x with ⟨i, hxi⟩; rw [hQ.periodic.qProcSemigrpOp_of_mem θ₀ η n j.1 φ
    hxi hx, qProcStepOp_def, ite_eq_left hx, hQ.periodic.periodicHarmonic_of_mem θ₀ η hxi]; congr 2;
    have hcompl := hQ.periodic.pow_apply_compl_cyclicIndex (n * t + j.1) i hxi
  have hidx : cyclicIndex hQ.periodic (i.1 + (n * t + j.1)) = cyclicIndex hQ.periodic (i.1 + j.1) :=
    (by rw [← Nat.add_assoc, Nat.add_right_comm i.1 (n * t) j.1, cyclicIndex_add_mul_period]); rw
    [hidx] at hcompl; refine semigrpOp_congr_ae ?_
  filter_upwards [ae_iff.mpr hcompl] with y hy; rw [hQ.etaStep_two_mul_sub_eq_periodicHarmonic i j.2
    hy]
/-- The one-step Markov transition kernel `\widetilde{P}` of the `Q`-process on `E`. -/
noncomputable def qProcKernel (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) :
    Kernel E E := by
  classical
  exact if h : MeasurableSet (posEtaSet P t A η) ∧ Measurable (periodicHarmonic P t A θ₀ η) ∧ ∀ y, 0
    ≤ periodicHarmonic P t A θ₀ η y then
    { toFun := fun x ↦
        if x ∈ posEtaSet P t A η then
          (P x).withDensity (fun y ↦
            ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ *
              periodicHarmonic P t A θ₀ η y))
        else Measure.dirac x
      measurable' := by
        rcases h with ⟨hE', hH, hH_nn⟩; refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have hcongr : (fun x : E ↦ (if x ∈ posEtaSet P t A η then (P x).withDensity (fun y ↦
          ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀ η y))
          else Measure.dirac x) s) = (posEtaSet P t A η).piecewise (fun x ↦ ENNReal.ofReal (θ₀ *
          periodicHarmonic P t A θ₀ η x)⁻¹ * ∫⁻ y, s.indicator (fun y ↦ ENNReal.ofReal
          (periodicHarmonic P t A θ₀ η y)) y ∂(P x)) (fun x ↦ Measure.dirac x s) := by
          ext x; dsimp [Set.piecewise]; split_ifs with hx
          · rw [withDensity_apply _ hs]; have hmul : (fun y ↦ ENNReal.ofReal ((θ₀ * periodicHarmonic
              P t A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀ η y)) = fun y ↦ ENNReal.ofReal (θ₀ *
              periodicHarmonic P t A θ₀ η x)⁻¹ * ENNReal.ofReal (periodicHarmonic P t A θ₀ η y) :=
              funext fun y ↦ ENNReal.ofReal_mul' (hH_nn y); rw [hmul, lintegral_const_mul _
              hH.ennreal_ofReal, ← lintegral_indicator hs]
          · rfl
        rw [hcongr]
        exact Measurable.piecewise hE' (((measurable_const.mul hH).inv.ennreal_ofReal).mul
          ((hH.ennreal_ofReal.indicator hs).lintegral_kernel)) ((Kernel.id : Kernel E
          E).measurable_coe hs) }
  else Kernel.id
/-- Under `HasAperiodicQEstimate`, evaluation of `qProcKernel` at `x ∈ posEtaSet P t A η`. -/
theorem HasAperiodicQEstimate.qProcKernel_apply_of_mem (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) {x : E} (hx : x ∈ posEtaSet P t A η) : qProcKernel P t A θ₀ η x = (P
    x).withDensity (fun y ↦ ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ *
    periodicHarmonic P t A θ₀ η y)) := by
  classical
  have hcond : MeasurableSet (posEtaSet P t A η) ∧ Measurable (periodicHarmonic P t A θ₀ η) ∧ ∀ y, 0
    ≤ periodicHarmonic P t A θ₀ η y := ⟨hQ.measurableSet_posEtaSet, hQ.measurable_periodicHarmonic,
    hQ.periodicHarmonic_nonneg⟩; unfold qProcKernel; rw [dite_eq_left hcond]; exact ite_eq_left hx
/-- Evaluation of `qProcKernel P t A θ₀ η` at `x ∉ posEtaSet P t A η`. -/
theorem qProcKernel_apply_of_notMem (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E →
    ℝ) {x : E} (hx : x ∉ posEtaSet P t A η) : qProcKernel P t A θ₀ η x = Measure.dirac x := by
  classical
  unfold qProcKernel; split_ifs with hcond
  · exact ite_eq_right hx
  · rfl
/-- Under `HasAperiodicQEstimate`, `qProcKernel P t A θ₀ η` is a Markov kernel on `E`. -/
theorem HasAperiodicQEstimate.isMarkovKernel_qProcKernel (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) : IsMarkovKernel (qProcKernel P t A θ₀ η) := by
  constructor; intro x; by_cases hx : x ∈ posEtaSet P t A η
  · rw [hQ.qProcKernel_apply_of_mem hx]; constructor; rw [withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]; have hHx : 0 < periodicHarmonic P t A θ₀ η x :=
      (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx
    have hInt : Integrable (fun y ↦ (θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ * periodicHarmonic P t A
      θ₀ η y) (P x) := by
      simpa using (hQ.integrable_periodicHarmonic_pow 1 x).const_mul (θ₀ * periodicHarmonic P t A θ₀
        η x)⁻¹
    have hnn : 0 ≤ᵐ[P x] fun y ↦ (θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀
      η y := Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.mpr (mul_nonneg hQ.theta0_pos.le
      hHx.le)) (hQ.periodicHarmonic_nonneg y); rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,
      integral_const_mul, ← semigrpOp_one, hQ.semigrpOp_one_periodicHarmonic x, inv_mul_cancel₀
      (mul_ne_zero hQ.theta0_pos.ne' hHx.ne'), ENNReal.ofReal_one]
  · rw [qProcKernel_apply_of_notMem P t A θ₀ η hx]; exact Measure.dirac.isProbabilityMeasure
/-- Every Markov kernel is in particular sub-Markovian. -/
theorem isSubMarkovKernel_of_isMarkovKernel (κ : Kernel E E) [IsMarkovKernel κ] : IsSubMarkovKernel
    κ := (isSubMarkovKernel_iff κ).mpr fun x ↦ le_of_eq (measure_univ (μ := κ x))
/-- Under `HasAperiodicQEstimate`, `qProcKernel P t A θ₀ η` is sub-Markovian. -/
theorem HasAperiodicQEstimate.isSubMarkovKernel_qProcKernel (hQ : HasAperiodicQEstimate P t A V η ν
    θ₀ C_Q α etaRatioBound) : IsSubMarkovKernel (qProcKernel P t A θ₀ η) := by
  have := hQ.isMarkovKernel_qProcKernel; exact isSubMarkovKernel_of_isMarkovKernel (qProcKernel P t
    A θ₀ η)
/-- For `x ∈ posEtaSet P t A η`, `qProcKernel P t A θ₀ η x` is concentrated on `posEtaSet P t. -/
theorem HasAperiodicQEstimate.qProcKernel_compl_posEtaSet (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) {x : E} (hx : x ∈ posEtaSet P t A η) : qProcKernel P t A θ₀ η x (posEtaSet
    P t A η)ᶜ = 0 := by
  rw [hQ.qProcKernel_apply_of_mem hx, withDensity_apply _ hQ.measurableSet_posEtaSet.compl]
  have hzero : ∀ᵐ y ∂(P x).restrict (posEtaSet P t A η)ᶜ, ENNReal.ofReal ((θ₀ * periodicHarmonic P t
    A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀ η y) = 0 := by
    filter_upwards [ae_restrict_mem hQ.measurableSet_posEtaSet.compl] with y hy; rw
      [(hQ.notMem_posEtaSet_iff_periodicHarmonic_eq_zero y).mp hy, mul_zero, ENNReal.ofReal_zero]
  exact (lintegral_congr_ae hzero).trans lintegral_zero
/-- Multi-step `E'`-invariance of `qProcKernel`: for `x ∈ posEtaSet P t A η` and all `m : ℕ`. -/
theorem HasAperiodicQEstimate.qProcKernel_pow_compl_posEtaSet (hQ : HasAperiodicQEstimate P t A V η
    ν θ₀ C_Q α etaRatioBound) (m : ℕ) {x : E} (hx : x ∈ posEtaSet P t A η) : ((qProcKernel P t A θ₀
    η ^ m) x) (posEtaSet P t A η)ᶜ = 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x
      hQ.measurableSet_posEtaSet.compl]; simp [hx]
  | succ m ih =>
    have hpow : (qProcKernel P t A θ₀ η ^ (m + 1) : Kernel E E) =
        (qProcKernel P t A θ₀ η ^ m) ∘ₖ qProcKernel P t A θ₀ η := by rw [pow_add, pow_one]; rfl
    rw [hpow, Kernel.comp_apply' _ _ _ hQ.measurableSet_posEtaSet.compl]
    have hzero : ∀ᵐ y ∂qProcKernel P t A θ₀ η x, ((qProcKernel P t A θ₀ η ^ m) y) (posEtaSet P t A
      η)ᶜ = 0 := by
      filter_upwards [ae_iff.mpr (hQ.qProcKernel_compl_posEtaSet hx)] with y hy; exact ih hy
    exact (lintegral_congr_ae hzero).trans lintegral_zero
/-- Outside `posEtaSet P t A η`, `qProcKernel P t A θ₀ η ^ m` acts as `Measure.dirac`. -/
theorem qProcKernel_pow_apply_of_notMem (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E
    → ℝ) (m : ℕ) {x : E} (hx : x ∉ posEtaSet P t A η) : (qProcKernel P t A θ₀ η ^ m) x =
    Measure.dirac x := by
  induction m with
  | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ m ih =>
    have hpow : (qProcKernel P t A θ₀ η ^ (m + 1) : Kernel E E) =
        (qProcKernel P t A θ₀ η ^ m) ∘ₖ qProcKernel P t A θ₀ η := by rw [pow_add, pow_one]; rfl
    ext s hs; rw [hpow, Kernel.comp_apply' _ _ _ hs, qProcKernel_apply_of_notMem P t A θ₀ η hx,
      lintegral_dirac' _ ((qProcKernel P t A θ₀ η ^ m).measurable_coe hs), ih]
private theorem integrable_mul_periodicHarmonic_of_bdd (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ y| ≤ M) (m :
    ℕ) (x : E) : Integrable (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) ((P ^ m) x) := by
  refine ((hQ.integrable_periodicHarmonic_pow m x).const_mul (max M 0)).mono' (hφ_meas.mul
    hQ.measurable_periodicHarmonic).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ.periodicHarmonic_nonneg y)]; exact
    mul_le_mul_of_nonneg_right ((hφ_bdd y).trans (le_max_left M 0)) (hQ.periodicHarmonic_nonneg y)
private theorem qProcStepOp_mul_periodicHarmonic (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ y| ≤ M) (m : ℕ) (z
    : E) : periodicHarmonic P t A θ₀ η z * qProcStepOp P t A θ₀ η m φ z = (θ₀ ^ m)⁻¹ * semigrpOp P m
    (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) z := by
  classical
  rw [qProcStepOp_def]; split_ifs with hz
  · exact mul_div_cancel₀ _ ((hQ.mem_posEtaSet_iff_periodicHarmonic_pos z).mp hz).ne'
  · have hHz : periodicHarmonic P t A θ₀ η z = 0 :=
      (hQ.notMem_posEtaSet_iff_periodicHarmonic_eq_zero z).mp hz; rw [hHz, zero_mul]; have hInt :=
      integrable_mul_periodicHarmonic_of_bdd hQ hφ_meas hφ_bdd m z
    have hle : |semigrpOp P m (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) z| ≤ max M 0 * (θ₀ ^ m *
      periodicHarmonic P t A θ₀ η z) := by
      rw [← hQ.semigrpOp_periodicHarmonic m z, ← semigrpOp_const_mul]; refine (abs_semigrpOp_le P m
        _ z).trans (semigrpOp_mono hInt.norm ((hQ.integrable_periodicHarmonic_pow m z).const_mul
        (max M 0)) fun y ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hQ.periodicHarmonic_nonneg y)]; exact mul_le_mul_of_nonneg_right
        ((hφ_bdd y).trans (le_max_left M 0)) (hQ.periodicHarmonic_nonneg y)
    rw [hHz, mul_zero, mul_zero, abs_nonpos_iff] at hle; rw [hle, mul_zero]
/-- Integrating bounded measurable `φ` against `(qProcKernel ^ m) x` equals `qProcStepOp`. -/
theorem HasAperiodicQEstimate.integral_qProcKernel_pow (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) (m : ℕ) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ y| ≤
    M) (x : E) : ∫ y, φ y ∂((qProcKernel P t A θ₀ η ^ m) x) = qProcStepOp P t A θ₀ η m φ x := by
  classical
  have : IsMarkovKernel (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel; have hQ_sub :=
    hQ.isSubMarkovKernel_qProcKernel
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac' φ x hφ_meas.stronglyMeasurable,
      qProcStepOp_def]; split_ifs with hx
    · have hHx := (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx; have h0 := semigrpOp_zero P
        (f := fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) (hφ_meas.mul
        hQ.measurable_periodicHarmonic) x; rw [pow_zero, inv_one, one_mul, h0, mul_div_cancel_right₀
        (φ x) hHx.ne']
    · rfl
  | succ m ih =>
    by_cases hx : x ∈ posEtaSet P t A η
    · have hHx := (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx
      have hpow : (qProcKernel P t A θ₀ η ^ (m + 1) : Kernel E E) =
          (qProcKernel P t A θ₀ η ^ m) ∘ₖ qProcKernel P t A θ₀ η := by rw [pow_add, pow_one]; rfl
      have hInt_comp : Integrable φ (((qProcKernel P t A θ₀ η ^ m) ∘ₖ qProcKernel P t A θ₀ η) x) :=
        (by rw [← hpow]; exact hQ_sub.integrable_of_bdd (m + 1) x hφ_meas hφ_bdd)
      rw [hpow, Kernel.integral_comp hInt_comp]; simp_rw [ih]; have hmeas_d : Measurable (fun y ↦
        ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀ η y)) :=
        (measurable_const.mul hQ.measurable_periodicHarmonic).ennreal_ofReal; rw
        [hQ.qProcKernel_apply_of_mem hx, integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcongr : (fun z ↦ (ENNReal.ofReal ((θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ *
        periodicHarmonic P t A θ₀ η z)).toReal • qProcStepOp P t A θ₀ η m φ z) = fun z ↦ ((θ₀ ^ (m +
        1))⁻¹ / periodicHarmonic P t A θ₀ η x) * semigrpOp P m (fun y ↦ φ y * periodicHarmonic P t A
        θ₀ η y) z := by
        ext z; have hnn : 0 ≤ (θ₀ * periodicHarmonic P t A θ₀ η x)⁻¹ * periodicHarmonic P t A θ₀ η z
          := mul_nonneg (inv_nonneg.mpr (mul_nonneg hQ.theta0_pos.le hHx.le))
          (hQ.periodicHarmonic_nonneg z); rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_assoc,
          qProcStepOp_mul_periodicHarmonic hQ hφ_meas hφ_bdd m z, pow_succ, mul_inv, mul_inv]; ring
      rw [hcongr, integral_const_mul, ← semigrpOp_one, ← semigrpOp_add_steps 1 m
        (integrable_mul_periodicHarmonic_of_bdd hQ hφ_meas hφ_bdd (1 + m) x), Nat.add_comm 1 m,
        qProcStepOp_def, ite_eq_left hx, div_mul_eq_mul_div]
    · rw [qProcKernel_pow_apply_of_notMem P t A θ₀ η (m + 1) hx, integral_dirac' φ x
        hφ_meas.stronglyMeasurable, qProcStepOp_def, ite_eq_right hx]
/-- **Theorem 5.1 (ii): Semigroup of the `Q`-Process** (`\label{cor:Q-proc-periodic}`,
`\eqref{eq:semi-group-Q}`, `note_periodic_2022_10_21.tex` lines 697–707 & 772). -/
theorem thm_Q_process_semigroup (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (n :
    ℕ) (j : Fin t) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ y| ≤ M) {x : E}
    (hx : x ∈ posEtaSet P t A η) : ∫ y, φ y ∂((qProcKernel P t A θ₀ η ^ (n * t + j.1)) x) =
    qProcSemigrpOp P t A θ₀ η n j.1 φ x := by
  rw [hQ.integral_qProcKernel_pow (n * t + j.1) hφ_meas hφ_bdd x, hQ.qProcSemigrpOp_eq_qProcStepOp n
    j φ hx]
/-- For any sub-Markov kernel `P` and `z : Option E`, `probX P hP z` is a probability measure. -/
theorem isProbabilityMeasure_probX {P : Kernel E E} (hP : IsSubMarkovKernel P) (z : Option E) :
    IsProbabilityMeasure (probX P hP z) := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel; constructor; simp [probX_def]
/-- The canonical trajectory measure `\mathbb{Q}_x` of the `Q`-process starting at `x : E` on. -/
noncomputable def qProbX (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) {V : E →
    ℝ} {ν : Measure E} {C_Q α etaRatioBound : ℝ} (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) : Measure (PathSpace E) := @markovChainLaw (Option E) _ (Measure.dirac
    (some x)) (extKernel (qProcKernel P t A θ₀ η))
    hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel
/-- Definitional equality for `qProbX`. -/
theorem qProbX_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) {V : E → ℝ} {ν
    : Measure E} {C_Q α etaRatioBound : ℝ} (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) : qProbX P t A θ₀ η hQ x = @markovChainLaw (Option E) _ (Measure.dirac
    (some x)) (extKernel (qProcKernel P t A θ₀ η))
    hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel := by rfl
/-- `qProbX P t A θ₀ η hQ x` equals `probX (qProcKernel P t A θ₀ η) _ (some x)`. -/
theorem qProbX_eq_probX (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) {V : E →
    ℝ} {ν : Measure E} {C_Q α etaRatioBound : ℝ} (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) : qProbX P t A θ₀ η hQ x = probX (qProcKernel P t A θ₀ η)
    hQ.isSubMarkovKernel_qProcKernel (some x) := by rw [qProbX_def, probX_def]
/-- Under `HasAperiodicQEstimate`, `qProbX P t A θ₀ η hQ x` is a probability measure. -/
theorem HasAperiodicQEstimate.isProbabilityMeasure_qProbX (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) (x : E) : IsProbabilityMeasure (qProbX P t A θ₀ η hQ x) := by
  rw [qProbX_eq_probX]; exact isProbabilityMeasure_probX hQ.isSubMarkovKernel_qProcKernel (some x)
/-- Under `qProbX P t A θ₀ η hQ x`, `coordX` is a homogeneous Markov chain with transition. -/
theorem HasAperiodicQEstimate.isMarkovChain_qProbX (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) : @IsMarkovChain (PathSpace E) (Option E) _ _ Filtration.piLE coordX
    (extKernel (qProcKernel P t A θ₀ η)) hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel
    (qProbX P t A θ₀ η hQ x) := by
  have : IsMarkovKernel (extKernel (qProcKernel P t A θ₀ η)) :=
    hQ.isSubMarkovKernel_qProcKernel.isMarkovKernel_extKernel; have hcoord : (coordX : ℕ → PathSpace
    E → Option E) = fun n ω ↦ ω n := funext fun n ↦ funext (coordX_apply n); rw [hcoord,
    qProbX_def]; exact isMarkovChain_markovChainLaw (Measure.dirac (some x)) (extKernel (qProcKernel
    P t A θ₀ η))
/-- Under `qProbX P t A θ₀ η hQ x`, `k < τ_∂` holds with probability `1` for every `k : ℕ`. -/
theorem HasAperiodicQEstimate.qProbX_lt_tauPartial (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) (k : ℕ) : qProbX P t A θ₀ η hQ x {ω : PathSpace E | (k : ℕ∞) < tauPartial
    ω} = 1 := by
  have : IsMarkovKernel (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel; rw
    [qProbX_eq_probX, ← probMeasure_dirac, probMeasure_lt_tauPartial
    hQ.isSubMarkovKernel_qProcKernel (Measure.dirac x) k, measureAct_def, Measure.dirac_bind
    (qProcKernel P t A θ₀ η ^ k).measurable, measure_univ]
/-- For `x ∈ posEtaSet P t A η` and `k : ℕ`, `X_k` under `qProbX P t A θ₀ η hQ x` is. -/
theorem HasAperiodicQEstimate.qProbX_coord_supported_on_posEtaSet (hQ : HasAperiodicQEstimate P t A
    V η ν θ₀ C_Q α etaRatioBound) {x : E} (hx : x ∈ posEtaSet P t A η) (k : ℕ) : qProbX P t A θ₀ η
    hQ x {ω : PathSpace E | ω k ∉ Option.some '' posEtaSet P t A η} = 0 := by
  have : IsMarkovKernel (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel; have :
    IsProbabilityMeasure (qProbX P t A θ₀ η hQ x) := hQ.isProbabilityMeasure_qProbX x; have himg :
    MeasurableSet (Option.some '' posEtaSet P t A η) :=
    Option.measurableEmbedding_some.measurableSet_image.mpr hQ.measurableSet_posEtaSet; have hmap :=
    congrArg (fun ρ : Measure (Option E) ↦ ρ (Option.some '' posEtaSet P t A η)ᶜ)
    (probMeasure_restrict_lt_tauPartial_map_eval hQ.isSubMarkovKernel_qProcKernel (Measure.dirac x)
    k)
  rw [probMeasure_dirac, ← qProbX_eq_probX P t A θ₀ η hQ x, Measure.map_apply (measurable_pi_apply
    k) himg.compl, Measure.restrict_apply ((measurable_pi_apply k) himg.compl), Measure.map_apply
    Option.measurable_some himg.compl, measureAct_def, Measure.dirac_bind (qProcKernel P t A θ₀ η ^
    k).measurable,
    show Option.some ⁻¹' (Option.some '' posEtaSet P t A η)ᶜ = (posEtaSet P t A η)ᶜ by
      rw [Set.preimage_compl, Set.preimage_image_eq _ (Option.some_injective E)],
    hQ.qProcKernel_pow_compl_posEtaSet k hx] at hmap
  have hcompl_tau : qProbX P t A θ₀ η hQ x {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}ᶜ = 0 := by
    rw [measure_compl (measurableSet_lt_tauPartial k) (measure_ne_top _ _), hQ.qProbX_lt_tauPartial
      x k, measure_univ, tsub_self]
  have hsub : {ω : PathSpace E | ω k ∉ Option.some '' posEtaSet P t A η} ⊆ ((fun ω : PathSpace E ↦ ω
    k) ⁻¹' (Option.some '' posEtaSet P t A η)ᶜ ∩ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}) ∪ {ω :
    PathSpace E | (k : ℕ∞) < tauPartial ω}ᶜ := fun ω hω ↦ if htau : (k : ℕ∞) < tauPartial ω then
    Or.inl ⟨hω, htau⟩ else Or.inr htau; exact measure_mono_null hsub (measure_union_null hmap
    hcompl_tau)
/-- The martingale density `M_k` on `PathSpace E` from `\eqref{eq:Q-proc-sg}`. -/
noncomputable def qMartingaleDensity (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E →
    ℝ) (x : E) (k : ℕ) (ω : PathSpace E) : ℝ := @ite _ ((k : ℕ∞) < tauPartial ω)
    (Classical.propDecidable _) ((θ₀ ^ k)⁻¹ * Option.elim (ω k) 0 (periodicHarmonic P t A θ₀ η) /
    periodicHarmonic P t A θ₀ η x) 0
/-- Definitional equality for `qMartingaleDensity`. -/
theorem qMartingaleDensity_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (θ₀ : ℝ) (η : E → ℝ) (x
    : E) (k : ℕ) (ω : PathSpace E) [Decidable ((k : ℕ∞) < tauPartial ω)] : qMartingaleDensity P t A
    θ₀ η x k ω = if (k : ℕ∞) < tauPartial ω then (θ₀ ^ k)⁻¹ * Option.elim (ω k) 0 (periodicHarmonic
    P t A θ₀ η) / periodicHarmonic P t A θ₀ η x else 0 := by unfold qMartingaleDensity; congr
/-- Explicit periodic representation of `qMartingaleDensity` matching line 753 of. -/
theorem HasAperiodicQEstimate.qMartingaleDensity_ratio_eq (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) {i : Fin t} {x : E} (hx : x ∈ A i) (n₀ : ℕ) {k₀ : ℕ} (hk₀ : k₀ < t) {y : E}
    (hy : y ∈ A (cyclicIndex hQ.periodic (i.1 + k₀))) : (θ₀ ^ (n₀ * t + k₀))⁻¹ * periodicHarmonic P
    t A θ₀ η y / periodicHarmonic P t A θ₀ η x = (θ₀ ^ ((n₀ + 1) * t))⁻¹ * semigrpOp P (2 * t - i.1
    - k₀) η y / semigrpOp P (t - i.1) η x := by
  rw [← hQ.etaStep_two_mul_sub_eq_periodicHarmonic i hk₀ hy, hQ.periodic.periodicHarmonic_of_mem θ₀
    η hx, etaStep_def, etaStep_def]; have hi : i.1 < t := i.2
  have h1 : (n₀ * t + k₀) + (2 * t - i.1 - k₀) = ((n₀ + 1) * t) + (t - i.1) := by
    have : n₀ * t + t = (n₀ + 1) * t := by ring
    omega
  have hpow : (θ₀ ^ (n₀ * t + k₀))⁻¹ * (θ₀ ^ (2 * t - i.1 - k₀))⁻¹ = (θ₀ ^ ((n₀ + 1) * t))⁻¹ * (θ₀ ^
    (t - i.1))⁻¹ := (by rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add, h1]); have hne : (θ₀ ^ (t -
    i.1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hQ.theta0_pos.ne')
  have hnum : (θ₀ ^ (n₀ * t + k₀))⁻¹ * ((θ₀ ^ (2 * t - i.1 - k₀))⁻¹ * semigrpOp P (2 * t - i.1 - k₀)
    η y) = (θ₀ ^ (t - i.1))⁻¹ * ((θ₀ ^ ((n₀ + 1) * t))⁻¹ * semigrpOp P (2 * t - i.1 - k₀) η y) := by
    rw [← mul_assoc, hpow]; ring
  rw [hnum, mul_div_mul_left _ _ hne]
private noncomputable def condStateMeasure (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : E) (k :
    ℕ) (S : Set (PathSpace E)) : Measure E := (((probX P hP (some x)).restrict (S ∩ {ω : PathSpace E
    | (k : ℕ∞) < tauPartial ω})).map (fun ω ↦ Option.elim (ω k) x id))
private theorem measurable_optionElim_id (x : E) : Measurable (fun z : Option E ↦ Option.elim z x
    id) := by rw [Option.measurable_iff]; exact measurable_id
private theorem condStateMeasure_map_some (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : E) (k :
    ℕ) (S : Set (PathSpace E)) : (condStateMeasure P hP x k S).map Option.some = ((probX P hP (some
    x)).restrict (S ∩ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω})).map (fun ω ↦ ω k) := by
  have hm : Measurable (fun ω : PathSpace E ↦ Option.elim (ω k) x id) := (measurable_optionElim_id
    x).comp (measurable_pi_apply k); unfold condStateMeasure; rw [Measure.map_map
    Option.measurable_some hm, Set.inter_comm S {ω : PathSpace E | (k : ℕ∞) < tauPartial ω}, ←
    Measure.restrict_restrict (measurableSet_lt_tauPartial k)]; refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt_tauPartial k)] with ω hω; rcases h : ω k with _
    | y
  · exact (((lt_tauPartial_iff ω k).mp hω k le_rfl) h).elim
  · simp [Function.comp, h]
private theorem condStateMeasure_univ (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : E) (k : ℕ) :
    condStateMeasure P hP x k Set.univ = (P ^ k) x := by
  have hmap := condStateMeasure_map_some P hP x k Set.univ; rw [Set.univ_inter, ← probMeasure_dirac,
    probMeasure_restrict_lt_tauPartial_map_eval hP (Measure.dirac x) k, measureAct_def,
    Measure.dirac_bind (P ^ k).measurable] at hmap; ext B hB; have himg : MeasurableSet (Option.some
    '' B) := Option.measurableEmbedding_some.measurableSet_image.mpr hB; simpa [Measure.map_apply
    Option.measurable_some himg, Set.preimage_image_eq B (Option.some_injective E)] using congrArg
    (fun ρ : Measure (Option E) ↦ ρ (Option.some '' B)) hmap
private theorem condStateMeasure_le_pow (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : E) (k : ℕ)
    (S : Set (PathSpace E)) : condStateMeasure P hP x k S ≤ (P ^ k) x := by
  rw [← condStateMeasure_univ P hP x k]; unfold condStateMeasure; exact Measure.map_mono
    (Measure.restrict_mono (Set.inter_subset_inter_left _ (Set.subset_univ S)) le_rfl)
    ((measurable_optionElim_id x).comp (measurable_pi_apply k))
private theorem setIntegral_qMartingaleDensity_eq (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (x : E) (k : ℕ) (S : Set (PathSpace E)) : ∫ ω in S, qMartingaleDensity P t A θ₀ η
    x k ω ∂(probX P hQ.periodic.subMarkov (some x)) = (θ₀ ^ k)⁻¹ * (∫ y, periodicHarmonic P t A θ₀ η
    y ∂(condStateMeasure P hQ.periodic.subMarkov x k S)) / periodicHarmonic P t A θ₀ η x := by
  have hcongr : qMartingaleDensity P t A θ₀ η x k = {ω : PathSpace E | (k : ℕ∞) < tauPartial
    ω}.indicator (fun ω ↦ (θ₀ ^ k)⁻¹ * periodicHarmonic P t A θ₀ η (Option.elim (ω k) x id) /
    periodicHarmonic P t A θ₀ η x) := by
    ext ω; rw [qMartingaleDensity_def]; by_cases htau : (k : ℕ∞) < tauPartial ω
    · have hmem : ω ∈ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau; rw [ite_eq_left htau,
        Set.indicator_of_mem hmem]; rcases h : ω k with _ | y
      · exact (((lt_tauPartial_iff ω k).mp htau k le_rfl) h).elim
      · rfl
    · have hnot : ω ∉ {ω : PathSpace E | (k : ℕ∞) < tauPartial ω} := htau; rw [ite_eq_right htau,
        Set.indicator_of_notMem hnot]
  have hm : Measurable (fun ω : PathSpace E ↦ Option.elim (ω k) x id) := (measurable_optionElim_id
    x).comp (measurable_pi_apply k); rw [hcongr, integral_indicator (measurableSet_lt_tauPartial k),
    Measure.restrict_restrict (measurableSet_lt_tauPartial k), Set.inter_comm]; unfold
    condStateMeasure; rw [integral_map hm.aemeasurable
    hQ.measurable_periodicHarmonic.aestronglyMeasurable, ← integral_const_mul, ← integral_div]
/-- For every `x ∈ posEtaSet P t A η` and `k : ℕ`, `∫ M_k dℙ_x = 1`. -/
theorem HasAperiodicQEstimate.integral_qMartingaleDensity (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) {x : E} (hx : x ∈ posEtaSet P t A η) (k : ℕ) : ∫ ω, qMartingaleDensity P t
    A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov (some x)) = 1 := by
  have hHx := (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx; rw [← Measure.restrict_univ (μ :=
    probX P hQ.periodic.subMarkov (some x)), setIntegral_qMartingaleDensity_eq hQ x k Set.univ,
    condStateMeasure_univ P hQ.periodic.subMarkov x k, ← semigrpOp_def,
    hQ.semigrpOp_periodicHarmonic k x, inv_mul_cancel_left₀ (pow_ne_zero k hQ.theta0_pos.ne'),
    div_self hHx.ne']
private theorem probX_restrict_inter_lt_tauPartial_map_eval {P : Kernel E E} (hP : IsSubMarkovKernel
    P) (x : E) (k : ℕ) {S : Set (PathSpace E)} (hS : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦
    Option E) k] S) (d : ℕ) : ((probX P hP (some x)).restrict (S ∩ {ω : PathSpace E | ((k + d : ℕ) :
    ℕ∞) < tauPartial ω})).map (fun ω ↦ ω (k + d)) = (measureAct P d (condStateMeasure P hP x k
    S)).map Option.some := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel; have h_eval_meas : ∀ m : ℕ,
    Measurable (fun ω : PathSpace E ↦ ω m) := measurable_pi_apply
  induction d with
  | zero => rw [Nat.add_zero, measureAct_zero, condStateMeasure_map_some]
  | succ d ih =>
    ext U hU; let B : Set E := Option.some ⁻¹' U; have hB : MeasurableSet B :=
      Option.measurable_some hU; have himg : MeasurableSet (Option.some '' B) :=
      Option.measurableEmbedding_some.measurableSet_image.mpr hB; rw [Measure.map_apply (h_eval_meas
      (k + (d + 1))) hU, Measure.restrict_apply ((h_eval_meas (k + (d + 1))) hU), Measure.map_apply
      Option.measurable_some hU]
    have hset : (fun ω : PathSpace E ↦ ω (k + (d + 1))) ⁻¹' U ∩ (S ∩ {ω : PathSpace E | ((k + (d +
      1) : ℕ) : ℕ∞) < tauPartial ω}) = (S ∩ {ω : PathSpace E | ((k + d : ℕ) : ℕ∞) < tauPartial ω}) ∩
      (fun ω : PathSpace E ↦ ω ((k + d) + 1)) ⁻¹' (Option.some '' B) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, B, ←
        Nat.add_assoc]; rw [lt_tauPartial_iff ω (k + d + 1), lt_tauPartial_iff ω (k + d)]; refine
        ⟨fun ⟨hωU, hωS, hlt⟩ ↦ ⟨⟨hωS, fun r hr ↦ hlt r (Nat.le_succ_of_le hr)⟩, ?_⟩, fun ⟨⟨hωS,
        hlt⟩, y, hyU, h1⟩ ↦ ⟨h1 ▸ hyU, hωS, fun r hr ↦ ?_⟩⟩
      · rcases h1 : ω (k + d + 1) with _ | y
        · exact (hlt (k + d + 1) le_rfl h1).elim
        · exact ⟨y, h1 ▸ hωU, rfl⟩
      · rcases Nat.of_le_succ hr with hrd | rfl
        · exact hlt r hrd
        · rw [← h1]; exact Option.some_ne_none y
    have hS_kd : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) (k + d)] (S ∩ {ω :
      PathSpace E | ((k + d : ℕ) : ℕ∞) < tauPartial ω}) := ((Filtration.piLE (X := fun _ : ℕ ↦
      Option E)).mono (Nat.le_add_right k d) S hS).inter (measurableSet_lt_tauPartial_piLE (k + d));
      rw [hset, probX_def, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac (some x))
      (extKernel P) (k + d) hS_kd himg]; have hmeas_g : Measurable (fun z : Option E ↦ extKernel P z
      (Option.some '' B)) := (extKernel P).measurable_coe himg; rw [← probX_def P hP (some x), ←
      lintegral_map hmeas_g (h_eval_meas (k + d)) (μ := (probX P hP (some x)).restrict (S ∩ {ω :
      PathSpace E | ((k + d : ℕ) : ℕ∞) < tauPartial ω})), ih, lintegral_map hmeas_g
      Option.measurable_some]
    have hstep : (fun y : E ↦ extKernel P (some y) (Option.some '' B)) = fun y : E ↦ (P ^ 1) y B :=
      (by ext y; rw [pow_one, extKernel_apply_some, extMeasure_image_some (P y) hB]); change ∫⁻ y,
      extKernel P (some y) (Option.some '' B) ∂measureAct P d (condStateMeasure P hP x k S) =
      (measureAct P (d + 1) (condStateMeasure P hP x k S)) B; rw [hstep, ← measureAct_apply P 1
      (measureAct P d (condStateMeasure P hP x k S)) hB, measureAct_add]
private theorem probX_real_inter_lt_tauPartial_add {P : Kernel E E} (hP : IsSubMarkovKernel P) (x :
    E) (k : ℕ) {S : Set (PathSpace E)} (hS : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option
    E) k] S) (d : ℕ) : (probX P hP (some x)).real (S ∩ {ω : PathSpace E | ((k + d : ℕ) : ℕ∞) <
    tauPartial ω}) = measureSemigrpPair P d (condStateMeasure P hP x k S) (fun _ ↦ (1 : ℝ)) := by
  have h := congrArg (fun ρ : Measure (Option E) ↦ ρ.real Set.univ)
    (probX_restrict_inter_lt_tauPartial_map_eval hP x k hS d); rw [hP.measureSemigrpPair_const_one d
    (condStateMeasure P hP x k S)]; simpa [measureReal_def, Measure.map_apply (measurable_pi_apply
    (k + d)) MeasurableSet.univ, Measure.map_apply Option.measurable_some MeasurableSet.univ] using
    h
private theorem pow_two_mul_le_measureSemigrpPair_nu (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q
    α etaRatioBound) {d : ℕ} (hd : d ≤ 2 * t) : θ₀ ^ (2 * t) ≤ measureSemigrpPair P d ν (fun _ ↦ (1
    : ℝ)) := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu; have : IsFiniteMeasure (measureAct P d ν) :=
    hQ.periodic.subMarkov.isFiniteMeasure_measureAct d ν; rw
    [hQ.periodic.subMarkov.measureSemigrpPair_const_one, measureReal_def]; refine
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp ?_
  calc
    ENNReal.ofReal (θ₀ ^ (2 * t)) = (measureAct P (2 * t) ν) Set.univ := by
      rw [hQ.measureAct_mul_t_nu 2, smul_apply, measure_univ, smul_eq_mul, mul_one, ← pow_mul,
        Nat.mul_comm t 2]
    _ = (measureAct P (2 * t - d) (measureAct P d ν)) Set.univ := by
      rw [measureAct_add, Nat.add_sub_of_le hd]
    _ ≤ (measureAct P d ν) Set.univ := hQ.periodic.subMarkov.measureAct_univ_le _ _
private theorem tendsto_scaled_probX_inter_lt_tauPartial
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {i₀ : Fin t} {x : E}
    (hx_part : x ∈ A i₀) (hx : x ∈ posEtaSet P t A η) (k : ℕ) {S : Set (PathSpace E)}
    (hS : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] S) :
    let r : Fin t := cyclicIndex hQ.periodic (i₀.1 + k)
    let scale : ℕ → ℝ := fun m ↦ (θ₀ ^ (t + (m - k) % t))⁻¹ * θ₀ ^ (t - r.1) * θ₀ ^ k *
      periodicHarmonic P t A θ₀ η x * measureSemigrpPair P (r.1 + (m - k) % t) ν (fun _ ↦ (1 : ℝ))
    Tendsto (fun m : ℕ ↦ ((θ₀ ^ (m - k))⁻¹ * (probX P hQ.periodic.subMarkov (some x)).real
      (S ∩ {ω : PathSpace E | (m : ℕ∞) < tauPartial ω})) / scale m) atTop
      (𝓝 (∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω
        ∂(probX P hQ.periodic.subMarkov (some x)))) := by
  intro r scale; have ht : 0 < t := hQ.periodic.period_pos; have hHx :=
    (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp hx; let μS : Measure E := condStateMeasure P
    hQ.periodic.subMarkov x k S; have hμS_le : μS ≤ (P ^ k) x := condStateMeasure_le_pow P
    hQ.periodic.subMarkov x k S; have hμS_compl : μS (A r)ᶜ = 0 := nonpos_iff_eq_zero.mp ((hμS_le (A
    r)ᶜ).trans_eq (hQ.periodic.pow_apply_compl_cyclicIndex k i₀ hx_part)); have hμS_restr :
    μS.restrict (A r) = μS := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμS_compl)
  have hIntV : Integrable (semigrpOp P (t - r.1) V) (μS.restrict (A r)) := by
    rw [hμS_restr]; exact (integrable_semigrpOp_of_add k (t - r.1) (hQ.integrable_V_pow (k + (t -
      r.1)) x)).mono_measure hμS_le
  have hη_μS : measureSemigrpPair P (t - r.1) (μS.restrict (A r)) η = θ₀ ^ (t - r.1) * θ₀ ^ k *
    periodicHarmonic P t A θ₀ η x * ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX P
    hQ.periodic.subMarkov (some x)) := by
    rw [hμS_restr, measureSemigrpPair_def]
    have hcongr : ∀ᵐ y ∂μS, semigrpOp P (t - r.1) η y = θ₀ ^ (t - r.1) * periodicHarmonic P t A θ₀ η
      y := by
      filter_upwards [ae_iff.mpr hμS_compl] with y hy; rw [hQ.periodic.periodicHarmonic_of_mem θ₀ η
        hy, etaStep_def, mul_inv_cancel_left₀ (pow_ne_zero _ hQ.theta0_pos.ne')]
    rw [integral_congr_ae hcongr, integral_const_mul, setIntegral_qMartingaleDensity_eq hQ x k S];
      have hθk : θ₀ ^ k ≠ 0 := pow_ne_zero k hQ.theta0_pos.ne'
    calc
      θ₀ ^ (t - r.1) * ∫ y, periodicHarmonic P t A θ₀ η y ∂μS =
        θ₀ ^ (t - r.1) * (θ₀ ^ k * (θ₀ ^ k)⁻¹) *
          (∫ y, periodicHarmonic P t A θ₀ η y ∂μS) *
          (periodicHarmonic P t A θ₀ η x / periodicHarmonic P t A θ₀ η x) := by
        rw [mul_inv_cancel₀ hθk, div_self hHx.ne', mul_one, mul_one]
      _ = θ₀ ^ (t - r.1) * θ₀ ^ k * periodicHarmonic P t A θ₀ η x * ((θ₀ ^ k)⁻¹ * (∫ y,
        periodicHarmonic P t A θ₀ η y ∂μS) /
            periodicHarmonic P t A θ₀ η x) := by ring
  let c_min : ℝ := θ₀ ^ (3 * t + k) * periodicHarmonic P t A θ₀ η x; have hc_min_pos : 0 < c_min :=
    mul_pos (pow_pos hQ.theta0_pos _) hHx
  have hscale_ge : ∀ m : ℕ, c_min ≤ scale m := fun m ↦ by
    dsimp [scale, c_min]; have hmod_lt : (m - k) % t < t := Nat.mod_lt (m - k) ht; have hr_lt : r.1
      < t := r.2; have h1 : 1 ≤ (θ₀ ^ (t + (m - k) % t))⁻¹ := (one_le_inv₀ (pow_pos hQ.theta0_pos
      _)).mpr (pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one); have h2 : θ₀ ^ t ≤ θ₀ ^ (t - r.1) :=
      pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (Nat.sub_le t r.1)
    have h3 : θ₀ ^ (2 * t) ≤ measureSemigrpPair P (r.1 + (m - k) % t) ν (fun _ ↦ (1 : ℝ)) :=
      pow_two_mul_le_measureSemigrpPair_nu hQ (by omega)
    have h_prod : θ₀ ^ t * θ₀ ^ k * periodicHarmonic P t A θ₀ η x * θ₀ ^ (2 * t) = θ₀ ^ (3 * t + k)
      * periodicHarmonic P t A θ₀ η x := by
      rw [show 3 * t + k = t + k + 2 * t by ring, pow_add, pow_add]; ring
    rw [← h_prod]
    have h_step1 : θ₀ ^ t ≤ (θ₀ ^ (t + (m - k) % t))⁻¹ * θ₀ ^ (t - r.1) := by
      simpa only [one_mul] using mul_le_mul h1 h2 (pow_nonneg hQ.theta0_pos.le _) (inv_nonneg.mpr
        (pow_nonneg hQ.theta0_pos.le _))
    have h_step2 : θ₀ ^ t * θ₀ ^ k * periodicHarmonic P t A θ₀ η x ≤ (θ₀ ^ (t + (m - k) % t))⁻¹ * θ₀
      ^ (t - r.1) * θ₀ ^ k * periodicHarmonic P t A θ₀ η x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_step1 (pow_nonneg hQ.theta0_pos.le k)) hHx.le; exact mul_le_mul
      h_step2 h3 (pow_nonneg hQ.theta0_pos.le _) (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr
      (pow_nonneg hQ.theta0_pos.le _)) (pow_nonneg hQ.theta0_pos.le _)) (pow_nonneg hQ.theta0_pos.le
      _)) hHx.le)
  let C_err : ℝ := cPrimeQ t V ν θ₀ C_Q α etaRatioBound * measureSemigrpPair P (t - r.1)
    (μS.restrict (A r)) V / c_min
  have hV_nonneg : 0 ≤ measureSemigrpPair P (t - r.1) (μS.restrict (A r)) V := by
    rw [measureSemigrpPair_def]; exact integral_nonneg fun y ↦ semigrpOp_nonneg _ hQ.V_nonneg y
  have hbound : ∀ᶠ m : ℕ in atTop, |((θ₀ ^ (m - k))⁻¹ * (probX P hQ.periodic.subMarkov (some
    x)).real (S ∩ {ω : PathSpace E | (m : ℕ∞) < tauPartial ω})) / scale m - ∫ ω in S,
    qMartingaleDensity P t A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov (some x))| ≤ C_err * α ^ ((m
    - k) / t - 1) := by
    filter_upwards [eventually_ge_atTop (k + t)] with m hm; let d : ℕ := m - k; have hm_eq : m = k +
      d := (Nat.add_sub_of_le (by omega : k ≤ m)).symm; let n : ℕ := d / t; have hn : 1 ≤ n :=
      (Nat.le_div_iff_mul_le ht).mpr (by omega); let j : Fin t := ⟨d % t, Nat.mod_lt d ht⟩; have
      hd_eq : d = n * t + j.1 := (by dsimp [n, j]; have hdiv := Nat.div_add_mod d t; linarith)
    have hscale_pos : 0 < scale m := hc_min_pos.trans_le (hscale_ge m)
    have hprob_eq : (probX P hQ.periodic.subMarkov (some x)).real (S ∩ {ω : PathSpace E | (m : ℕ∞) <
      tauPartial ω}) = measureSemigrpPair P (n * t + j.1) (μS.restrict (A r)) (fun _ ↦ (1 : ℝ)) :=
      by
      rw [hμS_restr, hm_eq, probX_real_inter_lt_tauPartial_add hQ.periodic.subMarkov x k hS d,
        hd_eq]
    have hest := thm_eta_periodic_measure_restrict hQ r hIntV hQ.memBV_const_one hn j
    have hsub_eq : (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - r.1) (μS.restrict (A r)) η *
      measureSemigrpPair P (r.1 + j.1) ν (fun _ ↦ (1 : ℝ)) = scale m * ∫ ω in S, qMartingaleDensity
      P t A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov (some x)) := by
      rw [hη_μS]; dsimp [scale, j, d]; ring
    change |((θ₀ ^ d)⁻¹ * (probX P hQ.periodic.subMarkov (some x)).real (S ∩ {ω : PathSpace E | (m :
      ℕ∞) < tauPartial ω})) / scale m - ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX P
      hQ.periodic.subMarkov (some x))| ≤ _; rw [hprob_eq]
    have hdiv_sub : ((θ₀ ^ d)⁻¹ * measureSemigrpPair P (n * t + j.1) (μS.restrict (A r)) (fun _ ↦
      1)) / scale m - ∫ ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov
      (some x)) = ((θ₀ ^ (n * t + j.1))⁻¹ * measureSemigrpPair P (n * t + j.1) (μS.restrict (A r))
      (fun _ ↦ 1) - (θ₀ ^ (t + j.1))⁻¹ * measureSemigrpPair P (t - r.1) (μS.restrict (A r)) η *
      measureSemigrpPair P (r.1 + j.1) ν (fun _ ↦ 1)) / scale m := by
      rw [sub_div, hsub_eq, mul_div_cancel_left₀ _ hscale_pos.ne', ← hd_eq]
    rw [hdiv_sub, abs_div, abs_of_pos hscale_pos]; refine (div_le_div₀ (mul_nonneg (mul_nonneg
      hQ.cPrimeQ_nonneg (pow_nonneg hQ.alpha_pos.le _)) hV_nonneg) hest hc_min_pos (hscale_ge
      m)).trans_eq ?_
    dsimp [C_err, n, d]; ring
  have h_idx_atTop : Tendsto (fun m : ℕ ↦ (m - k) / t - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨k + (b + 1) * t, fun m hm ↦ by
      have := (Nat.le_div_iff_mul_le ht).mpr (by omega : (b + 1) * t ≤ m - k); omega⟩
  have h_err_zero : Tendsto (fun m : ℕ ↦ C_err * α ^ ((m - k) / t - 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le
      hQ.alpha_lt_one).comp h_idx_atTop).const_mul C_err
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hbound) h_err_zero)
/-- **Theorem 5.1 (i): Penalization Convergence to the `Q`-Process (`\label{cor:Q-proc-periodic}`,
`\eqref{eq:Q-proc-sg}`, `note_periodic_2022_10_21.tex` lines 690–695 & 734–767)**: For. -/
theorem thm_Q_process_penalization_tendsto (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) {x : E} (hx : x ∈ posEtaSet P t A η) (k : ℕ) {S : Set (PathSpace E)} (hS :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) k] S) : Tendsto (fun m : ℕ ↦ (probX P
    hQ.periodic.subMarkov (some x)).real (S ∩ {ω : PathSpace E | (m : ℕ∞) < tauPartial ω}) / (probX
    P hQ.periodic.subMarkov (some x)).real {ω : PathSpace E | (m : ℕ∞) < tauPartial ω}) atTop (𝓝 (∫
    ω in S, qMartingaleDensity P t A θ₀ η x k ω ∂(probX P hQ.periodic.subMarkov (some x)))) := by
  rcases hQ.periodic.exists_mem x with ⟨i₀, hx_part⟩; let r : Fin t := cyclicIndex hQ.periodic (i₀.1
    + k); let scale : ℕ → ℝ := fun m ↦ (θ₀ ^ (t + (m - k) % t))⁻¹ * θ₀ ^ (t - r.1) * θ₀ ^ k *
    periodicHarmonic P t A θ₀ η x * measureSemigrpPair P (r.1 + (m - k) % t) ν (fun _ ↦ (1 : ℝ));
    have hnum := tendsto_scaled_probX_inter_lt_tauPartial hQ hx_part hx k hS; have hden :=
    tendsto_scaled_probX_inter_lt_tauPartial hQ hx_part hx k (S := Set.univ) MeasurableSet.univ;
    simp only [Set.univ_inter, Measure.restrict_univ, hQ.integral_qMartingaleDensity hx k] at hden;
    have hquo := hnum.div hden one_ne_zero; rw [div_one] at hquo; refine hquo.congr' ?_
  filter_upwards [eventually_ge_atTop k] with m _; have hθ_ne : (θ₀ ^ (m - k))⁻¹ ≠ 0 := inv_ne_zero
    (pow_ne_zero _ hQ.theta0_pos.ne'); have hHx := (hQ.mem_posEtaSet_iff_periodicHarmonic_pos x).mp
    hx
  have hnu_pos : 0 < measureSemigrpPair P (r.1 + (m - k) % t) ν (fun _ ↦ (1 : ℝ)) := (pow_pos
    hQ.theta0_pos (2 * t)).trans_le (pow_two_mul_le_measureSemigrpPair_nu hQ
        (by have := r.2; have := Nat.mod_lt (m - k) hQ.periodic.period_pos; omega))
  have hscale_ne : scale m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero
    (pow_ne_zero _ hQ.theta0_pos.ne')) (pow_ne_zero _ hQ.theta0_pos.ne')) (pow_ne_zero _
    hQ.theta0_pos.ne')) hHx.ne') hnu_pos.ne'; change (((θ₀ ^ (m - k))⁻¹ * (probX P
    hQ.periodic.subMarkov (some x)).real (S ∩ {ω : PathSpace E | (m : ℕ∞) < tauPartial ω})) / scale
    m) / (((θ₀ ^ (m - k))⁻¹ * (probX P hQ.periodic.subMarkov (some x)).real {ω : PathSpace E | (m :
    ℕ∞) < tauPartial ω}) / scale m) = _; rw [div_div_div_cancel_right₀ hscale_ne, mul_div_mul_left _
    _ hθ_ne]
/-- Under `HasAperiodicQEstimate`, `periodicHarmonic` agrees `ν`-a.e. with `η`, is integrable. -/
theorem HasAperiodicQEstimate.integrable_and_integral_periodicHarmonic_nu (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) : Integrable (periodicHarmonic P t A
    θ₀ η) ν ∧ ∫ x, periodicHarmonic P t A θ₀ η x ∂ν = 1 := by
  have hae : periodicHarmonic P t A θ₀ η =ᵐ[ν] η := by
    filter_upwards [ae_iff.mpr hQ.nu_support_A0] with x hx; exact
      hQ.periodicHarmonic_eq_eta_of_mem_A0 hx
  exact ⟨hQ.integrable_eta_nu.congr hae.symm, (integral_congr_ae hae).trans hQ.integral_eta_nu⟩
/-- Under `HasAperiodicQEstimate`, `periodicHarmonic` is integrable under `measureAct P m ν`. -/
theorem HasAperiodicQEstimate.integrable_and_pair_periodicHarmonic_measureAct_nu (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (m : ℕ) : Integrable (periodicHarmonic
    P t A θ₀ η) (measureAct P m ν) ∧ measureSemigrpPair P m ν (periodicHarmonic P t A θ₀ η) = θ₀ ^ m
    := by
  rcases hQ.integrable_and_integral_periodicHarmonic_nu with ⟨hInt_nu, hint_nu⟩
  have hpair : measureSemigrpPair P m ν (periodicHarmonic P t A θ₀ η) = θ₀ ^ m := by
    rw [measureSemigrpPair_def, funext (hQ.semigrpOp_periodicHarmonic m), integral_const_mul,
      hint_nu, mul_one]
  refine ⟨?_, hpair⟩
  rw [measureAct_def, Measure.integrable_bind_iff (P ^ m).measurable
    hQ.measurable_periodicHarmonic.aestronglyMeasurable]; refine ⟨Eventually.of_forall
    (hQ.integrable_periodicHarmonic_pow m), ?_⟩
  have hnorm : (fun a ↦ ∫ x, ‖periodicHarmonic P t A θ₀ η x‖ ∂(P ^ m) a) = fun a ↦ θ₀ ^ m *
    periodicHarmonic P t A θ₀ η a := by
    ext a; simp_rw [Real.norm_eq_abs, abs_of_nonneg (hQ.periodicHarmonic_nonneg _), ←
      semigrpOp_def]; exact hQ.semigrpOp_periodicHarmonic m a
  rw [hnorm]; exact hInt_nu.const_mul (θ₀ ^ m)
private theorem integrable_mul_periodicHarmonic_measureAct_nu (hQ : HasAperiodicQEstimate P t A V η
    ν θ₀ C_Q α etaRatioBound) (m : ℕ) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ
    y| ≤ M) : Integrable (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) (measureAct P m ν) := by
  refine ((hQ.integrable_and_pair_periodicHarmonic_measureAct_nu m).1.const_mul (max M 0)).mono'
    (hφ_meas.mul hQ.measurable_periodicHarmonic).aestronglyMeasurable (Eventually.of_forall fun y ↦
    ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ.periodicHarmonic_nonneg y)]; exact
    mul_le_mul_of_nonneg_right ((hφ_bdd y).trans (le_max_left M 0)) (hQ.periodicHarmonic_nonneg y)
private theorem measureAct_nu_compl_cyclicIndex (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) (m : ℕ) : (measureAct P m ν) (A (cyclicIndex hQ.periodic m))ᶜ = 0 := by
  simpa using hQ.periodic.measureAct_compl_cyclicIndex m ⟨0, hQ.periodic.period_pos⟩
    hQ.nu_support_A0
/-- For every `i : Fin t`, `periodicComponentMeasure P t θ₀ ν η i.1` is concentrated on `A i`. -/
theorem HasAperiodicQEstimate.periodicComponentMeasure_support (hQ : HasAperiodicQEstimate P t A V η
    ν θ₀ C_Q α etaRatioBound) (i : Fin t) : periodicComponentMeasure P t θ₀ ν η i.1 (A i)ᶜ = 0 ∧
    periodicComponentMeasure P t θ₀ ν η i.1 (posEtaSet P t A η)ᶜ = 0 := by
  have hcompl_i : (measureAct P i.1 ν) (A i)ᶜ = 0 := by
    simpa [cyclicIndex_coe] using measureAct_nu_compl_cyclicIndex hQ i.1
  rw [periodicComponentMeasure_def]; refine ⟨?_, ?_⟩
  · rw [smul_apply, withDensity_apply _ (hQ.periodic.measurableSet_part i).compl,
      Measure.restrict_eq_zero.mpr hcompl_i, lintegral_zero_measure, smul_zero]
  · rw [smul_apply, withDensity_apply _ hQ.measurableSet_posEtaSet.compl]
    have hzero : ∀ᵐ x ∂(measureAct P i.1 ν).restrict (posEtaSet P t A η)ᶜ, ENNReal.ofReal (semigrpOp
      P (t - i.1) η x) = 0 := by
      filter_upwards [ae_restrict_mem hQ.measurableSet_posEtaSet.compl, ae_restrict_of_ae
        (ae_iff.mpr hcompl_i)] with x hx_not hx_i; exact ENNReal.ofReal_eq_zero.mpr (not_lt.mp fun
        hpos ↦ hx_not ((hQ.periodic.mem_posEtaSet_iff_of_mem η hx_i).mpr hpos))
    rw [(lintegral_congr_ae hzero).trans lintegral_zero, smul_zero]
/-- For every `i : Fin t` and bounded measurable `φ : E → ℝ`, `∫ x, φ x. -/
theorem HasAperiodicQEstimate.integral_periodicComponentMeasure (hQ : HasAperiodicQEstimate P t A V
    η ν θ₀ C_Q α etaRatioBound) (i : Fin t) {φ : E → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀
    y, |φ y| ≤ M) : ∫ x, φ x ∂(periodicComponentMeasure P t θ₀ ν η i.1) = (θ₀ ^ i.1)⁻¹ *
    measureSemigrpPair P i.1 ν (fun y ↦ φ y * etaStep P θ₀ η (t - i.1) y) ∧ ∫ x, φ x
    ∂(periodicComponentMeasure P t θ₀ ν η i.1) = (θ₀ ^ i.1)⁻¹ * measureSemigrpPair P i.1 ν (fun y ↦
    φ y * periodicHarmonic P t A θ₀ η y) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have hcompl_i : (measureAct P i.1 ν) (A i)ᶜ = 0 := by
    simpa [cyclicIndex_coe] using measureAct_nu_compl_cyclicIndex hQ i.1
  have h2 : ∫ x, φ x ∂(periodicComponentMeasure P t θ₀ ν η i.1) = (θ₀ ^ i.1)⁻¹ * measureSemigrpPair
    P i.1 ν (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) := by
    rw [periodicComponentMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr
      (pow_nonneg hQ.theta0_pos.le t)), smul_eq_mul, integral_withDensity_eq_integral_toReal_smul
      ((measurable_semigrpOp P (t - i.1) hQ.measurable_eta).ennreal_ofReal) (Eventually.of_forall
      fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae : ∀ᵐ y ∂measureAct P i.1 ν, (ENNReal.ofReal (semigrpOp P (t - i.1) η y)).toReal • φ y =
      θ₀ ^ (t - i.1) * (φ y * periodicHarmonic P t A θ₀ η y) := by
      filter_upwards [ae_iff.mpr hcompl_i] with y hy; rw [ENNReal.toReal_ofReal (semigrpOp_nonneg _
        hQ.eta_nonneg y), smul_eq_mul, hQ.periodic.periodicHarmonic_of_mem θ₀ η hy, etaStep_def,
        mul_left_comm (θ₀ ^ (t - i.1)) (φ y), mul_inv_cancel_left₀ (pow_ne_zero _
        hQ.theta0_pos.ne'), mul_comm]
    rw [integral_congr_ae hae, integral_const_mul, ← measureSemigrpPair_eq_integral_measureAct i.1 ν
      (integrable_mul_periodicHarmonic_measureAct_nu hQ i.1 hφ_meas hφ_bdd)]
    have hpow : (θ₀ ^ t)⁻¹ * θ₀ ^ (t - i.1) = (θ₀ ^ i.1)⁻¹ := by
      have h1 : θ₀ ^ t = θ₀ ^ i.1 * θ₀ ^ (t - i.1) := (by rw [← pow_add, Nat.add_sub_of_le i.2.le]);
        rw [h1, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hQ.theta0_pos.ne'), mul_one]
    rw [← mul_assoc, hpow]
  have hpair_eq : measureSemigrpPair P i.1 ν (fun y ↦ φ y * etaStep P θ₀ η (t - i.1) y) =
    measureSemigrpPair P i.1 ν (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) := by
    have hidx : cyclicIndex hQ.periodic (0 + i.1) = i := by rw [Nat.zero_add, cyclicIndex_coe]
    rw [hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex i.1 ⟨0, hQ.periodic.period_pos⟩
      hQ.nu_support_A0 (fun y ↦ φ y * etaStep P θ₀ η (t - i.1) y),
      hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex i.1 ⟨0, hQ.periodic.period_pos⟩
      hQ.nu_support_A0 (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y), hidx]; congr 1; ext y;
      by_cases hy : y ∈ A i
    · simp [Set.indicator_of_mem hy, hQ.periodic.periodicHarmonic_of_mem θ₀ η hy]
    · simp [Set.indicator_of_notMem hy]
  exact ⟨h2.trans (by rw [hpair_eq]), h2⟩
/-- Shift identity for `periodicComponentMeasure`: for all `i j : Fin t` and bounded. -/
theorem HasAperiodicQEstimate.measureSemigrpPair_etaStep_eq_integral_periodicComponentMeasure (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i j : Fin t) {φ : E → ℝ} (hφ_meas :
    Measurable φ) {M : ℝ} (hφ_bdd : ∀ y, |φ y| ≤ M) : (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P
    (i.1 + j.1) ν (fun y ↦ φ y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) = ∫ x, φ x
    ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) := by
  let r : Fin t := cyclicIndex hQ.periodic (i.1 + j.1); have hr : r.1 = (i.1 + j.1) % t :=
    val_cyclicIndex hQ.periodic (i.1 + j.1); rw [← hr, (hQ.integral_periodicComponentMeasure r
    hφ_meas hφ_bdd).2]
  have hpair_H : measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ φ y * etaStep P θ₀ η (2 * t - i.1 -
    j.1) y) = measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) := by
    have hidx : cyclicIndex hQ.periodic (0 + (i.1 + j.1)) = r := by rw [Nat.zero_add]
    rw [hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (i.1 + j.1) ⟨0,
      hQ.periodic.period_pos⟩ hQ.nu_support_A0 (fun y ↦ φ y * etaStep P θ₀ η (2 * t - i.1 - j.1) y),
      hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (i.1 + j.1) ⟨0,
      hQ.periodic.period_pos⟩ hQ.nu_support_A0 (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y), hidx];
      congr 1; ext y; by_cases hy : y ∈ A r
    · simp [Set.indicator_of_mem hy, hQ.etaStep_two_mul_sub_eq_periodicHarmonic i j.2 hy]
    · simp [Set.indicator_of_notMem hy]
  rw [hpair_H]; have hi : i.1 < t := i.2; have hj : j.1 < t := j.2; by_cases hij : i.1 + j.1 < t
  · have hr_eq : r.1 = i.1 + j.1 := by rw [hr, Nat.mod_eq_of_lt hij]
    rw [hr_eq]
  · have hr_eq : r.1 = i.1 + j.1 - t := by
      rw [hr, Nat.mod_eq_sub_mod (not_lt.mp hij)]; exact Nat.mod_eq_of_lt (by omega)
    rw [show i.1 + j.1 = t + r.1 by omega,
      measureSemigrpPair_eq_integral_measureAct (t + r.1) ν
        (integrable_mul_periodicHarmonic_measureAct_nu hQ (t + r.1) hφ_meas hφ_bdd),
      ← measureAct_add P t r.1 ν, hQ.measureAct_t_nu, measureAct_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg hQ.theta0_pos.le t), smul_eq_mul,
      ← measureSemigrpPair_eq_integral_measureAct r.1 ν
        (integrable_mul_periodicHarmonic_measureAct_nu hQ r.1 hφ_meas hφ_bdd),
      pow_add, mul_inv, mul_comm (θ₀ ^ t)⁻¹, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero t hQ.theta0_pos.ne')]
/-- For every `i : Fin t`, `periodicComponentMeasure P t θ₀ ν η i.1` is a probability measure. -/
theorem HasAperiodicQEstimate.isProbabilityMeasure_periodicComponentMeasure (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t) : IsProbabilityMeasure
    (periodicComponentMeasure P t θ₀ ν η i.1) := by
  constructor
  have hreal : (periodicComponentMeasure P t θ₀ ν η i.1).real Set.univ = 1 := by
    have h1 := (hQ.integral_periodicComponentMeasure i
      (φ := fun _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ ↦ by simp)).2
    simpa only [one_mul, integral_const, smul_eq_mul, mul_one,
      (hQ.integrable_and_pair_periodicHarmonic_measureAct_nu i.1).2, inv_mul_cancel₀ (pow_ne_zero
      i.1 hQ.theta0_pos.ne')] using h1
  have hInt : Integrable (fun x ↦ semigrpOp P (t - i.1) η x) (measureAct P i.1 ν) := by
    have hcompl_i : (measureAct P i.1 ν) (A i)ᶜ = 0 := by
      simpa [cyclicIndex_coe] using measureAct_nu_compl_cyclicIndex hQ i.1
    refine ((hQ.integrable_and_pair_periodicHarmonic_measureAct_nu i.1).1.const_mul (θ₀ ^ (t -
      i.1))).congr ?_
    filter_upwards [ae_iff.mpr hcompl_i] with y hy; rw [hQ.periodic.periodicHarmonic_of_mem θ₀ η hy,
      etaStep_def, mul_inv_cancel_left₀ (pow_ne_zero _ hQ.theta0_pos.ne')]
  have hne_top : periodicComponentMeasure P t θ₀ ν η i.1 Set.univ ≠ ⊤ := by
    rw [periodicComponentMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun y ↦ semigrpOp_nonneg _ hQ.eta_nonneg y)]; exact ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, hreal, ENNReal.ofReal_one]
/-- Cyclic one-step action of `qProcKernel` on `periodicComponentMeasure`: `measureAct. -/
theorem HasAperiodicQEstimate.measureAct_qProcKernel_periodicComponentMeasure (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t) : measureAct (qProcKernel
    P t A θ₀ η) 1 (periodicComponentMeasure P t θ₀ ν η i.1) = periodicComponentMeasure P t θ₀ ν η
    ((i.1 + 1) % t) := by
  let r : Fin t := cyclicIndex hQ.periodic (i.1 + 1); have hr : r.1 = (i.1 + 1) % t :=
    val_cyclicIndex hQ.periodic (i.1 + 1); rw [← hr]; have : IsProbabilityMeasure
    (periodicComponentMeasure P t θ₀ ν η i.1) := hQ.isProbabilityMeasure_periodicComponentMeasure i;
    have : IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η r.1) :=
    hQ.isProbabilityMeasure_periodicComponentMeasure r; have : IsFiniteMeasure (measureAct
    (qProcKernel P t A θ₀ η) 1 (periodicComponentMeasure P t θ₀ ν η i.1)) :=
    hQ.isSubMarkovKernel_qProcKernel.isFiniteMeasure_measureAct 1 _; ext B hB; rw [←
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ B) (measure_ne_top _ B)]; change (measureAct
    (qProcKernel P t A θ₀ η) 1 (periodicComponentMeasure P t θ₀ ν η i.1)).real B =
    (periodicComponentMeasure P t θ₀ ν η r.1).real B; let φ : E → ℝ := B.indicator (fun _ ↦ (1 :
    ℝ)); have hφ_meas : Measurable φ := measurable_const.indicator hB
  have hφ_bdd : ∀ y, |φ y| ≤ 1 := fun y ↦ by by_cases hy : y ∈ B <;> simp [φ, hy]
  rw [← hQ.isSubMarkovKernel_qProcKernel.measureSemigrpPair_indicator_one 1 _ hB,
    measureSemigrpPair_def]; have hcongr_q : (fun x ↦ semigrpOp (qProcKernel P t A θ₀ η) 1 φ x) =
    qProcStepOp P t A θ₀ η 1 φ := funext fun x ↦ (semigrpOp_def _ 1 φ x).trans
    (hQ.integral_qProcKernel_pow 1 hφ_meas hφ_bdd x)
  have hStep_meas : Measurable (qProcStepOp P t A θ₀ η 1 φ) := by
    rw [← hcongr_q]; have : IsFiniteKernel (qProcKernel P t A θ₀ η) :=
      hQ.isSubMarkovKernel_qProcKernel.isFiniteKernel; exact measurable_semigrpOp (qProcKernel P t A
      θ₀ η) 1 hφ_meas
  have hStep_bdd : ∀ x, |qProcStepOp P t A θ₀ η 1 φ x| ≤ 1 := fun x ↦ by
    rw [← hcongr_q]
    exact (abs_semigrpOp_le _ 1 φ x).trans ((semigrpOp_mono
      (hQ.isSubMarkovKernel_qProcKernel.integrable_of_bdd 1 x hφ_meas hφ_bdd).norm
      (hQ.isSubMarkovKernel_qProcKernel.integrable_of_bdd 1 x measurable_const
          (M := 1) (fun _ ↦ by simp))
        hφ_bdd).trans
        (hQ.isSubMarkovKernel_qProcKernel.semigrpOp_const_one_le_one 1 x))
  rw [hcongr_q, (hQ.integral_periodicComponentMeasure i hStep_meas hStep_bdd).2]
  have hfn : (fun z ↦ qProcStepOp P t A θ₀ η 1 φ z * periodicHarmonic P t A θ₀ η z) = fun z ↦ θ₀⁻¹ *
    semigrpOp P 1 (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) z := by
    ext z; rw [mul_comm, qProcStepOp_mul_periodicHarmonic hQ hφ_meas hφ_bdd 1 z, pow_one]
  have hcomp : measureSemigrpPair P i.1 ν (fun z ↦ θ₀⁻¹ * semigrpOp P 1 (fun y ↦ φ y *
    periodicHarmonic P t A θ₀ η y) z) = θ₀⁻¹ * measureSemigrpPair P (i.1 + 1) ν (fun y ↦ φ y *
    periodicHarmonic P t A θ₀ η y) := by
    rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]; refine
      integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    rw [semigrpOp_const_mul, ← semigrpOp_add_steps i.1 1 (integrable_mul_periodicHarmonic_of_bdd hQ
      hφ_meas hφ_bdd (i.1 + 1) x)]
  rw [hfn, hcomp, ← mul_assoc, ← mul_inv, ← pow_succ]
  have hrhs : (periodicComponentMeasure P t θ₀ ν η r.1).real B = (θ₀ ^ r.1)⁻¹ * measureSemigrpPair P
    r.1 ν (fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) := by
    have h_ind := (hQ.integral_periodicComponentMeasure r hφ_meas hφ_bdd).2; dsimp [φ] at h_ind; rw
      [integral_indicator hB] at h_ind; simpa using h_ind
  rw [hrhs]; have hi_lt : i.1 < t := i.2; by_cases hi1 : i.1 + 1 < t
  · rw [show r.1 = i.1 + 1 by rw [hr, Nat.mod_eq_of_lt hi1]]
  · have h_eq : i.1 + 1 = t := by omega
    have hr_eq : r.1 = 0 := by rw [hr, h_eq, Nat.mod_self]
    rw [h_eq, hr_eq, pow_zero, inv_one, one_mul, measureSemigrpPair_eq_integral_measureAct t ν
      (integrable_mul_periodicHarmonic_measureAct_nu hQ t hφ_meas hφ_bdd), hQ.measureAct_t_nu,
      integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hQ.theta0_pos.le t), smul_eq_mul,
      inv_mul_cancel_left₀ (pow_ne_zero t hQ.theta0_pos.ne')]; exact (measureSemigrpPair_zero P ν (f
      := fun y ↦ φ y * periodicHarmonic P t A θ₀ η y) (hφ_meas.mul
      hQ.measurable_periodicHarmonic)).symm
private theorem integrable_const_of_integrable_V_div_etaStep (hQ : HasAperiodicQEstimate P t A V η ν
    θ₀ C_Q α etaRatioBound) {μ' : Measure E} (hμ'_supp : μ' (posEtaSet P t A η)ᶜ = 0) (i : Fin t)
    (hIntV : Integrable (fun x ↦ semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)
    (μ'.restrict (A i))) : Integrable (fun _ : E ↦ (1 : ℝ)) (μ'.restrict (A i)) := by
  have hθ_pos : 0 < θ₀ ^ (t - i.1) := pow_pos hQ.theta0_pos (t - i.1); refine (hIntV.const_mul
    (etaRatioBound * (θ₀ ^ (t - i.1))⁻¹)).mono' measurable_const.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i), ae_restrict_of_ae (ae_iff.mpr
    hμ'_supp)] with x hxi hx_pos; rw [Real.norm_eq_abs, abs_one]; have hη_pos :=
    (hQ.periodic.mem_posEtaSet_iff_of_mem η hxi).mp hx_pos
  have hη_le : semigrpOp P (t - i.1) η x ≤ etaRatioBound * semigrpOp P (t - i.1) V x := by
    rw [← semigrpOp_const_mul]; exact semigrpOp_mono (hQ.integrable_eta_pow (t - i.1) x)
      ((hQ.integrable_V_pow (t - i.1) x).const_mul etaRatioBound) hQ.eta_le_mul_V_all
  rw [etaStep_def, ← mul_div_assoc, le_div_iff₀ (mul_pos (inv_pos.mpr hθ_pos) hη_pos), one_mul];
    exact (mul_le_mul_of_nonneg_left hη_le (inv_nonneg.mpr hθ_pos.le)).trans_eq (by ring)
/-- Pointwise exponential contraction for `qProcSemigrpOp` on `A i ∩ posEtaSet P t A η`. -/
theorem HasAperiodicQEstimate.qProcSemigrpOp_sub_le_of_mem (hQ : HasAperiodicQEstimate P t A V η ν
    θ₀ C_Q α etaRatioBound) {h : E → ℝ} (hh_meas : Measurable h) (hh_int : ∀ m : ℕ, ∀ x : E,
    Integrable (fun y ↦ h y * periodicHarmonic P t A θ₀ η y) ((P ^ m) x)) (hh_BV : ∀ k : Fin t, ∀ x
    ∈ A ⟨0, hQ.periodic.period_pos⟩, |semigrpOp P k.1 (fun y ↦ (A k).indicator h y * etaStep P θ₀ η
    (t - k.1) y) x| ≤ V x) {n : ℕ} (hn : 1 ≤ n) (j i : Fin t) {x : E} (hxi : x ∈ A i) (hx : x ∈
    posEtaSet P t A η) : |qProcSemigrpOp P t A θ₀ η n j.1 h x - (θ₀ ^ (i.1 + j.1))⁻¹ *
    measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)| ≤
    cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * (semigrpOp P (t - i.1) V x / etaStep P θ₀ η
    (t - i.1) x) := by
  let f : E → ℝ := fun y ↦ h y * periodicHarmonic P t A θ₀ η y
  have hf_BV : memBV P t A V f := by
    rw [memBV_iff]; refine ⟨hQ.periodic.period_pos, hh_meas.mul hQ.measurable_periodicHarmonic,
      hh_int, fun k z hz ↦ ?_⟩
    have hfn : (A k).indicator f = fun y ↦ (A k).indicator h y * etaStep P θ₀ η (t - k.1) y := by
      ext y; by_cases hy : y ∈ A k
      · simp [f, Set.indicator_of_mem hy, hQ.periodic.periodicHarmonic_of_mem θ₀ η hy]
      · simp [Set.indicator_of_notMem hy]
    rw [hfn]; exact hh_BV k z hz
  have hsharp := thm_eta_periodic_sharp hQ hf_BV hn j i hxi; have hη_pos :=
    (hQ.periodic.mem_posEtaSet_iff_of_mem η hxi).mp hx; have hθ_pos : 0 < (θ₀ ^ (t - i.1))⁻¹ :=
    inv_pos.mpr (pow_pos hQ.theta0_pos (t - i.1))
  have heta_pos : 0 < etaStep P θ₀ η (t - i.1) x := by rw [etaStep_def]; exact mul_pos hθ_pos hη_pos
  have hsem_eq : semigrpOp P (n * t + j.1) (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) x =
    semigrpOp P (n * t + j.1) f x := by
    have hcompl := hQ.periodic.pow_apply_compl_cyclicIndex (n * t + j.1) i hxi
    have hidx : cyclicIndex hQ.periodic (i.1 + (n * t + j.1)) = cyclicIndex hQ.periodic (i.1 + j.1)
      := (by rw [← Nat.add_assoc, Nat.add_right_comm i.1 (n * t) j.1, cyclicIndex_add_mul_period]);
      rw [hidx] at hcompl; refine semigrpOp_congr_ae ?_
    filter_upwards [ae_iff.mpr hcompl] with y hy; simp [f,
      hQ.etaStep_two_mul_sub_eq_periodicHarmonic i j.2 hy]
  have hpair_eq : measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 -
    j.1) y) = measureSemigrpPair P (i.1 + j.1) ν f := by
    let r := cyclicIndex hQ.periodic (i.1 + j.1)
    have hidx : cyclicIndex hQ.periodic (0 + (i.1 + j.1)) = r := by rw [Nat.zero_add]
    rw [hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (i.1 + j.1) ⟨0,
      hQ.periodic.period_pos⟩ hQ.nu_support_A0 (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y),
      hQ.periodic.measureSemigrpPair_eq_indicator_cyclicIndex (i.1 + j.1) ⟨0,
      hQ.periodic.period_pos⟩ hQ.nu_support_A0 f, hidx]; congr 1; ext y; by_cases hy : y ∈ A r
    · simp [f, Set.indicator_of_mem hy, hQ.etaStep_two_mul_sub_eq_periodicHarmonic i j.2 hy]
    · simp [Set.indicator_of_notMem hy]
  have hterm2 : (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - i.1) η x * measureSemigrpPair P (i.1 + j.1) ν
    f / etaStep P θ₀ η (t - i.1) x = (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν f :=
    by
    rw [etaStep_def, show t + j.1 = (t - i.1) + (i.1 + j.1) by have := i.2; omega,
      pow_add, mul_inv]
    have hnum : (θ₀ ^ (t - i.1))⁻¹ * (θ₀ ^ (i.1 + j.1))⁻¹ * semigrpOp P (t - i.1) η x *
      measureSemigrpPair P (i.1 + j.1) ν f = ((θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 +
      j.1) ν f) *
          ((θ₀ ^ (t - i.1))⁻¹ * semigrpOp P (t - i.1) η x) := by ring
    rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero hθ_pos.ne' hη_pos.ne')]
  rw [hQ.periodic.qProcSemigrpOp_of_mem θ₀ η n j.1 h hxi hx, hsem_eq, hpair_eq, ← hterm2, ← sub_div,
    abs_div, abs_of_pos heta_pos, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hsharp
    heta_pos.le
private theorem measurable_qProcSemigrpOp {P : Kernel E E} (t : ℕ) (A : Fin t →
    Set E) {η : E → ℝ} (hA : ∀ i : Fin t, MeasurableSet (A i)) (hPos : MeasurableSet (posEtaSet P t
    A η)) (θ₀ : ℝ) (hη : Measurable η) (n j : ℕ) {h : E → ℝ} (hh : Measurable h) : Measurable
    (qProcSemigrpOp P t A θ₀ η n j h) := by
  unfold qProcSemigrpOp; exact Finset.measurable_sum Finset.univ fun i _ ↦ ((measurable_const.mul
    (measurable_semigrpOp P (n * t + j) (hh.mul (measurable_etaStep P θ₀ hη _)))).div
    (measurable_etaStep P θ₀ hη _)).indicator ((hA i).inter hPos)
/-- **Theorem 5.1 (iii): Exponential Contraction for the `Q`-Process**
(`\label{cor:Q-proc-periodic}`, `\eqref{eq:Q-proc-11}`, lines 714–722 & 774–777). -/
theorem thm_Q_process_exponential_contraction (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) {μ' : Measure E} (hμ'_supp : μ' (posEtaSet P t A η)ᶜ = 0) (hIntV : ∀ i : Fin t,
    Integrable (fun x ↦ semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x) (μ'.restrict (A i)))
    {h : E → ℝ} (hh_meas : Measurable h) (hh_int : ∀ m : ℕ, ∀ x : E, Integrable (fun y ↦ h y *
    periodicHarmonic P t A θ₀ η y) ((P ^ m) x)) (hh_BV : ∀ k : Fin t, ∀ x ∈ A ⟨0,
    hQ.periodic.period_pos⟩, |semigrpOp P k.1 (fun y ↦ (A k).indicator h y * etaStep P θ₀ η (t -
    k.1) y) x| ≤ V x) {n : ℕ} (hn : 1 ≤ n) (j : Fin t) : |(∫ x, qProcSemigrpOp P t A θ₀ η n j.1 h x
    ∂μ') - ∑ i : Fin t, (θ₀ ^ (i.1 + j.1))⁻¹ * μ'.real (A i) * measureSemigrpPair P (i.1 + j.1) ν
    (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)| ≤ (cPrimeQ t V ν θ₀ C_Q α etaRatioBound *
    (θ₀ ^ t)⁻¹ / α) * α ^ n * ∑ i : Fin t, ∫ x, (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t -
    i.1) x) ∂(μ'.restrict (A i)) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel; have hq_meas : Measurable
    (qProcSemigrpOp P t A θ₀ η n j.1 h) := measurable_qProcSemigrpOp t A
    hQ.periodic.measurableSet_part hQ.measurableSet_posEtaSet θ₀ hQ.measurable_eta n j.1 hh_meas;
    let c : Fin t → ℝ := fun i ↦ (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν (fun y ↦
    h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y); have hInt_one : ∀ i : Fin t, Integrable (fun _ : E
    ↦ (1 : ℝ)) (μ'.restrict (A i)) := fun i ↦ integrable_const_of_integrable_V_div_etaStep hQ
    hμ'_supp i (hIntV i)
  have hInt_q : ∀ i : Fin t,
      Integrable (qProcSemigrpOp P t A θ₀ η n j.1 h) (μ'.restrict (A i)) := fun i ↦ by
    refine (((hInt_one i).const_mul |c i|).add ((hIntV i).const_mul (cPrimeQ t V ν θ₀ C_Q α
      etaRatioBound * α ^ (n - 1)))).mono' hq_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i), ae_restrict_of_ae
      (ae_iff.mpr hμ'_supp)] with x hxi hx_pos; rw [Real.norm_eq_abs, Pi.add_apply, mul_one]; have
      hpt := hQ.qProcSemigrpOp_sub_le_of_mem hh_meas hh_int hh_BV hn j i hxi hx_pos; have htri :=
      abs_add_le (qProcSemigrpOp P t A θ₀ η n j.1 h x - c i) (c i); rw [sub_add_cancel] at htri;
      dsimp only [c] at htri ⊢; linarith
  rw [hQ.periodic.integral_eq_sum_restrict μ' hInt_q, ← Finset.sum_sub_distrib]
  have hstep_i : ∀ i : Fin t, |(∫ x, qProcSemigrpOp P t A θ₀ η n j.1 h x ∂(μ'.restrict (A i))) - (θ₀
    ^ (i.1 + j.1))⁻¹ * μ'.real (A i) * measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ h y * etaStep P
    θ₀ η (2 * t - i.1 - j.1) y)| ≤ cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * ∫ x,
    (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)
            ∂(μ'.restrict (A i)) := fun i ↦ by
    have hconst_int : ∫ _x, c i ∂(μ'.restrict (A i)) = (θ₀ ^ (i.1 + j.1))⁻¹ * μ'.real (A i) *
      measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) := by
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]; dsimp
        [c]; ring
    have hc_int : Integrable (fun _ : E ↦ c i) (μ'.restrict (A i)) := ((hInt_one i).const_mul (c
      i)).congr (Eventually.of_forall fun _ ↦ mul_one _); rw [← hconst_int, ← integral_sub (hInt_q
      i) hc_int, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae ((hInt_q i).sub hc_int).norm ((hIntV i).const_mul _) ?_).trans_eq
      (integral_const_mul _ _))
    filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i), ae_restrict_of_ae
      (ae_iff.mpr hμ'_supp)] with x hxi hx_pos; simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      hQ.qProcSemigrpOp_sub_le_of_mem hh_meas hh_int hh_BV hn j i hxi hx_pos
  have hsum_nonneg : 0 ≤ ∑ i : Fin t, ∫ x, (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)
    ∂(μ'.restrict (A i)) := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ div_nonneg
    (semigrpOp_nonneg _ hQ.V_nonneg x) (hQ.etaStep_nonneg _ x)
  have hcoeff_le : cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) ≤ (cPrimeQ t V ν θ₀ C_Q α
    etaRatioBound * (θ₀ ^ t)⁻¹ / α) * α ^ n := by
    have hpow : (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^ t)⁻¹ / α) * α ^ n = cPrimeQ t V ν θ₀
      C_Q α etaRatioBound * α ^ (n - 1) * (θ₀ ^ t)⁻¹ := by
      conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ]
      rw [div_eq_mul_inv, mul_assoc, mul_left_comm α⁻¹, inv_mul_cancel₀ hQ.alpha_pos.ne', mul_one];
        ring
    rw [hpow]; exact le_mul_of_one_le_right (mul_nonneg hQ.cPrimeQ_nonneg (pow_nonneg
      hQ.alpha_pos.le _)) ((one_le_inv₀ (pow_pos hQ.theta0_pos t)).mpr (pow_le_one₀ hQ.theta0_pos.le
      hQ.theta0_le_one))
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ((Finset.sum_le_sum fun i _ ↦ hstep_i
    i).trans ?_)
  rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_right hcoeff_le hsum_nonneg
/-- Literal `\eqref{eq:Q-proc-11}` when `θ₀ = 1`: `(θ₀ ^ (i.1 + j.1))⁻¹ = θ₀ ^ (t - i.1) = 1`. -/
theorem thm_Q_process_exponential_contraction_of_theta0_eq_one (hQ : HasAperiodicQEstimate P t A V η
    ν θ₀ C_Q α etaRatioBound) (hθ1 : θ₀ = 1) {μ' : Measure E} (hμ'_supp : μ' (posEtaSet P t A η)ᶜ =
    0) (hIntV : ∀ i : Fin t, Integrable (fun x ↦ semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t -
    i.1) x) (μ'.restrict (A i))) {h : E → ℝ} (hh_meas : Measurable h) (hh_int : ∀ m : ℕ, ∀ x : E,
    Integrable (fun y ↦ h y * periodicHarmonic P t A θ₀ η y) ((P ^ m) x)) (hh_BV : ∀ k : Fin t, ∀ x
    ∈ A ⟨0, hQ.periodic.period_pos⟩, |semigrpOp P k.1 (fun y ↦ (A k).indicator h y * etaStep P θ₀ η
    (t - k.1) y) x| ≤ V x) {n : ℕ} (hn : 1 ≤ n) (j : Fin t) : |(∫ x, qProcSemigrpOp P t A θ₀ η n j.1
    h x ∂μ') - ∑ i : Fin t, θ₀ ^ (t - i.1) * μ'.real (A i) * measureSemigrpPair P (i.1 + j.1) ν (fun
    y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)| ≤ (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (θ₀ ^
    t)⁻¹ / α) * α ^ n * ∑ i : Fin t, ∫ x, (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)
    ∂(μ'.restrict (A i)) := by
  have hEq : (∑ i : Fin t, θ₀ ^ (t - i.1) * μ'.real (A i) * measureSemigrpPair P (i.1 + j.1) ν (fun
    y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)) = ∑ i : Fin t, (θ₀ ^ (i.1 + j.1))⁻¹ * μ'.real
    (A i) * measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)
    :=
    Finset.sum_congr rfl fun i _ ↦ by simp [hθ1]
  rw [hEq]; exact thm_Q_process_exponential_contraction hQ hμ'_supp hIntV hh_meas hh_int hh_BV hn j
/-- **Counterexample for `\theta_0^{t - i}` in `\eqref{eq:Q-proc-11}`**:
When `0 < θ₀ < 1` and `h = 1`, the unrescaled sum equals `θ₀ ^ (t + j) ≠ 1`. -/
theorem thm_Q_process_unrescaled_factor_counterexample (hQ : HasAperiodicQEstimate P t A V η ν θ₀
    C_Q α etaRatioBound) (hθ_lt : θ₀ < 1) (μ' : Measure E) [IsProbabilityMeasure μ'] (hμ'_supp : μ'
    (posEtaSet P t A η)ᶜ = 0) (n : ℕ) (j : Fin t) : ∫ x, qProcSemigrpOp P t A θ₀ η n j.1 (fun _ ↦ (1
    : ℝ)) x ∂μ' = 1 ∧ (∑ i : Fin t, θ₀ ^ (t - i.1) * μ'.real (A i) * measureSemigrpPair P (i.1 +
    j.1) ν (etaStep P θ₀ η (2 * t - i.1 - j.1))) = θ₀ ^ (t + j.1) ∧ θ₀ ^ (t + j.1) ≠ 1 := by
  have hint_one : ∫ x, qProcSemigrpOp P t A θ₀ η n j.1 (fun _ ↦ (1 : ℝ)) x ∂μ' = 1 := by
    have hae : (fun x ↦ qProcSemigrpOp P t A θ₀ η n j.1 (fun _ ↦ (1 : ℝ)) x) =ᵐ[μ'] fun _ ↦ (1 : ℝ)
      := by
      filter_upwards [ae_iff.mpr hμ'_supp] with x hx; rw [← thm_Q_process_semigroup hQ n j
        measurable_const (M := 1) (fun _ ↦ by simp) hx]; have : IsMarkovKernel (qProcKernel P t A θ₀
        η) := hQ.isMarkovKernel_qProcKernel; simp
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hsum_part : (∑ i : Fin t, μ'.real (A i)) = 1 := by
    have h1 := hQ.periodic.measure_apply_eq_sum μ' Set.univ; simp only [Set.univ_inter,
      measure_univ] at h1; simp only [measureReal_def]; rw [← ENNReal.toReal_sum (fun i _ ↦
      measure_ne_top μ' (A i)), ← h1, ENNReal.toReal_one]
  have hsum_unrescaled : (∑ i : Fin t, θ₀ ^ (t - i.1) * μ'.real (A i) * measureSemigrpPair P (i.1 +
    j.1) ν (etaStep P θ₀ η (2 * t - i.1 - j.1))) = θ₀ ^ (t + j.1) := by
    have hterm : ∀ i : Fin t, θ₀ ^ (t - i.1) * μ'.real (A i) * measureSemigrpPair P (i.1 + j.1) ν
      (etaStep P θ₀ η (2 * t - i.1 - j.1)) =
          θ₀ ^ (t + j.1) * μ'.real (A i) := fun i ↦ by
      have hsh := hQ.measureSemigrpPair_etaStep_eq_integral_periodicComponentMeasure i j
        (φ := fun _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ ↦ by simp)
      have : IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) :=
        hQ.isProbabilityMeasure_periodicComponentMeasure (cyclicIndex hQ.periodic (i.1 + j.1)); simp
        only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hsh
      have hpair : measureSemigrpPair P (i.1 + j.1) ν (etaStep P θ₀ η (2 * t - i.1 - j.1)) = θ₀ ^
        (i.1 + j.1) := by
        rw [← mul_inv_cancel_left₀ (pow_ne_zero (i.1 + j.1) hQ.theta0_pos.ne') (measureSemigrpPair P
          (i.1 + j.1) ν (etaStep P θ₀ η (2 * t - i.1 - j.1))), hsh, mul_one]
      have hexp : (t - i.1) + (i.1 + j.1) = t + j.1 := by have := i.2; omega
      rw [hpair, mul_right_comm, ← pow_add, hexp]
    simp_rw [hterm, ← Finset.mul_sum, hsum_part, mul_one]
  have hne : θ₀ ^ (t + j.1) ≠ 1 := (pow_lt_one₀ hQ.theta0_pos.le hθ_lt (Nat.add_pos_left
    hQ.periodic.period_pos j.1).ne').ne; exact ⟨hint_one, hsum_unrescaled, hne⟩
private theorem tvDist_le_of_abs_integral_sub_le (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {B : ℝ} (h : ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → |(∫ x, f x ∂μ₁)
    - ∫ x, f x ∂μ₂| ≤ B) : tvDist μ₁ μ₂ ≤ B := by
  rw [tvDist_eq_iSup_finPartition_abs]; refine ciSup_le fun P ↦ ?_
  let sgn : Subtype (MeasurableSet (α := E)) → ℝ := fun p ↦ if 0 ≤ μ₁.real p.1 - μ₂.real p.1 then 1
    else -1; let f : E → ℝ := fun x ↦ ∑ p ∈ P.parts, p.1.indicator (fun _ ↦ sgn p) x; have hf_meas :
    Measurable f := Finset.measurable_sum P.parts fun p _ ↦ measurable_const.indicator p.2
  have hf_bdd : ∀ x, |f x| ≤ 1 := fun x ↦ by
    by_cases hex : ∃ p ∈ P.parts, x ∈ p.1
    · rcases hex with ⟨p₀, hp₀, hxp₀⟩
      have hsingle : f x = sgn p₀ := by
        dsimp [f]; rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hxp₀ _
        · intro q hq hqp; refine Set.indicator_of_notMem (fun hxq ↦ ?_) _
          exact Set.disjoint_left.mp (P.pairwiseDisjoint_apply (fun _ _ ↦ rfl) rfl hp₀ hq hqp.symm)
            hxp₀ hxq
        · exact fun hnot ↦ (hnot hp₀).elim
      rw [hsingle]; dsimp [sgn]; split_ifs <;> simp
    · push Not at hex
      rw [show f x = 0 from Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (hex p hp) _,
        abs_zero]; exact zero_le_one
  have hint : ∀ ν₀ : Measure E, [IsFiniteMeasure ν₀] →
      ∫ x, f x ∂ν₀ = ∑ p ∈ P.parts, sgn p * ν₀.real p.1 := fun ν₀ _ ↦ by
    rw [(integrable_finset_sum_aux P.parts ν₀ (fun p : Subtype (MeasurableSet (α := E)) ↦
      p.1.indicator (fun _ ↦ sgn p)) (fun p _ ↦ (integrable_const (sgn p)).indicator p.2)).2]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [integral_indicator p.2, measureReal_def, mul_comm]
  have hdiff : (∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂ = ∑ p ∈ P.parts, |μ₁.real p.1 - μ₂.real p.1| := by
    rw [hint μ₁, hint μ₂, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_sub]; dsimp [sgn]; split_ifs with hnonneg
    · rw [one_mul, abs_of_nonneg hnonneg]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hnonneg)]
  rw [← hdiff]; exact (le_abs_self _).trans (h f hf_meas hf_bdd)
private theorem abs_integral_le_one_of_bdd {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ y, |h y| ≤ 1) : |∫ y, h y ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm h).trans ((integral_mono (Integrable.of_bound
    hh_meas.aestronglyMeasurable 1 (Eventually.of_forall hh_bdd)).norm
      (integrable_const 1) fun y ↦ by simpa only [Real.norm_eq_abs] using hh_bdd y).trans_eq
      (by simp))
private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (f : ι → Measure E) (B : Set E)
    : (∑ i ∈ s, f i) B = ∑ i ∈ s, f i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
private theorem qProcSemigrpOp_sub_periodicComponentMeasure_le_of_bdd_one (hQ :
    HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {h : E → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∀ y, |h y| ≤ 1) {n : ℕ} (hn : 1 ≤ n) (j i : Fin t) {x : E} (hxi : x ∈ A i) (hx : x ∈
    posEtaSet P t A η) : |qProcSemigrpOp P t A θ₀ η n j.1 h x - ∫ y, h y ∂(periodicComponentMeasure
    P t θ₀ ν η ((i.1 + j.1) % t))| ≤ min 2 (etaRatioBound * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α
    ^ (n - 1) * (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)) := by
  have : IsMarkovKernel (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel; have :
    IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) :=
    hQ.isProbabilityMeasure_periodicComponentMeasure (cyclicIndex hQ.periodic (i.1 + j.1)); refine
    le_min ?_ ?_
  · rw [← thm_Q_process_semigroup hQ n j hh_meas hh_bdd hx]; have h1 := abs_integral_le_one_of_bdd
      (μ := (qProcKernel P t A θ₀ η ^ (n * t + j.1)) x) hh_meas hh_bdd; have h2 :=
      abs_integral_le_one_of_bdd (μ := periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t))
      hh_meas hh_bdd; have htri := abs_sub (∫ y, h y ∂((qProcKernel P t A θ₀ η ^ (n * t + j.1)) x))
      (∫ y, h y ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t))); linarith
  · have hB_pos : 0 < etaRatioBound := hQ.etaRatioBound_pos; let hScaled : E → ℝ := fun y ↦
      etaRatioBound⁻¹ * h y; have hhS_meas : Measurable hScaled := measurable_const.mul hh_meas
    have hhS_bdd : ∀ y, |hScaled y| ≤ etaRatioBound⁻¹ := fun y ↦ by
      dsimp [hScaled]; rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]; exact mul_le_of_le_one_right
        (inv_nonneg.mpr hB_pos.le) (hh_bdd y)
    have hhS_int : ∀ m z, Integrable (fun y ↦ hScaled y * periodicHarmonic P t A θ₀ η y) ((P ^ m) z)
      := fun m z ↦ integrable_mul_periodicHarmonic_of_bdd hQ hhS_meas hhS_bdd m z
    have hhS_BV : ∀ k : Fin t, ∀ z ∈ A ⟨0, hQ.periodic.period_pos⟩, |semigrpOp P k.1 (fun y ↦ (A
      k).indicator hScaled y *
          etaStep P θ₀ η (t - k.1) y) z| ≤ V z := fun k z hz ↦ by
      have hle_pt : ∀ y, |(A k).indicator hScaled y * etaStep P θ₀ η (t - k.1) y| ≤
          etaRatioBound⁻¹ * etaStep P θ₀ η (t - k.1) y := fun y ↦ by
        rw [abs_mul, abs_of_nonneg (hQ.etaStep_nonneg _ y)]; refine mul_le_mul_of_nonneg_right ?_
          (hQ.etaStep_nonneg _ y)
        by_cases hy : y ∈ A k
        · simpa [Set.indicator_of_mem hy] using hhS_bdd y
        · simp [Set.indicator_of_notMem hy, inv_nonneg.mpr hB_pos.le]
      have hInt_lhs : Integrable (fun y ↦ (A k).indicator hScaled y * etaStep P θ₀ η (t - k.1) y)
        ((P ^ k.1) z) := by
        have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel; exact
          ((hQ.integrable_etaStep_pow (t - k.1) k.1 z).const_mul etaRatioBound⁻¹).mono'
          ((hhS_meas.indicator (hQ.periodic.measurableSet_part k)).mul (measurable_etaStep P θ₀
          hQ.measurable_eta _)).aestronglyMeasurable (Eventually.of_forall hle_pt)
      have heta_t : etaStep P θ₀ η t z = η z := by
        simpa using (hQ.etaStep_add_period 0 z).trans (etaStep_zero P θ₀ hQ.measurable_eta z)
      calc
        |semigrpOp P k.1 (fun y ↦ (A k).indicator hScaled y *
            etaStep P θ₀ η (t - k.1) y) z| ≤
            semigrpOp P k.1 (fun y ↦ etaRatioBound⁻¹ * etaStep P θ₀ η (t - k.1) y) z :=
          (abs_semigrpOp_le P k.1 _ z).trans
            (semigrpOp_mono hInt_lhs.norm
              ((hQ.integrable_etaStep_pow (t - k.1) k.1 z).const_mul etaRatioBound⁻¹) hle_pt)
        _ = etaRatioBound⁻¹ * (θ₀ ^ k.1 * η z) := by
          rw [semigrpOp_const_mul, hQ.semigrpOp_etaStep k.1 (t - k.1) z, Nat.add_sub_of_le k.2.le,
            heta_t]
        _ ≤ etaRatioBound⁻¹ * (1 * (etaRatioBound * V z)) := mul_le_mul_of_nonneg_left (mul_le_mul
          (pow_le_one₀ hQ.theta0_pos.le hQ.theta0_le_one) (hQ.eta_le_mul_V z hz) (hQ.eta_nonneg z)
          zero_le_one) (inv_nonneg.mpr hB_pos.le)
        _ = V z := by rw [one_mul, inv_mul_cancel_left₀ hB_pos.ne']
    have hpt := hQ.qProcSemigrpOp_sub_le_of_mem hhS_meas hhS_int hhS_BV hn j i hxi hx
    have hq_scale : qProcSemigrpOp P t A θ₀ η n j.1 hScaled x = etaRatioBound⁻¹ * qProcSemigrpOp P t
      A θ₀ η n j.1 h x := by
      rw [hQ.periodic.qProcSemigrpOp_of_mem θ₀ η n j.1 hScaled hxi hx,
        hQ.periodic.qProcSemigrpOp_of_mem θ₀ η n j.1 h hxi hx]
      have hfn : (fun y ↦ hScaled y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) = fun y ↦
        etaRatioBound⁻¹ * (h y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) := by
        ext y; dsimp [hScaled]; ring
      rw [hfn, semigrpOp_const_mul]; ring
    have hpair_scale : (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ hScaled y
      * etaStep P θ₀ η (2 * t - i.1 - j.1) y) = etaRatioBound⁻¹ * ∫ y, h y
      ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) := by
      rw [hQ.measureSemigrpPair_etaStep_eq_integral_periodicComponentMeasure i j hhS_meas hhS_bdd];
        exact integral_const_mul etaRatioBound⁻¹ h
    rw [hq_scale, hpair_scale, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hB_pos)] at hpt; have
      hmul := mul_le_mul_of_nonneg_left hpt hB_pos.le; rw [mul_inv_cancel_left₀ hB_pos.ne'] at hmul;
      linarith
/-- **Theorem 5.1 (iii): Total Variation Convergence of the `Q`-Process
(`\label{cor:Q-proc-periodic}`, `\eqref{eq:Q-proc-12}`, `note_periodic_2022_10_21.tex` lines 723–729
& 778–783)**. -/
theorem thm_Q_process_tv_tendsto (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (μ'
    : Measure E) [IsProbabilityMeasure μ'] (hμ'_supp : μ' (posEtaSet P t A η)ᶜ = 0) (j : Fin t) :
    Tendsto (fun n : ℕ ↦ tvDist (measureAct (qProcKernel P t A θ₀ η) (n * t + j.1) μ') (∑ i : Fin t,
    μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t))) atTop (𝓝 0) := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel; have : IsMarkovKernel
    (qProcKernel P t A θ₀ η) := hQ.isMarkovKernel_qProcKernel; let μ_lim : Measure E := ∑ i : Fin t,
    μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t); have h_lim_prob : ∀ i : Fin t,
    IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) := fun i ↦
    hQ.isProbabilityMeasure_periodicComponentMeasure (cyclicIndex hQ.periodic (i.1 + j.1))
  have : IsFiniteMeasure μ_lim := by
    constructor; dsimp [μ_lim]; rw [finset_sum_measure_apply]; refine ENNReal.sum_lt_top.mpr fun i _
      ↦ ?_
    have := h_lim_prob i; rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top
      μ' (A i)
  let R : E → ℝ := fun x ↦ ∑ i : Fin t, (A i).indicator (fun z ↦ etaRatioBound * cPrimeQ t V ν θ₀
    C_Q α etaRatioBound * (semigrpOp P (t - i.1) V z / etaStep P θ₀ η (t - i.1) z)) x; have hR_meas
    : Measurable R := Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_const.mul
    ((measurable_semigrpOp P (t - i.1) hQ.measurable_V).div (measurable_etaStep P θ₀
    hQ.measurable_eta (t - i.1)))).indicator (hQ.periodic.measurableSet_part i); have hR_nonneg : ∀
    x, 0 ≤ R x := fun x ↦ Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun z _ ↦ mul_nonneg
    (mul_nonneg hQ.etaRatioBound_nonneg hQ.cPrimeQ_nonneg) (div_nonneg (semigrpOp_nonneg _
    hQ.V_nonneg z) (hQ.etaStep_nonneg _ z))) x; let G : ℕ → E → ℝ := fun n x ↦ min 2 (α ^ (n - 1) *
    R x); have hG_meas : ∀ n, Measurable (G n) := fun n ↦ measurable_const.min (measurable_const.mul
    hR_meas)
  have hG_nonneg : ∀ n x, 0 ≤ G n x := fun n x ↦
    le_min (by norm_num) (mul_nonneg (pow_nonneg hQ.alpha_pos.le _) (hR_nonneg x))
  have hG_le_two : ∀ n x, G n x ≤ 2 := fun n x ↦ min_le_left _ _
  have hG_int : ∀ n, Integrable (G n) μ' := fun n ↦ (integrable_const (2 : ℝ)).mono' (hG_meas
    n).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg n x)]; exact hG_le_two n x)
  have htv_le : ∀ᶠ n : ℕ in atTop, tvDist (measureAct (qProcKernel P t A θ₀ η) (n * t + j.1) μ')
    μ_lim ≤ ∫ x, G n x ∂μ' := by
    filter_upwards [eventually_ge_atTop 1] with n hn; have : IsFiniteMeasure (measureAct
      (qProcKernel P t A θ₀ η) (n * t + j.1) μ') :=
      hQ.isSubMarkovKernel_qProcKernel.isFiniteMeasure_measureAct _ μ'; refine
      tvDist_le_of_abs_integral_sub_le _ _ fun h hh_meas hh_bdd ↦ ?_
    have hInt_act : Integrable h (measureAct (qProcKernel P t A θ₀ η) (n * t + j.1) μ') :=
      Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Eventually.of_forall hh_bdd); rw [←
      measureSemigrpPair_eq_integral_measureAct _ μ' hInt_act, measureSemigrpPair_def]
    have hcongr_act : ∀ᵐ x ∂μ', semigrpOp (qProcKernel P t A θ₀ η) (n * t + j.1) h x =
      qProcSemigrpOp P t A θ₀ η n j.1 h x := by
      filter_upwards [ae_iff.mpr hμ'_supp] with x hx; rw [semigrpOp_def]; exact
        thm_Q_process_semigroup hQ n j hh_meas hh_bdd hx
    rw [integral_congr_ae hcongr_act]; let h_lim_fn : E → ℝ := fun x ↦ ∑ i : Fin t, (A i).indicator
      (fun _ ↦ ∫ y, h y ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t))) x
    have h_lim_int : ∫ y, h y ∂μ_lim = ∫ x, h_lim_fn x ∂μ' := by
      have h1 : ∫ y, h y ∂μ_lim = ∑ i : Fin t, μ'.real (A i) * ∫ y, h y ∂(periodicComponentMeasure P
        t θ₀ ν η ((i.1 + j.1) % t)) := by
        dsimp [μ_lim]; classical
        induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hInt_a : Integrable h (μ' (A a) • periodicComponentMeasure P t θ₀ ν η ((a.1 + j.1) %
            t)) := by
            have := h_lim_prob a; exact (Integrable.of_bound hh_meas.aestronglyMeasurable 1
              (Eventually.of_forall hh_bdd)).smul_measure (measure_ne_top μ' (A a))
          have hInt_s : Integrable h (∑ i ∈ s, μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1
            + j.1) % t)) := by
            have : IsFiniteMeasure (∑ i ∈ s, μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1 +
              j.1) % t)) := ⟨(Measure.le_iff'.mp (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              Measure.zero_le _) Set.univ).trans_lt (measure_lt_top μ_lim Set.univ)⟩; exact
              Integrable.of_bound hh_meas.aestronglyMeasurable 1 (Eventually.of_forall hh_bdd)
          rw [Finset.sum_insert ha, integral_add_measure hInt_a hInt_s, ih, integral_smul_measure,
            smul_eq_mul, ← measureReal_def, Finset.sum_insert ha]
      have h2 := (integrable_finset_sum_aux Finset.univ μ' (fun i : Fin t ↦ (A i).indicator (fun _ ↦
        ∫ y, h y ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)))) (fun i _ ↦
        (integrable_const _).indicator (hQ.periodic.measurableSet_part i))).2; rw [h1, show ∫ x,
        h_lim_fn x ∂μ' = _ from h2]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [integral_indicator (hQ.periodic.measurableSet_part i), measureReal_def, mul_comm]
    have hq_meas : Measurable (qProcSemigrpOp P t A θ₀ η n j.1 h) := measurable_qProcSemigrpOp t A
      hQ.periodic.measurableSet_part hQ.measurableSet_posEtaSet θ₀ hQ.measurable_eta n j.1 hh_meas
    have hq_int : Integrable (qProcSemigrpOp P t A θ₀ η n j.1 h) μ' := by
      refine (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hμ'_supp] with x hx; rw [Real.norm_eq_abs, ←
        thm_Q_process_semigroup hQ n j hh_meas hh_bdd hx]; exact abs_integral_le_one_of_bdd hh_meas
        hh_bdd
    have hsum_int : Integrable h_lim_fn μ' := (integrable_finset_sum_aux Finset.univ μ' (fun i : Fin
      t ↦ (A i).indicator (fun _ ↦ ∫ y, h y ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) %
      t)))) (fun i _ ↦ (integrable_const _).indicator (hQ.periodic.measurableSet_part i))).1; rw
      [h_lim_int, ← integral_sub hq_int hsum_int, ← Real.norm_eq_abs]; refine
      (norm_integral_le_integral_norm _).trans (integral_mono_ae (hq_int.sub hsum_int).norm (hG_int
      n) ?_)
    filter_upwards [ae_iff.mpr hμ'_supp] with x hx; rw [Real.norm_eq_abs]; rcases
      hQ.periodic.exists_mem x with ⟨i, hxi⟩
    have hsingle1 : h_lim_fn x = ∫ y, h y ∂(periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t))
      := by
      dsimp [h_lim_fn]; rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem hxi _
      · exact fun k _ hki ↦ Set.indicator_of_notMem (fun hxk ↦ hki (hQ.periodic.mem_unique hxk hxi))
          _
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    have hsingle2 : R x = etaRatioBound * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * (semigrpOp P (t -
      i.1) V x / etaStep P θ₀ η (t - i.1) x) := by
      dsimp [R]; rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem hxi _
      · exact fun k _ hki ↦ Set.indicator_of_notMem (fun hxk ↦ hki (hQ.periodic.mem_unique hxk hxi))
          _
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    rw [hsingle1]; dsimp [G]; rw [hsingle2]; have hpt :=
      qProcSemigrpOp_sub_periodicComponentMeasure_le_of_bdd_one hQ hh_meas hh_bdd hn j i hxi hx
    have hmul_eq : etaRatioBound * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * (semigrpOp P
      (t - i.1) V x / etaStep P θ₀ η (t - i.1) x) = α ^ (n - 1) * (etaRatioBound * cPrimeQ t V ν θ₀
      C_Q α etaRatioBound *
          (semigrpOp P (t - i.1) V x / etaStep P θ₀ η (t - i.1) x)) := by ring
    rwa [hmul_eq] at hpt
  have hG_tendsto : Tendsto (fun n : ℕ ↦ ∫ x, G n x ∂μ') atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ')]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) (fun n ↦ (hG_meas
      n).aestronglyMeasurable) (integrable_const 2)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg n x)]; exact hG_le_two n x) ?_
    filter_upwards with x
    have hpow_zero : Tendsto (fun n : ℕ ↦ α ^ (n - 1) * R x) atTop (𝓝 0) := by
      have hidx : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
      simpa [zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le
        hQ.alpha_lt_one).comp hidx).mul_const (R x)
    have hmin0 : min (2 : ℝ) 0 = 0 := min_eq_right (by norm_num); simpa [G, hmin0] using
      (tendsto_const_nhds (x := (2 : ℝ))).min hpow_zero
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) htv_le hG_tendsto
/-- **Theorem 5.1 (iii): Unique Invariant Probability Measure of the `Q`-Process**
(`\label{cor:Q-proc-periodic}`, `\eqref{eq:inv-Q-proc}`, lines 708–713 & 785–797). -/
theorem thm_Q_process_unique_invariant (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α
    etaRatioBound) : IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) ∧ quasiErgodicMeasure P t
    θ₀ ν η (posEtaSet P t A η)ᶜ = 0 ∧ measureAct (qProcKernel P t A θ₀ η) 1 (quasiErgodicMeasure P t
    θ₀ ν η) = quasiErgodicMeasure P t θ₀ ν η ∧ ∀ (μ' : Measure E), IsProbabilityMeasure μ' → μ'
    (posEtaSet P t A η)ᶜ = 0 → measureAct (qProcKernel P t A θ₀ η) 1 μ' = μ' → μ' =
    quasiErgodicMeasure P t θ₀ ν η := by
  have ht : 0 < t := hQ.periodic.period_pos; have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    ht.ne'; have hsum_fin : (∑ k ∈ Finset.range t, periodicComponentMeasure P t θ₀ ν η k) = ∑ i :
    Fin t, periodicComponentMeasure P t θ₀ ν η i.1 := (Fin.sum_univ_eq_sum_range (fun k ↦
    periodicComponentMeasure P t θ₀ ν η k) t).symm
  have hprob_QE : IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) := by
    constructor; rw [quasiErgodicMeasure_def, hsum_fin, smul_apply, finset_sum_measure_apply,
      smul_eq_mul]
    have h1 : (∑ i : Fin t, periodicComponentMeasure P t θ₀ ν η i.1 Set.univ) = ENNReal.ofReal (t :
      ℝ) := by
      have hall : ∀ i : Fin t, periodicComponentMeasure P t θ₀ ν η i.1 Set.univ = 1 := fun i ↦ by
        have := hQ.isProbabilityMeasure_periodicComponentMeasure i; exact measure_univ
      simp [hall]
    rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg t)), inv_mul_cancel₀ ht_ne,
      ENNReal.ofReal_one]
  have hsupp_QE : quasiErgodicMeasure P t θ₀ ν η (posEtaSet P t A η)ᶜ = 0 := by
    rw [quasiErgodicMeasure_def, hsum_fin, smul_apply, finset_sum_measure_apply, Finset.sum_eq_zero
      fun i _ ↦ (hQ.periodicComponentMeasure_support i).2, smul_zero]
  have hinv_QE : measureAct (qProcKernel P t A θ₀ η) 1 (quasiErgodicMeasure P t θ₀ ν η) =
    quasiErgodicMeasure P t θ₀ ν η := by
    rw [quasiErgodicMeasure_def, hsum_fin, measureAct_smul, measureAct_sum_measure (qProcKernel P t
      A θ₀ η) 1 Finset.univ]; congr 1; simp_rw [hQ.measureAct_qProcKernel_periodicComponentMeasure]
    let σ : Fin t ≃ Fin t :=
      { toFun := fun i ↦ cyclicIndex hQ.periodic (i.1 + 1)
        invFun := fun i ↦ cyclicIndex hQ.periodic (i.1 + (t - 1))
        left_inv := fun i ↦ Fin.ext <| by
          rw [val_cyclicIndex, val_cyclicIndex, Nat.mod_add_mod, Nat.add_assoc,
            show 1 + (t - 1) = t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        right_inv := fun i ↦ Fin.ext <| by
          rw [val_cyclicIndex, val_cyclicIndex, Nat.mod_add_mod, Nat.add_assoc,
            show (t - 1) + 1 = t by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
    exact Equiv.sum_comp σ (fun i : Fin t ↦ periodicComponentMeasure P t θ₀ ν η i.1)
  refine ⟨hprob_QE, hsupp_QE, hinv_QE, fun μ' hμ'_prob hμ'_supp hμ'_inv ↦ ?_⟩
  have hμ'_pow : ∀ m : ℕ, measureAct (qProcKernel P t A θ₀ η) m μ' = μ' := fun m ↦ by
    induction m with
    | zero => exact measureAct_zero _ _ | succ m ih => rw [← measureAct_add, ih, hμ'_inv]
  have hμ'_decomp : ∀ j : Fin t, μ' = ∑ i : Fin t, μ' (A i) • periodicComponentMeasure P t θ₀ ν η
    ((i.1 + j.1) % t) :=
    fun j ↦ by
      have htend := thm_Q_process_tv_tendsto hQ μ' hμ'_supp j; simp_rw [hμ'_pow] at htend; have
        hdist0 : tvDist μ' (∑ i : Fin t, μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1)
        % t)) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
      have : IsFiniteMeasure (∑ i : Fin t, μ' (A i) • periodicComponentMeasure P t θ₀ ν η ((i.1 +
        j.1) % t)) := by
        constructor; rw [finset_sum_measure_apply]; refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
        have : IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η ((i.1 + j.1) % t)) :=
          hQ.isProbabilityMeasure_periodicComponentMeasure (cyclicIndex hQ.periodic (i.1 + j.1)); rw
          [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top μ' (A i)
      exact tvDist_eq_zero_iff.mp hdist0
  let i₀ : Fin t := ⟨0, ht⟩
  have hpart_eq : ∀ j : Fin t, μ' (A j) = μ' (A i₀) := fun j ↦ by
    have hj := congrArg (fun ρ : Measure E ↦ ρ (A j)) (hμ'_decomp j); rw [finset_sum_measure_apply,
      Finset.sum_eq_single i₀] at hj
    · have hj_mod : (i₀.1 + j.1) % t = j.1 := by
        change (0 + j.1) % t = j.1; rw [Nat.zero_add, Nat.mod_eq_of_lt j.2]
      have : IsProbabilityMeasure (periodicComponentMeasure P t θ₀ ν η j.1) :=
        hQ.isProbabilityMeasure_periodicComponentMeasure j
      have hAj : periodicComponentMeasure P t θ₀ ν η j.1 (A j) = 1 := by
        have h1 := measure_add_measure_compl (μ := periodicComponentMeasure P t θ₀ ν η j.1)
          (hQ.periodic.measurableSet_part j); rw [(hQ.periodicComponentMeasure_support j).1,
          add_zero, measure_univ] at h1; exact h1
      rw [hj, smul_apply, hj_mod, hAj, smul_eq_mul, mul_one]
    · intro i _ hi0; rw [smul_apply, smul_eq_mul]; let r := cyclicIndex hQ.periodic (i.1 + j.1)
      have hne : j ≠ r := by
        intro hEq; have hval : j.1 = (i.1 + j.1) % t := congrArg Fin.val hEq; have hi_pos : 0 < i.1
          := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h); have := i.2; have := j.2; by_cases hij :
          i.1 + j.1 < t
        · rw [Nat.mod_eq_of_lt hij] at hval; omega
        · rw [Nat.mod_eq_sub_mod (not_lt.mp hij), Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hzero : periodicComponentMeasure P t θ₀ ν η r.1 (A j) = 0 := measure_mono_null
        (hQ.periodic.pairwise_disjoint hne).subset_compl_right (hQ.periodicComponentMeasure_support
        r).1; change μ' (A i) * periodicComponentMeasure P t θ₀ ν η r.1 (A j) = 0; rw [hzero,
        mul_zero]
    · exact fun h0 ↦ (h0 (Finset.mem_univ i₀)).elim
  have hA0_val : μ' (A i₀) = ENNReal.ofReal (t : ℝ)⁻¹ := by
    have huniv := hQ.periodic.measure_apply_eq_sum μ' Set.univ; simp only [Set.univ_inter,
      measure_univ, hpart_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at huniv; have h_ofReal_t : (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := (ENNReal.ofReal_natCast
      t).symm
    exact ((one_mul (ENNReal.ofReal (t : ℝ)⁻¹)).symm.trans
      (by rw [huniv, h_ofReal_t, mul_right_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg t),
            mul_inv_cancel₀ ht_ne, ENNReal.ofReal_one, one_mul])).symm
  have h0 := hμ'_decomp i₀
  simp only [show ∀ i : Fin t, (i.1 + i₀.1) % t = i.1 from
    fun i ↦ by change (i.1 + 0) % t = i.1; rw [Nat.add_zero, Nat.mod_eq_of_lt i.2],
    hpart_eq, hA0_val, ← Finset.smul_sum] at h0; rw [h0, quasiErgodicMeasure_def, hsum_fin]
end Papers.arxiv_2211_02706
