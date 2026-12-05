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
public import Papers.arxiv_2211_02706.QuasiLimiting
public import Papers.arxiv_2211_02706.QProcess
public import Papers.arxiv_2211_02706.QuasiErgodicConvergence

/-!
# Concrete Non-Vacuity Witnesses and Source-Statement Counterexamples

This module provides:
1. **Concrete Non-Vacuity (`nonvacuity_hasAperiodicQEstimate_fin2`)**:
   Verification that a `2`-periodic absorbed sub-Markov chain on `Fin 2` with absorption rate
   `\theta_0 = 1 / 2` jointly satisfies `HasAperiodicQEstimate` and all standing hypotheses of
   Sections 3–6.
2. **Source-Statement Counterexamples** (paired with the sharp repairs in
   `PeriodicSemigroup.lean`, `QuasiLimiting.lean`, and `QProcess.lean`):
   * `thm_eta_periodic_explicit_const_counterexample`: disproof of the explicit `C'_Q \alpha^n`
     display in Theorem 3.1 (`\eqref{eq:main-eta-periodic}`, lines 376–382) at `n = 1` on a
     `5`-state `2`-periodic Markov chain (`\alpha^{n - 1}` or `(C'_Q / \alpha) \alpha^n` holds).
   * `thm_QLD_periodic_alpha_bar_lt_alpha_counterexample`: disproof of
     `\bar{\alpha} \in (0, \alpha)` in Theorem 3.2 (line 413) on a `1`-periodic `2`-state Markov
     chain with spectral gap `\alpha` (`\bar{\alpha} \in (\alpha, 1)` holds in `thm_QLD_periodic`).
   * `rem_QLD_sign_counterexample`: disproof of the literal `\theta_0^{-i}` sign in Remark 4
     (line 599) on the `Fin 2` absorbed `2`-cycle (`\theta_0^i` in `rem_QLD_characterization`).
   * `thm_Q_process_inv_formula_counterexample`: disproof of invariance of the literal formula
     `\frac{1 - \theta_0}{1 - \theta_0^t} \sum_{i = 0}^{t - 1} \nu P_i(\cdot \eta_{t - i})` in
     Theorem 5.1(iii) (`\eqref{eq:inv-Q-proc}`, lines 710–713) on the `Fin 2` absorbed `2`-cycle
     (`quasiErgodicMeasure` is uniquely invariant in `thm_Q_process_unique_invariant`).
   * `thm_QLD_periodic_zero_step_counterexample` and `thm_Q_process_zero_step_counterexample`:
     disproofs of the literal `n = 0` claims in Theorem 3.2 (`\eqref{eq:main-1}`,
     `\eqref{eq:main-2}`, lines 157, 415, 426–440) and Theorem 5.1(iii) (`\eqref{eq:Q-proc-11}`,
     lines 714–722) on a `3`-state `2`-periodic Markov chain (`1 ≤ n` holds in the repaired
     statements).
   * `thm_Q_process_one_sided_bound_counterexample`: disproof of the literal one-sided bound
     `P_k(h \eta_{t - k}) ≤ V` in Theorem 5.1(iii) (`\eqref{eq:Q-proc-11}`, line 717) on
     `lazyTwoKernel` (`|P_k((A k).indicator h * \eta_{t - k})| ≤ V` holds in
     `thm_Q_process_exponential_contraction`).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Part 1: Absorbed `2`-Periodic Chain on `Fin 2` (Non-Vacuity, Remark 4, Theorem 5.1(iii)) -/

/-- Absorbed `2`-periodic sub-Markov kernel on `Fin 2`: `P(0) = (1/2) \delta_1`,
`P(1) = (1/2) \delta_0`. -/
noncomputable def fin2Kernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable fun x : Fin 2 ↦
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (if x = 0 then (1 : Fin 2) else 0)

/-- Cyclic `2`-partition `A_0 = {0}`, `A_1 = {1}` of `Fin 2`. -/
def fin2Part (i : Fin 2) : Set (Fin 2) := {i}

/-- Indicator function `1_{\{0\}}` on `Fin 2`. -/
def fin2V (x : Fin 2) : ℝ := if x = 0 then 1 else 0

private theorem fin2Kernel_apply (x : Fin 2) :
    fin2Kernel x = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (if x = 0 then (1 : Fin 2) else 0) :=
  rfl

private theorem fin2Kernel_pow_apply (k : ℕ) (x : Fin 2) :
    (fin2Kernel ^ k) x =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) • Measure.dirac (if k % 2 = 0 then x else 1 - x) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero, ENNReal.ofReal_one, one_smul]; simp
  | succ k ih =>
    have hpow : (fin2Kernel ^ (k + 1) : Kernel (Fin 2) (Fin 2)) =
        (fin2Kernel ^ k) ∘ₖ fin2Kernel := by rw [pow_add, pow_one]; rfl
    ext s hs
    rw [hpow, Kernel.comp_apply' _ _ _ hs, fin2Kernel_apply, lintegral_smul_measure,
      lintegral_dirac' _ ((fin2Kernel ^ k).measurable_coe hs), ih]
    simp only [smul_apply, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_succ']
    congr 2; rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> fin_cases x <;>
      simp [hk, Nat.add_mod]

private theorem fin2Kernel_semigrpOp (k : ℕ) (f : Fin 2 → ℝ) (x : Fin 2) :
    semigrpOp fin2Kernel k f x = (1 / 2 : ℝ) ^ k * f (if k % 2 = 0 then x else 1 - x) := by
  rw [semigrpOp_def, fin2Kernel_pow_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_dirac]

/-- The absorbed `2`-periodic chain `fin2Kernel` on `Fin 2` satisfies `HasAperiodicQEstimate` with
`t = 2`, `\theta_0 = 1 / 2`, `C_Q = 0`, `\alpha = 1 / 2`, and `etaRatioBound = 1`. -/
theorem hasAperiodicQEstimate_fin2 :
    HasAperiodicQEstimate fin2Kernel 2 fin2Part fin2V fin2V
      (Measure.dirac (0 : Fin 2)) (1 / 2) 0 (1 / 2) 1 := by
  have hsub : IsSubMarkovKernel fin2Kernel := (isSubMarkovKernel_iff _).mpr fun x ↦ by
    rw [fin2Kernel_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hper : IsPeriodicSubMarkov fin2Kernel 2 fin2Part :=
    { subMarkov := hsub, period_pos := by norm_num
      measurableSet_part := fun _ ↦ MeasurableSet.of_discrete
      pairwise_disjoint := fun i j hij ↦ Set.disjoint_singleton.mpr hij
      iUnion_eq_univ := by ext x; simp [fin2Part]
      step_periodic := fun i j x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        fin_cases x <;> fin_cases j <;> simp [fin2Part, fin2Kernel_apply] }
  exact
    { periodic := hper, measurable_V := measurable_of_countable fin2V
      one_le_V := fun x hx ↦ by rcases Set.mem_singleton_iff.mp hx with rfl; simp [fin2V]
      V_eq_zero_outside := fun x hx ↦ by fin_cases x <;> simp [fin2Part, fin2V] at hx ⊢
      integrable_V_pow := fun m x ↦ hsub.integrable_of_bdd m x (measurable_of_countable fin2V)
        (M := 1) (fun y ↦ by fin_cases y <;> simp [fin2V])
      theta0_pos := by norm_num, theta0_le_one := by norm_num, C_Q_nonneg := le_rfl
      alpha_pos := by norm_num, alpha_lt_one := by norm_num
      measurable_eta := measurable_of_countable fin2V
      eta_nonneg := fun x ↦ by fin_cases x <;> simp [fin2V]
      eta_eq_zero_outside := fun x hx ↦ by fin_cases x <;> simp [fin2Part, fin2V] at hx ⊢
      exists_eta_pos := ⟨0, Set.mem_singleton 0, by simp [fin2V]⟩
      etaRatioBound_nonneg := by norm_num, eta_le_mul_V := fun x _ ↦ by simp
      isProb_nu := inferInstance, nu_support_A0 := by simp [fin2Part]
      integrable_V_nu := Integrable.of_bound (measurable_of_countable fin2V).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by fin_cases y <;> simp [fin2V])
      nu_eta_pos := by simp [fin2V]
      q_estimate := fun g _ _ k x hx ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl
        rw [qStepOp_def, fin2Kernel_semigrpOp, integral_dirac]
        have hmod : (k * 2) % 2 = 0 := Nat.mul_mod_left k 2
        rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0)), one_mul]; simp [fin2V] }

/-- **Concrete Non-Vacuity Theorem**:
A genuine `2`-periodic absorbed sub-Markov chain on `E = Fin 2` with absorption rate
`\theta_0 = 1/2` (`P 0 = (1/2) \delta_1`, `P 1 = (1/2) \delta_0`, `t = 2`, `A 0 = {0}`,
`A 1 = {1}`, `V = \eta = 1_{\{0\}}`, `\nu = \delta_0`, `C_Q = 0`, `\alpha = 1/2`,
`etaRatioBound = 1`) jointly satisfies `HasAperiodicQEstimate` and all standing hypotheses of
Theorem 3.1, Theorem 3.2, Theorem 5.1 (`0 ∈ posEtaSet`), Theorem 6.1, and Corollary 6.2 (with
`μ = Measure.dirac 0` and nonconstant `f : Fin 2 → ℝ`, `f 0 = 1`, `f 1 = -1`). -/
theorem nonvacuity_hasAperiodicQEstimate_fin2 :
    ∃ (P : Kernel (Fin 2) (Fin 2)) (A : Fin 2 → Set (Fin 2))
      (V η : Fin 2 → ℝ) (ν μ : Measure (Fin 2)) (θ₀ C_Q α etaRatioBound : ℝ)
      (f : Fin 2 → ℝ),
      HasAperiodicQEstimate P 2 A V η ν θ₀ C_Q α etaRatioBound ∧
      IsProbabilityMeasure μ ∧
      (0 : Fin 2) ∈ posEtaSet P 2 A η ∧
      (∃ i : Fin 2, 0 < ∫ x, etaStep P θ₀ η (2 - i.1) x ∂(μ.restrict (A i))) ∧
      (∀ i : Fin 2, Integrable (semigrpOp P (2 - i.1) V) (μ.restrict (A i))) ∧
      Measurable f ∧ (∀ x : Fin 2, |f x| ≤ 1) ∧ f 0 ≠ f 1 := by
  let ν : Measure (Fin 2) := Measure.dirac 0
  let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1
  refine ⟨fin2Kernel, fin2Part, fin2V, fin2V, ν, ν, 1 / 2, 0, 1 / 2, 1, f,
    hasAperiodicQEstimate_fin2, inferInstance, ?_, ?_, ?_,
    measurable_of_countable f, fun x ↦ by fin_cases x <;> simp [f], by norm_num [f]⟩
  · rw [mem_posEtaSet_iff]; refine ⟨0, Set.mem_singleton 0, ?_⟩
    rw [fin2Kernel_semigrpOp]; norm_num [fin2V]
  · refine ⟨0, ?_⟩
    have hres : ν.restrict (fin2Part 0) = ν := by
      ext s hs; rw [Measure.restrict_apply hs]; simp only [ν, fin2Part, Measure.dirac_apply' _ hs,
        Measure.dirac_apply' _ (hs.inter MeasurableSet.of_discrete)]
      by_cases h0 : (0 : Fin 2) ∈ s <;> simp [h0]
    rw [hres, integral_dirac, etaStep_def, fin2Kernel_semigrpOp]; norm_num [fin2V]
  · intro i
    exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, fin2Kernel_semigrpOp]
        fin_cases i <;> fin_cases x <;> norm_num [fin2V])

/-- **Counterexample for Remark 4 (`\label{rem:QLD}`,
`note_periodic_2022_10_21.tex` line 599)**:
On the `Fin 2` absorbed `2`-cycle (`t = 2`, `\theta_0 = 1/2`), for the uniform initial probability
measure `\mu = \frac12 (\delta_0 + \delta_1)`, the periodic limiting measures
`periodicLimitMeasure` are independent of `j : Fin 2` (all equal to the unique QSD), yet the
literal quantity `\theta_0^{-i} \mu|_{A_i} P_{t - i} \eta` printed at line 599 takes different
values for `i = 0` (`1 / 8`) and `i = 1` (`1 / 2`). -/
theorem rem_QLD_sign_counterexample :
    ∃ (μ : Measure (Fin 2)),
      IsProbabilityMeasure μ ∧
      (0 < ∑ i : Fin 2, measureSemigrpPair fin2Kernel (2 - i.1) (μ.restrict (fin2Part i)) fin2V) ∧
      (∀ j₁ j₂ : Fin 2,
        periodicLimitMeasure fin2Kernel 2 fin2Part fin2V (Measure.dirac 0) μ j₁ =
          periodicLimitMeasure fin2Kernel 2 fin2Part fin2V (Measure.dirac 0) μ j₂) ∧
      ((1 / 2 : ℝ) ^ (0 : ℕ))⁻¹ *
          measureSemigrpPair fin2Kernel (2 - 0) (μ.restrict (fin2Part 0)) fin2V ≠
        ((1 / 2 : ℝ) ^ (1 : ℕ))⁻¹ *
          measureSemigrpPair fin2Kernel (2 - 1) (μ.restrict (fin2Part 1)) fin2V := by
  let μ : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hres0 : μ.restrict (fin2Part 0) = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 := by
    ext s hs; rw [Measure.restrict_apply hs]
    simp only [μ, fin2Part, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.inter MeasurableSet.of_discrete), Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin 2) ∈ s <;> simp [h0]
  have hres1 : μ.restrict (fin2Part 1) = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1 := by
    ext s hs; rw [Measure.restrict_apply hs]
    simp only [μ, fin2Part, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.inter MeasurableSet.of_discrete), Measure.dirac_apply' _ hs]
    by_cases h1 : (1 : Fin 2) ∈ s <;> simp [h1]
  have hw0 : measureSemigrpPair fin2Kernel (2 - 0) (μ.restrict (fin2Part 0)) fin2V = 1 / 8 := by
    rw [measureSemigrpPair_def, hres0, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_dirac, fin2Kernel_semigrpOp]
    norm_num [fin2V]
  have hw1 : measureSemigrpPair fin2Kernel (2 - 1) (μ.restrict (fin2Part 1)) fin2V = 1 / 4 := by
    rw [measureSemigrpPair_def, hres1, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_dirac, fin2Kernel_semigrpOp]
    norm_num [fin2V]
  have hpos : 0 < ∑ i : Fin 2,
      measureSemigrpPair fin2Kernel (2 - i.1) (μ.restrict (fin2Part i)) fin2V := by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hw0, hw1]; norm_num
  have hindep : ∀ j₁ j₂ : Fin 2,
      periodicLimitMeasure fin2Kernel 2 fin2Part fin2V (Measure.dirac 0) μ j₁ =
        periodicLimitMeasure fin2Kernel 2 fin2Part fin2V (Measure.dirac 0) μ j₂ := by
    rw [(rem_QLD_characterization hasAperiodicQEstimate_fin2 hpos).2.1]
    intro i k
    fin_cases i <;> fin_cases k <;> simp [hw0, hw1] <;> norm_num
  refine ⟨μ, hprob, hpos, hindep, ?_⟩
  rw [hw0, hw1]; norm_num

/-- **Counterexample for `\eqref{eq:inv-Q-proc}` in Theorem 5.1(iii)
(`note_periodic_2022_10_21.tex` lines 710–713 & 794–797)**:
On the `Fin 2` absorbed `2`-cycle (`t = 2`, `\theta_0 = 1 / 2`), the literal formula
`\mu_{\mathrm{lit}} = \frac{1 - \theta_0}{1 - \theta_0^t} \sum_{i = 0}^{t - 1}
\nu P_i(\cdot \, \eta_{t - i})` equals `\frac{2}{3} \delta_0 + \frac{1}{3} \delta_1` and is NOT
invariant under the `Q`-process kernel `qProcKernel` (its one-step image assigns mass `1 / 3` to
`{0}`, whereas `\mu_{\mathrm{lit}}({0}) = 2 / 3`). -/
theorem thm_Q_process_inv_formula_counterexample :
    let μ_lit : Measure (Fin 2) :=
      ENNReal.ofReal ((1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ 2)) •
        ∑ i : Fin 2,
          (measureAct fin2Kernel i.1 (Measure.dirac 0)).withDensity
            (fun y ↦ ENNReal.ofReal (etaStep fin2Kernel (1 / 2) fin2V (2 - i.1) y))
    IsProbabilityMeasure μ_lit ∧
      μ_lit (posEtaSet fin2Kernel 2 fin2Part fin2V)ᶜ = 0 ∧
      measureAct (qProcKernel fin2Kernel 2 fin2Part (1 / 2) fin2V) 1 μ_lit ≠ μ_lit := by
  intro μ_lit
  classical
  have hQ := hasAperiodicQEstimate_fin2
  have hact0 : measureAct fin2Kernel 0 (Measure.dirac (0 : Fin 2)) = Measure.dirac 0 :=
    measureAct_zero fin2Kernel _
  have hact1 : measureAct fin2Kernel 1 (Measure.dirac (0 : Fin 2)) =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1 := by
    ext s hs
    rw [measureAct_apply fin2Kernel 1 _ hs, lintegral_dirac' _ ((fin2Kernel ^ 1).measurable_coe hs),
      pow_one, fin2Kernel_apply]
    simp
  have heta2_0 : etaStep fin2Kernel (1 / 2) fin2V 2 0 = 1 := by
    rw [etaStep_def, fin2Kernel_semigrpOp]; norm_num [fin2V]
  have heta1_1 : etaStep fin2Kernel (1 / 2) fin2V 1 1 = 1 := by
    rw [etaStep_def, fin2Kernel_semigrpOp]; norm_num [fin2V]
  have hdirac_wd : ∀ (x : Fin 2) (f : Fin 2 → ℝ≥0∞) (s : Set (Fin 2)), MeasurableSet s →
      (Measure.dirac x).withDensity f s = if x ∈ s then f x else 0 := fun x f s hs ↦ by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_dirac' _ ((measurable_of_countable f).indicator hs)]
    by_cases hx : x ∈ s <;> simp [hx]
  have h23_half : ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) =
      ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num
  have hμ_eq : μ_lit =
      ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 1 := by
    ext s hs
    have hcoeff : (1 - (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ 2) = 2 / 3 := by norm_num
    have hwd1 : (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : Fin 2)).withDensity
        (fun y ↦ ENNReal.ofReal (etaStep fin2Kernel (1 / 2) fin2V 1 y)) s =
        ENNReal.ofReal (1 / 2 : ℝ) * (if (1 : Fin 2) ∈ s then 1 else 0) := by
      rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_smul_measure,
        lintegral_dirac' _ ((measurable_of_countable _).indicator hs), smul_eq_mul]
      by_cases h1 : (1 : Fin 2) ∈ s
      · simp only [Set.indicator_of_mem h1, heta1_1, ENNReal.ofReal_one, h1, ite_true]
      · simp [h1]
    simp only [μ_lit, hcoeff, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
      show 2 - 1 = 1 by rfl, hact0, hact1, smul_apply, add_apply, smul_eq_mul,
      hdirac_wd 0 _ s hs, hwd1, heta2_0, ENNReal.ofReal_one, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Pi.one_apply, h0, h1,
        ite_true, mul_one, mul_add, h23_half]
    · simp [h0, h1]
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Pi.one_apply, h0, h1,
        ite_false, ite_true, mul_zero, zero_add, mul_one, h23_half]
    · simp [h0, h1]
  have hpos_all : posEtaSet fin2Kernel 2 fin2Part fin2V = Set.univ := by
    ext x; rw [mem_posEtaSet_iff]; fin_cases x
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, rfl, by rw [fin2Kernel_semigrpOp]; norm_num [fin2V]⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, rfl, by rw [fin2Kernel_semigrpOp]; norm_num [fin2V]⟩⟩
  have hq0 : qProcKernel fin2Kernel 2 fin2Part (1 / 2) fin2V 0 = Measure.dirac 1 := by
    have hH0 : periodicHarmonic fin2Kernel 2 fin2Part (1 / 2) fin2V 0 = 1 := by
      rw [hQ.periodic.periodicHarmonic_of_mem _ _ (Set.mem_singleton (0 : Fin 2))]; exact heta2_0
    have hH1 : periodicHarmonic fin2Kernel 2 fin2Part (1 / 2) fin2V 1 = 1 := by
      rw [hQ.periodic.periodicHarmonic_of_mem _ _ (Set.mem_singleton (1 : Fin 2))]; exact heta1_1
    ext s hs
    rw [hQ.qProcKernel_apply_of_mem (hpos_all.symm ▸ Set.mem_univ (0 : Fin 2)),
      withDensity_apply _ hs, ← lintegral_indicator hs, fin2Kernel_apply, lintegral_smul_measure,
      lintegral_dirac' _ ((measurable_of_countable _).indicator hs)]
    simp only [ite_true, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h1 : (1 : Fin 2) ∈ s
    · simp only [h1, Set.indicator_of_mem, Pi.one_apply, hH0, hH1, mul_one,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · simp [h1]
  have hq1 : qProcKernel fin2Kernel 2 fin2Part (1 / 2) fin2V 1 = Measure.dirac 0 := by
    have hH0 : periodicHarmonic fin2Kernel 2 fin2Part (1 / 2) fin2V 0 = 1 := by
      rw [hQ.periodic.periodicHarmonic_of_mem _ _ (Set.mem_singleton (0 : Fin 2))]; exact heta2_0
    have hH1 : periodicHarmonic fin2Kernel 2 fin2Part (1 / 2) fin2V 1 = 1 := by
      rw [hQ.periodic.periodicHarmonic_of_mem _ _ (Set.mem_singleton (1 : Fin 2))]; exact heta1_1
    ext s hs
    rw [hQ.qProcKernel_apply_of_mem (hpos_all.symm ▸ Set.mem_univ (1 : Fin 2)),
      withDensity_apply _ hs, ← lintegral_indicator hs, fin2Kernel_apply, lintegral_smul_measure,
      lintegral_dirac' _ ((measurable_of_countable _).indicator hs)]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin 2) ∈ s
    · simp only [h0, Set.indicator_of_mem, Pi.one_apply, hH0, hH1, mul_one,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · simp [h0]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    rw [hμ_eq]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  · rw [hpos_all, Set.compl_univ, measure_empty]
  · intro hinv
    have h0 := congrArg (fun ρ : Measure (Fin 2) ↦ ρ {(0 : Fin 2)}) hinv
    rw [measureAct_apply _ 1 _ MeasurableSet.of_discrete, pow_one, hμ_eq] at h0
    simp only [lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ ((qProcKernel fin2Kernel 2 fin2Part (1 / 2) fin2V).measurable_coe
        MeasurableSet.of_discrete),
      hq0, hq1, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete] at h0
    simp only [Set.indicator_of_notMem (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by decide),
      Set.indicator_of_mem (Set.mem_singleton (0 : Fin 2)), Pi.one_apply,
      mul_zero, zero_add, mul_one, add_zero] at h0
    have hne : ENNReal.ofReal (1 / 3 : ℝ) ≠ ENNReal.ofReal (2 / 3 : ℝ) := by
      intro h
      have h' := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
      norm_num at h'
    exact hne h0

/-! ### Part 2: `1`-Periodic `2`-State Chain (Theorem 3.2 `\bar{\alpha} \in (0, \alpha)`) -/

/-- `1`-periodic `2`-state Markov kernel `P(x) = (3/4) \delta_x + (1/4) \delta_{1 - x}` on `Fin 2`,
with eigenvalues `1` and `1 / 2`. -/
noncomputable def lazyTwoKernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable fun x : Fin 2 ↦
    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac x +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (1 - x)

private theorem lazyTwoKernel_apply (x : Fin 2) :
    lazyTwoKernel x =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac x +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (1 - x) := rfl

private theorem lazyTwoKernel_pow_apply (k : ℕ) (x : Fin 2) :
    (lazyTwoKernel ^ k) x =
      ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ k) / 2) • Measure.dirac x +
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) / 2) • Measure.dirac (1 - x) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]; norm_num
  | succ k ih =>
    have hpow : (lazyTwoKernel ^ (k + 1) : Kernel (Fin 2) (Fin 2)) =
        (lazyTwoKernel ^ k) ∘ₖ lazyTwoKernel := by rw [pow_add, pow_one]; rfl
    have hnn1 : ∀ n : ℕ, 0 ≤ (1 + (1 / 2 : ℝ) ^ n) / 2 := fun n ↦ by positivity
    have hnn2 : ∀ n : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ n) / 2 := fun n ↦ by
      have hle : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    ext s hs
    rw [hpow, Kernel.comp_apply' _ _ _ hs, lazyTwoKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ ((lazyTwoKernel ^ k).measurable_coe hs),
      lintegral_dirac' _ ((lazyTwoKernel ^ k).measurable_coe hs), ih x, ih (1 - x)]
    have hsub : 1 - (1 - x) = x := by fin_cases x <;> decide
    rw [hsub]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s <;> by_cases h1x : 1 - x ∈ s
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem h1x, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (hnn1 k) (hnn2 k),
        ← ENNReal.ofReal_add (hnn1 (k + 1)) (hnn2 (k + 1)),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (add_nonneg (hnn1 k) (hnn2 k)))
          (mul_nonneg (by norm_num) (add_nonneg (hnn1 k) (hnn2 k)))]
      congr 1; ring
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem h1x, Pi.one_apply,
        mul_one, mul_zero, add_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hnn1 k))
          (mul_nonneg (by norm_num) (hnn2 k))]
      congr 1; ring
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem h1x, Pi.one_apply,
        mul_zero, zero_add, mul_one, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hnn2 k))
          (mul_nonneg (by norm_num) (hnn1 k))]
      congr 1; ring
    · simp [hx, h1x]

private theorem lazyTwoKernel_semigrpOp (k : ℕ) (f : Fin 2 → ℝ) (x : Fin 2) :
    semigrpOp lazyTwoKernel k f x =
      ((1 + (1 / 2 : ℝ) ^ k) / 2) * f x + ((1 - (1 / 2 : ℝ) ^ k) / 2) * f (1 - x) := by
  have hnn1 : 0 ≤ (1 + (1 / 2 : ℝ) ^ k) / 2 := by positivity
  have hnn2 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) / 2 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hInt1 : Integrable f (ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ k) / 2) • Measure.dirac x) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have hInt2 :
      Integrable f (ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ k) / 2) • Measure.dirac (1 - x)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  rw [semigrpOp_def, lazyTwoKernel_pow_apply, integral_add_measure hInt1 hInt2,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hnn1,
    ENNReal.toReal_ofReal hnn2, smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]

/-- **Counterexample for `\bar{\alpha} \in (0, \alpha)` in Theorem 3.2
(`note_periodic_2022_10_21.tex` line 413)**:
On `Fin 2` with `t = 1`, `P(x) = \frac{3}{4} \delta_x + \frac{1}{4} \delta_{1 - x}`,
`\theta_0 = 1`, `V = \eta = 1`, `\nu = \frac{1}{2}(\delta_0 + \delta_1)`, `C_Q = 1`, and
`\alpha = 1 / 2`, `HasAperiodicQEstimate` holds, yet NO constants `C ≥ 0`,
`\bar{\alpha} ∈ (0, 1 / 2)`, and nonzero `φ₂ : Fin 2 → [0, 1]` can satisfy `\eqref{eq:main-1}`
for all probability measures `μ`, all `f ∈ \mathcal{B}_V`, and all `n ≥ 1`. -/
theorem thm_QLD_periodic_alpha_bar_lt_alpha_counterexample :
    let A : Fin 1 → Set (Fin 2) := fun _ ↦ Set.univ
    let V : Fin 2 → ℝ := fun _ ↦ 1
    let ν : Measure (Fin 2) :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
    HasAperiodicQEstimate lazyTwoKernel 1 A V V ν 1 1 (1 / 2) 1 ∧
      ¬ ∃ (C α_bar : ℝ) (φ₂ : Fin 2 → ℝ),
          0 ≤ C ∧ 0 < α_bar ∧ α_bar < 1 / 2 ∧
          (∀ x, 0 ≤ φ₂ x ∧ φ₂ x ≤ 1) ∧ (∃ x, 0 < φ₂ x) ∧
          ∀ (μ : Measure (Fin 2)), IsProbabilityMeasure μ →
            0 < measureSemigrpPair lazyTwoKernel 1 (μ.restrict Set.univ) φ₂ →
            ∀ (f : Fin 2 → ℝ), memBV lazyTwoKernel 1 A V f → ∀ (n : ℕ), 1 ≤ n →
              |condSemigrpPair lazyTwoKernel n μ f -
                periodicLimitPair lazyTwoKernel 1 A V ν μ ⟨0, by norm_num⟩ f| ≤
                C * α_bar ^ n *
                  (measureSemigrpPair lazyTwoKernel 1 (μ.restrict Set.univ) V /
                    measureSemigrpPair lazyTwoKernel 1 (μ.restrict Set.univ) φ₂) := by
  let A : Fin 1 → Set (Fin 2) := fun _ ↦ Set.univ
  let V : Fin 2 → ℝ := fun _ ↦ 1
  let ν : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  have hsub : IsSubMarkovKernel lazyTwoKernel := (isSubMarkovKernel_iff _).mpr fun x ↦ by
    rw [lazyTwoKernel_apply]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hprob_nu : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hint_nu : ∀ g : Fin 2 → ℝ, ∫ y, g y ∂ν = (g 0 + g 1) / 2 := fun g ↦ by
    have hI0 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hI1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hI0 hI1, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    ring
  have hQ : HasAperiodicQEstimate lazyTwoKernel 1 A V V ν 1 1 (1 / 2) 1 :=
    { periodic :=
        { subMarkov := hsub, period_pos := zero_lt_one
          measurableSet_part := fun _ ↦ MeasurableSet.univ
          pairwise_disjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
          iUnion_eq_univ := by ext x; simp [A]
          step_periodic := fun i j x _ ↦ by
            have hi : i = 0 := Subsingleton.elim i 0
            have hj : j = 0 := Subsingleton.elim j 0
            subst hi hj; simp [A] }
      measurable_V := measurable_const, one_le_V := fun _ _ ↦ le_rfl
      V_eq_zero_outside := fun _ hx ↦ (hx trivial).elim
      integrable_V_pow := fun m x ↦ hsub.integrable_of_bdd m x measurable_const (M := 1)
        (fun _ ↦ by simp [V])
      theta0_pos := zero_lt_one, theta0_le_one := le_rfl, C_Q_nonneg := zero_le_one
      alpha_pos := by norm_num, alpha_lt_one := by norm_num
      measurable_eta := measurable_const, eta_nonneg := fun _ ↦ zero_le_one
      eta_eq_zero_outside := fun _ hx ↦ (hx trivial).elim
      exists_eta_pos := ⟨0, trivial, zero_lt_one⟩, etaRatioBound_nonneg := zero_le_one
      eta_le_mul_V := fun _ _ ↦ by simp [V]
      isProb_nu := hprob_nu, nu_support_A0 := by simp [A]
      integrable_V_nu := integrable_const 1
      nu_eta_pos := by rw [hint_nu]; norm_num [V]
      q_estimate := fun g _ hg k x _ ↦ by
        rw [qStepOp_def, mul_one, one_pow, inv_one, one_mul, lazyTwoKernel_semigrpOp, hint_nu]
        dsimp only [V]
        have hdiff : ((1 + (1 / 2 : ℝ) ^ k) / 2) * g x + ((1 - (1 / 2 : ℝ) ^ k) / 2) * g (1 - x) -
            1 * ((g 0 + g 1) / 2) = (1 / 2 : ℝ) ^ k * ((g x - g (1 - x)) / 2) := by
          fin_cases x <;> simp <;> ring
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k),
          one_mul, mul_one]
        have h1 : |g x| ≤ 1 := by simpa [V] using hg x trivial
        have h2 : |g (1 - x)| ≤ 1 := by simpa [V] using hg (1 - x) trivial
        have h3 : |(g x - g (1 - x)) / 2| ≤ 1 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
          linarith [abs_sub (g x) (g (1 - x))]
        exact mul_le_of_le_one_right (by positivity) h3 }
  refine ⟨hQ, ?_⟩
  rintro ⟨C, α_bar, φ₂, hC, hα0, hαlt, hφ_bdd, ⟨x₀, hx₀⟩, hbound⟩
  let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1
  have hf_BV : memBV lazyTwoKernel 1 A V f :=
    hQ.memBV_of_abs_le_one (measurable_of_countable f) fun x ↦ by fin_cases x <;> simp [f]
  have hP1_pos :
      0 < measureSemigrpPair lazyTwoKernel 1 ((Measure.dirac x₀).restrict Set.univ) φ₂ := by
    rw [Measure.restrict_univ, measureSemigrpPair_def, integral_dirac, lazyTwoKernel_semigrpOp]
    have h1 := (hφ_bdd (1 - x₀)).1
    nlinarith
  have hcond : ∀ n : ℕ,
      |condSemigrpPair lazyTwoKernel n (Measure.dirac x₀) f -
        periodicLimitPair lazyTwoKernel 1 A V ν (Measure.dirac x₀) ⟨0, by norm_num⟩ f| =
        (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hnum : measureSemigrpPair lazyTwoKernel n (Measure.dirac x₀) f =
        (1 / 2 : ℝ) ^ n * f x₀ := by
      rw [measureSemigrpPair_def, integral_dirac, lazyTwoKernel_semigrpOp]
      fin_cases x₀ <;> simp [f] <;> ring
    have hden : measureSemigrpPair lazyTwoKernel n (Measure.dirac x₀) (fun _ ↦ (1 : ℝ)) = 1 := by
      rw [measureSemigrpPair_def, integral_dirac, lazyTwoKernel_semigrpOp]; ring
    have hlim_num : measureSemigrpPair lazyTwoKernel 0 ν f = 0 := by
      rw [measureSemigrpPair_zero _ _ (measurable_of_countable f), hint_nu]; norm_num [f]
    rw [condSemigrpPair_def, hnum, hden, div_one, periodicLimitPair_def]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, hlim_num, mul_zero, zero_div, sub_zero,
      abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
    fin_cases x₀ <;> simp [f]
  let K : ℝ := C * (measureSemigrpPair lazyTwoKernel 1 ((Measure.dirac x₀).restrict Set.univ) V /
    measureSemigrpPair lazyTwoKernel 1 ((Measure.dirac x₀).restrict Set.univ) φ₂)
  have hratio_le : ∀ n : ℕ, 1 ≤ n → ((1 / 2 : ℝ) / α_bar) ^ n ≤ K := fun n hn ↦ by
    have hb := hbound (Measure.dirac x₀) inferInstance hP1_pos f hf_BV n hn
    rw [hcond n] at hb
    rw [div_pow, div_le_iff₀ (pow_pos hα0 n)]
    calc (1 / 2 : ℝ) ^ n ≤ C * α_bar ^ n * _ := hb
      _ = K * α_bar ^ n := by dsimp [K]; ring
  have hgt : 1 < (1 / 2 : ℝ) / α_bar := (one_lt_div hα0).mpr hαlt
  rcases ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop K).and
    (eventually_ge_atTop 1) |>.exists with ⟨n, hgtK, hn1⟩
  exact not_le_of_gt hgtK (hratio_le n hn1)

/-! ### Part 3: `5`-State `2`-Periodic Chain (Theorem 3.1 Explicit `C'_Q \alpha^n` Constant) -/

/-- `5`-state `2`-periodic Markov kernel on `Fin 5` with `A_0 = {0, 1}`, `A_1 = {2, 3, 4}`,
`P(0) = \frac12(\delta_2 + \delta_3)`, `P(1) = \delta_4`, `P(2) = \delta_0`, `P(3) = \delta_1`,
`P(4) = \frac12(\delta_0 + \delta_1)`. -/
noncomputable def fiveStateKernel : Kernel (Fin 5) (Fin 5) :=
  Kernel.ofFunOfCountable fun x : Fin 5 ↦
    match x with
    | ⟨0, _⟩ => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 2 +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 3
    | ⟨1, _⟩ => Measure.dirac 4
    | ⟨2, _⟩ => Measure.dirac 0
    | ⟨3, _⟩ => Measure.dirac 1
    | ⟨4, _⟩ => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1

/-- `2`-periodic partition `A_0 = {0, 1}`, `A_1 = {2, 3, 4}` of `Fin 5`. -/
def fivePart (i : Fin 2) : Set (Fin 5) :=
  if i = 0 then {0, 1} else {2, 3, 4}

/-- Indicator function `1_{A_0}` on `Fin 5`. -/
def fiveV (x : Fin 5) : ℝ := if x.1 < 2 then 1 else 0

/-- Uniform probability measure `\frac12(\delta_0 + \delta_1)` on `A_0 = {0, 1} \subset Fin 5`. -/
noncomputable def fiveNu : Measure (Fin 5) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1

private theorem fiveStateKernel_apply (x : Fin 5) :
    fiveStateKernel x =
      match x with
      | ⟨0, _⟩ => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 2 +
          ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 3
      | ⟨1, _⟩ => Measure.dirac 4
      | ⟨2, _⟩ => Measure.dirac 0
      | ⟨3, _⟩ => Measure.dirac 1
      | ⟨4, _⟩ => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1 := rfl

private theorem fiveStateKernel_semigrpOp_one (f : Fin 5 → ℝ) (x : Fin 5) :
    semigrpOp fiveStateKernel 1 f x =
      match x with
      | ⟨0, _⟩ => (f 2 + f 3) / 2
      | ⟨1, _⟩ => f 4
      | ⟨2, _⟩ => f 0
      | ⟨3, _⟩ => f 1
      | ⟨4, _⟩ => (f 0 + f 1) / 2 := by
  rw [semigrpOp_one, fiveStateKernel_apply]
  have havg : ∀ a b : Fin 5,
      ∫ y, f y ∂(ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac b) = (f a + f b) / 2 := fun a b ↦ by
    have hIa : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hIb : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac b) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hIa hIb, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    ring
  fin_cases x
  · exact havg 2 3
  · exact integral_dirac f 4
  · exact integral_dirac f 0
  · exact integral_dirac f 1
  · exact havg 0 1

private theorem fiveStateKernel_isSubMarkov : IsSubMarkovKernel fiveStateKernel :=
  (isSubMarkovKernel_iff _).mpr fun x ↦ by
    rw [fiveStateKernel_apply]
    fin_cases x <;>
      simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
        le_rfl]
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private theorem fiveStateKernel_qStepOp_succ (k : ℕ) (f : Fin 5 → ℝ) {x : Fin 5}
    (hx : x ∈ fivePart 0) :
    qStepOp fiveStateKernel 2 (k + 1) f x = (f 0 + f 1) / 2 := by
  have hInt : ∀ m z (g : Fin 5 → ℝ), Integrable g ((fiveStateKernel ^ m) z) := fun m z g ↦
    fiveStateKernel_isSubMarkov.integrable_of_bdd m z (measurable_of_countable g)
      (M := ∑ y : Fin 5, |g y|) fun y ↦
        Finset.single_le_sum (f := fun z : Fin 5 ↦ |g z|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ y)
  have h2 : ∀ g : Fin 5 → ℝ, ∀ y ∈ fivePart 0,
      semigrpOp fiveStateKernel 2 g y = (g 0 + g 1) / 2 := by
    intro g y hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, semigrpOp_add_steps 1 1 (hInt 2 y g),
      fiveStateKernel_semigrpOp_one]
    simp only [fivePart, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · change (semigrpOp fiveStateKernel 1 g 2 + semigrpOp fiveStateKernel 1 g 3) / 2 = _
      rw [fiveStateKernel_semigrpOp_one, fiveStateKernel_semigrpOp_one]
    · change semigrpOp fiveStateKernel 1 g 4 = _
      rw [fiveStateKernel_semigrpOp_one]
  induction k generalizing f with
  | zero =>
    rw [qStepOp_def, zero_add, one_mul]; exact h2 f x hx
  | succ k ih =>
    rw [qStepOp_def, show (k + 1 + 1) * 2 = (k + 1) * 2 + 2 by ring,
      semigrpOp_add_steps ((k + 1) * 2) 2 (hInt _ x f), ← qStepOp_def, ih]
    rw [h2 f 0 (by simp [fivePart]), h2 f 1 (by simp [fivePart])]; ring

/-- **Counterexample for the Explicit Constant `C'_Q \alpha^n` in Theorem 3.1
(`\eqref{eq:main-eta-periodic}`, `note_periodic_2022_10_21.tex` lines 376–382)**:
On the `5`-state `2`-periodic Markov chain `fiveStateKernel` with `t = 2`, `\theta_0 = 1`,
`C_Q = 2`, `\alpha = 1 / 10`, and `etaRatioBound = 1`, `HasAperiodicQEstimate` holds and
`f = 1_{\{2, 3\}} - 1_{\{4\}} \in \mathcal{B}_V`, yet at `n = 1`, `j = 0`, `k = 1`, and
`x = 2 \in A_1`, the left-hand side of `\eqref{eq:main-eta-periodic}` equals `1` whereas
`C'_Q \alpha^1 P_1 V(2) = 2 (1 + 1 / 5)^2 (1 / 10) = 36 / 125 < 1`. -/
theorem thm_eta_periodic_explicit_const_counterexample :
    ∃ (f : Fin 5 → ℝ),
      HasAperiodicQEstimate fiveStateKernel 2 fivePart fiveV fiveV fiveNu 1 2 (1 / 10) 1 ∧
      memBV fiveStateKernel 2 fivePart fiveV f ∧
      (2 : Fin 5) ∈ fivePart 1 ∧
      cPrimeQ 2 fiveV fiveNu 1 2 (1 / 10) 1 * (1 / 10 : ℝ) ^ (1 : ℕ) *
          semigrpOp fiveStateKernel (2 - 1) fiveV 2 <
        |((1 : ℝ) ^ (1 * 2 + 0))⁻¹ * semigrpOp fiveStateKernel (1 * 2 + 0) f 2 -
          ((1 : ℝ) ^ (2 + 0))⁻¹ * semigrpOp fiveStateKernel (2 - 1) fiveV 2 *
            measureSemigrpPair fiveStateKernel (1 + 0) fiveNu f| := by
  have hint_nu : ∀ g : Fin 5 → ℝ, ∫ y, g y ∂fiveNu = (g 0 + g 1) / 2 := fun g ↦ by
    have hI0 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : Fin 5)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hI1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : Fin 5)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [fiveNu, integral_add_measure hI0 hI1, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    ring
  have hprob_nu : IsProbabilityMeasure fiveNu := by
    constructor
    simp only [fiveNu, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hper : IsPeriodicSubMarkov fiveStateKernel 2 fivePart :=
    { subMarkov := fiveStateKernel_isSubMarkov, period_pos := by norm_num
      measurableSet_part := fun _ ↦ MeasurableSet.of_discrete
      pairwise_disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [fivePart, Set.disjoint_left]
      iUnion_eq_univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        fin_cases x
        · exact ⟨0, by simp [fivePart]⟩
        · exact ⟨0, by simp [fivePart]⟩
        · exact ⟨1, by simp [fivePart]⟩
        · exact ⟨1, by simp [fivePart]⟩
        · exact ⟨1, by simp [fivePart]⟩
      step_periodic := fun i j x hx ↦ by
        rw [fiveStateKernel_apply]
        fin_cases i <;> fin_cases j <;> fin_cases x <;> simp [fivePart] at hx ⊢ }
  have hQ : HasAperiodicQEstimate fiveStateKernel 2 fivePart fiveV fiveV fiveNu 1 2 (1 / 10) 1 :=
    { periodic := hper, measurable_V := measurable_of_countable fiveV
      one_le_V := fun x hx ↦ by
        change x ∈ ({0, 1} : Set (Fin 5)) at hx
        rcases hx with rfl | rfl <;> simp [fiveV]
      V_eq_zero_outside := fun x hx ↦ by fin_cases x <;> simp [fivePart, fiveV] at hx ⊢
      integrable_V_pow := fun m x ↦ fiveStateKernel_isSubMarkov.integrable_of_bdd m x
        (measurable_of_countable fiveV) (M := 1) fun y ↦ by fin_cases y <;> simp [fiveV]
      theta0_pos := zero_lt_one, theta0_le_one := le_rfl, C_Q_nonneg := by norm_num
      alpha_pos := by norm_num, alpha_lt_one := by norm_num
      measurable_eta := measurable_of_countable fiveV
      eta_nonneg := fun x ↦ by fin_cases x <;> simp [fiveV]
      eta_eq_zero_outside := fun x hx ↦ by fin_cases x <;> simp [fivePart, fiveV] at hx ⊢
      exists_eta_pos := ⟨0, by simp [fivePart], by simp [fiveV]⟩
      etaRatioBound_nonneg := zero_le_one, eta_le_mul_V := fun _ _ ↦ by simp
      isProb_nu := hprob_nu
      nu_support_A0 := by
        simp [fiveNu, fivePart, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      integrable_V_nu := Integrable.of_bound (measurable_of_countable fiveV).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ by fin_cases y <;> simp [fiveV])
      nu_eta_pos := by rw [hint_nu]; norm_num [fiveV]
      q_estimate := fun g hg_m hg k x hx ↦ by
        have hx01 : x ∈ ({0, 1} : Set (Fin 5)) := hx
        have hVx : fiveV x = 1 := by rcases hx01 with rfl | rfl <;> simp [fiveV]
        cases k with
        | zero =>
          rw [qStepOp_zero _ _ hg_m, hint_nu, hVx]; norm_num
          have h0 : |g 0| ≤ 1 := by simpa [fiveV] using hg 0 (by simp [fivePart])
          have h1 : |g 1| ≤ 1 := by simpa [fiveV] using hg 1 (by simp [fivePart])
          rcases hx01 with rfl | rfl
          · have heq : g 0 - (g 0 + g 1) / 2 = (g 0 - g 1) / 2 := by ring
            rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_sub (g 0) (g 1)]
          · have heq : g 1 - (g 0 + g 1) / 2 = (g 1 - g 0) / 2 := by ring
            rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_sub (g 1) (g 0)]
        | succ k =>
          rw [fiveStateKernel_qStepOp_succ k g hx, hint_nu, hVx]
          norm_num }
  let f : Fin 5 → ℝ := fun x ↦ if x = 2 ∨ x = 3 then 1 else if x = 4 then -1 else 0
  have hf_BV : memBV fiveStateKernel 2 fivePart fiveV f :=
    hQ.memBV_of_abs_le_one (measurable_of_countable f) fun x ↦ by fin_cases x <;> simp [f]
  refine ⟨f, hQ, hf_BV, by simp [fivePart], ?_⟩
  have hInt_f2 : Integrable f ((fiveStateKernel ^ 2) 2) :=
    fiveStateKernel_isSubMarkov.integrable_of_bdd 2 2 (measurable_of_countable f) (M := 1)
      fun y ↦ by fin_cases y <;> simp [f]
  have hP2f2 : semigrpOp fiveStateKernel 2 f 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, semigrpOp_add_steps 1 1 hInt_f2,
      fiveStateKernel_semigrpOp_one]
    dsimp only
    rw [fiveStateKernel_semigrpOp_one]
    norm_num [f]
  have hP1V2 : semigrpOp fiveStateKernel 1 fiveV 2 = 1 := by
    rw [fiveStateKernel_semigrpOp_one]; simp [fiveV]
  have hnuP1f : measureSemigrpPair fiveStateKernel 1 fiveNu f = 0 := by
    rw [measureSemigrpPair_def, hint_nu, fiveStateKernel_semigrpOp_one,
      fiveStateKernel_semigrpOp_one]
    norm_num [f]
  have hcP : cPrimeQ 2 fiveV fiveNu 1 2 (1 / 10) 1 = 2 * (6 / 5 : ℝ) ^ 2 := by
    rw [cPrimeQ_def, hint_nu]; norm_num [fiveV]
  rw [show 2 - 1 = 1 by rfl, show 1 * 2 + 0 = 2 by rfl, show 1 + 0 = 1 by rfl,
    hP2f2, hP1V2, hnuP1f, hcP]
  norm_num

/-! ### Part 4: `3`-State `2`-Periodic Chain (`n = 0` in Theorems 3.2 and 5.1(iii)) -/

/-- `2`-periodic `3`-state Markov kernel on `Fin 3` with `A_0 = {0}`, `A_1 = {1, 2}`,
`P(0) = \delta_1`, `P(1) = P(2) = \delta_0`. -/
noncomputable def threeStateKernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x : Fin 3 ↦
    match x with
    | ⟨0, _⟩ => Measure.dirac 1
    | ⟨1, _⟩ => Measure.dirac 0
    | ⟨2, _⟩ => Measure.dirac 0

/-- Partition `A_0 = {0}`, `A_1 = {1, 2}` on `Fin 3`. -/
def threePart : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {0} else {1, 2}

/-- Indicator `V = \eta = 1_{\{0\}}` on `Fin 3`. -/
def threeV : Fin 3 → ℝ := fun x ↦ if x = 0 then 1 else 0

private theorem threeStateKernel_apply (x : Fin 3) :
    threeStateKernel x =
      match x with
      | ⟨0, _⟩ => Measure.dirac 1
      | ⟨1, _⟩ => Measure.dirac 0
      | ⟨2, _⟩ => Measure.dirac 0 := rfl

private theorem threeStateKernel_isSubMarkov : IsSubMarkovKernel threeStateKernel :=
  (isSubMarkovKernel_iff _).mpr fun x ↦ by
    rw [threeStateKernel_apply]; fin_cases x <;> simp

private theorem threeStateKernel_semigrpOp_one (g : Fin 3 → ℝ) (x : Fin 3) :
    semigrpOp threeStateKernel 1 g x =
      match x with
      | ⟨0, _⟩ => g 1
      | ⟨1, _⟩ => g 0
      | ⟨2, _⟩ => g 0 := by
  rw [semigrpOp_def, pow_one, threeStateKernel_apply]
  fin_cases x <;> exact integral_dirac g _

private theorem threeStateKernel_qStepOp (k : ℕ) (g : Fin 3 → ℝ) :
    qStepOp threeStateKernel 2 k g 0 = g 0 := by
  have hInt : ∀ m z (f : Fin 3 → ℝ), Integrable f ((threeStateKernel ^ m) z) := fun m z f ↦
    threeStateKernel_isSubMarkov.integrable_of_bdd m z (measurable_of_countable f)
      (M := ∑ y : Fin 3, |f y|) fun y ↦
        Finset.single_le_sum (f := fun z : Fin 3 ↦ |f z|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ y)
  have h2 : ∀ f : Fin 3 → ℝ, semigrpOp threeStateKernel 2 f 0 = f 0 := fun f ↦ by
    have hadd := semigrpOp_add_steps (P := threeStateKernel) 1 1 (hInt 2 0 f)
    rw [hadd, threeStateKernel_semigrpOp_one]
    change semigrpOp threeStateKernel 1 f 1 = f 0
    rw [threeStateKernel_semigrpOp_one]
  induction k generalizing g with
  | zero => rw [qStepOp_zero _ _ (measurable_of_countable g)]
  | succ k ih =>
    rw [qStepOp_def, show (k + 1) * 2 = k * 2 + 2 by ring,
      semigrpOp_add_steps (k * 2) 2 (hInt _ 0 g), ← qStepOp_def, ih, h2]

private theorem hasAperiodicQEstimate_threeState :
    HasAperiodicQEstimate threeStateKernel 2 threePart threeV threeV (Measure.dirac 0) 1 0
      (1 / 2) 1 :=
  { periodic :=
      { subMarkov := threeStateKernel_isSubMarkov, period_pos := by norm_num
        measurableSet_part := fun _ ↦ MeasurableSet.of_discrete
        pairwise_disjoint := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [threePart, Set.disjoint_left]
        iUnion_eq_univ := by
          ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          fin_cases x
          · exact ⟨0, by simp [threePart]⟩
          · exact ⟨1, by simp [threePart]⟩
          · exact ⟨1, by simp [threePart]⟩
        step_periodic := fun i j x hx ↦ by
          rw [threeStateKernel_apply]
          fin_cases i <;> fin_cases j <;> fin_cases x <;> simp [threePart] at hx ⊢ }
    measurable_V := measurable_of_countable threeV
    one_le_V := fun x hx ↦ by
      have hx0 : x = 0 := by simpa [threePart] using hx
      subst hx0; simp [threeV]
    V_eq_zero_outside := fun x hx ↦ by
      have hx0 : x ≠ 0 := by simpa [threePart] using hx
      simp [threeV, hx0]
    integrable_V_pow := fun m x ↦
      threeStateKernel_isSubMarkov.integrable_of_bdd m x (measurable_of_countable threeV) (M := 1)
        fun y ↦ by fin_cases y <;> simp [threeV]
    theta0_pos := zero_lt_one, theta0_le_one := le_rfl, C_Q_nonneg := le_rfl
    alpha_pos := by norm_num, alpha_lt_one := by norm_num
    measurable_eta := measurable_of_countable threeV
    eta_nonneg := fun x ↦ by fin_cases x <;> simp [threeV]
    eta_eq_zero_outside := fun x hx ↦ by
      have hx0 : x ≠ 0 := by simpa [threePart] using hx
      simp [threeV, hx0]
    exists_eta_pos := ⟨0, by simp [threePart], by simp [threeV]⟩
    etaRatioBound_nonneg := zero_le_one
    eta_le_mul_V := fun x _ ↦ by simp [threeV]
    isProb_nu := inferInstance
    nu_support_A0 := by simp [threePart, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    integrable_V_nu := integrable_dirac (by norm_num)
    nu_eta_pos := by rw [integral_dirac]; simp [threeV]
    q_estimate := fun g _ _ k x hx ↦ by
      have hx0 : x = 0 := by simpa [threePart] using hx
      subst hx0
      rw [threeStateKernel_qStepOp, integral_dirac]; simp [threeV] }

/-- **Counterexample for `n = 0` in Theorem 3.2 (`\eqref{eq:main-1}` and
`\eqref{eq:main-2}`, `note_periodic_2022_10_21.tex` lines 157, 415, 426–440)**:
On the `3`-state `2`-periodic Markov chain `threeStateKernel` with `A_0 = {0}`, `A_1 = {1, 2}`,
`P(0) = \delta_1`, `P(1) = P(2) = \delta_0`, `\theta_0 = 1`, `C_Q = 0` (so `C'_Q = 0` and
`\eqref{eq:hyp-main}` holds even at `n = 0`), `\mu = \delta_2`, and `f_M = M \cdot 1_{\{2\}}`,
we have `f_M \in \mathcal{B}_V` for every `M : ℝ`, yet at `n = 0`, `j = 0`,
`|condSemigrpPair P 0 \mu f_M - periodicLimitPair P 2 A \eta \nu \mu 0 f_M| = |M|`, which cannot
be bounded by any `f`-independent constant `C` for either `\eqref{eq:main-1}` or
`\eqref{eq:main-2}`. -/
theorem thm_QLD_periodic_zero_step_counterexample :
    HasAperiodicQEstimate threeStateKernel 2 threePart threeV threeV (Measure.dirac 0) 1 0
      (1 / 2) 1 ∧
      (∀ (C : ℝ) (φ₂ : Fin 3 → ℝ),
        (∀ x ∉ threePart 0, φ₂ x = 0) → (∃ x ∈ threePart 0, 0 < φ₂ x) →
        ∃ (μ : Measure (Fin 3)) (f : Fin 3 → ℝ),
          IsProbabilityMeasure μ ∧
          0 < (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
            (μ.restrict (threePart i)) φ₂) ∧
          memBV threeStateKernel 2 threePart threeV f ∧
          C * ((∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
              (μ.restrict (threePart i)) threeV) /
            (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
              (μ.restrict (threePart i)) φ₂)) <
            |condSemigrpPair threeStateKernel (0 * 2 + 0) μ f -
              periodicLimitPair threeStateKernel 2 threePart threeV (Measure.dirac 0) μ
                ⟨0, by norm_num⟩ f|) ∧
      (∀ C' : ℝ,
        ∃ (μ : Measure (Fin 3)) (f : Fin 3 → ℝ),
          IsProbabilityMeasure μ ∧
          0 < (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
            (μ.restrict (threePart i)) threeV) ∧
          cPrimeQ 2 threeV (Measure.dirac 0) 1 0 (1 / 2) 1 * ((1 : ℝ) ^ (4 * 2))⁻¹ *
              (1 / 2 : ℝ) ^ (0 : ℕ) *
              ((∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
                  (μ.restrict (threePart i)) threeV) /
                (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
                  (μ.restrict (threePart i)) threeV)) ≤ 1 / 2 ∧
          memBV threeStateKernel 2 threePart threeV f ∧
          C' * ((∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
              (μ.restrict (threePart i)) threeV) /
            (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
              (μ.restrict (threePart i)) threeV)) <
            |condSemigrpPair threeStateKernel (0 * 2 + 0) μ f -
              periodicLimitPair threeStateKernel 2 threePart threeV (Measure.dirac 0) μ
                ⟨0, by norm_num⟩ f|) := by
  have hQ := hasAperiodicQEstimate_threeState
  let μ : Measure (Fin 3) := Measure.dirac 2
  have hres0 : μ.restrict (threePart 0) = 0 := by
    ext s hs; rw [Measure.restrict_apply hs]; simp [μ, threePart]
  have hres1 : μ.restrict (threePart 1) = Measure.dirac 2 := by
    ext s hs; rw [Measure.restrict_apply hs]
    simp only [μ, threePart, Measure.dirac_apply' _ (hs.inter MeasurableSet.of_discrete),
      Measure.dirac_apply' _ hs]
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [h2]
  have hsum_gen : ∀ g : Fin 3 → ℝ,
      (∑ i : Fin 2, measureSemigrpPair threeStateKernel (2 - i.1)
        (μ.restrict (threePart i)) g) = g 0 := fun g ↦ by
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hres0, hres1, measureSemigrpPair_def,
      measureSemigrpPair_def, integral_zero_measure, zero_add, integral_dirac,
      show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one]
  have hf_memBV : ∀ M : ℝ, memBV threeStateKernel 2 threePart threeV
      (fun x : Fin 3 ↦ if x = 2 then M else 0) := fun M ↦ by
    rw [memBV_iff]
    refine ⟨by norm_num, measurable_of_countable _, fun m x ↦
        threeStateKernel_isSubMarkov.integrable_of_bdd m x (measurable_of_countable _) (M := |M|)
          (fun y ↦ by split_ifs <;> simp),
      fun i x hx ↦ ?_⟩
    have hx0 : x = 0 := by simpa [threePart] using hx
    subst hx0
    fin_cases i
    · dsimp only
      rw [semigrpOp_zero _ (measurable_of_countable _)]; simp [threePart, threeV]
    · dsimp only
      rw [threeStateKernel_semigrpOp_one]; simp [threePart, threeV]
  have hdiff : ∀ M : ℝ,
      |condSemigrpPair threeStateKernel (0 * 2 + 0) μ (fun x : Fin 3 ↦ if x = 2 then M else 0) -
        periodicLimitPair threeStateKernel 2 threePart threeV (Measure.dirac 0) μ
          ⟨0, by norm_num⟩ (fun x : Fin 3 ↦ if x = 2 then M else 0)| = |M| := fun M ↦ by
    let f : Fin 3 → ℝ := fun x ↦ if x = 2 then M else 0
    have hcond : condSemigrpPair threeStateKernel (0 * 2 + 0) μ f = M := by
      rw [condSemigrpPair_def, measureSemigrpPair_def, measureSemigrpPair_def,
        show 0 * 2 + 0 = 0 by rfl, integral_dirac, integral_dirac,
        semigrpOp_zero _ (measurable_of_countable f), semigrpOp_zero _ measurable_const]
      simp [f]
    have hlim : periodicLimitPair threeStateKernel 2 threePart threeV (Measure.dirac 0) μ
        ⟨0, by norm_num⟩ f = 0 := by
      rw [periodicLimitPair_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        hres0, hres1]
      simp only [measureSemigrpPair_def, integral_zero_measure, zero_mul, zero_add,
        integral_dirac, show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one, threeV,
        ite_true, one_mul, add_zero, f, show (1 : Fin 3) ≠ 2 by decide, ite_false]
      norm_num
    rw [hcond, hlim, sub_zero]
  refine ⟨hQ, ?_, ?_⟩
  · intro C φ₂ _ hφ₂_pos
    rcases hφ₂_pos with ⟨x₀, hx₀, hpos⟩
    have hx₀0 : x₀ = 0 := by simpa [threePart] using hx₀
    subst hx₀0
    let M : ℝ := |C * (1 / φ₂ 0)| + 1
    refine ⟨μ, fun x ↦ if x = 2 then M else 0, inferInstance, ?_, hf_memBV M, ?_⟩
    · rw [hsum_gen φ₂]; exact hpos
    · rw [hsum_gen threeV, hsum_gen φ₂, hdiff M]
      simp only [threeV, ite_true]
      have hM_pos : 0 < M := by dsimp [M]; positivity
      rw [abs_of_pos hM_pos]
      linarith [le_abs_self (C * (1 / φ₂ 0))]
  · intro C'
    let M : ℝ := |C'| + 1
    refine ⟨μ, fun x ↦ if x = 2 then M else 0, inferInstance, ?_, ?_, hf_memBV M, ?_⟩
    · rw [hsum_gen threeV]; simp [threeV]
    · rw [cPrimeQ_def]; norm_num
    · rw [hsum_gen threeV, hdiff M]
      simp only [threeV, ite_true, div_one, mul_one]
      have hM_pos : 0 < M := by dsimp [M]; positivity
      rw [abs_of_pos hM_pos]
      linarith [le_abs_self C']

/-- **Counterexample for `n = 0` in Theorem 5.1(iii) (`\eqref{eq:Q-proc-11}`,
`note_periodic_2022_10_21.tex` lines 714–722)**:
On `threeStateKernel` (`t = 2`, `\theta_0 = 1`, `C_Q = 0`, so `C'_Q = 0`), with
`\mu' = \delta_2` (supported on `posEtaSet = Set.univ`) and `h_M = M \cdot 1_{\{2\}}`, the
stronger two-sided bound `|P_k((A k).indicator h_M * \eta_{t - k})(x)| ≤ V(x)` holds on `A_0 = {0}`
for every `M : ℝ`, yet at `n = 0`, `j = 0`, the left-hand side of `\eqref{eq:Q-proc-11}` equals
`|M|`, violating `\eqref{eq:Q-proc-11}` for every `h`-independent constant `C`. -/
theorem thm_Q_process_zero_step_counterexample :
    HasAperiodicQEstimate threeStateKernel 2 threePart threeV threeV (Measure.dirac 0) 1 0
      (1 / 2) 1 ∧
      ∀ C : ℝ,
        ∃ (μ' : Measure (Fin 3)) (h : Fin 3 → ℝ),
          IsProbabilityMeasure μ' ∧
          μ' (posEtaSet threeStateKernel 2 threePart threeV)ᶜ = 0 ∧
          (∀ (k : Fin 2) (x : Fin 3), x ∈ threePart 0 →
            |semigrpOp threeStateKernel k.1
              (fun y ↦ (threePart k).indicator h y *
                etaStep threeStateKernel 1 threeV (2 - k.1) y) x| ≤ threeV x) ∧
          C * (∑ i : Fin 2, ∫ x, semigrpOp threeStateKernel (2 - i.1) threeV x /
              etaStep threeStateKernel 1 threeV (2 - i.1) x ∂(μ'.restrict (threePart i))) <
            |(∫ x, qProcSemigrpOp threeStateKernel 2 threePart 1 threeV 0 0 h x ∂μ') -
              ∑ i : Fin 2, μ'.real (threePart i) *
                ∫ y, h y ∂(periodicComponentMeasure threeStateKernel 2 1 (Measure.dirac 0)
                  threeV ((i.1 + 0) % 2))| := by
  have hQ := hasAperiodicQEstimate_threeState
  have hP2_V0 : semigrpOp threeStateKernel 2 threeV 0 = 1 := by
    have hq := threeStateKernel_qStepOp 1 threeV
    rw [qStepOp_def] at hq
    simpa [threeV] using hq
  have hpos_all : posEtaSet threeStateKernel 2 threePart threeV = Set.univ := by
    ext x; rw [mem_posEtaSet_iff]; fin_cases x
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, by simp [threePart], by
        change 0 < semigrpOp threeStateKernel 2 threeV 0; rw [hP2_V0]; norm_num⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, by simp [threePart], by
        dsimp only; rw [Fin.val_one, show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one]
        simp [threeV]⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, by simp [threePart], by
        dsimp only; rw [Fin.val_one, show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one]
        simp [threeV]⟩⟩
  have heta1_1 : etaStep threeStateKernel 1 threeV 1 1 = 1 := by
    rw [etaStep_def, threeStateKernel_semigrpOp_one]; simp [threeV]
  have heta1_2 : etaStep threeStateKernel 1 threeV 1 2 = 1 := by
    rw [etaStep_def, threeStateKernel_semigrpOp_one]; simp [threeV]
  have heta3_2 : etaStep threeStateKernel 1 threeV 3 2 = 1 := by
    have hInt3 : Integrable threeV ((threeStateKernel ^ 3) 2) :=
      threeStateKernel_isSubMarkov.integrable_of_bdd 3 2 (measurable_of_countable threeV) (M := 1)
        fun y ↦ by fin_cases y <;> simp [threeV]
    have hadd := semigrpOp_add_steps (P := threeStateKernel) 1 2 hInt3
    rw [etaStep_def, hadd, threeStateKernel_semigrpOp_one]
    change (1 ^ 3)⁻¹ * semigrpOp threeStateKernel 2 threeV 0 = 1
    rw [hP2_V0]; norm_num
  let μ' : Measure (Fin 3) := Measure.dirac 2
  have hres0 : μ'.restrict (threePart 0) = 0 := by
    ext s hs; rw [Measure.restrict_apply hs]; simp [μ', threePart]
  have hres1 : μ'.restrict (threePart 1) = Measure.dirac 2 := by
    ext s hs; rw [Measure.restrict_apply hs]
    simp only [μ', threePart, Measure.dirac_apply' _ (hs.inter MeasurableSet.of_discrete),
      Measure.dirac_apply' _ hs]
    by_cases h2 : (2 : Fin 3) ∈ s <;> simp [h2]
  have hcomp1 : periodicComponentMeasure threeStateKernel 2 1 (Measure.dirac 0) threeV 1 =
      Measure.dirac 1 := by
    have hact1 : measureAct threeStateKernel 1 (Measure.dirac (0 : Fin 3)) = Measure.dirac 1 := by
      ext u hu
      rw [measureAct_apply _ 1 _ hu, lintegral_dirac' _ ((threeStateKernel ^ 1).measurable_coe hu),
        pow_one, threeStateKernel_apply]
    ext s hs
    rw [periodicComponentMeasure_def, smul_apply, smul_eq_mul, hact1, withDensity_apply _ hs,
      ← lintegral_indicator hs, lintegral_dirac' _ ((measurable_of_countable _).indicator hs)]
    by_cases h1 : (1 : Fin 3) ∈ s
    · simp only [Set.indicator_of_mem h1, show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one,
        threeV, ite_true, one_pow, inv_one, ENNReal.ofReal_one, mul_one,
        Measure.dirac_apply' _ hs, Pi.one_apply]
    · simp [h1, Measure.dirac_apply' _ hs]
  refine ⟨hQ, fun C ↦ ?_⟩
  let M : ℝ := |C| + 1
  let h : Fin 3 → ℝ := fun x ↦ if x = 2 then M else 0
  refine ⟨μ', h, inferInstance, by rw [hpos_all, Set.compl_univ, measure_empty], ?_, ?_⟩
  · intro k x hx
    have hx0 : x = 0 := by simpa [threePart] using hx
    subst hx0
    fin_cases k
    · dsimp only
      rw [semigrpOp_zero _ (measurable_of_countable _)]; simp [threePart, h, threeV]
    · dsimp only
      rw [threeStateKernel_semigrpOp_one]; simp [threePart, h, threeV]
  · have hweight : (∑ i : Fin 2, ∫ x, semigrpOp threeStateKernel (2 - i.1) threeV x /
        etaStep threeStateKernel 1 threeV (2 - i.1) x ∂(μ'.restrict (threePart i))) = 1 := by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hres0, hres1, integral_zero_measure,
        zero_add, integral_dirac, show 2 - 1 = 1 by rfl, threeStateKernel_semigrpOp_one, heta1_2]
      simp [threeV]
    have hq0 : qProcSemigrpOp threeStateKernel 2 threePart 1 threeV 0 0 h 2 = M := by
      rw [hQ.periodic.qProcSemigrpOp_of_mem 1 threeV 0 0 h (i := 1) (by simp [threePart])
        (hpos_all.symm ▸ Set.mem_univ 2)]
      simp only [Fin.val_one, zero_mul, add_zero, pow_zero, inv_one, one_mul,
        show 2 - 1 = 1 by rfl, show 2 * 2 - 1 - 0 = 3 by rfl, heta1_2, div_one]
      rw [semigrpOp_zero _ (measurable_of_countable _), heta3_2]
      simp [h]
    have hμ0 : μ'.real (threePart 0) = 0 := by simp [μ', threePart, measureReal_def]
    have hμ1 : μ'.real (threePart 1) = 1 := by simp [μ', threePart, measureReal_def]
    rw [hweight, mul_one, integral_dirac, hq0, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      hμ0, hμ1, zero_mul, zero_add, one_mul, show (1 + 0) % 2 = 1 by rfl, hcomp1, integral_dirac]
    simp only [h, show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rw [abs_of_pos hM_pos]
    linarith [le_abs_self C]

/-! ### Part 5: One-Sided Bound in Theorem 5.1(iii) (`note_periodic_2022_10_21.tex` line 717) -/

/-- **Counterexample for the One-Sided Bound `P_k(h \eta_{t - k}) ≤ V` in
Theorem 5.1(iii) (`\eqref{eq:Q-proc-11}`, `note_periodic_2022_10_21.tex` lines 714–722)**:
On `lazyTwoKernel` (`t = 1`, `\theta_0 = 1`, `V = \eta = 1`,
`\nu = \frac{1}{2}(\delta_0 + \delta_1)`, `C_Q = 1`, `\alpha = 1 / 2`), for every `C : ℝ`, taking
`\mu' = \delta_0` and `h_M = -M \cdot 1_{\{0\}}` satisfies the literal one-sided bound
`P_0(h_M \eta_1)(x) = h_M(x) ≤ 0 ≤ 1 = V(x)` for all `x`, yet at `n = 1`, `j = 0`,
`|μ' Q_1 h_M - ν(h_M)| = M / 4`, which exceeds `C * (1 / 2) ^ 1 * 1` for large `M`. -/
theorem thm_Q_process_one_sided_bound_counterexample :
    let A : Fin 1 → Set (Fin 2) := fun _ ↦ Set.univ
    let V : Fin 2 → ℝ := fun _ ↦ 1
    let ν : Measure (Fin 2) :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
    HasAperiodicQEstimate lazyTwoKernel 1 A V V ν 1 1 (1 / 2) 1 ∧
      ∀ C : ℝ,
        ∃ (μ' : Measure (Fin 2)) (h : Fin 2 → ℝ),
          IsProbabilityMeasure μ' ∧
          μ' (posEtaSet lazyTwoKernel 1 A V)ᶜ = 0 ∧
          (∀ (k : Fin 1) (x : Fin 2), x ∈ A 0 →
            semigrpOp lazyTwoKernel k.1
              (fun y ↦ (A k).indicator h y * etaStep lazyTwoKernel 1 V (1 - k.1) y) x ≤ V x) ∧
          C * (1 / 2 : ℝ) ^ (1 : ℕ) *
              (∑ i : Fin 1, ∫ x, semigrpOp lazyTwoKernel (1 - i.1) V x /
                etaStep lazyTwoKernel 1 V (1 - i.1) x ∂(μ'.restrict (A i))) <
            |(∫ x, qProcSemigrpOp lazyTwoKernel 1 A 1 V 1 0 h x ∂μ') -
              ∑ i : Fin 1, μ'.real (A i) *
                ∫ y, h y ∂(periodicComponentMeasure lazyTwoKernel 1 1 ν V ((i.1 + 0) % 1))| := by
  let A : Fin 1 → Set (Fin 2) := fun _ ↦ Set.univ
  let V : Fin 2 → ℝ := fun _ ↦ 1
  let ν : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  have hQ : HasAperiodicQEstimate lazyTwoKernel 1 A V V ν 1 1 (1 / 2) 1 :=
    thm_QLD_periodic_alpha_bar_lt_alpha_counterexample.1
  have hP_V : ∀ (m : ℕ) (x : Fin 2), semigrpOp lazyTwoKernel m V x = 1 := fun m x ↦ by
    rw [lazyTwoKernel_semigrpOp]; simp only [V]; ring
  have heta : ∀ (m : ℕ) (x : Fin 2), etaStep lazyTwoKernel 1 V m x = 1 := fun m x ↦ by
    rw [etaStep_def, hP_V]; norm_num
  have hpos_all : posEtaSet lazyTwoKernel 1 A V = Set.univ := by
    ext x; rw [mem_posEtaSet_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, trivial, by
      rw [Fin.val_zero, Nat.sub_zero, hP_V]; norm_num⟩⟩
  have hcomp0 : periodicComponentMeasure lazyTwoKernel 1 1 ν V 0 = ν := by
    ext s hs
    rw [periodicComponentMeasure_def, smul_apply, smul_eq_mul, measureAct_zero,
      withDensity_apply _ hs]
    simp only [Nat.sub_zero, pow_one, inv_one, ENNReal.ofReal_one, one_mul, hP_V]
    rw [setLIntegral_one]
  have hint_nu : ∀ g : Fin 2 → ℝ, ∫ y, g y ∂ν = (g 0 + g 1) / 2 := fun g ↦ by
    have hI0 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : Fin 2)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have hI1 : Integrable g (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : Fin 2)) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hI0 hI1, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul, integral_dirac, integral_dirac]
    ring
  refine ⟨hQ, fun C ↦ ?_⟩
  let M : ℝ := 4 * (|C| + 1)
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  let h : Fin 2 → ℝ := fun x ↦ if x = 0 then -M else 0
  let μ' : Measure (Fin 2) := Measure.dirac 0
  refine ⟨μ', h, inferInstance, by rw [hpos_all, Set.compl_univ, measure_empty], ?_, ?_⟩
  · intro k x _
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [Fin.val_zero, Nat.sub_zero, semigrpOp_zero _ (measurable_of_countable _),
      Set.indicator_univ, heta, mul_one]
    dsimp [h, V]
    split_ifs <;> linarith
  · have hq1 : qProcSemigrpOp lazyTwoKernel 1 A 1 V 1 0 h 0 = -(3 / 4 : ℝ) * M := by
      rw [hQ.periodic.qProcSemigrpOp_of_mem 1 V 1 0 h (i := 0) trivial
        (hpos_all.symm ▸ Set.mem_univ 0)]
      simp only [Fin.val_zero, Nat.sub_zero, mul_one, add_zero, one_pow, inv_one, one_mul,
        show 2 * 1 - 0 - 0 = 2 by rfl, heta, div_one, mul_one]
      rw [lazyTwoKernel_semigrpOp]
      have h1 : (1 : Fin 2) - 0 = 1 := by decide
      rw [h1]; dsimp [h]; norm_num
    have hμ_univ : μ'.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hweight : (∑ i : Fin 1, ∫ x, semigrpOp lazyTwoKernel (1 - i.1) V x /
        etaStep lazyTwoKernel 1 V (1 - i.1) x ∂(μ'.restrict (A i))) = 1 := by
      rw [Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero]
      simp only [A, Measure.restrict_univ, hP_V, heta, div_one, integral_const, hμ_univ,
        smul_eq_mul, mul_one]
    rw [hweight, mul_one, integral_dirac, hq1, Fin.sum_univ_one, Fin.val_zero,
      show (0 + 0) % 1 = 0 by rfl, hcomp0, hint_nu]
    change C * (1 / 2 : ℝ) ^ (1 : ℕ) < |-(3 / 4 : ℝ) * M - μ'.real Set.univ * ((h 0 + h 1) / 2)|
    rw [hμ_univ, one_mul]
    simp only [h, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, add_zero]
    have hsub : -(3 / 4 : ℝ) * M - -M / 2 = -(M / 4) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
    dsimp [M]
    linarith [le_abs_self C]

end Papers.arxiv_2211_02706

