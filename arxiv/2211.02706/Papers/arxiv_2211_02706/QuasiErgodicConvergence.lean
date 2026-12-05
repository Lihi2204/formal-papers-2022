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


public import Papers.arxiv_2211_02706.QuasiErgodic

/-!
# Conditional L^2 Convergence and Corollary 6.2 (`\label{cor:QED-periodic}`)

This module formalizes conditional `L²` convergence (`\eqref{eq:QED-periodic-squared}`,
`tendsto_condEmpiricalSqDiff_zero`) and convergence in conditional probability (`Corollary 6.2`,
`\label{cor:QED-periodic}`, `\eqref{eq:1}`, `cor_QED_periodic`, `note_periodic_2022_10_21.tex`
lines 836–846 & 916–1005) of Nicolas Champagnat and Denis Villemonais,
*Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]
variable {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}

/-! ### Part 3: Conditional `L²` Convergence and Corollary 6.2 (`\label{cor:QED-periodic}`) -/

/-- The conditional second moment of the centered empirical average
`\mathbb{E}_\mu[(\frac{1}{N+1} \sum_{m=0}^N f(X_m) - \nu_{\text{QE}}(f))^2 \mid N < \tau_\partial]`
(Section 6, proof of Corollary 6.2, `note_periodic_2022_10_21.tex` lines 919–935). -/
noncomputable def condEmpiricalSqDiff (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν μ : Measure E)
    (η : E → ℝ) (hP : IsSubMarkovKernel P) (f : E → ℝ) (N : ℕ) : ℝ :=
  (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
      (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2 ∂(probMeasure P hP μ)) /
    (probMeasure P hP μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}

/-- Definitional equality for `condEmpiricalSqDiff`. -/
theorem condEmpiricalSqDiff_def (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν μ : Measure E)
    (η : E → ℝ) (hP : IsSubMarkovKernel P) (f : E → ℝ) (N : ℕ) :
    condEmpiricalSqDiff P t θ₀ ν μ η hP f N =
      (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
          (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2 ∂(probMeasure P hP μ)) /
        (probMeasure P hP μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω} := by rfl

omit [MeasurableSpace E] in
private theorem sq_finset_range_sum (a : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), a m) ^ 2 =
      (∑ m ∈ Finset.range (N + 1), a m ^ 2) +
        2 * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Ico (n + 1) (N + 1), a n * a m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ (fun m ↦ a m ^ 2) (N + 1),
      Finset.sum_range_succ (fun n ↦ ∑ m ∈ Finset.Ico (n + 1) (N + 2), a n * a m) (N + 1)]
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    have hIco : ∀ n ∈ Finset.range (N + 1),
        (∑ m ∈ Finset.Ico (n + 1) (N + 2), a n * a m) =
          (∑ m ∈ Finset.Ico (n + 1) (N + 1), a n * a m) + a n * a (N + 1) := fun n hn ↦
      Finset.sum_Ico_succ_top (Finset.mem_range.mp hn) (fun m ↦ a n * a m)
    rw [Finset.sum_congr rfl hIco, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

private theorem condEmpiricalSqDiff_zero_mean_tendsto
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1)
    (hg_mean : quasiErgodicPair P t θ₀ ν η g = 0)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ_pos : ∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i)))
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) :
    Tendsto (fun N : ℕ ↦
      (∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
          (empiricalAvg g N ω) ^ 2 ∂(probMeasure P hQ.periodic.subMarkov μ)) /
        (probMeasure P hQ.periodic.subMarkov μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω})
      atTop (𝓝 0) := by
  have ht : 0 < t := hQ.periodic.period_pos
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have : IsMarkovKernel (extKernel P) := hQ.periodic.subMarkov.isMarkovKernel_extKernel
  have : IsFiniteMeasure (probMeasure P hQ.periodic.subMarkov μ) := by
    rw [probMeasure_def]; infer_instance
  let Pμ := probMeasure P hQ.periodic.subMarkov μ
  let T : ℕ → Set (PathSpace E) := fun N ↦ {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}
  let S_V : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V
  let S_η : ℝ := ∑ i : Fin t, ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))
  rcases hμ_pos with ⟨i_pos, hi_pos⟩
  have hS_η_pos : 0 < S_η := Finset.sum_pos'
    (fun i _ ↦ integral_nonneg (etaStep_nonneg hQ (t - i.1))) ⟨i_pos, Finset.mem_univ _, hi_pos⟩
  have hS_V_nn : 0 ≤ S_V := Finset.sum_nonneg fun i _ ↦ by
    rw [measureSemigrpPair_def]; exact integral_nonneg (semigrpOp_nonneg _ hQ.V_nonneg)
  let C_V : ℝ := (θ₀ ^ t)⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q)
  have hCV_nn : 0 ≤ C_V := mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t))
    (add_nonneg (mul_nonneg hQ.etaRatioBound_nonneg (integral_nonneg hQ.V_nonneg)) hQ.C_Q_nonneg)
  let K_off : ℝ := cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * C_V +
    (θ₀ ^ (2 * t))⁻¹ * etaRatioBound + cPrimeQ t V ν θ₀ C_Q α etaRatioBound
  have hK_nn : 0 ≤ K_off := add_nonneg (add_nonneg (mul_nonneg (cPointwiseQED_nonneg hQ) hCV_nn)
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)) hQ.etaRatioBound_nonneg))
    hQ.cPrimeQ_nonneg
  have hden_ev : ∀ᶠ N in atTop,
      (θ₀ ^ (2 * t) * S_η / 2) ≤ (θ₀ ^ N)⁻¹ * Pμ.real (T N) := by
    have hα_lim : Tendsto (fun N : ℕ ↦ cPrimeQ t V ν θ₀ C_Q α etaRatioBound * S_V *
        α ^ (N / t - 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le hQ.alpha_lt_one |>.comp
        ((tendsto_sub_atTop_nat 1).comp (Nat.tendsto_div_const_atTop ht.ne'))).const_mul
          (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * S_V)
    filter_upwards [eventually_ge_atTop t, hα_lim.eventually (gt_mem_nhds
      (show 0 < θ₀ ^ (2 * t) * S_η / 2 by have := hQ.theta0_pos; positivity))] with N hNt hα_lt
    let k : Fin t := ⟨N % t, Nat.mod_lt N ht⟩
    have hN_eq : N / t * t + k.1 = N := by dsimp [k]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hthm := thm_eta_periodic_measure hQ hIntV hQ.memBV_const_one
      ((Nat.le_div_iff_mul_le ht).mpr (by simpa using hNt)) k
    rw [hN_eq, (measure_denom_eq_and_lower hQ μ k).1] at hthm
    have hPμ_eq : Pμ.real (T N) = measureSemigrpPair P N μ (fun _ ↦ (1 : ℝ)) := by
      rw [measureReal_def, probMeasure_lt_tauPartial hQ.periodic.subMarkov μ N, ← measureReal_def,
        hQ.periodic.subMarkov.measureSemigrpPair_const_one N μ]
    have hc_ge : θ₀ ^ (2 * t) * S_η ≤ _ := (measure_denom_eq_and_lower hQ μ k).2
    have habs := (neg_le_abs _).trans hthm; rw [hPμ_eq]; dsimp [S_V] at hα_lt; linarith
  let C_tot : ℝ := 1 + 6 * (t : ℝ) + 4 * K_off * S_V / (θ₀ ^ (2 * t) * S_η)
  have hmain : ∀ᶠ N in atTop,
      0 ≤ (∫ ω in T N, (empiricalAvg g N ω) ^ 2 ∂Pμ) / Pμ.real (T N) ∧
      (∫ ω in T N, (empiricalAvg g N ω) ^ 2 ∂Pμ) / Pμ.real (T N) ≤
        C_tot * ((N + 1 : ℕ) : ℝ)⁻¹ := by
    filter_upwards [hden_ev, eventually_ge_atTop (3 * t)] with N hden hN3t
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hPμ_pos : 0 < Pμ.real (T N) := (mul_pos_iff_of_pos_left (inv_pos.mpr
      (pow_pos hQ.theta0_pos N))).mp (lt_of_lt_of_le (by have := hQ.theta0_pos; positivity) hden)
    refine ⟨div_nonneg (setIntegral_nonneg (measurableSet_lt_tauPartial N) fun _ _ ↦ sq_nonneg _)
      hPμ_pos.le, ?_⟩
    have hg_opt : ∀ (ω : PathSpace E) (k : ℕ), |Option.elim (ω k) 0 g| ≤ 1 := fun ω k ↦ by
      simpa using abs_optionElim_le hg_bdd (ω k)
    have hsq_le : ∀ x : ℝ, |x| ≤ 1 → x ^ 2 ≤ 1 := fun x hx ↦ by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
    have hInt_sq : ∀ m : ℕ,
        Integrable (fun ω : PathSpace E ↦ (Option.elim (ω m) 0 g) ^ 2) (Pμ.restrict (T N)) :=
      fun m ↦ Integrable.of_bound (((measurable_optionElim_zero hg_meas).comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m)).pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hsq_le _ (hg_opt ω m))
    have hInt_mul : ∀ n m : ℕ,
        Integrable (fun ω : PathSpace E ↦ Option.elim (ω n) 0 g * Option.elim (ω m) 0 g)
          (Pμ.restrict (T N)) := fun n m ↦
      Integrable.of_bound (((measurable_optionElim_zero hg_meas).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) n)).mul
        ((measurable_optionElim_zero hg_meas).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hg_opt ω n) (hg_opt ω m) (abs_nonneg _) zero_le_one).trans
            (by norm_num))
    have hexp : ∫ ω in T N, (empiricalAvg g N ω) ^ 2 ∂Pμ =
        (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          ((∑ m ∈ Finset.range (N + 1), ∫ ω in T N, (Option.elim (ω m) 0 g) ^ 2 ∂Pμ) +
            2 * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Ico (n + 1) (N + 1),
              ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) := by
      have hI1 := (integrable_and_integral_finset_sum_qe (Finset.range (N + 1))
        (fun m _ ↦ hInt_sq m)).1
      have hI2_inner : ∀ n ∈ Finset.range (N + 1),
          Integrable (fun ω ↦ ∑ m ∈ Finset.Ico (n + 1) (N + 1),
            Option.elim (ω n) 0 g * Option.elim (ω m) 0 g) (Pμ.restrict (T N)) := fun n _ ↦
        (integrable_and_integral_finset_sum_qe (Finset.Ico (n + 1) (N + 1))
          (fun m _ ↦ hInt_mul n m)).1
      have hI2 := (integrable_and_integral_finset_sum_qe (Finset.range (N + 1)) hI2_inner).1
      have hcongr : (fun ω ↦ (empiricalAvg g N ω) ^ 2) = fun ω ↦ (((N + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          ((∑ m ∈ Finset.range (N + 1), (Option.elim (ω m) 0 g) ^ 2) +
            2 * ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Ico (n + 1) (N + 1),
              Option.elim (ω n) 0 g * Option.elim (ω m) 0 g) := funext fun ω ↦ by
        rw [empiricalAvg_def, mul_pow, sq_finset_range_sum]
      rw [hcongr, integral_const_mul, integral_add hI1 (hI2.const_mul 2),
        (integrable_and_integral_finset_sum_qe (Finset.range (N + 1)) (fun m _ ↦ hInt_sq m)).2,
        integral_const_mul,
        (integrable_and_integral_finset_sum_qe (Finset.range (N + 1)) hI2_inner).2,
        Finset.sum_congr rfl fun n _ ↦
          (integrable_and_integral_finset_sum_qe (Finset.Ico (n + 1) (N + 1))
            (fun m _ ↦ hInt_mul n m)).2]
    have hdiag : (∑ m ∈ Finset.range (N + 1), ∫ ω in T N, (Option.elim (ω m) 0 g) ^ 2 ∂Pμ) ≤
        ((N + 1 : ℕ) : ℝ) * Pμ.real (T N) := by
      have hterm : ∀ m ∈ Finset.range (N + 1),
          (∫ ω in T N, (Option.elim (ω m) 0 g) ^ 2 ∂Pμ) ≤ Pμ.real (T N) := fun m _ ↦
        (integral_mono (hInt_sq m) (integrable_const 1)
          fun ω ↦ hsq_le _ (hg_opt ω m)).trans_eq (by simp)
      exact (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    let n_cut : ℕ := N + 1 - 3 * t
    have hcut_le : n_cut ≤ N + 1 := Nat.sub_le _ _
    have hoff_tail : (∑ n ∈ Finset.Ico n_cut (N + 1), ∑ m ∈ Finset.Ico (n + 1) (N + 1),
        ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) ≤
        (3 * (t : ℝ)) * ((N + 1 : ℕ) : ℝ) * Pμ.real (T N) := by
      have hterm : ∀ n m : ℕ,
          (∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) ≤ Pμ.real (T N) :=
        fun n m ↦ (integral_mono (hInt_mul n m) (integrable_const 1) fun ω ↦
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            ((mul_le_mul (hg_opt ω n) (hg_opt ω m) (abs_nonneg _) zero_le_one).trans
              (by norm_num)))).trans_eq (by simp)
      calc _ ≤ ∑ _n ∈ Finset.Ico n_cut (N + 1), ((N + 1 : ℕ) : ℝ) * Pμ.real (T N) :=
            Finset.sum_le_sum fun n _ ↦ (Finset.sum_le_sum fun m _ ↦ hterm n m).trans (by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le (N + 1) (n + 1)))
                hPμ_pos.le)
        _ = (3 * (t : ℝ)) * ((N + 1 : ℕ) : ℝ) * Pμ.real (T N) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show N + 1 - n_cut = 3 * t by dsimp [n_cut]; omega]; push_cast; ring
    have hoff_main : ∀ n ∈ Finset.range n_cut,
        (θ₀ ^ N)⁻¹ * (∑ m ∈ Finset.Ico (n + 1) (N + 1),
          ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) ≤
        K_off * S_V := fun n hn ↦ by
      have hn_lt : n < n_cut := Finset.mem_range.mp hn
      let L : ℕ := N - n
      have hL3 : 3 ≤ L / t := (Nat.le_div_iff_mul_le ht).mpr (by dsimp [L, n_cut] at *; omega)
      have hsum_sem : (∑ m ∈ Finset.Ico (n + 1) (N + 1),
            ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) =
          measureSemigrpPair P n μ (fun x ↦ g x * ∑ r ∈ Finset.Ico 1 (L + 1),
            semigrpOp P r (fun y ↦ g y * semigrpOp P (L - r) (fun _ ↦ (1 : ℝ)) y) x) := by
        rw [Finset.sum_congr rfl fun m hm ↦ setIntegral_lt_tauPartial_mul_eval_le
          hQ.periodic.subMarkov μ (by have := (Finset.mem_Ico.mp hm).1; omega)
          (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2) hg_meas hg_bdd]
        have hreindex : (∑ m ∈ Finset.Ico (n + 1) (N + 1), measureSemigrpPair P n μ (fun x ↦ g x *
              semigrpOp P (m - n) (fun y ↦ g y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x)) =
            ∑ r ∈ Finset.Ico 1 (L + 1), measureSemigrpPair P n μ (fun x ↦ g x *
              semigrpOp P r (fun y ↦ g y * semigrpOp P (L - r) (fun _ ↦ (1 : ℝ)) y) x) := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
            show N + 1 - (n + 1) = L + 1 - 1 by dsimp [L]; omega]
          exact Finset.sum_congr rfl fun j _ ↦ by
            congr 1; ext x; congr 1
            rw [show n + 1 + j - n = 1 + j by omega,
              show N - (n + 1 + j) = L - (1 + j) by dsimp [L]; omega]
        rw [hreindex]
        have hInt_r : ∀ r ∈ Finset.Ico 1 (L + 1),
            Integrable (fun x ↦ g x * semigrpOp P r (fun y ↦ g y *
              semigrpOp P (L - r) (fun _ ↦ (1 : ℝ)) y) x) (measureAct P n μ) := fun r _ ↦ by
          have : IsFiniteMeasure (measureAct P n μ) :=
            hQ.periodic.subMarkov.isFiniteMeasure_measureAct n μ
          refine Integrable.of_bound (hg_meas.mul (measurable_semigrpOp P r
            (hg_meas.mul (measurable_semigrpOp P (L - r) measurable_const)))).aestronglyMeasurable
            1 (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul (hg_bdd x) (abs_semigrpOp_mul_semigrpOp_one_le_one
                hQ.periodic.subMarkov r (L - r) hg_meas hg_bdd x) (abs_nonneg _) zero_le_one).trans
                (by norm_num))
        rw [Finset.sum_congr rfl fun r hr ↦ measureSemigrpPair_eq_integral_measureAct n μ
            (hInt_r r hr), ← (integrable_and_integral_finset_sum_qe _ hInt_r).2,
            measureSemigrpPair_eq_integral_measureAct n μ
              ((integrable_and_integral_finset_sum_qe _ hInt_r).1.congr
                (Eventually.of_forall fun x ↦ (Finset.mul_sum _ _ _).symm))]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ (Finset.mul_sum _ _ _).symm)
      let H : E → ℝ := fun x ↦ g x * ∑ r ∈ Finset.Ico 1 (L + 1),
        semigrpOp P r (fun y ↦ g y * semigrpOp P (L - r) (fun _ ↦ (1 : ℝ)) y) x
      have hH_meas : Measurable H := hg_meas.mul (Finset.measurable_sum _ fun r _ ↦
        measurable_semigrpOp P r (hg_meas.mul (measurable_semigrpOp P (L - r) measurable_const)))
      have hH_bdd : ∀ x, |H x| ≤ (L : ℝ) := fun x ↦ by
        dsimp [H]; rw [abs_mul]
        have hsum_le : |∑ r ∈ Finset.Ico 1 (L + 1),
            semigrpOp P r (fun y ↦ g y * semigrpOp P (L - r) (fun _ ↦ (1 : ℝ)) y) x| ≤ (L : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
            abs_semigrpOp_mul_semigrpOp_one_le_one hQ.periodic.subMarkov r (L - r) hg_meas
              hg_bdd x).trans_eq (by simp))
        exact (mul_le_mul (hg_bdd x) hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hsemH_int : ∀ i : Fin t, Integrable (semigrpOp P n H) (μ.restrict (A i)) := fun i ↦
        Integrable.of_bound (measurable_semigrpOp P n hH_meas).aestronglyMeasurable (L : ℝ)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)] using
              abs_semigrpOp_le_of_bdd hQ.periodic.subMarkov n hH_meas hH_bdd x)
      rw [hsum_sem, measureSemigrpPair_def, hQ.periodic.integral_eq_sum_restrict μ hsemH_int,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [measureSemigrpPair_def, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae ((hsemH_int i).const_mul _) ((hIntV i).const_mul _) ?_
      filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i)] with x hx
      let r : Fin t := cyclicIndex hQ.periodic (i.1 + n)
      have hcompl : ((P ^ n) x) (A r)ᶜ = 0 := hQ.periodic.pow_apply_compl_cyclicIndex n i hx
      have hpow_sp : (θ₀ ^ N)⁻¹ = (θ₀ ^ n)⁻¹ * (θ₀ ^ L)⁻¹ := by
        rw [← mul_inv, ← pow_add, show n + L = N by dsimp [L, n_cut] at *; omega]
      have hae_y : ∀ᵐ y ∂(P ^ n) x,
          (θ₀ ^ L)⁻¹ * |H y| ≤
            cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - r.1) V y +
              (θ₀ ^ L)⁻¹ * semigrpOp P L (fun _ ↦ (1 : ℝ)) y := by
        filter_upwards [ae_iff.mpr hcompl] with y hy
        have hpt := pointwise_qed_numerator_bound hQ r hy hL3 hg_meas hg_bdd
        rw [hg_mean, mul_zero, sub_zero] at hpt
        have hsum_split : (∑ r_idx ∈ Finset.Ico 1 (L + 1),
              semigrpOp P r_idx (fun z ↦ g z * semigrpOp P (L - r_idx) (fun _ ↦ (1 : ℝ)) z) y) =
            (∑ r_idx ∈ Finset.range (L + 1),
              semigrpOp P r_idx (fun z ↦ g z * semigrpOp P (L - r_idx) (fun _ ↦ (1 : ℝ)) z) y) -
              g y * semigrpOp P L (fun _ ↦ (1 : ℝ)) y := by
          have hm0 : Measurable (fun z ↦ g z * semigrpOp P (L - 0) (fun _ ↦ (1 : ℝ)) z) :=
            hg_meas.mul (measurable_semigrpOp P _ measurable_const)
          have h0 : semigrpOp P 0 (fun z ↦ g z * semigrpOp P (L - 0) (fun _ ↦ (1 : ℝ)) z) y =
              g y * semigrpOp P L (fun _ ↦ (1 : ℝ)) y := by rw [semigrpOp_zero P hm0, Nat.sub_zero]
          have hsp := Finset.sum_range_add_sum_Ico (fun r_idx ↦ semigrpOp P r_idx
            (fun z ↦ g z * semigrpOp P (L - r_idx) (fun _ ↦ (1 : ℝ)) z) y)
            (Nat.succ_le_succ (Nat.zero_le L))
          rw [Finset.sum_range_one, h0] at hsp; linarith
        have htri : (θ₀ ^ L)⁻¹ * |∑ r_idx ∈ Finset.Ico 1 (L + 1),
            semigrpOp P r_idx (fun z ↦ g z * semigrpOp P (L - r_idx) (fun _ ↦ (1 : ℝ)) z) y| ≤
            cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - r.1) V y +
              (θ₀ ^ L)⁻¹ * semigrpOp P L (fun _ ↦ (1 : ℝ)) y := by
          rw [hsum_split]
          conv_lhs => rw [← abs_of_pos (inv_pos.mpr (pow_pos hQ.theta0_pos L)), ← abs_mul, mul_sub]
          have h1 := abs_sub ((θ₀ ^ L)⁻¹ * ∑ r_idx ∈ Finset.range (L + 1),
            semigrpOp P r_idx (fun z ↦ g z * semigrpOp P (L - r_idx) (fun _ ↦ (1 : ℝ)) z) y)
            ((θ₀ ^ L)⁻¹ * (g y * semigrpOp P L (fun _ ↦ (1 : ℝ)) y))
          have h2 : |(θ₀ ^ L)⁻¹ * (g y * semigrpOp P L (fun _ ↦ (1 : ℝ)) y)| ≤
              (θ₀ ^ L)⁻¹ * semigrpOp P L (fun _ ↦ (1 : ℝ)) y := by
            have hnn := semigrpOp_nonneg (P := P) L (fun _ ↦ zero_le_one) y
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ.theta0_pos L)),
              abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hnn (hg_bdd y))
              (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le L))
          linarith
        dsimp [H]; rw [abs_mul, ← mul_assoc, mul_comm (θ₀ ^ L)⁻¹ |g y|, mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le L))
          (abs_nonneg _)) (hg_bdd y)).trans htri
      have hP1_bound := inv_pow_mul_semigrpOp_const_one_le hQ (L := N) i hx
        ((Nat.le_div_iff_mul_le ht).mpr (by omega))
      have hInt_L1 : Integrable (semigrpOp P L (fun _ ↦ (1 : ℝ))) ((P ^ n) x) :=
        integrable_semigrpOp_of_add n L (hQ.periodic.subMarkov.integrable_of_bdd (n + L) x
          measurable_const (M := 1) (fun _ ↦ by simp))
      have hInt_Vr : Integrable (semigrpOp P (t - r.1) V) ((P ^ n) x) :=
        integrable_semigrpOp_of_add n (t - r.1) (hQ.integrable_V_pow _ x)
      calc (θ₀ ^ N)⁻¹ * semigrpOp P n H x ≤ (θ₀ ^ n)⁻¹ * semigrpOp P n (fun y ↦
              cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - r.1) V y +
                (θ₀ ^ L)⁻¹ * semigrpOp P L (fun _ ↦ (1 : ℝ)) y) x := by
            have hstep1 : (θ₀ ^ N)⁻¹ * semigrpOp P n H x ≤
                (θ₀ ^ n)⁻¹ * semigrpOp P n (fun y ↦ (θ₀ ^ L)⁻¹ * |H y|) x := by
              rw [semigrpOp_const_mul, ← mul_assoc, ← hpow_sp]
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_semigrpOp_le P n H x))
                (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le N))
            refine hstep1.trans (mul_le_mul_of_nonneg_left ?_
              (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le n)))
            rw [semigrpOp_def, semigrpOp_def]
            exact integral_mono_ae
              ((hQ.periodic.subMarkov.integrable_of_bdd n x hH_meas hH_bdd).norm.const_mul _)
              ((hInt_Vr.const_mul _).add (hInt_L1.const_mul _)) hae_y
        _ = cPointwiseQED t V ν θ₀ C_Q α etaRatioBound *
              ((θ₀ ^ n)⁻¹ * semigrpOp P n (semigrpOp P (t - r.1) V) x) +
              (θ₀ ^ N)⁻¹ * semigrpOp P N (fun _ ↦ (1 : ℝ)) x := by
            rw [semigrpOp_add (hInt_Vr.const_mul _) (hInt_L1.const_mul _), semigrpOp_const_mul,
              semigrpOp_const_mul, ← semigrpOp_add_steps n L
                (hQ.periodic.subMarkov.integrable_of_bdd (n + L) x measurable_const (M := 1)
                  (fun _ ↦ by simp)), show n + L = N by dsimp [L, n_cut] at *; omega,
              mul_add, hpow_sp]; ring
        _ ≤ K_off * semigrpOp P (t - i.1) V x := (add_le_add (mul_le_mul_of_nonneg_left
            (inv_pow_mul_semigrpOp_V_le hQ n i hx) (cPointwiseQED_nonneg hQ)) hP1_bound).trans_eq
            (by dsimp [K_off, C_V]; ring)
    have hoff_main_sum : (∑ n ∈ Finset.range n_cut, ∑ m ∈ Finset.Ico (n + 1) (N + 1),
          ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) / Pμ.real (T N) ≤
        ((N + 1 : ℕ) : ℝ) * (2 * K_off * S_V / (θ₀ ^ (2 * t) * S_η)) := by
      have hnum : (θ₀ ^ N)⁻¹ * ∑ n ∈ Finset.range n_cut, ∑ m ∈ Finset.Ico (n + 1) (N + 1),
            ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ ≤
          ((N + 1 : ℕ) : ℝ) * (K_off * S_V) := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum hoff_main).trans ((by simp : _ = (n_cut : ℝ) * _).trans_le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcut_le) (mul_nonneg hK_nn hS_V_nn)))
      rw [← mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero N hQ.theta0_pos.ne'))]
      exact ((div_le_div_of_nonneg_right hnum (mul_pos (inv_pos.mpr (pow_pos hQ.theta0_pos N))
        hPμ_pos).le).trans (div_le_div_of_nonneg_left
          (mul_nonneg hN1_pos.le (mul_nonneg hK_nn hS_V_nn))
          (by have := hQ.theta0_pos; positivity) hden)).trans_eq (by ring)
    rw [hexp, ← Finset.sum_range_add_sum_Ico (fun n ↦ ∑ m ∈ Finset.Ico (n + 1) (N + 1),
      ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) hcut_le,
      mul_div_assoc, sq, mul_assoc]
    have hdiv_all : ((∑ m ∈ Finset.range (N + 1), ∫ ω in T N, (Option.elim (ω m) 0 g) ^ 2 ∂Pμ) +
          2 * ((∑ n ∈ Finset.range n_cut, ∑ m ∈ Finset.Ico (n + 1) (N + 1),
              ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ) +
            (∑ n ∈ Finset.Ico n_cut (N + 1), ∑ m ∈ Finset.Ico (n + 1) (N + 1),
              ∫ ω in T N, Option.elim (ω n) 0 g * Option.elim (ω m) 0 g ∂Pμ))) / Pμ.real (T N) ≤
        ((N + 1 : ℕ) : ℝ) * C_tot := by
      rw [add_div, mul_add, add_div, mul_div_assoc, mul_div_assoc]
      have h1 := (div_le_iff₀ hPμ_pos).mpr hdiag
      have h3 := (div_le_iff₀ hPμ_pos).mpr hoff_tail
      rw [show ((N + 1 : ℕ) : ℝ) * C_tot = ((N + 1 : ℕ) : ℝ) +
          2 * (((N + 1 : ℕ) : ℝ) * (2 * K_off * S_V / (θ₀ ^ (2 * t) * S_η))) +
          2 * ((3 * (t : ℝ)) * ((N + 1 : ℕ) : ℝ)) by dsimp [C_tot]; ring]; linarith
    have hcancel : ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * C_tot)) =
        C_tot * ((N + 1 : ℕ) : ℝ)⁻¹ := by
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hN1_pos.ne'
      calc ((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * C_tot)) =
            ((N + 1 : ℕ) : ℝ)⁻¹ * ((((N + 1 : ℕ) : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)) * C_tot) := by ring
        _ = C_tot * ((N + 1 : ℕ) : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hne, one_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_all
      (inv_nonneg.mpr hN1_pos.le)) (inv_nonneg.mpr hN1_pos.le)).trans_eq hcancel
  have h0 : Tendsto (fun N : ℕ ↦ C_tot * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))).const_mul C_tot
  exact squeeze_zero' (hmain.mono fun _ h ↦ h.1) (hmain.mono fun _ h ↦ h.2) h0

/-- **Conditional `L²` convergence (`\eqref{eq:QED-periodic-squared}`,
`note_periodic_2022_10_21.tex` lines 919–1004)**:
Under `HasAperiodicQEstimate`, for every bounded measurable `f : E → ℝ` and every probability
measure `μ` satisfying the standing integrability and positivity conditions,
`\mathbb{E}_\mu[(\frac{1}{N+1} \sum_{m=0}^N f(X_m) - \nu_{\text{QE}}(f))^2 \mid N < \tau_\partial]
  \to 0` as `N \to \infty`. -/
theorem tendsto_condEmpiricalSqDiff_zero
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ_pos : ∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i)))
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) :
    Tendsto (fun N : ℕ ↦
      condEmpiricalSqDiff P t θ₀ ν μ η hQ.periodic.subMarkov f N) atTop (𝓝 0) := by
  rcases hf_bdd with ⟨M, hM⟩
  let L : ℝ := quasiErgodicPair P t θ₀ ν η f
  let B : ℝ := |M| + |L| + 1
  have hB_pos : 0 < B := by positivity
  let g : E → ℝ := fun x ↦ B⁻¹ * (f x - L)
  have hg_meas : Measurable g := measurable_const.mul (hf_meas.sub measurable_const)
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
    dsimp [g]; rw [abs_mul, abs_inv, abs_of_pos hB_pos, inv_mul_le_iff₀ hB_pos, mul_one]
    have h1 := (abs_sub (f x) L).trans (add_le_add ((hM x).trans (le_abs_self M)) le_rfl)
    dsimp [B]; linarith
  have hg_mean : quasiErgodicPair P t θ₀ ν η g = 0 := by
    have : IsProbabilityMeasure (quasiErgodicMeasure P t θ₀ ν η) :=
      isProbabilityMeasure_quasiErgodicMeasure hQ
    rw [← integral_quasiErgodicMeasure hQ hg_meas hg_bdd]
    have hInt_f : Integrable f (quasiErgodicMeasure P t θ₀ ν η) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M (Eventually.of_forall hM)
    dsimp [g]; rw [integral_const_mul, integral_sub hInt_f (integrable_const L),
      integral_quasiErgodicMeasure hQ hf_meas hM, integral_const, probReal_univ, one_smul]
    dsimp [L]; ring
  have hconv := condEmpiricalSqDiff_zero_mean_tendsto hQ hg_meas hg_bdd hg_mean hμ_pos hIntV
  have hscale : (fun N : ℕ ↦ condEmpiricalSqDiff P t θ₀ ν μ η hQ.periodic.subMarkov f N) =
      fun N : ℕ ↦ B ^ 2 * ((∫ ω in {ω : PathSpace E | (N : ℕ∞) < tauPartial ω},
          (empiricalAvg g N ω) ^ 2 ∂(probMeasure P hQ.periodic.subMarkov μ)) /
        (probMeasure P hQ.periodic.subMarkov μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}) :=
    funext fun N ↦ by
      rw [condEmpiricalSqDiff_def, ← mul_div_assoc, ← integral_const_mul]; congr 1
      refine setIntegral_congr_fun (measurableSet_lt_tauPartial N) fun ω hω ↦ ?_
      have havg_eq : empiricalAvg g N ω = B⁻¹ * (empiricalAvg f N ω - L) := by
        rw [empiricalAvg_def, empiricalAvg_def]
        have hterm : ∀ m ∈ Finset.range (N + 1),
            Option.elim (ω m) 0 g = B⁻¹ * (Option.elim (ω m) 0 f - L) := fun m hm ↦ by
          rcases hωm : ω m with _ | x
          · exact (((lt_tauPartial_iff ω N).mp hω m
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))) hωm).elim
          · simp [g]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)]
      rw [havg_eq, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hB_pos.ne'),
        one_mul]
  rw [hscale]; simpa using hconv.const_mul (B ^ 2)

/-- **Corollary 6.2 (`\label{cor:QED-periodic}`, `\eqref{eq:1}`,
`note_periodic_2022_10_21.tex` lines 836–846 & 916–1005)**:
Under `HasAperiodicQEstimate`, for every bounded measurable `f : E → ℝ`, every probability measure
`μ` with `∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))` and
`∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))`, and every `ε > 0`,
`\mathbb{P}_\mu(|\frac{1}{N+1} \sum_{m=0}^N f(X_m) - \nu_{\text{QE}}(f)| > \varepsilon
  \mid N < \tau_\partial) \to 0` as `N \to \infty`. -/
theorem cor_QED_periodic
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ_pos : ∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i)))
    (hIntV : ∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦
      (probMeasure P hQ.periodic.subMarkov μ).real
        ({ω : PathSpace E | ε < |empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f|} ∩
          {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}) /
      (probMeasure P hQ.periodic.subMarkov μ).real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω})
      atTop (𝓝 0) := by
  have : IsMarkovKernel (extKernel P) := hQ.periodic.subMarkov.isMarkovKernel_extKernel
  have : IsFiniteMeasure (probMeasure P hQ.periodic.subMarkov μ) := by
    rw [probMeasure_def]; infer_instance
  let Pμ := probMeasure P hQ.periodic.subMarkov μ
  rcases hf_bdd with ⟨M, hM⟩
  have hsq_lim := tendsto_condEmpiricalSqDiff_zero hQ hf_meas ⟨M, hM⟩ hμ_pos hIntV
  have hbound : ∀ N : ℕ,
      0 ≤ Pμ.real ({ω : PathSpace E | ε < |empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f|} ∩
          {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}) /
        Pμ.real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω} ∧
      Pμ.real ({ω : PathSpace E | ε < |empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f|} ∩
          {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}) /
        Pμ.real {ω : PathSpace E | (N : ℕ∞) < tauPartial ω} ≤
        (ε ^ 2)⁻¹ * condEmpiricalSqDiff P t θ₀ ν μ η hQ.periodic.subMarkov f N := fun N ↦ by
    let T_N : Set (PathSpace E) := {ω : PathSpace E | (N : ℕ∞) < tauPartial ω}
    let B_N : Set (PathSpace E) :=
      {ω : PathSpace E | ε < |empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f|}
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    rw [condEmpiricalSqDiff_def, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    have havg_m : Measurable (empiricalAvg f N) := by
      rw [funext (empiricalAvg_def f N)]
      exact measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        (measurable_optionElim_zero hf_meas).comp
          (measurable_pi_apply (X := fun _ : ℕ ↦ Option E) m))
    have hBN_m : MeasurableSet B_N := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (havg_m.sub measurable_const))
    have hInt_sq : Integrable (fun ω ↦ (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2)
        (Pμ.restrict T_N) := by
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      refine Integrable.of_bound ((havg_m.sub measurable_const).pow_const 2).aestronglyMeasurable
        ((|M| + |quasiErgodicPair P t θ₀ ν η f|) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have havg_le : |empiricalAvg f N ω| ≤ |M| := by
        rw [empiricalAvg_def, abs_mul, abs_inv, abs_of_pos hN1_pos, inv_mul_le_iff₀ hN1_pos]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ ↦
          abs_optionElim_le hM (ω m)).trans (by simp))
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add havg_le le_rfl)) 2
    have hmarkov : ε ^ 2 * Pμ.real (B_N ∩ T_N) ≤
        ∫ ω in T_N, (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2 ∂Pμ := by
      calc ε ^ 2 * Pμ.real (B_N ∩ T_N) = ∫ _ω in B_N ∩ T_N, ε ^ 2 ∂Pμ := by simp [mul_comm]
        _ ≤ ∫ ω in B_N ∩ T_N, (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2 ∂Pμ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (IntegrableOn.mono_set hInt_sq Set.inter_subset_right)
              (hBN_m.inter (measurableSet_lt_tauPartial N)) fun ω hω ↦ by
                rw [← sq_abs (empiricalAvg f N ω - _)]; exact pow_le_pow_left₀ hε.le hω.1.le 2
        _ ≤ ∫ ω in T_N, (empiricalAvg f N ω - quasiErgodicPair P t θ₀ ν η f) ^ 2 ∂Pμ :=
            setIntegral_mono_set hInt_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
              Set.inter_subset_right.eventuallySubset
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr hmarkov
  exact squeeze_zero (fun N ↦ (hbound N).1) (fun N ↦ (hbound N).2)
    (by simpa using hsq_lim.const_mul (ε ^ 2)⁻¹)


end Papers.arxiv_2211_02706
