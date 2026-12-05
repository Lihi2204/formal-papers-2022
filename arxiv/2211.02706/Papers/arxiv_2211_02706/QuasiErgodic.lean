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


public import Papers.arxiv_2211_02706.QuasiErgodicBasic

/-!
# Quasi-Ergodic Behavior of Periodic Absorbed Markov Chains: Theorem 6.1

This module formalizes Theorem 6.1 (`\label{thm:QED-periodic}`, `\eqref{eq:QED-periodic}`,
`note_periodic_2022_10_21.tex` lines 808–822 & 848–914) of Nicolas Champagnat and Denis
Villemonais, *Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`).
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]
variable {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
  {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}

/-- Explicit constant `cPointwiseQED` in the pointwise Section 6 numerator bound. -/
noncomputable def cPointwiseQED (t : ℕ) (V : E → ℝ) (ν : Measure E)
    (θ₀ C_Q α etaRatioBound : ℝ) : ℝ :=
  (3 * (t : ℝ)) * ((θ₀ ^ (2 * t))⁻¹ * etaRatioBound + cPrimeQ t V ν θ₀ C_Q α etaRatioBound) +
  (t : ℝ) * (1 - α)⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound *
    ((θ₀ ^ t)⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q)) +
  (t : ℝ) * (1 - α)⁻¹ * (θ₀ ^ (4 * t))⁻¹ * etaRatioBound *
    cPrimeQ t V ν θ₀ C_Q α etaRatioBound +
  (3 * (t : ℝ)) * (θ₀ ^ (3 * t))⁻¹ * etaRatioBound

/-- Nonnegativity of `cPointwiseQED`. -/
theorem cPointwiseQED_nonneg
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    0 ≤ cPointwiseQED t V ν θ₀ C_Q α etaRatioBound := by
  unfold cPointwiseQED
  have h1 : 0 ≤ 1 - α := (sub_pos.mpr hQ.alpha_lt_one).le
  have hV : 0 ≤ ∫ y, V y ∂ν := integral_nonneg hQ.V_nonneg
  have hθ := hQ.theta0_pos; have hCQ := hQ.C_Q_nonneg
  have hB := hQ.etaRatioBound_nonneg; have hcP := hQ.cPrimeQ_nonneg; positivity

/-- Pointwise `O(P_{t-i} V)` numerator bound for empirical sums before absorption. -/
theorem pointwise_qed_numerator_bound
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (i : Fin t) {x : E}
    (hx : x ∈ A i) {L : ℕ} (hL3 : 3 ≤ L / t) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ y, |f y| ≤ 1) :
    |(θ₀ ^ L)⁻¹ *
        (∑ m ∈ Finset.range (L + 1),
          semigrpOp P m (fun y ↦ f y * semigrpOp P (L - m) (fun _ ↦ (1 : ℝ)) y) x) -
      ((L + 1 : ℕ) : ℝ) *
        (etaStep P θ₀ η (t - i.1) x *
          ((θ₀ ^ (L % t + i.1))⁻¹ * measureSemigrpPair P (L % t + i.1) ν (fun _ ↦ (1 : ℝ)))) *
        quasiErgodicPair P t θ₀ ν η f| ≤
      cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - i.1) V x := by
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  have ht : 0 < t := hQ.periodic.period_pos
  let n : ℕ := L / t; let k : Fin t := ⟨L % t, Nat.mod_lt L ht⟩
  have hL_eq : n * t + k.1 = L := by dsimp [n, k]; rw [Nat.mul_comm, Nat.div_add_mod]
  let a : ℕ → ℝ := fun m ↦
    (θ₀ ^ L)⁻¹ * semigrpOp P m (fun y ↦ f y * semigrpOp P (L - m) (fun _ ↦ (1 : ℝ)) y) x
  let w_k : ℝ := (θ₀ ^ (k.1 + i.1))⁻¹ * measureSemigrpPair P (k.1 + i.1) ν (fun _ ↦ (1 : ℝ))
  have hki_le : k.1 + i.1 ≤ 2 * t := by have := k.2; have := i.2; omega
  have hwk_nn : 0 ≤ w_k := ((pow_pos hQ.theta0_pos (2 * t)).trans_le
    (pow_two_mul_le_inv_pow_mul_measureSemigrpPair_nu hQ hki_le).1).le
  have hwk_le : w_k ≤ (θ₀ ^ (2 * t))⁻¹ :=
    (pow_two_mul_le_inv_pow_mul_measureSemigrpPair_nu hQ hki_le).2
  let C_D : ℝ := (θ₀ ^ (2 * t))⁻¹ * etaRatioBound + cPrimeQ t V ν θ₀ C_Q α etaRatioBound
  have hV_nn : 0 ≤ semigrpOp P (t - i.1) V x := semigrpOp_nonneg _ hQ.V_nonneg x
  have ha_le : ∀ m ≤ L, |a m| ≤ C_D * semigrpOp P (t - i.1) V x := fun m hmL ↦ by
    dsimp [a]; rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ.theta0_pos L))]
    have hpt : ∀ y, |f y * semigrpOp P (L - m) (fun _ ↦ (1 : ℝ)) y| ≤
        semigrpOp P (L - m) (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      have h1 := semigrpOp_nonneg (P := P) (L - m) (fun _ ↦ zero_le_one) y
      rw [abs_mul, abs_of_nonneg h1]; exact mul_le_of_le_one_left h1 (hf_bdd y)
    have hInt_L : Integrable (fun _ : E ↦ (1 : ℝ)) ((P ^ (m + (L - m))) x) :=
      hQ.periodic.subMarkov.integrable_of_bdd _ x measurable_const (M := 1) (fun _ ↦ by simp)
    have hInt_Lm := integrable_semigrpOp_of_add m (L - m) hInt_L
    have hInt_p := hInt_Lm.mono'
      (hf_meas.mul (measurable_semigrpOp P (L - m) measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hpt y)
    have hsem := (abs_semigrpOp_le P m _ x).trans ((semigrpOp_mono hInt_p.norm hInt_Lm hpt).trans_eq
      (by rw [← semigrpOp_add_steps m (L - m) hInt_L, Nat.add_sub_of_le hmL]))
    exact (mul_le_mul_of_nonneg_left hsem (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le L))).trans
      (inv_pow_mul_semigrpOp_const_one_le hQ i hx (by omega))
  have hle_t_n1 : t ≤ (n - 1) * t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ n - 1 by omega)
  have hle_n1_L : (n - 1) * t ≤ L + 1 :=
    (Nat.mul_le_mul_right t (Nat.sub_le n 1)).trans (by omega)
  have hsplit : (θ₀ ^ L)⁻¹ * (∑ m ∈ Finset.range (L + 1),
        semigrpOp P m (fun y ↦ f y * semigrpOp P (L - m) (fun _ ↦ (1 : ℝ)) y) x) =
      (∑ m ∈ Finset.range t, a m) + (∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, a (q * t + j.1)) +
        (∑ m ∈ Finset.Ico ((n - 1) * t) (L + 1), a m) := by
    rw [Finset.mul_sum]; change (∑ m ∈ Finset.range (L + 1), a m) = _
    rw [← Finset.sum_range_add_sum_Ico a hle_n1_L, ← Finset.sum_range_add_sum_Ico a hle_t_n1]
    congr 2; rw [show n - 1 = (n - 2) + 1 by omega]; exact sum_Ico_mul_period_eq a (n - 2)
  have h_bdy1 : |∑ m ∈ Finset.range t, a m| ≤ (t : ℝ) * C_D * semigrpOp P (t - i.1) V x :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm ↦ ha_le m
      ((Finset.mem_range.mp hm).le.trans (hle_t_n1.trans ((Nat.mul_le_mul_right t
        (Nat.sub_le n 1)).trans (by omega))))).trans (by simp [mul_assoc]))
  have h_bdy2 : |∑ m ∈ Finset.Ico ((n - 1) * t) (L + 1), a m| ≤
      (2 * (t : ℝ)) * C_D * semigrpOp P (t - i.1) V x := by
    have hnt : n * t = (n - 1) * t + t := by
      calc n * t = ((n - 1) + 1) * t := congrArg (· * t) (by omega)
        _ = (n - 1) * t + t := by rw [Nat.add_mul, Nat.one_mul]
    have hcard : (((L + 1) - (n - 1) * t : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
      exact_mod_cast (show (L + 1) - (n - 1) * t ≤ 2 * t by have := k.2; omega)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm ↦
      ha_le m (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2)).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc (2 * (t : ℝ))]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (add_nonneg (mul_nonneg
      (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)) hQ.etaRatioBound_nonneg)
      hQ.cPrimeQ_nonneg) hV_nn)
  let b : ℕ → Fin t → ℝ := fun q j ↦
    (θ₀ ^ (q * t + j.1))⁻¹ *
      semigrpOp P (q * t + j.1) (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) x * w_k
  let c : Fin t → ℝ := fun j ↦
    etaStep P θ₀ η (t - i.1) x * ((θ₀ ^ (i.1 + j.1))⁻¹ *
      measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)) * w_k
  let C_V : ℝ := (θ₀ ^ t)⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q)
  have hab_diff : ∀ q ∈ Finset.Ico 1 (n - 1), ∀ j : Fin t,
      |a (q * t + j.1) - b q j| ≤
        cPrimeQ t V ν θ₀ C_Q α etaRatioBound * C_V * α ^ (n - 2 - q) *
          semigrpOp P (t - i.1) V x := fun q hq j ↦ by
    rcases Finset.mem_Ico.mp hq with ⟨hq1, hqn1⟩
    let m : ℕ := q * t + j.1; let d : ℕ := L - m
    have hm_lt : m < (q + 1) * t := by
      have : (q + 1) * t = q * t + t := by rw [Nat.add_mul, Nat.one_mul]
      have := j.2; dsimp [m]; omega
    have hq1_le : (q + 1) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
    have hd_ge : (n - 1 - q) * t ≤ d := by
      have h1 : (q + 1) * t + (n - 1 - q) * t = n * t := by
        rw [← Nat.add_mul, show q + 1 + (n - 1 - q) = n by omega]
      dsimp [d]; omega
    let n' : ℕ := d / t; let j' : Fin t := ⟨d % t, Nat.mod_lt d ht⟩
    have hd_eq : n' * t + j'.1 = d := by dsimp [n', j']; rw [Nat.mul_comm, Nat.div_add_mod]
    have hn'_ge : n - 1 - q ≤ n' := (Nat.le_div_iff_mul_le ht).mpr hd_ge
    let r : Fin t := cyclicIndex hQ.periodic (i.1 + j.1)
    have hr_cyc : cyclicIndex hQ.periodic (i.1 + m) = r := by
      dsimp [m, r]; rw [← Nat.add_assoc, Nat.add_right_comm i.1 (q * t) j.1,
        cyclicIndex_add_mul_period]
    have hcompl_m : ((P ^ m) x) (A r)ᶜ = 0 :=
      hr_cyc ▸ hQ.periodic.pow_apply_compl_cyclicIndex m i hx
    have hpow_sp : (θ₀ ^ L)⁻¹ = (θ₀ ^ m)⁻¹ * (θ₀ ^ d)⁻¹ := by
      rw [← mul_inv, ← pow_add, show m + d = L by dsimp [d]; omega]
    have hInt_d1 : Integrable (semigrpOp P d (fun _ ↦ (1 : ℝ))) ((P ^ m) x) :=
      integrable_semigrpOp_of_add m d (hQ.periodic.subMarkov.integrable_of_bdd (m + d) x
        measurable_const (M := 1) (fun _ ↦ by simp))
    have hm1 : Measurable (fun y ↦ f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y)) :=
      hf_meas.mul (measurable_const.mul (measurable_semigrpOp P d measurable_const))
    have hInt_fd1 : Integrable
        (fun y ↦ f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y)) ((P ^ m) x) :=
      (hInt_d1.const_mul (θ₀ ^ d)⁻¹).mono' hm1.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        have hnn := mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le d))
          (semigrpOp_nonneg (P := P) d (fun _ ↦ zero_le_one) y)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_left hnn (hf_bdd y))
    have hInt_feta : Integrable (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y)
        ((P ^ m) x) := by
      have hm2 : Measurable (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) := by
        rw [funext (etaStep_def P θ₀ η _)]
        exact hf_meas.mul (measurable_const.mul (measurable_semigrpOp P _ hQ.measurable_eta))
      have hInt_eta := integrable_semigrpOp_of_add m (2 * t - i.1 - j.1)
        (hQ.integrable_eta_pow _ x)
      exact (hInt_eta.const_mul _).mono' hm2.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        have hnn := etaStep_nonneg hQ (2 * t - i.1 - j.1) y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        simpa [etaStep_def] using mul_le_of_le_one_left hnn (hf_bdd y))
    have hlin : a m - b q j = (θ₀ ^ m)⁻¹ * semigrpOp P m
        (fun y ↦ f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y -
          etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k)) x := by
      have hwk_mul : semigrpOp P m (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) x * w_k =
          semigrpOp P m (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k) x := by
        rw [semigrpOp_def, semigrpOp_def, integral_mul_const]
      change (θ₀ ^ L)⁻¹ * semigrpOp P m (fun y ↦ f y * semigrpOp P d (fun _ ↦ (1 : ℝ)) y) x -
        (θ₀ ^ m)⁻¹ * semigrpOp P m (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) x * w_k = _
      rw [hpow_sp, mul_assoc (θ₀ ^ m)⁻¹, ← semigrpOp_const_mul P m (θ₀ ^ d)⁻¹,
        mul_assoc (θ₀ ^ m)⁻¹, hwk_mul, ← mul_sub,
        ← semigrpOp_sub (by simpa [mul_left_comm] using hInt_fd1) (hInt_feta.mul_const w_k)]
      congr 2; ext y; ring
    have hae : ∀ᵐ y ∂(P ^ m) x,
        |f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y -
          etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k)| ≤
          cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 2 - q) * semigrpOp P (t - r.1) V y := by
      filter_upwards [ae_iff.mpr hcompl_m] with y hy
      have hthm := thm_eta_periodic_sharp hQ hQ.memBV_const_one (by omega : 1 ≤ n') j' r hy
      rw [hd_eq] at hthm
      have h_eta_y : etaStep P θ₀ η (2 * t - i.1 - j.1) y =
          (θ₀ ^ (t - r.1))⁻¹ * semigrpOp P (t - r.1) η y := by
        have hr_val := val_cyclicIndex hQ.periodic (i.1 + j.1); have := i.2; have := j.2
        by_cases hij : i.1 + j.1 < t
        · have hr_eq : r.1 = i.1 + j.1 := by rw [hr_val, Nat.mod_eq_of_lt hij]
          rw [etaStep_def, show 2 * t - i.1 - j.1 = (t - r.1) + t by omega,
            semigrpOp_add_steps (t - r.1) t (hQ.integrable_eta_pow ((t - r.1) + t) y),
            show semigrpOp P t η = fun z ↦ θ₀ ^ t * η z from
              funext fun z ↦ by rw [← qStepOp_one, hQ.qStepOp_one_eta z],
            semigrpOp_const_mul, pow_add, mul_inv, ← mul_assoc, mul_assoc (θ₀ ^ (t - r.1))⁻¹,
            inv_mul_cancel₀ (pow_ne_zero t hQ.theta0_pos.ne'), mul_one]
        · have hr_eq : r.1 = i.1 + j.1 - t := by
            rw [hr_val, Nat.mod_eq_sub_mod (not_lt.mp hij), Nat.mod_eq_of_lt (by omega)]
          rw [show 2 * t - i.1 - j.1 = t - r.1 by omega, etaStep_def]
      have h_mod : (r.1 + j'.1) % t = (k.1 + i.1) % t := by
        dsimp [r, j', k]; rw [val_cyclicIndex, Nat.mod_add_mod, Nat.add_mod_mod]
        have hms := congrArg (· % t) (show i.1 + j.1 + d + q * t = L + i.1 by dsimp [d, m]; omega)
        rwa [Nat.add_mul_mod_self_right, ← Nat.mod_add_mod L t i.1] at hms
      have hwk : (θ₀ ^ (r.1 + j'.1))⁻¹ * measureSemigrpPair P (r.1 + j'.1) ν (fun _ ↦ (1 : ℝ)) =
          w_k := by
        dsimp [w_k]; rw [inv_pow_mul_measureSemigrpPair_nu_mod hQ,
          inv_pow_mul_measureSemigrpPair_nu_mod hQ (k.1 + i.1), h_mod]
      have h_lim : (θ₀ ^ (t + j'.1))⁻¹ * semigrpOp P (t - r.1) η y *
          measureSemigrpPair P (r.1 + j'.1) ν (fun _ ↦ (1 : ℝ)) =
          etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k := by
        have hp : (θ₀ ^ (t + j'.1))⁻¹ = (θ₀ ^ (t - r.1))⁻¹ * (θ₀ ^ (r.1 + j'.1))⁻¹ := by
          rw [← mul_inv, ← pow_add, show (t - r.1) + (r.1 + j'.1) = t + j'.1 by have := r.2; omega]
        rw [hp, h_eta_y, ← hwk]; ring
      rw [h_lim] at hthm; rw [abs_mul]
      exact (mul_le_mul (hf_bdd y) hthm (abs_nonneg _) zero_le_one).trans (by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hQ.alpha_pos.le hQ.alpha_lt_one.le (by omega)) hQ.cPrimeQ_nonneg)
          (semigrpOp_nonneg _ hQ.V_nonneg y))
    have hInt_diff : Integrable (fun y ↦ f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y -
        etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k)) ((P ^ m) x) :=
      (hInt_fd1.sub (hInt_feta.mul_const w_k)).congr (Eventually.of_forall fun y ↦ by
        change f y * ((θ₀ ^ d)⁻¹ * semigrpOp P d (fun _ ↦ (1 : ℝ)) y) -
          f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y * w_k = _; ring)
    rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ.theta0_pos m))]
    calc _ ≤ cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 2 - q) *
            ((θ₀ ^ m)⁻¹ * semigrpOp P m (semigrpOp P (t - r.1) V) x) := by
          rw [show cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 2 - q) *
              ((θ₀ ^ m)⁻¹ * semigrpOp P m (semigrpOp P (t - r.1) V) x) =
              (θ₀ ^ m)⁻¹ * semigrpOp P m (fun y ↦ cPrimeQ t V ν θ₀ C_Q α etaRatioBound *
                α ^ (n - 2 - q) * semigrpOp P (t - r.1) V y) x by rw [semigrpOp_const_mul]; ring]
          exact mul_le_mul_of_nonneg_left ((abs_semigrpOp_le P m _ x).trans (by
            rw [semigrpOp_def, semigrpOp_def]
            exact integral_mono_ae hInt_diff.norm ((integrable_semigrpOp_of_add m (t - r.1)
              (hQ.integrable_V_pow (m + (t - r.1)) x)).const_mul _) hae))
            (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le m))
      _ ≤ _ := by
          have hV := inv_pow_mul_semigrpOp_V_le hQ m i hx
          rw [hr_cyc] at hV
          exact (mul_le_mul_of_nonneg_left hV
            (mul_nonneg hQ.cPrimeQ_nonneg (pow_nonneg hQ.alpha_pos.le _))).trans_eq (by ring)
  have hbc_diff : ∀ q ∈ Finset.Ico 1 (n - 1), ∀ j : Fin t,
      |b q j - c j| ≤ (θ₀ ^ (4 * t))⁻¹ * etaRatioBound * cPrimeQ t V ν θ₀ C_Q α etaRatioBound *
          α ^ (q - 1) * semigrpOp P (t - i.1) V x := fun q hq j ↦ by
    rcases Finset.mem_Ico.mp hq with ⟨hq1, _⟩
    let l : ℕ := 2 * t - i.1 - j.1; let B : ℝ := (θ₀ ^ l)⁻¹ * etaRatioBound
    have hB_pos : 0 < B := mul_pos (inv_pos.mpr (pow_pos hQ.theta0_pos l)) hQ.etaRatioBound_pos
    have hthm := thm_eta_periodic_sharp hQ (memBV_mul_etaStep_scaled hQ l hf_meas hf_bdd) hq1 j i hx
    have hpull2 : measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y)) =
        B⁻¹ * measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η l y) := by
      rw [measureSemigrpPair_def, measureSemigrpPair_def, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ semigrpOp_const_mul P _ B⁻¹ _ z)
    have hmul_B : |(θ₀ ^ (q * t + j.1))⁻¹ *
          semigrpOp P (q * t + j.1) (fun y ↦ f y * etaStep P θ₀ η l y) x -
        etaStep P θ₀ η (t - i.1) x * ((θ₀ ^ (i.1 + j.1))⁻¹ *
          measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η l y))| ≤
        B * (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (q - 1) * semigrpOp P (t - i.1) V x) := by
      have hp : (θ₀ ^ (t + j.1))⁻¹ = (θ₀ ^ (t - i.1))⁻¹ * (θ₀ ^ (i.1 + j.1))⁻¹ := by
        rw [← mul_inv, ← pow_add, show (t - i.1) + (i.1 + j.1) = t + j.1 by have := i.2; omega]
      have heq : B * ((θ₀ ^ (q * t + j.1))⁻¹ *
            semigrpOp P (q * t + j.1) (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y)) x -
          (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - i.1) η x *
            measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ B⁻¹ * (f y * etaStep P θ₀ η l y))) =
          (θ₀ ^ (q * t + j.1))⁻¹ *
            semigrpOp P (q * t + j.1) (fun y ↦ f y * etaStep P θ₀ η l y) x -
          etaStep P θ₀ η (t - i.1) x * ((θ₀ ^ (i.1 + j.1))⁻¹ *
            measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η l y)) := by
        rw [semigrpOp_const_mul, hpull2, hp, etaStep_def]
        calc _ = (B * B⁻¹) * ((θ₀ ^ (q * t + j.1))⁻¹ *
              semigrpOp P (q * t + j.1) (fun y ↦ f y * etaStep P θ₀ η l y) x -
            (θ₀ ^ (t - i.1))⁻¹ * semigrpOp P (t - i.1) η x * ((θ₀ ^ (i.1 + j.1))⁻¹ *
              measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η l y))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hB_pos.ne', one_mul]
      rw [← heq, abs_mul, abs_of_pos hB_pos]; exact mul_le_mul_of_nonneg_left hthm hB_pos.le
    have hwk_B : w_k * B ≤ (θ₀ ^ (4 * t))⁻¹ * etaRatioBound := by
      have hl_le : (θ₀ ^ l)⁻¹ ≤ (θ₀ ^ (2 * t))⁻¹ := inv_anti₀ (pow_pos hQ.theta0_pos (2 * t))
        (pow_le_pow_of_le_one hQ.theta0_pos.le hQ.theta0_le_one (by dsimp [l]; omega))
      exact (mul_le_mul hwk_le (mul_le_mul_of_nonneg_right hl_le hQ.etaRatioBound_nonneg)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le l)) hQ.etaRatioBound_nonneg)
        (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _))).trans_eq (by
          rw [← mul_assoc, ← mul_inv, ← pow_add, show 2 * t + 2 * t = 4 * t by ring])
    rw [show b q j - c j = w_k * ((θ₀ ^ (q * t + j.1))⁻¹ *
        semigrpOp P (q * t + j.1) (fun y ↦ f y * etaStep P θ₀ η l y) x -
      etaStep P θ₀ η (t - i.1) x * ((θ₀ ^ (i.1 + j.1))⁻¹ *
        measureSemigrpPair P (i.1 + j.1) ν (fun y ↦ f y * etaStep P θ₀ η l y))) from by
        dsimp [b, c, l]; ring, abs_mul, abs_of_nonneg hwk_nn]
    exact (mul_le_mul_of_nonneg_left hmul_B hwk_nn).trans ((by rw [← mul_assoc] : _ = _).trans_le
      ((mul_le_mul_of_nonneg_right hwk_B (mul_nonneg (mul_nonneg hQ.cPrimeQ_nonneg
        (pow_nonneg hQ.alpha_pos.le _)) hV_nn)).trans_eq (by ring)))
  have hsum_c : (∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, c j) =
      ((n - 2 : ℕ) : ℝ) * (t : ℝ) * (etaStep P θ₀ η (t - i.1) x * w_k) *
        quasiErgodicPair P t θ₀ ν η f := by
    have hinner : (∑ j : Fin t, c j) =
        (t : ℝ) * (etaStep P θ₀ η (t - i.1) x * w_k) * quasiErgodicPair P t θ₀ ν η f := by
      have hf1 : (∑ j : Fin t, c j) = etaStep P θ₀ η (t - i.1) x * w_k *
          ∑ j : Fin t, (θ₀ ^ (i.1 + j.1))⁻¹ * measureSemigrpPair P (i.1 + j.1) ν
            (fun y ↦ f y * etaStep P θ₀ η (2 * t - i.1 - j.1) y) := by
        dsimp [c]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hf1, sum_etaStep_measureSemigrpPair_eq hQ i hf_meas hf_bdd, quasiErgodicPair_def]
      field_simp [Nat.cast_ne_zero.mpr ht.ne']
    rw [Finset.sum_const, Nat.card_Ico, show n - 1 - 1 = n - 2 by omega, nsmul_eq_mul, hinner]; ring
  have h_main : |((n - 2 : ℕ) : ℝ) * (t : ℝ) * (etaStep P θ₀ η (t - i.1) x * w_k) *
        quasiErgodicPair P t θ₀ ν η f - ((L + 1 : ℕ) : ℝ) *
        (etaStep P θ₀ η (t - i.1) x * w_k) * quasiErgodicPair P t θ₀ ν η f| ≤
      (3 * (t : ℝ)) * (θ₀ ^ (3 * t))⁻¹ * etaRatioBound * semigrpOp P (t - i.1) V x := by
    have h_coeff : |((n - 2 : ℕ) : ℝ) * (t : ℝ) - ((L + 1 : ℕ) : ℝ)| ≤ 3 * (t : ℝ) := by
      have hnt : n * t = (n - 2) * t + 2 * t := by
        calc n * t = ((n - 2) + 2) * t := congrArg (· * t) (by omega)
          _ = (n - 2) * t + 2 * t := Nat.add_mul _ _ _
      have hL_add : ((L + 1 : ℕ) : ℝ) =
          ((n - 2 : ℕ) : ℝ) * (t : ℝ) + ((2 * t + k.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show L + 1 = (n - 2) * t + (2 * t + k.1 + 1) by omega)
      rw [hL_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show 2 * t + k.1 + 1 ≤ 3 * t by have := k.2; omega)
    rw [show ((n - 2 : ℕ) : ℝ) * (t : ℝ) * (etaStep P θ₀ η (t - i.1) x * w_k) *
          quasiErgodicPair P t θ₀ ν η f - ((L + 1 : ℕ) : ℝ) *
          (etaStep P θ₀ η (t - i.1) x * w_k) * quasiErgodicPair P t θ₀ ν η f =
        (((n - 2 : ℕ) : ℝ) * (t : ℝ) - ((L + 1 : ℕ) : ℝ)) *
          etaStep P θ₀ η (t - i.1) x * (w_k * quasiErgodicPair P t θ₀ ν η f) by ring,
      abs_mul, abs_mul, abs_of_nonneg (etaStep_nonneg hQ (t - i.1) x), abs_mul,
      abs_of_nonneg hwk_nn]
    have hpow3 : (θ₀ ^ t)⁻¹ * (θ₀ ^ (2 * t))⁻¹ = (θ₀ ^ (3 * t))⁻¹ := by
      rw [← mul_inv, ← pow_add, show t + 2 * t = 3 * t by ring]
    exact (mul_le_mul (mul_le_mul h_coeff (etaStep_le_mul_V_step hQ (Nat.sub_le t i.1) x)
        (etaStep_nonneg hQ (t - i.1) x) (by positivity))
      (mul_le_mul hwk_le (abs_quasiErgodicPair_le_one hQ hf_meas hf_bdd) (abs_nonneg _)
        (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)))
      (mul_nonneg hwk_nn (abs_nonneg _)) (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t))
          hQ.etaRatioBound_nonneg) hV_nn))).trans_eq (by
      calc _ = (3 * (t : ℝ)) * ((θ₀ ^ t)⁻¹ * (θ₀ ^ (2 * t))⁻¹) * etaRatioBound *
            semigrpOp P (t - i.1) V x := by ring
        _ = _ := by rw [hpow3])
  have hsum_rev : (∑ q ∈ Finset.Ico 1 (n - 1), α ^ (n - 2 - q)) ≤ (1 - α)⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range, show n - 1 - 1 = n - 2 by omega,
      Finset.sum_congr rfl fun r _ ↦
        congrArg (α ^ ·) (show n - 2 - (1 + r) = n - 2 - 1 - r by omega),
      Finset.sum_range_reflect (fun r ↦ α ^ r) (n - 2)]
    exact geom_sum_range_le hQ.alpha_pos.le hQ.alpha_lt_one (n - 2)
  have hsum_fwd : (∑ q ∈ Finset.Ico 1 (n - 1), α ^ (q - 1)) ≤ (1 - α)⁻¹ := by
    rw [Finset.sum_Ico_eq_sum_range, show n - 1 - 1 = n - 2 by omega]
    simpa [Nat.add_sub_cancel_left] using geom_sum_range_le hQ.alpha_pos.le hQ.alpha_lt_one (n - 2)
  have hsum_ab : |(∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, a (q * t + j.1)) -
        (∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, b q j)| ≤
      (t : ℝ) * (1 - α)⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * C_V *
        semigrpOp P (t - i.1) V x := by
    rw [← Finset.sum_sub_distrib]
    have hCV_nn : 0 ≤ C_V := mul_nonneg (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le t))
      (add_nonneg (mul_nonneg hQ.etaRatioBound_nonneg (integral_nonneg hQ.V_nonneg)) hQ.C_Q_nonneg)
    have h1 : |∑ q ∈ Finset.Ico 1 (n - 1), (∑ j : Fin t, a (q * t + j.1) - ∑ j : Fin t, b q j)| ≤
        ∑ q ∈ Finset.Ico 1 (n - 1), (t : ℝ) * (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * C_V *
          α ^ (n - 2 - q) * semigrpOp P (t - i.1) V x) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hab_diff q hq j).trans (by simp)))
    have h2 : (∑ q ∈ Finset.Ico 1 (n - 1), (t : ℝ) * (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * C_V *
          α ^ (n - 2 - q) * semigrpOp P (t - i.1) V x)) =
        ((t : ℝ) * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * C_V *
          semigrpOp P (t - i.1) V x) * ∑ q ∈ Finset.Ico 1 (n - 1), α ^ (n - 2 - q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact h1.trans (h2.trans_le
      ((mul_le_mul_of_nonneg_left hsum_rev (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg t)
        hQ.cPrimeQ_nonneg) hCV_nn) hV_nn)).trans_eq (by ring)))
  have hsum_bc : |(∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, b q j) -
        (∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, c j)| ≤
      (t : ℝ) * (1 - α)⁻¹ * (θ₀ ^ (4 * t))⁻¹ * etaRatioBound *
        cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - i.1) V x := by
    rw [← Finset.sum_sub_distrib]
    have h1 : |∑ q ∈ Finset.Ico 1 (n - 1), (∑ j : Fin t, b q j - ∑ j : Fin t, c j)| ≤
        ∑ q ∈ Finset.Ico 1 (n - 1), (t : ℝ) * ((θ₀ ^ (4 * t))⁻¹ * etaRatioBound *
          cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (q - 1) * semigrpOp P (t - i.1) V x) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hbc_diff q hq j).trans (by simp)))
    have h2 : (∑ q ∈ Finset.Ico 1 (n - 1), (t : ℝ) * ((θ₀ ^ (4 * t))⁻¹ * etaRatioBound *
          cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (q - 1) * semigrpOp P (t - i.1) V x)) =
        ((t : ℝ) * (θ₀ ^ (4 * t))⁻¹ * etaRatioBound *
          cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - i.1) V x) *
          ∑ q ∈ Finset.Ico 1 (n - 1), α ^ (q - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact h1.trans (h2.trans_le
      ((mul_le_mul_of_nonneg_left hsum_fwd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg t) (inv_nonneg.mpr (pow_nonneg hQ.theta0_pos.le _)))
        hQ.etaRatioBound_nonneg) hQ.cPrimeQ_nonneg) hV_nn)).trans_eq (by ring)))
  rw [hsplit]; rw [← hsum_c] at h_main
  let S₁ := ∑ m ∈ Finset.range t, a m; let S₂ := ∑ m ∈ Finset.Ico ((n - 1) * t) (L + 1), a m
  let A_i := ∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, a (q * t + j.1)
  let B_i := ∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, b q j
  let C_i := ∑ q ∈ Finset.Ico 1 (n - 1), ∑ j : Fin t, c j
  let M_l := ((L + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w_k) *
    quasiErgodicPair P t θ₀ ν η f
  change |S₁ + A_i + S₂ - M_l| ≤ _
  rw [show S₁ + A_i + S₂ - M_l = S₁ + S₂ + (A_i - B_i) + (B_i - C_i) + (C_i - M_l) by ring]
  unfold cPointwiseQED; dsimp [C_D, C_V] at h_bdy1 h_bdy2 hsum_ab
  linarith [abs_add_le (S₁ + S₂ + (A_i - B_i) + (B_i - C_i)) (C_i - M_l),
    abs_add_le (S₁ + S₂ + (A_i - B_i)) (B_i - C_i), abs_add_le (S₁ + S₂) (A_i - B_i),
    abs_add_le S₁ S₂]

private theorem integrable_etaStep_restrict
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) {μ : Measure E} (i : Fin t)
    (hIntV : Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) :
    Integrable (etaStep P θ₀ η (t - i.1)) (μ.restrict (A i)) := by
  rw [funext (etaStep_def P θ₀ η (t - i.1))]
  exact (hQ.integrable_semigrpOp_restrict i hIntV).1.const_mul _

omit [MeasurableSpace E] in
private theorem abs_div_sub_le_of_abs_div_le_one {a b c L : ℝ} (hc : 0 < c) (hL : |L| ≤ 1)
    (hab : |a / b| ≤ 1) :
    |a / b - L| ≤ (|a - c * L| + |b - c|) / c := by
  by_cases hb : b = 0
  · rw [hb, div_zero, zero_sub, abs_neg, zero_sub, abs_neg, abs_of_pos hc, add_div,
      div_self hc.ne']; linarith [div_nonneg (abs_nonneg (a - c * L)) hc.le]
  · rw [show a / b - L = ((a - c * L) + (c - b) * (a / b)) / c by field_simp [hb, hc.ne']; ring,
      abs_div, abs_of_pos hc]
    refine div_le_div_of_nonneg_right ?_ hc.le
    calc |(a - c * L) + (c - b) * (a / b)| ≤ |a - c * L| + |b - c| * |a / b| := by
          simpa [abs_mul, abs_sub_comm c b] using abs_add_le (a - c * L) ((c - b) * (a / b))
      _ ≤ |a - c * L| + |b - c| := by linarith [mul_le_of_le_one_right (abs_nonneg (b - c)) hab]

/-- **Theorem 6.1 (`\label{thm:QED-periodic}`, `\eqref{eq:QED-periodic}`,
`note_periodic_2022_10_21.tex` lines 808–822 & 848–914)**:
Under `HasAperiodicQEstimate`, there exists a constant `C ≥ 0` (independent of `f`, `μ`, `N`)
such that for every measurable `f : E → ℝ` with `∀ x, |f x| ≤ 1`, every probability measure `μ`
with `∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))` and
`∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))`, and every `N : ℕ`:
`|\mathbb{E}_\mu[\frac{1}{N+1} \sum_{m=0}^N f(X_m) \mid N < \tau_\partial] - \nu_{\text{QE}}(f)|
  \le \frac{C}{N + 1} \frac{\sum_{i=0}^{t-1} \mu|_{A_i} P_{t-i} V}{\sum_{i=0}^{t-1}
        \mu|_{A_i} \eta_{t-i}}`. -/
theorem thm_QED_periodic
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : E → ℝ), Measurable f → (∀ x : E, |f x| ≤ 1) →
        ∀ (μ : Measure E), IsProbabilityMeasure μ →
          (∃ i : Fin t, 0 < ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) →
          (∀ i : Fin t, Integrable (semigrpOp P (t - i.1) V) (μ.restrict (A i))) →
          ∀ (N : ℕ),
            |condEmpiricalExpectation P μ f N - quasiErgodicPair P t θ₀ ν η f| ≤
              C * (∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V) /
                (((N + 1 : ℕ) : ℝ) *
                  ∑ i : Fin t, ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) := by
  have ht : 0 < t := hQ.periodic.period_pos
  have : IsFiniteKernel P := hQ.periodic.subMarkov.isFiniteKernel
  let C₁ : ℝ := 6 * (t : ℝ) * (θ₀ ^ t)⁻¹ * etaRatioBound
  let C₂ : ℝ := (θ₀ ^ (2 * t))⁻¹ *
    (cPointwiseQED t V ν θ₀ C_Q α etaRatioBound +
      2 * (t : ℝ) * (1 - α)⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound)
  refine ⟨max C₁ C₂, le_trans (by
    have hθ := hQ.theta0_pos; have hB := hQ.etaRatioBound_nonneg; positivity) (le_max_left _ _),
    fun f hf_meas hf_bdd μ hμ_prob ⟨i_pos, hi_pos⟩ hIntV N ↦ ?_⟩
  let S_V : ℝ := ∑ i : Fin t, measureSemigrpPair P (t - i.1) (μ.restrict (A i)) V
  let S_η : ℝ := ∑ i : Fin t, ∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))
  have hS_η_pos : 0 < S_η := Finset.sum_pos'
    (fun i _ ↦ integral_nonneg (etaStep_nonneg hQ (t - i.1))) ⟨i_pos, Finset.mem_univ _, hi_pos⟩
  have hS_V_nn : 0 ≤ S_V := Finset.sum_nonneg fun i _ ↦ by
    rw [measureSemigrpPair_def]; exact integral_nonneg (semigrpOp_nonneg _ hQ.V_nonneg)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  by_cases hN3 : 3 ≤ N / t
  · let n : ℕ := N / t; let k : Fin t := ⟨N % t, Nat.mod_lt N ht⟩
    have hN_eq : n * t + k.1 = N := by dsimp [n, k]; rw [Nat.mul_comm, Nat.div_add_mod]
    let w : Fin t → ℝ := fun i ↦
      (θ₀ ^ (k.1 + i.1))⁻¹ * measureSemigrpPair P (k.1 + i.1) ν (fun _ ↦ (1 : ℝ))
    let c : ℝ := ∑ i : Fin t, (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) * w i
    have hc_ge : θ₀ ^ (2 * t) * S_η ≤ c := (measure_denom_eq_and_lower hQ μ k).2
    have hc_pos : 0 < c := lt_of_lt_of_le (mul_pos (pow_pos hQ.theta0_pos _) hS_η_pos) hc_ge
    let a : ℝ := (θ₀ ^ N)⁻¹ * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (N + 1),
      measureSemigrpPair P m μ (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y))
    let b : ℝ := (θ₀ ^ N)⁻¹ * measureSemigrpPair P N μ (fun _ ↦ (1 : ℝ))
    have hab_eq : a / b = condEmpiricalExpectation P μ f N := by
      rw [condEmpiricalExpectation_def]
      exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero N hQ.theta0_pos.ne'))
    have hnum_err : |a - c * quasiErgodicPair P t θ₀ ν η f| ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * S_V := by
      have hterm_int : ∀ m ∈ Finset.range (N + 1), ∀ i : Fin t,
          Integrable (semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y))
            (μ.restrict (A i)) := fun m _ i ↦
        Integrable.of_bound (measurable_semigrpOp P m (hf_meas.mul
          (measurable_semigrpOp P (N - m) measurable_const))).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact abs_semigrpOp_mul_semigrpOp_one_le_one hQ.periodic.subMarkov m (N - m)
              hf_meas hf_bdd x)
      have ha_decomp : a = ∑ i : Fin t, ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ x,
          ((θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x)
          ∂(μ.restrict (A i)) := by
        have h1 : ∀ m ∈ Finset.range (N + 1), measureSemigrpPair P m μ
            (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) =
            ∑ i : Fin t, ∫ x, semigrpOp P m
              (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x ∂(μ.restrict (A i)) := by
          intro m hm; rw [measureSemigrpPair_def]
          exact hQ.periodic.integral_eq_sum_restrict μ (hterm_int m hm)
        dsimp [a]; rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul,
          (integrable_and_integral_finset_sum_qe (Finset.range (N + 1))
            (fun m hm ↦ hterm_int m hm i)).2]
        ring
      rw [ha_decomp, show c * quasiErgodicPair P t θ₀ ν η f = ∑ i : Fin t,
          (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) * w i *
            quasiErgodicPair P t θ₀ ν η f from Finset.sum_mul _ _ _,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hInt_sum :=
        (integrable_and_integral_finset_sum_qe (Finset.range (N + 1))
          (fun m hm ↦ hterm_int m hm i)).1.const_mul (θ₀ ^ N)⁻¹
      have hInt_rhs : Integrable (fun x ↦ ((N + 1 : ℕ) : ℝ) *
          (etaStep P θ₀ η (t - i.1) x * w i) * quasiErgodicPair P t θ₀ ν η f)
          (μ.restrict (A i)) :=
        ((((integrable_etaStep_restrict hQ i (hIntV i)).const_mul ((N + 1 : ℕ) : ℝ)).mul_const
          (w i)).mul_const (quasiErgodicPair P t θ₀ ν η f)).congr
          (Eventually.of_forall fun _ ↦ by ring)
      have hsub_eq : ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ((θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x)
            ∂(μ.restrict (A i)) -
          (∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) * w i *
            quasiErgodicPair P t θ₀ ν η f =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ((θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x -
            ((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
              quasiErgodicPair P t θ₀ ν η f) ∂(μ.restrict (A i)) := by
        rw [integral_sub hInt_sum hInt_rhs, mul_sub]; congr 1
        have hpull : ∫ x, (((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
            quasiErgodicPair P t θ₀ ν η f) ∂(μ.restrict (A i)) =
            ((N + 1 : ℕ) : ℝ) * ((∫ x, etaStep P θ₀ η (t - i.1) x ∂(μ.restrict (A i))) * w i *
              quasiErgodicPair P t θ₀ ν η f) := by
          rw [integral_mul_const, integral_const_mul, integral_mul_const]; ring
        rw [hpull, ← mul_assoc ((N + 1 : ℕ) : ℝ)⁻¹, inv_mul_cancel₀ hN1_pos.ne', one_mul]
      rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hN1_pos), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN1_pos.le)
      have hmono : (∫ x, |(θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x -
            ((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
              quasiErgodicPair P t θ₀ ν η f| ∂(μ.restrict (A i))) ≤
          ∫ x, cPointwiseQED t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - i.1) V x
            ∂(μ.restrict (A i)) := by
        refine integral_mono_ae (hInt_sum.sub hInt_rhs).norm ((hIntV i).const_mul _) ?_
        filter_upwards [ae_restrict_mem (hQ.periodic.measurableSet_part i)] with x hx
        exact pointwise_qed_numerator_bound hQ i hx hN3 hf_meas hf_bdd
      have hnorm : |∫ x, ((θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x -
            ((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
              quasiErgodicPair P t θ₀ ν η f) ∂(μ.restrict (A i))| ≤
          ∫ x, |(θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x -
            ((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
              quasiErgodicPair P t θ₀ ν η f| ∂(μ.restrict (A i)) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ (θ₀ ^ N)⁻¹ * ∑ m ∈ Finset.range (N + 1),
            semigrpOp P m (fun y ↦ f y * semigrpOp P (N - m) (fun _ ↦ (1 : ℝ)) y) x -
            ((N + 1 : ℕ) : ℝ) * (etaStep P θ₀ η (t - i.1) x * w i) *
              quasiErgodicPair P t θ₀ ν η f)
      exact hnorm.trans (hmono.trans_eq (by rw [integral_const_mul, ← measureSemigrpPair_def]))
    have hden_err : |b - c| ≤ cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * S_V := by
      have hthm := thm_eta_periodic_measure hQ hIntV hQ.memBV_const_one (by omega : 1 ≤ n) k
      rw [hN_eq, (measure_denom_eq_and_lower hQ μ k).1] at hthm; exact hthm
    have hα_rate : α ^ (n - 1) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (2 * (t : ℝ) * (1 - α)⁻¹) := by
      have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) * ((n : ℕ) : ℝ) := by
        have h1 : n * t + k.1 + 1 ≤ n * t + t := by have := k.2; omega
        have h2 : t ≤ n * t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ n by omega)
        have h3 : N + 1 ≤ 2 * t * n := by rw [show 2 * t * n = n * t + n * t by ring]; omega
        exact_mod_cast h3
      have h2 : ((n : ℕ) : ℝ) * α ^ (n - 1) ≤ (1 - α)⁻¹ := by
        have hk : (n - 1) + 1 = n := by omega
        calc ((n : ℕ) : ℝ) * α ^ (n - 1) = ∑ _r ∈ Finset.range n, α ^ (n - 1) := by simp
          _ ≤ ∑ r ∈ Finset.range n, α ^ r := Finset.sum_le_sum fun r hr ↦
              pow_le_pow_of_le_one hQ.alpha_pos.le hQ.alpha_lt_one.le
                (by have := Finset.mem_range.mp hr; omega)
          _ ≤ (1 - α)⁻¹ := geom_sum_range_le hQ.alpha_pos.le hQ.alpha_lt_one n
      rw [inv_mul_eq_div, le_div_iff₀' hN1_pos]
      exact (mul_le_mul_of_nonneg_right hN_le (pow_nonneg hQ.alpha_pos.le _)).trans
        ((by ring : _ = 2 * (t : ℝ) * ((n : ℝ) * α ^ (n - 1))).trans_le
          (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hden_err2 : |b - c| ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * (2 * (t : ℝ) * (1 - α)⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound) *
          S_V :=
      hden_err.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_rate
        hQ.cPrimeQ_nonneg) hS_V_nn).trans_eq (by ring))
    have hcomb := abs_div_sub_le_of_abs_div_le_one hc_pos (abs_quasiErgodicPair_le_one hQ hf_meas
      hf_bdd) (hab_eq.symm ▸ abs_condEmpiricalExpectation_le_one hQ.periodic.subMarkov μ hf_meas
        hf_bdd N)
    rw [hab_eq] at hcomb
    have htot : (|a - c * quasiErgodicPair P t θ₀ ν η f| + |b - c|) / c ≤
        C₂ * S_V / (((N + 1 : ℕ) : ℝ) * S_η) := by
      have h1 : (|a - c * quasiErgodicPair P t θ₀ ν η f| + |b - c|) / c ≤
          (((N + 1 : ℕ) : ℝ)⁻¹ * (cPointwiseQED t V ν θ₀ C_Q α etaRatioBound +
            2 * (t : ℝ) * (1 - α)⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound) * S_V) /
            (θ₀ ^ (2 * t) * S_η) :=
        (div_le_div_of_nonneg_right (by linarith) hc_pos.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (inv_nonneg.mpr hN1_pos.le)
            (add_nonneg (cPointwiseQED_nonneg hQ) (mul_nonneg (mul_nonneg (by positivity)
              (inv_nonneg.mpr (sub_pos.mpr hQ.alpha_lt_one).le)) hQ.cPrimeQ_nonneg))) hS_V_nn)
            (mul_pos (pow_pos hQ.theta0_pos _) hS_η_pos) hc_ge)
      refine h1.trans_eq ?_
      dsimp [C₂]; field_simp [hN1_pos.ne', hS_η_pos.ne', (pow_pos hQ.theta0_pos (2 * t)).ne']
    exact hcomb.trans (htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hS_V_nn) (mul_pos hN1_pos hS_η_pos).le))
  · have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 3 * (t : ℝ) := by
      have : N / t ≤ 2 := by omega
      have hdiv := Nat.div_add_mod N t; have hmod := Nat.mod_lt N ht
      have : t * (N / t) ≤ t * 2 := Nat.mul_le_mul_left t this
      exact_mod_cast (show N + 1 ≤ 3 * t by omega)
    have hdiff2 : |condEmpiricalExpectation P μ f N - quasiErgodicPair P t θ₀ ν η f| ≤ 2 := by
      have h1 := abs_condEmpiricalExpectation_le_one hQ.periodic.subMarkov μ hf_meas hf_bdd N
      have h2 := abs_quasiErgodicPair_le_one hQ hf_meas hf_bdd
      linarith [abs_sub (condEmpiricalExpectation P μ f N) (quasiErgodicPair P t θ₀ ν η f)]
    have hratio : S_η ≤ (θ₀ ^ t)⁻¹ * etaRatioBound * S_V := by
      dsimp [S_η, S_V]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [measureSemigrpPair_def, ← integral_const_mul]
      exact integral_mono (integrable_etaStep_restrict hQ i (hIntV i)) ((hIntV i).const_mul _)
        (fun x ↦ etaStep_le_mul_V_step hQ (Nat.sub_le t i.1) x)
    have hsmall : 2 ≤ C₁ * S_V / (((N + 1 : ℕ) : ℝ) * S_η) := by
      rw [le_div_iff₀ (mul_pos hN1_pos hS_η_pos)]
      have h21 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_le hS_η_pos.le)
        (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * (((N + 1 : ℕ) : ℝ) * S_η) ≤ (6 * (t : ℝ)) * S_η := by linarith
        _ ≤ (6 * (t : ℝ)) * ((θ₀ ^ t)⁻¹ * etaRatioBound * S_V) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = C₁ * S_V := by dsimp [C₁]; ring
    exact hdiff2.trans (hsmall.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hS_V_nn) (mul_pos hN1_pos hS_η_pos).le))


end Papers.arxiv_2211_02706
