module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ReweightedTermTwo
public import PaperLib.Probability.Concentration.SubgaussianQuadraticForm
public import PaperLib.Probability.Concentration.Bennett
import Mathlib.Probability.Independence.Integration

/-!
# Key Empirical-Process Localization Lemma for Truncated Reweighted KRR

This module formalizes the linear empirical-process supremum `termOne`, its high-probability
concentration bound `termOne_le` via Bennett's inequality on the truncated
covariate likelihood-ratio squares combined with conditional Hilbert-space Hsu–Kakade–Zhang
concentration for sub-Gaussian noise, and the resulting key localization lemmas
`reweighted_key_lemma_all_noise` (eq. (39), `CovariateShift.tex:2041`, and Appendix D) and
`reweighted_key_lemma` under standard Lean axioms.

## Source correspondence

* `CovariateShift.tex`, Section 4.3 (`lemma:key`, `eq:key-event`, `EqnMina`, `EqnKento`,
  `eq:M-original-bound`, `eq:T1`, `eq:HW`, `eq:Bernstein`) and Appendix D
  (`eq:M-function-new`, `ThmReweightedKRRNew`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Linear Empirical-Process Supremum (`EqnMina`) -/

/-- Linear noise-weighted empirical-process supremum
$\sup_{h \in \mathcal{F}^*(r)} |\frac{2}{n} \sum_{i=1}^n w_i \rho_\tau(x_i) h(x_i)|$. -/
def termOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) : ℝ :=
  ⨆ h : localizedShiftedBall (H := H) Q R r,
    |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)|

/-- Definitional formula for `termOne`. -/
theorem termOne_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    (Q : Measure X) (ρ : X → ℝ) (τ R r : ℝ) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) :
    termOne (H := H) Q ρ τ R r x w =
      ⨆ h : localizedShiftedBall (H := H) Q R r,
        |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)| := by
  rfl

/-- Passing from a pointwise bound on `localizedShiftedBall Q R r` to `termOne`. -/
theorem termOne_le_of_forall {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {ρ : X → ℝ} {τ R r : ℝ} (hR : 0 ≤ R) {n : ℕ}
    {x : Fin n → X} {w : Fin n → ℝ} {C : ℝ}
    (hpt : ∀ h : localizedShiftedBall (H := H) Q R r,
      |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)| ≤ C) :
    termOne (H := H) Q ρ τ R r x w ≤ C := by
  let _ : Nonempty (localizedShiftedBall (H := H) Q R r) :=
    nonempty_localizedShiftedBall Q hR r
  rw [termOne_def]
  exact ciSup_le hpt

section TermOneHelpers

private lemma lp_norm_sq_eq_tsum (g : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖g‖ ^ 2 = ∑' j : ℕ, (g j) ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) g

private lemma lp_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma one_add_two_sqrt_add_two_mul_le_thirtyFour {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    1 + 2 * Real.sqrt (10 * t) + 20 * t ≤ 34 * t := by
  have ht_nn : 0 ≤ t := by linarith
  have hsq : 0 ≤ (Real.sqrt 5 - Real.sqrt (2 * t)) ^ 2 := sq_nonneg _
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2t : (Real.sqrt (2 * t)) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hprod : Real.sqrt 5 * Real.sqrt (2 * t) = Real.sqrt (10 * t) := by
    rw [← Real.sqrt_mul (by norm_num), show (5 : ℝ) * (2 * t) = 10 * t by ring]
  have ham : 2 * Real.sqrt (10 * t) ≤ 5 + 2 * t := by nlinarith
  linarith

private lemma covariate_truncatedLR_sq_sum_event {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {n : ℕ} (hn2 : 2 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let E_x : Set (Fin n → X) :=
      {x : Fin n → X | ∑ i : Fin n, (truncatedLR ρ τ (x i)) ^ 2 ≤
        22 * (n : ℝ) * V_sq * Real.log n}
    MeasurableSet E_x ∧
      (Measure.pi fun _ : Fin n ↦ P).real E_xᶜ ≤ 1 / (n : ℝ) ^ 10 := by
  intro τ E_x
  set Pn := Measure.pi fun _ : Fin n ↦ P
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_nat hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hg_meas : Measurable (fun z : X ↦ (truncatedLR ρ τ z) ^ 2) :=
    (measurable_truncatedLR hLR.hasLR.measurable_lr τ).pow_const 2
  have hEx_meas : MeasurableSet E_x :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      hg_meas.comp (measurable_pi_apply i)) measurableSet_Iic
  refine ⟨hEx_meas, ?_⟩
  set g : X → ℝ := fun z ↦ (truncatedLR ρ τ z) ^ 2
  set m := ∫ z', g z' ∂P
  set Y : X → ℝ := fun z ↦ g z - m
  have hg_int : Integrable g P := hLR.integrable_truncatedLR_sq hτ_nn
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ sq_nonneg _
  have hm_le_V : m ≤ V_sq := hLR.integral_truncatedLR_sq_le hτ_nn
  have hb_pos : 0 < (n : ℝ) * V_sq := mul_pos hn_pos hV_pos
  have hg_le_b : ∀ z : X, g z ≤ (n : ℝ) * V_sq := fun z ↦ by
    have htr_nn : 0 ≤ truncatedLR ρ τ z := truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn
    have htr_le : truncatedLR ρ τ z ≤ τ := truncatedLR_le_level ρ τ z
    calc (truncatedLR ρ τ z) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ htr_nn htr_le 2
      _ = (n : ℝ) * V_sq := Real.sq_sqrt hb_pos.le
  have hm_le_b : m ≤ (n : ℝ) * V_sq := hm_le_V.trans (le_mul_of_one_le_left hV_pos.le (by linarith))
  have hY_meas : Measurable Y := hg_meas.sub measurable_const
  have hY_abs : ∀ z : X, |Y z| ≤ (n : ℝ) * V_sq := fun z ↦
    abs_le.mpr ⟨by linarith [sq_nonneg (truncatedLR ρ τ z)], by linarith [hg_le_b z]⟩
  have hY_mean_P : ∫ z, Y z ∂P = 0 :=
    (integral_sub hg_int (integrable_const m)).trans (by simp [m])
  have hY_sq_le_P : ∫ z, (Y z) ^ 2 ∂P ≤ (n : ℝ) * V_sq ^ 2 := by
    have hg_sq_int : Integrable (fun z ↦ (g z) ^ 2) P :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (((n : ℝ) * V_sq) ^ 2)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (sq_nonneg _) (hg_le_b z) 2)
    have hg_2m_int : Integrable (fun z ↦ 2 * m * g z) P := hg_int.const_mul (2 * m)
    have hg_sub_int : Integrable (fun z ↦ g z ^ 2 - 2 * m * g z) P := hg_sq_int.sub hg_2m_int
    have hexp : ∫ z, (Y z) ^ 2 ∂P = (∫ z, (g z) ^ 2 ∂P) - 2 * m * m + m ^ 2 := by
      have h1 : (fun z : X ↦ (Y z) ^ 2) = fun z ↦ (g z ^ 2 - 2 * m * g z) + m ^ 2 := by
        ext z; dsimp [Y]; ring
      rw [h1, integral_add hg_sub_int (integrable_const _),
        integral_sub hg_sq_int hg_2m_int, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hg_sq_le : ∫ z, (g z) ^ 2 ∂P ≤ (n : ℝ) * V_sq ^ 2 := by
      have hpt : ∀ z : X, (g z) ^ 2 ≤ ((n : ℝ) * V_sq) * g z := fun z ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hg_le_b z) (sq_nonneg _)
      calc ∫ z, (g z) ^ 2 ∂P
          ≤ ∫ z, ((n : ℝ) * V_sq) * g z ∂P :=
            integral_mono hg_sq_int (hg_int.const_mul _) hpt
        _ = ((n : ℝ) * V_sq) * m := integral_const_mul _ _
        _ ≤ ((n : ℝ) * V_sq) * V_sq := mul_le_mul_of_nonneg_left hm_le_V hb_pos.le
        _ = (n : ℝ) * V_sq ^ 2 := by ring
    nlinarith [sq_nonneg m]
  have h_indep : iIndepFun (fun (i : Fin n) (x : Fin n → X) ↦ Y (x i)) Pn :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ Y) (fun _ ↦ hY_meas)
  have hX_memLp : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MemLp (fun x : Fin n → X ↦ Y (x i)) 2 Pn := fun i _ ↦
    MemLp.of_bound (hY_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
      ((n : ℝ) * V_sq) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hY_abs (x i))
  have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), Pn[fun x : Fin n → X ↦ Y (x i)] = 0 :=
    fun i _ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
      have heq : ∫ x : Fin n → X, Y (x i) ∂Pn = ∫ z : X, Y z ∂P := by
        conv_rhs => rw [← hmp.map_eq]
        exact (integral_map hmp.measurable.aemeasurable hY_meas.aestronglyMeasurable).symm
      exact heq.trans hY_mean_P
  have hX_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ x ∂Pn, Y (x i) ≤ (n : ℝ) * V_sq := fun i _ ↦
    Eventually.of_forall fun x ↦ (le_abs_self _).trans (hY_abs (x i))
  set ε := 20 * (n : ℝ) * V_sq * Real.log (n : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hsub_compl : E_xᶜ ⊆ {x : Fin n → X | ε ≤ ∑ i : Fin n, Y (x i)} := by
    intro x hx
    simp only [E_x, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have hnm : (n : ℝ) * m ≤ 2 * (n : ℝ) * V_sq * Real.log (n : ℝ) := by
      calc (n : ℝ) * m ≤ (n : ℝ) * V_sq := mul_le_mul_of_nonneg_left hm_le_V hn_pos.le
        _ = ((n : ℝ) * V_sq) * 1 := by ring
        _ ≤ ((n : ℝ) * V_sq) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hb_pos.le
        _ = 2 * (n : ℝ) * V_sq * Real.log (n : ℝ) := by ring
    have hsumY : ∑ i : Fin n, Y (x i) = (∑ i : Fin n, g (x i)) - (n : ℝ) * m := by
      simp [Y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [g] at hsumY
    linarith
  have hv_le : ∑ i : Fin n, ∫ x : Fin n → X, (Y (x i)) ^ 2 ∂Pn ≤ (n : ℝ) ^ 2 * V_sq ^ 2 := by
    have hi_le : ∀ i : Fin n, ∫ x : Fin n → X, (Y (x i)) ^ 2 ∂Pn ≤ (n : ℝ) * V_sq ^ 2 :=
      fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
        have heq : ∫ x : Fin n → X, (Y (x i)) ^ 2 ∂Pn = ∫ z : X, (Y z) ^ 2 ∂P := by
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map hmp.measurable.aemeasurable
            (hY_meas.pow_const 2).aestronglyMeasurable).symm
        exact heq.trans_le hY_sq_le_P
    calc ∑ i : Fin n, ∫ x : Fin n → X, (Y (x i)) ^ 2 ∂Pn
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ) * V_sq ^ 2 :=
          Finset.sum_le_sum (g := fun _ ↦ (n : ℝ) * V_sq ^ 2) fun i _ ↦ hi_le i
      _ = (n : ℝ) ^ 2 * V_sq ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set v := ∑ i : Fin n, ∫ x : Fin n → X, (Y (x i)) ^ 2 ∂Pn
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hzero := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (s := Finset.univ) hX_memLp hv0.symm hε_pos
    exact (measureReal_mono hsub_compl).trans (hzero.trans_le (by positivity))
  · have hben := h_indep.measureReal_sum_ge_le_exp_bennettRate (s := Finset.univ) hX_memLp
      hX_mean hX_le hb_pos hv_pos hε_pos.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein (b := (n : ℝ) * V_sq)
      (v := v) (ε := ε) hb_pos hv_pos hε_pos.le
    have hdenom_pos : 0 < 2 * (v + (n : ℝ) * V_sq * ε / 3) := by positivity
    have hdenom_le : 2 * (v + (n : ℝ) * V_sq * ε / 3) ≤
        40 * (n : ℝ) ^ 2 * V_sq ^ 2 * Real.log (n : ℝ) := by
      have h1 : 2 * v ≤ 4 * (n : ℝ) ^ 2 * V_sq ^ 2 * Real.log (n : ℝ) := by
        calc 2 * v ≤ (2 * (n : ℝ) ^ 2 * V_sq ^ 2) * 1 := by linarith
          _ ≤ (2 * (n : ℝ) ^ 2 * V_sq ^ 2) * (2 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * (n : ℝ) ^ 2 * V_sq ^ 2 * Real.log (n : ℝ) := by ring
      have h2 : 2 * ((n : ℝ) * V_sq * ε / 3) =
          (40 / 3 : ℝ) * (n : ℝ) ^ 2 * V_sq ^ 2 * Real.log (n : ℝ) := by dsimp [ε]; ring
      have h3 : 0 ≤ (n : ℝ) ^ 2 * V_sq ^ 2 * Real.log (n : ℝ) := by positivity
      linarith
    have hexp_le : -ε ^ 2 / (2 * (v + (n : ℝ) * V_sq * ε / 3)) ≤ -(10 * Real.log (n : ℝ)) := by
      have hmul : 10 * Real.log (n : ℝ) * (2 * (v + (n : ℝ) * V_sq * ε / 3)) ≤ ε ^ 2 :=
        (mul_le_mul_of_nonneg_left hdenom_le (by positivity)).trans_eq (by dsimp [ε]; ring)
      rwa [neg_div, neg_le_neg_iff, le_div_iff₀ hdenom_pos]
    exact (measureReal_mono hsub_compl).trans (hben.trans (hbern.trans
      ((Real.exp_le_exp.mpr hexp_le).trans_eq (exp_neg_nat_mul_log hn 10))))

private lemma cond_noise_termOne_compl_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {ρ : X → ℝ} {V_sq : ℝ}
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn2 : 2 ≤ n) (hV_nn : 0 ≤ V_sq)
    {x : Fin n → X}
    (hx : ∑ i : Fin n, (truncatedLR ρ (Real.sqrt ((n : ℝ) * V_sq)) (x i)) ^ 2 ≤
      22 * (n : ℝ) * V_sq * Real.log n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let C₁ := 250 * σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
      Real.sqrt (RKHS.kernelComplexity μ R r)
    (Measure.pi fun i : Fin n ↦ κ_w (x i)).real
      {w : Fin n → ℝ | ¬ ∀ h : localizedShiftedBall (H := H) Q R r,
        |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)| ≤ C₁} ≤
      1 / (n : ℝ) ^ 10 := by
  intro τ C₁
  set Ψ := RKHS.kernelComplexity μ R r
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_nat hn2
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
  set b : ℕ → ℝ := fun j ↦ min (r ^ 2) (μ j * R ^ 2)
  have hb_nn : ∀ j : ℕ, 0 ≤ b j := fun j ↦
    le_min (sq_nonneg r) (mul_nonneg (hM.mercer_eigenvalues.nonneg j) (sq_nonneg R))
  have hb_sum : Summable b :=
    RKHS.summable_min_sq_mul hM.mercer_eigenvalues.nonneg hM.mercer_eigenvalues.summable R r
  have hv_term_le : ∀ (i : Fin n) (j : ℕ),
      (Real.sqrt (b j) * truncatedLR ρ τ (x i) * φ j (x i)) ^ 2 ≤
        b j * (truncatedLR ρ τ (x i)) ^ 2 := fun i j ↦ by
    have hsq : (Real.sqrt (b j) * truncatedLR ρ τ (x i) * φ j (x i)) ^ 2 =
        b j * (truncatedLR ρ τ (x i)) ^ 2 * (φ j (x i)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hb_nn j)]
    have hφ2 : (φ j (x i)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _)
        ((isEigenfunBounded_iff φ).mp hφ j (x i)) 2).trans_eq (one_pow 2)
    rw [hsq]
    exact mul_le_of_le_one_right (mul_nonneg (hb_nn j) (sq_nonneg _)) hφ2
  let v : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦
    ⟨fun j ↦ Real.sqrt (b j) * truncatedLR ρ τ (x i) * φ j (x i),
      memℓp_gen (by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
          (hb_sum.mul_right ((truncatedLR ρ τ (x i)) ^ 2))
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        exact hv_term_le i j)⟩
  have hv_norm_sq : ∀ i : Fin n, ‖v i‖ ^ 2 ≤ (truncatedLR ρ τ (x i)) ^ 2 * Ψ := fun i ↦ by
    rw [lp_norm_sq_eq_tsum]
    have hsum_v : Summable (fun j : ℕ ↦ (v i j) ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (lp.memℓp (v i)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    calc ∑' j : ℕ, (v i j) ^ 2
        ≤ ∑' j : ℕ, b j * (truncatedLR ρ τ (x i)) ^ 2 :=
          hsum_v.tsum_le_tsum (fun j ↦ hv_term_le i j) (hb_sum.mul_right _)
      _ = (truncatedLR ρ τ (x i)) ^ 2 * Ψ := by
          dsimp [Ψ]; rw [tsum_mul_right, RKHS.kernelComplexity_def]; ring
  have hsum_v_le : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ 22 * (n : ℝ) * V_sq * Real.log (n : ℝ) * Ψ := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ ∑ i : Fin n, (truncatedLR ρ τ (x i)) ^ 2 * Ψ :=
          Finset.sum_le_sum fun i _ ↦ hv_norm_sq i
      _ = (∑ i : Fin n, (truncatedLR ρ τ (x i)) ^ 2) * Ψ := (Finset.sum_mul _ _ _).symm
      _ ≤ 22 * (n : ℝ) * V_sq * Real.log (n : ℝ) * Ψ :=
          (mul_le_mul_of_nonneg_right hx hΨ_nn).trans_eq (by ring)
  have hnorm_sum_eq : ∀ w : Fin n → ℝ,
      ‖∑ i : Fin n, w i • v i‖ ^ 2 =
        ∑' j : ℕ, b j * (∑ i : Fin n, (w i * truncatedLR ρ τ (x i)) * φ j (x i)) ^ 2 := fun w ↦ by
    rw [lp_norm_sq_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    rw [lp_finset_sum_apply]
    have hcoord : ∑ i : Fin n, (w i • v i) j =
        Real.sqrt (b j) * ∑ i : Fin n, (w i * truncatedLR ρ τ (x i)) * φ j (x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change w i * (Real.sqrt (b j) * truncatedLR ρ τ (x i) * φ j (x i)) = _
        ring
    rw [hcoord, mul_pow, Real.sq_sqrt (hb_nn j)]
  have hpt_bound : ∀ (w : Fin n → ℝ) (h : localizedShiftedBall (H := H) Q R r),
      |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)| ≤
        (2 / (n : ℝ)) * Real.sqrt (10 * ‖∑ i : Fin n, w i • v i‖ ^ 2) := fun w h ↦ by
    have hsum_eq : ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i) =
        ∑ i : Fin n, (w i * truncatedLR ρ τ (x i)) * h.1 (x i) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ)), hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hnorm_sum_eq w]
    exact abs_sum_mul_apply_le hM hφ hr hR h.2 (fun i ↦ w i * truncatedLR ρ τ (x i)) x
  set σsq : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  set t : ℝ := 10 * Real.log (n : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hhkz := (hw.iIndepFun_coord x).measureReal_norm_sq_sum_smul_gt_le_of_hasSubgaussianMGF
    v (hw.hasSubgaussianMGF_coord x) ht_nn
  have hsub_event :
      {w : Fin n → ℝ | ¬ ∀ h : localizedShiftedBall (H := H) Q R r,
        |(2 / (n : ℝ)) * ∑ i : Fin n, w i * truncatedLR ρ τ (x i) * h.1 (x i)| ≤ C₁} ⊆
        {w : Fin n → ℝ |
          (σsq : ℝ) * (∑ i : Fin n, ‖v i‖ ^ 2) * (1 + 2 * Real.sqrt t + 2 * t) <
            ‖∑ i : Fin n, w i • v i‖ ^ 2} := by
    intro w hw_mem
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hw_mem ⊢
    obtain ⟨h, hh⟩ := hw_mem
    have hC₁_nn : 0 ≤ C₁ := by have hσ_nn : 0 ≤ σ := hw.sigma_nonneg; dsimp [C₁]; positivity
    have hC₁_lt : C₁ < (2 / (n : ℝ)) * Real.sqrt (10 * ‖∑ i : Fin n, w i • v i‖ ^ 2) :=
      hh.trans_le (hpt_bound w h)
    have hsq_lt : C₁ ^ 2 < (40 / (n : ℝ) ^ 2) * ‖∑ i : Fin n, w i • v i‖ ^ 2 := by
      refine (pow_lt_pow_left₀ hC₁_lt hC₁_nn two_ne_zero).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnorm_gt : ((n : ℝ) ^ 2 / 40) * C₁ ^ 2 < ‖∑ i : Fin n, w i • v i‖ ^ 2 := by
      have hc : (n : ℝ) ^ 2 / 40 * ((40 / (n : ℝ) ^ 2) * ‖∑ i : Fin n, w i • v i‖ ^ 2) =
          ‖∑ i : Fin n, w i • v i‖ ^ 2 := by field_simp [hn_pos.ne']
      exact (mul_lt_mul_of_pos_left hsq_lt (by positivity)).trans_eq hc
    have hC₁_sq : ((n : ℝ) ^ 2 / 40) * C₁ ^ 2 =
        1562.5 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ := by
      have harg_nn : 0 ≤ V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
      dsimp [C₁]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt harg_nn, Real.sq_sqrt hΨ_nn]
      field_simp [hn_pos.ne']; ring
    have hhkz_le : (σsq : ℝ) * (∑ i : Fin n, ‖v i‖ ^ 2) * (1 + 2 * Real.sqrt t + 2 * t) ≤
        1496 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ := by
      have hfac : 1 + 2 * Real.sqrt t + 2 * t ≤ 34 * Real.log (n : ℝ) := by
        have h34 := one_add_two_sqrt_add_two_mul_le_thirtyFour hlog_half
        dsimp [t]; linarith
      calc (σsq : ℝ) * (∑ i : Fin n, ‖v i‖ ^ 2) * (1 + 2 * Real.sqrt t + 2 * t)
          ≤ σ ^ 2 * (22 * (n : ℝ) * V_sq * Real.log (n : ℝ) * Ψ) * (34 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum_v_le (sq_nonneg σ)) hfac
              (by positivity) (by positivity)
        _ = (748 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 2 * Ψ) * 1 := by ring
        _ ≤ (748 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 2 * Ψ) *
              (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1496 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ := by ring
    have hcoeff : 1496 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ ≤
        1562.5 * σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ := by
      have hterm_nn : 0 ≤ σ ^ 2 * (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * Ψ := by positivity
      nlinarith
    exact lt_of_le_of_lt (hhkz_le.trans (hcoeff.trans_eq hC₁_sq.symm)) hnorm_gt
  exact (measureReal_mono hsub_event).trans
    (hhkz.trans_eq (exp_neg_nat_mul_log hn 10))

end TermOneHelpers

/-- High-probability concentration bound for `termOne`: for any `n ≥ 1`, with
joint sample probability at least `1 - 2 / n ^ 10`, every `h ∈ localizedShiftedBall Q R r`
satisfies
`|(2 / n) * ∑ i, w_i * ρ_τ(x_i) * h(x_i)| ≤ 250 * σ * √(V² log³(n) / n) * √(Ψ(r, μ))`. -/
theorem termOne_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let C₁ := 250 * σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
      Real.sqrt (RKHS.kernelComplexity μ R r)
    ∃ E₁ : Set ((Fin n → X) × (Fin n → ℝ)),
      MeasurableSet E₁ ∧
      1 - 2 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real E₁ ∧
      ∀ xw ∈ E₁, ∀ h : localizedShiftedBall (H := H) Q R r,
        |(2 / (n : ℝ)) * ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * h.1 (xw.1 i)| ≤ C₁ := by
  intro τ C₁
  set Ψ := RKHS.kernelComplexity μ R r
  set u := denseBallSeq hM hR r
  let E₁ : Set ((Fin n → X) × (Fin n → ℝ)) :=
    {xw | ∀ h : localizedShiftedBall (H := H) Q R r,
      |(2 / (n : ℝ)) * ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * h.1 (xw.1 i)| ≤ C₁}
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hE₁_eq : E₁ = {xw : (Fin n → X) × (Fin n → ℝ) | ⨆ k : ℕ,
      |(2 / (n : ℝ)) *
        ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * (u k).1 (xw.1 i)| ≤ C₁} := by
    ext xw
    have hF_cont : Continuous (fun f : H ↦
        |(2 / (n : ℝ)) * ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * f (xw.1 i)|) :=
      Continuous.abs (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (RKHS.continuous_eval_const (xw.1 i))))
    have hF_bdd : BddAbove (Set.range fun h : localizedShiftedBall (H := H) Q R r ↦
        |(2 / (n : ℝ)) * ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * h.1 (xw.1 i)|) := by
      refine ⟨((2 / (n : ℝ)) * ∑ i : Fin n, |xw.2 i| * τ) * Real.sqrt (10 * Ψ), ?_⟩
      rintro _ ⟨h, rfl⟩
      dsimp only
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ))]
      calc (2 / (n : ℝ)) * |∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * h.1 (xw.1 i)|
          ≤ (2 / (n : ℝ)) * ∑ i : Fin n,
              |xw.2 i * truncatedLR ρ τ (xw.1 i) * h.1 (xw.1 i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (2 / (n : ℝ)) * ∑ i : Fin n, (|xw.2 i| * τ) * Real.sqrt (10 * Ψ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            rw [abs_mul, abs_mul,
              abs_of_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr (xw.1 i)) hτ_nn)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (truncatedLR_le_level ρ τ (xw.1 i)) (abs_nonneg _))
              (abs_apply_le_sqrt_ten_mul_kernelComplexity hM hφ hr hR h.2 (xw.1 i))
              (abs_nonneg _) (mul_nonneg (abs_nonneg _) hτ_nn)
        _ = ((2 / (n : ℝ)) * ∑ i : Fin n, |xw.2 i| * τ) * Real.sqrt (10 * Ψ) := by
            rw [← Finset.sum_mul]; ring
    have hiSup_eq := iSup_eq_iSup_denseBallSeq hM hR r hF_cont hF_bdd
    change (∀ h, _) ↔ (⨆ k : ℕ, _) ≤ C₁
    constructor
    · intro hx; exact ciSup_le fun k ↦ hx (u k)
    · intro hsup h; exact (le_ciSup hF_bdd h).trans (hiSup_eq ▸ hsup)
  have hE₁_meas : MeasurableSet E₁ := by
    rw [hE₁_eq]
    have hm : Measurable (fun xw : (Fin n → X) × (Fin n → ℝ) ↦ ⨆ k : ℕ,
        |(2 / (n : ℝ)) *
          ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * (u k).1 (xw.1 i)|) :=
      Measurable.iSup fun k ↦ continuous_abs.measurable.comp (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (((measurable_pi_apply i).comp measurable_snd).mul
            ((measurable_truncatedLR hLR.hasLR.measurable_lr τ).comp
              ((measurable_pi_apply i).comp measurable_fst))).mul
            ((hM.measurable_apply (u k).1).comp ((measurable_pi_apply i).comp measurable_fst))))
    exact hm measurableSet_Iic
  refine ⟨E₁, hE₁_meas, ?_, fun _ hx h ↦ hx h⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hprob_nn : 0 ≤ (sampleMeasure P κ_w 1).real E₁ := measureReal_nonneg
    norm_num
    linarith
  · have hV_nn : 0 ≤ V_sq := (lt_of_lt_of_le zero_lt_one hLR.one_le_moment).le
    obtain ⟨hEx_meas, hEx_prob⟩ := covariate_truncatedLR_sq_sum_event hLR hn2
    have hcond : ∀ x ∈ {x : Fin n → X | ∑ i : Fin n, (truncatedLR ρ τ (x i)) ^ 2 ≤
        22 * (n : ℝ) * V_sq * Real.log n},
        (Measure.pi fun i : Fin n ↦ κ_w (x i)).real (Prod.mk x ⁻¹' E₁ᶜ) ≤ 1 / (n : ℝ) ^ 10 :=
      fun x hx ↦ cond_noise_termOne_compl_le hM hφ hw hr hR hn2 hV_nn hx
    have hδ_nn : 0 ≤ 1 / (n : ℝ) ^ 10 := by positivity
    have hcomb := (measureReal_sampleMeasure_le_of_cond_and_event P κ_w n hEx_meas hE₁_meas
      hδ_nn hδ_nn hEx_prob hcond).2
    calc 1 - 2 / (n : ℝ) ^ 10
        = 1 - 1 / (n : ℝ) ^ 10 - 1 / (n : ℝ) ^ 10 := by ring
      _ ≤ (sampleMeasure P κ_w n).real E₁ := hcomb

/-- High-probability concentration bound for the supremum `termOne`. -/
theorem termOne_sup_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let C₁ := 250 * σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
      Real.sqrt (RKHS.kernelComplexity μ R r)
    ∃ E₁ : Set ((Fin n → X) × (Fin n → ℝ)),
      MeasurableSet E₁ ∧
      1 - 2 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real E₁ ∧
      ∀ xw ∈ E₁, termOne (H := H) Q ρ τ R r xw.1 xw.2 ≤ C₁ := by
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁⟩ := termOne_le hLR hM hφ hw hr hR hn
  exact ⟨E₁, hE₁_meas, hE₁_prob, fun xw hxw ↦ termOne_le_of_forall hR (hE₁ xw hxw)⟩

/-! ### 2. Key Localization Lemmas (`eq:M-original-bound`, `lemma:key`) -/

/-- All-noise key localization lemma (eq. (39), `CovariateShift.tex:2041`, and Theorem 5,
Appendix D, `CovariateShift.tex:3385-3396`): for any `n ≥ 1`, without any lower bound relating
`σ` to `κ * R`,
with joint probability at least `1 - 3 / n ^ 10`, every `g ∈ localizedGoodSet Q f_star R r`
satisfies
$\|g - f^*\|_{L^2(Q)}^2 + \frac{1}{n} \sum_{i=1}^n \rho_\tau(x_i)
  [(f^*(x_i) - y_i)^2 - (g(x_i) - y_i)^2] \le \mathcal{M}^{\mathrm{new}}(r)$. -/
theorem reweighted_key_lemma_all_noise {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let M := reweightedMFunNew 25000 n V_sq σ μ R r
    ∃ E : Set ((Fin n → X) × (Fin n → ℝ)),
      MeasurableSet E ∧
      1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real E ∧
      ∀ xw ∈ E, ∀ g ∈ localizedGoodSet Q f_star R r,
        l2ErrorSq Q g f_star +
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (xw.1 i) *
            ((f_star (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2 -
              (g (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2) ≤ M := by
  intro τ M
  obtain ⟨E₁, hE₁_meas, hE₁_prob, hE₁⟩ := termOne_le hLR hM hφ hw hr hR hn
  obtain ⟨E₂, hE₂_meas, hE₂_prob, hE₂⟩ := termTwo_le hLR hM hφ hr hR hn
  set μs := sampleMeasure P κ_w n
  set E : Set ((Fin n → X) × (Fin n → ℝ)) := E₁ ∩ (Prod.fst ⁻¹' E₂)
  have hE_meas : MeasurableSet E := hE₁_meas.inter (hE₂_meas.preimage measurable_fst)
  have hE_prob : 1 - 3 / (n : ℝ) ^ 10 ≤ μs.real E := by
    have h1_compl : μs.real E₁ᶜ ≤ 2 / (n : ℝ) ^ 10 := by
      linarith [probReal_compl_eq_one_sub (μ := μs) hE₁_meas]
    have h2_compl : μs.real (Prod.fst ⁻¹' E₂)ᶜ ≤ 1 / (n : ℝ) ^ 10 := by
      have hfst : μs (Prod.fst ⁻¹' E₂ᶜ) = (Measure.pi fun _ : Fin n ↦ P) E₂ᶜ := by
        rw [← sampleMeasure_fst P κ_w n, Measure.fst_apply hE₂_meas.compl]
      have hreal : μs.real (Prod.fst ⁻¹' E₂)ᶜ = (Measure.pi fun _ : Fin n ↦ P).real E₂ᶜ := by
        change μs.real (Prod.fst ⁻¹' E₂ᶜ) = _
        rw [Measure.real, Measure.real, hfst]
      linarith [probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n ↦ P) hE₂_meas]
    have hcompl_sub : Eᶜ ⊆ E₁ᶜ ∪ (Prod.fst ⁻¹' E₂)ᶜ := (Set.compl_inter E₁ _).subset
    have hcompl_le : μs.real Eᶜ ≤ 3 / (n : ℝ) ^ 10 :=
      (measureReal_mono hcompl_sub).trans
        ((measureReal_union_le _ _).trans ((add_le_add h1_compl h2_compl).trans_eq (by ring)))
    linarith [probReal_compl_eq_one_sub (μ := μs) hE_meas]
  refine ⟨E, hE_meas, hE_prob, fun xw hxw g hg ↦ ?_⟩
  obtain ⟨hxE₁, hxE₂⟩ := hxw
  set h : H := g - f_star
  have hh : h ∈ localizedShiftedBall (H := H) Q R r := mem_localizedGoodSet_iff.mp hg
  have hl2 : l2ErrorSq Q g f_star = l2ErrorSq Q h 0 := by simp [l2ErrorSq_def, h]
  have hid :
      l2ErrorSq Q g f_star +
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (xw.1 i) *
            ((f_star (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2 -
              (g (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2) =
        ((2 / (n : ℝ)) * ∑ i : Fin n, xw.2 i * truncatedLR ρ τ (xw.1 i) * h (xw.1 i)) +
          (l2ErrorSq Q h 0 -
            (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (xw.1 i) * (h (xw.1 i)) ^ 2) := by
    have hterm : ∀ i : Fin n,
        truncatedLR ρ τ (xw.1 i) *
          ((f_star (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2 -
            (g (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2) =
        2 * (xw.2 i * truncatedLR ρ τ (xw.1 i) * h (xw.1 i)) -
          truncatedLR ρ τ (xw.1 i) * (h (xw.1 i)) ^ 2 := fun i ↦ by
      have hhi : h (xw.1 i) = g (xw.1 i) - f_star (xw.1 i) := by simp [h]
      rw [obsResponse_apply, hhi]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, hl2]; ring
  rw [hid]
  have h1 := (le_abs_self _).trans (hE₁ xw hxE₁ ⟨h, hh⟩)
  have h2 := (le_abs_self _).trans (hE₂ xw.1 hxE₂ ⟨h, hh⟩)
  have hσ_nn : 0 ≤ σ := hw.sigma_nonneg
  have hC1_le :
      250 * σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * Real.sqrt (RKHS.kernelComplexity μ R r) ≤
        25000 * σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
          Real.sqrt (RKHS.kernelComplexity μ R r) := by
    have hnn : 0 ≤ σ * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) *
        Real.sqrt (RKHS.kernelComplexity μ R r) := by positivity
    nlinarith
  dsimp [M]; rw [reweightedMFunNew_def]
  linarith

/-- Key localization lemma for truncated importance-reweighted KRR in the large-noise regime:
when `κ ^ 2 * R ^ 2 ≤ σ ^ 2`, for any `n ≥ 1`,
with joint probability at least `1 - 3 / n ^ 10`, every `g ∈ localizedGoodSet Q f_star R r`
satisfies
$\|g - f^*\|_{L^2(Q)}^2 + \frac{1}{n} \sum_{i=1}^n \rho_\tau(x_i)
  [(f^*(x_i) - y_i)^2 - (g(x_i) - y_i)^2] \le \mathcal{M}(r)$. -/
theorem reweighted_key_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    (f_star : H) {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hσ_large : κ ^ 2 * R ^ 2 ≤ σ ^ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let M := reweightedMFun 50000 n V_sq σ μ R r
    ∃ E : Set ((Fin n → X) × (Fin n → ℝ)),
      MeasurableSet E ∧
      1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real E ∧
      ∀ xw ∈ E, ∀ g ∈ localizedGoodSet Q f_star R r,
        l2ErrorSq Q g f_star +
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (xw.1 i) *
            ((f_star (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2 -
              (g (xw.1 i) - obsResponse f_star xw.1 xw.2 i) ^ 2) ≤ M := by
  intro τ M
  obtain ⟨E, hE_meas, hE_prob, hE_bound⟩ :=
    reweighted_key_lemma_all_noise hLR hM hφ hw f_star hr hR hn
  set Ψ := RKHS.kernelComplexity μ R r
  have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
  have hσ_nn : 0 ≤ σ := hw.sigma_nonneg
  have hΨ_le_sq : Ψ ≤ σ ^ 2 := by
    have h1 : Ψ ≤ (∑' j : ℕ, μ j) * R ^ 2 :=
      RKHS.kernelComplexity_le_tsum_mul_sq hM.mercer_eigenvalues.nonneg
        hM.mercer_eigenvalues.summable R r
    have h2 : (∑' j : ℕ, μ j) * R ^ 2 ≤ κ ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (hM.tsum_eigenvalues_le_sq_of_isKappaBoundedKernel hκ)
        (sq_nonneg R)
    exact h1.trans (h2.trans hσ_large)
  have hsqrt_le : Real.sqrt Ψ ≤ σ :=
    (Real.sqrt_le_sqrt hΨ_le_sq).trans_eq (Real.sqrt_sq hσ_nn)
  have hΨ_le_mul : Ψ ≤ σ * Real.sqrt Ψ := by
    calc Ψ = Real.sqrt Ψ * Real.sqrt Ψ := (Real.mul_self_sqrt hΨ_nn).symm
      _ ≤ σ * Real.sqrt Ψ := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hA_nn : 0 ≤ V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
  have hM_le : reweightedMFunNew 25000 n V_sq σ μ R r ≤ M := by
    rw [reweightedMFunNew_def]
    dsimp [M]
    rw [reweightedMFun_def]
    have hsum_le : Ψ + σ * Real.sqrt Ψ ≤ 2 * (σ * Real.sqrt Ψ) := by linarith
    have hmul_eq :
        25000 * Real.sqrt (V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) * (2 * (σ * Real.sqrt Ψ)) =
          50000 * Real.sqrt ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) * Ψ) := by
      have hsq : Real.sqrt ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) * Ψ) =
          σ * Real.sqrt (V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) * Real.sqrt Ψ := by
        rw [show σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) =
            σ ^ 2 * (V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) by ring,
          Real.sqrt_mul (mul_nonneg (sq_nonneg σ) hA_nn),
          Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_nn]
      rw [hsq]
      ring
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq hmul_eq
  exact ⟨E, hE_meas, hE_prob, fun xw hxw g hg ↦ (hE_bound xw hxw g hg).trans hM_le⟩

end

end Papers.arxiv_2205_02986
