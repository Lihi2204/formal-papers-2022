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

public import Papers.arxiv_2205_02986.ReweightedKeyLemma

/-!
# High-Probability Upper Bounds for Truncated Importance-Reweighted KRR

This module formalizes the high-probability $L^2(Q)$ prediction error guarantees for the truncated
importance-reweighted kernel ridge regression estimator `reweightedKRR` under second-moment
bounded covariate shift (`IsMomentBoundedLR`), combining convex two-ball localization
(`RKHS.mem_inter_balls_of_convexOn_boundary`) with the empirical-process localization lemmas
(`reweighted_key_lemma`, `reweighted_key_lemma_all_noise`) under standard Lean axioms:

1. **Large-noise regime (`reweightedKRR_upper`)**: when
   `κ ^ 2 * R ^ 2 ≤ σ ^ 2` and `r_crit ^ 2 / 3 ≤ lam * R ^ 2`, `reweightedKRR` satisfies
   `l2ErrorSq Q ... ≤ r_crit ^ 2 + 3 * lam * R ^ 2` with sample probability at least
   `1 - 3 / n ^ 10`.
2. **All-noise regime (`reweightedKRR_all_noise`)**: without any
   lower bound on `σ`, choosing `lam * R ^ 2 = r_crit ^ 2 / 3` yields `l2ErrorSq Q ... ≤ r_crit ^ 2`
   with sample probability at least `1 - 3 / n ^ 10`.
3. **Regular, finite-rank, and polynomial-decay spectra (`reweightedMFun_le_of_regular`,
   `reweightedKRR_regular`, `reweightedKRR_finiteRank`, `reweightedKRR_polyDecay`)**:
   explicit critical inequalities and estimation rates for regular eigenvalue sequences
   (eqs. (23) and (24), `CovariateShift.tex:1406-1417`), rank-`D` kernels, and `α`-polynomially
   decaying Mercer spectra.

## Source correspondence

* `CovariateShift.tex`, Section 3.2 (`ThmReweightedKRR`, `EqnComplexBound`, `EqnTwoInequal`,
  `CorReweightedKRR`, `EqnFiniteReweighted`, `EqnAlphaReweighted`), Section 4.3.1
  (`SecProofThmReweightedKRR`), and Appendix D (`SecGeneralNoise`, `ThmReweightedKRRNew`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-! ### 1. Convex Two-Ball Localization Helpers -/

private lemma reweightedKRR_mem_localizedGoodSet_of_key_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {Q : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ)
    {ρ : X → ℝ} (hρ : ∀ z : X, 0 ≤ ρ z) {τ : ℝ} (hτ : 0 ≤ τ)
    {f_star : H} {R : ℝ} (hR_pos : 0 < R) (hf_star : ‖f_star‖ ≤ R)
    {r_reg M : ℝ} (hr_reg : 0 < r_reg)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ)
    (h_key : ∀ g ∈ localizedGoodSet Q f_star R r_reg,
      l2ErrorSq Q g f_star +
        (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) *
          ((f_star (x i) - obsResponse f_star x w i) ^ 2 -
            (g (x i) - obsResponse f_star x w i) ^ 2) ≤ M)
    (hcase1 : M - r_reg ^ 2 + lam * R ^ 2 < 0)
    (hcase2 : M - 3 * lam * R ^ 2 < 0) :
    reweightedKRR H ρ hρ hτ x (obsResponse f_star x w) hlam ∈
      localizedGoodSet Q f_star R r_reg := by
  set y := obsResponse f_star x w
  set weights : Fin n → ℝ := fun i ↦ truncatedLR ρ τ (x i)
  have hw_nn : ∀ i : Fin n, 0 ≤ weights i := fun i ↦ truncatedLR_nonneg (hρ (x i)) hτ
  set J : H → ℝ := RKHS.weightedKrrObjective H weights x y lam
  have hJ_conv : ConvexOn ℝ Set.univ J :=
    RKHS.convexOn_weightedKrrObjective H weights hw_nn x y hlam.le
  set fhat := reweightedKRR H ρ hρ hτ x y hlam
  have hmin : ∀ f : H, J fhat ≤ J f := fun f ↦
    (isLeast_reweightedKRR H ρ hρ hτ x y hlam).2 ⟨f, rfl⟩
  set p₁ : H → ℝ := fun v ↦ ‖CFC.sqrt hM.targetCovOp v‖
  set p₂ : H → ℝ := fun v ↦ ‖v‖
  have hp₁ : ∀ c : ℝ, 0 ≤ c → ∀ v : H, p₁ (c • v) = c * p₁ v := fun c hc v ↦ by
    dsimp [p₁]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hp₂ : ∀ c : ℝ, 0 ≤ c → ∀ v : H, p₂ (c • v) = c * p₂ v := fun c hc v ↦ by
    dsimp [p₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hloc := RKHS.mem_inter_balls_of_convexOn_boundary hJ_conv hmin hp₁ hp₂ hr_reg
    (by positivity : 0 < 3 * R) fun g hg₁ hg₂ hbdry ↦ by
    have hg_l2 : l2ErrorSq Q g f_star ≤ r_reg ^ 2 := by
      rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq g f_star]
      exact pow_le_pow_left₀ (norm_nonneg _) hg₁ 2
    have hg_mem : g ∈ localizedGoodSet Q f_star R r_reg :=
      mem_localizedGoodSet_iff_le.mpr ⟨hg_l2, hg₂⟩
    have hkey_g := h_key g hg_mem
    have hJ_diff : J f_star - J g =
        (n : ℝ)⁻¹ * ∑ i : Fin n, weights i *
          ((f_star (x i) - y i) ^ 2 - (g (x i) - y i) ^ 2) +
          lam * ‖f_star‖ ^ 2 - lam * ‖g‖ ^ 2 := by
      dsimp [J, weights]
      rw [RKHS.weightedKrrObjective_def, RKHS.weightedKrrObjective_def]
      simp only [Real.norm_eq_abs, sq_abs, mul_sub, Finset.sum_sub_distrib]
      ring
    have hf_star_sq : ‖f_star‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf_star 2
    have hdiff_neg : J f_star - J g < 0 := by
      rcases hbdry with h1 | h2
      · have hl2_eq : l2ErrorSq Q g f_star = r_reg ^ 2 := by
          rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq g f_star]
          exact congrArg (· ^ 2) h1
        have hlam_f : lam * ‖f_star‖ ^ 2 ≤ lam * R ^ 2 :=
          mul_le_mul_of_nonneg_left hf_star_sq hlam.le
        have hlam_g : 0 ≤ lam * ‖g‖ ^ 2 := by positivity
        linarith
      · have hl2_nn : 0 ≤ l2ErrorSq Q g f_star := l2ErrorSq_nonneg Q g f_star
        have hg_norm_ge : 2 * R ≤ ‖g‖ := by
          have htri : ‖g - f_star‖ ≤ ‖g‖ + ‖f_star‖ := norm_sub_le g f_star
          change ‖g - f_star‖ = 3 * R at h2
          linarith
        have hg_sq_ge : 4 * R ^ 2 ≤ ‖g‖ ^ 2 := by nlinarith
        have hlam_diff : lam * ‖f_star‖ ^ 2 - lam * ‖g‖ ^ 2 ≤ -3 * lam * R ^ 2 := by nlinarith
        linarith
    linarith
  refine mem_localizedGoodSet_iff_le.mpr ⟨?_, hloc.2⟩
  rw [← hM.norm_cfcSqrt_targetCovOp_sub_sq fhat f_star]
  exact pow_le_pow_left₀ (norm_nonneg _) hloc.1 2

private lemma reweightedMFun_div_le {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {n : ℕ} (hn : 1 ≤ n)
    {V_sq σ : ℝ} (hV : 0 ≤ V_sq) {μ : ℕ → ℝ} (hμ : RKHS.IsMercerEigenvalueSeq μ)
    (R : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    reweightedMFun c₀ n V_sq σ μ R r₂ / r₂ ≤ reweightedMFun c₀ n V_sq σ μ R r₁ / r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hA_nn : 0 ≤ σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
  have hrew : ∀ r : ℝ, reweightedMFun c₀ n V_sq σ μ R r / r =
      (c₀ * Real.sqrt (σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ))) *
        (Real.sqrt (RKHS.kernelComplexity μ R r) / r) := fun r ↦ by
    rw [reweightedMFun_def, Real.sqrt_mul hA_nn]
    ring
  rw [hrew r₂, hrew r₁]
  exact mul_le_mul_of_nonneg_left
    (RKHS.antitoneOn_sqrt_kernelComplexity_div hμ.nonneg hμ.summable R hr₁ hr₂ hle)
    (by positivity)

private lemma reweightedMFun_le_half_sq_of_bound {n : ℕ} {V_sq σ : ℝ} {μ : ℕ → ℝ} {R r : ℝ}
    (hsq : 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
      RKHS.kernelComplexity μ R r) ≤ (r ^ 2 / 2) ^ 2) :
    reweightedMFun 50000 n V_sq σ μ R r ≤ r ^ 2 / 2 := by
  rw [reweightedMFun_def, (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50000)).symm,
    ← Real.sqrt_mul (by norm_num)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-! ### 2. High-Probability Upper Bounds in the Large-Noise and All-Noise Regimes -/

/-- High-probability $L^2(Q)$ prediction error bound for truncated importance-reweighted KRR in the
large-noise regime: when `κ ^ 2 * R ^ 2 ≤ σ ^ 2`, truncation level
`τ = √(n * V_sq)`, and regularization `r_crit ^ 2 / 3 ≤ lam * R ^ 2` for a critical radius
`r_crit > 0` obeying `reweightedMFun 50000 n V_sq σ μ R r_crit ≤ r_crit ^ 2 / 2`, the estimator
`reweightedKRR` satisfies `l2ErrorSq Q f_hat f_star ≤ r_crit ^ 2 + 3 * lam * R ^ 2` with joint
sample probability at least `1 - 3 / n ^ 10`. -/
theorem reweightedKRR_upper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} {R : ℝ} (hR : 0 ≤ R) (hf_star : ‖f_star‖ ≤ R)
    (hσ_large : κ ^ 2 * R ^ 2 ≤ σ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    {r_crit : ℝ} (hr_crit : 0 < r_crit)
    (hcrit : reweightedMFun 50000 n V_sq σ μ R r_crit ≤ r_crit ^ 2 / 2)
    {lam : ℝ} (hlam : 0 < lam) (hlam_ge : r_crit ^ 2 / 3 ≤ lam * R ^ 2) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real {xw |
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star ≤ r_crit ^ 2 + 3 * lam * R ^ 2} := by
  intro τ
  have hV_nn : 0 ≤ V_sq := (lt_of_lt_of_le zero_lt_one hLR.one_le_moment).le
  have hR_pos : 0 < R := by
    refine hR.lt_of_ne' fun hR0 ↦ ?_
    rw [hR0, zero_pow two_ne_zero, mul_zero] at hlam_ge
    nlinarith [sq_pos_of_pos hr_crit]
  set r_reg : ℝ := Real.sqrt (r_crit ^ 2 + 3 * lam * R ^ 2)
  have hr_reg_sq : r_reg ^ 2 = r_crit ^ 2 + 3 * lam * R ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr_reg_pos : 0 < r_reg := Real.sqrt_pos.mpr (by positivity)
  have hcrit_le_reg : r_crit ≤ r_reg := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [show 0 ≤ 3 * lam * R ^ 2 by positivity]
  have hM_div : reweightedMFun 50000 n V_sq σ μ R r_reg / r_reg ≤ r_crit / 2 := by
    calc reweightedMFun 50000 n V_sq σ μ R r_reg / r_reg
        ≤ reweightedMFun 50000 n V_sq σ μ R r_crit / r_crit :=
          reweightedMFun_div_le (by norm_num) hn hV_nn hM.mercer_eigenvalues R hr_crit hcrit_le_reg
      _ ≤ (r_crit ^ 2 / 2) / r_crit := div_le_div_of_nonneg_right hcrit hr_crit.le
      _ = r_crit / 2 := by field_simp [hr_crit.ne']
  have hM_le : reweightedMFun 50000 n V_sq σ μ R r_reg ≤ r_reg * r_crit / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hM_div hr_reg_pos.le
    rw [div_mul_cancel₀ _ hr_reg_pos.ne'] at hmul
    linarith
  have hcase1 : reweightedMFun 50000 n V_sq σ μ R r_reg - r_reg ^ 2 + lam * R ^ 2 < 0 := by
    have hprod_le : r_reg * r_crit / 2 ≤ r_reg ^ 2 / 2 := by nlinarith
    have hlamR_pos : 0 < lam * R ^ 2 := by positivity
    linarith [sq_pos_of_pos hr_crit]
  have hcase2 : reweightedMFun 50000 n V_sq σ μ R r_reg - 3 * lam * R ^ 2 < 0 := by
    have h3lam_pos : 0 < 3 * lam * R ^ 2 := by positivity
    have hsq_lt : (r_reg * r_crit / 2) ^ 2 < (3 * lam * R ^ 2) ^ 2 := by
      have hsq_eq : (r_reg * r_crit / 2) ^ 2 =
          r_crit ^ 2 * (r_crit ^ 2 + 3 * lam * R ^ 2) / 4 := by
        rw [div_pow, mul_pow, hr_reg_sq]; ring
      have h1 : r_crit ^ 2 ≤ 3 * lam * R ^ 2 := by linarith
      have h2 : r_crit ^ 2 * (r_crit ^ 2 + 3 * lam * R ^ 2) / 4 ≤
          (1 / 2 : ℝ) * (3 * lam * R ^ 2) ^ 2 := by
        nlinarith [sq_nonneg r_crit]
      have h3 : (1 / 2 : ℝ) * (3 * lam * R ^ 2) ^ 2 < (3 * lam * R ^ 2) ^ 2 := by
        nlinarith [sq_pos_of_pos h3lam_pos]
      linarith
    have hlt_prod : r_reg * r_crit / 2 < 3 * lam * R ^ 2 := by
      nlinarith [show 0 ≤ r_reg * r_crit / 2 by positivity]
    linarith
  obtain ⟨E, _hE_meas, hE_prob, hE_bound⟩ :=
    reweighted_key_lemma hLR hM hφ hκ hw f_star hr_reg_pos hR hσ_large hn
  refine hE_prob.trans (measureReal_mono fun xw hxw ↦ ?_)
  have hg := reweightedKRR_mem_localizedGoodSet_of_key_bound hM hLR.hasLR.nonneg_lr
    (Real.sqrt_nonneg ((n : ℝ) * V_sq)) hR_pos hf_star hr_reg_pos hlam xw.1 xw.2
    (hE_bound xw hxw) hcase1 hcase2
  have hl2 := (mem_localizedGoodSet_iff_le.mp hg).1
  simpa only [Set.mem_ofPred_eq, hr_reg_sq] using hl2

/-- High-probability $L^2(Q)$ prediction error bound for truncated importance-reweighted KRR across
all noise levels `σ ≥ 0` (Theorem 5, Appendix D, `CovariateShift.tex:3385-3396`): without any
lower bound on `σ` or kernel bound `κ`, choosing truncation `τ = √(n * V_sq)` and regularization
`lam * R ^ 2 = r_crit ^ 2 / 3` for a positive solution `r_crit > 0` to
`reweightedMFunNew 25000 n V_sq σ μ R r_crit ≤ r_crit ^ 2 / 2` yields
`l2ErrorSq Q f_hat f_star ≤ r_crit ^ 2` with joint sample probability at least `1 - 3 / n ^ 10`. -/
theorem reweightedKRR_all_noise {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} {R : ℝ} (hR : 0 ≤ R) (hf_star : ‖f_star‖ ≤ R)
    {n : ℕ} (hn : 1 ≤ n)
    {r_crit : ℝ} (hr_crit : 0 < r_crit)
    (hcrit : reweightedMFunNew 25000 n V_sq σ μ R r_crit ≤ r_crit ^ 2 / 2)
    {lam : ℝ} (hlam : 0 < lam) (hlam_eq : lam * R ^ 2 = r_crit ^ 2 / 3) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real {xw |
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star ≤ r_crit ^ 2} := by
  intro τ
  have hR_pos : 0 < R := by
    refine hR.lt_of_ne' fun hR0 ↦ ?_
    rw [hR0, zero_pow two_ne_zero, mul_zero] at hlam_eq
    nlinarith [sq_pos_of_pos hr_crit]
  have hr_sq_pos : 0 < r_crit ^ 2 := sq_pos_of_pos hr_crit
  have hcase1 : reweightedMFunNew 25000 n V_sq σ μ R r_crit - r_crit ^ 2 + lam * R ^ 2 < 0 := by
    linarith
  have hcase2 : reweightedMFunNew 25000 n V_sq σ μ R r_crit - 3 * lam * R ^ 2 < 0 := by
    linarith
  obtain ⟨E, _hE_meas, hE_prob, hE_bound⟩ :=
    reweighted_key_lemma_all_noise hLR hM hφ hw f_star hr_crit hR hn
  refine hE_prob.trans (measureReal_mono fun xw hxw ↦ ?_)
  have hg := reweightedKRR_mem_localizedGoodSet_of_key_bound hM hLR.hasLR.nonneg_lr
    (Real.sqrt_nonneg ((n : ℝ) * V_sq)) hR_pos hf_star hr_crit hlam xw.1 xw.2
    (hE_bound xw hxw) hcase1 hcase2
  exact (mem_localizedGoodSet_iff_le.mp hg).1

/-! ### 3. Regular, Finite-Rank, and Polynomially Decaying Mercer Spectra -/

/-- Critical inequality for regular eigenvalue sequences: under `RKHS.IsRegularEigenvalues μ c_reg`,
`RKHS.kernelComplexity μ 1 δ ≤ (1 + c_reg) * (RKHS.criticalDim μ δ : ℝ) * δ ^ 2`, and the
regularized critical condition
`100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 * d(δ) / n ≤ δ ^ 2`
ensures `reweightedMFun 50000 n V_sq σ μ 1 δ ≤ δ ^ 2 / 2`. -/
theorem reweightedMFun_le_of_regular {μ : ℕ → ℝ} {c_reg : ℝ}
    (hreg : RKHS.IsRegularEigenvalues μ c_reg) {n : ℕ} (hn : 1 ≤ n)
    {V_sq σ δ : ℝ} (hV : 0 ≤ V_sq) (hδ : 0 < δ) :
    RKHS.kernelComplexity μ 1 δ ≤ (1 + c_reg) * (RKHS.criticalDim μ δ : ℝ) * δ ^ 2 ∧
      (100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 *
          (RKHS.criticalDim μ δ : ℝ) / n ≤ δ ^ 2 →
        reweightedMFun 50000 n V_sq σ μ 1 δ ≤ δ ^ 2 / 2) := by
  have hcomp := RKHS.kernelComplexity_le_of_regular hreg hδ
  refine ⟨hcomp, fun hcond ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hA_nn : 0 ≤ σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
  refine reweightedMFun_le_half_sq_of_bound ?_
  calc 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
        RKHS.kernelComplexity μ 1 δ)
      ≤ 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
          ((1 + c_reg) * (RKHS.criticalDim μ δ : ℝ) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hA_nn) (by norm_num)
    _ = (1 / 4 : ℝ) * (100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 *
          (RKHS.criticalDim μ δ : ℝ) / (n : ℝ)) * δ ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * δ ^ 2 * δ ^ 2 := by gcongr
    _ = (δ ^ 2 / 2) ^ 2 := by ring

/-- Square-root formulation of the regular-kernel critical inequality. -/
theorem reweightedMFun_le_of_regular_sqrt {μ : ℕ → ℝ} {c_reg : ℝ}
    (hreg : RKHS.IsRegularEigenvalues μ c_reg) {n : ℕ} (hn : 1 ≤ n)
    {V_sq σ δ : ℝ} (hV : 0 ≤ V_sq) (hδ : 0 < δ)
    (hsqrt : Real.sqrt (σ ^ 2 * V_sq * (Real.log n) ^ 3 * (RKHS.criticalDim μ δ : ℝ) / n) ≤
      (100000 * Real.sqrt (1 + c_reg))⁻¹ * δ) :
    reweightedMFun 50000 n V_sq σ μ 1 δ ≤ δ ^ 2 / 2 := by
  have hc_pos : 0 < 1 + c_reg := by linarith [hreg.const_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have harg_nn : 0 ≤ σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 * (RKHS.criticalDim μ δ : ℝ) / n := by
    positivity
  have hsq : σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 * (RKHS.criticalDim μ δ : ℝ) / n ≤
      ((100000 * Real.sqrt (1 + c_reg))⁻¹ * δ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt harg_nn] at hpow
  have hcond : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 *
      (RKHS.criticalDim μ δ : ℝ) / n ≤ δ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 100000 ^ 2 * (1 + c_reg) by positivity)
    have hrhs : 100000 ^ 2 * (1 + c_reg) * ((100000 * Real.sqrt (1 + c_reg))⁻¹ * δ) ^ 2 =
        δ ^ 2 := by
      rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hc_pos.le]
      field_simp [hc_pos.ne']
    exact (hmul.trans_eq hrhs).trans_eq' (by ring)
  exact (reweightedMFun_le_of_regular hreg hn hV hδ).2 hcond

/-- Regular-kernel specialization of `reweightedKRR_upper` at radius `R = 1`
(eqs. (23) and (24), `CovariateShift.tex:1406-1417`): whenever `RKHS.IsRegularEigenvalues μ c_reg`
and `100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 * d(r_crit) / n ≤ r_crit ^ 2`,
any regularization `r_crit ^ 2 / 3 ≤ lam` achieves `l2ErrorSq Q f_hat f_star ≤ r_crit ^ 2 + 3 * lam`
with joint sample probability at least `1 - 3 / n ^ 10`. -/
theorem reweightedKRR_regular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {c_reg : ℝ} (hreg : RKHS.IsRegularEigenvalues μ c_reg)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} (hf_star : ‖f_star‖ ≤ 1)
    (hσ_large : κ ^ 2 ≤ σ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    {r_crit : ℝ} (hr_crit : 0 < r_crit)
    (hcrit : 100000 ^ 2 * (1 + c_reg) * σ ^ 2 * V_sq * (Real.log n) ^ 3 *
      (RKHS.criticalDim μ r_crit : ℝ) / n ≤ r_crit ^ 2)
    {lam : ℝ} (hlam : 0 < lam) (hlam_ge : r_crit ^ 2 / 3 ≤ lam) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real {xw |
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star ≤ r_crit ^ 2 + 3 * lam} := by
  intro τ
  have hV_nn : 0 ≤ V_sq := (lt_of_lt_of_le zero_lt_one hLR.one_le_moment).le
  have hm_le := (reweightedMFun_le_of_regular hreg hn hV_nn hr_crit).2 hcrit
  have hup := reweightedKRR_upper hLR hM hφ hκ hw zero_le_one hf_star (by simpa using hσ_large)
    hn hr_crit hm_le hlam (by simpa using hlam_ge)
  simpa only [one_pow, mul_one] using hup

/-- High-probability $L^2(Q)$ rate `2 * 100000 ^ 2 * (D * V_sq * (Real.log n) ^ 3 * σ ^ 2 / n)`
for truncated importance-reweighted KRR on a finite-rank Mercer kernel (`μ j = 0` for `D ≤ j`)
with `‖f_star‖ ≤ 1`. -/
theorem reweightedKRR_finiteRank {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {D : ℕ} (hD_pos : 1 ≤ D) (hD : ∀ j : ℕ, D ≤ j → μ j = 0)
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} (hf_star : ‖f_star‖ ≤ 1)
    (hσ_large : κ ^ 2 ≤ σ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hlam_eq : lam = (100000 ^ 2 / 3 : ℝ) * ((D : ℝ) * V_sq * (Real.log n) ^ 3 * σ ^ 2 / n)) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real {xw |
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
        2 * 100000 ^ 2 * ((D : ℝ) * V_sq * (Real.log n) ^ 3 * σ ^ 2 / n)} := by
  intro τ
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  set r_crit : ℝ := Real.sqrt (3 * lam)
  have hr_crit : 0 < r_crit := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r_crit ^ 2 = 3 * lam := Real.sq_sqrt (by positivity)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hV_nn : 0 ≤ V_sq := (lt_of_lt_of_le zero_lt_one hLR.one_le_moment).le
  have hA_nn : 0 ≤ σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by positivity
  have hcomp : RKHS.kernelComplexity μ 1 r_crit ≤ (D : ℝ) * r_crit ^ 2 :=
    RKHS.kernelComplexity_le_of_finiteRank hD 1 r_crit
  have hcrit_eq : σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) =
      r_crit ^ 2 / (100000 ^ 2 * (D : ℝ)) := by
    rw [hr_sq, hlam_eq]
    field_simp [hD_pos_r.ne']
  have hcrit : reweightedMFun 50000 n V_sq σ μ 1 r_crit ≤ r_crit ^ 2 / 2 := by
    refine reweightedMFun_le_half_sq_of_bound ?_
    calc 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
          RKHS.kernelComplexity μ 1 r_crit)
        ≤ 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
            ((D : ℝ) * r_crit ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hA_nn) (by norm_num)
      _ = 50000 ^ 2 * ((r_crit ^ 2 / (100000 ^ 2 * (D : ℝ))) * ((D : ℝ) * r_crit ^ 2)) := by
          rw [hcrit_eq]
      _ = (r_crit ^ 2 / 2) ^ 2 := by field_simp [hD_pos_r.ne']; ring
  have hbound_eq : r_crit ^ 2 + 3 * lam * 1 ^ 2 =
      2 * 100000 ^ 2 * ((D : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 3 * σ ^ 2 / (n : ℝ)) := by
    rw [hr_sq, hlam_eq]; ring
  have hup := reweightedKRR_upper hLR hM hφ hκ hw zero_le_one hf_star
    (by simpa using hσ_large) hn hr_crit hcrit hlam (by rw [hr_sq]; linarith)
  simpa only [hbound_eq] using hup

/-- High-probability $L^2(Q)$ rate `(V_sq * (Real.log n) ^ 3 * σ ^ 2 / n) ^ (2 * α / (2 * α + 1))`
for truncated importance-reweighted KRR under `α`-polynomial Mercer eigenvalue decay
`μ j ≤ c₀ * (j + 1) ^ (-(2 * α))` (`1 / 2 < α`, `0 < c₀`) and `‖f_star‖ ≤ 1`. -/
theorem reweightedKRR_polyDecay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {α c₀ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀)
    (hdecay : ∀ j : ℕ, μ j ≤ c₀ * ((j + 1 : ℝ) ^ (-(2 * α))))
    {κ : ℝ} (hκ : IsKappaBoundedKernel H κ)
    {κ_w : Kernel X ℝ} [IsMarkovKernel κ_w] {σ : ℝ} (hw : IsSubgaussianNoiseKernel κ_w σ)
    {f_star : H} (hf_star : ‖f_star‖ ≤ 1)
    (hσ_large : κ ^ 2 ≤ σ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (hlam_eq : lam =
      ((50000 ^ 2 * 4 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) ^ (2 * α / (2 * α + 1)) / 3) *
        (V_sq * (Real.log n) ^ 3 * σ ^ 2 / n) ^ (2 * α / (2 * α + 1))) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    1 - 3 / (n : ℝ) ^ 10 ≤ (sampleMeasure P κ_w n).real {xw |
      l2ErrorSq Q (reweightedKRR H ρ hLR.hasLR.nonneg_lr (τ := τ) (Real.sqrt_nonneg _) xw.1
        (obsResponse f_star xw.1 xw.2) hlam) f_star ≤
        2 * (50000 ^ 2 * 4 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))) ^
          (2 * α / (2 * α + 1)) *
          (V_sq * (Real.log n) ^ 3 * σ ^ 2 / n) ^ (2 * α / (2 * α + 1))} := by
  intro τ
  have hα_pos : 0 < α := by linarith
  have h2α_pos : 0 < 2 * α := by linarith
  have h2α1_pos : 0 < 2 * α + 1 := by linarith
  have hp_pos : 0 < 2 * α - 1 := by linarith
  have hexp_ne : (2 * α / (2 * α + 1) : ℝ) ≠ 0 := div_ne_zero h2α_pos.ne' h2α1_pos.ne'
  set A : ℝ := V_sq * (Real.log (n : ℝ)) ^ 3 * σ ^ 2 / (n : ℝ)
  set C_poly : ℝ := (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))
  set K_c : ℝ := 50000 ^ 2 * 4 * (2 + (2 * α - 1)⁻¹) * c₀ ^ (1 / (2 * α))
  have hC_poly_pos : 0 < C_poly := by dsimp [C_poly]; positivity
  have hK_c_eq : K_c = 50000 ^ 2 * 4 * C_poly := by dsimp [K_c, C_poly]; ring
  have hK_c_pos : 0 < K_c := by rw [hK_c_eq]; positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hA_pos : 0 < A := by
    rcases (show 0 ≤ A by dsimp [A]; positivity).eq_or_lt with hA0 | hA_lt
    · exfalso
      rw [← hA0, Real.zero_rpow hexp_ne, mul_zero] at hlam_eq
      linarith
    · exact hA_lt
  set r_crit : ℝ := Real.sqrt (3 * lam)
  have hr_crit : 0 < r_crit := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r_crit ^ 2 = 3 * lam := Real.sq_sqrt (by positivity)
  have hr_sq_rpow : r_crit ^ 2 = (K_c * A) ^ (2 * α / (2 * α + 1)) := by
    rw [hr_sq, hlam_eq]
    calc 3 * ((K_c ^ (2 * α / (2 * α + 1)) / 3) * A ^ (2 * α / (2 * α + 1)))
        = K_c ^ (2 * α / (2 * α + 1)) * A ^ (2 * α / (2 * α + 1)) := by ring
      _ = (K_c * A) ^ (2 * α / (2 * α + 1)) := (Real.mul_rpow hK_c_pos.le hA_pos.le).symm
  have hr_rpow : r_crit = (K_c * A) ^ (α / (2 * α + 1)) := by
    dsimp [r_crit]
    rw [← hr_sq, hr_sq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_pos hK_c_pos hA_pos).le]
    congr 1; field_simp [h2α1_pos.ne']
  have hKA_eq : K_c * A = r_crit ^ ((2 * α + 1) / α) := by
    rw [hr_rpow, ← Real.rpow_mul (mul_pos hK_c_pos hA_pos).le,
      show (α / (2 * α + 1)) * ((2 * α + 1) / α) = 1 by field_simp [hα_pos.ne', h2α1_pos.ne'],
      Real.rpow_one]
  have hcomp : RKHS.kernelComplexity μ 1 r_crit ≤ C_poly * r_crit ^ (2 - 1 / α) :=
    RKHS.kernelComplexity_le_of_poly_decay hα hc₀ hr_crit hM.mercer_eigenvalues.nonneg hdecay
  have hcrit : reweightedMFun 50000 n V_sq σ μ 1 r_crit ≤ r_crit ^ 2 / 2 := by
    refine reweightedMFun_le_half_sq_of_bound ?_
    calc 50000 ^ 2 * ((σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) *
          RKHS.kernelComplexity μ 1 r_crit)
        ≤ 50000 ^ 2 * (A * (C_poly * r_crit ^ (2 - 1 / α))) := by
          rw [show σ ^ 2 * V_sq * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) = A by dsimp [A]; ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hA_pos.le) (by norm_num)
      _ = (1 / 4 : ℝ) * (K_c * A) * r_crit ^ (2 - 1 / α) := by rw [hK_c_eq]; ring
      _ = (1 / 4 : ℝ) * (r_crit ^ ((2 * α + 1) / α) * r_crit ^ (2 - 1 / α)) := by
          rw [hKA_eq]; ring
      _ = (1 / 4 : ℝ) * r_crit ^ (4 : ℝ) := by
          rw [← Real.rpow_add hr_crit]
          congr 2; field_simp [hα_pos.ne']; ring
      _ = (r_crit ^ 2 / 2) ^ 2 := by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hbound_eq : r_crit ^ 2 + 3 * lam * 1 ^ 2 =
      2 * K_c ^ (2 * α / (2 * α + 1)) * A ^ (2 * α / (2 * α + 1)) := by
    rw [hr_sq, hlam_eq]; ring
  have hup := reweightedKRR_upper hLR hM hφ hκ hw zero_le_one hf_star
    (by simpa using hσ_large) hn hr_crit hcrit hlam (by rw [hr_sq]; linarith)
  simpa only [hbound_eq] using hup

end

end Papers.arxiv_2205_02986
