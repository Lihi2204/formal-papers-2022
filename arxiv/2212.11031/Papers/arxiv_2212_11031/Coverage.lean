module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11031.CredibleRadius
public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.MeanLoss

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Frequentist Coverage of Variational Credible Balls

This module formalizes Section 4, Theorem `t:coverage` (eqs. `def:coverage`, `e:Rn`, and the
bias-to-spread remark following Theorem `t:coverage`), and Appendix A.4 (`sec:proof:coverage`,
eq. `e:Rnzero`) of Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

- **Credible ball membership** (eq. `def:coverage`): `mem_credibleBall_iff` identifies
  `f₀ ∈ C_γ` with `‖varPostMean - f₀‖ ≤ credibleRadius`.
- **Bias-to-spread equivalence** (Section 4 remark & eq. `e:Rnzero`): since `W_n ≤ V_n`, the
  boundedness (`R_n ≲ 1`) and divergence (`R_n → ∞`) regimes of `coverageRatio` coincide with
  those of `B_n / V_n`, and `R_n → ∞` implies `V_n / B_n → 0`.
- **Good coverage (Parts 1 & 2)**: `theorem_coverage_good_of_div_tendsto_zero` proves that
  whenever `R_n / M_n² → 0` for positive factors `M_n`, the `M_n`-inflated variational credible
  ball achieves asymptotic frequentist coverage `1`, combining the deterministic Vivarelli lower
  bound (`credibleRadius_sq_ge_spreadTerm`) with Markov's inequality and Lemma `l:loss`.
  This yields `theorem_coverage_part1_general` (`M_n = 1`, `R_n → 0`) and
  `theorem_coverage_part2_general` (`R_n ≲ 1`, `M_n → ∞`).
- **Bad coverage (Part 3)**: `theorem_coverage_part3_general` proves that when `R_n → ∞`, any
  fixed constant inflation `M > 0` yields asymptotic frequentist coverage `0`, combining the
  triangle inequality split around the population shrinkage `shrinkOp f₀`, Markov's inequality
  on `‖varPostMean - shrinkOp f₀‖²`, and the upper credible radius bound
  (`theorem_radius_upper_event_tendsto`).
- **Bundled frequentist coverage (`t:coverage`)**: `theorem_coverage_general` (for $n$-dependent
  eigenvalues `lam n`) and `theorem_coverage` (fixed-eigenvalue specialization).

## Main declarations

- `Papers.arxiv_2212_11031.mem_credibleBall_iff`
- `Papers.arxiv_2212_11031.bias_div_spread_le_coverageRatio`,
  `Papers.arxiv_2212_11031.coverageRatio_le_bias_div_spread_add_one`,
  `Papers.arxiv_2212_11031.bounded_coverageRatio_iff_bias_div_spread`,
  `Papers.arxiv_2212_11031.tendsto_coverageRatio_atTop_iff_bias_div_spread`,
  `Papers.arxiv_2212_11031.tendsto_spread_div_bias_zero_of_coverageRatio_atTop`
- `Papers.arxiv_2212_11031.theorem_coverage_good_of_div_tendsto_zero`,
  `Papers.arxiv_2212_11031.theorem_coverage_part1_general`,
  `Papers.arxiv_2212_11031.theorem_coverage_part2_general`,
  `Papers.arxiv_2212_11031.theorem_coverage_part3_general`
- `Papers.arxiv_2212_11031.theorem_coverage_general`,
  `Papers.arxiv_2212_11031.theorem_coverage`

## Source correspondence

- Eqs. `def:coverage`, `e:Rn`, Theorem `t:coverage` (Section 4), and Appendix A.4
  (`sec:proof:coverage`, eq. `e:Rnzero`) in `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped Topology

section PrivateHelpers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma measureReal_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} {S : Set Ω} {a : ℝ} (ha : 0 < a)
    (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hS : MeasurableSet S) (hbound : ∀ ω ∈ S, a ≤ f ω) :
    P.real S ≤ (∫ ω, f ω ∂P) / a := by
  rw [le_div_iff₀ ha, mul_comm]
  calc a * P.real S
      = ∫ _ in S, a ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in S, f ω ∂P :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
          hf_int.integrableOn hS hbound
    _ ≤ ∫ ω, f ω ∂P := setIntegral_le_integral hf_int (ae_of_all _ hf_nn)

private lemma measurable_norm_varPostMean_sub [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) (g : Lp ℝ 2 μ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦
      ‖varPostMean b lam σ φ m ω.1 ω.2 - g‖) :=
  (continuous_norm.comp (continuous_sub_right g)).measurable.comp
    (measurable_varPostMean b lam σ hφ_meas n m)

end PrivateHelpers

section CredibleBallAndRatio

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Membership of `f₀_L2` in the variational credible ball `credibleBall` is equivalent to the
norm inequality $\|\hat{f}_m^{\mathrm{v}} - f_0\| \le \rho_n$ (eq. `def:coverage`). -/
theorem mem_credibleBall_iff [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) (f₀_L2 : Lp ℝ 2 μ) :
    f₀_L2 ∈ credibleBall b lam σ φ m x y γ ↔
      ‖varPostMean b lam σ φ m x y - f₀_L2‖ ≤ credibleRadius b lam σ φ m x y γ := by
  rw [credibleBall_def, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]

/-- Lower comparison between the bias-to-spread ratio and the coverage ratio:
$B_n / V_n \le R_n$ whenever $\lambda_j \ge 0$. -/
theorem bias_div_spread_le_coverageRatio (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ) :
    biasTerm b lam σ n m f₀_L2 / spreadTerm lam σ n m ≤
      coverageRatio b lam σ n m f₀_L2 := by
  rw [coverageRatio_def]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (varTerm_nonneg lam σ n m))
    (spreadTerm_nonneg hlam_nn σ n m)

/-- Upper comparison between the coverage ratio and the bias-to-spread ratio (Section 4 remark):
$R_n \le B_n / V_n + 1$ whenever $\lambda_j \ge 0$ and $V_n > 0$. -/
theorem coverageRatio_le_bias_div_spread_add_one (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) (f₀_L2 : Lp ℝ 2 μ)
    (hV_pos : 0 < spreadTerm lam σ n m) :
    coverageRatio b lam σ n m f₀_L2 ≤
      biasTerm b lam σ n m f₀_L2 / spreadTerm lam σ n m + 1 := by
  rw [coverageRatio_def, add_div]
  have hW_le : varTerm lam σ n m / spreadTerm lam σ n m ≤ 1 :=
    (div_le_one hV_pos).mpr (varTerm_le_spreadTerm hlam_nn σ n m)
  linarith

/-- In Theorem `t:coverage` Part 2, boundedness of $R_n$ is equivalent to boundedness of
$B_n / V_n$ (Section 4 remark, line 394). -/
theorem bounded_coverageRatio_iff_bias_div_spread (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j) (σ : ℝ) (m : ℕ → ℕ) (f₀_L2 : Lp ℝ 2 μ)
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n)) :
    (∃ C₀, ∀ᶠ n in atTop, coverageRatio b (lam n) σ n (m n) f₀_L2 ≤ C₀) ↔
      (∃ C₀, ∀ᶠ n in atTop, biasTerm b (lam n) σ n (m n) f₀_L2 /
        spreadTerm (lam n) σ n (m n) ≤ C₀) := by
  constructor
  · rintro ⟨C₀, hC₀⟩
    refine ⟨C₀, hC₀.mono fun n hn ↦ ?_⟩
    exact (bias_div_spread_le_coverageRatio b (hlam_nn n) σ n (m n) f₀_L2).trans hn
  · rintro ⟨C₀, hC₀⟩
    refine ⟨C₀ + 1, ?_⟩
    filter_upwards [hV_pos, hC₀] with n hVn hBn
    linarith [coverageRatio_le_bias_div_spread_add_one b (hlam_nn n) σ n (m n) f₀_L2 hVn]

/-- In Theorem `t:coverage` Part 3, $R_n \to \infty$ is equivalent to $B_n / V_n \to \infty$
(Section 4 remark, line 394, and Appendix A.4, line 725). -/
theorem tendsto_coverageRatio_atTop_iff_bias_div_spread (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j) (σ : ℝ) (m : ℕ → ℕ) (f₀_L2 : Lp ℝ 2 μ)
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n)) :
    Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop atTop ↔
      Tendsto (fun n : ℕ ↦ biasTerm b (lam n) σ n (m n) f₀_L2 /
        spreadTerm (lam n) σ n (m n)) atTop atTop := by
  constructor
  · intro hR
    have hshift : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2 - 1)
        atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hR
    refine tendsto_atTop_mono' atTop ?_ hshift
    filter_upwards [hV_pos] with n hVn
    linarith [coverageRatio_le_bias_div_spread_add_one b (hlam_nn n) σ n (m n) f₀_L2 hVn]
  · intro hB
    exact tendsto_atTop_mono (fun n ↦
      bias_div_spread_le_coverageRatio b (hlam_nn n) σ n (m n) f₀_L2) hB

/-- Under $R_n \to \infty$ and eventually positive $V_n$, the reciprocal bias-to-spread ratio
$V_n / B_n = V_n / \|(\mathrm{id} - F) f_0\|^2$ vanishes (eq. `e:Rnzero`, lines 726–729). -/
theorem tendsto_spread_div_bias_zero_of_coverageRatio_atTop (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j) (σ : ℝ) (m : ℕ → ℕ) (f₀_L2 : Lp ℝ 2 μ)
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n))
    (hR_top : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ spreadTerm (lam n) σ n (m n) / biasTerm b (lam n) σ n (m n) f₀_L2)
      atTop (𝓝 0) := by
  have hB_top :=
    (tendsto_coverageRatio_atTop_iff_bias_div_spread b hlam_nn σ m f₀_L2 hV_pos).mp hR_top
  exact (tendsto_inv_atTop_zero.comp hB_top).congr fun n ↦
    inv_div (biasTerm b (lam n) σ n (m n) f₀_L2) (spreadTerm (lam n) σ n (m n))

end CredibleBallAndRatio

section CoverageTheorems

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Unified good-coverage theorem** for Parts 1 and 2 of Theorem `t:coverage` (Appendix A.4,
lines 717–724): for any eventually positive scaling sequence `M : ℕ → ℝ` satisfying
$R_n / M_n^2 \to 0$, the frequentist coverage probability
$\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le M_n \rho_n)$ tends to $1$. -/
theorem theorem_coverage_good_of_div_tendsto_zero [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n))
    {M : ℕ → ℝ} (hM_pos : ∀ᶠ n in atTop, 0 < M n)
    (hRM : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2 / (M n) ^ 2)
      atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  obtain ⟨K, -, hloss⟩ :=
    lemma_loss_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
      hlam_anti hlam_nn hlam_bdd hσ hm_tendsto
  set c_low : ℝ := credibleRadiusLowerConst σ Cφ γ
  have hc_low_pos : 0 < c_low := credibleRadiusLowerConst_pos hσ hCφ hγ0 hγ1
  have hlower_lim : Tendsto
      (fun n : ℕ ↦ 1 - (K / c_low) * (coverageRatio b (lam n) σ n (m n) f₀_L2 / (M n) ^ 2))
      atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (hRM.const_mul (K / c_low))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hV_pos, hM_pos, hloss] with n hn1 hVn hMn hloss_n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
    let A : Set ((Fin n → X) × (Fin n → ℝ)) :=
      {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
        M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ}
    have hA_meas : MeasurableSet A :=
      measurableSet_le
        (measurable_norm_varPostMean_sub b (lam n) σ hφ_meas n (m n) f₀_L2)
        ((measurable_credibleRadius_uncurry b (hlam_nn n) (hlam_sum n) σ hφ_meas n (m n)
          hγ0).const_mul (M n))
    have ha_pos : 0 < (M n) ^ 2 * c_low * spreadTerm (lam n) σ n (m n) :=
      mul_pos (mul_pos (sq_pos_of_pos hMn) hc_low_pos) hVn
    have hbound : ∀ ω ∈ Aᶜ, (M n) ^ 2 * c_low * spreadTerm (lam n) σ n (m n) ≤
        ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 := fun ω hω ↦ by
      have hgt : M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ <
          ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ := not_le.mp hω
      have hMr_nn : 0 ≤ M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ :=
        mul_nonneg hMn.le (credibleRadius_nonneg b (lam n) σ φ (m n) ω.1 ω.2 γ)
      have hsq : (M n) ^ 2 * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
          ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hMr_nn hgt.le 2
      have hrad : c_low * spreadTerm (lam n) σ n (m n) ≤
          credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 := by
        dsimp only [c_low]; rw [credibleRadiusLowerConst_def]
        exact credibleRadius_sq_ge_spreadTerm b (hlam_nn n) (hlam_sum n) hσ hCφ hφ_bdd hn1 (m n)
          ω.1 ω.2 hγ0 hγ1
      calc (M n) ^ 2 * c_low * spreadTerm (lam n) σ n (m n)
          = (M n) ^ 2 * (c_low * spreadTerm (lam n) σ n (m n)) := by ring
        _ ≤ (M n) ^ 2 * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 :=
            mul_le_mul_of_nonneg_left hrad (sq_nonneg _)
        _ ≤ ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2 := hsq
    have hmarkov := measureReal_le_integral_div ha_pos
      (integrable_norm_sq_varPostMean_sub b (hlam_nn n) σ hφ_meas hφ_bdd hf₀_meas hf₀_bdd
        n (m n) f₀_L2)
      (fun _ ↦ sq_nonneg _) hA_meas.compl hbound
    have hdiv_le :
        (obsMeasure μ σ f₀ n).real Aᶜ ≤
          (K / c_low) * (coverageRatio b (lam n) σ n (m n) f₀_L2 / (M n) ^ 2) := by
      have hstep :
          (∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ^ 2
              ∂(obsMeasure μ σ f₀ n)) /
            ((M n) ^ 2 * c_low * spreadTerm (lam n) σ n (m n)) ≤
          (K * (biasTerm b (lam n) σ n (m n) f₀_L2 + varTerm (lam n) σ n (m n))) /
            ((M n) ^ 2 * c_low * spreadTerm (lam n) σ n (m n)) :=
        div_le_div_of_nonneg_right hloss_n ha_pos.le
      refine hmarkov.trans (hstep.trans_eq ?_)
      rw [coverageRatio_def]
      field_simp [hc_low_pos.ne', hVn.ne', (sq_pos_of_pos hMn).ne']
    have hcompl : (obsMeasure μ σ f₀ n).real Aᶜ = 1 - (obsMeasure μ σ f₀ n).real A :=
      probReal_compl_eq_one_sub hA_meas
    change 1 - (K / c_low) * (coverageRatio b (lam n) σ n (m n) f₀_L2 / (M n) ^ 2) ≤
      (obsMeasure μ σ f₀ n).real A
    linarith
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
    simp

/-- **Theorem `t:coverage`, Part 1** ($n$-dependent eigenvalues): if $R_n \to 0$, then
$\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le \rho_n) \to 1$. -/
theorem theorem_coverage_part1_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n))
    (hR : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  have h := theorem_coverage_good_of_div_tendsto_zero b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
    f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos
    (M := fun _ ↦ (1 : ℝ)) (Eventually.of_forall fun _ ↦ zero_lt_one)
    (by simpa only [one_pow, div_one] using hR)
  simpa only [one_mul] using h

/-- **Theorem `t:coverage`, Part 2** ($n$-dependent eigenvalues): if $R_n \lesssim 1$, then
$\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le M_n \rho_n) \to 1$ for every sequence
$M_n \to \infty$. -/
theorem theorem_coverage_part2_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n))
    (hR_bdd : ∃ C₀, ∀ᶠ n in atTop, coverageRatio b (lam n) σ n (m n) f₀_L2 ≤ C₀)
    {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 1) := by
  obtain ⟨C₀, hC₀⟩ := hR_bdd
  have hM_pos : ∀ᶠ n in atTop, 0 < M n := hM.eventually (eventually_gt_atTop 0)
  have hM_sq_top : Tendsto (fun n : ℕ ↦ (M n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hM
  have hupper_lim : Tendsto (fun n : ℕ ↦ C₀ / (M n) ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hM_sq_top).const_mul C₀
  have hRM : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2 / (M n) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [hV_pos] with n hVn
      have hR_nn : 0 ≤ coverageRatio b (lam n) σ n (m n) f₀_L2 := by
        rw [coverageRatio_def]
        exact div_nonneg
          (add_nonneg (biasTerm_nonneg b (lam n) σ n (m n) f₀_L2) (varTerm_nonneg _ _ _ _))
          hVn.le
      exact div_nonneg hR_nn (sq_nonneg _)
    · filter_upwards [hC₀] with n hCn
      exact div_le_div_of_nonneg_right hCn (sq_nonneg _)
  exact theorem_coverage_good_of_div_tendsto_zero b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
    f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos hM_pos hRM

/-- **Theorem `t:coverage`, Part 3** ($n$-dependent eigenvalues, Appendix A.4, lines 725–745):
if $R_n \to \infty$, then $\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le M \rho_n) \to 0$
for every constant $M > 0$. -/
theorem theorem_coverage_part3_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n))
    (hR_top : Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop atTop)
    {M : ℝ} (hM : 0 < M) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
      atTop (𝓝 0) := by
  have hB_div_V_top :=
    (tendsto_coverageRatio_atTop_iff_bias_div_spread b hlam_nn σ m f₀_L2 hV_pos).mp hR_top
  have hVB_zero :=
    tendsto_spread_div_bias_zero_of_coverageRatio_atTop b hlam_nn σ m f₀_L2 hV_pos hR_top
  have hB_pos : ∀ᶠ n in atTop, 0 < biasTerm b (lam n) σ n (m n) f₀_L2 := by
    filter_upwards [hV_pos, hB_div_V_top.eventually (eventually_gt_atTop 0)] with n hVn hBV
    exact (div_pos_iff_of_pos_right hVn).mp hBV
  obtain ⟨K, hK_pos, hdelta⟩ :=
    expected_norm_sq_varPostMean_sub_shrinkOp_le b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
      f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_bdd hσ hm_tendsto
  set c_up : ℝ := credibleRadiusUpperConst σ γ
  have hrad_up :=
    theorem_radius_upper_event_tendsto b hCφ hφ_meas hφ_ae hφ_bdd hlam_nn hlam_sum hσ hγ0
      hm_tendsto hf₀_meas
  have hsmall : ∀ᶠ n in atTop,
      4 * M ^ 2 * c_up * spreadTerm (lam n) σ n (m n) <
        biasTerm b (lam n) σ n (m n) f₀_L2 := by
    have hmul_zero : Tendsto
        (fun n : ℕ ↦ 4 * M ^ 2 * c_up *
          (spreadTerm (lam n) σ n (m n) / biasTerm b (lam n) σ n (m n) f₀_L2))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hVB_zero.const_mul (4 * M ^ 2 * c_up)
    filter_upwards [hB_pos, hmul_zero.eventually (gt_mem_nhds zero_lt_one)] with n hBn hlt
    have := (mul_lt_mul_iff_of_pos_right hBn).mpr hlt
    rw [one_mul] at this
    calc 4 * M ^ 2 * c_up * spreadTerm (lam n) σ n (m n)
        = 4 * M ^ 2 * c_up * (spreadTerm (lam n) σ n (m n) /
            biasTerm b (lam n) σ n (m n) f₀_L2) *
            biasTerm b (lam n) σ n (m n) f₀_L2 := by field_simp [hBn.ne']
      _ < biasTerm b (lam n) σ n (m n) f₀_L2 := this
  let U : ∀ n : ℕ, Set ((Fin n → X) × (Fin n → ℝ)) := fun n ↦
    {ω | credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
      c_up * spreadTerm (lam n) σ n (m n)}
  have hupper_lim : Tendsto
      (fun n : ℕ ↦ 4 * K * (spreadTerm (lam n) σ n (m n) /
          biasTerm b (lam n) σ n (m n) f₀_L2) +
        (1 - (obsMeasure μ σ f₀ n).real (U n)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self, add_zero, U] using
      (hVB_zero.const_mul (4 * K)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hrad_up)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards with _
    exact measureReal_nonneg
  · filter_upwards [hB_pos, hdelta, hsmall] with n hBn hdelta_n hsmall_n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
      isProbabilityMeasure_obsMeasure μ σ hf₀_meas n
    let Ff₀ : Lp ℝ 2 μ := shrinkOp b (lam n) σ n (m n) f₀_L2
    let E : Set ((Fin n → X) × (Fin n → ℝ)) :=
      {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
        M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ}
    let E₁ : Set ((Fin n → X) × (Fin n → ℝ)) :=
      {ω | ‖f₀_L2 - Ff₀‖ ≤ 2 * ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖}
    let E₂ : Set ((Fin n → X) × (Fin n → ℝ)) :=
      {ω | ‖f₀_L2 - Ff₀‖ ≤ 2 * M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ}
    have hsub : E ⊆ E₁ ∪ E₂ := fun ω hω ↦ by
      have htri : ‖f₀_L2 - Ff₀‖ ≤
          ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ +
            ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ := by
        calc ‖f₀_L2 - Ff₀‖
            = ‖(f₀_L2 - varPostMean b (lam n) σ φ (m n) ω.1 ω.2) +
                (varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀)‖ := by abel_nf
          _ ≤ ‖f₀_L2 - varPostMean b (lam n) σ φ (m n) ω.1 ω.2‖ +
                ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ := norm_add_le _ _
          _ = ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ +
                ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ := by rw [norm_sub_rev]
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : 2 * ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ < ‖f₀_L2 - Ff₀‖ :=
        not_le.mp hnot.1
      have h2 : 2 * M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ < ‖f₀_L2 - Ff₀‖ :=
        not_le.mp hnot.2
      have hω' : ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
          M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ := hω
      linarith
    have hE₁_meas : MeasurableSet E₁ :=
      measurableSet_le measurable_const
        ((measurable_norm_varPostMean_sub b (lam n) σ hφ_meas n (m n) Ff₀).const_mul 2)
    have hE₁_le : (obsMeasure μ σ f₀ n).real E₁ ≤
        4 * K * (spreadTerm (lam n) σ n (m n) / biasTerm b (lam n) σ n (m n) f₀_L2) := by
      have hB4_pos : 0 < biasTerm b (lam n) σ n (m n) f₀_L2 / 4 := by positivity
      have hbd : ∀ ω ∈ E₁, biasTerm b (lam n) σ n (m n) f₀_L2 / 4 ≤
          ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ ^ 2 := fun ω hω ↦ by
        have hsq : ‖f₀_L2 - Ff₀‖ ^ 2 ≤
            (2 * ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hω 2
        rw [norm_sq_sub_shrinkOp_eq_biasTerm b (lam n) σ n (m n) f₀_L2] at hsq
        linarith
      have hmk := measureReal_le_integral_div hB4_pos
        (integrable_norm_sq_varPostMean_sub_shrinkOp b (hlam_nn n) σ hφ_meas hφ_bdd
          hf₀_meas hf₀_bdd n (m n) f₀_L2)
        (fun _ ↦ sq_nonneg _) hE₁_meas hbd
      have hW_le : K * varTerm (lam n) σ n (m n) ≤ K * spreadTerm (lam n) σ n (m n) :=
        mul_le_mul_of_nonneg_left (varTerm_le_spreadTerm (hlam_nn n) σ n (m n)) hK_pos.le
      calc (obsMeasure μ σ f₀ n).real E₁
          ≤ (∫ ω, ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - Ff₀‖ ^ 2
              ∂(obsMeasure μ σ f₀ n)) / (biasTerm b (lam n) σ n (m n) f₀_L2 / 4) := hmk
        _ ≤ (K * spreadTerm (lam n) σ n (m n)) /
              (biasTerm b (lam n) σ n (m n) f₀_L2 / 4) :=
            div_le_div_of_nonneg_right (hdelta_n.trans hW_le) hB4_pos.le
        _ = 4 * K * (spreadTerm (lam n) σ n (m n) / biasTerm b (lam n) σ n (m n) f₀_L2) := by
            ring
    have hE₂_sub : E₂ ⊆ (U n)ᶜ := fun ω hω ↦ by
      have hsq : ‖f₀_L2 - Ff₀‖ ^ 2 ≤
          (2 * M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hω 2
      rw [norm_sq_sub_shrinkOp_eq_biasTerm b (lam n) σ n (m n) f₀_L2] at hsq
      have hlt : 4 * M ^ 2 * (c_up * spreadTerm (lam n) σ n (m n)) <
          4 * M ^ 2 * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 := by linarith
      exact not_le.mpr (lt_of_mul_lt_mul_left hlt (by positivity : 0 ≤ 4 * M ^ 2))
    have hU_meas : MeasurableSet (U n) :=
      measurableSet_le
        ((measurable_credibleRadius_uncurry b (hlam_nn n) (hlam_sum n) σ hφ_meas n (m n)
          hγ0).pow_const 2)
        measurable_const
    have hE₂_le : (obsMeasure μ σ f₀ n).real E₂ ≤ 1 - (obsMeasure μ σ f₀ n).real (U n) := by
      rw [← probReal_compl_eq_one_sub hU_meas]
      exact measureReal_mono hE₂_sub
    calc (obsMeasure μ σ f₀ n).real E
        ≤ (obsMeasure μ σ f₀ n).real (E₁ ∪ E₂) := measureReal_mono hsub
      _ ≤ (obsMeasure μ σ f₀ n).real E₁ + (obsMeasure μ σ f₀ n).real E₂ :=
          measureReal_union_le E₁ E₂
      _ ≤ 4 * K * (spreadTerm (lam n) σ n (m n) / biasTerm b (lam n) σ n (m n) f₀_L2) +
            (1 - (obsMeasure μ σ f₀ n).real (U n)) := add_le_add hE₁_le hE₂_le

/-- **Frequentist coverage (`t:coverage`, $n$-dependent eigenvalues)**: bundles all three
frequentist coverage regimes (Parts 1, 2, 3) for $n$-dependent antitone uniformly bounded summable
eigenvalues $\lambda_{n,j} \ge 0$ with eventually positive spread $V_n$. -/
theorem theorem_coverage_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℕ → ℝ} (hlam_anti : ∀ n, Antitone (lam n))
    (hlam_nn : ∀ n j, 0 ≤ lam n j) (hlam_sum : ∀ n, Summable (lam n))
    (hlam_bdd : ∃ L, ∀ n, lam n 0 ≤ L)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    (hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm (lam n) σ n (m n)) :
    (Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop (𝓝 0) →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
            credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
        atTop (𝓝 1)) ∧
    ((∃ C₀, ∀ᶠ n in atTop, coverageRatio b (lam n) σ n (m n) f₀_L2 ≤ C₀) →
      ∀ (M : ℕ → ℝ), Tendsto M atTop atTop →
        Tendsto
          (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
            {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
              M n * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
          atTop (𝓝 1)) ∧
    (Tendsto (fun n : ℕ ↦ coverageRatio b (lam n) σ n (m n) f₀_L2) atTop atTop →
      ∀ (M : ℝ), 0 < M →
        Tendsto
          (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
            {ω | ‖varPostMean b (lam n) σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
              M * credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ})
          atTop (𝓝 0)) :=
  ⟨fun hR ↦ theorem_coverage_part1_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2
      hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos hR,
    fun hR_bdd _ hM ↦ theorem_coverage_part2_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
      f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hγ1 hm_tendsto hV_pos hR_bdd hM,
    fun hR_top _ hM ↦ theorem_coverage_part3_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd
      f₀_L2 hf₀_ae hlam_anti hlam_nn hlam_sum hlam_bdd hσ hγ0 hm_tendsto hV_pos hR_top hM⟩

/-- **Frequentist coverage (`t:coverage`, fixed eigenvalues)**: under
$m_n^2 n^{-1} \log n \to 0$ and bounded $f_0 \in L^2(\mathcal{X}, \mu)$ for a non-trivial
antitone summable prior spectrum $(\lambda_j)$:
1. if $R_n \to 0$, then $\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le \rho_n) \to 1$;
2. if $R_n \lesssim 1$, then $\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le M_n \rho_n) \to 1$
   for any sequence $M_n \to \infty$;
3. if $R_n \to \infty$, then $\mathrm{P}_0(\|\hat{f}_m^{\mathrm{v}} - f_0\| \le M \rho_n) \to 0$
   for any constant $M > 0$. -/
theorem theorem_coverage [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {f₀ : X → ℝ} {M₀ : ℝ} (hf₀_meas : Measurable f₀) (hf₀_bdd : ∀ x, |f₀ x| ≤ M₀)
    (f₀_L2 : Lp ℝ 2 μ) (hf₀_ae : (f₀_L2 : X → ℝ) =ᵐ[μ] f₀)
    {m : ℕ → ℕ} {lam : ℕ → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (hlam_pos : ∃ j, 0 < lam j)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    (Tendsto (fun n : ℕ ↦ coverageRatio b lam σ n (m n) f₀_L2) atTop (𝓝 0) →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
            credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
        atTop (𝓝 1)) ∧
    ((∃ C₀, ∀ᶠ n in atTop, coverageRatio b lam σ n (m n) f₀_L2 ≤ C₀) →
      ∀ (M : ℕ → ℝ), Tendsto M atTop atTop →
        Tendsto
          (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
            {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
              M n * credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
          atTop (𝓝 1)) ∧
    (Tendsto (fun n : ℕ ↦ coverageRatio b lam σ n (m n) f₀_L2) atTop atTop →
      ∀ (M : ℝ), 0 < M →
        Tendsto
          (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
            {ω | ‖varPostMean b lam σ φ (m n) ω.1 ω.2 - f₀_L2‖ ≤
              M * credibleRadius b lam σ φ (m n) ω.1 ω.2 γ})
          atTop (𝓝 0)) := by
  obtain ⟨j, hj⟩ := hlam_pos
  have hlam0 : 0 < lam 0 := lt_of_lt_of_le hj (hlam_anti (Nat.zero_le j))
  have hV_pos : ∀ᶠ n in atTop, 0 < spreadTerm lam σ n (m n) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ spreadTerm_pos hlam_nn hlam_sum hlam0 hσ hn (m n)
  exact theorem_coverage_general b hCφ hφ_meas hφ_ae hφ_bdd hf₀_meas hf₀_bdd f₀_L2 hf₀_ae
    (fun _ ↦ hlam_anti) (fun _ ↦ hlam_nn) (fun _ ↦ hlam_sum) ⟨lam 0, fun _ ↦ le_rfl⟩
    hσ hγ0 hγ1 hm_tendsto hV_pos

end CoverageTheorems

end Papers.arxiv_2212_11031
