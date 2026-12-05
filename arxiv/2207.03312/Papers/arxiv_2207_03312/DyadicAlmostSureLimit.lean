module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Backhoff-Veraguas, Clara Unterberger,
   "On the specific relative entropy between martingale diffusions on the line",
   arXiv:2207.03312v2, https://arxiv.org/abs/2207.03312, DOI: https://doi.org/10.1214/23-ecp548.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03312.AlmostSureLimit

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import TauCeti.Probability.BrownianMotion.QuadraticVariation
import TauCeti.Probability.Moments.Chebyshev

/-!
# Almost-Sure Pathwise Dyadic Log-Likelihood Limit Against Brownian Motion

This module formalizes Proposition 1 of Julio Backhoff-Veraguas and Clara Unterberger,
*"On the specific relative entropy between martingale diffusions on the line"*
(`arXiv:2207.03312v2`), proving the almost-sure dyadic counterpart to Theorem 1 when the reference
martingale $N^x$ is Brownian motion started at $x$ ($\eta \equiv 1$), together with the general
summable-reciprocal-mesh subsequence extension ($\sum_k n_k^{-1} < \infty$) noted after
Proposition 1:

1. **Borel–Cantelli $L^2$ convergence & Brownian dyadic quadratic variation**:
   - `ae_tendsto_zero_of_summable_integral_sq`,
   - `ae_tendsto_half_sum_lampertiDist_sq_self_canonicalDiffProcess`: almost-sure convergence
     $\beta_k \to \frac{1}{2}$ along any sequence $n_k \ge 1$ with $\sum_k n_k^{-1} < \infty$.
2. **Martingale-increment orthogonality & $L^2$ quadratic-variation error bound**:
   - `integral_sq_sum_quadVar_err_canonicalDiffProcess_le`: exact $O(1/m)$ mean-square bound for
     $\sum_{\ell=1}^m (M_{\ell/m} - M_{(\ell-1)/m})^2 - \int_0^1 \sigma(M_s)^2\,\mathrm{d}s$
     combining the compensated quadratic-variation martingale property with BDG fourth-moment
     increment bounds (`integral_pow_four_sub_canonicalDiffProcess_le`).
   - `ae_tendsto_sum_sq_sub_canonicalDiffProcess`: Borel–Cantelli almost-sure convergence
     $2\delta_k \to \int_0^1 \sigma(M_s)^2\,\mathrm{d}s$.
3. **Proposition 1 (almost-sure dyadic log-likelihood limit)**:
   - `ae_tendsto_subseq_log_jointGridDensity_ratio` and
     `ae_tendsto_dyadic_log_jointGridDensity_ratio`,
   - `ae_tendsto_dyadic_llr_trim_gridSigmaAlg`, `ae_tendsto_dyadic_llr_map_gridEval`,
   - `ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE` (general filtered SDE solutions $M^x, N^x$),
   - `ae_tendsto_dyadic_llr_stdWienerMeasure` ($x = 0$ Wiener-measure form).

## Main declarations

* `Papers.«arxiv-2207.03312».integral_sq_sum_quadVar_err_canonicalDiffProcess_le`,
  `Papers.«arxiv-2207.03312».ae_tendsto_subseq_log_jointGridDensity_ratio`,
  `Papers.«arxiv-2207.03312».ae_tendsto_dyadic_log_jointGridDensity_ratio`,
  `Papers.«arxiv-2207.03312».ae_tendsto_dyadic_llr_trim_gridSigmaAlg`,
  `Papers.«arxiv-2207.03312».ae_tendsto_dyadic_llr_map_gridEval`,
  `Papers.«arxiv-2207.03312».ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE`,
  `Papers.«arxiv-2207.03312».ae_tendsto_dyadic_llr_stdWienerMeasure`.

## Source correspondence

* `arXiv:2207.03312v2` (`Preprint.tex`):
  * Proposition 1 and Equation (3) (ll. 158–164), and summable-mesh remark (l. 166):
    `ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE`,
    `ae_tendsto_dyadic_llr_map_gridEval`, `ae_tendsto_dyadic_llr_trim_gridSigmaAlg`,
    `ae_tendsto_dyadic_log_jointGridDensity_ratio`,
    `ae_tendsto_subseq_log_jointGridDensity_ratio`,
    `ae_tendsto_dyadic_llr_stdWienerMeasure`.
  * Section 4 proof of Proposition 1, Equation (13), and Footnote 2 (ll. 446–480):
    `integral_sq_sum_quadVar_err_canonicalDiffProcess_le`.
-/

public section

namespace Papers.arxiv_2207_03312

open InformationTheory ProbabilityTheory Filter Finset MeasureTheory Set Real
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Borel–Cantelli $L^2$ convergence and measurability helpers -/

section BorelCantelliHelpers

private lemma isRegDiffCoeffPair_const_one_right' {δ L : ℝ} {σ : ℝ → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ) : IsRegDiffCoeffPair δ L σ (fun _ : ℝ ↦ 1) :=
  isRegDiffCoeffPair_iff.mpr ⟨hσ, isBoundedC2Coeff_of_bounds hσ.delta_pos hσ.delta_le_one
    contDiff_const (fun _ ↦ ⟨hσ.delta_lt_one, one_lt_inv_iff₀.mpr ⟨hσ.delta_pos, hσ.delta_lt_one⟩⟩)
    (M₁ := 0) hσ.L_pos (fun _ ↦ by simp) (M₂ := 0) hσ.L_pos (fun _ ↦ by simp)⟩

private lemma lampertiDist_const_one' (a b : ℝ) : lampertiDist (fun _ ↦ 1) a b = |b - a| := by
  simp [lampertiDist_def]

private lemma inv_natCast_mem_Ioc' {m : ℕ} (hm : 1 ≤ m) : (m : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (Nat.cast_pos.mpr hm), inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm)⟩

private lemma gridTime_succ_sub_castSucc {m : ℕ} (hm : 1 ≤ m) (ℓ : Fin m) :
    ((gridTime m ℓ.succ : unitInterval) : ℝ) - ((gridTime m ℓ.castSucc : unitInterval) : ℝ) =
      (m : ℝ)⁻¹ := by
  have hm0 : m ≠ 0 := by omega
  have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [gridTime_coe_of_ne_zero hm0, gridTime_coe_of_ne_zero hm0, Fin.val_succ, Fin.val_castSucc]
  push_cast
  field_simp [hmr]
  ring

private lemma ae_tendsto_zero_of_summable_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ k, Integrable (fun ω ↦ (Z k ω) ^ 2) P)
    (hsum : Summable (fun k ↦ ∫ ω, (Z k ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  have hm_ae (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, |Z k ω| < 1 / ((m + 1 : ℕ) : ℝ) := by
    let ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let s (k : ℕ) : Set Ω := {ω | ε ≤ |Z k ω|}
    have hs_le (k : ℕ) : P (s k) ≤ ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) / ε ^ 2) := by
      have hZnorm : Integrable (fun ω ↦ ‖Z k ω‖ ^ 2) P := by
        simpa only [Real.norm_eq_abs, sq_abs] using hZ k
      have hch := TauCeti.meas_ge_le_integral_norm_sq_div_sq hZnorm hε
      simpa only [Real.norm_eq_abs, sq_abs] using hch
    have hsum_div : Summable (fun k : ℕ ↦ (∫ ω, (Z k ω) ^ 2 ∂P) / ε ^ 2) :=
      hsum.div_const (ε ^ 2)
    have hsum_ne_top : ∑' k, P (s k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg ε)) hsum_div]
      exact ENNReal.ofReal_ne_top
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero (μ := P) hsum_ne_top)
    rw [Filter.mem_limsup_iff_frequently_mem]
    simpa only [Set.mem_ofPred_eq, Filter.not_eventually, not_lt, s, ε] using hω
  filter_upwards [ae_all_iff.mpr hm_ae] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_lt : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
    have hm1 : 1 / ε < ((m + 1 : ℕ) : ℝ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hm1]
  filter_upwards [hω m] with k hk
  rw [Real.dist_eq, sub_zero]
  exact hk.trans hm_lt

private lemma measurableSet_tendsto_real {X : Type*} [MeasurableSpace X]
    {F : ℕ → X → ℝ} {G : X → ℝ} (hF : ∀ k, Measurable (F k)) (hG : Measurable G) :
    MeasurableSet {x : X | Tendsto (fun k ↦ F k x) atTop (𝓝 (G x))} := by
  have heq : {x : X | Tendsto (fun k ↦ F k x) atTop (𝓝 (G x))} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {x : X | |F k x - G x| < ((m + 1 : ℕ) : ℝ)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    constructor
    · intro h m
      exact h _ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun k hk ↦ (hN k hk).trans ?_⟩
      push_cast
      simpa only [one_div] using hm
  rw [heq]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (continuous_abs.measurable.comp ((hF k).sub hG)) measurable_const

private lemma measurable_intervalIntegral_unitPathExtend {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (fun γ : C(unitInterval, ℝ) ↦
      ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal)) :=
  measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (γ : C(unitInterval, ℝ)) ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ))
    (fun n ↦ (show Continuous (fun γ : C(unitInterval, ℝ) ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, f (coordProc (gridTime n k.succ) γ)) by fun_prop).measurable)
    (tendsto_pi_nhds.mpr fun γ ↦ tendsto_riemannSum_unitPathExtend hf γ)

end BorelCantelliHelpers

/-! ### 2. Almost-sure geodesic quadratic variation ($\beta_k \to 1/2$) -/

section GeodesicQuadraticVariationAS

private lemma ae_tendsto_quadraticSum_gluedWienerProcess {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hsum : Summable (fun k ↦ ((n k : ℝ)⁻¹))) :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun k : ℕ ↦ ∑ ℓ : Fin (n k),
        (gluedWienerProcess (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω -
          gluedWienerProcess (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω) ^ 2)
        atTop (𝓝 (1 : ℝ)) := by
  let hB := isPreBrownianReal_gluedWienerProcess
  let g (k : ℕ) (j : Fin (n k + 1)) : ℝ≥0 := unitInterval.toNNReal (gridTime (n k) j)
  have hg_mono (k : ℕ) : Monotone (g k) :=
    fun _ _ hij ↦ NNReal.coe_le_coe.mp (monotone_gridTime (n k) hij)
  have hg_zero (k : ℕ) : g k 0 = 0 := by ext; simp [g]
  have hg_last (k : ℕ) : g k (Fin.last (n k)) = 1 := by
    ext; simp [g, gridTime_apply_last (hn k)]
  have hg_mesh (k : ℕ) (ℓ : Fin (n k)) :
      (g k ℓ.succ : ℝ) - (g k ℓ.castSucc : ℝ) ≤ (n k : ℝ)⁻¹ :=
    (gridTime_succ_sub_castSucc (hn k) ℓ).le
  let Z (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    TauCeti.Probability.quadraticSum gluedWienerProcess (g k) ω - 1
  have hZ_int (k : ℕ) : Integrable (fun ω ↦ (Z k ω) ^ 2) stdWienerInfinitePi :=
    ((hB.memLp_quadraticSum (g k)).sub (memLp_const 1)).integrable_sq
  have hZ_bd (k : ℕ) : ∫ ω, (Z k ω) ^ 2 ∂stdWienerInfinitePi ≤ 2 * (n k : ℝ)⁻¹ := by
    have hle := hB.integral_sq_quadraticSum_sub_le (hg_mono k) (hg_mesh k)
    simpa only [Z, hg_last k, hg_zero k, NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
      using hle
  have hZ_sum : Summable (fun k ↦ ∫ ω, (Z k ω) ^ 2 ∂stdWienerInfinitePi) :=
    (hsum.mul_left 2).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hZ_bd
  filter_upwards [ae_tendsto_zero_of_summable_integral_sq hZ_int hZ_sum] with ω hω
  have hadd := hω.add_const (1 : ℝ)
  simpa only [Z, TauCeti.Probability.quadraticSum_def, g, sub_add_cancel, zero_add] using hadd

private lemma ae_tendsto_half_sum_lampertiDist_sq_self_canonicalDiffProcess
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ)
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hsum : Summable (fun k ↦ ((n k : ℝ)⁻¹))) :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ∑ ℓ : Fin (n k),
        lampertiDist σ
          (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω)
          (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω) ^ 2)
        atTop (𝓝 (1 / 2 : ℝ)) := by
  let b := lampertiReducedDrift 0 σ 0
  let y₀ := lampertiTransform σ 0 x
  have hinv_zero : Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  filter_upwards [ae_tendsto_quadraticSum_gluedWienerProcess hn hsum] with ω hB_lim
  let Y (t : ℝ≥0) : ℝ :=
    pathwiseAdditiveSDESolution b y₀ (fun s ↦ gluedWienerProcess s ω) t
  have hY_sol : SolvesPathwiseAdditiveSDE b y₀ (fun s ↦ gluedWienerProcess s ω) Y :=
    LipschitzWith.solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
      (lipschitzWith_lampertiReducedDrift_zero hσ 0) y₀ (continuous_gluedWienerProcess ω)
  have hbc : Continuous (fun u : ℝ ↦ b (Y u.toNNReal)) :=
    (lipschitzWith_lampertiReducedDrift_zero hσ 0).continuous.comp
      (hY_sol.continuous.comp continuous_real_toNNReal)
  have hY_inc {s t : ℝ≥0} :
      Y t - Y s = (gluedWienerProcess t ω - gluedWienerProcess s ω) +
        ∫ u in (s : ℝ)..(t : ℝ), b (Y u.toNNReal) := by
    have ht := hY_sol.eq_at t
    have hs := hY_sol.eq_at s
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hbc.intervalIntegrable (μ := volume) 0 s) (hbc.intervalIntegrable (μ := volume) s t)
    linarith
  let ΔB (k : ℕ) (ℓ : Fin (n k)) : ℝ :=
    gluedWienerProcess (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω -
      gluedWienerProcess (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω
  let ΔD (k : ℕ) (ℓ : Fin (n k)) : ℝ :=
    ∫ u in ((gridTime (n k) ℓ.castSucc : unitInterval) : ℝ)..
      ((gridTime (n k) ℓ.succ : unitInterval) : ℝ), b (Y u.toNNReal)
  have hΔD_bd (k : ℕ) (ℓ : Fin (n k)) : |ΔD k ℓ| ≤ (L / 2) * (n k : ℝ)⁻¹ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := L / 2)
      (a := ((gridTime (n k) ℓ.castSucc : unitInterval) : ℝ))
      (b := ((gridTime (n k) ℓ.succ : unitInterval) : ℝ))
      (f := fun u : ℝ ↦ b (Y u.toNNReal)) fun u _ ↦ by
        rw [Real.norm_eq_abs]; exact abs_lampertiReducedDrift_zero_le hσ 0 _
    have hpos : |(n k : ℝ)⁻¹| = (n k : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (hn k)))
    rw [Real.norm_eq_abs, gridTime_succ_sub_castSucc (hn k) ℓ, hpos] at h
    exact h
  have hD2_lim : Tendsto (fun k : ℕ ↦ ∑ ℓ : Fin (n k), (ΔD k ℓ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hinv_zero.const_mul (L ^ 2 / 4 : ℝ))
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    refine (Finset.sum_le_sum (g := fun _ : Fin (n k) ↦ ((L / 2) * (n k : ℝ)⁻¹) ^ 2)
      fun ℓ _ ↦ by
        rw [← sq_abs (ΔD k ℓ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔD_bd k ℓ) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnk_pos.ne']
    ring
  have hcross_lim : Tendsto (fun k : ℕ ↦ ∑ ℓ : Fin (n k), ΔB k ℓ * ΔD k ℓ) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦ (∑ ℓ : Fin (n k), ΔB k ℓ * ΔD k ℓ) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun k ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (ΔB k) (ΔD k))
        (by simpa only [mul_zero] using hB_lim.mul hD2_lim)
    have habs_lim : Tendsto (fun k : ℕ ↦ |∑ ℓ : Fin (n k), ΔB k ℓ * ΔD k ℓ|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ by
        simp only [Function.comp_apply, Real.sqrt_sq_eq_abs]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_lim)
  have hsum_eq (k : ℕ) :
      (∑ ℓ : Fin (n k), lampertiDist σ
        (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω)
        (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω) ^ 2) =
        (∑ ℓ : Fin (n k), (ΔB k ℓ) ^ 2) +
          2 * (∑ ℓ : Fin (n k), ΔB k ℓ * ΔD k ℓ) +
          ∑ ℓ : Fin (n k), (ΔD k ℓ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [lampertiDist_eq_abs_lampertiTransform hσ.continuous hσ.pos 0, sq_abs,
      canonicalDiffProcess_apply, canonicalDiffProcess_apply,
      lampertiTransform_lampertiInv hσ, lampertiTransform_lampertiInv hσ]
    change (Y (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) -
      Y (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc))) ^ 2 = _
    rw [hY_inc]
    dsimp only [ΔB, ΔD]
    have hc1 : ((unitInterval.toNNReal (gridTime (n k) ℓ.castSucc) : ℝ≥0) : ℝ) =
        ((gridTime (n k) ℓ.castSucc : unitInterval) : ℝ) := rfl
    have hc2 : ((unitInterval.toNNReal (gridTime (n k) ℓ.succ) : ℝ≥0) : ℝ) =
        ((gridTime (n k) ℓ.succ : unitInterval) : ℝ) := rfl
    rw [hc1, hc2]
    ring
  have htot : Tendsto (fun k : ℕ ↦ ∑ ℓ : Fin (n k), lampertiDist σ
      (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω)
      (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω) ^ 2)
      atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hsum_eq]
    simpa only [mul_zero, add_zero] using (hB_lim.add (hcross_lim.const_mul 2)).add hD2_lim
  simpa only [mul_one] using htot.const_mul (1 / 2 : ℝ)

end GeodesicQuadraticVariationAS

/-! ### 3. Martingale $L^2$ quadratic-variation bound and almost-sure limit ($2\delta_k$) -/

section DiffusionQuadraticVariationAS

private lemma map_coe_nnvolume_Ioc_zero'' (T : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (T : ℝ) = Ioc 0 T := by
    ext s; simp [NNReal.coe_le_coe]
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]

private lemma integrableOn_Ioc_nnvolume_of_cont' {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hint : IntegrableOn (fun s : ℝ ↦ f s.toNNReal) (Ioc (0 : ℝ) (T : ℝ)) volume :=
    (hf.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← map_coe_nnvolume_Ioc_zero''] at hint
  exact (he.integrable_map_iff.mp hint).congr (.of_forall fun s ↦ by simp [Real.toNNReal_coe])

private lemma integral_Ioc_nnvolume_eq_intervalIntegral_zero' {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    (∫ s in Ioc 0 T, f s ∂nnvolume) = ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Ioc 0 T)) (g := fun s : ℝ ↦ f s.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero''] at hmap
  have hcongr : (∫ s : ℝ≥0 in Ioc 0 T, f (s : ℝ).toNNReal ∂nnvolume) =
      ∫ s in Ioc 0 T, f s ∂nnvolume :=
    integral_congr_ae (.of_forall fun s ↦ by simp [Real.toNNReal_coe])
  rw [intervalIntegral.integral_of_le T.coe_nonneg, hmap, hcongr]

private lemma quadVarIncrement_canonicalDiffProcess_props
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ)
    {s t : unitInterval} (hst : s ≤ t) :
    let hm : ∀ u : ℝ≥0, StronglyMeasurable (gluedWienerProcess u) :=
      fun u ↦ (measurable_gluedWienerProcess u).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let s₀ := unitInterval.toNNReal s
    let t₀ := unitInterval.toNNReal t
    let M₀ := canonicalDiffProcess σ x
    let D : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      (M₀ t₀ ω - M₀ s₀ ω) ^ 2 - ∫ u in (s : ℝ)..(t : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2
    StronglyMeasurable[ℱ t₀] D ∧
      MemLp D 2 stdWienerInfinitePi ∧
      stdWienerInfinitePi[D | ℱ s₀] =ᵐ[stdWienerInfinitePi] 0 ∧
      ∫ ω, (D ω) ^ 2 ∂stdWienerInfinitePi ≤
        (2 * (bdgConst 4 + 1) / δ ^ 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  intro hm ℱ s₀ t₀ M₀ D
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let hB : IsFilteredPreBrownianReal ℱ gluedWienerProcess P₀ :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcB : ∀ᵐ ω ∂P₀, Continuous (fun u ↦ gluedWienerProcess u ω) :=
    .of_forall continuous_gluedWienerProcess
  have hsol : SolvesMartingaleDiffSDE ℱ gluedWienerProcess P₀ hB σ x M₀ :=
    solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have hst_nn : s₀ ≤ t₀ := NNReal.coe_le_coe.mp hst
  have hs1 : s₀ ≤ 1 := NNReal.coe_le_coe.mp s.2.2
  have ht1 : t₀ ≤ 1 := NNReal.coe_le_coe.mp t.2.2
  let H₁ : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ if u ≤ 1 then σ (M₀ u ω) else 0
  let H₂ : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ if u ≤ s₀ then σ (M₀ u ω) else 0
  let H₀ : ℝ≥0 → Ω₀ → ℝ := H₁ - H₂
  have hH₁ : BrownianIntegrable ℱ P₀ H₁ := hsol.brownianIntegrable.ite_le_const 1
  have hH₂ : BrownianIntegrable ℱ P₀ H₂ := hsol.brownianIntegrable.ite_le_const s₀
  have hH₀ : BrownianIntegrable ℱ P₀ H₀ := hH₁.sub hH₂
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    { seq := fun r ↦ ℱ (s₀ + r)
      mono' := fun _ _ hr ↦ ℱ.mono (by gcongr)
      le' := fun r ↦ ℱ.le (s₀ + r) }
  let N : ℝ≥0 → Ω₀ → ℝ := fun r ω ↦ M₀ (min (s₀ + r) 1) ω - M₀ s₀ ω
  let A : ℝ≥0 → Ω₀ → ℝ := fun r ω ↦ itoQuadVar H₀ (s₀ + r) ω
  have hN_sa : StronglyAdapted 𝒢 N := fun r ↦
    ((hsol.stronglyAdapted (min (s₀ + r) 1)).mono
      (ℱ.mono (min_le_left (s₀ + r) 1))).sub
      ((hsol.stronglyAdapted s₀).mono (ℱ.mono (le_add_of_nonneg_right r.2)))
  have hA_sa : StronglyAdapted 𝒢 A := fun r ↦
    (isStronglyPredictable_itoQuadVar hH₀.isStronglyPredictable).stronglyAdapted (s₀ + r)
  have hA_eq (r : ℝ≥0) (ω : Ω₀) : A r ω =
      ∫ u in (s₀ : ℝ)..((min (s₀ + r) 1 : ℝ≥0) : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
    let q : ℝ≥0 → ℝ := fun u ↦ (σ (M₀ u ω)) ^ 2
    have hqc : Continuous q := (hσ.continuous.pow 2).comp (continuous_canonicalDiffProcess hσ x ω)
    let b₁ : ℝ≥0 := min (s₀ + r) 1
    have hb₁_le : b₁ ≤ s₀ + r := min_le_left _ _
    have hs_le : s₀ ≤ s₀ + r := le_add_of_nonneg_right r.2
    have hind_congr : ∀ u ∈ Ioc 0 (s₀ + r),
        (H₀ u ω) ^ 2 = (Ioc 0 b₁).indicator q u - (Ioc 0 s₀).indicator q u := fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      have hub₁ : u ∈ Ioc 0 b₁ ↔ u ≤ 1 :=
        ⟨fun h ↦ h.2.trans (min_le_right _ _), fun h ↦ ⟨hu0, le_min hu.2 h⟩⟩
      have hus : u ∈ Ioc 0 s₀ ↔ u ≤ s₀ := ⟨fun h ↦ h.2, fun h ↦ ⟨hu0, h⟩⟩
      by_cases hs' : u ≤ s₀
      · have h1' : u ≤ 1 := hs'.trans hs1
        simp [H₀, H₁, H₂, q, hs', h1', hub₁.mpr h1', hus.mpr hs']
      · by_cases h1' : u ≤ 1
        · simp [H₀, H₁, H₂, q, hs', h1', hub₁.mpr h1', mt hus.mp hs']
        · simp [H₀, H₁, H₂, q, hs', h1', mt hub₁.mp h1', mt hus.mp hs']
    have hint_b₁ : IntegrableOn ((Ioc 0 b₁).indicator q) (Ioc 0 (s₀ + r)) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_cont' hqc (s₀ + r)).indicator measurableSet_Ioc
    have hint_s₀ : IntegrableOn ((Ioc 0 s₀).indicator q) (Ioc 0 (s₀ + r)) nnvolume :=
      (integrableOn_Ioc_nnvolume_of_cont' hqc (s₀ + r)).indicator measurableSet_Ioc
    have heval (b : ℝ≥0) (hb : b ≤ s₀ + r) :
        (∫ u in Ioc 0 (s₀ + r), (Ioc 0 b).indicator q u ∂nnvolume) =
          ∫ u in (0 : ℝ)..(b : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_right hb),
        integral_Ioc_nnvolume_eq_intervalIntegral_zero']
    have hg_int (a c : ℝ) : IntervalIntegrable (fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2)
        volume a c := (hqc.comp continuous_real_toNNReal).intervalIntegrable a c
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 s₀) (hg_int s₀ b₁)
    dsimp only [A]
    rw [itoQuadVar_apply, setIntegral_congr_fun measurableSet_Ioc hind_congr,
      integral_sub hint_b₁ hint_s₀, heval b₁ hb₁_le, heval s₀ hs_le]
    linarith [hadj]
  have hN_ae_eq (r : ℝ≥0) : N r =ᵐ[P₀] hB.itoIntegral H₀ (s₀ + r) := by
    have hm1 : min (s₀ + r) 1 ≤ 1 := min_le_right _ _
    have hms : min (s₀ + r) s₀ = s₀ := min_eq_right (le_add_of_nonneg_right r.2)
    filter_upwards [hsol.ae_eq_itoIntegral hm1, hsol.ae_eq_itoIntegral hs1,
      (hB.itoIntegral_indicator_Iic_indist hcB hsol.brownianIntegrable 1).ae_eq_eval (s₀ + r),
      (hB.itoIntegral_indicator_Iic_indist hcB hsol.brownianIntegrable s₀).ae_eq_eval (s₀ + r),
      (hB.itoIntegral_sub_indist hcB hH₁ hH₂).ae_eq_eval (s₀ + r)] with ω heq1 heqs hi1 his hsub
    dsimp only [N, H₁, H₂, H₀, Pi.sub_apply] at hi1 his hsub ⊢
    rw [heq1, heqs, hsub, hi1, his, hms]; ring
  have hQV_ito := hB.martingale_sq_itoIntegral_sub_itoQuadVar hcB hH₀
  have hQV : Martingale (fun r ω ↦ (N r ω) ^ 2 - A r ω) 𝒢 P₀ := by
    have hsa : StronglyAdapted 𝒢 (fun r ω ↦ (N r ω) ^ 2 - A r ω) :=
      fun r ↦ ((hN_sa r).pow 2).sub (hA_sa r)
    have hae (r : ℝ≥0) : (fun ω ↦ (N r ω) ^ 2 - A r ω) =ᵐ[P₀]
        fun ω ↦ (hB.itoIntegral H₀ (s₀ + r) ω) ^ 2 - itoQuadVar H₀ (s₀ + r) ω :=
      (hN_ae_eq r).mono fun ω hω ↦ by dsimp only [A]; rw [hω]
    exact ⟨hsa, fun r₁ r₂ hr ↦ (condExp_congr_ae (hae r₂)).trans
      ((hQV_ito.condExp_ae_eq (show s₀ + r₁ ≤ s₀ + r₂ by gcongr)).trans (hae r₁).symm)⟩
  let r : ℝ≥0 := t₀ - s₀
  have hsr : s₀ + r = t₀ := add_tsub_cancel_of_le hst_nn
  have hD_eq : D = fun ω ↦ (N r ω) ^ 2 - A r ω := by
    ext ω
    dsimp only [D, N]
    rw [hA_eq r ω, hsr, min_eq_left ht1]; rfl
  have hD_sm : StronglyMeasurable[ℱ t₀] D := by
    rw [hD_eq]
    have hsm : StronglyMeasurable[𝒢 r] (fun ω ↦ (N r ω) ^ 2 - A r ω) :=
      ((hN_sa r).pow 2).sub (hA_sa r)
    have h𝒢r : 𝒢 r = ℱ t₀ := by simp [𝒢, hsr]
    rwa [h𝒢r] at hsm
  have hN0 : ∀ ω, (N 0 ω) ^ 2 - A 0 ω = 0 := fun ω ↦ by
    dsimp only [N]
    rw [hA_eq 0 ω, add_zero, min_eq_left hs1, sub_self, intervalIntegral.integral_same]
    ring
  have hcond : P₀[D | ℱ s₀] =ᵐ[P₀] 0 := by
    have h0r : (0 : ℝ≥0) ≤ r := bot_le
    have hce := hQV.condExp_ae_eq h0r
    have h𝒢0 : 𝒢 0 = ℱ s₀ := by simp [𝒢]
    rw [h𝒢0, ← hD_eq] at hce
    exact hce.trans (.of_forall fun ω ↦ hN0 ω)
  obtain ⟨hint4, hbdg1, hbdg2⟩ := integral_pow_four_sub_canonicalDiffProcess_le hσ x hst
  have hint4' : Integrable (fun ω ↦ (M₀ t₀ ω - M₀ s₀ ω) ^ 4) P₀ :=
    hint4.congr (.of_forall fun ω ↦ by dsimp only; ring)
  have hint4_le : ∫ ω, (M₀ t₀ ω - M₀ s₀ ω) ^ 4 ∂P₀ ≤
      (bdgConst 4 / δ ^ 4) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
    have heq : (∫ ω, (M₀ t₀ ω - M₀ s₀ ω) ^ 4 ∂P₀) = ∫ ω, (M₀ s₀ ω - M₀ t₀ ω) ^ 4 ∂P₀ :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    rw [heq]
    exact hbdg1.trans hbdg2
  let Δ : ℝ := (t : ℝ) - (s : ℝ)
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hst
  have hA_nn (ω : Ω₀) : 0 ≤ A r ω := by
    rw [hA_eq r ω, hsr, min_eq_left ht1]
    exact intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _
  have hA_bdd (ω : Ω₀) : A r ω ≤ Δ / δ ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
      (C := (δ ^ 2)⁻¹) (f := fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2) fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_sq, ← inv_pow]
        exact pow_le_pow_left₀ (hσ.pos _).le (hσ.lt_delta_inv _).le 2
    rw [Real.norm_eq_abs, abs_of_nonneg hΔ0] at h
    have hAe : A r ω = ∫ u in (s : ℝ)..(t : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2 := by
      rw [hA_eq r ω, hsr, min_eq_left ht1]; rfl
    rw [← hAe, abs_of_nonneg (hA_nn ω)] at h
    exact h.trans_eq (by dsimp only [Δ]; ring)
  have hM2_lp : MemLp (fun ω ↦ (M₀ t₀ ω - M₀ s₀ ω) ^ 2) 2 P₀ := by
    refine (memLp_two_iff_integrable_sq
      (((hsol.stronglyAdapted t₀).mono (ℱ.le t₀)).sub
        ((hsol.stronglyAdapted s₀).mono (ℱ.le s₀)) |>.pow 2).aestronglyMeasurable).mpr ?_
    exact hint4'.congr (.of_forall fun ω ↦ by simp only [Pi.pow_apply, Pi.sub_apply]; ring)
  have hA_lp : MemLp (A r) 2 P₀ :=
    MemLp.of_bound ((hA_sa r).mono (𝒢.le r)).aestronglyMeasurable (Δ / δ ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hA_nn ω)]; exact hA_bdd ω)
  have hD_lp : MemLp D 2 P₀ := by
    have hDeq' : D = (fun ω ↦ (M₀ t₀ ω - M₀ s₀ ω) ^ 2) - A r := by
      rw [hD_eq]
      ext ω
      dsimp only [N, Pi.sub_apply]
      rw [hsr, min_eq_left ht1]
    rw [hDeq']
    exact hM2_lp.sub hA_lp
  have hA2_le : ∫ ω, (A r ω) ^ 2 ∂P₀ ≤ (1 / δ ^ 4) * Δ ^ 2 := by
    have h1 : ∫ ω, (A r ω) ^ 2 ∂P₀ ≤ (Δ / δ ^ 2) ^ 2 :=
      (integral_mono hA_lp.integrable_sq (integrable_const ((Δ / δ ^ 2) ^ 2)) fun ω ↦
        pow_le_pow_left₀ (hA_nn ω) (hA_bdd ω) 2).trans_eq (by simp)
    exact h1.trans_eq (by field_simp [hσ.delta_pos.ne'])
  have hD2_le : ∫ ω, (D ω) ^ 2 ∂P₀ ≤ (2 * (bdgConst 4 + 1) / δ ^ 4) * Δ ^ 2 := by
    have hpt : ∀ ω, (D ω) ^ 2 ≤ 2 * (M₀ t₀ ω - M₀ s₀ ω) ^ 4 + 2 * (A r ω) ^ 2 := fun ω ↦ by
      have hDe : D ω = (M₀ t₀ ω - M₀ s₀ ω) ^ 2 - A r ω := by
        rw [hD_eq]; dsimp only [N]; rw [hsr, min_eq_left ht1]
      rw [hDe]
      nlinarith [sq_nonneg ((M₀ t₀ ω - M₀ s₀ ω) ^ 2 + A r ω)]
    have hmono := integral_mono hD_lp.integrable_sq
      (f := fun ω ↦ (D ω) ^ 2)
      (g := fun ω ↦ 2 * (M₀ t₀ ω - M₀ s₀ ω) ^ 4 + 2 * (A r ω) ^ 2)
      ((hint4'.const_mul 2).add (hA_lp.integrable_sq.const_mul 2)) hpt
    rw [integral_add (hint4'.const_mul 2) (hA_lp.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hlin : 2 * ∫ ω, (M₀ t₀ ω - M₀ s₀ ω) ^ 4 ∂P₀ + 2 * ∫ ω, (A r ω) ^ 2 ∂P₀ ≤
        2 * ((bdgConst 4 / δ ^ 4) * Δ ^ 2) + 2 * ((1 / δ ^ 4) * Δ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hint4_le zero_le_two)
        (mul_le_mul_of_nonneg_left hA2_le zero_le_two)
    exact (hmono.trans hlin).trans_eq (by field_simp [hσ.delta_pos.ne'])
  exact ⟨hD_sm, hD_lp, hcond, hD2_le⟩

/-- Exact $O(1/m)$ mean-square bound for the discrete quadratic-variation approximation error of
`canonicalDiffProcess σ x` on the uniform $m$-grid of $[0, 1]$ (`Preprint.tex`, Footnote 2). -/
theorem integral_sq_sum_quadVar_err_canonicalDiffProcess_le
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let M₀ := canonicalDiffProcess σ x
    let E : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω ↦
      (∑ ℓ : Fin m, (M₀ (unitInterval.toNNReal (gridTime m ℓ.succ)) ω -
          M₀ (unitInterval.toNNReal (gridTime m ℓ.castSucc)) ω) ^ 2) -
        ∫ s in (0 : ℝ)..1, (σ (M₀ s.toNNReal ω)) ^ 2
    Integrable (fun ω ↦ (E ω) ^ 2) stdWienerInfinitePi ∧
      ∫ ω, (E ω) ^ 2 ∂stdWienerInfinitePi ≤ (2 * (bdgConst 4 + 1) / δ ^ 4) * (m : ℝ)⁻¹ := by
  intro M₀ E
  let P₀ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let hm_w : ∀ u : ℝ≥0, StronglyMeasurable (gluedWienerProcess u) :=
    fun u ↦ (measurable_gluedWienerProcess u).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm_w
  let D (ℓ : Fin m) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    (M₀ (unitInterval.toNNReal (gridTime m ℓ.succ)) ω -
        M₀ (unitInterval.toNNReal (gridTime m ℓ.castSucc)) ω) ^ 2 -
      ∫ u in ((gridTime m ℓ.castSucc : unitInterval) : ℝ)..
        ((gridTime m ℓ.succ : unitInterval) : ℝ), (σ (M₀ u.toNNReal ω)) ^ 2
  have hprops (ℓ : Fin m) :=
    quadVarIncrement_canonicalDiffProcess_props hσ x (monotone_gridTime m ℓ.castSucc_le_succ)
  have hD_sm (ℓ : Fin m) :
      StronglyMeasurable[ℱ (unitInterval.toNNReal (gridTime m ℓ.succ))] (D ℓ) := (hprops ℓ).1
  have hD_lp (ℓ : Fin m) : MemLp (D ℓ) 2 P₀ := (hprops ℓ).2.1
  have hD_cond (ℓ : Fin m) :
      P₀[D ℓ | ℱ (unitInterval.toNNReal (gridTime m ℓ.castSucc))] =ᵐ[P₀] 0 := (hprops ℓ).2.2.1
  have hD_bd (ℓ : Fin m) : ∫ ω, (D ℓ ω) ^ 2 ∂P₀ ≤
      (2 * (bdgConst 4 + 1) / δ ^ 4) * ((m : ℝ)⁻¹) ^ 2 := by
    simpa only [gridTime_succ_sub_castSucc hm ℓ] using (hprops ℓ).2.2.2
  have hE_eq : E = fun ω ↦ ∑ ℓ : Fin m, D ℓ ω := by
    ext ω
    dsimp only [E, D]
    rw [Finset.sum_sub_distrib]
    congr 1
    let a (k : ℕ) : ℝ := (k : ℝ) / (m : ℝ)
    have hfc : Continuous (fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2) :=
      (hσ.continuous.pow 2).comp
        ((continuous_canonicalDiffProcess hσ x ω).comp continuous_real_toNNReal)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u : ℝ ↦ (σ (M₀ u.toNNReal ω)) ^ 2) (μ := volume) (a := a) (n := m)
      fun k _ ↦ hfc.intervalIntegrable (μ := volume) _ _
    have hm0 : m ≠ 0 := by omega
    have hmr : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [show a 0 = 0 by simp [a], show a m = 1 by simp [a, hmr],
      ← Fin.sum_univ_eq_sum_range] at hadj
    rw [← hadj]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [gridTime_coe_of_ne_zero hm0, gridTime_coe_of_ne_zero hm0, Fin.val_castSucc, Fin.val_succ]
  have hE_lp : MemLp E 2 P₀ := by
    rw [hE_eq]
    simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ fun ℓ _ ↦ hD_lp ℓ
  have horth_lt {i j : Fin m} (hij : i < j) : ∫ ω, D i ω * D j ω ∂P₀ = 0 := by
    have hle_idx : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)
    have hle_t : unitInterval.toNNReal (gridTime m i.succ) ≤
        unitInterval.toNNReal (gridTime m j.castSucc) :=
      NNReal.coe_le_coe.mp (monotone_gridTime m hle_idx)
    have hDi_sm : StronglyMeasurable[ℱ (unitInterval.toNNReal (gridTime m j.castSucc))] (D i) :=
      (hD_sm i).mono (ℱ.mono hle_t)
    have hmul_int : Integrable (D i * D j) P₀ := (hD_lp i).integrable_mul (hD_lp j)
    have hDj_int : Integrable (D j) P₀ := (hD_lp j).integrable one_le_two
    have hpull := condExp_mul_of_stronglyMeasurable_left hDi_sm hmul_int hDj_int
    have hzero : P₀[D i * D j | ℱ (unitInterval.toNNReal (gridTime m j.castSucc))] =ᵐ[P₀] 0 := by
      filter_upwards [hpull, hD_cond j] with ω hp hc
      change P₀[D i * D j | ℱ (unitInterval.toNNReal (gridTime m j.castSucc))] ω = 0
      rw [hp, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]
    rw [show (fun ω ↦ D i ω * D j ω) = D i * D j from rfl,
      ← integral_condExp (ℱ.le (unitInterval.toNNReal (gridTime m j.castSucc))),
      integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero]
  have horth_ne {i j : Fin m} (hne : i ≠ j) : ∫ ω, D i ω * D j ω ∂P₀ = 0 := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact horth_lt hij
    · simpa only [mul_comm] using horth_lt hji
  have hpyth : ∫ ω, (E ω) ^ 2 ∂P₀ = ∑ ℓ : Fin m, ∫ ω, (D ℓ ω) ^ 2 ∂P₀ := by
    have hexp : (fun ω ↦ (E ω) ^ 2) = fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (D i * D j) ω := by
      ext ω
      rw [hE_eq, sq, Finset.sum_mul_sum]
      rfl
    rw [hexp, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hD_lp i).integrable_mul (hD_lp j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hD_lp i).integrable_mul (hD_lp j)]
    simp_rw [Pi.mul_apply]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ horth_ne hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    exact integral_congr_ae (.of_forall fun ω ↦ (sq (D i ω)).symm)
  refine ⟨hE_lp.integrable_sq, ?_⟩
  rw [hpyth]
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (Finset.sum_le_sum fun ℓ _ ↦ hD_bd ℓ).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmr.ne'])

private lemma ae_tendsto_sum_sq_sub_canonicalDiffProcess
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ)
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hsum : Summable (fun k ↦ ((n k : ℝ)⁻¹))) :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun k : ℕ ↦ ∑ ℓ : Fin (n k),
        (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω -
          canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω) ^ 2)
        atTop (𝓝 (∫ s in (0 : ℝ)..1, (σ (canonicalDiffProcess σ x s.toNNReal ω)) ^ 2)) := by
  let Z (k : ℕ) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
    (∑ ℓ : Fin (n k),
      (canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.succ)) ω -
        canonicalDiffProcess σ x (unitInterval.toNNReal (gridTime (n k) ℓ.castSucc)) ω) ^ 2) -
      ∫ s in (0 : ℝ)..1, (σ (canonicalDiffProcess σ x s.toNNReal ω)) ^ 2
  have hZ_int (k : ℕ) : Integrable (fun ω ↦ (Z k ω) ^ 2) stdWienerInfinitePi :=
    (integral_sq_sum_quadVar_err_canonicalDiffProcess_le hσ x (hn k)).1
  have hZ_sum : Summable (fun k ↦ ∫ ω, (Z k ω) ^ 2 ∂stdWienerInfinitePi) :=
    (hsum.mul_left (2 * (bdgConst 4 + 1) / δ ^ 4)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (integral_sq_sum_quadVar_err_canonicalDiffProcess_le hσ x (hn k)).2)
  filter_upwards [ae_tendsto_zero_of_summable_integral_sq hZ_int hZ_sum] with ω hω
  have hadd := hω.add_const (∫ s in (0 : ℝ)..1, (σ (canonicalDiffProcess σ x s.toNNReal ω)) ^ 2)
  rw [zero_add] at hadd
  exact hadd.congr fun k ↦ by dsimp only [Z]; ring

end DiffusionQuadraticVariationAS

/-! ### 4. Proposition 1: almost-sure dyadic (and summable-mesh) log-likelihood limit -/

section PropositionOne

private lemma pointwise_scaled_log_jointGridDensity_ratio_bounds_const_one
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) {x : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {γ : C(unitInterval, ℝ)} (hγ0 : γ 0 = x) :
    let C := densityUpperConst δ L + densityLowerConst δ L
    let base := (1 / (2 * (m : ℝ))) * Real.log (σ (γ 0) / σ (γ 1)) -
      (m : ℝ)⁻¹ * ∑ ℓ : Fin m, Real.log (σ (γ (gridTime m ℓ.succ))) -
      (1 / 2 : ℝ) * ∑ ℓ : Fin m,
        lampertiDist σ (γ (gridTime m ℓ.castSucc)) (γ (gridTime m ℓ.succ)) ^ 2 +
      (1 / 2 : ℝ) * ∑ ℓ : Fin m, (γ (gridTime m ℓ.succ) - γ (gridTime m ℓ.castSucc)) ^ 2
    (-(C / (m : ℝ)) + base ≤
        (m : ℝ)⁻¹ * Real.log (jointGridDensity σ x m (droppedGridEval m γ) /
          jointGridDensity (fun _ ↦ 1) x m (droppedGridEval m γ))) ∧
      (m : ℝ)⁻¹ * Real.log (jointGridDensity σ x m (droppedGridEval m γ) /
          jointGridDensity (fun _ ↦ 1) x m (droppedGridEval m γ)) ≤
        C / (m : ℝ) + base := by
  intro C base
  let η : ℝ → ℝ := fun _ ↦ 1
  have hpair := isRegDiffCoeffPair_const_one_right' hσ
  have hη : IsBoundedC2Coeff δ L η := (isRegDiffCoeffPair_iff.mp hpair).2
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_eq : Real.log (jointGridDensity σ x m (droppedGridEval m γ) /
        jointGridDensity η x m (droppedGridEval m γ)) =
      ∑ ℓ : Fin m, Real.log
        (martingaleTransitionDensity σ (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ)) /
          martingaleTransitionDensity η (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ))) := by
    rw [Real.log_div (jointGridDensity_pos hσ x hm _).ne' (jointGridDensity_pos hη x hm _).ne',
      log_jointGridDensity_droppedGridEval_of_eval_zero hσ hm hγ0,
      log_jointGridDensity_droppedGridEval_of_eval_zero hη hm hγ0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Real.log_div
      (martingaleTransitionDensity_pos hσ (inv_natCast_mem_Ioc' hm) _ _).ne'
      (martingaleTransitionDensity_pos hη (inv_natCast_mem_Ioc' hm) _ _).ne']
  let term (ℓ : Fin m) : ℝ :=
    (1 / 2 : ℝ) * Real.log ((σ (γ (gridTime m ℓ.castSucc)) * η (γ (gridTime m ℓ.succ))) /
        (σ (γ (gridTime m ℓ.succ)) * η (γ (gridTime m ℓ.castSucc)))) -
      Real.log (σ (γ (gridTime m ℓ.succ)) / η (γ (gridTime m ℓ.succ))) -
      lampertiDist σ (γ (gridTime m ℓ.castSucc)) (γ (gridTime m ℓ.succ)) ^ 2 / (2 * (m : ℝ)⁻¹) +
      lampertiDist η (γ (gridTime m ℓ.castSucc)) (γ (gridTime m ℓ.succ)) ^ 2 / (2 * (m : ℝ)⁻¹)
  have hstep (ℓ : Fin m) :=
    log_martingaleTransitionDensity_div_bounds hpair (inv_natCast_mem_Ioc' hm)
      (γ (gridTime m ℓ.castSucc)) (γ (gridTime m ℓ.succ))
  have hsum_lo : ∑ ℓ : Fin m, (-(C * (m : ℝ)⁻¹) + term ℓ) ≤
      ∑ ℓ : Fin m, Real.log
        (martingaleTransitionDensity σ (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ)) /
          martingaleTransitionDensity η (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ))) :=
    Finset.sum_le_sum fun ℓ _ ↦ (hstep ℓ).1
  have hsum_hi : ∑ ℓ : Fin m, Real.log
        (martingaleTransitionDensity σ (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ)) /
          martingaleTransitionDensity η (m : ℝ)⁻¹ (γ (gridTime m ℓ.castSucc))
            (γ (gridTime m ℓ.succ))) ≤
      ∑ ℓ : Fin m, (C * (m : ℝ)⁻¹ + term ℓ) :=
    Finset.sum_le_sum fun ℓ _ ↦ (hstep ℓ).2
  have hsum_term : (m : ℝ)⁻¹ * ∑ ℓ : Fin m, term ℓ = base := by
    have htele := sum_log_coeff_ratio_telescope hσ.ne_zero hη.ne_zero hm γ
    simp only [η, mul_one] at htele
    have h1 : (∑ ℓ : Fin m, term ℓ) =
        (1 / 2 : ℝ) * Real.log (σ (γ 0) / σ (γ 1)) -
          (∑ ℓ : Fin m, Real.log (σ (γ (gridTime m ℓ.succ)))) -
          ((m : ℝ) / 2) * (∑ ℓ : Fin m,
            lampertiDist σ (γ (gridTime m ℓ.castSucc)) (γ (gridTime m ℓ.succ)) ^ 2) +
          ((m : ℝ) / 2) * (∑ ℓ : Fin m,
            (γ (gridTime m ℓ.succ) - γ (gridTime m ℓ.castSucc)) ^ 2) := by
      simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [η, mul_one, div_one, htele, lampertiDist_const_one', sq_abs]
      have hdiv (a : ℝ) : a / (2 * (m : ℝ)⁻¹) = ((m : ℝ) / 2) * a := by
        field_simp [hmr.ne']
      simp_rw [hdiv, ← Finset.mul_sum]
    rw [h1]
    dsimp only [base]
    field_simp [hmr.ne']
  have hsum_c : (m : ℝ)⁻¹ * ∑ _ℓ : Fin m, C * (m : ℝ)⁻¹ = C / (m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmr.ne']
  rw [hlog_eq]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hsum_lo (inv_pos.mpr hmr).le
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add, mul_neg, hsum_c, hsum_term] at hmul
    exact hmul
  · have hmul := mul_le_mul_of_nonneg_left hsum_hi (inv_pos.mpr hmr).le
    rw [Finset.sum_add_distrib, mul_add, hsum_c, hsum_term] at hmul
    exact hmul

/-- General summable-reciprocal-mesh almost-sure log-density-ratio limit under
`canonicalDiffLaw σ x` for any sequence $n_k \ge 1$ with $\sum_k n_k^{-1} < \infty$ (the
generalization noted after Proposition 1 in `Preprint.tex`, line 166, with the summability
condition $\sum n_k^{-1} < \infty$ from Footnote 2). -/
theorem ae_tendsto_subseq_log_jointGridDensity_ratio
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ)
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (hsum : Summable (fun k ↦ ((n k : ℝ)⁻¹))) :
    ∀ᵐ γ ∂(canonicalDiffLaw σ x),
      Tendsto (fun k : ℕ ↦ ((n k : ℝ)⁻¹) *
        Real.log (jointGridDensity σ x (n k) (droppedGridEval (n k) γ) /
          jointGridDensity (fun _ ↦ 1) x (n k) (droppedGridEval (n k) γ)))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2)))) := by
  let η : ℝ → ℝ := fun _ ↦ 1
  let Qx := canonicalDiffLaw σ x
  let M₀ := canonicalDiffProcess σ x
  let f : ℝ → ℝ := fun u ↦ (σ u) ^ 2 - 1 - Real.log ((σ u) ^ 2)
  have hf_c : Continuous f := by
    refine ((hσ.continuous.pow 2).sub continuous_const).sub ?_
    exact (hσ.continuous.pow 2).log fun u ↦ pow_ne_zero 2 (hσ.ne_zero u)
  let F (k : ℕ) (γ : C(unitInterval, ℝ)) : ℝ :=
    ((n k : ℝ)⁻¹) * Real.log (jointGridDensity σ x (n k) (droppedGridEval (n k) γ) /
      jointGridDensity η x (n k) (droppedGridEval (n k) γ))
  let G (γ : C(unitInterval, ℝ)) : ℝ :=
    (1 / 2 : ℝ) * ∫ s : unitInterval, f (coordProc s γ)
  have hF_m (k : ℕ) : Measurable (F k) :=
    measurable_const.mul (Real.measurable_log.comp
      (((measurable_jointGridDensity σ x (n k)).comp (measurable_droppedGridEval (n k))).div
        ((measurable_jointGridDensity η x (n k)).comp (measurable_droppedGridEval (n k)))))
  have hG_eq : G = fun γ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal) := by
    ext γ
    exact congrArg ((1 / 2 : ℝ) * ·)
      (integral_unitInterval_eq_intervalIntegral_unitPathExtend f γ)
  have hG_m : Measurable G := by
    rw [hG_eq]; exact measurable_const.mul (measurable_intervalIntegral_unitPathExtend hf_c)
  have hsol := solvesMartingaleDiffSDE_canonicalDiffProcess hσ x
  have hlaw_eq : Qx = stdWienerInfinitePi.map (aeUnitIntervalRestrict M₀) := by
    rw [← processUnitLaw_def, processUnitLaw_canonicalDiffProcess hσ x]
  have hae_m : AEMeasurable (aeUnitIntervalRestrict M₀) stdWienerInfinitePi :=
    aemeasurable_aeUnitIntervalRestrict (.of_forall (continuous_canonicalDiffProcess hσ x))
      fun t ↦ ((hsol.adapted t).mono ((Filtration.natural _ _).le t) le_rfl).aemeasurable
  change ∀ᵐ γ ∂Qx, Tendsto (fun k ↦ F k γ) atTop (𝓝 (G γ))
  rw [hlaw_eq, MeasureTheory.ae_map_iff hae_m (measurableSet_tendsto_real hF_m hG_m)]
  have hinv_zero : Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hnk_atTop : Tendsto n atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have hev := (hinv_zero.eventually (Iio_mem_nhds
      (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos B)))))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : (n k : ℝ)⁻¹ < ((B + 1 : ℕ) : ℝ)⁻¹ := hN k hk
    have hgt : ((B + 1 : ℕ) : ℝ) < (n k : ℝ) :=
      (inv_lt_inv₀ (Nat.cast_pos.mpr (hn k)) (Nat.cast_pos.mpr (Nat.succ_pos B))).mp hlt
    have hgt' : B + 1 < n k := Nat.cast_lt.mp hgt
    omega
  filter_upwards [ae_tendsto_half_sum_lampertiDist_sq_self_canonicalDiffProcess hσ x hn hsum,
    ae_tendsto_sum_sq_sub_canonicalDiffProcess hσ x hn hsum] with ω hβ_lim hδ_lim
  let γ : C(unitInterval, ℝ) := aeUnitIntervalRestrict M₀ ω
  have hcM : Continuous (fun t ↦ M₀ t ω) := continuous_canonicalDiffProcess hσ x ω
  have hγ_apply (t : unitInterval) : γ t = M₀ (unitInterval.toNNReal t) ω :=
    aeUnitIntervalRestrict_apply_toNNReal hcM t
  have hγ0 : γ 0 = x := by
    rw [hγ_apply 0, unitInterval.toNNReal_zero]
    exact canonicalDiffProcess_zero hσ x ω
  let C := densityUpperConst δ L + densityLowerConst δ L
  let base (k : ℕ) : ℝ :=
    (1 / (2 * (n k : ℝ))) * Real.log (σ (γ 0) / σ (γ 1)) -
      (n k : ℝ)⁻¹ * ∑ ℓ : Fin (n k), Real.log (σ (γ (gridTime (n k) ℓ.succ))) -
      (1 / 2 : ℝ) * ∑ ℓ : Fin (n k),
        lampertiDist σ (γ (gridTime (n k) ℓ.castSucc)) (γ (gridTime (n k) ℓ.succ)) ^ 2 +
      (1 / 2 : ℝ) * ∑ ℓ : Fin (n k), (γ (gridTime (n k) ℓ.succ) - γ (gridTime (n k) ℓ.castSucc)) ^ 2
  have hC_lim : Tendsto (fun k : ℕ ↦ C / (n k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv_zero.const_mul C
  have htele_lim :
      Tendsto (fun k : ℕ ↦ (1 / (2 * (n k : ℝ))) * Real.log (σ (γ 0) / σ (γ 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / (2 * (n k : ℝ))) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ 1 / (2 * (n k : ℝ))) = fun k ↦ (2 : ℝ)⁻¹ * (n k : ℝ)⁻¹ by
        ext k; ring]
      simpa only [mul_zero] using hinv_zero.const_mul (2 : ℝ)⁻¹
    simpa only [zero_mul] using h1.mul tendsto_const_nhds
  have hα_lim :
      Tendsto (fun k : ℕ ↦ (n k : ℝ)⁻¹ * ∑ ℓ : Fin (n k), Real.log (σ (γ (gridTime (n k) ℓ.succ))))
        atTop (𝓝 (∫ s in (0 : ℝ)..1, Real.log (σ (unitPathExtend γ s.toNNReal)))) :=
    (tendsto_riemannSum_unitPathExtend (hσ.continuous.log hσ.ne_zero) γ).comp hnk_atTop
  have hβ_lim' : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ∑ ℓ : Fin (n k),
      lampertiDist σ (γ (gridTime (n k) ℓ.castSucc)) (γ (gridTime (n k) ℓ.succ)) ^ 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    refine hβ_lim.congr fun k ↦ congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    rw [hγ_apply, hγ_apply]
  have hδ_lim' : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ∑ ℓ : Fin (n k),
      (γ (gridTime (n k) ℓ.succ) - γ (gridTime (n k) ℓ.castSucc)) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (σ (unitPathExtend γ s.toNNReal)) ^ 2)) := by
    have hδ_half := hδ_lim.const_mul (1 / 2 : ℝ)
    have hlim_eq : (∫ s in (0 : ℝ)..1, (σ (M₀ s.toNNReal ω)) ^ 2) =
        ∫ s in (0 : ℝ)..1, (σ (unitPathExtend γ s.toNNReal)) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [unitPathExtend_of_le_one γ (Real.toNNReal_le_one.mpr hs.2),
        aeUnitIntervalRestrict_apply_of_continuous hcM]; rfl
    rw [hlim_eq] at hδ_half
    refine hδ_half.congr fun k ↦ congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    rw [hγ_apply, hγ_apply]
  have hG_decomp :
      0 - (∫ s in (0 : ℝ)..1, Real.log (σ (unitPathExtend γ s.toNNReal))) - (1 / 2 : ℝ) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..1, (σ (unitPathExtend γ s.toNNReal)) ^ 2) = G γ := by
    rw [hG_eq]
    have hpt (s : ℝ) : f (unitPathExtend γ s.toNNReal) =
        (σ (unitPathExtend γ s.toNNReal)) ^ 2 - 1 -
          2 * Real.log (σ (unitPathExtend γ s.toNNReal)) := by
      dsimp only [f]; rw [Real.log_pow, Nat.cast_ofNat]
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (σ (unitPathExtend γ s.toNNReal)) ^ 2) volume 0 1 :=
      ((hσ.continuous.pow 2).comp
        ((continuous_unitPathExtend γ).comp continuous_real_toNNReal)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ Real.log (σ (unitPathExtend γ s.toNNReal)))
        volume 0 1 :=
      ((hσ.continuous.log hσ.ne_zero).comp
        ((continuous_unitPathExtend γ).comp continuous_real_toNNReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (f := fun s ↦ (σ (unitPathExtend γ s.toNNReal)) ^ 2 - 1)
        (g := fun s ↦ 2 * Real.log (σ (unitPathExtend γ s.toNNReal)))
        (hi1.sub (intervalIntegrable_const (μ := volume))) (hi2.const_mul 2),
      intervalIntegral.integral_sub (f := fun s ↦ (σ (unitPathExtend γ s.toNNReal)) ^ 2)
        (g := fun _ ↦ (1 : ℝ)) hi1 (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, one_smul]
    ring
  have hbase_lim : Tendsto base atTop (𝓝 (G γ)) := by
    rw [← hG_decomp]
    exact ((htele_lim.sub hα_lim).sub hβ_lim').add hδ_lim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero, zero_add] using hC_lim.neg.add hbase_lim)
    (by simpa only [zero_add] using hC_lim.add hbase_lim)
    (fun k ↦ (pointwise_scaled_log_jointGridDensity_ratio_bounds_const_one hσ (hn k) hγ0).1)
    (fun k ↦ (pointwise_scaled_log_jointGridDensity_ratio_bounds_const_one hσ (hn k) hγ0).2)

/-- Almost-sure dyadic log-density-ratio limit under `canonicalDiffLaw σ x` against Brownian motion
started at `x` ($\eta \equiv 1$): Proposition 1 in dropped-initial Lebesgue density form. -/
theorem ae_tendsto_dyadic_log_jointGridDensity_ratio
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    ∀ᵐ γ ∂(canonicalDiffLaw σ x),
      Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        Real.log (jointGridDensity σ x (2 ^ k) (droppedGridEval (2 ^ k) γ) /
          jointGridDensity (fun _ ↦ 1) x (2 ^ k) (droppedGridEval (2 ^ k) γ)))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2)))) := by
  have hsum : Summable (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹) := by
    have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    exact h.congr fun k ↦ by rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact ae_tendsto_subseq_log_jointGridDensity_ratio hσ x (fun _ ↦ Nat.one_le_two_pow) hsum

/-- Almost-sure dyadic trimmed sub-σ-algebra log-likelihood-ratio limit on `gridSigmaAlg (2 ^ k)`
under `canonicalDiffLaw σ x` against `canonicalDiffLaw (fun _ ↦ 1) x`. -/
theorem ae_tendsto_dyadic_llr_trim_gridSigmaAlg
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw (fun _ ↦ 1) x
    ∀ᵐ γ ∂Qx,
      Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.trim (gridSigmaAlg_le (2 ^ k))) (Px.trim (gridSigmaAlg_le (2 ^ k))) γ)
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2)))) := by
  intro Qx Px
  have hpair := isRegDiffCoeffPair_const_one_right' hσ
  have hae_all : ∀ᵐ γ ∂Qx, ∀ k : ℕ,
      llr (Qx.trim (gridSigmaAlg_le (2 ^ k))) (Px.trim (gridSigmaAlg_le (2 ^ k))) γ =
        Real.log (jointGridDensity σ x (2 ^ k) (droppedGridEval (2 ^ k) γ) /
          jointGridDensity (fun _ ↦ 1) x (2 ^ k) (droppedGridEval (2 ^ k) γ)) :=
    ae_all_iff.mpr fun k ↦ llr_trim_gridSigmaAlg_ae_eq hpair x Nat.one_le_two_pow
  filter_upwards [ae_tendsto_dyadic_log_jointGridDensity_ratio hσ x, hae_all] with γ hlim hγ
  exact hlim.congr fun k ↦ by rw [hγ k]

/-- Almost-sure dyadic `(2 ^ k + 1)`-grid pushforward log-likelihood-ratio limit under
`canonicalDiffLaw σ x` against Brownian motion started at `x` (`canonicalDiffLaw (fun _ ↦ 1) x`). -/
theorem ae_tendsto_dyadic_llr_map_gridEval
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) (x : ℝ) :
    let Qx := canonicalDiffLaw σ x
    let Px := canonicalDiffLaw (fun _ ↦ 1) x
    ∀ᵐ γ ∂Qx,
      Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k))) (gridEval (2 ^ k) γ))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2)))) := by
  intro Qx Px
  have hpair := isRegDiffCoeffPair_const_one_right' hσ
  have hae_all : ∀ᵐ γ ∂Qx, ∀ k : ℕ,
      llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k))) (gridEval (2 ^ k) γ) =
        Real.log (jointGridDensity σ x (2 ^ k) (droppedGridEval (2 ^ k) γ) /
          jointGridDensity (fun _ ↦ 1) x (2 ^ k) (droppedGridEval (2 ^ k) γ)) := by
    rw [ae_all_iff]
    intro k
    have htail : Measurable (Fin.tail : (Fin (2 ^ k + 1) → ℝ) → (Fin (2 ^ k) → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
    have hmeas_eq : MeasurableSet {w : Fin (2 ^ k + 1) → ℝ |
        llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k))) w =
          Real.log (jointGridDensity σ x (2 ^ k) (Fin.tail w) /
            jointGridDensity (fun _ ↦ 1) x (2 ^ k) (Fin.tail w))} :=
      measurableSet_eq_fun (measurable_llr _ _)
        (Real.measurable_log.comp (((measurable_jointGridDensity σ x (2 ^ k)).comp htail).div
          ((measurable_jointGridDensity (fun _ ↦ 1) x (2 ^ k)).comp htail)))
    have hae := (MeasureTheory.ae_map_iff (measurable_gridEval (2 ^ k)).aemeasurable hmeas_eq).mp
      (llr_map_gridEval_ae_eq hpair x Nat.one_le_two_pow)
    exact hae
  filter_upwards [ae_tendsto_dyadic_log_jointGridDensity_ratio hσ x, hae_all] with γ hlim hγ
  exact hlim.congr fun k ↦ by rw [hγ k]

/-- **Proposition 1 (`arXiv:2207.03312v2`, `Preprint.tex`, ll. 158–164)**:
For any strong martingale diffusion solution $M^x$ of $dM^x_t = \sigma(M^x_t)\,\mathrm{d}B_t$
started at $x$ under `IsBoundedC2Coeff δ L σ` and any Brownian motion $N^x$ started at $x$
($\eta \equiv 1$) with path laws `Qx = processUnitLaw S M` and `Px = processUnitLaw S' N`, we have
the almost-sure dyadic log-likelihood limit
$$\lim_{k \to \infty} \frac{1}{2^k} \log \left(
  \frac{d\mathbb{Q}^x}{d\mathbb{P}^x}\Big|_{\mathcal{F}^{2^k}}
  \big(M^x_{\ell \cdot 2^{-k}}\big)_{\ell=0}^{2^k}\right)
  = \frac{1}{2} \int_0^1 \left\{\sigma(M^x_s)^2 - 1 - \log \sigma(M^x_s)^2\right\}\,\mathrm{d}s$$
in both `(2 ^ k + 1)`-tuple grid evaluation form and trimmed sub-σ-algebra `gridSigmaAlg (2 ^ k)`
form. -/
theorem ae_tendsto_dyadic_llr_of_solvesMartingaleDiffSDE
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {ℱ : Filtration ℝ≥0 mΩ} {ℱ' : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {S : Measure Ω} {S' : Measure Ω'}
    {hB : IsFilteredPreBrownianReal ℱ B S} {hB' : IsFilteredPreBrownianReal ℱ' B' S'}
    {δ L : ℝ} {σ : ℝ → ℝ} {x : ℝ} {M : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω' → ℝ}
    (hσ : IsBoundedC2Coeff δ L σ)
    (hM : SolvesMartingaleDiffSDE ℱ B S hB σ x M)
    (hN : SolvesMartingaleDiffSDE ℱ' B' S' hB' (fun _ ↦ 1) x N) :
    let Qx := processUnitLaw S M
    let Px := processUnitLaw S' N
    (∀ᵐ ω ∂S, Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k)))
          (fun ℓ : Fin (2 ^ k + 1) ↦ M (unitInterval.toNNReal (gridTime (2 ^ k) ℓ)) ω))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          ((σ (M s.toNNReal ω)) ^ 2 - 1 - Real.log ((σ (M s.toNNReal ω)) ^ 2))))) ∧
      (∀ᵐ ω ∂S, Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.trim (gridSigmaAlg_le (2 ^ k))) (Px.trim (gridSigmaAlg_le (2 ^ k)))
          (aeUnitIntervalRestrict M ω))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
          ((σ (M s.toNNReal ω)) ^ 2 - 1 - Real.log ((σ (M s.toNNReal ω)) ^ 2))))) := by
  intro Qx Px
  have hη : IsBoundedC2Coeff δ L (fun _ ↦ 1) :=
    (isRegDiffCoeffPair_iff.mp (isRegDiffCoeffPair_const_one_right' hσ)).2
  have hQ : Qx = canonicalDiffLaw σ x := hM.processUnitLaw_eq_canonicalDiffLaw hσ
  have hP : Px = canonicalDiffLaw (fun _ ↦ 1) x := hN.processUnitLaw_eq_canonicalDiffLaw hη
  let f : ℝ → ℝ := fun u ↦ (σ u) ^ 2 - 1 - Real.log ((σ u) ^ 2)
  have hf_c : Continuous f :=
    ((hσ.continuous.pow 2).sub continuous_const).sub
      ((hσ.continuous.pow 2).log fun u ↦ pow_ne_zero 2 (hσ.ne_zero u))
  let G (γ : C(unitInterval, ℝ)) : ℝ :=
    (1 / 2 : ℝ) * ∫ s : unitInterval, f (coordProc s γ)
  have hG_m : Measurable G := by
    have hG_eq : G = fun γ ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, f (unitPathExtend γ s.toNNReal) := by
      ext γ; exact congrArg ((1 / 2 : ℝ) * ·)
        (integral_unitInterval_eq_intervalIntegral_unitPathExtend f γ)
    rw [hG_eq]; exact measurable_const.mul (measurable_intervalIntegral_unitPathExtend hf_c)
  have hae_m : AEMeasurable (aeUnitIntervalRestrict M) S :=
    aemeasurable_aeUnitIntervalRestrict hM.ae_continuous fun t ↦
      ((hM.adapted t).mono (ℱ.le t) le_rfl).aemeasurable
  have hG_eval : ∀ᵐ ω ∂S, G (aeUnitIntervalRestrict M ω) =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, f (M s.toNNReal ω) :=
    hM.ae_continuous.mono fun ω hcω ↦ by
      dsimp only [G]
      rw [integral_unitInterval_eq_intervalIntegral_unitPathExtend f]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [unitPathExtend_of_le_one _ (Real.toNNReal_le_one.mpr hs.2),
        aeUnitIntervalRestrict_apply_of_continuous hcω]; rfl
  constructor
  · have hF_m (k : ℕ) : Measurable (fun γ : C(unitInterval, ℝ) ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k))) (gridEval (2 ^ k) γ)) :=
      measurable_const.mul ((measurable_llr _ _).comp (measurable_gridEval (2 ^ k)))
    have hcan : ∀ᵐ γ ∂(S.map (aeUnitIntervalRestrict M)),
        Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
          llr (Qx.map (gridEval (2 ^ k))) (Px.map (gridEval (2 ^ k))) (gridEval (2 ^ k) γ))
          atTop (𝓝 (G γ)) := by
      have hmap_eq : S.map (aeUnitIntervalRestrict M) = canonicalDiffLaw σ x := by
        rw [← processUnitLaw_def]; exact hQ
      rw [hmap_eq]
      simpa only [hQ, hP] using ae_tendsto_dyadic_llr_map_gridEval hσ x
    have hpull := (MeasureTheory.ae_map_iff hae_m (measurableSet_tendsto_real hF_m hG_m)).mp hcan
    filter_upwards [hpull, hM.ae_continuous, hG_eval] with ω hlim hcω hGω
    rw [hGω] at hlim
    refine hlim.congr fun k ↦ congrArg (((2 ^ k : ℕ) : ℝ)⁻¹ * ·) (congrArg _ ?_)
    ext ℓ
    rw [gridEval_apply, aeUnitIntervalRestrict_apply_toNNReal hcω]
  · have hF_m (k : ℕ) : Measurable (fun γ : C(unitInterval, ℝ) ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Qx.trim (gridSigmaAlg_le (2 ^ k))) (Px.trim (gridSigmaAlg_le (2 ^ k))) γ) :=
      measurable_const.mul ((measurable_llr _ _).mono (gridSigmaAlg_le (2 ^ k)) le_rfl)
    have hcan : ∀ᵐ γ ∂(S.map (aeUnitIntervalRestrict M)),
        Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
          llr (Qx.trim (gridSigmaAlg_le (2 ^ k))) (Px.trim (gridSigmaAlg_le (2 ^ k))) γ)
          atTop (𝓝 (G γ)) := by
      have hmap_eq : S.map (aeUnitIntervalRestrict M) = canonicalDiffLaw σ x := by
        rw [← processUnitLaw_def]; exact hQ
      rw [hmap_eq]
      simpa only [hQ, hP] using ae_tendsto_dyadic_llr_trim_gridSigmaAlg hσ x
    have hpull := (MeasureTheory.ae_map_iff hae_m (measurableSet_tendsto_real hF_m hG_m)).mp hcan
    filter_upwards [hpull, hG_eval] with ω hlim hGω
    rwa [hGω] at hlim

/-- Wiener-measure specialization ($x = 0$, $\eta \equiv 1$, $\mathbb{P}^0 = \mathbb{W}$) of
Proposition 1 on canonical path space `C(unitInterval, ℝ)`. -/
theorem ae_tendsto_dyadic_llr_stdWienerMeasure
    {δ L : ℝ} {σ : ℝ → ℝ} (hσ : IsBoundedC2Coeff δ L σ) :
    let Q₀ := canonicalDiffLaw σ 0
    let W : Measure C(unitInterval, ℝ) := stdWienerMeasure
    (∀ᵐ γ ∂Q₀, Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Q₀.map (gridEval (2 ^ k))) (W.map (gridEval (2 ^ k)))
          (gridEval (2 ^ k) γ))
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2))))) ∧
      (∀ᵐ γ ∂Q₀, Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)⁻¹ *
        llr (Q₀.trim (gridSigmaAlg_le (2 ^ k))) (W.trim (gridSigmaAlg_le (2 ^ k))) γ)
        atTop (𝓝 ((1 / 2 : ℝ) * ∫ s : unitInterval,
          ((σ (coordProc s γ)) ^ 2 - 1 - Real.log ((σ (coordProc s γ)) ^ 2))))) := by
  intro Q₀ W
  refine ⟨?_, ?_⟩
  · simpa only [W, canonicalDiffLaw_const_one_zero] using
      ae_tendsto_dyadic_llr_map_gridEval hσ 0
  · simpa only [W, canonicalDiffLaw_const_one_zero] using
      ae_tendsto_dyadic_llr_trim_gridSigmaAlg hσ 0

end PropositionOne

end

end Papers.arxiv_2207_03312

end
