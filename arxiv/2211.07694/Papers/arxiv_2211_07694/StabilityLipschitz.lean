module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.CompatibilityOptimality
public import Papers.arxiv_2211_07694.Equivalence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein Lipschitz Continuity of Spectral and Worst-Case Spectral Risk Measures

This module formalizes the second half of Section 6 (Lemma 31 and Proposition 32) of
Ennaji–Mérigot–Nenna–Pass, establishing `p`-Wasserstein Lipschitz continuity of univariate spectral
risk measures (`1 ≤ p ≤ ∞`) and marginal `ℓ^p`-Wasserstein Lipschitz continuity of worst-case
spectral risk measures for weakly compatible coordinate-monotone one-dimensional outputs under
standard Lean axioms, together with an explicit counterexample to the missing inner exponent `p` in
the displayed formula of Proposition 32 in `arXiv:2211.07694v1`.

## Main declarations

* `Papers.«arxiv-2211.07694».abs_spectralRiskMeasure_sub_le_wasserstein_of_aemeasurable` and
  `Papers.«arxiv-2211.07694».abs_spectralRiskMeasure_sub_le_wasserstein`: Lemma 31
  (`\label{lem:R-lipschitz}`), proving `|R_α(μ) - R_α(ν)| ≤ M * W_p(μ, ν)` for all `1 ≤ p ≤ ∞`.
* `Papers.«arxiv-2211.07694».counterexample_prop32_missing_inner_exponent`: explicit genuine
  counterexample (`d = 1`, `p = 2`, `b(x) = x_0`, `α = 1`, `μ_0 = δ_0`, `ν_0 = δ_4`) showing that
  the unexponentiated sum `M K (∑_i W_p(μ_i, ν_i))^{1/p}` in eq. (18) of `arXiv:2211.07694v1` gives
  `2` while `|max R_α(b_# γ) - max R_α(b_# γ̃)| = 4`.
* `Papers.«arxiv-2211.07694».abs_maxSpectralRisk_sub_le_wasserstein_piLp` and
  `Papers.«arxiv-2211.07694».abs_maxSpectralRisk_sub_le_wasserstein_lp`: sharp repaired
  Proposition 32 (`\label{prop:continiuty}`) proving
  `|maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤ M * K * (∑ i, W_p(μ_i, ν_i)^p)^{1/p}` for all
  `1 ≤ p < ∞`, matching line 862 of the authors' proof.
* `Papers.«arxiv-2211.07694».abs_maxSpectralRisk_sub_le_wasserstein_one`: specialization to `p = 1`,
  where `M * K * ∑ i, W_1(μ_i, ν_i)` coincides with eq. (18) verbatim.

## Source correspondence

* Section 6 (`\label{lem:R-lipschitz}`, Lemma 31):
  `abs_spectralRiskMeasure_sub_le_wasserstein_of_aemeasurable`,
  `abs_spectralRiskMeasure_sub_le_wasserstein`.
* Section 6 (`\label{prop:continiuty}`, Proposition 32):
  `counterexample_prop32_missing_inner_exponent`,
  `abs_maxSpectralRisk_sub_le_wasserstein_piLp`,
  `abs_maxSpectralRisk_sub_le_wasserstein_lp`,
  `abs_maxSpectralRisk_sub_le_wasserstein_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Lemma 31: Wasserstein Lipschitz Continuity of Univariate Spectral Risk Measures -/

private lemma integrable_quantile_restrict_Ioo {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) :
    Integrable ρ.quantile (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmap := Measure.map_quantile_volume_Ioo ρ
  have h_aesm : AEStronglyMeasurable id
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map ρ.quantile) := by
    rw [hmap]; exact hρ.aestronglyMeasurable
  exact (integrable_map_measure h_aesm (Measure.measurable_quantile ρ).aemeasurable).mp
    (by rwa [hmap])

/-- **Lemma 31 (`\label{lem:R-lipschitz}`, general a.e.-measurable form)**: if `α` is Lebesgue-a.e.
measurable on `(0, 1)` with `0 ≤ α m ≤ M` for all `m ∈ (0, 1)`, then for any integrable probability
measures `μ, ν` on `ℝ` and any exponent `1 ≤ p ≤ ∞` (`p : ℝ≥0∞`) with finite `p`-Wasserstein
distance,
`|spectralRiskMeasure α μ - spectralRiskMeasure α ν| ≤ M * (wassersteinEDist p μ ν).toReal`. -/
theorem abs_spectralRiskMeasure_sub_le_wasserstein_of_aemeasurable {α : ℝ → ℝ}
    (hα_meas : AEMeasurable α (volume.restrict (Set.Ioo (0 : ℝ) 1))) {M : ℝ}
    (hα_bounds : ∀ m ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ α m ∧ α m ≤ M)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hW : TauCeti.wassersteinEDist p μ ν ≠ ⊤) :
    |ProbabilityTheory.spectralRiskMeasure α μ - ProbabilityTheory.spectralRiskMeasure α ν| ≤
      M * (TauCeti.wassersteinEDist p μ ν).toReal := by
  let lam : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure lam := ⟨by simp [lam]⟩
  have hM_nn : 0 ≤ M := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    exact (hα_bounds (1 / 2) h12).1.trans (hα_bounds (1 / 2) h12).2
  have hq_μ : Integrable μ.quantile lam := integrable_quantile_restrict_Ioo hμ
  have hq_ν : Integrable ν.quantile lam := integrable_quantile_restrict_Ioo hν
  have hprod_int : ∀ {q : ℝ → ℝ}, Integrable q lam → Integrable (fun t ↦ α t * q t) lam :=
    fun {q} hq ↦ (hq.norm.const_mul M).mono'
      (hα_meas.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        obtain ⟨h0, hM⟩ := hα_bounds t ht
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hint_μ := hprod_int hq_μ
  have hint_ν := hprod_int hq_ν
  let dq : ℝ → ℝ := fun t ↦ μ.quantile t - ν.quantile t
  have hdq_int : Integrable dq lam := hq_μ.sub hq_ν
  have hsub_eq : (fun t ↦ α t * μ.quantile t - α t * ν.quantile t) = fun t ↦ α t * dq t :=
    funext fun t ↦ (mul_sub (α t) (μ.quantile t) (ν.quantile t)).symm
  have hl1_eq : ENNReal.ofReal (∫ t, ‖dq t‖ ∂lam) = eLpNorm dq 1 lam := by
    rw [ofReal_integral_eq_lintegral_ofReal hdq_int.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm hdq_int.aestronglyMeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [← dist_zero_right, ← edist_dist, edist_zero_right]
  have hl1_le_W : eLpNorm dq 1 lam ≤ TauCeti.wassersteinEDist p μ ν :=
    (eLpNorm_le_eLpNorm_of_exponent_le hp).trans
      (TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub hp μ ν).symm.le
  have hnorm_le_W : ∫ t, ‖dq t‖ ∂lam ≤ (TauCeti.wassersteinEDist p μ ν).toReal := by
    have htr := ENNReal.toReal_mono hW (hl1_eq.le.trans hl1_le_W)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at htr
  rw [ProbabilityTheory.spectralRiskMeasure_apply, ProbabilityTheory.spectralRiskMeasure_apply]
  change |∫ t, α t * μ.quantile t ∂lam - ∫ t, α t * ν.quantile t ∂lam| ≤ _
  rw [← integral_sub hint_μ hint_ν, hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ t, α t * dq t ∂lam‖
      ≤ ∫ t, ‖α t * dq t‖ ∂lam := norm_integral_le_integral_norm _
    _ ≤ ∫ t, M * ‖dq t‖ ∂lam := by
        refine integral_mono_ae ((hint_μ.sub hint_ν).congr (Filter.Eventually.of_forall
          (congrFun hsub_eq))).norm (hdq_int.norm.const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        obtain ⟨h0, hM⟩ := hα_bounds t ht
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
    _ = M * ∫ t, ‖dq t‖ ∂lam := integral_const_mul M _
    _ ≤ M * (TauCeti.wassersteinEDist p μ ν).toReal :=
        mul_le_mul_of_nonneg_left hnorm_le_W hM_nn

/-- **Lemma 31 (`\label{lem:R-lipschitz}`)**: for any bounded spectral function `α` satisfying
`α m ≤ M` on `[0, 1]`, any integrable probability measures `μ, ν` on `ℝ`, and any `1 ≤ p ≤ ∞`
(`p : ℝ≥0∞`) with `wassersteinEDist p μ ν ≠ ⊤`,
`|spectralRiskMeasure α μ - spectralRiskMeasure α ν| ≤ M * (wassersteinEDist p μ ν).toReal`. -/
theorem abs_spectralRiskMeasure_sub_le_wasserstein {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {M : ℝ} (hα_le : ∀ m ∈ Set.Icc (0 : ℝ) 1, α m ≤ M)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hW : TauCeti.wassersteinEDist p μ ν ≠ ⊤) :
    |ProbabilityTheory.spectralRiskMeasure α μ - ProbabilityTheory.spectralRiskMeasure α ν| ≤
      M * (TauCeti.wassersteinEDist p μ ν).toReal :=
  abs_spectralRiskMeasure_sub_le_wasserstein_of_aemeasurable hα.aemeasurable_restrict_Ioo
    (fun m hm ↦ ⟨(isBoundedSpectralFunction_iff.mp hα).1 m (Set.Ioo_subset_Icc_self hm),
      hα_le m (Set.Ioo_subset_Icc_self hm)⟩)
    hμ hν hp hW

/-! ### 2. Counterexample to Display Equation (18) Missing Inner Exponent `p` -/

private lemma maxSpectralRisk_proj_zero_dirac (c : ℝ) :
    maxSpectralRisk (fun _ ↦ (1 : ℝ)) (fun x : Fin 1 → ℝ ↦ x 0)
      ![Measure.dirac c] = c := by
  let ν : Fin 1 → Measure ℝ := ![Measure.dirac c]
  have _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by fin_cases i; dsimp [ν]; infer_instance
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  have hf_meas : Measurable f := measurable_pi_apply 0
  have hval : ∀ {γ : Measure (Fin 1 → ℝ)}, TauCeti.Measure.IsMultiCoupling γ ν →
      Integrable f γ ∧ ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map f) = c := by
    intro γ hγ
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure (γ.map f) :=
      ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    have hc_int : Integrable id (ν 0) := by dsimp [ν]; exact integrable_dirac (by simp)
    have hf_int : Integrable f γ :=
      memLp_one_iff_integrable.mp (hγ.memLp_comp_eval 0 (memLp_one_iff_integrable.mpr hc_int))
    have hsrm : ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map f) = c := by
      rw [ProbabilityTheory.spectralRiskMeasure_const_one (γ.map f),
        integral_map (f := fun x : ℝ ↦ x) hf_meas.aemeasurable aestronglyMeasurable_id]
      exact (hγ.integral_comp_eval 0 hc_int.aestronglyMeasurable).trans (integral_dirac id c)
    exact ⟨hf_int, hsrm⟩
  have hpi : TauCeti.Measure.IsMultiCoupling (Measure.pi ν) ν :=
    TauCeti.Measure.isMultiCoupling_pi ν
  rw [maxSpectralRisk_apply]
  have himg : ((fun γ ↦ ProbabilityTheory.spectralRiskMeasure (fun _ ↦ 1) (γ.map f)) ''
      {γ | TauCeti.Measure.IsMultiCoupling γ ν ∧ Integrable f γ}) = {c} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨hγ, _⟩, h_eq⟩ ↦ h_eq ▸ (hval hγ).2,
      fun hr ↦ hr ▸ ⟨Measure.pi ν, ⟨hpi, (hval hpi).1⟩, (hval hpi).2⟩⟩
  rw [himg, csSup_singleton]

/-- **Counterexample to literal eq. (18) in Proposition 32 (`arXiv:2211.07694v1`)**: for `d = 1`,
`p = 2`, `a_lo = ![0]`, `a_hi = ![4]`, `f x = x 0` (`1`-Lipschitz on `PiLp 2`, supermodular, weakly
compatible, and coordinate-monotone), `α = 1` (`M = 1`), `μ = ![δ_0]`, and `ν = ![δ_4]`, the
worst-case spectral risk gap equals `4` and `W_2(μ_0, ν_0) = 4`, whereas the unexponentiated bound
`M * K * (∑ i, W_2(μ_i, ν_i)) ^ (1 / 2)` printed in eq. (18) evaluates to `2 < 4`. -/
theorem counterexample_prop32_missing_inner_exponent :
    let a_lo : Fin 1 → ℝ := ![0]
    let a_hi : Fin 1 → ℝ := ![4]
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    let α : ℝ → ℝ := fun _ ↦ 1
    let μ : Fin 1 → Measure ℝ := ![Measure.dirac (0 : ℝ)]
    let ν : Fin 1 → Measure ℝ := ![Measure.dirac (4 : ℝ)]
    IsSupermodularOn a_lo a_hi f ∧
    IsCompatibleWrt a_lo a_hi Set.univ f ∧
    IsCoordMonotoneWrt a_lo a_hi Set.univ f ∧
    LipschitzWith 1 (f ∘ WithLp.ofLp : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ) ∧
    IsNormalizedBoundedSpectrum α ∧
    (∀ m ∈ Set.Icc (0 : ℝ) 1, α m ≤ (1 : ℝ)) ∧
    (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i, IsProbabilityMeasure (ν i)) ∧
    (∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1) ∧
    (∀ i, ν i (Set.Icc (a_lo i) (a_hi i)) = 1) ∧
    |maxSpectralRisk α f μ - maxSpectralRisk α f ν| = 4 ∧
    (TauCeti.wassersteinEDist 2 (μ 0) (ν 0)).toReal = 4 ∧
    (1 : ℝ) * 1 * (∑ i : Fin 1, (TauCeti.wassersteinEDist 2 (μ i) (ν i)).toReal) ^
        (1 / (2 : ℝ)) = 2 ∧
    ¬ (|maxSpectralRisk α f μ - maxSpectralRisk α f ν| ≤
        (1 : ℝ) * 1 * (∑ i : Fin 1, (TauCeti.wassersteinEDist 2 (μ i) (ν i)).toReal) ^
          (1 / (2 : ℝ))) := by
  let a_lo : Fin 1 → ℝ := ![0]
  let a_hi : Fin 1 → ℝ := ![4]
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let α : ℝ → ℝ := fun _ ↦ 1
  let μ : Fin 1 → Measure ℝ := ![Measure.dirac (0 : ℝ)]
  let ν : Fin 1 → Measure ℝ := ![Measure.dirac (4 : ℝ)]
  have hf_c2 : ContDiff ℝ 2 f :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).contDiff
  have hf_sm : IsSupermodularOn a_lo a_hi f := by
    rw [isSupermodularOn_iff, isC2OnBox_iff]
    exact ⟨fun _ _ ↦ hf_c2.contDiffAt, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hf_mono : IsCoordMonotoneWrt a_lo a_hi Set.univ f := by
    rw [isCoordMonotoneWrt_iff]; intro i; fin_cases i
    exact ⟨fun _ _ _ _ _ _ hle ↦ hle, fun hnot ↦ absurd (Set.mem_univ _) hnot⟩
  have hf_lip : LipschitzWith 1 (f ∘ WithLp.ofLp : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → ℝ) := by
    intro x y
    rw [ENNReal.coe_one, one_mul, PiLp.edist_eq_sum (by norm_num) x y, Fin.sum_univ_one]
    have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
    rw [h2, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    rfl
  have hα_spec : IsNormalizedBoundedSpectrum α := by
    rw [isNormalizedBoundedSpectrum_iff, isBoundedSpectralFunction_iff]
    exact ⟨⟨fun _ _ ↦ zero_le_one, monotoneOn_const⟩, by simp [α]⟩
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ by fin_cases i; dsimp [μ]; infer_instance
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ by fin_cases i; dsimp [ν]; infer_instance
  have hμ_supp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1 := fun i ↦ by
    fin_cases i; simp [μ, a_lo, a_hi]
  have hν_supp : ∀ i, ν i (Set.Icc (a_lo i) (a_hi i)) = 1 := fun i ↦ by
    fin_cases i; simp [ν, a_lo, a_hi]
  have hgap : |maxSpectralRisk α f μ - maxSpectralRisk α f ν| = 4 := by
    change |maxSpectralRisk (fun _ ↦ 1) (fun x : Fin 1 → ℝ ↦ x 0) ![Measure.dirac 0] -
      maxSpectralRisk (fun _ ↦ 1) (fun x : Fin 1 → ℝ ↦ x 0) ![Measure.dirac 4]| = 4
    rw [maxSpectralRisk_proj_zero_dirac 0, maxSpectralRisk_proj_zero_dirac 4]; norm_num
  have hW : (TauCeti.wassersteinEDist 2 (μ 0) (ν 0)).toReal = 4 := by
    change (TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) (Measure.dirac (4 : ℝ))).toReal = 4
    rw [TauCeti.wassersteinEDist_dirac_dirac (by norm_num) (0 : ℝ) (4 : ℝ), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]; norm_num
  have hrhs : (1 : ℝ) * 1 * (∑ i : Fin 1, (TauCeti.wassersteinEDist 2 (μ i) (ν i)).toReal) ^
      (1 / (2 : ℝ)) = 2 := by
    rw [Fin.sum_univ_one, hW, one_mul, one_mul,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  exact ⟨hf_sm, hf_sm.isCompatibleWrt_univ, hf_mono, hf_lip, hα_spec, fun _ _ ↦ le_rfl,
    hμ_prob, hν_prob, hμ_supp, hν_supp, hgap, hW, hrhs,
    fun hbad ↦ by linarith [hgap, hrhs]⟩

/-! ### 3. Private One-Dimensional Optimizer Bridge (Self-Contained on `CompatibilityOptimality`) -/

private lemma deriv_nonneg_of_monotoneOn_Icc {g : ℝ → ℝ} {u v t₀ d₀ : ℝ} (huv : u < v)
    (ht₀ : t₀ ∈ Set.Icc u v) (hmono : MonotoneOn g (Set.Icc u v)) (hd : HasDerivAt g d₀ t₀) :
    0 ≤ d₀ := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  rcases lt_or_eq_of_le ht₀.2 with hlt | rfl
  · let xseq : ℕ → ℝ := fun n ↦ t₀ + (v - t₀) / ((n : ℝ) + 2)
    have hpos : ∀ n : ℕ, 0 < (v - t₀) / ((n : ℝ) + 2) := fun n ↦
      div_pos (sub_pos.mpr hlt) (by positivity)
    have hmem_nhds : Tendsto xseq atTop (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦
        (lt_add_of_pos_right t₀ (hpos n)).ne'⟩
      have h0 : Tendsto (fun n : ℕ ↦ (v - t₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    refine ge_of_tendsto' (hslope.comp hmem_nhds) fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hxn_le : xseq n ≤ v := by
      have hdiv := div_le_self (sub_nonneg.mpr hlt.le) h1
      dsimp [xseq]; linarith
    have hxn_mem : xseq n ∈ Set.Icc u v := ⟨ht₀.1.trans (lt_add_of_pos_right _ (hpos n)).le, hxn_le⟩
    rw [Function.comp_apply, slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono ht₀ hxn_mem (lt_add_of_pos_right _ (hpos n)).le))
      (sub_nonneg.mpr (lt_add_of_pos_right _ (hpos n)).le)
  · let xseq : ℕ → ℝ := fun n ↦ t₀ - (t₀ - u) / ((n : ℝ) + 2)
    have hpos : ∀ n : ℕ, 0 < (t₀ - u) / ((n : ℝ) + 2) := fun n ↦
      div_pos (sub_pos.mpr huv) (by positivity)
    have hmem_nhds : Tendsto xseq atTop (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦
        (sub_lt_self t₀ (hpos n)).ne⟩
      have h0 : Tendsto (fun n : ℕ ↦ (t₀ - u) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine ge_of_tendsto' (hslope.comp hmem_nhds) fun n ↦ ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hxn_ge : u ≤ xseq n := by
      have hdiv := div_le_self (sub_nonneg.mpr huv.le) h1
      dsimp [xseq]; linarith
    have hxn_mem : xseq n ∈ Set.Icc u t₀ := ⟨hxn_ge, (sub_lt_self t₀ (hpos n)).le⟩
    rw [Function.comp_apply, slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hmono hxn_mem ht₀ (sub_lt_self t₀ (hpos n)).le))
      (sub_nonpos.mpr (sub_lt_self t₀ (hpos n)).le)

private def collapseProjLinear {d : ℕ} (a_lo a_hi : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := by
  classical
  exact ContinuousLinearMap.pi fun l ↦
    if a_lo l = a_hi l then 0 else ContinuousLinearMap.proj l

private def collapseProj {d : ℕ} (a_lo a_hi : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  collapseProjLinear a_lo a_hi x + fun l ↦ by classical exact if a_lo l = a_hi l then a_lo l else 0

private lemma collapseProj_apply {d : ℕ} (a_lo a_hi x : Fin d → ℝ) (l : Fin d) :
    collapseProj a_lo a_hi x l = by classical exact if a_lo l = a_hi l then a_lo l else x l := by
  classical
  simp only [collapseProj, collapseProjLinear, Pi.add_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private lemma collapseProj_eq_self {d : ℕ} {a_lo a_hi x : Fin d → ℝ} (hx : x ∈ box a_lo a_hi) :
    collapseProj a_lo a_hi x = x := by
  ext l
  rw [collapseProj_apply]
  classical
  split_ifs with heq
  · obtain ⟨h1, h2⟩ := (mem_box_iff.mp hx) l
    linarith
  · rfl

private lemma collapseProjLinear_single_of_eq {d : ℕ} {a_lo a_hi : Fin d → ℝ} {l : Fin d}
    (h : a_lo l = a_hi l) :
    collapseProjLinear a_lo a_hi (Pi.single l 1) = 0 := by
  classical
  ext m
  simp only [collapseProjLinear, ContinuousLinearMap.pi_apply, Pi.zero_apply]
  split_ifs with hm
  · rfl
  · have hne : m ≠ l := fun hml ↦ hm (hml ▸ h)
    simp [Pi.single_eq_of_ne hne]

private lemma collapseProjLinear_single_of_ne {d : ℕ} {a_lo a_hi : Fin d → ℝ} {l : Fin d}
    (h : a_lo l ≠ a_hi l) :
    collapseProjLinear a_lo a_hi (Pi.single l 1) = Pi.single l 1 := by
  classical
  ext m
  simp only [collapseProjLinear, ContinuousLinearMap.pi_apply]
  by_cases hml : m = l
  · subst hml; simp [h]
  · split_ifs <;> simp [Pi.single_eq_of_ne hml]

private lemma partialDeriv_sign_of_isCoordMonotoneWrt {d : ℕ} {a_lo a_hi : Fin d → ℝ}
    {S_pos : Set (Fin d)} {b : (Fin d → ℝ) → ℝ} (hc2 : IsC2OnBox a_lo a_hi b)
    (hmono : IsCoordMonotoneWrt a_lo a_hi S_pos b) {l : Fin d} (hl : a_lo l < a_hi l)
    {x : Fin d → ℝ} (hx : x ∈ box a_lo a_hi) :
    (l ∈ S_pos → 0 ≤ partialDeriv l b x) ∧ (l ∉ S_pos → partialDeriv l b x ≤ 0) := by
  let ins : ℝ →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single l (1 : ℝ))
  have hins_one : ins 1 = Pi.single l 1 := by simp [ins]
  have hupd_eq : Function.update x l = fun t ↦ x + ins (t - x l) := by
    ext t m
    by_cases hml : m = l
    · subst hml; simp [ins]
    · simp [ins, hml]
  have hupd_fderiv : HasFDerivAt (Function.update x l) ins (x l) := by
    rw [hupd_eq]
    have h1 : HasFDerivAt (fun t : ℝ ↦ t - x l) (ContinuousLinearMap.id ℝ ℝ) (x l) :=
      (hasFDerivAt_id (x l)).sub_const (x l)
    simpa using (ins.hasFDerivAt.comp (x l) h1).const_add x
  have hbx_diff : DifferentiableAt ℝ b x :=
    ((isC2OnBox_iff.mp hc2) x hx).differentiableAt (by norm_num)
  have hcomp_deriv : HasDerivAt (fun t ↦ b (Function.update x l t)) (partialDeriv l b x) (x l) := by
    have hbx_upd : HasFDerivAt b (fderiv ℝ b x) (Function.update x l (x l)) := by
      rw [Function.update_eq_self]; exact hbx_diff.hasFDerivAt
    have hd := (hbx_upd.comp (x l) hupd_fderiv).hasDerivAt
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, hins_one, partialDeriv_apply] using hd
  have hmem_upd : ∀ {t : ℝ}, t ∈ Set.Icc (a_lo l) (a_hi l) →
      Function.update x l t ∈ box a_lo a_hi := fun {t} ht ↦ by
    rw [mem_box_iff]; intro m
    by_cases hml : m = l
    · subst hml; simpa using ht
    · simpa [Function.update_of_ne hml] using (mem_box_iff.mp hx) m
  have hxl : x l ∈ Set.Icc (a_lo l) (a_hi l) := (mem_box_iff.mp hx) l
  obtain ⟨hm_pos, hm_neg⟩ := (isCoordMonotoneWrt_iff.mp hmono) l
  refine ⟨fun hl_in ↦ ?_, fun hl_out ↦ ?_⟩
  · refine deriv_nonneg_of_monotoneOn_Icc hl hxl (fun t₁ ht₁ t₂ ht₂ hle ↦ ?_) hcomp_deriv
    exact hm_pos hl_in _ (hmem_upd ht₁) _ (hmem_upd ht₂)
      (fun m hm ↦ by simp [Function.update_of_ne hm]) (by simpa using hle)
  · have hneg_deriv := deriv_nonneg_of_monotoneOn_Icc hl hxl
      (g := fun t ↦ -b (Function.update x l t))
      (fun t₁ ht₁ t₂ ht₂ hle ↦ neg_le_neg (hm_neg hl_out _ (hmem_upd ht₁) _ (hmem_upd ht₂)
        (fun m hm ↦ by simp [Function.update_of_ne hm]) (by simpa using hle)))
      hcomp_deriv.neg
    linarith

private lemma isCompatibleWrt_augFlat {d : ℕ} {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀)
    {a_lo a_hi : Fin d → ℝ} (hab : ∀ l, a_lo l ≤ a_hi l) {S_pos : Set (Fin d)}
    {b : (Fin d → ℝ) → ℝ} (hb_compat : IsCompatibleWrt a_lo a_hi S_pos b)
    (hb_mono : IsCoordMonotoneWrt a_lo a_hi S_pos b) :
    IsCompatibleWrt (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi)
      (insert (0 : Fin (d + 1)) (Fin.succ '' S_pos))
      (fun z : Fin (d + 1) → ℝ ↦ z 0 * b (collapseProj a_lo a_hi (Fin.tail z))) := by
  let L := collapseProjLinear a_lo a_hi
  let bp : (Fin d → ℝ) → ℝ := b ∘ collapseProj a_lo a_hi
  let T : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun l : Fin d ↦ ContinuousLinearMap.proj l.succ
  let E0 : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let s_flat : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ E0 z * bp (T z)
  have hP_fderiv : ∀ y : Fin d → ℝ, HasFDerivAt (collapseProj a_lo a_hi) L y :=
    fun y ↦ (L.hasFDerivAt (x := y)).add_const _
  have hP_c2 : ContDiff ℝ 2 (collapseProj a_lo a_hi) := L.contDiff.add contDiff_const
  obtain ⟨hb_c2, hb_mp⟩ := isCompatibleWrt_iff.mp hb_compat
  have hbp_c2 : ∀ x ∈ box a_lo a_hi, ContDiffAt ℝ 2 bp x := fun x hx ↦
    ((isC2OnBox_iff.mp hb_c2) (collapseProj a_lo a_hi x)
      (by rwa [collapseProj_eq_self hx])).comp x hP_c2.contDiffAt
  have hbp_pd_at : ∀ {y : Fin d → ℝ}, ContDiffAt ℝ 2 b (collapseProj a_lo a_hi y) → ∀ l : Fin d,
      partialDeriv l bp y =
        if a_lo l = a_hi l then 0 else partialDeriv l b (collapseProj a_lo a_hi y) := by
    intro y hy l
    have hfd : HasFDerivAt bp ((fderiv ℝ b (collapseProj a_lo a_hi y)).comp L) y :=
      (hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hP_fderiv y)
    rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply]
    split_ifs with hl
    · rw [collapseProjLinear_single_of_eq hl, map_zero]
    · rw [collapseProjLinear_single_of_ne hl, partialDeriv_apply]
  have hbp_ev : ∀ {x : Fin d → ℝ}, x ∈ box a_lo a_hi →
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 b (collapseProj a_lo a_hi y) := by
    intro x hx
    have hx_c2 : ContDiffAt ℝ 2 b (collapseProj a_lo a_hi x) := by
      rw [collapseProj_eq_self hx]; exact (isC2OnBox_iff.mp hb_c2) x hx
    exact hP_c2.continuous.continuousAt.eventually (hx_c2.eventually (by decide))
  have hbp_pd_sign : ∀ {x : Fin d → ℝ}, x ∈ box a_lo a_hi → ∀ l : Fin d,
      (l ∈ S_pos → 0 ≤ partialDeriv l bp x) ∧ (l ∉ S_pos → partialDeriv l bp x ≤ 0) := by
    intro x hx l
    have hx_c2 : ContDiffAt ℝ 2 b (collapseProj a_lo a_hi x) := by
      rw [collapseProj_eq_self hx]; exact (isC2OnBox_iff.mp hb_c2) x hx
    rw [hbp_pd_at hx_c2 l, collapseProj_eq_self hx]
    split_ifs with hl
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · exact partialDeriv_sign_of_isCoordMonotoneWrt hb_c2 hb_mono
        (lt_of_le_of_ne (hab l) hl) hx
  have hbp_mp : ∀ {x : Fin d → ℝ}, x ∈ box a_lo a_hi → ∀ k l : Fin d, k ≠ l →
      ((k ∈ S_pos ↔ l ∈ S_pos) → 0 ≤ mixedPartial k l bp x) ∧
        ((k ∈ S_pos ↔ l ∉ S_pos) → mixedPartial k l bp x ≤ 0) := by
    intro x hx k l hkl
    by_cases hl : a_lo l = a_hi l
    · have hzero : ∀ᶠ y in 𝓝 x, partialDeriv l bp y = 0 :=
        (hbp_ev hx).mono fun y hy ↦ by rw [hbp_pd_at hy l]; simp [hl]
      have hmp0 : mixedPartial k l bp x = 0 := by
        rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq hzero]; simp
      rw [hmp0]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · by_cases hk : a_lo k = a_hi k
      · have hzero : ∀ᶠ y in 𝓝 x, partialDeriv k bp y = 0 :=
          (hbp_ev hx).mono fun y hy ↦ by rw [hbp_pd_at hy k]; simp [hk]
        have hmp0 : mixedPartial k l bp x = 0 := by
          rw [mixedPartial_comm k l (hbp_c2 x hx), mixedPartial_apply,
            Filter.EventuallyEq.fderiv_eq hzero]
          simp
        rw [hmp0]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · have heq_pd : ∀ᶠ y in 𝓝 x,
            partialDeriv l bp y = partialDeriv l b (collapseProj a_lo a_hi y) :=
          (hbp_ev hx).mono fun y hy ↦ by rw [hbp_pd_at hy l]; simp [hl]
        let ev_l : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)
        have hx_c2 : ContDiffAt ℝ 2 b x := (isC2OnBox_iff.mp hb_c2) x hx
        have hdf_pd : DifferentiableAt ℝ (partialDeriv l b) (collapseProj a_lo a_hi x) := by
          rw [collapseProj_eq_self hx, partialDeriv_def]
          exact ev_l.hasFDerivAt.differentiableAt.comp x
            ((hx_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        have hfd2 : HasFDerivAt (fun y ↦ partialDeriv l b (collapseProj a_lo a_hi y))
            ((fderiv ℝ (partialDeriv l b) (collapseProj a_lo a_hi x)).comp L) x :=
          hdf_pd.hasFDerivAt.comp x (hP_fderiv x)
        have hmp_eq : mixedPartial k l bp x = mixedPartial k l b x := by
          rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq heq_pd, hfd2.fderiv,
            ContinuousLinearMap.comp_apply, collapseProjLinear_single_of_ne hk,
            collapseProj_eq_self hx, ← mixedPartial_apply]
        rw [hmp_eq]; exact hb_mp k l hkl x hx
  have htail_mem : ∀ {z : Fin (d + 1) → ℝ},
      z ∈ box (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) → Fin.tail z ∈ box a_lo a_hi := by
    intro z hz; rw [mem_box_iff] at hz ⊢; intro l; simpa [Fin.tail] using hz l.succ
  have hs_c2 : IsC2OnBox (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) s_flat := by
    rw [isC2OnBox_iff]; intro z hz
    exact E0.contDiff.contDiffAt.mul ((hbp_c2 (T z) (htail_mem hz)).comp z T.contDiff.contDiffAt)
  have hs_pd_succ : ∀ {z : Fin (d + 1) → ℝ},
      z ∈ box (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) → ∀ l : Fin d,
        ∀ᶠ w in 𝓝 z, partialDeriv l.succ s_flat w = E0 w * partialDeriv l bp (T w) := by
    intro z hz l
    have hbp_z : ContDiffAt ℝ 2 bp (T z) := hbp_c2 (T z) (htail_mem hz)
    filter_upwards [T.continuous.continuousAt.eventually (hbp_z.eventually (by decide))] with w hw
    have h1 : HasFDerivAt (fun u ↦ E0 u) E0 w := E0.hasFDerivAt (x := w)
    have h2 : HasFDerivAt (fun u ↦ bp (T u)) ((fderiv ℝ bp (T w)).comp T) w :=
      ((hw.differentiableAt (by norm_num)).hasFDerivAt).comp w (T.hasFDerivAt (x := w))
    have hfd_w : HasFDerivAt s_flat _ w := h1.mul h2
    have hE0_0 : E0 (Pi.single l.succ 1) = 0 := by simp [E0]
    have hT_s : T (Pi.single l.succ 1) = Pi.single l 1 := by
      ext m; simp [T, Pi.single_apply, Fin.succ_inj]
    rw [partialDeriv_apply, hfd_w.fderiv]
    simp [hE0_0, hT_s, partialDeriv_apply]
  let S_aug : Set (Fin (d + 1)) := insert 0 (Fin.succ '' S_pos)
  have h0_mem : (0 : Fin (d + 1)) ∈ S_aug := Set.mem_insert 0 _
  have hsucc_mem : ∀ m : Fin d, m.succ ∈ S_aug ↔ m ∈ S_pos := fun m ↦ by
    simp [S_aug, Fin.succ_ne_zero, (Fin.succ_injective d).mem_set_image]
  have hs_mp_0_succ : ∀ {z : Fin (d + 1) → ℝ},
      z ∈ box (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) → ∀ l : Fin d,
        mixedPartial 0 l.succ s_flat z = partialDeriv l bp (T z) := by
    intro z hz l
    let ev_l : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)
    have hbp_z : ContDiffAt ℝ 2 bp (T z) := hbp_c2 (T z) (htail_mem hz)
    have h_inner : DifferentiableAt ℝ (partialDeriv l bp) (T z) := by
      rw [partialDeriv_def]
      exact ev_l.hasFDerivAt.differentiableAt.comp (T z)
        ((hbp_z.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have h1 : HasFDerivAt (fun w ↦ E0 w) E0 z := E0.hasFDerivAt (x := z)
    have h2 : HasFDerivAt (fun w ↦ partialDeriv l bp (T w))
        ((fderiv ℝ (partialDeriv l bp) (T z)).comp T) z :=
      h_inner.hasFDerivAt.comp z (T.hasFDerivAt (x := z))
    have hfd_prod := h1.mul h2
    have hE0_1 : E0 (Pi.single 0 1) = 1 := by simp [E0]
    have hT_0 : T (Pi.single 0 1) = 0 := by ext m; simp [T]
    rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq (hs_pd_succ hz l),
      (show (fun w ↦ E0 w * partialDeriv l bp (T w)) =
        ((fun w ↦ E0 w) * fun w ↦ partialDeriv l bp (T w)) from rfl),
      hfd_prod.fderiv]
    simp [hE0_1, hT_0]
  have hs_mp_succ_succ : ∀ {z : Fin (d + 1) → ℝ},
      z ∈ box (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) → ∀ k l : Fin d,
        mixedPartial k.succ l.succ s_flat z = z 0 * mixedPartial k l bp (T z) := by
    intro z hz k l
    let ev_l : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)
    have hbp_z : ContDiffAt ℝ 2 bp (T z) := hbp_c2 (T z) (htail_mem hz)
    have h_inner : DifferentiableAt ℝ (partialDeriv l bp) (T z) := by
      rw [partialDeriv_def]
      exact ev_l.hasFDerivAt.differentiableAt.comp (T z)
        ((hbp_z.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have h1 : HasFDerivAt (fun w ↦ E0 w) E0 z := E0.hasFDerivAt (x := z)
    have h2 : HasFDerivAt (fun w ↦ partialDeriv l bp (T w))
        ((fderiv ℝ (partialDeriv l bp) (T z)).comp T) z :=
      h_inner.hasFDerivAt.comp z (T.hasFDerivAt (x := z))
    have hfd_prod := h1.mul h2
    have hE0_0 : E0 (Pi.single k.succ 1) = 0 := by simp [E0]
    have hT_s : T (Pi.single k.succ 1) = Pi.single k 1 := by
      ext m; simp [T, Pi.single_apply, Fin.succ_inj]
    rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq (hs_pd_succ hz l),
      (show (fun w ↦ E0 w * partialDeriv l bp (T w)) =
        ((fun w ↦ E0 w) * fun w ↦ partialDeriv l bp (T w)) from rfl),
      hfd_prod.fderiv]
    simp [hE0_0, hT_s, E0, mixedPartial_apply]
  change IsCompatibleWrt (Fin.cons α₀ a_lo) (Fin.cons α₁ a_hi) S_aug s_flat
  rw [isCompatibleWrt_iff]
  refine ⟨hs_c2, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · refine Fin.cases (fun h ↦ absurd rfl h) (fun l _ z hz ↦ ?_) j
    rw [hs_mp_0_succ hz l]
    obtain ⟨h_in, h_out⟩ := hbp_pd_sign (htail_mem hz) l
    exact ⟨fun hiff ↦ h_in ((hsucc_mem l).mp (hiff.mp h0_mem)),
      fun hopp ↦ h_out fun hl_in ↦ (hopp.mp h0_mem) ((hsucc_mem l).mpr hl_in)⟩
  · refine Fin.cases (fun _ z hz ↦ ?_) (fun l hkl_s z hz ↦ ?_) j
    · rw [mixedPartial_comm k.succ 0 ((isC2OnBox_iff.mp hs_c2) z hz), hs_mp_0_succ hz k]
      obtain ⟨h_in, h_out⟩ := hbp_pd_sign (htail_mem hz) k
      exact ⟨fun hiff ↦ h_in ((hsucc_mem k).mp (hiff.mpr h0_mem)),
        fun hopp ↦ h_out fun hk_in ↦ (hopp.mp ((hsucc_mem k).mpr hk_in)) h0_mem⟩
    · have hz0_nn : 0 ≤ z 0 := hα₀.trans (by simpa using ((mem_box_iff.mp hz) 0).1)
      have hkl : k ≠ l := fun h ↦ hkl_s (congrArg Fin.succ h)
      rw [hs_mp_succ_succ hz k l]
      obtain ⟨h_same, h_opp⟩ := hbp_mp (htail_mem hz) k l hkl
      exact ⟨fun hiff ↦ mul_nonneg hz0_nn
          (h_same ((hsucc_mem k).symm.trans (hiff.trans (hsucc_mem l)))),
        fun hopp ↦ mul_nonpos_of_nonneg_of_nonpos hz0_nn
          (h_opp ((hsucc_mem k).symm.trans (hopp.trans (not_congr (hsucc_mem l)))))⟩

private lemma ae_mem_box_of_isMultiCoupling {m : ℕ} {a_lo a_hi : Fin m → ℝ}
    {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1)
    {γ : Measure (Fin m → ℝ)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∀ᵐ x ∂γ, x ∈ box a_lo a_hi := by
  rw [ae_iff]
  have hsub : (box a_lo a_hi)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (Set.Icc (a_lo i) (a_hi i))ᶜ := by
    intro x hx
    rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine nonpos_iff_eq_zero.mp
    ((measure_mono hsub).trans ((measure_iUnion_fintype_le γ _).trans ?_))
  have h0 : ∀ i : Fin m, γ (Function.eval i ⁻¹' (Set.Icc (a_lo i) (a_hi i))ᶜ) = 0 := fun i ↦ by
    rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, hγ.marginal_eq i]
    exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr (hsupp i)
  rw [Finset.sum_eq_zero fun i _ ↦ h0 i]

private lemma maxSpectralRisk_eq_sComonotoneCoupling {d : ℕ} [NeZero d] {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) {a_lo a_hi : Fin d → ℝ} {S_pos : Set (Fin d)}
    {b : (Fin d → ℝ) → ℝ} (hb_compat : IsCompatibleWrt a_lo a_hi S_pos b)
    (hb_mono : IsCoordMonotoneWrt a_lo a_hi S_pos b) (hb_cont : Continuous b)
    {μ : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1) :
    maxSpectralRisk α b μ =
      ProbabilityTheory.spectralRiskMeasure α ((sComonotoneCoupling S_pos μ).map b) := by
  have hab : ∀ l : Fin d, a_lo l ≤ a_hi l := fun l ↦ by
    by_contra hlt; push Not at hlt
    have hem : Set.Icc (a_lo l) (a_hi l) = ∅ := Set.Icc_eq_empty_of_lt hlt
    have h1 := hsupp l
    rw [hem, measure_empty] at h1
    exact zero_ne_one h1
  have hα0_nn : 0 ≤ α 0 := (isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩
  have hcompat_aug := isCompatibleWrt_augFlat (α₁ := α 1) hα0_nn hab hb_compat hb_mono
  let a_aug : Fin (d + 1) → ℝ := Fin.cons (α 0) a_lo
  let b_aug : Fin (d + 1) → ℝ := Fin.cons (α 1) a_hi
  let S_aug : Set (Fin (d + 1)) := insert 0 (Fin.succ '' S_pos)
  let s_flat : (Fin (d + 1) → ℝ) → ℝ :=
    fun z ↦ z 0 * b (collapseProj a_lo a_hi (Fin.tail z))
  have hspec_prob : IsProbabilityMeasure (spectralMeasure α) :=
    isProbabilityMeasure_spectralMeasure hα
  let μ_aug_flat : Fin (d + 1) → Measure ℝ := Fin.cons (spectralMeasure α) μ
  have _ : ∀ i, IsProbabilityMeasure (μ_aug_flat i) := fun i ↦
    Fin.cases (by simp only [μ_aug_flat, Fin.cons_zero]; exact hspec_prob)
      (fun l ↦ by simp only [μ_aug_flat, Fin.cons_succ]; infer_instance) i
  have hsupp_aug : ∀ i, μ_aug_flat i (Set.Icc (a_aug i) (b_aug i)) = 1 := fun i ↦ by
    refine Fin.cases ?_ (fun l ↦ by
      simp only [μ_aug_flat, a_aug, b_aug, Fin.cons_succ]; exact hsupp l) i
    simp only [μ_aug_flat, a_aug, b_aug, Fin.cons_zero]
    rw [← prob_compl_eq_zero_iff measurableSet_Icc, ← mem_ae_iff, spectralMeasure_def]
    exact (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun m hm ↦
        hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm))
  let π_flat : Measure (Fin (d + 1) → ℝ) := sComonotoneCoupling S_aug μ_aug_flat
  have hopt_flat : IsOptimalMultiPlan μ_aug_flat s_flat π_flat :=
    isOptimalMultiPlan_sComonotoneCoupling_of_weak hcompat_aug hsupp_aug
  obtain ⟨hπ_flat_coup, _, hπ_flat_max⟩ := isOptimalMultiPlan_iff.mp hopt_flat
  let Y : Fin (d + 1) → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin d ↦ ℝ)
  let toFlat : (∀ i, Y i) → (Fin (d + 1) → ℝ) :=
    fun z i ↦ Fin.cases (motive := fun _ ↦ ℝ) (headCoord z) (tailCoords z) i
  let fromFlat : (Fin (d + 1) → ℝ) → (∀ i, Y i) :=
    fun x i ↦ Fin.cases (motive := fun k ↦ Y k) (x 0) (fun l ↦ x l.succ) i
  have htoFlat_meas : Measurable toFlat := by
    refine Measurable.of_eval fun i ↦ Fin.cases measurable_headCoord (fun l ↦ ?_) i
    exact (measurable_pi_apply l).comp measurable_tailCoords
  have hfromFlat_meas : Measurable fromFlat := by
    refine Measurable.of_eval fun i ↦ Fin.cases (measurable_pi_apply 0) (fun l ↦ ?_) i
    exact measurable_pi_apply l.succ
  have hcomp_box : IsCompact (box a_lo a_hi) := by
    rw [box_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hb_int_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' := by
    intro γ' hγ'
    have _ : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure ⟨0, NeZero.pos d⟩
    obtain ⟨B_b, hB_b⟩ := hcomp_box.exists_bound_of_continuousOn hb_cont.continuousOn
    exact (integrable_const B_b).mono' hb_cont.aestronglyMeasurable
      ((ae_mem_box_of_isMultiCoupling hsupp hγ').mono fun x hx ↦ hB_b x hx)
  let γ_com : Measure (Fin d → ℝ) := sComonotoneCoupling S_pos μ
  have hγ_com_coup : TauCeti.Measure.IsMultiCoupling γ_com μ :=
    isMultiCoupling_sComonotoneCoupling S_pos μ
  have hb_γ_com : Integrable b γ_com := hb_int_all _ hγ_com_coup
  have htail_π_flat : π_flat.map Fin.tail = γ_com := by
    have hG_aug_meas :
        Measurable (fun t (i : Fin (d + 1)) ↦ comonotoneCoord S_aug μ_aug_flat i t) :=
      Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_aug μ_aug_flat i
    rw [show π_flat = sComonotoneCoupling S_aug μ_aug_flat from rfl,
      show γ_com = sComonotoneCoupling S_pos μ from rfl,
      sComonotoneCoupling_def, Measure.map_map (g := Fin.tail) measurable_tailProj hG_aug_meas,
      sComonotoneCoupling_def]
    congr 1; ext t l
    have hmem_iff : l.succ ∈ S_aug ↔ l ∈ S_pos := by
      simp [S_aug, Fin.succ_ne_zero, (Fin.succ_injective d).mem_set_image]
    by_cases hl : l ∈ S_pos
    · rw [Function.comp_apply, Fin.tail, comonotoneCoord_of_mem (hmem_iff.mpr hl),
        comonotoneCoord_of_mem hl]; rfl
    · rw [Function.comp_apply, Fin.tail, comonotoneCoord_of_notMem (mt hmem_iff.mp hl),
        comonotoneCoord_of_notMem hl]; rfl
  let π_lift : Measure (∀ i, Y i) := π_flat.map fromFlat
  have hπ_lift_coup : TauCeti.Measure.IsMultiCoupling π_lift (augMarginals α μ) := ⟨fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) hfromFlat_meas]
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · rw [augMarginals_zero, show (Function.eval (0 : Fin (d + 1)) ∘ fromFlat) =
        Function.eval 0 from rfl]
      exact hπ_flat_coup.marginal_eq 0
    · rw [augMarginals_succ, show (Function.eval l.succ ∘ fromFlat) =
        Function.eval l.succ from rfl]
      exact hπ_flat_coup.marginal_eq l.succ⟩
  have htail_lift : (tailMarginal π_lift : Measure (Fin d → ℝ)) = γ_com := by
    rw [tailMarginal_eq_map, Measure.map_map measurable_tailCoords hfromFlat_meas,
      show (tailCoords ∘ fromFlat) = Fin.tail from rfl]
    exact htail_π_flat
  have hsurp_eq_flat : ∫ x, s_flat x ∂π_flat = ∫ z, effectiveSurplus b z ∂π_lift := by
    have hsurp_lift : Integrable (effectiveSurplus b) π_lift :=
      integrable_effectiveSurplus hα hb_cont.measurable hπ_lift_coup (htail_lift.symm ▸ hb_γ_com)
    rw [integral_map hfromFlat_meas.aemeasurable hsurp_lift.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_box_of_isMultiCoupling hsupp_aug hπ_flat_coup] with x hx
    have hx_tail : Fin.tail x ∈ box a_lo a_hi := by
      rw [mem_box_iff] at hx ⊢
      intro l; dsimp [a_aug, b_aug] at hx; simpa [Fin.tail] using hx l.succ
    change x 0 * b (collapseProj a_lo a_hi (Fin.tail x)) =
      effectiveSurplus b (fromFlat x)
    rw [collapseProj_eq_self hx_tail, effectiveSurplus_eq_mul]; rfl
  have h_upper_com : ∫ x, s_flat x ∂π_flat ≤
      ProbabilityTheory.spectralRiskMeasure α (γ_com.map b) := by
    rw [hsurp_eq_flat]
    have h := integral_effectiveSurplus_le_spectralRiskMeasure hα hb_cont.measurable hπ_lift_coup
      (htail_lift.symm ▸ hb_γ_com)
    change ∫ z, effectiveSurplus b z ∂π_lift ≤
      ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π_lift : Measure (Fin d → ℝ)).map b)
      at h
    rwa [htail_lift] at h
  have h_dom_all : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' →
      ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤
        ProbabilityTheory.spectralRiskMeasure α (γ_com.map b) := by
    intro γ' hγ' hb_γ'
    obtain ⟨π', hπ'_coup, htail', _, hmono'⟩ :=
      exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hb_cont.measurable hγ'
    have hsurp'_eq : ∫ z, effectiveSurplus b z ∂π' =
        ProbabilityTheory.spectralRiskMeasure α (γ'.map b) := by
      have h := (integral_effectiveSurplus_eq_spectralRiskMeasure_iff hα hb_cont.measurable
        hπ'_coup (htail'.symm ▸ hb_γ')).mpr hmono'
      change ∫ z, effectiveSurplus b z ∂π' =
        ProbabilityTheory.spectralRiskMeasure α ((tailMarginal π' : Measure (Fin d → ℝ)).map b) at h
      rwa [htail'] at h
    let π'_flat : Measure (Fin (d + 1) → ℝ) := π'.map toFlat
    have hπ'_flat_coup : TauCeti.Measure.IsMultiCoupling π'_flat μ_aug_flat := ⟨fun i ↦ by
      rw [Measure.map_map (measurable_pi_apply i) htoFlat_meas]
      refine Fin.cases ?_ (fun l ↦ ?_) i
      · rw [show (Function.eval (0 : Fin (d + 1)) ∘ toFlat) = headCoord from rfl,
          headCoord_eq_eval]
        exact (hπ'_coup.marginal_eq 0).trans (augMarginals_zero α μ)
      · rw [show (Function.eval l.succ ∘ toFlat) = Function.eval l.succ from
          funext fun _ ↦ rfl]
        exact (hπ'_coup.marginal_eq l.succ).trans (augMarginals_succ α μ l)⟩
    have _ : IsProbabilityMeasure π'_flat := hπ'_flat_coup.isProbabilityMeasure 0
    have hae_eq' : s_flat =ᵐ[π'_flat] fun x ↦ x 0 * b (Fin.tail x) := by
      filter_upwards [ae_mem_box_of_isMultiCoupling hsupp_aug hπ'_flat_coup] with x hx
      have hx_tail : Fin.tail x ∈ box a_lo a_hi := by
        rw [mem_box_iff] at hx ⊢
        intro l; dsimp [a_aug, b_aug] at hx; simpa [Fin.tail] using hx l.succ
      dsimp [s_flat]; rw [collapseProj_eq_self hx_tail]
    have hsurp'_int : Integrable (effectiveSurplus b) π' :=
      integrable_effectiveSurplus hα hb_cont.measurable hπ'_coup (htail'.symm ▸ hb_γ')
    have hcomp_surp : ((fun x : Fin (d + 1) → ℝ ↦ x 0 * b (Fin.tail x)) ∘ toFlat) =
        effectiveSurplus b := by
      ext z; rw [Function.comp_apply, effectiveSurplus_eq_mul]; rfl
    have h_raw_int : Integrable (fun x : Fin (d + 1) → ℝ ↦ x 0 * b (Fin.tail x)) π'_flat := by
      refine (integrable_map_measure ?_ htoFlat_meas.aemeasurable).mpr
        (by rwa [hcomp_surp])
      exact ((measurable_pi_apply 0).mul
        (hb_cont.measurable.comp measurable_tailProj)).aestronglyMeasurable
    have hs'_flat_int : Integrable s_flat π'_flat := h_raw_int.congr hae_eq'.symm
    have hint_pull : ∫ x, s_flat x ∂π'_flat = ∫ z, effectiveSurplus b z ∂π' := by
      rw [integral_congr_ae hae_eq', integral_map htoFlat_meas.aemeasurable
        h_raw_int.aestronglyMeasurable]
      change ∫ z, ((fun x : Fin (d + 1) → ℝ ↦ x 0 * b (Fin.tail x)) ∘ toFlat) z ∂π' = _
      rw [hcomp_surp]
    calc ProbabilityTheory.spectralRiskMeasure α (γ'.map b)
        = ∫ z, effectiveSurplus b z ∂π' := hsurp'_eq.symm
      _ = ∫ x, s_flat x ∂π'_flat := hint_pull.symm
      _ ≤ ∫ x, s_flat x ∂π_flat := hπ_flat_max π'_flat hπ'_flat_coup hs'_flat_int
      _ ≤ ProbabilityTheory.spectralRiskMeasure α (γ_com.map b) := h_upper_com
  rw [maxSpectralRisk_apply]
  refine le_antisymm
    (csSup_le ⟨_, ⟨γ_com, ⟨hγ_com_coup, hb_γ_com⟩, rfl⟩⟩ ?_)
    (le_csSup ⟨ProbabilityTheory.spectralRiskMeasure α (γ_com.map b), ?_⟩
      ⟨γ_com, ⟨hγ_com_coup, hb_γ_com⟩, rfl⟩)
  · rintro _ ⟨γ', ⟨hγ', hb_γ'⟩, rfl⟩; exact h_dom_all γ' hγ' hb_γ'
  · rintro _ ⟨γ', ⟨hγ', hb_γ'⟩, rfl⟩; exact h_dom_all γ' hγ' hb_γ'

/-! ### 4. Repaired Proposition 32: Marginal `ℓ^p`-Wasserstein Lipschitz Continuity -/

/-- **Proposition 32 (`\label{prop:continiuty}`, `PiLp p` exponent form)**: for `d ≥ 1`, any
exponent `1 ≤ p < ∞` (`p : ℝ≥0∞`, `[Fact (1 ≤ p)]`, `p ≠ ⊤`), a bounded spectral function `α` with
`α ≤ M` on `[0, 1]`, an output `b : (Fin d → ℝ) → ℝ` that is weakly `S_pos`-compatible and
`S_pos`-coordinate monotone on `box a_lo a_hi` and `K`-Lipschitz on `PiLp p (fun _ : Fin d ↦ ℝ)`,
and one-dimensional probability marginals `μ, ν` supported on `[a_lo i, a_hi i]`,
`|maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
  M * K * (∑ i, (wassersteinEDist p (μ i) (ν i)).toReal ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem abs_maxSpectralRisk_sub_le_wasserstein_piLp {d : ℕ} [NeZero d] {p : ℝ≥0∞}
    [hp_fact : Fact (1 ≤ p)] (hp_ne_top : p ≠ ⊤)
    {K : ℝ≥0} {M : ℝ} {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ m ∈ Set.Icc (0 : ℝ) 1, α m ≤ M)
    {a_lo a_hi : Fin d → ℝ} {S_pos : Set (Fin d)} {b : (Fin d → ℝ) → ℝ}
    (hb_compat : IsCompatibleWrt a_lo a_hi S_pos b)
    (hb_mono : IsCoordMonotoneWrt a_lo a_hi S_pos b)
    (hb_lip : LipschitzWith K (b ∘ WithLp.ofLp : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ))
    {μ ν : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_supp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1)
    (hν_supp : ∀ i, ν i (Set.Icc (a_lo i) (a_hi i)) = 1) :
    |maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
      M * (K : ℝ) *
        (∑ i : Fin d,
          (TauCeti.wassersteinEDist p (μ i) (ν i)).toReal ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_one : 1 ≤ p := hp_fact.out
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp_one).ne'
  let pr : ℝ := p.toReal
  have hpr_ge : 1 ≤ pr := by
    have h := ENNReal.toReal_mono hp_ne_top hp_one
    rwa [ENNReal.toReal_one] at h
  have hpr_pos : 0 < pr := zero_lt_one.trans_le hpr_ge
  have hb_cont : Continuous b := by
    have hcomp : b = (b ∘ WithLp.ofLp) ∘ WithLp.toLp p := rfl
    rw [hcomp]
    exact hb_lip.continuous.comp (PiLp.continuous_toLp p _)
  have hM_nn : 0 ≤ M :=
    ((isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩).trans
      (hα_le 0 ⟨le_rfl, zero_le_one⟩)
  rw [maxSpectralRisk_eq_sComonotoneCoupling hα hb_compat hb_mono hb_cont hμ_supp,
    maxSpectralRisk_eq_sComonotoneCoupling hα hb_compat hb_mono hb_cont hν_supp]
  let lam : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure lam := ⟨by simp [lam]⟩
  let G_μ : ℝ → Fin d → ℝ := fun t i ↦ comonotoneCoord S_pos μ i t
  let G_ν : ℝ → Fin d → ℝ := fun t i ↦ comonotoneCoord S_pos ν i t
  have hG_μ_meas : Measurable G_μ := Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos μ i
  have hG_ν_meas : Measurable G_ν := Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos ν i
  let γ_μ : Measure (Fin d → ℝ) := sComonotoneCoupling S_pos μ
  let γ_ν : Measure (Fin d → ℝ) := sComonotoneCoupling S_pos ν
  have _ : IsProbabilityMeasure γ_μ :=
    (isMultiCoupling_sComonotoneCoupling S_pos μ).isProbabilityMeasure ⟨0, NeZero.pos d⟩
  have _ : IsProbabilityMeasure γ_ν :=
    (isMultiCoupling_sComonotoneCoupling S_pos ν).isProbabilityMeasure ⟨0, NeZero.pos d⟩
  have _ : IsProbabilityMeasure (γ_μ.map b) :=
    ⟨by rw [Measure.map_apply hb_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have _ : IsProbabilityMeasure (γ_ν.map b) :=
    ⟨by rw [Measure.map_apply hb_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hid_int : ∀ {ρ : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (ρ i)],
      (∀ i, ρ i (Set.Icc (a_lo i) (a_hi i)) = 1) →
      Integrable id ((sComonotoneCoupling S_pos ρ).map b) := by
    intro ρ _ hρ_supp
    have hρ_coup := isMultiCoupling_sComonotoneCoupling S_pos ρ
    have _ : IsProbabilityMeasure (sComonotoneCoupling S_pos ρ) :=
      hρ_coup.isProbabilityMeasure ⟨0, NeZero.pos d⟩
    have hcomp_box : IsCompact (box a_lo a_hi) := by
      rw [box_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨B_b, hB_b⟩ := hcomp_box.exists_bound_of_continuousOn hb_cont.continuousOn
    have hb_int : Integrable b (sComonotoneCoupling S_pos ρ) :=
      (integrable_const B_b).mono' hb_cont.aestronglyMeasurable
        ((ae_mem_box_of_isMultiCoupling hρ_supp hρ_coup).mono fun x hx ↦ hB_b x hx)
    exact (integrable_map_measure aestronglyMeasurable_id hb_cont.measurable.aemeasurable).mpr
      hb_int
  let η : Measure (ℝ × ℝ) := lam.map (fun t ↦ (b (G_μ t), b (G_ν t)))
  have hpair_meas : Measurable (fun t ↦ (b (G_μ t), b (G_ν t))) :=
    (hb_cont.measurable.comp hG_μ_meas).prodMk (hb_cont.measurable.comp hG_ν_meas)
  have hη_coup : TauCeti.IsCoupling η (γ_μ.map b) (γ_ν.map b) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hpair_meas,
        show γ_μ = lam.map G_μ from sComonotoneCoupling_def S_pos μ,
        Measure.map_map hb_cont.measurable hG_μ_meas]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hpair_meas,
        show γ_ν = lam.map G_ν from sComonotoneCoupling_def S_pos ν,
        Measure.map_map hb_cont.measurable hG_ν_meas]
      rfl
  have hcoord_lint : ∀ i : Fin d,
      ∫⁻ t, edist (G_μ t i) (G_ν t i) ^ pr ∂lam =
        TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr := by
    intro i
    have h_enorm : ∀ u v : ℝ, edist u v = ‖u - v‖ₑ := fun u v ↦ by
      rw [edist_dist, dist_eq_norm_sub, ← dist_zero_right, ← edist_dist, edist_zero_right]
    by_cases hi : i ∈ S_pos
    · have hfn : (fun t ↦ edist (G_μ t i) (G_ν t i) ^ pr) =
          fun t ↦ ‖(μ i).quantile t - (ν i).quantile t‖ₑ ^ pr := by
        ext t; simp [G_μ, G_ν, hi, h_enorm]
      rw [hfn]
      exact (TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
        hp_one (μ i) (ν i)).symm
    · have _ : IsProbabilityMeasure ((μ i).map Neg.neg) :=
        ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      have _ : IsProbabilityMeasure ((ν i).map Neg.neg) :=
        ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      have hae_neg : (fun t ↦ edist (G_μ t i) (G_ν t i) ^ pr) =ᵐ[lam]
          fun t ↦ ‖((μ i).map Neg.neg).quantile t - ((ν i).map Neg.neg).quantile t‖ₑ ^ pr := by
        filter_upwards [quantile_map_neg_ae (μ i), quantile_map_neg_ae (ν i)] with t htμ htν
        simp only [G_μ, G_ν, comonotoneCoord_of_notMem hi, htμ, htν]
        rw [show -(μ i).quantile (1 - t) - -(ν i).quantile (1 - t) =
          -((μ i).quantile (1 - t) - (ν i).quantile (1 - t)) by ring, eNorm_neg, h_enorm]
      rw [lintegral_congr_ae hae_neg]
      rw [← TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
        hp_one ((μ i).map Neg.neg) ((ν i).map Neg.neg)]
      exact congrArg (· ^ pr) (TauCeti.wassersteinEDist_map_eq
        (Homeomorph.neg ℝ).measurableEmbedding isometry_neg (μ i) (ν i))
  have hW_rpow_le : TauCeti.wassersteinEDist p (γ_μ.map b) (γ_ν.map b) ^ pr ≤
      (K : ℝ≥0∞) ^ pr * ∑ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr := by
    refine (TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp_ne_zero hp_ne_top
      hη_coup).trans ?_
    rw [lintegral_map (measurable_edist.pow_const pr) hpair_meas]
    have hpt : ∀ t : ℝ, edist (b (G_μ t)) (b (G_ν t)) ^ pr ≤
        (K : ℝ≥0∞) ^ pr * ∑ i : Fin d, edist (G_μ t i) (G_ν t i) ^ pr := fun t ↦ by
      let xt : PiLp p (fun _ : Fin d ↦ ℝ) := WithLp.toLp p (G_μ t)
      let yt : PiLp p (fun _ : Fin d ↦ ℝ) := WithLp.toLp p (G_ν t)
      have hlip_t : edist (b (G_μ t)) (b (G_ν t)) ≤ (K : ℝ≥0∞) * edist xt yt := hb_lip xt yt
      have hed_lp : edist xt yt ^ pr = ∑ i : Fin d, edist (G_μ t i) (G_ν t i) ^ pr := by
        rw [PiLp.edist_eq_sum hpr_pos xt yt, ← ENNReal.rpow_mul,
          one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
      calc edist (b (G_μ t)) (b (G_ν t)) ^ pr
          ≤ ((K : ℝ≥0∞) * edist xt yt) ^ pr := ENNReal.rpow_le_rpow hlip_t hpr_pos.le
        _ = (K : ℝ≥0∞) ^ pr * edist xt yt ^ pr := ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
        _ = (K : ℝ≥0∞) ^ pr * ∑ i : Fin d, edist (G_μ t i) (G_ν t i) ^ pr := by rw [hed_lp]
    have hterm_meas : ∀ i : Fin d, Measurable (fun t ↦ edist (G_μ t i) (G_ν t i) ^ pr) :=
      fun i ↦ (measurable_edist.comp ((measurable_comonotoneCoord S_pos μ i).prodMk
        (measurable_comonotoneCoord S_pos ν i))).pow_const pr
    calc ∫⁻ t, edist (b (G_μ t)) (b (G_ν t)) ^ pr ∂lam
        ≤ ∫⁻ t, (K : ℝ≥0∞) ^ pr * (∑ i : Fin d, edist (G_μ t i) (G_ν t i) ^ pr) ∂lam :=
          lintegral_mono hpt
      _ = (K : ℝ≥0∞) ^ pr * ∫⁻ t, (∑ i : Fin d, edist (G_μ t i) (G_ν t i) ^ pr) ∂lam :=
          lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hterm_meas i)
      _ = (K : ℝ≥0∞) ^ pr * ∑ i : Fin d, ∫⁻ t, edist (G_μ t i) (G_ν t i) ^ pr ∂lam := by
          rw [lintegral_finsetSum Finset.univ (f := fun i t ↦ edist (G_μ t i) (G_ν t i) ^ pr)
            fun i _ ↦ hterm_meas i]
      _ = (K : ℝ≥0∞) ^ pr * ∑ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr := by
          simp_rw [hcoord_lint]
  have hW_le : TauCeti.wassersteinEDist p (γ_μ.map b) (γ_ν.map b) ≤
      (K : ℝ≥0∞) * (∑ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr) ^ (1 / pr) := by
    have hr := ENNReal.rpow_le_rpow hW_rpow_le (one_div_nonneg.mpr hpr_pos.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpr_pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one] at hr
    exact hr
  have hWi_ne_top : ∀ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ≠ ⊤ := fun i ↦ by
    have hmom_μ : TauCeti.HasFiniteMoment p (μ i) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ)
        (Metric.isBounded_Icc (a_lo i) (a_hi i))
        (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hμ_supp i)))
    have hmom_ν : TauCeti.HasFiniteMoment p (ν i) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ)
        (Metric.isBounded_Icc (a_lo i) (a_hi i))
        (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr (hν_supp i)))
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hmom_μ).mp hmom_ν
  have hsum_ne_top : (∑ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg hpr_pos.le (hWi_ne_top i)
  have hrhs_ne_top :
      (K : ℝ≥0∞) * (∑ i : Fin d, TauCeti.wassersteinEDist p (μ i) (ν i) ^ pr) ^ (1 / pr) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpr_pos.le) hsum_ne_top)
  have hWb_ne_top : TauCeti.wassersteinEDist p (γ_μ.map b) (γ_ν.map b) ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_ne_top hW_le
  have hWb_real : (TauCeti.wassersteinEDist p (γ_μ.map b) (γ_ν.map b)).toReal ≤
      (K : ℝ) * (∑ i : Fin d,
        (TauCeti.wassersteinEDist p (μ i) (ν i)).toReal ^ pr) ^ (1 / pr) := by
    refine (ENNReal.toReal_mono hrhs_ne_top hW_le).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
      ENNReal.toReal_sum fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg hpr_pos.le (hWi_ne_top i)]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.toReal_rpow _ pr).symm
  calc |ProbabilityTheory.spectralRiskMeasure α (γ_μ.map b) -
          ProbabilityTheory.spectralRiskMeasure α (γ_ν.map b)|
      ≤ M * (TauCeti.wassersteinEDist p (γ_μ.map b) (γ_ν.map b)).toReal :=
        abs_spectralRiskMeasure_sub_le_wasserstein hα hα_le (hid_int hμ_supp) (hid_int hν_supp)
          hp_one hWb_ne_top
    _ ≤ M * ((K : ℝ) * (∑ i : Fin d,
          (TauCeti.wassersteinEDist p (μ i) (ν i)).toReal ^ pr) ^ (1 / pr)) :=
        mul_le_mul_of_nonneg_left hWb_real hM_nn
    _ = M * (K : ℝ) * (∑ i : Fin d,
          (TauCeti.wassersteinEDist p (μ i) (ν i)).toReal ^ pr) ^ (1 / pr) :=
        (mul_assoc _ _ _).symm

/-- **Proposition 32 (`\label{prop:continiuty}`, real exponent `1 ≤ p < ∞`)**: real-exponent
formulation of `abs_maxSpectralRisk_sub_le_wasserstein_piLp` for `p : ℝ` (`1 ≤ p`), eliminating
any auxiliary `Fact` typeclass parameter:
`|maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
  M * K * (∑ i, (wassersteinEDist (ENNReal.ofReal p) (μ i) (ν i)).toReal ^ p) ^ (1 / p)`. -/
theorem abs_maxSpectralRisk_sub_le_wasserstein_lp {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 ≤ p)
    {K : ℝ≥0} {M : ℝ} {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ m ∈ Set.Icc (0 : ℝ) 1, α m ≤ M)
    {a_lo a_hi : Fin d → ℝ} {S_pos : Set (Fin d)} {b : (Fin d → ℝ) → ℝ}
    (hb_compat : IsCompatibleWrt a_lo a_hi S_pos b)
    (hb_mono : IsCoordMonotoneWrt a_lo a_hi S_pos b)
    (hb_lip : ∀ x y : Fin d → ℝ,
      |b x - b y| ≤ (K : ℝ) * (∑ i : Fin d, |x i - y i| ^ p) ^ (1 / p))
    {μ ν : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_supp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1)
    (hν_supp : ∀ i, ν i (Set.Icc (a_lo i) (a_hi i)) = 1) :
    |maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
      M * (K : ℝ) *
        (∑ i : Fin d,
          (TauCeti.wassersteinEDist (ENNReal.ofReal p) (μ i) (ν i)).toReal ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hlip_pi : LipschitzWith K
      (b ∘ WithLp.ofLp : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) → ℝ) := by
    intro x y
    let u : Fin d → ℝ := WithLp.ofLp x
    let v : Fin d → ℝ := WithLp.ofLp y
    change edist (b u) (b v) ≤ (K : ℝ≥0∞) * edist x y
    rw [edist_dist, Real.dist_eq, PiLp.edist_eq_sum (by rw [htr]; exact hp_pos), htr]
    have hcoord : ∀ i : Fin d, edist (x i) (y i) ^ p = ENNReal.ofReal (|u i - v i| ^ p) := by
      intro i
      rw [show x i = u i from rfl, show y i = v i from rfl, edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    simp_rw [hcoord, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p]
    rw [ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hb_lip u v)
  have h := abs_maxSpectralRisk_sub_le_wasserstein_piLp (p := ENNReal.ofReal p)
    ENNReal.ofReal_ne_top hα hα_le hb_compat hb_mono hlip_pi hμ_supp hν_supp
  rwa [htr] at h

/-- **Proposition 32 (`\label{prop:continiuty}`, `p = 1` specialization)**: for `p = 1`, the
marginal `1`-Wasserstein Lipschitz bound reads
`|maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
  M * K * ∑ i, (wassersteinEDist 1 (μ i) (ν i)).toReal`,
matching display eq. (18) verbatim. -/
theorem abs_maxSpectralRisk_sub_le_wasserstein_one {d : ℕ} [NeZero d]
    {K : ℝ≥0} {M : ℝ} {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hα_le : ∀ m ∈ Set.Icc (0 : ℝ) 1, α m ≤ M)
    {a_lo a_hi : Fin d → ℝ} {S_pos : Set (Fin d)} {b : (Fin d → ℝ) → ℝ}
    (hb_compat : IsCompatibleWrt a_lo a_hi S_pos b)
    (hb_mono : IsCoordMonotoneWrt a_lo a_hi S_pos b)
    (hb_lip : LipschitzWith K (b ∘ WithLp.ofLp : PiLp 1 (fun _ : Fin d ↦ ℝ) → ℝ))
    {μ ν : Fin d → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ_supp : ∀ i, μ i (Set.Icc (a_lo i) (a_hi i)) = 1)
    (hν_supp : ∀ i, ν i (Set.Icc (a_lo i) (a_hi i)) = 1) :
    |maxSpectralRisk α b μ - maxSpectralRisk α b ν| ≤
      M * (K : ℝ) * ∑ i : Fin d, (TauCeti.wassersteinEDist 1 (μ i) (ν i)).toReal := by
  have h := abs_maxSpectralRisk_sub_le_wasserstein_piLp (p := 1) ENNReal.one_ne_top hα hα_le
    hb_compat hb_mono hb_lip hμ_supp hν_supp
  simpa using h

end Papers.arxiv_2211_07694
