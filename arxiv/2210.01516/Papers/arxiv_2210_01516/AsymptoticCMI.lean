module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2210_01516.CMIProjection
public import Papers.arxiv_2210_01516.CMITaylorAndChiSquared
public import Papers.arxiv_2210_01516.ConditionalPermutation
public import Papers.arxiv_2210_01516.ConditionalRandomization
public import Papers.arxiv_2210_01516.CovarianceOrdering
public import Papers.arxiv_2210_01516.CRValidity
public import Papers.arxiv_2210_01516.EmpiricalCMIMLE
public import Papers.arxiv_2210_01516.EmpiricalSample
public import Papers.arxiv_2210_01516.ExchangeableRank
public import Papers.arxiv_2210_01516.Preliminaries
public import Papers.arxiv_2210_01516.SimulationModels
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Asymptotic Chi-Squared Distribution of Empirical CMI and Remark 4 Bootstrap Schemes

Asymptotic chi-squared distribution theory for $2n\,\mathrm{CMI}(\hat p^*)$ (Theorem 6
`\label{CMI_conv}` and `\eqref{equation_cmi_bootstrap_distribution}` of `arXiv:2210.01516v2`)
for both Conditional Permutation (CP) and Conditional Randomisation (CR), together with the
Remark 4 resampling schemes (`bootstrap.X` and `CIB`) and joint non-vacuity witnesses on the
Section 5 simulation models, under standard Lean axioms.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Sec. 4 Thm. 6 (`\label{CMI_conv}`, ll. 376–421, `\eqref{equation_cmi_bootstrap_distribution}`):
  `tendstoInDistribution_two_mul_cmiFunctional_of_tendstoInDistribution`,
  `tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_isGoodSamplePath`,
  `ae_tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_iid`,
  `tendstoInDistribution_two_mul_cmiFunctional_crResample_of_isGoodSamplePath`,
  `ae_tendstoInDistribution_two_mul_cmiFunctional_crResample_of_iid`,
  `hasLaw_cmiQuadraticForm_eq_sum_eigenvalues`.
* Sec. 4 Remark 4 (ll. 424–432): `empiricalPMFXGivenZ`, `bootstrapXResampleMeasure`,
  `cibResampleMeasure`, `integral_empiricalProb_bootstrapXResampleMeasure`,
  `integral_empiricalProb_cibResampleMeasure`, `cibResampleMeasure_maximizes_likelihood`,
  `cmiHessian_mul_multinomialCenteredCov_ciProjectionVec`, `bootstrapXJointMeasure`,
  `cibJointMeasure`, `exists_bootstrapX_pvalue_invalid`, `exists_cib_pvalue_invalid`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

/-! ### 1. Measurability and Vanishing CMI Gradient and Functional Helpers -/

section VanishingCMI

variable {𝒳 𝒴 𝒵 : Type*}

/-- `cmiFunctional` is Borel measurable on `EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)`. -/
theorem measurable_cmiFunctional [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] :
    Measurable (cmiFunctional (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵)) := by
  rw [show cmiFunctional (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵) = fun q ↦ ∑ w, q w * Real.log (q w *
      (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) / ((∑ y, q (w.1, y, w.2.2)) *
        (∑ x, q (x, w.2.1, w.2.2)))) from funext cmiFunctional_def]; fun_prop

/-- Relation `cmiFunctional q = ∑ w, q w * cmiGrad q w`. -/
theorem cmiFunctional_eq_sum_mul_cmiGrad [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) : cmiFunctional q = ∑ w, q w * cmiGrad q w := by
  rw [cmiFunctional_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [cmiGrad_apply]

/-- The CMI gradient vanishes unconditionally at `empiricalCIProb sample` for every $n \ge 0$. -/
@[simp]
theorem cmiGrad_empiricalCIProb [Fintype 𝒳] [Fintype 𝒴] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : cmiGrad (empiricalCIProb sample) = 0 := by
  ext ⟨x, y, z⟩; rcases eq_or_ne (sampleCountZ sample z : ℝ) 0 with hz | hz
  · have hci (x' : 𝒳) (y' : 𝒴) : empiricalCIProb sample (x', y', z) = 0 := by
      rw [empiricalCIProb_eq_div]; push_cast; simp [hz]
    rw [cmiGrad_apply, PiLp.zero_apply]; simp_rw [Fintype.sum_prod_type, hci]; simp
  · have hy (x' : 𝒳) : (∑ y' : 𝒴, empiricalCIProb sample (x', y', z)) =
        (sampleCountXZ sample x' z : ℝ) / n := by
      simp_rw [empiricalCIProb_eq_div]; push_cast; rw [← Finset.sum_div, ← Finset.mul_sum,
        ← Nat.cast_sum, sum_sampleCountYZ]
      by_cases hn : (n : ℝ) = 0 <;> [simp [hn]; field_simp [hz, hn]]
    have hxy : (∑ u : 𝒳 × 𝒴, empiricalCIProb sample (u.1, u.2, z)) =
        (sampleCountZ sample z : ℝ) / n := by
      simp_rw [Fintype.sum_prod_type, hy, ← Finset.sum_div, ← Nat.cast_sum, sum_sampleCountXZ]
    have hx : (∑ x' : 𝒳, empiricalCIProb sample (x', y, z)) =
        (sampleCountYZ sample y z : ℝ) / n := by
      simp_rw [empiricalCIProb_eq_div]; push_cast; rw [← Finset.sum_div, ← Finset.sum_mul,
        ← Nat.cast_sum, sum_sampleCountXZ, mul_div_mul_left _ _ hz]
    rw [cmiGrad_apply, PiLp.zero_apply, hxy, hy x, hx, empiricalCIProb_eq_div]; push_cast
    rw [show (sampleCountXZ sample x z : ℝ) * (sampleCountYZ sample y z : ℝ) /
        ((sampleCountZ sample z : ℝ) * n) * ((sampleCountZ sample z : ℝ) / n) =
        ((sampleCountXZ sample x z : ℝ) / n) * ((sampleCountYZ sample y z : ℝ) / n) from by
      by_cases hn : (n : ℝ) = 0 <;> [simp [hn]; field_simp [hz, hn]], Real.log_div_self]

/-- `cmiFunctional` vanishes unconditionally at `empiricalCIProb sample` for every $n \ge 0$. -/
@[simp]
theorem cmiFunctional_empiricalCIProb [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : cmiFunctional (empiricalCIProb sample) = 0 := by
  rw [cmiFunctional_eq_sum_mul_cmiGrad, cmiGrad_empiricalCIProb]; simp

/-- Under full support `∀ w, 0 < p w`, `cmiGrad (empiricalTrueCIProb p sample) = 0`. -/
theorem cmiGrad_empiricalTrueCIProb [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cmiGrad (empiricalTrueCIProb p sample) = 0 := by
  ext ⟨x, y, z⟩
  have hy (x' : 𝒳) : (∑ y' : 𝒴, empiricalTrueCIProb p sample (x', y', z)) =
      condProbXGivenZ p x' z * ((sampleCountZ sample z : ℝ) / n) := by
    simp_rw [empiricalTrueCIProb_eq, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
      sum_sampleCountYZ]
  rw [cmiGrad_apply, PiLp.zero_apply, show (∑ u : 𝒳 × 𝒴, empiricalTrueCIProb p sample
        (u.1, u.2, z)) = (sampleCountZ sample z : ℝ) / n from by
      simp_rw [Fintype.sum_prod_type, hy, ← Finset.sum_mul, sum_condProbXGivenZ hp z, one_mul],
    hy x, show (∑ x' : 𝒳, empiricalTrueCIProb p sample (x', y, z)) =
        (sampleCountYZ sample y z : ℝ) / n from by
      simp_rw [empiricalTrueCIProb_eq, ← Finset.sum_mul, sum_condProbXGivenZ hp z, one_mul],
    empiricalTrueCIProb_eq, mul_assoc, mul_comm ((sampleCountYZ sample y z : ℝ) / n),
    ← mul_assoc, Real.log_div_self]

/-- Under full support `∀ w, 0 < p w`, `cmiFunctional (empiricalTrueCIProb p sample) = 0`. -/
theorem cmiFunctional_empiricalTrueCIProb [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cmiFunctional (empiricalTrueCIProb p sample) = 0 := by
  rw [cmiFunctional_eq_sum_mul_cmiGrad, cmiGrad_empiricalTrueCIProb hp]; simp

end VanishingCMI

/-! ### 2. General Second-Order Taylor Chi-Squared Weak-Limit Transfer -/

section SecondOrderChiSquared

/-- Under symmetry of `H`, PSD `S`, and `(H * S)^2 = H * S`, `0 ≤ (H * S).trace`. -/
theorem trace_mul_nonneg_of_idemp {ι : Type*} [Fintype ι] {H S : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hS : S.PosSemidef) (hidemp : (H * S) * (H * S) = H * S) :
    0 ≤ (H * S).trace := by
  classical
  obtain ⟨k, hk, _⟩ := hasLaw_inner_toEuclideanLin_multivariateGaussian_of_idemp hH hS hidemp
    (HasLaw.id (μ := multivariateGaussian 0 S))
  exact hk ▸ Nat.cast_nonneg k

private lemma exists_eventually_measureReal_norm_ge_lt_of_tendsto {F Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {X : (n : ℕ) → Ω n → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X atTop Z P P') {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, (P n).real {ω | R ≤ ‖X n ω‖} < η := by
  have hnorm := hXZ.continuous_comp continuous_norm
  let C : ℕ → Set ℝ := fun M ↦ Set.Ici ((M : ℝ) + 1)
  have hi : (⋂ M : ℕ, C M) = ∅ := Set.iInter_eq_empty_iff.mpr fun x ↦
    let ⟨m, hm⟩ := exists_nat_gt x; ⟨m, fun hx ↦ absurd (hx.trans_lt hm) (by linarith)⟩
  have htend : Tendsto (fun M : ℕ ↦ ((⟨P'.map (fun ω' ↦ ‖Z ω'‖), inferInstance⟩ :
      ProbabilityMeasure ℝ) : Measure ℝ) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hi, measure_empty] using tendsto_measure_iInter_atTop (s := C)
      (fun _ ↦ isClosed_Ici.nullMeasurableSet) (fun _ _ _ _ hx ↦ le_trans (by gcongr) hx)
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨M, hM⟩ :=
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hnorm.tendsto isClosed_Ici).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))))] with n hn
  change (Measure.map ((fun a ↦ ‖a‖) ∘ X n) (P n)) (C M) < ENNReal.ofReal η at hn
  rw [Measure.map_apply_of_aemeasurable (hnorm.forall_aemeasurable n) measurableSet_Ici] at hn
  exact ENNReal.toReal_lt_of_lt_ofReal hn

/-- **General second-order Taylor chi-squared weak-limit theorem**: if `p` has full support,
`S` is PSD with `H * S` idempotent (`H = cmiHessian (ciProjectionVec p)`),
`pHat n → ciProjectionVec p` with `cmiFunctional (pHat n) = 0` and `cmiGrad (pHat n) = 0`
eventually, and `√n • (q_n n - pHat n) ⇒ N(0, S)`, then
`2 * n * cmiFunctional (q_n n) ⇒ chiSquaredMeasure (H * S).trace`. -/
theorem tendstoInDistribution_two_mul_cmiFunctional_of_tendstoInDistribution
    {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {S : Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ} (hS : S.PosSemidef)
    (hidemp : (cmiHessian (ciProjectionVec p) * S) * (cmiHessian (ciProjectionVec p) * S) =
      cmiHessian (ciProjectionVec p) * S)
    {q_n : (n : ℕ) → Ω n → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hq_meas : ∀ n, AEMeasurable (q_n n) (Q n)) {pHat : ℕ → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hpHat_lim : Tendsto pHat atTop (𝓝 (ciProjectionVec p)))
    (hf₀ : ∀ᶠ n in atTop, cmiFunctional (pHat n) = 0)
    (hg₀ : ∀ᶠ n in atTop, cmiGrad (pHat n) = 0)
    (hweak : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (q_n n ω - pHat n))
      atTop (fun x : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ x) Q (multivariateGaussian 0 S)) :
    @TendstoInDistribution ℕ ℝ ℝ Ω _ _ _ _ _
      (fun (n : ℕ) ω ↦ 2 * (n : ℝ) * cmiFunctional (q_n n ω)) atTop (fun x : ℝ ↦ x) Q _
      (chiSquaredMeasure (cmiHessian (ciProjectionVec p) * S).trace)
      (isProbabilityMeasure_chiSquaredMeasure
        (trace_mul_nonneg_of_idemp (isSymm_cmiHessian _) hS hidemp)) := by
  let H := cmiHessian (ciProjectionVec p); have hH_symm := isSymm_cmiHessian (ciProjectionVec p)
  let _ := isProbabilityMeasure_chiSquaredMeasure (trace_mul_nonneg_of_idemp hH_symm hS hidemp)
  let g : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) → ℝ := fun x ↦ ⟪x, H.toEuclideanLin x⟫
  let X_n : (n : ℕ) → Ω n → ℝ := fun n ω ↦ g (Real.sqrt (n : ℝ) • (q_n n ω - pHat n))
  let Y_n : (n : ℕ) → Ω n → ℝ := fun n ω ↦ 2 * (n : ℝ) * cmiFunctional (q_n n ω)
  have hX_weak := hweak.continuous_comp (continuous_id.inner
    (LinearMap.continuous_of_finiteDimensional H.toEuclideanLin) : Continuous g)
  change TendstoInDistribution X_n atTop g Q (multivariateGaussian 0 S) at hX_weak
  have hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Q n).real {ω | ε ≤ dist (Y_n n ω) (X_n n ω)}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨R, hR1, hR_ev⟩ := exists_eventually_measureReal_norm_ge_lt_of_tendsto hweak hη
    let ε₁ : ℝ := ε / (2 * R ^ 2); have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ, hδ_pos, hball, hhess⟩ :=
      exists_ball_ciProjectionVec_subset_posOrthant_cmiHessian_le hp hε₁
    filter_upwards [hR_ev, hpHat_lim.eventually (Metric.ball_mem_nhds _ (half_pos hδ_pos)),
      ((tendsto_const_nhds (x := R)).div_atTop (tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (half_pos hδ_pos)),
      hf₀, hg₀, eventually_gt_atTop 0] with n hRn hpHat_ball hRn_lt hfn hgn hn_pos
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hsub : {ω | ε ≤ dist (Y_n n ω) (X_n n ω)} ⊆
        {ω | R ≤ ‖Real.sqrt (n : ℝ) • (q_n n ω - pHat n)‖} := by
      intro ω hω; by_contra hle; simp only [Set.mem_ofPred_eq, not_le] at hle
      have hq_d : q_n n ω ∈ Metric.ball (ciProjectionVec p) δ := by
        rw [Metric.mem_ball, norm_smul, Real.norm_of_nonneg hsq.le] at *
        linarith [dist_triangle (q_n n ω) (pHat n) (ciProjectionVec p),
          dist_eq_norm (q_n n ω) (pHat n), ((lt_div_iff₀' hsq).mpr hle).trans hRn_lt]
      have hX : X_n n ω = (n : ℝ) * g (q_n n ω - pHat n) := by
        dsimp only [X_n, g]; rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        linear_combination g (q_n n ω - pHat n) * Real.mul_self_sqrt n.cast_nonneg
      refine not_le_of_gt (calc dist (Y_n n ω) (X_n n ω)
        _ = (n : ℝ) * |2 * cmiFunctional (q_n n ω) - g (q_n n ω - pHat n)| := by
            rw [Real.dist_eq, show Y_n n ω - X_n n ω = (n : ℝ) * (2 * cmiFunctional (q_n n ω) -
                g (q_n n ω - pHat n)) from by dsimp only [Y_n]; rw [hX]; ring,
              abs_mul, abs_of_nonneg n.cast_nonneg]
        _ ≤ (n : ℝ) * (ε₁ * ‖q_n n ω - pHat n‖ ^ 2) := mul_le_mul_of_nonneg_left
            (abs_two_mul_cmiFunctional_sub_quadForm_le hball hhess (Metric.ball_subset_ball
              (half_le_self hδ_pos.le) (Metric.mem_ball.mpr hpHat_ball)) hq_d hfn hgn)
            n.cast_nonneg
        _ = ε₁ * ‖Real.sqrt (n : ℝ) • (q_n n ω - pHat n)‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hsq.le, mul_pow, Real.sq_sqrt n.cast_nonneg]; ring
        _ ≤ ε₁ * R ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle.le 2) hε₁.le
        _ < ε := by
            rw [show ε₁ * R ^ 2 = ε / 2 by
              dsimp [ε₁]; field_simp [(zero_lt_one.trans_le hR1).ne']]; exact half_lt_self hε) hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub).trans_lt hRn
  have hY_weak := tendstoInDistribution_of_tendsto_measure_dist_ge hX_weak (fun n ↦
    (measurable_cmiFunctional.comp_aemeasurable (hq_meas n)).const_mul (2 * (n : ℝ))) hdist
  obtain ⟨k, hk, hlaw⟩ := hasLaw_inner_toEuclideanLin_multivariateGaussian_of_idemp hH_symm hS
    hidemp (HasLaw.id (μ := multivariateGaussian 0 S))
  change HasLaw g (chiSquaredMeasure (k : ℝ)) (multivariateGaussian 0 S) at hlaw; rw [hk] at hlaw
  have hpm : ∀ h1 h2, (⟨(multivariateGaussian 0 S).map g, h1⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure (H * S).trace).map id, h2⟩ := fun _ _ ↦
    ProbabilityMeasure.toMeasure_injective (hlaw.map_eq.trans Measure.map_id.symm)
  exact ⟨hY_weak.forall_aemeasurable, aemeasurable_id, hpm _ _ ▸ hY_weak.tendsto⟩

end SecondOrderChiSquared

/-! ### 3. Theorem 6 (`CMI_conv`): CP, CR, and Spectral Form -/

section Theorem6CPCRAndSpectral

/-- **Theorem 6 (`\label{CMI_conv}`, CP, good-sample-path version)**: along any `seq` satisfying
`IsGoodSamplePath p seq` under `∀ w, 0 < p w`, $2n\,\mathrm{CMI}(\hat p^*)$ under
`cpResampleMeasure` converges in distribution to `chiSquaredMeasure df`. -/
theorem tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_isGoodSamplePath
    {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵}
    (hgood : IsGoodSamplePath p seq) :
    @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → 𝒳 × 𝒴 × 𝒵) _ _ _ _ _
      (fun (n : ℕ) s ↦ 2 * (n : ℝ) * cmiFunctional (empiricalProb s)) atTop (fun x : ℝ ↦ x)
      (fun n ↦ cpResampleMeasure (fun i : Fin n ↦ seq i)) _
      (chiSquaredMeasure (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 :
        ℕ) : ℝ)) (isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)) := by
  classical
  have hres := tendstoInDistribution_two_mul_cmiFunctional_of_tendstoInDistribution hp
    (posSemidef_cpCovMatrix p) (cmiHessian_mul_cpCovMatrix_idemp hp)
    (fun n ↦ (measurable_of_countable _).aemeasurable) (hgood.tendsto_empiricalCIProb hp)
    (Eventually.of_forall fun _ ↦ cmiFunctional_empiricalCIProb _)
    (Eventually.of_forall fun _ ↦ cmiGrad_empiricalCIProb _)
    (tendstoInDistribution_cpResample_of_isGoodSamplePath hp hgood)
  let _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg
    ((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵))
  let _ := isProbabilityMeasure_chiSquaredMeasure (trace_mul_nonneg_of_idemp
    (isSymm_cmiHessian (ciProjectionVec p)) (posSemidef_cpCovMatrix p)
    (cmiHessian_mul_cpCovMatrix_idemp hp))
  exact ⟨hres.forall_aemeasurable, aemeasurable_id,
    by simpa only [trace_cmiHessian_mul_cpCovMatrix hp] using hres.tendsto⟩

/-- **Theorem 6 (`\label{CMI_conv}`, CP, almost-sure i.i.d. version)**: for `P`-a.e. `ω`,
$2n\,\mathrm{CMI}(\hat p^*)$ under `cpResampleMeasure` converges in distribution to
`chiSquaredMeasure ((|𝒳| - 1) * (|𝒴| - 1) * |𝒵|)`. -/
theorem ae_tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_iid
    {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → Ω → 𝒳 × 𝒴 × 𝒵} (hmeas : ∀ n, Measurable (seq n)) (hindep : iIndepFun seq P)
    (hlaw : ∀ n, P.map (seq n) = p.toMeasure) :
    ∀ᵐ ω ∂P, @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → 𝒳 × 𝒴 × 𝒵) _ _ _ _ _
        (fun (n : ℕ) s ↦ 2 * (n : ℝ) * cmiFunctional (empiricalProb s)) atTop (fun x : ℝ ↦ x)
        (fun n ↦ cpResampleMeasure (fun i : Fin n ↦ seq i ω)) _
        (chiSquaredMeasure (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 :
          ℕ) : ℝ)) (isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)) :=
  (ae_isGoodSamplePath_of_iid hmeas hindep hlaw).mono fun _ hω ↦
    tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_isGoodSamplePath hp hω

/-- **Theorem 6 (`\label{CMI_conv}`, CR, good-sample-path version)**: along any `seq` satisfying
`IsGoodSamplePath p seq` under `∀ w, 0 < p w`, $2n\,\mathrm{CMI}(\hat p^*)$ under
`crResampleMeasure (condPMFXGivenZ p hp)` converges in distribution to `chiSquaredMeasure df`. -/
theorem tendstoInDistribution_two_mul_cmiFunctional_crResample_of_isGoodSamplePath
    {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) {seq : ℕ → 𝒳 × 𝒴 × 𝒵} (hgood : IsGoodSamplePath p seq) :
    @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → 𝒳 × 𝒴 × 𝒵) _ _ _ _ _
      (fun (n : ℕ) s ↦ 2 * (n : ℝ) * cmiFunctional (empiricalProb s)) atTop (fun x : ℝ ↦ x)
      (fun n ↦ crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i)) _
      (chiSquaredMeasure (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 :
        ℕ) : ℝ)) (isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)) := by
  classical
  have hres := tendstoInDistribution_two_mul_cmiFunctional_of_tendstoInDistribution hp
    (posSemidef_crCovMatrix p) (cmiHessian_mul_crCovMatrix_idemp hp)
    (fun n ↦ (measurable_of_countable _).aemeasurable) hgood.tendsto_empiricalTrueCIProb
    (Eventually.of_forall fun _ ↦ cmiFunctional_empiricalTrueCIProb hp _)
    (Eventually.of_forall fun _ ↦ cmiGrad_empiricalTrueCIProb hp _)
    (tendstoInDistribution_crResample_of_isGoodSamplePath hp hgood)
  let _ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg
    ((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵))
  let _ := isProbabilityMeasure_chiSquaredMeasure (trace_mul_nonneg_of_idemp
    (isSymm_cmiHessian (ciProjectionVec p)) (posSemidef_crCovMatrix p)
    (cmiHessian_mul_crCovMatrix_idemp hp))
  exact ⟨hres.forall_aemeasurable, aemeasurable_id,
    by simpa only [trace_cmiHessian_mul_crCovMatrix hp] using hres.tendsto⟩

/-- **Theorem 6 (`\label{CMI_conv}`, CR, almost-sure i.i.d. version)**: for `P`-a.e. `ω`,
$2n\,\mathrm{CMI}(\hat p^*)$ under `crResampleMeasure (condPMFXGivenZ p hp)` converges in
distribution to `chiSquaredMeasure ((|𝒳| - 1) * (|𝒴| - 1) * |𝒵|)`. -/
theorem ae_tendstoInDistribution_two_mul_cmiFunctional_crResample_of_iid
    {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    {seq : ℕ → Ω → 𝒳 × 𝒴 × 𝒵} (hmeas : ∀ n, Measurable (seq n)) (hindep : iIndepFun seq P)
    (hlaw : ∀ n, P.map (seq n) = p.toMeasure) :
    ∀ᵐ ω ∂P, @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → 𝒳 × 𝒴 × 𝒵) _ _ _ _ _
        (fun (n : ℕ) s ↦ 2 * (n : ℝ) * cmiFunctional (empiricalProb s)) atTop (fun x : ℝ ↦ x)
        (fun n ↦ crResampleMeasure (condPMFXGivenZ p hp) (fun i : Fin n ↦ seq i ω)) _
        (chiSquaredMeasure (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 :
          ℕ) : ℝ)) (isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)) :=
  (ae_isGoodSamplePath_of_iid hmeas hindep hlaw).mono fun _ hω ↦
    tendstoInDistribution_two_mul_cmiFunctional_crResample_of_isGoodSamplePath hp hω

/-- **Spectral representation (`\eqref{equation_cmi_bootstrap_distribution}`)**:
for `S = cpCovMatrix p` or `crCovMatrix p` and `Z ~ N(0, S)`, `⟪Z, H Z⟫` has the law of
`∑ j, λ_j Z_j^2` with `λ_j ∈ {0, 1}` eigenvalues of `CFC.sqrt S * H * CFC.sqrt S`
(`(|𝒳|-1)*(|𝒴|-1)*|𝒵|` equal `1`), matching `chiSquaredMeasure ((|𝒳|-1)*(|𝒴|-1)*|𝒵|)`. -/
theorem hasLaw_cmiQuadraticForm_eq_sum_eigenvalues
    {Ω 𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] [MeasurableSpace Ω] {P : Measure Ω} {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) {S : Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ}
    (hS : S = cpCovMatrix p ∨ S = crCovMatrix p)
    {Z : Ω → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    let H := cmiHessian (ciProjectionVec p)
    let hB : (CFC.sqrt S * H * CFC.sqrt S).IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S
      ((Matrix.isHermitian_iff_isSymm (A := H)).mpr (isSymm_cmiHessian (ciProjectionVec p)))
    HasLaw (fun ω ↦ ⟪Z ω, H.toEuclideanLin (Z ω)⟫)
      ((Measure.pi fun _ : 𝒳 × 𝒴 × 𝒵 ↦ gaussianReal (0 : ℝ) 1).map
        (fun c : 𝒳 × 𝒴 × 𝒵 → ℝ ↦ ∑ j : 𝒳 × 𝒴 × 𝒵, hB.eigenvalues j * c j ^ 2)) P ∧
    (∀ j : 𝒳 × 𝒴 × 𝒵, hB.eigenvalues j = 0 ∨ hB.eigenvalues j = 1) ∧
    (Finset.univ.filter fun j : 𝒳 × 𝒴 × 𝒵 ↦ hB.eigenvalues j = 1).card =
      (Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 ∧
    (Measure.pi fun _ : 𝒳 × 𝒴 × 𝒵 ↦ gaussianReal (0 : ℝ) 1).map
        (fun c : 𝒳 × 𝒴 × 𝒵 → ℝ ↦ ∑ j : 𝒳 × 𝒴 × 𝒵, hB.eigenvalues j * c j ^ 2) =
      chiSquaredMeasure
        (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 : ℕ) : ℝ) := by
  intro H hB
  have hS_psd := hS.elim (· ▸ posSemidef_cpCovMatrix p) (· ▸ posSemidef_crCovMatrix p)
  have hidemp : (H * S) * (H * S) = H * S := hS.elim
    (· ▸ cmiHessian_mul_cpCovMatrix_idemp hp) (· ▸ cmiHessian_mul_crCovMatrix_idemp hp)
  have htr : (H * S).trace = (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) *
      Fintype.card 𝒵 : ℕ) : ℝ) := hS.elim (· ▸ trace_cmiHessian_mul_cpCovMatrix hp)
    (· ▸ trace_cmiHessian_mul_crCovMatrix hp)
  let R := CFC.sqrt S; let B := R * H * R
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS_psd.nonneg
  have hB3 : B * B * B = B * B := by
    rw [show B * B * B = R * ((H * (R * R)) * (H * (R * R))) * H * R by
        simp only [B, Matrix.mul_assoc], hRR, hidemp, ← hRR]; simp only [B, Matrix.mul_assoc]
  have heig : ∀ j, hB.eigenvalues j = 0 ∨ hB.eigenvalues j = 1 := fun j ↦ by
    let v := hB.eigenvectorBasis j
    have hv1 : B.toEuclideanLin v = hB.eigenvalues j • v := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
    have hstep {M : Matrix _ _ ℝ} {c : ℝ} (hM : M.toEuclideanLin v = c • v) :
        (M * B).toEuclideanLin v = (c * hB.eigenvalues j) • v := by
      simp only [Matrix.toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      change M.toEuclideanLin (B.toEuclideanLin v) = _
      rw [hv1, map_smul, hM, smul_smul, mul_comm]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hn := hB.eigenvectorBasis.orthonormal.norm_eq_one j; change ‖v‖ = 1 at hn
      rw [h0, norm_zero] at hn; norm_num at hn
    have hlam : hB.eigenvalues j * hB.eigenvalues j * hB.eigenvalues j =
        hB.eigenvalues j * hB.eigenvalues j := smul_left_injective ℝ hv_ne
      (by dsimp only; rw [← hstep (hstep hv1), hB3, hstep hv1])
    rcases mul_eq_zero.mp (show hB.eigenvalues j ^ 2 * (hB.eigenvalues j - 1) = 0 by
      linear_combination hlam) with h | h <;>
      [exact Or.inl (sq_eq_zero_iff.mp h); exact Or.inr (sub_eq_zero.mp h)]
  let S₁ : Finset (𝒳 × 𝒴 × 𝒵) := Finset.univ.filter fun j ↦ hB.eigenvalues j = 1
  have hS₁ (j) : hB.eigenvalues j = if j ∈ S₁ then 1 else 0 := by
    rcases heig j with hj | hj <;> simp [S₁, hj]
  have hcard : (S₁.card : ℝ) = (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) *
      Fintype.card 𝒵 : ℕ) : ℝ) := by
    have htr1 := hB.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at htr1
    rw [← show (∑ j, hB.eigenvalues j) = (S₁.card : ℝ) from by
        simp_rw [hS₁, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter],
      ← htr1, hS_psd.trace_sqrt_mul_mul_sqrt H, htr]
  have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
    ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
      Subtype.val_injective) (fun j : S₁ ↦ ⟨(measurable_pi_apply j.1).aemeasurable,
      (measurePreserving_eval (fun _ : 𝒳 × 𝒴 × 𝒵 ↦ gaussianReal (0 : ℝ) 1) j.1).map_eq⟩)
  rw [Fintype.card_coe, hcard] at hchi
  refine ⟨hasLaw_inner_toEuclideanLin_eq_sum_eigenvalues (isSymm_cmiHessian _) hZ, heig,
    Nat.cast_injective hcard, ?_⟩
  rw [show (fun c : 𝒳 × 𝒴 × 𝒵 → ℝ ↦ ∑ j, hB.eigenvalues j * c j ^ 2) =
      fun c ↦ ∑ j : S₁, c j.1 ^ 2 from funext fun c ↦ by
    simp_rw [hS₁, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]; exact (Finset.sum_coe_sort S₁ (fun j ↦ c j ^ 2)).symm]
  exact hchi.map_eq

end Theorem6CPCRAndSpectral

/-! ### 4. Remark 4: `bootstrap.X` and Conditional Independence Bootstrap (`CIB`) -/

section Remark4BootstrapAndCIB

variable {𝒳 𝒴 𝒵 : Type*}

/-- Every observed index $i : \mathrm{Fin}\,n$ witnesses $n(Z_i) > 0$. -/
theorem sampleCountZ_pos_of_index {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (i : Fin n) :
    0 < sampleCountZ sample (sample i).2.2 := by
  classical
  rw [sampleCountZ_eq_card_filter, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

section EmpiricalPMF

variable [Fintype 𝒳] [Nonempty 𝒳]

/-- Empirical conditional PMF $\hat p(x \mid z)$ on $\mathcal{X}$, equal to
`empiricalCondXGivenZ sample x z` when $n(z) > 0$ and uniform on empty strata ($n(z) = 0$). -/
def empiricalPMFXGivenZ {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (z : 𝒵) : PMF 𝒳 :=
  if hz : 0 < sampleCountZ sample z then
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (empiricalCondXGivenZ sample x z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by rw [empiricalCondXGivenZ_def]; positivity,
        show (∑ x : 𝒳, empiricalCondXGivenZ sample x z) = 1 from by
          simp only [empiricalCondXGivenZ_def, ← Finset.sum_div, ← Nat.cast_sum,
            sum_sampleCountXZ]; exact div_self (Nat.cast_ne_zero.mpr hz.ne'),
        ENNReal.ofReal_one])
  else PMF.ofFintype (fun _ : 𝒳 ↦ (Fintype.card 𝒳 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Evaluation of `empiricalPMFXGivenZ` on any non-empty stratum $n(z) > 0$. -/
theorem empiricalPMFXGivenZ_apply_of_pos {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) {z : 𝒵}
    (hz : 0 < sampleCountZ sample z) (x : 𝒳) :
    empiricalPMFXGivenZ sample z x = ENNReal.ofReal (empiricalCondXGivenZ sample x z) := by
  simp [empiricalPMFXGivenZ, hz]

/-- Real mass `(empiricalPMFXGivenZ sample z x).toReal` equals `empiricalCondXGivenZ sample x z`
when $n(z) > 0$. -/
theorem toReal_empiricalPMFXGivenZ_of_pos {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) {z : 𝒵}
    (hz : 0 < sampleCountZ sample z) (x : 𝒳) :
    (empiricalPMFXGivenZ sample z x).toReal = empiricalCondXGivenZ sample x z := by
  rw [empiricalPMFXGivenZ_apply_of_pos sample hz x,
    ENNReal.toReal_ofReal (by rw [empiricalCondXGivenZ_def]; positivity)]

/-- At every observed index $i : \mathrm{Fin}\,n$, `empiricalPMFXGivenZ` evaluates to
`empiricalCondXGivenZ` at $z = Z_i$. -/
theorem toReal_empiricalPMFXGivenZ_at_index {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (i : Fin n)
    (x : 𝒳) : (empiricalPMFXGivenZ sample (sample i).2.2 x).toReal =
      empiricalCondXGivenZ sample x (sample i).2.2 :=
  toReal_empiricalPMFXGivenZ_of_pos sample (sampleCountZ_pos_of_index sample i) x

end EmpiricalPMF

/-- **Remark 4 (CIB Hessian–covariance identity)**: `cmiHessian (ciProjectionVec p) *
multinomialCenteredCov (ciProjectionVec p) = cmiHessian (ciProjectionVec p) * crCovMatrix p`. -/
theorem cmiHessian_mul_multinomialCenteredCov_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) :
    cmiHessian (ciProjectionVec p) * multinomialCenteredCov (ciProjectionVec p) =
      cmiHessian (ciProjectionVec p) * crCovMatrix p := by
  ext ⟨x, y, z⟩ ⟨x'', y'', z''⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun b : 𝒴 × 𝒵 ↦ cmiHessian (ciProjectionVec p)
    (x, y, z) (_, b.1, b.2) * multinomialCenteredCov (ciProjectionVec p) (_, b.1, b.2)
      (x'', y'', z''))]
  have hcol (x' : 𝒳) (y' : 𝒴) : (∑ z' : 𝒵, cmiHessian (ciProjectionVec p) (x, y, z)
      (x', y', z') * multinomialCenteredCov (ciProjectionVec p) (x', y', z') (x'', y'', z'')) =
      cmiHessian (ciProjectionVec p) (x, y, z) (x', y', z) *
        multinomialCenteredCov (ciProjectionVec p) (x', y', z) (x'', y'', z'') :=
    Finset.sum_eq_single z (fun _ _ hz ↦ by rw [cmiHessian_ciProjectionVec_apply hp,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz, zero_mul])
      fun h ↦ absurd (Finset.mem_univ z) h
  have hprod (x' : 𝒳) (y' : 𝒴) :
      cmiHessian (ciProjectionVec p) (x, y, z) (x', y', z) * ciProjectionVec p (x', y', z) =
        ((if x = x' then 1 else 0) - condProbXGivenZ p x' z) *
          ((if y = y' then 1 else 0) - condProbYGivenZ p y' z) := by
    rw [cmiHessian_ciProjectionVec_apply hp, ciProjectionVec_apply]; simp only [↓reduceIte]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy] <;>
      field_simp [(condProbXGivenZ_pos hp x' z).ne', (condProbYGivenZ_pos hp y' z).ne',
        (marginalZ_pos hp z).ne']
  simp_rw [hcol, multinomialCenteredCov_apply, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    hprod]
  have hsum2 : (∑ x' : 𝒳, ∑ y' : 𝒴, ((if x = x' then 1 else 0) - condProbXGivenZ p x' z) *
      ((if y = y' then 1 else 0) - condProbYGivenZ p y' z) * ciProjectionVec p (x'', y'', z'')) =
      0 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp [sum_condProbYGivenZ hp z]
  rw [hsum2, sub_zero]; simp_rw [cmiHessian_mul_crCovMatrix_apply hp, mul_ite, mul_one, mul_zero]
  by_cases hzz : z = z'' <;> simp [hzz, Prod.ext_iff, ite_and]

section Resampling

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]

private lemma integral_empiricalProb_eq_inv_sum_indicator [MeasurableSingletonClass 𝒳]
    [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵] {n : ℕ}
    (μ : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) [IsProbabilityMeasure μ] (a : 𝒳 × 𝒴 × 𝒵) :
    ∫ s, empiricalProb s a ∂μ = (n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ s, ({a} : Set (𝒳 × 𝒴 × 𝒵)).indicator (fun _ ↦ (1 : ℝ)) (s i) ∂μ := by
  classical
  simp_rw [show ∀ s, empiricalProb s a = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ({a} : Set (𝒳 × 𝒴 × 𝒵)).indicator (fun _ ↦ (1 : ℝ)) (s i) from fun s ↦ by
    rw [empiricalProb_apply, sampleCountXYZ_eq_card_filter, Finset.card_filter, Nat.cast_sum,
      div_eq_inv_mul]; simp [Set.indicator_apply]]
  rw [integral_const_mul]; congr 1; exact integral_finsetSum Finset.univ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator
      ((measurableSet_singleton a).preimage (measurable_pi_apply i))

private lemma integral_indicator_eval_singleton {n : ℕ} {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure (Fin n → α)) (i : Fin n) (a : α) :
    ∫ s, ({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) (s i) ∂μ =
      (μ.map (Function.eval i)).real {a} := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_const.indicator (measurableSet_singleton a)).aestronglyMeasurable,
    integral_indicator (measurableSet_singleton a), setIntegral_const, smul_eq_mul, mul_one]

private lemma isMarkovKernel_ofFunOfCountable_pi {α β : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] {B : ℕ}
    (k : α → Measure β) [∀ a, IsProbabilityMeasure (k a)] :
    IsMarkovKernel (Kernel.ofFunOfCountable fun a ↦ Measure.pi fun _ : Fin B ↦ k a) :=
  ⟨fun a ↦ by change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ k a); infer_instance⟩

section BootstrapX

variable [Fintype 𝒳] [Nonempty 𝒳]

/-- **Remark 4 (`bootstrap.X`) resampling measure**: draws $X_i^* \sim \hat p(\cdot \mid Z_i)$
independently while holding $(Y_i, Z_i)_{i=1}^n$ fixed. -/
def bootstrapXResampleMeasure {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    Measure (Fin n → 𝒳 × 𝒴 × 𝒵) := crResampleMeasure (empiricalPMFXGivenZ sample) sample

/-- Definitional formula for `bootstrapXResampleMeasure`. -/
theorem bootstrapXResampleMeasure_def {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    bootstrapXResampleMeasure sample =
      crResampleMeasure (empiricalPMFXGivenZ sample) sample := by rfl

/-- `bootstrapXResampleMeasure sample` is a probability measure. -/
scoped instance instIsProbabilityMeasureBootstrapXResampleMeasure {n : ℕ}
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : IsProbabilityMeasure (bootstrapXResampleMeasure sample) := by
  rw [bootstrapXResampleMeasure_def]; infer_instance

section Singleton

variable [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]

/-- Under `bootstrapXResampleMeasure sample`, the conditional expectation of `empiricalProb s a`
equals `empiricalCIProb sample a` for every $n \ge 0$ and every cell `a`. -/
theorem integral_empiricalProb_bootstrapXResampleMeasure {n : ℕ} (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (a : 𝒳 × 𝒴 × 𝒵) :
    ∫ s, empiricalProb s a ∂(bootstrapXResampleMeasure sample) = empiricalCIProb sample a := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [empiricalProb_apply, sampleCountXYZ_eq_card_filter]
    rw [empiricalCIProb_eq_div]; simp
  · rw [integral_empiricalProb_eq_inv_sum_indicator]
    have hterm (i : Fin n) : ∫ s, ({a} : Set (𝒳 × 𝒴 × 𝒵)).indicator (fun _ ↦ (1 : ℝ)) (s i)
        ∂(bootstrapXResampleMeasure sample) = if (sample i).2.1 = a.2.1 ∧
          (sample i).2.2 = a.2.2 then empiricalCondXGivenZ sample a.1 a.2.2 else 0 := by
      let ι_i : 𝒳 → 𝒳 × 𝒴 × 𝒵 := fun x ↦ (x, (sample i).2.1, (sample i).2.2)
      have hι : Measurable ι_i := measurable_id.prodMk measurable_const
      rw [integral_indicator_eval_singleton _ i a, bootstrapXResampleMeasure_def,
        crResampleMeasure_def, (measurePreserving_eval _ i).map_eq, ← PMF.toMeasure_map ι_i _ hι,
        measureReal_def, Measure.map_apply hι (measurableSet_singleton a)]
      by_cases hyz : (sample i).2 = a.2
      · rw [show ι_i ⁻¹' {a} = {a.1} from Set.ext fun x ↦ by
            simp [ι_i, Prod.ext_iff, congrArg Prod.fst hyz, congrArg Prod.snd hyz],
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨congrArg Prod.fst hyz, congrArg Prod.snd hyz⟩ h,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          toReal_empiricalPMFXGivenZ_at_index, congrArg Prod.snd hyz]
      · rw [show ι_i ⁻¹' {a} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x (hx : ι_i x = a) ↦
            hyz (by rw [← hx]), measure_empty, ENNReal.toReal_zero, ite_eq_right_iff.mpr fun
            (h : (sample i).2.1 = a.2.1 ∧ (sample i).2.2 = a.2.2) ↦ absurd (Prod.ext h.1 h.2) hyz]
    have hcnt : (Finset.univ.filter fun i : Fin n ↦ (sample i).2.1 = a.2.1 ∧
        (sample i).2.2 = a.2.2).card = sampleCountYZ sample a.2.1 a.2.2 := by
      rw [sampleCountYZ_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rcases a with ⟨ax, ay, az⟩; simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hcnt, empiricalCIProb_eq_div, empiricalCondXGivenZ_def]
    push_cast; by_cases hcz : (sampleCountZ sample az : ℝ) = 0
    · simp [hcz, Nat.eq_zero_of_le_zero ((sampleCountYZ_le_sampleCountZ sample ay az).trans_eq
        (Nat.cast_eq_zero.mp hcz))]
    · field_simp [hcz, (Nat.cast_ne_zero.mpr hn.ne')]

/-- Joint law of $S_0 \sim p^{\otimes n}$ and $B$ conditionally independent `bootstrap.X`
resamples $(S_1^*, \dots, S_B^*)$. -/
def bootstrapXJointMeasure [Countable 𝒴] [Countable 𝒵] (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd (Kernel.ofFunOfCountable
    fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ bootstrapXResampleMeasure s₀)

/-- Definitional formula for `bootstrapXJointMeasure`. -/
theorem bootstrapXJointMeasure_def [Countable 𝒴] [Countable 𝒵] (n B : ℕ)
    (p : PMF (𝒳 × 𝒴 × 𝒵)) : bootstrapXJointMeasure n B p =
      (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd (Kernel.ofFunOfCountable
        fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦
          Measure.pi fun _ : Fin B ↦ bootstrapXResampleMeasure s₀) := by rfl

/-- `bootstrapXJointMeasure n B p` is a probability measure. -/
scoped instance instIsProbabilityMeasureBootstrapXJointMeasure [Countable 𝒴] [Countable 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) : IsProbabilityMeasure (bootstrapXJointMeasure n B p) := by
  have := isMarkovKernel_ofFunOfCountable_pi (B := B)
    (bootstrapXResampleMeasure (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵) (n := n))
  rw [bootstrapXJointMeasure_def]; infer_instance

end Singleton

end BootstrapX

section CIB

variable [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]

/-- **Remark 4 (CIB) resampling measure**: draws $(X_i^*, Y_i^*, Z_i^*)_{i=1}^n$ i.i.d. from
$\hat p_{ci} = \mathrm{ciProjection}(\hat p)$. -/
def cibResampleMeasure {n : ℕ} (hn : 0 < n) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    Measure (Fin n → 𝒳 × 𝒴 × 𝒵) :=
  Measure.pi fun _ : Fin n ↦ (ciProjection (empiricalPMF hn sample)).toMeasure

/-- Definitional formula for `cibResampleMeasure`. -/
theorem cibResampleMeasure_def {n : ℕ} (hn : 0 < n) (sample : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cibResampleMeasure hn sample =
      Measure.pi fun _ : Fin n ↦ (ciProjection (empiricalPMF hn sample)).toMeasure := by rfl

/-- `cibResampleMeasure hn sample` is a probability measure. -/
scoped instance instIsProbabilityMeasureCibResampleMeasure {n : ℕ} (hn : 0 < n)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) : IsProbabilityMeasure (cibResampleMeasure hn sample) := by
  rw [cibResampleMeasure_def]; infer_instance

/-- Every coordinate marginal of `cibResampleMeasure hn sample` equals
`(ciProjection (empiricalPMF hn sample)).toMeasure`. -/
theorem cibResampleMeasure_map_eval {n : ℕ} (hn : 0 < n) (sample : Fin n → 𝒳 × 𝒴 × 𝒵)
    (i : Fin n) : (cibResampleMeasure hn sample).map (Function.eval i) =
      (ciProjection (empiricalPMF hn sample)).toMeasure := by
  rw [cibResampleMeasure_def]; exact (measurePreserving_eval _ i).map_eq

/-- **Remark 4 (Constrained MLE characterization of CIB)**: each coordinate of
`cibResampleMeasure hn sample` is distributed as `ciProjection (empiricalPMF hn sample)`, which
uniquely maximizes `sampleLogLikelihood sample` over full-support distributions in `ciFamily`. -/
theorem cibResampleMeasure_maximizes_likelihood {n : ℕ} (hn : 0 < n) {sample : Fin n → 𝒳 × 𝒴 × 𝒵}
    (hpos : ∀ x y z, 0 < sampleCountXYZ sample x y z) {q : PMF (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ ciFamily) (hq_pos : ∀ w, 0 < q w) :
    (∀ i : Fin n, (cibResampleMeasure hn sample).map (Function.eval i) =
        (ciProjection (empiricalPMF hn sample)).toMeasure) ∧
      sampleLogLikelihood sample q ≤
        sampleLogLikelihood sample (ciProjection (empiricalPMF hn sample)) ∧
      (sampleLogLikelihood sample q =
          sampleLogLikelihood sample (ciProjection (empiricalPMF hn sample)) ↔
        q = ciProjection (empiricalPMF hn sample)) :=
  ⟨cibResampleMeasure_map_eval hn sample,
    sampleLogLikelihood_le_ciProjection_empiricalPMF hn hpos hq hq_pos,
    sampleLogLikelihood_eq_ciProjection_empiricalPMF_iff hn hpos hq hq_pos⟩

section Singleton

variable [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]

/-- Singleton probability mass under `cibResampleMeasure`. -/
theorem cibResampleMeasure_singleton {n : ℕ} (hn : 0 < n) (sample s' : Fin n → 𝒳 × 𝒴 × 𝒵) :
    cibResampleMeasure hn sample {s'} =
      ∏ i : Fin n, ciProjection (empiricalPMF hn sample) (s' i) := by
  rw [cibResampleMeasure_def, show ({s'} : Set _) = Set.univ.pi fun i ↦ {s' i} by
      ext; simp [funext_iff], Measure.pi_pi]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Under `cibResampleMeasure hn sample`, the conditional expectation of `empiricalProb s a`
equals `empiricalCIProb sample a` for every $n > 0$ and every cell `a`. -/
theorem integral_empiricalProb_cibResampleMeasure {n : ℕ} (hn : 0 < n)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) (a : 𝒳 × 𝒴 × 𝒵) :
    ∫ s, empiricalProb s a ∂(cibResampleMeasure hn sample) = empiricalCIProb sample a := by
  rw [integral_empiricalProb_eq_inv_sum_indicator]; simp_rw [integral_indicator_eval_singleton
    _ _ a, cibResampleMeasure_map_eval hn sample, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    ← jointProb_def (ciProjection (empiricalPMF hn sample)) a.1 a.2.1 a.2.2,
    jointProb_ciProjection_empiricalPMF hn sample a.1 a.2.1 a.2.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Joint law of $S_0 \sim p^{\otimes n}$ and $B$ conditionally independent `CIB` resamples
$(S_1^*, \dots, S_B^*)$. -/
def cibJointMeasure (n B : ℕ) (hn : 0 < n) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd (Kernel.ofFunOfCountable
    fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ cibResampleMeasure hn s₀)

/-- Definitional formula for `cibJointMeasure`. -/
theorem cibJointMeasure_def (n B : ℕ) (hn : 0 < n) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cibJointMeasure n B hn p = (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd
      (Kernel.ofFunOfCountable fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦
        Measure.pi fun _ : Fin B ↦ cibResampleMeasure hn s₀) := by rfl

/-- `cibJointMeasure n B hn p` is a probability measure. -/
scoped instance instIsProbabilityMeasureCibJointMeasure (n B : ℕ) (hn : 0 < n)
    (p : PMF (𝒳 × 𝒴 × 𝒵)) : IsProbabilityMeasure (cibJointMeasure n B hn p) := by
  have := isMarkovKernel_ofFunOfCountable_pi (B := B)
    (cibResampleMeasure (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵) hn)
  rw [cibJointMeasure_def]; infer_instance

end Singleton

end CIB

end Resampling

private lemma fin10_sampleCountXZ_of_ne {s₀ : Fin 2 → Fin 10 × Fin 2 × Fin 1}
    (hne : (s₀ 0).1 ≠ (s₀ 1).1) (x : Fin 10) :
    sampleCountXZ s₀ x 0 = if x = (s₀ 0).1 ∨ x = (s₀ 1).1 then 1 else 0 := by
  rw [sampleCountXZ_eq_card_filter, Finset.card_filter, Fin.sum_univ_two]
  simp only [Subsingleton.elim _ (0 : Fin 1), and_true]
  by_cases h0 : (s₀ 0).1 = x <;> by_cases h1 : (s₀ 1).1 = x <;>
    [exact absurd (h0.trans h1.symm) hne; simp [h0, h1, Ne.symm h1];
      simp [h0, h1, Ne.symm h0]; simp [h0, h1, Ne.symm h0, Ne.symm h1]]

private lemma fin10_collision_of_pi (s₀ : Fin 2 → Fin 10 × Fin 2 × Fin 1)
    (hne : (s₀ 0).1 ≠ (s₀ 1).1) (μx : PMF (Fin 10))
    (resamp : Measure (Fin 2 → Fin 10 × Fin 2 × Fin 1))
    (hmap : resamp.map (fun s i ↦ (s i).1) = Measure.pi fun _ : Fin 2 ↦ μx.toMeasure)
    (hμx : ∀ x, μx x = if x = (s₀ 0).1 ∨ x = (s₀ 1).1 then ENNReal.ofReal (1 / 2) else 0) :
    ENNReal.ofReal (1 / 2) ≤ resamp {s₁ | (s₁ 0).1 = (s₁ 1).1} := by
  let ν : Measure (Fin 2 → Fin 10) := Measure.pi fun _ : Fin 2 ↦ μx.toMeasure
  have hsing (c) (hc : c = (s₀ 0).1 ∨ c = (s₀ 1).1) : ν {fun _ ↦ c} = ENNReal.ofReal (1 / 4) := by
    rw [show ({fun _ : Fin 2 ↦ c} : Set _) = Set.univ.pi fun _ ↦ {c} by ext; simp [funext_iff],
      Measure.pi_pi]; simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), hμx,
      ite_eq_left_iff.mpr fun h ↦ absurd hc h, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; norm_num
  have hle : ENNReal.ofReal (1 / 2) ≤ ν {g : Fin 2 → Fin 10 | g 0 = g 1} := calc
    ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    _ = ν ({fun _ ↦ (s₀ 0).1} ∪ {fun _ ↦ (s₀ 1).1}) := by
      rw [measure_union (Set.disjoint_singleton.mpr fun h ↦ hne (congrFun h 0))
        (measurableSet_singleton _), hsing _ (Or.inl rfl), hsing _ (Or.inr rfl)]
    _ ≤ ν {g : Fin 2 → Fin 10 | g 0 = g 1} := measure_mono fun _ h ↦ h.elim (· ▸ rfl) (· ▸ rfl)
  dsimp only [ν] at hle
  rwa [← hmap, Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete] at hle

private lemma joint_fin10_pvalue_invalid_of_kernel
    (resamp : (Fin 2 → Fin 10 × Fin 2 × Fin 1) → Measure (Fin 2 → Fin 10 × Fin 2 × Fin 1))
    [∀ s₀, IsProbabilityMeasure (resamp s₀)]
    (hres : ∀ s₀ : Fin 2 → Fin 10 × Fin 2 × Fin 1, (s₀ 0).1 ≠ (s₀ 1).1 →
      ENNReal.ofReal (1 / 2) ≤ resamp s₀ {s₁ | (s₁ 0).1 = (s₁ 1).1}) :
    ∃ (p : PMF (Fin 10 × Fin 2 × Fin 1)) (T : (Fin 2 → Fin 10 × Fin 2 × Fin 1) → ℝ) (α : ℝ),
      (∀ w, 0 < p w) ∧ IsCondIndepPMF p ∧ Measurable T ∧
      (∀ (σ : Equiv.Perm (Fin 2)) s, T (s ∘ σ) = T s) ∧ 0 < α ∧ α < 1 ∧
      let μ := (Measure.pi fun _ : Fin 2 ↦ p.toMeasure).compProd
        (Kernel.ofFunOfCountable fun s₀ ↦ Measure.pi fun _ : Fin 2 ↦ resamp s₀)
      α < μ.real {q | resampledPValue T q.1 q.2 ≤ α} := by
  let S₀ := Fin 2 → Fin 10 × Fin 2 × Fin 1
  let p : PMF (Fin 10 × Fin 2 × Fin 1) := PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 20)) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp)
  have hp_ci : IsCondIndepPMF p := by
    rw [isCondIndepPMF_iff_ennreal]; intro _ _ _; simp [p, Finset.sum_const, nsmul_eq_mul]; ring
  let T : S₀ → ℝ := fun s ↦ (({(s 0).1, (s 1).1} : Finset (Fin 10)).card : ℝ)
  have hT_perm (σ : Equiv.Perm (Fin 2)) (s : S₀) : T (s ∘ σ) = T s := by
    dsimp [T]; congr 1; have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1 <;> simp_all [Finset.pair_comm]
  let P₀ := Measure.pi fun _ : Fin 2 ↦ p.toMeasure
  let κ := Kernel.ofFunOfCountable fun s₀ : S₀ ↦ Measure.pi fun _ : Fin 2 ↦ resamp s₀
  let _ := isMarkovKernel_ofFunOfCountable_pi (B := 2) resamp; let μ := P₀.compProd κ
  let E : Set (S₀ × (Fin 2 → S₀)) := {q | resampledPValue T q.1 q.2 ≤ 2 / 3}
  let A : Set S₀ := {s₀ | (s₀ 0).1 ≠ (s₀ 1).1}; let C : Set S₀ := {s₁ | (s₁ 0).1 = (s₁ 1).1}
  have hsub1 (a b : ℝ) (hb : 0 ≤ b) (h : a + b = 1) :
      ENNReal.ofReal a = 1 - ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hb]; congr 1; linarith
  have hE_ge : ENNReal.ofReal (3 / 4) * P₀ A ≤ μ E := by
    rw [Measure.compProd_apply MeasurableSet.of_discrete, show ENNReal.ofReal (3 / 4) * P₀ A =
        ∫⁻ _ in A, ENNReal.ofReal (3 / 4) ∂P₀ by rw [setLIntegral_const, mul_comm]]
    refine (setLIntegral_mono_ae (measurable_of_countable _).aemeasurable (ae_of_all P₀ fun s₀
        (hs₀ : (s₀ 0).1 ≠ (s₀ 1).1) ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
    have hsub : (Set.univ.pi fun _ : Fin 2 ↦ Cᶜ)ᶜ ⊆ Prod.mk s₀ ⁻¹' E := by
      intro sStar hsStar; change resampledPValue T s₀ sStar ≤ 2 / 3
      obtain ⟨b₀, hb₀⟩ : ∃ b : Fin 2, sStar b ∈ C := by
        by_contra h; exact hsStar fun b _ hb ↦ h ⟨b, hb⟩
      have hTs0 : T s₀ = 2 := by simp [T, Finset.card_pair hs₀]
      have hTs1 : T (sStar b₀) = 1 := by simp [T, show (sStar b₀ 0).1 = (sStar b₀ 1).1 from hb₀]
      have hcle : ((Finset.univ.filter fun b : Fin 2 ↦ T s₀ ≤ T (sStar b)).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card fun b hb ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
          subst heq; linarith [(Finset.mem_filter.mp hb).2], Finset.mem_univ b⟩).trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_fin])
      rw [resampledPValue_eq_card_filter]; push_cast; linarith
    have hc : (resamp s₀) Cᶜ ≤ ENNReal.ofReal (1 / 2) := (prob_compl_eq_one_sub
      MeasurableSet.of_discrete).trans_le ((hsub1 (1 / 2) (1 / 2) (by norm_num)
        (by norm_num)).symm ▸ tsub_le_tsub_left (hres s₀ hs₀) 1)
    have hpi : (κ s₀) (Set.univ.pi fun _ : Fin 2 ↦ Cᶜ) ≤ ENNReal.ofReal (1 / 4) := by
      change (Measure.pi fun _ : Fin 2 ↦ resamp s₀) (Set.univ.pi fun _ : Fin 2 ↦ Cᶜ) ≤ _
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
      exact (mul_le_mul' hc hc).trans_eq (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
    exact ((hsub1 (3 / 4) (1 / 4) (by norm_num) (by norm_num)).symm ▸ (prob_compl_eq_one_sub
      MeasurableSet.of_discrete (μ := κ s₀) (s := Set.univ.pi _)).symm ▸
      tsub_le_tsub_left hpi 1).trans (measure_mono hsub)
  have hP0_A : P₀ A = ENNReal.ofReal (9 / 10) := by
    let S₁ : Set ((Fin 10 × Fin 2 × Fin 1) × (Fin 10 × Fin 2 × Fin 1)) := {q | q.1.1 = q.2.1}
    have hAc : P₀ Aᶜ = (p.toMeasure.prod p.toMeasure) S₁ := by
      rw [show Aᶜ = (MeasurableEquiv.piFinTwo _) ⁻¹' S₁ from Set.ext fun _ ↦ not_ne_iff]
      exact (measurePreserving_piFinTwo fun _ : Fin 2 ↦ p.toMeasure).measure_preimage
        MeasurableSet.of_discrete.nullMeasurableSet
    have hfib (w : Fin 10 × Fin 2 × Fin 1) :
        p.toMeasure {v | w.1 = v.1} = ENNReal.ofReal (1 / 10) := by
      rw [show {v : Fin 10 × Fin 2 × Fin 1 | w.1 = v.1} = {(w.1, 0, 0)} ∪ {(w.1, 1, 0)} by
          ext ⟨x, y, z⟩; fin_cases y <;> simp [Subsingleton.elim z 0, eq_comm],
        measure_union (Set.disjoint_singleton.mpr (by simp)) (measurableSet_singleton _)]
      have hp_at (y : Fin 2) : p.toMeasure {(w.1, y, 0)} = ENNReal.ofReal (1 / 20) := by simp [p]
      rw [hp_at 0, hp_at 1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [← compl_compl A, prob_compl_eq_one_sub MeasurableSet.of_discrete, hAc,
      Measure.prod_apply MeasurableSet.of_discrete,
      hsub1 (9 / 10) (1 / 10) (by norm_num) (by norm_num)]
    congr 1; simp [S₁, hfib]
  have hreal : (2 / 3 : ℝ) < μ.real E := by
    have hle := ENNReal.toReal_mono (measure_ne_top μ E) ((show ENNReal.ofReal (27 / 40) =
      ENNReal.ofReal (3 / 4) * ENNReal.ofReal (9 / 10) by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num) ▸ hP0_A ▸ hE_ge)
    rw [← measureReal_def, ENNReal.toReal_ofReal (by norm_num)] at hle; linarith
  exact ⟨p, T, 2 / 3, fun _ ↦ ENNReal.ofReal_pos.mpr (by norm_num), hp_ci,
    measurable_of_countable T, hT_perm, by norm_num, by norm_num, hreal⟩

/-- **Remark 4 (`bootstrap.X` $p$-value invalidity)**: finite-sample super-uniformity fails under
`bootstrapXJointMeasure` on `Fin 10 × Fin 2 × Fin 1` (`n = 2`, `B = 2`, `α = 2 / 3`). -/
theorem exists_bootstrapX_pvalue_invalid :
    ∃ (p : PMF (Fin 10 × Fin 2 × Fin 1)) (T : (Fin 2 → Fin 10 × Fin 2 × Fin 1) → ℝ) (α : ℝ),
      (∀ w, 0 < p w) ∧ IsCondIndepPMF p ∧ Measurable T ∧
      (∀ (σ : Equiv.Perm (Fin 2)) s, T (s ∘ σ) = T s) ∧ 0 < α ∧ α < 1 ∧
      α < (bootstrapXJointMeasure 2 2 p).real {q | resampledPValue T q.1 q.2 ≤ α} := by
  refine joint_fin10_pvalue_invalid_of_kernel bootstrapXResampleMeasure fun s₀ hne ↦
    fin10_collision_of_pi s₀ hne (empiricalPMFXGivenZ s₀ 0) _ (by
      rw [bootstrapXResampleMeasure_def, crResampleMeasure_def,
        Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
      exact congrArg Measure.pi (funext fun i ↦ by
        rw [PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp, Subsingleton.elim (s₀ i).2.2 0]
        exact congrArg PMF.toMeasure (PMF.map_id _))) fun x ↦ by
    have hcz : sampleCountZ s₀ 0 = 2 := by simpa [Fintype.sum_unique] using sum_sampleCountZ s₀
    rw [empiricalPMFXGivenZ_apply_of_pos s₀ (by omega), empiricalCondXGivenZ_def, hcz,
      fin10_sampleCountXZ_of_ne hne x]; split_ifs <;> norm_num

/-- **Remark 4 (CIB $p$-value invalidity)**: finite-sample super-uniformity fails under
`cibJointMeasure` on `Fin 10 × Fin 2 × Fin 1` (`n = 2`, `B = 2`, `α = 2 / 3`). -/
theorem exists_cib_pvalue_invalid :
    ∃ (p : PMF (Fin 10 × Fin 2 × Fin 1)) (T : (Fin 2 → Fin 10 × Fin 2 × Fin 1) → ℝ) (α : ℝ),
      (∀ w, 0 < p w) ∧ IsCondIndepPMF p ∧ Measurable T ∧
      (∀ (σ : Equiv.Perm (Fin 2)) s, T (s ∘ σ) = T s) ∧ 0 < α ∧ α < 1 ∧
      α < (cibJointMeasure 2 2 (by positivity) p).real {q | resampledPValue T q.1 q.2 ≤ α} := by
  refine joint_fin10_pvalue_invalid_of_kernel (cibResampleMeasure (n := 2) (by positivity))
    fun s₀ hne ↦ ?_
  let μx := (ciProjection (empiricalPMF (n := 2) (by positivity) s₀)).map Prod.fst
  refine fin10_collision_of_pi s₀ hne μx _ (by
      rw [cibResampleMeasure_def, Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]
      exact congrArg Measure.pi (funext fun _ ↦ PMF.toMeasure_map _ _ measurable_fst)) fun x ↦ ?_
  have hcz : sampleCountZ s₀ 0 = 2 := by simpa [Fintype.sum_unique] using sum_sampleCountZ s₀
  have htoR : (μx x).toReal = if x = (s₀ 0).1 ∨ x = (s₀ 1).1 then 1 / 2 else 0 := by
    dsimp only [μx]; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    simp_rw [← jointProb_def, jointProb_ciProjection_empiricalPMF, empiricalCIProb_eq_div]
    push_cast; rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, sum_sampleCountYZ, hcz,
      fin10_sampleCountXZ_of_ne hne x]; split_ifs <;> norm_num
  rw [← ENNReal.ofReal_toReal (μx.apply_ne_top x), htoR]; split_ifs <;> simp

end Remark4BootstrapAndCIB

/-! ### 5. Joint Non-Vacuity Witness on Section 5 Simulation Models -/

section NonVacuity

/-- **Joint non-vacuity witness**: on the Section 5 default $s = 4$ simulation models (`Y to XZ`,
`XZ to Y`, `XY to Z`, `XOR`), the standing full-support assumption `∀ w, 0 < p w` holds
simultaneously with `¬ IsCondIndepPMF p` (and `0 < cmiFunctional (jointProbVec p)`), while the
conditional-independence projection `ciProjection modelXORDefault` simultaneously satisfies
full-support positivity, `IsCondIndepPMF`, and `(Fintype.card _ - 1) * (Fintype.card _ - 1) *
Fintype.card _ = 16` degrees of freedom. -/
theorem exists_nonvacuity_simulationModel_witness :
    ∃ p₀ p₁ : PMF (Fin 2 × Fin 2 × (Fin 4 → Fin 2)),
      (∀ w, 0 < p₀ w) ∧ ¬ IsCondIndepPMF p₀ ∧ 0 < cmiFunctional (jointProbVec p₀) ∧
      (∀ w, 0 < p₁ w) ∧ IsCondIndepPMF p₁ ∧
      (Fintype.card (Fin 2) - 1) * (Fintype.card (Fin 2) - 1) *
        Fintype.card (Fin 4 → Fin 2) = 16 :=
  ⟨modelYToXZDefault, ciProjection modelXORDefault,
    modelYToXZDefault_pos, not_isCondIndepPMF_modelYToXZDefault,
    cmiFunctional_modelYToXZDefault_pos,
    ciProjection_pos modelXORDefault_pos, ciProjection_isCondIndepPMF modelXORDefault,
    by simp⟩

end NonVacuity

end Papers.arxiv_2210_01516

end
