module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Dalle, Léo Baty, Louis Bouvier,
   Axel Parmentier, "Learning with Combinatorial Optimization Layers: a Probabilistic Approach",
   arXiv:2207.13513 (v2), https://arxiv.org/abs/2207.13513. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2207_13513.Defs
public import Papers.arxiv_2207_13513.ImitationLosses
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2207_13513.AdditivePerturbation
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Density
/-! # Multiplicative Log-Normal Perturbation Layers and Conjugate Regularizers
Sign-preserving multiplicative log-normal perturbations on `EuclideanSpace ℝ (Fin d)`,
unbiasedness, differentiation via local log-parameterization, Fenchel conjugate regularization,
and perturbed Fenchel-Young loss subgradients under standard Lean axioms (`arXiv:2207.13513v2`,
, ,
, ,
, ,
). Source discrepancies: left row-scaling by
$\mathrm{diag}((\varepsilon \theta)^{-1})$ in  disagrees
with the true right column-scaled Jacobian; see `README.md#formalization-notes`. -/
public section
namespace Papers.arxiv_2207_13513
open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators InnerProductSpace NNReal ENNReal
local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "μStd(" d ")" => stdGaussian (EuclideanSpace ℝ (Fin d))
variable {d m : ℕ}
/-! ### Sign preservation, unbiasedness, and convex-hull membership -/
/-- Multiplicative log-normal perturbation strictly preserves positive coordinates. -/
theorem multPerturb_pos_iff (ε : ℝ) (θ z : Euc(d)) (i : Fin d) :
    0 < multPerturb ε θ z i ↔ 0 < θ i := by
  rw [multPerturb_apply]; exact mul_pos_iff_of_pos_right (Real.exp_pos _)
/-- Multiplicative log-normal perturbation strictly preserves negative coordinates. -/
theorem multPerturb_neg_iff (ε : ℝ) (θ z : Euc(d)) (i : Fin d) :
    multPerturb ε θ z i < 0 ↔ θ i < 0 := by rw [multPerturb_apply]; exact
  ⟨fun h ↦ neg_of_mul_neg_left h (Real.exp_nonneg _), fun h ↦
    mul_neg_of_neg_of_pos h (Real.exp_pos _)⟩
/-- Multiplicative log-normal perturbation preserves nonzero coordinates. -/
theorem multPerturb_ne_zero_iff (ε : ℝ) (θ z : Euc(d)) (i : Fin d) :
    multPerturb ε θ z i ≠ 0 ↔ θ i ≠ 0 := by
  rw [multPerturb_apply]; exact mul_ne_zero_iff_right (Real.exp_ne_zero _)
private lemma hasLaw_eval (i : Fin d) : HasLaw (fun z : Euc(d) ↦ z i) (gaussianReal 0 1) μStd(d) :=
  { aemeasurable := (EuclideanSpace.proj i).continuous.measurable.aemeasurable, map_eq := by
      have hm : Measurable (fun z : Euc(d) ↦ z i) := (EuclideanSpace.proj i).continuous.measurable
      rw [← map_pi_eq_stdGaussian, Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
      exact (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq }
private lemma lnf_eq_exp_mul (ε : ℝ) (i : Fin d) : (fun z : Euc(d) ↦ logNormalFactor ε z i) =
    fun z ↦ Real.exp (-ε ^ 2 / 2) * Real.exp (ε * z i) :=
  funext fun z ↦ by rw [logNormalFactor_apply, ← Real.exp_add]; congr 1; ring
private lemma int_lnf_coord (ε : ℝ) (i : Fin d) :
    Integrable (fun z : Euc(d) ↦ logNormalFactor ε z i) μStd(d) := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (ε * t)) (μStd(d).map (fun z : Euc(d) ↦ z i)) :=
    (hasLaw_eval i).map_eq.symm ▸ integrable_exp_mul_gaussianReal ε
  exact lnf_eq_exp_mul ε i ▸
    (h1.comp_measurable (EuclideanSpace.proj i).continuous.measurable).const_mul _
private lemma int_lnf (ε : ℝ) : Integrable (logNormalFactor (d := d) ε) μStd(d) :=
  integrable_piLp_iff.mpr (int_lnf_coord ε)
/-- Unbiasedness $\mathbb{E}[e^{\varepsilon Z - \varepsilon^2 \mathbf{1} / 2}] = \mathbf{1}$. -/
theorem integral_logNormalFactor (ε : ℝ) : ∫ z, logNormalFactor ε z ∂μStd(d) = onesVec d := by
  ext i; rw [eval_integral_piLp (int_lnf_coord ε) i, onesVec_apply, lnf_eq_exp_mul,
    integral_const_mul]; have h := mgf_gaussianReal (hasLaw_eval (d := d) i) ε; rw [mgf] at h
  rw [h, ← Real.exp_add, show -ε ^ 2 / 2 + (0 * ε + ↑(1 : ℝ≥0) * ε ^ 2 / 2) = 0 by simp; ring]; simp
/-- Unbiasedness $\mathbb{E}[\theta \odot e^{\varepsilon Z - \varepsilon^2\mathbf{1}/2}]=\theta$. -/
theorem integral_multPerturb (ε : ℝ) (θ : Euc(d)) : ∫ z, multPerturb ε θ z ∂μStd(d) = θ := by
  rw [show (fun z : Euc(d) ↦ multPerturb ε θ z) =
      fun z ↦ Optimization.diagCLM θ.ofLp (logNormalFactor ε z) by
    ext z i; simp [multPerturb_apply, Optimization.diagCLM_apply],
    (Optimization.diagCLM θ.ofLp).integral_comp_comm (int_lnf ε), integral_logNormalFactor]
  ext i; simp [Optimization.diagCLM_apply]
private lemma cont_lnf (ε : ℝ) : Continuous (logNormalFactor (d := d) ε) := (funext
  (logNormalFactor_def ε)) ▸ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    Real.continuous_exp.comp (((EuclideanSpace.proj i).continuous.const_smul ε).sub
      continuous_const))
private lemma cont_mp (ε : ℝ) (θ : Euc(d)) : Continuous (multPerturb ε θ) :=
  (show multPerturb ε θ = Optimization.diagCLM θ.ofLp ∘ logNormalFactor ε by
    ext z i; simp [multPerturb_apply, Optimization.diagCLM_apply]) ▸
    (Optimization.diagCLM θ.ofLp).continuous.comp (cont_lnf ε)
private lemma int_ind_mp (ε : ℝ) {f : Euc(d) → Euc(d)} (hf : Measurable f) (v θ : Euc(d)) :
    Integrable (fun z ↦ ({u | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (multPerturb ε θ z)) μStd(d) :=
  Integrable.of_bound (((measurable_const.indicator (hf (measurableSet_singleton v))).comp
    (cont_mp ε θ).measurable).stronglyMeasurable.aestronglyMeasurable) 1
    (ae_of_all _ fun z ↦ by by_cases hz : f (multPerturb ε θ z) = v <;> simp [Set.indicator, hz])
private lemma sum_ind_eq {E : Type*} [AddCommMonoid E] {V : Finset Euc(d)} {f : Euc(d) → Euc(d)}
    (hfV : ∀ u, f u ∈ V) (g : Euc(d) → E) (u : Euc(d)) :
    ∑ v ∈ V, ({w | f w = v}).indicator (fun _ ↦ g v) u = g (f u) :=
  (Finset.sum_eq_single (f u) (fun v _ hv ↦ by simp [Set.indicator, hv.symm]) fun h ↦
    absurd (hfV u) h).trans (by simp [Set.indicator])
/-- Vertex weights $\widehat{p}_\varepsilon^\odot(v \mid \theta)$ form a simplex weight on $V$. -/
theorem isSimplexWeightOn_perturbedMultiplicativeProb (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    V.IsSimplexWeightOn (fun v ↦ perturbedMultiplicativeProb ε f v θ) := by
  rw [Finset.isSimplexWeightOn_iff]; refine ⟨fun v _ ↦ ?_, ?_⟩
  · rw [perturbedMultiplicativeProb_def]; exact integral_nonneg fun z ↦ by
      by_cases hz : f (multPerturb ε θ z) = v <;> simp [Set.indicator, hz]
  · simp_rw [perturbedMultiplicativeProb_def]; rw [← integral_finsetSum V (fun v _ ↦
      int_ind_mp ε hf_meas v θ), funext fun z ↦ sum_ind_eq hfV (fun _ ↦ (1 : ℝ)) _,
      integral_const, probReal_univ, one_smul]
/-- Expectation decomposition of $\widehat{f}_\varepsilon^\odot(\theta)$ over $\mathcal{V}$. -/
theorem perturbedMultiplicativeLayer_eq_probLayerExpectation (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    perturbedMultiplicativeLayer ε f θ =
      probLayerExpectation V (perturbedMultiplicativeProb ε f) θ := by
  rw [perturbedMultiplicativeLayer_def, probLayerExpectation_def]; simp_rw
    [perturbedMultiplicativeProb_def, ← integral_smul_const, ← integral_finsetSum V (fun v _ ↦
      (int_ind_mp ε hf_meas v θ).smul_const v)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simpa [Set.indicator_apply] using (sum_ind_eq hfV id (multPerturb ε θ z)).symm)
/-- Every output $\widehat{f}_\varepsilon^\odot(\theta)$ belongs to $\mathrm{conv}(\mathcal{V})$. -/
theorem perturbedMultiplicativeLayer_mem_convexHull (ε : ℝ) {V : Finset Euc(d)}
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    perturbedMultiplicativeLayer ε f θ ∈ convexHull ℝ (V : Set Euc(d)) :=
  perturbedMultiplicativeLayer_eq_probLayerExpectation ε hf_meas hfV θ ▸
    probLayerExpectation_mem_convexHull
      (isSimplexWeightOn_perturbedMultiplicativeProb ε hf_meas hfV θ)
/-! ### Log-parameterization chain-rule engine and multiplicative perturbation derivatives -/
private noncomputable def logParamMap (ε : ℝ) (θ' : Euc(d)) : Euc(d) :=
  toLp 2 (fun i ↦ Real.log (θ' i) - ε ^ 2 / 2)
private noncomputable def signedExpMap (θ w : Euc(d)) : Euc(d) :=
  toLp 2 (fun i ↦ (if 0 < θ i then (1 : ℝ) else -1) * Real.exp (w i))
private lemma cont_signedExp (θ : Euc(d)) : Continuous (signedExpMap θ) := (PiLp.continuous_toLp 2
  _).comp (continuous_pi fun i ↦ continuous_const.mul (Real.continuous_exp.comp
    (EuclideanSpace.proj i).continuous))
private lemma signedExp_log_add (ε : ℝ) {θ θ' : Euc(d)} (hθ : ∀ i, θ i ≠ 0)
    (hsign : ∀ i, 0 < θ' i * θ i) (z : Euc(d)) :
    signedExpMap θ (logParamMap ε θ' + ε • z) = multPerturb ε θ' z := by
  ext i; simp only [signedExpMap, logParamMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, multPerturb_apply]; rw [show Real.log (θ' i) - ε ^ 2 / 2 + ε * z i =
      Real.log (θ' i) + (ε * z i - ε ^ 2 / 2) by ring, Real.exp_add, ← mul_assoc]; congr 1
  split_ifs with hpos
  · rw [one_mul]; exact Real.exp_log (pos_of_mul_pos_left (hsign i) hpos.le)
  · have hneg : θ i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hθ i)
    rw [← Real.log_neg_eq_log,
      Real.exp_log (neg_pos.mpr (neg_of_mul_pos_left (hsign i) hneg.le))]; ring
private lemma signedExp_log_self (ε : ℝ) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) (z : Euc(d)) :
    signedExpMap θ (logParamMap ε θ + ε • z) = multPerturb ε θ z :=
  signedExp_log_add ε hθ (fun i ↦ mul_self_pos.mpr (hθ i)) z
private lemma evEq_int_mp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) {θ : Euc(d)}
    (hθ : ∀ i, θ i ≠ 0) (g : Euc(d) → E) : (fun θ' ↦ ∫ z, g (multPerturb ε θ' z) ∂μStd(d)) =ᶠ[𝓝 θ]
      ((fun w ↦ ∫ z, g (signedExpMap θ (w + ε • z)) ∂μStd(d)) ∘ logParamMap ε) := by
  filter_upwards [Filter.eventually_all.mpr fun i ↦ (isOpen_lt continuous_const
    ((EuclideanSpace.proj i).continuous.mul continuous_const)).mem_nhds (mul_self_pos.mpr (hθ i))]
    with θ' hsign; exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_apply]; rw [signedExp_log_add ε hθ hsign z])
private lemma hasFDerivAt_logParam (ε : ℝ) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasFDerivAt (logParamMap ε) (Optimization.diagCLM (invScaledVec 1 θ).ofLp) θ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  let pr : Fin d → Euc(d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hc : ∀ i, HasFDerivAt (fun θ' : Euc(d) ↦ Real.log (θ' i) - ε ^ 2 / 2) ((θ i)⁻¹ • pr i) θ :=
    fun i ↦ ((Real.hasDerivAt_log (hθ i)).comp_hasFDerivAt θ (pr i).hasFDerivAt).sub_const _
  exact (e.toContinuousLinearMap.hasFDerivAt.comp θ (hasFDerivAt_pi.mpr hc)).congr_fderiv
    (by ext x i; simp [e, pr, Optimization.diagCLM_apply, invScaledVec_apply])
private lemma int_outer_mp (ε : ℝ) {Φ : Euc(d) → Euc(m)} (hΦ_meas : Measurable Φ) {B : ℝ}
    (hΦ_bdd : ∀ u, ‖Φ u‖ ≤ B) (θ : Euc(d)) :
    Integrable (fun z ↦ InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ z)) z) μStd(d) := by
  have hsm : StronglyMeasurable
      (fun z ↦ InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ z)) z) := by
    simp_rw [InnerProductSpace.rankOne_def]
    exact (ContinuousLinearMap.smulRightL ℝ Euc(d) Euc(m)).continuous₂.comp_stronglyMeasurable
      ((innerSL ℝ).continuous.stronglyMeasurable.prodMk
        (hΦ_meas.comp (cont_mp ε θ).measurable).stronglyMeasurable)
  exact (IsGaussian.integrable_id.norm.const_mul (max B 0)).mono' hsm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ (InnerProductSpace.norm_rankOne _ _).le.trans
      (mul_le_mul_of_nonneg_right ((hΦ_bdd _).trans (le_max_left B 0)) (norm_nonneg z)))
/-- Operator-integral identity for right diagonal column-scaling of rank-one outer products. -/
theorem integral_rankOne_hadamard_invScaledVec_eq (ε : ℝ) {Φ : Euc(d) → Euc(m)}
    (hΦ_meas : Measurable Φ) {B : ℝ} (hΦ_bdd : ∀ u, ‖Φ u‖ ≤ B) (θ : Euc(d)) :
    ∫ z, InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d) =
      (∫ z, InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ z)) z ∂μStd(d)).comp
        (Optimization.diagCLM (invScaledVec ε θ).ofLp) := by
  let R := (ContinuousLinearMap.compL ℝ Euc(d) Euc(d) Euc(m)).flip
    (Optimization.diagCLM (invScaledVec ε θ).ofLp)
  have hcomm := R.integral_comp_comm (int_outer_mp ε hΦ_meas hΦ_bdd θ)
  change (∫ x, (InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ x)) x).comp
    (Optimization.diagCLM (invScaledVec ε θ).ofLp) ∂μStd(d)) =
    (∫ x, InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ x)) x ∂μStd(d)).comp
      (Optimization.diagCLM (invScaledVec ε θ).ofLp) at hcomm
  exact (integral_congr_ae (ae_of_all _ fun z ↦
    (rankOne_comp_diagCLM (Φ (multPerturb ε θ z)) z (invScaledVec ε θ)).symm)).trans hcomm
/-- Equivalent representation pulling $\varepsilon^{-1}$ out of
`Optimization.diagCLM (invScaledVec ε θ).ofLp`. -/
theorem comp_diagCLM_invScaledVec_eq_smul (ε : ℝ) (θ : Euc(d)) (M : Euc(d) →L[ℝ] Euc(m)) :
    M.comp (Optimization.diagCLM (invScaledVec ε θ).ofLp) =
      (ε⁻¹ • M).comp (Optimization.diagCLM (invScaledVec 1 θ).ofLp) := by
  ext x j
  have hdiag : Optimization.diagCLM (invScaledVec ε θ).ofLp x =
      ε⁻¹ • Optimization.diagCLM (invScaledVec 1 θ).ofLp x := by
    ext i; simp [Optimization.diagCLM_apply, invScaledVec_apply]; ring
  simp [ContinuousLinearMap.comp_apply, hdiag, map_smul]
/-- Jacobian $J_\theta \mathbb{E}[\Phi(\tilde{\theta})]$ for bounded measurable $\Phi$. -/
theorem hasFDerivAt_integral_multPerturb_stdGaussian {ε : ℝ} (hε : 0 < ε) {Φ : Euc(d) → Euc(m)}
    (hΦ_meas : Measurable Φ) {B : ℝ} (hΦ_bdd : ∀ u, ‖Φ u‖ ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasFDerivAt (fun θ' ↦ ∫ z, Φ (multPerturb ε θ' z) ∂μStd(d))
      (∫ z, InnerProductSpace.rankOne ℝ (Φ (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d)) θ := by
  let Φt : Euc(d) → Euc(m) := fun w ↦ Φ (signedExpMap θ w)
  have hc := (hasFDerivAt_integral_shift_stdGaussian hε (Φ := Φt)
    (hΦ_meas.comp (cont_signedExp θ).measurable) (fun _ ↦ hΦ_bdd _) (logParamMap ε θ)).comp θ
    (hasFDerivAt_logParam ε hθ)
  refine (hc.congr_of_eventuallyEq (evEq_int_mp ε hθ Φ)).congr_fderiv ?_
  simp_rw [Φt, signedExp_log_self ε hθ, ← comp_diagCLM_invScaledVec_eq_smul,
    ← integral_rankOne_hadamard_invScaledVec_eq ε hΦ_meas hΦ_bdd θ]
/-- Gradient of $\mathbb{E}[\varphi(\tilde{\theta})]$ for bounded measurable $\varphi$. -/
theorem hasGradientAt_integral_multPerturb_stdGaussian {ε : ℝ} (hε : 0 < ε) {φ : Euc(d) → ℝ}
    (hφ_meas : Measurable φ) {B : ℝ} (hφ_bdd : ∀ u, |φ u| ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasGradientAt (fun θ' ↦ ∫ z, φ (multPerturb ε θ' z) ∂μStd(d))
      (hadamard (invScaledVec ε θ) (∫ z, φ (multPerturb ε θ z) • z ∂μStd(d))) θ := by
  let φt : Euc(d) → ℝ := fun w ↦ φ (signedExpMap θ w)
  have hc := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_integral_shift_stdGaussian hε
    (φ := φt) (hφ_meas.comp (cont_signedExp θ).measurable) (fun _ ↦ hφ_bdd _)
    (logParamMap ε θ))).comp θ (hasFDerivAt_logParam ε hθ); rw [hasGradientAt_iff_hasFDerivAt]
  refine (hc.congr_of_eventuallyEq (evEq_int_mp ε hθ φ)).congr_fderiv ?_
  simp_rw [φt, signedExp_log_self ε hθ]; ext x
  have hdiag : Optimization.diagCLM (invScaledVec 1 θ).ofLp x = hadamard (invScaledVec 1 θ) x := by
    ext i; simp [Optimization.diagCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  rw [hdiag, ← inner_hadamard_left _ (invScaledVec 1 θ) x, hadamard_comm _ (invScaledVec 1 θ)]
  congr 1; ext i; simp [invScaledVec_apply]; ring
/-- Gradient of $\widehat{p}_\varepsilon^\odot(v \mid \theta)$ when $\theta_i \neq 0$. -/
theorem hasGradientAt_perturbedMultiplicativeProb {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (v : Euc(d)) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasGradientAt (perturbedMultiplicativeProb ε f v) (hadamard (invScaledVec ε θ)
      (∫ z, ({u | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (multPerturb ε θ z) • z ∂μStd(d))) θ :=
  (funext (perturbedMultiplicativeProb_def ε f v)) ▸ hasGradientAt_integral_multPerturb_stdGaussian
    hε (measurable_const.indicator (hf_meas (measurableSet_singleton v))) (B := 1)
    (fun u ↦ by by_cases hu : f u = v <;> simp [Set.indicator, hu]) hθ
/-- Explicit gradient value of $\widehat{p}_\varepsilon^\odot(v \mid \theta)$ at $\theta$. -/
theorem gradient_perturbedMultiplicativeProb {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (v : Euc(d)) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    gradient (perturbedMultiplicativeProb ε f v) θ = hadamard (invScaledVec ε θ)
      (∫ z, ({u | f u = v}).indicator (fun _ ↦ (1 : ℝ)) (multPerturb ε θ z) • z ∂μStd(d)) :=
  (hasGradientAt_perturbedMultiplicativeProb hε hf_meas v hθ).gradient
/-- Jacobian of $\widehat{f}_\varepsilon^\odot(\theta)$ for bounded measurable $f$. -/
theorem hasFDerivAt_perturbedMultiplicativeLayer {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ u, ‖f u‖ ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    HasFDerivAt (perturbedMultiplicativeLayer ε f)
      (∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d)) θ := by
  rcases hf_bdd with ⟨B, hB⟩; rw [funext (perturbedMultiplicativeLayer_def ε f)]
  exact hasFDerivAt_integral_multPerturb_stdGaussian hε hf_meas hB hθ
/-- Explicit Fréchet derivative of $\widehat{f}_\varepsilon^\odot$ for bounded measurable $f$. -/
theorem fderiv_perturbedMultiplicativeLayer {ε : ℝ} (hε : 0 < ε) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ u, ‖f u‖ ≤ B) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) :
    fderiv ℝ (perturbedMultiplicativeLayer ε f) θ =
      ∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d) :=
  (hasFDerivAt_perturbedMultiplicativeLayer hε hf_meas hf_bdd hθ).fderiv
/-- Right-diagonal factorization of $J_\theta \widehat{f}_\varepsilon^\odot(\theta)$. -/
theorem fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM {ε : ℝ} (hε : 0 < ε)
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ u, ‖f u‖ ≤ B)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : fderiv ℝ (perturbedMultiplicativeLayer ε f) θ =
      (∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z)) z ∂μStd(d)).comp
        (Optimization.diagCLM (invScaledVec ε θ).ofLp) := by
  rcases hf_bdd with ⟨B, hB⟩; rw [fderiv_perturbedMultiplicativeLayer hε hf_meas ⟨B, hB⟩ hθ]
  exact integral_rankOne_hadamard_invScaledVec_eq ε hf_meas hB θ
/-- Jacobian of $\widehat{f}_\varepsilon^\odot$ when $f$ takes values in $\mathcal{V}$. -/
theorem hasFDerivAt_perturbedMultiplicativeLayer_of_mem_finset {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : HasFDerivAt (perturbedMultiplicativeLayer ε f)
      (∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d)) θ :=
  hasFDerivAt_perturbedMultiplicativeLayer hε hf_meas
    ⟨V.sup' ⟨f 0, hfV 0⟩ (fun v ↦ ‖v‖), fun u ↦ Finset.le_sup' (fun v ↦ ‖v‖) (hfV u)⟩ hθ
/-- Explicit Fréchet derivative of $\widehat{f}_\varepsilon^\odot$ for $\mathcal{V}$-valued $f$. -/
theorem fderiv_perturbedMultiplicativeLayer_of_mem_finset {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : fderiv ℝ (perturbedMultiplicativeLayer ε f) θ =
      ∫ z, Optimization.rankOneCLM (f (multPerturb ε θ z))
        (hadamard (invScaledVec ε θ) z) ∂μStd(d) :=
  (hasFDerivAt_perturbedMultiplicativeLayer_of_mem_finset hε hf_meas hfV hθ).fderiv
/-! ### Multiplicative tie-set nullity and counterexample to left row-scaling -/
private lemma meas_mp_tie_zero {ε : ℝ} (hε : 0 < ε) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0)
    {v₁ v₂ : Euc(d)} (hne : v₁ ≠ v₂) : μStd(d) {z | ⟪multPerturb ε θ z, v₁ - v₂⟫_ℝ = 0} = 0 := by
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v₁ i₀ ≠ v₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (by ext i; exact hall i)
  let T : Set Euc(d) := {z | ⟪multPerturb ε θ z, v₁ - v₂⟫_ℝ = 0}
  have hTm : MeasurableSet T :=
    (isClosed_eq ((cont_mp ε θ).inner continuous_const) continuous_const).measurableSet
  have htoLp : Measurable (toLp 2 : (Fin d → ℝ) → Euc(d)) := (PiLp.continuous_toLp 2 _).measurable
  change μStd(d) T = 0; rw [← map_pi_eq_stdGaussian, Measure.map_apply htoLp hTm]
  let g : (Fin d → ℝ) → ℝ≥0∞ := (toLp 2 ⁻¹' T).indicator 1
  have hgm : Measurable g := measurable_const.indicator (hTm.preimage htoLp)
  have hupdm : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ Function.update p.1 i₀ p.2) :=
    Measurable.of_eval fun j ↦ by
      by_cases hj : j = i₀; · subst hj; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  rw [← lintegral_indicator_one (hTm.preimage htoLp),
    ← TauCeti.lintegral_pi_update (fun _ : Fin d ↦ gaussianReal 0 1) hgm i₀]
  refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (hgm.comp hupdm))).mpr
    (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.zero_apply, Function.comp_apply]
  let Sx : Set ℝ := {y | toLp 2 (Function.update x i₀ y) ∈ T}
  have hSx : Sx.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
    let u : ℝ → Euc(d) := fun y ↦ multPerturb ε θ (toLp 2 (Function.update x i₀ y))
    have hd : ⟪u y₁ - u y₂, v₁ - v₂⟫_ℝ = 0 := by
      rw [inner_sub_left]; exact sub_eq_zero.mpr (hy₁.trans hy₂.symm)
    rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun j _ hj ↦ by
      simp [u, multPerturb_apply, Function.update_of_ne hj]) (fun h ↦
        absurd (Finset.mem_univ _) h)] at hd
    simp only [u, PiLp.sub_apply, multPerturb_apply, Function.update_self, RCLike.inner_apply,
      conj_trivial] at hd
    have hc : (θ i₀ * (v₁ i₀ - v₂ i₀)) * (Real.exp (ε * y₁ - ε ^ 2 / 2) -
        Real.exp (ε * y₂ - ε ^ 2 / 2)) = 0 := by linear_combination hd
    exact mul_left_cancel₀ hε.ne' (by linarith [Real.exp_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hc).resolve_left (mul_ne_zero (hθ i₀) (sub_ne_zero.mpr hi₀))))])
  rw [show (fun y ↦ g (Function.update x i₀ y)) = Sx.indicator 1 from funext fun y ↦ by
    simp [g, Sx, T, Set.indicator], lintegral_indicator_one hSx.measurableSet]
  rcases hSx.eq_empty_or_singleton with h0 | ⟨c, hc⟩; · simp [h0]
  · rw [hc]; exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal one_ne_zero) c
private lemma measReal_pos_open {W : Set Euc(d)} (hW : IsOpen W) (hne : W.Nonempty) :
    0 < μStd(d).real W := by
  rcases hne with ⟨x₀, hx₀⟩; have hs : x₀ ∈ μStd(d).support := by
    rw [TauCeti.Probability.support_stdGaussian Euc(d)]; exact mem_univ x₀
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall x₀).mp hs W (hW.mem_nhds hx₀)).ne'
    (measure_ne_top _ _)
private lemma eq_left_pair {v₀ v₁ u : Euc(d)} {f : Euc(d) → Euc(d)} (hf : IsMaxOracle {v₀, v₁} f)
    (hgt : ⟪u, v₁⟫_ℝ < ⟪u, v₀⟫_ℝ) : f u = v₀ :=
  (Finset.mem_insert.mp ((isMaxOracle_iff _ _).mp hf u).1).resolve_right fun h ↦ by
    have hopt := ((isMaxOracle_iff _ _).mp hf u).2 v₀ (by simp)
    rw [Finset.mem_singleton.mp h] at hopt; linarith
/-- Left row-scaling disagrees with the true Jacobian $J_\theta \widehat{f}_1^\odot(\theta)$. -/
theorem multiplicative_jacobian_left_row_scaling_counterexample :
    ∃ (V : Finset Euc(2)) (f : Euc(2) → Euc(2)) (θ : Euc(2)), V.Nonempty ∧ IsMaxOracle V f ∧
      Measurable f ∧ (∀ i, 0 < θ i) ∧ (Optimization.diagCLM (invScaledVec 1 θ).ofLp).comp
        (∫ z, Optimization.rankOneCLM (f (multPerturb 1 θ z)) z ∂μStd(2)) ≠
        fderiv ℝ (perturbedMultiplicativeLayer 1 f) θ := by
  let e₀ : Euc(2) := toLp 2 ![1, 0]; let e₁ : Euc(2) := toLp 2 ![0, 1]
  let V : Finset Euc(2) := {e₀, e₁}; have hV : V.Nonempty := ⟨e₀, by simp [V]⟩
  let f : Euc(2) → Euc(2) := canonicalMaxOracle V hV; let θ : Euc(2) := toLp 2 ![1, 2]
  have hf : IsMaxOracle V f := isMaxOracle_canonicalMaxOracle V hV
  have hfm : Measurable f := measurable_canonicalMaxOracle V hV
  have hθp : ∀ i : Fin 2, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθn : ∀ i : Fin 2, θ i ≠ 0 := fun i ↦ (hθp i).ne'
  have hB : ∀ u, ‖f u‖ ≤ V.sup' hV (fun v ↦ ‖v‖) := fun u ↦
    Finset.le_sup' (fun v ↦ ‖v‖) (((isMaxOracle_iff V f).mp hf u).1)
  refine ⟨V, f, θ, hV, hf, hfm, hθp, fun heq ↦ ?_⟩
  rw [fderiv_perturbedMultiplicativeLayer_eq_comp_diagCLM zero_lt_one hfm ⟨_, hB⟩ hθn] at heq
  set M := ∫ z, Optimization.rankOneCLM (f (multPerturb 1 θ z)) z ∂μStd(2)
  have hintM : Integrable (fun z ↦ Optimization.rankOneCLM (f (multPerturb 1 θ z)) z) μStd(2) :=
    int_outer_mp 1 hfm hB θ
  have he₁s : Optimization.diagCLM (invScaledVec 1 θ).ofLp e₁ = (2⁻¹ : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [Optimization.diagCLM_apply, invScaledVec_apply, θ, e₁]
  have he₀s : Optimization.diagCLM (invScaledVec 1 θ).ofLp e₀ = e₀ := by
    ext i; fin_cases i <;> simp [Optimization.diagCLM_apply, invScaledVec_apply, θ, e₀]
  have h01 := congrArg (fun L : Euc(2) →L[ℝ] Euc(2) ↦ L e₁ 0) heq; simp only
    [ContinuousLinearMap.comp_apply, Optimization.diagCLM_apply, he₁s, map_smul, PiLp.smul_apply,
    smul_eq_mul] at h01
  have hinv0 : (invScaledVec 1 θ).ofLp 0 = 1 := by simp [invScaledVec_apply, θ]
  rw [hinv0, one_mul] at h01
  have h10 := congrArg (fun L : Euc(2) →L[ℝ] Euc(2) ↦ L e₀ 1) heq; simp only
    [ContinuousLinearMap.comp_apply, Optimization.diagCLM_apply, he₀s] at h10
  have hinv1 : (invScaledVec 1 θ).ofLp 1 = (2 : ℝ)⁻¹ := by simp [invScaledVec_apply, θ]
  rw [hinv1] at h10
  have hsum0 : M e₀ 0 + M e₀ 1 = 0 := by
    let evs : (Euc(2) →L[ℝ] Euc(2)) →L[ℝ] ℝ := ((EuclideanSpace.proj (0 : Fin 2) +
      EuclideanSpace.proj (1 : Fin 2) : Euc(2) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.apply ℝ Euc(2) e₀)
    have hc : M e₀ 0 + M e₀ 1 =
        ∫ z, evs (Optimization.rankOneCLM (f (multPerturb 1 θ z)) z) ∂μStd(2) := by
      simpa [evs, M] using (evs.integral_comp_comm hintM).symm
    rw [hc, show (fun z ↦ evs (Optimization.rankOneCLM (f (multPerturb 1 θ z)) z)) =
        EuclideanSpace.proj 0 from funext fun z ↦ by
        rcases Finset.mem_insert.mp (((isMaxOracle_iff V f).mp hf (multPerturb 1 θ z)).1) with h | h
        · simp [evs, h, e₀, PiLp.inner_apply, Fin.sum_univ_two]
        · simp [Finset.mem_singleton.mp h, evs, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two],
      integral_strongDual_stdGaussian]
  have hdiff0 : M (e₀ - e₁) 0 = 0 := by rw [map_sub, PiLp.sub_apply]; linarith
  let evd : (Euc(2) →L[ℝ] Euc(2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.apply ℝ Euc(2) (e₀ - e₁))
  have hMd : M (e₀ - e₁) 0 = ∫ z, f (multPerturb 1 θ z) 0 * (z 0 - z 1) ∂μStd(2) :=
    ((evd.integral_comp_comm hintM).symm).trans (integral_congr_ae (ae_of_all _ fun z ↦ by
      simp [evd, PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁]; ring))
  have htie : ∀ᵐ z ∂μStd(2), ⟪multPerturb 1 θ z, e₀ - e₁⟫_ℝ ≠ 0 := by
    rw [ae_iff]; simpa using meas_mp_tie_zero zero_lt_one hθn (v₁ := e₀) (v₂ := e₁) fun h ↦ by
      have := congrArg (fun x : Euc(2) ↦ x 0) h; norm_num [e₀, e₁] at this
  let W : Set Euc(2) := {z | Real.log 2 < z 0 - z 1}; have hWo : IsOpen W := isOpen_lt
    continuous_const ((EuclideanSpace.proj 0).continuous.sub (EuclideanSpace.proj 1).continuous)
  have hintd : Integrable (fun z ↦ f (multPerturb 1 θ z) 0 * (z 0 - z 1)) μStd(2) :=
    (evd.integrable_comp hintM).congr (ae_of_all _ fun z ↦ by
      simp [evd, PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁]; ring)
  have hlow := integral_mono_ae ((integrable_const (Real.log 2)).indicator hWo.measurableSet) hintd
    (htie.mono fun z hz ↦ by
      dsimp only
      have hd : ⟪multPerturb 1 θ z, e₀⟫_ℝ - ⟪multPerturb 1 θ z, e₁⟫_ℝ =
          Real.exp (z 0 - 1 / 2) - 2 * Real.exp (z 1 - 1 / 2) := by
        rw [← inner_sub_right, PiLp.inner_apply, Fin.sum_univ_two]
        simp [multPerturb_apply, θ, e₀, e₁]; ring
      have hlt_iff : Real.log 2 < z 0 - z 1 ↔ 2 * Real.exp (z 1 - 1 / 2) < Real.exp (z 0 - 1 / 2) :=
        by rw [show 2 * Real.exp (z 1 - 1 / 2) = Real.exp (Real.log 2 + (z 1 - 1 / 2)) by
          rw [Real.exp_add, Real.exp_log zero_lt_two], Real.exp_lt_exp]; constructor <;> intro <;>
          linarith
      by_cases hzW : z ∈ W
      · have hgt := hlt_iff.mp hzW; have hz' : Real.log 2 < z 0 - z 1 := hzW
        rw [Set.indicator_of_mem hzW, eq_left_pair hf (by linarith)]; simp [e₀]; linarith
      · have hlt : Real.exp (z 0 - 1 / 2) < 2 * Real.exp (z 1 - 1 / 2) := lt_of_le_of_ne
          (not_lt.mp (hzW ∘ hlt_iff.mpr)) (fun h ↦ hz (by rw [inner_sub_right]; linarith))
        have hfs : IsMaxOracle {e₁, e₀} f := by simpa [V, Finset.pair_comm] using hf
        rw [Set.indicator_of_notMem hzW, eq_left_pair hfs (by linarith)]; simp [e₁])
  rw [integral_indicator_const _ hWo.measurableSet, smul_eq_mul, ← hMd, hdiff0] at hlow
  linarith [mul_pos (measReal_pos_open hWo ⟨toLp 2 ![Real.log 2 + 1, 0], by simp [W]⟩)
    (Real.log_pos one_lt_two)]
/-! ### Conjugate regularizer $\Omega_\varepsilon^\odot$, Danskin gradient, and non-inclusion -/
private lemma norm_hadamard_le (x y : Euc(d)) : ‖hadamard x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq : ‖hadamard x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq (hadamard x y), ← real_inner_self_eq_norm_sq y,
      PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [hadamard_apply, RCLike.inner_apply, conj_trivial]
    nlinarith [mul_self_nonneg (y i), show x i * x i ≤ ‖x‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq x, PiLp.inner_apply]; exact Finset.single_le_sum
        (f := fun j ↦ x j * x j) (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)]
  nlinarith [norm_nonneg (hadamard x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]
private lemma abs_linMax_sub_le {V : Finset Euc(d)} (hV : V.Nonempty) (u₁ u₂ : Euc(d)) :
    |linMaxObj V hV u₁ - linMaxObj V hV u₂| ≤ V.sup' hV (fun v ↦ ‖v‖) * ‖u₁ - u₂‖ := by
  have hle : ∀ a b : Euc(d), linMaxObj V hV a - linMaxObj V hV b ≤
      V.sup' hV (fun v ↦ ‖v‖) * ‖a - b‖ := fun a b ↦ by
    rw [sub_le_iff_le_add, linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
    have h1 : ⟪a, v⟫_ℝ ≤ ‖a - b‖ * ‖v‖ + linMaxObj V hV b := by
      rw [show ⟪a, v⟫_ℝ = ⟪a - b, v⟫_ℝ + ⟪b, v⟫_ℝ by rw [inner_sub_left, sub_add_cancel]]
      exact add_le_add (real_inner_le_norm (a - b) v) (le_linMaxObj hV hv b)
    linarith [mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w ↦ ‖w‖) hv) (norm_nonneg (a - b))]
  exact abs_sub_le_iff.mpr ⟨hle u₁ u₂, by simpa [norm_sub_rev] using hle u₂ u₁⟩
private lemma abs_linMax_mp_sub (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) (θ₁ θ₂ z : Euc(d)) :
    |linMaxObj V hV (multPerturb ε θ₁ z) - linMaxObj V hV (multPerturb ε θ₂ z)| ≤
      V.sup' hV (fun v ↦ ‖v‖) * ‖θ₁ - θ₂‖ * ‖logNormalFactor ε z‖ := by
  have hM : 0 ≤ V.sup' hV (fun v ↦ ‖v‖) :=
    (norm_nonneg hV.choose).trans (Finset.le_sup' (fun v ↦ ‖v‖) hV.choose_spec)
  have hsub : multPerturb ε θ₁ z - multPerturb ε θ₂ z =
      hadamard (θ₁ - θ₂) (logNormalFactor ε z) := by ext i; simp [multPerturb_apply]; ring
  exact (abs_linMax_sub_le hV _ _).trans (by
    rw [hsub]; exact (mul_le_mul_of_nonneg_left (norm_hadamard_le _ _) hM).trans_eq (by ring))
private lemma linMax_mp_zero (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) (z : Euc(d)) :
    linMaxObj V hV (multPerturb ε 0 z) = 0 := by
  simp [show multPerturb ε 0 z = 0 by ext i; simp [multPerturb_apply], linMaxObj_def]
private lemma cont_linMax {V : Finset Euc(d)} (hV : V.Nonempty) : Continuous (linMaxObj V hV) :=
  (LipschitzWith.of_dist_le_mul (K := NNReal.mk (V.sup' hV (fun v ↦ ‖v‖)) ((norm_nonneg
    hV.choose).trans (Finset.le_sup' (fun v ↦ ‖v‖) hV.choose_spec))) fun u₁ u₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_linMax_sub_le hV u₁ u₂).continuous
private lemma int_linMax_mp (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) (θ : Euc(d)) :
    Integrable (fun z ↦ linMaxObj V hV (multPerturb ε θ z)) μStd(d) := ((int_lnf (d := d)
  ε).norm.const_mul (V.sup' hV (fun v ↦ ‖v‖) * ‖θ‖)).mono' (((cont_linMax hV).comp
    (cont_mp ε θ)).stronglyMeasurable.aestronglyMeasurable) (ae_of_all _ fun z ↦ by
      simpa [Real.norm_eq_abs, linMax_mp_zero ε hV z] using abs_linMax_mp_sub ε hV θ 0 z)
private lemma int_had_oracle (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hfV : ∀ u, f u ∈ V) (θ : Euc(d)) :
    Integrable (fun z ↦ hadamard (logNormalFactor ε z) (f (multPerturb ε θ z))) μStd(d) := by
  let pE : Fin d → Euc(d) →L[ℝ] ℝ := EuclideanSpace.proj
  have hc : Continuous (fun p : Euc(d) × Euc(d) ↦ hadamard p.1 p.2) := by
    simp_rw [hadamard_def]; exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((pE i).continuous.comp continuous_fst).mul ((pE i).continuous.comp continuous_snd))
  refine ((int_lnf (d := d) ε).norm.const_mul (V.sup' hV (fun v ↦ ‖v‖))).mono'
    (hc.comp_stronglyMeasurable ((cont_lnf ε).stronglyMeasurable.prodMk
      (hf_meas.comp (cont_mp ε θ).measurable).stronglyMeasurable)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ (norm_hadamard_le _ _).trans ?_)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (hfV _)) (norm_nonneg _)
/-- Convexity of $F_\varepsilon^\odot(\theta)$ on $\mathbb{R}^d$. -/
theorem convexOn_perturbedMultiplicativeMaxObj (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    ConvexOn ℝ Set.univ (perturbedMultiplicativeMaxObj ε V hV) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb _ ↦ ?_⟩
  simp only [perturbedMultiplicativeMaxObj_def, smul_eq_mul]; rw [← integral_const_mul,
    ← integral_const_mul, ← integral_add ((int_linMax_mp ε hV θ₁).const_mul a)
      ((int_linMax_mp ε hV θ₂).const_mul b)]
  refine integral_mono (int_linMax_mp ε hV (a • θ₁ + b • θ₂))
    (((int_linMax_mp ε hV θ₁).const_mul a).add ((int_linMax_mp ε hV θ₂).const_mul b)) fun z ↦ ?_
  rw [show multPerturb ε (a • θ₁ + b • θ₂) z = a • multPerturb ε θ₁ z + b • multPerturb ε θ₂ z by
    ext i; simp [multPerturb_apply]; ring, linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_linMaxObj hV hv _) ha)
    (mul_le_mul_of_nonneg_left (le_linMaxObj hV hv _) hb)
/-- Global continuity of $F_\varepsilon^\odot$ on $\mathbb{R}^d$. -/
theorem continuous_perturbedMultiplicativeMaxObj (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    Continuous (perturbedMultiplicativeMaxObj ε V hV) := by
  let M : ℝ := V.sup' hV (fun v ↦ ‖v‖); let L : ℝ := M * ∫ z, ‖logNormalFactor ε z‖ ∂μStd(d)
  have hM : 0 ≤ M := (norm_nonneg hV.choose).trans (Finset.le_sup' (fun v ↦ ‖v‖) hV.choose_spec)
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk L (mul_nonneg hM (integral_nonneg fun _ ↦
    norm_nonneg _))) fun θ₁ θ₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, perturbedMultiplicativeMaxObj_def,
    perturbedMultiplicativeMaxObj_def,
    ← integral_sub (int_linMax_mp ε hV θ₁) (int_linMax_mp ε hV θ₂)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    ((int_linMax_mp ε hV θ₁).sub (int_linMax_mp ε hV θ₂)).norm
    ((int_lnf (d := d) ε).norm.const_mul (M * ‖θ₁ - θ₂‖)) fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_linMax_mp_sub ε hV θ₁ θ₂ z).trans_eq
    (by rw [integral_const_mul]; change M * ‖θ₁ - θ₂‖ * _ = L * ‖θ₁ - θ₂‖; dsimp [L]; ring))
/-- Epigraph convexity of $\Omega_\varepsilon^\odot = (F_\varepsilon^\odot)^*$. -/
theorem convex_epigraph_perturbedMultiplicativeOmega (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    Convex ℝ {p : Euc(d) × ℝ | perturbedMultiplicativeOmega ε V hV p.1 ≤ (p.2 : EReal)} :=
  perturbedMultiplicativeOmega_def ε V hV ▸ TauCeti.convex_epigraph_fenchelConjugate _ _
/-- The Fenchel conjugate regularizer $\Omega_\varepsilon^\odot$ never takes the value $-\infty$. -/
theorem perturbedMultiplicativeOmega_ne_bot (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty)
    (μ : Euc(d)) : perturbedMultiplicativeOmega ε V hV μ ≠ ⊥ := perturbedMultiplicativeOmega_def
  ε V hV ▸ TauCeti.fenchelConjugate_ne_bot (innerₗ Euc(d)) (x := 0) (EReal.coe_ne_top _) μ
/-- Real-valued convexity of $\Omega_\varepsilon^\odot$ on its effective domain. -/
theorem convexOn_perturbedMultiplicativeOmega (ε : ℝ) (V : Finset Euc(d)) (hV : V.Nonempty) :
    ConvexOn ℝ (Convex.effectiveDomain (perturbedMultiplicativeOmega ε V hV))
      (fun μ ↦ (perturbedMultiplicativeOmega ε V hV μ).toReal) := by
  rw [show Convex.effectiveDomain (perturbedMultiplicativeOmega ε V hV) =
      {μ | perturbedMultiplicativeOmega ε V hV μ ≠ ⊤} from
    Set.ext fun μ ↦ by simp [Convex.mem_effectiveDomain_iff, perturbedMultiplicativeOmega_ne_bot]]
  exact TauCeti.convexOn_toReal (convex_epigraph_perturbedMultiplicativeOmega ε V hV)
    (perturbedMultiplicativeOmega_ne_bot ε V hV)
private lemma inner_scaled_eq (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf : IsMaxOracle V f) (θ θ' : Euc(d)) :
    ⟪θ', perturbedMultiplicativeScaled ε f θ⟫_ℝ =
      ∫ z, ⟪multPerturb ε θ' z, f (multPerturb ε θ z)⟫_ℝ ∂μStd(d) ∧
      Integrable (fun z ↦ ⟪multPerturb ε θ' z, f (multPerturb ε θ z)⟫_ℝ) μStd(d) := by
  have hint := int_had_oracle ε hV hf_meas (fun u ↦ ((isMaxOracle_iff V f).mp hf u).1) θ
  have hcomm := ((innerSL ℝ θ').integral_comp_comm hint).symm; simp only [innerSL_apply_apply]
    at hcomm
  have hpt : (fun z ↦ ⟪θ', hadamard (logNormalFactor ε z) (f (multPerturb ε θ z))⟫_ℝ) =
      fun z ↦ ⟪multPerturb ε θ' z, f (multPerturb ε θ z)⟫_ℝ := funext fun z ↦ by
    rw [← inner_hadamard_left, ← multPerturb_def]
  exact ⟨by rw [perturbedMultiplicativeScaled_def, hcomm, hpt], hpt ▸ (innerSL ℝ
    θ').integrable_comp hint⟩
private lemma inner_scaled_le (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf : IsMaxOracle V f) (θ θ' : Euc(d)) :
    ⟪θ', perturbedMultiplicativeScaled ε f θ⟫_ℝ ≤ perturbedMultiplicativeMaxObj ε V hV θ' := by
  obtain ⟨heq, hint⟩ := inner_scaled_eq ε hV hf_meas hf θ θ'; rw [heq,
    perturbedMultiplicativeMaxObj_def]; exact integral_mono hint (int_linMax_mp ε hV θ') fun z ↦
      le_linMaxObj hV (((isMaxOracle_iff V f).mp hf _).1) _
private lemma inner_scaled_self (ε : ℝ) {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)}
    (hf_meas : Measurable f) (hf : IsMaxOracle V f) (θ : Euc(d)) :
    ⟪θ, perturbedMultiplicativeScaled ε f θ⟫_ℝ = perturbedMultiplicativeMaxObj ε V hV θ := by
  rw [(inner_scaled_eq ε hV hf_meas hf θ θ).1, perturbedMultiplicativeMaxObj_def]
  exact integral_congr_ae (ae_of_all _ fun z ↦ hf.inner_eq_linMaxObj hV _)
/-- Vanishing of $\Omega_\varepsilon^\odot$ on the scaled multiplicative layer output. -/
theorem perturbedMultiplicativeOmega_perturbedMultiplicativeScaled_eq_zero (ε : ℝ)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) (θ : Euc(d)) :
    perturbedMultiplicativeOmega ε V hV (perturbedMultiplicativeScaled ε f θ) = 0 := by
  rw [perturbedMultiplicativeOmega_def]; refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ Euc(d)) fun θ' ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub]
    exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (inner_scaled_le ε hV hf_meas hf θ θ'))
  · simpa [perturbedMultiplicativeMaxObj_def, linMax_mp_zero ε hV] using
      TauCeti.sub_le_fenchelConjugate (B := innerₗ Euc(d))
        (fun θ' ↦ (perturbedMultiplicativeMaxObj ε V hV θ' : EReal)) 0 _
/-- Subgradient membership in $\partial F_\varepsilon^\odot(\theta)$ for all $\theta$. -/
theorem mem_subdifferential_perturbedMultiplicativeMaxObj (ε : ℝ) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (θ : Euc(d)) : perturbedMultiplicativeScaled ε f θ ∈ TauCeti.subdifferential (innerₗ Euc(d))
      (fun θ' ↦ (perturbedMultiplicativeMaxObj ε V hV θ' : EReal)) θ := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro θ'
  rw [innerₗ_apply_apply, inner_sub_left, inner_scaled_self ε hV hf_meas hf θ]
  linarith [inner_scaled_le ε hV hf_meas hf θ θ']
/-- Global regularized maximizer property for every $\theta \in \mathbb{R}^d$. -/
theorem isRegularizedMaximizer_perturbedMultiplicativeScaled (ε : ℝ) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (θ : Euc(d)) : IsRegularizedMaximizer (perturbedMultiplicativeOmega ε V hV) θ
      (perturbedMultiplicativeScaled ε f θ) := by
  have hΩμ := perturbedMultiplicativeOmega_perturbedMultiplicativeScaled_eq_zero ε hV hf_meas hf θ
  rw [isRegularizedMaximizer_iff]
  refine ⟨by rw [Convex.mem_effectiveDomain_iff, hΩμ]; simp, fun ν hν ↦ ?_⟩
  rcases Convex.mem_effectiveDomain_iff.mp hν with ⟨-, hνt⟩
  rw [perturbedMultiplicativeOmega_def] at hνt
  have hFY := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Euc(d)) (f := fun θ' ↦
    (perturbedMultiplicativeMaxObj ε V hV θ' : EReal)) (x := θ) (y := ν) (EReal.coe_ne_top _) hνt
  simp only [innerₗ_apply_apply, EReal.toReal_coe] at hFY
  rw [regularizedObj_def, regularizedObj_def, hΩμ, EReal.toReal_zero, sub_zero,
    inner_scaled_self ε hV hf_meas hf θ, perturbedMultiplicativeOmega_def]; linarith
/-- Danskin gradient of $F_\varepsilon^\odot$ when $\varepsilon > 0$ and $\theta_i \neq 0$. -/
theorem hasGradientAt_perturbedMultiplicativeMaxObj {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : HasGradientAt (perturbedMultiplicativeMaxObj ε V hV)
      (perturbedMultiplicativeScaled ε f θ) θ := by
  have hf_spec := (isMaxOracle_iff V f).mp hf; have hfV : ∀ u, f u ∈ V := fun u ↦ (hf_spec u).1
  let F : Euc(d) → Euc(d) → ℝ := fun θ' z ↦ linMaxObj V hV (multPerturb ε θ' z)
  let F' : Euc(d) → StrongDual ℝ Euc(d) := fun z ↦
    InnerProductSpace.toDual ℝ Euc(d) (hadamard (logNormalFactor ε z) (f (multPerturb ε θ z)))
  let M : ℝ := V.sup' hV (fun v ↦ ‖v‖)
  let S : Set Euc(d) := ⋃ v₁ ∈ V, ⋃ v₂ ∈ V.erase v₁, {z | ⟪multPerturb ε θ z, v₁ - v₂⟫_ℝ = 0}
  have hS_null : μStd(d) S = 0 := le_antisymm ((measure_biUnion_finset_le V _).trans
    ((Finset.sum_le_sum fun v₁ _ ↦ measure_biUnion_finset_le (V.erase v₁) _).trans_eq
      (Finset.sum_eq_zero fun v₁ _ ↦ Finset.sum_eq_zero fun v₂ hv₂ ↦
        meas_mp_tie_zero hε hθ (Finset.ne_of_mem_erase hv₂).symm))) zero_le
  have hS_ae : ∀ᵐ z ∂μStd(d), z ∉ S := by rw [ae_iff]; simpa using hS_null
  have hcont_mp : ∀ z : Euc(d), Continuous (fun θ' ↦ multPerturb ε θ' z) := fun z ↦
    (show (fun θ' : Euc(d) ↦ multPerturb ε θ' z) = Optimization.diagCLM (logNormalFactor ε z).ofLp
      by ext θ' i; simp [multPerturb_apply, Optimization.diagCLM_apply, mul_comm]) ▸
      (Optimization.diagCLM (logNormalFactor ε z).ofLp).continuous
  have h_diff : ∀ᵐ z ∂μStd(d), HasFDerivAt (F · z) (F' z) θ := hS_ae.mono fun z hz ↦ by
    set v₀ := f (multPerturb ε θ z); have hv₀ : v₀ ∈ V := hfV (multPerturb ε θ z)
    have hev_lt : ∀ᶠ θ' in 𝓝 θ, ∀ v ∈ V.erase v₀,
        ⟪multPerturb ε θ' z, v⟫_ℝ < ⟪multPerturb ε θ' z, v₀⟫_ℝ :=
      (Filter.eventually_all_finset (V.erase v₀)).mpr fun v hv ↦ (isOpen_lt
        ((hcont_mp z).inner continuous_const) ((hcont_mp z).inner continuous_const)).mem_nhds
        (lt_of_le_of_ne ((hf_spec _).2 v (Finset.mem_of_mem_erase hv)) fun heq ↦ hz
          (mem_biUnion hv₀ (mem_biUnion hv (by rw [mem_ofPred_eq, inner_sub_right]; linarith))))
    refine (F' z).hasFDerivAt.congr_of_eventuallyEq (hev_lt.mono fun θ' hθ' ↦ ?_); dsimp only
    have hsup : F θ' z = ⟪multPerturb ε θ' z, v₀⟫_ℝ := le_antisymm
      (by dsimp only [F]; rw [linMaxObj_def]; refine Finset.sup'_le hV _ fun v hv ↦ ?_
          by_cases hvv₀ : v = v₀; · rw [hvv₀]
          · exact (hθ' v (Finset.mem_erase.mpr ⟨hvv₀, hv⟩)).le)
      (le_linMaxObj hV hv₀ (multPerturb ε θ' z))
    rw [hsup, multPerturb_def, inner_hadamard_left]; simp [F', v₀, real_inner_comm]
  have hint_g := int_had_oracle ε hV hf_meas hfV θ
  have hFD := (hasFDerivAt_integral_of_dominated_loc_of_lip' (𝕜 := ℝ) (F := F) (F' := F')
    (bound := fun z ↦ M * ‖logNormalFactor ε z‖) (s := Set.univ) Filter.univ_mem
    (fun θ' _ ↦ ((cont_linMax hV).comp (cont_mp ε θ')).stronglyMeasurable.aestronglyMeasurable)
    (int_linMax_mp ε hV θ) ((InnerProductSpace.toDual ℝ Euc(d)).continuous
      |>.comp_aestronglyMeasurable hint_g.aestronglyMeasurable) (ae_of_all _ fun z θ' _ ↦ by
      dsimp only [F, M]; rw [Real.norm_eq_abs, mul_right_comm]; exact abs_linMax_mp_sub ε hV θ' θ z)
    ((int_lnf (d := d) ε).norm.const_mul M) h_diff).2
  rw [hasGradientAt_iff_hasFDerivAt, funext (perturbedMultiplicativeMaxObj_def ε V hV),
    perturbedMultiplicativeScaled_def]; exact hFD.congr_fderiv (by simpa [F'] using
      ((InnerProductSpace.toDual ℝ Euc(d)).toContinuousLinearMap.integral_comp_comm hint_g))
/-- Explicit gradient of $F_\varepsilon^\odot$ for $\varepsilon > 0$ and $\theta_i \neq 0$. -/
theorem gradient_perturbedMultiplicativeMaxObj {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : gradient (perturbedMultiplicativeMaxObj ε V hV) θ =
      perturbedMultiplicativeScaled ε f θ :=
  (hasGradientAt_perturbedMultiplicativeMaxObj hε hV hf_meas hf hθ).gradient
/-- Unique regularized maximizer in $\mathrm{dom}(\Omega_\varepsilon^\odot)$ if $\theta_i\neq 0$. -/
theorem isUniqueRegularizedMaximizer_perturbedMultiplicativeScaled {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : IsUniqueRegularizedMaximizer
      (perturbedMultiplicativeOmega ε V hV) θ (perturbedMultiplicativeScaled ε f θ) := by
  have hmax := isRegularizedMaximizer_perturbedMultiplicativeScaled ε hV hf_meas hf θ
  have hΩμ := perturbedMultiplicativeOmega_perturbedMultiplicativeScaled_eq_zero ε hV hf_meas hf θ
  have hval : regularizedObj (perturbedMultiplicativeOmega ε V hV) θ
      (perturbedMultiplicativeScaled ε f θ) = perturbedMultiplicativeMaxObj ε V hV θ := by
    rw [regularizedObj_def, hΩμ, EReal.toReal_zero, sub_zero]
    exact inner_scaled_self ε hV hf_meas hf θ
  rw [isUniqueRegularizedMaximizer_iff]; refine ⟨hmax, fun ν hν hge ↦ ?_⟩
  rcases Convex.mem_effectiveDomain_iff.mp hν with ⟨hνb, hνt⟩
  have her := le_antisymm (hval ▸ ((isRegularizedMaximizer_iff _ _ _).mp hmax).2 ν hν) (hval ▸ hge)
  rw [regularizedObj_def] at her; have hse : (perturbedMultiplicativeMaxObj ε V hV θ : EReal) +
      perturbedMultiplicativeOmega ε V hV ν = (innerₗ Euc(d) θ ν : EReal) := by
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hνt hνb, ← EReal.coe_add, show
      perturbedMultiplicativeMaxObj ε V hV θ + (perturbedMultiplicativeOmega ε V hV ν).toReal =
        ⟪θ, ν⟫_ℝ by linarith]
  rw [perturbedMultiplicativeOmega_def] at hse
  have hsub := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ Euc(d))
    (f := fun θ' ↦ (perturbedMultiplicativeMaxObj ε V hV θ' : EReal))).mpr hse
  have hg := hasGradientAt_perturbedMultiplicativeMaxObj hε hV hf_meas hf hθ
  exact (TauCeti.gradient_toReal_eq_of_mem_subdifferential hsub
    (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hg.differentiableAt).symm.trans hg.gradient
/-- Witness on $d = 2$ showing $\mathrm{dom}(\Omega_1^\odot) \not\subseteq \mathrm{conv}(V)$. -/
theorem exists_effectiveDomain_perturbedMultiplicativeOmega_not_subset_convexHull :
    ∃ (V : Finset Euc(2)) (hV : V.Nonempty) (f : Euc(2) → Euc(2)) (θ : Euc(2)), IsMaxOracle V f ∧
      Measurable f ∧ (∀ i, θ i ≠ 0) ∧
      perturbedMultiplicativeScaled 1 f θ ∈
        Convex.effectiveDomain (perturbedMultiplicativeOmega 1 V hV) ∧
      perturbedMultiplicativeScaled 1 f θ ∉ convexHull ℝ (V : Set Euc(2)) ∧
      ¬ (Convex.effectiveDomain (perturbedMultiplicativeOmega 1 V hV) ⊆
          convexHull ℝ (V : Set Euc(2))) ∧
      perturbedMultiplicativeScaled 1 f θ ≠ perturbedMultiplicativeLayer 1 f θ := by
  let vPos : Euc(2) := toLp 2 ![1, 1]; let vNeg : Euc(2) := toLp 2 ![-1, -1]
  let V : Finset Euc(2) := {vPos, vNeg}; have hV : V.Nonempty := ⟨vPos, by simp [V]⟩
  let f : Euc(2) → Euc(2) := canonicalMaxOracle V hV; let θ : Euc(2) := toLp 2 ![1, -1]
  have hf_max : IsMaxOracle V f := isMaxOracle_canonicalMaxOracle V hV
  have hf_meas : Measurable f := measurable_canonicalMaxOracle V hV
  have hθ_ne : ∀ i : Fin 2, θ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hfV : ∀ u, f u ∈ V := fun u ↦ ((isMaxOracle_iff V f).mp hf_max u).1
  have hdom : perturbedMultiplicativeScaled 1 f θ ∈
      Convex.effectiveDomain (perturbedMultiplicativeOmega 1 V hV) :=
    ((isRegularizedMaximizer_iff _ _ _).mp
      (isRegularizedMaximizer_perturbedMultiplicativeScaled 1 hV hf_meas hf_max θ)).1
  let diffL : Euc(2) →L[ℝ] ℝ := EuclideanSpace.proj 0 - EuclideanSpace.proj 1
  have hdL : ∀ u : Euc(2), diffL u = u 0 - u 1 := fun _ ↦ rfl
  have hconv_eq : ∀ μ ∈ convexHull ℝ (V : Set Euc(2)), μ 0 = μ 1 := fun μ hμ ↦ by
    rcases (Set.ext_iff.mp (convexHull_eq_setOf_expectation V) μ).mp hμ with ⟨q, -, rfl⟩
    have h0 : diffL (∑ v ∈ V, q v • v) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun v hv ↦ ?_
      rcases Finset.mem_insert.mp hv with rfl | h1; · simp [hdL, vPos]
      · rw [Finset.mem_singleton.mp h1]; simp [hdL, vNeg]
    rw [hdL] at h0; linarith
  set S := perturbedMultiplicativeScaled 1 f θ; let W : Set Euc(2) := {z | 1 < z 0 ∧ z 1 < 0}
  have hWo : IsOpen W := (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
    (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hS_pos : 0 < S 0 - S 1 := by
    have hint := int_had_oracle 1 hV hf_meas hfV θ
    have hcomm := (diffL.integral_comp_comm hint).symm; rw [← hdL S]
    dsimp only [S]; rw [perturbedMultiplicativeScaled_def, hcomm]
    have hlow := integral_mono ((integrable_const (Real.exp (1 / 2) - 1)).indicator
      hWo.measurableSet) (diffL.integrable_comp hint) fun z ↦ by
        dsimp only [Function.comp_apply]; rw [hdL, hadamard_apply, hadamard_apply]
        set w₀ := logNormalFactor 1 z 0; set w₁ := logNormalFactor 1 z 1
        have hip : ⟪multPerturb 1 θ z, vPos⟫_ℝ = w₀ - w₁ := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [multPerturb_def, θ, vPos, w₀, w₁]; ring
        have hin : ⟪multPerturb 1 θ z, vNeg⟫_ℝ = -(w₀ - w₁) := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [multPerturb_def, θ, vNeg, w₀, w₁]; ring
        by_cases hzW : z ∈ W
        · simp only [Set.indicator_of_mem hzW]; rcases hzW with ⟨hz0, hz1⟩
          have hw0 : Real.exp (1 / 2) ≤ w₀ := by
            rw [show w₀ = _ from logNormalFactor_apply 1 z 0, Real.exp_le_exp]; linarith
          have hw1 : w₁ ≤ 1 := by
            rw [show w₁ = _ from logNormalFactor_apply 1 z 1, Real.exp_le_one_iff]; linarith
          have h1lt : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
          simp [eq_left_pair hf_max (by linarith), vPos]; linarith
        · simp only [Set.indicator_of_notMem hzW]
          rcases Finset.mem_insert.mp (hfV (multPerturb 1 θ z)) with hfp | hfn
          · have hopt := ((isMaxOracle_iff V f).mp hf_max (multPerturb 1 θ z)).2 vNeg (by simp [V])
            rw [hfp, hip, hin] at hopt; simp [hfp, vPos]; linarith
          · have hfn' := Finset.mem_singleton.mp hfn
            have hopt := ((isMaxOracle_iff V f).mp hf_max (multPerturb 1 θ z)).2 vPos (by simp [V])
            rw [hfn', hip, hin] at hopt; simp [hfn', vNeg]; linarith
    rw [integral_indicator_const _ hWo.measurableSet, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (mul_pos (measReal_pos_open hWo ⟨toLp 2 ![2, -1], by norm_num [W]⟩)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))) hlow
  have hSnc : S ∉ convexHull ℝ (V : Set Euc(2)) := fun hmem ↦ by linarith [hconv_eq S hmem]
  have hL_conv := perturbedMultiplicativeLayer_mem_convexHull 1 hf_meas hfV θ
  refine ⟨V, hV, f, θ, hf_max, hf_meas, hθ_ne, hdom, hSnc, fun hsub ↦ hSnc (hsub hdom),
    fun heq ↦ hSnc (by dsimp [S]; rwa [heq])⟩
/-! ### Perturbed Fenchel-Young imitation loss gradients and subgradients -/
/-- Gradient of the additive perturbed Fenchel-Young loss. -/
theorem hasGradientAt_perturbedAdditiveFYLoss {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (yBar θ : Euc(d)) : HasGradientAt (perturbedAdditiveFYLoss ε V hV yBar)
      (perturbedAdditiveLayer ε f θ - yBar) θ := (funext (perturbedAdditiveFYLoss_def ε V hV yBar))
  ▸ hasGradientAt_sub_inner (hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas hf θ) yBar
/-- Explicit gradient value of the additive perturbed Fenchel-Young loss. -/
theorem gradient_perturbedAdditiveFYLoss {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)} (hV : V.Nonempty)
    {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f) (yBar θ : Euc(d)) :
    gradient (perturbedAdditiveFYLoss ε V hV yBar) θ = perturbedAdditiveLayer ε f θ - yBar :=
  (hasGradientAt_perturbedAdditiveFYLoss hε hV hf_meas hf yBar θ).gradient
/-- Convex subgradient membership for the additive perturbed Fenchel-Young loss. -/
theorem mem_subdifferential_perturbedAdditiveFYLoss {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (yBar θ : Euc(d)) : perturbedAdditiveLayer ε f θ - yBar ∈ TauCeti.subdifferential
      (innerₗ Euc(d)) (fun θ' ↦ (perturbedAdditiveFYLoss ε V hV yBar θ' : EReal)) θ := by
  simp_rw [perturbedAdditiveFYLoss_def]; exact mem_subdifferential_sub_inner
    (convexOn_perturbedAdditiveMaxObj ε V hV) (hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas
      hf θ) yBar
/-- Subgradient membership in $\partial_\theta \mathcal{L}_{\Omega_\varepsilon^+}^{\mathrm{FY}}$. -/
theorem mem_subdifferential_fenchelYoungLoss_perturbedAdditiveOmega {ε : ℝ} (hε : 0 < ε)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) {yBar : Euc(d)} (hyBar : yBar ∈ convexHull ℝ (V : Set Euc(d)))
    (θ : Euc(d)) : perturbedAdditiveLayer ε f θ - yBar ∈ TauCeti.subdifferential (innerₗ Euc(d))
      (fenchelYoungLoss (perturbedAdditiveOmega ε V hV) yBar) θ := by
  have hyd : yBar ∈ Convex.effectiveDomain (perturbedAdditiveOmega ε V hV) :=
    (effectiveDomain_perturbedAdditiveOmega_eq_convexHull ε V hV).symm ▸ hyBar
  have hcont : Continuous (perturbedAdditiveMaxObj ε V hV) := continuous_iff_continuousAt.mpr
    fun x ↦ (hasGradientAt_perturbedAdditiveMaxObj hε hV hf_meas hf x).differentiableAt.continuousAt
  rw [perturbedAdditiveOmega_def] at hyd ⊢; rw [subdifferential_fenchelYoungLoss_conjugate_eq
    (convexOn_perturbedAdditiveMaxObj ε V hV) hcont hyd θ]; simpa [perturbedAdditiveFYLoss_def]
    using mem_subdifferential_perturbedAdditiveFYLoss hε hV hf_meas hf yBar θ
/-- Gradient of the multiplicative perturbed Fenchel-Young loss when $\theta_i \neq 0$. -/
theorem hasGradientAt_perturbedMultiplicativeFYLoss {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (yBar : Euc(d)) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : HasGradientAt (perturbedMultiplicativeFYLoss
      ε V hV yBar) (perturbedMultiplicativeScaled ε f θ - yBar) θ := (funext
  (perturbedMultiplicativeFYLoss_def ε V hV yBar)) ▸ hasGradientAt_sub_inner
    (hasGradientAt_perturbedMultiplicativeMaxObj hε hV hf_meas hf hθ) _
/-- Explicit gradient value of the multiplicative perturbed Fenchel-Young loss. -/
theorem gradient_perturbedMultiplicativeFYLoss {ε : ℝ} (hε : 0 < ε) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (yBar : Euc(d)) {θ : Euc(d)} (hθ : ∀ i, θ i ≠ 0) : gradient (perturbedMultiplicativeFYLoss
      ε V hV yBar) θ = perturbedMultiplicativeScaled ε f θ - yBar :=
  (hasGradientAt_perturbedMultiplicativeFYLoss hε hV hf_meas hf yBar hθ).gradient
/-- Convex subgradient membership for the multiplicative perturbed Fenchel-Young loss. -/
theorem mem_subdifferential_perturbedMultiplicativeFYLoss (ε : ℝ) {V : Finset Euc(d)}
    (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f) (hf : IsMaxOracle V f)
    (yBar θ : Euc(d)) : perturbedMultiplicativeScaled ε f θ - yBar ∈ TauCeti.subdifferential
      (innerₗ Euc(d)) (fun θ' ↦ (perturbedMultiplicativeFYLoss ε V hV yBar θ' : EReal)) θ := by
  have hsub := mem_subdifferential_perturbedMultiplicativeMaxObj ε hV hf_meas hf θ
  rw [TauCeti.mem_subdifferential_coe_iff] at hsub ⊢; intro θ'; have h1 := hsub θ'
  rw [innerₗ_apply_apply, inner_sub_left] at h1; rw [innerₗ_apply_apply,
    perturbedMultiplicativeFYLoss_def, perturbedMultiplicativeFYLoss_def, inner_sub_right,
    inner_sub_left, inner_sub_left]; linarith
/-- Exact Fenchel-Young subgradient membership for $\mathcal{L}_{\Omega_\varepsilon^\odot}$. -/
theorem mem_subdifferential_fenchelYoungLoss_perturbedMultiplicativeOmega (ε : ℝ)
    {V : Finset Euc(d)} (hV : V.Nonempty) {f : Euc(d) → Euc(d)} (hf_meas : Measurable f)
    (hf : IsMaxOracle V f) {yBar : Euc(d)}
    (hyBar : yBar ∈ Convex.effectiveDomain (perturbedMultiplicativeOmega ε V hV)) (θ : Euc(d)) :
    perturbedMultiplicativeScaled ε f θ - yBar ∈ TauCeti.subdifferential
      (innerₗ Euc(d)) (fenchelYoungLoss (perturbedMultiplicativeOmega ε V hV) yBar) θ := by
  rw [perturbedMultiplicativeOmega_def] at *; rw [subdifferential_fenchelYoungLoss_conjugate_eq
    (convexOn_perturbedMultiplicativeMaxObj ε V hV) (continuous_perturbedMultiplicativeMaxObj ε V
      hV) hyBar θ]; simpa [perturbedMultiplicativeFYLoss_def] using
    mem_subdifferential_perturbedMultiplicativeFYLoss ε hV hf_meas hf yBar θ
end Papers.arxiv_2207_13513
