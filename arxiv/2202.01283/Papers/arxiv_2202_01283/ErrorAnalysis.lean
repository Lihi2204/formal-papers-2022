module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_01283.Defs

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2202_01283.Stability
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Weighted `L²` Error Concentration and Truncated `L²`-Risk

Formalizes Section 3 (Theorems 2 and 3) of BenSaber, Dabo-Niang, and Karoui
(`arXiv:2202.01283v1`) under standard Lean axioms.

## Main declarations

* `jacobiWeightedInner_sub_jacobiProj_basis`, `jacobiWeightedNormSq_sub_estimator`: weighted
  orthogonality and Pythagorean risk decomposition.
* `ols_coeff_diff_norm_sq_le`: deterministic OLS perturbation bounds
  (`\eqref{Eq3.10}`–`\eqref{Eq3.12}`).
* `jacobiOlsEstimator_weighted_error_prob`, `jacobiOlsEstimator_weighted_error_prob_posDef`:
  repaired Theorem 2 weighted `L²` error concentration (`\eqref{Eq3.18}`).
* `truncJacobiEstimator_l2_risk`: repaired Theorem 3 truncated `L²`-risk (`\eqref{L2risk}`).

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* `\eqref{Eq3.10}`–`\eqref{Eq3.12}`: `ols_coeff_diff_norm_sq_le`.
* Theorem 2 (, `\eqref{Eq3.17}`–`\eqref{Eq3.18}`):
  `jacobiOlsEstimator_weighted_error_prob`, `jacobiOlsEstimator_weighted_error_prob_posDef`.
* Theorem 3 (, `\eqref{Eq0.3}`): `truncJacobiEstimator_l2_risk`.

## Formalization notes

See `Papers/arxiv_2202_01283/ErrataWitnesses.lean`, `Papers/arxiv_2202_01283/RiskErrata.lean`,
and `Papers/arxiv_2202_01283/README.md` (`## Formalization Notes`) for verified counterexamples
and discrepancies in Theorems 2 and 3.
-/

public section
noncomputable section
open Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator
namespace Papers.arxiv_2202_01283

/-! ### 1. Beta-Product Density Bridge and Weighted Pythagoras Identity -/

/-- Constant value `tensorJacobiBasis d α 0 x = (√γ_{α, d})⁻¹` of the degree-`0` basis mode. -/
lemma tensorJacobiBasis_zero (d : ℕ) {α : ℝ} (hα : -1 < α) (x : Fin d → ℝ) :
    tensorJacobiBasis d α 0 x = (Real.sqrt (gammaConst d α))⁻¹ := by
  have ha : 0 < α + 1 := by linarith
  have hb := (ProbabilityTheory.beta_pos ha ha).le
  have h0 : shiftedJacobiNormSq (α + 1) (α + 1) 0 = ProbabilityTheory.beta (α + 1) (α + 1) := by
    simp [shiftedJacobiNormSq_def, ProbabilityTheory.beta]
  rw [tensorJacobiBasis_def]; simp_rw [show ∀ j : Fin d, normShiftedJacobi α ((0 : Fin d → ℕ) j)
    (x j) = (Real.sqrt (ProbabilityTheory.beta (α + 1) (α + 1)))⁻¹ from fun _ ↦ by
      simp [normShiftedJacobi_def, h0, one_div], Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow, gammaConst_def]
  congr 1; exact (Real.sqrt_eq_iff_eq_sq (pow_nonneg hb d) (pow_nonneg (Real.sqrt_nonneg _) d)).mpr
    (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb]) |>.symm

private lemma integral_unitCube_tensorWeight (d : ℕ) {α : ℝ} (hα : -1 < α) :
    ∫ x in unitCube d, tensorWeight d α x = gammaConst d α := by
  have h1 := jacobiWeightedInner_tensorJacobiBasis (d := d) hα 0 0
  simp only [↓reduceIte, jacobiWeightedInner_def, tensorJacobiBasis_zero d hα] at h1
  rw [show (∫ x in unitCube d, (Real.sqrt (gammaConst d α))⁻¹ * (Real.sqrt (gammaConst d α))⁻¹ *
      tensorWeight d α x) = (gammaConst d α)⁻¹ * ∫ x in unitCube d, tensorWeight d α x by
    rw [← integral_const_mul]; congr 1; ext; rw [← mul_inv, Real.mul_self_sqrt
      (gammaConst_pos d hα).le]] at h1
  field_simp [(gammaConst_pos d hα).ne'] at h1; linarith

private lemma continuous_jacobiProj {d : ℕ} (α : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ) :
    Continuous (jacobiProj d α N f) := by
  rw [show jacobiProj d α N f = fun x ↦ ∑ m : Fin d → Fin (N + 1), jacobiCoeff d α f
    (fun j ↦ (m j).val) * tensorJacobiBasis d α (fun j ↦ (m j).val) x from
    funext (jacobiProj_def d α N f)]; fun_prop

private lemma measurable_tensorWeight (d : ℕ) (α : ℝ) : Measurable (tensorWeight d α) := by
  rw [show tensorWeight d α = fun x ↦ ∏ j : Fin d, (x j ^ α * (1 - x j) ^ α) by
    ext; simp [tensorWeight_def, omegaWeight_def]]
  fun_prop

private lemma tensorWeight_meas_nn (d : ℕ) {α : ℝ} (hα : -1 < α) :
    Measurable (fun x ↦ (gammaConst d α)⁻¹ * tensorWeight d α x) ∧
      0 ≤ᵐ[volume.restrict (unitCube d)]
        (fun x : Fin d → ℝ ↦ (gammaConst d α)⁻¹ * tensorWeight d α x) :=
  ⟨measurable_const.mul (measurable_tensorWeight d α),
   (ae_restrict_mem (measurableSet_unitCube d)).mono fun _ hx ↦
     mul_nonneg (inv_nonneg.mpr (gammaConst_pos d hα).le) (tensorWeight_nonneg hx)⟩

private lemma betaProdMeasure_eq_withDensity (d : ℕ) {α : ℝ} (hα : -1 < α) :
    betaProdMeasure d α = (volume.restrict (unitCube d)).withDensity
      (fun x ↦ ENNReal.ofReal ((gammaConst d α)⁻¹ * tensorWeight d α x)) := by
  have ha : 0 < α + 1 := by linarith
  have : IsProbabilityMeasure (betaMeasure (α + 1) (α + 1)) := isProbabilityMeasureBeta ha ha
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα
  refine Measure.ext_pi fun s hs ↦ ?_
  rw [betaProdMeasure_def, Measure.pi_pi, withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_restrict (MeasurableSet.univ_pi hs), unitCube_def, ← Set.pi_inter_distrib,
    MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  let f1 : Fin d → ℝ → ℝ≥0∞ := fun _ t ↦
    ENNReal.ofReal ((ProbabilityTheory.beta (α + 1) (α + 1))⁻¹ * omegaWeight α t)
  have hf1_m : ∀ j, Measurable (f1 j) := fun j ↦ by
    rw [show f1 j = fun t ↦ ENNReal.ofReal ((ProbabilityTheory.beta (α + 1) (α + 1))⁻¹ *
      (t ^ α * (1 - t) ^ α)) by ext t; simp [f1, omegaWeight_def]]; fun_prop
  rw [show (∫⁻ x, ENNReal.ofReal ((gammaConst d α)⁻¹ * tensorWeight d α x) ∂Measure.pi fun j ↦
        volume.restrict (s j ∩ Set.Icc (0 : ℝ) 1)) = ∫⁻ x, ∏ j : Fin d, f1 j (x j) ∂Measure.pi
          fun j ↦ volume.restrict (s j ∩ Set.Icc (0 : ℝ) 1) by
      refine lintegral_congr_ae ?_; rw [← MeasureTheory.Measure.restrict_pi_pi]
      refine (ae_restrict_mem (MeasurableSet.univ_pi fun j ↦ (hs j).inter measurableSet_Icc)).mono
        fun x hx ↦ ?_
      dsimp only; rw [gammaConst_def, tensorWeight_def, ← inv_pow,
        show (ProbabilityTheory.beta (α + 1) (α + 1))⁻¹ ^ d = ∏ _j : Fin d,
          (ProbabilityTheory.beta (α + 1) (α + 1))⁻¹ by simp, ← Finset.prod_mul_distrib,
        ENNReal.ofReal_prod_of_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr
          (ProbabilityTheory.beta_pos ha ha).le) (omegaWeight_nonneg
            (Set.mem_univ_pi.mp hx j).2.1 (Set.mem_univ_pi.mp hx j).2.2)],
    TauCeti.lintegral_fintype_prod_eq_prod _ hf1_m]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo, withDensity_apply _ (hs j),
    Measure.restrict_restrict (hs j), Measure.restrict_congr_set
      (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm)]
  refine setLIntegral_congr_fun ((hs j).inter measurableSet_Ioo) fun t ht ↦ ?_
  rw [ProbabilityTheory.betaPDF_of_pos_lt_one ht.2.1 ht.2.2]; dsimp only [f1]; rw [omegaWeight_def]
  congr 1; rw [add_sub_cancel_right, one_div]; ring

private lemma betaProdMeasure_abs_cont (d : ℕ) {α : ℝ} (hα : -1 < α) :
    betaProdMeasure d α ≪ volume.restrict (unitCube d) := by
  rw [betaProdMeasure_eq_withDensity d hα]
  exact withDensity_absolutelyContinuous _ _

private lemma ae_comp_of_hasLaw_of_ae_unitCube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {α : ℝ} (hα : -1 < α) {X : Ω → Fin d → ℝ}
    (hX : HasLaw X (betaProdMeasure d α) μ) {p : (Fin d → ℝ) → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (unitCube d), p x) :
    ∀ᵐ ω ∂μ, p (X ω) :=
  ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ betaProdMeasure_abs_cont d hα hp)

/-- Integral transfer from `betaProdMeasure d α` to the `ω_α`-weighted integral on `unitCube d`. -/
lemma integral_betaProdMeasure_real_eq (d : ℕ) {α : ℝ} (hα : -1 < α) (g : (Fin d → ℝ) → ℝ) :
    ∫ x, g x ∂betaProdMeasure d α =
      (gammaConst d α)⁻¹ * ∫ x in unitCube d, g x * tensorWeight d α x := by
  obtain ⟨hm, hnn⟩ := tensorWeight_meas_nn d hα
  rw [betaProdMeasure_eq_withDensity d hα,
    TauCeti.Probability.integral_withDensity_ofReal hm.aemeasurable hnn]
  simp_rw [smul_eq_mul, mul_assoc]; rw [integral_const_mul]
  congr 1; exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _

private lemma integrableOn_mul_tensorWeight_of_continuousOn {d : ℕ} {α : ℝ} (hα : -1 < α)
    {g : (Fin d → ℝ) → ℝ} (hg : ContinuousOn g (unitCube d)) :
    IntegrableOn (fun x ↦ g x * tensorWeight d α x) (unitCube d) volume := by
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα
  obtain ⟨M, hM⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
    IsCompact (unitCube d)).exists_bound_of_continuousOn hg
  have hae := ae_mem_unitCube_betaProdMeasure d hα
  have hm_g : AEStronglyMeasurable g (betaProdMeasure d α) := by
    have hr := hg.aestronglyMeasurable (μ := betaProdMeasure d α) (measurableSet_unitCube d)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hr
  have hint := Integrable.of_mem_Icc (-M) M hm_g.aemeasurable
    (hae.mono fun x hx ↦ abs_le.mp (Real.norm_eq_abs (g x) ▸ hM x hx))
  obtain ⟨hm, hnn⟩ := tensorWeight_meas_nn d hα
  rw [betaProdMeasure_eq_withDensity d hα,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hm.aemeasurable hnn] at hint
  refine (hint.const_mul (gammaConst d α)).congr (ae_of_all _ fun _ ↦ ?_)
  simp only [smul_eq_mul]; field_simp [(gammaConst_pos d hα).ne']

private lemma integrableOn_mul_tensorWeight_of_L2 {d : ℕ} {α : ℝ} (hα : -1 < α)
    {f g : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hf_L2 : IntegrableOn (fun x ↦ f x ^ 2 * tensorWeight d α x) (unitCube d) volume)
    (hg : ContinuousOn g (unitCube d)) :
    IntegrableOn (fun x ↦ f x * g x * tensorWeight d α x) (unitCube d) volume := by
  obtain ⟨M, hM⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
    IsCompact (unitCube d)).exists_bound_of_continuousOn hg
  set M₀ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hM₀_bd : ∀ x ∈ unitCube d, |g x| ≤ M₀ :=
    fun x hx ↦ (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
  have hdom : IntegrableOn (fun x ↦ (f x ^ 2 + M₀ ^ 2) * tensorWeight d α x)
      (unitCube d) volume := by
    have h1 := integrableOn_mul_tensorWeight_of_continuousOn hα
      (g := fun _ : Fin d → ℝ ↦ M₀ ^ 2) continuousOn_const
    exact (hf_L2.add h1).congr_fun (fun _ _ ↦ (add_mul _ _ _).symm) (measurableSet_unitCube d)
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x * tensorWeight d α x)
      (volume.restrict (unitCube d)) :=
    (hf.mul (hg.aestronglyMeasurable (measurableSet_unitCube d))).mul
      (measurable_tensorWeight d α).aestronglyMeasurable
  refine hdom.mono' hmeas ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
  have hw_nn := tensorWeight_nonneg (α := α) hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
  have h2 : 2 * (|f x| * M₀) ≤ f x ^ 2 + M₀ ^ 2 := by
    simpa [sq_abs, mul_assoc] using two_mul_le_add_sq |f x| M₀
  have hfg : |f x * g x| ≤ f x ^ 2 + M₀ ^ 2 := by
    rw [abs_mul]
    calc |f x| * |g x| ≤ |f x| * M₀ := mul_le_mul_of_nonneg_left (hM₀_bd x hx) (abs_nonneg _)
      _ ≤ 2 * (|f x| * M₀) := by linarith [mul_nonneg (abs_nonneg (f x)) hM₀_nn]
      _ ≤ f x ^ 2 + M₀ ^ 2 := h2
  exact mul_le_mul_of_nonneg_right hfg hw_nn

private lemma integrableOn_sq_tensorWeight_of_bdd {d : ℕ} {α : ℝ} (hα : -1 < α)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    {M : ℝ} (hf_bd : ∀ᵐ x ∂volume.restrict (unitCube d), |f x| ≤ M) :
    IntegrableOn (fun x ↦ f x ^ 2 * tensorWeight d α x) (unitCube d) volume := by
  have hdom := integrableOn_mul_tensorWeight_of_continuousOn hα
    (g := fun _ : Fin d → ℝ ↦ M ^ 2) continuousOn_const
  have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ 2 * tensorWeight d α x)
      (volume.restrict (unitCube d)) :=
    ((continuous_pow 2).comp_aestronglyMeasurable hf).mul
      (measurable_tensorWeight d α).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d), hf_bd] with x hx hfx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx))]
  have hsq : f x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
  exact mul_le_mul_of_nonneg_right hsq (tensorWeight_nonneg hx)

private lemma indicator_unitCube_props {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    (hg : ContinuousOn g (unitCube d)) :
    Measurable ((unitCube d).indicator g) ∧ ∃ C ≥ 0, ∀ x, |(unitCube d).indicator g x| ≤ C := by
  refine ⟨measurable_of_restrict_of_restrict_compl (measurableSet_unitCube d)
    (by rw [show (unitCube d).domRestrict ((unitCube d).indicator g) = (unitCube d).domRestrict g
          from funext fun ⟨_, hx⟩ ↦ Set.indicator_of_mem hx g]
        exact (continuousOn_iff_continuous_domRestrict.mp hg).measurable)
    (by rw [show (unitCube d)ᶜ.domRestrict ((unitCube d).indicator g) = fun _ ↦ 0 from funext
          fun ⟨_, hx⟩ ↦ Set.indicator_of_notMem hx g]; exact measurable_const), ?_⟩
  obtain ⟨C, hC⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
    IsCompact (unitCube d)).exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ unitCube d
  · rw [Set.indicator_of_mem hx]; exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact le_max_right _ _

private lemma ae_mem_unitCube_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {α : ℝ} (hα : -1 < α) {X : Ω → Fin d → ℝ} (hX : HasLaw X (betaProdMeasure d α) μ) :
    ∀ᵐ ω ∂μ, X ω ∈ unitCube d :=
  (ae_map_iff hX.aemeasurable (measurableSet_unitCube d)).mp
    (hX.map_eq.symm ▸ ae_mem_unitCube_betaProdMeasure d hα)

/-- Second moment of a sum of mean-zero independent `L²` random variables. -/
lemma integral_sum_sq_eq_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {A : Fin n → Ω → ℝ} (hA_ind : iIndepFun A μ) (hA_L2 : ∀ i, MemLp (A i) 2 μ)
    (hA_mean : ∀ i, ∫ ω, A i ω ∂μ = 0) :
    ∫ ω, (∑ i : Fin n, A i ω) ^ 2 ∂μ = ∑ i : Fin n, ∫ ω, (A i ω) ^ 2 ∂μ := by
  have hint : ∀ i j : Fin n, Integrable (fun ω ↦ A i ω * A j ω) μ :=
    fun i j ↦ (hA_L2 i).integrable_mul (hA_L2 j)
  rw [show (fun ω ↦ (∑ i : Fin n, A i ω) ^ 2) = fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, A i ω * A j ω
      by ext; rw [sq, Finset.sum_mul_sum],
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j _ hji; rw [(hA_ind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hA_L2 i).aestronglyMeasurable (hA_L2 j).aestronglyMeasurable, hA_mean i, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Orthogonality `(f - π_N f) ⊥ Φ_m^α` in `L²([0, 1]^d, ω_α)` for `m ∈ [[0, N]]^d`. -/
lemma jacobiWeightedInner_sub_jacobiProj_basis {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hf_L2 : IntegrableOn (fun x ↦ f x ^ 2 * tensorWeight d α x) (unitCube d) volume)
    (m : Fin d → Fin (N + 1)) :
    jacobiWeightedInner d α (fun x ↦ f x - jacobiProj d α N f x)
      (tensorJacobiBasis d α (fun j ↦ (m j).val)) = 0 := by
  let b := tensorJacobiBasis d α (fun j ↦ (m j).val)
  have hcb := continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)
  have h1 := integrableOn_mul_tensorWeight_of_L2 hα hf hf_L2 hcb.continuousOn
  have h2 := integrableOn_mul_tensorWeight_of_continuousOn hα
    (g := fun x ↦ jacobiProj d α N f x * b x)
    ((continuous_jacobiProj α N f).continuousOn.mul hcb.continuousOn)
  rw [jacobiWeightedInner_def, show (fun x ↦ (f x - jacobiProj d α N f x) * b x *
      tensorWeight d α x) = fun x ↦ f x * b x * tensorWeight d α x -
        jacobiProj d α N f x * b x * tensorWeight d α x by ext; ring,
    integral_sub h1 h2, ← jacobiWeightedInner_def, ← jacobiCoeff_def,
    show (fun x ↦ jacobiProj d α N f x * b x * tensorWeight d α x) = fun x ↦ ∑ k : Fin d →
      Fin (N + 1), jacobiCoeff d α f (fun j ↦ (k j).val) * (tensorJacobiBasis d α
        (fun j ↦ (k j).val) x * b x * tensorWeight d α x) by
      ext x; rw [jacobiProj_def, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun k _ ↦ by
      have hk_int := integrableOn_mul_tensorWeight_of_continuousOn hα
        (g := fun x ↦ tensorJacobiBasis d α (fun j ↦ (k j).val) x * b x)
        ((continuous_tensorJacobiBasis d α (fun j ↦ (k j).val)).continuousOn.mul hcb.continuousOn)
      simpa only [mul_assoc] using hk_int.const_mul _]
  have hterm (k : Fin d → Fin (N + 1)) : (∫ x in unitCube d, jacobiCoeff d α f
      (fun j ↦ (k j).val) * (tensorJacobiBasis d α (fun j ↦ (k j).val) x * b x *
        tensorWeight d α x)) = if k = m then jacobiCoeff d α f (fun j ↦ (m j).val) else 0 := by
    rw [integral_const_mul, ← jacobiWeightedInner_def, jacobiWeightedInner_tensorJacobiBasis hα]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, show (fun j : Fin d ↦ (k j).val) ≠ fun j ↦ (m j).val from
        fun h ↦ hkm (funext fun j ↦ Fin.ext (congrFun h j))]
  simp_rw [hterm]; simp

private lemma integral_sub_jacobiProj_tensorWeight {d : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hf_L2 : IntegrableOn (fun x ↦ f x ^ 2 * tensorWeight d α x) (unitCube d) volume) :
    ∫ x in unitCube d, (f x - jacobiProj d α N f x) * tensorWeight d α x = 0 := by
  have horth := jacobiWeightedInner_sub_jacobiProj_basis hα N hf hf_L2 0
  rw [jacobiWeightedInner_def, show (fun j : Fin d ↦ ((0 : Fin d → Fin (N + 1)) j).val) = 0
    from rfl] at horth
  simp_rw [tensorJacobiBasis_zero d hα] at horth
  rw [show (∫ x in unitCube d, (f x - jacobiProj d α N f x) * (Real.sqrt (gammaConst d α))⁻¹ *
      tensorWeight d α x) = (Real.sqrt (gammaConst d α))⁻¹ * ∫ x in unitCube d,
      (f x - jacobiProj d α N f x) * tensorWeight d α x by
    rw [← integral_const_mul]; congr 1; ext; ring] at horth
  exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr
    (gammaConst_pos d hα)).ne')

/-- Weighted Pythagorean decomposition of `‖f - f̂_N^α‖_α²` into approximation error
`‖f - π_N f‖_α²` plus squared `ℓ₂` coefficient error. -/
theorem jacobiWeightedNormSq_sub_estimator {d n : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hf_L2 : IntegrableOn (fun x ↦ f x ^ 2 * tensorWeight d α x) (unitCube d) volume)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    jacobiWeightedNormSq d α (fun x ↦ f x - jacobiOlsEstimator α N X Y x) =
      jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x) +
        ∑ m : Fin d → Fin (N + 1),
          (jacobiOlsCoeffs α N X Y m - jacobiCoeff d α f (fun j ↦ (m j).val)) ^ 2 := by
  let θ := fun x ↦ f x - jacobiProj d α N f x
  let cD := fun m : Fin d → Fin (N + 1) ↦
    jacobiCoeff d α f (fun j ↦ (m j).val) - jacobiOlsCoeffs α N X Y m
  let g := fun x ↦ ∑ m : Fin d → Fin (N + 1), cD m * tensorJacobiBasis d α (fun j ↦ (m j).val) x
  have hpc := continuous_jacobiProj α N f
  have hθ_m : AEStronglyMeasurable θ (volume.restrict (unitCube d)) :=
    hf.sub hpc.aestronglyMeasurable
  have hp2 : IntegrableOn (fun x ↦ jacobiProj d α N f x ^ 2 * tensorWeight d α x)
      (unitCube d) volume := integrableOn_mul_tensorWeight_of_continuousOn hα
    (hpc.continuousOn.pow 2)
  have hθ_L2 : IntegrableOn (fun x ↦ θ x ^ 2 * tensorWeight d α x) (unitCube d) volume := by
    refine ((hf_L2.const_mul 2).add (hp2.const_mul 2)).mono'
      (((continuous_pow 2).comp_aestronglyMeasurable hθ_m).mul
        (measurable_tensorWeight d α).aestronglyMeasurable)
      ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
    have hw := tensorWeight_nonneg (α := α) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
    have hsq : θ x ^ 2 ≤ 2 * f x ^ 2 + 2 * jacobiProj d α N f x ^ 2 := by
      dsimp only [θ]; nlinarith [sq_nonneg (f x + jacobiProj d α N f x)]
    calc θ x ^ 2 * tensorWeight d α x
        ≤ (2 * f x ^ 2 + 2 * jacobiProj d α N f x ^ 2) * tensorWeight d α x :=
          mul_le_mul_of_nonneg_right hsq hw
      _ = 2 * (f x ^ 2 * tensorWeight d α x) +
            2 * (jacobiProj d α N f x ^ 2 * tensorWeight d α x) := by ring
  have hgc : Continuous g := by dsimp only [g]; fun_prop
  have hig := integrableOn_mul_tensorWeight_of_continuousOn hα (g := fun x ↦ g x ^ 2)
    (hgc.continuousOn.pow 2)
  have hic := integrableOn_mul_tensorWeight_of_L2 hα hθ_m hθ_L2 hgc.continuousOn
  have hiθg : IntegrableOn (fun x ↦ θ x ^ 2 * tensorWeight d α x + g x ^ 2 * tensorWeight d α x)
      (unitCube d) volume := hθ_L2.add hig
  rw [jacobiWeightedNormSq_def]
  change ∫ x in unitCube d, (f x - jacobiOlsEstimator α N X Y x) ^ 2 * tensorWeight d α x = _
  rw [show (fun x ↦ (f x - jacobiOlsEstimator α N X Y x) ^ 2 * tensorWeight d α x) = fun x ↦
      (θ x ^ 2 * tensorWeight d α x + g x ^ 2 * tensorWeight d α x) +
        2 * (θ x * g x * tensorWeight d α x) by
      ext x; have : f x - jacobiOlsEstimator α N X Y x = θ x + g x := by
        dsimp only [θ, g, cD]; rw [jacobiProj_def, jacobiOlsEstimator_def]
        simp_rw [sub_mul, Finset.sum_sub_distrib]; abel
      rw [this]; ring,
    integral_add hiθg (hic.const_mul 2), integral_add hθ_L2 hig, integral_const_mul]
  have horth : ∫ x in unitCube d, θ x * g x * tensorWeight d α x = 0 := by
    rw [show (fun x ↦ θ x * g x * tensorWeight d α x) = fun x ↦ ∑ m : Fin d → Fin (N + 1),
        cD m * (θ x * tensorJacobiBasis d α (fun j ↦ (m j).val) x * tensorWeight d α x) by
        ext x; dsimp only [g]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun m _ ↦ by
        have hm_int := integrableOn_mul_tensorWeight_of_L2 hα hθ_m hθ_L2
          (continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)).continuousOn
        simpa only [mul_assoc] using hm_int.const_mul (cD m)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_const_mul, ← jacobiWeightedInner_def,
      jacobiWeightedInner_sub_jacobiProj_basis hα N hf hf_L2 m, mul_zero]
  rw [horth, mul_zero, add_zero, ← jacobiWeightedNormSq_def, ← jacobiWeightedNormSq_def d α g,
    jacobiWeightedNormSq_linComb hα N cD]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [cD]; ring

/-! ### 2. Deterministic OLS Perturbation Bounds (`\eqref{Eq3.10}`–`\eqref{Eq3.12}`) -/

/-- Deterministic OLS perturbation bounds for `Ĉ_N - C_N(f)` when `G = Fᵀ F` is positive
definite (`\eqref{Eq3.10}` and `\eqref{Eq3.12}`). -/
theorem ols_coeff_diff_norm_sq_le {d n : ℕ} (α : ℝ) (N : ℕ) (f : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ)
    (hG : (ProbabilityTheory.gramMatrix (designMatrix α N X)).PosDef) :
    let Y : Fin n → ℝ := fun i ↦ f (X i) + ε i
    let c : (Fin d → Fin (N + 1)) → ℝ := fun m ↦ jacobiCoeff d α f (fun j ↦ (m j).val)
    let ΔP : Fin n → ℝ := fun i ↦ Real.sqrt (gammaConst d α / (n : ℝ)) *
      ((f (X i) - jacobiProj d α N f (X i)) + ε i)
    (∑ m : Fin d → Fin (N + 1), (jacobiOlsCoeffs α N X Y m - c m) ^ 2 ≤
      (hG.isHermitian.minEigenvalue)⁻¹ ^ 2 *
        ∑ m : Fin d → Fin (N + 1), ((designMatrix α N X)ᵀ *ᵥ ΔP) m ^ 2) ∧
    (0 < ∑ i : Fin n, (designMatrix α N X *ᵥ c) i ^ 2 →
      ∑ m : Fin d → Fin (N + 1), (jacobiOlsCoeffs α N X Y m - c m) ^ 2 ≤
        (ProbabilityTheory.gramMatrix (designMatrix α N X)).l2CondNumber *
          (∑ i : Fin n, (ΔP i) ^ 2) * (∑ m : Fin d → Fin (N + 1), (c m) ^ 2) /
          (∑ i : Fin n, (designMatrix α N X *ᵥ c) i ^ 2)) := by
  intro Y c ΔP; set F := designMatrix α N X; set G := ProbabilityTheory.gramMatrix F
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hy : (fun i : Fin n ↦ Real.sqrt (gammaConst d α / (n : ℝ)) * Y i) = F *ᵥ c + ΔP := by
    ext i; dsimp only [Pi.add_apply, Matrix.mulVec, dotProduct, F, Y, ΔP, c]
    rw [show (∑ m : Fin d → Fin (N + 1), designMatrix α N X i m * jacobiCoeff d α f
        (fun j ↦ (m j).val)) = Real.sqrt (gammaConst d α / (n : ℝ)) * jacobiProj d α N f (X i)
      by rw [jacobiProj_def, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by rw [designMatrix_apply]; ring]; ring
  have hdiff : ∀ m, jacobiOlsCoeffs α N X Y m - c m =
      ProbabilityTheory.multipleOlsEstimate F ΔP m := fun m ↦ by
    rw [jacobiOlsCoeffs_def, hy, ProbabilityTheory.multipleOlsEstimate_mulVec_add hdet]; simp
  set u := ProbabilityTheory.multipleOlsEstimate F ΔP
  have hns : ∀ v : (Fin d → Fin (N + 1)) → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d → Fin (N + 1)))‖ ^ 2 = ∑ m, (v m) ^ 2 :=
    fun v ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  constructor
  · simp_rw [hdiff]; have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (hG.norm_toEuclideanLin_inv_le (WithLp.toLp 2 (Fᵀ *ᵥ ΔP))) 2
    rwa [show G⁻¹.toEuclideanLin (WithLp.toLp 2 (Fᵀ *ᵥ ΔP)) = WithLp.toLp 2 u from rfl,
      hns, mul_pow, hns] at hsq
  · intro hFc_pos; simp_rw [hdiff]
    have hFu_le : ∑ i : Fin n, (F *ᵥ u) i ^ 2 ≤ ∑ i : Fin n, (ΔP i) ^ 2 := by
      linarith [ProbabilityTheory.sum_sq_eq_sum_sq_fitted_add_olsObjective hdet ΔP,
        ProbabilityTheory.olsObjective_nonneg F ΔP u]
    have hmin_pos : 0 < hG.isHermitian.minEigenvalue := hG.minEigenvalue_pos
    have hu_le : ∑ m, (u m) ^ 2 ≤ (hG.isHermitian.minEigenvalue)⁻¹ * ∑ i : Fin n, (ΔP i) ^ 2 := by
      rw [inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀' hmin_pos]
      have h1 := hG.isHermitian.minEigenvalue_mul_dotProduct_le u
      rw [ProbabilityTheory.dotProduct_gramMatrix_mulVec,
        show u ⬝ᵥ u = ∑ m, (u m) ^ 2 by simp [dotProduct, sq]] at h1; exact h1.trans hFu_le
    have h1_le : 1 ≤ hG.isHermitian.maxEigenvalue * (∑ m, (c m) ^ 2) /
        (∑ i : Fin n, (F *ᵥ c) i ^ 2) := (one_le_div hFc_pos).mpr (by
      have h2 := hG.isHermitian.dotProduct_le_maxEigenvalue_mul c
      rwa [ProbabilityTheory.dotProduct_gramMatrix_mulVec,
        show c ⬝ᵥ c = ∑ m, (c m) ^ 2 by simp [dotProduct, sq]] at h2)
    have hcond : G.l2CondNumber = hG.isHermitian.maxEigenvalue / hG.isHermitian.minEigenvalue := by
      rw [Matrix.l2CondNumber_def, hG.l2_opNorm_mul_l2_opNorm_inv]
    calc ∑ m, (u m) ^ 2 ≤ ((hG.isHermitian.minEigenvalue)⁻¹ * ∑ i : Fin n, (ΔP i) ^ 2) *
          (hG.isHermitian.maxEigenvalue * (∑ m, (c m) ^ 2) / (∑ i : Fin n, (F *ᵥ c) i ^ 2)) := by
          simpa using mul_le_mul hu_le h1_le zero_le_one (mul_nonneg (inv_nonneg.mpr hmin_pos.le)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = G.l2CondNumber * (∑ i : Fin n, (ΔP i) ^ 2) * (∑ m, (c m) ^ 2) /
            (∑ i : Fin n, (F *ᵥ c) i ^ 2) := by rw [hcond]; ring

/-! ### 3. Multivariate Christoffel Sum Bound and Gram Matrix Lower Tail -/

private lemma gammaConst_mul_sum_tensorJacobiBasis_sq_le {d : ℕ} {α : ℝ} (hα : -1 / 2 ≤ α)
    (N : ℕ) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    gammaConst d α *
        ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 ≤
      (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d := by
  have hα_gt : -1 < α := by linarith
  let v : (Fin d → Fin (N + 1)) → ℝ := fun m ↦ tensorJacobiBasis d α (fun j ↦ (m j).val) x
  have hvv : v ⬝ᵥ v = ∑ m, (v m) ^ 2 := by simp [dotProduct, sq]
  by_cases h0 : v ⬝ᵥ v = 0
  · rw [show ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 =
      v ⬝ᵥ v from hvv.symm, h0, mul_zero]
    exact pow_nonneg (mul_nonneg (christoffelConstant_pos α).le (by positivity)) d
  · have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (hvv ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm h0)
    have hpsd := rankOneGram_posSemidef hα_gt N 1 x
    have h1 := hpsd.isHermitian.dotProduct_le_maxEigenvalue_mul v
    rw [dotProduct_rankOneGram_mulVec, Nat.cast_one, div_one, ← hpsd.l2_opNorm_eq_maxEigenvalue,
      ← show ∑ m, (v m) ^ 2 = v ⬝ᵥ v from hvv.symm, show ∑ m : Fin d → Fin (N + 1),
      tensorJacobiBasis d α (fun j ↦ (m j).val) x * v m = ∑ m, (v m) ^ 2 by simp [v, sq]] at h1
    have hnorm := rankOneGram_opNorm_le hα N Nat.one_pos hx; rw [Nat.cast_one, div_one] at hnorm
    have hray := (hvv ▸ h1).trans (mul_le_mul_of_nonneg_right hnorm hpos.le)
    rw [show ∑ m : Fin d → Fin (N + 1), (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 =
      v ⬝ᵥ v from hvv.symm]
    exact le_of_mul_le_mul_right (by nlinarith [hray]) hpos

private lemma gramMatrix_lambdaMin_le_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) {X : Fin n → Ω → Fin d → ℝ}
    (hX_ind : iIndepFun X μ) (hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))).lambdaMin ≤ 1 - δ} ≤
      (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ ^ 2 /
        (2 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) := by
  have hα_gt : -1 < α := by linarith
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα_gt
  have : IsProbabilityMeasure μ := (hX_law ⟨0, hn⟩).isProbabilityMeasure
  let κ := Fin d → Fin (N + 1); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΦ_c : Continuous (rankOneGram α N n : (Fin d → ℝ) → Matrix κ κ ℝ) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [rankOneGram_apply]; fun_prop
  set B_pow := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d; set R := B_pow / (n : ℝ)
  have hB_pos : 0 < B_pow := pow_pos (mul_pos (christoffelConstant_pos α) (by positivity)) d
  have hΦ_mean : ∫ x, rankOneGram α N n x ∂betaProdMeasure d α = ((n : ℝ)⁻¹ : ℝ) • 1 := by
    have hint : Integrable (rankOneGram α N n) (betaProdMeasure d α) := (integrable_const R).mono'
      hΦ_c.aestronglyMeasurable ((ae_mem_unitCube_betaProdMeasure d hα_gt).mono
        fun _ ↦ rankOneGram_opNorm_le hα N hn)
    ext m₁ m₂; let ev : Matrix κ κ ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M m₁ m₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [show (∫ x, rankOneGram α N n x ∂betaProdMeasure d α) m₁ m₂ =
        ∫ x, ev (rankOneGram α N n x) ∂betaProdMeasure d α from (ev.integral_comp_comm hint).symm,
      show (fun x ↦ ev (rankOneGram α N n x)) = fun x ↦ (gammaConst d α / (n : ℝ)) *
        (tensorJacobiBasis d α (fun j ↦ (m₁ j).val) x * tensorJacobiBasis d α
          (fun j ↦ (m₂ j).val) x) by ext; change rankOneGram α N n _ m₁ m₂ = _; rw [
            rankOneGram_apply, mul_assoc], integral_const_mul,
      integral_betaProdMeasure_tensorJacobiBasis_mul hα_gt]
    by_cases hm : m₁ = m₂
    · subst hm; simp [div_eq_mul_inv, mul_right_comm _ _ (gammaConst d α)⁻¹,
        mul_inv_cancel₀ (gammaConst_pos d hα_gt).ne']
    · simp [hm, show (fun j : Fin d ↦ (m₁ j).val) ≠ fun j ↦ (m₂ j).val from
        fun h ↦ hm (funext fun j ↦ Fin.ext (congrFun h j))]
  have hcher := Matrix.matrix_chernoff_lambdaMin_le (μ_min := 1)
    (hX_ind.comp (fun _ ↦ rankOneGram α N n) (fun _ ↦ hΦ_c.measurable))
    (fun i ↦ hΦ_c.measurable.comp_aemeasurable (hX_law i).aemeasurable)
    (fun _ _ ↦ ae_of_all _ fun ω ↦ rankOneGram_posSemidef hα_gt N n (X _ ω)) (div_pos hB_pos hn_pos)
    (fun i _ ↦ (ae_mem_unitCube_of_hasLaw hα_gt (hX_law i)).mono fun _ ↦
      rankOneGram_opNorm_le hα N hn)
    (by simp_rw [fun i ↦ (hX_law i).integral_comp hΦ_c.aestronglyMeasurable, hΦ_mean]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, Matrix.lambdaMin_one]) hδ0 hδ1
  simp_rw [show ∀ ω, ∑ i : Fin n, (rankOneGram α N n ∘ X i) ω = ProbabilityTheory.gramMatrix
    (designMatrix α N (X · ω)) from fun ω ↦ (gramMatrix_designMatrix_eq_sum hα_gt N _).symm,
    mul_one] at hcher
  rw [show Fintype.card κ = (N + 1) ^ d by dsimp [κ]; simp] at hcher
  refine hcher.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hrate := Matrix.chernoffLowerRate_eq_bennettRate_neg δ ▸
    ProbabilityTheory.sq_div_two_le_bennettRate_neg hδ0 hδ1
  rw [show 1 / R = (n : ℝ) / B_pow by dsimp only [R]; field_simp]
  linarith [mul_le_mul_of_nonneg_left hrate (div_nonneg hn_pos.le hB_pos.le),
    show -((n : ℝ) / B_pow) * (δ ^ 2 / 2) = -(n : ℝ) * δ ^ 2 / (2 * B_pow) by ring]

/-! ### 4. Weighted `L²` Error Concentration — Theorem 2 -/

private lemma iIndepFun_pair_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → α} {ε : Fin n → Ω → β}
    (hX_ind : iIndepFun X μ) (hX_m : ∀ i, AEMeasurable (X i) μ) (hε_ind : iIndepFun ε μ)
    (hε_m : ∀ i, AEMeasurable (ε i) μ) (hXε : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ) :
    iIndepFun (fun i ω ↦ (X i ω, ε i ω)) μ := by
  have : IsProbabilityMeasure μ := hX_ind.isProbabilityMeasure
  have hp_m : ∀ i, AEMeasurable (fun ω ↦ (X i ω, ε i ω)) μ := fun i ↦ (hX_m i).prodMk (hε_m i)
  rw [iIndepFun_iff_map_fun_eq_pi_map hp_m]
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  have he_mp : MeasurePreserving e (Measure.pi fun i ↦ μ.map (fun ω ↦ (X i ω, ε i ω)))
      ((Measure.pi fun i ↦ μ.map (X i)).prod (Measure.pi fun i ↦ μ.map (ε i))) := by
    have hcomp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β (Fin n)
      (fun i ↦ μ.map (X i)) (fun i ↦ μ.map (ε i))
    rwa [show (fun i ↦ μ.map (fun ω ↦ (X i ω, ε i ω))) = fun i ↦ (μ.map (X i)).prod
      (μ.map (ε i)) from funext fun i ↦ (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hX_m i) (hε_m i)).mp (hXε.comp (measurable_pi_apply i) (measurable_pi_apply i))]
  refine MeasurableEquiv.map_measurableEquiv_injective e ?_
  rw [he_mp.map_eq, ← hX_ind.map_fun_eq_pi_map hX_m, ← hε_ind.map_fun_eq_pi_map hε_m,
    ← (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (.of_eval hX_m)
      (.of_eval hε_m)).mp hXε,
    AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (.of_eval hp_m)]; rfl

private lemma hoeffding_sum_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {W : Fin n → Ω → ℝ}
    (hW_ind : iIndepFun W μ) (hW_m : ∀ i, AEMeasurable (W i) μ) {a b : ℝ} (hab : a < b)
    (hW_bdd : ∀ i, ∀ᵐ ω ∂μ, W i ω ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ ∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ)} ≤
      Real.exp (-2 * δ ^ 2 / ((n : ℝ) * (b - a) ^ 2)) := by
  refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hW_ind.comp (fun i x ↦ x - ∫ ω', W i ω' ∂μ) fun _ ↦ measurable_id.sub_const _)
    (fun i _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hW_m i) (hW_bdd i)) hδ).trans_eq ?_
  congr 1; have hba : 0 < b - a := sub_pos.mpr hab
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
    Real.norm_eq_abs, abs_of_pos hba]; field_simp [(Nat.cast_pos.mpr hn).ne', hba.ne']

private lemma cube_indep_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {α : ℝ} (hα : -1 < α) {w w₀ u u₀ : (Fin d → ℝ) → ℝ}
    (hw₀_m : Measurable w₀) (hw₀_eq : ∀ x ∈ unitCube d, w₀ x = w x)
    (hw₀_bdd : ∃ C ≥ 0, ∀ x, |w₀ x| ≤ C)
    (hu₀_m : Measurable u₀) (hu₀_eq : ∀ x ∈ unitCube d, u₀ x = u x)
    (hu₀_bdd : ∃ C ≥ 0, ∀ x, |u₀ x| ≤ C)
    {X : Ω → Fin d → ℝ} (hX_law : HasLaw X (betaProdMeasure d α) μ)
    {v : Ω → ℝ} (hv_L2 : MemLp v 2 μ) (hXv : IndepFun X v μ) :
    let P : Ω → ℝ := fun ω ↦ w₀ (X ω) * (u₀ (X ω) + v ω)
    MemLp P 2 μ ∧
    ((∫ x in unitCube d, w x * u x * tensorWeight d α x = 0) → (∫ ω, v ω ∂μ = 0) →
      ∫ ω, P ω ∂μ = 0) ∧
    ((∫ x in unitCube d, w x ^ 2 * u x * tensorWeight d α x = 0 ∨ ∫ ω, v ω ∂μ = 0) →
      ∫ ω, (P ω) ^ 2 ∂μ =
        (gammaConst d α)⁻¹ * (∫ x in unitCube d, w x ^ 2 * u x ^ 2 * tensorWeight d α x) +
        ((gammaConst d α)⁻¹ * ∫ x in unitCube d, w x ^ 2 * tensorWeight d α x) *
          ∫ ω, (v ω) ^ 2 ∂μ) := by
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα
  obtain ⟨Cw, hCw0, hCw⟩ := hw₀_bdd; obtain ⟨Cu, hCu0, hCu⟩ := hu₀_bdd
  intro P; have hwX := hw₀_m.comp_aemeasurable hX_law.aemeasurable
  have huX := hu₀_m.comp_aemeasurable hX_law.aemeasurable
  have hv_m := hv_L2.aestronglyMeasurable.aemeasurable
  have hT1 : MemLp (fun ω ↦ w₀ (X ω) * u₀ (X ω)) 2 μ :=
    MemLp.of_bound (hwX.mul huX).aestronglyMeasurable (Cw * Cu) (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hCw _) (hCu _) (abs_nonneg _) hCw0)
  have hT2 : MemLp (fun ω ↦ w₀ (X ω) * v ω) 2 μ := (hv_L2.const_mul Cw).mono
    (hwX.mul hv_m).aestronglyMeasurable (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCw0]
      exact mul_le_mul_of_nonneg_right (hCw _) (abs_nonneg _))
  refine ⟨(hT1.add hT2).ae_eq (ae_of_all _ fun _ ↦ by dsimp only [P]; simp [mul_add]),
    fun hwu hv0 ↦ ?_, fun hcross ↦ ?_⟩
  · have ha := (hXv.comp hw₀_m measurable_id).integral_fun_mul_eq_mul_integral
      hwX.aestronglyMeasurable hv_L2.aestronglyMeasurable
    have hc := hX_law.integral_comp (hw₀_m.mul hu₀_m).aestronglyMeasurable
    dsimp only [Function.comp_def, Pi.mul_apply, id_eq] at ha hc
    have hXwu : ∫ ω, w₀ (X ω) * u₀ (X ω) ∂μ = 0 := by
      rw [hc, integral_betaProdMeasure_real_eq d hα,
        setIntegral_congr_fun (measurableSet_unitCube d)
        (g := fun x ↦ w x * u x * tensorWeight d α x) fun x hx ↦ by
          rw [hw₀_eq x hx, hu₀_eq x hx], hwu, mul_zero]
    rw [show P = fun ω ↦ w₀ (X ω) * u₀ (X ω) + w₀ (X ω) * v ω from funext fun _ ↦ mul_add _ _ _,
      integral_add (hT1.integrable one_le_two) (hT2.integrable one_le_two), hXwu, ha, hv0,
      mul_zero, add_zero]
  · have hI1 : Integrable (fun ω ↦ w₀ (X ω) ^ 2 * u₀ (X ω) ^ 2) μ :=
      Integrable.of_bound ((hwX.pow_const 2).mul (huX.pow_const 2)).aestronglyMeasurable
        (Cw ^ 2 * Cu ^ 2) (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCw _) 2)
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCu _) 2) (sq_nonneg _)
            (sq_nonneg Cw))
    have hI2 : Integrable (fun ω ↦ 2 * (w₀ (X ω) ^ 2 * u₀ (X ω) * v ω)) μ :=
      ((hv_L2.integrable one_le_two).bdd_mul ((hwX.pow_const 2).mul huX).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          change |w₀ (X ω) ^ 2 * u₀ (X ω)| ≤ Cw ^ 2 * Cu; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCw _) 2)
            (hCu _) (abs_nonneg _) (sq_nonneg Cw))).const_mul 2
    have hI3 : Integrable (fun ω ↦ w₀ (X ω) ^ 2 * v ω ^ 2) μ :=
      hv_L2.integrable_sq.bdd_mul (hwX.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        change |w₀ (X ω) ^ 2| ≤ Cw ^ 2; rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCw _) 2)
    have hp1 : ∫ ω, w₀ (X ω) ^ 2 * u₀ (X ω) * v ω ∂μ = 0 := by
      have ha := (hXv.comp (hw₀_m.pow_const 2 |>.mul hu₀_m)
        measurable_id).integral_fun_mul_eq_mul_integral
        ((hwX.pow_const 2).mul huX).aestronglyMeasurable hv_L2.aestronglyMeasurable
      dsimp only [Function.comp_def, Pi.mul_apply, id_eq] at ha
      rcases hcross with h0 | h0
      · have hc := hX_law.integral_comp ((hw₀_m.pow_const 2).mul hu₀_m).aestronglyMeasurable
        dsimp only [Function.comp_def, Pi.mul_apply] at hc
        rw [hc, integral_betaProdMeasure_real_eq d hα, setIntegral_congr_fun (measurableSet_unitCube
          d) (g := fun x ↦ w x ^ 2 * u x * tensorWeight d α x) fun x hx ↦ by
            rw [hw₀_eq x hx, hu₀_eq x hx], h0, mul_zero] at ha
        rw [ha, zero_mul]
      · rw [ha, h0, mul_zero]
    have hp2 : ∫ ω, w₀ (X ω) ^ 2 * v ω ^ 2 ∂μ = ((gammaConst d α)⁻¹ *
        ∫ x in unitCube d, w x ^ 2 * tensorWeight d α x) * ∫ ω, v ω ^ 2 ∂μ := by
      have ha := (hXv.comp (hw₀_m.pow_const 2) (measurable_id.pow_const 2))
        |>.integral_fun_mul_eq_mul_integral (hwX.pow_const 2).aestronglyMeasurable
          (hv_m.pow_const 2).aestronglyMeasurable
      have hc := hX_law.integral_comp (hw₀_m.pow_const 2).aestronglyMeasurable
      dsimp only [Function.comp_def, id_eq] at ha hc; rw [ha, hc, integral_betaProdMeasure_real_eq
        d hα]; congr 2; exact setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ by
          rw [hw₀_eq x hx]
    have ht1 : ∫ ω, w₀ (X ω) ^ 2 * u₀ (X ω) ^ 2 ∂μ = (gammaConst d α)⁻¹ *
        ∫ x in unitCube d, w x ^ 2 * u x ^ 2 * tensorWeight d α x := by
      have hc := hX_law.integral_comp
        ((hw₀_m.pow_const 2).mul (hu₀_m.pow_const 2)).aestronglyMeasurable
      dsimp only [Function.comp_def, Pi.mul_apply] at hc
      rw [hc, integral_betaProdMeasure_real_eq d hα]
      congr 1; exact setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ by
        rw [hw₀_eq x hx, hu₀_eq x hx]
    have hT12 : Integrable (fun ω ↦ w₀ (X ω) ^ 2 * u₀ (X ω) ^ 2 +
        2 * (w₀ (X ω) ^ 2 * u₀ (X ω) * v ω)) μ := hI1.add hI2
    have hP2 : (fun ω ↦ (P ω) ^ 2) = fun ω ↦ (w₀ (X ω) ^ 2 * u₀ (X ω) ^ 2 +
        2 * (w₀ (X ω) ^ 2 * u₀ (X ω) * v ω)) + w₀ (X ω) ^ 2 * v ω ^ 2 := by
      ext; dsimp only [P]; ring
    rw [hP2, integral_add hT12 hI3, integral_add hI1 hI2, integral_const_mul, hp1, mul_zero,
      add_zero, hp2, ht1]

/-- **Theorem 2 (, repaired, conditional on `G.PosDef`)**:
high-probability weighted `L²` error bound for `jacobiOlsEstimator`. -/
theorem jacobiOlsEstimator_weighted_error_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) {M_N M_err M_ε p_ε σ δ : ℝ}
    (hMN_pos : 0 < M_N) (hMε_pos : 0 < M_ε) (hpε1 : p_ε < 1) {f : (Fin d → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (unitCube d))) (hδ_pos : 0 < δ)
    (hδ_lt : δ < jacobiWeightedNormSq d α (jacobiProj d α N f))
    (hMN : ∀ᵐ x ∂volume.restrict (unitCube d), |jacobiProj d α N f x| ≤ M_N)
    (hMerr : ∀ᵐ x ∂volume.restrict (unitCube d), |f x - jacobiProj d α N f x| ≤ M_err)
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : iIndepFun X μ)
    (hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) {ε : Fin n → Ω → ℝ}
    (hε_ind : iIndepFun ε μ) (hXε_ind : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ)
    (hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 μ) (hε_var : ∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2)
    (hε_tail : ∀ i : Fin n, μ.real {ω | M_ε < |ε i ω|} ≤ p_ε) :
    let Y : Fin n → Ω → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    let G : Ω → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
      fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))
    (1 - p_ε) ^ n - Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) -
      Real.exp (- (n : ℝ) * δ ^ 2 / (8 * gammaConst d α ^ 2 * max (M_err ^ 4) (M_ε ^ 4))) ≤
    μ.real {ω | (G ω).PosDef →
      jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) + Real.sqrt ((G ω).l2CondNumber)
          * Real.sqrt (jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x) +
              gammaConst d α * σ ^ 2 + δ) /
            Real.sqrt (1 - δ / jacobiWeightedNormSq d α (jacobiProj d α N f))} := by
  intro Y G; have hα_gt : -1 < α := by linarith
  have hγ_pos := gammaConst_pos d hα_gt; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα_gt
  have : IsProbabilityMeasure μ := (hX_law ⟨0, hn⟩).isProbabilityMeasure
  have hMerr_nn : 0 ≤ M_err := by
    have hae_m : ∀ᵐ x ∂betaProdMeasure d α, |f x - jacobiProj d α N f x| ≤ M_err :=
      betaProdMeasure_abs_cont d hα_gt hMerr
    obtain ⟨x₀, hx₀⟩ := hae_m.exists
    exact (abs_nonneg _).trans hx₀
  have hε_m : ∀ i, AEMeasurable (ε i) μ := fun i ↦ (hε_memLp i).aestronglyMeasurable.aemeasurable
  set E_ε : Set Ω := ⋂ i : Fin n, (ε i) ⁻¹' Set.Icc (-M_ε) M_ε
  have hEε_prob : (1 - p_ε) ^ n ≤ μ.real E_ε := by
    let ε' := fun i ↦ (hε_m i).mk (ε i)
    have hae : E_ε =ᵐ[μ] ⋂ i : Fin n, (ε' i) ⁻¹' Set.Icc (-M_ε) M_ε :=
      (Filter.eventually_all.mpr fun i ↦ (hε_m i).ae_eq_mk).mono fun _ hω ↦ by
        simp only [E_ε, Set.mem_iInter, Set.mem_preimage, ε', ← hω]
    rw [Measure.real, measure_congr hae, show (⋂ i : Fin n, (ε' i) ⁻¹' Set.Icc (-M_ε) M_ε) =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (ε' i) ⁻¹' Set.Icc (-M_ε) M_ε by simp,
      (hε_ind.congr fun i ↦ (hε_m i).ae_eq_mk).measure_inter_preimage_eq_mul Finset.univ
        (fun _ _ ↦ measurableSet_Icc), ENNReal.toReal_prod,
      show (1 - p_ε) ^ n = ∏ _i : Fin n, (1 - p_ε) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ ?_
    change 1 - p_ε ≤ μ.real ((ε' i) ⁻¹' Set.Icc (-M_ε) M_ε)
    have hadd := probReal_add_probReal_compl (μ := μ)
      ((hε_m i).measurable_mk (measurableSet_Icc (a := -M_ε) (b := M_ε)))
    have hc : ((ε' i) ⁻¹' Set.Icc (-M_ε) M_ε)ᶜ =ᵐ[μ] {ω | M_ε < |ε i ω|} :=
      (hε_m i).ae_eq_mk.mono fun _ hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le,
          not_le, ε', ← hω]
    rw [measureReal_congr hc] at hadd; linarith [hε_tail i]
  let proj := jacobiProj d α N f; have hproj_c := continuous_jacobiProj α N f
  let f' := hf.mk f
  have hf'_m : Measurable f' := hf.stronglyMeasurable_mk.measurable
  let f₀ : (Fin d → ℝ) → ℝ := fun x ↦ if |f' x - proj x| ≤ M_err then f' x else proj x
  have hf₀_m : Measurable f₀ := Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp (hf'_m.sub hproj_c.measurable))
      measurable_const) hf'_m hproj_c.measurable
  have hf_ae_f₀ : f =ᵐ[volume.restrict (unitCube d)] f₀ := by
    filter_upwards [hf.ae_eq_mk, hMerr] with x hx1 hx2
    dsimp only [f₀, f']; rw [ite_eq_left (by rwa [← hx1]), ← hx1]
  have hf₀_err : ∀ x, |f₀ x - proj x| ≤ M_err := fun x ↦ by
    dsimp only [f₀]; split_ifs with h
    · exact h
    · rw [sub_self, abs_zero]; exact hMerr_nn
  have hcoeff_eq : ∀ m, jacobiCoeff d α f₀ m = jacobiCoeff d α f m := fun m ↦ by
    simp only [jacobiCoeff_def, jacobiWeightedInner_def]
    exact (integral_congr_ae (hf_ae_f₀.mono fun x hx ↦
      congrArg (fun t ↦ t * tensorJacobiBasis d α m x * tensorWeight d α x) hx)).symm
  have hproj_eq : jacobiProj d α N f₀ = proj := by
    ext x; simp only [proj, jacobiProj_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcoeff_eq]
  have hnormSq_eq : ∀ g : (Fin d → ℝ) → ℝ,
      jacobiWeightedNormSq d α (fun x ↦ f x - g x) =
        jacobiWeightedNormSq d α (fun x ↦ f₀ x - g x) := fun g ↦ by
    simp only [jacobiWeightedNormSq_def]
    exact integral_congr_ae (hf_ae_f₀.mono fun x hx ↦
      congrArg (fun t ↦ (t - g x) ^ 2 * tensorWeight d α x) hx)
  have hf₀_L2 : IntegrableOn (fun x ↦ f₀ x ^ 2 * tensorWeight d α x) (unitCube d) volume := by
    obtain ⟨Cp, hCp⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
      IsCompact (unitCube d)).exists_bound_of_continuousOn hproj_c.continuousOn
    refine integrableOn_sq_tensorWeight_of_bdd hα_gt hf₀_m.aestronglyMeasurable
      (M := M_err + max Cp 0) ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
    have hfp : |f₀ x| ≤ M_err + max Cp 0 := by
      have hp : |proj x| ≤ max Cp 0 := (Real.norm_eq_abs _ ▸ hCp x hx).trans (le_max_left _ _)
      have htri : |f₀ x| ≤ |f₀ x - proj x| + |proj x| := by
        simpa [sub_eq_add_neg] using abs_add_le (f₀ x - proj x) (proj x)
      linarith [hf₀_err x, hp]
    exact hfp
  let W : Fin n → Ω → ℝ := fun i ω ↦ -(gammaConst d α / (n : ℝ)) * (proj (X i ω)) ^ 2
  have hW_mean : ∀ i, ∫ ω, W i ω ∂μ = -(jacobiWeightedNormSq d α proj / (n : ℝ)) := fun i ↦ by
    change ∫ ω, ((fun x ↦ -(gammaConst d α / (n : ℝ)) * (proj x) ^ 2) ∘ X i) ω ∂μ = _
    rw [(hX_law i).integral_comp (by fun_prop), integral_const_mul,
      integral_betaProdMeasure_real_eq d hα_gt, ← jacobiWeightedNormSq_def]
    field_simp [hγ_pos.ne', hn_pos.ne']
  set B₁ : Set Ω := {ω | δ ≤ ∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ)}
  have hB₁_prob : μ.real B₁ ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) := by
    refine (hoeffding_sum_ge_le hn (hX_ind.comp (fun _ x ↦ -(gammaConst d α / (n : ℝ)) *
        (proj x) ^ 2) fun _ ↦ by fun_prop) (fun i ↦ (by fun_prop : Continuous fun x ↦
          -(gammaConst d α / (n : ℝ)) * (proj x) ^ 2).measurable.comp_aemeasurable
          (hX_law i).aemeasurable)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hγ_pos hn_pos)) (pow_pos hMN_pos 2))
      (fun i ↦ (ae_comp_of_hasLaw_of_ae_unitCube hα_gt (hX_law i) hMN).mono fun ω hω ↦ ⟨by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hω 2; rw [sq_abs] at hsq
        dsimp only [Function.comp_apply]; nlinarith [div_nonneg hγ_pos.le hn_pos.le], by
        dsimp only [Function.comp_apply]
        nlinarith [div_nonneg hγ_pos.le hn_pos.le, sq_nonneg (proj (X i ω))]⟩)
      hδ_pos.le).trans_eq (by congr 1; field_simp [hn_pos.ne', hγ_pos.ne', hMN_pos.ne']; ring)
  let θ := fun x ↦ f₀ x - proj x; let θ₀ := (unitCube d).indicator θ
  have hθ₀_m : Measurable θ₀ := (hf₀_m.sub hproj_c.measurable).indicator (measurableSet_unitCube d)
  let clampε : ℝ → ℝ := fun e ↦ if |e| ≤ M_ε then e else 0
  have hcl_m : Measurable clampε := Measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
  let gZ : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ (gammaConst d α / (n : ℝ)) * (θ₀ p.1 + clampε p.2) ^ 2
  have hgZ_m : Measurable gZ := measurable_const.mul
    (((hθ₀_m.comp measurable_fst).add (hcl_m.comp measurable_snd)).pow_const 2)
  let Z : Fin n → Ω → ℝ := fun i ω ↦ gZ (X i ω, ε i ω)
  set M_max := max M_err M_ε; have hMmax_pos : 0 < M_max := lt_max_of_lt_right hMε_pos
  have hθ₀_bdd : ∀ x, |θ₀ x| ≤ M_err := fun x ↦ by
    by_cases hx : x ∈ unitCube d
    · dsimp only [θ₀]; rw [Set.indicator_of_mem hx]; exact hf₀_err x
    · dsimp only [θ₀]; rw [Set.indicator_of_notMem hx, abs_zero]; exact hMerr_nn
  have hcl_bdd : ∀ e, |clampε e| ≤ M_ε := fun e ↦ by
    dsimp only [clampε]; split_ifs with he
    · exact he
    · rw [abs_zero]; exact hMε_pos.le
  have hZ_mean_le : ∑ i : Fin n, ∫ ω, Z i ω ∂μ ≤
      jacobiWeightedNormSq d α θ + gammaConst d α * σ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_pos.ne'])
    have hcε_L2 : MemLp (fun ω ↦ clampε (ε i ω)) 2 μ := (hε_memLp i).mono
      (hcl_m.comp_aemeasurable (hε_m i)).aestronglyMeasurable (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [clampε]
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _)
    have hm := (cube_indep_moments hα_gt (w := fun _ ↦ 1) (w₀ := fun _ ↦ 1) measurable_const
      (fun _ _ ↦ rfl) ⟨1, zero_le_one, fun _ ↦ by norm_num⟩ (u₀ := θ₀) hθ₀_m
      (fun _ hx ↦ Set.indicator_of_mem hx _) ⟨M_err, hMerr_nn, hθ₀_bdd⟩
      (hX_law i) hcε_L2 ((hXε_ind.comp (measurable_pi_apply i) (measurable_pi_apply i)).comp
        measurable_id hcl_m)).2.2 (Or.inl (by
          simpa only [one_pow, one_mul, θ, hproj_eq] using
            integral_sub_jacobiProj_tensorWeight hα_gt N hf₀_m.aestronglyMeasurable hf₀_L2))
    have hsq_cε : ∫ ω, (clampε (ε i ω)) ^ 2 ∂μ ≤ σ ^ 2 := by
      rw [← hε_var i]; refine integral_mono hcε_L2.integrable_sq (hε_memLp i).integrable_sq
        fun ω ↦ ?_; dsimp only [clampε]; split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    rw [show (fun ω ↦ Z i ω) = fun ω ↦ (gammaConst d α / (n : ℝ)) * ((1 : ℝ) *
        (θ₀ (X i ω) + clampε (ε i ω))) ^ 2 by
        ext; dsimp only [Z, gZ]; rw [one_mul], integral_const_mul,
      show (∫ ω, ((1 : ℝ) * (θ₀ (X i ω) + clampε (ε i ω))) ^ 2 ∂μ) = _ from hm,
      show (∫ x in unitCube d, (1 : ℝ) ^ 2 * θ x ^ 2 * tensorWeight d α x) =
        jacobiWeightedNormSq d α θ by simp [jacobiWeightedNormSq_def],
      show (∫ x in unitCube d, (1 : ℝ) ^ 2 * tensorWeight d α x) = gammaConst d α by
        simp [integral_unitCube_tensorWeight d hα_gt], inv_mul_cancel₀ hγ_pos.ne', one_mul]
    calc (gammaConst d α / (n : ℝ)) * ((gammaConst d α)⁻¹ * jacobiWeightedNormSq d α θ +
          ∫ ω, (clampε (ε i ω)) ^ 2 ∂μ) ≤ (gammaConst d α / (n : ℝ)) *
          ((gammaConst d α)⁻¹ * jacobiWeightedNormSq d α θ + σ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsq_cε _) (div_nonneg hγ_pos.le hn_pos.le)
      _ = (jacobiWeightedNormSq d α θ + gammaConst d α * σ ^ 2) / (n : ℝ) := by
        field_simp [hγ_pos.ne', hn_pos.ne']
  set B₂ : Set Ω := {ω | δ ≤ ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂μ)}
  have hB₂_prob : μ.real B₂ ≤
      Real.exp (- (n : ℝ) * δ ^ 2 / (8 * gammaConst d α ^ 2 * max (M_err ^ 4) (M_ε ^ 4))) := by
    have hpair := iIndepFun_pair_of_indepFun hX_ind (fun i ↦ (hX_law i).aemeasurable)
      hε_ind hε_m hXε_ind
    refine (hoeffding_sum_ge_le hn (hpair.comp (fun _ ↦ gZ) fun _ ↦ hgZ_m)
      (fun i ↦ hgZ_m.comp_aemeasurable ((hX_law i).aemeasurable.prodMk (hε_m i)))
      (mul_pos (div_pos hγ_pos hn_pos) (by positivity) :
        0 < (gammaConst d α / (n : ℝ)) * (4 * M_max ^ 2))
      (fun i ↦ ae_of_all _ fun ω ↦ ⟨mul_nonneg (div_nonneg hγ_pos.le hn_pos.le) (sq_nonneg _), by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hγ_pos.le hn_pos.le)
        have hs : |θ₀ (X i ω) + clampε (ε i ω)| ≤ 2 * M_max := (abs_add_le _ _).trans (by
          linarith [(hθ₀_bdd (X i ω)).trans (le_max_left M_err M_ε),
            (hcl_bdd (ε i ω)).trans (le_max_right M_err M_ε)])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2; rw [sq_abs] at hsq; linarith⟩)
      hδ_pos.le).trans_eq ?_
    have hmax4 : M_max ^ 4 = max (M_err ^ 4) (M_ε ^ 4) := by
      dsimp only [M_max]; rcases le_total M_err M_ε with h | h
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hMerr_nn h 4)]
      · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hMε_pos.le h 4)]
    congr 1; rw [sub_zero]
    have hpow : (4 * M_max ^ 2) ^ 2 = 16 * max (M_err ^ 4) (M_ε ^ 4) := by rw [← hmax4]; ring
    change -2 * δ ^ 2 / ((n : ℝ) * ((gammaConst d α / (n : ℝ)) * (4 * M_max ^ 2)) ^ 2) = _
    field_simp [hn_pos.ne', hγ_pos.ne', hMmax_pos.ne']; nlinarith [hpow]
  set N_out : Set Ω :=
    {ω | ¬ ((∀ i : Fin n, X i ω ∈ unitCube d) ∧ (∀ i : Fin n, f (X i ω) = f₀ (X i ω)))}
  have hN_null : μ.real N_out = 0 := by
    have hae_both : ∀ᵐ ω ∂μ,
        (∀ i : Fin n, X i ω ∈ unitCube d) ∧ (∀ i : Fin n, f (X i ω) = f₀ (X i ω)) :=
      (Filter.eventually_all.mpr fun i ↦ ae_mem_unitCube_of_hasLaw hα_gt (hX_law i)).and
        (Filter.eventually_all.mpr fun i ↦
          ae_comp_of_hasLaw_of_ae_unitCube hα_gt (hX_law i) hf_ae_f₀)
    rw [Measure.real, ae_iff.mp hae_both, ENNReal.toReal_zero]
  set E_good : Set Ω := {ω | (G ω).PosDef →
    jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
      jacobiWeightedNorm d α (fun x ↦ f x - proj x) + Real.sqrt ((G ω).l2CondNumber) *
        Real.sqrt (jacobiWeightedNormSq d α (fun x ↦ f x - proj x) + gammaConst d α * σ ^ 2 + δ) /
        Real.sqrt (1 - δ / jacobiWeightedNormSq d α proj)}
  have hsub : E_ε ⊆ ((E_good ∪ B₁) ∪ B₂) ∪ N_out := fun ω hω ↦ by
    by_cases hout : ω ∈ N_out; · exact Or.inr hout
    left; by_cases hB₂ : ω ∈ B₂; · exact Or.inr hB₂
    left; by_cases hB₁ : ω ∈ B₁; · exact Or.inr hB₁
    left; intro hG_pd; obtain ⟨hcube, hf_eq⟩ := not_not.mp hout
    have hFc_ge : jacobiWeightedNormSq d α proj - δ ≤ ∑ i : Fin n, (designMatrix α N (X · ω) *ᵥ
        (fun m ↦ jacobiCoeff d α f₀ (fun j ↦ (m j).val))) i ^ 2 := by
      have hnot1 : ∑ i : Fin n, (W i ω - ∫ ω', W i ω' ∂μ) < δ := not_le.mp hB₁
      rw [Finset.sum_sub_distrib] at hnot1; simp_rw [hW_mean] at hnot1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
        mul_div_cancel₀ _ hn_pos.ne', sub_neg_eq_add] at hnot1
      rw [show ∑ i : Fin n, (designMatrix α N (X · ω) *ᵥ (fun m ↦ jacobiCoeff d α f₀
          (fun j ↦ (m j).val))) i ^ 2 = ∑ i : Fin n, -W i ω from Finset.sum_congr rfl fun i _ ↦ by
        have hm : (designMatrix α N (X · ω) *ᵥ (fun m ↦ jacobiCoeff d α f₀ (fun j ↦ (m j).val)))
            i = Real.sqrt (gammaConst d α / (n : ℝ)) * proj (X i ω) := by
          simp only [Matrix.mulVec, dotProduct, designMatrix_apply, hcoeff_eq, proj, jacobiProj_def,
            Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm, mul_pow, Real.sq_sqrt (div_nonneg hγ_pos.le hn_pos.le)]; dsimp only [W]; ring,
        Finset.sum_neg_distrib]; linarith
    have hΔP_le : ∑ i : Fin n, (Real.sqrt (gammaConst d α / (n : ℝ)) *
        ((f₀ (X i ω) - proj (X i ω)) + ε i ω)) ^ 2 ≤
        jacobiWeightedNormSq d α θ + gammaConst d α * σ ^ 2 + δ := by
      have hnot2 : ∑ i : Fin n, (Z i ω - ∫ ω', Z i ω' ∂μ) < δ := not_le.mp hB₂
      rw [Finset.sum_sub_distrib] at hnot2
      rw [show ∑ i : Fin n, (Real.sqrt (gammaConst d α / (n : ℝ)) * ((f₀ (X i ω) - proj (X i ω)) +
          ε i ω)) ^ 2 = ∑ i : Fin n, Z i ω from Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [Z, gZ, θ₀, θ, clampε]
        rw [Set.indicator_of_mem (hcube i), ite_eq_left_iff.mpr fun h ↦ absurd
          (abs_le.mpr (Set.mem_iInter.mp hω i)) h, mul_pow, Real.sq_sqrt
          (div_nonneg hγ_pos.le hn_pos.le)]]; linarith
    have hols := (ols_coeff_diff_norm_sq_le α N f₀ (X · ω) (ε · ω) hG_pd).2 (by linarith)
    rw [hproj_eq] at hols
    rw [← jacobiWeightedNormSq_jacobiProj hα_gt N f₀, hproj_eq] at hols
    have hP_pos := hδ_pos.trans hδ_lt; have hP_sub := sub_pos.mpr hδ_lt
    have h1_sub : 0 < 1 - δ / jacobiWeightedNormSq d α proj := by
      rw [sub_pos, div_lt_one hP_pos]; exact hδ_lt
    have hnum_nn : 0 ≤ jacobiWeightedNormSq d α θ + gammaConst d α * σ ^ 2 + δ :=
      add_nonneg (add_nonneg (jacobiWeightedNormSq_nonneg θ) (mul_nonneg hγ_pos.le
        (sq_nonneg σ))) hδ_pos.le
    have hY_eq : (Y · ω) = fun i ↦ f₀ (X i ω) + ε i ω := funext fun i ↦ by
      dsimp only [Y]; rw [hf_eq i]
    have hcoeff_le : ∑ m : Fin d → Fin (N + 1),
          (jacobiOlsCoeffs α N (X · ω) (Y · ω) m - jacobiCoeff d α f₀ (fun j ↦ (m j).val)) ^ 2 ≤
        (G ω).l2CondNumber * (jacobiWeightedNormSq d α θ + gammaConst d α * σ ^ 2 + δ) /
          (1 - δ / jacobiWeightedNormSq d α proj) := by
      rw [hY_eq]
      exact hols.trans ((div_le_div₀ (mul_nonneg (mul_nonneg (G ω).l2CondNumber_nonneg hnum_nn)
          hP_pos.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔP_le (G ω).l2CondNumber_nonneg)
          hP_pos.le) hP_sub hFc_ge).trans_eq (by
          dsimp only [proj]; field_simp [hP_pos.ne', hP_sub.ne', h1_sub.ne']))
    rw [jacobiWeightedNorm_def, jacobiWeightedNorm_def, hnormSq_eq, hnormSq_eq,
      jacobiWeightedNormSq_sub_estimator hα_gt N hf₀_m.aestronglyMeasurable hf₀_L2, hproj_eq]
    have hsq_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
      fun a b ha hb ↦ by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
        refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    refine (hsq_add _ _ (jacobiWeightedNormSq_nonneg θ) (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)).trans ((add_le_add_right (Real.sqrt_le_sqrt hcoeff_le) _).trans_eq ?_)
    rw [Real.sqrt_div (mul_nonneg (G ω).l2CondNumber_nonneg hnum_nn),
      Real.sqrt_mul (G ω).l2CondNumber_nonneg]
  linarith [measureReal_mono (μ := μ) hsub, measureReal_union_le (μ := μ) ((E_good ∪ B₁) ∪ B₂)
    N_out, measureReal_union_le (μ := μ) (E_good ∪ B₁) B₂, measureReal_union_le (μ := μ) E_good B₁]

/-- Unconditional form of Theorem 2 intersecting with `(G ω).PosDef` by
subtracting the Theorem 1 Matrix Chernoff tail for parameter `δ_G ∈ (0, 1)`. -/
theorem jacobiOlsEstimator_weighted_error_prob_posDef {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d n : ℕ} (hn : 0 < n) {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ)
    {M_N M_err M_ε p_ε σ δ δ_G : ℝ}
    (hMN_pos : 0 < M_N) (hMε_pos : 0 < M_ε) (hpε1 : p_ε < 1) (hδG0 : 0 < δ_G) (hδG1 : δ_G < 1)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hδ_pos : 0 < δ) (hδ_lt : δ < jacobiWeightedNormSq d α (jacobiProj d α N f))
    (hMN : ∀ᵐ x ∂volume.restrict (unitCube d), |jacobiProj d α N f x| ≤ M_N)
    (hMerr : ∀ᵐ x ∂volume.restrict (unitCube d), |f x - jacobiProj d α N f x| ≤ M_err)
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : iIndepFun X μ)
    (hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) {ε : Fin n → Ω → ℝ}
    (hε_ind : iIndepFun ε μ) (hXε_ind : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ)
    (hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 μ) (hε_var : ∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2)
    (hε_tail : ∀ i : Fin n, μ.real {ω | M_ε < |ε i ω|} ≤ p_ε) :
    let Y : Fin n → Ω → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    let G : Ω → Matrix (Fin d → Fin (N + 1)) (Fin d → Fin (N + 1)) ℝ :=
      fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))
    (1 - p_ε) ^ n - Real.exp (-2 * (n : ℝ) * δ ^ 2 / (gammaConst d α ^ 2 * M_N ^ 4)) -
      Real.exp (- (n : ℝ) * δ ^ 2 / (8 * gammaConst d α ^ 2 * max (M_err ^ 4) (M_ε ^ 4))) -
      2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ_G ^ 2 /
        (3 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) ≤
    μ.real {ω | (G ω).PosDef ∧
      jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω) (Y · ω) x) ≤
        jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) + Real.sqrt ((G ω).l2CondNumber)
          * Real.sqrt (jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x) +
              gammaConst d α * σ ^ 2 + δ) /
            Real.sqrt (1 - δ / jacobiWeightedNormSq d α (jacobiProj d α N f))} := by
  intro Y G; have : IsProbabilityMeasure (betaProdMeasure d α) :=
    isProbabilityMeasure_betaProdMeasure d (by linarith)
  have : IsProbabilityMeasure μ := (hX_law ⟨0, hn⟩).isProbabilityMeasure
  have hcond := jacobiOlsEstimator_weighted_error_prob hn hα N hMN_pos hMε_pos hpε1 hf hδ_pos hδ_lt
    hMN hMerr hX_ind hX_law hε_ind hXε_ind hε_memLp hε_var hε_tail
  have hcher := gramMatrix_lambdaMin_le_prob_le hn hα N hX_ind hX_law hδG0.le hδG1
  have hsub_pd : {ω | ¬ (G ω).PosDef} ⊆ {ω | (G ω).lambdaMin ≤ 1 - δ_G} := fun ω hω ↦ by
    by_contra hgt; rw [Set.mem_ofPred_eq, not_le] at hgt; apply hω
    have hsym := ProbabilityTheory.gramMatrix_isSymm (designMatrix α N (X · ω))
    have hpsd := Matrix.le_iff.mp ((hsym.le_lambdaMin_iff_smul_one_le (1 - δ_G)).mp hgt.le)
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun v hv ↦ ?_⟩
    rw [star_trivial]; have hq := hpsd.re_dotProduct_nonneg v
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < v ⬝ᵥ v := (sq_pos_of_ne_zero hm).trans_le (by
      simpa [dotProduct, sq] using Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (mem_univ m))
    nlinarith [sub_pos.mpr hδG1]
  set B_pow := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d
  have hB_pos : 0 < B_pow := pow_pos (mul_pos (christoffelConstant_pos α) (by positivity)) d
  have hexp_le : Real.exp (- (n : ℝ) * δ_G ^ 2 / (2 * B_pow)) ≤
      Real.exp (- (n : ℝ) * δ_G ^ 2 / (3 * B_pow)) := Real.exp_le_exp.mpr (by
    have hdiv : ((n : ℝ) * δ_G ^ 2) / (3 * B_pow) ≤ ((n : ℝ) * δ_G ^ 2) / (2 * B_pow) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos zero_lt_two hB_pos) (by linarith)
    linarith [show -(n : ℝ) * δ_G ^ 2 / (2 * B_pow) = -((n : ℝ) * δ_G ^ 2 / (2 * B_pow)) by ring,
      show -(n : ℝ) * δ_G ^ 2 / (3 * B_pow) = -((n : ℝ) * δ_G ^ 2 / (3 * B_pow)) by ring])
  have hnot_pd : μ.real {ω | ¬ (G ω).PosDef} ≤
      2 * (((N + 1) ^ d : ℕ) : ℝ) * Real.exp (- (n : ℝ) * δ_G ^ 2 / (3 * B_pow)) := by
    have h1 := (measureReal_mono (μ := μ) hsub_pd).trans hcher
    have h2 := mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg ((N + 1) ^ d))
    nlinarith [Real.exp_pos (- (n : ℝ) * δ_G ^ 2 / (3 * B_pow)),
      Nat.cast_nonneg (α := ℝ) ((N + 1) ^ d)]
  classical
  have hcov : {ω | (G ω).PosDef → jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N
      (X · ω) (Y · ω) x) ≤ jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) +
        Real.sqrt ((G ω).l2CondNumber) * Real.sqrt (jacobiWeightedNormSq d α
          (fun x ↦ f x - jacobiProj d α N f x) + gammaConst d α * σ ^ 2 + δ) /
        Real.sqrt (1 - δ / jacobiWeightedNormSq d α (jacobiProj d α N f))} ⊆
      {ω | (G ω).PosDef ∧ jacobiWeightedNorm d α (fun x ↦ f x - jacobiOlsEstimator α N (X · ω)
        (Y · ω) x) ≤ jacobiWeightedNorm d α (fun x ↦ f x - jacobiProj d α N f x) + Real.sqrt
          ((G ω).l2CondNumber) * Real.sqrt (jacobiWeightedNormSq d α
            (fun x ↦ f x - jacobiProj d α N f x) + gammaConst d α * σ ^ 2 + δ) /
          Real.sqrt (1 - δ / jacobiWeightedNormSq d α (jacobiProj d α N f))} ∪
      {ω | ¬ (G ω).PosDef} := fun ω hω ↦ if h : (G ω).PosDef then Or.inl ⟨h, hω h⟩ else Or.inr h
  linarith [(measureReal_mono (μ := μ) hcov).trans (measureReal_union_le (μ := μ) _ _)]

/-! ### 5. Truncated Estimator `L²`-Risk — Theorem 3 -/

/-- Clamping identity `truncJacobiEstimator ... = max (-M_f) (min M_f (jacobiOlsEstimator ...))`. -/
lemma truncJacobiEstimator_eq_clamp {d n : ℕ} (α : ℝ) (N : ℕ) {M_f : ℝ} (hM : 0 ≤ M_f)
    (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (x : Fin d → ℝ) :
    truncJacobiEstimator α N M_f X Y x = max (-M_f) (min M_f (jacobiOlsEstimator α N X Y x)) := by
  set u := jacobiOlsEstimator α N X Y x; rw [truncJacobiEstimator_def]
  change Real.sign u * min M_f |u| = max (-M_f) (min M_f u)
  rcases lt_trichotomy u 0 with hneg | h0 | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; by_cases hle : M_f ≤ -u
    · rw [min_eq_left hle, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [h0]; simp [hM]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]; by_cases hle : M_f ≤ u
    · rw [min_eq_left hle, max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma measurable_designMatrix {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (α : ℝ) (N : ℕ)
    {X : Fin n → Ω → Fin d → ℝ} (hX_m : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ designMatrix α N (X · ω)) := Measurable.of_eval fun i ↦
  Measurable.of_eval fun m ↦ by
    simp only [designMatrix_apply]
    exact measurable_const.mul ((continuous_tensorJacobiBasis d α _).measurable.comp (hX_m i))

private lemma measurable_gramMatrix_of_designMatrix {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (α : ℝ) (N : ℕ) {X : Fin n → Ω → Fin d → ℝ} (hX_m : ∀ i, Measurable (X i)) :
    Measurable (fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X · ω))) :=
  have hF := measurable_designMatrix α N hX_m
  Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ by
    simp only [ProbabilityTheory.gramMatrix_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply m₁).comp ((measurable_pi_apply i).comp hF)).mul
        ((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF))

private lemma truncJacobi_risk_le_and_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} {α : ℝ} (hα : -1 < α) (N : ℕ) {M_f : ℝ} (hMf : 0 ≤ M_f)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f)
    {X : Fin n → Ω → Fin d → ℝ} (hX_m : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY_m : ∀ i, Measurable (Y i)) :
    (∀ ω, jacobiWeightedNormSq d α (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω) (Y · ω) x)
        ≤ 4 * M_f ^ 2 * gammaConst d α) ∧
      Integrable (fun ω ↦ jacobiWeightedNormSq d α
        (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω) (Y · ω) x)) μ := by
  let κ := Fin d → Fin (N + 1); let ν := volume.restrict (unitCube d)
  let F_int : (κ → ℝ) → (Fin d → ℝ) → ℝ := fun c x ↦
    (f x - max (-M_f) (min M_f (∑ m : κ, c m * tensorJacobiBasis d α (fun j ↦ (m j).val) x))) ^ 2 *
      tensorWeight d α x
  have hint_w : Integrable (fun x ↦ 4 * M_f ^ 2 * tensorWeight d α x) ν :=
    integrableOn_mul_tensorWeight_of_continuousOn hα (continuousOn_const (c := 4 * M_f ^ 2))
  have hdiff_bdd : ∀ (c : κ → ℝ) (x : Fin d → ℝ),
      |f x - max (-M_f) (min M_f (∑ m : κ, c m * tensorJacobiBasis d α (fun j ↦ (m j).val) x))| ≤
        2 * M_f := fun c x ↦ by
    have hu : |max (-M_f) (min M_f (∑ m : κ, c m * tensorJacobiBasis d α (fun j ↦ (m j).val) x))|
        ≤ M_f := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact (abs_sub_le (f x) 0 _).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith [hf_bdd x])
  have hF_dom : ∀ c, ∀ᵐ x ∂ν, ‖F_int c x‖ ≤ 4 * M_f ^ 2 * tensorWeight d α x := fun c ↦
    (ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ by
      dsimp only [F_int]; rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx))]
      refine mul_le_mul_of_nonneg_right ?_ (tensorWeight_nonneg hx)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd c x) 2; rw [sq_abs] at hsq; linarith
  have hF_meas : ∀ c : κ → ℝ, AEStronglyMeasurable (F_int c) ν := fun c ↦ by
    have hpoly : Measurable fun x : Fin d → ℝ ↦ max (-M_f) (min M_f (∑ m : κ, c m *
        tensorJacobiBasis d α (fun j ↦ (m j).val) x)) :=
      (by fun_prop : Continuous fun x ↦ max (-M_f) (min M_f (∑ m : κ, c m *
        tensorJacobiBasis d α (fun j ↦ (m j).val) x))).measurable
    exact (((hf.sub hpoly).pow_const 2).mul (measurable_tensorWeight d α)).aestronglyMeasurable
  have hbd : ∀ ω, jacobiWeightedNormSq d α (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω)
      (Y · ω) x) ≤ 4 * M_f ^ 2 * gammaConst d α := fun ω ↦ by
    rw [jacobiWeightedNormSq_def, ← integral_unitCube_tensorWeight d hα, ← integral_const_mul]
    simp_rw [truncJacobiEstimator_eq_clamp α N hMf, jacobiOlsEstimator_def]
    refine integral_mono_ae ?_ hint_w
      ((hF_dom _).mono fun _ hx ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hx))
    exact integrableOn_sq_tensorWeight_of_bdd hα ((hf.sub (by fun_prop : Continuous fun x ↦
      max (-M_f) (min M_f (∑ m : κ, jacobiOlsCoeffs α N (X · ω) (Y · ω) m *
        tensorJacobiBasis d α (fun j ↦ (m j).val) x))).measurable).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ hdiff_bdd _ x)
  have hL_c : Continuous (fun c : κ → ℝ ↦ ∫ x, F_int c x ∂ν) :=
    MeasureTheory.continuous_of_dominated hF_meas hF_dom hint_w
      (ae_of_all _ fun _ ↦ by dsimp only [F_int]; fun_prop)
  have hF_m := measurable_designMatrix α N hX_m
  have hG_m := measurable_gramMatrix_of_designMatrix α N hX_m
  have hGinv_m : Measurable (fun ω ↦ (ProbabilityTheory.gramMatrix (designMatrix α N (X · ω)))⁻¹) :=
    by classical
       refine Measurable.of_eval fun m₁ ↦ Measurable.of_eval fun m₂ ↦ ?_
       simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
       exact ((Continuous.matrix_det continuous_id).measurable.inv.comp hG_m).mul
         (((continuous_apply m₂).comp ((continuous_apply m₁).comp
           (Continuous.matrix_adjugate continuous_id))).measurable.comp hG_m)
  have hc_m : Measurable (fun ω ↦ jacobiOlsCoeffs α N (X · ω) (Y · ω)) := by
    classical
    refine Measurable.of_eval fun m₁ ↦ ?_
    simp only [jacobiOlsCoeffs_def, ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun m₂ _ ↦ (((measurable_pi_apply m₂).comp
      ((measurable_pi_apply m₁).comp hGinv_m)).mul (Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_pi_apply m₂).comp ((measurable_pi_apply i).comp hF_m)).mul
          ((hY_m i).const_mul _))))
  refine ⟨hbd, ?_⟩
  rw [show (fun ω ↦ jacobiWeightedNormSq d α (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω)
      (Y · ω) x)) = fun ω ↦ ∫ x, F_int (jacobiOlsCoeffs α N (X · ω) (Y · ω)) x ∂ν by
    ext ω; simp only [jacobiWeightedNormSq_def, F_int, ν]; congr 1; ext
    rw [truncJacobiEstimator_eq_clamp α N hMf, jacobiOlsEstimator_def]]
  refine Integrable.of_mem_Icc 0 (4 * M_f ^ 2 * gammaConst d α) (hL_c.measurable.comp
    hc_m).aemeasurable (ae_of_all _ fun ω ↦ ⟨?_, ?_⟩)
  · rw [← show jacobiWeightedNormSq d α (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω)
        (Y · ω) x) = ∫ x, F_int (jacobiOlsCoeffs α N (X · ω) (Y · ω)) x ∂ν by
      simp only [jacobiWeightedNormSq_def, F_int, ν]; congr 1; ext
      rw [truncJacobiEstimator_eq_clamp α N hMf, jacobiOlsEstimator_def]]
    exact jacobiWeightedNormSq_nonneg _
  · have := hbd ω; simp only [jacobiWeightedNormSq_def, truncJacobiEstimator_eq_clamp α N hMf,
      jacobiOlsEstimator_def] at this; exact this

/-- **Theorem 3 (, repaired)**: expected weighted `L²`-risk bound for
`truncJacobiEstimator`. -/
theorem truncJacobiEstimator_l2_risk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d n : ℕ}
    (hn : 0 < n) {α : ℝ} (hα : -1 / 2 ≤ α) (N : ℕ) {δ M_f σ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {f : (Fin d → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (unitCube d)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (unitCube d), |f x| ≤ M_f)
    {X : Fin n → Ω → Fin d → ℝ} (hX_ind : iIndepFun X μ)
    (hX_law : ∀ i : Fin n, HasLaw (X i) (betaProdMeasure d α) μ) {ε : Fin n → Ω → ℝ}
    (hε_ind : iIndepFun ε μ) (hXε_ind : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) μ)
    (hε_memLp : ∀ i : Fin n, MemLp (ε i) 2 μ) (hε_mean : ∀ i : Fin n, ∫ ω, ε i ω ∂μ = 0)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε i ω) ^ 2 ∂μ = σ ^ 2) :
    let Y : Fin n → Ω → ℝ := fun i ω ↦ f (X i ω) + ε i ω
    ∫ ω, jacobiWeightedNormSq d α
        (fun x ↦ f x - truncJacobiEstimator α N M_f (X · ω) (Y · ω) x) ∂μ ≤
      (((N + 1) ^ d : ℕ) : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
        (gammaConst d α * σ ^ 2 +
          (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ d *
            jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x)) +
      jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x) +
      4 * M_f ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) * gammaConst d α *
        Real.exp (- (n : ℝ) * δ ^ 2 /
          (2 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) := by
  intro Y; have hα_gt : -1 < α := by linarith
  have hγ_pos := gammaConst_pos d hα_gt; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have : IsProbabilityMeasure (betaProdMeasure d α) := isProbabilityMeasure_betaProdMeasure d hα_gt
  have : IsProbabilityMeasure μ := (hX_law ⟨0, hn⟩).isProbabilityMeasure
  have hMf : 0 ≤ M_f := by
    have hae_f : ∀ᵐ x ∂betaProdMeasure d α, |f x| ≤ M_f := betaProdMeasure_abs_cont d hα_gt hf_bdd
    obtain ⟨x₀, hx₀⟩ := hae_f.exists
    exact (abs_nonneg _).trans hx₀
  have hε_m : ∀ i, AEMeasurable (ε i) μ := fun i ↦ (hε_memLp i).aestronglyMeasurable.aemeasurable
  let X' := fun i ↦ (hX_law i).aemeasurable.mk (X i); let ε' := fun i ↦ (hε_m i).mk (ε i)
  let f' := hf.mk f
  have hf'_m : Measurable f' := hf.stronglyMeasurable_mk.measurable
  let f₀ : (Fin d → ℝ) → ℝ := fun x ↦ if |f' x| ≤ M_f then f' x else 0
  have hf₀_m : Measurable f₀ :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf'_m) measurable_const)
      hf'_m measurable_const
  have hf₀_bdd : ∀ x, |f₀ x| ≤ M_f := fun x ↦ by
    dsimp only [f₀]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact hMf
  have hf_ae_f₀ : f =ᵐ[volume.restrict (unitCube d)] f₀ := by
    filter_upwards [hf.ae_eq_mk, hf_bdd] with x hx1 hx2
    dsimp only [f₀, f']; rw [ite_eq_left (by rwa [← hx1]), ← hx1]
  have hcoeff_eq : ∀ m, jacobiCoeff d α f₀ m = jacobiCoeff d α f m := fun m ↦ by
    simp only [jacobiCoeff_def, jacobiWeightedInner_def]
    exact (integral_congr_ae (hf_ae_f₀.mono fun x hx ↦
      congrArg (fun t ↦ t * tensorJacobiBasis d α m x * tensorWeight d α x) hx)).symm
  have hproj_eq : jacobiProj d α N f₀ = jacobiProj d α N f := by
    ext x; simp only [jacobiProj_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hcoeff_eq]
  have hnormSq_eq : ∀ g : (Fin d → ℝ) → ℝ,
      jacobiWeightedNormSq d α (fun x ↦ f x - g x) =
        jacobiWeightedNormSq d α (fun x ↦ f₀ x - g x) := fun g ↦ by
    simp only [jacobiWeightedNormSq_def]
    exact integral_congr_ae (hf_ae_f₀.mono fun y hy ↦
      congrArg (fun t ↦ (t - g y) ^ 2 * tensorWeight d α y) hy)
  have hf₀_L2 : IntegrableOn (fun x ↦ f₀ x ^ 2 * tensorWeight d α x) (unitCube d) volume :=
    integrableOn_sq_tensorWeight_of_bdd hα_gt hf₀_m.aestronglyMeasurable (ae_of_all _ hf₀_bdd)
  let Y' : Fin n → Ω → ℝ := fun i ω ↦ f₀ (X' i ω) + ε' i ω
  have hX'_m : ∀ i, Measurable (X' i) := fun i ↦ (hX_law i).aemeasurable.measurable_mk
  have hε'_m : ∀ i, Measurable (ε' i) := fun i ↦ (hε_m i).measurable_mk
  have hae_XY : ∀ᵐ ω ∂μ, (∀ i, X i ω = X' i ω) ∧ (∀ i, ε i ω = ε' i ω) ∧
      (∀ i, X' i ω ∈ unitCube d) ∧ (∀ i, f (X i ω) = f₀ (X i ω)) := by
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (hX_law i).aemeasurable.ae_eq_mk,
      Filter.eventually_all.mpr fun i ↦ (hε_m i).ae_eq_mk,
      Filter.eventually_all.mpr fun i ↦ ae_mem_unitCube_of_hasLaw hα_gt (hX_law i),
      Filter.eventually_all.mpr fun i ↦
        ae_comp_of_hasLaw_of_ae_unitCube hα_gt (hX_law i) hf_ae_f₀]
      with _ hXe hεe hcb hfe
    exact ⟨hXe, hεe, fun i ↦ by dsimp only [X']; rw [← hXe i]; exact hcb i, hfe⟩
  let L' : Ω → ℝ := fun ω ↦ jacobiWeightedNormSq d α
    (fun x ↦ f₀ x - truncJacobiEstimator α N M_f (X' · ω) (Y' · ω) x)
  have hY'_m : ∀ i, Measurable (Y' i) := fun i ↦ (hf₀_m.comp (hX'_m i)).add (hε'_m i)
  obtain ⟨hL'_le, hL'_int⟩ := truncJacobi_risk_le_and_integrable (μ := μ) hα_gt N hMf hf₀_m
    hf₀_bdd hX'_m hY'_m
  rw [integral_congr_ae (g := L') (hae_XY.mono fun ω ⟨hXe, hεe, _, hfe⟩ ↦ by
    dsimp only [L']; rw [hnormSq_eq, show (X · ω) = (X' · ω) from funext hXe,
      show (Y · ω) = (Y' · ω) from funext fun i ↦ by
        dsimp only [Y, Y']; rw [hfe i, hXe i, hεe i]])]
  let κ := Fin d → Fin (N + 1)
  let G' : Ω → Matrix κ κ ℝ := fun ω ↦ ProbabilityTheory.gramMatrix (designMatrix α N (X' · ω))
  have hG'_H : ∀ ω, (G' ω).IsHermitian :=
    fun ω ↦ Matrix.isHermitian_iff_isSymm.mpr (ProbabilityTheory.gramMatrix_isSymm _)
  have hG'_eig_eq : ∀ ω, (G' ω).lambdaMin = (hG'_H ω).minEigenvalue := fun ω ↦ by
    obtain ⟨i, hi⟩ := (hG'_H ω).exists_eigenvalues_eq_lambdaMin
    obtain ⟨j, hj⟩ := (hG'_H ω).isLeast_range_eigenvalues_minEigenvalue.1
    exact le_antisymm (hj ▸ (hG'_H ω).lambdaMin_le_eigenvalues j)
      (hi ▸ (hG'_H ω).minEigenvalue_le_eigenvalues i)
  set S_minus : Set Ω := {ω | (G' ω).lambdaMin ≤ 1 - δ}
  have hS_meas : MeasurableSet S_minus := by
    have heq : (fun ω ↦ (G' ω).lambdaMin) = fun ω ↦ (hG'_H ω).eigenvalues₀
        ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := funext fun ω ↦ by
      rw [hG'_eig_eq ω, (hG'_H ω).minEigenvalue_eq_eigenvalues₀_last]
    have hsub : Measurable (fun ω ↦ (⟨G' ω, hG'_H ω⟩ : {A : Matrix κ κ ℝ // A.IsHermitian})) :=
      (measurable_gramMatrix_of_designMatrix α N hX'_m).subtype_mk
    change MeasurableSet ((fun ω ↦ (G' ω).lambdaMin) ⁻¹' Set.Iic (1 - δ))
    rw [heq]; exact ((measurable_pi_apply _).comp (Matrix.measurable_eigenvalues₀.comp hsub))
      measurableSet_Iic
  rw [← integral_add_compl hS_meas hL'_int]
  have hX'_ind := hX_ind.congr fun i ↦ (hX_law i).aemeasurable.ae_eq_mk
  have hX'_law : ∀ i, HasLaw (X' i) (betaProdMeasure d α) μ :=
    fun i ↦ (hX_law i).congr (hX_law i).aemeasurable.ae_eq_mk.symm
  have hInt_minus : ∫ ω in S_minus, L' ω ∂μ ≤ 4 * M_f ^ 2 * (((N + 1) ^ d : ℕ) : ℝ) *
      gammaConst d α * Real.exp (- (n : ℝ) * δ ^ 2 /
        (2 * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d)) := by
    have h1 : ∫ ω in S_minus, L' ω ∂μ ≤ (4 * M_f ^ 2 * gammaConst d α) * μ.real S_minus :=
      (setIntegral_mono hL'_int.integrableOn integrableOn_const hL'_le).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    linarith [mul_le_mul_of_nonneg_left (gramMatrix_lambdaMin_le_prob_le hn hα N hX'_ind hX'_law
      hδ0.le hδ1) (by positivity : 0 ≤ 4 * M_f ^ 2 * gammaConst d α)]
  let proj := jacobiProj d α N f₀; have hproj_c := continuous_jacobiProj α N f₀
  let θ := fun x ↦ f₀ x - proj x; let θ₀ := (unitCube d).indicator θ
  have hθ_m : AEStronglyMeasurable θ (volume.restrict (unitCube d)) :=
    hf₀_m.aestronglyMeasurable.sub hproj_c.aestronglyMeasurable
  obtain ⟨Cp, hCp⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
    IsCompact (unitCube d)).exists_bound_of_continuousOn hproj_c.continuousOn
  have hθ_bdd : ∀ x ∈ unitCube d, |θ x| ≤ M_f + max Cp 0 := fun x hx ↦ by
    have hp : |proj x| ≤ max Cp 0 := (Real.norm_eq_abs _ ▸ hCp x hx).trans (le_max_left _ _)
    have htri : |f₀ x - proj x| ≤ |f₀ x| + |proj x| := abs_sub _ _
    linarith [hf₀_bdd x, hp]
  have hθ_L2 : IntegrableOn (fun x ↦ θ x ^ 2 * tensorWeight d α x) (unitCube d) volume :=
    integrableOn_sq_tensorWeight_of_bdd hα_gt hθ_m
      ((ae_restrict_mem (measurableSet_unitCube d)).mono hθ_bdd)
  have hθ₀_m : Measurable θ₀ := (hf₀_m.sub hproj_c.measurable).indicator (measurableSet_unitCube d)
  have hθ₀_bdd : ∃ C ≥ 0, ∀ x, |θ₀ x| ≤ C := ⟨M_f + max Cp 0, by positivity, fun x ↦ by
    by_cases hx : x ∈ unitCube d
    · dsimp only [θ₀]; rw [Set.indicator_of_mem hx]; exact hθ_bdd x hx
    · dsimp only [θ₀]; rw [Set.indicator_of_notMem hx, abs_zero]; positivity⟩
  let Φ₀ : κ → (Fin d → ℝ) → ℝ :=
    fun m ↦ (unitCube d).indicator (tensorJacobiBasis d α (fun j ↦ (m j).val))
  have hΦ₀_p := fun m : κ ↦ indicator_unitCube_props
    (continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)).continuousOn
  let P : κ → Fin n → Ω → ℝ := fun m i ω ↦ Φ₀ m (X' i ω) * (θ₀ (X' i ω) + ε' i ω)
  let A : κ → Fin n → Ω → ℝ := fun m i ω ↦ (gammaConst d α / (n : ℝ)) * P m i ω
  have hXε'_ind : IndepFun (fun ω i ↦ X' i ω) (fun ω i ↦ ε' i ω) μ := hXε_ind.congr
    ((Filter.eventually_all.mpr fun i ↦ (hX_law i).aemeasurable.ae_eq_mk).mono fun _ ↦ funext)
    ((Filter.eventually_all.mpr fun i ↦ (hε_m i).ae_eq_mk).mono fun _ ↦ funext)
  have hε'_L2 : ∀ i, MemLp (ε' i) 2 μ := fun i ↦ (hε_memLp i).ae_eq (hε_m i).ae_eq_mk
  have hε'_mean : ∀ i, ∫ ω, ε' i ω ∂μ = 0 :=
    fun i ↦ by rw [integral_congr_ae (hε_m i).ae_eq_mk.symm, hε_mean i]
  have hε'_var : ∀ i, ∫ ω, (ε' i ω) ^ 2 ∂μ = σ ^ 2 := fun i ↦ by
    rw [integral_congr_ae ((hε_m i).ae_eq_mk.symm.mono fun _ h ↦ congrArg (· ^ 2) h), hε_var i]
  have hmom (m : κ) (i : Fin n) := cube_indep_moments hα_gt
    (w := tensorJacobiBasis d α (fun j ↦ (m j).val)) (w₀ := Φ₀ m) (u := θ)
    (hΦ₀_p m).1 (fun _ hx ↦ Set.indicator_of_mem hx _) (hΦ₀_p m).2
    (u₀ := θ₀) hθ₀_m (fun _ hx ↦ Set.indicator_of_mem hx _) hθ₀_bdd
    (hX'_law i) (hε'_L2 i) ((hXε'_ind.comp (measurable_pi_apply i) (measurable_pi_apply i)).comp
      measurable_id measurable_id)
  have hA_L2 : ∀ m i, MemLp (A m i) 2 μ := fun m i ↦ (hmom m i).1.const_mul _
  have hA_mean : ∀ m i, ∫ ω, A m i ω ∂μ = 0 := fun m i ↦ by
    have horth : ∫ x in unitCube d, tensorJacobiBasis d α (fun j ↦ (m j).val) x * θ x *
        tensorWeight d α x = 0 := by
      have h := jacobiWeightedInner_sub_jacobiProj_basis hα_gt N hf₀_m.aestronglyMeasurable
        hf₀_L2 m
      rw [jacobiWeightedInner_def] at h
      simpa only [mul_comm (tensorJacobiBasis d α _ _)] using h
    dsimp only [A]; rw [integral_const_mul, (hmom m i).2.1 horth (hε'_mean i), mul_zero]
  have hpair' := iIndepFun_pair_of_indepFun hX'_ind (fun i ↦ (hX'_m i).aemeasurable)
    (hε_ind.congr fun i ↦ (hε_m i).ae_eq_mk) (fun i ↦ (hε'_m i).aemeasurable) hXε'_ind
  have hA_ind : ∀ m, iIndepFun (A m) μ := fun m ↦ hpair'.comp
    (fun _ p ↦ (gammaConst d α / (n : ℝ)) * (Φ₀ m p.1 * (θ₀ p.1 + p.2)))
    fun _ ↦ measurable_const.mul (((hΦ₀_p m).1.comp measurable_fst).mul
      ((hθ₀_m.comp measurable_fst).add measurable_snd))
  have hsumA_int : Integrable (fun ω ↦ ∑ m : κ, (∑ i : Fin n, A m i ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun m _ ↦
      (memLp_finsetSum Finset.univ fun i _ ↦ hA_L2 m i).integrable_sq
  have hsumA_exp : ∫ ω, (∑ m : κ, (∑ i : Fin n, A m i ω) ^ 2) ∂μ ≤ (((N + 1) ^ d : ℕ) : ℝ) /
      (n : ℝ) * (gammaConst d α * σ ^ 2 + (christoffelConstant α * ((N : ℝ) + 1) ^
        (2 * α + 1)) ^ d * jacobiWeightedNormSq d α θ) := by
    rw [integral_finsetSum Finset.univ fun m _ ↦
      (memLp_finsetSum Finset.univ fun i _ ↦ hA_L2 m i).integrable_sq]
    simp_rw [fun m ↦ integral_sum_sq_eq_sum_of_iIndepFun (hA_ind m) (hA_L2 m) (hA_mean m)]
    have hdiag (m : κ) (i : Fin n) : ∫ ω, (A m i ω) ^ 2 ∂μ = (gammaConst d α / (n : ℝ)) ^ 2 *
        ((gammaConst d α)⁻¹ * (∫ x in unitCube d, (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2
          * (θ x) ^ 2 * tensorWeight d α x) + (gammaConst d α)⁻¹ * σ ^ 2) := by
      have hm2 := (hmom m i).2.2 (Or.inr (hε'_mean i))
      have hbm : ∫ x in unitCube d, (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 *
          tensorWeight d α x = 1 := by
        simpa [sq, jacobiWeightedInner_def] using
          jacobiWeightedInner_tensorJacobiBasis (d := d) hα_gt (fun j ↦ (m j).val)
            (fun j ↦ (m j).val)
      dsimp only [A]; simp_rw [mul_pow, integral_const_mul]; rw [hm2, hbm, hε'_var i, mul_one]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_eq : ∑ m : κ, ∫ x in unitCube d,
        tensorJacobiBasis d α (fun j ↦ (m j).val) x ^ 2 * θ x ^ 2 * tensorWeight d α x =
        ∫ x in unitCube d, (∑ m : κ, tensorJacobiBasis d α (fun j ↦ (m j).val) x ^ 2) *
          θ x ^ 2 * tensorWeight d α x := by
      have hint_m : ∀ m : κ, IntegrableOn (fun x ↦
          tensorJacobiBasis d α (fun j ↦ (m j).val) x ^ 2 * θ x ^ 2 * tensorWeight d α x)
          (unitCube d) volume := fun m ↦ by
        obtain ⟨Bm, hBm⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
          IsCompact (unitCube d)).exists_bound_of_continuousOn
          (continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)).continuousOn
        have hmeas_m : AEStronglyMeasurable
            (fun x ↦ tensorJacobiBasis d α (fun j ↦ (m j).val) x * θ x)
            (volume.restrict (unitCube d)) :=
          (continuous_tensorJacobiBasis d α (fun j ↦ (m j).val)).aestronglyMeasurable.mul hθ_m
        refine (integrableOn_sq_tensorWeight_of_bdd hα_gt hmeas_m
          ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ by
            rw [abs_mul]
            exact mul_le_mul ((Real.norm_eq_abs _ ▸ hBm x hx).trans (le_max_left _ _))
              (hθ_bdd x hx) (abs_nonneg _) (le_max_right _ _))).congr_fun
          (fun x _ ↦ by ring) (measurableSet_unitCube d)
      rw [← integral_finsetSum Finset.univ fun m _ ↦ hint_m m]
      congr 1; ext; rw [Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, show Fintype.card κ = (N + 1) ^ d by simp [κ],
      nsmul_eq_mul, hsum_eq]
    have hchr_int : ∫ x in unitCube d, (∑ m : κ, (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2)
        * (θ x) ^ 2 * tensorWeight d α x ≤ ((christoffelConstant α * ((N : ℝ) + 1) ^
          (2 * α + 2)) ^ d / gammaConst d α) * jacobiWeightedNormSq d α θ := by
      set C_chr : ℝ := (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d / gammaConst d α
      rw [jacobiWeightedNormSq_def, ← integral_const_mul]
      have hint_lhs : IntegrableOn (fun x ↦ (∑ m : κ, (tensorJacobiBasis d α (fun j ↦ (m j).val) x)
          ^ 2) * (θ x) ^ 2 * tensorWeight d α x) (unitCube d) volume := by
        obtain ⟨Bs, hBs⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
          IsCompact (unitCube d)).exists_bound_of_continuousOn
          (by fun_prop : Continuous fun x ↦ ∑ m : κ,
            (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2).continuousOn
        have hdom := hθ_L2.const_mul (max Bs 0)
        have hmeas_s : AEStronglyMeasurable (fun x ↦ (∑ m : κ, (tensorJacobiBasis d α
            (fun j ↦ (m j).val) x) ^ 2) * (θ x) ^ 2 * tensorWeight d α x)
            (volume.restrict (unitCube d)) :=
          (((by fun_prop : Continuous fun x ↦ ∑ m : κ, (tensorJacobiBasis d α
              (fun j ↦ (m j).val) x) ^ 2).aestronglyMeasurable.mul
            ((continuous_pow 2).comp_aestronglyMeasurable hθ_m)).mul
            (measurable_tensorWeight d α).aestronglyMeasurable)
        refine hdom.mono' hmeas_s ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦ ?_)
        have hw := tensorWeight_nonneg (α := α) hx
        have hsnn : 0 ≤ ∑ m : κ, (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hsnn (sq_nonneg _)) hw),
          mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBs x hx)).trans (le_max_left Bs 0))
          (mul_nonneg (sq_nonneg _) hw)
      refine (setIntegral_mono_on hint_lhs (hθ_L2.const_mul C_chr)
        (measurableSet_unitCube d) fun x hx ↦ ?_).trans_eq
        (setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ by ring)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right ((le_div_iff₀' hγ_pos).mpr
        (gammaConst_mul_sum_tensorJacobiBasis_sq_le hα N hx))
        (mul_nonneg (sq_nonneg _) (tensorWeight_nonneg hx))).trans_eq (by ring)
    have hpow_alg : (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d =
        (((N + 1) ^ d : ℕ) : ℝ) * (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ d := by
      push_cast; rw [← mul_pow]; congr 1
      rw [show (2 * α + 2 : ℝ) = (2 * α + 1) + 1 by ring, Real.rpow_add (by positivity),
        Real.rpow_one]; ring
    have h_step := mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hchr_int
      (inv_nonneg.mpr hγ_pos.le)) ((((N + 1) ^ d : ℕ) : ℝ) * ((gammaConst d α)⁻¹ * σ ^ 2)))
      (mul_nonneg hn_pos.le (sq_nonneg (gammaConst d α / (n : ℝ))))
    rw [← mul_assoc] at h_step
    calc (n : ℝ) * ((gammaConst d α / (n : ℝ)) ^ 2 * ((gammaConst d α)⁻¹ * (∫ x in unitCube d,
            (∑ m : κ, (tensorJacobiBasis d α (fun j ↦ (m j).val) x) ^ 2) * (θ x) ^ 2 *
              tensorWeight d α x) + (((N + 1) ^ d : ℕ) : ℝ) * ((gammaConst d α)⁻¹ * σ ^ 2)))
        ≤ (n : ℝ) * ((gammaConst d α / (n : ℝ)) ^ 2 * ((gammaConst d α)⁻¹ * (((christoffelConstant α
            * ((N : ℝ) + 1) ^ (2 * α + 2)) ^ d / gammaConst d α) * jacobiWeightedNormSq d α θ) +
          (((N + 1) ^ d : ℕ) : ℝ) * ((gammaConst d α)⁻¹ * σ ^ 2))) := by
          simpa only [mul_assoc] using h_step
      _ = (((N + 1) ^ d : ℕ) : ℝ) / (n : ℝ) * (gammaConst d α * σ ^ 2 +
            (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ d *
              jacobiWeightedNormSq d α θ) := by
          rw [hpow_alg]; field_simp [hγ_pos.ne', hn_pos.ne']; ring
  have hdom_compl : ∀ᵐ ω ∂μ.restrict S_minusᶜ,
      L' ω ≤ jacobiWeightedNormSq d α θ + (1 - δ)⁻¹ ^ 2 * ∑ m : κ, (∑ i : Fin n, A m i ω) ^ 2 := by
    filter_upwards [ae_restrict_mem hS_meas.compl, ae_restrict_of_ae hae_XY]
      with ω hnotS ⟨_, _, hcb, _⟩
    have hmin_gt : 1 - δ < (hG'_H ω).minEigenvalue := hG'_eig_eq ω ▸ not_le.mp hnotS
    have hpd : (G' ω).PosDef := (hG'_H ω).posDef_iff_minEigenvalue_pos.mpr (h1δ_pos.trans hmin_gt)
    have htrunc_le : L' ω ≤ jacobiWeightedNormSq d α
        (fun x ↦ f₀ x - jacobiOlsEstimator α N (X' · ω) (Y' · ω) x) := by
      dsimp only [L']; rw [jacobiWeightedNormSq_def, jacobiWeightedNormSq_def]
      have hco : Continuous (jacobiOlsEstimator α N (X' · ω) (Y' · ω)) := by
        rw [show jacobiOlsEstimator α N (X' · ω) (Y' · ω) = fun x ↦ ∑ m : κ, jacobiOlsCoeffs α N
          (X' · ω) (Y' · ω) m * tensorJacobiBasis d α (fun j ↦ (m j).val) x from
            funext (jacobiOlsEstimator_def α N _ _)]; fun_prop
      have hct : Continuous (truncJacobiEstimator α N M_f (X' · ω) (Y' · ω)) := by
        rw [show truncJacobiEstimator α N M_f (X' · ω) (Y' · ω) = fun x ↦ max (-M_f) (min M_f
          (jacobiOlsEstimator α N (X' · ω) (Y' · ω) x)) from
            funext (truncJacobiEstimator_eq_clamp α N hMf _ _)]; fun_prop
      obtain ⟨Co, hCo⟩ := (unitCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc :
        IsCompact (unitCube d)).exists_bound_of_continuousOn hco.continuousOn
      have hint_t : IntegrableOn (fun x ↦ (f₀ x - truncJacobiEstimator α N M_f (X' · ω)
          (Y' · ω) x) ^ 2 * tensorWeight d α x) (unitCube d) volume :=
        integrableOn_sq_tensorWeight_of_bdd hα_gt (hf₀_m.aestronglyMeasurable.sub
          hct.aestronglyMeasurable) (M := 2 * M_f)
          ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x _ ↦
            (abs_sub _ _).trans (by
              linarith [hf₀_bdd x, abs_truncJacobiEstimator_le α N hMf (X' · ω) (Y' · ω) x]))
      have hint_o : IntegrableOn (fun x ↦ (f₀ x - jacobiOlsEstimator α N (X' · ω)
          (Y' · ω) x) ^ 2 * tensorWeight d α x) (unitCube d) volume :=
        integrableOn_sq_tensorWeight_of_bdd hα_gt (hf₀_m.aestronglyMeasurable.sub
          hco.aestronglyMeasurable) (M := M_f + max Co 0)
          ((ae_restrict_mem (measurableSet_unitCube d)).mono fun x hx ↦
            (abs_sub _ _).trans (by
              linarith [hf₀_bdd x, (Real.norm_eq_abs _ ▸ hCo x hx).trans (le_max_left Co 0)]))
      refine setIntegral_mono_on hint_t hint_o (measurableSet_unitCube d) fun x hx ↦
        mul_le_mul_of_nonneg_right ?_ (tensorWeight_nonneg hx)
      rw [← sq_abs (f₀ x - _), ← sq_abs (f₀ x - _)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_truncJacobiEstimator_le α N _ _ (hf₀_bdd x) x) 2
    have hols := (ols_coeff_diff_norm_sq_le α N f₀ (X' · ω) (ε' · ω) hpd).1
    simp_rw [show ∀ m : κ, ((designMatrix α N (X' · ω))ᵀ *ᵥ (fun i ↦ Real.sqrt (gammaConst d α /
        (n : ℝ)) * ((f₀ (X' i ω) - jacobiProj d α N f₀ (X' i ω)) + ε' i ω))) m =
        ∑ i : Fin n, A m i ω from fun m ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply, A, P, Φ₀,
        θ₀]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hcb i), Set.indicator_of_mem (hcb i)]
      linear_combination (tensorJacobiBasis d α (fun j ↦ (m j).val) (X' i ω) *
        (θ (X' i ω) + ε' i ω)) * Real.mul_self_sqrt (div_nonneg hγ_pos.le hn_pos.le)] at hols
    refine htrunc_le.trans ?_
    rw [show (Y' · ω) = fun i ↦ f₀ (X' i ω) + ε' i ω from rfl,
      jacobiWeightedNormSq_sub_estimator hα_gt N hf₀_m.aestronglyMeasurable hf₀_L2]
    exact add_le_add_right (hols.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (inv_nonneg.mpr (h1δ_pos.trans hmin_gt).le)
      ((inv_le_inv₀ (h1δ_pos.trans hmin_gt) h1δ_pos).mpr hmin_gt.le) 2)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) _
  have hrhs_int : Integrable (fun ω ↦ jacobiWeightedNormSq d α θ +
      (1 - δ)⁻¹ ^ 2 * ∑ m : κ, (∑ i : Fin n, A m i ω) ^ 2) μ :=
    (integrable_const _).add (hsumA_int.const_mul _)
  have hInt_compl : ∫ ω in S_minusᶜ, L' ω ∂μ ≤ (((N + 1) ^ d : ℕ) : ℝ) / ((n : ℝ) * (1 - δ) ^ 2) *
      (gammaConst d α * σ ^ 2 + (christoffelConstant α * ((N : ℝ) + 1) ^ (2 * α + 1)) ^ d *
        jacobiWeightedNormSq d α θ) + jacobiWeightedNormSq d α θ := by
    have h1 := (integral_mono_ae hL'_int.integrableOn hrhs_int.integrableOn hdom_compl).trans
      (setIntegral_le_integral hrhs_int (ae_of_all _ fun _ ↦ add_nonneg
        (jacobiWeightedNormSq_nonneg _) (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
    rw [integral_add (integrable_const _) (hsumA_int.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    exact (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsumA_exp (sq_nonneg _)) _))
      |>.trans_eq (by field_simp [hn_pos.ne', h1δ_pos.ne']; ring)
  have hθ_eq : jacobiWeightedNormSq d α θ =
      jacobiWeightedNormSq d α (fun x ↦ f x - jacobiProj d α N f x) := by
    dsimp only [θ, proj]; rw [hproj_eq, hnormSq_eq]
  rw [hθ_eq] at hInt_compl
  dsimp only [L'] at hInt_minus hInt_compl
  linarith

end Papers.arxiv_2202_01283
