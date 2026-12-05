module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2210_02882.SyntheticProcess
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Count

/-!
# Asynchronous Distributed Lock-Free Parallel Stochastic Variational Inference

Formalizes Section 7 (`\label{applica}`, lines 721–824) of Mohamad, Alamri, and Bouchachia
(`arXiv:2210.02882v1`): conjugate exponential families, evidence lower bound (ELBO) via
`InformationTheory.klDiv`, global coordinate and natural-gradient optimality, single-sample and
minibatch SVI unbiasedness, and the DPSVI-to-DPSGD reduction under standard Lean axioms.

## Main declarations and source correspondence

- Eqs. `\label{equ1}`–`\label{equ3}` (lines 725–736): `expFamDensity`, `expFamMeasure`,
  `isProbabilityMeasure_expFamMeasure`, `jointExpFamDensity`, `jointExpFamDensity_eq_mul_posterior`,
  `conjugate_posterior_measure_eq`.
- Eqs. `\label{equ4}`–`\label{equ8}` (lines 737–756): `variationalElbo`,
  `variationalElbo_eq_log_sub_klDiv`, `log_marginal_sub_klDiv_eq_sub_integral_llr`,
  `elbo_le_log_marginal`, `elbo_eq_log_marginal_iff`, `toReal_klDiv_expFamMeasure`,
  `meanFieldGlobalElbo`, `meanFieldElbo_measure_eq_meanFieldGlobalElbo`, `elbo_profile_eq_sSup`.
- Eq. `\label{equ9}` (lines 757–762): `sviOptimalGlobal`, `sviNaturalGrad`,
  `meanFieldGlobalElbo_optimal_sub_eq_klDiv`, `meanFieldGlobalElbo_le_optimal`,
  `hasFDerivAt_meanFieldGlobalElbo`, `naturalGrad_meanFieldGlobalElbo`.
- Eqs. `\label{equ10}`–`\label{equ14}`, `\label{Intro_eq2}` & Algorithms `\label{alg31}`–
  `\label{alg32}` (lines 763–823): `sviBatchIdx`, `sviSampleElbo`, `sviSampleTarget`,
  `sviBatchElbo`, `sviBatchTarget`, `sviRobbinsMonroStep`, `dpsviStochGrad`,
  `dpsviBatchStochGrad`, `localWriteFieldSeq_dpsvi_succ`,
  `dpsgdMasterFieldSeq_dpsvi_succ_sub`, `dpsviQuadSurrogate`,
  `dpsgdMasterFieldSeq_dpsvi_constStat_eq_dpsgdMasterSeq`.

## Formalization Notes

- Line 739 (Eq. `\label{equ4}`): $-E_q[\log p(\boldsymbol z\boldsymbol\beta)]$ stands for
  $-E_q[\log q(\boldsymbol z, \boldsymbol\beta)]$, matching Eq. `\label{equ6}` (line 747).
- Line 818 (Algorithm `\label{alg32}`, step 10): $+\eta g_i$ stands for $-\eta g_i$, since line
  790 defines $g_i(\boldsymbol\lambda) = -(\hat{\boldsymbol\lambda}_i - \boldsymbol\lambda)$ as the
  negative stochastic natural gradient replacing $\nabla f_i$ in Algorithm `\label{alg22}` step 8.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory InformationTheory Matrix
open scoped RealInnerProductSpace ENNReal NNReal

/-! ### 1. Conjugate exponential-family prior, likelihood, and posterior -/

section ExponentialFamily
variable {B : Type*} {K : ℕ} (h : B → ℝ) (tStat : B → EuclideanSpace ℝ (Fin K))
  (aLogNorm : EuclideanSpace ℝ (Fin K) → ℝ)

/-- Exponential-family density (`DPSGD_main.tex`, Eqs. `\label{equ2}`–`\label{equ3}`). -/
noncomputable def expFamDensity (ζ : EuclideanSpace ℝ (Fin K)) (β : B) : ℝ :=
  h β * Real.exp (⟪ζ, tStat β⟫ - aLogNorm ζ)
theorem expFamDensity_def (ζ : EuclideanSpace ℝ (Fin K)) :
    expFamDensity h tStat aLogNorm ζ = fun β ↦ h β * Real.exp (⟪ζ, tStat β⟫ - aLogNorm ζ) := by
  rfl
@[simp] theorem expFamDensity_apply (ζ : EuclideanSpace ℝ (Fin K)) (β : B) :
    expFamDensity h tStat aLogNorm ζ β = h β * Real.exp (⟪ζ, tStat β⟫ - aLogNorm ζ) := by rfl

private lemma expFamDensity_nonneg {h : B → ℝ} (hh0 : ∀ β, 0 ≤ h β)
    (ζ : EuclideanSpace ℝ (Fin K)) (β : B) : 0 ≤ expFamDensity h tStat aLogNorm ζ β :=
  mul_nonneg (hh0 β) (Real.exp_pos _).le

private lemma expFamDensity_eq_mul_exp (ζ ζ' : EuclideanSpace ℝ (Fin K)) (β : B) :
    expFamDensity h tStat aLogNorm ζ β = expFamDensity h tStat aLogNorm ζ' β *
      Real.exp (⟪ζ - ζ', tStat β⟫ - aLogNorm ζ + aLogNorm ζ') := by
  simp only [expFamDensity_apply, inner_sub_left]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
end ExponentialFamily

section ExpFamMeasure
variable {B : Type*} [MeasurableSpace B] {K : ℕ} (ν : Measure B) (h : B → ℝ)
  (tStat : B → EuclideanSpace ℝ (Fin K)) (aLogNorm : EuclideanSpace ℝ (Fin K) → ℝ)

/-- Exponential-family measure on $(B, \nu)$ (`DPSGD_main.tex`, Eq. `\label{equ3}`). -/
noncomputable def expFamMeasure (ζ : EuclideanSpace ℝ (Fin K)) : Measure B :=
  ν.withDensity fun β ↦ ENNReal.ofReal (expFamDensity h tStat aLogNorm ζ β)
theorem expFamMeasure_def (ζ : EuclideanSpace ℝ (Fin K)) : expFamMeasure ν h tStat aLogNorm ζ =
    ν.withDensity fun β ↦ ENNReal.ofReal (expFamDensity h tStat aLogNorm ζ β) := by rfl
theorem expFamMeasure_apply (ζ : EuclideanSpace ℝ (Fin K)) {s : Set B} (hs : MeasurableSet s) :
    expFamMeasure ν h tStat aLogNorm ζ s =
      ∫⁻ β in s, ENNReal.ofReal (expFamDensity h tStat aLogNorm ζ β) ∂ν := withDensity_apply _ hs

/-- Normalization $\int h(\beta)\exp\langle\zeta, t(\beta)\rangle\,d\nu = \exp(a(\zeta))$ yields a
probability measure. -/
theorem isProbabilityMeasure_expFamMeasure {h : B → ℝ} {tStat : B → EuclideanSpace ℝ (Fin K)}
    {aLogNorm : EuclideanSpace ℝ (Fin K) → ℝ} {ζ : EuclideanSpace ℝ (Fin K)} (hh0 : ∀ β, 0 ≤ h β)
    (hint : Integrable (fun β ↦ h β * Real.exp ⟪ζ, tStat β⟫) ν)
    (hnorm : ∫ β, h β * Real.exp ⟪ζ, tStat β⟫ ∂ν = Real.exp (aLogNorm ζ)) :
    IsProbabilityMeasure (expFamMeasure ν h tStat aLogNorm ζ) := by
  constructor; rw [expFamMeasure_apply _ _ _ _ _ MeasurableSet.univ, setLIntegral_univ]
  have hrew : expFamDensity h tStat aLogNorm ζ =
      fun β ↦ (h β * Real.exp ⟪ζ, tStat β⟫) * Real.exp (-aLogNorm ζ) := by
    ext β; rw [expFamDensity_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal (hrew ▸ hint.mul_const _)
      (ae_of_all _ (expFamDensity_nonneg tStat aLogNorm hh0 ζ)), hrew,
    integral_mul_const, hnorm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

private lemma expFamMeasure_eq_withDensity_exp {h : B → ℝ} {tStat : B → EuclideanSpace ℝ (Fin K)}
    (hh0 : ∀ β, 0 ≤ h β) (hhm : Measurable h) (ht : Measurable tStat)
    (ζ ζ' : EuclideanSpace ℝ (Fin K)) :
    expFamMeasure ν h tStat aLogNorm ζ = (expFamMeasure ν h tStat aLogNorm ζ').withDensity fun β ↦
      ENNReal.ofReal (Real.exp (⟪ζ - ζ', tStat β⟫ - aLogNorm ζ + aLogNorm ζ')) := by
  have hm1 : Measurable fun β ↦ ENNReal.ofReal (expFamDensity h tStat aLogNorm ζ' β) :=
    (hhm.mul (Real.measurable_exp.comp
      (((innerSL ℝ ζ').continuous.measurable.comp ht).sub measurable_const))).ennreal_ofReal
  have hm2 : Measurable fun β ↦
      ENNReal.ofReal (Real.exp (⟪ζ - ζ', tStat β⟫ - aLogNorm ζ + aLogNorm ζ')) :=
    (Real.measurable_exp.comp ((((innerSL ℝ (ζ - ζ')).continuous.measurable.comp ht).sub
      measurable_const).add measurable_const)).ennreal_ofReal
  rw [expFamMeasure_def, expFamMeasure_def, ← withDensity_mul ν hm1 hm2]; congr with β
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (expFamDensity_nonneg tStat aLogNorm hh0 ζ' β),
    ← expFamDensity_eq_mul_exp]
end ExpFamMeasure

section JointDensity
variable {B X Z : Type*} {K n : ℕ} (hB : B → ℝ) (tB : B → EuclideanSpace ℝ (Fin K))
  (aB : EuclideanSpace ℝ (Fin K) → ℝ) (hXZ : X → Z → ℝ) (tXZ : X → Z → EuclideanSpace ℝ (Fin K))
  (ζ : EuclideanSpace ℝ (Fin K))

/-- Complete-data conjugate joint density (`DPSGD_main.tex`, Eqs. `\label{equ1}`–`\label{equ3}`). -/
noncomputable def jointExpFamDensity (β : B) (x : Fin n → X) (z : Fin n → Z) : ℝ :=
  expFamDensity hB tB aB ζ β * ∏ i : Fin n, (hXZ (x i) (z i) * Real.exp ⟪tB β, tXZ (x i) (z i)⟫)
theorem jointExpFamDensity_def : jointExpFamDensity hB tB aB hXZ tXZ ζ = fun β x z ↦
    expFamDensity hB tB aB ζ β *
      ∏ i : Fin n, (hXZ (x i) (z i) * Real.exp ⟪tB β, tXZ (x i) (z i)⟫) := by rfl
@[simp] theorem jointExpFamDensity_apply (β : B) (x : Fin n → X) (z : Fin n → Z) :
    jointExpFamDensity hB tB aB hXZ tXZ ζ β x z = expFamDensity hB tB aB ζ β *
      ∏ i : Fin n, (hXZ (x i) (z i) * Real.exp ⟪tB β, tXZ (x i) (z i)⟫) := by rfl

/-- Conjugate posterior factorization (`DPSGD_main.tex`, lines 726–736). -/
theorem jointExpFamDensity_eq_mul_posterior (β : B) (x : Fin n → X) (z : Fin n → Z) :
    jointExpFamDensity hB tB aB hXZ tXZ ζ β x z =
      ((∏ i : Fin n, hXZ (x i) (z i)) *
          Real.exp (aB (ζ + ∑ i : Fin n, tXZ (x i) (z i)) - aB ζ)) *
        expFamDensity hB tB aB (ζ + ∑ i : Fin n, tXZ (x i) (z i)) β := by
  rw [jointExpFamDensity_apply, expFamDensity_apply, expFamDensity_apply, Finset.prod_mul_distrib,
    ← Real.exp_sum, ← inner_sum]
  set s := ∑ i : Fin n, tXZ (x i) (z i)
  have hcomm : ⟪tB β, s⟫ = ⟪s, tB β⟫ := real_inner_comm _ _
  have hexp : Real.exp (⟪ζ, tB β⟫ - aB ζ) * Real.exp ⟪s, tB β⟫ =
      Real.exp (aB (ζ + s) - aB ζ) * Real.exp (⟪ζ + s, tB β⟫ - aB (ζ + s)) := by
    rw [← Real.exp_add, ← Real.exp_add, inner_add_left]; congr 1; ring
  rw [hcomm]; linear_combination (∏ i, hXZ (x i) (z i)) * hB β * hexp
end JointDensity

/-- Normalizing the joint density in $\beta$ yields the exact posterior measure. -/
theorem conjugate_posterior_measure_eq {B X Z : Type*} [MeasurableSpace B] {K n : ℕ}
    (ν : Measure B) (hB : B → ℝ) (tB : B → EuclideanSpace ℝ (Fin K))
    (aB : EuclideanSpace ℝ (Fin K) → ℝ) {hXZ : X → Z → ℝ} (tXZ : X → Z → EuclideanSpace ℝ (Fin K))
    (ζ : EuclideanSpace ℝ (Fin K)) (x : Fin n → X) (z : Fin n → Z)
    (hhXZ : ∀ i : Fin n, 0 < hXZ (x i) (z i))
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB (ζ + ∑ i : Fin n, tXZ (x i) (z i)))] :
    let μJoint := ν.withDensity fun β ↦ ENNReal.ofReal (jointExpFamDensity hB tB aB hXZ tXZ ζ β x z)
    (μJoint Set.univ)⁻¹ • μJoint = expFamMeasure ν hB tB aB (ζ + ∑ i : Fin n, tXZ (x i) (z i)) := by
  intro μJoint; set ζPost := ζ + ∑ i : Fin n, tXZ (x i) (z i)
  set cReal : ℝ := (∏ i : Fin n, hXZ (x i) (z i)) * Real.exp (aB ζPost - aB ζ)
  have hcPos : 0 < cReal := mul_pos (Finset.prod_pos fun i _ ↦ hhXZ i) (Real.exp_pos _)
  have hcTop : ENNReal.ofReal cReal ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ_eq : μJoint = ENNReal.ofReal cReal • expFamMeasure ν hB tB aB ζPost := by
    have hfun : (fun β ↦ ENNReal.ofReal (jointExpFamDensity hB tB aB hXZ tXZ ζ β x z)) =
        ENNReal.ofReal cReal • fun β ↦ ENNReal.ofReal (expFamDensity hB tB aB ζPost β) := by
      ext β; rw [Pi.smul_apply, smul_eq_mul, jointExpFamDensity_eq_mul_posterior,
        ENNReal.ofReal_mul hcPos.le]
    dsimp only [μJoint]; rw [hfun, withDensity_smul' _ _ hcTop, ← expFamMeasure_def]
  rw [hμ_eq]; simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hcPos) hcTop, one_smul]

/-! ### 2. Evidence lower bound (ELBO) via Kullback–Leibler divergence -/

section ELBO
variable {α : Type*} [MeasurableSpace α]

/-- Measure-theoretic ELBO (`DPSGD_main.tex`, Eqs. `\label{equ4}` and `\label{equ6}`). -/
noncomputable def variationalElbo (pJoint q : Measure α) : ℝ := -∫ ω, llr q pJoint ω ∂q
theorem variationalElbo_def (pJoint : Measure α) :
    variationalElbo pJoint = fun q ↦ -∫ ω, llr q pJoint ω ∂q := by rfl
@[simp] theorem variationalElbo_apply (pJoint q : Measure α) :
    variationalElbo pJoint q = -∫ ω, llr q pJoint ω ∂q := by rfl

/-- Variational identity $\mathcal{L}(q) = \log p(x) - \mathrm{KL}(q \,\|\, p_{\mathrm{post}})$. -/
theorem variationalElbo_eq_log_sub_klDiv {pPost q : Measure α} {pMarginal : ℝ}
    [IsProbabilityMeasure q] [IsProbabilityMeasure pPost] (hp : 0 < pMarginal) (hq : q ≪ pPost)
    (hint : Integrable (llr q pPost) q) : variationalElbo (ENNReal.ofReal pMarginal • pPost) q =
      Real.log pMarginal - (klDiv q pPost).toReal := by
  have hllr := llr_smul_right hq (ENNReal.ofReal pMarginal)
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [variationalElbo_apply, integral_congr_ae hllr, integral_sub hint (integrable_const _),
    integral_const, probReal_univ, one_smul, ENNReal.toReal_ofReal hp.le,
    toReal_klDiv_of_measure_eq hq (by simp)]; ring

theorem log_marginal_sub_klDiv_eq_sub_integral_llr {pPost q : Measure α} (pMarginal : ℝ)
    [IsProbabilityMeasure q] [IsProbabilityMeasure pPost] (hq : q ≪ pPost) :
    Real.log pMarginal - (klDiv q pPost).toReal = Real.log pMarginal - ∫ ω, llr q pPost ω ∂q := by
  rw [toReal_klDiv_of_measure_eq hq (by simp)]

/-- Evidence lower bound (`DPSGD_main.tex`, Eq. `\label{equ4}`). -/
theorem elbo_le_log_marginal (pPost q : Measure α) (pMarginal : ℝ) :
    Real.log pMarginal - (klDiv q pPost).toReal ≤ Real.log pMarginal := by
  linarith [ENNReal.toReal_nonneg (a := klDiv q pPost)]
theorem elbo_eq_log_marginal_iff {pPost q : Measure α} (pMarginal : ℝ)
    [IsProbabilityMeasure q] [IsProbabilityMeasure pPost] (hq : q ≪ pPost)
    (hint : Integrable (llr q pPost) q) :
    Real.log pMarginal - (klDiv q pPost).toReal = Real.log pMarginal ↔ q = pPost :=
  ⟨fun h ↦ klDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp (by linarith)
    |>.resolve_right (klDiv_ne_top hq hint)), fun h ↦ by subst h; simp⟩
end ELBO

/-- Exponential-family Bregman KL identity under $\int t(\beta)\,dq_\lambda = \nabla a(\lambda)$. -/
theorem toReal_klDiv_expFamMeasure {B : Type*} [MeasurableSpace B] {K : ℕ} (ν : Measure B)
    {hB : B → ℝ} {tB : B → EuclideanSpace ℝ (Fin K)} (aB : EuclideanSpace ℝ (Fin K) → ℝ)
    (lam lam' : EuclideanSpace ℝ (Fin K)) (hh0 : ∀ β, 0 ≤ hB β) (hhm : Measurable hB)
    (ht : Measurable tB) [IsProbabilityMeasure (expFamMeasure ν hB tB aB lam)]
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB lam')]
    (hint : Integrable tB (expFamMeasure ν hB tB aB lam))
    (hmean : ∫ β, tB β ∂(expFamMeasure ν hB tB aB lam) = gradient aB lam) :
    (klDiv (expFamMeasure ν hB tB aB lam) (expFamMeasure ν hB tB aB lam')).toReal =
      ⟪lam - lam', gradient aB lam⟫ - aB lam + aB lam' := by
  set q := expFamMeasure ν hB tB aB lam; set p := expFamMeasure ν hB tB aB lam'
  let φ : B → ℝ := fun β ↦ ⟪lam - lam', tB β⟫ - aB lam + aB lam'
  let g : B → ℝ≥0∞ := fun β ↦ ENNReal.ofReal (Real.exp (φ β))
  have hg_meas : Measurable g := (Real.measurable_exp.comp
    ((((innerSL ℝ (lam - lam')).continuous.measurable.comp ht).sub measurable_const).add
      measurable_const)).ennreal_ofReal
  have hqp : q = p.withDensity g := expFamMeasure_eq_withDensity_exp ν aB hh0 hhm ht lam lam'
  have hq_ac : q ≪ p := hqp ▸ withDensity_absolutelyContinuous p g
  have hllr_ae : llr q p =ᵐ[q] φ := by
    filter_upwards [hq_ac.ae_le (hqp ▸ Measure.rnDeriv_withDensity p hg_meas)] with β hβ
    simp only [llr, hβ, g, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hinter_int : Integrable (fun β ↦ ⟪lam - lam', tB β⟫) q :=
    (innerSL ℝ (lam - lam')).integrable_comp hint
  have hsub_int : Integrable (fun β ↦ ⟪lam - lam', tB β⟫ - aB lam) q :=
    hinter_int.sub (integrable_const _)
  have hclm : (∫ β, ⟪lam - lam', tB β⟫ ∂q) = ⟪lam - lam', ∫ β, tB β ∂q⟫ :=
    (innerSL ℝ (lam - lam')).integral_comp_comm hint
  rw [toReal_klDiv_of_measure_eq hq_ac (by simp), integral_congr_ae hllr_ae]
  change ∫ β, (⟪lam - lam', tB β⟫ - aB lam) + aB lam' ∂q = _
  rw [integral_add hsub_int (integrable_const _), integral_sub hinter_int (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, hclm, hmean]

section MeanFieldElbo
variable {K n : ℕ} (ζ : EuclideanSpace ℝ (Fin K)) (aB : EuclideanSpace ℝ (Fin K) → ℝ)
  (expectedStat : Fin n → EuclideanSpace ℝ (Fin K)) (cLocal : ℝ)

/-- Mean-field global-parameter ELBO objective (`DPSGD_main.tex`, Eq. `\label{equ6}`). -/
noncomputable def meanFieldGlobalElbo (lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ⟪ζ + ∑ i : Fin n, expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam + cLocal
theorem meanFieldGlobalElbo_def : meanFieldGlobalElbo ζ aB expectedStat cLocal =
    fun lam ↦ ⟪ζ + ∑ i : Fin n, expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam +
      cLocal := by rfl
@[simp] theorem meanFieldGlobalElbo_apply (lam : EuclideanSpace ℝ (Fin K)) :
    meanFieldGlobalElbo ζ aB expectedStat cLocal lam =
      ⟪ζ + ∑ i : Fin n, expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam + cLocal := by rfl
end MeanFieldElbo

/-- Measure-theoretic derivation of `meanFieldGlobalElbo` (`DPSGD_main.tex`, Eqs. 5–6). -/
theorem meanFieldElbo_measure_eq_meanFieldGlobalElbo {K n : ℕ} {B : Type*} [MeasurableSpace B]
    {Z : Fin n → Type*} [∀ i, MeasurableSpace (Z i)] (ν : Measure B)
    {hB : B → ℝ} {tB : B → EuclideanSpace ℝ (Fin K)} (aB : EuclideanSpace ℝ (Fin K) → ℝ)
    (qZ : ∀ i : Fin n, Measure (Z i)) [∀ i, IsProbabilityMeasure (qZ i)]
    {tXZ : ∀ i : Fin n, Z i → EuclideanSpace ℝ (Fin K)} (ζ lam : EuclideanSpace ℝ (Fin K))
    (cLocal : ℝ) (hh0 : ∀ β, 0 ≤ hB β) (hhm : Measurable hB) (ht : Measurable tB)
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB lam)]
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB ζ)]
    (hintB : Integrable tB (expFamMeasure ν hB tB aB lam))
    (hintZ : ∀ i : Fin n, Integrable (tXZ i) (qZ i))
    (hmean : ∫ β, tB β ∂(expFamMeasure ν hB tB aB lam) = gradient aB lam) :
    -(klDiv (expFamMeasure ν hB tB aB lam) (expFamMeasure ν hB tB aB ζ)).toReal +
        (∑ i : Fin n, ∫ p : B × Z i, ⟪tB p.1, tXZ i p.2⟫
          ∂((expFamMeasure ν hB tB aB lam).prod (qZ i))) + cLocal =
      meanFieldGlobalElbo ζ aB (fun i ↦ ∫ z, tXZ i z ∂(qZ i)) cLocal lam := by
  have hkl := toReal_klDiv_expFamMeasure ν aB lam ζ hh0 hhm ht hintB hmean
  have hprod : ∀ i : Fin n, (∫ p : B × Z i, ⟪tB p.1, tXZ i p.2⟫
        ∂((expFamMeasure ν hB tB aB lam).prod (qZ i))) =
      ⟪∫ z, tXZ i z ∂(qZ i), gradient aB lam⟫ := fun i ↦ by
    have hb : (∫ p : B × Z i, ⟪tB p.1, tXZ i p.2⟫ ∂((expFamMeasure ν hB tB aB lam).prod (qZ i))) =
        ⟪∫ x, tB x ∂(expFamMeasure ν hB tB aB lam), ∫ y, tXZ i y ∂(qZ i)⟫ :=
      integral_prod_bilin (innerSL ℝ) hintB (hintZ i)
    rw [hb, hmean, real_inner_comm]
  simp_rw [hkl, hprod, ← sum_inner, meanFieldGlobalElbo_apply, inner_sub_left, inner_add_left]; ring

/-- Local profile maximization (`DPSGD_main.tex`, Eqs. `\label{equ7}`–`\label{equ8}`). -/
theorem elbo_profile_eq_sSup {Λ Φ : Type*} (LJoint : Λ → Φ → ℝ) (φOpt : Λ → Φ)
    (hmax : ∀ lam φ, LJoint lam φ ≤ LJoint lam (φOpt lam)) (lam : Λ) :
    sSup (Set.range (LJoint lam)) = LJoint lam (φOpt lam) :=
  IsGreatest.csSup_eq ⟨⟨φOpt lam, rfl⟩, by rintro _ ⟨φ, rfl⟩; exact hmax lam φ⟩

/-! ### 3. Global coordinate update and natural gradient -/

section GlobalOptimality
variable {K n : ℕ} (ζ : EuclideanSpace ℝ (Fin K)) (expectedStat : Fin n → EuclideanSpace ℝ (Fin K))

/-- Optimal global variational parameter (`DPSGD_main.tex`, Eq. `\label{equ9}`, line 759). -/
noncomputable def sviOptimalGlobal : EuclideanSpace ℝ (Fin K) := ζ + ∑ i : Fin n, expectedStat i
theorem sviOptimalGlobal_def :
    sviOptimalGlobal (n := n) ζ = fun expectedStat ↦ ζ + ∑ i : Fin n, expectedStat i := by rfl
@[simp] theorem sviOptimalGlobal_apply :
    sviOptimalGlobal ζ expectedStat = ζ + ∑ i : Fin n, expectedStat i := by rfl

/-- Exact suboptimality gap of `meanFieldGlobalElbo` via `klDiv`. -/
theorem meanFieldGlobalElbo_optimal_sub_eq_klDiv {B : Type*} [MeasurableSpace B] (ν : Measure B)
    {hB : B → ℝ} {tB : B → EuclideanSpace ℝ (Fin K)} (aB : EuclideanSpace ℝ (Fin K) → ℝ)
    (cLocal : ℝ) (lam : EuclideanSpace ℝ (Fin K)) (hh0 : ∀ β, 0 ≤ hB β) (hhm : Measurable hB)
    (ht : Measurable tB) [IsProbabilityMeasure (expFamMeasure ν hB tB aB lam)]
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat))]
    (hint : Integrable tB (expFamMeasure ν hB tB aB lam))
    (hmean : ∫ β, tB β ∂(expFamMeasure ν hB tB aB lam) = gradient aB lam) :
    meanFieldGlobalElbo ζ aB expectedStat cLocal (sviOptimalGlobal ζ expectedStat) -
        meanFieldGlobalElbo ζ aB expectedStat cLocal lam =
      (klDiv (expFamMeasure ν hB tB aB lam)
        (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat))).toReal := by
  rw [toReal_klDiv_expFamMeasure ν aB lam (sviOptimalGlobal ζ expectedStat) hh0 hhm ht hint hmean]
  simp only [meanFieldGlobalElbo_apply, sviOptimalGlobal_apply, sub_self, inner_zero_left,
    inner_sub_left]; ring

/-- Global optimality of `sviOptimalGlobal` (`DPSGD_main.tex`, Eq. `\label{equ9}`). -/
theorem meanFieldGlobalElbo_le_optimal {B : Type*} [MeasurableSpace B] (ν : Measure B)
    {hB : B → ℝ} {tB : B → EuclideanSpace ℝ (Fin K)} (aB : EuclideanSpace ℝ (Fin K) → ℝ)
    (cLocal : ℝ) (lam : EuclideanSpace ℝ (Fin K)) (hh0 : ∀ β, 0 ≤ hB β) (hhm : Measurable hB)
    (ht : Measurable tB) [IsProbabilityMeasure (expFamMeasure ν hB tB aB lam)]
    [IsProbabilityMeasure (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat))]
    (hint : Integrable tB (expFamMeasure ν hB tB aB lam))
    (hmean : ∫ β, tB β ∂(expFamMeasure ν hB tB aB lam) = gradient aB lam) :
    meanFieldGlobalElbo ζ aB expectedStat cLocal lam ≤
      meanFieldGlobalElbo ζ aB expectedStat cLocal (sviOptimalGlobal ζ expectedStat) := by
  linarith [meanFieldGlobalElbo_optimal_sub_eq_klDiv ζ expectedStat ν aB cLocal lam
      hh0 hhm ht hint hmean,
    ENNReal.toReal_nonneg (a := klDiv (expFamMeasure ν hB tB aB lam)
      (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat)))]

/-- Natural gradient $\tilde\nabla_\lambda \mathcal{L}(\lambda) = \lambda^* - \lambda$. -/
noncomputable def sviNaturalGrad (lam : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  sviOptimalGlobal ζ expectedStat - lam
theorem sviNaturalGrad_def :
    sviNaturalGrad ζ expectedStat = fun lam ↦ sviOptimalGlobal ζ expectedStat - lam := by rfl
@[simp] theorem sviNaturalGrad_apply (lam : EuclideanSpace ℝ (Fin K)) :
    sviNaturalGrad ζ expectedStat lam = sviOptimalGlobal ζ expectedStat - lam := by rfl
theorem sviNaturalGrad_optimal :
    sviNaturalGrad ζ expectedStat (sviOptimalGlobal ζ expectedStat) = 0 := by simp

theorem sviNaturalGrad_eq_zero_iff (lam : EuclideanSpace ℝ (Fin K)) :
    sviNaturalGrad ζ expectedStat lam = 0 ↔ lam = sviOptimalGlobal ζ expectedStat := by
  rw [sviNaturalGrad_apply, sub_eq_zero, eq_comm]

/-- Fréchet derivative of `meanFieldGlobalElbo` (`DPSGD_main.tex`, lines 757–760). -/
theorem hasFDerivAt_meanFieldGlobalElbo {aB : EuclideanSpace ℝ (Fin K) → ℝ} (cLocal : ℝ)
    {lam : EuclideanSpace ℝ (Fin K)} {H : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)}
    (ha : DifferentiableAt ℝ aB lam) (hH : HasFDerivAt (gradient aB) H lam)
    (hSymm : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) :
    HasFDerivAt (meanFieldGlobalElbo ζ aB expectedStat cLocal)
      (innerSL ℝ (H (sviNaturalGrad ζ expectedStat lam))) lam := by
  have ha' : HasFDerivAt aB (innerSL ℝ (gradient aB lam)) lam :=
    hasGradientAt_iff_hasFDerivAt.mp ha.hasGradientAt
  have hsub : HasFDerivAt (fun μ ↦ ζ + ∑ i : Fin n, expectedStat i - μ)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) lam := by
    simpa using (hasFDerivAt_const (ζ + ∑ i : Fin n, expectedStat i) lam).fun_sub
      (hasFDerivAt_id lam)
  refine ((((hsub.inner ℝ hH).fun_sub (hasFDerivAt_const (aB ζ) lam)).fun_add ha').fun_add
      (hasFDerivAt_const cLocal lam)).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, zero_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, neg_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, sviNaturalGrad_apply, sviOptimalGlobal_apply]
  have hcomm : ⟪-v, gradient aB lam⟫ = -⟪gradient aB lam, v⟫ := by
    rw [inner_neg_left, real_inner_comm]
  linarith [hSymm (ζ + ∑ i : Fin n, expectedStat i - lam) v]

/-- Premultiplying $\nabla\mathcal{L}$ by $H^{-1}$ yields `sviNaturalGrad`. -/
theorem naturalGrad_meanFieldGlobalElbo {aB : EuclideanSpace ℝ (Fin K) → ℝ} (cLocal : ℝ)
    {lam : EuclideanSpace ℝ (Fin K)} (H : EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K))
    (ha : DifferentiableAt ℝ aB lam)
    (hH : HasFDerivAt (gradient aB) (H : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
      lam) (hSymm : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) :
    H.symm (gradient (meanFieldGlobalElbo ζ aB expectedStat cLocal) lam) =
      sviNaturalGrad ζ expectedStat lam := by
  rw [(hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_meanFieldGlobalElbo ζ expectedStat cLocal ha hH hSymm)).gradient]
  exact H.symm_apply_apply _
end GlobalOptimality

/-! ### 4. Stochastic and minibatch SVI unbiasedness and DPSVI-to-DPSGD reduction -/

section StochasticVariationalInference
variable {K n numBatches G : ℕ}

/-- Contiguous minibatch index embedding (`DPSGD_main.tex`, line 785). -/
def sviBatchIdx (hn : n = numBatches * G) (g : Fin numBatches) (r : Fin G) : Fin n :=
  ⟨g.1 * G + r.1, hn ▸ by nlinarith [r.2, Nat.succ_le_of_lt g.2]⟩
@[simp] theorem sviBatchIdx_val (hn : n = numBatches * G) (g : Fin numBatches) (r : Fin G) :
    (sviBatchIdx hn g r).1 = g.1 * G + r.1 := by rfl

private lemma sviBatchIdx_mul_one (i : Fin n) : sviBatchIdx (Nat.mul_one n).symm i 0 = i := by
  ext; simp

private def sviBatchEquiv (hn : n = numBatches * G) (hG : 0 < G) :
    Fin numBatches × Fin G ≃ Fin n where
  toFun p := sviBatchIdx hn p.1 p.2
  invFun i := (⟨i.1 / G, (Nat.div_lt_iff_lt_mul hG).mpr (hn ▸ i.2)⟩, ⟨i.1 % G, Nat.mod_lt _ hG⟩)
  left_inv := fun ⟨g, r⟩ ↦ by
    ext <;> dsimp only
    · rw [sviBatchIdx_val, mul_comm g.1 G, Nat.mul_add_div hG, Nat.div_eq_of_lt r.2, add_zero]
    · rw [sviBatchIdx_val, mul_comm g.1 G, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  right_inv i := by ext; dsimp only; rw [sviBatchIdx_val, mul_comm _ G, Nat.div_add_mod]

theorem sum_sviBatchIdx {M : Type*} [AddCommMonoid M] (hn : n = numBatches * G) (hG : 0 < G)
    (ψ : Fin n → M) :
    (∑ g : Fin numBatches, ∑ r : Fin G, ψ (sviBatchIdx hn g r)) = ∑ i : Fin n, ψ i := by
  rw [← Fintype.sum_prod_type fun p ↦ ψ (sviBatchIdx hn p.1 p.2)]
  exact Equiv.sum_comp (sviBatchEquiv hn hG) ψ

section Estimators
variable (hn : n = numBatches * G) (ζ : EuclideanSpace ℝ (Fin K))
  (aB : EuclideanSpace ℝ (Fin K) → ℝ) (expectedStat : Fin n → EuclideanSpace ℝ (Fin K))
  (cLocalVec : Fin n → ℝ)

/-- Single-sample noisy ELBO (`DPSGD_main.tex`, Eq. `\label{equ10}`, line 765). -/
noncomputable def sviSampleElbo (i : Fin n) (lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ⟪ζ + (n : ℝ) • expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam + (n : ℝ) * cLocalVec i
theorem sviSampleElbo_def (i : Fin n) : sviSampleElbo ζ aB expectedStat cLocalVec i = fun lam ↦
    ⟪ζ + (n : ℝ) • expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam +
      (n : ℝ) * cLocalVec i := by rfl
@[simp] theorem sviSampleElbo_apply (i : Fin n) (lam : EuclideanSpace ℝ (Fin K)) :
    sviSampleElbo ζ aB expectedStat cLocalVec i lam =
      ⟪ζ + (n : ℝ) • expectedStat i - lam, gradient aB lam⟫ - aB ζ + aB lam +
        (n : ℝ) * cLocalVec i := by rfl

/-- Minibatch noisy ELBO (`DPSGD_main.tex`, Eq. `\label{Intro_eq2}`, line 783). -/
noncomputable def sviBatchElbo (g : Fin numBatches) (lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ⟪ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r) - lam,
      gradient aB lam⟫ -
    aB ζ + aB lam + ((n : ℝ) / (G : ℝ)) * ∑ r : Fin G, cLocalVec (sviBatchIdx hn g r)
theorem sviBatchElbo_def (g : Fin numBatches) : sviBatchElbo hn ζ aB expectedStat cLocalVec g =
    fun lam ↦ ⟪ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r) - lam,
      gradient aB lam⟫ - aB ζ + aB lam +
        ((n : ℝ) / (G : ℝ)) * ∑ r : Fin G, cLocalVec (sviBatchIdx hn g r) := by rfl
@[simp] theorem sviBatchElbo_apply (g : Fin numBatches) (lam : EuclideanSpace ℝ (Fin K)) :
    sviBatchElbo hn ζ aB expectedStat cLocalVec g lam =
      ⟪ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r) - lam,
        gradient aB lam⟫ - aB ζ + aB lam +
          ((n : ℝ) / (G : ℝ)) * ∑ r : Fin G, cLocalVec (sviBatchIdx hn g r) := by rfl

/-- Minibatch noisy target (`DPSGD_main.tex`, Eq. `\label{equ14}`, line 788). -/
noncomputable def sviBatchTarget (g : Fin numBatches) : EuclideanSpace ℝ (Fin K) :=
  ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r)
theorem sviBatchTarget_def : sviBatchTarget hn ζ expectedStat =
    fun g ↦ ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r) := by rfl
@[simp] theorem sviBatchTarget_apply (g : Fin numBatches) : sviBatchTarget hn ζ expectedStat g =
    ζ + ((n : ℝ) / (G : ℝ)) • ∑ r : Fin G, expectedStat (sviBatchIdx hn g r) := by rfl

theorem sviBatchElbo_unbiased (hB : 0 < numBatches) (hG : 0 < G) (lam : EuclideanSpace ℝ (Fin K)) :
    (numBatches : ℝ)⁻¹ * ∑ g : Fin numBatches, sviBatchElbo hn ζ aB expectedStat cLocalVec g lam =
      meanFieldGlobalElbo ζ aB expectedStat (∑ i : Fin n, cLocalVec i) lam := by
  have hBR : (numBatches : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hdiv : (n : ℝ) / (G : ℝ) = numBatches := by
    rw [hn, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hG.ne')]
  have hterm (g : Fin numBatches) : sviBatchElbo hn ζ aB expectedStat cLocalVec g lam =
      (⟪ζ - lam, gradient aB lam⟫ - aB ζ + aB lam) +
        (numBatches : ℝ) * ⟪∑ r : Fin G, expectedStat (sviBatchIdx hn g r), gradient aB lam⟫ +
        (numBatches : ℝ) * ∑ r : Fin G, cLocalVec (sviBatchIdx hn g r) := by
    simp only [sviBatchElbo_apply, hdiv, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, sum_sviBatchIdx hn hG]
  rw [meanFieldGlobalElbo_apply]; simp only [inner_sub_left, inner_add_left]; field_simp [hBR]; ring

theorem sviBatchTarget_unbiased (hB : 0 < numBatches) (hG : 0 < G) :
    (numBatches : ℝ)⁻¹ • ∑ g : Fin numBatches, sviBatchTarget hn ζ expectedStat g =
      sviOptimalGlobal ζ expectedStat := by
  have hBR : (numBatches : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hdiv : (n : ℝ) / (G : ℝ) = numBatches := by
    rw [hn, Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hG.ne')]
  simp_rw [sviBatchTarget_apply, hdiv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sum_sviBatchIdx hn hG]
  rw [smul_add, smul_smul, inv_mul_cancel₀ hBR, one_smul, smul_smul, inv_mul_cancel₀ hBR,
    one_smul, sviOptimalGlobal_apply]

theorem sviSampleElbo_unbiased (hnPos : 0 < n) (lam : EuclideanSpace ℝ (Fin K)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, sviSampleElbo ζ aB expectedStat cLocalVec i lam =
      meanFieldGlobalElbo ζ aB expectedStat (∑ i : Fin n, cLocalVec i) lam := by
  have h1 (i : Fin n) : sviSampleElbo ζ aB expectedStat cLocalVec i lam =
      sviBatchElbo (Nat.mul_one n).symm ζ aB expectedStat cLocalVec i lam := by
    simp [sviBatchIdx_mul_one]
  simp_rw [h1]; exact sviBatchElbo_unbiased (Nat.mul_one n).symm _ _ _ _ hnPos Nat.one_pos _
end Estimators

section SingleSampleAndRM
variable (ζ : EuclideanSpace ℝ (Fin K)) (n : ℕ)
  (expectedStat : Fin n → EuclideanSpace ℝ (Fin K))
  (expectedStatMap : Fin n → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))

/-- Single-sample noisy target (`DPSGD_main.tex`, Eq. `\label{equ12}`, line 773). -/
noncomputable def sviSampleTarget (i : Fin n) : EuclideanSpace ℝ (Fin K) :=
  ζ + (n : ℝ) • expectedStat i
theorem sviSampleTarget_def :
    sviSampleTarget ζ n expectedStat = fun i ↦ ζ + (n : ℝ) • expectedStat i := by rfl
@[simp] theorem sviSampleTarget_apply (i : Fin n) :
    sviSampleTarget ζ n expectedStat i = ζ + (n : ℝ) • expectedStat i := by rfl

theorem sviSampleTarget_unbiased (hn : 0 < n) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, sviSampleTarget ζ n expectedStat i =
      sviOptimalGlobal ζ expectedStat := by
  have h1 (i : Fin n) : sviSampleTarget ζ n expectedStat i =
      sviBatchTarget (Nat.mul_one n).symm ζ expectedStat i := by simp [sviBatchIdx_mul_one]
  simp_rw [h1]; exact sviBatchTarget_unbiased (Nat.mul_one n).symm _ _ hn Nat.one_pos

/-- Single-sample negative stochastic natural gradient (`DPSGD_main.tex`, line 790 with $G = 1$). -/
noncomputable def dpsviStochGrad (i : Fin n) (lam : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) := -(sviSampleTarget ζ n (fun j ↦ expectedStatMap j lam) i - lam)
theorem dpsviStochGrad_def (i : Fin n) : dpsviStochGrad ζ n expectedStatMap i =
    fun lam ↦ -(sviSampleTarget ζ n (fun j ↦ expectedStatMap j lam) i - lam) := by rfl
@[simp] theorem dpsviStochGrad_apply (i : Fin n) (lam : EuclideanSpace ℝ (Fin K)) :
    dpsviStochGrad ζ n expectedStatMap i lam =
      -(sviSampleTarget ζ n (fun j ↦ expectedStatMap j lam) i - lam) := by rfl
end SingleSampleAndRM

/-- Robbins–Monro stochastic variational update (`DPSGD_main.tex`, Eq. `\label{equ13}`). -/
noncomputable def sviRobbinsMonroStep (ρt : ℝ) (lam lamHat : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) := (1 - ρt) • lam + ρt • lamHat
theorem sviRobbinsMonroStep_def (ρt : ℝ) :
    sviRobbinsMonroStep (K := K) ρt = fun lam lamHat ↦ (1 - ρt) • lam + ρt • lamHat := by rfl
@[simp] theorem sviRobbinsMonroStep_apply (ρt : ℝ) (lam lamHat : EuclideanSpace ℝ (Fin K)) :
    sviRobbinsMonroStep ρt lam lamHat = (1 - ρt) • lam + ρt • lamHat := by rfl
theorem sviRobbinsMonroStep_eq_sub_neg_natGrad (ρt : ℝ) (lam lamHat : EuclideanSpace ℝ (Fin K)) :
    sviRobbinsMonroStep ρt lam lamHat = lam - ρt • (-(lamHat - lam)) := by
  rw [sviRobbinsMonroStep_apply, sub_smul, one_smul, smul_neg, sub_neg_eq_add, smul_sub]; abel

section DPSVIReduction
variable (hn : n = numBatches * G) (ζ : EuclideanSpace ℝ (Fin K))
  (expectedStatMap : Fin n → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))

/-- Minibatch negative stochastic natural gradient (`DPSGD_main.tex`, Algorithm `\label{alg32}`). -/
noncomputable def dpsviBatchStochGrad (g : Fin numBatches) (lam : EuclideanSpace ℝ (Fin K)) :
    EuclideanSpace ℝ (Fin K) := -(sviBatchTarget hn ζ (fun j ↦ expectedStatMap j lam) g - lam)
theorem dpsviBatchStochGrad_def (g : Fin numBatches) : dpsviBatchStochGrad hn ζ expectedStatMap g =
    fun lam ↦ -(sviBatchTarget hn ζ (fun j ↦ expectedStatMap j lam) g - lam) := by rfl
@[simp] theorem dpsviBatchStochGrad_apply (g : Fin numBatches) (lam : EuclideanSpace ℝ (Fin K)) :
    dpsviBatchStochGrad hn ζ expectedStatMap g lam =
      -(sviBatchTarget hn ζ (fun j ↦ expectedStatMap j lam) g - lam) := by rfl

theorem dpsviBatchStochGrad_unbiased (hB : 0 < numBatches) (hG : 0 < G)
    (lam : EuclideanSpace ℝ (Fin K)) :
    (numBatches : ℝ)⁻¹ • ∑ g : Fin numBatches, dpsviBatchStochGrad hn ζ expectedStatMap g lam =
      -sviNaturalGrad ζ (fun j ↦ expectedStatMap j lam) lam := by
  have hBR : (numBatches : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  simp_rw [dpsviBatchStochGrad_apply, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_neg, smul_sub, sviBatchTarget_unbiased hn _ _ hB hG, smul_smul, inv_mul_cancel₀ hBR,
    one_smul, sviNaturalGrad_apply]

theorem dpsviStochGrad_unbiased (hnPos : 0 < n) (lam : EuclideanSpace ℝ (Fin K)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, dpsviStochGrad ζ n expectedStatMap i lam =
      -sviNaturalGrad ζ (fun j ↦ expectedStatMap j lam) lam := by
  have h1 (i : Fin n) : dpsviStochGrad ζ n expectedStatMap i lam =
      dpsviBatchStochGrad (Nat.mul_one n).symm ζ expectedStatMap i lam := by
    simp [sviBatchIdx_mul_one]
  simp_rw [h1]; exact dpsviBatchStochGrad_unbiased (Nat.mul_one n).symm _ _ hnPos Nat.one_pos _

/-- Worker inner-loop DPSVI step (`DPSGD_main.tex`, Algorithm `\label{alg32}`). -/
theorem localWriteFieldSeq_dpsvi_succ
    (η : ℝ) (a : ℕ → ℕ) (P : ℕ → ℕ → Matrix (Fin K) (Fin K) ℝ) (S : ℕ → Matrix (Fin K) (Fin K) ℝ)
    (idx : ℕ → Fin numBatches) (u₀ : EuclideanSpace ℝ (Fin K)) (b : ℕ) :
    localWriteFieldSeq (dpsviBatchStochGrad hn ζ expectedStatMap) η a P S idx u₀ (b + 1) =
      localWriteFieldSeq (dpsviBatchStochGrad hn ζ expectedStatMap) η a P S idx u₀ b -
        η • Matrix.toEuclideanLin (S b)
          (dpsviBatchStochGrad hn ζ expectedStatMap (idx b)
            (localReadFieldSeq (dpsviBatchStochGrad hn ζ expectedStatMap) η a P S idx u₀ b)) :=
  localWriteFieldSeq_succ _ η a P S idx u₀ b

/-- Master-worker DPSVI increment (`DPSGD_main.tex`, Algorithms `\label{alg31}`–`\label{alg32}`). -/
theorem dpsgdMasterFieldSeq_dpsvi_succ_sub {Ω : Type*} {M : ℕ}
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin numBatches) (v₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) (ω : Ω) :
    dpsgdMasterFieldSeq (dpsviBatchStochGrad hn ζ expectedStatMap)
          ρ η tildeB a τ readMask writeMask idx v₀ (t + 1) ω -
        dpsgdMasterFieldSeq (dpsviBatchStochGrad hn ζ expectedStatMap)
          ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      -(η * ρ t) • ∑ m : Fin M, ∑ b ∈ Finset.range tildeB,
        Matrix.toEuclideanLin (writeMask t m b ω) (dpsviBatchStochGrad hn ζ expectedStatMap
          (idx t m b ω) (dpsgdWorkerReadField (dpsviBatchStochGrad hn ζ expectedStatMap)
            ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) :=
  dpsgdMasterFieldSeq_succ_sub _ ρ η tildeB a τ readMask writeMask idx v₀ t ω
end DPSVIReduction

/-- Quadratic surrogate potential $\frac{1}{2}\|\lambda - \hat\lambda\|^2$. -/
noncomputable def dpsviQuadSurrogate (target lam : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (1 / 2 : ℝ) * ‖lam - target‖ ^ 2
theorem dpsviQuadSurrogate_def (target : EuclideanSpace ℝ (Fin K)) :
    dpsviQuadSurrogate target = fun lam ↦ (1 / 2 : ℝ) * ‖lam - target‖ ^ 2 := by rfl
@[simp] theorem dpsviQuadSurrogate_apply (target lam : EuclideanSpace ℝ (Fin K)) :
    dpsviQuadSurrogate target lam = (1 / 2 : ℝ) * ‖lam - target‖ ^ 2 := by rfl

theorem gradient_dpsviQuadSurrogate (target lam : EuclideanSpace ℝ (Fin K)) :
    gradient (dpsviQuadSurrogate target) lam = -(target - lam) := by
  have hrew : dpsviQuadSurrogate target = fun μ ↦ (1 / 2 : ℝ) • ⟪μ - target, μ - target⟫ := by
    ext μ; rw [dpsviQuadSurrogate_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hsub : HasFDerivAt (fun μ ↦ μ - target)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin K))) lam := by
    simpa using (hasFDerivAt_id lam).fun_sub (hasFDerivAt_const target lam)
  have hf : HasFDerivAt (dpsviQuadSurrogate target) (innerSL ℝ (-(target - lam))) lam := by
    rw [hrew]; refine ((hsub.inner ℝ hsub).const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, neg_sub]
    rw [real_inner_comm (lam - target) v]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

theorem gradient_dpsviQuadSurrogate_batch (hn : n = numBatches * G)
    (ζ : EuclideanSpace ℝ (Fin K)) (expectedStat : Fin n → EuclideanSpace ℝ (Fin K))
    (g : Fin numBatches) (lam : EuclideanSpace ℝ (Fin K)) :
    gradient (dpsviQuadSurrogate (sviBatchTarget hn ζ expectedStat g)) lam =
      dpsviBatchStochGrad hn ζ (fun j _ ↦ expectedStat j) g lam := by
  rw [gradient_dpsviQuadSurrogate, dpsviBatchStochGrad_apply]

/-- When local sufficient statistics are fixed across a round, the DPSVI master process agrees
with `dpsgdMasterSeq` applied to the Euclidean quadratic surrogates `dpsviQuadSurrogate`. -/
theorem dpsgdMasterFieldSeq_dpsvi_constStat_eq_dpsgdMasterSeq {Ω : Type*} {M : ℕ}
    (hn : n = numBatches * G) (ζ : EuclideanSpace ℝ (Fin K))
    (expectedStat : Fin n → EuclideanSpace ℝ (Fin K))
    (ρ : ℕ → ℝ) (η : ℝ) (tildeB : ℕ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin K) (Fin K) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin numBatches) (v₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) (ω : Ω) :
    dpsgdMasterFieldSeq (dpsviBatchStochGrad hn ζ (fun j _ ↦ expectedStat j))
        ρ η tildeB a τ readMask writeMask idx v₀ t ω =
      dpsgdMasterSeq (fun g ↦ dpsviQuadSurrogate (sviBatchTarget hn ζ expectedStat g))
        ρ η tildeB a τ readMask writeMask idx v₀ t ω := by
  rw [dpsgdMasterSeq_eq_dpsgdMasterFieldSeq]
  exact dpsgdMasterFieldSeq_congr
    (fun g lam ↦ (gradient_dpsviQuadSurrogate_batch hn ζ expectedStat g lam).symm)
    ρ η tildeB a τ readMask writeMask idx v₀ t ω
end StochasticVariationalInference

/-! ### 5. Non-degenerate intended-domain exponential-family witness (`K = 2, n = 2`) -/

section Witness
private noncomputable def basisVec2 (k : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j ↦ if j = k then (1 : ℝ) else 0
private noncomputable def bernoulli2Stat (b : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  (if b.1 then (1 : ℝ) else 0) • basisVec2 0 + (if b.2 then (1 : ℝ) else 0) • basisVec2 1
private noncomputable def bernoulli2LogNorm (lam : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (1 + Real.exp ⟪basisVec2 0, lam⟫) + Real.log (1 + Real.exp ⟪basisVec2 1, lam⟫)
private noncomputable abbrev bernoulli2Meas (lam : EuclideanSpace ℝ (Fin 2)) :=
  expFamMeasure Measure.count (fun _ ↦ 1) bernoulli2Stat bernoulli2LogNorm lam

private lemma hasFDerivAt_log_one_add_exp_coord (k : Fin 2) (lam : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun μ ↦ Real.log (1 + Real.exp ⟪basisVec2 k, μ⟫))
      (innerSL ℝ ((Real.exp ⟪basisVec2 k, lam⟫ / (1 + Real.exp ⟪basisVec2 k, lam⟫)) • basisVec2 k))
      lam := by
  have hexp : HasFDerivAt (fun μ ↦ 1 + Real.exp ⟪basisVec2 k, μ⟫)
      (Real.exp ⟪basisVec2 k, lam⟫ • innerSL ℝ (basisVec2 k)) lam := by
    simpa using (hasFDerivAt_const (1 : ℝ) lam).fun_add ((Real.hasDerivAt_exp
      ⟪basisVec2 k, lam⟫).comp_hasFDerivAt lam (innerSL ℝ (basisVec2 k)).hasFDerivAt)
  refine ((Real.hasDerivAt_log (by positivity)).comp_hasFDerivAt lam hexp).congr_fderiv ?_
  ext v; simp [innerSL_apply_apply, div_eq_inv_mul, mul_assoc]

private lemma gradient_bernoulli2LogNorm (lam : EuclideanSpace ℝ (Fin 2)) :
    gradient bernoulli2LogNorm lam =
      (Real.exp ⟪basisVec2 0, lam⟫ / (1 + Real.exp ⟪basisVec2 0, lam⟫)) • basisVec2 0 +
        (Real.exp ⟪basisVec2 1, lam⟫ / (1 + Real.exp ⟪basisVec2 1, lam⟫)) • basisVec2 1 := by
  have hf := (hasFDerivAt_log_one_add_exp_coord 0 lam).fun_add
    (hasFDerivAt_log_one_add_exp_coord 1 lam)
  rw [← map_add] at hf; exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma bernoulli2_isProb (lam : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (bernoulli2Meas lam) := by
  refine isProbabilityMeasure_expFamMeasure Measure.count (fun _ ↦ zero_le_one)
    Integrable.of_finite ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.count_singleton, ENNReal.toReal_one, one_smul, one_mul, measureReal_def,
    Fintype.sum_prod_type, Fintype.sum_bool, bernoulli2Stat, bernoulli2LogNorm]
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simp only [↓reduceIte, Bool.false_eq_true, one_smul, zero_smul, add_zero, zero_add,
    inner_add_right, inner_zero_right, Real.exp_zero, Real.exp_add,
    real_inner_comm (basisVec2 0) lam, real_inner_comm (basisVec2 1) lam]; ring

private lemma bernoulli2_mean_eq_gradient (lam : EuclideanSpace ℝ (Fin 2)) :
    (∫ b : Bool × Bool, bernoulli2Stat b ∂bernoulli2Meas lam) = gradient bernoulli2LogNorm lam := by
  have hpos0 : 0 < 1 + Real.exp ⟪basisVec2 0, lam⟫ := by positivity
  have hpos1 : 0 < 1 + Real.exp ⟪basisVec2 1, lam⟫ := by positivity
  have hd : ∀ b : Bool × Bool, expFamDensity (fun _ ↦ 1) bernoulli2Stat bernoulli2LogNorm lam b =
      Real.exp ⟪lam, bernoulli2Stat b⟫ /
        ((1 + Real.exp ⟪basisVec2 0, lam⟫) * (1 + Real.exp ⟪basisVec2 1, lam⟫)) := fun b ↦ by
    rw [expFamDensity_apply, one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      bernoulli2LogNorm, Real.exp_add, Real.exp_log hpos0, Real.exp_log hpos1, div_eq_mul_inv]
  rw [bernoulli2Meas, expFamMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (measurable_of_finite _).aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype Integrable.of_finite, gradient_bernoulli2LogNorm]
  simp_rw [ENNReal.toReal_ofReal (expFamDensity_nonneg _ _ (fun _ ↦ zero_le_one) lam _)]
  simp only [Measure.count_singleton, ENNReal.toReal_one, one_smul, measureReal_def, hd,
    Fintype.sum_prod_type, Fintype.sum_bool]
  ext k; fin_cases k <;>
    · simp only [bernoulli2Stat, basisVec2, ↓reduceIte, Bool.false_eq_true, one_smul, zero_smul,
        add_zero, zero_add, smul_zero, inner_add_right, inner_zero_right, Real.exp_zero,
        Real.exp_add, real_inner_comm (WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
          lam, real_inner_comm (WithLp.toLp 2 fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) lam,
        PiLp.add_apply, PiLp.smul_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        smul_eq_mul, mul_one, mul_zero]
      field_simp [hpos0.ne', hpos1.ne']; ring

/-- Concrete non-degenerate $K = 2, n = 2$ exponential-family witness instantiating `expFamMeasure`,
`klDiv`, and strict global optimality of `sviOptimalGlobal`. -/
theorem exists_dpsvi_expFam_witness :
    ∃ (ν : Measure (Bool × Bool)) (hB : Bool × Bool → ℝ)
      (tB : Bool × Bool → EuclideanSpace ℝ (Fin 2)) (aB : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ζ : EuclideanSpace ℝ (Fin 2)) (expectedStat : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (lam₀ : EuclideanSpace ℝ (Fin 2)), (∀ b, 0 ≤ hB b) ∧ Measurable hB ∧ Measurable tB ∧
      (∀ lam, IsProbabilityMeasure (expFamMeasure ν hB tB aB lam) ∧
        Integrable tB (expFamMeasure ν hB tB aB lam) ∧
        (∫ b, tB b ∂expFamMeasure ν hB tB aB lam) = gradient aB lam ∧
        meanFieldGlobalElbo ζ aB expectedStat 0 (sviOptimalGlobal ζ expectedStat) -
            meanFieldGlobalElbo ζ aB expectedStat 0 lam =
          (klDiv (expFamMeasure ν hB tB aB lam)
            (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat))).toReal ∧
        meanFieldGlobalElbo ζ aB expectedStat 0 lam ≤
          meanFieldGlobalElbo ζ aB expectedStat 0 (sviOptimalGlobal ζ expectedStat)) ∧
      0 < (klDiv (expFamMeasure ν hB tB aB lam₀)
          (expFamMeasure ν hB tB aB (sviOptimalGlobal ζ expectedStat))).toReal ∧
      meanFieldGlobalElbo ζ aB expectedStat 0 lam₀ <
        meanFieldGlobalElbo ζ aB expectedStat 0 (sviOptimalGlobal ζ expectedStat) := by
  let ζ : EuclideanSpace ℝ (Fin 2) := basisVec2 0 + basisVec2 1
  let expectedStat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then basisVec2 0 else basisVec2 1
  set lamStar := sviOptimalGlobal ζ expectedStat; have := bernoulli2_isProb lamStar
  have hgap : ∀ lam, meanFieldGlobalElbo ζ bernoulli2LogNorm expectedStat 0 lamStar -
      meanFieldGlobalElbo ζ bernoulli2LogNorm expectedStat 0 lam =
        (klDiv (bernoulli2Meas lam) (bernoulli2Meas lamStar)).toReal := fun lam ↦ by
    have := bernoulli2_isProb lam
    exact meanFieldGlobalElbo_optimal_sub_eq_klDiv ζ expectedStat Measure.count bernoulli2LogNorm 0
      lam (fun _ ↦ zero_le_one) measurable_const (measurable_of_finite _) Integrable.of_finite
      (bernoulli2_mean_eq_gradient lam)
  refine ⟨Measure.count, fun _ ↦ 1, bernoulli2Stat, bernoulli2LogNorm, ζ, expectedStat, 0,
    fun _ ↦ zero_le_one, measurable_const, measurable_of_finite _, fun lam ↦ ?_, ?_⟩
  · have := bernoulli2_isProb lam
    exact ⟨inferInstance, Integrable.of_finite, bernoulli2_mean_eq_gradient lam, hgap lam,
      by linarith [hgap lam, ENNReal.toReal_nonneg (a := klDiv (bernoulli2Meas lam)
        (bernoulli2Meas lamStar))]⟩
  · have := bernoulli2_isProb 0
    have hkl := toReal_klDiv_expFamMeasure Measure.count bernoulli2LogNorm 0 lamStar
      (fun _ ↦ zero_le_one) measurable_const (measurable_of_finite _) Integrable.of_finite
      (bernoulli2_mean_eq_gradient 0)
    have hexp2 : 2 * Real.exp 1 < 1 + Real.exp 2 := by
      have := sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by norm_num [← Real.exp_add]
      nlinarith
    have hlog := Real.log_lt_log (by positivity) hexp2
    rw [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at hlog
    have hval : ⟪(0 : EuclideanSpace ℝ (Fin 2)) - lamStar, gradient bernoulli2LogNorm 0⟫ -
        bernoulli2LogNorm 0 + bernoulli2LogNorm lamStar =
        -2 - 2 * Real.log 2 + 2 * Real.log (1 + Real.exp 2) := by
      simp [gradient_bernoulli2LogNorm, bernoulli2LogNorm, lamStar, sviOptimalGlobal_apply, ζ,
        expectedStat, Fin.sum_univ_two, basisVec2, PiLp.inner_apply]; norm_num; ring
    exact ⟨by linarith, by linarith [hgap 0]⟩
end Witness

end Papers.arxiv_2210_02882
