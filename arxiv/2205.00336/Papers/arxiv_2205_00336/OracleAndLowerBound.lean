module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.ConcentrationAndRademacher
public import Papers.arxiv_2205_00336.MaximalAndMoments
public import Papers.arxiv_2205_00336.OracleAndRisk

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Separable-Oracle Optimality and Universal Excess-Risk Lower Bound over `classC0`

Proves Robbins's separable-oracle optimality (`\eqref{oracle}`) and a universal $n^{-1/2}$-scale
lower bound on `seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ)` for arbitrary measurable
estimators taking values in `classC0` (hence also in `classD1` and `classD0`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_00336.seqRiskFixed_eq_oracleEst_add_sq`,
  `Papers.arxiv_2205_00336.oracleEst_minimizes_seqRiskFixed`: Pythagorean risk identity and
  separable-oracle optimality of `oracleEst`.
- `Papers.arxiv_2205_00336.integrable_oracleLoss_of_mem_classC0`,
  `Papers.arxiv_2205_00336.seqRisk_sub_oracleEst_lower_bound_of_mem_classC0`: $L^2$ envelope
  integrability and universal compound-regret lower bound over `classC0`.

## Source correspondence

Supports the excess-risk analyses in `paper.tex` (`\eqref{oracle}`,
`\\ref{thrm-pwl-rate}`, `\\ref{thrm-pwc-rate}`, `\\ref{corollary-pwc-rate}`) and
`supplement.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Separable-Oracle Optimality of `oracleEst` (`\eqref{oracle}`) -/

section OracleOptimality

lemma fin_univ_nonempty_pwl {n : ℕ} (hn : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma continuous_oracleEst_pwl {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) : Continuous (oracleEst σ θ) := by
  rw [show oracleEst σ θ = fun x ↦ (∑ i : Fin n, θ i * phiSigma σ (θ i - x)) /
      ∑ i : Fin n, phiSigma σ (θ i - x) from funext (oracleEst_apply σ θ)]
  refine Continuous.div ?_ ?_ fun x ↦
    (Finset.sum_pos (fun i _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty_pwl hn)).ne'
  · refine Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    exact (continuous_const.mul ((continuous_phiSigma σ).comp
      (continuous_const.sub continuous_id))).add ih
  · refine Finset.induction_on (Finset.univ : Finset (Fin n)) continuous_const fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    exact ((continuous_phiSigma σ).comp (continuous_const.sub continuous_id)).add ih

lemma oracleEst_abs_le_const {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |oracleEst σ θ y| ≤ M := by
  let M : ℝ := |sampleMin hn θ| + |sampleMax hn θ|
  refine ⟨M, by positivity, fun y ↦ ?_⟩
  have hmem := oracleEst_mem_Icc hσ hn θ y
  rw [abs_le]
  exact ⟨by linarith [hmem.1, neg_abs_le (sampleMin hn θ), abs_nonneg (sampleMax hn θ)],
    by linarith [hmem.2, le_abs_self (sampleMax hn θ), abs_nonneg (sampleMin hn θ)]⟩

/-- Orthogonality of the separable oracle residual $\theta_i - d^*(X_i)$ against any
square-integrable Borel function $g : \mathbb{R} \to \mathbb{R}$ averaged across coordinates
$i = 1, \dots, n$. -/
theorem oracleEst_orth_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_lp : ∀ i, MemLp (fun ω ↦ g (X i ω)) 2 P) :
    ∑ i : Fin n, ∫ ω, (θ i - oracleEst σ θ (X i ω)) * g (X i ω) ∂P = 0 := by
  obtain ⟨M, _, hM⟩ := oracleEst_abs_le_const hσ hn θ
  have hv : sigmaSq σ ≠ 0 := sigmaSq_ne_zero_iff.mpr hσ.ne'
  have hg_law_int : ∀ i : Fin n, Integrable g (gaussianReal (θ i) (sigmaSq σ)) := fun i ↦ by
    have hlp_map : MemLp g (2 : ℝ≥0∞) (Measure.map (X i) P) :=
      (memLp_map_measure_iff hg_meas.aestronglyMeasurable (hlaw i).aemeasurable).mpr (hg_lp i)
    rw [(hlaw i).map_eq] at hlp_map
    exact hlp_map.integrable one_le_two
  have hterm_int : ∀ i : Fin n,
      Integrable (fun y ↦ phiSigma σ (y - θ i) * ((θ i - oracleEst σ θ y) * g y)) volume := by
    intro i
    have hint_g : Integrable (fun y ↦ (|θ i| + M) * |g y|) (gaussianReal (θ i) (sigmaSq σ)) :=
      (hg_law_int i).abs.const_mul (|θ i| + M)
    have hint_prod : Integrable (fun y ↦ (θ i - oracleEst σ θ y) * g y)
        (gaussianReal (θ i) (sigmaSq σ)) := by
      refine hint_g.mono'
        (((measurable_const.sub (continuous_oracleEst_pwl hσ hn θ).measurable).mul
          hg_meas).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      linarith [abs_sub (θ i) (oracleEst σ θ y), hM y]
    have hpdf := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv).mp hint_prod
    refine hpdf.congr (ae_of_all _ fun y ↦ ?_)
    simp [phiSigma_def, gaussianPDFReal_def, coe_sigmaSq, smul_eq_mul]
  have hcomp : ∀ i : Fin n,
      ∫ ω, (θ i - oracleEst σ θ (X i ω)) * g (X i ω) ∂P =
        ∫ y, phiSigma σ (y - θ i) * ((θ i - oracleEst σ θ y) * g y) ∂volume := fun i ↦ by
    have hc := (hlaw i).integral_comp
      ((((measurable_const (a := θ i)).sub (continuous_oracleEst_pwl hσ hn θ).measurable).mul
        hg_meas).aestronglyMeasurable)
    change ∫ ω, (θ i - oracleEst σ θ (X i ω)) * g (X i ω) ∂P = _ at hc
    rw [hc, integral_gaussianReal_eq_integral_smul hv]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [phiSigma_def, gaussianPDFReal_def, coe_sigmaSq, smul_eq_mul]
  simp_rw [hcomp]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have hzero : (fun y : ℝ ↦ ∑ i : Fin n, phiSigma σ (y - θ i) * ((θ i - oracleEst σ θ y) * g y)) =
      fun _ ↦ 0 := by
    ext y
    have hden_pos : 0 < ∑ j : Fin n, phiSigma σ (y - θ j) :=
      Finset.sum_pos (fun j _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty_pwl hn)
    have hsym : ∀ j : Fin n, phiSigma σ (θ j - y) = phiSigma σ (y - θ j) := fun j ↦ by
      rw [← neg_sub y (θ j), phiSigma_neg]
    have hfactor : ∑ i : Fin n, phiSigma σ (y - θ i) * ((θ i - oracleEst σ θ y) * g y) =
        ((∑ i : Fin n, θ i * phiSigma σ (y - θ i)) -
          oracleEst σ θ y * (∑ i : Fin n, phiSigma σ (y - θ i))) * g y := by
      calc ∑ i : Fin n, phiSigma σ (y - θ i) * ((θ i - oracleEst σ θ y) * g y)
          = (∑ i : Fin n, (θ i * phiSigma σ (y - θ i) -
              oracleEst σ θ y * phiSigma σ (y - θ i))) * g y := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ((∑ i : Fin n, θ i * phiSigma σ (y - θ i)) -
              oracleEst σ θ y * (∑ i : Fin n, phiSigma σ (y - θ i))) * g y := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hfactor, oracleEst_apply]
    simp_rw [hsym]
    rw [div_mul_cancel₀ _ hden_pos.ne', sub_self, zero_mul]
  rw [hzero, integral_zero]

/-- Pythagorean risk identity for Robbins's separable oracle estimator `oracleEst`
(`\eqref{oracle}`): for every measurable rule $d$ with $d(X_i) \in L^2(P)$,
$$R(d; \theta) = R(d^*; \theta) + \frac{1}{n} \sum_{i=1}^n \mathbb{E}[(d^*(X_i) - d(X_i))^2].$$ -/
theorem seqRiskFixed_eq_oracleEst_add_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd_meas : Measurable d) (hd_lp : ∀ i, MemLp (fun ω ↦ d (X i ω)) 2 P) :
    seqRiskFixed P θ X d =
      seqRiskFixed P θ X (oracleEst σ θ) +
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (oracleEst σ θ (X i ω) - d (X i ω)) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := (hlaw ⟨0, hn⟩).isProbabilityMeasure
  obtain ⟨M, _, hM⟩ := oracleEst_abs_le_const hσ hn θ
  have horacle_lp : ∀ i : Fin n, MemLp (fun ω ↦ oracleEst σ θ (X i ω)) 2 P := fun i ↦
    (MemLp.of_bound ((continuous_oracleEst_pwl hσ hn θ).measurable.comp_aemeasurable
      (hlaw i).aemeasurable).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hM _))
  have hdiff_lp : ∀ i : Fin n, MemLp (fun ω ↦ oracleEst σ θ (X i ω) - d (X i ω)) 2 P := fun i ↦
    (horacle_lp i).sub (hd_lp i)
  have hres_lp : ∀ i : Fin n, MemLp (fun ω ↦ θ i - oracleEst σ θ (X i ω)) 2 P := fun i ↦
    (memLp_const (θ i)).sub (horacle_lp i)
  have h1_int : ∀ i : Fin n, Integrable (fun ω ↦ (θ i - oracleEst σ θ (X i ω)) ^ 2) P := fun i ↦
    (hres_lp i).integrable_sq
  have h2_int : ∀ i : Fin n,
      Integrable (fun ω ↦ 2 * ((θ i - oracleEst σ θ (X i ω)) *
        (oracleEst σ θ (X i ω) - d (X i ω)))) P := fun i ↦
    ((hres_lp i).integrable_mul (hdiff_lp i)).const_mul 2
  have h3_int : ∀ i : Fin n, Integrable (fun ω ↦ (oracleEst σ θ (X i ω) - d (X i ω)) ^ 2) P :=
    fun i ↦ (hdiff_lp i).integrable_sq
  have hexp : ∀ i : Fin n,
      ∫ ω, (θ i - d (X i ω)) ^ 2 ∂P =
        ∫ ω, (θ i - oracleEst σ θ (X i ω)) ^ 2 ∂P +
          2 * ∫ ω, (θ i - oracleEst σ θ (X i ω)) * (oracleEst σ θ (X i ω) - d (X i ω)) ∂P +
          ∫ ω, (oracleEst σ θ (X i ω) - d (X i ω)) ^ 2 ∂P := fun i ↦ by
    have hpt : (fun ω ↦ (θ i - d (X i ω)) ^ 2) =
        fun ω ↦ ((θ i - oracleEst σ θ (X i ω)) ^ 2 +
          2 * ((θ i - oracleEst σ θ (X i ω)) * (oracleEst σ θ (X i ω) - d (X i ω)))) +
          (oracleEst σ θ (X i ω) - d (X i ω)) ^ 2 := funext fun ω ↦ by ring
    have h12 := integral_add (h1_int i) (h2_int i)
    rw [hpt]
    exact (integral_add ((h1_int i).add (h2_int i)) (h3_int i)).trans
      (by dsimp only [Pi.add_apply]; rw [h12, integral_const_mul])
  have horth := oracleEst_orth_memLp hσ hn θ hlaw
    ((continuous_oracleEst_pwl hσ hn θ).measurable.sub hd_meas) hdiff_lp
  simp only [Pi.sub_apply] at horth
  rw [seqRiskFixed_def, seqRiskFixed_def]
  simp_rw [oracleLoss_def]
  have hint_tot : ∀ i : Fin n, Integrable (fun ω ↦ (θ i - d (X i ω)) ^ 2) P := fun i ↦
    ((h1_int i).add ((h2_int i).add (h3_int i))).congr (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.add_apply]; ring)
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_tot i,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h1_int i]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth, mul_zero, add_zero, mul_add]

/-- Separable-oracle optimality of `oracleEst` (`\eqref{oracle}`): for every measurable rule $d$
with $d(X_i) \in L^2(P)$, $R(d^*; \theta) \le R(d; \theta)$. -/
theorem oracleEst_minimizes_seqRiskFixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd_meas : Measurable d) (hd_lp : ∀ i, MemLp (fun ω ↦ d (X i ω)) 2 P) :
    seqRiskFixed P θ X (oracleEst σ θ) ≤ seqRiskFixed P θ X d := by
  rw [seqRiskFixed_eq_oracleEst_add_sq hσ hn θ hlaw hd_meas hd_lp]
  have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (oracleEst σ θ (X i ω) - d (X i ω)) ^ 2 ∂P :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

end OracleOptimality

/-! ### 2. $L^2$ Integrability and Universal Excess-Risk Lower Bound over `classC0` -/

section UniversalLowerBound

/-- Sample-maximum Gaussian noise envelope $\max_i |X_i(\omega) - \theta_i| + C_n + b$ bounding
$|d(t)|$ uniformly across $d \in \mathcal{C}_{0,n}$. -/
def noiseEnvelope {Ω : Type*} {n : ℕ} (hn : 0 < n) (b C_n : ℝ) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) + C_n + b

lemma noiseEnvelope_def {Ω : Type*} {n : ℕ} (hn : 0 < n) (b C_n : ℝ) (θ : Fin n → ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    noiseEnvelope hn b C_n θ X ω =
      Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) + C_n + b := rfl

lemma noiseEnvelope_nonneg {Ω : Type*} {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ noiseEnvelope hn b C_n θ X ω := by
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  have hsup : 0 ≤ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩))
  dsimp only [noiseEnvelope]; linarith

lemma abs_apply_le_noiseEnvelope_of_mem_classC0 {n : ℕ} (hn : 0 < n) {b C_n : ℝ}
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {x : Fin n → ℝ} {d : ℝ → ℝ}
    (hd : d ∈ classC0 hn b x) (t : ℝ) :
    |d t| ≤ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) + C_n + b := by
  let M := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) + C_n + b
  have hlo : -M ≤ sampleMin hn x - b := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty_pwl hn) x
    have hmin : sampleMin hn x = x i := hi
    have h1 := Finset.le_sup' (fun j ↦ |x j - θ j|) (Finset.mem_univ i)
    linarith [(abs_le.mp h1).1, (abs_le.mp (hθ i)).1]
  have hhi : sampleMax hn x + b ≤ M := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty_pwl hn) x
    have hmax : sampleMax hn x = x i := hi
    have h1 := Finset.le_sup' (fun j ↦ |x j - θ j|) (Finset.mem_univ i)
    linarith [(abs_le.mp h1).2, (abs_le.mp (hθ i)).2]
  exact abs_le.mpr ⟨hlo.trans (hd.1 t).1, (hd.1 t).2.trans hhi⟩

private lemma sup'_abs_sub_sq_eq_pwl {n : ℕ} (hn : 0 < n) (θ x : Fin n → ℝ) :
    (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|)) ^ 2 =
      Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ (x i - θ i) ^ 2) := by
  obtain ⟨i₀, hi₀, heq⟩ :=
    Finset.exists_mem_eq_sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [show Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |x i - θ i|) = |x i₀ - θ i₀|
      from heq, sq_abs]; exact Finset.le_sup' (fun i ↦ (x i - θ i) ^ 2) hi₀
  · rw [← sq_abs (x i - θ i)]; exact pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |x j - θ j|) (Finset.mem_univ i)) 2

private lemma memLp_sup'_abs_sub_pwl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    MemLp (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) 2 P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmeas : AEMeasurable
      (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) P := by
    rw [show (fun ω ↦ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) =
        fun ω ↦ ⨆ i : Fin n, |X i ω - θ i| from
      funext fun ω ↦ Finset.sup'_univ_eq_ciSup (fun i ↦ |X i ω - θ i|)]
    exact AEMeasurable.iSup fun i ↦
      continuous_abs.measurable.comp_aemeasurable ((hlaw i).aemeasurable.sub_const _)
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr (by
    rw [show (fun ω ↦ (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2) =
        fun ω ↦ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ (X i ω - θ i) ^ 2) from
      funext fun ω ↦ sup'_abs_sub_sq_eq_pwl hn θ (fun i ↦ X i ω)]
    exact integrable_sup'_sq_sub hn θ hlaw)

lemma memLp_noiseEnvelope_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} {n : ℕ} (hn : 0 < n) {b C_n : ℝ}
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    MemLp (noiseEnvelope hn b C_n θ X) 2 P :=
  ((memLp_sup'_abs_sub_pwl hn θ hlaw).add (memLp_const C_n)).add (memLp_const b)

lemma memLp_noiseEnvelope_sq_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (hn : 0 < n) {b C_n : ℝ}
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    MemLp (fun ω ↦ (noiseEnvelope hn b C_n θ X ω) ^ 2) 2 P := by
  have hM2 := memLp_noiseEnvelope_two hn (b := b) (C_n := C_n) θ hlaw
  refine (memLp_two_iff_integrable_sq (hM2.aestronglyMeasurable.pow 2)).mpr ?_
  have hint4 : Integrable (fun ω ↦ (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
      (fun i ↦ |X i ω - θ i|)) ^ 4) P :=
    integrable_sup'_pow_four_sub hσ hn θ hlaw
  refine ((hint4.const_mul 8).add (integrable_const (8 * (C_n + b) ^ 4))).mono'
    ((hM2.aestronglyMeasurable.pow 2).pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set A := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)
  set B := C_n + b
  have hM_eq : noiseEnvelope hn b C_n θ X ω = A + B := by dsimp [noiseEnvelope, A, B]; ring
  dsimp only [Pi.pow_apply, Pi.add_apply]
  rw [hM_eq]
  nlinarith [sq_nonneg (A ^ 2 - B ^ 2), sq_nonneg (A - B), sq_nonneg (A + B)]

lemma integral_mul_le_sqrt_mul_sqrt_pwl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, f ω * g ω ∂P ≤ √(∫ ω, (f ω) ^ 2 ∂P) * √(∫ ω, (g ω) ^ 2 ∂P) := by
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two, one_div] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hf_nn) (ae_of_all _ hg_nn) (by simpa using hf) (by simpa using hg)

/-- Every measurable estimator taking values in `classC0` has integrable `oracleLoss`. -/
theorem integrable_oracleLoss_of_mem_classC0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} {n : ℕ} (hn : 0 < n) {b C_n : ℝ}
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ} (hdhat_mem : ∀ ω, dhat ω ∈ classC0 hn b (fun i ↦ X i ω))
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    Integrable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P := by
  have hM2 := memLp_noiseEnvelope_two hn (b := b) (C_n := C_n) θ hlaw
  refine ((integrable_const (2 * C_n ^ 2)).add (hM2.integrable_sq.const_mul 2)).mono'
    hdhat_meas (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ oracleLoss θ (dhat ω) (fun i ↦ X i ω) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, oracleLoss_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, (θ i - dhat ω (X i ω)) ^ 2 ≤
      ∑ _i : Fin n, (2 * C_n ^ 2 + 2 * (noiseEnvelope hn b C_n θ X ω) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hθ_sq : (θ i) ^ 2 ≤ C_n ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2
    have hd_abs := abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ (hdhat_mem ω) (X i ω)
    have hd_sq : (dhat ω (X i ω)) ^ 2 ≤ (noiseEnvelope hn b C_n θ X ω) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
    nlinarith [sq_nonneg (θ i + dhat ω (X i ω))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  dsimp only [Pi.add_apply]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - dhat ω (X i ω)) ^ 2
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * C_n ^ 2 + 2 * (noiseEnvelope hn b C_n θ X ω) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    _ = 2 * C_n ^ 2 + 2 * (noiseEnvelope hn b C_n θ X ω) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

lemma bddAbove_unitBVClass_emp_pwl {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (a x : Fin n → ℝ) :
    BddAbove ((fun v : ℝ → ℝ ↦
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (a i * v (x i) - ∫ y, a i * v y ∂μ i)|) '' unitBVClass) := by
  let A : ℝ := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |a i|)
  refine ⟨2 * A, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin n, |a i * v (x i) - ∫ y, a i * v y ∂μ i| ≤ 2 * A := fun i ↦ by
    have hai : |a i| ≤ A := Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)
    have h1 : |a i * v (x i)| ≤ A := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hv.1 _)).trans hai
    have hint : |∫ y, a i * v y ∂μ i| ≤ A := abs_integral_le_integral_abs.trans (by
      have hconst : Integrable (fun _ : ℝ ↦ A) (μ i) := integrable_const A
      simpa using integral_mono (hconst.mono'
        (measurable_const.mul (measurable_of_boundedVariationOn
          (ne_top_of_le_ne_top ENNReal.one_ne_top hv.2))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hv.1 y)).trans hai)).abs hconst
        fun y ↦ by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hv.1 y)).trans hai)
    exact (abs_sub _ _).trans (by linarith)
  dsimp only
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (a i * v (x i) - ∫ y, a i * v y ∂μ i)|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |a i * v (x i) - ∫ y, a i * v y ∂μ i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * A) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hn_pos.le)
    _ = 2 * A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn_pos.ne', one_mul]

lemma noiseEnvelope_moment_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b C_n : ℝ}
    (hb : 0 ≤ b) (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) :
    let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
    √(∫ ω, (noiseEnvelope hn b C_n θ X ω) ^ 2 ∂P) ≤ 2 * L ∧
      √(∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P) ≤ 9 * L ^ 2 := by
  intro L
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  have h2n : 2 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
  have hlog2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h2sq : 2 * √(Real.log (n : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
    nlinarith [sq_nonneg (√(Real.log (n : ℝ)) - 1),
      Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
  have hlog_bound : 1 + 2 * √(Real.log (n : ℝ)) + 2 * Real.log (n : ℝ) ≤
      4 * (Real.log (2 * (n : ℝ)) + 1) := by
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hn).ne']
    linarith [Real.log_two_gt_d9, h2sq, Real.log_nonneg (Nat.one_le_cast.mpr hn)]
  have hsup2_le :
      ∫ ω, (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P ≤
        (2 * σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2 := by
    rw [show (fun ω ↦ (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2) =
        fun ω ↦ Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ (X i ω - θ i) ^ 2) from
      funext fun ω ↦ sup'_abs_sub_sq_eq_pwl hn θ (fun i ↦ X i ω)]
    refine (integral_sup'_sq_sub_le hσ.le hn θ hlaw).trans ((mul_le_mul_of_nonneg_left
      hlog_bound (sq_nonneg σ)).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsup_mem := memLp_sup'_abs_sub_pwl hn θ hlaw
  have hM2_sqrt : √(∫ ω, (noiseEnvelope hn b C_n θ X ω) ^ 2 ∂P) ≤ 2 * L := by
    have hcs : ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) *
        (C_n + b) ∂P ≤
        √(∫ ω, (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P) *
          (C_n + b) := by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul,
        Real.sqrt_sq (by linarith : 0 ≤ C_n + b)] using
        integral_mul_le_sqrt_mul_sqrt_pwl (fun ω ↦ (abs_nonneg _).trans
          (Finset.le_sup' (fun i ↦ |X i ω - θ i|) (Finset.mem_univ ⟨0, hn⟩)))
          (fun _ ↦ by linarith) hsup_mem (memLp_const (C_n + b))
    have hM2_int : ∫ ω, (noiseEnvelope hn b C_n θ X ω) ^ 2 ∂P ≤
        (2 * σ * √(Real.log (2 * (n : ℝ)) + 1) + (C_n + b)) ^ 2 := by
      have hexp : (fun ω ↦ (noiseEnvelope hn b C_n θ X ω) ^ 2) =
          fun ω ↦ ((Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 +
            2 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
              (fun i ↦ |X i ω - θ i|) * (C_n + b))) +
            (C_n + b) ^ 2 := funext fun ω ↦ by dsimp only [noiseEnvelope]; ring
      have hsplit : ∫ ω, (noiseEnvelope hn b C_n θ X ω) ^ 2 ∂P =
          (∫ ω, (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P +
            2 * ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn)
              (fun i ↦ |X i ω - θ i|) * (C_n + b) ∂P) + (C_n + b) ^ 2 := by
        have hcross : Integrable (fun ω ↦ 2 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
            (fun i ↦ |X i ω - θ i|) * (C_n + b))) P :=
          ((hsup_mem.integrable one_le_two).mul_const (C_n + b)).const_mul 2
        rw [hexp]
        calc ∫ ω, ((Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 +
              2 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
                (fun i ↦ |X i ω - θ i|) * (C_n + b))) + (C_n + b) ^ 2 ∂P
            = ∫ ω, ((Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 +
                2 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
                  (fun i ↦ |X i ω - θ i|) * (C_n + b))) ∂P +
              ∫ _ : Ω, (C_n + b) ^ 2 ∂P :=
              integral_add ((hsup_mem.integrable_sq).add hcross) (integrable_const _)
          _ = (∫ ω, (Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P +
                2 * ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn)
                  (fun i ↦ |X i ω - θ i|) * (C_n + b) ∂P) + (C_n + b) ^ 2 := by
              rw [integral_add hsup_mem.integrable_sq hcross, integral_const_mul,
                integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hsplit]
      have hsqrt_le : √(∫ ω, (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
          (fun i ↦ |X i ω - θ i|)) ^ 2 ∂P) ≤ 2 * σ * √(Real.log (2 * (n : ℝ)) + 1) :=
        (Real.sqrt_le_sqrt hsup2_le).trans_eq (Real.sqrt_sq (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right hsqrt_le (by linarith : 0 ≤ C_n + b)]
    refine (Real.sqrt_le_sqrt hM2_int).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    dsimp [L]; linarith
  have hM4_sqrt : √(∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P) ≤ 9 * L ^ 2 := by
    have hint4 : Integrable (fun ω ↦ (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
        (fun i ↦ |X i ω - θ i|)) ^ 4) P :=
      integrable_sup'_pow_four_sub hσ.le hn θ hlaw
    have hM4_int : ∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P ≤ (9 * L ^ 2) ^ 2 := by
      have hpt : ∀ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ≤
          8 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
            (fun i ↦ |X i ω - θ i|)) ^ 4 + 8 * (C_n + b) ^ 4 := fun ω ↦ by
        set A := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|)
        set B := C_n + b
        have hM_eq : noiseEnvelope hn b C_n θ X ω = A + B := by dsimp [noiseEnvelope, A, B]; ring
        rw [hM_eq]
        nlinarith [sq_nonneg (A ^ 2 - B ^ 2), sq_nonneg (A - B), sq_nonneg (A + B)]
      have hM4_mem := memLp_noiseEnvelope_sq_two hσ.le hn (b := b) (C_n := C_n) θ hlaw
      have hmono4 : ∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P ≤
          8 * ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) ^ 4 ∂P +
            8 * (C_n + b) ^ 4 := by
        calc ∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P
            ≤ ∫ ω, (8 * (Finset.univ.sup' (fin_univ_nonempty_pwl hn)
                (fun i ↦ |X i ω - θ i|)) ^ 4 + 8 * (C_n + b) ^ 4) ∂P :=
              integral_mono hM4_mem.integrable_sq
                ((hint4.const_mul 8).add (integrable_const (8 * (C_n + b) ^ 4))) hpt
          _ = 8 * ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) ^ 4 ∂P +
                8 * (C_n + b) ^ 4 := by
              rw [integral_add (hint4.const_mul 8) (integrable_const _), integral_const_mul,
                integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hsup4_le := integral_sup'_pow_four_sub_le hσ.le hn θ hlaw
      have hCB_le : C_n + b ≤ L := by
        dsimp [L]; linarith [show 0 ≤ σ * √(Real.log (2 * (n : ℝ)) + 1) by positivity]
      have hsig_le : σ * √(Real.log (2 * (n : ℝ)) + 1) ≤ L := by dsimp [L]; linarith
      have hCB4 : (C_n + b) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by linarith) hCB_le 4
      have hsig4 : σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2 ≤ L ^ 4 := by
        have hsq : (σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 4 =
            σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2 := by
          calc (σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 4
              = σ ^ 4 * (√(Real.log (2 * (n : ℝ)) + 1) ^ 2) ^ 2 := by ring
            _ = σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt (by linarith)]
        rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hsig_le 4
      calc ∫ ω, ((noiseEnvelope hn b C_n θ X ω) ^ 2) ^ 2 ∂P
          ≤ 8 * ∫ ω, Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) ^ 4 ∂P +
              8 * (C_n + b) ^ 4 := hmono4
        _ ≤ 8 * (8 * σ ^ 4 * (Real.log (2 * (n : ℝ)) + 1) ^ 2) + 8 * (C_n + b) ^ 4 := by
            linarith [hsup4_le]
        _ ≤ 64 * L ^ 4 + 8 * L ^ 4 := by nlinarith [sq_nonneg L]
        _ ≤ (9 * L ^ 2) ^ 2 := by nlinarith [sq_nonneg L]
    exact (Real.sqrt_le_sqrt hM4_int).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hM2_sqrt, hM4_sqrt⟩

/-- Universal compound-regret lower bound over `classC0` (hence also over `classD1` and
`classD0`): for any measurable estimator $\hat{d}(X) \in \mathcal{C}_{0,n}(X)$,
$$R(\hat{d}; \theta) - R(d^*; \theta) \ge
  -11200 \, n^{-1/2} \left(C_n + b_n + \sigma \sqrt{\log(2n) + 1}\right)^2.$$ -/
theorem seqRisk_sub_oracleEst_lower_bound_of_mem_classC0 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b C_n : ℝ} (hb : 0 ≤ b)
    (θ : Fin n → ℝ) (hθ : ∀ i, |θ i| ≤ C_n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {dhat : Ω → ℝ → ℝ} (hdhat_mem : ∀ ω, dhat ω ∈ classC0 hn b (fun i ↦ X i ω))
    (hdhat_meas : AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P) :
    -(11200 * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)) ^ 2) ≤
      seqRisk P θ X dhat - seqRiskFixed P θ X (oracleEst σ θ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ν : Fin n → Measure ℝ := fun i ↦ gaussianReal (θ i) (sigmaSq σ)
  let μ_X : Measure (Fin n → ℝ) := Measure.pi ν
  have hpi_law : ∀ i : Fin n, HasLaw (fun x' : Fin n → ℝ ↦ x' i) (ν i) μ_X := fun i ↦
    (measurePreserving_eval ν i).hasLaw
  let M : Ω → ℝ := noiseEnvelope hn b C_n θ X
  let U1 : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω) - ∫ y, v y ∂ν i)|) '' unitBVClass)
  let Uθ : Ω → ℝ := fun ω ↦ sSup ((fun v : ℝ → ℝ ↦
    |(n : ℝ)⁻¹ * ∑ i : Fin n, (θ i * v (X i ω) - ∫ y, θ i * v y ∂ν i)|) '' unitBVClass)
  have hpt_bound : ∀ ω : Ω,
      seqRiskFixed P θ X (oracleEst σ θ) - oracleLoss θ (dhat ω) (fun i ↦ X i ω) ≤
        8 * (M ω) ^ 2 * U1 ω + 4 * M ω * Uθ ω := by
    intro ω
    have hd_bv : BoundedVariationOn (dhat ω) Set.univ :=
      boundedVariationOn_of_mem_classC0 (hdhat_mem ω)
    have hd_meas : Measurable (dhat ω) := measurable_of_boundedVariationOn hd_bv
    have hd_lp : ∀ i : Fin n, MemLp (fun x' : Fin n → ℝ ↦ dhat ω (x' i)) 2 μ_X := fun i ↦
      MemLp.of_bound (hd_meas.comp (measurable_pi_apply i)).aestronglyMeasurable (M ω)
        (ae_of_all _ fun x' ↦ by
          rw [Real.norm_eq_abs]
          exact abs_apply_le_noiseEnvelope_of_mem_classC0 hn θ hθ (hdhat_mem ω) (x' i))
    have horacle_eq : seqRiskFixed P θ X (oracleEst σ θ) =
        seqRiskFixed μ_X θ (fun i x' ↦ x' i) (oracleEst σ θ) := by
      rw [seqRiskFixed_def, seqRiskFixed_def]
      simp_rw [oracleLoss_def]
      obtain ⟨Mo, _, hMo⟩ := oracleEst_abs_le_const hσ hn θ
      have hint_P : ∀ i, Integrable (fun ω' ↦ (θ i - oracleEst σ θ (X i ω')) ^ 2) P := fun i ↦
        (MemLp.of_bound ((measurable_const.sub
          (continuous_oracleEst_pwl hσ hn θ).measurable).comp_aemeasurable
          (hlaw i).aemeasurable).aestronglyMeasurable
          (|θ i| + Mo) (ae_of_all _ fun ω' ↦ by
            dsimp only [Function.comp_def, Pi.sub_apply]; rw [Real.norm_eq_abs]
            linarith [abs_sub (θ i) (oracleEst σ θ (X i ω')), hMo (X i ω')])).integrable_sq
      have hint_μ : ∀ i, Integrable (fun x' : Fin n → ℝ ↦ (θ i - oracleEst σ θ (x' i)) ^ 2) μ_X :=
        fun i ↦ (MemLp.of_bound ((measurable_const.sub
          (continuous_oracleEst_pwl hσ hn θ).measurable).comp
          (measurable_pi_apply i)).aestronglyMeasurable (|θ i| + Mo)
          (ae_of_all _ fun x' ↦ by
            dsimp only [Function.comp_def, Pi.sub_apply]; rw [Real.norm_eq_abs]
            linarith [abs_sub (θ i) (oracleEst σ θ (x' i)), hMo (x' i)])).integrable_sq
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_P i,
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_μ i]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc1 := (hlaw i).integral_comp (f := fun y ↦ (θ i - oracleEst σ θ y) ^ 2)
        ((((measurable_const (a := θ i)).sub
          (continuous_oracleEst_pwl hσ hn θ).measurable).pow_const 2).aestronglyMeasurable)
      have hc2 := (hpi_law i).integral_comp (f := fun y ↦ (θ i - oracleEst σ θ y) ^ 2)
        ((((measurable_const (a := θ i)).sub
          (continuous_oracleEst_pwl hσ hn θ).measurable).pow_const 2).aestronglyMeasurable)
      change ∫ x, ((fun y ↦ (θ i - oracleEst σ θ y) ^ 2) ∘ X i) x ∂P =
        ∫ x, ((fun y ↦ (θ i - oracleEst σ θ y) ^ 2) ∘ fun x' ↦ x' i) x ∂μ_X
      rw [hc1, hc2]
    have horacle_le : seqRiskFixed P θ X (oracleEst σ θ) ≤
        ∫ x', oracleLoss θ (dhat ω) x' ∂μ_X := by
      rw [horacle_eq]
      exact oracleEst_minimizes_seqRiskFixed hσ hn θ hpi_law hd_meas hd_lp
    have hmarg : ∫ x', oracleLoss θ (dhat ω) x' ∂μ_X =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((θ i) ^ 2 - 2 * ∫ y, θ i * dhat ω y ∂ν i + ∫ y, (dhat ω y) ^ 2 ∂ν i) := by
      simp_rw [oracleLoss_def]
      have hint_sq : ∀ i : Fin n, Integrable (fun x' : Fin n → ℝ ↦ (θ i - dhat ω (x' i)) ^ 2) μ_X :=
        fun i ↦ ((memLp_const (θ i)).sub (hd_lp i)).integrable_sq
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_sq i]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := (hpi_law i).integral_comp (f := fun y ↦ (θ i - dhat ω y) ^ 2)
        ((((measurable_const (a := θ i)).sub hd_meas).pow_const 2).aestronglyMeasurable)
      refine hc.trans ?_
      have hd_ν : MemLp (dhat ω) 2 (ν i) := by
        have hlp_map : MemLp (dhat ω) (2 : ℝ≥0∞) (Measure.map (fun x' : Fin n → ℝ ↦ x' i) μ_X) :=
          (memLp_map_measure_iff hd_meas.aestronglyMeasurable (hpi_law i).aemeasurable).mpr
            (hd_lp i)
        rwa [(hpi_law i).map_eq] at hlp_map
      have h1 : Integrable (fun _ : ℝ ↦ (θ i) ^ 2) (ν i) := integrable_const _
      have h2 : Integrable (fun y : ℝ ↦ 2 * (θ i * dhat ω y)) (ν i) :=
        ((hd_ν.integrable one_le_two).const_mul (θ i)).const_mul 2
      have h3 : Integrable (fun y : ℝ ↦ (dhat ω y) ^ 2) (ν i) := hd_ν.integrable_sq
      have hexp : (fun y : ℝ ↦ (θ i - dhat ω y) ^ 2) =
          fun y ↦ ((θ i) ^ 2 - 2 * (θ i * dhat ω y)) + (dhat ω y) ^ 2 := funext fun y ↦ by ring
      rw [hexp]
      exact (integral_add (h1.sub h2) h3).trans
        (by dsimp only [Pi.sub_apply]
            rw [integral_sub h1 h2, integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_const_mul])
    obtain ⟨v, hv, hdv⟩ := exists_unitBVClass_of_mem_classC0 hn hb (hdhat_mem ω)
    let M₀ : ℝ := Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω|) + b
    have hM₀_nn : 0 ≤ M₀ := add_nonneg ((abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |X i ω|) (Finset.mem_univ ⟨0, hn⟩))) hb
    have hM₀_le : M₀ ≤ M ω := by
      dsimp only [M₀, M, noiseEnvelope]
      have hsup : Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω|) ≤
          Finset.univ.sup' (fin_univ_nonempty_pwl hn) (fun i ↦ |X i ω - θ i|) + C_n := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have h1 := Finset.le_sup' (fun j ↦ |X j ω - θ j|) (Finset.mem_univ i)
        have h2 := hθ i
        have htri : |X i ω| ≤ |X i ω - θ i| + |θ i| := by
          simpa using abs_add_le (X i ω - θ i) (θ i)
        linarith
      linarith
    let w : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (v y) ^ 2
    have hw : w ∈ unitBVClass := half_sq_mem_unitBVClass hv
    have hsq_rel : ∀ y : ℝ, (dhat ω y) ^ 2 = 8 * M₀ ^ 2 * w y := fun y ↦ by
      rw [hdv y]; dsimp only [M₀, w]; ring
    have hlin_rel : ∀ (i : Fin n) (y : ℝ), θ i * dhat ω y = 2 * M₀ * (θ i * v y) := fun i y ↦ by
      rw [hdv y]; dsimp only [M₀]; ring
    have hdiff_eq : (∫ x', oracleLoss θ (dhat ω) x' ∂μ_X) -
        oracleLoss θ (dhat ω) (fun i ↦ X i ω) =
        8 * M₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))) -
          4 * M₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))) := by
      rw [hmarg, oracleLoss_def]
      simp_rw [hsq_rel, hlin_rel, integral_const_mul]
      have hpt_sum : ∑ i : Fin n,
          ((θ i) ^ 2 - 2 * (2 * M₀ * (θ i * ∫ y, v y ∂ν i)) + 8 * M₀ ^ 2 * ∫ y, w y ∂ν i) -
          ∑ i : Fin n, (θ i - dhat ω (X i ω)) ^ 2 =
          8 * M₀ ^ 2 * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω)) -
            4 * M₀ * ∑ i : Fin n, (θ i * ∫ y, v y ∂ν i - θ i * v (X i ω)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq_xi : (dhat ω (X i ω)) ^ 2 = 8 * M₀ ^ 2 * w (X i ω) := hsq_rel (X i ω)
        have hlin_xi : θ i * dhat ω (X i ω) = 2 * M₀ * (θ i * v (X i ω)) := hlin_rel i (X i ω)
        have expand : (θ i - dhat ω (X i ω)) ^ 2 =
            (θ i) ^ 2 - 2 * (θ i * dhat ω (X i ω)) + (dhat ω (X i ω)) ^ 2 := by ring
        rw [expand, hsq_xi, hlin_xi]; ring
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((θ i) ^ 2 - 2 * (2 * M₀ * (θ i * ∫ y, v y ∂ν i)) + 8 * M₀ ^ 2 * ∫ y, w y ∂ν i) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - dhat ω (X i ω)) ^ 2
          = (n : ℝ)⁻¹ * (∑ i : Fin n,
              ((θ i) ^ 2 - 2 * (2 * M₀ * (θ i * ∫ y, v y ∂ν i)) + 8 * M₀ ^ 2 * ∫ y, w y ∂ν i) -
              ∑ i : Fin n, (θ i - dhat ω (X i ω)) ^ 2) := by ring
        _ = (n : ℝ)⁻¹ * (8 * M₀ ^ 2 * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω)) -
              4 * M₀ * ∑ i : Fin n, (θ i * ∫ y, v y ∂ν i - θ i * v (X i ω))) := by rw [hpt_sum]
        _ = 8 * M₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))) -
              4 * M₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (θ i * ∫ y, v y ∂ν i - θ i * v (X i ω))) := by
            ring
    have hU1_ge : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))| ≤ U1 ω := by
      have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))| =
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (w (X i ω) - ∫ y, w y ∂ν i)| := by
        rw [← abs_neg]; congr 1
        have hsum_neg : ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω)) =
            -(∑ i : Fin n, (w (X i ω) - ∫ y, w y ∂ν i)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_neg, mul_neg, neg_neg]
      rw [habs]
      refine le_csSup ?_ ⟨w, hw, rfl⟩
      simpa using bddAbove_unitBVClass_emp_pwl hn ν (fun _ ↦ 1) (fun i ↦ X i ω)
    have hUθ_ge : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))| ≤ Uθ ω := by
      have habs : |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))| =
          |(n : ℝ)⁻¹ * ∑ i : Fin n, (θ i * v (X i ω) - ∫ y, θ i * v y ∂ν i)| := by
        rw [← abs_neg]; congr 1
        have hsum_neg : ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω)) =
            -(∑ i : Fin n, (θ i * v (X i ω) - ∫ y, θ i * v y ∂ν i)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_neg, mul_neg, neg_neg]
      rw [habs]
      exact le_csSup (bddAbove_unitBVClass_emp_pwl hn ν θ (fun i ↦ X i ω)) ⟨v, hv, rfl⟩
    have hM₀_sq : M₀ ^ 2 ≤ (M ω) ^ 2 := pow_le_pow_left₀ hM₀_nn hM₀_le 2
    have hterm1 : 8 * M₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))) ≤
        8 * (M ω) ^ 2 * U1 ω := by
      calc 8 * M₀ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω)))
          ≤ 8 * M₀ ^ 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, w y ∂ν i - w (X i ω))| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ 8 * (M ω) ^ 2 * U1 ω :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM₀_sq (by norm_num)) hU1_ge
              (abs_nonneg _) (by positivity)
    have hterm2 : -(4 * M₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω)))) ≤
        4 * M ω * Uθ ω := by
      have h4M_nn : 0 ≤ 4 * M ω := mul_nonneg (by norm_num) (noiseEnvelope_nonneg hn hb θ hθ X ω)
      calc -(4 * M₀ * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))))
          ≤ 4 * M₀ * |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))| := by
            have h1 : -((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))) ≤
                |(n : ℝ)⁻¹ * ∑ i : Fin n, (∫ y, θ i * v y ∂ν i - θ i * v (X i ω))| :=
              neg_le_abs _
            nlinarith
        _ ≤ 4 * M ω * Uθ ω :=
            mul_le_mul (by linarith) hUθ_ge (abs_nonneg _) h4M_nn
    linarith [horacle_le, hdiff_eq, hterm1, hterm2]
  have hM2_mem := memLp_noiseEnvelope_two hn (b := b) (C_n := C_n) θ hlaw
  have hM4_mem := memLp_noiseEnvelope_sq_two hσ.le hn (b := b) (C_n := C_n) θ hlaw
  have hU1_sq_int := integrable_sup_unitBVClass_sq hn θ hindep hlaw
  have hU1_mem : MemLp U1 2 P := by
    have hU1_eq : U1 = fun ω ↦ √((fun ω' ↦ sSup ((fun v : ℝ → ℝ ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (v (X i ω') -
          ∫ y, v y ∂gaussianReal (θ i) (sigmaSq σ))|) '' unitBVClass)) ω ^ 2) := by
      ext ω
      exact (Real.sqrt_sq (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))).symm
    have hU1_meas : AEStronglyMeasurable U1 P := by
      rw [hU1_eq]
      exact Real.continuous_sqrt.measurable.comp_aemeasurable
        hU1_sq_int.aemeasurable |>.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hU1_meas).mpr hU1_sq_int
  have hUθ_sq_int := integrable_sup_unitBVClass_mul_sq hn θ θ hindep hlaw
  have hUθ_mem : MemLp Uθ 2 P := by
    have hUθ_eq : Uθ = fun ω ↦ √((Uθ ω) ^ 2) := funext fun ω ↦
      (Real.sqrt_sq (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))).symm
    have hUθ_meas : AEStronglyMeasurable Uθ P := by
      rw [hUθ_eq]
      exact Real.continuous_sqrt.measurable.comp_aemeasurable
        hUθ_sq_int.aemeasurable |>.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hUθ_meas).mpr hUθ_sq_int
  have hRHS_int : Integrable (fun ω ↦ 8 * (M ω) ^ 2 * U1 ω + 4 * M ω * Uθ ω) P := by
    refine (((hM4_mem.integrable_mul hU1_mem).const_mul 8).add
      ((hM2_mem.integrable_mul hUθ_mem).const_mul 4)).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Pi.mul_apply]; ring
  have hLHS_int : Integrable (fun ω ↦ seqRiskFixed P θ X (oracleEst σ θ) -
      oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P :=
    (integrable_const _).sub
      (integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw hdhat_mem hdhat_meas)
  have hint_mono := integral_mono hLHS_int hRHS_int hpt_bound
  have hRHS_split : ∫ ω, (8 * (M ω) ^ 2 * U1 ω + 4 * M ω * Uθ ω) ∂P =
      8 * ∫ ω, (M ω) ^ 2 * U1 ω ∂P + 4 * ∫ ω, M ω * Uθ ω ∂P := by
    have h1 : Integrable (fun ω ↦ 8 * ((M ω) ^ 2 * U1 ω)) P :=
      (hM4_mem.integrable_mul hU1_mem).const_mul 8
    have h2 : Integrable (fun ω ↦ 4 * (M ω * Uθ ω)) P :=
      (hM2_mem.integrable_mul hUθ_mem).const_mul 4
    have heq : (fun ω ↦ 8 * (M ω) ^ 2 * U1 ω + 4 * M ω * Uθ ω) =
        fun ω ↦ 8 * ((M ω) ^ 2 * U1 ω) + 4 * (M ω * Uθ ω) := funext fun ω ↦ by ring
    rw [heq]
    exact (integral_add h1 h2).trans (by rw [integral_const_mul, integral_const_mul])
  rw [integral_sub (integrable_const _)
      (integrable_oracleLoss_of_mem_classC0 hn θ hθ hlaw hdhat_mem hdhat_meas),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hRHS_split] at hint_mono
  have hcs1 := integral_mul_le_sqrt_mul_sqrt_pwl
    (fun _ ↦ sq_nonneg _) (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
    hM4_mem hU1_mem
  have hcs2 := integral_mul_le_sqrt_mul_sqrt_pwl
    (noiseEnvelope_nonneg hn hb θ hθ X)
    (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
    hM2_mem hUθ_mem
  obtain ⟨hM2_bd, hM4_bd⟩ := noiseEnvelope_moment_bounds hσ hn hb θ hθ hlaw
  have hU1_bd : √(∫ ω, (U1 ω) ^ 2 ∂P) ≤ 140 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq := (integral_sup_unitBVClass_sq_le hn θ hindep hlaw).trans
      (div_le_div_of_nonneg_right (by norm_num : (19528 : ℝ) ≤ 140 ^ 2) (Nat.cast_nonneg n))
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), div_eq_mul_inv,
      Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  have hCn : 0 ≤ C_n := (abs_nonneg (θ ⟨0, hn⟩)).trans (hθ ⟨0, hn⟩)
  let L := C_n + b + σ * √(Real.log (2 * (n : ℝ)) + 1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCn_le_L : C_n ≤ L := by
    dsimp [L]; linarith [show 0 ≤ σ * √(Real.log (2 * (n : ℝ)) + 1) by positivity]
  have hUθ_bd : √(∫ ω, (Uθ ω) ^ 2 ∂P) ≤ 140 * L * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsum_θ : ∑ i : Fin n, (θ i) ^ 2 ≤ (n : ℝ) * C_n ^ 2 := by
      calc ∑ i : Fin n, (θ i) ^ 2 ≤ ∑ _i : Fin n, C_n ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ i) 2
        _ = (n : ℝ) * C_n ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : ∫ ω, (Uθ ω) ^ 2 ∂P ≤ (140 * C_n) ^ 2 / (n : ℝ) := by
      refine (integral_sup_unitBVClass_mul_sq_le hn θ θ hindep hlaw).trans ?_
      calc 19528 * (∑ i : Fin n, (θ i) ^ 2) / (n : ℝ) ^ 2
          ≤ 140 ^ 2 * ((n : ℝ) * C_n ^ 2) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul (by norm_num) hsum_θ
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) (sq_nonneg _)
        _ = (140 * C_n) ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), div_eq_mul_inv,
      Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCn_le_L (by norm_num))
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have h1 : 8 * (√(∫ ω, ((M ω) ^ 2) ^ 2 ∂P) * √(∫ ω, (U1 ω) ^ 2 ∂P)) ≤
      10080 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    have hmul := mul_le_mul hM4_bd hU1_bd (Real.sqrt_nonneg _) (by positivity)
    linarith [show 8 * (9 * L ^ 2 * (140 * (n : ℝ) ^ (-(1 / 2 : ℝ)))) =
      10080 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 by ring]
  have h2 : 4 * (√(∫ ω, (M ω) ^ 2 ∂P) * √(∫ ω, (Uθ ω) ^ 2 ∂P)) ≤
      1120 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 := by
    have hmul := mul_le_mul hM2_bd hUθ_bd (Real.sqrt_nonneg _) (by positivity)
    linarith [show 4 * (2 * L * (140 * L * (n : ℝ) ^ (-(1 / 2 : ℝ)))) =
      1120 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 by ring]
  rw [seqRisk_def]
  dsimp only [L] at h1 h2
  linarith [hint_mono, mul_le_mul_of_nonneg_left hcs1 (by norm_num : (0 : ℝ) ≤ 8),
    mul_le_mul_of_nonneg_left hcs2 (by norm_num : (0 : ℝ) ≤ 4)]

end UniversalLowerBound

end Papers.arxiv_2205_00336
