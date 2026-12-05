module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayanne A. Luke, Anthony J. Kearsley, Paul
   N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic
   settings with more than two classes", arXiv:2210.02366 (v1),
   https://arxiv.org/abs/2210.02366v1, DOI: https://doi.org/10.1016/j.mbs.2023.108982. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_02366.Defs
public import Papers.arxiv_2210_02366.ModelsAndCensoring
public import Papers.arxiv_2210_02366.OptimalClassification
public import Papers.arxiv_2210_02366.PrevalenceEstimation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# End-to-End Density-Wired Monte Carlo Convergence, Limiting Cases, and Non-Vacuity Witnesses

Formalizes the unconditional mixture probability measure `Q(r) dμ`, end-to-end density-wired
unbiasedness and `O(1 / S)` / `O(1 / \sqrt{S})` Monte Carlo convergence of empirical prevalence
estimators, Section 5.1 matrix singularity and permutation-limit theorems together with the
empirical 3-class SARS-CoV-2 matrix nearest-permutation verification (Eq. 18), and unconditional
non-degenerate three-class extreme-value joint-hypothesis witnesses for Appendix A Lemma 1,
i.i.d. prevalence estimation, and Section 5.2 multipoints.

## Main declarations

- `mixtureMeasure`, `isProbabilityMeasure_mixtureMeasure`, and
  `mixtureMeasure_apply_eq_domainMixtureProb`: density-induced mixture probability measure
  `Q(r) dμ` and domain probabilities `Q_j`.
- `integral_estimatePrevalence_of_law`, `integral_estimatePrevalence_nonneg_of_law`,
  `mse_estimatePrevalence_le_of_law`, `rmse_estimatePrevalence_le_of_law`, and
  `tendsto_mse_estimatePrevalence_of_law`: end-to-end unbiasedness, `O(1 / S)` MSE,
  `O(1 / \sqrt{S})` RMSE, and `L^2` consistency from density-distributed i.i.d. samples.
- `singular_iff_not_linearIndependent_cols`, `singular_of_empty_domain`,
  `singular_of_single_domain_support`, `domainClassMatrix_eq_perm_of_separated`,
  `exampleMatrixP`, and `exampleMatrixP_nearest_perm`: Section 5.1 limiting cases and Eq. 18
  nearest-permutation optimality.
- `classMeasure_tieBoundarySet_threeClassExtremeValue_eq_zero`,
  `exists_nondegenerate_lemma1_witness`, `threeClassTestPartition`,
  `isMeasurablePartition_threeClassTestPartition`, `integral_Iic_extremeValuePDF_one`,
  `integral_Ioc_extremeValuePDF_one`, `integral_Ioi_extremeValuePDF_one`,
  `isUnit_det_reducedClassMatrix_threeClassExtremeValue`,
  `exists_nondegenerate_prevalenceEstimation_witness`, and
  `exists_nondegenerate_multipoint_witness`: unconditional three-class extreme-value witnesses.

## Source correspondence

- `Multiclass_paper_arXiv.tex`, Section 3.1 (lines 193–262),
  Section 4.1 (lines 489–494), Section 5.1 (lines 545–578, Eq. 18), Section 5.2 (lines 580–603),
  and Appendix A Lemma 1 (lines 651–753).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02366

open MeasureTheory Filter

section MixtureLawMonteCarlo

/-- Unconditional measurement probability measure `Q(r) dμ` induced by prevalence vector `q` and
conditional class density family `P`. -/
@[expose] noncomputable def mixtureMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun r ↦ ENNReal.ofReal (mixtureDensity q P r))

lemma mixtureMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) :
    mixtureMeasure μ q P = μ.withDensity (fun r ↦ ENNReal.ofReal (mixtureDensity q P r)) :=
  rfl

/-- Whenever `q` is a valid prevalence vector and `P` is a class density family on `(Ω, μ)`,
`mixtureMeasure μ q P` is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P) :
    IsProbabilityMeasure (mixtureMeasure μ q P) := by
  refine ⟨?_⟩
  rw [mixtureMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_mixtureDensity hP)
      (Eventually.of_forall (mixtureDensity_nonneg hq hP)),
    integral_mixtureDensity_eq_one hq hP, ENNReal.ofReal_one]

/-- The mixture measure of a measurable domain `D j` equals `ENNReal.ofReal (domainMixtureProb
μ q P D j)`. -/
theorem mixtureMeasure_apply_eq_domainMixtureProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    {D : Fin n → Set Ω} {j : Fin n} (hD : MeasurableSet (D j)) :
    mixtureMeasure μ q P (D j) = ENNReal.ofReal (domainMixtureProb μ q P D j) := by
  rw [mixtureMeasure_def, withDensity_apply _ hD, domainMixtureProb_apply,
    ofReal_integral_eq_lintegral_ofReal (integrable_mixtureDensity hP).integrableOn
      (Eventually.of_forall (mixtureDensity_nonneg hq hP))]

private lemma domainMixtureProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P) (D : Fin n → Set Ω) (j : Fin n) :
    0 ≤ domainMixtureProb μ q P D j := by
  rw [domainMixtureProb_apply]
  exact integral_nonneg (mixtureDensity_nonneg hq hP)

private lemma prob_preimage_eq_domainMixtureProb {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} {μ : Measure Ω} {n : ℕ}
    {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    {D : Fin n → Set Ω} (hD : ∀ j, MeasurableSet (D j))
    {X : ℕ → Ω₀ → Ω} (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P) (s : ℕ) (j : Fin n) :
    ℙ (X s ⁻¹' D j) = ENNReal.ofReal (domainMixtureProb μ q P D j) := by
  rw [← Measure.map_apply (hX s) (hD j), hX_law s]
  exact mixtureMeasure_apply_eq_domainMixtureProb hq hP (hD j)

/-- End-to-end unbiasedness (Sections 3.1 and 5.1): for samples drawn with law
`mixtureMeasure μ q P` and invertible reduced matrix `P - P_n`, `E[q̂_k] = q_k`. -/
theorem integral_estimatePrevalence_of_law {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {μ : Measure Ω} {m : ℕ} {q : Fin (m + 1) → ℝ} {P : Fin (m + 1) → Ω → ℝ}
    {D : Fin (m + 1) → Set Ω} {X : ℕ → Ω₀ → Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : ∀ j, MeasurableSet (D j))
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P)
    {S : ℕ} (hS : 0 < S) (k : Fin (m + 1)) :
    ∫ ω, estimatePrevalence (domainClassMatrix μ P D)
      (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k ∂ℙ = q k :=
  integral_estimatePrevalence (domainClassMatrix μ P D) hX hD
    (domainMixtureProb_nonneg μ hq hP D)
    (prob_preimage_eq_domainMixtureProb hq hP hD hX hX_law)
    (estimatePrevalence_eq_of_isUnit_det μ hq hP D hdet rfl) hS k

/-- Section 5.1 expectation nonnegativity: although individual unconstrained realizations `q̂_k`
may take negative values, their expectation `E[q̂_k] = q_k` is always nonnegative. -/
theorem integral_estimatePrevalence_nonneg_of_law {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {μ : Measure Ω} {m : ℕ} {q : Fin (m + 1) → ℝ} {P : Fin (m + 1) → Ω → ℝ}
    {D : Fin (m + 1) → Set Ω} {X : ℕ → Ω₀ → Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : ∀ j, MeasurableSet (D j))
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P)
    {S : ℕ} (hS : 0 < S) (k : Fin (m + 1)) :
    0 ≤ ∫ ω, estimatePrevalence (domainClassMatrix μ P D)
      (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k ∂ℙ := by
  rw [integral_estimatePrevalence_of_law hq hP hD hdet hX hX_law hS k]
  exact hq.nonneg k

/-- End-to-end `O(1 / S)` mean-square error bound for i.i.d. samples distributed according to
`mixtureMeasure μ q P`. -/
theorem mse_estimatePrevalence_le_of_law {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {μ : Measure Ω} {m : ℕ} {q : Fin (m + 1) → ℝ} {P : Fin (m + 1) → Ω → ℝ}
    {D : Fin (m + 1) → Set Ω} {X : ℕ → Ω₀ → Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : ∀ j, MeasurableSet (D j))
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P)
    (k : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℕ}, 0 < S →
      ∫ ω, (estimatePrevalence (domainClassMatrix μ P D)
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ ≤
        C / (S : ℝ) :=
  mse_estimatePrevalence_le (domainClassMatrix μ P D) hX_indep hX hD
    (domainMixtureProb_nonneg μ hq hP D)
    (prob_preimage_eq_domainMixtureProb hq hP hD hX hX_law)
    (estimatePrevalence_eq_of_isUnit_det μ hq hP D hdet rfl) k

/-- Section 4.1 `O(1 / \sqrt{S})` root-mean-square error bound for prevalence estimates from
i.i.d. samples distributed according to `mixtureMeasure μ q P`. -/
theorem rmse_estimatePrevalence_le_of_law {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {μ : Measure Ω} {m : ℕ} {q : Fin (m + 1) → ℝ} {P : Fin (m + 1) → Ω → ℝ}
    {D : Fin (m + 1) → Set Ω} {X : ℕ → Ω₀ → Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : ∀ j, MeasurableSet (D j))
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P)
    (k : Fin (m + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℕ}, 0 < S →
      Real.sqrt (∫ ω, (estimatePrevalence (domainClassMatrix μ P D)
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ) ≤
        C / Real.sqrt (S : ℝ) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ :=
    mse_estimatePrevalence_le_of_law hq hP hD hdet hX_indep hX hX_law k
  refine ⟨Real.sqrt C₀, Real.sqrt_nonneg C₀, fun {S} hS ↦ ?_⟩
  calc
    Real.sqrt (∫ ω, (estimatePrevalence (domainClassMatrix μ P D)
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ)
      ≤ Real.sqrt (C₀ / (S : ℝ)) := Real.sqrt_le_sqrt (hC₀ hS)
    _ = Real.sqrt C₀ / Real.sqrt (S : ℝ) := Real.sqrt_div hC₀_nonneg (S : ℝ)

/-- End-to-end `L^2` convergence of empirical prevalence estimates to `q_k` as `S → ∞`. -/
theorem tendsto_mse_estimatePrevalence_of_law {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {ℙ : Measure Ω₀} [IsProbabilityMeasure ℙ]
    {μ : Measure Ω} {m : ℕ} {q : Fin (m + 1) → ℝ} {P : Fin (m + 1) → Ω → ℝ}
    {D : Fin (m + 1) → Set Ω} {X : ℕ → Ω₀ → Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : ∀ j, MeasurableSet (D j))
    (hdet : IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det)
    (hX_indep : ProbabilityTheory.iIndepFun X ℙ)
    (hX : ∀ s, Measurable (X s))
    (hX_law : ∀ s, ℙ.map (X s) = mixtureMeasure μ q P)
    (k : Fin (m + 1)) :
    Filter.Tendsto
      (fun S : ℕ ↦ ∫ ω, (estimatePrevalence (domainClassMatrix μ P D)
        (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω) D j) k - q k) ^ 2 ∂ℙ)
      Filter.atTop (nhds 0) :=
  tendsto_mse_estimatePrevalence (domainClassMatrix μ P D) hX_indep hX hD
    (domainMixtureProb_nonneg μ hq hP D)
    (prob_preimage_eq_domainMixtureProb hq hP hD hX hX_law)
    (estimatePrevalence_eq_of_isUnit_det μ hq hP D hdet rfl) k

end MixtureLawMonteCarlo

section Section5LimitingCases

/-- Section 5.1: singularity of a square real matrix `Pmat` is equivalent to linear dependence
of its columns. -/
theorem singular_iff_not_linearIndependent_cols {n : ℕ} (Pmat : Matrix (Fin n) (Fin n) ℝ) :
    ¬ IsUnit Pmat.det ↔ ¬ LinearIndependent ℝ (fun k j ↦ Pmat j k) := by
  constructor
  · intro hnotunit hli
    have hdet0 : Pmat.det = 0 := by
      by_contra hne
      exact hnotunit (isUnit_iff_ne_zero.mpr hne)
    obtain ⟨v, hvne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum : ∑ k, v k • (fun j ↦ Pmat j k) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hj := congrFun hmul j
      rw [Matrix.mulVec, dotProduct] at hj
      simp only [Pi.zero_apply] at hj
      simp_rw [mul_comm (v _) (Pmat j _)]
      exact hj
    exact hvne (funext (Fintype.linearIndependent_iff.mp hli v hsum))
  · intro hnotli hunit
    exact hnotli (Matrix.linearIndependent_cols_of_det_ne_zero hunit.ne_zero)

/-- Section 5.1: if a measurable partition contains an empty trial domain `D j₀ = ∅`, then both
`domainClassMatrix μ P D` and `reducedClassMatrix (domainClassMatrix μ P D)` have determinant
zero. -/
theorem singular_of_empty_domain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin (m + 1) → Set Ω} (hD : IsMeasurablePartition D)
    (hempty : ∃ j₀, D j₀ = ∅) :
    (domainClassMatrix μ P D).det = 0 ∧
      (reducedClassMatrix (domainClassMatrix μ P D)).det = 0 := by
  obtain ⟨j₀, hj₀⟩ := hempty
  refine singular_of_zero_domain μ hP hD ⟨j₀, fun k ↦ ?_⟩
  rw [hj₀, setIntegral_empty]

/-- Section 5.1: for `n = m + 1 ≥ 2`, if all classes have probability `1` in a single domain `D j₀`,
then the columns of `domainClassMatrix μ P D` are linearly dependent and both `P` and `P - P_n`
have determinant zero. -/
theorem singular_of_single_domain_support {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (hm : 1 ≤ m) {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin (m + 1) → Set Ω} (hD : IsMeasurablePartition D)
    (hsingle : ∃ j₀, ∀ k, ∫ r in D j₀, P k r ∂μ = 1) :
    ¬ LinearIndependent ℝ (fun k j ↦ domainClassMatrix μ P D j k) ∧
      (domainClassMatrix μ P D).det = 0 ∧
      (reducedClassMatrix (domainClassMatrix μ P D)).det = 0 := by
  obtain ⟨j₀, hj₀⟩ := hsingle
  have hcol_eq : ∀ k : Fin (m + 1), ∀ j : Fin (m + 1),
      domainClassMatrix μ P D j k = if j = j₀ then 1 else 0 := by
    intro k j
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      simp [domainClassMatrix_apply, hj₀ k]
    · simp only [hjj₀, ↓reduceIte]
      have hsum := sum_domainClassMatrix_eq_one μ hP hD k
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)] at hsum
      have hj₀_val : domainClassMatrix μ P D j₀ k = 1 := by
        rw [domainClassMatrix_apply, hj₀ k]
      have herase_zero : ∑ i ∈ Finset.univ.erase j₀, domainClassMatrix μ P D i k = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ domainClassMatrix_nonneg μ hP D i k)] at herase_zero
      exact herase_zero j (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩)
  have hnotli : ¬ LinearIndependent ℝ (fun k j ↦ domainClassMatrix μ P D j k) := by
    intro hli
    let c₀ : Fin (m + 1) := ⟨0, by omega⟩
    let c₁ : Fin (m + 1) := ⟨1, by omega⟩
    have hcols : (fun j ↦ domainClassMatrix μ P D j c₀) =
        (fun j ↦ domainClassMatrix μ P D j c₁) := by
      ext j
      rw [hcol_eq c₀ j, hcol_eq c₁ j]
    have hc : c₀ = c₁ := hli.injective hcols
    exact absurd (congrArg Fin.val hc) (by simp [c₀, c₁])
  have hdet0 : (domainClassMatrix μ P D).det = 0 := by
    by_contra hne
    exact ((singular_iff_not_linearIndependent_cols (domainClassMatrix μ P D)).mpr hnotli)
      (isUnit_iff_ne_zero.mpr hne)
  refine ⟨hnotli, hdet0, ?_⟩
  rw [← det_domainClassMatrix_eq_det_reduced (domainClassMatrix μ P D)
    (sum_domainClassMatrix_eq_one μ hP hD)]
  exact hdet0

/-- Section 5.1: when each class `k` has probability `1` on a distinct matched domain `D (σ k)`,
`domainClassMatrix μ P D` is the permutation matrix `δ_{j, σ(k)}`, `P - P_n` is invertible, and
`estimatePrevalence` reduces to `q̂_k = Q̂_{σ(k)}`. -/
theorem domainClassMatrix_eq_perm_of_separated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} {P : Fin (m + 1) → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin (m + 1) → Set Ω} (hD : IsMeasurablePartition D)
    (σ : Equiv.Perm (Fin (m + 1)))
    (hsep : ∀ k, ∫ r in D (σ k), P k r ∂μ = 1) :
    (∀ j k, domainClassMatrix μ P D j k = if j = σ k then 1 else 0) ∧
      IsUnit (reducedClassMatrix (domainClassMatrix μ P D)).det ∧
      ∀ {Qhat : Fin (m + 1) → ℝ}, (∑ j, Qhat j = 1) →
        ∀ k, estimatePrevalence (domainClassMatrix μ P D) Qhat k = Qhat (σ k) := by
  have hmat : ∀ j k, domainClassMatrix μ P D j k = if j = σ k then 1 else 0 := by
    intro j k
    by_cases hj : j = σ k
    · subst hj
      simp [domainClassMatrix_apply, hsep k]
    · simp only [hj, ↓reduceIte]
      have hsum := sum_domainClassMatrix_eq_one μ hP hD k
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ k))] at hsum
      have hσ_val : domainClassMatrix μ P D (σ k) k = 1 := by
        rw [domainClassMatrix_apply, hsep k]
      have herase_zero : ∑ i ∈ Finset.univ.erase (σ k), domainClassMatrix μ P D i k = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ domainClassMatrix_nonneg μ hP D i k)] at herase_zero
      exact herase_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  refine ⟨hmat, ?_⟩
  have hunit_sum : ∑ _ : Fin (m + 1), ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)
  exact ⟨(estimatePrevalence_eq_perm_of_permutationMatrix (domainClassMatrix μ P D) σ hmat
      hunit_sum).1,
    fun hQ k ↦ (estimatePrevalence_eq_perm_of_permutationMatrix
      (domainClassMatrix μ P D) σ hmat hQ).2 k⟩

/-- Empirical 1D SARS-CoV-2 tri-class matrix `P` from `k`-means clustering (Section 5.1, Eq. 18).
-/
@[expose] def exampleMatrixP : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0.9749, 0.0058, 0.1055],
    ![0.0237, 0.0495, 0.8101],
    ![0.0015, 0.9447, 0.0844]]

lemma exampleMatrixP_def :
    exampleMatrixP =
      ![![0.9749, 0.0058, 0.1055],
        ![0.0237, 0.0495, 0.8101],
        ![0.0015, 0.9447, 0.0844]] :=
  rfl

/-- Section 5.1 (Eq. 18): the unique row permutation minimizing the squared Frobenius distance
`‖P_π P - I‖_F^2` for `exampleMatrixP` is `P_π = [e_1; e_3; e_2]` (`Equiv.swap 1 2`). -/
theorem exampleMatrixP_nearest_perm (π : Equiv.Perm (Fin 3)) (hπ : π ≠ Equiv.swap 1 2) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        (exampleMatrixP (Equiv.swap 1 2 i) j - (if i = j then 1 else 0)) ^ 2 <
      ∑ i : Fin 3, ∑ j : Fin 3,
        (exampleMatrixP (π i) j - (if i = j then 1 else 0)) ^ 2 := by
  have h01 := π.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := π.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := π.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  generalize hx0 : π 0 = x0 at h01 h02
  generalize hx1 : π 1 = x1 at h01 h12
  generalize hx2 : π 2 = x2 at h02 h12
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2
  all_goals
    dsimp only at hx0 hx1 hx2 h01 h02 h12
    try exact absurd rfl h01
    try exact absurd rfl h02
    try exact absurd rfl h12
  all_goals
    have hswap0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := rfl
    simp only [Fin.sum_univ_three, exampleMatrixP, hswap0]
    rw [hx0, hx1, hx2]
    norm_num
  · apply hπ
    ext i
    fin_cases i
    · exact congrArg Fin.val hx0
    · exact congrArg Fin.val hx1
    · exact congrArg Fin.val hx2

end Section5LimitingCases

section NonDegenerateWitnesses

private lemma subsingleton_eq_weighted_threeClassExtremeValue {j k : Fin 3} (hjk : k ≠ j) :
    {r : ℝ | sarsCov2SamplePrevalence k * threeClassExtremeValueFamily k r =
      sarsCov2SamplePrevalence j * threeClassExtremeValueFamily j r}.Subsingleton := by
  intro r₁ hr₁ r₂ hr₂
  simp only [Set.mem_ofPred_eq, threeClassExtremeValueFamily_apply,
    extremeValuePDF_eq_formula zero_lt_one, div_one, one_mul] at hr₁ hr₂
  have hqpos : ∀ i : Fin 3, 0 < sarsCov2SamplePrevalence i := by
    intro i
    fin_cases i <;> norm_num [sarsCov2SamplePrevalence]
  have hlog : ∀ r : ℝ,
      sarsCov2SamplePrevalence k * (Real.exp (r - k) * Real.exp (-Real.exp (r - k))) =
        sarsCov2SamplePrevalence j * (Real.exp (r - j) * Real.exp (-Real.exp (r - j))) →
      Real.exp r * (Real.exp (-(j : ℝ)) - Real.exp (-(k : ℝ))) =
        Real.log (sarsCov2SamplePrevalence j) - Real.log (sarsCov2SamplePrevalence k) +
          ((k : ℝ) - (j : ℝ)) := by
    intro r hr
    have hcongr := congrArg Real.log hr
    have hprod_pos : ∀ i : Fin 3,
        0 < sarsCov2SamplePrevalence i * (Real.exp (r - i) * Real.exp (-Real.exp (r - i))) :=
      fun i ↦ mul_pos (hqpos i) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    rw [Real.log_mul (hqpos k).ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp,
      Real.log_mul (hqpos j).ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hcongr
    have hexp_k : Real.exp (r - (k : ℝ)) = Real.exp r * Real.exp (-(k : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hexp_j : Real.exp (r - (j : ℝ)) = Real.exp r * Real.exp (-(j : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    linarith
  have heq₁ := hlog r₁ hr₁
  have heq₂ := hlog r₂ hr₂
  have hc_ne : Real.exp (-(j : ℝ)) - Real.exp (-(k : ℝ)) ≠ 0 := by
    intro hzero
    have hinj := Real.exp_injective (sub_eq_zero.mp hzero)
    have hval : (j : ℝ) = (k : ℝ) := by linarith
    exact hjk (Fin.ext (Nat.cast_injective hval)).symm
  have hexp_eq : Real.exp r₁ = Real.exp r₂ :=
    mul_right_cancel₀ hc_ne (heq₁.trans heq₂.symm)
  exact Real.exp_injective hexp_eq

/-- Every tie boundary set `\mathscr{E}_j` of the three-class extreme-value family has measure
zero under every class measure `μ_ℓ`. -/
theorem classMeasure_tieBoundarySet_threeClassExtremeValue_eq_zero (j ℓ : Fin 3) :
    classMeasure volume threeClassExtremeValueFamily ℓ
      (tieBoundarySet sarsCov2SamplePrevalence threeClassExtremeValueFamily j) = 0 := by
  let q := sarsCov2SamplePrevalence
  let P := threeClassExtremeValueFamily
  let E : Fin 3 → Set ℝ := fun k ↦ {r : ℝ | q k * P k r = q j * P j r}
  have hsub : tieBoundarySet q P j ⊆ ⋃ k ∈ Finset.univ.erase j, E k := by
    intro r hr
    rw [mem_tieBoundarySet_iff] at hr
    rcases hr with ⟨k, hkj, hkeq, _⟩
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩, hkeq⟩⟩
  have hP := isClassDensityFamily_threeClassExtremeValueFamily
  have hmeas_E : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_eq_fun (measurable_const.mul (hP.measurable k))
      (measurable_const.mul (hP.measurable j))
  have hzero_E : ∀ k ≠ j, ∫ r in E k, P ℓ r = 0 := by
    intro k hkj
    have hvol : volume (E k) = 0 :=
      (subsingleton_eq_weighted_threeClassExtremeValue hkj).measure_zero volume
    rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]
  have hle : classMeasure volume P ℓ (tieBoundarySet q P j) ≤
      ∑ k ∈ Finset.univ.erase j, ∫ r in E k, P ℓ r := by
    rw [classMeasure_apply]
    calc
      ∫ r in tieBoundarySet q P j, P ℓ r
        ≤ ∫ r in ⋃ k ∈ Finset.univ.erase j, E k, P ℓ r :=
          setIntegral_mono_set (hP.integrable ℓ).integrableOn
            (Eventually.of_forall (hP.nonneg ℓ)) (Eventually.of_forall hsub)
      _ ≤ ∑ k ∈ Finset.univ.erase j, ∫ r in E k, P ℓ r := by
          rw [← integral_indicator (Finset.measurableSet_biUnion _ fun k _ ↦ hmeas_E k)]
          have hsum_ind : ∑ k ∈ Finset.univ.erase j, ∫ r in E k, P ℓ r =
              ∫ r, ∑ k ∈ Finset.univ.erase j, (E k).indicator (P ℓ) r := by
            rw [integral_finsetSum _ fun k _ ↦ (hP.integrable ℓ).indicator (hmeas_E k)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← integral_indicator (hmeas_E k)]
          rw [hsum_ind]
          refine integral_mono
            ((hP.integrable ℓ).indicator (Finset.measurableSet_biUnion _ fun k _ ↦ hmeas_E k))
            (integrable_finsetSum _ fun k _ ↦ (hP.integrable ℓ).indicator (hmeas_E k))
            fun r ↦ ?_
          by_cases hr : r ∈ ⋃ k ∈ Finset.univ.erase j, E k
          · rw [Set.indicator_of_mem hr]
            simp only [Set.mem_iUnion, exists_prop] at hr
            rcases hr with ⟨k₀, hk₀, hrk₀⟩
            calc
              P ℓ r = (E k₀).indicator (P ℓ) r := (Set.indicator_of_mem hrk₀ (P ℓ)).symm
              _ ≤ ∑ k ∈ Finset.univ.erase j, (E k).indicator (P ℓ) r :=
                Finset.single_le_sum
                  (fun k _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg ℓ x) r) hk₀
          · rw [Set.indicator_of_notMem hr]
            exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg ℓ x) r
  have hsum0 : ∑ k ∈ Finset.univ.erase j, ∫ r in E k, P ℓ r = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hzero_E k (Finset.mem_erase.mp hk).1
  exact le_antisymm (hle.trans_eq hsum0)
    (by rw [classMeasure_apply]; exact integral_nonneg (hP.nonneg ℓ))

/-- Unconditional non-degenerate joint-hypothesis witness for Appendix A Lemma 1:
`sarsCov2SamplePrevalence` and `threeClassExtremeValueFamily` satisfy every hypothesis of
`strictOptimalDomain_minimizes_loss` and `isAdmissiblePartition_strictOptimalDomain`. -/
theorem exists_nondegenerate_lemma1_witness :
    IsPrevalence sarsCov2SamplePrevalence ∧
      IsClassDensityFamily volume threeClassExtremeValueFamily ∧
      (∀ j ℓ : Fin 3, classMeasure volume threeClassExtremeValueFamily ℓ
        (tieBoundarySet sarsCov2SamplePrevalence threeClassExtremeValueFamily j) = 0) ∧
      IsAdmissiblePartition volume threeClassExtremeValueFamily
        (strictOptimalDomain sarsCov2SamplePrevalence threeClassExtremeValueFamily) ∧
      ∀ {Dhat : Fin 3 → Set ℝ},
        IsAdmissiblePartition volume threeClassExtremeValueFamily Dhat →
          classificationLoss volume sarsCov2SamplePrevalence threeClassExtremeValueFamily
            (strictOptimalDomain sarsCov2SamplePrevalence threeClassExtremeValueFamily) ≤
          classificationLoss volume sarsCov2SamplePrevalence threeClassExtremeValueFamily Dhat :=
  ⟨isPrevalence_sarsCov2SamplePrevalence,
   isClassDensityFamily_threeClassExtremeValueFamily,
   classMeasure_tieBoundarySet_threeClassExtremeValue_eq_zero,
   isAdmissiblePartition_strictOptimalDomain sarsCov2SamplePrevalence threeClassExtremeValueFamily
     isClassDensityFamily_threeClassExtremeValueFamily
     classMeasure_tieBoundarySet_threeClassExtremeValue_eq_zero,
   fun hDhat ↦ strictOptimalDomain_minimizes_loss isPrevalence_sarsCov2SamplePrevalence
     isClassDensityFamily_threeClassExtremeValueFamily
     classMeasure_tieBoundarySet_threeClassExtremeValue_eq_zero hDhat⟩

/-- Concrete three-interval measurable partition `{(-∞, 0], (0, 2], (2, ∞)}` of `ℝ`. -/
@[expose] def threeClassTestPartition : Fin 3 → Set ℝ :=
  ![Set.Iic 0, Set.Ioc 0 2, Set.Ioi 2]

lemma threeClassTestPartition_def :
    threeClassTestPartition = ![Set.Iic 0, Set.Ioc 0 2, Set.Ioi 2] :=
  rfl

/-- `threeClassTestPartition` is a strict measurable partition of `ℝ`. -/
theorem isMeasurablePartition_threeClassTestPartition :
    IsMeasurablePartition threeClassTestPartition := by
  rw [isMeasurablePartition_def]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact measurableSet_Iic
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      simp [threeClassTestPartition] at hx1 hx2
      linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases h0 : x ≤ 0
    · exact ⟨0, by simpa [threeClassTestPartition] using h0⟩
    · by_cases h2 : x ≤ 2
      · exact ⟨1, by simpa [threeClassTestPartition] using ⟨lt_of_not_ge h0, h2⟩⟩
      · exact ⟨2, by simpa [threeClassTestPartition] using lt_of_not_ge h2⟩

private lemma hasDerivAt_neg_exp_neg_exp (μ r : ℝ) :
    HasDerivAt (fun x ↦ -Real.exp (-Real.exp (x - μ))) (extremeValuePDF μ 1 r) r := by
  have h1 : HasDerivAt (fun x ↦ x - μ) 1 r := (hasDerivAt_id r).sub_const μ
  have h2 : HasDerivAt (fun x ↦ Real.exp (x - μ)) (Real.exp (r - μ) * 1) r := h1.exp
  have h3 : HasDerivAt (fun x ↦ -Real.exp (x - μ)) (-(Real.exp (r - μ) * 1)) r := h2.neg
  have h4 : HasDerivAt (fun x ↦ Real.exp (-Real.exp (x - μ)))
      (Real.exp (-Real.exp (r - μ)) * -(Real.exp (r - μ) * 1)) r := h3.exp
  convert h4.neg using 1
  rw [extremeValuePDF_eq_formula zero_lt_one r]
  ring

/-- Lower-tail cumulative integral `∫_{-∞}^a extremeValuePDF μ 1 r dr = 1 - exp(-exp(a - μ))`. -/
theorem integral_Iic_extremeValuePDF_one (μ a : ℝ) :
    ∫ r in Set.Iic a, extremeValuePDF μ 1 r = 1 - Real.exp (-Real.exp (a - μ)) := by
  have hlim : Tendsto (fun r ↦ -Real.exp (-Real.exp (r - μ))) atBot (nhds (-1)) := by
    have hsub : Tendsto (fun r ↦ r - μ) atBot atBot :=
      tendsto_atBot_add_const_right atBot (-μ) tendsto_id
    have hexp1 : Tendsto (fun r ↦ Real.exp (r - μ)) atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsub
    have hexp2 : Tendsto (fun r ↦ Real.exp (-Real.exp (r - μ))) atBot (nhds (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp (by simpa using hexp1.neg)
    rw [Real.exp_zero] at hexp2
    exact hexp2.neg
  have hcont : Continuous (fun r ↦ -Real.exp (-Real.exp (r - μ))) := by fun_prop
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto
    (f := fun r ↦ -Real.exp (-Real.exp (r - μ)))
    (f' := extremeValuePDF μ 1)
    (a := a)
    hcont.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_exp μ r)
    (integrable_extremeValuePDF μ zero_lt_one).integrableOn
    hlim
  rw [hftc]
  ring

/-- Interval integral `∫_a^b extremeValuePDF μ 1 r dr = exp(-exp(a - μ)) - exp(-exp(b - μ))`. -/
theorem integral_Ioc_extremeValuePDF_one (μ a b : ℝ) (hab : a ≤ b) :
    ∫ r in Set.Ioc a b, extremeValuePDF μ 1 r =
      Real.exp (-Real.exp (a - μ)) - Real.exp (-Real.exp (b - μ)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_neg_exp_neg_exp μ r)
      (integrable_extremeValuePDF μ zero_lt_one).intervalIntegrable]
  ring

/-- Upper-tail integral `∫_b^∞ extremeValuePDF μ 1 r dr = exp(-exp(b - μ))`. -/
theorem integral_Ioi_extremeValuePDF_one (μ b : ℝ) :
    ∫ r in Set.Ioi b, extremeValuePDF μ 1 r = Real.exp (-Real.exp (b - μ)) := by
  have hlim : Tendsto (fun r ↦ -Real.exp (-Real.exp (r - μ))) atTop (nhds 0) := by
    have hsub : Tendsto (fun r ↦ r - μ) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-μ) tendsto_id
    have hexp1 : Tendsto (fun r ↦ Real.exp (r - μ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hsub
    have hexp2 : Tendsto (fun r ↦ Real.exp (-Real.exp (r - μ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hexp1)
    simpa using hexp2.neg
  have hcont : Continuous (fun r ↦ -Real.exp (-Real.exp (r - μ))) := by fun_prop
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun r ↦ -Real.exp (-Real.exp (r - μ)))
    (f' := extremeValuePDF μ 1)
    (a := b)
    hcont.continuousWithinAt
    (fun r _ ↦ hasDerivAt_neg_exp_neg_exp μ r)
    (integrable_extremeValuePDF μ zero_lt_one).integrableOn
    hlim
  rw [hftc]
  ring

/-- The reduced `2 × 2` matrix `P - P_3` for `threeClassExtremeValueFamily` on
`threeClassTestPartition` has strictly positive determinant and is therefore invertible. -/
theorem isUnit_det_reducedClassMatrix_threeClassExtremeValue :
    IsUnit (reducedClassMatrix (domainClassMatrix volume
      threeClassExtremeValueFamily threeClassTestPartition)).det := by
  refine isUnit_iff_ne_zero.mpr (ne_of_gt ?_)
  rw [Matrix.det_fin_two]
  simp only [reducedClassMatrix_apply, domainClassMatrix_apply, threeClassExtremeValueFamily_apply,
    threeClassTestPartition, Fin.castSucc_zero, Fin.castSucc_one, Fin.last,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [integral_Iic_extremeValuePDF_one, integral_Iic_extremeValuePDF_one,
    integral_Iic_extremeValuePDF_one,
    integral_Ioc_extremeValuePDF_one 0 0 2 (by norm_num),
    integral_Ioc_extremeValuePDF_one 1 0 2 (by norm_num),
    integral_Ioc_extremeValuePDF_one 2 0 2 (by norm_num)]
  simp only [sub_zero, zero_sub, sub_self, Real.exp_zero]
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  set a : ℝ := Real.exp (-1)
  set b : ℝ := Real.exp (-Real.exp (-1))
  set c : ℝ := Real.exp (-Real.exp (-2))
  set d : ℝ := Real.exp (-Real.exp 1)
  set f : ℝ := Real.exp (-Real.exp 2)
  have halg :
      (1 - a - (1 - c)) * (b - d - (c - a)) - (1 - b - (1 - c)) * (a - f - (c - a)) =
        a * (b - a) + (a - c) * d + (c - b) * f := by
    ring
  rw [halg]
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (2.719 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have ha_pos : 0 < a := Real.exp_pos (-1)
  have ha_inv : a * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have ha_lo : (0.3677 : ℝ) < a := by nlinarith
  have ha_hi : a < (0.3680 : ℝ) := by nlinarith
  have hb_lo : 1 - a ≤ b := by
    have := Real.add_one_le_exp (-a)
    linarith
  have hb_lt_one : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_neg2 : Real.exp (-2) = a ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hc_lo : 1 - a ^ 2 ≤ c := by
    have := Real.add_one_le_exp (-Real.exp (-2))
    linarith
  have hc_lt_one : c < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [Real.exp_pos (-2)]
  have hb_lt_c : b < c := by
    rw [Real.exp_lt_exp]
    nlinarith
  have hd_pos : 0 < d := Real.exp_pos _
  have hd_lt : d < a ^ 2 := by
    rw [← hexp_neg2, Real.exp_lt_exp]
    linarith
  have hf_pos : 0 < f := Real.exp_pos _
  nlinarith

/-- Unconditional non-degenerate joint-hypothesis witness for prevalence estimation and Monte
Carlo convergence: on the infinite product probability space `ℕ → ℝ` equipped with
`Measure.infinitePi` of `mixtureMeasure volume sarsCov2SamplePrevalence
threeClassExtremeValueFamily`, all hypotheses of `integral_estimatePrevalence_of_law` and
`tendsto_mse_estimatePrevalence_of_law` hold simultaneously. -/
theorem exists_nondegenerate_prevalenceEstimation_witness :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (ℙ : Measure Ω₀) (X : ℕ → Ω₀ → ℝ),
      IsProbabilityMeasure ℙ ∧
      ProbabilityTheory.iIndepFun X ℙ ∧
      (∀ s, Measurable (X s)) ∧
      (∀ s, ℙ.map (X s) =
        mixtureMeasure volume sarsCov2SamplePrevalence threeClassExtremeValueFamily) ∧
      IsPrevalence sarsCov2SamplePrevalence ∧
      IsClassDensityFamily volume threeClassExtremeValueFamily ∧
      IsMeasurablePartition threeClassTestPartition ∧
      IsUnit (reducedClassMatrix (domainClassMatrix volume
        threeClassExtremeValueFamily threeClassTestPartition)).det ∧
      (∀ {S : ℕ}, 0 < S → ∀ k : Fin 3,
        ∫ ω, estimatePrevalence
          (domainClassMatrix volume threeClassExtremeValueFamily threeClassTestPartition)
          (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω)
            threeClassTestPartition j) k ∂ℙ = sarsCov2SamplePrevalence k) ∧
      (∀ k : Fin 3,
        Filter.Tendsto
          (fun S : ℕ ↦ ∫ ω, (estimatePrevalence
            (domainClassMatrix volume threeClassExtremeValueFamily threeClassTestPartition)
            (fun j ↦ empiricalDomainProb (fun s : Fin S ↦ X s ω)
              threeClassTestPartition j) k - sarsCov2SamplePrevalence k) ^ 2 ∂ℙ)
          Filter.atTop (nhds 0)) := by
  let μmix := mixtureMeasure volume sarsCov2SamplePrevalence threeClassExtremeValueFamily
  have : IsProbabilityMeasure μmix :=
    isProbabilityMeasure_mixtureMeasure isPrevalence_sarsCov2SamplePrevalence
      isClassDensityFamily_threeClassExtremeValueFamily
  let ℙ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μmix)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦ ω s
  have hX_indep : ProbabilityTheory.iIndepFun X ℙ :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦ measurable_pi_apply s
  have hX_law : ∀ s, ℙ.map (X s) = μmix :=
    fun s ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ μmix) s
  have hpart := isMeasurablePartition_threeClassTestPartition
  have hdet := isUnit_det_reducedClassMatrix_threeClassExtremeValue
  refine ⟨ℕ → ℝ, inferInstance, ℙ, X, inferInstance, hX_indep, hX_meas, hX_law,
    isPrevalence_sarsCov2SamplePrevalence, isClassDensityFamily_threeClassExtremeValueFamily,
    hpart, hdet, ?_, ?_⟩
  · intro S hS k
    exact integral_estimatePrevalence_of_law isPrevalence_sarsCov2SamplePrevalence
      isClassDensityFamily_threeClassExtremeValueFamily hpart.measurableSet hdet hX_meas
      hX_law hS k
  · intro k
    exact tendsto_mse_estimatePrevalence_of_law isPrevalence_sarsCov2SamplePrevalence
      isClassDensityFamily_threeClassExtremeValueFamily hpart.measurableSet hdet hX_indep
      hX_meas hX_law k

/-- Unconditional non-degenerate Section 5.2 witness exhibiting both a multipoint (`r = 0`, where
optimal local accuracy attains `1 / 3`) and a non-multipoint (`r = 1`, where optimal local
accuracy is strictly greater than `1 / 3`) for the three-class extreme-value family. -/
theorem exists_nondegenerate_multipoint_witness :
    ∃ q : Fin 3 → ℝ,
      IsPrevalence q ∧
      0 < mixtureDensity q threeClassExtremeValueFamily 0 ∧
      IsMultipoint q threeClassExtremeValueFamily 0 ∧
      localAccuracy q threeClassExtremeValueFamily
        (optimalDomain q threeClassExtremeValueFamily) 0 = 1 / 3 ∧
      0 < mixtureDensity q threeClassExtremeValueFamily 1 ∧
      ¬ IsMultipoint q threeClassExtremeValueFamily 1 ∧
      1 / 3 < localAccuracy q threeClassExtremeValueFamily
        (optimalDomain q threeClassExtremeValueFamily) 1 := by
  let P := threeClassExtremeValueFamily
  let Z : ℝ := ∑ i : Fin 3, (P i 0)⁻¹
  let q : Fin 3 → ℝ := fun j ↦ (P j 0)⁻¹ / Z
  have hP_pos : ∀ i r, 0 < P i r := fun _ r ↦ extremeValuePDF_pos zero_lt_one r
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hP_pos i 0)) Finset.univ_nonempty
  have hq : IsPrevalence q := by
    rw [isPrevalence_def]
    refine ⟨fun j ↦ div_nonneg (inv_nonneg.mpr (hP_pos j 0).le) hZ_pos.le, ?_⟩
    simp only [q, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hqP0 : ∀ j : Fin 3, q j * P j 0 = Z⁻¹ := by
    intro j
    simp only [q]
    rw [div_eq_mul_inv, mul_right_comm, inv_mul_cancel₀ (hP_pos j 0).ne', one_mul]
  have hmp0 : IsMultipoint q P 0 := fun i j ↦ (hqP0 i).trans (hqP0 j).symm
  have hQ0 : 0 < mixtureDensity q P 0 := by
    rw [mixtureDensity_apply]
    simp_rw [hqP0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    positivity
  have hacc0 : localAccuracy q P (optimalDomain q P) 0 = 1 / 3 := by
    have h := (optimalLocalAccuracy_eq_inv_iff_isMultipoint (μ := volume)
      (by decide : 0 < 3) hq isClassDensityFamily_threeClassExtremeValueFamily hQ0).mpr hmp0
    norm_num at h
    exact h
  have hQ1 : 0 < mixtureDensity q P 1 := by
    rw [mixtureDensity_apply]
    refine Finset.sum_pos (fun j _ ↦ mul_pos ?_ (hP_pos j 1)) Finset.univ_nonempty
    exact div_pos (inv_pos.mpr (hP_pos j 0)) hZ_pos
  have hnotmp1 : ¬ IsMultipoint q P 1 := by
    intro hmp1
    have heq0 := hqP0 0
    have heq1 := hqP0 1
    have heq01 : q 0 * P 0 1 = q 1 * P 1 1 := hmp1 0 1
    have hq0_pos : 0 < q 0 := div_pos (inv_pos.mpr (hP_pos 0 0)) hZ_pos
    have hq1_pos : 0 < q 1 := div_pos (inv_pos.mpr (hP_pos 1 0)) hZ_pos
    have hlog0 : Real.log (q 0) - Real.log (q 1) = -1 - Real.exp (-1) + Real.exp 0 := by
      have h := congrArg Real.log (heq0.trans heq1.symm)
      simp only [P, threeClassExtremeValueFamily_apply, extremeValuePDF_eq_formula zero_lt_one,
        div_one, one_mul, Fin.val_zero, Fin.val_one, Nat.cast_zero, sub_zero,
        Nat.cast_one, zero_sub] at h
      rw [Real.log_mul hq0_pos.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
        Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp,
        Real.log_mul hq1_pos.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
        Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at h
      linarith
    have hlog1 : Real.log (q 0) - Real.log (q 1) = -1 - Real.exp 0 + Real.exp 1 := by
      have h := congrArg Real.log heq01
      simp only [P, threeClassExtremeValueFamily_apply, extremeValuePDF_eq_formula zero_lt_one,
        div_one, one_mul, Fin.val_zero, Fin.val_one, Nat.cast_zero, sub_zero,
        Nat.cast_one, sub_self] at h
      rw [Real.log_mul hq0_pos.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
        Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp,
        Real.log_mul hq1_pos.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
        Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at h
      linarith
    have he1 := Real.exp_one_gt_d9
    have hen1 := Real.exp_pos (-1)
    rw [Real.exp_zero] at hlog0 hlog1
    linarith
  have hacc1 : 1 / 3 < localAccuracy q P (optimalDomain q P) 1 := by
    have hle := one_div_le_optimalLocalAccuracy (μ := volume) (by decide : 0 < 3) hq
      isClassDensityFamily_threeClassExtremeValueFamily hQ1
    have hne := (optimalLocalAccuracy_eq_inv_iff_isMultipoint (μ := volume) (by decide : 0 < 3) hq
      isClassDensityFamily_threeClassExtremeValueFamily hQ1).not.mpr hnotmp1
    norm_num at hle hne
    exact lt_of_le_of_ne hle (Ne.symm hne)
  exact ⟨q, hq, hQ0, hmp0, hacc0, hQ1, hnotmp1, hacc1⟩

end NonDegenerateWitnesses

end Papers.arxiv_2210_02366
