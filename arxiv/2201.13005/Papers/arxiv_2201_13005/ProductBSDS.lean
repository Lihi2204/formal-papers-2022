module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Watanabe, "On Sub-optimality of Random
   Binning for Distributed Hypothesis Testing", arXiv:2201.13005 (v1),
   https://arxiv.org/abs/2201.13005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2201_13005.BSDS
public import Papers.arxiv_2201_13005.NormalizedLLR

import PaperLib.InformationTheory.Entropy.DistributedTesting.BinningAchievability
import PaperLib.InformationTheory.Entropy.DistributedTesting.Converse
import PaperLib.InformationTheory.Entropy.DistributedTesting.IProjection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Product of Binary Symmetric Double Sources (BSDS)

This module formalizes Section V ("Product of BSDS") of Shun Watanabe, *"On Sub-optimality of Random
Binning for Distributed Hypothesis Testing"* (`arXiv:2201.13005v1`), under standard Lean axioms:

1. **Product BSDS joint distribution (`prodBSDSPMF`)**: the product source
   $P_{XY} = P_{X_1 Y_1} \times P_{X_2 Y_2}$ on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` formed from
   two independent BSDS components with crossover parameters `p₁, p₂ : unitInterval`, uniform
   marginals (`prodBSDSPMF_map_fst`, `prodBSDSPMF_map_snd`), conditional entropy additivity
   `pmfCondEntropy (prodBSDSPMF p₁ p₂) = Real.binEntropy (p₁ : ℝ) + Real.binEntropy (p₂ : ℝ)`
   (`pmfCondEntropy_prodBSDSPMF`), and Kullback–Leibler divergence additivity
   `klDiv (prodBSDSPMF p₁ p₂).toMeasure (prodBSDSPMF q₁ q₂).toMeasure =`
   `binaryKL p₁ q₁ + binaryKL p₂ q₂` (`klDiv_prodBSDSPMF`).
2. **Additive decomposition of `normalizedLLR`**: for interior parameters `0 < p₁, p₂, q₁, q₂ < 1`,
   `normalizedLLR (prodBSDSPMF p₁ p₂) (prodBSDSPMF q₁ q₂) (0, 0) (x₁, x₂) (y₁, y₂)` splits as
   `normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 x₁ y₁ +`
   `normalizedLLR (bsdsPMF p₂) (bsdsPMF q₂) 0 x₂ y₂` (`normalizedLLR_prodBSDSPMF`).
3. **Reversely aligned parameters ($p_1 = q_2, p_2 = q_1$ with $p_1 \neq q_1$)**:
   - Exact $4 \times 4$ matrix evaluation of `normalizedLLR` in terms of
     $a = \hat{\Lambda}_1(0, 1) \neq 0$ (`prodBSDS_reverselyAligned_normalizedLLR_entries`).
   - Pairwise distinctness of all four rows (`prodBSDS_reverselyAligned_row_ne`), necessity of
     no quantization (`prodBSDS_reverselyAligned_no_quantization`,
     `prodBSDS_reverselyAligned_no_quantization_sha`), and equivalence of the SHA exponent with the
     unquantized binning exponent
      (`prodBSDS_reverselyAligned_shaExponent_eq_binningExponent_of_attain`).
4. **Closed-form binning exponent and unconditional SHA critical rate threshold**:
   - Membership `prodBSDSPMF q₁ p₁ ∈ noQuantBinningConstraintSet (prodBSDSPMF p₁ q₁)`
     (`prodBSDS_reverselyAligned_mem_constraintSet`).
   - Closed-form formula `binningExponent_prodBSDS_reverselyAligned`, critical-rate threshold
     equivalence `sha_criticalRate_prodBSDS_reverselyAligned_iff`, general-channel SHA saturation
     threshold `prodBSDS_reverselyAligned_sha_attain_iff`, and unconditional upper bound
     `criticalRate_prodBSDS_reverselyAligned_le`.

## Main declarations

- `Papers.arxiv_2201_13005.prodBSDSPMF`
- `Papers.arxiv_2201_13005.pmfCondEntropy_prodBSDSPMF`,
  `Papers.arxiv_2201_13005.klDiv_prodBSDSPMF`
- `Papers.arxiv_2201_13005.normalizedLLR_prodBSDSPMF`
- `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_normalizedLLR_entries`,
  `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_row_ne`,
  `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_no_quantization`,
  `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_no_quantization_sha`,
  `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_shaExponent_eq_binningExponent_of_attain`
- `Papers.arxiv_2201_13005.binningExponent_prodBSDS_reverselyAligned`,
  `Papers.arxiv_2201_13005.sha_criticalRate_prodBSDS_reverselyAligned_iff`,
  `Papers.arxiv_2201_13005.prodBSDS_reverselyAligned_sha_attain_iff`,
  `Papers.arxiv_2201_13005.criticalRate_prodBSDS_reverselyAligned_le`

## Source correspondence

Formalizes `isit2022hypo.tex` (`arXiv:2201.13005v1`), Section V,
eq. (9).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Set

namespace Papers.arxiv_2201_13005

/-! ### Product BSDS joint distribution and basic information quantities -/

section ProductBSDSDefinition

/-- Product of two Binary Symmetric Double Sources (BSDS) on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`
with crossover parameters `p₁, p₂ : unitInterval`:
$P_{XY}((x_1, x_2), (y_1, y_2)) = P_{X_1 Y_1}(x_1, y_1) P_{X_2 Y_2}(x_2, y_2)$. -/
@[expose] def prodBSDSPMF (p₁ p₂ : unitInterval) : PMF ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  (bsdsPMF p₁).bind fun z₁ ↦ (bsdsPMF p₂).map fun z₂ ↦ ((z₁.1, z₂.1), (z₁.2, z₂.2))

/-- Definitional unfolding of `prodBSDSPMF`. -/
lemma prodBSDSPMF_def (p₁ p₂ : unitInterval) :
    prodBSDSPMF p₁ p₂ =
      (bsdsPMF p₁).bind fun z₁ ↦ (bsdsPMF p₂).map fun z₂ ↦ ((z₁.1, z₂.1), (z₁.2, z₂.2)) := rfl

/-- Pointwise evaluation of `prodBSDSPMF p₁ p₂` at `((x₁, x₂), (y₁, y₂))`. -/
@[simp]
theorem prodBSDSPMF_apply (p₁ p₂ : unitInterval) (x₁ x₂ y₁ y₂ : Fin 2) :
    prodBSDSPMF p₁ p₂ ((x₁, x₂), (y₁, y₂)) = bsdsPMF p₁ (x₁, y₁) * bsdsPMF p₂ (x₂, y₂) := by
  rw [prodBSDSPMF_def, PMF.bind_apply, tsum_eq_single (x₁, y₁)]
  · rw [PMF.map_apply, tsum_eq_single (x₂, y₂)]
    · simp
    · intro z₂ hz₂
      have hne : ((x₁, x₂), (y₁, y₂)) ≠ ((x₁, z₂.1), (y₁, z₂.2)) := by
        intro h
        apply hz₂
        exact Prod.ext (congrArg (fun w ↦ w.1.2) h).symm (congrArg (fun w ↦ w.2.2) h).symm
      rw [ite_eq_right hne]
  · intro z₁ hz₁
    have hzero : ((bsdsPMF p₂).map fun z₂ ↦ ((z₁.1, z₂.1), (z₁.2, z₂.2)))
        ((x₁, x₂), (y₁, y₂)) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun z₂ ↦ ?_
      have hne : ((x₁, x₂), (y₁, y₂)) ≠ ((z₁.1, z₂.1), (z₁.2, z₂.2)) := by
        intro h
        apply hz₁
        exact Prod.ext (congrArg (fun w ↦ w.1.1) h).symm (congrArg (fun w ↦ w.2.1) h).symm
      rw [ite_eq_right hne]
    rw [hzero, mul_zero]

private lemma prodBSDSPMF_apply_pair (p₁ p₂ : unitInterval)
    (z : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    prodBSDSPMF p₁ p₂ z = bsdsPMF p₁ (z.1.1, z.2.1) * bsdsPMF p₂ (z.1.2, z.2.2) :=
  prodBSDSPMF_apply p₁ p₂ z.1.1 z.1.2 z.2.1 z.2.2

/-- For interior crossover parameters `0 < (p₁ : ℝ) < 1` and `0 < (p₂ : ℝ) < 1`,
`prodBSDSPMF p₁ p₂` has full support on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`. -/
theorem prodBSDSPMF_ne_zero {p₁ p₂ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hp₂0 : 0 < (p₂ : ℝ)) (hp₂1 : (p₂ : ℝ) < 1)
    (z : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    prodBSDSPMF p₁ p₂ z ≠ 0 := by
  rw [prodBSDSPMF_apply_pair]
  exact mul_ne_zero (bsdsPMF_ne_zero hp₁0 hp₁1 _) (bsdsPMF_ne_zero hp₂0 hp₂1 _)

/-- The first marginal of `prodBSDSPMF p₁ p₂` is uniform on `Fin 2 × Fin 2`. -/
theorem prodBSDSPMF_map_fst (p₁ p₂ : unitInterval) :
    (prodBSDSPMF p₁ p₂).map Prod.fst = PMF.uniformFintype (Fin 2 × Fin 2) := by
  ext ⟨x₁, x₂⟩
  rw [PMF.map_fst_apply_fintype, Fintype.sum_prod_type]
  simp_rw [prodBSDSPMF_apply, ← Finset.mul_sum, ← Finset.sum_mul,
    ← PMF.map_fst_apply_fintype, bsdsPMF_map_fst_apply]
  rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Pointwise evaluation of `(prodBSDSPMF p₁ p₂).map Prod.fst`. -/
theorem prodBSDSPMF_map_fst_apply (p₁ p₂ : unitInterval) (x : Fin 2 × Fin 2) :
    (prodBSDSPMF p₁ p₂).map Prod.fst x = (4 : ℝ≥0∞)⁻¹ := by
  rw [prodBSDSPMF_map_fst, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- The second marginal of `prodBSDSPMF p₁ p₂` is uniform on `Fin 2 × Fin 2`. -/
theorem prodBSDSPMF_map_snd (p₁ p₂ : unitInterval) :
    (prodBSDSPMF p₁ p₂).map Prod.snd = PMF.uniformFintype (Fin 2 × Fin 2) := by
  ext ⟨y₁, y₂⟩
  rw [PMF.map_snd_apply_fintype, Fintype.sum_prod_type]
  simp_rw [prodBSDSPMF_apply, ← Finset.mul_sum, ← Finset.sum_mul,
    ← PMF.map_snd_apply_fintype, bsdsPMF_map_snd_apply]
  rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Pointwise evaluation of `(prodBSDSPMF p₁ p₂).map Prod.snd`. -/
theorem prodBSDSPMF_map_snd_apply (p₁ p₂ : unitInterval) (y : Fin 2 × Fin 2) :
    (prodBSDSPMF p₁ p₂).map Prod.snd y = (4 : ℝ≥0∞)⁻¹ := by
  rw [prodBSDSPMF_map_snd, PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Conditional Shannon entropy $H(X_1, X_2 \mid Y_1, Y_2)$ of `prodBSDSPMF p₁ p₂` is additive:
`pmfCondEntropy (prodBSDSPMF p₁ p₂) = Real.binEntropy (p₁ : ℝ) + Real.binEntropy (p₂ : ℝ)`. -/
theorem pmfCondEntropy_prodBSDSPMF (p₁ p₂ : unitInterval) :
    pmfCondEntropy (prodBSDSPMF p₁ p₂) = Real.binEntropy (p₁ : ℝ) + Real.binEntropy (p₂ : ℝ) := by
  rw [← pmfCondEntropy_bsdsPMF p₁, ← pmfCondEntropy_bsdsPMF p₂,
    pmfCondEntropy_eq_sum, pmfCondEntropy_eq_sum, pmfCondEntropy_eq_sum]
  simp only [Fintype.sum_prod_type, prodBSDSPMF_map_snd_apply, bsdsPMF_map_snd_apply,
    prodBSDSPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hterm (x₁ x₂ y₁ y₂ : Fin 2) :
      (bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal *
          Real.log ((4 : ℝ)⁻¹ / ((bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal)) =
        (bsdsPMF p₂ (x₂, y₂)).toReal *
            ((bsdsPMF p₁ (x₁, y₁)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₁ (x₁, y₁)).toReal)) +
          (bsdsPMF p₁ (x₁, y₁)).toReal *
            ((bsdsPMF p₂ (x₂, y₂)).toReal *
              Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal)) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := bsdsPMF p₁ (x₁, y₁))) with ha₁ | ha₁
    · simp [← ha₁]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := bsdsPMF p₂ (x₂, y₂))) with ha₂ | ha₂
    · simp [← ha₂]
    have hr : (4 : ℝ)⁻¹ / ((bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal) =
        ((2 : ℝ)⁻¹ / (bsdsPMF p₁ (x₁, y₁)).toReal) *
          ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal) := by
      field_simp
      norm_num
    have hr₁ : 0 < (2 : ℝ)⁻¹ / (bsdsPMF p₁ (x₁, y₁)).toReal := div_pos (by norm_num) ha₁
    have hr₂ : 0 < (2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal := div_pos (by norm_num) ha₂
    rw [hr, Real.log_mul hr₁.ne' hr₂.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : (∑ y₁ : Fin 2, ∑ x₁ : Fin 2, (bsdsPMF p₁ (x₁, y₁)).toReal) = 1 := by
    have h := (bsdsPMF p₁).sum_toReal_eq_one
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    exact h
  have hsum2 : (∑ y₂ : Fin 2, ∑ x₂ : Fin 2, (bsdsPMF p₂ (x₂, y₂)).toReal) = 1 := by
    have h := (bsdsPMF p₂).sum_toReal_eq_one
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h
    exact h
  have hleft :
      (∑ y₁ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
        (bsdsPMF p₂ (x₂, y₂)).toReal *
          ((bsdsPMF p₁ (x₁, y₁)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₁ (x₁, y₁)).toReal))) =
      ∑ y₁ : Fin 2, ∑ x₁ : Fin 2,
        (bsdsPMF p₁ (x₁, y₁)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₁ (x₁, y₁)).toReal) := by
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    rw [hsum2, one_mul]
  have hright :
      (∑ y₁ : Fin 2, ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
        (bsdsPMF p₁ (x₁, y₁)).toReal *
          ((bsdsPMF p₂ (x₂, y₂)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal))) =
      ∑ y₂ : Fin 2, ∑ x₂ : Fin 2,
        (bsdsPMF p₂ (x₂, y₂)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    have hswap :
        (∑ y₁ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
          (bsdsPMF p₁ (x₁, y₁)).toReal *
            ((bsdsPMF p₂ (x₂, y₂)).toReal * Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal))) =
        ∑ x₂ : Fin 2, ∑ y₁ : Fin 2, ∑ x₁ : Fin 2,
          (bsdsPMF p₁ (x₁, y₁)).toReal *
            ((bsdsPMF p₂ (x₂, y₂)).toReal *
              Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal)) := by
      have hinner :
          (∑ y₁ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2,
            (bsdsPMF p₁ (x₁, y₁)).toReal *
              ((bsdsPMF p₂ (x₂, y₂)).toReal *
                Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal))) =
          ∑ y₁ : Fin 2, ∑ x₂ : Fin 2, ∑ x₁ : Fin 2,
            (bsdsPMF p₁ (x₁, y₁)).toReal *
              ((bsdsPMF p₂ (x₂, y₂)).toReal *
                Real.log ((2 : ℝ)⁻¹ / (bsdsPMF p₂ (x₂, y₂)).toReal)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hinner, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    rw [hsum1, one_mul]
  rw [hleft, hright]

/-- Kullback–Leibler divergence $D(P_{XY} \Vert Q_{XY})$ between two product BSDS distributions
splits additively across coordinates:
`klDiv (prodBSDSPMF p₁ p₂).toMeasure (prodBSDSPMF q₁ q₂).toMeasure =`
`binaryKL p₁ q₁ + binaryKL p₂ q₂`. -/
theorem klDiv_prodBSDSPMF (p₁ p₂ q₁ q₂ : unitInterval) :
    klDiv (prodBSDSPMF p₁ p₂).toMeasure (prodBSDSPMF q₁ q₂).toMeasure =
      binaryKL p₁ q₁ + binaryKL p₂ q₂ := by
  by_cases h1 : ∀ z₁ : Fin 2 × Fin 2, bsdsPMF p₁ z₁ ≠ 0 → bsdsPMF q₁ z₁ ≠ 0
  · by_cases h2 : ∀ z₂ : Fin 2 × Fin 2, bsdsPMF p₂ z₂ ≠ 0 → bsdsPMF q₂ z₂ ≠ 0
    · have h12 : ∀ z : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          prodBSDSPMF p₁ p₂ z ≠ 0 → prodBSDSPMF q₁ q₂ z ≠ 0 := by
        intro z hz
        rw [prodBSDSPMF_apply_pair, mul_ne_zero_iff] at hz ⊢
        exact ⟨h1 _ hz.1, h2 _ hz.2⟩
      have hnn1 : 0 ≤ ∑ z₁ : Fin 2 × Fin 2,
          (bsdsPMF p₁ z₁).toReal * Real.log ((bsdsPMF p₁ z₁).toReal / (bsdsPMF q₁ z₁).toReal) := by
        rw [← toReal_klDiv_pmf h1]
        exact ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ ∑ z₂ : Fin 2 × Fin 2,
          (bsdsPMF p₂ z₂).toReal * Real.log ((bsdsPMF p₂ z₂).toReal / (bsdsPMF q₂ z₂).toReal) := by
        rw [← toReal_klDiv_pmf h2]
        exact ENNReal.toReal_nonneg
      rw [klDiv_pmf_eq_ofReal_sum h12, ← klDiv_bsdsPMF p₁ q₁, klDiv_pmf_eq_ofReal_sum h1,
        ← klDiv_bsdsPMF p₂ q₂, klDiv_pmf_eq_ofReal_sum h2, ← ENNReal.ofReal_add hnn1 hnn2]
      congr 1
      simp only [Fintype.sum_prod_type, prodBSDSPMF_apply, ENNReal.toReal_mul]
      have hterm (x₁ x₂ y₁ y₂ : Fin 2) :
          (bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal *
              Real.log (((bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal) /
                ((bsdsPMF q₁ (x₁, y₁)).toReal * (bsdsPMF q₂ (x₂, y₂)).toReal)) =
            (bsdsPMF p₂ (x₂, y₂)).toReal *
                ((bsdsPMF p₁ (x₁, y₁)).toReal *
                  Real.log ((bsdsPMF p₁ (x₁, y₁)).toReal / (bsdsPMF q₁ (x₁, y₁)).toReal)) +
              (bsdsPMF p₁ (x₁, y₁)).toReal *
                ((bsdsPMF p₂ (x₂, y₂)).toReal *
                  Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal)) := by
        by_cases hp₁ : bsdsPMF p₁ (x₁, y₁) = 0
        · simp [hp₁]
        by_cases hp₂ : bsdsPMF p₂ (x₂, y₂) = 0
        · simp [hp₂]
        have ha₁ : 0 < (bsdsPMF p₁ (x₁, y₁)).toReal :=
          ENNReal.toReal_pos hp₁ ((bsdsPMF p₁).apply_ne_top _)
        have ha₂ : 0 < (bsdsPMF p₂ (x₂, y₂)).toReal :=
          ENNReal.toReal_pos hp₂ ((bsdsPMF p₂).apply_ne_top _)
        have hb₁ : 0 < (bsdsPMF q₁ (x₁, y₁)).toReal :=
          ENNReal.toReal_pos (h1 _ hp₁) ((bsdsPMF q₁).apply_ne_top _)
        have hb₂ : 0 < (bsdsPMF q₂ (x₂, y₂)).toReal :=
          ENNReal.toReal_pos (h2 _ hp₂) ((bsdsPMF q₂).apply_ne_top _)
        have hr : ((bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal) /
              ((bsdsPMF q₁ (x₁, y₁)).toReal * (bsdsPMF q₂ (x₂, y₂)).toReal) =
            ((bsdsPMF p₁ (x₁, y₁)).toReal / (bsdsPMF q₁ (x₁, y₁)).toReal) *
              ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal) := by
          field_simp
        rw [hr, Real.log_mul (div_pos ha₁ hb₁).ne' (div_pos ha₂ hb₂).ne']
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum1 : (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, (bsdsPMF p₁ (x₁, y₁)).toReal) = 1 := by
        have h := (bsdsPMF p₁).sum_toReal_eq_one
        rwa [Fintype.sum_prod_type] at h
      have hsum2 : (∑ x₂ : Fin 2, ∑ y₂ : Fin 2, (bsdsPMF p₂ (x₂, y₂)).toReal) = 1 := by
        have h := (bsdsPMF p₂).sum_toReal_eq_one
        rwa [Fintype.sum_prod_type] at h
      have hleft :
          (∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2,
            (bsdsPMF p₂ (x₂, y₂)).toReal *
              ((bsdsPMF p₁ (x₁, y₁)).toReal *
                Real.log ((bsdsPMF p₁ (x₁, y₁)).toReal / (bsdsPMF q₁ (x₁, y₁)).toReal))) =
          ∑ x₁ : Fin 2, ∑ y₁ : Fin 2,
            (bsdsPMF p₁ (x₁, y₁)).toReal *
              Real.log ((bsdsPMF p₁ (x₁, y₁)).toReal / (bsdsPMF q₁ (x₁, y₁)).toReal) := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        simp_rw [← Finset.sum_mul]
        rw [hsum2, one_mul]
      have hright :
          (∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2,
            (bsdsPMF p₁ (x₁, y₁)).toReal *
              ((bsdsPMF p₂ (x₂, y₂)).toReal *
                Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal))) =
          ∑ x₂ : Fin 2, ∑ y₂ : Fin 2,
            (bsdsPMF p₂ (x₂, y₂)).toReal *
              Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        have hswap :
            (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2,
              (bsdsPMF p₁ (x₁, y₁)).toReal *
                ((bsdsPMF p₂ (x₂, y₂)).toReal *
                  Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal))) =
            ∑ y₂ : Fin 2, ∑ x₁ : Fin 2, ∑ y₁ : Fin 2,
              (bsdsPMF p₁ (x₁, y₁)).toReal *
                ((bsdsPMF p₂ (x₂, y₂)).toReal *
                  Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal)) := by
          have hinner :
              (∑ x₁ : Fin 2, ∑ y₁ : Fin 2, ∑ y₂ : Fin 2,
                (bsdsPMF p₁ (x₁, y₁)).toReal *
                  ((bsdsPMF p₂ (x₂, y₂)).toReal *
                    Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal))) =
              ∑ x₁ : Fin 2, ∑ y₂ : Fin 2, ∑ y₁ : Fin 2,
                (bsdsPMF p₁ (x₁, y₁)).toReal *
                  ((bsdsPMF p₂ (x₂, y₂)).toReal *
                    Real.log ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [hinner, Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        simp_rw [← Finset.sum_mul]
        rw [hsum1, one_mul]
      rw [hleft, hright]
    · push Not at h2
      obtain ⟨z₂, hp₂, hq₂⟩ := h2
      obtain ⟨z₁, hz₁⟩ := (bsdsPMF p₁).support_nonempty
      have hp₁ : bsdsPMF p₁ z₁ ≠ 0 := (bsdsPMF p₁).mem_support_iff z₁ |>.mp hz₁
      have hkl_prod :
          klDiv (prodBSDSPMF p₁ p₂).toMeasure (prodBSDSPMF q₁ q₂).toMeasure = ∞ := by
        refine klDiv_of_not_ac fun hac ↦ ?_
        have h0 : (prodBSDSPMF p₁ p₂).toMeasure {((z₁.1, z₂.1), (z₁.2, z₂.2))} = 0 := hac (by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            prodBSDSPMF_apply, hq₂, mul_zero])
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          prodBSDSPMF_apply, mul_eq_zero] at h0
        rcases h0 with h | h
        · exact hp₁ h
        · exact hp₂ h
      have hkl_two : binaryKL p₂ q₂ = ∞ := by
        rw [← klDiv_bsdsPMF]
        refine klDiv_of_not_ac fun hac ↦ ?_
        have h0 : (bsdsPMF p₂).toMeasure {z₂} = 0 := hac (by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hq₂])
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
        exact hp₂ h0
      rw [hkl_prod, hkl_two, add_top]
  · push Not at h1
    obtain ⟨z₁, hp₁, hq₁⟩ := h1
    obtain ⟨z₂, hz₂⟩ := (bsdsPMF p₂).support_nonempty
    have hp₂ : bsdsPMF p₂ z₂ ≠ 0 := (bsdsPMF p₂).mem_support_iff z₂ |>.mp hz₂
    have hkl_prod :
        klDiv (prodBSDSPMF p₁ p₂).toMeasure (prodBSDSPMF q₁ q₂).toMeasure = ∞ := by
      refine klDiv_of_not_ac fun hac ↦ ?_
      have h0 : (prodBSDSPMF p₁ p₂).toMeasure {((z₁.1, z₂.1), (z₁.2, z₂.2))} = 0 := hac (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          prodBSDSPMF_apply, hq₁, zero_mul])
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        prodBSDSPMF_apply, mul_eq_zero] at h0
      rcases h0 with h | h
      · exact hp₁ h
      · exact hp₂ h
    have hkl_one : binaryKL p₁ q₁ = ∞ := by
      rw [← klDiv_bsdsPMF]
      refine klDiv_of_not_ac fun hac ↦ ?_
      have h0 : (bsdsPMF p₁).toMeasure {z₁} = 0 := hac (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hq₁])
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h0
      exact hp₁ h0
    rw [hkl_prod, hkl_one, top_add]

end ProductBSDSDefinition

/-! ### Additive decomposition of `normalizedLLR` for product BSDS -/

section ProductBSDSNormalizedLLR

private lemma bsds_ratio_pos {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (z : Fin 2 × Fin 2) :
    0 < (bsdsPMF p z).toReal / (bsdsPMF q z).toReal :=
  div_pos (ENNReal.toReal_pos (bsdsPMF_ne_zero hp0 hp1 z) ((bsdsPMF p).apply_ne_top z))
    (ENNReal.toReal_pos (bsdsPMF_ne_zero hq0 hq1 z) ((bsdsPMF q).apply_ne_top z))

/-- Additive decomposition of `normalizedLLR` for product BSDS: for interior parameters
`0 < p₁, p₂, q₁, q₂ < 1`, the row-normalized log-likelihood ratio relative to `(0, 0)` decomposes
as the sum of the component row-normalized log-likelihood ratios relative to `0`. -/
theorem normalizedLLR_prodBSDSPMF {p₁ p₂ q₁ q₂ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hp₂0 : 0 < (p₂ : ℝ)) (hp₂1 : (p₂ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    (hq₂0 : 0 < (q₂ : ℝ)) (hq₂1 : (q₂ : ℝ) < 1)
    (x₁ x₂ y₁ y₂ : Fin 2) :
    normalizedLLR (prodBSDSPMF p₁ p₂) (prodBSDSPMF q₁ q₂) (0, 0) (x₁, x₂) (y₁, y₂) =
      normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 x₁ y₁ +
        normalizedLLR (bsdsPMF p₂) (bsdsPMF q₂) 0 x₂ y₂ := by
  rw [normalizedLLR_def, normalizedLLR_def, normalizedLLR_def]
  simp only [prodBSDSPMF_apply, ENNReal.toReal_mul]
  have hr1 :
      ((bsdsPMF p₁ (x₁, y₁)).toReal * (bsdsPMF p₂ (x₂, y₂)).toReal) /
          ((bsdsPMF q₁ (x₁, y₁)).toReal * (bsdsPMF q₂ (x₂, y₂)).toReal) =
        ((bsdsPMF p₁ (x₁, y₁)).toReal / (bsdsPMF q₁ (x₁, y₁)).toReal) *
          ((bsdsPMF p₂ (x₂, y₂)).toReal / (bsdsPMF q₂ (x₂, y₂)).toReal) := by
    field_simp
  have hr2 :
      ((bsdsPMF p₁ (x₁, 0)).toReal * (bsdsPMF p₂ (x₂, 0)).toReal) /
          ((bsdsPMF q₁ (x₁, 0)).toReal * (bsdsPMF q₂ (x₂, 0)).toReal) =
        ((bsdsPMF p₁ (x₁, 0)).toReal / (bsdsPMF q₁ (x₁, 0)).toReal) *
          ((bsdsPMF p₂ (x₂, 0)).toReal / (bsdsPMF q₂ (x₂, 0)).toReal) := by
    field_simp
  rw [hr1, hr2,
    Real.log_mul (bsds_ratio_pos hp₁0 hp₁1 hq₁0 hq₁1 (x₁, y₁)).ne'
      (bsds_ratio_pos hp₂0 hp₂1 hq₂0 hq₂1 (x₂, y₂)).ne',
    Real.log_mul (bsds_ratio_pos hp₁0 hp₁1 hq₁0 hq₁1 (x₁, 0)).ne'
      (bsds_ratio_pos hp₂0 hp₂1 hq₂0 hq₂1 (x₂, 0)).ne']
  ring

end ProductBSDSNormalizedLLR

/-! ### Reversely aligned product BSDS: 4×4 matrix and necessity of no quantization -/

section ReverselyAlignedNoQuantization

/-- Exact 4×4 matrix of `normalizedLLR` entries in the reversely aligned case: when
$p_1 = q_2$ and $p_2 = q_1$ with $0 < p_1, q_1 < 1$ and $p_1 \neq q_1$, setting
$a := \hat{\Lambda}_1(0, 1) =
\mathrm{normalizedLLR}\,(\mathrm{bsdsPMF}\,p_1)\,(\mathrm{bsdsPMF}\,q_1)\,0\,0\,1$,
we have $a \neq 0$ and the 16 entries of
`normalizedLLR (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (0, 0)` form the $4 \times 4$ matrix
$\begin{bmatrix} 0 & -a & a & 0 \\ 0 & a & a & 2a \\
0 & -a & -a & -2a \\ 0 & a & -a & 0 \end{bmatrix}$. -/
theorem prodBSDS_reverselyAligned_normalizedLLR_entries {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁) :
    let a := normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 0 1
    a ≠ 0 ∧ ∀ x₁ x₂ y₁ y₂ : Fin 2,
      normalizedLLR (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (0, 0) (x₁, x₂) (y₁, y₂) =
        match x₁, x₂, y₁, y₂ with
        | 0, 0, 0, 0 => 0
        | 0, 0, 0, 1 => -a
        | 0, 0, 1, 0 => a
        | 0, 0, 1, 1 => 0
        | 0, 1, 0, 0 => 0
        | 0, 1, 0, 1 => a
        | 0, 1, 1, 0 => a
        | 0, 1, 1, 1 => 2 * a
        | 1, 0, 0, 0 => 0
        | 1, 0, 0, 1 => -a
        | 1, 0, 1, 0 => -a
        | 1, 0, 1, 1 => -2 * a
        | 1, 1, 0, 0 => 0
        | 1, 1, 0, 1 => a
        | 1, 1, 1, 0 => -a
        | 1, 1, 1, 1 => 0 := by
  dsimp only
  have ha_eq : normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 0 1 =
      Real.log (((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁)) :=
    bsds_normalizedLLR_row_zero_one hp₁0 hp₁1 hq₁0 hq₁1
  have ha_ne : normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 0 1 ≠ 0 := by
    rw [ha_eq, ne_eq, Real.log_eq_zero]
    have hpos : 0 < ((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁) :=
      div_pos (mul_pos (by linarith) hp₁0) (mul_pos (by linarith) hq₁0)
    rintro (h0 | h1 | hm1)
    · linarith
    · rw [div_eq_one_iff_eq (mul_pos (by linarith) hq₁0).ne'] at h1
      apply hpq
      ext
      linarith
    · linarith
  refine ⟨ha_ne, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  rw [normalizedLLR_prodBSDSPMF hp₁0 hp₁1 hq₁0 hq₁1 hq₁0 hq₁1 hp₁0 hp₁1]
  have h1_01 : normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 0 1 =
      Real.log (((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁)) := ha_eq
  have h1_11 : normalizedLLR (bsdsPMF p₁) (bsdsPMF q₁) 0 1 1 =
      -Real.log (((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁)) := by
    rw [bsds_normalizedLLR_row_one_one hp₁0 hp₁1 hq₁0 hq₁1,
      ← Real.log_inv, inv_div]
  have h2_01 : normalizedLLR (bsdsPMF q₁) (bsdsPMF p₁) 0 0 1 =
      -Real.log (((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁)) := by
    rw [bsds_normalizedLLR_row_zero_one hq₁0 hq₁1 hp₁0 hp₁1,
      ← Real.log_inv, inv_div]
  have h2_11 : normalizedLLR (bsdsPMF q₁) (bsdsPMF p₁) 0 1 1 =
      Real.log (((1 - (q₁ : ℝ)) * p₁) / ((1 - (p₁ : ℝ)) * q₁)) :=
    bsds_normalizedLLR_row_one_one hq₁0 hq₁1 hp₁0 hp₁1
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, normalizedLLR_ref_eq_zero,
      h1_01, h1_11, h2_01, h2_11] <;>
    ring

/-- For interior parameters `0 < p₁, q₁ < 1` with `p₁ ≠ q₁`, all four rows of
`normalizedLLR (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (0, 0)` are pairwise distinct. -/
theorem prodBSDS_reverselyAligned_row_ne {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁)
    {x x' : Fin 2 × Fin 2} (hxx' : x ≠ x') :
    normalizedLLR (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (0, 0) x ≠
      normalizedLLR (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) (0, 0) x' := by
  obtain ⟨ha_ne, hent⟩ := prodBSDS_reverselyAligned_normalizedLLR_entries hp₁0 hp₁1 hq₁0 hq₁1 hpq
  intro heq
  have h01 := congrFun heq (0, 1)
  have h10 := congrFun heq (1, 0)
  rw [hent x.1 x.2 0 1, hent x'.1 x'.2 0 1] at h01
  rw [hent x.1 x.2 1 0, hent x'.1 x'.2 1 0] at h10
  rcases x with ⟨x₁, x₂⟩
  rcases x' with ⟨x₁', x₂'⟩
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₁' <;> fin_cases x₂' <;>
    simp only [Fin.zero_eta, Fin.mk_one, ne_eq, Prod.mk.injEq, not_true_eq_false]
      at hxx' h01 h10 <;>
    apply ha_ne <;> linarith

/-- Necessity of no quantization for reversely aligned product BSDS: when $p_1 = q_2$ and
$p_2 = q_1$ with $0 < p_1, q_1 < 1$ and $p_1 \neq q_1$, any test channel `W` attaining Han's
exponent equal to `klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure` cannot
merge distinct source pairs `x ≠ x'` into the same auxiliary symbol `u`. -/
theorem prodBSDS_reverselyAligned_no_quantization
    {U : Type*} [Finite U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p₁ q₁ : unitInterval} (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁)
    {W : Fin 2 × Fin 2 → PMF U}
    (hAttain : hanExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W =
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure)
    (u : U) {x x' : Fin 2 × Fin 2} (hxx' : x ≠ x') :
    W x u * W x' u = 0 :=
  no_quantization_of_hanExponent_eq_klDiv
    (prodBSDSPMF_ne_zero hp₁0 hp₁1 hq₁0 hq₁1)
    (prodBSDSPMF_ne_zero hq₁0 hq₁1 hp₁0 hp₁1) (0, 0)
    (fun _ _ haa' ↦ prodBSDS_reverselyAligned_row_ne hp₁0 hp₁1 hq₁0 hq₁1 hpq haa')
    hAttain u hxx'

/-- Necessity of no quantization for reversely aligned product BSDS under the
Shimokawa–Han–Amari exponent: any test channel `W` attaining
`shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R = klDiv ...` satisfies
`W x u * W x' u = 0` for all `u` and `x ≠ x'`. -/
theorem prodBSDS_reverselyAligned_no_quantization_sha
    {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p₁ q₁ : unitInterval} (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁)
    {W : Fin 2 × Fin 2 → PMF U} {R : ℝ}
    (hAttain : shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R =
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure)
    (u : U) {x x' : Fin 2 × Fin 2} (hxx' : x ≠ x') :
    W x u * W x' u = 0 :=
  no_quantization_of_shaExponent_eq_klDiv
    (prodBSDSPMF_ne_zero hp₁0 hp₁1 hq₁0 hq₁1)
    (prodBSDSPMF_ne_zero hq₁0 hq₁1 hp₁0 hp₁1) (0, 0)
    (fun _ _ haa' ↦ prodBSDS_reverselyAligned_row_ne hp₁0 hp₁1 hq₁0 hq₁1 hpq haa')
    hAttain u hxx'

/-- For interior parameters `0 < p₁, q₁ < 1` with `p₁ ≠ q₁`, any test channel `W` attaining
`shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R = klDiv ...` achieves the same exponent
as the unquantized binning exponent `binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R`.
-/
theorem prodBSDS_reverselyAligned_shaExponent_eq_binningExponent_of_attain
    {U : Type*} [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {p₁ q₁ : unitInterval} (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁)
    {W : Fin 2 × Fin 2 → PMF U} {R : ℝ}
    (hAttain : shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R =
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure) :
    shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R =
      binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R :=
  shaExponent_eq_binningExponent_of_shaExponent_eq_klDiv
    (prodBSDSPMF_ne_zero hp₁0 hp₁1 hq₁0 hq₁1)
    (prodBSDSPMF_ne_zero hq₁0 hq₁1 hp₁0 hp₁1) (0, 0)
    (fun _ _ haa' ↦ prodBSDS_reverselyAligned_row_ne hp₁0 hp₁1 hq₁0 hq₁1 hpq haa')
    hAttain

end ReverselyAlignedNoQuantization

/-! ### Closed-form binning exponent and SHA critical rate threshold -/

section ReverselyAlignedBinningExponent

/-- In the reversely aligned case $p_1 = q_2, p_2 = q_1$, the alternative distribution
`prodBSDSPMF q₁ p₁` belongs to `noQuantBinningConstraintSet (prodBSDSPMF p₁ q₁)` because both
distributions have uniform marginals on `Fin 2 × Fin 2` and equal conditional entropy
$H_P(X \mid Y) = h(p_1) + h(q_1) = H_Q(X \mid Y)$. -/
theorem prodBSDS_reverselyAligned_mem_constraintSet (p₁ q₁ : unitInterval) :
    prodBSDSPMF q₁ p₁ ∈ noQuantBinningConstraintSet (prodBSDSPMF p₁ q₁) := by
  rw [mem_noQuantBinningConstraintSet_iff, prodBSDSPMF_map_fst, prodBSDSPMF_map_fst,
    prodBSDSPMF_map_snd, prodBSDSPMF_map_snd, pmfCondEntropy_prodBSDSPMF,
    pmfCondEntropy_prodBSDSPMF]
  exact ⟨rfl, rfl, by linarith⟩

/-- In the reversely aligned case, the inner infimum in `binningExponent` vanishes and is
attained at `P' = prodBSDSPMF q₁ p₁`. -/
theorem inf_klDiv_noQuantBinning_prodBSDS_reverselyAligned (p₁ q₁ : unitInterval) :
    (⨅ P' ∈ noQuantBinningConstraintSet (prodBSDSPMF p₁ q₁),
      klDiv P'.toMeasure (prodBSDSPMF q₁ p₁).toMeasure) = 0 := by
  refine le_antisymm ?_ bot_le
  exact (iInf₂_le (prodBSDSPMF q₁ p₁)
    (prodBSDS_reverselyAligned_mem_constraintSet p₁ q₁)).trans_eq (by simp)

/-- Closed-form Slepian–Wolf binning exponent for reversely aligned product BSDS:
for parameters $p_1, q_1 : \mathrm{unitInterval}$ and rate $R : \mathbb{R}$,
$E_{\mathrm{b}}(R) = \min\big[ |R - h(p_1) - h(q_1)|^+,\,
D(p_1 \Vert q_1) + D(q_1 \Vert p_1) \big]$. -/
theorem binningExponent_prodBSDS_reverselyAligned (p₁ q₁ : unitInterval) (R : ℝ) :
    binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R =
      min (ENNReal.ofReal (max (R - Real.binEntropy (p₁ : ℝ) - Real.binEntropy (q₁ : ℝ)) 0))
        (binaryKL p₁ q₁ + binaryKL q₁ p₁) := by
  rw [binningExponent_def, klDiv_prodBSDSPMF, pmfCondEntropy_prodBSDSPMF,
    inf_klDiv_noQuantBinning_prodBSDS_reverselyAligned, zero_add, min_comm, sub_add_eq_sub_sub]

/-- SHA critical-rate threshold for reversely aligned product BSDS:
for $0 < p_1, q_1 < 1$ and $R \ge h(p_1) + h(q_1)$, the unquantized binning exponent equals
$D(P_{XY} \Vert Q_{XY})$ if and only if
$R \ge h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$. -/
theorem sha_criticalRate_prodBSDS_reverselyAligned_iff {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1)
    {R : ℝ} (hR : Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) ≤ R) :
    binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R =
        klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure ↔
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal ≤ R := by
  rw [binningExponent_prodBSDS_reverselyAligned, klDiv_prodBSDSPMF]
  have hfin₁ : binaryKL p₁ q₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one p₁ hq₁0 hq₁1
  have hfin₂ : binaryKL q₁ p₁ ≠ ∞ := binaryKL_ne_top_of_pos_of_lt_one q₁ hp₁0 hp₁1
  have hfin : binaryKL p₁ q₁ + binaryKL q₁ p₁ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩
  have hmax : max (R - Real.binEntropy (p₁ : ℝ) - Real.binEntropy (q₁ : ℝ)) 0 =
      R - Real.binEntropy (p₁ : ℝ) - Real.binEntropy (q₁ : ℝ) :=
    max_eq_left (by linarith)
  rw [hmax, min_eq_right_iff]
  conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith), ENNReal.toReal_add hfin₁ hfin₂]
  constructor <;> intro h <;> linarith

/-- General-channel SHA saturation characterization for reversely aligned product BSDS:
for $0 < p_1, q_1 < 1$ with $p_1 \neq q_1$ and $R \ge h(p_1) + h(q_1)$, there exists a finite test
channel `W` attaining `shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R = klDiv ...`
if and only if $R \ge h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$. -/
theorem prodBSDS_reverselyAligned_sha_attain_iff {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) (hpq : p₁ ≠ q₁)
    {R : ℝ} (hR : Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) ≤ R) :
    (∃ (U : Type) (_ : Fintype U) (_ : MeasurableSpace U) (_ : MeasurableSingletonClass U)
        (W : Fin 2 × Fin 2 → PMF U),
      shaExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) W R =
        klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure) ↔
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal ≤ R := by
  constructor
  · rintro ⟨U, _, _, _, W, hAttain⟩
    have hbin :
        binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R =
          klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure :=
      (prodBSDS_reverselyAligned_shaExponent_eq_binningExponent_of_attain
        hp₁0 hp₁1 hq₁0 hq₁1 hpq hAttain).symm.trans hAttain
    exact (sha_criticalRate_prodBSDS_reverselyAligned_iff hp₁0 hp₁1 hq₁0 hq₁1 hR).mp hbin
  · intro hRate
    refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance, PMF.pure, ?_⟩
    rw [shaExponent_pure]
    exact (sha_criticalRate_prodBSDS_reverselyAligned_iff hp₁0 hp₁1 hq₁0 hq₁1 hR).mpr hRate

/-- Unconditional critical-rate upper bound for reversely aligned product BSDS:
for $0 < p_1, q_1 < 1$, the critical rate satisfies
$R_{\mathrm{cr}} \le h(p_1) + h(q_1) + D(p_1 \Vert q_1) + D(q_1 \Vert p_1)$. -/
theorem criticalRate_prodBSDS_reverselyAligned_le {p₁ q₁ : unitInterval}
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hq₁0 : 0 < (q₁ : ℝ)) (hq₁1 : (q₁ : ℝ) < 1) :
    criticalRate (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) ≤
      Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
        (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal := by
  set R₀ : ℝ := Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) +
    (binaryKL p₁ q₁).toReal + (binaryKL q₁ p₁).toReal
  have hR₀ : Real.binEntropy (p₁ : ℝ) + Real.binEntropy (q₁ : ℝ) ≤ R₀ := by
    dsimp [R₀]
    linarith [ENNReal.toReal_nonneg (a := binaryKL p₁ q₁),
      ENNReal.toReal_nonneg (a := binaryKL q₁ p₁)]
  have hR₀_cond : pmfCondEntropy (prodBSDSPMF p₁ q₁) ≤ R₀ := by
    rw [pmfCondEntropy_prodBSDSPMF]; exact hR₀
  have hbin : binningExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R₀ =
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure :=
    (sha_criticalRate_prodBSDS_reverselyAligned_iff hp₁0 hp₁1 hq₁0 hq₁1 hR₀).mpr le_rfl
  have hmax_eq : maxExponent (prodBSDSPMF p₁ q₁) (prodBSDSPMF q₁ p₁) R₀ =
      klDiv (prodBSDSPMF p₁ q₁).toMeasure (prodBSDSPMF q₁ p₁).toMeasure :=
    le_antisymm (maxExponent_le_klDiv _ _ _)
      (hbin.symm.trans_le (binningExponent_le_maxExponent _ _ hR₀_cond))
  have hR₀_nn : 0 ≤ R₀ := by
    linarith [Real.binEntropy_nonneg p₁.2.1 p₁.2.2, Real.binEntropy_nonneg q₁.2.1 q₁.2.2]
  rw [criticalRate_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR₀_nn, hmax_eq⟩

end ReverselyAlignedBinningExponent

end Papers.arxiv_2201_13005

end
