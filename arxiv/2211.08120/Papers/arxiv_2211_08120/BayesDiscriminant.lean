module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quadratic and Linear Discriminant Scores and Measure-Theoretic Bayes Optimality

Quadratic discriminant analysis (QDA), linear discriminant analysis (LDA), and projected Euclidean
discriminant scores on `EuclideanSpace ℝ (Fin d)`, together with total accuracy, total probability
of misclassification (TPM), pointwise Gaussian log-density correspondence, measurable deterministic
Bayes classifiers, and measure-theoretic Bayes optimality for multivariate normal mixtures,
formalized in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Main declarations
- **Discriminant scores**: `mahalanobisSq_toLp`, `qdaScore`, `qdaScore_def`, `continuous_qdaScore`,
  `measurable_qdaScore`, `ldaScore`, `ldaScore_def`, `continuous_ldaScore`, `measurable_ldaScore`,
  `qdaScore_const_cov`, `qdaScore_const_cov_le_iff`, `isMinOn_qdaScore_const_cov_iff`,
  `projectedEuclideanScore`, `projectedEuclideanScore_def`,
  `projectedEuclideanScore_eq_sum_sq`, `projectedEuclideanScore_eq_dotProduct`,
  `projectedEuclideanScore_eq_norm_toEuclideanLin`.
- **Classification performance**: `totalCorrectProb`, `totalCorrectProb_def`, `totalMisclassProb`,
  `totalMisclassProb_def`, `totalCorrectProb_add_totalMisclassProb`.
- **Gaussian log-density correspondence**: `log_mul_multivariateGaussianPDFReal`,
  `mul_multivariateGaussianPDFReal_le_iff`.
- **Measurable Bayes classifiers & optimality**: `qdaBayesClassifier`, `ldaBayesClassifier`,
  `qdaBayesClassifier_eq_iff`, `ldaBayesClassifier_eq_iff`, `qdaBayesClassifier_const_cov`,
  `isMinOn_qdaBayesClassifier`, `isMinOn_ldaBayesClassifier`, `measurable_qdaBayesClassifier`,
  `measurable_ldaBayesClassifier`, `totalCorrectProb_le_of_forall_isMinOn_qdaScore`,
  `totalCorrectProb_le_qdaBayesClassifier`, `totalMisclassProb_qdaBayesClassifier_le`,
  `totalCorrectProb_le_ldaBayesClassifier`, `totalMisclassProb_ldaBayesClassifier_le`.

## Source correspondence
Corresponds to `arXiv:2211.08120v2` (`RobTRatios_v2.tex`), Section 2.2 and Section 5.2:
- `\label{eq:lda}` (Section 2.2): `ldaScore`, `ldaBayesClassifier`,
  `totalCorrectProb_le_ldaBayesClassifier`, `totalMisclassProb_ldaBayesClassifier_le`
- `\label{eq:fda-classifier}` (Section 2.2): `projectedEuclideanScore`
- Section 5.2 (tQDA Bayes optimality): `qdaScore`, `qdaBayesClassifier`,
  `qdaBayesClassifier_const_cov`, `totalCorrectProb_le_qdaBayesClassifier`,
  `totalMisclassProb_qdaBayesClassifier_le`
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

/-! ### 1. Discriminant Scores and Total Classification Probabilities -/

section Scores

variable {g d : ℕ}

/-- Bridge expressing `ProbabilityTheory.mahalanobisSq` on `WithLp.toLp 2` vectors as a matrix
quadratic dot product `(z - m) ⬝ᵥ S⁻¹ *ᵥ (z - m)`. -/
theorem mahalanobisSq_toLp (m z : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityTheory.mahalanobisSq (WithLp.toLp 2 m) S (WithLp.toLp 2 z) =
      (z - m) ⬝ᵥ (S⁻¹ *ᵥ (z - m)) := by
  rw [ProbabilityTheory.mahalanobisSq_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct_comm]
  rfl

/-- Quadratic discriminant analysis (QDA) score
`‖x - μ_i‖_{S_i⁻¹}² + log det S_i - 2 log p_i` for assigning `x ∈ ℝ^d` to group `i`. -/
def qdaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Fin g → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) : ℝ :=
  ProbabilityTheory.mahalanobisSq (μ i) (S i) x + Real.log (S i).det - 2 * Real.log (p i)

/-- Definitional unfolding of `qdaScore`. -/
theorem qdaScore_def (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Fin g → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    qdaScore p μ S x i =
      ProbabilityTheory.mahalanobisSq (μ i) (S i) x + Real.log (S i).det - 2 * Real.log (p i) := by
  rfl

/-- For fixed parameters and group index `i`, `x ↦ qdaScore p μ S x i` is continuous. -/
theorem continuous_qdaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Fin g → Matrix (Fin d) (Fin d) ℝ) (i : Fin g) :
    Continuous (fun x ↦ qdaScore p μ S x i) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (S i)⁻¹.toEuclideanLin (x - μ i)) :=
    ((S i)⁻¹.toEuclideanLin.continuous_of_finiteDimensional).comp
      (continuous_id.sub continuous_const)
  have hquad : Continuous (fun x ↦ ProbabilityTheory.mahalanobisSq (μ i) (S i) x) := by
    simp only [ProbabilityTheory.mahalanobisSq_def]
    exact (continuous_id.sub continuous_const).inner hlin
  simp only [qdaScore_def]
  exact (hquad.add continuous_const).sub continuous_const

/-- For fixed parameters and group index `i`, `x ↦ qdaScore p μ S x i` is measurable. -/
theorem measurable_qdaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Fin g → Matrix (Fin d) (Fin d) ℝ) (i : Fin g) :
    Measurable (fun x ↦ qdaScore p μ S x i) :=
  (continuous_qdaScore p μ S i).measurable

/-- Linear discriminant analysis (LDA) score `‖x - μ_i‖_{S⁻¹}² - 2 log p_i` for assigning
`x ∈ ℝ^d` to group `i` under a common covariance matrix `S`. -/
def ldaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) : ℝ :=
  ProbabilityTheory.mahalanobisSq (μ i) S x - 2 * Real.log (p i)

/-- Definitional unfolding of `ldaScore`. -/
theorem ldaScore_def (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    ldaScore p μ S x i = ProbabilityTheory.mahalanobisSq (μ i) S x - 2 * Real.log (p i) := by
  rfl

/-- When all group covariances equal a common matrix `S`, `qdaScore` differs from `ldaScore` by
the group-independent constant `Real.log S.det`. -/
@[simp]
theorem qdaScore_const_cov (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    qdaScore p μ (fun _ ↦ S) x i = ldaScore p μ S x i + Real.log S.det := by
  rw [qdaScore_def, ldaScore_def]; ring

/-- For fixed parameters and group index `i`, `x ↦ ldaScore p μ S x i` is continuous. -/
theorem continuous_ldaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin g) :
    Continuous (fun x ↦ ldaScore p μ S x i) := by
  have h : (fun x ↦ ldaScore p μ S x i) =
      fun x ↦ qdaScore p μ (fun _ ↦ S) x i - Real.log S.det := by
    funext x; rw [qdaScore_const_cov]; ring
  rw [h]; exact (continuous_qdaScore p μ (fun _ ↦ S) i).sub continuous_const

/-- For fixed parameters and group index `i`, `x ↦ ldaScore p μ S x i` is measurable. -/
theorem measurable_ldaScore (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin g) :
    Measurable (fun x ↦ ldaScore p μ S x i) :=
  (continuous_ldaScore p μ S i).measurable

/-- Under a common covariance matrix `S`, pairwise comparisons of `qdaScore` and `ldaScore`
coincide. -/
theorem qdaScore_const_cov_le_iff (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin g) :
    qdaScore p μ (fun _ ↦ S) x i ≤ qdaScore p μ (fun _ ↦ S) x j ↔
      ldaScore p μ S x i ≤ ldaScore p μ S x j := by
  simp only [qdaScore_const_cov, add_le_add_iff_right]

/-- Under a common covariance matrix `S`, minimizers of `qdaScore` and `ldaScore` coincide. -/
theorem isMinOn_qdaScore_const_cov_iff (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    IsMinOn (qdaScore p μ (fun _ ↦ S) x) Set.univ i ↔ IsMinOn (ldaScore p μ S x) Set.univ i := by
  simp only [isMinOn_univ_iff, qdaScore_const_cov_le_iff]

/-- Projected Euclidean discriminant score `‖Vᵀ (x - μ_i)‖₂² - 2 log p_i` for assigning `x ∈ ℝ^d`
to group `i` after linear projection by `V ∈ ℝ^{d × k}`. -/
def projectedEuclideanScore {k : ℕ} (p : Fin g → ℝ) (V : Matrix (Fin d) (Fin k) ℝ)
    (μ : Fin g → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin g) : ℝ :=
  ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - μ i))‖ ^ 2 - 2 * Real.log (p i)

/-- Definitional unfolding of `projectedEuclideanScore`. -/
theorem projectedEuclideanScore_def {k : ℕ} (p : Fin g → ℝ) (V : Matrix (Fin d) (Fin k) ℝ)
    (μ : Fin g → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin g) :
    projectedEuclideanScore p V μ x i =
      ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - μ i))‖ ^ 2 - 2 * Real.log (p i) := by
  rfl

/-- Sum-of-squares coordinate form of `projectedEuclideanScore`. -/
theorem projectedEuclideanScore_eq_sum_sq {k : ℕ} (p : Fin g → ℝ) (V : Matrix (Fin d) (Fin k) ℝ)
    (μ : Fin g → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin g) :
    projectedEuclideanScore p V μ x i =
      ∑ l : Fin k, (Vᵀ *ᵥ (x - μ i)) l ^ 2 - 2 * Real.log (p i) := by
  rw [projectedEuclideanScore_def, EuclideanSpace.real_norm_sq_eq]

/-- Dot-product form of `projectedEuclideanScore`. -/
theorem projectedEuclideanScore_eq_dotProduct {k : ℕ} (p : Fin g → ℝ) (V : Matrix (Fin d) (Fin k) ℝ)
    (μ : Fin g → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin g) :
    projectedEuclideanScore p V μ x i =
      (Vᵀ *ᵥ (x - μ i)) ⬝ᵥ (Vᵀ *ᵥ (x - μ i)) - 2 * Real.log (p i) := by
  rw [projectedEuclideanScore_eq_sum_sq, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ sq _

/-- Euclidean linear-map form `‖Vᵀ x - Vᵀ μ_i‖₂² - 2 log p_i` of `projectedEuclideanScore`. -/
theorem projectedEuclideanScore_eq_norm_toEuclideanLin {k : ℕ} (p : Fin g → ℝ)
    (V : Matrix (Fin d) (Fin k) ℝ) (μ : Fin g → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin g) :
    projectedEuclideanScore p V μ x i =
      ‖Vᵀ.toEuclideanLin (WithLp.toLp 2 x) - Vᵀ.toEuclideanLin (WithLp.toLp 2 (μ i))‖ ^ 2 -
        2 * Real.log (p i) := by
  rw [projectedEuclideanScore_def, ← map_sub]
  rfl

/-- Total probability of correct classification (accuracy)
`∑ i, p_i · (K i).real {x | c x = i}` of a classifier `c : ℝ^d → Fin g`. -/
def totalCorrectProb (p : Fin g → ℝ) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin g) : ℝ :=
  ∑ i : Fin g, p i * (K i).real {x | c x = i}

/-- Definitional unfolding of `totalCorrectProb`. -/
theorem totalCorrectProb_def (p : Fin g → ℝ) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin g) :
    totalCorrectProb p K c = ∑ i : Fin g, p i * (K i).real {x | c x = i} := by
  rfl

/-- Total probability of misclassification (TPM) `∑ i, p_i · (K i).real {x | c x ≠ i}`
of a classifier `c : ℝ^d → Fin g`. -/
def totalMisclassProb (p : Fin g → ℝ) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin g) : ℝ :=
  ∑ i : Fin g, p i * (K i).real {x | c x ≠ i}

/-- Definitional unfolding of `totalMisclassProb`. -/
theorem totalMisclassProb_def (p : Fin g → ℝ) (K : Fin g → Measure (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin g) :
    totalMisclassProb p K c = ∑ i : Fin g, p i * (K i).real {x | c x ≠ i} := by
  rfl

/-- For probability measures `K i` and a measurable classifier `c`, total accuracy and total
probability of misclassification sum to `∑ i, p i`. -/
theorem totalCorrectProb_add_totalMisclassProb (p : Fin g → ℝ)
    (K : Fin g → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (K i)]
    {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalCorrectProb p K c + totalMisclassProb p K c = ∑ i : Fin g, p i := by
  rw [totalCorrectProb_def, totalMisclassProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : MeasurableSet {x | c x = i} := hc (measurableSet_singleton i)
  have hcompl : {x | c x ≠ i} = {x | c x = i}ᶜ := rfl
  rw [← mul_add, hcompl, probReal_compl_eq_one_sub hs, add_sub_cancel, mul_one]

end Scores

/-! ### 2. Pointwise Gaussian Log-Density Correspondence -/

section LogDensity

variable {g d : ℕ}

/-- Exact logarithm of the weighted multivariate Gaussian density
`p_i · f(x; μ_i, S_i)` in terms of `qdaScore`. -/
theorem log_mul_multivariateGaussianPDFReal (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Fin g → Matrix (Fin d) (Fin d) ℝ)
    {i : Fin g} (hp : 0 < p i) (hS : (S i).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (p i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x) =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * qdaScore p μ S x i := by
  have hdet : 0 < (S i).det := hS.det_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hdet (μ i) x
  rw [Real.log_mul hp.ne' hf_pos.ne',
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (μ i) (S i)) x]
  have h1 : (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h2pi _).ne'
  have h2 : (S i).det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet _).ne'
  have h3 : Real.exp (-⟪x - μ i, (S i)⁻¹.toEuclideanLin (x - μ i)⟫ / 2) ≠ 0 :=
    (Real.exp_pos _).ne'
  rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp, Fintype.card_fin,
    qdaScore_def, ProbabilityTheory.mahalanobisSq_def]
  ring

/-- **Pointwise QDA log-density equivalence**: for positive prior weights and positive-definite
covariances, `p_j · f_j(x) ≤ p_i · f_i(x)` holds if and only if
`qdaScore p μ S x i ≤ qdaScore p μ S x j`. -/
theorem mul_multivariateGaussianPDFReal_le_iff (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Fin g → Matrix (Fin d) (Fin d) ℝ)
    {i j : Fin g} (hpi : 0 < p i) (hpj : 0 < p j)
    (hSi : (S i).PosDef) (hSj : (S j).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    p j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x ≤
      p i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x ↔
      qdaScore p μ S x i ≤ qdaScore p μ S x j := by
  have hfi : 0 < p i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x :=
    mul_pos hpi (TauCeti.Probability.multivariateGaussianPDFReal_pos hSi.det_pos (μ i) x)
  have hfj : 0 < p j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x :=
    mul_pos hpj (TauCeti.Probability.multivariateGaussianPDFReal_pos hSj.det_pos (μ j) x)
  rw [← Real.log_le_log_iff hfj hfi,
    log_mul_multivariateGaussianPDFReal p μ S hpj hSj x,
    log_mul_multivariateGaussianPDFReal p μ S hpi hSi x]
  constructor <;> intro h <;> linarith

end LogDensity

/-! ### 3. Measurable Bayes Classifiers and Measure-Theoretic Optimality -/

section BayesOptimality

variable {g d : ℕ}

private def leastArgminFin (hg : 0 < g) (f : Fin g → ℝ) : Fin g := by
  classical
  have hne : (Finset.univ.filter fun i : Fin g ↦ ∀ j : Fin g, f i ≤ f j).Nonempty := by
    have huniv : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ f huniv
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
  exact (Finset.univ.filter fun i : Fin g ↦ ∀ j : Fin g, f i ≤ f j).min' hne

private lemma leastArgminFin_spec (hg : 0 < g) (f : Fin g → ℝ) :
    (∀ j : Fin g, f (leastArgminFin hg f) ≤ f j) ∧
      (∀ j : Fin g, j < leastArgminFin hg f → f (leastArgminFin hg f) < f j) := by
  classical
  set s := Finset.univ.filter fun i : Fin g ↦ ∀ j : Fin g, f i ≤ f j
  have hne : s.Nonempty := by
    have huniv : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ f huniv
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
  have hmem : leastArgminFin hg f ∈ s := Finset.min'_mem s hne
  have hmin : ∀ j : Fin g, f (leastArgminFin hg f) ≤ f j := (Finset.mem_filter.mp hmem).2
  refine ⟨hmin, fun j hj ↦ ?_⟩
  refine lt_of_le_of_ne (hmin j) fun heq ↦ ?_
  have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l ↦ heq ▸ hmin l⟩
  exact not_le_of_gt hj (Finset.min'_le s j hj_mem)

private lemma leastArgminFin_eq_iff (hg : 0 < g) (f : Fin g → ℝ) (i : Fin g) :
    leastArgminFin hg f = i ↔ (∀ j : Fin g, f i ≤ f j) ∧ (∀ j : Fin g, j < i → f i < f j) := by
  obtain ⟨hmin, hstrict⟩ := leastArgminFin_spec hg f
  constructor
  · rintro rfl; exact ⟨hmin, hstrict⟩
  · rintro ⟨hi_min, hi_strict⟩
    rcases lt_trichotomy (leastArgminFin hg f) i with hlt | heq | hgt
    · linarith [hi_strict _ hlt, hmin i]
    · exact heq
    · linarith [hstrict _ hgt, hi_min (leastArgminFin hg f)]

private lemma measurable_leastArgminFin {α : Type*} [MeasurableSpace α] (hg : 0 < g)
    {F : α → Fin g → ℝ} (hF : ∀ i : Fin g, Measurable fun x ↦ F x i) :
    Measurable fun x ↦ leastArgminFin hg (F x) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : (fun x ↦ leastArgminFin hg (F x)) ⁻¹' {i} =
      (⋂ j : Fin g, {x | F x i ≤ F x j}) ∩
        (⋂ j : Fin g, ⋂ (_ : j < i), {x | F x i < F x j}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, leastArgminFin_eq_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hpre]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hF i) (hF j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hF i) (hF j))

/-- Deterministic QDA Bayes classifier assigning `x ∈ ℝ^d` to the least index `i : Fin g`
minimizing `qdaScore p μ S x i`. -/
def qdaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Fin g → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin g :=
  leastArgminFin hg (qdaScore p μ S x)

/-- Deterministic LDA Bayes classifier assigning `x ∈ ℝ^d` to the least index `i : Fin g`
minimizing `ldaScore p μ S x i`. -/
def ldaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ) (μ : Fin g → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin g :=
  leastArgminFin hg (ldaScore p μ S x)

/-- Exact characterization of `qdaBayesClassifier` as the least index minimizing `qdaScore`. -/
theorem qdaBayesClassifier_eq_iff (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Fin g → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    qdaBayesClassifier hg p μ S x = i ↔
      (∀ j : Fin g, qdaScore p μ S x i ≤ qdaScore p μ S x j) ∧
        (∀ j : Fin g, j < i → qdaScore p μ S x i < qdaScore p μ S x j) :=
  leastArgminFin_eq_iff hg (qdaScore p μ S x) i

/-- Exact characterization of `ldaBayesClassifier` as the least index minimizing `ldaScore`. -/
theorem ldaBayesClassifier_eq_iff (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin g) :
    ldaBayesClassifier hg p μ S x = i ↔
      (∀ j : Fin g, ldaScore p μ S x i ≤ ldaScore p μ S x j) ∧
        (∀ j : Fin g, j < i → ldaScore p μ S x i < ldaScore p μ S x j) :=
  leastArgminFin_eq_iff hg (ldaScore p μ S x) i

/-- `qdaBayesClassifier` pointwise minimizes `qdaScore`. -/
theorem isMinOn_qdaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Fin g → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (qdaScore p μ S x) Set.univ (qdaBayesClassifier hg p μ S x) :=
  fun j _ ↦ (leastArgminFin_spec hg (qdaScore p μ S x)).1 j

/-- `ldaBayesClassifier` pointwise minimizes `ldaScore`. -/
theorem isMinOn_ldaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (ldaScore p μ S x) Set.univ (ldaBayesClassifier hg p μ S x) :=
  fun j _ ↦ (leastArgminFin_spec hg (ldaScore p μ S x)).1 j

/-- `qdaBayesClassifier` is measurable. -/
theorem measurable_qdaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Fin g → Matrix (Fin d) (Fin d) ℝ) :
    Measurable (qdaBayesClassifier hg p μ S) :=
  measurable_leastArgminFin hg (measurable_qdaScore p μ S)

/-- `ldaBayesClassifier` is measurable. -/
theorem measurable_ldaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (ldaBayesClassifier hg p μ S) :=
  measurable_leastArgminFin hg (measurable_ldaScore p μ S)

/-- When all group covariances are equal to `S`, `qdaBayesClassifier` coincides identically with
`ldaBayesClassifier`. -/
@[simp]
theorem qdaBayesClassifier_const_cov (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    qdaBayesClassifier hg p μ (fun _ ↦ S) = ldaBayesClassifier hg p μ S := by
  funext x
  rw [qdaBayesClassifier, leastArgminFin_eq_iff]
  obtain ⟨hmin, hstrict⟩ := leastArgminFin_spec hg (ldaScore p μ S x)
  exact ⟨fun j ↦ (qdaScore_const_cov_le_iff p μ S x _ j).mpr (hmin j),
    fun j hj ↦ by simp only [qdaScore_const_cov, add_lt_add_iff_right]; exact hstrict j hj⟩

private lemma integrable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
  refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hlint : ∫⁻ x, ‖TauCeti.Probability.multivariateGaussianPDFReal m S x‖ₑ ∂volume =
      (ProbabilityTheory.multivariateGaussian m S) Set.univ := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
      congrFun (TauCeti.Probability.multivariateGaussianPDF_def m S) x]
  rw [hlint, measure_univ]
  exact ENNReal.one_lt_top

private lemma multivariateGaussian_real_eq_setIntegral (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    (ProbabilityTheory.multivariateGaussian m S).real s =
      ∫ x in s, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume := by
  rw [Measure.real, TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ hs, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
    TauCeti.Probability.multivariateGaussianPDF_def]

private lemma totalCorrectProb_multivariateGaussian_eq_integral (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) c =
      ∫ x, p (c x) * TauCeti.Probability.multivariateGaussianPDFReal (μ (c x)) (S (c x)) x
        ∂volume ∧
    Integrable
      (fun x ↦ p (c x) * TauCeti.Probability.multivariateGaussianPDFReal (μ (c x)) (S (c x)) x)
      volume := by
  let g_i : Fin g → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦
    Set.indicator {x | c x = i}
      (fun x ↦ p i * TauCeti.Probability.multivariateGaussianPDFReal (μ i) (S i) x)
  have hg_int (i : Fin g) : Integrable (g_i i) volume :=
    ((integrable_multivariateGaussianPDFReal (μ i) (hS i)).const_mul (p i)).indicator
      (hc (measurableSet_singleton i))
  have hsum_eq : (fun x ↦ ∑ i : Fin g, g_i i x) =
      fun x ↦ p (c x) * TauCeti.Probability.multivariateGaussianPDFReal (μ (c x)) (S (c x)) x := by
    funext x
    simp only [g_i, Set.indicator, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (c x)]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ (c x)) h
  refine ⟨?_, hsum_eq ▸ integrable_finsetSum Finset.univ fun i _ ↦ hg_int i⟩
  rw [totalCorrectProb_def, ← hsum_eq, integral_finsetSum Finset.univ fun i _ ↦ hg_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : MeasurableSet {x | c x = i} := hc (measurableSet_singleton i)
  rw [multivariateGaussian_real_eq_setIntegral (μ i) (hS i) hs,
    ← integral_const_mul, ← integral_indicator hs]

/-- **Measure-theoretic Bayes optimality of any QDA score minimizer**: for a multivariate normal
mixture with positive prior weights `p_i > 0` and positive-definite group covariances `S_i`, any
measurable classifier `c_opt` pointwise minimizing `qdaScore p μ S x` achieves accuracy at least
that of every measurable classifier `c`. -/
theorem totalCorrectProb_le_of_forall_isMinOn_qdaScore (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hp : ∀ i, 0 < p i) (hS : ∀ i, (S i).PosDef)
    {c c_opt : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) (hc_opt : Measurable c_opt)
    (hopt : ∀ x, IsMinOn (qdaScore p μ S x) Set.univ (c_opt x)) :
    totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) c ≤
      totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) c_opt := by
  obtain ⟨hc_eq, hc_int⟩ := totalCorrectProb_multivariateGaussian_eq_integral p μ hS hc
  obtain ⟨hopt_eq, hopt_int⟩ := totalCorrectProb_multivariateGaussian_eq_integral p μ hS hc_opt
  rw [hc_eq, hopt_eq]
  refine integral_mono hc_int hopt_int fun x ↦ ?_
  exact (mul_multivariateGaussianPDFReal_le_iff p μ S (hp (c_opt x)) (hp (c x))
    (hS (c_opt x)) (hS (c x)) x).mpr (hopt x (Set.mem_univ (c x)))

/-- **Measure-theoretic Bayes optimality of QDA (accuracy)**: `qdaBayesClassifier` maximizes total
probability of correct classification over all measurable classifiers for multivariate normal
mixtures with positive priors and positive-definite group covariances. -/
theorem totalCorrectProb_le_qdaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hp : ∀ i, 0 < p i) (hS : ∀ i, (S i).PosDef)
    {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) c ≤
      totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i))
        (qdaBayesClassifier hg p μ S) :=
  totalCorrectProb_le_of_forall_isMinOn_qdaScore p μ hp hS hc
    (measurable_qdaBayesClassifier hg p μ S) (isMinOn_qdaBayesClassifier hg p μ S)

/-- **Measure-theoretic Bayes optimality of QDA (TPM)**: `qdaBayesClassifier` minimizes total
probability of misclassification over all measurable classifiers for multivariate normal mixtures
with positive priors and positive-definite group covariances. -/
theorem totalMisclassProb_qdaBayesClassifier_le (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Fin g → Matrix (Fin d) (Fin d) ℝ}
    (hp : ∀ i, 0 < p i) (hS : ∀ i, (S i).PosDef)
    {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalMisclassProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i))
        (qdaBayesClassifier hg p μ S) ≤
      totalMisclassProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) c := by
  have h1 := totalCorrectProb_add_totalMisclassProb p
    (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i)) hc
  have h2 := totalCorrectProb_add_totalMisclassProb p
    (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) (S i))
    (measurable_qdaBayesClassifier hg p μ S)
  linarith [totalCorrectProb_le_qdaBayesClassifier hg p μ hp hS hc]

/-- **Measure-theoretic Bayes optimality of LDA (accuracy)**: under a common positive-definite
covariance matrix `S`, `ldaBayesClassifier` maximizes total probability of correct classification
over all measurable classifiers. -/
theorem totalCorrectProb_le_ldaBayesClassifier (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hp : ∀ i, 0 < p i) (hS : S.PosDef)
    {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) S) c ≤
      totalCorrectProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) S)
        (ldaBayesClassifier hg p μ S) := by
  rw [← qdaBayesClassifier_const_cov hg p μ S]
  exact totalCorrectProb_le_qdaBayesClassifier hg p μ hp (fun _ ↦ hS) hc

/-- **Measure-theoretic Bayes optimality of LDA (TPM)**: under a common positive-definite
covariance matrix `S`, `ldaBayesClassifier` minimizes total probability of misclassification over
all measurable classifiers. -/
theorem totalMisclassProb_ldaBayesClassifier_le (hg : 0 < g) (p : Fin g → ℝ)
    (μ : Fin g → EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ}
    (hp : ∀ i, 0 < p i) (hS : S.PosDef)
    {c : EuclideanSpace ℝ (Fin d) → Fin g} (hc : Measurable c) :
    totalMisclassProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) S)
        (ldaBayesClassifier hg p μ S) ≤
      totalMisclassProb p (fun i ↦ ProbabilityTheory.multivariateGaussian (μ i) S) c := by
  rw [← qdaBayesClassifier_const_cov hg p μ S]
  exact totalMisclassProb_qdaBayesClassifier_le hg p μ hp (fun _ ↦ hS) hc

end BayesOptimality

end Papers.arxiv_2211_08120
