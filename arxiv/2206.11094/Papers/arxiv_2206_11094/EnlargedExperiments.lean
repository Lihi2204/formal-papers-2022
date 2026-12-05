module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.Probability.Decision.BlackwellComparison
public import Papers.arxiv_2206_11094.FisherInformation

import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Enlarged Experiments, Countable Sufficiency Obstruction, and Chi-Squared Rao–Blackwellization

Formalization of the Section 5 introduction (Eq. `(16)` `\label{eq:product}` and the Neyman
countable-ratio obstruction for $\chi^2_1(2\theta)$), Section 5.2 Eqs. `(17)`–`(18)`
(`\label{eq:FIclassical}`, `\label{Fisher:matrix}`), and the Section 5.3 chi-squared enlarged
experiment (`\label{subsec:MSE}`) from Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture
representations of parametric distribution families: geometry and statistics"
(`arXiv:2206.11094v1`).

## Main declarations

- **Enlarged mixture experiments (`\label{eq:product}`)**:
  `enlargedMixtureMeasure`, `enlargedMixtureMeasure_def`, `enlargedReconstructionKernel`,
  `enlargedReconstructionKernel_def`, `enlargedMixtureKernel`, `enlargedMixtureKernel_def`,
  `isProbabilityMeasure_enlargedMixtureMeasure`, `enlargedMixtureMeasure_prod_apply`,
  `enlargedMixtureMeasure_map_fst`, `enlargedMixtureMeasure_map_snd`,
  `enlargedMixtureMeasure_eq_bind`, `enlargedReconstructionKernel_comp_map_fst`,
  `isBlackwellSufficient_fst_enlargedMixtureKernel`,
  `isBlackwellEquivalent_fst_enlargedMixtureKernel`,
  `isBlackwellSufficient_fst_enlargedMixture_subset`.
- **Countable sufficiency obstruction for $\chi^2_1(2\theta)$**:
  `strictAntiOn_noncentralChiSq_one_two_ratio`,
  `continuousOn_noncentralChiSq_one_two_ratio`,
  `not_exists_countable_conditionalKernel_noncentralChiSq_one`,
  `not_exists_countable_neymanFactorization_noncentralChiSq_one`,
  `not_exists_countable_neymanFactorization_noncentralChiSq_one_lebesgue`.
- **Fisher information data processing (`\label{eq:FIclassical}`, `\label{Fisher:matrix}`)**:
  `fisherInfo_bind_le`, `noncentralChiSquaredMeasure_one_eq_bind_poisson`,
  `fisherInfo_noncentralChiSquared_le_poisson`, `noncentralChiSqFisherInfo_le_poisson`,
  `norm_directionalScore_bind_le`, `dotProduct_mulVec_fisherMatrix_bind_le`,
  `posSemidef_fisherMatrix_sub_of_bind`, `fisherMatrix_diag_bind_le`, `poissonProdMeasure`,
  `chiSquaredProdTransition`, `noncentralChiSqProd_eq_bind_poissonProd`, `poissonProdScoreOp`,
  `hasLinearScoreOpAt_poissonProdMeasure`, `fisherMatrix_poissonProdScoreOp`,
  `posDef_fisherMatrix_poissonProdScoreOp`, `noncentralChiSqProdBindScoreOp`,
  `hasLinearScoreOpAt_poissonProd_bind_chiSquared`, `fisherMatrix_noncentralChiSqProdBindScoreOp`,
  `posSemidef_fisherMatrix_poissonProd_sub_bind`,
  `posSemidef_diagonal_poisson_sub_noncentralChiSq`.
- **Chi-squared enlarged experiment and Rao–Blackwellization**:
  `enlargedChiSqMeasure`, `enlargedChiSqMeasure_def`, `enlargedChiSqKernel`,
  `enlargedChiSqKernel_def`, `instIsProbabilityMeasureEnlargedChiSqMeasure`,
  `enlargedChiSqMeasure_singleton_prod`, `enlargedChiSqMeasure_map_fst`,
  `enlargedChiSqMeasure_map_snd`, `isBlackwellSufficient_fst_enlargedChiSqKernel`,
  `isBlackwellEquivalent_fst_enlargedChiSqKernel`, `integral_momentEstimator_chiSquared`,
  `condExp_momentEstimator_enlargedChiSqMeasure`, `enlargedChiSq_momentEstimator_unbiased`,
  `enlargedChiSq_rbEstimator_unbiased`, `mse_enlargedChiSq_rbEstimator`,
  `mse_enlargedChiSq_momentEstimator`, `mse_enlargedChiSq_rbEstimator_lt`.

## Source correspondence

- `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
  - Section 5 intro, Eq. `(16)` (`\label{eq:product}`, lines 791–813):
    `enlargedMixtureMeasure`, `enlargedReconstructionKernel`, `enlargedMixtureKernel`,
    `isProbabilityMeasure_enlargedMixtureMeasure`, `enlargedMixtureMeasure_prod_apply`,
    `enlargedMixtureMeasure_map_fst`, `enlargedMixtureMeasure_map_snd`,
    `enlargedMixtureMeasure_eq_bind`, `enlargedReconstructionKernel_comp_map_fst`,
    `isBlackwellSufficient_fst_enlargedMixtureKernel`,
    `isBlackwellEquivalent_fst_enlargedMixtureKernel`,
    `isBlackwellSufficient_fst_enlargedMixture_subset`.
  - Section 5 intro, Neyman countable-ratio obstruction for $\chi^2_1(2\theta)$ (lines 834–845):
    `strictAntiOn_noncentralChiSq_one_two_ratio`, `continuousOn_noncentralChiSq_one_two_ratio`,
    `not_exists_countable_conditionalKernel_noncentralChiSq_one`,
    `not_exists_countable_neymanFactorization_noncentralChiSq_one`,
    `not_exists_countable_neymanFactorization_noncentralChiSq_one_lebesgue`.
  - Section 5.2, Eqs. `(17)`–`(18)` (`\label{eq:FIclassical}`, `\label{Fisher:matrix}`,
    lines 939–969): `fisherInfo_bind_le`, `noncentralChiSquaredMeasure_one_eq_bind_poisson`,
    `fisherInfo_noncentralChiSquared_le_poisson`, `noncentralChiSqFisherInfo_le_poisson`,
    `norm_directionalScore_bind_le`, `dotProduct_mulVec_fisherMatrix_bind_le`,
    `posSemidef_fisherMatrix_sub_of_bind`, `fisherMatrix_diag_bind_le`, `poissonProdMeasure`,
    `chiSquaredProdTransition`, `noncentralChiSqProd_eq_bind_poissonProd`, `poissonProdScoreOp`,
    `hasLinearScoreOpAt_poissonProdMeasure`, `fisherMatrix_poissonProdScoreOp`,
    `posDef_fisherMatrix_poissonProdScoreOp`, `noncentralChiSqProdBindScoreOp`,
    `hasLinearScoreOpAt_poissonProd_bind_chiSquared`, `fisherMatrix_noncentralChiSqProdBindScoreOp`,
    `posSemidef_fisherMatrix_poissonProd_sub_bind`,
    `posSemidef_diagonal_poisson_sub_noncentralChiSq`.
  - Section 5.3, chi-squared enlarged experiment and Rao–Blackwellization (`\label{subsec:MSE}`,
    lines 1018–1030): `enlargedChiSqMeasure`, `enlargedChiSqKernel`,
    `instIsProbabilityMeasureEnlargedChiSqMeasure`, `enlargedChiSqMeasure_singleton_prod`,
    `enlargedChiSqMeasure_map_fst`, `enlargedChiSqMeasure_map_snd`,
    `isBlackwellSufficient_fst_enlargedChiSqKernel`,
    `isBlackwellEquivalent_fst_enlargedChiSqKernel`,
    `integral_momentEstimator_chiSquared`, `condExp_momentEstimator_enlargedChiSqMeasure`,
    `enlargedChiSq_momentEstimator_unbiased`, `enlargedChiSq_rbEstimator_unbiased`,
    `mse_enlargedChiSq_rbEstimator`, `mse_enlargedChiSq_momentEstimator`,
    `mse_enlargedChiSq_rbEstimator_lt`.

-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### Enlarged mixture experiments and sufficiency of the latent coordinate -/

section EnlargedMixture

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

/-- The enlarged joint measure $\tau \otimes Q$ on $E \times S$ constructed from a mixing measure
$\tau$ on $E$ and a measurable transition family $Q : E \to \mathcal{M}(S)$. -/
@[expose] def enlargedMixtureMeasure (τ : Measure E) (Q : E → Measure S) (hQ : Measurable Q) :
    Measure (E × S) :=
  τ ⊗ₘ (⟨Q, hQ⟩ : Kernel E S)

/-- Definitional unfolding of `enlargedMixtureMeasure`. -/
lemma enlargedMixtureMeasure_def (τ : Measure E) (Q : E → Measure S) (hQ : Measurable Q) :
    enlargedMixtureMeasure τ Q hQ = τ ⊗ₘ (⟨Q, hQ⟩ : Kernel E S) := rfl

/-- The Markov reconstruction kernel $y \mapsto \delta_y \otimes Q(y, \cdot)$ from $E$ to
$E \times S$ witnessing sufficiency of the first coordinate projection. -/
@[expose] def enlargedReconstructionKernel (Q : E → Measure S) (hQ : Measurable Q) :
    Kernel E (E × S) :=
  Kernel.id ×ₖ (⟨Q, hQ⟩ : Kernel E S)

/-- Definitional unfolding of `enlargedReconstructionKernel`. -/
lemma enlargedReconstructionKernel_def (Q : E → Measure S) (hQ : Measurable Q) :
    enlargedReconstructionKernel Q hQ = Kernel.id ×ₖ (⟨Q, hQ⟩ : Kernel E S) := rfl

/-- Pointwise evaluation of `enlargedReconstructionKernel`. -/
theorem enlargedReconstructionKernel_apply {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) (y : E) :
    enlargedReconstructionKernel Q hQ y = (Measure.dirac y).prod (Q y) := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedReconstructionKernel_def, Kernel.prod_apply, Kernel.id_apply]
  rfl

/-- `enlargedReconstructionKernel` is a Markov kernel whenever each $Q(y, \cdot)$ is a
probability measure. -/
theorem isMarkovKernel_enlargedReconstructionKernel {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    IsMarkovKernel (enlargedReconstructionKernel Q hQ) := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedReconstructionKernel_def]
  infer_instance

/-- The enlarged joint measure `enlargedMixtureMeasure τ Q hQ` is a probability measure whenever
$\tau$ is a probability measure and each $Q(y, \cdot)$ is a probability measure. -/
theorem isProbabilityMeasure_enlargedMixtureMeasure (τ : Measure E) [IsProbabilityMeasure τ]
    {Q : E → Measure S} (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    IsProbabilityMeasure (enlargedMixtureMeasure τ Q hQ) := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedMixtureMeasure_def]
  infer_instance

/-- Product-set formula for `enlargedMixtureMeasure`:
$(\tau \otimes Q)(A \times B) = \int_A Q(y, B)\,\tau(\mathrm{d}y)$ for measurable $A, B$. -/
theorem enlargedMixtureMeasure_prod_apply (τ : Measure E) [SFinite τ] {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y))
    {A : Set E} {B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    enlargedMixtureMeasure τ Q hQ (A ×ˢ B) = ∫⁻ y in A, Q y B ∂τ := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  exact Measure.compProd_apply_prod hA hB

/-- The first marginal of `enlargedMixtureMeasure τ Q hQ` is the mixing measure $\tau$. -/
theorem enlargedMixtureMeasure_map_fst (τ : Measure E) [SFinite τ] {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    (enlargedMixtureMeasure τ Q hQ).map Prod.fst = τ := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  exact Measure.fst_compProd τ (⟨Q, hQ⟩ : Kernel E S)

/-- The second marginal of `enlargedMixtureMeasure τ Q hQ` is the mixture
$\tau.\mathrm{bind}\;Q$. -/
theorem enlargedMixtureMeasure_map_snd (τ : Measure E) [SFinite τ] {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    (enlargedMixtureMeasure τ Q hQ).map Prod.snd = τ.bind Q := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  exact Measure.snd_compProd τ (⟨Q, hQ⟩ : Kernel E S)

/-- Giry-bind presentation of `enlargedMixtureMeasure`:
$\tau \otimes Q = \int (\delta_y \otimes Q(y, \cdot))\,\tau(\mathrm{d}y)$. -/
theorem enlargedMixtureMeasure_eq_bind (τ : Measure E) [SFinite τ] {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    enlargedMixtureMeasure τ Q hQ = τ.bind (fun y ↦ (Measure.dirac y).prod (Q y)) := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedMixtureMeasure_def, Measure.compProd_eq_comp_prod]
  congr 1
  funext y
  rw [Kernel.prod_apply, Kernel.id_apply]
  rfl

/-- Parameter-free Markov reconstruction of `enlargedMixtureMeasure` from its first marginal:
$\kappa \circ_m ((\tau \otimes Q)_\#\,\mathrm{fst}) = \tau \otimes Q$. -/
theorem enlargedReconstructionKernel_comp_map_fst (τ : Measure E) [SFinite τ] {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    enlargedReconstructionKernel Q hQ ∘ₘ ((enlargedMixtureMeasure τ Q hQ).map Prod.fst) =
      enlargedMixtureMeasure τ Q hQ := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedMixtureMeasure_map_fst τ hQ hQ_prob, enlargedReconstructionKernel_def,
    enlargedMixtureMeasure_def, ← Measure.compProd_eq_comp_prod]

/-- Parametric enlarged experiment kernel $\theta \mapsto \tau_\theta \otimes Q$ on $E \times S$
associated with a parametric mixing kernel $\tau : \Theta \rightsquigarrow E$. -/
@[expose] def enlargedMixtureKernel {Θ : Type*} [MeasurableSpace Θ] (τ : Kernel Θ E)
    (Q : E → Measure S) (hQ : Measurable Q) : Kernel Θ (E × S) :=
  enlargedReconstructionKernel Q hQ ∘ₖ τ

/-- Definitional unfolding of `enlargedMixtureKernel`. -/
lemma enlargedMixtureKernel_def {Θ : Type*} [MeasurableSpace Θ] (τ : Kernel Θ E)
    (Q : E → Measure S) (hQ : Measurable Q) :
    enlargedMixtureKernel τ Q hQ = enlargedReconstructionKernel Q hQ ∘ₖ τ := rfl

/-- Evaluation of `enlargedMixtureKernel` at $\theta$ equals `enlargedMixtureMeasure`. -/
theorem enlargedMixtureKernel_apply {Θ : Type*} [MeasurableSpace Θ] (τ : Kernel Θ E)
    [IsSFiniteKernel τ] {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) (θ : Θ) :
    enlargedMixtureKernel τ Q hQ θ = enlargedMixtureMeasure (τ θ) Q hQ := by
  have : IsMarkovKernel (⟨Q, hQ⟩ : Kernel E S) := ⟨hQ_prob⟩
  rw [enlargedMixtureKernel_def, Kernel.comp_apply, enlargedReconstructionKernel_def,
    enlargedMixtureMeasure_def, ← Measure.compProd_eq_comp_prod]

/-- First-marginal law of `enlargedMixtureKernel` is the mixing kernel $\tau$. -/
theorem enlargedMixtureKernel_map_fst {Θ : Type*} [MeasurableSpace Θ] (τ : Kernel Θ E)
    [IsSFiniteKernel τ] {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    (enlargedMixtureKernel τ Q hQ).map Prod.fst = τ := by
  ext θ A hA
  rw [Kernel.map_apply' _ measurable_fst θ hA, enlargedMixtureKernel_apply τ hQ hQ_prob θ,
    ← Measure.map_apply measurable_fst hA, enlargedMixtureMeasure_map_fst (τ θ) hQ hQ_prob]

/-- Sufficiency of the first projection `Prod.fst` for any enlarged mixture experiment
`enlargedMixtureKernel τ Q hQ`, in the sense of Blackwell Markov garbling. -/
theorem isBlackwellSufficient_fst_enlargedMixtureKernel {Θ : Type*} [MeasurableSpace Θ]
    (τ : Kernel Θ E) [IsSFiniteKernel τ] {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    IsBlackwellSufficient ((enlargedMixtureKernel τ Q hQ).map Prod.fst)
      (enlargedMixtureKernel τ Q hQ) := by
  rw [isBlackwellSufficient_iff]
  refine ⟨enlargedReconstructionKernel Q hQ,
    isMarkovKernel_enlargedReconstructionKernel hQ hQ_prob, ?_⟩
  rw [enlargedMixtureKernel_map_fst τ hQ hQ_prob, enlargedMixtureKernel_def]

/-- Blackwell equivalence between `enlargedMixtureKernel τ Q hQ` and its first projection
`Prod.fst`. -/
theorem isBlackwellEquivalent_fst_enlargedMixtureKernel {Θ : Type*} [MeasurableSpace Θ]
    (τ : Kernel Θ E) [IsSFiniteKernel τ] {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    IsBlackwellEquivalent (enlargedMixtureKernel τ Q hQ)
      ((enlargedMixtureKernel τ Q hQ).map Prod.fst) :=
  (isBlackwellEquivalent_map_iff _ measurable_fst).mpr
    (isBlackwellSufficient_fst_enlargedMixtureKernel τ hQ hQ_prob)

/-- Sufficiency of `Prod.fst` over any family $D$ of probability measures on $E$ indexed by its
subtype with the Giry $\sigma$-algebra. -/
theorem isBlackwellSufficient_fst_enlargedMixture_subset (D : Set (Measure E))
    (hD : ∀ τ ∈ D, IsProbabilityMeasure τ) {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) :
    let τKer : Kernel D E := ⟨Subtype.val, measurable_subtype_coe⟩
    IsBlackwellSufficient ((enlargedMixtureKernel τKer Q hQ).map Prod.fst)
      (enlargedMixtureKernel τKer Q hQ) := by
  intro τKer
  have : IsMarkovKernel τKer := ⟨fun d ↦ hD d.1 d.2⟩
  exact isBlackwellSufficient_fst_enlargedMixtureKernel τKer hQ hQ_prob

end EnlargedMixture

/-! ### Countable sufficiency obstruction for the noncentral chi-squared family -/

section NeymanObstruction

private lemma noncentralChiSq_one_two_ratio_eq {x : ℝ} (hx : 0 < x) :
    noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1)) x /
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2)) x =
      exp 1 * (cosh (√(2 * x)) / cosh (√(4 * x))) := by
  rw [toNNReal_of_nonneg (by positivity : 0 ≤ 2 * (1 : ℝ)),
    toNNReal_of_nonneg (by positivity : 0 ≤ 2 * (2 : ℝ)),
    noncentralChiSquaredPDFReal_one_eq_cosh one_pos hx,
    noncentralChiSquaredPDFReal_one_eq_cosh two_pos hx]
  have hrpow : (2 * π * x) ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  have hcosh4 : cosh (√(2 * 2 * x)) ≠ 0 := (cosh_pos _).ne'
  have hexp1 : exp (-1 - x / 2) / exp (-2 - x / 2) = exp 1 := by
    rw [← exp_sub]; congr 1; ring
  calc ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-1 - x / 2) * cosh (√(2 * 1 * x))) /
        ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-2 - x / 2) * cosh (√(2 * 2 * x)))
      = (exp (-1 - x / 2) / exp (-2 - x / 2)) *
          (cosh (√(2 * x)) / cosh (√(4 * x))) := by
          rw [mul_one, show (2 : ℝ) * 2 = 4 by norm_num]; field_simp [hrpow, hcosh4]
    _ = exp 1 * (cosh (√(2 * x)) / cosh (√(4 * x))) := by rw [hexp1]

private lemma strictAntiOn_cosh_div_cosh_sqrt_two :
    StrictAntiOn (fun u : ℝ ↦ cosh u / cosh (√2 * u)) (Ioi 0) := by
  let f : ℝ → ℝ := fun u ↦ cosh u / cosh (√2 * u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f
      ((sinh u * cosh (√2 * u) - √2 * cosh u * sinh (√2 * u)) / cosh (√2 * u) ^ 2) u := by
    intro u
    have hc : HasDerivAt (fun t : ℝ ↦ cosh (√2 * t)) (sinh (√2 * u) * √2) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul √2).cosh
    refine ((hasDerivAt_cosh u).div hc (cosh_pos _).ne').congr_deriv ?_
    ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [(hf_deriv u).deriv]
  have hu_pos : 0 < u := mem_Ioi.mp (interior_subset hu)
  have hsqrt2 : 1 < √2 := by
    rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsub : sinh (√2 * u) * cosh u - cosh (√2 * u) * sinh u = sinh (√2 * u - u) :=
    (sinh_sub (√2 * u) u).symm
  have hdiff_pos : 0 < √2 * u - u := by nlinarith
  have hnum_neg : sinh u * cosh (√2 * u) - √2 * cosh u * sinh (√2 * u) < 0 := by
    have heq : √2 * cosh u * sinh (√2 * u) - sinh u * cosh (√2 * u) =
        (√2 - 1) * cosh u * sinh (√2 * u) + (sinh (√2 * u) * cosh u - cosh (√2 * u) * sinh u) := by
      ring
    rw [hsub] at heq
    have hpos1 : 0 < (√2 - 1) * cosh u * sinh (√2 * u) :=
      mul_pos (mul_pos (sub_pos.mpr hsqrt2) (cosh_pos u)) (sinh_pos_iff.mpr (by positivity))
    have hpos2 : 0 < sinh (√2 * u - u) := sinh_pos_iff.mpr hdiff_pos
    linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (cosh_pos _))

/-- Continuity on $(0, \infty)$ of the likelihood ratio $g_{1,1}(x) / g_{1,2}(x)$ between
$\chi^2_1(2)$ and $\chi^2_1(4)$. -/
theorem continuousOn_noncentralChiSq_one_two_ratio :
    ContinuousOn
      (fun x : ℝ ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1)) x /
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2)) x)
      (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ exp 1 * (cosh (√(2 * x)) / cosh (√(4 * x)))) (Ioi 0) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.mul
      ((continuous_cosh.comp (continuous_const.mul continuous_id).sqrt).div
        (continuous_cosh.comp (continuous_const.mul continuous_id).sqrt) fun x ↦ (cosh_pos _).ne')
  exact hcont.congr fun x hx ↦ noncentralChiSq_one_two_ratio_eq (mem_Ioi.mp hx)

/-- Strict monotonicity (decreasing) on $(0, \infty)$ of the likelihood ratio
$g_{1,1}(x) / g_{1,2}(x)$ between $\chi^2_1(2)$ and $\chi^2_1(4)$. -/
theorem strictAntiOn_noncentralChiSq_one_two_ratio :
    StrictAntiOn
      (fun x : ℝ ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1)) x /
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2)) x)
      (Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hy_pos : 0 < y := mem_Ioi.mp hy
  dsimp only
  rw [noncentralChiSq_one_two_ratio_eq hx_pos, noncentralChiSq_one_two_ratio_eq hy_pos]
  have h42 : ∀ z : ℝ, 0 ≤ z → √(4 * z) = √2 * √(2 * z) := fun z hz ↦ by
    rw [← sqrt_mul zero_le_two, show (2 : ℝ) * (2 * z) = 4 * z by ring]
  rw [h42 x hx_pos.le, h42 y hy_pos.le]
  refine mul_lt_mul_of_pos_left ?_ (exp_pos 1)
  exact strictAntiOn_cosh_div_cosh_sqrt_two (mem_Ioi.mpr (sqrt_pos.mpr (by positivity)))
    (mem_Ioi.mpr (sqrt_pos.mpr (by positivity))) (sqrt_lt_sqrt (by positivity) (by linarith))

private lemma false_of_ae_ratio_in_countable_range {R : Set ℝ} (hR : R.Countable)
    (hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1)) x /
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2)) x ∈ R) :
    False := by
  let f : ℝ → ℝ := fun x ↦
    noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1)) x /
      noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2)) x
  let S : Set ℝ := {x ∈ Ioi (0 : ℝ) | f x ∈ R}
  have hS_inj : Set.InjOn f S := strictAntiOn_noncentralChiSq_one_two_ratio.injOn.mono
    (fun _ hx ↦ hx.1)
  have hS_cnt : S.Countable := by
    have : Countable R := hR.to_subtype
    have : Countable S := Function.Injective.countable
      (f := fun x : S ↦ (⟨f x.1, x.2.2⟩ : R)) fun x y h ↦
        Subtype.ext (hS_inj x.2 y.2 (congrArg Subtype.val h))
    exact Set.to_countable S
  have hS_vol : volume (S ∩ Ioo (0 : ℝ) 1) = 0 :=
    (hS_cnt.mono inter_subset_left).measure_zero volume
  have hnull : volume ((Ioi (0 : ℝ)) \ S) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    have hsub : (Ioi (0 : ℝ)) \ S ⊆ {x | ¬ (x ∈ Ioi (0 : ℝ) → f x ∈ R)} := fun x hx h ↦
      hx.2 ⟨hx.1, h hx.1⟩
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ (S ∩ Ioo (0 : ℝ) 1) ∪ ((Ioi (0 : ℝ)) \ S) := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hxS, hx⟩
    · exact Or.inr ⟨mem_Ioi.mpr hx.1, hxS⟩
  have hvol_le : volume (Ioo (0 : ℝ) 1) ≤ 0 := by
    calc volume (Ioo (0 : ℝ) 1)
        ≤ volume ((S ∩ Ioo (0 : ℝ) 1) ∪ ((Ioi (0 : ℝ)) \ S)) := measure_mono hIoo_sub
      _ ≤ volume (S ∩ Ioo (0 : ℝ) 1) + volume ((Ioi (0 : ℝ)) \ S) := measure_union_le _ _
      _ = 0 := by rw [hS_vol, hnull, add_zero]
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hvol_le
  exact one_ne_zero (le_bot_iff.mp hvol_le)

private lemma volume_Ioi_absolutelyContinuous_noncentralChiSq (θ : ℝ) :
    volume.restrict (Ioi (0 : ℝ)) ≪ noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one,
    withDensity_apply _ hs] at hs0
  have hdens_pos : ∀ x ∈ s ∩ Ioi 0,
      0 < noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x := fun x hx ↦
    noncentralChiSquaredPDF_pos zero_le_one (Or.inl one_ne_zero) (mem_Ioi.mp hx.2)
  have hzero : ∫⁻ x in s ∩ Ioi 0, noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x ∂volume = 0 := by
    refine le_antisymm ?_ bot_le
    calc ∫⁻ x in s ∩ Ioi 0, noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x ∂volume
        ≤ ∫⁻ x in s, noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x ∂volume :=
          lintegral_mono_set inter_subset_left
      _ = 0 := hs0
  rw [setLIntegral_eq_zero_iff' (hs.inter measurableSet_Ioi)
    (measurable_noncentralChiSquaredPDF 1 _).aemeasurable] at hzero
  have hnull : volume (s ∩ Ioi 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hzero] with x hx hmem
    exact (hdens_pos x hmem).ne' (hx hmem)
  rw [Measure.restrict_apply hs]
  exact hnull

private def measurableAtom {E : Type*} [MeasurableSpace E] (e : E) : Set E :=
  ⋂ B ∈ {B : Set E | MeasurableSet B ∧ e ∈ B}, B

private lemma mem_measurableAtom_self {E : Type*} [MeasurableSpace E] (e : E) :
    e ∈ measurableAtom e := by
  simp only [measurableAtom, mem_iInter]
  exact fun _ h ↦ h.2

private lemma measurableSet_measurableAtom {E : Type*} [MeasurableSpace E] [Countable E]
    (e : E) : MeasurableSet (measurableAtom e) := by
  classical
  let off : Set E := (measurableAtom e)ᶜ
  have hoff_cnt : off.Countable := Set.to_countable off
  have hpick : ∀ x : off, ∃ B : Set E, MeasurableSet B ∧ e ∈ B ∧ x.1 ∉ B := by
    rintro ⟨x, hx⟩
    simp only [off, mem_compl_iff, measurableAtom, mem_iInter, not_forall] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    exact ⟨B, hB.1, hB.2, hxB⟩
  choose B hBm heB hxB using hpick
  have heq : measurableAtom e = ⋂ x : off, B x := by
    refine Subset.antisymm (subset_iInter fun x ↦ ?_) (fun y hy ↦ ?_)
    · exact iInter₂_subset (B x) ⟨hBm x, heB x⟩
    · by_contra hny
      exact hxB ⟨y, hny⟩ (mem_iInter.mp hy ⟨y, hny⟩)
  rw [heq]
  exact MeasurableSet.iInter hBm

private lemma eq_on_measurableAtom_of_measurable {E α : Type*} [MeasurableSpace E]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : E → α} (hf : Measurable f) (e : E)
    {x : E} (hx : x ∈ measurableAtom e) : f x = f e := by
  have hpre : MeasurableSet (f ⁻¹' {f e}) := hf (measurableSet_singleton (f e))
  have he : e ∈ f ⁻¹' {f e} := rfl
  exact mem_iInter₂.mp hx (f ⁻¹' {f e}) ⟨hpre, he⟩

private lemma volume_eq_zero_of_setIntegral_eq_zero {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f A) (hf_pos : ∀ x ∈ A, 0 < f x)
    (hi : ∫ x in A, f x = 0) : volume A = 0 := by
  by_contra hne
  have hstrict : 0 < ∫ x in A, f x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hA).2 (Eventually.of_forall fun x hx ↦ (hf_pos x hx).le)) hf_int]
    have hsub : A ⊆ Function.support f ∩ A := fun x hx ↦ ⟨(hf_pos x hx).ne', hx⟩
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hsub)
  linarith

/-- No countable discrete sufficient statistic for $\chi^2_1(2\theta)$ in conditional-kernel
form: for any countable measurable space $E$ and measurable statistic $T : \mathbb{R} \to E$, there
is no conditional probability kernel $Q : E \rightsquigarrow \mathbb{R}$ satisfying the regular
conditional distribution identity across all $\theta > 0$. -/
theorem not_exists_countable_conditionalKernel_noncentralChiSq_one
    {E : Type*} [MeasurableSpace E] [Countable E]
    (T : ℝ → E) (hT : Measurable T) (Q : Kernel E ℝ) :
    ¬ (∀ θ : ℝ, 0 < θ → ∀ (B : Set E) (A : Set ℝ), MeasurableSet B → MeasurableSet A →
        noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)) (A ∩ T ⁻¹' B) =
          ∫⁻ e in B, Q e A ∂((noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))).map T)) := by
  intro hcond
  let P : ℝ → Measure ℝ := fun θ ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))
  let g₁ : ℝ → ℝ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1))
  let g₂ : ℝ → ℝ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2))
  have hprob1 : IsProbabilityMeasure (P 1) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hprob2 : IsProbabilityMeasure (P 2) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hfiber : ∀ (θ : ℝ), 0 < θ → ∀ (e : E) {A : Set ℝ}, MeasurableSet A →
      P θ (A ∩ T ⁻¹' measurableAtom e) = Q e A * P θ (T ⁻¹' measurableAtom e) := by
    intro θ hθ e A hA
    have hm_atom := measurableSet_measurableAtom e
    rw [hcond θ hθ (measurableAtom e) A hm_atom hA]
    have hcongr : Set.EqOn (fun e' ↦ Q e' A) (fun _ ↦ Q e A) (measurableAtom e) := fun e' he' ↦
      eq_on_measurableAtom_of_measurable (Kernel.measurable_coe Q hA) e he'
    rw [setLIntegral_congr_fun hm_atom hcongr, setLIntegral_const,
      Measure.map_apply hT hm_atom]
  have hcross : ∀ (e : E) {A : Set ℝ}, MeasurableSet A →
      P 1 (A ∩ T ⁻¹' measurableAtom e) * P 2 (T ⁻¹' measurableAtom e) =
        P 2 (A ∩ T ⁻¹' measurableAtom e) * P 1 (T ⁻¹' measurableAtom e) := by
    intro e A hA
    rw [hfiber 1 one_pos e hA, hfiber 2 two_pos e hA]
    ring
  let c₁ : E → ℝ := fun e ↦ (P 1 (T ⁻¹' measurableAtom e)).toReal
  let c₂ : E → ℝ := fun e ↦ (P 2 (T ⁻¹' measurableAtom e)).toReal
  have hae_e : ∀ e : E, ∀ᵐ x ∂(volume.restrict (T ⁻¹' measurableAtom e ∩ Ioi 0)),
      g₁ x / g₂ x = c₁ e / c₂ e := by
    intro e
    let Se : Set ℝ := T ⁻¹' measurableAtom e ∩ Ioi 0
    have hm_Se : MeasurableSet Se := (hT (measurableSet_measurableAtom e)).inter measurableSet_Ioi
    by_cases hc2 : P 2 (T ⁻¹' measurableAtom e) = 0
    · have hvol0 : volume.restrict (Ioi (0 : ℝ)) (T ⁻¹' measurableAtom e) = 0 :=
        (volume_Ioi_absolutelyContinuous_noncentralChiSq 2) hc2
      have hvolSe : volume Se = 0 := by
        dsimp only [Se]
        rwa [Measure.restrict_apply (hT (measurableSet_measurableAtom e))] at hvol0
      rw [ae_iff, Measure.restrict_apply' hm_Se]
      exact measure_mono_null inter_subset_right hvolSe
    · have hc2_pos : 0 < c₂ e := ENNReal.toReal_pos hc2 (measure_ne_top (P 2) _)
      have hset_eq : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Se →
          ∫ x in A, (c₂ e * g₁ x - c₁ e * g₂ x) = 0 := by
        intro A hA hASe
        have hA1 : A ∩ T ⁻¹' measurableAtom e = A :=
          inter_eq_left.mpr (hASe.trans inter_subset_left)
        have hcr := hcross e hA
        rw [hA1] at hcr
        have hm1 : P 1 A = ∫⁻ x in A, ENNReal.ofReal (g₁ x) := by
          dsimp only [P, g₁]
          rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _, withDensity_apply _ hA]
          simp_rw [noncentralChiSquaredPDF_eq_ofReal]
        have hm2 : P 2 A = ∫⁻ x in A, ENNReal.ofReal (g₂ x) := by
          dsimp only [P, g₂]
          rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _, withDensity_apply _ hA]
          simp_rw [noncentralChiSquaredPDF_eq_ofReal]
        have hcr_real := congrArg ENNReal.toReal hcr
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hcr_real
        have hint1 : IntegrableOn g₁ A := (integrable_noncentralChiSquaredPDFReal 1 _).integrableOn
        have hint2 : IntegrableOn g₂ A := (integrable_noncentralChiSquaredPDFReal 1 _).integrableOn
        have hr1 : (P 1 A).toReal = ∫ x in A, g₁ x := by
          rw [hm1, ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x ↦ noncentralChiSquaredPDFReal_nonneg _ _ x)
            hint1.aestronglyMeasurable]
        have hr2 : (P 2 A).toReal = ∫ x in A, g₂ x := by
          rw [hm2, ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun x ↦ noncentralChiSquaredPDFReal_nonneg _ _ x)
            hint2.aestronglyMeasurable]
        rw [hr1, hr2] at hcr_real
        change (∫ x in A, g₁ x) * c₂ e = (∫ x in A, g₂ x) * c₁ e at hcr_real
        rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
        linarith
      let Ap : Set ℝ := Se ∩ {x | c₁ e * g₂ x < c₂ e * g₁ x}
      let Am : Set ℝ := Se ∩ {x | c₂ e * g₁ x < c₁ e * g₂ x}
      have hm_g1 : Measurable g₁ := measurable_noncentralChiSquaredPDFReal 1 _
      have hm_g2 : Measurable g₂ := measurable_noncentralChiSquaredPDFReal 1 _
      have hm_Ap : MeasurableSet Ap :=
        hm_Se.inter (measurableSet_lt (hm_g2.const_mul _) (hm_g1.const_mul _))
      have hm_Am : MeasurableSet Am :=
        hm_Se.inter (measurableSet_lt (hm_g1.const_mul _) (hm_g2.const_mul _))
      have hAp_zero : volume Ap = 0 :=
        volume_eq_zero_of_setIntegral_eq_zero hm_Ap
          (((integrable_noncentralChiSquaredPDFReal 1 _).const_mul _).integrableOn.sub
            ((integrable_noncentralChiSquaredPDFReal 1 _).const_mul _).integrableOn)
          (fun _ hx ↦ sub_pos.mpr hx.2) (hset_eq hm_Ap inter_subset_left)
      have hAm_zero : volume Am = 0 := by
        refine volume_eq_zero_of_setIntegral_eq_zero hm_Am
          (((integrable_noncentralChiSquaredPDFReal 1 _).const_mul _).integrableOn.sub
            ((integrable_noncentralChiSquaredPDFReal 1 _).const_mul _).integrableOn)
          (fun _ hx ↦ sub_pos.mpr hx.2) ?_
        have hAm_eq := hset_eq hm_Am inter_subset_left
        have hneg : (fun x ↦ c₁ e * g₂ x - c₂ e * g₁ x) =
            fun x ↦ -(c₂ e * g₁ x - c₁ e * g₂ x) := by ext x; ring
        change ∫ x in Am, (c₁ e * g₂ x - c₂ e * g₁ x) = 0
        rw [hneg, integral_neg, hAm_eq, neg_zero]
      rw [ae_iff, Measure.restrict_apply' hm_Se]
      have hsub : {x | ¬ (g₁ x / g₂ x = c₁ e / c₂ e)} ∩ Se ⊆ Ap ∪ Am := by
        rintro x ⟨hne, hxSe⟩
        have hx_pos : 0 < x := mem_Ioi.mp hxSe.2
        have hg2_pos : 0 < g₂ x := noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero)
          hx_pos
        have hcross_ne : c₂ e * g₁ x ≠ c₁ e * g₂ x := by
          intro heq
          apply hne
          rw [div_eq_div_iff hg2_pos.ne' hc2_pos.ne']
          linarith
        rcases lt_or_gt_of_ne hcross_ne with hlt | hgt
        · exact Or.inr ⟨hxSe, hlt⟩
        · exact Or.inl ⟨hxSe, hgt⟩
      exact measure_mono_null hsub (measure_union_null hAp_zero hAm_zero)
  have hae_ratio : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      g₁ x / g₂ x ∈ Set.range (fun e : E ↦ c₁ e / c₂ e) := by
    have hcov : Ioi (0 : ℝ) = ⋃ e : E, (T ⁻¹' measurableAtom e ∩ Ioi 0) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun hx ↦ ⟨T x, mem_measurableAtom_self (T x), hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [hcov, ae_restrict_iUnion_iff]
    intro e
    filter_upwards [hae_e e] with x hx
    exact ⟨e, hx.symm⟩
  exact false_of_ae_ratio_in_countable_range (Set.countable_range _) hae_ratio

/-- **No countable Neyman factorization for $\chi^2_1(2\theta)$ (general $\sigma$-finite
dominating measure)**: for any countable type $E$, map $T : \mathbb{R} \to E$, and
$\sigma$-finite measure $\nu$ dominating the family via measurable nonnegative densities $p_\theta$,
there are no factorization functions $k : \mathbb{R} \to E \to \mathbb{R}$ and $h : \mathbb{R} \to
\mathbb{R}$ with $p_\theta(x) = k(\theta, T(x))\,h(x)$ $\nu$-a.e. for every $\theta > 0$. -/
theorem not_exists_countable_neymanFactorization_noncentralChiSq_one
    {E : Type*} [Countable E] (T : ℝ → E)
    {ν : Measure ℝ} (p : ℝ → ℝ → ℝ)
    (hp_meas : ∀ θ : ℝ, 0 < θ → Measurable (p θ))
    (hp_nonneg : ∀ θ : ℝ, 0 < θ → ∀ x : ℝ, 0 ≤ p θ x)
    (hp_dens : ∀ θ : ℝ, 0 < θ →
      noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)) =
        ν.withDensity (fun x ↦ ENNReal.ofReal (p θ x)))
    (k : ℝ → E → ℝ) (h : ℝ → ℝ) :
    ¬ (∀ θ : ℝ, 0 < θ → ∀ᵐ x ∂ν, p θ x = k θ (T x) * h x) := by
  intro hfac
  let P₁ : Measure ℝ := noncentralChiSquaredMeasure 1 (toNNReal (2 * 1))
  let P₂ : Measure ℝ := noncentralChiSquaredMeasure 1 (toNNReal (2 * 2))
  let g₁ : ℝ → ℝ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * 1))
  let g₂ : ℝ → ℝ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * 2))
  have hprob1 : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hprob2 : IsProbabilityMeasure P₂ :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hP2_ac_ν : P₂ ≪ ν := by
    dsimp only [P₂]
    rw [hp_dens 2 two_pos]
    exact withDensity_absolutelyContinuous _ _
  have hvol_ac_P2 : volume.restrict (Ioi (0 : ℝ)) ≪ P₂ :=
    volume_Ioi_absolutelyContinuous_noncentralChiSq 2
  have hP1_ac_P2 : P₁ ≪ P₂ := by
    have hP1_ac_vol : P₁ ≪ volume.restrict (Ioi (0 : ℝ)) := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
      rw [show P₁ = volume.withDensity (noncentralChiSquaredPDF 1 (toNNReal (2 * 1))) from
        noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _, withDensity_apply _ hs]
      rw [Measure.restrict_apply hs] at hs0
      have hcongr :
          ∀ᵐ x ∂(volume.restrict s), noncentralChiSquaredPDF 1 (toNNReal (2 * 1)) x = 0 := by
        rw [ae_restrict_iff' hs]
        filter_upwards [compl_mem_ae_iff.mpr hs0] with x hx hxs
        have hnot : ¬ (0 < x) := fun hpos ↦ hx ⟨hxs, hpos⟩
        exact noncentralChiSquaredPDF_of_nonpos (not_lt.mp hnot)
      rw [lintegral_congr_ae hcongr, lintegral_zero]
    exact hP1_ac_vol.trans hvol_ac_P2
  have hP1_eq_g : P₁ = P₂.withDensity (fun x ↦ ENNReal.ofReal (g₁ x / g₂ x)) := by
    have h1 : P₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (g₁ x)) := by
      rw [show P₁ = volume.withDensity (noncentralChiSquaredPDF 1 (toNNReal (2 * 1))) from
        noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _]
      congr 1; funext x; exact noncentralChiSquaredPDF_eq_ofReal _ _ _
    have h2 : P₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (g₂ x)) := by
      rw [show P₂ = volume.withDensity (noncentralChiSquaredPDF 1 (toNNReal (2 * 2))) from
        noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _]
      congr 1; funext x; exact noncentralChiSquaredPDF_eq_ofReal _ _ _
    have hm_g1_div : Measurable fun x ↦ g₁ x / g₂ x :=
      (measurable_noncentralChiSquaredPDFReal 1 _).div (measurable_noncentralChiSquaredPDFReal 1 _)
    have hmul : (volume.withDensity fun x ↦ ENNReal.ofReal (g₂ x)).withDensity
        (fun x ↦ ENNReal.ofReal (g₁ x / g₂ x)) =
        volume.withDensity ((fun x ↦ ENNReal.ofReal (g₂ x)) *
          fun x ↦ ENNReal.ofReal (g₁ x / g₂ x)) :=
      (withDensity_mul volume (measurable_noncentralChiSquaredPDFReal 1 _).ennreal_ofReal
        hm_g1_div.ennreal_ofReal).symm
    rw [h2, hmul, h1]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    by_cases hx : 0 < x
    · have hg2_pos : 0 < g₂ x := noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero) hx
      rw [← ENNReal.ofReal_mul hg2_pos.le, mul_div_cancel₀ _ hg2_pos.ne']
    · have hle : x ≤ 0 := not_lt.mp hx
      simp [g₁, g₂, noncentralChiSquaredPDFReal_of_nonpos hle]
  have hP1_eq_p : P₁ = P₂.withDensity (fun x ↦ ENNReal.ofReal (p 1 x / p 2 x)) := by
    have hp2_pos_ae : ∀ᵐ x ∂P₂, 0 < p 2 x := by
      have h0 : P₂ {x | p 2 x ≤ 0} = 0 := by
        dsimp only [P₂]
        rw [hp_dens 2 two_pos, withDensity_apply _
          (measurableSet_le (hp_meas 2 two_pos) measurable_const)]
        have hzero : Set.EqOn (fun x ↦ ENNReal.ofReal (p 2 x)) 0 {x | p 2 x ≤ 0} := fun x hx ↦ by
          simp [ENNReal.ofReal_of_nonpos hx]
        rw [setLIntegral_congr_fun
          (measurableSet_le (hp_meas 2 two_pos) measurable_const) hzero]
        simp
      rw [ae_iff, show {a : ℝ | ¬ (0 < p 2 a)} = {x | p 2 x ≤ 0} by ext x; simp]
      exact h0
    have hP1_zero : P₁ {x | p 2 x ≤ 0} = 0 := hP1_ac_P2 (by
      rw [show {x | p 2 x ≤ 0} = {x | ¬ (0 < p 2 x)} by ext x; simp, ← ae_iff]
      exact hp2_pos_ae)
    have hp1_zero_ae : ∀ᵐ x ∂ν, p 2 x ≤ 0 → p 1 x = 0 := by
      have hm_set : MeasurableSet {x | p 2 x ≤ 0} :=
        measurableSet_le (hp_meas 2 two_pos) measurable_const
      dsimp only [P₁] at hP1_zero
      rw [hp_dens 1 one_pos, withDensity_apply _ hm_set,
        setLIntegral_eq_zero_iff' hm_set
          (hp_meas 1 one_pos).ennreal_ofReal.aemeasurable] at hP1_zero
      filter_upwards [hP1_zero] with x hx hx2
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hx2)) (hp_nonneg 1 one_pos x)
    have hmul_p : (ν.withDensity fun x ↦ ENNReal.ofReal (p 2 x)).withDensity
        (fun x ↦ ENNReal.ofReal (p 1 x / p 2 x)) =
        ν.withDensity ((fun x ↦ ENNReal.ofReal (p 2 x)) *
          fun x ↦ ENNReal.ofReal (p 1 x / p 2 x)) :=
      (withDensity_mul ν (hp_meas 2 two_pos).ennreal_ofReal
        ((hp_meas 1 one_pos).div (hp_meas 2 two_pos)).ennreal_ofReal).symm
    dsimp only [P₁, P₂]
    rw [hp_dens 2 two_pos, hmul_p, hp_dens 1 one_pos]
    refine withDensity_congr_ae ?_
    filter_upwards [hp1_zero_ae] with x hx
    dsimp only [Pi.mul_apply]
    rcases (hp_nonneg 2 two_pos x).eq_or_lt' with hx0 | hxpos
    · have hp1_0 : p 1 x = 0 := hx hx0.le
      simp [hx0, hp1_0]
    · rw [← ENNReal.ofReal_mul hxpos.le, mul_div_cancel₀ _ hxpos.ne']
  have hrn_eq : (fun x ↦ ENNReal.ofReal (g₁ x / g₂ x)) =ᵐ[P₂]
      fun x ↦ ENNReal.ofReal (p 1 x / p 2 x) := by
    have hm1 : Measurable fun x ↦ g₁ x / g₂ x :=
      (measurable_noncentralChiSquaredPDFReal 1 _).div
        (measurable_noncentralChiSquaredPDFReal 1 _)
    have hm2 : Measurable fun x ↦ p 1 x / p 2 x :=
      (hp_meas 1 one_pos).div (hp_meas 2 two_pos)
    have h1 := Measure.rnDeriv_withDensity P₂ hm1.ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity P₂ hm2.ennreal_ofReal
    rw [← hP1_eq_g] at h1
    rw [← hP1_eq_p] at h2
    exact h1.symm.trans h2
  have hae_ratio : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      g₁ x / g₂ x ∈ Set.range (fun e : E ↦ k 1 e / k 2 e) := by
    have h_ae1 := hvol_ac_P2 hrn_eq
    have h_ae2 := hvol_ac_P2 (hP2_ac_ν (hfac 1 one_pos))
    have h_ae3 := hvol_ac_P2 (hP2_ac_ν (hfac 2 two_pos))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h_ae1, h_ae2, h_ae3] with
      x hx h_eq h_f1 h_f2
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hg1_pos : 0 < g₁ x :=
      noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero) hx_pos
    have hg2_pos : 0 < g₂ x :=
      noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero) hx_pos
    have hratio_pos : 0 < g₁ x / g₂ x := div_pos hg1_pos hg2_pos
    have hreal_eq : g₁ x / g₂ x = p 1 x / p 2 x := by
      have hle : 0 ≤ p 1 x / p 2 x := div_nonneg (hp_nonneg 1 one_pos x) (hp_nonneg 2 two_pos x)
      exact (ENNReal.ofReal_eq_ofReal_iff hratio_pos.le hle).mp h_eq
    have hp2_ne : p 2 x ≠ 0 := by
      intro hp2_0
      rw [hp2_0, div_zero] at hreal_eq
      linarith
    rw [h_f1, h_f2] at hreal_eq
    rw [h_f2] at hp2_ne
    have hh_ne : h x ≠ 0 := right_ne_zero_of_mul hp2_ne
    refine ⟨T x, ?_⟩
    rw [hreal_eq, mul_div_mul_right _ _ hh_ne]
  exact false_of_ae_ratio_in_countable_range (Set.countable_range _) hae_ratio

/-- **No countable Neyman factorization for $\chi^2_1(2\theta)$ (Lebesgue-density form)**:
for any countable type $E$ and map $T : \mathbb{R} \to E$, the Lebesgue densities
$g_{1,\theta}$ of $\chi^2_1(2\theta)$ cannot factor as $g_{1,\theta}(x) = k(\theta, T(x))\,h(x)$
on $(0, \infty)$ for all $\theta > 0$. -/
theorem not_exists_countable_neymanFactorization_noncentralChiSq_one_lebesgue
    {E : Type*} [Countable E] (T : ℝ → E) (k : ℝ → E → ℝ) (h : ℝ → ℝ) :
    ¬ (∀ θ : ℝ, 0 < θ → ∀ x : ℝ, 0 < x →
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x = k θ (T x) * h x) := by
  intro hfac
  refine not_exists_countable_neymanFactorization_noncentralChiSq_one T (ν := volume)
    (fun θ x ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x)
    (fun θ _ ↦ measurable_noncentralChiSquaredPDFReal 1 _)
    (fun θ _ x ↦ noncentralChiSquaredPDFReal_nonneg _ _ _)
    (fun θ _ ↦ by
      rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one]
      congr 1; funext x; exact noncentralChiSquaredPDF_eq_ofReal _ _ _)
    k (fun x ↦ if 0 < x then h x else 0) ?_
  intro θ hθ
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : 0 < x
  · simp [hx, hfac θ hθ x hx]
  · simp [hx, noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx)]

end NeymanObstruction

/-! ### Fisher information data processing for mixture experiments -/

section FisherDataProcessing

/-- Data processing inequality for mixture families: if $\tau$ admits a parametric score at $\theta$
and the mixture family $t \mapsto \tau_t.\mathrm{bind}\;Q$ along a measurable Markov transition
family $Q$ admits a parametric score at $\theta$, then
$I_{\tau.\mathrm{bind}\;Q}(\theta) \le I_\tau(\theta)$. -/
theorem fisherInfo_bind_le {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
    {τ : ℝ → Measure E} {Q : E → Measure S} (hQ : Measurable Q)
    (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) {θ : ℝ}
    {u : Lp ℝ 2 (τ θ)} (hτ : InformationTheory.HasScoreAt τ θ u)
    {v : Lp ℝ 2 ((τ θ).bind Q)}
    (hbind : InformationTheory.HasScoreAt (fun t ↦ (τ t).bind Q) θ v) :
    InformationTheory.fisherInfo (fun t ↦ (τ t).bind Q) θ ≤
      InformationTheory.fisherInfo τ θ := by
  let κ : Kernel E S := ⟨Q, hQ⟩
  have : IsMarkovKernel κ := ⟨hQ_prob⟩
  have hfam : (fun t ↦ (τ t).bind Q) = fun t ↦ κ ∘ₘ τ t := rfl
  have h0 : (τ θ).bind Q = κ ∘ₘ τ θ := rfl
  have hbind' : InformationTheory.HasScoreAt (fun t ↦ κ ∘ₘ τ t) θ (h0 ▸ v) :=
    (InformationTheory.hasScoreAt_congr_nhds (P₁ := fun t ↦ (τ t).bind Q)
      (P₂ := fun t ↦ κ ∘ₘ τ t) (Eventually.of_forall fun t ↦ congrFun hfam t) h0 v).mp hbind
  have hfi := hτ.fisherInfo_comp_le hbind'
  rwa [InformationTheory.fisherInfo_congr_nhds (Eventually.of_forall fun t ↦ congrFun hfam t)]

/-- Poisson mixture representation of $\chi^2_1(2t)$ for all $t \in \mathbb{R}$:
$\chi^2_1(2t) = \mathrm{Po}(t).\mathrm{bind}\,(k \mapsto \chi^2_{2k+1})$. -/
theorem noncentralChiSquaredMeasure_one_eq_bind_poisson (t : ℝ) :
    noncentralChiSquaredMeasure 1 (toNNReal (2 * t)) =
      (poissonMeasure (toNNReal t)).bind (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) := by
  rw [noncentralChiSquaredMeasure_of_nonneg zero_le_one]
  have hrate : toNNReal (2 * t) / 2 = toNNReal t := by
    ext
    by_cases ht : 0 ≤ t
    · simp [ht]
    · have ht2 : 2 * t ≤ 0 := by linarith
      simp [toNNReal_of_nonpos ht2, toNNReal_of_nonpos (le_of_not_ge ht)]
  rw [hrate]
  congr 1
  funext k
  rw [add_comm (1 : ℝ)]

/-- Data processing inequality for the Poisson-to-$\chi^2_1(2\theta)$ mixture representation via
`InformationTheory.HasScoreAt.fisherInfo_comp_le`:
$I_{\chi^2_1(2\cdot)}(\theta) \le I_{\mathrm{Po}}(\theta)$ for all $\theta > 0$. -/
theorem fisherInfo_noncentralChiSquared_le_poisson {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.fisherInfo
        (fun t ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * t))) θ ≤
      InformationTheory.fisherInfo (fun t ↦ poissonMeasure (toNNReal t)) θ := by
  have h0 : noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)) =
      (poissonMeasure (toNNReal θ)).bind (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) :=
    noncentralChiSquaredMeasure_one_eq_bind_poisson θ
  have htau := hasScoreAt_poissonMeasure hθ
  have hnc := (InformationTheory.hasScoreAt_congr_nhds
    (Eventually.of_forall noncentralChiSquaredMeasure_one_eq_bind_poisson) h0
    (noncentralChiSqScore hθ)).mp (hasScoreAt_noncentralChiSquaredMeasure_one hθ)
  rw [InformationTheory.fisherInfo_congr_nhds
    (Eventually.of_forall noncentralChiSquaredMeasure_one_eq_bind_poisson)]
  exact fisherInfo_bind_le Measurable.of_discrete
    (fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)) htau hnc

/-- Classical Fisher information comparison $i_{\mathfrak{F}}(\theta) \le i_{\mathfrak{E}}(\theta)$
for $\theta > 0$, derived from the Markov-kernel data processing inequality. -/
theorem noncentralChiSqFisherInfo_le_poisson {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqFisherInfo θ ≤ poissonFisherInfo θ := by
  have hle := fisherInfo_noncentralChiSquared_le_poisson hθ
  rw [fisherInfo_noncentralChiSquaredMeasure_one hθ, fisherInfo_poissonMeasure hθ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by rw [poissonFisherInfo_eq hθ]; positivity)).mp hle

/-! #### Multivariate Fisher information matrix data processing (`\label{Fisher:matrix}`) -/

open InformationTheory
open scoped InnerProductSpace Matrix

private lemma dqmRemainderSq_cast {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ Q₁ Q₂ : Measure Ω}
    (hμ : μ₁ = μ₂) (hQ : Q₁ = Q₂) (t : ℝ) (u : Lp ℝ 2 μ₁) :
    MeasureTheory.dqmRemainderSq μ₂ Q₂ t (hμ ▸ u) = MeasureTheory.dqmRemainderSq μ₁ Q₁ t u := by
  cases hμ; cases hQ; rfl

private lemma norm_cast_lp {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (hμ : μ₁ = μ₂) (u : Lp ℝ 2 μ₁) : ‖(hμ ▸ u : Lp ℝ 2 μ₂)‖ = ‖u‖ := by cases hμ; rfl

private lemma hasScoreAt_zero_of_hasDirectionalScoreAt {V Ω : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace Ω] {P : V → Measure Ω} {θ v : V} {u : Lp ℝ 2 (P θ)}
    (h : HasDirectionalScoreAt P θ v u) :
    ∃ u' : Lp ℝ 2 (P (θ + (0 : ℝ) • v)),
      HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u' ∧ ‖u'‖ = ‖u‖ := by
  rw [hasDirectionalScoreAt_iff] at h
  have h0 : P θ = P (θ + (0 : ℝ) • v) := by simp
  refine ⟨h0 ▸ u, hasScoreAt_iff.mpr ⟨h0 ▸ h.1, by simpa only [zero_add] using h.2.1, ?_⟩,
    norm_cast_lp h0 u⟩
  exact h.2.2.congr fun t ↦ congrArg (t⁻¹ ^ 2 * ·) (dqmRemainderSq_cast h0
    (by simp : P (θ + t • v) = P (θ + (0 + t) • v)) t u).symm

/-- Squared $L^2$ directional-score norm contraction through a measurable Markov transition: if
$\tau$ has directional score $u$ and $\eta \mapsto (\tau\,\eta).\mathrm{bind}\;Q$ has directional
score $w$ at $\theta$ along $v$, then $\|w\|^2 \le \|u\|^2$. -/
theorem norm_directionalScore_bind_le {V E S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace E] [MeasurableSpace S] {τ : V → Measure E} {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) {θ v : V} {u : Lp ℝ 2 (τ θ)}
    (hτ : HasDirectionalScoreAt τ θ v u) {w : Lp ℝ 2 ((τ θ).bind Q)}
    (hbind : HasDirectionalScoreAt (fun η ↦ (τ η).bind Q) θ v w) : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let κ : Kernel E S := ⟨Q, hQ⟩; have : IsMarkovKernel κ := ⟨hQ_prob⟩
  obtain ⟨u', hτ', hu'⟩ := hasScoreAt_zero_of_hasDirectionalScoreAt hτ
  have hbind_κ : HasDirectionalScoreAt (fun η ↦ κ ∘ₘ τ η) θ v w := hbind
  obtain ⟨w', hbind', hw'⟩ := hasScoreAt_zero_of_hasDirectionalScoreAt hbind_κ
  have hle := hτ'.norm_score_comp_le hbind'; rwa [hw', hu'] at hle

/-- Quadratic-form Loewner comparison $v^\top i_{\mathfrak{F}}(\theta)\,v \le
v^\top i_{\mathfrak{E}}(\theta)\,v$ for Fisher information matrices under Markov garbling. -/
theorem dotProduct_mulVec_fisherMatrix_bind_le {ι E S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S] {τ : (ι → ℝ) → Measure E} {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) {θ : ι → ℝ}
    {S_E : (ι → ℝ) →L[ℝ] Lp ℝ 2 (τ θ)} (hτ : HasLinearScoreOpAt τ θ S_E)
    {S_F : (ι → ℝ) →L[ℝ] Lp ℝ 2 ((τ θ).bind Q)}
    (hbind : HasLinearScoreOpAt (fun η ↦ (τ η).bind Q) θ S_F) (v : ι → ℝ) :
    v ⬝ᵥ (fisherMatrix S_F *ᵥ v) ≤ v ⬝ᵥ (fisherMatrix S_E *ᵥ v) := by
  simpa only [dotProduct_mulVec_fisherMatrix_self] using norm_directionalScore_bind_le hQ hQ_prob
    (hasLinearScoreOpAt_iff.mp hτ v) (hasLinearScoreOpAt_iff.mp hbind v)

/-- **Multivariate Fisher information matrix data processing inequality** (`\label{Fisher:matrix}`,
Eq. `(18)`): under Markov-kernel reproducibility $\mathfrak{F} = \tau.\mathrm{bind}\;Q$,
$i_{\mathfrak{E}}(\theta) - i_{\mathfrak{F}}(\theta)$ is positive semidefinite. -/
theorem posSemidef_fisherMatrix_sub_of_bind {ι E S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S] {τ : (ι → ℝ) → Measure E} {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) {θ : ι → ℝ}
    {S_E : (ι → ℝ) →L[ℝ] Lp ℝ 2 (τ θ)} (hτ : HasLinearScoreOpAt τ θ S_E)
    {S_F : (ι → ℝ) →L[ℝ] Lp ℝ 2 ((τ θ).bind Q)}
    (hbind : HasLinearScoreOpAt (fun η ↦ (τ η).bind Q) θ S_F) :
    (fisherMatrix S_E - fisherMatrix S_F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_fisherMatrix S_E).sub (isHermitian_fisherMatrix S_F), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  exact sub_nonneg.mpr (dotProduct_mulVec_fisherMatrix_bind_le hQ hQ_prob hτ hbind v)

/-- Diagonal entry comparison $i_{\mathfrak{F};ii}(\theta) \le i_{\mathfrak{E};ii}(\theta)$ for
Fisher information matrices under Markov-kernel reproducibility. -/
theorem fisherMatrix_diag_bind_le {ι E S : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace E] [MeasurableSpace S] {τ : (ι → ℝ) → Measure E} {Q : E → Measure S}
    (hQ : Measurable Q) (hQ_prob : ∀ y, IsProbabilityMeasure (Q y)) {θ : ι → ℝ}
    {S_E : (ι → ℝ) →L[ℝ] Lp ℝ 2 (τ θ)} (hτ : HasLinearScoreOpAt τ θ S_E)
    {S_F : (ι → ℝ) →L[ℝ] Lp ℝ 2 ((τ θ).bind Q)}
    (hbind : HasLinearScoreOpAt (fun η ↦ (τ η).bind Q) θ S_F) (i : ι) :
    fisherMatrix S_F i i ≤ fisherMatrix S_E i i := by
  simpa only [fisherMatrix_apply, real_inner_self_eq_norm_sq] using norm_directionalScore_bind_le
    hQ hQ_prob (hasLinearScoreOpAt_iff.mp hτ _) (hasLinearScoreOpAt_iff.mp hbind (Pi.single i 1))

/-! #### Two-parameter product Poisson–chi-squared instantiation -/

local instance instIsProbNoncentralChiSqOne (r : ℝ≥0) :
    IsProbabilityMeasure (noncentralChiSquaredMeasure 1 r) :=
  isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one r

local instance instIsProbChiSqOdd (k : ℕ) :
    IsProbabilityMeasure (chiSquaredMeasure (2 * (k : ℝ) + 1)) :=
  isProbabilityMeasure_chiSquaredMeasure (by positivity)

private lemma cast_lp_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (hμ : μ₁ = μ₂) {u₁ : Lp ℝ 2 μ₁} {u₂ : Lp ℝ 2 μ₂} {f : Ω → ℝ} (hu₁ : (u₁ : Ω → ℝ) =ᵐ[μ₁] f)
    (hu₂ : (u₂ : Ω → ℝ) =ᵐ[μ₂] f) : (hμ ▸ u₁ : Lp ℝ 2 μ₂) = u₂ := by
  cases hμ; exact Lp.ext_iff.mpr (hu₁.trans hu₂.symm)

private lemma hasDirectionalScoreAt_of_hasScoreAt_zero {V Ω : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace Ω] {P : V → Measure Ω} {θ v : V} {u : Lp ℝ 2 (P θ)}
    {u' : Lp ℝ 2 (P (θ + (0 : ℝ) • v))}
    (h : HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u') {f : Ω → ℝ}
    (hu : (u : Ω → ℝ) =ᵐ[P θ] f) (hu' : (u' : Ω → ℝ) =ᵐ[P (θ + (0 : ℝ) • v)] f) :
    HasDirectionalScoreAt P θ v u := by
  have h0 : P θ = P (θ + (0 : ℝ) • v) := by simp
  have heq : (h0 ▸ u : Lp ℝ 2 (P (θ + (0 : ℝ) • v))) = u' := cast_lp_eq_of_ae_eq h0 hu hu'
  rw [hasScoreAt_iff] at h
  refine hasDirectionalScoreAt_iff.mpr ⟨h0.symm ▸ h.1,
    by simpa only [zero_add] using h.2.1, h.2.2.congr fun t ↦ ?_⟩
  rw [← heq, dqmRemainderSq_cast h0 (by simp : P (θ + t • v) = P (θ + (0 + t) • v)) t u]

private lemma cast_hasScoreAt_point {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {a c : ℝ}
    (hac : a = c) {u : Lp ℝ 2 (P a)} (hP : HasScoreAt P a u) :
    ∃ u₀ : Lp ℝ 2 (P c), HasScoreAt P c u₀ ∧ (u₀ : Ω → ℝ) =ᵐ[P c] u := by
  cases hac; exact ⟨u, hP, EventuallyEq.rfl⟩

private lemma hasScoreAt_comp_lin {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {a b : ℝ}
    {u : Lp ℝ 2 (P a)} (hP : HasScoreAt P a u) :
    ∃ u' : Lp ℝ 2 (P (a + (0 : ℝ) * b)), HasScoreAt (fun t : ℝ ↦ P (a + t * b)) 0 u' ∧
      (u' : Ω → ℝ) =ᵐ[P (a + (0 : ℝ) * b)] fun x ↦ b * u x := by
  obtain ⟨u₀, hP₀, hu₀⟩ := cast_hasScoreAt_point (c := a + (0 : ℝ) * b) (by simp) hP
  have hφ : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  refine ⟨b • u₀, hP₀.comp_hasDerivAt (φ := fun t ↦ a + t * b) (η := 0) hφ, ?_⟩
  filter_upwards [Lp.coeFn_smul b u₀, hu₀] with x hx₁ hx₂; rw [hx₁, Pi.smul_apply, smul_eq_mul, hx₂]

private def prodScoreOp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure (Ω₁ × Ω₂)} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (hmp₁ : MeasurePreserving Prod.fst μ μ₁) (hmp₂ : MeasurePreserving Prod.snd μ μ₂)
    (u₁ : Lp ℝ 2 μ₁) (u₂ : Lp ℝ 2 μ₂) : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (Lp.compMeasurePreserving Prod.fst hmp₁ u₁) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (Lp.compMeasurePreserving Prod.snd hmp₂ u₂)

private lemma hasLinearScoreOpAt_of_eq_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : (Fin 2 → ℝ) → Measure (Ω₁ × Ω₂)} {P₁ : ℝ → Measure Ω₁}
    {P₂ : ℝ → Measure Ω₂} (hP : P = fun η ↦ (P₁ (η 0)).prod (P₂ (η 1))) {θ : Fin 2 → ℝ}
    {u₁ : Lp ℝ 2 (P₁ (θ 0))} {u₂ : Lp ℝ 2 (P₂ (θ 1))}
    (h₁ : HasScoreAt P₁ (θ 0) u₁) (h₂ : HasScoreAt P₂ (θ 1) u₂)
    (hmp₁ : MeasurePreserving Prod.fst (P θ) (P₁ (θ 0)))
    (hmp₂ : MeasurePreserving Prod.snd (P θ) (P₂ (θ 1))) :
    HasLinearScoreOpAt P θ (prodScoreOp hmp₁ hmp₂ u₁ u₂) := by
  subst hP; refine hasLinearScoreOpAt_iff.mpr fun v ↦ ?_
  obtain ⟨u₁', h₁', hu₁'⟩ := hasScoreAt_comp_lin (b := v 0) h₁
  obtain ⟨u₂', h₂', hu₂'⟩ := hasScoreAt_comp_lin (b := v 1) h₂
  have _ := h₁'.isProbabilityMeasure; have _ := h₂'.isProbabilityMeasure
  let u₁_p := Lp.compMeasurePreserving Prod.fst hmp₁ u₁
  let u₂_p := Lp.compMeasurePreserving Prod.snd hmp₂ u₂
  have hLv : ((prodScoreOp hmp₁ hmp₂ u₁ u₂ v : Lp ℝ 2 ((P₁ (θ 0)).prod (P₂ (θ 1)))) :
      Ω₁ × Ω₂ → ℝ) =ᵐ[(P₁ (θ 0)).prod (P₂ (θ 1))] fun z ↦ v 0 * u₁ z.1 + v 1 * u₂ z.2 := by
    simp only [prodScoreOp, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    filter_upwards [Lp.coeFn_add (v 0 • u₁_p) (v 1 • u₂_p), Lp.coeFn_smul (v 0) u₁_p,
      Lp.coeFn_smul (v 1) u₂_p, Lp.coeFn_compMeasurePreserving u₁ hmp₁,
      Lp.coeFn_compMeasurePreserving u₂ hmp₂] with z hadd hs₀ hs₁ hc₀ hc₁
    rw [hadd, Pi.add_apply, hs₀, hs₁, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hc₀, hc₁, Function.comp_apply, Function.comp_apply]
  have hw' : (((h₁'.memLp_prod_add h₂').toLp (fun z : Ω₁ × Ω₂ ↦ u₁' z.1 + u₂' z.2) :
        Lp ℝ 2 ((P₁ ((θ + (0 : ℝ) • v) 0)).prod (P₂ ((θ + (0 : ℝ) • v) 1)))) : Ω₁ × Ω₂ → ℝ) =ᵐ[
      (P₁ ((θ + (0 : ℝ) • v) 0)).prod (P₂ ((θ + (0 : ℝ) • v) 1))]
      fun z ↦ v 0 * u₁ z.1 + v 1 * u₂ z.2 := by
    have hfst := (measurePreserving_fst (μ := P₁ (θ 0 + 0 * v 0))
      (ν := P₂ (θ 1 + 0 * v 1))).quasiMeasurePreserving.ae_eq_comp hu₁'
    have hsnd := (measurePreserving_snd (μ := P₁ (θ 0 + 0 * v 0))
      (ν := P₂ (θ 1 + 0 * v 1))).quasiMeasurePreserving.ae_eq_comp hu₂'
    filter_upwards [MemLp.coeFn_toLp (h₁'.memLp_prod_add h₂'), hfst, hsnd] with z hz hz₁ hz₂
    exact hz.trans (congrArg₂ (· + ·) hz₁ hz₂)
  exact hasDirectionalScoreAt_of_hasScoreAt_zero (h₁'.prod h₂') hLv hw'

private lemma fisherMatrix_of_eq_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure (Ω₁ × Ω₂)} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} (hμ : μ = μ₁.prod μ₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {u₁ : Lp ℝ 2 μ₁} {u₂ : Lp ℝ 2 μ₂}
    (hu₁ : ∫ x, u₁ x ∂μ₁ = 0) (hmp₁ : MeasurePreserving Prod.fst μ μ₁)
    (hmp₂ : MeasurePreserving Prod.snd μ μ₂) :
    fisherMatrix (prodScoreOp hmp₁ hmp₂ u₁ u₂) = Matrix.diagonal ![‖u₁‖ ^ 2, ‖u₂‖ ^ 2] := by
  subst hμ
  have horth : ⟪Lp.compMeasurePreserving Prod.fst hmp₁ u₁,
      Lp.compMeasurePreserving Prod.snd hmp₂ u₂⟫_ℝ = 0 := by
    have hae : (fun z : Ω₁ × Ω₂ ↦ ⟪(Lp.compMeasurePreserving Prod.fst hmp₁ u₁) z,
        (Lp.compMeasurePreserving Prod.snd hmp₂ u₂) z⟫_ℝ) =ᵐ[μ₁.prod μ₂]
        fun z ↦ u₁ z.1 * u₂ z.2 := by
      filter_upwards [Lp.coeFn_compMeasurePreserving u₁ hmp₁,
        Lp.coeFn_compMeasurePreserving u₂ hmp₂] with z hz₁ hz₂
      simp only [RCLike.inner_apply, conj_trivial]; rw [hz₁, hz₂]; exact mul_comm _ _
    rw [L2.inner_def, integral_congr_ae hae, integral_prod_mul, hu₁, zero_mul]
  ext i j; rw [fisherMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [prodScoreOp, Lp.norm_compMeasurePreserving, real_inner_comm, horth]

/-- Two-parameter product Poisson measure $\mathrm{Po}(\eta_0) \otimes \mathrm{Po}(\eta_1)$. -/
@[expose] def poissonProdMeasure (η : Fin 2 → ℝ) : Measure (ℕ × ℕ) :=
  (poissonMeasure (toNNReal (η 0))).prod (poissonMeasure (toNNReal (η 1)))

/-- Product chi-squared transition $(k_0, k_1) \mapsto \chi^2_{2k_0+1} \otimes \chi^2_{2k_1+1}$. -/
@[expose] def chiSquaredProdTransition (k : ℕ × ℕ) : Measure (ℝ × ℝ) :=
  (chiSquaredMeasure (2 * (k.1 : ℝ) + 1)).prod (chiSquaredMeasure (2 * (k.2 : ℝ) + 1))

/-- Product mixture identity for $\chi^2_1(2\eta_0) \otimes \chi^2_1(2\eta_1)$ via
`poissonProdMeasure` and `chiSquaredProdTransition`. -/
theorem noncentralChiSqProd_eq_bind_poissonProd (η : Fin 2 → ℝ) :
    (noncentralChiSquaredMeasure 1 (toNNReal (2 * η 0))).prod
      (noncentralChiSquaredMeasure 1 (toNNReal (2 * η 1))) =
      (poissonProdMeasure η).bind chiSquaredProdTransition := by
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.bind_apply (hA.prod hB) Measurable.of_discrete.aemeasurable]
  dsimp only [chiSquaredProdTransition]; simp_rw [Measure.prod_prod]
  rw [poissonProdMeasure, lintegral_prod_mul
      (f := fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1) A)
      (g := fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1) B)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    noncentralChiSquaredMeasure_one_eq_bind_poisson (η 0),
    noncentralChiSquaredMeasure_one_eq_bind_poisson (η 1),
    Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hB Measurable.of_discrete.aemeasurable]

/-- Continuous linear score operator of `poissonProdMeasure` for $\theta_0, \theta_1 > 0$. -/
def poissonProdScoreOp {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (poissonProdMeasure θ) :=
  prodScoreOp measurePreserving_fst measurePreserving_snd (poissonScore hθ₀) (poissonScore hθ₁)

/-- `poissonProdMeasure` admits continuous linear score operator `poissonProdScoreOp hθ₀ hθ₁`. -/
theorem hasLinearScoreOpAt_poissonProdMeasure {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    HasLinearScoreOpAt poissonProdMeasure θ (poissonProdScoreOp hθ₀ hθ₁) :=
  hasLinearScoreOpAt_of_eq_prod rfl (hasScoreAt_poissonMeasure hθ₀) (hasScoreAt_poissonMeasure hθ₁)
    measurePreserving_fst measurePreserving_snd

/-- Fisher matrix $\mathrm{diag}(1/\theta_0, 1/\theta_1)$ of `poissonProdMeasure`. -/
theorem fisherMatrix_poissonProdScoreOp {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    fisherMatrix (poissonProdScoreOp hθ₀ hθ₁) = Matrix.diagonal ![1 / θ 0, 1 / θ 1] := by
  have hnorm : ∀ {t : ℝ} (ht : 0 < t), ‖poissonScore ht‖ ^ 2 = 1 / t := fun {t} ht ↦ by
    rw [← (hasScoreAt_poissonMeasure ht).toReal_fisherInfo, fisherInfo_poissonMeasure ht,
      poissonFisherInfo_eq ht, ENNReal.toReal_ofReal (by positivity)]
  exact (fisherMatrix_of_eq_prod rfl (hasScoreAt_poissonMeasure hθ₀).integral_eq_zero
    measurePreserving_fst measurePreserving_snd).trans (by rw [hnorm hθ₀, hnorm hθ₁])

/-- Positive definiteness of the product Poisson Fisher matrix for $\theta_0, \theta_1 > 0$. -/
theorem posDef_fisherMatrix_poissonProdScoreOp {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    (fisherMatrix (poissonProdScoreOp hθ₀ hθ₁)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_fisherMatrix _, fun x hx ↦ ?_⟩
  rw [fisherMatrix_poissonProdScoreOp hθ₀ hθ₁, star_trivial]
  simp only [dotProduct, Matrix.mulVec, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, one_div,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show x 0 * ((θ 0)⁻¹ * x 0) + x 1 * ((θ 1)⁻¹ * x 1) = x 0 ^ 2 / θ 0 + x 1 ^ 2 / θ 1 by ring]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h])
  rcases hne with h0 | h1 <;> positivity

private lemma mp_fst_chiSqBind (θ : Fin 2 → ℝ) : MeasurePreserving Prod.fst
    ((poissonProdMeasure θ).bind chiSquaredProdTransition)
    (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ 0))) := by
  simpa only [← noncentralChiSqProd_eq_bind_poissonProd θ] using measurePreserving_fst

private lemma mp_snd_chiSqBind (θ : Fin 2 → ℝ) : MeasurePreserving Prod.snd
    ((poissonProdMeasure θ).bind chiSquaredProdTransition)
    (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ 1))) := by
  simpa only [← noncentralChiSqProd_eq_bind_poissonProd θ] using measurePreserving_snd

/-- Continuous linear score operator on `Lp ℝ 2 ((poissonProdMeasure θ).bind
chiSquaredProdTransition)` for $\theta_0, \theta_1 > 0$. -/
def noncentralChiSqProdBindScoreOp {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 ((poissonProdMeasure θ).bind chiSquaredProdTransition) :=
  prodScoreOp (mp_fst_chiSqBind θ) (mp_snd_chiSqBind θ)
    (noncentralChiSqScore hθ₀) (noncentralChiSqScore hθ₁)

/-- Continuous linear score regularity of the product mixture family at $\theta_0, \theta_1 > 0$. -/
theorem hasLinearScoreOpAt_poissonProd_bind_chiSquared {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0)
    (hθ₁ : 0 < θ 1) : HasLinearScoreOpAt
      (fun η ↦ (poissonProdMeasure η).bind chiSquaredProdTransition) θ
      (noncentralChiSqProdBindScoreOp hθ₀ hθ₁) :=
  hasLinearScoreOpAt_of_eq_prod (funext fun η ↦ (noncentralChiSqProd_eq_bind_poissonProd η).symm)
    (hasScoreAt_noncentralChiSquaredMeasure_one hθ₀)
    (hasScoreAt_noncentralChiSquaredMeasure_one hθ₁) (mp_fst_chiSqBind θ) (mp_snd_chiSqBind θ)

/-- Fisher matrix $\mathrm{diag}(i_{\mathfrak{F}}(\theta_0), i_{\mathfrak{F}}(\theta_1))$ of the
product mixture experiment. -/
theorem fisherMatrix_noncentralChiSqProdBindScoreOp {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0)
    (hθ₁ : 0 < θ 1) : fisherMatrix (noncentralChiSqProdBindScoreOp hθ₀ hθ₁) =
      Matrix.diagonal ![noncentralChiSqFisherInfo (θ 0), noncentralChiSqFisherInfo (θ 1)] := by
  have hnorm : ∀ {t : ℝ} (ht : 0 < t),
      ‖noncentralChiSqScore ht‖ ^ 2 = noncentralChiSqFisherInfo t := fun {t} ht ↦ by
    have hnn : 0 ≤ noncentralChiSqFisherInfo t := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (sq_nonneg _) (noncentralChiSquaredPDFReal_nonneg _ _ _)
    rw [← (hasScoreAt_noncentralChiSquaredMeasure_one ht).toReal_fisherInfo,
      fisherInfo_noncentralChiSquaredMeasure_one ht, ENNReal.toReal_ofReal hnn]
  exact (fisherMatrix_of_eq_prod (noncentralChiSqProd_eq_bind_poissonProd θ).symm
    (hasScoreAt_noncentralChiSquaredMeasure_one hθ₀).integral_eq_zero (mp_fst_chiSqBind θ)
    (mp_snd_chiSqBind θ)).trans (by rw [hnorm hθ₀, hnorm hθ₁])

/-- Concrete multivariate instantiation of `posSemidef_fisherMatrix_sub_of_bind` on the
two-parameter product Poisson-to-$\chi^2_1(2\theta_i)$ mixture experiment. -/
theorem posSemidef_fisherMatrix_poissonProd_sub_bind {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0)
    (hθ₁ : 0 < θ 1) : (fisherMatrix (poissonProdScoreOp hθ₀ hθ₁) -
      fisherMatrix (noncentralChiSqProdBindScoreOp hθ₀ hθ₁)).PosSemidef :=
  posSemidef_fisherMatrix_sub_of_bind Measurable.of_discrete
    (fun _ ↦ inferInstanceAs (IsProbabilityMeasure ((chiSquaredMeasure _).prod _)))
    (hasLinearScoreOpAt_poissonProdMeasure hθ₀ hθ₁)
    (hasLinearScoreOpAt_poissonProd_bind_chiSquared hθ₀ hθ₁)

/-- Closed-form diagonal Fisher matrix comparison on $\mathbb{R}^{2 \times 2}$ for
$\theta_0, \theta_1 > 0$. -/
theorem posSemidef_diagonal_poisson_sub_noncentralChiSq {θ : Fin 2 → ℝ} (hθ₀ : 0 < θ 0)
    (hθ₁ : 0 < θ 1) : (Matrix.diagonal ![1 / θ 0, 1 / θ 1] -
      Matrix.diagonal
        ![noncentralChiSqFisherInfo (θ 0), noncentralChiSqFisherInfo (θ 1)]).PosSemidef := by
  have hpsd := posSemidef_fisherMatrix_poissonProd_sub_bind hθ₀ hθ₁
  rwa [fisherMatrix_poissonProdScoreOp hθ₀ hθ₁,
    fisherMatrix_noncentralChiSqProdBindScoreOp hθ₀ hθ₁] at hpsd

end FisherDataProcessing

/-! ### Enlarged chi-squared experiment and Rao–Blackwellization -/

section EnlargedChiSquared

/-- The enlarged joint probability measure $R_\theta$ on $\mathbb{N} \times \mathbb{R}$ for the
Poisson–chi-squared mixture $\chi^2_1(2\theta) = \sum_{k=0}^\infty \mathrm{Po}(\theta)(\{k\})\,
\chi^2_{2k+1}$. -/
@[expose] def enlargedChiSqMeasure (θ : ℝ) : Measure (ℕ × ℝ) :=
  enlargedMixtureMeasure (poissonMeasure (toNNReal θ))
    (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) Measurable.of_discrete

/-- Definitional unfolding of `enlargedChiSqMeasure`. -/
lemma enlargedChiSqMeasure_def (θ : ℝ) : enlargedChiSqMeasure θ =
    enlargedMixtureMeasure (poissonMeasure (toNNReal θ))
      (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) Measurable.of_discrete := rfl

/-- Parametric enlarged chi-squared experiment kernel $\theta \mapsto R_\theta$. -/
@[expose] def enlargedChiSqKernel : Kernel ℝ (ℕ × ℝ) :=
  enlargedMixtureKernel
    ⟨fun θ ↦ poissonMeasure (toNNReal θ), measurable_poissonMeasure.comp measurable_real_toNNReal⟩
    (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) Measurable.of_discrete

/-- Definitional unfolding of `enlargedChiSqKernel`. -/
lemma enlargedChiSqKernel_def : enlargedChiSqKernel = enlargedMixtureKernel
    ⟨fun θ ↦ poissonMeasure (toNNReal θ), measurable_poissonMeasure.comp measurable_real_toNNReal⟩
    (fun k : ℕ ↦ chiSquaredMeasure (2 * (k : ℝ) + 1)) Measurable.of_discrete := rfl

/-- `enlargedChiSqMeasure θ` is a probability measure for every $\theta \in \mathbb{R}$. -/
instance instIsProbabilityMeasureEnlargedChiSqMeasure (θ : ℝ) :
    IsProbabilityMeasure (enlargedChiSqMeasure θ) := by
  rw [enlargedChiSqMeasure_def]; exact isProbabilityMeasure_enlargedMixtureMeasure _
    Measurable.of_discrete fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)

/-- Evaluation of `enlargedChiSqKernel` at $\theta$ equals `enlargedChiSqMeasure θ`. -/
theorem enlargedChiSqKernel_apply (θ : ℝ) : enlargedChiSqKernel θ = enlargedChiSqMeasure θ := by
  let τKer : Kernel ℝ ℕ :=
    ⟨fun θ ↦ poissonMeasure (toNNReal θ), measurable_poissonMeasure.comp measurable_real_toNNReal⟩
  have : IsMarkovKernel τKer :=
    ⟨fun t ↦ show IsProbabilityMeasure (poissonMeasure (toNNReal t)) from inferInstance⟩
  rw [enlargedChiSqKernel_def]; exact enlargedMixtureKernel_apply τKer Measurable.of_discrete
    (fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)) θ

/-- Product-cylinder formula for `enlargedChiSqMeasure θ`:
$R_\theta(\{k\} \times A) = \mathrm{Po}(\theta)(\{k\}) \cdot \chi^2_{2k+1}(A)$. -/
theorem enlargedChiSqMeasure_singleton_prod (θ : ℝ) (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    enlargedChiSqMeasure θ ({k} ×ˢ A) =
      poissonMeasure (toNNReal θ) {k} * chiSquaredMeasure (2 * (k : ℝ) + 1) A := by
  rw [enlargedChiSqMeasure_def, enlargedMixtureMeasure_prod_apply _ Measurable.of_discrete
    (fun j ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)) (measurableSet_singleton k)
    hA, Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- First marginal of `enlargedChiSqMeasure θ` is $\mathrm{Po}(\theta)$. -/
theorem enlargedChiSqMeasure_map_fst (θ : ℝ) :
    (enlargedChiSqMeasure θ).map Prod.fst = poissonMeasure (toNNReal θ) := by
  rw [enlargedChiSqMeasure_def]; exact enlargedMixtureMeasure_map_fst _ Measurable.of_discrete
    fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)

/-- Second marginal of `enlargedChiSqMeasure θ` is $\chi^2_1(2\theta)$. -/
theorem enlargedChiSqMeasure_map_snd (θ : ℝ) :
    (enlargedChiSqMeasure θ).map Prod.snd = noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)) := by
  rw [enlargedChiSqMeasure_def, enlargedMixtureMeasure_map_snd _ Measurable.of_discrete
    (fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)),
    ← noncentralChiSquaredMeasure_one_eq_bind_poisson]

/-- Sufficiency of the first projection `Prod.fst` for the enlarged chi-squared experiment
`enlargedChiSqKernel`, in the sense of Blackwell Markov garbling. -/
theorem isBlackwellSufficient_fst_enlargedChiSqKernel :
    IsBlackwellSufficient (enlargedChiSqKernel.map Prod.fst) enlargedChiSqKernel := by
  let τKer : Kernel ℝ ℕ :=
    ⟨fun θ ↦ poissonMeasure (toNNReal θ), measurable_poissonMeasure.comp measurable_real_toNNReal⟩
  have : IsMarkovKernel τKer :=
    ⟨fun t ↦ show IsProbabilityMeasure (poissonMeasure (toNNReal t)) from inferInstance⟩
  rw [enlargedChiSqKernel_def]; exact isBlackwellSufficient_fst_enlargedMixtureKernel τKer
    Measurable.of_discrete fun k ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)

/-- Blackwell equivalence between `enlargedChiSqKernel` and its first projection `Prod.fst`. -/
theorem isBlackwellEquivalent_fst_enlargedChiSqKernel :
    IsBlackwellEquivalent enlargedChiSqKernel (enlargedChiSqKernel.map Prod.fst) :=
  (isBlackwellEquivalent_map_iff _ measurable_fst).mpr
    isBlackwellSufficient_fst_enlargedChiSqKernel

/-- Conditional expectation of the moment estimator $(X - 1)/2$ under $\chi^2_{2k+1}$ equals $k$:
$\int (x - 1)/2\,\chi^2_{2k+1}(\mathrm{d}x) = k$. -/
theorem integral_momentEstimator_chiSquared (k : ℕ) :
    ∫ x, (x - 1) / 2 ∂chiSquaredMeasure (2 * (k : ℝ) + 1) = (k : ℝ) := by
  let μ := chiSquaredMeasure (2 * (k : ℝ) + 1)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [rpow_one] using (integrable_rpow_chiSquaredMeasure_iff (k := 2 * (k : ℝ) + 1)
      (by positivity) 1).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [show (fun x : ℝ ↦ (x - 1) / 2) = fun x : ℝ ↦ (1 / 2 : ℝ) * x - (1 / 2 : ℝ) by ext x; ring,
    integral_sub (hint_id.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_id_chiSquaredMeasure (by positivity)]; ring

/-- Rao–Blackwell conditional expectation identity on `enlargedChiSqMeasure θ`:
conditioning the moment estimator $(X - 1)/2$ on the latent sufficient statistic $T = \mathrm{fst}$
yields $T$ almost surely under $R_\theta$. -/
theorem condExp_momentEstimator_enlargedChiSqMeasure (θ : ℝ) :
    condExp (MeasurableSpace.comap Prod.fst inferInstance) (enlargedChiSqMeasure θ)
        (fun p : ℕ × ℝ ↦ (p.2 - 1) / 2) =ᵐ[enlargedChiSqMeasure θ] fun p : ℕ × ℝ ↦ (p.1 : ℝ) := by
  have _ : IsProbabilityMeasure (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hint_snd : Integrable (fun p : ℕ × ℝ ↦ (p.2 - 1) / 2) (enlargedChiSqMeasure θ) := by
    have hint_id : Integrable (fun x : ℝ ↦ (x - 1) / 2)
        (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))) := by
      have h1 := integrable_id_noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))
      rw [show (fun x : ℝ ↦ (x - 1) / 2) = fun x ↦ (1 / 2 : ℝ) * x - 1 / 2 by ext x; ring]
      exact (h1.const_mul _).sub (integrable_const _)
    rw [← enlargedChiSqMeasure_map_snd θ] at hint_id
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp hint_id
  have hint_fst : Integrable (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) (enlargedChiSqMeasure θ) := by
    have hnat : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure (toNNReal θ)) := by
      simpa only [rpow_one] using integrable_natCast_rpow_poissonMeasure (toNNReal θ) zero_le_one
    rw [← enlargedChiSqMeasure_map_fst θ] at hnat
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hnat
  have hmeas_fst : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℕ × ℝ → ℕ) inferInstance]
      (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) (enlargedChiSqMeasure θ) :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (X := (Prod.fst : ℕ × ℝ → ℕ)) measurable_fst hint_snd hint_fst hmeas_fst fun k ↦ ?_).symm
  have hpre : (Prod.fst : ℕ × ℝ → ℕ) ⁻¹' {k} = ({k} : Set ℕ) ×ˢ (univ : Set ℝ) := by
    ext ⟨a, b⟩; simp
  let κ : Kernel ℕ ℝ := ⟨fun j : ℕ ↦ chiSquaredMeasure (2 * (j : ℝ) + 1), Measurable.of_discrete⟩
  have : IsMarkovKernel κ := ⟨fun j ↦ isProbabilityMeasure_chiSquaredMeasure (by positivity)⟩
  have hR_eq : enlargedChiSqMeasure θ = poissonMeasure (toNNReal θ) ⊗ₘ κ := by
    rw [enlargedChiSqMeasure_def, enlargedMixtureMeasure_def]
  have _ : IsProbabilityMeasure (chiSquaredMeasure (2 * (k : ℝ) + 1)) :=
    isProbabilityMeasure_chiSquaredMeasure (by positivity)
  rw [hpre, hR_eq,
    Measure.setIntegral_compProd (measurableSet_singleton k) MeasurableSet.univ
      (hR_eq ▸ hint_fst.integrableOn),
    Measure.setIntegral_compProd (measurableSet_singleton k) MeasurableSet.univ
      (hR_eq ▸ hint_snd.integrableOn),
    integral_singleton, integral_singleton, setIntegral_univ, setIntegral_univ]
  simp only [κ, Kernel.coe_mk, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_momentEstimator_chiSquared]

/-- Unbiasedness of the moment estimator $\hat{\theta} = (X - 1)/2$ on the enlarged experiment
$R_\theta$ for $\theta > 0$. -/
theorem enlargedChiSq_momentEstimator_unbiased {θ : ℝ} (hθ : 0 < θ) :
    ∫ p : ℕ × ℝ, (p.2 - 1) / 2 ∂(enlargedChiSqMeasure θ) = θ := by
  rw [← integral_map (f := fun x : ℝ ↦ (x - 1) / 2) measurable_snd.aemeasurable (by fun_prop),
    enlargedChiSqMeasure_map_snd, toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ)]
  exact momentEstimator_chiSq_unbiased hθ

/-- Unbiasedness of the Rao–Blackwellized estimator $\tilde{\theta} = T$ on the enlarged
experiment $R_\theta$ for $\theta > 0$. -/
theorem enlargedChiSq_rbEstimator_unbiased {θ : ℝ} (hθ : 0 < θ) :
    ∫ p : ℕ × ℝ, (p.1 : ℝ) ∂(enlargedChiSqMeasure θ) = θ := by
  rw [← integral_map (f := fun k : ℕ ↦ (k : ℝ)) measurable_fst.aemeasurable (by fun_prop),
    enlargedChiSqMeasure_map_fst, integral_natCast_poissonMeasure, coe_toNNReal θ hθ.le]

/-- Mean squared error of the Rao–Blackwellized estimator $\tilde{\theta} = T$ on $R_\theta$
equals $\theta$ for $\theta > 0$. -/
theorem mse_enlargedChiSq_rbEstimator {θ : ℝ} (hθ : 0 < θ) :
    ∫ p : ℕ × ℝ, ((p.1 : ℝ) - θ) ^ 2 ∂(enlargedChiSqMeasure θ) = θ := by
  rw [← integral_map (f := fun k : ℕ ↦ ((k : ℝ) - θ) ^ 2) measurable_fst.aemeasurable
      (by fun_prop), enlargedChiSqMeasure_map_fst, toNNReal_of_nonneg hθ.le]
  set r : ℝ≥0 := NNReal.mk θ hθ.le
  have hmean : ∫ k : ℕ, (k : ℝ) ∂(poissonMeasure r) = θ := integral_natCast_poissonMeasure r
  have hint_eq : ∫ k : ℕ, ((k : ℝ) - θ) ^ 2 ∂(poissonMeasure r) =
      ∫ k : ℕ, ((k : ℝ) - ∫ j : ℕ, (j : ℝ) ∂(poissonMeasure r)) ^ 2 ∂(poissonMeasure r) := by
    simp only [hmean]
  rw [hint_eq, ← variance_eq_integral Measurable.of_discrete.aemeasurable]
  exact (variance_poisson_lt_momentEstimator_chiSq hθ).1

/-- Mean squared error of the moment estimator $\hat{\theta} = (X - 1)/2$ on $R_\theta$ equals
$1/2 + 2\theta$ for $\theta > 0$. -/
theorem mse_enlargedChiSq_momentEstimator {θ : ℝ} (hθ : 0 < θ) :
    ∫ p : ℕ × ℝ, ((p.2 - 1) / 2 - θ) ^ 2 ∂(enlargedChiSqMeasure θ) = 1 / 2 + 2 * θ := by
  rw [← integral_map (f := fun x : ℝ ↦ ((x - 1) / 2 - θ) ^ 2) measurable_snd.aemeasurable
      (by fun_prop), enlargedChiSqMeasure_map_snd, toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ)]
  have hunb := momentEstimator_chiSq_unbiased hθ
  set r : ℝ≥0 := NNReal.mk (2 * θ) (by positivity)
  have hint_eq : ∫ x, ((x - 1) / 2 - θ) ^ 2 ∂(noncentralChiSquaredMeasure 1 r) =
      ∫ x, ((x - 1) / 2 - ∫ y, (y - 1) / 2 ∂(noncentralChiSquaredMeasure 1 r)) ^ 2
        ∂(noncentralChiSquaredMeasure 1 r) := by simp only [hunb]
  rw [hint_eq, ← variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ ↦ (x - 1) / 2) _)]
  exact variance_momentEstimator_chiSq hθ

/-- Strict MSE reduction on the enlarged chi-squared experiment $R_\theta$ for every $\theta > 0$:
$\mathrm{MSE}_\theta(\tilde{\theta}) < \mathrm{MSE}_\theta(\hat{\theta})$. -/
theorem mse_enlargedChiSq_rbEstimator_lt {θ : ℝ} (hθ : 0 < θ) :
    ∫ p : ℕ × ℝ, ((p.1 : ℝ) - θ) ^ 2 ∂(enlargedChiSqMeasure θ) <
      ∫ p : ℕ × ℝ, ((p.2 - 1) / 2 - θ) ^ 2 ∂(enlargedChiSqMeasure θ) := by
  rw [mse_enlargedChiSq_rbEstimator hθ, mse_enlargedChiSq_momentEstimator hθ]; linarith

end EnlargedChiSquared

end Papers.arxiv_2206_11094
