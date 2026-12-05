module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer,
   "Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO
   Systems", arXiv:2211.09395 (v1), https://arxiv.org/abs/2211.09395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09395.SystemModel
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Measure-Theoretic SIMO Channel, Density, Average SNR, and KL Divergence Bridge

Formalizes the measure-theoretic foundations of Section II (`section:system_model`, lines
120–155) of Son T. Duong, Ha H. Nguyen, and Ebrahim Bedeer, *Multi-level Design for
Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO Systems*
(`arXiv:2211.09395v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_09395.covMatrix_posDef`,
  `Papers.arxiv_2211_09395.one_kronecker_covMatrix_posDef`,
  `Papers.arxiv_2211_09395.inv_one_kronecker`,
  `Papers.arxiv_2211_09395.det_one_kronecker`: covariance positive definiteness and Kronecker
  matrix identities.
- `Papers.arxiv_2211_09395.simoNoiseMeasure`,
  `Papers.arxiv_2211_09395.simoNoiseMeasure_eq_map_sqrt`,
  `Papers.arxiv_2211_09395.simoChannelMap`,
  `Papers.arxiv_2211_09395.simoCondMeasure`,
  `Papers.arxiv_2211_09395.map_simoChannelMap_eq`: genuine SIMO Rayleigh block-fading channel
  `Y = h sᵀ + N` and conditional Gaussian law `CN(0, I_M ⊗ Σ(s))`.
- `Papers.arxiv_2211_09395.simoCondMeasure_eq_withDensity_condPdf`,
  `Papers.arxiv_2211_09395.lintegral_condPdf_eq_one`,
  `Papers.arxiv_2211_09395.integral_condPdf_eq_one`: Radon–Nikodym density identification with
  `condPdf` (`eqn:density_func`) and normalization.
- `Papers.arxiv_2211_09395.integral_noise_frobeniusSq`,
  `Papers.arxiv_2211_09395.integral_signal_frobeniusSq`,
  `Papers.arxiv_2211_09395.averageSNR_eq_power_ratio`: second-moment derivation of
  `averageSNR K σSq = 1 / (K σ²)`.
- `Papers.arxiv_2211_09395.klDiv_simoCondMeasure_ne_top`,
  `Papers.arxiv_2211_09395.toReal_klDiv_simoCondMeasure`: exact bridge from
  `InformationTheory.klDiv` between conditional channel laws to `gaussianKLPerAntenna`
  (`eq:KL_def`).

## Source correspondence

- `main-Final.tex` (`section:system_model`, lines 120–155):
  - `simoChannelMap`, `simoNoiseMeasure`, `simoCondMeasure`, `map_simoChannelMap_eq`: eq. (1) and
    lines 122–126.
  - `integral_noise_frobeniusSq`, `integral_signal_frobeniusSq`, `averageSNR_eq_power_ratio`:
    lines 126–127 (`\mathbb{E}(\Vert \mathbf{s} \Vert^2) = 1`, `\text{SNR} = 1/(K\sigma^2)`).
  - `simoCondMeasure_eq_withDensity_condPdf`, `integral_condPdf_eq_one`: `eqn:density_func`
    (lines 129–134).
  - `klDiv_simoCondMeasure_ne_top`, `toReal_klDiv_simoCondMeasure`: `eq:KL_def` (lines 141–148).
-/

namespace Papers.arxiv_2211_09395

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix
  RealInnerProductSpace

public section

/-! ### 1. Covariance positivity and matrix Kronecker helpers -/

theorem covMatrix_isHermitian {K : ℕ} (σSq : ℝ) (s : Fin K → ℂ) :
    (covMatrix σSq s).IsHermitian := by
  rw [covMatrix_def]
  refine (Matrix.posSemidef_vecMulVec_star_self s).isHermitian.add ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem covMatrix_posSemidef {K : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) (s : Fin K → ℂ) :
    (covMatrix σSq s).PosSemidef := by
  rw [covMatrix_def]
  have h1 : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
      σSq • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [h1]
  exact (Matrix.posSemidef_vecMulVec_star_self s).add (Matrix.PosSemidef.one.smul hσ)

theorem covMatrix_posDef {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    (covMatrix σSq s).PosDef := by
  rw [covMatrix_def]
  have h1 : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
      σSq • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [h1]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_vecMulVec_star_self s)
    (Matrix.PosDef.one.smul hσ)

theorem one_kronecker_covMatrix_posDef (M : ℕ) {K : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s).PosDef :=
  Matrix.PosDef.one_kronecker (covMatrix_posDef hσ s)

theorem inv_one_kronecker (M K : ℕ) (Sigma : Matrix (Fin K) (Fin K) ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma)⁻¹ =
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma⁻¹ := by
  simp [Matrix.inv_kronecker]

theorem det_one_kronecker (M K : ℕ) (Sigma : Matrix (Fin K) (Fin K) ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma).det = Sigma.det ^ M := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

/-! ### 2. Genuine SIMO channel model `Y = h sᵀ + N` -/

/-- Additive circularly symmetric complex Gaussian noise measure `CN(0, σ² I_K)` on
`Matrix (Fin M) (Fin K) ℂ` (`section:system_model`, line 126). -/
noncomputable def simoNoiseMeasure (M K : ℕ) (σSq : ℝ) : Measure (Matrix (Fin M) (Fin K) ℂ) :=
  ProbabilityTheory.complexGaussianMatrix M K 0 ((σSq : ℂ) • 1)

theorem simoNoiseMeasure_def (M K : ℕ) (σSq : ℝ) :
    simoNoiseMeasure M K σSq =
      ProbabilityTheory.complexGaussianMatrix M K 0 ((σSq : ℂ) • 1) := by
  simp only [simoNoiseMeasure]

instance instIsProbabilityMeasureSimoNoiseMeasure (M K : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (simoNoiseMeasure M K σSq) := by
  rw [simoNoiseMeasure_def]
  infer_instance

/-- Scaling standard complex Gaussian matrix noise by `√σ²` yields `simoNoiseMeasure M K σSq`. -/
theorem simoNoiseMeasure_eq_map_sqrt (M K : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (ProbabilityTheory.stdComplexGaussianMatrix M K).map
        (fun N ↦ (Real.sqrt σSq : ℂ) • N) =
      simoNoiseMeasure M K σSq := by
  let R : Matrix (Fin K) (Fin K) ℂ := (Real.sqrt σSq : ℂ) • 1
  have hmul := ProbabilityTheory.map_mul_right_complexGaussianMatrix M K K 0
    Matrix.PosDef.one.posSemidef R
  have hfun : (fun N : Matrix (Fin M) (Fin K) ℂ ↦ N * R) =
      fun N ↦ (Real.sqrt σSq : ℂ) • N := by
    funext N
    simp [R, Matrix.mul_smul, Matrix.mul_one]
  have hcov : Rᴴ * 1 * R = (σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    simp only [R, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_one, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hσ]
  rw [simoNoiseMeasure_def, ProbabilityTheory.stdComplexGaussianMatrix_def, ← hfun, hmul,
    Matrix.zero_mul, hcov]

/-- SIMO block-fading channel map `(h, N) ↦ h sᵀ + N` (`section:system_model`, eq. (1)). -/
def simoChannelMap {M K : ℕ} (s : Fin K → ℂ)
    (p : (Fin M → ℂ) × Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of (fun m k ↦ p.1 m * s k) + p.2

theorem simoChannelMap_def {M K : ℕ} (s : Fin K → ℂ)
    (p : (Fin M → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    simoChannelMap s p = Matrix.of (fun m k ↦ p.1 m * s k) + p.2 := by
  simp only [simoChannelMap]

@[simp]
theorem simoChannelMap_apply {M K : ℕ} (s : Fin K → ℂ)
    (p : (Fin M → ℂ) × Matrix (Fin M) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    simoChannelMap s p m k = p.1 m * s k + p.2 m k := by
  simp [simoChannelMap_def]

/-- Conditional distribution of the received matrix `Y` given transmit block `s` under
`h ~ CN(0, I_M)` and independent noise `N ~ CN(0, σ² I_K)`. -/
noncomputable def simoCondMeasure (M K : ℕ) (σSq : ℝ) (s : Fin K → ℂ) :
    Measure (Matrix (Fin M) (Fin K) ℂ) :=
  ProbabilityTheory.complexGaussianMatrix M K 0 (covMatrix σSq s)

theorem simoCondMeasure_def (M K : ℕ) (σSq : ℝ) (s : Fin K → ℂ) :
    simoCondMeasure M K σSq s =
      ProbabilityTheory.complexGaussianMatrix M K 0 (covMatrix σSq s) := by
  simp only [simoCondMeasure]

instance instIsProbabilityMeasureSimoCondMeasure (M K : ℕ) (σSq : ℝ) (s : Fin K → ℂ) :
    IsProbabilityMeasure (simoCondMeasure M K σSq s) := by
  rw [simoCondMeasure_def]
  infer_instance

private noncomputable def vecConjMeasurableEquiv (M K : ℕ) :
    Matrix (Fin M) (Fin K) ℂ ≃ᵐ (Fin M × Fin K → ℂ) where
  toFun X := (Xᴴ).vec
  invFun v := Matrix.of fun r c ↦ star (v (r, c))
  left_inv X := by ext r c; simp
  right_inv v := by ext ⟨r, c⟩; simp
  measurable_toFun := Measurable.of_eval fun ⟨_, _⟩ ↦
    continuous_star.measurable.comp Matrix.measurable_apply
  measurable_invFun := Measurable.of_eval_matrix _ fun r c ↦
    continuous_star.measurable.comp (measurable_pi_apply (r, c))

private noncomputable def matrixRealMeasurableEquiv (M K : ℕ) :
    Matrix (Fin M) (Fin K) ℂ ≃ᵐ EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) :=
  (vecConjMeasurableEquiv M K).trans
    (complexToRealEuclidean (Fin M × Fin K)).toHomeomorph.toMeasurableEquiv

private lemma map_matrixRealMeasurableEquiv_complexGaussianMatrix (M K : ℕ)
    {Sigma : Matrix (Fin K) (Fin K) ℂ} (hSigma : Sigma.PosSemidef) :
    (complexGaussianMatrix M K 0 Sigma).map (matrixRealMeasurableEquiv M K) =
      multivariateGaussian 0
        (complexGaussianRealCovariance ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma)) := by
  have hcomp : (matrixRealMeasurableEquiv M K :
        Matrix (Fin M) (Fin K) ℂ → EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K))) =
      (complexToRealEuclidean (Fin M × Fin K)) ∘ (vecConjMeasurableEquiv M K) := rfl
  rw [hcomp, ← Measure.map_map (complexToRealEuclidean (Fin M × Fin K)).continuous.measurable
      (vecConjMeasurableEquiv M K).measurable]
  have hvec : (complexGaussianMatrix M K 0 Sigma).map (vecConjMeasurableEquiv M K) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ)
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Sigma) := by
    simpa [vecConjMeasurableEquiv] using
      map_vec_conjTranspose_complexGaussianMatrix M K 0 hSigma
  rw [hvec, map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]

private lemma map_injective_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) : Function.Injective (Measure.map e) := by
  intro μ ν h
  rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
  have hid : (e.symm ∘ e) = id := funext e.left_inv
  rw [← hid, ← Measure.map_map e.symm.measurable e.measurable,
    ← Measure.map_map e.symm.measurable e.measurable, h]

private lemma map_star_properComplexGaussianMeasure_one (M : ℕ) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map (fun z : Fin M → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  let d : Fin M ⊕ Fin M → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  let D : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ := Matrix.diagonal d
  have hDmap (z : Fin M → ℂ) :
      complexToRealEuclidean (Fin M) (star z) =
        D.toEuclideanLin (complexToRealEuclidean (Fin M) z) := by
    ext k
    rcases k with i | i <;> simp [D, d, Matrix.mulVec_diagonal]
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) := by
    ext a b
    rw [show D.transpose = Matrix.diagonal d from Matrix.diagonal_transpose d,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;>
      by_cases hij : i = j <;> simp [d, hij]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (complexToRealEuclidean (Fin M) 0)
    ((posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosDef.one.posSemidef) D 0
  rw [add_zero, map_zero, hDcov] at hmap
  apply map_injective_of_equiv
    (complexToRealEuclidean (Fin M)).toHomeomorph.toMeasurableEquiv
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
  have hmeas_star : Measurable (fun z : Fin M → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map (by fun_prop) hmeas_star]
  have hcomp : (complexToRealEuclidean (Fin M) ∘ fun z : Fin M → ℂ ↦ star z) =
      D.toEuclideanLin ∘ complexToRealEuclidean (Fin M) := funext hDmap
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure (0 : Fin M → ℂ) 1]
  simpa only [map_zero, Matrix.mulVec_zero, add_zero] using hmap

private lemma map_signal_vec_conjTranspose (M K : ℕ) (s : Fin K → ℂ) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        (fun h : Fin M → ℂ ↦ ((Matrix.of fun m k ↦ h m * s k)ᴴ).vec) =
      properComplexGaussianMeasure (0 : Fin M × Fin K → ℂ)
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.vecMulVec (star s) s) := by
  let S : Matrix (Fin M × Fin K) (Fin M) ℂ :=
    Matrix.of fun p m ↦ if p.1 = m then star (s p.2) else 0
  have hvec (h : Fin M → ℂ) :
      ((Matrix.of fun m k ↦ h m * s k)ᴴ).vec = S *ᵥ star h + 0 := by
    ext ⟨m, k⟩
    simp [S, Matrix.mulVec, dotProduct, mul_comm]
  have hcov : S * (1 : Matrix (Fin M) (Fin M) ℂ) * Sᴴ =
      (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.vecMulVec (star s) s := by
    ext ⟨m₁, k₁⟩ ⟨m₂, k₂⟩
    simp only [S, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Matrix.kronecker_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    by_cases hm : m₁ = m₂
    · subst hm
      simp [ite_mul]
    · simp only [hm, ↓reduceIte, zero_mul]
      exact Finset.sum_eq_zero fun m _ ↦ by
        by_cases h1 : m₁ = m
        · subst h1; simp [Ne.symm hm]
        · simp only [h1, ↓reduceIte, zero_mul]
  have hmeas_aff : Measurable (fun z : Fin M → ℂ ↦ S *ᵥ z + 0) :=
    Measurable.of_eval fun p ↦ (Finset.measurable_sum Finset.univ fun m _ ↦
      measurable_const.mul (measurable_pi_apply m)).add measurable_const
  have hmeas_star : Measurable (fun h : Fin M → ℂ ↦ star h) :=
    Measurable.of_eval fun m ↦ continuous_star.measurable.comp (measurable_pi_apply m)
  have hcomp : (fun h : Fin M → ℂ ↦ ((Matrix.of fun m k ↦ h m * s k)ᴴ).vec) =
      (fun z ↦ S *ᵥ z + 0) ∘ (fun h ↦ star h) := funext hvec
  rw [hcomp, ← Measure.map_map hmeas_aff hmeas_star,
    map_star_properComplexGaussianMeasure_one M,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosDef.one.posSemidef S 0,
    Matrix.mulVec_zero, add_zero, hcov]

private lemma complexGaussianRealCovariance_add {M K : ℕ}
    (A B : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ) :
    complexGaussianRealCovariance (A + B) =
      complexGaussianRealCovariance A + complexGaussianRealCovariance B := by
  simp only [complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] (Prod.snd : α × β → β) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have hfst : (μ.prod ν).map Prod.fst = μ := Measure.fst_prod
  have hsnd : (μ.prod ν).map Prod.snd = ν := Measure.snd_prod
  rw [hfst, hsnd]
  exact Measure.map_id

private lemma measurable_simoChannelMap {M K : ℕ} (s : Fin K → ℂ) :
    Measurable (simoChannelMap (M := M) s) :=
  Measurable.of_eval_matrix _ fun m k ↦ by
    simp only [simoChannelMap_apply]
    exact (((measurable_pi_apply m).comp measurable_fst).mul_const _).add
      (Matrix.measurable_apply.comp measurable_snd)

/-- Pushing the product of `h ~ CN(0, I_M)` and independent noise `N ~ CN(0, σ² I_K)` through
`(h, N) ↦ h sᵀ + N` gives `simoCondMeasure M K σSq s = CN(0, I_M ⊗ (s* sᵀ + σ² I_K))`. -/
theorem map_simoChannelMap_eq (M K : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) (s : Fin K → ℂ) :
    ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).prod
        (simoNoiseMeasure M K σSq)).map (simoChannelMap s) =
      simoCondMeasure M K σSq s := by
  let Φ := matrixRealMeasurableEquiv M K
  let μ := (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).prod
    (simoNoiseMeasure M K σSq)
  let U : (Fin M → ℂ) × Matrix (Fin M) (Fin K) ℂ →
      EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) :=
    fun p ↦ Φ (Matrix.of fun m k ↦ p.1 m * s k)
  let V : (Fin M → ℂ) × Matrix (Fin M) (Fin K) ℂ →
      EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) :=
    fun p ↦ Φ p.2
  have hΦ_add (A B : Matrix (Fin M) (Fin K) ℂ) : Φ (A + B) = Φ A + Φ B := by
    simp only [Φ, matrixRealMeasurableEquiv, MeasurableEquiv.trans_apply,
      Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
    change complexToRealEuclidean (Fin M × Fin K) (((A + B)ᴴ).vec) =
      complexToRealEuclidean (Fin M × Fin K) (Aᴴ).vec +
        complexToRealEuclidean (Fin M × Fin K) (Bᴴ).vec
    rw [Matrix.conjTranspose_add, Matrix.vec_add, map_add]
  have hcomp_add : (Φ ∘ simoChannelMap s) = fun p ↦ U p + V p := by
    funext p
    exact hΦ_add (Matrix.of fun m k ↦ p.1 m * s k) p.2
  let C₁ : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ :=
    (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ Matrix.vecMulVec (star s) s
  let C₂ : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ :=
    (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))
  have hC₁ : C₁.PosSemidef :=
    posSemidef_one_kronecker M (Matrix.posSemidef_vecMulVec_star_self s)
  have hC₂_base : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef := by
    have h1 : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
        σSq • (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [h1]
    exact Matrix.PosSemidef.one.smul hσ
  have hC₂ : C₂.PosSemidef := posSemidef_one_kronecker M hC₂_base
  have hU_meas : Measurable U :=
    Φ.measurable.comp (Measurable.of_eval_matrix _ fun m _ ↦
      ((measurable_pi_apply m).comp measurable_fst).mul_const _)
  have hV_meas : Measurable V := Φ.measurable.comp measurable_snd
  have hμ_fst : μ.map Prod.fst =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := Measure.fst_prod
  have hμ_snd : μ.map Prod.snd = simoNoiseMeasure M K σSq := Measure.snd_prod
  have hU_law : μ.map U = multivariateGaussian 0 (complexGaussianRealCovariance C₁) := by
    have hU_eq : U = (fun h : Fin M → ℂ ↦ Φ (Matrix.of fun m k ↦ h m * s k)) ∘ Prod.fst := rfl
    have h1 : Measurable (fun h : Fin M → ℂ ↦ ((Matrix.of fun m k ↦ h m * s k)ᴴ).vec) :=
      (vecConjMeasurableEquiv M K).measurable.comp (Measurable.of_eval_matrix _ fun m _ ↦
        (measurable_pi_apply m).mul_const _)
    rw [hU_eq, ← Measure.map_map (by fun_prop) measurable_fst, hμ_fst]
    change ((properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
      ((complexToRealEuclidean (Fin M × Fin K)) ∘
        fun h : Fin M → ℂ ↦ ((Matrix.of fun m k ↦ h m * s k)ᴴ).vec)) = _
    rw [← Measure.map_map (complexToRealEuclidean (Fin M × Fin K)).continuous.measurable h1,
      map_signal_vec_conjTranspose M K s,
      map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
  have hV_law : μ.map V = multivariateGaussian 0 (complexGaussianRealCovariance C₂) := by
    have hV_eq : V = (fun N : Matrix (Fin M) (Fin K) ℂ ↦ Φ N) ∘ Prod.snd := rfl
    rw [hV_eq, ← Measure.map_map Φ.measurable measurable_snd, hμ_snd, simoNoiseMeasure_def]
    exact map_matrixRealMeasurableEquiv_complexGaussianMatrix M K hC₂_base
  have hU_gauss : HasGaussianLaw U μ :=
    ⟨hU_meas.aemeasurable, by rw [hU_law]; infer_instance⟩
  have hV_gauss : HasGaussianLaw V μ :=
    ⟨hV_meas.aemeasurable, by rw [hV_law]; infer_instance⟩
  have hUV_indep : U ⟂ᵢ[μ] V := by
    have hfst := indepFun_fst_snd_prod
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1)
      (simoNoiseMeasure M K σSq)
    have hU' : Measurable (fun h : Fin M → ℂ ↦ Φ (Matrix.of fun m k ↦ h m * s k)) :=
      Φ.measurable.comp (Measurable.of_eval_matrix _ fun m _ ↦
        (measurable_pi_apply m).mul_const _)
    exact hfst.comp hU' Φ.measurable
  have hUV_gauss : HasGaussianLaw (fun p ↦ U p + V p) μ :=
    iIndepFun.hasGaussianLaw_fun_add hU_gauss hV_gauss hUV_indep
  have hLHS_gauss : IsGaussian ((μ.map (simoChannelMap s)).map Φ) := by
    rw [Measure.map_map Φ.measurable (measurable_simoChannelMap s), hcomp_add]
    exact hUV_gauss.isGaussian_map
  have hRHS_law : (simoCondMeasure M K σSq s).map Φ =
      multivariateGaussian 0 (complexGaussianRealCovariance (1 ⊗ₖ covMatrix σSq s)) := by
    rw [simoCondMeasure_def]
    exact map_matrixRealMeasurableEquiv_complexGaussianMatrix M K (covMatrix_posSemidef hσ s)
  have hRHS_gauss : IsGaussian ((simoCondMeasure M K σSq s).map Φ) := by
    rw [hRHS_law]; infer_instance
  apply map_injective_of_equiv Φ
  refine IsGaussian.ext ?_ ?_
  · rw [Measure.map_map Φ.measurable (measurable_simoChannelMap s), hcomp_add,
      integral_map hUV_gauss.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_add hU_gauss.integrable hV_gauss.integrable]
    have hintU : ∫ p, U p ∂μ = 0 := by
      have h1 : ∫ p, U p ∂μ = ∫ x, id x ∂(μ.map U) :=
        (integral_map hU_meas.aemeasurable aestronglyMeasurable_id).symm
      rw [h1, hU_law]; simp only [id_eq, integral_id_multivariateGaussian]
    have hintV : ∫ p, V p ∂μ = 0 := by
      have h1 : ∫ p, V p ∂μ = ∫ x, id x ∂(μ.map V) :=
        (integral_map hV_meas.aemeasurable aestronglyMeasurable_id).symm
      rw [h1, hV_law]; simp only [id_eq, integral_id_multivariateGaussian]
    rw [hintU, hintV, add_zero, hRHS_law, integral_id_multivariateGaussian]
  · ext x y
    have hUV_memLp : MemLp id 2 (μ.map (fun p ↦ U p + V p)) := by
      have _ := hUV_gauss.isGaussian_map; exact IsGaussian.memLp_two_id
    have hU_memLp : MemLp id 2 (μ.map U) := by
      have _ := hU_gauss.isGaussian_map; exact IsGaussian.memLp_two_id
    have hV_memLp : MemLp id 2 (μ.map V) := by
      have _ := hV_gauss.isGaussian_map; exact IsGaussian.memLp_two_id
    have hinner_x : (innerSL ℝ x :
        EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ) = fun u ↦ ⟪x, u⟫ := rfl
    have hinner_y : (innerSL ℝ y :
        EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ) = fun u ↦ ⟪y, u⟫ := rfl
    rw [Measure.map_map Φ.measurable (measurable_simoChannelMap s), hcomp_add,
      covarianceBilin_apply_eq_cov hUV_memLp, ← hinner_x, ← hinner_y,
      covariance_map (innerSL ℝ x).continuous.aestronglyMeasurable
        (innerSL ℝ y).continuous.aestronglyMeasurable hUV_gauss.aemeasurable]
    have hx_memU : MemLp (fun p ↦ ⟪x, U p⟫) 2 μ :=
      (innerSL ℝ x).comp_memLp' hU_gauss.memLp_two
    have hx_memV : MemLp (fun p ↦ ⟪x, V p⟫) 2 μ :=
      (innerSL ℝ x).comp_memLp' hV_gauss.memLp_two
    have hy_memU : MemLp (fun p ↦ ⟪y, U p⟫) 2 μ :=
      (innerSL ℝ y).comp_memLp' hU_gauss.memLp_two
    have hy_memV : MemLp (fun p ↦ ⟪y, V p⟫) 2 μ :=
      (innerSL ℝ y).comp_memLp' hV_gauss.memLp_two
    have hx_eq : ((innerSL ℝ x :
          EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ) ∘ fun p ↦ U p + V p) =
        (fun p ↦ ⟪x, U p⟫) + (fun p ↦ ⟪x, V p⟫) := by
      funext p; simp [inner_add_right]
    have hy_eq : ((innerSL ℝ y :
          EuclideanSpace ℝ ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℝ) ∘ fun p ↦ U p + V p) =
        (fun p ↦ ⟪y, U p⟫) + (fun p ↦ ⟪y, V p⟫) := by
      funext p; simp [inner_add_right]
    have hUV_xy : (fun p ↦ ⟪x, U p⟫) ⟂ᵢ[μ] (fun p ↦ ⟪y, V p⟫) :=
      hUV_indep.comp (innerSL ℝ x).continuous.measurable (innerSL ℝ y).continuous.measurable
    have hVU_xy : (fun p ↦ ⟪y, U p⟫) ⟂ᵢ[μ] (fun p ↦ ⟪x, V p⟫) :=
      hUV_indep.comp (innerSL ℝ y).continuous.measurable (innerSL ℝ x).continuous.measurable
    rw [hx_eq, hy_eq, covariance_add_left hx_memU hx_memV (hy_memU.add hy_memV),
      covariance_add_right hx_memU hy_memU hy_memV,
      covariance_add_right hx_memV hy_memU hy_memV,
      hUV_xy.covariance_eq_zero hx_memU hy_memV,
      (hVU_xy.symm).covariance_eq_zero hx_memV hy_memU, add_zero, zero_add]
    have hcovU : cov[fun p ↦ ⟪x, U p⟫, fun p ↦ ⟪y, U p⟫; μ] =
        covarianceBilin (μ.map U) x y := by
      change cov[(innerSL ℝ x) ∘ U, (innerSL ℝ y) ∘ U; μ] = covarianceBilin (μ.map U) x y
      rw [← covariance_map (innerSL ℝ x).continuous.aestronglyMeasurable
          (innerSL ℝ y).continuous.aestronglyMeasurable hU_meas.aemeasurable,
        hinner_x, hinner_y, ← covarianceBilin_apply_eq_cov hU_memLp]
    have hcovV : cov[fun p ↦ ⟪x, V p⟫, fun p ↦ ⟪y, V p⟫; μ] =
        covarianceBilin (μ.map V) x y := by
      change cov[(innerSL ℝ x) ∘ V, (innerSL ℝ y) ∘ V; μ] = covarianceBilin (μ.map V) x y
      rw [← covariance_map (innerSL ℝ x).continuous.aestronglyMeasurable
          (innerSL ℝ y).continuous.aestronglyMeasurable hV_meas.aemeasurable,
        hinner_x, hinner_y, ← covarianceBilin_apply_eq_cov hV_memLp]
    rw [hcovU, hcovV, hU_law, hV_law, hRHS_law,
      covarianceBilin_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).2 hC₁),
      covarianceBilin_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).2 hC₂),
      covarianceBilin_multivariateGaussian
        ((posSemidef_complexGaussianRealCovariance_iff _).2
          (posSemidef_one_kronecker M (covMatrix_posSemidef hσ s)))]
    have hC_sum : (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s = C₁ + C₂ := by
      rw [covMatrix_def, Matrix.kronecker_add]
    rw [hC_sum, complexGaussianRealCovariance_add, Matrix.add_mulVec, dotProduct_add]

/-! ### 3. Conditional PDF and normalization -/

private lemma measurePreserving_conj_complex :
    MeasurePreserving (fun z : ℂ ↦ star z) (volume : Measure ℂ) volume := by
  have heq : (fun z : ℂ ↦ star z) =
      Complex.measurableEquivRealProd.symm ∘ (Prod.map id (Neg.neg : ℝ → ℝ)) ∘
        Complex.measurableEquivRealProd := by
    funext z
    apply Complex.ext_iff.mpr
    simp [Complex.measurableEquivRealProd_apply]
  rw [heq]
  have hswap : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Neg.neg : ℝ → ℝ))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  rw [← Measure.volume_eq_prod] at hswap
  exact Complex.volume_preserving_equiv_real_prod.symm.comp
    (hswap.comp Complex.volume_preserving_equiv_real_prod)

private lemma measurePreserving_vecConjMeasurableEquiv (M K : ℕ) :
    MeasurePreserving (vecConjMeasurableEquiv M K) volume volume := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin M) (Fin K) ℂ).symm
    (Matrix.ofMeasurableEquiv (Fin M) (Fin K) ℂ)
  have hstar_row : MeasurePreserving (fun v : Fin K → ℂ ↦ fun c ↦ star (v c)) volume volume :=
    volume_preserving_pi fun _ : Fin K ↦ measurePreserving_conj_complex
  have h2 : MeasurePreserving (fun q : Fin M → Fin K → ℂ ↦ fun r c ↦ star (q r c))
      volume volume :=
    volume_preserving_pi fun _ : Fin M ↦ hstar_row
  have h3 := (measurePreserving_piCurry
    (fun _ : Fin M ↦ fun _ : Fin K ↦ (volume : Measure ℂ))).symm
      (MeasurableEquiv.piCurry _)
  let e : Fin M × Fin K ≃ (Σ _ : Fin M, Fin K) :=
    (Equiv.sigmaEquivProd (Fin M) (Fin K)).symm
  have h4 := (measurePreserving_piCongrLeft
    (fun _ : (Σ _ : Fin M, Fin K) ↦ (volume : Measure ℂ)) e).symm
      (MeasurableEquiv.piCongrLeft _ e)
  simp only [volume_pi] at h1 h3 h4
  refine (h4.comp (h3.comp (h2.comp h1))).congr (vecConjMeasurableEquiv M K).measurable
    (ae_of_all _ fun X ↦ ?_)
  ext ⟨r, c⟩
  rfl

private lemma properComplexGaussianPDFReal_one_kronecker_covMatrix (M : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) (Y : Matrix (Fin M) (Fin K) ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal 0
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s) (Yᴴ).vec =
      condPdf M K σSq s Y := by
  let covMat := covMatrix σSq s
  let C := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMat
  have hC : C.PosDef := one_kronecker_covMatrix_posDef M hσ s
  rw [properComplexGaussianPDFReal_of_posDef 0 (Yᴴ).vec hC, condPdf_def, sub_zero]
  have hquad : star (Yᴴ).vec ⬝ᵥ C⁻¹ *ᵥ (Yᴴ).vec = (Yᴴ * Y * covMat⁻¹).trace := by
    have hinv : C⁻¹ = (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMat⁻¹ := inv_one_kronecker M K covMat
    rw [hinv, Matrix.star_dotProduct_one_kronecker_mulVec]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Matrix.vec, Pi.star_apply, star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ m : Fin M, ∑ k : Fin K, ∑ k' : Fin K, Y m k * (covMat⁻¹ k k' * star (Y m k'))
        = ∑ k : Fin K, ∑ m : Fin M, ∑ k' : Fin K, Y m k * (covMat⁻¹ k k' * star (Y m k')) :=
          Finset.sum_comm
      _ = ∑ k : Fin K, ∑ k' : Fin K, ∑ m : Fin M, Y m k * (covMat⁻¹ k k' * star (Y m k')) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin K, ∑ k' : Fin K, ∑ m : Fin M, star (Y m k') * Y m k * covMat⁻¹ k k' := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
            Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [mul_assoc, mul_comm]
      _ = ∑ k' : Fin K, ∑ k : Fin K, ∑ m : Fin M, star (Y m k') * Y m k * covMat⁻¹ k k' :=
          Finset.sum_comm
  have hdet_re : C.det.re = (covMat.det.re) ^ M := by
    change ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMat).det.re = (covMat.det.re) ^ M
    rw [det_one_kronecker, det_covMatrix hK hσ s, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_re]
  have hcard : Fintype.card (Fin M × Fin K) = K * M := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [hquad, hdet_re, hcard]

/-- Conditional distribution `simoCondMeasure M K σSq s` has Lebesgue density `condPdf M K σSq s`
(`eqn:density_func`). -/
theorem simoCondMeasure_eq_withDensity_condPdf {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) :
    simoCondMeasure M K σSq s =
      MeasureTheory.volume.withDensity (fun Y ↦ ENNReal.ofReal (condPdf M K σSq s Y)) := by
  let e := vecConjMeasurableEquiv M K
  let C := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s
  have hC : C.PosDef := one_kronecker_covMatrix_posDef M hσ s
  have he := measurePreserving_vecConjMeasurableEquiv M K
  have hmap_cond : (simoCondMeasure M K σSq s).map e =
      TauCeti.Probability.properComplexGaussianMeasure 0 C := by
    rw [simoCondMeasure_def]
    simpa [e, vecConjMeasurableEquiv] using
      map_vec_conjTranspose_complexGaussianMatrix M K 0 (covMatrix_posSemidef hσ.le s)
  calc simoCondMeasure M K σSq s
      = ((simoCondMeasure M K σSq s).map e).map e.symm := by
        rw [Measure.map_map e.symm.measurable e.measurable]
        simp
    _ = (TauCeti.Probability.properComplexGaussianMeasure 0 C).map e.symm := by rw [hmap_cond]
    _ = (volume.withDensity (properComplexGaussianPDF 0 C)).map e.symm := by
        rw [properComplexGaussianMeasure_eq_withDensity 0 hC]
    _ = (volume.map e.symm).withDensity (fun Y ↦ properComplexGaussianPDF 0 C (e Y)) := by
        exact MeasurableEquiv.map_withDensity e.symm volume (properComplexGaussianPDF 0 C)
    _ = volume.withDensity (fun Y ↦ ENNReal.ofReal (condPdf M K σSq s Y)) := by
        rw [(he.symm e).map_eq]
        refine withDensity_congr_ae (ae_of_all _ fun Y ↦ ?_)
        simp only [properComplexGaussianPDF_eq_ofReal, e, vecConjMeasurableEquiv,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact congrArg ENNReal.ofReal
          (properComplexGaussianPDFReal_one_kronecker_covMatrix M hK hσ s Y)

/-- The extended-nonnegative conditional density integrates to `1` over `Matrix (Fin M) (Fin K) ℂ`.
-/
theorem lintegral_condPdf_eq_one {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) :
    ∫⁻ Y : Matrix (Fin M) (Fin K) ℂ, ENNReal.ofReal (condPdf M K σSq s Y) = 1 := by
  have h : simoCondMeasure M K σSq s Set.univ = 1 := measure_univ
  rwa [simoCondMeasure_eq_withDensity_condPdf hK hσ s, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- Measurability of `condPdf M K σSq s` in the received matrix `Y`. -/
theorem measurable_condPdf {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq) (s : Fin K → ℂ) :
    Measurable (condPdf M K σSq s) := by
  have heq : condPdf M K σSq s =
      (TauCeti.Probability.properComplexGaussianPDFReal 0
        ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s)) ∘ (vecConjMeasurableEquiv M K) :=
    funext fun Y ↦ (properComplexGaussianPDFReal_one_kronecker_covMatrix M hK hσ s Y).symm
  rw [heq]
  exact (measurable_properComplexGaussianPDFReal _ _).comp
    (vecConjMeasurableEquiv M K).measurable

/-- The real conditional density `condPdf M K σSq s` integrates to `1` over
`Matrix (Fin M) (Fin K) ℂ` (`eqn:density_func`). -/
theorem integral_condPdf_eq_one {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin K → ℂ) :
    ∫ Y : Matrix (Fin M) (Fin K) ℂ, condPdf M K σSq s Y = 1 := by
  have heq : (fun Y : Matrix (Fin M) (Fin K) ℂ ↦
      (ENNReal.ofReal (condPdf M K σSq s Y)).toReal) = condPdf M K σSq s :=
    funext fun Y ↦ ENNReal.toReal_ofReal (condPdf_pos hK hσ s Y).le
  rw [← heq, integral_toReal (measurable_condPdf hK hσ s).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_condPdf_eq_one hK hσ s, ENNReal.toReal_one]

/-! ### 4. Average SNR derivation (`line 127`) -/

section AverageSNR

open scoped Matrix.Norms.L2Operator

private noncomputable def traceReCLM (K : ℕ) : Matrix (Fin K) (Fin K) ℂ →L[ℝ] ℝ where
  toFun A := A.trace.re
  map_add' A B := by simp [Matrix.trace_add]
  map_smul' r A := by simp [Complex.real_smul, Matrix.trace_smul]
  cont := by
    have hentry (a : Fin K) : Continuous (fun A : Matrix (Fin K) (Fin K) ℂ ↦ A a a) :=
      (continuous_apply a).comp (continuous_apply a)
    have hsum : Continuous (fun A : Matrix (Fin K) (Fin K) ℂ ↦ ∑ i : Fin K, A i i) := by
      induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hentry a).add ih
    exact Complex.continuous_re.comp hsum

/-- Expected squared Frobenius norm of the SIMO additive noise matrix `N ~ CN(0, σ² I_K)` equals
`M * K * σ²`. -/
theorem integral_noise_frobeniusSq (M K : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∫ N : Matrix (Fin M) (Fin K) ℂ, (Nᴴ * N).trace.re ∂(simoNoiseMeasure M K σSq) =
      (M : ℝ) * (K : ℝ) * σSq := by
  have hcov : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosSemidef := by
    have h1 : ((σSq : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
        σSq • (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [h1]
    exact Matrix.PosSemidef.one.smul hσ
  rw [simoNoiseMeasure_def]
  have hint := ProbabilityTheory.integrable_conjTranspose_mul_complexGaussianMatrix M K 0
    ((σSq : ℂ) • 1)
  have hcomm := (traceReCLM K).integral_comp_comm hint
  change ∫ N : Matrix (Fin M) (Fin K) ℂ, traceReCLM K (Nᴴ * N)
      ∂(ProbabilityTheory.complexGaussianMatrix M K 0 ((σSq : ℂ) • 1)) = _
  rw [hcomm, ProbabilityTheory.integral_conjTranspose_mul_complexGaussianMatrix_zero M K hcov]
  simp only [traceReCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end AverageSNR

/-- Expected squared Frobenius norm of the faded signal matrix `h sᵀ` with `h ~ CN(0, I_M)`
equals `M * ‖s‖²`. -/
theorem integral_signal_frobeniusSq (M : ℕ) {K : ℕ} (s : Fin K → ℂ) :
    ∫ h : Fin M → ℂ,
        ((Matrix.of fun m k ↦ h m * s k)ᴴ * (Matrix.of fun m k ↦ h m * s k)).trace.re
          ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) =
      (M : ℝ) * sqNorm s := by
  have hpt : ∀ h : Fin M → ℂ,
      ((Matrix.of fun m k ↦ h m * s k)ᴴ * (Matrix.of fun m k ↦ h m * s k)).trace.re =
        (∑ m : Fin M, ‖h m‖ ^ 2) * sqNorm s := fun h ↦ by
    have htr : ((Matrix.of fun m k ↦ h m * s k)ᴴ * (Matrix.of fun m k ↦ h m * s k)).trace =
        ((∑ m : Fin M, ‖h m‖ ^ 2) * sqNorm s : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, sqNorm_def, Complex.normSq_eq_norm_sq]
      push_cast
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hh : star (h m) * h m = ((‖h m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hs : star (s k) * s k = ((‖s k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc star (h m * s k) * (h m * s k)
          = (star (h m) * h m) * (star (s k) * s k) := by rw [star_mul']; ring
        _ = ((‖h m‖ ^ 2 : ℝ) : ℂ) * ((‖s k‖ ^ 2 : ℝ) : ℂ) := by rw [hh, hs]
        _ = ((‖h m‖ : ℂ) ^ 2) * ((‖s k‖ : ℂ) ^ 2) := by push_cast; rfl
    rw [htr, Complex.ofReal_re]
  simp_rw [hpt]
  have hint : ∀ m : Fin M, Integrable (fun h : Fin M → ℂ ↦ ‖h m‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := fun m ↦ by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin M → ℂ) 1 m
  have heval : ∀ m : Fin M, ∫ h : Fin M → ℂ, ‖h m‖ ^ 2
      ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) = 1 := fun m ↦ by
    simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin M → ℂ) Matrix.PosDef.one.posSemidef m
  rw [integral_mul_const, integral_finsetSum Finset.univ fun m _ ↦ hint m]
  simp [heval]

/-- Per-antenna, per-symbol average receive SNR equals `averageSNR K σSq = 1 / (K * σ²)` when
the constellation `Ω` satisfies the unit average energy constraint (`section:system_model`, line
127). -/
theorem averageSNR_eq_power_ratio {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {σSq : ℝ}
    (hσ : 0 < σSq) {Ω : Finset (Fin K → ℂ)} (hΩ : Ω.Nonempty)
    (hpow : (Ω.card : ℝ)⁻¹ * ∑ s ∈ Ω, sqNorm s = 1) :
    (1 / ((M : ℝ) * (K : ℝ) * (Ω.card : ℝ)) *
        ∑ s ∈ Ω,
          ∫ h : Fin M → ℂ,
            ((Matrix.of fun m k ↦ h m * s k)ᴴ *
              (Matrix.of fun m k ↦ h m * s k)).trace.re
                ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1)) /
      (((M : ℝ) * (K : ℝ))⁻¹ *
        ∫ N : Matrix (Fin M) (Fin K) ℂ, (Nᴴ * N).trace.re ∂(simoNoiseMeasure M K σSq)) =
      averageSNR K σSq := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC0 : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_ne_zero
  have hsum_eq : ∑ s ∈ Ω, sqNorm s = (Ω.card : ℝ) := by
    have := congrArg (fun x ↦ (Ω.card : ℝ) * x) hpow
    simpa [← mul_assoc, mul_inv_cancel₀ hC0] using this
  simp_rw [integral_signal_frobeniusSq M, integral_noise_frobeniusSq M K hσ.le,
    ← Finset.mul_sum, hsum_eq, averageSNR_def]
  field_simp [hM0, hK0, hC0, hσ.ne']

/-! ### 5. Exact KL divergence bridge (`eq:KL_def`) -/

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have hle := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  have hid : (e.symm ∘ e) = id := funext e.left_inv
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, hid, Measure.map_id, Measure.map_id] at hle
  exact hle

/-- The Kullback–Leibler divergence between two conditional channel laws `simoCondMeasure` is
finite whenever `1 ≤ K` and `0 < σSq`. -/
theorem klDiv_simoCondMeasure_ne_top {M K : ℕ} (hK : 1 ≤ K) {σSq : ℝ} (hσ : 0 < σSq)
    (s_i s_k : Fin K → ℂ) :
    InformationTheory.klDiv (simoCondMeasure M K σSq s_i) (simoCondMeasure M K σSq s_k) ≠ ⊤ := by
  let Φ := matrixRealMeasurableEquiv M K
  let C₁ := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s_i
  let C₂ := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s_k
  have hC₁ : C₁.PosDef := one_kronecker_covMatrix_posDef M hσ s_i
  have hC₂ : C₂.PosDef := one_kronecker_covMatrix_posDef M hσ s_k
  have hdet₁ : 0 < (covMatrix σSq s_i).det.re := det_covMatrix_re_pos hK hσ s_i
  have hS₁ : (complexGaussianRealCovariance C₁).PosDef := by
    refine ((posSemidef_complexGaussianRealCovariance_iff C₁).2
      hC₁.posSemidef).posDef_iff_det_ne_zero.mpr ?_
    rw [complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify, det_one_kronecker,
      det_covMatrix hK hσ s_i, ← Complex.ofReal_pow, RCLike.normSq_to_complex,
      Complex.normSq_ofReal]
    rw [det_covMatrix hK hσ s_i, Complex.ofReal_re] at hdet₁
    positivity
  have hS₂ : (complexGaussianRealCovariance C₂).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₂).2 hC₂
  have hmap (s : Fin K → ℂ) : (simoCondMeasure M K σSq s).map Φ =
      multivariateGaussian 0
        (complexGaussianRealCovariance ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s)) := by
    rw [simoCondMeasure_def]
    exact map_matrixRealMeasurableEquiv_complexGaussianMatrix M K (covMatrix_posSemidef hσ.le s)
  rw [← klDiv_map_equiv Φ (simoCondMeasure M K σSq s_i) (simoCondMeasure M K σSq s_k),
    hmap s_i, hmap s_k]
  exact InformationTheory.klDiv_multivariateGaussian_ne_top hS₁ hS₂

/-- Exact antenna-averaged Kullback–Leibler divergence identity (`eq:KL_def`, line 145):
`M⁻¹ * D_KL(f(·|s_i) ‖ f(·|s_k)) = gaussianKLPerAntenna σSq s_i s_k`. -/
theorem toReal_klDiv_simoCondMeasure {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {σSq : ℝ}
    (hσ : 0 < σSq) (s_i s_k : Fin K → ℂ) :
    (M : ℝ)⁻¹ *
        (InformationTheory.klDiv (simoCondMeasure M K σSq s_i)
          (simoCondMeasure M K σSq s_k)).toReal =
      gaussianKLPerAntenna σSq s_i s_k := by
  let Φ := matrixRealMeasurableEquiv M K
  let C₁ := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s_i
  let C₂ := (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s_k
  have hC₁ : C₁.PosDef := one_kronecker_covMatrix_posDef M hσ s_i
  have hC₂ : C₂.PosDef := one_kronecker_covMatrix_posDef M hσ s_k
  have hS₁ : (complexGaussianRealCovariance C₁).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₁).2 hC₁
  have hS₂ : (complexGaussianRealCovariance C₂).PosDef :=
    (posDef_complexGaussianRealCovariance_iff C₂).2 hC₂
  have hmap (s : Fin K → ℂ) : (simoCondMeasure M K σSq s).map Φ =
      multivariateGaussian 0
        (complexGaussianRealCovariance ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s)) := by
    rw [simoCondMeasure_def]
    exact map_matrixRealMeasurableEquiv_complexGaussianMatrix M K (covMatrix_posSemidef hσ.le s)
  rw [← klDiv_map_equiv Φ (simoCondMeasure M K σSq s_i) (simoCondMeasure M K σSq s_k),
    hmap s_i, hmap s_k,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂]
  have hdet_real : ∀ s : Fin K → ℂ,
      (complexGaussianRealCovariance
          ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ covMatrix σSq s)).det =
        (2⁻¹ : ℝ) ^ (2 * (M * K)) * ((covMatrix σSq s).det.re ^ M) ^ 2 := fun s ↦ by
    rw [complexGaussianRealCovariance_def, Matrix.det_smul, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, two_mul, Matrix.det_realify, det_one_kronecker,
      det_covMatrix hK hσ s, ← Complex.ofReal_pow, RCLike.normSq_to_complex, Complex.normSq_ofReal,
      ← pow_two, Complex.ofReal_re]
  have hdet_i_pos : 0 < (covMatrix σSq s_i).det.re := det_covMatrix_re_pos hK hσ s_i
  have hdet_k_pos : 0 < (covMatrix σSq s_k).det.re := det_covMatrix_re_pos hK hσ s_k
  have hdet_ratio :
      (complexGaussianRealCovariance C₂).det / (complexGaussianRealCovariance C₁).det =
        ((covMatrix σSq s_k).det.re / (covMatrix σSq s_i).det.re) ^ (2 * M) := by
    rw [hdet_real s_k, hdet_real s_i]
    have h2 : (2⁻¹ : ℝ) ^ (2 * (M * K)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ h2, div_pow, ← pow_mul, ← pow_mul, mul_comm M 2]
  have hlog :
      Real.log ((complexGaussianRealCovariance C₂).det / (complexGaussianRealCovariance C₁).det) =
        -(2 * (M : ℝ)) *
          Real.log ((covMatrix σSq s_i).det.re / (covMatrix σSq s_k).det.re) := by
    rw [hdet_ratio, Real.log_pow,
      Real.log_div hdet_k_pos.ne' hdet_i_pos.ne',
      Real.log_div hdet_i_pos.ne' hdet_k_pos.ne']
    push_cast
    ring
  have hS₂_inv : (complexGaussianRealCovariance C₂)⁻¹ = (2 : ℝ) • C₂⁻¹.realify := by
    apply Matrix.inv_eq_left_inv
    rw [complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.realify_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne')]
    norm_num
  have htrace_realify : ∀ A : Matrix (Fin M × Fin K) (Fin M × Fin K) ℂ,
      A.realify.trace = 2 * A.trace.re := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
      Matrix.realify_apply_inl_inl, Matrix.realify_apply_inr_inr, Complex.re_sum,
      RCLike.re_to_complex]
    ring
  have htr : ((complexGaussianRealCovariance C₂)⁻¹ * complexGaussianRealCovariance C₁).trace =
      2 * (M : ℝ) * ((covMatrix σSq s_k)⁻¹ * covMatrix σSq s_i).trace.re := by
    rw [hS₂_inv, complexGaussianRealCovariance_def, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num
    rw [← Matrix.realify_mul, htrace_realify]
    change 2 * (C₂⁻¹ * C₁).trace.re = _
    have hmul : C₂⁻¹ * C₁ = (1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ
        ((covMatrix σSq s_k)⁻¹ * covMatrix σSq s_i) := by
      simp only [C₁, C₂, inv_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hmul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
    simp [mul_assoc]
  have hcard : (Fintype.card ((Fin M × Fin K) ⊕ (Fin M × Fin K)) : ℝ) =
      2 * (M : ℝ) * (K : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlog, htr, hcard, gaussianKLPerAntenna_def]
  field_simp [hM0]
  ring

end

end Papers.arxiv_2211_09395
