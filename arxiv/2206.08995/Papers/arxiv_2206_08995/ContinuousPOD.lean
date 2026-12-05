module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2206_08995.Defs

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Continuous Space-Only and Space-Time Proper Orthogonal Decomposition

Continuous formulation and variational spectral theory for space-only proper orthogonal
decomposition (POD) and finite-window space-time POD, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08995.contWeightedInner_conj_symm`, `contWeightedNormSq_nonneg`,
  `contPODEnergy_smul`, `conjTranspose_correlationKernel`: sesquilinear and kernel symmetry.
* `Papers.arxiv_2206_08995.integral_norm_sq_contWeightedInner_eq`, `contPODEnergy_eq_rayleigh`,
  `contPODEnergy_eq_of_eigenfunction`: Fubini Rayleigh representation of continuous POD energy.
* `Papers.arxiv_2206_08995.exists_hilbertBasis_real_eigenvalues`, `hasSum_rayleigh_eigenbasis`,
  `rayleighQuotient_eq_tsum_of_norm_eq_one`, `rayleighQuotient_le_of_forall_le`,
  `rayleighQuotient_le_of_orthogonal_subset`: spectral expansion and variational optimality.
* `Papers.arxiv_2206_08995.spaceTimeMeasure`, `contWeightedInner_spaceTimeMeasure_eq_iterated`,
  `correlationIntegralOp_spaceTimeMeasure_apply`: spatiotemporal domain Fubini equivalence.
* `Papers.arxiv_2206_08995.literalUnsquaredPODEnergy`,
  `literalUnsquaredPODEnergy_unbounded_unitInterval`,
  `literalUnsquaredPODEnergy_ne_eigenvalue_unitInterval`: `[0, 1]` counterexample and non-vacuity.

## Source correspondence

Formalizes Section 3.1 (, Eqs. 3.1–3.7) and Section 5.1 (,
Eqs. 5.1–5.7) of Peter Frame and Aaron Towne, "Space-time POD and the Hankel matrix"
(`arXiv:2206.08995v1`).

## Formalization Notes

* Equations 3.1a, 3.3, 5.1a, and 5.3a write `1 / ‖φ‖` rather than `1 / ‖φ‖^2` before
  `𝔼[|⟨q, φ⟩|^2]`; `literalUnsquaredPODEnergy` proves unit-norm agreement alongside linear
  scaling unboundedness on `[0, 1]` (see `README.md#formalization-notes`, Item 1).
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2206_08995

section ContinuousInnerAndKernelAlgebra

variable {𝕜 ι P_space X : Type*} [RCLike 𝕜] [Fintype ι]
  [MeasurableSpace P_space] [MeasurableSpace X]

@[simp] theorem contWeightedInner_zero_left (μ : Measure X) (W : X → Matrix ι ι 𝕜)
    (g : X → ι → 𝕜) : contWeightedInner μ W 0 g = 0 := by simp [contWeightedInner_def]

@[simp] theorem contWeightedInner_zero_right (μ : Measure X) (W : X → Matrix ι ι 𝕜)
    (f : X → ι → 𝕜) : contWeightedInner μ W f 0 = 0 := by simp [contWeightedInner_def]

/-- Linearity of `contWeightedInner` in the first argument under scalar multiplication. -/
theorem contWeightedInner_smul_left (μ : Measure X) (W : X → Matrix ι ι 𝕜) (c : 𝕜)
    (f g : X → ι → 𝕜) : contWeightedInner μ W (c • f) g = c * contWeightedInner μ W f g := by
  simp only [contWeightedInner_def, Pi.smul_apply, weightedInner_smul_left]
  exact integral_const_mul c _

/-- Conjugate-linearity of `contWeightedInner` in the second argument under scalar rescaling. -/
theorem contWeightedInner_smul_right (μ : Measure X) (W : X → Matrix ι ι 𝕜) (c : 𝕜)
    (f g : X → ι → 𝕜) : contWeightedInner μ W f (c • g) = star c * contWeightedInner μ W f g := by
  simp only [contWeightedInner_def, Pi.smul_apply, weightedInner_smul_right]
  exact integral_const_mul (star c) _

/-- Additivity of `contWeightedInner` in the first argument for integrable inner products. -/
theorem contWeightedInner_add_left {μ : Measure X} {W : X → Matrix ι ι 𝕜} {f₁ f₂ g : X → ι → 𝕜}
    (hf₁ : Integrable (fun x ↦ weightedInner (W x) (f₁ x) (g x)) μ)
    (hf₂ : Integrable (fun x ↦ weightedInner (W x) (f₂ x) (g x)) μ) :
    contWeightedInner μ W (f₁ + f₂) g =
      contWeightedInner μ W f₁ g + contWeightedInner μ W f₂ g := by
  simp only [contWeightedInner_def, Pi.add_apply, weightedInner_add_left]
  exact integral_add hf₁ hf₂

/-- Additivity of `contWeightedInner` in the second argument for integrable inner products. -/
theorem contWeightedInner_add_right {μ : Measure X} {W : X → Matrix ι ι 𝕜} {f g₁ g₂ : X → ι → 𝕜}
    (hg₁ : Integrable (fun x ↦ weightedInner (W x) (f x) (g₁ x)) μ)
    (hg₂ : Integrable (fun x ↦ weightedInner (W x) (f x) (g₂ x)) μ) :
    contWeightedInner μ W f (g₁ + g₂) =
      contWeightedInner μ W f g₁ + contWeightedInner μ W f g₂ := by
  simp only [contWeightedInner_def, Pi.add_apply, weightedInner_add_right]
  exact integral_add hg₁ hg₂

/-- Under almost-everywhere Hermitian weights, integrability of `weightedInner` is symmetric. -/
theorem integrable_weightedInner_symm {μ : Measure X} {W : X → Matrix ι ι 𝕜} {f g : X → ι → 𝕜}
    (hW : ∀ᵐ x ∂μ, (W x).IsHermitian)
    (hf : Integrable (fun x ↦ weightedInner (W x) (f x) (g x)) μ) :
    Integrable (fun x ↦ weightedInner (W x) (g x) (f x)) μ := by
  have hstar : Integrable (fun x ↦ star (weightedInner (W x) (f x) (g x))) μ := by
    simpa only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply, RCLike.star_def] using
      (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.integrable_comp hf
  exact hstar.congr (hW.mono fun x hx ↦ weightedInner_conj_symm hx (f x) (g x))

/-- Conjugate symmetry of `contWeightedInner` when `W` is almost everywhere Hermitian. -/
theorem contWeightedInner_conj_symm {μ : Measure X} {W : X → Matrix ι ι 𝕜}
    (hW : ∀ᵐ x ∂μ, (W x).IsHermitian) (f g : X → ι → 𝕜) :
    star (contWeightedInner μ W f g) = contWeightedInner μ W g f := by
  rw [contWeightedInner_def, contWeightedInner_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae ?_; filter_upwards [hW] with x hx
  simpa only [RCLike.star_def] using weightedInner_conj_symm hx (f x) (g x)

@[simp] theorem contWeightedNormSq_zero (μ : Measure X) (W : X → Matrix ι ι 𝕜) :
    contWeightedNormSq μ W 0 = 0 := by simp [contWeightedNormSq_def]

/-- Quadratic scaling of `contWeightedNormSq` under scalar multiplication. -/
theorem contWeightedNormSq_smul (μ : Measure X) (W : X → Matrix ι ι 𝕜) (c : 𝕜) (f : X → ι → 𝕜) :
    contWeightedNormSq μ W (c • f) = ‖c‖ ^ 2 * contWeightedNormSq μ W f := by
  rw [contWeightedNormSq_def, contWeightedInner_smul_left, contWeightedInner_smul_right,
    ← mul_assoc, mul_comm c (star c), RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, contWeightedNormSq_def]

/-- Nonnegativity of `contWeightedNormSq` when `W` is almost everywhere positive semidefinite. -/
theorem contWeightedNormSq_nonneg {μ : Measure X} {W : X → Matrix ι ι 𝕜}
    (hW : ∀ᵐ x ∂μ, (W x).PosSemidef) (f : X → ι → 𝕜) : 0 ≤ contWeightedNormSq μ W f := by
  rw [contWeightedNormSq_def, contWeightedInner_def]
  by_cases hf : Integrable (fun x ↦ weightedInner (W x) (f x) (f x)) μ
  · rw [← RCLike.reCLM_apply, ← RCLike.reCLM.integral_comp_comm hf]
    refine integral_nonneg_of_ae ?_; filter_upwards [hW] with x hx
    change 0 ≤ RCLike.re (weightedInner (W x) (f x) (f x))
    rw [← weightedNormSq_def]; exact weightedNormSq_nonneg hx (f x)
  · rw [integral_undef hf, map_zero]

/-- Scale invariance of the continuous POD Rayleigh energy functional for nonzero scalars. -/
theorem contPODEnergy_smul (P : Measure P_space) (μ : Measure X) (W : X → Matrix ι ι 𝕜)
    (q : P_space → X → ι → 𝕜) {c : 𝕜} (hc : c ≠ 0) (φ : X → ι → 𝕜) :
    contPODEnergy P μ W q (c • φ) = contPODEnergy P μ W q φ := by
  have hc_sq : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hint : (∫ ω, ‖contWeightedInner μ W (q ω) (c • φ)‖ ^ 2 ∂P) =
      ‖c‖ ^ 2 * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P := by
    simp_rw [contWeightedInner_smul_right, norm_mul, norm_star, mul_pow]
    exact integral_const_mul (‖c‖ ^ 2) _
  rw [contPODEnergy_def, contPODEnergy_def, contWeightedNormSq_smul, hint, mul_inv]
  rw [show ∀ a b : ℝ, (‖c‖ ^ 2)⁻¹ * a * (‖c‖ ^ 2 * b) = ((‖c‖ ^ 2)⁻¹ * ‖c‖ ^ 2) * (a * b)
    from fun _ _ ↦ by ring, inv_mul_cancel₀ hc_sq, one_mul]

omit [Fintype ι] [MeasurableSpace X] in
/-- Hermitian symmetry of the two-point correlation kernel: `(C(x₁, x₂))ᴴ = C(x₂, x₁)`. -/
theorem conjTranspose_correlationKernel (P : Measure P_space) (q : P_space → X → ι → 𝕜)
    (x₁ x₂ : X) : (correlationKernel P q x₁ x₂)ᴴ = correlationKernel P q x₂ x₁ := by
  ext i₁ i₂
  rw [Matrix.conjTranspose_apply, correlationKernel_apply, correlationKernel_apply,
    RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp [← RCLike.star_def, star_mul', mul_comm])

end ContinuousInnerAndKernelAlgebra

section RayleighCorrelationIntegralIdentity

variable {𝕜 ι P_space X : Type*} [RCLike 𝕜] [Fintype ι]
  [MeasurableSpace P_space] [MeasurableSpace X]

private def correlationQuadTerm (W : X → Matrix ι ι 𝕜) (q : P_space → X → ι → 𝕜)
    (φ : X → ι → 𝕜) (i₁ j₁ j₂ i₂ : ι) (p : P_space × X × X) : 𝕜 :=
  star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
    star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂

omit [Fintype ι] [MeasurableSpace P_space] [MeasurableSpace X] in
private lemma integral_sum_univ {α κ : Type*} [Fintype κ] [MeasurableSpace α] {ν : Measure α}
    {f : κ → α → 𝕜} (hf : ∀ i, Integrable (f i) ν) :
    (∫ a, ∑ i, f i a ∂ν) = ∑ i, ∫ a, f i a ∂ν :=
  integral_finsetSum Finset.univ fun i _ ↦ hf i

omit [MeasurableSpace P_space] [MeasurableSpace X] in
private lemma integrable_quad_sum {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ι → ι → ι → ι → α → 𝕜} (hf : ∀ i₁ j₁ j₂ i₂, Integrable (f i₁ j₁ j₂ i₂) ν) :
    Integrable (fun a ↦ ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, f i₁ j₁ j₂ i₂ a) ν :=
  integrable_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hf i₁ j₁ j₂ i₂

omit [MeasurableSpace P_space] [MeasurableSpace X] in
private lemma integral_quad_sum {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ι → ι → ι → ι → α → 𝕜} (hf : ∀ i₁ j₁ j₂ i₂, Integrable (f i₁ j₁ j₂ i₂) ν) :
    (∫ a, ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, f i₁ j₁ j₂ i₂ a ∂ν) =
      ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, ∫ a, f i₁ j₁ j₂ i₂ a ∂ν := by
  rw [integral_sum_univ fun i₁ ↦ integrable_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hf i₁ j₁ j₂ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_sum_univ fun j₁ ↦
    integrable_finsetSum _ fun j₂ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hf i₁ j₁ j₂ i₂]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_sum_univ fun j₂ ↦ integrable_finsetSum _ fun i₂ _ ↦ hf i₁ j₁ j₂ i₂]
  exact Finset.sum_congr rfl fun j₂ _ ↦ integral_sum_univ fun i₂ ↦ hf i₁ j₁ j₂ i₂

omit [Fintype ι] in
private lemma integrable_reassoc_correlationQuadTerm {P : Measure P_space} {μ : Measure X}
    [SFinite P] [SFinite μ] {f : P_space × X × X → 𝕜} (hf : Integrable f (P.prod (μ.prod μ))) :
    Integrable (fun r : X × X × P_space ↦ f (r.2.2, r.1, r.2.1)) (μ.prod (μ.prod P)) ∧
      (∫ r, f (r.2.2, r.1, r.2.1) ∂μ.prod (μ.prod P)) = ∫ p, f p ∂P.prod (μ.prod μ) := by
  have mp := (measurePreserving_prodAssoc μ μ P).symm
  have hemb : MeasurableEmbedding
      ((MeasurableEquiv.prodAssoc : (X × X) × P_space ≃ᵐ X × X × P_space).symm) :=
    MeasurableEquiv.measurableEmbedding _
  exact ⟨(mp.integrable_comp_emb hemb).mpr hf.swap,
    (mp.integral_comp hemb (f ∘ Prod.swap)).trans (integral_prod_swap f)⟩

private theorem contWeightedInner_correlationIntegralOp_eq {P : Measure P_space} {μ : Measure X}
    [SFinite P] [SFinite μ] {W : X → Matrix ι ι 𝕜} {q : P_space → X → ι → 𝕜}
    {φ : X → ι → 𝕜} (hW : ∀ᵐ x ∂μ, (W x).IsHermitian)
    (hint : ∀ i₁ j₁ j₂ i₂ : ι, Integrable (fun p : P_space × X × X ↦
      star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
        star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ))) :
    contWeightedInner μ W (correlationIntegralOp μ (correlationKernel P q) W φ) φ =
      ((∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P : ℝ) : 𝕜) := by
  let F : ι → ι → ι → ι → P_space × X × X → 𝕜 := correlationQuadTerm W q φ
  have hF : ∀ i₁ j₁ j₂ i₂, Integrable (F i₁ j₁ j₂ i₂) (P.prod (μ.prod μ)) := hint
  have hW_snd : ∀ᵐ z : X × X ∂μ.prod μ, (W z.2).IsHermitian :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hW
  have hlhs_point : ∀ ω : P_space, (((‖contWeightedInner μ W (q ω) φ‖ ^ 2 : ℝ) : 𝕜)) =
      ∫ z, (∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, F i₁ j₁ j₂ i₂ (ω, z)) ∂μ.prod μ := fun ω ↦ by
    have hnorm : (((‖contWeightedInner μ W (q ω) φ‖ ^ 2 : ℝ) : 𝕜)) =
        contWeightedInner μ W (q ω) φ * star (contWeightedInner μ W (q ω) φ) := by
      rw [RCLike.star_def, mul_comm, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [hnorm, contWeightedInner_def, RCLike.star_def, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae ?_; filter_upwards [hW_snd] with z hz
    have hconj : (starRingEnd 𝕜) (weightedInner (W z.2) (q ω z.2) (φ z.2)) =
        weightedInner (W z.2) (φ z.2) (q ω z.2) := by
      simpa only [RCLike.star_def] using weightedInner_conj_symm hz (q ω z.2) (φ z.2)
    have hexp₁ : weightedInner (W z.1) (q ω z.1) (φ z.1) =
        ∑ i₁, ∑ j₁, star (φ z.1 i₁) * W z.1 i₁ j₁ * q ω z.1 j₁ := by
      simp only [weightedInner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hexp₂ : weightedInner (W z.2) (φ z.2) (q ω z.2) =
        ∑ j₂, ∑ i₂, star (q ω z.2 j₂) * W z.2 j₂ i₂ * φ z.2 i₂ := by
      simp only [weightedInner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hconj, hexp₁, hexp₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [F, correlationQuadTerm]; ring
  have hlhs : (((∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P : ℝ) : 𝕜)) =
      ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, ∫ p, F i₁ j₁ j₂ i₂ p ∂P.prod (μ.prod μ) := by
    rw [← integral_ofReal]; simp_rw [hlhs_point]
    rw [← integral_prod (fun p ↦ ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, F i₁ j₁ j₂ i₂ p)
      (integrable_quad_sum hF), integral_quad_sum hF]
  let F' : ι → ι → ι → ι → X × X × P_space → 𝕜 :=
    fun i₁ j₁ j₂ i₂ r ↦ F i₁ j₁ j₂ i₂ (r.2.2, r.1, r.2.1)
  have hF' : ∀ i₁ j₁ j₂ i₂, Integrable (F' i₁ j₁ j₂ i₂) (μ.prod (μ.prod P)) :=
    fun i₁ j₁ j₂ i₂ ↦ (integrable_reassoc_correlationQuadTerm (hF i₁ j₁ j₂ i₂)).1
  have hF'_int : ∀ i₁ j₁ j₂ i₂, (∫ r, F' i₁ j₁ j₂ i₂ r ∂μ.prod (μ.prod P)) =
      ∫ p, F i₁ j₁ j₂ i₂ p ∂P.prod (μ.prod μ) :=
    fun i₁ j₁ j₂ i₂ ↦ (integrable_reassoc_correlationQuadTerm (hF i₁ j₁ j₂ i₂)).2
  have hslice_ae : ∀ᵐ x₁ ∂μ, ∀ i₁ j₁ j₂ i₂ : ι,
      Integrable (fun q' : X × P_space ↦ F' i₁ j₁ j₂ i₂ (x₁, q')) (μ.prod P) := by
    simp_rw [Filter.eventually_all]; exact fun i₁ j₁ j₂ i₂ ↦ (hF' i₁ j₁ j₂ i₂).prod_right_ae
  have hrhs_ae : ∀ᵐ x₁ ∂μ,
      weightedInner (W x₁) (correlationIntegralOp μ (correlationKernel P q) W φ x₁) (φ x₁) =
        ∑ i₁, ∑ j₁, ∑ j₂, ∑ i₂, ∫ q' : X × P_space, F' i₁ j₁ j₂ i₂ (x₁, q') ∂μ.prod P := by
    filter_upwards [hslice_ae] with x₁ hx₁
    simp only [weightedInner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [← mul_assoc]; set c : 𝕜 := star (φ x₁ i₁) * W x₁ i₁ j₁
    by_cases hc : c = 0
    · have hzero : ∀ j₂ i₂ (q' : X × P_space), F' i₁ j₁ j₂ i₂ (x₁, q') = 0 := fun j₂ i₂ q' ↦ by
        simp only [F', F, correlationQuadTerm]
        change c * _ * _ * _ * _ = 0; rw [hc]; ring
      simp [hc, hzero]
    · let H : ι → ι → X × P_space → 𝕜 := fun j₂ i₂ q' ↦
        (q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂)) * (W q'.1 j₂ i₂ * φ q'.1 i₂)
      have hH_int : ∀ j₂ i₂, Integrable (H j₂ i₂) (μ.prod P) := fun j₂ i₂ ↦ by
        refine ((hx₁ i₁ j₁ j₂ i₂).const_mul c⁻¹).congr (Filter.Eventually.of_forall fun q' ↦ ?_)
        simp only [H, F', F, correlationQuadTerm]
        change c⁻¹ * (c * q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂) * W q'.1 j₂ i₂ * φ q'.1 i₂) = _
        rw [show c⁻¹ * (c * q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂) * W q'.1 j₂ i₂ * φ q'.1 i₂) =
          (c⁻¹ * c) * ((q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂)) * (W q'.1 j₂ i₂ * φ q'.1 i₂))
          by ring, inv_mul_cancel₀ hc, one_mul]
      let K : ι → X × P_space → 𝕜 := fun j₂ q' ↦ ∑ i₂, H j₂ i₂ q'
      have hK_int : ∀ j₂, Integrable (K j₂) (μ.prod P) :=
        fun j₂ ↦ integrable_finsetSum _ fun i₂ _ ↦ hH_int j₂ i₂
      have hcop : correlationIntegralOp μ (correlationKernel P q) W φ x₁ j₁ =
          ∑ j₂, ∑ i₂, ∫ q', H j₂ i₂ q' ∂μ.prod P := by
        rw [correlationIntegralOp_apply]
        have hpoint : ∀ x₂ : X, (correlationKernel P q x₁ x₂ *ᵥ (W x₂ *ᵥ φ x₂)) j₁ =
            ∑ j₂, ∫ ω, K j₂ (x₂, ω) ∂P := fun x₂ ↦ by
          simp only [Matrix.mulVec, dotProduct, correlationKernel_apply]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [← integral_mul_const]; congr 1 with ω; simp [K, H, Finset.mul_sum]
        simp_rw [hpoint]; rw [integral_sum_univ fun j₂ ↦ (hK_int j₂).integral_prod_left]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [← integral_prod (K j₂) (hK_int j₂)]; exact integral_sum_univ fun i₂ ↦ hH_int j₂ i₂
      rw [hcop, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [← integral_const_mul]; congr 1 with q'; simp only [H, F', F, correlationQuadTerm]
      change c * ((q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂)) * (W q'.1 j₂ i₂ * φ q'.1 i₂)) =
        c * q q'.2 x₁ j₁ * star (q q'.2 q'.1 j₂) * W q'.1 j₂ i₂ * φ q'.1 i₂; ring
  rw [contWeightedInner_def, integral_congr_ae hrhs_ae, hlhs,
    integral_quad_sum fun i₁ j₁ j₂ i₂ ↦ (hF' i₁ j₁ j₂ i₂).integral_prod_left]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [← integral_prod (F' i₁ j₁ j₂ i₂) (hF' i₁ j₁ j₂ i₂), hF'_int]

/-- Expected squared `W`-projection equals the real quadratic form of `correlationIntegralOp`. -/
theorem integral_norm_sq_contWeightedInner_eq {P : Measure P_space} {μ : Measure X}
    [SFinite P] [SFinite μ] {W : X → Matrix ι ι 𝕜} {q : P_space → X → ι → 𝕜} {φ : X → ι → 𝕜}
    (hW : ∀ᵐ x ∂μ, (W x).IsHermitian)
    (hint : ∀ i₁ j₁ j₂ i₂ : ι, Integrable (fun p : P_space × X × X ↦
      star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
        star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ))) :
    (∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P) =
      RCLike.re (contWeightedInner μ W (correlationIntegralOp μ (correlationKernel P q) W φ) φ) :=
  by rw [contWeightedInner_correlationIntegralOp_eq hW hint, RCLike.ofReal_re]

/-- Continuous POD energy as the Rayleigh quotient of the correlation integral operator. -/
theorem contPODEnergy_eq_rayleigh {P : Measure P_space} {μ : Measure X}
    [SFinite P] [SFinite μ] {W : X → Matrix ι ι 𝕜} {q : P_space → X → ι → 𝕜} {φ : X → ι → 𝕜}
    (hW : ∀ᵐ x ∂μ, (W x).IsHermitian)
    (hint : ∀ i₁ j₁ j₂ i₂ : ι, Integrable (fun p : P_space × X × X ↦
      star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
        star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ))) :
    contPODEnergy P μ W q φ =
      (contWeightedNormSq μ W φ)⁻¹ * RCLike.re (contWeightedInner μ W
        (correlationIntegralOp μ (correlationKernel P q) W φ) φ) := by
  rw [contPODEnergy_def, integral_norm_sq_contWeightedInner_eq hW hint]

/-- Positive-norm eigenfunctions of `correlationIntegralOp` have POD energy equal to `ev`. -/
theorem contPODEnergy_eq_of_eigenfunction {P : Measure P_space} {μ : Measure X}
    [SFinite P] [SFinite μ] {W : X → Matrix ι ι 𝕜} {q : P_space → X → ι → 𝕜}
    {φ : X → ι → 𝕜} {ev : ℝ} (hW : ∀ᵐ x ∂μ, (W x).IsHermitian)
    (hint : ∀ i₁ j₁ j₂ i₂ : ι, Integrable (fun p : P_space × X × X ↦
      star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
        star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ)))
    (heig : correlationIntegralOp μ (correlationKernel P q) W φ = (ev : 𝕜) • φ)
    (hnorm : 0 < contWeightedNormSq μ W φ) : contPODEnergy P μ W q φ = ev := by
  rw [contPODEnergy_eq_rayleigh hW hint, heig, contWeightedInner_smul_left, RCLike.re_ofReal_mul,
    ← contWeightedNormSq_def, mul_comm ev, inv_mul_cancel_left₀ hnorm.ne']

end RayleighCorrelationIntegralIdentity

section HilbertSpaceSpectralVariational

variable {𝕜 H ι_b : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Compact symmetric operators admit an orthonormal `HilbertBasis` with real eigenvalues. -/
theorem exists_hilbertBasis_real_eigenvalues [CompleteSpace H] (T : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hT_symm : (T : H →ₗ[𝕜] H).IsSymmetric) :
    ∃ (s : Set H) (b : HilbertBasis s 𝕜 H) (ev : s → ℝ),
      ⇑b = ((↑) : s → H) ∧ ∀ i : s, T (b i) = (ev i : 𝕜) • b i := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ := T.exists_hilbertBasis_forall_hasEigenvector hT hT_symm
  refine ⟨s, b, fun i ↦ RCLike.re (nu i), hb_coe, fun i ↦ ?_⟩
  have happly : T (b i) = nu i • b i := by rw [congr_fun hb_coe i]; exact (hev i).apply_eq_smul
  have hinner : ⟪b i, b i⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hsym : ⟪T (b i), b i⟫_𝕜 = ⟪b i, T (b i)⟫_𝕜 := hT_symm (b i) (b i)
  have hconj : (starRingEnd 𝕜) (nu i) = nu i := by
    calc (starRingEnd 𝕜) (nu i) = ⟪T (b i), b i⟫_𝕜 := by
          rw [happly, inner_smul_left, hinner, mul_one]
      _ = nu i := by rw [hsym, happly, inner_smul_right, hinner, mul_one]
  rw [RCLike.conj_eq_iff_re.mp hconj, happly]

/-- Positive-semidefinite compact symmetric operators admit a nonnegative-eigenvalue basis. -/
theorem exists_hilbertBasis_nonneg_eigenvalues [CompleteSpace H] (T : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hT_symm : (T : H →ₗ[𝕜] H).IsSymmetric)
    (hT_nonneg : ∀ x : H, 0 ≤ RCLike.re ⟪T x, x⟫_𝕜) :
    ∃ (s : Set H) (b : HilbertBasis s 𝕜 H) (ev : s → ℝ),
      ⇑b = ((↑) : s → H) ∧ (∀ i : s, 0 ≤ ev i) ∧ ∀ i : s, T (b i) = (ev i : 𝕜) • b i := by
  obtain ⟨s, b, ev, hb_coe, hev⟩ := exists_hilbertBasis_real_eigenvalues T hT hT_symm
  refine ⟨s, b, ev, hb_coe, fun i ↦ ?_, hev⟩
  have hinner : ⟪b i, b i⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hre : RCLike.re ⟪T (b i), b i⟫_𝕜 = ev i := by
    rw [hev i, inner_smul_left, hinner, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re]
  simpa only [hre] using hT_nonneg (b i)

/-- Parseval identity for squared inner-product magnitudes along any `HilbertBasis`. -/
theorem hasSum_norm_sq_inner_hilbertBasis (b : HilbertBasis ι_b 𝕜 H) (φ : H) :
    HasSum (fun i : ι_b ↦ ‖⟪φ, b i⟫_𝕜‖ ^ 2) (‖φ‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner φ φ).mapL RCLike.reCLM
  have hterm : (fun i : ι_b ↦ RCLike.reCLM (⟪φ, b i⟫_𝕜 * ⟪b i, φ⟫_𝕜)) =
      fun i : ι_b ↦ ‖⟪φ, b i⟫_𝕜‖ ^ 2 := by
    ext i; rw [RCLike.reCLM_apply, ← inner_conj_symm (b i) φ, mul_comm, RCLike.conj_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hrhs : RCLike.reCLM ⟪φ, φ⟫_𝕜 = ‖φ‖ ^ 2 := by
    rw [RCLike.reCLM_apply, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rwa [hterm, hrhs] at h

/-- Parseval–Mercer expansion of `re ⟪T φ, φ⟫` along an eigenbasis `b` of `T`. -/
theorem hasSum_rayleigh_eigenbasis (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) (φ : H) :
    HasSum (fun i : ι_b ↦ ‖⟪φ, b i⟫_𝕜‖ ^ 2 * ev i) (RCLike.re ⟪T φ, φ⟫_𝕜) := by
  have hinner := ((T.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ (ev i : 𝕜)) hb φ).mapL
    (innerSL 𝕜 φ)).mapL RCLike.reCLM
  have hterm : (fun i : ι_b ↦ RCLike.reCLM (innerSL 𝕜 φ ((ev i : 𝕜) • b.repr φ i • b i))) =
      fun i : ι_b ↦ ‖⟪φ, b i⟫_𝕜‖ ^ 2 * ev i := by
    ext i; rw [RCLike.reCLM_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
      b.repr_apply_apply, ← inner_conj_symm (b i) φ, RCLike.conj_mul, ← RCLike.ofReal_pow,
      mul_comm (ev i : 𝕜), ← RCLike.ofReal_mul, RCLike.ofReal_re]
  have hrhs : RCLike.reCLM (innerSL 𝕜 φ (T φ)) = RCLike.re ⟪T φ, φ⟫_𝕜 := by
    rw [RCLike.reCLM_apply, innerSL_apply_apply, ← inner_conj_symm (T φ) φ, RCLike.conj_re]
  rwa [hterm, hrhs] at hinner

/-- Rayleigh quotient expansion `(∑' i, ‖⟪φ, b i⟫‖^2 * ev i) / ‖φ‖^2` in an eigenbasis. -/
theorem rayleighQuotient_eq_tsum_div_norm_sq (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) (φ : H) :
    T.rayleighQuotient φ = (∑' i : ι_b, ‖⟪φ, b i⟫_𝕜‖ ^ 2 * ev i) / ‖φ‖ ^ 2 := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    ← (hasSum_rayleigh_eigenbasis T b ev hb φ).tsum_eq]

/-- For unit-norm vectors `‖φ‖ = 1`, `T.rayleighQuotient φ = ∑' i, ‖⟪φ, b i⟫‖^2 * ev i`. -/
theorem rayleighQuotient_eq_tsum_of_norm_eq_one (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) {φ : H} (hφ : ‖φ‖ = 1) :
    T.rayleighQuotient φ = ∑' i : ι_b, ‖⟪φ, b i⟫_𝕜‖ ^ 2 * ev i := by
  rw [rayleighQuotient_eq_tsum_div_norm_sq T b ev hb φ, hφ, one_pow, div_one]

/-- Every eigenbasis element `b i` is nonzero and has Rayleigh quotient equal to `ev i`. -/
theorem rayleighQuotient_eigenbasis (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) (i : ι_b) :
    b i ≠ 0 ∧ T.rayleighQuotient (b i) = ev i := by
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have hinner : ⟪b i, b i⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
  refine ⟨b.orthonormal.ne_zero i, ?_⟩
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    hb i, inner_smul_left, hinner, mul_one, RCLike.conj_ofReal, RCLike.ofReal_re, hnorm,
    one_pow, div_one]

/-- Inductive `(k + 1)`-st mode variational optimality orthogonal to a prior mode set `S`. -/
theorem rayleighQuotient_le_of_orthogonal_subset (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) {S : Set ι_b} {i₁ : ι_b}
    (hi₁ : i₁ ∉ S) (hmax : ∀ i : ι_b, i ∉ S → ev i ≤ ev i₁) :
    (∀ φ : H, φ ≠ 0 → (∀ j ∈ S, ⟪φ, b j⟫_𝕜 = 0) → T.rayleighQuotient φ ≤ ev i₁) ∧
      b i₁ ≠ 0 ∧ (∀ j ∈ S, ⟪b i₁, b j⟫_𝕜 = 0) ∧ T.rayleighQuotient (b i₁) = ev i₁ := by
  refine ⟨fun φ hφ horth ↦ ?_, (rayleighQuotient_eigenbasis T b ev hb i₁).1,
    fun j hj ↦ b.orthonormal.2 fun heq ↦ hi₁ (heq ▸ hj),
    (rayleighQuotient_eigenbasis T b ev hb i₁).2⟩
  have hle : RCLike.re ⟪T φ, φ⟫_𝕜 ≤ ‖φ‖ ^ 2 * ev i₁ := by
    refine hasSum_le (fun i ↦ ?_) (hasSum_rayleigh_eigenbasis T b ev hb φ)
      ((hasSum_norm_sq_inner_hilbertBasis b φ).mul_right (ev i₁))
    by_cases hi : i ∈ S
    · simp [horth i hi]
    · exact mul_le_mul_of_nonneg_left (hmax i hi) (sq_nonneg _)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hφ)), mul_comm]; exact hle

/-- First-mode variational optimality: `T.rayleighQuotient φ ≤ ev i₀`, achieved at `b i₀`. -/
theorem rayleighQuotient_le_of_forall_le (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) {i₀ : ι_b}
    (hmax : ∀ i : ι_b, ev i ≤ ev i₀) :
    (∀ φ : H, φ ≠ 0 → T.rayleighQuotient φ ≤ ev i₀) ∧
      b i₀ ≠ 0 ∧ T.rayleighQuotient (b i₀) = ev i₀ := by
  have h := rayleighQuotient_le_of_orthogonal_subset T b ev hb (S := ∅) (i₁ := i₀)
    (Set.notMem_empty i₀) (fun i _ ↦ hmax i)
  exact ⟨fun φ hφ ↦ h.1 φ hφ (fun _ hj ↦ False.elim hj), h.2.1, h.2.2.2⟩

/-- Strict modal uniqueness of the leading POD mode when `ev i < ev i₀` for every `i ≠ i₀`. -/
theorem inner_eq_zero_of_rayleighQuotient_eq_max (T : H →L[𝕜] H) (b : HilbertBasis ι_b 𝕜 H)
    (ev : ι_b → ℝ) (hb : ∀ i : ι_b, T (b i) = (ev i : 𝕜) • b i) {i₀ : ι_b}
    (hstrict : ∀ i : ι_b, i ≠ i₀ → ev i < ev i₀) {φ : H} (hφ : φ ≠ 0)
    (hopt : T.rayleighQuotient φ = ev i₀) {i : ι_b} (hi : i ≠ i₀) : ⟪φ, b i⟫_𝕜 = 0 := by
  have hre_eq : RCLike.re ⟪T φ, φ⟫_𝕜 = ‖φ‖ ^ 2 * ev i₀ := by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      div_eq_iff (sq_pos_of_pos (norm_pos_iff.mpr hφ)).ne'] at hopt; linarith
  have hdiff : HasSum (fun j : ι_b ↦ ‖⟪φ, b j⟫_𝕜‖ ^ 2 * (ev i₀ - ev j)) 0 := by
    simpa only [← mul_sub, hre_eq, sub_self] using
      ((hasSum_norm_sq_inner_hilbertBasis b φ).mul_right (ev i₀)).sub
        (hasSum_rayleigh_eigenbasis T b ev hb φ)
  have hnonneg : ∀ j : ι_b, 0 ≤ ‖⟪φ, b j⟫_𝕜‖ ^ 2 * (ev i₀ - ev j) := fun j ↦ by
    by_cases hj : j = i₀
    · simp [hj]
    · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hstrict j hj).le)
  have hi_zero : ‖⟪φ, b i⟫_𝕜‖ ^ 2 * (ev i₀ - ev i) = 0 :=
    congr_fun ((hasSum_zero_iff_of_nonneg hnonneg).mp hdiff) i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hi_zero).resolve_right (sub_pos.mpr (hstrict i hi)).ne'))

end HilbertSpaceSpectralVariational

section SpaceTimeFormulation

variable {𝕜 ι Ω : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace Ω]

/-- Product measure `μ × (volume|_{[0, T]})` on the spatiotemporal domain `Ω × [0, T]`. -/
def spaceTimeMeasure (μ : Measure Ω) (T : ℝ) : Measure (Ω × ℝ) :=
  μ.prod (volume.restrict (Set.Icc 0 T))

theorem spaceTimeMeasure_def (μ : Measure Ω) (T : ℝ) :
    spaceTimeMeasure μ T = μ.prod (volume.restrict (Set.Icc 0 T)) := by rfl

/-- Fubini equivalence between spatiotemporal inner product and iterated time-space integral. -/
theorem contWeightedInner_spaceTimeMeasure_eq_iterated {μ : Measure Ω} [SFinite μ] {T : ℝ}
    {W : Ω × ℝ → Matrix ι ι 𝕜} {f g : Ω × ℝ → ι → 𝕜}
    (hf : Integrable (fun z : Ω × ℝ ↦ weightedInner (W z) (f z) (g z)) (spaceTimeMeasure μ T)) :
    contWeightedInner (spaceTimeMeasure μ T) W f g =
      ∫ t in Set.Icc 0 T,
        contWeightedInner μ (fun x ↦ W (x, t)) (fun x ↦ f (x, t)) (fun x ↦ g (x, t)) := by
  rw [spaceTimeMeasure_def] at hf
  rw [contWeightedInner_def, spaceTimeMeasure_def, integral_prod_symm _ hf]
  simp_rw [contWeightedInner_def]

/-- Fubini representation of the spatiotemporal correlation integral operator on `Ω × [0, T]`. -/
theorem correlationIntegralOp_spaceTimeMeasure_apply {μ : Measure Ω} [SFinite μ] {T : ℝ}
    {C : (Ω × ℝ) → (Ω × ℝ) → Matrix ι ι 𝕜} {W : Ω × ℝ → Matrix ι ι 𝕜}
    {φ : Ω × ℝ → ι → 𝕜} (x₁ : Ω) (t₁ : ℝ) (i₁ : ι)
    (hf : Integrable (fun z₂ : Ω × ℝ ↦ (C (x₁, t₁) z₂ *ᵥ (W z₂ *ᵥ φ z₂)) i₁)
      (spaceTimeMeasure μ T)) :
    correlationIntegralOp (spaceTimeMeasure μ T) C W φ (x₁, t₁) i₁ =
      ∫ t₂ in Set.Icc 0 T,
        ∫ x₂, (C (x₁, t₁) (x₂, t₂) *ᵥ (W (x₂, t₂) *ᵥ φ (x₂, t₂))) i₁ ∂μ := by
  rw [spaceTimeMeasure_def] at hf
  rw [correlationIntegralOp_apply, spaceTimeMeasure_def]; exact integral_prod_symm _ hf

end SpaceTimeFormulation

section ErrataUnsquaredDenominatorAndNonVacuity

variable {𝕜 ι P_space X : Type*} [RCLike 𝕜] [Fintype ι]
  [MeasurableSpace P_space] [MeasurableSpace X]

/-- Literal unsquared-denominator POD functional `(√⟨φ, φ⟩_W)⁻¹ * ∫ ω, ‖⟨q(ω), φ⟩_W‖^2 ∂P`. -/
def literalUnsquaredPODEnergy (P : Measure P_space) (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (q : P_space → X → ι → 𝕜) (φ : X → ι → 𝕜) : ℝ :=
  (Real.sqrt (contWeightedNormSq μ W φ))⁻¹ * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P

theorem literalUnsquaredPODEnergy_def (P : Measure P_space) (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (q : P_space → X → ι → 𝕜) (φ : X → ι → 𝕜) :
    literalUnsquaredPODEnergy P μ W q φ =
      (Real.sqrt (contWeightedNormSq μ W φ))⁻¹ *
        ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P := by rfl

/-- On unit-norm candidate modes, `literalUnsquaredPODEnergy` agrees with `contPODEnergy`. -/
theorem literalUnsquaredPODEnergy_eq_contPODEnergy_of_normSq_eq_one (P : Measure P_space)
    (μ : Measure X) (W : X → Matrix ι ι 𝕜) (q : P_space → X → ι → 𝕜) {φ : X → ι → 𝕜}
    (hφ : contWeightedNormSq μ W φ = 1) :
    literalUnsquaredPODEnergy P μ W q φ = contPODEnergy P μ W q φ := by
  rw [literalUnsquaredPODEnergy_def, contPODEnergy_def, hφ, Real.sqrt_one]

/-- Positive homogeneity of degree `1` of `literalUnsquaredPODEnergy` under scalar rescaling. -/
theorem literalUnsquaredPODEnergy_smul (P : Measure P_space) (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (q : P_space → X → ι → 𝕜) (c : 𝕜) (φ : X → ι → 𝕜) :
    literalUnsquaredPODEnergy P μ W q (c • φ) = ‖c‖ * literalUnsquaredPODEnergy P μ W q φ := by
  by_cases hc : c = 0
  · subst hc; simp [literalUnsquaredPODEnergy_def]
  · have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hint : (∫ ω, ‖contWeightedInner μ W (q ω) (c • φ)‖ ^ 2 ∂P) =
        ‖c‖ ^ 2 * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P := by
      simp_rw [contWeightedInner_smul_right, norm_mul, norm_star, mul_pow]
      exact integral_const_mul (‖c‖ ^ 2) _
    rw [literalUnsquaredPODEnergy_def, literalUnsquaredPODEnergy_def, contWeightedNormSq_smul,
      Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), hint, mul_inv, sq]
    rw [show ∀ a b : ℝ, ‖c‖⁻¹ * a * (‖c‖ * ‖c‖ * b) = (‖c‖⁻¹ * ‖c‖) * (‖c‖ * (a * b))
      from fun _ _ ↦ by ring, inv_mul_cancel₀ hc_norm, one_mul]

private lemma setIntegral_Icc_zero_one_const (c : ℝ) :
    (∫ _ : ℝ in Set.Icc (0 : ℝ) 1, c) = c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc]; norm_num

private lemma const_mode_eval_unitInterval {c : ℝ} (hc : 0 < c) :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    contWeightedNormSq μ W (fun _ _ ↦ c) = c ^ 2 ∧
      contPODEnergy (Measure.dirac ()) μ W (fun _ _ _ ↦ 1) (fun _ _ ↦ c) = 1 ∧
      literalUnsquaredPODEnergy (Measure.dirac ()) μ W (fun _ _ _ ↦ 1) (fun _ _ ↦ c) = c := by
  intro μ W
  have hinner_q : contWeightedInner μ W (fun _ _ ↦ 1) (fun _ _ ↦ c) = c := by
    simp only [contWeightedInner_def, weightedInner_apply, W, Matrix.one_mulVec, Fin.sum_univ_one,
      star_trivial, mul_one, μ]; exact setIntegral_Icc_zero_one_const c
  have hnorm : contWeightedNormSq μ W (fun _ _ ↦ c) = c ^ 2 := by
    simp only [contWeightedNormSq_def, contWeightedInner_def, weightedInner_apply, W,
      Matrix.one_mulVec, Fin.sum_univ_one, star_trivial, RCLike.re_to_real, μ]
    simp_rw [← sq c]; exact setIntegral_Icc_zero_one_const (c ^ 2)
  have hP : (∫ _ : Unit, ‖contWeightedInner μ W (fun _ _ ↦ 1) (fun _ _ ↦ c)‖ ^ 2
      ∂Measure.dirac ()) = c ^ 2 := by rw [integral_dirac, hinner_q, Real.norm_eq_abs, sq_abs]
  exact ⟨hnorm, by rw [contPODEnergy_def, hnorm, hP, inv_mul_cancel₀ (pow_ne_zero 2 hc.ne')],
    by rw [literalUnsquaredPODEnergy_def, hnorm, hP, Real.sqrt_sq hc.le, sq,
      inv_mul_cancel_left₀ hc.ne']⟩

/-- Unboundedness of `literalUnsquaredPODEnergy` on continuous positive-norm modes over `[0, 1]`. -/
theorem literalUnsquaredPODEnergy_unbounded_unitInterval (M : ℝ) :
    ∃ φ : ℝ → Fin 1 → ℝ, Continuous φ ∧
      0 < contWeightedNormSq (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ ↦ 1) φ ∧
      M < literalUnsquaredPODEnergy (Measure.dirac ()) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (fun _ ↦ 1) (fun _ _ _ ↦ 1) φ := by
  let c : ℝ := max M 0 + 1
  obtain ⟨hnorm, -, hlit⟩ := const_mode_eval_unitInterval (c := c) (by positivity)
  exact ⟨fun _ _ ↦ c, continuous_const, by rw [hnorm]; positivity,
    by rw [hlit]; linarith [le_max_left M 0]⟩

/-- At the norm-`2` eigenfunction `φ = 2` on `[0, 1]`, `literalUnsquaredPODEnergy = 2 ≠ 1`. -/
theorem literalUnsquaredPODEnergy_ne_eigenvalue_unitInterval :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure Unit := Measure.dirac (); let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : Unit → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 1; let φ₂ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 2
    correlationIntegralOp μ (correlationKernel P q) W φ₂ = (1 : ℝ) • φ₂ ∧
      contWeightedNormSq μ W φ₂ = 4 ∧ contPODEnergy P μ W q φ₂ = 1 ∧
      literalUnsquaredPODEnergy P μ W q φ₂ = 2 ∧
      literalUnsquaredPODEnergy P μ W q φ₂ ≠ contPODEnergy P μ W q φ₂ := by
  obtain ⟨hnorm, hcont, hlit⟩ := const_mode_eval_unitInterval (c := 2) (by norm_num)
  refine ⟨?_, by rw [hnorm]; norm_num, hcont, hlit, by rw [hlit, hcont]; norm_num⟩
  ext x₁ i₁; fin_cases i₁
  simp only [correlationIntegralOp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    correlationKernel_apply, integral_dirac, star_trivial, Matrix.one_apply_eq, one_mul,
    Pi.smul_apply, smul_eq_mul]; exact setIntegral_Icc_zero_one_const 2

/-- Joint satisfiability on `[0, 1]` of positive-definiteness, mode norm, and Fubini hypotheses. -/
theorem unitInterval_joint_satisfiability_rayleigh :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let μ : Measure ℝ := P; let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : ℝ → ℝ → Fin 1 → ℝ := fun ω x _ ↦ ω * (1 + x)
    let φ : ℝ → Fin 1 → ℝ := fun x _ ↦ 1 + x
    (∀ x : ℝ, (W x).PosDef) ∧ (∀ᵐ x ∂μ, (W x).IsHermitian) ∧ 0 < contWeightedNormSq μ W φ ∧
      (∀ i₁ j₁ j₂ i₂ : Fin 1, Integrable (fun p : ℝ × ℝ × ℝ ↦
        star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
          star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ))) ∧
      contPODEnergy P μ W q φ = (contWeightedNormSq μ W φ)⁻¹ * RCLike.re (contWeightedInner μ W
        (correlationIntegralOp μ (correlationKernel P q) W φ) φ) := by
  intro P μ W q φ
  have hW_pos : ∀ x : ℝ, (W x).PosDef := fun _ ↦ Matrix.PosDef.one
  have hW_herm : ∀ᵐ x ∂μ, (W x).IsHermitian :=
    Filter.Eventually.of_forall fun x ↦ (hW_pos x).isHermitian
  have hφ_int : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    ((continuous_const.add continuous_id).pow 2).integrableOn_Icc
  have hnorm_ge : 1 ≤ contWeightedNormSq μ W φ := by
    have heq : contWeightedNormSq μ W φ = ∫ x : ℝ in Set.Icc (0 : ℝ) 1, (1 + x) ^ 2 := by
      simp only [contWeightedNormSq_def, contWeightedInner_def, weightedInner_apply, W,
        Matrix.one_mulVec, Fin.sum_univ_one, star_trivial, RCLike.re_to_real, φ, μ, P]
      simp_rw [← sq]
    refine (setIntegral_Icc_zero_one_const 1).symm.trans_le ((setIntegral_mono_on
      (integrable_const 1) hφ_int measurableSet_Icc fun _ hx ↦ by nlinarith [hx.1]).trans_eq
      heq.symm)
  have hω_int : Integrable (fun ω : ℝ ↦ ω ^ 2) P := (continuous_id.pow 2).integrableOn_Icc
  have hprod_int : ∀ i₁ j₁ j₂ i₂ : Fin 1, Integrable (fun p : ℝ × ℝ × ℝ ↦
      star (φ p.2.1 i₁) * W p.2.1 i₁ j₁ * q p.1 p.2.1 j₁ *
        star (q p.1 p.2.2 j₂) * W p.2.2 j₂ i₂ * φ p.2.2 i₂) (P.prod (μ.prod μ)) := by
    intro i₁ j₁ j₂ i₂; fin_cases i₁; fin_cases j₁; fin_cases j₂; fin_cases i₂
    refine (hω_int.mul_prod (Integrable.mul_prod hφ_int hφ_int)).congr
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp only [φ, W, q, Matrix.one_apply_eq, star_trivial]; ring
  exact ⟨hW_pos, hW_herm, by linarith, hprod_int, contPODEnergy_eq_rayleigh hW_herm hprod_int⟩

end ErrataUnsquaredDenominatorAndNonVacuity
end Papers.arxiv_2206_08995
end
