module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Papers.arxiv_2207_14407.Defs
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# $\eta_+$-Metric Pseudo-Hermiticity and Bargmann–Fock $\mathcal{PT}$ Conjugation

Formalizes the first part of Appendix A of `arXiv:2207.14407v2`
(`Text-Instanton.tex:407-428`): Mostafazadeh's $\eta_+$-metric
inner product and Hermitian similarity transformation, the two-variable Bargmann–Fock space
$\mathcal{F}^2(\mathbb{C}^2)$, and weighted composition conjugation $\mathcal{C}_{(\vartheta,0,1)}$.
All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Part I: `ptInner`, `ptInner_def`, `ptInner_apply`, `ptInner_conj_symm`,
  `ptInner_eq_inner_cfcSqrt`, `ptInner_self_pos`, `ptInner_self_eq_zero_iff`,
  `similarityHamiltonian`, `similarityHamiltonian_def`, `similarityHamiltonian_apply`,
  `similarityHamiltonian_inv_conj`, `ptSymmetric_iff_isSelfAdjoint_similarity`,
  `ptSymmetric_iff_comp_eq_adjoint_comp`, `eigenvalue_im_eq_zero_of_ptSymmetric`,
  `spectrum_similarityHamiltonian`, `ptWitnessH`, `ptWitnessEta`,
  `ptWitness_nonHermitian_ptSymmetric`.
- Part II: `gaussianPlanarMeasure_one_eq`, `isProbabilityMeasure_gaussianPlanarMeasure_one`,
  `integral_gaussianPlanarMeasure_one`, `gaussianPlanarMeasureTwo`,
  `instIsProbabilityMeasureGaussianPlanarMeasureTwo`, `fockTwoInner`, `fockTwoInner_def`,
  `fockTwoInner_apply`, `fockTwoInner_eq_integral_integral`, `fockTwoMonomial`,
  `fockTwoMonomial_apply`, `fockTwoInner_fockTwoMonomial`, `weightedCompConj`,
  `weightedCompConj_involutive`, `hasDerivAt_weightedCompConj`,
  `differentiable_weightedCompConj`, `fockWeightedCompConj`, `fockWeightedCompConj_involutive`,
  `inner_fockWeightedCompConj`, `norm_fockWeightedCompConj`, `fockWeightedCompConj_fockMonomial`,
  `weightedCompConjTwo`, `fockTwoInner_weightedCompConjTwo`.

## Source correspondence

Corresponds to `Text-Instanton.tex:407-428`:
- `L411-415`: `ptInner`, `similarityHamiltonian`, `ptSymmetric_iff_isSelfAdjoint_similarity`,
  `ptSymmetric_iff_comp_eq_adjoint_comp`, `eigenvalue_im_eq_zero_of_ptSymmetric`.
- `L419-423`: `gaussianPlanarMeasure_one_eq`, `integral_gaussianPlanarMeasure_one`,
  `gaussianPlanarMeasureTwo`, `fockTwoInner`, `fockTwoInner_eq_integral_integral`,
  `fockTwoInner_fockTwoMonomial`.
- `L424-428`: `weightedCompConj`, `fockWeightedCompConj`, `weightedCompConjTwo`,
  `fockTwoInner_weightedCompConjTwo`.
-/

public section

open MeasureTheory Filter ComplexConjugate
open scoped Real ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_14407

/-! ### Part I: Mostafazadeh $\eta_+$-Metric and Similarity Transformation -/

section PTInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Mostafazadeh $\eta_+$-inner product $\langle \psi | \eta_+ \phi \rangle$, conjugate-linear in
`ψ` and linear in `φ`. -/
noncomputable def ptInner (η : E →L[ℂ] E) (ψ φ : E) : ℂ := ⟪ψ, η φ⟫_ℂ

/-- Definitional equation for `ptInner`. -/
theorem ptInner_def (η : E →L[ℂ] E) : ptInner η = fun ψ φ ↦ ⟪ψ, η φ⟫_ℂ := by rfl

/-- Pointwise evaluation of `ptInner`. -/
@[simp]
theorem ptInner_apply (η : E →L[ℂ] E) (ψ φ : E) : ptInner η ψ φ = ⟪ψ, η φ⟫_ℂ := by rfl

/-- Additivity of `ptInner` in the second argument. -/
theorem ptInner_add_right (η : E →L[ℂ] E) (ψ φ₁ φ₂ : E) :
    ptInner η ψ (φ₁ + φ₂) = ptInner η ψ φ₁ + ptInner η ψ φ₂ := by
  simp only [ptInner_apply, map_add, inner_add_right]

/-- Complex linearity of `ptInner` in the second argument. -/
theorem ptInner_smul_right (η : E →L[ℂ] E) (c : ℂ) (ψ φ : E) :
    ptInner η ψ (c • φ) = c * ptInner η ψ φ := by
  simp only [ptInner_apply, map_smul, inner_smul_right]

/-- Additivity of `ptInner` in the first argument. -/
theorem ptInner_add_left (η : E →L[ℂ] E) (ψ₁ ψ₂ φ : E) :
    ptInner η (ψ₁ + ψ₂) φ = ptInner η ψ₁ φ + ptInner η ψ₂ φ := by
  simp only [ptInner_apply, inner_add_left]

/-- Conjugate-linearity of `ptInner` in the first argument. -/
theorem ptInner_smul_left (η : E →L[ℂ] E) (c : ℂ) (ψ φ : E) :
    ptInner η (c • ψ) φ = starRingEnd ℂ c * ptInner η ψ φ := by
  simp only [ptInner_apply, inner_smul_left]

end PTInner

section PTMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Conjugate-symmetry of `ptInner` when `η` is self-adjoint. -/
theorem ptInner_conj_symm {η : E →L[ℂ] E} (hη : IsSelfAdjoint η) (ψ φ : E) :
    starRingEnd ℂ (ptInner η ψ φ) = ptInner η φ ψ := by
  simp only [ptInner_apply]; rw [inner_conj_symm]; exact hη.isSymmetric φ ψ

/-- Mostafazadeh $\eta_+$-symmetry is equivalent to $\eta_+ H = H^\dagger \eta_+$. -/
theorem ptSymmetric_iff_comp_eq_adjoint_comp (η H : E →L[ℂ] E) :
    (∀ ψ φ : E, ptInner η ψ (H φ) = ptInner η (H ψ) φ) ↔ η ∘L H = H.adjoint ∘L η := by
  refine ⟨fun h ↦ ?_, fun h ψ φ ↦ ?_⟩
  · ext φ
    have hdiff : ∀ ψ : E, ⟪ψ, (η ∘L H - H.adjoint ∘L η) φ⟫_ℂ = 0 := fun ψ ↦ by
      rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        inner_sub_right, ContinuousLinearMap.adjoint_inner_right H ψ (η φ)]
      exact sub_eq_zero.mpr (h ψ φ)
    have hnorm := hdiff ((η ∘L H - H.adjoint ∘L η) φ)
    rw [inner_self_eq_zero] at hnorm
    exact sub_eq_zero.mp hnorm
  · simp only [ptInner_apply]
    calc ⟪ψ, η (H φ)⟫_ℂ = ⟪ψ, (η ∘L H) φ⟫_ℂ := rfl
      _ = ⟪ψ, (H.adjoint ∘L η) φ⟫_ℂ := by rw [h]
      _ = ⟪H ψ, η φ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right H ψ (η φ)

/-- Factoring the $\eta_+$-inner product through $\rho = \sqrt{\eta_+}$. -/
theorem ptInner_eq_inner_cfcSqrt {η : E →L[ℂ] E} (hη : 0 ≤ η) (ψ φ : E) :
    ptInner η ψ φ = ⟪CFC.sqrt η ψ, CFC.sqrt η φ⟫_ℂ := by
  rw [ptInner_apply]; exact ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hη ψ φ

/-- Quadratic form identity $\langle \psi | \eta_+ \psi \rangle = \|\sqrt{\eta_+} \psi\|^2$. -/
theorem ptInner_self_eq_norm_sq {η : E →L[ℂ] E} (hη : 0 ≤ η) (ψ : E) :
    ptInner η ψ ψ = ((‖CFC.sqrt η ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ptInner_eq_inner_cfcSqrt hη, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Nonnegativity of $\langle \psi | \eta_+ \psi \rangle$ for nonnegative `η`. -/
theorem ptInner_self_nonneg {η : E →L[ℂ] E} (hη : 0 ≤ η) (ψ : E) :
    0 ≤ (ptInner η ψ ψ).re ∧ (ptInner η ψ ψ).im = 0 := by
  rw [ptInner_self_eq_norm_sq hη, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- Strict positivity of `ptInner η ψ ψ` for strictly positive `η` and nonzero `ψ`. -/
theorem ptInner_self_pos {η : E →L[ℂ] E} (hη : IsStrictlyPositive η) {ψ : E} (hψ : ψ ≠ 0) :
    0 < (ptInner η ψ ψ).re := by
  rw [ptInner_self_eq_norm_sq hη.nonneg, Complex.ofReal_re]
  have hne : CFC.sqrt η ψ ≠ 0 := fun h0 ↦ hψ <| by
    have h1 := ContinuousLinearMap.invSqrt_apply_cfcSqrt hη ψ
    rw [h0, map_zero] at h1; exact h1.symm
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Non-degeneracy of the $\eta_+$-inner product for strictly positive `η`. -/
theorem ptInner_self_eq_zero_iff {η : E →L[ℂ] E} (hη : IsStrictlyPositive η) (ψ : E) :
    ptInner η ψ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [ptInner_apply]⟩
  by_contra hψ
  have hpos := ptInner_self_pos hη hψ
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Similarity-transformed Hamiltonian $h = \rho H \rho^{-1}$ where $\rho = \sqrt{\eta_+}$. -/
noncomputable def similarityHamiltonian {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    (H : E →L[ℂ] E) : E →L[ℂ] E :=
  (ContinuousLinearMap.cfcSqrtEquiv hη).toContinuousLinearMap ∘L H ∘L
    (ContinuousLinearMap.cfcSqrtEquiv hη).symm.toContinuousLinearMap

/-- Definitional equation for `similarityHamiltonian`. -/
theorem similarityHamiltonian_def {η : E →L[ℂ] E} (hη : IsStrictlyPositive η) (H : E →L[ℂ] E) :
    similarityHamiltonian hη H =
      (ContinuousLinearMap.cfcSqrtEquiv hη).toContinuousLinearMap ∘L H ∘L
        (ContinuousLinearMap.cfcSqrtEquiv hη).symm.toContinuousLinearMap := by rfl

/-- Representation of `similarityHamiltonian` via `CFC.sqrt` and `ContinuousLinearMap.invSqrt`. -/
theorem similarityHamiltonian_eq {η : E →L[ℂ] E} (hη : IsStrictlyPositive η) (H : E →L[ℂ] E) :
    similarityHamiltonian hη H = CFC.sqrt η ∘L H ∘L ContinuousLinearMap.invSqrt η := by
  rw [similarityHamiltonian_def, ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv,
    ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv_symm]

/-- Pointwise evaluation of `similarityHamiltonian`. -/
@[simp] theorem similarityHamiltonian_apply {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    (H : E →L[ℂ] E) (ψ : E) :
    similarityHamiltonian hη H ψ = CFC.sqrt η (H (ContinuousLinearMap.invSqrt η ψ)) := by
  rw [similarityHamiltonian_eq]; rfl

/-- Exact similarity inversion $H = \rho^{-1} h \rho$. -/
theorem similarityHamiltonian_inv_conj {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    (H : E →L[ℂ] E) :
    (ContinuousLinearMap.cfcSqrtEquiv hη).symm.toContinuousLinearMap ∘L
      similarityHamiltonian hη H ∘L
      (ContinuousLinearMap.cfcSqrtEquiv hη).toContinuousLinearMap = H := by
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv,
    ContinuousLinearMap.toContinuousLinearMap_cfcSqrtEquiv_symm, similarityHamiltonian_apply,
    ContinuousLinearMap.invSqrt_apply_cfcSqrt hη]

/-- Mostafazadeh equivalence: `H` is $\eta_+$-self-adjoint iff `similarityHamiltonian hη H`
is self-adjoint in the standard Hilbert inner product. -/
theorem ptSymmetric_iff_isSelfAdjoint_similarity {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    (H : E →L[ℂ] E) :
    (∀ ψ φ : E, ptInner η ψ (H φ) = ptInner η (H ψ) φ) ↔
      IsSelfAdjoint (similarityHamiltonian hη H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hid : ∀ x y : E,
      ⟪(similarityHamiltonian hη H : E →ₗ[ℂ] E) x, y⟫_ℂ =
        ptInner η (H (ContinuousLinearMap.invSqrt η x)) (ContinuousLinearMap.invSqrt η y) ∧
      ⟪x, (similarityHamiltonian hη H : E →ₗ[ℂ] E) y⟫_ℂ =
        ptInner η (ContinuousLinearMap.invSqrt η x) (H (ContinuousLinearMap.invSqrt η y)) := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, similarityHamiltonian_apply,
      ptInner_eq_inner_cfcSqrt hη.nonneg, ContinuousLinearMap.cfcSqrt_apply_invSqrt hη, and_self]
  refine ⟨fun h x y ↦ ?_, fun h ψ φ ↦ ?_⟩
  · rw [(hid x y).1, (hid x y).2]
    exact (h (ContinuousLinearMap.invSqrt η x) (ContinuousLinearMap.invSqrt η y)).symm
  · have hsym := h (CFC.sqrt η ψ) (CFC.sqrt η φ)
    rw [(hid _ _).1, (hid _ _).2, ContinuousLinearMap.invSqrt_apply_cfcSqrt hη,
      ContinuousLinearMap.invSqrt_apply_cfcSqrt hη] at hsym
    exact hsym.symm

/-- Reality of eigenvalues of an $\eta_+$-symmetric operator when `η` is strictly positive. -/
theorem eigenvalue_im_eq_zero_of_ptSymmetric {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    {H : E →L[ℂ] E} (hH : ∀ ψ φ : E, ptInner η ψ (H φ) = ptInner η (H ψ) φ)
    {ψ : E} (hψ : ψ ≠ 0) {μ : ℂ} (heig : H ψ = μ • ψ) : μ.im = 0 := by
  have heq : μ * ptInner η ψ ψ = starRingEnd ℂ μ * ptInner η ψ ψ := by
    calc μ * ptInner η ψ ψ = ptInner η ψ (H ψ) := by rw [heig, ptInner_smul_right]
      _ = ptInner η (H ψ) ψ := hH ψ ψ
      _ = starRingEnd ℂ μ * ptInner η ψ ψ := by rw [heig, ptInner_smul_left]
  have hnz : ptInner η ψ ψ ≠ 0 := (ptInner_self_eq_zero_iff hη ψ).not.mpr hψ
  have hconj := congrArg Complex.im (mul_right_cancel₀ hnz heq)
  rw [Complex.conj_im] at hconj; linarith

/-- Similarity preserves the complex spectrum. -/
theorem spectrum_similarityHamiltonian {η : E →L[ℂ] E} (hη : IsStrictlyPositive η)
    (H : E →L[ℂ] E) : spectrum ℂ (similarityHamiltonian hη H) = spectrum ℂ H := by
  let u : (E →L[ℂ] E)ˣ :=
    ⟨CFC.sqrt η, ContinuousLinearMap.invSqrt η,
      ContinuousLinearMap.cfcSqrt_comp_invSqrt hη, ContinuousLinearMap.invSqrt_comp_cfcSqrt hη⟩
  have hsim : similarityHamiltonian hη H = (u : E →L[ℂ] E) * H * (↑u⁻¹ : E →L[ℂ] E) := by
    rw [similarityHamiltonian_eq]; rfl
  have hisUnit : ∀ A : E →L[ℂ] E,
      IsUnit ((u : E →L[ℂ] E) * A * (↑u⁻¹ : E →L[ℂ] E)) ↔ IsUnit A := fun A ↦ by
    refine ⟨fun hA ↦ ?_, fun hA ↦ (u.isUnit.mul hA).mul u⁻¹.isUnit⟩
    have h' := ((u⁻¹).isUnit.mul hA).mul u.isUnit
    rwa [show (↑u⁻¹ : E →L[ℂ] E) * ((u : E →L[ℂ] E) * A * (↑u⁻¹ : E →L[ℂ] E)) *
      (u : E →L[ℂ] E) = A by
        simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]] at h'
  ext μ; simp only [spectrum.mem_iff, hsim]
  have hsmul : (u : E →L[ℂ] E) * (μ • (1 : E →L[ℂ] E)) * (↑u⁻¹ : E →L[ℂ] E) =
      μ • (1 : E →L[ℂ] E) := by rw [mul_smul_comm, mul_one, smul_mul_assoc, u.mul_inv]
  have hsub : algebraMap ℂ (E →L[ℂ] E) μ - (u : E →L[ℂ] E) * H * (↑u⁻¹ : E →L[ℂ] E) =
      (u : E →L[ℂ] E) * (algebraMap ℂ (E →L[ℂ] E) μ - H) * (↑u⁻¹ : E →L[ℂ] E) := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, hsmul]
  rw [hsub, hisUnit]

/-! #### Explicit Non-Degenerate $2 \times 2$ Witness on `EuclideanSpace ℂ (Fin 2)` -/

/-- Explicit non-Hermitian $\mathcal{PT}$-symmetric $2 \times 2$ Hamiltonian
$\begin{pmatrix} \frac{3}{5}i & 1 \\ 1 & -\frac{3}{5}i \end{pmatrix}$. -/
noncomputable def ptWitnessH : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2
        ![((3 / 5 : ℂ) * Complex.I) * x 0 + x 1, x 0 - ((3 / 5 : ℂ) * Complex.I) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Pointwise evaluation of `ptWitnessH`. -/
@[simp] theorem ptWitnessH_apply (x : EuclideanSpace ℂ (Fin 2)) :
    ptWitnessH x = WithLp.toLp 2
      ![((3 / 5 : ℂ) * Complex.I) * x 0 + x 1,
        x 0 - ((3 / 5 : ℂ) * Complex.I) * x 1] := by rfl

/-- Explicit positive-definite metric operator
$\eta_+ = \begin{pmatrix} \frac{5}{4} & -\frac{3}{4}i \\ \frac{3}{4}i & \frac{5}{4} \end{pmatrix}$.
-/
noncomputable def ptWitnessEta : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2
        ![(5 / 4 : ℂ) * x 0 - ((3 / 4 : ℂ) * Complex.I) * x 1,
          ((3 / 4 : ℂ) * Complex.I) * x 0 + (5 / 4 : ℂ) * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Pointwise evaluation of `ptWitnessEta`. -/
@[simp] theorem ptWitnessEta_apply (x : EuclideanSpace ℂ (Fin 2)) :
    ptWitnessEta x = WithLp.toLp 2
      ![(5 / 4 : ℂ) * x 0 - ((3 / 4 : ℂ) * Complex.I) * x 1,
        ((3 / 4 : ℂ) * Complex.I) * x 0 + (5 / 4 : ℂ) * x 1] := by rfl

/-- Non-degenerate $2 \times 2$ witness on `EuclideanSpace ℂ (Fin 2)`: non-scalar strictly positive
metric `ptWitnessEta ≠ 1` (`(1 / 2 : ℝ) • 1 ≤ ptWitnessEta`), non-Hermitian `ptWitnessH`,
$\eta_+$-symmetry, self-adjointness of `similarityHamiltonian hη ptWitnessH`, and explicit nonzero
eigenvectors with real eigenvalues `± (4 / 5 : ℂ)`. -/
theorem ptWitness_nonHermitian_ptSymmetric :
    ptWitnessEta ≠ 1 ∧
      IsSelfAdjoint ptWitnessEta ∧
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
        ptWitnessEta ∧
      IsStrictlyPositive ptWitnessEta ∧
      ptWitnessH.adjoint ≠ ptWitnessH ∧
      (∀ ψ φ : EuclideanSpace ℂ (Fin 2),
        ptInner ptWitnessEta ψ (ptWitnessH φ) = ptInner ptWitnessEta (ptWitnessH ψ) φ) ∧
      (∀ hη : IsStrictlyPositive ptWitnessEta,
        IsSelfAdjoint (similarityHamiltonian hη ptWitnessH)) ∧
      (let vPlus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![5, 4 - 3 * Complex.I]
       let vMinus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![5, -4 - 3 * Complex.I]
       vPlus ≠ 0 ∧ ptWitnessH vPlus = (4 / 5 : ℂ) • vPlus ∧
       vMinus ≠ 0 ∧ ptWitnessH vMinus = (-(4 / 5) : ℂ) • vMinus) := by
  have hne1 : ptWitnessEta ≠ 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun h (WithLp.toLp 2 ![1, 0]))
    simp only [ptWitnessEta_apply, one_apply_eq_self, WithLp.ofLp_toLp,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  have hsa : IsSelfAdjoint ptWitnessEta := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ptWitnessEta_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_mul,
      map_div₀, map_ofNat, Complex.conj_I]
    ring
  have hlo :
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
        ptWitnessEta := by
    have hsa_sub : IsSelfAdjoint (ptWitnessEta -
        (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      simp only [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, one_apply_eq_self,
        inner_sub_left, inner_sub_right]
      have hs (z : EuclideanSpace ℂ (Fin 2)) :
          (1 / 2 : ℝ) • z = ((1 / 2 : ℝ) : ℂ) • z := by
        ext i; simp [Complex.real_smul]
      rw [hs x, hs y, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      congr 1
      exact hsa.isSymmetric x y
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨hsa_sub, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hid :
        ⟪(ptWitnessEta -
          (1 / 2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) x, x⟫_ℂ =
          ((3 / 4 : ℝ) : ℂ) *
            (starRingEnd ℂ (x 0 - Complex.I * x 1) * (x 0 - Complex.I * x 1)) := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, ptWitnessEta_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub,
        WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, Pi.star_apply, RCLike.star_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, map_sub, map_add, map_mul,
        map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [hid]
    have hnorm :
        starRingEnd ℂ (x 0 - Complex.I * x 1) * (x 0 - Complex.I * x 1) =
          ((‖x 0 - Complex.I * x 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj']; norm_cast
    rw [hnorm, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
    positivity
  have hsp : IsStrictlyPositive ptWitnessEta :=
    ContinuousLinearMap.isStrictlyPositive_of_smul_one_le hsa (by norm_num) hlo
  have hnonHerm : ptWitnessH.adjoint ≠ ptWitnessH := by
    intro hadj
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hinner := ContinuousLinearMap.adjoint_inner_left ptWitnessH e0 e0
    rw [hadj] at hinner
    simp only [e0, ptWitnessH_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, map_mul, map_div₀, map_ofNat, Complex.conj_I,
      one_mul, zero_mul, add_zero, mul_one] at hinner
    have him := congrArg Complex.im hinner; norm_num at him
  have hpt : ∀ ψ φ : EuclideanSpace ℂ (Fin 2),
      ptInner ptWitnessEta ψ (ptWitnessH φ) = ptInner ptWitnessEta (ptWitnessH ψ) φ := by
    intro ψ φ
    simp only [ptInner_apply, ptWitnessEta_apply, ptWitnessH_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_mul,
      map_div₀, map_ofNat, Complex.conj_I]
    ring
  have hsim : ∀ hη : IsStrictlyPositive ptWitnessEta,
      IsSelfAdjoint (similarityHamiltonian hη ptWitnessH) := fun hη ↦
    (ptSymmetric_iff_isSelfAdjoint_similarity hη ptWitnessH).mp hpt
  refine ⟨hne1, hsa, hlo, hsp, hnonHerm, hpt, hsim, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0; norm_num at h
  · ext i; fin_cases i <;> (apply Complex.ext <;> simp <;> norm_num)
  · intro h0; have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0; norm_num at h
  · ext i; fin_cases i <;> (apply Complex.ext <;> simp <;> norm_num)

end PTMetric

/-! ### Part II: Bargmann–Fock Space $\mathcal{F}^2(\mathbb{C}^2)$ and $\mathcal{C}_{(\vartheta, 0,
  1)}$ -/

section BargmannFockTwo

/-- Local positivity fact for the unit Bargmann–Fock weight `α = 1`. -/
local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- `Complex.gaussianPlanarMeasure 1` is literally
$dW(\xi) = \frac{1}{\pi} e^{-|\xi|^2} d(\mathrm{Re}\,\xi)\, d(\mathrm{Im}\,\xi)$. -/
theorem gaussianPlanarMeasure_one_eq :
    Complex.gaussianPlanarMeasure 1 =
      (volume : Measure ℂ).withDensity
        (fun ξ : ℂ ↦ ENNReal.ofReal ((1 / Real.pi) * Real.exp (-(ξ.re ^ 2 + ξ.im ^ 2)))) := by
  rw [Complex.gaussianPlanarMeasure_def]; congr 1; ext ξ
  rw [Complex.gaussianPlanarDensity_apply, Complex.sq_norm, Complex.normSq_apply]
  congr 3; ring

/-- `Complex.gaussianPlanarMeasure 1` is a Borel probability measure on `ℂ`. -/
theorem isProbabilityMeasure_gaussianPlanarMeasure_one :
    IsProbabilityMeasure (Complex.gaussianPlanarMeasure 1) :=
  ⟨Complex.gaussianPlanarMeasure_univ zero_lt_one⟩

/-- Bochner integral against `Complex.gaussianPlanarMeasure 1` in planar Lebesgue coordinates. -/
theorem integral_gaussianPlanarMeasure_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    (∫ ξ : ℂ, f ξ ∂Complex.gaussianPlanarMeasure 1) =
      ∫ ξ : ℂ, ((1 / Real.pi) * Real.exp (-(ξ.re ^ 2 + ξ.im ^ 2))) • f ξ := by
  rw [Complex.integral_gaussianPlanarMeasure zero_le_one]; congr 1; ext ξ
  rw [Complex.sq_norm, Complex.normSq_apply]; congr 3; ring

/-- Iterated coordinate form of integration against $dW(\xi)$ over $\mathrm{Re}(\xi)$ and
$\mathrm{Im}(\xi)$. -/
theorem integral_gaussianPlanarMeasure_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Integrable f (Complex.gaussianPlanarMeasure 1)) :
    (∫ ξ : ℂ, f ξ ∂Complex.gaussianPlanarMeasure 1) =
      ∫ x : ℝ, ∫ y : ℝ,
        ((1 / Real.pi) * Real.exp (-(x ^ 2 + y ^ 2))) • f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  let g : ℂ → E := fun ξ ↦ ((1 / Real.pi) * Real.exp (-(ξ.re ^ 2 + ξ.im ^ 2))) • f ξ
  have hg_int : Integrable g (volume : Measure ℂ) := by
    refine ((Complex.integrable_gaussianPlanarMeasure_iff zero_le_one).mp hf).congr
      (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g]; rw [Complex.sq_norm, Complex.normSq_apply]; congr 3; ring
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hg_prod : Integrable (fun p : ℝ × ℝ ↦ g (Complex.measurableEquivRealProd.symm p))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
      hg_int
  rw [integral_gaussianPlanarMeasure_one_eq, ← hmp.integral_comp' g, Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hg_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  have hxy : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [Complex.measurableEquivRealProd_symm_apply]; apply Complex.ext <;> simp
  dsimp only [g]; rw [hxy]; simp [Complex.add_re, Complex.add_im]

/-- Product planar Gaussian measure on $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def gaussianPlanarMeasureTwo : Measure (ℂ × ℂ) :=
  (Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1)

/-- Definitional equation for `gaussianPlanarMeasureTwo`. -/
theorem gaussianPlanarMeasureTwo_def : gaussianPlanarMeasureTwo =
    (Complex.gaussianPlanarMeasure 1).prod (Complex.gaussianPlanarMeasure 1) := by rfl

/-- `gaussianPlanarMeasureTwo` is a Borel probability measure on $\mathbb{C} \times \mathbb{C}$. -/
instance instIsProbabilityMeasureGaussianPlanarMeasureTwo :
    IsProbabilityMeasure gaussianPlanarMeasureTwo := by
      rw [gaussianPlanarMeasureTwo_def]; infer_instance

/-- Bargmann–Fock inner product on $\mathcal{F}^2(\mathbb{C}^2)$ from Eq. (421). -/
noncomputable def fockTwoInner (ψ φ : ℂ × ℂ → ℂ) : ℂ :=
  ∫ p : ℂ × ℂ, ψ p * starRingEnd ℂ (φ p) ∂gaussianPlanarMeasureTwo

/-- Definitional equation for `fockTwoInner`. -/
theorem fockTwoInner_def (ψ φ : ℂ × ℂ → ℂ) : fockTwoInner ψ φ =
    ∫ p : ℂ × ℂ, ψ p * starRingEnd ℂ (φ p) ∂gaussianPlanarMeasureTwo := by rfl

/-- Evaluation of `fockTwoInner`. -/
@[simp] theorem fockTwoInner_apply (ψ φ : ℂ × ℂ → ℂ) : fockTwoInner ψ φ =
    ∫ p : ℂ × ℂ, ψ p * starRingEnd ℂ (φ p) ∂gaussianPlanarMeasureTwo := by rfl

/-- Iterated Fubini expression for `fockTwoInner` matching Eq. (421). -/
theorem fockTwoInner_eq_integral_integral {ψ φ : ℂ × ℂ → ℂ}
    (hint : Integrable (fun p : ℂ × ℂ ↦ ψ p * starRingEnd ℂ (φ p)) gaussianPlanarMeasureTwo) :
    fockTwoInner ψ φ =
      ∫ ξ₁ : ℂ, (∫ ξ₂ : ℂ, ψ (ξ₁, ξ₂) * starRingEnd ℂ (φ (ξ₁, ξ₂))
        ∂Complex.gaussianPlanarMeasure 1) ∂Complex.gaussianPlanarMeasure 1 := by
  rw [fockTwoInner_apply, gaussianPlanarMeasureTwo_def, MeasureTheory.integral_prod _ hint]

/-- Product monomial basis elements $e_{m,n}(\xi_1, \xi_2) = e_m(\xi_1) e_n(\xi_2)$. -/
noncomputable def fockTwoMonomial (m n : ℕ) (p : ℂ × ℂ) : ℂ :=
  Complex.fockMonomial 1 m p.1 * Complex.fockMonomial 1 n p.2

/-- Definitional equation for `fockTwoMonomial`. -/
theorem fockTwoMonomial_def (m n : ℕ) : fockTwoMonomial m n = fun p : ℂ × ℂ ↦
    Complex.fockMonomial 1 m p.1 * Complex.fockMonomial 1 n p.2 := by rfl

/-- Pointwise evaluation of `fockTwoMonomial`. -/
@[simp]
theorem fockTwoMonomial_apply (m n : ℕ) (p : ℂ × ℂ) : fockTwoMonomial m n p =
    Complex.fockMonomial 1 m p.1 * Complex.fockMonomial 1 n p.2 := by rfl

/-- Integrability of products of two-variable Fock monomials against `gaussianPlanarMeasureTwo`. -/
theorem integrable_fockTwoMonomial_mul_conj (m₁ n₁ m₂ n₂ : ℕ) :
    Integrable (fun p : ℂ × ℂ ↦
      fockTwoMonomial m₁ n₁ p * starRingEnd ℂ (fockTwoMonomial m₂ n₂ p))
      gaussianPlanarMeasureTwo := by
  have h1 : Integrable (fun ξ : ℂ ↦
      Complex.fockMonomial 1 m₁ ξ * starRingEnd ℂ (Complex.fockMonomial 1 m₂ ξ))
      (Complex.gaussianPlanarMeasure 1) := by
    simpa only [mul_comm] using Complex.BargmannFockSpace.integrable_conj_mul
      (Complex.fockMonomial 1 m₂) (Complex.fockMonomial 1 m₁)
  have h2 : Integrable (fun ξ : ℂ ↦
      Complex.fockMonomial 1 n₁ ξ * starRingEnd ℂ (Complex.fockMonomial 1 n₂ ξ))
      (Complex.gaussianPlanarMeasure 1) := by
    simpa only [mul_comm] using Complex.BargmannFockSpace.integrable_conj_mul
      (Complex.fockMonomial 1 n₂) (Complex.fockMonomial 1 n₁)
  refine (h1.mul_prod h2).congr (ae_of_all _ fun p ↦ ?_)
  simp only [fockTwoMonomial_apply, map_mul]; ring

/-- Orthonormality of the two-mode Bargmann–Fock monomials `fockTwoMonomial`. -/
theorem fockTwoInner_fockTwoMonomial (m₁ n₁ m₂ n₂ : ℕ) :
    fockTwoInner (fockTwoMonomial m₁ n₁) (fockTwoMonomial m₂ n₂) =
      if m₁ = m₂ ∧ n₁ = n₂ then 1 else 0 := by
  rw [fockTwoInner_apply, gaussianPlanarMeasureTwo_def]
  have heq : (fun p : ℂ × ℂ ↦
      fockTwoMonomial m₁ n₁ p * starRingEnd ℂ (fockTwoMonomial m₂ n₂ p)) =
      fun p : ℂ × ℂ ↦
        (starRingEnd ℂ (Complex.fockMonomial 1 m₂ p.1) * Complex.fockMonomial 1 m₁ p.1) *
        (starRingEnd ℂ (Complex.fockMonomial 1 n₂ p.2) * Complex.fockMonomial 1 n₁ p.2) := by
    ext p; simp only [fockTwoMonomial_apply, map_mul]; ring
  rw [heq]
  have hprod := MeasureTheory.integral_prod_mul
    (μ := Complex.gaussianPlanarMeasure 1) (ν := Complex.gaussianPlanarMeasure 1)
    (fun ξ ↦ starRingEnd ℂ (Complex.fockMonomial 1 m₂ ξ) * Complex.fockMonomial 1 m₁ ξ)
    (fun ξ ↦ starRingEnd ℂ (Complex.fockMonomial 1 n₂ ξ) * Complex.fockMonomial 1 n₁ ξ)
  rw [hprod, ← Complex.BargmannFockSpace.inner_eq_integral,
    ← Complex.BargmannFockSpace.inner_eq_integral,
    (orthonormal_iff_ite.mp (Complex.orthonormal_fockMonomial (α := 1))) m₂ m₁,
    (orthonormal_iff_ite.mp (Complex.orthonormal_fockMonomial (α := 1))) n₂ n₁]
  by_cases h1 : m₁ = m₂ <;> by_cases h2 : n₁ = n₂ <;> simp [h1, h2, eq_comm]

/-! #### Weighted Composition Conjugation $\mathcal{C}_{(\vartheta, 0, 1)}$ -/

/-- Weighted composition conjugation $\mathcal{C}_{(\vartheta, 0, 1)} \psi(\xi) =
\overline{\psi(\overline{-\xi})}$ from Eq. (426). -/
def weightedCompConj (ψ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  starRingEnd ℂ (ψ (starRingEnd ℂ (-ξ)))

/-- Definitional equation for `weightedCompConj`. -/
theorem weightedCompConj_def : weightedCompConj = fun (ψ : ℂ → ℂ) (ξ : ℂ) ↦
    starRingEnd ℂ (ψ (starRingEnd ℂ (-ξ))) := by rfl

/-- Pointwise evaluation of `weightedCompConj`. -/
@[simp] theorem weightedCompConj_apply (ψ : ℂ → ℂ) (ξ : ℂ) :
    weightedCompConj ψ ξ = starRingEnd ℂ (ψ (starRingEnd ℂ (-ξ))) := by rfl

/-- `weightedCompConj` is an involution on functions `ℂ → ℂ`. -/
@[simp] theorem weightedCompConj_weightedCompConj (ψ : ℂ → ℂ) :
    weightedCompConj (weightedCompConj ψ) = ψ := by ext ξ; simp [weightedCompConj_apply]

/-- Function-level involutivity of `weightedCompConj`. -/
theorem weightedCompConj_involutive : Function.Involutive weightedCompConj :=
  weightedCompConj_weightedCompConj

/-- `weightedCompConj` maps `0` to `0`. -/
@[simp] theorem weightedCompConj_zero : weightedCompConj (0 : ℂ → ℂ) = 0 := by ext ξ; simp

/-- Additivity of `weightedCompConj`. -/
@[simp] theorem weightedCompConj_add (ψ φ : ℂ → ℂ) :
    weightedCompConj (ψ + φ) = weightedCompConj ψ + weightedCompConj φ := by ext ξ; simp

/-- Subtractivity of `weightedCompConj`. -/
@[simp] theorem weightedCompConj_sub (ψ φ : ℂ → ℂ) :
    weightedCompConj (ψ - φ) = weightedCompConj ψ - weightedCompConj φ := by ext ξ; simp

/-- Compatibility of `weightedCompConj` with negation. -/
@[simp] theorem weightedCompConj_neg (ψ : ℂ → ℂ) :
    weightedCompConj (-ψ) = -weightedCompConj ψ := by ext ξ; simp

/-- Conjugate-linearity of `weightedCompConj` under complex scalar multiplication. -/
@[simp] theorem weightedCompConj_smul (c : ℂ) (ψ : ℂ → ℂ) :
    weightedCompConj (c • ψ) = starRingEnd ℂ c • weightedCompConj ψ := by ext ξ; simp

/-- Derivative of `weightedCompConj ψ` at `ξ`. -/
theorem hasDerivAt_weightedCompConj {ψ : ℂ → ℂ} {ξ : ℂ}
    (hψ : DifferentiableAt ℂ ψ (starRingEnd ℂ (-ξ))) :
    HasDerivAt (weightedCompConj ψ) (-starRingEnd ℂ (deriv ψ (starRingEnd ℂ (-ξ)))) ξ := by
  let τ : ℂ → ℂ := fun z ↦ starRingEnd ℂ (-z)
  let d : ℂ := deriv ψ (τ ξ)
  have hτ_cont : Continuous τ := Complex.continuous_conj.comp continuous_neg
  have hτ_tend : Tendsto τ (𝓝 0) (𝓝 0) := by
    simpa only [τ, neg_zero, map_zero] using (hτ_cont.continuousAt (x := (0 : ℂ))).tendsto
  have hoτ : (fun h : ℂ ↦ ψ (τ ξ + τ h) - ψ (τ ξ) - τ h • d) =o[𝓝 0] τ :=
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hψ.hasDerivAt).comp_tendsto hτ_tend
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp hoτ hc] with h hh
  change ‖weightedCompConj ψ (ξ + h) - weightedCompConj ψ ξ - h • (-starRingEnd ℂ d)‖ ≤ c * ‖h‖
  have hnorm_lhs :
      ‖weightedCompConj ψ (ξ + h) - weightedCompConj ψ ξ - h • (-starRingEnd ℂ d)‖ =
        ‖ψ (τ ξ + τ h) - ψ (τ ξ) - τ h • d‖ := by
    have heq : weightedCompConj ψ (ξ + h) - weightedCompConj ψ ξ - h • (-starRingEnd ℂ d) =
        starRingEnd ℂ (ψ (τ ξ + τ h) - ψ (τ ξ) - τ h • d) := by
      have hτ_add : τ (ξ + h) = τ ξ + τ h := by simp [τ, add_comm]
      rw [weightedCompConj_apply, weightedCompConj_apply,
        show starRingEnd ℂ (-(ξ + h)) = τ (ξ + h) from rfl, hτ_add]
      simp only [smul_eq_mul, map_sub, map_mul, τ, map_neg, RCLike.conj_conj]; ring
    rw [heq, Complex.norm_conj]
  rw [hnorm_lhs]; simpa [τ] using hh

/-- `weightedCompConj` preserves entire complex differentiability on `ℂ`. -/
theorem differentiable_weightedCompConj {ψ : ℂ → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (weightedCompConj ψ) := fun ξ ↦
  (hasDerivAt_weightedCompConj (hψ (starRingEnd ℂ (-ξ)))).differentiableAt

/-- Equivalence `Differentiable ℂ (weightedCompConj ψ) ↔ Differentiable ℂ ψ`. -/
theorem differentiable_weightedCompConj_iff {ψ : ℂ → ℂ} :
    Differentiable ℂ (weightedCompConj ψ) ↔ Differentiable ℂ ψ :=
  ⟨fun h ↦ by
    simpa only [weightedCompConj_weightedCompConj] using differentiable_weightedCompConj h,
    differentiable_weightedCompConj⟩

private noncomputable def ptConjReflLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := starRingEnd ℂ (-z)
  invFun z := starRingEnd ℂ (-z)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by simp [add_comm]
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' z := by simp

private theorem ptConjReflLIE_apply (z : ℂ) : ptConjReflLIE z = starRingEnd ℂ (-z) := rfl

private theorem measurePreserving_ptConjRefl_gaussianPlanarMeasure_one :
    MeasurePreserving (fun z : ℂ ↦ starRingEnd ℂ (-z))
      (Complex.gaussianPlanarMeasure 1) (Complex.gaussianPlanarMeasure 1) := by
  change MeasurePreserving ptConjReflLIE.toMeasurableEquiv
    (Complex.gaussianPlanarMeasure 1) (Complex.gaussianPlanarMeasure 1)
  have hvol : MeasurePreserving ptConjReflLIE.toMeasurableEquiv
      (volume : Measure ℂ) (volume : Measure ℂ) := ptConjReflLIE.measurePreserving
  refine ⟨ptConjReflLIE.toMeasurableEquiv.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply ptConjReflLIE.toMeasurableEquiv.measurable hs,
    Complex.gaussianPlanarMeasure_def, MeasureTheory.withDensity_apply _ (hs.preimage
      ptConjReflLIE.toMeasurableEquiv.measurable), MeasureTheory.withDensity_apply _ hs]
  have hind : (fun z : ℂ ↦ (ptConjReflLIE.toMeasurableEquiv ⁻¹' s).indicator
      (Complex.gaussianPlanarDensity 1) z) =
      fun z : ℂ ↦ (s.indicator (Complex.gaussianPlanarDensity 1))
        (ptConjReflLIE.toMeasurableEquiv z) := by
    ext z
    have hnorm : ‖ptConjReflLIE z‖ = ‖z‖ := ptConjReflLIE.norm_map z
    by_cases hz : ptConjReflLIE z ∈ s
    · simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, Set.indicator_of_mem,
        Set.mem_preimage, hz, Complex.gaussianPlanarDensity_apply, hnorm]
    · simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, Set.indicator_of_notMem,
        Set.mem_preimage, hz, not_false_eq_true]
  rw [← MeasureTheory.lintegral_indicator (hs.preimage ptConjReflLIE.toMeasurableEquiv.measurable),
    hind, hvol.lintegral_comp' (((Complex.measurable_gaussianPlanarDensity 1).indicator
      hs).aemeasurable), MeasureTheory.lintegral_indicator hs]

/-- Weighted composition conjugation preserves membership in `L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem memLp_weightedCompConj (f : Complex.BargmannFockSpace 1) :
    MemLp (weightedCompConj (f : ℂ → ℂ)) 2 (Complex.gaussianPlanarMeasure 1) := by
  have hcont : Continuous (weightedCompConj (f : ℂ → ℂ)) :=
    (differentiable_weightedCompConj f.differentiable).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint := measurePreserving_ptConjRefl_gaussianPlanarMeasure_one.integrable_comp_emb
    (g := fun z : ℂ ↦ ‖(f : ℂ → ℂ) z‖ ^ 2)
    ptConjReflLIE.toMeasurableEquiv.measurableEmbedding
  have heq : (fun z : ℂ ↦ ‖weightedCompConj (f : ℂ → ℂ) z‖ ^ 2) =
      fun z : ℂ ↦ ‖(f : ℂ → ℂ) (starRingEnd ℂ (-z))‖ ^ 2 := by
    ext z; simp [weightedCompConj_apply]
  rw [heq]; exact hint.mpr f.integrable_norm_sq

/-- Anti-unitary involution $\mathcal{C}_{(\vartheta, 0, 1)}$ on `Complex.BargmannFockSpace 1`. -/
noncomputable def fockWeightedCompConj (f : Complex.BargmannFockSpace 1) :
    Complex.BargmannFockSpace 1 :=
  Complex.BargmannFockSpace.ofEntire (differentiable_weightedCompConj f.differentiable)
    (memLp_weightedCompConj f)

/-- Definitional equation for `fockWeightedCompConj`. -/
theorem fockWeightedCompConj_def (f : Complex.BargmannFockSpace 1) :
    fockWeightedCompConj f = Complex.BargmannFockSpace.ofEntire
      (differentiable_weightedCompConj f.differentiable) (memLp_weightedCompConj f) := by rfl

/-- Pointwise evaluation of `fockWeightedCompConj`. -/
@[simp] theorem fockWeightedCompConj_apply (f : Complex.BargmannFockSpace 1) (ξ : ℂ) :
    fockWeightedCompConj f ξ = weightedCompConj (f : ℂ → ℂ) ξ := by
  rw [fockWeightedCompConj_def, Complex.BargmannFockSpace.ofEntire_apply]

/-- `fockWeightedCompConj` is an involution on `Complex.BargmannFockSpace 1`. -/
@[simp] theorem fockWeightedCompConj_fockWeightedCompConj (f : Complex.BargmannFockSpace 1) :
    fockWeightedCompConj (fockWeightedCompConj f) = f := by
  refine RKHS.ext fun ξ ↦ ?_; simp [fockWeightedCompConj_apply]

/-- Function-level involutivity of `fockWeightedCompConj`. -/
theorem fockWeightedCompConj_involutive : Function.Involutive fockWeightedCompConj :=
  fockWeightedCompConj_fockWeightedCompConj

/-- `fockWeightedCompConj` preserves `0`. -/
@[simp] theorem fockWeightedCompConj_zero : fockWeightedCompConj 0 = 0 := by
  refine RKHS.ext fun ξ ↦ ?_; simp [RKHS.coe_zero]

/-- Additivity of `fockWeightedCompConj`. -/
@[simp] theorem fockWeightedCompConj_add (f g : Complex.BargmannFockSpace 1) :
    fockWeightedCompConj (f + g) = fockWeightedCompConj f + fockWeightedCompConj g := by
  refine RKHS.ext fun ξ ↦ ?_; simp [RKHS.coe_add]

/-- Conjugate-linearity of `fockWeightedCompConj`. -/
@[simp] theorem fockWeightedCompConj_smul (c : ℂ) (f : Complex.BargmannFockSpace 1) :
    fockWeightedCompConj (c • f) = starRingEnd ℂ c • fockWeightedCompConj f := by
  refine RKHS.ext fun ξ ↦ ?_; simp [RKHS.coe_smul]

/-- Anti-unitarity: `⟪fockWeightedCompConj f, fockWeightedCompConj g⟫_ℂ = ⟪g, f⟫_ℂ`. -/
theorem inner_fockWeightedCompConj (f g : Complex.BargmannFockSpace 1) :
    ⟪fockWeightedCompConj f, fockWeightedCompConj g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [Complex.BargmannFockSpace.inner_eq_integral, Complex.BargmannFockSpace.inner_eq_integral]
  have heq : (fun ξ : ℂ ↦
      starRingEnd ℂ (fockWeightedCompConj f ξ) * fockWeightedCompConj g ξ) =
      fun ξ : ℂ ↦
        (fun ζ : ℂ ↦ starRingEnd ℂ (g ζ) * f ζ) (ptConjReflLIE.toMeasurableEquiv ξ) := by
    ext ξ; simp [fockWeightedCompConj_apply, weightedCompConj_apply, ptConjReflLIE_apply, mul_comm]
  rw [heq]
  exact measurePreserving_ptConjRefl_gaussianPlanarMeasure_one.integral_comp'
    (fun ζ : ℂ ↦ starRingEnd ℂ (g ζ) * f ζ)

/-- `fockWeightedCompConj` preserves norms on `Complex.BargmannFockSpace 1`. -/
theorem norm_fockWeightedCompConj (f : Complex.BargmannFockSpace 1) :
    ‖fockWeightedCompConj f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), inner_fockWeightedCompConj]

/-- Action of `fockWeightedCompConj` on normalized monomials `Complex.fockMonomial 1 n`. -/
theorem fockWeightedCompConj_fockMonomial (n : ℕ) :
    fockWeightedCompConj (Complex.fockMonomial 1 n) =
      ((-1 : ℂ) ^ n) • Complex.fockMonomial 1 n := by
  refine RKHS.ext fun ξ ↦ ?_
  rw [fockWeightedCompConj_apply, weightedCompConj_apply, RKHS.coe_smul, Pi.smul_apply,
    smul_eq_mul, Complex.fockMonomial_apply, Complex.fockMonomial_apply]
  simp only [map_mul, Complex.conj_ofReal, map_pow, RCLike.conj_conj]
  rw [← neg_one_mul ξ, mul_pow]; ring

/-- Two-variable weighted composition conjugation on $\mathbb{C} \times \mathbb{C}$. -/
def weightedCompConjTwo (ψ : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  starRingEnd ℂ (ψ (starRingEnd ℂ (-p.1), starRingEnd ℂ (-p.2)))

/-- Definitional equation for `weightedCompConjTwo`. -/
theorem weightedCompConjTwo_def : weightedCompConjTwo = fun (ψ : ℂ × ℂ → ℂ) (p : ℂ × ℂ) ↦
    starRingEnd ℂ (ψ (starRingEnd ℂ (-p.1), starRingEnd ℂ (-p.2))) := by rfl

/-- Pointwise evaluation of `weightedCompConjTwo`. -/
@[simp] theorem weightedCompConjTwo_apply (ψ : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    weightedCompConjTwo ψ p =
      starRingEnd ℂ (ψ (starRingEnd ℂ (-p.1), starRingEnd ℂ (-p.2))) := by rfl

/-- `weightedCompConjTwo` is an involution. -/
@[simp] theorem weightedCompConjTwo_weightedCompConjTwo (ψ : ℂ × ℂ → ℂ) :
    weightedCompConjTwo (weightedCompConjTwo ψ) = ψ := by ext p; simp [weightedCompConjTwo_apply]

/-- Function-level involutivity of `weightedCompConjTwo`. -/
theorem weightedCompConjTwo_involutive : Function.Involutive weightedCompConjTwo :=
  weightedCompConjTwo_weightedCompConjTwo

/-- Action of `weightedCompConjTwo` on the two-mode monomials `fockTwoMonomial m n`. -/
theorem weightedCompConjTwo_fockTwoMonomial (m n : ℕ) (p : ℂ × ℂ) :
    weightedCompConjTwo (fockTwoMonomial m n) p =
      ((-1 : ℂ) ^ (m + n)) * fockTwoMonomial m n p := by
  simp only [weightedCompConjTwo_apply, fockTwoMonomial_apply, Complex.fockMonomial_apply,
    map_mul, Complex.conj_ofReal, map_pow, RCLike.conj_conj]
  rw [← neg_one_mul p.1, ← neg_one_mul p.2, mul_pow, mul_pow, pow_add]; ring

/-- Anti-unitarity of `weightedCompConjTwo` for `fockTwoInner`. -/
theorem fockTwoInner_weightedCompConjTwo (ψ φ : ℂ × ℂ → ℂ) :
    fockTwoInner (weightedCompConjTwo ψ) (weightedCompConjTwo φ) = fockTwoInner φ ψ := by
  let e : ℂ × ℂ ≃ᵐ ℂ × ℂ :=
    ptConjReflLIE.toMeasurableEquiv.prodCongr ptConjReflLIE.toMeasurableEquiv
  have he (p : ℂ × ℂ) : e p = (starRingEnd ℂ (-p.1), starRingEnd ℂ (-p.2)) := rfl
  have hmp : MeasurePreserving e gaussianPlanarMeasureTwo gaussianPlanarMeasureTwo := by
    rw [gaussianPlanarMeasureTwo_def]
    exact measurePreserving_ptConjRefl_gaussianPlanarMeasure_one.prod
      measurePreserving_ptConjRefl_gaussianPlanarMeasure_one
  rw [fockTwoInner_apply, fockTwoInner_apply]
  have heq : (fun p : ℂ × ℂ ↦
      weightedCompConjTwo ψ p * starRingEnd ℂ (weightedCompConjTwo φ p)) =
      fun p : ℂ × ℂ ↦ (fun q : ℂ × ℂ ↦ φ q * starRingEnd ℂ (ψ q)) (e p) := by
    ext p; simp only [weightedCompConjTwo_apply, he p, RCLike.conj_conj, mul_comm]
  rw [heq]; exact hmp.integral_comp' (fun q : ℂ × ℂ ↦ φ q * starRingEnd ℂ (ψ q))

/-- Specialization of `fockTwoInner_weightedCompConjTwo` to two-mode Fock monomials. -/
theorem fockTwoInner_weightedCompConjTwo_fockTwoMonomial (m₁ n₁ m₂ n₂ : ℕ) :
    fockTwoInner (weightedCompConjTwo (fockTwoMonomial m₁ n₁))
      (weightedCompConjTwo (fockTwoMonomial m₂ n₂)) =
      fockTwoInner (fockTwoMonomial m₂ n₂) (fockTwoMonomial m₁ n₁) :=
  fockTwoInner_weightedCompConjTwo _ _

end BargmannFockTwo

end Papers.arxiv_2207_14407
