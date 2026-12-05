module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13420.PolynomialChaos
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Basis Adaptation by Orthogonal Rotation in Polynomial Chaos Expansions

Formalization of Section 2.2.1 ("Basis adaptation — Rotation", lines 239–269, Eqs.
`\eqref{eq:PCEadapt}` and `\eqref{eq:coeff_transfer}`) of Xiaoshu Zeng and Roger Ghanem,
*Projection pursuit adaptation on polynomial chaos expansions* (`arXiv:2211.13420`,
`PPA.tex`):

1. **Row-orthonormal and orthogonal Gaussian projections**:
   - Equivalence of $A A^{\mathsf{T}} = I_r$, row dot-product orthonormality
     $A_i \cdot A_j = \delta_{ij}$, and Euclidean space orthonormality of the rows of $A$.
   - Rotational and projection invariance of the standard Gaussian measure $\gamma^d$ under
     $x \mapsto A x$ (`measurePreserving_mulVec_gaussian`), induced law transfer for any standard
     Gaussian vector $\xi \sim \gamma^d$ (`hasLaw_mulVec_of_rowOrthonormal`), and the isometric
     $L^2$ pullback `rowOrthonormalL2Isometry`.
   - Two-sided invertibility $A^{\mathsf{T}} A = I_d$, $(A \cdot) \circ (A^{\mathsf{T}} \cdot) =
     \mathrm{id}$, and $(A^{\mathsf{T}} \cdot) \circ (A \cdot) = \mathrm{id}$ for square orthogonal
     matrices $A \in \mathbb{R}^{d \times d}$.
2. **Unitary rotation equivalence, rotated Hermite basis, and degree-$p$ invariance**:
   - The $L^2(\gamma^d)$ unitary equivalence `rotatedL2Equiv`, rotated QoI representation
     `rotatedPCE` ($Y^{\bm{A}}(\eta) = Y(\bm{A}^{\mathsf{T}} \eta)$), rotated normalized Hermite
     functions `rotatedNormHermiteFun` ($\psi_{\alpha}^{\bm{A}}(\xi) = \psi_{\alpha}(\bm{A}\xi)$),
     rotated Hermite basis `rotatedHermiteBasis`, and Hilbert basis `rotatedHilbertBasis`.
   - Invariance of total polynomial degree under linear change of variables, proving
     `rotatedHermiteBasis_mem_pceSubmodule`, invariance of `pceSubmodule d p` under
     `rotatedL2Equiv`, and exact commutation of both `rotatedL2Equiv` and `rotatedPCE` with the
     order-$p$ truncation `truncatedPCE p`.
3. **Exact coefficient transfer and Parseval invariance**:
   - Unconditional inner-product, integral, and Hilbert-basis series formulas for rotated PCE
     coefficients $Y_{\alpha}^{\bm{A}}$.
   - Exact finite-sum bidirectional coefficient transfer (`\eqref{eq:coeff_transfer}`), both when
     $Y \in \mathrm{pceSubmodule}\,d\,p$ and unconditionally for `α ∈ pceIndexSet d p` or
     `truncatedPCE p Y`.
   - Parseval invariance (`norm_rotatedPCE`, `tsum_pceCoeff_rotatedPCE_sq`,
     `sum_pceCoeff_rotatedPCE_sq`).
4. **Non-vacuity witness**:
   - Concrete $2 \times 2$ Pythagorean rotation $A = \frac{1}{5}\begin{pmatrix} 3 & 4 \\ -4 & 3
     \end{pmatrix}$ and linear QoI $Y(\xi) = \xi_0$, verifying $A A^{\mathsf{T}} = I_2$,
     $Y_{e_0}^{\bm{A}} = 3/5$, $Y_{e_1}^{\bm{A}} = -4/5$, $Y_0^{\bm{A}} = 0$, and the finite-sum
     coefficient transfer equations.

## Main declarations

* `Papers.«arxiv-2211.13420».mul_transpose_eq_one_iff_dotProduct`,
  `Papers.«arxiv-2211.13420».mul_transpose_eq_one_iff_orthonormal`,
  `Papers.«arxiv-2211.13420».dotProduct_eq_ite_iff_orthonormal`,
  `Papers.«arxiv-2211.13420».measurePreserving_mulVec_gaussian`,
  `Papers.«arxiv-2211.13420».hasLaw_mulVec_of_rowOrthonormal`,
  `Papers.«arxiv-2211.13420».rowOrthonormalL2Isometry`,
  `Papers.«arxiv-2211.13420».coeFn_rowOrthonormalL2Isometry`,
  `Papers.«arxiv-2211.13420».transpose_mul_self_eq_one`,
  `Papers.«arxiv-2211.13420».transpose_mul_transpose_eq_one`,
  `Papers.«arxiv-2211.13420».mulVec_comp_transpose_mulVec`,
  `Papers.«arxiv-2211.13420».transpose_mulVec_comp_mulVec`.
* `Papers.«arxiv-2211.13420».rotatedL2Equiv`, `Papers.«arxiv-2211.13420».coeFn_rotatedL2Equiv`,
  `Papers.«arxiv-2211.13420».coeFn_rotatedL2Equiv_symm`,
  `Papers.«arxiv-2211.13420».rotatedL2Equiv_symm_eq`,
  `Papers.«arxiv-2211.13420».rotatedPCE`, `Papers.«arxiv-2211.13420».coeFn_rotatedPCE`.
* `Papers.«arxiv-2211.13420».rotatedNormHermiteFun`,
  `Papers.«arxiv-2211.13420».memLp_rotatedNormHermiteFun`,
  `Papers.«arxiv-2211.13420».rotatedHermiteBasis`,
  `Papers.«arxiv-2211.13420».coeFn_rotatedHermiteBasis_eq`,
  `Papers.«arxiv-2211.13420».orthonormal_rotatedHermiteBasis`,
  `Papers.«arxiv-2211.13420».rotatedHilbertBasis`.
* `Papers.«arxiv-2211.13420».rotatedHermiteBasis_mem_pceSubmodule`,
  `Papers.«arxiv-2211.13420».map_pceSubmodule_rotatedL2Equiv`,
  `Papers.«arxiv-2211.13420».rotatedL2Equiv_mem_pceSubmodule_iff`,
  `Papers.«arxiv-2211.13420».rotatedPCE_mem_pceSubmodule_iff`,
  `Papers.«arxiv-2211.13420».rotatedL2Equiv_truncatedPCE`,
  `Papers.«arxiv-2211.13420».rotatedPCE_truncatedPCE`.
* `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eq_inner`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eq_integral`,
  `Papers.«arxiv-2211.13420».hasSum_pceCoeff_rotatedPCE_smul_basis`,
  `Papers.«arxiv-2211.13420».hasSum_pceCoeff_rotatedPCE`,
  `Papers.«arxiv-2211.13420».tsum_pceCoeff_rotatedPCE`,
  `Papers.«arxiv-2211.13420».hasSum_pceCoeff_eq_rotatedPCE`,
  `Papers.«arxiv-2211.13420».tsum_pceCoeff_eq_rotatedPCE`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eq_sum`,
  `Papers.«arxiv-2211.13420».pceCoeff_eq_sum_rotatedPCE`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_eq_sum_of_mem`,
  `Papers.«arxiv-2211.13420».pceCoeff_eq_sum_rotatedPCE_of_mem`,
  `Papers.«arxiv-2211.13420».pceCoeff_rotatedPCE_truncatedPCE_eq_sum`,
  `Papers.«arxiv-2211.13420».pceCoeff_truncatedPCE_eq_sum_rotatedPCE`,
  `Papers.«arxiv-2211.13420».norm_rotatedPCE`,
  `Papers.«arxiv-2211.13420».tsum_pceCoeff_rotatedPCE_sq`,
  `Papers.«arxiv-2211.13420».sum_pceCoeff_rotatedPCE_sq`.
* `Papers.«arxiv-2211.13420».basisAdaptation_pythagorean_witness`.

## Source correspondence

From `PPA.tex` (Section 2.2.1, lines 239–269):

* Lines 243–248: `mul_transpose_eq_one_iff_dotProduct`, `mul_transpose_eq_one_iff_orthonormal`,
  `measurePreserving_mulVec_gaussian`, `hasLaw_mulVec_of_rowOrthonormal`,
  `transpose_mul_self_eq_one`, `mulVec_comp_transpose_mulVec`, `transpose_mulVec_comp_mulVec`.
* Lines 249–253 and `\label{eq:PCEadapt}`: `rotatedL2Equiv`, `rotatedPCE`,
  `rotatedL2Equiv_truncatedPCE`, `rotatedPCE_truncatedPCE`, `map_pceSubmodule_rotatedL2Equiv`.
* Lines 254–261: `pceCoeff_rotatedPCE_eq_inner`, `pceCoeff_rotatedPCE_eq_integral`,
  `rotatedNormHermiteFun`, `rotatedHermiteBasis`, `rotatedHilbertBasis`,
  `rotatedHermiteBasis_mem_pceSubmodule`.
* Lines 262–268 and `\label{eq:coeff_transfer}`: `hasSum_pceCoeff_rotatedPCE`,
  `tsum_pceCoeff_rotatedPCE`, `hasSum_pceCoeff_eq_rotatedPCE`, `tsum_pceCoeff_eq_rotatedPCE`,
  `pceCoeff_rotatedPCE_eq_sum`, `pceCoeff_eq_sum_rotatedPCE`,
  `pceCoeff_rotatedPCE_eq_sum_of_mem`, `pceCoeff_eq_sum_rotatedPCE_of_mem`,
  `norm_rotatedPCE`, `tsum_pceCoeff_rotatedPCE_sq`, `sum_pceCoeff_rotatedPCE_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Orthogonal Projections and Gaussian Rotational Invariance -/

section MatrixAndGaussian

private lemma continuous_mulVec {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) :
    Continuous (A *ᵥ ·) := by
  have heq : (fun x : Fin d → ℝ ↦ A *ᵥ x) = fun x i ↦ ∑ j : Fin d, A i j * x j := rfl
  rw [heq]
  exact continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

/-- A matrix `A : Matrix (Fin r) (Fin d) ℝ` satisfies `A * Aᵀ = 1` if and only if its rows are
pairwise orthonormal with respect to the Euclidean dot product. -/
theorem mul_transpose_eq_one_iff_dotProduct {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) :
    A * Aᵀ = 1 ↔ ∀ i j : Fin r, A i ⬝ᵥ A j = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij
  · intro h
    ext i j
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using h i j

/-- A matrix `A : Matrix (Fin r) (Fin d) ℝ` satisfies `A * Aᵀ = 1` if and only if its rows,
viewed in `EuclideanSpace ℝ (Fin d)`, form an orthonormal family. -/
theorem mul_transpose_eq_one_iff_orthonormal {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) :
    A * Aᵀ = 1 ↔ Orthonormal ℝ (fun i : Fin r ↦ WithLp.toLp 2 (A i)) := by
  rw [orthonormal_iff_ite, mul_transpose_eq_one_iff_dotProduct]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have hij := h i j
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hij
  · have hij := h i j
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hij

/-- Equivalence between Euclidean dot-product row orthonormality and `Orthonormal` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem dotProduct_eq_ite_iff_orthonormal {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) :
    (∀ i j : Fin r, A i ⬝ᵥ A j = if i = j then 1 else 0) ↔
      Orthonormal ℝ (fun i : Fin r ↦ WithLp.toLp 2 (A i)) :=
  (mul_transpose_eq_one_iff_dotProduct A).symm.trans (mul_transpose_eq_one_iff_orthonormal A)

/-- **Gaussian rotational and projection invariance**: if `A : Matrix (Fin r) (Fin d) ℝ` has
orthonormal rows (`A * Aᵀ = 1`), then `x ↦ A *ᵥ x` pushes the standard product Gaussian `γ[Fin d]`
forward to `γ[Fin r]`. -/
theorem measurePreserving_mulVec_gaussian {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) :
    MeasurePreserving (A *ᵥ ·) γ[Fin d] γ[Fin r] := by
  have hmeas : Measurable (A *ᵥ ·) := (continuous_mulVec A).measurable
  refine ⟨hmeas, ?_⟩
  have hmap_aff :=
    TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one A (0 : EuclideanSpace ℝ (Fin r))
  have hcov : A * (1 : Matrix (Fin d) (Fin d) ℝ) * Aᵀ = 1 := by
    simpa only [Matrix.mul_one] using hA
  have hmean : A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin d)) + 0 = 0 := by simp
  rw [hcov, hmean] at hmap_aff
  have hcomp_lin :
      (A *ᵥ ·) = WithLp.ofLp ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + 0) ∘
        WithLp.toLp 2 := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hpi_d : γ[Fin d].map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp
  have hpi_r : γ[Fin r].map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp
  have hmeas_toLp_d : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    fun_prop
  have hmeas_toLp_r : Measurable (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r)) := by
    fun_prop
  have hmeas_ofLp_r : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin r) → (Fin r → ℝ)) := by
    fun_prop
  have hmeas_aff :
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + (0 : _)) := by
    fun_prop
  rw [hcomp_lin, ← Measure.map_map hmeas_ofLp_r (hmeas_aff.comp hmeas_toLp_d),
    ← Measure.map_map hmeas_aff hmeas_toLp_d, hpi_d, hmap_aff, ← hpi_r,
    Measure.map_map hmeas_ofLp_r hmeas_toLp_r]
  have hid : (WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r))) = id :=
    rfl
  rw [hid, Measure.map_id]

/-- Any random vector `ξ` distributed as `γ[Fin d]` transforms under a row-orthonormal matrix
`A : Matrix (Fin r) (Fin d) ℝ` (`A * Aᵀ = 1`) into a standard Gaussian vector `A *ᵥ ξ` with law
`γ[Fin r]`. -/
theorem hasLaw_mulVec_of_rowOrthonormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r d : ℕ} {ξ : Ω → Fin d → ℝ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hA : A * Aᵀ = 1) :
    ProbabilityTheory.HasLaw (fun ω ↦ A *ᵥ ξ ω) γ[Fin r] P :=
  (measurePreserving_mulVec_gaussian hA).fun_comp_hasLaw hξ

/-- Isometric $L^2$ pullback along a row-orthonormal linear projection `x ↦ A *ᵥ x`. -/
def rowOrthonormalL2Isometry {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    Lp ℝ 2 γ[Fin r] →ₗᵢ[ℝ] Lp ℝ 2 γ[Fin d] :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (A *ᵥ ·) (measurePreserving_mulVec_gaussian hA)

/-- Definitional expansion of `rowOrthonormalL2Isometry`. -/
lemma rowOrthonormalL2Isometry_def {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    rowOrthonormalL2Isometry hA =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (A *ᵥ ·)
        (measurePreserving_mulVec_gaussian hA) := rfl

/-- Almost-everywhere evaluation of `rowOrthonormalL2Isometry`: pulling back `f` acts by
precomposition with `x ↦ A *ᵥ x`. -/
theorem coeFn_rowOrthonormalL2Isometry {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (f : Lp ℝ 2 γ[Fin r]) :
    ⇑(rowOrthonormalL2Isometry hA f) =ᵐ[γ[Fin d]] fun x ↦ f (A *ᵥ x) := by
  rw [rowOrthonormalL2Isometry_def, MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  exact MeasureTheory.Lp.coeFn_compMeasurePreserving f (measurePreserving_mulVec_gaussian hA)

/-- For a square matrix `A : Matrix (Fin d) (Fin d) ℝ`, right-orthogonality `A * Aᵀ = 1` implies
left-orthogonality `Aᵀ * A = 1`. -/
theorem transpose_mul_self_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    Aᵀ * A = 1 :=
  mul_eq_one_comm.mp hA

/-- Transpose-orthogonal identity `Aᵀ * Aᵀᵀ = 1` matching `measurePreserving_mulVec_gaussian`
for the transpose matrix `Aᵀ`. -/
theorem transpose_mul_transpose_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) : Aᵀ * Aᵀᵀ = 1 := by
  simpa only [Matrix.transpose_transpose] using transpose_mul_self_eq_one hA

/-- Right-inverse identity `(A *ᵥ ·) ∘ (Aᵀ *ᵥ ·) = id` for square orthogonal `A`. -/
theorem mulVec_comp_transpose_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    (A *ᵥ ·) ∘ (Aᵀ *ᵥ ·) = id := by
  ext x i
  simp [Matrix.mulVec_mulVec, hA]

/-- Left-inverse identity `(Aᵀ *ᵥ ·) ∘ (A *ᵥ ·) = id` for square orthogonal `A`. -/
theorem transpose_mulVec_comp_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    (Aᵀ *ᵥ ·) ∘ (A *ᵥ ·) = id := by
  ext x i
  simp [Matrix.mulVec_mulVec, transpose_mul_self_eq_one hA]

end MatrixAndGaussian

/-! ### 2. Unitary Rotation Equivalence, Rotated Hermite Basis, and Subspace Invariance -/

section RotatedBasisAndSubspace

/-- Unitary $L^2(\gamma^d)$ equivalence induced by an orthogonal rotation `A : Matrix (Fin d)
(Fin d) ℝ` with `A * Aᵀ = 1`. The forward map pulls back by `x ↦ A *ᵥ x` (`f ↦ f ∘ (A *ᵥ ·)`),
while `.symm` pulls back by `η ↦ Aᵀ *ᵥ η` (`Y ↦ Y ∘ (Aᵀ *ᵥ ·)`). -/
def rotatedL2Equiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    Lp ℝ 2 γ[Fin d] ≃ₗᵢ[ℝ] Lp ℝ 2 γ[Fin d] :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_mulVec_gaussian hA)
    (measurePreserving_mulVec_gaussian (transpose_mul_transpose_eq_one hA))
    (Filter.EventuallyEq.of_eq (mulVec_comp_transpose_mulVec hA))

/-- Definitional expansion of `rotatedL2Equiv`. -/
lemma rotatedL2Equiv_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    rotatedL2Equiv hA = MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℝ
      (measurePreserving_mulVec_gaussian hA)
      (measurePreserving_mulVec_gaussian (transpose_mul_transpose_eq_one hA))
      (Filter.EventuallyEq.of_eq (mulVec_comp_transpose_mulVec hA)) := rfl

/-- The underlying linear isometry of `rotatedL2Equiv hA` is `rowOrthonormalL2Isometry hA`. -/
theorem rotatedL2Equiv_toLinearIsometry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    (rotatedL2Equiv hA).toLinearIsometry = rowOrthonormalL2Isometry hA := by
  refine LinearIsometry.ext fun f ↦ ?_
  rw [LinearIsometryEquiv.coe_toLinearIsometry, rotatedL2Equiv_def,
    MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply, rowOrthonormalL2Isometry_def,
    MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]

/-- Almost-everywhere evaluation of `rotatedL2Equiv hA`: precomposition by `x ↦ A *ᵥ x`. -/
theorem coeFn_rotatedL2Equiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (f : Lp ℝ 2 γ[Fin d]) :
    ⇑(rotatedL2Equiv hA f) =ᵐ[γ[Fin d]] fun x ↦ f (A *ᵥ x) := by
  rw [rotatedL2Equiv_def]
  exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Almost-everywhere evaluation of `(rotatedL2Equiv hA).symm`: precomposition by
`η ↦ Aᵀ *ᵥ η`. -/
theorem coeFn_rotatedL2Equiv_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (f : Lp ℝ 2 γ[Fin d]) :
    ⇑((rotatedL2Equiv hA).symm f) =ᵐ[γ[Fin d]] fun η ↦ f (Aᵀ *ᵥ η) := by
  rw [rotatedL2Equiv_def]
  exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ f

/-- The inverse of `rotatedL2Equiv hA` equals `rotatedL2Equiv` for the transpose matrix `Aᵀ`. -/
theorem rotatedL2Equiv_symm_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    (rotatedL2Equiv hA).symm = rotatedL2Equiv (transpose_mul_transpose_eq_one hA) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [rotatedL2Equiv_def, MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_symm_apply,
    rotatedL2Equiv_def, MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- Rotated QoI representation $Y^{\bm{A}}(\eta) = Y(\bm{A}^{\mathsf{T}} \eta)$ in $L^2(\gamma^d)$
so that $Y(\xi) = Y^{\bm{A}}(\bm{A}\xi)$. -/
def rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) : Lp ℝ 2 γ[Fin d] :=
  (rotatedL2Equiv hA).symm Y

/-- Definitional expansion of `rotatedPCE`. -/
lemma rotatedPCE_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedPCE hA Y = (rotatedL2Equiv hA).symm Y := rfl

/-- `rotatedPCE hA Y` coincides with applying `rotatedL2Equiv` for `Aᵀ` to `Y`. -/
theorem rotatedPCE_eq_rotatedL2Equiv_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedPCE hA Y = rotatedL2Equiv (transpose_mul_transpose_eq_one hA) Y := by
  rw [rotatedPCE_def, rotatedL2Equiv_symm_eq]

/-- Pulling back `rotatedPCE hA Y` by `A *ᵥ ·` recovers `Y`. -/
@[simp]
theorem rotatedL2Equiv_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedL2Equiv hA (rotatedPCE hA Y) = Y := by
  rw [rotatedPCE_def, LinearIsometryEquiv.apply_symm_apply]

/-- Applying `rotatedPCE hA` after `rotatedL2Equiv hA` recovers the argument. -/
@[simp]
theorem rotatedPCE_rotatedL2Equiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedPCE hA (rotatedL2Equiv hA Y) = Y := by
  rw [rotatedPCE_def, LinearIsometryEquiv.symm_apply_apply]

/-- Almost-everywhere pointwise representative of `rotatedPCE hA Y`:
$Y^{\bm{A}}(\eta) = Y(\bm{A}^{\mathsf{T}} \eta)$. -/
theorem coeFn_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    ⇑(rotatedPCE hA Y) =ᵐ[γ[Fin d]] fun η ↦ Y (Aᵀ *ᵥ η) := by
  rw [rotatedPCE_def]
  exact coeFn_rotatedL2Equiv_symm hA Y

/-- Rotated normalized multivariate Hermite function
$\psi_{\alpha}^{\bm{A}}(\xi) = \psi_{\alpha}(\bm{A}\xi)$. -/
def rotatedNormHermiteFun {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (α : Fin r → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  normHermiteFun α (A *ᵥ x)

/-- Definitional expansion of `rotatedNormHermiteFun A α`. -/
lemma rotatedNormHermiteFun_def {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (α : Fin r → ℕ) :
    rotatedNormHermiteFun A α = fun x ↦ normHermiteFun α (A *ᵥ x) := rfl

/-- Pointwise evaluation of `rotatedNormHermiteFun`. -/
@[simp, grind =]
lemma rotatedNormHermiteFun_apply {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (α : Fin r → ℕ)
    (x : Fin d → ℝ) :
    rotatedNormHermiteFun A α x = normHermiteFun α (A *ᵥ x) := rfl

/-- Continuity of `rotatedNormHermiteFun A α`. -/
theorem continuous_rotatedNormHermiteFun {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (α : Fin r → ℕ) : Continuous (rotatedNormHermiteFun A α) := by
  rw [rotatedNormHermiteFun_def]
  exact (continuous_normHermiteFun α).comp (continuous_mulVec A)

/-- Pulling back a Hermite basis function along `rowOrthonormalL2Isometry hA` yields
`rotatedNormHermiteFun A α` almost everywhere. -/
theorem coeFn_rowOrthonormalL2Isometry_hermite {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (α : Fin r → ℕ) :
    ⇑(rowOrthonormalL2Isometry hA (TauCeti.gaussianHermitePiBasis ℝ (Fin r) α)) =ᵐ[γ[Fin d]]
      rotatedNormHermiteFun A α := by
  have hmp := measurePreserving_mulVec_gaussian hA
  refine (coeFn_rowOrthonormalL2Isometry hA _).trans ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_gaussianHermitePiBasis_eq_normHermiteFun α)] with x hx
  simpa only [Function.comp_apply, rotatedNormHermiteFun_apply] using hx

/-- Every rotated normalized Hermite function `rotatedNormHermiteFun A α` belongs to $L^2(\gamma^d)$
when `A * Aᵀ = 1`. -/
theorem memLp_rotatedNormHermiteFun {r d : ℕ} {A : Matrix (Fin r) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin r → ℕ) :
    MemLp (rotatedNormHermiteFun A α) 2 γ[Fin d] :=
  (Lp.memLp (rowOrthonormalL2Isometry hA (TauCeti.gaussianHermitePiBasis ℝ (Fin r) α))).ae_eq
    (coeFn_rowOrthonormalL2Isometry_hermite hA α)

/-- Rotated normalized Hermite basis element $\psi_{\alpha}^{\bm{A}}$ in $L^2(\gamma^d)$. -/
def rotatedHermiteBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin d → ℕ) : Lp ℝ 2 γ[Fin d] :=
  rotatedL2Equiv hA (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)

/-- Definitional expansion of `rotatedHermiteBasis`. -/
lemma rotatedHermiteBasis_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin d → ℕ) :
    rotatedHermiteBasis hA α = rotatedL2Equiv hA (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) := rfl

/-- Almost-everywhere identification of `rotatedHermiteBasis hA α` with
`rotatedNormHermiteFun A α`. -/
theorem coeFn_rotatedHermiteBasis_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin d → ℕ) :
    ⇑(rotatedHermiteBasis hA α) =ᵐ[γ[Fin d]] rotatedNormHermiteFun A α := by
  rw [rotatedHermiteBasis_def, ← LinearIsometryEquiv.coe_toLinearIsometry,
    rotatedL2Equiv_toLinearIsometry]
  exact coeFn_rowOrthonormalL2Isometry_hermite hA α

/-- The `Lp` class of `rotatedNormHermiteFun A α` equals `rotatedHermiteBasis hA α`. -/
theorem toLp_rotatedNormHermiteFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin d → ℕ) :
    (memLp_rotatedNormHermiteFun hA α).toLp (rotatedNormHermiteFun A α) =
      rotatedHermiteBasis hA α :=
  Lp.ext ((memLp_rotatedNormHermiteFun hA α).coeFn_toLp.trans
    (coeFn_rotatedHermiteBasis_eq hA α).symm)

/-- Orthonormality of the rotated Hermite family `{ψ_α^A}` in $L^2(\gamma^d)$. -/
theorem orthonormal_rotatedHermiteBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    Orthonormal ℝ (rotatedHermiteBasis hA) := by
  have heq : rotatedHermiteBasis hA =
      (rotatedL2Equiv hA).toLinearIsometry ∘ TauCeti.gaussianHermitePiBasis ℝ (Fin d) := by
    ext α
    rfl
  rw [heq]
  exact (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal.comp_linearIsometry
    (rotatedL2Equiv hA).toLinearIsometry

/-- Integral orthonormality of the rotated normalized Hermite functions under $\gamma^d$. -/
theorem integral_rotatedNormHermiteFun_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (α β : Fin d → ℕ) :
    ∫ x : Fin d → ℝ, rotatedNormHermiteFun A α x * rotatedNormHermiteFun A β x ∂γ[Fin d] =
      if α = β then 1 else 0 := by
  have hint : ∫ x : Fin d → ℝ, rotatedNormHermiteFun A α x * rotatedNormHermiteFun A β x ∂γ[Fin d] =
      inner ℝ (rotatedHermiteBasis hA α) (rotatedHermiteBasis hA β) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_rotatedHermiteBasis_eq hA α,
      coeFn_rotatedHermiteBasis_eq hA β] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint, orthonormal_iff_ite.mp (orthonormal_rotatedHermiteBasis hA) α β]

/-- Complete Hilbert basis of $L^2(\gamma^d)$ consisting of the rotated Hermite basis vectors
$\{\psi_{\alpha}^{\bm{A}} : \alpha \in \mathcal{J}_d\}$. -/
def rotatedHilbertBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 γ[Fin d]) :=
  (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).mapₗᵢ (rotatedL2Equiv hA)

/-- Definitional expansion of `rotatedHilbertBasis`. -/
lemma rotatedHilbertBasis_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    rotatedHilbertBasis hA =
      (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).mapₗᵢ (rotatedL2Equiv hA) := rfl

/-- Pointwise evaluation of `rotatedHilbertBasis hA` equals `rotatedHermiteBasis hA`. -/
@[simp]
theorem rotatedHilbertBasis_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (α : Fin d → ℕ) :
    rotatedHilbertBasis hA α = rotatedHermiteBasis hA α := by
  rw [rotatedHilbertBasis_def, HilbertBasis.mapₗᵢ_apply, rotatedHermiteBasis_def]

/-- Coercion of `rotatedHilbertBasis hA` as a function equals `rotatedHermiteBasis hA`. -/
@[simp]
theorem coe_rotatedHilbertBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1) :
    ⇑(rotatedHilbertBasis hA) = rotatedHermiteBasis hA :=
  funext (rotatedHilbertBasis_apply hA)

/-- The coordinates of `Y` in `rotatedHilbertBasis hA` are the PCE coefficients of
`rotatedPCE hA Y`. -/
theorem rotatedHilbertBasis_repr_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    (rotatedHilbertBasis hA).repr Y α = pceCoeff (rotatedPCE hA Y) α := by
  rw [rotatedHilbertBasis_def, HilbertBasis.repr_mapₗᵢ, LinearIsometryEquiv.trans_apply,
    ← rotatedPCE_def, pceCoeff_def]

/-- Every rotated normalized Hermite basis element $\psi_{\alpha}^{\bm{A}}$ with
$\alpha \in \mathcal{J}_{d,p}$ belongs to the original order-$p$ PCE subspace `pceSubmodule d p`. -/
theorem rotatedHermiteBasis_mem_pceSubmodule {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d p) :
    rotatedHermiteBasis hA α ∈ pceSubmodule d p := by
  let linForms : Fin d → MvPolynomial (Fin d) ℝ :=
    fun i ↦ ∑ j : Fin d, MvPolynomial.C (A i j) * MvPolynomial.X j
  have hdeg_lin : ∀ i : Fin d, (linForms i).totalDegree ≤ 1 := fun i ↦ by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    calc
      (MvPolynomial.C (A i j) * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C (A i j)).totalDegree + (MvPolynomial.X j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp
      _ = 1 := rfl
  let qrot : MvPolynomial (Fin d) ℝ := MvPolynomial.aeval linForms (hermiteMvPoly α)
  have hqrot_mem : qrot ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
    MvPolynomial.aeval_mem_restrictTotalDegree hdeg_lin (hermiteMvPoly_mem_restrictTotalDegree hα)
  have hqrot_deg : qrot.totalDegree ≤ p := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hqrot_mem
  have hmem_lp : (memLp_eval_mvPoly qrot).toLp (fun x ↦ MvPolynomial.eval x qrot) ∈
      pceSubmodule d p :=
    eval_mvPoly_mem_pceSubmodule_of_totalDegree_le hqrot_deg
  have heval_rot : ∀ x : Fin d → ℝ,
      MvPolynomial.eval x qrot = MvPolynomial.eval (A *ᵥ x) (hermiteMvPoly α) := fun x ↦ by
    have hcomp : MvPolynomial.aeval x qrot =
        MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval x (linForms i)) (hermiteMvPoly α) :=
      MvPolynomial.comp_aeval_apply (f := linForms) (MvPolynomial.aeval x) (hermiteMvPoly α)
    rw [MvPolynomial.aeval_eq_eval] at hcomp
    rw [hcomp]
    refine congrArg (fun v ↦ MvPolynomial.eval v (hermiteMvPoly α)) (funext fun i ↦ ?_)
    simp [linForms, Matrix.mulVec, dotProduct]
  let cα : ℝ := Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ))
  have hbasis_eq : rotatedHermiteBasis hA α =
      cα⁻¹ • (memLp_eval_mvPoly qrot).toLp (fun x ↦ MvPolynomial.eval x qrot) := by
    apply Lp.ext
    filter_upwards [coeFn_rotatedHermiteBasis_eq hA α,
      Lp.coeFn_smul cα⁻¹ ((memLp_eval_mvPoly qrot).toLp (fun x ↦ MvPolynomial.eval x qrot)),
      (memLp_eval_mvPoly qrot).coeFn_toLp] with x hx hsm hq
    rw [hx, hsm, Pi.smul_apply, smul_eq_mul, hq, heval_rot x, rotatedNormHermiteFun_apply,
      normHermiteFun_eq_eval_hermiteMvPoly_div]
    dsimp only [cα]
    rw [div_eq_inv_mul]
  rw [hbasis_eq]
  exact Submodule.smul_mem _ _ hmem_lp

/-- The unitary rotation `rotatedL2Equiv hA` maps the order-$p$ PCE subspace `pceSubmodule d p`
onto itself. -/
theorem map_pceSubmodule_rotatedL2Equiv {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) :
    Submodule.map (rotatedL2Equiv hA).toLinearMap (pceSubmodule d p) = pceSubmodule d p := by
  have hle : ∀ {B : Matrix (Fin d) (Fin d) ℝ} (hB : B * Bᵀ = 1),
      Submodule.map (rotatedL2Equiv hB).toLinearMap (pceSubmodule d p) ≤ pceSubmodule d p := by
    intro B hB
    rw [pceSubmodule_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact rotatedHermiteBasis_mem_pceSubmodule hB hα
  refine le_antisymm (hle hA) ?_
  intro Y hY
  have hsymm_mem : (rotatedL2Equiv hA).symm Y ∈ pceSubmodule d p := by
    rw [rotatedL2Equiv_symm_eq]
    exact hle (transpose_mul_transpose_eq_one hA) (Submodule.mem_map_of_mem hY)
  exact ⟨(rotatedL2Equiv hA).symm Y, hsymm_mem,
    (rotatedL2Equiv hA).apply_symm_apply Y⟩

/-- Membership in `pceSubmodule d p` is invariant under `rotatedL2Equiv hA`. -/
@[simp]
theorem rotatedL2Equiv_mem_pceSubmodule_iff {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) {Y : Lp ℝ 2 γ[Fin d]} :
    rotatedL2Equiv hA Y ∈ pceSubmodule d p ↔ Y ∈ pceSubmodule d p := by
  constructor
  · intro hmem
    have hinv : (rotatedL2Equiv hA).symm (rotatedL2Equiv hA Y) ∈
        Submodule.map (rotatedL2Equiv hA).symm.toLinearMap (pceSubmodule d p) :=
      Submodule.mem_map_of_mem hmem
    rw [LinearIsometryEquiv.symm_apply_apply, rotatedL2Equiv_symm_eq] at hinv
    rwa [map_pceSubmodule_rotatedL2Equiv (transpose_mul_transpose_eq_one hA)] at hinv
  · intro hmem
    rw [← map_pceSubmodule_rotatedL2Equiv hA]
    exact Submodule.mem_map_of_mem hmem

/-- Membership in `pceSubmodule d p` is invariant under `rotatedPCE hA`: a QoI is an order-$p$
polynomial chaos in `ξ` if and only if $Y^{\bm{A}}$ is an order-$p$ polynomial chaos in `η`. -/
@[simp]
theorem rotatedPCE_mem_pceSubmodule_iff {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) {Y : Lp ℝ 2 γ[Fin d]} :
    rotatedPCE hA Y ∈ pceSubmodule d p ↔ Y ∈ pceSubmodule d p := by
  rw [rotatedPCE_eq_rotatedL2Equiv_transpose]
  exact rotatedL2Equiv_mem_pceSubmodule_iff (transpose_mul_transpose_eq_one hA)

/-- Exact commutation of `rotatedL2Equiv hA` with the order-$p$ orthogonal PCE truncation
`truncatedPCE p`. -/
theorem rotatedL2Equiv_truncatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedL2Equiv hA (truncatedPCE p Y) = truncatedPCE p (rotatedL2Equiv hA Y) := by
  rw [truncatedPCE_eq_starProjection, truncatedPCE_eq_starProjection]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← truncatedPCE_eq_starProjection]
    exact (rotatedL2Equiv_mem_pceSubmodule_iff hA).mpr (truncatedPCE_mem_pceSubmodule p Y)
  · have hsymm : (rotatedL2Equiv hA).symm w ∈ pceSubmodule d p := by
      rw [rotatedL2Equiv_symm_eq]
      exact (rotatedL2Equiv_mem_pceSubmodule_iff (transpose_mul_transpose_eq_one hA)).mpr hw
    have horth := Submodule.starProjection_inner_eq_zero Y _ hsymm
    have hsub : rotatedL2Equiv hA Y - rotatedL2Equiv hA ((pceSubmodule d p).starProjection Y) =
        rotatedL2Equiv hA (Y - (pceSubmodule d p).starProjection Y) :=
      (map_sub _ _ _).symm
    rw [hsub, ← (rotatedL2Equiv hA).apply_symm_apply w, (rotatedL2Equiv hA).inner_map_map]
    exact horth

/-- Exact commutation of `rotatedPCE hA` with the order-$p$ truncation `truncatedPCE p`:
$(\widehat{Y}_p)^{\bm{A}} = \widehat{(Y^{\bm{A}})}_p$. -/
theorem rotatedPCE_truncatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    rotatedPCE hA (truncatedPCE p Y) = truncatedPCE p (rotatedPCE hA Y) := by
  simp_rw [rotatedPCE_eq_rotatedL2Equiv_transpose]
  exact rotatedL2Equiv_truncatedPCE (transpose_mul_transpose_eq_one hA) p Y

end RotatedBasisAndSubspace

/-! ### 3. Exact Coefficient Transfer and Parseval Invariance -/

section CoefficientTransfer

/-- The $\alpha$-th PCE coefficient of the rotated representation $Y^{\bm{A}}$ equals the inner
product $\langle Y, \psi_{\alpha}^{\bm{A}} \rangle$ in $L^2(\gamma^d)$. -/
theorem pceCoeff_rotatedPCE_eq_inner {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (rotatedPCE hA Y) α = inner ℝ Y (rotatedHermiteBasis hA α) := by
  rw [pceCoeff_eq_inner, rotatedPCE_def, rotatedHermiteBasis_def,
    ← (rotatedL2Equiv hA).apply_symm_apply Y, (rotatedL2Equiv hA).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]

/-- Integral formula $Y_{\alpha}^{\bm{A}} = \int_{\mathbb{R}^d} \psi_{\alpha}(\bm{A}x)\,Y(x)\,
d\gamma^d(x)$ for the rotated PCE coefficients. -/
theorem pceCoeff_rotatedPCE_eq_integral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (rotatedPCE hA Y) α =
      ∫ x : Fin d → ℝ, rotatedNormHermiteFun A α x * Y x ∂γ[Fin d] := by
  rw [pceCoeff_rotatedPCE_eq_inner, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rotatedHermiteBasis_eq hA α] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unconditional $L^2(\gamma^d)$ expansion of $Y$ in the rotated Hermite basis:
$Y = \sum_{\alpha \in \mathcal{J}_d} Y_{\alpha}^{\bm{A}} \psi_{\alpha}^{\bm{A}}$. -/
theorem hasSum_pceCoeff_rotatedPCE_smul_basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) :
    HasSum (fun α : Fin d → ℕ ↦ pceCoeff (rotatedPCE hA Y) α • rotatedHermiteBasis hA α) Y := by
  simpa only [rotatedHilbertBasis_repr_apply, rotatedHilbertBasis_apply] using
    (rotatedHilbertBasis hA).hasSum_repr Y

/-- Unconditional forward coefficient-transfer series for any $Y \in L^2(\gamma^d)$:
$Y_{\alpha}^{\bm{A}} = \sum_{\beta \in \mathcal{J}_d} Y_{\beta}
\langle \psi_{\beta}, \psi_{\alpha}^{\bm{A}} \rangle$. -/
theorem hasSum_pceCoeff_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    HasSum (fun β : Fin d → ℕ ↦
        pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β)
          (rotatedHermiteBasis hA α))
      (pceCoeff (rotatedPCE hA Y) α) := by
  simpa only [← pceCoeff_eq_inner, ← pceCoeff_rotatedPCE_eq_inner] using
    (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).hasSum_inner_mul_inner Y (rotatedHermiteBasis hA α)

/-- Unconditional `tsum` form of the forward coefficient transfer. -/
theorem tsum_pceCoeff_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (rotatedPCE hA Y) α =
      ∑' β : Fin d → ℕ,
        pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β)
          (rotatedHermiteBasis hA α) :=
  (hasSum_pceCoeff_rotatedPCE hA Y α).tsum_eq.symm

/-- Unconditional backward coefficient-transfer series for any $Y \in L^2(\gamma^d)$:
$Y_{\alpha} = \sum_{\beta \in \mathcal{J}_d} Y_{\beta}^{\bm{A}}
\langle \psi_{\beta}^{\bm{A}}, \psi_{\alpha} \rangle$. -/
theorem hasSum_pceCoeff_eq_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    HasSum (fun β : Fin d → ℕ ↦
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α))
      (pceCoeff Y α) := by
  simpa only [rotatedHilbertBasis_apply, ← pceCoeff_rotatedPCE_eq_inner, ← pceCoeff_eq_inner] using
    (rotatedHilbertBasis hA).hasSum_inner_mul_inner Y (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)

/-- Unconditional `tsum` form of the backward coefficient transfer. -/
theorem tsum_pceCoeff_eq_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α =
      ∑' β : Fin d → ℕ,
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) :=
  (hasSum_pceCoeff_eq_rotatedPCE hA Y α).tsum_eq.symm

/-- Finite-sum forward coefficient transfer when $Y \in \mathrm{pceSubmodule}\,d\,p$:
$Y_{\alpha}^{\bm{A}} = \sum_{\beta \in \mathcal{J}_{d,p}} Y_{\beta}
\langle \psi_{\beta}, \psi_{\alpha}^{\bm{A}} \rangle$ for all $\alpha$. -/
theorem pceCoeff_rotatedPCE_eq_sum {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    {Y : Lp ℝ 2 γ[Fin d]} (hY : Y ∈ pceSubmodule d p) (α : Fin d → ℕ) :
    pceCoeff (rotatedPCE hA Y) α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β)
          (rotatedHermiteBasis hA α) := by
  have htrunc : truncatedPCE p Y = Y := by
    rw [truncatedPCE_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hY
  rw [pceCoeff_rotatedPCE_eq_inner]
  conv_lhs => rw [← htrunc, truncatedPCE_eq_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [real_inner_smul_left]

/-- Finite-sum backward coefficient transfer when $Y \in \mathrm{pceSubmodule}\,d\,p$:
$Y_{\alpha} = \sum_{\beta \in \mathcal{J}_{d,p}} Y_{\beta}^{\bm{A}}
\langle \psi_{\beta}^{\bm{A}}, \psi_{\alpha} \rangle$ for all $\alpha$. -/
theorem pceCoeff_eq_sum_rotatedPCE {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    {Y : Lp ℝ 2 γ[Fin d]} (hY : Y ∈ pceSubmodule d p) (α : Fin d → ℕ) :
    pceCoeff Y α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) := by
  have hrot_mem : rotatedPCE hA Y ∈ pceSubmodule d p :=
    (rotatedPCE_mem_pceSubmodule_iff hA).mpr hY
  have htrunc : truncatedPCE p (rotatedPCE hA Y) = rotatedPCE hA Y := by
    rw [truncatedPCE_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hrot_mem
  have hY_expand :
      Y = ∑ β ∈ pceIndexSet d p, pceCoeff (rotatedPCE hA Y) β • rotatedHermiteBasis hA β := by
    have hsum := congrArg (rotatedL2Equiv hA) (htrunc.symm.trans (truncatedPCE_eq_sum p _))
    simpa only [rotatedL2Equiv_rotatedPCE, map_sum, map_smul, rotatedHermiteBasis_def] using hsum
  rw [pceCoeff_eq_inner]
  conv_lhs => rw [hY_expand]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [real_inner_smul_left]

/-- Unconditional finite-sum forward coefficient transfer for any $Y \in L^2(\gamma^d)$ and any
multi-index $\alpha \in \mathcal{J}_{d,p}$. -/
theorem pceCoeff_rotatedPCE_eq_sum_of_mem {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d p) :
    pceCoeff (rotatedPCE hA Y) α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β)
          (rotatedHermiteBasis hA α) := by
  have h1 : pceCoeff (rotatedPCE hA Y) α = pceCoeff (truncatedPCE p (rotatedPCE hA Y)) α := by
    rw [pceCoeff_truncatedPCE, ite_eq_left hα]
  rw [h1, ← rotatedPCE_truncatedPCE hA p Y,
    pceCoeff_rotatedPCE_eq_sum hA (truncatedPCE_mem_pceSubmodule p Y) α]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [pceCoeff_truncatedPCE, ite_eq_left hβ]

/-- Unconditional finite-sum backward coefficient transfer for any $Y \in L^2(\gamma^d)$ and any
multi-index $\alpha \in \mathcal{J}_{d,p}$. -/
theorem pceCoeff_eq_sum_rotatedPCE_of_mem {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) {α : Fin d → ℕ} (hα : α ∈ pceIndexSet d p) :
    pceCoeff Y α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) := by
  have h1 : pceCoeff Y α = pceCoeff (truncatedPCE p Y) α := by
    rw [pceCoeff_truncatedPCE, ite_eq_left hα]
  rw [h1, pceCoeff_eq_sum_rotatedPCE hA (truncatedPCE_mem_pceSubmodule p Y) α]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [rotatedPCE_truncatedPCE, pceCoeff_truncatedPCE, ite_eq_left hβ]

/-- Forward finite-sum coefficient transfer for the order-$p$ truncated PCE `truncatedPCE p Y`,
valid for every $\alpha : \mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem pceCoeff_rotatedPCE_truncatedPCE_eq_sum {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (rotatedPCE hA (truncatedPCE p Y)) α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β)
          (rotatedHermiteBasis hA α) := by
  rw [pceCoeff_rotatedPCE_eq_sum hA (truncatedPCE_mem_pceSubmodule p Y) α]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [pceCoeff_truncatedPCE, ite_eq_left hβ]

/-- Backward finite-sum coefficient transfer for the order-$p$ truncated PCE `truncatedPCE p Y`,
valid for every $\alpha : \mathrm{Fin}\,d \to \mathbb{N}$. -/
theorem pceCoeff_truncatedPCE_eq_sum_rotatedPCE {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A * Aᵀ = 1) (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (truncatedPCE p Y) α =
      ∑ β ∈ pceIndexSet d p,
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) := by
  rw [pceCoeff_eq_sum_rotatedPCE hA (truncatedPCE_mem_pceSubmodule p Y) α]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [rotatedPCE_truncatedPCE, pceCoeff_truncatedPCE, ite_eq_left hβ]

/-- Orthogonal rotation preserves the $L^2(\gamma^d)$ norm: $\|Y^{\bm{A}}\| = \|Y\|$. -/
@[simp]
theorem norm_rotatedPCE {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    ‖rotatedPCE hA Y‖ = ‖Y‖ := by
  rw [rotatedPCE_def, (rotatedL2Equiv hA).symm.norm_map]

/-- Full Parseval invariance under orthogonal rotation:
$\sum_{\alpha \in \mathcal{J}_d} (Y_{\alpha}^{\bm{A}})^2 =
\sum_{\alpha \in \mathcal{J}_d} Y_{\alpha}^2$. -/
theorem tsum_pceCoeff_rotatedPCE_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    ∑' α : Fin d → ℕ, pceCoeff (rotatedPCE hA Y) α ^ 2 =
      ∑' α : Fin d → ℕ, pceCoeff Y α ^ 2 := by
  rw [tsum_pceCoeff_sq, tsum_pceCoeff_sq, norm_rotatedPCE]

/-- Degree-$p$ truncated Parseval invariance under orthogonal rotation:
$\sum_{\alpha \in \mathcal{J}_{d,p}} (Y_{\alpha}^{\bm{A}})^2 =
\sum_{\alpha \in \mathcal{J}_{d,p}} Y_{\alpha}^2$. -/
theorem sum_pceCoeff_rotatedPCE_sq {d p : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A * Aᵀ = 1)
    (Y : Lp ℝ 2 γ[Fin d]) :
    ∑ α ∈ pceIndexSet d p, pceCoeff (rotatedPCE hA Y) α ^ 2 =
      ∑ α ∈ pceIndexSet d p, pceCoeff Y α ^ 2 := by
  rw [← norm_truncatedPCE_sq, ← rotatedPCE_truncatedPCE, norm_rotatedPCE, norm_truncatedPCE_sq]

end CoefficientTransfer

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 2` Pythagorean orthogonal rotation witness: for
$A = \frac{1}{5}\begin{pmatrix} 3 & 4 \\ -4 & 3 \end{pmatrix}$ and the linear QoI
$Y(\xi) = \xi_0 \in \mathrm{pceSubmodule}\,2\,1$, verifies $A A^{\mathsf{T}} = I_2$,
$Y_{e_0}^{\bm{A}} = 3/5$, $Y_{e_1}^{\bm{A}} = -4/5$, $Y_0^{\bm{A}} = 0$, and the exact
finite-sum coefficient-transfer identities. -/
theorem basisAdaptation_pythagorean_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, 4 / 5], ![-4 / 5, 3 / 5]]
    let e0 : Fin 2 → ℕ := ![1, 0]
    let e1 : Fin 2 → ℕ := ![0, 1]
    let Y : Lp ℝ 2 γ[Fin 2] := TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e0
    ∃ hA : A * Aᵀ = 1,
      (⇑Y =ᵐ[γ[Fin 2]] fun x : Fin 2 → ℝ ↦ x 0) ∧
      Y ∈ pceSubmodule 2 1 ∧
      pceCoeff (rotatedPCE hA Y) e0 = 3 / 5 ∧
      pceCoeff (rotatedPCE hA Y) e1 = -4 / 5 ∧
      pceCoeff (rotatedPCE hA Y) 0 = 0 ∧
      (∀ α : Fin 2 → ℕ, pceCoeff (rotatedPCE hA Y) α =
        ∑ β ∈ pceIndexSet 2 1,
          pceCoeff Y β * inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) β)
            (rotatedHermiteBasis hA α)) ∧
      pceCoeff Y e0 = ∑ β ∈ pceIndexSet 2 1,
        pceCoeff (rotatedPCE hA Y) β *
          inner ℝ (rotatedHermiteBasis hA β) (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e0) := by
  intro A e0 e1 Y
  have hA : A * Aᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hY_ae : ⇑Y =ᵐ[γ[Fin 2]] fun x : Fin 2 → ℝ ↦ x 0 := by
    refine (coeFn_gaussianHermitePiBasis_eq_normHermiteFun e0).trans ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp [normHermiteFun_apply, Fin.prod_univ_two, e0]
  have he0_mem : e0 ∈ pceIndexSet 2 1 := by
    simp [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_two, e0]
  have he1_mem : e1 ∈ pceIndexSet 2 1 := by
    simp [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_two, e1]
  have hY_mem : Y ∈ pceSubmodule 2 1 := gaussianHermitePiBasis_mem_pceSubmodule he0_mem
  have he1_ae : ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e1) =ᵐ[γ[Fin 2]]
      fun x : Fin 2 → ℝ ↦ x 1 := by
    refine (coeFn_gaussianHermitePiBasis_eq_normHermiteFun e1).trans ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp [normHermiteFun_apply, Fin.prod_univ_two, e1]
  have hrot_eq : rotatedPCE hA Y =
      (3 / 5 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e0 +
        (-4 / 5 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e1 := by
    apply Lp.ext
    filter_upwards [coeFn_rotatedPCE hA Y,
      (measurePreserving_mulVec_gaussian
        (transpose_mul_transpose_eq_one hA)).quasiMeasurePreserving.ae_eq_comp hY_ae,
      Lp.coeFn_add ((3 / 5 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e0)
        ((-4 / 5 : ℝ) • TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e1),
      Lp.coeFn_smul (3 / 5 : ℝ) (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e0),
      Lp.coeFn_smul (-4 / 5 : ℝ) (TauCeti.gaussianHermitePiBasis ℝ (Fin 2) e1),
      hY_ae, he1_ae] with η hrot hcomp hadd hsm0 hsm1 hy0 hy1
    rw [hrot]
    have hcomp' : Y (Aᵀ *ᵥ η) = (Aᵀ *ᵥ η) 0 := hcomp
    rw [hcomp', hadd, Pi.add_apply, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hy0, hy1]
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcoeff : ∀ α : Fin 2 → ℕ, pceCoeff (rotatedPCE hA Y) α =
      (3 / 5 : ℝ) * (if α = e0 then 1 else 0) + (-4 / 5 : ℝ) * (if α = e1 then 1 else 0) :=
    fun α ↦ by
    rw [hrot_eq, pceCoeff_eq_inner, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal e0 α,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin 2)).orthonormal e1 α]
    simp only [eq_comm]
  have hne01 : e0 ≠ e1 := by
    intro h
    have h0 := congrFun h 0
    norm_num [e0, e1] at h0
  have hne0z : (0 : Fin 2 → ℕ) ≠ e0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [e0] at h0
  have hne1z : (0 : Fin 2 → ℕ) ≠ e1 := by
    intro h
    have h1 := congrFun h 1
    norm_num [e1] at h1
  refine ⟨hA, hY_ae, hY_mem, ?_, ?_, ?_,
    fun α ↦ pceCoeff_rotatedPCE_eq_sum hA hY_mem α,
    pceCoeff_eq_sum_rotatedPCE hA hY_mem e0⟩
  · rw [hcoeff e0, ite_eq_left rfl, ite_eq_right hne01]
    norm_num
  · rw [hcoeff e1, ite_eq_right hne01.symm, ite_eq_left rfl]
    norm_num
  · rw [hcoeff 0, ite_eq_right hne0z, ite_eq_right hne1z]
    norm_num

end Witness

end Papers.arxiv_2211_13420
