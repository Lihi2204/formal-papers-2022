module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon E. Choque-Rivero, Monika Winklmeier,
   "Explicit relation between two resolvent matrices of the truncated Hausdorff matrix moment
   problem", arXiv:2210.00374, https://arxiv.org/abs/2210.00374. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00374.BlockHankel
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive Matrix Measures and Orthogonal Matrix Polynomials on `[a, b]`

Measure-theoretic inner product, perturbed measures, and orthogonal matrix polynomial uniqueness
for `arXiv:2210.00374` (Section 1 and Section 2.3).

## Main declarations

- `Papers.arxiv_2210_00374.PosMatrixMeasure`: finite positive Borel matrix measure on `[a, b]`.
- `Papers.arxiv_2210_00374.sigmaSet`, `matrixInnerProd`, `measureMoment`: Borel evaluation,
  Stieltjes inner product `\langle P, Q \rangle_\sigma`, and moments `s_k^{[\sigma]}`.
- `Papers.arxiv_2210_00374.momentWeight`, `perturbedMeasure`: perturbed measures `\sigma_r`
  (`r = 1..4`) and moment correspondence with `momentSeq`.
- `Papers.arxiv_2210_00374.coeffRow`, `polyOfCoeffs`, `toMatrixPoly`, `padCoeffs`,
  `hankelInnerProd`, `orthogCoeffs`, `IsMonicMatrixPoly`, `orthogMatrixPoly_unique`,
  `orthogMatrixPoly_eq`, `orthogMatrixPoly_measure_unique`, `orthogMatrixPoly_measure_eq`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 1 (`L218–231`): `momentWeight`, `perturbedMeasure`, `measureMoment_perturbedMeasure`.
  - Section 2.3 (, , , Lemma L925–1012).

## Formalization Notes

- Lemma statement L927 writes `(-Y_k^*, I)` with `H_{k-1}^{-1}` omitted; the proof (L1011) gives
  `(-Y_\ell^* H_{\ell-1}^{-1}, I) R_\ell(z) v_\ell = \Sigma_{1,\ell}^* R_\ell(z) v_\ell`.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section MatrixMeasures

/-- Finite positive Hermitian `q × q` Borel matrix measure on `[a, b]`. -/
@[ext] structure PosMatrixMeasure (q : ℕ) (a b : ℝ) where
  /-- Underlying finite Borel measure supported on `[a, b]`. -/
  baseMeasure : Measure ℝ
  /-- Positive-semidefinite matrix density with respect to `baseMeasure`. -/
  density : ℝ → Matrix (Fin q) (Fin q) ℂ
  /-- Finiteness of `baseMeasure`. -/
  finite_measure : IsFiniteMeasure baseMeasure
  /-- Support condition on `[a, b]`. -/
  supported : baseMeasure (Set.Icc a b)ᶜ = 0
  /-- Entrywise strong measurability of `density`. -/
  aestronglyMeasurable_density : ∀ i j, AEStronglyMeasurable (fun t ↦ density t i j) baseMeasure
  /-- Entrywise integrability of `density`. -/
  integrable_density : ∀ i j, Integrable (fun t ↦ density t i j) baseMeasure
  /-- Almost-everywhere positive semidefiniteness of `density`. -/
  posSemidef_density : ∀ᵐ t ∂baseMeasure, (density t).PosSemidef

/-- Finite-measure instance for the base measure of a `PosMatrixMeasure`. -/
instance {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) : IsFiniteMeasure σ.baseMeasure :=
  σ.finite_measure

private lemma ae_mem_Icc {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) :
    ∀ᵐ t ∂σ.baseMeasure, t ∈ Set.Icc a b := ae_iff.mpr σ.supported

private lemma restrict_Icc_eq_self {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) :
    σ.baseMeasure.restrict (Set.Icc a b) = σ.baseMeasure :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc σ)

private lemma integral_complex_nonneg_of_ae {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : Integrable f μ) (hnonneg : ∀ᵐ t ∂μ, 0 ≤ f t) : 0 ≤ ∫ t, f t ∂μ := by
  have hre : (∫ t, f t ∂μ).re = ∫ t, (f t).re ∂μ := (integral_re hf).symm
  have him : (∫ t, f t ∂μ).im = ∫ t, (f t).im ∂μ := (integral_im hf).symm
  rw [Complex.nonneg_iff, hre, him]
  exact ⟨integral_nonneg_of_ae (hnonneg.mono fun _ ht ↦ (Complex.nonneg_iff.mp ht).1),
    (integral_eq_zero_of_ae (hnonneg.mono fun _ ht ↦ (Complex.nonneg_iff.mp ht).2.symm)).symm⟩

private lemma isHermitian_integral_matrix {ι : Type*} {μ : Measure ℝ}
    {M : ℝ → Matrix ι ι ℂ} (hHerm : ∀ᵐ t ∂μ, (M t).IsHermitian) :
    (Matrix.of fun i j ↦ ∫ t, M t i j ∂μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, ← integral_conj]
  exact integral_congr_ae (hHerm.mono fun t ht ↦ by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun ht i) j)

private lemma posSemidef_integral_matrix {ι : Type*} [Finite ι] {μ : Measure ℝ}
    {M : ℝ → Matrix ι ι ℂ} (hint : ∀ i j, Integrable (fun t ↦ M t i j) μ)
    (hPSD : ∀ᵐ t ∂μ, (M t).PosSemidef) :
    (Matrix.of fun i j ↦ ∫ t, M t i j ∂μ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_integral_matrix (hPSD.mono fun _ ht ↦ ht.isHermitian)) fun x ↦ ?_
  have hint_t : ∀ p : ι × ι, Integrable (fun t ↦ star (x p.1) * M t p.1 p.2 * x p.2) μ :=
    fun p ↦ ((hint p.1 p.2).const_mul _).mul_const _
  rw [show star x ⬝ᵥ (Matrix.of (fun i j ↦ ∫ t, M t i j ∂μ) *ᵥ x) =
      ∫ t, ∑ p : ι × ι, star (x p.1) * M t p.1 p.2 * x p.2 ∂μ by
    rw [integral_finsetSum _ fun p _ ↦ hint_t p, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, mul_assoc]]
  exact integral_complex_nonneg_of_ae (integrable_finsetSum _ fun p _ ↦ hint_t p)
    (hPSD.mono fun t ht ↦ by
      simpa [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using
        ht.dotProduct_mulVec_nonneg x)

private lemma integrable_continuous_mul_density {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    {f : ℝ → ℂ} (hf : Continuous f) (i j : Fin q) :
    Integrable (fun t ↦ f t * σ.density t i j) σ.baseMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  exact (σ.integrable_density i j).bdd_mul hf.aestronglyMeasurable ((ae_mem_Icc σ).mono hC)

private lemma resolvent_unitVec_mul_density_mul_adj {q : ℕ} (n : ℕ)
    (D : Matrix (Fin q) (Fin q) ℂ) (t : ℝ) (r c : Fin (n + 1)) (u v : Fin q) :
    ((blockShiftResolvent n q (t : ℂ) * blockUnitVec n q) * D *
      (blockShiftResolvent n q (t : ℂ) * blockUnitVec n q)ᴴ) (r, u) (c, v) =
      (t : ℂ) ^ ((r : ℕ) + (c : ℕ)) * D u v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · simp [blockShiftResolvent_mul_blockUnitVec_apply, Matrix.conjTranspose_apply,
        Complex.conj_ofReal, pow_add]; ring
    · exact fun x _ hx ↦ by simp [blockShiftResolvent_mul_blockUnitVec_apply, Ne.symm hx]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · exact fun y _ hy ↦ by
      simp [Matrix.conjTranspose_apply, blockShiftResolvent_mul_blockUnitVec_apply, Ne.symm hy]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Evaluation of the positive matrix measure `σ` on a set `B ⊆ ℝ`. -/
noncomputable def sigmaSet {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (B : Set ℝ) :
    Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j ↦ ∫ t in B, σ.density t i j ∂σ.baseMeasure

/-- Entrywise expansion of `sigmaSet`. -/
@[simp] theorem sigmaSet_apply {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (B : Set ℝ)
    (i j : Fin q) : sigmaSet σ B i j = ∫ t in B, σ.density t i j ∂σ.baseMeasure := rfl

/-- `sigmaSet σ B` depends only on `B ∩ Set.Icc a b`. -/
theorem sigmaSet_eq_inter_Icc {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (B : Set ℝ) :
    sigmaSet σ B = sigmaSet σ (B ∩ Set.Icc a b) := by
  ext i j
  have hres : (σ.baseMeasure.restrict B).restrict (Set.Icc a b) = σ.baseMeasure.restrict B :=
    Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae (ae_mem_Icc σ))
  rw [sigmaSet_apply, sigmaSet_apply, Set.inter_comm,
    ← Measure.restrict_restrict measurableSet_Icc, hres]

/-- For every `B : Set ℝ`, `σ(B)` is positive semidefinite. -/
theorem sigmaSet_posSemidef {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (B : Set ℝ) :
    (sigmaSet σ B).PosSemidef :=
  posSemidef_integral_matrix (fun i j ↦ (σ.integrable_density i j).restrict)
    (ae_restrict_of_ae σ.posSemidef_density)

/-- Measure-theoretic matrix inner product `\langle P, Q \rangle_\sigma :=
\int_{[a, b]} P(t) \sigma(dt) Q(t)^*`. -/
noncomputable def matrixInnerProd {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (P Q : ℝ → Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ ∫ t in Set.Icc a b, (P t * σ.density t * (Q t)ᴴ) i j ∂σ.baseMeasure

/-- Entrywise expansion of `matrixInnerProd`. -/
@[simp] theorem matrixInnerProd_apply {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (P Q : ℝ → Matrix (Fin q) (Fin q) ℂ) (i j : Fin q) :
    matrixInnerProd σ P Q i j =
      ∫ t in Set.Icc a b, (P t * σ.density t * (Q t)ᴴ) i j ∂σ.baseMeasure := rfl

/-- `k`-th matrix moment `s_k^{[\sigma]} = \int_{[a, b]} t^k \sigma(dt)`. -/
noncomputable def measureMoment {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (k : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ ∫ t in Set.Icc a b, (t : ℂ) ^ k * σ.density t i j ∂σ.baseMeasure

/-- Entrywise expansion of `measureMoment`. -/
@[simp] theorem measureMoment_apply {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (k : ℕ)
    (i j : Fin q) :
    measureMoment σ k i j = ∫ t in Set.Icc a b, (t : ℂ) ^ k * σ.density t i j ∂σ.baseMeasure := rfl

/-- Every moment `s_k^{[\sigma]}` is Hermitian. -/
theorem isHermitian_measureMoment {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (k : ℕ) :
    (measureMoment σ k).IsHermitian := by
  rw [show measureMoment σ k =
      Matrix.of fun i j ↦ ∫ t, (t : ℂ) ^ k * σ.density t i j ∂σ.baseMeasure by
    ext i j; simp [measureMoment_apply, restrict_Icc_eq_self]]
  refine isHermitian_integral_matrix
    (M := fun t ↦ Matrix.of fun i j ↦ (t : ℂ) ^ k * σ.density t i j)
    (σ.posSemidef_density.mono fun t ht ↦ ?_)
  ext i j
  have hH := congrFun (congrFun ht.isHermitian i) j
  rw [Matrix.conjTranspose_apply] at hH
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_pow, Complex.star_def,
    Complex.conj_ofReal]
  rw [← Complex.star_def, hH, mul_comm]

/-- Even moments `s_{2k}^{[\sigma]}` are positive semidefinite. -/
theorem measureMoment_even_posSemidef {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (k : ℕ) : (measureMoment σ (2 * k)).PosSemidef := by
  rw [show measureMoment σ (2 * k) =
      Matrix.of fun i j ↦ ∫ t, ((t ^ (2 * k) : ℝ) • σ.density t) i j ∂σ.baseMeasure by
    ext i j; simp [measureMoment_apply, restrict_Icc_eq_self, Algebra.smul_def]]
  exact posSemidef_integral_matrix (fun i j ↦ by
      simpa [Algebra.smul_def] using integrable_continuous_mul_density σ (by fun_prop) i j)
    (σ.posSemidef_density.mono fun t ht ↦ ht.smul (by rw [pow_mul']; exact sq_nonneg _))

/-- Zeroth moment `s_0^{[\sigma]}` is positive semidefinite. -/
theorem measureMoment_zero_posSemidef {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) :
    (measureMoment σ 0).PosSemidef := by simpa using measureMoment_even_posSemidef σ 0

/-- The block Hankel matrix `H_{1,n}` of moments of `σ` is positive semidefinite. -/
theorem hankelMat_measureMoment_posSemidef {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (n : ℕ) : (hankelMat a b (measureMoment σ) .one n).PosSemidef := by
  let B (t : ℝ) := blockShiftResolvent n q (t : ℂ) * blockUnitVec n q
  rw [show hankelMat a b (measureMoment σ) .one n =
      Matrix.of fun p q' ↦ ∫ t, (B t * σ.density t * (B t)ᴴ) p q' ∂σ.baseMeasure by
    ext ⟨r, u⟩ ⟨c, v⟩
    simp only [Matrix.of_apply, B, resolvent_unitVec_mul_density_mul_adj, hankelMat_apply,
      momentSeq_one, measureMoment_apply, restrict_Icc_eq_self]]
  refine posSemidef_integral_matrix (fun ⟨r, u⟩ ⟨c, v⟩ ↦ ?_)
    (σ.posSemidef_density.mono fun t ht ↦ ht.mul_mul_conjTranspose_same (B t))
  simp_rw [B, resolvent_unitVec_mul_density_mul_adj]
  exact integrable_continuous_mul_density σ (by fun_prop) u v

end MatrixMeasures

section PerturbedMeasures

/-- Scalar weight `w_r(t)` defining `\sigma_r` (`r = 1, 2, 3, 4`) on `[a, b]`. -/
def momentWeight (a b : ℝ) : MomentKind → ℝ → ℝ
  | .one, _ => 1 | .two, t => (b - t) * (t - a) | .three, t => b - t | .four, t => t - a

/-- Perturbed positive Borel matrix measure `\sigma_r` (`r = 1..4`) on `[a, b]` with
density `w_r(t) \cdot \sigma(dt)`. -/
def perturbedMeasure {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (r : MomentKind) :
    PosMatrixMeasure q a b where
  baseMeasure := σ.baseMeasure
  density t := (momentWeight a b r t : ℂ) • σ.density t
  finite_measure := σ.finite_measure
  supported := σ.supported
  aestronglyMeasurable_density i j :=
    (by cases r <;> dsimp [momentWeight] <;> fun_prop :
      Continuous fun t : ℝ ↦ (momentWeight a b r t : ℂ)).aestronglyMeasurable.mul
      (σ.aestronglyMeasurable_density i j)
  integrable_density i j := by
    have hcont : Continuous (fun t : ℝ ↦ (momentWeight a b r t : ℂ)) := by
      cases r <;> dsimp [momentWeight] <;> fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hcont.continuousOn
    simpa [Matrix.smul_apply, smul_eq_mul] using (σ.integrable_density i j).bdd_mul
      hcont.aestronglyMeasurable ((ae_iff.mpr σ.supported).mono hC)
  posSemidef_density := by
    filter_upwards [σ.posSemidef_density, ae_iff.mpr σ.supported] with t ht hIcc
    refine ht.smul (Complex.zero_le_real.mpr ?_)
    cases r with
    | one => exact zero_le_one
    | two => exact mul_nonneg (sub_nonneg.mpr hIcc.2) (sub_nonneg.mpr hIcc.1)
    | three => exact sub_nonneg.mpr hIcc.2
    | four => exact sub_nonneg.mpr hIcc.1

/-- Moments of `perturbedMeasure σ r` equal `momentSeq a b (measureMoment σ) r`. -/
theorem measureMoment_perturbedMeasure {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (r : MomentKind) (k : ℕ) :
    measureMoment (perturbedMeasure σ r) k = momentSeq a b (measureMoment σ) r k := by
  ext i j
  simp only [measureMoment_apply, perturbedMeasure, Matrix.smul_apply, smul_eq_mul,
    restrict_Icc_eq_self]
  have hi := fun m ↦ integrable_continuous_mul_density σ
    (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ m) i j
  cases r with
  | one => simp [momentWeight, momentSeq_one, restrict_Icc_eq_self]
  | two =>
    simp only [momentSeq_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      measureMoment_apply, restrict_Icc_eq_self]
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ k * ((momentWeight a b .two t : ℂ) * σ.density t i j)) =
        fun t : ℝ ↦ (-(a * b : ℝ) : ℂ) * ((t : ℂ) ^ k * σ.density t i j) +
          ((a + b : ℝ) : ℂ) * ((t : ℂ) ^ (k + 1) * σ.density t i j) -
          (t : ℂ) ^ (k + 2) * σ.density t i j by ext t; simp only [momentWeight]; push_cast; ring,
      integral_sub _ (hi (k + 2)), integral_add _ _, integral_const_mul, integral_const_mul] <;>
      first | exact (hi k).const_mul _ | exact (hi (k + 1)).const_mul _ |
        exact ((hi k).const_mul _).add ((hi (k + 1)).const_mul _)
  | three =>
    simp only [momentSeq_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      measureMoment_apply, restrict_Icc_eq_self]
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ k * ((momentWeight a b .three t : ℂ) * σ.density t i j)) =
        fun t : ℝ ↦ (b : ℂ) * ((t : ℂ) ^ k * σ.density t i j) -
          (t : ℂ) ^ (k + 1) * σ.density t i j by ext t; simp [momentWeight, pow_succ]; ring,
      integral_sub ((hi k).const_mul _) (hi (k + 1)), integral_const_mul]
  | four =>
    simp only [momentSeq_four, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      measureMoment_apply, restrict_Icc_eq_self]
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ k * ((momentWeight a b .four t : ℂ) * σ.density t i j)) =
        fun t : ℝ ↦ (-(a : ℝ) : ℂ) * ((t : ℂ) ^ k * σ.density t i j) +
          (t : ℂ) ^ (k + 1) * σ.density t i j by ext t; simp [momentWeight, pow_succ]; ring,
      integral_add ((hi k).const_mul _) (hi (k + 1)), integral_const_mul]

/-- Integral representation of `momentSeq a b (measureMoment σ) r k` against `w_r(t) t^k σ(dt)`. -/
theorem momentSeq_measureMoment_eq {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (r : MomentKind) (k : ℕ) :
    momentSeq a b (measureMoment σ) r k = Matrix.of fun i j ↦ ∫ t in Set.Icc a b,
      ((momentWeight a b r t : ℂ) • (t : ℂ) ^ k • σ.density t) i j ∂σ.baseMeasure := by
  rw [← measureMoment_perturbedMeasure σ r k]
  ext i j; simp [measureMoment_apply, perturbedMeasure, mul_left_comm]

/-- For every `r : MomentKind`, `hankelMat a b (measureMoment σ) r n` is positive semidefinite. -/
theorem hankelMat_measureMoment_posSemidef_all {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (r : MomentKind) (n : ℕ) : (hankelMat a b (measureMoment σ) r n).PosSemidef := by
  have heq : hankelMat a b (measureMoment σ) r n =
      hankelMat a b (measureMoment (perturbedMeasure σ r)) .one n := by
    ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
    simp only [hankelMat_apply, momentSeq_one, measureMoment_perturbedMeasure]
  exact heq ▸ hankelMat_measureMoment_posSemidef (perturbedMeasure σ r) n

end PerturbedMeasures

section MatrixPolynomials

/-- Block row `(a_0, ..., a_j)` of size `q × (j + 1)q`. -/
def coeffRow {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q) (Fin (j + 1) × Fin q) ℂ := Matrix.of fun r₁ ⟨c₁, b₁⟩ ↦ a c₁ r₁ b₁

/-- Entrywise expansion of `coeffRow`. -/
@[simp] theorem coeffRow_apply {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ)
    (r₁ : Fin q) (c₁ : Fin (j + 1)) (b₁ : Fin q) : coeffRow j a r₁ (c₁, b₁) = a c₁ r₁ b₁ := rfl

/-- Evaluation of the matrix polynomial `∑_{k=0}^j z^k a_k` at `z : ℂ`. -/
def polyOfCoeffs {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ := ∑ k : Fin (j + 1), z ^ (k : ℕ) • a k

/-- Entrywise expansion of `polyOfCoeffs`. -/
@[simp] theorem polyOfCoeffs_apply {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ)
    (z : ℂ) (r₁ b₁ : Fin q) :
    polyOfCoeffs j a z r₁ b₁ = ∑ k : Fin (j + 1), z ^ (k : ℕ) * a k r₁ b₁ := by
  simp [polyOfCoeffs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Formal polynomial over `M_q(ℂ)` associated with coefficient tuple `a`. -/
noncomputable def toMatrixPoly {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ) :
    Polynomial (Matrix (Fin q) (Fin q) ℂ) :=
  ∑ k : Fin (j + 1), Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)

/-- Evaluating `toMatrixPoly j a` at `z • 1` yields `polyOfCoeffs j a z`. -/
theorem eval_toMatrixPoly {q : ℕ} (j : ℕ) (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ)
    (z : ℂ) :
    (toMatrixPoly j a).eval (z • (1 : Matrix (Fin q) (Fin q) ℂ)) = polyOfCoeffs j a z := by
  simp [toMatrixPoly, Polynomial.eval_finsetSum, Polynomial.eval_C, smul_pow, polyOfCoeffs]

/-- Resolvent representation: `P(z) = (a_0, ..., a_j) R_j(z) v_j`. -/
theorem polyOfCoeffs_eq_mul_resolvent_mul_unitVec {q : ℕ} (j : ℕ)
    (a : Fin (j + 1) → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyOfCoeffs j a z = coeffRow j a * blockShiftResolvent j q z * blockUnitVec j q := by
  ext r₁ b₁
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, polyOfCoeffs_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single b₁]
  · simp [blockShiftResolvent_mul_blockUnitVec_apply, coeffRow_apply, mul_comm]
  · exact fun y _ hyb ↦ by simp [blockShiftResolvent_mul_blockUnitVec_apply, hyb]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma sum_mul_swap {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → ℂ) (g : ι₁ → ι₂ → ℂ) (h : ι₂ → ℂ) :
    (∑ q' : ι₂, (∑ p : ι₁, f p * g p q') * h q') =
      ∑ p : ι₁, f p * ∑ q' : ι₂, g p q' * h q' := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Finset.mul_sum, mul_assoc]

/-- Moment-matrix representation of the polynomial inner product:
`\langle P, Q \rangle_\sigma = (a_0, ..., a_n) H_{1,n} (b_0, ..., b_n)^*`. -/
theorem matrixInnerProd_polyOfCoeffs {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (n : ℕ)
    (A B : Fin (n + 1) → Matrix (Fin q) (Fin q) ℂ) :
    matrixInnerProd σ (fun t ↦ polyOfCoeffs n A (t : ℂ))
        (fun t ↦ polyOfCoeffs n B (t : ℂ)) =
      coeffRow n A * hankelMat a b (measureMoment σ) .one n * (coeffRow n B)ᴴ := by
  let R (t : ℝ) := blockShiftResolvent n q (t : ℂ) * blockUnitVec n q
  let M (t : ℝ) := R t * σ.density t * (R t)ᴴ
  have hint : ∀ p q' : Fin (n + 1) × Fin q, Integrable (fun t ↦ M t p q') σ.baseMeasure :=
    fun ⟨r, u⟩ ⟨c, v⟩ ↦ by
      simp only [M, R, resolvent_unitVec_mul_density_mul_adj]
      exact integrable_continuous_mul_density σ (by fun_prop) u v
  ext i j; rw [matrixInnerProd_apply, restrict_Icc_eq_self]
  rw [show (fun t : ℝ ↦ (polyOfCoeffs n A (t : ℂ) * σ.density t *
        (polyOfCoeffs n B (t : ℂ))ᴴ) i j) =
      fun t : ℝ ↦ ∑ p : Fin (n + 1) × Fin q,
        coeffRow n A i p * ∑ q' : Fin (n + 1) × Fin q, M t p q' * (coeffRow n B)ᴴ q' j by
      ext t
      rw [show (polyOfCoeffs n A (t : ℂ) * σ.density t * (polyOfCoeffs n B (t : ℂ))ᴴ) i j =
          (coeffRow n A * M t * (coeffRow n B)ᴴ) i j by
        simp only [polyOfCoeffs_eq_mul_resolvent_mul_unitVec, R, M, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]]
      simpa [Matrix.mul_apply] using
        sum_mul_swap (coeffRow n A i) (M t) (fun q' ↦ (coeffRow n B)ᴴ q' j),
    integral_finsetSum _ fun p _ ↦
      (integrable_finsetSum _ fun q' _ ↦ (hint p q').mul_const _).const_mul _,
    Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rw [sum_mul_swap (coeffRow n A i) (hankelMat a b (measureMoment σ) .one n)
    (fun q' ↦ (coeffRow n B)ᴴ q' j)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun q' _ ↦ (hint p q').mul_const _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [integral_mul_const]; rcases p with ⟨r, u⟩; rcases q' with ⟨c, v⟩
  simp only [M, R, resolvent_unitVec_mul_density_mul_adj, hankelMat_apply, momentSeq_one,
    measureMoment_apply, restrict_Icc_eq_self]

/-- Zero-pad a coefficient tuple of length `k + 1` to length `n + 1`. -/
def padCoeffs {q : ℕ} (k n : ℕ) (a : Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ) :
    Fin (n + 1) → Matrix (Fin q) (Fin q) ℂ :=
  fun i ↦ if h : (i : ℕ) ≤ k then a ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- Entrywise expansion of `padCoeffs`. -/
@[simp] theorem padCoeffs_apply {q : ℕ} (k n : ℕ) (a : Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ)
    (i : Fin (n + 1)) :
    padCoeffs k n a i = if h : (i : ℕ) ≤ k then a ⟨i, Nat.lt_succ_of_le h⟩ else 0 := rfl

private lemma sum_fin_ite_le {α : Type*} [AddCommMonoid α] {k n : ℕ} (hkn : k ≤ n)
    (f : ∀ m : ℕ, m ≤ k → α) :
    (∑ i : Fin (n + 1), if h : (i : ℕ) ≤ k then f i h else 0) =
      ∑ i : Fin (k + 1), f i (Nat.lt_succ_iff.mp i.isLt) := by
  let g : ℕ → α := fun m ↦ if h : m ≤ k then f m h else 0
  rw [show (∑ i : Fin (n + 1), if h : (i : ℕ) ≤ k then f i h else 0) =
      ∑ m ∈ Finset.range (n + 1), g m by rw [← Fin.sum_univ_eq_sum_range],
    show (∑ i : Fin (k + 1), f i (Nat.lt_succ_iff.mp i.isLt)) =
      ∑ m ∈ Finset.range (k + 1), g m by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [g, Nat.lt_succ_iff.mp i.isLt]]
  exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun m _ hmk ↦ by
    rw [Finset.mem_range, not_lt] at hmk; simp [g, Nat.not_le.mpr hmk]).symm

/-- Zero-padding preserves polynomial evaluation whenever `k ≤ n`. -/
theorem polyOfCoeffs_padCoeffs {q : ℕ} {k n : ℕ} (hk : k ≤ n)
    (a : Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyOfCoeffs n (padCoeffs k n a) z = polyOfCoeffs k a z := by
  ext r₁ b₁; simp only [polyOfCoeffs_apply, padCoeffs_apply]
  rw [show (∑ i : Fin (n + 1), z ^ (i : ℕ) *
        (if h : (i : ℕ) ≤ k then a ⟨i, Nat.lt_succ_of_le h⟩ else 0) r₁ b₁) =
        ∑ i : Fin (n + 1), if h : (i : ℕ) ≤ k then
          z ^ (i : ℕ) * a ⟨i, Nat.lt_succ_of_le h⟩ r₁ b₁ else 0 by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp,
    sum_fin_ite_le hk (fun m hm ↦ z ^ m * a ⟨m, Nat.lt_succ_of_le hm⟩ r₁ b₁)]

end MatrixPolynomials

section OrthogonalMatrixPolynomials

/-- Algebraic Hankel inner product `coeffRow n A * H_{1,n} * (coeffRow n B)ᴴ`. -/
def hankelInnerProd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (A B : Fin (n + 1) → Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  coeffRow n A * hankelMat a b s .one n * (coeffRow n B)ᴴ

/-- Canonical orthogonal polynomial coefficients extracted from `(\Sigma_{1,k})^*`. -/
noncomputable def orthogCoeffs {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ :=
  fun i ↦ Matrix.of fun a₁ b₁ ↦ (sigmaMat a b s .one k)ᴴ a₁ (i, b₁)

/-- `coeffRow k (orthogCoeffs a b s k) = (\Sigma_{1,k})^*`. -/
@[simp] theorem coeffRow_orthogCoeffs {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (k : ℕ) : coeffRow k (orthogCoeffs a b s k) = (sigmaMat a b s .one k)ᴴ := by
  ext a₁ ⟨i, b₁⟩; rfl

/-- The leading coefficient of `orthogCoeffs a b s k` is `1`. -/
@[simp] theorem orthogCoeffs_last {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    orthogCoeffs a b s k (Fin.last k) = 1 := by
  ext a₁ b₁; cases k <;> simp [orthogCoeffs, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- `polyOfCoeffs k (orthogCoeffs a b s k) z = \Sigma_{1,k}^* R_k(z) v_k`. -/
theorem polyOfCoeffs_orthogCoeffs {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (k : ℕ) (z : ℂ) :
    polyOfCoeffs k (orthogCoeffs a b s k) z =
      (sigmaMat a b s .one k)ᴴ * blockShiftResolvent k q z * blockUnitVec k q := by
  rw [polyOfCoeffs_eq_mul_resolvent_mul_unitVec, coeffRow_orthogCoeffs]

/-- Predicate asserting that `P : ℂ → M_q(ℂ)` is a monic matrix polynomial of degree `k`. -/
def IsMonicMatrixPoly {q : ℕ} (k : ℕ) (P : ℂ → Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∃ c : Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ,
    c (Fin.last k) = 1 ∧ ∀ z : ℂ, P z = polyOfCoeffs k c z

private def truncSeq {q : ℕ} (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j k : ℕ) :
    Matrix (Fin q) (Fin q) ℂ := if k ≤ 2 * j then s k else 0

private lemma isHermitian_truncSeq {q : ℕ} {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {j : ℕ} (hH : (hankelMat a b s .one j).PosDef) (k : ℕ) :
    (truncSeq s j k).IsHermitian := by
  by_cases hk : k ≤ 2 * j
  · simp only [truncSeq, hk, ↓reduceIte]
    let r₁ : Fin (j + 1) := ⟨min k j, by omega⟩; let c₁ : Fin (j + 1) := ⟨k - min k j, by omega⟩
    ext a₁ b₁
    simpa [Matrix.conjTranspose_apply, hankelMat_apply, momentSeq_one,
      (by dsimp [r₁, c₁]; omega : (r₁ : ℕ) + (c₁ : ℕ) = k), Nat.add_comm] using
      congrFun (congrFun hH.isHermitian (r₁, a₁)) (c₁, b₁)
  · simp [truncSeq, hk]

private lemma hankelMat_truncSeq_eq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {j m : ℕ} (hm : m ≤ j) : hankelMat a b (truncSeq s j) .one m = hankelMat a b s .one m := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  simp [hankelMat_apply, momentSeq_one, truncSeq, (by omega : (r₁ : ℕ) + (c₁ : ℕ) ≤ 2 * j)]

private lemma sigmaMat_truncSeq_eq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {j m : ℕ} (hm : m ≤ j) : sigmaMat a b (truncSeq s j) .one m = sigmaMat a b s .one m := by
  cases m with
  | zero => ext ⟨r₁, a₁⟩ b₁; simp
  | succ m' =>
    have hB : hankelBorderCol a b (truncSeq s j) .one (m' + 1) =
        hankelBorderCol a b s .one (m' + 1) := by
      ext ⟨r₁, a₁⟩ b₁
      simp [hankelBorderCol_apply, momentSeq_one, truncSeq, (by omega : m' + 1 + (r₁ : ℕ) ≤ 2 * j)]
    ext ⟨r₁, a₁⟩ b₁; rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨k, rfl⟩ | rfl
    · simp [sigmaMat_succ_castSucc, hankelMat_truncSeq_eq a b s (by omega : m' ≤ j), hB]
    · simp

private lemma orthogCoeffs_truncSeq_eq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {j m : ℕ} (hm : m ≤ j) : orthogCoeffs a b (truncSeq s j) m = orthogCoeffs a b s m := by
  ext i a₁ b₁; simp [orthogCoeffs, sigmaMat_truncSeq_eq a b s hm]

private def basisCoeff {q : ℕ} (n m : ℕ) : Fin (n + 1) → Matrix (Fin q) (Fin q) ℂ :=
  fun i ↦ if (i : ℕ) = m then 1 else 0

private lemma mul_basisCoeff_conjTranspose {q : ℕ} (n : ℕ) (m : Fin (n + 1))
    (X : Matrix (Fin q) (Fin (n + 1) × Fin q) ℂ) :
    X * (coeffRow n (basisCoeff n m))ᴴ = Matrix.of fun a₁ b₁ ↦ X a₁ (m, b₁) := by
  ext a₁ b₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single b₁]
    · simp [basisCoeff, coeffRow_apply, Matrix.conjTranspose_apply]
    · exact fun y _ hy ↦ by simp [basisCoeff, coeffRow_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_ne (Ne.symm hy)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · exact fun r _ hr ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hne : (r : ℕ) ≠ (m : ℕ) := fun heq ↦ hr (Fin.ext heq)
      simp [basisCoeff, coeffRow_apply, Matrix.conjTranspose_apply, hne]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma hankelInnerProd_pad_basis_eq {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {ℓ j : ℕ} (hℓj : ℓ ≤ j) (m : Fin (ℓ + 1))
    (A : Fin (ℓ + 1) → Matrix (Fin q) (Fin q) ℂ) :
    hankelInnerProd a b s j (padCoeffs ℓ j A) (basisCoeff j m) =
      hankelInnerProd a b s ℓ A (basisCoeff ℓ m) := by
  let m' : Fin (j + 1) := ⟨m, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hℓj)⟩
  rw [hankelInnerProd, hankelInnerProd,
    show basisCoeff j (m : ℕ) = basisCoeff j (m' : ℕ) from rfl,
    mul_basisCoeff_conjTranspose j m', mul_basisCoeff_conjTranspose ℓ m]
  ext a₁ b₁
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, coeffRow_apply,
    padCoeffs_apply, hankelMat_apply, momentSeq_one, m']
  rw [show (∑ x : Fin (j + 1), ∑ y : Fin q,
        (if h : (x : ℕ) ≤ ℓ then A ⟨x, Nat.lt_succ_of_le h⟩ else 0) a₁ y * s (x + m) y b₁) =
        ∑ x : Fin (j + 1), if h : (x : ℕ) ≤ ℓ then
          ∑ y : Fin q, A ⟨x, Nat.lt_succ_of_le h⟩ a₁ y * s (x + m) y b₁ else 0 by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp,
    sum_fin_ite_le hℓj (fun x hx ↦ ∑ y : Fin q, A ⟨x, Nat.lt_succ_of_le hx⟩ a₁ y * s (x + m) y b₁)]

private lemma coeffRow_padCoeffs_eq_sum {q : ℕ} {m j : ℕ}
    (c : Fin (m + 1) → Matrix (Fin q) (Fin q) ℂ) (hm : c (Fin.last m) = 1) :
    coeffRow j (padCoeffs m j c) =
      coeffRow j (basisCoeff j m) + ∑ i : Fin m, c i.castSucc * coeffRow j (basisCoeff j i) := by
  ext a₁ ⟨r, b₁⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, coeffRow_apply, padCoeffs_apply,
    basisCoeff]
  simp_rw [show ∀ i : Fin m, (∑ x : Fin q, c i.castSucc a₁ x *
      (if (r : ℕ) = (i : ℕ) then (1 : Matrix (Fin q) (Fin q) ℂ) else 0) x b₁) =
      if (r : ℕ) = (i : ℕ) then c i.castSucc a₁ b₁ else 0 from fun i ↦ by
    by_cases hri : (r : ℕ) = (i : ℕ) <;> simp [hri, Matrix.one_apply]]
  by_cases hrm : (r : ℕ) = m
  · have hcr : (if h : (r : ℕ) ≤ m then c ⟨r, Nat.lt_succ_of_le h⟩ else 0) a₁ b₁ =
        (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := by
      split_ifs with h <;> [rw [show (⟨r, Nat.lt_succ_of_le h⟩ : Fin (m + 1)) =
        Fin.last m from Fin.ext hrm, hm]; omega]
    rw [hcr, ite_eq_left_iff.mpr (fun h ↦ absurd hrm h),
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
  · by_cases hr_lt : (r : ℕ) < m
    · have hcr : (if h : (r : ℕ) ≤ m then c ⟨r, Nat.lt_succ_of_le h⟩ else 0) a₁ b₁ =
          c (⟨r, hr_lt⟩ : Fin m).castSucc a₁ b₁ := by split_ifs with h <;> [rfl; omega]
      rw [hcr, ite_eq_right_iff.mpr (fun h ↦ absurd h hrm), Matrix.zero_apply, zero_add,
        Finset.sum_eq_single (⟨r, hr_lt⟩ : Fin m)
          (fun i _ hii ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hii)
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
      simp
    · have hcr : (if h : (r : ℕ) ≤ m then c ⟨r, Nat.lt_succ_of_le h⟩ else 0) a₁ b₁ = 0 := by
        split_ifs with h <;> [omega; rfl]
      rw [hcr, ite_eq_right_iff.mpr (fun h ↦ absurd h hrm),
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega),
        add_zero, Matrix.zero_apply]

private lemma hankelInnerProd_succ_basis_eq {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (ℓ' : ℕ)
    (A : Fin (ℓ' + 2) → Matrix (Fin q) (Fin q) ℂ) (hA : A (Fin.last (ℓ' + 1)) = 1)
    (k : Fin (ℓ' + 1)) :
    hankelInnerProd a b s (ℓ' + 1) A (basisCoeff (ℓ' + 1) k) =
      Matrix.of fun a₁ b₁ ↦
        (coeffRow ℓ' (fun i ↦ A i.castSucc) * hankelMat a b s .one ℓ' +
          (hankelBorderCol a b s .one (ℓ' + 1))ᴴ) a₁ (k, b₁) := by
  rw [hankelInnerProd,
    show basisCoeff (ℓ' + 1) (k : ℕ) = basisCoeff (ℓ' + 1) (k.castSucc : ℕ) from rfl,
    mul_basisCoeff_conjTranspose (ℓ' + 1) k.castSucc]
  ext a₁ b₁
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  rw [show ∑ y : Fin q, coeffRow (ℓ' + 1) A a₁ (Fin.last (ℓ' + 1), y) *
      hankelMat a b s .one (ℓ' + 1) (Fin.last (ℓ' + 1), y) (k.castSucc, b₁) =
      (hankelBorderCol a b s .one (ℓ' + 1))ᴴ a₁ (k, b₁) by
    rw [Finset.sum_eq_single a₁]
    · simp only [coeffRow_apply, hA, Matrix.one_apply_eq, one_mul, hankelMat_apply,
        Fin.val_last, Fin.val_castSucc, momentSeq_one, Matrix.conjTranspose_apply,
        hankelBorderCol_apply]
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun (hs (ℓ' + 1 + (k : ℕ))) a₁) b₁).symm
    · exact fun y _ hy ↦ by simp [coeffRow_apply, hA, Matrix.one_apply_ne (Ne.symm hy)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))]
  congr 1

/-- Orthogonal polynomial family `orthogCoeffs a b s k` (`k ≤ j`) satisfies pairwise
orthogonality with respect to `hankelInnerProd`. -/
theorem orthogCoeffs_orthogonal {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (hH : (hankelMat a b s .one j).PosDef) (k ℓ : Fin (j + 1)) (hne : k ≠ ℓ) :
    hankelInnerProd a b s j (padCoeffs k j (orthogCoeffs a b s k))
      (padCoeffs ℓ j (orthogCoeffs a b s ℓ)) = 0 := by
  let s' := truncSeq s j
  have hs' : ∀ m, (s' m).IsHermitian := isHermitian_truncSeq hH
  have hHeq : hankelMat a b s' .one j = hankelMat a b s .one j := hankelMat_truncSeq_eq a b s le_rfl
  have hMain : ∀ {m n : ℕ} (hmn : m < n) (hnj : n ≤ j)
      (A : Fin (m + 1) → Matrix (Fin q) (Fin q) ℂ),
      hankelInnerProd a b s' j (padCoeffs m j A) (padCoeffs n j (orthogCoeffs a b s' n)) = 0 := by
    intro m n hmn hnj A
    have hHn : (hankelMat a b s' .one n).PosDef := hankelMat_posDef_of_le hnj (hHeq ▸ hH)
    ext a₁ b₁
    rw [hankelInnerProd, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hr_le : (r : ℕ) ≤ m
    · rw [show (hankelMat a b s' .one j *
          (coeffRow j (padCoeffs n j (orthogCoeffs a b s' n)))ᴴ) (r, u) b₁ = 0 by
        rw [Matrix.mul_apply, Fintype.sum_prod_type,
          show (∑ c : Fin (j + 1), ∑ v : Fin q, hankelMat a b s' .one j (r, u) (c, v) *
              (coeffRow j (padCoeffs n j (orthogCoeffs a b s' n)))ᴴ (c, v) b₁) =
            ∑ c : Fin (j + 1), if hc : (c : ℕ) ≤ n then ∑ v : Fin q,
              hankelMat a b s' .one n (⟨r, by omega⟩, u) (⟨c, Nat.lt_succ_of_le hc⟩, v) *
                sigmaMat a b s' .one n (⟨c, Nat.lt_succ_of_le hc⟩, v) b₁ else 0 by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [Matrix.conjTranspose_apply, coeffRow_apply, padCoeffs_apply]
            split_ifs with hc
            · exact Finset.sum_congr rfl fun v _ ↦ by
                simp [hankelMat_apply, momentSeq_one, orthogCoeffs, Matrix.conjTranspose_apply]
            · simp,
          sum_fin_ite_le hnj (fun c hc ↦ ∑ v : Fin q,
            hankelMat a b s' .one n (⟨r, by omega⟩, u) (⟨c, Nat.lt_succ_of_le hc⟩, v) *
              sigmaMat a b s' .one n (⟨c, Nat.lt_succ_of_le hc⟩, v) b₁),
          show (∑ c : Fin (n + 1), ∑ v : Fin q,
              hankelMat a b s' .one n (⟨r, by omega⟩, u) (c, v) *
                sigmaMat a b s' .one n (c, v) b₁) =
              (hankelMat a b s' .one n * sigmaMat a b s' .one n) (⟨r, by omega⟩, u) b₁ by
            rw [Matrix.mul_apply, Fintype.sum_prod_type],
          hankelMat_mul_sigmaMat_apply a b s' hs' hHn, ite_eq_right_iff.mpr (by simp; omega)],
        mul_zero]
    · simp [coeffRow_apply, padCoeffs_apply, hr_le]
  rw [show hankelInnerProd a b s j (padCoeffs k j (orthogCoeffs a b s k))
        (padCoeffs ℓ j (orthogCoeffs a b s ℓ)) =
      hankelInnerProd a b s' j (padCoeffs k j (orthogCoeffs a b s' k))
        (padCoeffs ℓ j (orthogCoeffs a b s' ℓ)) by
    simp only [hankelInnerProd, hHeq]
    rw [orthogCoeffs_truncSeq_eq a b s (Nat.lt_succ_iff.mp k.isLt),
      orthogCoeffs_truncSeq_eq a b s (Nat.lt_succ_iff.mp ℓ.isLt)]]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hMain hlt (Nat.lt_succ_iff.mp ℓ.isLt) (orthogCoeffs a b s' k)
  · have hadj := congrArg Matrix.conjTranspose
      (hMain hgt (Nat.lt_succ_iff.mp k.isLt) (orthogCoeffs a b s' ℓ))
    rwa [hankelInnerProd, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (isHermitian_hankelMat a b s' hs' .one j).eq,
      ← Matrix.mul_assoc, Matrix.conjTranspose_zero] at hadj

/-- Uniqueness of orthogonal coefficient sequences wrt `hankelInnerProd` (Lemma L925–1012). -/
theorem orthogMatrixPoly_coeffs_unique {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (hH : (hankelMat a b s .one j).PosDef)
    (C : (k : Fin (j + 1)) → Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ)
    (hmonic : ∀ k, C k (Fin.last k) = 1)
    (horth : ∀ k ℓ : Fin (j + 1), k ≠ ℓ →
      hankelInnerProd a b s j (padCoeffs k j (C k)) (padCoeffs ℓ j (C ℓ)) = 0) :
    ∀ k : Fin (j + 1), C k = orthogCoeffs a b s k := by
  let s' := truncSeq s j
  have hs' : ∀ m, (s' m).IsHermitian := isHermitian_truncSeq hH
  have hHeq : hankelMat a b s' .one j = hankelMat a b s .one j := hankelMat_truncSeq_eq a b s le_rfl
  intro ℓ
  have hbasis_j : ∀ m : ℕ, m < (ℓ : ℕ) →
      hankelInnerProd a b s' j (padCoeffs ℓ j (C ℓ)) (basisCoeff j m) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let k : Fin (j + 1) := ⟨m, by omega⟩
      have hCk := horth ℓ k (fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega)
      dsimp only [hankelInnerProd] at hCk; rw [← hHeq] at hCk
      have hsum : hankelInnerProd a b s' j (padCoeffs ℓ j (C ℓ)) (padCoeffs k j (C k)) =
          hankelInnerProd a b s' j (padCoeffs ℓ j (C ℓ)) (basisCoeff j k) +
            ∑ i : Fin m, hankelInnerProd a b s' j (padCoeffs ℓ j (C ℓ)) (basisCoeff j i) *
              (C k i.castSucc)ᴴ := by
        dsimp only [hankelInnerProd]
        rw [coeffRow_padCoeffs_eq_sum (j := j) (C k) (hmonic k), Matrix.conjTranspose_add,
          Matrix.conjTranspose_sum, Matrix.mul_add, Matrix.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
      rw [show hankelInnerProd a b s' j (padCoeffs ℓ j (C ℓ)) (padCoeffs k j (C k)) = 0 from hCk,
        Finset.sum_eq_zero (fun i _ ↦ by
          rw [ih i i.isLt (i.isLt.trans hm), Matrix.zero_mul]), add_zero] at hsum
      exact hsum.symm
  rcases ℓ with ⟨m, hm⟩; cases m with
  | zero =>
    ext i a₁ b₁; fin_cases i
    simpa [Fin.last_zero, orthogCoeffs, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
      using congrFun (congrFun (hmonic ⟨0, hm⟩) a₁) b₁
  | succ ℓ' =>
    have hHℓ' : (hankelMat a b s' .one ℓ').PosDef :=
      hankelMat_posDef_of_le (by omega : ℓ' ≤ j) (hHeq ▸ hH)
    let A : Fin (ℓ' + 2) → Matrix (Fin q) (Fin q) ℂ := C ⟨ℓ' + 1, hm⟩
    have hA_last : A (Fin.last (ℓ' + 1)) = 1 := hmonic ⟨ℓ' + 1, hm⟩
    have htop_mul : coeffRow ℓ' (fun i ↦ A i.castSucc) * hankelMat a b s' .one ℓ' +
        (hankelBorderCol a b s' .one (ℓ' + 1))ᴴ = 0 := by
      ext a₁ ⟨k, b₁⟩
      have h1' : hankelInnerProd a b s' (ℓ' + 1) A (basisCoeff (ℓ' + 1) k) = 0 := by
        simpa only [show (k : ℕ) = (k.castSucc : Fin (ℓ' + 2)) from rfl] using
          (hankelInnerProd_pad_basis_eq a b s' (by omega) k.castSucc A).symm.trans
            (hbasis_j k (by dsimp; omega))
      have h2 := hankelInnerProd_succ_basis_eq a b s' hs' ℓ' A hA_last k
      rw [h1'] at h2; simpa [Matrix.of_apply] using (congrFun (congrFun h2 a₁) b₁).symm
    have htop_eq : coeffRow ℓ' (fun i ↦ A i.castSucc) =
        -(hankelBorderCol a b s' .one (ℓ' + 1))ᴴ * (hankelMat a b s' .one ℓ')⁻¹ := by
      have h1 := congrArg (· * (hankelMat a b s' .one ℓ')⁻¹) (eq_neg_of_add_eq_zero_left htop_mul)
      rw [Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hHℓ'.isUnit),
        Matrix.mul_one, Matrix.neg_mul] at h1
      simpa [Matrix.neg_mul] using h1
    have hInvHerm : ((hankelMat a b s' .one ℓ')⁻¹)ᴴ = (hankelMat a b s' .one ℓ')⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, hHℓ'.isHermitian.eq]
    have hC_eq : A = orthogCoeffs a b s' (ℓ' + 1) := by
      ext i a₁ b₁; rcases Fin.eq_castSucc_or_eq_last i with ⟨r, rfl⟩ | rfl
      · have hE := congrFun (congrFun htop_eq a₁) (r, b₁)
        simp only [coeffRow_apply, Matrix.neg_mul, Matrix.neg_apply, orthogCoeffs, Matrix.of_apply,
          Matrix.conjTranspose_apply, sigmaMat_succ_castSucc, star_neg] at hE ⊢
        rw [show star (((hankelMat a b s' .one ℓ')⁻¹ *
            hankelBorderCol a b s' .one (ℓ' + 1)) (r, b₁) a₁) =
            ((hankelBorderCol a b s' .one (ℓ' + 1))ᴴ *
              (hankelMat a b s' .one ℓ')⁻¹) a₁ (r, b₁) by
          simpa [Matrix.conjTranspose_apply, hInvHerm] using congrFun (congrFun
            (Matrix.conjTranspose_mul (hankelMat a b s' .one ℓ')⁻¹
              (hankelBorderCol a b s' .one (ℓ' + 1))) a₁) (r, b₁)]
        exact hE
      · rw [hA_last, orthogCoeffs_last]
    change A = orthogCoeffs a b s (ℓ' + 1)
    rw [hC_eq, orthogCoeffs_truncSeq_eq a b s (Nat.lt_succ_iff.mp hm)]

/-- Existence and uniqueness of a finite sequence of monic matrix polynomials orthogonal with
respect to `hankelInnerProd` (Lemma L925–1012). -/
theorem orthogMatrixPoly_unique {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (hH : (hankelMat a b s .one j).PosDef) :
    ∃! C : (k : Fin (j + 1)) → Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ,
      (∀ k, C k (Fin.last k) = 1) ∧
      (∀ k ℓ : Fin (j + 1), k ≠ ℓ →
        hankelInnerProd a b s j (padCoeffs k j (C k)) (padCoeffs ℓ j (C ℓ)) = 0) :=
  ⟨fun k ↦ orthogCoeffs a b s k, ⟨fun k ↦ orthogCoeffs_last a b s k,
    fun k ℓ hne ↦ orthogCoeffs_orthogonal a b s j hH k ℓ hne⟩,
    fun _ ⟨hm, ho⟩ ↦ funext fun k ↦ orthogMatrixPoly_coeffs_unique a b s j hH _ hm ho k⟩

/-- Explicit resolvent formula `P_k(z) = \Sigma_{1,k}^* R_k(z) v_k` for any monic orthogonal
sequence with respect to `hankelInnerProd`. -/
theorem orthogMatrixPoly_eq {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (hH : (hankelMat a b s .one j).PosDef)
    (C : (k : Fin (j + 1)) → Fin (k + 1) → Matrix (Fin q) (Fin q) ℂ)
    (hmonic : ∀ k, C k (Fin.last k) = 1)
    (horth : ∀ k ℓ : Fin (j + 1), k ≠ ℓ →
      hankelInnerProd a b s j (padCoeffs k j (C k)) (padCoeffs ℓ j (C ℓ)) = 0)
    (k : Fin (j + 1)) (z : ℂ) :
    polyOfCoeffs k (C k) z =
      (sigmaMat a b s .one k)ᴴ * blockShiftResolvent k q z * blockUnitVec k q := by
  rw [orthogMatrixPoly_coeffs_unique a b s j hH C hmonic horth k, polyOfCoeffs_orthogCoeffs]

private lemma orthogMatrixPoly_measure_orth {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b)
    (j : ℕ) (hH : (hankelMat a b (measureMoment σ) .one j).PosDef)
    (k ℓ : Fin (j + 1)) (hne : k ≠ ℓ) :
    matrixInnerProd σ (fun t ↦ polyOfCoeffs k (orthogCoeffs a b (measureMoment σ) k) (t : ℂ))
      (fun t ↦ polyOfCoeffs ℓ (orthogCoeffs a b (measureMoment σ) ℓ) (t : ℂ)) = 0 := by
  have hEq : ∀ m : Fin (j + 1),
      (fun t : ℝ ↦ polyOfCoeffs m (orthogCoeffs a b (measureMoment σ) m) (t : ℂ)) =
        fun t : ℝ ↦
          polyOfCoeffs j (padCoeffs m j (orthogCoeffs a b (measureMoment σ) m)) (t : ℂ) :=
    fun m ↦ funext fun t ↦ (polyOfCoeffs_padCoeffs (Nat.lt_succ_iff.mp m.isLt) _ _).symm
  rw [hEq k, hEq ℓ, matrixInnerProd_polyOfCoeffs]
  exact orthogCoeffs_orthogonal a b (measureMoment σ) j hH k ℓ hne

/-- Existence and uniqueness of a finite sequence of monic matrix polynomials orthogonal with
respect to `matrixInnerProd σ` (Lemma L925–1012). -/
theorem orthogMatrixPoly_measure_unique {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (j : ℕ)
    (hH : (hankelMat a b (measureMoment σ) .one j).PosDef) :
    ∃! P : Fin (j + 1) → ℂ → Matrix (Fin q) (Fin q) ℂ,
      (∀ k : Fin (j + 1), IsMonicMatrixPoly k (P k)) ∧
      (∀ k ℓ : Fin (j + 1), k ≠ ℓ →
        matrixInnerProd σ (fun t ↦ P k (t : ℂ)) (fun t ↦ P ℓ (t : ℂ)) = 0) := by
  refine ⟨fun k z ↦ polyOfCoeffs k (orthogCoeffs a b (measureMoment σ) k) z,
    ⟨fun k ↦ ⟨orthogCoeffs a b (measureMoment σ) k, orthogCoeffs_last _ _ _ _, fun _ ↦ rfl⟩,
     orthogMatrixPoly_measure_orth σ j hH⟩, ?_⟩
  intro P ⟨hm, ho⟩; choose C hC using hm
  have hC_orth : ∀ k ℓ : Fin (j + 1), k ≠ ℓ →
      hankelInnerProd a b (measureMoment σ) j (padCoeffs k j (C k)) (padCoeffs ℓ j (C ℓ)) = 0 := by
    intro k ℓ hne; have h0 := ho k ℓ hne
    have hEq : ∀ m : Fin (j + 1), (fun t : ℝ ↦ P m (t : ℂ)) =
        fun t : ℝ ↦ polyOfCoeffs j (padCoeffs m j (C m)) (t : ℂ) :=
      fun m ↦ funext fun t ↦ by rw [(hC m).2, polyOfCoeffs_padCoeffs (Nat.lt_succ_iff.mp m.isLt)]
    rw [hEq k, hEq ℓ, matrixInnerProd_polyOfCoeffs] at h0; exact h0
  have huniq := orthogMatrixPoly_coeffs_unique a b (measureMoment σ) j hH C
    (fun k ↦ (hC k).1) hC_orth
  ext k z r₁ c₁; rw [(hC k).2 z, huniq k]

/-- Explicit resolvent formula `P_k(z) = \Sigma_{1,k}^* R_k(z) v_k` for any monic orthogonal
matrix polynomial sequence with respect to `matrixInnerProd σ`. -/
theorem orthogMatrixPoly_measure_eq {q : ℕ} {a b : ℝ} (σ : PosMatrixMeasure q a b) (j : ℕ)
    (hH : (hankelMat a b (measureMoment σ) .one j).PosDef)
    (P : Fin (j + 1) → ℂ → Matrix (Fin q) (Fin q) ℂ)
    (hmonic : ∀ k : Fin (j + 1), IsMonicMatrixPoly k (P k))
    (horth : ∀ k ℓ : Fin (j + 1), k ≠ ℓ →
      matrixInnerProd σ (fun t ↦ P k (t : ℂ)) (fun t ↦ P ℓ (t : ℂ)) = 0)
    (k : Fin (j + 1)) (z : ℂ) :
    P k z = (sigmaMat a b (measureMoment σ) .one k)ᴴ *
      blockShiftResolvent k q z * blockUnitVec k q := by
  obtain ⟨P₀, _, huniq⟩ := orthogMatrixPoly_measure_unique σ j hH
  have h1 := congrFun (congrFun (huniq P ⟨hmonic, horth⟩) k) z
  have h2 := congrFun (congrFun (huniq _ ⟨fun m ↦ ⟨orthogCoeffs a b (measureMoment σ) m,
    orthogCoeffs_last _ _ _ _, fun _ ↦ rfl⟩, orthogMatrixPoly_measure_orth σ j hH⟩) k) z
  rw [h1, ← h2, polyOfCoeffs_orthogCoeffs]

end OrthogonalMatrixPolynomials

end Papers.arxiv_2210_00374
