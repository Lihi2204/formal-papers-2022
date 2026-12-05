module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Grover, Sushil Singla, "A distance
   formula for tuples of operators", arXiv:2206.01503, https://arxiv.org/abs/2206.01503, DOI:
   https://doi.org/10.1016/j.laa.2022.06.002. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange
public import PaperLib.Analysis.Matrix.TensorSlotMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions, Scalar-Tuple Distance, and Introductory Variance Bounds

This module formalizes the foundational definitions, unique scalar-tuple best approximation, and
introductory variance-distance inequalities of Priyanka Grover and Sushil Singla, *A distance
formula for tuples of operators* (`arXiv:2206.01503`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_01503.scalarTuple`, `Papers.arxiv_2206_01503.shiftScalar`: scalar
  multiples $\boldsymbol{z}\boldsymbol{I}$ and shifted operator tuples
  $\boldsymbol{A} - \boldsymbol{z}\boldsymbol{I}$.
- `Papers.arxiv_2206_01503.tupleVariance`, `Papers.arxiv_2206_01503.supTupleVariance`:
  pointwise variance $\mathrm{var}_x(\boldsymbol{A}) = \|\boldsymbol{A}x\|^2 - \sum_j |\langle x,
  A_j x\rangle|^2$ and unit-sphere supremum $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A})$.
- `Papers.arxiv_2206_01503.distScalarTuple`,
  `Papers.arxiv_2206_01503.existsUnique_bestScalarApprox`,
  `Papers.arxiv_2206_01503.bestScalarApprox`, `Papers.arxiv_2206_01503.centeredTuple`:
  distance $\mathrm{dist}(\boldsymbol{A}, \mathbb{C}^d \boldsymbol{I})$, unique minimizer
  $\boldsymbol{z}^0 \in \mathbb{C}^d$, and centered tuple
  $\boldsymbol{A}^0 = \boldsymbol{A} - \boldsymbol{z}^0 \boldsymbol{I}$.
- `Papers.arxiv_2206_01503.supTupleVariance_le_distScalarTuple_sq`: introductory universal upper
  bound $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) \le \mathrm{dist}(\boldsymbol{A},
  \mathbb{C}^d \boldsymbol{I})^2$.
- `Papers.arxiv_2206_01503.IsBirkhoffJamesOrthogonalToScalars`,
  `Papers.arxiv_2206_01503.orthogPairInnerSet`, `Papers.arxiv_2206_01503.supOrthogPairNorm`:
  Birkhoff–James orthogonality to $\mathbb{C}^d \boldsymbol{I}$ and constrained orthogonal-pair
  bilinear form set and supremum.
- `Papers.arxiv_2206_01503.matrixTupleCLM`, `Papers.arxiv_2206_01503.rankOneMatrix`: matrix
  tuple Euclidean operator embedding and rank-one matrix $x_1 \bar{\otimes} x_2$.

## Source correspondence

Corresponds to `main.tex`:
- Abstract & Introduction (`main.tex:54-98`): `scalarTuple`, `shiftScalar`, `tupleVariance`,
  `supTupleVariance`, `distScalarTuple`, `tupleVariance_le_distScalarTuple_sq`,
  `supTupleVariance_le_distScalarTuple_sq` (Equation (4)).
- Introduction (`main.tex:101-104`): `existsUnique_bestScalarApprox`, `bestScalarApprox`,
  `centeredTuple`.
- Section 1 (`main.tex:110`): `rankOneMatrix`, `toEuclideanCLM_rankOneMatrix_apply`.
- Section 2 (`main.tex:288, 299-300`): `orthogPairInnerSet`, `supOrthogPairNorm`.
- Section 3, Remark 3 (`main.tex:390`): `IsBirkhoffJamesOrthogonalToScalars`,
  `isBirkhoffJamesOrthogonalToScalars_iff_bestScalarApprox_eq_zero`.

Standing Hilbert-space nontriviality `[Nontrivial H]` (for unique scalar coordinates and
unit-sphere extrema) and dimension `1 < Module.rank ℂ H` (for nonemptiness of
`orthogPairInnerSet` when `[Nonempty ι]`) are made explicit in the declarations below; see
`README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2206_01503

open ContinuousLinearMap Filter Set Topology
open scoped InnerProductSpace Matrix ComplexConjugate

/-! ### 1. Scalar Shifts and Column-Operator Identities -/

section ScalarShiftGen

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The tuple of scalar multiples of the identity operator $\boldsymbol{z}\boldsymbol{I} =
(z_j I_H)_{j \in \iota}$. -/
def scalarTuple (z : EuclideanSpace ℂ ι) : ι → H →L[ℂ] H :=
  fun j ↦ z j • ContinuousLinearMap.id ℂ H

theorem scalarTuple_def (z : EuclideanSpace ℂ ι) :
    (scalarTuple z : ι → H →L[ℂ] H) = fun j ↦ z j • ContinuousLinearMap.id ℂ H := by rfl

@[simp, grind =] theorem scalarTuple_apply (z : EuclideanSpace ℂ ι) (j : ι) :
    (scalarTuple z : ι → H →L[ℂ] H) j = z j • ContinuousLinearMap.id ℂ H := by rfl

/-- The scalar-shifted operator tuple $\boldsymbol{A} - \boldsymbol{z}\boldsymbol{I} =
(A_j - z_j I_H)_{j \in \iota}$. -/
def shiftScalar (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) : ι → H →L[ℂ] H :=
  fun j ↦ A j - z j • ContinuousLinearMap.id ℂ H

theorem shiftScalar_def (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    shiftScalar A z = fun j ↦ A j - z j • ContinuousLinearMap.id ℂ H := by rfl

@[simp, grind =] theorem shiftScalar_apply (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) (j : ι) :
    shiftScalar A z j = A j - z j • ContinuousLinearMap.id ℂ H := by rfl

@[simp] theorem shiftScalar_zero (A : ι → H →L[ℂ] H) :
    shiftScalar A 0 = A := by
  ext j x; simp

theorem shiftScalar_shiftScalar (A : ι → H →L[ℂ] H) (w z : EuclideanSpace ℂ ι) :
    shiftScalar (shiftScalar A w) z = shiftScalar A (w + z) := by
  ext j x
  simp only [shiftScalar_apply, sub_apply, add_apply, smul_apply, id_apply, PiLp.add_apply,
    add_smul]
  abel

end ScalarShiftGen

section OperatorTuples

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem columnOp_shiftScalar (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    columnOp (shiftScalar A z) = columnOp A - columnOp (scalarTuple z) := by
  ext x j; simp

/-- Pointwise norm of `columnOp (scalarTuple z)` on any vector `x : H`. -/
theorem norm_columnOp_scalarTuple_apply (z : EuclideanSpace ℂ ι) (x : H) :
    ‖columnOp (scalarTuple (H := H) z) x‖ = ‖z‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_columnOp_apply_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [norm_smul, mul_pow]

/-- On a nontrivial space `H`, the column operator norm of $\boldsymbol{z}\boldsymbol{I}$ equals
the Euclidean norm $\|\boldsymbol{z}\|_2$. -/
@[simp] theorem norm_columnOp_scalarTuple [Nontrivial H] (z : EuclideanSpace ℂ ι) :
    ‖columnOp (scalarTuple (H := H) z)‖ = ‖z‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg z) fun x ↦ by
    rw [norm_columnOp_scalarTuple_apply]) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set u : H := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hle := (columnOp (scalarTuple (H := H) z)).le_opNorm u
  rwa [norm_columnOp_scalarTuple_apply, hu, mul_one, mul_one] at hle

/-! ### 2. Variance of Operator Tuples and Introductory Bound (Equation (4)) -/

/-- The **variance** $\mathrm{var}_x(\boldsymbol{A}) = \|\boldsymbol{A} x\|^2 - \sum_{j \in \iota}
|\langle x, A_j x \rangle|^2$ of an operator tuple `A` at a vector `x : H`. -/
noncomputable def tupleVariance (A : ι → H →L[ℂ] H) (x : H) : ℝ :=
  ‖columnOp A x‖ ^ 2 - ∑ j, ‖⟪x, A j x⟫_ℂ‖ ^ 2

theorem tupleVariance_def (A : ι → H →L[ℂ] H) (x : H) :
    tupleVariance A x = ‖columnOp A x‖ ^ 2 - ∑ j, ‖⟪x, A j x⟫_ℂ‖ ^ 2 := by rfl

/-- Sum-of-components representation of `tupleVariance`. -/
theorem tupleVariance_eq_sum (A : ι → H →L[ℂ] H) (x : H) :
    tupleVariance A x = ∑ j, (‖A j x‖ ^ 2 - ‖⟪x, A j x⟫_ℂ‖ ^ 2) := by
  rw [tupleVariance_def, norm_columnOp_apply_sq, Finset.sum_sub_distrib]

private lemma norm_sub_inner_smul_sq {x y : H} (hx : ‖x‖ = 1) :
    ‖y - ⟪x, y⟫_ℂ • x‖ ^ 2 = ‖y‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  have h := @norm_sub_sq ℂ H _ _ _ y (⟪x, y⟫_ℂ • x)
  have hre : RCLike.re ⟪y, ⟪x, y⟫_ℂ • x⟫_ℂ = ‖⟪x, y⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, RCLike.re_to_complex, ← inner_conj_symm y x,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, norm_smul, hx, mul_one] at h
  linarith

/-- On any unit vector `x`, `tupleVariance A x` equals the sum of squared norms of the orthogonal
projections `A j x - ⟪x, A j x⟫_ℂ • x`. -/
theorem tupleVariance_eq_sum_norm_sub_sq {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    tupleVariance A x = ∑ j, ‖A j x - ⟪x, A j x⟫_ℂ • x‖ ^ 2 := by
  rw [tupleVariance_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (norm_sub_inner_smul_sq hx).symm

/-- On any unit vector `x`, `0 ≤ tupleVariance A x`. -/
theorem tupleVariance_nonneg_of_norm_eq_one {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    0 ≤ tupleVariance A x := by
  rw [tupleVariance_eq_sum_norm_sub_sq hx]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise bound `tupleVariance A x ≤ ‖columnOp A x‖ ^ 2`. -/
theorem tupleVariance_le_norm_columnOp_apply_sq (A : ι → H →L[ℂ] H) (x : H) :
    tupleVariance A x ≤ ‖columnOp A x‖ ^ 2 := by
  rw [tupleVariance_def]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖⟪x, A j x⟫_ℂ‖]

/-- **Scalar-shift invariance of variance** on unit vectors (`main.tex:91, 303`). -/
theorem tupleVariance_shiftScalar {A : ι → H →L[ℂ] H} (z : EuclideanSpace ℂ ι) {x : H}
    (hx : ‖x‖ = 1) :
    tupleVariance (shiftScalar A z) x = tupleVariance A x := by
  rw [tupleVariance_eq_sum_norm_sub_sq hx, tupleVariance_eq_sum_norm_sub_sq hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪x, shiftScalar A z j x⟫_ℂ = ⟪x, A j x⟫_ℂ - z j := by
    rw [shiftScalar_apply, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]
  have hvec : shiftScalar A z j x - ⟪x, shiftScalar A z j x⟫_ℂ • x =
      A j x - ⟪x, A j x⟫_ℂ • x := by
    rw [hinner, shiftScalar_apply, sub_apply, smul_apply, id_apply, sub_smul]
    abel
  rw [hvec]

/-- Conjugating each operator `A j` by a linear isometric equivalence `U : K ≃ₗᵢ[ℂ] H` transports
`tupleVariance`. -/
theorem tupleVariance_linearIsometryEquiv_conj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (U : K ≃ₗᵢ[ℂ] H) (A : ι → H →L[ℂ] H) (y : K) :
    tupleVariance (fun j ↦ (U.symm : H →L[ℂ] K) ∘L A j ∘L (U : K →L[ℂ] H)) y =
      tupleVariance A (U y) := by
  simp only [tupleVariance_eq_sum, comp_apply, LinearIsometryEquiv.coe_coe'',
    LinearIsometryEquiv.norm_map, ← U.inner_map_map, U.apply_symm_apply]

/-- The **unit-sphere supremum variance** $\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A})$. -/
noncomputable def supTupleVariance (A : ι → H →L[ℂ] H) : ℝ :=
  sSup (tupleVariance A '' {x : H | ‖x‖ = 1})

theorem supTupleVariance_def (A : ι → H →L[ℂ] H) :
    supTupleVariance A = sSup (tupleVariance A '' {x : H | ‖x‖ = 1}) := by rfl

/-- `tupleVariance A` on the unit sphere is bounded above by `‖columnOp A‖ ^ 2`. -/
theorem bddAbove_image_tupleVariance_unitSphere (A : ι → H →L[ℂ] H) :
    BddAbove (tupleVariance A '' {x : H | ‖x‖ = 1}) := by
  refine ⟨‖columnOp A‖ ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (tupleVariance_le_norm_columnOp_apply_sq A x).trans <| by
    have hle := (columnOp A).le_opNorm x
    rw [hx, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- On a nontrivial space `H`, the image of the unit sphere under `tupleVariance A` is nonempty. -/
theorem nonempty_image_tupleVariance_unitSphere [Nontrivial H] (A : ι → H →L[ℂ] H) :
    (tupleVariance A '' {x : H | ‖x‖ = 1}).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨tupleVariance A (‖v‖⁻¹ • v), ‖v‖⁻¹ • v, ?_, rfl⟩
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Every unit vector `x` satisfies `tupleVariance A x ≤ supTupleVariance A`. -/
theorem le_supTupleVariance_of_norm_eq_one {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    tupleVariance A x ≤ supTupleVariance A :=
  le_csSup (bddAbove_image_tupleVariance_unitSphere A) ⟨x, hx, rfl⟩

/-- `supTupleVariance A` is always nonnegative. -/
theorem supTupleVariance_nonneg (A : ι → H →L[ℂ] H) : 0 ≤ supTupleVariance A := by
  by_cases hH : Nontrivial H
  · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := nonempty_image_tupleVariance_unitSphere A
    exact (tupleVariance_nonneg_of_norm_eq_one hx).trans (le_supTupleVariance_of_norm_eq_one hx)
  · rw [not_nontrivial_iff_subsingleton] at hH
    have hempty : ({x : H | ‖x‖ = 1} : Set H) = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    simp [supTupleVariance_def, hempty]

/-- Shifting `A` by any scalar tuple preserves `supTupleVariance`. -/
@[simp] theorem supTupleVariance_shiftScalar (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    supTupleVariance (shiftScalar A z) = supTupleVariance A := by
  rw [supTupleVariance_def, supTupleVariance_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by rwa [tupleVariance_shiftScalar z hx] at hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by rwa [tupleVariance_shiftScalar z hx]⟩⟩

/-! ### 3. Scalar-Tuple Distance and Unique Best Scalar Approximation (`z⁰`, `A⁰`) -/

/-- The **distance** $\mathrm{dist}(\boldsymbol{A}, \mathbb{C}^d \boldsymbol{I}) =
\inf_{\boldsymbol{z} \in \mathbb{C}^\iota} \|\boldsymbol{A} - \boldsymbol{z}\boldsymbol{I}\|$ from
an operator tuple `A` to the subspace of scalar multiples of the identity. -/
noncomputable def distScalarTuple (A : ι → H →L[ℂ] H) : ℝ :=
  ⨅ z : EuclideanSpace ℂ ι, ‖columnOp (shiftScalar A z)‖

theorem distScalarTuple_def (A : ι → H →L[ℂ] H) :
    distScalarTuple A = ⨅ z : EuclideanSpace ℂ ι, ‖columnOp (shiftScalar A z)‖ := by rfl

/-- `distScalarTuple A` is bounded below by `0`. -/
theorem distScalarTuple_nonneg (A : ι → H →L[ℂ] H) : 0 ≤ distScalarTuple A :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- For every `z : EuclideanSpace ℂ ι`, `distScalarTuple A ≤ ‖columnOp (shiftScalar A z)‖`. -/
theorem distScalarTuple_le (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    distScalarTuple A ≤ ‖columnOp (shiftScalar A z)‖ :=
  ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ z

/-- In particular, `distScalarTuple A ≤ ‖columnOp A‖`. -/
theorem distScalarTuple_le_norm_columnOp (A : ι → H →L[ℂ] H) :
    distScalarTuple A ≤ ‖columnOp A‖ := by
  simpa using distScalarTuple_le A 0

/-- Shifting `A` by any scalar tuple `w` leaves `distScalarTuple` invariant. -/
@[simp] theorem distScalarTuple_shiftScalar (A : ι → H →L[ℂ] H) (w : EuclideanSpace ℂ ι) :
    distScalarTuple (shiftScalar A w) = distScalarTuple A := by
  simp only [distScalarTuple_def, shiftScalar_shiftScalar]
  exact (Equiv.addLeft w).iInf_comp (g := fun z ↦ ‖columnOp (shiftScalar A z)‖)

/-- Pointwise variance bound (`main.tex:90-96`): for every unit vector `x` and scalar tuple `z`,
`tupleVariance A x ≤ ‖columnOp (shiftScalar A z) x‖ ^ 2`. -/
theorem tupleVariance_le_norm_shiftScalar_apply_sq {A : ι → H →L[ℂ] H} (z : EuclideanSpace ℂ ι)
    {x : H} (hx : ‖x‖ = 1) :
    tupleVariance A x ≤ ‖columnOp (shiftScalar A z) x‖ ^ 2 := by
  rw [← tupleVariance_shiftScalar z hx]
  exact tupleVariance_le_norm_columnOp_apply_sq (shiftScalar A z) x

/-- Pointwise variance bound against `distScalarTuple A ^ 2` (`main.tex:97`). -/
theorem tupleVariance_le_distScalarTuple_sq {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    tupleVariance A x ≤ distScalarTuple A ^ 2 := by
  have hle : ∀ z : EuclideanSpace ℂ ι,
      Real.sqrt (tupleVariance A x) ≤ ‖columnOp (shiftScalar A z)‖ := fun z ↦ by
    rw [Real.sqrt_le_iff]
    refine ⟨norm_nonneg _, (tupleVariance_le_norm_shiftScalar_apply_sq z hx).trans ?_⟩
    have h := (columnOp (shiftScalar A z)).le_opNorm x
    rw [hx, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hinf : Real.sqrt (tupleVariance A x) ≤ distScalarTuple A := le_ciInf hle
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hinf 2
  rwa [Real.sq_sqrt (tupleVariance_nonneg_of_norm_eq_one hx)] at hsq

/-- **Universal variance-distance inequality** (Equation (4), `main.tex:86-97`): for every
operator tuple `A` on any complex normed inner product space `H`,
$\sup_{\|x\|=1} \mathrm{var}_x(\boldsymbol{A}) \le \mathrm{dist}(\boldsymbol{A},
\mathbb{C}^\iota \boldsymbol{I})^2$. -/
theorem supTupleVariance_le_distScalarTuple_sq (A : ι → H →L[ℂ] H) :
    supTupleVariance A ≤ distScalarTuple A ^ 2 := by
  by_cases hH : Nontrivial H
  · exact csSup_le (nonempty_image_tupleVariance_unitSphere A) <| by
      rintro _ ⟨x, hx, rfl⟩
      exact tupleVariance_le_distScalarTuple_sq hx
  · rw [not_nontrivial_iff_subsingleton] at hH
    have hempty : ({x : H | ‖x‖ = 1} : Set H) = ∅ := by
      ext x; simp [Subsingleton.elim x 0]
    simp [supTupleVariance_def, hempty, sq_nonneg]

/-- Uniform-convexity parallelogram inequality for scalar shifts on a nontrivial inner product
space: $2\|\boldsymbol{B}\|^2 + 2\|\boldsymbol{w}\|_2^2 \le \|\boldsymbol{B} + \boldsymbol{w}
\boldsymbol{I}\|^2 + \|\boldsymbol{B} - \boldsymbol{w}\boldsymbol{I}\|^2$. -/
theorem two_mul_norm_columnOp_sq_add_le [Nontrivial H] (B : ι → H →L[ℂ] H)
    (w : EuclideanSpace ℂ ι) :
    2 * ‖columnOp B‖ ^ 2 + 2 * ‖w‖ ^ 2 ≤
      ‖columnOp (shiftScalar B (-w))‖ ^ 2 + ‖columnOp (shiftScalar B w)‖ ^ 2 := by
  set M : ℝ := ‖columnOp (shiftScalar B (-w))‖ ^ 2 + ‖columnOp (shiftScalar B w)‖ ^ 2
  have hpt : ∀ u : H, ‖u‖ = 1 → 2 * ‖columnOp B u‖ ^ 2 + 2 * ‖w‖ ^ 2 ≤ M := fun u hu ↦ by
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ)
      (columnOp B u) (columnOp (scalarTuple w) u)
    have hplus : columnOp B u + columnOp (scalarTuple w) u =
        columnOp (shiftScalar B (-w)) u := by
      ext j; simp [shiftScalar_apply, scalarTuple_apply, sub_eq_add_neg]
    have hminus : columnOp B u - columnOp (scalarTuple w) u =
        columnOp (shiftScalar B w) u := by
      ext j; simp [shiftScalar_apply, scalarTuple_apply]
    rw [hplus, hminus, norm_columnOp_scalarTuple_apply, hu, mul_one] at hpar
    have h1 : ‖columnOp (shiftScalar B (-w)) u‖ ^ 2 ≤ ‖columnOp (shiftScalar B (-w))‖ ^ 2 := by
      have h := (columnOp (shiftScalar B (-w))).le_opNorm u
      rw [hu, mul_one] at h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have h2 : ‖columnOp (shiftScalar B w) u‖ ^ 2 ≤ ‖columnOp (shiftScalar B w)‖ ^ 2 := by
      have h := (columnOp (shiftScalar B w)).le_opNorm u
      rw [hu, mul_one] at h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
  have hM_sub : 0 ≤ M - 2 * ‖w‖ ^ 2 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    linarith [hpt (‖v‖⁻¹ • v) hu, sq_nonneg ‖columnOp B (‖v‖⁻¹ • v)‖]
  have hnorm_le : ‖columnOp B‖ ≤ Real.sqrt ((M - 2 * ‖w‖ ^ 2) / 2) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · set u : H := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hxu : x = ((‖x‖ : ℝ) : ℂ) • u := by
        rw [Complex.coe_smul]
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hu_le : ‖columnOp B u‖ ≤ Real.sqrt ((M - 2 * ‖w‖ ^ 2) / 2) := by
        rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
        linarith [hpt u hu]
      calc ‖columnOp B x‖ = ‖x‖ * ‖columnOp B u‖ := by
            conv_lhs => rw [hxu]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
        _ ≤ ‖x‖ * Real.sqrt ((M - 2 * ‖w‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hu_le (norm_nonneg x)
        _ = Real.sqrt ((M - 2 * ‖w‖ ^ 2) / 2) * ‖x‖ := mul_comm _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- **Existence and uniqueness of the best scalar-tuple approximation** $\boldsymbol{z}^0 \in
\mathbb{C}^\iota$ (`main.tex:104`): on any nontrivial complex normed inner product space `H`, there
is a unique `z₀ : EuclideanSpace ℂ ι` minimizing `‖columnOp (shiftScalar A z)‖`. -/
theorem existsUnique_bestScalarApprox [Nontrivial H] (A : ι → H →L[ℂ] H) :
    ∃! z₀ : EuclideanSpace ℂ ι, ∀ z : EuclideanSpace ℂ ι,
      ‖columnOp (shiftScalar A z₀)‖ ≤ ‖columnOp (shiftScalar A z)‖ := by
  set f : EuclideanSpace ℂ ι → ℝ := fun z ↦ ‖columnOp (shiftScalar A z)‖
  have hf_cont : Continuous f := by
    refine Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have hdiff : columnOp (shiftScalar A w) - columnOp (shiftScalar A z) =
        columnOp (scalarTuple (H := H) (z - w)) := by
      ext x j
      simp only [sub_apply, columnOp_apply, shiftScalar_apply, scalarTuple_apply, smul_apply,
        id_apply, PiLp.sub_apply, sub_smul]
      abel
    calc |f w - f z|
        ≤ ‖columnOp (shiftScalar A w) - columnOp (shiftScalar A z)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖z - w‖ := by rw [hdiff, norm_columnOp_scalarTuple]
      _ = ‖w - z‖ := norm_sub_rev z w
      _ < ε := by rwa [dist_eq_norm] at hw
  set R : ℝ := 2 * ‖columnOp A‖
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ ι) R) :=
    ProperSpace.isCompact_closedBall 0 R
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℂ ι) R).Nonempty :=
    Metric.nonempty_closedBall.mpr (by positivity)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hf_cont.continuousOn
  have hz₀_all : ∀ z : EuclideanSpace ℂ ι, f z₀ ≤ f z := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ ι) R
    · exact hz₀_min hz
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have h0_mem : (0 : EuclideanSpace ℂ ι) ∈ Metric.closedBall (0 : EuclideanSpace ℂ ι) R := by
        simp [R, norm_nonneg]
      have hf0 : f z₀ ≤ ‖columnOp A‖ := (hz₀_min h0_mem).trans_eq (by simp [f])
      have hrev : ‖z‖ - ‖columnOp A‖ ≤ f z := by
        have h := norm_sub_norm_le (columnOp (scalarTuple (H := H) z)) (columnOp A)
        rw [norm_columnOp_scalarTuple, ← norm_neg (columnOp _ - _), neg_sub] at h
        simpa [f, columnOp_shiftScalar] using h
      linarith
  refine ⟨z₀, hz₀_all, fun z₁ hz₁ ↦ ?_⟩
  have heq : f z₁ = f z₀ := le_antisymm (hz₁ z₀) (hz₀_all z₁)
  set m : EuclideanSpace ℂ ι := (2 : ℝ)⁻¹ • (z₀ + z₁)
  set w : EuclideanSpace ℂ ι := (2 : ℝ)⁻¹ • (z₁ - z₀)
  have hm_neg : shiftScalar (shiftScalar A m) (-w) = shiftScalar A z₀ := by
    rw [shiftScalar_shiftScalar]; congr 1; ext j
    dsimp only [m, w]
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
      Complex.real_smul]
    push_cast; ring
  have hm_pos : shiftScalar (shiftScalar A m) w = shiftScalar A z₁ := by
    rw [shiftScalar_shiftScalar]; congr 1; ext j
    dsimp only [m, w]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul]
    push_cast; ring
  have hpar := two_mul_norm_columnOp_sq_add_le (shiftScalar A m) w
  rw [hm_neg, hm_pos] at hpar
  have hfm : f z₀ ≤ f m := hz₀_all m
  have hfm_sq : f z₀ ^ 2 ≤ f m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfm 2
  have heq_sq : f z₁ ^ 2 = f z₀ ^ 2 := by rw [heq]
  have hw0 : ‖w‖ ^ 2 ≤ 0 := by
    change 2 * f m ^ 2 + 2 * ‖w‖ ^ 2 ≤ f z₀ ^ 2 + f z₁ ^ 2 at hpar
    linarith
  have hw_eq : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw0 (sq_nonneg _)))
  have hsub : z₁ - z₀ = 0 := (smul_eq_zero.mp hw_eq).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub

/-- The unique scalar-tuple minimizer $\boldsymbol{z}^0 \in \mathbb{C}^\iota$ satisfying
$\mathrm{dist}(\boldsymbol{A}, \mathbb{C}^\iota \boldsymbol{I}) =
\|\boldsymbol{A} - \boldsymbol{z}^0 \boldsymbol{I}\|$ (`main.tex:104`). -/
noncomputable def bestScalarApprox [Nontrivial H] (A : ι → H →L[ℂ] H) : EuclideanSpace ℂ ι :=
  (existsUnique_bestScalarApprox A).choose

/-- Minimizing property of `bestScalarApprox A`. -/
theorem bestScalarApprox_spec [Nontrivial H] (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    ‖columnOp (shiftScalar A (bestScalarApprox A))‖ ≤ ‖columnOp (shiftScalar A z)‖ :=
  (existsUnique_bestScalarApprox A).choose_spec.1 z

/-- Uniqueness of `bestScalarApprox A`. -/
theorem eq_bestScalarApprox_of_forall_le [Nontrivial H] {A : ι → H →L[ℂ] H}
    {z₀ : EuclideanSpace ℂ ι}
    (hz₀ : ∀ z, ‖columnOp (shiftScalar A z₀)‖ ≤ ‖columnOp (shiftScalar A z)‖) :
    z₀ = bestScalarApprox A :=
  (existsUnique_bestScalarApprox A).choose_spec.2 z₀ hz₀

/-- The centered operator tuple $\boldsymbol{A}^0 = \boldsymbol{A} - \boldsymbol{z}^0\boldsymbol{I}$
(`main.tex:104`). -/
noncomputable def centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) : ι → H →L[ℂ] H :=
  shiftScalar A (bestScalarApprox A)

theorem centeredTuple_def [Nontrivial H] (A : ι → H →L[ℂ] H) :
    centeredTuple A = shiftScalar A (bestScalarApprox A) := by rfl

@[simp, grind =] theorem centeredTuple_apply [Nontrivial H] (A : ι → H →L[ℂ] H) (j : ι) :
    centeredTuple A j = A j - (bestScalarApprox A j) • ContinuousLinearMap.id ℂ H := by rfl

/-- On a nontrivial space `H`, `‖columnOp (centeredTuple A)‖ = distScalarTuple A`, so the minimum
in $\mathrm{dist}(\boldsymbol{A}, \mathbb{C}^\iota \boldsymbol{I})$ is attained at
`bestScalarApprox A`. -/
@[simp] theorem norm_columnOp_centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) :
    ‖columnOp (centeredTuple A)‖ = distScalarTuple A :=
  le_antisymm (le_ciInf (bestScalarApprox_spec A)) (distScalarTuple_le A (bestScalarApprox A))

/-- For every `z : EuclideanSpace ℂ ι`,
`‖columnOp (centeredTuple A)‖ ≤ ‖columnOp (shiftScalar (centeredTuple A) z)‖`. -/
theorem norm_columnOp_centeredTuple_le_shiftScalar [Nontrivial H] (A : ι → H →L[ℂ] H)
    (z : EuclideanSpace ℂ ι) :
    ‖columnOp (centeredTuple A)‖ ≤ ‖columnOp (shiftScalar (centeredTuple A) z)‖ := by
  rw [centeredTuple_def, shiftScalar_shiftScalar]
  exact bestScalarApprox_spec A (bestScalarApprox A + z)

/-- Variance at any unit vector is unchanged upon replacing `A` by `centeredTuple A`. -/
theorem tupleVariance_centeredTuple [Nontrivial H] {A : ι → H →L[ℂ] H} {x : H} (hx : ‖x‖ = 1) :
    tupleVariance (centeredTuple A) x = tupleVariance A x :=
  tupleVariance_shiftScalar (bestScalarApprox A) hx

/-- `supTupleVariance (centeredTuple A) = supTupleVariance A`. -/
@[simp] theorem supTupleVariance_centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) :
    supTupleVariance (centeredTuple A) = supTupleVariance A :=
  supTupleVariance_shiftScalar A (bestScalarApprox A)

/-! ### 4. Birkhoff–James Orthogonality and Constrained Orthogonal-Pair Forms -/

/-- **Birkhoff–James orthogonality** of an operator tuple `A` to the scalar-identity subspace
$\mathbb{C}^\iota \boldsymbol{I}$ (`main.tex:111, 325, 390`):
$\|\boldsymbol{A} - \boldsymbol{z}\boldsymbol{I}\| \ge \|\boldsymbol{A}\|$ for all
$\boldsymbol{z} \in \mathbb{C}^\iota$. -/
def IsBirkhoffJamesOrthogonalToScalars (A : ι → H →L[ℂ] H) : Prop :=
  ∀ z : EuclideanSpace ℂ ι, ‖columnOp A‖ ≤ ‖columnOp (shiftScalar A z)‖

theorem isBirkhoffJamesOrthogonalToScalars_def (A : ι → H →L[ℂ] H) :
    IsBirkhoffJamesOrthogonalToScalars A =
      (∀ z : EuclideanSpace ℂ ι, ‖columnOp A‖ ≤ ‖columnOp (shiftScalar A z)‖) := by rfl

@[simp, grind =] theorem isBirkhoffJamesOrthogonalToScalars_iff {A : ι → H →L[ℂ] H} :
    IsBirkhoffJamesOrthogonalToScalars A ↔
      ∀ z : EuclideanSpace ℂ ι, ‖columnOp A‖ ≤ ‖columnOp (shiftScalar A z)‖ := by rfl

/-- `IsBirkhoffJamesOrthogonalToScalars A` holds if and only if `distScalarTuple A = ‖columnOp A‖`
(`0` is a best scalar-tuple approximation to `A`, `main.tex:390`). -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_distScalarTuple_eq (A : ι → H →L[ℂ] H) :
    IsBirkhoffJamesOrthogonalToScalars A ↔ distScalarTuple A = ‖columnOp A‖ :=
  ⟨fun h ↦ le_antisymm (distScalarTuple_le_norm_columnOp A) (le_ciInf h),
    fun h z ↦ h ▸ distScalarTuple_le A z⟩

/-- On a nontrivial space `H`, `IsBirkhoffJamesOrthogonalToScalars A` holds if and only if the
unique minimizer `bestScalarApprox A` is `0` (`main.tex:390`, Remark 3). -/
theorem isBirkhoffJamesOrthogonalToScalars_iff_bestScalarApprox_eq_zero [Nontrivial H]
    (A : ι → H →L[ℂ] H) :
    IsBirkhoffJamesOrthogonalToScalars A ↔ bestScalarApprox A = 0 := by
  refine ⟨fun h ↦ (eq_bestScalarApprox_of_forall_le fun z ↦ ?_).symm,
    fun h0 z ↦ ?_⟩
  · simpa using h z
  · have h := bestScalarApprox_spec A z
    rwa [h0, shiftScalar_zero] at h

/-- `centeredTuple A` is always Birkhoff–James orthogonal to $\mathbb{C}^\iota \boldsymbol{I}$. -/
theorem isBirkhoffJamesOrthogonalToScalars_centeredTuple [Nontrivial H] (A : ι → H →L[ℂ] H) :
    IsBirkhoffJamesOrthogonalToScalars (centeredTuple A) :=
  norm_columnOp_centeredTuple_le_shiftScalar A

/-- The **constrained orthogonal-pair bilinear form set** (`main.tex:299-300, 384-386`):
`⟪columnOp A x, y⟫_ℂ` over unit `x : H` and unit `y : PiLp 2 (fun _ : ι ↦ H)` with
`⟪x, y j⟫_ℂ = 0` for all `j`. -/
def orthogPairInnerSet (A : ι → H →L[ℂ] H) : Set ℂ :=
  {w : ℂ | ∃ (x : H) (y : PiLp 2 (fun _ : ι ↦ H)),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ j, ⟪x, y j⟫_ℂ = 0) ∧ w = ⟪columnOp A x, y⟫_ℂ}

theorem orthogPairInnerSet_def (A : ι → H →L[ℂ] H) :
    orthogPairInnerSet A = {w : ℂ | ∃ (x : H) (y : PiLp 2 (fun _ : ι ↦ H)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ j, ⟪x, y j⟫_ℂ = 0) ∧ w = ⟪columnOp A x, y⟫_ℂ} := by rfl

@[simp, grind =] theorem mem_orthogPairInnerSet_iff {A : ι → H →L[ℂ] H} {w : ℂ} :
    w ∈ orthogPairInnerSet A ↔ ∃ (x : H) (y : PiLp 2 (fun _ : ι ↦ H)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ j, ⟪x, y j⟫_ℂ = 0) ∧ w = ⟪columnOp A x, y⟫_ℂ := by rfl

/-- Shifting `A` by any scalar tuple leaves `orthogPairInnerSet` invariant. -/
@[simp] theorem orthogPairInnerSet_shiftScalar (A : ι → H →L[ℂ] H) (z : EuclideanSpace ℂ ι) :
    orthogPairInnerSet (shiftScalar A z) = orthogPairInnerSet A := by
  ext w
  simp only [mem_orthogPairInnerSet_iff]
  refine ⟨fun ⟨x, y, hx, hy, horth, hw⟩ ↦ ⟨x, y, hx, hy, horth, ?_⟩,
    fun ⟨x, y, hx, hy, horth, hw⟩ ↦ ⟨x, y, hx, hy, horth, ?_⟩⟩ <;>
  · rw [hw, inner_columnOp_apply, inner_columnOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [shiftScalar_apply, inner_sub_left, inner_smul_left, horth j]

/-- The **constrained orthogonal-pair supremum** (`main.tex:299-300`):
$\sup \{ |\langle \boldsymbol{A} x | \boldsymbol{y} \rangle| : \|x\| = \|\boldsymbol{y}\| = 1,\
\forall j,\ \langle x | y_j \rangle = 0 \}$. -/
noncomputable def supOrthogPairNorm (A : ι → H →L[ℂ] H) : ℝ :=
  sSup ((‖·‖) '' orthogPairInnerSet A)

theorem supOrthogPairNorm_def (A : ι → H →L[ℂ] H) :
    supOrthogPairNorm A = sSup ((‖·‖) '' orthogPairInnerSet A) := by rfl

/-- Every element `w ∈ orthogPairInnerSet A` satisfies `‖w‖ ≤ distScalarTuple A`
(`main.tex:317`). -/
theorem norm_le_distScalarTuple_of_mem_orthogPairInnerSet {A : ι → H →L[ℂ] H} {w : ℂ}
    (hw : w ∈ orthogPairInnerSet A) : ‖w‖ ≤ distScalarTuple A := by
  refine le_ciInf fun z ↦ ?_
  rw [← orthogPairInnerSet_shiftScalar A z] at hw
  obtain ⟨x, y, hx, hy, -, rfl⟩ := hw
  calc ‖⟪columnOp (shiftScalar A z) x, y⟫_ℂ‖
      ≤ ‖columnOp (shiftScalar A z) x‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ (‖columnOp (shiftScalar A z)‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((columnOp (shiftScalar A z)).le_opNorm x) (norm_nonneg y)
    _ = ‖columnOp (shiftScalar A z)‖ := by rw [hx, hy, mul_one, mul_one]

/-- `(‖·‖) '' orthogPairInnerSet A` is bounded above by `distScalarTuple A`. -/
theorem bddAbove_image_norm_orthogPairInnerSet (A : ι → H →L[ℂ] H) :
    BddAbove ((‖·‖) '' orthogPairInnerSet A) :=
  ⟨distScalarTuple A,
    by rintro _ ⟨w, hw, rfl⟩; exact norm_le_distScalarTuple_of_mem_orthogPairInnerSet hw⟩

/-- Whenever `1 < Module.rank ℂ H`, for every unit vector `x : H` there exists a unit vector
`u : H` orthogonal to `x` (without requiring completeness of `H`). -/
theorem exists_unit_inner_eq_zero_of_one_lt_rank (hrank : 1 < Module.rank ℂ H) {x : H}
    (hx : ‖x‖ = 1) : ∃ u : H, ‖u‖ = 1 ∧ ⟪x, u⟫_ℂ = 0 := by
  have hne_top : Submodule.span ℂ ({x} : Set H) ≠ ⊤ := by
    intro htop
    have hle : Module.rank ℂ H ≤ 1 := by
      rw [← rank_top ℂ H, ← htop]
      simpa using rank_span_le ({x} : Set H)
    exact not_le_of_gt hrank hle
  obtain ⟨v, hv⟩ : ∃ v : H, v ∉ Submodule.span ℂ ({x} : Set H) := by
    by_contra hall; push Not at hall
    exact hne_top (eq_top_iff.mpr fun y _ ↦ hall y)
  set w : H := v - ⟪x, v⟫_ℂ • x
  have hw_ne : w ≠ 0 := fun hw0 ↦
    hv (sub_eq_zero.mp hw0 ▸
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x)))
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
  rw [← Complex.coe_smul, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one, sub_self, mul_zero]

/-- When `[Nonempty ι]` and `1 < Module.rank ℂ H`, `orthogPairInnerSet A` is genuinely nonempty. -/
theorem orthogPairInnerSet_nonempty [Nonempty ι] (hrank : 1 < Module.rank ℂ H)
    (A : ι → H →L[ℂ] H) : (orthogPairInnerSet A).Nonempty := by
  classical
  have hN : Nontrivial H := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hrank)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set x : H := ‖v‖⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨u, hu, hxu⟩ := exists_unit_inner_eq_zero_of_one_lt_rank hrank hx
  let j₀ : ι := Classical.arbitrary ι
  set y : PiLp 2 (fun _ : ι ↦ H) := PiLp.single 2 j₀ u
  have hy : ‖y‖ = 1 := by rw [PiLp.norm_single, hu]
  refine ⟨⟪columnOp A x, y⟫_ℂ, x, y, hx, hy, fun j ↦ ?_, rfl⟩
  simp only [y, PiLp.single_apply]
  split_ifs with h
  · exact hxu
  · simp

/-- Universal inequality `supOrthogPairNorm A ≤ distScalarTuple A` (`main.tex:317`). -/
theorem supOrthogPairNorm_le_distScalarTuple (A : ι → H →L[ℂ] H) :
    supOrthogPairNorm A ≤ distScalarTuple A := by
  rcases (orthogPairInnerSet A).eq_empty_or_nonempty with hempty | hne
  · simp [supOrthogPairNorm_def, hempty, distScalarTuple_nonneg]
  · exact csSup_le (hne.image _) <| by
      rintro _ ⟨w, hw, rfl⟩
      exact norm_le_distScalarTuple_of_mem_orthogPairInnerSet hw

end OperatorTuples

/-! ### 5. Matrix Tuple Embedding and Rank-One Operator $x_1 \bar{\otimes} x_2$ -/

section MatrixTupleEmbed

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- Canonical embedding of a complex matrix tuple `A : ι → Matrix n n ℂ` as a tuple of continuous
linear operators on `EuclideanSpace ℂ n`. -/
noncomputable def matrixTupleCLM (A : ι → Matrix n n ℂ) :
    ι → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A j)

theorem matrixTupleCLM_def (A : ι → Matrix n n ℂ) :
    matrixTupleCLM A = fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) := by rfl

@[simp, grind =] theorem matrixTupleCLM_apply (A : ι → Matrix n n ℂ) (j : ι) :
    matrixTupleCLM A j = Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) := by rfl

@[simp] theorem matrixTupleCLM_sub_smul_one (A : ι → Matrix n n ℂ) (z : EuclideanSpace ℂ ι) :
    matrixTupleCLM (fun j ↦ A j - z j • (1 : Matrix n n ℂ)) =
      shiftScalar (matrixTupleCLM A) z := by
  ext j x a
  simp [matrixTupleCLM_apply, shiftScalar_apply, map_sub, map_smul]

end MatrixTupleEmbed

section RankOneDef

variable {n : Type*}

/-- The **rank-one matrix** $x_1 \bar{\otimes} x_2 \in M_n(\mathbb{C})$ (`main.tex:110`) acting on
`EuclideanSpace ℂ n` via $(x_1 \bar{\otimes} x_2)(y) = \langle x_2, y \rangle x_1$. -/
def rankOneMatrix (x₁ x₂ : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.of fun a b ↦ x₁ a * conj (x₂ b)

theorem rankOneMatrix_def (x₁ x₂ : EuclideanSpace ℂ n) :
    rankOneMatrix x₁ x₂ = Matrix.of fun a b ↦ x₁ a * conj (x₂ b) := by rfl

@[simp, grind =] theorem rankOneMatrix_apply (x₁ x₂ : EuclideanSpace ℂ n) (a b : n) :
    rankOneMatrix x₁ x₂ a b = x₁ a * conj (x₂ b) := by rfl

end RankOneDef

section RankOneTrace

variable {n : Type*} [Fintype n]

/-- Trace of `rankOneMatrix x₁ x₂` equals `⟪x₂, x₁⟫_ℂ`. -/
@[simp] theorem trace_rankOneMatrix (x₁ x₂ : EuclideanSpace ℂ n) :
    (rankOneMatrix x₁ x₂).trace = ⟪x₂, x₁⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply]

end RankOneTrace

section RankOneCLM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `(rankOneMatrix x₁ x₂).toEuclideanCLM y = ⟪x₂, y⟫_ℂ • x₁`, matching `(x₁ ⊗̄ x₂)(y) = ⟨x₂|y⟩ x₁`
in `main.tex:110`. -/
theorem toEuclideanCLM_rankOneMatrix_apply (x₁ x₂ y : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (rankOneMatrix x₁ x₂) y = ⟪x₂, y⟫_ℂ • x₁ := by
  ext a
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [rankOneMatrix_apply, RCLike.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Trace of `B * rankOneMatrix x₁ x₂` equals `⟪x₂, B.toEuclideanCLM x₁⟫_ℂ`. -/
theorem trace_mul_rankOneMatrix (B : Matrix n n ℂ) (x₁ x₂ : EuclideanSpace ℂ n) :
    (B * rankOneMatrix x₁ x₂).trace = ⟪x₂, Matrix.toEuclideanCLM (𝕜 := ℂ) B x₁⟫_ℂ := by
  rw [Matrix.trace, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, RCLike.inner_apply, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [rankOneMatrix_apply]
  ring

end RankOneCLM

end Papers.arxiv_2206_01503
