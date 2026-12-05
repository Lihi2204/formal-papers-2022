module

/- Source paper attribution (adapted work):
   Adapted from: Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo,
   "Hessenberg-Sobolev matrices and Favard type theorems", arXiv:2206.05612 (v1, 2022-06-11),
   https://arxiv.org/abs/2206.05612. Copyright (c) 2022 Héctor Pijeira-Cabrera,
   Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Measure.Support

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Infinite Hankel-Sobolev Matrices, Hessenberg Operators, and Sobolev Inner Products

Foundational definitions and APIs for Pijeira-Cabrera, Decalo-Salgado, and Pérez-Yzquierdo,
*Hessenberg-Sobolev matrices and Favard type theorems* (arXiv:2206.05612v1):
1. **Infinite real matrices & finite-support products** (`namespace Matrix`): $m$-diagonal offset
   predicate, leading principal truncations, determinantal positive-definiteness orders, finite-sum
   infinite matrix multiplication (reusing `IsRowFinite` and `IsColFinite`), three
   associativity laws, lower-triangular truncation, inverses, and powers.
2. **Shifts, Hankel-Sobolev matrices, and $\Phi$** (`namespace Matrix`): upper/lower shifts,
   infinite diagonal and Hankel matrices, Sobolev diagonals, Hankel-Sobolev terms/sums, index and
   lacunarity predicates, and the linear difference operator `phiOp` / `phiLinearMap`.
3. **Lower Hessenberg matrices and $\Psi$** (`namespace Matrix`): lower/monic/non-degenerate/upper
   Hessenberg predicates, row-finiteness, and `psiOp`.
4. **Sobolev inner products and measure tuples** (`namespace MeasureTheory`): classes
   $\mathfrak{M}_d$ and $\mathfrak{M}_\infty$, Sobolev inner products/norms, the Sobolev moment
   matrix and its Hankel-Sobolev decomposition, and continuous/discrete/discrete-continuous and
   lacunarity predicates.

## Main declarations

* `IsDiagOffset`, `prefixSubmatrix`, `IsPosDefInfiniteOrder`,
  `IsPosDefOfOrder`, `IsInfMulDefined`, `infMul`, `IsInfRightInverse`,
  `IsInfTwoSidedInverse`, `infPow`.
* `upperShift`, `lowerShift`, `upperShiftNegPow`, `infDiag`,
  `IsInfHankel`, `isInfHankel_iff_upperShift_comm`, `infHankelOfSeq`,
  `sobolevDiag`, `hankelSobolevTerm`, `hankelSobolevSum`,
  `IsHankelSobolev`, `IsHankelSobolevOfIndex`, `IsHankelSobolevInfiniteIndex`,
  `IsNonLacunaryHankelSobolevOfIndex`, `IsLacunaryHankelSobolevOfIndex`,
  `phiOp`, `phiLinearMap`.
* `IsLowerHessenberg`, `IsMonicLowerHessenberg`, `IsNonDegenerateHessenberg`,
  `IsUpperHessenberg`, `psiOp`.
* `InSobolevClassM`, `InSobolevClassMInf`,
  `sobolevPolyInner`, `sobolevPolyNorm`,
  `sobolevPolyInnerInf`, `sobolevMomentMatrix`,
  `sobolevMomentMatrix_eq_sum_hankelSobolevTerm`,
  `sobolevPolyInner_eq_sum_sobolevMomentMatrix`,
  `IsContinuousSobolevTuple`, `IsDiscreteSobolevTuple`,
  `IsDiscreteContSobolevTuple`, `IsNonLacunarySobolevTuple`,
  `IsLacunarySobolevTuple`.

## Source correspondence

* `main.tex`: `\label{UpperShift}`, `\label{HankelCond}`,
  `\label{Hankel-Sobolev}`, `\label{Phi-operator}`, `\label{InfLowerHess}`, `\label{Psi-operator}`,
  `\label{Sob-InnerP}`, `\label{L2-InnerP}`, `\label{Sob-InnerP-2}`.
-/

@[expose] public section

namespace Papers.arxiv_2206_05612

open Finset Function Polynomial Matrix MeasureTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Infinite Real Matrices, Truncations, Determinantal Orders, and Finite-Support Products -/


private lemma finite_support_of_ne_zero {f : ℕ → ℝ} (c : ℕ) (hc : ∀ k, k ≠ c → f k = 0) :
    {k : ℕ | f k ≠ 0}.Finite :=
  (Set.finite_singleton c).subset fun k hk ↦
    Set.mem_singleton_iff.mpr (by by_contra hne; exact hk (hc k hne))

private lemma finite_support_of_gt_zero {f : ℕ → ℝ} (N : ℕ) (hN : ∀ k, N < k → f k = 0) :
    {k : ℕ | f k ≠ 0}.Finite :=
  (Finset.range (N + 1)).finite_toSet.subset fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra hle; exact hk (hN k (by omega))))

/-- An infinite real matrix `A : Matrix ℕ ℕ ℝ` is an *$m$-diagonal matrix* (`m : ℤ`) if all of its
nonzero entries lie on the $m$-diagonal `j = i + m`. -/
def IsDiagOffset (m : ℤ) (A : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + m → A i j = 0
lemma isDiagOffset_def (m : ℤ) (A : Matrix ℕ ℕ ℝ) :
    IsDiagOffset m A = ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + m → A i j = 0 := rfl
@[simp, grind =] theorem isDiagOffset_iff {m : ℤ} {A : Matrix ℕ ℕ ℝ} :
    IsDiagOffset m A ↔ ∀ i j : ℕ, (j : ℤ) ≠ (i : ℤ) + m → A i j = 0 := Iff.rfl

/-- The `0`-diagonal matrices are precisely the diagonal infinite matrices (`Matrix.IsDiag`). -/
theorem isDiagOffset_zero_iff_isDiag {A : Matrix ℕ ℕ ℝ} : IsDiagOffset 0 A ↔ A.IsDiag :=
  ⟨fun h _ _ hij ↦ h _ _ (by omega), fun h _ _ hij ↦ h (by omega)⟩

/-- Leading $n \times n$ principal truncation `[A]_n` of an infinite real matrix `A`. -/
def prefixSubmatrix (A : Matrix ℕ ℕ ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ A i j
lemma prefixSubmatrix_def (A : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix A) n = Matrix.of fun i j : Fin n ↦ A i j := rfl
@[simp, grind =] theorem prefixSubmatrix_apply (A : Matrix ℕ ℕ ℝ) (n : ℕ) (i j : Fin n) :
    (prefixSubmatrix A) n i j = A i j := rfl
@[simp] theorem prefixSubmatrix_zero (n : ℕ) : prefixSubmatrix (0 : Matrix ℕ ℕ ℝ) n = 0 := rfl
@[simp] theorem prefixSubmatrix_one_matrix (n : ℕ) :
    prefixSubmatrix (1 : Matrix ℕ ℕ ℝ) n = 1 := by ext i j; simp [Matrix.one_apply, Fin.ext_iff]
@[simp] theorem prefixSubmatrix_transpose (A : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix Aᵀ) n = ((prefixSubmatrix A) n)ᵀ := rfl
@[simp] theorem prefixSubmatrix_add (A B : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix (A + B)) n = (prefixSubmatrix A) n + (prefixSubmatrix B) n := rfl
@[simp] theorem prefixSubmatrix_sub (A B : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix (A - B)) n = (prefixSubmatrix A) n - (prefixSubmatrix B) n := rfl
@[simp] theorem prefixSubmatrix_neg (A : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix (-A)) n = -(prefixSubmatrix A) n := rfl
@[simp] theorem prefixSubmatrix_smul (c : ℝ) (A : Matrix ℕ ℕ ℝ) (n : ℕ) :
    (prefixSubmatrix (c • A)) n = c • (prefixSubmatrix A) n := rfl
theorem isLowerTriangular_prefixSubmatrix {L : Matrix ℕ ℕ ℝ} (hL : L.IsLowerTriangular) (n : ℕ) :
    ((prefixSubmatrix L) n).IsLowerTriangular := fun _ _ hij ↦ hL (Fin.lt_def.mp hij)

/-- An infinite real matrix `A` is *positive definite of infinite order* if `det([A]_n) > 0` for
every `n ≥ 1`. -/
def IsPosDefInfiniteOrder (A : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ((prefixSubmatrix A) n).det
lemma isPosDefInfiniteOrder_def (A : Matrix ℕ ℕ ℝ) :
    (IsPosDefInfiniteOrder A) = ∀ n : ℕ, 1 ≤ n → 0 < ((prefixSubmatrix A) n).det := rfl
@[simp, grind =] theorem isPosDefInfiniteOrder_iff {A : Matrix ℕ ℕ ℝ} :
    (IsPosDefInfiniteOrder A) ↔ ∀ n : ℕ, 1 ≤ n → 0 < ((prefixSubmatrix A) n).det := Iff.rfl

/-- An infinite real matrix `A` is *positive definite of order `k`* if `det([A]_n) > 0` for all
`1 ≤ n ≤ k` and `det([A]_n) = 0` for all `n > k`. -/
def IsPosDefOfOrder (A : Matrix ℕ ℕ ℝ) (k : ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < ((prefixSubmatrix A) n).det) ∧
    ∀ n : ℕ, k < n → ((prefixSubmatrix A) n).det = 0
lemma isPosDefOfOrder_def (A : Matrix ℕ ℕ ℝ) (k : ℕ) :
    (IsPosDefOfOrder A) k = ((∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < ((prefixSubmatrix A) n).det) ∧
      ∀ n : ℕ, k < n → ((prefixSubmatrix A) n).det = 0) := rfl
@[simp, grind =] theorem isPosDefOfOrder_iff {A : Matrix ℕ ℕ ℝ} {k : ℕ} :
    (IsPosDefOfOrder A) k ↔ (∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < ((prefixSubmatrix A) n).det) ∧
      ∀ n : ℕ, k < n → ((prefixSubmatrix A) n).det = 0 := Iff.rfl
theorem IsPosDefInfiniteOrder.not_isPosDefOfOrder {A : Matrix ℕ ℕ ℝ}
    (hA : (IsPosDefInfiniteOrder A)) (k : ℕ) : ¬ (IsPosDefOfOrder A) k := fun hk ↦
  (hA (k + 1) (by omega)).ne' (hk.2 (k + 1) (by omega))

/-- Infinite matrix multiplication of `A` and `B` has finitely many nonzero summands in every
entry `(i, j)`. -/
def IsInfMulDefined (A B : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ i j : ℕ, (Function.support fun k : ℕ ↦ A i k * B k j).Finite
lemma isInfMulDefined_def (A B : Matrix ℕ ℕ ℝ) :
    IsInfMulDefined A B = ∀ i j : ℕ, (Function.support fun k : ℕ ↦ A i k * B k j).Finite := rfl
@[simp, grind =] theorem isInfMulDefined_iff {A B : Matrix ℕ ℕ ℝ} :
    IsInfMulDefined A B ↔ ∀ i j : ℕ, (Function.support fun k : ℕ ↦ A i k * B k j).Finite := Iff.rfl
theorem isRowFinite_iff_support_finite {A : Matrix ℕ ℕ ℝ} :
    A.IsRowFinite ↔ ∀ i : ℕ, (Function.support fun k : ℕ ↦ A i k).Finite := Iff.rfl
theorem isColFinite_iff_support_finite {B : Matrix ℕ ℕ ℝ} :
    B.IsColFinite ↔ ∀ j : ℕ, (Function.support fun k : ℕ ↦ B k j).Finite := Iff.rfl

/-- Every row-finite matrix has well-defined finite-summand product with any right factor. -/
theorem isInfMulDefined_of_isRowFinite {A B : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) :
    IsInfMulDefined A B := fun i _ ↦ (hA i).subset fun _ hk h0 ↦ hk (by simp [h0])

/-- Every column-finite matrix has well-defined finite-summand product with any left factor. -/
theorem isInfMulDefined_of_isColFinite {A B : Matrix ℕ ℕ ℝ} (hB : B.IsColFinite) :
    IsInfMulDefined A B := fun _ j ↦ (hB j).subset fun _ hk h0 ↦ hk (by simp [h0])

/-- Infinite real matrix product `(A · B)_{i, j} = ∑ᶠ k : ℕ, A i k * B k j`. -/
noncomputable def infMul (A B : Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j
lemma infMul_def (A B : Matrix ℕ ℕ ℝ) :
    infMul A B = Matrix.of fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j := rfl
theorem infMul_apply (A B : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul A B i j = ∑ᶠ k : ℕ, A i k * B k j := rfl

/-- Evaluation of `infMul A B i j` as a finite sum when `A i k = 0` for `k > N`. -/
theorem infMul_eq_sum_range_of_left_zero {A B : Matrix ℕ ℕ ℝ} {i j N : ℕ}
    (hA : ∀ k : ℕ, N < k → A i k = 0) :
    infMul A B i j = ∑ k ∈ Finset.range (N + 1), A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra h; exact hk (by simp [hA k (by omega)])))

/-- Evaluation of `infMul A B i j` as a finite sum when `B k j = 0` for `k > N`. -/
theorem infMul_eq_sum_range_of_right_zero {A B : Matrix ℕ ℕ ℝ} {i j N : ℕ}
    (hB : ∀ k : ℕ, N < k → B k j = 0) :
    infMul A B i j = ∑ k ∈ Finset.range (N + 1), A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra h; exact hk (by simp [hB k (by omega)])))

@[simp] theorem infMul_one (A : Matrix ℕ ℕ ℝ) : infMul A 1 = A := by
  ext i j; rw [infMul_apply, finsum_eq_single _ j (fun k hkj ↦ by simp [hkj])]; simp
@[simp] theorem one_infMul (A : Matrix ℕ ℕ ℝ) : infMul 1 A = A := by
  ext i j; rw [infMul_apply, finsum_eq_single _ i (fun k hki ↦ by simp [Ne.symm hki])]; simp
@[simp] theorem infMul_zero (A : Matrix ℕ ℕ ℝ) : infMul A 0 = 0 := by ext i j; simp [infMul_apply]
@[simp] theorem zero_infMul (A : Matrix ℕ ℕ ℝ) : infMul 0 A = 0 := by ext i j; simp [infMul_apply]

/-- Left distributivity of `infMul` over addition under finite-summand hypotheses. -/
theorem infMul_add {A B C : Matrix ℕ ℕ ℝ} (hAB : IsInfMulDefined A B)
    (hAC : IsInfMulDefined A C) : infMul A (B + C) = infMul A B + infMul A C := by
  ext i j; simp only [infMul_apply, Matrix.add_apply, mul_add]
  exact finsum_add_distrib (hAB i j) (hAC i j)

/-- Right distributivity of `infMul` over addition under finite-summand hypotheses. -/
theorem add_infMul {A B C : Matrix ℕ ℕ ℝ} (hAC : IsInfMulDefined A C)
    (hBC : IsInfMulDefined B C) : infMul (A + B) C = infMul A C + infMul B C := by
  ext i j; simp only [infMul_apply, Matrix.add_apply, add_mul]
  exact finsum_add_distrib (hAC i j) (hBC i j)

@[simp] theorem smul_infMul (c : ℝ) (A B : Matrix ℕ ℕ ℝ) : infMul (c • A) B = c • infMul A B := by
  ext i j; simp only [infMul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact (smul_finsum (R := ℝ) (M := ℝ) c fun k ↦ A i k * B k j).symm
@[simp] theorem infMul_smul (c : ℝ) (A B : Matrix ℕ ℕ ℝ) : infMul A (c • B) = c • infMul A B := by
  ext i j; simp only [infMul_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact (smul_finsum (R := ℝ) (M := ℝ) c fun k ↦ A i k * B k j).symm
@[simp] theorem neg_infMul (A B : Matrix ℕ ℕ ℝ) : infMul (-A) B = -infMul A B := by
  simpa using smul_infMul (-1 : ℝ) A B
@[simp] theorem infMul_neg (A B : Matrix ℕ ℕ ℝ) : infMul A (-B) = -infMul A B := by
  simpa using infMul_smul (-1 : ℝ) A B

/-- Left distributivity of `infMul` over subtraction under finite-summand hypotheses. -/
theorem infMul_sub {A B C : Matrix ℕ ℕ ℝ} (hAB : IsInfMulDefined A B)
    (hAC : IsInfMulDefined A C) : infMul A (B - C) = infMul A B - infMul A C := by
  have hAC' : IsInfMulDefined A (-C) := fun i j ↦ by simpa [Function.support] using hAC i j
  rw [sub_eq_add_neg, infMul_add hAB hAC', infMul_neg, sub_eq_add_neg]

/-- Right distributivity of `infMul` over subtraction under finite-summand hypotheses. -/
theorem sub_infMul {A B C : Matrix ℕ ℕ ℝ} (hAC : IsInfMulDefined A C)
    (hBC : IsInfMulDefined B C) : infMul (A - B) C = infMul A C - infMul B C := by
  have hBC' : IsInfMulDefined (-B) C := fun i j ↦ by simpa [Function.support] using hBC i j
  rw [sub_eq_add_neg, add_infMul hAC hBC', neg_infMul, sub_eq_add_neg]

/-- Transpose reverses the order of infinite matrix multiplication. -/
theorem transpose_infMul (A B : Matrix ℕ ℕ ℝ) : (infMul A B)ᵀ = infMul Bᵀ Aᵀ := by
  ext i j; simp only [transpose_apply, infMul_apply, mul_comm]

/-- A transpose matrix `Aᵀ` is row-finite if and only if `A` is column-finite. -/
theorem isRowFinite_transpose_iff_isColFinite {A : Matrix ℕ ℕ ℝ} :
    Aᵀ.IsRowFinite ↔ A.IsColFinite := Iff.rfl
theorem isRowFinite_one : (1 : Matrix ℕ ℕ ℝ).IsRowFinite := fun i ↦
  finite_support_of_ne_zero i fun _ h ↦ Matrix.one_apply_ne (Ne.symm h)
theorem isColFinite_one : (1 : Matrix ℕ ℕ ℝ).IsColFinite := fun j ↦
  finite_support_of_ne_zero j fun _ h ↦ Matrix.one_apply_ne h
theorem isRowFinite_smul {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) (c : ℝ) :
    (c • A).IsRowFinite := fun i ↦ (hA i).subset fun _ hj h0 ↦ hj (by simp [h0])
theorem isColFinite_smul {A : Matrix ℕ ℕ ℝ} (hA : A.IsColFinite) (c : ℝ) :
    (c • A).IsColFinite := fun j ↦ (hA j).subset fun _ hi h0 ↦ hi (by simp [h0])

/-- The infinite product of two row-finite matrices is row-finite. -/
theorem isRowFinite_infMul {A B : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (infMul A B).IsRowFinite := by
  classical
  intro i
  let S : Finset ℕ := (hA i).toFinset
  refine (S.biUnion fun k ↦ (hB k).toFinset).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]; by_contra hjT; apply hj; rw [infMul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hBk : B k j = 0 := by
      by_contra hne; exact hjT (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
    simp [hBk]
  · have hAk : A i k = 0 := by by_contra hne; exact hkS ((hA i).mem_toFinset.mpr hne)
    simp [hAk]

/-- The infinite product of two column-finite matrices is column-finite. -/
theorem isColFinite_infMul {A B : Matrix ℕ ℕ ℝ} (hA : A.IsColFinite) (hB : B.IsColFinite) :
    (infMul A B).IsColFinite := by
  rw [← isRowFinite_transpose_iff_isColFinite, transpose_infMul]
  exact isRowFinite_infMul (isRowFinite_transpose_iff_isColFinite.mpr hB)
    (isRowFinite_transpose_iff_isColFinite.mpr hA)

private lemma infMul_apply_eq_sum_toFinset_left {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite)
    (B : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul A B i j = ∑ k ∈ (hA i).toFinset, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ fun _ hk ↦
    Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr fun h0 ↦ hk (by simp [h0]))

/-- Associativity of `infMul` when the first two factors `A` and `B` are row-finite. -/
theorem infMul_assoc_of_isRowFinite {A B : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite)
    (hB : B.IsRowFinite) (C : Matrix ℕ ℕ ℝ) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  classical
  ext i j
  let S : Finset ℕ := (hA i).toFinset
  let T : Finset ℕ := S.biUnion fun k ↦ (hB k).toFinset
  have hLHS : infMul (infMul A B) C i j = ∑ m ∈ T, infMul A B i m * C m j := by
    refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
    rw [Finset.mem_coe]; by_contra hmT; apply hm
    have hAB0 : infMul A B i m = 0 := by
      rw [infMul_apply_eq_sum_toFinset_left hA B i m]
      refine Finset.sum_eq_zero fun k hkS ↦ ?_
      have hB0 : B k m = 0 := by
        by_contra hne; exact hmT (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr hne⟩)
      simp [hB0]
    simp [hAB0]
  have hBCk : ∀ k ∈ S, infMul B C k j = ∑ m ∈ T, B k m * C m j := fun k hkS ↦
    finsum_eq_sum_of_support_subset _ fun _ hm ↦ Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨k, hkS, (hB k).mem_toFinset.mpr fun h0 ↦ hm (by simp [h0])⟩)
  rw [hLHS, infMul_apply_eq_sum_toFinset_left hA (infMul B C) i j]
  simp_rw [fun m ↦ infMul_apply_eq_sum_toFinset_left hA B i m, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hkS ↦ by rw [hBCk k hkS, Finset.mul_sum]

/-- Associativity of `infMul` when `A` is row-finite and `C` is column-finite. -/
theorem infMul_assoc_of_isRowFinite_isColFinite {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite)
    (B : Matrix ℕ ℕ ℝ) {C : Matrix ℕ ℕ ℝ} (hC : C.IsColFinite) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  classical
  ext i j
  have hcol : ∀ (M : Matrix ℕ ℕ ℝ) (r : ℕ),
      infMul M C r j = ∑ m ∈ (hC j).toFinset, M r m * C m j := fun M r ↦
    finsum_eq_sum_of_support_subset _ fun _ hm ↦
      Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr fun h0 ↦ hm (by simp [h0]))
  rw [hcol (infMul A B) i, infMul_apply_eq_sum_toFinset_left hA (infMul B C) i j]
  simp_rw [fun m ↦ infMul_apply_eq_sum_toFinset_left hA B i m, hcol B, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity of `infMul` when the last two factors `B` and `C` are column-finite. -/
theorem infMul_assoc_of_isColFinite (A : Matrix ℕ ℕ ℝ) {B C : Matrix ℕ ℕ ℝ}
    (hB : B.IsColFinite) (hC : C.IsColFinite) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  apply transpose_injective; simp only [transpose_infMul]
  exact (infMul_assoc_of_isRowFinite (isRowFinite_transpose_iff_isColFinite.mpr hC)
    (isRowFinite_transpose_iff_isColFinite.mpr hB) Aᵀ).symm

/-- Every lower-triangular infinite matrix is row-finite. -/
theorem isRowFinite_of_isLowerTriangular {L : Matrix ℕ ℕ ℝ} (hL : L.IsLowerTriangular) :
    L.IsRowFinite := fun i ↦ finite_support_of_gt_zero i fun _ hk ↦ hL hk

/-- Infinite multiplication preserves lower triangularity. -/
theorem isLowerTriangular_infMul {L₁ L₂ : Matrix ℕ ℕ ℝ} (h₁ : L₁.IsLowerTriangular)
    (h₂ : L₂.IsLowerTriangular) : (infMul L₁ L₂).IsLowerTriangular := by
  intro i j (hij : i < j); rw [infMul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge i k with hik | hki
  · simp [h₁ (show i < k from hik)]
  · simp [h₂ (show k < j from lt_of_le_of_lt hki hij)]

/-- Leading principal truncation of `infMul L B` factors as
`(prefixSubmatrix L) n * (prefixSubmatrix B) n` whenever the left factor `L` is lower triangular. -/
theorem prefixSubmatrix_infMul_of_isLowerTriangular_left {L B : Matrix ℕ ℕ ℝ}
    (hL : L.IsLowerTriangular) (n : ℕ) :
    (prefixSubmatrix (infMul L B)) n = (prefixSubmatrix L) n * (prefixSubmatrix B) n := by
  ext i j; rw [prefixSubmatrix_apply, infMul_apply, Matrix.mul_apply]
  have hsub : Function.support (fun k : ℕ ↦ L i k * B k j) ⊆ (Finset.range n : Set ℕ) := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnk
    exact hk (by simp [hL (show (i : ℕ) < k from lt_of_lt_of_le i.isLt (Nat.not_lt.mp hnk))])
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Fin.sum_univ_eq_sum_range]; rfl

/-- `B` is a *right-hand inverse* of `A` (`A · B = I`) in the space of infinite real matrices. -/
def IsInfRightInverse (A B : Matrix ℕ ℕ ℝ) : Prop := infMul A B = 1
lemma isInfRightInverse_def (A B : Matrix ℕ ℕ ℝ) : IsInfRightInverse A B = (infMul A B = 1) := rfl
@[simp, grind =] theorem isInfRightInverse_iff {A B : Matrix ℕ ℕ ℝ} :
    IsInfRightInverse A B ↔ infMul A B = 1 := Iff.rfl

/-- `B` is a *two-sided inverse* of `A` (`A · B = I` and `B · A = I`). -/
def IsInfTwoSidedInverse (A B : Matrix ℕ ℕ ℝ) : Prop := infMul A B = 1 ∧ infMul B A = 1
lemma isInfTwoSidedInverse_def (A B : Matrix ℕ ℕ ℝ) :
    IsInfTwoSidedInverse A B = (infMul A B = 1 ∧ infMul B A = 1) := rfl
@[simp, grind =] theorem isInfTwoSidedInverse_iff {A B : Matrix ℕ ℕ ℝ} :
    IsInfTwoSidedInverse A B ↔ infMul A B = 1 ∧ infMul B A = 1 := Iff.rfl
theorem IsInfTwoSidedInverse.symm {A B : Matrix ℕ ℕ ℝ} (h : IsInfTwoSidedInverse A B) :
    IsInfTwoSidedInverse B A := ⟨h.2, h.1⟩
theorem IsInfTwoSidedInverse.isInfRightInverse {A B : Matrix ℕ ℕ ℝ}
    (h : IsInfTwoSidedInverse A B) : IsInfRightInverse A B := h.1

/-- Nonnegative integer power `A^m` of an infinite real matrix under `infMul`. -/
noncomputable def infPow (A : Matrix ℕ ℕ ℝ) : ℕ → Matrix ℕ ℕ ℝ
  | 0 => 1
  | m + 1 => infMul A (infPow A m)
@[simp] theorem infPow_zero (A : Matrix ℕ ℕ ℝ) : infPow A 0 = 1 := rfl
theorem infPow_succ (A : Matrix ℕ ℕ ℝ) (m : ℕ) : infPow A (m + 1) = infMul A (infPow A m) := rfl
@[simp] theorem infPow_one (A : Matrix ℕ ℕ ℝ) : infPow A 1 = A := by
  rw [infPow_succ, infPow_zero, infMul_one]

/-- Powers of a row-finite infinite matrix are row-finite. -/
theorem isRowFinite_infPow {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) :
    ∀ m : ℕ, (infPow A m).IsRowFinite
  | 0 => isRowFinite_one
  | m + 1 => isRowFinite_infMul hA (isRowFinite_infPow hA m)

/-- Powers of a column-finite infinite matrix are column-finite. -/
theorem isColFinite_infPow {A : Matrix ℕ ℕ ℝ} (hA : A.IsColFinite) :
    ∀ m : ℕ, (infPow A m).IsColFinite
  | 0 => isColFinite_one
  | m + 1 => isColFinite_infMul hA (isColFinite_infPow hA m)

/-- Exponent-addition law `A^{m + n} = A^m · A^n` for a row-finite infinite matrix `A`. -/
theorem infPow_add_of_isRowFinite {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) (m n : ℕ) :
    infPow A (m + n) = infMul (infPow A m) (infPow A n) := by
  induction m with
  | zero => simp [zero_add]
  | succ m ih =>
    rw [Nat.succ_add, infPow_succ, ih, infPow_succ,
      infMul_assoc_of_isRowFinite hA (isRowFinite_infPow hA m) (infPow A n)]

/-- Exponent-addition law `A^{m + n} = A^m · A^n` for a column-finite infinite matrix `A`. -/
theorem infPow_add_of_isColFinite {A : Matrix ℕ ℕ ℝ} (hA : A.IsColFinite) (m n : ℕ) :
    infPow A (m + n) = infMul (infPow A m) (infPow A n) := by
  induction m with
  | zero => simp [zero_add]
  | succ m ih =>
    rw [Nat.succ_add, infPow_succ, ih, infPow_succ,
      infMul_assoc_of_isColFinite A (isColFinite_infPow hA m) (isColFinite_infPow hA n)]

/-- Transpose commutes with `infPow` whenever `A` is row-finite: `(A^m)ᵀ = (Aᵀ)^m`. -/
theorem transpose_infPow_of_isRowFinite {A : Matrix ℕ ℕ ℝ} (hA : A.IsRowFinite) (m : ℕ) :
    (infPow A m)ᵀ = infPow Aᵀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomm : infPow A (m + 1) = infMul (infPow A m) A := by
      simpa using infPow_add_of_isRowFinite hA m 1
    rw [hcomm, transpose_infMul, ih, ← infPow_succ]

/-! ### 2. Shifts, Diagonals, Infinite Hankel Matrices, Hankel-Sobolev Matrices, and $\Phi$ -/

/-- The upper (backward) shift infinite matrix `U` with `(i, j)`-entry `δ_{i + 1, j}`. -/
def upperShift : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦ if i + 1 = j then 1 else 0
lemma upperShift_def : upperShift = Matrix.of fun i j ↦ if i + 1 = j then 1 else 0 := rfl
@[simp, grind =] theorem upperShift_apply (i j : ℕ) :
    upperShift i j = if i + 1 = j then 1 else 0 := rfl

/-- The lower (forward) shift infinite matrix `Uᵀ = U⁻¹`. -/
def lowerShift : Matrix ℕ ℕ ℝ := upperShiftᵀ
lemma lowerShift_def : lowerShift = upperShiftᵀ := rfl
@[simp, grind =] theorem lowerShift_apply (i j : ℕ) :
    lowerShift i j = if j + 1 = i then 1 else 0 := rfl
@[simp] theorem transpose_upperShift : upperShiftᵀ = lowerShift := rfl
@[simp] theorem transpose_lowerShift : lowerShiftᵀ = upperShift := rfl

/-- The $k$-th negative power `U^{-k} := (U⁻¹)^k` of the upper shift matrix. -/
noncomputable def upperShiftNegPow (k : ℕ) : Matrix ℕ ℕ ℝ := infPow lowerShift k
lemma upperShiftNegPow_def (k : ℕ) : upperShiftNegPow k = infPow lowerShift k := rfl
@[simp] theorem upperShiftNegPow_zero : upperShiftNegPow 0 = 1 := rfl
theorem upperShiftNegPow_one : upperShiftNegPow 1 = lowerShift := infPow_one lowerShift
theorem isRowFinite_upperShift : upperShift.IsRowFinite := fun i ↦
  finite_support_of_ne_zero (i + 1) fun _ h ↦ by simp [Ne.symm h]
theorem isColFinite_upperShift : upperShift.IsColFinite := fun j ↦
  finite_support_of_gt_zero j fun i hi ↦ by simp [show i + 1 ≠ j by omega]
theorem isRowFinite_lowerShift : lowerShift.IsRowFinite :=
  isRowFinite_transpose_iff_isColFinite.mpr isColFinite_upperShift
theorem isColFinite_lowerShift : lowerShift.IsColFinite := isRowFinite_upperShift

/-- `U · Uᵀ = I`: the lower shift matrix is a right-hand inverse of the upper shift matrix. -/
@[simp] theorem infMul_upperShift_lowerShift : infMul upperShift lowerShift = 1 := by
  ext i j; rw [infMul_apply, finsum_eq_single _ (i + 1) (fun k hk ↦ by simp [Ne.symm hk])]
  simp [Matrix.one_apply, eq_comm]
theorem isInfRightInverse_upperShift_lowerShift : IsInfRightInverse upperShift lowerShift :=
  infMul_upperShift_lowerShift

@[simp] theorem infPow_upperShift_apply (k i j : ℕ) :
    infPow upperShift k i j = if i + k = j then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [infPow_succ, infMul_apply, finsum_eq_single _ (i + 1) (fun m hm ↦ by simp [Ne.symm hm])]
    simp [ih, Nat.add_right_comm, Nat.add_assoc]

@[simp] theorem transpose_infPow_upperShift (k : ℕ) :
    (infPow upperShift k)ᵀ = upperShiftNegPow k :=
  transpose_infPow_of_isRowFinite isRowFinite_upperShift k
@[simp] theorem transpose_upperShiftNegPow (k : ℕ) :
    (upperShiftNegPow k)ᵀ = infPow upperShift k := by
  rw [← transpose_infPow_upperShift, transpose_transpose]

@[simp] theorem upperShiftNegPow_apply (k i j : ℕ) :
    upperShiftNegPow k i j = if i = j + k then 1 else 0 := by
  rw [← transpose_infPow_upperShift, transpose_apply, infPow_upperShift_apply]
  by_cases h : j + k = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

@[simp] theorem infMul_infPow_upperShift_left (k : ℕ) (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul (infPow upperShift k) A i j = A (i + k) j := by
  rw [infMul_apply, finsum_eq_single _ (i + k) (fun m hm ↦ by simp [Ne.symm hm])]; simp
@[simp] theorem infMul_upperShift_left (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul upperShift A i j = A (i + 1) j := by simpa using infMul_infPow_upperShift_left 1 A i j
@[simp] theorem infMul_upperShiftNegPow_right (A : Matrix ℕ ℕ ℝ) (k i j : ℕ) :
    infMul A (upperShiftNegPow k) i j = A i (j + k) := by
  rw [infMul_apply, finsum_eq_single _ (j + k) (fun m hm ↦ by simp [hm])]; simp
@[simp] theorem infMul_lowerShift_right (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul A lowerShift i j = A i (j + 1) := by
  simpa [upperShiftNegPow_one] using infMul_upperShiftNegPow_right A 1 i j

@[simp] theorem infMul_upperShiftNegPow_left (k : ℕ) (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul (upperShiftNegPow k) A i j = if k ≤ i then A (i - k) j else 0 := by
  rw [infMul_apply]
  by_cases hki : k ≤ i
  · rw [finsum_eq_single _ (i - k) (fun m hm ↦ by simp [show i ≠ m + k by omega])]
    simp [hki, Nat.sub_add_cancel hki]
  · simp only [hki, ↓reduceIte]
    exact finsum_eq_zero_of_forall_eq_zero fun m ↦ by simp [show i ≠ m + k by omega]
@[simp] theorem infMul_lowerShift_left (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul lowerShift A i j = if 1 ≤ i then A (i - 1) j else 0 := by
  simpa [upperShiftNegPow_one] using infMul_upperShiftNegPow_left 1 A i j

@[simp] theorem infMul_infPow_upperShift_right (A : Matrix ℕ ℕ ℝ) (k i j : ℕ) :
    infMul A (infPow upperShift k) i j = if k ≤ j then A i (j - k) else 0 := by
  rw [infMul_apply]
  by_cases hkj : k ≤ j
  · rw [finsum_eq_single _ (j - k) (fun m hm ↦ by simp [show m + k ≠ j by omega])]
    simp [hkj, Nat.sub_add_cancel hkj]
  · simp only [hkj, ↓reduceIte]
    exact finsum_eq_zero_of_forall_eq_zero fun m ↦ by simp [show m + k ≠ j by omega]
@[simp] theorem infMul_upperShift_right (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul A upperShift i j = if 1 ≤ j then A i (j - 1) else 0 := by
  simpa using infMul_infPow_upperShift_right A 1 i j
@[simp] theorem infMul_infPow_upperShift_upperShiftNegPow (k : ℕ) :
    infMul (infPow upperShift k) (upperShiftNegPow k) = 1 := by ext i j; simp [Matrix.one_apply]

/-- Infinite diagonal matrix `Diag(r_i)` with `(i, i)`-entry `r i` and `0` off the main diagonal. -/
def infDiag (r : ℕ → ℝ) : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦ if i = j then r i else 0
lemma infDiag_def (r : ℕ → ℝ) : infDiag r = Matrix.of fun i j ↦ if i = j then r i else 0 := rfl
@[simp, grind =] theorem infDiag_apply (r : ℕ → ℝ) (i j : ℕ) :
    infDiag r i j = if i = j then r i else 0 := rfl
theorem isRowFinite_infDiag (r : ℕ → ℝ) : (infDiag r).IsRowFinite := fun i ↦
  finite_support_of_ne_zero i fun _ h ↦ by simp [Ne.symm h]
theorem isColFinite_infDiag (r : ℕ → ℝ) : (infDiag r).IsColFinite := fun j ↦
  finite_support_of_ne_zero j fun _ h ↦ by simp [h]
theorem isSymm_infDiag (r : ℕ → ℝ) : (infDiag r).IsSymm := by
  ext i j; by_cases h : i = j <;> simp [h, eq_comm]
@[simp] theorem transpose_infDiag (r : ℕ → ℝ) : (infDiag r)ᵀ = infDiag r := isSymm_infDiag r
@[simp] theorem infMul_infDiag_left (r : ℕ → ℝ) (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul (infDiag r) A i j = r i * A i j := by
  rw [infMul_apply, finsum_eq_single _ i (fun k hki ↦ by simp [Ne.symm hki])]; simp
@[simp] theorem infMul_infDiag_right (A : Matrix ℕ ℕ ℝ) (r : ℕ → ℝ) (i j : ℕ) :
    infMul A (infDiag r) i j = A i j * r j := by
  rw [infMul_apply, finsum_eq_single _ j (fun k hkj ↦ by simp [hkj])]; simp

/-- An infinite real matrix `H` is an *infinite Hankel matrix* if `H i (j + 1) = H (i + 1) j` for
all `i, j : ℕ`. -/
def IsInfHankel (H : Matrix ℕ ℕ ℝ) : Prop := ∀ i j : ℕ, H i (j + 1) = H (i + 1) j
lemma isInfHankel_def (H : Matrix ℕ ℕ ℝ) :
    (IsInfHankel H) = ∀ i j : ℕ, H i (j + 1) = H (i + 1) j := rfl
@[simp, grind =] theorem isInfHankel_iff {H : Matrix ℕ ℕ ℝ} :
    (IsInfHankel H) ↔ ∀ i j : ℕ, H i (j + 1) = H (i + 1) j := Iff.rfl

/-- Every entry `H i j` of an infinite Hankel matrix depends only on `i + j`: `H i j = H 0 (i + j)`.
-/
theorem IsInfHankel.apply_eq_zero_add {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) (i j : ℕ) :
    H i j = H 0 (i + j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [← hH i j, ih (j + 1)]; congr 1; omega

/-- Every infinite Hankel matrix is symmetric. -/
theorem IsInfHankel.isSymm {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) : H.IsSymm := by
  ext i j; rw [transpose_apply, hH.apply_eq_zero_add j i, hH.apply_eq_zero_add i j, add_comm]
theorem isInfHankel_zero : IsInfHankel (0 : Matrix ℕ ℕ ℝ) := fun _ _ ↦ rfl
theorem IsInfHankel.add {H₁ H₂ : Matrix ℕ ℕ ℝ} (h₁ : IsInfHankel H₁) (h₂ : IsInfHankel H₂) :
    IsInfHankel (H₁ + H₂) := fun i j ↦ by simp [h₁ i j, h₂ i j]
theorem IsInfHankel.sub {H₁ H₂ : Matrix ℕ ℕ ℝ} (h₁ : IsInfHankel H₁) (h₂ : IsInfHankel H₂) :
    IsInfHankel (H₁ - H₂) := fun i j ↦ by simp [h₁ i j, h₂ i j]
theorem IsInfHankel.smul {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) (c : ℝ) :
    (IsInfHankel (c • H)) := fun i j ↦ by simp [hH i j]

/-- Shift-operator characterization of infinite Hankel matrices: `H` is Hankel if and only if
`U · H - H · U⁻¹ = O`. -/
theorem isInfHankel_iff_upperShift_comm {H : Matrix ℕ ℕ ℝ} :
    (IsInfHankel H) ↔ infMul upperShift H - infMul H lowerShift = 0 := by
  refine ⟨fun hH ↦ ?_, fun h i j ↦ ?_⟩
  · ext i j; simp [hH i j]
  · have hij := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.zero_apply, infMul_upperShift_left,
      infMul_lowerShift_right] at hij
    linarith

/-- The infinite Hankel matrix `H[r_i]` associated with a real sequence `r : ℕ → ℝ`, with `(i, j)`
entry `r (i + j)`. -/
def infHankelOfSeq (r : ℕ → ℝ) : Matrix ℕ ℕ ℝ := Matrix.of fun i j ↦ r (i + j)
lemma infHankelOfSeq_def (r : ℕ → ℝ) : infHankelOfSeq r = Matrix.of fun i j ↦ r (i + j) := rfl
@[simp, grind =] theorem infHankelOfSeq_apply (r : ℕ → ℝ) (i j : ℕ) :
    infHankelOfSeq r i j = r (i + j) := rfl
theorem isInfHankel_infHankelOfSeq (r : ℕ → ℝ) : (IsInfHankel (infHankelOfSeq r)) := fun i j ↦ by
  simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Every infinite Hankel matrix is recovered from its first row as `infHankelOfSeq (H 0)`. -/
theorem IsInfHankel.eq_infHankelOfSeq {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H)) :
    H = infHankelOfSeq (H 0) := by ext i j; exact hH.apply_eq_zero_add i j

/-- Leading principal truncation of `infHankelOfSeq r` coincides with `MeasureTheory.hankelMatrix`.
-/
@[simp] theorem prefixSubmatrix_infHankelOfSeq (r : ℕ → ℝ) (n : ℕ) :
    (prefixSubmatrix (infHankelOfSeq r)) n = MeasureTheory.hankelMatrix r n := by
  ext i j; rw [prefixSubmatrix_apply, infHankelOfSeq_apply, MeasureTheory.hankelMatrix_apply]

/-- The Sobolev diagonal infinite matrix `D_k = Diag((k + i)! / i!)`. -/
noncomputable def sobolevDiag (k : ℕ) : Matrix ℕ ℕ ℝ :=
  infDiag fun i ↦ ((k + i).factorial : ℝ) / (i.factorial : ℝ)
lemma sobolevDiag_def (k : ℕ) :
    sobolevDiag k = infDiag fun i ↦ ((k + i).factorial : ℝ) / (i.factorial : ℝ) := rfl
@[simp, grind =] theorem sobolevDiag_apply (k i j : ℕ) :
    sobolevDiag k i j = if i = j then ((k + i).factorial : ℝ) / (i.factorial : ℝ) else 0 := rfl
@[simp] theorem sobolevDiag_zero : sobolevDiag 0 = 1 := by
  ext i j; by_cases h : i = j
  · subst h; simp [Nat.factorial_ne_zero]
  · simp [h]

/-- Each main-diagonal entry of `sobolevDiag k` equals the descending factorial `(k + i)_k`. -/
theorem sobolevDiag_apply_eq_descFactorial (k i : ℕ) :
    sobolevDiag k i i = ((k + i).descFactorial k : ℝ) := by
  rw [sobolevDiag_apply, ite_eq_left rfl]
  have hnat := Nat.factorial_mul_descFactorial (n := k + i) (k := k) (by omega)
  rw [Nat.add_sub_cancel_left] at hnat
  have hfac : (i.factorial : ℝ) * ((k + i).descFactorial k : ℝ) = ((k + i).factorial : ℝ) := by
    exact_mod_cast hnat
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))).mpr (by linarith)

/-- Every main-diagonal entry of `sobolevDiag k` is strictly positive. -/
theorem sobolevDiag_diag_pos (k i : ℕ) : 0 < sobolevDiag k i i := by
  rw [sobolevDiag_apply, ite_eq_left rfl]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
theorem isRowFinite_sobolevDiag (k : ℕ) : (sobolevDiag k).IsRowFinite := isRowFinite_infDiag _
theorem isColFinite_sobolevDiag (k : ℕ) : (sobolevDiag k).IsColFinite := isColFinite_infDiag _
theorem isSymm_sobolevDiag (k : ℕ) : (sobolevDiag k).IsSymm := isSymm_infDiag _
@[simp] theorem transpose_sobolevDiag (k : ℕ) : (sobolevDiag k)ᵀ = sobolevDiag k :=
  isSymm_sobolevDiag k
@[simp] theorem infMul_sobolevDiag_left (k : ℕ) (A : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    infMul (sobolevDiag k) A i j = sobolevDiag k i i * A i j := by
  rw [sobolevDiag_apply, ite_eq_left rfl, sobolevDiag_def, infMul_infDiag_left]
@[simp] theorem infMul_sobolevDiag_right (A : Matrix ℕ ℕ ℝ) (k i j : ℕ) :
    infMul A (sobolevDiag k) i j = A i j * sobolevDiag k j j := by
  rw [sobolevDiag_apply, ite_eq_left rfl, sobolevDiag_def, infMul_infDiag_right]

/-- The $k$-th Hankel-Sobolev summand `U^{-k} · D_k · H · D_k · U^k`. -/
noncomputable def hankelSobolevTerm (k : ℕ) (H : Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  infMul (upperShiftNegPow k)
    (infMul (sobolevDiag k) (infMul H (infMul (sobolevDiag k) (infPow upperShift k))))
lemma hankelSobolevTerm_def (k : ℕ) (H : Matrix ℕ ℕ ℝ) :
    hankelSobolevTerm k H = infMul (upperShiftNegPow k)
      (infMul (sobolevDiag k) (infMul H (infMul (sobolevDiag k) (infPow upperShift k)))) := rfl

/-- Explicit `(i, j)`-entry formula for `hankelSobolevTerm k H`. -/
theorem hankelSobolevTerm_apply (k : ℕ) (H : Matrix ℕ ℕ ℝ) (i j : ℕ) :
    hankelSobolevTerm k H i j =
      if k ≤ i ∧ k ≤ j then
        sobolevDiag k (i - k) (i - k) * H (i - k) (j - k) * sobolevDiag k (j - k) (j - k)
      else 0 := by
  have hR : ∀ m : ℕ, infMul (sobolevDiag k) (infPow upperShift k) m j =
      if m + k = j then sobolevDiag k m m else 0 := fun m ↦ by
    rw [infMul_sobolevDiag_left, infPow_upperShift_apply]; split_ifs <;> ring
  rw [hankelSobolevTerm_def, infMul_upperShiftNegPow_left]
  by_cases hki : k ≤ i
  · rw [ite_eq_left hki, infMul_sobolevDiag_left, infMul_apply]; simp_rw [hR]
    by_cases hkj : k ≤ j
    · rw [ite_eq_left ⟨hki, hkj⟩, finsum_eq_single _ (j - k) (fun m hm ↦ by
        rw [ite_eq_right (show m + k ≠ j by omega), mul_zero]),
        ite_eq_left (Nat.sub_add_cancel hkj)]; ring
    · rw [ite_eq_right (fun h ↦ hkj h.2)]
      have hz : (∑ᶠ m : ℕ, H (i - k) m *
          (if m + k = j then sobolevDiag k m m else 0)) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun m ↦ by
          rw [ite_eq_right (show m + k ≠ j by omega), mul_zero]
      rw [hz, mul_zero]
  · rw [ite_eq_right hki, ite_eq_right (fun h ↦ hki h.1)]

@[simp] theorem hankelSobolevTerm_zero (H : Matrix ℕ ℕ ℝ) : hankelSobolevTerm 0 H = H := by
  simp [hankelSobolevTerm_def]
@[simp] theorem hankelSobolevTerm_zero_right (k : ℕ) : hankelSobolevTerm k 0 = 0 := by
  ext i j; simp [hankelSobolevTerm_apply]
theorem hankelSobolevTerm_add (k : ℕ) (H₁ H₂ : Matrix ℕ ℕ ℝ) :
    hankelSobolevTerm k (H₁ + H₂) = hankelSobolevTerm k H₁ + hankelSobolevTerm k H₂ := by
  ext i j; simp only [hankelSobolevTerm_apply, Matrix.add_apply]; split_ifs <;> ring
theorem hankelSobolevTerm_sub (k : ℕ) (H₁ H₂ : Matrix ℕ ℕ ℝ) :
    hankelSobolevTerm k (H₁ - H₂) = hankelSobolevTerm k H₁ - hankelSobolevTerm k H₂ := by
  ext i j; simp only [hankelSobolevTerm_apply, Matrix.sub_apply]; split_ifs <;> ring
theorem hankelSobolevTerm_smul (k : ℕ) (c : ℝ) (H : Matrix ℕ ℕ ℝ) :
    hankelSobolevTerm k (c • H) = c • hankelSobolevTerm k H := by
  ext i j; simp only [hankelSobolevTerm_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Symmetry of `H` implies symmetry of `hankelSobolevTerm k H`. -/
theorem isSymm_hankelSobolevTerm (k : ℕ) {H : Matrix ℕ ℕ ℝ} (hH : H.IsSymm) :
    (hankelSobolevTerm k H).IsSymm := by
  ext i j; simp only [transpose_apply, hankelSobolevTerm_apply]
  by_cases h : k ≤ i ∧ k ≤ j
  · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h, show H (j - k) (i - k) = H (i - k) (j - k) from
      congrFun (congrFun hH (i - k)) (j - k)]; ring
  · rw [ite_eq_right (fun hc : k ≤ j ∧ k ≤ i ↦ h ⟨hc.2, hc.1⟩), ite_eq_right h]

/-- Binomial-coefficient entry formula for `hankelSobolevTerm k H` when `H` is an infinite Hankel
matrix and `2 * k ≤ i + j`. -/
theorem hankelSobolevTerm_apply_of_isInfHankel {H : Matrix ℕ ℕ ℝ} (hH : (IsInfHankel H))
    (k i j : ℕ) (hij : 2 * k ≤ i + j) :
    hankelSobolevTerm k H i j =
      (k.factorial : ℝ) ^ 2 * (i.choose k : ℝ) * (j.choose k : ℝ) * H 0 (i + j - 2 * k) := by
  rw [hankelSobolevTerm_apply]
  by_cases hk : k ≤ i ∧ k ≤ j
  · rw [ite_eq_left hk, sobolevDiag_apply_eq_descFactorial, sobolevDiag_apply_eq_descFactorial,
      Nat.add_sub_of_le hk.1, Nat.add_sub_of_le hk.2,
      Nat.descFactorial_eq_factorial_mul_choose i k, Nat.descFactorial_eq_factorial_mul_choose j k,
      hH.apply_eq_zero_add (i - k) (j - k), show i - k + (j - k) = i + j - 2 * k by omega]
    push_cast; ring
  · rw [ite_eq_right hk]
    rcases not_and_or.mp hk with hki | hkj
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki)]; simp
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkj)]; simp

/-- Entrywise finite-support infinite series `∑_{k=0}^∞ U^{-k} D_k H_k D_k U^k` associated with a
sequence of infinite matrices `H : ℕ → Matrix ℕ ℕ ℝ`. -/
noncomputable def hankelSobolevSum (H : ℕ → Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ ∑ᶠ k : ℕ, hankelSobolevTerm k (H k) i j
lemma hankelSobolevSum_def (H : ℕ → Matrix ℕ ℕ ℝ) :
    hankelSobolevSum H = Matrix.of fun i j ↦ ∑ᶠ k : ℕ, hankelSobolevTerm k (H k) i j := rfl
theorem hankelSobolevSum_apply (H : ℕ → Matrix ℕ ℕ ℝ) (i j : ℕ) :
    hankelSobolevSum H i j = ∑ᶠ k : ℕ, hankelSobolevTerm k (H k) i j := rfl

/-- Every entry `(i, j)` of `hankelSobolevSum H` reduces to the finite sum over `0 ≤ k ≤ min i j`.
-/
theorem hankelSobolevSum_apply_eq_sum_range (H : ℕ → Matrix ℕ ℕ ℝ) (i j : ℕ) :
    hankelSobolevSum H i j =
      ∑ k ∈ Finset.range (min i j + 1), hankelSobolevTerm k (H k) i j :=
  finsum_eq_sum_of_support_subset _ fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by
    by_contra hgt; exact hk (by simp [hankelSobolevTerm_apply, show ¬ (k ≤ i ∧ k ≤ j) by omega])))

/-- When `H k = 0` for all `k > d`, `hankelSobolevSum H` equals the finite matrix sum over
`Finset.range (d + 1)`. -/
theorem hankelSobolevSum_eq_sum_of_gt_zero {H : ℕ → Matrix ℕ ℕ ℝ} {d : ℕ}
    (hd : ∀ k : ℕ, d < k → H k = 0) :
    hankelSobolevSum H = ∑ k ∈ Finset.range (d + 1), hankelSobolevTerm k (H k) := by
  ext i j; rw [hankelSobolevSum_apply, Matrix.sum_apply]
  exact finsum_eq_sum_of_support_subset _ fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by
    by_contra hle; exact hk (by simp [hd k (by omega)])))

theorem isSymm_hankelSobolevSum {H : ℕ → Matrix ℕ ℕ ℝ} (hH : ∀ k : ℕ, (H k).IsSymm) :
    (hankelSobolevSum H).IsSymm := by
  ext i j
  rw [transpose_apply, hankelSobolevSum_apply_eq_sum_range, hankelSobolevSum_apply_eq_sum_range,
    min_comm]
  exact Finset.sum_congr rfl fun k _ ↦
    congrFun (congrFun (isSymm_hankelSobolevTerm k (hH k)) i) j

/-- An infinite real matrix `M` is a *Hankel-Sobolev matrix* if `M = hankelSobolevSum H` for some
sequence `H` of infinite Hankel matrices. -/
def IsHankelSobolev (M : Matrix ℕ ℕ ℝ) : Prop :=
  ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H
lemma isHankelSobolev_def (M : Matrix ℕ ℕ ℝ) :
    (IsHankelSobolev M) =
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H := rfl
@[simp, grind =] theorem isHankelSobolev_iff {M : Matrix ℕ ℕ ℝ} :
    (IsHankelSobolev M) ↔
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H := Iff.rfl
theorem IsHankelSobolev.isSymm {M : Matrix ℕ ℕ ℝ} (hM : (IsHankelSobolev M)) : M.IsSymm := by
  rcases hM with ⟨H, hH, rfl⟩; exact isSymm_hankelSobolevSum fun k ↦ (hH k).isSymm

/-- An infinite real matrix `M` is a *Hankel-Sobolev matrix of finite index `d`* if
`M = hankelSobolevSum H` for a sequence of infinite Hankel matrices `H` satisfying `H d ≠ 0` and
`H k = 0` for all `k > d`. -/
def IsHankelSobolevOfIndex (M : Matrix ℕ ℕ ℝ) (d : ℕ) : Prop :=
  ∃ H : ℕ → Matrix ℕ ℕ ℝ,
    (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧ H d ≠ 0 ∧ ∀ k : ℕ, d < k → H k = 0
lemma isHankelSobolevOfIndex_def (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    (IsHankelSobolevOfIndex M) d = ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧
      M = hankelSobolevSum H ∧ H d ≠ 0 ∧ ∀ k : ℕ, d < k → H k = 0 := rfl
@[simp, grind =] theorem isHankelSobolevOfIndex_iff {M : Matrix ℕ ℕ ℝ} {d : ℕ} :
    (IsHankelSobolevOfIndex M) d ↔ ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧
      M = hankelSobolevSum H ∧ H d ≠ 0 ∧ ∀ k : ℕ, d < k → H k = 0 := Iff.rfl
theorem IsHankelSobolevOfIndex.isHankelSobolev {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    (h : (IsHankelSobolevOfIndex M) d) : (IsHankelSobolev M) := by
  rcases h with ⟨H, hH, hM, _, _⟩; exact ⟨H, hH, hM⟩

/-- An infinite real matrix `M` is a *Hankel-Sobolev matrix of infinite index* if
`M = hankelSobolevSum H` for a sequence of infinite Hankel matrices `H` with unboundedly many
nonzero terms (`∀ d, ∃ k > d, H k ≠ 0`). -/
def IsHankelSobolevInfiniteIndex (M : Matrix ℕ ℕ ℝ) : Prop :=
  ∃ H : ℕ → Matrix ℕ ℕ ℝ,
    (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧ ∀ d : ℕ, ∃ k : ℕ, d < k ∧ H k ≠ 0
lemma isHankelSobolevInfiniteIndex_def (M : Matrix ℕ ℕ ℝ) :
    (IsHankelSobolevInfiniteIndex M) = ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧
      M = hankelSobolevSum H ∧ ∀ d : ℕ, ∃ k : ℕ, d < k ∧ H k ≠ 0 := rfl
@[simp, grind =] theorem isHankelSobolevInfiniteIndex_iff {M : Matrix ℕ ℕ ℝ} :
    (IsHankelSobolevInfiniteIndex M) ↔ ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧
      M = hankelSobolevSum H ∧ ∀ d : ℕ, ∃ k : ℕ, d < k ∧ H k ≠ 0 := Iff.rfl
theorem IsHankelSobolevInfiniteIndex.isHankelSobolev {M : Matrix ℕ ℕ ℝ}
    (h : (IsHankelSobolevInfiniteIndex M)) : (IsHankelSobolev M) := by
  rcases h with ⟨H, hH, hM, _⟩; exact ⟨H, hH, hM⟩

/-- Every Hankel-Sobolev matrix is either zero, of some finite index `d`, or of infinite index. -/
theorem IsHankelSobolev.eq_zero_or_exists_index_or_infiniteIndex {M : Matrix ℕ ℕ ℝ}
    (hM : (IsHankelSobolev M)) :
    M = 0 ∨ (∃ d : ℕ, (IsHankelSobolevOfIndex M) d) ∨ (IsHankelSobolevInfiniteIndex M) := by
  classical
  rcases hM with ⟨H, hH, rfl⟩
  by_cases hall : ∀ k : ℕ, H k = 0
  · left; ext i j; simp [hankelSobolevSum_apply, hall]
  · push Not at hall; rcases hall with ⟨k₀, hk₀⟩
    by_cases hinf : ∀ d : ℕ, ∃ k : ℕ, d < k ∧ H k ≠ 0
    · exact Or.inr (Or.inr ⟨H, hH, rfl, hinf⟩)
    · push Not at hinf; rcases hinf with ⟨d₀, hd₀⟩
      let S : Finset ℕ := (Finset.range (d₀ + 1)).filter fun k ↦ H k ≠ 0
      have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        by_contra hgt; exact hk₀ (hd₀ k₀ (by omega))), hk₀⟩
      let d : ℕ := S.max' ⟨k₀, hk₀S⟩
      refine Or.inr (Or.inl ⟨d, H, hH, rfl, (Finset.mem_filter.mp (Finset.max'_mem S _)).2,
        fun k hdk ↦ ?_⟩)
      by_contra hk_ne
      by_cases hkd₀ : k ≤ d₀
      · exact (Finset.le_max' S k
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_ne⟩)).not_gt hdk
      · exact hk_ne (hd₀ k (by omega))

/-- A Hankel-Sobolev matrix `M` of finite index `d` is *non-lacunary* if `H k ≠ 0` for all
`k ≤ d`. -/
def IsNonLacunaryHankelSobolevOfIndex (M : Matrix ℕ ℕ ℝ) (d : ℕ) : Prop :=
  ∃ H : ℕ → Matrix ℕ ℕ ℝ,
    (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
      (∀ k : ℕ, k ≤ d → H k ≠ 0) ∧ ∀ k : ℕ, d < k → H k = 0
lemma isNonLacunaryHankelSobolevOfIndex_def (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    (IsNonLacunaryHankelSobolevOfIndex M) d =
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
        (∀ k : ℕ, k ≤ d → H k ≠ 0) ∧ ∀ k : ℕ, d < k → H k = 0 := rfl
@[simp, grind =] theorem isNonLacunaryHankelSobolevOfIndex_iff {M : Matrix ℕ ℕ ℝ} {d : ℕ} :
    (IsNonLacunaryHankelSobolevOfIndex M) d ↔
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
        (∀ k : ℕ, k ≤ d → H k ≠ 0) ∧ ∀ k : ℕ, d < k → H k = 0 := Iff.rfl
theorem IsNonLacunaryHankelSobolevOfIndex.isHankelSobolevOfIndex {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    (h : (IsNonLacunaryHankelSobolevOfIndex M) d) : (IsHankelSobolevOfIndex M) d := by
  rcases h with ⟨H, hH, hM, hle, hgt⟩; exact ⟨H, hH, hM, hle d le_rfl, hgt⟩

/-- A Hankel-Sobolev matrix `M` of finite index `d` is *lacunary* if `H k = 0` for at least one
`k < d`. -/
def IsLacunaryHankelSobolevOfIndex (M : Matrix ℕ ℕ ℝ) (d : ℕ) : Prop :=
  ∃ H : ℕ → Matrix ℕ ℕ ℝ,
    (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
      H d ≠ 0 ∧ (∀ k : ℕ, d < k → H k = 0) ∧ ∃ k : ℕ, k < d ∧ H k = 0
lemma isLacunaryHankelSobolevOfIndex_def (M : Matrix ℕ ℕ ℝ) (d : ℕ) :
    (IsLacunaryHankelSobolevOfIndex M) d =
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
        H d ≠ 0 ∧ (∀ k : ℕ, d < k → H k = 0) ∧ ∃ k : ℕ, k < d ∧ H k = 0 := rfl
@[simp, grind =] theorem isLacunaryHankelSobolevOfIndex_iff {M : Matrix ℕ ℕ ℝ} {d : ℕ} :
    (IsLacunaryHankelSobolevOfIndex M) d ↔
      ∃ H : ℕ → Matrix ℕ ℕ ℝ, (∀ k : ℕ, (IsInfHankel (H k))) ∧ M = hankelSobolevSum H ∧
        H d ≠ 0 ∧ (∀ k : ℕ, d < k → H k = 0) ∧ ∃ k : ℕ, k < d ∧ H k = 0 := Iff.rfl
theorem IsLacunaryHankelSobolevOfIndex.isHankelSobolevOfIndex {M : Matrix ℕ ℕ ℝ} {d : ℕ}
    (h : (IsLacunaryHankelSobolevOfIndex M) d) : (IsHankelSobolevOfIndex M) d := by
  rcases h with ⟨H, hH, hM, hd, hgt, _⟩; exact ⟨H, hH, hM, hd, hgt⟩

/-- The difference operator
`Φ(A, η) = ∑_{ℓ=0}^η (-1)^ℓ C(η, ℓ) U^{η - ℓ} A U^{-ℓ}` on infinite real matrices. -/
noncomputable def phiOp (A : Matrix ℕ ℕ ℝ) (η : ℕ) : Matrix ℕ ℕ ℝ :=
  ∑ ℓ ∈ Finset.range (η + 1), ((-1 : ℝ) ^ ℓ * (η.choose ℓ : ℝ)) •
    infMul (infPow upperShift (η - ℓ)) (infMul A (upperShiftNegPow ℓ))
lemma phiOp_def (A : Matrix ℕ ℕ ℝ) (η : ℕ) :
    phiOp A η = ∑ ℓ ∈ Finset.range (η + 1), ((-1 : ℝ) ^ ℓ * (η.choose ℓ : ℝ)) •
      infMul (infPow upperShift (η - ℓ)) (infMul A (upperShiftNegPow ℓ)) := rfl
@[simp] theorem phiOp_zero (A : Matrix ℕ ℕ ℝ) : phiOp A 0 = A := by simp [phiOp_def]

/-- First-order difference identity `Φ(A, 1) = U · A - A · U⁻¹`. -/
theorem phiOp_one (A : Matrix ℕ ℕ ℝ) : phiOp A 1 = infMul upperShift A - infMul A lowerShift := by
  rw [phiOp_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [upperShiftNegPow_one, sub_eq_add_neg]

@[simp, grind =] theorem phiOp_apply (A : Matrix ℕ ℕ ℝ) (η i j : ℕ) :
    phiOp A η i j =
      ∑ ℓ ∈ Finset.range (η + 1), (-1 : ℝ) ^ ℓ * (η.choose ℓ : ℝ) * A (i + (η - ℓ)) (j + ℓ) := by
  simp [phiOp_def, Matrix.sum_apply]
@[simp] theorem phiOp_zero_matrix (η : ℕ) : phiOp 0 η = 0 := by ext i j; simp
theorem phiOp_add (A B : Matrix ℕ ℕ ℝ) (η : ℕ) : phiOp (A + B) η = phiOp A η + phiOp B η := by
  ext i j; simp [phiOp_apply, mul_add, Finset.sum_add_distrib]
theorem phiOp_smul (c : ℝ) (A : Matrix ℕ ℕ ℝ) (η : ℕ) : phiOp (c • A) η = c • phiOp A η := by
  ext i j; simp only [phiOp_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem phiOp_neg (A : Matrix ℕ ℕ ℝ) (η : ℕ) : phiOp (-A) η = -phiOp A η := by
  simpa using phiOp_smul (-1 : ℝ) A η
theorem phiOp_sub (A B : Matrix ℕ ℕ ℝ) (η : ℕ) : phiOp (A - B) η = phiOp A η - phiOp B η := by
  rw [sub_eq_add_neg, phiOp_add, phiOp_neg, sub_eq_add_neg]

/-- `Φ(·, η)` bundled as an `ℝ`-linear endomorphism of `Matrix ℕ ℕ ℝ`. -/
noncomputable def phiLinearMap (η : ℕ) : Matrix ℕ ℕ ℝ →ₗ[ℝ] Matrix ℕ ℕ ℝ where
  toFun A := phiOp A η
  map_add' A B := phiOp_add A B η
  map_smul' c A := phiOp_smul c A η
lemma phiLinearMap_def (η : ℕ) :
    (phiLinearMap η : Matrix ℕ ℕ ℝ → Matrix ℕ ℕ ℝ) = fun A ↦ phiOp A η := rfl
@[simp, grind =] theorem phiLinearMap_apply (η : ℕ) (A : Matrix ℕ ℕ ℝ) :
    phiLinearMap η A = phiOp A η := rfl

/-! ### 3. Lower Hessenberg Infinite Matrices $\mathbb{H}$ and Operator $\Psi$ -/

/-- An infinite real matrix `G` is a *lower Hessenberg infinite matrix* (`G ∈ ℍ`) if `G i j = 0`
whenever `j > i + 1` and at least one `1`-diagonal entry `G i (i + 1)` is nonzero. -/
def IsLowerHessenberg (G : Matrix ℕ ℕ ℝ) : Prop :=
  (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∃ i : ℕ, G i (i + 1) ≠ 0
lemma isLowerHessenberg_def (G : Matrix ℕ ℕ ℝ) :
    (IsLowerHessenberg G) = ((∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∃ i : ℕ, G i (i + 1) ≠ 0) := rfl
@[simp, grind =] theorem isLowerHessenberg_iff {G : Matrix ℕ ℕ ℝ} :
    (IsLowerHessenberg G) ↔ (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∃ i : ℕ, G i (i + 1) ≠ 0 := Iff.rfl

/-- An infinite real matrix `G` is a *monic lower Hessenberg infinite matrix* if `G i j = 0` for
`j > i + 1` and `G i (i + 1) = 1` for every `i : ℕ`. -/
def IsMonicLowerHessenberg (G : Matrix ℕ ℕ ℝ) : Prop :=
  (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) = 1
lemma isMonicLowerHessenberg_def (G : Matrix ℕ ℕ ℝ) :
    (IsMonicLowerHessenberg G) = ((∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) = 1) :=
  rfl
@[simp, grind =] theorem isMonicLowerHessenberg_iff {G : Matrix ℕ ℕ ℝ} :
    (IsMonicLowerHessenberg G) ↔ (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) = 1 :=
  Iff.rfl

/-- An infinite real matrix `G` is a *non-degenerate lower Hessenberg infinite matrix* if
`G i j = 0` for `j > i + 1` and `G i (i + 1) ≠ 0` for every `i : ℕ`. -/
def IsNonDegenerateHessenberg (G : Matrix ℕ ℕ ℝ) : Prop :=
  (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) ≠ 0
lemma isNonDegenerateHessenberg_def (G : Matrix ℕ ℕ ℝ) :
    (IsNonDegenerateHessenberg G) =
      ((∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) ≠ 0) := rfl
@[simp, grind =] theorem isNonDegenerateHessenberg_iff {G : Matrix ℕ ℕ ℝ} :
    (IsNonDegenerateHessenberg G) ↔
      (∀ i j : ℕ, i + 1 < j → G i j = 0) ∧ ∀ i : ℕ, G i (i + 1) ≠ 0 := Iff.rfl

/-- An infinite real matrix `G` is an *upper Hessenberg matrix* if its transpose `Gᵀ` is a lower
Hessenberg infinite matrix. -/
def IsUpperHessenberg (G : Matrix ℕ ℕ ℝ) : Prop := (IsLowerHessenberg Gᵀ)
lemma isUpperHessenberg_def (G : Matrix ℕ ℕ ℝ) : IsUpperHessenberg G = IsLowerHessenberg Gᵀ := rfl
@[simp, grind =] theorem isUpperHessenberg_iff {G : Matrix ℕ ℕ ℝ} :
    (IsUpperHessenberg G) ↔ (IsLowerHessenberg Gᵀ) := Iff.rfl

/-- Every non-degenerate Hessenberg matrix is a lower Hessenberg infinite matrix. -/
theorem IsNonDegenerateHessenberg.isLowerHessenberg {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) : (IsLowerHessenberg G) := ⟨hG.1, 0, hG.2 0⟩

/-- Every monic lower Hessenberg matrix is non-degenerate. -/
theorem IsMonicLowerHessenberg.isNonDegenerateHessenberg {G : Matrix ℕ ℕ ℝ}
    (hG : (IsMonicLowerHessenberg G)) : (IsNonDegenerateHessenberg G) :=
  ⟨hG.1, fun i ↦ by rw [hG.2 i]; exact one_ne_zero⟩
theorem IsMonicLowerHessenberg.isLowerHessenberg {G : Matrix ℕ ℕ ℝ}
    (hG : (IsMonicLowerHessenberg G)) : (IsLowerHessenberg G) :=
  hG.isNonDegenerateHessenberg.isLowerHessenberg

/-- Every lower Hessenberg infinite matrix is row-finite (supported in `{0, ..., i + 1}` on row
`i`). -/
theorem IsLowerHessenberg.isRowFinite {G : Matrix ℕ ℕ ℝ} (hG : (IsLowerHessenberg G)) :
    G.IsRowFinite := fun i ↦ finite_support_of_gt_zero (i + 1) (hG.1 i)
theorem IsNonDegenerateHessenberg.isRowFinite {G : Matrix ℕ ℕ ℝ}
    (hG : (IsNonDegenerateHessenberg G)) : G.IsRowFinite := hG.isLowerHessenberg.isRowFinite
theorem IsUpperHessenberg.isColFinite {G : Matrix ℕ ℕ ℝ} (hG : (IsUpperHessenberg G)) :
    G.IsColFinite := isRowFinite_transpose_iff_isColFinite.mp hG.isRowFinite

/-- The upper shift matrix `U` is a monic lower Hessenberg infinite matrix. -/
theorem isMonicLowerHessenberg_upperShift : (IsMonicLowerHessenberg upperShift) :=
  ⟨fun i j hij ↦ by simp [show i + 1 ≠ j by omega], fun i ↦ by simp⟩

/-- The operator `Ψ(B, η) = ∑_{k=0}^η (-1)^k C(η, k) B^k (B^{η - k})ᵀ` on infinite real matrices.
-/
noncomputable def psiOp (B : Matrix ℕ ℕ ℝ) (η : ℕ) : Matrix ℕ ℕ ℝ :=
  ∑ k ∈ Finset.range (η + 1),
    ((-1 : ℝ) ^ k * (η.choose k : ℝ)) • infMul (infPow B k) (infPow B (η - k))ᵀ
lemma psiOp_def (B : Matrix ℕ ℕ ℝ) (η : ℕ) :
    psiOp B η = ∑ k ∈ Finset.range (η + 1),
      ((-1 : ℝ) ^ k * (η.choose k : ℝ)) • infMul (infPow B k) (infPow B (η - k))ᵀ := rfl
@[simp] theorem psiOp_zero (B : Matrix ℕ ℕ ℝ) : psiOp B 0 = 1 := by simp [psiOp_def]

/-- First-order operator identity `Ψ(B, 1) = Bᵀ - B`. -/
theorem psiOp_one (B : Matrix ℕ ℕ ℝ) : psiOp B 1 = Bᵀ - B := by
  rw [psiOp_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [sub_eq_add_neg]


/-! ### 4. Sobolev Inner Products, Moment Matrices, and Measure Tuples -/


/-- A tuple of `d + 1` Borel measures `μ : Fin (d + 1) → Measure ℝ` belongs to the Sobolev measure
class `𝔐_d(ℝ)` if every `μ k` has finite polynomial moments (`HasFiniteMoments`), `μ 0 ≠ 0`, and
`supp(μ 0)` is infinite. -/
def InSobolevClassM (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite
lemma inSobolevClassM_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    InSobolevClassM d μ =
      ((∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite) := rfl
@[simp, grind =] theorem inSobolevClassM_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    InSobolevClassM d μ ↔
      (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite := Iff.rfl
theorem inSobolevClassM_iff_of_support_infinite {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    InSobolevClassM d μ ↔
      (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ (μ 0).support.Infinite :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hm, hinf⟩ ↦ ⟨hm, fun h0 ↦ hinf (by simp [h0]), hinf⟩⟩
theorem InSobolevClassM.hasFiniteMoments {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (h : InSobolevClassM d μ) (k : Fin (d + 1)) : HasFiniteMoments (μ k) := h.1 k
theorem InSobolevClassM.isFiniteMeasure {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (h : InSobolevClassM d μ) (k : Fin (d + 1)) : IsFiniteMeasure (μ k) :=
  isFiniteMeasure_of_hasFiniteMoments (h.1 k)

/-- A sequence of Borel measures `μ : ℕ → Measure ℝ` belongs to the infinite-order Sobolev measure
class `𝔐_∞(ℝ)` if every `μ k` has finite polynomial moments, `μ 0 ≠ 0`, and `supp(μ 0)` is
infinite. -/
def InSobolevClassMInf (μ : ℕ → Measure ℝ) : Prop :=
  (∀ k : ℕ, HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite
lemma inSobolevClassMInf_def (μ : ℕ → Measure ℝ) :
    InSobolevClassMInf μ =
      ((∀ k : ℕ, HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite) := rfl
@[simp, grind =] theorem inSobolevClassMInf_iff {μ : ℕ → Measure ℝ} :
    InSobolevClassMInf μ ↔
      (∀ k : ℕ, HasFiniteMoments (μ k)) ∧ μ 0 ≠ 0 ∧ (μ 0).support.Infinite := Iff.rfl

/-- Finite-index Sobolev polynomial inner product
`⟨f, g⟩_{μ} = ∑_{k=0}^d ∫ f^{(k)}(x) g^{(k)}(x) dμ_k(x)` on `ℝ[X]`. -/
noncomputable def sobolevPolyInner (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f g : ℝ[X]) : ℝ :=
  ∑ k : Fin (d + 1),
    polyInner (μ k) (Polynomial.derivative^[(k : ℕ)] f) (Polynomial.derivative^[(k : ℕ)] g)
lemma sobolevPolyInner_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ f g = ∑ k : Fin (d + 1),
      polyInner (μ k) (Polynomial.derivative^[(k : ℕ)] f)
        (Polynomial.derivative^[(k : ℕ)] g) := rfl
theorem sobolevPolyInner_eq_sum_integral (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ f g = ∑ k : Fin (d + 1),
      ∫ x : ℝ, (Polynomial.derivative^[(k : ℕ)] f).eval x *
        (Polynomial.derivative^[(k : ℕ)] g).eval x ∂(μ k) := by
  simp_rw [sobolevPolyInner_def, polyInner_def]

section SobolevPolyInner
variable (d : ℕ) (μ : Fin (d + 1) → Measure ℝ)
@[simp, grind =] theorem sobolevPolyInner_zero_left (g : ℝ[X]) :
    sobolevPolyInner d μ 0 g = 0 := by simp [sobolevPolyInner_def]
@[simp, grind =] theorem sobolevPolyInner_zero_right (f : ℝ[X]) :
    sobolevPolyInner d μ f 0 = 0 := by simp [sobolevPolyInner_def]
theorem sobolevPolyInner_comm (f g : ℝ[X]) :
    sobolevPolyInner d μ f g = sobolevPolyInner d μ g f := by
  simp_rw [sobolevPolyInner_def, polyInner_comm]
@[simp, grind =] theorem sobolevPolyInner_smul_left (c : ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ (c • f) g = c * sobolevPolyInner d μ f g := by
  simp [sobolevPolyInner_def, Finset.mul_sum]
@[simp, grind =] theorem sobolevPolyInner_smul_right (c : ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ f (c • g) = c * sobolevPolyInner d μ f g := by
  rw [sobolevPolyInner_comm, sobolevPolyInner_smul_left, sobolevPolyInner_comm]
@[simp, grind =] theorem sobolevPolyInner_C_mul_left (c : ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ (C c * f) g = c * sobolevPolyInner d μ f g := by
  rw [← smul_eq_C_mul, sobolevPolyInner_smul_left]
@[simp, grind =] theorem sobolevPolyInner_C_mul_right (c : ℝ) (f g : ℝ[X]) :
    sobolevPolyInner d μ f (C c * g) = c * sobolevPolyInner d μ f g := by
  rw [← smul_eq_C_mul, sobolevPolyInner_smul_right]
@[simp, grind =] theorem sobolevPolyInner_neg_left (f g : ℝ[X]) :
    sobolevPolyInner d μ (-f) g = -sobolevPolyInner d μ f g := by
  simpa using sobolevPolyInner_smul_left d μ (-1 : ℝ) f g
@[simp, grind =] theorem sobolevPolyInner_neg_right (f g : ℝ[X]) :
    sobolevPolyInner d μ f (-g) = -sobolevPolyInner d μ f g := by
  simpa using sobolevPolyInner_smul_right d μ (-1 : ℝ) f g
theorem sobolevPolyInner_self_nonneg (f : ℝ[X]) : 0 ≤ sobolevPolyInner d μ f f :=
  Finset.sum_nonneg fun k _ ↦ polyInner_self_nonneg (μ k) _
end SobolevPolyInner

private lemma iterate_derivative_add (n : ℕ) (f₁ f₂ : ℝ[X]) :
    Polynomial.derivative^[n] (f₁ + f₂) =
      Polynomial.derivative^[n] f₁ + Polynomial.derivative^[n] f₂ := by
  induction n generalizing f₁ f₂ with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

section SobolevPolyInnerLinear
variable {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
theorem sobolevPolyInner_add_left (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (f₁ f₂ g : ℝ[X]) :
    sobolevPolyInner d μ (f₁ + f₂) g = sobolevPolyInner d μ f₁ g + sobolevPolyInner d μ f₂ g := by
  rw [sobolevPolyInner_def, sobolevPolyInner_def, sobolevPolyInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, polyInner_add_left (hμ k)]
theorem sobolevPolyInner_add_right (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (f g₁ g₂ : ℝ[X]) :
    sobolevPolyInner d μ f (g₁ + g₂) = sobolevPolyInner d μ f g₁ + sobolevPolyInner d μ f g₂ := by
  rw [sobolevPolyInner_comm, sobolevPolyInner_add_left hμ, sobolevPolyInner_comm d μ g₁ f,
    sobolevPolyInner_comm d μ g₂ f]
theorem sobolevPolyInner_sub_left (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (f₁ f₂ g : ℝ[X]) :
    sobolevPolyInner d μ (f₁ - f₂) g = sobolevPolyInner d μ f₁ g - sobolevPolyInner d μ f₂ g := by
  rw [sub_eq_add_neg, sobolevPolyInner_add_left hμ, sobolevPolyInner_neg_left, sub_eq_add_neg]
theorem sobolevPolyInner_sub_right (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (f g₁ g₂ : ℝ[X]) :
    sobolevPolyInner d μ f (g₁ - g₂) = sobolevPolyInner d μ f g₁ - sobolevPolyInner d μ f g₂ := by
  rw [sub_eq_add_neg, sobolevPolyInner_add_right hμ, sobolevPolyInner_neg_right, sub_eq_add_neg]
theorem sobolevPolyInner_sum_left {ι : Type*} (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (s : Finset ι) (f : ι → ℝ[X]) (g : ℝ[X]) :
    sobolevPolyInner d μ (∑ i ∈ s, f i) g = ∑ i ∈ s, sobolevPolyInner d μ (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, sobolevPolyInner_add_left hμ, ih]
theorem sobolevPolyInner_sum_right {ι : Type*} (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (s : Finset ι) (f : ℝ[X]) (g : ι → ℝ[X]) :
    sobolevPolyInner d μ f (∑ i ∈ s, g i) = ∑ i ∈ s, sobolevPolyInner d μ f (g i) := by
  rw [sobolevPolyInner_comm, sobolevPolyInner_sum_left hμ]
  exact Finset.sum_congr rfl fun i _ ↦ sobolevPolyInner_comm d μ (g i) f
end SobolevPolyInnerLinear

/-- Positive-definiteness of `sobolevPolyInner d μ` when `μ ∈ 𝔐_d(ℝ)`: `⟨f, f⟩_μ = 0` iff `f = 0`.
-/
theorem InSobolevClassM.sobolevPolyInner_self_eq_zero_iff {d : ℕ}
    {μ : Fin (d + 1) → Measure ℝ} (hμ : InSobolevClassM d μ) {f : ℝ[X]} :
    sobolevPolyInner d μ f f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ by simp [hf]⟩
  have hk0_all := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    polyInner_self_nonneg (μ k) (Polynomial.derivative^[(k : ℕ)] f)).mp h0
  have h00 : polyInner (μ 0) f f = 0 := by simpa using hk0_all 0 (Finset.mem_univ 0)
  rw [polyInner_def] at h00
  have hint : Integrable (fun x : ℝ ↦ f.eval x * f.eval x) (μ 0) :=
    integrable_mul_eval_of_hasFiniteMoments (hμ.1 0) f f
  have hae : {x : ℝ | f.eval x = 0} ∈ ae (μ 0) :=
    ((integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (f.eval x)) hint).mp h00).mono
      fun _ hx ↦ mul_self_eq_zero.mp hx
  have hsub : (μ 0).support ⊆ {x : ℝ | f.eval x = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq f.continuous continuous_const) hae
  by_contra hf_ne
  exact hμ.2.2 ((f.roots.toFinset.finite_toSet.subset fun x hx ↦
    Multiset.mem_toFinset.mpr ((mem_roots hf_ne).mpr hx)).subset hsub)

/-- The Sobolev polynomial norm `‖f‖_{μ} = √⟨f, f⟩_{μ}` associated with `sobolevPolyInner`. -/
noncomputable def sobolevPolyNorm (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f : ℝ[X]) : ℝ :=
  Real.sqrt (sobolevPolyInner d μ f f)
lemma sobolevPolyNorm_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f : ℝ[X]) :
    sobolevPolyNorm d μ f = Real.sqrt (sobolevPolyInner d μ f f) := rfl
@[simp] theorem sobolevPolyNorm_zero (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    sobolevPolyNorm d μ 0 = 0 := by simp [sobolevPolyNorm_def]
theorem sobolevPolyNorm_nonneg (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f : ℝ[X]) :
    0 ≤ sobolevPolyNorm d μ f := Real.sqrt_nonneg _
theorem sq_sobolevPolyNorm (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) (f : ℝ[X]) :
    sobolevPolyNorm d μ f ^ 2 = sobolevPolyInner d μ f f :=
  Real.sq_sqrt (sobolevPolyInner_self_nonneg d μ f)

/-- Infinite-index Sobolev polynomial inner product
`⟨f, g⟩_{μ} = ∑ᶠ k : ℕ, ∫ f^{(k)}(x) g^{(k)}(x) dμ_k(x)` on `ℝ[X]`. -/
noncomputable def sobolevPolyInnerInf (μ : ℕ → Measure ℝ) (f g : ℝ[X]) : ℝ :=
  ∑ᶠ k : ℕ, polyInner (μ k) (Polynomial.derivative^[k] f) (Polynomial.derivative^[k] g)
lemma sobolevPolyInnerInf_def (μ : ℕ → Measure ℝ) (f g : ℝ[X]) :
    sobolevPolyInnerInf μ f g =
      ∑ᶠ k : ℕ, polyInner (μ k) (Polynomial.derivative^[k] f) (Polynomial.derivative^[k] g) := rfl

/-- Evaluation of `sobolevPolyInnerInf μ f g` as a finite sum over `0 ≤ k ≤ min (deg f) (deg g)`. -/
theorem sobolevPolyInnerInf_eq_sum_range (μ : ℕ → Measure ℝ) (f g : ℝ[X]) :
    sobolevPolyInnerInf μ f g =
      ∑ k ∈ Finset.range (min f.natDegree g.natDegree + 1),
        polyInner (μ k) (Polynomial.derivative^[k] f) (Polynomial.derivative^[k] g) := by
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hgt
  rcases (show f.natDegree < k ∨ g.natDegree < k by omega) with hfk | hgk
  · exact hk (by simp [Polynomial.iterate_derivative_eq_zero hfk])
  · exact hk (by simp [Polynomial.iterate_derivative_eq_zero hgk])

/-- The infinite Sobolev moment matrix `S = (⟨X^i, X^j⟩_{μ})_{i, j ≥ 0}` associated with a measure
tuple `μ : Fin (d + 1) → Measure ℝ`. -/
noncomputable def sobolevMomentMatrix (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ sobolevPolyInner d μ (X ^ i) (X ^ j)
lemma sobolevMomentMatrix_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    sobolevMomentMatrix d μ = Matrix.of fun i j ↦ sobolevPolyInner d μ (X ^ i) (X ^ j) := rfl
@[simp, grind =] theorem sobolevMomentMatrix_apply (d : ℕ) (μ : Fin (d + 1) → Measure ℝ)
    (i j : ℕ) : sobolevMomentMatrix d μ i j = sobolevPolyInner d μ (X ^ i) (X ^ j) := rfl
theorem isSymm_sobolevMomentMatrix (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    (sobolevMomentMatrix d μ).IsSymm := by
  ext i j; exact sobolevPolyInner_comm d μ (X ^ j) (X ^ i)

/-- Every measure `μ` with `HasFiniteMoments μ` represents its power-moment sequence in the
Hamburger moment problem (`RepresentsHamburgerMoment`). -/
theorem representsHamburgerMoment_of_hasFiniteMoments {μ : Measure ℝ} (hμ : HasFiniteMoments μ) :
    RepresentsHamburgerMoment μ (fun m : ℕ ↦ ∫ x : ℝ, x ^ m ∂μ) :=
  representsHamburgerMoment_iff.mpr
    ⟨isFiniteMeasure_of_hasFiniteMoments hμ, fun m ↦ ⟨hasFiniteMoments_iff.mp hμ m, rfl⟩⟩

/-- Hankel-Sobolev decomposition of the Sobolev moment matrix `S = sobolevMomentMatrix d μ` into
the Hankel moment matrices of the component measures `μ k` under `HasFiniteMoments`. -/
theorem sobolevMomentMatrix_eq_sum_hankelSobolevTerm {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k)) :
    sobolevMomentMatrix d μ =
      ∑ k : Fin (d + 1),
        hankelSobolevTerm (k : ℕ) (infHankelOfSeq fun m ↦ ∫ x : ℝ, x ^ m ∂(μ k)) := by
  have hrep : ∀ k : Fin (d + 1),
      RepresentsHamburgerMoment (μ k) (fun m : ℕ ↦ ∫ x : ℝ, x ^ m ∂(μ k)) :=
    fun k ↦ representsHamburgerMoment_of_hasFiniteMoments (hμ k)
  ext i j; rw [sobolevMomentMatrix_apply, sobolevPolyInner_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hankelSobolevTerm_apply]
  by_cases hk : (k : ℕ) ≤ i ∧ (k : ℕ) ≤ j
  · rw [ite_eq_left hk, Polynomial.iterate_derivative_X_pow_eq_C_mul i (k : ℕ),
      Polynomial.iterate_derivative_X_pow_eq_C_mul j (k : ℕ), polyInner_C_mul_left,
      polyInner_C_mul_right, polyInner_def, sobolevDiag_apply_eq_descFactorial,
      sobolevDiag_apply_eq_descFactorial, Nat.add_sub_of_le hk.1, Nat.add_sub_of_le hk.2,
      infHankelOfSeq_apply]
    have hpow : (∫ x : ℝ, (X ^ (i - (k : ℕ)) : ℝ[X]).eval x *
        (X ^ (j - (k : ℕ)) : ℝ[X]).eval x ∂(μ k)) =
        ∫ x : ℝ, x ^ (i - (k : ℕ) + (j - (k : ℕ))) ∂(μ k) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [pow_add])
    rw [hpow, (hrep k).integral_pow_eq]; ring
  · rw [ite_eq_right hk]
    rcases not_and_or.mp hk with hki | hkj
    · rw [Polynomial.iterate_derivative_X_pow_eq_C_mul i (k : ℕ),
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hki)]; simp
    · rw [Polynomial.iterate_derivative_X_pow_eq_C_mul j (k : ℕ),
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkj)]; simp

/-- Every Sobolev moment matrix under `HasFiniteMoments` is a Hankel-Sobolev matrix. -/
theorem isHankelSobolev_sobolevMomentMatrix {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k)) :
    (IsHankelSobolev (sobolevMomentMatrix d μ)) := by
  refine ⟨fun k : ℕ ↦ if hk : k < d + 1 then
      infHankelOfSeq (fun m ↦ ∫ x : ℝ, x ^ m ∂(μ ⟨k, hk⟩)) else 0, fun k ↦ ?_, ?_⟩
  · dsimp only; split_ifs
    · exact isInfHankel_infHankelOfSeq _
    · exact isInfHankel_zero
  · rw [sobolevMomentMatrix_eq_sum_hankelSobolevTerm hμ,
      hankelSobolevSum_eq_sum_of_gt_zero (d := d) (fun k hk ↦ dite_eq_right (by omega)),
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]

/-- Quadratic/bilinear-form representation of `sobolevPolyInner d μ p q` in terms of the Sobolev
moment matrix `sobolevMomentMatrix d μ`. -/
theorem sobolevPolyInner_eq_sum_sobolevMomentMatrix {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k)) (p q : ℝ[X]) :
    sobolevPolyInner d μ p q =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        ∑ j ∈ Finset.range (q.natDegree + 1),
          p.coeff i * sobolevMomentMatrix d μ i j * q.coeff j := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow, q.as_sum_range_C_mul_X_pow]
  rw [sobolevPolyInner_sum_left hμ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sobolevPolyInner_sum_right hμ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevPolyInner_C_mul_left, sobolevPolyInner_C_mul_right, sobolevMomentMatrix_apply]; ring

/-- Continuous Sobolev measure tuple: every `μ k` has finite moments and infinite support. -/
def IsContinuousSobolevTuple (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ ∀ k : Fin (d + 1), (μ k).support.Infinite
lemma isContinuousSobolevTuple_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    IsContinuousSobolevTuple d μ =
      ((∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ ∀ k : Fin (d + 1), (μ k).support.Infinite) :=
  rfl
@[simp, grind =] theorem isContinuousSobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    IsContinuousSobolevTuple d μ ↔
      (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧ ∀ k : Fin (d + 1), (μ k).support.Infinite :=
  Iff.rfl
theorem IsContinuousSobolevTuple.inSobolevClassM {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (h : IsContinuousSobolevTuple d μ) : InSobolevClassM d μ :=
  inSobolevClassM_iff_of_support_infinite.mpr ⟨h.1, h.2 0⟩

/-- Discrete Sobolev measure tuple: every `μ k` has finite moments, `supp(μ 0)` is infinite, and
`supp(μ k)` is finite for all `k ≠ 0` (`1 ≤ k ≤ d`). -/
def IsDiscreteSobolevTuple (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
    (μ 0).support.Infinite ∧ ∀ k : Fin (d + 1), k ≠ 0 → (μ k).support.Finite
lemma isDiscreteSobolevTuple_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    IsDiscreteSobolevTuple d μ = ((∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
      (μ 0).support.Infinite ∧ ∀ k : Fin (d + 1), k ≠ 0 → (μ k).support.Finite) := rfl
@[simp, grind =] theorem isDiscreteSobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    IsDiscreteSobolevTuple d μ ↔ (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
      (μ 0).support.Infinite ∧ ∀ k : Fin (d + 1), k ≠ 0 → (μ k).support.Finite := Iff.rfl
theorem IsDiscreteSobolevTuple.inSobolevClassM {d : ℕ} {μ : Fin (d + 1) → Measure ℝ}
    (h : IsDiscreteSobolevTuple d μ) : InSobolevClassM d μ :=
  inSobolevClassM_iff_of_support_infinite.mpr ⟨h.1, h.2.1⟩

/-- Discrete-continuous Sobolev measure tuple: every `μ k` has finite moments, `supp(μ d)` is
infinite, and `supp(μ k)` is finite for all `0 ≤ k < d` (`k ≠ Fin.last d`). -/
def IsDiscreteContSobolevTuple (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
    (μ (Fin.last d)).support.Infinite ∧
      ∀ k : Fin (d + 1), k ≠ Fin.last d → (μ k).support.Finite
lemma isDiscreteContSobolevTuple_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    IsDiscreteContSobolevTuple d μ = ((∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
      (μ (Fin.last d)).support.Infinite ∧
        ∀ k : Fin (d + 1), k ≠ Fin.last d → (μ k).support.Finite) := rfl
@[simp, grind =] theorem isDiscreteContSobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    IsDiscreteContSobolevTuple d μ ↔ (∀ k : Fin (d + 1), HasFiniteMoments (μ k)) ∧
      (μ (Fin.last d)).support.Infinite ∧
        ∀ k : Fin (d + 1), k ≠ Fin.last d → (μ k).support.Finite := Iff.rfl

/-- For `d ≥ 1`, a discrete-continuous Sobolev tuple has `supp(μ 0)` finite and therefore cannot
satisfy `InSobolevClassM d μ` (which requires `supp(μ 0)` to be infinite). -/
theorem IsDiscreteContSobolevTuple.not_inSobolevClassM_of_pos {d : ℕ} (hd : 0 < d)
    {μ : Fin (d + 1) → Measure ℝ} (hμ : IsDiscreteContSobolevTuple d μ) :
    ¬ InSobolevClassM d μ := fun hM ↦
  hM.2.2 (hμ.2.2 0 fun heq ↦ by
    have hval := congrArg Fin.val heq
    simp only [Fin.val_zero, Fin.val_last] at hval; omega)

/-- Non-lacunary Sobolev measure tuple: every component measure `μ k` (`0 ≤ k ≤ d`) is nonzero. -/
def IsNonLacunarySobolevTuple (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  ∀ k : Fin (d + 1), μ k ≠ 0
lemma isNonLacunarySobolevTuple_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    IsNonLacunarySobolevTuple d μ = ∀ k : Fin (d + 1), μ k ≠ 0 := rfl
@[simp, grind =] theorem isNonLacunarySobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    IsNonLacunarySobolevTuple d μ ↔ ∀ k : Fin (d + 1), μ k ≠ 0 := Iff.rfl
theorem IsContinuousSobolevTuple.isNonLacunarySobolevTuple {d : ℕ}
    {μ : Fin (d + 1) → Measure ℝ} (h : IsContinuousSobolevTuple d μ) :
    IsNonLacunarySobolevTuple d μ := fun k h0 ↦ h.2 k (by simp [h0])

/-- Lacunary Sobolev measure tuple: at least one component measure `μ k` (`0 ≤ k ≤ d`) is zero. -/
def IsLacunarySobolevTuple (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) : Prop :=
  ∃ k : Fin (d + 1), μ k = 0
lemma isLacunarySobolevTuple_def (d : ℕ) (μ : Fin (d + 1) → Measure ℝ) :
    IsLacunarySobolevTuple d μ = ∃ k : Fin (d + 1), μ k = 0 := rfl
@[simp, grind =] theorem isLacunarySobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    IsLacunarySobolevTuple d μ ↔ ∃ k : Fin (d + 1), μ k = 0 := Iff.rfl
theorem not_isNonLacunarySobolevTuple_iff {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} :
    ¬ IsNonLacunarySobolevTuple d μ ↔ IsLacunarySobolevTuple d μ := by
  simp [IsNonLacunarySobolevTuple, IsLacunarySobolevTuple]

private lemma support_chebyshevMeasureT_infinite :
    Polynomial.Chebyshev.measureT.support.Infinite := by
  refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  refine Set.Subset.trans (fun x hx ↦ ?_)
    TauCeti.volume_restrict_absolutelyContinuous_measureT.support_mono
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hmem : U ∩ Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Filter.inter_mem hU (Ioo_mem_nhds hx.1 hx.2)
  exact lt_of_lt_of_le ((volume : Measure ℝ).measure_pos_of_mem_nhds hmem) <|
    le_trans (measure_mono (Set.inter_subset_inter_right U Set.Ioo_subset_Ioc_self))
      (Measure.le_restrict_apply _ _)

private lemma support_dirac_finite (a : ℝ) : (Measure.dirac a).support.Finite :=
  (Set.finite_singleton a).subset <| Measure.support_subset_of_isClosed isClosed_singleton <| by
    rw [mem_ae_iff, Measure.dirac_apply' a (measurableSet_singleton a).compl]
    simp

/-- Non-vacuity witness: constant Chebyshev `T` measure tuples inhabit `IsContinuousSobolevTuple`
(and hence `InSobolevClassM` and `IsNonLacunarySobolevTuple`) for every index `d`. -/
theorem isContinuousSobolevTuple_chebyshev (d : ℕ) :
    IsContinuousSobolevTuple d (fun _ ↦ Polynomial.Chebyshev.measureT) :=
  ⟨fun _ ↦ hasFiniteMoments_chebyshevMeasureT, fun _ ↦ support_chebyshevMeasureT_infinite⟩

/-- Non-vacuity witness: Chebyshev `T` at `k = 0` paired with Dirac point masses at `k ≥ 1`
inhabits `IsDiscreteSobolevTuple` for every index `d`. -/
theorem isDiscreteSobolevTuple_chebyshev_dirac (d : ℕ) :
    IsDiscreteSobolevTuple d
      (fun k ↦ if k = 0 then Polynomial.Chebyshev.measureT else Measure.dirac 0) :=
  ⟨fun k ↦ by
      dsimp only; split_ifs; exacts [hasFiniteMoments_chebyshevMeasureT, hasFiniteMoments_dirac 0],
    by simpa using support_chebyshevMeasureT_infinite,
    fun k hk ↦ by simpa [hk] using support_dirac_finite 0⟩

/-- Non-vacuity witness: Dirac point masses on `0 ≤ k < d` paired with Chebyshev `T` at `k = d`
inhabit `IsDiscreteContSobolevTuple` for every index `d`. -/
theorem isDiscreteContSobolevTuple_dirac_chebyshev (d : ℕ) :
    IsDiscreteContSobolevTuple d
      (fun k ↦ if k = Fin.last d then Polynomial.Chebyshev.measureT else Measure.dirac 0) :=
  ⟨fun k ↦ by
      dsimp only; split_ifs; exacts [hasFiniteMoments_chebyshevMeasureT, hasFiniteMoments_dirac 0],
    by simpa using support_chebyshevMeasureT_infinite,
    fun k hk ↦ by simpa [hk] using support_dirac_finite 0⟩


end Papers.arxiv_2206_05612
