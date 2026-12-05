module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v1),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.Topology.Order.LocalExtr

/-!
# Orthogonal Projection and Upper Hessenberg Reduction for Fiedler Vector Optimization

This module formalizes the orthogonal change of coordinates, Givens rotation factorization,
$O(n^2)$ structured matrix-vector multiplication split, block diagonalization, and optimization
equivalence for the constrained Fiedler vector problem in GNNRank.

## Main declarations

* `upperHessenbergOrtho`, `upperHessenbergOrtho_def`, `upperHessenbergOrtho_apply`,
  `upperHessenbergOrtho_isUpperHessenberg`, `upperHessenbergOrtho_eq_zero_of_lt`,
  `upperHessenbergOrtho_mul_transpose`, `transpose_mul_upperHessenbergOrtho`,
  `upperHessenbergOrtho_mulVec_one`, `isDisagreementBasis_upperHessenbergReducedBasis`: the
  explicit upper Hessenberg (`Matrix.IsUpperHessenberg`) orthogonal matrix
  $\mathbf{Q} \in \mathbb{R}^{n \times n}$ mapping $\mathbf{1}$ to $\sqrt{n}\mathbf{e}_0$
  and its induced orthonormal disagreement basis.
* `upperHessenbergUpperPart`, `upperHessenbergShiftPart`, `upperHessenbergOrtho_eq_add`,
  `upperHessenbergUpperPart_mul_apply`, `upperHessenbergShiftPart_mul_row_zero`,
  `upperHessenbergShiftPart_mul_row_pos`: the $O(n^2)$ split $\mathbf{Q} = \mathbf{U} + \mathbf{V}$
  into a row-constant upper-triangular matrix $\mathbf{U}$ (computed via bottom-to-top suffix
  cumulative sums) and a negative-subdiagonal shift matrix $\mathbf{V}$.
* `givensRotation`, `givensProduct`, `givensRotation_mul_transpose`,
  `givensProduct_mul_transpose`, `givensProduct_eq_transpose`, `givensRotationPrinted`,
  `givensProductPrinted`, `givensProductPrinted_fin_three_ne_transpose`: the factorization
  $\mathbf{R} = \mathbf{Q}^\top = \mathbf{R}_{n-1} \cdots \mathbf{R}_1$ into $n - 1$ adjacent-axis
  Givens rotations (`Matrix.givensMatrix`) and a concrete $3 \times 3$ witness for the index-shift
  discrepancy in the displayed piecewise formula of Appendix B.
* `reducedMatrix`, `isSymm_reducedMatrix`, `isHermitian_reducedMatrix`,
  `posSemidef_reducedMatrix`, `conj_upperHessenbergOrtho_reindex_fromBlocks`,
  `charpoly_eq_X_mul_reducedMatrix_charpoly`: spectral and structural properties of the reduced
  $(n - 1) \times (n - 1)$ matrix
  $\widetilde{\mathbf{L}} = [\mathbf{Q}\mathbf{L}\mathbf{Q}^\top]_{2:n,2:n}$.
* `reduceVec`, `liftVec`, `reduceVec_bijOn`, `liftVec_bijOn`, `isometry_liftVec`,
  `inner_toEuclideanLin_eq_dotProduct`, `isMinOn_reduceVec_iff`,
  `isMinOn_liftVec_iff`, `isLocalMinOn_reduceVec_iff`, `isLocalMinOn_liftVec_iff`,
  `isStrictLocalMinOn_reduceVec_iff`, `isStrictLocalMinOn_liftVec_iff`,
  `eigenvector_reduceVec_iff`, `eigenvector_liftVec_iff`,
  `isMinOn_toEuclideanLin_reduceVec_iff`, `isLocalMinOn_toEuclideanLin_reduceVec_iff`,
  `isStrictLocalMinOn_toEuclideanLin_reduceVec_iff`, `toEuclideanLin_eigenvector_reduceVec_iff`:
  isometric bijection between the unit-sphere hyperplane slice and the reduced unit sphere,
  establishing equivalence of global minima, local minima, strict local minima
  (`Optimization.IsStrictLocalMinOn`), and eigenvectors.

## Source correspondence

Corresponds to `icml_arxiv.tex`, Section 3.5 and Appendix B:
* Section 3.5 (, Eq. `\eqref{eq:problem_original}`,
  Eq. `\eqref{eq:problem_reduced}`, and display for $\mathbf{Q}$): `upperHessenbergOrtho`,
  `upperHessenbergOrtho_mulVec_one`, `reducedMatrix`, `reduceVec`, `liftVec`,
  `isMinOn_reduceVec_iff`, `isLocalMinOn_reduceVec_iff`, `isStrictLocalMinOn_reduceVec_iff`,
  `eigenvector_reduceVec_iff`.
* Appendix B (, factorization
  $\mathbf{R} = \mathbf{R}_{n-1}\cdots\mathbf{R}_1$, $\mathbf{Q} = \mathbf{R}^\top$, and
  $\mathbf{Q} = \mathbf{U} + \mathbf{V}$): `givensRotation`, `givensProduct`,
  `givensProduct_eq_transpose`, `upperHessenbergUpperPart`, `upperHessenbergShiftPart`,
  `upperHessenbergOrtho_eq_add`, `upperHessenbergUpperPart_mul_apply`,
  `upperHessenbergShiftPart_mul_row_pos`.

## Formalization Notes

* Appendix B: in the displayed piecewise formula for the
  $k$-th Givens rotation $\mathbf{R}_k$ ($1 \le k \le n - 1$), the radicands are printed as
  $1/(n - k)$ and $(n - k - 1)/(n - k)$, which shifts the index $k$ by $1$ relative to the
  explicit matrices $\mathbf{R}_1$, $\mathbf{R}_2$, and $\mathbf{R}$ immediately below it (where
  $\mathbf{R}_1$ uses $1/n$ and $(n - 1)/n$, and $\mathbf{R}_2$ uses $1/(n - 1)$ and
  $(n - 2)/(n - 1)$). The corrected coefficients use $1/(n - k + 1)$ and $(n - k)/(n - k + 1)$
  (in $0$-indexed $k \in \{0, \dots, n - 2\}$, $1/(n - k)$ and $(n - k - 1)/(n - k)$), formalized
  in `givensRotation`, for which `givensProduct_eq_transpose` holds. The literally printed
  piecewise formula is formalized in `givensRotationPrinted` and `givensProductPrinted`, and
  `givensProductPrinted_fin_three_ne_transpose` proves that at $n = 3$ it does not equal
  $\mathbf{Q}^\top$.
-/

public section

namespace Papers.arxiv_2202_00211

open scoped InnerProductSpace Matrix Topology
open Filter Set

/-! ### 1. Upper Hessenberg Orthogonal Matrix and Structured $O(n^2)$ Split -/

section UpperHessenberg

/-- Upper Hessenberg orthogonal matrix `Q ∈ ℝ^{n × n}` mapping the all-ones direction `1` to
`√n • e₀` and projecting out the consensus subspace. -/
@[expose] noncomputable def upperHessenbergOrtho (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
    else if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1))
    else if i.1 ≤ j.1 then Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
    else 0

theorem upperHessenbergOrtho_def (n : ℕ) :
    upperHessenbergOrtho n =
      Matrix.of fun i j ↦
        if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
        else if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1))
        else if i.1 ≤ j.1 then Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
        else 0 := rfl

@[simp, grind =] theorem upperHessenbergOrtho_apply (n : ℕ) (i j : Fin n) :
    upperHessenbergOrtho n i j =
      if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
      else if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1))
      else if i.1 ≤ j.1 then Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
      else 0 := rfl

/-- `upperHessenbergOrtho n` is upper Hessenberg (`Matrix.IsUpperHessenberg`): entries strictly
below the first subdiagonal vanish. -/
theorem upperHessenbergOrtho_isUpperHessenberg (n : ℕ) :
    (upperHessenbergOrtho n).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  simp only [upperHessenbergOrtho_apply]
  split_ifs <;> first | rfl | omega

/-- Entrywise vanishing below the first subdiagonal of `upperHessenbergOrtho n`. -/
theorem upperHessenbergOrtho_eq_zero_of_lt (n : ℕ) {i j : Fin n} (hij : j.1 + 1 < i.1) :
    upperHessenbergOrtho n i j = 0 :=
  Matrix.isUpperHessenberg_fin_iff.mp (upperHessenbergOrtho_isUpperHessenberg n) i j hij

theorem upperHessenbergOrtho_row_zero (n : ℕ) {i : Fin n} (hi : i.1 = 0) (j : Fin n) :
    upperHessenbergOrtho n i j = Real.sqrt (1 / (n : ℝ)) := by
  simp [upperHessenbergOrtho_apply, hi]

theorem upperHessenbergOrtho_subdiag (n : ℕ) {i j : Fin n} (hij : j.1 + 1 = i.1) :
    upperHessenbergOrtho n i j = -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1)) := by
  have hi0 : i.1 ≠ 0 := by omega
  simp [upperHessenbergOrtho_apply, hi0, hij]

theorem upperHessenbergOrtho_upper (n : ℕ) {i j : Fin n} (hi : 0 < i.1) (hij : i.1 ≤ j.1) :
    upperHessenbergOrtho n i j = Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1))) := by
  have hi0 : i.1 ≠ 0 := by omega
  have hsub : j.1 + 1 ≠ i.1 := by omega
  simp [upperHessenbergOrtho_apply, hi0, hsub, hij]

/-- Row-constant upper-triangular part `U` in the decomposition `Q = U + V`. -/
@[expose] noncomputable def upperHessenbergUpperPart (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then
      if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
      else Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
    else 0

theorem upperHessenbergUpperPart_def (n : ℕ) :
    upperHessenbergUpperPart n =
      Matrix.of fun i j ↦
        if i.1 ≤ j.1 then
          if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
          else Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
        else 0 := rfl

@[simp, grind =] theorem upperHessenbergUpperPart_apply (n : ℕ) (i j : Fin n) :
    upperHessenbergUpperPart n i j =
      if i.1 ≤ j.1 then
        if i.1 = 0 then Real.sqrt (1 / (n : ℝ))
        else Real.sqrt (1 / (((n : ℝ) - i.1) * ((n : ℝ) - i.1 + 1)))
      else 0 := rfl

/-- `upperHessenbergUpperPart n` is upper triangular. -/
theorem upperHessenbergUpperPart_isUpperTriangular (n : ℕ) {i j : Fin n} (hij : j.1 < i.1) :
    upperHessenbergUpperPart n i j = 0 := by
  simp only [upperHessenbergUpperPart_apply]
  split_ifs <;> first | rfl | omega

/-- Negative-subdiagonal shift part `V` in the decomposition `Q = U + V`. -/
@[expose] noncomputable def upperHessenbergShiftPart (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1)) else 0

theorem upperHessenbergShiftPart_def (n : ℕ) :
    upperHessenbergShiftPart n =
      Matrix.of fun i j ↦
        if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1)) else 0 := rfl

@[simp, grind =] theorem upperHessenbergShiftPart_apply (n : ℕ) (i j : Fin n) :
    upperHessenbergShiftPart n i j =
      if j.1 + 1 = i.1 then -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1)) else 0 := rfl

/-- `upperHessenbergShiftPart n` is supported strictly on the first subdiagonal `j + 1 = i`. -/
theorem upperHessenbergShiftPart_eq_zero_of_ne (n : ℕ) {i j : Fin n} (hij : j.1 + 1 ≠ i.1) :
    upperHessenbergShiftPart n i j = 0 := by
  simp [upperHessenbergShiftPart_apply, hij]

/-- Additive decomposition `Q = U + V` into row-constant upper-triangular and shift parts. -/
theorem upperHessenbergOrtho_eq_add (n : ℕ) :
    upperHessenbergOrtho n = upperHessenbergUpperPart n + upperHessenbergShiftPart n := by
  ext i j
  simp only [Matrix.add_apply, upperHessenbergOrtho_apply, upperHessenbergUpperPart_apply,
    upperHessenbergShiftPart_apply]
  by_cases hi0 : i.1 = 0
  · have hij : j.1 + 1 ≠ i.1 := by omega
    have hle : i.1 ≤ j.1 := by omega
    simp [hi0]
  · by_cases hij : j.1 + 1 = i.1
    · have hnotle : ¬ i.1 ≤ j.1 := by omega
      simp [hi0, hij, hnotle]
    · split_ifs <;> ring

/-- Left multiplication by `U` is a suffix cumulative column sum scaled by the diagonal of `U`. -/
theorem upperHessenbergUpperPart_mul_apply (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (upperHessenbergUpperPart n * L) i j =
      upperHessenbergUpperPart n i i * ∑ k ∈ Finset.Ici i, L k j := by
  rw [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≤ k := Finset.mem_Ici.mp hk
    have hik1 : i.1 ≤ k.1 := Fin.le_def.mp hik
    simp [upperHessenbergUpperPart_apply, hik1]
  · intro k _ hk
    have hnk : ¬ i ≤ k := fun h ↦ hk (Finset.mem_Ici.mpr h)
    have hlt : k.1 < i.1 := not_le.mp (Fin.le_def.mp.mt hnk)
    rw [upperHessenbergUpperPart_isUpperTriangular n hlt, zero_mul]

/-- Base case (bottom row `i = n - 1`) of the bottom-to-top suffix cumulative sum. -/
theorem sum_Ici_fin_last {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hi : i.1 + 1 = n) : ∑ k ∈ Finset.Ici i, L k j = L i j := by
  have hIci : Finset.Ici i = {i} := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def]
    omega
  rw [hIci, Finset.sum_singleton]

/-- Recurrence step (from row `i + 1` up to row `i`) of the bottom-to-top suffix cumulative sum. -/
theorem sum_Ici_fin_step {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (hi : i.1 + 1 < n) :
    ∑ k ∈ Finset.Ici i, L k j = L i j + ∑ k ∈ Finset.Ici ⟨i.1 + 1, hi⟩, L k j := by
  let next : Fin n := ⟨i.1 + 1, hi⟩
  have hnot : i ∉ Finset.Ici next := by
    simp only [Finset.mem_Ici, Fin.le_def, next]
    omega
  have hIci : Finset.Ici i = insert i (Finset.Ici next) := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, next]
    omega
  rw [hIci, Finset.sum_insert hnot]

/-- Row `0` of `V * L` vanishes identically. -/
theorem upperHessenbergShiftPart_mul_row_zero (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    {i : Fin n} (hi : i.1 = 0) (j : Fin n) :
    (upperHessenbergShiftPart n * L) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [upperHessenbergShiftPart_eq_zero_of_ne n (by omega), zero_mul]

/-- Row `i > 0` of `V * L` scales row `i - 1` of `L` by `-√((n - i) / (n - i + 1))`. -/
theorem upperHessenbergShiftPart_mul_row_pos (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    {i : Fin n} (hi : 0 < i.1) (j : Fin n) :
    (upperHessenbergShiftPart n * L) i j =
      -Real.sqrt (((n : ℝ) - i.1) / ((n : ℝ) - i.1 + 1)) * L ⟨i.1 - 1, by omega⟩ j := by
  let prev : Fin n := ⟨i.1 - 1, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single prev]
  · simp [upperHessenbergShiftPart_apply, prev, Nat.sub_add_cancel hi]
  · intro k _ hk
    have hne : k.1 + 1 ≠ i.1 := by
      intro h
      exact hk (Fin.ext (by dsimp [prev]; omega))
    rw [upperHessenbergShiftPart_eq_zero_of_ne n hne, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ prev) hmem

/-- `Q * L = U * L + V * L`, combining the suffix cumulative sum and shifted row scaling. -/
theorem upperHessenbergOrtho_mul_eq_add_mul (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    upperHessenbergOrtho n * L =
      upperHessenbergUpperPart n * L + upperHessenbergShiftPart n * L := by
  rw [upperHessenbergOrtho_eq_add, Matrix.add_mul]

end UpperHessenberg

/-! ### 2. Givens Rotation Factorization and Appendix B Index-Shift Verification -/

section GivensFactorization

/-- Elementary Givens rotation `R_{k+1}` on adjacent coordinate axes `k` and `k + 1` in `ℝ^n`,
with cosine `√(1 / (n - k))` and sine `√((n - k - 1) / (n - k))`, instantiated via
`Matrix.givensMatrix`. -/
@[expose] noncomputable def givensRotation (n : ℕ) (k : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    (Real.sqrt (1 / ((n : ℝ) - k.1)))
    (-Real.sqrt (((n : ℝ) - k.1 - 1) / ((n : ℝ) - k.1)))

theorem givensRotation_def (n : ℕ) (k : Fin (n - 1)) :
    givensRotation n k =
      Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Real.sqrt (1 / ((n : ℝ) - k.1)))
        (-Real.sqrt (((n : ℝ) - k.1 - 1) / ((n : ℝ) - k.1))) := rfl

@[simp, grind =] theorem givensRotation_apply (n : ℕ) (k : Fin (n - 1)) (i j : Fin n) :
    givensRotation n k i j =
      Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Real.sqrt (1 / ((n : ℝ) - k.1)))
        (-Real.sqrt (((n : ℝ) - k.1 - 1) / ((n : ℝ) - k.1))) i j := rfl

private lemma sum_fin_eq_add_of_ne {n : ℕ} (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) (f : Fin n → ℝ)
    (hf : ∀ r, r ≠ r₁ → r ≠ r₂ → f r = 0) :
    ∑ r : Fin n, f r = f r₁ + f r₂ := by
  rw [← Finset.sum_subset (Finset.subset_univ {r₁, r₂})
    (fun r _ hr ↦ hf r (by simp_all) (by simp_all)), Finset.sum_pair hne]

private lemma givensMatrix_mul_row_fst {n : ℕ} (k : Fin (n - 1)) (c s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hi : i.1 = k.1) (j : Fin n) :
    (Matrix.givensMatrix (⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ : Fin n)
      (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin n) c (-s) * A) i j =
      c * A ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ j -
        s * A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ j := by
  let r₁ : Fin n := ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩
  let r₂ : Fin n := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  have hne : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  have hi_eq : i = r₁ := Fin.ext hi
  rw [hi_eq, Matrix.mul_apply, sum_fin_eq_add_of_ne r₁ r₂ hne]
  · rw [Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hne]
    ring
  · intro r hr1 hr2
    rw [Matrix.givensMatrix_apply_of_ne_col hr1 hr2, ite_eq_right hr1.symm, zero_mul]

private lemma givensMatrix_mul_row_snd {n : ℕ} (k : Fin (n - 1)) (c s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hi : i.1 = k.1 + 1) (j : Fin n) :
    (Matrix.givensMatrix (⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ : Fin n)
      (⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin n) c (-s) * A) i j =
      s * A ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩ j +
        c * A ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩ j := by
  let r₁ : Fin n := ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le n 1)⟩
  let r₂ : Fin n := ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  have hne : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  have hi_eq : i = r₂ := Fin.ext hi
  rw [hi_eq, Matrix.mul_apply, sum_fin_eq_add_of_ne r₁ r₂ hne]
  · rw [Matrix.givensMatrix_apply_qp hne, Matrix.givensMatrix_apply_qq hne, star_trivial,
      star_trivial, neg_neg]
  · intro r hr1 hr2
    rw [Matrix.givensMatrix_apply_of_ne_col hr1 hr2, ite_eq_right hr2.symm, zero_mul]

private lemma givensMatrix_mul_row_other {n : ℕ} (k : Fin (n - 1)) (c s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} (hi1 : i.1 ≠ k.1) (hi2 : i.1 ≠ k.1 + 1)
    (j : Fin n) :
    (Matrix.givensMatrix (⟨k.1, by have := k.isLt; omega⟩ : Fin n)
      (⟨k.1 + 1, by have := k.isLt; omega⟩ : Fin n) c (-s) * A) i j = A i j := by
  have hir1 : i ≠ ⟨k.1, by have := k.isLt; omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
  have hir2 : i ≠ ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦ hi2 (congrArg Fin.val h)
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.givensMatrix_apply_of_ne_row hir1 hir2, ite_eq_left rfl, one_mul]
  · intro r _ hri
    rw [Matrix.givensMatrix_apply_of_ne_row hir1 hir2, ite_eq_right hri.symm, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Each Givens rotation `givensRotation n k` has orthonormal rows (`R_k * R_kᵀ = 1`). -/
theorem givensRotation_mul_transpose (n : ℕ) (k : Fin (n - 1)) :
    givensRotation n k * (givensRotation n k)ᵀ = 1 := by
  have hk_lt : k.1 + 1 < n := by omega
  have ha_pos : (0 : ℝ) < (n : ℝ) - k.1 := by
    have hle : (k.1 : ℝ) + 1 < n := by exact_mod_cast hk_lt
    linarith
  have ha1_nonneg : (0 : ℝ) ≤ (n : ℝ) - k.1 - 1 := by
    have hle : (k.1 : ℝ) + 1 ≤ n := by exact_mod_cast hk_lt.le
    linarith
  have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hcs :
      ‖Real.sqrt (1 / ((n : ℝ) - k.1))‖ ^ 2 +
        ‖-Real.sqrt (((n : ℝ) - k.1 - 1) / ((n : ℝ) - k.1))‖ ^ 2 = 1 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, neg_sq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg ha1_nonneg ha_pos.le)]
    field_simp [ha_pos.ne']
    ring
  have hmem : givensRotation n k ∈ Matrix.unitaryGroup (Fin n) ℝ :=
    Matrix.givensMatrix_mem_unitaryGroup hne hcs
  simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hmem

/-- Each Givens rotation `givensRotation n k` has orthonormal columns (`R_kᵀ * R_k = 1`). -/
theorem transpose_mul_givensRotation (n : ℕ) (k : Fin (n - 1)) :
    (givensRotation n k)ᵀ * givensRotation n k = 1 :=
  mul_eq_one_comm.mp (givensRotation_mul_transpose n k)

private noncomputable def givensPrefix (n : ℕ)
    (R : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.foldl t (fun acc (k : Fin t) ↦
    if hk : k.1 < n - 1 then R ⟨k.1, hk⟩ * acc else acc) 1

private lemma givensPrefix_zero (n : ℕ) (R : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ) :
    givensPrefix n R 0 = 1 :=
  Fin.foldl_zero _ _

private lemma givensPrefix_succ (n : ℕ) (R : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ)
    {t : ℕ} (ht : t < n - 1) :
    givensPrefix n R (t + 1) = R ⟨t, ht⟩ * givensPrefix n R t := by
  unfold givensPrefix
  rw [Fin.foldl_succ_last]
  simp only [Fin.val_last, Fin.val_castSucc, dite_eq_left ht]

private lemma givensPrefix_eq_foldl (n : ℕ) (R : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ) :
    givensPrefix n R (n - 1) = Fin.foldl (n - 1) (fun acc k ↦ R k * acc) 1 := by
  unfold givensPrefix
  congr 1
  ext acc k
  simp only [dite_eq_left k.2]

private lemma givensPrefix_mul_transpose (n : ℕ)
    (R : Fin (n - 1) → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k, R k * (R k)ᵀ = 1) (t : ℕ) :
    givensPrefix n R t * (givensPrefix n R t)ᵀ = 1 := by
  induction t with
  | zero => simp [givensPrefix_zero]
  | succ t ih =>
    by_cases ht : t < n - 1
    · rw [givensPrefix_succ n R ht, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (givensPrefix n R t), ih, Matrix.one_mul, hR]
    · have heq : givensPrefix n R (t + 1) = givensPrefix n R t := by
        unfold givensPrefix
        rw [Fin.foldl_succ_last]
        simp only [Fin.val_last, Fin.val_castSucc, dite_eq_right ht]
      rw [heq, ih]

/-- Product `R_{n-1} ⋯ R_1` of the `n - 1` adjacent-axis Givens rotations (equal to `1` for
`n ≤ 1`). -/
@[expose] noncomputable def givensProduct (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.foldl (n - 1) (fun acc k ↦ givensRotation n k * acc) 1

theorem givensProduct_def (n : ℕ) :
    givensProduct n = Fin.foldl (n - 1) (fun acc k ↦ givensRotation n k * acc) 1 := rfl

@[simp, grind =] theorem givensProduct_apply (n : ℕ) (i j : Fin n) :
    givensProduct n i j =
      (Fin.foldl (n - 1) (fun acc k ↦ givensRotation n k * acc)
        (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

/-- For `n ≤ 1`, the empty Givens product equals the identity matrix. -/
theorem givensProduct_of_le_one {n : ℕ} (hn : n ≤ 1) : givensProduct n = 1 := by
  have h0 : n - 1 = 0 := by omega
  simp [givensProduct_def, h0]

/-- `givensProduct n` is orthogonal (`R * Rᵀ = 1`). -/
theorem givensProduct_mul_transpose (n : ℕ) :
    givensProduct n * (givensProduct n)ᵀ = 1 := by
  rw [givensProduct_def, ← givensPrefix_eq_foldl]
  exact givensPrefix_mul_transpose n (givensRotation n) (givensRotation_mul_transpose n) (n - 1)

/-- `givensProduct n` has orthonormal columns (`Rᵀ * R = 1`). -/
theorem transpose_mul_givensProduct (n : ℕ) :
    (givensProduct n)ᵀ * givensProduct n = 1 :=
  mul_eq_one_comm.mp (givensProduct_mul_transpose n)

private lemma givensPrefix_invariant (n : ℕ) (t : ℕ) (ht : t < n) (i j : Fin n) :
    givensPrefix n (givensRotation n) t i j =
      if i.1 < t then upperHessenbergOrtho n j i
      else if i.1 = t then
        if j.1 = 0 then Real.sqrt (((n : ℝ) - t) / (n : ℝ))
        else if j.1 ≤ t then
          Real.sqrt (((n : ℝ) - t) / (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1)))
        else 0
      else if i = j then 1
      else 0 := by
  induction t generalizing i j with
  | zero =>
    rw [givensPrefix_zero]
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · have hij : i = j := Fin.ext (hi0.trans hj0.symm)
        subst hij
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [Matrix.one_apply_eq i]
        simp [hj0, div_self hn_pos.ne']
      · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi0)
        rw [Matrix.one_apply_ne hij]
        simp [hi0, hj0]
    · simp [Matrix.one_apply, hi0]
  | succ t ih =>
    have ht_lt : t < n - 1 := by omega
    have ha_pos : (0 : ℝ) < (n : ℝ) - t := by
      have hle : (t : ℝ) + 1 < n := by exact_mod_cast ht
      linarith
    have ha1_pos : (0 : ℝ) < (n : ℝ) - t - 1 := by
      have hle : (t : ℝ) + 1 < n := by exact_mod_cast ht
      linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [givensPrefix_succ n (givensRotation n) ht_lt, givensRotation_def]
    by_cases hi_fst : i.1 = t
    · rw [givensMatrix_mul_row_fst ⟨t, ht_lt⟩ _ _ _ hi_fst j,
        ih (by omega), ih (by omega)]
      have hnot_lt : ¬ t + 1 < t := by omega
      have hne_t : t + 1 ≠ t := by omega
      have hlt_succ : i.1 < t + 1 := by omega
      simp only [lt_irrefl, ite_false, ite_true, hnot_lt, hne_t, hlt_succ]
      by_cases hj0 : j.1 = 0
      · have h_snd_ne : (⟨t + 1, ht⟩ : Fin n) ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [upperHessenbergOrtho_row_zero n hj0 i]
        simp only [hj0, h_snd_ne, ite_true, ite_false, mul_zero, sub_zero]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [ha_pos.ne', hn_pos.ne']
      · by_cases hjt : j.1 ≤ t
        · have hj_pos : 0 < j.1 := by omega
          have hj_le_i : j.1 ≤ i.1 := by omega
          have h_snd_ne : (⟨t + 1, ht⟩ : Fin n) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hsub_pos : (0 : ℝ) < (n : ℝ) - j.1 := by
            have hle : (j.1 : ℝ) < n := by exact_mod_cast j.isLt
            linarith
          have hsub1_pos : (0 : ℝ) < (n : ℝ) - j.1 + 1 := by linarith
          rw [upperHessenbergOrtho_upper n hj_pos hj_le_i]
          simp only [hj0, hjt, h_snd_ne, ite_false, ite_true, mul_zero, sub_zero]
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [ha_pos.ne', hsub_pos.ne', hsub1_pos.ne']
        · by_cases hj_next : j.1 = t + 1
          · have hsub : i.1 + 1 = j.1 := by omega
            have h_snd_eq : (⟨t + 1, ht⟩ : Fin n) = j := Fin.ext hj_next.symm
            have hcast : ((n : ℝ) - (t : ℝ) - 1) / ((n : ℝ) - (t : ℝ)) =
                ((n : ℝ) - (j.1 : ℝ)) / ((n : ℝ) - (j.1 : ℝ) + 1) := by
              rw [hj_next]; push_cast; ring
            rw [upperHessenbergOrtho_subdiag n hsub]
            simp only [hj0, hjt, h_snd_eq, ite_false, ite_true, mul_zero, mul_one, zero_sub]
            rw [hcast]
          · have hlt_uh : i.1 + 1 < j.1 := by omega
            have h_snd_ne : (⟨t + 1, ht⟩ : Fin n) ≠ j := fun h ↦
              hj_next (congrArg Fin.val h).symm
            rw [upperHessenbergOrtho_eq_zero_of_lt n hlt_uh]
            simp [hj0, hjt, h_snd_ne]
    · by_cases hi_snd : i.1 = t + 1
      · rw [givensMatrix_mul_row_snd ⟨t, ht_lt⟩ _ _ _ hi_snd j,
          ih (by omega), ih (by omega)]
        have hnot_lt : ¬ t + 1 < t := by omega
        have hne_t : t + 1 ≠ t := by omega
        have h_snd_eq : (⟨t + 1, ht⟩ : Fin n) = i := Fin.ext hi_snd.symm
        simp only [lt_irrefl, ite_false, ite_true, hnot_lt, hne_t, h_snd_eq]
        have hrhs :
            (if i.1 < t + 1 then upperHessenbergOrtho n j i
              else if i.1 = t + 1 then
                if j.1 = 0 then Real.sqrt (((n : ℝ) - (t + 1 : ℕ)) / (n : ℝ))
                else if j.1 ≤ t + 1 then
                  Real.sqrt (((n : ℝ) - (t + 1 : ℕ)) / (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1)))
                else 0
              else if i = j then 1
              else 0) =
              if j.1 = 0 then Real.sqrt (((n : ℝ) - (t + 1 : ℕ)) / (n : ℝ))
              else if j.1 ≤ t + 1 then
                Real.sqrt (((n : ℝ) - (t + 1 : ℕ)) / (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1)))
              else 0 := by
          split_ifs <;> first | rfl | omega
        rw [hrhs]
        by_cases hj0 : j.1 = 0
        · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
          have hcast : (((n : ℝ) - (t : ℝ) - 1) / ((n : ℝ) - (t : ℝ))) *
              (((n : ℝ) - (t : ℝ)) / (n : ℝ)) =
              ((n : ℝ) - ((t + 1 : ℕ) : ℝ)) / (n : ℝ) := by
            push_cast; field_simp [ha_pos.ne', hn_pos.ne']; ring
          simp only [hj0, hij, ite_true, ite_false, mul_zero, add_zero]
          rw [← Real.sqrt_mul (div_nonneg ha1_pos.le ha_pos.le), hcast]
        · by_cases hjt : j.1 ≤ t
          · have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
            have hle_succ : j.1 ≤ t + 1 := by omega
            have hsub_pos : (0 : ℝ) < (n : ℝ) - j.1 := by
              have hle : (j.1 : ℝ) < n := by exact_mod_cast j.isLt
              linarith
            have hsub1_pos : (0 : ℝ) < (n : ℝ) - j.1 + 1 := by linarith
            have hcast : (((n : ℝ) - (t : ℝ) - 1) / ((n : ℝ) - (t : ℝ))) *
                (((n : ℝ) - (t : ℝ)) / (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1))) =
                ((n : ℝ) - ((t + 1 : ℕ) : ℝ)) / (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1)) := by
              push_cast; field_simp [ha_pos.ne', hsub_pos.ne', hsub1_pos.ne']; ring
            simp only [hj0, hjt, hle_succ, hij, ite_false, ite_true, mul_zero, add_zero]
            rw [← Real.sqrt_mul (div_nonneg ha1_pos.le ha_pos.le), hcast]
          · by_cases hj_next : j.1 = t + 1
            · have hij : i = j := Fin.ext (hi_snd.trans hj_next.symm)
              have hle_succ : j.1 ≤ t + 1 := by omega
              have h1 : (if i = j then (1 : ℝ) else 0) = 1 := by
                split_ifs
                rfl
              have hcast : 1 / ((n : ℝ) - (t : ℝ)) =
                  ((n : ℝ) - ((t + 1 : ℕ) : ℝ)) /
                    (((n : ℝ) - j.1) * ((n : ℝ) - j.1 + 1)) := by
                rw [hj_next]; push_cast
                have hd1 : (n : ℝ) - ((t : ℝ) + 1) ≠ 0 := by linarith
                have hd2 : (n : ℝ) - ((t : ℝ) + 1) + 1 ≠ 0 := by linarith
                field_simp [ha_pos.ne', hd1, hd2]; ring
              simp only [hj0, hjt, hle_succ, h1, ite_false, ite_true,
                mul_zero, mul_one, zero_add, hcast]
            · have hij : i ≠ j := fun h ↦ hj_next (h ▸ hi_snd)
              have hle_succ : ¬ j.1 ≤ t + 1 := by omega
              simp [hj0, hjt, hle_succ, hij]
      · rw [givensMatrix_mul_row_other ⟨t, ht_lt⟩ _ _ _ hi_fst hi_snd j, ih (by omega)]
        by_cases hlt : i.1 < t
        · have hlt' : i.1 < t + 1 := by omega
          simp [hlt, hlt']
        · have hnot1 : ¬ i.1 < t + 1 := by omega
          simp [hlt, hnot1, hi_snd, hi_fst]

/-- The product of the `n - 1` Givens rotations equals `Qᵀ`. -/
theorem givensProduct_eq_transpose (n : ℕ) :
    givensProduct n = (upperHessenbergOrtho n)ᵀ := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    rw [givensProduct_def, ← givensPrefix_eq_foldl, Nat.add_sub_cancel]
    ext i j
    rw [givensPrefix_invariant (m + 1) m (Nat.lt_succ_self m) i j, Matrix.transpose_apply]
    by_cases him : i.1 < m
    · simp [him]
    · have him_eq : i.1 = m := by omega
      have h_if :
          (if i.1 < m then upperHessenbergOrtho (m + 1) j i
            else if i.1 = m then
              if j.1 = 0 then Real.sqrt (((m + 1 : ℕ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ))
              else if j.1 ≤ m then
                Real.sqrt (((m + 1 : ℕ) - (m : ℝ)) /
                  (((m + 1 : ℕ) - j.1) * ((m + 1 : ℕ) - j.1 + 1)))
              else 0
            else if i = j then 1
            else 0) =
            if j.1 = 0 then Real.sqrt (((m + 1 : ℕ) - (m : ℝ)) / ((m + 1 : ℕ) : ℝ))
            else if j.1 ≤ m then
              Real.sqrt (((m + 1 : ℕ) - (m : ℝ)) /
                (((m + 1 : ℕ) - j.1) * ((m + 1 : ℕ) - j.1 + 1)))
            else 0 := by
        split_ifs <;> rfl
      rw [h_if]
      have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      by_cases hj0 : j.1 = 0
      · rw [upperHessenbergOrtho_row_zero (m + 1) hj0 i]
        simp only [hj0, ite_true, hdiff]
      · have hj_pos : 0 < j.1 := by omega
        have hjm : j.1 ≤ m := by omega
        have hji : j.1 ≤ i.1 := by omega
        rw [upperHessenbergOrtho_upper (m + 1) hj_pos hji]
        simp only [hj0, hjm, ite_false, ite_true, hdiff]

/-- `upperHessenbergOrtho n` has orthonormal rows (`Q * Qᵀ = 1`). -/
theorem upperHessenbergOrtho_mul_transpose (n : ℕ) :
    upperHessenbergOrtho n * (upperHessenbergOrtho n)ᵀ = 1 := by
  have h := transpose_mul_givensProduct n
  rwa [givensProduct_eq_transpose, Matrix.transpose_transpose] at h

/-- `upperHessenbergOrtho n` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem transpose_mul_upperHessenbergOrtho (n : ℕ) :
    (upperHessenbergOrtho n)ᵀ * upperHessenbergOrtho n = 1 := by
  have h := givensProduct_mul_transpose n
  rwa [givensProduct_eq_transpose, Matrix.transpose_transpose] at h

/-- `Q` maps the all-ones vector `1` to `√n • e₀` whenever `0 < n`. -/
theorem upperHessenbergOrtho_mulVec_one (n : ℕ) (hn : 0 < n) :
    upperHessenbergOrtho n *ᵥ (fun _ ↦ 1) = Real.sqrt n • Pi.single ⟨0, hn⟩ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
    rw [hi_eq, Pi.single_eq_same, mul_one]
    have hsum : ∑ j : Fin n, upperHessenbergOrtho n ⟨0, hn⟩ j * 1 =
        (n : ℝ) * Real.sqrt (1 / (n : ℝ)) := by
      simp
    rw [hsum, one_div, Real.sqrt_inv]
    calc (n : ℝ) * (Real.sqrt n)⁻¹ = (Real.sqrt n * Real.sqrt n) * (Real.sqrt n)⁻¹ := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n := by rw [mul_assoc, mul_inv_cancel₀ hsq, mul_one]
  · have hi_ne : i ≠ ⟨0, hn⟩ := fun h ↦ hi0 (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hi_ne, mul_zero]
    have hrow0 : ∀ j : Fin n, upperHessenbergOrtho n ⟨0, hn⟩ j = Real.sqrt (1 / (n : ℝ)) :=
      fun j ↦ upperHessenbergOrtho_row_zero n (i := ⟨0, hn⟩) rfl j
    have horth : (upperHessenbergOrtho n * (upperHessenbergOrtho n)ᵀ) i ⟨0, hn⟩ = 0 := by
      rw [upperHessenbergOrtho_mul_transpose n, Matrix.one_apply_ne hi_ne]
    rw [Matrix.mul_apply] at horth
    have hfactor : (∑ x : Fin n, upperHessenbergOrtho n i x * 1) * Real.sqrt (1 / (n : ℝ)) = 0 := by
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans horth
      rw [mul_one, Matrix.transpose_apply, hrow0 j]
    have hsqrt_pos : Real.sqrt (1 / (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hfactor).resolve_right hsqrt_pos

/-- Dropping the first column of `Qᵀ` produces an orthonormal disagreement basis of size
`(n + 1) × n`. -/
theorem isDisagreementBasis_upperHessenbergReducedBasis (n : ℕ) :
    Matrix.IsDisagreementBasis ((upperHessenbergOrtho (n + 1))ᵀ.submatrix id Fin.succ) := by
  let Q := upperHessenbergOrtho (n + 1)
  let R := Qᵀ.submatrix id Fin.succ
  rw [Matrix.isDisagreementBasis_def]
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hmul := congrFun (upperHessenbergOrtho_mulVec_one (n + 1) (Nat.succ_pos n)) j.succ
    simpa [R, Q, Matrix.mulVec, dotProduct, Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hmul
  · ext j k
    have hjk : (Q * Qᵀ) j.succ k.succ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) j.succ k.succ :=
      by rw [upperHessenbergOrtho_mul_transpose]
    simpa [R, Q, Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using hjk
  · ext i₁ i₂
    have hik : (Qᵀ * Q) i₁ i₂ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i₁ i₂ := by
      rw [transpose_mul_upperHessenbergOrtho]
    have hsplit : (Qᵀ * Q) i₁ i₂ = Q 0 i₁ * Q 0 i₂ + (R * Rᵀ) i₁ i₂ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [R, Q, Matrix.mul_apply]
    have h01 : Q 0 i₁ = Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) :=
      upperHessenbergOrtho_row_zero (n + 1) rfl i₁
    have h02 : Q 0 i₂ = Real.sqrt (1 / ((n + 1 : ℕ) : ℝ)) :=
      upperHessenbergOrtho_row_zero (n + 1) rfl i₂
    have hprod : Q 0 i₁ * Q 0 i₂ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [h01, h02, ← sq, Real.sq_sqrt (by positivity), one_div]
    have hone : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i₁ i₂ = if i₁ = i₂ then 1 else 0 :=
      Matrix.one_apply
    change (R * Rᵀ) i₁ i₂ = Matrix.consensusProjMatrix (Fin (n + 1)) i₁ i₂
    rw [Matrix.consensusProjMatrix_apply, Fintype.card_fin]
    linarith [hik, hsplit, hprod, hone]

/-- Literally printed piecewise Givens rotation formula from Appendix B, where the radicands
use `n - k - 1` and `n - k - 2` in `0`-indexed `k` (corresponding to `1 / (n - k)` and
`(n - k - 1) / (n - k)` in `1`-indexed notation). -/
@[expose] noncomputable def givensRotationPrinted (n : ℕ) (k : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    (Real.sqrt (1 / ((n : ℝ) - k.1 - 1)))
    (-Real.sqrt (((n : ℝ) - k.1 - 2) / ((n : ℝ) - k.1 - 1)))

theorem givensRotationPrinted_def (n : ℕ) (k : Fin (n - 1)) :
    givensRotationPrinted n k =
      Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Real.sqrt (1 / ((n : ℝ) - k.1 - 1)))
        (-Real.sqrt (((n : ℝ) - k.1 - 2) / ((n : ℝ) - k.1 - 1))) := rfl

@[simp, grind =] theorem givensRotationPrinted_apply (n : ℕ) (k : Fin (n - 1)) (i j : Fin n) :
    givensRotationPrinted n k i j =
      Matrix.givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Real.sqrt (1 / ((n : ℝ) - k.1 - 1)))
        (-Real.sqrt (((n : ℝ) - k.1 - 2) / ((n : ℝ) - k.1 - 1))) i j := rfl

/-- Product `R_{n-1} ⋯ R_1` using the literally printed piecewise Givens formula. -/
@[expose] noncomputable def givensProductPrinted (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.foldl (n - 1) (fun acc k ↦ givensRotationPrinted n k * acc) 1

theorem givensProductPrinted_def (n : ℕ) :
    givensProductPrinted n =
      Fin.foldl (n - 1) (fun acc k ↦ givensRotationPrinted n k * acc) 1 := rfl

@[simp, grind =] theorem givensProductPrinted_apply (n : ℕ) (i j : Fin n) :
    givensProductPrinted n i j =
      (Fin.foldl (n - 1) (fun acc k ↦ givensRotationPrinted n k * acc)
        (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

/-- Counterexample at `n = 3` showing that the literally printed piecewise formula in Appendix B
does not produce `Qᵀ`: its `(0, 0)` entry is `√(1 / 2)` rather than `√(1 / 3)`. -/
theorem givensProductPrinted_fin_three_ne_transpose :
    givensProductPrinted 3 ≠ (upperHessenbergOrtho 3)ᵀ := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have hprod : givensProductPrinted 3 =
      givensRotationPrinted 3 ⟨1, by omega⟩ * (givensRotationPrinted 3 ⟨0, by omega⟩ * 1) := by
    rw [givensProductPrinted_def, ← givensPrefix_eq_foldl,
      givensPrefix_succ 3 (givensRotationPrinted 3) (by omega),
      givensPrefix_succ 3 (givensRotationPrinted 3) (by omega),
      givensPrefix_zero]
  rw [hprod, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have h10 : givensRotationPrinted 3 ⟨1, by omega⟩ 0 0 = 1 := by
    rw [givensRotationPrinted_apply, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]
    simp
  have h11 : givensRotationPrinted 3 ⟨1, by omega⟩ 0 1 = 0 := by
    rw [givensRotationPrinted_apply, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]
    simp
  have h12 : givensRotationPrinted 3 ⟨1, by omega⟩ 0 2 = 0 := by
    rw [givensRotationPrinted_apply, Matrix.givensMatrix_apply_of_ne_row (by decide) (by decide)]
    simp
  have h00_rot : givensRotationPrinted 3 ⟨0, by omega⟩ 0 0 = Real.sqrt (1 / 2) := by
    rw [givensRotationPrinted_apply]
    change Matrix.givensMatrix (0 : Fin 3) (1 : Fin 3) _ _ 0 0 = _
    rw [Matrix.givensMatrix_apply_pp]
    norm_num
  have hQ00 : (upperHessenbergOrtho 3)ᵀ 0 0 = Real.sqrt (1 / 3) := by
    rw [Matrix.transpose_apply, upperHessenbergOrtho_row_zero 3 rfl 0]
    norm_num
  rw [h10, h11, h12, h00_rot, hQ00] at h00
  simp only [one_mul, zero_mul, add_zero] at h00
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h00
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end GivensFactorization

/-! ### 3. Block Diagonalization and Characteristic Polynomial Reduction -/

section ReducedMatrix

/-- Reduced `(m × m)` matrix `[Q L Qᵀ]_{2:(m+1), 2:(m+1)}` obtained by conjugating `L` by
`upperHessenbergOrtho (m + 1)` and dropping the first row and column. -/
@[expose] noncomputable def reducedMatrix {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ).submatrix
    Fin.succ Fin.succ

theorem reducedMatrix_def {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    reducedMatrix L =
      (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ).submatrix
        Fin.succ Fin.succ := rfl

@[simp, grind =] theorem reducedMatrix_apply {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin m) :
    reducedMatrix L i j =
      (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ) i.succ j.succ := rfl

/-- `reducedMatrix L` coincides with `Rᵀ * L * R` for the upper Hessenberg disagreement basis
`R = Qᵀ.submatrix id Fin.succ`. -/
theorem reducedMatrix_eq_conj_reducedBasis {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    reducedMatrix L =
      ((upperHessenbergOrtho (m + 1))ᵀ.submatrix id Fin.succ)ᵀ * L *
        ((upperHessenbergOrtho (m + 1))ᵀ.submatrix id Fin.succ) := by
  ext i j
  simp [reducedMatrix_apply, Matrix.mul_apply]

theorem reducedMatrix_transpose {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (reducedMatrix L)ᵀ = reducedMatrix Lᵀ := by
  rw [reducedMatrix_eq_conj_reducedBasis, reducedMatrix_eq_conj_reducedBasis,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Symmetry transfers from `L` to `reducedMatrix L`. -/
theorem isSymm_reducedMatrix {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsSymm) : (reducedMatrix L).IsSymm := by
  rw [Matrix.IsSymm, reducedMatrix_transpose, hL.eq]

/-- Hermiticity transfers from `L` to `reducedMatrix L`. -/
theorem isHermitian_reducedMatrix {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsHermitian) : (reducedMatrix L).IsHermitian := by
  rw [reducedMatrix_eq_conj_reducedBasis]
  exact Matrix.isHermitian_reducedMatrix hL _

/-- Positive semidefiniteness transfers from `L` to `reducedMatrix L`. -/
theorem posSemidef_reducedMatrix {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.PosSemidef) : (reducedMatrix L).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_reducedMatrix hL.isHermitian)
    fun w ↦ ?_
  rw [reducedMatrix_eq_conj_reducedBasis]
  exact Matrix.dotProduct_reducedMatrix_nonneg hL
    ((upperHessenbergOrtho (m + 1))ᵀ.submatrix id Fin.succ) w

/-- When `L *ᵥ 1 = 0`, column `0` of `Q * L * Qᵀ` vanishes identically. -/
theorem conj_upperHessenbergOrtho_col_zero {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (i : Fin (m + 1)) :
    (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ) i 0 = 0 := by
  let Q := upperHessenbergOrtho (m + 1)
  let c := Real.sqrt (1 / ((m + 1 : ℕ) : ℝ))
  have hcol : ∀ k : Fin (m + 1), (L * Qᵀ) k 0 = 0 := fun k ↦ by
    rw [Matrix.mul_apply]
    have hsum : ∑ r : Fin (m + 1), L k r * Qᵀ r 0 = c * (L *ᵥ (fun _ ↦ 1)) k := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.transpose_apply]
      dsimp only [Q, c]
      rw [upperHessenbergOrtho_row_zero (m + 1) rfl r, mul_one, mul_comm]
    rw [hsum, hL1, Pi.zero_apply, mul_zero]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hcol k, mul_zero]

/-- When `L` is symmetric and `L *ᵥ 1 = 0`, row `0` of `Q * L * Qᵀ` vanishes identically. -/
theorem conj_upperHessenbergOrtho_row_zero {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (j : Fin (m + 1)) :
    (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ) 0 j = 0 := by
  have hT : (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ)ᵀ =
      upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hL.eq,
      Matrix.mul_assoc]
  rw [← hT, Matrix.transpose_apply]
  exact conj_upperHessenbergOrtho_col_zero hL1 j

/-- Under `L.IsSymm` and `L *ᵥ 1 = 0`, `Q * L * Qᵀ` is block diagonal with `0` in the `(0, 0)`
block and `reducedMatrix L` in the `(1..m, 1..m)` block. -/
theorem conj_upperHessenbergOrtho_reindex_fromBlocks {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) :
    (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))).symm =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (reducedMatrix L) := by
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  change (upperHessenbergOrtho (m + 1) * L * (upperHessenbergOrtho (m + 1))ᵀ).reindex
    e.symm e.symm = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (reducedMatrix L)
  have he_inl : ∀ a : Fin 1, e (Sum.inl a) = 0 := fun a ↦ by
    ext
    simp [e, Fin.eq_zero a]
  have he_inr : ∀ b : Fin m, e (Sum.inr b) = b.succ := fun b ↦ by
    ext
    simp [e]
  ext (i | i) (j | j)
  · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inl, he_inl,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, conj_upperHessenbergOrtho_col_zero hL1 0]
  · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inl, he_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      conj_upperHessenbergOrtho_row_zero hL hL1 j.succ]
  · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inr, he_inl,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, conj_upperHessenbergOrtho_col_zero hL1 i.succ]
  · rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, he_inr, he_inr,
      Matrix.fromBlocks_apply₂₂, reducedMatrix_apply]

/-- When `L` is symmetric and `L *ᵥ 1 = 0`, the characteristic polynomial factors as
`L.charpoly = X * (reducedMatrix L).charpoly`. -/
theorem charpoly_eq_X_mul_reducedMatrix_charpoly {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0) :
    L.charpoly = Polynomial.X * (reducedMatrix L).charpoly := by
  let Q := upperHessenbergOrtho (m + 1)
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have hsim : (Q * L * Qᵀ).charpoly = L.charpoly := by
    rw [Matrix.charpoly_mul_comm (Q * L) Qᵀ, ← Matrix.mul_assoc,
      transpose_mul_upperHessenbergOrtho (m + 1), Matrix.one_mul]
  rw [← hsim, ← Matrix.charpoly_reindex e.symm (Q * L * Qᵀ),
    conj_upperHessenbergOrtho_reindex_fromBlocks hL hL1, Matrix.charpoly_fromBlocks_zero₁₂]
  simp [Matrix.charpoly_zero]

end ReducedMatrix

/-! ### 4. Isometric Coordinate Equivalence and Optimization Reduction -/

section OptimizationEquivalence

/-- Coordinate reduction map `r ↦ [Q r]_{2:(m+1)}` from `EuclideanSpace ℝ (Fin (m + 1))`
to `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def reduceVec {m : ℕ} (r : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ (upperHessenbergOrtho (m + 1) *ᵥ r.ofLp) j.succ

theorem reduceVec_def {m : ℕ} (r : EuclideanSpace ℝ (Fin (m + 1))) :
    reduceVec r = WithLp.toLp 2 fun j : Fin m ↦ (upperHessenbergOrtho (m + 1) *ᵥ r.ofLp) j.succ :=
  rfl

@[simp, grind =] theorem reduceVec_apply {m : ℕ} (r : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    reduceVec r j = (upperHessenbergOrtho (m + 1) *ᵥ r.ofLp) j.succ := rfl

/-- Coordinate lift map `y ↦ Qᵀ * concat(0, y)` from `EuclideanSpace ℝ (Fin m)`
to `EuclideanSpace ℝ (Fin (m + 1))`. -/
@[expose] noncomputable def liftVec {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 ((upperHessenbergOrtho (m + 1))ᵀ *ᵥ Fin.cons 0 y.ofLp)

theorem liftVec_def {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    liftVec y = WithLp.toLp 2 ((upperHessenbergOrtho (m + 1))ᵀ *ᵥ Fin.cons 0 y.ofLp) := rfl

@[simp, grind =] theorem liftVec_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (i : Fin (m + 1)) :
    liftVec y i = ((upperHessenbergOrtho (m + 1))ᵀ *ᵥ Fin.cons 0 y.ofLp) i := rfl

theorem reduceVec_sub {m : ℕ} (r₁ r₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    reduceVec (r₁ - r₂) = reduceVec r₁ - reduceVec r₂ := by
  ext j
  simp only [reduceVec_apply, PiLp.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]

theorem liftVec_sub {m : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    liftVec (y₁ - y₂) = liftVec y₁ - liftVec y₂ := by
  ext i
  simp only [liftVec_apply, PiLp.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, WithLp.ofLp_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Every lifted vector `liftVec y` lies in the zero-sum hyperplane `∑ i, (liftVec y) i = 0`. -/
theorem sum_liftVec {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin (m + 1), liftVec y i = 0 := by
  let Q := upperHessenbergOrtho (m + 1)
  have hsum : ∑ i : Fin (m + 1), liftVec y i =
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ (Qᵀ *ᵥ Fin.cons 0 y.ofLp) := by
    simp [dotProduct, liftVec_apply, Q]
  rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    upperHessenbergOrtho_mulVec_one (m + 1) (Nat.succ_pos m), dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

/-- `liftVec` preserves the Euclidean norm (`‖liftVec y‖ = ‖y‖`). -/
theorem norm_liftVec {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖liftVec y‖ = ‖y‖ := by
  let Q := upperHessenbergOrtho (m + 1)
  have hsq : ‖liftVec y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot : ∑ i : Fin (m + 1), (liftVec y i) ^ 2 =
        (Qᵀ *ᵥ Fin.cons 0 y.ofLp) ⬝ᵥ (Qᵀ *ᵥ Fin.cons 0 y.ofLp) := by
      simp [dotProduct, sq, liftVec_apply, Q]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, upperHessenbergOrtho_mul_transpose (m + 1), Matrix.one_mulVec,
      dotProduct, Fin.sum_univ_succ]
    simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_sq_liftVec {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    ‖liftVec y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [norm_liftVec]

/-- `liftVec` is an isometric embedding
`EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isometry_liftVec (m : ℕ) : Isometry (liftVec (m := m)) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← liftVec_sub, norm_liftVec]

/-- `reduceVec` is a left inverse to `liftVec` on all of `EuclideanSpace ℝ (Fin m)`. -/
theorem reduceVec_liftVec {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    reduceVec (liftVec y) = y := by
  ext j
  have hof : (liftVec y).ofLp = (upperHessenbergOrtho (m + 1))ᵀ *ᵥ Fin.cons 0 y.ofLp := rfl
  simp [reduceVec_apply, hof, Matrix.mulVec_mulVec, upperHessenbergOrtho_mul_transpose (m + 1)]

/-- `liftVec` is a left inverse to `reduceVec` on the zero-sum hyperplane `∑ i, r i = 0`. -/
theorem liftVec_reduceVec {m : ℕ} {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    liftVec (reduceVec r) = r := by
  let Q := upperHessenbergOrtho (m + 1)
  have h0 : (Q *ᵥ r.ofLp) 0 = 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hconst : ∀ k : Fin (m + 1), Q 0 k * r.ofLp k =
        Real.sqrt (1 / ((m + 1 : ℕ) : ℝ)) * r k := fun k ↦ by
      dsimp only [Q]
      rw [upperHessenbergOrtho_row_zero (m + 1) rfl k]
    simp_rw [hconst, ← Finset.mul_sum, hr, mul_zero]
  have hcons : Fin.cons (0 : ℝ) (reduceVec r).ofLp = Q *ᵥ r.ofLp := by
    ext i
    refine Fin.cases ?_ ?_ i
    · exact h0.symm
    · intro j; rfl
  ext i
  rw [liftVec_apply, hcons, Matrix.mulVec_mulVec, transpose_mul_upperHessenbergOrtho (m + 1),
    Matrix.one_mulVec]

/-- `reduceVec` preserves the Euclidean norm on the zero-sum hyperplane `∑ i, r i = 0`. -/
theorem norm_reduceVec {m : ℕ} {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    ‖reduceVec r‖ = ‖r‖ := by
  calc ‖reduceVec r‖ = ‖liftVec (reduceVec r)‖ := (norm_liftVec _).symm
    _ = ‖r‖ := by rw [liftVec_reduceVec hr]

theorem norm_sq_reduceVec {m : ℕ} {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    ‖reduceVec r‖ ^ 2 = ‖r‖ ^ 2 := by
  rw [norm_reduceVec hr]

/-- `reduceVec` preserves distances between vectors in the zero-sum hyperplane. -/
theorem dist_reduceVec_eq {m : ℕ} {r₁ r₂ : EuclideanSpace ℝ (Fin (m + 1))}
    (h₁ : ∑ i, r₁ i = 0) (h₂ : ∑ i, r₂ i = 0) :
    dist (reduceVec r₁) (reduceVec r₂) = dist r₁ r₂ := by
  have hsub : ∑ i, (r₁ - r₂) i = 0 := by
    simp [Finset.sum_sub_distrib, h₁, h₂]
  rw [dist_eq_norm, dist_eq_norm, ← reduceVec_sub, norm_reduceVec hsub]

/-- `reduceVec` is `1`-Lipschitz everywhere on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem dist_reduceVec_le {m : ℕ} (r₁ r₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    dist (reduceVec r₁) (reduceVec r₂) ≤ dist r₁ r₂ := by
  let Q := upperHessenbergOrtho (m + 1)
  rw [dist_eq_norm, dist_eq_norm, ← reduceVec_sub]
  have hsq : ‖reduceVec (r₁ - r₂)‖ ^ 2 ≤ ‖r₁ - r₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hq : ∑ i : Fin (m + 1), (r₁ - r₂) i ^ 2 =
        ∑ i : Fin (m + 1), (Q *ᵥ (r₁ - r₂).ofLp) i ^ 2 := by
      have hdot : (Q *ᵥ (r₁ - r₂).ofLp) ⬝ᵥ (Q *ᵥ (r₁ - r₂).ofLp) =
          (r₁ - r₂).ofLp ⬝ᵥ (r₁ - r₂).ofLp := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          transpose_mul_upperHessenbergOrtho (m + 1), Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot.symm
    rw [hq, Fin.sum_univ_succ]
    have h0 : 0 ≤ (Q *ᵥ (r₁ - r₂).ofLp) 0 ^ 2 := sq_nonneg _
    simp only [reduceVec_apply]
    dsimp only [Q]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `reduceVec` restricts to a bijection between the constrained sphere-hyperplane slice
`{r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0}` and the reduced unit sphere `{y | ‖y‖ ^ 2 = 1}`. -/
theorem reduceVec_bijOn (m : ℕ) :
    Set.BijOn reduceVec
      {r : EuclideanSpace ℝ (Fin (m + 1)) | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0}
      {y : EuclideanSpace ℝ (Fin m) | ‖y‖ ^ 2 = 1} := by
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · exact (norm_sq_reduceVec hr.2).trans hr.1
  · calc r₁ = liftVec (reduceVec r₁) := (liftVec_reduceVec hr₁.2).symm
      _ = liftVec (reduceVec r₂) := by rw [heq]
      _ = r₂ := liftVec_reduceVec hr₂.2
  · exact ⟨liftVec y, ⟨(norm_sq_liftVec y).trans hy, sum_liftVec y⟩, reduceVec_liftVec y⟩

/-- `liftVec` restricts to a bijection between `{y | ‖y‖ ^ 2 = 1}` and
`{r | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0}`. -/
theorem liftVec_bijOn (m : ℕ) :
    Set.BijOn liftVec
      {y : EuclideanSpace ℝ (Fin m) | ‖y‖ ^ 2 = 1}
      {r : EuclideanSpace ℝ (Fin (m + 1)) | ‖r‖ ^ 2 = 1 ∧ ∑ i, r i = 0} := by
  refine ⟨fun y hy ↦ ⟨(norm_sq_liftVec y).trans hy, sum_liftVec y⟩,
    (isometry_liftVec m).injective.injOn, fun r hr ↦ ?_⟩
  exact ⟨reduceVec r, (norm_sq_reduceVec hr.2).trans hr.1, liftVec_reduceVec hr.2⟩

/-- Quadratic form identity `(liftVec y)ᵀ L (liftVec y) = yᵀ (reducedMatrix L) y`. -/
theorem quadForm_liftVec {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (liftVec y).ofLp ⬝ᵥ (L *ᵥ (liftVec y).ofLp) = y.ofLp ⬝ᵥ (reducedMatrix L *ᵥ y.ofLp) := by
  let Q := upperHessenbergOrtho (m + 1)
  let v : Fin (m + 1) → ℝ := Fin.cons 0 y.ofLp
  have hof : (liftVec y).ofLp = Qᵀ *ᵥ v := rfl
  have hquad : (Qᵀ *ᵥ v) ⬝ᵥ (L *ᵥ (Qᵀ *ᵥ v)) = v ⬝ᵥ ((Q * L * Qᵀ) *ᵥ v) := by
    calc (Qᵀ *ᵥ v) ⬝ᵥ (L *ᵥ (Qᵀ *ᵥ v))
        = ((Qᵀ *ᵥ v) ᵥ* L) ⬝ᵥ (Qᵀ *ᵥ v) := Matrix.dotProduct_mulVec (Qᵀ *ᵥ v) L (Qᵀ *ᵥ v)
      _ = (v ᵥ* (Q * L)) ⬝ᵥ (Qᵀ *ᵥ v) := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.vecMul_vecMul]
      _ = v ⬝ᵥ ((Q * L) *ᵥ (Qᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v (Q * L) (Qᵀ *ᵥ v)).symm
      _ = v ⬝ᵥ ((Q * L * Qᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  rw [hof, hquad]
  simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, zero_mul, mul_zero,
    zero_add, Fin.cons_succ, reducedMatrix_apply, Q]

/-- Quadratic form identity `yᵀ (reducedMatrix L) y = rᵀ L r` for `y = reduceVec r` when
`∑ i, r i = 0`. -/
theorem quadForm_reduceVec {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    (reduceVec r).ofLp ⬝ᵥ (reducedMatrix L *ᵥ (reduceVec r).ofLp) = r.ofLp ⬝ᵥ (L *ᵥ r.ofLp) := by
  conv_rhs => rw [← liftVec_reduceVec hr]
  exact (quadForm_liftVec L (reduceVec r)).symm

/-- `⟪x, Matrix.toEuclideanLin L x⟫_ℝ` equals the quadratic form `x.ofLp ⬝ᵥ (L *ᵥ x.ofLp)`. -/
theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin L x⟫_ℝ = x.ofLp ⬝ᵥ (L *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial, dotProduct_comm]

private theorem isStrictLocalMinOn_iff_ball {α : Type*} [PseudoMetricSpace α]
    (f : α → ℝ) (s : Set α) (a : α) :
    Optimization.IsStrictLocalMinOn f s a ↔
      a ∈ s ∧ ∃ δ > 0, ∀ x ∈ s, x ≠ a → dist x a < δ → f a < f x := by
  rw [Optimization.isStrictLocalMinOn_iff, Metric.eventually_nhds_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hxs hne hdist ↦ h hdist hxs hne⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hdist hxs hne ↦ h x hxs hne hdist⟩⟩

private theorem isLocalMinOn_iff_ball {α β : Type*} [PseudoMetricSpace α] [Preorder β]
    (f : α → β) (s : Set α) (a : α) :
    IsLocalMinOn f s a ↔ ∃ δ > 0, ∀ x ∈ s, dist x a < δ → f a ≤ f x := by
  rw [IsLocalMinOn, IsMinFilter, (Metric.nhdsWithin_basis_ball).eventually_iff]
  simp only [Set.mem_inter_iff, Metric.mem_ball, and_imp]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hxs hdist ↦ h hdist hxs⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hdist hxs ↦ h x hxs hdist⟩⟩

/-- Global minimum equivalence between Problem (5) and Reduced Problem (6) via `reduceVec`. -/
theorem isMinOn_reduceVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    IsMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp)) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      IsMinOn (fun y ↦ y.ofLp ⬝ᵥ (reducedMatrix L *ᵥ y.ofLp)) {y | ‖y‖ ^ 2 = 1} (reduceVec r) := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_ofPred_eq]
  constructor
  · intro hmin y hy
    rw [quadForm_reduceVec L hr, ← quadForm_liftVec L y]
    exact hmin (liftVec y) ⟨(norm_sq_liftVec y).trans hy, sum_liftVec y⟩
  · intro hmin x hx
    rw [← quadForm_reduceVec L hr, ← quadForm_reduceVec L hx.2]
    exact hmin (reduceVec x) ((norm_sq_reduceVec hx.2).trans hx.1)

/-- Global minimum equivalence between Reduced Problem (6) and Problem (5) via `liftVec`. -/
theorem isMinOn_liftVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun z ↦ z.ofLp ⬝ᵥ (reducedMatrix L *ᵥ z.ofLp)) {z | ‖z‖ ^ 2 = 1} y ↔
      IsMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp)) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} (liftVec y) := by
  have h := isMinOn_reduceVec_iff L (sum_liftVec y)
  rwa [reduceVec_liftVec y, iff_comm] at h

/-- Local minimum equivalence between Problem (5) and Reduced Problem (6) via `reduceVec`. -/
theorem isLocalMinOn_reduceVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    IsLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp)) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      IsLocalMinOn (fun y ↦ y.ofLp ⬝ᵥ (reducedMatrix L *ᵥ y.ofLp)) {y | ‖y‖ ^ 2 = 1}
        (reduceVec r) := by
  simp only [isLocalMinOn_iff_ball, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨δ, hδ, hloc⟩
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rw [quadForm_reduceVec L hr, ← quadForm_liftVec L y]
    have hdist' : dist (liftVec y) r < δ := by
      rw [← liftVec_reduceVec hr, (isometry_liftVec m).dist_eq]
      exact hdist
    exact hloc (liftVec y) ⟨(norm_sq_liftVec y).trans hy, sum_liftVec y⟩ hdist'
  · rintro ⟨δ, hδ, hloc⟩
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rw [← quadForm_reduceVec L hr, ← quadForm_reduceVec L hx.2]
    exact hloc (reduceVec x) ((norm_sq_reduceVec hx.2).trans hx.1)
      ((dist_reduceVec_le x r).trans_lt hdist)

/-- Local minimum equivalence between Reduced Problem (6) and Problem (5) via `liftVec`. -/
theorem isLocalMinOn_liftVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    IsLocalMinOn (fun z ↦ z.ofLp ⬝ᵥ (reducedMatrix L *ᵥ z.ofLp)) {z | ‖z‖ ^ 2 = 1} y ↔
      IsLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp)) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0}
        (liftVec y) := by
  have h := isLocalMinOn_reduceVec_iff L (sum_liftVec y)
  rwa [reduceVec_liftVec y, iff_comm] at h

/-- Strict local minimum equivalence between Problem (5) and Reduced Problem (6) via `reduceVec`. -/
theorem isStrictLocalMinOn_reduceVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    Optimization.IsStrictLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp))
        {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      Optimization.IsStrictLocalMinOn (fun y ↦ y.ofLp ⬝ᵥ (reducedMatrix L *ᵥ y.ofLp))
        {y | ‖y‖ ^ 2 = 1} (reduceVec r) := by
  simp only [isStrictLocalMinOn_iff_ball, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hr_norm, _⟩, δ, hδ, hloc⟩
    refine ⟨(norm_sq_reduceVec hr).trans hr_norm, δ, hδ, fun y hy hne hdist ↦ ?_⟩
    rw [quadForm_reduceVec L hr, ← quadForm_liftVec L y]
    have hne' : liftVec y ≠ r := fun h ↦
      hne ((congrArg reduceVec h).symm.trans (reduceVec_liftVec y)).symm
    have hdist' : dist (liftVec y) r < δ := by
      rw [← liftVec_reduceVec hr, (isometry_liftVec m).dist_eq]
      exact hdist
    exact hloc (liftVec y) ⟨(norm_sq_liftVec y).trans hy, sum_liftVec y⟩ hne' hdist'
  · rintro ⟨hy_norm, δ, hδ, hloc⟩
    refine ⟨⟨(norm_sq_reduceVec hr).symm.trans hy_norm, hr⟩, δ, hδ, fun x hx hne hdist ↦ ?_⟩
    rw [← quadForm_reduceVec L hr, ← quadForm_reduceVec L hx.2]
    have hne' : reduceVec x ≠ reduceVec r := fun h ↦
      hne ((liftVec_reduceVec hx.2).symm.trans ((congrArg liftVec h).trans (liftVec_reduceVec hr)))
    exact hloc (reduceVec x) ((norm_sq_reduceVec hx.2).trans hx.1) hne'
      ((dist_reduceVec_le x r).trans_lt hdist)

/-- Strict local minimum equivalence between Reduced Problem (6) and Problem (5) via `liftVec`. -/
theorem isStrictLocalMinOn_liftVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Optimization.IsStrictLocalMinOn (fun z ↦ z.ofLp ⬝ᵥ (reducedMatrix L *ᵥ z.ofLp))
        {z | ‖z‖ ^ 2 = 1} y ↔
      Optimization.IsStrictLocalMinOn (fun x ↦ x.ofLp ⬝ᵥ (L *ᵥ x.ofLp))
        {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} (liftVec y) := by
  have h := isStrictLocalMinOn_reduceVec_iff L (sum_liftVec y)
  rwa [reduceVec_liftVec y, iff_comm] at h

/-- When `L` is symmetric and `L *ᵥ 1 = 0`, `reduceVec` establishes an equivalence between
eigenvectors of `L` in the zero-sum hyperplane and eigenvectors of `reducedMatrix L`. -/
theorem eigenvector_reduceVec_iff {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) (μ : ℝ) :
    reducedMatrix L *ᵥ (reduceVec r).ofLp = μ • (reduceVec r).ofLp ↔ L *ᵥ r.ofLp = μ • r.ofLp := by
  let Q := upperHessenbergOrtho (m + 1)
  have hcons : Fin.cons (0 : ℝ) (reduceVec r).ofLp = Q *ᵥ r.ofLp := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, Matrix.mulVec, dotProduct]
      have hconst : ∀ k : Fin (m + 1), Q 0 k * r.ofLp k =
          Real.sqrt (1 / ((m + 1 : ℕ) : ℝ)) * r k := fun k ↦ by
        dsimp only [Q]
        rw [upperHessenbergOrtho_row_zero (m + 1) rfl k]
      simp_rw [hconst, ← Finset.mul_sum, hr, mul_zero]
    · intro j; rfl
  have hblock :
      (Q * L * Qᵀ) *ᵥ (Q *ᵥ r.ofLp) =
        Fin.cons (0 : ℝ) (reducedMatrix L *ᵥ (reduceVec r).ofLp) := by
    rw [← hcons]
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cons_zero, Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [conj_upperHessenbergOrtho_row_zero hL hL1 k, zero_mul]
    · intro j
      simp [Fin.cons_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, reducedMatrix_apply, Q]
  have hconj : (Q * L * Qᵀ) *ᵥ (Q *ᵥ r.ofLp) = Q *ᵥ (L *ᵥ r.ofLp) := by
    calc (Q * L * Qᵀ) *ᵥ (Q *ᵥ r.ofLp) = (Q * L * (Qᵀ * Q)) *ᵥ r.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Q *ᵥ (L *ᵥ r.ofLp) := by
          rw [transpose_mul_upperHessenbergOrtho (m + 1), Matrix.mul_one, Matrix.mulVec_mulVec]
  constructor
  · intro heig
    have hQ : Q *ᵥ (L *ᵥ r.ofLp) = Q *ᵥ (μ • r.ofLp) := by
      rw [← hconj, hblock, heig, Matrix.mulVec_smul, ← hcons]
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    have hinv := congrArg (Qᵀ *ᵥ ·) hQ
    dsimp only [Q] at hinv
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      transpose_mul_upperHessenbergOrtho (m + 1)] using hinv
  · intro heig
    have hQ : (Q * L * Qᵀ) *ᵥ (Q *ᵥ r.ofLp) = Q *ᵥ (μ • r.ofLp) := by
      rw [hconj, heig]
    rw [hblock, Matrix.mulVec_smul, ← hcons] at hQ
    ext j
    have hj := congrFun hQ j.succ
    simpa using hj

/-- When `L` is symmetric and `L *ᵥ 1 = 0`, `liftVec` establishes an equivalence between
eigenvectors of `reducedMatrix L` and eigenvectors of `L` in the zero-sum hyperplane. -/
theorem eigenvector_liftVec_iff {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    (y : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    L *ᵥ (liftVec y).ofLp = μ • (liftVec y).ofLp ↔ reducedMatrix L *ᵥ y.ofLp = μ • y.ofLp := by
  have h := eigenvector_reduceVec_iff hL hL1 (sum_liftVec y) μ
  rwa [reduceVec_liftVec y, iff_comm] at h

/-- Any eigenvector of a symmetric matrix `L` with `L *ᵥ 1 = 0` corresponding to a nonzero
eigenvalue `μ ≠ 0` automatically lies in the zero-sum hyperplane `∑ i, r i = 0`. -/
theorem sum_eq_zero_of_mulVec_eq_smul_of_ne_zero {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {r : EuclideanSpace ℝ (Fin (m + 1))} {μ : ℝ} (hμ : μ ≠ 0) (heig : L *ᵥ r.ofLp = μ • r.ofLp) :
    ∑ i, r i = 0 := by
  have hdot : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (L *ᵥ r.ofLp) = μ * ∑ i, r i := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    simp [dotProduct]
  have hzero : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (L *ᵥ r.ofLp) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL.eq, hL1, zero_dotProduct]
  exact (mul_eq_zero.mp (hdot.symm.trans hzero)).resolve_left hμ

/-- Global minimum equivalence expressed with `Matrix.toEuclideanLin`. -/
theorem isMinOn_toEuclideanLin_reduceVec_iff {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) :
    IsMinOn (fun x ↦ ⟪x, Matrix.toEuclideanLin L x⟫_ℝ) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      IsMinOn (fun y ↦ ⟪y, Matrix.toEuclideanLin (reducedMatrix L) y⟫_ℝ) {y | ‖y‖ ^ 2 = 1}
        (reduceVec r) := by
  simp_rw [inner_toEuclideanLin_eq_dotProduct]
  exact isMinOn_reduceVec_iff L hr

/-- Local minimum equivalence expressed with `Matrix.toEuclideanLin`. -/
theorem isLocalMinOn_toEuclideanLin_reduceVec_iff {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {r : EuclideanSpace ℝ (Fin (m + 1))}
    (hr : ∑ i, r i = 0) :
    IsLocalMinOn (fun x ↦ ⟪x, Matrix.toEuclideanLin L x⟫_ℝ) {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      IsLocalMinOn (fun y ↦ ⟪y, Matrix.toEuclideanLin (reducedMatrix L) y⟫_ℝ) {y | ‖y‖ ^ 2 = 1}
        (reduceVec r) := by
  simp_rw [inner_toEuclideanLin_eq_dotProduct]
  exact isLocalMinOn_reduceVec_iff L hr

/-- Strict local minimum equivalence expressed with `Matrix.toEuclideanLin`. -/
theorem isStrictLocalMinOn_toEuclideanLin_reduceVec_iff {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {r : EuclideanSpace ℝ (Fin (m + 1))}
    (hr : ∑ i, r i = 0) :
    Optimization.IsStrictLocalMinOn (fun x ↦ ⟪x, Matrix.toEuclideanLin L x⟫_ℝ)
        {x | ‖x‖ ^ 2 = 1 ∧ ∑ i, x i = 0} r ↔
      Optimization.IsStrictLocalMinOn (fun y ↦ ⟪y, Matrix.toEuclideanLin (reducedMatrix L) y⟫_ℝ)
        {y | ‖y‖ ^ 2 = 1} (reduceVec r) := by
  simp_rw [inner_toEuclideanLin_eq_dotProduct]
  exact isStrictLocalMinOn_reduceVec_iff L hr

/-- Eigenvector equivalence expressed with `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_eigenvector_reduceVec_iff {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hL : L.IsSymm) (hL1 : L *ᵥ (fun _ ↦ 1) = 0)
    {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : ∑ i, r i = 0) (μ : ℝ) :
    Matrix.toEuclideanLin (reducedMatrix L) (reduceVec r) = μ • reduceVec r ↔
      Matrix.toEuclideanLin L r = μ • r := by
  simp only [WithLp.ext_iff, Matrix.toLpLin_apply, WithLp.ofLp_smul]
  exact eigenvector_reduceVec_iff hL hL1 hr μ

end OptimizationEquivalence

end Papers.arxiv_2202_00211
