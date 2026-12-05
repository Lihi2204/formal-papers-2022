module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, and Bruno Clerckx,
"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent Surfaces",
arXiv:2211.06117 (v1), https://arxiv.org/abs/2211.06117. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Quadratic Form Reduction and Eigenvalue Structure for BD-RIS Optimization

This module formalizes the quadratic form reformulation, rank and eigenvalue bounds, and Weyl
sign structure used in the global optimization of fully connected and group connected
beyond-diagonal reconfigurable intelligent surfaces (BD-RIS), from Matteo Nerini, Shanpu Shen,
and Bruno Clerckx, *"Closed-Form Global Optimization of Beyond Diagonal Reconfigurable Intelligent
Surfaces"* (`arXiv:2211.06117v1`), Subsection III-A and Appendices A–B.

Given complex channel vectors `hRI, hIT : n → ℂ`, the condition that an orthogonal column vector
`v : n → ℝ` equalizes the magnitudes `‖hRI ⬝ᵥ v‖ = ‖v ⬝ᵥ hIT‖` is equivalent to vanishing of the
real symmetric quadratic form `v ⬝ᵥ (risDiffMatrix hRI hIT *ᵥ v) = 0`, where
`risDiffMatrix hRI hIT = risSymmRI hRI - risSymmIT hIT` is the difference of the real parts of the
channel outer-product matrices `risCorrRI hRI` and `risCorrIT hIT`.

## Main declarations

* `Papers.arxiv_2211_06117.risCorrRI`, `Papers.arxiv_2211_06117.risCorrIT`: Complex rank-1
  channel outer-product matrices `R_{RI} = h_{RI}^H h_{RI}` and `R_{IT} = h_{IT} h_{IT}^H`.
* `Papers.arxiv_2211_06117.risSymmRI`, `Papers.arxiv_2211_06117.risSymmIT`,
  `Papers.arxiv_2211_06117.risDiffMatrix`: Symmetrized real channel matrices `A_{RI}`, `A_{IT}`
  and their difference `A = A_{RI} - A_{IT}`.
* `Papers.arxiv_2211_06117.norm_dotProduct_eq_iff_dotProduct_mulVec_risDiffMatrix_eq_zero`:
  Equivalence between channel projection magnitude equality and vanishing of the quadratic form of
  `risDiffMatrix`.
* `Papers.arxiv_2211_06117.dotProduct_mulVec_eigenvectorUnitary_mulVec`: Spectral diagonalization
  of a real Hermitian quadratic form.
* `Papers.arxiv_2211_06117.posSemidef_risSymmRI`,
  `Papers.arxiv_2211_06117.posSemidef_risSymmIT`,
  `Papers.arxiv_2211_06117.rank_risSymmRI_le_two`,
  `Papers.arxiv_2211_06117.rank_risSymmIT_le_two`,
  `Papers.arxiv_2211_06117.rank_risDiffMatrix_le_four`,
  `Papers.arxiv_2211_06117.trace_risDiffMatrix_eq_zero`: Positive semidefiniteness, rank
  bounds, and trace-zero property of the symmetrized and difference matrices.
* `Papers.arxiv_2211_06117.risEigenvalues`,
  `Papers.arxiv_2211_06117.risEigenvalues_nonpos_of_two_le`,
  `Papers.arxiv_2211_06117.risEigenvalues_nonneg_of_add_two_lt`,
  `Papers.arxiv_2211_06117.risEigenvalues_eq_zero_of_middle`: Sorted eigenvalues of
  `risDiffMatrix` and their Weyl sign and vanishing bounds.
* `Papers.arxiv_2211_06117.rank_risDiffMatrix_eq_four_of_linearIndependent`,
  `Papers.arxiv_2211_06117.risEigenvalues_two_pos_two_neg_of_linearIndependent`,
  `Papers.arxiv_2211_06117.det_risDiffMatrix_pos_of_linearIndependent`: Full rank `4`, positive
  determinant for `N = 4`, and two positive / two negative eigenvalues when the four real and
  imaginary channel component vectors are `ℝ`-linearly independent.

## Source correspondence

* `\label{eq:opt-single}`, `\label{eq:quad-forms}`, `\label{eq:quad-form}`:
  `risCorrRI`, `risCorrIT`, `risSymmRI`, `risSymmIT`, `risDiffMatrix`,
  `dotProduct_mulVec_risSymmRI`, `dotProduct_mulVec_risSymmIT`, `dotProduct_mulVec_risDiffMatrix`,
  `norm_dotProduct_eq_iff_dotProduct_mulVec_risDiffMatrix_eq_zero`.
* `\label{eq:diag-quad-form1}`: `eigenvalues_fin_eq_eigenvalues₀`,
  `dotProduct_mulVec_eigenvectorUnitary_mulVec`.
* `\label{pro:NI23}`, `\label{eq:lin-comb}`: `rank_risSymmRI_le_two`, `rank_risSymmIT_le_two`,
  `rank_risDiffMatrix_le_four`, `rank_risDiffMatrix_le_min`, `trace_risDiffMatrix_eq_zero`,
  `rank_risDiffMatrix_eq_of_det_ne_zero`, `rank_risDiffMatrix_eq_two_iff_ne_zero`.
* `\label{pro:NI4}`, `\label{eq:weyl}`, `\label{eq:weyl-dual}`: `risEigenvalues_weyl_upper`,
  `risEigenvalues_weyl_lower`, `risEigenvalues_nonpos_of_two_le`,
  `risEigenvalues_nonneg_of_add_two_lt`, `risEigenvalues_eq_zero_of_middle`,
  `rank_risDiffMatrix_eq_four_of_linearIndependent`,
  `risEigenvalues_two_pos_two_neg_of_linearIndependent`,
  `det_risDiffMatrix_pos_of_linearIndependent`.

## Formalization notes

See `Papers/arxiv_2211_06117/Errata.lean` for counterexamples to the `ℂ`-linear-independence
hypotheses of `\label{pro:NI23}` and `\label{pro:NI4}` and the factorization sign in
`\label{eq:lin-comb}`.
-/

public section

namespace Papers.arxiv_2211_06117

open Matrix
open scoped ComplexOrder

section Defs

variable {n : Type*}

/-- The complex channel correlation matrix `R_{RI} = h_{RI}^H h_{RI}` with `(i, j)`-entry
`conj(hRI i) * hRI j`. -/
def risCorrRI (hRI : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ star (hRI i) * hRI j

theorem risCorrRI_def (hRI : n → ℂ) :
    risCorrRI hRI = Matrix.of fun i j ↦ star (hRI i) * hRI j := by rfl

@[simp]
theorem risCorrRI_apply (hRI : n → ℂ) (i j : n) :
    risCorrRI hRI i j = star (hRI i) * hRI j := by rfl

/-- The complex channel correlation matrix `R_{IT} = h_{IT} h_{IT}^H` with `(i, j)`-entry
`hIT i * conj(hIT j)`. -/
def risCorrIT (hIT : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ hIT i * star (hIT j)

theorem risCorrIT_def (hIT : n → ℂ) :
    risCorrIT hIT = Matrix.of fun i j ↦ hIT i * star (hIT j) := by rfl

@[simp]
theorem risCorrIT_apply (hIT : n → ℂ) (i j : n) :
    risCorrIT hIT i j = hIT i * star (hIT j) := by rfl

/-- The symmetrized real channel matrix `A_{RI} = Re(R_{RI}) = (R_{RI} + R_{RI}^T) / 2`. -/
def risSymmRI (hRI : n → ℂ) : Matrix n n ℝ :=
  (risCorrRI hRI).map Complex.re

theorem risSymmRI_def (hRI : n → ℂ) :
    risSymmRI hRI = (risCorrRI hRI).map Complex.re := by rfl

@[simp]
theorem risSymmRI_apply (hRI : n → ℂ) (i j : n) :
    risSymmRI hRI i j = (hRI i).re * (hRI j).re + (hRI i).im * (hRI j).im := by
  simp only [risSymmRI, map_apply, risCorrRI_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]

/-- The symmetrized real channel matrix `A_{IT} = Re(R_{IT}) = (R_{IT} + R_{IT}^T) / 2`. -/
def risSymmIT (hIT : n → ℂ) : Matrix n n ℝ :=
  (risCorrIT hIT).map Complex.re

theorem risSymmIT_def (hIT : n → ℂ) :
    risSymmIT hIT = (risCorrIT hIT).map Complex.re := by rfl

@[simp]
theorem risSymmIT_apply (hIT : n → ℂ) (i j : n) :
    risSymmIT hIT i j = (hIT i).re * (hIT j).re + (hIT i).im * (hIT j).im := by
  simp only [risSymmIT, map_apply, risCorrIT_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

/-- The real symmetric channel difference matrix `A = A_{RI} - A_{IT}`. -/
def risDiffMatrix (hRI hIT : n → ℂ) : Matrix n n ℝ :=
  risSymmRI hRI - risSymmIT hIT

theorem risDiffMatrix_def (hRI hIT : n → ℂ) :
    risDiffMatrix hRI hIT = risSymmRI hRI - risSymmIT hIT := by rfl

@[simp]
theorem risDiffMatrix_apply (hRI hIT : n → ℂ) (i j : n) :
    risDiffMatrix hRI hIT i j = risSymmRI hRI i j - risSymmIT hIT i j := by rfl

/-- The complexification of `risSymmRI hRI` equals the symmetric part
`(R_{RI} + R_{RI}^T) / 2` of `risCorrRI hRI`. -/
theorem map_ofReal_risSymmRI (hRI : n → ℂ) :
    (risSymmRI hRI).map Complex.ofReal = (2⁻¹ : ℂ) • (risCorrRI hRI + (risCorrRI hRI)ᵀ) := by
  ext i j
  apply Complex.ext <;>
    simp [risSymmRI_apply, risCorrRI_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The complexification of `risSymmIT hIT` equals the symmetric part
`(R_{IT} + R_{IT}^T) / 2` of `risCorrIT hIT`. -/
theorem map_ofReal_risSymmIT (hIT : n → ℂ) :
    (risSymmIT hIT).map Complex.ofReal = (2⁻¹ : ℂ) • (risCorrIT hIT + (risCorrIT hIT)ᵀ) := by
  ext i j
  apply Complex.ext <;>
    simp [risSymmIT_apply, risCorrIT_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The matrix `risSymmRI hRI` is symmetric. -/
theorem isSymm_risSymmRI (hRI : n → ℂ) : (risSymmRI hRI).IsSymm := by
  ext i j
  simp only [transpose_apply, risSymmRI_apply, mul_comm]

/-- The matrix `risSymmIT hIT` is symmetric. -/
theorem isSymm_risSymmIT (hIT : n → ℂ) : (risSymmIT hIT).IsSymm := by
  ext i j
  simp only [transpose_apply, risSymmIT_apply, mul_comm]

/-- The matrix `risDiffMatrix hRI hIT` is symmetric. -/
theorem isSymm_risDiffMatrix (hRI hIT : n → ℂ) : (risDiffMatrix hRI hIT).IsSymm :=
  (isSymm_risSymmRI hRI).sub (isSymm_risSymmIT hIT)

/-- The matrix `risSymmRI hRI` is Hermitian over `ℝ`. -/
theorem isHermitian_risSymmRI (hRI : n → ℂ) : (risSymmRI hRI).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_risSymmRI hRI)

/-- The matrix `risSymmIT hIT` is Hermitian over `ℝ`. -/
theorem isHermitian_risSymmIT (hIT : n → ℂ) : (risSymmIT hIT).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_risSymmIT hIT)

/-- The matrix `risDiffMatrix hRI hIT` is Hermitian over `ℝ`. -/
theorem isHermitian_risDiffMatrix (hRI hIT : n → ℂ) : (risDiffMatrix hRI hIT).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_risDiffMatrix hRI hIT)

/-- Explicit rank-2 outer-product decomposition of `risSymmRI hRI` into the real and imaginary
component outer products of `hRI`. -/
theorem risSymmRI_eq_vecMulVec_add_vecMulVec (hRI : n → ℂ) :
    risSymmRI hRI =
      vecMulVec (fun i ↦ (hRI i).re) (fun i ↦ (hRI i).re) +
        vecMulVec (fun i ↦ (hRI i).im) (fun i ↦ (hRI i).im) := by
  ext i j
  simp only [risSymmRI_apply, Matrix.add_apply, vecMulVec_apply]

/-- Explicit rank-2 outer-product decomposition of `risSymmIT hIT` into the real and imaginary
component outer products of `hIT`. -/
theorem risSymmIT_eq_vecMulVec_add_vecMulVec (hIT : n → ℂ) :
    risSymmIT hIT =
      vecMulVec (fun i ↦ (hIT i).re) (fun i ↦ (hIT i).re) +
        vecMulVec (fun i ↦ (hIT i).im) (fun i ↦ (hIT i).im) := by
  ext i j
  simp only [risSymmIT_apply, Matrix.add_apply, vecMulVec_apply]

end Defs

section QuadraticForms

variable {n : Type*} [Fintype n]

private lemma dotProduct_mulVec_vecMulVec_self (u v : n → ℝ) :
    v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The real quadratic form associated with `risSymmRI hRI` evaluates to the squared modulus
`‖hRI ⬝ᵥ v‖ ^ 2` for any real vector `v`. -/
theorem dotProduct_mulVec_risSymmRI (hRI : n → ℂ) (v : n → ℝ) :
    v ⬝ᵥ (risSymmRI hRI *ᵥ v) = ‖hRI ⬝ᵥ (fun i ↦ (v i : ℂ))‖ ^ 2 := by
  rw [risSymmRI_eq_vecMulVec_add_vecMulVec, add_mulVec, dotProduct_add,
    dotProduct_mulVec_vecMulVec_self, dotProduct_mulVec_vecMulVec_self,
    Complex.sq_norm, Complex.normSq_apply]
  have hre : (hRI ⬝ᵥ fun i ↦ (v i : ℂ)).re = (fun i ↦ (hRI i).re) ⬝ᵥ v := by
    simp [dotProduct, Complex.re_sum]
  have him : (hRI ⬝ᵥ fun i ↦ (v i : ℂ)).im = (fun i ↦ (hRI i).im) ⬝ᵥ v := by
    simp [dotProduct, Complex.im_sum]
  rw [hre, him, sq, sq]

/-- The real quadratic form associated with `risSymmIT hIT` evaluates to the squared modulus
`‖v ⬝ᵥ hIT‖ ^ 2` for any real vector `v`. -/
theorem dotProduct_mulVec_risSymmIT (hIT : n → ℂ) (v : n → ℝ) :
    v ⬝ᵥ (risSymmIT hIT *ᵥ v) = ‖(fun i ↦ (v i : ℂ)) ⬝ᵥ hIT‖ ^ 2 := by
  rw [risSymmIT_eq_vecMulVec_add_vecMulVec, add_mulVec, dotProduct_add,
    dotProduct_mulVec_vecMulVec_self, dotProduct_mulVec_vecMulVec_self,
    Complex.sq_norm, Complex.normSq_apply]
  have hre : ((fun i ↦ (v i : ℂ)) ⬝ᵥ hIT).re = (fun i ↦ (hIT i).re) ⬝ᵥ v := by
    simp [dotProduct, Complex.re_sum, mul_comm]
  have him : ((fun i ↦ (v i : ℂ)) ⬝ᵥ hIT).im = (fun i ↦ (hIT i).im) ⬝ᵥ v := by
    simp [dotProduct, Complex.im_sum, mul_comm]
  rw [hre, him, sq, sq]

/-- The quadratic form of `risDiffMatrix hRI hIT` on a real vector `v` equals the difference of
the squared moduli `‖hRI ⬝ᵥ v‖ ^ 2 - ‖v ⬝ᵥ hIT‖ ^ 2`. -/
theorem dotProduct_mulVec_risDiffMatrix (hRI hIT : n → ℂ) (v : n → ℝ) :
    v ⬝ᵥ (risDiffMatrix hRI hIT *ᵥ v) =
      ‖hRI ⬝ᵥ (fun i ↦ (v i : ℂ))‖ ^ 2 - ‖(fun i ↦ (v i : ℂ)) ⬝ᵥ hIT‖ ^ 2 := by
  rw [risDiffMatrix_def, sub_mulVec, dotProduct_sub, dotProduct_mulVec_risSymmRI,
    dotProduct_mulVec_risSymmIT]

/-- A real vector `v` equalizes the projection magnitudes `‖hRI ⬝ᵥ v‖` and `‖v ⬝ᵥ hIT‖` if and
only if it annihilates the quadratic form of `risDiffMatrix hRI hIT`. -/
theorem norm_dotProduct_eq_iff_dotProduct_mulVec_risDiffMatrix_eq_zero
    (hRI hIT : n → ℂ) (v : n → ℝ) :
    ‖hRI ⬝ᵥ (fun i ↦ (v i : ℂ))‖ = ‖(fun i ↦ (v i : ℂ)) ⬝ᵥ hIT‖ ↔
      v ⬝ᵥ (risDiffMatrix hRI hIT *ᵥ v) = 0 := by
  rw [dotProduct_mulVec_risDiffMatrix, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hneg ↦ ?_⟩
  have h1 : 0 ≤ ‖hRI ⬝ᵥ (fun i ↦ (v i : ℂ))‖ := norm_nonneg _
  have h2 : 0 ≤ ‖(fun i ↦ (v i : ℂ)) ⬝ᵥ hIT‖ := norm_nonneg _
  linarith

/-- For a Hermitian matrix `A` on `Fin N`, its matrix-indexed `eigenvalues` are obtained from the
decreasing enumeration `eigenvalues₀` via the canonical cardinality equivalence. -/
theorem eigenvalues_fin_eq_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) :
    hA.eigenvalues i =
      hA.eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i) := by
  rfl

/-- Spectral diagonalization of a real Hermitian quadratic form: changing coordinates by
`hA.eigenvectorUnitary` transforms `(U *ᵥ t) ⬝ᵥ (A *ᵥ (U *ᵥ t))` into the weighted sum of squares
`∑ i, hA.eigenvalues i * (t i) ^ 2`. -/
theorem dotProduct_mulVec_eigenvectorUnitary_mulVec {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (t : Fin N → ℝ) :
    ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ t) ⬝ᵥ
        (A *ᵥ ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ t)) =
      ∑ i : Fin N, hA.eigenvalues i * (t i) ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  have hdiag : star U * A * U = diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_star_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  calc (U *ᵥ t) ⬝ᵥ (A *ᵥ (U *ᵥ t))
      = (t ᵥ* Uᵀ) ⬝ᵥ (A *ᵥ (U *ᵥ t)) := by rw [vecMul_transpose]
    _ = t ⬝ᵥ ((star U * A * U) *ᵥ t) := by
        have hstar : star U = Uᵀ := rfl
        rw [hstar, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = t ⬝ᵥ (diagonal hA.eigenvalues *ᵥ t) := by rw [hdiag]
    _ = ∑ i : Fin N, hA.eigenvalues i * (t i) ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, sq]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

end QuadraticForms

section PosSemidefRankTrace

variable {n : Type*}

/-- The symmetrized matrix `risSymmRI hRI` is positive semidefinite. -/
theorem posSemidef_risSymmRI [Finite n] (hRI : n → ℂ) : (risSymmRI hRI).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_risSymmRI hRI) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (risSymmRI hRI *ᵥ x)
  rw [dotProduct_mulVec_risSymmRI]
  exact sq_nonneg _

/-- The symmetrized matrix `risSymmIT hIT` is positive semidefinite. -/
theorem posSemidef_risSymmIT [Finite n] (hIT : n → ℂ) : (risSymmIT hIT).PosSemidef := by
  have := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_risSymmIT hIT) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (risSymmIT hIT *ᵥ x)
  rw [dotProduct_mulVec_risSymmIT]
  exact sq_nonneg _

variable [Fintype n]

/-- The matrix `risSymmRI hRI` has rank at most `2`. -/
theorem rank_risSymmRI_le_two (hRI : n → ℂ) : (risSymmRI hRI).rank ≤ 2 := by
  rw [rank_le_iff_exists_eq_mul]
  let L : Matrix n (Fin 2) ℝ := Matrix.of fun i k ↦ ![(hRI i).re, (hRI i).im] k
  refine ⟨L, Lᵀ, ?_⟩
  ext i j
  simp [L, Matrix.mul_apply, Fin.sum_univ_two, risSymmRI_apply, Function.swap]

/-- The matrix `risSymmIT hIT` has rank at most `2`. -/
theorem rank_risSymmIT_le_two (hIT : n → ℂ) : (risSymmIT hIT).rank ≤ 2 := by
  rw [rank_le_iff_exists_eq_mul]
  let L : Matrix n (Fin 2) ℝ := Matrix.of fun i k ↦ ![(hIT i).re, (hIT i).im] k
  refine ⟨L, Lᵀ, ?_⟩
  ext i j
  simp [L, Matrix.mul_apply, Fin.sum_univ_two, risSymmIT_apply, Function.swap]

/-- The channel difference matrix `risDiffMatrix hRI hIT` has rank at most `4`. -/
theorem rank_risDiffMatrix_le_four (hRI hIT : n → ℂ) : (risDiffMatrix hRI hIT).rank ≤ 4 := by
  rw [risDiffMatrix_def, sub_eq_add_neg]
  calc (risSymmRI hRI + -risSymmIT hIT).rank
      ≤ (risSymmRI hRI).rank + (-risSymmIT hIT).rank := rank_add_le _ _
    _ = (risSymmRI hRI).rank + (risSymmIT hIT).rank := by rw [rank_neg]
    _ ≤ 2 + 2 := Nat.add_le_add (rank_risSymmRI_le_two hRI) (rank_risSymmIT_le_two hIT)

/-- The channel difference matrix `risDiffMatrix hRI hIT` has rank at most
`min 4 (Fintype.card n)`. -/
theorem rank_risDiffMatrix_le_min (hRI hIT : n → ℂ) :
    (risDiffMatrix hRI hIT).rank ≤ min 4 (Fintype.card n) :=
  le_min (rank_risDiffMatrix_le_four hRI hIT) (rank_le_card_width _)

/-- The trace of `risSymmRI hRI` equals the squared Euclidean norm `‖WithLp.toLp 2 hRI‖ ^ 2`. -/
theorem trace_risSymmRI (hRI : n → ℂ) :
    (risSymmRI hRI).trace = ‖WithLp.toLp 2 hRI‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [trace, diag_apply, risSymmRI_apply, Complex.sq_norm, Complex.normSq_apply]

/-- The trace of `risSymmIT hIT` equals the squared Euclidean norm `‖WithLp.toLp 2 hIT‖ ^ 2`. -/
theorem trace_risSymmIT (hIT : n → ℂ) :
    (risSymmIT hIT).trace = ‖WithLp.toLp 2 hIT‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [trace, diag_apply, risSymmIT_apply, Complex.sq_norm, Complex.normSq_apply]

/-- The trace of `risDiffMatrix hRI hIT` equals the difference of the squared Euclidean norms
`‖WithLp.toLp 2 hRI‖ ^ 2 - ‖WithLp.toLp 2 hIT‖ ^ 2`. -/
theorem trace_risDiffMatrix (hRI hIT : n → ℂ) :
    (risDiffMatrix hRI hIT).trace = ‖WithLp.toLp 2 hRI‖ ^ 2 - ‖WithLp.toLp 2 hIT‖ ^ 2 := by
  rw [risDiffMatrix_def, trace_sub, trace_risSymmRI, trace_risSymmIT]

/-- When `hRI` and `hIT` have equal Euclidean norm, `risDiffMatrix hRI hIT` has trace zero. -/
theorem trace_risDiffMatrix_eq_zero {hRI hIT : n → ℂ}
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    (risDiffMatrix hRI hIT).trace = 0 := by
  rw [trace_risDiffMatrix, h, sub_self]

/-- Any nonsingular `risDiffMatrix hRI hIT` on `Fin N` has full rank `N`. -/
theorem rank_risDiffMatrix_eq_of_det_ne_zero {N : ℕ} {hRI hIT : Fin N → ℂ}
    (hdet : (risDiffMatrix hRI hIT).det ≠ 0) :
    (risDiffMatrix hRI hIT).rank = N := by
  simpa using rank_of_det_ne_zero hdet

/-- When the four real and imaginary channel component vectors
`(hRI ·).re`, `(hRI ·).im`, `(hIT ·).re`, `(hIT ·).im` are `ℝ`-linearly independent,
`risDiffMatrix hRI hIT` has full rank `4`. -/
theorem rank_risDiffMatrix_eq_four_of_linearIndependent {hRI hIT : n → ℂ}
    (hli : LinearIndependent ℝ
      ![fun i ↦ (hRI i).re, fun i ↦ (hRI i).im, fun i ↦ (hIT i).re, fun i ↦ (hIT i).im]) :
    (risDiffMatrix hRI hIT).rank = 4 := by
  let R : Matrix (Fin 4) n ℝ :=
    Matrix.of ![(fun i ↦ (hRI i).re), (fun i ↦ (hRI i).im),
      (fun i ↦ (hIT i).re), (fun i ↦ (hIT i).im)]
  let J : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]
  have hR_rank : R.rank = 4 := hli.rank_matrix
  have hRt_rank : Rᵀ.rank = Fintype.card (Fin 4) := by
    rw [rank_transpose, hR_rank, Fintype.card_fin]
  have hdecomp : risDiffMatrix hRI hIT = Rᵀ * (J * R) := by
    ext i j
    simp [R, J, Matrix.mul_apply, Fin.sum_univ_four, risDiffMatrix_apply,
      risSymmRI_apply, risSymmIT_apply]
    ring
  have hJJ : J * J = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [J, Matrix.mul_apply, diagonal_apply]
  have hJR_rank : (J * R).rank = 4 := by
    apply le_antisymm
    · exact (rank_mul_le_right J R).trans (le_of_eq hR_rank)
    · calc 4 = R.rank := hR_rank.symm
        _ = (J * (J * R)).rank := by rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
        _ ≤ (J * R).rank := rank_mul_le_right J (J * R)
  rw [hdecomp, rank_mul_eq_right_of_rank_eq_card Rᵀ (J * R) hRt_rank, hJR_rank]

end PosSemidefRankTrace

section Eigenvalues

variable {N : ℕ}

/-- The decreasingly ordered eigenvalues `δ₁ ≥ δ₂ ≥ … ≥ δ_N` of `risDiffMatrix hRI hIT`,
indexed by `Fin N`. -/
noncomputable def risEigenvalues (hRI hIT : Fin N → ℂ) (i : Fin N) : ℝ :=
  (isHermitian_risDiffMatrix hRI hIT).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i)

theorem risEigenvalues_def (hRI hIT : Fin N → ℂ) (i : Fin N) :
    risEigenvalues hRI hIT i =
      (isHermitian_risDiffMatrix hRI hIT).eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm i) := by
  rfl

/-- Equivalence reindexing `Fin N` so that `(isHermitian_risDiffMatrix hRI hIT).eigenvalues`
aligns with `risEigenvalues hRI hIT`. -/
noncomputable def risEigenvaluesEquiv (N : ℕ) : Fin N ≃ Fin N :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm.trans
    (Fin.castOrderIso (Fintype.card_fin N)).toEquiv

@[simp]
theorem eigenvalues_risDiffMatrix_eq_risEigenvalues (hRI hIT : Fin N → ℂ) (i : Fin N) :
    (isHermitian_risDiffMatrix hRI hIT).eigenvalues i =
      risEigenvalues hRI hIT (risEigenvaluesEquiv N i) := by
  rfl

/-- The eigenvalue sequence `risEigenvalues hRI hIT` is antitone (non-increasing). -/
theorem risEigenvalues_antitone (hRI hIT : Fin N → ℂ) :
    Antitone (risEigenvalues hRI hIT) :=
  fun _ _ hij ↦ (isHermitian_risDiffMatrix hRI hIT).eigenvalues₀_antitone hij

/-- The sum of `risEigenvalues hRI hIT` equals the trace of `risDiffMatrix hRI hIT`. -/
theorem sum_risEigenvalues_eq_trace (hRI hIT : Fin N → ℂ) :
    ∑ i : Fin N, risEigenvalues hRI hIT i = (risDiffMatrix hRI hIT).trace := by
  rw [(isHermitian_risDiffMatrix hRI hIT).trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq, eigenvalues_risDiffMatrix_eq_risEigenvalues]
  exact ((risEigenvaluesEquiv N).sum_comp (risEigenvalues hRI hIT)).symm

/-- When `hRI` and `hIT` have equal Euclidean norm, the sorted eigenvalues `risEigenvalues hRI hIT`
sum to zero. -/
theorem sum_risEigenvalues_eq_zero {hRI hIT : Fin N → ℂ}
    (h : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    ∑ i : Fin N, risEigenvalues hRI hIT i = 0 := by
  rw [sum_risEigenvalues_eq_trace, trace_risDiffMatrix_eq_zero h]

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    h₁.eigenvalues₀ k = h₂.eigenvalues₀ k := by
  subst hM
  rfl

/-- Weyl upper bound for the sorted eigenvalues of `risDiffMatrix hRI hIT = A_{RI} - A_{IT}`:
`δ_i + δ_{IT, N - 1 - j} ≤ δ_{RI, i - j}` whenever `j ≤ i`. -/
theorem risEigenvalues_weyl_upper (hRI hIT : Fin N → ℂ) (i : Fin N) (j : ℕ) (hj : j ≤ i.val) :
    risEigenvalues hRI hIT i +
        (isHermitian_risSymmIT hIT).eigenvalues₀
          ⟨N - 1 - j, by rw [Fintype.card_fin]; omega⟩ ≤
      (isHermitian_risSymmRI hRI).eigenvalues₀
        ⟨i.val - j, by rw [Fintype.card_fin]; omega⟩ := by
  have hA := isHermitian_risDiffMatrix hRI hIT
  have hB := isHermitian_risSymmRI hRI
  have hC := isHermitian_risSymmIT hIT
  let ki : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm i
  let kj : Fin (Fintype.card (Fin N)) := ⟨N - 1 - j, by rw [Fintype.card_fin]; omega⟩
  let km : Fin (Fintype.card (Fin N)) := ⟨i.val - j, by rw [Fintype.card_fin]; omega⟩
  have hle := hA.le_eigenvalues₀_add hC (i := ki) (j := kj) (k := km) (by
    change (i.val - j) + Fintype.card (Fin N) ≤ i.val + (N - 1 - j) + 1
    rw [Fintype.card_fin]
    omega)
  have hBC : risDiffMatrix hRI hIT + risSymmIT hIT = risSymmRI hRI :=
    sub_add_cancel (risSymmRI hRI) (risSymmIT hIT)
  have hcongr := eigenvalues₀_congr hBC (hA.add hC) hB km
  dsimp only [risEigenvalues, ki, kj, km] at hle hcongr ⊢
  linarith

/-- Dual Weyl lower bound for the sorted eigenvalues of `risDiffMatrix hRI hIT = A_{RI} - A_{IT}`:
`δ_{RI, i + j} ≤ δ_i + δ_{IT, j}` whenever `i + j < N`. -/
theorem risEigenvalues_weyl_lower (hRI hIT : Fin N → ℂ) (i : Fin N) (j : ℕ)
    (hj : i.val + j < N) :
    (isHermitian_risSymmRI hRI).eigenvalues₀
        ⟨i.val + j, by rw [Fintype.card_fin]; omega⟩ ≤
      risEigenvalues hRI hIT i +
        (isHermitian_risSymmIT hIT).eigenvalues₀
          ⟨j, by rw [Fintype.card_fin]; omega⟩ := by
  have hA := isHermitian_risDiffMatrix hRI hIT
  have hB := isHermitian_risSymmRI hRI
  have hC := isHermitian_risSymmIT hIT
  let ki : Fin (Fintype.card (Fin N)) := Fin.cast (Fintype.card_fin N).symm i
  let kj : Fin (Fintype.card (Fin N)) := ⟨j, by rw [Fintype.card_fin]; omega⟩
  let km : Fin (Fintype.card (Fin N)) := ⟨i.val + j, by rw [Fintype.card_fin]; omega⟩
  have hle := hA.eigenvalues₀_add_le hC (i := ki) (j := kj) (k := km) (le_refl (i.val + j))
  have hBC : risDiffMatrix hRI hIT + risSymmIT hIT = risSymmRI hRI :=
    sub_add_cancel (risSymmRI hRI) (risSymmIT hIT)
  have hcongr := eigenvalues₀_congr hBC (hA.add hC) hB km
  dsimp only [risEigenvalues, ki, kj, km] at hle hcongr ⊢
  linarith

/-- Every sorted eigenvalue `risEigenvalues hRI hIT i` at index `2 ≤ i` is nonpositive. -/
theorem risEigenvalues_nonpos_of_two_le (hRI hIT : Fin N → ℂ) (i : Fin N) (hi : 2 ≤ i.val) :
    risEigenvalues hRI hIT i ≤ 0 := by
  have hweyl := risEigenvalues_weyl_upper hRI hIT i 0 (Nat.zero_le _)
  have hBzero :
      (isHermitian_risSymmRI hRI).eigenvalues₀
        ⟨i.val - 0, by rw [Fintype.card_fin]; omega⟩ = 0 :=
    (posSemidef_risSymmRI hRI).eigenvalues₀_eq_zero_of_rank_le
      (rank_risSymmRI_le_two hRI) _ (by simpa using hi)
  have hCnonneg :
      0 ≤ (isHermitian_risSymmIT hIT).eigenvalues₀
        ⟨N - 1 - 0, by rw [Fintype.card_fin]; omega⟩ :=
    (posSemidef_risSymmIT hIT).eigenvalues₀_nonneg _
  linarith

/-- Every sorted eigenvalue `risEigenvalues hRI hIT i` at index `i + 2 < N` is nonnegative. -/
theorem risEigenvalues_nonneg_of_add_two_lt (hRI hIT : Fin N → ℂ) (i : Fin N)
    (hi : i.val + 2 < N) :
    0 ≤ risEigenvalues hRI hIT i := by
  have hweyl := risEigenvalues_weyl_lower hRI hIT i 2 hi
  have hBnonneg :
      0 ≤ (isHermitian_risSymmRI hRI).eigenvalues₀
        ⟨i.val + 2, by rw [Fintype.card_fin]; omega⟩ :=
    (posSemidef_risSymmRI hRI).eigenvalues₀_nonneg _
  have hCzero :
      (isHermitian_risSymmIT hIT).eigenvalues₀
        ⟨2, by rw [Fintype.card_fin]; omega⟩ = 0 :=
    (posSemidef_risSymmIT hIT).eigenvalues₀_eq_zero_of_rank_le
      (rank_risSymmIT_le_two hIT) _ le_rfl
  linarith

/-- Every middle sorted eigenvalue `risEigenvalues hRI hIT i` (with `2 ≤ i` and `i + 2 < N`)
is zero. -/
theorem risEigenvalues_eq_zero_of_middle (hRI hIT : Fin N → ℂ) (i : Fin N)
    (hlow : 2 ≤ i.val) (hhigh : i.val + 2 < N) :
    risEigenvalues hRI hIT i = 0 :=
  le_antisymm (risEigenvalues_nonpos_of_two_le hRI hIT i hlow)
    (risEigenvalues_nonneg_of_add_two_lt hRI hIT i hhigh)

/-- When `risDiffMatrix hRI hIT ≠ 0` and `hRI, hIT` have equal Euclidean norm (with `2 ≤ N`),
the largest eigenvalue `δ₀` is strictly positive. -/
theorem risEigenvalues_zero_pos_of_ne_zero {hRI hIT : Fin N → ℂ} (hN : 2 ≤ N)
    (hne : risDiffMatrix hRI hIT ≠ 0) (hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    0 < risEigenvalues hRI hIT ⟨0, by omega⟩ := by
  by_contra! hle
  have hall : ∀ i : Fin N, risEigenvalues hRI hIT i = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ -risEigenvalues hRI hIT i := by
      intro i _
      have h0i : (⟨0, by omega⟩ : Fin N) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have := risEigenvalues_antitone hRI hIT h0i
      linarith
    have hsum : ∑ i : Fin N, -risEigenvalues hRI hIT i = 0 := by
      rw [Finset.sum_neg_distrib, sum_risEigenvalues_eq_zero hnorm, neg_zero]
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    linarith
  apply hne
  rw [← (isHermitian_risDiffMatrix hRI hIT).eigenvalues_eq_zero_iff]
  ext i
  rw [eigenvalues_risDiffMatrix_eq_risEigenvalues, hall, Pi.zero_apply]

/-- When `risDiffMatrix hRI hIT ≠ 0` and `hRI, hIT` have equal Euclidean norm (with `2 ≤ N`),
the smallest eigenvalue `δ_{N-1}` is strictly negative. -/
theorem risEigenvalues_last_neg_of_ne_zero {hRI hIT : Fin N → ℂ} (hN : 2 ≤ N)
    (hne : risDiffMatrix hRI hIT ≠ 0) (hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    risEigenvalues hRI hIT ⟨N - 1, by omega⟩ < 0 := by
  by_contra! hge
  have hall : ∀ i : Fin N, risEigenvalues hRI hIT i = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ risEigenvalues hRI hIT i := by
      intro i _
      have hle : i ≤ ⟨N - 1, by omega⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have := risEigenvalues_antitone hRI hIT hle
      linarith
    have hsum : ∑ i : Fin N, risEigenvalues hRI hIT i = 0 :=
      sum_risEigenvalues_eq_zero hnorm
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  apply hne
  rw [← (isHermitian_risDiffMatrix hRI hIT).eigenvalues_eq_zero_iff]
  ext i
  rw [eigenvalues_risDiffMatrix_eq_risEigenvalues, hall, Pi.zero_apply]

/-- Sharp `N_I = 2` rank characterization for Proposition 1 (`\label{pro:NI23}`): for equal-norm
channels `hRI, hIT : Fin 2 → ℂ`, `risDiffMatrix hRI hIT` has full rank `2` if and only if
`risDiffMatrix hRI hIT ≠ 0` (equivalently, `risSymmRI hRI ≠ risSymmIT hIT`). -/
theorem rank_risDiffMatrix_eq_two_iff_ne_zero {hRI hIT : Fin 2 → ℂ}
    (hnorm : ‖WithLp.toLp 2 hRI‖ = ‖WithLp.toLp 2 hIT‖) :
    (risDiffMatrix hRI hIT).rank = 2 ↔ risDiffMatrix hRI hIT ≠ 0 := by
  constructor
  · intro hrank hzero
    rw [hzero, rank_zero] at hrank
    omega
  · intro hne
    have hpos : 0 < risEigenvalues hRI hIT 0 :=
      risEigenvalues_zero_pos_of_ne_zero (by decide) hne hnorm
    have hneg : risEigenvalues hRI hIT 1 < 0 :=
      risEigenvalues_last_neg_of_ne_zero (by decide) hne hnorm
    rw [(isHermitian_risDiffMatrix hRI hIT).rank_eq_card_non_zero_eigenvalues₀]
    have hcongr :
        Fintype.card {i : Fin (Fintype.card (Fin 2)) //
            (isHermitian_risDiffMatrix hRI hIT).eigenvalues₀ i ≠ 0} =
          Fintype.card {i : Fin 2 // risEigenvalues hRI hIT i ≠ 0} :=
      Fintype.card_congr
        ((Fin.castOrderIso (Fintype.card_fin 2)).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl)
    rw [hcongr]
    have hall : ∀ i : Fin 2, risEigenvalues hRI hIT i ≠ 0 := by
      intro i
      fin_cases i
      · exact hpos.ne'
      · exact hneg.ne
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hall)).trans (Fintype.card_fin 2)

/-- When `4 ≤ N` and the four real and imaginary channel component vectors are `ℝ`-linearly
independent, `risDiffMatrix hRI hIT` has two strictly positive eigenvalues
(`0 < δ₁ ≤ δ₀`) and two strictly negative eigenvalues (`δ_{N-1} ≤ δ_{N-2} < 0`), while all middle
eigenvalues vanish. -/
theorem risEigenvalues_two_pos_two_neg_of_linearIndependent {hRI hIT : Fin N → ℂ}
    (hN : 4 ≤ N)
    (hli : LinearIndependent ℝ
      ![fun i ↦ (hRI i).re, fun i ↦ (hRI i).im, fun i ↦ (hIT i).re, fun i ↦ (hIT i).im]) :
    0 < risEigenvalues hRI hIT ⟨1, by omega⟩ ∧
      risEigenvalues hRI hIT ⟨1, by omega⟩ ≤ risEigenvalues hRI hIT ⟨0, by omega⟩ ∧
      risEigenvalues hRI hIT ⟨N - 1, by omega⟩ ≤ risEigenvalues hRI hIT ⟨N - 2, by omega⟩ ∧
      risEigenvalues hRI hIT ⟨N - 2, by omega⟩ < 0 := by
  have hrank : (risDiffMatrix hRI hIT).rank = 4 :=
    rank_risDiffMatrix_eq_four_of_linearIndependent hli
  have hcard :
      (Finset.univ.filter fun i : Fin N ↦ risEigenvalues hRI hIT i ≠ 0).card = 4 := by
    rw [← Fintype.card_subtype]
    have h1 := (isHermitian_risDiffMatrix hRI hIT).rank_eq_card_non_zero_eigenvalues₀
    rw [hrank] at h1
    rw [h1]
    refine Fintype.card_congr
      ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl)
  let S : Finset (Fin N) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩}
  have hS_card : S.card ≤ 4 := by
    dsimp only [S]
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact le_of_eq (Finset.card_singleton _)
  have hsub : (Finset.univ.filter fun i : Fin N ↦ risEigenvalues hRI hIT i ≠ 0) ⊆ S := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_contra hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hnot
    obtain ⟨h0, h1, h2, h3⟩ := hnot
    exact hi.2 (risEigenvalues_eq_zero_of_middle hRI hIT i (by omega) (by omega))
  have heq : (Finset.univ.filter fun i : Fin N ↦ risEigenvalues hRI hIT i ≠ 0) = S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have h1_ne : risEigenvalues hRI hIT ⟨1, by omega⟩ ≠ 0 := by
    have hmem : (⟨1, by omega⟩ : Fin N) ∈ S := by simp [S]
    rw [← heq, Finset.mem_filter] at hmem
    exact hmem.2
  have hN2_ne : risEigenvalues hRI hIT ⟨N - 2, by omega⟩ ≠ 0 := by
    have hmem : (⟨N - 2, by omega⟩ : Fin N) ∈ S := by simp [S]
    rw [← heq, Finset.mem_filter] at hmem
    exact hmem.2
  have h1_nonneg : 0 ≤ risEigenvalues hRI hIT ⟨1, by omega⟩ :=
    risEigenvalues_nonneg_of_add_two_lt hRI hIT ⟨1, by omega⟩ (by dsimp; omega)
  have hN2_nonpos : risEigenvalues hRI hIT ⟨N - 2, by omega⟩ ≤ 0 :=
    risEigenvalues_nonpos_of_two_le hRI hIT ⟨N - 2, by omega⟩ (by dsimp; omega)
  refine ⟨lt_of_le_of_ne h1_nonneg (Ne.symm h1_ne),
    risEigenvalues_antitone hRI hIT (Fin.le_iff_val_le_val.mpr (by dsimp; omega)),
    risEigenvalues_antitone hRI hIT (Fin.le_iff_val_le_val.mpr (by dsimp; omega)),
    lt_of_le_of_ne hN2_nonpos hN2_ne⟩

/-- For `N_I = 4` (`\label{pro:NI4}`, Appendix B L1165), when the four real and imaginary channel
component vectors are `ℝ`-linearly independent, `risDiffMatrix hRI hIT` has strictly positive
determinant `0 < (risDiffMatrix hRI hIT).det`. -/
theorem det_risDiffMatrix_pos_of_linearIndependent {hRI hIT : Fin 4 → ℂ}
    (hli : LinearIndependent ℝ
      ![fun i ↦ (hRI i).re, fun i ↦ (hRI i).im, fun i ↦ (hIT i).re, fun i ↦ (hIT i).im]) :
    0 < (risDiffMatrix hRI hIT).det := by
  have ⟨h1_pos, h1_le_0, h3_le_2, h2_neg⟩ :=
    risEigenvalues_two_pos_two_neg_of_linearIndependent (by decide) hli
  have hdet : (risDiffMatrix hRI hIT).det =
      ∏ i : Fin 4, risEigenvalues hRI hIT i := by
    rw [(isHermitian_risDiffMatrix hRI hIT).det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, eigenvalues_risDiffMatrix_eq_risEigenvalues]
    exact (risEigenvaluesEquiv 4).prod_comp (risEigenvalues hRI hIT)
  rw [hdet, Fin.prod_univ_four,
    mul_assoc (risEigenvalues hRI hIT 0 * risEigenvalues hRI hIT 1)]
  have h01 : 0 < risEigenvalues hRI hIT 0 * risEigenvalues hRI hIT 1 :=
    mul_pos (lt_of_lt_of_le h1_pos h1_le_0) h1_pos
  have h23 : 0 < risEigenvalues hRI hIT 2 * risEigenvalues hRI hIT 3 :=
    mul_pos_of_neg_of_neg h2_neg (lt_of_le_of_lt h3_le_2 h2_neg)
  exact mul_pos h01 h23

end Eigenvalues

end Papers.arxiv_2211_06117
