module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, Manal
   Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359,
   https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omar Alomari, Mohammad Abudayah, and Manal
Ghanem, "The $\gamma$-Signless Laplacian Adjacency Matrix of Mixed Graphs", arXiv:2205.12359 (v1),
https://arxiv.org/abs/2205.12359. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Hermitian Spectral Projectors, Unit-Vector Bounds, and Cassels' Inequality

This module develops the Hermitian rank-one spectral-projector calculus, complex unit-vector
coordinate inequalities, Rayleigh and convex-combination eigenvalue bounds, and Cassels' discrete
inequality used in the spectral analysis of mixed graphs in `arXiv:2205.12359v1`.

## Main declarations

- **Complex unit-vector coordinate bounds**:
  `star_dotProduct_self_eq_ofReal_sum_norm_sq`,
  `sum_norm_sq_eq_one_of_star_dotProduct_eq_one`,
  `sum_star_mul_eq_norm_sum_sq`, `sum_star_mul_nonneg`,
  `re_sum_star_mul_nonneg`, `im_sum_star_mul_eq_zero`,
  `sum_erase_norm_sq_mul_eq`, `sum_erase_norm_sq_mul_le_quarter`,
  `sum_star_mul_nonneg_and_sum_erase_norm_sq_mul_le_quarter`,
  `norm_mul_norm_le_half_of_ne`.
- **Hermitian rank-one eigenprojectors**:
  `sortedEigenvector`, `sortedEigenvector_def`, `mulVec_sortedEigenvector`,
  `star_sortedEigenvector_dotProduct_self`, `star_sortedEigenvector_dotProduct_of_ne`,
  `sum_norm_sq_sortedEigenvector`, `rankOneProj`, `rankOneProj_def`, `rankOneProj_apply`,
  `rankOneProj_diag_eq`, `re_rankOneProj_diag`, `re_rankOneProj_diag_nonneg`,
  `isHermitian_rankOneProj`, `rankOneProj_mul_self`, `rankOneProj_mul_of_ne`,
  `posSemidef_rankOneProj`, `trace_rankOneProj`, `sum_re_rankOneProj_diag`.
- **Resolution of the identity, spectral decompositions, and entry bounds**:
  `sum_rankOneProj`, `sum_rankOneProj_apply_of_ne`, `sum_rankOneProj_apply_diag`,
  `sum_re_rankOneProj_apply_of_ne`, `sum_re_rankOneProj_apply_diag`,
  `mul_rankOneProj`, `eq_sum_eigenvalues₀_smul_rankOneProj`,
  `apply_eq_sum_eigenvalues₀_mul_rankOneProj`, `re_apply_eq_sum_eigenvalues₀_mul_re_rankOneProj`,
  `sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj`, `trace_eq_sum_eigenvalues₀`,
  `trace_sq_eq_sum_eigenvalues₀_sq`, `norm_rankOneProj_apply_le_half`,
  `abs_re_rankOneProj_apply_le_half`, `abs_re_mul_rankOneProj_apply_le_half`,
  `norm_rankOneProj_apply_eq_sqrt_diag`, `norm_rankOneProj_apply_le_sqrt_diag`,
  `norm_rankOneProj_apply_le_avg_diag`, `sum_norm_rankOneProj_apply_le_one`.
- **Convex-combination and Rayleigh extremal eigenvalue bounds**:
  `minEigenvalue_le_sum_mul_eigenvalues₀`, `sum_mul_eigenvalues₀_le_maxEigenvalue`,
  `minEigenvalue_le_re_star_dotProduct_mulVec`, `re_star_dotProduct_mulVec_le_maxEigenvalue`,
  `minEigenvalue_le_re_diag`, `re_diag_le_maxEigenvalue`,
  `re_sum_entries_le_card_mul_maxEigenvalue`.
- **Cassels' discrete inequality**:
  `cassels_inequality_mul`, `cassels_inequality`, `cassels_inequality_unit_weights`.

## Source correspondence

`signless10.tex` (`arXiv:2205.12359v1`, Section 3):
- `\label{diag}` (Equation 6, lines 237–243, 420): `rankOneProj`, `isHermitian_rankOneProj`,
  `rankOneProj_mul_self`, `sum_rankOneProj`, `eq_sum_eigenvalues₀_smul_rankOneProj`,
  `sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj`.
- `\label{1}` and `\label{2}` (Equations 7–8, lines 244–247):
  `sum_rankOneProj_apply_of_ne`, `sum_rankOneProj_apply_diag`,
  `sum_re_rankOneProj_apply_of_ne`, `sum_re_rankOneProj_apply_diag`.
- `\label{vec}`, and `\label{4}` (Theorem 5 and Equations 9–10, lines 248–255):
  `sum_star_mul_eq_norm_sum_sq`, `sum_star_mul_nonneg`, `re_sum_star_mul_nonneg`,
  `im_sum_star_mul_eq_zero`, `sum_erase_norm_sq_mul_eq`, `sum_erase_norm_sq_mul_le_quarter`,
  `sum_star_mul_nonneg_and_sum_erase_norm_sq_mul_le_quarter`, `norm_mul_norm_le_half_of_ne`.
- Projector entry bounds, Rayleigh bounds, and all-ones sum bound (lines 234, 280–297, 327–361):
  `norm_rankOneProj_apply_le_half`, `abs_re_mul_rankOneProj_apply_le_half`,
  `norm_rankOneProj_apply_le_sqrt_diag`, `norm_rankOneProj_apply_le_avg_diag`,
  `sum_norm_rankOneProj_apply_le_one`, `minEigenvalue_le_sum_mul_eigenvalues₀`,
  `sum_mul_eigenvalues₀_le_maxEigenvalue`, `re_diag_le_maxEigenvalue`,
  `re_sum_entries_le_card_mul_maxEigenvalue`.
- Theorem 9 and `\label{cass}` (Equations 11–13, lines 402–415):
  `cassels_inequality_mul`, `cassels_inequality`, `cassels_inequality_unit_weights`.

## Formalization notes

In `arXiv:2205.12359v1`, Section 3, the proof of `\label{digon}` (line 356) writes
$\sum_{u \ne v} (P_i)_{uv} = 0$ for an individual projector $P_i$, whereas `\label{1}` gives
$\sum_{i=1}^n (P_i)_{uv} = 0$ for $u \ne v$; since $\sum_{u,v} (P_i)_{uv} = |\sum_u (x_i)_u|^2
\ge 0$ holds for every $i$ by `\label{3}`, bounding $\lambda_i \le \lambda_1$ before summing over
$i$ via `\label{1}` and `\label{2}` proves $\mathrm{Re}\sum_{u,v} M_{uv} \le n \lambda_1$
(`re_sum_entries_le_card_mul_maxEigenvalue`) directly. In Theorem 9 (`cassels_inequality`), the
hypothesis $\exists i,\, c_i > 0$ makes the denominator $(\sum_i c_i a_i b_i)^2$ strictly positive;
the cleared-denominator form `cassels_inequality_mul` holds for all nonnegative weights including
$c = 0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_12359

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Complex Unit-Vector Coordinate Identities and Inequalities -/

section ComplexUnitVector

section Unconditional

variable {ι : Type*} [Fintype ι]

/-- For any finite complex vector `x`, the Hermitian self-dot-product `star x ⬝ᵥ x` equals the
real sum of squared coordinate norms coerced to `ℂ`. -/
theorem star_dotProduct_self_eq_ofReal_sum_norm_sq (x : ι → ℂ) :
    star x ⬝ᵥ x = ((∑ i : ι, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.conj_mul, Complex.ofReal_sum]
  push_cast
  rfl

/-- If `x : ι → ℂ` has unit Hermitian dot product `star x ⬝ᵥ x = 1`, then the squared norms of
its coordinates sum to `1`. -/
theorem sum_norm_sq_eq_one_of_star_dotProduct_eq_one {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ∑ i : ι, ‖x i‖ ^ 2 = 1 := by
  rw [star_dotProduct_self_eq_ofReal_sum_norm_sq] at hx
  exact_mod_cast hx

/-- The double sum $\sum_{i,j} \overline{x_i} x_j$ factors as the squared norm
$\|\sum_i x_i\|^2$ coerced from `ℝ` to `ℂ`. -/
theorem sum_star_mul_eq_norm_sum_sq (x : ι → ℂ) :
    ∑ i : ι, ∑ j : ι, star (x i) * x j = ((‖∑ i : ι, x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Finset.sum_mul_sum, ← star_sum, Complex.star_def, RCLike.conj_mul]
  push_cast
  rfl

/-- In the standard order on `ℂ`, the Hermitian all-ones quadratic form
$\sum_{i,j} \overline{x_i} x_j$ is real and nonnegative for every `x : ι → ℂ`. -/
theorem sum_star_mul_nonneg (x : ι → ℂ) :
    0 ≤ ∑ i : ι, ∑ j : ι, star (x i) * x j := by
  rw [sum_star_mul_eq_norm_sum_sq]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The real part of $\sum_{i,j} \overline{x_i} x_j$ is nonnegative for every `x : ι → ℂ`. -/
theorem re_sum_star_mul_nonneg (x : ι → ℂ) :
    0 ≤ (∑ i : ι, ∑ j : ι, star (x i) * x j).re := by
  rw [sum_star_mul_eq_norm_sum_sq, Complex.ofReal_re]
  exact sq_nonneg _

/-- The imaginary part of $\sum_{i,j} \overline{x_i} x_j$ vanishes for every `x : ι → ℂ`. -/
theorem im_sum_star_mul_eq_zero (x : ι → ℂ) :
    (∑ i : ι, ∑ j : ι, star (x i) * x j).im = 0 := by
  rw [sum_star_mul_eq_norm_sum_sq, Complex.ofReal_im]

end Unconditional

section DecidableEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a unit vector `x : ι → ℂ` (`star x ⬝ᵥ x = 1`) and any index `j : ι`, summing
`‖x i‖ ^ 2 * ‖x j‖ ^ 2` over all `i ≠ j` gives `‖x j‖ ^ 2 * (1 - ‖x j‖ ^ 2)`. -/
theorem sum_erase_norm_sq_mul_eq {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 = ‖x j‖ ^ 2 * (1 - ‖x j‖ ^ 2) := by
  have hsum : ∑ i : ι, ‖x i‖ ^ 2 = 1 := sum_norm_sq_eq_one_of_star_dotProduct_eq_one hx
  have herase : ‖x j‖ ^ 2 + ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2 = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ j), hsum]
  rw [← Finset.sum_mul]
  linarith [congrArg (· * ‖x j‖ ^ 2) herase]

/-- For a unit vector `x : ι → ℂ` (`star x ⬝ᵥ x = 1`) and any index `j : ι`,
$\sum_{i \ne j} \|x_i\|^2 \|x_j\|^2 \le \frac{1}{4}$. -/
theorem sum_erase_norm_sq_mul_le_quarter {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ≤ 1 / 4 := by
  rw [sum_erase_norm_sq_mul_eq hx j]
  nlinarith [sq_nonneg (‖x j‖ ^ 2 - 1 / 2)]

/-- Combined unit-vector inequalities: if `star x ⬝ᵥ x = 1`, then
$0 \le \sum_{i,j} \overline{x_i} x_j$ in `ComplexOrder` and
$\sum_{i \ne j} \|x_i\|^2 \|x_j\|^2 \le \frac{1}{4}$ for every coordinate `j`. -/
theorem sum_star_mul_nonneg_and_sum_erase_norm_sq_mul_le_quarter {x : ι → ℂ}
    (hx : star x ⬝ᵥ x = 1) :
    0 ≤ ∑ i : ι, ∑ j : ι, star (x i) * x j ∧
      ∀ j : ι, ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 ≤ 1 / 4 :=
  ⟨sum_star_mul_nonneg x, sum_erase_norm_sq_mul_le_quarter hx⟩

end DecidableEq

section DistinctCoords

variable {ι : Type*} [Fintype ι]

/-- If `x : ι → ℂ` satisfies `star x ⬝ᵥ x = 1` and `r ≠ s`, then `‖x r‖ * ‖x s‖ ≤ 1 / 2`. -/
theorem norm_mul_norm_le_half_of_ne {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) {r s : ι}
    (hrs : r ≠ s) : ‖x r‖ * ‖x s‖ ≤ 1 / 2 := by
  classical
  have hmem : r ∈ (Finset.univ : Finset ι).erase s := Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩
  have hsingle : ‖x r‖ ^ 2 * ‖x s‖ ^ 2 ≤ ∑ i ∈ Finset.univ.erase s, ‖x i‖ ^ 2 * ‖x s‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ‖x i‖ ^ 2 * ‖x s‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hmem
  have hsq : (‖x r‖ * ‖x s‖) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [hsingle, sum_erase_norm_sq_mul_le_quarter hx s]
  nlinarith [hsq, norm_nonneg (x r), norm_nonneg (x s)]

end DistinctCoords

end ComplexUnitVector

/-! ### Hermitian Rank-One Eigenprojectors, Spectral Calculus, and Rayleigh Bounds -/

section SpectralProjectors

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℂ}

/-- The `i`-th sorted orthonormal eigenvector of a Hermitian complex matrix `M`, indexed by
`Fin (Fintype.card V)` in correspondence with the nonincreasing eigenvalue sequence
`Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def sortedEigenvector (hM : M.IsHermitian) (i : Fin (Fintype.card V)) : V → ℂ :=
  ⇑(hM.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i))

/-- Definitional unfolding of `sortedEigenvector`. -/
theorem sortedEigenvector_def (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    sortedEigenvector hM i =
      ⇑(hM.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i)) := by
  simp [sortedEigenvector]

/-- The `i`-th sorted eigenvector satisfies the eigenvalue equation
`M *ᵥ sortedEigenvector hM i = (hM.eigenvalues₀ i : ℂ) • sortedEigenvector hM i`. -/
theorem mulVec_sortedEigenvector (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    M *ᵥ sortedEigenvector hM i = (hM.eigenvalues₀ i : ℂ) • sortedEigenvector hM i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig : hM.eigenvalues (e i) = hM.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [sortedEigenvector_def, hM.mulVec_eigenvectorBasis (e i), heig,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Every sorted eigenvector of a Hermitian matrix has unit Hermitian dot product with itself. -/
theorem star_sortedEigenvector_dotProduct_self (hM : M.IsHermitian)
    (i : Fin (Fintype.card V)) :
    star (sortedEigenvector hM i) ⬝ᵥ sortedEigenvector hM i = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [sortedEigenvector_def, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hM.eigenvectorBasis.orthonormal.1 (e i)]
  simp

/-- Distinct sorted eigenvectors of a Hermitian matrix are orthogonal with respect to the
Hermitian dot product. -/
theorem star_sortedEigenvector_dotProduct_of_ne (hM : M.IsHermitian)
    {i j : Fin (Fintype.card V)} (hij : i ≠ j) :
    star (sortedEigenvector hM i) ⬝ᵥ sortedEigenvector hM j = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [sortedEigenvector_def, sortedEigenvector_def, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]
  exact hM.eigenvectorBasis.orthonormal.2 (e.injective.ne hij)

/-- The squared coordinate norms of each sorted eigenvector sum to `1`. -/
theorem sum_norm_sq_sortedEigenvector (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    ∑ u : V, ‖sortedEigenvector hM i u‖ ^ 2 = 1 :=
  sum_norm_sq_eq_one_of_star_dotProduct_eq_one (star_sortedEigenvector_dotProduct_self hM i)

/-- The `i`-th rank-one Hermitian eigenprojector $P_i = x_i x_i^*$ of a Hermitian complex matrix
`M`, built from the sorted orthonormal eigenvector `sortedEigenvector`. -/
noncomputable def rankOneProj (hM : M.IsHermitian) (i : Fin (Fintype.card V)) : Matrix V V ℂ :=
  Matrix.vecMulVec (sortedEigenvector hM i) (star (sortedEigenvector hM i))

/-- Definitional unfolding of `rankOneProj`. -/
theorem rankOneProj_def (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    rankOneProj hM i =
      Matrix.vecMulVec (sortedEigenvector hM i) (star (sortedEigenvector hM i)) := by
  simp [rankOneProj]

/-- Entrywise formula $(P_i)_{uv} = (x_i)_u \overline{(x_i)_v}$ for the `i`-th rank-one
eigenprojector. -/
@[simp]
theorem rankOneProj_apply (hM : M.IsHermitian) (i : Fin (Fintype.card V)) (u v : V) :
    rankOneProj hM i u v = sortedEigenvector hM i u * star (sortedEigenvector hM i v) := by
  simp [rankOneProj_def, Matrix.vecMulVec_apply]

/-- Diagonal entries of `rankOneProj` equal the squared coordinate norms coerced from `ℝ` to `ℂ`. -/
theorem rankOneProj_diag_eq (hM : M.IsHermitian) (i : Fin (Fintype.card V)) (u : V) :
    rankOneProj hM i u u = ((‖sortedEigenvector hM i u‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOneProj_apply, mul_comm, Complex.star_def, RCLike.conj_mul]
  push_cast
  rfl

/-- The real part of a diagonal entry `(rankOneProj hM i u u).re` equals
`‖sortedEigenvector hM i u‖ ^ 2`. -/
theorem re_rankOneProj_diag (hM : M.IsHermitian) (i : Fin (Fintype.card V)) (u : V) :
    (rankOneProj hM i u u).re = ‖sortedEigenvector hM i u‖ ^ 2 := by
  rw [rankOneProj_diag_eq hM i u, Complex.ofReal_re]

/-- Every diagonal entry of `rankOneProj` has nonnegative real part. -/
theorem re_rankOneProj_diag_nonneg (hM : M.IsHermitian) (i : Fin (Fintype.card V)) (u : V) :
    0 ≤ (rankOneProj hM i u u).re := by
  rw [re_rankOneProj_diag hM i u]
  exact sq_nonneg _

/-- Each rank-one eigenprojector $P_i = x_i x_i^*$ is Hermitian ($P_i^* = P_i$). -/
theorem isHermitian_rankOneProj (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    (rankOneProj hM i).IsHermitian := by
  rw [Matrix.IsHermitian, rankOneProj_def, Matrix.conjTranspose_vecMulVec, star_star]

/-- Each rank-one eigenprojector $P_i$ is idempotent ($P_i^2 = P_i$). -/
theorem rankOneProj_mul_self (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    rankOneProj hM i * rankOneProj hM i = rankOneProj hM i := by
  rw [rankOneProj_def, Matrix.vecMulVec_mul_vecMulVec,
    star_sortedEigenvector_dotProduct_self hM i, one_smul]

/-- Distinct rank-one eigenprojectors are mutually annihilating ($P_i P_j = 0$ for $i \ne j$). -/
theorem rankOneProj_mul_of_ne (hM : M.IsHermitian) {i j : Fin (Fintype.card V)} (hij : i ≠ j) :
    rankOneProj hM i * rankOneProj hM j = 0 := by
  rw [rankOneProj_def, rankOneProj_def, Matrix.vecMulVec_mul_vecMulVec,
    star_sortedEigenvector_dotProduct_of_ne hM hij, zero_smul, Matrix.vecMulVec_zero]

/-- Each rank-one eigenprojector $P_i$ is positive semidefinite. -/
theorem posSemidef_rankOneProj (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    (rankOneProj hM i).PosSemidef := by
  rw [← rankOneProj_mul_self hM i]
  nth_rw 2 [← (isHermitian_rankOneProj hM i).eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Each rank-one eigenprojector $P_i$ has trace `1`. -/
theorem trace_rankOneProj (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    (rankOneProj hM i).trace = 1 := by
  rw [rankOneProj_def, Matrix.trace_vecMulVec, dotProduct_comm,
    star_sortedEigenvector_dotProduct_self hM i]

/-- For each `i`, the real parts of the diagonal entries of $P_i$ sum to `1`. -/
theorem sum_re_rankOneProj_diag (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    ∑ u : V, (rankOneProj hM i u u).re = 1 := by
  simp_rw [re_rankOneProj_diag hM i]
  exact sum_norm_sq_sortedEigenvector hM i

/-- **Resolution of the identity**: the rank-one eigenprojectors of a Hermitian matrix sum to the
identity matrix ($\sum_{i=1}^n P_i = I$). -/
theorem sum_rankOneProj (hM : M.IsHermitian) :
    ∑ i : Fin (Fintype.card V), rankOneProj hM i = 1 := by
  ext u v
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hU :
      (hM.eigenvectorUnitary : Matrix V V ℂ) * star (hM.eigenvectorUnitary : Matrix V V ℂ) = 1 :=
    Unitary.coe_mul_star_self hM.eigenvectorUnitary
  calc (∑ i : Fin (Fintype.card V), rankOneProj hM i) u v
      = ∑ i : Fin (Fintype.card V),
          sortedEigenvector hM i u * star (sortedEigenvector hM i v) := by
        simp [Matrix.sum_apply]
    _ = ∑ w : V, ⇑(hM.eigenvectorBasis w) u * star (⇑(hM.eigenvectorBasis w) v) :=
        Equiv.sum_comp e fun w ↦ ⇑(hM.eigenvectorBasis w) u * star (⇑(hM.eigenvectorBasis w) v)
    _ = ((hM.eigenvectorUnitary : Matrix V V ℂ) *
          star (hM.eigenvectorUnitary : Matrix V V ℂ)) u v := by
        simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
    _ = (1 : Matrix V V ℂ) u v := by rw [hU]

/-- Off-diagonal entrywise resolution of the identity: if `r ≠ s`, then
$\sum_{i=1}^n (P_i)_{rs} = 0$. -/
theorem sum_rankOneProj_apply_of_ne (hM : M.IsHermitian) {r s : V} (hrs : r ≠ s) :
    ∑ i : Fin (Fintype.card V), rankOneProj hM i r s = 0 := by
  rw [← Matrix.sum_apply, sum_rankOneProj hM, Matrix.one_apply_ne hrs]

/-- Diagonal entrywise resolution of the identity: for every `r`, $\sum_{i=1}^n (P_i)_{rr} = 1$. -/
theorem sum_rankOneProj_apply_diag (hM : M.IsHermitian) (r : V) :
    ∑ i : Fin (Fintype.card V), rankOneProj hM i r r = 1 := by
  rw [← Matrix.sum_apply, sum_rankOneProj hM, Matrix.one_apply_eq]

/-- Off-diagonal real-part resolution of the identity: if `r ≠ s`, then
$\sum_{i=1}^n \mathrm{Re}((P_i)_{rs}) = 0$. -/
theorem sum_re_rankOneProj_apply_of_ne (hM : M.IsHermitian) {r s : V} (hrs : r ≠ s) :
    ∑ i : Fin (Fintype.card V), (rankOneProj hM i r s).re = 0 := by
  rw [← Complex.re_sum, sum_rankOneProj_apply_of_ne hM hrs, Complex.zero_re]

/-- Diagonal real-part resolution of the identity: for every `r`,
$\sum_{i=1}^n \mathrm{Re}((P_i)_{rr}) = 1$. -/
theorem sum_re_rankOneProj_apply_diag (hM : M.IsHermitian) (r : V) :
    ∑ i : Fin (Fintype.card V), (rankOneProj hM i r r).re = 1 := by
  rw [← Complex.re_sum, sum_rankOneProj_apply_diag hM r, Complex.one_re]

/-- Left action of `M` on its `i`-th rank-one eigenprojector scales by `hM.eigenvalues₀ i`. -/
theorem mul_rankOneProj (hM : M.IsHermitian) (i : Fin (Fintype.card V)) :
    M * rankOneProj hM i = (hM.eigenvalues₀ i : ℂ) • rankOneProj hM i := by
  rw [rankOneProj_def, Matrix.mul_vecMulVec, mulVec_sortedEigenvector hM i,
    Matrix.smul_vecMulVec]

/-- **Spectral decomposition** of a Hermitian matrix into sorted eigenvalues and rank-one
eigenprojectors: $M = \sum_{i=1}^n \lambda_i P_i$. -/
theorem eq_sum_eigenvalues₀_smul_rankOneProj (hM : M.IsHermitian) :
    M = ∑ i : Fin (Fintype.card V), (hM.eigenvalues₀ i : ℂ) • rankOneProj hM i := by
  conv_lhs => rw [← Matrix.mul_one M, ← sum_rankOneProj hM, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_rankOneProj hM i

/-- Entrywise spectral decomposition: $M_{uv} = \sum_{i=1}^n \lambda_i (P_i)_{uv}$. -/
theorem apply_eq_sum_eigenvalues₀_mul_rankOneProj (hM : M.IsHermitian) (u v : V) :
    M u v = ∑ i : Fin (Fintype.card V), (hM.eigenvalues₀ i : ℂ) * rankOneProj hM i u v := by
  conv_lhs => rw [eq_sum_eigenvalues₀_smul_rankOneProj hM]
  simp [Matrix.sum_apply]

/-- Real-part entrywise spectral decomposition:
$\mathrm{Re}(M_{uv}) = \sum_{i=1}^n \lambda_i \,\mathrm{Re}((P_i)_{uv})$. -/
theorem re_apply_eq_sum_eigenvalues₀_mul_re_rankOneProj (hM : M.IsHermitian) (u v : V) :
    (M u v).re = ∑ i : Fin (Fintype.card V), hM.eigenvalues₀ i * (rankOneProj hM i u v).re := by
  rw [apply_eq_sum_eigenvalues₀_mul_rankOneProj hM u v, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul (hM.eigenvalues₀ i) _

/-- **Squared spectral decomposition** of a Hermitian matrix:
$M^2 = \sum_{i=1}^n \lambda_i^2 P_i$. -/
theorem sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj (hM : M.IsHermitian) :
    M ^ 2 = ∑ i : Fin (Fintype.card V), ((hM.eigenvalues₀ i ^ 2 : ℝ) : ℂ) • rankOneProj hM i := by
  rw [sq]
  conv_lhs =>
    rhs
    rw [eq_sum_eigenvalues₀_smul_rankOneProj hM]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, mul_rankOneProj hM i, smul_smul]
  push_cast
  rw [sq]

/-- The trace of a Hermitian matrix equals the sum of its sorted eigenvalues
$\sum_{i=1}^n \lambda_i$. -/
theorem trace_eq_sum_eigenvalues₀ (hM : M.IsHermitian) :
    M.trace = ∑ i : Fin (Fintype.card V), (hM.eigenvalues₀ i : ℂ) := by
  conv_lhs => rw [eq_sum_eigenvalues₀_smul_rankOneProj hM]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, trace_rankOneProj hM i, smul_eq_mul, mul_one]

/-- The trace of $M^2$ for a Hermitian matrix $M$ equals the sum of its squared sorted eigenvalues
$\sum_{i=1}^n \lambda_i^2$. -/
theorem trace_sq_eq_sum_eigenvalues₀_sq (hM : M.IsHermitian) :
    (M ^ 2).trace = ∑ i : Fin (Fintype.card V), ((hM.eigenvalues₀ i ^ 2 : ℝ) : ℂ) := by
  rw [sq_eq_sum_eigenvalues₀_sq_smul_rankOneProj hM, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, trace_rankOneProj hM i, smul_eq_mul, mul_one]

/-- Off-diagonal entries of any rank-one eigenprojector have modulus at most `1 / 2`: if `r ≠ s`,
then $\|(P_i)_{rs}\| \le \frac{1}{2}$. -/
theorem norm_rankOneProj_apply_le_half (hM : M.IsHermitian) {r s : V} (hrs : r ≠ s)
    (i : Fin (Fintype.card V)) : ‖rankOneProj hM i r s‖ ≤ 1 / 2 := by
  rw [rankOneProj_apply, norm_mul, norm_star]
  exact norm_mul_norm_le_half_of_ne (star_sortedEigenvector_dotProduct_self hM i) hrs

/-- Off-diagonal entries of any rank-one eigenprojector have real part of absolute value at most
`1 / 2`: if `r ≠ s`, then $|\mathrm{Re}((P_i)_{rs})| \le \frac{1}{2}$. -/
theorem abs_re_rankOneProj_apply_le_half (hM : M.IsHermitian) {r s : V} (hrs : r ≠ s)
    (i : Fin (Fintype.card V)) : |(rankOneProj hM i r s).re| ≤ 1 / 2 :=
  (Complex.abs_re_le_norm _).trans (norm_rankOneProj_apply_le_half hM hrs i)

/-- Phase-twisted off-diagonal real-part bound: for `r ≠ s` and any unit complex scalar `c`
(`‖c‖ = 1`), $|\mathrm{Re}(c\,(P_i)_{rs})| \le \frac{1}{2}$. -/
theorem abs_re_mul_rankOneProj_apply_le_half (hM : M.IsHermitian) {r s : V} (hrs : r ≠ s)
    {c : ℂ} (hc : ‖c‖ = 1) (i : Fin (Fintype.card V)) :
    |(c * rankOneProj hM i r s).re| ≤ 1 / 2 := by
  calc |(c * rankOneProj hM i r s).re|
      ≤ ‖c * rankOneProj hM i r s‖ := Complex.abs_re_le_norm _
    _ = ‖c‖ * ‖rankOneProj hM i r s‖ := norm_mul _ _
    _ = ‖rankOneProj hM i r s‖ := by rw [hc, one_mul]
    _ ≤ 1 / 2 := norm_rankOneProj_apply_le_half hM hrs i

/-- Exact Cauchy–Schwarz identity for a rank-one eigenprojector:
$\|(P_i)_{uv}\| = \sqrt{\mathrm{Re}((P_i)_{uu})\,\mathrm{Re}((P_i)_{vv})}$. -/
theorem norm_rankOneProj_apply_eq_sqrt_diag (hM : M.IsHermitian) (u v : V)
    (i : Fin (Fintype.card V)) :
    ‖rankOneProj hM i u v‖ =
      Real.sqrt ((rankOneProj hM i u u).re * (rankOneProj hM i v v).re) := by
  rw [rankOneProj_apply, norm_mul, norm_star, re_rankOneProj_diag hM i u,
    re_rankOneProj_diag hM i v, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Positive-semidefinite geometric-mean entry bound for a rank-one eigenprojector:
$\|(P_i)_{uv}\| \le \sqrt{\mathrm{Re}((P_i)_{uu})\,\mathrm{Re}((P_i)_{vv})}$. -/
theorem norm_rankOneProj_apply_le_sqrt_diag (hM : M.IsHermitian) (u v : V)
    (i : Fin (Fintype.card V)) :
    ‖rankOneProj hM i u v‖ ≤
      Real.sqrt ((rankOneProj hM i u u).re * (rankOneProj hM i v v).re) :=
  (norm_rankOneProj_apply_eq_sqrt_diag hM u v i).le

/-- Arithmetic-mean diagonal bound for entries of a rank-one eigenprojector:
$\|(P_i)_{uv}\| \le \frac{1}{2}(\mathrm{Re}((P_i)_{uu}) + \mathrm{Re}((P_i)_{vv}))$. -/
theorem norm_rankOneProj_apply_le_avg_diag (hM : M.IsHermitian) (u v : V)
    (i : Fin (Fintype.card V)) :
    ‖rankOneProj hM i u v‖ ≤
      ((rankOneProj hM i u u).re + (rankOneProj hM i v v).re) / 2 := by
  rw [rankOneProj_apply, norm_mul, norm_star, re_rankOneProj_diag hM i u,
    re_rankOneProj_diag hM i v]
  nlinarith [sq_nonneg (‖sortedEigenvector hM i u‖ - ‖sortedEigenvector hM i v‖)]

/-- Summing the moduli of the `(u, v)`-entries across all rank-one eigenprojectors never exceeds
`1`: $\sum_{i=1}^n \|(P_i)_{uv}\| \le 1$. -/
theorem sum_norm_rankOneProj_apply_le_one (hM : M.IsHermitian) (u v : V) :
    ∑ i : Fin (Fintype.card V), ‖rankOneProj hM i u v‖ ≤ 1 := by
  calc ∑ i : Fin (Fintype.card V), ‖rankOneProj hM i u v‖
      ≤ ∑ i : Fin (Fintype.card V),
          ((rankOneProj hM i u u).re + (rankOneProj hM i v v).re) / 2 :=
        Finset.sum_le_sum fun i _ ↦ norm_rankOneProj_apply_le_avg_diag hM u v i
    _ = ((∑ i, (rankOneProj hM i u u).re) + (∑ i, (rankOneProj hM i v v).re)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by
        rw [sum_re_rankOneProj_apply_diag hM u, sum_re_rankOneProj_apply_diag hM v]
        norm_num

private lemma star_dotProduct_rankOneProj_mulVec (hM : M.IsHermitian)
    (i : Fin (Fintype.card V)) (x : V → ℂ) :
    star x ⬝ᵥ (rankOneProj hM i *ᵥ x) =
      ((‖star (sortedEigenvector hM i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOneProj_def, Matrix.vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul]
  have hconj : star x ⬝ᵥ sortedEigenvector hM i = star (star (sortedEigenvector hM i) ⬝ᵥ x) := by
    rw [Matrix.star_dotProduct]
  rw [hconj, mul_comm, Complex.star_def, RCLike.conj_mul]
  push_cast
  rfl

private lemma sum_norm_sq_star_sortedEigenvector_dotProduct (hM : M.IsHermitian)
    {x : V → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ∑ i : Fin (Fintype.card V), ‖star (sortedEigenvector hM i) ⬝ᵥ x‖ ^ 2 = 1 := by
  have h1 :
      ((∑ i : Fin (Fintype.card V), ‖star (sortedEigenvector hM i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simp_rw [← star_dotProduct_rankOneProj_mulVec hM _ x]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_rankOneProj hM, Matrix.one_mulVec, hx]
  exact_mod_cast h1

private lemma re_star_dotProduct_mulVec_eq_sum (hM : M.IsHermitian) (x : V → ℂ) :
    (star x ⬝ᵥ (M *ᵥ x)).re =
      ∑ i : Fin (Fintype.card V),
        ‖star (sortedEigenvector hM i) ⬝ᵥ x‖ ^ 2 * hM.eigenvalues₀ i := by
  conv_lhs => rw [eq_sum_eigenvalues₀_smul_rankOneProj hM]
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_rankOneProj_mulVec hM i x,
    Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]

end SpectralProjectors

section NonemptySpectralBounds

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {M : Matrix V V ℂ}

/-- Any convex combination $\sum_i c_i \lambda_i$ of the sorted eigenvalues of a Hermitian matrix
on a nonempty index type is bounded below by the smallest eigenvalue $\lambda_n$. -/
theorem minEigenvalue_le_sum_mul_eigenvalues₀ (hM : M.IsHermitian)
    {c : Fin (Fintype.card V) → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i := by
  set i_min : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  calc hM.eigenvalues₀ i_min
      = (∑ i : Fin (Fintype.card V), c i) * hM.eigenvalues₀ i_min := by rw [hc_sum, one_mul]
    _ = ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i_min := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc_nonneg i)
        exact hM.eigenvalues₀_antitone (by rw [Fin.le_def]; have := i.2; dsimp [i_min]; omega)

/-- Any convex combination $\sum_i c_i \lambda_i$ of the sorted eigenvalues of a Hermitian matrix
on a nonempty index type is bounded above by the largest eigenvalue $\lambda_1$. -/
theorem sum_mul_eigenvalues₀_le_maxEigenvalue (hM : M.IsHermitian)
    {c : Fin (Fintype.card V) → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set i_max : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  calc ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i
      ≤ ∑ i : Fin (Fintype.card V), c i * hM.eigenvalues₀ i_max :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hM.eigenvalues₀_antitone (Fin.zero_le i)) (hc_nonneg i)
    _ = (∑ i : Fin (Fintype.card V), c i) * hM.eigenvalues₀ i_max := (Finset.sum_mul _ _ _).symm
    _ = hM.eigenvalues₀ i_max := by rw [hc_sum, one_mul]

/-- Lower Rayleigh bound for unit vectors: if `star x ⬝ᵥ x = 1`, then the real part of the
quadratic form `star x ⬝ᵥ (M *ᵥ x)` is at least the smallest eigenvalue $\lambda_n$. -/
theorem minEigenvalue_le_re_star_dotProduct_mulVec (hM : M.IsHermitian) {x : V → ℂ}
    (hx : star x ⬝ᵥ x = 1) :
    hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (star x ⬝ᵥ (M *ᵥ x)).re := by
  rw [re_star_dotProduct_mulVec_eq_sum hM x]
  exact minEigenvalue_le_sum_mul_eigenvalues₀ hM (fun _ ↦ sq_nonneg _)
    (sum_norm_sq_star_sortedEigenvector_dotProduct hM hx)

/-- Upper Rayleigh bound for unit vectors: if `star x ⬝ᵥ x = 1`, then the real part of the
quadratic form `star x ⬝ᵥ (M *ᵥ x)` is at most the largest eigenvalue $\lambda_1$. -/
theorem re_star_dotProduct_mulVec_le_maxEigenvalue (hM : M.IsHermitian) {x : V → ℂ}
    (hx : star x ⬝ᵥ x = 1) :
    (star x ⬝ᵥ (M *ᵥ x)).re ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [re_star_dotProduct_mulVec_eq_sum hM x]
  exact sum_mul_eigenvalues₀_le_maxEigenvalue hM (fun _ ↦ sq_nonneg _)
    (sum_norm_sq_star_sortedEigenvector_dotProduct hM hx)

/-- Every diagonal entry of a Hermitian matrix on a nonempty index type is bounded below by its
smallest eigenvalue $\lambda_n$. -/
theorem minEigenvalue_le_re_diag (hM : M.IsHermitian) (u : V) :
    hM.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (M u u).re := by
  rw [re_apply_eq_sum_eigenvalues₀_mul_re_rankOneProj hM u u]
  simp_rw [mul_comm (hM.eigenvalues₀ _) _]
  exact minEigenvalue_le_sum_mul_eigenvalues₀ hM (fun i ↦ re_rankOneProj_diag_nonneg hM i u)
    (sum_re_rankOneProj_apply_diag hM u)

/-- Every diagonal entry of a Hermitian matrix on a nonempty index type is bounded above by its
largest eigenvalue $\lambda_1$. -/
theorem re_diag_le_maxEigenvalue (hM : M.IsHermitian) (u : V) :
    (M u u).re ≤ hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [re_apply_eq_sum_eigenvalues₀_mul_re_rankOneProj hM u u]
  simp_rw [mul_comm (hM.eigenvalues₀ _) _]
  exact sum_mul_eigenvalues₀_le_maxEigenvalue hM (fun i ↦ re_rankOneProj_diag_nonneg hM i u)
    (sum_re_rankOneProj_apply_diag hM u)

/-- The real part of the sum of all entries of a Hermitian matrix $M$ on a nonempty finite index
type $V$ is at most $|V| \lambda_1(M)$. -/
theorem re_sum_entries_le_card_mul_maxEigenvalue (hM : M.IsHermitian) :
    (∑ u : V, ∑ v : V, M u v).re ≤
      (Fintype.card V : ℝ) * hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set lam_max := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hproj_nonneg : ∀ i : Fin (Fintype.card V),
      0 ≤ (∑ u : V, ∑ v : V, rankOneProj hM i u v).re := fun i ↦ by
    have heq : ∑ u : V, ∑ v : V, rankOneProj hM i u v =
        ∑ u : V, ∑ v : V, star (star (sortedEigenvector hM i u)) *
          star (sortedEigenvector hM i v) := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [rankOneProj_apply, star_star]
    rw [heq]
    exact re_sum_star_mul_nonneg (star (sortedEigenvector hM i))
  have hsum_proj : ∑ i : Fin (Fintype.card V), (∑ u : V, ∑ v : V, rankOneProj hM i u v).re =
      (Fintype.card V : ℝ) := by
    rw [← Complex.re_sum]
    have h1 : (∑ i : Fin (Fintype.card V), ∑ u : V, ∑ v : V, rankOneProj hM i u v) =
        ∑ u : V, ∑ v : V, (1 : Matrix V V ℂ) u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Matrix.sum_apply, sum_rankOneProj hM]
    rw [h1]
    simp [Matrix.one_apply]
  have hexpand : (∑ u : V, ∑ v : V, M u v).re =
      ∑ i : Fin (Fintype.card V),
        hM.eigenvalues₀ i * (∑ u : V, ∑ v : V, rankOneProj hM i u v).re := by
    have hsum_eq : (∑ u : V, ∑ v : V, M u v) =
        ∑ i : Fin (Fintype.card V),
          (hM.eigenvalues₀ i : ℂ) * ∑ u : V, ∑ v : V, rankOneProj hM i u v := by
      calc ∑ u : V, ∑ v : V, M u v
          = ∑ u : V, ∑ v : V,
              ∑ i : Fin (Fintype.card V), (hM.eigenvalues₀ i : ℂ) * rankOneProj hM i u v :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
              apply_eq_sum_eigenvalues₀_mul_rankOneProj hM u v
        _ = ∑ u : V, ∑ i : Fin (Fintype.card V),
              ∑ v : V, (hM.eigenvalues₀ i : ℂ) * rankOneProj hM i u v :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin (Fintype.card V), ∑ u : V,
              ∑ v : V, (hM.eigenvalues₀ i : ℂ) * rankOneProj hM i u v := Finset.sum_comm
        _ = ∑ i : Fin (Fintype.card V),
              (hM.eigenvalues₀ i : ℂ) * ∑ u : V, ∑ v : V, rankOneProj hM i u v := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← Finset.mul_sum]
    rw [hsum_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul (hM.eigenvalues₀ i) _
  rw [hexpand]
  calc ∑ i : Fin (Fintype.card V),
          hM.eigenvalues₀ i * (∑ u : V, ∑ v : V, rankOneProj hM i u v).re
      ≤ ∑ i : Fin (Fintype.card V),
          lam_max * (∑ u : V, ∑ v : V, rankOneProj hM i u v).re :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le i)) (hproj_nonneg i)
    _ = lam_max * ∑ i : Fin (Fintype.card V), (∑ u : V, ∑ v : V, rankOneProj hM i u v).re :=
        (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card V : ℝ) * lam_max := by rw [hsum_proj, mul_comm]

end NonemptySpectralBounds

/-! ### Cassels' Discrete Inequality -/

section CasselsInequality

section General

variable {ι : Type*} [Fintype ι]

/-- **Cassels' inequality (cleared-denominator form)**: if `0 ≤ m`, `0 ≤ M`, `0 ≤ c i`, and
`m * b k ≤ a k ≤ M * b k` for all `k`, then
$4 M m \left(\sum_i c_i a_i^2\right)\left(\sum_i c_i b_i^2\right) \le
(M + m)^2 \left(\sum_i c_i a_i b_i\right)^2$. -/
theorem cassels_inequality_mul {a b c : ι → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hbound : ∀ k, m * b k ≤ a k ∧ a k ≤ M * b k) (hc : ∀ i, 0 ≤ c i) :
    4 * M * m * ((∑ i : ι, c i * a i ^ 2) * (∑ i : ι, c i * b i ^ 2)) ≤
      (M + m) ^ 2 * (∑ i : ι, c i * a i * b i) ^ 2 := by
  set X : ℝ := ∑ i : ι, c i * a i ^ 2
  set Y : ℝ := ∑ i : ι, c i * b i ^ 2
  set Z : ℝ := ∑ i : ι, c i * a i * b i
  have hpt : ∀ i : ι, c i * a i ^ 2 + M * m * (c i * b i ^ 2) ≤ (M + m) * (c i * a i * b i) := by
    intro i
    have hprod : 0 ≤ c i * ((a i - m * b i) * (M * b i - a i)) :=
      mul_nonneg (hc i) (mul_nonneg (sub_nonneg.mpr (hbound i).1) (sub_nonneg.mpr (hbound i).2))
    linarith
  have hlinear : X + M * m * Y ≤ (M + m) * Z := by
    calc X + M * m * Y
        = ∑ i : ι, (c i * a i ^ 2 + M * m * (c i * b i ^ 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i : ι, (M + m) * (c i * a i * b i) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (M + m) * Z := (Finset.mul_sum _ _ _).symm
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have hXY_nonneg : 0 ≤ X + M * m * Y := add_nonneg hX (mul_nonneg (mul_nonneg hM hm) hY)
  have hsq : (X + M * m * Y) ^ 2 ≤ ((M + m) * Z) ^ 2 := pow_le_pow_left₀ hXY_nonneg hlinear 2
  nlinarith [sq_nonneg (X - M * m * Y), hsq]

/-- **Cassels' inequality**: for positive real sequences `a` and `b` satisfying
`0 < m ≤ a k / b k ≤ M` for all `k` and nonnegative weights `c` with at least one `c i > 0`,
$\frac{(\sum_i c_i a_i^2)(\sum_i c_i b_i^2)}{(\sum_i c_i a_i b_i)^2} \le
\frac{(M + m)^2}{4 M m}$. -/
theorem cassels_inequality {a b c : ι → ℝ} {m M : ℝ} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hm : 0 < m) (hbound : ∀ k, m ≤ a k / b k ∧ a k / b k ≤ M) (hc : ∀ i, 0 ≤ c i)
    (hc_pos : ∃ i, 0 < c i) :
    ((∑ i : ι, c i * a i ^ 2) * (∑ i : ι, c i * b i ^ 2)) / (∑ i : ι, c i * a i * b i) ^ 2 ≤
      (M + m) ^ 2 / (4 * M * m) := by
  obtain ⟨i₀, hi₀⟩ := hc_pos
  have hM_pos : 0 < M := hm.trans_le ((hbound i₀).1.trans (hbound i₀).2)
  have hbound_mul : ∀ k, m * b k ≤ a k ∧ a k ≤ M * b k := fun k ↦
    ⟨(le_div_iff₀ (hb k)).mp (hbound k).1, (div_le_iff₀ (hb k)).mp (hbound k).2⟩
  have hZ_pos : 0 < ∑ i : ι, c i * a i * b i := by
    refine lt_of_lt_of_le (mul_pos (mul_pos hi₀ (ha i₀)) (hb i₀)) ?_
    exact Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (mul_nonneg (hc i) (ha i).le) (hb i).le) (Finset.mem_univ i₀)
  rw [div_le_div_iff₀ (pow_pos hZ_pos 2) (by positivity)]
  linarith [cassels_inequality_mul hm.le hM_pos.le hbound_mul hc]

end General

section UnitWeights

/-- **Cassels' inequality for unit-sum weights** on a positive antitone sequence `lam : Fin N → ℝ`
(`N ≠ 0`): if `0 ≤ c i` and `∑ i, c i = 1`, then
$\frac{\sum_i c_i \lambda_i^2}{(\sum_i c_i \lambda_i)^2} \le
\frac{(\lambda_0 + \lambda_{N-1})^2}{4 \lambda_0 \lambda_{N-1}}$. -/
theorem cassels_inequality_unit_weights {N : ℕ} [NeZero N] {lam c : Fin N → ℝ}
    (hlam_anti : Antitone lam) (hlam_pos : 0 < lam ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
    (hc_nonneg : ∀ i, 0 ≤ c i) (hc_sum : ∑ i, c i = 1) :
    (∑ i : Fin N, c i * lam i ^ 2) / (∑ i : Fin N, c i * lam i) ^ 2 ≤
      (lam ⟨0, NeZero.pos N⟩ + lam ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) ^ 2 /
        (4 * lam ⟨0, NeZero.pos N⟩ * lam ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) := by
  set i_max : Fin N := ⟨0, NeZero.pos N⟩
  set i_min : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hle_min : ∀ k : Fin N, lam i_min ≤ lam k := fun k ↦
    hlam_anti (by rw [Fin.le_def]; have := k.2; dsimp [i_min]; omega)
  have hle_max : ∀ k : Fin N, lam k ≤ lam i_max := fun k ↦ hlam_anti (Fin.zero_le k)
  have hc_pos : ∃ i : Fin N, 0 < c i := by
    by_contra! hall
    have hzero : ∑ i : Fin N, c i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hc_nonneg i)
    linarith
  have hcass := cassels_inequality (a := lam) (b := fun _ ↦ (1 : ℝ)) (c := c)
    (m := lam i_min) (M := lam i_max)
    (fun k ↦ hlam_pos.trans_le (hle_min k)) (fun _ ↦ one_pos) hlam_pos
    (fun k ↦ by simpa only [div_one] using ⟨hle_min k, hle_max k⟩) hc_nonneg hc_pos
  simp only [one_pow, mul_one] at hcass
  rwa [hc_sum, mul_one] at hcass

end UnitWeights

end CasselsInequality

end Papers.arxiv_2205_12359
