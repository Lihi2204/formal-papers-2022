/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Merlini, Clément Henry, Davide
   Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli, "Laplacian Filtered Loop-Star
   Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient
   Algorithms", arXiv:2211.07704 (v1), https://arxiv.org/abs/2211.07704v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07704.Background

import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Standard Quasi-Helmholtz Projectors and Concrete 3D Surface-Mesh Benchmarks

This module formalizes the second half of Section II of
`arXiv:2211.07704v1` in Lean with standard axioms, together with concrete 3D surface-mesh
instantiations of `OrientedSurfaceMesh`:

1. **Standard quasi-Helmholtz projectors**:
   `starProjector`, `primalLoopHarmonicProjector`, `dualLoopProjector`,
   `dualStarHarmonicProjector`, and `harmonicProjector`, with Moore–Penrose range-projector
   reductions (`Σ * Σ⁺`, `Λ * Λ⁺`), symmetry, positive semidefiniteness, idempotency, mutual
   orthogonality, absorption (`P^Σ * Σ = Σ`, `ℙ^Λ * Λ = Λ`), the three-way discrete Helmholtz–Hodge
   decomposition, simply-connected complementarity, and
   equality of harmonic projector rank with `2 - χ(M.complex)`.
2. **Concrete 3D surface-mesh benchmarks**:
   - `tetrahedronMesh : OrientedSurfaceMesh 4 6 4` on `sphereTetrahedron`, verifying sphere
     simply-connectedness (`harmonicProjector = 0`, `Λ.rank = 3`, `Σ.rank = 3`) and exact `4 × 4`
     Walsh–Hadamard spectral diagonalization of `Σᵀ * Σ` with nonincreasing eigenvalues
     `![4, 4, 4, 0]`.
   - `octahedronMesh : OrientedSurfaceMesh 6 12 8` on the regular 3D octahedron (`χ = 2`), with
     explicit `8 × 8` Walsh–Hadamard orthogonal spectral diagonalization of `Σᵀ * Σ` yielding
     nonincreasing eigenvalues `![6, 4, 4, 4, 2, 2, 2, 0]` (`4` distinct eigenvalues
     `{6, 4, 2, 0}`).
   - `torusMesh : OrientedSurfaceMesh 7 21 14` on the 7-vertex Möbius–Császár polyhedral torus
     `torusK7` (`χ = 0`), proving `(harmonicProjector Σ Λ).rank = 2` (`2 N_H = 2`).

## Main declarations

- `Papers.arxiv_2211_07704.starProjector`,
  `Papers.arxiv_2211_07704.primalLoopHarmonicProjector`,
  `Papers.arxiv_2211_07704.dualLoopProjector`,
  `Papers.arxiv_2211_07704.dualStarHarmonicProjector`,
  `Papers.arxiv_2211_07704.harmonicProjector`.
- `Papers.arxiv_2211_07704.discreteHelmholtz_decomposition_eq`,
  `Papers.arxiv_2211_07704.exists_discreteHelmholtz_decomposition`,
  `Papers.arxiv_2211_07704.rank_loop_add_rank_star_add_rank_harmonic_of_ortho`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.rank_harmonicProjector_eq_two_sub_eulerChar`,
  `Papers.arxiv_2211_07704.OrientedSurfaceMesh.harmonicProjector_eq_zero_of_isSphereTriangulation`
- `Papers.arxiv_2211_07704.tetrahedronMesh`,
  `Papers.arxiv_2211_07704.tetrahedronDualEigenvalues`,
  `Papers.arxiv_2211_07704.octahedronMesh`,
  `Papers.arxiv_2211_07704.octahedronDualEigenvalues`, `Papers.arxiv_2211_07704.torusMesh`.

## Source correspondence

- `\label{sec:background}` (`LapFiltersTAP.tex`, lines 616–683):
  - `\label{eq:discreteHdecomposition}`: `discreteHelmholtz_decomposition_eq`,
    `exists_discreteHelmholtz_decomposition`.
  - `\label{eq:sigmaprojdef}` and `\label{eq:lambdaprojdef}`: `starProjector`,
    `primalLoopHarmonicProjector`, `dualLoopProjector`, `dualStarHarmonicProjector`,
    `harmonicProjector`, `harmonicProjector_eq_zero_of_isSphereTriangulation`.
  - Multi-connected surface harmonic subspace (`2 N_H` harmonic basis functions):
    `OrientedSurfaceMesh.rank_harmonicProjector_eq_two_sub_eulerChar`,
    `rank_harmonicProjector_torusMesh`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07704

/-! ### 1. Standard quasi-Helmholtz projectors and discrete Helmholtz–Hodge decomposition -/

section QuasiHelmholtzProjectors

variable {N N_S N_L : ℕ}

/-- Standard Star projector $\mathbf{P}^{\Sigma} = \mathbf{\Sigma} (\mathbf{\Sigma}^\mathrm{T}
\mathbf{\Sigma})^+ \mathbf{\Sigma}^\mathrm{T}$. -/
noncomputable def starProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Smat * (Smatᵀ * Smat).pinv * Smatᵀ

theorem starProjector_def (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starProjector Smat = Smat * (Smatᵀ * Smat).pinv * Smatᵀ := by rfl

/-- Reduction of `starProjector` to the Moore–Penrose range projector `Σ * Σ⁺`. -/
theorem starProjector_eq_mul_pinv (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starProjector Smat = Smat * Smat.pinv := by
  simpa only [starProjector_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose Smat

/-- Primal Loop-plus-Harmonic projector
$\mathbf{P}^{\Lambda H} = \mathbf{I} - \mathbf{P}^{\Sigma}$. -/
noncomputable def primalLoopHarmonicProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - starProjector Smat

theorem primalLoopHarmonicProjector_def (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    primalLoopHarmonicProjector Smat = 1 - starProjector Smat := by rfl

/-- Dual Loop projector $\mathbb{P}^{\Lambda} = \mathbf{\Lambda} (\mathbf{\Lambda}^\mathrm{T}
\mathbf{\Lambda})^+ \mathbf{\Lambda}^\mathrm{T}$. -/
noncomputable def dualLoopProjector (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Lmat * (Lmatᵀ * Lmat).pinv * Lmatᵀ

theorem dualLoopProjector_def (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualLoopProjector Lmat = Lmat * (Lmatᵀ * Lmat).pinv * Lmatᵀ := by rfl

/-- Reduction of `dualLoopProjector` to the Moore–Penrose range projector `Λ * Λ⁺`. -/
theorem dualLoopProjector_eq_mul_pinv (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualLoopProjector Lmat = Lmat * Lmat.pinv := by
  simpa only [dualLoopProjector_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose Lmat

/-- Dual Star-plus-Harmonic projector
$\mathbb{P}^{\Sigma H} = \mathbf{I} - \mathbb{P}^{\Lambda}$. -/
noncomputable def dualStarHarmonicProjector (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - dualLoopProjector Lmat

theorem dualStarHarmonicProjector_def (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualStarHarmonicProjector Lmat = 1 - dualLoopProjector Lmat := by rfl

/-- Global Harmonic projector $\mathbf{I} - \mathbf{P}^{\Sigma} - \mathbb{P}^{\Lambda}$ onto the
discrete harmonic subspace $\mathcal{H} = \ker(\mathbf{\Sigma}^\mathrm{T}) \cap
\ker(\mathbf{\Lambda}^\mathrm{T})$. -/
noncomputable def harmonicProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - starProjector Smat - dualLoopProjector Lmat

theorem harmonicProjector_def (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    harmonicProjector Smat Lmat = 1 - starProjector Smat - dualLoopProjector Lmat := by rfl

/-- Symmetry of `starProjector`: `(P^Σ)ᵀ = P^Σ`. -/
@[simp]
theorem starProjector_transpose (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    (starProjector Smat)ᵀ = starProjector Smat := by
  rw [starProjector_eq_mul_pinv, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_mul_pinv Smat).eq

/-- Idempotency of `starProjector`: `P^Σ * P^Σ = P^Σ`. -/
@[simp, grind =]
theorem starProjector_mul_self (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starProjector Smat * starProjector Smat = starProjector Smat := by
  rw [starProjector_eq_mul_pinv, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- Positive semidefiniteness of `starProjector`. -/
theorem starProjector_posSemidef (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    (starProjector Smat).PosSemidef := by
  have heq : (starProjector Smat)ᴴ * starProjector Smat = starProjector Smat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, starProjector_transpose,
      starProjector_mul_self]
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (starProjector Smat)

/-- Absorption of `Σ` by `starProjector`: `P^Σ * Σ = Σ`. -/
@[simp, grind =]
theorem starProjector_mul_star (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starProjector Smat * Smat = Smat := by
  rw [starProjector_eq_mul_pinv, Matrix.mul_pinv_mul_self]

/-- Left absorption of `Σᵀ` by `starProjector`: `Σᵀ * P^Σ = Σᵀ`. -/
@[simp, grind =]
theorem star_transpose_mul_starProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    Smatᵀ * starProjector Smat = Smatᵀ := by
  rw [← starProjector_transpose Smat, ← Matrix.transpose_mul, starProjector_mul_star]

/-- Exact rank of `starProjector`: `(starProjector Smat).rank = Smat.rank`. -/
@[simp, grind =]
theorem rank_starProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    (starProjector Smat).rank = Smat.rank := by
  rw [starProjector_eq_mul_pinv]
  exact (Matrix.isReflexiveInverse_pinv Smat).isInnerInverse.rank_mul_left

/-- Symmetry of `primalLoopHarmonicProjector`: `(P^{ΛH})ᵀ = P^{ΛH}`. -/
@[simp]
theorem primalLoopHarmonicProjector_transpose (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    (primalLoopHarmonicProjector Smat)ᵀ = primalLoopHarmonicProjector Smat := by
  rw [primalLoopHarmonicProjector_def, Matrix.transpose_sub, Matrix.transpose_one,
    starProjector_transpose]

/-- Idempotency of `primalLoopHarmonicProjector`: `P^{ΛH} * P^{ΛH} = P^{ΛH}`. -/
@[simp, grind =]
theorem primalLoopHarmonicProjector_mul_self (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    primalLoopHarmonicProjector Smat * primalLoopHarmonicProjector Smat =
      primalLoopHarmonicProjector Smat := by
  rw [primalLoopHarmonicProjector_def]
  noncomm_ring [starProjector_mul_self Smat]

/-- Mutual orthogonality `P^Σ * P^{ΛH} = 0`. -/
@[simp, grind =]
theorem starProjector_mul_primalLoopHarmonicProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starProjector Smat * primalLoopHarmonicProjector Smat = 0 := by
  rw [primalLoopHarmonicProjector_def, mul_sub, Matrix.mul_one, starProjector_mul_self, sub_self]

/-- Mutual orthogonality `P^{ΛH} * P^Σ = 0`. -/
@[simp, grind =]
theorem primalLoopHarmonicProjector_mul_starProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    primalLoopHarmonicProjector Smat * starProjector Smat = 0 := by
  rw [primalLoopHarmonicProjector_def, sub_mul, Matrix.one_mul, starProjector_mul_self, sub_self]

/-- Annihilation of `Σ` by `primalLoopHarmonicProjector`: `P^{ΛH} * Σ = 0`. -/
@[simp, grind =]
theorem primalLoopHarmonicProjector_mul_star (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    primalLoopHarmonicProjector Smat * Smat = 0 := by
  rw [primalLoopHarmonicProjector_def, Matrix.sub_mul, Matrix.one_mul,
    starProjector_mul_star, sub_self]

/-- Divergence-free property of `primalLoopHarmonicProjector`: `Σᵀ * P^{ΛH} = 0`. -/
@[simp, grind =]
theorem star_transpose_mul_primalLoopHarmonicProjector (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    Smatᵀ * primalLoopHarmonicProjector Smat = 0 := by
  rw [primalLoopHarmonicProjector_def, Matrix.mul_sub, Matrix.mul_one,
    star_transpose_mul_starProjector, sub_self]

/-- Symmetry of `dualLoopProjector`: `(ℙ^Λ)ᵀ = ℙ^Λ`. -/
@[simp]
theorem dualLoopProjector_transpose (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    (dualLoopProjector Lmat)ᵀ = dualLoopProjector Lmat :=
  starProjector_transpose Lmat

/-- Idempotency of `dualLoopProjector`: `ℙ^Λ * ℙ^Λ = ℙ^Λ`. -/
@[simp, grind =]
theorem dualLoopProjector_mul_self (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualLoopProjector Lmat * dualLoopProjector Lmat = dualLoopProjector Lmat :=
  starProjector_mul_self Lmat

/-- Positive semidefiniteness of `dualLoopProjector`. -/
theorem dualLoopProjector_posSemidef (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    (dualLoopProjector Lmat).PosSemidef :=
  starProjector_posSemidef Lmat

/-- Absorption of `Λ` by `dualLoopProjector`: `ℙ^Λ * Λ = Λ`. -/
@[simp, grind =]
theorem dualLoopProjector_mul_loop (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualLoopProjector Lmat * Lmat = Lmat :=
  starProjector_mul_star Lmat

/-- Left absorption of `Λᵀ` by `dualLoopProjector`: `Λᵀ * ℙ^Λ = Λᵀ`. -/
@[simp, grind =]
theorem loop_transpose_mul_dualLoopProjector (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    Lmatᵀ * dualLoopProjector Lmat = Lmatᵀ :=
  star_transpose_mul_starProjector Lmat

/-- Exact rank of `dualLoopProjector`: `(dualLoopProjector Lmat).rank = Lmat.rank`. -/
@[simp, grind =]
theorem rank_dualLoopProjector (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    (dualLoopProjector Lmat).rank = Lmat.rank :=
  rank_starProjector Lmat

/-- Symmetry of `dualStarHarmonicProjector`: `(ℙ^{ΣH})ᵀ = ℙ^{ΣH}`. -/
@[simp]
theorem dualStarHarmonicProjector_transpose (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    (dualStarHarmonicProjector Lmat)ᵀ = dualStarHarmonicProjector Lmat :=
  primalLoopHarmonicProjector_transpose Lmat

/-- Idempotency of `dualStarHarmonicProjector`: `ℙ^{ΣH} * ℙ^{ΣH} = ℙ^{ΣH}`. -/
@[simp, grind =]
theorem dualStarHarmonicProjector_mul_self (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualStarHarmonicProjector Lmat * dualStarHarmonicProjector Lmat =
      dualStarHarmonicProjector Lmat :=
  primalLoopHarmonicProjector_mul_self Lmat

/-- Annihilation of `Λ` by `dualStarHarmonicProjector`: `ℙ^{ΣH} * Λ = 0`. -/
@[simp, grind =]
theorem dualStarHarmonicProjector_mul_loop (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualStarHarmonicProjector Lmat * Lmat = 0 :=
  primalLoopHarmonicProjector_mul_star Lmat

/-- Curl-free property of `dualStarHarmonicProjector`: `Λᵀ * ℙ^{ΣH} = 0`. -/
@[simp, grind =]
theorem loop_transpose_mul_dualStarHarmonicProjector (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    Lmatᵀ * dualStarHarmonicProjector Lmat = 0 :=
  star_transpose_mul_primalLoopHarmonicProjector Lmat

section OrthogonalLoopStar

variable {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}

/-- Cross-annihilation `P^Σ * Λ = 0` from `Σᵀ * Λ = 0`. -/
theorem starProjector_mul_loop_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    starProjector Smat * Lmat = 0 := by
  rw [starProjector_def, Matrix.mul_assoc, hortho, Matrix.mul_zero]

/-- Cross-annihilation `ℙ^Λ * Σ = 0` from `Σᵀ * Λ = 0`. -/
theorem dualLoopProjector_mul_star_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    dualLoopProjector Lmat * Smat = 0 := by
  have h' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  rw [dualLoopProjector_def, Matrix.mul_assoc, h', Matrix.mul_zero]

/-- Mutual orthogonality `P^Σ * ℙ^Λ = 0` of Star and Loop projectors under `Σᵀ * Λ = 0`. -/
theorem starProjector_mul_dualLoopProjector_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    starProjector Smat * dualLoopProjector Lmat = 0 := by
  rw [dualLoopProjector_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    starProjector_mul_loop_of_ortho hortho, Matrix.zero_mul, Matrix.zero_mul]

/-- Mutual orthogonality `ℙ^Λ * P^Σ = 0` of Loop and Star projectors under `Σᵀ * Λ = 0`. -/
theorem dualLoopProjector_mul_starProjector_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    dualLoopProjector Lmat * starProjector Smat = 0 := by
  rw [starProjector_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    dualLoopProjector_mul_star_of_ortho hortho, Matrix.zero_mul, Matrix.zero_mul]

/-- Absorption of `Λ` by `primalLoopHarmonicProjector`: `P^{ΛH} * Λ = Λ` under `Σᵀ * Λ = 0`. -/
theorem primalLoopHarmonicProjector_mul_loop_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    primalLoopHarmonicProjector Smat * Lmat = Lmat := by
  rw [primalLoopHarmonicProjector_def, Matrix.sub_mul, Matrix.one_mul,
    starProjector_mul_loop_of_ortho hortho, sub_zero]

/-- Absorption of `Σ` by `dualStarHarmonicProjector`: `ℙ^{ΣH} * Σ = Σ` under `Σᵀ * Λ = 0`. -/
theorem dualStarHarmonicProjector_mul_star_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    dualStarHarmonicProjector Lmat * Smat = Smat := by
  rw [dualStarHarmonicProjector_def, Matrix.sub_mul, Matrix.one_mul,
    dualLoopProjector_mul_star_of_ortho hortho, sub_zero]

/-- Factorization `harmonicProjector Σ Λ = P^{ΛH} * ℙ^{ΣH}` under `Σᵀ * Λ = 0`. -/
theorem harmonicProjector_eq_mul_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    harmonicProjector Smat Lmat =
      primalLoopHarmonicProjector Smat * dualStarHarmonicProjector Lmat := by
  rw [harmonicProjector_def, primalLoopHarmonicProjector_def, dualStarHarmonicProjector_def]
  noncomm_ring [starProjector_mul_dualLoopProjector_of_ortho hortho]

/-- Symmetry of `harmonicProjector`. -/
@[simp]
theorem harmonicProjector_transpose :
    (harmonicProjector Smat Lmat)ᵀ = harmonicProjector Smat Lmat := by
  rw [harmonicProjector_def, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one,
    starProjector_transpose, dualLoopProjector_transpose]

/-- Idempotency of `harmonicProjector` under `Σᵀ * Λ = 0`. -/
theorem harmonicProjector_mul_self_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    harmonicProjector Smat Lmat * harmonicProjector Smat Lmat = harmonicProjector Smat Lmat := by
  have h1 := starProjector_mul_dualLoopProjector_of_ortho hortho
  have h2 := dualLoopProjector_mul_starProjector_of_ortho hortho
  rw [harmonicProjector_def]
  noncomm_ring [starProjector_mul_self Smat, dualLoopProjector_mul_self Lmat, h1, h2]

/-- Positive semidefiniteness of `harmonicProjector` under `Σᵀ * Λ = 0`. -/
theorem harmonicProjector_posSemidef_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    (harmonicProjector Smat Lmat).PosSemidef := by
  have heq : (harmonicProjector Smat Lmat)ᴴ * harmonicProjector Smat Lmat =
      harmonicProjector Smat Lmat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, harmonicProjector_transpose,
      harmonicProjector_mul_self_of_ortho hortho]
  rw [← heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (harmonicProjector Smat Lmat)

/-- Divergence-free property `Σᵀ * P^H = 0` of `harmonicProjector` under `Σᵀ * Λ = 0`. -/
theorem star_transpose_mul_harmonicProjector_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    Smatᵀ * harmonicProjector Smat Lmat = 0 := by
  rw [harmonicProjector_eq_mul_of_ortho hortho, ← Matrix.mul_assoc,
    star_transpose_mul_primalLoopHarmonicProjector, Matrix.zero_mul]

/-- Curl-free property `Λᵀ * P^H = 0` of `harmonicProjector` under `Σᵀ * Λ = 0`. -/
theorem loop_transpose_mul_harmonicProjector_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    Lmatᵀ * harmonicProjector Smat Lmat = 0 := by
  have hsym : harmonicProjector Smat Lmat =
      dualStarHarmonicProjector Lmat * primalLoopHarmonicProjector Smat := by
    rw [← harmonicProjector_transpose, harmonicProjector_eq_mul_of_ortho hortho,
      Matrix.transpose_mul, dualStarHarmonicProjector_transpose,
      primalLoopHarmonicProjector_transpose]
  rw [hsym, ← Matrix.mul_assoc, loop_transpose_mul_dualStarHarmonicProjector, Matrix.zero_mul]

/-- Three-way discrete Helmholtz–Hodge decomposition identity:
every RWG coefficient vector `j : Fin N → ℝ` decomposes canonically into a Loop part
`ℙ^Λ *ᵥ j = Λ *ᵥ l`, a Star part `P^Σ *ᵥ j = Σ *ᵥ s`, and a Harmonic part `P^H *ᵥ j = h`. -/
theorem discreteHelmholtz_decomposition_eq (j : Fin N → ℝ) :
    j = dualLoopProjector Lmat *ᵥ j + starProjector Smat *ᵥ j +
      harmonicProjector Smat Lmat *ᵥ j := by
  have hsum : dualLoopProjector Lmat + starProjector Smat + harmonicProjector Smat Lmat = 1 := by
    rw [harmonicProjector_def]; ext a b; simp; ring
  have h := congrArg (· *ᵥ j) hsum
  rwa [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, eq_comm] at h

/-- Existence of Loop, Star, and Harmonic coefficient witnesses `(l, s, h)` satisfying
`j = Λ *ᵥ l + Σ *ᵥ s + h` with `Σᵀ *ᵥ h = 0` and `Λᵀ *ᵥ h = 0`. -/
theorem exists_discreteHelmholtz_decomposition (hortho : Smatᵀ * Lmat = 0) (j : Fin N → ℝ) :
    ∃ (l : Fin N_L → ℝ) (s : Fin N_S → ℝ) (h : Fin N → ℝ),
      j = Lmat *ᵥ l + Smat *ᵥ s + h ∧ Smatᵀ *ᵥ h = 0 ∧ Lmatᵀ *ᵥ h = 0 := by
  refine ⟨(Lmatᵀ * Lmat).pinv *ᵥ (Lmatᵀ *ᵥ j),
    (Smatᵀ * Smat).pinv *ᵥ (Smatᵀ *ᵥ j),
    harmonicProjector Smat Lmat *ᵥ j, ?_, ?_, ?_⟩
  · have hL : Lmat *ᵥ ((Lmatᵀ * Lmat).pinv *ᵥ (Lmatᵀ *ᵥ j)) = dualLoopProjector Lmat *ᵥ j := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dualLoopProjector_def]
    have hS : Smat *ᵥ ((Smatᵀ * Smat).pinv *ᵥ (Smatᵀ *ᵥ j)) = starProjector Smat *ᵥ j := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← starProjector_def]
    rw [hL, hS, ← discreteHelmholtz_decomposition_eq j]
  · rw [Matrix.mulVec_mulVec, star_transpose_mul_harmonicProjector_of_ortho hortho,
      Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, loop_transpose_mul_harmonicProjector_of_ortho hortho,
      Matrix.zero_mulVec]

/-- Rank additivity for mutually orthogonal idempotent matrices over `ℝ`. -/
private lemma rank_add_of_idempotent_ortho {P Q : Matrix (Fin N) (Fin N) ℝ}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    (P + Q).rank = P.rank + Q.rank := by
  have hle : LinearMap.range (P + Q).mulVecLin ≤
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hge : LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin ≤
      LinearMap.range (P + Q).mulVecLin := by
    rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨P *ᵥ x, ?_⟩
      change (P + Q) *ᵥ (P *ᵥ x) = P *ᵥ x
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP, hQP,
        Matrix.zero_mulVec, add_zero]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Q *ᵥ x, ?_⟩
      change (P + Q) *ᵥ (Q *ᵥ x) = Q *ᵥ x
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPQ, hQ,
        Matrix.zero_mulVec, zero_add]
  have hdisj : Disjoint (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    have hvP : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hP]
    have hvQ : P *ᵥ (Q *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
    change Q *ᵥ y = P *ᵥ x at hy
    change P *ᵥ x = 0
    rw [← hvP, ← hy, hvQ]
  change Module.finrank ℝ (LinearMap.range (P + Q).mulVecLin) =
    Module.finrank ℝ (LinearMap.range P.mulVecLin) +
      Module.finrank ℝ (LinearMap.range Q.mulVecLin)
  rw [le_antisymm hle hge]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
  exact hmod

/-- Three-way rank decomposition `Λ.rank + Σ.rank + (harmonicProjector Σ Λ).rank = N` under
`Σᵀ * Λ = 0`. -/
theorem rank_loop_add_rank_star_add_rank_harmonic_of_ortho (hortho : Smatᵀ * Lmat = 0) :
    Lmat.rank + Smat.rank + (harmonicProjector Smat Lmat).rank = N := by
  let PL := dualLoopProjector Lmat
  let PS := starProjector Smat
  let PH := harmonicProjector Smat Lmat
  have hLS := rank_add_of_idempotent_ortho (dualLoopProjector_mul_self Lmat)
    (starProjector_mul_self Smat) (dualLoopProjector_mul_starProjector_of_ortho hortho)
    (starProjector_mul_dualLoopProjector_of_ortho hortho)
  have hLSH_idem : (PL + PS) * (PL + PS) = PL + PS := by
    dsimp [PL, PS]
    noncomm_ring [dualLoopProjector_mul_self Lmat, starProjector_mul_self Smat,
      dualLoopProjector_mul_starProjector_of_ortho hortho,
      starProjector_mul_dualLoopProjector_of_ortho hortho]
  have hPH_right : (PL + PS) * PH = 0 := by
    dsimp [PL, PS, PH]; rw [harmonicProjector_def]
    noncomm_ring [dualLoopProjector_mul_self Lmat, starProjector_mul_self Smat,
      dualLoopProjector_mul_starProjector_of_ortho hortho,
      starProjector_mul_dualLoopProjector_of_ortho hortho]
  have hPH_left : PH * (PL + PS) = 0 := by
    dsimp [PL, PS, PH]; rw [harmonicProjector_def]
    noncomm_ring [dualLoopProjector_mul_self Lmat, starProjector_mul_self Smat,
      dualLoopProjector_mul_starProjector_of_ortho hortho,
      starProjector_mul_dualLoopProjector_of_ortho hortho]
  have hsum1 : PL + PS + PH = 1 := by
    dsimp [PL, PS, PH]; rw [harmonicProjector_def]; ext i j; simp; ring
  have htot := rank_add_of_idempotent_ortho hLSH_idem
    (harmonicProjector_mul_self_of_ortho hortho) hPH_right hPH_left
  rw [hsum1, Matrix.rank_one, Fintype.card_fin, hLS, rank_dualLoopProjector,
    rank_starProjector] at htot
  exact htot.symm

/-- Simply-connected (zero-harmonic) identity: when `Λ.rank + Σ.rank = N` and `Σᵀ * Λ = 0`, the
harmonic projector vanishes (`harmonicProjector Σ Λ = 0`) and `P^{ΛH} = ℙ^Λ`, `ℙ^{ΣH} = P^Σ`. -/
theorem harmonicProjector_eq_zero_of_rank_sum (hortho : Smatᵀ * Lmat = 0)
    (hrank : Lmat.rank + Smat.rank = N) :
    harmonicProjector Smat Lmat = 0 ∧
      primalLoopHarmonicProjector Smat = dualLoopProjector Lmat ∧
      dualStarHarmonicProjector Lmat = starProjector Smat := by
  have h0rank : (harmonicProjector Smat Lmat).rank = 0 := by
    have := rank_loop_add_rank_star_add_rank_harmonic_of_ortho hortho; omega
  have hPH0 : harmonicProjector Smat Lmat = 0 := by
    have hbot : LinearMap.range (harmonicProjector Smat Lmat).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0rank
    ext i j
    have hmem : (harmonicProjector Smat Lmat).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ _) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    have hv : (harmonicProjector Smat Lmat) *ᵥ Pi.single j 1 = 0 :=
      (Submodule.mem_bot ℝ).mp hmem
    have hi := congrFun hv i
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hi
    exact hi
  refine ⟨hPH0, ?_, ?_⟩
  · rw [harmonicProjector_def, sub_eq_zero] at hPH0
    rwa [← primalLoopHarmonicProjector_def] at hPH0
  · rw [harmonicProjector_def, sub_eq_zero] at hPH0
    rw [dualStarHarmonicProjector_def, ← hPH0, sub_sub_cancel]

end OrthogonalLoopStar

/-- On any `OrientedSurfaceMesh`, the rank of `harmonicProjector M.starMatrix M.loopMatrix` equals
`2 - χ(M.complex)` (twice the topological genus $2 N_H$). -/
theorem OrientedSurfaceMesh.rank_harmonicProjector_eq_two_sub_eulerChar
    (M : OrientedSurfaceMesh N_L N N_S) :
    ((harmonicProjector M.starMatrix M.loopMatrix).rank : ℤ) = 2 - M.complex.eulerChar := by
  have h1 := rank_loop_add_rank_star_add_rank_harmonic_of_ortho
    M.starMatrix_transpose_mul_loopMatrix
  have h2 := M.intCast_rank_loopMatrix_add_rank_starMatrix
  omega

/-- On a sphere triangulation (`M.complex.IsSphereTriangulation`), the primal and dual Loop/Star
projectors coincide (`P^{ΛH} = ℙ^Λ`, `ℙ^{ΣH} = P^Σ`, and `harmonicProjector = 0`). -/
theorem OrientedSurfaceMesh.harmonicProjector_eq_zero_of_isSphereTriangulation
    (M : OrientedSurfaceMesh N_L N N_S) (hsphere : M.complex.IsSphereTriangulation) :
    harmonicProjector M.starMatrix M.loopMatrix = 0 ∧
      primalLoopHarmonicProjector M.starMatrix = dualLoopProjector M.loopMatrix ∧
      dualStarHarmonicProjector M.loopMatrix = starProjector M.starMatrix :=
  harmonicProjector_eq_zero_of_rank_sum M.starMatrix_transpose_mul_loopMatrix
    (M.rank_loopMatrix_add_rank_starMatrix_eq hsphere)

end QuasiHelmholtzProjectors

/-! ### 2. Concrete 3D surface-mesh benchmarks: tetrahedron, octahedron, and Császár torus -/

section ConcreteSurfaceMeshes

private def triFin {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

private def listTris {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  (L.map triFin).toFinset

private def triHas {n : ℕ} (t : Fin n × Fin n × Fin n) (v : Fin n) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2

private def hasEdge {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (u w : Fin n) : Bool :=
  u != w && L.any fun t ↦ triHas t u && triHas t w

private def hasTri {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (v u w : Fin n) : Bool :=
  u != w && v != u && v != w && L.any fun t ↦ triHas t v && triHas t u && triHas t w

private def degB {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ((List.finRange n).filter (adj u)).length

private def chainP {α : Type*} : List α → List (α × α)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: chainP (b :: r)

private lemma mem_triFin_iff_triHas {n : ℕ} {t : Fin n × Fin n × Fin n} {v : Fin n} :
    v ∈ triFin t ↔ triHas t v = true := by simp [triFin, triHas, or_assoc]

private lemma cover_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (h : (List.finRange n).all (fun v ↦ L.any (fun t ↦ triHas t v)) = true) :
    ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t := fun v ↦ by
  obtain ⟨t, htL, htv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v))
  exact ⟨triFin t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩),
    mem_triFin_iff_triHas.mpr htv⟩

private lemma reachable_of_chainP {α : Type*} {G : SimpleGraph α} :
    ∀ {xs : List α}, (∀ p ∈ chainP xs, G.Adj p.1 p.2) → ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [chainP])).reachable
    have ih := reachable_of_chainP (xs := b :: r) (fun p hp ↦ hch p (by simp [chainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma card_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma sorted_card3 {n : ℕ} {t : Fin n × Fin n × Fin n}
    (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) : (triFin t).card = 3 :=
  card_triple h.1.ne (h.1.trans h.2).ne h.2.ne

private lemma pair_mem_ofList_iff {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) {u w : Fin n} (huw : u ≠ w) :
    ({u, w} : Finset (Fin n)) ∈ AbstractSimplicialComplex.ofTriangles (listTris L) hcover ↔
      hasEdge L u w = true := by
  rw [AbstractSimplicialComplex.mem_ofTriangles_iff]
  simp only [hasEdge, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
    true_and, listTris, List.mem_toFinset, List.mem_map, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  exact ⟨fun ⟨_, ⟨t, htL, rfl⟩, hu, hw⟩ ↦
      ⟨huw, t, htL, mem_triFin_iff_triHas.mp hu, mem_triFin_iff_triHas.mp hw⟩,
    fun ⟨_, t, htL, hu, hw⟩ ↦
      ⟨triFin t, ⟨t, htL, rfl⟩, mem_triFin_iff_triHas.mpr hu, mem_triFin_iff_triHas.mpr hw⟩⟩

private lemma triple_mem_ofList {n : ℕ} (L : List (Fin n × Fin n × Fin n))
    (hcover : ∀ v : Fin n, ∃ t ∈ listTris L, v ∈ t) {a b c : Fin n}
    (h : L.any (fun t ↦ triHas t a && triHas t b && triHas t c) = true) :
    ({a, b, c} : Finset (Fin n)) ∈ AbstractSimplicialComplex.ofTriangles (listTris L) hcover := by
  obtain ⟨t, htL, habc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at habc
  refine AbstractSimplicialComplex.mem_ofTriangles_iff.mpr
    ⟨Finset.insert_nonempty _ _, triFin t,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htL, rfl⟩), ?_⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_triFin_iff_triHas]
  exact ⟨habc.1.1, habc.1.2, habc.2⟩

private lemma edge_surj_ofList {N_L N : ℕ} (L : List (Fin N_L × Fin N_L × Fin N_L))
    (hcover : ∀ v : Fin N_L, ∃ t ∈ listTris L, v ∈ t) (ep em : Fin N → Fin N_L)
    (hchk : (List.finRange N_L).all (fun u ↦ (List.finRange N_L).all fun w ↦
      !hasEdge L u w || (List.finRange N).any fun m ↦
        decide (({ep m, em m} : Finset (Fin N_L)) = {u, w})) = true) :
    ∀ e ∈ AbstractSimplicialComplex.ofTriangles (listTris L) hcover, e.card = 2 →
      ∃ m : Fin N, ({ep m, em m} : Finset (Fin N_L)) = e := by
  intro e he hc
  obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc
  have hedge := (pair_mem_ofList_iff L hcover huw).mp he
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk u (List.mem_finRange u)) w
    (List.mem_finRange w)
  simp only [hedge, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨m, -, hm⟩ := h1
  exact ⟨m, hm⟩

private lemma cell_surj_ofList {N_L N_S : ℕ} (L : List (Fin N_L × Fin N_L × Fin N_L))
    (hcover : ∀ v : Fin N_L, ∃ t ∈ listTris L, v ∈ t)
    (hsort : L.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true)
    (cv : Fin N_S → Fin 3 → Fin N_L)
    (hchk : L.all (fun t ↦ (List.finRange N_S).any fun p ↦
      decide (({cv p 0, cv p 1, cv p 2} : Finset (Fin N_L)) = triFin t)) = true) :
    ∀ s ∈ AbstractSimplicialComplex.ofTriangles (listTris L) hcover, s.card = 3 →
      ∃ p : Fin N_S, ({cv p 0, cv p 1, cv p 2} : Finset (Fin N_L)) = s := by
  have hs : ∀ t ∈ L, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp hsort t ht)
  intro s hmem hc
  obtain ⟨_, _, hs', hsub⟩ := AbstractSimplicialComplex.mem_ofTriangles_iff.mp hmem
  obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, sorted_card3 (hs t htL)])
  have hp := List.all_eq_true.mp hchk t htL
  simp only [List.any_eq_true, decide_eq_true_eq] at hp
  obtain ⟨p, -, hp'⟩ := hp
  exact ⟨p, hp'.trans heq.symm⟩

private lemma gramDet_pos_of_int {N_L N_S : ℕ} (vp : Fin N_L → Fin 3 → ℤ)
    (cv : Fin N_S → Fin 3 → Fin N_L)
    (hchk : (List.finRange N_S).all (fun p ↦
      let r₀ := vp (cv p 0); let r₁ := vp (cv p 1); let r₂ := vp (cv p 2)
      decide (0 < ((r₁ 1 - r₀ 1) * (r₂ 2 - r₀ 2) - (r₁ 2 - r₀ 2) * (r₂ 1 - r₀ 1)) ^ 2 +
        ((r₁ 2 - r₀ 2) * (r₂ 0 - r₀ 0) - (r₁ 0 - r₀ 0) * (r₂ 2 - r₀ 2)) ^ 2 +
        ((r₁ 0 - r₀ 0) * (r₂ 1 - r₀ 1) - (r₁ 1 - r₀ 1) * (r₂ 0 - r₀ 0)) ^ 2)) = true)
    (p : Fin N_S) :
    0 < triangleGramDet3D
      (WithLp.toLp 2 fun d ↦ (vp (cv p 0) d : ℝ))
      (WithLp.toLp 2 fun d ↦ (vp (cv p 1) d : ℝ))
      (WithLp.toLp 2 fun d ↦ (vp (cv p 2) d : ℝ)) := by
  have hp := of_decide_eq_true (List.all_eq_true.mp hchk p (List.mem_finRange p))
  have hreal : (0 : ℝ) < ↑(((vp (cv p 1) 1 - vp (cv p 0) 1) * (vp (cv p 2) 2 - vp (cv p 0) 2) -
      (vp (cv p 1) 2 - vp (cv p 0) 2) * (vp (cv p 2) 1 - vp (cv p 0) 1)) ^ 2 +
    ((vp (cv p 1) 2 - vp (cv p 0) 2) * (vp (cv p 2) 0 - vp (cv p 0) 0) -
      (vp (cv p 1) 0 - vp (cv p 0) 0) * (vp (cv p 2) 2 - vp (cv p 0) 2)) ^ 2 +
    ((vp (cv p 1) 0 - vp (cv p 0) 0) * (vp (cv p 2) 1 - vp (cv p 0) 1) -
      (vp (cv p 1) 1 - vp (cv p 0) 1) * (vp (cv p 2) 0 - vp (cv p 0) 0)) ^ 2) :=
    Int.cast_pos.mpr hp
  rw [triangleGramDet3D_eq_sum_sq]
  push_cast at hreal
  simpa using hreal

/-! #### 2.1 Regular 3D tetrahedron (`N_L = 4`, `N = 6`, `N_S = 4`) -/

private def tetSphereList : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

private lemma sphereTetrahedron_eq_ofList :
    AbstractSimplicialComplex.sphereTetrahedron =
      AbstractSimplicialComplex.ofTriangles (listTris tetSphereList)
        (cover_ofList tetSphereList (by decide)) :=
  SetLike.ext fun σ ↦ by
    rw [AbstractSimplicialComplex.sphereTetrahedron_def,
      AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff,
      AbstractSimplicialComplex.mem_ofTriangles_iff]
    revert σ; decide

private def tetVertInt : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

private def tetCellVert : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- Explicit 3D regular tetrahedron `OrientedSurfaceMesh 4 6 4` with vertices at alternating cube
corners `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. -/
noncomputable def tetrahedronMesh : OrientedSurfaceMesh 4 6 4 where
  complex := AbstractSimplicialComplex.sphereTetrahedron
  isClosedSurface_complex :=
    (AbstractSimplicialComplex.isSphereTriangulation_iff.mp
      AbstractSimplicialComplex.isSphereTriangulation_sphereTetrahedron).1
  isOrientable_complex :=
    (AbstractSimplicialComplex.isSphereTriangulation_iff.mp
      AbstractSimplicialComplex.isSphereTriangulation_sphereTetrahedron).2.1
  edgePlusVertex := ![1, 2, 3, 2, 3, 3]
  edgeMinusVertex := ![0, 0, 0, 1, 1, 2]
  edgeVertex_ne := by decide
  edge_mem := by
    rw [sphereTetrahedron_eq_ofList]
    intro m; exact (pair_mem_ofList_iff tetSphereList _ (by revert m; decide)).mpr
      (by revert m; decide)
  edgeSimplex_injective := by decide
  edgeSimplex_surjective := by
    rw [sphereTetrahedron_eq_ofList]
    exact edge_surj_ofList tetSphereList _ _ _ (by decide)
  cellVertex := tetCellVert
  cellVertex_injective := by decide
  cell_mem := by
    rw [sphereTetrahedron_eq_ofList]
    intro p; exact triple_mem_ofList tetSphereList _ (by revert p; decide)
  cellSimplex_injective := by decide
  cellSimplex_surjective := by
    rw [sphereTetrahedron_eq_ofList]
    exact cell_surj_ofList tetSphereList _ (by decide) tetCellVert (by decide)
  edgePlusCell := ![2, 3, 1, 0, 2, 0]
  edgeMinusCell := ![3, 1, 2, 3, 0, 1]
  edgeCell_ne := by decide
  oppPlusVertex := ![3, 1, 2, 3, 0, 1]
  oppMinusVertex := ![2, 3, 1, 0, 2, 0]
  plusCell_compat := by decide
  minusCell_compat := by decide
  vertexPos := fun v ↦ WithLp.toLp 2 fun d ↦ (tetVertInt v d : ℝ)
  gramDet_pos := gramDet_pos_of_int tetVertInt tetCellVert (by decide)

/-- The regular 3D tetrahedron mesh has zero harmonic projector (`P^H = 0`) and complementary
Loop/Star projectors of ranks `3` and `3`. -/
theorem tetrahedronMesh_ranks_and_harmonic :
    tetrahedronMesh.loopMatrix.rank = 3 ∧
      tetrahedronMesh.starMatrix.rank = 3 ∧
      harmonicProjector tetrahedronMesh.starMatrix tetrahedronMesh.loopMatrix = 0 :=
  ⟨tetrahedronMesh.rank_loopMatrix, tetrahedronMesh.rank_starMatrix,
    (tetrahedronMesh.harmonicProjector_eq_zero_of_isSphereTriangulation
      AbstractSimplicialComplex.isSphereTriangulation_sphereTetrahedron).1⟩

/-! #### 2.2 Regular 3D octahedron (`N_L = 6`, `N = 12`, `N_S = 8`) and exact dual spectrum -/

private def octaList : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 2, 4), (1, 2, 4), (0, 3, 4), (1, 3, 4), (0, 2, 5), (1, 2, 5), (0, 3, 5), (1, 3, 5)]

/-- Underlying abstract simplicial complex of the regular 3D octahedron on `Fin 6`. -/
def octahedronComplex : AbstractSimplicialComplex (Fin 6) :=
  AbstractSimplicialComplex.ofTriangles
    {{0, 2, 4}, {1, 2, 4}, {0, 3, 4}, {1, 3, 4}, {0, 2, 5}, {1, 2, 5}, {0, 3, 5}, {1, 3, 5}}
    (fun v ↦ by fin_cases v <;> simp)

private lemma octahedronComplex_eq_ofList :
    octahedronComplex =
      AbstractSimplicialComplex.ofTriangles (listTris octaList)
        (cover_ofList octaList (by decide)) :=
  SetLike.ext fun σ ↦ by
    rw [octahedronComplex, AbstractSimplicialComplex.mem_ofTriangles_iff,
      AbstractSimplicialComplex.mem_ofTriangles_iff]
    exact and_congr_right fun _ ↦ by simp [listTris, triFin, octaList]

private lemma octa_link_cycle (v : Fin 6) : (octahedronComplex.vertexLink v).IsLinkCycle := by
  rw [octahedronComplex_eq_ofList]
  let K := AbstractSimplicialComplex.ofTriangles (listTris octaList)
    (cover_ofList octaList (by decide))
  have hs : ∀ t ∈ octaList, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
    of_decide_eq_true (List.all_eq_true.mp (by decide :
      octaList.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true) t ht)
  have hadj1 : ∀ u w : Fin 6, K.oneSkeleton.Adj u w ↔ hasEdge octaList u w = true := fun u w ↦ by
    rw [AbstractSimplicialComplex.oneSkeleton_adj]
    by_cases huw : u = w
    · subst huw; simp [hasEdge]
    · exact ⟨fun ⟨_, hm⟩ ↦ (pair_mem_ofList_iff octaList _ huw).mp hm,
        fun he ↦ ⟨huw, (pair_mem_ofList_iff octaList _ huw).mpr he⟩⟩
  have hpure : (K.vertexLink v).IsPure 1 :=
    PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ by
      obtain ⟨hρne, hvρ, hins⟩ := AbstractSimplicialComplex.mem_vertexLink_iff.mp hρ
      obtain ⟨_, s, hs', hsub⟩ := AbstractSimplicialComplex.mem_ofTriangles_iff.mp hins
      obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
      have hvt : v ∈ triFin t := hsub (Finset.mem_insert_self v ρ)
      have hsub' : ρ ⊆ (triFin t).erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
      exact ⟨(triFin t).erase v, AbstractSimplicialComplex.mem_vertexLink_iff.mpr
        ⟨hρne.mono hsub', Finset.notMem_erase _ _,
          AbstractSimplicialComplex.mem_ofTriangles_iff.mpr ⟨Finset.insert_nonempty v _, triFin t,
            hs', by rw [Finset.insert_erase hvt]⟩⟩, hsub',
        by rw [Finset.card_erase_of_mem hvt, sorted_card3 (hs t htL)]⟩
  have hV : ∀ u, u ∈ (K.vertexLink v).vertices ↔ hasEdge octaList v u = true :=
    fun u ↦ by rw [AbstractSimplicialComplex.mem_vertices_vertexLink_iff, hadj1]
  have hA : ∀ u w, (K.vertexLink v).oneSkeleton.Adj u w ↔ hasTri octaList v u w = true :=
    fun u w ↦ by
      rw [AbstractSimplicialComplex.oneSkeleton_vertexLink_adj_iff,
        AbstractSimplicialComplex.mem_ofTriangles_iff]
      simp only [hasTri, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Finset.insert_nonempty,
        true_and, listTris, List.mem_toFinset, List.mem_map, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨h1, h2, h3, _, ⟨t, htL, rfl⟩, hv, hu, hw⟩ ↦
          ⟨⟨⟨h1, h2⟩, h3⟩, t, htL, ⟨mem_triFin_iff_triHas.mp hv, mem_triFin_iff_triHas.mp hu⟩,
            mem_triFin_iff_triHas.mp hw⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, t, htL, ⟨hv, hu⟩, hw⟩ ↦
          ⟨h1, h2, h3, triFin t, ⟨t, htL, rfl⟩, mem_triFin_iff_triHas.mpr hv,
            mem_triFin_iff_triHas.mpr hu, mem_triFin_iff_triHas.mpr hw⟩⟩
  let cyc : Fin 6 → List (Fin 6) :=
    ![[2, 4, 3, 5], [2, 4, 3, 5], [0, 4, 1, 5], [0, 4, 1, 5], [0, 2, 1, 3], [0, 2, 1, 3]]
  have hchk : (List.finRange 6).all (fun w ↦
      (List.finRange 6).any (hasEdge octaList w) &&
      (List.finRange 6).all (fun u ↦ !hasEdge octaList w u ||
        (decide (u ∈ cyc w) && (degB (hasTri octaList w) u == 2))) &&
      (chainP (cyc w)).all (fun p ↦ hasTri octaList w p.1 p.2)) = true := by decide
  have hv := List.all_eq_true.mp hchk v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩ := hv
  have hinfo : ∀ u ∈ (K.vertexLink v).vertices,
      u ∈ cyc v ∧ degB (hasTri octaList v) u = 2 := fun u hu ↦
    (hvu u (List.mem_finRange u)).elim (fun h0 ↦ absurd ((hV u).mp hu) (by rw [h0]; decide)) id
  refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
    ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure,
     PreAbstractSimplicialComplex.vertices_nonempty_iff.mp ⟨u₀, (hV u₀).mpr hu₀⟩,
     fun u hu w hw ↦ reachable_of_chainP (fun p hp ↦ (hA p.1 p.2).mpr (hch p hp))
       u (hinfo u hu).1 w (hinfo w hw).1, fun u hu ↦ ?_⟩
  have hset : {w : Fin 6 | (K.vertexLink v).oneSkeleton.Adj u w} =
      ↑(((List.finRange 6).filter (hasTri octaList v u)).toFinset) := by
    ext w
    simp only [Set.mem_ofPred_eq, hA, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and]
  rw [hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
  exact (hinfo u hu).2

/-- `octahedronComplex` is a combinatorial sphere triangulation (`χ = 2`). -/
theorem isSphereTriangulation_octahedronComplex : octahedronComplex.IsSphereTriangulation := by
  have hconn : octahedronComplex.oneSkeleton.Connected := by
    rw [octahedronComplex_eq_ofList]
    have hch : (chainP ([0, 2, 1, 3, 4, 2, 5] : List (Fin 6))).all
        (fun p ↦ hasEdge octaList p.1 p.2) = true := by decide
    have hall : (List.finRange 6).all
        (fun v ↦ decide (v ∈ ([0, 2, 1, 3, 4, 2, 5] : List (Fin 6)))) = true := by decide
    refine ⟨fun u v ↦ reachable_of_chainP (fun p hp ↦ ?_)
      u (of_decide_eq_true (List.all_eq_true.mp hall u (List.mem_finRange u)))
      v (of_decide_eq_true (List.all_eq_true.mp hall v (List.mem_finRange v)))⟩
    have hp' := List.all_eq_true.mp hch p hp
    have hne : p.1 ≠ p.2 := by simp only [hasEdge, Bool.and_eq_true, bne_iff_ne] at hp'; exact hp'.1
    exact AbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨hne, (pair_mem_ofList_iff octaList _ hne).mpr hp'⟩
  have hclosed : octahedronComplex.IsClosedSurfaceTriangulation :=
    AbstractSimplicialComplex.isClosedSurfaceTriangulation_iff.mpr
      ⟨AbstractSimplicialComplex.isSurfaceTriangulation_iff.mpr
        ⟨inferInstance, hconn, fun v ↦ Or.inl (octa_link_cycle v)⟩,
       fun v ↦ AbstractSimplicialComplex.isInteriorVertex_iff.mpr (octa_link_cycle v)⟩
  have horient : octahedronComplex.IsCombinatoriallyOrientable := by
    rw [octahedronComplex_eq_ofList]
    let sgn : Fin 6 → Bool := ![false, true, false, true, false, true]
    let ax : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
    let cyc3 (a b c : Fin 3) : Bool := decide ((a, b, c) ∈ [(0, 1, 2), (1, 2, 0), (2, 0, 1)])
    let o (u v w : Fin 6) : Bool :=
      xor (xor (sgn u) (xor (sgn v) (sgn w))) (cyc3 (ax u) (ax v) (ax w))
    have hmem_tris : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c →
        ({a, b, c} : Finset (Fin 6)) ∈ AbstractSimplicialComplex.ofTriangles (listTris octaList)
          (cover_ofList octaList (by decide)) →
        ax a ≠ ax b ∧ ax b ≠ ax c ∧ ax a ≠ ax c := by
      intro a b c hab hbc hac hm
      obtain ⟨_, _, hs', hsub⟩ := AbstractSimplicialComplex.mem_ofTriangles_iff.mp hm
      obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
      have ha : triHas t a = true := mem_triFin_iff_triHas.mp (hsub (by simp))
      have hb : triHas t b = true := mem_triFin_iff_triHas.mp (hsub (by simp))
      have hc : triHas t c = true := mem_triFin_iff_triHas.mp (hsub (by simp))
      clear hm hs' hsub
      revert t htL a b c hab hbc hac ha hb hc; decide
    refine AbstractSimplicialComplex.isCombinatoriallyOrientable_iff_finset.mpr ⟨o, ?_, ?_⟩
    · intro a b c hab hbc hac hm
      have hax := hmem_tris a b c hab hbc hac hm
      clear hm hmem_tris
      revert a b c hax; decide
    · intro a b c d hab hac hbc had hbd hcd hm1 hm2
      have hax1 := hmem_tris a b c hab hbc hac hm1
      have hax2 := hmem_tris a b d hab hbd had hm2
      clear hm1 hm2 hmem_tris
      revert a b c d hax1 hax2; decide
  have hf2 : octahedronComplex.faceCount 2 = 8 := by
    rw [octahedronComplex_eq_ofList]
    let K := AbstractSimplicialComplex.ofTriangles (listTris octaList)
      (cover_ofList octaList (by decide))
    have hs : ∀ t ∈ octaList, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := fun t ht ↦
      of_decide_eq_true (List.all_eq_true.mp (by decide :
        octaList.all (fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true) t ht)
    have h3 : ∀ s ∈ listTris octaList, s.card = 3 := fun s hs' ↦ by
      obtain ⟨t, htL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
      exact sorted_card3 (hs t htL)
    have heq : {σ : Finset (Fin 6) | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3} =
        ↑(listTris octaList) := Set.ext fun σ ↦ by
      simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        K, AbstractSimplicialComplex.mem_ofTriangles_iff, Finset.mem_coe]
      exact ⟨fun ⟨⟨_, s, hs', hsub⟩, hc⟩ ↦
          Finset.eq_of_subset_of_card_le hsub (by rw [hc, h3 s hs']) ▸ hs',
        fun hs' ↦ ⟨⟨Finset.card_pos.mp (by rw [h3 σ hs']; decide), σ, hs', Finset.Subset.rfl⟩,
          h3 σ hs'⟩⟩
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      heq, Set.ncard_coe_finset]
    decide
  have hchi : octahedronComplex.eulerChar = 2 := by
    have h2 := hclosed.faceCount_two_eq
    rw [octahedronComplex.faceCount_zero_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin,
      hf2] at h2
    omega
  exact AbstractSimplicialComplex.isSphereTriangulation_iff.mpr ⟨hclosed, horient, hchi⟩

private def octVertInt : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

private def octCellVert : Fin 8 → Fin 3 → Fin 6 :=
  ![![0, 2, 4], ![1, 4, 2], ![0, 4, 3], ![1, 3, 4],
    ![0, 5, 2], ![1, 2, 5], ![0, 3, 5], ![1, 5, 3]]

private def octEdgePlusCell : Fin 12 → Fin 8 := ![0, 6, 2, 4, 5, 3, 1, 7, 0, 5, 3, 6]
private def octEdgeMinusCell : Fin 12 → Fin 8 := ![4, 2, 0, 6, 1, 7, 3, 5, 1, 4, 2, 7]

/-- Explicit 3D regular octahedron `OrientedSurfaceMesh 6 12 8` with vertices `(±1, 0, 0)`,
`(0, ±1, 0)`, `(0, 0, ±1)`. -/
noncomputable def octahedronMesh : OrientedSurfaceMesh 6 12 8 where
  complex := octahedronComplex
  isClosedSurface_complex :=
    (AbstractSimplicialComplex.isSphereTriangulation_iff.mp
      isSphereTriangulation_octahedronComplex).1
  isOrientable_complex :=
    (AbstractSimplicialComplex.isSphereTriangulation_iff.mp
      isSphereTriangulation_octahedronComplex).2.1
  edgePlusVertex := ![2, 3, 4, 5, 2, 3, 4, 5, 4, 5, 4, 5]
  edgeMinusVertex := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3]
  edgeVertex_ne := by decide
  edge_mem := by
    rw [octahedronComplex_eq_ofList]
    intro m; exact (pair_mem_ofList_iff octaList _ (by revert m; decide)).mpr
      (by revert m; decide)
  edgeSimplex_injective := by decide
  edgeSimplex_surjective := by
    rw [octahedronComplex_eq_ofList]
    exact edge_surj_ofList octaList _ _ _ (by decide)
  cellVertex := octCellVert
  cellVertex_injective := by decide
  cell_mem := by
    rw [octahedronComplex_eq_ofList]
    intro p; exact triple_mem_ofList octaList _ (by revert p; decide)
  cellSimplex_injective := by decide
  cellSimplex_surjective := by
    rw [octahedronComplex_eq_ofList]
    exact cell_surj_ofList octaList _ (by decide) octCellVert (by decide)
  edgePlusCell := octEdgePlusCell
  edgeMinusCell := octEdgeMinusCell
  edgeCell_ne := by decide
  oppPlusVertex := ![4, 5, 3, 2, 5, 4, 2, 3, 0, 1, 1, 0]
  oppMinusVertex := ![5, 4, 2, 3, 4, 5, 3, 2, 1, 0, 0, 1]
  plusCell_compat := by decide
  minusCell_compat := by decide
  vertexPos := fun v ↦ WithLp.toLp 2 fun d ↦ (octVertInt v d : ℝ)
  gramDet_pos := gramDet_pos_of_int octVertInt octCellVert (by decide)

/-- Unnormalized `4 × 4` Walsh–Hadamard matrix diagonalizing the dual graph Laplacian `Σᵀ * Σ` of
`tetrahedronMesh` ($K_4$) with nonincreasing eigenvalues `![4, 4, 4, 0]`. -/
def tetrahedronWalshInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![ 1,  1, -1, 1],
              ![ 1, -1,  1, 1],
              ![-1,  1,  1, 1],
              ![-1, -1, -1, 1]]

/-- Normalized orthogonal `4 × 4` Walsh–Hadamard eigenvector matrix
`U = 2⁻¹ • tetrahedronWalshInt` for `tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix`. -/
noncomputable def tetrahedronDualEigenbasis : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ)⁻¹ • tetrahedronWalshInt.map Int.cast

/-- Exact nonincreasing eigenvalues `![4, 4, 4, 0]` of the dual cell graph Laplacian `Σᵀ * Σ` on
`tetrahedronMesh`. -/
def tetrahedronDualEigenvalues : Fin 4 → ℝ := ![4, 4, 4, 0]

theorem tetrahedronDualEigenvalues_def :
    tetrahedronDualEigenvalues = ![4, 4, 4, 0] := by rfl

private def tetEdgePlusCell : Fin 6 → Fin 4 := ![2, 3, 1, 0, 2, 0]
private def tetEdgeMinusCell : Fin 6 → Fin 4 := ![3, 1, 2, 3, 0, 1]

private def tetrahedronStarInt : Matrix (Fin 6) (Fin 4) ℤ :=
  Matrix.of fun m n ↦
    if n = tetEdgePlusCell m then 1 else if n = tetEdgeMinusCell m then -1 else 0

private lemma tetrahedronStarMatrix_eq_cast :
    tetrahedronMesh.starMatrix = tetrahedronStarInt.map Int.cast := by
  ext m n
  rw [OrientedSurfaceMesh.starMatrix_apply]
  change (if n = tetEdgePlusCell m then (1 : ℝ) else if n = tetEdgeMinusCell m then -1 else 0) = _
  simp only [tetrahedronStarInt, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma tetrahedronWalshInt_orth :
    tetrahedronWalshIntᵀ * tetrahedronWalshInt = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private lemma tetrahedronWalshInt_diag_star :
    (tetrahedronStarIntᵀ * tetrahedronStarInt) * tetrahedronWalshInt =
      tetrahedronWalshInt * Matrix.diagonal (![4, 4, 4, 0] : Fin 4 → ℤ) := by
  decide

/-- Unnormalized `8 × 8` Walsh–Hadamard matrix (columns ordered by decreasing Hamming weight
`3, 2, 2, 2, 1, 1, 1, 0`) diagonalizing the dual graph Laplacian `Σᵀ * Σ` of `octahedronMesh`
(the `3`-cube $Q_3$) in nonincreasing eigenvalue order `![6, 4, 4, 4, 2, 2, 2, 0]`. -/
def octahedronWalshInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![ 1,  1,  1,  1,  1,  1,  1, 1],
              ![-1,  1, -1, -1,  1,  1, -1, 1],
              ![-1, -1,  1, -1,  1, -1,  1, 1],
              ![ 1, -1, -1,  1,  1, -1, -1, 1],
              ![-1, -1, -1,  1, -1,  1,  1, 1],
              ![ 1, -1,  1, -1, -1,  1, -1, 1],
              ![ 1,  1, -1, -1, -1, -1,  1, 1],
              ![-1,  1,  1,  1, -1, -1, -1, 1]]

/-- Normalized orthogonal `8 × 8` Walsh–Hadamard eigenvector matrix
`U = (√8)⁻¹ • octahedronWalshInt` for `octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix`. -/
noncomputable def octahedronDualEigenbasis : Matrix (Fin 8) (Fin 8) ℝ :=
  (Real.sqrt 8)⁻¹ • octahedronWalshInt.map Int.cast

/-- Exact nonincreasing eigenvalues `![6, 4, 4, 4, 2, 2, 2, 0]` of the dual cell graph Laplacian
`Σᵀ * Σ` on the regular 3D octahedron (`4` distinct eigenvalues: `3` distinct strictly positive
eigenvalues `{6, 4, 2}` plus `0`), used as the canonical spectral benchmark in Sections III–VII. -/
def octahedronDualEigenvalues : Fin 8 → ℝ := ![6, 4, 4, 4, 2, 2, 2, 0]

theorem octahedronDualEigenvalues_def :
    octahedronDualEigenvalues = ![6, 4, 4, 4, 2, 2, 2, 0] := by rfl

private def octahedronStarInt : Matrix (Fin 12) (Fin 8) ℤ :=
  Matrix.of fun m n ↦
    if n = octEdgePlusCell m then 1 else if n = octEdgeMinusCell m then -1 else 0

private lemma octahedronStarMatrix_eq_cast :
    octahedronMesh.starMatrix = octahedronStarInt.map Int.cast := by
  ext m n
  rw [OrientedSurfaceMesh.starMatrix_apply, octahedronMesh]
  simp only [octahedronStarInt, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> norm_num

private lemma octahedronWalshInt_orth :
    octahedronWalshIntᵀ * octahedronWalshInt = (8 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

private lemma octahedronWalshInt_diag_star :
    (octahedronStarIntᵀ * octahedronStarInt) * octahedronWalshInt =
      octahedronWalshInt * Matrix.diagonal (![6, 4, 4, 4, 2, 2, 2, 0] : Fin 8 → ℤ) := by
  decide

private lemma map_intCast_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ = Aᵀ.map Int.cast := by
  ext i j; rfl

private lemma map_intCast_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin n) ℤ) :
    A.map (Int.cast : ℤ → ℝ) * B.map Int.cast = (A * B).map Int.cast := by
  ext i k; simp [Matrix.mul_apply]

/-- `tetrahedronDualEigenbasis` is a `4 × 4` real orthogonal matrix (`Uᵀ * U = 1` and
`U * Uᵀ = 1`). -/
theorem tetrahedronDualEigenbasis_orthogonal :
    tetrahedronDualEigenbasisᵀ * tetrahedronDualEigenbasis = 1 ∧
      tetrahedronDualEigenbasis * tetrahedronDualEigenbasisᵀ = 1 := by
  have h1 : tetrahedronDualEigenbasisᵀ * tetrahedronDualEigenbasis = 1 := by
    rw [tetrahedronDualEigenbasis, Matrix.transpose_smul, map_intCast_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_intCast_mul, tetrahedronWalshInt_orth]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Exact spectral diagonalization of `tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix`:
`(Σᵀ * Σ) = U * diagonal ![4, 4, 4, 0] * Uᵀ` in nonincreasing eigenvalue order. -/
theorem tetrahedronMesh_starLaplacian_spectral :
    tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix =
      tetrahedronDualEigenbasis * Matrix.diagonal tetrahedronDualEigenvalues *
        tetrahedronDualEigenbasisᵀ := by
  have hmul : (tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix) *
      tetrahedronDualEigenbasis =
      tetrahedronDualEigenbasis * Matrix.diagonal tetrahedronDualEigenvalues := by
    rw [tetrahedronStarMatrix_eq_cast, tetrahedronDualEigenbasis, map_intCast_transpose,
      Matrix.mul_smul, Matrix.smul_mul, map_intCast_mul, map_intCast_mul,
      tetrahedronWalshInt_diag_star, ← map_intCast_mul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tetrahedronDualEigenvalues]
  calc tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix
      = (tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix) *
          (tetrahedronDualEigenbasis * tetrahedronDualEigenbasisᵀ) := by
            rw [tetrahedronDualEigenbasis_orthogonal.2, Matrix.mul_one]
    _ = ((tetrahedronMesh.starMatrixᵀ * tetrahedronMesh.starMatrix) *
          tetrahedronDualEigenbasis) * tetrahedronDualEigenbasisᵀ := by
            simp only [Matrix.mul_assoc]
    _ = tetrahedronDualEigenbasis * Matrix.diagonal tetrahedronDualEigenvalues *
          tetrahedronDualEigenbasisᵀ := by rw [hmul]

/-- `octahedronDualEigenbasis` is an `8 × 8` real orthogonal matrix (`Uᵀ * U = 1` and
`U * Uᵀ = 1`). -/
theorem octahedronDualEigenbasis_orthogonal :
    octahedronDualEigenbasisᵀ * octahedronDualEigenbasis = 1 ∧
      octahedronDualEigenbasis * octahedronDualEigenbasisᵀ = 1 := by
  have h1 : octahedronDualEigenbasisᵀ * octahedronDualEigenbasis = 1 := by
    rw [octahedronDualEigenbasis, Matrix.transpose_smul, map_intCast_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_intCast_mul, octahedronWalshInt_orth]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
    have hsq : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ * 8 = 1 := by
      have h8 : (0 : ℝ) < 8 := by norm_num
      rw [← mul_inv, Real.mul_self_sqrt h8.le, inv_mul_cancel₀ h8.ne']
    split_ifs <;> simp [hsq]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Exact spectral diagonalization of `octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix`:
`(Σᵀ * Σ) = U * diagonal ![6, 4, 4, 4, 2, 2, 2, 0] * Uᵀ` in nonincreasing eigenvalue order. -/
theorem octahedronMesh_starLaplacian_spectral :
    octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix =
      octahedronDualEigenbasis * Matrix.diagonal octahedronDualEigenvalues *
        octahedronDualEigenbasisᵀ := by
  have hmul : (octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix) * octahedronDualEigenbasis =
      octahedronDualEigenbasis * Matrix.diagonal octahedronDualEigenvalues := by
    rw [octahedronStarMatrix_eq_cast, octahedronDualEigenbasis, map_intCast_transpose,
      Matrix.mul_smul, Matrix.smul_mul, map_intCast_mul, map_intCast_mul,
      octahedronWalshInt_diag_star, ← map_intCast_mul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [octahedronDualEigenvalues]
  calc octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix
      = (octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix) *
          (octahedronDualEigenbasis * octahedronDualEigenbasisᵀ) := by
            rw [octahedronDualEigenbasis_orthogonal.2, Matrix.mul_one]
    _ = ((octahedronMesh.starMatrixᵀ * octahedronMesh.starMatrix) * octahedronDualEigenbasis) *
          octahedronDualEigenbasisᵀ := by simp only [Matrix.mul_assoc]
    _ = octahedronDualEigenbasis * Matrix.diagonal octahedronDualEigenvalues *
          octahedronDualEigenbasisᵀ := by rw [hmul]

/-! #### 2.3 Seven-vertex Möbius–Császár polyhedral torus (`N_L = 7`, `N = 21`, `N_S = 14`) -/

private def torusRawList : List (Fin 7 × Fin 7 × Fin 7) :=
  [(0, 1, 3), (0, 1, 5), (0, 2, 3), (0, 2, 6), (0, 4, 5), (0, 4, 6), (1, 2, 4),
   (1, 2, 6), (1, 3, 4), (1, 5, 6), (2, 3, 5), (2, 4, 5), (3, 4, 6), (3, 5, 6)]

private lemma torusK7_eq_ofList :
    AbstractSimplicialComplex.torusK7 =
      AbstractSimplicialComplex.ofTriangles (listTris torusRawList)
        (cover_ofList torusRawList (by decide)) :=
  SetLike.ext fun σ ↦ by
    change σ ∈ AbstractSimplicialComplex.torusK7.faces ↔ _
    rw [AbstractSimplicialComplex.torusK7_def, AbstractSimplicialComplex.mem_ofTriangles_iff]
    exact and_congr_right fun _ ↦ by simp [listTris, triFin, torusRawList]

private def torusVertInt : Fin 7 → Fin 3 → ℤ :=
  ![![3, -3, 0], ![-3, 3, 0], ![-1, -2, 3], ![3, 3, 1], ![0, 0, 15], ![-3, -3, 1], ![1, 2, 3]]

private def torusCellVert : Fin 14 → Fin 3 → Fin 7 :=
  ![![0, 1, 3], ![0, 5, 1], ![0, 3, 2], ![0, 2, 6], ![0, 4, 5], ![0, 6, 4],
    ![1, 2, 4], ![1, 6, 2], ![1, 4, 3], ![1, 5, 6], ![2, 3, 5], ![2, 5, 4],
    ![3, 4, 6], ![3, 6, 5]]

/-- Explicit 3D embedded Császár polyhedral torus `OrientedSurfaceMesh 7 21 14` on `torusK7`
with integer Lutz–Császár coordinates `(3,-3,0), (-3,3,0), (-1,-2,3), (3,3,1), (0,0,15), (-3,-3,1),
(1,2,3)`. -/
noncomputable def torusMesh : OrientedSurfaceMesh 7 21 14 where
  complex := AbstractSimplicialComplex.torusK7
  isClosedSurface_complex :=
    (AbstractSimplicialComplex.isTorusTriangulation_iff.mp
      AbstractSimplicialComplex.isTorusTriangulation_torusK7).1
  isOrientable_complex :=
    (AbstractSimplicialComplex.isTorusTriangulation_iff.mp
      AbstractSimplicialComplex.isTorusTriangulation_torusK7).2.1
  edgePlusVertex := ![1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]
  edgeMinusVertex := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
  edgeVertex_ne := by decide
  edge_mem := by
    rw [torusK7_eq_ofList]
    intro m; exact (pair_mem_ofList_iff torusRawList _ (by revert m; decide)).mpr
      (by revert m; decide)
  edgeSimplex_injective := by decide
  edgeSimplex_surjective := by
    rw [torusK7_eq_ofList]
    exact edge_surj_ofList torusRawList _ _ _ (by decide)
  cellVertex := torusCellVert
  cellVertex_injective := by decide
  cell_mem := by
    rw [torusK7_eq_ofList]
    intro p; exact triple_mem_ofList torusRawList _ (by revert p; decide)
  cellSimplex_injective := by decide
  cellSimplex_surjective := by
    rw [torusK7_eq_ofList]
    exact cell_surj_ofList torusRawList _ (by decide) torusCellVert (by decide)
  edgePlusCell := ![0, 3, 2, 4, 1, 5, 6, 0, 8, 9, 7, 10, 6, 11, 3, 12, 10, 13, 4, 12, 9]
  edgeMinusCell := ![1, 2, 0, 5, 4, 3, 7, 8, 6, 1, 9, 2, 11, 10, 7, 8, 13, 12, 11, 5, 13]
  edgeCell_ne := by decide
  oppPlusVertex := ![3, 6, 2, 5, 1, 4, 4, 0, 3, 6, 2, 5, 1, 4, 0, 6, 2, 5, 0, 3, 1]
  oppMinusVertex := ![5, 3, 1, 6, 4, 2, 6, 4, 2, 0, 5, 0, 5, 3, 1, 1, 6, 4, 2, 0, 3]
  plusCell_compat := by decide
  minusCell_compat := by decide
  vertexPos := fun v ↦ WithLp.toLp 2 fun d ↦ (torusVertInt v d : ℝ)
  gramDet_pos := gramDet_pos_of_int torusVertInt torusCellVert (by decide)

/-- On the 7-vertex Möbius–Császár polyhedral torus (`N_L = 7`, `N = 21`, `N_S = 14`, genus
`N_H = 1`), the Loop matrix has rank `6`, the Star matrix has rank `13`, and the global Harmonic
projector has rank `2 = 2 N_H` (`harmonicProjector ≠ 0`). -/
theorem rank_harmonicProjector_torusMesh :
    torusMesh.loopMatrix.rank = 6 ∧
      torusMesh.starMatrix.rank = 13 ∧
      (harmonicProjector torusMesh.starMatrix torusMesh.loopMatrix).rank = 2 := by
  refine ⟨torusMesh.rank_loopMatrix, torusMesh.rank_starMatrix, ?_⟩
  have hchi : torusMesh.complex.eulerChar = 0 := by
    change AbstractSimplicialComplex.torusK7.eulerChar = 0
    exact (AbstractSimplicialComplex.isTorusTriangulation_iff.mp
      AbstractSimplicialComplex.isTorusTriangulation_torusK7).2.2
  have h := torusMesh.rank_harmonicProjector_eq_two_sub_eulerChar
  rw [hchi] at h
  omega

end ConcreteSurfaceMeshes

end Papers.arxiv_2211_07704
