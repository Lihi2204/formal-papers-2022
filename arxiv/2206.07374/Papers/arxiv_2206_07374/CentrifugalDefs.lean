module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Centrifugal Matrix Carrier and Positivity Properties

Finite-channel centrifugal angular-momentum matrix $\mathbb{L}$ with diagonal entries
$\ell_k (\ell_k + 1)$ (`Eq. CCE-Matr`) and its Hermiticity and positive semidefiniteness properties,
from Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `centrifugalMatrix`, `centrifugalMatrix_isHermitian`, `centrifugalMatrix_posSemidef`.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Papers.arxiv_2206_07374

/-- Diagonal centrifugal matrix $[\mathbb{L}]_{i, j} = \ell_{\mathrm{deg}(i)}
(\ell_{\mathrm{deg}(i)} + 1)\delta_{i, j}$. -/
def centrifugalMatrix {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ)

theorem centrifugalMatrix_def {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) :
    centrifugalMatrix deg =
      Matrix.diagonal fun i ↦ ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem centrifugalMatrix_apply_same {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (i : ι) :
    centrifugalMatrix deg i i = ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) := by
  simp [centrifugalMatrix_def]

theorem centrifugalMatrix_apply_ne {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) {i j : ι}
    (hij : i ≠ j) : centrifugalMatrix deg i j = 0 := by
  simp [centrifugalMatrix_def, hij]

/-- The centrifugal matrix $\mathbb{L}$ is Hermitian. -/
theorem centrifugalMatrix_isHermitian {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) :
    (centrifugalMatrix deg).IsHermitian := by
  rw [centrifugalMatrix_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by
    change star ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ) = _
    simp)

/-- The centrifugal matrix $\mathbb{L}$ is positive semidefinite because
$\ell_k(\ell_k + 1) \ge 0$ for every $k \in \mathbb{N}$. -/
theorem centrifugalMatrix_posSemidef {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) :
    (centrifugalMatrix deg).PosSemidef := by
  rw [centrifugalMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro i
  change (0 : ℂ) ≤ ((hyperEll (deg i) * (hyperEll (deg i) + 1) : ℝ) : ℂ)
  exact_mod_cast mul_nonneg (hyperEll_nonneg (deg i)) (by linarith [hyperEll_nonneg (deg i)])

end Papers.arxiv_2206_07374
