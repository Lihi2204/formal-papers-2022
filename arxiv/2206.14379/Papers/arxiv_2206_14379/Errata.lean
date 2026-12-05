module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Derr, Chris H. Rycroft, "A
   projection method for porous media flow", arXiv:2206.14379 (v1),
   https://arxiv.org/abs/2206.14379. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14379.ConstitutiveStress
import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Statement Discrepancy and Repair

This module formalizes the compiled-TeX sign/bound discrepancy in Section 3.5 (line 484) of
Nicholas J. Derr and Chris H. Rycroft, *"A projection method for porous media flow"*
(`arXiv:2206.14379v1`), proves a concrete counterexample on genuine positive volume fractions
and isotropic contraction tensors, and establishes the sharp repaired bound under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `contraction_neg_jacobian_false`: under `J = φ₀ / φ` with `φ₀ > 0` and `φ > 0`, solid
  contraction (`φ₀ < φ`) implies `¬(J < 0)`.
- `contraction_neg_jacobian_counterexample`: concrete counterexample (`φ₀ = 1/4`, `φ = 1/2`,
  `J = 1/2`) refuting the parenthetical condition `J < 0` for solid contraction.
- `isotropicContractionMatrix`: genuine `d × d` isotropic contraction deformation gradient
  `F = (1 / 2) • I` with `0 < det F < 1`.
- `contraction_jacobian_repaired`: sharp characterization `0 < J ∧ J < 1 ↔ φ₀ < φ`.

## Source correspondence

- `main_arxiv.tex`, Section 3.5, line 484 (following Eq. 44,
  `\eqref{eq:J_to_phi}`): parenthetical condition `($J < 0$)` for solid contraction
  (`\phi > \phi_0`).

## Formalization notes

- In Section 3.5 (`main_arxiv.tex`, line 484 of `arXiv:2206.14379v1`), solid contraction
  (`\phi > \phi_0`) is parenthetically written as `($J < 0$)` rather than `($0 < J < 1$)`.
  Under the paper's volume-fraction Jacobian relation $J = \det \mathbf{F} = \phi_0 / \phi$
  (Eq. 44) with physical volume fractions $0 < \phi_0 < \phi$, the Jacobian determinant $J$
  satisfies $0 < J < 1$ (and is required to be strictly positive in the neo-Hookean power law
  $J^{1 + 2/D}$ of Eq. 43).
-/

public section

namespace Papers.arxiv_2206_14379

/-- Under `J = φ₀ / φ` with positive initial and current solid volume fractions `φ₀ > 0` and
`φ > 0`, `J` is strictly positive and therefore `¬(J < 0)`. -/
theorem contraction_neg_jacobian_false {J φ₀ φ : ℝ} (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hJ : J = φ₀ / φ) : ¬(J < 0) :=
  not_lt.mpr (le_of_lt (jacobian_pos_of_phi_pos hφ₀ hφ hJ))

/-- Concrete counterexample to the parenthetical condition `J < 0` in Section 3.5 (line 484 of
`arXiv:2206.14379v1`): taking `φ₀ = 1 / 4`, `φ = 1 / 2`, and `J = φ₀ / φ = 1 / 2`, all standing
positivity assumptions and the contraction inequality `φ₀ < φ` hold, while `J < 0` is false. -/
theorem contraction_neg_jacobian_counterexample :
    ∃ (φ₀ φ J : ℝ), 0 < φ₀ ∧ 0 < φ ∧ φ₀ < φ ∧ J = φ₀ / φ ∧ ¬(J < 0) := by
  refine ⟨1 / 4, 1 / 2, (1 / 4) / (1 / 2), by norm_num, by norm_num, by norm_num, rfl, ?_⟩
  norm_num

/-- Universal negation of the parenthetical equivalence `φ₀ < φ ↔ J < 0` under `J = φ₀ / φ`
with `φ₀ > 0` and `φ > 0`. -/
theorem contraction_neg_jacobian_not_iff :
    ¬(∀ (J φ₀ φ : ℝ), 0 < φ₀ → 0 < φ → J = φ₀ / φ → (φ₀ < φ ↔ J < 0)) := by
  intro h
  rcases contraction_neg_jacobian_counterexample with ⟨φ₀, φ, J, hφ₀, hφ, hlt, hJ, hnot⟩
  exact hnot ((h J φ₀ φ hφ₀ hφ hJ).mp hlt)

/-- Genuine `d × d` isotropic contraction deformation gradient `F = (1 / 2) • 1`. -/
noncomputable def isotropicContractionMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- For `d ≥ 1`, the isotropic contraction matrix `F = (1 / 2) • 1` has strictly positive
determinant `det F = (1 / 2) ^ d` strictly less than `1`, falsifying `det F < 0`. -/
theorem det_isotropicContractionMatrix_mem_Ioo {d : ℕ} [NeZero d] :
    0 < (isotropicContractionMatrix d).det ∧ (isotropicContractionMatrix d).det < 1 := by
  rw [isotropicContractionMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  refine ⟨by positivity, ?_⟩
  exact pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne d)

/-- Sharp repaired characterization of solid contraction under `J = φ₀ / φ` with `φ₀ > 0` and
`φ > 0`: solid contraction (`φ₀ < φ`) holds if and only if `0 < J ∧ J < 1`. -/
theorem contraction_jacobian_repaired {J φ₀ φ : ℝ} (hφ₀ : 0 < φ₀) (hφ : 0 < φ)
    (hJ : J = φ₀ / φ) : 0 < J ∧ J < 1 ↔ φ₀ < φ :=
  jacobian_lt_one_iff_init_lt_phi hφ₀ hφ hJ

end Papers.arxiv_2206_14379
