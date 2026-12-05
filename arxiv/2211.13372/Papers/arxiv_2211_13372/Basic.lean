module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v1), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Tripartite Quantum State Infrastructure, Marginals, and Functional Calculus Helpers

Foundational definitions and algebraic lemmas for finite-dimensional bipartite and tripartite
quantum states on matrix spaces `Matrix n n 𝕜` over an `RCLike` scalar field `𝕜` ($\mathbb{R}$
or $\mathbb{C}$), supporting the formalization of Lin, Kim, and Hsieh (*Lett. Math. Phys.* 113,
68 (2023), `arXiv:2211.13372v1`, Sections 1–2):

1. `IsStrictDensityMatrix`: strictly positive definite density matrices
   $\mathcal{S}(\mathcal{H})_{++}$, combining `Matrix.IsDensityMatrix` and `Matrix.PosDef`.
2. `kronAssocLeft`: reindexing of Kronecker products $X_A \otimes Y_{BC}$ from
   `A × (B × C)` to `(A × B) × C` via `Equiv.prodAssoc`, with algebraic, Hermitian, positivity,
   Loewner-order, continuous functional calculus, real-power, and trace identities.
3. `marginalAB`, `marginalBC`, `marginalA`, `marginalB`, `marginalC`: reduced density matrices of a
   tripartite matrix on `(A × B) × C`, with positivity, trace, and partial-trace duality laws.
4. `posDef_cfc_log_inv`, `posDef_rpow_inv`, `rpow_kronecker_one`, `rpow_one_kronecker`,
   `posDef_rpow_kronecker`, `posDef_cfc_log_kronAssocLeft`, and `posDef_rpow_kronAssocLeft`:
   continuous functional calculus logarithm and real-power identities under matrix inversion and
   Kronecker products.

## Main declarations

- `Papers.arxiv_2211_13372.IsStrictDensityMatrix`: strictly positive definite density matrix
  predicate $\mathcal{S}(\mathcal{H})_{++}$.
- `Papers.arxiv_2211_13372.kronAssocLeft`: Kronecker product $X_A \otimes Y_{BC}$ reindexed to
  `(A × B) × C`.
- `Papers.arxiv_2211_13372.marginalAB`, `Papers.arxiv_2211_13372.marginalBC`,
  `Papers.arxiv_2211_13372.marginalA`, `Papers.arxiv_2211_13372.marginalB`,
  `Papers.arxiv_2211_13372.marginalC`: tripartite reduced matrices and marginals.
- `Papers.arxiv_2211_13372.posDef_cfc_log_inv`, `Papers.arxiv_2211_13372.posDef_rpow_inv`,
  `Papers.arxiv_2211_13372.rpow_kronecker_one`, `Papers.arxiv_2211_13372.rpow_one_kronecker`,
  `Papers.arxiv_2211_13372.posDef_rpow_kronecker`,
  `Papers.arxiv_2211_13372.rpow_kronAssocLeft_one`,
  `Papers.arxiv_2211_13372.posDef_cfc_log_kronAssocLeft`,
  `Papers.arxiv_2211_13372.posDef_rpow_kronAssocLeft`: functional calculus logarithm and
  real-power identities for inverses and Kronecker products.

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v1`, lines 80–90, 249–291):
  - $\mathcal{S}(\mathcal{H})_{++}$ (line 80): `IsStrictDensityMatrix`.
  - Marginal notation $\rho_{AB}, \rho_{BC}, \rho_A, \rho_B, \rho_C$ (line 82):
    `marginalAB`, `marginalBC`, `marginalA`, `marginalB`, `marginalC`.
  - Suppressed identity tensor factors $X_A \otimes I_{BC}$, $I_A \otimes Y_{BC}$,
    $I_{AB} \otimes Z_C$ (lines 56–62, 88, 254, 288): `kronAssocLeft` and `Matrix.kronecker`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Strictly Positive Definite Density Matrices -/

section StrictDensity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- A matrix `ρ : Matrix m m 𝕜` belongs to the set $\mathcal{S}(\mathcal{H})_{++}$ of strictly
positive definite density matrices if it is positive definite and has unit trace. -/
def IsStrictDensityMatrix (ρ : Matrix m m 𝕜) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1

/-- Definitional expansion of `IsStrictDensityMatrix`. -/
theorem isStrictDensityMatrix_def (ρ : Matrix m m 𝕜) :
    IsStrictDensityMatrix ρ = (ρ.PosDef ∧ ρ.trace = 1) := by
  rfl

/-- Characterization of `IsStrictDensityMatrix` as `ρ.PosDef ∧ ρ.trace = 1`. -/
@[simp, grind =]
theorem isStrictDensityMatrix_iff {ρ : Matrix m m 𝕜} :
    IsStrictDensityMatrix ρ ↔ ρ.PosDef ∧ ρ.trace = 1 := by
  rfl

/-- Every strictly positive definite density matrix is positive definite. -/
theorem IsStrictDensityMatrix.posDef {ρ : Matrix m m 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    ρ.PosDef :=
  hρ.1

/-- Every strictly positive definite density matrix is a density matrix
(`Matrix.IsDensityMatrix`). -/
theorem IsStrictDensityMatrix.isDensityMatrix {ρ : Matrix m m 𝕜}
    (hρ : IsStrictDensityMatrix ρ) : ρ.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.1.posSemidef, hρ.2⟩

/-- Every strictly positive definite density matrix has trace equal to `1`. -/
theorem IsStrictDensityMatrix.trace {ρ : Matrix m m 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    ρ.trace = 1 :=
  hρ.2

/-- The index type of a strictly positive definite density matrix is nonempty. -/
theorem IsStrictDensityMatrix.nonempty {ρ : Matrix m m 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    Nonempty m :=
  hρ.isDensityMatrix.nonempty

/-- On a nonempty finite index type `m`, the maximally mixed state `(card m)⁻¹ • 1` is a strictly
positive definite density matrix. -/
theorem isStrictDensityMatrix_inv_card_smul_one [DecidableEq m] [Nonempty m] :
    IsStrictDensityMatrix ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)) :=
  ⟨posDef_inv_card_smul_one, isDensityMatrix_inv_card_smul_one.trace⟩

end StrictDensity

/-! ### Left-Associated Tripartite Kronecker Products -/

section KronAssoc

variable {R A B C : Type*}

/-- The Kronecker product `X ⊗ₖ Y` of `X : Matrix A A R` and `Y : Matrix (B × C) (B × C) R`,
reindexed from `A × (B × C)` to `(A × B) × C` along `Equiv.prodAssoc A B C`. -/
def kronAssocLeft [Mul R] (X : Matrix A A R) (Y : Matrix (B × C) (B × C) R) :
    Matrix ((A × B) × C) ((A × B) × C) R :=
  (X ⊗ₖ Y).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)

/-- Definitional expansion of `kronAssocLeft`. -/
theorem kronAssocLeft_def [Mul R] (X : Matrix A A R) (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft X Y =
      (X ⊗ₖ Y).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) := by
  rfl

/-- Entrywise evaluation of `kronAssocLeft`. -/
@[simp, grind =]
theorem kronAssocLeft_apply [Mul R] (X : Matrix A A R) (Y : Matrix (B × C) (B × C) R)
    (a a' : A) (b b' : B) (c c' : C) :
    kronAssocLeft X Y ((a, b), c) ((a', b'), c') = X a a' * Y (b, c) (b', c') := by
  rfl

/-- `kronAssocLeft 1 1 = 1` on `(A × B) × C`. -/
@[simp]
theorem kronAssocLeft_one_one [MulZeroOneClass R] [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    kronAssocLeft (1 : Matrix A A R) (1 : Matrix (B × C) (B × C) R) = 1 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kronAssocLeft_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha, hb, hc]

/-- `kronAssocLeft` vanishes when its left argument is zero. -/
@[simp]
theorem kronAssocLeft_zero_left [MulZeroClass R] (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft (0 : Matrix A A R) Y = 0 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp

/-- `kronAssocLeft` vanishes when its right argument is zero. -/
@[simp]
theorem kronAssocLeft_zero_right [MulZeroClass R] (X : Matrix A A R) :
    kronAssocLeft X (0 : Matrix (B × C) (B × C) R) = 0 := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp

/-- `kronAssocLeft` distributes over addition in the left argument. -/
theorem kronAssocLeft_add_left [Distrib R] (X₁ X₂ : Matrix A A R)
    (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft (X₁ + X₂) Y = kronAssocLeft X₁ Y + kronAssocLeft X₂ Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp [add_mul]

/-- `kronAssocLeft` distributes over addition in the right argument. -/
theorem kronAssocLeft_add_right [Distrib R] (X : Matrix A A R)
    (Y₁ Y₂ : Matrix (B × C) (B × C) R) :
    kronAssocLeft X (Y₁ + Y₂) = kronAssocLeft X Y₁ + kronAssocLeft X Y₂ := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp [mul_add]

/-- `kronAssocLeft` distributes over subtraction in the left argument. -/
theorem kronAssocLeft_sub_left [Ring R] (X₁ X₂ : Matrix A A R)
    (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft (X₁ - X₂) Y = kronAssocLeft X₁ Y - kronAssocLeft X₂ Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp [sub_mul]

/-- `kronAssocLeft` distributes over subtraction in the right argument. -/
theorem kronAssocLeft_sub_right [Ring R] (X : Matrix A A R)
    (Y₁ Y₂ : Matrix (B × C) (B × C) R) :
    kronAssocLeft X (Y₁ - Y₂) = kronAssocLeft X Y₁ - kronAssocLeft X Y₂ := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp [mul_sub]

/-- `kronAssocLeft` respects negation in the left argument. -/
@[simp]
theorem kronAssocLeft_neg_left [Ring R] (X : Matrix A A R)
    (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft (-X) Y = -kronAssocLeft X Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp

/-- `kronAssocLeft` respects negation in the right argument. -/
@[simp]
theorem kronAssocLeft_neg_right [Ring R] (X : Matrix A A R)
    (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft X (-Y) = -kronAssocLeft X Y := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp

/-- `kronAssocLeft` commutes with conjugate transposition over a commutative star ring. -/
@[simp]
theorem kronAssocLeft_conjTranspose [CommSemiring R] [StarRing R] (X : Matrix A A R)
    (Y : Matrix (B × C) (B × C) R) :
    (kronAssocLeft X Y)ᴴ = kronAssocLeft Xᴴ Yᴴ := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; simp

/-- Mixed-product property for `kronAssocLeft`. -/
theorem kronAssocLeft_mul_kronAssocLeft [CommSemiring R] [Fintype A] [Fintype B] [Fintype C]
    (X₁ X₂ : Matrix A A R) (Y₁ Y₂ : Matrix (B × C) (B × C) R) :
    kronAssocLeft X₁ Y₁ * kronAssocLeft X₂ Y₂ = kronAssocLeft (X₁ * X₂) (Y₁ * Y₂) := by
  rw [kronAssocLeft_def, kronAssocLeft_def, kronAssocLeft_def,
    submatrix_mul_equiv, mul_kronecker_mul]

/-- `kronAssocLeft X 1` equals `(X ⊗ₖ 1) ⊗ₖ 1`. -/
theorem kronAssocLeft_one_eq_kronecker_one [MulZeroOneClass R] [DecidableEq B] [DecidableEq C]
    (X : Matrix A A R) :
    kronAssocLeft X (1 : Matrix (B × C) (B × C) R) =
      (X ⊗ₖ (1 : Matrix B B R)) ⊗ₖ (1 : Matrix C C R) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [kronAssocLeft_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc]

/-- `kronAssocLeft` preserves positive semidefiniteness. -/
theorem posSemidef_kronAssocLeft {𝕜 : Type*} [RCLike 𝕜] [Finite A] [Finite B] [Finite C]
    {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (kronAssocLeft X Y).PosSemidef :=
  (hX.kronecker hY).submatrix _

/-- `kronAssocLeft` preserves positive definiteness. -/
theorem posDef_kronAssocLeft {𝕜 : Type*} [RCLike 𝕜] [Finite A] [Finite B] [Finite C]
    {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜}
    (hX : X.PosDef) (hY : Y.PosDef) :
    (kronAssocLeft X Y).PosDef :=
  (hX.kronecker hY).submatrix (Equiv.prodAssoc A B C).injective

/-- Inverse of `kronAssocLeft X Y` for invertible `X` and `Y`. -/
theorem kronAssocLeft_inv {𝕜 : Type*} [Field 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜} (hX : IsUnit X) (hY : IsUnit Y) :
    (kronAssocLeft X Y)⁻¹ = kronAssocLeft X⁻¹ Y⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [kronAssocLeft_mul_kronAssocLeft,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det X).mp hX),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Y).mp hY),
    kronAssocLeft_one_one]

private def prodAssocStarAlgEquiv (𝕜 A B C : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [Fintype A] [Fintype B] [Fintype C] :
    Matrix (A × (B × C)) (A × (B × C)) 𝕜 ≃⋆ₐ[𝕜]
      Matrix ((A × B) × C) ((A × B) × C) 𝕜 where
  toFun M := M.submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C)
  invFun M := M.submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm
  left_inv M := by ext; simp
  right_inv M := by ext; simp
  map_mul' M N := by rw [submatrix_mul_equiv]
  map_add' M N := by ext; simp
  map_smul' c M := by ext; simp
  map_star' M := by ext; simp

private lemma continuous_prodAssocStarAlgEquiv (𝕜 A B C : Type*) [CommSemiring 𝕜] [StarRing 𝕜]
    [TopologicalSpace 𝕜] [Fintype A] [Fintype B] [Fintype C] :
    Continuous (prodAssocStarAlgEquiv 𝕜 A B C) :=
  continuous_id.matrix_submatrix _ _

private lemma cfc_kronAssocLeft_of_isHermitian {𝕜 A B C : Type*} [RCLike 𝕜]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (f : ℝ → ℝ) {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    cfc f (kronAssocLeft X Y) =
      (cfc f (X ⊗ₖ Y)).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A B C) := by
  have hXY : IsSelfAdjoint (X ⊗ₖ Y) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      (isHermitian_iff_isSelfAdjoint.mp hX), (isHermitian_iff_isSelfAdjoint.mp hY)]
  have hmap := StarAlgHom.map_cfc (prodAssocStarAlgEquiv 𝕜 A B C).toStarAlgHom f (X ⊗ₖ Y)
    ((X ⊗ₖ Y).finite_real_spectrum.continuousOn _) (continuous_prodAssocStarAlgEquiv 𝕜 A B C)
    hXY (hXY.map (prodAssocStarAlgEquiv 𝕜 A B C).toStarAlgHom)
  simpa [prodAssocStarAlgEquiv, kronAssocLeft_def] using hmap.symm

/-- `kronAssocLeft 1` commutes with continuous functional calculus. -/
theorem cfc_kronAssocLeft_one {𝕜 : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (f : ℝ → ℝ) (Y : Matrix (B × C) (B × C) 𝕜) :
    cfc f (kronAssocLeft (1 : Matrix A A 𝕜) Y) =
      kronAssocLeft (1 : Matrix A A 𝕜) (cfc f Y) := by
  by_cases hY : IsSelfAdjoint Y
  · rw [← isHermitian_iff_isSelfAdjoint] at hY
    rw [cfc_kronAssocLeft_of_isHermitian f isHermitian_one hY, cfc_one_kronecker,
      kronAssocLeft_def]
  · rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
    · exact Subsingleton.elim _ _
    have hY' : ¬IsSelfAdjoint (kronAssocLeft (1 : Matrix A A 𝕜) Y) := fun h ↦ hY <| by
      ext p q
      have h' := congr_fun₂ h ((a₀, p.1), p.2) ((a₀, q.1), q.2)
      simpa [star_eq_conjTranspose] using h'
    rw [cfc_apply_of_not_predicate Y hY, cfc_apply_of_not_predicate _ hY', kronAssocLeft_zero_right]

/-- `kronAssocLeft` commutes with scalar multiplication in the left argument. -/
@[simp]
theorem kronAssocLeft_smul_left {α : Type*} [Mul R] [SMul α R] [IsScalarTower α R R]
    (c : α) (X : Matrix A A R) (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft (c • X) Y = c • kronAssocLeft X Y := by
  ext ⟨⟨a, b⟩, c'⟩ ⟨⟨a', b'⟩, c''⟩
  simp [smul_mul_assoc]

/-- `kronAssocLeft` commutes with scalar multiplication in the right argument. -/
@[simp]
theorem kronAssocLeft_smul_right {α : Type*} [Mul R] [SMul α R] [SMulCommClass α R R]
    (c : α) (X : Matrix A A R) (Y : Matrix (B × C) (B × C) R) :
    kronAssocLeft X (c • Y) = c • kronAssocLeft X Y := by
  ext ⟨⟨a, b⟩, c'⟩ ⟨⟨a', b'⟩, c''⟩
  simp [mul_smul_comm]

/-- `kronAssocLeft` preserves Hermiticity. -/
theorem isHermitian_kronAssocLeft [CommSemiring R] [StarRing R]
    {X : Matrix A A R} {Y : Matrix (B × C) (B × C) R}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (kronAssocLeft X Y).IsHermitian := by
  rw [IsHermitian, kronAssocLeft_conjTranspose, hX.eq, hY.eq]

/-- `kronAssocLeft · 1` commutes with continuous functional calculus. -/
theorem cfc_kronAssocLeft_right_one {𝕜 : Type*} [RCLike 𝕜] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (f : ℝ → ℝ) (X : Matrix A A 𝕜) :
    cfc f (kronAssocLeft X (1 : Matrix (B × C) (B × C) 𝕜)) =
      kronAssocLeft (cfc f X) (1 : Matrix (B × C) (B × C) 𝕜) := by
  rw [kronAssocLeft_one_eq_kronecker_one, cfc_kronecker_one, cfc_kronecker_one,
    ← kronAssocLeft_one_eq_kronecker_one]

end KronAssoc

/-! ### Tripartite Reduced Density Matrices (Marginals) -/

section Marginals

variable {R A B C : Type*}

/-- Bipartite marginal $\rho_{AB} = \mathrm{Tr}_C(\rho_{ABC})$ of a tripartite matrix on
`(A × B) × C`. -/
def marginalAB [AddCommMonoid R] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) : Matrix (A × B) (A × B) R :=
  Matrix.partialTraceRight ρ

/-- Bipartite marginal $\rho_{BC} = \mathrm{Tr}_A(\rho_{ABC})$ of a tripartite matrix on
`(A × B) × C`. -/
def marginalBC [AddCommMonoid R] [Fintype A]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) : Matrix (B × C) (B × C) R :=
  Matrix.partialTraceLeft (ρ.submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm)

/-- Single-party marginal $\rho_A = \mathrm{Tr}_{BC}(\rho_{ABC}) = \mathrm{Tr}_B(\rho_{AB})$. -/
def marginalA [AddCommMonoid R] [Fintype B] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) : Matrix A A R :=
  Matrix.partialTraceRight (marginalAB ρ)

/-- Single-party marginal $\rho_B = \mathrm{Tr}_{AC}(\rho_{ABC}) = \mathrm{Tr}_A(\rho_{AB})$. -/
def marginalB [AddCommMonoid R] [Fintype A] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) : Matrix B B R :=
  Matrix.partialTraceLeft (marginalAB ρ)

/-- Single-party marginal $\rho_C = \mathrm{Tr}_{AB}(\rho_{ABC}) = \mathrm{Tr}_B(\rho_{BC})$. -/
def marginalC [AddCommMonoid R] [Fintype A] [Fintype B]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) : Matrix C C R :=
  Matrix.partialTraceLeft (marginalBC ρ)

/-- Definitional expansion of `marginalAB`. -/
theorem marginalAB_def [AddCommMonoid R] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    marginalAB ρ = Matrix.partialTraceRight ρ := by
  rfl

/-- Definitional expansion of `marginalBC`. -/
theorem marginalBC_def [AddCommMonoid R] [Fintype A]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    marginalBC ρ = Matrix.partialTraceLeft
      (ρ.submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm) := by
  rfl

/-- Definitional expansion of `marginalA`. -/
theorem marginalA_def [AddCommMonoid R] [Fintype B] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    marginalA ρ = Matrix.partialTraceRight (marginalAB ρ) := by
  rfl

/-- Definitional expansion of `marginalB`. -/
theorem marginalB_def [AddCommMonoid R] [Fintype A] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    marginalB ρ = Matrix.partialTraceLeft (marginalAB ρ) := by
  rfl

/-- Definitional expansion of `marginalC`. -/
theorem marginalC_def [AddCommMonoid R] [Fintype A] [Fintype B]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    marginalC ρ = Matrix.partialTraceLeft (marginalBC ρ) := by
  rfl

/-- Entrywise evaluation of `marginalAB`. -/
@[simp]
theorem marginalAB_apply [AddCommMonoid R] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (p q : A × B) :
    marginalAB ρ p q = ∑ c : C, ρ (p, c) (q, c) := by
  simp [marginalAB]

/-- Entrywise evaluation of `marginalBC`. -/
@[simp]
theorem marginalBC_apply [AddCommMonoid R] [Fintype A]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (p q : B × C) :
    marginalBC ρ p q = ∑ a : A, ρ ((a, p.1), p.2) ((a, q.1), q.2) := by
  simp [marginalBC]

/-- Entrywise evaluation of `marginalA`. -/
@[simp]
theorem marginalA_apply [AddCommMonoid R] [Fintype B] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (a a' : A) :
    marginalA ρ a a' = ∑ b : B, ∑ c : C, ρ ((a, b), c) ((a', b), c) := by
  simp [marginalA]

/-- Entrywise evaluation of `marginalB`. -/
@[simp]
theorem marginalB_apply [AddCommMonoid R] [Fintype A] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (b b' : B) :
    marginalB ρ b b' = ∑ a : A, ∑ c : C, ρ ((a, b), c) ((a, b'), c) := by
  simp [marginalB]

/-- Entrywise evaluation of `marginalC`. -/
@[simp]
theorem marginalC_apply [AddCommMonoid R] [Fintype A] [Fintype B]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (c c' : C) :
    marginalC ρ c c' = ∑ a : A, ∑ b : B, ρ ((a, b), c) ((a, b), c') := by
  simp only [marginalC, marginalBC_apply, partialTraceLeft_apply]
  exact Finset.sum_comm

/-- Consistency of the $B$-marginal: $\mathrm{Tr}_A(\rho_{AB}) = \mathrm{Tr}_C(\rho_{BC})$. -/
theorem partialTraceRight_marginalBC [AddCommMonoid R] [Fintype A] [Fintype C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    Matrix.partialTraceRight (marginalBC ρ) = marginalB ρ := by
  ext b b'
  simp [marginalB_apply, Finset.sum_comm (γ := A)]

/-- Consistency of the $C$-marginal: $\mathrm{Tr}_{AB}(\rho_{ABC}) = \mathrm{Tr}_B(\rho_{BC})$. -/
theorem partialTraceLeft_marginalAB_eq_marginalC [AddCommMonoid R] [Fintype A] [Fintype B]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) :
    Matrix.partialTraceLeft ρ = marginalC ρ := by
  ext c c'
  simp [marginalC_apply, Fintype.sum_prod_type]

private lemma trace_submatrix_equiv_local {n m : Type*} [AddCommMonoid R] [Fintype n] [Fintype m]
    (e : n ≃ m) (M : Matrix m m R) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ M i i

/-- Partial-trace duality for $A \otimes I_{BC}$:
$\mathrm{Tr}(\rho_{ABC} (X_A \otimes I_{BC})) = \mathrm{Tr}(\rho_A X_A)$. -/
theorem trace_mul_kronAssocLeft_one [CommSemiring R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (X : Matrix A A R) :
    (ρ * kronAssocLeft X (1 : Matrix (B × C) (B × C) R)).trace = (marginalA ρ * X).trace := by
  rw [kronAssocLeft_one_eq_kronecker_one,
    ← Matrix.trace_partialTraceRight (m := A × B) (n := C),
    Matrix.partialTraceRight_mul_kronecker_one,
    ← Matrix.trace_partialTraceRight (m := A) (n := B),
    Matrix.partialTraceRight_mul_kronecker_one]
  rfl

/-- Partial-trace duality for $I_A \otimes Y_{BC}$:
$\mathrm{Tr}(\rho_{ABC} (I_A \otimes Y_{BC})) = \mathrm{Tr}(\rho_{BC} Y_{BC})$. -/
theorem trace_mul_one_kronAssocLeft [CommSemiring R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (Y : Matrix (B × C) (B × C) R) :
    (ρ * kronAssocLeft (1 : Matrix A A R) Y).trace = (marginalBC ρ * Y).trace := by
  let e := (Equiv.prodAssoc A B C).symm
  have htr : (ρ * kronAssocLeft (1 : Matrix A A R) Y).trace =
      ((ρ * kronAssocLeft (1 : Matrix A A R) Y).submatrix e e).trace :=
    (trace_submatrix_equiv_local e (ρ * kronAssocLeft (1 : Matrix A A R) Y)).symm
  rw [htr, ← submatrix_mul_equiv ρ (kronAssocLeft (1 : Matrix A A R) Y) e e e]
  have hsub : (kronAssocLeft (1 : Matrix A A R) Y).submatrix e e =
      (1 : Matrix A A R) ⊗ₖ Y := by
    ext ⟨a, bc⟩ ⟨a', bc'⟩
    simp [e, kronAssocLeft_def]
  rw [hsub, ← Matrix.trace_partialTraceLeft (m := A) (n := B × C),
    Matrix.partialTraceLeft_mul_one_kronecker]
  rfl

/-- Partial-trace duality for $I_{AB} \otimes Z_C$:
$\mathrm{Tr}(\rho_{ABC} (I_{AB} \otimes Z_C)) = \mathrm{Tr}(\rho_C Z_C)$. -/
theorem trace_mul_one_kronecker [CommSemiring R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (Z : Matrix C C R) :
    (ρ * ((1 : Matrix (A × B) (A × B) R) ⊗ₖ Z)).trace = (marginalC ρ * Z).trace := by
  rw [← Matrix.trace_partialTraceLeft (m := A × B) (n := C),
    Matrix.partialTraceLeft_mul_one_kronecker,
    partialTraceLeft_marginalAB_eq_marginalC]

/-- Partial-trace duality for $X_{AB} \otimes I_C$:
$\mathrm{Tr}(\rho_{ABC} (X_{AB} \otimes I_C)) = \mathrm{Tr}(\rho_{AB} X_{AB})$. -/
theorem trace_mul_kronecker_one [CommSemiring R] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C]
    (ρ : Matrix ((A × B) × C) ((A × B) × C) R) (X : Matrix (A × B) (A × B) R) :
    (ρ * (X ⊗ₖ (1 : Matrix C C R))).trace = (marginalAB ρ * X).trace := by
  rw [← Matrix.trace_partialTraceRight (m := A × B) (n := C),
    Matrix.partialTraceRight_mul_kronecker_one]
  rfl

section Positivity

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_finset_sum {ι m : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Matrix m m 𝕜} (hf : ∀ i ∈ s, (f i).PosDef) :
    (∑ i ∈ s, f i).PosDef := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Right partial trace preserves density-matrix membership. -/
theorem isDensityMatrix_partialTraceRight [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.partialTraceRight, by simp [hρ.trace]⟩

/-- Left partial trace preserves density-matrix membership. -/
theorem isDensityMatrix_partialTraceLeft [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨hρ.posSemidef.partialTraceLeft, by simp [hρ.trace]⟩

/-- The `AB`-marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginalAB [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (marginalAB ρ).IsDensityMatrix :=
  isDensityMatrix_partialTraceRight hρ

/-- The `BC`-marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginalBC [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (marginalBC ρ).IsDensityMatrix := by
  let e := (Equiv.prodAssoc A B C).symm
  have hsub : (ρ.submatrix e e).IsDensityMatrix :=
    isDensityMatrix_iff.mpr
      ⟨hρ.posSemidef.submatrix e, by rw [trace_submatrix_equiv_local]; exact hρ.trace⟩
  exact isDensityMatrix_partialTraceLeft hsub

/-- The `A`-marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginalA [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (marginalA ρ).IsDensityMatrix :=
  isDensityMatrix_partialTraceRight (isDensityMatrix_marginalAB hρ)

/-- The `B`-marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginalB [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (marginalB ρ).IsDensityMatrix :=
  isDensityMatrix_partialTraceLeft (isDensityMatrix_marginalAB hρ)

/-- The `C`-marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginalC [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    (marginalC ρ).IsDensityMatrix :=
  isDensityMatrix_partialTraceLeft (isDensityMatrix_marginalBC hρ)

/-- Right partial trace preserves positive definiteness when the traced-out index type is
nonempty. -/
theorem posDef_partialTraceRight [Fintype B] [Nonempty B]
    {Y : Matrix (A × B) (A × B) 𝕜} (hY : Y.PosDef) :
    Y.partialTraceRight.PosDef := by
  classical
  have hsum : Y.partialTraceRight = ∑ k : B, Y.submatrix (·, k) (·, k) := by
    ext i j; simp [Matrix.partialTraceRight_apply, Matrix.sum_apply]
  rw [hsum]
  exact posDef_finset_sum Finset.univ_nonempty fun k _ ↦
    hY.submatrix fun a₁ a₂ h ↦ (Prod.mk.inj h).1

/-- Left partial trace preserves positive definiteness when the traced-out index type is
nonempty. -/
theorem posDef_partialTraceLeft [Fintype A] [Nonempty A]
    {Y : Matrix (A × B) (A × B) 𝕜} (hY : Y.PosDef) :
    Y.partialTraceLeft.PosDef := by
  classical
  have hsum : Y.partialTraceLeft = ∑ k : A, Y.submatrix (k, ·) (k, ·) := by
    ext i j; simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  rw [hsum]
  exact posDef_finset_sum Finset.univ_nonempty fun k _ ↦
    hY.submatrix fun b₁ b₂ h ↦ (Prod.mk.inj h).2

/-- If `ρ` is a strictly positive definite density matrix on `A × B`, then `partialTraceRight ρ`
is a strictly positive definite density matrix on `A`. -/
theorem IsStrictDensityMatrix.partialTraceRight [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix ρ.partialTraceRight := by
  have hne : Nonempty (A × B) := hρ.nonempty
  have : Nonempty B := ⟨hne.some.2⟩
  exact ⟨posDef_partialTraceRight hρ.posDef, by simp [hρ.trace]⟩

/-- If `ρ` is a strictly positive definite density matrix on `A × B`, then `partialTraceLeft ρ`
is a strictly positive definite density matrix on `B`. -/
theorem IsStrictDensityMatrix.partialTraceLeft [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix ρ.partialTraceLeft := by
  have hne : Nonempty (A × B) := hρ.nonempty
  have : Nonempty A := ⟨hne.some.1⟩
  exact ⟨posDef_partialTraceLeft hρ.posDef, by simp [hρ.trace]⟩

/-- The `AB`-marginal of a strictly positive definite tripartite density matrix is a strictly
positive definite density matrix. -/
theorem IsStrictDensityMatrix.marginalAB [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix (marginalAB ρ) :=
  hρ.partialTraceRight

/-- The `BC`-marginal of a strictly positive definite tripartite density matrix is a strictly
positive definite density matrix. -/
theorem IsStrictDensityMatrix.marginalBC [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix (marginalBC ρ) := by
  have hne : Nonempty ((A × B) × C) := hρ.nonempty
  have : Nonempty A := ⟨hne.some.1.1⟩
  let e := (Equiv.prodAssoc A B C).symm
  have hsub : IsStrictDensityMatrix (ρ.submatrix e e) :=
    ⟨hρ.posDef.submatrix e.injective, by rw [trace_submatrix_equiv_local]; exact hρ.trace⟩
  exact hsub.partialTraceLeft

/-- The `A`-marginal of a strictly positive definite tripartite density matrix is a strictly
positive definite density matrix. -/
theorem IsStrictDensityMatrix.marginalA [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix (marginalA ρ) :=
  hρ.marginalAB.partialTraceRight

/-- The `B`-marginal of a strictly positive definite tripartite density matrix is a strictly
positive definite density matrix. -/
theorem IsStrictDensityMatrix.marginalB [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix (marginalB ρ) :=
  hρ.marginalAB.partialTraceLeft

/-- The `C`-marginal of a strictly positive definite tripartite density matrix is a strictly
positive definite density matrix. -/
theorem IsStrictDensityMatrix.marginalC [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    IsStrictDensityMatrix (marginalC ρ) :=
  hρ.marginalBC.partialTraceLeft

end Positivity

end Marginals

/-! ### Logarithm and Real-Power Identities for Inverses and Kronecker Products -/

section FunctionalCalculusHelpers

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For a positive definite matrix `P`, `log (P⁻¹) = -log P`. -/
theorem posDef_cfc_log_inv {P : Matrix m m 𝕜} (hP : P.PosDef) :
    cfc Real.log (P⁻¹) = -cfc Real.log P := by
  have h1 : P⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) P := by
    apply Matrix.inv_eq_right_inv
    have hfin : (spectrum ℝ P).Finite := P.finite_real_spectrum
    nth_rewrite 1 [← cfc_id' ℝ P hP.isHermitian.isSelfAdjoint]
    rw [← cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x⁻¹) P
      (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦ by
        have hrpos : 0 < r := (isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hr
        exact mul_inv_cancel₀ hrpos.ne',
      cfc_const (1 : ℝ) P, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [h1, ← cfc_comp (g := Real.log) (f := fun x : ℝ ↦ x⁻¹) P
    (hg := (P.finite_real_spectrum.image _).continuousOn _)
    (hf := P.finite_real_spectrum.continuousOn _),
    ← cfc_neg Real.log P]
  refine cfc_congr fun r hr ↦ ?_
  have hrpos : 0 < r := (isStrictlyPositive_iff_posDef.2 hP).spectrum_pos hr
  exact Real.log_inv r

/-- For a positive definite matrix `P` and real exponent `s`, `(P⁻¹) ^ s = P ^ (-s)`. -/
theorem posDef_rpow_inv {P : Matrix m m 𝕜} (hP : P.PosDef) (s : ℝ) :
    (P⁻¹) ^ s = P ^ (-s) := by
  rw [hP.inv.rpow_eq_exp_smul_cfc_log s, hP.rpow_eq_exp_smul_cfc_log (-s),
    posDef_cfc_log_inv hP, smul_neg, neg_smul]

/-- For a positive definite matrix `A` and real exponent `s`, `(A ⊗ₖ 1) ^ s = (A ^ s) ⊗ₖ 1`. -/
theorem rpow_kronecker_one {A : Matrix m m 𝕜} (hA : A.PosDef) (s : ℝ) :
    (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ s = (A ^ s) ⊗ₖ (1 : Matrix n n 𝕜) := by
  rw [CFC.rpow_eq_cfc_real (hA.posSemidef.kronecker PosSemidef.one).nonneg,
    CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, Matrix.cfc_kronecker_one]

/-- For a positive definite matrix `B` and real exponent `s`, `(1 ⊗ₖ B) ^ s = 1 ⊗ₖ (B ^ s)`. -/
theorem rpow_one_kronecker {B : Matrix n n 𝕜} (hB : B.PosDef) (s : ℝ) :
    ((1 : Matrix m m 𝕜) ⊗ₖ B) ^ s = (1 : Matrix m m 𝕜) ⊗ₖ (B ^ s) := by
  rw [CFC.rpow_eq_cfc_real (PosSemidef.one.kronecker hB.posSemidef).nonneg,
    CFC.rpow_eq_cfc_real hB.posSemidef.nonneg, Matrix.cfc_one_kronecker]

/-- For positive definite `A` and `B` and real exponent `s`, `(A ⊗ₖ B) ^ s = (A ^ s) ⊗ₖ (B ^ s)`. -/
theorem posDef_rpow_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (s : ℝ) :
    (A ⊗ₖ B) ^ s = (A ^ s) ⊗ₖ (B ^ s) := by
  have hcomm : Commute
      (s • (cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜)))
      (s • ((1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log B)) := by
    rw [Commute, SemiconjBy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (m × n) (m × n) 𝕜) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  rw [(hA.kronecker hB).rpow_eq_exp_smul_cfc_log s, PosDef.cfc_log_kronecker hA hB, smul_add,
    NormedSpace.exp_add_of_commute hcomm, ← cfc_kronecker_one, ← cfc_one_kronecker,
    ← (hA.kronecker .one).rpow_eq_exp_smul_cfc_log s,
    ← (PosDef.one.kronecker hB).rpow_eq_exp_smul_cfc_log s,
    rpow_kronecker_one hA, rpow_one_kronecker hB,
    ← mul_kronecker_mul, mul_one, one_mul]

/-- `kronAssocLeft 1` commutes with real powers of positive definite matrices. -/
theorem rpow_kronAssocLeft_one {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {Y : Matrix (B × C) (B × C) 𝕜} (hY : Y.PosDef) (s : ℝ) :
    (kronAssocLeft (1 : Matrix A A 𝕜) Y) ^ s =
      kronAssocLeft (1 : Matrix A A 𝕜) (Y ^ s) := by
  have h1Y : (kronAssocLeft (1 : Matrix A A 𝕜) Y).PosSemidef :=
    posSemidef_kronAssocLeft PosSemidef.one hY.posSemidef
  rw [CFC.rpow_eq_cfc_real h1Y.nonneg, CFC.rpow_eq_cfc_real hY.posSemidef.nonneg,
    cfc_kronAssocLeft_one]

/-- `cfc Real.log` distributes over `kronAssocLeft X Y` for positive definite `X` and `Y`. -/
theorem posDef_cfc_log_kronAssocLeft {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜} (hX : X.PosDef) (hY : Y.PosDef) :
    cfc Real.log (kronAssocLeft X Y) =
      kronAssocLeft (cfc Real.log X) (1 : Matrix (B × C) (B × C) 𝕜) +
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log Y) := by
  rw [cfc_kronAssocLeft_of_isHermitian Real.log hX.isHermitian hY.isHermitian,
    PosDef.cfc_log_kronecker hX hY]
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [kronAssocLeft_apply]

/-- `kronAssocLeft` distributes over real powers of positive definite matrices. -/
theorem posDef_rpow_kronAssocLeft {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {X : Matrix A A 𝕜} {Y : Matrix (B × C) (B × C) 𝕜} (hX : X.PosDef) (hY : Y.PosDef) (s : ℝ) :
    (kronAssocLeft X Y) ^ s = kronAssocLeft (X ^ s) (Y ^ s) := by
  rw [CFC.rpow_eq_cfc_real (posDef_kronAssocLeft hX hY).posSemidef.nonneg,
    cfc_kronAssocLeft_of_isHermitian (fun x : ℝ ↦ x ^ s) hX.isHermitian hY.isHermitian,
    ← CFC.rpow_eq_cfc_real (hX.posSemidef.kronecker hY.posSemidef).nonneg,
    posDef_rpow_kronecker hX hY s, kronAssocLeft_def]

end FunctionalCalculusHelpers

end Papers.arxiv_2211_13372
