module

/- Source paper attribution (adapted work):
   Adapted from: Slava Naprienko, "Integrability of the Six-Vertex Model and the Yang-Baxter
   Groupoid", arXiv:2210.14883 (v1), https://arxiv.org/abs/2210.14883.
   Copyright (c) 2022 Slava Naprienko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# Six-Vertex Matrices, Duals, Statistics, and Matrix Classes

Algebraic infrastructure of $4 \times 4$ six-vertex matrices, tensor-operator bridges on
$R^2 \otimes_R R^2$ and $(R^2 \otimes_R R^2) \otimes_R R^2$, projective six-vertex matrices in
$\mathrm{PGL}_4$, the dual matrix $u^*$, the spectral statistics
$\Delta_1, \Delta_2, \Delta, \Delta^{\mathrm{ff}}, \Delta^{\mathrm{cf}}$, and the eight matrix
classes from `arXiv:2210.14883v1`.

## Main declarations

* `SixVertex.stdBasis2`, `SixVertex.twoQubitBasis`, `SixVertex.threeQubitBasis`,
  `SixVertex.matToEnd`, `SixVertex.glToAut`, `SixVertex.mat8ToEnd3`, `SixVertex.pgl4ToProjEnd`.
* `SixVertex.ofWeights`, `SixVertex.wA1`, `SixVertex.wA2`, `SixVertex.wB1`, `SixVertex.wB2`,
  `SixVertex.wC1`, `SixVertex.wC2`, `SixVertex.IsSixVertexMat`, `SixVertex.det_ofWeights`,
  `SixVertex.isUnit_ofWeights_iff`.
* `SixVertex.sixVertexSubgroup`, `SixVertex.projSixVertexSubgroup`, `SixVertex.SixVertexS`,
  `SixVertex.SixVertexSTimes`, `SixVertex.ProjSixVertexS`, `SixVertex.ProjSixVertexSTimes`,
  `SixVertex.dualMat`, `SixVertex.dualGL`.
* `SixVertex.delta1`, `SixVertex.delta2`, `SixVertex.deltaPair`, `SixVertex.baxterDelta`,
  `SixVertex.deltaFF`, `SixVertex.deltaCF`, `SixVertex.projDelta1`, `SixVertex.projDelta2`,
  `SixVertex.projDeltaPair`, `SixVertex.delta1_inv`, `SixVertex.delta2_inv`.
* `SixVertex.IsDiagonal`, `SixVertex.IsFiveVertex`, `SixVertex.IsFreeFermionic`,
  `SixVertex.IsNonFreeFermionic`, `SixVertex.IsConstantField`, `SixVertex.IsNonConstantField`,
  `SixVertex.IsFieldFree`, `SixVertex.IsDegenerate`, `SixVertex.SixVertexNff`,
  `SixVertex.ProjSixVertexNff`.

## Source correspondence

* Section 2, Definition 2.1 (`\label{eq:sixvertex}`, lines 79–97): `SixVertex.ofWeights`,
  `SixVertex.IsSixVertexMat`, `SixVertex.sixVertexSubgroup`, `SixVertex.projSixVertexSubgroup`,
  `SixVertex.twoQubitBasis`, `SixVertex.matToEnd`, `SixVertex.pgl4ToProjEnd`,
  `SixVertex.det_ofWeights`.
* Section 2, dual matrix and loci $S, S^\times$ (lines 99–117, 129): `SixVertex.dualMat`,
  `SixVertex.dualGL`, `SixVertex.mul_dualMat`, `SixVertex.adjugate_eq_smul_dualMat`,
  `SixVertex.mk_dualGL`, `SixVertex.SixVertexS`, `SixVertex.SixVertexSTimes`,
  `SixVertex.ProjSixVertexS`, `SixVertex.ProjSixVertexSTimes`.
* Section 2, statistics, Remark 2.4, Corollary 2.5, and $\Delta^{\mathrm{ff}}, \Delta^{\mathrm{cf}}$
  (lines 209–241, 284–287): `SixVertex.delta1`, `SixVertex.delta2`, `SixVertex.deltaPair`,
  `SixVertex.baxterDelta`, `SixVertex.delta1_inv`, `SixVertex.delta2_inv`, `SixVertex.deltaFF`,
  `SixVertex.deltaCF`, `SixVertex.projDelta1`, `SixVertex.projDelta2`, `SixVertex.projDeltaPair`.
* Section 2, matrix classes and Section 4.2 locus $S_{\mathrm{nff}}$ (lines 243–247, 306–318,
  608–609): `SixVertex.IsDiagonal`, `SixVertex.IsFiveVertex`, `SixVertex.IsFreeFermionic`,
  `SixVertex.IsNonFreeFermionic`, `SixVertex.IsConstantField`, `SixVertex.IsNonConstantField`,
  `SixVertex.IsFieldFree`, `SixVertex.IsDegenerate`, `SixVertex.SixVertexNff`,
  `SixVertex.ProjSixVertexNff`.

## Formalization notes

* Section 2, line 99 vs. lines 100–115 (`arXiv:2210.14883v1`): line 99 describes $u^*$ in prose as
  $\det(u) u^{-1}$, while lines 100–115 divide by $a_1(u) a_2(u)$ so $\mathrm{adj}(u) =
  a_1(u) a_2(u) u^*$ (`SixVertex.adjugate_eq_smul_dualMat`) and $[u^*] = [u]^{-1}$ in
  $\mathrm{PGL}_4$ (`SixVertex.mk_dualGL`).
* Section 2, proof of Corollary 2.5, lines 237–238 (`arXiv:2210.14883v1`): the ratio prefactors in
  $\Delta_1(u^{-1})$ and $\Delta_2(u^{-1})$ are transposed; for $u \in S^\times$,
  $\Delta_1(u^{-1}) = (a_1(u)/a_2(u))\Delta_1(u)$ (`SixVertex.delta1_inv`) and $\Delta_2(u^{-1}) =
  (a_2(u)/a_1(u))\Delta_2(u)$ (`SixVertex.delta2_inv`), refuted over $\mathbb{C}$ by
  `SixVertex.counterexampleU` (`SixVertex.counterexample_delta1_inv_ne`,
  `SixVertex.counterexample_delta2_inv_ne`).
-/

open scoped MatrixGroups TensorProduct

@[expose] public section

namespace Papers.arxiv_2210_14883.SixVertex

private lemma coe_mul_scalar {R : Type*} [CommRing R] (u : GL (Fin 4) R) (c : Rˣ) :
    (u * Matrix.GeneralLinearGroup.scalar (Fin 4) c).1 = c.1 • u.1 := by
  ext i j; simp [Matrix.mul_diagonal, mul_comm]

/-! ### 1. Canonical Bases and Operator Bridges -/

section BasesAndOperators

section CommRing
variable (R : Type*) [CommRing R]

/-- Standard ordered basis $e_0, e_1$ of $R^2 = (\mathrm{Fin}\,2 \to R)$. -/
noncomputable def stdBasis2 : Module.Basis (Fin 2) R (Fin 2 → R) := Pi.basisFun R (Fin 2)
theorem stdBasis2_def : stdBasis2 R = Pi.basisFun R (Fin 2) := rfl
@[simp, grind =] theorem stdBasis2_apply (i : Fin 2) : stdBasis2 R i = Pi.single i 1 := by
  simp [stdBasis2]

/-- Ordered basis $e_0 \otimes e_0, e_0 \otimes e_1, e_1 \otimes e_0, e_1 \otimes e_1$ of
$R^2 \otimes_R R^2$. -/
noncomputable def twoQubitBasis : Module.Basis (Fin 4) R ((Fin 2 → R) ⊗[R] (Fin 2 → R)) :=
  ((stdBasis2 R).tensorProduct (stdBasis2 R)).reindex (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)
theorem twoQubitBasis_def : twoQubitBasis R =
    ((stdBasis2 R).tensorProduct (stdBasis2 R)).reindex
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) := rfl
/-- Evaluation of `twoQubitBasis` at a product index `finProdFinEquiv (i, j)`. -/
theorem twoQubitBasis_finProdFinEquiv (i j : Fin 2) :
    twoQubitBasis R ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (i, j)) =
      stdBasis2 R i ⊗ₜ[R] stdBasis2 R j := by simp [twoQubitBasis]
@[simp, grind =] theorem twoQubitBasis_zero :
    twoQubitBasis R 0 = stdBasis2 R 0 ⊗ₜ[R] stdBasis2 R 0 := twoQubitBasis_finProdFinEquiv R 0 0
@[simp, grind =] theorem twoQubitBasis_one :
    twoQubitBasis R 1 = stdBasis2 R 0 ⊗ₜ[R] stdBasis2 R 1 := twoQubitBasis_finProdFinEquiv R 0 1
@[simp, grind =] theorem twoQubitBasis_two :
    twoQubitBasis R 2 = stdBasis2 R 1 ⊗ₜ[R] stdBasis2 R 0 := twoQubitBasis_finProdFinEquiv R 1 0
@[simp, grind =] theorem twoQubitBasis_three :
    twoQubitBasis R 3 = stdBasis2 R 1 ⊗ₜ[R] stdBasis2 R 1 := twoQubitBasis_finProdFinEquiv R 1 1

/-- Algebra isomorphism between $4 \times 4$ matrices and $\mathrm{End}_R(R^2 \otimes_R R^2)$. -/
noncomputable def matToEnd :
    Matrix (Fin 4) (Fin 4) R ≃ₐ[R] Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R)) :=
  Matrix.toLinAlgEquiv (twoQubitBasis R)
theorem matToEnd_def : matToEnd R = Matrix.toLinAlgEquiv (twoQubitBasis R) := rfl
@[simp, grind =] theorem matToEnd_apply_twoQubitBasis (M : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    matToEnd R M (twoQubitBasis R j) = ∑ i : Fin 4, M i j • twoQubitBasis R i :=
  Matrix.toLin_self (twoQubitBasis R) (twoQubitBasis R) M j
theorem matToEnd_symm_apply (f : Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) (i j : Fin 4) :
    (matToEnd R).symm f i j = (twoQubitBasis R).repr (f (twoQubitBasis R j)) i :=
  LinearMap.toMatrixAlgEquiv_apply (twoQubitBasis R) f i j

/-- Group isomorphism between $\mathrm{GL}_4(R)$ and $(\mathrm{End}_R(R^2 \otimes_R R^2))^\times$.
-/
noncomputable def glToAut : GL (Fin 4) R ≃* (Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R)))ˣ :=
  Units.mapEquiv (matToEnd R).toMulEquiv
theorem glToAut_def : glToAut R = Units.mapEquiv (matToEnd R).toMulEquiv := rfl
@[simp, grind =] theorem coe_glToAut (g : GL (Fin 4) R) :
    ((glToAut R g : (Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R)))ˣ) :
      Module.End R ((Fin 2 → R) ⊗[R] (Fin 2 → R))) = matToEnd R g.1 := rfl

/-- Ordered basis of $(R^2 \otimes_R R^2) \otimes_R R^2$ indexed by $\mathrm{Fin}\,8$. -/
noncomputable def threeQubitBasis :
    Module.Basis (Fin 8) R (((Fin 2 → R) ⊗[R] (Fin 2 → R)) ⊗[R] (Fin 2 → R)) :=
  ((twoQubitBasis R).tensorProduct (stdBasis2 R)).reindex
    (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8)
theorem threeQubitBasis_def : threeQubitBasis R =
    ((twoQubitBasis R).tensorProduct (stdBasis2 R)).reindex
      (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) := rfl
/-- Evaluation of `threeQubitBasis` at a product index `finProdFinEquiv (k, l)`. -/
theorem threeQubitBasis_finProdFinEquiv (k : Fin 4) (l : Fin 2) :
    threeQubitBasis R ((finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8) (k, l)) =
      twoQubitBasis R k ⊗ₜ[R] stdBasis2 R l := by simp [threeQubitBasis]

/-- Algebra isomorphism between $8 \times 8$ matrices and
$\mathrm{End}_R((R^2 \otimes_R R^2) \otimes_R R^2)$. -/
noncomputable def mat8ToEnd3 :
    Matrix (Fin 8) (Fin 8) R ≃ₐ[R]
      Module.End R (((Fin 2 → R) ⊗[R] (Fin 2 → R)) ⊗[R] (Fin 2 → R)) :=
  Matrix.toLinAlgEquiv (threeQubitBasis R)
theorem mat8ToEnd3_def : mat8ToEnd3 R = Matrix.toLinAlgEquiv (threeQubitBasis R) := rfl
@[simp, grind =] theorem mat8ToEnd3_apply_threeQubitBasis
    (M : Matrix (Fin 8) (Fin 8) R) (j : Fin 8) :
    mat8ToEnd3 R M (threeQubitBasis R j) = ∑ i : Fin 8, M i j • threeQubitBasis R i :=
  Matrix.toLin_self (threeQubitBasis R) (threeQubitBasis R) M j
theorem mat8ToEnd3_symm_apply
    (f : Module.End R (((Fin 2 → R) ⊗[R] (Fin 2 → R)) ⊗[R] (Fin 2 → R))) (i j : Fin 8) :
    (mat8ToEnd3 R).symm f i j = (threeQubitBasis R).repr (f (threeQubitBasis R j)) i :=
  LinearMap.toMatrixAlgEquiv_apply (threeQubitBasis R) f i j
end CommRing

/-- Every $g \in \mathrm{GL}_4(K)$ maps via `matToEnd K` to a nonzero endomorphism. -/
theorem matToEnd_coe_ne_zero {K : Type*} [Field K] (g : GL (Fin 4) K) :
    matToEnd K g.1 ≠ 0 := fun h ↦
  g.ne_zero ((matToEnd K).injective (h.trans (map_zero (matToEnd K)).symm))

/-- Canonical embedding of $\mathrm{PGL}_4(K)$ into $\mathbb{P}(\mathrm{End}_K(K^2 \otimes_K
K^2))$. -/
noncomputable def pgl4ToProjEnd (K : Type*) [Field K] :
    PGL(4, K) → Projectivization K (Module.End K ((Fin 2 → K) ⊗[K] (Fin 2 → K))) :=
  Quotient.lift
    (fun g : GL (Fin 4) K ↦ Projectivization.mk K (matToEnd K g.1) (matToEnd_coe_ne_zero g))
    (fun g₁ g₂ h ↦ by
      obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨c⁻¹, by rw [coe_mul_scalar, _root_.map_smul, ← Units.smul_def, inv_smul_smul]⟩)

@[simp, grind =] theorem pgl4ToProjEnd_mk {K : Type*} [Field K] (g : GL (Fin 4) K) :
    pgl4ToProjEnd K (Matrix.ProjGenLinGroup.mk g) =
      Projectivization.mk K (matToEnd K g.1) (matToEnd_coe_ne_zero g) := rfl

/-- The canonical map `pgl4ToProjEnd K` into $\mathbb{P}(\mathrm{End}_K(K^2 \otimes_K K^2))$ is
injective. -/
theorem pgl4ToProjEnd_injective (K : Type*) [Field K] :
    Function.Injective (pgl4ToProjEnd K) := by
  intro p₁ p₂ hp
  induction p₁ using Matrix.ProjGenLinGroup.induction_on with | mk g₁ =>
  induction p₂ using Matrix.ProjGenLinGroup.induction_on with | mk g₂ =>
  simp only [pgl4ToProjEnd_mk, Projectivization.mk_eq_mk_iff] at hp
  obtain ⟨c, hc⟩ := hp; rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  have hg : c.1 • g₂.1 = g₁.1 := (matToEnd K).injective (by simpa [Units.smul_def] using hc)
  have hgs : g₂ * Matrix.GeneralLinearGroup.scalar (Fin 4) c = g₁ :=
    Units.ext ((coe_mul_scalar g₂ c).trans hg)
  exact ⟨c⁻¹, by rw [← hgs, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩
end BasesAndOperators

/-! ### 2. Six-Vertex $4 \times 4$ Matrices, Weights, and Determinant -/

section Extractors
variable {R : Type*}

/-- Top-left weight $a_1(M) = M_{0, 0}$ of a $4 \times 4$ matrix. -/
def wA1 (M : Matrix (Fin 4) (Fin 4) R) : R := M 0 0
/-- Bottom-right weight $a_2(M) = M_{3, 3}$ of a $4 \times 4$ matrix. -/
def wA2 (M : Matrix (Fin 4) (Fin 4) R) : R := M 3 3
/-- Off-diagonal weight $b_1(M) = M_{1, 2}$ of a $4 \times 4$ matrix. -/
def wB1 (M : Matrix (Fin 4) (Fin 4) R) : R := M 1 2
/-- Off-diagonal weight $b_2(M) = M_{2, 1}$ of a $4 \times 4$ matrix. -/
def wB2 (M : Matrix (Fin 4) (Fin 4) R) : R := M 2 1
/-- Central diagonal weight $c_1(M) = M_{1, 1}$ of a $4 \times 4$ matrix. -/
def wC1 (M : Matrix (Fin 4) (Fin 4) R) : R := M 1 1
/-- Central diagonal weight $c_2(M) = M_{2, 2}$ of a $4 \times 4$ matrix. -/
def wC2 (M : Matrix (Fin 4) (Fin 4) R) : R := M 2 2

theorem wA1_def (M : Matrix (Fin 4) (Fin 4) R) : wA1 M = M 0 0 := rfl
theorem wA2_def (M : Matrix (Fin 4) (Fin 4) R) : wA2 M = M 3 3 := rfl
theorem wB1_def (M : Matrix (Fin 4) (Fin 4) R) : wB1 M = M 1 2 := rfl
theorem wB2_def (M : Matrix (Fin 4) (Fin 4) R) : wB2 M = M 2 1 := rfl
theorem wC1_def (M : Matrix (Fin 4) (Fin 4) R) : wC1 M = M 1 1 := rfl
theorem wC2_def (M : Matrix (Fin 4) (Fin 4) R) : wC2 M = M 2 2 := rfl

section SMul
variable {S : Type*} [SMul S R] (c : S) (M : Matrix (Fin 4) (Fin 4) R)
@[simp, grind =] theorem wA1_smul : wA1 (c • M) = c • wA1 M := rfl
@[simp, grind =] theorem wA2_smul : wA2 (c • M) = c • wA2 M := rfl
@[simp, grind =] theorem wB1_smul : wB1 (c • M) = c • wB1 M := rfl
@[simp, grind =] theorem wB2_smul : wB2 (c • M) = c • wB2 M := rfl
@[simp, grind =] theorem wC1_smul : wC1 (c • M) = c • wC1 M := rfl
@[simp, grind =] theorem wC2_smul : wC2 (c • M) = c • wC2 M := rfl
end SMul
end Extractors

section MatricesAndWeights
variable {R : Type*} [CommRing R]

/-- Six-vertex $4 \times 4$ matrix with corner weights $a_1, a_2$ and central block
$\begin{pmatrix} c_1 & b_1 \\ b_2 & c_2 \end{pmatrix}$. -/
def ofWeights (a₁ a₂ b₁ b₂ c₁ c₂ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a₁ | 1, 1 => c₁ | 1, 2 => b₁ | 2, 1 => b₂ | 2, 2 => c₂ | 3, 3 => a₂ | _, _ => 0

section WeightSimp
variable (a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' r : R) (M N : Matrix (Fin 4) (Fin 4) R)
@[simp, grind =] theorem wA1_ofWeights : wA1 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = a₁ := rfl
@[simp, grind =] theorem wA2_ofWeights : wA2 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = a₂ := rfl
@[simp, grind =] theorem wB1_ofWeights : wB1 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = b₁ := rfl
@[simp, grind =] theorem wB2_ofWeights : wB2 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = b₂ := rfl
@[simp, grind =] theorem wC1_ofWeights : wC1 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = c₁ := rfl
@[simp, grind =] theorem wC2_ofWeights : wC2 (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) = c₂ := rfl
@[simp, grind =] theorem wA1_zero : wA1 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wA2_zero : wA2 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wB1_zero : wB1 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wB2_zero : wB2 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wC1_zero : wC1 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wC2_zero : wC2 (0 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wA1_one : wA1 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := rfl
@[simp, grind =] theorem wA2_one : wA2 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := rfl
@[simp, grind =] theorem wB1_one : wB1 (1 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wB2_one : wB2 (1 : Matrix (Fin 4) (Fin 4) R) = 0 := rfl
@[simp, grind =] theorem wC1_one : wC1 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := rfl
@[simp, grind =] theorem wC2_one : wC2 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := rfl
@[simp, grind =] theorem wA1_add : wA1 (M + N) = wA1 M + wA1 N := rfl
@[simp, grind =] theorem wA2_add : wA2 (M + N) = wA2 M + wA2 N := rfl
@[simp, grind =] theorem wB1_add : wB1 (M + N) = wB1 M + wB1 N := rfl
@[simp, grind =] theorem wB2_add : wB2 (M + N) = wB2 M + wB2 N := rfl
@[simp, grind =] theorem wC1_add : wC1 (M + N) = wC1 M + wC1 N := rfl
@[simp, grind =] theorem wC2_add : wC2 (M + N) = wC2 M + wC2 N := rfl
@[simp, grind =] theorem wA1_neg : wA1 (-M) = -wA1 M := rfl
@[simp, grind =] theorem wA2_neg : wA2 (-M) = -wA2 M := rfl
@[simp, grind =] theorem wB1_neg : wB1 (-M) = -wB1 M := rfl
@[simp, grind =] theorem wB2_neg : wB2 (-M) = -wB2 M := rfl
@[simp, grind =] theorem wC1_neg : wC1 (-M) = -wC1 M := rfl
@[simp, grind =] theorem wC2_neg : wC2 (-M) = -wC2 M := rfl
@[simp, grind =] theorem wA1_sub : wA1 (M - N) = wA1 M - wA1 N := rfl
@[simp, grind =] theorem wA2_sub : wA2 (M - N) = wA2 M - wA2 N := rfl
@[simp, grind =] theorem wB1_sub : wB1 (M - N) = wB1 M - wB1 N := rfl
@[simp, grind =] theorem wB2_sub : wB2 (M - N) = wB2 M - wB2 N := rfl
@[simp, grind =] theorem wC1_sub : wC1 (M - N) = wC1 M - wC1 N := rfl
@[simp, grind =] theorem wC2_sub : wC2 (M - N) = wC2 M - wC2 N := rfl
@[simp, grind =] theorem ofWeights_zero : ofWeights (0 : R) 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] theorem ofWeights_one : ofWeights (1 : R) 1 0 0 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem ofWeights_add : ofWeights a₁ a₂ b₁ b₂ c₁ c₂ + ofWeights a₁' a₂' b₁' b₂' c₁' c₂' =
    ofWeights (a₁ + a₁') (a₂ + a₂') (b₁ + b₁') (b₂ + b₂') (c₁ + c₁') (c₂ + c₂') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofWeights]
theorem ofWeights_neg : -ofWeights a₁ a₂ b₁ b₂ c₁ c₂ =
    ofWeights (-a₁) (-a₂) (-b₁) (-b₂) (-c₁) (-c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofWeights]
theorem ofWeights_sub : ofWeights a₁ a₂ b₁ b₂ c₁ c₂ - ofWeights a₁' a₂' b₁' b₂' c₁' c₂' =
    ofWeights (a₁ - a₁') (a₂ - a₂') (b₁ - b₁') (b₂ - b₂') (c₁ - c₁') (c₂ - c₂') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofWeights]
theorem ofWeights_smul : r • ofWeights a₁ a₂ b₁ b₂ c₁ c₂ =
    ofWeights (r * a₁) (r * a₂) (r * b₁) (r * b₂) (r * c₁) (r * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ofWeights]
/-- Explicit multiplication law for two six-vertex matrices constructed via `ofWeights`. -/
@[simp, grind =] theorem ofWeights_mul_ofWeights :
    ofWeights a₁ a₂ b₁ b₂ c₁ c₂ * ofWeights a₁' a₂' b₁' b₂' c₁' c₂' =
      ofWeights (a₁ * a₁') (a₂ * a₂') (c₁ * b₁' + b₁ * c₂') (b₂ * c₁' + c₂ * b₂')
        (c₁ * c₁' + b₁ * b₂') (b₂ * b₁' + c₂ * c₂') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, ofWeights]
end WeightSimp

/-- Predicate characterizing $4 \times 4$ matrices of six-vertex block form. -/
def IsSixVertexMat (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M = ofWeights (wA1 M) (wA2 M) (wB1 M) (wB2 M) (wC1 M) (wC2 M)
theorem isSixVertexMat_def (M : Matrix (Fin 4) (Fin 4) R) :
    IsSixVertexMat M ↔ M = ofWeights (wA1 M) (wA2 M) (wB1 M) (wB2 M) (wC1 M) (wC2 M) := Iff.rfl
theorem IsSixVertexMat.eq {M : Matrix (Fin 4) (Fin 4) R} (hM : IsSixVertexMat M) :
    M = ofWeights (wA1 M) (wA2 M) (wB1 M) (wB2 M) (wC1 M) (wC2 M) := hM

/-- A $4 \times 4$ matrix has six-vertex form iff all ten off-block entries vanish. -/
theorem isSixVertexMat_iff_entries (M : Matrix (Fin 4) (Fin 4) R) :
    IsSixVertexMat M ↔ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 0 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 3 = 0 ∧ M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = 0 := by
  refine ⟨fun hM ↦ by rw [hM.eq]; simp [ofWeights],
    fun ⟨h01, h02, h03, h10, h13, h20, h23, h30, h31, h32⟩ ↦ ?_⟩
  rw [isSixVertexMat_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [ofWeights, wA1, wA2, wB1, wB2, wC1, wC2, h01, h02, h03, h10, h13, h20, h23, h30, h31, h32]

/-- Two six-vertex matrices are equal if all six of their weights agree. -/
theorem IsSixVertexMat.ext {M N : Matrix (Fin 4) (Fin 4) R}
    (hM : IsSixVertexMat M) (hN : IsSixVertexMat N)
    (ha1 : wA1 M = wA1 N) (ha2 : wA2 M = wA2 N) (hb1 : wB1 M = wB1 N) (hb2 : wB2 M = wB2 N)
    (hc1 : wC1 M = wC1 N) (hc2 : wC2 M = wC2 N) : M = N := by
  rw [hM.eq, hN.eq, ha1, ha2, hb1, hb2, hc1, hc2]

@[simp] theorem isSixVertexMat_ofWeights (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    IsSixVertexMat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) := by simp [IsSixVertexMat]
@[simp] theorem isSixVertexMat_zero : IsSixVertexMat (0 : Matrix (Fin 4) (Fin 4) R) := by
  rw [← ofWeights_zero]; exact isSixVertexMat_ofWeights 0 0 0 0 0 0
@[simp] theorem isSixVertexMat_one : IsSixVertexMat (1 : Matrix (Fin 4) (Fin 4) R) := by
  rw [← ofWeights_one]; exact isSixVertexMat_ofWeights 1 1 0 0 1 1
theorem isSixVertexMat_diagonal (d : Fin 4 → R) : IsSixVertexMat (Matrix.diagonal d) := by
  rw [isSixVertexMat_iff_entries]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

section Closure
variable {M N : Matrix (Fin 4) (Fin 4) R}
theorem IsSixVertexMat.add (hM : IsSixVertexMat M) (hN : IsSixVertexMat N) :
    IsSixVertexMat (M + N) := by rw [hM.eq, hN.eq, ofWeights_add]; exact isSixVertexMat_ofWeights ..
theorem IsSixVertexMat.neg (hM : IsSixVertexMat M) : IsSixVertexMat (-M) := by
  rw [hM.eq, ofWeights_neg]; exact isSixVertexMat_ofWeights ..
theorem IsSixVertexMat.sub (hM : IsSixVertexMat M) (hN : IsSixVertexMat N) :
    IsSixVertexMat (M - N) := by rw [hM.eq, hN.eq, ofWeights_sub]; exact isSixVertexMat_ofWeights ..
theorem IsSixVertexMat.smul (r : R) (hM : IsSixVertexMat M) : IsSixVertexMat (r • M) := by
  rw [hM.eq, ofWeights_smul]; exact isSixVertexMat_ofWeights ..
theorem IsSixVertexMat.mul (hM : IsSixVertexMat M) (hN : IsSixVertexMat N) :
    IsSixVertexMat (M * N) := by
  rw [hM.eq, hN.eq, ofWeights_mul_ofWeights]; exact isSixVertexMat_ofWeights ..
/-- Determinant of any matrix satisfying `IsSixVertexMat` in terms of its six weights. -/
theorem IsSixVertexMat.det (hM : IsSixVertexMat M) :
    M.det = wA1 M * wA2 M * (wC1 M * wC2 M - wB1 M * wB2 M) := by
  conv_lhs => rw [hM.eq]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, ofWeights]; ring
end Closure

/-- Determinant formula $\det(u) = a_1 a_2 (c_1 c_2 - b_1 b_2)$ for a six-vertex matrix. -/
@[simp, grind =] theorem det_ofWeights (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    (ofWeights a₁ a₂ b₁ b₂ c₁ c₂).det = a₁ * a₂ * (c₁ * c₂ - b₁ * b₂) :=
  (isSixVertexMat_ofWeights ..).det

/-- Explicit adjugate of `ofWeights a₁ a₂ b₁ b₂ c₁ c₂` over any commutative ring. -/
theorem adjugate_ofWeights (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    Matrix.adjugate (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) =
      ofWeights (a₂ * (c₁ * c₂ - b₁ * b₂)) (a₁ * (c₁ * c₂ - b₁ * b₂))
        (-(a₁ * a₂ * b₁)) (-(a₁ * a₂ * b₂)) (a₁ * a₂ * c₂) (a₁ * a₂ * c₁) := by
  ext i j; rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, ofWeights, Matrix.of_apply] <;> norm_num [ofWeights] <;> ring

theorem IsSixVertexMat.adjugate {M : Matrix (Fin 4) (Fin 4) R} (hM : IsSixVertexMat M) :
    IsSixVertexMat (Matrix.adjugate M) := by
  rw [hM.eq, adjugate_ofWeights]; exact isSixVertexMat_ofWeights ..

/-- Invertibility criterion for `ofWeights a₁ a₂ b₁ b₂ c₁ c₂` over a commutative ring. -/
theorem isUnit_ofWeights_iff (a₁ a₂ b₁ b₂ c₁ c₂ : R) :
    IsUnit (ofWeights a₁ a₂ b₁ b₂ c₁ c₂) ↔
      IsUnit a₁ ∧ IsUnit a₂ ∧ IsUnit (c₁ * c₂ - b₁ * b₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_ofWeights, IsUnit.mul_iff, IsUnit.mul_iff, and_assoc]
end MatricesAndWeights

/-! ### 3. Subgroups, Weight Loci in $\mathrm{GL}_4$ and $\mathrm{PGL}_4$, and Dual Matrix $u^*$ -/

section SubgroupsAndDual
section CommRing
variable {R : Type*} [CommRing R]

variable (R) in
/-- The subgroup of invertible $4 \times 4$ six-vertex matrices in $\mathrm{GL}_4(R)$. -/
def sixVertexSubgroup : Subgroup (GL (Fin 4) R) where
  carrier := {u : GL (Fin 4) R | IsSixVertexMat u.1}
  one_mem' := isSixVertexMat_one
  mul_mem' hu hv := hu.mul hv
  inv_mem' {u} hu := by
    have hadj : Matrix.adjugate u.1 = u.det.1 • (u⁻¹ : GL (Fin 4) R).1 := by
      calc Matrix.adjugate u.1 = (u⁻¹ : GL (Fin 4) R).1 * (u.1 * Matrix.adjugate u.1) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
        _ = u.det.1 • (u⁻¹ : GL (Fin 4) R).1 := by rw [Matrix.mul_adjugate]; simp
    change IsSixVertexMat (u⁻¹ : GL (Fin 4) R).1
    rw [show (u⁻¹ : GL (Fin 4) R).1 = (u.det⁻¹ : Rˣ).1 • Matrix.adjugate u.1 by
      rw [hadj, smul_smul, Units.inv_mul, one_smul]]; exact hu.adjugate.smul _

@[simp, grind =] theorem mem_sixVertexSubgroup_iff {u : GL (Fin 4) R} :
    u ∈ sixVertexSubgroup R ↔ IsSixVertexMat u.1 := Iff.rfl
theorem scalar_mem_sixVertexSubgroup (c : Rˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) c ∈ sixVertexSubgroup R := isSixVertexMat_diagonal _

variable (R) in
/-- The subgroup of projective six-vertex matrices in $\mathrm{PGL}_4(R)$. -/
def projSixVertexSubgroup : Subgroup PGL(4, R) :=
  (sixVertexSubgroup R).map Matrix.ProjGenLinGroup.mk
variable (R) in
theorem projSixVertexSubgroup_def :
    projSixVertexSubgroup R = (sixVertexSubgroup R).map Matrix.ProjGenLinGroup.mk := rfl
@[simp, grind =] theorem mk_mem_projSixVertexSubgroup_iff {u : GL (Fin 4) R} :
    Matrix.ProjGenLinGroup.mk u ∈ projSixVertexSubgroup R ↔ u ∈ sixVertexSubgroup R := by
  refine ⟨fun h ↦ ?_, Subgroup.mem_map_of_mem Matrix.ProjGenLinGroup.mk⟩
  rcases Subgroup.mem_map.mp h with ⟨v, hv, hvu⟩
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hvu
  exact (sixVertexSubgroup R).mul_mem hv (scalar_mem_sixVertexSubgroup c)
end CommRing

section Field
variable {K : Type*} [Field K]
theorem wA1_ne_zero_of_mem_sixVertexSubgroup {u : GL (Fin 4) K} (hu : u ∈ sixVertexSubgroup K) :
    wA1 u.1 ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul (hu.det ▸ Matrix.GeneralLinearGroup.det_ne_zero u))
theorem wA2_ne_zero_of_mem_sixVertexSubgroup {u : GL (Fin 4) K} (hu : u ∈ sixVertexSubgroup K) :
    wA2 u.1 ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul (hu.det ▸ Matrix.GeneralLinearGroup.det_ne_zero u))
theorem wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup {u : GL (Fin 4) K}
    (hu : u ∈ sixVertexSubgroup K) : wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1 ≠ 0 :=
  right_ne_zero_of_mul (hu.det ▸ Matrix.GeneralLinearGroup.det_ne_zero u)

/-- Dual six-vertex matrix $u^*$ of $M$ over $K$ with corner weights $(c_1 c_2 - b_1 b_2)/a_i$. -/
def dualMat (M : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K :=
  ofWeights ((wC1 M * wC2 M - wB1 M * wB2 M) / wA1 M)
    ((wC1 M * wC2 M - wB1 M * wB2 M) / wA2 M) (-wB1 M) (-wB2 M) (wC2 M) (wC1 M)

section DualSimp
variable (M : Matrix (Fin 4) (Fin 4) K)
theorem dualMat_def : dualMat M = ofWeights ((wC1 M * wC2 M - wB1 M * wB2 M) / wA1 M)
    ((wC1 M * wC2 M - wB1 M * wB2 M) / wA2 M) (-wB1 M) (-wB2 M) (wC2 M) (wC1 M) := rfl
@[simp] theorem isSixVertexMat_dualMat : IsSixVertexMat (dualMat M) := isSixVertexMat_ofWeights ..
@[simp, grind =] theorem wA1_dualMat : wA1 (dualMat M) = (wC1 M * wC2 M - wB1 M * wB2 M) / wA1 M :=
  rfl
@[simp, grind =] theorem wA2_dualMat : wA2 (dualMat M) = (wC1 M * wC2 M - wB1 M * wB2 M) / wA2 M :=
  rfl
@[simp, grind =] theorem wB1_dualMat : wB1 (dualMat M) = -wB1 M := rfl
@[simp, grind =] theorem wB2_dualMat : wB2 (dualMat M) = -wB2 M := rfl
@[simp, grind =] theorem wC1_dualMat : wC1 (dualMat M) = wC2 M := rfl
@[simp, grind =] theorem wC2_dualMat : wC2 (dualMat M) = wC1 M := rfl
end DualSimp

@[simp, grind =] theorem dualMat_smul_unit (c : Kˣ) (M : Matrix (Fin 4) (Fin 4) K) :
    dualMat (c.1 • M) = c.1 • dualMat M := by
  rw [dualMat_def, dualMat_def, ofWeights_smul]; congr 1
  · simp only [wC1_smul, wC2_smul, wB1_smul, wB2_smul, wA1_smul, smul_eq_mul]
    rw [show c.1 * wC1 M * (c.1 * wC2 M) - c.1 * wB1 M * (c.1 * wB2 M) =
      c.1 * (c.1 * (wC1 M * wC2 M - wB1 M * wB2 M)) by ring,
      mul_div_mul_left _ _ c.ne_zero, mul_div_assoc]
  · simp only [wC1_smul, wC2_smul, wB1_smul, wB2_smul, wA2_smul, smul_eq_mul]
    rw [show c.1 * wC1 M * (c.1 * wC2 M) - c.1 * wB1 M * (c.1 * wB2 M) =
      c.1 * (c.1 * (wC1 M * wC2 M - wB1 M * wB2 M)) by ring,
      mul_div_mul_left _ _ c.ne_zero, mul_div_assoc]
  · simp [mul_neg]
  · simp [mul_neg]

/-- Defining relation $a_1(M) a_1(M^*) = c_1(M) c_2(M) - b_1(M) b_2(M)$ when $a_1(M) \neq 0$. -/
theorem mul_wA1_dualMat {M : Matrix (Fin 4) (Fin 4) K} (ha1 : wA1 M ≠ 0) :
    wA1 M * wA1 (dualMat M) = wC1 M * wC2 M - wB1 M * wB2 M := mul_div_cancel₀ _ ha1
/-- Defining relation $a_2(M) a_2(M^*) = c_1(M) c_2(M) - b_1(M) b_2(M)$ when $a_2(M) \neq 0$. -/
theorem mul_wA2_dualMat {M : Matrix (Fin 4) (Fin 4) K} (ha2 : wA2 M ≠ 0) :
    wA2 M * wA2 (dualMat M) = wC1 M * wC2 M - wB1 M * wB2 M := mul_div_cancel₀ _ ha2

/-- Product identity $M M^* = (c_1(M) c_2(M) - b_1(M) b_2(M)) \cdot I_4$ when $a_1, a_2 \neq 0$. -/
theorem mul_dualMat {M : Matrix (Fin 4) (Fin 4) K}
    (hM : IsSixVertexMat M) (ha1 : wA1 M ≠ 0) (ha2 : wA2 M ≠ 0) :
    M * dualMat M = (wC1 M * wC2 M - wB1 M * wB2 M) • (1 : Matrix (Fin 4) (Fin 4) K) := by
  conv_lhs => lhs; rw [hM.eq]
  rw [dualMat_def, ofWeights_mul_ofWeights, mul_div_cancel₀ _ ha1, mul_div_cancel₀ _ ha2,
    ← ofWeights_one, ofWeights_smul]; congr 1 <;> ring

/-- Product identity $M^* M = (c_1(M) c_2(M) - b_1(M) b_2(M)) \cdot I_4$ when $a_1, a_2 \neq 0$. -/
theorem dualMat_mul {M : Matrix (Fin 4) (Fin 4) K}
    (hM : IsSixVertexMat M) (ha1 : wA1 M ≠ 0) (ha2 : wA2 M ≠ 0) :
    dualMat M * M = (wC1 M * wC2 M - wB1 M * wB2 M) • (1 : Matrix (Fin 4) (Fin 4) K) := by
  conv_lhs => rhs; rw [hM.eq]
  rw [dualMat_def, ofWeights_mul_ofWeights, div_mul_cancel₀ _ ha1, div_mul_cancel₀ _ ha2,
    ← ofWeights_one, ofWeights_smul]; congr 1 <;> ring

section GLOfWeights
variable (a₁ a₂ b₁ b₂ c₁ c₂ : K) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd : c₁ * c₂ - b₁ * b₂ ≠ 0)
/-- Construct an element of $\mathrm{GL}_4(K)$ from weights with $a_1, a_2, c_1 c_2 - b_1 b_2 \neq
0$. -/
def glOfWeights : GL (Fin 4) K where
  val := ofWeights a₁ a₂ b₁ b₂ c₁ c₂
  inv := (c₁ * c₂ - b₁ * b₂)⁻¹ • dualMat (ofWeights a₁ a₂ b₁ b₂ c₁ c₂)
  val_inv := by
    rw [Matrix.mul_smul, mul_dualMat (isSixVertexMat_ofWeights ..) ha₁ ha₂, wC1_ofWeights,
      wC2_ofWeights, wB1_ofWeights, wB2_ofWeights, smul_smul, inv_mul_cancel₀ hd, one_smul]
  inv_val := by
    rw [Matrix.smul_mul, dualMat_mul (isSixVertexMat_ofWeights ..) ha₁ ha₂, wC1_ofWeights,
      wC2_ofWeights, wB1_ofWeights, wB2_ofWeights, smul_smul, inv_mul_cancel₀ hd, one_smul]
@[simp, grind =] theorem coe_glOfWeights :
    (glOfWeights a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₂ hd : Matrix (Fin 4) (Fin 4) K) =
      ofWeights a₁ a₂ b₁ b₂ c₁ c₂ := rfl
theorem glOfWeights_mem_sixVertexSubgroup :
    glOfWeights a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₂ hd ∈ sixVertexSubgroup K := isSixVertexMat_ofWeights ..
end GLOfWeights

/-- Exact scalar relation $\mathrm{adj}(M) = (a_1(M) a_2(M)) \cdot M^*$ when $a_1, a_2 \neq 0$. -/
theorem adjugate_eq_smul_dualMat {M : Matrix (Fin 4) (Fin 4) K}
    (hM : IsSixVertexMat M) (ha1 : wA1 M ≠ 0) (ha2 : wA2 M ≠ 0) :
    Matrix.adjugate M = (wA1 M * wA2 M) • dualMat M := by
  conv_lhs => rw [hM.eq]
  rw [adjugate_ofWeights, dualMat_def, ofWeights_smul]; congr 1
  · rw [mul_comm (wA1 M) (wA2 M), mul_assoc, mul_div_cancel₀ _ ha1]
  · rw [mul_assoc, mul_div_cancel₀ _ ha2]
  · ring
  · ring

section DualGL
variable {u : GL (Fin 4) K} (hu : u ∈ sixVertexSubgroup K)
include hu in
/-- Double-duality $(u^*)^* = u$ for any invertible six-vertex matrix $u \in \mathrm{GL}_4(K)$. -/
@[simp, grind =] theorem dualMat_dualMat : dualMat (dualMat u.1) = u.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu
  have hd' : wC1 (dualMat u.1) * wC2 (dualMat u.1) - wB1 (dualMat u.1) * wB2 (dualMat u.1) =
      wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1 := by simp; ring
  rw [dualMat_def (dualMat u.1), hd', wA1_dualMat, wA2_dualMat, div_div_cancel₀ hd,
    div_div_cancel₀ hd]
  simp only [wB1_dualMat, neg_neg, wB2_dualMat, wC2_dualMat, wC1_dualMat]; exact hu.eq.symm

include hu in
/-- Matrix inverse formula $u^{-1} = (c_1 c_2 - b_1 b_2)^{-1} u^*$ on `sixVertexSubgroup K`. -/
theorem coe_inv_eq_inv_smul_dualMat :
    (u⁻¹ : GL (Fin 4) K).1 = (wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1)⁻¹ • dualMat u.1 := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu
  calc (u⁻¹ : GL (Fin 4) K).1 = (u⁻¹ : GL (Fin 4) K).1 *
        ((wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1)⁻¹ • (u.1 * dualMat u.1)) := by
          rw [mul_dualMat hu (wA1_ne_zero_of_mem_sixVertexSubgroup hu)
            (wA2_ne_zero_of_mem_sixVertexSubgroup hu), smul_smul, inv_mul_cancel₀ hd, one_smul,
            Matrix.mul_one]
    _ = (wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1)⁻¹ • dualMat u.1 := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mul]

/-- Dual invertible six-vertex matrix $u^* \in \mathrm{GL}_4(K)$ on `sixVertexSubgroup K`. -/
def dualGL : GL (Fin 4) K where
  val := dualMat u.1
  inv := (wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1)⁻¹ • u.1
  val_inv := by
    rw [Matrix.mul_smul, dualMat_mul hu (wA1_ne_zero_of_mem_sixVertexSubgroup hu)
      (wA2_ne_zero_of_mem_sixVertexSubgroup hu), smul_smul,
      inv_mul_cancel₀ (wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu), one_smul]
  inv_val := by
    rw [Matrix.smul_mul, mul_dualMat hu (wA1_ne_zero_of_mem_sixVertexSubgroup hu)
      (wA2_ne_zero_of_mem_sixVertexSubgroup hu), smul_smul,
      inv_mul_cancel₀ (wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu), one_smul]
@[simp, grind =] theorem coe_dualGL : (dualGL hu : Matrix (Fin 4) (Fin 4) K) = dualMat u.1 := rfl
theorem dualGL_mem_sixVertexSubgroup : dualGL hu ∈ sixVertexSubgroup K :=
  isSixVertexMat_dualMat u.1

/-- In $\mathrm{PGL}_4(K)$, the projective class of $u^*$ equals the inverse of $[u]$. -/
@[simp, grind =] theorem mk_dualGL :
    Matrix.ProjGenLinGroup.mk (dualGL hu) = (Matrix.ProjGenLinGroup.mk u)⁻¹ := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu
  apply eq_inv_of_mul_eq_one_right; rw [← map_mul]
  have hprod : u * dualGL hu = Matrix.GeneralLinearGroup.scalar (Fin 4) (Units.mk0 _ hd) := by
    apply Units.ext; change u.1 * dualMat u.1 = Matrix.scalar (Fin 4) _
    rw [mul_dualMat hu (wA1_ne_zero_of_mem_sixVertexSubgroup hu)
      (wA2_ne_zero_of_mem_sixVertexSubgroup hu)]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hprod, Matrix.ProjGenLinGroup.mk_scalar]
end DualGL

variable (K) in
/-- The subset $S \subseteq \mathrm{GL}_4(K)$ of six-vertex matrices with $c_1, c_2 \neq 0$. -/
def SixVertexS : Set (GL (Fin 4) K) := {u | u ∈ sixVertexSubgroup K ∧ wC1 u.1 ≠ 0 ∧ wC2 u.1 ≠ 0}
@[simp, grind =] theorem mem_sixVertexS_iff {u : GL (Fin 4) K} :
    u ∈ SixVertexS K ↔ u ∈ sixVertexSubgroup K ∧ wC1 u.1 ≠ 0 ∧ wC2 u.1 ≠ 0 := Iff.rfl
theorem one_mem_sixVertexS : (1 : GL (Fin 4) K) ∈ SixVertexS K :=
  ⟨(sixVertexSubgroup K).one_mem, one_ne_zero, one_ne_zero⟩

section SixVertexSProps
variable {u : GL (Fin 4) K}
theorem wA1_ne_zero_of_mem_sixVertexS (hu : u ∈ SixVertexS K) : wA1 u.1 ≠ 0 :=
  wA1_ne_zero_of_mem_sixVertexSubgroup hu.1
theorem wA2_ne_zero_of_mem_sixVertexS (hu : u ∈ SixVertexS K) : wA2 u.1 ≠ 0 :=
  wA2_ne_zero_of_mem_sixVertexSubgroup hu.1
theorem wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS (hu : u ∈ SixVertexS K) :
    wC1 u.1 * wC2 u.1 - wB1 u.1 * wB2 u.1 ≠ 0 :=
  wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexSubgroup hu.1
theorem inv_mem_sixVertexS (hu : u ∈ SixVertexS K) : u⁻¹ ∈ SixVertexS K := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu
  refine ⟨(sixVertexSubgroup K).inv_mem hu.1, ?_, ?_⟩ <;>
    rw [coe_inv_eq_inv_smul_dualMat hu.1] <;> simp [hd, hu.2.1, hu.2.2]
theorem mul_scalar_mem_sixVertexS (hu : u ∈ SixVertexS K) (c : Kˣ) :
    u * Matrix.GeneralLinearGroup.scalar (Fin 4) c ∈ SixVertexS K := by
  refine ⟨(sixVertexSubgroup K).mul_mem hu.1 (scalar_mem_sixVertexSubgroup c), ?_, ?_⟩ <;>
    rw [coe_mul_scalar] <;> simp [c.ne_zero, hu.2.1, hu.2.2]
theorem scalar_mul_mem_sixVertexS (hu : u ∈ SixVertexS K) (c : Kˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) c * u ∈ SixVertexS K := by
  rw [Matrix.GeneralLinearGroup.scalar_commute]; exact mul_scalar_mem_sixVertexS hu c
theorem dualGL_mem_sixVertexS (hu : u ∈ SixVertexS K) : dualGL hu.1 ∈ SixVertexS K :=
  ⟨dualGL_mem_sixVertexSubgroup hu.1, hu.2.2, hu.2.1⟩
end SixVertexSProps

variable (K) in
/-- The subset $S^\times \subseteq S$ of six-vertex matrices with all six weights non-zero. -/
def SixVertexSTimes : Set (GL (Fin 4) K) := {u | u ∈ SixVertexS K ∧ wB1 u.1 ≠ 0 ∧ wB2 u.1 ≠ 0}
@[simp, grind =] theorem mem_sixVertexSTimes_iff {u : GL (Fin 4) K} :
    u ∈ SixVertexSTimes K ↔ u ∈ SixVertexS K ∧ wB1 u.1 ≠ 0 ∧ wB2 u.1 ≠ 0 := Iff.rfl
theorem one_notMem_sixVertexSTimes : (1 : GL (Fin 4) K) ∉ SixVertexSTimes K := by
  simp [SixVertexSTimes]

section SixVertexSTimesProps
variable {u : GL (Fin 4) K}
theorem inv_mem_sixVertexSTimes (hu : u ∈ SixVertexSTimes K) : u⁻¹ ∈ SixVertexSTimes K := by
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu.1
  refine ⟨inv_mem_sixVertexS hu.1, ?_, ?_⟩ <;>
    rw [coe_inv_eq_inv_smul_dualMat hu.1.1] <;> simp [hd, hu.2.1, hu.2.2]
theorem mul_scalar_mem_sixVertexSTimes (hu : u ∈ SixVertexSTimes K) (c : Kˣ) :
    u * Matrix.GeneralLinearGroup.scalar (Fin 4) c ∈ SixVertexSTimes K := by
  refine ⟨mul_scalar_mem_sixVertexS hu.1 c, ?_, ?_⟩ <;>
    rw [coe_mul_scalar] <;> simp [c.ne_zero, hu.2.1, hu.2.2]
theorem scalar_mul_mem_sixVertexSTimes (hu : u ∈ SixVertexSTimes K) (c : Kˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 4) c * u ∈ SixVertexSTimes K := by
  rw [Matrix.GeneralLinearGroup.scalar_commute]; exact mul_scalar_mem_sixVertexSTimes hu c
theorem dualGL_mem_sixVertexSTimes (hu : u ∈ SixVertexSTimes K) :
    dualGL hu.1.1 ∈ SixVertexSTimes K :=
  ⟨dualGL_mem_sixVertexS hu.1, neg_ne_zero.mpr hu.2.1, neg_ne_zero.mpr hu.2.2⟩
end SixVertexSTimesProps

variable (K) in
/-- Projective image of $S$ inside $\mathrm{PGL}_4(K)$. -/
def ProjSixVertexS : Set PGL(4, K) := Matrix.ProjGenLinGroup.mk '' SixVertexS K
variable (K) in
/-- Projective image of $S^\times$ inside $\mathrm{PGL}_4(K)$. -/
def ProjSixVertexSTimes : Set PGL(4, K) := Matrix.ProjGenLinGroup.mk '' SixVertexSTimes K
@[simp, grind =] theorem mk_mem_projSixVertexS_iff {u : GL (Fin 4) K} :
    Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexS K ↔ u ∈ SixVertexS K := by
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun h ↦ ⟨u, h, rfl⟩⟩
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hvu
  exact mul_scalar_mem_sixVertexS hv c
@[simp, grind =] theorem mk_mem_projSixVertexSTimes_iff {u : GL (Fin 4) K} :
    Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexSTimes K ↔ u ∈ SixVertexSTimes K := by
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun h ↦ ⟨u, h, rfl⟩⟩
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hvu
  exact mul_scalar_mem_sixVertexSTimes hv c
end Field
end SubgroupsAndDual

/-! ### 4. Spectral Statistics, Inverse Laws, and the Eight Matrix Classes -/

section StatisticsAndClasses
variable {K : Type*} [Field K]

section StatsDefs
variable (M : Matrix (Fin 4) (Fin 4) K)
/-- First spectral statistic $\Delta_1(M) = (a_2(M) - a_1(M^*)) / (2 b_1(M))$. -/
def delta1 : K := (wA2 M - wA1 (dualMat M)) / (2 * wB1 M)
/-- Second spectral statistic $\Delta_2(M) = (a_1(M) - a_2(M^*)) / (2 b_2(M))$. -/
def delta2 : K := (wA1 M - wA2 (dualMat M)) / (2 * wB2 M)
/-- Paired spectral statistic $\Delta(M) = (\Delta_1(M), \Delta_2(M))$. -/
def deltaPair : K × K := (delta1 M, delta2 M)
/-- Free-fermionic statistic $\Delta^{\mathrm{ff}}(M) = (a_1(M) - a_2(M)) / (2 b_1(M))$. -/
def deltaFF : K := (wA1 M - wA2 M) / (2 * wB1 M)
/-- Constant-field statistic $\Delta^{\mathrm{cf}}(M) = (a_1(M) - a_1(M^*)) / (2 b_1(M))$. -/
def deltaCF : K := (wA1 M - wA1 (dualMat M)) / (2 * wB1 M)
theorem delta1_def : delta1 M = (wA2 M - wA1 (dualMat M)) / (2 * wB1 M) := rfl
theorem delta2_def : delta2 M = (wA1 M - wA2 (dualMat M)) / (2 * wB2 M) := rfl
theorem deltaPair_def : deltaPair M = (delta1 M, delta2 M) := rfl
theorem deltaFF_def : deltaFF M = (wA1 M - wA2 M) / (2 * wB1 M) := rfl
theorem deltaCF_def : deltaCF M = (wA1 M - wA1 (dualMat M)) / (2 * wB1 M) := rfl
@[simp, grind =] theorem fst_deltaPair : (deltaPair M).1 = delta1 M := rfl
@[simp, grind =] theorem snd_deltaPair : (deltaPair M).2 = delta2 M := rfl
end StatsDefs

private lemma sub_div_two_smul {c : K} (hc : c ≠ 0) (x y z : K) :
    (c * x - c * y) / (2 * (c * z)) = (x - y) / (2 * z) := by
  rw [show c * x - c * y = c * (x - y) by ring, show 2 * (c * z) = c * (2 * z) by ring,
    mul_div_mul_left _ _ hc]

section StatsSmul
variable (c : Kˣ) (M : Matrix (Fin 4) (Fin 4) K)
@[simp, grind =] theorem delta1_smul_unit : delta1 (c.1 • M) = delta1 M := by
  simp [delta1, smul_eq_mul, sub_div_two_smul c.ne_zero]
@[simp, grind =] theorem delta2_smul_unit : delta2 (c.1 • M) = delta2 M := by
  simp [delta2, smul_eq_mul, sub_div_two_smul c.ne_zero]
@[simp, grind =] theorem deltaPair_smul_unit : deltaPair (c.1 • M) = deltaPair M := by
  simp [deltaPair]
@[simp, grind =] theorem deltaFF_smul_unit : deltaFF (c.1 • M) = deltaFF M := by
  simp [deltaFF, smul_eq_mul, sub_div_two_smul c.ne_zero]
@[simp, grind =] theorem deltaCF_smul_unit : deltaCF (c.1 • M) = deltaCF M := by
  simp [deltaCF, smul_eq_mul, sub_div_two_smul c.ne_zero]
end StatsSmul

/-- Baxter's field-free spectral statistic $\Delta(a, b, c) = (a^2 + b^2 - c^2) / (2 a b)$. -/
def baxterDelta (a b c : K) : K := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
theorem baxterDelta_def (a b c : K) :
    baxterDelta a b c = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := rfl

/-- Expanded quotient formula for $\Delta_1(M)$ when $a_1(M) \neq 0$. -/
theorem delta1_eq_div {M : Matrix (Fin 4) (Fin 4) K} (ha1 : wA1 M ≠ 0) :
    delta1 M = (wA1 M * wA2 M + wB1 M * wB2 M - wC1 M * wC2 M) / (2 * wA1 M * wB1 M) := by
  rw [delta1_def, wA1_dualMat, sub_div' ha1, div_div]; congr 1 <;> ring
/-- Expanded quotient formula for $\Delta_2(M)$ when $a_2(M) \neq 0$. -/
theorem delta2_eq_div {M : Matrix (Fin 4) (Fin 4) K} (ha2 : wA2 M ≠ 0) :
    delta2 M = (wA1 M * wA2 M + wB1 M * wB2 M - wC1 M * wC2 M) / (2 * wA2 M * wB2 M) := by
  rw [delta2_def, wA2_dualMat, sub_div' ha2, div_div]; congr 1 <;> ring

/-- Projective statistic $\Delta_1$ descended to `ProjSixVertexSTimes K`. -/
def projDelta1 (p : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) : K :=
  Quotient.lift (fun u : GL (Fin 4) K ↦ delta1 u.1) (fun u₁ u₂ h ↦ by
    obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    rw [coe_mul_scalar, delta1_smul_unit]) p.1
/-- Projective statistic $\Delta_2$ descended to `ProjSixVertexSTimes K`. -/
def projDelta2 (p : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) : K :=
  Quotient.lift (fun u : GL (Fin 4) K ↦ delta2 u.1) (fun u₁ u₂ h ↦ by
    obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (Quotient.sound h)
    rw [coe_mul_scalar, delta2_smul_unit]) p.1
/-- Projective paired statistic $\Delta = (\Delta_1, \Delta_2)$ on `ProjSixVertexSTimes K`. -/
def projDeltaPair (p : {p : PGL(4, K) // p ∈ ProjSixVertexSTimes K}) : K × K :=
  (projDelta1 p, projDelta2 p)
@[simp, grind =] theorem projDelta1_mk {u : GL (Fin 4) K}
    (hu : Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexSTimes K) :
    projDelta1 ⟨Matrix.ProjGenLinGroup.mk u, hu⟩ = delta1 u.1 := rfl
@[simp, grind =] theorem projDelta2_mk {u : GL (Fin 4) K}
    (hu : Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexSTimes K) :
    projDelta2 ⟨Matrix.ProjGenLinGroup.mk u, hu⟩ = delta2 u.1 := rfl
@[simp, grind =] theorem projDeltaPair_mk {u : GL (Fin 4) K}
    (hu : Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexSTimes K) :
    projDeltaPair ⟨Matrix.ProjGenLinGroup.mk u, hu⟩ = deltaPair u.1 := rfl

/-- Exact inverse law $\Delta_1(u^{-1}) = (a_1(u) / a_2(u)) \Delta_1(u)$ on $S^\times(K)$. -/
theorem delta1_inv [NeZero (2 : K)] {u : GL (Fin 4) K} (hu : u ∈ SixVertexSTimes K) :
    delta1 (u⁻¹ : GL (Fin 4) K).1 = (wA1 u.1 / wA2 u.1) * delta1 u.1 := by
  have h2 := NeZero.ne (2 : K); have ha1 := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2 := wA2_ne_zero_of_mem_sixVertexS hu.1
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu.1
  rw [coe_inv_eq_inv_smul_dualMat hu.1.1]
  change delta1 ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat u.1) = _
  rw [delta1_smul_unit, delta1_def (dualMat u.1), dualMat_dualMat hu.1.1, wA2_dualMat, wB1_dualMat,
    delta1_eq_div ha1]
  field_simp [h2, ha1, ha2, hu.2.1]; ring

/-- Exact inverse law $\Delta_2(u^{-1}) = (a_2(u) / a_1(u)) \Delta_2(u)$ on $S^\times(K)$. -/
theorem delta2_inv [NeZero (2 : K)] {u : GL (Fin 4) K} (hu : u ∈ SixVertexSTimes K) :
    delta2 (u⁻¹ : GL (Fin 4) K).1 = (wA2 u.1 / wA1 u.1) * delta2 u.1 := by
  have h2 := NeZero.ne (2 : K); have ha1 := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2 := wA2_ne_zero_of_mem_sixVertexS hu.1
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu.1
  rw [coe_inv_eq_inv_smul_dualMat hu.1.1]
  change delta2 ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat u.1) = _
  rw [delta2_smul_unit, delta2_def (dualMat u.1), dualMat_dualMat hu.1.1, wA1_dualMat, wB2_dualMat,
    delta2_eq_div ha2]
  field_simp [h2, ha1, ha2, hu.2.2]; ring

/-- Witness $u = \mathrm{ofWeights}(2, 3, 5, 7, 11, 13) \in S^\times(\mathbb{C})$. -/
noncomputable def counterexampleU : GL (Fin 4) ℂ :=
  glOfWeights 2 3 5 7 11 13 (by norm_num) (by norm_num) (by norm_num)
theorem counterexampleU_mem_sixVertexSTimes : counterexampleU ∈ SixVertexSTimes ℂ := by
  refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;> simp [counterexampleU]

/-- Over $\mathbb{C}$, `counterexampleU` refutes $\Delta_1(u^{-1}) = (a_2(u)/a_1(u))\Delta_1(u)$. -/
theorem counterexample_delta1_inv_ne :
    delta1 (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 ≠
      (wA2 counterexampleU.1 / wA1 counterexampleU.1) * delta1 counterexampleU.1 := by
  rw [delta1_inv counterexampleU_mem_sixVertexSTimes]
  simp only [counterexampleU, coe_glOfWeights, delta1_def, dualMat_def, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]; norm_num

/-- Over $\mathbb{C}$, `counterexampleU` refutes $\Delta_2(u^{-1}) = (a_1(u)/a_2(u))\Delta_2(u)$. -/
theorem counterexample_delta2_inv_ne :
    delta2 (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 ≠
      (wA1 counterexampleU.1 / wA2 counterexampleU.1) * delta2 counterexampleU.1 := by
  rw [delta2_inv counterexampleU_mem_sixVertexSTimes]
  simp only [counterexampleU, coe_glOfWeights, delta2_def, dualMat_def, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]; norm_num

/-- Over $\mathbb{C}$, `counterexampleU` refutes the literal prose claim $u^* = \mathrm{adj}(u)$
in Section 2 (line 99), since $\mathrm{adj}(u) = a_1(u) a_2(u) u^* = 6 u^*$. -/
theorem counterexample_dualMat_ne_adjugate :
    dualMat counterexampleU.1 ≠ Matrix.adjugate counterexampleU.1 := by
  rw [adjugate_eq_smul_dualMat counterexampleU_mem_sixVertexSTimes.1.1
    (wA1_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)
    (wA2_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)]
  intro h
  have hb1 := congrArg wB1 h
  simp only [counterexampleU, coe_glOfWeights, wB1_dualMat, wB1_smul, wA1_ofWeights,
    wA2_ofWeights, wB1_ofWeights, smul_eq_mul] at hb1
  norm_num at hb1

/-- Over $\mathbb{C}$, `counterexampleU` refutes $u^* = \det(u) u^{-1}$ (Section 2, line 99). -/
theorem counterexample_dualMat_ne_det_smul_inv :
    dualMat counterexampleU.1 ≠
      counterexampleU.det.1 • (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 := by
  have hadj : Matrix.adjugate counterexampleU.1 =
      counterexampleU.det.1 • (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 := by
    calc Matrix.adjugate counterexampleU.1
        = (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 *
            (counterexampleU.1 * Matrix.adjugate counterexampleU.1) := by
              rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
                Matrix.one_mul]
      _ = counterexampleU.det.1 • (counterexampleU⁻¹ : GL (Fin 4) ℂ).1 := by
              rw [Matrix.mul_adjugate]; simp
  rw [← hadj]
  exact counterexample_dualMat_ne_adjugate

/-! #### The Eight Structural Classes of Six-Vertex Matrices -/

section TypeClasses
variable {R : Type*} (M : Matrix (Fin 4) (Fin 4) R)
/-- Constant-field six-vertex class: $a_1(M) = a_2(M)$. -/
def IsConstantField : Prop := wA1 M = wA2 M
/-- Non-constant-field six-vertex class: $a_1(M) \neq a_2(M)$. -/
def IsNonConstantField : Prop := wA1 M ≠ wA2 M
/-- Field-free six-vertex class: $a_1(M) = a_2(M)$, $b_1(M) = b_2(M)$, and $c_1(M) = c_2(M)$. -/
def IsFieldFree : Prop := wA1 M = wA2 M ∧ wB1 M = wB2 M ∧ wC1 M = wC2 M
@[simp, grind =] theorem isConstantField_iff : IsConstantField M ↔ wA1 M = wA2 M := Iff.rfl
@[simp, grind =] theorem isNonConstantField_iff : IsNonConstantField M ↔ wA1 M ≠ wA2 M := Iff.rfl
@[simp, grind =] theorem isFieldFree_iff :
    IsFieldFree M ↔ wA1 M = wA2 M ∧ wB1 M = wB2 M ∧ wC1 M = wC2 M := Iff.rfl
end TypeClasses

section CommRingClasses
variable {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
/-- Diagonal six-vertex class: $b_1(M) = 0$ and $b_2(M) = 0$. -/
def IsDiagonal : Prop := wB1 M = 0 ∧ wB2 M = 0
/-- Five-vertex class: exactly one of $b_1(M), b_2(M)$ vanishes. -/
def IsFiveVertex : Prop := (wB1 M = 0 ∧ wB2 M ≠ 0) ∨ (wB1 M ≠ 0 ∧ wB2 M = 0)
@[simp, grind =] theorem isDiagonal_iff : IsDiagonal M ↔ wB1 M = 0 ∧ wB2 M = 0 := Iff.rfl
@[simp, grind =] theorem isFiveVertex_iff :
    IsFiveVertex M ↔ (wB1 M = 0 ∧ wB2 M ≠ 0) ∨ (wB1 M ≠ 0 ∧ wB2 M = 0) := Iff.rfl
end CommRingClasses

section FieldClasses
variable (M : Matrix (Fin 4) (Fin 4) K)
/-- Free-fermionic six-vertex class: $a_1(M^*) = a_2(M)$ and $a_2(M^*) = a_1(M)$. -/
def IsFreeFermionic : Prop := wA1 (dualMat M) = wA2 M ∧ wA2 (dualMat M) = wA1 M
/-- Non-free-fermionic six-vertex class: $a_2(M^*) \neq a_1(M)$ and $a_1(M^*) \neq a_2(M)$. -/
def IsNonFreeFermionic : Prop := wA2 (dualMat M) ≠ wA1 M ∧ wA1 (dualMat M) ≠ wA2 M
/-- Degenerate six-vertex class: $a_1(M) = a_2(M) = a_1(M^*) = a_2(M^*)$. -/
def IsDegenerate : Prop :=
  wA1 M = wA2 M ∧ wA2 M = wA1 (dualMat M) ∧ wA1 (dualMat M) = wA2 (dualMat M)
@[simp, grind =] theorem isFreeFermionic_iff :
    IsFreeFermionic M ↔ wA1 (dualMat M) = wA2 M ∧ wA2 (dualMat M) = wA1 M := Iff.rfl
@[simp, grind =] theorem isNonFreeFermionic_iff :
    IsNonFreeFermionic M ↔ wA2 (dualMat M) ≠ wA1 M ∧ wA1 (dualMat M) ≠ wA2 M := Iff.rfl
@[simp, grind =] theorem isDegenerate_iff : IsDegenerate M ↔
    wA1 M = wA2 M ∧ wA2 M = wA1 (dualMat M) ∧ wA1 (dualMat M) = wA2 (dualMat M) := Iff.rfl
end FieldClasses

/-- When $M$ is field-free, $a_1(M), b_1(M) \neq 0$, and $\mathrm{char}(K) \neq 2$, $\Delta_1(M)$
reduces to Baxter's $\Delta$. -/
theorem IsFieldFree.delta1_eq_baxterDelta [NeZero (2 : K)] {M : Matrix (Fin 4) (Fin 4) K}
    (hff : IsFieldFree M) (ha1 : wA1 M ≠ 0) (hb1 : wB1 M ≠ 0) :
    delta1 M = baxterDelta (wA1 M) (wB1 M) (wC1 M) := by
  rcases hff with ⟨ha, hb, hc⟩
  rw [delta1_eq_div ha1, ← ha, ← hb, ← hc, baxterDelta_def]
  field_simp [NeZero.ne (2 : K), ha1, hb1]
/-- When $M$ is field-free, $a_1(M), b_1(M) \neq 0$, and $\mathrm{char}(K) \neq 2$, $\Delta_2(M)$
reduces to Baxter's $\Delta$. -/
theorem IsFieldFree.delta2_eq_baxterDelta [NeZero (2 : K)] {M : Matrix (Fin 4) (Fin 4) K}
    (hff : IsFieldFree M) (ha1 : wA1 M ≠ 0) (hb1 : wB1 M ≠ 0) :
    delta2 M = baxterDelta (wA1 M) (wB1 M) (wC1 M) := by
  rcases hff with ⟨ha, hb, hc⟩
  rw [delta2_eq_div (ha ▸ ha1), ← ha, ← hb, ← hc, baxterDelta_def]
  field_simp [NeZero.ne (2 : K), ha1, hb1]
@[simp, grind =] theorem delta1_ofWeights_self [NeZero (2 : K)] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    delta1 (ofWeights a a b b c c) = baxterDelta a b c :=
  IsFieldFree.delta1_eq_baxterDelta ⟨rfl, rfl, rfl⟩ ha hb
@[simp, grind =] theorem delta2_ofWeights_self [NeZero (2 : K)] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    delta2 (ofWeights a a b b c c) = baxterDelta a b c :=
  IsFieldFree.delta2_eq_baxterDelta ⟨rfl, rfl, rfl⟩ ha hb
/-- For a constant-field matrix, $\Delta^{\mathrm{cf}}(M) = \Delta_1(M)$. -/
theorem IsConstantField.deltaCF_eq_delta1 {M : Matrix (Fin 4) (Fin 4) K}
    (hcf : IsConstantField M) : deltaCF M = delta1 M := by rw [deltaCF_def, delta1_def, hcf]
/-- Free-fermionic quadric characterization $a_1 a_2 + b_1 b_2 = c_1 c_2$ when $a_1, a_2 \neq 0$. -/
theorem isFreeFermionic_iff_quadric {M : Matrix (Fin 4) (Fin 4) K}
    (ha1 : wA1 M ≠ 0) (ha2 : wA2 M ≠ 0) :
    IsFreeFermionic M ↔ wA1 M * wA2 M + wB1 M * wB2 M = wC1 M * wC2 M := by
  rw [isFreeFermionic_iff, wA1_dualMat, wA2_dualMat, div_eq_iff ha1, div_eq_iff ha2]
  exact ⟨fun ⟨h1, _⟩ ↦ by linear_combination -h1,
    fun h ↦ ⟨by linear_combination -h, by linear_combination -h⟩⟩
/-- Non-free-fermionic characterization $a_1 a_2 + b_1 b_2 \neq c_1 c_2$ when $a_1, a_2 \neq 0$. -/
theorem isNonFreeFermionic_iff_quadric_ne {M : Matrix (Fin 4) (Fin 4) K}
    (ha1 : wA1 M ≠ 0) (ha2 : wA2 M ≠ 0) :
    IsNonFreeFermionic M ↔ wA1 M * wA2 M + wB1 M * wB2 M ≠ wC1 M * wC2 M := by
  rw [isNonFreeFermionic_iff, ne_eq, ne_eq, wA2_dualMat, wA1_dualMat, div_eq_iff ha2,
    div_eq_iff ha1]
  exact ⟨fun ⟨h1, _⟩ hq ↦ h1 (by linear_combination -hq),
    fun hq ↦ ⟨fun h1 ↦ hq (by linear_combination -h1), fun h2 ↦ hq (by linear_combination -h2)⟩⟩
/-- On $S^\times(K)$, $u$ is non-free-fermionic iff $\Delta_1(u), \Delta_2(u) \neq 0$. -/
theorem isNonFreeFermionic_iff_deltas_ne_zero [NeZero (2 : K)] {u : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) : IsNonFreeFermionic u.1 ↔ delta1 u.1 ≠ 0 ∧ delta2 u.1 ≠ 0 := by
  have h2 := NeZero.ne (2 : K); have ha1 := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2 := wA2_ne_zero_of_mem_sixVertexS hu.1
  rw [isNonFreeFermionic_iff_quadric_ne ha1 ha2, delta1_eq_div ha1, delta2_eq_div ha2,
    div_ne_zero_iff, div_ne_zero_iff]
  simp [sub_ne_zero, mul_ne_zero (mul_ne_zero h2 ha1) hu.2.1,
    mul_ne_zero (mul_ne_zero h2 ha2) hu.2.2]
/-- On $S^\times(K)$, $u$ is non-free-fermionic iff $\Delta(u) \neq (0, 0)$. -/
theorem isNonFreeFermionic_iff_deltaPair_ne_zero [NeZero (2 : K)] {u : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) : IsNonFreeFermionic u.1 ↔ deltaPair u.1 ≠ (0, 0) := by
  rw [isNonFreeFermionic_iff_deltas_ne_zero hu, deltaPair_def]
  refine ⟨fun ⟨h1, _⟩ hp ↦ h1 (Prod.mk.inj hp).1, fun hp ↦ ?_⟩
  have h2 := NeZero.ne (2 : K); have ha1 := wA1_ne_zero_of_mem_sixVertexS hu.1
  have ha2 := wA2_ne_zero_of_mem_sixVertexS hu.1
  have hnum : wA1 u.1 * wA2 u.1 + wB1 u.1 * wB2 u.1 - wC1 u.1 * wC2 u.1 ≠ 0 := fun hz ↦ hp (by
    rw [Prod.mk.injEq, delta1_eq_div ha1, delta2_eq_div ha2, hz, zero_div, zero_div]; trivial)
  rw [delta1_eq_div ha1, delta2_eq_div ha2]
  exact ⟨div_ne_zero hnum (mul_ne_zero (mul_ne_zero h2 ha1) hu.2.1),
    div_ne_zero hnum (mul_ne_zero (mul_ne_zero h2 ha2) hu.2.2)⟩
/-- On $S^\times(K)$, $u$ is free-fermionic iff $\Delta(u) = (0, 0)$. -/
theorem isFreeFermionic_iff_deltaPair_eq_zero [NeZero (2 : K)] {u : GL (Fin 4) K}
    (hu : u ∈ SixVertexSTimes K) : IsFreeFermionic u.1 ↔ deltaPair u.1 = (0, 0) := by
  have ha1 := wA1_ne_zero_of_mem_sixVertexS hu.1; have ha2 := wA2_ne_zero_of_mem_sixVertexS hu.1
  rw [← not_iff_not, isFreeFermionic_iff_quadric ha1 ha2, ← ne_eq,
    ← isNonFreeFermionic_iff_quadric_ne ha1 ha2, isNonFreeFermionic_iff_deltaPair_ne_zero hu]
/-- A matrix is degenerate iff it is simultaneously constant-field and free-fermionic. -/
theorem isDegenerate_iff_isConstantField_and_isFreeFermionic (M : Matrix (Fin 4) (Fin 4) K) :
    IsDegenerate M ↔ IsConstantField M ∧ IsFreeFermionic M := by
  rw [isDegenerate_iff, isConstantField_iff, isFreeFermionic_iff]; grind

variable (K) in
/-- Subset $S_{\mathrm{nff}} \subseteq S^\times(K)$ of non-free-fermionic six-vertex matrices. -/
def SixVertexNff : Set (GL (Fin 4) K) := {u | u ∈ SixVertexSTimes K ∧ IsNonFreeFermionic u.1}
@[simp, grind =] theorem mem_sixVertexNff_iff {u : GL (Fin 4) K} :
    u ∈ SixVertexNff K ↔ u ∈ SixVertexSTimes K ∧ IsNonFreeFermionic u.1 := Iff.rfl
theorem mem_sixVertexNff_iff_deltaPair_ne_zero [NeZero (2 : K)] {u : GL (Fin 4) K} :
    u ∈ SixVertexNff K ↔ u ∈ SixVertexSTimes K ∧ deltaPair u.1 ≠ (0, 0) :=
  and_congr_right fun hu ↦ isNonFreeFermionic_iff_deltaPair_ne_zero hu
theorem mem_sixVertexNff_iff_deltas_ne_zero [NeZero (2 : K)] {u : GL (Fin 4) K} :
    u ∈ SixVertexNff K ↔ u ∈ SixVertexSTimes K ∧ delta1 u.1 ≠ 0 ∧ delta2 u.1 ≠ 0 :=
  and_congr_right fun hu ↦ isNonFreeFermionic_iff_deltas_ne_zero hu
theorem isNonFreeFermionic_smul_unit (c : Kˣ) (M : Matrix (Fin 4) (Fin 4) K) :
    IsNonFreeFermionic (c.1 • M) ↔ IsNonFreeFermionic M := by
  simp [IsNonFreeFermionic, smul_eq_mul, mul_right_inj' c.ne_zero]
theorem inv_mem_sixVertexNff {u : GL (Fin 4) K} (hu : u ∈ SixVertexNff K) :
    u⁻¹ ∈ SixVertexNff K := by
  refine ⟨inv_mem_sixVertexSTimes hu.1, ?_⟩
  have hd := wC1_mul_wC2_sub_wB1_mul_wB2_ne_zero_of_mem_sixVertexS hu.1.1
  rw [coe_inv_eq_inv_smul_dualMat hu.1.1.1]
  change IsNonFreeFermionic ((Units.mk0 _ (inv_ne_zero hd) : Kˣ).1 • dualMat u.1)
  rw [isNonFreeFermionic_smul_unit, isNonFreeFermionic_iff, dualMat_dualMat hu.1.1.1]
  exact ⟨hu.2.2.symm, hu.2.1.symm⟩
theorem mul_scalar_mem_sixVertexNff {u : GL (Fin 4) K} (hu : u ∈ SixVertexNff K) (c : Kˣ) :
    u * Matrix.GeneralLinearGroup.scalar (Fin 4) c ∈ SixVertexNff K := by
  refine ⟨mul_scalar_mem_sixVertexSTimes hu.1 c, ?_⟩
  rw [coe_mul_scalar, isNonFreeFermionic_smul_unit]; exact hu.2
theorem dualGL_mem_sixVertexNff {u : GL (Fin 4) K} (hu : u ∈ SixVertexNff K) :
    dualGL hu.1.1.1 ∈ SixVertexNff K := by
  refine ⟨dualGL_mem_sixVertexSTimes hu.1, ?_⟩
  rw [coe_dualGL, isNonFreeFermionic_iff, dualMat_dualMat hu.1.1.1]
  exact ⟨hu.2.2.symm, hu.2.1.symm⟩

variable (K) in
/-- Projective image of $S_{\mathrm{nff}}$ inside $\mathrm{PGL}_4(K)$. -/
def ProjSixVertexNff : Set PGL(4, K) := Matrix.ProjGenLinGroup.mk '' SixVertexNff K
@[simp, grind =] theorem mk_mem_projSixVertexNff_iff {u : GL (Fin 4) K} :
    Matrix.ProjGenLinGroup.mk u ∈ ProjSixVertexNff K ↔ u ∈ SixVertexNff K := by
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun h ↦ ⟨u, h, rfl⟩⟩
  obtain ⟨c, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hvu
  exact mul_scalar_mem_sixVertexNff hv c
end StatisticsAndClasses

/-! ### 5. Non-Vacuity Witnesses over $\mathbb{C}$ -/

section Witnesses

/-- `counterexampleU` belongs to the non-free-fermionic locus $S_{\mathrm{nff}}(\mathbb{C})$. -/
theorem counterexampleU_mem_sixVertexNff : counterexampleU ∈ SixVertexNff ℂ := by
  refine ⟨counterexampleU_mem_sixVertexSTimes, ?_⟩
  rw [isNonFreeFermionic_iff_quadric_ne
    (wA1_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)
    (wA2_ne_zero_of_mem_sixVertexS counterexampleU_mem_sixVertexSTimes.1)]
  simp only [counterexampleU, coe_glOfWeights, wA1_ofWeights, wA2_ofWeights, wB1_ofWeights,
    wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

/-- Projective class of `counterexampleU` belongs to `ProjSixVertexS ℂ`. -/
theorem mk_counterexampleU_mem_projSixVertexS :
    Matrix.ProjGenLinGroup.mk counterexampleU ∈ ProjSixVertexS ℂ :=
  mk_mem_projSixVertexS_iff.mpr counterexampleU_mem_sixVertexSTimes.1

/-- Projective class of `counterexampleU` belongs to `ProjSixVertexSTimes ℂ`. -/
theorem mk_counterexampleU_mem_projSixVertexSTimes :
    Matrix.ProjGenLinGroup.mk counterexampleU ∈ ProjSixVertexSTimes ℂ :=
  mk_mem_projSixVertexSTimes_iff.mpr counterexampleU_mem_sixVertexSTimes

/-- Projective class of `counterexampleU` belongs to `ProjSixVertexNff ℂ`. -/
theorem mk_counterexampleU_mem_projSixVertexNff :
    Matrix.ProjGenLinGroup.mk counterexampleU ∈ ProjSixVertexNff ℂ :=
  mk_mem_projSixVertexNff_iff.mpr counterexampleU_mem_sixVertexNff

/-- `counterexampleU` is a concrete invertible witness for `IsNonFreeFermionic`. -/
theorem counterexampleU_isNonFreeFermionic : IsNonFreeFermionic counterexampleU.1 :=
  counterexampleU_mem_sixVertexNff.2

/-- `counterexampleU` is a concrete invertible witness for `IsNonConstantField`. -/
theorem counterexampleU_isNonConstantField : IsNonConstantField counterexampleU.1 := by
  simp only [IsNonConstantField, counterexampleU, coe_glOfWeights, wA1_ofWeights, wA2_ofWeights]
  norm_num

/-- The identity `(1 : GL (Fin 4) ℂ) ∈ SixVertexS ℂ` is diagonal. -/
theorem one_isDiagonal : IsDiagonal (1 : GL (Fin 4) ℂ).1 := by
  simp [IsDiagonal]

/-- The identity `(1 : GL (Fin 4) ℂ) ∈ SixVertexS ℂ` is field-free. -/
theorem one_isFieldFree : IsFieldFree (1 : GL (Fin 4) ℂ).1 := by
  simp [IsFieldFree]

/-- The identity `(1 : GL (Fin 4) ℂ) ∈ SixVertexS ℂ` is degenerate. -/
theorem one_isDegenerate : IsDegenerate (1 : GL (Fin 4) ℂ).1 := by
  simp [IsDegenerate]

/-- Invertible five-vertex witness `ofWeights 1 1 0 1 1 1` in $S(\mathbb{C})$. -/
noncomputable def fiveVertexWitnessU : GL (Fin 4) ℂ :=
  glOfWeights 1 1 0 1 1 1 (by norm_num) (by norm_num) (by norm_num)

theorem fiveVertexWitnessU_mem_sixVertexS : fiveVertexWitnessU ∈ SixVertexS ℂ := by
  refine ⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩ <;> simp [fiveVertexWitnessU]

/-- `fiveVertexWitnessU` is a concrete invertible witness for `IsFiveVertex`. -/
theorem fiveVertexWitnessU_isFiveVertex : IsFiveVertex fiveVertexWitnessU.1 := by
  left; simp [fiveVertexWitnessU]

/-- Invertible free-fermionic witness `ofWeights 1 2 1 1 1 3` in $S^\times(\mathbb{C})$. -/
noncomputable def freeFermionicWitnessU : GL (Fin 4) ℂ :=
  glOfWeights 1 2 1 1 1 3 (by norm_num) (by norm_num) (by norm_num)

theorem freeFermionicWitnessU_mem_sixVertexSTimes : freeFermionicWitnessU ∈ SixVertexSTimes ℂ := by
  refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [freeFermionicWitnessU]

/-- `freeFermionicWitnessU` is a concrete invertible witness for `IsFreeFermionic`. -/
theorem freeFermionicWitnessU_isFreeFermionic : IsFreeFermionic freeFermionicWitnessU.1 := by
  rw [isFreeFermionic_iff_quadric
    (wA1_ne_zero_of_mem_sixVertexS freeFermionicWitnessU_mem_sixVertexSTimes.1)
    (wA2_ne_zero_of_mem_sixVertexS freeFermionicWitnessU_mem_sixVertexSTimes.1)]
  simp only [freeFermionicWitnessU, coe_glOfWeights, wA1_ofWeights, wA2_ofWeights, wB1_ofWeights,
    wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

/-- `freeFermionicWitnessU` is a concrete invertible witness for `IsNonConstantField`. -/
theorem freeFermionicWitnessU_isNonConstantField :
    IsNonConstantField freeFermionicWitnessU.1 := by
  simp only [IsNonConstantField, freeFermionicWitnessU, coe_glOfWeights, wA1_ofWeights,
    wA2_ofWeights]
  norm_num

/-- Invertible field-free non-free-fermionic witness `ofWeights 2 2 1 1 3 3` in
$S^\times(\mathbb{C})$. -/
noncomputable def fieldFreeWitnessU : GL (Fin 4) ℂ :=
  glOfWeights 2 2 1 1 3 3 (by norm_num) (by norm_num) (by norm_num)

theorem fieldFreeWitnessU_mem_sixVertexSTimes : fieldFreeWitnessU ∈ SixVertexSTimes ℂ := by
  refine ⟨⟨glOfWeights_mem_sixVertexSubgroup .., ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [fieldFreeWitnessU]

/-- `fieldFreeWitnessU` is a concrete invertible witness for `IsConstantField`. -/
theorem fieldFreeWitnessU_isConstantField : IsConstantField fieldFreeWitnessU.1 := by
  simp [IsConstantField, fieldFreeWitnessU]

/-- `fieldFreeWitnessU` is a concrete invertible witness for `IsFieldFree`. -/
theorem fieldFreeWitnessU_isFieldFree : IsFieldFree fieldFreeWitnessU.1 := by
  simp [IsFieldFree, fieldFreeWitnessU]

/-- `fieldFreeWitnessU` is a concrete invertible witness for `IsNonFreeFermionic`. -/
theorem fieldFreeWitnessU_isNonFreeFermionic : IsNonFreeFermionic fieldFreeWitnessU.1 := by
  rw [isNonFreeFermionic_iff_quadric_ne
    (wA1_ne_zero_of_mem_sixVertexS fieldFreeWitnessU_mem_sixVertexSTimes.1)
    (wA2_ne_zero_of_mem_sixVertexS fieldFreeWitnessU_mem_sixVertexSTimes.1)]
  simp only [fieldFreeWitnessU, coe_glOfWeights, wA1_ofWeights, wA2_ofWeights, wB1_ofWeights,
    wB2_ofWeights, wC1_ofWeights, wC2_ofWeights]
  norm_num

theorem fieldFreeWitnessU_mem_sixVertexNff : fieldFreeWitnessU ∈ SixVertexNff ℂ :=
  ⟨fieldFreeWitnessU_mem_sixVertexSTimes, fieldFreeWitnessU_isNonFreeFermionic⟩

end Witnesses
end Papers.arxiv_2210_14883.SixVertex
