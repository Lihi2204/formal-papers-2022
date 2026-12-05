module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.DiagonalWeight.OptimalSystem
public import Papers.arxiv_2204_08028.SymmetryAnalysis

/-!
# Adjoint Action and One-Dimensional Optimal System (`arXiv:2204.08028`, Section 3)

Formalizes Section 3 of Bakhshandeh-Chamazkoti and Alipour (`arXiv:2204.08028`, lines 231–356):
the five-dimensional Lie symmetry algebra
$\mathfrak{g} = \langle \mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4,
\mathbf{X}_5 \rangle$
of the $(2 + 1)$-dimensional fractional heat equation, its elementary adjoint matrices
$M_1^{s_1}, \dots, M_5^{s_5}$ and composite action, the paper's eight-family candidate set from
Theorem 2, a counterexample proving that the eight-family list fails Ovsiannikov
pairwise inequivalence, the sharp irredundant five-family Ovsiannikov optimal one-dimensional
system for $\alpha, \beta > 0$, and the transport of both results across
`finSymmetryAlgLieEquiv` to the point-transformation vector field Lie algebra `FinSymmetryAlg α β`.

## Main declarations

- `Papers.arxiv_2204_08028.weightVec4`, `Papers.arxiv_2204_08028.SymmetryAlg5`
- `Papers.arxiv_2204_08028.symX1`, `Papers.arxiv_2204_08028.symX2`,
  `Papers.arxiv_2204_08028.symX3`, `Papers.arxiv_2204_08028.symX4`,
  `Papers.arxiv_2204_08028.symX5`, `Papers.arxiv_2204_08028.symBasis`,
  `Papers.arxiv_2204_08028.eq_sum_symGen`, `Papers.arxiv_2204_08028.finrank_symmetryAlg5`
- `Papers.arxiv_2204_08028.adjointMatrix1`, `Papers.arxiv_2204_08028.adjointMatrix2`,
  `Papers.arxiv_2204_08028.adjointMatrix3`, `Papers.arxiv_2204_08028.adjointMatrix4`,
  `Papers.arxiv_2204_08028.adjointMatrix5`, `Papers.arxiv_2204_08028.paperCompositeAction`,
  `Papers.arxiv_2204_08028.paperCompositeAction_apply`
- `Papers.arxiv_2204_08028.paperEightFamilySet`,
  `Papers.arxiv_2204_08028.paperEightFamilySet_exhaustive`,
  `Papers.arxiv_2204_08028.not_isOptimalOneDimSystem_paperEightFamilySet`,
  `Papers.arxiv_2204_08028.not_isOptimalSubalgebraSystem_paperEightFamilySet`
- `Papers.arxiv_2204_08028.sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX5_add_smul_symX4_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX4_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX1_add_smul_symX4_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX2_add_smul_symX3_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX3_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.unitCircle_xy_add_symX4_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX1_add_xy_add_eps_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.symX1_add_unitCircle_xy_add_smul_symX4_mem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.isOptimalOneDimSystem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.isOptimalSubalgebraSystem_sharpOptimalOneDimSet`,
  `Papers.arxiv_2204_08028.isOptimalOneDimSystem_sharpOptimalOneDimSet_half_twoThirds`,
  `Papers.arxiv_2204_08028.isOptimalOneDimSystem_sharpOptimalOneDimSet_one_two`
- `Papers.arxiv_2204_08028.finSymAdjointAutGroup`,
  `Papers.arxiv_2204_08028.isAutSubgroup_finSymAdjointAutGroup`,
  `Papers.arxiv_2204_08028.isOptimalOneDimSystem_finSymmetryAlg`,
  `Papers.arxiv_2204_08028.isOptimalSubalgebraSystem_finSymmetryAlg`,
  `Papers.arxiv_2204_08028.not_isOptimalOneDimSystem_finSymmetryAlg_paperEightFamilySet`

## Source correspondence

- Section 2, Table 1 (`RevisedNew.tex`, lines 216–228): `weightVec4`, `SymmetryAlg5`, `symX1`,
  `symX2`, `symX3`, `symX4`, `symX5`, and the commutation relations `lie_symX1_symX5`,
  `lie_symX2_symX5`, `lie_symX3_symX5`, `lie_symX4_symX5`, `lie_symX1_symX2`, etc.
- Section 3, proof of Theorem 2 (`RevisedNew.tex`, lines 284–334): `adjointMatrix1`,
  `adjointMatrix2`, `adjointMatrix3`, `adjointMatrix4`, `adjointMatrix5`, `symCoordVec_shiftAut0`,
  `symCoordVec_shiftAut1`, `symCoordVec_shiftAut2`, `symCoordVec_refl`,
  `symCoordVec_scaleAut_one_one`, `paperCompositeAction`, and `paperCompositeAction_apply`.
- Section 3, Theorem 2 (, `RevisedNew.tex`, lines 266–281 and 335–356):
  `paperEightFamilySet`, `paperEightFamilySet_exhaustive`,
  `not_isOptimalOneDimSystem_paperEightFamilySet`, `sharpOptimalOneDimSet`,
  `isOptimalOneDimSystem_sharpOptimalOneDimSet`,
  `isOptimalSubalgebraSystem_sharpOptimalOneDimSet`, and their transports to `FinSymmetryAlg`:
  `finSymAdjointAutGroup`, `isOptimalOneDimSystem_finSymmetryAlg`,
  `isOptimalSubalgebraSystem_finSymmetryAlg`, and
  `not_isOptimalOneDimSystem_finSymmetryAlg_paperEightFamilySet`.

## Formalization Notes

- Section 3 (`RevisedNew.tex`, lines 288–328) writes the elementary adjoint matrices
  $M_1^{s_1}, M_2^{s_2}, M_3^{s_3}$ as transposes of the column-vector action matrices (placing
  $-s_i$ in row 5 rather than column 5), and writes $\exp(s_5)$ in $M_5^{s_5}$ rather than
  $\exp(\alpha s_5), \exp(\beta s_5), \exp(\beta s_5)$ (omitting the weight factors $\alpha,
  \beta$). In the composite formula (lines 332–333), this transposes the shift action between the
  $a_5$ coordinate and $(a_1, a_2, a_3)$, leading Theorem 2 (lines 271–279) to list eight
  overlapping and redundant generator families. For instance, $\mathbf{X}_1 + \mathbf{X}_4$ and
  $\mathbf{X}_1 + 2\mathbf{X}_4$ both belong to family `(1)` yet span conjugate subalgebras
  under $\mathrm{Ad}(\exp((\ln 2 / \alpha)\mathbf{X}_5))$, and
  $\mathbf{X}_1 + \mathbf{X}_3 + \mathbf{X}_5$ in family `(6)` is conjugate to
  $\mathbf{X}_3 + \mathbf{X}_5$. The sharp, irredundant Ovsiannikov optimal system for
  $\alpha, \beta > 0$ consists of five disjoint families (`sharpOptimalOneDimSet`).
-/

@[expose] public section

open LieAlgebra.DiagonalWeight
open scoped Matrix

namespace Papers.arxiv_2204_08028

/-! ### Five-Dimensional Symmetry Algebra
$\mathfrak{g} = \langle \mathbf{X}_1, \dots, \mathbf{X}_5 \rangle$ -/

/-- The weight vector `![α, β, β, 0]` of the five-dimensional Lie symmetry algebra of the
$(2 + 1)$-dimensional fractional heat equation (`arXiv:2204.08028`, Table 1). -/
abbrev weightVec4 (α β : ℝ) : Fin 4 → ℝ := ![α, β, β, 0]

/-- The five-dimensional symmetry Lie algebra
$\mathfrak{g} = \langle \mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4,
\mathbf{X}_5 \rangle$
with weights $(\alpha, \beta, \beta, 0)$ (`arXiv:2204.08028`, Eq. (17) and Table 1). -/
abbrev SymmetryAlg5 (α β : ℝ) : Type := LieAlgebra.DiagonalWeight ℝ (weightVec4 α β)

/-- Infinitesimal generator $\mathbf{X}_1$ (time-translation generator in the symmetry algebra). -/
def symX1 (α β : ℝ) : SymmetryAlg5 α β := abGen (weightVec4 α β) 0

/-- Infinitesimal generator $\mathbf{X}_2$ ($x$-translation generator in the symmetry algebra). -/
def symX2 (α β : ℝ) : SymmetryAlg5 α β := abGen (weightVec4 α β) 1

/-- Infinitesimal generator $\mathbf{X}_3$ ($y$-translation generator in the symmetry algebra). -/
def symX3 (α β : ℝ) : SymmetryAlg5 α β := abGen (weightVec4 α β) 2

/-- Infinitesimal generator $\mathbf{X}_4$ (dependent-variable scaling generator $u\partial_u$). -/
def symX4 (α β : ℝ) : SymmetryAlg5 α β := abGen (weightVec4 α β) 3

/-- Infinitesimal generator $\mathbf{X}_5$ (space-time dilation generator
$\alpha t \partial_t + \beta x \partial_x + \beta y \partial_y$). -/
def symX5 (α β : ℝ) : SymmetryAlg5 α β := scaleGen (weightVec4 α β)

theorem symX1_def (α β : ℝ) : symX1 α β = abGen (weightVec4 α β) 0 := rfl
theorem symX2_def (α β : ℝ) : symX2 α β = abGen (weightVec4 α β) 1 := rfl
theorem symX3_def (α β : ℝ) : symX3 α β = abGen (weightVec4 α β) 2 := rfl
theorem symX4_def (α β : ℝ) : symX4 α β = abGen (weightVec4 α β) 3 := rfl
theorem symX5_def (α β : ℝ) : symX5 α β = scaleGen (weightVec4 α β) := rfl

@[simp] theorem symX1_ab (α β : ℝ) : (symX1 α β).ab = Pi.single 0 1 := rfl
@[simp] theorem symX1_scale (α β : ℝ) : (symX1 α β).scale = 0 := rfl
@[simp] theorem symX2_ab (α β : ℝ) : (symX2 α β).ab = Pi.single 1 1 := rfl
@[simp] theorem symX2_scale (α β : ℝ) : (symX2 α β).scale = 0 := rfl
@[simp] theorem symX3_ab (α β : ℝ) : (symX3 α β).ab = Pi.single 2 1 := rfl
@[simp] theorem symX3_scale (α β : ℝ) : (symX3 α β).scale = 0 := rfl
@[simp] theorem symX4_ab (α β : ℝ) : (symX4 α β).ab = Pi.single 3 1 := rfl
@[simp] theorem symX4_scale (α β : ℝ) : (symX4 α β).scale = 0 := rfl
@[simp] theorem symX5_ab (α β : ℝ) : (symX5 α β).ab = 0 := rfl
@[simp] theorem symX5_scale (α β : ℝ) : (symX5 α β).scale = 1 := rfl

private lemma ext_sym {α β : ℝ} {X Y : SymmetryAlg5 α β}
    (h0 : X.ab 0 = Y.ab 0) (h1 : X.ab 1 = Y.ab 1) (h2 : X.ab 2 = Y.ab 2)
    (h3 : X.ab 3 = Y.ab 3) (hs : X.scale = Y.scale) : X = Y := by
  ext i
  · fin_cases i <;> assumption
  · exact hs

/-- Canonical $\mathbb{R}$-basis $(\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4,
\mathbf{X}_5)$ of `SymmetryAlg5 α β`. -/
noncomputable def symBasis (α β : ℝ) : Module.Basis (Fin 5) ℝ (SymmetryAlg5 α β) :=
  basis (weightVec4 α β)

theorem symBasis_def (α β : ℝ) : symBasis α β = basis (weightVec4 α β) := rfl

@[simp] theorem symBasis_zero (α β : ℝ) : symBasis α β 0 = symX1 α β := basis_castSucc _ 0
@[simp] theorem symBasis_one (α β : ℝ) : symBasis α β 1 = symX2 α β := basis_castSucc _ 1
@[simp] theorem symBasis_two (α β : ℝ) : symBasis α β 2 = symX3 α β := basis_castSucc _ 2
@[simp] theorem symBasis_three (α β : ℝ) : symBasis α β 3 = symX4 α β := basis_castSucc _ 3
@[simp] theorem symBasis_four (α β : ℝ) : symBasis α β 4 = symX5 α β := basis_last _

/-- Expansion of any symmetry vector field $\mathbf{X} \in \mathfrak{g}$ in the generators
$\mathbf{X}_1, \dots, \mathbf{X}_5$ (`arXiv:2204.08028`, Eq. `(eq:vectorfield)`). -/
theorem eq_sum_symGen {α β : ℝ} (X : SymmetryAlg5 α β) :
    X = X.ab 0 • symX1 α β + X.ab 1 • symX2 α β + X.ab 2 • symX3 α β +
      X.ab 3 • symX4 α β + X.scale • symX5 α β := by
  have h := eq_sum_abGen_add_scaleGen (weightVec4 α β) X
  rw [Fin.sum_univ_four] at h
  simpa only [symX1_def, symX2_def, symX3_def, symX4_def, symX5_def, add_assoc] using h

/-- `SymmetryAlg5 α β` has real dimension $5$. -/
theorem finrank_symmetryAlg5 (α β : ℝ) : Module.finrank ℝ (SymmetryAlg5 α β) = 5 :=
  finrank_diagonalWeight (weightVec4 α β)

/-! #### Commutation Relations (`arXiv:2204.08028`, Table 1) -/

@[simp] theorem lie_symX1_symX5 (α β : ℝ) : ⁅symX1 α β, symX5 α β⁆ = α • symX1 α β :=
  lie_abGen_scaleGen (weightVec4 α β) 0

@[simp] theorem lie_symX2_symX5 (α β : ℝ) : ⁅symX2 α β, symX5 α β⁆ = β • symX2 α β :=
  lie_abGen_scaleGen (weightVec4 α β) 1

@[simp] theorem lie_symX3_symX5 (α β : ℝ) : ⁅symX3 α β, symX5 α β⁆ = β • symX3 α β :=
  lie_abGen_scaleGen (weightVec4 α β) 2

@[simp] theorem lie_symX4_symX5 (α β : ℝ) : ⁅symX4 α β, symX5 α β⁆ = 0 := by
  rw [symX4_def, symX5_def, lie_abGen_scaleGen]; simp [weightVec4]

@[simp] theorem lie_symX5_symX1 (α β : ℝ) : ⁅symX5 α β, symX1 α β⁆ = -(α • symX1 α β) :=
  lie_scaleGen_abGen (weightVec4 α β) 0

@[simp] theorem lie_symX5_symX2 (α β : ℝ) : ⁅symX5 α β, symX2 α β⁆ = -(β • symX2 α β) :=
  lie_scaleGen_abGen (weightVec4 α β) 1

@[simp] theorem lie_symX5_symX3 (α β : ℝ) : ⁅symX5 α β, symX3 α β⁆ = -(β • symX3 α β) :=
  lie_scaleGen_abGen (weightVec4 α β) 2

@[simp] theorem lie_symX5_symX4 (α β : ℝ) : ⁅symX5 α β, symX4 α β⁆ = 0 := by
  rw [symX5_def, symX4_def, lie_scaleGen_abGen]; simp [weightVec4]

@[simp] theorem lie_symX1_symX2 (α β : ℝ) : ⁅symX1 α β, symX2 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 0 1

@[simp] theorem lie_symX1_symX3 (α β : ℝ) : ⁅symX1 α β, symX3 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 0 2

@[simp] theorem lie_symX1_symX4 (α β : ℝ) : ⁅symX1 α β, symX4 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 0 3

@[simp] theorem lie_symX2_symX3 (α β : ℝ) : ⁅symX2 α β, symX3 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 1 2

@[simp] theorem lie_symX2_symX4 (α β : ℝ) : ⁅symX2 α β, symX4 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 1 3

@[simp] theorem lie_symX3_symX4 (α β : ℝ) : ⁅symX3 α β, symX4 α β⁆ = 0 :=
  lie_abGen_abGen (weightVec4 α β) 2 3

/-! ### Adjoint Action Matrices $M_1^{s_1}, \dots, M_5^{s_5}$ and Composite Action -/

/-- Coordinate vector $(a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5$ of
$\mathbf{X} = \sum_{i=1}^5 a_i \mathbf{X}_i \in \mathfrak{g}$. -/
def symCoordVec {α β : ℝ} (X : SymmetryAlg5 α β) : Fin 5 → ℝ :=
  ![X.ab 0, X.ab 1, X.ab 2, X.ab 3, X.scale]

theorem symCoordVec_def {α β : ℝ} (X : SymmetryAlg5 α β) :
    symCoordVec X = ![X.ab 0, X.ab 1, X.ab 2, X.ab 3, X.scale] := rfl

@[simp] theorem symCoordVec_zero {α β : ℝ} (X : SymmetryAlg5 α β) : symCoordVec X 0 = X.ab 0 := rfl
@[simp] theorem symCoordVec_one {α β : ℝ} (X : SymmetryAlg5 α β) : symCoordVec X 1 = X.ab 1 := rfl
@[simp] theorem symCoordVec_two {α β : ℝ} (X : SymmetryAlg5 α β) : symCoordVec X 2 = X.ab 2 := rfl
@[simp] theorem symCoordVec_three {α β : ℝ} (X : SymmetryAlg5 α β) : symCoordVec X 3 = X.ab 3 := rfl
@[simp] theorem symCoordVec_four {α β : ℝ} (X : SymmetryAlg5 α β) : symCoordVec X 4 = X.scale := rfl

/-- `symCoordVec` is injective. -/
theorem symCoordVec_injective {α β : ℝ} : Function.Injective (@symCoordVec α β) := by
  intro X Y h
  exact ext_sym (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3) (congrFun h 4)

/-- `symCoordVec X` coincides with the coordinate representation of `X` in `symBasis α β`. -/
theorem symCoordVec_eq_repr {α β : ℝ} (X : SymmetryAlg5 α β) :
    symCoordVec X = (symBasis α β).repr X := by
  ext i; fin_cases i <;> rfl

/-- Elementary adjoint matrix $M_1^{s_1}$ (`RevisedNew.tex`, lines 288–296). -/
def adjointMatrix1 (s₁ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     -s₁, 0, 0, 0, 1]

/-- Elementary adjoint matrix $M_2^{s_2}$ (`RevisedNew.tex`, lines 298–306). -/
def adjointMatrix2 (s₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, -s₂, 0, 0, 1]

/-- Elementary adjoint matrix $M_3^{s_3}$ (`RevisedNew.tex`, lines 308–316). -/
def adjointMatrix3 (s₃ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, -s₃, 0, 1]

/-- Elementary adjoint matrix $M_4^{s_4} = I_5$ (`RevisedNew.tex`, line 318). -/
def adjointMatrix4 (_s₄ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 : Matrix (Fin 5) (Fin 5) ℝ)

/-- Elementary adjoint matrix $M_5^{s_5}$ (`RevisedNew.tex`, lines 319–327). -/
noncomputable def adjointMatrix5 (s₅ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![Real.exp s₅, 0, 0, 0, 0;
     0, Real.exp s₅, 0, 0, 0;
     0, 0, Real.exp s₅, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

theorem adjointMatrix1_def (s₁ : ℝ) :
    adjointMatrix1 s₁ =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 1, 0;
         -s₁, 0, 0, 0, 1] := rfl

theorem adjointMatrix2_def (s₂ : ℝ) :
    adjointMatrix2 s₂ =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 1, 0;
         0, -s₂, 0, 0, 1] := rfl

theorem adjointMatrix3_def (s₃ : ℝ) :
    adjointMatrix3 s₃ =
      !![1, 0, 0, 0, 0;
         0, 1, 0, 0, 0;
         0, 0, 1, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, -s₃, 0, 1] := rfl

theorem adjointMatrix4_def (s₄ : ℝ) :
    adjointMatrix4 s₄ = (1 : Matrix (Fin 5) (Fin 5) ℝ) := rfl

theorem adjointMatrix5_def (s₅ : ℝ) :
    adjointMatrix5 s₅ =
      !![Real.exp s₅, 0, 0, 0, 0;
         0, Real.exp s₅, 0, 0, 0;
         0, 0, Real.exp s₅, 0, 0;
         0, 0, 0, 1, 0;
         0, 0, 0, 0, 1] := rfl

/-- Right-multiplication by `adjointMatrix1 s₁` matches `shiftAut (weightVec4 α β) 0 (s₁ / α)`. -/
theorem symCoordVec_shiftAut0 {α β : ℝ} (hα : α ≠ 0) (s₁ : ℝ) (X : SymmetryAlg5 α β) :
    symCoordVec (shiftAut (weightVec4 α β) 0 (s₁ / α) X) =
      Matrix.vecMul (symCoordVec X) (adjointMatrix1 s₁) := by
  ext i; fin_cases i <;>
    simp [adjointMatrix1, Matrix.vecMul, dotProduct, Fin.sum_univ_five,
      shiftAut_def, weightVec4, div_mul_cancel₀ _ hα]; ring

/-- Right-multiplication by `adjointMatrix2 s₂` matches `shiftAut (weightVec4 α β) 1 (s₂ / β)`. -/
theorem symCoordVec_shiftAut1 {α β : ℝ} (hβ : β ≠ 0) (s₂ : ℝ) (X : SymmetryAlg5 α β) :
    symCoordVec (shiftAut (weightVec4 α β) 1 (s₂ / β) X) =
      Matrix.vecMul (symCoordVec X) (adjointMatrix2 s₂) := by
  ext i; fin_cases i <;>
    simp [adjointMatrix2, Matrix.vecMul, dotProduct, Fin.sum_univ_five,
      shiftAut_def, weightVec4, div_mul_cancel₀ _ hβ]; ring

/-- Right-multiplication by `adjointMatrix3 s₃` matches `shiftAut (weightVec4 α β) 2 (s₃ / β)`. -/
theorem symCoordVec_shiftAut2 {α β : ℝ} (hβ : β ≠ 0) (s₃ : ℝ) (X : SymmetryAlg5 α β) :
    symCoordVec (shiftAut (weightVec4 α β) 2 (s₃ / β) X) =
      Matrix.vecMul (symCoordVec X) (adjointMatrix3 s₃) := by
  ext i; fin_cases i <;>
    simp [adjointMatrix3, Matrix.vecMul, dotProduct, Fin.sum_univ_five,
      shiftAut_def, weightVec4, div_mul_cancel₀ _ hβ]; ring

/-- Right-multiplication by `adjointMatrix4 s₄` matches `LieEquiv.refl`. -/
theorem symCoordVec_refl (α β s₄ : ℝ) (X : SymmetryAlg5 α β) :
    symCoordVec ((LieEquiv.refl : SymmetryAlg5 α β ≃ₗ⁅ℝ⁆ SymmetryAlg5 α β) X) =
      Matrix.vecMul (symCoordVec X) (adjointMatrix4 s₄) := by
  simp [adjointMatrix4]

/-- Right-multiplication by `diagonal ![exp (α * s₅), exp (β * s₅), exp (β * s₅), 1, 1]` matches
`scaleAut (weightVec4 α β) s₅`. -/
theorem symCoordVec_scaleAut (α β s₅ : ℝ) (X : SymmetryAlg5 α β) :
    symCoordVec (scaleAut (weightVec4 α β) s₅ X) =
      Matrix.vecMul (symCoordVec X)
        (Matrix.diagonal ![Real.exp (α * s₅), Real.exp (β * s₅), Real.exp (β * s₅), 1, 1]) := by
  ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, mul_comm]

/-- At `(α, β) = (1, 1)`, right-multiplication by `adjointMatrix5 s₅` matches
`scaleAut (weightVec4 1 1) s₅`. -/
theorem symCoordVec_scaleAut_one_one (s₅ : ℝ) (X : SymmetryAlg5 1 1) :
    symCoordVec (scaleAut (weightVec4 1 1) s₅ X) =
      Matrix.vecMul (symCoordVec X) (adjointMatrix5 s₅) := by
  ext i; fin_cases i <;>
    simp [adjointMatrix5, Matrix.vecMul, dotProduct, Fin.sum_univ_five, mul_comm]

/-- Basis matrix of `shiftAut (weightVec4 α β) 0 (s₁ / α)` equals `(adjointMatrix1 s₁)ᵀ`. -/
theorem toMatrix_shiftAut0 {α β : ℝ} (hα : α ≠ 0) (s₁ : ℝ) :
    LinearMap.toMatrix (symBasis α β) (symBasis α β)
      (shiftAut (weightVec4 α β) 0 (s₁ / α)).toLinearMap = (adjointMatrix1 s₁)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← symCoordVec_eq_repr]
  change symCoordVec (shiftAut (weightVec4 α β) 0 (s₁ / α) (symBasis α β j)) i =
    (adjointMatrix1 s₁)ᵀ i j
  rw [symCoordVec_shiftAut0 hα]
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix1, Matrix.vecMul, dotProduct, Fin.sum_univ_five]

/-- Basis matrix of `shiftAut (weightVec4 α β) 1 (s₂ / β)` equals `(adjointMatrix2 s₂)ᵀ`. -/
theorem toMatrix_shiftAut1 {α β : ℝ} (hβ : β ≠ 0) (s₂ : ℝ) :
    LinearMap.toMatrix (symBasis α β) (symBasis α β)
      (shiftAut (weightVec4 α β) 1 (s₂ / β)).toLinearMap = (adjointMatrix2 s₂)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← symCoordVec_eq_repr]
  change symCoordVec (shiftAut (weightVec4 α β) 1 (s₂ / β) (symBasis α β j)) i =
    (adjointMatrix2 s₂)ᵀ i j
  rw [symCoordVec_shiftAut1 hβ]
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix2, Matrix.vecMul, dotProduct, Fin.sum_univ_five]

/-- Basis matrix of `shiftAut (weightVec4 α β) 2 (s₃ / β)` equals `(adjointMatrix3 s₃)ᵀ`. -/
theorem toMatrix_shiftAut2 {α β : ℝ} (hβ : β ≠ 0) (s₃ : ℝ) :
    LinearMap.toMatrix (symBasis α β) (symBasis α β)
      (shiftAut (weightVec4 α β) 2 (s₃ / β)).toLinearMap = (adjointMatrix3 s₃)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← symCoordVec_eq_repr]
  change symCoordVec (shiftAut (weightVec4 α β) 2 (s₃ / β) (symBasis α β j)) i =
    (adjointMatrix3 s₃)ᵀ i j
  rw [symCoordVec_shiftAut2 hβ]
  fin_cases i <;> fin_cases j <;>
    simp [adjointMatrix3, Matrix.vecMul, dotProduct, Fin.sum_univ_five]

/-- Agreement of `shiftAut (weightVec4 α β) 0 (s₁ / α)` with `TauCeti.expAd`. -/
theorem shiftAut0_eq_expAd (α β s₁ : ℝ) :
    let : LieAlgebra ℚ (SymmetryAlg5 α β) := TauCeti.ratLieAlgebra ℝ (SymmetryAlg5 α β)
    shiftAut (weightVec4 α β) 0 (s₁ / α) =
      TauCeti.expAd (K := ℝ) (-(s₁ / α) • symX1 α β)
        (isNilpotent_ad_neg_smul_abGen (weightVec4 α β) 0 (s₁ / α)).exists_pow_apply_eq_zero :=
  shiftAut_eq_expAd (weightVec4 α β) 0 (s₁ / α)

/-- Agreement of `shiftAut (weightVec4 α β) 1 (s₂ / β)` with `TauCeti.expAd`. -/
theorem shiftAut1_eq_expAd (α β s₂ : ℝ) :
    let : LieAlgebra ℚ (SymmetryAlg5 α β) := TauCeti.ratLieAlgebra ℝ (SymmetryAlg5 α β)
    shiftAut (weightVec4 α β) 1 (s₂ / β) =
      TauCeti.expAd (K := ℝ) (-(s₂ / β) • symX2 α β)
        (isNilpotent_ad_neg_smul_abGen (weightVec4 α β) 1 (s₂ / β)).exists_pow_apply_eq_zero :=
  shiftAut_eq_expAd (weightVec4 α β) 1 (s₂ / β)

/-- Agreement of `shiftAut (weightVec4 α β) 2 (s₃ / β)` with `TauCeti.expAd`. -/
theorem shiftAut2_eq_expAd (α β s₃ : ℝ) :
    let : LieAlgebra ℚ (SymmetryAlg5 α β) := TauCeti.ratLieAlgebra ℝ (SymmetryAlg5 α β)
    shiftAut (weightVec4 α β) 2 (s₃ / β) =
      TauCeti.expAd (K := ℝ) (-(s₃ / β) • symX3 α β)
        (isNilpotent_ad_neg_smul_abGen (weightVec4 α β) 2 (s₃ / β)).exists_pow_apply_eq_zero :=
  shiftAut_eq_expAd (weightVec4 α β) 2 (s₃ / β)

/-- Left multiplication by the product $M_1^{s_1} M_2^{s_2} M_3^{s_3} M_4^{s_4} M_5^{s_5}$ on a
column coordinate vector $a = (a_1, a_2, a_3, a_4, a_5)^{\mathsf{T}}$ (`RevisedNew.tex`,
lines 332–333). -/
noncomputable def paperCompositeAction (s₁ s₂ s₃ s₄ s₅ : ℝ) (a : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Matrix.mulVec
    (adjointMatrix1 s₁ * adjointMatrix2 s₂ * adjointMatrix3 s₃ *
      adjointMatrix4 s₄ * adjointMatrix5 s₅) a

theorem paperCompositeAction_def (s₁ s₂ s₃ s₄ s₅ : ℝ) (a : Fin 5 → ℝ) :
    paperCompositeAction s₁ s₂ s₃ s₄ s₅ a =
      Matrix.mulVec
        (adjointMatrix1 s₁ * adjointMatrix2 s₂ * adjointMatrix3 s₃ *
          adjointMatrix4 s₄ * adjointMatrix5 s₅) a := rfl

/-- Exact component formula for $F_5^{s_5} \circ F_4^{s_4} \circ F_3^{s_3} \circ F_2^{s_2} \circ
F_1^{s_1}$ (`RevisedNew.tex`, lines 332–333). -/
theorem paperCompositeAction_apply (s₁ s₂ s₃ s₄ s₅ : ℝ) (a : Fin 5 → ℝ) :
    paperCompositeAction s₁ s₂ s₃ s₄ s₅ a =
      ![a 0 * Real.exp s₅, a 1 * Real.exp s₅, a 2 * Real.exp s₅, a 3,
        a 4 - a 0 * s₁ * Real.exp s₅ - a 1 * s₂ * Real.exp s₅ - a 2 * s₃ * Real.exp s₅] := by
  ext i; fin_cases i <;>
    simp [paperCompositeAction, adjointMatrix1, adjointMatrix2, adjointMatrix3,
      adjointMatrix4, adjointMatrix5, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_five] <;> ring

/-- True composite inner adjoint automorphism
$F_5^{s_5} \circ F_4^{s_4} \circ F_3^{s_3} \circ F_2^{s_2} \circ F_1^{s_1}$
on `SymmetryAlg5 α β`. -/
theorem compositeInnerAut_apply {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (s₁ s₂ s₃ s₅ : ℝ) (X : SymmetryAlg5 α β) :
    (((shiftAut (weightVec4 α β) 0 (s₁ / α)).trans
        (shiftAut (weightVec4 α β) 1 (s₂ / β))).trans
      (((shiftAut (weightVec4 α β) 2 (s₃ / β)).trans LieEquiv.refl).trans
        (scaleAut (weightVec4 α β) s₅))) X =
      ⟨![Real.exp (α * s₅) * (X.ab 0 - s₁ * X.scale),
         Real.exp (β * s₅) * (X.ab 1 - s₂ * X.scale),
         Real.exp (β * s₅) * (X.ab 2 - s₃ * X.scale),
         X.ab 3], X.scale⟩ := by
  refine ext_sym ?_ ?_ ?_ ?_ ?_ <;>
    simp [shiftAut_def, weightVec4, div_mul_cancel₀ _ hα, div_mul_cancel₀ _ hβ] <;> ring

/-! ### The Paper's Eight-Family Candidate List (`arXiv:2204.08028`, Theorem 2) -/

/-- The eight-family candidate set of one-dimensional subalgebra generators stated in Theorem 2
of Bakhshandeh-Chamazkoti and Alipour (`arXiv:2204.08028`, lines 271–279),
restricted to nonzero generators in family `(4)`. -/
def paperEightFamilySet (α β : ℝ) : Set (SymmetryAlg5 α β) :=
  { X | ∃ a₂ a₃ a₄ : ℝ,
      X = symX1 α β + a₂ • symX2 α β + a₃ • symX3 α β + a₄ • symX4 α β } ∪
  { X | ∃ b₄ : ℝ, X = symX3 α β + b₄ • symX4 α β } ∪
  { X | ∃ c₄ : ℝ, X = symX2 α β + c₄ • symX4 α β } ∪
  { X | ∃ d₄ d₅ : ℝ, (d₄ ≠ 0 ∨ d₅ ≠ 0) ∧ X = d₄ • symX4 α β + d₅ • symX5 α β } ∪
  { X | ∃ e₃ e₄ e₅ : ℝ, e₃ ≠ 0 ∧
      X = symX2 α β + e₃ • symX3 α β + e₄ • symX4 α β + e₅ • symX5 α β } ∪
  { X | ∃ f₃ f₄ f₅ : ℝ, f₃ ≠ 0 ∧
      X = symX1 α β + f₃ • symX3 α β + f₄ • symX4 α β + f₅ • symX5 α β } ∪
  { X | ∃ g₂ g₄ g₅ : ℝ, g₂ ≠ 0 ∧
      X = symX1 α β + g₂ • symX2 α β + g₄ • symX4 α β + g₅ • symX5 α β } ∪
  { X | ∃ h₂ h₃ h₄ h₅ : ℝ, h₂ ≠ 0 ∧ h₃ ≠ 0 ∧
      X = symX1 α β + h₂ • symX2 α β + h₃ • symX3 α β + h₄ • symX4 α β + h₅ • symX5 α β }

theorem paperEightFamilySet_def (α β : ℝ) :
    paperEightFamilySet α β =
      { X | ∃ a₂ a₃ a₄ : ℝ,
          X = symX1 α β + a₂ • symX2 α β + a₃ • symX3 α β + a₄ • symX4 α β } ∪
      { X | ∃ b₄ : ℝ, X = symX3 α β + b₄ • symX4 α β } ∪
      { X | ∃ c₄ : ℝ, X = symX2 α β + c₄ • symX4 α β } ∪
      { X | ∃ d₄ d₅ : ℝ, (d₄ ≠ 0 ∨ d₅ ≠ 0) ∧ X = d₄ • symX4 α β + d₅ • symX5 α β } ∪
      { X | ∃ e₃ e₄ e₅ : ℝ, e₃ ≠ 0 ∧
          X = symX2 α β + e₃ • symX3 α β + e₄ • symX4 α β + e₅ • symX5 α β } ∪
      { X | ∃ f₃ f₄ f₅ : ℝ, f₃ ≠ 0 ∧
          X = symX1 α β + f₃ • symX3 α β + f₄ • symX4 α β + f₅ • symX5 α β } ∪
      { X | ∃ g₂ g₄ g₅ : ℝ, g₂ ≠ 0 ∧
          X = symX1 α β + g₂ • symX2 α β + g₄ • symX4 α β + g₅ • symX5 α β } ∪
      { X | ∃ h₂ h₃ h₄ h₅ : ℝ, h₂ ≠ 0 ∧ h₃ ≠ 0 ∧
          X = symX1 α β + h₂ • symX2 α β + h₃ • symX3 α β + h₄ • symX4 α β + h₅ • symX5 α β } := rfl

/-- Every member of `paperEightFamilySet α β` is nonzero. -/
theorem paperEightFamilySet_ne_zero (α β : ℝ) :
    ∀ X ∈ paperEightFamilySet α β, X ≠ 0 := by
  rintro X (((((((⟨a₂, a₃, a₄, rfl⟩ | ⟨b₄, rfl⟩) | ⟨c₄, rfl⟩) |
      ⟨d₄, d₅, hd, rfl⟩) | ⟨e₃, e₄, e₅, -, rfl⟩) |
      ⟨f₃, f₄, f₅, -, rfl⟩) | ⟨g₂, g₄, g₅, -, rfl⟩) |
      ⟨h₂, h₃, h₄, h₅, -, -, rfl⟩) h0
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 0) h0; simp at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 2) h0; simp at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 1) h0; simp at h
  · rcases hd with hd4 | hd5
    · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 3) h0; simp [hd4] at h
    · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.scale) h0; simp [hd5] at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 1) h0; simp at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 0) h0; simp at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 0) h0; simp at h
  · have h := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 0) h0; simp at h

/-- **Exhaustiveness of the eight-family list**: for `α ≠ 0` and `β ≠ 0`, every nonzero element
`X : SymmetryAlg5 α β` is mapped by `adjointAutGroup ![α, β, β, 0]` to a nonzero scalar multiple
of a member of `paperEightFamilySet α β` (even with `e₅ = f₅ = g₅ = h₅ = 0`). -/
theorem paperEightFamilySet_exhaustive {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (X : SymmetryAlg5 α β) (hX : X ≠ 0) :
    ∃ Y ∈ paperEightFamilySet α β,
      ∃ g ∈ adjointAutGroup (weightVec4 α β), ∃ c : ℝ, c ≠ 0 ∧ g X = c • Y := by
  by_cases hxs : X.scale ≠ 0
  · obtain ⟨y, ⟨hys, hyab⟩, g, hg, hgx⟩ := exists_mem_adjointAutGroup_scale_one (weightVec4 α β) hxs
    let Y : SymmetryAlg5 α β := y.ab 3 • symX4 α β + (1 : ℝ) • symX5 α β
    have hyY : y = Y := ext_sym
      (by simp [Y, hyab 0 hα]) (by simp [Y, hyab 1 hβ]) (by simp [Y, hyab 2 hβ])
      (by simp [Y]) (by simp [Y, hys])
    exact ⟨Y, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨y.ab 3, 1, Or.inr one_ne_zero, rfl⟩)))),
      g, hg, X.scale, hxs, hyY ▸ hgx⟩
  · push Not at hxs
    have hrefl := (isAutSubgroup_adjointAutGroup (weightVec4 α β)).refl_mem
    by_cases hx0 : X.ab 0 = 0
    · by_cases hx1 : X.ab 1 = 0
      · by_cases hx2 : X.ab 2 = 0
        · have hx3 : X.ab 3 ≠ 0 := fun h3 ↦ hX (ext_sym hx0 hx1 hx2 h3 hxs)
          let Y : SymmetryAlg5 α β := X.ab 3 • symX4 α β + (0 : ℝ) • symX5 α β
          refine ⟨Y, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨X.ab 3, 0, Or.inl hx3, rfl⟩)))),
            LieEquiv.refl, hrefl, 1, one_ne_zero, ?_⟩
          exact ext_sym (by simp [Y, hx0]) (by simp [Y, hx1]) (by simp [Y, hx2])
            (by simp [Y]) (by simp [Y, hxs])
        · let Y : SymmetryAlg5 α β := symX3 α β + (X.ab 3 / X.ab 2) • symX4 α β
          refine ⟨Y, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))),
            LieEquiv.refl, hrefl, X.ab 2, hx2, ?_⟩
          exact ext_sym (by simp [Y, hx0]) (by simp [Y, hx1]) (by simp [Y])
            (by simp [Y, mul_div_cancel₀ _ hx2]) (by simp [Y, hxs])
      · by_cases hx2 : X.ab 2 = 0
        · let Y : SymmetryAlg5 α β := symX2 α β + (X.ab 3 / X.ab 1) • symX4 α β
          refine ⟨Y, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))))),
            LieEquiv.refl, hrefl, X.ab 1, hx1, ?_⟩
          exact ext_sym (by simp [Y, hx0]) (by simp [Y]) (by simp [Y, hx2])
            (by simp [Y, mul_div_cancel₀ _ hx1]) (by simp [Y, hxs])
        · let Y : SymmetryAlg5 α β :=
            symX2 α β + (X.ab 2 / X.ab 1) • symX3 α β + (X.ab 3 / X.ab 1) • symX4 α β +
              (0 : ℝ) • symX5 α β
          refine ⟨Y, Or.inl (Or.inl (Or.inl (Or.inr
              ⟨_, _, 0, div_ne_zero hx2 hx1, rfl⟩))),
            LieEquiv.refl, hrefl, X.ab 1, hx1, ?_⟩
          exact ext_sym (by simp [Y, hx0]) (by simp [Y])
            (by simp [Y, mul_div_cancel₀ _ hx1]) (by simp [Y, mul_div_cancel₀ _ hx1])
            (by simp [Y, hxs])
    · let Y : SymmetryAlg5 α β :=
        symX1 α β + (X.ab 1 / X.ab 0) • symX2 α β + (X.ab 2 / X.ab 0) • symX3 α β +
          (X.ab 3 / X.ab 0) • symX4 α β
      refine ⟨Y, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, _, rfl⟩)))))),
        LieEquiv.refl, hrefl, X.ab 0, hx0, ?_⟩
      exact ext_sym (by simp [Y])
        (by simp [Y, mul_div_cancel₀ _ hx0]) (by simp [Y, mul_div_cancel₀ _ hx0])
        (by simp [Y, mul_div_cancel₀ _ hx0]) (by simp [Y, hxs])

/-- Overlap between families `(1)` and `(6)` in `paperEightFamilySet α β`: $\mathbf{X}_1 +
\mathbf{X}_3$ belongs to both families simultaneously. -/
theorem symX1_add_symX3_mem_families1_and_6 (α β : ℝ) :
    (∃ a₂ a₃ a₄ : ℝ, symX1 α β + symX3 α β =
      symX1 α β + a₂ • symX2 α β + a₃ • symX3 α β + a₄ • symX4 α β) ∧
    (∃ f₃ f₄ f₅ : ℝ, f₃ ≠ 0 ∧ symX1 α β + symX3 α β =
      symX1 α β + f₃ • symX3 α β + f₄ • symX4 α β + f₅ • symX5 α β) :=
  ⟨⟨0, 1, 0, by simp⟩, ⟨1, 0, 0, one_ne_zero, by simp⟩⟩

/-- Conjugacy elimination of the $\mathbf{X}_1$ term when $f_5 \neq 0$: for $\alpha \neq 0$,
$\mathbf{X}_1 + \mathbf{X}_3 + \mathbf{X}_5$ (in family `(6)`) is mapped by
`shiftAut (weightVec4 α β) 0 (1 / α)` to $\mathbf{X}_3 + \mathbf{X}_5$. -/
theorem shiftAut0_symX1_add_symX3_add_symX5 {α β : ℝ} (hα : α ≠ 0) :
    shiftAut (weightVec4 α β) 0 (1 / α) (symX1 α β + symX3 α β + symX5 α β) =
      symX3 α β + symX5 α β := by
  refine ext_sym ?_ ?_ ?_ ?_ ?_ <;>
    simp [shiftAut_def, weightVec4, inv_mul_cancel₀ hα]

/-- **Counterexample to Ovsiannikov pairwise inequivalence of `paperEightFamilySet`**: for every
$\alpha \neq 0$, the distinct elements $\mathbf{X}_1 + \mathbf{X}_4$ and
$\mathbf{X}_1 + 2\mathbf{X}_4$ both lie in family `(1)` of `paperEightFamilySet α β` and span
conjugate one-dimensional subalgebras under `adjointAutGroup ![α, β, β, 0]`. -/
theorem not_isOptimalOneDimSystem_paperEightFamilySet {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ¬ LieAlgebra.IsOptimalOneDimSystem
        (adjointAutGroup (weightVec4 α β)) (paperEightFamilySet α β) := by
  intro hopt
  let Y₁ : SymmetryAlg5 α β := symX1 α β + symX4 α β
  let Y₂ : SymmetryAlg5 α β := symX1 α β + (2 : ℝ) • symX4 α β
  have hY₁ : Y₁ ∈ paperEightFamilySet α β :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, 0, 1, by simp [Y₁]⟩))))))
  have hY₂ : Y₂ ∈ paperEightFamilySet α β :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, 0, 2, by simp [Y₂]⟩))))))
  let s : ℝ := Real.log 2 / α
  have hconj : scaleAut (weightVec4 α β) s Y₂ = (2 : ℝ) • Y₁ := by
    have hexp : Real.exp (α * s) = 2 := by
      rw [mul_div_cancel₀ _ hα, Real.exp_log (by norm_num)]
    exact ext_sym (by simp [Y₁, Y₂, hexp]) (by simp [Y₁, Y₂]) (by simp [Y₁, Y₂])
      (by simp [Y₁, Y₂]) (by simp [Y₁, Y₂])
  have heq : Y₂ = Y₁ :=
    hopt.2.2 Y₂ hY₂ Y₁ hY₁ ⟨scaleAut (weightVec4 α β) s,
      scaleAut_mem_adjointAutGroup (weightVec4 α β) s, 2, two_ne_zero, hconj⟩
  have h3 := congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 3) heq
  norm_num [Y₁, Y₂] at h3

/-- Subalgebra-level failure of optimality for `paperEightFamilySet α β` (`α ≠ 0`). -/
theorem not_isOptimalSubalgebraSystem_paperEightFamilySet {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ¬ LieSubalgebra.IsOptimalSubalgebraSystem
        (adjointAutGroup (weightVec4 α β))
        (LieAlgebra.oneDimSubalgebras ℝ (SymmetryAlg5 α β))
        (LieAlgebra.oneDimSubalgebra ℝ '' paperEightFamilySet α β) := by
  intro hsub
  let Y₁ : SymmetryAlg5 α β := symX1 α β + symX4 α β
  let Y₂ : SymmetryAlg5 α β := symX1 α β + (2 : ℝ) • symX4 α β
  have hY₁ : Y₁ ∈ paperEightFamilySet α β :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, 0, 1, by simp [Y₁]⟩))))))
  have hY₂ : Y₂ ∈ paperEightFamilySet α β :=
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨0, 0, 2, by simp [Y₂]⟩))))))
  have hY₂_ne : Y₂ ≠ 0 := paperEightFamilySet_ne_zero α β Y₂ hY₂
  let s : ℝ := Real.log 2 / α
  have hscale : scaleAut (weightVec4 α β) s Y₂ = (2 : ℝ) • Y₁ := by
    have hexp : Real.exp (α * s) = 2 := by
      rw [mul_div_cancel₀ _ hα, Real.exp_log (by norm_num)]
    exact ext_sym (by simp [Y₁, Y₂, hexp]) (by simp [Y₁, Y₂]) (by simp [Y₁, Y₂])
      (by simp [Y₁, Y₂]) (by simp [Y₁, Y₂])
  have hconj : LieSubalgebra.AreConjugateUnder (adjointAutGroup (weightVec4 α β))
      (LieAlgebra.oneDimSubalgebra ℝ Y₂) (LieAlgebra.oneDimSubalgebra ℝ Y₁) := by
    refine ⟨scaleAut (weightVec4 α β) s, scaleAut_mem_adjointAutGroup (weightVec4 α β) s, ?_⟩
    simp only [LieAlgebra.map_oneDimSubalgebra, LieEquiv.coe_toLieHom, hscale]
    exact ((LieAlgebra.oneDimSubalgebra_eq_iff
      (paperEightFamilySet_ne_zero α β Y₁ hY₁)).mpr ⟨2, two_ne_zero, rfl⟩).symm
  have hsub_eq := hsub.2.2 _ ⟨Y₂, hY₂, rfl⟩ _ ⟨Y₁, hY₁, rfl⟩ hconj
  obtain ⟨c, -, hY₁c⟩ := (LieAlgebra.oneDimSubalgebra_eq_iff hY₂_ne).mp hsub_eq
  have h0 : (1 : ℝ) = c := by
    simpa [Y₁, Y₂] using congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 0) hY₁c
  have h3 : (1 : ℝ) = c * 2 := by
    simpa [Y₁, Y₂] using congrArg (fun Z : SymmetryAlg5 α β ↦ Z.ab 3) hY₁c
  linarith

/-! ### Sharp Five-Family Ovsiannikov Optimal One-Dimensional System ($\alpha, \beta > 0$) -/

/-- The sharp, irredundant five-family Ovsiannikov optimal one-dimensional vector system for
`SymmetryAlg5 α β` ($\alpha, \beta > 0$). -/
def sharpOptimalOneDimSet (α β : ℝ) : Set (SymmetryAlg5 α β) :=
  diagonalWeight4OptimalSet (weightVec4 α β)

theorem sharpOptimalOneDimSet_def (α β : ℝ) :
    sharpOptimalOneDimSet α β = diagonalWeight4OptimalSet (weightVec4 α β) := rfl

@[simp, grind =] theorem mem_sharpOptimalOneDimSet_iff (α β : ℝ) (X : SymmetryAlg5 α β) :
    X ∈ sharpOptimalOneDimSet α β ↔ X ∈ diagonalWeight4OptimalSet (weightVec4 α β) := Iff.rfl

/-- Family 1 of `sharpOptimalOneDimSet α β`: $\mathbf{X}_5 + d_4 \mathbf{X}_4$
($d_4 \in \mathbb{R}$). -/
theorem symX5_add_smul_symX4_mem_sharpOptimalOneDimSet (α β d₄ : ℝ) :
    symX5 α β + d₄ • symX4 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inl (Or.inl (Or.inl ⟨by simp, by simp, by simp, by simp⟩)))

/-- Family 2 of `sharpOptimalOneDimSet α β`: $\mathbf{X}_4$. -/
theorem symX4_mem_sharpOptimalOneDimSet (α β : ℝ) :
    symX4 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inl (Or.inl (Or.inr rfl)))

/-- Family 3 of `sharpOptimalOneDimSet α β`: $\mathbf{X}_1 + \varepsilon \mathbf{X}_4$ for
$\varepsilon \in \{-1, 0, 1\}$. -/
theorem symX1_add_smul_symX4_mem_sharpOptimalOneDimSet (α β ε : ℝ)
    (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) :
    symX1 α β + ε • symX4 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inl (Or.inr ⟨by simp, by simp, by simp, by simp, by simpa using hε⟩))

/-- Family 4a of `sharpOptimalOneDimSet α β`: $\mathbf{X}_2 + a \mathbf{X}_3$
($a \in \mathbb{R}$). -/
theorem symX2_add_smul_symX3_mem_sharpOptimalOneDimSet (α β a : ℝ) :
    symX2 α β + a • symX3 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inr ⟨by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩)

/-- Family 4b of `sharpOptimalOneDimSet α β`: $\mathbf{X}_3$. -/
theorem symX3_mem_sharpOptimalOneDimSet (α β : ℝ) :
    symX3 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inr ⟨by simp, by simp, Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)⟩)

/-- Family 4c of `sharpOptimalOneDimSet α β`: $a \mathbf{X}_2 + b \mathbf{X}_3 + \mathbf{X}_4$
for $(a, b)$ on the unit circle $a^2 + b^2 = 1$. -/
theorem unitCircle_xy_add_symX4_mem_sharpOptimalOneDimSet (α β a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    a • symX2 α β + b • symX3 α β + symX4 α β ∈ sharpOptimalOneDimSet α β :=
  Or.inl (Or.inr ⟨by simp, by simp, Or.inr (Or.inr ⟨by simpa using hab, by simp⟩)⟩)

/-- Family 5a of `sharpOptimalOneDimSet α β` when $\alpha = \beta$:
$\mathbf{X}_1 + a \mathbf{X}_2 + b \mathbf{X}_3 + \varepsilon \mathbf{X}_4$ for
$(a, b) \neq (0, 0)$ and $\varepsilon \in \{-1, 0, 1\}$. -/
theorem symX1_add_xy_add_eps_mem_sharpOptimalOneDimSet (α β a b ε : ℝ)
    (hαβ : α = β) (hab : a ≠ 0 ∨ b ≠ 0) (hε : ε = -1 ∨ ε = 0 ∨ ε = 1) :
    symX1 α β + a • symX2 α β + b • symX3 α β + ε • symX4 α β ∈
      sharpOptimalOneDimSet α β :=
  Or.inr ⟨by simp, by simp, by simpa using hab,
    Or.inl ⟨by simpa [weightVec4] using hαβ, by simpa using hε⟩⟩

/-- Family 5b of `sharpOptimalOneDimSet α β` when $\alpha \neq \beta$:
$\mathbf{X}_1 + a \mathbf{X}_2 + b \mathbf{X}_3 + c \mathbf{X}_4$ for
$a^2 + b^2 = 1$ and $c \in \mathbb{R}$. -/
theorem symX1_add_unitCircle_xy_add_smul_symX4_mem_sharpOptimalOneDimSet (α β a b c : ℝ)
    (hαβ : α ≠ β) (hab : a ^ 2 + b ^ 2 = 1) :
    symX1 α β + a • symX2 α β + b • symX3 α β + c • symX4 α β ∈
      sharpOptimalOneDimSet α β := by
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    nlinarith [h.1, h.2, hab]
  exact Or.inr ⟨by simp, by simp, by simpa using hab',
    Or.inr ⟨by simpa [weightVec4] using hαβ, by simpa using hab⟩⟩

/-- **Sharp optimal one-dimensional vector system for `SymmetryAlg5 α β`**: for every $\alpha > 0$
and $\beta > 0$, `sharpOptimalOneDimSet α β` is an Ovsiannikov optimal one-dimensional system
under `adjointAutGroup ![α, β, β, 0]`. -/
theorem isOptimalOneDimSystem_sharpOptimalOneDimSet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LieAlgebra.IsOptimalOneDimSystem
      (adjointAutGroup (weightVec4 α β)) (sharpOptimalOneDimSet α β) :=
  isOptimalOneDimSystem_diagonalWeight4 hα hβ rfl rfl

/-- **Sharp optimal one-dimensional subalgebra system for `SymmetryAlg5 α β`**: for every
$\alpha > 0$ and $\beta > 0$, the cyclic subalgebras generated by `sharpOptimalOneDimSet α β`
form an Ovsiannikov optimal system of one-dimensional subalgebras of `SymmetryAlg5 α β`. -/
theorem isOptimalSubalgebraSystem_sharpOptimalOneDimSet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (adjointAutGroup (weightVec4 α β))
      (LieAlgebra.oneDimSubalgebras ℝ (SymmetryAlg5 α β))
      (LieAlgebra.oneDimSubalgebra ℝ '' sharpOptimalOneDimSet α β) :=
  isOptimalSubalgebraSystem_diagonalWeight4 hα hβ rfl rfl

/-- Concrete fractional-order optimal one-dimensional vector system at $(\alpha, \beta) =
(1/2, 2/3)$. -/
theorem isOptimalOneDimSystem_sharpOptimalOneDimSet_half_twoThirds :
    LieAlgebra.IsOptimalOneDimSystem
      (adjointAutGroup (weightVec4 (1 / 2) (2 / 3)))
      (sharpOptimalOneDimSet (1 / 2) (2 / 3)) :=
  isOptimalOneDimSystem_sharpOptimalOneDimSet (by norm_num) (by norm_num)

/-- Concrete fractional-order optimal one-dimensional subalgebra system at $(\alpha, \beta) =
(1/2, 2/3)$. -/
theorem isOptimalSubalgebraSystem_sharpOptimalOneDimSet_half_twoThirds :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (adjointAutGroup (weightVec4 (1 / 2) (2 / 3)))
      (LieAlgebra.oneDimSubalgebras ℝ (SymmetryAlg5 (1 / 2) (2 / 3)))
      (LieAlgebra.oneDimSubalgebra ℝ '' sharpOptimalOneDimSet (1 / 2) (2 / 3)) :=
  isOptimalSubalgebraSystem_sharpOptimalOneDimSet (by norm_num) (by norm_num)

/-- Concrete classical integer-order optimal one-dimensional vector system at $(\alpha, \beta) =
(1, 2)$. -/
theorem isOptimalOneDimSystem_sharpOptimalOneDimSet_one_two :
    LieAlgebra.IsOptimalOneDimSystem
      (adjointAutGroup (weightVec4 1 2))
      (sharpOptimalOneDimSet 1 2) :=
  isOptimalOneDimSystem_sharpOptimalOneDimSet (by norm_num) (by norm_num)

/-- Concrete classical integer-order optimal one-dimensional subalgebra system at $(\alpha, \beta) =
(1, 2)$. -/
theorem isOptimalSubalgebraSystem_sharpOptimalOneDimSet_one_two :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (adjointAutGroup (weightVec4 1 2))
      (LieAlgebra.oneDimSubalgebras ℝ (SymmetryAlg5 1 2))
      (LieAlgebra.oneDimSubalgebra ℝ '' sharpOptimalOneDimSet 1 2) :=
  isOptimalSubalgebraSystem_sharpOptimalOneDimSet (by norm_num) (by norm_num)

/-! ### Transport to Point-Transformation Vector Fields `FinSymmetryAlg α β` -/

/-- The inner adjoint automorphism group of `FinSymmetryAlg α β` ($\alpha \neq 0$) obtained by
conjugating `adjointAutGroup ![α, β, β, 0]` across the Lie algebra equivalence
`finSymmetryAlgLieEquiv`. -/
def finSymAdjointAutGroup {α β : ℝ} (hα : α ≠ 0) :
    Set (FinSymmetryAlg α β ≃ₗ⁅ℝ⁆ FinSymmetryAlg α β) :=
  { f | ∃ g ∈ adjointAutGroup (weightVec4 α β),
      f = ((finSymmetryAlgLieEquiv (β := β) hα).trans g).trans
        (finSymmetryAlgLieEquiv (β := β) hα).symm }

theorem finSymAdjointAutGroup_def {α β : ℝ} (hα : α ≠ 0) :
    finSymAdjointAutGroup (β := β) hα =
      { f | ∃ g ∈ adjointAutGroup (weightVec4 α β),
          f = ((finSymmetryAlgLieEquiv (β := β) hα).trans g).trans
            (finSymmetryAlgLieEquiv (β := β) hα).symm } := rfl

@[simp, grind =] theorem mem_finSymAdjointAutGroup_iff {α β : ℝ} (hα : α ≠ 0)
    (f : FinSymmetryAlg α β ≃ₗ⁅ℝ⁆ FinSymmetryAlg α β) :
    f ∈ finSymAdjointAutGroup (β := β) hα ↔
      ∃ g ∈ adjointAutGroup (weightVec4 α β),
        f = ((finSymmetryAlgLieEquiv (β := β) hα).trans g).trans
          (finSymmetryAlgLieEquiv (β := β) hα).symm := Iff.rfl

/-- `finSymAdjointAutGroup` is an automorphism subgroup of `FinSymmetryAlg α β`. -/
theorem isAutSubgroup_finSymAdjointAutGroup {α β : ℝ} (hα : α ≠ 0) :
    LieSubalgebra.IsAutSubgroup (finSymAdjointAutGroup (β := β) hα) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨LieEquiv.refl, (isAutSubgroup_adjointAutGroup (weightVec4 α β)).refl_mem, ?_⟩
    exact LieEquiv.ext fun V ↦ by simp
  · rintro f ⟨g, hg, rfl⟩
    refine ⟨g.symm, (isAutSubgroup_adjointAutGroup (weightVec4 α β)).symm_mem hg, ?_⟩
    exact LieEquiv.ext fun V ↦ by simp
  · rintro f₁ ⟨g₁, hg₁, rfl⟩ f₂ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁.trans g₂, (isAutSubgroup_adjointAutGroup (weightVec4 α β)).trans_mem hg₁ hg₂, ?_⟩
    exact LieEquiv.ext fun V ↦ by simp

private lemma isOptimalOneDimSystem_conjEquiv_iff
    {K L₁ L₂ : Type*} [Field K] [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (e : L₁ ≃ₗ⁅K⁆ L₂) (G : Set (L₂ ≃ₗ⁅K⁆ L₂)) (S : Set L₂) :
    LieAlgebra.IsOptimalOneDimSystem
        { f | ∃ g ∈ G, f = (e.trans g).trans e.symm } (e.symm '' S) ↔
      LieAlgebra.IsOptimalOneDimSystem G S := by
  simp only [LieAlgebra.isOptimalOneDimSystem_def]
  refine ⟨fun ⟨hne, hex, huniq⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hne, hex, huniq⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro y hy h0
    exact hne (e.symm y) ⟨y, hy, rfl⟩ (by rw [h0, map_zero])
  · intro x hx
    have hx' : e.symm x ≠ 0 := fun h0 ↦ hx (e.symm.injective (h0.trans (map_zero e.symm).symm))
    obtain ⟨_, ⟨y, hy, rfl⟩, f, ⟨g, hg, rfl⟩, c, hc, hf⟩ := hex (e.symm x) hx'
    refine ⟨y, hy, g, hg, c, hc, e.symm.injective ?_⟩
    simpa [map_smul] using hf
  · intro x hx y hy ⟨g, hg, c, hc, hgx⟩
    have heq : e.symm x = e.symm y := by
      refine huniq (e.symm x) ⟨x, hx, rfl⟩ (e.symm y) ⟨y, hy, rfl⟩
        ⟨(e.trans g).trans e.symm, ⟨g, hg, rfl⟩, c, hc, ?_⟩
      simp [hgx, map_smul]
    exact e.symm.injective heq
  · rintro _ ⟨y, hy, rfl⟩ h0
    exact hne y hy (e.symm.injective (h0.trans (map_zero e.symm).symm))
  · intro x hx
    have hx' : e x ≠ 0 := fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))
    obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := hex (e x) hx'
    exact ⟨e.symm y, ⟨y, hy, rfl⟩, (e.trans g).trans e.symm, ⟨g, hg, rfl⟩, c, hc, by
      simp [hgx, map_smul]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨f, ⟨g, hg, rfl⟩, c, hc, hf⟩
    have hgx : g x = c • y := by
      apply e.symm.injective
      simpa [map_smul] using hf
    rw [huniq x hx y hy ⟨g, hg, c, hc, hgx⟩]

/-- **Sharp optimal one-dimensional vector system for `FinSymmetryAlg α β`**: for
$\alpha, \beta > 0$, transporting `sharpOptimalOneDimSet α β` across
`(finSymmetryAlgLieEquiv hα.ne').symm` yields an Ovsiannikov optimal one-dimensional vector system
of point-transformation vector fields under `finSymAdjointAutGroup`. -/
theorem isOptimalOneDimSystem_finSymmetryAlg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LieAlgebra.IsOptimalOneDimSystem
      (finSymAdjointAutGroup (β := β) hα.ne')
      ((finSymmetryAlgLieEquiv (β := β) hα.ne').symm '' sharpOptimalOneDimSet α β) :=
  (isOptimalOneDimSystem_conjEquiv_iff (finSymmetryAlgLieEquiv (β := β) hα.ne')
    (adjointAutGroup (weightVec4 α β)) (sharpOptimalOneDimSet α β)).mpr
    (isOptimalOneDimSystem_sharpOptimalOneDimSet hα hβ)

/-- **Sharp optimal one-dimensional subalgebra system for `FinSymmetryAlg α β`**: for
$\alpha, \beta > 0$, the cyclic subalgebras generated by the transported five-family set form an
Ovsiannikov optimal system of one-dimensional subalgebras of `FinSymmetryAlg α β`. -/
theorem isOptimalSubalgebraSystem_finSymmetryAlg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (finSymAdjointAutGroup (β := β) hα.ne')
      (LieAlgebra.oneDimSubalgebras ℝ (FinSymmetryAlg α β))
      (LieAlgebra.oneDimSubalgebra ℝ ''
        ((finSymmetryAlgLieEquiv (β := β) hα.ne').symm '' sharpOptimalOneDimSet α β)) :=
  (isOptimalOneDimSystem_finSymmetryAlg hα hβ).isOptimalSubalgebraSystem
    (isAutSubgroup_finSymAdjointAutGroup hα.ne').refl_mem

/-- **Refutation of Theorem 2's eight-family candidate list on `FinSymmetryAlg α β`**: for every
$\alpha \neq 0$ and $\beta \in \mathbb{R}$, the transported eight-family set fails Ovsiannikov
pairwise inequivalence under `finSymAdjointAutGroup`. -/
theorem not_isOptimalOneDimSystem_finSymmetryAlg_paperEightFamilySet
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ¬ LieAlgebra.IsOptimalOneDimSystem
        (finSymAdjointAutGroup (β := β) hα)
        ((finSymmetryAlgLieEquiv (β := β) hα).symm '' paperEightFamilySet α β) := by
  rw [finSymAdjointAutGroup_def,
    isOptimalOneDimSystem_conjEquiv_iff (finSymmetryAlgLieEquiv (β := β) hα)
      (adjointAutGroup (weightVec4 α β)) (paperEightFamilySet α β)]
  exact not_isOptimalOneDimSystem_paperEightFamilySet hα β

end Papers.arxiv_2204_08028
