module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v1), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08630.Defs
public import Papers.arxiv_2212_08630.Diagrams
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Brauer's Invariant Argument for Tensor-Power Representations

This module formalizes Appendix A (`Brauer's Invariant Argument, adapted for
Hom_G((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})`) of Edward Pearce-Crump, *"Brauer's Group Equivariant Neural
Networks"* (`arXiv:2212.08630v1`), together with its specializations to the orthogonal group
$O(n)$, the special orthogonal group $SO(n)$, and the symplectic group $Sp(2m)$. All declarations
are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_08630.cogredientRep`, `Papers.arxiv_2212_08630.contragredientRep`,
  `Papers.arxiv_2212_08630.tensorDualBasis`,
  `Papers.arxiv_2212_08630.contragredientTensorPowerEquivDual`:
  cogredient and contragredient representations associated with a matrix group homomorphism
  `a : G →* GL ι ℝ`, dual-basis pairing invariance and coordinate transformations, and Kronecker
  matrix representations on tensor powers.
* `Papers.arxiv_2212_08630.isEquivariantMap_tensorPower_iff_matrix_comm`,
  `Papers.arxiv_2212_08630.matrixToMixedMultilinear`,
  `Papers.arxiv_2212_08630.mixedMultilinearEquivTensorFunctional`:
  matrix intertwining characterization $C(\phi) K(g) = L(g) C(\phi)$ and linear isomorphisms from
  tensor-hom matrices to mixed multilinear forms and linear functionals on
  $(V^*)^{\otimes l} \otimes V^{\otimes k}$.
* `Papers.arxiv_2212_08630.isEquivariantMap_iff_mixedMultilinear_invariant`,
  `Papers.arxiv_2212_08630.intertwiningMapEquivMixedMultilinearInvariants`,
  `Papers.arxiv_2212_08630.intertwiningMapEquivMixedTensorInvariants`:
  Brauer's invariant argument establishing the linear isomorphism between
  $\mathrm{Hom}_G(V^{\otimes k}, V^{\otimes l})$ and mixed $G$-invariants.
* `Papers.arxiv_2212_08630.orthogonalIntertwiningEquivMultilinearInvariants`,
  `Papers.arxiv_2212_08630.specialOrthogonalIntertwiningEquivMultilinearInvariants`,
  `Papers.arxiv_2212_08630.symplecticIntertwiningEquivMixedMultilinearInvariants`:
  classical-group specializations for $O(n)$, $SO(n)$, and $Sp(2m)$.

## Source correspondence

* Appendix A.1 of `arXiv:2212.08630v1`:
  `dualBasis_piBasisFun_apply_single`, `dualBasis_piBasisFun_apply`, `cogredientRep`,
  `contragredientRep`, `contragredientRep_cogredientRep_pairing`,
  `dualBasis_equivFun_eq_vecMul_of_contragredientRep`, `toTensorMatrix_cogredientRep_tensorPower`,
  `tensorDualBasis_repr_eq_sum_kroneckerPower_of_contragredientRep`.
* Appendix A.2 of `arXiv:2212.08630v1`:
  `isEquivariantMap_tensorPower_iff_matrix_comm`, `isEquivariantMap_tensorPower_iff_matrix_entry`,
  `cogredient_prod_eq_sum_kroneckerPower`, `contragredient_prod_eq_sum_kroneckerPower`,
  `matrixToMixedMultilinear`, `mixedMultilinearEquivTensorFunctional`,
  `isEquivariantMap_iff_mixedMultilinear_invariant`,
  `intertwiningMapEquivMixedMultilinearInvariants`, `intertwiningMapEquivMixedTensorInvariants`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Appendix A.1: Coordinate Dual Basis, Contragredient Action, and Kronecker Powers -/

/-- Dual-basis Kronecker relation `b_i^*(b_j) = δ_{i,j}` on `Pi.basisFun ℝ ι`. -/
theorem dualBasis_piBasisFun_apply_single (ι : Type*) [Finite ι] [DecidableEq ι] (i j : ι) :
    (Pi.basisFun ℝ ι).dualBasis i (Pi.single j 1) = if j = i then 1 else 0 := by
  cases nonempty_fintype ι
  simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ ι).dualBasis_apply_self i j

/-- Evaluating `(Pi.basisFun ℝ ι).dualBasis j` on `v : ι → ℝ` extracts `v j`. -/
theorem dualBasis_piBasisFun_apply (ι : Type*) [Finite ι] [DecidableEq ι] (j : ι) (v : ι → ℝ) :
    (Pi.basisFun ℝ ι).dualBasis j v = v j := by
  cases nonempty_fintype ι; rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]

/-- The `j`-th coordinate of `u : Module.Dual ℝ (ι → ℝ)` in `(Pi.basisFun ℝ ι).dualBasis` is
`u (Pi.single j 1)`. -/
theorem dualBasis_piBasisFun_repr_apply (ι : Type*) [Finite ι] [DecidableEq ι]
    (u : Module.Dual ℝ (ι → ℝ)) (j : ι) :
    (Pi.basisFun ℝ ι).dualBasis.repr u j = u (Pi.single j 1) := by
  cases nonempty_fintype ι; rw [Module.Basis.dualBasis_repr, Pi.basisFun_apply]

/-- Coordinate function of `u : Module.Dual ℝ (ι → ℝ)` under `(Pi.basisFun ℝ ι).dualBasis`. -/
@[simp]
theorem dualBasis_piBasisFun_equivFun_apply (ι : Type*) [Finite ι] [DecidableEq ι]
    (u : Module.Dual ℝ (ι → ℝ)) (j : ι) :
    (Pi.basisFun ℝ ι).dualBasis.equivFun u j = u (Pi.single j 1) := by
  cases nonempty_fintype ι; rw [Module.Basis.dualBasis_equivFun, Pi.basisFun_apply]

/-- Dual-basis expansion `u = ∑ j, u(e_j) • b_j^*` for any `u : Module.Dual ℝ (ι → ℝ)`. -/
theorem sum_dualBasis_piBasisFun (ι : Type*) [Fintype ι] [DecidableEq ι]
    (u : Module.Dual ℝ (ι → ℝ)) :
    (∑ j : ι, u (Pi.single j 1) • (Pi.basisFun ℝ ι).dualBasis j) = u := by
  simpa [Module.Basis.coe_dualBasis, Pi.basisFun_apply] using
    (Pi.basisFun ℝ ι).sum_dual_apply_smul_coord u

/-- Cogredient representation `ρ_1` of `G` on `ι → ℝ` associated with `a : G →* GL ι ℝ`, acting
via `g ↦ (a g : Matrix ι ι ℝ).mulVecLin`. -/
def cogredientRep {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) : Representation ℝ G (ι → ℝ) :=
  (Units.coeHom ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))).comp
    (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp a)

theorem cogredientRep_def {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) :
    cogredientRep a =
      (Units.coeHom ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))).comp
        (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp a) := by rfl

theorem cogredientRep_apply {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) :
    cogredientRep a g = (a g : Matrix ι ι ℝ).mulVecLin :=
  Matrix.GeneralLinearGroup.coe_toLin (a g)

@[simp]
theorem cogredientRep_apply_apply {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) (v : ι → ℝ) :
    cogredientRep a g v = (a g : Matrix ι ι ℝ) *ᵥ v := by
  rw [cogredientRep_apply, Matrix.mulVecLin_apply]

/-- Coordinate formula `y_i = ∑_j a(g)_{i,j} x_j` for `cogredientRep`. -/
theorem cogredientRep_coord {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) (x : ι → ℝ) (i : ι) :
    cogredientRep a g x i = ∑ j : ι, (a g : Matrix ι ι ℝ) i j * x j := by
  rw [cogredientRep_apply_apply, Matrix.mulVec, dotProduct]

/-- Contragredient representation `(ρ_1⁻¹)ᵀ` of `G` on `Module.Dual ℝ (ι → ℝ)`, defined as
`(cogredientRep a).dual` mapping `u` to `v ↦ u ((a g⁻¹) *ᵥ v)`. -/
def contragredientRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) : Representation ℝ G (Module.Dual ℝ (ι → ℝ)) :=
  (cogredientRep a).dual

theorem contragredientRep_def {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) :
    contragredientRep a = (cogredientRep a).dual := by rfl

theorem contragredientRep_apply {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) :
    contragredientRep a g u = u ∘ₗ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ).mulVecLin := by
  rw [contragredientRep_def, Representation.dual_apply, Module.Dual.transpose_apply,
    cogredientRep_apply]

@[simp]
theorem contragredientRep_apply_apply {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) (v : ι → ℝ) :
    contragredientRep a g u v = u (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) *ᵥ v) := by
  rw [contragredientRep_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]

/-- Pairing invariance `(contragredientRep a g u) (cogredientRep a g v) = u v`. -/
theorem contragredientRep_cogredientRep_pairing {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) (v : ι → ℝ) :
    contragredientRep a g u (cogredientRep a g v) = u v := by
  rw [contragredientRep_def, Representation.dual_apply, Module.Dual.transpose_apply,
    LinearMap.comp_apply, Representation.inv_self_apply]

private theorem inv_coe_mul_coe {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) :
    ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) * (a g : Matrix ι ι ℝ) = 1 := by
  change ((a g⁻¹ * a g : GL ι ℝ) : Matrix ι ι ℝ) = 1
  rw [← map_mul, inv_mul_cancel, map_one, Units.val_one]

private theorem coe_mul_inv_coe {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) :
    (a g : Matrix ι ι ℝ) * ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = 1 := by
  change ((a g * a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = 1
  rw [← map_mul, mul_inv_cancel, map_one, Units.val_one]

/-- In `(Pi.basisFun ℝ ι).dualBasis`, `contragredientRep` transforms dual coordinate vectors by
`p ↦ (a g⁻¹)ᵀ *ᵥ p`. -/
theorem contragredientRep_dualBasis_equivFun {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) :
    (Pi.basisFun ℝ ι).dualBasis.equivFun (contragredientRep a g u) =
      ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ (Pi.basisFun ℝ ι).dualBasis.equivFun u := by
  ext j
  rw [dualBasis_piBasisFun_equivFun_apply, contragredientRep_apply_apply]
  have hcol : (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) *ᵥ Pi.single j 1) =
      ∑ k : ι, ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) k j • Pi.single k (1 : ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [hcol, map_sum]
  simp [Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Row-vector form `p = q ᵥ* a(g)` of the contragredient coordinate transformation. -/
theorem dualBasis_equivFun_eq_vecMul_of_contragredientRep {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) :
    (Pi.basisFun ℝ ι).dualBasis.equivFun (contragredientRep a g u) ᵥ* (a g : Matrix ι ι ℝ) =
      (Pi.basisFun ℝ ι).dualBasis.equivFun u := by
  rw [contragredientRep_dualBasis_equivFun, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, inv_coe_mul_coe, Matrix.transpose_one, Matrix.one_mulVec]

/-- Entrywise contragredient coordinate relation `p_i = ∑_j q_j a(g)_{j,i}`. -/
theorem dualBasis_equivFun_apply_eq_sum_of_contragredientRep {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (g : G) (u : Module.Dual ℝ (ι → ℝ)) (i : ι) :
    (Pi.basisFun ℝ ι).dualBasis.equivFun u i =
      ∑ j : ι,
        (Pi.basisFun ℝ ι).dualBasis.equivFun (contragredientRep a g u) j *
          (a g : Matrix ι ι ℝ) j i := by
  rw [← dualBasis_equivFun_eq_vecMul_of_contragredientRep a g u, Matrix.vecMul, dotProduct]

/-- Action of `(cogredientRep a).tensorPower k` as `PiTensorProduct.map`. -/
theorem cogredientRep_tensorPower_apply {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k : ℕ) (g : G) :
    (cogredientRep a).tensorPower k g =
      PiTensorProduct.map (fun _ : Fin k ↦ (a g : Matrix ι ι ℝ).mulVecLin) := by
  rw [Representation.tensorPower_apply]
  simp_rw [cogredientRep_apply]

theorem cogredientRep_tensorPower_tprod {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k : ℕ) (g : G) (v : Fin k → ι → ℝ) :
    (cogredientRep a).tensorPower k g (PiTensorProduct.tprod ℝ v) =
      PiTensorProduct.tprod ℝ (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ v r) := by
  simp [PiTensorProduct.map_tprod]

/-- Matrix of `(cogredientRep a).tensorPower k g` in `tensorStdBasis ι k` as a Kronecker power. -/
theorem toTensorMatrix_cogredientRep_tensorPower {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) (g : G) :
    toTensorMatrix ι k k ((cogredientRep a).tensorPower k g) =
      (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) := by
  rw [toTensorMatrix_def, tensorStdBasis_def, cogredientRep_tensorPower_apply,
    Matrix.toMatrix_piTensorProductMap_mulVecLin]

/-- Entry `(I, J)` of `toTensorMatrix ι k k ((cogredientRep a).tensorPower k g)`. -/
theorem toTensorMatrix_cogredientRep_tensorPower_apply {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) (g : G) (I J : Fin k → ι) :
    toTensorMatrix ι k k ((cogredientRep a).tensorPower k g) I J =
      ∏ r : Fin k, (a g : Matrix ι ι ℝ) (I r) (J r) := by
  rw [toTensorMatrix_cogredientRep_tensorPower, Matrix.kroneckerPower_apply]

/-- Pure-tensor coordinate `∏ r, v r (J r)` in `tensorStdBasis ι k`. -/
@[simp]
theorem tensorStdBasis_repr_tprod (ι : Type*) [Fintype ι] (k : ℕ)
    (v : Fin k → ι → ℝ) (J : Fin k → ι) :
    (tensorStdBasis ι k).repr (PiTensorProduct.tprod ℝ v) J = ∏ r : Fin k, v r (J r) := by
  rw [tensorStdBasis_def, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun r _ ↦ Pi.basisFun_repr (R := ℝ) (η := ι) (v r) (J r)

private theorem prod_mulVec_eq_sum_kroneckerPower {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Matrix ι ι ℝ) (x : Fin k → ι → ℝ) (I : Fin k → ι) :
    (∏ r : Fin k, (A *ᵥ x r) (I r)) =
      ∑ J : Fin k → ι, A.kroneckerPower (Fin k) I J * ∏ r : Fin k, x r (J r) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.prod_sum, Matrix.kroneckerPower_apply,
    ← Finset.prod_mul_distrib]

/-- Cogredient pure-tensor coordinate identity
`∏ r, ((a g) *ᵥ x r) (I r) = ∑ J, K(g)_{I,J} * ∏ r, x r (J r)`. -/
theorem cogredient_prod_eq_sum_kroneckerPower {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) (g : G) (x : Fin k → ι → ℝ) (I : Fin k → ι) :
    (∏ r : Fin k, ((a g : Matrix ι ι ℝ) *ᵥ x r) (I r)) =
      ∑ J : Fin k → ι,
        (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) I J * ∏ r : Fin k, x r (J r) :=
  prod_mulVec_eq_sum_kroneckerPower (a g : Matrix ι ι ℝ) x I

/-- Product dual basis `{b_J^*}` of `⨂[ℝ]^k (Module.Dual ℝ (ι → ℝ))`. -/
noncomputable def tensorDualBasis (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Module.Basis (Fin k → ι) ℝ (⨂[ℝ]^k (Module.Dual ℝ (ι → ℝ))) :=
  Basis.piTensorProduct (fun _ : Fin k ↦ (Pi.basisFun ℝ ι).dualBasis)

theorem tensorDualBasis_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    tensorDualBasis ι k =
      Basis.piTensorProduct (fun _ : Fin k ↦ (Pi.basisFun ℝ ι).dualBasis) := by rfl

@[simp]
theorem tensorDualBasis_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (I : Fin k → ι) :
    tensorDualBasis ι k I =
      PiTensorProduct.tprod ℝ (fun r ↦ (Pi.basisFun ℝ ι).dualBasis (I r)) := by
  rw [tensorDualBasis_def, Basis.piTensorProduct_apply]

/-- Pure dual-tensor coordinate `∏ r, u r (Pi.single (I r) 1)` in `tensorDualBasis ι k`. -/
@[simp]
theorem tensorDualBasis_repr_tprod (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ)
    (u : Fin k → Module.Dual ℝ (ι → ℝ)) (I : Fin k → ι) :
    (tensorDualBasis ι k).repr (PiTensorProduct.tprod ℝ u) I =
      ∏ r : Fin k, u r (Pi.single (I r) 1) := by
  rw [tensorDualBasis_def, Basis.piTensorProduct_repr_tprod_apply]
  exact Finset.prod_congr rfl fun r _ ↦ dualBasis_piBasisFun_repr_apply ι (u r) (I r)

theorem contragredientRep_tensorPower_tprod {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k : ℕ) (g : G) (u : Fin k → Module.Dual ℝ (ι → ℝ)) :
    (contragredientRep a).tensorPower k g (PiTensorProduct.tprod ℝ u) =
      PiTensorProduct.tprod ℝ (fun r ↦ contragredientRep a g (u r)) := by
  simp [Representation.tensorPower_apply, PiTensorProduct.map_tprod]

/-- Matrix of `(contragredientRep a).tensorPower k g` in `tensorDualBasis ι k`. -/
theorem toMatrix_contragredientRep_tensorPower {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) (g : G) :
    LinearMap.toMatrix (tensorDualBasis ι k) (tensorDualBasis ι k)
        ((contragredientRep a).tensorPower k g) =
      ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ.kroneckerPower (Fin k) := by
  ext I J
  rw [LinearMap.toMatrix_apply, tensorDualBasis_apply, contragredientRep_tensorPower_tprod,
    tensorDualBasis_repr_tprod, Matrix.kroneckerPower_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [contragredientRep_apply_apply, dualBasis_piBasisFun_apply, Matrix.transpose_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Contragredient tensor coordinate transformation `p_I = ∑_J q_J A(g)_{J,I}` in
`tensorDualBasis ι k`. -/
theorem tensorDualBasis_repr_eq_sum_kroneckerPower_of_contragredientRep {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) (g : G)
    (u : ⨂[ℝ]^k (Module.Dual ℝ (ι → ℝ))) (I : Fin k → ι) :
    (tensorDualBasis ι k).repr u I =
      ∑ J : Fin k → ι,
        (tensorDualBasis ι k).repr ((contragredientRep a).tensorPower k g u) J *
          (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) J I := by
  have hmul :
      ((a g : Matrix ι ι ℝ).kroneckerPower (Fin k))ᵀ *
        (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ.kroneckerPower (Fin k)) = 1 := by
    rw [Matrix.transpose_kroneckerPower, ← Matrix.kroneckerPower_mul, ← Matrix.transpose_mul,
      inv_coe_mul_coe, Matrix.transpose_one, Matrix.kroneckerPower_one]
  have hq :
      (fun J ↦ (tensorDualBasis ι k).repr ((contragredientRep a).tensorPower k g u) J) =
        (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ.kroneckerPower (Fin k)) *ᵥ
          (fun J ↦ (tensorDualBasis ι k).repr u J) := by
    rw [← toMatrix_contragredientRep_tensorPower a k g]
    ext J
    simpa [Finsupp.equivFunOnFinite_apply] using
      (congr_fun (LinearMap.toMatrix_mulVec_repr (tensorDualBasis ι k) (tensorDualBasis ι k)
        ((contragredientRep a).tensorPower k g) u) J).symm
  calc
    (tensorDualBasis ι k).repr u I
      = ((1 : Matrix (Fin k → ι) (Fin k → ι) ℝ) *ᵥ
          (fun J ↦ (tensorDualBasis ι k).repr u J)) I := by rw [Matrix.one_mulVec]
    _ = (((a g : Matrix ι ι ℝ).kroneckerPower (Fin k))ᵀ *ᵥ
          ((((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ.kroneckerPower (Fin k)) *ᵥ
            (fun J ↦ (tensorDualBasis ι k).repr u J))) I := by rw [Matrix.mulVec_mulVec, hmul]
    _ = (((a g : Matrix ι ι ℝ).kroneckerPower (Fin k))ᵀ *ᵥ
          (fun J ↦ (tensorDualBasis ι k).repr
            ((contragredientRep a).tensorPower k g u) J)) I := by rw [← hq]
    _ = ∑ J : Fin k → ι,
          (tensorDualBasis ι k).repr ((contragredientRep a).tensorPower k g u) J *
            (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) J I := by
          simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Contragredient pure-tensor coordinate identity: for `p : Fin l → ι → ℝ` and
`q t := (a g⁻¹)ᵀ *ᵥ p t`, `∏ t, p t (I t) = ∑ J, (∏ t, q t (J t)) * L(g)_{J,I}`. -/
theorem contragredient_prod_eq_sum_kroneckerPower {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (l : ℕ) (g : G) (p : Fin l → ι → ℝ) (I : Fin l → ι) :
    (∏ t : Fin l, p t (I t)) =
      ∑ J : Fin l → ι,
        (∏ t : Fin l, (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t) (J t)) *
          (a g : Matrix ι ι ℝ).kroneckerPower (Fin l) J I := by
  have hp : ∀ t : Fin l,
      (a g : Matrix ι ι ℝ)ᵀ *ᵥ (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t) = p t := fun t ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inv_coe_mul_coe, Matrix.transpose_one,
      Matrix.one_mulVec]
  conv_lhs => enter [2, t]; rw [← hp t]
  rw [prod_mulVec_eq_sum_kroneckerPower]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Matrix.transpose_kroneckerPower, Matrix.transpose_apply, mul_comm]

/-- Canonical `$G$-equivariant` isomorphism `((contragredientRep a).tensorPower k) ≃
(((cogredientRep a).tensorPower k).dual)` identifying `(V^*)^{⊗ k}` with `(V^{⊗ k})^*`. -/
noncomputable def contragredientTensorPowerEquivDual {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k : ℕ) :
    ((contragredientRep a).tensorPower k).Equiv (((cogredientRep a).tensorPower k).dual) :=
  Representation.Equiv.mk
    ((tensorDualBasis ι k).equiv (tensorStdBasis ι k).dualBasis (Equiv.refl (Fin k → ι)))
    fun g ↦ by
      refine (tensorDualBasis ι k).ext fun I ↦ (tensorStdBasis ι k).ext fun J ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.dual_apply,
        Module.Dual.transpose_apply]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.dualBasis_apply]
      have hw := ((tensorDualBasis ι k).sum_repr
        (((contragredientRep a).tensorPower k g) (tensorDualBasis ι k I))).symm
      rw [hw, map_sum, LinearMap.sum_apply]
      simp only [map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, LinearMap.smul_apply,
        Module.Basis.dualBasis_apply_self, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hmat₁ := congr_fun₂ (toMatrix_contragredientRep_tensorPower a k g) J I
      rw [LinearMap.toMatrix_apply, Matrix.kroneckerPower_apply] at hmat₁
      have hmat₂ := toTensorMatrix_cogredientRep_tensorPower_apply a k g⁻¹ I J
      rw [toTensorMatrix_apply] at hmat₂
      rw [hmat₁, hmat₂]
      exact Finset.prod_congr rfl fun r _ ↦ Matrix.transpose_apply _ (J r) (I r)

/-! ### Appendix A.2: Brauer's Invariant Argument -/

/-- Operator-composition form `φ ∘ₗ ρ_k(g) = ρ_l(g) ∘ₗ φ` of `$G$-equivariance` on tensor
powers. -/
theorem isEquivariantMap_tensorPower_iff_comp {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) :
    IsEquivariantMap ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) φ ↔
      ∀ g : G,
        φ ∘ₗ (cogredientRep a).tensorPower k g = (cogredientRep a).tensorPower l g ∘ₗ φ := by
  rw [isEquivariantMap_iff]
  exact forall_congr' fun g ↦ (LinearMap.ext_iff (f := φ ∘ₗ _) (g := _ ∘ₗ φ)).symm

/-- Matrix intertwining characterization of `$G$-equivariant` linear maps between tensor powers:
`φ ∈ Hom_G(V^{⊗ k}, V^{⊗ l})` if and only if `C(φ) * K(g) = L(g) * C(φ)` for all `g : G`. -/
theorem isEquivariantMap_tensorPower_iff_matrix_comm {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) :
    IsEquivariantMap ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) φ ↔
      ∀ g : G,
        toTensorMatrix ι k l φ * (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) =
          (a g : Matrix ι ι ℝ).kroneckerPower (Fin l) * toTensorMatrix ι k l φ := by
  rw [isEquivariantMap_tensorPower_iff_comp]
  refine forall_congr' fun g ↦ ?_
  rw [← (toTensorMatrix ι k l).injective.eq_iff, toTensorMatrix_def,
    LinearMap.toMatrix_comp (tensorStdBasis ι k) (tensorStdBasis ι k) (tensorStdBasis ι l),
    LinearMap.toMatrix_comp (tensorStdBasis ι k) (tensorStdBasis ι l) (tensorStdBasis ι l),
    ← toTensorMatrix_def ι k l, ← toTensorMatrix_def ι k k, ← toTensorMatrix_def ι l l,
    toTensorMatrix_cogredientRep_tensorPower, toTensorMatrix_cogredientRep_tensorPower]

/-- Entrywise matrix intertwining characterization:
`∑ J, C_{I,J} K(g)_{J,M} = ∑ J, L(g)_{I,J} C_{J,M}` for all `g`, `I`, and `M`. -/
theorem isEquivariantMap_tensorPower_iff_matrix_entry {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) :
    IsEquivariantMap ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) φ ↔
      ∀ (g : G) (I : Fin l → ι) (M : Fin k → ι),
        ∑ J : Fin k → ι,
          toTensorMatrix ι k l φ I J * (a g : Matrix ι ι ℝ).kroneckerPower (Fin k) J M =
        ∑ J : Fin l → ι,
          (a g : Matrix ι ι ℝ).kroneckerPower (Fin l) I J * toTensorMatrix ι k l φ J M := by
  rw [isEquivariantMap_tensorPower_iff_matrix_comm]
  exact forall_congr' fun _ ↦ by simp only [← Matrix.ext_iff, Matrix.mul_apply]

private def coordProdMultilinear (ι : Type*) {k l : ℕ} (I : Fin l → ι)
    (J : Fin k → ι) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin l ⊕ Fin k) ℝ).compLinearMap
    (fun s ↦ LinearMap.proj (Sum.elim I J s))

private theorem coordProdMultilinear_apply (ι : Type*) {k l : ℕ} (I : Fin l → ι)
    (J : Fin k → ι) (z : Fin l ⊕ Fin k → ι → ℝ) :
    coordProdMultilinear ι I J z =
      (∏ t : Fin l, z (Sum.inl t) (I t)) * (∏ r : Fin k, z (Sum.inr r) (J r)) := by
  simp only [coordProdMultilinear, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply]
  rw [Fintype.prod_sum_type]; rfl

private theorem coordProdMultilinear_single (ι : Type*) [DecidableEq ι] {k l : ℕ}
    (I I₀ : Fin l → ι) (J J₀ : Fin k → ι) :
    coordProdMultilinear ι I J
        (Sum.elim (fun t ↦ Pi.single (I₀ t) 1) (fun r ↦ Pi.single (J₀ r) 1)) =
      if I = I₀ ∧ J = J₀ then 1 else 0 := by
  have hsum :
      (Sum.elim (fun t ↦ Pi.single (I₀ t) (1 : ℝ)) (fun r ↦ Pi.single (J₀ r) (1 : ℝ))) =
        fun s : Fin l ⊕ Fin k ↦
          Pi.single (M := fun _ : ι ↦ ℝ) (Sum.elim I₀ J₀ s) (1 : ℝ) := by
    ext (t | r) i <;> rfl
  rw [hsum]
  simp only [coordProdMultilinear, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, Pi.single_apply, Fintype.prod_boole,
    ← funext_iff]
  have hinj : Sum.elim I J = Sum.elim I₀ J₀ ↔ I = I₀ ∧ J = J₀ :=
    ⟨fun h ↦ ⟨funext fun t ↦ congr_fun h (Sum.inl t), funext fun r ↦ congr_fun h (Sum.inr r)⟩,
      fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  simp only [hinj]

/-- Linear isomorphism between matrices `Matrix (Fin l → ι) (Fin k → ι) ℝ` and `(l + k)`-ary
multilinear forms `MultilinearMap ℝ (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ`, mapping `C` to
`z ↦ ∑ I, ∑ J, C I J * (∏ t, z (Sum.inl t) (I t)) * (∏ r, z (Sum.inr r) (J r))`. -/
noncomputable def matrixToMixedMultilinear (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ) :
    Matrix (Fin l → ι) (Fin k → ι) ℝ ≃ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ where
  toFun C := ∑ I : Fin l → ι, ∑ J : Fin k → ι, C I J • coordProdMultilinear ι I J
  invFun M := Matrix.of fun I J ↦
    M (Sum.elim (fun t ↦ Pi.single (I t) 1) (fun r ↦ Pi.single (J r) 1))
  left_inv C := by
    ext I₀ J₀
    simp only [Matrix.of_apply, sum_apply, smul_apply, coordProdMultilinear_single, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_and]
    simp
  right_inv M := by
    refine Module.Basis.ext_multilinear (fun _ : Fin l ⊕ Fin k ↦ Pi.basisFun ℝ ι) fun v ↦ ?_
    have hv : (fun s : Fin l ⊕ Fin k ↦ Pi.basisFun ℝ ι (v s)) =
        Sum.elim (fun t ↦ Pi.single (v (Sum.inl t)) 1)
          (fun r ↦ Pi.single (v (Sum.inr r)) 1) := by
      ext (t | r) i <;> simp [Pi.basisFun_apply]
    rw [hv]
    simp only [Matrix.of_apply, sum_apply, smul_apply, coordProdMultilinear_single, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_and]
    simp
  map_add' C₁ C₂ := by ext z; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c C := by ext z; simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem matrixToMixedMultilinear_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ)
    (C : Matrix (Fin l → ι) (Fin k → ι) ℝ) (z : Fin l ⊕ Fin k → ι → ℝ) :
    matrixToMixedMultilinear ι k l C z =
      ∑ I : Fin l → ι, ∑ J : Fin k → ι,
        C I J * (∏ t : Fin l, z (Sum.inl t) (I t)) * (∏ r : Fin k, z (Sum.inr r) (J r)) := by
  change (∑ I : Fin l → ι, ∑ J : Fin k → ι, C I J • coordProdMultilinear ι I J) z = _
  simp only [sum_apply, smul_apply, coordProdMultilinear_apply, smul_eq_mul, ← mul_assoc]

@[simp]
theorem matrixToMixedMultilinear_symm_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ)
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ)
    (I : Fin l → ι) (J : Fin k → ι) :
    (matrixToMixedMultilinear ι k l).symm M I J =
      M (Sum.elim (fun t ↦ Pi.single (I t) 1) (fun r ↦ Pi.single (J r) 1)) := by rfl

/-- Right-multiplication by `A.kroneckerPower (Fin k)` corresponds to applying `A *ᵥ ·` on the
`Fin k` cogredient arguments of `matrixToMixedMultilinear`. -/
theorem matrixToMixedMultilinear_mul_kroneckerPower (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l : ℕ) (C : Matrix (Fin l → ι) (Fin k → ι) ℝ) (A : Matrix ι ι ℝ)
    (q : Fin l → ι → ℝ) (x : Fin k → ι → ℝ) :
    matrixToMixedMultilinear ι k l (C * A.kroneckerPower (Fin k)) (Sum.elim q x) =
      matrixToMixedMultilinear ι k l C (Sum.elim q (fun r ↦ A *ᵥ x r)) := by
  rw [matrixToMixedMultilinear_apply, matrixToMixedMultilinear_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp_rw [prod_mulVec_eq_sum_kroneckerPower A x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun J _ ↦ by ring

/-- Left-multiplication by `A.kroneckerPower (Fin l)` corresponds to applying `Aᵀ *ᵥ ·` on the
`Fin l` contragredient arguments of `matrixToMixedMultilinear`. -/
theorem matrixToMixedMultilinear_kroneckerPower_mul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l : ℕ) (C : Matrix (Fin l → ι) (Fin k → ι) ℝ) (A : Matrix ι ι ℝ)
    (q : Fin l → ι → ℝ) (x : Fin k → ι → ℝ) :
    matrixToMixedMultilinear ι k l (A.kroneckerPower (Fin l) * C) (Sum.elim q x) =
      matrixToMixedMultilinear ι k l C (Sum.elim (fun t ↦ Aᵀ *ᵥ q t) x) := by
  rw [matrixToMixedMultilinear_apply, matrixToMixedMultilinear_apply]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hstep : ∀ J : Fin l → ι,
      C J M * (∏ t : Fin l, (Aᵀ *ᵥ q t) (J t)) * (∏ r : Fin k, x r (M r)) =
        ∑ I : Fin l → ι,
          A.kroneckerPower (Fin l) I J * C J M * (∏ t : Fin l, q t (I t)) *
            (∏ r : Fin k, x r (M r)) := fun J ↦ by
    rw [prod_mulVec_eq_sum_kroneckerPower Aᵀ q J, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Matrix.transpose_kroneckerPower, Matrix.transpose_apply]
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]

private noncomputable def mixedTensorCoordEquiv (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l : ℕ) :
    ((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ))) ≃ₗ[ℝ]
      (⨂[ℝ] _ : Fin l ⊕ Fin k, ι → ℝ) :=
  (TensorProduct.congr
    (PiTensorProduct.congr (fun _ : Fin l ↦ (Pi.basisFun ℝ ι).dualBasis.equivFun))
    (LinearEquiv.refl ℝ (⨂[ℝ]^k (ι → ℝ)))).trans
    (PiTensorProduct.tmulEquiv ℝ (ι → ℝ))

/-- Linear isomorphism between mixed multilinear forms on `Fin l ⊕ Fin k → ι → ℝ` and linear
functionals on `((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ)))`, evaluating on pure
tensors `(u_1 ⊗ ⋯ ⊗ u_l) ⊗ (v_1 ⊗ ⋯ ⊗ v_k)` via dual-basis coordinates `p_t i = u_t (e_i)`. -/
noncomputable def mixedMultilinearEquivTensorFunctional (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ ≃ₗ[ℝ]
      (((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ))) →ₗ[ℝ] ℝ) :=
  PiTensorProduct.lift.trans
    (LinearEquiv.arrowCongr (mixedTensorCoordEquiv ι k l).symm (LinearEquiv.refl ℝ ℝ))

@[simp]
theorem mixedMultilinearEquivTensorFunctional_tprod_tmul (ι : Type*) [Fintype ι] [DecidableEq ι]
    (k l : ℕ) (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ)
    (u : Fin l → Module.Dual ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) :
    mixedMultilinearEquivTensorFunctional ι k l M
        ((PiTensorProduct.tprod ℝ u) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ v)) =
      M (Sum.elim (fun t i ↦ u t (Pi.single i 1)) v) := by
  change PiTensorProduct.lift M
    (mixedTensorCoordEquiv ι k l
      ((PiTensorProduct.tprod ℝ u) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ v))) = _
  simp only [mixedTensorCoordEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    PiTensorProduct.congr_tprod, LinearEquiv.refl_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.lift.tprod]
  congr 1; ext (t | r) i <;> simp

/-- Evaluation of the tensor functional induced by `C : Matrix (Fin l → ι) (Fin k → ι) ℝ` on a
pure tensor `(u_1 ⊗ ⋯ ⊗ u_l) ⊗ (v_1 ⊗ ⋯ ⊗ v_k)`. -/
theorem mixedMultilinearEquivTensorFunctional_matrixToMixedMultilinear_tprod_tmul
    (ι : Type*) [Fintype ι] [DecidableEq ι] (k l : ℕ) (C : Matrix (Fin l → ι) (Fin k → ι) ℝ)
    (u : Fin l → Module.Dual ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) :
    mixedMultilinearEquivTensorFunctional ι k l (matrixToMixedMultilinear ι k l C)
        ((PiTensorProduct.tprod ℝ u) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ v)) =
      ∑ I : Fin l → ι, ∑ J : Fin k → ι,
        C I J * (∏ t : Fin l, u t (Pi.single (I t) 1)) * (∏ r : Fin k, v r (J r)) := by
  rw [mixedMultilinearEquivTensorFunctional_tprod_tmul, matrixToMixedMultilinear_apply]
  simp

/-- **Brauer's Invariant Argument (multilinear form)**: a linear map
`φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))` is `$G$-equivariant` if and only if its associated
mixed multilinear form `matrixToMixedMultilinear ι k l (toTensorMatrix ι k l φ)` is invariant
under the contragredient action `((a g⁻¹)ᵀ *ᵥ ·)` on `Fin l` and cogredient action `((a g) *ᵥ ·)`
on `Fin k`. -/
theorem isEquivariantMap_iff_mixedMultilinear_invariant {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) :
    IsEquivariantMap ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) φ ↔
      ∀ (g : G) (z : Fin l ⊕ Fin k → ι → ℝ),
        matrixToMixedMultilinear ι k l (toTensorMatrix ι k l φ)
          (Sum.elim
            (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t))
            (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r))) =
          matrixToMixedMultilinear ι k l (toTensorMatrix ι k l φ) z := by
  rw [isEquivariantMap_tensorPower_iff_matrix_comm]
  set C := toTensorMatrix ι k l φ
  constructor
  · intro hcomm g z
    set p : Fin l → ι → ℝ := fun t ↦ z (Sum.inl t)
    set x : Fin k → ι → ℝ := fun r ↦ z (Sum.inr r)
    set q : Fin l → ι → ℝ := fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t
    have hz : z = Sum.elim p x := by ext (t | r) <;> rfl
    have hp : (fun t ↦ (a g : Matrix ι ι ℝ)ᵀ *ᵥ q t) = p := by
      ext t i
      have hvec : (a g : Matrix ι ι ℝ)ᵀ *ᵥ (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t) = p t := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inv_coe_mul_coe, Matrix.transpose_one,
          Matrix.one_mulVec]
      exact congr_fun hvec i
    calc
      matrixToMixedMultilinear ι k l C (Sum.elim q (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ x r))
        = matrixToMixedMultilinear ι k l
            (C * (a g : Matrix ι ι ℝ).kroneckerPower (Fin k)) (Sum.elim q x) :=
              (matrixToMixedMultilinear_mul_kroneckerPower ι k l C (a g) q x).symm
      _ = matrixToMixedMultilinear ι k l
            ((a g : Matrix ι ι ℝ).kroneckerPower (Fin l) * C) (Sum.elim q x) := by rw [hcomm g]
      _ = matrixToMixedMultilinear ι k l C
            (Sum.elim (fun t ↦ (a g : Matrix ι ι ℝ)ᵀ *ᵥ q t) x) :=
              matrixToMixedMultilinear_kroneckerPower_mul ι k l C (a g) q x
      _ = matrixToMixedMultilinear ι k l C z := by rw [hp, ← hz]
  · intro hinv g
    apply (matrixToMixedMultilinear ι k l).injective
    ext w
    set q : Fin l → ι → ℝ := fun t ↦ w (Sum.inl t)
    set x : Fin k → ι → ℝ := fun r ↦ w (Sum.inr r)
    have hw : w = Sum.elim q x := by ext (t | r) <;> rfl
    set p : Fin l → ι → ℝ := fun t ↦ (a g : Matrix ι ι ℝ)ᵀ *ᵥ q t
    have hq : (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t) = q := by
      ext t i
      have hvec : (((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ ((a g : Matrix ι ι ℝ)ᵀ *ᵥ q t)) = q t := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, coe_mul_inv_coe, Matrix.transpose_one,
          Matrix.one_mulVec]
      exact congr_fun hvec i
    rw [hw, matrixToMixedMultilinear_mul_kroneckerPower,
      matrixToMixedMultilinear_kroneckerPower_mul]
    calc
      matrixToMixedMultilinear ι k l C (Sum.elim q (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ x r))
        = matrixToMixedMultilinear ι k l C
            (Sum.elim (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ p t)
              (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ x r)) := by rw [hq]
      _ = matrixToMixedMultilinear ι k l C (Sum.elim p x) := hinv g (Sum.elim p x)

/-- Submodule of mixed-`$G$-invariant` multilinear forms on `Fin l ⊕ Fin k → ι → ℝ`. -/
def mixedMultilinearInvariantSubmodule {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k l : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ) where
  carrier := { M | ∀ (g : G) (z : Fin l ⊕ Fin k → ι → ℝ),
    M (Sum.elim
      (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t))
      (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r))) = M z }
  add_mem' {M₁ M₂} h₁ h₂ g z := by change M₁ _ + M₂ _ = M₁ z + M₂ z; rw [h₁ g z, h₂ g z]
  zero_mem' _ _ := rfl
  smul_mem' c {M} hM g z := by change c * M _ = c * M z; rw [hM g z]

theorem mixedMultilinearInvariantSubmodule_def {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ) :
    (mixedMultilinearInvariantSubmodule a k l :
        Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ)) =
      { M | ∀ (g : G) (z : Fin l ⊕ Fin k → ι → ℝ),
        M (Sum.elim
          (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t))
          (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r))) = M z } := by rfl

@[simp]
theorem mem_mixedMultilinearInvariantSubmodule_iff {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] {a : G →* GL ι ℝ} {k l : ℕ}
    {M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ} :
    M ∈ mixedMultilinearInvariantSubmodule a k l ↔
      ∀ (g : G) (z : Fin l ⊕ Fin k → ι → ℝ),
        M (Sum.elim
          (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t))
          (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r))) = M z := by rfl

private theorem toLinearMap_intertwiningMap_of_isIntertwiningMap {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (ρ : Representation ℝ G V) (σ : Representation ℝ G W) (φ : V →ₗ[ℝ] W)
    (hφ : ∀ (g : G) (v : V), φ (ρ g v) = σ g (φ v)) :
    (φ.intertwiningMap_of_isIntertwiningMap ρ σ hφ).toLinearMap = φ := by
  ext v; exact φ.toIntertwiningMap ρ σ hφ v

/-- Linear isomorphism `Hom_G(V^{⊗ k}, V^{⊗ l}) ≃ₗ[ℝ] mixedMultilinearInvariantSubmodule a k l`
furnished by Brauer's Invariant Argument. -/
noncomputable def intertwiningMapEquivMixedMultilinearInvariants {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ) :
    Representation.IntertwiningMap
        ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) ≃ₗ[ℝ]
      mixedMultilinearInvariantSubmodule a k l where
  toFun f :=
    ⟨matrixToMixedMultilinear ι k l (toTensorMatrix ι k l f.toLinearMap),
      (isEquivariantMap_iff_mixedMultilinear_invariant a f.toLinearMap).mp
        (isEquivariantMap_coe_intertwiningMap f)⟩
  invFun M :=
    LinearMap.intertwiningMap_of_isIntertwiningMap
      ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l)
      ((toTensorMatrix ι k l).symm ((matrixToMixedMultilinear ι k l).symm M.1))
      (isEquivariantMap_iff.mp <| by
        rw [isEquivariantMap_iff_mixedMultilinear_invariant,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact M.2)
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv M := by
    apply Subtype.ext
    change matrixToMixedMultilinear ι k l (toTensorMatrix ι k l _) = M.1
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem coe_intertwiningMapEquivMixedMultilinearInvariants_apply {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ)
    (f : Representation.IntertwiningMap
      ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l)) :
    (intertwiningMapEquivMixedMultilinearInvariants a k l f :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ) =
      matrixToMixedMultilinear ι k l (toTensorMatrix ι k l f.toLinearMap) := by rfl

@[simp]
theorem toLinearMap_intertwiningMapEquivMixedMultilinearInvariants_symm {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ)
    (M : mixedMultilinearInvariantSubmodule a k l) :
    ((intertwiningMapEquivMixedMultilinearInvariants a k l).symm M).toLinearMap =
      (toTensorMatrix ι k l).symm ((matrixToMixedMultilinear ι k l).symm M.1) := by
  apply LinearMap.ext; intro x
  rw [Representation.IntertwiningMap.toLinearMap_apply]
  simp only [intertwiningMapEquivMixedMultilinearInvariants, LinearEquiv.coe_symm_mk,
    LinearMap.toIntertwiningMap]

/-- Tensor-product representation `((contragredientRep a).tensorPower l) ⊗
((cogredientRep a).tensorPower k)` on `((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ)))`.
-/
noncomputable def mixedTensorRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k l : ℕ) :
    Representation ℝ G ((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ))) :=
  ((contragredientRep a).tensorPower l).tprod ((cogredientRep a).tensorPower k)

theorem mixedTensorRep_def {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k l : ℕ) :
    mixedTensorRep a k l =
      ((contragredientRep a).tensorPower l).tprod ((cogredientRep a).tensorPower k) := by rfl

@[simp]
theorem mixedTensorRep_tprod_tmul {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (k l : ℕ) (g : G)
    (u : Fin l → Module.Dual ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) :
    mixedTensorRep a k l g ((PiTensorProduct.tprod ℝ u) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ v)) =
      (PiTensorProduct.tprod ℝ (fun t ↦ contragredientRep a g (u t))) ⊗ₜ[ℝ]
        (PiTensorProduct.tprod ℝ (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ v r)) := by
  rw [mixedTensorRep_def, Representation.tprod_apply, TensorProduct.map_tmul,
    contragredientRep_tensorPower_tprod, cogredientRep_tensorPower_tprod]

/-- Under `mixedMultilinearEquivTensorFunctional`, mixed multilinear invariance is equivalent to
`IsInvariantMap (mixedTensorRep a k l)` on `(V^*)^{⊗ l} ⊗ V^{⊗ k}`. -/
theorem isInvariantMap_mixedMultilinearEquivTensorFunctional_iff {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ) :
    IsInvariantMap (mixedTensorRep a k l) (mixedMultilinearEquivTensorFunctional ι k l M) ↔
      M ∈ mixedMultilinearInvariantSubmodule a k l := by
  rw [isInvariantMap_iff, mem_mixedMultilinearInvariantSubmodule_iff]
  constructor
  · intro hinv g z
    let u : Fin l → Module.Dual ℝ (ι → ℝ) :=
      fun t ↦ (Pi.basisFun ℝ ι).dualBasis.equivFun.symm (z (Sum.inl t))
    let v : Fin k → ι → ℝ := fun r ↦ z (Sum.inr r)
    have hu : ∀ t : Fin l, (fun i ↦ u t (Pi.single i 1)) = z (Sum.inl t) := fun t ↦ by
      ext i; rw [← dualBasis_piBasisFun_equivFun_apply]
      exact congr_fun ((Pi.basisFun ℝ ι).dualBasis.equivFun.apply_symm_apply (z (Sum.inl t))) i
    have hgu : ∀ t : Fin l,
        (fun i ↦ contragredientRep a g (u t) (Pi.single i 1)) =
          ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t) := fun t ↦ by
      ext i
      rw [← dualBasis_piBasisFun_equivFun_apply, contragredientRep_dualBasis_equivFun,
        (Pi.basisFun ℝ ι).dualBasis.equivFun.apply_symm_apply (z (Sum.inl t))]
    have hval := hinv g ((PiTensorProduct.tprod ℝ u) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ v))
    rw [mixedTensorRep_tprod_tmul, mixedMultilinearEquivTensorFunctional_tprod_tmul,
      mixedMultilinearEquivTensorFunctional_tprod_tmul] at hval
    have hz : Sum.elim (fun t i ↦ u t (Pi.single i 1)) v = z := by
      ext (t | r) i; · exact congr_fun (hu t) i
      · rfl
    have hgz :
        Sum.elim (fun t i ↦ contragredientRep a g (u t) (Pi.single i 1))
            (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ v r) =
          Sum.elim (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ z (Sum.inl t))
            (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r)) := by
      ext (t | r) i; · exact congr_fun (hgu t) i
      · rfl
    rw [hgz, hz] at hval; exact hval
  · intro hM g
    have heq :
        mixedMultilinearEquivTensorFunctional ι k l M ∘ₗ mixedTensorRep a k l g =
          mixedMultilinearEquivTensorFunctional ι k l M := by
      apply TensorProduct.ext
      refine (tensorDualBasis ι l).ext fun I ↦ (tensorStdBasis ι k).ext fun J ↦ ?_
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
        tensorDualBasis_apply, tensorStdBasis_apply, mixedTensorRep_tprod_tmul,
        mixedMultilinearEquivTensorFunctional_tprod_tmul]
      have hleft :
          (fun t i ↦
              contragredientRep a g ((Pi.basisFun ℝ ι).dualBasis (I t)) (Pi.single i 1)) =
            fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ
              (fun i ↦ (Pi.basisFun ℝ ι).dualBasis (I t) (Pi.single i 1)) := by
        ext t i
        have hrel := congr_fun
          (contragredientRep_dualBasis_equivFun a g ((Pi.basisFun ℝ ι).dualBasis (I t))) i
        have hev :
            (Pi.basisFun ℝ ι).dualBasis.equivFun ((Pi.basisFun ℝ ι).dualBasis (I t)) =
              fun k ↦ (Pi.basisFun ℝ ι).dualBasis (I t) (Pi.single k 1) := by ext k; simp
        rw [hev, dualBasis_piBasisFun_equivFun_apply] at hrel
        exact hrel
      rw [hleft]
      exact hM g (Sum.elim
        (fun t i ↦ (Pi.basisFun ℝ ι).dualBasis (I t) (Pi.single i 1))
        (fun r ↦ Pi.single (J r) (1 : ℝ)))
    exact fun w ↦ LinearMap.congr_fun heq w

/-- **Brauer's Invariant Argument (tensor-functional form)**: `φ` is `$G$-equivariant` if and only
if its associated linear functional on `(V^*)^{⊗ l} ⊗ V^{⊗ k}` is `$G$-invariant`. -/
theorem isEquivariantMap_iff_mixedTensor_invariant {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) {k l : ℕ}
    (φ : (⨂[ℝ]^k (ι → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (ι → ℝ))) :
    IsEquivariantMap ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) φ ↔
      IsInvariantMap (mixedTensorRep a k l)
        (mixedMultilinearEquivTensorFunctional ι k l
          (matrixToMixedMultilinear ι k l (toTensorMatrix ι k l φ))) := by
  rw [isInvariantMap_mixedMultilinearEquivTensorFunctional_iff,
    mem_mixedMultilinearInvariantSubmodule_iff,
    ← isEquivariantMap_iff_mixedMultilinear_invariant]

/-- Linear isomorphism between `Hom_G(V^{⊗ k}, V^{⊗ l})` and the submodule of `$G$-invariant`
linear functionals on `((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ)))`. -/
noncomputable def intertwiningMapEquivMixedTensorInvariants {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ) :
    Representation.IntertwiningMap
        ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l) ≃ₗ[ℝ]
      homLinearSubmodule (mixedTensorRep a k l) (Representation.trivial ℝ G ℝ) where
  toFun f :=
    ⟨mixedMultilinearEquivTensorFunctional ι k l
        (matrixToMixedMultilinear ι k l (toTensorMatrix ι k l f.toLinearMap)),
      mem_homLinearSubmodule_iff.mpr <| isEquivariantMap_iff.mpr <| isInvariantMap_iff.mp <|
        (isEquivariantMap_iff_mixedTensor_invariant a f.toLinearMap).mp
          (isEquivariantMap_coe_intertwiningMap f)⟩
  invFun F :=
    LinearMap.intertwiningMap_of_isIntertwiningMap
      ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l)
      ((toTensorMatrix ι k l).symm
        ((matrixToMixedMultilinear ι k l).symm
          ((mixedMultilinearEquivTensorFunctional ι k l).symm F.1)))
      (isEquivariantMap_iff.mp <| by
        rw [isEquivariantMap_iff_mixedTensor_invariant, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, isInvariantMap_iff]
        exact isEquivariantMap_iff.mp (mem_homLinearSubmodule_iff.mp F.2))
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv F := by
    apply Subtype.ext
    change mixedMultilinearEquivTensorFunctional ι k l
      (matrixToMixedMultilinear ι k l (toTensorMatrix ι k l _)) = F.1
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem coe_intertwiningMapEquivMixedTensorInvariants_apply {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (k l : ℕ)
    (f : Representation.IntertwiningMap
      ((cogredientRep a).tensorPower k) ((cogredientRep a).tensorPower l)) :
    (intertwiningMapEquivMixedTensorInvariants a k l f :
        ((⨂[ℝ]^l (Module.Dual ℝ (ι → ℝ))) ⊗[ℝ] (⨂[ℝ]^k (ι → ℝ))) →ₗ[ℝ] ℝ) =
      mixedMultilinearEquivTensorFunctional ι k l
        (matrixToMixedMultilinear ι k l (toTensorMatrix ι k l f.toLinearMap)) := by rfl

/-! ### Classical-Group Specializations: $O(n)$, $SO(n)$, and $Sp(2m)$ -/

/-- Submodule of cogredient-`$G$-invariant` `d`-multilinear forms on `ι → ℝ`. -/
def multilinearInvariantSubmodule {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (d : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ ι → ℝ) ℝ) where
  carrier := { T | ∀ (g : G) (v : Fin d → ι → ℝ),
    T (fun i ↦ (a g : Matrix ι ι ℝ) *ᵥ v i) = T v }
  add_mem' {T₁ T₂} h₁ h₂ g v := by simp [h₁ g v, h₂ g v]
  zero_mem' _ _ := rfl
  smul_mem' c {T} hT g v := by simp [hT g v]

theorem multilinearInvariantSubmodule_def {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]
    (a : G →* GL ι ℝ) (d : ℕ) :
    (multilinearInvariantSubmodule a d :
        Set (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ ι → ℝ) ℝ)) =
      { T | ∀ (g : G) (v : Fin d → ι → ℝ),
        T (fun i ↦ (a g : Matrix ι ι ℝ) *ᵥ v i) = T v } := by rfl

@[simp]
theorem mem_multilinearInvariantSubmodule_iff {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] {a : G →* GL ι ℝ} {d : ℕ}
    {T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ ι → ℝ) ℝ} :
    T ∈ multilinearInvariantSubmodule a d ↔
      ∀ (g : G) (v : Fin d → ι → ℝ), T (fun i ↦ (a g : Matrix ι ι ℝ) *ᵥ v i) = T v := by rfl

/-- Universal-property isomorphism between cogredient-`$G$-invariant` `d`-multilinear forms and
`$G$-invariant` linear functionals on `⨂[ℝ]^d (ι → ℝ)`. -/
noncomputable def multilinearInvariantsEquivLinearInvariants {G ι : Type*} [Monoid G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (d : ℕ) :
    multilinearInvariantSubmodule a d ≃ₗ[ℝ]
      homLinearSubmodule ((cogredientRep a).tensorPower d) (Representation.trivial ℝ G ℝ) where
  toFun T :=
    ⟨PiTensorProduct.lift T.1, mem_homLinearSubmodule_iff.mpr <|
      isEquivariantMap_iff.mpr fun g x ↦ by
        have heq :
            PiTensorProduct.lift T.1 ∘ₗ (cogredientRep a).tensorPower d g =
              PiTensorProduct.lift T.1 := by
          apply PiTensorProduct.ext; ext v
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            cogredientRep_tensorPower_tprod, PiTensorProduct.lift.tprod]
          exact T.2 g v
        simpa using LinearMap.congr_fun heq x⟩
  invFun L :=
    ⟨PiTensorProduct.lift.symm L.1, fun g v ↦ by
      have hL := isEquivariantMap_iff.mp (mem_homLinearSubmodule_iff.mp L.2) g
        (PiTensorProduct.tprod ℝ v)
      simpa [PiTensorProduct.lift_symm] using hL⟩
  left_inv T := Subtype.ext (PiTensorProduct.lift.symm_apply_apply T.1)
  right_inv L := Subtype.ext (PiTensorProduct.lift.apply_symm_apply L.1)
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

private theorem domDomCongr_symm_domDomCongr {ι₁ ι₂ M₂ M₃ : Type*}
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module ℝ M₂] [Module ℝ M₃]
    (σ : ι₁ ≃ ι₂) (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι₂ ↦ M₂) M₃) :
    (M.domDomCongr σ.symm).domDomCongr σ = M :=
  (MultilinearMap.domDomCongrEquiv σ).right_inv M

private theorem domDomCongr_domDomCongr_symm {ι₁ ι₂ M₂ M₃ : Type*}
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module ℝ M₂] [Module ℝ M₃]
    (σ : ι₁ ≃ ι₂) (M : MultilinearMap (RingHom.id ℝ) (fun _ : ι₁ ↦ M₂) M₃) :
    (M.domDomCongr σ).domDomCongr σ.symm = M :=
  (MultilinearMap.domDomCongrEquiv σ).left_inv M

private theorem transpose_inv_coe_eq_of_transpose_mul_eq_one {G ι : Type*} [Group G] [Fintype ι]
    [DecidableEq ι] (a : G →* GL ι ℝ) (g : G)
    (horth : (a g : Matrix ι ι ℝ)ᵀ * (a g : Matrix ι ι ℝ) = 1) :
    ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ = (a g : Matrix ι ι ℝ) := by
  have hinv : ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = (a g : Matrix ι ι ℝ)ᵀ := by
    calc
      ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
        = ((a g : Matrix ι ι ℝ)ᵀ * (a g : Matrix ι ι ℝ)) *
            ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) := by rw [horth, Matrix.one_mul]
      _ = (a g : Matrix ι ι ℝ)ᵀ *
            ((a g : Matrix ι ι ℝ) * ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)) := Matrix.mul_assoc _ _ _
      _ = (a g : Matrix ι ι ℝ)ᵀ := by rw [coe_mul_inv_coe, Matrix.mul_one]
  rw [hinv, Matrix.transpose_transpose]

private theorem mixedMultilinear_invariant_iff_domDomCongr_of_orthogonal {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] (a : G →* GL ι ℝ)
    (horth : ∀ g : G, (a g : Matrix ι ι ℝ)ᵀ * (a g : Matrix ι ι ℝ) = 1) {k l : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ ι → ℝ) ℝ) :
    M ∈ mixedMultilinearInvariantSubmodule a k l ↔
      M.domDomCongr finSumFinEquiv ∈ multilinearInvariantSubmodule a (l + k) := by
  rw [mem_mixedMultilinearInvariantSubmodule_iff, mem_multilinearInvariantSubmodule_iff]
  constructor
  · intro hM g v
    rw [MultilinearMap.domDomCongr_apply, MultilinearMap.domDomCongr_apply]
    have hsum :
        (fun s : Fin l ⊕ Fin k ↦ (a g : Matrix ι ι ℝ) *ᵥ v (finSumFinEquiv s)) =
          Sum.elim
            (fun t ↦ ((a g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)ᵀ *ᵥ v (finSumFinEquiv (Sum.inl t)))
            (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ v (finSumFinEquiv (Sum.inr r))) := by
      rw [transpose_inv_coe_eq_of_transpose_mul_eq_one a g (horth g)]
      ext (t | r) i <;> rfl
    rw [hsum]; exact hM g (fun s ↦ v (finSumFinEquiv s))
  · intro hT g z
    rw [transpose_inv_coe_eq_of_transpose_mul_eq_one a g (horth g)]
    have hz :
        Sum.elim (fun t ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inl t))
            (fun r ↦ (a g : Matrix ι ι ℝ) *ᵥ z (Sum.inr r)) =
          fun s ↦ (a g : Matrix ι ι ℝ) *ᵥ z (finSumFinEquiv.symm (finSumFinEquiv s)) := by
      ext (t | r) i <;> simp
    have hz₀ : z = fun s ↦ z (finSumFinEquiv.symm (finSumFinEquiv s)) := by ext s i; simp
    rw [hz]
    simpa [MultilinearMap.domDomCongr_apply, ← hz₀] using hT g (fun i ↦ z (finSumFinEquiv.symm i))

private noncomputable def selfDualIntertwiningEquiv {G : Type*} [Group G] {n k l : ℕ}
    (ρk : Representation ℝ G (⨂[ℝ]^k (Fin n → ℝ)))
    (ρl : Representation ℝ G (⨂[ℝ]^l (Fin n → ℝ)))
    (S : Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ))
    (hiff : ∀ φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ)),
      IsEquivariantMap ρk ρl φ ↔
        (matrixToMixedMultilinear (Fin n) k l (toTensorMatrix (Fin n) k l φ)).domDomCongr
          finSumFinEquiv ∈ S) :
    Representation.IntertwiningMap ρk ρl ≃ₗ[ℝ] S where
  toFun f :=
    ⟨(matrixToMixedMultilinear (Fin n) k l (toTensorMatrix (Fin n) k l f.toLinearMap)).domDomCongr
        finSumFinEquiv, (hiff f.toLinearMap).mp (isEquivariantMap_coe_intertwiningMap f)⟩
  invFun T :=
    LinearMap.intertwiningMap_of_isIntertwiningMap ρk ρl
      ((toTensorMatrix (Fin n) k l).symm
        ((matrixToMixedMultilinear (Fin n) k l).symm (T.1.domDomCongr finSumFinEquiv.symm)))
      (isEquivariantMap_iff.mp <| by
        rw [hiff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          domDomCongr_symm_domDomCongr]
        exact T.2)
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap, domDomCongr_domDomCongr_symm,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv T := by
    apply Subtype.ext
    change ((matrixToMixedMultilinear (Fin n) k l (toTensorMatrix (Fin n) k l _)).domDomCongr
      finSumFinEquiv) = T.1
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, domDomCongr_symm_domDomCongr]
  map_add' _ _ := by apply Subtype.ext; ext v; simp
  map_smul' _ _ := by apply Subtype.ext; ext v; simp

/-- Identification of `TauCeti.stdOrthogonalRep ℝ n` with `cogredientRep` along
`TauCeti.orthogonalGroupToGL ℝ n`. -/
theorem cogredientRep_orthogonalGroupToGL (n : ℕ) :
    cogredientRep (TauCeti.orthogonalGroupToGL ℝ n) = TauCeti.stdOrthogonalRep ℝ n := by
  ext g v; simp

/-- Identification of `orthogonalTensorRep n k` with `(cogredientRep ...).tensorPower k`. -/
theorem orthogonalTensorRep_eq_cogredientRep_tensorPower (n k : ℕ) :
    orthogonalTensorRep n k = (cogredientRep (TauCeti.orthogonalGroupToGL ℝ n)).tensorPower k := by
  rw [orthogonalTensorRep_def, cogredientRep_orthogonalGroupToGL]

/-- Matrix intertwining characterization for `O(n)`. -/
theorem isEquivariantMap_orthogonal_iff_matrix_comm {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    IsEquivariantMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) φ ↔
      ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        toTensorMatrix (Fin n) k l φ * (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin k) =
          (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) * toTensorMatrix (Fin n) k l φ := by
  rw [orthogonalTensorRep_eq_cogredientRep_tensorPower,
    orthogonalTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_tensorPower_iff_matrix_comm]; simp

/-- Submodule of `$O(n)$-invariant` `d`-multilinear forms on `Fin n → ℝ`. -/
def orthogonalMultilinearInvariants (n d : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ Fin n → ℝ) ℝ) :=
  multilinearInvariantSubmodule (TauCeti.orthogonalGroupToGL ℝ n) d

theorem orthogonalMultilinearInvariants_def (n d : ℕ) :
    orthogonalMultilinearInvariants n d =
      multilinearInvariantSubmodule (TauCeti.orthogonalGroupToGL ℝ n) d := by rfl

@[simp]
theorem mem_orthogonalMultilinearInvariants_iff {n d : ℕ}
    {T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ Fin n → ℝ) ℝ} :
    T ∈ orthogonalMultilinearInvariants n d ↔
      ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin d → Fin n → ℝ),
        T (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v i) = T v := by
  simp [orthogonalMultilinearInvariants]

/-- Characterization of `$O(n)$-equivariant` tensor maps by `$O(n)$-invariance` of the associated
`(l + k)`-multilinear form on `Fin n → ℝ`. -/
theorem isEquivariantMap_orthogonal_iff_multilinear_invariant {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    IsEquivariantMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) φ ↔
      (matrixToMixedMultilinear (Fin n) k l (toTensorMatrix (Fin n) k l φ)).domDomCongr
        finSumFinEquiv ∈ orthogonalMultilinearInvariants n (l + k) := by
  rw [orthogonalTensorRep_eq_cogredientRep_tensorPower,
    orthogonalTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_iff_mixedMultilinear_invariant, ← mem_mixedMultilinearInvariantSubmodule_iff,
    orthogonalMultilinearInvariants_def]
  refine mixedMultilinear_invariant_iff_domDomCongr_of_orthogonal
    (TauCeti.orthogonalGroupToGL ℝ n) (fun g ↦ ?_) _
  have hg := g.2; rw [Matrix.mem_orthogonalGroup_iff'] at hg
  simpa [TauCeti.orthogonalGroupToGL_coe] using hg

/-- Linear isomorphism between `Hom_{O(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` and `$O(n)$-invariant`
`(l + k)`-multilinear forms on `Fin n → ℝ`. -/
noncomputable def orthogonalIntertwiningEquivMultilinearInvariants (n k l : ℕ) :
    Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l) ≃ₗ[ℝ]
      orthogonalMultilinearInvariants n (l + k) :=
  selfDualIntertwiningEquiv (orthogonalTensorRep n k) (orthogonalTensorRep n l)
    (orthogonalMultilinearInvariants n (l + k))
    isEquivariantMap_orthogonal_iff_multilinear_invariant

@[simp]
theorem coe_orthogonalIntertwiningEquivMultilinearInvariants_apply (n k l : ℕ)
    (f : Representation.IntertwiningMap (orthogonalTensorRep n k) (orthogonalTensorRep n l)) :
    (orthogonalIntertwiningEquivMultilinearInvariants n k l f :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
      (matrixToMixedMultilinear (Fin n) k l
        (toTensorMatrix (Fin n) k l f.toLinearMap)).domDomCongr finSumFinEquiv := by rfl

@[simp]
theorem toLinearMap_orthogonalIntertwiningEquivMultilinearInvariants_symm (n k l : ℕ)
    (T : orthogonalMultilinearInvariants n (l + k)) :
    ((orthogonalIntertwiningEquivMultilinearInvariants n k l).symm T).toLinearMap =
      (toTensorMatrix (Fin n) k l).symm
        ((matrixToMixedMultilinear (Fin n) k l).symm
          (T.1.domDomCongr finSumFinEquiv.symm)) := by
  apply LinearMap.ext; intro x
  rw [Representation.IntertwiningMap.toLinearMap_apply]
  simp only [orthogonalIntertwiningEquivMultilinearInvariants, selfDualIntertwiningEquiv,
    LinearEquiv.coe_symm_mk, LinearMap.toIntertwiningMap]

/-- Linear isomorphism between `$O(n)$-invariant` `d`-multilinear forms on `Fin n → ℝ` and
`$O(n)$-invariant` linear functionals `(⨂[ℝ]^d (Fin n → ℝ)) →ₗ[ℝ] ℝ`. -/
noncomputable def orthogonalMultilinearInvariantsEquivLinearInvariants (n d : ℕ) :
    orthogonalMultilinearInvariants n d ≃ₗ[ℝ]
      homLinearSubmodule (orthogonalTensorRep n d)
        (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin n) ℝ) ℝ) where
  toFun T :=
    ⟨PiTensorProduct.lift T.1, mem_homLinearSubmodule_iff.mpr <|
      isEquivariantMap_iff.mpr fun g x ↦ by
        have heq :
            PiTensorProduct.lift T.1 ∘ₗ orthogonalTensorRep n d g = PiTensorProduct.lift T.1 := by
          apply PiTensorProduct.ext; ext v
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            orthogonalTensorRep_tprod, PiTensorProduct.lift.tprod]
          exact mem_orthogonalMultilinearInvariants_iff.mp T.2 g v
        simpa using LinearMap.congr_fun heq x⟩
  invFun L :=
    ⟨PiTensorProduct.lift.symm L.1, mem_orthogonalMultilinearInvariants_iff.mpr fun g v ↦ by
      have hL := isEquivariantMap_iff.mp (mem_homLinearSubmodule_iff.mp L.2) g
        (PiTensorProduct.tprod ℝ v)
      simpa [PiTensorProduct.lift_symm] using hL⟩
  left_inv T := Subtype.ext (PiTensorProduct.lift.symm_apply_apply T.1)
  right_inv L := Subtype.ext (PiTensorProduct.lift.apply_symm_apply L.1)
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem coe_orthogonalMultilinearInvariantsEquivLinearInvariants_apply (n d : ℕ)
    (T : orthogonalMultilinearInvariants n d) :
    (orthogonalMultilinearInvariantsEquivLinearInvariants n d T :
        (⨂[ℝ]^d (Fin n → ℝ)) →ₗ[ℝ] ℝ) = PiTensorProduct.lift T.1 := by rfl

/-- Identification of `stdSpecialOrthogonalRep n` with `cogredientRep` along
`specialOrthogonalGroupToGL n`. -/
theorem cogredientRep_specialOrthogonalGroupToGL (n : ℕ) :
    cogredientRep (specialOrthogonalGroupToGL n) = stdSpecialOrthogonalRep n := by
  ext g v; simp

/-- Identification of `specialOrthogonalTensorRep n k` with `(cogredientRep ...).tensorPower k`. -/
theorem specialOrthogonalTensorRep_eq_cogredientRep_tensorPower (n k : ℕ) :
    specialOrthogonalTensorRep n k = (cogredientRep (specialOrthogonalGroupToGL n)).tensorPower k :=
  by rw [specialOrthogonalTensorRep_def, cogredientRep_specialOrthogonalGroupToGL]

/-- Matrix intertwining characterization for `SO(n)`. -/
theorem isEquivariantMap_specialOrthogonal_iff_matrix_comm {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    IsEquivariantMap (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) φ ↔
      ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        toTensorMatrix (Fin n) k l φ * (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin k) =
          (g : Matrix (Fin n) (Fin n) ℝ).kroneckerPower (Fin l) * toTensorMatrix (Fin n) k l φ := by
  rw [specialOrthogonalTensorRep_eq_cogredientRep_tensorPower,
    specialOrthogonalTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_tensorPower_iff_matrix_comm]; simp

/-- Submodule of `$SO(n)$-invariant` `d`-multilinear forms on `Fin n → ℝ`. -/
def specialOrthogonalMultilinearInvariants (n d : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ Fin n → ℝ) ℝ) :=
  multilinearInvariantSubmodule (specialOrthogonalGroupToGL n) d

theorem specialOrthogonalMultilinearInvariants_def (n d : ℕ) :
    specialOrthogonalMultilinearInvariants n d =
      multilinearInvariantSubmodule (specialOrthogonalGroupToGL n) d := by rfl

@[simp]
theorem mem_specialOrthogonalMultilinearInvariants_iff {n d : ℕ}
    {T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ Fin n → ℝ) ℝ} :
    T ∈ specialOrthogonalMultilinearInvariants n d ↔
      ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin d → Fin n → ℝ),
        T (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v i) = T v := by
  simp [specialOrthogonalMultilinearInvariants]

/-- Characterization of `$SO(n)$-equivariant` tensor maps by `$SO(n)$-invariance` of the associated
`(l + k)`-multilinear form on `Fin n → ℝ`. -/
theorem isEquivariantMap_specialOrthogonal_iff_multilinear_invariant {n k l : ℕ}
    (φ : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    IsEquivariantMap (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) φ ↔
      (matrixToMixedMultilinear (Fin n) k l (toTensorMatrix (Fin n) k l φ)).domDomCongr
        finSumFinEquiv ∈ specialOrthogonalMultilinearInvariants n (l + k) := by
  rw [specialOrthogonalTensorRep_eq_cogredientRep_tensorPower,
    specialOrthogonalTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_iff_mixedMultilinear_invariant, ← mem_mixedMultilinearInvariantSubmodule_iff,
    specialOrthogonalMultilinearInvariants_def]
  refine mixedMultilinear_invariant_iff_domDomCongr_of_orthogonal
    (specialOrthogonalGroupToGL n) (fun g ↦ ?_) _
  have hg := (specialOrthogonalToOrthogonal n g).2
  rw [Matrix.mem_orthogonalGroup_iff'] at hg
  simpa [coe_specialOrthogonalGroupToGL] using hg

/-- Linear isomorphism between `Hom_{SO(n)}((ℝ^n)^{⊗ k}, (ℝ^n)^{⊗ l})` and `$SO(n)$-invariant`
`(l + k)`-multilinear forms on `Fin n → ℝ`. -/
noncomputable def specialOrthogonalIntertwiningEquivMultilinearInvariants (n k l : ℕ) :
    Representation.IntertwiningMap
        (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l) ≃ₗ[ℝ]
      specialOrthogonalMultilinearInvariants n (l + k) :=
  selfDualIntertwiningEquiv (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)
    (specialOrthogonalMultilinearInvariants n (l + k))
    isEquivariantMap_specialOrthogonal_iff_multilinear_invariant

@[simp]
theorem coe_specialOrthogonalIntertwiningEquivMultilinearInvariants_apply (n k l : ℕ)
    (f : Representation.IntertwiningMap
      (specialOrthogonalTensorRep n k) (specialOrthogonalTensorRep n l)) :
    (specialOrthogonalIntertwiningEquivMultilinearInvariants n k l f :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin (l + k) ↦ Fin n → ℝ) ℝ) =
      (matrixToMixedMultilinear (Fin n) k l
        (toTensorMatrix (Fin n) k l f.toLinearMap)).domDomCongr finSumFinEquiv := by rfl

@[simp]
theorem toLinearMap_specialOrthogonalIntertwiningEquivMultilinearInvariants_symm (n k l : ℕ)
    (T : specialOrthogonalMultilinearInvariants n (l + k)) :
    ((specialOrthogonalIntertwiningEquivMultilinearInvariants n k l).symm T).toLinearMap =
      (toTensorMatrix (Fin n) k l).symm
        ((matrixToMixedMultilinear (Fin n) k l).symm
          (T.1.domDomCongr finSumFinEquiv.symm)) := by
  apply LinearMap.ext; intro x
  rw [Representation.IntertwiningMap.toLinearMap_apply]
  simp only [specialOrthogonalIntertwiningEquivMultilinearInvariants, selfDualIntertwiningEquiv,
    LinearEquiv.coe_symm_mk, LinearMap.toIntertwiningMap]

/-- Linear isomorphism between `$SO(n)$-invariant` `d`-multilinear forms on `Fin n → ℝ` and
`$SO(n)$-invariant` linear functionals `(⨂[ℝ]^d (Fin n → ℝ)) →ₗ[ℝ] ℝ`. -/
noncomputable def specialOrthogonalMultilinearInvariantsEquivLinearInvariants (n d : ℕ) :
    specialOrthogonalMultilinearInvariants n d ≃ₗ[ℝ]
      homLinearSubmodule (specialOrthogonalTensorRep n d)
        (Representation.trivial ℝ (Matrix.specialOrthogonalGroup (Fin n) ℝ) ℝ) where
  toFun T :=
    ⟨PiTensorProduct.lift T.1, mem_homLinearSubmodule_iff.mpr <|
      isEquivariantMap_iff.mpr fun g x ↦ by
        have heq :
            PiTensorProduct.lift T.1 ∘ₗ specialOrthogonalTensorRep n d g =
              PiTensorProduct.lift T.1 := by
          apply PiTensorProduct.ext; ext v
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            specialOrthogonalTensorRep_tprod, PiTensorProduct.lift.tprod]
          exact mem_specialOrthogonalMultilinearInvariants_iff.mp T.2 g v
        simpa using LinearMap.congr_fun heq x⟩
  invFun L :=
    ⟨PiTensorProduct.lift.symm L.1, mem_specialOrthogonalMultilinearInvariants_iff.mpr fun g v ↦ by
      have hL := isEquivariantMap_iff.mp (mem_homLinearSubmodule_iff.mp L.2) g
        (PiTensorProduct.tprod ℝ v)
      simpa [PiTensorProduct.lift_symm] using hL⟩
  left_inv T := Subtype.ext (PiTensorProduct.lift.symm_apply_apply T.1)
  right_inv L := Subtype.ext (PiTensorProduct.lift.apply_symm_apply L.1)
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem coe_specialOrthogonalMultilinearInvariantsEquivLinearInvariants_apply (n d : ℕ)
    (T : specialOrthogonalMultilinearInvariants n d) :
    (specialOrthogonalMultilinearInvariantsEquivLinearInvariants n d T :
        (⨂[ℝ]^d (Fin n → ℝ)) →ₗ[ℝ] ℝ) = PiTensorProduct.lift T.1 := by rfl

/-- Identification of `TauCeti.stdSymplecticRep ℝ m` with `cogredientRep` along
`TauCeti.symplecticGroupToGL ℝ m`. -/
theorem cogredientRep_symplecticGroupToGL (m : ℕ) :
    cogredientRep (TauCeti.symplecticGroupToGL ℝ m) = TauCeti.stdSymplecticRep ℝ m := by
  ext g v; simp

/-- Identification of `symplecticTensorRep m k` with `(cogredientRep ...).tensorPower k`. -/
theorem symplecticTensorRep_eq_cogredientRep_tensorPower (m k : ℕ) :
    symplecticTensorRep m k = (cogredientRep (TauCeti.symplecticGroupToGL ℝ m)).tensorPower k := by
  rw [symplecticTensorRep_def, cogredientRep_symplecticGroupToGL]

/-- Matrix intertwining characterization for `Sp(2m)`. -/
theorem isEquivariantMap_symplectic_iff_matrix_comm {m k l : ℕ}
    (φ : (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l ((Fin m ⊕ Fin m) → ℝ))) :
    IsEquivariantMap (symplecticTensorRep m k) (symplecticTensorRep m l) φ ↔
      ∀ g : Matrix.symplecticGroup (Fin m) ℝ,
        toTensorMatrix (Fin m ⊕ Fin m) k l φ *
            (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ).kroneckerPower (Fin k) =
          (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ).kroneckerPower (Fin l) *
            toTensorMatrix (Fin m ⊕ Fin m) k l φ := by
  rw [symplecticTensorRep_eq_cogredientRep_tensorPower,
    symplecticTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_tensorPower_iff_matrix_comm]; simp

/-- Submodule of mixed-`$Sp(2m)$-invariant` multilinear forms on
`Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ`. -/
def symplecticMixedMultilinearInvariants (m k l : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) :=
  mixedMultilinearInvariantSubmodule (TauCeti.symplecticGroupToGL ℝ m) k l

theorem symplecticMixedMultilinearInvariants_def (m k l : ℕ) :
    symplecticMixedMultilinearInvariants m k l =
      mixedMultilinearInvariantSubmodule (TauCeti.symplecticGroupToGL ℝ m) k l := by rfl

@[simp]
theorem mem_symplecticMixedMultilinearInvariants_iff {m k l : ℕ}
    {M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ} :
    M ∈ symplecticMixedMultilinearInvariants m k l ↔
      ∀ (g : Matrix.symplecticGroup (Fin m) ℝ)
        (z : Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ),
        M (Sum.elim
          (fun t ↦
            ((g⁻¹ : Matrix.symplecticGroup (Fin m) ℝ) :
              Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)ᵀ *ᵥ z (Sum.inl t))
          (fun r ↦
            (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) *ᵥ z (Sum.inr r))) = M z := by
  rw [symplecticMixedMultilinearInvariants_def, mem_mixedMultilinearInvariantSubmodule_iff]
  refine forall_congr' fun g ↦ forall_congr' fun z ↦ ?_
  rw [TauCeti.symplecticGroupToGL_coe, TauCeti.symplecticGroupToGL_coe]

/-- Characterization of `$Sp(2m)$-equivariant` tensor maps by mixed `$Sp(2m)$-invariance` of the
associated multilinear form on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ`. -/
theorem isEquivariantMap_symplectic_iff_mixedMultilinear_invariant {m k l : ℕ}
    (φ : (⨂[ℝ]^k ((Fin m ⊕ Fin m) → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l ((Fin m ⊕ Fin m) → ℝ))) :
    IsEquivariantMap (symplecticTensorRep m k) (symplecticTensorRep m l) φ ↔
      matrixToMixedMultilinear (Fin m ⊕ Fin m) k l (toTensorMatrix (Fin m ⊕ Fin m) k l φ) ∈
        symplecticMixedMultilinearInvariants m k l := by
  rw [symplecticTensorRep_eq_cogredientRep_tensorPower,
    symplecticTensorRep_eq_cogredientRep_tensorPower,
    isEquivariantMap_iff_mixedMultilinear_invariant,
    symplecticMixedMultilinearInvariants_def, mem_mixedMultilinearInvariantSubmodule_iff]

/-- Linear isomorphism between `Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k}, (ℝ^{2m})^{⊗ l})` and
mixed-`$Sp(2m)$-invariant` multilinear forms on `Fin l ⊕ Fin k → (Fin m ⊕ Fin m) → ℝ`. -/
noncomputable def symplecticIntertwiningEquivMixedMultilinearInvariants (m k l : ℕ) :
    Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l) ≃ₗ[ℝ]
      symplecticMixedMultilinearInvariants m k l where
  toFun f :=
    ⟨matrixToMixedMultilinear (Fin m ⊕ Fin m) k l
        (toTensorMatrix (Fin m ⊕ Fin m) k l f.toLinearMap),
      (isEquivariantMap_symplectic_iff_mixedMultilinear_invariant f.toLinearMap).mp
        (isEquivariantMap_coe_intertwiningMap f)⟩
  invFun M :=
    LinearMap.intertwiningMap_of_isIntertwiningMap
      (symplecticTensorRep m k) (symplecticTensorRep m l)
      ((toTensorMatrix (Fin m ⊕ Fin m) k l).symm
        ((matrixToMixedMultilinear (Fin m ⊕ Fin m) k l).symm M.1))
      (isEquivariantMap_iff.mp <| by
        rw [isEquivariantMap_symplectic_iff_mixedMultilinear_invariant,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact M.2)
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv M := by
    apply Subtype.ext
    change matrixToMixedMultilinear (Fin m ⊕ Fin m) k l
      (toTensorMatrix (Fin m ⊕ Fin m) k l _) = M.1
    rw [toLinearMap_intertwiningMap_of_isIntertwiningMap,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

@[simp]
theorem coe_symplecticIntertwiningEquivMixedMultilinearInvariants_apply (m k l : ℕ)
    (f : Representation.IntertwiningMap (symplecticTensorRep m k) (symplecticTensorRep m l)) :
    (symplecticIntertwiningEquivMixedMultilinearInvariants m k l f :
        MultilinearMap (RingHom.id ℝ) (fun _ : Fin l ⊕ Fin k ↦ (Fin m ⊕ Fin m) → ℝ) ℝ) =
      matrixToMixedMultilinear (Fin m ⊕ Fin m) k l
        (toTensorMatrix (Fin m ⊕ Fin m) k l f.toLinearMap) := by rfl

@[simp]
theorem toLinearMap_symplecticIntertwiningEquivMixedMultilinearInvariants_symm (m k l : ℕ)
    (M : symplecticMixedMultilinearInvariants m k l) :
    ((symplecticIntertwiningEquivMixedMultilinearInvariants m k l).symm M).toLinearMap =
      (toTensorMatrix (Fin m ⊕ Fin m) k l).symm
        ((matrixToMixedMultilinear (Fin m ⊕ Fin m) k l).symm M.1) := by
  apply LinearMap.ext; intro x
  rw [Representation.IntertwiningMap.toLinearMap_apply]
  simp only [symplecticIntertwiningEquivMixedMultilinearInvariants, LinearEquiv.coe_symm_mk,
    LinearMap.toIntertwiningMap]

end Papers.arxiv_2212_08630
