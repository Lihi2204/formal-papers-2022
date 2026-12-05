module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Linear Algebra Background: Hom Spaces, Weighted Inner Products, and Pseudoinverses

Formalizes the linear algebra background of Cantarella, Deguchi, Shonkwiler, and Uehara,
*Random graph embeddings with general edge potentials* (`arXiv:2205.09049v1`), under standard
Lean axioms:

- Standard matrix-unit bases `homBasis` for `V →ₗ[ℝ] W`, Euclidean identifications
  `vecEquivMatrix` and `homEuclideanEquiv`, and contravariant pullback `homPullback` (`F^*`)
  together with its `GL(W)`-equivariance and Kronecker matrix representation `1 ⊗ₖ Fᵀ`.
- Mixed-product identities for Kronecker products and the Euclidean dual isomorphism `starEquiv`
  realizing the matrix transpose / Euclidean adjoint via `transposeViaStar`.
- Subspace annihilators `annihilator S ⊆ (V →ₗ[ℝ] W)`, exact characterizations
  `range (homPullback F) = annihilator (ker F)` and `ker (homPullback F) = annihilator (range F)`,
  and duality between injectivity and surjectivity.
- Orthogonal decompositions `V = range F ⊕ ker F†` and `U = ker F ⊕ range F†` in arbitrary
  finite-dimensional real inner product spaces.
- Induced Frobenius inner products `frobeniusInner A B = trace (A† ∘ₗ B)` on `V →ₗ[ℝ] W`,
  positive-definite weighted inner products `weightedInner H` on `EuclideanSpace ℝ ι` (including
  the converse classification of all inner products by unique positive-definite matrices),
  weighted adjoint matrices `F⁻¹ * Aᵀ * H`, and the Kronecker formula `H ⊗ₖ F⁻¹` for the induced
  Frobenius inner product.
- Least-squares minimization, orthogonal-projection identities, kernel/range identities, adjoint
  commutation, and contravariant pullback commutation `(F^*)^+ = (F^+)^*` for the Moore–Penrose
  pseudoinverse with respect to induced Frobenius inner products.

## Source correspondence

- `\label{def:hom}`, `\label{eq:induced hom map}`: `homBasisElem`, `homBasis`, `vecEquivMatrix`,
  `homEuclideanEquiv`, `homPullback`, `homPullbackEuclidean`.
- `\label{lem:linear equivariance}`: `homPullback_comp_generalLinear`,
  `homPullback_comp_generalLinearGroup`, `homPullbackEuclidean_kronecker_comm`.
- `\label{eq:Fstar formula}`, `\label{lem:mixed product}`:
  `toMatrix_homPullback`, `homPullbackEuclidean_toEuclideanLin`, `kronecker_mul_kronecker`,
  `toEuclideanLin_kronecker_comp`.
- `\label{def:the transpose operator}`: `starEquiv`, `transposeViaStar`,
  `transposeViaStar_eq_adjoint`, `transposeViaStar_toEuclideanLin`.
- `\label{def:annihilator}`,
  `\label{cor:injective dual to surjective}`: `annihilator`,
  `range_homPullback_eq_annihilator_ker`, `ker_homPullback_eq_annihilator_range`,
  `surjective_homPullback_of_injective`, `injective_homPullback_of_surjective`.
- `\label{lem:orthogonal decomposition}`: `orthogonal_range_eq_ker_adjoint`,
  `orthogonal_ker_eq_range_adjoint`, `isCompl_range_ker_adjoint`, `isCompl_ker_range_adjoint`.
- `\label{def:induced inner product}`, `\label{prop:hom inner product}`: `frobeniusInner`,
  `HomFrobenius`, `weightedInner`, `weightedInnerProductCore`,
  `existsUnique_posDef_of_innerProductCore`, `WeightedEuclidean`, `weightedAdjointMatrix`,
  `weightedInner_toEuclideanLin_eq_weightedAdjointMatrix`,
  `trace_weightedAdjointMatrix_mul_eq_weightedInner_kronecker`.
- `\label{def:pseudoinverse}`,
  `\label{prop:starplus is plusstar}`: `isMoorePenroseInverse_iff_adjoint`,
  `comp_moorePenroseInverse_eq_starProjection`, `moorePenroseInverse_comp_eq_starProjection`,
  `norm_apply_moorePenroseInverse_sub_le`, `ker_moorePenroseInverse`, `range_moorePenroseInverse`,
  `homPullbackFrobenius`, `moorePenroseInverse_homPullback`,
  `moorePenroseInverse_homPullbackEuclidean`.
-/

public section

namespace Papers.arxiv_2205_09049

open Matrix InnerProductSpace
open scoped BigOperators Kronecker RealInnerProductSpace

/-! ### Spaces of Linear Maps, Bases, and Contravariant Pullback -/

section HomSpaces

/-- Elementary linear map `E_{ij} : V →ₗ[ℝ] W` associated to bases `bV` of `V` and `bW` of `W`,
sending `v` to `(bV.repr v j) • bW i`. -/
noncomputable def homBasisElem {ιV ιW V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (ij : ιW × ιV) : V →ₗ[ℝ] W where
  toFun v := bV.repr v ij.2 • bW ij.1
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

/-- Pointwise evaluation of `homBasisElem bV bW ij` on `v : V`. -/
@[simp]
theorem homBasisElem_apply {ιV ιW V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (ij : ιW × ιV) (v : V) :
    homBasisElem bV bW ij v = bV.repr v ij.2 • bW ij.1 := by rfl

/-- Definitional characterization of `homBasisElem`. -/
theorem homBasisElem_def {ιV ιW V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (ij : ιW × ιV) :
    (homBasisElem bV bW ij : V → W) = fun v ↦ bV.repr v ij.2 • bW ij.1 := by rfl

/-- Evaluation of `homBasisElem bV bW ij` on a basis vector `bV k`. -/
theorem homBasisElem_apply_basis {ιV ιW V W : Type*} [DecidableEq ιV]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (ij : ιW × ιV) (k : ιV) :
    homBasisElem bV bW ij (bV k) = if k = ij.2 then bW ij.1 else 0 := by
  simp [Finsupp.single_apply]

/-- Standard basis `(E_{ij})_{(i, j) : ιW × ιV}` of `V →ₗ[ℝ] W` induced by finite bases `bV` of `V`
and `bW` of `W`. -/
noncomputable def homBasis {ιV ιW V W : Type*} [Fintype ιV] [DecidableEq ιV]
    [Fintype ιW] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) :
    Module.Basis (ιW × ιV) ℝ (V →ₗ[ℝ] W) :=
  Module.Basis.ofRepr
    (((LinearMap.toMatrix bV bW).trans
      (LinearEquiv.curry ℝ ℝ ιW ιV).symm).trans
      (Finsupp.linearEquivFunOnFinite ℝ ℝ (ιW × ιV)).symm)

/-- Coordinate of `A : V →ₗ[ℝ] W` in `homBasis bV bW` at `(i, j)`. -/
@[simp]
theorem homBasis_repr_apply {ιV ιW V W : Type*} [Fintype ιV] [DecidableEq ιV]
    [Fintype ιW] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (A : V →ₗ[ℝ] W) (ij : ιW × ιV) :
    (homBasis bV bW).repr A ij = LinearMap.toMatrix bV bW A ij.1 ij.2 := by
  simp [homBasis]
  rfl

/-- Each basis element of `homBasis bV bW` coincides with `homBasisElem bV bW`. -/
@[simp]
theorem homBasis_apply {ιV ιW V W : Type*} [Fintype ιV] [DecidableEq ιV]
    [Fintype ιW] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W) (ij : ιW × ιV) :
    homBasis bV bW ij = homBasisElem bV bW ij := by
  classical
  apply (homBasis bV bW).repr.injective
  ext ⟨k, l⟩
  by_cases hl : l = ij.2 <;>
    simp [hl, LinearMap.toMatrix_apply, Finsupp.single_apply, Prod.ext_iff, eq_comm]

/-- Canonical linear equivalence between `EuclideanSpace ℝ (ιW × ιV)` (indexed in row-major order
`(i, j)`) and `Matrix ιW ιV ℝ`. -/
noncomputable def vecEquivMatrix (ιW ιV : Type*) :
    EuclideanSpace ℝ (ιW × ιV) ≃ₗ[ℝ] Matrix ιW ιV ℝ where
  toFun x := Matrix.of fun i j ↦ x (i, j)
  map_add' x y := by ext i j; simp
  map_smul' c x := by ext i j; simp
  invFun M := WithLp.toLp 2 fun ij ↦ M ij.1 ij.2
  left_inv x := by ext ij; rfl
  right_inv M := by ext i j; rfl

/-- Definitional expansion of `vecEquivMatrix`. -/
theorem vecEquivMatrix_def (ιW ιV : Type*) (x : EuclideanSpace ℝ (ιW × ιV)) :
    vecEquivMatrix ιW ιV x = Matrix.of fun i j ↦ x (i, j) := by rfl

/-- Entrywise evaluation of `vecEquivMatrix`. -/
@[simp]
theorem vecEquivMatrix_apply (ιW ιV : Type*) (x : EuclideanSpace ℝ (ιW × ιV))
    (i : ιW) (j : ιV) :
    vecEquivMatrix ιW ιV x i j = x (i, j) := by rfl

/-- Entrywise evaluation of `(vecEquivMatrix ιW ιV).symm`. -/
@[simp]
theorem vecEquivMatrix_symm_apply (ιW ιV : Type*) (M : Matrix ιW ιV ℝ) (ij : ιW × ιV) :
    (vecEquivMatrix ιW ιV).symm M ij = M ij.1 ij.2 := by rfl

/-- Canonical linear equivalence between `EuclideanSpace ℝ (ιW × ιV)` and
`EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιW` induced by standard Euclidean bases. -/
noncomputable def homEuclideanEquiv (ιV ιW : Type*) [Fintype ιV] [DecidableEq ιV] :
    EuclideanSpace ℝ (ιW × ιV) ≃ₗ[ℝ] (EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιW) :=
  (vecEquivMatrix ιW ιV).trans Matrix.toEuclideanLin

/-- Definitional expansion of `homEuclideanEquiv`. -/
theorem homEuclideanEquiv_def (ιV ιW : Type*) [Fintype ιV] [DecidableEq ιV] :
    homEuclideanEquiv ιV ιW = (vecEquivMatrix ιW ιV).trans Matrix.toEuclideanLin := by rfl

/-- Coordinate evaluation of `homEuclideanEquiv ιV ιW x v` at `i : ιW`. -/
@[simp]
theorem homEuclideanEquiv_apply (ιV ιW : Type*) [Fintype ιV] [DecidableEq ιV]
    (x : EuclideanSpace ℝ (ιW × ιV)) (v : EuclideanSpace ℝ ιV) (i : ιW) :
    homEuclideanEquiv ιV ιW x v i = ∑ j : ιV, x (i, j) * v j := by
  simp [homEuclideanEquiv_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

/-- Evaluation of `(homEuclideanEquiv ιV ιW).symm A` at `(i, j)`. -/
@[simp]
theorem homEuclideanEquiv_symm_apply (ιV ιW : Type*) [Fintype ιV] [DecidableEq ιV]
    (A : EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιW) (ij : ιW × ιV) :
    (homEuclideanEquiv ιV ιW).symm A ij = A (EuclideanSpace.single ij.2 1) ij.1 := by
  let M : Matrix ιW ιV ℝ := Matrix.toEuclideanLin.symm A
  have hM : A = M.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply A).symm
  rw [homEuclideanEquiv_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    vecEquivMatrix_symm_apply]
  change M ij.1 ij.2 = A (EuclideanSpace.single ij.2 1) ij.1
  rw [hM]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Contravariant pullback `F^* : (V →ₗ[ℝ] W) →ₗ[ℝ] (U →ₗ[ℝ] W)` induced by `F : U →ₗ[ℝ] V`,
sending `A` to `A ∘ₗ F`. -/
def homPullback {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) : (V →ₗ[ℝ] W) →ₗ[ℝ] (U →ₗ[ℝ] W) :=
  LinearMap.lcomp ℝ W F

/-- Definitional expansion of `homPullback`. -/
theorem homPullback_def {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) :
    homPullback (W := W) F = LinearMap.lcomp ℝ W F := by rfl

/-- Applying `homPullback F` to `A : V →ₗ[ℝ] W` yields `A ∘ₗ F`. -/
@[simp]
theorem homPullback_apply {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (A : V →ₗ[ℝ] W) :
    homPullback F A = A ∘ₗ F := by rfl

/-- Pointwise evaluation `(homPullback F A) u = A (F u)`. -/
theorem homPullback_apply_apply {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (A : V →ₗ[ℝ] W) (u : U) :
    homPullback F A u = A (F u) := by rfl

/-- Pullback along the identity linear map is the identity on `V →ₗ[ℝ] W`. -/
@[simp]
theorem homPullback_id (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] :
    homPullback (W := W) (LinearMap.id : V →ₗ[ℝ] V) = LinearMap.id := by
  ext A v; simp

/-- Pullback along a zero map is zero. -/
@[simp]
theorem homPullback_zero (U V W : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] :
    homPullback (W := W) (0 : U →ₗ[ℝ] V) = 0 := by
  ext A u; simp

/-- Contravariant functoriality `(F ∘ₗ G)^* = G^* ∘ₗ F^*`. -/
theorem homPullback_comp {T U V W : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (G : T →ₗ[ℝ] U) :
    homPullback (W := W) (F ∘ₗ G) = homPullback (W := W) G ∘ₗ homPullback (W := W) F := by
  ext A t; simp

/-- `GL(W)`-equivariance of `homPullback F`: post-composition by any linear equivalence
`H : W ≃ₗ[ℝ] W` commutes with `homPullback F`. -/
theorem homPullback_comp_generalLinear {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (H : W ≃ₗ[ℝ] W) (X : V →ₗ[ℝ] W) :
    homPullback F (H.toLinearMap ∘ₗ X) = H.toLinearMap ∘ₗ homPullback F X := by
  ext u; simp

/-- `GL(W)`-equivariance of `homPullback F` for `H : LinearMap.GeneralLinearGroup ℝ W`. -/
theorem homPullback_comp_generalLinearGroup {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (H : LinearMap.GeneralLinearGroup ℝ W) (X : V →ₗ[ℝ] W) :
    homPullback F ((H : W →ₗ[ℝ] W) ∘ₗ X) = (H : W →ₗ[ℝ] W) ∘ₗ homPullback F X := by
  ext u; simp

end HomSpaces

/-! ### Kronecker Products, Mixed Products, and Euclidean Pullback/Transpose -/

section KroneckerAndTranspose

/-- Mixed-product rule `(A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D)` for Kronecker products. -/
theorem kronecker_mul_kronecker {l m n p q r α : Type*} [Fintype m] [Fintype p]
    [CommSemiring α]
    (A : Matrix l m α) (B : Matrix n p α) (C : Matrix m q α) (D : Matrix p r α) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

/-- Composition of Euclidean linear maps of Kronecker products obeys the mixed-product law. -/
theorem toEuclideanLin_kronecker_comp {l m n p q r : Type*}
    [Fintype m] [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq m] [DecidableEq p] [DecidableEq q] [DecidableEq r]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) (C : Matrix m q ℝ) (D : Matrix p r ℝ) :
    (A ⊗ₖ B).toEuclideanLin ∘ₗ (C ⊗ₖ D).toEuclideanLin = ((A * C) ⊗ₖ (B * D)).toEuclideanLin := by
  rw [← Matrix.toLpLin_mul_same, kronecker_mul_kronecker]

/-- Matrix representation of `homPullback F` with respect to `homBasis bV bW` and `homBasis bU bW`
is `(1 : Matrix ιW ιW ℝ) ⊗ₖ (toMatrix bU bV F)ᵀ`. -/
theorem toMatrix_homPullback {ιU ιV ιW U V W : Type*}
    [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (bU : Module.Basis ιU ℝ U) (bV : Module.Basis ιV ℝ V) (bW : Module.Basis ιW ℝ W)
    (F : U →ₗ[ℝ] V) :
    LinearMap.toMatrix (homBasis bV bW) (homBasis bU bW) (homPullback (W := W) F) =
      (1 : Matrix ιW ιW ℝ) ⊗ₖ (LinearMap.toMatrix bU bV F)ᵀ := by
  ext ⟨i, k⟩ ⟨i', j⟩
  simp [LinearMap.toMatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Finsupp.single_apply, eq_comm]

/-- Euclidean coordinate realization of `homPullback F` on
`EuclideanSpace ℝ (ιW × ιV) →ₗ[ℝ] EuclideanSpace ℝ (ιW × ιU)`. -/
noncomputable def homPullbackEuclidean (ιW : Type*)
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV) :
    EuclideanSpace ℝ (ιW × ιV) →ₗ[ℝ] EuclideanSpace ℝ (ιW × ιU) :=
  (homEuclideanEquiv ιU ιW).symm.toLinearMap ∘ₗ
    homPullback (W := EuclideanSpace ℝ ιW) F ∘ₗ
    (homEuclideanEquiv ιV ιW).toLinearMap

/-- Definitional expansion of `homPullbackEuclidean`. -/
theorem homPullbackEuclidean_def (ιW : Type*)
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV) :
    homPullbackEuclidean ιW F =
      (homEuclideanEquiv ιU ιW).symm.toLinearMap ∘ₗ
        homPullback (W := EuclideanSpace ℝ ιW) F ∘ₗ
        (homEuclideanEquiv ιV ιW).toLinearMap := by rfl

/-- Applying `homEuclideanEquiv` to `homPullbackEuclidean ιW F x` yields
`homPullback F (homEuclideanEquiv ιV ιW x)`. -/
@[simp]
theorem homEuclideanEquiv_homPullbackEuclidean (ιW : Type*)
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV)
    (x : EuclideanSpace ℝ (ιW × ιV)) :
    homEuclideanEquiv ιU ιW (homPullbackEuclidean ιW F x) =
      homPullback F (homEuclideanEquiv ιV ιW x) := by
  simp [homPullbackEuclidean_def]

/-- Kronecker matrix formula for `homPullbackEuclidean`: if `F = M.toEuclideanLin`, then
`homPullbackEuclidean ιW F = ((1 : Matrix ιW ιW ℝ) ⊗ₖ Mᵀ).toEuclideanLin`. -/
theorem homPullbackEuclidean_toEuclideanLin (ιW : Type*) [Fintype ιW] [DecidableEq ιW]
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (M : Matrix ιV ιU ℝ) :
    homPullbackEuclidean ιW M.toEuclideanLin = ((1 : Matrix ιW ιW ℝ) ⊗ₖ Mᵀ).toEuclideanLin := by
  ext x ⟨i, k⟩
  have hsingle : M.toEuclideanLin (EuclideanSpace.single k 1) =
      WithLp.toLp 2 (fun j ↦ M j k) := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  simp only [homPullbackEuclidean_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    homEuclideanEquiv_symm_apply, homPullback_apply, hsingle, homEuclideanEquiv_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

/-- Coordinate evaluation of `homPullbackEuclidean ιW F x` at `(i, k)`. -/
theorem homPullbackEuclidean_apply (ιW : Type*)
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV)
    (x : EuclideanSpace ℝ (ιW × ιV)) (ik : ιW × ιU) :
    homPullbackEuclidean ιW F x ik =
      ∑ j : ιV, x (ik.1, j) * F (EuclideanSpace.single ik.2 1) j := by
  simp [homPullbackEuclidean_def]

/-- Contravariant functoriality of `homPullbackEuclidean`. -/
theorem homPullbackEuclidean_comp (ιW : Type*)
    {ιT ιU ιV : Type*} [Fintype ιT] [DecidableEq ιT]
    [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV)
    (G : EuclideanSpace ℝ ιT →ₗ[ℝ] EuclideanSpace ℝ ιU) :
    homPullbackEuclidean ιW (F ∘ₗ G) =
      homPullbackEuclidean ιW G ∘ₗ homPullbackEuclidean ιW F := by
  ext x ik
  simp [homPullbackEuclidean_def, homPullback_comp]

/-- Equivariance of `homPullbackEuclidean` with respect to any `Q : Matrix ιW ιW ℝ` acting via
`(Q ⊗ₖ 1)`. -/
theorem homPullbackEuclidean_kronecker_comm {ιU ιV ιW : Type*}
    [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV) (Q : Matrix ιW ιW ℝ) :
    homPullbackEuclidean ιW F ∘ₗ (Q ⊗ₖ (1 : Matrix ιV ιV ℝ)).toEuclideanLin =
      (Q ⊗ₖ (1 : Matrix ιU ιU ℝ)).toEuclideanLin ∘ₗ homPullbackEuclidean ιW F := by
  let M : Matrix ιV ιU ℝ := Matrix.toEuclideanLin.symm F
  have hF : F = M.toEuclideanLin := (Matrix.toEuclideanLin.apply_symm_apply F).symm
  rw [hF, homPullbackEuclidean_toEuclideanLin, toEuclideanLin_kronecker_comp,
    toEuclideanLin_kronecker_comp]
  simp

/-- Canonical Riesz/basis isomorphism `⋆ : EuclideanSpace ℝ ι ≃ₗ[ℝ] (EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)`
sending `v` to `x ↦ ⟪v, x⟫_ℝ`. -/
noncomputable def starEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] (EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toLinearEquiv.trans
    LinearMap.toContinuousLinearMap.symm

/-- Definitional expansion of `starEquiv`. -/
theorem starEquiv_def (ι : Type*) [Fintype ι] :
    starEquiv ι =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).toLinearEquiv.trans
        LinearMap.toContinuousLinearMap.symm := by rfl

/-- Evaluation of `starEquiv ι v` on `x` equals the standard inner product `⟪v, x⟫_ℝ`. -/
@[simp]
theorem starEquiv_apply (ι : Type*) [Fintype ι] (v x : EuclideanSpace ℝ ι) :
    starEquiv ι v x = ⟪v, x⟫_ℝ := by rfl

/-- Coordinate evaluation of `(starEquiv ι).symm φ` at `i : ι`. -/
@[simp]
theorem starEquiv_symm_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (i : ι) :
    (starEquiv ι).symm φ i = φ (EuclideanSpace.single i 1) := by
  have h := starEquiv_apply ι ((starEquiv ι).symm φ) (EuclideanSpace.single i 1)
  rw [LinearEquiv.apply_symm_apply] at h
  simpa [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply] using h.symm

/-- Transpose operator `F^T = ⋆⁻¹ ∘ₗ F^* ∘ₗ ⋆ : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV`
associated to `F : EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιU`. -/
noncomputable def transposeViaStar {ιV ιU : Type*} [Fintype ιV] [Fintype ιU]
    (F : EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιU) :
    EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV :=
  (starEquiv ιV).symm.toLinearMap ∘ₗ homPullback (W := ℝ) F ∘ₗ (starEquiv ιU).toLinearMap

/-- Definitional expansion of `transposeViaStar`. -/
theorem transposeViaStar_def {ιV ιU : Type*} [Fintype ιV] [Fintype ιU]
    (F : EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιU) :
    transposeViaStar F =
      (starEquiv ιV).symm.toLinearMap ∘ₗ
        homPullback (W := ℝ) F ∘ₗ (starEquiv ιU).toLinearMap := by rfl

/-- In the standard Euclidean inner product, `transposeViaStar F` coincides with `F.adjoint`. -/
@[simp]
theorem transposeViaStar_eq_adjoint {ιV ιU : Type*} [Fintype ιV] [Fintype ιU]
    (F : EuclideanSpace ℝ ιV →ₗ[ℝ] EuclideanSpace ℝ ιU) :
    transposeViaStar F = F.adjoint := by
  ext1 u
  apply ext_inner_right ℝ
  intro v
  calc
    ⟪transposeViaStar F u, v⟫_ℝ = starEquiv ιV (transposeViaStar F u) v := by simp
    _ = starEquiv ιU u (F v) := by simp [transposeViaStar_def]
    _ = ⟪u, F v⟫_ℝ := by simp
    _ = ⟪F v, u⟫_ℝ := real_inner_comm _ _
    _ = ⟪v, F.adjoint u⟫_ℝ := (LinearMap.adjoint_inner_right F v u).symm
    _ = ⟪F.adjoint u, v⟫_ℝ := real_inner_comm _ _

/-- The matrix of `transposeViaStar M.toEuclideanLin` is `Mᵀ`. -/
theorem transposeViaStar_toEuclideanLin {ιV ιU : Type*} [Fintype ιV] [DecidableEq ιV]
    [Fintype ιU] [DecidableEq ιU] (M : Matrix ιU ιV ℝ) :
    transposeViaStar M.toEuclideanLin = Mᵀ.toEuclideanLin := by
  ext1 u
  apply ext_inner_right ℝ
  intro v
  rw [transposeViaStar_eq_adjoint, LinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end KroneckerAndTranspose

/-! ### Subspace Annihilators and Kernel/Range of `homPullback` -/

section Annihilator

/-- Annihilator `S⁰ ⊆ (V →ₗ[ℝ] W)` of a submodule `S ≤ V`, consisting of all linear maps
`X : V →ₗ[ℝ] W` with `S ≤ LinearMap.ker X`. -/
def annihilator {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Submodule ℝ V) : Submodule ℝ (V →ₗ[ℝ] W) where
  carrier := {X : V →ₗ[ℝ] W | S ≤ LinearMap.ker X}
  add_mem' {X Y} hX hY v hv := by simp [LinearMap.mem_ker.mp (hX hv), LinearMap.mem_ker.mp (hY hv)]
  zero_mem' v _ := rfl
  smul_mem' c {X} hX v hv := by simp [LinearMap.mem_ker.mp (hX hv)]

/-- Definitional characterization of `annihilator` via its carrier set. -/
theorem annihilator_def {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : Submodule ℝ V) :
    (annihilator (W := W) S : Set (V →ₗ[ℝ] W)) = {X : V →ₗ[ℝ] W | S ≤ LinearMap.ker X} := by rfl

/-- Membership in `annihilator S` is equivalent to `S ≤ LinearMap.ker X`. -/
@[simp]
theorem mem_annihilator {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ V} {X : V →ₗ[ℝ] W} :
    X ∈ annihilator S ↔ S ≤ LinearMap.ker X := Iff.rfl

/-- Elementwise characterization of `X ∈ annihilator S`. -/
theorem mem_annihilator_iff_forall {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ V} {X : V →ₗ[ℝ] W} :
    X ∈ annihilator S ↔ ∀ v ∈ S, X v = 0 := Iff.rfl

/-- The annihilator of `⊥` is `⊤`. -/
@[simp]
theorem annihilator_bot (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] :
    annihilator (W := W) (⊥ : Submodule ℝ V) = ⊤ := by
  ext X; simp

/-- The annihilator of `⊤` is `⊥`. -/
@[simp]
theorem annihilator_top (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] :
    annihilator (W := W) (⊤ : Submodule ℝ V) = ⊥ := by
  ext X
  simp [LinearMap.ext_iff]

/-- Kernel of `homPullback F` equals the annihilator of `LinearMap.range F`. -/
theorem ker_homPullback_eq_annihilator_range {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) :
    LinearMap.ker (homPullback (W := W) F) = annihilator (LinearMap.range F) := by
  ext X
  simp only [LinearMap.mem_ker, homPullback_apply, mem_annihilator]
  constructor
  · rintro h _ ⟨u, rfl⟩
    simpa using LinearMap.congr_fun h u
  · intro h
    exact LinearMap.ext fun u ↦ LinearMap.mem_ker.mp (h ⟨u, rfl⟩)

/-- Image of `homPullback F` equals the annihilator of `LinearMap.ker F`. -/
theorem range_homPullback_eq_annihilator_ker {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) :
    LinearMap.range (homPullback (W := W) F) = annihilator (LinearMap.ker F) := by
  ext Y
  simp only [LinearMap.mem_range, homPullback_apply, mem_annihilator]
  constructor
  · rintro ⟨X, rfl⟩ u hu
    simp [LinearMap.mem_ker.mp hu]
  · intro hY
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range F).subtype
      (Submodule.ker_subtype _)
    let q : (U ⧸ LinearMap.ker F) →ₗ[ℝ] W := (LinearMap.ker F).liftQ Y hY
    refine ⟨q ∘ₗ F.quotKerEquivRange.symm.toLinearMap ∘ₗ p, ?_⟩
    ext u
    let fu : LinearMap.range F := ⟨F u, ⟨u, rfl⟩⟩
    have hsub : p (F u) = fu := LinearMap.congr_fun hp fu
    have hquot : F.quotKerEquivRange.symm fu = Submodule.Quotient.mk u := by
      apply F.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change q (F.quotKerEquivRange.symm (p (F u))) = Y u
    rw [hsub, hquot]
    rfl

/-- If `F : U →ₗ[ℝ] V` is injective, then `homPullback F` is surjective. -/
theorem surjective_homPullback_of_injective {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {F : U →ₗ[ℝ] V} (hF : Function.Injective F) :
    Function.Surjective (homPullback (W := W) F) := by
  rw [← LinearMap.range_eq_top, range_homPullback_eq_annihilator_ker,
    LinearMap.ker_eq_bot.mpr hF, annihilator_bot]

/-- If `F : U →ₗ[ℝ] V` is surjective, then `homPullback F` is injective. -/
theorem injective_homPullback_of_surjective {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {F : U →ₗ[ℝ] V} (hF : Function.Surjective F) :
    Function.Injective (homPullback (W := W) F) := by
  rw [← LinearMap.ker_eq_bot, ker_homPullback_eq_annihilator_range,
    LinearMap.range_eq_top.mpr hF, annihilator_top]

end Annihilator

/-! ### Adjoints and Orthogonal Decompositions -/

section OrthogonalDecomposition

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The orthogonal complement of `LinearMap.range F` is `LinearMap.ker F.adjoint`. -/
theorem orthogonal_range_eq_ker_adjoint (F : U →ₗ[ℝ] V) :
    (LinearMap.range F)ᗮ = LinearMap.ker F.adjoint := by
  ext v
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, LinearMap.mem_ker]
  constructor
  · intro h
    apply ext_inner_left ℝ
    intro u
    rw [LinearMap.adjoint_inner_right, inner_zero_right]
    exact h u
  · intro h u
    rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]

/-- The orthogonal complement of `LinearMap.ker F` is `LinearMap.range F.adjoint`. -/
theorem orthogonal_ker_eq_range_adjoint (F : U →ₗ[ℝ] V) :
    (LinearMap.ker F)ᗮ = LinearMap.range F.adjoint := by
  have h := orthogonal_range_eq_ker_adjoint F.adjoint
  rw [LinearMap.adjoint_adjoint] at h
  rw [← h, Submodule.orthogonal_orthogonal]

/-- Orthogonal decomposition `V = range F ⊕ ker F†` as complementary submodules. -/
theorem isCompl_range_ker_adjoint (F : U →ₗ[ℝ] V) :
    IsCompl (LinearMap.range F) (LinearMap.ker F.adjoint) := by
  rw [← orthogonal_range_eq_ker_adjoint]
  exact (LinearMap.range F).isCompl_orthogonal

/-- Orthogonal decomposition `U = ker F ⊕ range F†` as complementary submodules. -/
theorem isCompl_ker_range_adjoint (F : U →ₗ[ℝ] V) :
    IsCompl (LinearMap.ker F) (LinearMap.range F.adjoint) := by
  rw [← orthogonal_ker_eq_range_adjoint]
  exact (LinearMap.ker F).isCompl_orthogonal

/-- Kernel of `F ∘ₗ F.adjoint` equals `LinearMap.ker F.adjoint`. -/
theorem ker_comp_adjoint_self (F : U →ₗ[ℝ] V) :
    LinearMap.ker (F ∘ₗ F.adjoint) = LinearMap.ker F.adjoint := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : ⟪F.adjoint v, F.adjoint v⟫_ℝ = 0 := by
    rw [LinearMap.adjoint_inner_left, h, inner_zero_right]
  exact inner_self_eq_zero.mp h0

/-- Range of `F ∘ₗ F.adjoint` equals `LinearMap.range F`. -/
theorem range_comp_adjoint_self (F : U →ₗ[ℝ] V) :
    LinearMap.range (F ∘ₗ F.adjoint) = LinearMap.range F := by
  have hadj : (F ∘ₗ F.adjoint).adjoint = F ∘ₗ F.adjoint := by simp
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (F ∘ₗ F.adjoint)),
    ← Submodule.orthogonal_orthogonal (LinearMap.range F)]
  congr 1
  rw [orthogonal_range_eq_ker_adjoint, hadj, ker_comp_adjoint_self,
    ← orthogonal_range_eq_ker_adjoint]

end OrthogonalDecomposition

/-! ### Frobenius and Weighted Inner Products -/

section WeightedAndFrobenius

/-- Induced Frobenius inner product `⟨A, B⟩_Fr = trace (A† ∘ₗ B)` on `V →ₗ[ℝ] W` for
finite-dimensional real inner product spaces `V` and `W`. -/
noncomputable def frobeniusInner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : V →ₗ[ℝ] W) : ℝ :=
  LinearMap.trace ℝ V (A.adjoint ∘ₗ B)

/-- Definitional expansion of `frobeniusInner`. -/
theorem frobeniusInner_def {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : V →ₗ[ℝ] W) :
    frobeniusInner A B = LinearMap.trace ℝ V (A.adjoint ∘ₗ B) := by rfl

/-- Orthonormal-basis expansion `frobeniusInner A B = ∑ i, ⟪A (b i), B (b i)⟫_ℝ`. -/
theorem frobeniusInner_eq_sum_orthonormalBasis {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (b : OrthonormalBasis ι ℝ V) (A B : V →ₗ[ℝ] W) :
    frobeniusInner A B = ∑ i : ι, ⟪A (b i), B (b i)⟫_ℝ := by
  classical
  rw [frobeniusInner_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b.repr_apply_apply,
    LinearMap.adjoint_inner_right]

/-- `InnerProductSpace.Core` structure for the induced Frobenius inner product on `V →ₗ[ℝ] W`. -/
@[instance_reducible]
noncomputable def homFrobeniusCore (V W : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    InnerProductSpace.Core ℝ (V →ₗ[ℝ] W) where
  inner := frobeniusInner
  conj_inner_symm A B := by
    let b := stdOrthonormalBasis ℝ V
    simp only [starRingEnd_apply, star_trivial, frobeniusInner_eq_sum_orthonormalBasis b]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  re_inner_nonneg A := by
    let b := stdOrthonormalBasis ℝ V
    simp only [RCLike.re_to_real, frobeniusInner_eq_sum_orthonormalBasis b]
    exact Finset.sum_nonneg fun i _ ↦ real_inner_self_nonneg
  definite A hA := by
    let b := stdOrthonormalBasis ℝ V
    rw [frobeniusInner_eq_sum_orthonormalBasis b] at hA
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ real_inner_self_nonneg).mp hA
    exact b.toBasis.ext fun i ↦ by
      simpa using inner_self_eq_zero.mp (hzero i (Finset.mem_univ i))
  add_left A₁ A₂ B := by
    simp [frobeniusInner_def, LinearMap.add_comp]
  smul_left A B c := by
    simp [frobeniusInner_def, LinearMap.smul_comp]

/-- Type wrapper around `V →ₗ[ℝ] W` carrying the induced Frobenius inner product
`frobeniusInner`. -/
structure HomFrobenius (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] where
  /-- Underlying linear map in `V →ₗ[ℝ] W`. -/
  val : V →ₗ[ℝ] W

namespace HomFrobenius

section Algebraic

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

@[ext]
theorem ext {A B : HomFrobenius V W} (h : A.val = B.val) : A = B := by
  cases A; cases B; congr

instance instAddCommGroup : AddCommGroup (HomFrobenius V W) where
  zero := ⟨0⟩
  add A B := ⟨A.val + B.val⟩
  neg A := ⟨-A.val⟩
  sub A B := ⟨A.val - B.val⟩
  nsmul n A := ⟨n • A.val⟩
  zsmul n A := ⟨n • A.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ n A := ext (succ_nsmul A.val n)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n A := ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := ext (SubNegMonoid.zsmul_neg' n A.val)

instance instModule : Module ℝ (HomFrobenius V W) where
  smul c A := ⟨c • A.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem zero_val : (0 : HomFrobenius V W).val = 0 := by rfl
@[simp] theorem add_val (A B : HomFrobenius V W) : (A + B).val = A.val + B.val := by rfl
@[simp] theorem sub_val (A B : HomFrobenius V W) : (A - B).val = A.val - B.val := by rfl
@[simp] theorem neg_val (A : HomFrobenius V W) : (-A).val = -A.val := by rfl
@[simp] theorem smul_val (c : ℝ) (A : HomFrobenius V W) : (c • A).val = c • A.val := by rfl

variable (V W) in
/-- Canonical linear equivalence `(V →ₗ[ℝ] W) ≃ₗ[ℝ] HomFrobenius V W`. -/
def ofLinearMap : (V →ₗ[ℝ] W) ≃ₗ[ℝ] HomFrobenius V W where
  toFun A := ⟨A⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun A := A.val
  left_inv _ := rfl
  right_inv A := by cases A; rfl

@[simp] theorem ofLinearMap_val (A : V →ₗ[ℝ] W) : (ofLinearMap V W A).val = A := by rfl
@[simp] theorem ofLinearMap_symm_apply (A : HomFrobenius V W) :
    (ofLinearMap V W).symm A = A.val := by rfl

instance instFiniteDimensional [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    FiniteDimensional ℝ (HomFrobenius V W) :=
  Module.Finite.equiv (ofLinearMap V W)

end Algebraic

section Metric

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `InnerProductSpace.Core` structure underlying `HomFrobenius V W`. -/
@[instance_reducible]
noncomputable def frobeniusCore : InnerProductSpace.Core ℝ (HomFrobenius V W) where
  inner A B := frobeniusInner A.val B.val
  conj_inner_symm A B := (homFrobeniusCore V W).conj_inner_symm A.val B.val
  re_inner_nonneg A := (homFrobeniusCore V W).re_inner_nonneg A.val
  definite A hA := ext ((homFrobeniusCore V W).definite A.val hA)
  add_left A₁ A₂ B := (homFrobeniusCore V W).add_left A₁.val A₂.val B.val
  smul_left A B c := (homFrobeniusCore V W).smul_left A.val B.val c

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HomFrobenius V W) :=
  (frobeniusCore (V := V) (W := W)).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (HomFrobenius V W) :=
  InnerProductSpace.ofCore (frobeniusCore (V := V) (W := W)).toCore

@[simp]
theorem inner_eq_frobeniusInner (A B : HomFrobenius V W) :
    ⟪A, B⟫_ℝ = frobeniusInner A.val B.val := by rfl

end Metric

end HomFrobenius

/-- Weighted bilinear pairing `⟨x, y⟩_H = ⟪x, H.toEuclideanLin y⟫_ℝ` on `EuclideanSpace ℝ ι`. -/
noncomputable def weightedInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, H.toEuclideanLin y⟫_ℝ

/-- Definitional expansion of `weightedInner`. -/
theorem weightedInner_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner H x y = ⟪x, H.toEuclideanLin y⟫_ℝ := by rfl

/-- Pointwise evaluation of `weightedInner H x y`. -/
@[simp]
theorem weightedInner_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner H x y = ⟪x, H.toEuclideanLin y⟫_ℝ := by rfl

/-- With `H = 1`, `weightedInner 1` recovers the standard Euclidean inner product. -/
theorem weightedInner_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : EuclideanSpace ℝ ι) :
    weightedInner (1 : Matrix ι ι ℝ) x y = ⟪x, y⟫_ℝ := by
  simp

/-- Coordinate sum formula for `weightedInner H x y`. -/
theorem weightedInner_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner H x y = ∑ i : ι, ∑ j : ι, x i * H i j * y j := by
  rw [weightedInner_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dot-product form `weightedInner H x y = star x.ofLp ⬝ᵥ (H *ᵥ y.ofLp)`. -/
theorem weightedInner_eq_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner H x y = star x.ofLp ⬝ᵥ (H *ᵥ y.ofLp) := by
  rw [weightedInner_def]
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- When `H` is symmetric (`H.IsHermitian`), `weightedInner H` is symmetric. -/
theorem weightedInner_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    weightedInner H x y = weightedInner H y x := by
  have hT : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  rw [weightedInner_eq_sum, weightedInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : H j i = H i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
  rw [hij]
  ring

/-- Any positive-definite matrix `H` defines an inner product on `EuclideanSpace ℝ ι`. -/
@[instance_reducible]
noncomputable def weightedInnerProductCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    InnerProductSpace.Core ℝ (EuclideanSpace ℝ ι) where
  inner := weightedInner H
  conj_inner_symm x y := by
    simpa using weightedInner_symm hH.isHermitian y x
  re_inner_nonneg x := by
    rw [RCLike.re_to_real, weightedInner_eq_dotProduct_mulVec]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH.posSemidef).2 x.ofLp
  definite x hx := by
    rw [weightedInner_eq_dotProduct_mulVec] at hx
    by_contra hne
    have hne' : x.ofLp ≠ 0 := fun h0 ↦ hne ((WithLp.ofLp_eq_zero 2).mp h0)
    exact (ne_of_gt ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hne')) hx
  add_left x y z := by simp [inner_add_left]
  smul_left x y r := by simp [inner_smul_left]

/-- Every inner product on `EuclideanSpace ℝ ι` is equal to `weightedInner H` for a unique
positive-definite symmetric matrix `H : Matrix ι ι ℝ`. -/
theorem existsUnique_posDef_of_innerProductCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : InnerProductSpace.Core ℝ (EuclideanSpace ℝ ι)) :
    ∃! H : Matrix ι ι ℝ, H.PosDef ∧
      ∀ x y : EuclideanSpace ℝ ι, c.inner x y = weightedInner H x y := by
  let H : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ c.inner (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hsymm : ∀ x y, c.inner x y = c.inner y x := fun x y ↦ by
    simpa using c.conj_inner_symm y x
  have hadd_right : ∀ x y z, c.inner x (y + z) = c.inner x y + c.inner x z := fun x y z ↦ by
    rw [hsymm, c.add_left, hsymm y x, hsymm z x]
  have hsmul_left : ∀ (r : ℝ) x y, c.inner (r • x) y = r * c.inner x y := fun r x y ↦ by
    simpa using c.smul_left x y r
  have hsmul_right : ∀ (r : ℝ) x y, c.inner x (r • y) = r * c.inner x y := fun r x y ↦ by
    rw [hsymm, hsmul_left, hsymm]
  have hzero_left : ∀ y, c.inner 0 y = 0 := fun y ↦ by
    simpa using hsmul_left 0 0 y
  have hzero_right : ∀ x, c.inner x 0 = 0 := fun x ↦ by
    simpa using hsmul_right 0 x 0
  have hsum_left : ∀ (s : Finset ι) (f : ι → EuclideanSpace ℝ ι) y,
      c.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, c.inner (f i) y := by
    intro s f y
    induction s using Finset.induction_on with
    | empty => simp [hzero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, c.add_left, ih]
  have hsum_right : ∀ x (s : Finset ι) (f : ι → EuclideanSpace ℝ ι),
      c.inner x (∑ j ∈ s, f j) = ∑ j ∈ s, c.inner x (f j) := by
    intro x s f
    induction s using Finset.induction_on with
    | empty => simp [hzero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_right, ih]
  have hH_herm : H.IsHermitian := by
    ext i j
    simpa [H, Matrix.conjTranspose_apply] using hsymm _ _
  have hexpand : ∀ x : EuclideanSpace ℝ ι,
      x = ∑ i : ι, x i • EuclideanSpace.single i (1 : ℝ) := fun x ↦ by
    ext k
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hformula : ∀ x y : EuclideanSpace ℝ ι, c.inner x y = weightedInner H x y := by
    intro x y
    conv_lhs => rw [hexpand x, hexpand y]
    rw [hsum_left, weightedInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul_left, hsum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul_right]
    change x i * (y j * H i j) = x i * H i j * y j
    ring
  have hH_pos : H.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hH_herm, fun v hv ↦ ?_⟩
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg (WithLp.ofLp (p := 2)) h0)
    have hdot : star v ⬝ᵥ (H *ᵥ v) = c.inner x x := by
      rw [hformula x x, weightedInner_eq_dotProduct_mulVec]
    rw [hdot]
    exact lt_of_le_of_ne (by simpa using c.re_inner_nonneg x)
      (fun h0 ↦ hx (c.definite x h0.symm))
  have hsingle : ∀ (M : Matrix ι ι ℝ) (i j : ι),
      weightedInner M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = M i j := by
    intro M i j
    rw [weightedInner_eq_sum]
    simp [EuclideanSpace.single]
  refine ⟨H, ⟨hH_pos, hformula⟩, fun H' ⟨_, hH'⟩ ↦ ?_⟩
  ext i j
  have hij := (hH' (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm.trans
    (hformula (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  rwa [hsingle, hsingle] at hij

/-- Type wrapper around `EuclideanSpace ℝ ι` carrying the inner product `weightedInner H` when
`[Fact H.PosDef]` holds. -/
structure WeightedEuclidean (ι : Type*) (H : Matrix ι ι ℝ) where
  /-- Underlying vector in `EuclideanSpace ℝ ι`. -/
  val : EuclideanSpace ℝ ι

namespace WeightedEuclidean

variable {ι : Type*} {H : Matrix ι ι ℝ}

@[ext]
theorem ext {x y : WeightedEuclidean ι H} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instAddCommGroup : AddCommGroup (WeightedEuclidean ι H) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

instance instModule : Module ℝ (WeightedEuclidean ι H) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem zero_val : (0 : WeightedEuclidean ι H).val = 0 := by rfl
@[simp] theorem add_val (x y : WeightedEuclidean ι H) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem sub_val (x y : WeightedEuclidean ι H) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem neg_val (x : WeightedEuclidean ι H) : (-x).val = -x.val := by rfl
@[simp] theorem smul_val (c : ℝ) (x : WeightedEuclidean ι H) : (c • x).val = c • x.val := by rfl

/-- Canonical linear equivalence `EuclideanSpace ℝ ι ≃ₗ[ℝ] WeightedEuclidean ι H`. -/
def ofEuclidean (ι : Type*) (H : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] WeightedEuclidean ι H where
  toFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x.val
  left_inv _ := rfl
  right_inv x := by cases x; rfl

@[simp] theorem ofEuclidean_val (x : EuclideanSpace ℝ ι) :
    (ofEuclidean ι H x).val = x := by rfl

@[simp] theorem ofEuclidean_symm_apply (x : WeightedEuclidean ι H) :
    (ofEuclidean ι H).symm x = x.val := by rfl

instance instFiniteDimensional [Finite ι] : FiniteDimensional ℝ (WeightedEuclidean ι H) := by
  cases nonempty_fintype ι
  exact Module.Finite.equiv (ofEuclidean ι H)

/-- `InnerProductSpace.Core` instance underlying `WeightedEuclidean ι H`. -/
@[instance_reducible]
noncomputable def weightedCore [Fintype ι] [DecidableEq ι] [hH : Fact H.PosDef] :
    InnerProductSpace.Core ℝ (WeightedEuclidean ι H) where
  inner x y := weightedInner H x.val y.val
  conj_inner_symm x y := (weightedInnerProductCore hH.out).conj_inner_symm x.val y.val
  re_inner_nonneg x := (weightedInnerProductCore hH.out).re_inner_nonneg x.val
  definite x hx := ext ((weightedInnerProductCore hH.out).definite x.val hx)
  add_left x y z := (weightedInnerProductCore hH.out).add_left x.val y.val z.val
  smul_left x y r := (weightedInnerProductCore hH.out).smul_left x.val y.val r

noncomputable instance instNormedAddCommGroup [Fintype ι] [DecidableEq ι] [Fact H.PosDef] :
    NormedAddCommGroup (WeightedEuclidean ι H) :=
  (weightedCore (ι := ι) (H := H)).toNormedAddCommGroup

noncomputable instance instInnerProductSpace [Fintype ι] [DecidableEq ι] [Fact H.PosDef] :
    InnerProductSpace ℝ (WeightedEuclidean ι H) :=
  InnerProductSpace.ofCore (weightedCore (ι := ι) (H := H)).toCore

@[simp]
theorem inner_eq_weightedInner [Fintype ι] [DecidableEq ι] [Fact H.PosDef]
    (x y : WeightedEuclidean ι H) :
    ⟪x, y⟫_ℝ = weightedInner H x.val y.val := by rfl

end WeightedEuclidean

/-- Matrix `F⁻¹ * Aᵀ * H` representing the adjoint of `A : Matrix ιW ιV ℝ` with respect to
weighted inner products `weightedInner F` on `EuclideanSpace ℝ ιV` and `weightedInner H` on
`EuclideanSpace ℝ ιW`. -/
noncomputable def weightedAdjointMatrix {ιV ιW : Type*} [Fintype ιV] [DecidableEq ιV] [Fintype ιW]
    (F : Matrix ιV ιV ℝ) (H : Matrix ιW ιW ℝ) (A : Matrix ιW ιV ℝ) : Matrix ιV ιW ℝ :=
  F⁻¹ * Aᵀ * H

/-- Definitional expansion of `weightedAdjointMatrix`. -/
theorem weightedAdjointMatrix_def {ιV ιW : Type*} [Fintype ιV] [DecidableEq ιV] [Fintype ιW]
    (F : Matrix ιV ιV ℝ) (H : Matrix ιW ιW ℝ) (A : Matrix ιW ιV ℝ) :
    weightedAdjointMatrix F H A = F⁻¹ * Aᵀ * H := by rfl

/-- Adjoint identity `⟨A v, w⟩_H = ⟨v, (F⁻¹ Aᵀ H) w⟩_F` for positive-definite `F` and `H`. -/
theorem weightedInner_toEuclideanLin_eq_weightedAdjointMatrix {ιV ιW : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    {F : Matrix ιV ιV ℝ} {H : Matrix ιW ιW ℝ} (hF : F.PosDef)
    (A : Matrix ιW ιV ℝ) (v : EuclideanSpace ℝ ιV) (w : EuclideanSpace ℝ ιW) :
    weightedInner H (A.toEuclideanLin v) w =
      weightedInner F v ((weightedAdjointMatrix F H A).toEuclideanLin w) := by
  have hFinv : F * F⁻¹ = 1 :=
    Matrix.mul_nonsing_inv F ((Matrix.isUnit_iff_isUnit_det F).mp hF.isUnit)
  have hAdj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    rw [← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin]
  calc
    weightedInner H (A.toEuclideanLin v) w
        = ⟪A.toEuclideanLin v, H.toEuclideanLin w⟫_ℝ := by rfl
    _ = ⟪v, A.toEuclideanLin.adjoint (H.toEuclideanLin w)⟫_ℝ :=
        (LinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪v, (Aᵀ * H).toEuclideanLin w⟫_ℝ := by
        rw [hAdj, ← LinearMap.comp_apply, Matrix.toLpLin_mul_same]
    _ = ⟪v, (F * (F⁻¹ * Aᵀ * H)).toEuclideanLin w⟫_ℝ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hFinv, Matrix.one_mul]
    _ = weightedInner F v ((weightedAdjointMatrix F H A).toEuclideanLin w) := by
        rw [weightedAdjointMatrix_def, weightedInner_def, ← LinearMap.comp_apply,
          Matrix.toLpLin_mul_same]

/-- Uniqueness of the weighted adjoint matrix `F⁻¹ * Aᵀ * H`. -/
theorem eq_weightedAdjointMatrix_iff {ιV ιW : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    {F : Matrix ιV ιV ℝ} {H : Matrix ιW ιW ℝ} (hF : F.PosDef)
    (A : Matrix ιW ιV ℝ) (B : Matrix ιV ιW ℝ) :
    (∀ v w, weightedInner H (A.toEuclideanLin v) w = weightedInner F v (B.toEuclideanLin w)) ↔
      B = weightedAdjointMatrix F H A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedInner_toEuclideanLin_eq_weightedAdjointMatrix hF A⟩
  apply Matrix.toEuclideanLin.injective
  ext1 w
  have hd : ∀ v, weightedInner F v
      ((B.toEuclideanLin - (weightedAdjointMatrix F H A).toEuclideanLin) w) = 0 := fun v ↦ by
    rw [LinearMap.sub_apply, weightedInner_def, map_sub, inner_sub_right, ← weightedInner_def,
      ← weightedInner_def, ← h v w, weightedInner_toEuclideanLin_eq_weightedAdjointMatrix hF A v w,
      sub_self]
  have hself := hd ((B.toEuclideanLin - (weightedAdjointMatrix F H A).toEuclideanLin) w)
  have hzero := (weightedInnerProductCore hF).definite _ hself
  exact sub_eq_zero.mp hzero

/-- On `WeightedEuclidean`, `LinearMap.adjoint` is represented by `weightedAdjointMatrix F H A`. -/
theorem adjoint_weightedEuclidean_eq {ιV ιW : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    (F : Matrix ιV ιV ℝ) (H : Matrix ιW ιW ℝ) [hF : Fact F.PosDef] [Fact H.PosDef]
    (A : Matrix ιW ιV ℝ) :
    LinearMap.adjoint (𝕜 := ℝ)
        ((WeightedEuclidean.ofEuclidean ιW H).toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean ιV F).symm.toLinearMap) =
      (WeightedEuclidean.ofEuclidean ιV F).toLinearMap ∘ₗ
        (weightedAdjointMatrix F H A).toEuclideanLin ∘ₗ
        (WeightedEuclidean.ofEuclidean ιW H).symm.toLinearMap := by
  ext1 w
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right]
  exact weightedInner_toEuclideanLin_eq_weightedAdjointMatrix hF.out A v.val w.val

/-- The Frobenius inner product induced by `weightedInner F` on `V` and `weightedInner H` on `W`
equals `weightedInner (H ⊗ₖ F⁻¹)` on vectorized matrices:
`trace ((F⁻¹ * Aᵀ * H) * B) = weightedInner (H ⊗ₖ F⁻¹) (vec A) (vec B)`. -/
theorem trace_weightedAdjointMatrix_mul_eq_weightedInner_kronecker {ιV ιW : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    {F : Matrix ιV ιV ℝ} (hF : F.IsHermitian) (H : Matrix ιW ιW ℝ) (A B : Matrix ιW ιV ℝ) :
    (weightedAdjointMatrix F H A * B).trace =
      weightedInner (H ⊗ₖ F⁻¹) ((vecEquivMatrix ιW ιV).symm A)
        ((vecEquivMatrix ιW ιV).symm B) := by
  have hFinv_symm : (F⁻¹)ᵀ = F⁻¹ := by
    have hFT : Fᵀ = F := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hF.eq
    rw [Matrix.transpose_nonsing_inv, hFT]
  have hlhs : (weightedAdjointMatrix F H A * B).trace =
      ∑ i : ιW, ∑ j : ιV, ∑ i' : ιW, ∑ j' : ιV, A i j * H i i' * B i' j' * F⁻¹ j j' := by
    rw [weightedAdjointMatrix_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    trans ∑ j' : ιV, ∑ i' : ιW, ∑ i : ιW, ∑ j : ιV, F⁻¹ j' j * A i j * H i i' * B i' j'
    · refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    · rw [Finset.sum_comm]
      trans ∑ i' : ιW, ∑ i : ιW, ∑ j' : ιV, ∑ j : ιV, F⁻¹ j' j * A i j * H i i' * B i' j'
      · exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans ∑ i' : ιW, ∑ j : ιV, ∑ j' : ιV, F⁻¹ j' j * A i j * H i i' * B i' j'
      · exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' _ ↦
        Finset.sum_congr rfl fun j' _ ↦ ?_
      have hjj : F⁻¹ j' j = F⁻¹ j j' := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hFinv_symm j) j'
      rw [hjj]
      ring
  have hrhs : weightedInner (H ⊗ₖ F⁻¹) ((vecEquivMatrix ιW ιV).symm A)
        ((vecEquivMatrix ιW ιV).symm B) =
      ∑ i : ιW, ∑ j : ιV, ∑ i' : ιW, ∑ j' : ιV, A i j * H i i' * B i' j' * F⁻¹ j j' := by
    rw [weightedInner_eq_sum]
    simp only [Fintype.sum_prod_type, vecEquivMatrix_symm_apply, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Compatibility of `frobeniusInner` on `WeightedEuclidean ιV F →ₗ[ℝ] WeightedEuclidean ιW H`
with `weightedInner (H ⊗ₖ F⁻¹)`. -/
theorem frobeniusInner_weightedEuclidean_eq_weightedInner_kronecker {ιV ιW : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιW] [DecidableEq ιW]
    (F : Matrix ιV ιV ℝ) (H : Matrix ιW ιW ℝ) [hF : Fact F.PosDef] [Fact H.PosDef]
    (A B : Matrix ιW ιV ℝ) :
    frobeniusInner
        ((WeightedEuclidean.ofEuclidean ιW H).toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean ιV F).symm.toLinearMap)
        ((WeightedEuclidean.ofEuclidean ιW H).toLinearMap ∘ₗ B.toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean ιV F).symm.toLinearMap) =
      weightedInner (H ⊗ₖ F⁻¹) ((vecEquivMatrix ιW ιV).symm A)
        ((vecEquivMatrix ιW ιV).symm B) := by
  let bV : Module.Basis ιV ℝ (WeightedEuclidean ιV F) :=
    (PiLp.basisFun 2 ℝ ιV).map (WeightedEuclidean.ofEuclidean ιV F)
  rw [frobeniusInner_def, adjoint_weightedEuclidean_eq, LinearMap.trace_eq_matrix_trace ℝ bV,
    ← trace_weightedAdjointMatrix_mul_eq_weightedInner_kronecker hF.out.isHermitian H A B]
  have hcomp :
      ((WeightedEuclidean.ofEuclidean ιV F).toLinearMap ∘ₗ
          (weightedAdjointMatrix F H A).toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean ιW H).symm.toLinearMap) ∘ₗ
        ((WeightedEuclidean.ofEuclidean ιW H).toLinearMap ∘ₗ B.toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean ιV F).symm.toLinearMap) =
      (WeightedEuclidean.ofEuclidean ιV F).toLinearMap ∘ₗ
        (weightedAdjointMatrix F H A * B).toEuclideanLin ∘ₗ
        (WeightedEuclidean.ofEuclidean ιV F).symm.toLinearMap := by
    ext1 x
    apply WeightedEuclidean.ext
    simp
  rw [hcomp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [bV, Matrix.diag_apply, LinearMap.toMatrix_apply, PiLp.basisFun_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- If `F` and `H` are positive-definite, then `H ⊗ₖ F⁻¹` is positive-definite. -/
theorem posDef_kronecker_inv {ιV ιW : Type*} [Fintype ιV] [DecidableEq ιV] [Finite ιW]
    {F : Matrix ιV ιV ℝ} {H : Matrix ιW ιW ℝ}
    (hF : F.PosDef) (hH : H.PosDef) :
    (H ⊗ₖ F⁻¹).PosDef := by
  have _ : Fintype ιW := Fintype.ofFinite ιW
  exact hH.kronecker hF.inv

end WeightedAndFrobenius

/-! ### Moore–Penrose Pseudoinverse Properties and Contravariant Functoriality -/

section MoorePenrose

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Characterization of `LinearMap.IsMoorePenroseInverse` via `LinearMap.adjoint` on
finite-dimensional real inner product spaces. -/
theorem isMoorePenroseInverse_iff_adjoint (F : U →ₗ[ℝ] V) (G : V →ₗ[ℝ] U) :
    F.IsMoorePenroseInverse G ↔
      F ∘ₗ G ∘ₗ F = F ∧ G ∘ₗ F ∘ₗ G = G ∧
        (F ∘ₗ G).adjoint = F ∘ₗ G ∧ (G ∘ₗ F).adjoint = G ∘ₗ F := by
  refine ⟨fun h ↦ ⟨h.comp_comp_self, h.comp_comp_self', h.isSymmetric_comp.adjoint_eq,
      h.isSymmetric_comp'.adjoint_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ?_, ?_⟩⟩
  · intro x y; rw [← LinearMap.adjoint_inner_right, h3]
  · intro x y; rw [← LinearMap.adjoint_inner_right, h4]

/-- Moore–Penrose pseudoinverse of a diagonal Euclidean operator inverts nonzero diagonal entries
and leaves zero entries at zero. -/
theorem moorePenroseInverse_diagonal_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) :
    (Matrix.diagonal d).toEuclideanLin.moorePenroseInverse =
      (Matrix.diagonal fun i ↦ (d i)⁻¹).toEuclideanLin := by
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  apply Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hd : d i = 0 <;> simp [hd]
    · simp [Matrix.diagonal_mul_diagonal, hij]
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hd : d i = 0 <;> simp [hd]
    · simp [Matrix.diagonal_mul_diagonal, hij]
  · rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_diagonal _
  · rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.isHermitian_diagonal _

/-- `F ∘ₗ F.moorePenroseInverse` is orthogonal projection onto `LinearMap.range F`. -/
theorem comp_moorePenroseInverse_eq_starProjection (F : U →ₗ[ℝ] V) :
    F ∘ₗ F.moorePenroseInverse = (LinearMap.range F).starProjection.toLinearMap := by
  have hMP := F.isMoorePenroseInverse_moorePenroseInverse
  ext1 v
  symm
  change (LinearMap.range F).starProjection v = F (F.moorePenroseInverse v)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨F.moorePenroseInverse v, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  rw [inner_sub_left, sub_eq_zero]
  have hsymm := hMP.isSymmetric_comp v (F u)
  simpa [LinearMap.comp_apply, hMP.apply_apply_apply u] using hsymm.symm

/-- `F.moorePenroseInverse ∘ₗ F` is orthogonal projection onto `LinearMap.range F.adjoint`. -/
theorem moorePenroseInverse_comp_eq_starProjection (F : U →ₗ[ℝ] V) :
    F.moorePenroseInverse ∘ₗ F = (LinearMap.range F.adjoint).starProjection.toLinearMap := by
  have h := comp_moorePenroseInverse_eq_starProjection F.adjoint
  rw [LinearMap.moorePenroseInverse_adjoint, ← LinearMap.adjoint_comp,
    F.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'.adjoint_eq] at h
  exact h

/-- Squared least-squares optimality: `u = F.moorePenroseInverse v` minimizes `‖F u - v‖ ^ 2` over
all `u : U`, with exact Pythagorean remainder `‖F u - F (F⁺ v)‖ ^ 2`. -/
theorem norm_sq_sub_eq_add_moorePenroseInverse (F : U →ₗ[ℝ] V) (v : V) (u : U) :
    ‖F u - v‖ ^ 2 =
      ‖F u - F (F.moorePenroseInverse v)‖ ^ 2 + ‖F (F.moorePenroseInverse v) - v‖ ^ 2 := by
  have hproj : F (F.moorePenroseInverse v) = (LinearMap.range F).starProjection v := by
    simpa using LinearMap.congr_fun (comp_moorePenroseInverse_eq_starProjection F) v
  have horth : ⟪F u - F (F.moorePenroseInverse v), F (F.moorePenroseInverse v) - v⟫_ℝ = 0 := by
    have hmem : F u - F (F.moorePenroseInverse v) ∈ LinearMap.range F :=
      Submodule.sub_mem _ ⟨u, rfl⟩ ⟨F.moorePenroseInverse v, rfl⟩
    have hperp : v - (LinearMap.range F).starProjection v ∈ (LinearMap.range F)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal v
    have h0 : ⟪F u - F (F.moorePenroseInverse v),
        v - (LinearMap.range F).starProjection v⟫_ℝ = 0 := hperp _ hmem
    rw [hproj] at h0 ⊢
    rw [← neg_sub v, inner_neg_right, h0, neg_zero]
  have hsplit : F u - v = (F u - F (F.moorePenroseInverse v)) + (F (F.moorePenroseInverse v) - v) :=
    by abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Least-squares minimization: `‖F (F.moorePenroseInverse v) - v‖ ≤ ‖F u - v‖` for all `u : U`. -/
theorem norm_apply_moorePenroseInverse_sub_le (F : U →ₗ[ℝ] V) (v : V) (u : U) :
    ‖F (F.moorePenroseInverse v) - v‖ ≤ ‖F u - v‖ := by
  have hsq : ‖F (F.moorePenroseInverse v) - v‖ * ‖F (F.moorePenroseInverse v) - v‖ ≤
      ‖F u - v‖ * ‖F u - v‖ := by
    simp only [← sq]
    rw [norm_sq_sub_eq_add_moorePenroseInverse F v u]
    linarith [sq_nonneg ‖F u - F (F.moorePenroseInverse v)‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- Kernel of `F.moorePenroseInverse` equals `LinearMap.ker F.adjoint`. -/
theorem ker_moorePenroseInverse (F : U →ₗ[ℝ] V) :
    LinearMap.ker F.moorePenroseInverse = LinearMap.ker F.adjoint := by
  have hMP := F.isMoorePenroseInverse_moorePenroseInverse
  rw [← orthogonal_range_eq_ker_adjoint]
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have hproj : (LinearMap.range F).starProjection v = 0 := by
      have h := LinearMap.congr_fun (comp_moorePenroseInverse_eq_starProjection F) v
      simpa [hv] using h.symm
    exact (Submodule.starProjection_apply_eq_zero_iff (LinearMap.range F)).mp hproj
  · intro hv
    have hproj : F (F.moorePenroseInverse v) = 0 := by
      have h := LinearMap.congr_fun (comp_moorePenroseInverse_eq_starProjection F) v
      have hz := (Submodule.starProjection_apply_eq_zero_iff (LinearMap.range F)).mpr hv
      simpa [hz] using h
    calc
      F.moorePenroseInverse v = F.moorePenroseInverse (F (F.moorePenroseInverse v)) :=
        (hMP.apply_apply_apply' v).symm
      _ = 0 := by simp [hproj]

/-- Range of `F.moorePenroseInverse` equals `LinearMap.range F.adjoint`. -/
theorem range_moorePenroseInverse (F : U →ₗ[ℝ] V) :
    LinearMap.range F.moorePenroseInverse = LinearMap.range F.adjoint := by
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range F.moorePenroseInverse),
    ← Submodule.orthogonal_orthogonal (LinearMap.range F.adjoint)]
  congr 1
  rw [orthogonal_range_eq_ker_adjoint, ← LinearMap.moorePenroseInverse_adjoint,
    ker_moorePenroseInverse, LinearMap.adjoint_adjoint,
    ← orthogonal_ker_eq_range_adjoint, Submodule.orthogonal_orthogonal]

private theorem frobeniusInner_homPullback_of_isSymmetric {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {P : E →ₗ[ℝ] E} (hP : P.IsSymmetric) (A B : E →ₗ[ℝ] W) :
    frobeniusInner (homPullback P A) B = frobeniusInner A (homPullback P B) := by
  rw [frobeniusInner_def, frobeniusInner_def, homPullback_apply, homPullback_apply,
    LinearMap.adjoint_comp, hP.adjoint_eq, LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (A.adjoint ∘ₗ B) P, LinearMap.comp_assoc]

end MoorePenrose

/-- Contravariant pullback `F^* : HomFrobenius V W →ₗ[ℝ] HomFrobenius U W` on Frobenius-normed
Hom spaces. -/
def homPullbackFrobenius {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) : HomFrobenius V W →ₗ[ℝ] HomFrobenius U W :=
  (HomFrobenius.ofLinearMap U W).toLinearMap ∘ₗ
    homPullback (W := W) F ∘ₗ (HomFrobenius.ofLinearMap V W).symm.toLinearMap

/-- Definitional expansion of `homPullbackFrobenius`. -/
theorem homPullbackFrobenius_def {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) :
    homPullbackFrobenius (W := W) F =
      (HomFrobenius.ofLinearMap U W).toLinearMap ∘ₗ
        homPullback (W := W) F ∘ₗ (HomFrobenius.ofLinearMap V W).symm.toLinearMap := by rfl

/-- Underlying linear map of `homPullbackFrobenius F A` is `homPullback F A.val`. -/
@[simp]
theorem homPullbackFrobenius_val {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (A : HomFrobenius V W) :
    (homPullbackFrobenius (W := W) F A).val = homPullback F A.val := by rfl

/-- Contravariant functoriality of `homPullbackFrobenius`. -/
theorem homPullbackFrobenius_comp {T U V W : Type*}
    [AddCommGroup T] [Module ℝ T] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (F : U →ₗ[ℝ] V) (G : T →ₗ[ℝ] U) :
    homPullbackFrobenius (W := W) (F ∘ₗ G) =
      homPullbackFrobenius (W := W) G ∘ₗ homPullbackFrobenius (W := W) F := by
  ext1 A
  apply HomFrobenius.ext
  simp [homPullback_comp]

/-- Contravariant functoriality of the Moore–Penrose pseudoinverse (`(F^*)^+ = (F^+)^*`): when
`HomFrobenius U W` and `HomFrobenius V W` carry their induced Frobenius inner products, the
Moore–Penrose pseudoinverse of `homPullbackFrobenius F` equals
`homPullbackFrobenius F.moorePenroseInverse`. -/
theorem moorePenroseInverse_homPullback {U V W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (F : U →ₗ[ℝ] V) :
    (homPullbackFrobenius (W := W) F).moorePenroseInverse =
      homPullbackFrobenius (W := W) F.moorePenroseInverse := by
  have hMP := F.isMoorePenroseInverse_moorePenroseInverse
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← homPullbackFrobenius_comp, ← homPullbackFrobenius_comp,
      LinearMap.comp_assoc, hMP.comp_comp_self]
  · rw [← homPullbackFrobenius_comp, ← homPullbackFrobenius_comp,
      LinearMap.comp_assoc, hMP.comp_comp_self']
  · rw [← homPullbackFrobenius_comp]
    intro A B
    exact frobeniusInner_homPullback_of_isSymmetric hMP.isSymmetric_comp' A.val B.val
  · rw [← homPullbackFrobenius_comp]
    intro A B
    exact frobeniusInner_homPullback_of_isSymmetric hMP.isSymmetric_comp A.val B.val

/-- Euclidean coordinate form of `(F^*)^+ = (F^+)^*`:
`(homPullbackEuclidean ιW F).moorePenroseInverse =
  homPullbackEuclidean ιW F.moorePenroseInverse`. -/
theorem moorePenroseInverse_homPullbackEuclidean (ιW : Type*) [Fintype ιW]
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV) :
    (homPullbackEuclidean ιW F).moorePenroseInverse =
      homPullbackEuclidean ιW F.moorePenroseInverse := by
  classical
  have hMP := F.isMoorePenroseInverse_moorePenroseInverse
  let M_P : Matrix ιU ιU ℝ := Matrix.toEuclideanLin.symm (F.moorePenroseInverse ∘ₗ F)
  let M_Q : Matrix ιV ιV ℝ := Matrix.toEuclideanLin.symm (F ∘ₗ F.moorePenroseInverse)
  have hP_herm : M_P.IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact hMP.isSymmetric_comp'
  have hQ_herm : M_Q.IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    exact hMP.isSymmetric_comp
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← homPullbackEuclidean_comp, ← homPullbackEuclidean_comp,
      LinearMap.comp_assoc, hMP.comp_comp_self]
  · rw [← homPullbackEuclidean_comp, ← homPullbackEuclidean_comp,
      LinearMap.comp_assoc, hMP.comp_comp_self']
  · rw [← homPullbackEuclidean_comp]
    have hMP_eq : F.moorePenroseInverse ∘ₗ F = M_P.toEuclideanLin :=
      (Matrix.toEuclideanLin.apply_symm_apply _).symm
    have hPT : M_Pᵀ = M_P := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP_herm.eq
    rw [hMP_eq, homPullbackEuclidean_toEuclideanLin, hPT]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP_herm.eq]
  · rw [← homPullbackEuclidean_comp]
    have hMQ_eq : F ∘ₗ F.moorePenroseInverse = M_Q.toEuclideanLin :=
      (Matrix.toEuclideanLin.apply_symm_apply _).symm
    have hQT : M_Qᵀ = M_Q := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hQ_herm.eq
    rw [hMQ_eq, homPullbackEuclidean_toEuclideanLin, hQT]
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ_herm.eq]

end Papers.arxiv_2205_09049
