module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2204_03893.GalerkinMethod
public import Papers.arxiv_2204_03893.KhatriRaoVec

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Classical and Loop-Free Finite Element Matrix Assembly

Formalization in Lean 4 under standard Lean axioms of finite element local-to-global scatter
assembly, affine reference-element pullbacks, polynomial quadrature exactness, classical loop-based
assembly (Algorithm 1), and loop-free Khatri–Rao matrix assembly (Algorithm 2) from Yannis Voet,
*On the fast assemblage of finite element matrices with application to nonlinear heat transfer
problems* (`arXiv:2204.03893v2`, Sections 3, 4, and 6.1–6.2).

## Main declarations

- **Global scatter-assembly and element support reduction (Section 3, Steps 1–2, Section 6.2)**:
  - `dofRestriction`, `assembleGlobal`,
    `assembleGlobal_eq_sum_restriction`, `assembleGlobal_isSymm`,
    `assembleGlobal_posSemidef`, `assembleGlobal_mulVec`.
  - `exactLocalMassMatrix`, `basisJacobian`,
    `basisJacobian_mul_transpose_apply`,
    `exactLocalConductivityMatrix`, `globalMassMatrix_eq_sum_elem`,
    `globalConductivityMatrix_eq_sum_elem`,
    `globalMassMatrix_eq_assembleGlobal`,
    `globalConductivityMatrix_eq_assembleGlobal`.
- **Affine reference-element pullback and basis Jacobian chain rule (Section 3, Step 3)**:
  - `affineElemLin`, `affineElemMap`,
    `triangleEdgeMatrix`, `elemMetricMatrix`,
    `elemMetricMatrix_isSymm`,
    `elemMetricMatrix_eq_inv_mul_inv_transpose`.
  - `hasFDerivAt_affineElemMap`, `affineElemMap_injective`,
    `isOpen_image_affineElemMap`, `measurableSet_image_affineElemMap`,
    `basisJacobian_comp_affineElemMap`,
    `basisJacobian_affineElemMap_eq_mul_inv`,
    `integral_image_affineElemMap`,
    `exactLocalMassMatrix_affineElemMap`,
    `exactLocalConductivityMatrix_affineElemMap`.
- **Quadrature local matrices, polynomial exactness, Algorithm 1, and Algorithm 2 (Sections 3–4)**:
  - `quadLocalMassMatrix`, `quadLocalConductivityMatrix`,
    `hasFDerivAt_mvPolynomial_eval`, `totalDegree_pderiv_le`,
    `exists_mvPolynomial_massIntegrand`,
    `quadLocalMassMatrix_eq_exactLocalMassMatrix_of_poly_exact`,
    `exists_mvPolynomial_condIntegrand`,
    `quadLocalConductivityMatrix_eq_exactLocalConductivityMatrix_of_poly_exact`.
  - `scatterAdd`, `classicalElemLoop`,
    `classicalAssemblage`, `classicalAssemblage_eq_assembleGlobal`.
  - `refBasisEvalMatrix`, `massQuadBasisMatrix`,
    `condQuadBasisMatrix`, `elemAbsDetVec`,
    `elemMetricStack`, `coeffSampleMatrix`,
    `quadWeightMatrix`, `alternativeMassCols`,
    `alternativeCondCols`, `alternativeAssemblage`.
  - `alternativeMassCols_eq_colStack`,
    `col_alternativeMassCols_eq_vec_quadLocalMassMatrix`,
    `alternativeCondCols_eq_colStack`,
    `col_alternativeCondCols_eq_vec_quadLocalConductivityMatrix`,
    `alternativeAssemblage_eq_classicalAssemblage`,
    `alternativeAssemblage_eq_globalMatrices_of_const_exact`.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`:
- Section 3 (Eqs. (9), (10), and (12), Algorithm 1, lines 103–201).
- Section 4 (Eq. (13), Algorithm 2, lines 203–289).
- Section 6.1–6.2 (polynomial quadrature exactness line 408 and
  matrix-free operator evaluation line 629).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open Function MeasureTheory
open scoped Kronecker Matrix

/-! ### 1. Global Scatter-Assembly and Element Support Reduction -/

/-- Boolean local-to-global degree-of-freedom restriction matrix `R_e : Matrix loc I R`. -/
def dofRestriction (R : Type*) [Zero R] [One R] {loc I : Type*} [DecidableEq I]
    (ι_e : loc → I) : Matrix loc I R := Matrix.of fun p i ↦ if ι_e p = i then 1 else 0

/-- Definitional unfolding of `dofRestriction`. -/
theorem dofRestriction_def (R : Type*) [Zero R] [One R] {loc I : Type*} [DecidableEq I]
    (ι_e : loc → I) :
    dofRestriction R ι_e = Matrix.of fun p i ↦ if ι_e p = i then 1 else 0 := by rfl

/-- Entrywise evaluation of `dofRestriction`. -/
@[simp, grind =] theorem dofRestriction_apply (R : Type*) [Zero R] [One R] {loc I : Type*}
    [DecidableEq I] (ι_e : loc → I) (p : loc) (i : I) :
    dofRestriction R ι_e p i = if ι_e p = i then 1 else 0 := by rfl

/-- Applying `dofRestriction R ι_e` to a global nodal vector `u : I → R` extracts `u ∘ ι_e`. -/
@[simp] theorem dofRestriction_mulVec {R loc I : Type*} [Semiring R] [Fintype I] [DecidableEq I]
    (ι_e : loc → I) (u : I → R) : dofRestriction R ι_e *ᵥ u = u ∘ ι_e := by
  ext p; simp [Matrix.mulVec, dotProduct]

/-- Global scatter-assembly of element matrices `L : elem → Matrix loc loc R` along
local-to-global connectivity maps `ι : elem → loc → I`. -/
def assembleGlobal {I loc elem R : Type*} [DecidableEq I] [Fintype elem] [Fintype loc]
    [AddCommMonoid R] (ι : elem → loc → I) (L : elem → Matrix loc loc R) : Matrix I I R :=
  Matrix.of fun i j ↦ ∑ e : elem, ∑ p ∈ Finset.univ.filter (fun p ↦ ι e p = i),
    ∑ q ∈ Finset.univ.filter (fun q ↦ ι e q = j), L e p q

section AssembleGlobalAlgebra
variable {I loc elem R : Type*} [DecidableEq I] [Fintype elem] [Fintype loc]

/-- Definitional unfolding of `assembleGlobal`. -/
theorem assembleGlobal_def [AddCommMonoid R] (ι : elem → loc → I)
    (L : elem → Matrix loc loc R) : assembleGlobal ι L = Matrix.of fun i j ↦
      ∑ e : elem, ∑ p ∈ Finset.univ.filter (fun p ↦ ι e p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ ι e q = j), L e p q := by rfl

/-- Entrywise evaluation of `assembleGlobal`. -/
@[simp, grind =] theorem assembleGlobal_apply [AddCommMonoid R] (ι : elem → loc → I)
    (L : elem → Matrix loc loc R) (i j : I) : assembleGlobal ι L i j =
      ∑ e : elem, ∑ p ∈ Finset.univ.filter (fun p ↦ ι e p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ ι e q = j), L e p q := by rfl

/-- Additivity of `assembleGlobal` in the element matrix family. -/
theorem assembleGlobal_add [AddCommMonoid R] (ι : elem → loc → I)
    (L₁ L₂ : elem → Matrix loc loc R) :
    assembleGlobal ι (L₁ + L₂) = assembleGlobal ι L₁ + assembleGlobal ι L₂ := by
  ext i j; simp [Finset.sum_add_distrib]

/-- Scalar homogeneity of `assembleGlobal`. -/
theorem assembleGlobal_smul {S : Type*} [AddCommMonoid R] [DistribSMul S R]
    (ι : elem → loc → I) (c : S) (L : elem → Matrix loc loc R) :
    assembleGlobal ι (c • L) = c • assembleGlobal ι L := by
  ext i j; simp [Finset.smul_sum]

/-- Algebraic congruence representation `assembleGlobal ι L = ∑ e, R_eᵀ * L_e * R_e`. -/
theorem assembleGlobal_eq_sum_restriction [Semiring R] (ι : elem → loc → I)
    (L : elem → Matrix loc loc R) : assembleGlobal ι L =
      ∑ e : elem, (dofRestriction R (ι e))ᵀ * L e * dofRestriction R (ι e) := by
  ext i j; simp only [assembleGlobal_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, dofRestriction_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_filter]; simp_rw [Finset.sum_filter, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ι e p = i
  · simp only [hp, ↓reduceIte, one_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : ι e q = j <;> simp [hq]
  · simp [hp]

/-- Global scatter-assembly preserves matrix symmetry. -/
theorem assembleGlobal_isSymm [AddCommMonoid R] (ι : elem → loc → I)
    {L : elem → Matrix loc loc R} (hL : ∀ e, (L e).IsSymm) : (assembleGlobal ι L).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_; simp only [assembleGlobal_apply]
  exact Finset.sum_congr rfl fun e _ ↦
    (Finset.sum_comm (s := Finset.univ.filter (fun p ↦ ι e p = j))
      (t := Finset.univ.filter (fun q ↦ ι e q = i))
      (f := fun p q ↦ (L e : loc → loc → R) p q)).trans
      (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ((hL e).apply p q).symm)

/-- Global scatter-assembly preserves positive semidefiniteness of real local element matrices. -/
theorem assembleGlobal_posSemidef (ι : elem → loc → I) {L : elem → Matrix loc loc ℝ}
    (hL : ∀ e, (L e).PosSemidef) : (assembleGlobal ι L).PosSemidef := by
  rw [assembleGlobal_eq_sum_restriction]
  refine Matrix.posSemidef_sum Finset.univ fun e _ ↦ ?_
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul (dofRestriction ℝ (ι e)) (hL e).1, fun w ↦ ?_⟩
  let v : loc → ℝ := fun p ↦ w.sum fun i wi ↦ wi * dofRestriction ℝ (ι e) p i
  have hform : (w.sum fun i wi ↦ w.sum fun j wj ↦
      star wi * ((dofRestriction ℝ (ι e))ᵀ * L e * dofRestriction ℝ (ι e)) i j * wj) =
      star v ⬝ᵥ (L e *ᵥ v) := by
    simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, v,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    calc (∑ i ∈ w.support, ∑ j ∈ w.support, ∑ q : loc, ∑ p : loc,
          w i * (dofRestriction ℝ (ι e) p i * L e p q * dofRestriction ℝ (ι e) q j) * w j)
        = ∑ i ∈ w.support, ∑ q : loc, ∑ p : loc, ∑ j ∈ w.support,
            w i * (dofRestriction ℝ (ι e) p i * L e p q * dofRestriction ℝ (ι e) q j) * w j :=
          Finset.sum_congr rfl fun i _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm)
      _ = ∑ q : loc, ∑ p : loc, ∑ i ∈ w.support, ∑ j ∈ w.support,
            w i * (dofRestriction ℝ (ι e) p i * L e p q * dofRestriction ℝ (ι e) q j) * w j :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm)
      _ = ∑ p : loc, ∑ q : loc, ∑ j ∈ w.support, ∑ i ∈ w.support, w i * dofRestriction ℝ (ι e) p i *
            (L e p q * (w j * dofRestriction ℝ (ι e) q j)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hform]; exact (hL e).dotProduct_mulVec_nonneg v

/-- Matrix-free action of an assembled global matrix on a nodal vector `u : I → R`. -/
theorem assembleGlobal_mulVec [Fintype I] [Semiring R] (ι : elem → loc → I)
    (L : elem → Matrix loc loc R) (u : I → R) : assembleGlobal ι L *ᵥ u =
      ∑ e : elem, (dofRestriction R (ι e))ᵀ *ᵥ (L e *ᵥ (u ∘ ι e)) := by
  rw [assembleGlobal_eq_sum_restriction, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dofRestriction_mulVec]

end AssembleGlobalAlgebra

/-- Exact element mass matrix `(M_e)_{p,q} = ∫_{T_e} m(x) φ_{ι_e(q)}(x) φ_{ι_e(p)}(x) dx`. -/
noncomputable def exactLocalMassMatrix {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) : Matrix loc loc ℝ :=
  Matrix.of fun p q ↦ ∫ x in T e, m x * φ (ι e q) x * φ (ι e p) x

/-- Definitional unfolding of `exactLocalMassMatrix`. -/
theorem exactLocalMassMatrix_def {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) :
    exactLocalMassMatrix T m φ ι e =
      Matrix.of fun p q ↦ ∫ x in T e, m x * φ (ι e q) x * φ (ι e p) x := by rfl

/-- Entrywise evaluation of `exactLocalMassMatrix`. -/
@[simp, grind =] theorem exactLocalMassMatrix_apply {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) (p q : loc) :
    exactLocalMassMatrix T m φ ι e p q = ∫ x in T e, m x * φ (ι e q) x * φ (ι e p) x := by rfl

/-- Symmetry of `exactLocalMassMatrix`. -/
theorem exactLocalMassMatrix_isSymm {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) :
    (exactLocalMassMatrix T m φ ι e).IsSymm :=
  Matrix.IsSymm.ext fun p q ↦ by simp only [exactLocalMassMatrix_apply]; congr 1; ext x; ring

/-- Basis Jacobian matrix `J_ψ(x) : Matrix loc (Fin d) ℝ` whose `p`-th row is `∇ψ_p(x)`. -/
noncomputable def basisJacobian {loc : Type*} {d : ℕ}
    (ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix loc (Fin d) ℝ := Matrix.of fun p r ↦ gradient (ψ p) x r

/-- Definitional unfolding of `basisJacobian`. -/
theorem basisJacobian_def {loc : Type*} {d : ℕ} (ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    basisJacobian ψ x = Matrix.of fun p r ↦ gradient (ψ p) x r := by rfl

/-- Entrywise evaluation of `basisJacobian`. -/
@[simp, grind =] theorem basisJacobian_apply {loc : Type*} {d : ℕ}
    (ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : loc)
    (r : Fin d) : basisJacobian ψ x p r = gradient (ψ p) x r := by rfl

/-- Entry `(p, q)` of `J_ψ(x) J_ψ(x)ᵀ` equals `∇ψ_q(x) · ∇ψ_p(x)`. -/
theorem basisJacobian_mul_transpose_apply {loc : Type*} {d : ℕ}
    (ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p q : loc) :
    (basisJacobian ψ x * (basisJacobian ψ x)ᵀ) p q =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (ψ q) x) (gradient (ψ p) x) := by
  rw [Matrix.mul_apply, inner_gradient_gradient]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]

/-- Symmetric inner-product form of `(J_ψ(x) J_ψ(x)ᵀ) p q`. -/
theorem basisJacobian_mul_transpose_apply_symm {loc : Type*} {d : ℕ}
    (ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (p q : loc) :
    (basisJacobian ψ x * (basisJacobian ψ x)ᵀ) p q =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (ψ p) x) (gradient (ψ q) x) := by
  rw [basisJacobian_mul_transpose_apply, real_inner_comm]

/-- Exact element conductivity matrix
`(C_e)_{p,q} = ∫_{T_e} c(x) (J_{φ_e}(x) J_{φ_e}(x)ᵀ)_{p,q} dx`. -/
noncomputable def exactLocalConductivityMatrix {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) : Matrix loc loc ℝ :=
  Matrix.of fun p q ↦ ∫ x in T e, c x * (basisJacobian (fun p' ↦ φ (ι e p')) x *
    (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q

/-- Definitional unfolding of `exactLocalConductivityMatrix`. -/
theorem exactLocalConductivityMatrix_def {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) :
    exactLocalConductivityMatrix T c φ ι e = Matrix.of fun p q ↦ ∫ x in T e,
      c x * (basisJacobian (fun p' ↦ φ (ι e p')) x *
        (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q := by rfl

/-- Entrywise evaluation of `exactLocalConductivityMatrix`. -/
@[simp, grind =] theorem exactLocalConductivityMatrix_apply {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) (p q : loc) :
    exactLocalConductivityMatrix T c φ ι e p q = ∫ x in T e,
      c x * (basisJacobian (fun p' ↦ φ (ι e p')) x *
        (basisJacobian (fun p' ↦ φ (ι e p')) x)ᵀ) p q := by rfl

/-- Gradient inner-product representation of `exactLocalConductivityMatrix`. -/
theorem exactLocalConductivityMatrix_apply_eq_inner {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) (p q : loc) :
    exactLocalConductivityMatrix T c φ ι e p q =
      ∫ x in T e, c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (gradient (φ (ι e q)) x) (gradient (φ (ι e p)) x) := by
  simp only [exactLocalConductivityMatrix_apply, basisJacobian_mul_transpose_apply]

/-- Symmetry of `exactLocalConductivityMatrix`. -/
theorem exactLocalConductivityMatrix_isSymm {loc elem I : Type*} {d : ℕ}
    (T : elem → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (ι : elem → loc → I) (e : elem) :
    (exactLocalConductivityMatrix T c φ ι e).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_
  rw [exactLocalConductivityMatrix_apply_eq_inner, exactLocalConductivityMatrix_apply_eq_inner]
  congr 1; ext x; rw [real_inner_comm]

section MeshReduction
variable {I loc elem : Type*} [Fintype elem] {d : ℕ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : elem → Set (EuclideanSpace ℝ (Fin d))}

private lemma setIntegral_eq_sum_elem (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g Ω) :
    (∫ x in Ω, g x) = ∑ e : elem, ∫ x in T e, g x := by
  rw [setIntegral_congr_set hT_union.symm,
    integral_iUnion_ae (fun e ↦ (hT_meas e).nullMeasurableSet) hT_disj
      (hg.congr_set_ae hT_union), tsum_fintype]

/-- Mesh integral additivity for `globalMassMatrix` over an a.e.-disjoint finite mesh. -/
theorem globalMassMatrix_eq_sum_elem (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω) (i j : I) :
    globalMassMatrix Ω m φ i j = ∑ e : elem, ∫ x in T e, m x * φ j x * φ i x := by
  rw [globalMassMatrix_apply]
  exact setIntegral_eq_sum_elem hT_meas hT_disj hT_union (hm_int i j)

/-- Mesh integral additivity for `globalConductivityMatrix` over an a.e.-disjoint finite mesh. -/
theorem globalConductivityMatrix_eq_sum_elem (hT_meas : ∀ e, MeasurableSet (T e))
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_int : ∀ i j : I, IntegrableOn (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ j) x) (gradient (φ i) x)) Ω) (i j : I) :
    globalConductivityMatrix Ω c φ i j = ∑ e : elem, ∫ x in T e,
      c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x) := by
  rw [globalConductivityMatrix_apply]
  exact setIntegral_eq_sum_elem hT_meas hT_disj hT_union (hc_int i j)

private lemma filter_double_sum_eq_integral [DecidableEq I] [Fintype loc]
    {ι_e : loc → I} (hι : Function.Injective ι_e) {S : Set (EuclideanSpace ℝ (Fin d))}
    (K : I → I → EuclideanSpace ℝ (Fin d) → ℝ)
    (hzero_i : ∀ i ∉ Set.range ι_e, ∀ j, ∀ x ∈ S, K i j x = 0)
    (hzero_j : ∀ j ∉ Set.range ι_e, ∀ i, ∀ x ∈ S, K i j x = 0) (i j : I) :
    (∫ x in S, K i j x) = ∑ p ∈ Finset.univ.filter (fun p ↦ ι_e p = i),
      ∑ q ∈ Finset.univ.filter (fun q ↦ ι_e q = j), ∫ x in S, K (ι_e p) (ι_e q) x := by
  have hsingle : ∀ {k : I} {r₀ : loc}, ι_e r₀ = k → ∀ F : loc → ℝ,
      (∑ r ∈ Finset.univ.filter (fun r ↦ ι_e r = k), F r) = F r₀ := fun {k r₀} hr₀ F ↦
    Finset.sum_eq_single r₀ (fun r hr hne ↦ absurd (hι ((Finset.mem_filter.mp hr).2.trans hr₀.symm))
      hne) (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩) hnot)
  by_cases hi : i ∈ Set.range ι_e
  · rcases hi with ⟨p₀, hp₀⟩
    by_cases hj : j ∈ Set.range ι_e
    · rcases hj with ⟨q₀, hq₀⟩; rw [hsingle hp₀, hsingle hq₀, hp₀, hq₀]
    · simp only [Finset.filter_eq_empty_iff.mpr fun q _ hq ↦ hj ⟨q, hq⟩, Finset.sum_empty,
        Finset.sum_const_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero (hzero_j j hj i)
  · simp only [Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hi ⟨p, hp⟩, Finset.sum_empty]
    exact setIntegral_eq_zero_of_forall_eq_zero (hzero_i i hi j)

/-- Exact global-to-local scatter-assembly reduction for `globalMassMatrix`. -/
theorem globalMassMatrix_eq_assembleGlobal [DecidableEq I] [Fintype loc]
    (hT_meas : ∀ e, MeasurableSet (T e)) (hT_disj : Pairwise (AEDisjoint volume on T))
    (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι_inj : ∀ e, Function.Injective (ι e))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0)
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω) :
    globalMassMatrix Ω m φ = assembleGlobal ι (exactLocalMassMatrix T m φ ι) := by
  ext i j; rw [globalMassMatrix_eq_sum_elem hT_meas hT_disj hT_union hm_int, assembleGlobal_apply]
  exact Finset.sum_congr rfl fun e _ ↦ filter_double_sum_eq_integral (hι_inj e)
    (fun i' j' x ↦ m x * φ j' x * φ i' x)
    (fun i' hi' j' x hx ↦ by simp [hsupp e i' hi' x hx])
    (fun j' hj' i' x hx ↦ by simp [hsupp e j' hj' x hx]) i j

/-- Exact global-to-local scatter-assembly reduction for `globalConductivityMatrix`. -/
theorem globalConductivityMatrix_eq_assembleGlobal [DecidableEq I] [Fintype loc]
    (hT_meas : ∀ e, MeasurableSet (T e)) (hT_disj : Pairwise (AEDisjoint volume on T))
    (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι_inj : ∀ e, Function.Injective (ι e))
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, gradient (φ i) x = 0)
    (hc_int : ∀ i j : I, IntegrableOn (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ j) x) (gradient (φ i) x)) Ω) :
    globalConductivityMatrix Ω c φ = assembleGlobal ι (exactLocalConductivityMatrix T c φ ι) := by
  ext i j
  rw [globalConductivityMatrix_eq_sum_elem hT_meas hT_disj hT_union hc_int, assembleGlobal_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; simp_rw [exactLocalConductivityMatrix_apply_eq_inner]
  exact filter_double_sum_eq_integral (hι_inj e) (fun i' j' x ↦ c x *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j') x) (gradient (φ i') x))
    (fun i' hi' j' x hx ↦ by simp [hsupp e i' hi' x hx])
    (fun j' hj' i' x hx ↦ by simp [hsupp e j' hj' x hx]) i j

end MeshReduction

/-! ### 2. Affine Reference-Element Pullback and Basis Jacobian Chain Rule -/

section AffinePullback

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d)` induced by a `d × d` matrix `B_e`. -/
noncomputable def affineElemLin {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' B_e).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

/-- Definitional unfolding of `affineElemLin`. -/
theorem affineElemLin_def {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    affineElemLin B_e = (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' B_e).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) := by rfl

/-- Entrywise evaluation of `affineElemLin`. -/
@[simp, grind =] theorem affineElemLin_apply {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    affineElemLin B_e v = WithLp.toLp 2 (B_e *ᵥ v.ofLp) := by rfl

/-- Determinant of `affineElemLin B_e` equals `B_e.det`. -/
@[simp] theorem det_affineElemLin {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    (affineElemLin B_e).det = B_e.det := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hlin : (affineElemLin B_e).toLinearMap =
      (e : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
        Matrix.toLin' B_e ∘ₗ (e.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) := by rfl
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_conj, LinearMap.det_toLin']

/-- Affine reference-to-physical element mapping `F_e(x̂) = a_e + B_e x̂`. -/
def affineElemMap {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d)) (B_e : Matrix (Fin d) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  a_e + WithLp.toLp 2 (B_e *ᵥ xHat.ofLp)

/-- Definitional unfolding of `affineElemMap`. -/
theorem affineElemMap_def {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    (B_e : Matrix (Fin d) (Fin d) ℝ) (xHat : EuclideanSpace ℝ (Fin d)) :
    affineElemMap a_e B_e xHat = a_e + WithLp.toLp 2 (B_e *ᵥ xHat.ofLp) := by rfl

/-- Entrywise evaluation of `affineElemMap`. -/
@[simp, grind =] theorem affineElemMap_apply {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    (B_e : Matrix (Fin d) (Fin d) ℝ) (xHat : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    affineElemMap a_e B_e xHat r = a_e r + (B_e *ᵥ xHat.ofLp) r := by rfl

/-- Constant Fréchet derivative `affineElemLin B_e` of `affineElemMap a_e B_e`. -/
theorem hasFDerivAt_affineElemMap {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    (B_e : Matrix (Fin d) (Fin d) ℝ) (xHat : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (affineElemMap a_e B_e) (affineElemLin B_e) xHat :=
  (affineElemLin B_e).hasFDerivAt.const_add a_e

/-- When `B_e.det ≠ 0`, `affineElemMap a_e B_e` is injective. -/
theorem affineElemMap_injective {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0) :
    Function.Injective (affineElemMap a_e B_e) := by
  intro x₁ x₂ h
  have hinv := congrArg (B_e⁻¹ *ᵥ ·) (congrArg WithLp.ofLp (add_left_cancel h))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B_e (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec,
    Matrix.one_mulVec] at hinv
  exact WithLp.ofLp_injective 2 hinv

private noncomputable def affineElemInvMap {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    (B_e : Matrix (Fin d) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  affineElemMap (-WithLp.toLp 2 (B_e⁻¹ *ᵥ a_e.ofLp)) B_e⁻¹

private lemma affineElemInvMap_left_inv {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0) (y : EuclideanSpace ℝ (Fin d)) :
    affineElemInvMap a_e B_e (affineElemMap a_e B_e y) = y := by
  have hmul : B_e⁻¹ *ᵥ (affineElemMap a_e B_e y).ofLp = B_e⁻¹ *ᵥ a_e.ofLp + y.ofLp := by
    rw [affineElemMap_def, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B_e (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
  ext r; have hr := congrFun hmul r; simp only [Pi.add_apply] at hr
  simp only [affineElemInvMap, affineElemMap_apply, PiLp.neg_apply]; linarith

private lemma affineElemInvMap_right_inv {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    affineElemMap a_e B_e (affineElemInvMap a_e B_e x) = x := by
  have hmul : B_e *ᵥ (affineElemInvMap a_e B_e x).ofLp = -a_e.ofLp + x.ofLp := by
    rw [affineElemInvMap, affineElemMap_def, WithLp.ofLp_add, WithLp.ofLp_neg,
      Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B_e (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec,
      Matrix.one_mulVec]
  ext r; have hr := congrFun hmul r; simp only [Pi.add_apply, Pi.neg_apply] at hr
  simp only [affineElemMap_apply]; linarith

/-- When `B_e.det ≠ 0`, `affineElemMap a_e B_e` maps open sets to open sets. -/
theorem isOpen_image_affineElemMap {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsOpen (affineElemMap a_e B_e '' U) := by
  have himg : affineElemMap a_e B_e '' U = affineElemInvMap a_e B_e ⁻¹' U := by
    ext x; refine ⟨?_, fun hx ↦ ⟨affineElemInvMap a_e B_e x, hx,
      affineElemInvMap_right_inv a_e hB x⟩⟩
    rintro ⟨y, hy, rfl⟩; simpa [affineElemInvMap_left_inv a_e hB y] using hy
  rw [himg]; exact hU.preimage (continuous_const.add (affineElemLin B_e⁻¹).continuous)

/-- When `B_e.det ≠ 0`, `affineElemMap a_e B_e` maps measurable sets to measurable sets. -/
theorem measurableSet_image_affineElemMap {d : ℕ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0)
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat) :
    MeasurableSet (affineElemMap a_e B_e '' THat) :=
  measurable_image_of_fderivWithin hTHat
    (fun x _ ↦ (hasFDerivAt_affineElemMap a_e B_e x).hasFDerivWithinAt)
    (affineElemMap_injective a_e hB).injOn

/-- Bochner change-of-variables formula along `affineElemMap a_e B_e` (`B_e.det ≠ 0`). -/
theorem integral_image_affineElemMap {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a_e : EuclideanSpace ℝ (Fin d)) {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0)
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat)
    (g : EuclideanSpace ℝ (Fin d) → E) : (∫ x in affineElemMap a_e B_e '' THat, g x) =
      ∫ xHat in THat, |B_e.det| • g (affineElemMap a_e B_e xHat) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hTHat
    (fun x _ ↦ (hasFDerivAt_affineElemMap a_e B_e x).hasFDerivWithinAt)
    (affineElemMap_injective a_e hB).injOn g]
  simp only [det_affineElemLin]

/-- Planar triangle edge matrix `B_e = [b - a, c - a] : Matrix (Fin 2) (Fin 2) ℝ`. -/
def triangleEdgeMatrix (a b c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦ if s = 0 then b r - a r else c r - a r

/-- Definitional unfolding of `triangleEdgeMatrix`. -/
theorem triangleEdgeMatrix_def (a b c : EuclideanSpace ℝ (Fin 2)) :
    triangleEdgeMatrix a b c = Matrix.of fun r s ↦ if s = 0 then b r - a r else c r - a r := by
  rfl

/-- Entrywise evaluation of `triangleEdgeMatrix`. -/
@[simp, grind =] theorem triangleEdgeMatrix_apply (a b c : EuclideanSpace ℝ (Fin 2))
    (r s : Fin 2) :
    triangleEdgeMatrix a b c r s = if s = 0 then b r - a r else c r - a r := by rfl

/-- Image of reference origin `(0, 0)` under `triangleEdgeMatrix a b c` is `a`. -/
@[simp] theorem affineElemMap_triangleEdgeMatrix_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    affineElemMap a (triangleEdgeMatrix a b c) (vec2D 0 0) = a := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Image of reference vertex `(1, 0)` under `triangleEdgeMatrix a b c` is `b`. -/
@[simp] theorem affineElemMap_triangleEdgeMatrix_e0 (a b c : EuclideanSpace ℝ (Fin 2)) :
    affineElemMap a (triangleEdgeMatrix a b c) (vec2D 1 0) = b := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Image of reference vertex `(0, 1)` under `triangleEdgeMatrix a b c` is `c`. -/
@[simp] theorem affineElemMap_triangleEdgeMatrix_e1 (a b c : EuclideanSpace ℝ (Fin 2)) :
    affineElemMap a (triangleEdgeMatrix a b c) (vec2D 0 1) = c := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Element metric matrix `A_e = (B_eᵀ * B_e)⁻¹ : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def elemMetricMatrix {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (B_eᵀ * B_e)⁻¹

/-- Definitional unfolding of `elemMetricMatrix`. -/
theorem elemMetricMatrix_def {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    elemMetricMatrix B_e = (B_eᵀ * B_e)⁻¹ := by rfl

/-- Symmetry of `elemMetricMatrix B_e`. -/
theorem elemMetricMatrix_isSymm {d : ℕ} (B_e : Matrix (Fin d) (Fin d) ℝ) :
    (elemMetricMatrix B_e).IsSymm := by
  rw [elemMetricMatrix_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- When `B_e.det ≠ 0`, `elemMetricMatrix B_e = B_e⁻¹ * (B_e⁻¹)ᵀ`. -/
theorem elemMetricMatrix_eq_inv_mul_inv_transpose {d : ℕ} {B_e : Matrix (Fin d) (Fin d) ℝ}
    (hB : B_e.det ≠ 0) : elemMetricMatrix B_e = B_e⁻¹ * (B_e⁻¹)ᵀ := by
  have hu : IsUnit B_e.det := isUnit_iff_ne_zero.mpr hB
  have huT : IsUnit B_eᵀ.det := by rw [Matrix.det_transpose]; exact hu
  rw [elemMetricMatrix_def]; refine Matrix.inv_eq_right_inv ?_
  calc (B_eᵀ * B_e) * (B_e⁻¹ * (B_e⁻¹)ᵀ) = B_eᵀ * (B_e * B_e⁻¹) * B_eᵀ⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.transpose_nonsing_inv]
    _ = B_eᵀ * B_eᵀ⁻¹ := by rw [Matrix.mul_nonsing_inv B_e hu, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv B_eᵀ huT

/-- Basis Jacobian chain rule `J_{ψ ∘ F_e}(x̂) = J_ψ(F_e(x̂)) B_e`. -/
theorem basisJacobian_comp_affineElemMap {loc : Type*} {d : ℕ}
    {ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ} (a_e : EuclideanSpace ℝ (Fin d))
    (B_e : Matrix (Fin d) (Fin d) ℝ) (xHat : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ p : loc, DifferentiableAt ℝ (ψ p) (affineElemMap a_e B_e xHat)) :
    basisJacobian (fun p ↦ ψ p ∘ affineElemMap a_e B_e) xHat =
      basisJacobian ψ (affineElemMap a_e B_e xHat) * B_e := by
  ext p s; rw [basisJacobian_apply, Matrix.mul_apply, gradient_eucl_apply,
    fderiv_comp xHat (hψ p) (hasFDerivAt_affineElemMap a_e B_e xHat).differentiableAt,
    (hasFDerivAt_affineElemMap a_e B_e xHat).fderiv, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoord : (affineElemLin B_e (EuclideanSpace.single s 1)) r = B_e r s := by
    simp [affineElemLin_apply]
  rw [RCLike.inner_apply, conj_trivial, hcoord, basisJacobian_apply, mul_comm]

/-- Inverted basis Jacobian chain rule `J_ψ(F_e(x̂)) = J_{ψ ∘ F_e}(x̂) B_e⁻¹` when `B_e.det ≠ 0`. -/
theorem basisJacobian_affineElemMap_eq_mul_inv {loc : Type*} {d : ℕ}
    {ψ : loc → EuclideanSpace ℝ (Fin d) → ℝ} (a_e : EuclideanSpace ℝ (Fin d))
    {B_e : Matrix (Fin d) (Fin d) ℝ} (hB : B_e.det ≠ 0) (xHat : EuclideanSpace ℝ (Fin d))
    (hψ : ∀ p : loc, DifferentiableAt ℝ (ψ p) (affineElemMap a_e B_e xHat)) :
    basisJacobian ψ (affineElemMap a_e B_e xHat) =
      basisJacobian (fun p ↦ ψ p ∘ affineElemMap a_e B_e) xHat * B_e⁻¹ := by
  rw [basisJacobian_comp_affineElemMap a_e B_e xHat hψ, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv B_e (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]

/-- Reference-element pullback formula for `exactLocalMassMatrix`. -/
theorem exactLocalMassMatrix_affineElemMap {loc elem I : Type*} {d : ℕ}
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (ι : elem → loc → I) (a : elem → EuclideanSpace ℝ (Fin d))
    (B : elem → Matrix (Fin d) (Fin d) ℝ) {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat) :
    exactLocalMassMatrix T m φ ι e =
      Matrix.of fun p q ↦ ∫ xHat in THat, m (affineElemMap (a e) (B e) xHat) *
        Matrix.vecMulVec (fun p' ↦ φ (ι e p') (affineElemMap (a e) (B e) xHat))
          (fun q' ↦ φ (ι e q') (affineElemMap (a e) (B e) xHat)) p q * |(B e).det| := by
  ext p q
  rw [exactLocalMassMatrix_apply, hTe, integral_image_affineElemMap (a e) hB hTHat, Matrix.of_apply]
  exact setIntegral_congr_fun hTHat fun xHat _ ↦ by
    simp only [smul_eq_mul, Matrix.vecMulVec_apply]; ring

/-- Reference-element pullback formula for `exactLocalConductivityMatrix`. -/
theorem exactLocalConductivityMatrix_affineElemMap {loc elem I : Type*} {d : ℕ}
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (ι : elem → loc → I) (a : elem → EuclideanSpace ℝ (Fin d))
    (B : elem → Matrix (Fin d) (Fin d) ℝ) {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hdiff : ∀ p : loc, ∀ x ∈ T e, DifferentiableAt ℝ (φ (ι e p)) x) :
    exactLocalConductivityMatrix T c φ ι e =
      Matrix.of fun p q ↦ ∫ xHat in THat, c (affineElemMap (a e) (B e) xHat) *
        (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat *
          elemMetricMatrix (B e) *
          (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat)ᵀ) p q *
        |(B e).det| := by
  ext p q
  rw [exactLocalConductivityMatrix_apply, hTe, integral_image_affineElemMap (a e) hB hTHat,
    Matrix.of_apply]
  refine setIntegral_congr_fun hTHat fun xHat hxHat ↦ ?_
  have hJ := basisJacobian_affineElemMap_eq_mul_inv (ψ := fun p' ↦ φ (ι e p'))
    (a e) hB xHat (fun p' ↦ hdiff p' _ (hTe ▸ ⟨xHat, hxHat, rfl⟩))
  have hgram : basisJacobian (fun p' ↦ φ (ι e p')) (affineElemMap (a e) (B e) xHat) *
      (basisJacobian (fun p' ↦ φ (ι e p')) (affineElemMap (a e) (B e) xHat))ᵀ =
      basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat *
        elemMetricMatrix (B e) *
        (basisJacobian (fun p' ↦ φ (ι e p') ∘ affineElemMap (a e) (B e)) xHat)ᵀ := by
    rw [hJ, Matrix.transpose_mul, elemMetricMatrix_eq_inv_mul_inv_transpose hB]
    simp only [Matrix.mul_assoc]
  rw [hgram]; simp only [smul_eq_mul]; ring

end AffinePullback

/-! ### 3. Quadrature Local Matrices and Polynomial Exactness -/

section QuadratureExactness

/-- Numerical quadrature local mass matrix `M_e = ∑_q (w_q m_q |det(B_e)|) φ̂_q φ̂_qᵀ`. -/
def quadLocalMassMatrix {loc quad : Type*} [Fintype quad]
    (w m_e : quad → ℝ) (φHat_q : quad → loc → ℝ) (detB : ℝ) : Matrix loc loc ℝ :=
  ∑ q : quad, (w q * m_e q * |detB|) • Matrix.vecMulVec (φHat_q q) (φHat_q q)

/-- Definitional unfolding of `quadLocalMassMatrix`. -/
theorem quadLocalMassMatrix_def {loc quad : Type*} [Fintype quad] (w m_e : quad → ℝ)
    (φHat_q : quad → loc → ℝ) (detB : ℝ) : quadLocalMassMatrix w m_e φHat_q detB =
      ∑ q : quad, (w q * m_e q * |detB|) • Matrix.vecMulVec (φHat_q q) (φHat_q q) := by rfl

/-- Entrywise evaluation of `quadLocalMassMatrix`. -/
@[simp, grind =] theorem quadLocalMassMatrix_apply {loc quad : Type*} [Fintype quad]
    (w m_e : quad → ℝ) (φHat_q : quad → loc → ℝ) (detB : ℝ) (p₁ p₂ : loc) :
    quadLocalMassMatrix w m_e φHat_q detB p₁ p₂ =
      ∑ q : quad, w q * m_e q * |detB| * (φHat_q q p₁ * φHat_q q p₂) := by
  simp [quadLocalMassMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Symmetry of `quadLocalMassMatrix`. -/
theorem quadLocalMassMatrix_isSymm {loc quad : Type*} [Fintype quad]
    (w m_e : quad → ℝ) (φHat_q : quad → loc → ℝ) (detB : ℝ) :
    (quadLocalMassMatrix w m_e φHat_q detB).IsSymm :=
  Matrix.IsSymm.ext fun p₁ p₂ ↦ by
    simp only [quadLocalMassMatrix_apply]; exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Numerical quadrature local conductivity matrix
`C_e = ∑_q (w_q c_q |det(B_e)|) J_q A_e J_qᵀ`. -/
noncomputable def quadLocalConductivityMatrix {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w c_e : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (B_e : Matrix (Fin d) (Fin d) ℝ) : Matrix loc loc ℝ :=
  ∑ q : quad, (w q * c_e q * |B_e.det|) • (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ)

/-- Definitional unfolding of `quadLocalConductivityMatrix`. -/
theorem quadLocalConductivityMatrix_def {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w c_e : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    quadLocalConductivityMatrix w c_e J_q B_e =
      ∑ q : quad, (w q * c_e q * |B_e.det|) • (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ) := by rfl

/-- Entrywise evaluation of `quadLocalConductivityMatrix`. -/
@[simp, grind =] theorem quadLocalConductivityMatrix_apply {loc quad : Type*} [Fintype quad]
    {d : ℕ} (w c_e : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (B_e : Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ : loc) :
    quadLocalConductivityMatrix w c_e J_q B_e p₁ p₂ =
      ∑ q : quad, w q * c_e q * |B_e.det| * (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ) p₁ p₂ := by
  simp [quadLocalConductivityMatrix, Matrix.sum_apply]

/-- Symmetry of `quadLocalConductivityMatrix`. -/
theorem quadLocalConductivityMatrix_isSymm {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w c_e : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    (quadLocalConductivityMatrix w c_e J_q B_e).IsSymm := by
  refine Matrix.IsSymm.ext fun p₁ p₂ ↦ ?_; simp only [quadLocalConductivityMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hA : (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (elemMetricMatrix_isSymm B_e).eq, Matrix.mul_assoc]
  rw [hA.apply p₁ p₂]

/-- Evaluating `P : MvPolynomial (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d)` is differentiable and
its `gradient` evaluates `MvPolynomial.pderiv` coordinatewise. -/
theorem hasFDerivAt_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x ∧
      ∀ r : Fin d,
        gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x r =
          MvPolynomial.eval x.ofLp (MvPolynomial.pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hc : (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval y.ofLp (MvPolynomial.C a)) = fun _ ↦ a := by ext y; simp
    rw [hc]; exact ⟨differentiableAt_const a, fun r ↦ by rw [gradient_fun_const]; simp⟩
  | add P₁ P₂ h₁ h₂ =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (P₁ + P₂)) =
        fun y ↦ MvPolynomial.eval y.ofLp P₁ + MvPolynomial.eval y.ofLp P₂ := by ext y; simp
    refine ⟨by rw [hfun]; exact h₁.1.add h₂.1, fun r ↦ ?_⟩
    rw [hfun, gradient_eucl_add h₁.1 h₂.1, PiLp.add_apply, h₁.2 r, h₂.2 r, map_add, map_add]
  | mul_X P s hP =>
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y s)
        (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval y.ofLp (P * MvPolynomial.X s)) =
        (fun y ↦ MvPolynomial.eval y.ofLp P) * (fun y ↦ y s) := by ext y; simp
    have hmul := (hP.1.hasFDerivAt).mul hproj
    refine ⟨by rw [hfun]; exact hmul.differentiableAt, fun r ↦ ?_⟩
    have hps : (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (EuclideanSpace.single r 1) = if s = r then 1 else 0 := by simp
    rw [hfun, gradient_eucl_apply, hmul.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ← gradient_eucl_apply, hP.2 r, hps, MvPolynomial.pderiv_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply,
      apply_ite (MvPolynomial.eval x.ofLp), map_one, map_zero]
    split_ifs <;> ring

/-- Formal partial differentiation `MvPolynomial.pderiv r P` has total degree `≤ P.totalDegree - 1`.
-/
theorem totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (r : σ) (P : MvPolynomial σ R) :
    (MvPolynomial.pderiv r P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (MvPolynomial.pderiv r P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hdeg := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hdeg
  omega

/-- For constant `m₀` and reference basis functions of polynomial degree `≤ k`, each entry of the
reference mass integrand agrees on `THat` with an `MvPolynomial` of total degree `≤ 2 * k`. -/
theorem exists_mvPolynomial_massIntegrand {loc : Type*} {d k : ℕ}
    {THat : Set (EuclideanSpace ℝ (Fin d))}
    {φHat : loc → EuclideanSpace ℝ (Fin d) → ℝ} {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat, φHat p y = MvPolynomial.eval y.ofLp (P p))
    (m₀ detB : ℝ) (p₁ p₂ : loc) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * k ∧
      ∀ y ∈ THat, m₀ * Matrix.vecMulVec (fun p ↦ φHat p y) (fun q ↦ φHat q y) p₁ p₂ * |detB| =
        MvPolynomial.eval y.ofLp Q := by
  refine ⟨MvPolynomial.C (m₀ * |detB|) * P p₁ * P p₂, ?_, fun y hy ↦ ?_⟩
  · have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (m₀ * |detB|) * P p₁) (P p₂)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (m₀ * |detB|)) (P p₁)
    rw [MvPolynomial.totalDegree_C, zero_add] at h2
    have := hP_deg p₁; have := hP_deg p₂; omega
  · simp only [Matrix.vecMulVec_apply, hP_eq p₁ y hy, hP_eq p₂ y hy, map_mul,
      MvPolynomial.eval_C]; ring

/-- Polynomial quadrature exactness of degree `2 * k` for `quadLocalMassMatrix`. -/
theorem quadLocalMassMatrix_eq_exactLocalMassMatrix_of_poly_exact
    {loc elem quad I : Type*} [Fintype quad] {d k : ℕ}
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : MeasurableSet THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} {m : EuclideanSpace ℝ (Fin d) → ℝ} {m₀ : ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {ι : elem → loc → I}
    {a : elem → EuclideanSpace ℝ (Fin d)} {B : elem → Matrix (Fin d) (Fin d) ℝ} {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hm : ∀ x ∈ T e, m x = m₀) {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat,
      φ (ι e p) (affineElemMap (a e) (B e) y) = MvPolynomial.eval y.ofLp (P p))
    {w : quad → ℝ} {xHat : quad → EuclideanSpace ℝ (Fin d)} (hxHat : ∀ q : quad, xHat q ∈ THat)
    (hquad : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * k →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad, w q * MvPolynomial.eval (xHat q).ofLp Q) :
    quadLocalMassMatrix w (fun q ↦ m (affineElemMap (a e) (B e) (xHat q)))
        (fun q p ↦ φ (ι e p) (affineElemMap (a e) (B e) (xHat q))) (B e).det =
      exactLocalMassMatrix T m φ ι e := by
  rw [exactLocalMassMatrix_affineElemMap hTHat m φ ι a B hB hTe]; ext p₁ p₂
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_mvPolynomial_massIntegrand
    (φHat := fun p y ↦ φ (ι e p) (affineElemMap (a e) (B e) y)) hP_deg hP_eq m₀ (B e).det p₁ p₂
  rw [Matrix.of_apply, setIntegral_congr_fun hTHat fun y hy ↦ by
      rw [hm _ (hTe ▸ ⟨y, hy, rfl⟩), hQ_eq y hy],
    hquad Q hQ_deg, quadLocalMassMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← hQ_eq (xHat q) (hxHat q), hm _ (hTe ▸ ⟨xHat q, hxHat q, rfl⟩), Matrix.vecMulVec_apply]; ring

private lemma gradient_eq_pderiv_on_open {d : ℕ} {THat : Set (EuclideanSpace ℝ (Fin d))}
    (hTHat : IsOpen THat) {f : EuclideanSpace ℝ (Fin d) → ℝ} {P : MvPolynomial (Fin d) ℝ}
    (hf : ∀ y ∈ THat, f y = MvPolynomial.eval y.ofLp P)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ THat) (r : Fin d) :
    gradient f y r = MvPolynomial.eval y.ofLp (MvPolynomial.pderiv r P) := by
  have hev : f =ᶠ[nhds y] (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z.ofLp P) :=
    Filter.eventuallyEq_of_mem (hTHat.mem_nhds hy) hf
  rw [gradient_eucl_apply, Filter.EventuallyEq.fderiv_eq hev, ← gradient_eucl_apply,
    (hasFDerivAt_mvPolynomial_eval P y).2 r]

/-- For `1 ≤ k`, open `THat`, constant `c₀`, and reference basis functions of polynomial degree
`≤ k`, each entry of the reference conductivity integrand agrees on `THat` with an `MvPolynomial`
of total degree `≤ 2 * (k - 1)`. -/
theorem exists_mvPolynomial_condIntegrand {loc : Type*} {d k : ℕ} (hk : 1 ≤ k)
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : IsOpen THat)
    {φHat : loc → EuclideanSpace ℝ (Fin d) → ℝ} {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat, φHat p y = MvPolynomial.eval y.ofLp (P p))
    (c₀ : ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) (p₁ p₂ : loc) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * (k - 1) ∧
      ∀ y ∈ THat, c₀ * (basisJacobian φHat y * elemMetricMatrix B_e *
        (basisJacobian φHat y)ᵀ) p₁ p₂ * |B_e.det| = MvPolynomial.eval y.ofLp Q := by
  have hk_pos : 0 < k := hk
  let Q : MvPolynomial (Fin d) ℝ := ∑ s : Fin d, ∑ r : Fin d,
    MvPolynomial.C (c₀ * elemMetricMatrix B_e r s * |B_e.det|) *
      MvPolynomial.pderiv r (P p₁) * MvPolynomial.pderiv s (P p₂)
  refine ⟨Q, MvPolynomial.totalDegree_finsetSum_le fun s _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (c₀ * elemMetricMatrix B_e r s * |B_e.det|) * MvPolynomial.pderiv r (P p₁))
      (MvPolynomial.pderiv s (P p₂))
    have h2 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (c₀ * elemMetricMatrix B_e r s * |B_e.det|)) (MvPolynomial.pderiv r (P p₁))
    rw [MvPolynomial.totalDegree_C, zero_add] at h2
    have := (totalDegree_pderiv_le r (P p₁)).trans (Nat.sub_le_sub_right (hP_deg p₁) 1)
    have := (totalDegree_pderiv_le s (P p₂)).trans (Nat.sub_le_sub_right (hP_deg p₂) 1)
    omega
  · simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply,
      Matrix.transpose_apply, basisJacobian_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [gradient_eq_pderiv_on_open hTHat (hP_eq p₁) hy r,
      gradient_eq_pderiv_on_open hTHat (hP_eq p₂) hy s]; ring

/-- Polynomial quadrature exactness of degree `2 * (k - 1)` for `quadLocalConductivityMatrix`. -/
theorem quadLocalConductivityMatrix_eq_exactLocalConductivityMatrix_of_poly_exact
    {loc elem quad I : Type*} [Fintype quad] {d k : ℕ} (hk : 1 ≤ k)
    {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : IsOpen THat)
    {T : elem → Set (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ : ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {ι : elem → loc → I}
    {a : elem → EuclideanSpace ℝ (Fin d)} {B : elem → Matrix (Fin d) (Fin d) ℝ} {e : elem}
    (hB : (B e).det ≠ 0) (hTe : T e = affineElemMap (a e) (B e) '' THat)
    (hc : ∀ x ∈ T e, c x = c₀) {P : loc → MvPolynomial (Fin d) ℝ}
    (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat,
      φ (ι e p) (affineElemMap (a e) (B e) y) = MvPolynomial.eval y.ofLp (P p))
    {w : quad → ℝ} {xHat : quad → EuclideanSpace ℝ (Fin d)} (hxHat : ∀ q : quad, xHat q ∈ THat)
    (hquad : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * (k - 1) →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad, w q * MvPolynomial.eval (xHat q).ofLp Q) :
    quadLocalConductivityMatrix w (fun q ↦ c (affineElemMap (a e) (B e) (xHat q)))
        (fun q ↦ basisJacobian (fun p ↦ φ (ι e p) ∘ affineElemMap (a e) (B e)) (xHat q)) (B e) =
      exactLocalConductivityMatrix T c φ ι e := by
  have hT_open : IsOpen (T e) := hTe ▸ isOpen_image_affineElemMap (a e) hB hTHat
  have hdiff : ∀ p : loc, ∀ x ∈ T e, DifferentiableAt ℝ (φ (ι e p)) x := fun p x hx ↦ by
    have hev : φ (ι e p) =ᶠ[nhds x]
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (P p)) ∘
          affineElemInvMap (a e) (B e)) :=
      Filter.eventuallyEq_of_mem (hT_open.mem_nhds hx) fun z hz ↦ by
        rcases hTe ▸ hz with ⟨y, hy, rfl⟩
        simp [affineElemInvMap_left_inv (a e) hB y, hP_eq p y hy]
    exact ((hasFDerivAt_mvPolynomial_eval (P p) _).1.comp x
      (hasFDerivAt_affineElemMap _ (B e)⁻¹ x).differentiableAt).congr_of_eventuallyEq hev
  rw [exactLocalConductivityMatrix_affineElemMap hTHat.measurableSet c φ ι a B hB hTe hdiff]
  ext p₁ p₂
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_mvPolynomial_condIntegrand hk hTHat
    (φHat := fun p ↦ φ (ι e p) ∘ affineElemMap (a e) (B e)) hP_deg hP_eq c₀ (B e) p₁ p₂
  rw [Matrix.of_apply, setIntegral_congr_fun hTHat.measurableSet fun y hy ↦ by
      rw [hc _ (hTe ▸ ⟨y, hy, rfl⟩), hQ_eq y hy],
    hquad Q hQ_deg, quadLocalConductivityMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← hQ_eq (xHat q) (hxHat q), hc _ (hTe ▸ ⟨xHat q, hxHat q, rfl⟩)]; ring

end QuadratureExactness

/-! ### 4. Classical Loop Assemblage (Algorithm 1) and Loop-Free Assemblage (Algorithm 2) -/

section Algorithms1And2

/-- Incremental scatter-addition `G(N_e, N_e) ← G(N_e, N_e) + L_e` of a local matrix `L_e`. -/
def scatterAdd {I loc R : Type*} [DecidableEq I] [Fintype loc] [AddCommMonoid R]
    (ι_e : loc → I) (G : Matrix I I R) (L_e : Matrix loc loc R) : Matrix I I R :=
  Matrix.of fun i j ↦ G i j + ∑ p ∈ Finset.univ.filter (fun p ↦ ι_e p = i),
    ∑ q ∈ Finset.univ.filter (fun q ↦ ι_e q = j), L_e p q

/-- Definitional unfolding of `scatterAdd`. -/
theorem scatterAdd_def {I loc R : Type*} [DecidableEq I] [Fintype loc] [AddCommMonoid R]
    (ι_e : loc → I) (G : Matrix I I R) (L_e : Matrix loc loc R) :
    scatterAdd ι_e G L_e = Matrix.of fun i j ↦ G i j +
      ∑ p ∈ Finset.univ.filter (fun p ↦ ι_e p = i),
        ∑ q ∈ Finset.univ.filter (fun q ↦ ι_e q = j), L_e p q := by rfl

/-- Entrywise evaluation of `scatterAdd`. -/
@[simp, grind =] theorem scatterAdd_apply {I loc R : Type*} [DecidableEq I] [Fintype loc]
    [AddCommMonoid R] (ι_e : loc → I) (G : Matrix I I R) (L_e : Matrix loc loc R) (i j : I) :
    scatterAdd ι_e G L_e i j = G i j + ∑ p ∈ Finset.univ.filter (fun p ↦ ι_e p = i),
      ∑ q ∈ Finset.univ.filter (fun q ↦ ι_e q = j), L_e p q := by rfl

/-- Inner quadrature loop of Algorithm 1 accumulating `(M_e, C_e)` over `quad`. -/
noncomputable def classicalElemLoop {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (m_e c_e : quad → ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) : Matrix loc loc ℝ × Matrix loc loc ℝ :=
  (Finset.univ : Finset quad).toList.foldl (fun MC_e q ↦
    (MC_e.1 + (w q * m_e q * |B_e.det|) • Matrix.vecMulVec (φHat_q q) (φHat_q q),
     MC_e.2 + (w q * c_e q * |B_e.det|) • (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ))) (0, 0)

/-- Definitional unfolding of `classicalElemLoop`. -/
theorem classicalElemLoop_def {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (m_e c_e : quad → ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    classicalElemLoop w φHat_q J_q m_e c_e B_e = (Finset.univ : Finset quad).toList.foldl
      (fun MC_e q ↦
        (MC_e.1 + (w q * m_e q * |B_e.det|) • Matrix.vecMulVec (φHat_q q) (φHat_q q),
         MC_e.2 + (w q * c_e q * |B_e.det|) • (J_q q * elemMetricMatrix B_e * (J_q q)ᵀ)))
      (0, 0) := by rfl

private lemma list_foldl_add_pair {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (l : List ι) (f : ι → α) (g : ι → β) (init : α × β) :
    l.foldl (fun acc x ↦ (acc.1 + f x, acc.2 + g x)) init =
      (init.1 + (l.map f).sum, init.2 + (l.map g).sum) := by
  induction l generalizing init with | nil => simp | cons a tl ih => simp [ih, add_assoc]

/-- `classicalElemLoop` evaluates `(quadLocalMassMatrix, quadLocalConductivityMatrix)`. -/
theorem classicalElemLoop_eq_quadLocal {loc quad : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ)
    (m_e c_e : quad → ℝ) (B_e : Matrix (Fin d) (Fin d) ℝ) :
    classicalElemLoop w φHat_q J_q m_e c_e B_e =
      (quadLocalMassMatrix w m_e φHat_q B_e.det, quadLocalConductivityMatrix w c_e J_q B_e) := by
  rw [classicalElemLoop_def, list_foldl_add_pair, zero_add, zero_add,
    Finset.sum_map_toList, Finset.sum_map_toList, quadLocalMassMatrix_def,
    quadLocalConductivityMatrix_def]

/-- **Algorithm 1 (`classicalAssemblage`)**: nested element and quadrature loops accumulating local
mass and conductivity matrices and scattering them into `(M, C)`. -/
noncomputable def classicalAssemblage {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ}
    (ι : elem → loc → I) (w : quad → ℝ) (φHat_q : quad → loc → ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (S_m S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix I I ℝ × Matrix I I ℝ :=
  (Finset.univ : Finset elem).toList.foldl (fun MC e ↦
    let MC_e := classicalElemLoop w φHat_q J_q (fun q ↦ S_m q e) (fun q ↦ S_c q e) (B e)
    (scatterAdd (ι e) MC.1 MC_e.1, scatterAdd (ι e) MC.2 MC_e.2)) (0, 0)

/-- Definitional unfolding of `classicalAssemblage`. -/
theorem classicalAssemblage_def {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ}
    (ι : elem → loc → I) (w : quad → ℝ) (φHat_q : quad → loc → ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (S_m S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    classicalAssemblage ι w φHat_q J_q S_m S_c B = (Finset.univ : Finset elem).toList.foldl
      (fun MC e ↦
        let MC_e := classicalElemLoop w φHat_q J_q (fun q ↦ S_m q e) (fun q ↦ S_c q e) (B e)
        (scatterAdd (ι e) MC.1 MC_e.1, scatterAdd (ι e) MC.2 MC_e.2)) (0, 0) := by rfl

/-- Algorithm 1 (`classicalAssemblage`) computes `assembleGlobal` of `quadLocalMassMatrix` and
`quadLocalConductivityMatrix`. -/
theorem classicalAssemblage_eq_assembleGlobal {I loc elem quad : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ}
    (ι : elem → loc → I) (w : quad → ℝ) (φHat_q : quad → loc → ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (S_m S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    classicalAssemblage ι w φHat_q J_q S_m S_c B =
      (assembleGlobal ι (fun e ↦ quadLocalMassMatrix w (fun q ↦ S_m q e) φHat_q (B e).det),
       assembleGlobal ι (fun e ↦ quadLocalConductivityMatrix w (fun q ↦ S_c q e) J_q (B e))) := by
  let f₁ : elem → Matrix I I ℝ := fun e ↦ Matrix.of fun i j ↦
    ∑ p ∈ Finset.univ.filter (fun p ↦ ι e p = i),
      ∑ q ∈ Finset.univ.filter (fun q ↦ ι e q = j),
        quadLocalMassMatrix w (fun q ↦ S_m q e) φHat_q (B e).det p q
  let f₂ : elem → Matrix I I ℝ := fun e ↦ Matrix.of fun i j ↦
    ∑ p ∈ Finset.univ.filter (fun p ↦ ι e p = i),
      ∑ q ∈ Finset.univ.filter (fun q ↦ ι e q = j),
        quadLocalConductivityMatrix w (fun q ↦ S_c q e) J_q (B e) p q
  have hstep : (fun (MC : Matrix I I ℝ × Matrix I I ℝ) (e : elem) ↦
      let MC_e := classicalElemLoop w φHat_q J_q (fun q ↦ S_m q e) (fun q ↦ S_c q e) (B e)
      (scatterAdd (ι e) MC.1 MC_e.1, scatterAdd (ι e) MC.2 MC_e.2)) =
      fun MC e ↦ (MC.1 + f₁ e, MC.2 + f₂ e) := by
    funext MC e; rw [classicalElemLoop_eq_quadLocal]
    exact Prod.ext (by ext i j; rfl) (by ext i j; rfl)
  rw [classicalAssemblage_def, hstep, list_foldl_add_pair, zero_add, zero_add,
    Finset.sum_map_toList, Finset.sum_map_toList]
  refine Prod.ext ?_ ?_ <;> (ext i j; simp [f₁, f₂, assembleGlobal_apply, Matrix.sum_apply])

/-- Reference basis evaluation matrix `Φ = [φ̂_1, …, φ̂_{n_q}] : Matrix loc quad R`. -/
def refBasisEvalMatrix {loc quad R : Type*} (φHat_q : quad → loc → R) : Matrix loc quad R :=
  colStack φHat_q

/-- Definitional unfolding of `refBasisEvalMatrix`. -/
theorem refBasisEvalMatrix_def {loc quad R : Type*} (φHat_q : quad → loc → R) :
    refBasisEvalMatrix φHat_q = colStack φHat_q := by rfl

/-- Entrywise evaluation of `refBasisEvalMatrix`. -/
@[simp, grind =] theorem refBasisEvalMatrix_apply {loc quad R : Type*}
    (φHat_q : quad → loc → R) (p : loc) (q : quad) :
    refBasisEvalMatrix φHat_q p q = φHat_q q p := by
  rw [refBasisEvalMatrix_def, colStack_apply]

/-- Column `q` of `refBasisEvalMatrix φHat_q` equals `φHat_q q`. -/
@[simp] theorem col_refBasisEvalMatrix {loc quad R : Type*} (φHat_q : quad → loc → R) (q : quad) :
    (refBasisEvalMatrix φHat_q).col q = φHat_q q := by
  rw [refBasisEvalMatrix_def, col_colStack]

/-- Mass quadrature basis matrix `Q_m = Φ ⊙ Φ : Matrix (loc × loc) quad R` (Algorithm 2, Line 2). -/
def massQuadBasisMatrix {loc quad R : Type*} [Mul R]
    (φHat_q : quad → loc → R) : Matrix (loc × loc) quad R :=
  (refBasisEvalMatrix φHat_q).khatriRao (refBasisEvalMatrix φHat_q)

/-- Definitional unfolding of `massQuadBasisMatrix`. -/
theorem massQuadBasisMatrix_def {loc quad R : Type*} [Mul R] (φHat_q : quad → loc → R) :
    massQuadBasisMatrix φHat_q =
      (refBasisEvalMatrix φHat_q).khatriRao (refBasisEvalMatrix φHat_q) := by rfl

/-- Entrywise evaluation of `massQuadBasisMatrix`. -/
@[simp, grind =] theorem massQuadBasisMatrix_apply {loc quad R : Type*} [Mul R]
    (φHat_q : quad → loc → R) (pq : loc × loc) (q : quad) :
    massQuadBasisMatrix φHat_q pq q = φHat_q q pq.1 * φHat_q q pq.2 := by
  rw [massQuadBasisMatrix_def, Matrix.khatriRao_apply, refBasisEvalMatrix_apply,
    refBasisEvalMatrix_apply]

/-- Conductivity quadrature basis matrix `Q_c = [J_1 ⊗ J_1, …, J_{n_q} ⊗ J_{n_q}]`
(Algorithm 2, Line 3). -/
def condQuadBasisMatrix {loc quad d R : Type*} [Mul R]
    (J_q : quad → Matrix loc d R) : Matrix (loc × loc) (quad × (d × d)) R :=
  blockRow fun q ↦ J_q q ⊗ₖ J_q q

/-- Definitional unfolding of `condQuadBasisMatrix`. -/
theorem condQuadBasisMatrix_def {loc quad d R : Type*} [Mul R] (J_q : quad → Matrix loc d R) :
    condQuadBasisMatrix J_q = blockRow fun q ↦ J_q q ⊗ₖ J_q q := by rfl

/-- Entrywise evaluation of `condQuadBasisMatrix`. -/
@[simp, grind =] theorem condQuadBasisMatrix_apply {loc quad d R : Type*} [Mul R]
    (J_q : quad → Matrix loc d R) (pq : loc × loc) (qrs : quad × (d × d)) :
    condQuadBasisMatrix J_q pq qrs = J_q qrs.1 pq.1 qrs.2.1 * J_q qrs.1 pq.2 qrs.2.2 := by
  rw [condQuadBasisMatrix_def, blockRow_apply, Matrix.kroneckerMap_apply]

/-- Element Jacobian absolute-determinant vector `b_e = |det(B_e)|` (Algorithm 2, Line 4). -/
noncomputable def elemAbsDetVec {elem : Type*} {d : ℕ}
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : elem → ℝ := fun e ↦ |(B e).det|

/-- Definitional unfolding of `elemAbsDetVec`. -/
theorem elemAbsDetVec_def {elem : Type*} {d : ℕ} (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    elemAbsDetVec B = fun e ↦ |(B e).det| := by rfl

/-- Entrywise evaluation of `elemAbsDetVec`. -/
@[simp, grind =] theorem elemAbsDetVec_apply {elem : Type*} {d : ℕ}
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) : elemAbsDetVec B e = |(B e).det| := by rfl

/-- Stacked element metric matrix `W = [vec(A_1), …, vec(A_{n_e})]` (Algorithm 2, Line 4). -/
noncomputable def elemMetricStack {elem : Type*} {d : ℕ}
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d × Fin d) elem ℝ :=
  colStack fun e ↦ (elemMetricMatrix (B e)).vec

/-- Definitional unfolding of `elemMetricStack`. -/
theorem elemMetricStack_def {elem : Type*} {d : ℕ} (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    elemMetricStack B = colStack fun e ↦ (elemMetricMatrix (B e)).vec := by rfl

/-- Entrywise evaluation of `elemMetricStack`. -/
@[simp, grind =] theorem elemMetricStack_apply {elem : Type*} {d : ℕ}
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (rs : Fin d × Fin d) (e : elem) :
    elemMetricStack B rs e = elemMetricMatrix (B e) rs.2 rs.1 := by
  rw [elemMetricStack_def, colStack_apply]; rfl

/-- Coefficient evaluation matrix `S_{q,e} = coeff(F_e(x̂_q))` (Algorithm 2, Line 5). -/
def coeffSampleMatrix {quad elem : Type*} {d : ℕ} (coeff : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : elem → EuclideanSpace ℝ (Fin d)) (B : elem → Matrix (Fin d) (Fin d) ℝ)
    (xHat : quad → EuclideanSpace ℝ (Fin d)) : Matrix quad elem ℝ :=
  Matrix.of fun q e ↦ coeff (affineElemMap (a e) (B e) (xHat q))

/-- Definitional unfolding of `coeffSampleMatrix`. -/
theorem coeffSampleMatrix_def {quad elem : Type*} {d : ℕ} (coeff : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : elem → EuclideanSpace ℝ (Fin d)) (B : elem → Matrix (Fin d) (Fin d) ℝ)
    (xHat : quad → EuclideanSpace ℝ (Fin d)) : coeffSampleMatrix coeff a B xHat =
      Matrix.of fun q e ↦ coeff (affineElemMap (a e) (B e) (xHat q)) := by rfl

/-- Entrywise evaluation of `coeffSampleMatrix`. -/
@[simp, grind =] theorem coeffSampleMatrix_apply {quad elem : Type*} {d : ℕ}
    (coeff : EuclideanSpace ℝ (Fin d) → ℝ) (a : elem → EuclideanSpace ℝ (Fin d))
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (xHat : quad → EuclideanSpace ℝ (Fin d))
    (q : quad) (e : elem) :
    coeffSampleMatrix coeff a B xHat q e = coeff (affineElemMap (a e) (B e) (xHat q)) := by rfl

/-- Hadamard quadrature weight matrix `Λ = S ⊙ (w bᵀ)` (Algorithm 2, Lines 6–7). -/
def quadWeightMatrix {quad elem R : Type*} [Mul R]
    (S : Matrix quad elem R) (w : quad → R) (b : elem → R) : Matrix quad elem R :=
  S ⊙ Matrix.vecMulVec w b

/-- Definitional unfolding of `quadWeightMatrix`. -/
theorem quadWeightMatrix_def {quad elem R : Type*} [Mul R]
    (S : Matrix quad elem R) (w : quad → R) (b : elem → R) :
    quadWeightMatrix S w b = S ⊙ Matrix.vecMulVec w b := by rfl

/-- Entrywise evaluation of `quadWeightMatrix`. -/
@[simp, grind =] theorem quadWeightMatrix_apply {quad elem R : Type*} [Mul R]
    (S : Matrix quad elem R) (w : quad → R) (b : elem → R) (q : quad) (e : elem) :
    quadWeightMatrix S w b q e = S q e * (w q * b e) := by rfl

/-- Two-pass diagonal scaling factorization `diag(w) * S * diag(b) = quadWeightMatrix S w b`. -/
theorem quadWeightMatrix_eq_diagonal_mul {quad elem R : Type*} [CommSemiring R]
    [Fintype quad] [Fintype elem] [DecidableEq quad] [DecidableEq elem]
    (S : Matrix quad elem R) (w : quad → R) (b : elem → R) :
    Matrix.diagonal w * S * Matrix.diagonal b = quadWeightMatrix S w b :=
  diagonal_mul_mul_diagonal_eq_hadamard_vecMulVec w S b

/-- Constant-coefficient specialization `quadWeightMatrix (const c₀) w b = c₀ • (w bᵀ)`. -/
theorem quadWeightMatrix_const {quad elem R : Type*} [Semiring R]
    (c₀ : R) (w : quad → R) (b : elem → R) :
    quadWeightMatrix (Matrix.of fun (_ : quad) (_ : elem) ↦ c₀) w b = c₀ • Matrix.vecMulVec w b :=
  const_hadamard_vecMulVec c₀ w b

/-- Stacked vectorized element mass matrices `V_m = Q_m Λ_m` (Algorithm 2, Lines 8 & 10). -/
noncomputable def alternativeMassCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (loc × loc) elem ℝ :=
  massQuadBasisMatrix φHat_q * quadWeightMatrix S_m w (elemAbsDetVec B)

/-- Definitional unfolding of `alternativeMassCols`. -/
theorem alternativeMassCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : alternativeMassCols w φHat_q S_m B =
      massQuadBasisMatrix φHat_q * quadWeightMatrix S_m w (elemAbsDetVec B) := by rfl

/-- Stacked vectorized element conductivity matrices `V_c = Q_c (Λ_c ⊙ W)` (Algorithm 2,
Lines 9 & 11). -/
noncomputable def alternativeCondCols {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix (loc × loc) elem ℝ :=
  condQuadBasisMatrix J_q *
    ((quadWeightMatrix S_c w (elemAbsDetVec B)).khatriRao (elemMetricStack B))

/-- Definitional unfolding of `alternativeCondCols`. -/
theorem alternativeCondCols_def {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : alternativeCondCols w J_q S_c B =
      condQuadBasisMatrix J_q *
        ((quadWeightMatrix S_c w (elemAbsDetVec B)).khatriRao (elemMetricStack B)) := by rfl

/-- **Algorithm 2 (`alternativeAssemblage`)**: loop-free Khatri–Rao matrix-product formation of all
vectorized local mass and conductivity matrices (supporting matrix-specific quadrature rules
`quad_m`, `quad_c` and weights `w_m`, `w_c`) followed by global scatter-assembly. -/
noncomputable def alternativeAssemblage {I loc elem quad_m quad_c : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad_m] [Fintype quad_c] {d : ℕ}
    (ι : elem → loc → I) (w_m : quad_m → ℝ) (w_c : quad_c → ℝ)
    (φHat_q : quad_m → loc → ℝ) (J_q : quad_c → Matrix loc (Fin d) ℝ)
    (S_m : Matrix quad_m elem ℝ) (S_c : Matrix quad_c elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) : Matrix I I ℝ × Matrix I I ℝ :=
  let V_m := alternativeMassCols w_m φHat_q S_m B
  let V_c := alternativeCondCols w_c J_q S_c B
  (assembleGlobal ι (fun e ↦ (Matrix.vecLinearEquiv ℝ loc loc).symm (V_m.col e)),
   assembleGlobal ι (fun e ↦ (Matrix.vecLinearEquiv ℝ loc loc).symm (V_c.col e)))

/-- Definitional unfolding of `alternativeAssemblage`. -/
theorem alternativeAssemblage_def {I loc elem quad_m quad_c : Type*} [DecidableEq I]
    [Fintype elem] [Fintype loc] [Fintype quad_m] [Fintype quad_c] {d : ℕ}
    (ι : elem → loc → I) (w_m : quad_m → ℝ) (w_c : quad_c → ℝ)
    (φHat_q : quad_m → loc → ℝ) (J_q : quad_c → Matrix loc (Fin d) ℝ)
    (S_m : Matrix quad_m elem ℝ) (S_c : Matrix quad_c elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeAssemblage ι w_m w_c φHat_q J_q S_m S_c B =
      (assembleGlobal ι (fun e ↦ (Matrix.vecLinearEquiv ℝ loc loc).symm
        ((alternativeMassCols w_m φHat_q S_m B).col e)),
       assembleGlobal ι (fun e ↦ (Matrix.vecLinearEquiv ℝ loc loc).symm
        ((alternativeCondCols w_c J_q S_c B).col e))) := by rfl

/-- **Loop-free mass matrix formation identity**: `alternativeMassCols` stacks the vectorizations
of `quadLocalMassMatrix` across all mesh elements. -/
theorem alternativeMassCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeMassCols w φHat_q S_m B =
      colStack fun e ↦ (quadLocalMassMatrix w (fun q ↦ S_m q e) φHat_q (B e).det).vec := by
  rw [alternativeMassCols_def, massQuadBasisMatrix_def,
    ← colStack_vec_sum_smul_vecMulVec, colStack_ext_iff]
  intro e; rw [quadLocalMassMatrix_def]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [col_refBasisEvalMatrix, quadWeightMatrix_apply, elemAbsDetVec_apply]; congr 1; ring

/-- Column `e` of `alternativeMassCols` equals `(quadLocalMassMatrix ...).vec`. -/
theorem col_alternativeMassCols_eq_vec_quadLocalMassMatrix
    {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (φHat_q : quad → loc → ℝ) (S_m : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    (alternativeMassCols w φHat_q S_m B).col e =
      (quadLocalMassMatrix w (fun q ↦ S_m q e) φHat_q (B e).det).vec := by
  rw [alternativeMassCols_eq_colStack, col_colStack]

/-- **Loop-free conductivity matrix formation identity**: `alternativeCondCols` stacks the
vectorizations of `quadLocalConductivityMatrix` across all mesh elements. -/
theorem alternativeCondCols_eq_colStack {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeCondCols w J_q S_c B =
      colStack fun e ↦ (quadLocalConductivityMatrix w (fun q ↦ S_c q e) J_q (B e)).vec := by
  rw [alternativeCondCols_def, condQuadBasisMatrix_def, elemMetricStack_def,
    ← colStack_vec_sum_smul_mul_mul_transpose, colStack_ext_iff]
  intro e; rw [quadLocalConductivityMatrix_def]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [quadWeightMatrix_apply, elemAbsDetVec_apply]; congr 1; ring

/-- Column `e` of `alternativeCondCols` equals `(quadLocalConductivityMatrix ...).vec`. -/
theorem col_alternativeCondCols_eq_vec_quadLocalConductivityMatrix
    {loc quad elem : Type*} [Fintype quad] {d : ℕ}
    (w : quad → ℝ) (J_q : quad → Matrix loc (Fin d) ℝ) (S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) (e : elem) :
    (alternativeCondCols w J_q S_c B).col e =
      (quadLocalConductivityMatrix w (fun q ↦ S_c q e) J_q (B e)).vec := by
  rw [alternativeCondCols_eq_colStack, col_colStack]

/-- Reduction of `alternativeAssemblage` with matrix-specific quadrature rules `(quad_m, w_m)` and
`(quad_c, w_c)` to `assembleGlobal` of `quadLocalMassMatrix` and `quadLocalConductivityMatrix`. -/
theorem alternativeAssemblage_eq_assembleGlobal
    {I loc elem quad_m quad_c : Type*} [DecidableEq I] [Fintype elem] [Fintype loc]
    [Fintype quad_m] [Fintype quad_c] {d : ℕ}
    (ι : elem → loc → I) (w_m : quad_m → ℝ) (w_c : quad_c → ℝ)
    (φHat_q : quad_m → loc → ℝ) (J_q : quad_c → Matrix loc (Fin d) ℝ)
    (S_m : Matrix quad_m elem ℝ) (S_c : Matrix quad_c elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeAssemblage ι w_m w_c φHat_q J_q S_m S_c B =
      (assembleGlobal ι (fun e ↦ quadLocalMassMatrix w_m (fun q ↦ S_m q e) φHat_q (B e).det),
       assembleGlobal ι (fun e ↦ quadLocalConductivityMatrix w_c (fun q ↦ S_c q e) J_q (B e))) := by
  rw [alternativeAssemblage_def]
  simp_rw [col_alternativeMassCols_eq_vec_quadLocalMassMatrix,
    col_alternativeCondCols_eq_vec_quadLocalConductivityMatrix, Matrix.vecLinearEquiv_symm_vec]

/-- **Equivalence of Algorithm 2 and Algorithm 1** for arbitrary variable coefficients `S_m, S_c`,
mesh Jacobians `B`, shared quadrature weights `w`, and finite element order `loc`. -/
theorem alternativeAssemblage_eq_classicalAssemblage
    {I loc elem quad : Type*} [DecidableEq I] [Fintype elem] [Fintype loc] [Fintype quad] {d : ℕ}
    (ι : elem → loc → I) (w : quad → ℝ) (φHat_q : quad → loc → ℝ)
    (J_q : quad → Matrix loc (Fin d) ℝ) (S_m S_c : Matrix quad elem ℝ)
    (B : elem → Matrix (Fin d) (Fin d) ℝ) :
    alternativeAssemblage ι w w φHat_q J_q S_m S_c B =
      classicalAssemblage ι w φHat_q J_q S_m S_c B := by
  rw [alternativeAssemblage_eq_assembleGlobal, classicalAssemblage_eq_assembleGlobal]

/-- **End-to-end exactness of Algorithm 2**: when `m` and `c` are constant on each element, the
reference basis `φHat` has polynomial degree `≤ k` (`1 ≤ k`) on an open reference element `THat`,
`(w_m, xHat_m)` is exact of degree `2 * k` on `THat`, and `(w_c, xHat_c)` is exact of degree
`2 * (k - 1)` on `THat`, `alternativeAssemblage` equals
`(globalMassMatrix Ω m φ, globalConductivityMatrix Ω c φ)`. -/
theorem alternativeAssemblage_eq_globalMatrices_of_const_exact
    {I loc elem quad_m quad_c : Type*} [DecidableEq I] [Fintype elem] [Fintype loc]
    [Fintype quad_m] [Fintype quad_c]
    {d k : ℕ} (hk : 1 ≤ k) {THat : Set (EuclideanSpace ℝ (Fin d))} (hTHat : IsOpen THat)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : elem → Set (EuclideanSpace ℝ (Fin d))}
    {a : elem → EuclideanSpace ℝ (Fin d)} {B : elem → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ e, (B e).det ≠ 0) (hTe : ∀ e, T e = affineElemMap (a e) (B e) '' THat)
    (hT_disj : Pairwise (AEDisjoint volume on T)) (hT_union : (⋃ e, T e) =ᵐ[volume] Ω)
    {ι : elem → loc → I} (hι_inj : ∀ e, Function.Injective (ι e))
    {m c : EuclideanSpace ℝ (Fin d) → ℝ} {m₀ c₀ : ℝ}
    (hm : ∀ e, ∀ x ∈ T e, m x = m₀) (hc : ∀ e, ∀ x ∈ T e, c x = c₀)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, φ i x = 0)
    {φHat : loc → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφHat_pull : ∀ e p, ∀ y ∈ THat, φ (ι e p) (affineElemMap (a e) (B e) y) = φHat p y)
    {P : loc → MvPolynomial (Fin d) ℝ} (hP_deg : ∀ p : loc, (P p).totalDegree ≤ k)
    (hP_eq : ∀ p : loc, ∀ y ∈ THat, φHat p y = MvPolynomial.eval y.ofLp (P p))
    {w_m : quad_m → ℝ} {xHat_m : quad_m → EuclideanSpace ℝ (Fin d)}
    (hxHat_m : ∀ q : quad_m, xHat_m q ∈ THat)
    (hquad_m : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * k →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad_m, w_m q * MvPolynomial.eval (xHat_m q).ofLp Q)
    {w_c : quad_c → ℝ} {xHat_c : quad_c → EuclideanSpace ℝ (Fin d)}
    (hxHat_c : ∀ q : quad_c, xHat_c q ∈ THat)
    (hquad_c : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ 2 * (k - 1) →
      (∫ y in THat, MvPolynomial.eval y.ofLp Q) =
        ∑ q : quad_c, w_c q * MvPolynomial.eval (xHat_c q).ofLp Q)
    (hm_int : ∀ i j : I, IntegrableOn (fun x ↦ m x * φ j x * φ i x) Ω)
    (hc_int : ∀ i j : I, IntegrableOn (fun x ↦ c x * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ j) x) (gradient (φ i) x)) Ω) :
    alternativeAssemblage ι w_m w_c (fun q p ↦ φHat p (xHat_m q))
        (fun q ↦ basisJacobian φHat (xHat_c q))
        (coeffSampleMatrix m a B xHat_m) (coeffSampleMatrix c a B xHat_c) B =
      (globalMassMatrix Ω m φ, globalConductivityMatrix Ω c φ) := by
  have hT_meas : ∀ e, MeasurableSet (T e) := fun e ↦
    hTe e ▸ measurableSet_image_affineElemMap (a e) (hB e) hTHat.measurableSet
  have hsupp_grad : ∀ e i, i ∉ Set.range (ι e) → ∀ x ∈ T e, gradient (φ i) x = 0 :=
    fun e i hi x hx ↦ by
      have hopen : IsOpen (T e) := hTe e ▸ isOpen_image_affineElemMap (a e) (hB e) hTHat
      have hev : φ i =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) (hsupp e i hi)
      ext r; rw [gradient_eucl_apply, Filter.EventuallyEq.fderiv_eq hev, ← gradient_eucl_apply,
        gradient_fun_const, PiLp.zero_apply]
  rw [alternativeAssemblage_eq_assembleGlobal,
    globalMassMatrix_eq_assembleGlobal hT_meas hT_disj hT_union hι_inj hsupp hm_int,
    globalConductivityMatrix_eq_assembleGlobal hT_meas hT_disj hT_union hι_inj hsupp_grad hc_int]
  refine Prod.ext (congrArg (assembleGlobal ι) (funext fun e ↦ ?_))
    (congrArg (assembleGlobal ι) (funext fun e ↦ ?_))
  · have hφ_eval : (fun q p ↦ φHat p (xHat_m q)) =
        fun q p ↦ φ (ι e p) (affineElemMap (a e) (B e) (xHat_m q)) := by
      ext q p; exact (hφHat_pull e p (xHat_m q) (hxHat_m q)).symm
    rw [hφ_eval]
    exact quadLocalMassMatrix_eq_exactLocalMassMatrix_of_poly_exact hTHat.measurableSet
      (hB e) (hTe e) (hm e) hP_deg (fun p y hy ↦ (hφHat_pull e p y hy).trans (hP_eq p y hy))
      hxHat_m hquad_m
  · have hJ_eval : (fun q ↦ basisJacobian φHat (xHat_c q)) =
        fun q ↦ basisJacobian (fun p ↦ φ (ι e p) ∘ affineElemMap (a e) (B e)) (xHat_c q) := by
      ext q p r; simp only [basisJacobian_apply, gradient_eucl_apply]
      have hev : φHat p =ᶠ[nhds (xHat_c q)] (φ (ι e p) ∘ affineElemMap (a e) (B e)) :=
        Filter.eventuallyEq_of_mem (hTHat.mem_nhds (hxHat_c q))
          fun y hy ↦ (hφHat_pull e p y hy).symm
      rw [Filter.EventuallyEq.fderiv_eq hev]
    rw [hJ_eval]
    exact quadLocalConductivityMatrix_eq_exactLocalConductivityMatrix_of_poly_exact hk hTHat
      (hB e) (hTe e) (hc e) hP_deg (fun p y hy ↦ (hφHat_pull e p y hy).trans (hP_eq p y hy))
      hxHat_c hquad_c

end Algorithms1And2

attribute [nolint defsWithUnderscore]
  dofRestriction scatterAdd assembleGlobal affineElemLin affineElemMap basisJacobian
  elemAbsDetVec elemMetricMatrix refBasisEvalMatrix exactLocalMassMatrix
  exactLocalConductivityMatrix classicalElemLoop classicalAssemblage massQuadBasisMatrix
  quadLocalMassMatrix condQuadBasisMatrix quadLocalConductivityMatrix quadWeightMatrix
  coeffSampleMatrix alternativeMassCols elemMetricStack alternativeCondCols
  alternativeAssemblage triangleEdgeMatrix

end Papers.arxiv_2204_03893
