module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Finite-Dimensional Linear Algebra and Control Preliminaries

This module develops the finite-dimensional inner-product, controllability, Hurwitz stabilization,
and $2 \times 2$ block-operator similarity results used in Yusen Meng and Hongyinping Feng,
*"Boundary Stabilization and Observation of a Multi-dimensional Unstable Heat Equation"*
(`unstable_heat.tex`, `arXiv:2203.12847`):

1. **Gram matrix positive definiteness and invertibility**: on a real inner product space $E$,
   linear independence of a finite family $v_1, \dots, v_m \in E$ implies positive definiteness
   and nonvanishing determinant of its Gram matrix $(\langle v_i, v_j \rangle)_{1 \le i,j \le m}$.
2. **Block-diagonal controllability criterion**: for a block-diagonal matrix
   $\Lambda_N = \mathrm{diag}(\lambda_1 I_{n_1}, \dots, \lambda_p I_{n_p})$ with pairwise distinct
   real eigenvalues $\lambda_1, \dots, \lambda_p$ and a matrix $F_N \in \mathbb{R}^{N \times N}$
   whose diagonal blocks $P_j \in \mathbb{R}^{n_j \times n_j}$ satisfy $\det P_j \neq 0$, the
   pair $(\Lambda_N, F_N)$ is controllable via the Popov–Belevitch–Hautus test.
3. **Continuous-time Hurwitz stabilization of controllable pairs**: given any controllable pair
   $(A, B)$ over $\mathbb{R}$, Kleinman's feedback gain $L = -B^\top W^{-1}$ constructed from the
   controllability Gramian $W = \int_0^1 e^{-v A} B B^\top e^{-v A^\top}\,dv$ renders $A + B L$
   Hurwitz-stable.
4. **Block-triangular operator similarity algebra**: invertible upper and lower shear
   equivalences on product Banach spaces used in state-feedback and observer decoupling.

## Main declarations

- `gramMatrix`, `gramMatrix_posDef_of_linearIndependent`,
  `gramMatrix_det_ne_zero_of_linearIndependent`.
- `isControllable_of_blockDiagonal_det_ne_zero`: block-diagonal controllability criterion.
- `exists_isHurwitzStable_add_mul_of_isControllable`: Hurwitz pole-placement stabilization for
  controllable real matrix pairs.
- `upperShearEquiv`, `lowerShearEquiv`: invertible shear transformations on product spaces.

## Source correspondence

Corresponds to `unstable_heat.tex` (`arXiv:2203.12847`):
- **Section 2 (, lines 438–452)** & **Section 3 (,
  lines 720–726)**: `exists_isHurwitzStable_add_mul_of_isControllable`.
- **Section 3 (–, lines 755–774)** & **Section 4
  (–, lines 874–901)**:
  `upperShearEquiv`, `lowerShearEquiv`.
- **Appendix (, lines 1344–1380)**: `gramMatrix`,
  `gramMatrix_posDef_of_linearIndependent`, `gramMatrix_det_ne_zero_of_linearIndependent`.
- **Appendix (, lines 1404–1483)**:
  `isControllable_of_blockDiagonal_det_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_12847

/-! ### 1. Gram Matrix Invertibility from Linear Independence -/

section GramMatrixBasic

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix `G_{ij} = ⟪v i, v j⟫_ℝ` of a family of vectors in a real inner
product space. -/
def gramMatrix (v : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ

/-- Definitional expansion of `gramMatrix`. -/
theorem gramMatrix_def (v : ι → E) :
    gramMatrix v = Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ := rfl

@[simp, grind =]
lemma gramMatrix_apply (v : ι → E) (i j : ι) :
    gramMatrix v i j = ⟪v i, v j⟫_ℝ := rfl

/-- The Gram matrix of any family in a real inner product space is symmetric. -/
theorem isSymm_gramMatrix (v : ι → E) : (gramMatrix v).IsSymm := by
  ext i j
  simp [real_inner_comm]

end GramMatrixBasic

section GramMatrixFintype

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Quadratic-form identity `c ⬝ᵥ (gramMatrix v *ᵥ c) = ‖∑ i, c i • v i‖ ^ 2`. -/
theorem dotProduct_gramMatrix_mulVec (v : ι → E) (c : ι → ℝ) :
    c ⬝ᵥ (gramMatrix v *ᵥ c) = ‖∑ i : ι, c i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end GramMatrixFintype

section GramMatrixFinite

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]

/-- The Gram matrix of any finite family in a real inner product space is positive semidefinite. -/
theorem posSemidef_gramMatrix (v : ι → E) : (gramMatrix v).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm], fun c ↦ ?_⟩
  rw [star_trivial, dotProduct_gramMatrix_mulVec]
  exact sq_nonneg _

/-- The Gram matrix of a linearly independent finite family in a real inner product space is
positive definite. -/
theorem gramMatrix_posDef_of_linearIndependent {v : ι → E} (hv : LinearIndependent ℝ v) :
    (gramMatrix v).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, real_inner_comm], fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_gramMatrix_mulVec]
  refine sq_pos_of_ne_zero fun hnorm ↦ hc ?_
  ext i
  exact Fintype.linearIndependent_iff.mp hv c (norm_eq_zero.mp hnorm) i

end GramMatrixFinite

section GramMatrixFintypeDet

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a linearly independent finite family in a real inner product space has
nonzero determinant. -/
theorem gramMatrix_det_ne_zero_of_linearIndependent {v : ι → E}
    (hv : LinearIndependent ℝ v) :
    (gramMatrix v).det ≠ 0 :=
  (gramMatrix_posDef_of_linearIndependent hv).det_pos.ne'

end GramMatrixFintypeDet

/-! ### 2. Block-Diagonal Controllability Criterion (Appendix Lemma 6.2) -/

section BlockDiagSubmatrix

variable {n p : Type*}

/-- The diagonal block of a matrix `F : Matrix n n R` restricted to the fiber
`{i : n // block i = r}`. -/
def blockDiagSubmatrix {R : Type*} (block : n → p) (F : Matrix n n R) (r : p) :
    Matrix {i : n // block i = r} {i : n // block i = r} R :=
  F.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `blockDiagSubmatrix`. -/
theorem blockDiagSubmatrix_def {R : Type*} (block : n → p) (F : Matrix n n R) (r : p) :
    blockDiagSubmatrix block F r = F.submatrix Subtype.val Subtype.val := rfl

@[simp]
theorem blockDiagSubmatrix_apply {R : Type*} (block : n → p) (F : Matrix n n R) (r : p)
    (i j : {i : n // block i = r}) :
    blockDiagSubmatrix block F r i j = F i.1 j.1 := rfl

end BlockDiagSubmatrix

section BlockControllability

variable {n p : Type*} [Fintype n] [DecidableEq n] [DecidableEq p]

/-- **Block-diagonal controllability criterion**:
Suppose `Λ = Matrix.diagonal (eig ∘ block)` is block-diagonal with distinct block eigenvalues
(`Function.Injective eig`), and every diagonal block `blockDiagSubmatrix block F r` of
`F : Matrix n n ℝ` has nonzero determinant. Then `(Λ, F)` is controllable. -/
theorem isControllable_of_blockDiagonal_det_ne_zero
    (block : n → p) (eig : p → ℝ) (heig : Function.Injective eig)
    (F : Matrix n n ℝ) (hdet : ∀ r : p, (blockDiagSubmatrix block F r).det ≠ 0) :
    (Matrix.diagonal (eig ∘ block)).IsControllable F := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro μ v hv hv_eig hv_F
  have hzero : v = 0 := by
    ext i
    have hrow_i : (eig (block i) : ℂ) * v i = μ * v i := by
      have h := congrFun hv_eig i
      simpa [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul] using h
    by_cases hvi : v i = 0
    · exact hvi
    · exfalso
      have hμ : (eig (block i) : ℂ) = μ := mul_right_cancel₀ hvi hrow_i
      let r : p := block i
      let vr : {j : n // block j = r} → ℂ := fun j ↦ v j.1
      have hvr_ne : vr ≠ 0 := fun h0 ↦ hvi (congrFun h0 ⟨i, rfl⟩)
      have hv_off : ∀ j : n, block j ≠ r → v j = 0 := by
        intro j hjr
        have hrow_j : (eig (block j) : ℂ) * v j = μ * v j := by
          have h := congrFun hv_eig j
          simpa [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Matrix.map_apply, Pi.smul_apply,
            smul_eq_mul] using h
        by_contra hvj
        have hμj : (eig (block j) : ℂ) = μ := mul_right_cancel₀ hvj hrow_j
        have heq : eig (block j) = eig r := Complex.ofReal_injective (hμj.trans hμ.symm)
        exact hjr (heig heq)
      let Pr : Matrix {j : n // block j = r} {j : n // block j = r} ℂ :=
        (blockDiagSubmatrix block F r).map (algebraMap ℝ ℂ)
      have hPr_mul : Prᵀ *ᵥ vr = 0 := by
        ext k
        have hFk := congrFun hv_F k.1
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          Pi.zero_apply] at hFk ⊢
        have hsplit : ∑ x : n, (algebraMap ℝ ℂ (F x k.1)) * v x =
            ∑ x : {j : n // block j = r}, (algebraMap ℝ ℂ (F x.1 k.1)) * v x.1 := by
          rw [← Finset.sum_subtype (Finset.univ.filter fun x : n ↦ block x = r)
            (fun x ↦ by simp) (fun x ↦ (algebraMap ℝ ℂ (F x k.1)) * v x)]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
          have hbx : block x ≠ r := by simpa using hx
          simp [hv_off x hbx]
        simpa [Pr, vr, blockDiagSubmatrix, Matrix.submatrix_apply] using hsplit.symm.trans hFk
      have hdet_Pr : Prᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose]
        have hmap : Pr.det = algebraMap ℝ ℂ (blockDiagSubmatrix block F r).det :=
          (RingHom.map_det (algebraMap ℝ ℂ) (blockDiagSubmatrix block F r)).symm
        rw [hmap]
        exact Complex.ofReal_ne_zero.mpr (hdet r)
      have hvr_zero : vr = 0 := by
        have hunit : IsUnit Prᵀ := (Matrix.isUnit_iff_isUnit_det Prᵀ).mpr (Ne.isUnit hdet_Pr)
        have h := congrArg (fun M ↦ M *ᵥ vr) hunit.val_inv_mul
        rw [← Matrix.mulVec_mulVec, hPr_mul, Matrix.mulVec_zero, Matrix.one_mulVec] at h
        exact h.symm
      exact hvr_ne hvr_zero
  exact hv hzero

end BlockControllability

/-! ### 3. Continuous-Time Hurwitz Stabilization of Controllable Pairs -/

section PoleAssignment

variable {n m : Type*} [Fintype n]

private lemma star_dotProduct_mulVec_pos_of_posDef {W : Matrix n n ℝ} (hW : W.PosDef)
    {v : n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (W.map Complex.ofReal *ᵥ v)).re := by
  let x : n → ℝ := fun i ↦ (v i).re
  let y : n → ℝ := fun i ↦ (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have hre : (star v ⬝ᵥ (W.map Complex.ofReal *ᵥ v)).re =
      x ⬝ᵥ (W *ᵥ x) + y ⬝ᵥ (W *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hre]
  have hx_nn : 0 ≤ x ⬝ᵥ (W *ᵥ x) := by
    simpa [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nn : 0 ≤ y ⬝ᵥ (W *ᵥ y) := by
    simpa [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg y
  rcases hxy_ne with hx | hy
  · have hx_pos : 0 < x ⬝ᵥ (W *ᵥ x) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_pos hx
    linarith
  · have hy_pos : 0 < y ⬝ᵥ (W *ᵥ y) := by
      simpa [star_trivial] using hW.dotProduct_mulVec_pos hy
    linarith

private lemma star_dotProduct_mul_transpose_mulVec_nonneg [Fintype m]
    (M : Matrix n m ℝ) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ ((M * Mᵀ).map Complex.ofReal *ᵥ v)).re := by
  let u : m → ℂ := (Mᵀ.map Complex.ofReal) *ᵥ v
  have heq : star v ⬝ᵥ ((M * Mᵀ).map Complex.ofReal *ᵥ v) = star u ⬝ᵥ u := by
    have hmap : (M * Mᵀ).map Complex.ofReal = M.map Complex.ofReal * Mᵀ.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hmap, ← Matrix.mulVec_mulVec]
    change star v ⬝ᵥ (M.map Complex.ofReal *ᵥ u) = star u ⬝ᵥ u
    have hstar : star u = (star v) ᵥ* (M.map Complex.ofReal) := by
      ext j; simp [u, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [Matrix.dotProduct_mulVec, ← hstar]
  rw [heq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  nlinarith [sq_nonneg (u j).re, sq_nonneg (u j).im]

private lemma isControllable_neg_left [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B) :
    (-A).IsControllable B := by
  rw [Matrix.isControllable_real_iff_pbh] at hctrl ⊢
  intro μ v hv hv_eig hv_B
  refine hctrl (-μ) v hv ?_ hv_B
  have hneg : (-A)ᵀ.map (algebraMap ℝ ℂ) = -(Aᵀ.map (algebraMap ℝ ℂ)) := by
    ext i j; simp
  rw [hneg, Matrix.neg_mulVec, neg_eq_iff_add_eq_zero] at hv_eig
  rw [← sub_eq_zero]
  convert hv_eig using 1
  ext i
  simp [sub_eq_add_neg, add_comm]

/-- **Continuous-time Hurwitz stabilization of controllable pairs**:
For any controllable real matrix pair `(A, B)`, there exists a feedback gain matrix
`L : Matrix m n ℝ` (specifically `L = -Bᵀ * W⁻¹` where
`W = continuousControllabilityGramian (-A) B 1`) such that `A + B * L` is Hurwitz-stable. -/
theorem exists_isHurwitzStable_add_mul_of_isControllable [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (hctrl : A.IsControllable B) :
    ∃ L : Matrix m n ℝ, (A + B * L).IsHurwitzStable := by
  let W : Matrix n n ℝ := Matrix.continuousControllabilityGramian (-A) B 1
  have hW_pd : W.PosDef :=
    (isControllable_neg_left hctrl).posDef_continuousControllabilityGramian zero_lt_one
  have hW_symm : Wᵀ = W := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hW_pd.posSemidef.isHermitian i) j
  have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr (Ne.isUnit hW_pd.det_pos.ne')
  let Winv : Matrix n n ℝ := hW_unit.unit⁻¹.val
  have hWinv_mul : Winv * W = 1 := hW_unit.val_inv_mul
  have hmul_Winv : W * Winv = 1 := hW_unit.mul_val_inv
  have hWinv_symm : Winvᵀ = Winv := by
    have h1 : Winvᵀ * W = 1 := by
      calc Winvᵀ * W = Winvᵀ * Wᵀ := by rw [hW_symm]
        _ = (W * Winv)ᵀ := (Matrix.transpose_mul W Winv).symm
        _ = 1 := by rw [hmul_Winv, Matrix.transpose_one]
    calc Winvᵀ = Winvᵀ * (W * Winv) := by rw [hmul_Winv, Matrix.mul_one]
      _ = (Winvᵀ * W) * Winv := (Matrix.mul_assoc _ _ _).symm
      _ = Winv := by rw [h1, Matrix.one_mul]
  let L : Matrix m n ℝ := -(Bᵀ * Winv)
  refine ⟨L, ?_⟩
  suffices htr : (A + B * L)ᵀ.IsHurwitzStable by
    simpa [Matrix.transpose_transpose] using htr.transpose
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv hv_eig
  have hlyap : (-A) * W + W * (-A)ᵀ =
      NormedSpace.exp ((1 : ℝ) • (-A)) * (B * Bᵀ) * NormedSpace.exp ((1 : ℝ) • (-A)ᵀ) - B * Bᵀ :=
    Matrix.mul_continuousControllabilityGramian_add_mul_transpose (-A) B 1
  let E : Matrix n m ℝ := NormedSpace.exp ((1 : ℝ) • (-A)) * B
  have hEEt : E * Eᵀ =
      NormedSpace.exp ((1 : ℝ) • (-A)) * (B * Bᵀ) * NormedSpace.exp ((1 : ℝ) • (-A)ᵀ) := by
    dsimp [E]
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.exp_transpose,
      Matrix.transpose_smul]
    simp
  have hcl_lyap : (A + B * L) * W + W * (A + B * L)ᵀ = -(B * Bᵀ + E * Eᵀ) := by
    have hBLW : B * L * W = -(B * Bᵀ) := by
      dsimp [L]
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hWinv_mul,
        Matrix.mul_one]
    have htrBL : (B * L)ᵀ = -(Winv * B * Bᵀ) := by
      dsimp [L]
      rw [Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
        hWinv_symm, Matrix.transpose_transpose]
    have hWBLt : W * (B * L)ᵀ = -(B * Bᵀ) := by
      rw [htrBL, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul_Winv, Matrix.one_mul]
    have hAW : A * W + W * Aᵀ = B * Bᵀ - E * Eᵀ := by
      rw [← hEEt] at hlyap
      ext i j
      have hij := congrFun (congrFun hlyap i) j
      simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
        Matrix.neg_apply, Matrix.sub_apply] at hij ⊢
      linarith
    calc (A + B * L) * W + W * (A + B * L)ᵀ
        = (A * W + W * Aᵀ) + B * L * W + W * (B * L)ᵀ := by
            rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
      _ = (B * Bᵀ - E * Eᵀ) + (-(B * Bᵀ)) + (-(B * Bᵀ)) := by rw [hAW, hBLW, hWBLt]
      _ = -(B * Bᵀ + E * Eᵀ) := by abel
  let Mcl : Matrix n n ℂ := (A + B * L).map Complex.ofReal
  let Wc : Matrix n n ℂ := W.map Complex.ofReal
  have hv_eig' : Mclᵀ *ᵥ v = μ • v := by
    have htr_map : Mclᵀ = (A + B * L)ᵀ.map (algebraMap ℝ ℂ) := rfl
    rwa [htr_map]
  have hv_star : Mclᴴ *ᵥ star v = star μ • star v := by
    ext i
    have h := congrFun hv_eig' i
    have hconj := congrArg star h
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
      smul_eq_mul, star_sum, star_mul', Pi.star_apply, Matrix.conjTranspose_apply] at hconj ⊢
    convert hconj using 1
  have hquad1 : star v ⬝ᵥ ((Mcl * Wc + Wc * Mclᵀ) *ᵥ v) =
      (μ + star μ) * (star v ⬝ᵥ (Wc *ᵥ v)) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hterm1 : star v ⬝ᵥ (Mcl *ᵥ (Wc *ᵥ v)) = star μ * (star v ⬝ᵥ (Wc *ᵥ v)) := by
      calc star v ⬝ᵥ (Mcl *ᵥ (Wc *ᵥ v))
          = ((star v) ᵥ* Mcl) ⬝ᵥ (Wc *ᵥ v) := Matrix.dotProduct_mulVec (star v) Mcl (Wc *ᵥ v)
        _ = (Mclᴴ *ᵥ star v) ⬝ᵥ (Wc *ᵥ v) := by
            congr 1; ext j
            simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
              Matrix.conjTranspose_apply, RCLike.star_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hre : (starRingEnd ℂ) (Mcl i j) = Mcl i j := by
              simp [Mcl, Complex.conj_ofReal]
            rw [hre, mul_comm]
        _ = (star μ • star v) ⬝ᵥ (Wc *ᵥ v) := by rw [hv_star]
        _ = star μ * (star v ⬝ᵥ (Wc *ᵥ v)) := smul_dotProduct _ _ _
    have hterm2 : star v ⬝ᵥ (Wc *ᵥ (Mclᵀ *ᵥ v)) = μ * (star v ⬝ᵥ (Wc *ᵥ v)) := by
      rw [hv_eig', Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hterm1, hterm2]
    ring
  have hmap_lyap : Mcl * Wc + Wc * Mclᵀ =
      -((B * Bᵀ).map Complex.ofReal + (E * Eᵀ).map Complex.ofReal) := by
    have h := congrArg (Matrix.map · Complex.ofReal) hcl_lyap
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Mcl, Wc, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.neg_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_neg] at hij ⊢
    exact hij
  have hquad2 : (star v ⬝ᵥ ((Mcl * Wc + Wc * Mclᵀ) *ᵥ v)).re ≤ 0 := by
    rw [hmap_lyap, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
      Complex.neg_re, Complex.add_re]
    linarith [star_dotProduct_mul_transpose_mulVec_nonneg B v,
      star_dotProduct_mul_transpose_mulVec_nonneg E v]
  have hre_sum : (μ + star μ).re = 2 * μ.re := by simp; ring
  have him_sum : (μ + star μ).im = 0 := by simp
  have hprod_re : ((μ + star μ) * (star v ⬝ᵥ (Wc *ᵥ v))).re =
      2 * μ.re * (star v ⬝ᵥ (Wc *ᵥ v)).re := by
    rw [Complex.mul_re, hre_sum, him_sum, zero_mul, sub_zero]
  have hquad2_prod : 2 * μ.re * (star v ⬝ᵥ (Wc *ᵥ v)).re ≤ 0 := by
    rwa [hquad1, hprod_re] at hquad2
  have hpos : 0 < (star v ⬝ᵥ (Wc *ᵥ v)).re := star_dotProduct_mulVec_pos_of_posDef hW_pd hv
  have hre_le : μ.re ≤ 0 := by nlinarith
  rcases lt_or_eq_of_le hre_le with hlt | heq0
  · exact hlt
  · exfalso
    have hboth_zero : (star v ⬝ᵥ ((B * Bᵀ).map Complex.ofReal *ᵥ v)).re = 0 := by
      have hquad2' : (star v ⬝ᵥ ((Mcl * Wc + Wc * Mclᵀ) *ᵥ v)).re = 0 := by
        rw [hquad1, hprod_re, heq0]; ring
      rw [hmap_lyap, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
        Complex.neg_re, Complex.add_re] at hquad2'
      have hb_nn := star_dotProduct_mul_transpose_mulVec_nonneg B v
      have he_nn := star_dotProduct_mul_transpose_mulVec_nonneg E v
      linarith
    have hBtv : (Bᵀ.map Complex.ofReal) *ᵥ v = 0 := by
      let u : m → ℂ := (Bᵀ.map Complex.ofReal) *ᵥ v
      have heq : (star v ⬝ᵥ ((B * Bᵀ).map Complex.ofReal *ᵥ v)).re =
          ∑ j : m, ((u j).re ^ 2 + (u j).im ^ 2) := by
        have hmap : (B * Bᵀ).map Complex.ofReal = B.map Complex.ofReal * Bᵀ.map Complex.ofReal := by
          ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [hmap, ← Matrix.mulVec_mulVec]
        change (star v ⬝ᵥ (B.map Complex.ofReal *ᵥ u)).re = _
        have hstar : star u = (star v) ᵥ* (B.map Complex.ofReal) := by
          ext j; simp [u, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        rw [Matrix.dotProduct_mulVec, ← hstar]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq] at hboth_zero
      ext j
      have hj_sq : (u j).re ^ 2 + (u j).im ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp hboth_zero j
          (Finset.mem_univ j)
      have hre0 : (u j).re = 0 := by nlinarith [sq_nonneg (u j).re, sq_nonneg (u j).im]
      have him0 : (u j).im = 0 := by nlinarith [sq_nonneg (u j).re, sq_nonneg (u j).im]
      exact Complex.ext hre0 him0
    have hAtv : (Aᵀ.map Complex.ofReal) *ᵥ v = μ • v := by
      have hsplit : (A + B * L)ᵀ.map (algebraMap ℝ ℂ) =
          Aᵀ.map Complex.ofReal + Lᵀ.map Complex.ofReal * Bᵀ.map Complex.ofReal := by
        ext i j; simp [Matrix.add_apply, Matrix.mul_apply, Complex.ofReal_add, Complex.ofReal_sum,
          Complex.ofReal_mul]
      rw [hsplit, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hBtv, Matrix.mulVec_zero,
        add_zero] at hv_eig
      exact hv_eig
    exact (Matrix.isControllable_real_iff_pbh.mp hctrl) μ v hv hAtv hBtv

end PoleAssignment

/-! ### 4. Invertible Block Shear Equivalences -/

section ShearEquiv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The upper-triangular invertible shear transformation `𝕊(f, g) = (f + S g, g)` on `X × Y`
for a bounded linear operator `S : Y →L[ℝ] X`. -/
def upperShearEquiv (S : Y →L[ℝ] X) : (X × Y) ≃L[ℝ] (X × Y) where
  toFun p := (p.1 + S p.2, p.2)
  invFun p := (p.1 - S p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_add_add_comm]
  map_smul' c p := by ext <;> simp [smul_add]
  continuous_toFun := (continuous_fst.add (S.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (S.continuous.comp continuous_snd)).prodMk continuous_snd

@[simp]
theorem upperShearEquiv_apply (S : Y →L[ℝ] X) (p : X × Y) :
    upperShearEquiv S p = (p.1 + S p.2, p.2) := rfl

@[simp]
theorem upperShearEquiv_symm_apply (S : Y →L[ℝ] X) (p : X × Y) :
    (upperShearEquiv S).symm p = (p.1 - S p.2, p.2) := rfl

/-- The lower-triangular invertible shear transformation `𝕋(f, g) = (f, g - R f)` on `X × Y`
for a bounded linear operator `R : X →L[ℝ] Y`. -/
def lowerShearEquiv (R : X →L[ℝ] Y) : (X × Y) ≃L[ℝ] (X × Y) where
  toFun p := (p.1, p.2 - R p.1)
  invFun p := (p.1, p.2 + R p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    ext
    · rfl
    · change p.2 + q.2 - R (p.1 + q.1) = (p.2 - R p.1) + (q.2 - R q.1)
      rw [map_add]
      abel
  map_smul' c p := by ext <;> simp [smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (R.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (R.continuous.comp continuous_fst))

@[simp]
theorem lowerShearEquiv_apply (R : X →L[ℝ] Y) (p : X × Y) :
    lowerShearEquiv R p = (p.1, p.2 - R p.1) := rfl

@[simp]
theorem lowerShearEquiv_symm_apply (R : X →L[ℝ] Y) (p : X × Y) :
    (lowerShearEquiv R).symm p = (p.1, p.2 + R p.1) := rfl

end ShearEquiv

end Papers.arxiv_2203_12847
