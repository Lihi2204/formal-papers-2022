module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2212_07642.Defs

/-!
# LQR and Block Jacobi Determinant Formula (`arXiv:2212.07642v1`, Section 4)

This module formalizes Section 4, Theorem 2, and the determinant formula of Corollary 1 of
Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`):

1. **Decomposition $\mathcal{I}_s = T - sQ$ and state-control correspondence**
   (`LQRSystem.jacobiT`, `LQRSystem.jacobiQ`, `LQRSystem.stateToControlMatrix`,
   `LQRSystem.resolveMatrix`, `LQRSystem.jacobiT_eq_stateToControl_factorization`,
   `LQRSystem.two_mul_functionalQuad_eq_jacobiMatrix_eval`, `LQRSystem.kerEndpointEquivState`).
2. **Evaluation at $s = 0$, Sylvester determinant identity, and $\det T$**
   (`LQRSystem.flow1_at_zero`, `LQRSystem.flow2_at_zero`, `LQRSystem.flow3_at_zero`,
   `LQRSystem.flow4_at_zero`, `LQRSystem.det_flow3_at_zero`, `LQRSystem.det_stateToControlMatrix`,
   `det_one_add_mul_comm`, `LQRSystem.det_jacobiT`).
3. **Three-term recurrence, Lemma 5, Theorem 2, and Corollary 1 (determinant formula)**
   (`LQRSystem.flow3_sub_Gamma_mul_flow1`, `LQRSystem.jacobiS_mul_flow3_add_jacobiR_mul_flow3`,
   `LQRSystem.jacobiMatrixPoly`, `LQRSystem.flow3Poly`, `LQRSystem.det_jacobiMatrixPoly`,
   `LQRSystem.associated_flow3Poly_det_jacobiMatrixPoly`,
   `LQRSystem.det_jacobiMatrix`, `LQRSystem.thm_det`, `cor_det_blockJacobiMatrix`).
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset Polynomial

noncomputable section

/-! ### 1. Block-matrix combinators, tridiagonal Fin sums, and Sylvester's identity -/

private def ofBlocks {R ι₁ ι₂ : Type*} {n : ℕ}
    (A : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    Matrix (ι₁ × Fin n) (ι₂ × Fin n) R :=
  Matrix.of fun p q ↦ A p.1 q.1 p.2 q.2

private def ofRowBlocks {R ι : Type*} {n : ℕ}
    (A : ι → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (ι × Fin n) R :=
  Matrix.of fun a q ↦ A q.1 a q.2

private theorem ofBlocks_ext {R ι₁ ι₂ : Type*} {n : ℕ}
    {A B : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R} (h : ∀ i j, A i j = B i j) :
    ofBlocks A = ofBlocks B := by
  ext ⟨i, a⟩ ⟨j, b⟩; exact congrFun (congrFun (h i j) a) b

private theorem ofRowBlocks_ext {R ι : Type*} {n : ℕ}
    {A B : ι → Matrix (Fin n) (Fin n) R} (h : ∀ j, A j = B j) :
    ofRowBlocks A = ofRowBlocks B := by
  ext a ⟨j, b⟩; exact congrFun (congrFun (h j) a) b

private theorem ofBlocks_add {R ι₁ ι₂ : Type*} [Add R] {n : ℕ}
    (A B : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    ofBlocks A + ofBlocks B = ofBlocks fun i j ↦ A i j + B i j := rfl

private theorem ofBlocks_sub {R ι₁ ι₂ : Type*} [Sub R] {n : ℕ}
    (A B : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    ofBlocks A - ofBlocks B = ofBlocks fun i j ↦ A i j - B i j := rfl

private theorem ofBlocks_smul {R S ι₁ ι₂ : Type*} [SMul S R] {n : ℕ}
    (c : S) (A : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    c • ofBlocks A = ofBlocks fun i j ↦ c • A i j := rfl

private theorem ofBlocks_transpose {R ι₁ ι₂ : Type*} {n : ℕ}
    (A : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    (ofBlocks A)ᵀ = ofBlocks fun i j ↦ (A j i)ᵀ := rfl

private theorem ofBlocks_mul {R ι₁ ι₂ ι₃ : Type*} [Semiring R] [Fintype ι₂] {n : ℕ}
    (A : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) (B : ι₂ → ι₃ → Matrix (Fin n) (Fin n) R) :
    ofBlocks A * ofBlocks B = ofBlocks fun i k ↦ ∑ j : ι₂, A i j * B j k := by
  ext ⟨i, a⟩ ⟨k, b⟩
  simp only [ofBlocks, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.sum_apply]

private theorem ofRowBlocks_mul_ofBlocks {R ι₁ ι₂ : Type*} [Semiring R] [Fintype ι₁] {n : ℕ}
    (A : ι₁ → Matrix (Fin n) (Fin n) R) (B : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) :
    ofRowBlocks A * ofBlocks B = ofRowBlocks fun k ↦ ∑ j : ι₁, A j * B j k := by
  ext a ⟨k, b⟩
  simp only [ofRowBlocks, ofBlocks, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.sum_apply]

private theorem ofRowBlocks_transpose_mul_self {R ι : Type*} [Semiring R] {n : ℕ}
    (A B : ι → Matrix (Fin n) (Fin n) R) :
    (ofRowBlocks A)ᵀ * ofRowBlocks B = ofBlocks fun i j ↦ (A i)ᵀ * B j := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

private theorem ofRowBlocks_mul_transpose {R ι : Type*} [Semiring R] [Fintype ι] {n : ℕ}
    (A B : ι → Matrix (Fin n) (Fin n) R) :
    ofRowBlocks A * (ofRowBlocks B)ᵀ = ∑ j : ι, A j * (B j)ᵀ := by
  ext a b
  simp only [ofRowBlocks, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.sum_apply]

private theorem curry_ofBlocks_mulVec {R ι₁ ι₂ : Type*} [Semiring R] [Fintype ι₂] {n : ℕ}
    (A : ι₁ → ι₂ → Matrix (Fin n) (Fin n) R) (x : ι₂ → Fin n → R) (i : ι₁) :
    Function.curry (ofBlocks A *ᵥ Function.uncurry x) i = ∑ j : ι₂, A i j *ᵥ x j := by
  ext a
  simp only [Function.curry_apply, ofBlocks, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.of_apply, Function.uncurry_apply_pair, Finset.sum_apply]

private theorem ofRowBlocks_mulVec {R ι : Type*} [Semiring R] [Fintype ι] {n : ℕ}
    (A : ι → Matrix (Fin n) (Fin n) R) (x : ι → Fin n → R) :
    ofRowBlocks A *ᵥ Function.uncurry x = ∑ j : ι, A j *ᵥ x j := by
  ext a
  simp only [ofRowBlocks, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
    Function.uncurry_apply_pair, Finset.sum_apply]

private theorem sum_tridiagonal_fin {M : Type*} [AddCommMonoid M] {N : ℕ}
    (f : Fin N → M) (i : Fin N)
    (hzero : ∀ k : Fin N, k.val ≠ i.val → k.val + 1 ≠ i.val → i.val + 1 ≠ k.val → f k = 0) :
    ∑ k : Fin N, f k =
      f i + (if h0 : i.val = 0 then 0 else f ⟨i.val - 1, by omega⟩) +
        (if h1 : i.val + 1 < N then f ⟨i.val + 1, h1⟩ else 0) := by
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 < N
  · rw [dite_eq_left h0, dite_eq_left h1, add_zero]
    let i₁ : Fin N := ⟨i.val + 1, h1⟩
    have hii₁ : i₁ ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii₁, Finset.mem_univ i₁⟩)]
    rw [Finset.sum_eq_zero fun k hk ↦ hzero k
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h))
      (by omega)
      (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)), add_zero]
  · rw [dite_eq_left h0, dite_eq_right h1, add_zero, add_zero]
    exact Finset.sum_eq_single i
      (fun k _ hki ↦ hzero k (fun h ↦ hki (Fin.ext h)) (by omega) (by omega))
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  · simp only [h0, h1, ↓reduceDIte]
    let i₀ : Fin N := ⟨i.val - 1, by omega⟩
    let i₁ : Fin N := ⟨i.val + 1, h1⟩
    have hii₀ : i₀ ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
    have hii₁ : i₁ ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    have hi₁i₀ : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₀] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i₀⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hi₁i₀, Finset.mem_erase.mpr ⟨hii₁, Finset.mem_univ i₁⟩⟩)]
    rw [Finset.sum_eq_zero fun k hk ↦ hzero k
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).1
        (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Fin.ext (by dsimp [i₀]; omega)))
      (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)), add_zero, add_assoc]
  · simp only [h0, h1, ↓reduceDIte, add_zero]
    let i₀ : Fin N := ⟨i.val - 1, by omega⟩
    have hii₀ : i₀ ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i₀⟩)]
    rw [Finset.sum_eq_zero fun k hk ↦ hzero k
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext (by dsimp [i₀]; omega)))
      (by omega), add_zero]

private theorem det_of_blockUpperTriangular {R : Type*} [CommRing R] {N n : ℕ}
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) R)
    (hM : ∀ p q : Fin N × Fin n, q.1 < p.1 → M p q = 0) :
    M.det = ∏ k : Fin N, (Matrix.of fun a b : Fin n ↦ M (k, a) (k, b)).det := by
  have hbt : M.BlockTriangular Prod.fst := fun p q h ↦ hM p q h
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : { p : Fin N × Fin n // Prod.fst p = k } ≃ Fin n :=
    { toFun := fun p ↦ p.1.2
      invFun := fun a ↦ ⟨(k, a), rfl⟩
      left_inv := fun ⟨⟨i, a⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self e]; rfl

private theorem det_of_blockLowerTriangular {R : Type*} [CommRing R] {N n : ℕ}
    (M : Matrix (Fin N × Fin n) (Fin N × Fin n) R)
    (hM : ∀ p q : Fin N × Fin n, p.1 < q.1 → M p q = 0) :
    M.det = ∏ k : Fin N, (Matrix.of fun a b : Fin n ↦ M (k, a) (k, b)).det := by
  rw [← Matrix.det_transpose, det_of_blockUpperTriangular Mᵀ (fun p q h ↦ hM q p h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Matrix.det_transpose]; rfl

/-- Sylvester's determinant identity (Weinstein--Aronszajn identity, Section 4, lines 815--823):
$\det(I + A B) = \det(I + B A)$. -/
theorem det_one_add_mul_comm {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (1 + A * B).det = (1 + B * A).det := by
  have h1 := Matrix.det_fromBlocks_one₁₁ (-A) B (1 : Matrix κ κ R)
  have h2 := Matrix.det_fromBlocks_one₂₂ (1 : Matrix ι ι R) (-A) B
  rw [Matrix.mul_neg, sub_neg_eq_add] at h1
  rw [Matrix.neg_mul, sub_neg_eq_add] at h2
  exact h2.symm.trans h1

private theorem isUnit_det_one_add_transpose_mul {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (A : Matrix κ ι ℝ) :
    IsUnit (1 + Aᵀ * A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 + Aᵀ * A)).mpr hdet
  have hdot : dotProduct v ((1 + Aᵀ * A) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose] at hdot
  have hv_nonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hAv_nonneg : 0 ≤ dotProduct (A *ᵥ v) (A *ᵥ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ v) i)
  have hv_zero : dotProduct v v = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hv_zero
  exact hv_ne (funext fun i ↦ mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))

private theorem blockJacobiMatrix_eq_ofBlocks {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    blockJacobiMatrix S R =
      ofBlocks fun i j ↦
        if i.val = j.val then S i
        else if i.val + 1 = j.val then R i
        else if j.val + 1 = i.val then (R j)ᵀ
        else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockJacobiMatrix_apply, ofBlocks, Matrix.of_apply]
  split_ifs <;> rfl

namespace LQRSystem

variable {n : ℕ}

/-! ### 2. Decomposition $\mathcal{I}_s = T - sQ$ and state-control factorization -/

/-- The $s = 0$ tridiagonal block Jacobi matrix $T = \mathcal{I}_0$ associated to the control
energy $\frac{1}{2} \sum_{i=0}^N |u_i|^2$ (Section 4, lines 718--724). -/
def jacobiT (sys : LQRSystem n) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  sys.jacobiMatrix N 0

theorem jacobiT_def (sys : LQRSystem n) (N : ℕ) :
    sys.jacobiT N = sys.jacobiMatrix N 0 := by rfl

/-- The block-diagonal state weight matrix $Q = \mathrm{diag}(Q_1, \dots, Q_N)$ on
`Fin N × Fin n` (Section 4, line 721). -/
def jacobiQ (sys : LQRSystem n) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then sys.Q (p.1.val + 1) p.2 q.2 else 0

theorem jacobiQ_def (sys : LQRSystem n) (N : ℕ) :
    sys.jacobiQ N =
      Matrix.of fun p q ↦ if p.1 = q.1 then sys.Q (p.1.val + 1) p.2 q.2 else 0 := by rfl

@[simp]
theorem jacobiQ_apply (sys : LQRSystem n) (N : ℕ) (p q : Fin N × Fin n) :
    sys.jacobiQ N p q = if p.1 = q.1 then sys.Q (p.1.val + 1) p.2 q.2 else 0 := by rfl

private theorem jacobiQ_eq_ofBlocks (sys : LQRSystem n) (N : ℕ) :
    sys.jacobiQ N =
      ofBlocks fun i j : Fin N ↦ if i.val = j.val then sys.Q (i.val + 1) else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [jacobiQ_apply, ofBlocks, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> rfl

/-- Decomposition $\mathcal{I}_s = T - sQ$ (Section 4, line 721). -/
theorem jacobiMatrix_eq_jacobiT_sub_smul_jacobiQ (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    sys.jacobiMatrix N s = sys.jacobiT N - s • sys.jacobiQ N := by
  rw [jacobiT_def, jacobiMatrix_def, jacobiMatrix_def, blockJacobiMatrix_eq_ofBlocks,
    blockJacobiMatrix_eq_ofBlocks, jacobiQ_eq_ofBlocks, ofBlocks_smul, ofBlocks_sub]
  refine ofBlocks_ext fun i j ↦ ?_
  by_cases hij : i.val = j.val <;> simp [hij, jacobiS_def]

/-- The block lower-bidiagonal state-to-control matrix $L$ reconstructing $(u_0, \dots, u_{N-1})$
from $(x_1, \dots, x_N)$ via $u_k = B_k^{-1}(x_{k+1} - P_k^{k+1} x_k)$
(Section 4, lines 787--795). -/
def stateToControlMatrix (sys : LQRSystem n) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun p q ↦
    if p.1.val = q.1.val then (sys.B p.1.val)⁻¹ p.2 q.2
    else if q.1.val + 1 = p.1.val then
      (-(sys.B p.1.val)⁻¹ * sys.propagator p.1.val (p.1.val + 1)) p.2 q.2
    else 0

theorem stateToControlMatrix_def (sys : LQRSystem n) (N : ℕ) :
    sys.stateToControlMatrix N =
      Matrix.of fun p q ↦
        if p.1.val = q.1.val then (sys.B p.1.val)⁻¹ p.2 q.2
        else if q.1.val + 1 = p.1.val then
          (-(sys.B p.1.val)⁻¹ * sys.propagator p.1.val (p.1.val + 1)) p.2 q.2
        else 0 := by rfl

@[simp]
theorem stateToControlMatrix_apply (sys : LQRSystem n) (N : ℕ) (p q : Fin N × Fin n) :
    sys.stateToControlMatrix N p q =
      if p.1.val = q.1.val then (sys.B p.1.val)⁻¹ p.2 q.2
      else if q.1.val + 1 = p.1.val then
        (-(sys.B p.1.val)⁻¹ * sys.propagator p.1.val (p.1.val + 1)) p.2 q.2
      else 0 := by rfl

private def stateToControlBlock (sys : LQRSystem n) {N : ℕ} (i j : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  if i.val = j.val then (sys.B i.val)⁻¹
  else if j.val + 1 = i.val then -(sys.B i.val)⁻¹ * sys.propagator i.val (i.val + 1)
  else 0

private theorem stateToControlMatrix_eq_ofBlocks (sys : LQRSystem n) (N : ℕ) :
    sys.stateToControlMatrix N = ofBlocks sys.stateToControlBlock := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [stateToControlMatrix_apply, ofBlocks, stateToControlBlock, Matrix.of_apply]
  split_ifs <;> rfl

/-- The $n \times nN$ constraint-resolution matrix $F_N$ expressing $u_N = F_N(u_0, \dots, u_{N-1})$
on $\ker E^{N+1}$ via $j$-th block column $-B_N^{-1} P_{j+1}^{N+1} B_j$
(Section 2, equations `(9)`--`(10)` and Section 4, lines 799--808). -/
def resolveMatrix (sys : LQRSystem n) (N : ℕ) :
    Matrix (Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun a q ↦
    (-(sys.B N)⁻¹ * sys.propagator (q.1.val + 1) (N + 1) * sys.B q.1.val) a q.2

theorem resolveMatrix_def (sys : LQRSystem n) (N : ℕ) :
    sys.resolveMatrix N =
      Matrix.of fun a q ↦
        (-(sys.B N)⁻¹ * sys.propagator (q.1.val + 1) (N + 1) * sys.B q.1.val) a q.2 := by rfl

@[simp]
theorem resolveMatrix_apply (sys : LQRSystem n) (N : ℕ) (a : Fin n) (q : Fin N × Fin n) :
    sys.resolveMatrix N a q =
      (-(sys.B N)⁻¹ * sys.propagator (q.1.val + 1) (N + 1) * sys.B q.1.val) a q.2 := by rfl

private def resolveBlock (sys : LQRSystem n) {N : ℕ} (j : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(sys.B N)⁻¹ * sys.propagator (j.val + 1) (N + 1) * sys.B j.val

private theorem resolveMatrix_eq_ofRowBlocks (sys : LQRSystem n) (N : ℕ) :
    sys.resolveMatrix N = ofRowBlocks sys.resolveBlock := rfl

/-- The $i$-th block component of $L x$ is $B_i^{-1} x_i - B_i^{-1} P_i^{i+1} x_{i-1}$
(with $x_{-1} = 0$). -/
theorem curry_stateToControlMatrix_mulVec (sys : LQRSystem n) {N : ℕ}
    (x : Fin N → Fin n → ℝ) (i : Fin N) :
    Function.curry (sys.stateToControlMatrix N *ᵥ Function.uncurry x) i =
      (sys.B i.val)⁻¹ *ᵥ x i -
        if h0 : i.val = 0 then 0
        else ((sys.B i.val)⁻¹ * sys.propagator i.val (i.val + 1)) *ᵥ
          x ⟨i.val - 1, by omega⟩ := by
  rw [stateToControlMatrix_eq_ofBlocks, curry_ofBlocks_mulVec,
    sum_tridiagonal_fin (fun j ↦ sys.stateToControlBlock i j *ᵥ x j) i]
  · have h1 : (if h1 : i.val + 1 < N then
        sys.stateToControlBlock i ⟨i.val + 1, h1⟩ *ᵥ x ⟨i.val + 1, h1⟩ else 0) = 0 := by
      split_ifs with h1
      · have hne2 : i.val + 1 + 1 ≠ i.val := by omega
        simp [stateToControlBlock, hne2]
      · rfl
    rw [h1, add_zero]
    by_cases h0 : i.val = 0
    · simp [stateToControlBlock, h0]
    · have hne : i.val ≠ i.val - 1 := by omega
      have hsucc : i.val - 1 + 1 = i.val := by omega
      simp [stateToControlBlock, h0, hne, hsucc, sub_eq_add_neg, neg_mulVec]
  · intro k hk1 hk2 _
    simp [stateToControlBlock, Ne.symm hk1, hk2]

/-- The product $F_N L$ telescopes to the single terminal block $-B_N^{-1} P_N^{N+1}$ in column
$N - 1$ and $0$ in all preceding block columns. -/
theorem resolveMatrix_mul_stateToControlMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.resolveMatrix N * sys.stateToControlMatrix N =
      Matrix.of fun a q ↦
        if q.1.val + 1 = N then
          (-(sys.B N)⁻¹ * sys.propagator N (N + 1)) a q.2
        else 0 := by
  have hrhs :
      (Matrix.of fun a (q : Fin N × Fin n) ↦
        if q.1.val + 1 = N then (-(sys.B N)⁻¹ * sys.propagator N (N + 1)) a q.2 else 0) =
      ofRowBlocks fun j : Fin N ↦
        if j.val + 1 = N then -(sys.B N)⁻¹ * sys.propagator N (N + 1) else 0 := by
    ext a ⟨j, b⟩; simp only [ofRowBlocks, Matrix.of_apply]; split_ifs <;> rfl
  rw [hrhs, resolveMatrix_eq_ofRowBlocks, stateToControlMatrix_eq_ofBlocks,
    ofRowBlocks_mul_ofBlocks]
  refine ofRowBlocks_ext fun j ↦ ?_
  rw [sum_tridiagonal_fin (fun i ↦ sys.resolveBlock i * sys.stateToControlBlock i j) j]
  · have h0 : (if h0 : j.val = 0 then 0
        else sys.resolveBlock (⟨j.val - 1, by omega⟩ : Fin N) *
          sys.stateToControlBlock ⟨j.val - 1, by omega⟩ j) = 0 := by
      by_cases h0 : j.val = 0
      · rw [dite_eq_left h0]
      · rw [dite_eq_right h0]
        have hne1 : j.val - 1 ≠ j.val := by omega
        have hne2 : j.val + 1 ≠ j.val - 1 := by omega
        simp [stateToControlBlock, hne1, hne2]
    rw [h0, add_zero]
    have hdiag : sys.resolveBlock j * sys.stateToControlBlock j j =
        -(sys.B N)⁻¹ * sys.propagator (j.val + 1) (N + 1) := by
      simp only [stateToControlBlock, ↓reduceIte, resolveBlock, Matrix.mul_assoc,
        mul_nonsing_inv _ (h.isUnit_det_B j.val), Matrix.mul_one]
    rw [hdiag]
    by_cases hj : j.val + 1 = N
    · simp [hj]
    · have hjlt : j.val + 1 < N := by omega
      have hne : j.val + 1 ≠ j.val := by omega
      simp only [hj, ↓reduceIte, hjlt, ↓reduceDIte, stateToControlBlock, hne, resolveBlock]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sys.B (j.val + 1)),
        mul_nonsing_inv _ (h.isUnit_det_B (j.val + 1)), Matrix.one_mul,
        sys.propagator_mul h (j.val + 1) (j.val + 1 + 1) (N + 1), neg_add_cancel]
  · intro i hi1 _ hi3
    simp [stateToControlBlock, hi1, hi3]

/-- Evaluating $(F_N L) x$ extracts $-B_N^{-1} P_N^{N+1} x_{N-1}$ (for $N > 0$). -/
theorem resolveMatrix_mul_stateToControlMatrix_mulVec {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (x : Fin N → Fin n → ℝ) :
    (sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ Function.uncurry x =
      if hN : 0 < N then
        (-(sys.B N)⁻¹ * sys.propagator N (N + 1)) *ᵥ x ⟨N - 1, by omega⟩
      else 0 := by
  have hmat : sys.resolveMatrix N * sys.stateToControlMatrix N =
      ofRowBlocks fun j : Fin N ↦
        if j.val + 1 = N then -(sys.B N)⁻¹ * sys.propagator N (N + 1) else 0 := by
    rw [sys.resolveMatrix_mul_stateToControlMatrix h N]
    ext a ⟨j, b⟩; simp only [ofRowBlocks, Matrix.of_apply]; split_ifs <;> rfl
  rw [hmat, ofRowBlocks_mulVec]
  by_cases hN : 0 < N
  · simp only [hN, ↓reduceDIte]
    let jN : Fin N := ⟨N - 1, by omega⟩
    rw [Finset.sum_eq_single jN]
    · have hjN : jN.val + 1 = N := by dsimp [jN]; omega
      simp [hjN, jN]
    · intro j _ hjjN
      have hj : j.val + 1 ≠ N := fun h ↦ hjjN (Fin.ext (by dsimp [jN]; omega))
      simp [hj]
    · intro hjN; exact (hjN (Finset.mem_univ jN)).elim
  · simp only [hN, ↓reduceDIte]
    have hN0 : N = 0 := by omega
    subst hN0; simp

/-- Matrix factorization $T = L^T (I + F_N^T F_N) L$ (Section 4, line 807). -/
theorem jacobiT_eq_stateToControl_factorization {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiT N =
      (sys.stateToControlMatrix N)ᵀ *
        (1 + (sys.resolveMatrix N)ᵀ * sys.resolveMatrix N) *
        sys.stateToControlMatrix N := by
  have hexpand :
      (sys.stateToControlMatrix N)ᵀ *
        (1 + (sys.resolveMatrix N)ᵀ * sys.resolveMatrix N) *
        sys.stateToControlMatrix N =
      (sys.stateToControlMatrix N)ᵀ * sys.stateToControlMatrix N +
        (sys.resolveMatrix N * sys.stateToControlMatrix N)ᵀ *
          (sys.resolveMatrix N * sys.stateToControlMatrix N) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hFL : sys.resolveMatrix N * sys.stateToControlMatrix N =
      ofRowBlocks fun j : Fin N ↦
        if j.val + 1 = N then -(sys.B N)⁻¹ * sys.propagator N (N + 1) else 0 := by
    rw [sys.resolveMatrix_mul_stateToControlMatrix h N]
    ext a ⟨j, b⟩; simp only [ofRowBlocks, Matrix.of_apply]; split_ifs <;> rfl
  rw [hexpand, hFL, ofRowBlocks_transpose_mul_self, stateToControlMatrix_eq_ofBlocks,
    ofBlocks_transpose, ofBlocks_mul, ofBlocks_add, jacobiT_def, jacobiMatrix_def,
    blockJacobiMatrix_eq_ofBlocks]
  refine ofBlocks_ext fun i j ↦ ?_
  have hprod_next (m : ℕ) :
      (-(sys.B m)⁻¹ * sys.propagator m (m + 1))ᵀ *
        (-(sys.B m)⁻¹ * sys.propagator m (m + 1)) =
      (sys.propagator m (m + 1))ᵀ * sys.GammaInv m * sys.propagator m (m + 1) := by
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, neg_mul_neg, GammaInv_def]
    simp only [Matrix.mul_assoc]
  rw [sum_tridiagonal_fin
    (fun k ↦ (sys.stateToControlBlock k i)ᵀ * sys.stateToControlBlock k j) i]
  · have h0 : (if h0 : i.val = 0 then 0
        else (sys.stateToControlBlock ⟨i.val - 1, by omega⟩ i)ᵀ *
          sys.stateToControlBlock ⟨i.val - 1, by omega⟩ j) = 0 := by
      split_ifs with h0
      · rfl
      · have hne1 : i.val - 1 ≠ i.val := by omega
        have hne2 : i.val + 1 ≠ i.val - 1 := by omega
        simp [stateToControlBlock, hne1, hne2]
    rw [h0, add_zero]
    by_cases hij : i.val = j.val
    · have hij' : i = j := Fin.ext hij
      subst hij'
      simp only [↓reduceIte, jacobiS_def, zero_smul, sub_zero, stateToControlBlock, ← GammaInv_def]
      by_cases hiN : i.val + 1 = N
      · have hnot : ¬ i.val + 1 < N := by omega
        rw [dite_eq_right hnot, add_zero, ite_eq_left hiN, hprod_next N,
          show i.val + 2 = N + 1 by omega, hiN]
      · have hilt : i.val + 1 < N := by omega
        have hne : i.val + 1 ≠ i.val := by omega
        rw [dite_eq_left hilt, ite_eq_right hiN, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
        simp only [hne, ↓reduceIte]
        rw [hprod_next (i.val + 1)]
    · simp only [hij, ↓reduceIte]
      have htail :
          (if i.val + 1 = N then -(sys.B N)⁻¹ * sys.propagator N (N + 1) else 0)ᵀ *
            (if j.val + 1 = N then -(sys.B N)⁻¹ * sys.propagator N (N + 1) else 0) = 0 := by
        by_cases hiN : i.val + 1 = N
        · have hjN : j.val + 1 ≠ N := by omega
          simp [hiN, hjN]
        · simp [hiN]
      rw [htail, add_zero]
      by_cases hij1 : i.val + 1 = j.val
      · have hilt : i.val + 1 < N := by omega
        have hne1 : j.val + 1 ≠ i.val := by omega
        rw [dite_eq_left hilt]
        simp only [hij1, hij, hne1, ↓reduceIte, stateToControlBlock, Matrix.mul_zero, zero_add]
        rw [ite_eq_right (Ne.symm hij), jacobiR_def, ← hij1, Matrix.neg_mul, Matrix.transpose_neg,
          Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_assoc, ← GammaInv_def]
      · by_cases hji1 : j.val + 1 = i.val
        · have h1 : (if h1 : i.val + 1 < N then
              (sys.stateToControlBlock ⟨i.val + 1, h1⟩ i)ᵀ *
                sys.stateToControlBlock ⟨i.val + 1, h1⟩ j else 0) = 0 := by
            by_cases h1 : i.val + 1 < N
            · rw [dite_eq_left h1]
              have hne1 : i.val + 1 ≠ j.val := by omega
              simp [stateToControlBlock, hne1, Ne.symm hij]
            · rw [dite_eq_right h1]
          rw [h1, add_zero]
          simp only [hij1, hji1, hij, ↓reduceIte, stateToControlBlock]
          rw [jacobiR_def, ← hji1, Matrix.transpose_neg, Matrix.transpose_mul,
            Matrix.transpose_transpose, (sys.isSymm_GammaInv (j.val + 1)).eq, GammaInv_def,
            Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        · have h1 : (if h1 : i.val + 1 < N then
              (sys.stateToControlBlock ⟨i.val + 1, h1⟩ i)ᵀ *
                sys.stateToControlBlock ⟨i.val + 1, h1⟩ j else 0) = 0 := by
            by_cases h1 : i.val + 1 < N
            · rw [dite_eq_left h1]
              simp [stateToControlBlock, hij1, Ne.symm hij]
            · rw [dite_eq_right h1]
          rw [h1, add_zero]
          simp [stateToControlBlock, hij, hij1, hji1]
  · intro k hk1 _ hk3
    simp [stateToControlBlock, hk1, hk3]

/-! ### 3. State-to-control bijection on $\ker E^{N+1}$ and quadratic form identity -/

/-- The linear map sending a control $u \in \text{ControlSpace } n\; N$ to its interior state
trajectory $x = (E^1(u), \dots, E^N(u)) \in \text{Fin } N \times \text{Fin } n \to \mathbb{R}$. -/
def interiorStateMap (sys : LQRSystem n) (N : ℕ) :
    ControlSpace n N →ₗ[ℝ] (Fin N × Fin n → ℝ) where
  toFun u p := sys.endpointMap N (p.1.val + 1) u p.2
  map_add' u v := by ext p; simp
  map_smul' c u := by ext p; simp

@[simp]
theorem interiorStateMap_apply (sys : LQRSystem n) (N : ℕ) (u : ControlSpace n N)
    (p : Fin N × Fin n) :
    sys.interiorStateMap N u p = sys.endpointMap N (p.1.val + 1) u p.2 := by rfl

/-- The linear map reconstructing a control $u \in \text{ControlSpace } n\; N$ with
$x_0 = x_{N+1} = 0$ from an interior state vector $y : \text{Fin } N \times \text{Fin } n \to
\mathbb{R}$ via $(u_0, \dots, u_{N-1}) = L y$ and $u_N = F_N L y$. -/
def controlOfState (sys : LQRSystem n) (N : ℕ) :
    (Fin N × Fin n → ℝ) →ₗ[ℝ] ControlSpace n N where
  toFun y k :=
    if hk : k.val < N then
      Function.curry (sys.stateToControlMatrix N *ᵥ y) ⟨k.val, hk⟩
    else
      (sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ y
  map_add' y₁ y₂ := by
    ext k a; dsimp; split_ifs with hk <;> simp [Function.curry, mulVec_add]
  map_smul' c y := by
    ext k a; dsimp; split_ifs with hk <;> simp [Function.curry, mulVec_smul]

theorem controlOfState_of_lt (sys : LQRSystem n) {N : ℕ}
    (y : Fin N × Fin n → ℝ) (k : Fin N) :
    sys.controlOfState N y ⟨k.val, by omega⟩ =
      Function.curry (sys.stateToControlMatrix N *ᵥ y) k := by
  change (if hk : k.val < N then
    Function.curry (sys.stateToControlMatrix N *ᵥ y) ⟨k.val, hk⟩ else _) = _
  simp only [k.isLt, ↓reduceDIte]

theorem controlOfState_last (sys : LQRSystem n) {N : ℕ}
    (y : Fin N × Fin n → ℝ) :
    sys.controlOfState N y ⟨N, by omega⟩ =
      (sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ y := by
  change (if hk : N < N then
    Function.curry (sys.stateToControlMatrix N *ᵥ y) ⟨N, hk⟩ else _) = _
  simp only [Nat.lt_irrefl, ↓reduceDIte]

/-- For any control $u \in \ker E^{N+1}$, the components $u_0, \dots, u_{N-1}$ and $u_N$ are
recovered from the interior states $x_k = E^{k+1}(u)$ by $L$ and $F_N L$. -/
theorem control_eq_stateToControlMatrix_of_mem_ker {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} {u : ControlSpace n N}
    (_hu : u ∈ LinearMap.ker (sys.endpointMap N (N + 1))) (k : Fin N) :
    u ⟨k.val, by omega⟩ =
      Function.curry (sys.stateToControlMatrix N *ᵥ sys.interiorStateMap N u) k := by
  let x : Fin N → Fin n → ℝ := fun i ↦ sys.endpointMap N (i.val + 1) u
  have hx : sys.interiorStateMap N u = Function.uncurry x := rfl
  rw [hx, sys.curry_stateToControlMatrix_mulVec x k]
  have hstep := sys.endpointMap_succ N k.val u
  rw [controlAt_of_lt u (by omega : k.val < N + 1)] at hstep
  have hsolve : u ⟨k.val, by omega⟩ =
      (sys.B k.val)⁻¹ *ᵥ sys.endpointMap N (k.val + 1) u -
        ((sys.B k.val)⁻¹ * sys.propagator k.val (k.val + 1)) *ᵥ
          sys.endpointMap N k.val u := by
    rw [hstep, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ (h.isUnit_det_B k.val), one_mulVec, add_sub_cancel_left]
  rw [hsolve]
  congr 1
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte, x]
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

theorem control_last_eq_resolveMatrix_of_mem_ker {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} {u : ControlSpace n N}
    (hu : u ∈ LinearMap.ker (sys.endpointMap N (N + 1))) :
    u ⟨N, by omega⟩ =
      (sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ sys.interiorStateMap N u := by
  let x : Fin N → Fin n → ℝ := fun i ↦ sys.endpointMap N (i.val + 1) u
  have hx : sys.interiorStateMap N u = Function.uncurry x := rfl
  rw [hx, sys.resolveMatrix_mul_stateToControlMatrix_mulVec h x]
  have hstep := sys.endpointMap_succ N N u
  rw [LinearMap.mem_ker.mp hu, controlAt_of_lt u (Nat.lt_succ_self N)] at hstep
  have hsolve : u ⟨N, by omega⟩ =
      -((sys.B N)⁻¹ * sys.propagator N (N + 1)) *ᵥ sys.endpointMap N N u := by
    have h0 := congrArg ((sys.B N)⁻¹ *ᵥ ·) hstep
    rw [mulVec_zero, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      nonsing_inv_mul _ (h.isUnit_det_B N), one_mulVec] at h0
    rw [neg_mulVec]
    exact eq_neg_of_add_eq_zero_right h0.symm
  rw [hsolve]
  by_cases hN : 0 < N
  · simp only [hN, ↓reduceDIte, x]
    rw [Nat.sub_add_cancel hN, Matrix.neg_mul]
  · simp only [hN, ↓reduceDIte]
    have hN0 : N = 0 := by omega
    subst hN0; simp

theorem controlOfState_interiorStateMap {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} {u : ControlSpace n N}
    (hu : u ∈ LinearMap.ker (sys.endpointMap N (N + 1))) :
    sys.controlOfState N (sys.interiorStateMap N u) = u := by
  ext ⟨k, hk⟩ a
  by_cases hkN : k < N
  · have h1 := sys.controlOfState_of_lt (sys.interiorStateMap N u) ⟨k, hkN⟩
    have h2 := sys.control_eq_stateToControlMatrix_of_mem_ker h hu ⟨k, hkN⟩
    exact congrFun (h1.trans h2.symm) a
  · have hk_eq : k = N := by omega
    subst k
    have h1 := sys.controlOfState_last (sys.interiorStateMap N u)
    have h2 := sys.control_last_eq_resolveMatrix_of_mem_ker h hu
    exact congrFun (h1.trans h2.symm) a

theorem endpointMap_controlOfState {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ}
    (y : Fin N × Fin n → ℝ) (m : ℕ) (hm : m ≤ N) :
    sys.endpointMap N m (sys.controlOfState N y) =
      if hm0 : m = 0 then 0 else Function.curry y ⟨m - 1, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := by omega
    rw [sys.endpointMap_succ _ m, ih (by omega),
      controlAt_of_lt _ (by omega : m < _ + 1)]
    let km : Fin N := ⟨m, hm_lt⟩
    have hctrl := sys.controlOfState_of_lt y km
    have hy : y = Function.uncurry (Function.curry y) := (Function.uncurry_curry y).symm
    rw [hctrl, hy, sys.curry_stateToControlMatrix_mulVec (Function.curry y) km]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Function.curry_uncurry]
    by_cases hm0 : m = 0
    · simp only [km, hm0, ↓reduceDIte, mulVec_zero, zero_add, sub_zero, mulVec_mulVec,
        mul_nonsing_inv _ (h.isUnit_det_B 0), one_mulVec]
    · simp only [km, hm0, ↓reduceDIte, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (h.isUnit_det_B m), Matrix.one_mul, one_mulVec, add_sub_cancel]

theorem controlOfState_mem_ker {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (y : Fin N × Fin n → ℝ) :
    sys.controlOfState N y ∈ LinearMap.ker (sys.endpointMap N (N + 1)) := by
  rw [LinearMap.mem_ker, sys.endpointMap_succ N N,
    sys.endpointMap_controlOfState h y N le_rfl,
    controlAt_of_lt _ (Nat.lt_succ_self N), sys.controlOfState_last y]
  have hy : y = Function.uncurry (Function.curry y) := (Function.uncurry_curry y).symm
  conv_lhs =>
    arg 2
    rw [hy, sys.resolveMatrix_mul_stateToControlMatrix_mulVec h (Function.curry y)]
  by_cases hN : 0 < N
  · have hN0 : N ≠ 0 := by omega
    simp only [hN0, hN, ↓reduceDIte, Matrix.neg_mul, neg_mulVec, mulVec_neg, mulVec_mulVec,
      ← Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det_B N), Matrix.one_mul, add_neg_cancel]
  · have hN0 : N = 0 := by omega
    subst hN0; simp

theorem interiorStateMap_controlOfState {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (y : Fin N × Fin n → ℝ) :
    sys.interiorStateMap N (sys.controlOfState N y) = y := by
  ext ⟨k, a⟩
  simp only [interiorStateMap_apply]
  rw [sys.endpointMap_controlOfState h y (k.val + 1) (by omega)]
  simp

/-- The linear isomorphism between $\ker E^{N+1}$ and interior state vectors
$x = (x_1, \dots, x_N) \in \text{Fin } N \times \text{Fin } n \to \mathbb{R}$
(Section 1.1, lines 156--169 and Section 4, lines 787--805). -/
def kerEndpointEquivState {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    LinearMap.ker (sys.endpointMap N (N + 1)) ≃ₗ[ℝ] (Fin N × Fin n → ℝ) where
  toFun u := sys.interiorStateMap N u.1
  map_add' u v := by simp
  map_smul' c u := by simp
  invFun y := ⟨sys.controlOfState N y, sys.controlOfState_mem_ker h y⟩
  left_inv u := Subtype.ext (sys.controlOfState_interiorStateMap h u.2)
  right_inv y := sys.interiorStateMap_controlOfState h y

private theorem dotProduct_transpose_mul_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- On $\ker E^{N+1}$, twice the LQR cost functional $2 \mathcal{J}_s^N(u)$ equals the quadratic
form $\langle x, \mathcal{I}_s x \rangle$ of the block Jacobi matrix $\mathcal{I}_s = T - sQ$ in
interior state coordinates $x_k = E^{k+1}(u)$ (Section 1.1, lines 156--169 and Section 4,
lines 718--724). -/
theorem two_mul_functionalQuad_eq_jacobiMatrix_eval {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (s : ℝ) {u : ControlSpace n N}
    (hu : u ∈ LinearMap.ker (sys.endpointMap N (N + 1))) :
    2 * sys.functionalQuad N s N u =
      dotProduct (sys.interiorStateMap N u)
        (sys.jacobiMatrix N s *ᵥ sys.interiorStateMap N u) := by
  let y := sys.interiorStateMap N u
  rw [functionalQuad_apply, ← mul_assoc,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    sys.jacobiMatrix_eq_jacobiT_sub_smul_jacobiQ N s, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  congr 1
  · rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
      (fun i ↦ dotProduct (controlAt u i) (controlAt u i)) N]
    have hsum_lt : ∑ k : Fin N, dotProduct (controlAt u k.val) (controlAt u k.val) =
        dotProduct (sys.stateToControlMatrix N *ᵥ y)
          (sys.stateToControlMatrix N *ᵥ y) := by
      simp only [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [controlAt_of_lt u (by omega : k.val < N + 1),
        sys.control_eq_stateToControlMatrix_of_mem_ker h hu k]; rfl
    have hlast : dotProduct (controlAt u N) (controlAt u N) =
        dotProduct ((sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ y)
          ((sys.resolveMatrix N * sys.stateToControlMatrix N) *ᵥ y) := by
      rw [controlAt_of_lt u (Nat.lt_succ_self N),
        sys.control_last_eq_resolveMatrix_of_mem_ker h hu]
    rw [hsum_lt, hlast, sys.jacobiT_eq_stateToControl_factorization h N]
    have hexp :
        (sys.stateToControlMatrix N)ᵀ *
          (1 + (sys.resolveMatrix N)ᵀ * sys.resolveMatrix N) *
          sys.stateToControlMatrix N =
        (sys.stateToControlMatrix N)ᵀ * sys.stateToControlMatrix N +
          (sys.resolveMatrix N * sys.stateToControlMatrix N)ᵀ *
            (sys.resolveMatrix N * sys.stateToControlMatrix N) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hexp, add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mulVec (sys.stateToControlMatrix N) y,
      dotProduct_transpose_mul_mulVec (sys.resolveMatrix N * sys.stateToControlMatrix N) y]
  · congr 1
    have hIcc : ∑ i ∈ Finset.Icc 1 N,
        dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i u) =
        ∑ k : Fin N,
          dotProduct (sys.endpointMap N (k.val + 1) u)
            (sys.Q (k.val + 1) *ᵥ sys.endpointMap N (k.val + 1) u) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i ↦ dotProduct (sys.endpointMap N (i + 1) u)
          (sys.Q (i + 1) *ᵥ sys.endpointMap N (i + 1) u)) N]
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_Icc] at hi
          rw [show i - 1 + 1 = i by omega])
    rw [hIcc]
    have hy : sys.interiorStateMap N u =
        Function.uncurry (fun k : Fin N ↦ sys.endpointMap N (k.val + 1) u) := rfl
    rw [hy, jacobiQ_eq_ofBlocks]
    simp only [dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have h := congrFun (curry_ofBlocks_mulVec
      (fun i j : Fin N ↦ if i.val = j.val then sys.Q (i.val + 1) else 0)
      (fun i : Fin N ↦ sys.endpointMap N (i.val + 1) u) k) a
    simp only [Function.curry_apply] at h
    rw [h, Finset.sum_eq_single k]
    · simp [mulVec, dotProduct]
    · intro j _ hjk
      have hne : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm)
      simp [hne]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

/-! ### 4. Evaluation of $\Phi(0)$ (Equation (20)), $\det L$, and $\det T$ -/

private theorem propagator_mul_succ_zero (sys : LQRSystem n) (k : ℕ) :
    sys.propagator k 0 * sys.propagator (k + 1) k = sys.propagator (k + 1) 0 := by
  rw [propagator_succ_left, propagator_def, propagator_def,
    ite_eq_right_iff.mpr fun h ↦ (Nat.not_succ_le_zero k h).elim]
  simp only [Nat.sub_zero, propagatorUp_succ, zero_add, Matrix.mul_inv_rev]
  by_cases hk : k ≤ 0
  · have hk0 : k = 0 := by omega
    subst hk0; simp
  · simp [hk]

/-- Top-left block of equation `(20)` (`\label{eq:value_Phi(0)}`, Section 4, lines 771--777):
$\Phi_k^1(0) = (P_k^0)^T$. -/
theorem flow1_at_zero (sys : LQRSystem n) (k : ℕ) :
    sys.flow1 0 k = (sys.propagator k 0)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sys.flow1_succ 0 k, zero_smul, sub_zero, ih, ← Matrix.transpose_mul,
      sys.propagator_mul_succ_zero k]

/-- Top-right block of equation `(20)` (`\label{eq:value_Phi(0)}`, Section 4, lines 771--777):
$\Phi_k^2(0) = 0$. -/
theorem flow2_at_zero (sys : LQRSystem n) (k : ℕ) :
    sys.flow2 0 k = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := congrArg toBlocks₁₂ (sys.flow_eq_fromBlocks 0 (k + 1))
    have h2 := congrArg toBlocks₁₂ (sys.flow_succ 0 k)
    rw [h1, sys.flow_eq_fromBlocks 0 k, sys.stepMatrix_eq_fromBlocks 0 k,
      fromBlocks_multiply] at h2
    simpa [ih] using h2

/-- Bottom-right block of equation `(20)` (`\label{eq:value_Phi(0)}`, Section 4, lines 771--777):
$\Phi_k^4(0) = P_0^k$. -/
theorem flow4_at_zero (sys : LQRSystem n) (k : ℕ) :
    sys.flow4 0 k = sys.propagator 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := congrArg toBlocks₂₂ (sys.flow_eq_fromBlocks 0 (k + 1))
    have h2 := congrArg toBlocks₂₂ (sys.flow_succ 0 k)
    rw [h1, sys.flow_eq_fromBlocks 0 k, sys.stepMatrix_eq_fromBlocks 0 k,
      fromBlocks_multiply] at h2
    simp only [toBlocks_fromBlocks₂₂, sys.flow2_at_zero k, ih, Matrix.mul_zero, zero_smul,
      sub_zero, zero_add] at h2
    rw [h2, sys.propagator_mul_of_le (Nat.zero_le k) (Nat.le_succ k)]

/-- Bottom-left block of equation `(20)` (`\label{eq:value_Phi(0)}`, Section 4, lines 771--777):
$\Phi_k^3(0) = \sum_{i=0}^{k-1} P_{i+1}^k \Gamma_i (P_{i+1}^0)^T$. -/
theorem flow3_at_zero (sys : LQRSystem n) (k : ℕ) :
    sys.flow3 0 k =
      ∑ i ∈ Finset.range k,
        sys.propagator (i + 1) k * sys.Gamma i * (sys.propagator (i + 1) 0)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sys.flow3_succ 0 k, zero_smul, sub_zero, sys.flow1_at_zero k, ih,
      Matrix.mul_assoc (sys.Gamma k), ← Matrix.transpose_mul,
      sys.propagator_mul_succ_zero k, Finset.sum_range_succ, add_comm,
      propagator_self, Matrix.one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      sys.propagator_mul_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (Nat.le_succ k)]

/-- Evaluation of $\det(\Phi_{N+1}^3(0))$ (Section 4, lines 779--784). -/
theorem det_flow3_at_zero {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.flow3 0 (N + 1)).det =
      (∑ i ∈ Finset.range (N + 1),
        sys.propagator (i + 1) (N + 1) * sys.Gamma i *
          (sys.propagator (i + 1) (N + 1))ᵀ).det *
        (sys.propagator (N + 1) 0).det := by
  rw [sys.flow3_at_zero (N + 1), ← Matrix.det_transpose (sys.propagator (N + 1) 0),
    ← Matrix.det_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_assoc (sys.propagator (i + 1) (N + 1) * sys.Gamma i), ← Matrix.transpose_mul,
    sys.propagator_mul h (i + 1) (N + 1) 0]

/-- Determinant of the block lower-bidiagonal state-to-control matrix $L$
(Section 4, line 811). -/
theorem det_stateToControlMatrix (sys : LQRSystem n) (N : ℕ) :
    (sys.stateToControlMatrix N).det = ∏ i : Fin N, ((sys.B i.val)⁻¹).det := by
  rw [det_of_blockLowerTriangular (sys.stateToControlMatrix N)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ext a b; simp [stateToControlMatrix_apply]
  · intro ⟨i, a⟩ ⟨j, b⟩ hij
    have hij' : i.val < j.val := hij
    have h1 : i.val ≠ j.val := by omega
    have h2 : j.val + 1 ≠ i.val := by omega
    simp [stateToControlMatrix_apply, h1, h2]

/-- Sylvester's determinant identity applied to $I + F_N^T F_N$ (Section 4, lines 815--823). -/
theorem det_one_add_resolveMatrix_transpose_mul (sys : LQRSystem n) (N : ℕ) :
    (1 + (sys.resolveMatrix N)ᵀ * sys.resolveMatrix N).det =
      (1 + sys.resolveMatrix N * (sys.resolveMatrix N)ᵀ).det :=
  det_one_add_mul_comm (sys.resolveMatrix N)ᵀ (sys.resolveMatrix N)

/-- Expansion of $I + F_N F_N^T$ (Section 4, lines 824--829). -/
theorem one_add_resolveMatrix_mul_transpose {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    1 + sys.resolveMatrix N * (sys.resolveMatrix N)ᵀ =
      (sys.B N)⁻¹ *
        (∑ i ∈ Finset.range (N + 1),
          sys.propagator (i + 1) (N + 1) * sys.Gamma i *
            (sys.propagator (i + 1) (N + 1))ᵀ) *
        (sys.B N)⁻¹ᵀ := by
  rw [resolveMatrix_eq_ofRowBlocks, ofRowBlocks_mul_transpose,
    Finset.sum_range_succ, add_comm 1, Matrix.mul_add, Matrix.add_mul,
    Finset.mul_sum, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range
      (fun i ↦ (sys.B N)⁻¹ * (sys.propagator (i + 1) (N + 1) * sys.Gamma i *
        (sys.propagator (i + 1) (N + 1))ᵀ) * (sys.B N)⁻¹ᵀ) N]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [resolveBlock]
    simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
      Matrix.transpose_mul, Gamma_def, Matrix.mul_assoc]
  · have hBt : IsUnit (sys.B N)ᵀ.det := by rw [det_transpose]; exact h.isUnit_det_B N
    rw [propagator_self, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Gamma_def, ← Matrix.mul_assoc, nonsing_inv_mul _ (h.isUnit_det_B N),
      Matrix.one_mul, Matrix.transpose_nonsing_inv, mul_nonsing_inv _ hBt]

/-- Determinant formula for $\det T = \det(\mathcal{I}_0)$ (Section 4, lines 824--832). -/
theorem det_jacobiT {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiT N).det =
      (sys.flow3 0 (N + 1)).det * (sys.propagator 0 (N + 1)).det *
        ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det := by
  rw [sys.jacobiT_eq_stateToControl_factorization h N, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, sys.det_stateToControlMatrix N,
    sys.det_one_add_resolveMatrix_transpose_mul N,
    sys.one_add_resolveMatrix_mul_transpose h N, Matrix.det_mul, Matrix.det_mul,
    sys.det_flow3_at_zero h N, Finset.prod_range_succ,
    Fin.prod_univ_eq_prod_range (fun i ↦ ((sys.B i)⁻¹).det) N]
  have hprod_B :
      (∏ i ∈ Finset.range N, ((sys.B i)⁻¹).det) *
        (∏ i ∈ Finset.range N, ((sys.B i)⁻¹).det) =
      ∏ i ∈ Finset.range N, (sys.GammaInv i).det := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [GammaInv_def, Matrix.det_mul, Matrix.det_transpose]
  have hBN : ((sys.B N)⁻¹).det * ((sys.B N)⁻¹ᵀ).det = (sys.GammaInv N).det := by
    rw [GammaInv_def, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  have hprop : (sys.propagator (N + 1) 0).det * (sys.propagator 0 (N + 1)).det = 1 := by
    rw [← Matrix.det_mul, sys.propagator_mul_cancel h 0 (N + 1), Matrix.det_one]
  calc (∏ x ∈ Finset.range N, ((sys.B x)⁻¹).det) *
        (((sys.B N)⁻¹).det *
          (∑ i ∈ Finset.range (N + 1),
            sys.propagator (i + 1) (N + 1) * sys.Gamma i *
              (sys.propagator (i + 1) (N + 1))ᵀ).det *
          ((sys.B N)⁻¹ᵀ).det) *
        (∏ x ∈ Finset.range N, ((sys.B x)⁻¹).det)
      = (∑ i ∈ Finset.range (N + 1),
          sys.propagator (i + 1) (N + 1) * sys.Gamma i *
            (sys.propagator (i + 1) (N + 1))ᵀ).det * 1 *
        (((∏ x ∈ Finset.range N, ((sys.B x)⁻¹).det) *
          (∏ x ∈ Finset.range N, ((sys.B x)⁻¹).det)) *
          (((sys.B N)⁻¹).det * ((sys.B N)⁻¹ᵀ).det)) := by ring
    _ = (∑ i ∈ Finset.range (N + 1),
          sys.propagator (i + 1) (N + 1) * sys.Gamma i *
            (sys.propagator (i + 1) (N + 1))ᵀ).det *
        ((sys.propagator (N + 1) 0).det * (sys.propagator 0 (N + 1)).det) *
        ((∏ k ∈ Finset.range N, (sys.GammaInv k).det) * (sys.GammaInv N).det) := by
        rw [hprop, hprod_B, hBN]
    _ = _ := by ring

theorem isUnit_det_flow3_at_zero {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    IsUnit (sys.flow3 0 (N + 1)).det := by
  have hL : IsUnit (sys.stateToControlMatrix N).det := by
    rw [sys.det_stateToControlMatrix N]
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ ?_
    rw [Matrix.det_nonsing_inv]
    exact (h.isUnit_det_B i.val).ringInverse
  have hT : IsUnit (sys.jacobiT N).det := by
    rw [sys.jacobiT_eq_stateToControl_factorization h N, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    exact (hL.mul (isUnit_det_one_add_transpose_mul (sys.resolveMatrix N))).mul hL
  rw [sys.det_jacobiT h N, mul_assoc] at hT
  exact isUnit_of_mul_isUnit_left hT

/-! ### 5. Three-term recurrence, Lemma 5, Theorem 2, and Corollary 1 -/

/-- Step relation $\Phi_{k+1}^3(s) - \Gamma_k \Phi_{k+1}^1(s) = P_k^{k+1} \Phi_k^3(s)$
between the bottom-left and top-left blocks of the Hamiltonian flow. -/
theorem flow3_sub_Gamma_mul_flow1 (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    sys.flow3 s (k + 1) - sys.Gamma k * sys.flow1 s (k + 1) =
      sys.propagator k (k + 1) * sys.flow3 s k := by
  rw [sys.flow3_succ s k, sys.flow1_succ s k, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]; abel

private theorem flow1_succ_eq_GammaInv_mul_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (s : ℝ) (k : ℕ) :
    sys.flow1 s (k + 1) =
      sys.GammaInv k * sys.flow3 s (k + 1) -
        sys.GammaInv k * sys.propagator k (k + 1) * sys.flow3 s k := by
  have hsub := congrArg (sys.GammaInv k * ·) (sys.flow3_sub_Gamma_mul_flow1 s k)
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, sys.GammaInv_mul_Gamma h k, Matrix.one_mul,
    ← Matrix.mul_assoc] at hsub
  rw [← hsub]; abel

/-- Three-term block Jacobi recurrence satisfied by $\Phi_{k+1}^3(s)$ for all $k \in \text{Fin } N$:
$S_k(s) \Phi_{k+1}^3(s) + R_{k-1}^T \Phi_k^3(s) + R_k \Phi_{k+2}^3(s) = 0$. -/
theorem jacobiS_mul_flow3_add_jacobiR_mul_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (s : ℝ) (k : Fin N) :
    sys.jacobiS s k * sys.flow3 s (k.val + 1) +
      (if h0 : k.val = 0 then 0
       else (sys.jacobiR (⟨k.val - 1, by omega⟩ : Fin N))ᵀ * sys.flow3 s k.val) +
      sys.jacobiR k * sys.flow3 s (k.val + 2) = 0 := by
  have hprop_cancel :
      (sys.propagator (k.val + 1) (k.val + 2))ᵀ *
        (sys.propagator (k.val + 2) (k.val + 1))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, sys.propagator_mul_cancel h (k.val + 1) (k.val + 2),
      Matrix.transpose_one]
  have h1 := congrArg ((sys.propagator (k.val + 1) (k.val + 2))ᵀ * ·)
    (sys.flow1_succ s (k.val + 1))
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hprop_cancel, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hprop_cancel, Matrix.one_mul] at h1
  rw [sys.flow1_succ_eq_GammaInv_mul_flow3 h s (k.val + 1),
    sys.flow1_succ_eq_GammaInv_mul_flow3 h s k.val, Matrix.mul_sub] at h1
  have hk2_eq : k.val + 1 + 1 = k.val + 2 := rfl
  rw [hk2_eq] at h1
  have hprev :
      (if h0 : k.val = 0 then 0
       else (sys.jacobiR (⟨k.val - 1, by omega⟩ : Fin N))ᵀ * sys.flow3 s k.val) =
      -(sys.GammaInv k.val * sys.propagator k.val (k.val + 1) * sys.flow3 s k.val) := by
    by_cases h0 : k.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte, jacobiR_def, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.transpose_transpose, (sys.isSymm_GammaInv _).eq, Matrix.neg_mul]
      have hk1 : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 = k.val := by dsimp; omega
      have hk2 : (⟨k.val - 1, by omega⟩ : Fin N).val + 2 = k.val + 1 := by dsimp; omega
      rw [hk1, hk2]
  rw [hprev, jacobiS_def, jacobiR_def, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.neg_mul]
  have hdiff := sub_eq_zero.mpr h1.symm
  rw [← hdiff]
  simp only [Matrix.mul_assoc]; abel

private def flow3UpperBlock (sys : LQRSystem n) (s : ℝ) {N : ℕ} (i j : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  if i.val ≤ j.val then sys.flow3 s (i.val + 1) else 0

private def flow3UpperMatrix (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  ofBlocks (sys.flow3UpperBlock s)

private theorem det_flow3UpperMatrix (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    (sys.flow3UpperMatrix N s).det =
      ∏ k ∈ Finset.range N, (sys.flow3 s (k + 1)).det := by
  rw [flow3UpperMatrix, det_of_blockUpperTriangular,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ (sys.flow3 s (k + 1)).det) N]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1; ext a b; simp [ofBlocks, flow3UpperBlock]
  · intro ⟨i, a⟩ ⟨j, b⟩ hij
    have hnot : ¬ i ≤ j := not_le_of_gt hij
    simp [ofBlocks, flow3UpperBlock, hnot]

private theorem jacobiMatrix_mul_flow3UpperMatrix_block {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) {N : ℕ} (s : ℝ) {i j : Fin N} (hij : i.val ≤ j.val) :
    (∑ k : Fin N,
      (if i.val = k.val then sys.jacobiS s i
       else if i.val + 1 = k.val then sys.jacobiR i
       else if k.val + 1 = i.val then (sys.jacobiR k)ᵀ
       else 0) * sys.flow3UpperBlock s k j) =
    if i.val = j.val then -(sys.jacobiR i * sys.flow3 s (i.val + 2)) else 0 := by
  have hrec := sys.jacobiS_mul_flow3_add_jacobiR_mul_flow3 h s i
  rw [sum_tridiagonal_fin
    (fun k ↦ (if i.val = k.val then sys.jacobiS s i
       else if i.val + 1 = k.val then sys.jacobiR i
       else if k.val + 1 = i.val then (sys.jacobiR k)ᵀ
       else 0) * sys.flow3UpperBlock s k j) i]
  · have hdiag :
        (if i.val = i.val then sys.jacobiS s i
         else if i.val + 1 = i.val then sys.jacobiR i
         else if i.val + 1 = i.val then (sys.jacobiR i)ᵀ
         else 0) * sys.flow3UpperBlock s i j =
        sys.jacobiS s i * sys.flow3 s (i.val + 1) := by
      simp [flow3UpperBlock, hij]
    have hprev :
        (if h0 : i.val = 0 then 0
         else (if i.val = (⟨i.val - 1, by omega⟩ : Fin N).val then sys.jacobiS s i
           else if i.val + 1 = (⟨i.val - 1, by omega⟩ : Fin N).val then sys.jacobiR i
           else if (⟨i.val - 1, by omega⟩ : Fin N).val + 1 = i.val then
             (sys.jacobiR (⟨i.val - 1, by omega⟩ : Fin N))ᵀ
           else 0) * sys.flow3UpperBlock s ⟨i.val - 1, by omega⟩ j) =
        (if h0 : i.val = 0 then 0
         else (sys.jacobiR (⟨i.val - 1, by omega⟩ : Fin N))ᵀ * sys.flow3 s i.val) := by
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]
      · rw [dite_eq_right h0, dite_eq_right h0]
        have h1 : i.val ≠ i.val - 1 := by omega
        have h2 : i.val + 1 ≠ i.val - 1 := by omega
        have h3 : i.val - 1 + 1 = i.val := by omega
        have hle : i.val - 1 ≤ j.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, flow3UpperBlock, hle]
    rw [hdiag, hprev]
    by_cases hij_eq : i.val = j.val
    · have hnext :
          (if h1 : i.val + 1 < N then
            (if i.val = (⟨i.val + 1, h1⟩ : Fin N).val then sys.jacobiS s i
             else if i.val + 1 = (⟨i.val + 1, h1⟩ : Fin N).val then sys.jacobiR i
             else if (⟨i.val + 1, h1⟩ : Fin N).val + 1 = i.val then
               (sys.jacobiR ⟨i.val + 1, h1⟩)ᵀ
             else 0) * sys.flow3UpperBlock s ⟨i.val + 1, h1⟩ j
           else 0) = 0 := by
        by_cases h1 : i.val + 1 < N
        · rw [dite_eq_left h1]
          have hnot : ¬ i.val + 1 ≤ j.val := by omega
          simp [flow3UpperBlock, hnot]
        · rw [dite_eq_right h1]
      rw [hnext, add_zero, ite_eq_left hij_eq]
      exact eq_neg_of_add_eq_zero_left hrec
    · have hilt : i.val + 1 < N := by omega
      have hle1 : i.val + 1 ≤ j.val := by omega
      have hnext :
          (if h1 : i.val + 1 < N then
            (if i.val = (⟨i.val + 1, h1⟩ : Fin N).val then sys.jacobiS s i
             else if i.val + 1 = (⟨i.val + 1, h1⟩ : Fin N).val then sys.jacobiR i
             else if (⟨i.val + 1, h1⟩ : Fin N).val + 1 = i.val then
               (sys.jacobiR ⟨i.val + 1, h1⟩)ᵀ
             else 0) * sys.flow3UpperBlock s ⟨i.val + 1, h1⟩ j
           else 0) = sys.jacobiR i * sys.flow3 s (i.val + 2) := by
        rw [dite_eq_left hilt]
        simp [flow3UpperBlock, hle1]
      rw [hnext, ite_eq_right hij_eq]
      exact hrec
  · intro k hk1 hk2 hk3
    simp [Ne.symm hk1, hk2, hk3]

private theorem det_jacobiMatrix_mul_flow3UpperMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) (s : ℝ) :
    (sys.jacobiMatrix N s * sys.flow3UpperMatrix N s).det =
      (∏ k : Fin N, (-sys.jacobiR k).det) *
        ∏ k ∈ Finset.range N, (sys.flow3 s (k + 2)).det := by
  have hmul : sys.jacobiMatrix N s * sys.flow3UpperMatrix N s =
      ofBlocks fun i j : Fin N ↦
        ∑ k : Fin N,
          (if i.val = k.val then sys.jacobiS s i
           else if i.val + 1 = k.val then sys.jacobiR i
           else if k.val + 1 = i.val then (sys.jacobiR k)ᵀ
           else 0) * sys.flow3UpperBlock s k j := by
    rw [jacobiMatrix_def, blockJacobiMatrix_eq_ofBlocks, flow3UpperMatrix, ofBlocks_mul]
  rw [hmul, det_of_blockLowerTriangular,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ (sys.flow3 s (k + 2)).det) N,
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Matrix.det_mul, Matrix.neg_mul]
    congr 1; ext a b
    simp only [ofBlocks, Matrix.of_apply]
    have hblk := sys.jacobiMatrix_mul_flow3UpperMatrix_block h s (le_rfl : k.val ≤ k.val)
    simp only [↓reduceIte] at hblk
    exact congrFun (congrFun hblk a) b
  · intro ⟨i, a⟩ ⟨j, b⟩ hij
    have hij' : i.val < j.val := hij
    have hblk := sys.jacobiMatrix_mul_flow3UpperMatrix_block h s (le_of_lt hij')
    simp only [ne_of_lt hij', ↓reduceIte] at hblk
    exact congrFun (congrFun hblk a) b

private theorem prod_det_propagator_succ (sys : LQRSystem n)
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    ∏ k ∈ Finset.range N, (sys.propagator (k + 1) (k + 2)).det =
      (sys.propagator 1 (N + 1)).det := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_comm, ← Matrix.det_mul,
      sys.propagator_mul h 1 (m + 1) (m + 2)]

private theorem prod_det_neg_jacobiR (sys : LQRSystem n)
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    ∏ k : Fin N, (-sys.jacobiR k).det =
      (sys.propagator 1 (N + 1)).det *
        ∏ k ∈ Finset.range N, (sys.GammaInv (k + 1)).det := by
  have hneg : ∏ k : Fin N, (-sys.jacobiR k).det =
      ∏ k : Fin N, ((sys.propagator (k.val + 1) (k.val + 2))ᵀ * sys.GammaInv (k.val + 1)).det := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [jacobiR_def, neg_neg]
  rw [hneg, Fin.prod_univ_eq_prod_range
    (fun k ↦ ((sys.propagator (k + 1) (k + 2))ᵀ * sys.GammaInv (k + 1)).det) N,
    ← sys.prod_det_propagator_succ h N, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Matrix.det_mul, Matrix.det_transpose]

private theorem det_jacobiMatrix_mul_prod_flow3 {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) (s : ℝ) :
    (sys.jacobiMatrix N s).det *
      ∏ k ∈ Finset.range N, (sys.flow3 s (k + 1)).det =
    ((sys.flow3 s (N + 1)).det * (sys.propagator 0 (N + 1)).det *
      ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det) *
      ∏ k ∈ Finset.range N, (sys.flow3 s (k + 1)).det := by
  let P := ∏ k ∈ Finset.range N, (sys.flow3 s (k + 1)).det
  have hV := sys.det_jacobiMatrix_mul_flow3UpperMatrix h N s
  rw [Matrix.det_mul, sys.det_flow3UpperMatrix N s, sys.prod_det_neg_jacobiR h N] at hV
  have hshift :
      (∏ k ∈ Finset.range N, (sys.flow3 s (k + 2)).det) * (sys.flow3 s 1).det =
        P * (sys.flow3 s (N + 1)).det := by
    rw [← Finset.prod_range_succ' (fun k ↦ (sys.flow3 s (k + 1)).det) N,
      Finset.prod_range_succ]
  have h1 : (sys.flow3 s 1).det * ((sys.GammaInv 0).det * (sys.propagator 0 1).det) = 1 := by
    rw [flow3_one, Matrix.det_mul, Matrix.det_transpose]
    have hG : (sys.Gamma 0).det * (sys.GammaInv 0).det = 1 := by
      rw [← Matrix.det_mul, sys.Gamma_mul_GammaInv h 0, Matrix.det_one]
    have hP : (sys.propagator 1 0).det * (sys.propagator 0 1).det = 1 := by
      rw [← Matrix.det_mul, sys.propagator_mul_cancel h 0 1, Matrix.det_one]
    calc (sys.Gamma 0).det * (sys.propagator 1 0).det *
          ((sys.GammaInv 0).det * (sys.propagator 0 1).det)
        = ((sys.Gamma 0).det * (sys.GammaInv 0).det) *
            ((sys.propagator 1 0).det * (sys.propagator 0 1).det) := by ring
      _ = 1 := by rw [hG, hP, mul_one]
  have hprop0 : (sys.propagator 1 (N + 1)).det * (sys.propagator 0 1).det =
      (sys.propagator 0 (N + 1)).det := by
    rw [← Matrix.det_mul, sys.propagator_mul h 0 1 (N + 1)]
  have hgamma_prod :
      (∏ k ∈ Finset.range N, (sys.GammaInv (k + 1)).det) * (sys.GammaInv 0).det =
        ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det := by
    rw [Finset.prod_range_succ' (fun k ↦ (sys.GammaInv k).det) N]
  calc (sys.jacobiMatrix N s).det * P
      = (sys.jacobiMatrix N s).det * P *
          ((sys.flow3 s 1).det * ((sys.GammaInv 0).det * (sys.propagator 0 1).det)) := by
          rw [h1, mul_one]
    _ = ((sys.jacobiMatrix N s).det * P) * (sys.flow3 s 1).det *
          ((sys.GammaInv 0).det * (sys.propagator 0 1).det) := by ring
    _ = (sys.propagator 1 (N + 1)).det *
          (∏ k ∈ Finset.range N, (sys.GammaInv (k + 1)).det) *
          ((∏ k ∈ Finset.range N, (sys.flow3 s (k + 2)).det) * (sys.flow3 s 1).det) *
          ((sys.GammaInv 0).det * (sys.propagator 0 1).det) := by
          rw [hV]; ring
    _ = (sys.flow3 s (N + 1)).det *
          ((sys.propagator 1 (N + 1)).det * (sys.propagator 0 1).det) *
          ((∏ k ∈ Finset.range N, (sys.GammaInv (k + 1)).det) * (sys.GammaInv 0).det) *
          P := by
          rw [hshift]; ring
    _ = ((sys.flow3 s (N + 1)).det * (sys.propagator 0 (N + 1)).det *
          ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det) * P := by
          rw [hprop0, hgamma_prod]

/-- The $2n \times 2n$ polynomial Hamiltonian step matrix $M_k(X)$ over $\mathbb{R}[X]$. -/
def stepMatrixPoly (sys : LQRSystem n) (k : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ[X] :=
  Matrix.fromBlocks
    ((sys.propagator (k + 1) k)ᵀ.map (Polynomial.C : ℝ →+* ℝ[X]))
    (-(Polynomial.X : ℝ[X]) •
      ((sys.propagator (k + 1) k)ᵀ * sys.Q k).map (Polynomial.C : ℝ →+* ℝ[X]))
    ((sys.Gamma k * (sys.propagator (k + 1) k)ᵀ).map (Polynomial.C : ℝ →+* ℝ[X]))
    ((sys.propagator k (k + 1)).map (Polynomial.C : ℝ →+* ℝ[X]) -
      (Polynomial.X : ℝ[X]) •
        (sys.Gamma k * (sys.propagator (k + 1) k)ᵀ * sys.Q k).map (Polynomial.C : ℝ →+* ℝ[X]))

/-- The polynomial Hamiltonian flow $\Phi_k(X) = M_{k-1}(X) \cdots M_0(X)$ over $\mathbb{R}[X]$. -/
def flowPoly (sys : LQRSystem n) :
    ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ[X]
  | 0 => 1
  | k + 1 => sys.stepMatrixPoly k * sys.flowPoly k

/-- The bottom-left $n \times n$ block $\Phi_k^3(X)$ of $\Phi_k(X)$ over $\mathbb{R}[X]$. -/
def flow3PolyMatrix (sys : LQRSystem n) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  (sys.flowPoly k).toBlocks₂₁

/-- The polynomial $\det(\Phi_{N+1}^3(X)) \in \mathbb{R}[X]$ (Lemma 5, Section 4, lines
738--768). -/
def flow3Poly (sys : LQRSystem n) (N : ℕ) : ℝ[X] :=
  (sys.flow3PolyMatrix (N + 1)).det

/-- The polynomial block Jacobi matrix $T - X Q$ over $\mathbb{R}[X]$ (Lemma 5, Section 4, lines
738--768). -/
def jacobiMatrixPoly (sys : LQRSystem n) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ[X] :=
  (sys.jacobiT N).map (Polynomial.C : ℝ →+* ℝ[X]) -
    (Polynomial.X : ℝ[X]) • (sys.jacobiQ N).map (Polynomial.C : ℝ →+* ℝ[X])

theorem jacobiMatrixPoly_def (sys : LQRSystem n) (N : ℕ) :
    sys.jacobiMatrixPoly N =
      (sys.jacobiT N).map (Polynomial.C : ℝ →+* ℝ[X]) -
        (Polynomial.X : ℝ[X]) • (sys.jacobiQ N).map (Polynomial.C : ℝ →+* ℝ[X]) := by rfl

private theorem mapMatrix_stepMatrixPoly (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    (Polynomial.evalRingHom s).mapMatrix (sys.stepMatrixPoly k) = sys.stepMatrix s k := by
  rw [stepMatrixPoly, sys.stepMatrix_eq_fromBlocks s k]
  ext (i | i) (j | j) <;>
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_C]

private theorem mapMatrix_flowPoly (sys : LQRSystem n) (s : ℝ) (k : ℕ) :
    (Polynomial.evalRingHom s).mapMatrix (sys.flowPoly k) = sys.flow s k := by
  induction k with
  | zero => rw [flowPoly, map_one, flow_zero]
  | succ k ih =>
    rw [flowPoly, map_mul, sys.mapMatrix_stepMatrixPoly s k, ih, flow_succ]

theorem eval_flow3Poly (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    (sys.flow3Poly N).eval s = (sys.flow3 s (N + 1)).det := by
  rw [flow3Poly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  have h1 := congrFun (congrFun (sys.mapMatrix_flowPoly s (N + 1)) (Sum.inr i)) (Sum.inl j)
  have h2 := congrFun (congrFun (congrArg toBlocks₂₁ (sys.flow_eq_fromBlocks s (N + 1))) i) j
  simpa [flow3PolyMatrix, toBlocks₂₁] using h1.trans h2

theorem eval_det_jacobiMatrixPoly (sys : LQRSystem n) (N : ℕ) (s : ℝ) :
    (sys.jacobiMatrixPoly N).det.eval s = (sys.jacobiMatrix N s).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det,
    sys.jacobiMatrix_eq_jacobiT_sub_smul_jacobiQ N s]
  congr 1; ext p q
  simp only [jacobiMatrixPoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

private theorem poly_ext_eval {p q : ℝ[X]} (h : ∀ s : ℝ, p.eval s = q.eval s) : p = q :=
  p.eq_of_infinite_eval_eq q (by simpa [h] using Set.infinite_univ)

/-- **Lemma 5** (polynomial proportionality identity, Section 4,
lines 738--768 and 831--834): $\det(T - X Q) = C \cdot \det(\Phi_{N+1}^3(X))$ in $\mathbb{R}[X]$
with $C = \det(P_0^{N+1}) \prod_{k=0}^N \det(\Gamma_k^{-1})$. -/
theorem det_jacobiMatrixPoly {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiMatrixPoly N).det =
      Polynomial.C ((sys.propagator 0 (N + 1)).det *
        ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det) *
      sys.flow3Poly N := by
  let P : ℝ[X] := ∏ k ∈ Finset.range N, sys.flow3Poly k
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hev : P.eval 0 = 0 := by rw [hP0, Polynomial.eval_zero]
    have hunit : IsUnit (P.eval 0) := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k _ ↦ ?_
      rw [sys.eval_flow3Poly k 0]
      exact sys.isUnit_det_flow3_at_zero h k
    exact hunit.ne_zero hev
  refine mul_right_cancel₀ hP_ne ?_
  apply poly_ext_eval
  intro s
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    sys.eval_det_jacobiMatrixPoly, sys.eval_flow3Poly]
  have hid := sys.det_jacobiMatrix_mul_prod_flow3 h N s
  linarith

/-- **Lemma 5** (`\label{lemma:char_polynomial}`, Section 4, line 740): $\det(\Phi_{N+1}^3(X))$
and $\det(T - X Q)$ are nonzero scalar multiples of each other in $\mathbb{R}[X]$. -/
theorem associated_flow3Poly_det_jacobiMatrixPoly {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    Associated (sys.flow3Poly N) (sys.jacobiMatrixPoly N).det := by
  have hc : IsUnit ((sys.propagator 0 (N + 1)).det *
      ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det) := by
    refine (sys.isUnit_det_propagator h 0 (N + 1)).mul ?_
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun k _ ↦ sys.isUnit_det_GammaInv h k
  have hcC : IsUnit (Polynomial.C ((sys.propagator 0 (N + 1)).det *
      ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det)) := hc.map Polynomial.C
  refine ⟨hcC.unit, ?_⟩
  rw [sys.det_jacobiMatrixPoly h N, IsUnit.unit_spec, mul_comm]

/-- Master determinant identity `(21)` (Section 4, line 833):
$\det(\mathcal{I}_s) = \det(T - sQ) = \det(\Phi_{N+1}^3(s)) \det(P_0^{N+1}) \prod_{k=0}^N
\det(\Gamma_k^{-1})$. -/
theorem det_jacobiMatrix (sys : LQRSystem n) (h : sys.InvertibilityAssumption)
    (N : ℕ) (s : ℝ) :
    (sys.jacobiMatrix N s).det =
      (sys.flow3 s (N + 1)).det * (sys.propagator 0 (N + 1)).det *
        ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det := by
  have hpoly := congrArg (Polynomial.eval s) (sys.det_jacobiMatrixPoly h N)
  rw [sys.eval_det_jacobiMatrixPoly, Polynomial.eval_mul, Polynomial.eval_C,
    sys.eval_flow3Poly] at hpoly
  linarith

/-- **Theorem 2** (`\label{thm:det}`, equation `(6)` `\label{eq:det_formula}`, Section 1.2,
line 229): the determinant of the LQR cost functional $\mathcal{J}$ restricted to solutions of
equation `(3)` with $x_0 = x_{N+1} = 0$ (represented in interior state coordinates by the matrix
$\frac{1}{2} \mathcal{I}_1$) is
$\det(\mathcal{J}) = 2^{-nN} \det(\Phi_{N+1}^3(1)) \det(P_0^{N+1}) \prod_{k=0}^N
\det(\Gamma_k^{-1})$. -/
theorem thm_det (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    ((1 / 2 : ℝ) • sys.jacobiMatrix N 1).det =
      (2 : ℝ)⁻¹ ^ (n * N) * (sys.flow3 1 (N + 1)).det *
        (sys.propagator 0 (N + 1)).det *
        ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det := by
  rw [Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm N n, one_div, sys.det_jacobiMatrix h N 1]
  ring

end LQRSystem

/-- **Corollary 1 (determinant formula)** (Section 1.2, line 251): for any block Jacobi matrix
$\mathcal{I} = \text{blockJacobiMatrix } S\; R$ with invertible superdiagonal blocks $R_k$,
$\det(\mathcal{I}) = (-1)^{nN} \det(\Phi_{N+1}^3(1)) \prod_{k=1}^N \det(R_k)$. -/
theorem cor_det_blockJacobiMatrix {n N : ℕ}
    (S R : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hR : ∀ k : Fin N, IsUnit (R k).det) :
    (blockJacobiMatrix S R).det =
      (-1 : ℝ) ^ (n * N) * ((LQRSystem.ofBlockJacobi S R).flow3 1 (N + 1)).det *
        ∏ k : Fin N, (R k).det := by
  let sys := LQRSystem.ofBlockJacobi S R
  have hsys : sys.InvertibilityAssumption :=
    LQRSystem.invertibilityAssumption_ofBlockJacobi S R hR
  rw [← LQRSystem.jacobiMatrix_ofBlockJacobi S R, sys.det_jacobiMatrix hsys N 1]
  have hgamma : ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det = 1 := by
    refine Finset.prod_eq_one fun k _ ↦ ?_
    simp [sys]
  have hprop0 : (sys.propagator 0 1).det = 1 := by
    simp [sys, LQRSystem.propagator_succ_right]
  have hprop1 : (sys.propagator 1 (N + 1)).det =
      (-1 : ℝ) ^ (n * N) * ∏ k : Fin N, (R k).det := by
    rw [← sys.prod_det_propagator_succ hsys N,
      ← Fin.prod_univ_eq_prod_range (fun k ↦ (sys.propagator (k + 1) (k + 2)).det) N]
    have hstep : ∏ k : Fin N, (sys.propagator (k.val + 1) (k.val + 2)).det =
        ∏ k : Fin N, ((-1 : ℝ) ^ n * (R k).det) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [LQRSystem.ofBlockJacobi_propagator_succ S R k, Matrix.det_neg, Fintype.card_fin,
        Matrix.det_transpose]
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  have hprop : (sys.propagator 0 (N + 1)).det =
      (-1 : ℝ) ^ (n * N) * ∏ k : Fin N, (R k).det := by
    rw [← sys.propagator_mul hsys 0 1 (N + 1), Matrix.det_mul, hprop0, mul_one, hprop1]
  rw [hgamma, mul_one, hprop]
  ring

end

end Papers.arxiv_2212_07642
