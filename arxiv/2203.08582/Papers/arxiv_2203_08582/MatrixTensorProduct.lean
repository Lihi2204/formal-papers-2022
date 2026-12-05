module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "On some
   properties of $\omega$-uniqueness in tensor complementarity problem", arXiv:2203.08582,
   https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, and A. K. Das,
"On some properties of ω-uniqueness in tensor complementarity problem", arXiv:2203.08582 (v1),
https://arxiv.org/abs/2203.08582. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.StructuredTensor.Eigenvalue

/-!
# Tensor Preliminaries, Matrix-Tensor Products, and Row-Diagonal Factorization

Formalization of Shao's left/right/two-sided matrix-tensor products, principal sub-tensors, row
sub-tensors, row-diagonal tensors, and majorization matrices from A. Dutta, R. Deb, and
A. K. Das, *On some properties of ω-uniqueness in tensor complementarity problem*
(`arXiv:2203.08582v1`), Section 2, proved under standard Lean axioms.

## Main declarations

* **Shao's matrix-tensor products (`CubicTensor`)**:
  `CubicTensor.leftMatMul`, `CubicTensor.leftMatMul_vecContract`,
  `CubicTensor.rightMatMul`, `CubicTensor.rightMatMul_vecContract`,
  `CubicTensor.biMatMul`, `CubicTensor.biMatMul_apply_of_pos`, `CubicTensor.biMatMul_vecContract`,
  `CubicTensor.biMatMul_biMatMul`, `CubicTensor.biMatMul_one_one`,
  `CubicTensor.leftMatMul_cons_eq_generalMul`.
* **Principal sub-tensors, row-diagonal tensors, and majorization matrix (`CubicTensor`)**:
  `CubicTensor.principalSubtensor`, `CubicTensor.rowSubtensor`, `CubicTensor.IsRowDiagonal`,
  `CubicTensor.isRowDiagonal_succ_iff_forall_rowSubtensor_isDiagonal`,
  `CubicTensor.majorizationMatrix`, `CubicTensor.rowDiagExampleTensor`,
  `CubicTensor.majExampleTensor`, `CubicTensor.isRowDiagonal_iff_eq_leftMatMul_identity`,
  `CubicTensor.IsRowDiagonal.vecContract_eq_mulVec_powVec`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 2 (`Preliminaries`, `document.tex`, lines 127–129, 160–163,
  226–244, 422–481):
  - Matrix-tensor general products (`document.tex`, lines 127–129, 242–244, 422–481):
    `CubicTensor.leftMatMul`, `CubicTensor.rightMatMul`, `CubicTensor.biMatMul`,
    `CubicTensor.leftMatMul_cons_eq_generalMul`.
  - Definition 2.4 (`document.tex`, lines 160–163): `CubicTensor.principalSubtensor`.
  - Definition 2.14 and Example 2.2 (`document.tex`, lines 226–231):
    `CubicTensor.rowSubtensor`, `CubicTensor.IsRowDiagonal`, `CubicTensor.rowDiagExampleTensor`.
  - Definition 2.15 and Example 2.3 (`document.tex`, lines 233–240):
    `CubicTensor.majorizationMatrix`, `CubicTensor.majExampleTensor`.
  - Theorem 2.1 (`document.tex`, lines 242–244):
    `CubicTensor.isRowDiagonal_iff_eq_leftMatMul_identity`,
    `CubicTensor.IsRowDiagonal.vecContract_eq_mulVec_powVec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open CubicTensor

namespace Papers.arxiv_2203_08582

namespace CubicTensor

/-! ### Section 1: Shao's general matrix-tensor products -/

section MatrixTensorProducts

private lemma sum_ite_prod_erase {m n : ℕ} {R : Type*} [CommSemiring R]
    (k₀ : Fin m) (i : Fin n) (f : Fin m → Fin n → R) :
    (∑ idx : Fin m → Fin n,
      if idx k₀ = i then ∏ k ∈ Finset.univ.erase k₀, f k (idx k) else 0) =
      ∏ k ∈ Finset.univ.erase k₀, ∑ l : Fin n, f k l := by
  let h : Fin m → Fin n → R := fun k l ↦ if k = k₀ then (if l = i then 1 else 0) else f k l
  have hlhs : ∏ k : Fin m, ∑ l : Fin n, h k l =
      ∏ k ∈ Finset.univ.erase k₀, ∑ l : Fin n, f k l := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ l : Fin n, h k l) (Finset.mem_univ k₀)]
    have hk₀ : ∑ l : Fin n, h k₀ l = 1 := by simp [h]
    rw [hk₀, one_mul]
    exact Finset.prod_congr rfl fun k hk ↦ by simp [h, (Finset.mem_erase.mp hk).1]
  rw [← hlhs, show (∏ k : Fin m, ∑ l : Fin n, h k l) =
      ∑ idx : Fin m → Fin n, ∏ k : Fin m, h k (idx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum h]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ h k (idx k)) (Finset.mem_univ k₀)]
  have hprod : ∏ k ∈ Finset.univ.erase k₀, h k (idx k) =
      ∏ k ∈ Finset.univ.erase k₀, f k (idx k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [h, (Finset.mem_erase.mp hk).1]
  rw [hprod]
  by_cases hi : idx k₀ = i <;> simp [h, hi]

/-- Left matrix-tensor product `P · A` of an `n × n` matrix `P` and a cubic tensor
`A : CubicTensor m n R` (`0` when `m = 0`). -/
def leftMatMul {m n : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) : CubicTensor m n R :=
  fun idx ↦ if hm : 0 < m then
    ∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j) else 0

theorem leftMatMul_def {m n : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) :
    leftMatMul P A = fun idx ↦ if hm : 0 < m then
      ∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j) else 0 := rfl

@[simp, grind =]
theorem leftMatMul_apply {m n : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (idx : Fin m → Fin n) :
    leftMatMul P A idx = if hm : 0 < m then
      ∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j) else 0 := rfl

/-- Entrywise evaluation of `CubicTensor.leftMatMul` when `0 < m`. -/
theorem leftMatMul_apply_of_pos {m n : ℕ} {R : Type*} [Semiring R] (hm : 0 < m)
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (idx : Fin m → Fin n) :
    leftMatMul P A idx = ∑ j : Fin n, P (idx ⟨0, hm⟩) j * A (Function.update idx ⟨0, hm⟩ j) := by
  simp only [leftMatMul_apply, hm, ↓reduceDIte]

/-- Vector contraction law for left matrix multiplication:
`(leftMatMul P A).vecContract x = P *ᵥ A.vecContract x` when `0 < m`. -/
theorem leftMatMul_vecContract {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (x : Fin n → R) :
    (leftMatMul P A).vecContract x = P *ᵥ A.vecContract x := by
  let k₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase k₀
  funext i
  rw [vecContract_apply_of_pos hm, Matrix.mulVec, dotProduct]
  have hsplit (idx : Fin m → Fin n) :
      (if idx k₀ = i then leftMatMul P A idx * ∏ k ∈ s, x (idx k) else 0) =
        ∑ j : Fin n, P i j *
          if idx k₀ = i then A (Function.update idx k₀ j) * ∏ k ∈ s, x (idx k) else 0 := by
    by_cases hi : idx k₀ = i
    · have hi' : idx ⟨0, hm⟩ = i := hi
      simp only [hi, hi', ↓reduceIte, leftMatMul_apply_of_pos hm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    · have hi' : idx k₀ ≠ i := hi
      simp only [hi', ↓reduceIte]
      exact (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  have hrew : (∑ idx : Fin m → Fin n,
      if idx k₀ = i then leftMatMul P A idx * ∏ k ∈ s, x (idx k) else 0) =
      ∑ idx : Fin m → Fin n, ∑ j : Fin n, P i j *
        if idx k₀ = i then A (Function.update idx k₀ j) * ∏ k ∈ s, x (idx k) else 0 :=
    Finset.sum_congr rfl fun idx _ ↦ hsplit idx
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, vecContract_apply_of_pos hm]
  congr 1
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    { toFun := fun idx ↦ Function.update idx k₀ (Equiv.swap i j (idx k₀))
      invFun := fun idx ↦ Function.update idx k₀ (Equiv.swap i j (idx k₀))
      left_inv := fun idx ↦ by simp [Function.update_idem, Function.update_self]
      right_inv := fun idx ↦ by simp [Function.update_idem, Function.update_self] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have he0 : e idx k₀ = Equiv.swap i j (idx k₀) := by simp [e]
  have heq : (e idx k₀ = i) ↔ (idx k₀ = j) := by
    rw [he0]
    exact ⟨fun h ↦ by simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap i j) h,
      fun h ↦ by rw [h, Equiv.swap_apply_right]⟩
  by_cases hj : idx k₀ = j
  · have hei : e idx k₀ = i := heq.mpr hj
    have hupd : Function.update (e idx) k₀ j = idx := by
      ext k
      by_cases hk : k = k₀
      · subst hk; simp [hj]
      · simp [e, hk]
    have hprod : ∏ k ∈ s, x (e idx k) = ∏ k ∈ s, x (idx k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [e, (Finset.mem_erase.mp hk).1]
    have hL :
        (if e idx k₀ = i then A (Function.update (e idx) k₀ j) * ∏ k ∈ s, x (e idx k) else 0) =
          A idx * ∏ k ∈ s, x (idx k) := by
      simp only [hei, ↓reduceIte, hupd, hprod]
    have hR : (if idx ⟨0, hm⟩ = j then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0) =
        A idx * ∏ k ∈ s, x (idx k) := by
      simp only [show idx ⟨0, hm⟩ = j from hj, ↓reduceIte]; rfl
    exact hL.trans hR.symm
  · have hnei : e idx k₀ ≠ i := mt heq.mp hj
    have hL :
        (if e idx k₀ = i then A (Function.update (e idx) k₀ j) * ∏ k ∈ s, x (e idx k) else 0) =
          0 := by
      simp only [hnei, ↓reduceIte]
    have hR :
        (if idx ⟨0, hm⟩ = j then A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) else 0) =
          0 := by
      simp only [show idx ⟨0, hm⟩ ≠ j from hj, ↓reduceIte]
    exact hL.trans hR.symm

/-- Right matrix-tensor product `A · Q` of a cubic tensor `A : CubicTensor m n R` and an
`n × n` matrix `Q` (`0` when `m = 0`). -/
def rightMatMul {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) : CubicTensor m n R :=
  fun idx ↦ if hm : 0 < m then
    ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
      A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
    else 0
  else 0

theorem rightMatMul_def {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) :
    rightMatMul A Q = fun idx ↦ if hm : 0 < m then
      ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
      else 0
    else 0 := rfl

@[simp, grind =]
theorem rightMatMul_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    rightMatMul A Q idx = if hm : 0 < m then
      ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
      else 0
    else 0 := rfl

/-- Entrywise evaluation of `CubicTensor.rightMatMul` when `0 < m`. -/
theorem rightMatMul_apply_of_pos {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) (idx : Fin m → Fin n) :
    rightMatMul A Q idx =
      ∑ jdx : Fin m → Fin n, if jdx ⟨0, hm⟩ = idx ⟨0, hm⟩ then
        A jdx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
      else 0 := by
  simp only [rightMatMul_apply, hm, ↓reduceDIte]

/-- Vector contraction law for right matrix multiplication:
`(rightMatMul A Q).vecContract x = A.vecContract (Q *ᵥ x)` when `0 < m`. -/
theorem rightMatMul_vecContract {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (rightMatMul A Q).vecContract x = A.vecContract (Q *ᵥ x) := by
  let k₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase k₀
  funext i
  rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
  have hsplit (idx : Fin m → Fin n) :
      (if idx k₀ = i then rightMatMul A Q idx * ∏ k ∈ s, x (idx k) else 0) =
        ∑ jdx : Fin m → Fin n,
          (if jdx k₀ = i then A jdx else 0) *
            if idx k₀ = i then ∏ k ∈ s, (Q (jdx k) (idx k) * x (idx k)) else 0 := by
    by_cases hi : idx k₀ = i
    · have hi' : idx ⟨0, hm⟩ = i := hi
      simp only [hi, hi', ↓reduceIte, rightMatMul_apply_of_pos hm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun jdx _ ↦ ?_
      by_cases hj : jdx k₀ = i
      · have hj' : jdx ⟨0, hm⟩ = i := hj
        simp only [hj, hj', ↓reduceIte, Finset.prod_mul_distrib]
        change (A jdx * ∏ k ∈ s, Q (jdx k) (idx k)) * ∏ k ∈ s, x (idx k) =
          A jdx * ((∏ k ∈ s, Q (jdx k) (idx k)) * ∏ k ∈ s, x (idx k))
        ring
      · have hj' : jdx ⟨0, hm⟩ ≠ i := hj
        simp only [hj, hj', ↓reduceIte, zero_mul]
    · have hi' : idx k₀ ≠ i := hi
      simp only [hi', ↓reduceIte]
      exact (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  have hrew : (∑ idx : Fin m → Fin n,
      if idx k₀ = i then rightMatMul A Q idx * ∏ k ∈ s, x (idx k) else 0) =
      ∑ idx : Fin m → Fin n, ∑ jdx : Fin m → Fin n,
        (if jdx k₀ = i then A jdx else 0) *
          if idx k₀ = i then ∏ k ∈ s, (Q (jdx k) (idx k) * x (idx k)) else 0 :=
    Finset.sum_congr rfl fun idx _ ↦ hsplit idx
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rw [← Finset.mul_sum, sum_ite_prod_erase k₀ i (fun k l ↦ Q (jdx k) l * x l)]
  by_cases hj : jdx k₀ = i
  · have hj0 : jdx ⟨0, hm⟩ = i := hj
    simp only [hj, hj0, ↓reduceIte]; rfl
  · have hj0 : jdx ⟨0, hm⟩ ≠ i := hj
    simp only [hj, hj0, ↓reduceIte, zero_mul]

/-- Two-sided matrix-tensor product `P A Q = leftMatMul P (rightMatMul A Q)`. -/
def biMatMul {m n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) :
    CubicTensor m n R :=
  leftMatMul P (rightMatMul A Q)

theorem biMatMul_def {m n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) :
    biMatMul P A Q = leftMatMul P (rightMatMul A Q) := rfl

/-- Entrywise evaluation of `CubicTensor.biMatMul` when `0 < m`. -/
theorem biMatMul_apply_of_pos {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R)
    (idx : Fin m → Fin n) :
    biMatMul P A Q idx = ∑ jdx : Fin m → Fin n,
      P (idx ⟨0, hm⟩) (jdx ⟨0, hm⟩) * A jdx *
        ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k) := by
  let k₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase k₀
  rw [biMatMul_def, leftMatMul_apply_of_pos hm]
  have hterm (j : Fin n) :
      P (idx k₀) j * rightMatMul A Q (Function.update idx k₀ j) =
        ∑ jdx : Fin m → Fin n,
          if jdx k₀ = j then
            P (idx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q (jdx k) (idx k)
          else 0 := by
    rw [rightMatMul_apply_of_pos hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    have h0 : Function.update idx k₀ j ⟨0, hm⟩ = j := Function.update_self k₀ j idx
    rw [h0]
    by_cases hj : jdx k₀ = j
    · have hj' : jdx ⟨0, hm⟩ = j := hj
      simp only [hj, hj', ↓reduceIte]
      have hprod : ∏ k ∈ s, Q (jdx k) (Function.update idx k₀ j k) = ∏ k ∈ s, Q (jdx k) (idx k) :=
        Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      change P (idx k₀) j * (A jdx * ∏ k ∈ s, Q (jdx k) (Function.update idx k₀ j k)) =
        P (idx k₀) j * A jdx * ∏ k ∈ s, Q (jdx k) (idx k)
      rw [hprod, mul_assoc]
    · have hj' : jdx ⟨0, hm⟩ ≠ j := hj
      simp only [hj, hj', ↓reduceIte, mul_zero]
  have hrew : (∑ j : Fin n, P (idx k₀) j * rightMatMul A Q (Function.update idx k₀ j)) =
      ∑ j : Fin n, ∑ jdx : Fin m → Fin n,
        if jdx k₀ = j then P (idx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q (jdx k) (idx k) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  rw [Finset.sum_eq_single (jdx k₀)]
  · simp only [↓reduceIte]; rfl
  · intro j _ hj; have hne : jdx k₀ ≠ j := hj.symm; simp only [hne, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =]
theorem biMatMul_apply {m n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R)
    (idx : Fin m → Fin n) :
    biMatMul P A Q idx = if hm : 0 < m then
      ∑ jdx : Fin m → Fin n,
        P (idx ⟨0, hm⟩) (jdx ⟨0, hm⟩) * A jdx *
          ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, Q (jdx k) (idx k)
    else 0 := by
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    exact biMatMul_apply_of_pos hm P A Q idx
  · simp only [biMatMul_def, leftMatMul_apply, hm, ↓reduceDIte]

/-- Vector contraction law for two-sided matrix multiplication:
`(biMatMul P A Q).vecContract x = P *ᵥ A.vecContract (Q *ᵥ x)` when `0 < m`. -/
theorem biMatMul_vecContract {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) :
    (biMatMul P A Q).vecContract x = P *ᵥ A.vecContract (Q *ᵥ x) := by
  rw [biMatMul_def, leftMatMul_vecContract hm, rightMatMul_vecContract hm]

/-- Associativity of two-sided matrix-tensor multiplication when `0 < m`. -/
theorem biMatMul_biMatMul {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (P₂ P₁ : Matrix (Fin n) (Fin n) R) (A : CubicTensor m n R)
    (Q₁ Q₂ : Matrix (Fin n) (Fin n) R) :
    biMatMul P₂ (biMatMul P₁ A Q₁) Q₂ = biMatMul (P₂ * P₁) A (Q₁ * Q₂) := by
  let k₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase k₀
  funext idx
  rw [biMatMul_apply_of_pos hm, biMatMul_apply_of_pos hm]
  simp_rw [biMatMul_apply_of_pos hm, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  have hrew : ∀ mdx : Fin m → Fin n,
      P₂ (idx k₀) (mdx k₀) * (P₁ (mdx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q₁ (jdx k) (mdx k)) *
        ∏ k ∈ s, Q₂ (mdx k) (idx k) =
      A jdx * ((P₂ (idx k₀) (mdx k₀) * P₁ (mdx k₀) (jdx k₀)) *
        ∏ k ∈ s, (Q₁ (jdx k) (mdx k) * Q₂ (mdx k) (idx k))) := fun mdx ↦ by
    have hpm : (∏ k ∈ s, Q₁ (jdx k) (mdx k)) * ∏ k ∈ s, Q₂ (mdx k) (idx k) =
        ∏ k ∈ s, Q₁ (jdx k) (mdx k) * Q₂ (mdx k) (idx k) := (Finset.prod_mul_distrib).symm
    calc
      P₂ (idx k₀) (mdx k₀) * (P₁ (mdx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q₁ (jdx k) (mdx k)) *
          ∏ k ∈ s, Q₂ (mdx k) (idx k)
          = A jdx * ((P₂ (idx k₀) (mdx k₀) * P₁ (mdx k₀) (jdx k₀)) *
              ((∏ k ∈ s, Q₁ (jdx k) (mdx k)) * ∏ k ∈ s, Q₂ (mdx k) (idx k))) := by ring
      _ = A jdx * ((P₂ (idx k₀) (mdx k₀) * P₁ (mdx k₀) (jdx k₀)) *
              ∏ k ∈ s, (Q₁ (jdx k) (mdx k) * Q₂ (mdx k) (idx k))) := by rw [hpm]
  have hrew1 : (∑ mdx : Fin m → Fin n,
      P₂ (idx k₀) (mdx k₀) * (P₁ (mdx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q₁ (jdx k) (mdx k)) *
        ∏ k ∈ s, Q₂ (mdx k) (idx k)) =
      ∑ mdx : Fin m → Fin n, A jdx * ((P₂ (idx k₀) (mdx k₀) * P₁ (mdx k₀) (jdx k₀)) *
        ∏ k ∈ s, (Q₁ (jdx k) (mdx k) * Q₂ (mdx k) (idx k))) :=
    Finset.sum_congr rfl fun mdx _ ↦ hrew mdx
  change (∑ mdx : Fin m → Fin n,
      P₂ (idx k₀) (mdx k₀) * (P₁ (mdx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, Q₁ (jdx k) (mdx k)) *
        ∏ k ∈ s, Q₂ (mdx k) (idx k)) =
    (P₂ * P₁) (idx k₀) (jdx k₀) * A jdx * ∏ k ∈ s, (Q₁ * Q₂) (jdx k) (idx k)
  rw [hrew1, ← Finset.mul_sum, mul_comm ((P₂ * P₁) (idx k₀) (jdx k₀)) (A jdx), mul_assoc (A jdx)]
  congr 1
  let h : Fin m → Fin n → R := fun k l ↦
    if k = k₀ then P₂ (idx k₀) l * P₁ l (jdx k₀) else Q₁ (jdx k) l * Q₂ l (idx k)
  have hprod : ∏ k : Fin m, ∑ l : Fin n, h k l =
      (P₂ * P₁) (idx k₀) (jdx k₀) * ∏ k ∈ s, (Q₁ * Q₂) (jdx k) (idx k) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ l : Fin n, h k l) (Finset.mem_univ k₀)]
    have hk₀ : (∑ l : Fin n, h k₀ l) = (P₂ * P₁) (idx k₀) (jdx k₀) := by
      simp [h, Matrix.mul_apply]
    have hrest : (∏ k ∈ s, ∑ l : Fin n, h k l) = ∏ k ∈ s, (Q₁ * Q₂) (jdx k) (idx k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp [h, (Finset.mem_erase.mp hk).1, Matrix.mul_apply]
    rw [hk₀, hrest]
  rw [← hprod, show (∏ k : Fin m, ∑ l : Fin n, h k l) =
      ∑ mdx : Fin m → Fin n, ∏ k : Fin m, h k (mdx k) by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum h]
  refine Finset.sum_congr rfl fun mdx _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ h k (mdx k)) (Finset.mem_univ k₀)]
  have h0 : h k₀ (mdx k₀) = P₂ (idx k₀) (mdx k₀) * P₁ (mdx k₀) (jdx k₀) := by simp [h]
  have h1 : (∏ k ∈ s, h k (mdx k)) = ∏ k ∈ s, Q₁ (jdx k) (mdx k) * Q₂ (mdx k) (idx k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [h, (Finset.mem_erase.mp hk).1]
  rw [h0, h1]

/-- Identity law for two-sided matrix-tensor multiplication when `0 < m`. -/
theorem biMatMul_one_one {m n : ℕ} {R : Type*} [CommSemiring R] (hm : 0 < m)
    (A : CubicTensor m n R) : biMatMul 1 A 1 = A := by
  let k₀ : Fin m := ⟨0, hm⟩
  let s : Finset (Fin m) := Finset.univ.erase k₀
  funext idx
  rw [biMatMul_apply_of_pos hm, Finset.sum_eq_single idx]
  · simp
  · intro jdx _ hne
    by_cases h0 : jdx k₀ = idx k₀
    · have ⟨k, hk⟩ : ∃ k : Fin m, jdx k ≠ idx k := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      have hks : k ∈ s := Finset.mem_erase.mpr ⟨fun hk0 ↦ hk (hk0 ▸ h0), Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hks (by simp [hk]), mul_zero]
    · have h0' : idx ⟨0, hm⟩ ≠ jdx ⟨0, hm⟩ := Ne.symm h0
      simp only [Matrix.one_apply, h0', ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Bridge between `CubicTensor.leftMatMul` and Shao's general product `Hypermatrix.generalMul`
against `CubicTensor.ofMatrix P`. -/
theorem leftMatMul_cons_eq_generalMul {m n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (A : CubicTensor (m + 1) n R) (i : Fin n)
    (t : Fin m → Fin n) :
    leftMatMul P A (Fin.cons i t) =
      Hypermatrix.generalMul (CubicTensor.ofMatrix P) A i (fun _ ↦ t) := by
  rw [leftMatMul_apply_of_pos (Nat.succ_pos m), Hypermatrix.generalMul_def]
  let e : Fin n ≃ (Fin 1 → Fin n) := (Equiv.funUnique (Fin 1) (Fin n)).symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he : e j = fun _ ↦ j := rfl
  have hupd : Function.update (Fin.cons (α := fun _ : Fin (m + 1) ↦ Fin n) i t)
      ⟨0, Nat.succ_pos m⟩ j = Fin.cons j t := by
    ext k
    cases k using Fin.cases with
    | zero => rfl
    | succ l => simp
  simp only [he, Fin.cons_zero, hupd, ofMatrix_apply, Fin.prod_univ_one]
  rfl

end MatrixTensorProducts

/-! ### Section 2: Principal sub-tensors, row-diagonal tensors, and majorization matrix -/

section SubtensorsAndRowDiagonal

/-- Principal sub-tensor `A_J` obtained by restricting every mode index to `J : Finset (Fin n)`
via its canonical order embedding `Fin J.card ↪o Fin n`. -/
def principalSubtensor {m n : ℕ} {R : Type*} (A : CubicTensor m n R) (J : Finset (Fin n)) :
    CubicTensor m J.card R :=
  fun idx ↦ A (fun k ↦ J.orderEmbOfFin rfl (idx k))

theorem principalSubtensor_def {m n : ℕ} {R : Type*}
    (A : CubicTensor m n R) (J : Finset (Fin n)) :
    principalSubtensor A J = fun idx ↦ A (fun k ↦ J.orderEmbOfFin rfl (idx k)) := rfl

@[simp, grind =]
theorem principalSubtensor_apply {m n : ℕ} {R : Type*}
    (A : CubicTensor m n R) (J : Finset (Fin n)) (idx : Fin m → Fin J.card) :
    principalSubtensor A J idx = A (fun k ↦ J.orderEmbOfFin rfl (idx k)) := rfl

/-- The `i`-th row sub-tensor `R_i(A)` obtained by fixing the first mode of an order-`(m + 1)`
cubic tensor to `i : Fin n`. -/
def rowSubtensor {m n : ℕ} {R : Type*} (A : CubicTensor (m + 1) n R) (i : Fin n) :
    CubicTensor m n R :=
  fun idx ↦ A (Fin.cons i idx)

theorem rowSubtensor_def {m n : ℕ} {R : Type*} (A : CubicTensor (m + 1) n R) (i : Fin n) :
    rowSubtensor A i = fun idx ↦ A (Fin.cons i idx) := rfl

@[simp, grind =]
theorem rowSubtensor_apply {m n : ℕ} {R : Type*}
    (A : CubicTensor (m + 1) n R) (i : Fin n) (idx : Fin m → Fin n) :
    rowSubtensor A i idx = A (Fin.cons i idx) := rfl

/-- A cubic tensor `A` is **row diagonal** if every entry `A idx` vanishes whenever `idx` takes
distinct values on two modes `j, k` with `0 < j.val` and `0 < k.val`. -/
def IsRowDiagonal {m n : ℕ} {R : Type*} [Zero R] (A : CubicTensor m n R) : Prop :=
  ∀ idx : Fin m → Fin n, (∃ j k : Fin m, 0 < j.val ∧ 0 < k.val ∧ idx j ≠ idx k) → A idx = 0

theorem isRowDiagonal_def {m n : ℕ} {R : Type*} [Zero R] (A : CubicTensor m n R) :
    IsRowDiagonal A ↔
      ∀ idx : Fin m → Fin n, (∃ j k : Fin m, 0 < j.val ∧ 0 < k.val ∧ idx j ≠ idx k) → A idx = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRowDiagonal_iff {m n : ℕ} {R : Type*} [Zero R] (A : CubicTensor m n R) :
    IsRowDiagonal A ↔
      ∀ (idx : Fin m → Fin n) (j k : Fin m),
        0 < j.val → 0 < k.val → idx j ≠ idx k → A idx = 0 := by
  simp only [IsRowDiagonal, forall_exists_index, and_imp]

/-- An order-`(m + 1)` cubic tensor is row diagonal if and only if every row sub-tensor
`rowSubtensor A i` is diagonal. -/
theorem isRowDiagonal_succ_iff_forall_rowSubtensor_isDiagonal {m n : ℕ} {R : Type*} [Zero R]
    (A : CubicTensor (m + 1) n R) :
    IsRowDiagonal A ↔ ∀ i : Fin n, (rowSubtensor A i).IsDiagonal := by
  constructor
  · intro hA i idx ⟨j, k, hjk⟩
    rw [rowSubtensor_apply]
    exact (isRowDiagonal_iff A).mp hA (Fin.cons i idx) j.succ k.succ
      (Nat.succ_pos _) (Nat.succ_pos _) (by simpa using hjk)
  · rintro h idx ⟨j, k, hj, hk, hjk⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hj.ne')
    obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_of_val_ne hk.ne')
    have hcons : idx = Fin.cons (idx 0) (Fin.tail idx) := (Fin.cons_self_tail idx).symm
    rw [hcons]
    exact h (idx 0) (Fin.tail idx) ⟨j', k', by simpa [Fin.tail] using hjk⟩

/-- Every diagonal cubic tensor is row diagonal. -/
theorem IsDiagonal.isRowDiagonal {m n : ℕ} {R : Type*} [Zero R] {A : CubicTensor m n R}
    (hA : A.IsDiagonal) : IsRowDiagonal A :=
  fun idx ⟨j, k, _, _, hjk⟩ ↦ hA idx ⟨j, k, hjk⟩

/-- The majorization matrix `M(A)` of a cubic tensor `A`, with `(i, j)`-entry
`A (i, j, j, ..., j)`. -/
def majorizationMatrix {m n : ℕ} {R : Type*} (A : CubicTensor m n R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ A (fun k ↦ if k.val = 0 then i else j)

theorem majorizationMatrix_def {m n : ℕ} {R : Type*} (A : CubicTensor m n R) :
    majorizationMatrix A = Matrix.of fun i j ↦ A (fun k ↦ if k.val = 0 then i else j) := rfl

@[simp, grind =]
theorem majorizationMatrix_apply {m n : ℕ} {R : Type*} (A : CubicTensor m n R) (i j : Fin n) :
    majorizationMatrix A i j = A (fun k ↦ if k.val = 0 then i else j) := rfl

/-- Explicit order-`4`, dimension-`2` row-diagonal real cubic tensor witness with nonzero entries
`a_{0000} = 3`, `a_{1111} = 1`, `a_{0111} = -2`, and `a_{1000} = 1`. -/
def rowDiagExampleTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 3
    else if idx = ![1, 1, 1, 1] then 1
    else if idx = ![0, 1, 1, 1] then -2
    else if idx = ![1, 0, 0, 0] then 1
    else 0

theorem rowDiagExampleTensor_def :
    rowDiagExampleTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 3
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -2
      else if idx = ![1, 0, 0, 0] then 1
      else 0 := rfl

@[simp, grind =]
theorem rowDiagExampleTensor_apply (idx : Fin 4 → Fin 2) :
    rowDiagExampleTensor idx =
      if idx = ![0, 0, 0, 0] then 3
      else if idx = ![1, 1, 1, 1] then 1
      else if idx = ![0, 1, 1, 1] then -2
      else if idx = ![1, 0, 0, 0] then 1
      else 0 := rfl

/-- `rowDiagExampleTensor` is row diagonal. -/
theorem isRowDiagonal_rowDiagExampleTensor : IsRowDiagonal rowDiagExampleTensor := by
  rw [isRowDiagonal_iff]
  intro idx j k hj hk hjk
  have hne : ∀ c : Fin 4 → Fin 2, c 1 = c 2 → c 2 = c 3 → idx ≠ c := fun c h12 h23 heq ↦ by
    have ha := congrFun heq j; have hb := congrFun heq k
    fin_cases j <;> fin_cases k <;> simp_all
  simp [hne ![0, 0, 0, 0] rfl rfl, hne ![1, 1, 1, 1] rfl rfl,
    hne ![0, 1, 1, 1] rfl rfl, hne ![1, 0, 0, 0] rfl rfl]

/-- Explicit order-`4`, dimension-`2` real cubic tensor witness with entries `a_{0000} = 1`,
`a_{0111} = -1`, `a_{1001} = 3`, `a_{0001} = -2`, and `a_{1111} = 2`. -/
def majExampleTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 0] then 1
    else if idx = ![0, 1, 1, 1] then -1
    else if idx = ![1, 0, 0, 1] then 3
    else if idx = ![0, 0, 0, 1] then -2
    else if idx = ![1, 1, 1, 1] then 2
    else 0

theorem majExampleTensor_def :
    majExampleTensor = fun idx ↦
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 1] then 3
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![1, 1, 1, 1] then 2
      else 0 := rfl

@[simp, grind =]
theorem majExampleTensor_apply (idx : Fin 4 → Fin 2) :
    majExampleTensor idx =
      if idx = ![0, 0, 0, 0] then 1
      else if idx = ![0, 1, 1, 1] then -1
      else if idx = ![1, 0, 0, 1] then 3
      else if idx = ![0, 0, 0, 1] then -2
      else if idx = ![1, 1, 1, 1] then 2
      else 0 := rfl

/-- The majorization matrix of `majExampleTensor` is `[[1, -1], [0, 2]]`. -/
theorem majorizationMatrix_majExampleTensor :
    majorizationMatrix majExampleTensor = Matrix.of ![![1, -1], ![0, 2]] := by
  have heq : ∀ i j : Fin 2,
      (fun k : Fin 4 ↦ if k.val = 0 then i else j) = ![i, j, j, j] := fun i j ↦
    funext fun k ↦ by fin_cases k <;> rfl
  have h00 : majExampleTensor ![0, 0, 0, 0] = 1 := by simp
  have h01 : majExampleTensor ![0, 1, 1, 1] = -1 := by
    have hne0 : (![0, 1, 1, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 0] := fun h ↦ by
      have := congrFun h 1; simp at this
    simp [majExampleTensor_apply, hne0]
  have h10 : majExampleTensor ![1, 0, 0, 0] = 0 := by
    have hne0 : (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 0] := fun h ↦ by
      have := congrFun h 0; simp at this
    have hne1 : (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![0, 1, 1, 1] := fun h ↦ by
      have := congrFun h 0; simp at this
    have hne2 : (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![1, 0, 0, 1] := fun h ↦ by
      have := congrFun h 3; simp at this
    have hne3 : (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 1] := fun h ↦ by
      have := congrFun h 0; simp at this
    have hne4 : (![1, 0, 0, 0] : Fin 4 → Fin 2) ≠ ![1, 1, 1, 1] := fun h ↦ by
      have := congrFun h 1; simp at this
    simp [majExampleTensor_apply, hne0, hne1, hne2, hne3, hne4]
  have h11 : majExampleTensor ![1, 1, 1, 1] = 2 := by
    have hne0 : (![1, 1, 1, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 0] := fun h ↦ by
      have := congrFun h 0; simp at this
    have hne1 : (![1, 1, 1, 1] : Fin 4 → Fin 2) ≠ ![0, 1, 1, 1] := fun h ↦ by
      have := congrFun h 0; simp at this
    have hne2 : (![1, 1, 1, 1] : Fin 4 → Fin 2) ≠ ![1, 0, 0, 1] := fun h ↦ by
      have := congrFun h 1; simp at this
    have hne3 : (![1, 1, 1, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 0, 1] := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [majExampleTensor_apply, hne0, hne1, hne2, hne3]
  ext i j
  fin_cases i <;> fin_cases j <;> rw [majorizationMatrix_apply, heq]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Factorization theorem for row-diagonal tensors of order `m ≥ 2`: `A` is row diagonal if and
only if `A = leftMatMul (majorizationMatrix A) (identity m n)`. -/
theorem isRowDiagonal_iff_eq_leftMatMul_identity {m n : ℕ} {R : Type*} [CommSemiring R]
    (hm : 2 ≤ m) (A : CubicTensor m n R) :
    IsRowDiagonal A ↔ A = leftMatMul (majorizationMatrix A) (identity m n) := by
  have h0 : 0 < m := Nat.zero_lt_two.trans_le hm
  let k₀ : Fin m := ⟨0, h0⟩
  let k₁ : Fin m := ⟨1, hm⟩
  have hk₁0 : k₁ ≠ k₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  constructor
  · intro hA
    funext idx
    rw [leftMatMul_apply_of_pos h0]
    by_cases hconst : ∀ k : Fin m, 0 < k.val → idx k = idx k₁
    · rw [Finset.sum_eq_single (idx k₁)]
      · have hid : (identity m n : CubicTensor m n R) (Function.update idx k₀ (idx k₁)) = 1 := by
          rw [identity_apply]
          simp only [h0, ↓reduceDIte]
          split_ifs with h
          · rfl
          · exfalso; apply h; intro k
            by_cases hk : k = k₀
            · subst hk; simp [k₀]
            · rw [Function.update_of_ne hk, Function.update_self]
              exact hconst k (Nat.pos_of_ne_zero fun hv ↦ hk (Fin.ext hv))
        have hidx : (fun k : Fin m ↦ if k.val = 0 then idx k₀ else idx k₁) = idx := by
          ext k
          by_cases hk : k.val = 0
          · have hk0 : k = k₀ := Fin.ext hk
            subst hk0; simp [hk]
          · simp [hk, (hconst k (Nat.pos_of_ne_zero hk)).symm]
        rw [hid, mul_one, majorizationMatrix_apply, hidx]
      · intro j _ hj
        have hne : Function.update idx k₀ j k₁ ≠ Function.update idx k₀ j k₀ := by
          rw [Function.update_of_ne hk₁0, Function.update_self]
          exact hj.symm
        rw [identity_apply_of_ne hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hconst
      obtain ⟨k, hk_pos, hk_ne⟩ := hconst
      rw [hA idx ⟨k, k₁, hk_pos, Nat.zero_lt_one, hk_ne⟩]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hk0 : k ≠ k₀ := Fin.ne_of_val_ne hk_pos.ne'
      have hne : Function.update idx k₀ j k ≠ Function.update idx k₀ j k₁ := by
        rw [Function.update_of_ne hk0, Function.update_of_ne hk₁0]
        exact hk_ne
      rw [identity_apply_of_ne hne, mul_zero]
  · intro hEq
    rw [isRowDiagonal_iff]
    intro idx j k hj hk hjk
    rw [hEq, leftMatMul_apply_of_pos h0]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hj0 : j ≠ k₀ := Fin.ne_of_val_ne hj.ne'
    have hk0 : k ≠ k₀ := Fin.ne_of_val_ne hk.ne'
    have hne : Function.update idx k₀ l j ≠ Function.update idx k₀ l k := by
      rw [Function.update_of_ne hj0, Function.update_of_ne hk0]
      exact hjk
    rw [identity_apply_of_ne hne, mul_zero]

/-- For any row-diagonal tensor `A` of order `m ≥ 2`, vector contraction factors through the
majorization matrix: `A.vecContract x = majorizationMatrix A *ᵥ powVec (m - 1) x`. -/
theorem IsRowDiagonal.vecContract_eq_mulVec_powVec {m n : ℕ} {R : Type*} [CommSemiring R]
    (hm : 2 ≤ m) {A : CubicTensor m n R} (hA : IsRowDiagonal A) (x : Fin n → R) :
    A.vecContract x = majorizationMatrix A *ᵥ powVec (m - 1) x := by
  have h0 : 0 < m := Nat.zero_lt_two.trans_le hm
  conv_lhs => rw [(isRowDiagonal_iff_eq_leftMatMul_identity hm A).mp hA]
  rw [leftMatMul_vecContract h0, vecContract_identity h0]

end SubtensorsAndRowDiagonal

end CubicTensor

end arxiv_2203_08582

end Papers
