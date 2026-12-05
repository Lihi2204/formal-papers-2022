module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "A simple sum
   for simplices", arXiv:2202.05156 (v1), https://arxiv.org/abs/2202.05156. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Definitions for the Simplex Vector Identity

Core definitions from Section 1 of Christian Aebi and Grant Cairns,
"A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.cyclicPoint`: cyclic modulo-$(n+2)$ indexing of points
  $A_0, \dots, A_{n+1} \in \mathbb{R}^n$.
* `Papers.arxiv_2202_05156.simplexEdgeMatrix`: the $n \times n$ edge matrix
  $M_i = [A_{i+2}-A_{i+1} \mid A_{i+3}-A_{i+1} \mid \dots \mid A_{i+n+1}-A_{i+1}]$.
* `Papers.arxiv_2202_05156.simplexDet`: the signed volume determinant $\Delta_i = \det M_i$.
* `Papers.arxiv_2202_05156.simplexOmittedMatrix`: the $n \times n$ matrix obtained by omitting
  $A_{i+1+j}$ from $(A_{i+1}, \dots, A_{i+n+1})$.
* `Papers.arxiv_2202_05156.simplexVectorSum`: the multilinear vector sum
  $f(A_0, \dots, A_{n+1}) = \sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i A_i$.
* `Papers.arxiv_2202_05156.simplexDet_translate`: translation invariance of $\Delta_i$.

## Source correspondence

* Section 1, definitions of $M_i$ and $\Delta_i$
  (`higherdims.tex:130-136`).
* Section 1, translation invariance (`higherdims.tex:170`).
* Section 3, definition of $f$ and omitted-vertex matrices
  (`higherdims.tex:209-226`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section Definitions

/-- Cyclic modulo-$(n + 2)$ indexing of a family `A : Fin (n + 2) → (Fin n → ℝ)`. -/
def cyclicPoint {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (k : ℕ) : Fin n → ℝ :=
  A ⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem cyclicPoint_def {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (k : ℕ) :
    cyclicPoint A k = A ⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
  rfl

theorem cyclicPoint_eq_of_mod_eq {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) {a b : ℕ}
    (h : a % (n + 2) = b % (n + 2)) :
    cyclicPoint A a = cyclicPoint A b := by
  simp only [cyclicPoint_def]
  congr 1
  exact Fin.ext h

@[simp]
theorem cyclicPoint_of_lt {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) {k : ℕ} (hk : k < n + 2) :
    cyclicPoint A k = A ⟨k, hk⟩ := by
  simp [cyclicPoint_def, Nat.mod_eq_of_lt hk]

@[simp]
theorem cyclicPoint_mod {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (k : ℕ) :
    cyclicPoint A (k % (n + 2)) = cyclicPoint A k := by
  simp [cyclicPoint_def]

@[simp]
theorem cyclicPoint_add_mod {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (k : ℕ) :
    cyclicPoint A (k + (n + 2)) = cyclicPoint A k := by
  simp [cyclicPoint_def]

@[simp]
theorem cyclicPoint_finRotate {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (k : ℕ) :
    cyclicPoint (A ∘ finRotate (n + 2)) k = cyclicPoint A (k + 1) := by
  simp only [cyclicPoint_def, Function.comp_apply, finRotate_apply]
  congr 1
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- The $n \times n$ edge matrix $M_i = [A_{i+2}-A_{i+1} \mid \dots \mid A_{i+n+1}-A_{i+1}]$
from Section 1, with indices computed modulo $n + 2$. -/
def simplexEdgeMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r (c : Fin n) ↦
    cyclicPoint A (i.val + c.val + 2) r - cyclicPoint A (i.val + 1) r

@[simp]
theorem simplexEdgeMatrix_apply {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (r c : Fin n) :
    simplexEdgeMatrix A i r c =
      cyclicPoint A (i.val + c.val + 2) r - cyclicPoint A (i.val + 1) r := by
  rfl

/-- The determinant $\Delta_i = \det M_i$, equal to $n!$ times the signed volume of the
$n$-simplex spanned by the vertices other than $A_i$. -/
def simplexDet {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) : ℝ :=
  (simplexEdgeMatrix A i).det

theorem simplexDet_def {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    simplexDet A i = (simplexEdgeMatrix A i).det := by
  rfl

/-- The $n \times n$ matrix
$[A_{i+1} \mid \dots \mid \widehat{A_{i+1+j}} \mid \dots \mid A_{i+n+1}]$
obtained by omitting $A_{i+1+j}$ from the $n + 1$ vertices distinct from $A_i$. -/
def simplexOmittedMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r (c : Fin n) ↦ cyclicPoint A (i.val + 1 + (j.succAbove c).val) r

@[simp]
theorem simplexOmittedMatrix_apply {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (j : Fin (n + 1)) (r c : Fin n) :
    simplexOmittedMatrix A i j r c = cyclicPoint A (i.val + 1 + (j.succAbove c).val) r := by
  rfl

/-- The alternating vector sum
$f(A_0, \dots, A_{n+1}) = \sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i A_i$ defined in Section 3. -/
def simplexVectorSum (n : ℕ) (A : Fin (n + 2) → (Fin n → ℝ)) : Fin n → ℝ :=
  ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i

theorem simplexVectorSum_def (n : ℕ) (A : Fin (n + 2) → (Fin n → ℝ)) :
    simplexVectorSum n A =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i := by
  rfl

/-- Section 1 (line 170): each signed simplex volume determinant $\Delta_i$ is invariant under
simultaneous translation of all vertices by any vector $T \in \mathbb{R}^n$. -/
theorem simplexDet_translate {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (T : Fin n → ℝ)
    (i : Fin (n + 2)) :
    simplexDet (fun j ↦ A j + T) i = simplexDet A i := by
  rw [simplexDet_def, simplexDet_def]
  congr 1
  ext r c
  simp only [simplexEdgeMatrix_apply, cyclicPoint_def, Pi.add_apply]
  ring

/-- The signed volume `(1 / n!) * Δ_i` of the $n$-simplex spanned by the vertices other than
$A_i$ (Section 1, lines 156 and 170). -/
noncomputable def signedSimplexVolume {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (i : Fin (n + 2)) : ℝ :=
  simplexDet A i / (Nat.factorial n : ℝ)

theorem signedSimplexVolume_def {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    signedSimplexVolume A i = simplexDet A i / (Nat.factorial n : ℝ) := by
  rfl

end Definitions

end Papers.arxiv_2202_05156

end
