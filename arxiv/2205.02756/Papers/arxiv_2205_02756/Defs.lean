module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rajendra Bhatia and Rajesh Sharma, "Eigenvalues and Diagonal Elements", arXiv:2205.02756
(2022-04-03), https://arxiv.org/abs/2205.02756. Original paper copyright (c) 2022 Rajendra Bhatia
and Rajesh Sharma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Core Definitions: Sorted Diagonals, Matrix Classes $\mathcal{P}$ and $\mathcal{I}$, and Splitting

Standing mathematical definitions from Rajendra Bhatia and Rajesh Sharma, *Eigenvalues and Diagonal
Elements* (`arXiv:2205.02756`), scoped strictly inside `namespace Papers.arxiv_2205_02756`:

- `sortedDiag`: increasingly ordered real parts of the diagonal entries $a_1 \le \dots \le a_n$.
- `HasNonnegOffDiag`, `HasPureImagOffDiag`, `IsHermitianNonnegOffDiag` ($\mathcal{P}$), and
  `IsHermitianPureImagOffDiag` ($\mathcal{I}$).
- `weightedSignlessLapMatrix`: signless Laplacian $Q(G, w) = D(G, w) + A(G, w)$ of a weighted
  simple graph.
- `diagPart`, `offDiagPart`: additive splitting $A = D + M$ (`Equation (8)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02756

open Finset Function Matrix
open scoped BigOperators Matrix

/-! ### Ordered Diagonal Entries -/

section SortedDiag

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Increasingly ordered real parts of the diagonal entries of a square matrix `A : Matrix n n 𝕜`,
indexed by `Fin (Fintype.card n)`. For Hermitian `A`, these are $a_1 \le \cdots \le a_n$. -/
def sortedDiag (A : Matrix n n 𝕜) (k : Fin (Fintype.card n)) : ℝ :=
  TauCeti.orderStatistic k fun i ↦
    RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))

theorem sortedDiag_def (A : Matrix n n 𝕜) (k : Fin (Fintype.card n)) :
    sortedDiag A k = TauCeti.orderStatistic k fun i ↦
      RCLike.re (A ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i)) := by
  rw [sortedDiag]

end SortedDiag

/-! ### Matrix Classes $\mathcal{P}$ and $\mathcal{I}$ -/

section MatrixClasses

/-- A matrix `A : Matrix n n 𝕜` has nonnegative real off-diagonal entries if for all `i ≠ j`,
`A i j` is a nonnegative real scalar. -/
def HasNonnegOffDiag {𝕜 n : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) : Prop :=
  ∀ ⦃i j : n⦄, i ≠ j → (RCLike.re (A i j) : 𝕜) = A i j ∧ 0 ≤ RCLike.re (A i j)

/-- A complex matrix `A : Matrix n n ℂ` has purely imaginary off-diagonal entries if `Re(A i j) = 0`
for all `i ≠ j`. -/
def HasPureImagOffDiag {n : Type*} (A : Matrix n n ℂ) : Prop :=
  ∀ ⦃i j : n⦄, i ≠ j → (A i j).re = 0

/-- The class $\mathcal{P}$ of Hermitian matrices with nonnegative real off-diagonal entries. -/
def IsHermitianNonnegOffDiag {𝕜 n : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) : Prop :=
  A.IsHermitian ∧ HasNonnegOffDiag A

/-- The class $\mathcal{I}$ of complex Hermitian matrices with purely imaginary off-diagonal
entries. -/
def IsHermitianPureImagOffDiag {n : Type*} (A : Matrix n n ℂ) : Prop :=
  A.IsHermitian ∧ HasPureImagOffDiag A

theorem hasNonnegOffDiag_def {𝕜 n : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    HasNonnegOffDiag A =
      (∀ ⦃i j : n⦄, i ≠ j → (RCLike.re (A i j) : 𝕜) = A i j ∧ 0 ≤ RCLike.re (A i j)) := by
  rw [HasNonnegOffDiag]

@[simp]
theorem hasNonnegOffDiag_real_iff {n : Type*} (A : Matrix n n ℝ) :
    HasNonnegOffDiag A ↔ ∀ ⦃i j : n⦄, i ≠ j → 0 ≤ A i j := by
  simp [HasNonnegOffDiag]

@[simp]
theorem hasNonnegOffDiag_complex_iff {n : Type*} (A : Matrix n n ℂ) :
    HasNonnegOffDiag A ↔ ∀ ⦃i j : n⦄, i ≠ j → (A i j).im = 0 ∧ 0 ≤ (A i j).re := by
  simp only [HasNonnegOffDiag, RCLike.re_to_complex, Complex.coe_algebraMap]
  constructor <;> intro h i j hij
  · obtain ⟨hre, hnn⟩ := h hij
    exact ⟨by simpa using (congrArg Complex.im hre).symm, hnn⟩
  · obtain ⟨him, hnn⟩ := h hij
    exact ⟨Complex.ext rfl him.symm, hnn⟩

@[simp]
theorem hasPureImagOffDiag_iff {n : Type*} (A : Matrix n n ℂ) :
    HasPureImagOffDiag A ↔ ∀ ⦃i j : n⦄, i ≠ j → (A i j).re = 0 :=
  Iff.rfl

@[simp]
theorem isHermitianNonnegOffDiag_iff {𝕜 n : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    IsHermitianNonnegOffDiag A ↔ A.IsHermitian ∧ HasNonnegOffDiag A :=
  Iff.rfl

@[simp]
theorem isHermitianPureImagOffDiag_iff {n : Type*} (A : Matrix n n ℂ) :
    IsHermitianPureImagOffDiag A ↔ A.IsHermitian ∧ HasPureImagOffDiag A :=
  Iff.rfl

/-- Extract Hermiticity from membership in $\mathcal{P}$. -/
theorem IsHermitianNonnegOffDiag.isHermitian {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsHermitianNonnegOffDiag A) : A.IsHermitian := hA.1

/-- Extract nonnegative real off-diagonal entries from membership in $\mathcal{P}$. -/
theorem IsHermitianNonnegOffDiag.hasNonnegOffDiag {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsHermitianNonnegOffDiag A) : HasNonnegOffDiag A := hA.2

/-- Extract Hermiticity from membership in $\mathcal{I}$. -/
theorem IsHermitianPureImagOffDiag.isHermitian {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) : A.IsHermitian := hA.1

/-- Extract purely imaginary off-diagonal entries from membership in $\mathcal{I}$. -/
theorem IsHermitianPureImagOffDiag.hasPureImagOffDiag {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) : HasPureImagOffDiag A := hA.2

/-- Principal submatrices preserve nonnegative real off-diagonal entries. -/
theorem HasNonnegOffDiag.submatrix {𝕜 m n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : HasNonnegOffDiag A) (f : m ↪ n) : HasNonnegOffDiag (A.submatrix f f) :=
  fun _ _ hij ↦ hA (f.injective.ne hij)

/-- Principal submatrices of Hermitian matrices in $\mathcal{P}$ remain in $\mathcal{P}$. -/
theorem IsHermitianNonnegOffDiag.submatrix {𝕜 m n : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsHermitianNonnegOffDiag A) (f : m ↪ n) :
    IsHermitianNonnegOffDiag (A.submatrix f f) :=
  ⟨hA.1.submatrix f, hA.2.submatrix f⟩

/-- Principal submatrices preserve purely imaginary off-diagonal entries. -/
theorem HasPureImagOffDiag.submatrix {m n : Type*} {A : Matrix n n ℂ}
    (hA : HasPureImagOffDiag A) (f : m ↪ n) : HasPureImagOffDiag (A.submatrix f f) :=
  fun _ _ hij ↦ hA (f.injective.ne hij)

/-- Principal submatrices of complex Hermitian matrices in $\mathcal{I}$ remain in $\mathcal{I}$. -/
theorem IsHermitianPureImagOffDiag.submatrix {m n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) (f : m ↪ n) :
    IsHermitianPureImagOffDiag (A.submatrix f f) :=
  ⟨hA.1.submatrix f, hA.2.submatrix f⟩

/-- The class $\mathcal{I}$ is closed under negation. -/
theorem isHermitianPureImagOffDiag_neg_iff {n : Type*} {A : Matrix n n ℂ} :
    IsHermitianPureImagOffDiag (-A) ↔ IsHermitianPureImagOffDiag A := by
  refine ⟨fun ⟨hH, hI⟩ ↦ ⟨by simpa using hH.neg, fun i j hij ↦ ?_⟩,
    fun ⟨hH, hI⟩ ↦ ⟨hH.neg, fun i j hij ↦ by simp [hI hij]⟩⟩
  simpa using hI hij

/-- Negating a complex Hermitian matrix in $\mathcal{I}$ remains in $\mathcal{I}$. -/
theorem IsHermitianPureImagOffDiag.neg {n : Type*} {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) : IsHermitianPureImagOffDiag (-A) :=
  isHermitianPureImagOffDiag_neg_iff.mpr hA

end MatrixClasses

/-! ### Weighted Signless Laplacian of a Simple Graph -/

section WeightedSignlessLaplacian

/-- The signless Laplacian matrix $Q(G, w) = D(G, w) + A(G, w)$ of a simple graph `G` with edge
weights `w : V → V → ℝ`. -/
def weightedSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun u ↦ ∑ v : V, if G.Adj u v then w u v else 0) +
    Matrix.of (fun u v ↦ if G.Adj u v then w u v else 0)

theorem weightedSignlessLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) :
    weightedSignlessLapMatrix G w =
      Matrix.diagonal (fun u ↦ ∑ v : V, if G.Adj u v then w u v else 0) +
        Matrix.of (fun u v ↦ if G.Adj u v then w u v else 0) := by
  rw [weightedSignlessLapMatrix]

theorem weightedSignlessLapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (u v : V) :
    weightedSignlessLapMatrix G w u v =
      if u = v then ∑ x : V, if G.Adj u x then w u x else 0
      else if G.Adj u v then w u v else 0 := by
  by_cases huv : u = v
  · subst huv; simp [weightedSignlessLapMatrix_def]
  · simp [weightedSignlessLapMatrix_def, huv]

@[simp]
theorem weightedSignlessLapMatrix_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (u : V) :
    weightedSignlessLapMatrix G w u u = ∑ x : V, if G.Adj u x then w u x else 0 := by
  simp [weightedSignlessLapMatrix_apply]

@[simp]
theorem weightedSignlessLapMatrix_apply_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) {u v : V} (h : u ≠ v) :
    weightedSignlessLapMatrix G w u v = if G.Adj u v then w u v else 0 := by
  simp [weightedSignlessLapMatrix_apply, h]

end WeightedSignlessLaplacian

/-! ### Diagonal / Off-Diagonal Splitting (`Equation (8)`) -/

section Splitting

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- The real diagonal part of `A : Matrix n n 𝕜`, with `(i, i)` entry `RCLike.re (A i i)`. -/
def diagPart [DecidableEq n] (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  diagonal fun i ↦ (RCLike.re (A i i) : 𝕜)

/-- The off-diagonal part `A - diagPart A` of `A : Matrix n n 𝕜`. -/
def offDiagPart [DecidableEq n] (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  A - diagPart A

theorem diagPart_def [DecidableEq n] (A : Matrix n n 𝕜) :
    diagPart A = diagonal fun i ↦ (RCLike.re (A i i) : 𝕜) := by
  rw [diagPart]

theorem offDiagPart_def [DecidableEq n] (A : Matrix n n 𝕜) :
    offDiagPart A = A - diagPart A := by
  rw [offDiagPart]

@[simp]
theorem diagPart_apply_self [DecidableEq n] (A : Matrix n n 𝕜) (i : n) :
    diagPart A i i = (RCLike.re (A i i) : 𝕜) := by
  simp [diagPart_def]

@[simp]
theorem diagPart_apply_ne [DecidableEq n] (A : Matrix n n 𝕜) {i j : n} (h : i ≠ j) :
    diagPart A i j = 0 := by
  simp [diagPart_def, h]

end Splitting

end Papers.arxiv_2205_02756

end
