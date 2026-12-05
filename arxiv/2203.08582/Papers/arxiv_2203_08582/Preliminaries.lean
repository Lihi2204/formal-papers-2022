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

public import PaperLib.LinearAlgebra.StructuredTensor.Positivity
public import PaperLib.Optimization.Complementarity.Copositive
public import Papers.arxiv_2203_08582.MatrixTensorProduct

/-!
# Tensor Complementarity Problems, Structured Tensor Classes, and Section 2 Equivalences

Formalization of tensor complementarity problem (TCP) and $\omega$-uniqueness formulations,
structured tensor classes, and Section 2 results from A. Dutta, R. Deb, and A. K. Das,
*On some properties of ω-uniqueness in tensor complementarity problem* (`arXiv:2203.08582v1`),
proved under standard Lean axioms.

## Main declarations

* **TCP formulations and $\omega$-uniqueness (`Complementarity`)**:
  `Complementarity.IsTCPFeasibleVec`, `Complementarity.IsTCPStrictlyFeasibleVec`,
  `Complementarity.IsTCPFeasible`, `Complementarity.IsTCPStrictlyFeasible`,
  `Complementarity.IsTCPPairSolution`, `Complementarity.IsTCPSolution`,
  `Complementarity.isTCPSolution_iff_exists_isTCPPairSolution`,
  `Complementarity.isTCPSolution_iff_feasibleVec_and_dotProduct_eq_zero`,
  `Complementarity.tcpSolutionSet`, `Complementarity.IsTCPSolvable`,
  `Complementarity.IsTCPWSolution`, `Complementarity.isTCPWSolution_iff_exists_isTCPSolution`,
  `Complementarity.HasWUniqueTCPSolution`,
  `Complementarity.hasWUniqueTCPSolution_iff_forall_isTCPSolution`.
* **Structured tensor classes and Section 2 theorems (`CubicTensor`)**:
  `CubicTensor.IsPosSemidef`, `CubicTensor.IsSemiPositive`, `CubicTensor.IsStrictlySemiPositive`,
  `CubicTensor.IsP0Tensor`, `CubicTensor.isPTensor_iff_exists_ne_zero`,
  `CubicTensor.IsStrongPTensor`, `CubicTensor.IsQTensor`, `CubicTensor.IsColSufficient`,
  `CubicTensor.IsUnrestrictedSP0Tensor`, `CubicTensor.isUnrestrictedSP0Tensor_iff_sup'_nonneg`,
  `CubicTensor.IsStrongP0Tensor`, `CubicTensor.IsWeakPTensor`, `CubicTensor.IsWeakP0Tensor`,
  `CubicTensor.IsR0Tensor`, `CubicTensor.IsRTensor`, `CubicTensor.IsERTensor`,
  `CubicTensor.isP0Tensor_iff_isWeakP0Tensor_of_even`,
  `CubicTensor.isPTensor_iff_isWeakPTensor_of_even`,
  `CubicTensor.IsPTensor.nonempty_and_isCompact_tcpSolutionSet`,
  `CubicTensor.IsStrongPTensor.existsUnique_isTCPSolution`,
  `CubicTensor.IsStrongP0Tensor.tfae_r0_r_er_q`, `CubicTensor.sp0ErrataCounterexample`,
  `CubicTensor.isUnrestrictedSP0_isR0_not_isQ_sp0ErrataCounterexample`,
  `CubicTensor.IsColSufficient.eq_zero_of_isTCPSolution_of_pos`,
  `CubicTensor.IsColSufficient.existsUnique_isTCPSolution_of_pos`,
  `CubicTensor.colSufficientNonAdequateTensor`,
  `CubicTensor.isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor`.

## Source correspondence

* `arXiv:2203.08582v1`, Section 1 (`Introduction`, `document.tex`, lines 89–98):
  - `Complementarity.IsTCPPairSolution`, `Complementarity.IsTCPSolution`,
    `Complementarity.tcpSolutionSet`, `Complementarity.IsTCPWSolution`,
    `Complementarity.HasWUniqueTCPSolution`.
* `arXiv:2203.08582v1`, Section 2 (`Preliminaries`, `document.tex`, lines 154–270):
  - Matrix-tensor products, `principalSubtensor`, `rowSubtensor`, `IsRowDiagonal`,
    `majorizationMatrix`, and Theorem 2.1 are provided in
    `Papers.arxiv-2203.08582.MatrixTensorProduct` (re-exported here).
  - Definition 2.3 (Column adequate matrix, lines 154–157): imported from
    `Matrix.IsColAdequate` in `PaperLib.Optimization.Complementarity.ColumnAdequate`.
  - Definition 2.5 (`document.tex`, lines 180–186): `Complementarity.IsTCPFeasibleVec`,
    `Complementarity.IsTCPStrictlyFeasibleVec`, `Complementarity.IsTCPFeasible`,
    `Complementarity.IsTCPStrictlyFeasible`, `Complementarity.IsTCPSolvable`.
  - Definition 2.6 (`document.tex`, lines 188–190): `CubicTensor.IsPosSemidef` (alongside
    `CubicTensor.IsPosDef` from `StructuredTensor.Positivity`).
  - Definition 2.7 (`document.tex`, lines 192–194): `CubicTensor.IsSemiPositive`,
    `CubicTensor.IsStrictlySemiPositive`.
  - Definition 2.8 (`document.tex`, lines 196–198): `CubicTensor.IsP0Tensor` (alongside
    `CubicTensor.IsPTensor` from `StructuredTensor.Positivity`).
  - Definition 2.9 (`document.tex`, lines 201–203): `CubicTensor.IsStrongPTensor`.
  - Definition 2.10 (`document.tex`, lines 205–207): `CubicTensor.IsQTensor`.
  - Definition 2.11 (`document.tex`, lines 209–211): `CubicTensor.IsColSufficient`.
  - Definition 2.12 (`document.tex`, lines 213–215): `CubicTensor.IsUnrestrictedSP0Tensor`
    (literal unguarded form) and `CubicTensor.IsStrongP0Tensor` (standard Huang–Suo–Wang form).
  - Definition 2.13 (`document.tex`, lines 217–219) and Remark 2.1 (lines 220–222):
    `CubicTensor.IsWeakPTensor`, `CubicTensor.IsWeakP0Tensor`,
    `CubicTensor.isP0Tensor_iff_isWeakP0Tensor_of_even`,
    `CubicTensor.isPTensor_iff_isWeakPTensor_of_even`.
  - Theorem 2.2 (`document.tex`, lines 247–249):
    `CubicTensor.IsPTensor.nonempty_and_isCompact_tcpSolutionSet`.
  - Theorem 2.3 (`document.tex`, lines 251–253):
    `CubicTensor.IsStrongPTensor.existsUnique_isTCPSolution`.
  - Theorem 2.4 (`document.tex`, lines 255–258): `CubicTensor.IsStrongP0Tensor.tfae_r0_r_er_q`
    (repaired under `IsStrongP0Tensor`) and
    `CubicTensor.isUnrestrictedSP0_isR0_not_isQ_sp0ErrataCounterexample`.
  - Theorem 2.5 (`document.tex`, lines 260–262; Example 3.3, lines 376–398):
    `CubicTensor.IsColSufficient.eq_zero_of_isTCPSolution_of_pos`,
    `CubicTensor.IsColSufficient.existsUnique_isTCPSolution_of_pos` (repaired under `∀ i, 0 < q i`),
    and `CubicTensor.isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor`.
  - Theorem 2.6 (Ingleton's theorem, `document.tex`, lines 264–270): proved directly by
    `Matrix.isColAdequate_iff_forall_hasWUniqueLCPSolution` in
    `PaperLib.Optimization.Complementarity.ColumnAdequate`.

## Formalization Notes

* `arXiv:2203.08582v1`, Section 2, Definition 2.12 and Theorem 2.4 (`document.tex`, lines
  213–215, 255–258): Definition 2.12 omits the coordinate-distinctness restriction `x_i ≠ y_i`
  from the maximum `max_{x_i ≠ y_i} (x_i - y_i)(A x^{m-1} - A y^{m-1})_i ≥ 0` of Huang, Suo, and
  Wang (2015). Under the literal unrestricted condition (`IsUnrestrictedSP0Tensor`), any tensor
  satisfying the inequality on a single coordinate (such as the symmetric diagonal tensor
  `CubicTensor.diagonal ![-1, 1]` of order `4` and dimension `2`) satisfies
  `IsUnrestrictedSP0Tensor` and `IsR0Tensor` while failing `IsRTensor`, `IsERTensor`, and
  `IsQTensor`, as proved in `CubicTensor.isUnrestrictedSP0_isR0_not_isQ_sp0ErrataCounterexample`.
  With the standard `x_i ≠ y_i` guard (`CubicTensor.IsStrongP0Tensor`), the equivalence
  `IsR0Tensor ↔ IsRTensor ↔ IsERTensor ↔ IsQTensor` holds
  (`CubicTensor.IsStrongP0Tensor.tfae_r0_r_er_q`).
* `arXiv:2203.08582v1`, Section 2, Theorem 2.5 (`document.tex`, lines 260–262): The hypothesis
  `q ≥ 0` admits `q = 0`, for which `TCP(0, A)` need not have a unique solution at `0`. In
  particular, the order-`4`, dimension-`2` tensor `colSufficientNonAdequateTensor` (Example 3.3,
  `document.tex`, line 377) is column sufficient, yet `TCP(0, colSufficientNonAdequateTensor)`
  admits both `0` and `![1, 0]` as solutions
  (`CubicTensor.isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor`).
  Replacing `q ≥ 0` by strict positivity `∀ i, 0 < q i` recovers unique solvability at `0` for
  order `m ≥ 2` (`CubicTensor.IsColSufficient.existsUnique_isTCPSolution_of_pos`).
-/

@[expose] public section

open CubicTensor Complementarity

namespace Papers.arxiv_2203_08582

namespace Complementarity

/-! ### Section 1: Tensor complementarity problems and ω-uniqueness -/

section TCPFormulations

/-- A vector `x : Fin n → ℝ` is feasible for `TCP(q, A)` if `0 ≤ x i` and
`0 ≤ (A.vecContract x + q) i` for every `i : Fin n`. -/
def IsTCPFeasibleVec {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A.vecContract x + q) i

theorem isTCPFeasibleVec_def {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    IsTCPFeasibleVec A q x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A.vecContract x + q) i := Iff.rfl

@[simp, grind =]
theorem isTCPFeasibleVec_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsTCPFeasibleVec A q x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (A.vecContract x + q) i := Iff.rfl

/-- A vector `x : Fin n → ℝ` is strictly feasible for `TCP(q, A)` if `0 < x i` and
`0 < (A.vecContract x + q) i` for every `i : Fin n`. -/
def IsTCPStrictlyFeasibleVec {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, 0 < (A.vecContract x + q) i

theorem isTCPStrictlyFeasibleVec_def {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    IsTCPStrictlyFeasibleVec A q x ↔ (∀ i, 0 < x i) ∧ ∀ i, 0 < (A.vecContract x + q) i :=
  Iff.rfl

@[simp, grind =]
theorem isTCPStrictlyFeasibleVec_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsTCPStrictlyFeasibleVec A q x ↔ (∀ i, 0 < x i) ∧ ∀ i, 0 < (A.vecContract x + q) i :=
  Iff.rfl

/-- `TCP(q, A)` is feasible if there exists a feasible vector `x : Fin n → ℝ`. -/
def IsTCPFeasible {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Prop :=
  ∃ x, IsTCPFeasibleVec A q x

theorem isTCPFeasible_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    IsTCPFeasible A q ↔ ∃ x, IsTCPFeasibleVec A q x := Iff.rfl

@[simp, grind =]
theorem isTCPFeasible_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    IsTCPFeasible A q ↔ ∃ x, IsTCPFeasibleVec A q x := Iff.rfl

/-- `TCP(q, A)` is strictly feasible if there exists a strictly feasible vector `x : Fin n → ℝ`. -/
def IsTCPStrictlyFeasible {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Prop :=
  ∃ x, IsTCPStrictlyFeasibleVec A q x

theorem isTCPStrictlyFeasible_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    IsTCPStrictlyFeasible A q ↔ ∃ x, IsTCPStrictlyFeasibleVec A q x := Iff.rfl

@[simp, grind =]
theorem isTCPStrictlyFeasible_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    IsTCPStrictlyFeasible A q ↔ ∃ x, IsTCPStrictlyFeasibleVec A q x := Iff.rfl

/-- A pair `(ω, x)` is a pair solution of `TCP(q, A)` if `0 ≤ x i`, `ω = A.vecContract x + q`,
`0 ≤ ω i` for all `i`, and `x ⬝ᵥ ω = 0`. -/
def IsTCPPairSolution {m n : ℕ} (A : CubicTensor m n ℝ) (q ω x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ω = A.vecContract x + q ∧ (∀ i, 0 ≤ ω i) ∧ x ⬝ᵥ ω = 0

theorem isTCPPairSolution_def {m n : ℕ} (A : CubicTensor m n ℝ) (q ω x : Fin n → ℝ) :
    IsTCPPairSolution A q ω x ↔
      (∀ i, 0 ≤ x i) ∧ ω = A.vecContract x + q ∧ (∀ i, 0 ≤ ω i) ∧ x ⬝ᵥ ω = 0 := Iff.rfl

@[simp, grind =]
theorem isTCPPairSolution_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q ω x : Fin n → ℝ} :
    IsTCPPairSolution A q ω x ↔
      (∀ i, 0 ≤ x i) ∧ ω = A.vecContract x + q ∧ (∀ i, 0 ≤ ω i) ∧ x ⬝ᵥ ω = 0 := Iff.rfl

/-- A vector `x : Fin n → ℝ` is an `x`-solution of `TCP(q, A)` if it solves
`NCP(fun z ↦ A.vecContract z + q)`. -/
def IsTCPSolution {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) : Prop :=
  IsNCPSolution (fun z ↦ A.vecContract z + q) x

theorem isTCPSolution_def {m n : ℕ} (A : CubicTensor m n ℝ) (q x : Fin n → ℝ) :
    IsTCPSolution A q x ↔ IsNCPSolution (fun z ↦ A.vecContract z + q) x := Iff.rfl

@[simp, grind =]
theorem isTCPSolution_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsTCPSolution A q x ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A.vecContract x + q) i) ∧
        ∀ i, x i * (A.vecContract x + q) i = 0 := Iff.rfl

/-- `x` solves `TCP(q, A)` if and only if there exists `ω` forming a pair solution `(ω, x)`. -/
theorem isTCPSolution_iff_exists_isTCPPairSolution {m n : ℕ}
    {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsTCPSolution A q x ↔ ∃ ω, IsTCPPairSolution A q ω x := by
  rw [isTCPSolution_def, isNCPSolution_iff_dotProduct_eq_zero]
  constructor
  · rintro ⟨hx, hfx, hdot⟩; exact ⟨A.vecContract x + q, hx, rfl, hfx, hdot⟩
  · rintro ⟨_, hx, rfl, hω, hdot⟩; exact ⟨hx, hω, hdot⟩

/-- `x` solves `TCP(q, A)` if and only if it is TCP-feasible and
`x ⬝ᵥ (A.vecContract x + q) = 0`. -/
theorem isTCPSolution_iff_feasibleVec_and_dotProduct_eq_zero {m n : ℕ}
    {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    IsTCPSolution A q x ↔ IsTCPFeasibleVec A q x ∧ x ⬝ᵥ (A.vecContract x + q) = 0 := by
  rw [isTCPSolution_def, isNCPSolution_iff_dotProduct_eq_zero, isTCPFeasibleVec_def, and_assoc]

/-- The solution set `{x : Fin n → ℝ | IsTCPSolution A q x}` of `TCP(q, A)`. -/
def tcpSolutionSet {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | IsTCPSolution A q x}

theorem tcpSolutionSet_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    tcpSolutionSet A q = {x | IsTCPSolution A q x} := rfl

@[simp, grind =]
theorem mem_tcpSolutionSet {m n : ℕ} {A : CubicTensor m n ℝ} {q x : Fin n → ℝ} :
    x ∈ tcpSolutionSet A q ↔ IsTCPSolution A q x := Iff.rfl

/-- `TCP(q, A)` is solvable if it admits at least one `x`-solution. -/
def IsTCPSolvable {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Prop :=
  ∃ x, IsTCPSolution A q x

theorem isTCPSolvable_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    IsTCPSolvable A q ↔ ∃ x, IsTCPSolution A q x := Iff.rfl

@[simp, grind =]
theorem isTCPSolvable_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    IsTCPSolvable A q ↔ ∃ x, IsTCPSolution A q x := Iff.rfl

/-- A vector `ω : Fin n → ℝ` is an `ω`-solution of `TCP(q, A)` if there exists `x` such that
`(ω, x)` is a pair solution of `TCP(q, A)`. -/
def IsTCPWSolution {m n : ℕ} (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) : Prop :=
  ∃ x, IsTCPPairSolution A q ω x

theorem isTCPWSolution_def {m n : ℕ} (A : CubicTensor m n ℝ) (q ω : Fin n → ℝ) :
    IsTCPWSolution A q ω ↔ ∃ x, IsTCPPairSolution A q ω x := Iff.rfl

@[simp, grind =]
theorem isTCPWSolution_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    IsTCPWSolution A q ω ↔ ∃ x, IsTCPPairSolution A q ω x := Iff.rfl

/-- `ω` is an `ω`-solution of `TCP(q, A)` if and only if `ω = A.vecContract x + q` for some
`x`-solution of `TCP(q, A)`. -/
theorem isTCPWSolution_iff_exists_isTCPSolution {m n : ℕ}
    {A : CubicTensor m n ℝ} {q ω : Fin n → ℝ} :
    IsTCPWSolution A q ω ↔ ∃ x, IsTCPSolution A q x ∧ ω = A.vecContract x + q := by
  constructor
  · rintro ⟨x, hx, rfl, hω, hdot⟩
    exact ⟨x, isTCPSolution_iff_exists_isTCPPairSolution.mpr ⟨_, hx, rfl, hω, hdot⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ω', hx', hω'_eq, hω', hdot⟩ := isTCPSolution_iff_exists_isTCPPairSolution.mp hx
    exact ⟨x, hx', rfl, hω'_eq ▸ hω', hω'_eq ▸ hdot⟩

/-- `TCP(q, A)` has an `ω`-unique solution if all `ω`-solutions of `TCP(q, A)` coincide. -/
def HasWUniqueTCPSolution {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin n → ℝ, IsTCPWSolution A q ω₁ → IsTCPWSolution A q ω₂ → ω₁ = ω₂

theorem hasWUniqueTCPSolution_def {m n : ℕ} (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    HasWUniqueTCPSolution A q ↔
      ∀ ω₁ ω₂ : Fin n → ℝ, IsTCPWSolution A q ω₁ → IsTCPWSolution A q ω₂ → ω₁ = ω₂ := Iff.rfl

@[simp, grind =]
theorem hasWUniqueTCPSolution_iff {m n : ℕ} {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    HasWUniqueTCPSolution A q ↔
      ∀ ω₁ ω₂ : Fin n → ℝ, IsTCPWSolution A q ω₁ → IsTCPWSolution A q ω₂ → ω₁ = ω₂ := Iff.rfl

/-- `TCP(q, A)` has an `ω`-unique solution if and only if any two `x`-solutions `x₁, x₂` yield the
same slack vector `A.vecContract x₁ + q = A.vecContract x₂ + q`. -/
theorem hasWUniqueTCPSolution_iff_forall_isTCPSolution {m n : ℕ}
    {A : CubicTensor m n ℝ} {q : Fin n → ℝ} :
    HasWUniqueTCPSolution A q ↔
      ∀ x₁ x₂ : Fin n → ℝ, IsTCPSolution A q x₁ → IsTCPSolution A q x₂ →
        A.vecContract x₁ + q = A.vecContract x₂ + q := by
  constructor
  · intro hw x₁ x₂ hx₁ hx₂
    exact hw _ _ (isTCPWSolution_iff_exists_isTCPSolution.mpr ⟨x₁, hx₁, rfl⟩)
      (isTCPWSolution_iff_exists_isTCPSolution.mpr ⟨x₂, hx₂, rfl⟩)
  · intro h ω₁ ω₂ hω₁ hω₂
    obtain ⟨x₁, hx₁, rfl⟩ := isTCPWSolution_iff_exists_isTCPSolution.mp hω₁
    obtain ⟨x₂, hx₂, rfl⟩ := isTCPWSolution_iff_exists_isTCPSolution.mp hω₂
    exact h x₁ x₂ hx₁ hx₂

end TCPFormulations

end Complementarity

namespace CubicTensor

/-! ### Section 2: Structured tensor classes -/

section StructuredClasses

/-- A real cubic tensor `A` is **positive semidefinite** if `0 ≤ A.homogForm x` for all `x ≠ 0`. -/
def IsPosSemidef {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 ≤ A.homogForm x

theorem isPosSemidef_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsPosSemidef A ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 ≤ A.homogForm x := Iff.rfl

@[simp, grind =]
theorem isPosSemidef_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsPosSemidef A ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 ≤ A.homogForm x := Iff.rfl

/-- For `0 < m`, `A.IsPosSemidef` holds if and only if `0 ≤ A.homogForm x` for all `x`. -/
theorem isPosSemidef_iff_forall_homogForm_nonneg {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ) :
    IsPosSemidef A ↔ ∀ x : Fin n → ℝ, 0 ≤ A.homogForm x := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm A]
  · exact h x hx

/-- Every positive definite cubic tensor is positive semidefinite. -/
theorem IsPosDef.isPosSemidef {m n : ℕ} {A : CubicTensor m n ℝ} (hA : A.IsPosDef) :
    IsPosSemidef A := fun x hx ↦ (hA x hx).le

/-- A real cubic tensor `A` is **semi-positive** if every nonzero nonnegative vector `x` has a
coordinate `i` with `0 < x i` and `0 ≤ A.vecContract x i`. -/
def IsSemiPositive {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 ≤ A.vecContract x i

theorem isSemiPositive_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsSemiPositive A ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 ≤ A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isSemiPositive_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsSemiPositive A ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 ≤ A.vecContract x i :=
  Iff.rfl

/-- A real cubic tensor `A` is **strictly semi-positive** if every nonzero nonnegative vector `x`
has a coordinate `i` with `0 < x i` and `0 < A.vecContract x i`. -/
def IsStrictlySemiPositive {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 < A.vecContract x i

theorem isStrictlySemiPositive_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrictlySemiPositive A ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 < A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isStrictlySemiPositive_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrictlySemiPositive A ↔
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i : Fin n, 0 < x i ∧ 0 < A.vecContract x i :=
  Iff.rfl

/-- Every strictly semi-positive cubic tensor is semi-positive. -/
theorem IsStrictlySemiPositive.isSemiPositive {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsStrictlySemiPositive A) : IsSemiPositive A :=
  fun x hx hne ↦ let ⟨i, hxi, hci⟩ := hA x hx hne; ⟨i, hxi, hci.le⟩

/-- A real cubic tensor `A` is a **`P₀`-tensor** if every nonzero `x : Fin n → ℝ` admits a
coordinate `i` with `x i ≠ 0` and `0 ≤ x i * A.vecContract x i`. -/
def IsP0Tensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i

theorem isP0Tensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsP0Tensor A ↔ ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isP0Tensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsP0Tensor A ↔ ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i :=
  Iff.rfl

/-- Equivalent formulation of `CubicTensor.IsPTensor` explicitly recording `x i ≠ 0`. -/
theorem isPTensor_iff_exists_ne_zero {m n : ℕ} (A : CubicTensor m n ℝ) :
    A.IsPTensor ↔ ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 < x i * A.vecContract x i := by
  rw [isPTensor_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ let ⟨i, _, hi⟩ := h x hx; ⟨i, hi⟩⟩
  obtain ⟨i, hi⟩ := h x hx
  exact ⟨i, fun h0 ↦ by rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi, hi⟩

/-- Every P-tensor is a `P₀`-tensor. -/
theorem IsPTensor.isP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : A.IsPTensor) :
    IsP0Tensor A :=
  fun x hx ↦ let ⟨i, hxi, hi⟩ := (isPTensor_iff_exists_ne_zero A).mp hA x hx; ⟨i, hxi, hi.le⟩

/-- A real cubic tensor `A` is a **strong P-tensor** if for all distinct `x, y : Fin n → ℝ`,
there exists `i` with `0 < (x i - y i) * (A.vecContract x i - A.vecContract y i)`. -/
def IsStrongPTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, x ≠ y → ∃ i : Fin n, 0 < (x i - y i) * (A.vecContract x i - A.vecContract y i)

theorem isStrongPTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrongPTensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, 0 < (x i - y i) * (A.vecContract x i - A.vecContract y i) := Iff.rfl

@[simp, grind =]
theorem isStrongPTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrongPTensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, 0 < (x i - y i) * (A.vecContract x i - A.vecContract y i) := Iff.rfl

/-- Every strong P-tensor of order `m ≥ 2` is a P-tensor. -/
theorem IsStrongPTensor.isPTensor {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsStrongPTensor A) : A.IsPTensor := by
  intro x hx
  obtain ⟨i, hi⟩ := hA x 0 hx
  rw [Pi.zero_apply, sub_zero, vecContract_zero hm A, Pi.zero_apply, sub_zero] at hi
  exact ⟨i, hi⟩

/-- A real cubic tensor `A` is a **Q-tensor** if `TCP(q, A)` is solvable for all
`q : Fin n → ℝ`. -/
def IsQTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ q : Fin n → ℝ, Complementarity.IsTCPSolvable A q

theorem isQTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsQTensor A ↔ ∀ q : Fin n → ℝ, Complementarity.IsTCPSolvable A q := Iff.rfl

@[simp, grind =]
theorem isQTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsQTensor A ↔ ∀ q : Fin n → ℝ, Complementarity.IsTCPSolvable A q := Iff.rfl

/-- A real cubic tensor `A` is **column sufficient** if whenever `x i * A.vecContract x i ≤ 0` for
all `i`, we have `x i * A.vecContract x i = 0` for all `i`. -/
def IsColSufficient {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → ∀ i, x i * A.vecContract x i = 0

theorem isColSufficient_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsColSufficient A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → ∀ i, x i * A.vecContract x i = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isColSufficient_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsColSufficient A ↔
      ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i ≤ 0) → ∀ i, x i * A.vecContract x i = 0 :=
  Iff.rfl

/-- Every column sufficient tensor is a `P₀`-tensor. -/
theorem IsColSufficient.isP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsColSufficient A) :
    IsP0Tensor A := by
  intro x hx
  by_cases hall : ∀ i, x i * A.vecContract x i ≤ 0
  · have h0 : ∀ i, x i * A.vecContract x i = 0 := hA x hall
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hx (funext hnone)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, (h0 i).symm.le⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact ⟨i, fun h0 ↦ by rw [h0, zero_mul] at hi; exact lt_irrefl 0 hi, hi.le⟩

/-- The literal unrestricted strong-`P₀` condition (without requiring `x i ≠ y i`): for all
distinct `x, y : Fin n → ℝ`, some coordinate `i` satisfies
`0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i)`. -/
def IsUnrestrictedSP0Tensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, x ≠ y → ∃ i : Fin n, 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i)

theorem isUnrestrictedSP0Tensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsUnrestrictedSP0Tensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i) := Iff.rfl

@[simp, grind =]
theorem isUnrestrictedSP0Tensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsUnrestrictedSP0Tensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i) := Iff.rfl

/-- For `NeZero n`, `IsUnrestrictedSP0Tensor` is equivalent to nonnegativity of the unrestricted
coordinatewise maximum `Finset.univ.sup'`. -/
theorem isUnrestrictedSP0Tensor_iff_sup'_nonneg {m n : ℕ} [NeZero n] (A : CubicTensor m n ℝ) :
    IsUnrestrictedSP0Tensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (x i - y i) * (A.vecContract x i - A.vecContract y i)) := by
  simp only [isUnrestrictedSP0Tensor_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- A real cubic tensor `A` is a **strong `P₀`-tensor** (`SP₀`-tensor, Huang–Suo–Wang) if for all
distinct `x, y : Fin n → ℝ`, there exists `i` with `x i ≠ y i` and
`0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i)`. -/
def IsStrongP0Tensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, x ≠ y →
    ∃ i : Fin n, x i ≠ y i ∧ 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i)

theorem isStrongP0Tensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrongP0Tensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, x i ≠ y i ∧ 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i) :=
  Iff.rfl

@[simp, grind =]
theorem isStrongP0Tensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsStrongP0Tensor A ↔
      ∀ x y : Fin n → ℝ, x ≠ y →
        ∃ i : Fin n, x i ≠ y i ∧ 0 ≤ (x i - y i) * (A.vecContract x i - A.vecContract y i) :=
  Iff.rfl

/-- Every strong `P₀`-tensor satisfies `IsUnrestrictedSP0Tensor`. -/
theorem IsStrongP0Tensor.isUnrestrictedSP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsStrongP0Tensor A) : IsUnrestrictedSP0Tensor A :=
  fun x y hne ↦ let ⟨i, _, hi⟩ := hA x y hne; ⟨i, hi⟩

/-- Every strong `P₀`-tensor of order `m ≥ 2` is a `P₀`-tensor. -/
theorem IsStrongP0Tensor.isP0Tensor {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsStrongP0Tensor A) : IsP0Tensor A := by
  intro x hx
  obtain ⟨i, hxi, hi⟩ := hA x 0 hx
  simp only [Pi.zero_apply, sub_zero, vecContract_zero hm A] at hxi hi
  exact ⟨i, hxi, hi⟩

/-- Every strong P-tensor is a strong `P₀`-tensor. -/
theorem IsStrongPTensor.isStrongP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsStrongPTensor A) : IsStrongP0Tensor A := by
  intro x y hne
  obtain ⟨i, hi⟩ := hA x y hne
  refine ⟨i, fun h0 ↦ ?_, hi.le⟩
  rw [h0, sub_self, zero_mul] at hi
  exact lt_irrefl 0 hi

/-- A real cubic tensor `A` is a **weak P-tensor** if every nonzero `x : Fin n → ℝ` admits a
coordinate `i` with `x i ≠ 0` and `0 < x i ^ (m - 1) * A.vecContract x i`. -/
def IsWeakPTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 < x i ^ (m - 1) * A.vecContract x i

theorem isWeakPTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakPTensor A ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 < x i ^ (m - 1) * A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isWeakPTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakPTensor A ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 < x i ^ (m - 1) * A.vecContract x i :=
  Iff.rfl

/-- A real cubic tensor `A` is a **weak `P₀`-tensor** if every nonzero `x : Fin n → ℝ` admits a
coordinate `i` with `x i ≠ 0` and `0 ≤ x i ^ (m - 1) * A.vecContract x i`. -/
def IsWeakP0Tensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i ^ (m - 1) * A.vecContract x i

theorem isWeakP0Tensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakP0Tensor A ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i ^ (m - 1) * A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isWeakP0Tensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsWeakP0Tensor A ↔
      ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i ^ (m - 1) * A.vecContract x i :=
  Iff.rfl

/-- Every weak P-tensor is a weak `P₀`-tensor. -/
theorem IsWeakPTensor.isWeakP0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsWeakPTensor A) :
    IsWeakP0Tensor A :=
  fun x hx ↦ let ⟨i, hxi, hi⟩ := hA x hx; ⟨i, hxi, hi.le⟩

/-- A real cubic tensor `A` is an **`R₀`-tensor** if `0` is the only solution of `TCP(0, A)`. -/
def IsR0Tensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ∀ x : Fin n → ℝ, Complementarity.IsTCPSolution A 0 x → x = 0

theorem isR0Tensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsR0Tensor A ↔ ∀ x : Fin n → ℝ, Complementarity.IsTCPSolution A 0 x → x = 0 := Iff.rfl

@[simp, grind =]
theorem isR0Tensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsR0Tensor A ↔ ∀ x : Fin n → ℝ, Complementarity.IsTCPSolution A 0 x → x = 0 := Iff.rfl

/-- A real cubic tensor `A` is an **`R`-tensor** if `A.vecContract` is `(fun _ ↦ 1)`-regular in
the sense of Karamardian. -/
def IsRTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  Complementarity.IsDRegular A.vecContract (fun _ ↦ 1)

theorem isRTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsRTensor A ↔ Complementarity.IsDRegular A.vecContract (fun _ ↦ 1) := Iff.rfl

@[simp, grind =]
theorem isRTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsRTensor A ↔ Complementarity.IsDRegular A.vecContract (fun _ ↦ 1) := Iff.rfl

/-- A real cubic tensor `A` is an **`ER`-tensor** if there exist no `x ≥ 0`, `x ≠ 0`, and `t ≥ 0`
such that `A.vecContract x i + t * x i = 0` when `0 < x i` and `0 ≤ A.vecContract x i` when
`x i = 0`. -/
def IsERTensor {m n : ℕ} (A : CubicTensor m n ℝ) : Prop :=
  ¬ ∃ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
    (∀ i, 0 < x i → A.vecContract x i + t * x i = 0) ∧ ∀ i, x i = 0 → 0 ≤ A.vecContract x i

theorem isERTensor_def {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsERTensor A ↔
      ¬ ∃ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
        (∀ i, 0 < x i → A.vecContract x i + t * x i = 0) ∧ ∀ i, x i = 0 → 0 ≤ A.vecContract x i :=
  Iff.rfl

@[simp, grind =]
theorem isERTensor_iff {m n : ℕ} (A : CubicTensor m n ℝ) :
    IsERTensor A ↔
      ∀ (x : Fin n → ℝ) (t : ℝ), ¬ ((∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ 0 ≤ t ∧
        (∀ i, 0 < x i → A.vecContract x i + t * x i = 0) ∧
        ∀ i, x i = 0 → 0 ≤ A.vecContract x i) := by
  simp only [IsERTensor, not_exists]

/-- Every P-tensor is an R-tensor. -/
theorem IsPTensor.isRTensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : A.IsPTensor) :
    IsRTensor A := by
  rw [isRTensor_iff, Complementarity.isDRegular_iff]
  rintro x t ⟨hx, hne, ht, hpos, _⟩
  obtain ⟨i, hxi_ne, hxi_mul⟩ := (isPTensor_iff_exists_ne_zero A).mp hA x hne
  have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) hxi_ne.symm
  have hci_pos : 0 < A.vecContract x i := pos_of_mul_pos_right hxi_mul hxi_pos.le
  have heq := hpos i hxi_pos
  linarith

/-- Every R-tensor is an `R₀`-tensor. -/
theorem IsRTensor.isR0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsRTensor A) :
    IsR0Tensor A := by
  intro x hx
  by_contra hne
  rw [Complementarity.isTCPSolution_iff] at hx
  rw [isRTensor_iff, Complementarity.isDRegular_iff] at hA
  refine hA x 0 ⟨hx.1, hne, le_rfl, fun i hpos ↦ ?_, fun i _ ↦ ?_⟩
  · have hmul := hx.2.2 i
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hmul
    rw [zero_mul, add_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  · simpa using hx.2.1 i

/-- Every ER-tensor is an `R₀`-tensor. -/
theorem IsERTensor.isR0Tensor {m n : ℕ} {A : CubicTensor m n ℝ} (hA : IsERTensor A) :
    IsR0Tensor A := by
  intro x hx
  by_contra hne
  rw [Complementarity.isTCPSolution_iff] at hx
  rw [isERTensor_iff] at hA
  refine hA x 0 ⟨hx.1, hne, le_rfl, fun i hpos ↦ ?_, fun i _ ↦ ?_⟩
  · have hmul := hx.2.2 i
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hmul
    rw [zero_mul, add_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  · simpa using hx.2.1 i

end StructuredClasses

/-! ### Section 3: Section 2 characterizations and errata witnesses -/

section Section2Theorems

private lemma even_sub_two {m : ℕ} (hm : 2 ≤ m) (heven : Even m) : Even (m - 2) := by
  obtain ⟨k, rfl⟩ := heven; exact ⟨k - 1, by omega⟩

private lemma pow_sub_one_eq_mul_pow_sub_two {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    a ^ (m - 1) = a ^ (m - 2) * a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show k + 2 - 1 = (k + 2 - 2) + 1 by omega, pow_succ]

/-- For even order `m ≥ 2`, `P₀`-tensors and weak `P₀`-tensors coincide. -/
theorem isP0Tensor_iff_isWeakP0Tensor_of_even {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (A : CubicTensor m n ℝ) : IsP0Tensor A ↔ IsWeakP0Tensor A := by
  have he2 : Even (m - 2) := even_sub_two hm heven
  constructor
  · intro h x hx
    obtain ⟨i, hxi, hi⟩ := h x hx
    refine ⟨i, hxi, ?_⟩
    rw [pow_sub_one_eq_mul_pow_sub_two hm, mul_assoc]
    exact mul_nonneg (he2.pow_nonneg (x i)) hi
  · intro h x hx
    obtain ⟨i, hxi, hi⟩ := h x hx
    refine ⟨i, hxi, ?_⟩
    rw [pow_sub_one_eq_mul_pow_sub_two hm, mul_assoc] at hi
    obtain ⟨k, hk⟩ := he2
    have hpow_pos : 0 < x i ^ (m - 2) := by
      rw [hk, ← two_mul, pow_mul']
      exact (pow_pos (mul_self_pos.mpr hxi) k).trans_eq (by ring)
    exact nonneg_of_mul_nonneg_right hi hpow_pos

/-- For even order `m ≥ 2`, P-tensors and weak P-tensors coincide. -/
theorem isPTensor_iff_isWeakPTensor_of_even {m n : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (A : CubicTensor m n ℝ) : A.IsPTensor ↔ IsWeakPTensor A := by
  have he2 : Even (m - 2) := even_sub_two hm heven
  rw [isPTensor_iff_exists_ne_zero]
  constructor
  · intro h x hx
    obtain ⟨i, hxi, hi⟩ := h x hx
    refine ⟨i, hxi, ?_⟩
    rw [pow_sub_one_eq_mul_pow_sub_two hm, mul_assoc]
    obtain ⟨k, hk⟩ := he2
    have hpow_pos : 0 < x i ^ (m - 2) := by
      rw [hk, ← two_mul, pow_mul']
      exact (pow_pos (mul_self_pos.mpr hxi) k).trans_eq (by ring)
    exact mul_pos hpow_pos hi
  · intro h x hx
    obtain ⟨i, hxi, hi⟩ := h x hx
    refine ⟨i, hxi, ?_⟩
    rw [pow_sub_one_eq_mul_pow_sub_two hm, mul_assoc] at hi
    exact pos_of_mul_pos_right hi (he2.pow_nonneg (x i))

private lemma isPosHomogeneousOfDeg_shiftedMap_vecContract {m n : ℕ} (hm : 2 ≤ m)
    (A : CubicTensor m n ℝ) (q : Fin n → ℝ) :
    Complementarity.IsPosHomogeneousOfDeg
      (Complementarity.shiftedMap (fun z ↦ A.vecContract z + q)) ((m : ℝ) - 1) := by
  rw [Complementarity.isPosHomogeneousOfDeg_iff]
  intro t ht x _
  have hshift : ∀ z : Fin n → ℝ,
      Complementarity.shiftedMap (fun w ↦ A.vecContract w + q) z = A.vecContract z := fun z ↦ by
    rw [Complementarity.shiftedMap_def, vecContract_zero hm A, zero_add]
    ext i; simp
  rw [hshift (t • x), hshift x, vecContract_smul]
  have hexp : (t ^ (m - 1) : ℝ) = t ^ ((m : ℝ) - 1) := by
    rw [← Real.rpow_natCast t (m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hexp]

/-- For any P-tensor `A` of order `m ≥ 2` and any `q : Fin n → ℝ`, the solution set of
`TCP(q, A)` is nonempty and compact. -/
theorem IsPTensor.nonempty_and_isCompact_tcpSolutionSet {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : A.IsPTensor) (q : Fin n → ℝ) :
    (Complementarity.tcpSolutionSet A q).Nonempty ∧
      IsCompact (Complementarity.tcpSolutionSet A q) := by
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ A.vecContract z + q
  have hshift : Complementarity.shiftedMap f = A.vecContract := by
    ext z i; simp [f, Complementarity.shiftedMap_apply, vecContract_zero hm A]
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Complementarity.nonempty_and_isCompact_ncpSolutionSet_of_isDRegular
    ((continuous_vecContract A).add continuous_const).continuousOn (by linarith)
    (isPosHomogeneousOfDeg_shiftedMap_vecContract hm A q) (fun _ ↦ one_pos)
    (by rw [hshift]; exact IsPTensor.isRTensor hA)

/-- For any strong P-tensor `A` of order `m ≥ 2` and any `q : Fin n → ℝ`, `TCP(q, A)` has a
unique solution. -/
theorem IsStrongPTensor.existsUnique_isTCPSolution {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : IsStrongPTensor A) (q : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, Complementarity.IsTCPSolution A q x := by
  have hne : (Complementarity.ncpSolutionSet (fun z ↦ A.vecContract z + q)).Nonempty :=
    (IsPTensor.nonempty_and_isCompact_tcpSolutionSet hm (hA.isPTensor hm) q).1
  have hP : Complementarity.IsPMapOn (fun z ↦ A.vecContract z + q)
      (Complementarity.nonnegOrthant (Fin n)) := fun x _ y _ hne_xy ↦ by
    obtain ⟨i, hi⟩ := hA x y hne_xy
    exact ⟨i, by simpa [add_sub_add_right_eq_sub] using hi⟩
  exact hP.existsUnique_isNCPSolution_of_nonempty hne

private lemma isTCPSolution_zero_of_zero_tilt {m n : ℕ} {A : CubicTensor m n ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hpos : ∀ i, 0 < x i → A.vecContract x i = 0)
    (hzero : ∀ i, x i = 0 → 0 ≤ A.vecContract x i) :
    Complementarity.IsTCPSolution A 0 x := by
  rw [Complementarity.isTCPSolution_iff]
  refine ⟨hx, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases (hx i).eq_or_lt with h0 | hgt
    · simpa using hzero i h0.symm
    · simp only [Pi.add_apply, Pi.zero_apply, add_zero, hpos i hgt, le_refl]
  · rcases (hx i).eq_or_lt with h0 | hgt
    · simp [← h0]
    · simp only [Pi.add_apply, Pi.zero_apply, add_zero, hpos i hgt, mul_zero]

private lemma isRTensor_of_isP0Tensor_of_isR0Tensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hP0 : IsP0Tensor A) (hR0 : IsR0Tensor A) : IsRTensor A := by
  rw [isRTensor_iff, Complementarity.isDRegular_iff]
  rintro x t ⟨hx, hne, ht, hpos, hzero⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hne <| hR0 x <| isTCPSolution_zero_of_zero_tilt hx
      (fun i hgt ↦ by simpa using hpos i hgt) (fun i hi ↦ by simpa using hzero i hi)
  · obtain ⟨i, hxi_ne, hxi_mul⟩ := hP0 x hne
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) hxi_ne.symm
    have hci_nn : 0 ≤ A.vecContract x i := nonneg_of_mul_nonneg_right hxi_mul hxi_pos
    have heq := hpos i hxi_pos
    linarith

private lemma isERTensor_of_isP0Tensor_of_isR0Tensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hP0 : IsP0Tensor A) (hR0 : IsR0Tensor A) : IsERTensor A := by
  rw [isERTensor_iff]
  rintro x t ⟨hx, hne, ht, hpos, hzero⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hne <| hR0 x <| isTCPSolution_zero_of_zero_tilt hx
      (fun i hgt ↦ by simpa using hpos i hgt) hzero
  · obtain ⟨i, hxi_ne, hxi_mul⟩ := hP0 x hne
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i) hxi_ne.symm
    have hci_nn : 0 ≤ A.vecContract x i := nonneg_of_mul_nonneg_right hxi_mul hxi_pos
    have heq := hpos i hxi_pos
    have htx_pos : 0 < t * x i := mul_pos ht_pos hxi_pos
    linarith

private lemma isQTensor_of_isRTensor {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hR : IsRTensor A) : IsQTensor A := by
  intro q
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ A.vecContract z + q
  have hshift : Complementarity.shiftedMap f = A.vecContract := by
    ext z i; simp [f, Complementarity.shiftedMap_apply, vecContract_zero hm A]
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact Complementarity.nonempty_ncpSolutionSet_of_isDRegular
    ((continuous_vecContract A).add continuous_const).continuousOn (by linarith)
    (isPosHomogeneousOfDeg_shiftedMap_vecContract hm A q) (fun _ ↦ one_pos)
    (by rw [hshift]; exact hR)

private lemma isR0Tensor_of_isStrongP0Tensor_of_isQTensor {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsStrongP0Tensor A) (hQ : IsQTensor A) : IsR0Tensor A := by
  intro xStar hxStar
  by_contra hxne
  rw [Complementarity.isTCPSolution_iff] at hxStar
  let q : Fin n → ℝ := fun i ↦ if 0 < xStar i then -1 else 1
  obtain ⟨z, hz⟩ := hQ q
  rw [Complementarity.isTCPSolution_iff] at hz
  let g : Fin n → ℝ := fun j ↦ z j / (if 0 < xStar j then xStar j else 1)
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ by
    refine div_nonneg (hz.1 j) ?_; split_ifs with hpos; exacts [hpos.le, zero_le_one]
  let lam : ℝ := 1 + ∑ j : Fin n, g j
  have hlam_ge : 1 ≤ lam := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hg_nn j)
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge
  have hz_lt : ∀ i : Fin n, 0 < xStar i → z i < lam * xStar i := fun i hpos ↦ by
    have hgi : g i ≤ ∑ j : Fin n, g j :=
      Finset.single_le_sum (fun j _ ↦ hg_nn j) (Finset.mem_univ i)
    have hgi_eq : g i = z i / xStar i := by simp [g, hpos]
    rw [hgi_eq] at hgi
    have hmul : z i ≤ (∑ j : Fin n, g j) * xStar i := by
      have hm1 := mul_le_mul_of_nonneg_right hgi hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hm1
    have hlam_eq : lam * xStar i = xStar i + (∑ j : Fin n, g j) * xStar i := by
      dsimp [lam]; ring
    linarith
  have hzne : z ≠ lam • xStar := by
    have hex : ∃ i : Fin n, xStar i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hxne (funext hnone)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos₀ : 0 < xStar i₀ := lt_of_le_of_ne (hxStar.1 i₀) hi₀.symm
    intro heq
    have hc := congrFun heq i₀
    simp only [Pi.smul_apply, smul_eq_mul] at hc
    linarith [hz_lt i₀ hpos₀]
  obtain ⟨i, hne_i, hi⟩ := hA z (lam • xStar) hzne
  simp only [Pi.smul_apply, smul_eq_mul, vecContract_smul] at hne_i hi
  by_cases hpos_i : 0 < xStar i
  · have hdiff_neg : z i - lam * xStar i < 0 := sub_neg.mpr (hz_lt i hpos_i)
    have hcomp_x := hxStar.2.2 i
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hcomp_x
    have hAx_zero : A.vecContract xStar i = 0 := (mul_eq_zero.mp hcomp_x).resolve_left hpos_i.ne'
    have hfeas_z := hz.2.1 i
    simp only [Pi.add_apply, q, hpos_i, ↓reduceIte] at hfeas_z
    have hAz_pos : 0 < A.vecContract z i := by linarith
    have hprod_neg : (z i - lam * xStar i) *
        (A.vecContract z i - lam ^ (m - 1) * A.vecContract xStar i) < 0 := by
      rw [hAx_zero, mul_zero, sub_zero]
      exact mul_neg_of_neg_of_pos hdiff_neg hAz_pos
    exact hprod_neg.not_ge hi
  · have hx0 : xStar i = 0 := le_antisymm (not_lt.mp hpos_i) (hxStar.1 i)
    rw [hx0, mul_zero] at hne_i hi
    have hz_pos : 0 < z i := lt_of_le_of_ne (hz.1 i) hne_i.symm
    have hcomp_z := hz.2.2 i
    simp only [Pi.add_apply, q, hpos_i, ↓reduceIte] at hcomp_z
    have hAz_eq : A.vecContract z i = -1 := by
      have hzadd : A.vecContract z i + 1 = 0 := (mul_eq_zero.mp hcomp_z).resolve_left hz_pos.ne'
      linarith
    have hAx_nn : 0 ≤ A.vecContract xStar i := by simpa using hxStar.2.1 i
    have hdiff_Ax_neg : A.vecContract z i - lam ^ (m - 1) * A.vecContract xStar i < 0 := by
      rw [hAz_eq]; linarith [mul_nonneg (pow_nonneg hlam_pos.le (m - 1)) hAx_nn]
    have hprod_neg : (z i - 0) *
        (A.vecContract z i - lam ^ (m - 1) * A.vecContract xStar i) < 0 := by
      rw [sub_zero]; exact mul_neg_of_pos_of_neg hz_pos hdiff_Ax_neg
    exact hprod_neg.not_ge hi

/-- For any strong `P₀`-tensor `A` of order `m ≥ 2` (using the standard `x i ≠ y i` restriction),
the classes `IsR0Tensor`, `IsRTensor`, `IsERTensor`, and `IsQTensor` are equivalent. -/
theorem IsStrongP0Tensor.tfae_r0_r_er_q {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hA : IsStrongP0Tensor A) :
    [(IsR0Tensor A), IsRTensor A, IsERTensor A, IsQTensor A].TFAE := by
  have hP0 : IsP0Tensor A := hA.isP0Tensor hm
  tfae_have 1 → 2 := fun hR0 ↦ isRTensor_of_isP0Tensor_of_isR0Tensor hP0 hR0
  tfae_have 2 → 4 := fun hR ↦ isQTensor_of_isRTensor hm hR
  tfae_have 4 → 1 := fun hQ ↦ isR0Tensor_of_isStrongP0Tensor_of_isQTensor hA hQ
  tfae_have 1 → 3 := fun hR0 ↦ isERTensor_of_isP0Tensor_of_isR0Tensor hP0 hR0
  tfae_have 3 → 1 := fun hER ↦ hER.isR0Tensor
  tfae_finish

/-- Counterexample tensor `diagonal ![-1, 1]` of order `4` and dimension `2`, separating the
literal unrestricted strong-`P₀` condition from the standard `x i ≠ y i`-restricted class. -/
def sp0ErrataCounterexample : CubicTensor 4 2 ℝ :=
  CubicTensor.diagonal ![-1, 1]

theorem sp0ErrataCounterexample_def :
    sp0ErrataCounterexample = CubicTensor.diagonal ![-1, 1] := rfl

@[simp, grind =]
theorem sp0ErrataCounterexample_apply (idx : Fin 4 → Fin 2) :
    sp0ErrataCounterexample idx =
      if ∀ k : Fin 4, idx k = idx 0 then (![-1, 1] : Fin 2 → ℝ) (idx 0) else 0 := rfl

private lemma vecContract_sp0ErrataCounterexample (x : Fin 2 → ℝ) :
    sp0ErrataCounterexample.vecContract x = ![-x 0 ^ 3, x 1 ^ 3] := by
  ext i; rw [sp0ErrataCounterexample_def, vecContract_diagonal (by decide : 0 < 4)]
  fin_cases i <;> simp

/-- `CubicTensor.sp0ErrataCounterexample` is symmetric, satisfies `IsUnrestrictedSP0Tensor` and
`IsR0Tensor`, yet fails `IsRTensor`, `IsERTensor`, and `IsQTensor`. -/
theorem isUnrestrictedSP0_isR0_not_isQ_sp0ErrataCounterexample :
    sp0ErrataCounterexample.IsSymmetric ∧
      IsUnrestrictedSP0Tensor sp0ErrataCounterexample ∧
      IsR0Tensor sp0ErrataCounterexample ∧
      ¬ IsRTensor sp0ErrataCounterexample ∧
      ¬ IsERTensor sp0ErrataCounterexample ∧
      ¬ IsQTensor sp0ErrataCounterexample := by
  refine ⟨(isDiagonal_diagonal _).isSymmetric, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y _
    refine ⟨1, ?_⟩
    rw [vecContract_sp0ErrataCounterexample x, vecContract_sp0ErrataCounterexample y]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfactor : (x 1 - y 1) * (x 1 ^ 3 - y 1 ^ 3) =
        (x 1 - y 1) ^ 2 * ((x 1 + y 1 / 2) ^ 2 + 3 / 4 * y 1 ^ 2) := by ring
    rw [hfactor]; positivity
  · intro x hx
    rw [Complementarity.isTCPSolution_iff, vecContract_sp0ErrataCounterexample x] at hx
    have hx0_nn := hx.1 0; have hAx0_nn := hx.2.1 0; have hx1_comp := hx.2.2 1
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hAx0_nn hx1_comp
    have hx0 : x 0 = 0 :=
      (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (le_antisymm (by linarith) (pow_nonneg hx0_nn 3))
    have hx1 : x 1 = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (by linarith)
    ext i; fin_cases i <;> assumption
  · rw [isRTensor_iff, Complementarity.isDRegular_iff, not_forall]
    refine ⟨![1, 0], ?_⟩; rw [not_forall]
    refine ⟨1, not_not.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun h0 ↦ by have := congrFun h0 0; norm_num at this, zero_le_one,
      fun i hi ↦ by rw [vecContract_sp0ErrataCounterexample]; fin_cases i <;> simp_all,
      fun i hi ↦ by rw [vecContract_sp0ErrataCounterexample]; fin_cases i <;> simp_all⟩⟩
  · rw [isERTensor_iff, not_forall]
    refine ⟨![1, 0], ?_⟩; rw [not_forall]
    refine ⟨1, not_not.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      fun h0 ↦ by have := congrFun h0 0; norm_num at this, zero_le_one,
      fun i hi ↦ by rw [vecContract_sp0ErrataCounterexample]; fin_cases i <;> simp_all,
      fun i hi ↦ by rw [vecContract_sp0ErrataCounterexample]; fin_cases i <;> simp_all⟩⟩
  · intro hQ
    obtain ⟨x, hx⟩ := hQ ![-1, 0]
    rw [Complementarity.isTCPSolution_iff, vecContract_sp0ErrataCounterexample x] at hx
    have hx0_nn := hx.1 0; have hAx0_nn := hx.2.1 0
    simp only [Pi.add_apply, Matrix.cons_val_zero] at hAx0_nn
    linarith [pow_nonneg hx0_nn 3]

/-- `CubicTensor.sp0ErrataCounterexample` is not a strong `P₀`-tensor (`IsStrongP0Tensor`). -/
theorem not_isStrongP0Tensor_sp0ErrataCounterexample :
    ¬ IsStrongP0Tensor sp0ErrataCounterexample := by
  intro hSP0
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![0, 0] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  obtain ⟨i, hxi, hi⟩ := hSP0 ![1, 0] ![0, 0] hne
  rw [vecContract_sp0ErrataCounterexample, vecContract_sp0ErrataCounterexample] at hi
  fin_cases i
  · norm_num at hi
  · simp at hxi

/-- For any column sufficient tensor `A` and strictly positive vector `q` (`∀ i, 0 < q i`), every
solution `x` of `TCP(q, A)` equals `0`. -/
theorem IsColSufficient.eq_zero_of_isTCPSolution_of_pos {m n : ℕ} {A : CubicTensor m n ℝ}
    (hA : IsColSufficient A) {q x : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    (hx : Complementarity.IsTCPSolution A q x) : x = 0 := by
  rw [Complementarity.isTCPSolution_iff] at hx
  obtain ⟨hx_nn, _, hcomp⟩ := hx
  have hle : ∀ i, x i * A.vecContract x i ≤ 0 := fun i ↦ by
    have hi := hcomp i
    simp only [Pi.add_apply] at hi
    linarith [mul_add (x i) (A.vecContract x i) (q i), mul_nonneg (hx_nn i) (hq i).le]
  have h0 : ∀ i, x i * A.vecContract x i = 0 := hA x hle
  ext i
  have hi := hcomp i
  simp only [Pi.add_apply] at hi
  have hxq0 : x i * q i = 0 := by linarith [mul_add (x i) (A.vecContract x i) (q i), h0 i]
  exact (mul_eq_zero.mp hxq0).resolve_right (hq i).ne'

/-- For any column sufficient tensor `A` of order `m ≥ 2` and strictly positive vector `q`
(`∀ i, 0 < q i`), `0` is the unique solution of `TCP(q, A)`. -/
theorem IsColSufficient.existsUnique_isTCPSolution_of_pos {m n : ℕ} (hm : 2 ≤ m)
    {A : CubicTensor m n ℝ} (hA : IsColSufficient A) {q : Fin n → ℝ} (hq : ∀ i, 0 < q i) :
    ∃! x : Fin n → ℝ, Complementarity.IsTCPSolution A q x := by
  refine ⟨0, ?_, fun x hx ↦ hA.eq_zero_of_isTCPSolution_of_pos hq hx⟩
  change Complementarity.IsTCPSolution A q 0
  rw [Complementarity.isTCPSolution_iff, vecContract_zero hm A]
  exact ⟨fun _ ↦ le_rfl, fun i ↦ by simpa using (hq i).le, fun _ ↦ by simp⟩

/-- Order-`4`, dimension-`2` tensor `a_{0001} = -2`, `a_{1000} = a_{1111} = 1` (and `0` elsewhere),
which is column sufficient yet admits nonzero solutions to `TCP(0, A)` with distinct slack
vectors. -/
def colSufficientNonAdequateTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx = ![0, 0, 0, 1] then -2
    else if idx = ![1, 0, 0, 0] ∨ idx = ![1, 1, 1, 1] then 1
    else 0

theorem colSufficientNonAdequateTensor_def :
    colSufficientNonAdequateTensor = fun idx ↦
      if idx = ![0, 0, 0, 1] then -2
      else if idx = ![1, 0, 0, 0] ∨ idx = ![1, 1, 1, 1] then 1
      else 0 := rfl

@[simp, grind =]
theorem colSufficientNonAdequateTensor_apply (idx : Fin 4 → Fin 2) :
    colSufficientNonAdequateTensor idx =
      if idx = ![0, 0, 0, 1] then -2
      else if idx = ![1, 0, 0, 0] ∨ idx = ![1, 1, 1, 1] then 1
      else 0 := rfl

private lemma vecContract_colSufficientNonAdequateTensor (x : Fin 2 → ℝ) :
    colSufficientNonAdequateTensor.vecContract x = ![-2 * x 0 ^ 2 * x 1, x 0 ^ 3 + x 1 ^ 3] := by
  have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  ext i
  rw [vecContract_apply_of_pos (by decide : 0 < 4)]
  fin_cases i
  · rw [Finset.sum_eq_single ![0, 0, 0, 1]]
    · simp [colSufficientNonAdequateTensor_apply, herase, Finset.prod_insert, pow_two]; ring
    · intro idx _ hne
      by_cases h0 : idx 0 = 0
      · have hne1 : idx ≠ ![1, 0, 0, 0] := fun h ↦ by have := congrFun h 0; simp [h0] at this
        have hne2 : idx ≠ ![1, 1, 1, 1] := fun h ↦ by have := congrFun h 0; simp [h0] at this
        simp [colSufficientNonAdequateTensor_apply, hne, hne1, hne2]
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add ![1, 0, 0, 0] ![1, 1, 1, 1]]
    · simp [colSufficientNonAdequateTensor_apply, herase, Finset.prod_insert]; ring
    · intro h; have := congrFun h 1; simp at this
    · rintro idx _ ⟨hne1, hne2⟩
      by_cases h0 : idx 0 = 1
      · have hne0 : idx ≠ ![0, 0, 0, 1] := fun h ↦ by have := congrFun h 0; simp [h0] at this
        simp [colSufficientNonAdequateTensor_apply, hne0, hne1, hne2]
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `CubicTensor.colSufficientNonAdequateTensor` is column sufficient, yet `TCP(0, A)` admits
both `0` and `![1, 0]` as solutions with distinct slack vectors. -/
theorem isColSufficient_and_nonUnique_nonneg_colSufficientNonAdequateTensor :
    IsColSufficient colSufficientNonAdequateTensor ∧
      Complementarity.IsTCPSolution colSufficientNonAdequateTensor 0 0 ∧
      Complementarity.IsTCPSolution colSufficientNonAdequateTensor 0 ![1, 0] ∧
      (![1, 0] : Fin 2 → ℝ) ≠ 0 ∧
      colSufficientNonAdequateTensor.vecContract ![1, 0] ≠
        colSufficientNonAdequateTensor.vecContract 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    have h0 := hx 0; have h1 := hx 1
    rw [vecContract_colSufficientNonAdequateTensor] at h0 h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hprod_nn : 0 ≤ x 0 ^ 3 * x 1 := by linarith
    have hx1_pow4 : x 1 ^ 4 ≤ 0 := by linarith
    have hx1_zero : x 1 = 0 :=
      (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (le_antisymm hx1_pow4 (by positivity))
    fin_cases i <;> simp [hx1_zero]
  · rw [Complementarity.isTCPSolution_iff, vecContract_colSufficientNonAdequateTensor]
    exact ⟨fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [Complementarity.isTCPSolution_iff, vecContract_colSufficientNonAdequateTensor]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩
  · intro h; have := congrFun h 0; norm_num at this
  · rw [vecContract_colSufficientNonAdequateTensor, vecContract_colSufficientNonAdequateTensor]
    intro h; have := congrFun h 1; norm_num at this

end Section2Theorems

end CubicTensor

end arxiv_2203_08582

end Papers
