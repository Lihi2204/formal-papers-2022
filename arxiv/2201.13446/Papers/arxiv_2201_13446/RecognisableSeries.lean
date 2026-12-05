module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Daniel Krenn, Gabriel F.
   Lipnik, "A Note on the Relation between Recognisable Series and Regular Sequences, and their
   Minimal Linear Representations", arXiv:2201.13446, https://arxiv.org/abs/2201.13446, DOI:
   https://doi.org/10.1016/j.jsc.2023.102295. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.WordSeries.Basic

import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recognisable Series and Minimal Linear Representations

This module formalizes word matrix products, linear representations of formal series on words,
recognisable series, minimal linear representations, the subspace-span characterization of
minimality (Berstel–Reutenauer), right-eigenvector characterization of right-invariant letters,
compatibility with regular sequences, and explicit minimal versus non-minimal representations over
$\mathbb{C}$ from Clemens Heuberger, Daniel Krenn, and Gabriel F. Lipnik, *A Note on the Relation
between Recognisable Series and Regular Sequences, and their Minimal Linear Representations*
(`arXiv:2201.13446v5`, `minimization-notes.tex` / `minimization-notes-content.tex`, Section 1.2
Definition 1.1 and Section 2).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_13446.wordMatrix`: ordered matrix product $M(b) = \prod_{j=0}^{\ell} M(a_j)$
  of a letter-indexed matrix family along a word `b : List α`, together with
  `Papers.arxiv_2201_13446.wordMatrix_eq_freeMonoid_lift`.
* `Papers.arxiv_2201_13446.LinearRepresentation`: finite-dimensional linear representation
  `(u, M, w)` of dimension `D` over a scalar type `R`, with evaluation
  `LinearRepresentation.eval` and zero representation `LinearRepresentation.zero`.
* `Papers.arxiv_2201_13446.LinearRepresentation.IsSeriesRep`,
  `Papers.arxiv_2201_13446.IsRecognisableSeries`, `Papers.arxiv_2201_13446.toWordSeries`, and
  `Papers.arxiv_2201_13446.LinearRepresentation.IsMinimalSeriesRep`: linear representations of word
  series, recognisable series, coefficient bridge to `TauCeti.WordSeries`, and dimension-minimal
  representations (`Papers.arxiv_2201_13446.exists_isMinimalSeriesRep_of_isRecognisableSeries`).
* `Papers.arxiv_2201_13446.LinearRepresentation.rowSpan`,
  `Papers.arxiv_2201_13446.LinearRepresentation.colSpan`,
  `Papers.arxiv_2201_13446.rowSpan_eq_top_of_isMinimalSeriesRep`,
  `Papers.arxiv_2201_13446.span_row_vecMul_wordMatrix_eq_top`,
  `Papers.arxiv_2201_13446.colSpan_eq_top_of_isMinimalSeriesRep`, and
  `Papers.arxiv_2201_13446.isMinimalSeriesRep_iff_rowSpan_eq_top_and_colSpan_eq_top`: reachable row
  and column subspaces and the Berstel–Reutenauer characterization of minimal linear
  representations over a field.
* `Papers.arxiv_2201_13446.LinearRepresentation.IsSeriesRep.apply_append_singleton_of_mulVec_eq`,
  `Papers.arxiv_2201_13446.mulVec_col_eq_of_isMinimalSeriesRep`, and
  `Papers.arxiv_2201_13446.forall_apply_append_singleton_eq_iff_mulVec_col_eq`: right-invariance
  $x(bz) = x(b)$ versus the right-eigenvector equation $M(z) w = w$.
* `Papers.arxiv_2201_13446.IsCompatibleSeries` and
  `Papers.arxiv_2201_13446.isCompatibleSeries_iff_mulVec_zero_col`: series over `Fin q` invariant
  under appending the digit `0` and their minimal-representation eigenvector criterion
  $M(0) w = w$.
* `Papers.arxiv_2201_13446.constOneSeries`, `Papers.arxiv_2201_13446.constOneMinRep`, and
  `Papers.arxiv_2201_13446.constOneNonMinRep`: the constant-one binary series over $\mathbb{C}$,
  its $1$-dimensional minimal linear representation satisfying $M(0) w = w$, and a $2$-dimensional
  non-minimal linear representation for which $M'(0) w' \neq w'$.

## Source correspondence

* `minimization-notes-content.tex` (`arXiv:2201.13446v5`), Section 1.2, Definition 1.1
  (`\label{definition-recognisable-series}`, Eq. `\eqref{eq:morphism-extension}`):
  `Papers.arxiv_2201_13446.wordMatrix`, `Papers.arxiv_2201_13446.wordMatrix_nil`,
  `Papers.arxiv_2201_13446.wordMatrix_cons`, `Papers.arxiv_2201_13446.wordMatrix_append`,
  `Papers.arxiv_2201_13446.LinearRepresentation`,
  `Papers.arxiv_2201_13446.LinearRepresentation.eval`,
  `Papers.arxiv_2201_13446.LinearRepresentation.eval_of_dim_eq_zero`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsSeriesRep`,
  `Papers.arxiv_2201_13446.IsRecognisableSeries`.
* `minimization-notes-content.tex`, Section 2, Definition 2.1:
  `Papers.arxiv_2201_13446.LinearRepresentation.IsMinimalSeriesRep`.
* `minimization-notes-content.tex`, Section 2, Lemma 2.2
  (`\label{lemma:necessary-condition-minimality}`) and dual column-span remark:
  `Papers.arxiv_2201_13446.rowSpan_eq_top_of_isMinimalSeriesRep`,
  `Papers.arxiv_2201_13446.span_row_vecMul_wordMatrix_eq_top`,
  `Papers.arxiv_2201_13446.colSpan_eq_top_of_isMinimalSeriesRep`,
  `Papers.arxiv_2201_13446.isMinimalSeriesRep_iff_rowSpan_eq_top_and_colSpan_eq_top`.
* `minimization-notes-content.tex`, Section 2, Proposition 2.3
  (`\label{proposition:eigenvector}`) and preceding converse remark:
  `Papers.arxiv_2201_13446.LinearRepresentation.IsSeriesRep.apply_append_singleton_of_mulVec_eq`,
  `Papers.arxiv_2201_13446.mulVec_col_eq_of_isMinimalSeriesRep`,
  `Papers.arxiv_2201_13446.forall_apply_append_singleton_eq_iff_mulVec_col_eq`.
* `minimization-notes-content.tex`, Section 2, Definition 2.4 and Remark 2.5
  (`\label{remark:eigenvector}`):
  `Papers.arxiv_2201_13446.IsCompatibleSeries`,
  `Papers.arxiv_2201_13446.isCompatibleSeries_iff_mulVec_zero_col`.
* `minimization-notes-content.tex`, Section 2, Example 2.6:
  `Papers.arxiv_2201_13446.constOneSeries`,
  `Papers.arxiv_2201_13446.isCompatibleSeries_constOneSeries`,
  `Papers.arxiv_2201_13446.constOneMinRep`,
  `Papers.arxiv_2201_13446.isMinimalSeriesRep_constOneMinRep`,
  `Papers.arxiv_2201_13446.constOneMinRep_mulVec_zero`,
  `Papers.arxiv_2201_13446.constOneNonMinRep`,
  `Papers.arxiv_2201_13446.wordMatrix_constOneNonMinRep`,
  `Papers.arxiv_2201_13446.isSeriesRep_constOneNonMinRep`,
  `Papers.arxiv_2201_13446.constOneNonMinRep_mulVec_zero_ne`,
  `Papers.arxiv_2201_13446.not_isMinimalSeriesRep_constOneNonMinRep`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_13446

/-! ### Word matrix products -/

section WordMatrix

variable {α R : Type*} [Semiring R] {D : ℕ}

/-- Ordered product $M(a_0) \cdots M(a_\ell)$ of the letter matrices associated with a word
`b = [a₀, ..., aℓ]`, defaulting to the identity matrix on the empty word. -/
def wordMatrix (M : α → Matrix (Fin D) (Fin D) R) (b : List α) : Matrix (Fin D) (Fin D) R :=
  (b.map M).prod

/-- Definitional unfolding of `wordMatrix` as the list product `(b.map M).prod`. -/
theorem wordMatrix_def (M : α → Matrix (Fin D) (Fin D) R) (b : List α) :
    wordMatrix M b = (b.map M).prod :=
  rfl

@[simp, grind =]
theorem wordMatrix_nil (M : α → Matrix (Fin D) (Fin D) R) :
    wordMatrix M [] = 1 :=
  rfl

@[simp high, grind =]
theorem wordMatrix_singleton (M : α → Matrix (Fin D) (Fin D) R) (a : α) :
    wordMatrix M [a] = M a :=
  mul_one (M a)

@[simp, grind =]
theorem wordMatrix_cons (M : α → Matrix (Fin D) (Fin D) R) (a : α) (b : List α) :
    wordMatrix M (a :: b) = M a * wordMatrix M b :=
  rfl

@[simp, grind =]
theorem wordMatrix_append (M : α → Matrix (Fin D) (Fin D) R) (b₁ b₂ : List α) :
    wordMatrix M (b₁ ++ b₂) = wordMatrix M b₁ * wordMatrix M b₂ := by
  simp only [wordMatrix_def, List.map_append, List.prod_append]

@[simp, grind =]
theorem wordMatrix_replicate (M : α → Matrix (Fin D) (Fin D) R) (n : ℕ) (a : α) :
    wordMatrix M (List.replicate n a) = M a ^ n := by
  simp only [wordMatrix_def, List.map_replicate, List.prod_replicate]

/-- `wordMatrix M b` agrees with the canonical monoid homomorphism `FreeMonoid.lift M` evaluated on
`FreeMonoid.ofList b`. -/
theorem wordMatrix_eq_freeMonoid_lift (M : α → Matrix (Fin D) (Fin D) R) (b : List α) :
    wordMatrix M b = FreeMonoid.lift M (FreeMonoid.ofList b) :=
  (FreeMonoid.lift_ofList M b).symm

end WordMatrix

/-! ### Linear representations and recognisable series -/

/-- A finite-dimensional linear representation `(u, M, w)` over alphabet `α` and scalar type `R`,
consisting of a dimension `dim`, a left row vector `row`, a letter-indexed family `matrix` of
`dim × dim` matrices, and a right column vector `col`. -/
structure LinearRepresentation (α R : Type*) where
  /-- Dimension `D` of the state space `Fin dim → R`. -/
  dim : ℕ
  /-- Left row vector $u \in R^{1 \times D}$. -/
  row : Fin dim → R
  /-- Letter-indexed family $M = (M(a))_{a \in \alpha}$ of $D \times D$ matrices over `R`. -/
  matrix : α → Matrix (Fin dim) (Fin dim) R
  /-- Right column vector $w \in R^{D \times 1}$. -/
  col : Fin dim → R

namespace LinearRepresentation

/-- The unique $0$-dimensional linear representation over alphabet `α` and scalar type `R`. -/
def zero (α R : Type*) : LinearRepresentation α R where
  dim := 0
  row := Fin.elim0
  matrix := fun _ ↦ Matrix.of Fin.elim0
  col := Fin.elim0

@[simp, grind =]
theorem zero_dim (α R : Type*) : (zero α R).dim = 0 :=
  rfl

section Semiring

variable {α R : Type*} [Semiring R]

/-- Evaluation $u M(b) w$ of a linear representation `L = (u, M, w)` on a word `b : List α`. -/
def eval (L : LinearRepresentation α R) (b : List α) : R :=
  (L.row ᵥ* wordMatrix L.matrix b) ⬝ᵥ L.col

/-- Definitional unfolding of `LinearRepresentation.eval`. -/
theorem eval_def (L : LinearRepresentation α R) (b : List α) :
    L.eval b = (L.row ᵥ* wordMatrix L.matrix b) ⬝ᵥ L.col :=
  rfl

/-- Associativity identity rewriting `(u ᵥ* M(b)) ⬝ᵥ w` as `u ⬝ᵥ (M(b) *ᵥ w)`. -/
theorem eval_eq_dotProduct_mulVec (L : LinearRepresentation α R) (b : List α) :
    L.eval b = L.row ⬝ᵥ (wordMatrix L.matrix b *ᵥ L.col) := by
  rw [eval_def, ← Matrix.dotProduct_mulVec]

@[simp, grind =]
theorem eval_nil (L : LinearRepresentation α R) :
    L.eval [] = L.row ⬝ᵥ L.col := by
  rw [eval_def, wordMatrix_nil, Matrix.vecMul_one]

/-- In dimension `0`, the bilinear product `u M(b) w` is an empty sum and therefore equals `0`. -/
theorem eval_of_dim_eq_zero {L : LinearRepresentation α R} (hD : L.dim = 0) (b : List α) :
    L.eval b = 0 := by
  rw [eval_def, dotProduct]
  exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (hD ▸ i.2)).elim

@[simp, grind =]
theorem zero_eval (b : List α) : (zero α R).eval b = 0 :=
  eval_of_dim_eq_zero rfl b

/-- `L.IsSeriesRep x` states that `L = (u, M, w)` is a linear representation of the word series
`x : List α → R`, i.e., `x b = u M(b) w` for every word `b : List α`. -/
def IsSeriesRep (L : LinearRepresentation α R) (x : List α → R) : Prop :=
  ∀ b : List α, x b = L.eval b

/-- Definitional unfolding of `LinearRepresentation.IsSeriesRep`. -/
theorem isSeriesRep_def (L : LinearRepresentation α R) (x : List α → R) :
    L.IsSeriesRep x = ∀ b : List α, x b = L.eval b :=
  rfl

@[simp, grind =]
theorem isSeriesRep_iff (L : LinearRepresentation α R) (x : List α → R) :
    L.IsSeriesRep x ↔ ∀ b : List α, x b = L.eval b :=
  Iff.rfl

/-- If a letter `z` fixes the right vector `L.col` of a linear representation `L` of `x`, then
appending `z` to any word preserves the value of `x`. -/
theorem IsSeriesRep.apply_append_singleton_of_mulVec_eq {x : List α → R}
    {L : LinearRepresentation α R} (hL : L.IsSeriesRep x) {z : α}
    (hz : L.matrix z *ᵥ L.col = L.col) (b : List α) :
    x (b ++ [z]) = x b := by
  rw [hL (b ++ [z]), hL b, eval_def, eval_def, wordMatrix_append, wordMatrix_singleton,
    ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, hz]

end Semiring

end LinearRepresentation

section Recognisable

variable {α R : Type*}

/-- View a function on `List α` as a formal noncommutative word series in `TauCeti.WordSeries α R`
via `FreeMonoid.toList`. -/
def toWordSeries (x : List α → R) : TauCeti.WordSeries α R :=
  TauCeti.WordSeries.mk fun w ↦ x w.toList

/-- Definitional unfolding of `toWordSeries`. -/
theorem toWordSeries_def (x : List α → R) :
    toWordSeries x = TauCeti.WordSeries.mk fun w ↦ x w.toList :=
  rfl

@[simp, grind =]
theorem coeff_toWordSeries (x : List α → R) (w : FreeMonoid α) :
    TauCeti.WordSeries.coeff w (toWordSeries x) = x w.toList :=
  TauCeti.WordSeries.coeff_mk (fun v ↦ x v.toList) w

variable [Semiring R]

/-- A word series `x : List α → R` is a *recognisable series* if it admits a finite-dimensional
linear representation. -/
def IsRecognisableSeries (x : List α → R) : Prop :=
  ∃ L : LinearRepresentation α R, L.IsSeriesRep x

/-- Definitional unfolding of `IsRecognisableSeries`. -/
theorem isRecognisableSeries_def (x : List α → R) :
    IsRecognisableSeries x = ∃ L : LinearRepresentation α R, L.IsSeriesRep x :=
  rfl

/-- Characterization of `IsRecognisableSeries` by existence of a linear representation. -/
theorem isRecognisableSeries_iff (x : List α → R) :
    IsRecognisableSeries x ↔ ∃ L : LinearRepresentation α R, L.IsSeriesRep x :=
  Iff.rfl

/-- The identically zero word series is recognisable, represented in dimension `0`. -/
theorem isRecognisableSeries_zero : IsRecognisableSeries (0 : List α → R) :=
  ⟨LinearRepresentation.zero α R, fun b ↦ (LinearRepresentation.zero_eval b).symm⟩

namespace LinearRepresentation

/-- A linear representation `L` of `x` is *minimal* (or *reduced*) if `L` represents `x` and has
minimal dimension among all linear representations of `x`. -/
def IsMinimalSeriesRep (L : LinearRepresentation α R) (x : List α → R) : Prop :=
  L.IsSeriesRep x ∧ ∀ L' : LinearRepresentation α R, L'.IsSeriesRep x → L.dim ≤ L'.dim

/-- Definitional unfolding of `LinearRepresentation.IsMinimalSeriesRep`. -/
theorem isMinimalSeriesRep_def (L : LinearRepresentation α R) (x : List α → R) :
    L.IsMinimalSeriesRep x =
      (L.IsSeriesRep x ∧ ∀ L' : LinearRepresentation α R, L'.IsSeriesRep x → L.dim ≤ L'.dim) :=
  rfl

/-- Conjunction characterization of `LinearRepresentation.IsMinimalSeriesRep`. -/
theorem isMinimalSeriesRep_iff (L : LinearRepresentation α R) (x : List α → R) :
    L.IsMinimalSeriesRep x ↔
      L.IsSeriesRep x ∧ ∀ L' : LinearRepresentation α R, L'.IsSeriesRep x → L.dim ≤ L'.dim :=
  Iff.rfl

/-- Every minimal linear representation of `x` is a linear representation of `x`. -/
theorem IsMinimalSeriesRep.isSeriesRep {L : LinearRepresentation α R} {x : List α → R}
    (hL : L.IsMinimalSeriesRep x) : L.IsSeriesRep x :=
  hL.1

/-- The dimension of a minimal linear representation of `x` bounds from below the dimension of any
linear representation of `x`. -/
theorem IsMinimalSeriesRep.dim_le {L : LinearRepresentation α R} {x : List α → R}
    (hL : L.IsMinimalSeriesRep x) (L' : LinearRepresentation α R) (hL' : L'.IsSeriesRep x) :
    L.dim ≤ L'.dim :=
  hL.2 L' hL'

/-- Any series admitting a minimal linear representation is recognisable. -/
theorem IsMinimalSeriesRep.isRecognisableSeries {L : LinearRepresentation α R} {x : List α → R}
    (hL : L.IsMinimalSeriesRep x) : IsRecognisableSeries x :=
  ⟨L, hL.isSeriesRep⟩

/-- Any two minimal linear representations of the same word series have equal dimension. -/
theorem IsMinimalSeriesRep.dim_eq_of_isMinimalSeriesRep {x : List α → R}
    {L L' : LinearRepresentation α R} (hL : L.IsMinimalSeriesRep x)
    (hL' : L'.IsMinimalSeriesRep x) :
    L.dim = L'.dim :=
  Nat.le_antisymm (hL.dim_le L' hL'.isSeriesRep) (hL'.dim_le L hL.isSeriesRep)

end LinearRepresentation

export LinearRepresentation
  (isSeriesRep_def isSeriesRep_iff isMinimalSeriesRep_def isMinimalSeriesRep_iff IsMinimalSeriesRep)

/-- The $0$-dimensional representation `LinearRepresentation.zero α R` is a minimal linear
representation of the zero word series. -/
theorem isMinimalSeriesRep_zero :
    (LinearRepresentation.zero α R).IsMinimalSeriesRep (0 : List α → R) :=
  ⟨fun b ↦ (LinearRepresentation.zero_eval b).symm, fun _ _ ↦ Nat.zero_le _⟩

/-- Every recognisable word series admits a minimal linear representation. -/
theorem exists_isMinimalSeriesRep_of_isRecognisableSeries {x : List α → R}
    (hx : IsRecognisableSeries x) :
    ∃ L : LinearRepresentation α R, L.IsMinimalSeriesRep x := by
  classical
  have hex : ∃ D : ℕ, ∃ L : LinearRepresentation α R, L.dim = D ∧ L.IsSeriesRep x :=
    let ⟨L₀, hL₀⟩ := hx
    ⟨L₀.dim, L₀, rfl, hL₀⟩
  obtain ⟨L, hdim, hrep⟩ := Nat.find_spec hex
  exact ⟨L, hrep, fun L' hL' ↦ hdim ▸ Nat.find_min' hex ⟨L', rfl, hL'⟩⟩

end Recognisable

/-! ### Reachable subspaces and the Berstel–Reutenauer minimality theorem -/

namespace LinearRepresentation

section Span

variable {α K : Type*} [Semiring K]

/-- Submodule of `Fin L.dim → K` spanned by all reachable left row vectors `u ᵥ* M(b)` as `b`
ranges over `List α`. -/
def rowSpan (L : LinearRepresentation α K) : Submodule K (Fin L.dim → K) :=
  Submodule.span K (Set.range fun b : List α ↦ L.row ᵥ* wordMatrix L.matrix b)

/-- Definitional unfolding of `LinearRepresentation.rowSpan`. -/
theorem rowSpan_def (L : LinearRepresentation α K) :
    L.rowSpan = Submodule.span K (Set.range fun b : List α ↦ L.row ᵥ* wordMatrix L.matrix b) :=
  rfl

/-- Submodule of `Fin L.dim → K` spanned by all reachable right column vectors `M(b) *ᵥ w` as `b`
ranges over `List α`. -/
def colSpan (L : LinearRepresentation α K) : Submodule K (Fin L.dim → K) :=
  Submodule.span K (Set.range fun b : List α ↦ wordMatrix L.matrix b *ᵥ L.col)

/-- Definitional unfolding of `LinearRepresentation.colSpan`. -/
theorem colSpan_def (L : LinearRepresentation α K) :
    L.colSpan = Submodule.span K (Set.range fun b : List α ↦ wordMatrix L.matrix b *ᵥ L.col) :=
  rfl

end Span

end LinearRepresentation

export LinearRepresentation (rowSpan_def colSpan_def)

section MinimalityCharacterization

private lemma row_mem_rowSpan {α K : Type*} [Semiring K] (L : LinearRepresentation α K) :
    L.row ∈ L.rowSpan :=
  Submodule.subset_span ⟨[], by dsimp only; rw [wordMatrix_nil, Matrix.vecMul_one]⟩

private def vecMulRightLinearMap {α K : Type*} [Semiring K] (L : LinearRepresentation α K)
    (a : α) : (Fin L.dim → K) →ₗ[K] (Fin L.dim → K) where
  toFun u := u ᵥ* L.matrix a
  map_add' u₁ u₂ := Matrix.add_vecMul (L.matrix a) u₁ u₂
  map_smul' c u := Matrix.smul_vecMul c u (L.matrix a)

private lemma vecMul_mem_rowSpan {α K : Type*} [Semiring K] (L : LinearRepresentation α K)
    (a : α) {v : Fin L.dim → K} (hv : v ∈ L.rowSpan) :
    v ᵥ* L.matrix a ∈ L.rowSpan := by
  have hle : L.rowSpan ≤ L.rowSpan.comap (vecMulRightLinearMap L a) := by
    rw [LinearRepresentation.rowSpan_def, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine Submodule.subset_span ⟨b ++ [a], ?_⟩
    change L.row ᵥ* wordMatrix L.matrix (b ++ [a]) = (L.row ᵥ* wordMatrix L.matrix b) ᵥ* L.matrix a
    rw [wordMatrix_append, wordMatrix_singleton, ← Matrix.vecMul_vecMul]
  exact hle hv

/-- Basis compression of a linear representation `L` over a field `K` onto its reachable row
subspace `L.rowSpan`, producing an equivalent representation of dimension
`Module.finrank K L.rowSpan`. -/
private noncomputable abbrev compressRowSpan {α K : Type*} [Field K]
    (L : LinearRepresentation α K) : LinearRepresentation α K :=
  let W := L.rowSpan
  let D' := Module.finrank K W
  let B := Module.finBasis K W
  { dim := D'
    row := B.equivFun ⟨L.row, row_mem_rowSpan L⟩
    matrix := fun a ↦ Matrix.of fun i j ↦
      B.equivFun ⟨(B i : Fin L.dim → K) ᵥ* L.matrix a, vecMul_mem_rowSpan L a (B i).2⟩ j
    col := fun i ↦ (B i : Fin L.dim → K) ⬝ᵥ L.col }

private lemma compressRowSpan_eval {α K : Type*} [Field K] (L : LinearRepresentation α K)
    (b : List α) : (compressRowSpan L).eval b = L.eval b := by
  let W := L.rowSpan
  let D' := Module.finrank K W
  let B := Module.finBasis K W
  let Φ : (Fin D' → K) →ₗ[K] (Fin L.dim → K) := W.subtype.comp B.equivFun.symm.toLinearMap
  have hΦ_apply : ∀ v : Fin D' → K, Φ v = ∑ i : Fin D', v i • (B i : Fin L.dim → K) := fun v ↦ by
    simp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul]
    rfl
  have hΦ_equiv : ∀ x : W, Φ (B.equivFun x) = (x : Fin L.dim → K) := fun x ↦ by
    simp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  have hΦ_step : ∀ (v : Fin D' → K) (a : α),
      Φ v ᵥ* L.matrix a = Φ (v ᵥ* (compressRowSpan L).matrix a) := fun v a ↦ by
    have hrow : ∀ i : Fin D',
        Φ ((compressRowSpan L).matrix a i) = (B i : Fin L.dim → K) ᵥ* L.matrix a := fun i ↦
      hΦ_equiv ⟨(B i : Fin L.dim → K) ᵥ* L.matrix a, vecMul_mem_rowSpan L a (B i).2⟩
    have hlhs : Φ v ᵥ* L.matrix a =
        ∑ i : Fin D', v i • ((B i : Fin L.dim → K) ᵥ* L.matrix a) := by
      change vecMulRightLinearMap L a (Φ v) = _
      rw [hΦ_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (vecMulRightLinearMap L a) (v i) _
    have hrhs : Φ (v ᵥ* (compressRowSpan L).matrix a) =
        ∑ i : Fin D', v i • ((B i : Fin L.dim → K) ᵥ* L.matrix a) := by
      rw [Matrix.vecMul_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hrow]
    exact hlhs.trans hrhs.symm
  have hΦ_word : ∀ (c : List α) (v : Fin D' → K),
      Φ v ᵥ* wordMatrix L.matrix c = Φ (v ᵥ* wordMatrix (compressRowSpan L).matrix c) := by
    intro c
    induction c with
    | nil =>
      intro v
      rw [wordMatrix_nil, wordMatrix_nil, Matrix.vecMul_one, Matrix.vecMul_one]
    | cons a c ih =>
      intro v
      rw [wordMatrix_cons, wordMatrix_cons, ← Matrix.vecMul_vecMul, hΦ_step, ih,
        Matrix.vecMul_vecMul]
  have hΦ_col : ∀ v : Fin D' → K, Φ v ⬝ᵥ L.col = v ⬝ᵥ (compressRowSpan L).col := fun v ↦ by
    rw [hΦ_apply, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
  have hu : Φ (compressRowSpan L).row = L.row := hΦ_equiv ⟨L.row, row_mem_rowSpan L⟩
  rw [LinearRepresentation.eval_def, LinearRepresentation.eval_def, ← hu, hΦ_word, hΦ_col]

/-- Dual linear representation obtained by reversing roles of row and column vectors and
transposing all letter matrices. -/
private abbrev reverseRep {α K : Type*}
    (L : LinearRepresentation α K) : LinearRepresentation α K where
  dim := L.dim
  row := L.col
  matrix := fun a ↦ (L.matrix a)ᵀ
  col := L.row

private lemma wordMatrix_reverseRep {α K : Type*} [CommSemiring K]
    (L : LinearRepresentation α K) (b : List α) :
    wordMatrix (reverseRep L).matrix b.reverse = (wordMatrix L.matrix b)ᵀ := by
  induction b with
  | nil =>
    rw [List.reverse_nil, wordMatrix_nil, wordMatrix_nil, Matrix.transpose_one]
  | cons a b ih =>
    rw [List.reverse_cons, wordMatrix_append, wordMatrix_singleton, ih, wordMatrix_cons,
      Matrix.transpose_mul]

private lemma reverseRep_eval_reverse {α K : Type*} [CommSemiring K]
    (L : LinearRepresentation α K) (b : List α) :
    (reverseRep L).eval b.reverse = L.eval b := by
  rw [LinearRepresentation.eval_def, wordMatrix_reverseRep, Matrix.vecMul_transpose,
    dotProduct_comm, ← LinearRepresentation.eval_eq_dotProduct_mulVec]

/-- For a minimal linear representation `L` of a series `x` over a field `K`, the reachable left
row vectors `u ᵥ* M(b)` span the entire space `Fin L.dim → K`. -/
theorem rowSpan_eq_top_of_isMinimalSeriesRep {α K : Type*} [Field K] {x : List α → K}
    {L : LinearRepresentation α K} (hL : L.IsMinimalSeriesRep x) :
    L.rowSpan = ⊤ := by
  by_contra hne
  have hfinrank : (compressRowSpan L).dim < L.dim := by
    simpa [compressRowSpan, Module.finrank_fin_fun] using Submodule.finrank_lt hne
  have hrep : (compressRowSpan L).IsSeriesRep x := fun b ↦
    (hL.isSeriesRep b).trans (compressRowSpan_eval L b).symm
  exact Nat.not_le_of_lt hfinrank (hL.dim_le (compressRowSpan L) hrep)

/-- Direct subspace-span form of `rowSpan_eq_top_of_isMinimalSeriesRep`: if `L` is a minimal linear
representation of `x` over a field `K`, then `{u ᵥ* M(b) | b : List α}` spans `Fin L.dim → K`. -/
theorem span_row_vecMul_wordMatrix_eq_top {α K : Type*} [Field K] {x : List α → K}
    {L : LinearRepresentation α K} (hL : L.IsMinimalSeriesRep x) :
    Submodule.span K (Set.range fun b : List α ↦ L.row ᵥ* wordMatrix L.matrix b) = ⊤ :=
  rowSpan_eq_top_of_isMinimalSeriesRep hL

/-- Dual right-span necessity: for a minimal linear representation `L` of a series `x` over a field
`K`, the reachable right column vectors `M(b) *ᵥ w` span the entire space `Fin L.dim → K`. -/
theorem colSpan_eq_top_of_isMinimalSeriesRep {α K : Type*} [Field K] {x : List α → K}
    {L : LinearRepresentation α K} (hL : L.IsMinimalSeriesRep x) :
    L.colSpan = ⊤ := by
  have hrevMin : (reverseRep L).IsMinimalSeriesRep (fun b ↦ x b.reverse) := by
    refine ⟨fun b ↦ ?_, fun L' hL' ↦ ?_⟩
    · simpa [List.reverse_reverse] using
        (hL.isSeriesRep b.reverse).trans (reverseRep_eval_reverse L b.reverse).symm
    · have hL'rev : (reverseRep L').IsSeriesRep x := fun b ↦ by
        have hb : x b.reverse.reverse = L'.eval b.reverse := hL' b.reverse
        rw [List.reverse_reverse, ← reverseRep_eval_reverse, List.reverse_reverse] at hb
        exact hb
      exact hL.dim_le (reverseRep L') hL'rev
  have hrow := rowSpan_eq_top_of_isMinimalSeriesRep hrevMin
  have hrange :
      (Set.range fun b : List α ↦ (reverseRep L).row ᵥ* wordMatrix (reverseRep L).matrix b) =
        Set.range fun b : List α ↦ wordMatrix L.matrix b *ᵥ L.col := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨b.reverse, ?_⟩
      have hw := congrArg (L.col ᵥ* ·) (wordMatrix_reverseRep L b.reverse)
      simp only [List.reverse_reverse, Matrix.vecMul_transpose] at hw
      exact hw.symm
    · rintro ⟨b, rfl⟩
      refine ⟨b.reverse, ?_⟩
      change L.col ᵥ* wordMatrix (reverseRep L).matrix b.reverse = wordMatrix L.matrix b *ᵥ L.col
      rw [wordMatrix_reverseRep, Matrix.vecMul_transpose]
  rw [LinearRepresentation.colSpan_def, ← hrange, ← LinearRepresentation.rowSpan_def]
  exact hrow

/-- Right-evaluation linear map sending a row vector `v : Fin L.dim → K` to the word series
`c ↦ v ⬝ᵥ (M(c) *ᵥ w)`. -/
private def evalRightLinearMap {α K : Type*} [CommSemiring K]
    (L : LinearRepresentation α K) : (Fin L.dim → K) →ₗ[K] (List α → K) where
  toFun v c := v ⬝ᵥ (wordMatrix L.matrix c *ᵥ L.col)
  map_add' u v := funext fun c ↦ add_dotProduct u v (wordMatrix L.matrix c *ᵥ L.col)
  map_smul' k v := funext fun c ↦ smul_dotProduct k v (wordMatrix L.matrix c *ᵥ L.col)

private lemma evalRightLinearMap_vecMul_wordMatrix {α K : Type*} [CommSemiring K]
    (L : LinearRepresentation α K) (b c : List α) :
    evalRightLinearMap L (L.row ᵥ* wordMatrix L.matrix b) c = L.eval (b ++ c) := by
  rw [evalRightLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← wordMatrix_append, LinearRepresentation.eval_def]

/-- Berstel–Reutenauer characterization of minimal linear representations over a field `K`: a
linear representation `L` is a minimal linear representation of `x` if and only if `L` represents
`x` and both its reachable row space `L.rowSpan` and reachable column space `L.colSpan` equal `⊤`.
-/
theorem isMinimalSeriesRep_iff_rowSpan_eq_top_and_colSpan_eq_top {α K : Type*} [Field K]
    {x : List α → K} {L : LinearRepresentation α K} :
    L.IsMinimalSeriesRep x ↔ L.IsSeriesRep x ∧ L.rowSpan = ⊤ ∧ L.colSpan = ⊤ := by
  constructor
  · exact fun hL ↦
      ⟨hL.isSeriesRep, rowSpan_eq_top_of_isMinimalSeriesRep hL,
        colSpan_eq_top_of_isMinimalSeriesRep hL⟩
  · rintro ⟨hx, hrow, hcol⟩
    refine ⟨hx, fun L' hx' ↦ ?_⟩
    let E := evalRightLinearMap L
    let E' := evalRightLinearMap L'
    have hE_inj : Function.Injective E := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      let φ : (Fin L.dim → K) →ₗ[K] K :=
        { toFun := fun u ↦ v ⬝ᵥ u
          map_add' := fun u₁ u₂ ↦ dotProduct_add v u₁ u₂
          map_smul' := fun k u ↦ dotProduct_smul k v u }
      have hker : L.colSpan ≤ LinearMap.ker φ := by
        rw [LinearRepresentation.colSpan_def, Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        exact congrFun hv c
      rw [hcol, top_le_iff] at hker
      ext i
      have hi : φ (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
      simpa [φ, dotProduct_single_one] using hi
    have hrange_le : LinearMap.range E ≤ LinearMap.range E' := by
      have hcomap : L.rowSpan ≤ (LinearMap.range E').comap E := by
        rw [LinearRepresentation.rowSpan_def, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        refine ⟨L'.row ᵥ* wordMatrix L'.matrix b, funext fun c ↦ ?_⟩
        rw [evalRightLinearMap_vecMul_wordMatrix, evalRightLinearMap_vecMul_wordMatrix,
          ← hx (b ++ c), ← hx' (b ++ c)]
      rw [hrow, top_le_iff] at hcomap
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_comap.mp (hcomap ▸ Submodule.mem_top)
    calc
      L.dim = Module.finrank K (Fin L.dim → K) := (Module.finrank_fin_fun K).symm
      _ = Module.finrank K (LinearMap.range E) := (LinearMap.finrank_range_of_inj hE_inj).symm
      _ ≤ Module.finrank K (LinearMap.range E') := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank K (Fin L'.dim → K) := LinearMap.finrank_range_le E'
      _ = L'.dim := Module.finrank_fin_fun K

end MinimalityCharacterization

/-! ### Right-eigenvector characterization of right-invariant letters -/

section Eigenvector

/-- If `L` is a minimal linear representation of `x` over a field `K` and appending a letter `z`
leaves `x` invariant on all words, then `L.col` is a right eigenvector of `L.matrix z` with
eigenvalue `1`. -/
theorem mulVec_col_eq_of_isMinimalSeriesRep {α K : Type*} [Field K] {x : List α → K}
    {L : LinearRepresentation α K} (hL : L.IsMinimalSeriesRep x) {z : α}
    (hz : ∀ b : List α, x (b ++ [z]) = x b) :
    L.matrix z *ᵥ L.col = L.col := by
  let φ₁ : (Fin L.dim → K) →ₗ[K] K :=
    { toFun := fun v ↦ v ⬝ᵥ (L.matrix z *ᵥ L.col)
      map_add' := fun u v ↦ add_dotProduct u v _
      map_smul' := fun k v ↦ smul_dotProduct k v _ }
  let φ₂ : (Fin L.dim → K) →ₗ[K] K :=
    { toFun := fun v ↦ v ⬝ᵥ L.col
      map_add' := fun u v ↦ add_dotProduct u v _
      map_smul' := fun k v ↦ smul_dotProduct k v _ }
  have heqLocus : L.rowSpan ≤ LinearMap.eqLocus φ₁ φ₂ := by
    rw [LinearRepresentation.rowSpan_def, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    change (L.row ᵥ* wordMatrix L.matrix b) ⬝ᵥ (L.matrix z *ᵥ L.col) =
      (L.row ᵥ* wordMatrix L.matrix b) ⬝ᵥ L.col
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← wordMatrix_singleton L.matrix z,
      ← wordMatrix_append, ← LinearRepresentation.eval_def, ← LinearRepresentation.eval_def,
      ← hL.isSeriesRep (b ++ [z]), ← hL.isSeriesRep b, hz b]
  rw [rowSpan_eq_top_of_isMinimalSeriesRep hL, top_le_iff] at heqLocus
  ext i
  have hi : φ₁ (Pi.single i 1) = φ₂ (Pi.single i 1) :=
    LinearMap.mem_eqLocus.mp (heqLocus ▸ Submodule.mem_top)
  simpa [φ₁, φ₂, single_one_dotProduct] using hi

/-- For a minimal linear representation `L` of `x` over a field `K` and a letter `z`, right
invariance `∀ b, x (b ++ [z]) = x b` is equivalent to `L.matrix z *ᵥ L.col = L.col`. -/
theorem forall_apply_append_singleton_eq_iff_mulVec_col_eq {α K : Type*} [Field K]
    {x : List α → K} {L : LinearRepresentation α K} (hL : L.IsMinimalSeriesRep x) (z : α) :
    (∀ b : List α, x (b ++ [z]) = x b) ↔ L.matrix z *ᵥ L.col = L.col :=
  ⟨mulVec_col_eq_of_isMinimalSeriesRep hL, hL.isSeriesRep.apply_append_singleton_of_mulVec_eq⟩

end Eigenvector

/-! ### Compatibility with regular sequences and explicit complex examples -/

section Compatibility

/-- A word series `x : List (Fin q) → R` over the digit alphabet `Fin q` is *compatible with
regular sequences* (or *compatible*) if appending a trailing zero digit leaves every coefficient
unchanged: `x (b ++ [0]) = x b`. -/
def IsCompatibleSeries {q : ℕ} [NeZero q] {R : Type*} (x : List (Fin q) → R) : Prop :=
  ∀ b : List (Fin q), x (b ++ [0]) = x b

/-- Definitional unfolding of `IsCompatibleSeries`. -/
theorem isCompatibleSeries_def {q : ℕ} [NeZero q] {R : Type*} (x : List (Fin q) → R) :
    IsCompatibleSeries x = ∀ b : List (Fin q), x (b ++ [0]) = x b :=
  rfl

@[simp, grind =]
theorem isCompatibleSeries_iff {q : ℕ} [NeZero q] {R : Type*} (x : List (Fin q) → R) :
    IsCompatibleSeries x ↔ ∀ b : List (Fin q), x (b ++ [0]) = x b :=
  Iff.rfl

/-- Appending any number of trailing zero digits preserves the value of a compatible series. -/
theorem IsCompatibleSeries.apply_append_replicate_zero {q : ℕ} [NeZero q] {R : Type*}
    {x : List (Fin q) → R} (hx : IsCompatibleSeries x) (b : List (Fin q)) (n : ℕ) :
    x (b ++ List.replicate n 0) = x b := by
  induction n with
  | zero => simp only [List.replicate_zero, List.append_nil]
  | succ n ih => rw [List.replicate_succ', ← List.append_assoc, hx, ih]

/-- For a recognisable series `x` over a field `K` with minimal linear representation `L`, `x` is
compatible if and only if `L.matrix 0 *ᵥ L.col = L.col`. -/
theorem isCompatibleSeries_iff_mulVec_zero_col {q : ℕ} [NeZero q] {K : Type*} [Field K]
    {x : List (Fin q) → K} {L : LinearRepresentation (Fin q) K}
    (hL : L.IsMinimalSeriesRep x) :
    IsCompatibleSeries x ↔ L.matrix 0 *ᵥ L.col = L.col :=
  forall_apply_append_singleton_eq_iff_mulVec_col_eq hL 0

end Compatibility

section ComplexExamples

/-- The constant-one word series `b ↦ 1` on binary words `List (Fin 2)` with coefficients in `ℂ`. -/
def constOneSeries : List (Fin 2) → ℂ :=
  fun _ ↦ 1

/-- Definitional unfolding of `constOneSeries`. -/
theorem constOneSeries_def : constOneSeries = fun _ ↦ (1 : ℂ) :=
  rfl

@[simp, grind =]
theorem constOneSeries_apply (b : List (Fin 2)) : constOneSeries b = 1 :=
  rfl

/-- The constant-one binary series `constOneSeries` is compatible with regular sequences. -/
theorem isCompatibleSeries_constOneSeries : IsCompatibleSeries constOneSeries :=
  fun _ ↦ rfl

/-- Minimal $1$-dimensional linear representation `(1, (1, 1), 1)` of `constOneSeries` over `ℂ`. -/
def constOneMinRep : LinearRepresentation (Fin 2) ℂ where
  dim := 1
  row := fun _ ↦ 1
  matrix := fun _ ↦ Matrix.of fun _ _ ↦ 1
  col := fun _ ↦ 1

/-- `constOneMinRep` is a minimal linear representation of `constOneSeries`. -/
theorem isMinimalSeriesRep_constOneMinRep :
    constOneMinRep.IsMinimalSeriesRep constOneSeries := by
  have hmat : ∀ a : Fin 2, constOneMinRep.matrix a = 1 := fun a ↦ by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hword : ∀ b : List (Fin 2), wordMatrix constOneMinRep.matrix b = 1 := fun b ↦ by
    induction b with
    | nil => exact wordMatrix_nil _
    | cons a b ih => rw [wordMatrix_cons, hmat, ih, one_mul]
  refine ⟨fun b ↦ ?_, fun L' hL' ↦ ?_⟩
  · rw [constOneSeries_apply, LinearRepresentation.eval_def, hword, Matrix.vecMul_one]
    change (1 : ℂ) = (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ (fun _ : Fin 1 ↦ 1)
    rw [dotProduct, Fin.sum_univ_one, mul_one]
  · rcases Nat.eq_zero_or_pos L'.dim with h0 | hpos
    · exfalso
      have h1 : (1 : ℂ) = 0 := by
        rw [← constOneSeries_apply [], hL' [], LinearRepresentation.eval_of_dim_eq_zero h0]
      exact one_ne_zero h1
    · exact hpos

/-- For the minimal linear representation `constOneMinRep`, the zero-digit matrix fixes the column
vector: `M(0) w = w`. -/
theorem constOneMinRep_mulVec_zero :
    constOneMinRep.matrix 0 *ᵥ constOneMinRep.col = constOneMinRep.col :=
  (isCompatibleSeries_iff_mulVec_zero_col isMinimalSeriesRep_constOneMinRep).mp
    isCompatibleSeries_constOneSeries

/-- Non-minimal $2$-dimensional linear representation of `constOneSeries` over `ℂ` with row
`![1, 0]`, diagonal matrices `diag(1, 2)`, and column `![1, 1]`. -/
def constOneNonMinRep : LinearRepresentation (Fin 2) ℂ where
  dim := 2
  row := ![1, 0]
  matrix := fun _ ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  col := ![1, 1]

/-- Explicit length-power matrix product formula `diag(1, 2 ^ b.length)` for `constOneNonMinRep`
along any binary word `b`. -/
theorem wordMatrix_constOneNonMinRep (b : List (Fin 2)) :
    wordMatrix constOneNonMinRep.matrix b =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (2 : ℂ) ^ b.length else 0 := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  change wordMatrix (fun _ : Fin 2 ↦ M₀) b = _
  induction b with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons a b ih =>
    rw [wordMatrix_cons, ih, List.length_cons, pow_succ']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀, Matrix.mul_apply]

/-- Despite having dimension `2`, `constOneNonMinRep` is a valid linear representation of
`constOneSeries` because the zero second entry of `row = ![1, 0]` annihilates `2 ^ b.length`. -/
theorem isSeriesRep_constOneNonMinRep :
    constOneNonMinRep.IsSeriesRep constOneSeries := by
  rw [LinearRepresentation.isSeriesRep_iff]
  intro b
  rw [constOneSeries_apply, LinearRepresentation.eval_eq_dotProduct_mulVec,
    wordMatrix_constOneNonMinRep]
  change (1 : ℂ) = (![1, 0] : Fin 2 → ℂ) ⬝ᵥ
    ((Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (2 : ℂ) ^ b.length else 0) *ᵥ ![1, 1])
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The non-minimal linear representation `constOneNonMinRep` of the compatible series
`constOneSeries` violates the right-eigenvector relation `M'(0) w' = w'`. -/
theorem constOneNonMinRep_mulVec_zero_ne :
    constOneNonMinRep.matrix 0 *ᵥ constOneNonMinRep.col ≠ constOneNonMinRep.col := by
  intro h
  have h1 : (constOneNonMinRep.matrix 0 *ᵥ constOneNonMinRep.col) (1 : Fin 2) =
      constOneNonMinRep.col (1 : Fin 2) := congrFun h (1 : Fin 2)
  change ((Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then 2 else 0) *ᵥ ![1, 1]) 1 =
    (![1, 1] : Fin 2 → ℂ) 1 at h1
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- `constOneNonMinRep` is not a minimal linear representation of `constOneSeries`. -/
theorem not_isMinimalSeriesRep_constOneNonMinRep :
    ¬ constOneNonMinRep.IsMinimalSeriesRep constOneSeries := fun h ↦
  constOneNonMinRep_mulVec_zero_ne
    ((isCompatibleSeries_iff_mulVec_zero_col h).mp isCompatibleSeries_constOneSeries)

end ComplexExamples

end Papers.arxiv_2201_13446
