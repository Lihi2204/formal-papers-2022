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

public import Papers.arxiv_2201_13446.RadixWords
public import Papers.arxiv_2201_13446.RecognisableSeries

/-!
# Regular Sequences, Associated Recognisable Series, and Minimal Linear Representations

This module formalizes $q$-regular sequences, their linear and minimal linear representations, the
evaluation of linear representations along standard $q$-ary expansions, the associated recognisable
word series of a $q$-regular sequence, the preservation of minimality from associated recognisable
series to $q$-regular sequences, the complex counterexample illustrating failure of minimisation
for improper representations, and an explicit minimal binary representation of the unbounded
sequence $n \mapsto (n : \mathbb{C})$ from Clemens Heuberger, Daniel Krenn, and Gabriel F. Lipnik,
*A Note on the Relation between Recognisable Series and Regular Sequences, and their Minimal Linear
Representations* (`arXiv:2201.13446v5`, `minimization-notes.tex` / `minimization-notes-content.tex`,
Sections 1.2–1.4 and Section 3).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep`,
  `Papers.arxiv_2201_13446.IsRegularSequence`,
  `Papers.arxiv_2201_13446.isRegularSequence_iff_exists_seq`, and
  `Papers.arxiv_2201_13446.LinearRepresentation.IsMinimalRegularRep`: linear representations of
  $q$-regular sequences via state recurrences $v(q n + r) = M(r) v(n)$, $q$-regular sequences, and
  dimension-minimal linear representations
  (`Papers.arxiv_2201_13446.exists_isMinimalRegularRep_of_isRegularSequence`).
* `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_wordValue`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_of_isStandardExpansion`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_eq_eval_qaryExpansion`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.mulVec_zero_col`, and
  `Papers.arxiv_2201_13446.apply_eq_eval_and_mulVec_zero_of_isRegularRep`: evaluation
  $y(n) = u M(b) w$ along standard $q$-ary expansions and the right-eigenvector condition
  $M(0) w = w$.
* `Papers.arxiv_2201_13446.LinearRepresentation.eval_append_replicate_of_mulVec_eq`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.eval_eq_eval`, and
  `Papers.arxiv_2201_13446.apply_wordValue_and_eval_eq_of_isRegularRep`:
  representation-independence of $u M(b) w = y(\mathrm{value}(b))$ across all words
  $b \in \mathcal{A}_q^\star$.
* `Papers.arxiv_2201_13446.associatedSeries`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.isSeriesRep_associatedSeries`,
  `Papers.arxiv_2201_13446.eq_associatedSeries_of_isRegularRep_of_isSeriesRep`,
  `Papers.arxiv_2201_13446.IsRegularSequence.isRecognisableSeries_associatedSeries`,
  `Papers.arxiv_2201_13446.isCompatibleSeries_associatedSeries`, and
  `Papers.arxiv_2201_13446.isRegularRep_of_isSeriesRep_associatedSeries_of_mulVec_zero`: the
  associated recognisable series $b \mapsto y(\mathrm{value}(b))$, its well-definedness and
  compatibility, and conversion of proper series representations back to regular-sequence
  representations.
* `Papers.arxiv_2201_13446.isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries`,
  `isMinimalRegularRep_of_isRegularRep_of_isSeriesRep_of_isMinimalSeriesRep`,
  and `Papers.arxiv_2201_13446.isRegularSequence_iff_isRecognisableSeries_associatedSeries`: every
  minimal linear representation of the recognisable series associated to a $q$-regular sequence is
  a minimal linear representation of the $q$-regular sequence itself.
* `Papers.arxiv_2201_13446.improperRep` and `Papers.arxiv_2201_13446.improperSeries`:
  $2$-dimensional binary representation over $\mathbb{C}$ violating $M(0) w = w$, inducing a
  non-compatible series that vanishes precisely on words without trailing zeros while evaluating to
  $0$ on all standard binary expansions.
* `Papers.arxiv_2201_13446.natCastBinaryRep`,
  `Papers.arxiv_2201_13446.isRegularRep_natCastBinaryRep`,
  `Papers.arxiv_2201_13446.isMinimalSeriesRep_natCastBinaryRep`, and
  `Papers.arxiv_2201_13446.isMinimalRegularRep_natCastBinaryRep`: $2$-dimensional minimal linear
  representation over $\mathbb{C}$ of the unbounded sequence $n \mapsto (n : \mathbb{C})$.

## Source correspondence

* `minimization-notes-content.tex` (`arXiv:2201.13446v5`), Section 1.2, Definition 1.2
  (`\label{definition:regular-sequence}`) and Section 3, Definition 3.1:
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep`,
  `Papers.arxiv_2201_13446.IsRegularSequence`,
  `Papers.arxiv_2201_13446.isRegularSequence_iff_exists_seq`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsMinimalRegularRep`,
  `Papers.arxiv_2201_13446.exists_isMinimalRegularRep_of_isRegularSequence`.
* `minimization-notes-content.tex`, Section 1.3, Examples 1.3–1.4
  (`\label{ex:minimzation-gone-wrong}`, `\label{ex:minimzation-gone-wrong-cont}`) and Section 1.4
  (`\label{sec:why}`):
  `Papers.arxiv_2201_13446.improperRep`, `Papers.arxiv_2201_13446.improperSeries`,
  `Papers.arxiv_2201_13446.improperSeries_nil`,
  `Papers.arxiv_2201_13446.improperSeries_append_one`,
  `Papers.arxiv_2201_13446.improperSeries_append_zero`,
  `Papers.arxiv_2201_13446.improperSeries_eq_zero_iff`,
  `Papers.arxiv_2201_13446.improperSeries_eq_one_iff`,
  `Papers.arxiv_2201_13446.not_isCompatibleSeries_improperSeries`,
  `Papers.arxiv_2201_13446.improperRep_mulVec_zero_ne`,
  `Papers.arxiv_2201_13446.not_isRegularRep_improperRep`,
  `Papers.arxiv_2201_13446.improperRep_eval_qaryExpansion`,
  `Papers.arxiv_2201_13446.improperSeries_ne_zero`,
  `Papers.arxiv_2201_13446.isMinimalSeriesRep_improperRep`,
  `Papers.arxiv_2201_13446.dim_eq_two_of_isMinimalSeriesRep_improperSeries`,
  `Papers.arxiv_2201_13446.dim_ne_zero_of_isMinimalSeriesRep_improperSeries`,
  `Papers.arxiv_2201_13446.not_isMinimalRegularRep_zero_of_isMinimalSeriesRep_improperSeries`.
* `minimization-notes-content.tex`, Section 3, Lemma 3.2
  (`\label{lemma:regular-sequence-as-recognisable-series}`):
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_wordValue`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_of_isStandardExpansion`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.apply_eq_eval_qaryExpansion`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.mulVec_zero_col`,
  `Papers.arxiv_2201_13446.apply_eq_eval_and_mulVec_zero_of_isRegularRep`.
* `minimization-notes-content.tex`, Section 3, Lemma 3.3
  (`\label{lemma:associated-recognisable-series-well-defined}`):
  `Papers.arxiv_2201_13446.LinearRepresentation.eval_append_replicate_of_mulVec_eq`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.eval_eq_eval`,
  `Papers.arxiv_2201_13446.apply_wordValue_and_eval_eq_of_isRegularRep`.
* `minimization-notes-content.tex`, Section 3, Definition 3.4 and Remark 3.5
  (`\label{remark:associated-recognisable-series-compatible}`):
  `Papers.arxiv_2201_13446.associatedSeries`,
  `Papers.arxiv_2201_13446.LinearRepresentation.IsRegularRep.isSeriesRep_associatedSeries`,
  `Papers.arxiv_2201_13446.eq_associatedSeries_of_isRegularRep_of_isSeriesRep`,
  `Papers.arxiv_2201_13446.IsRegularSequence.isRecognisableSeries_associatedSeries`,
  `Papers.arxiv_2201_13446.isCompatibleSeries_associatedSeries`,
  `Papers.arxiv_2201_13446.isRegularRep_of_isSeriesRep_associatedSeries_of_mulVec_zero`.
* `minimization-notes-content.tex`, Section 3, Theorem 3.6 (`\label{theorem}`):
  `Papers.arxiv_2201_13446.isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries`,
  `isMinimalRegularRep_of_isRegularRep_of_isSeriesRep_of_isMinimalSeriesRep`,
  `Papers.arxiv_2201_13446.isRegularSequence_iff_isRecognisableSeries_associatedSeries`.
* Illustrative `Example 3.7` (`\label{ex:ignore-trailing-zeros}`) is omitted (see
  `Papers/arxiv_2201_13446/README.md`), while `Papers.arxiv_2201_13446.natCastBinaryRep` (together
  with `isRegularRep_natCastBinaryRep`, `isMinimalSeriesRep_natCastBinaryRep`, and
  `isMinimalRegularRep_natCastBinaryRep`) provides an additional explicit $2$-dimensional minimal
  witness over $\mathbb{C}$ illustrating Theorem 3.6 on $n \mapsto (n : \mathbb{C})$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2201_13446

/-! ### Linear representations of `q`-regular sequences -/

section RegularDefinitions

namespace LinearRepresentation

variable {q : ℕ} {R : Type*} [Semiring R]

/-- `L.IsRegularRep y` states that `L = (u, M, w)` is a linear representation of the `q`-regular
sequence `y : ℕ → R`, meaning there exists a vector-valued sequence `v : ℕ → Fin L.dim → R` with
`v 0 = L.col`, `y n = L.row ⬝ᵥ v n` for all `n : ℕ`, and `v (q * n + r.val) = L.matrix r *ᵥ v n`
for all `r : Fin q` and `n : ℕ`. -/
def IsRegularRep (L : LinearRepresentation (Fin q) R) (y : ℕ → R) : Prop :=
  ∃ v : ℕ → Fin L.dim → R,
    v 0 = L.col ∧
      (∀ n : ℕ, y n = L.row ⬝ᵥ v n) ∧
      ∀ (r : Fin q) (n : ℕ), v (q * n + r.val) = L.matrix r *ᵥ v n

/-- Definitional unfolding of `LinearRepresentation.IsRegularRep`. -/
theorem isRegularRep_def (L : LinearRepresentation (Fin q) R) (y : ℕ → R) :
    L.IsRegularRep y =
      ∃ v : ℕ → Fin L.dim → R,
        v 0 = L.col ∧
          (∀ n : ℕ, y n = L.row ⬝ᵥ v n) ∧
          ∀ (r : Fin q) (n : ℕ), v (q * n + r.val) = L.matrix r *ᵥ v n :=
  rfl

@[simp, grind =]
theorem isRegularRep_iff (L : LinearRepresentation (Fin q) R) (y : ℕ → R) :
    L.IsRegularRep y ↔
      ∃ v : ℕ → Fin L.dim → R,
        v 0 = L.col ∧
          (∀ n : ℕ, y n = L.row ⬝ᵥ v n) ∧
          ∀ (r : Fin q) (n : ℕ), v (q * n + r.val) = L.matrix r *ᵥ v n :=
  Iff.rfl

end LinearRepresentation

/-- A sequence `y : ℕ → R` is *`q`-regular* if it admits a finite-dimensional linear representation
over the digit alphabet `Fin q`. -/
def IsRegularSequence (q : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) : Prop :=
  ∃ L : LinearRepresentation (Fin q) R, L.IsRegularRep y

/-- Definitional unfolding of `IsRegularSequence`. -/
theorem isRegularSequence_def (q : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) :
    IsRegularSequence q y = ∃ L : LinearRepresentation (Fin q) R, L.IsRegularRep y :=
  rfl

/-- Characterization of `IsRegularSequence` by existence of a linear representation. -/
theorem isRegularSequence_iff (q : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) :
    IsRegularSequence q y ↔ ∃ L : LinearRepresentation (Fin q) R, L.IsRegularRep y :=
  Iff.rfl

/-- Equivalence between `IsRegularSequence q y` and existence of a dimension `D`, a digit-indexed
matrix family `M`, a state sequence `v : ℕ → Fin D → R`, and a left row vector `u` satisfying
`y n = u ⬝ᵥ v n` and `v (q * n + r.val) = M r *ᵥ v n`. -/
theorem isRegularSequence_iff_exists_seq (q : ℕ) {R : Type*} [Semiring R] (y : ℕ → R) :
    IsRegularSequence q y ↔
      ∃ (D : ℕ) (M : Fin q → Matrix (Fin D) (Fin D) R) (v : ℕ → Fin D → R) (u : Fin D → R),
        (∀ n : ℕ, y n = u ⬝ᵥ v n) ∧
          ∀ (r : Fin q) (n : ℕ), v (q * n + r.val) = M r *ᵥ v n := by
  constructor
  · rintro ⟨L, v, _, hy, hv⟩
    exact ⟨L.dim, L.matrix, v, L.row, hy, hv⟩
  · rintro ⟨D, M, v, u, hy, hv⟩
    exact ⟨⟨D, u, M, v 0⟩, v, rfl, hy, hv⟩

namespace LinearRepresentation

variable {q : ℕ} {R : Type*} [Semiring R]

/-- A linear representation `L` of a `q`-regular sequence `y` is *minimal* if `L` represents `y`
and has minimal dimension among all linear representations of `y`. -/
def IsMinimalRegularRep (L : LinearRepresentation (Fin q) R) (y : ℕ → R) : Prop :=
  L.IsRegularRep y ∧ ∀ L' : LinearRepresentation (Fin q) R, L'.IsRegularRep y → L.dim ≤ L'.dim

/-- Definitional unfolding of `LinearRepresentation.IsMinimalRegularRep`. -/
theorem isMinimalRegularRep_def (L : LinearRepresentation (Fin q) R) (y : ℕ → R) :
    L.IsMinimalRegularRep y =
      (L.IsRegularRep y ∧
        ∀ L' : LinearRepresentation (Fin q) R, L'.IsRegularRep y → L.dim ≤ L'.dim) :=
  rfl

/-- Conjunction characterization of `LinearRepresentation.IsMinimalRegularRep`. -/
theorem isMinimalRegularRep_iff (L : LinearRepresentation (Fin q) R) (y : ℕ → R) :
    L.IsMinimalRegularRep y ↔
      L.IsRegularRep y ∧
        ∀ L' : LinearRepresentation (Fin q) R, L'.IsRegularRep y → L.dim ≤ L'.dim :=
  Iff.rfl

/-- Every minimal linear representation of `y` is a linear representation of `y`. -/
theorem IsMinimalRegularRep.isRegularRep {L : LinearRepresentation (Fin q) R} {y : ℕ → R}
    (hL : L.IsMinimalRegularRep y) : L.IsRegularRep y :=
  hL.1

/-- The dimension of a minimal linear representation of `y` bounds from below the dimension of any
linear representation of `y`. -/
theorem IsMinimalRegularRep.dim_le {L : LinearRepresentation (Fin q) R} {y : ℕ → R}
    (hL : L.IsMinimalRegularRep y) (L' : LinearRepresentation (Fin q) R)
    (hL' : L'.IsRegularRep y) :
    L.dim ≤ L'.dim :=
  hL.2 L' hL'

/-- Any sequence admitting a minimal linear representation over `Fin q` is `q`-regular. -/
theorem IsMinimalRegularRep.isRegularSequence {L : LinearRepresentation (Fin q) R} {y : ℕ → R}
    (hL : L.IsMinimalRegularRep y) : IsRegularSequence q y :=
  ⟨L, hL.isRegularRep⟩

/-- Any two minimal linear representations of the same `q`-regular sequence have equal dimension. -/
theorem IsMinimalRegularRep.dim_eq_of_isMinimalRegularRep {y : ℕ → R}
    {L L' : LinearRepresentation (Fin q) R} (hL : L.IsMinimalRegularRep y)
    (hL' : L'.IsMinimalRegularRep y) :
    L.dim = L'.dim :=
  Nat.le_antisymm (hL.dim_le L' hL'.isRegularRep) (hL'.dim_le L hL.isRegularRep)

end LinearRepresentation

export LinearRepresentation
  (isRegularRep_def isRegularRep_iff isMinimalRegularRep_def isMinimalRegularRep_iff
    IsMinimalRegularRep)

/-- The $0$-dimensional representation `LinearRepresentation.zero (Fin q) R` represents the
identically zero sequence. -/
theorem isRegularRep_zero {q : ℕ} {R : Type*} [Semiring R] :
    (LinearRepresentation.zero (Fin q) R).IsRegularRep (0 : ℕ → R) := by
  refine ⟨fun _ ↦ (LinearRepresentation.zero (Fin q) R).col, rfl, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · exact ((LinearRepresentation.eval_nil (LinearRepresentation.zero (Fin q) R)).trans
      (LinearRepresentation.zero_eval ([] : List (Fin q)))).symm
  · ext i
    exact (Nat.not_lt_zero i.1 (LinearRepresentation.zero_dim (Fin q) R ▸ i.2)).elim

/-- The identically zero sequence `0 : ℕ → R` is `q`-regular, represented in dimension `0`. -/
theorem isRegularSequence_zero {q : ℕ} {R : Type*} [Semiring R] :
    IsRegularSequence q (0 : ℕ → R) :=
  ⟨LinearRepresentation.zero (Fin q) R, isRegularRep_zero⟩

/-- The $0$-dimensional representation `LinearRepresentation.zero (Fin q) R` is a minimal linear
representation of the zero sequence `0 : ℕ → R`. -/
theorem isMinimalRegularRep_zero {q : ℕ} {R : Type*} [Semiring R] :
    (LinearRepresentation.zero (Fin q) R).IsMinimalRegularRep (0 : ℕ → R) :=
  ⟨isRegularRep_zero, fun _ _ ↦ by
    rw [LinearRepresentation.zero_dim]
    exact Nat.zero_le _⟩

/-- Every `q`-regular sequence over a semiring `R` admits a minimal linear representation. -/
theorem exists_isMinimalRegularRep_of_isRegularSequence {q : ℕ} {R : Type*} [Semiring R]
    {y : ℕ → R} (hy : IsRegularSequence q y) :
    ∃ L : LinearRepresentation (Fin q) R, L.IsMinimalRegularRep y := by
  classical
  have hex : ∃ D : ℕ, ∃ L : LinearRepresentation (Fin q) R, L.dim = D ∧ L.IsRegularRep y :=
    let ⟨L₀, hL₀⟩ := hy
    ⟨L₀.dim, L₀, rfl, hL₀⟩
  obtain ⟨L, hdim, hrep⟩ := Nat.find_spec hex
  exact ⟨L, hrep, fun L' hL' ↦ hdim ▸ Nat.find_min' hex ⟨L', rfl, hL'⟩⟩

end RegularDefinitions

/-! ### Evaluation along `q`-ary words and representation-independence -/

section WordEvaluation

namespace LinearRepresentation

/-- If `L` is a linear representation of a `q`-regular sequence `y`, then for every digit word
`b : List (Fin q)`, `y (wordValue b)` equals `L.eval b`. -/
theorem IsRegularRep.apply_wordValue {q : ℕ} {R : Type*} [Semiring R] {y : ℕ → R}
    {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) (b : List (Fin q)) :
    y (wordValue b) = L.eval b := by
  obtain ⟨v, hv0, hy, hv⟩ := hL
  have hv_word : ∀ c : List (Fin q), v (wordValue c) = wordMatrix L.matrix c *ᵥ L.col := by
    intro c
    induction c with
    | nil =>
      rw [wordValue_nil, wordMatrix_nil, Matrix.one_mulVec, hv0]
    | cons a c ih =>
      rw [wordValue_cons, add_comm a.val (q * wordValue c), hv a (wordValue c), ih,
        wordMatrix_cons, Matrix.mulVec_mulVec]
  rw [hy (wordValue b), hv_word b, ← LinearRepresentation.eval_eq_dotProduct_mulVec]

/-- If `L` is a linear representation of a `q`-regular sequence `y` and `b` is a standard `q`-ary
expansion of `n`, then `y n = L.eval b`. -/
theorem IsRegularRep.apply_of_isStandardExpansion {q : ℕ} [NeZero q] {R : Type*} [Semiring R]
    {y : ℕ → R} {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) {n : ℕ}
    {b : List (Fin q)} (hb : IsStandardExpansion b n) :
    y n = L.eval b := by
  rw [← (isStandardExpansion_iff.mp hb).1]
  exact hL.apply_wordValue b

/-- For `2 ≤ q` and any linear representation `L` of a `q`-regular sequence `y`, `y n` equals
`L.eval (qaryExpansion q n)` for every `n : ℕ`. -/
theorem IsRegularRep.apply_eq_eval_qaryExpansion {q : ℕ} (hq : 2 ≤ q) {R : Type*} [Semiring R]
    {y : ℕ → R} {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) (n : ℕ) :
    y n = L.eval (qaryExpansion q n) := by
  conv_lhs => rw [← wordValue_qaryExpansion hq n]
  exact hL.apply_wordValue (qaryExpansion q n)

/-- Every linear representation `L` of a `q`-regular sequence satisfies the right-eigenvector
relation `L.matrix 0 *ᵥ L.col = L.col`. -/
theorem IsRegularRep.mulVec_zero_col {q : ℕ} [NeZero q] {R : Type*} [Semiring R] {y : ℕ → R}
    {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) :
    L.matrix 0 *ᵥ L.col = L.col := by
  obtain ⟨v, hv0, _, hv⟩ := hL
  have h0 := hv 0 0
  simp only [mul_zero, Fin.val_zero, add_zero, hv0] at h0
  exact h0.symm

/-- If `L.matrix a *ᵥ L.col = L.col`, then appending `ℓ` copies of `a` to any word `c` leaves
`L.eval` unchanged. -/
theorem eval_append_replicate_of_mulVec_eq {α R : Type*} [Semiring R]
    (L : LinearRepresentation α R) {a : α} (ha : L.matrix a *ᵥ L.col = L.col)
    (c : List α) (ℓ : ℕ) :
    L.eval (c ++ List.replicate ℓ a) = L.eval c := by
  induction ℓ with
  | zero => simp only [List.replicate_zero, List.append_nil]
  | succ ℓ ih =>
    rw [List.replicate_succ', ← List.append_assoc,
      (isSeriesRep_iff L L.eval).mpr (fun _ ↦ rfl) |>.apply_append_singleton_of_mulVec_eq ha, ih]

/-- Any two linear representations `L` and `L'` of the same `q`-regular sequence `y` induce equal
word evaluations `L.eval b = L'.eval b` on all words `b : List (Fin q)`. -/
theorem IsRegularRep.eval_eq_eval {q : ℕ} {R : Type*} [Semiring R] {y : ℕ → R}
    {L L' : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) (hL' : L'.IsRegularRep y)
    (b : List (Fin q)) :
    L.eval b = L'.eval b :=
  (hL.apply_wordValue b).symm.trans (hL'.apply_wordValue b)

end LinearRepresentation

/-- Combined evaluation and zero-digit eigenvector properties of a linear representation `L` of a
`q`-regular sequence `y`: `y n = L.eval b` on every standard `q`-ary expansion `b` of `n`, and
`L.matrix 0 *ᵥ L.col = L.col`. -/
theorem apply_eq_eval_and_mulVec_zero_of_isRegularRep {q : ℕ} [NeZero q] {R : Type*} [Semiring R]
    {y : ℕ → R} {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) :
    (∀ {n : ℕ} {b : List (Fin q)}, IsStandardExpansion b n → y n = L.eval b) ∧
      L.matrix 0 *ᵥ L.col = L.col :=
  ⟨fun hb ↦ hL.apply_of_isStandardExpansion hb, hL.mulVec_zero_col⟩

/-- For any two linear representations `L` and `L'` of a `q`-regular sequence `y` and any word
`b : List (Fin q)`, `y (wordValue b) = L.eval b` and `L.eval b = L'.eval b`. -/
theorem apply_wordValue_and_eval_eq_of_isRegularRep {q : ℕ} {R : Type*} [Semiring R] {y : ℕ → R}
    {L L' : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) (hL' : L'.IsRegularRep y)
    (b : List (Fin q)) :
    y (wordValue b) = L.eval b ∧ L.eval b = L'.eval b :=
  ⟨hL.apply_wordValue b, hL.eval_eq_eval hL' b⟩

end WordEvaluation

/-! ### Associated recognisable series and compatibility -/

section AssociatedSeries

/-- Word series `b ↦ y (wordValue b)` over `Fin q` associated to a sequence `y : ℕ → R`. -/
def associatedSeries (q : ℕ) {R : Type*} (y : ℕ → R) : List (Fin q) → R :=
  fun b ↦ y (wordValue b)

/-- Definitional unfolding of `associatedSeries`. -/
theorem associatedSeries_def (q : ℕ) {R : Type*} (y : ℕ → R) :
    associatedSeries q y = fun b ↦ y (wordValue b) :=
  rfl

@[simp, grind =]
theorem associatedSeries_apply {q : ℕ} {R : Type*} (y : ℕ → R) (b : List (Fin q)) :
    associatedSeries q y b = y (wordValue b) :=
  rfl

/-- Every linear representation of a `q`-regular sequence `y` is also a linear representation of
its associated word series `associatedSeries q y`. -/
theorem LinearRepresentation.IsRegularRep.isSeriesRep_associatedSeries {q : ℕ} {R : Type*}
    [Semiring R] {y : ℕ → R} {L : LinearRepresentation (Fin q) R} (hL : L.IsRegularRep y) :
    L.IsSeriesRep (associatedSeries q y) := by
  rw [LinearRepresentation.isSeriesRep_iff]
  intro b
  rw [associatedSeries_apply]
  exact hL.apply_wordValue b

/-- Well-definedness of the associated recognisable series: if `L` is a linear representation of a
`q`-regular sequence `y` and `L` also represents a word series `x`, then `x = associatedSeries q y`
independently of the choice of `L`. -/
theorem eq_associatedSeries_of_isRegularRep_of_isSeriesRep {q : ℕ} {R : Type*} [Semiring R]
    {y : ℕ → R} {x : List (Fin q) → R} {L : LinearRepresentation (Fin q) R}
    (hLy : L.IsRegularRep y) (hLx : L.IsSeriesRep x) :
    x = associatedSeries q y := by
  ext b
  rw [(LinearRepresentation.isSeriesRep_iff L x).mp hLx b, associatedSeries_apply,
    hLy.apply_wordValue b]

/-- For every `q`-regular sequence `y`, the associated word series `associatedSeries q y` is
recognisable. -/
theorem IsRegularSequence.isRecognisableSeries_associatedSeries {q : ℕ} {R : Type*} [Semiring R]
    {y : ℕ → R} (hy : IsRegularSequence q y) :
    IsRecognisableSeries (associatedSeries q y) := by
  rw [isRecognisableSeries_iff]
  obtain ⟨L, hL⟩ := hy
  exact ⟨L, hL.isSeriesRep_associatedSeries⟩

/-- For any sequence `y : ℕ → R` and `q ≠ 0`, `associatedSeries q y` is compatible with regular
sequences (`associatedSeries q y (b ++ [0]) = associatedSeries q y b`). -/
theorem isCompatibleSeries_associatedSeries {q : ℕ} [NeZero q] {R : Type*} (y : ℕ → R) :
    IsCompatibleSeries (associatedSeries q y) := by
  rw [isCompatibleSeries_iff]
  intro b
  rw [associatedSeries_apply, associatedSeries_apply, wordValue_append_zero]

/-- For `2 ≤ q`, any linear representation `L` of `associatedSeries q y` satisfying
`L.matrix 0 *ᵥ L.col = L.col` is a linear representation of the `q`-regular sequence `y`. -/
theorem isRegularRep_of_isSeriesRep_associatedSeries_of_mulVec_zero {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {R : Type*} [Semiring R] {y : ℕ → R} {L : LinearRepresentation (Fin q) R}
    (hx : L.IsSeriesRep (associatedSeries q y)) (hz : L.matrix 0 *ᵥ L.col = L.col) :
    L.IsRegularRep y := by
  let v : ℕ → Fin L.dim → R := fun n ↦ wordMatrix L.matrix (qaryExpansion q n) *ᵥ L.col
  refine ⟨v, ?_, fun n ↦ ?_, fun r n ↦ ?_⟩
  · dsimp only [v]
    rw [qaryExpansion_zero, wordMatrix_nil, Matrix.one_mulVec]
  · have hxn := (LinearRepresentation.isSeriesRep_iff L (associatedSeries q y)).mp hx
      (qaryExpansion q n)
    rw [associatedSeries_apply, wordValue_qaryExpansion hq n,
      LinearRepresentation.eval_eq_dotProduct_mulVec] at hxn
    exact hxn
  · rcases eq_or_ne r 0 with rfl | hr
    · rcases eq_or_ne n 0 with rfl | hn
      · dsimp only [v]
        rw [mul_zero, Fin.val_zero, add_zero, qaryExpansion_zero, wordMatrix_nil,
          Matrix.one_mulVec, hz]
      · dsimp only [v]
        rw [qaryExpansion_mul_add hq 0 n (Or.inr hn), wordMatrix_cons, Matrix.mulVec_mulVec]
    · dsimp only [v]
      rw [qaryExpansion_mul_add hq r n (Or.inl (Fin.val_ne_of_ne hr)), wordMatrix_cons,
        Matrix.mulVec_mulVec]

end AssociatedSeries

/-! ### Minimality preservation from associated recognisable series to regular sequences -/

section MinimalityTheorem

/-- For `2 ≤ q` over a field `K`, every minimal linear representation `L` of the associated series
`associatedSeries q y` is a minimal linear representation of `y` as a `q`-regular sequence. -/
theorem isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries {q : ℕ} (hq : 2 ≤ q)
    {K : Type*} [Field K] {y : ℕ → K} {L : LinearRepresentation (Fin q) K}
    (hL : L.IsMinimalSeriesRep (associatedSeries q y)) :
    L.IsMinimalRegularRep y := by
  have : NeZero q := ⟨by omega⟩
  have hcompat : IsCompatibleSeries (associatedSeries q y) := isCompatibleSeries_associatedSeries y
  have hz : L.matrix 0 *ᵥ L.col = L.col :=
    (isCompatibleSeries_iff_mulVec_zero_col hL).mp hcompat
  have hreg : L.IsRegularRep y :=
    isRegularRep_of_isSeriesRep_associatedSeries_of_mulVec_zero hq hL.isSeriesRep hz
  exact ⟨hreg, fun L' hL' ↦ hL.dim_le L' hL'.isSeriesRep_associatedSeries⟩

/-- Relational form of minimality preservation: if `L₀` is a linear representation of a `q`-regular
sequence `y` (`2 ≤ q`) over a field `K`, `x` is the recognisable series represented by `L₀`, and
`L` is a minimal linear representation of `x`, then `L` is a minimal linear representation of `y`.
-/
theorem isMinimalRegularRep_of_isRegularRep_of_isSeriesRep_of_isMinimalSeriesRep {q : ℕ}
    (hq : 2 ≤ q) {K : Type*} [Field K] {y : ℕ → K} {x : List (Fin q) → K}
    {L₀ L : LinearRepresentation (Fin q) K} (hL₀y : L₀.IsRegularRep y)
    (hL₀x : L₀.IsSeriesRep x) (hL : L.IsMinimalSeriesRep x) :
    L.IsMinimalRegularRep y := by
  have hx : x = associatedSeries q y := eq_associatedSeries_of_isRegularRep_of_isSeriesRep hL₀y hL₀x
  exact isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries hq (hx ▸ hL)

/-- For `2 ≤ q` over a field `K`, a sequence `y : ℕ → K` is `q`-regular if and only if its
associated word series `associatedSeries q y` is recognisable. -/
theorem isRegularSequence_iff_isRecognisableSeries_associatedSeries {q : ℕ} (hq : 2 ≤ q)
    {K : Type*} [Field K] {y : ℕ → K} :
    IsRegularSequence q y ↔ IsRecognisableSeries (associatedSeries q y) := by
  constructor
  · exact IsRegularSequence.isRecognisableSeries_associatedSeries
  · intro hx
    obtain ⟨L, hL⟩ := exists_isMinimalSeriesRep_of_isRecognisableSeries hx
    exact (isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries hq hL).isRegularSequence

end MinimalityTheorem

/-! ### Counterexample for improper representations and minimal binary witness -/

section Examples

private lemma span_two_eq_top_of_mem {K : Type*} [CommSemiring K]
    {W : Submodule K (Fin 2 → K)} {e₀ e₁ : Fin 2 → K} (he₀ : e₀ ∈ W) (he₁ : e₁ ∈ W)
    (hcomb : ∀ v : Fin 2 → K, ∃ c₀ c₁ : K, c₀ • e₀ + c₁ • e₁ = v) :
    W = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨c₀, c₁, hv⟩ := hcomb v
  rw [← hv]
  exact W.add_mem (W.smul_mem c₀ he₀) (W.smul_mem c₁ he₁)

/-- Improper $2$-dimensional binary linear representation over `ℂ` with `row = ![1, 0]`,
`matrix 0 = [[1, 1], [0, 0]]`, `matrix 1 = [[1, 0], [0, 0]]`, and `col = ![0, 1]`. -/
def improperRep : LinearRepresentation (Fin 2) ℂ where
  dim := 2
  row := ![1, 0]
  matrix := fun a ↦
    if a = 0 then
      Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 1 else 0
    else
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
  col := ![0, 1]

/-- Recognisable binary word series over `ℂ` induced by `improperRep`. -/
def improperSeries : List (Fin 2) → ℂ :=
  improperRep.eval

/-- Definitional unfolding of `improperSeries`. -/
theorem improperSeries_def : improperSeries = improperRep.eval :=
  rfl

@[simp, grind =]
theorem improperSeries_apply (b : List (Fin 2)) :
    improperSeries b = improperRep.eval b :=
  rfl

private abbrev improperMat (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then
    Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 1 else 0
  else
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0

private lemma improperMat_mulVec_one :
    improperMat 1 *ᵥ (![0, 1] : Fin 2 → ℂ) = 0 := by
  ext i
  fin_cases i <;> simp [improperMat, Matrix.mulVec, dotProduct]

private lemma improperMat_mulVec_zero_eq :
    improperMat 0 *ᵥ (![0, 1] : Fin 2 → ℂ) = ![1, 0] := by
  ext i
  fin_cases i <;> simp [improperMat, Matrix.mulVec, dotProduct]

private lemma wordMatrix_improperMat_mulVec_e0 (b : List (Fin 2)) :
    wordMatrix improperMat b *ᵥ (![1, 0] : Fin 2 → ℂ) = ![1, 0] := by
  induction b with
  | nil => rw [wordMatrix_nil, Matrix.one_mulVec]
  | cons a b ih =>
    rw [wordMatrix_cons, ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases a <;> fin_cases i <;>
      simp [improperMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `improperSeries` evaluates to `0` on the empty word `[]`. -/
theorem improperSeries_nil : improperSeries [] = 0 := by
  rw [improperSeries_apply, LinearRepresentation.eval_nil]
  change (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (![0, 1] : Fin 2 → ℂ) = 0
  simp [dotProduct, Fin.sum_univ_two]

/-- `improperSeries` vanishes on every binary word ending in the digit `1`. -/
theorem improperSeries_append_one (b : List (Fin 2)) :
    improperSeries (b ++ [1]) = 0 := by
  rw [improperSeries_apply, LinearRepresentation.eval_eq_dotProduct_mulVec]
  change (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (wordMatrix improperMat (b ++ [1]) *ᵥ (![0, 1] : Fin 2 → ℂ)) = 0
  rw [wordMatrix_append, wordMatrix_singleton, ← Matrix.mulVec_mulVec, improperMat_mulVec_one,
    Matrix.mulVec_zero, dotProduct_zero]

/-- `improperSeries` evaluates to `1` on every binary word ending in the digit `0`. -/
theorem improperSeries_append_zero (b : List (Fin 2)) :
    improperSeries (b ++ [0]) = 1 := by
  rw [improperSeries_apply, LinearRepresentation.eval_eq_dotProduct_mulVec]
  change (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (wordMatrix improperMat (b ++ [0]) *ᵥ (![0, 1] : Fin 2 → ℂ)) = 1
  rw [wordMatrix_append, wordMatrix_singleton, ← Matrix.mulVec_mulVec, improperMat_mulVec_zero_eq,
    wordMatrix_improperMat_mulVec_e0]
  simp [dotProduct, Fin.sum_univ_two]

private lemma fin_two_eq_zero_or_eq_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- `improperSeries b = 0` if and only if `[0]` is not a suffix of `b`, i.e., `b` has no trailing
zeros. -/
theorem improperSeries_eq_zero_iff (b : List (Fin 2)) :
    improperSeries b = 0 ↔ ¬ [(0 : Fin 2)] <:+ b := by
  rcases eq_or_ne b [] with rfl | hb
  · rw [improperSeries_nil]
    simp
  · rw [← List.dropLast_append_getLast hb]
    rcases fin_two_eq_zero_or_eq_one (b.getLast hb) with ha | ha
    · rw [ha, improperSeries_append_zero]
      have hsuf : [(0 : Fin 2)] <:+ b.dropLast ++ [0] := ⟨b.dropLast, rfl⟩
      simp [hsuf]
    · rw [ha, improperSeries_append_one]
      simp

/-- `improperSeries b = 1` if and only if `[0]` is a suffix of `b`. -/
theorem improperSeries_eq_one_iff (b : List (Fin 2)) :
    improperSeries b = 1 ↔ [(0 : Fin 2)] <:+ b := by
  rcases eq_or_ne b [] with rfl | hb
  · rw [improperSeries_nil]
    simp
  · rw [← List.dropLast_append_getLast hb]
    rcases fin_two_eq_zero_or_eq_one (b.getLast hb) with ha | ha
    · rw [ha, improperSeries_append_zero]
      have hsuf : [(0 : Fin 2)] <:+ b.dropLast ++ [0] := ⟨b.dropLast, rfl⟩
      simp [hsuf]
    · rw [ha, improperSeries_append_one]
      simp

/-- `improperSeries` is not compatible with regular sequences. -/
theorem not_isCompatibleSeries_improperSeries : ¬ IsCompatibleSeries improperSeries := by
  intro hcompat
  have h01 : improperSeries ([] ++ [0]) = improperSeries [] :=
    (isCompatibleSeries_iff improperSeries).mp hcompat []
  rw [improperSeries_append_zero, improperSeries_nil] at h01
  exact one_ne_zero h01

/-- `improperRep` violates the zero-digit right-eigenvector condition `M(0) w = w`. -/
theorem improperRep_mulVec_zero_ne :
    improperRep.matrix 0 *ᵥ improperRep.col ≠ improperRep.col := by
  change improperMat 0 *ᵥ (![0, 1] : Fin 2 → ℂ) ≠ (![0, 1] : Fin 2 → ℂ)
  intro h
  have h0 : (improperMat 0 *ᵥ (![0, 1] : Fin 2 → ℂ)) 0 = (![0, 1] : Fin 2 → ℂ) 0 := congrFun h 0
  rw [improperMat_mulVec_zero_eq] at h0
  exact one_ne_zero h0

/-- `improperRep` is not a linear representation of any $2$-regular sequence `y : ℕ → ℂ`. -/
theorem not_isRegularRep_improperRep (y : ℕ → ℂ) :
    ¬ improperRep.IsRegularRep y :=
  fun h ↦ improperRep_mulVec_zero_ne h.mulVec_zero_col

/-- Evaluating `improperRep` along standard binary expansions `qaryExpansion 2 n` yields the
identically zero sequence. -/
theorem improperRep_eval_qaryExpansion (n : ℕ) :
    improperRep.eval (qaryExpansion 2 n) = 0 := by
  rw [← improperSeries_apply, improperSeries_eq_zero_iff]
  exact not_zero_suffix_qaryExpansion (by decide) n

/-- `improperSeries` is not the identically zero word series. -/
theorem improperSeries_ne_zero : improperSeries ≠ 0 := by
  intro h
  have h0 : improperSeries ([] ++ [0]) = 0 := congrFun h [0]
  rw [improperSeries_append_zero] at h0
  exact one_ne_zero h0

/-- `improperRep` is a minimal $2$-dimensional linear representation of `improperSeries`. -/
theorem isMinimalSeriesRep_improperRep :
    improperRep.IsMinimalSeriesRep improperSeries := by
  rw [isMinimalSeriesRep_iff_rowSpan_eq_top_and_colSpan_eq_top]
  refine ⟨(LinearRepresentation.isSeriesRep_iff improperRep improperSeries).mpr (fun _ ↦ rfl),
    ?_, ?_⟩
  · rw [LinearRepresentation.rowSpan_def]
    change Submodule.span ℂ
      (Set.range fun b : List (Fin 2) ↦ (![1, 0] : Fin 2 → ℂ) ᵥ* wordMatrix improperMat b) = ⊤
    refine span_two_eq_top_of_mem (e₀ := ![1, 0]) (e₁ := ![1, 1]) ?_ ?_ (fun v ↦ ?_)
    · refine Submodule.subset_span ⟨[], ?_⟩
      dsimp only
      rw [wordMatrix_nil, Matrix.vecMul_one]
    · refine Submodule.subset_span ⟨[0], ?_⟩
      ext i
      fin_cases i <;> simp [improperMat, Matrix.vecMul, dotProduct]
    · refine ⟨v 0 - v 1, v 1, ?_⟩
      ext i
      fin_cases i <;> simp [sub_add_cancel]
  · rw [LinearRepresentation.colSpan_def]
    change Submodule.span ℂ
      (Set.range fun b : List (Fin 2) ↦ wordMatrix improperMat b *ᵥ (![0, 1] : Fin 2 → ℂ)) = ⊤
    refine span_two_eq_top_of_mem (e₀ := ![0, 1]) (e₁ := ![1, 0]) ?_ ?_ (fun v ↦ ?_)
    · refine Submodule.subset_span ⟨[], ?_⟩
      dsimp only
      rw [wordMatrix_nil, Matrix.one_mulVec]
    · refine Submodule.subset_span ⟨[0], ?_⟩
      dsimp only
      rw [wordMatrix_singleton, improperMat_mulVec_zero_eq]
    · refine ⟨v 1, v 0, ?_⟩
      ext i
      fin_cases i <;> simp

/-- Every minimal linear representation of `improperSeries` has dimension `2`. -/
theorem dim_eq_two_of_isMinimalSeriesRep_improperSeries {L : LinearRepresentation (Fin 2) ℂ}
    (hL : L.IsMinimalSeriesRep improperSeries) :
    L.dim = 2 :=
  hL.dim_eq_of_isMinimalSeriesRep isMinimalSeriesRep_improperRep

/-- No minimal linear representation of `improperSeries` has dimension `0`. -/
theorem dim_ne_zero_of_isMinimalSeriesRep_improperSeries {L : LinearRepresentation (Fin 2) ℂ}
    (hL : L.IsMinimalSeriesRep improperSeries) :
    L.dim ≠ 0 := by
  rw [dim_eq_two_of_isMinimalSeriesRep_improperSeries hL]
  decide

/-- No minimal linear representation of `improperSeries` is a minimal linear representation of the
zero $2$-regular sequence `0 : ℕ → ℂ` induced via `qaryExpansion 2`. -/
theorem not_isMinimalRegularRep_zero_of_isMinimalSeriesRep_improperSeries
    {L : LinearRepresentation (Fin 2) ℂ} (hL : L.IsMinimalSeriesRep improperSeries) :
    ¬ L.IsMinimalRegularRep (0 : ℕ → ℂ) := by
  intro hmin
  exact dim_ne_zero_of_isMinimalSeriesRep_improperSeries hL
    (hmin.dim_eq_of_isMinimalRegularRep isMinimalRegularRep_zero)

private abbrev natCastMat (r : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if r = 0 then
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  else
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then 1 else 0

/-- $2$-dimensional binary linear representation over `ℂ` with `row = ![1, 0]`,
`matrix 0 = [[2, 0], [0, 1]]`, `matrix 1 = [[2, 1], [0, 1]]`, and `col = ![0, 1]`, representing
the unbounded $2$-regular sequence `fun n : ℕ ↦ (n : ℂ)`. -/
def natCastBinaryRep : LinearRepresentation (Fin 2) ℂ where
  dim := 2
  row := ![1, 0]
  matrix := fun r ↦
    if r = 0 then
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    else
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then 1 else 0
  col := ![0, 1]

/-- `natCastBinaryRep` is a linear representation of the $2$-regular sequence
`fun n : ℕ ↦ (n : ℂ)`. -/
theorem isRegularRep_natCastBinaryRep :
    natCastBinaryRep.IsRegularRep (fun n : ℕ ↦ (n : ℂ)) := by
  rw [LinearRepresentation.isRegularRep_iff]
  change ∃ v : ℕ → Fin 2 → ℂ,
    v 0 = (![0, 1] : Fin 2 → ℂ) ∧
      (∀ n : ℕ, (n : ℂ) = (![1, 0] : Fin 2 → ℂ) ⬝ᵥ v n) ∧
      ∀ (r : Fin 2) (n : ℕ), v (2 * n + r.val) = natCastMat r *ᵥ v n
  refine ⟨fun n ↦ ![(n : ℂ), 1], ?_, fun n ↦ ?_, fun r n ↦ ?_⟩
  · ext i
    fin_cases i <;> simp
  · simp [dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases r <;> fin_cases i <;>
      simp [natCastMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `natCastBinaryRep` is a minimal linear representation of the recognisable binary series
associated to `fun n : ℕ ↦ (n : ℂ)`. -/
theorem isMinimalSeriesRep_natCastBinaryRep :
    natCastBinaryRep.IsMinimalSeriesRep (associatedSeries 2 (fun n : ℕ ↦ (n : ℂ))) := by
  rw [isMinimalSeriesRep_iff_rowSpan_eq_top_and_colSpan_eq_top]
  refine ⟨isRegularRep_natCastBinaryRep.isSeriesRep_associatedSeries, ?_, ?_⟩
  · rw [LinearRepresentation.rowSpan_def]
    change Submodule.span ℂ
      (Set.range fun b : List (Fin 2) ↦ (![1, 0] : Fin 2 → ℂ) ᵥ* wordMatrix natCastMat b) = ⊤
    refine span_two_eq_top_of_mem (e₀ := ![1, 0]) (e₁ := ![2, 1]) ?_ ?_ (fun v ↦ ?_)
    · refine Submodule.subset_span ⟨[], ?_⟩
      dsimp only
      rw [wordMatrix_nil, Matrix.vecMul_one]
    · refine Submodule.subset_span ⟨[1], ?_⟩
      ext i
      fin_cases i <;> simp [natCastMat, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · refine ⟨v 0 - 2 * v 1, v 1, ?_⟩
      ext i
      fin_cases i <;> simp
      ring
  · rw [LinearRepresentation.colSpan_def]
    change Submodule.span ℂ
      (Set.range fun b : List (Fin 2) ↦ wordMatrix natCastMat b *ᵥ (![0, 1] : Fin 2 → ℂ)) = ⊤
    refine span_two_eq_top_of_mem (e₀ := ![0, 1]) (e₁ := ![1, 1]) ?_ ?_ (fun v ↦ ?_)
    · refine Submodule.subset_span ⟨[], ?_⟩
      dsimp only
      rw [wordMatrix_nil, Matrix.one_mulVec]
    · refine Submodule.subset_span ⟨[1], ?_⟩
      ext i
      fin_cases i <;> simp [natCastMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨v 1 - v 0, v 0, ?_⟩
      ext i
      fin_cases i <;> simp

/-- `natCastBinaryRep` is a minimal linear representation of the $2$-regular sequence
`fun n : ℕ ↦ (n : ℂ)`. -/
theorem isMinimalRegularRep_natCastBinaryRep :
    natCastBinaryRep.IsMinimalRegularRep (fun n : ℕ ↦ (n : ℂ)) :=
  isMinimalRegularRep_of_isMinimalSeriesRep_associatedSeries (q := 2) (by decide)
    isMinimalSeriesRep_natCastBinaryRep

end Examples

end Papers.arxiv_2201_13446
