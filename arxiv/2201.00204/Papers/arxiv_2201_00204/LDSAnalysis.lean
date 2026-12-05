module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goldwyn Millar, Michel Kulhandjian,
   Ayse Alaca, Saban Alaca, Claude D'Amours, Halim Yanikomeroglu, "Low-Density Spreading
   Design Based on an Algebraic Scheme for NOMA Systems", arXiv:2201.00204 (v1),
   https://arxiv.org/abs/2201.00204. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_00204.Quadrics
public import Papers.arxiv_2201_00204.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage-1 Algebraic LDS Matrix Construction and Cross-Correlation Analysis

This module formalizes the general Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ algebraic
low-density spreading (LDS) matrix construction from Section V.A (line 802) and the
cross-correlation and sparsity analysis from Section V.B ("Analysis", lines 844–850) of Millar,
Kulhandjian, A. Alaca, S. Alaca, D'Amours, and Yanikomeroglu, *Low-Density Spreading Design Based
on an Algebraic Scheme for NOMA Systems* (`arXiv:2201.00204v1`):

1. **General and Canonical Stage-1 Signed and Normalized LDS Code Matrices** (Section V.A,
   line 802; Section V.B, lines 846–850):
   - `lineQuadricInterSet`, `IsStageOneSignedMatrix`, `isSecantNegatedEntry`,
     `stageOneSignedMatrix`, `isStageOneSignedMatrix_stageOneSignedMatrix`,
     `stageOneLDSMatrixOfSigned`, and `stageOneLDSMatrix`: adjoining $\mathbf{g}_Q$ (column
     `none`) to $\mathbf{B}$ (columns `some j`) and negating one of the two intersection entries in
     every 2-secant line column, then normalizing columns by $1 / \sqrt{q + 1}$.
   - Unit column normalization (`IsColumnNormalized`), $(q + 1)$-sparse scaled ternary structure
     (`IsScaledTernaryMatrix`), support size $q + 1$, sparsity $(q + 1)/(q^2 + q + 1)$, and
     strictly decreasing sparsity in $q$.

2. **Pairwise Cross-Correlations and Alphabet-Optimal Maximum Cross-Correlation $1/(q + 1)$**
   (Section V.B, line 850):
   - Line-line cross-correlations equal $\pm 1/(q + 1)$; quadric-line cross-correlations equal $0$
     on 0-secants and 2-secants and $1/(q + 1)$ on 1-secants; $c_{\max}(\mathbf{C}) = 1/(q + 1)$,
     achieving the optimal lower bound among overloaded $(q + 1)$-sparse scaled ternary matrices.

The companion module `Papers.arxiv_2201_00204.LDSAnalysisMetrics` builds on these results to
establish the Total Squared Correlation (TSC) formulas, Welch bound, asymptotic limits, pairwise
Hamming and Euclidean distance classification, minimum column Euclidean distance, concrete
$7 \times 8$ Stage-1 matrix bridge, and end-to-end Singer + Arasu specializations.
-/

@[expose] public section

namespace Papers.arxiv_2201_00204

open scoped BigOperators Matrix Finset

/-! ### Section V.A & V.B: Stage-1 Signed and Normalized LDS Code Matrix Construction -/

/-- The finite set of intersection points between line $j$ and quadric point set $Q$ under
incidence matrix $\mathbf{B}$ (Section IV.C, line 761; Section V.A, line 802). -/
def lineQuadricInterSet {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (j : ZMod n) : Finset (ZMod n) :=
  Q.filter (fun i ↦ B i j = 1)

/-- Unfolding lemma for `lineQuadricInterSet`. -/
theorem lineQuadricInterSet_def {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (j : ZMod n) :
    lineQuadricInterSet B Q j = Q.filter (fun i ↦ B i j = 1) := rfl

/-- Membership characterization for `lineQuadricInterSet`. -/
@[simp, grind =] theorem mem_lineQuadricInterSet_iff {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (j i : ZMod n) :
    i ∈ lineQuadricInterSet B Q j ↔ i ∈ Q ∧ B i j = 1 :=
  Finset.mem_filter

/-- For any $\{0, 1\}$-matrix $\mathbf{B}$, `#(lineQuadricInterSet B Q j)` equals
`lineQuadricInterSize B Q j`. -/
theorem card_lineQuadricInterSet_eq_lineQuadricInterSize {n : ℕ}
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) (j : ZMod n) :
    #(lineQuadricInterSet B Q j) = lineQuadricInterSize B Q j := by
  rw [lineQuadricInterSet, lineQuadricInterSize_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases h01 i j with h | h <;> simp [h]

/-- Size identity $n = q^2 + q + 1$ extracted from `IsProjectiveOval q B Q`. -/
theorem IsProjectiveOval.size_eq {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    n = q ^ 2 + q + 1 :=
  (isProjectivePlaneIncidenceMatrix_iff.mp hQ.1).1

/-- $\{0, 1\}$-entry property extracted from `IsProjectiveOval q B Q`. -/
theorem IsProjectiveOval.entries_zero_or_one {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1 :=
  (isProjectivePlaneIncidenceMatrix_iff.mp hQ.1).2.1

/-- Column-sum identity $\sum_i B_{i,j} = q + 1$ extracted from `IsProjectiveOval q B Q`. -/
theorem IsProjectiveOval.col_sum {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    ∀ j : ZMod n, (∑ i : ZMod n, B i j) = q + 1 :=
  (isProjectivePlaneIncidenceMatrix_iff.mp hQ.1).2.2.1

/-- Distinct-column inner-product identity extracted from `IsProjectiveOval q B Q`. -/
theorem IsProjectiveOval.col_dot_eq_one {n q : ℕ} [NeZero n] {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    ∀ j₁ j₂ : ZMod n, j₁ ≠ j₂ → (∑ i : ZMod n, B i j₁ * B i j₂) = 1 :=
  (isProjectivePlaneIncidenceMatrix_iff.mp hQ.1).2.2.2.2.1

/-- For a projective oval `hQ : IsProjectiveOval q B Q`, `#(lineQuadricInterSet B Q j)` equals
`lineQuadricInterSize B Q j`. -/
theorem IsProjectiveOval.card_lineQuadricInterSet {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (j : ZMod n) :
    #(lineQuadricInterSet B Q j) = lineQuadricInterSize B Q j :=
  card_lineQuadricInterSet_eq_lineQuadricInterSize hQ.entries_zero_or_one Q j

/-- Predicate characterizing any valid Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ signed integer
spreading matrix $\mathbf{M}$ obtained from incidence matrix $\mathbf{B}$ and quadric $Q$
(Section V.A, line 802): column `none` equals $\mathbf{g}_Q$, non-incident entries of column
`some j` vanish, incident entries outside $Q$ equal $+1$, all incident entries on non-2-secant
lines equal $+1$, and on every 2-secant line (`lineQuadricInterSize B Q j = 2`) one of the two
intersection points with $Q$ is negated to $-1$ while the other remains $+1$. -/
def IsStageOneSignedMatrix {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) : Prop :=
  (∀ i : ZMod n, M i none = (quadricIncidenceVec Q i : ℤ)) ∧
    ∀ j : ZMod n,
      (∀ i : ZMod n,
        (B i j = 0 → M i (some j) = 0) ∧
        (B i j ≠ 0 → i ∉ Q → M i (some j) = 1)) ∧
      (lineQuadricInterSize B Q j ≠ 2 → ∀ i ∈ lineQuadricInterSet B Q j, M i (some j) = 1) ∧
      (lineQuadricInterSize B Q j = 2 →
        ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ lineQuadricInterSet B Q j = {i₁, i₂} ∧
          M i₁ (some j) = -1 ∧ M i₂ (some j) = 1)

/-- Unfolding lemma for `IsStageOneSignedMatrix`. -/
theorem isStageOneSignedMatrix_def {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) :
    IsStageOneSignedMatrix B Q M =
      ((∀ i : ZMod n, M i none = (quadricIncidenceVec Q i : ℤ)) ∧
        ∀ j : ZMod n,
          (∀ i : ZMod n,
            (B i j = 0 → M i (some j) = 0) ∧
            (B i j ≠ 0 → i ∉ Q → M i (some j) = 1)) ∧
          (lineQuadricInterSize B Q j ≠ 2 → ∀ i ∈ lineQuadricInterSet B Q j, M i (some j) = 1) ∧
          (lineQuadricInterSize B Q j = 2 →
            ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ lineQuadricInterSet B Q j = {i₁, i₂} ∧
              M i₁ (some j) = -1 ∧ M i₂ (some j) = 1)) := rfl

/-- Characterization of `IsStageOneSignedMatrix`. -/
@[simp, grind =] theorem isStageOneSignedMatrix_iff {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) :
    IsStageOneSignedMatrix B Q M ↔
      (∀ i : ZMod n, M i none = (quadricIncidenceVec Q i : ℤ)) ∧
        ∀ j : ZMod n,
          (∀ i : ZMod n,
            (B i j = 0 → M i (some j) = 0) ∧
            (B i j ≠ 0 → i ∉ Q → M i (some j) = 1)) ∧
          (lineQuadricInterSize B Q j ≠ 2 → ∀ i ∈ lineQuadricInterSet B Q j, M i (some j) = 1) ∧
          (lineQuadricInterSize B Q j = 2 →
            ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ lineQuadricInterSet B Q j = {i₁, i₂} ∧
              M i₁ (some j) = -1 ∧ M i₂ (some j) = 1) := Iff.rfl

/-- Canonical secant-line negation predicate for Stage 1 (Section V.A, line 802): on a 2-secant
line $j$, `isSecantNegatedEntry B Q i j` holds for the unique intersection point $i \in Q$ on
line $j$ having minimum `ZMod.val`. -/
def isSecantNegatedEntry {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (i j : ZMod n) : Bool :=
  decide (lineQuadricInterSize B Q j = 2 ∧ i ∈ lineQuadricInterSet B Q j ∧
    ∀ i' ∈ lineQuadricInterSet B Q j, i.val ≤ i'.val)

/-- Unfolding lemma for `isSecantNegatedEntry`. -/
theorem isSecantNegatedEntry_def {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n))
    (i j : ZMod n) :
    isSecantNegatedEntry B Q i j =
      decide (lineQuadricInterSize B Q j = 2 ∧ i ∈ lineQuadricInterSet B Q j ∧
        ∀ i' ∈ lineQuadricInterSet B Q j, i.val ≤ i'.val) := rfl

/-- Characterization of `isSecantNegatedEntry B Q i j = true`. -/
@[simp, grind =] theorem isSecantNegatedEntry_eq_true_iff {n : ℕ}
    (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) (i j : ZMod n) :
    isSecantNegatedEntry B Q i j = true ↔
      lineQuadricInterSize B Q j = 2 ∧ i ∈ lineQuadricInterSet B Q j ∧
        ∀ i' ∈ lineQuadricInterSet B Q j, i.val ≤ i'.val := by
  simp [isSecantNegatedEntry]

/-- When `lineQuadricInterSize B Q j ≠ 2`, no entry in column `j` is negated. -/
theorem isSecantNegatedEntry_eq_false_of_ne_two {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) {j : ZMod n} (hj : lineQuadricInterSize B Q j ≠ 2) :
    isSecantNegatedEntry B Q i j = false := by
  rw [Bool.eq_false_iff, ne_eq, isSecantNegatedEntry_eq_true_iff]
  rintro ⟨h2, _, _⟩
  exact hj h2

/-- On any 2-secant line (`lineQuadricInterSize B Q j = 2`) of a $\{0, 1\}$-matrix $\mathbf{B}$,
`lineQuadricInterSet B Q j` consists of two distinct points $i_1 \ne i_2$ with
`isSecantNegatedEntry` equal to `true` at $i_1$ and `false` at $i_2$. -/
theorem exists_pair_of_lineQuadricInterSize_eq_two {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) {j : ZMod n}
    (hj : lineQuadricInterSize B Q j = 2) :
    ∃ i₁ i₂ : ZMod n, i₁ ≠ i₂ ∧ lineQuadricInterSet B Q j = {i₁, i₂} ∧
      isSecantNegatedEntry B Q i₁ j = true ∧ isSecantNegatedEntry B Q i₂ j = false := by
  have hcard : #(lineQuadricInterSet B Q j) = 2 := by
    rw [card_lineQuadricInterSet_eq_lineQuadricInterSize h01, hj]
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hset⟩
  have hval_ne : a.val ≠ b.val := fun h ↦ hab (ZMod.val_injective n h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨a, b, hab, hset, ?_, ?_⟩
    · rw [isSecantNegatedEntry_eq_true_iff]
      refine ⟨hj, by simp [hset], fun i' hi' ↦ ?_⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl; · exact le_rfl
      · exact le_of_lt hlt
    · rw [Bool.eq_false_iff, ne_eq, isSecantNegatedEntry_eq_true_iff]
      rintro ⟨_, _, hle⟩
      exact not_lt_of_ge (hle a (by simp [hset])) hlt
  · refine ⟨b, a, hab.symm, by rw [hset, Finset.pair_comm], ?_, ?_⟩
    · rw [isSecantNegatedEntry_eq_true_iff]
      refine ⟨hj, by simp [hset], fun i' hi' ↦ ?_⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl; · exact le_of_lt hgt
      · exact le_rfl
    · rw [Bool.eq_false_iff, ne_eq, isSecantNegatedEntry_eq_true_iff]
      rintro ⟨_, _, hle⟩
      exact not_lt_of_ge (hle b (by simp [hset])) hgt

/-- The canonical Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ signed integer spreading matrix
obtained by adjoining $\mathbf{g}_Q$ (column `none`) to $\mathbf{B}$ (columns `some j`) and
negating the minimum-index intersection entry in each 2-secant line column (Section V.A,
line 802). -/
def stageOneSignedMatrix {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) :
    Matrix (ZMod n) (Option (ZMod n)) ℤ :=
  Matrix.of fun i k ↦
    match k with
    | some j =>
      if B i j = 0 then 0
      else if isSecantNegatedEntry B Q i j then -1 else 1
    | none => (quadricIncidenceVec Q i : ℤ)

/-- Unfolding lemma for `stageOneSignedMatrix`. -/
theorem stageOneSignedMatrix_def {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) :
    stageOneSignedMatrix B Q =
      Matrix.of fun i k ↦
        match k with
        | some j =>
          if B i j = 0 then 0
          else if isSecantNegatedEntry B Q i j then -1 else 1
        | none => (quadricIncidenceVec Q i : ℤ) := rfl

/-- Evaluation of `stageOneSignedMatrix` at a line column `some j`. -/
@[simp, grind =] theorem stageOneSignedMatrix_some {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i j : ZMod n) :
    stageOneSignedMatrix B Q i (some j) =
      if B i j = 0 then 0
      else if isSecantNegatedEntry B Q i j then -1 else 1 := rfl

/-- Evaluation of `stageOneSignedMatrix` at the adjoined quadric column `none`. -/
@[simp, grind =] theorem stageOneSignedMatrix_none {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) :
    stageOneSignedMatrix B Q i none = (quadricIncidenceVec Q i : ℤ) := rfl

/-- The canonical Stage-1 signed matrix `stageOneSignedMatrix B Q` satisfies
`IsStageOneSignedMatrix B Q` for every $\{0, 1\}$-matrix $\mathbf{B}$. -/
theorem isStageOneSignedMatrix_stageOneSignedMatrix {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) :
    IsStageOneSignedMatrix B Q (stageOneSignedMatrix B Q) := by
  refine ⟨fun _ ↦ rfl, fun j ↦ ⟨fun i ↦ ⟨fun h0 ↦ by simp [h0], fun hne hiQ ↦ ?_⟩, ?_, ?_⟩⟩
  · have hfalse : isSecantNegatedEntry B Q i j = false := by
      rw [Bool.eq_false_iff, ne_eq, isSecantNegatedEntry_eq_true_iff, mem_lineQuadricInterSet_iff]
      rintro ⟨_, ⟨hiQ', _⟩, _⟩
      exact hiQ hiQ'
    simp [hne, hfalse]
  · intro hne2 i hi
    rw [mem_lineQuadricInterSet_iff] at hi
    simp [hi.2, isSecantNegatedEntry_eq_false_of_ne_two B Q i hne2]
  · intro hj2
    rcases exists_pair_of_lineQuadricInterSize_eq_two h01 hj2 with
      ⟨i₁, i₂, h12, hset, hn1, hn2⟩
    have h1mem : i₁ ∈ lineQuadricInterSet B Q j := by simp [hset]
    have h2mem : i₂ ∈ lineQuadricInterSet B Q j := by simp [hset]
    rw [mem_lineQuadricInterSet_iff] at h1mem h2mem
    exact ⟨i₁, i₂, h12, hset, by simp [h1mem.2, hn1], by simp [h2mem.2, hn2]⟩

/-- For any valid Stage-1 signed matrix `M` over a $\{0, 1\}$-matrix $\mathbf{B}$, every entry
belongs to `{-1, 0, 1}`. -/
theorem IsStageOneSignedMatrix.entries_mem {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (i : ZMod n) (k : Option (ZMod n)) :
    M i k ∈ ({-1, 0, 1} : Finset ℤ) := by
  cases k with
  | none =>
    rw [hM.1 i, quadricIncidenceVec_apply]
    split_ifs <;> decide
  | some j =>
    rcases h01 i j with h0 | h1
    · rw [((hM.2 j).1 i).1 h0]; decide
    · by_cases hiQ : i ∈ Q
      · have hinter : i ∈ lineQuadricInterSet B Q j :=
          (mem_lineQuadricInterSet_iff B Q j i).2 ⟨hiQ, h1⟩
        by_cases h2 : lineQuadricInterSize B Q j = 2
        · rcases (hM.2 j).2.2 h2 with ⟨i₁, i₂, _, hset, hm1, hm2⟩
          rw [hset, Finset.mem_insert, Finset.mem_singleton] at hinter
          rcases hinter with rfl | rfl
          · rw [hm1]; decide
          · rw [hm2]; decide
        · rw [(hM.2 j).2.1 h2 i hinter]; decide
      · rw [((hM.2 j).1 i).2 (by omega) hiQ]; decide

/-- Every entry of `stageOneSignedMatrix B Q` belongs to `{-1, 0, 1}`. -/
theorem stageOneSignedMatrix_entries_mem {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) (k : Option (ZMod n)) :
    stageOneSignedMatrix B Q i k ∈ ({-1, 0, 1} : Finset ℤ) := by
  cases k with
  | none =>
    simp only [stageOneSignedMatrix_none, quadricIncidenceVec_apply]
    split_ifs <;> decide
  | some j =>
    simp only [stageOneSignedMatrix_some]
    split_ifs <;> decide

/-- For any valid Stage-1 signed matrix `M` over a $\{0, 1\}$-matrix $\mathbf{B}$, taking the
absolute value of column `some j` recovers `(B i j : ℤ)`. -/
theorem IsStageOneSignedMatrix.abs_some {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (i j : ZMod n) :
    |M i (some j)| = (B i j : ℤ) := by
  rcases h01 i j with h0 | h1
  · rw [((hM.2 j).1 i).1 h0, h0]; simp
  · have hmem := hM.entries_mem h01 i (some j)
    have hne0 : M i (some j) ≠ 0 := by
      by_cases hiQ : i ∈ Q
      · have hinter : i ∈ lineQuadricInterSet B Q j :=
          (mem_lineQuadricInterSet_iff B Q j i).2 ⟨hiQ, h1⟩
        by_cases h2 : lineQuadricInterSize B Q j = 2
        · rcases (hM.2 j).2.2 h2 with ⟨i₁, i₂, _, hset, hm1, hm2⟩
          rw [hset, Finset.mem_insert, Finset.mem_singleton] at hinter
          rcases hinter with rfl | rfl <;> simp [hm1, hm2]
        · simp [(hM.2 j).2.1 h2 i hinter]
      · simp [((hM.2 j).1 i).2 (by omega) hiQ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm | hm | hm
    · rw [hm, h1]; norm_num
    · exact (hne0 hm).elim
    · rw [hm, h1]; norm_num

/-- For any $\{0, 1\}$-matrix $\mathbf{B}$, taking the absolute value of column `some j` of
`stageOneSignedMatrix B Q` recovers `(B i j : ℤ)`. -/
theorem abs_stageOneSignedMatrix_some {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) (Q : Finset (ZMod n)) (i j : ZMod n) :
    |stageOneSignedMatrix B Q i (some j)| = (B i j : ℤ) := by
  rcases h01 i j with h0 | h1
  · simp [h0]
  · simp only [stageOneSignedMatrix_some, h1, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num

/-- For any valid Stage-1 signed matrix `M` over a $\{0, 1\}$-matrix $\mathbf{B}$, squaring
column `some j` recovers `(B i j : ℤ)`. -/
theorem IsStageOneSignedMatrix.sq_some {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (i j : ZMod n) :
    (M i (some j)) ^ 2 = (B i j : ℤ) := by
  rw [← sq_abs, hM.abs_some h01]
  rcases h01 i j with h | h <;> simp [h]

/-- For any $\{0, 1\}$-matrix $\mathbf{B}$, squaring column `some j` of `stageOneSignedMatrix B Q`
recovers `(B i j : ℤ)`. -/
theorem sq_stageOneSignedMatrix_some {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) (Q : Finset (ZMod n)) (i j : ZMod n) :
    (stageOneSignedMatrix B Q i (some j)) ^ 2 = (B i j : ℤ) := by
  rw [← sq_abs, abs_stageOneSignedMatrix_some h01]
  rcases h01 i j with h | h <;> simp [h]

/-- Squaring the quadric column `none` of any valid Stage-1 signed matrix recovers
`(quadricIncidenceVec Q i : ℤ)`. -/
theorem IsStageOneSignedMatrix.sq_none {n : ℕ} {B : Matrix (ZMod n) (ZMod n) ℕ}
    {Q : Finset (ZMod n)} {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (i : ZMod n) :
    (M i none) ^ 2 = (quadricIncidenceVec Q i : ℤ) := by
  rw [hM.1 i, quadricIncidenceVec_apply]
  split_ifs <;> norm_num

/-- Squaring the quadric column `none` of `stageOneSignedMatrix B Q` recovers
`(quadricIncidenceVec Q i : ℤ)`. -/
theorem sq_stageOneSignedMatrix_none {n : ℕ} (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) :
    (stageOneSignedMatrix B Q i none) ^ 2 = (quadricIncidenceVec Q i : ℤ) := by
  simp only [stageOneSignedMatrix_none, quadricIncidenceVec_apply]
  split_ifs <;> norm_num

/-- For any projective oval `hQ : IsProjectiveOval q B Q`, every column of any valid Stage-1
signed matrix `M` has squared Euclidean norm $q + 1$. -/
theorem IsStageOneSignedMatrix.sum_sq_col {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    (k : Option (ZMod n)) :
    (∑ i : ZMod n, (M i k) ^ 2) = (q + 1 : ℤ) := by
  cases k with
  | some j =>
    simp_rw [hM.sq_some hQ.entries_zero_or_one]
    exact_mod_cast hQ.col_sum j
  | none =>
    simp_rw [hM.sq_none]
    have hsum : (∑ i : ZMod n, (quadricIncidenceVec Q i : ℤ)) = (#Q : ℤ) := by
      simp [quadricIncidenceVec_apply]
    rw [hsum, hQ.2.1]
    push_cast
    rfl

/-- For any projective oval `hQ : IsProjectiveOval q B Q`, every column of
`stageOneSignedMatrix B Q` has squared Euclidean norm $q + 1$. -/
theorem sum_sq_stageOneSignedMatrix_col {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (k : Option (ZMod n)) :
    (∑ i : ZMod n, (stageOneSignedMatrix B Q i k) ^ 2) = (q + 1 : ℤ) :=
  (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q).sum_sq_col hQ k

/-- The Stage-1 normalized real LDS code matrix $\mathbf{C} = \frac{1}{\sqrt{q+1}} \mathbf{M}$
associated to any integer signed matrix $\mathbf{M}$ (Section V.A, line 802; Section V.B,
lines 846–850). -/
noncomputable def stageOneLDSMatrixOfSigned {n : ℕ} (q : ℕ)
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) :
    Matrix (ZMod n) (Option (ZMod n)) ℝ :=
  (1 / Real.sqrt ((q + 1 : ℕ) : ℝ)) • M.map (Int.cast : ℤ → ℝ)

/-- Unfolding lemma for `stageOneLDSMatrixOfSigned`. -/
theorem stageOneLDSMatrixOfSigned_def {n : ℕ} (q : ℕ)
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) :
    stageOneLDSMatrixOfSigned q M =
      (1 / Real.sqrt ((q + 1 : ℕ) : ℝ)) • M.map (Int.cast : ℤ → ℝ) := rfl

/-- Entry evaluation of `stageOneLDSMatrixOfSigned`. -/
@[simp, grind =] theorem stageOneLDSMatrixOfSigned_apply {n : ℕ} (q : ℕ)
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) (i : ZMod n) (k : Option (ZMod n)) :
    stageOneLDSMatrixOfSigned q M i k =
      (M i k : ℝ) / Real.sqrt ((q + 1 : ℕ) : ℝ) := by
  simp [stageOneLDSMatrixOfSigned, div_eq_inv_mul]

/-- The canonical Stage-1 $(q^2 + q + 1) \times (q^2 + q + 2)$ normalized real low-density
spreading (LDS) code matrix $\mathbf{C} = \frac{1}{\sqrt{q+1}} \mathbf{M}$ (Section V.A,
line 802; Section V.B, lines 846–850). -/
noncomputable def stageOneLDSMatrix {n : ℕ} (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) : Matrix (ZMod n) (Option (ZMod n)) ℝ :=
  stageOneLDSMatrixOfSigned q (stageOneSignedMatrix B Q)

/-- Unfolding lemma for `stageOneLDSMatrix`. -/
theorem stageOneLDSMatrix_def {n : ℕ} (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) :
    stageOneLDSMatrix q B Q =
      (1 / Real.sqrt ((q + 1 : ℕ) : ℝ)) • (stageOneSignedMatrix B Q).map (Int.cast : ℤ → ℝ) := rfl

/-- Entry evaluation of `stageOneLDSMatrix`. -/
@[simp, grind =] theorem stageOneLDSMatrix_apply {n : ℕ} (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) (k : Option (ZMod n)) :
    stageOneLDSMatrix q B Q i k =
      (stageOneSignedMatrix B Q i k : ℝ) / Real.sqrt ((q + 1 : ℕ) : ℝ) :=
  stageOneLDSMatrixOfSigned_apply q (stageOneSignedMatrix B Q) i k

/-- For any projective oval `hQ` and valid Stage-1 signing `hM`, `stageOneLDSMatrixOfSigned q M` is
a $(q + 1)$-sparse scaled ternary spreading matrix (Section V.B, line 850). -/
theorem isScaledTernaryMatrix_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    IsScaledTernaryMatrix (q + 1) (stageOneLDSMatrixOfSigned q M) :=
  ⟨Nat.succ_pos q, M, hM.entries_mem hQ.entries_zero_or_one, hM.sum_sq_col hQ,
    stageOneLDSMatrixOfSigned_apply q M⟩

/-- For any projective oval `hQ : IsProjectiveOval q B Q`, `stageOneLDSMatrix q B Q` is a
$(q + 1)$-sparse scaled ternary spreading matrix (Section V.B, line 850). -/
theorem isScaledTernaryMatrix_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    IsScaledTernaryMatrix (q + 1) (stageOneLDSMatrix q B Q) :=
  isScaledTernaryMatrix_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- For any projective oval `hQ` and valid Stage-1 signing `hM`, `stageOneLDSMatrixOfSigned q M`
has unit-norm columns (`IsColumnNormalized`, Section V.B, lines 850, 854). -/
theorem isColumnNormalized_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    IsColumnNormalized (stageOneLDSMatrixOfSigned q M) :=
  (isScaledTernaryMatrix_stageOneLDSMatrixOfSigned hQ hM).isColumnNormalized

/-- For any projective oval `hQ : IsProjectiveOval q B Q`, `stageOneLDSMatrix q B Q` has unit-norm
columns (`IsColumnNormalized`, Section V.B, lines 850, 854). -/
theorem isColumnNormalized_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    IsColumnNormalized (stageOneLDSMatrix q B Q) :=
  (isScaledTernaryMatrix_stageOneLDSMatrix hQ).isColumnNormalized

/-- The Stage-1 spreading matrix index pair `(ZMod n, Option (ZMod n))` is overloaded ($K = L + 1 >
L$, Section V.B, lines 846–850). -/
theorem isOverloaded_stageOneLDSMatrix (n : ℕ) [NeZero n] :
    IsOverloaded (ZMod n) (Option (ZMod n)) :=
  isOverloaded_zmod_option n

/-- For `hQ : IsProjectiveOval q B Q`, the number of rows (spreading length $L$) is
$q^2 + q + 1$. -/
theorem card_rows_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    Fintype.card (ZMod n) = q ^ 2 + q + 1 := by
  rw [ZMod.card, hQ.size_eq]

/-- For `hQ : IsProjectiveOval q B Q`, the number of columns (users $K$) is
$q^2 + q + 2$. -/
theorem card_cols_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    Fintype.card (Option (ZMod n)) = q ^ 2 + q + 2 := by
  rw [Fintype.card_option, ZMod.card, hQ.size_eq]

/-- For any valid Stage-1 signing `hM` over a $\{0, 1\}$-matrix $\mathbf{B}$, entry `(i, some j)`
of `stageOneLDSMatrixOfSigned q M` is nonzero if and only if `B i j = 1`. -/
theorem stageOneLDSMatrixOfSigned_some_ne_zero_iff {n : ℕ} (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (i j : ZMod n) :
    stageOneLDSMatrixOfSigned q M i (some j) ≠ 0 ↔ B i j = 1 := by
  have hsqrt : Real.sqrt ((q + 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [stageOneLDSMatrixOfSigned_apply, div_ne_zero_iff, and_iff_left hsqrt, Int.cast_ne_zero]
  rcases h01 i j with h0 | h1
  · simp [((hM.2 j).1 i).1 h0, h0]
  · have hm1 : M i (some j) ≠ 0 := by
      intro hm0
      have habs := hM.abs_some h01 i j
      rw [hm0, h1] at habs
      norm_num at habs
    simp [hm1, h1]

/-- For a $\{0, 1\}$-matrix $\mathbf{B}$, entry `(i, some j)` of `stageOneLDSMatrix q B Q` is
nonzero if and only if `B i j = 1`. -/
theorem stageOneLDSMatrix_some_ne_zero_iff {n : ℕ} (q : ℕ) {B : Matrix (ZMod n) (ZMod n) ℕ}
    (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1) (Q : Finset (ZMod n)) (i j : ZMod n) :
    stageOneLDSMatrix q B Q i (some j) ≠ 0 ↔ B i j = 1 := by
  have hsqrt : Real.sqrt ((q + 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [stageOneLDSMatrix_apply, div_ne_zero_iff, and_iff_left hsqrt, Int.cast_ne_zero]
  rcases h01 i j with h0 | h1
  · simp [h0]
  · simp only [stageOneSignedMatrix_some, h1, one_ne_zero, ↓reduceIte]
    split_ifs <;> decide

/-- Entry `(i, none)` of `stageOneLDSMatrixOfSigned q M` is nonzero if and only if `i ∈ Q`. -/
theorem stageOneLDSMatrixOfSigned_none_ne_zero_iff {n : ℕ} (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (i : ZMod n) :
    stageOneLDSMatrixOfSigned q M i none ≠ 0 ↔ i ∈ Q := by
  have hsqrt : Real.sqrt ((q + 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [stageOneLDSMatrixOfSigned_apply, div_ne_zero_iff, and_iff_left hsqrt, Int.cast_ne_zero,
    hM.1 i, quadricIncidenceVec_apply]
  split_ifs with h <;> simp [h]

/-- Entry `(i, none)` of `stageOneLDSMatrix q B Q` is nonzero if and only if `i ∈ Q`. -/
theorem stageOneLDSMatrix_none_ne_zero_iff {n : ℕ} (q : ℕ) (B : Matrix (ZMod n) (ZMod n) ℕ)
    (Q : Finset (ZMod n)) (i : ZMod n) :
    stageOneLDSMatrix q B Q i none ≠ 0 ↔ i ∈ Q := by
  have hsqrt : Real.sqrt ((q + 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [stageOneLDSMatrix_apply, div_ne_zero_iff, and_iff_left hsqrt, Int.cast_ne_zero,
    stageOneSignedMatrix_none, quadricIncidenceVec_apply]
  split_ifs with h <;> simp [h]

/-- The support of line column `some j` of `stageOneLDSMatrixOfSigned q M` is `{i | B i j = 1}`. -/
theorem colSupport_stageOneLDSMatrixOfSigned_some {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (j : ZMod n) :
    colSupport (stageOneLDSMatrixOfSigned q M) (some j) =
      Finset.univ.filter (fun i : ZMod n ↦ B i j = 1) := by
  ext i
  rw [mem_colSupport, stageOneLDSMatrixOfSigned_some_ne_zero_iff q hM h01]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The support of line column `some j` of `stageOneLDSMatrix q B Q` is `{i | B i j = 1}`. -/
theorem colSupport_stageOneLDSMatrix_some {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) (j : ZMod n) :
    colSupport (stageOneLDSMatrix q B Q) (some j) =
      Finset.univ.filter (fun i : ZMod n ↦ B i j = 1) :=
  colSupport_stageOneLDSMatrixOfSigned_some q
    (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q) h01 j

/-- The support of the quadric column `none` of `stageOneLDSMatrixOfSigned q M` is `Q`. -/
theorem colSupport_stageOneLDSMatrixOfSigned_none {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) :
    colSupport (stageOneLDSMatrixOfSigned q M) none = Q := by
  ext i
  rw [mem_colSupport, stageOneLDSMatrixOfSigned_none_ne_zero_iff q hM]

/-- The support of the quadric column `none` of `stageOneLDSMatrix q B Q` is `Q`. -/
theorem colSupport_stageOneLDSMatrix_none {n : ℕ} [NeZero n] (q : ℕ)
    (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) :
    colSupport (stageOneLDSMatrix q B Q) none = Q := by
  ext i
  rw [mem_colSupport, stageOneLDSMatrix_none_ne_zero_iff]

/-- **Stage-1 Column Support Weight** (Section V.B, line 850): every column of
`stageOneLDSMatrixOfSigned q M` has support size $q + 1$. -/
theorem card_colSupport_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    (k : Option (ZMod n)) :
    #(colSupport (stageOneLDSMatrixOfSigned q M) k) = q + 1 := by
  cases k with
  | some j =>
    rw [colSupport_stageOneLDSMatrixOfSigned_some q hM hQ.entries_zero_or_one, Finset.card_filter]
    have hsum : (∑ i : ZMod n, if B i j = 1 then 1 else 0) = ∑ i : ZMod n, B i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hQ.entries_zero_or_one i j with h | h <;> simp [h]
    rw [hsum, hQ.col_sum j]
  | none => rw [colSupport_stageOneLDSMatrixOfSigned_none q hM, hQ.2.1]

/-- **Stage-1 Column Support Weight** (Section V.B, line 850): every column of
`stageOneLDSMatrix q B Q` has support size $q + 1$. -/
theorem card_colSupport_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (k : Option (ZMod n)) :
    #(colSupport (stageOneLDSMatrix q B Q) k) = q + 1 :=
  card_colSupport_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) k

/-- **Stage-1 Column Sparsity Ratio** (Section V.B, line 850): every column of
`stageOneLDSMatrixOfSigned q M` has sparsity ratio $(q + 1) / (q^2 + q + 1)$. -/
theorem colSparsity_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    (k : Option (ZMod n)) :
    colSparsity (stageOneLDSMatrixOfSigned q M) k = (q + 1 : ℝ) / (q ^ 2 + q + 1 : ℝ) := by
  rw [colSparsity_def, card_colSupport_stageOneLDSMatrixOfSigned hQ hM,
    card_rows_stageOneLDSMatrix hQ]
  push_cast
  rfl

/-- **Stage-1 Column Sparsity Ratio** (Section V.B, line 850): every column of
`stageOneLDSMatrix q B Q` has sparsity ratio $(q + 1) / (q^2 + q + 1)$. -/
theorem colSparsity_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (k : Option (ZMod n)) :
    colSparsity (stageOneLDSMatrix q B Q) k = (q + 1 : ℝ) / (q ^ 2 + q + 1 : ℝ) :=
  colSparsity_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) k

/-- **Sparsity Monotonicity in $q$** (Section V.B, line 850): the nonzero density ratio
$(q + 1) / (q^2 + q + 1)$ is strictly decreasing in $q$. -/
theorem colSparsity_stageOne_strictAnti {q₁ q₂ : ℕ} (hq : q₁ < q₂) :
    ((q₂ + 1 : ℝ) / (q₂ ^ 2 + q₂ + 1 : ℝ)) < ((q₁ + 1 : ℝ) / (q₁ ^ 2 + q₁ + 1 : ℝ)) := by
  have hqR : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq
  have hq₁_nonneg : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
  have hden₁ : (0 : ℝ) < (q₁ ^ 2 + q₁ + 1 : ℝ) := by positivity
  have hden₂ : (0 : ℝ) < (q₂ ^ 2 + q₂ + 1 : ℝ) := by positivity
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hid :
      (q₁ + 1 : ℝ) * (q₂ ^ 2 + q₂ + 1 : ℝ) - (q₂ + 1 : ℝ) * (q₁ ^ 2 + q₁ + 1 : ℝ) =
        ((q₂ : ℝ) - (q₁ : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) + (q₂ : ℝ)) := by ring
  have hdiff : (0 : ℝ) < (q₂ : ℝ) - (q₁ : ℝ) := sub_pos.mpr hqR
  have hsum : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) + (q₂ : ℝ) := by
    have hmul : (0 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := mul_nonneg hq₁_nonneg (by linarith)
    linarith
  linarith [mul_pos hdiff hsum]

/-! ### Section V.B: Pairwise Cross-Correlations and Alphabet-Optimal Maximum Cross-Correlation -/

/-- Column cross-correlation of `stageOneLDSMatrixOfSigned q M` in terms of the integer dot
product of columns of `M`. -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned {n : ℕ} [NeZero n] (q : ℕ)
    (M : Matrix (ZMod n) (Option (ZMod n)) ℤ) (v l : Option (ZMod n)) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) v l =
      ((∑ i : ZMod n, M i v * M i l : ℤ) : ℝ) / (q + 1 : ℝ) := by
  have hq1 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ i : ZMod n,
      stageOneLDSMatrixOfSigned q M i v * stageOneLDSMatrixOfSigned q M i l =
        ((M i v * M i l : ℤ) : ℝ) * (q + 1 : ℝ)⁻¹ := fun i ↦ by
    rw [stageOneLDSMatrixOfSigned_apply, stageOneLDSMatrixOfSigned_apply, div_mul_div_comm,
      Real.mul_self_sqrt hq1, div_eq_mul_inv]
    push_cast
    rfl
  rw [colCrossCorr_def]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  push_cast
  rfl

/-- Column cross-correlation of `stageOneLDSMatrix q B Q` in terms of the integer dot product of
columns of `stageOneSignedMatrix B Q`. -/
theorem colCrossCorr_stageOneLDSMatrix {n : ℕ} [NeZero n] (q : ℕ)
    (B : Matrix (ZMod n) (ZMod n) ℕ) (Q : Finset (ZMod n)) (v l : Option (ZMod n)) :
    colCrossCorr (stageOneLDSMatrix q B Q) v l =
      ((∑ i : ZMod n,
        stageOneSignedMatrix B Q i v * stageOneSignedMatrix B Q i l : ℤ) : ℝ) /
          (q + 1 : ℝ) :=
  colCrossCorr_stageOneLDSMatrixOfSigned q (stageOneSignedMatrix B Q) v l

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$) in a projective plane
of order $q$, their integer dot product in any valid Stage-1 signed matrix `M` is $1$ or $-1$
(Section V.B, line 850). -/
theorem IsStageOneSignedMatrix.intDot_some_some_eq_one_or_neg_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    (∑ i : ZMod n, M i (some j₁) * M i (some j₂)) = 1 ∨
      (∑ i : ZMod n, M i (some j₁) * M i (some j₂)) = -1 := by
  have h01 := hQ.entries_zero_or_one
  have hcard : #(Finset.univ.filter (fun i : ZMod n ↦ B i j₁ = 1 ∧ B i j₂ = 1)) = 1 := by
    rw [Finset.card_filter]
    trans (∑ i : ZMod n, B i j₁ * B i j₂)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases h01 i j₁ with h1 | h1 <;> rcases h01 i j₂ with h2 | h2 <;> simp [h1, h2]
    · exact hQ.col_dot_eq_one j₁ j₂ hne
  rcases Finset.card_eq_one.mp hcard with ⟨i₀, hi₀_eq⟩
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : ZMod n ↦ B i j₁ = 1 ∧ B i j₂ = 1) := by
    rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  rw [Finset.mem_filter] at hi₀_mem
  have hsum_single :
      (∑ i : ZMod n, M i (some j₁) * M i (some j₂)) = M i₀ (some j₁) * M i₀ (some j₂) := by
    refine Finset.sum_eq_single i₀ (fun i _ hi_ne ↦ ?_) (fun h ↦ (h (Finset.mem_univ i₀)).elim)
    have hnot : i ∉ Finset.univ.filter (fun x : ZMod n ↦ B x j₁ = 1 ∧ B x j₂ = 1) := by
      rw [hi₀_eq, Finset.mem_singleton]; exact hi_ne
    rw [Finset.mem_filter, not_and_or, not_and_or] at hnot
    rcases hnot with h | h1 | h2
    · exact (h (Finset.mem_univ i)).elim
    · rcases h01 i j₁ with h0 | h1'; · rw [((hM.2 j₁).1 i).1 h0]; simp
      · exact (h1 h1').elim
    · rcases h01 i j₂ with h0 | h2'; · rw [((hM.2 j₂).1 i).1 h0]; simp
      · exact (h2 h2').elim
  rw [hsum_single]
  have ha1 : |M i₀ (some j₁)| = 1 := by rw [hM.abs_some h01, hi₀_mem.2.1]; rfl
  have ha2 : |M i₀ (some j₂)| = 1 := by rw [hM.abs_some h01, hi₀_mem.2.2]; rfl
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha1 with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha2 with h2 | h2 <;>
    simp [h1, h2]

/-- For any two distinct line columns `some j₁` and `some j₂` ($j_1 \ne j_2$) in a projective plane
of order $q$, their integer dot product in `stageOneSignedMatrix B Q` is $1$ or $-1$. -/
theorem intDot_stageOneSignedMatrix_some_some_eq_one_or_neg_one {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    (∑ i : ZMod n,
      stageOneSignedMatrix B Q i (some j₁) * stageOneSignedMatrix B Q i (some j₂)) = 1 ∨
    (∑ i : ZMod n,
      stageOneSignedMatrix B Q i (some j₁) * stageOneSignedMatrix B Q i (some j₂)) = -1 :=
  IsStageOneSignedMatrix.intDot_some_some_eq_one_or_neg_one hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- **Line-Line Cross-Correlation** (Section V.B, line 850): for any valid Stage-1 signing `hM`,
any two distinct line columns have cross-correlation $\pm 1 / (q + 1)$. -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_some_some_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂) = 1 / (q + 1 : ℝ) ∨
      colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂) =
        -(1 / (q + 1 : ℝ)) := by
  rw [colCrossCorr_stageOneLDSMatrixOfSigned]
  rcases hM.intDot_some_some_eq_one_or_neg_one hQ hne with h1 | hneg1
  · left; rw [h1]; push_cast; rfl
  · right; rw [hneg1]; push_cast; ring

/-- **Line-Line Cross-Correlation** (Section V.B, line 850): any two distinct line columns of
`stageOneLDSMatrix q B Q` have cross-correlation $\pm 1/(q + 1)$. -/
theorem colCrossCorr_stageOneLDSMatrix_some_some_eq {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    colCrossCorr (stageOneLDSMatrix q B Q) (some j₁) (some j₂) = 1 / (q + 1 : ℝ) ∨
      colCrossCorr (stageOneLDSMatrix q B Q) (some j₁) (some j₂) = -(1 / (q + 1 : ℝ)) :=
  colCrossCorr_stageOneLDSMatrixOfSigned_some_some_eq hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- The absolute cross-correlation between any two distinct line columns of
`stageOneLDSMatrixOfSigned q M` is $1 / (q + 1)$. -/
theorem abs_colCrossCorr_stageOneLDSMatrixOfSigned_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    |colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)| = 1 / (q + 1 : ℝ) := by
  have hpos : (0 : ℝ) ≤ 1 / (q + 1 : ℝ) := by positivity
  rcases colCrossCorr_stageOneLDSMatrixOfSigned_some_some_eq hQ hM hne with h | h
  · rw [h, abs_of_nonneg hpos]
  · rw [h, abs_neg, abs_of_nonneg hpos]

/-- The absolute cross-correlation between any two distinct line columns of
`stageOneLDSMatrix q B Q` is $1 / (q + 1)$. -/
theorem abs_colCrossCorr_stageOneLDSMatrix_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    |colCrossCorr (stageOneLDSMatrix q B Q) (some j₁) (some j₂)| = 1 / (q + 1 : ℝ) :=
  abs_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- The squared cross-correlation between any two distinct line columns of
`stageOneLDSMatrixOfSigned q M` is $1 / (q + 1)^2$. -/
theorem sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    (colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j₁) (some j₂)) ^ 2 =
      1 / (q + 1 : ℝ) ^ 2 := by
  rw [← sq_abs, abs_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ hM hne, one_div_pow]

/-- The squared cross-correlation between any two distinct line columns of
`stageOneLDSMatrix q B Q` is $1 / (q + 1)^2$ (Section V.B, line 854). -/
theorem sq_colCrossCorr_stageOneLDSMatrix_some_some {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {j₁ j₂ : ZMod n} (hne : j₁ ≠ j₂) :
    (colCrossCorr (stageOneLDSMatrix q B Q) (some j₁) (some j₂)) ^ 2 = 1 / (q + 1 : ℝ) ^ 2 :=
  sq_colCrossCorr_stageOneLDSMatrixOfSigned_some_some hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- The integer dot product between line column `some j` and quadric column `none` in any valid
Stage-1 signed matrix `M` equals the sum of entries of column `some j` over
`lineQuadricInterSet B Q j`. -/
theorem IsStageOneSignedMatrix.intDot_some_none_eq_sum_lineQuadricInterSet {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (j : ZMod n) :
    (∑ i : ZMod n, M i (some j) * M i none) =
      ∑ i ∈ lineQuadricInterSet B Q j, M i (some j) := by
  have hQ_sum :
      (∑ i : ZMod n, M i (some j) * M i none) = ∑ i ∈ Q, M i (some j) := by
    simp only [hM.1, quadricIncidenceVec_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
      mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hQ_sum, lineQuadricInterSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases h01 i j with h0 | h1
  · simp [((hM.2 j).1 i).1 h0, h0]
  · simp [h1]

/-- The integer dot product between line column `some j` and the quadric column `none` in
`stageOneSignedMatrix B Q` equals the sum of signed entries over `lineQuadricInterSet B Q j`. -/
theorem intDot_stageOneSignedMatrix_some_none_eq_sum_lineQuadricInterSet {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) (j : ZMod n) :
    (∑ i : ZMod n, stageOneSignedMatrix B Q i (some j) * stageOneSignedMatrix B Q i none) =
      ∑ i ∈ lineQuadricInterSet B Q j,
        if isSecantNegatedEntry B Q i j then (-1 : ℤ) else 1 := by
  have hM := isStageOneSignedMatrix_stageOneSignedMatrix h01 Q
  rw [hM.intDot_some_none_eq_sum_lineQuadricInterSet h01 j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_lineQuadricInterSet_iff] at hi
  simp [hi.2]

/-- For an external (0-secant) line `j` (`lineQuadricInterSize B Q j = 0`), the integer dot product
between `some j` and `none` in any valid Stage-1 signed matrix `M` is $0$. -/
theorem IsStageOneSignedMatrix.intDot_some_none_of_interSize_zero {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    (∑ i : ZMod n, M i (some j) * M i none) = 0 := by
  rw [hM.intDot_some_none_eq_sum_lineQuadricInterSet h01]
  have hempty : lineQuadricInterSet B Q j = ∅ := by
    rw [← Finset.card_eq_zero, card_lineQuadricInterSet_eq_lineQuadricInterSize h01, hj]
  simp [hempty]

/-- For an external (0-secant) line `j` (`lineQuadricInterSize B Q j = 0`), the integer dot product
between `some j` and `none` in `stageOneSignedMatrix B Q` is $0$. -/
theorem intDot_stageOneSignedMatrix_some_none_of_interSize_zero {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    (∑ i : ZMod n, stageOneSignedMatrix B Q i (some j) * stageOneSignedMatrix B Q i none) = 0 :=
  (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q).intDot_some_none_of_interSize_zero h01 hj

/-- For a tangent (1-secant) line `j` (`lineQuadricInterSize B Q j = 1`), the integer dot product
between `some j` and `none` in any valid Stage-1 signed matrix `M` is $1$. -/
theorem IsStageOneSignedMatrix.intDot_some_none_of_interSize_one {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    (∑ i : ZMod n, M i (some j) * M i none) = 1 := by
  rw [hM.intDot_some_none_eq_sum_lineQuadricInterSet h01]
  have hne2 : lineQuadricInterSize B Q j ≠ 2 := by omega
  have hcongr :
      (∑ i ∈ lineQuadricInterSet B Q j, M i (some j)) =
        ∑ _i ∈ lineQuadricInterSet B Q j, (1 : ℤ) :=
    Finset.sum_congr rfl fun i hi ↦ (hM.2 j).2.1 hne2 i hi
  rw [hcongr, Finset.sum_const, card_lineQuadricInterSet_eq_lineQuadricInterSize h01, hj]
  rfl

/-- For a tangent (1-secant) line `j` (`lineQuadricInterSize B Q j = 1`), the integer dot product
between `some j` and `none` in `stageOneSignedMatrix B Q` is $1$. -/
theorem intDot_stageOneSignedMatrix_some_none_of_interSize_one {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    (∑ i : ZMod n, stageOneSignedMatrix B Q i (some j) * stageOneSignedMatrix B Q i none) = 1 :=
  (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q).intDot_some_none_of_interSize_one h01 hj

/-- For a 2-secant line `j` (`lineQuadricInterSize B Q j = 2`), the integer dot product between
`some j` and `none` in any valid Stage-1 signed matrix `M` is $(-1) + 1 = 0$. -/
theorem IsStageOneSignedMatrix.intDot_some_none_of_interSize_two {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    (∑ i : ZMod n, M i (some j) * M i none) = 0 := by
  rw [hM.intDot_some_none_eq_sum_lineQuadricInterSet h01]
  rcases (hM.2 j).2.2 hj with ⟨i₁, i₂, h12, hset, hm1, hm2⟩
  rw [hset, Finset.sum_pair h12, hm1, hm2]
  rfl

/-- For a 2-secant line `j` (`lineQuadricInterSize B Q j = 2`), the integer dot product between
`some j` and `none` in `stageOneSignedMatrix B Q` is $(-1) + 1 = 0$. -/
theorem intDot_stageOneSignedMatrix_some_none_of_interSize_two {n : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    (∑ i : ZMod n, stageOneSignedMatrix B Q i (some j) * stageOneSignedMatrix B Q i none) = 0 :=
  (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q).intDot_some_none_of_interSize_two h01 hj

/-- For an external (0-secant) line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrixOfSigned q M` is $0$ (Section V.B, line 860). -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero {n : ℕ} [NeZero n]
    (q : ℕ) {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none = 0 := by
  rw [colCrossCorr_stageOneLDSMatrixOfSigned, hM.intDot_some_none_of_interSize_zero h01 hj]
  simp

/-- For an external (0-secant) line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrix q B Q` is $0$ (Section V.B, line 860). -/
theorem colCrossCorr_stageOneLDSMatrix_some_none_of_interSize_zero {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 0) :
    colCrossCorr (stageOneLDSMatrix q B Q) (some j) none = 0 :=
  colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero q
    (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q) h01 hj

/-- For a tangent (1-secant) line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrixOfSigned q M` is $1 / (q + 1)$ (Section V.B, line 860). -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_one {n : ℕ} [NeZero n]
    (q : ℕ) {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none = 1 / (q + 1 : ℝ) := by
  rw [colCrossCorr_stageOneLDSMatrixOfSigned, hM.intDot_some_none_of_interSize_one h01 hj]
  simp

/-- For a tangent (1-secant) line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrix q B Q` is $1 / (q + 1)$ (Section V.B, line 860). -/
theorem colCrossCorr_stageOneLDSMatrix_some_none_of_interSize_one {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 1) :
    colCrossCorr (stageOneLDSMatrix q B Q) (some j) none = 1 / (q + 1 : ℝ) :=
  colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_one q
    (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q) h01 hj

/-- For a 2-secant line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrixOfSigned q M` is $0$ (Section V.B, lines 850, 860). -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_two {n : ℕ} [NeZero n]
    (q : ℕ) {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hM : IsStageOneSignedMatrix B Q M) (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none = 0 := by
  rw [colCrossCorr_stageOneLDSMatrixOfSigned, hM.intDot_some_none_of_interSize_two h01 hj]
  simp

/-- For a 2-secant line `j`, the cross-correlation between `some j` and `none` in
`stageOneLDSMatrix q B Q` is $0$ (Section V.B, lines 850, 860). -/
theorem colCrossCorr_stageOneLDSMatrix_some_none_of_interSize_two {n : ℕ} [NeZero n] (q : ℕ)
    {B : Matrix (ZMod n) (ZMod n) ℕ} (h01 : ∀ i j : ZMod n, B i j = 0 ∨ B i j = 1)
    (Q : Finset (ZMod n)) {j : ZMod n} (hj : lineQuadricInterSize B Q j = 2) :
    colCrossCorr (stageOneLDSMatrix q B Q) (some j) none = 0 :=
  colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_two q
    (isStageOneSignedMatrix_stageOneSignedMatrix h01 Q) h01 hj

/-- For any projective oval `hQ` and valid Stage-1 signing `hM`, the cross-correlation between any
line column `some j` and the quadric column `none` is either $0$ or $1 / (q + 1)$. -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_some_none_eq_zero_or_one_div {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (j : ZMod n) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none = 0 ∨
      colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none = 1 / (q + 1 : ℝ) := by
  have hle : lineQuadricInterSize B Q j ≤ 2 := hQ.2.2 j
  have h01 := hQ.entries_zero_or_one
  rcases (by omega : lineQuadricInterSize B Q j = 0 ∨ lineQuadricInterSize B Q j = 1 ∨
      lineQuadricInterSize B Q j = 2) with h0 | h1 | h2
  · left; exact colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_zero q hM h01 h0
  · right; exact colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_one q hM h01 h1
  · left; exact colCrossCorr_stageOneLDSMatrixOfSigned_some_none_of_interSize_two q hM h01 h2

/-- For any projective oval `hQ : IsProjectiveOval q B Q`, the cross-correlation between any line
column `some j` and the quadric column `none` is either $0$ or $1 / (q + 1)$. -/
theorem colCrossCorr_stageOneLDSMatrix_some_none_eq_zero_or_one_div {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (j : ZMod n) :
    colCrossCorr (stageOneLDSMatrix q B Q) (some j) none = 0 ∨
      colCrossCorr (stageOneLDSMatrix q B Q) (some j) none = 1 / (q + 1 : ℝ) :=
  colCrossCorr_stageOneLDSMatrixOfSigned_some_none_eq_zero_or_one_div hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) j

/-- **Quadric-Line Cross-Correlation Bound** (Section V.B, line 850): for any valid Stage-1 signing
`hM`, the cross-correlation of $\mathbf{g}_Q$ with any line column is at most $1/(q+1)$ in
absolute value. -/
theorem abs_colCrossCorr_stageOneLDSMatrixOfSigned_some_none_le {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) (j : ZMod n) :
    |colCrossCorr (stageOneLDSMatrixOfSigned q M) (some j) none| ≤ 1 / (q + 1 : ℝ) := by
  have hpos : (0 : ℝ) ≤ 1 / (q + 1 : ℝ) := by positivity
  rcases colCrossCorr_stageOneLDSMatrixOfSigned_some_none_eq_zero_or_one_div hQ hM j with h0 | h1
  · simpa [h0] using hpos
  · rw [h1, abs_of_nonneg hpos]

/-- **Quadric-Line Cross-Correlation Bound** (Section V.B, line 850): the cross-correlation of
$\mathbf{g}_Q$ with any line column of `stageOneLDSMatrix q B Q` is at most $1/(q+1)$ in
absolute value. -/
theorem abs_colCrossCorr_stageOneLDSMatrix_some_none_le {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    (j : ZMod n) :
    |colCrossCorr (stageOneLDSMatrix q B Q) (some j) none| ≤ 1 / (q + 1 : ℝ) :=
  abs_colCrossCorr_stageOneLDSMatrixOfSigned_some_none_le hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) j

/-- Every off-diagonal cross-correlation of `stageOneLDSMatrixOfSigned q M` belongs to
`{0, 1 / (q + 1), -(1 / (q + 1))}`. -/
theorem colCrossCorr_stageOneLDSMatrixOfSigned_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colCrossCorr (stageOneLDSMatrixOfSigned q M) v l = 0 ∨
      colCrossCorr (stageOneLDSMatrixOfSigned q M) v l = 1 / (q + 1 : ℝ) ∨
      colCrossCorr (stageOneLDSMatrixOfSigned q M) v l = -(1 / (q + 1 : ℝ)) := by
  cases v with
  | none =>
    cases l with
    | none => exact (hne rfl).elim
    | some j =>
      rw [colCrossCorr_comm]
      rcases colCrossCorr_stageOneLDSMatrixOfSigned_some_none_eq_zero_or_one_div hQ hM j with
        h0 | h1
      · left; exact h0
      · right; left; exact h1
  | some j₁ =>
    cases l with
    | none =>
      rcases colCrossCorr_stageOneLDSMatrixOfSigned_some_none_eq_zero_or_one_div hQ hM j₁ with
        h0 | h1
      · left; exact h0
      · right; left; exact h1
    | some j₂ =>
      right
      exact colCrossCorr_stageOneLDSMatrixOfSigned_some_some_eq hQ hM
        (fun h ↦ hne (congrArg some h))

/-- Every off-diagonal cross-correlation of `stageOneLDSMatrix q B Q` belongs to
`{0, 1 / (q + 1), -(1 / (q + 1))}`. -/
theorem colCrossCorr_stageOneLDSMatrix_mem {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    colCrossCorr (stageOneLDSMatrix q B Q) v l = 0 ∨
      colCrossCorr (stageOneLDSMatrix q B Q) v l = 1 / (q + 1 : ℝ) ∨
      colCrossCorr (stageOneLDSMatrix q B Q) v l = -(1 / (q + 1 : ℝ)) :=
  colCrossCorr_stageOneLDSMatrixOfSigned_mem hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- Every off-diagonal cross-correlation of `stageOneLDSMatrixOfSigned q M` is bounded in absolute
value by $1 / (q + 1)$ (Section V.B, line 850). -/
theorem abs_colCrossCorr_stageOneLDSMatrixOfSigned_le {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    |colCrossCorr (stageOneLDSMatrixOfSigned q M) v l| ≤ 1 / (q + 1 : ℝ) := by
  have hpos : (0 : ℝ) ≤ 1 / (q + 1 : ℝ) := by positivity
  rcases colCrossCorr_stageOneLDSMatrixOfSigned_mem hQ hM hne with h0 | h1 | hneg1
  · simpa [h0] using hpos
  · rw [h1, abs_of_nonneg hpos]
  · rw [hneg1, abs_neg, abs_of_nonneg hpos]

/-- Every off-diagonal cross-correlation of `stageOneLDSMatrix q B Q` is bounded in absolute value
by $1 / (q + 1)$ (Section V.B, line 850). -/
theorem abs_colCrossCorr_stageOneLDSMatrix_le {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {v l : Option (ZMod n)} (hne : v ≠ l) :
    |colCrossCorr (stageOneLDSMatrix q B Q) v l| ≤ 1 / (q + 1 : ℝ) :=
  abs_colCrossCorr_stageOneLDSMatrixOfSigned_le hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hne

/-- **Maximum Cross-Correlation of Stage-1 LDS Matrix** (Section V.B, line 850): for any valid
Stage-1 signing `hM`, `maxCrossCorr (stageOneLDSMatrixOfSigned q M) = 1 / (q + 1)`. -/
theorem maxCrossCorr_stageOneLDSMatrixOfSigned {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M) :
    maxCrossCorr (stageOneLDSMatrixOfSigned q M) = 1 / (q + 1 : ℝ) := by
  simpa using maxCrossCorr_eq_one_div_of_isScaledTernaryMatrix_of_le
    (isScaledTernaryMatrix_stageOneLDSMatrixOfSigned hQ hM) (isOverloaded_stageOneLDSMatrix n)
    (fun _ _ hne ↦ by simpa using abs_colCrossCorr_stageOneLDSMatrixOfSigned_le hQ hM hne)

/-- **Maximum Cross-Correlation of Stage-1 LDS Matrix** (Section V.B, line 850):
$c_{\max}(\mathbf{C}) = 1/(q+1)$. -/
theorem maxCrossCorr_stageOneLDSMatrix {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q) :
    maxCrossCorr (stageOneLDSMatrix q B Q) = 1 / (q + 1 : ℝ) :=
  maxCrossCorr_stageOneLDSMatrixOfSigned hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q)

/-- **Alphabet Optimality of Stage-1 Maximum Cross-Correlation** (Section V.B, line 850):
`stageOneLDSMatrixOfSigned q M` achieves the optimal maximum cross-correlation among all
overloaded $(q + 1)$-sparse scaled ternary spreading matrices. -/
theorem stageOneLDSMatrixOfSigned_achieves_optimal_ternary_maxCrossCorr {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)}
    {M : Matrix (ZMod n) (Option (ZMod n)) ℤ}
    (hQ : IsProjectiveOval q B Q) (hM : IsStageOneSignedMatrix B Q M)
    {L K : Type*} [Fintype L] [Nonempty L] [Fintype K] [DecidableEq K]
    {C : Matrix L K ℝ} (hC : IsScaledTernaryMatrix (q + 1) C) (hover : IsOverloaded L K) :
    maxCrossCorr (stageOneLDSMatrixOfSigned q M) ≤ maxCrossCorr C := by
  rw [maxCrossCorr_stageOneLDSMatrixOfSigned hQ hM]
  simpa using one_div_le_maxCrossCorr_of_isScaledTernaryMatrix hC hover

/-- **Alphabet Optimality of Stage-1 Maximum Cross-Correlation** (Section V.B, line 850):
`stageOneLDSMatrix q B Q` achieves the optimal maximum cross-correlation among all overloaded
$(q + 1)$-sparse scaled ternary spreading matrices. -/
theorem stageOneLDSMatrix_achieves_optimal_ternary_maxCrossCorr {n q : ℕ} [NeZero n]
    {B : Matrix (ZMod n) (ZMod n) ℕ} {Q : Finset (ZMod n)} (hQ : IsProjectiveOval q B Q)
    {L K : Type*} [Fintype L] [Nonempty L] [Fintype K] [DecidableEq K]
    {C : Matrix L K ℝ} (hC : IsScaledTernaryMatrix (q + 1) C) (hover : IsOverloaded L K) :
    maxCrossCorr (stageOneLDSMatrix q B Q) ≤ maxCrossCorr C :=
  stageOneLDSMatrixOfSigned_achieves_optimal_ternary_maxCrossCorr hQ
    (isStageOneSignedMatrix_stageOneSignedMatrix hQ.entries_zero_or_one Q) hC hover

end Papers.arxiv_2201_00204
