module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.Defs
public import Papers.arxiv_2204_04459.HankelFiberEnum

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Matrix Sets, Sequence Matrices, Corner Submatrices, and Discrepancy Witness

Formalization under standard Lean axioms of the Hankel matrix sets, sequence Hankel matrices,
corner submatrices, polynomial convolution identities, and the `p₁' = 0` discrepancy counterexample
for Section 3.2, Lemma 2 from Sections 2 and 3.2 of Yiasemides (`arXiv:2204.04459v1`).

## Main declarations

* `Papers.arxiv_2204_04459.hankelSet`, `Papers.arxiv_2204_04459.hankelZeroSkewSet`,
  `Papers.arxiv_2204_04459.hankelZeroSkewRankSet`, `Papers.arxiv_2204_04459.seqHankel`,
  `Papers.arxiv_2204_04459.zeroPrefixSeqEquivHankelZeroSkew`,
  `Papers.arxiv_2204_04459.cornerSubmatrix`.
* `Papers.arxiv_2204_04459.poly_mul_eq_dotProduct_hankel_X_pow`,
  `Papers.arxiv_2204_04459.sum_coeff_mul_eq_dotProduct_seqHankel`.
* `Papers.arxiv_2204_04459.reducedMatrices_piZero_formula_discrepancy`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 2, lines 319–368 (`\label{statement, motivation section, AB as matrix mult}`):
    `poly_mul_eq_dotProduct_hankel_X_pow`, `sum_coeff_mul_eq_dotProduct_seqHankel`, `hankelSet`,
    `hankelZeroSkewSet`, `hankelZeroSkewRankSet`, `seqHankel`,
    `zeroPrefixSeqEquivHankelZeroSkew`, `cornerSubmatrix`.
  * Section 3.2, Lemma 2, lines 715–740
    (`\label{lemma, number of reduced matrices with given partition}`):
    `reducedMatrices_piZero_formula_discrepancy` (accompanying `card_reducedMatricesFinset` in
    `Papers.arxiv_2204_04459.HankelFiberEnum`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Hankel Matrix Sets, Sequence Hankel Matrices, Corner Submatrices, and Convolution -/

section HankelSetsAndSeq

/-- Finite set `ℋ_{l, m}` of all `l × m` Hankel matrices over a finite type `F`. -/
noncomputable def hankelSet (F : Type*) [Fintype F] (l m : ℕ) :
    Finset (Matrix (Fin l) (Fin m) F) := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsHankelMatrix

@[simp, grind =]
theorem mem_hankelSet {F : Type*} [Fintype F] {l m : ℕ}
    {M : Matrix (Fin l) (Fin m) F} :
    M ∈ hankelSet F l m ↔ M.IsHankelMatrix := by
  classical
  simp [hankelSet]

/-- Finite set `ℋ_{l, m}^h` of `l × m` Hankel matrices over `F` whose first `h` skew-diagonals
vanish (`i.1 + j.1 < h → M i j = 0`). -/
noncomputable def hankelZeroSkewSet (F : Type*) [Field F] [Fintype F] (l m h : ℕ) :
    Finset (Matrix (Fin l) (Fin m) F) := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsHankelMatrix ∧ HasZeroSkewDiags h M

@[simp, grind =]
theorem mem_hankelZeroSkewSet {F : Type*} [Field F] [Fintype F] {l m h : ℕ}
    {M : Matrix (Fin l) (Fin m) F} :
    M ∈ hankelZeroSkewSet F l m h ↔ M.IsHankelMatrix ∧ HasZeroSkewDiags h M := by
  classical
  simp [hankelZeroSkewSet]

@[simp]
theorem hankelZeroSkewSet_zero {F : Type*} [Field F] [Fintype F] (l m : ℕ) :
    hankelZeroSkewSet F l m 0 = hankelSet F l m := by
  ext M
  simp

theorem hankelZeroSkewSet_anti {F : Type*} [Field F] [Fintype F] {l m h₁ h₂ : ℕ}
    (hh : h₁ ≤ h₂) :
    hankelZeroSkewSet F l m h₂ ⊆ hankelZeroSkewSet F l m h₁ := by
  intro M hM
  rw [mem_hankelZeroSkewSet] at hM ⊢
  exact ⟨hM.1, hM.2.mono hh⟩

/-- Finite set `ℋ_{n, n}^h(r)` of `n × n` Hankel matrices over `F` with first `h` skew-diagonals
equal to zero and rank equal to `r`. -/
noncomputable def hankelZeroSkewRankSet (F : Type*) [Field F] [Fintype F] (n h r : ℕ) :
    Finset (Matrix (Fin n) (Fin n) F) := by
  classical
  exact Finset.univ.filter fun M ↦ M.IsHankelMatrix ∧ HasZeroSkewDiags h M ∧ M.rank = r

@[simp, grind =]
theorem mem_hankelZeroSkewRankSet {F : Type*} [Field F] [Fintype F] {n h r : ℕ}
    {M : Matrix (Fin n) (Fin n) F} :
    M ∈ hankelZeroSkewRankSet F n h r ↔
      M.IsHankelMatrix ∧ HasZeroSkewDiags h M ∧ M.rank = r := by
  classical
  simp [hankelZeroSkewRankSet]

/-- Zero-extended infinite sequence `ℕ → R` attached to a finite tuple `α : Fin (k + 1) → R`. -/
private def extendFinSeq {R : Type*} [Zero R] {k : ℕ} (α : Fin (k + 1) → R) (s : ℕ) : R :=
  if hs : s < k + 1 then α ⟨s, hs⟩ else 0

/-- The `l₁ × m₁` Hankel matrix `H_{l₁, m₁}(α)` associated to a finite sequence
`α : Fin (k + 1) → R` (extended by `0` beyond index `k`, so whenever `l₁ + m₁ ≤ k + 2` the `(i, j)`
entry is `α ⟨i.1 + j.1, _⟩`). -/
def seqHankel {R : Type*} [Zero R] {k : ℕ} (l₁ m₁ : ℕ) (α : Fin (k + 1) → R) :
    Matrix (Fin l₁) (Fin m₁) R :=
  Matrix.hankelOfSeq l₁ m₁ (extendFinSeq α)

theorem seqHankel_def {R : Type*} [Zero R] {k : ℕ} (l₁ m₁ : ℕ) (α : Fin (k + 1) → R) :
    seqHankel l₁ m₁ α =
      Matrix.hankelOfSeq l₁ m₁ (fun s ↦ if hs : s < k + 1 then α ⟨s, hs⟩ else 0) := by
  unfold seqHankel extendFinSeq
  rfl

@[simp, grind =]
theorem seqHankel_apply_of_lt {R : Type*} [Zero R] {k l₁ m₁ : ℕ} (α : Fin (k + 1) → R)
    (i : Fin l₁) (j : Fin m₁) (hij : i.1 + j.1 < k + 1) :
    seqHankel l₁ m₁ α i j = α ⟨i.1 + j.1, hij⟩ := by
  rw [seqHankel_def, Matrix.hankelOfSeq_apply, dite_eq_left hij]

theorem seqHankel_apply {R : Type*} [Zero R] {k l₁ m₁ : ℕ} (hle : l₁ + m₁ ≤ k + 2)
    (α : Fin (k + 1) → R) (i : Fin l₁) (j : Fin m₁) :
    seqHankel l₁ m₁ α i j = α ⟨i.1 + j.1, by omega⟩ :=
  seqHankel_apply_of_lt α i j (by omega)

theorem isHankel_seqHankel {R : Type*} [Zero R] {k : ℕ} (l₁ m₁ : ℕ) (α : Fin (k + 1) → R) :
    (seqHankel l₁ m₁ α).IsHankelMatrix :=
  Matrix.isHankelMatrix_hankelOfSeq l₁ m₁ _

@[simp, grind =]
theorem seqHankel_zero {R : Type*} [Zero R] {k : ℕ} (l₁ m₁ : ℕ) :
    seqHankel l₁ m₁ (0 : Fin (k + 1) → R) = 0 := by
  ext i j
  simp [seqHankel_def]

@[simp]
theorem seqHankel_neg {R : Type*} [NegZeroClass R] {k : ℕ} (l₁ m₁ : ℕ) (α : Fin (k + 1) → R) :
    seqHankel l₁ m₁ (-α) = -seqHankel l₁ m₁ α := by
  ext i j
  change seqHankel l₁ m₁ (-α) i j = -(seqHankel l₁ m₁ α i j)
  simp only [seqHankel_def, Matrix.hankelOfSeq_apply]
  split_ifs <;> simp

@[simp]
theorem seqHankel_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {k : ℕ} (l₁ m₁ : ℕ) (c : S)
    (α : Fin (k + 1) → R) :
    seqHankel l₁ m₁ (c • α) = c • seqHankel l₁ m₁ α := by
  ext i j
  change seqHankel l₁ m₁ (c • α) i j = c • seqHankel l₁ m₁ α i j
  simp only [seqHankel_def, Matrix.hankelOfSeq_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem seqHankel_leadingPrincipal {R : Type*} [Zero R] {k l₁ m₁ r : ℕ}
    (hrl : r ≤ l₁) (hrm : r ≤ m₁) (α : Fin (k + 1) → R) :
    leadingPrincipal r hrl hrm (seqHankel l₁ m₁ α) = seqHankel r r α := by
  unfold seqHankel
  rfl

@[simp, grind =]
theorem seqHankel_leadingPrincipalSubmatrix {R : Type*} [Zero R] {k n₁ m₁ : ℕ}
    (hm : m₁ ≤ n₁) (α : Fin (k + 1) → R) :
    (seqHankel n₁ n₁ α).leadingPrincipalSubmatrix hm = seqHankel m₁ m₁ α := by
  unfold seqHankel
  rfl

/-- Characterization of `HasZeroSkewDiags h` on `seqHankel (n + 1) (n + 1) α`
(`α : Fin (2 * n + 1) → R`): the first `h` skew-diagonals vanish iff `α i = 0` for `i.1 < h`. -/
theorem hasZeroSkewDiags_seqHankel_iff {R : Type*} [Zero R] {n h : ℕ}
    (α : Fin (2 * n + 1) → R) :
    HasZeroSkewDiags h (seqHankel (n + 1) (n + 1) α) ↔
      ∀ i : Fin (2 * n + 1), i.1 < h → α i = 0 := by
  rw [seqHankel, hasZeroSkewDiags_hankel_iff (Nat.succ_pos n) (Nat.succ_pos n)]
  have hlen : (n + 1) + (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hlen]
  refine ⟨fun hα i hi ↦ ?_, fun hα s hs ↦ ?_⟩
  · have hs : i.1 < min h (2 * n + 1) := lt_min hi i.isLt
    have hval := hα i.1 hs
    rwa [extendFinSeq, dite_eq_left i.isLt] at hval
  · have hs1 : s < h := (lt_min_iff.mp hs).1
    have hs2 : s < 2 * n + 1 := (lt_min_iff.mp hs).2
    rw [extendFinSeq, dite_eq_left hs2]
    exact hα ⟨s, hs2⟩ hs1

/-- Canonical bijection `(zeroPrefixSeqFinset F (2 * n) h) ≃ hankelZeroSkewSet F (n + 1) (n + 1) h`
sending `α ↦ seqHankel (n + 1) (n + 1) α`. -/
noncomputable def zeroPrefixSeqEquivHankelZeroSkew (F : Type*) [Field F] [Fintype F] (n h : ℕ) :
    {α : Fin (2 * n + 1) → F // α ∈ zeroPrefixSeqFinset F (2 * n) h} ≃
      {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F //
        M ∈ hankelZeroSkewSet F (n + 1) (n + 1) h} where
  toFun α :=
    ⟨seqHankel (n + 1) (n + 1) α.1,
      mem_hankelZeroSkewSet.mpr
        ⟨isHankel_seqHankel _ _ _,
          (hasZeroSkewDiags_seqHankel_iff α.1).mpr (mem_zeroPrefixSeqFinset.mp α.2)⟩⟩
  invFun M :=
    ⟨fun k ↦
      if hk : k.1 < n + 1 then M.1 ⟨0, Nat.succ_pos n⟩ ⟨k.1, hk⟩
      else M.1 ⟨k.1 - n, by omega⟩ ⟨n, Nat.lt_succ_self n⟩, by
      obtain ⟨_, hzero⟩ := mem_hankelZeroSkewSet.mp M.2
      rw [mem_zeroPrefixSeqFinset]
      intro k hk
      split_ifs with hkn
      · exact hzero _ _ (by simpa using hk)
      · exact hzero _ _ (by simp; omega)⟩
  left_inv α := Subtype.ext <| by
    ext k
    dsimp only
    split_ifs with hkn
    · rw [seqHankel_apply_of_lt α.1 ⟨0, Nat.succ_pos n⟩ ⟨k.1, hkn⟩ (by dsimp; omega)]
      exact congrArg α.1 (Fin.ext (by simp))
    · rw [seqHankel_apply_of_lt α.1 ⟨k.1 - n, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ (by dsimp; omega)]
      exact congrArg α.1 (Fin.ext (by dsimp; omega))
  right_inv M := Subtype.ext <| by
    obtain ⟨hH, _⟩ := mem_hankelZeroSkewSet.mp M.2
    ext i j
    dsimp only
    rw [seqHankel_apply_of_lt _ i j (by omega)]
    dsimp only
    split_ifs with hkn
    · exact (hH i ⟨0, Nat.succ_pos n⟩ j ⟨i.1 + j.1, hkn⟩ (by simp)).symm
    · exact (hH i ⟨i.1 + j.1 - n, by omega⟩ j ⟨n, Nat.lt_succ_self n⟩ (by simp; omega)).symm

@[simp, grind =]
theorem zeroPrefixSeqEquivHankelZeroSkew_apply {F : Type*} [Field F] [Fintype F] {n h : ℕ}
    (α : {α : Fin (2 * n + 1) → F // α ∈ zeroPrefixSeqFinset F (2 * n) h}) :
    (zeroPrefixSeqEquivHankelZeroSkew F n h α).1 = seqHankel (n + 1) (n + 1) α.1 := by
  unfold zeroPrefixSeqEquivHankelZeroSkew
  rfl

@[simp, grind =]
theorem card_hankelZeroSkewSet_succ (F : Type*) [Field F] [Fintype F] (n h : ℕ) :
    (hankelZeroSkewSet F (n + 1) (n + 1) h).card = Fintype.card F ^ (2 * n + 1 - h) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (zeroPrefixSeqEquivHankelZeroSkew F n h),
    Fintype.card_coe, card_zeroPrefixSeqFinset]

@[simp, grind =]
theorem card_hankelSet_pos (F : Type*) [Fintype F] {l m : ℕ}
    (hl : 0 < l) (hm : 0 < m) :
    (hankelSet F l m).card = Fintype.card F ^ (l + m - 1) := by
  rw [← Fintype.card_coe]
  have heq : {M : Matrix (Fin l) (Fin m) F // M ∈ hankelSet F l m} ≃
      {M : Matrix (Fin l) (Fin m) F // M.IsHankelMatrix} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_hankelSet
  rw [Fintype.card_congr (heq.trans (hankelFinEquiv hl hm)),
    Fintype.card_fun, Fintype.card_fin]

/-- Row/column index map for `cornerSubmatrix`: maps `0 .. a₁ - 1` to the first `a₁` indices and
`a₁ .. a₁ + a₂ - 1` to the last `a₂` indices of `Fin a`. -/
private def cornerIndex {a a₁ a₂ : ℕ} (ha : a₁ + a₂ ≤ a) (i : Fin (a₁ + a₂)) : Fin a :=
  if hi : i.1 < a₁ then ⟨i.1, by omega⟩ else ⟨a - a₂ + (i.1 - a₁), by omega⟩

/-- Corner submatrix `M[l₁, -l₂; m₁, -m₂]` of an `l × m` matrix `M` (`l₁ + l₂ ≤ l`,
`m₁ + m₂ ≤ m`), consisting of the first `l₁` and last `l₂` rows and the first `m₁` and last `m₂`
columns. -/
def cornerSubmatrix {R : Type*} {l m : ℕ} (l₁ l₂ m₁ m₂ : ℕ)
    (hl : l₁ + l₂ ≤ l) (hm : m₁ + m₂ ≤ m) (M : Matrix (Fin l) (Fin m) R) :
    Matrix (Fin (l₁ + l₂)) (Fin (m₁ + m₂)) R :=
  M.submatrix (cornerIndex hl) (cornerIndex hm)

theorem cornerSubmatrix_def {R : Type*} {l m : ℕ} (l₁ l₂ m₁ m₂ : ℕ)
    (hl : l₁ + l₂ ≤ l) (hm : m₁ + m₂ ≤ m) (M : Matrix (Fin l) (Fin m) R) :
    cornerSubmatrix l₁ l₂ m₁ m₂ hl hm M =
      Matrix.of fun (i : Fin (l₁ + l₂)) (j : Fin (m₁ + m₂)) ↦
        M (if hi : i.1 < l₁ then ⟨i.1, by omega⟩ else ⟨l - l₂ + (i.1 - l₁), by omega⟩)
          (if hj : j.1 < m₁ then ⟨j.1, by omega⟩ else ⟨m - m₂ + (j.1 - m₁), by omega⟩) := by
  unfold cornerSubmatrix cornerIndex
  rfl

@[simp, grind =]
theorem cornerSubmatrix_apply {R : Type*} {l m : ℕ} (l₁ l₂ m₁ m₂ : ℕ)
    (hl : l₁ + l₂ ≤ l) (hm : m₁ + m₂ ≤ m) (M : Matrix (Fin l) (Fin m) R)
    (i : Fin (l₁ + l₂)) (j : Fin (m₁ + m₂)) :
    cornerSubmatrix l₁ l₂ m₁ m₂ hl hm M i j =
      M (if hi : i.1 < l₁ then ⟨i.1, by omega⟩ else ⟨l - l₂ + (i.1 - l₁), by omega⟩)
        (if hj : j.1 < m₁ then ⟨j.1, by omega⟩ else ⟨m - m₂ + (j.1 - m₁), by omega⟩) := by
  unfold cornerSubmatrix cornerIndex
  rfl

/-- When `l₂ = 0` and `m₂ = 0` (`l₁ = m₁ = k`), `cornerSubmatrix k 0 k 0` agrees with
`leadingPrincipal k`. -/
@[simp]
theorem cornerSubmatrix_zero_right_eq_leadingPrincipal {R : Type*} {l m k : ℕ}
    (hl : k + 0 ≤ l) (hm : k + 0 ≤ m) (M : Matrix (Fin l) (Fin m) R) :
    cornerSubmatrix k 0 k 0 hl hm M = leadingPrincipal k hl hm M := by
  ext i j
  have hi : i.1 < k := i.isLt
  have hj : j.1 < k := j.isLt
  rw [cornerSubmatrix_apply, dite_eq_left hi, dite_eq_left hj, leadingPrincipal_apply]
  rfl

/-- Polynomial multiplication in `F[X]` expressed as a bilinear form against the monomial Hankel
matrix `H_{m + 1, n + 1}(1, X, …, X ^ (m + n))`. -/
theorem poly_mul_eq_dotProduct_hankel_X_pow {F : Type*} [CommSemiring F] {m n : ℕ}
    {A B : F[X]} (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ n) :
    A * B =
      (fun i : Fin (m + 1) ↦ Polynomial.C (A.coeff i.1)) ⬝ᵥ
        (seqHankel (m + 1) (n + 1) (fun k : Fin (m + n + 1) ↦ (Polynomial.X : F[X]) ^ k.1) *ᵥ
          fun j : Fin (n + 1) ↦ Polynomial.C (B.coeff j.1)) := by
  rw [mul_eq_dotProduct_hankel_X_pow hA hB]
  congr 2
  ext i j
  rw [Matrix.hankelOfSeq_apply, seqHankel_apply_of_lt _ i j (by omega)]

/-- Weighted convolution of the coefficients of `A * B` against a finite sequence
`α : Fin (m + n + 1) → F` equals `aᵀ H_{m + 1, n + 1}(α) b`. -/
theorem sum_coeff_mul_eq_dotProduct_seqHankel {F : Type*} [CommSemiring F] {m n : ℕ}
    (α : Fin (m + n + 1) → F) {A B : F[X]} (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ n) :
    ∑ k : Fin (m + n + 1), α k * (A * B).coeff k.1 =
      (fun i : Fin (m + 1) ↦ A.coeff i.1) ⬝ᵥ
        (seqHankel (m + 1) (n + 1) α *ᵥ fun j : Fin (n + 1) ↦ B.coeff j.1) := by
  have hconv := sum_coeff_mul_eq_dotProduct_hankel (extendFinSeq α) hA hB
  rw [← seqHankel, ← Fin.sum_univ_eq_sum_range] at hconv
  rw [← hconv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [extendFinSeq, dite_eq_left k.isLt]

end HankelSetsAndSeq

/-! ### 2. Discrepancy Witness for Section 3.2, Lemma 2 (`p₁' = 0`) -/

section ReducedFormulaDiscrepancy

/-- Explicit `ZMod 3` counterexamples showing that when `P.piParam = 0`, the unsplit formula
`(q - 1) ^ t * q ^ (r - t)` (evaluated in `ℝ` with `ℤ`-exponent `r - t`) disagrees with
`|S_Red(P)|`:
* For `P₀ = (0, 2)` (`n = 2`, `t = 1`, `r = 0`), `|S_Red(P₀)| = 1` whereas
  `(3 - 1) ^ 1 * 3 ^ (0 - 1) = 2 / 3 ≠ 1`.
* For `P₁ = (0, 1, 1)` (`n = 2`, `t = 2`, `r = 1`), `|S_Red(P₁)| = 2` whereas
  `(3 - 1) ^ 2 * 3 ^ (1 - 2) = 4 / 3 ≠ 2`. -/
theorem reducedMatrices_piZero_formula_discrepancy :
    let P₀ : HankelPartition 2 :=
      ⟨0, 2, [], fun _ h ↦ by simp at h, by omega, by simp⟩
    let P₁ : HankelPartition 2 :=
      ⟨0, 1, [1], fun p hp ↦ by simp at hp; omega, by omega, by simp⟩
    let q : ℝ := Fintype.card (ZMod 3)
    ((reducedMatricesFinset (F := ZMod 3) P₀).card : ℝ) = 1 ∧
      (q - 1) ^ P₀.blockCount * q ^ ((P₀.rankParam : ℤ) - P₀.blockCount) = 2 / 3 ∧
      ((reducedMatricesFinset (F := ZMod 3) P₀).card : ℝ) ≠
        (q - 1) ^ P₀.blockCount * q ^ ((P₀.rankParam : ℤ) - P₀.blockCount) ∧
      ((reducedMatricesFinset (F := ZMod 3) P₁).card : ℝ) = 2 ∧
      (q - 1) ^ P₁.blockCount * q ^ ((P₁.rankParam : ℤ) - P₁.blockCount) = 4 / 3 ∧
      ((reducedMatricesFinset (F := ZMod 3) P₁).card : ℝ) ≠
        (q - 1) ^ P₁.blockCount * q ^ ((P₁.rankParam : ℤ) - P₁.blockCount) := by
  intro P₀ P₁ q
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : q = 3 := by dsimp [q]; exact_mod_cast hcard
  have hc0 : (reducedMatricesFinset (F := ZMod 3) P₀).card = 1 := by
    rw [card_reducedMatricesFinset]
    simp [P₀, HankelPartition.blockCount_def, HankelPartition.rankParam_def]
  have hc1 : (reducedMatricesFinset (F := ZMod 3) P₁).card = 2 := by
    rw [card_reducedMatricesFinset, hcard]
    simp [P₁, HankelPartition.blockCount_def, HankelPartition.rankParam_def]
  have hb0 : P₀.blockCount = 1 := rfl
  have hr0 : P₀.rankParam = 0 := rfl
  have hb1 : P₁.blockCount = 2 := rfl
  have hr1 : P₁.rankParam = 1 := rfl
  rw [hc0, hc1, hq, hb0, hr0, hb1, hr1]
  norm_num

end ReducedFormulaDiscrepancy

end Papers.arxiv_2204_04459
