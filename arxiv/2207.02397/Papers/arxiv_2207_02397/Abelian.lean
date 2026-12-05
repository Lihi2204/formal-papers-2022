module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrthogonalArray.Linear
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2207_02397.Defs

import Mathlib.Algebra.Field.ZMod

/-!
# Abelian Row-Column Factorial Designs and Linear Constructions

Algebraic theory of abelian row-column factorial designs $C \boxplus R$ over finite fields for
Section 3 of Fahim Rahim and Nicholas J. Cavenagh, *Row-column factorial designs with strength at
least $2$* (`arXiv:2207.02397`), formalized under standard Lean axioms: full-row-rank linear
orthogonal arrays and Bose duality, systematic generator and parity-check nullspace matrices on
`Fin n`, the repaired binary systematic strength-$2$ criterion with its $m = n = 1$ erratum
disproof, the $\mathrm{OA}(2^6, 8, 2, 2)$ and $I_8(12, 2^6, 2, 2)$ benchmark constructions, the
coset / nullspace characterization of when $G \boxplus \langle A \rangle$ is a row-column factorial
design and has strength $t$, and the $t$-independent block-matrix polynomial construction of
abelian designs of type $I_k(q^M, q^N, q, t)$.

## Main declarations

- `Papers.arxiv_2207_02397.linearIndependent_row_of_rank_eq`,
  `Papers.arxiv_2207_02397.isStrengthOA_rowspaceEval_and_card_of_rank_eq`,
  `Papers.arxiv_2207_02397.isStrengthOA_range_vecMulLinear_iff_of_rank_eq`,
  `Papers.arxiv_2207_02397.existsOA_pow_of_isStrengthOA_rowspaceEval`.
- `Papers.arxiv_2207_02397.RowColFactorialDesign.sysMatrix`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.sysBinaryMatrix`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.sysNullMatrix`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.rank_sysMatrix`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.linearIndependent_col_sysNullMatrix`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.span_col_sysNullMatrix_eq_ker_sysMatrix`,
  `Papers.arxiv_2207_02397.isStrengthOA_two_sysMatrix_iff`,
  `Papers.arxiv_2207_02397.isStrengthOA_two_sysBinaryMatrix_iff`,
  `Papers.arxiv_2207_02397.erratum_conditionsonk_counterexample`.
- `Papers.arxiv_2207_02397.RowColFactorialDesign.example1K`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.example1A`,
  `Papers.arxiv_2207_02397.isStrengthOA_example1A`,
  `Papers.arxiv_2207_02397.existsOA_example1`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.example2G`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.example2Aperp`,
  `Papers.arxiv_2207_02397.isStrengthOA_example2G`,
  `Papers.arxiv_2207_02397.isStrengthOA_example2GAperp`,
  `Papers.arxiv_2207_02397.isRCFD_example2`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_eight_twelve_sixtyFour`,
  `Papers.arxiv_2207_02397.existsRCFD_eight_twelve_sixtyFour`.
- `Papers.arxiv_2207_02397.linearIndependent_col_of_span_eq_ker`,
  `Papers.arxiv_2207_02397.isRowColFactorialDesign_boxplus_rowspaceEval_iff`,
  `Papers.arxiv_2207_02397.isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker`,
  `Papers.arxiv_2207_02397.isRowColFactorialDesign_boxplus_sysMatrix_iff`,
  `Papers.arxiv_2207_02397.isRCFD_boxplus_rowspaceEval`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_nullspace`,
  `Papers.arxiv_2207_02397.existsRCFD_of_nullspace`,
  `Papers.arxiv_2207_02397.isRCFD_boxplus_sysMatrix`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_sysMatrix`.
- `Papers.arxiv_2207_02397.isRCFD_boxplus_transpose_rowspaceEval`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_tIndependent_row_of_linearIndependent`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_tIndependent_matrices`,
  `Papers.arxiv_2207_02397.existsRCFD_of_tIndependent_matrices`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_tIndependent_row_of_card_eq`,
  `Papers.arxiv_2207_02397.existsAbelianRCFD_of_tIndependent_matrices_of_card_eq`,
  `Papers.arxiv_2207_02397.existsRCFD_of_tIndependent_matrices_of_card_eq`.

## Source correspondence

`main.tex` (`lines 355–603`):
- Lemma 8 & Lemma 9
  (`Papers.arxiv_2207_02397.Defs`): `isStrengthOA_row_boxplus`,
  `isStrengthOA_col_boxplus`, `isRCFD_boxplus_iff_isRowColFactorialDesign`,
  `existsRCFD_pow_of_existsOA`, `existsAbelianRCFD_pow_of_existsOA`.
- Lemma 10 (, `lines 398–421`): `linearIndependent_row_of_rank_eq`,
  `isStrengthOA_rowspaceEval_and_card_of_rank_eq`,
  `isStrengthOA_range_vecMulLinear_iff_of_rank_eq`,
  `existsOA_pow_of_isStrengthOA_rowspaceEval`.
- Corollary 2 (, `lines 425–430`) & Example 1 (,
  `lines 433–446`): `RowColFactorialDesign.sysMatrix`, `RowColFactorialDesign.sysBinaryMatrix`,
  `isStrengthOA_two_sysMatrix_iff`, `isStrengthOA_two_sysBinaryMatrix_iff`,
  `erratum_conditionsonk_counterexample`, `RowColFactorialDesign.example1K`,
  `RowColFactorialDesign.example1A`, `isStrengthOA_example1A`, `existsOA_example1`.
- Theorem 2 (, `lines 450–468`), Theorem 3 (, `lines 473–488`),
  & Example 2 (, `lines 495–541`): `RowColFactorialDesign.sysNullMatrix`,
  `RowColFactorialDesign.rank_sysMatrix`,
  `RowColFactorialDesign.linearIndependent_col_sysNullMatrix`,
  `RowColFactorialDesign.span_col_sysNullMatrix_eq_ker_sysMatrix`,
  `linearIndependent_col_of_span_eq_ker`,
  `isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_linearIndependent`,
  `isRowColFactorialDesign_boxplus_rowspaceEval_iff`,
  `isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker`,
  `isRowColFactorialDesign_boxplus_sysMatrix_iff`, `isRCFD_boxplus_rowspaceEval`,
  `existsAbelianRCFD_of_nullspace`, `existsRCFD_of_nullspace`, `isRCFD_boxplus_sysMatrix`,
  `existsAbelianRCFD_of_sysMatrix`, `RowColFactorialDesign.example2G`,
  `RowColFactorialDesign.example2Aperp`, `isStrengthOA_example2G`,
  `isStrengthOA_example2GAperp`, `isRCFD_example2`,
  `existsAbelianRCFD_eight_twelve_sixtyFour`, `existsRCFD_eight_twelve_sixtyFour`.
- Theorem 4 (, `lines 546–601`):
  `isRCFD_boxplus_transpose_rowspaceEval`,
  `existsAbelianRCFD_of_tIndependent_row_of_linearIndependent`,
  `existsAbelianRCFD_of_tIndependent_matrices`, `existsRCFD_of_tIndependent_matrices`,
  `existsAbelianRCFD_of_tIndependent_row_of_card_eq`,
  `existsAbelianRCFD_of_tIndependent_matrices_of_card_eq`,
  `existsRCFD_of_tIndependent_matrices_of_card_eq`.

## Formalization Notes

- Corollary 2 (, `lines 425–430`) omits $n \ge 2$ (with $m \le n$): at
  $m = n = 1$, $K$ is $1 \times 0$ and vacuously satisfies the column conditions, yet
  $[I_1 \mid K]$ has $1 < 2$ column (`erratum_conditionsonk_counterexample`,
  `isStrengthOA_two_sysBinaryMatrix_iff`).
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Full-row-rank linear orthogonal arrays and Bose's rowspace duality -/

section FullRowRankOA
variable {F : Type*} [Field F] {m n t : ℕ} {A : Matrix (Fin m) (Fin n) F}
/-- Over a field `F`, `A : Matrix (Fin m) (Fin n) F` with `A.rank = m` has linearly independent
rows. -/
theorem linearIndependent_row_of_rank_eq (hrank : A.rank = m) : LinearIndependent F A.row :=
  (A.linearIndependent_row_iff_rank_eq_card).mpr (by simpa using hrank)
/-- Full-row-rank rowspace duality and cardinality: when `A : Matrix (Fin m) (Fin n) F` over a
finite field `F` satisfies `A.rank = m`, `A.rowspaceEval` has strength `t` iff `A.col` is
`t`-independent over `F`, and `LinearMap.range A.vecMulLinear` has size `Fintype.card F ^ m`. -/
theorem isStrengthOA_rowspaceEval_and_card_of_rank_eq [Fintype F] (hrank : A.rank = m) :
    (IsStrengthOA t A.rowspaceEval ↔ IsTIndependent F t A.col) ∧
      Nat.card (LinearMap.range A.vecMulLinear) = Fintype.card F ^ m :=
  ⟨A.isStrengthOA_rowspaceEval_iff_isTIndependent_col, by
    simpa using A.card_range_vecMulLinear_of_linearIndependent_row
      (linearIndependent_row_of_rank_eq hrank)⟩
/-- When `A : Matrix (Fin m) (Fin n) F` over a finite field `F` has rank `m`, the codeword
inclusion array on `LinearMap.range A.vecMulLinear` has strength `t` iff `A.col` is
`t`-independent over `F`. -/
theorem isStrengthOA_range_vecMulLinear_iff_of_rank_eq [Fintype F]
    [Fintype (LinearMap.range A.vecMulLinear)] (hrank : A.rank = m) :
    IsStrengthOA t (fun (u : LinearMap.range A.vecMulLinear) (c : Fin n) ↦ u.1 c) ↔
      IsTIndependent F t A.col :=
  A.isStrengthOA_range_vecMulLinear_iff (linearIndependent_row_of_rank_eq hrank)
/-- If `A.rowspaceEval` has strength `t` for `A : Matrix (Fin m) (Fin n) F` over a finite field
`F`, then `ExistsOA (Fintype.card F ^ m) n (Fintype.card F) t` holds. -/
theorem existsOA_pow_of_isStrengthOA_rowspaceEval [Fintype F]
    (hA : IsStrengthOA t A.rowspaceEval) :
    ExistsOA (Fintype.card F ^ m) n (Fintype.card F) t :=
  hA.existsOA_of_card_eq (by simp) (Fintype.card_fin n) rfl
end FullRowRankOA

/-! ### Systematic generator `[I_m | K]` and nullspace `[-Kᵀ | I]` matrices on `Fin n` -/

namespace RowColFactorialDesign

private def finSplitEquiv {m n : ℕ} (hmn : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun := Sum.elim (Fin.castLE hmn) (fun j ↦ ⟨m + j.val, by omega⟩)
  invFun c := if hc : c.val < m then Sum.inl ⟨c.val, hc⟩ else Sum.inr ⟨c.val - m, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.isLt]
    · have hnot : ¬ m + j.val < m := by omega
      simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp; omega
  right_inv c := by
    by_cases hc : c.val < m
    · simp [hc]
    · simp only [hc, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega
@[simp] private lemma finSplitEquiv_inl {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    finSplitEquiv hmn (Sum.inl i) = Fin.castLE hmn i := by rfl
@[simp] private lemma finSplitEquiv_inr {m n : ℕ} (hmn : m ≤ n) (j : Fin (n - m)) :
    finSplitEquiv hmn (Sum.inr j) = ⟨m + j.val, by omega⟩ := by rfl

section SystematicFin
variable {R : Type*} {m n : ℕ}
/-- Systematic `m × n` generator matrix `[I_m | K]` (`m ≤ n`). -/
def sysMatrix [Zero R] [One R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i c ↦
    if hc : c.val < m then (if i = ⟨c.val, hc⟩ then 1 else 0) else K i ⟨c.val - m, by omega⟩
lemma sysMatrix_def [Zero R] [One R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R) :
    sysMatrix hmn K = Matrix.of fun i c ↦
      if hc : c.val < m then (if i = ⟨c.val, hc⟩ then 1 else 0)
      else K i ⟨c.val - m, by omega⟩ := by rfl
@[simp, grind =] lemma sysMatrix_apply [Zero R] [One R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) (i : Fin m) (c : Fin n) :
    sysMatrix hmn K i c =
      if hc : c.val < m then (if i = ⟨c.val, hc⟩ then 1 else 0)
      else K i ⟨c.val - m, by omega⟩ := by rfl
/-- Evaluating `sysMatrix hmn K` on `Fin.castLE hmn i'` gives `if i = i' then 1 else 0`. -/
theorem sysMatrix_castLE [Zero R] [One R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R)
    (i i' : Fin m) :
    sysMatrix hmn K i (Fin.castLE hmn i') = if i = i' then 1 else 0 := by simp [i'.isLt]
/-- Evaluating `sysMatrix hmn K` on column `m + j` gives `K i j`. -/
theorem sysMatrix_natAdd [Zero R] [One R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R)
    (i : Fin m) (j : Fin (n - m)) : sysMatrix hmn K i ⟨m + j.val, by omega⟩ = K i j := by
  have hnot : ¬ m + j.val < m := by omega
  simp only [sysMatrix_apply, hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
/-- Binary systematic `m × n` generator matrix `[I_m | K]` over `ZMod 2` (`m ≤ n`). -/
def sysBinaryMatrix (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    Matrix (Fin m) (Fin n) (ZMod 2) := sysMatrix hmn K
lemma sysBinaryMatrix_def (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    sysBinaryMatrix hmn K = sysMatrix hmn K := by rfl
@[simp, grind =] lemma sysBinaryMatrix_apply (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (i : Fin m) (c : Fin n) :
    sysBinaryMatrix hmn K i c =
      if hc : c.val < m then (if i = ⟨c.val, hc⟩ then 1 else 0)
      else K i ⟨c.val - m, by omega⟩ := by rfl
/-- Systematic `n × (n - m)` nullspace basis matrix `[-Kᵀ | I_{n - m}]ᵀ` (`m ≤ n`). -/
def sysNullMatrix [Zero R] [One R] [Neg R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R) :
    Matrix (Fin n) (Fin (n - m)) R :=
  Matrix.of fun c j ↦
    if hc : c.val < m then -K ⟨c.val, hc⟩ j else if j = ⟨c.val - m, by omega⟩ then 1 else 0
lemma sysNullMatrix_def [Zero R] [One R] [Neg R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) :
    sysNullMatrix hmn K = Matrix.of fun c j ↦
      if hc : c.val < m then -K ⟨c.val, hc⟩ j
      else if j = ⟨c.val - m, by omega⟩ then 1 else 0 := by rfl
@[simp, grind =] lemma sysNullMatrix_apply [Zero R] [One R] [Neg R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) (c : Fin n) (j : Fin (n - m)) :
    sysNullMatrix hmn K c j =
      if hc : c.val < m then -K ⟨c.val, hc⟩ j
      else if j = ⟨c.val - m, by omega⟩ then 1 else 0 := by rfl
/-- Evaluating `sysNullMatrix hmn K` on `Fin.castLE hmn i` gives `-K i j`. -/
theorem sysNullMatrix_castLE [Zero R] [One R] [Neg R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) (i : Fin m) (j : Fin (n - m)) :
    sysNullMatrix hmn K (Fin.castLE hmn i) j = -K i j := by simp [i.isLt]
/-- Evaluating `sysNullMatrix hmn K` on row `m + j'` gives `if j = j' then 1 else 0`. -/
theorem sysNullMatrix_natAdd [Zero R] [One R] [Neg R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) (j' j : Fin (n - m)) :
    sysNullMatrix hmn K ⟨m + j'.val, by omega⟩ j = if j = j' then 1 else 0 := by
  have hnot : ¬ m + j'.val < m := by omega
  simp only [sysNullMatrix_apply, hnot, ↓reduceDIte]
  have hj : (⟨m + j'.val - m, by omega⟩ : Fin (n - m)) = j' := by ext; dsimp; omega
  rw [hj]
private lemma submatrix_sysMatrix_finSplitEquiv [Zero R] [One R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) :
    (sysMatrix hmn K).submatrix id (finSplitEquiv hmn) = systematicGen K := by
  ext i (i' | j)
  · simp [i'.isLt]
  · simp only [Matrix.submatrix_apply, id_eq, finSplitEquiv_inr, systematicGen_inr]
    exact sysMatrix_natAdd hmn K i j
/-- Matrix product expansion `(G * sysNullMatrix hmn K) r j` for any `G : Matrix ι (Fin n) R`. -/
theorem mul_sysNullMatrix_apply {ι : Type*} [Ring R] (G : Matrix ι (Fin n) R) (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) (r : ι) (j : Fin (n - m)) :
    (G * sysNullMatrix hmn K) r j =
      (∑ i : Fin m, G r (Fin.castLE hmn i) * (-K i j)) + G r ⟨m + j.val, by omega⟩ := by
  let gr : Fin n → R := fun c ↦ G r c
  let g : Fin n → R := fun c ↦ gr c * sysNullMatrix hmn K c j
  have hsum : (G * sysNullMatrix hmn K) r j = ∑ x, g (finSplitEquiv hmn x) := by
    rw [Matrix.mul_apply, ← (finSplitEquiv hmn).sum_comp]
  rw [hsum, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin m, g (finSplitEquiv hmn (Sum.inl i))) =
      ∑ i : Fin m, G r (Fin.castLE hmn i) * (-K i j) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [g, gr, i.isLt]
  have h2 : (∑ j' : Fin (n - m), g (finSplitEquiv hmn (Sum.inr j'))) =
      G r ⟨m + j.val, by omega⟩ := by
    have hs : (fun j' : Fin (n - m) ↦ g (finSplitEquiv hmn (Sum.inr j'))) =
        fun j' : Fin (n - m) ↦ if j = j' then gr ⟨m + j'.val, by omega⟩ else 0 := by
      ext j'; dsimp only [g]
      rw [finSplitEquiv_inr, sysNullMatrix_natAdd, mul_ite, mul_one, mul_zero]
    rw [hs]; simp [gr]
  rw [h1, h2]
/-- Multiplying `G` by `sysNullMatrix hmn 0` selects the final `n - m` columns of `G`. -/
@[simp] theorem mul_sysNullMatrix_zero_apply {ι : Type*} [Ring R] (G : Matrix ι (Fin n) R)
    (hmn : m ≤ n) (r : ι) (j : Fin (n - m)) :
    (G * sysNullMatrix hmn (0 : Matrix (Fin m) (Fin (n - m)) R)) r j =
      G r ⟨m + j.val, by omega⟩ := by simp [mul_sysNullMatrix_apply]
/-- Over `ZMod 2`, `(G * sysNullMatrix hmn K) r j` sums `G r i * K i j` plus `G r (m + j)`. -/
theorem mul_sysNullMatrix_zmod_two_apply {ι : Type*} (G : Matrix ι (Fin n) (ZMod 2))
    (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) (r : ι) (j : Fin (n - m)) :
    (G * sysNullMatrix hmn K) r j =
      (∑ i : Fin m, G r (Fin.castLE hmn i) * K i j) + G r ⟨m + j.val, by omega⟩ := by
  rw [mul_sysNullMatrix_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : (-K i j : ZMod 2) = K i j := by generalize K i j = a; revert a; decide
  rw [hneg]
/-- Evaluating `(sysMatrix hmn 0).rowspaceEval x` pads `x : Fin m → R` with `n - m` zeros. -/
theorem rowspaceEval_sysMatrix_zero_apply [Semiring R] (hmn : m ≤ n) (x : Fin m → R)
    (c : Fin n) :
    (sysMatrix hmn (0 : Matrix (Fin m) (Fin (n - m)) R)).rowspaceEval x c =
      if hc : c.val < m then x ⟨c.val, hc⟩ else 0 := by
  rw [Matrix.rowspaceEval_apply, Matrix.vecMul, dotProduct]; by_cases hc : c.val < m <;> simp [hc]

/-- Orthogonality identity `sysMatrix hmn K * sysNullMatrix hmn K = 0` over any ring `R`. -/
theorem sysMatrix_mul_sysNullMatrix [Ring R] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) R) :
    sysMatrix hmn K * sysNullMatrix hmn K = 0 := by
  ext i j; rw [mul_sysNullMatrix_apply, sysMatrix_natAdd, Matrix.zero_apply]
  have hs : (∑ i' : Fin m, sysMatrix hmn K i (Fin.castLE hmn i') * (-K i' j)) = -K i j := by simp
  rw [hs, neg_add_cancel]
/-- The rows of `sysMatrix hmn K` are linearly independent over any semiring `R`. -/
theorem linearIndependent_row_sysMatrix [Semiring R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) : LinearIndependent R (sysMatrix hmn K).row := by
  rw [← Matrix.vecMul_injective_iff]; intro x y hxy; ext i
  simpa [Matrix.vecMul, dotProduct, i.isLt] using congrFun hxy (Fin.castLE hmn i)
/-- Over any field `F`, `sysMatrix hmn K` has full row rank `m`. -/
theorem rank_sysMatrix {F : Type*} [Field F] (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) F) :
    (sysMatrix hmn K).rank = m := by simpa using (linearIndependent_row_sysMatrix hmn K).rank_matrix
/-- Over `ZMod 2`, `sysBinaryMatrix hmn K` has full row rank `m`. -/
theorem rank_sysBinaryMatrix (hmn : m ≤ n) (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    (sysBinaryMatrix hmn K).rank = m := by rw [sysBinaryMatrix_def]; exact rank_sysMatrix hmn K
/-- The columns of `sysNullMatrix hmn K` are linearly independent over any commutative ring `R`. -/
theorem linearIndependent_col_sysNullMatrix [CommRing R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) : LinearIndependent R (sysNullMatrix hmn K).col := by
  rw [← Matrix.mulVec_injective_iff]; intro x y hxy; ext j
  have hj := congrFun hxy ⟨m + j.val, by omega⟩; simp only [Matrix.mulVec, dotProduct] at hj
  have hsub : ∀ z : Fin (n - m) → R,
      (∑ k : Fin (n - m), sysNullMatrix hmn K ⟨m + j.val, by omega⟩ k * z k) = z j := fun z ↦ by
    have hs : (fun k : Fin (n - m) ↦ sysNullMatrix hmn K ⟨m + j.val, by omega⟩ k * z k) =
        fun k : Fin (n - m) ↦ if k = j then z k else 0 := by
      ext k; rw [sysNullMatrix_natAdd, ite_mul, one_mul, zero_mul]
    rw [hs]; simp
  rwa [hsub x, hsub y] at hj
/-- Over any commutative ring `R`, the column span of `sysNullMatrix hmn K` (`[-Kᵀ | I]ᵀ`) equals
the right nullspace `LinearMap.ker (sysMatrix hmn K).mulVecLin` of `sysMatrix hmn K` (`[I | K]`). -/
theorem span_col_sysNullMatrix_eq_ker_sysMatrix [CommRing R] (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) R) :
    Submodule.span R (Set.range (sysNullMatrix hmn K).col) =
      LinearMap.ker (sysMatrix hmn K).mulVecLin := by
  rw [← Matrix.range_mulVecLin]; ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩; rw [Matrix.mulVec_mulVec, sysMatrix_mul_sysNullMatrix, Matrix.zero_mulVec]
  · intro hv; refine ⟨fun j ↦ v ⟨m + j.val, by omega⟩, ?_⟩; ext c
    by_cases hc : c.val < m
    · let rowc : Fin n → R := fun d ↦ sysMatrix hmn K ⟨c.val, hc⟩ d
      let f : Fin n → R := fun d ↦ rowc d * v d
      have hi : ∑ x : Fin m ⊕ Fin (n - m), f (finSplitEquiv hmn x) = 0 := by
        rw [(finSplitEquiv hmn).sum_comp]; exact congrFun hv ⟨c.val, hc⟩
      rw [Fintype.sum_sum_type] at hi
      have h1 : (∑ i' : Fin m, f (finSplitEquiv hmn (Sum.inl i'))) = v c := by
        have hs : (fun i' : Fin m ↦ f (finSplitEquiv hmn (Sum.inl i'))) =
            fun i' : Fin m ↦ if (⟨c.val, hc⟩ : Fin m) = i' then v (Fin.castLE hmn i') else 0 := by
          ext i'; dsimp only [f, rowc]; rw [finSplitEquiv_inl, sysMatrix_castLE]; simp
        rw [hs]; simp
      have h2 : (∑ j : Fin (n - m), f (finSplitEquiv hmn (Sum.inr j))) =
          ∑ j : Fin (n - m), K ⟨c.val, hc⟩ j * v ⟨m + j.val, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [f, rowc]; rw [finSplitEquiv_inr, sysMatrix_natAdd]
      rw [h1, h2] at hi
      have hvc : v c = -(∑ j : Fin (n - m), K ⟨c.val, hc⟩ j * v ⟨m + j.val, by omega⟩) :=
        eq_neg_of_add_eq_zero_left hi
      simp [Matrix.mulVec, dotProduct, hc, hvc]
    · have hsub : (⟨m + (c.val - m), by omega⟩ : Fin n) = c := by ext; dsimp; omega
      simp [Matrix.mulVec, dotProduct, hc, hsub]
/-- Over `ZMod 2`, the column span of `sysNullMatrix hmn K` equals the right nullspace of
`sysBinaryMatrix hmn K`. -/
theorem span_col_sysNullMatrix_eq_ker_sysBinaryMatrix (hmn : m ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range (sysNullMatrix hmn K).col) =
      LinearMap.ker (sysBinaryMatrix hmn K).mulVecLin := by
  rw [sysBinaryMatrix_def]; exact span_col_sysNullMatrix_eq_ker_sysMatrix hmn K
end SystematicFin
end RowColFactorialDesign

section SystematicCriteria
/-- Over a finite field `F` with `m ≤ n` and `2 ≤ n`, `(sysMatrix hmn K).rowspaceEval` has
strength `2` iff every column of `K` has weight at least `2` and no two distinct columns of `K`
are scalar multiples of one another. -/
theorem isStrengthOA_two_sysMatrix_iff {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (hmn : m ≤ n) (hn : 2 ≤ n) (K : Matrix (Fin m) (Fin (n - m)) F) :
    IsStrengthOA 2 (sysMatrix hmn K).rowspaceEval ↔
      (∀ j : Fin (n - m), 2 ≤ Nat.card {i : Fin m // K i j ≠ 0}) ∧
        ∀ j₁ j₂ : Fin (n - m), j₁ ≠ j₂ → ¬ ∃ a : F, ∀ i : Fin m, a * K i j₁ = K i j₂ := by
  have hmr : 2 ≤ m + (n - m) := by omega
  have hcomp : (fun (x : Fin m → F) (c : Fin m ⊕ Fin (n - m)) ↦
      (sysMatrix hmn K).rowspaceEval x (RowColFactorialDesign.finSplitEquiv hmn c)) =
      (systematicGen K).rowspaceEval := by
    ext x c; rw [Matrix.rowspaceEval_apply, Matrix.rowspaceEval_apply,
      ← RowColFactorialDesign.submatrix_sysMatrix_finSplitEquiv hmn K]; rfl
  rw [← isStrengthOA_comp_col_equiv_iff (RowColFactorialDesign.finSplitEquiv hmn), hcomp]
  exact isStrengthOA_two_rowspaceEval_systematicGen_iff hmr K
/-- Repaired binary systematic strength-`2` criterion: when `m ≤ n` and `2 ≤ n`,
`(sysBinaryMatrix hmn K).rowspaceEval` is a strength-`2` orthogonal array iff the columns of `K`
are distinct and each column of `K` has at least `2` nonzero entries. -/
theorem isStrengthOA_two_sysBinaryMatrix_iff {m n : ℕ} (hmn : m ≤ n) (hn : 2 ≤ n)
    (K : Matrix (Fin m) (Fin (n - m)) (ZMod 2)) :
    IsStrengthOA 2 (sysBinaryMatrix hmn K).rowspaceEval ↔
      Function.Injective K.col ∧ ∀ j : Fin (n - m), 2 ≤ Nat.card {i : Fin m // K i j ≠ 0} := by
  have hmr : 2 ≤ m + (n - m) := by omega
  have hcomp : (fun (x : Fin m → ZMod 2) (c : Fin m ⊕ Fin (n - m)) ↦
      (sysBinaryMatrix hmn K).rowspaceEval x (RowColFactorialDesign.finSplitEquiv hmn c)) =
      (systematicGen K).rowspaceEval := by
    ext x c; rw [sysBinaryMatrix_def, Matrix.rowspaceEval_apply, Matrix.rowspaceEval_apply,
      ← RowColFactorialDesign.submatrix_sysMatrix_finSplitEquiv hmn K]; rfl
  rw [← isStrengthOA_comp_col_equiv_iff (RowColFactorialDesign.finSplitEquiv hmn), hcomp]
  exact isStrengthOA_two_rowspaceEval_systematicGen_zmod_two_iff hmr K
/-- Disproof of the unguarded binary systematic criterion at `m = 1, n = 1` (`n < 2`): the unique
`1 × 0` binary matrix `K` vacuously has injective columns of Hamming weight at least `2`, yet
`(sysBinaryMatrix (le_refl 1) K).rowspaceEval` has only `1` column and lacks strength `2`. -/
theorem erratum_conditionsonk_counterexample :
    ∃ K : Matrix (Fin 1) (Fin (1 - 1)) (ZMod 2),
      (Function.Injective K.col ∧ ∀ j, 2 ≤ Nat.card {i : Fin 1 // K i j ≠ 0}) ∧
        ¬ IsStrengthOA 2 (sysBinaryMatrix (le_refl 1) K).rowspaceEval :=
  ⟨0, ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, fun h ↦ by
    have hle : 2 ≤ Fintype.card (Fin 1) := h.le_card_cols; simp at hle⟩
end SystematicCriteria

/-! ### Benchmark construction 1: `OA(2^6, 8, 2, 2)` from `sysBinaryMatrix` -/

namespace RowColFactorialDesign
/-- The `6 × 2` binary parity block `K` with columns `(1, 0, 1, 1, 0, 1)ᵀ` and
`(0, 1, 1, 0, 1, 1)ᵀ`. -/
def example1K : Matrix (Fin 6) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => ![1, 0] j | 1 => ![0, 1] j | 2 => ![1, 1] j
    | 3 => ![1, 0] j | 4 => ![0, 1] j | _ => ![1, 1] j
lemma example1K_def : example1K = Matrix.of fun i j ↦
    match i.val with
    | 0 => ![1, 0] j | 1 => ![0, 1] j | 2 => ![1, 1] j
    | 3 => ![1, 0] j | 4 => ![0, 1] j | _ => ![1, 1] j := by rfl
/-- The `6 × 8` systematic binary generator matrix `A = [I_6 | example1K]`. -/
def example1A : Matrix (Fin 6) (Fin 8) (ZMod 2) := sysBinaryMatrix (by decide : 6 ≤ 8) example1K
lemma example1A_def : example1A = sysBinaryMatrix (by decide : 6 ≤ 8) example1K := by rfl
end RowColFactorialDesign

/-- The rowspace evaluation array of `example1A` is an orthogonal array of strength `2`. -/
theorem isStrengthOA_example1A : IsStrengthOA 2 example1A.rowspaceEval := by
  rw [example1A_def, isStrengthOA_two_sysBinaryMatrix_iff (by decide) (by decide)]
  refine ⟨fun j₁ j₂ hcol ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exact absurd (congrFun hcol 0) (by decide)
    · exact absurd (congrFun hcol 0) (by decide)
    · rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; fin_cases j <;> decide
/-- `example1A` witnesses `ExistsOA (2 ^ 6) 8 2 2`. -/
theorem existsOA_example1 : ExistsOA (2 ^ 6) 8 2 2 :=
  existsOA_pow_of_isStrengthOA_rowspaceEval isStrengthOA_example1A

/-! ### Coset / nullspace characterization of `G ⊞ <A>` -/

section NullspaceCharacterization
variable {F : Type*} [Field F] {m N k t : ℕ} {A : Matrix (Fin N) (Fin k) F}
  {Aperp : Matrix (Fin k) (Fin (k - N)) F}
/-- If `A : Matrix (Fin N) (Fin k) F` has `N ≤ k` and `A.rank = N`, any `k × (k - N)` matrix
`Aperp` whose columns span `LinearMap.ker A.mulVecLin` has linearly independent columns. -/
theorem linearIndependent_col_of_span_eq_ker (hNk : N ≤ k) (hrank : A.rank = N)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) :
    LinearIndependent F Aperp.col := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrange : Module.finrank F (LinearMap.range A.mulVecLin) = N := hrank
  rw [hrange, Module.finrank_fin_fun] at hrn
  have hker : Module.finrank F (LinearMap.ker A.mulVecLin) = k - N := by omega
  rw [← hspan] at hker
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact hker.symm)
private lemma mul_eq_zero_of_span_le_ker {r : ℕ} {B : Matrix (Fin k) (Fin r) F}
    (hspan : Submodule.span F (Set.range B.col) = LinearMap.ker A.mulVecLin) : A * B = 0 := by
  ext i j
  have hmem : B.col j ∈ LinearMap.ker A.mulVecLin := hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  exact congrFun hmem i
private lemma range_vecMulLinear_eq_ker_vecMulLinear (hNk : N ≤ k)
    (hA_row : LinearIndependent F A.row) (hlin : LinearIndependent F Aperp.col)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) :
    LinearMap.range A.vecMulLinear = LinearMap.ker Aperp.vecMulLinear := by
  have hmul : A * Aperp = 0 := mul_eq_zero_of_span_le_ker hspan
  have hle : LinearMap.range A.vecMulLinear ≤ LinearMap.ker Aperp.vecMulLinear := by
    rintro v ⟨x, rfl⟩; change Aperp.vecMul (A.vecMul x) = 0
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_zero]
  have hfin_range : Module.finrank F (LinearMap.range A.vecMulLinear) = N := by
    rw [← LinearEquiv.finrank_eq (A.rowspaceEquiv hA_row), Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker Aperp.vecMulLinear
  rw [LinearMap.range_eq_top.mpr hlin.vecMul_surjective, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrn
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans (by omega : N = _))
private lemma cellFiberCount_boxplus_rowspaceEval_eq (G : Matrix (Fin m) (Fin k) F) (hNk : N ≤ k)
    (hA_row : LinearIndependent F A.row) (hlin : LinearIndependent F Aperp.col)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) (u : Fin k → F) :
    cellFiberCount (boxplus G A.rowspaceEval) u =
      subtupleFiberCount (G * Aperp)
        (Equiv.refl (Fin (k - N))).toEmbedding (Aperp.vecMul u) := by
  let Gf : Fin m → Fin k → F := fun i c ↦ G i c
  let Mf : Fin m → Fin (k - N) → F := fun i j ↦ (G * Aperp) i j
  change cellFiberCount (boxplus Gf A.rowspaceEval) u =
    subtupleFiberCount Mf (Equiv.refl (Fin (k - N))).toEmbedding (Aperp.vecMul u)
  have hmul : A * Aperp = 0 := mul_eq_zero_of_span_le_ker hspan
  have hrange_eq := range_vecMulLinear_eq_ker_vecMulLinear hNk hA_row hlin hspan
  have hinj : Function.Injective A.vecMul := Matrix.vecMul_injective_iff.mpr hA_row
  let φ : {p : Fin m × (Fin N → F) // boxplus Gf A.rowspaceEval p.1 p.2 = u} →
      {i : Fin m // ∀ j : Fin (k - N), Mf i j = Aperp.vecMul u j} :=
    fun ⟨p, hp⟩ ↦ ⟨p.1, fun j ↦ by
      have hu : Gf p.1 + A.vecMul p.2 = u := funext fun c ↦ by
        have hpc := congrFun hp c; rwa [boxplus_apply, Matrix.rowspaceEval_apply] at hpc
      have hvec : Aperp.vecMul u = Aperp.vecMul (Gf p.1) := by
        rw [← hu, Matrix.add_vecMul, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_zero, add_zero]
      exact hvec.symm ▸ rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨⟨i₁, x₁⟩, h₁⟩ ⟨⟨i₂, x₂⟩, h₂⟩ heq ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · have hi_eq : i₁ = i₂ := congrArg Subtype.val heq; subst hi_eq
      refine Subtype.ext (Prod.ext rfl (hinj (funext fun c ↦ ?_)))
      have hc₁ := congrFun h₁ c; have hc₂ := congrFun h₂ c
      rw [boxplus_apply, Matrix.rowspaceEval_apply] at hc₁ hc₂
      exact add_left_cancel (hc₁.trans hc₂.symm)
    · have hker : u - Gf i ∈ LinearMap.ker Aperp.vecMulLinear := by
        change Aperp.vecMul (u - Gf i) = 0
        rw [Matrix.sub_vecMul, sub_eq_zero]; exact funext fun j ↦ (hi j).symm
      rw [← hrange_eq] at hker; obtain ⟨x, hx⟩ := hker
      refine ⟨⟨(i, x), funext fun c ↦ ?_⟩, rfl⟩
      have hxc : A.vecMul x c = u c - Gf i c := congrFun hx c
      dsimp only; rw [boxplus_apply, Matrix.rowspaceEval_apply, hxc, add_sub_cancel]
  rw [cellFiberCount_def, subtupleFiberCount_def]
  exact Nat.card_congr (Equiv.ofBijective φ hbij)

section NullspaceTheorems
variable [Fintype F] {G : Matrix (Fin m) (Fin k) F} {K : Matrix (Fin N) (Fin (k - N)) F}
/-- Row-independence version of the coset / nullspace full-factoriality criterion for
`G ⊞ <A>`. -/
theorem isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_linearIndependent (hNk : N ≤ k)
    (hA_row : LinearIndependent F A.row) (hlin : LinearIndependent F Aperp.col)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) :
    IsRowColFactorialDesign (boxplus G A.rowspaceEval) ↔
      IsStrengthOA (k - N) (G * Aperp) := by
  classical
  let Gf : Fin m → Fin k → F := fun i c ↦ G i c
  let Mf : Fin m → Fin (k - N) → F := fun i j ↦ (G * Aperp) i j
  let e₀ : Fin (k - N) ↪ Fin (k - N) := (Equiv.refl (Fin (k - N))).toEmbedding
  have hfib : ∀ u : Fin k → F, cellFiberCount (boxplus Gf A.rowspaceEval) u =
      subtupleFiberCount Mf e₀ (Aperp.vecMul u) :=
    cellFiberCount_boxplus_rowspaceEval_eq G hNk hA_row hlin hspan
  change IsRowColFactorialDesign (boxplus Gf A.rowspaceEval) ↔ IsStrengthOA (k - N) Mf
  have hsurj : Function.Surjective Aperp.vecMul := hlin.vecMul_surjective
  have hF_pos : 0 < Fintype.card F := Fintype.card_pos
  have hFN_pos : 0 < Fintype.card (Fin N → F) := Fintype.card_pos
  have hpowN_pos : 0 < Fintype.card F ^ N := Nat.pos_of_ne_zero (pow_ne_zero N hF_pos.ne')
  have hcard_FN : Fintype.card (Fin N → F) = Fintype.card F ^ N := by simp
  have hpow_split : Fintype.card F ^ k = Fintype.card F ^ (k - N) * Fintype.card F ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hNk]
  rw [isRowColFactorialDesign_iff, isStrengthOA_iff]
  refine ⟨fun ⟨hm, _, _, hcell⟩ ↦ ⟨hm, hF_pos, by simp, fun e w ↦ ?_⟩,
    fun ⟨hm, _, _, hoa⟩ ↦ ⟨hm, hFN_pos, hF_pos, fun u ↦ ?_⟩⟩
  · let τ : Fin (k - N) ≃ Fin (k - N) :=
      Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, rfl⟩)
    have he : τ.toEmbedding.trans e₀ = e := rfl
    rw [← he, subtupleFiberCount_reindex]
    obtain ⟨u, hu⟩ := hsurj (w ∘ τ.symm)
    have hu' : Aperp.vecMul u = w ∘ τ.symm := hu
    have hcu := hcell u
    rw [hfib u, hu', hpow_split, hcard_FN, ← mul_assoc] at hcu
    exact Nat.eq_of_mul_eq_mul_right hpowN_pos hcu
  · rw [hfib u, hpow_split, hcard_FN, ← mul_assoc, hoa e₀ (Aperp.vecMul u)]
/-- Coset / nullspace characterization of full-factoriality for `G ⊞ <A>`: over a finite field
`F`, if `A : Matrix (Fin N) (Fin k) F` has rank `N` (`N ≤ k`) and the columns of
`Aperp : Matrix (Fin k) (Fin (k - N)) F` form a basis of `LinearMap.ker A.mulVecLin`, then
`boxplus G A.rowspaceEval` is full-factorial iff `G * Aperp` has strength `k - N`. -/
theorem isRowColFactorialDesign_boxplus_rowspaceEval_iff (hNk : N ≤ k) (hrank : A.rank = N)
    (hlin : LinearIndependent F Aperp.col)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) :
    IsRowColFactorialDesign (boxplus G A.rowspaceEval) ↔ IsStrengthOA (k - N) (G * Aperp) :=
  isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_linearIndependent hNk
    (linearIndependent_row_of_rank_eq hrank) hlin hspan
/-- Spanning-only variant of `isRowColFactorialDesign_boxplus_rowspaceEval_iff`, deducing
`LinearIndependent F Aperp.col` automatically from `A.rank = N` and `hspan`. -/
theorem isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker (hNk : N ≤ k)
    (hrank : A.rank = N)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin) :
    IsRowColFactorialDesign (boxplus G A.rowspaceEval) ↔ IsStrengthOA (k - N) (G * Aperp) :=
  isRowColFactorialDesign_boxplus_rowspaceEval_iff hNk hrank
    (linearIndependent_col_of_span_eq_ker hNk hrank hspan) hspan
/-- Specialization of the nullspace full-factoriality criterion to `sysMatrix` and
`sysNullMatrix`. -/
theorem isRowColFactorialDesign_boxplus_sysMatrix_iff (G : Matrix (Fin m) (Fin k) F) (hNk : N ≤ k)
    (K : Matrix (Fin N) (Fin (k - N)) F) :
    IsRowColFactorialDesign (boxplus G (sysMatrix hNk K).rowspaceEval) ↔
      IsStrengthOA (k - N) (G * sysNullMatrix hNk K) :=
  isRowColFactorialDesign_boxplus_rowspaceEval_iff hNk (rank_sysMatrix hNk K)
    (linearIndependent_col_sysNullMatrix hNk K) (span_col_sysNullMatrix_eq_ker_sysMatrix hNk K)
/-- Nullspace construction of strength-`t` abelian row-column factorial designs: if `G` has
strength `t`, `A : Matrix (Fin N) (Fin k) F` (`N ≤ k`) has rank `N` with strength-`t` rowspace,
`Aperp` spans `LinearMap.ker A.mulVecLin`, and `G * Aperp` has strength `k - N`, then
`boxplus G A.rowspaceEval` satisfies `IsRCFD t`. -/
theorem isRCFD_boxplus_rowspaceEval (hG : IsStrengthOA t G) (hNk : N ≤ k) (hrank : A.rank = N)
    (hA : IsStrengthOA t A.rowspaceEval)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin)
    (hGA : IsStrengthOA (k - N) (G * Aperp)) : IsRCFD t (boxplus G A.rowspaceEval) :=
  (isRCFD_boxplus_iff_isRowColFactorialDesign hG hA).mpr
    ((isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker hNk hrank hspan).mpr hGA)
/-- Parameter existence `ExistsAbelianRCFD k m (|F| ^ N) |F| t` from the nullspace criterion. -/
theorem existsAbelianRCFD_of_nullspace (hG : IsStrengthOA t G) (hNk : N ≤ k)
    (hrank : A.rank = N) (hA : IsStrengthOA t A.rowspaceEval)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin)
    (hGA : IsStrengthOA (k - N) (G * Aperp)) :
    ExistsAbelianRCFD k m (Fintype.card F ^ N) (Fintype.card F) t :=
  ExistsAbelianRCFD.of_field hG hA
    ((isRowColFactorialDesign_boxplus_rowspaceEval_iff_of_span_eq_ker hNk hrank hspan).mpr hGA)
    (Fintype.card_fin m) (by simp) rfl
/-- Parameter existence `ExistsRCFD k m (|F| ^ N) |F| t` from the nullspace criterion. -/
theorem existsRCFD_of_nullspace (hG : IsStrengthOA t G) (hNk : N ≤ k) (hrank : A.rank = N)
    (hA : IsStrengthOA t A.rowspaceEval)
    (hspan : Submodule.span F (Set.range Aperp.col) = LinearMap.ker A.mulVecLin)
    (hGA : IsStrengthOA (k - N) (G * Aperp)) :
    ExistsRCFD k m (Fintype.card F ^ N) (Fintype.card F) t :=
  (existsAbelianRCFD_of_nullspace hG hNk hrank hA hspan hGA).existsRCFD
/-- Systematic specialization of `isRCFD_boxplus_rowspaceEval` for `sysMatrix` and
`sysNullMatrix`. -/
theorem isRCFD_boxplus_sysMatrix (hG : IsStrengthOA t G) (hNk : N ≤ k)
    (hA : IsStrengthOA t (sysMatrix hNk K).rowspaceEval)
    (hGA : IsStrengthOA (k - N) (G * sysNullMatrix hNk K)) :
    IsRCFD t (boxplus G (sysMatrix hNk K).rowspaceEval) :=
  isRCFD_boxplus_rowspaceEval hG hNk (rank_sysMatrix hNk K) hA
    (span_col_sysNullMatrix_eq_ker_sysMatrix hNk K) hGA
/-- Systematic specialization yielding `ExistsAbelianRCFD k m (|F| ^ N) |F| t`. -/
theorem existsAbelianRCFD_of_sysMatrix (hG : IsStrengthOA t G) (hNk : N ≤ k)
    (hA : IsStrengthOA t (sysMatrix hNk K).rowspaceEval)
    (hGA : IsStrengthOA (k - N) (G * sysNullMatrix hNk K)) :
    ExistsAbelianRCFD k m (Fintype.card F ^ N) (Fintype.card F) t :=
  existsAbelianRCFD_of_nullspace hG hNk (rank_sysMatrix hNk K) hA
    (span_col_sysNullMatrix_eq_ker_sysMatrix hNk K) hGA
end NullspaceTheorems
end NullspaceCharacterization

/-! ### Benchmark construction 2: `I_8(12, 2^6, 2, 2)` from `OA(12, 8, 2, 2)` and `example1A` -/

namespace RowColFactorialDesign
/-- The `12 × 8` binary strength-`2` orthogonal array `G` whose product with `example2Aperp` has
strength `2`. -/
def example2G : Matrix (Fin 12) (Fin 8) (ZMod 2) :=
  Matrix.of fun i c ↦
    match i.val with
    | 0 => 0
    | 1 => ![0, 0, 0, 1, 1, 1, 0, 1] c | 2 => ![1, 0, 0, 0, 1, 1, 1, 0] c
    | 3 => ![0, 1, 0, 0, 0, 1, 1, 1] c | 4 => ![1, 0, 1, 0, 0, 0, 1, 1] c
    | 5 => ![1, 1, 0, 1, 0, 0, 0, 1] c | 6 => ![0, 1, 1, 0, 1, 0, 0, 0] c
    | 7 => ![1, 0, 1, 1, 0, 1, 0, 0] c | 8 => ![1, 1, 0, 1, 1, 0, 1, 0] c
    | 9 => ![1, 1, 1, 0, 1, 1, 0, 1] c | 10 => ![0, 1, 1, 1, 0, 1, 1, 0] c
    | _ => ![0, 0, 1, 1, 1, 0, 1, 1] c
lemma example2G_def : example2G = Matrix.of fun i c ↦
    match i.val with
    | 0 => 0
    | 1 => ![0, 0, 0, 1, 1, 1, 0, 1] c | 2 => ![1, 0, 0, 0, 1, 1, 1, 0] c
    | 3 => ![0, 1, 0, 0, 0, 1, 1, 1] c | 4 => ![1, 0, 1, 0, 0, 0, 1, 1] c
    | 5 => ![1, 1, 0, 1, 0, 0, 0, 1] c | 6 => ![0, 1, 1, 0, 1, 0, 0, 0] c
    | 7 => ![1, 0, 1, 1, 0, 1, 0, 0] c | 8 => ![1, 1, 0, 1, 1, 0, 1, 0] c
    | 9 => ![1, 1, 1, 0, 1, 1, 0, 1] c | 10 => ![0, 1, 1, 1, 0, 1, 1, 0] c
    | _ => ![0, 0, 1, 1, 1, 0, 1, 1] c := by rfl
/-- The `8 × 2` systematic nullspace basis matrix `A^\perp = [-example1Kᵀ | I_2]ᵀ` of
`example1A`. -/
def example2Aperp : Matrix (Fin 8) (Fin 2) (ZMod 2) := sysNullMatrix (by decide : 6 ≤ 8) example1K
lemma example2Aperp_def : example2Aperp = sysNullMatrix (by decide : 6 ≤ 8) example1K := by rfl
end RowColFactorialDesign

private lemma isStrengthOA_two_of_forall_pair {m k : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {M : Fin m → Fin k → α} (hm : 0 < m) (hα : 0 < Fintype.card α) (hk : 2 ≤ k)
    (hpair : ∀ (s₁ s₂ : α) (c₁ c₂ : Fin k), c₁ ≠ c₂ →
      (Finset.univ.filter (fun i : Fin m ↦ M i c₁ = s₁ ∧ M i c₂ = s₂)).card *
        Fintype.card α ^ 2 = m) : IsStrengthOA 2 M := by
  refine isStrengthOA_iff.mpr ⟨by simpa using hm, hα, by simpa using hk, fun e w ↦ ?_⟩
  rw [subtupleFiberCount_eq_card_filter]
  have hfin : (Finset.univ.filter (fun i : Fin m ↦ ∀ j : Fin 2, M i (e j) = w j)).card =
      (Finset.univ.filter (fun i : Fin m ↦ M i (e 0) = w 0 ∧ M i (e 1) = w 1)).card := by
    congr 1; ext i; simp [Fin.forall_fin_two]
  rw [hfin, Fintype.card_fin]; exact hpair (w 0) (w 1) (e 0) (e 1) (e.injective.ne (by decide))

/-- `example2G` is a binary orthogonal array `OA(12, 8, 2, 2)`. -/
theorem isStrengthOA_example2G : IsStrengthOA 2 example2G := by
  refine isStrengthOA_two_of_forall_pair (by decide) (by simp) (by decide)
    fun a b c₁ c₂ h ↦ ?_
  rw [ZMod.card 2]; fin_cases a <;> fin_cases b <;> revert c₁ c₂ h <;> decide
/-- `example2G * example2Aperp` is a binary orthogonal array `OA(12, 2, 2, 2)`. -/
theorem isStrengthOA_example2GAperp : IsStrengthOA 2 (example2G * example2Aperp) := by
  refine isStrengthOA_two_of_forall_pair (by decide) (by simp) (by decide)
    fun a b c₁ c₂ h ↦ ?_
  rw [ZMod.card 2]; fin_cases a <;> fin_cases b <;> revert c₁ c₂ h <;> decide
/-- `boxplus example2G example1A.rowspaceEval` is a strength-`2` design of type
$I_8(12, 2^6, 2, 2)$. -/
theorem isRCFD_example2 : IsRCFD 2 (boxplus example2G example1A.rowspaceEval) := by
  have hA : IsStrengthOA 2 (sysMatrix (by decide : 6 ≤ 8) example1K).rowspaceEval := by
    simpa only [example1A_def, sysBinaryMatrix_def] using isStrengthOA_example1A
  have hGA : IsStrengthOA (8 - 6)
      (example2G * sysNullMatrix (by decide : 6 ≤ 8) example1K) := by
    simpa only [example2Aperp_def] using isStrengthOA_example2GAperp
  simpa only [example1A_def, sysBinaryMatrix_def] using
    isRCFD_boxplus_sysMatrix isStrengthOA_example2G (by decide : 6 ≤ 8) hA hGA
/-- Existence of an abelian row-column factorial design of type $I_8(12, 2^6, 2, 2)$. -/
theorem existsAbelianRCFD_eight_twelve_sixtyFour : ExistsAbelianRCFD 8 12 (2 ^ 6) 2 2 := by
  have hA : IsStrengthOA 2 (sysMatrix (by decide : 6 ≤ 8) example1K).rowspaceEval := by
    simpa only [example1A_def, sysBinaryMatrix_def] using isStrengthOA_example1A
  have hGA : IsStrengthOA (8 - 6)
      (example2G * sysNullMatrix (by decide : 6 ≤ 8) example1K) := by
    simpa only [example2Aperp_def] using isStrengthOA_example2GAperp
  simpa only [ZMod.card 2] using
    existsAbelianRCFD_of_sysMatrix isStrengthOA_example2G (by decide : 6 ≤ 8) hA hGA
/-- Existence of a row-column factorial design of type $I_8(12, 2^6, 2, 2)$. -/
theorem existsRCFD_eight_twelve_sixtyFour : ExistsRCFD 8 12 (2 ^ 6) 2 2 :=
  existsAbelianRCFD_eight_twelve_sixtyFour.existsRCFD

/-! ### Polynomial / block-matrix construction of abelian designs `I_k(q^M, q^N, q, t)` -/

section PolynomialBlockConstruction
variable {F : Type*} [Field F] [Fintype F] {k M N q t : ℕ}
  {A : Matrix (Fin k) (Fin M) F} {B : Matrix (Fin k) (Fin N) F}

private lemma isRowColFactorialDesign_boxplus_transpose_rowspaceEval
    (hlin : LinearIndependent F (Matrix.fromCols A B).row) :
    IsRowColFactorialDesign (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval) := by
  classical
  let L : Matrix (Fin k) (Fin M ⊕ Fin N) F := Matrix.fromCols A B
  have hcol : LinearIndependent F L.transpose.col := hlin
  have hsurj : Function.Surjective L.transpose.vecMul := hcol.vecMul_surjective
  have hbox_eq : ∀ (b : Fin M → F) (c : Fin N → F),
      boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval b c =
        L.transpose.vecMul (Sum.elim b c) := fun b c ↦ by
    ext r; simp [L, Matrix.rowspaceEval_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  let hsum_equiv : ((Fin M → F) × (Fin N → F)) ≃ (Fin M ⊕ Fin N → F) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2, invFun := fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun z ↦ by ext (i | j) <;> rfl }
  have hconst : ∀ v : Fin k → F,
      cellFiberCount (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval) v =
        cellFiberCount (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval) 0 := fun v ↦ by
    obtain ⟨z₀, hz₀⟩ := hsurj v
    have hz₀' : L.transpose.vecMul z₀ = v := hz₀
    have hfib_eq : ∀ w : Fin k → F,
        cellFiberCount (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval) w =
          Nat.card {z : Fin M ⊕ Fin N → F // L.transpose.vecMul z = w} := fun w ↦ by
      rw [cellFiberCount_def]
      exact Nat.card_congr
        { toFun := fun ⟨p, hp⟩ ↦ ⟨hsum_equiv p, (hbox_eq p.1 p.2).symm.trans hp⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨hsum_equiv.symm z,
            (hbox_eq (z ∘ Sum.inl) (z ∘ Sum.inr)).trans (by simpa [hsum_equiv] using hz)⟩
          left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (hsum_equiv.left_inv p)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hsum_equiv.right_inv z) }
    rw [hfib_eq v, hfib_eq 0]
    exact Nat.card_congr
      { toFun := fun ⟨z, hz⟩ ↦ ⟨z - z₀, by rw [Matrix.sub_vecMul, hz, hz₀', sub_self]⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u + z₀, by rw [Matrix.add_vecMul, hu, hz₀', zero_add]⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_add_cancel z z₀)
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (add_sub_cancel_right u z₀) }
  have hsum := sum_cellFiberCount (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval)
  rw [Finset.sum_congr rfl fun v _ ↦ hconst v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm (Fintype.card F ^ k)] at hsum
  exact isRowColFactorialDesign_iff.mpr ⟨Fintype.card_pos, Fintype.card_pos, Fintype.card_pos,
    fun v ↦ (hconst v).symm ▸ hsum⟩

/-- Explicit `IsRCFD t` construction from `t`-independent row blocks `A, B` with linearly
independent rows in `Matrix.fromCols A B`. -/
theorem isRCFD_boxplus_transpose_rowspaceEval
    (hlin : LinearIndependent F (Matrix.fromCols A B).row)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    IsRCFD t (boxplus A.transpose.rowspaceEval B.transpose.rowspaceEval) :=
  (isRCFD_boxplus_iff_isRowColFactorialDesign
    (A.transpose.isStrengthOA_rowspaceEval_iff_isTIndependent_col.mpr hA)
    (B.transpose.isStrengthOA_rowspaceEval_iff_isTIndependent_col.mpr hB)).mpr
    (isRowColFactorialDesign_boxplus_transpose_rowspaceEval hlin)
/-- Linear-independence version of the block-matrix abelian existence theorem over `F`. -/
theorem existsAbelianRCFD_of_tIndependent_row_of_linearIndependent
    (hlin : LinearIndependent F (Matrix.fromCols A B).row)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsAbelianRCFD k (Fintype.card F ^ M) (Fintype.card F ^ N) (Fintype.card F) t :=
  ExistsAbelianRCFD.of_field
    (A.transpose.isStrengthOA_rowspaceEval_iff_isTIndependent_col.mpr hA)
    (B.transpose.isStrengthOA_rowspaceEval_iff_isTIndependent_col.mpr hB)
    (isRowColFactorialDesign_boxplus_transpose_rowspaceEval hlin) (by simp) (by simp) rfl
/-- Block-matrix existence theorem: if `(Matrix.fromCols A B).rank = k` and `A.row`, `B.row` are
`t`-independent over a finite field `F`, then `ExistsAbelianRCFD k (|F|^M) (|F|^N) |F| t`. -/
theorem existsAbelianRCFD_of_tIndependent_matrices (hrank : (Matrix.fromCols A B).rank = k)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsAbelianRCFD k (Fintype.card F ^ M) (Fintype.card F ^ N) (Fintype.card F) t :=
  existsAbelianRCFD_of_tIndependent_row_of_linearIndependent
    ((Matrix.fromCols A B).linearIndependent_row_iff_rank_eq_card.mpr (by simpa using hrank)) hA hB
/-- Non-abelian `ExistsRCFD` corollary of `existsAbelianRCFD_of_tIndependent_matrices`. -/
theorem existsRCFD_of_tIndependent_matrices (hrank : (Matrix.fromCols A B).rank = k)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsRCFD k (Fintype.card F ^ M) (Fintype.card F ^ N) (Fintype.card F) t :=
  (existsAbelianRCFD_of_tIndependent_matrices hrank hA hB).existsRCFD
/-- Cardinality-parameterized linear-independence block-matrix abelian existence (`|F| = q`). -/
theorem existsAbelianRCFD_of_tIndependent_row_of_card_eq (hF : Fintype.card F = q)
    (hlin : LinearIndependent F (Matrix.fromCols A B).row)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsAbelianRCFD k (q ^ M) (q ^ N) q t := by
  subst hF; exact existsAbelianRCFD_of_tIndependent_row_of_linearIndependent hlin hA hB
/-- Cardinality-parameterized block-matrix abelian existence (`|F| = q`): `(Matrix.fromCols A B)`
of rank `k` with `t`-independent `A.row, B.row` gives `ExistsAbelianRCFD k (q^M) (q^N) q t`. -/
theorem existsAbelianRCFD_of_tIndependent_matrices_of_card_eq (hF : Fintype.card F = q)
    (hrank : (Matrix.fromCols A B).rank = k)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsAbelianRCFD k (q ^ M) (q ^ N) q t := by
  subst hF; exact existsAbelianRCFD_of_tIndependent_matrices hrank hA hB
/-- Cardinality-parameterized `ExistsRCFD` corollary (`Fintype.card F = q`). -/
theorem existsRCFD_of_tIndependent_matrices_of_card_eq (hF : Fintype.card F = q)
    (hrank : (Matrix.fromCols A B).rank = k)
    (hA : IsTIndependent F t A.row) (hB : IsTIndependent F t B.row) :
    ExistsRCFD k (q ^ M) (q ^ N) q t :=
  (existsAbelianRCFD_of_tIndependent_matrices_of_card_eq hF hrank hA hB).existsRCFD
end PolynomialBlockConstruction

end Papers.arxiv_2207_02397
