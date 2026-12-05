module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichen Liao, Zihao Wang, Jing Chen, Bo Bai,
   Shi Jin, Hao Wu, "Fast Sinkhorn II: Collinear Triangular Matrix and Linear Time Accurate
   Computation of Optimal Transport", arXiv:2206.09049, https://arxiv.org/abs/2206.09049, DOI:
   https://doi.org/10.1007/s10915-023-02403-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Collinear Triangular Matrices: Representations and Recursive Multiplication

This module formalizes lower-collinear triangular (L-CoLT), upper-collinear triangular (U-CoLT),
and sum collinear triangular (CoLT) matrices under standard Lean axioms, including their vector
parametrizations, column collinearity, and $O(N)$ recursive matrix-vector multiplications.

## Main declarations

* `Papers.«arxiv-2206.09049».lColtMatrix`, `uColtMatrix`, `coltMatrix`: vector parametrizations of
  L-CoLT, U-CoLT, and CoLT matrices by diagonal/superdiagonal and ratio vectors.
* `Papers.«arxiv-2206.09049».lColtSet`, `uColtSet`, `coltSet`, `lColtStrictRatioSet`,
  `uColtStrictRatioSet`, `lColtSet_ratio_eq`, `uColtSet_ratio_eq`: collinear triangular matrix
  sets $\mathcal{C}_L^N$, $\mathcal{C}_U^N$, $\mathcal{C}^N$, and strict nonzero-denominator
  subsets.
* `Papers.«arxiv-2206.09049».mem_lColtSet_iff_exists_lColtMatrix`,
  `mem_uColtSet_iff_exists_uColtMatrix`, `eq_and_eq_of_mem_lColtSet_of_mem_uColtSet_of_add_eq`:
  vector representations and unique lower/strictly-upper decomposition on $\mathcal{C}^N$.
* `Papers.«arxiv-2206.09049».collinear_div_iff`, `lColtMatrix_col_ratio_eq`,
  `uColtMatrix_col_ratio_eq`: equivalence between row-ratio and column-ratio collinearity.
* `Papers.«arxiv-2206.09049».lcmv`, `ucmv`, `cmv`, `lcmv_eq_mulVec`, `ucmv_eq_mulVec`,
  `cmv_eq_mulVec`: $O(N)$ forward and backward linear recurrences computing `M *ᵥ y`.

## Source correspondence

* Section 3.1 (`\label{sec:ctm}`):
  - Definition 3.1 (`\label{def:colt}`, `\label{eqn:coltdef}`, `\label{eqn:ucoltdef}`):
    `lColtSet`, `lColtStrictRatioSet`, `uColtSet`, `uColtStrictRatioSet`.
  - Column collinearity display (lines 185–188): `collinear_div_iff`, `lColtMatrix_col_ratio_eq`,
    `uColtMatrix_col_ratio_eq`.
  - Theorem 3.2 (`\label{thm:c1}`) and matrix displays (lines 199–226): `lColtMatrix`,
    `uColtMatrix`, `mem_lColtSet_iff_exists_lColtMatrix`, `mem_uColtSet_iff_exists_uColtMatrix`.
  - Equation (`\label{eqn:mv_summation}`), Algorithm 2 (`\label{alg:LC}`), and Algorithm 3
    (`\label{alg:UC}`): `lcmv`, `lcmv_eq_mulVec`, `ucmv`, `ucmv_eq_mulVec`.
  - Definition 3.3 (`\label{eqn:sumset}`) and Algorithm 4 (`\label{alg:recursion1d}`):
    `coltSet`, `coltMatrix`, `cmv`, `cmv_eq_mulVec`.
-/

public section

namespace Papers.arxiv_2206_09049

open scoped Matrix

/-! ### Vector parametrizations of L-CoLT and U-CoLT matrices -/

/-- Lower-collinear triangular matrix parametrized by diagonal `γ : Fin N → ℝ` and ratio vector
`r : Fin (N - 1) → ℝ`, with $(i, j)$-entry $\gamma_j \prod_{k=j}^{i-1} r_k$ for $j \le i$. -/
def lColtMatrix {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if j ≤ i then γ j * ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1), r k
    else 0

theorem lColtMatrix_def {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    lColtMatrix γ r = Matrix.of fun i j ↦
      if j ≤ i then
        γ j * ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1), r k
      else 0 := by rfl

theorem lColtMatrix_apply {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i j : Fin N) :
    lColtMatrix γ r i j =
      if j ≤ i then
        γ j * ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1), r k
      else 0 := by rfl

/-- Lower-triangular entry formula for `lColtMatrix γ r` when `j ≤ i`. -/
theorem lColtMatrix_apply_of_le {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) {i j : Fin N}
    (h : j ≤ i) : lColtMatrix γ r i j =
      γ j * ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1), r k := by
  simp [lColtMatrix_apply, h]

@[simp, grind =]
theorem lColtMatrix_apply_of_lt {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) {i j : Fin N}
    (h : i < j) : lColtMatrix γ r i j = 0 := by
  rw [lColtMatrix_apply, ite_eq_right_iff]; exact fun hle ↦ absurd h (not_lt_of_ge hle)

@[simp, grind =]
theorem lColtMatrix_apply_diag {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin N) :
    lColtMatrix γ r i i = γ i := by
  rw [lColtMatrix_apply_of_le γ r le_rfl]
  have hemp : Finset.univ.filter (fun k : Fin (N - 1) ↦ i.1 ≤ k.1 ∧ k.1 < i.1) = ∅ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hemp, Finset.prod_empty, mul_one]

@[simp, grind =]
theorem diag_lColtMatrix {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    (lColtMatrix γ r).diag = γ := funext (lColtMatrix_apply_diag γ r)

/-- Every matrix of the form `lColtMatrix γ r` is lower triangular. -/
theorem isLowerTriangular_lColtMatrix {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    (lColtMatrix γ r).IsLowerTriangular := fun _ _ hij ↦ lColtMatrix_apply_of_lt γ r hij

/-- Adjacent-row recurrence for `lColtMatrix`: in column `j` with `j.1 ≤ i.1`, row `i + 1` equals
`r i` times row `i`. -/
theorem lColtMatrix_succ_row {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ)
    (i : Fin (N - 1)) (j : Fin N) (hj : j.1 ≤ i.1) :
    lColtMatrix γ r ⟨i.1 + 1, by omega⟩ j = r i * lColtMatrix γ r ⟨i.1, by omega⟩ j := by
  rw [lColtMatrix_apply_of_le γ r (Fin.mk_le_mk.mpr (by omega)),
    lColtMatrix_apply_of_le γ r (Fin.mk_le_mk.mpr hj)]
  set s := Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1)
  have hi_notMem : i ∉ s := by simp [s]
  have hfilter :
      Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1 + 1) = insert i s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [hfilter, Finset.prod_insert hi_notMem]; ring

@[simp, grind =]
theorem lColtMatrix_apply_subdiag {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    lColtMatrix γ r ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = γ ⟨i.1, by omega⟩ * r i := by
  rw [lColtMatrix_succ_row γ r i ⟨i.1, by omega⟩ le_rfl, lColtMatrix_apply_diag, mul_comm]

/-- A lower triangular matrix is uniquely determined as `lColtMatrix γ r` by its diagonal `γ` and
adjacent-row step factors `r`. -/
theorem eq_lColtMatrix_of_step {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {γ : Fin N → ℝ} {r : Fin (N - 1) → ℝ}
    (hupper : ∀ i j : Fin N, i < j → M i j = 0) (hdiag : ∀ i : Fin N, M i i = γ i)
    (hstep : ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
      M ⟨i.1 + 1, by omega⟩ j = r i * M ⟨i.1, by omega⟩ j) :
    M = lColtMatrix γ r := by
  have haux : ∀ (d : ℕ) (j : Fin N) (hjd : j.1 + d < N),
      M ⟨j.1 + d, hjd⟩ j = lColtMatrix γ r ⟨j.1 + d, hjd⟩ j := by
    intro d; induction d with
    | zero =>
      intro j hjd
      have hj : (⟨j.1 + 0, hjd⟩ : Fin N) = j := Fin.ext (Nat.add_zero j.1)
      rw [hj, hdiag j, lColtMatrix_apply_diag]
    | succ d ih =>
      intro j hjd
      let i' : Fin (N - 1) := ⟨j.1 + d, by omega⟩
      have h1 : (⟨j.1 + (d + 1), hjd⟩ : Fin N) = ⟨i'.1 + 1, by omega⟩ :=
        Fin.ext (Nat.add_assoc j.1 d 1).symm
      rw [h1, hstep i' j (Nat.le_add_right j.1 d), ih j (by omega),
        ← lColtMatrix_succ_row γ r i' j (Nat.le_add_right j.1 d)]
  ext i j; rcases le_or_gt j i with hle | hlt
  · have hij : (⟨j.1 + (i.1 - j.1), by omega⟩ : Fin N) = i := Fin.ext (Nat.add_sub_of_le hle)
    rw [← hij]; exact haux (i.1 - j.1) j (by omega)
  · rw [hupper i j hlt, lColtMatrix_apply_of_lt γ r hlt]

/-- Strictly upper-collinear triangular matrix parametrized by superdiagonal `γ' : Fin (N - 1) → ℝ`
and ratio vector `r' : Fin (N - 2) → ℝ`, with $(i, j)$-entry $\gamma'_{j-1} \prod_{k=i}^{j-2} r'_k$
for $i < j$ and $0$ for $j \le i$. -/
def uColtMatrix {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if h : i < j then
      γ' ⟨j.1 - 1, by omega⟩ *
        ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1), r' k
    else 0

theorem uColtMatrix_def {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    uColtMatrix γ' r' = Matrix.of fun i j ↦
      if h : i < j then
        γ' ⟨j.1 - 1, by omega⟩ *
          ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1), r' k
      else 0 := by rfl

theorem uColtMatrix_apply {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i j : Fin N) :
    uColtMatrix γ' r' i j =
      if h : i < j then
        γ' ⟨j.1 - 1, by omega⟩ *
          ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1), r' k
      else 0 := by rfl

/-- Strictly-upper-triangular entry formula for `uColtMatrix γ' r'` when `i < j`. -/
theorem uColtMatrix_apply_of_lt {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    {i j : Fin N} (h : i < j) : uColtMatrix γ' r' i j =
      γ' ⟨j.1 - 1, by omega⟩ *
        ∏ k ∈ Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1), r' k := by
  simp [uColtMatrix_apply, h]

@[simp, grind =]
theorem uColtMatrix_apply_of_le {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    {i j : Fin N} (h : j ≤ i) : uColtMatrix γ' r' i j = 0 := by
  rw [uColtMatrix_apply, dite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt_of_ge h)

/-- Diagonal entries of `uColtMatrix γ' r'` are identically zero. -/
theorem uColtMatrix_diag_eq_zero {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin N) : uColtMatrix γ' r' i i = 0 := uColtMatrix_apply_of_le γ' r' le_rfl

@[simp, grind =]
theorem diag_uColtMatrix {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (uColtMatrix γ' r').diag = 0 := funext (uColtMatrix_diag_eq_zero γ' r')

/-- Every matrix of the form `uColtMatrix γ' r'` is upper triangular. -/
theorem isUpperTriangular_uColtMatrix {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (uColtMatrix γ' r').IsUpperTriangular :=
  fun _ _ hij ↦ uColtMatrix_apply_of_le γ' r' (le_of_lt hij)

@[simp, grind =]
theorem uColtMatrix_apply_superdiag {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin (N - 1)) :
    uColtMatrix γ' r' ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = γ' i := by
  rw [uColtMatrix_apply_of_lt γ' r' (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))]
  have hemp :
      Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < i.1 + 1) = ∅ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  have hi : (⟨(i.1 + 1) - 1, by omega⟩ : Fin (N - 1)) = i := Fin.ext (Nat.add_sub_cancel i.1 1)
  rw [hemp, Finset.prod_empty, mul_one, hi]

/-- Backward adjacent-row recurrence for `uColtMatrix`: for `i : Fin (N - 2)` and `i.1 + 1 < j.1`,
row `i` equals `r' i` times row `i + 1` in column `j`. -/
theorem uColtMatrix_pred_row {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin (N - 2)) (j : Fin N) (hij : i.1 + 1 < j.1) :
    uColtMatrix γ' r' ⟨i.1, by omega⟩ j = r' i * uColtMatrix γ' r' ⟨i.1 + 1, by omega⟩ j := by
  rw [uColtMatrix_apply_of_lt γ' r' (Fin.mk_lt_mk.mpr (by omega)),
    uColtMatrix_apply_of_lt γ' r' (Fin.mk_lt_mk.mpr hij)]
  set s := Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 + 1 ≤ k.1 ∧ k.1 + 1 < j.1)
  have hi_notMem : i ∉ s := by simp [s]
  have hfilter :
      Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1) = insert i s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [hfilter, Finset.prod_insert hi_notMem]; ring

@[simp, grind =]
theorem uColtMatrix_apply_second_superdiag {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (k : Fin (N - 2)) :
    uColtMatrix γ' r' ⟨k.1, by omega⟩ ⟨k.1 + 2, by omega⟩ = γ' ⟨k.1 + 1, by omega⟩ * r' k := by
  rw [uColtMatrix_pred_row γ' r' k ⟨k.1 + 2, by omega⟩ (Nat.lt_succ_self (k.1 + 1))]
  have hg : uColtMatrix γ' r' ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ =
      γ' ⟨k.1 + 1, by omega⟩ := uColtMatrix_apply_superdiag γ' r' ⟨k.1 + 1, by omega⟩
  rw [hg, mul_comm]

/-- A strictly upper triangular matrix is uniquely determined as `uColtMatrix γ' r'` by its
superdiagonal `γ'` and backward adjacent-row step factors `r'`. -/
theorem eq_uColtMatrix_of_step {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {γ' : Fin (N - 1) → ℝ} {r' : Fin (N - 2) → ℝ}
    (hlower : ∀ i j : Fin N, j ≤ i → M i j = 0)
    (hsuper : ∀ i : Fin (N - 1), M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = γ' i)
    (hstep : ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
      M ⟨i.1, by omega⟩ j = r' i * M ⟨i.1 + 1, by omega⟩ j) :
    M = uColtMatrix γ' r' := by
  have haux : ∀ (d : ℕ) (j : Fin N), 1 ≤ j.1 → d ≤ j.1 - 1 →
      M ⟨j.1 - 1 - d, by omega⟩ j = uColtMatrix γ' r' ⟨j.1 - 1 - d, by omega⟩ j := by
    intro d; induction d with
    | zero =>
      intro j hj1 _
      let i₀ : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
      have hi₀ : (⟨j.1 - 1 - 0, by omega⟩ : Fin N) = ⟨i₀.1, by omega⟩ := Fin.ext rfl
      have hj₀ : j = ⟨i₀.1 + 1, by omega⟩ := Fin.ext (by change j.1 = j.1 - 1 + 1; omega)
      calc
        M ⟨j.1 - 1 - 0, by omega⟩ j = M ⟨i₀.1, by omega⟩ ⟨i₀.1 + 1, by omega⟩ := by
          rw [hi₀, ← hj₀]
        _ = γ' i₀ := hsuper i₀
        _ = uColtMatrix γ' r' ⟨i₀.1, by omega⟩ ⟨i₀.1 + 1, by omega⟩ :=
          (uColtMatrix_apply_superdiag γ' r' i₀).symm
        _ = uColtMatrix γ' r' ⟨j.1 - 1 - 0, by omega⟩ j := by rw [hi₀, ← hj₀]
    | succ d ih =>
      intro j hj1 hd
      let k₀ : Fin (N - 2) := ⟨j.1 - 1 - (d + 1), by omega⟩
      have hk_lt : k₀.1 + 1 < j.1 := by change j.1 - 1 - (d + 1) + 1 < j.1; omega
      have hk0 : (⟨j.1 - 1 - (d + 1), by omega⟩ : Fin N) = ⟨k₀.1, by omega⟩ := Fin.ext rfl
      have hk1 : (⟨k₀.1 + 1, by omega⟩ : Fin N) = ⟨j.1 - 1 - d, by omega⟩ :=
        Fin.ext (by change j.1 - 1 - (d + 1) + 1 = j.1 - 1 - d; omega)
      rw [hk0, hstep k₀ j hk_lt, uColtMatrix_pred_row γ' r' k₀ j hk_lt, hk1, ih j hj1 (by omega)]
  ext i j; rcases le_or_gt j i with hle | hlt
  · rw [hlower i j hle, uColtMatrix_apply_of_le γ' r' hle]
  · have hlt_val : i.1 < j.1 := hlt
    have hij : (⟨j.1 - 1 - (j.1 - 1 - i.1), by omega⟩ : Fin N) = i :=
      Fin.ext (by change j.1 - 1 - (j.1 - 1 - i.1) = i.1; omega)
    rw [← hij]; exact haux (j.1 - 1 - i.1) j (by omega) (Nat.sub_le (j.1 - 1) i.1)

/-! ### Collinear triangular matrix sets and vector representation -/

/-- Set $\mathcal{C}_L^N$ of $N \times N$ lower-collinear triangular matrices, with adjacent-row
relation $M_{i+1,j} = r_i M_{i,j}$ ($j \le i$) for $r \in (\mathbb{R} \setminus \{0\})^{N-1}$. -/
def lColtSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | (∀ i j : Fin N, i < j → M i j = 0) ∧
    ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
      ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
        M ⟨i.1 + 1, by omega⟩ j = r i * M ⟨i.1, by omega⟩ j}

theorem lColtSet_def (N : ℕ) :
    lColtSet N = {M | (∀ i j : Fin N, i < j → M i j = 0) ∧
      ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
        ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
          M ⟨i.1 + 1, by omega⟩ j = r i * M ⟨i.1, by omega⟩ j} := by rfl

@[simp, grind =]
theorem mem_lColtSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ lColtSet N ↔ (∀ i j : Fin N, i < j → M i j = 0) ∧
      ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
        ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
          M ⟨i.1 + 1, by omega⟩ j = r i * M ⟨i.1, by omega⟩ j := by rfl

/-- When $M_{i,j} \ne 0$ ($j \le i$), $M_{i+1,j} = r_i M_{i,j}$ gives
$M_{i+1,j} / M_{i,j} = r_i$. -/
theorem lColtSet_ratio_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {r : Fin (N - 1) → ℝ}
    (hstep : ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
      M ⟨i.1 + 1, by omega⟩ j = r i * M ⟨i.1, by omega⟩ j)
    (i : Fin (N - 1)) (j : Fin N) (hj : j.1 ≤ i.1) (hM : M ⟨i.1, by omega⟩ j ≠ 0) :
    M ⟨i.1 + 1, by omega⟩ j / M ⟨i.1, by omega⟩ j = r i := by
  rw [hstep i j hj, mul_div_cancel_right₀ (r i) hM]

/-- Strict nonzero-denominator subset of $\mathcal{C}_L^N$ requiring $M_{i,j} \ne 0$ and
$M_{i+1,j} / M_{i,j} = r_i$ for all $0 \le j \le i < N - 1$. -/
def lColtStrictRatioSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | (∀ i j : Fin N, i < j → M i j = 0) ∧
    ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
      ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
        M ⟨i.1, by omega⟩ j ≠ 0 ∧ M ⟨i.1 + 1, by omega⟩ j / M ⟨i.1, by omega⟩ j = r i}

theorem lColtStrictRatioSet_def (N : ℕ) :
    lColtStrictRatioSet N = {M | (∀ i j : Fin N, i < j → M i j = 0) ∧
      ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
        ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
          M ⟨i.1, by omega⟩ j ≠ 0 ∧ M ⟨i.1 + 1, by omega⟩ j / M ⟨i.1, by omega⟩ j = r i} := by rfl

@[simp, grind =]
theorem mem_lColtStrictRatioSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ lColtStrictRatioSet N ↔ (∀ i j : Fin N, i < j → M i j = 0) ∧
      ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧
        ∀ (i : Fin (N - 1)) (j : Fin N), j.1 ≤ i.1 →
          M ⟨i.1, by omega⟩ j ≠ 0 ∧ M ⟨i.1 + 1, by omega⟩ j / M ⟨i.1, by omega⟩ j = r i := by rfl

/-- Every matrix in `lColtStrictRatioSet N` belongs to `lColtSet N`. -/
theorem lColtStrictRatioSet_subset_lColtSet (N : ℕ) : lColtStrictRatioSet N ⊆ lColtSet N := by
  rintro M ⟨hupper, r, hr, hratio⟩
  exact ⟨hupper, r, hr, fun i j hj ↦ (div_eq_iff (hratio i j hj).1).mp (hratio i j hj).2⟩

/-- Set $\mathcal{C}_U^N$ of $N \times N$ strictly upper-collinear triangular matrices, with
$M_{i,j} = r'_i M_{i+1,j}$ ($i + 1 < j$) for $r' \in (\mathbb{R} \setminus \{0\})^{N-2}$. -/
def uColtSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
    ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
      ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
        M ⟨i.1, by omega⟩ j = r' i * M ⟨i.1 + 1, by omega⟩ j}

theorem uColtSet_def (N : ℕ) :
    uColtSet N = {M | (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
      ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
        ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
          M ⟨i.1, by omega⟩ j = r' i * M ⟨i.1 + 1, by omega⟩ j} := by rfl

@[simp, grind =]
theorem mem_uColtSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ uColtSet N ↔ (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
      ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
        ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
          M ⟨i.1, by omega⟩ j = r' i * M ⟨i.1 + 1, by omega⟩ j := by rfl

/-- Whenever $M_{i+1,j} \ne 0$ ($i + 1 < j$), $M_{i,j} = r'_i M_{i+1,j}$ yields
$M_{i,j} / M_{i+1,j} = r'_i$. -/
theorem uColtSet_ratio_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {r' : Fin (N - 2) → ℝ}
    (hstep : ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
      M ⟨i.1, by omega⟩ j = r' i * M ⟨i.1 + 1, by omega⟩ j)
    (i : Fin (N - 2)) (j : Fin N) (hij : i.1 + 1 < j.1) (hM : M ⟨i.1 + 1, by omega⟩ j ≠ 0) :
    M ⟨i.1, by omega⟩ j / M ⟨i.1 + 1, by omega⟩ j = r' i := by
  rw [hstep i j hij, mul_div_cancel_right₀ _ hM]

/-- Strict nonzero-denominator subset of $\mathcal{C}_U^N$ requiring $M_{i+1,j} \ne 0$ and
$M_{i,j} / M_{i+1,j} = r'_i$ for all $0 \le i$ with $i + 1 < j < N$. -/
def uColtStrictRatioSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
    ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
      ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
        M ⟨i.1 + 1, by omega⟩ j ≠ 0 ∧ M ⟨i.1, by omega⟩ j / M ⟨i.1 + 1, by omega⟩ j = r' i}

theorem uColtStrictRatioSet_def (N : ℕ) :
    uColtStrictRatioSet N = {M | (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
      ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
        ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
          M ⟨i.1 + 1, by omega⟩ j ≠ 0 ∧
            M ⟨i.1, by omega⟩ j / M ⟨i.1 + 1, by omega⟩ j = r' i} := by rfl

@[simp, grind =]
theorem mem_uColtStrictRatioSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ uColtStrictRatioSet N ↔ (∀ i j : Fin N, j ≤ i → M i j = 0) ∧
      ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
        ∀ (i : Fin (N - 2)) (j : Fin N), i.1 + 1 < j.1 →
          M ⟨i.1 + 1, by omega⟩ j ≠ 0 ∧
            M ⟨i.1, by omega⟩ j / M ⟨i.1 + 1, by omega⟩ j = r' i := by rfl

/-- Every matrix in `uColtStrictRatioSet N` belongs to `uColtSet N`. -/
theorem uColtStrictRatioSet_subset_uColtSet (N : ℕ) : uColtStrictRatioSet N ⊆ uColtSet N := by
  rintro M ⟨hlower, r', hr', hratio⟩
  exact ⟨hlower, r', hr', fun i j hij ↦ (div_eq_iff (hratio i j hij).1).mp (hratio i j hij).2⟩

/-- For any diagonal `γ` and entrywise nonzero `r`, `lColtMatrix γ r` belongs to `lColtSet N`. -/
theorem lColtMatrix_mem_lColtSet {N : ℕ} (γ : Fin N → ℝ) {r : Fin (N - 1) → ℝ}
    (hr : ∀ k, r k ≠ 0) : lColtMatrix γ r ∈ lColtSet N :=
  ⟨fun _ _ hlt ↦ lColtMatrix_apply_of_lt γ r hlt, r, hr, lColtMatrix_succ_row γ r⟩

/-- Vector representation of lower-collinear triangular matrices: `M ∈ lColtSet N` iff
`M = lColtMatrix M.diag r` for some entrywise nonzero `r : Fin (N - 1) → ℝ`. -/
theorem mem_lColtSet_iff_exists_lColtMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ lColtSet N ↔ ∃ r : Fin (N - 1) → ℝ, (∀ k, r k ≠ 0) ∧ M = lColtMatrix M.diag r :=
  ⟨fun ⟨hupper, r, hr, hstep⟩ ↦ ⟨r, hr, eq_lColtMatrix_of_step hupper (fun _ ↦ rfl) hstep⟩,
    fun ⟨_, hr, hM⟩ ↦ hM ▸ lColtMatrix_mem_lColtSet M.diag hr⟩

/-- For any superdiagonal `γ'` and entrywise nonzero `r'`, `uColtMatrix γ' r' ∈ uColtSet N`. -/
theorem uColtMatrix_mem_uColtSet {N : ℕ} (γ' : Fin (N - 1) → ℝ) {r' : Fin (N - 2) → ℝ}
    (hr' : ∀ k, r' k ≠ 0) : uColtMatrix γ' r' ∈ uColtSet N :=
  ⟨fun _ _ hle ↦ uColtMatrix_apply_of_le γ' r' hle, r', hr', uColtMatrix_pred_row γ' r'⟩

/-- Vector representation of upper-collinear triangular matrices: `M ∈ uColtSet N` iff
`M = uColtMatrix γ' r'` for its superdiagonal `γ'` and some entrywise nonzero `r'`. -/
theorem mem_uColtSet_iff_exists_uColtMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ uColtSet N ↔ ∃ r' : Fin (N - 2) → ℝ, (∀ k, r' k ≠ 0) ∧
      M = uColtMatrix (fun i : Fin (N - 1) ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) r' :=
  ⟨fun ⟨hlower, r', hr', hstep⟩ ↦ ⟨r', hr', eq_uColtMatrix_of_step hlower (fun _ ↦ rfl) hstep⟩,
    fun ⟨_, hr', hM⟩ ↦ hM ▸ uColtMatrix_mem_uColtSet _ hr'⟩

/-- Equivalence between equality of adjacent-column ratios and cross-row ratios for real numbers
with nonzero denominators. -/
theorem collinear_div_iff {a b c d : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a / c = b / d := by
  rw [div_eq_div_iff hb hd, div_eq_div_iff hc hd, mul_comm c b]

/-- Adjacent-column step identity for `lColtMatrix` when `j.1 + 1 ≤ i.1`. -/
theorem lColtMatrix_succ_col_mul {N : ℕ} (γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ)
    (i : Fin N) (j : Fin (N - 1)) (hij : j.1 + 1 ≤ i.1) :
    lColtMatrix γ r i ⟨j.1, by omega⟩ * γ ⟨j.1 + 1, by omega⟩ =
      lColtMatrix γ r i ⟨j.1 + 1, by omega⟩ * (γ ⟨j.1, by omega⟩ * r j) := by
  rw [lColtMatrix_apply_of_le γ r (Fin.mk_le_mk.mpr (by omega)),
    lColtMatrix_apply_of_le γ r (Fin.mk_le_mk.mpr hij)]
  set s := Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 + 1 ≤ k.1 ∧ k.1 < i.1)
  have hj_notMem : j ∉ s := by simp [s]
  have hfilter :
      Finset.univ.filter (fun k : Fin (N - 1) ↦ j.1 ≤ k.1 ∧ k.1 < i.1) = insert j s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
      Fin.ext_iff]; omega
  rw [hfilter, Finset.prod_insert hj_notMem]; ring

/-- Column collinearity for `lColtMatrix`: when `γ` and `r` are entrywise nonzero, adjacent-column
ratios in rows `i` and `k` (`j + 1 ≤ i, k`) coincide, and cross-row ratios coincide. -/
theorem lColtMatrix_col_ratio_eq {N : ℕ} {γ : Fin N → ℝ} {r : Fin (N - 1) → ℝ}
    (hγ : ∀ m, γ m ≠ 0) (hr : ∀ m, r m ≠ 0) (i k : Fin N) (j : Fin (N - 1))
    (hi : j.1 + 1 ≤ i.1) (hk : j.1 + 1 ≤ k.1) :
    let j₀ : Fin N := ⟨j.1, by omega⟩
    let j₁ : Fin N := ⟨j.1 + 1, by omega⟩
    lColtMatrix γ r i j₀ / lColtMatrix γ r i j₁ = lColtMatrix γ r k j₀ / lColtMatrix γ r k j₁ ∧
      lColtMatrix γ r i j₀ / lColtMatrix γ r k j₀ =
        lColtMatrix γ r i j₁ / lColtMatrix γ r k j₁ := by
  intro j₀ j₁
  have hne : ∀ m c : Fin N, c ≤ m → lColtMatrix γ r m c ≠ 0 := fun m c hcm ↦ by
    rw [lColtMatrix_apply_of_le γ r hcm]
    exact mul_ne_zero (hγ c) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hr q)
  have hij₁ : lColtMatrix γ r i j₁ ≠ 0 := hne i j₁ (Fin.mk_le_mk.mpr hi)
  have hkj₀ : lColtMatrix γ r k j₀ ≠ 0 := hne k j₀ (Fin.mk_le_mk.mpr (by omega))
  have hkj₁ : lColtMatrix γ r k j₁ ≠ 0 := hne k j₁ (Fin.mk_le_mk.mpr hk)
  have hcol : lColtMatrix γ r i j₀ / lColtMatrix γ r i j₁ =
      lColtMatrix γ r k j₀ / lColtMatrix γ r k j₁ := by
    rw [div_eq_div_iff hij₁ hkj₁]
    have h1 := lColtMatrix_succ_col_mul γ r i j hi
    have h2 := lColtMatrix_succ_col_mul γ r k j hk
    refine mul_right_cancel₀ (mul_ne_zero (hγ j₁) (mul_ne_zero (hγ j₀) (hr j))) ?_
    calc
      (lColtMatrix γ r i j₀ * lColtMatrix γ r k j₁) * (γ j₁ * (γ j₀ * r j))
          = (lColtMatrix γ r i j₀ * γ j₁) * (lColtMatrix γ r k j₁ * (γ j₀ * r j)) := by ring
      _ = (lColtMatrix γ r i j₁ * (γ j₀ * r j)) * (lColtMatrix γ r k j₀ * γ j₁) := by rw [h1, ← h2]
      _ = (lColtMatrix γ r k j₀ * lColtMatrix γ r i j₁) * (γ j₁ * (γ j₀ * r j)) := by ring
  exact ⟨hcol, (collinear_div_iff hij₁ hkj₀ hkj₁).mp hcol⟩

/-- Adjacent-column step identity for `uColtMatrix` when `i.1 < j.1`. -/
theorem uColtMatrix_succ_col_mul {N : ℕ} (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin N) (j : Fin (N - 1)) (hij : i.1 < j.1) :
    uColtMatrix γ' r' i ⟨j.1, by omega⟩ * (γ' j * r' ⟨j.1 - 1, by omega⟩) =
      uColtMatrix γ' r' i ⟨j.1 + 1, by omega⟩ * γ' ⟨j.1 - 1, by omega⟩ := by
  rw [uColtMatrix_apply_of_lt γ' r' (Fin.mk_lt_mk.mpr hij),
    uColtMatrix_apply_of_lt γ' r' (Fin.mk_lt_mk.mpr (by omega))]
  let k₀ : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
  set s := Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1)
  have hk₀_notMem : k₀ ∉ s := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, k₀]; omega
  have hfilter :
      Finset.univ.filter (fun k : Fin (N - 2) ↦ i.1 ≤ k.1 ∧ k.1 + 1 < j.1 + 1) = insert k₀ s := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, k₀,
      Fin.ext_iff]; omega
  have hj1 : (⟨(j.1 + 1) - 1, by omega⟩ : Fin (N - 1)) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
  rw [hfilter, Finset.prod_insert hk₀_notMem, hj1]
  change (γ' ⟨j.1 - 1, _⟩ * ∏ k ∈ s, r' k) * (γ' j * r' k₀) =
    (γ' j * (r' k₀ * ∏ k ∈ s, r' k)) * γ' ⟨j.1 - 1, _⟩
  ring

/-- Column collinearity for `uColtMatrix`: when `γ'` and `r'` are entrywise nonzero, adjacent-column
ratios in rows `i` and `k` (`i, k < j`) coincide, and cross-row ratios coincide. -/
theorem uColtMatrix_col_ratio_eq {N : ℕ} {γ' : Fin (N - 1) → ℝ} {r' : Fin (N - 2) → ℝ}
    (hγ' : ∀ m, γ' m ≠ 0) (hr' : ∀ m, r' m ≠ 0) (i k : Fin N) (j : Fin (N - 1))
    (hi : i.1 < j.1) (hk : k.1 < j.1) :
    let j₀ : Fin N := ⟨j.1, by omega⟩
    let j₁ : Fin N := ⟨j.1 + 1, by omega⟩
    uColtMatrix γ' r' i j₀ / uColtMatrix γ' r' i j₁ =
        uColtMatrix γ' r' k j₀ / uColtMatrix γ' r' k j₁ ∧
      uColtMatrix γ' r' i j₀ / uColtMatrix γ' r' k j₀ =
        uColtMatrix γ' r' i j₁ / uColtMatrix γ' r' k j₁ := by
  intro j₀ j₁
  have hne : ∀ m c : Fin N, m < c → uColtMatrix γ' r' m c ≠ 0 := fun m c hmc ↦ by
    rw [uColtMatrix_apply_of_lt γ' r' hmc]
    exact mul_ne_zero (hγ' _) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hr' q)
  have hij₁ : uColtMatrix γ' r' i j₁ ≠ 0 := hne i j₁ (Fin.mk_lt_mk.mpr (by omega))
  have hkj₀ : uColtMatrix γ' r' k j₀ ≠ 0 := hne k j₀ (Fin.mk_lt_mk.mpr hk)
  have hkj₁ : uColtMatrix γ' r' k j₁ ≠ 0 := hne k j₁ (Fin.mk_lt_mk.mpr (by omega))
  have hcol : uColtMatrix γ' r' i j₀ / uColtMatrix γ' r' i j₁ =
      uColtMatrix γ' r' k j₀ / uColtMatrix γ' r' k j₁ := by
    rw [div_eq_div_iff hij₁ hkj₁]
    have h1 := uColtMatrix_succ_col_mul γ' r' i j hi
    have h2 := uColtMatrix_succ_col_mul γ' r' k j hk
    let r₀ : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
    let g₀ : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
    have hc : (γ' j * r' r₀) * γ' g₀ ≠ 0 := mul_ne_zero (mul_ne_zero (hγ' j) (hr' r₀)) (hγ' g₀)
    refine mul_right_cancel₀ hc ?_
    calc
      (uColtMatrix γ' r' i j₀ * uColtMatrix γ' r' k j₁) * ((γ' j * r' r₀) * γ' g₀)
          = (uColtMatrix γ' r' i j₀ * (γ' j * r' r₀)) * (uColtMatrix γ' r' k j₁ * γ' g₀) := by ring
      _ = (uColtMatrix γ' r' i j₁ * γ' g₀) * (uColtMatrix γ' r' k j₀ * (γ' j * r' r₀)) := by
          rw [h1, ← h2]
      _ = (uColtMatrix γ' r' k j₀ * uColtMatrix γ' r' i j₁) * ((γ' j * r' r₀) * γ' g₀) := by ring
  exact ⟨hcol, (collinear_div_iff hij₁ hkj₀ hkj₁).mp hcol⟩

/-- Set $\mathcal{C}^N = \mathcal{C}_L^N + \mathcal{C}_U^N$ of collinear triangular sum matrices. -/
def coltSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {M | ∃ A ∈ lColtSet N, ∃ B ∈ uColtSet N, M = A + B}

theorem coltSet_def (N : ℕ) :
    coltSet N = {M | ∃ A ∈ lColtSet N, ∃ B ∈ uColtSet N, M = A + B} := by rfl

@[simp, grind =]
theorem mem_coltSet_iff {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ coltSet N ↔ ∃ A ∈ lColtSet N, ∃ B ∈ uColtSet N, M = A + B := by rfl

/-- Any equality of sums of a lower-triangular matrix and a strictly-upper-triangular matrix forces
equality of both summands. -/
theorem eq_and_eq_of_triangular_add_eq {N : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin N) (Fin N) ℝ}
    (hA₁ : ∀ i j : Fin N, i < j → A₁ i j = 0) (hA₂ : ∀ i j : Fin N, i < j → A₂ i j = 0)
    (hB₁ : ∀ i j : Fin N, j ≤ i → B₁ i j = 0) (hB₂ : ∀ i j : Fin N, j ≤ i → B₂ i j = 0)
    (h : A₁ + B₁ = A₂ + B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  have hA : A₁ = A₂ := by
    ext i j; rcases le_or_gt j i with hle | hlt
    · simpa [Matrix.add_apply, hB₁ i j hle, hB₂ i j hle] using congr($h i j)
    · rw [hA₁ i j hlt, hA₂ i j hlt]
  exact ⟨hA, add_left_cancel (hA ▸ h)⟩

/-- Unique direct-sum decomposition of matrices in $\mathcal{C}^N$ into lower-collinear and
strictly-upper-collinear parts. -/
theorem eq_and_eq_of_mem_lColtSet_of_mem_uColtSet_of_add_eq {N : ℕ}
    {A₁ A₂ B₁ B₂ : Matrix (Fin N) (Fin N) ℝ}
    (hA₁ : A₁ ∈ lColtSet N) (hA₂ : A₂ ∈ lColtSet N)
    (hB₁ : B₁ ∈ uColtSet N) (hB₂ : B₂ ∈ uColtSet N) (h : A₁ + B₁ = A₂ + B₂) :
    A₁ = A₂ ∧ B₁ = B₂ :=
  eq_and_eq_of_triangular_add_eq (mem_lColtSet_iff.mp hA₁).1 (mem_lColtSet_iff.mp hA₂).1
    (mem_uColtSet_iff.mp hB₁).1 (mem_uColtSet_iff.mp hB₂).1 h

/-- Four-vector parametrization `lColtMatrix γ r + uColtMatrix γ' r'` of a matrix in
$\mathcal{C}^N = \mathcal{C}_L^N + \mathcal{C}_U^N$. -/
def coltMatrix {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  lColtMatrix γ r + uColtMatrix γ' r'

theorem coltMatrix_def {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    coltMatrix γ γ' r r' = lColtMatrix γ r + uColtMatrix γ' r' := by rfl

theorem coltMatrix_apply {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i j : Fin N) :
    coltMatrix γ γ' r r' i j = lColtMatrix γ r i j + uColtMatrix γ' r' i j := by rfl

/-- On and below the diagonal (`j ≤ i`), `coltMatrix γ γ' r r'` agrees with `lColtMatrix γ r`. -/
theorem coltMatrix_apply_of_le {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) {i j : Fin N} (h : j ≤ i) :
    coltMatrix γ γ' r r' i j = lColtMatrix γ r i j := by
  rw [coltMatrix_apply, uColtMatrix_apply_of_le γ' r' h, add_zero]

/-- Strictly above the diagonal (`i < j`), `coltMatrix γ γ' r r'` agrees with
`uColtMatrix γ' r'`. -/
theorem coltMatrix_apply_of_lt {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) {i j : Fin N} (h : i < j) :
    coltMatrix γ γ' r r' i j = uColtMatrix γ' r' i j := by
  rw [coltMatrix_apply, lColtMatrix_apply_of_lt γ r h, zero_add]

@[simp, grind =]
theorem coltMatrix_apply_diag {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin N) :
    coltMatrix γ γ' r r' i i = γ i := by
  rw [coltMatrix_apply_of_le γ γ' r r' le_rfl, lColtMatrix_apply_diag]

@[simp, grind =]
theorem diag_coltMatrix {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (coltMatrix γ γ' r r').diag = γ := funext (coltMatrix_apply_diag γ γ' r r')

@[simp, grind =]
theorem coltMatrix_apply_superdiag {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin (N - 1)) :
    coltMatrix γ γ' r r' ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = γ' i := by
  rw [coltMatrix_apply_of_lt γ γ' r r' (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)),
    uColtMatrix_apply_superdiag]

@[simp, grind =]
theorem coltMatrix_apply_subdiag {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin (N - 1)) :
    coltMatrix γ γ' r r' ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = γ ⟨i.1, by omega⟩ * r i := by
  rw [coltMatrix_apply_of_le γ γ' r r' (Fin.mk_le_mk.mpr (Nat.le_succ i.1)),
    lColtMatrix_apply_subdiag]

/-- For entrywise nonzero ratio vectors `r` and `r'`, `coltMatrix γ γ' r r' ∈ coltSet N`. -/
theorem coltMatrix_mem_coltSet {N : ℕ} (γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    {r : Fin (N - 1) → ℝ} {r' : Fin (N - 2) → ℝ} (hr : ∀ k, r k ≠ 0) (hr' : ∀ k, r' k ≠ 0) :
    coltMatrix γ γ' r r' ∈ coltSet N :=
  ⟨lColtMatrix γ r, lColtMatrix_mem_lColtSet γ hr,
    uColtMatrix γ' r', uColtMatrix_mem_uColtSet γ' hr', rfl⟩

/-- Every `M ∈ coltSet N` is represented as `coltMatrix` by its diagonal, superdiagonal, and
entrywise nonzero lower and upper ratio vectors. -/
theorem mem_coltSet_iff_exists_coltMatrix {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} :
    M ∈ coltSet N ↔
      ∃ (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ), (∀ k, r k ≠ 0) ∧ (∀ k, r' k ≠ 0) ∧
        M = coltMatrix M.diag
          (fun i : Fin (N - 1) ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) r r' := by
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    obtain ⟨r, hr, hAeq⟩ := mem_lColtSet_iff_exists_lColtMatrix.mp hA
    obtain ⟨r', hr', hBeq⟩ := mem_uColtSet_iff_exists_uColtMatrix.mp hB
    have hdiag : (A + B).diag = A.diag :=
      funext fun i ↦ by simp [(mem_uColtSet_iff.mp hB).1 i i le_rfl]
    have hsuper : ∀ i : Fin (N - 1),
        (A + B) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = B ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ :=
      fun i ↦ by simp [(mem_lColtSet_iff.mp hA).1 _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))]
    exact ⟨r, r', hr, hr', by rw [coltMatrix, hdiag, funext hsuper, ← hAeq, ← hBeq]⟩
  · rintro ⟨r, r', hr, hr', hM⟩
    exact hM ▸ coltMatrix_mem_coltSet _ _ hr hr'

/-! ### Fast $O(N)$ recursive matrix-vector multiplications -/

private def lcmvAux {N : ℕ} (y γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) : (k : ℕ) → k < N → ℝ
  | 0, hk => γ ⟨0, hk⟩ * y ⟨0, hk⟩
  | k + 1, hk => r ⟨k, by omega⟩ * lcmvAux y γ r k (by omega) + γ ⟨k + 1, hk⟩ * y ⟨k + 1, hk⟩

/-- Fast $O(N)$ forward linear recursion computing `lColtMatrix γ r *ᵥ y`, defined by
$p_0 = \gamma_0 y_0$ and $p_{i+1} = r_i p_i + \gamma_{i+1} y_{i+1}$. -/
def lcmv {N : ℕ} (y γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin N) : ℝ :=
  lcmvAux y γ r i.1 i.2

@[simp, grind =]
theorem lcmv_zero {N : ℕ} (hN : 0 < N) (y γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    lcmv y γ r ⟨0, hN⟩ = γ ⟨0, hN⟩ * y ⟨0, hN⟩ := by rfl

/-- Forward step recurrence for `lcmv`: $p_{i+1} = r_i p_i + \gamma_{i+1} y_{i+1}$. -/
@[simp, grind =]
theorem lcmv_succ {N : ℕ} (y γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) (i : Fin (N - 1)) :
    lcmv y γ r ⟨i.1 + 1, by omega⟩ =
      r i * lcmv y γ r ⟨i.1, by omega⟩ + γ ⟨i.1 + 1, by omega⟩ * y ⟨i.1 + 1, by omega⟩ := by rfl

/-- Exactness of the $O(N)$ forward recursion `lcmv`: `lcmv y γ r = lColtMatrix γ r *ᵥ y`. -/
theorem lcmv_eq_mulVec {N : ℕ} (y γ : Fin N → ℝ) (r : Fin (N - 1) → ℝ) :
    lcmv y γ r = lColtMatrix γ r *ᵥ y := by
  have hsum : ∀ i : Fin N, (lColtMatrix γ r *ᵥ y) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1), lColtMatrix γ r i j * y j := by
    intro i; rw [Matrix.mulVec, dotProduct]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [lColtMatrix_apply_of_lt γ r (Fin.mk_lt_mk.mpr (Nat.lt_of_not_ge hj)), zero_mul]
  have haux : ∀ (k : ℕ) (hk : k < N), lcmv y γ r ⟨k, hk⟩ = (lColtMatrix γ r *ᵥ y) ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk; rw [lcmv_zero hk, hsum ⟨0, hk⟩]
      have hfilter : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ 0) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hfilter, Finset.sum_singleton, lColtMatrix_apply_diag]
    | succ k ih =>
      intro hk
      let i₀ : Fin (N - 1) := ⟨k, by omega⟩
      let i₁ : Fin N := ⟨k + 1, hk⟩
      change lcmv y γ r ⟨i₀.1 + 1, hk⟩ = (lColtMatrix γ r *ᵥ y) i₁
      rw [lcmv_succ y γ r i₀, ih (by omega), hsum ⟨i₀.1, by omega⟩, hsum i₁]
      set s := Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k)
      have hi₁_notMem : i₁ ∉ s := by simp [s, i₁]
      have hfilter : Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i₁.1) = insert i₁ s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s, i₁,
          Fin.ext_iff]; omega
      rw [hfilter, Finset.sum_insert hi₁_notMem, lColtMatrix_apply_diag, Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j.1 ≤ i₀.1 := (Finset.mem_filter.mp hj).2
      change r i₀ * (lColtMatrix γ r ⟨i₀.1, _⟩ j * y j) = lColtMatrix γ r ⟨i₀.1 + 1, hk⟩ j * y j
      rw [lColtMatrix_succ_row γ r i₀ j hjk, mul_assoc]
  exact funext fun i ↦ haux i.1 i.2

private def ucmvAux {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    (k : ℕ) → k < N → ℝ
  | 0, _ => 0
  | 1, hk => γ' ⟨N - 2, by omega⟩ * y ⟨N - 1, by omega⟩
  | k + 2, hk =>
    r' ⟨N - 1 - (k + 2), by omega⟩ * ucmvAux y γ' r' (k + 1) (by omega) +
      γ' ⟨N - 1 - (k + 2), by omega⟩ * y ⟨N - (k + 2), by omega⟩

private lemma ucmvAux_congr {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ < N) (hk₂ : k₂ < N) :
    ucmvAux y γ' r' k₁ hk₁ = ucmvAux y γ' r' k₂ hk₂ := by subst h; rfl

/-- Fast $O(N)$ backward linear recursion computing `uColtMatrix γ' r' *ᵥ y`, initialized by
$q_{N-1} = 0$ and $q_{N-2} = \gamma'_{N-2} y_{N-1}$ and updated by
$q_{N-1-k} = r'_{N-1-k} q_{N-k} + \gamma'_{N-1-k} y_{N-k}$ for $2 \le k \le N - 1$. -/
def ucmv {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) (i : Fin N) : ℝ :=
  ucmvAux y γ' r' (N - 1 - i.1) (by omega)

@[simp, grind =]
theorem ucmv_last {N : ℕ} (hN : 0 < N) (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) : ucmv y γ' r' ⟨N - 1, by omega⟩ = 0 :=
  ucmvAux_congr y γ' r' (Nat.sub_self (N - 1)) _ hN

/-- Value of `ucmv y γ' r'` at the penultimate index `N - 2` when `2 ≤ N`. -/
theorem ucmv_penultimate {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r' : Fin (N - 2) → ℝ) :
    ucmv y γ' r' ⟨N - 2, by omega⟩ = γ' ⟨N - 2, by omega⟩ * y ⟨N - 1, by omega⟩ :=
  ucmvAux_congr y γ' r' (k₁ := N - 1 - (N - 2)) (k₂ := 1) (by omega) (by omega) (by omega)

/-- Backward step recurrence for `ucmv` indexed from the last row: for $2 \le k < N$,
$q_{N-1-k} = r'_{N-1-k} q_{N-k} + \gamma'_{N-1-k} y_{N-k}$. -/
theorem ucmv_step {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (k : ℕ) (hk2 : 2 ≤ k) (hkN : k < N) :
    ucmv y γ' r' ⟨N - 1 - k, by omega⟩ =
      r' ⟨N - 1 - k, by omega⟩ * ucmv y γ' r' ⟨N - k, by omega⟩ +
        γ' ⟨N - 1 - k, by omega⟩ * y ⟨N - k, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hL := ucmvAux_congr y γ' r' (k₁ := N - 1 - (N - 1 - (m + 2))) (k₂ := m + 2)
    (by omega) (by omega) hkN
  have hR := ucmvAux_congr y γ' r' (k₁ := N - 1 - (N - (m + 2))) (k₂ := m + 1)
    (by omega) (by omega) (by omega)
  exact hL.trans (by rw [ucmvAux, ← hR]; rfl)

/-- Backward step recurrence for `ucmv` indexed by `i : Fin (N - 2)`:
$q_i = r'_i q_{i+1} + \gamma'_i y_{i+1}$. -/
@[simp, grind =]
theorem ucmv_pred {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ)
    (i : Fin (N - 2)) :
    ucmv y γ' r' ⟨i.1, by omega⟩ =
      r' i * ucmv y γ' r' ⟨i.1 + 1, by omega⟩ + γ' ⟨i.1, by omega⟩ * y ⟨i.1 + 1, by omega⟩ := by
  have hstep := ucmv_step y γ' r' (N - 1 - i.1) (by omega) (by omega)
  have hi0 : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin N) = ⟨i.1, by omega⟩ :=
    Fin.ext (by change N - 1 - (N - 1 - i.1) = i.1; omega)
  have hi1 : (⟨N - (N - 1 - i.1), by omega⟩ : Fin N) = ⟨i.1 + 1, by omega⟩ :=
    Fin.ext (by change N - (N - 1 - i.1) = i.1 + 1; omega)
  have hir : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin (N - 2)) = i :=
    Fin.ext (by change N - 1 - (N - 1 - i.1) = i.1; omega)
  have hig : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin (N - 1)) = ⟨i.1, by omega⟩ :=
    Fin.ext (by change N - 1 - (N - 1 - i.1) = i.1; omega)
  rw [hi0, hi1, hir, hig] at hstep; exact hstep

/-- Exactness of the $O(N)$ backward recursion `ucmv`: `ucmv y γ' r' = uColtMatrix γ' r' *ᵥ y`. -/
theorem ucmv_eq_mulVec {N : ℕ} (y : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    ucmv y γ' r' = uColtMatrix γ' r' *ᵥ y := by
  have hsum : ∀ i : Fin N, (uColtMatrix γ' r' *ᵥ y) i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), uColtMatrix γ' r' i j * y j := by
    intro i; rw [Matrix.mulVec, dotProduct]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    rw [uColtMatrix_apply_of_le γ' r' hj, zero_mul]
  have haux : ∀ (k : ℕ) (hk : k < N),
      ucmvAux y γ' r' k hk = (uColtMatrix γ' r' *ᵥ y) ⟨N - 1 - k, by omega⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; match k with
      | 0 =>
        rw [ucmvAux, hsum ⟨N - 1 - 0, by omega⟩]
        have hemp :
            Finset.univ.filter (fun j : Fin N ↦ (⟨N - 1 - 0, by omega⟩ : Fin N) < j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.lt_def]; change ¬ (N - 1 < j.1); omega
        rw [hemp, Finset.sum_empty]
      | 1 =>
        rw [ucmvAux, hsum ⟨N - 1 - 1, by omega⟩]
        let j₁ : Fin N := ⟨N - 1, by omega⟩
        let i₀ : Fin (N - 1) := ⟨N - 2, by omega⟩
        have hfilter :
            Finset.univ.filter (fun j : Fin N ↦ (⟨N - 1 - 1, by omega⟩ : Fin N) < j) = {j₁} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.lt_def, Fin.ext_iff]; change N - 1 - 1 < j.1 ↔ j.1 = N - 1; omega
        have hi₀ : (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨i₀.1, by omega⟩ :=
          Fin.ext (by change N - 1 - 1 = N - 2; omega)
        have hj₁ : j₁ = ⟨i₀.1 + 1, by omega⟩ := Fin.ext (by change N - 1 = N - 2 + 1; omega)
        rw [hfilter, Finset.sum_singleton, hi₀, hj₁, uColtMatrix_apply_superdiag, ← hj₁]
      | m + 2 =>
        rw [ucmvAux, ih (m + 1) (Nat.lt_succ_self (m + 1)) (by omega)]
        let r₀ : Fin (N - 2) := ⟨N - 1 - (m + 2), by omega⟩
        let i₀ : Fin N := ⟨r₀.1, by omega⟩
        let i₁ : Fin N := ⟨r₀.1 + 1, by omega⟩
        have hi₁_eq : (⟨N - 1 - (m + 1), by omega⟩ : Fin N) = i₁ :=
          Fin.ext (by change N - 1 - (m + 1) = N - 1 - (m + 2) + 1; omega)
        have hy_eq : (⟨N - (m + 2), by omega⟩ : Fin N) = i₁ :=
          Fin.ext (by change N - (m + 2) = N - 1 - (m + 2) + 1; omega)
        change r' r₀ * (uColtMatrix γ' r' *ᵥ y) ⟨N - 1 - (m + 1), _⟩ +
            γ' ⟨N - 1 - (m + 2), _⟩ * y ⟨N - (m + 2), _⟩ = (uColtMatrix γ' r' *ᵥ y) i₀
        rw [hi₁_eq, hy_eq, hsum i₁, hsum i₀]
        set s := Finset.univ.filter (fun j : Fin N ↦ i₁ < j)
        have hi₁_notMem : i₁ ∉ s := by simp [s]
        have hfilter : Finset.univ.filter (fun j : Fin N ↦ i₀ < j) = insert i₁ s := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, s,
            Fin.lt_def, Fin.ext_iff]
          change r₀.1 < j.1 ↔ j.1 = r₀.1 + 1 ∨ r₀.1 + 1 < j.1; omega
        let g₀ : Fin (N - 1) := ⟨r₀.1, by omega⟩
        have hhead : uColtMatrix γ' r' i₀ i₁ = γ' g₀ := uColtMatrix_apply_superdiag γ' r' g₀
        rw [hfilter, Finset.sum_insert hi₁_notMem, hhead, Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hi₁_lt_j : r₀.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
        rw [uColtMatrix_pred_row γ' r' r₀ j hi₁_lt_j, mul_assoc]
  ext i
  have h := haux (N - 1 - i.1) (by omega)
  have hi : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin N) = i :=
    Fin.ext (by change N - 1 - (N - 1 - i.1) = i.1; omega)
  rwa [hi] at h

/-- Fast $O(N)$ matrix-vector multiplication `lcmv y γ r + ucmv y γ' r'` on $\mathcal{C}^N$. -/
def cmv {N : ℕ} (y γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) : Fin N → ℝ :=
  lcmv y γ r + ucmv y γ' r'

theorem cmv_def {N : ℕ} (y γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    cmv y γ γ' r r' = lcmv y γ r + ucmv y γ' r' := by rfl

/-- Exactness of `cmv`: `cmv y γ γ' r r' = coltMatrix γ γ' r r' *ᵥ y`. -/
theorem cmv_eq_mulVec {N : ℕ} (y γ : Fin N → ℝ) (γ' : Fin (N - 1) → ℝ)
    (r : Fin (N - 1) → ℝ) (r' : Fin (N - 2) → ℝ) :
    cmv y γ γ' r r' = coltMatrix γ γ' r r' *ᵥ y := by
  rw [cmv, lcmv_eq_mulVec, ucmv_eq_mulVec, coltMatrix, Matrix.add_mulVec]

end Papers.arxiv_2206_09049
