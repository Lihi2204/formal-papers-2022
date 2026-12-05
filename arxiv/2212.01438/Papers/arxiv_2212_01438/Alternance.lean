/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01438.Preliminaries

/-!
# Two-Dimensional Alternance and Daugavet Optimality

This module formalizes the Chebyshev stencil, two-dimensional alternance, Daugavet's local
optimality theorem, the structural properties of stencils across one-step and two-step alternating
minimization updates, and compactness-based existence of two-dimensional alternances at limiting
energy points (`Convergence.tex`, lines 7–137).

## Main declarations

* `Matrix.chebyshevStencil`, `Matrix.chebyshevStencilRows`, `Matrix.chebyshevStencilCols`,
  `Matrix.chebyshevSignTensor`:
  Chebyshev stencil $T(A, u, v)$, row and column projections $R(A, u, v)$ and $C(A, u, v)$, sign
  tensor $\tau_{ij}(A, u, v)$, nonemptiness, and transpose symmetries.
* `Matrix.cyclicSucc`, `Matrix.alternancePoint`, `Matrix.IsTwoDimAlternance`,
  `Matrix.HasTwoDimAlternance`, `Matrix.IsTwoDimAlternance.transpose`:
  cyclic index shift, $2k$-point alternating cycle, two-dimensional alternance predicate, and
  transpose duality.
* `Matrix.daugavet_norm_sub_vecMulVec_le`, `Matrix.daugavet_of_sign_u_eq`,
  `Matrix.daugavet_of_sign_v_eq`, `Matrix.daugavet_of_hasTwoDimAlternance`:
  Daugavet's lower bound $\|A - u v^T\|_C \le \|A - \tilde{u} \tilde{v}^T\|_C$ when signs agree on
  the alternance rows or columns.
* `Matrix.exists_row_alternance_of_mem_chebyshevStencilRows`,
  `Matrix.chebyshevStencil_chebyshevPsi_subset`,
  `Matrix.mem_chebyshevStencilCols_chebyshevPsi_iff`,
  `Matrix.mem_chebyshevStencilCols_and_eq_chebyshevPsi_iff`,
  `Matrix.hasTwoDimAlternance_of_chebyshevStencil_eq`,
  `Matrix.isTwoDimAlternance_of_norm_eq_next_step`,
  `Matrix.hasTwoDimAlternance_of_norm_eq_next_step`:
  row and column sign alternation, stencil monotonicity under equal residual norms, finite-walk
  cycle extraction when the stencil stabilizes, and backward transfer of two-dimensional
  alternances across alternating minimization steps.
* `Matrix.normalizedAltMinV`, `Matrix.norm_normalizedAltMinV_eq_one`,
  `Matrix.exists_tendsto_subseq_normalizedAltMinV`,
  `Matrix.isChebyshevVec_and_altMinEnergy_eq_of_tendsto_subseq`,
  `Matrix.isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt`,
  `Matrix.hasTwoDimAlternance_of_norm_eq_altMinEnergy`,
  `Matrix.exists_limit_chebyshevVec_hasTwoDimAlternance`:
  normalized iterates $w_k = v^{(k)} / \|v^{(k)}\|_\infty$, sequential compactness, Chebyshev
  regularity and energy identity at limit points, existence of two-dimensional alternances when
  $\|A - \phi(A, v) v^T\|_C = E(A, v)$, and intended-domain instantiation on `benchmarkMatrix3`.

## Source correspondence

* Stencil $T(A, u, v)$, projections $R(A, u, v)$, $C(A, u, v)$, and sign tensor $\tau_{ij}(A, u, v)$
  (`Convergence.tex:7–16`):
  `Matrix.chebyshevStencil`, `Matrix.chebyshevStencilRows`, `Matrix.chebyshevStencilCols`,
  `Matrix.chebyshevSignTensor`.
* Two-dimensional alternance (`Convergence.tex:19–29`):
  `Matrix.cyclicSucc`, `Matrix.alternancePoint`, `Matrix.IsTwoDimAlternance`,
  `Matrix.HasTwoDimAlternance`.
*  (`Convergence.tex:33–54`):
  `Matrix.daugavet_norm_sub_vecMulVec_le`, `Matrix.daugavet_of_sign_u_eq`,
  `Matrix.daugavet_of_sign_v_eq`, `Matrix.daugavet_of_hasTwoDimAlternance`.
*  (`Convergence.tex:56–106`):
  `Matrix.exists_row_alternance_of_mem_chebyshevStencilRows`,
  `Matrix.chebyshevStencil_chebyshevPsi_subset`,
  `Matrix.mem_chebyshevStencilCols_chebyshevPsi_iff`,
  `Matrix.mem_chebyshevStencilCols_and_eq_chebyshevPsi_iff`,
  `Matrix.hasTwoDimAlternance_of_chebyshevStencil_eq`,
  `Matrix.chebyshevStencil_subset_and_eq_of_norm_eq_next_step`,
  `Matrix.isTwoDimAlternance_of_norm_eq_next_step`,
  `Matrix.hasTwoDimAlternance_of_norm_eq_next_step`.
*  (`Convergence.tex:108–137`):
  `Matrix.normalizedAltMinV`, `Matrix.exists_tendsto_subseq_normalizedAltMinV`,
  `Matrix.isChebyshevVec_and_altMinEnergy_eq_of_tendsto_subseq`,
  `Matrix.isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt`,
  `Matrix.hasTwoDimAlternance_of_norm_eq_altMinEnergy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

namespace Matrix

/-! ### Part 1: Chebyshev stencil, projections, and sign tensor -/

section Stencil

variable {m n : ℕ}

private lemma abs_entry_le_norm (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  have h1 : |M i j| ≤ ‖M i‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (M i) j
  have h2 : ‖M i‖ ≤ ‖M‖ := by
    rw [Matrix.norm_def]
    exact norm_le_pi_norm (fun k ↦ M k) i
  exact h1.trans h2

private lemma sub_vecMulVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    (A - vecMulVec u v) i j = A i j - u i * v j := by simp [vecMulVec_apply]

private lemma abs_sub_mul_le_norm (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    |A i j - u i * v j| ≤ ‖A - vecMulVec u v‖ := by
  simpa only [sub_vecMulVec_apply] using abs_entry_le_norm (A - vecMulVec u v) i j

private lemma norm_transpose_sub_vecMulVec (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) :
    ‖Aᵀ - vecMulVec v u‖ = ‖A - vecMulVec u v‖ := by
  rw [← norm_transpose (A - vecMulVec u v), transpose_sub, transpose_vecMulVec]

private lemma row_norm_le_matrix_norm (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) (i : Fin m) :
    ‖A i - u i • v‖ ≤ ‖A - vecMulVec u v‖ := by
  have hrow : A i - u i • v = (A - vecMulVec u v) i := by ext j; simp [vecMulVec_apply]
  rw [hrow, Matrix.norm_def]
  exact norm_le_pi_norm (fun k ↦ (A - vecMulVec u v) k) i

private lemma col_norm_le_matrix_norm (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) (j : Fin n) :
    ‖Aᵀ j - v j • u‖ ≤ ‖A - vecMulVec u v‖ := by
  rw [← norm_transpose_sub_vecMulVec]
  exact row_norm_le_matrix_norm Aᵀ v u j

/-- The Chebyshev stencil $T(A, u, v)$ of index pairs `(i, j)` at which `|A i j - u i * v j|`
attains the elementwise Chebyshev residual `‖A - vecMulVec u v‖`. -/
noncomputable def chebyshevStencil (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ |A p.1 p.2 - u p.1 * v p.2| = ‖A - vecMulVec u v‖

theorem chebyshevStencil_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    chebyshevStencil A u v =
      Finset.univ.filter fun p ↦ |A p.1 p.2 - u p.1 * v p.2| = ‖A - vecMulVec u v‖ := by rfl

@[simp, grind =]
theorem mem_chebyshevStencil_iff {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    {p : Fin m × Fin n} :
    p ∈ chebyshevStencil A u v ↔ |A p.1 p.2 - u p.1 * v p.2| = ‖A - vecMulVec u v‖ := by
  simp [chebyshevStencil]

/-- Row projection $R(A, u, v)$ of `chebyshevStencil A u v`, consisting of rows `i` that contain at
least one maximal-residual entry. -/
noncomputable def chebyshevStencilRows (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) : Finset (Fin m) :=
  (chebyshevStencil A u v).image Prod.fst

theorem chebyshevStencilRows_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    chebyshevStencilRows A u v = (chebyshevStencil A u v).image Prod.fst := by rfl

@[simp, grind =]
theorem mem_chebyshevStencilRows_iff {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} {i : Fin m} :
    i ∈ chebyshevStencilRows A u v ↔ ∃ j : Fin n, (i, j) ∈ chebyshevStencil A u v := by
  simp [chebyshevStencilRows]

/-- Column projection $C(A, u, v)$ of `chebyshevStencil A u v`, consisting of columns `j` that
contain at least one maximal-residual entry. -/
noncomputable def chebyshevStencilCols (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) : Finset (Fin n) :=
  (chebyshevStencil A u v).image Prod.snd

theorem chebyshevStencilCols_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    chebyshevStencilCols A u v = (chebyshevStencil A u v).image Prod.snd := by rfl

@[simp, grind =]
theorem mem_chebyshevStencilCols_iff {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} {j : Fin n} :
    j ∈ chebyshevStencilCols A u v ↔ ∃ i : Fin m, (i, j) ∈ chebyshevStencil A u v := by
  simp [chebyshevStencilCols]

/-- Sign tensor $\tau_{ij}(A, u, v) = \mathrm{sign}(u_i v_j (A_{ij} - u_i v_j))$ associated with the
rank-1 approximation `vecMulVec u v` of `A`. -/
noncomputable def chebyshevSignTensor (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  Real.sign (u i * v j * (A i j - u i * v j))

theorem chebyshevSignTensor_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    chebyshevSignTensor A u v i j = Real.sign (u i * v j * (A i j - u i * v j)) := by rfl

/-- For `0 < m` and `0 < n`, the Chebyshev stencil `chebyshevStencil A u v` is nonempty. -/
theorem chebyshevStencil_nonempty (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (chebyshevStencil A u v).Nonempty := by
  set M := A - vecMulVec u v
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup' hne (fun p : Fin m × Fin n ↦ |M p.1 p.2|)
  have hnorm : |M i j| = ‖M‖ := by
    refine le_antisymm (abs_entry_le_norm M i j) ?_
    rw [Matrix.norm_def]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun r ↦
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun c ↦ ?_
    rw [Real.norm_eq_abs, ← hij]
    exact Finset.le_sup' (fun p : Fin m × Fin n ↦ |M p.1 p.2|) (Finset.mem_univ (r, c))
  refine ⟨(i, j), mem_chebyshevStencil_iff.mpr ?_⟩
  simpa only [M, sub_vecMulVec_apply] using hnorm

/-- Transpose symmetry of stencil membership: `p.swap ∈ chebyshevStencil Aᵀ v u` holds if and only
if `p ∈ chebyshevStencil A u v`. -/
theorem swap_mem_chebyshevStencil_transpose_iff {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} {p : Fin m × Fin n} :
    p.swap ∈ chebyshevStencil Aᵀ v u ↔ p ∈ chebyshevStencil A u v := by
  rw [mem_chebyshevStencil_iff, mem_chebyshevStencil_iff, norm_transpose_sub_vecMulVec]
  simp [mul_comm]

@[simp, grind =]
theorem chebyshevStencilRows_transpose (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) :
    chebyshevStencilRows Aᵀ v u = chebyshevStencilCols A u v := by
  ext j
  simp only [mem_chebyshevStencilRows_iff, mem_chebyshevStencilCols_iff]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, swap_mem_chebyshevStencil_transpose_iff.mp h⟩,
    fun ⟨i, h⟩ ↦ ⟨i, swap_mem_chebyshevStencil_transpose_iff.mpr h⟩⟩

@[simp, grind =]
theorem chebyshevStencilCols_transpose (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) :
    chebyshevStencilCols Aᵀ v u = chebyshevStencilRows A u v := by
  rw [← chebyshevStencilRows_transpose Aᵀ v u, transpose_transpose]

@[simp, grind =]
theorem chebyshevSignTensor_transpose (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    (v : Fin n → ℝ) (j : Fin n) (i : Fin m) :
    chebyshevSignTensor Aᵀ v u j i = chebyshevSignTensor A u v i j := by
  simp only [chebyshevSignTensor, transpose_apply, mul_comm (v j) (u i)]

end Stencil

/-! ### Part 2: Two-dimensional alternance -/

section AlternanceDef

variable {m n : ℕ}

/-- Cyclic successor `s ↦ (s + 1) mod k` on `Fin k`. -/
def cyclicSucc {k : ℕ} (s : Fin k) : Fin k :=
  ⟨(s.1 + 1) % k, Nat.mod_lt _ s.pos⟩

theorem cyclicSucc_def {k : ℕ} (s : Fin k) :
    cyclicSucc s = ⟨(s.1 + 1) % k, Nat.mod_lt _ s.pos⟩ := by rfl

private def cyclicPred {k : ℕ} (s : Fin k) : Fin k :=
  ⟨(s.1 + k - 1) % k, Nat.mod_lt _ s.pos⟩

private lemma cyclicPred_cyclicSucc {k : ℕ} (s : Fin k) :
    cyclicPred (cyclicSucc s) = s := by
  have hs_lt := s.isLt
  ext
  simp only [cyclicPred, cyclicSucc]
  by_cases h : s.1 + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : s.1 + 1 + k - 1 = s.1 + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
  · have hk : s.1 + 1 = k := by omega
    have hk1 : k - 1 < k := by omega
    rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hk1]
    omega

private lemma cyclicSucc_cyclicPred {k : ℕ} (s : Fin k) :
    cyclicSucc (cyclicPred s) = s := by
  have hs_pos := s.pos
  have hs_lt := s.isLt
  ext
  simp only [cyclicPred, cyclicSucc]
  by_cases h : s.1 = 0
  · have hk1 : k - 1 < k := by omega
    have hk2 : k - 1 + 1 = k := by omega
    rw [h, zero_add, Nat.mod_eq_of_lt hk1, hk2, Nat.mod_self]
  · have hk1 : s.1 + k - 1 = (s.1 - 1) + k := by omega
    have hk2 : s.1 - 1 < k := by omega
    have hk3 : s.1 - 1 + 1 = s.1 := by omega
    rw [hk1, Nat.add_mod_right, Nat.mod_eq_of_lt hk2, hk3, Nat.mod_eq_of_lt hs_lt]

private def cyclicSuccEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun := cyclicSucc
  invFun := cyclicPred
  left_inv := cyclicPred_cyclicSucc
  right_inv := cyclicSucc_cyclicPred

theorem cyclicSucc_injective {k : ℕ} : Function.Injective (cyclicSucc (k := k)) :=
  (cyclicSuccEquiv k).injective

/-- The $2k$-point sequence associated with `rowSeq : Fin k → Fin m` and `colSeq : Fin k → Fin n`,
mapping `2 * s ↦ (rowSeq s, colSeq s)` and `2 * s + 1 ↦ (rowSeq s, colSeq (cyclicSucc s))`. -/
def alternancePoint {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n)
    (r : Fin (2 * k)) : Fin m × Fin n :=
  let s : Fin k := ⟨r.1 / 2, by omega⟩
  if r.1 % 2 = 0 then (rowSeq s, colSeq s) else (rowSeq s, colSeq (cyclicSucc s))

theorem alternancePoint_def {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n)
    (r : Fin (2 * k)) :
    alternancePoint rowSeq colSeq r =
      let s : Fin k := ⟨r.1 / 2, by omega⟩
      if r.1 % 2 = 0 then (rowSeq s, colSeq s) else (rowSeq s, colSeq (cyclicSucc s)) := by rfl

@[simp]
theorem alternancePoint_two_mul {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n)
    (s : Fin k) {h : 2 * s.1 < 2 * k} :
    alternancePoint rowSeq colSeq ⟨2 * s.1, h⟩ = (rowSeq s, colSeq s) := by
  have hs_eq : (⟨2 * s.1 / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp only; omega)
  have hmod : 2 * s.1 % 2 = 0 := by omega
  simp only [alternancePoint, hmod, ↓reduceIte, hs_eq]

@[simp]
theorem alternancePoint_two_mul_add_one {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n)
    (s : Fin k) {h : 2 * s.1 + 1 < 2 * k} :
    alternancePoint rowSeq colSeq ⟨2 * s.1 + 1, h⟩ = (rowSeq s, colSeq (cyclicSucc s)) := by
  have hs_eq : (⟨(2 * s.1 + 1) / 2, by omega⟩ : Fin k) = s := Fin.ext (by dsimp only; omega)
  have hmod : (2 * s.1 + 1) % 2 ≠ 0 := by omega
  simp only [alternancePoint, hmod, ↓reduceIte, hs_eq]

private lemma fin_two_mul_cases {k : ℕ} (r : Fin (2 * k)) :
    (∃ (s : Fin k) (h : 2 * s.1 < 2 * k), r = ⟨2 * s.1, h⟩) ∨
      (∃ (s : Fin k) (h : 2 * s.1 + 1 < 2 * k), r = ⟨2 * s.1 + 1, h⟩) := by
  have hr_lt := r.isLt
  let s : Fin k := ⟨r.1 / 2, by omega⟩
  have hs : s.1 = r.1 / 2 := rfl
  by_cases hpar : r.1 % 2 = 0
  · exact Or.inl ⟨s, by omega, Fin.ext (by dsimp only; omega)⟩
  · exact Or.inr ⟨s, by omega, Fin.ext (by dsimp only; omega)⟩

private lemma alternancePoint_transpose_eq {k : ℕ} (rowSeq : Fin k → Fin m)
    (colSeq : Fin k → Fin n) (r : Fin (2 * k)) :
    alternancePoint (colSeq ∘ cyclicSucc) rowSeq r =
      (alternancePoint rowSeq colSeq (cyclicSucc r)).swap := by
  rcases fin_two_mul_cases r with ⟨s, h, rfl⟩ | ⟨s, h, rfl⟩
  · have hs_lt := s.isLt
    have hsucc : cyclicSucc (⟨2 * s.1, h⟩ : Fin (2 * k)) = ⟨2 * s.1 + 1, by omega⟩ := by
      ext
      simp only [cyclicSucc]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsucc, alternancePoint_two_mul, alternancePoint_two_mul_add_one]
    rfl
  · have hs_lt := s.isLt
    have hsucc : cyclicSucc (⟨2 * s.1 + 1, h⟩ : Fin (2 * k)) =
        ⟨2 * (cyclicSucc s).1, by omega⟩ := by
      ext
      simp only [cyclicSucc]
      by_cases hs : s.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hsk : s.1 + 1 = k := by omega
        have h2k : 2 * s.1 + 1 + 1 = 2 * k := by omega
        rw [hsk, h2k, Nat.mod_self, Nat.mod_self, mul_zero]
    rw [hsucc, alternancePoint_two_mul_add_one, alternancePoint_two_mul]
    rfl

/-- Two-dimensional alternance of length $2k$ ($k \ge 2$) for a triple `(A, u, v)`: `u` and `v`
are Chebyshev vectors, the $2k$ cycle points `alternancePoint rowSeq colSeq` are pairwise distinct
and belong to `chebyshevStencil A u v`, and `chebyshevSignTensor A u v` alternates sign around the
cycle. -/
def IsTwoDimAlternance (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n) : Prop :=
  IsChebyshevVec u ∧ IsChebyshevVec v ∧ 2 ≤ k ∧
    Function.Injective (alternancePoint rowSeq colSeq) ∧
    (∀ s : Fin k, (rowSeq s, colSeq s) ∈ chebyshevStencil A u v ∧
      (rowSeq s, colSeq (cyclicSucc s)) ∈ chebyshevStencil A u v) ∧
    (∀ s : Fin k,
      chebyshevSignTensor A u v (rowSeq s) (colSeq s) =
        chebyshevSignTensor A u v (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩) ∧
      chebyshevSignTensor A u v (rowSeq s) (colSeq (cyclicSucc s)) =
        -chebyshevSignTensor A u v (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩))

theorem isTwoDimAlternance_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n) :
    IsTwoDimAlternance A u v rowSeq colSeq ↔
      IsChebyshevVec u ∧ IsChebyshevVec v ∧ 2 ≤ k ∧
        Function.Injective (alternancePoint rowSeq colSeq) ∧
        (∀ s : Fin k, (rowSeq s, colSeq s) ∈ chebyshevStencil A u v ∧
          (rowSeq s, colSeq (cyclicSucc s)) ∈ chebyshevStencil A u v) ∧
        (∀ s : Fin k,
          chebyshevSignTensor A u v (rowSeq s) (colSeq s) =
            chebyshevSignTensor A u v (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩) ∧
          chebyshevSignTensor A u v (rowSeq s) (colSeq (cyclicSucc s)) =
            -chebyshevSignTensor A u v (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩)) := by rfl

/-- Existence of a two-dimensional alternance for the triple `(A, u, v)`. -/
def HasTwoDimAlternance (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ (k : ℕ) (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n),
    IsTwoDimAlternance A u v rowSeq colSeq

theorem hasTwoDimAlternance_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    HasTwoDimAlternance A u v ↔
      ∃ (k : ℕ) (rowSeq : Fin k → Fin m) (colSeq : Fin k → Fin n),
        IsTwoDimAlternance A u v rowSeq colSeq := by rfl

theorem IsTwoDimAlternance.hasTwoDimAlternance {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ} {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (h : IsTwoDimAlternance A u v rowSeq colSeq) :
    HasTwoDimAlternance A u v :=
  ⟨k, rowSeq, colSeq, h⟩

/-- Transpose duality for two-dimensional alternances: if `(rowSeq, colSeq)` is a two-dimensional
alternance for `(A, u, v)`, then `(colSeq ∘ cyclicSucc, rowSeq)` is a two-dimensional alternance
for `(Aᵀ, v, u)`. -/
theorem IsTwoDimAlternance.transpose {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (h : IsTwoDimAlternance A u v rowSeq colSeq) :
    IsTwoDimAlternance Aᵀ v u (colSeq ∘ cyclicSucc) rowSeq := by
  obtain ⟨hu, hv, hk, hinj, hmem, hsign⟩ := h
  refine ⟨hv, hu, hk, ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hfn : alternancePoint (colSeq ∘ cyclicSucc) rowSeq =
        Prod.swap ∘ alternancePoint rowSeq colSeq ∘ cyclicSucc :=
      funext (alternancePoint_transpose_eq rowSeq colSeq)
    rw [hfn]
    exact Prod.swap_injective.comp (hinj.comp cyclicSucc_injective)
  · exact ⟨swap_mem_chebyshevStencil_transpose_iff.mpr (hmem s).2,
      swap_mem_chebyshevStencil_transpose_iff.mpr (hmem (cyclicSucc s)).1⟩
  · simp only [Function.comp_apply, chebyshevSignTensor_transpose]
    have h0 := (hsign ⟨0, s.pos⟩).2
    have hs1 := (hsign s).2
    have hs2 := (hsign (cyclicSucc s)).1
    exact ⟨hs1.trans h0.symm, by linarith⟩

theorem HasTwoDimAlternance.transpose {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} (h : HasTwoDimAlternance A u v) :
    HasTwoDimAlternance Aᵀ v u := by
  obtain ⟨k, rowSeq, colSeq, hAlt⟩ := h
  exact hAlt.transpose.hasTwoDimAlternance

@[simp]
theorem hasTwoDimAlternance_transpose_iff {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} :
    HasTwoDimAlternance Aᵀ v u ↔ HasTwoDimAlternance A u v :=
  ⟨fun h ↦ by simpa using h.transpose, HasTwoDimAlternance.transpose⟩

end AlternanceDef

/-! ### Part 3: Daugavet's optimality theorem -/

section Daugavet

variable {m n : ℕ}

private lemma div_pos_of_sign_eq {a b : ℝ} (ha : a ≠ 0) (hs : Real.sign a = Real.sign b) :
    0 < b / a := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [Real.sign_of_neg ha_neg] at hs
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · exact div_pos_of_neg_of_neg hb_neg ha_neg
    · simp at hs
    · rw [Real.sign_of_pos hb_pos] at hs; norm_num at hs
  · rw [Real.sign_of_pos ha_pos] at hs
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · rw [Real.sign_of_neg hb_neg] at hs; norm_num at hs
    · simp at hs
    · exact div_pos hb_pos ha_pos

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma sign_mul_le_abs (x y : ℝ) : Real.sign x * y ≤ |y| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, neg_one_mul]; exact neg_le_abs y
  · simp [abs_nonneg]
  · rw [Real.sign_of_pos hx, one_mul]; exact le_abs_self y

/-- Row-sign branch of Daugavet's optimality bound: if `(rowSeq, colSeq)` is a two-dimensional
alternance for `(A, u, v)` and `Real.sign (u (rowSeq s)) = Real.sign (u' (rowSeq s))` holds for all
`s`, then `‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖`. -/
theorem daugavet_of_sign_u_eq {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A u v rowSeq colSeq) (u' : Fin m → ℝ) (v' : Fin n → ℝ)
    (hsign : ∀ s : Fin k, Real.sign (u (rowSeq s)) = Real.sign (u' (rowSeq s))) :
    ‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖ := by
  obtain ⟨hu, hv, hk, -, hmem, htau⟩ := hAlt
  rcases eq_or_lt_of_le (norm_nonneg (A - vecMulVec u v)) with hR0 | hRpos
  · exact hR0.symm.trans_le (norm_nonneg _)
  · let s₀ : Fin k := ⟨0, by omega⟩
    let σ : ℝ := chebyshevSignTensor A u v (rowSeq s₀) (colSeq s₀)
    let η : Fin k → ℝ := fun s ↦ u' (rowSeq s) / u (rowSeq s)
    have hη_pos : ∀ s : Fin k, 0 < η s := fun s ↦
      div_pos_of_sign_eq (hu.apply_ne_zero (rowSeq s)) (hsign s)
    let Δ : Fin m → Fin n → ℝ := fun i j ↦ (u' i * v' j - u i * v j) / (u i * v j)
    let x : Fin k → ℝ := fun s ↦ (v' (colSeq s) - v (colSeq s)) / v (colSeq s)
    have hstep : ∀ s : Fin k,
        (η s)⁻¹ * (Δ (rowSeq s) (colSeq s) - Δ (rowSeq s) (colSeq (cyclicSucc s))) =
          x s - x (cyclicSucc s) := by
      intro s
      have hu_ne := hu.apply_ne_zero (rowSeq s)
      have hv1_ne := hv.apply_ne_zero (colSeq s)
      have hv2_ne := hv.apply_ne_zero (colSeq (cyclicSucc s))
      have hη_ne := (hη_pos s).ne'
      have hu'_ne : u' (rowSeq s) ≠ 0 := fun h0 ↦ by simp [η, h0] at hη_ne
      dsimp only [η, Δ, x]
      field_simp [hu_ne, hv1_ne, hv2_ne, hu'_ne]
      ring
    have hsum_x : (∑ s : Fin k, (x s - x (cyclicSucc s))) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact ((cyclicSuccEquiv k).sum_comp x).symm
    have hsum_zero : (∑ s : Fin k, (η s)⁻¹ *
        (chebyshevSignTensor A u v (rowSeq s) (colSeq s) * Δ (rowSeq s) (colSeq s) +
          chebyshevSignTensor A u v (rowSeq s) (colSeq (cyclicSucc s)) *
            Δ (rowSeq s) (colSeq (cyclicSucc s)))) = 0 := by
      have hterm : ∀ s : Fin k,
          (η s)⁻¹ * (chebyshevSignTensor A u v (rowSeq s) (colSeq s) * Δ (rowSeq s) (colSeq s) +
            chebyshevSignTensor A u v (rowSeq s) (colSeq (cyclicSucc s)) *
              Δ (rowSeq s) (colSeq (cyclicSucc s))) =
            σ * (x s - x (cyclicSucc s)) := by
        intro s
        rw [(htau s).1, (htau s).2, ← hstep s]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_x, mul_zero]
    obtain ⟨i, j, hij_mem, hij_nonpos⟩ : ∃ i j,
        (i, j) ∈ chebyshevStencil A u v ∧ chebyshevSignTensor A u v i j * Δ i j ≤ 0 := by
      by_contra hno
      push Not at hno
      have hpos : 0 < ∑ s : Fin k, (η s)⁻¹ *
          (chebyshevSignTensor A u v (rowSeq s) (colSeq s) * Δ (rowSeq s) (colSeq s) +
            chebyshevSignTensor A u v (rowSeq s) (colSeq (cyclicSucc s)) *
              Δ (rowSeq s) (colSeq (cyclicSucc s))) :=
        Finset.sum_pos (fun s _ ↦ mul_pos (inv_pos.mpr (hη_pos s))
          (add_pos (hno _ _ (hmem s).1) (hno _ _ (hmem s).2))) ⟨s₀, Finset.mem_univ s₀⟩
      linarith
    rw [mem_chebyshevStencil_iff] at hij_mem
    set p := u i * v j
    set r := A i j - u i * v j
    set r' := A i j - u' i * v' j
    have hp_ne : p ≠ 0 := mul_ne_zero (hu.apply_ne_zero i) (hv.apply_ne_zero j)
    have hΔ_eq : Δ i j = (r - r') / p := by dsimp only [Δ, p, r, r']; congr 1; ring
    have hmul_nonpos : Real.sign (p * r) * (p * r - p * r') ≤ 0 := by
      have h2 := mul_nonpos_of_nonpos_of_nonneg hij_nonpos (sq_nonneg p)
      have hid : chebyshevSignTensor A u v i j * Δ i j * p ^ 2 =
          Real.sign (p * r) * (p * r - p * r') := by
        rw [chebyshevSignTensor_def, hΔ_eq]
        change Real.sign (p * r) * ((r - r') / p) * p ^ 2 = _
        field_simp [hp_ne]
      linarith
    have habs_mul : |p| * |r| ≤ |p| * |r'| := by
      calc |p| * |r| = |p * r| := (abs_mul p r).symm
        _ = Real.sign (p * r) * (p * r) := (sign_mul_self (p * r)).symm
        _ ≤ Real.sign (p * r) * (p * r') := by linarith
        _ ≤ |p * r'| := sign_mul_le_abs (p * r) (p * r')
        _ = |p| * |r'| := abs_mul p r'
    have hr_le : |r| ≤ |r'| := le_of_mul_le_mul_left habs_mul (abs_pos.mpr hp_ne)
    exact (hij_mem.symm.trans_le hr_le).trans (abs_sub_mul_le_norm A u' v' i j)

/-- Column-sign branch of Daugavet's optimality bound: if `(rowSeq, colSeq)` is a two-dimensional
alternance for `(A, u, v)` and `Real.sign (v (colSeq s)) = Real.sign (v' (colSeq s))` holds for all
`s`, then `‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖`. -/
theorem daugavet_of_sign_v_eq {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A u v rowSeq colSeq) (u' : Fin m → ℝ) (v' : Fin n → ℝ)
    (hsign : ∀ s : Fin k, Real.sign (v (colSeq s)) = Real.sign (v' (colSeq s))) :
    ‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖ := by
  rw [← norm_transpose_sub_vecMulVec A u v, ← norm_transpose_sub_vecMulVec A u' v']
  exact daugavet_of_sign_u_eq hAlt.transpose v' u' fun s ↦ hsign (cyclicSucc s)

/-- Daugavet's optimality bound: if `(rowSeq, colSeq)` is a two-dimensional alternance for
`(A, u, v)` and either `u'` has the same signs as `u` on `rowSeq` or `v'` has the same signs as `v`
on `colSeq`, then `‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖`. -/
theorem daugavet_norm_sub_vecMulVec_le {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A u v rowSeq colSeq) (u' : Fin m → ℝ) (v' : Fin n → ℝ)
    (hsign : (∀ s : Fin k, Real.sign (u (rowSeq s)) = Real.sign (u' (rowSeq s))) ∨
      (∀ s : Fin k, Real.sign (v (colSeq s)) = Real.sign (v' (colSeq s)))) :
    ‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖ :=
  hsign.elim (daugavet_of_sign_u_eq hAlt u' v') (daugavet_of_sign_v_eq hAlt u' v')

/-- Existential form of Daugavet's optimality bound: if `(A, u, v)` admits a two-dimensional
alternance and either `u'` agrees in sign with `u` across all rows or `v'` agrees in sign with `v`
across all columns, then `‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖`. -/
theorem daugavet_of_hasTwoDimAlternance {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    {v : Fin n → ℝ} (hAlt : HasTwoDimAlternance A u v) (u' : Fin m → ℝ) (v' : Fin n → ℝ)
    (hsign : (∀ i : Fin m, Real.sign (u i) = Real.sign (u' i)) ∨
      (∀ j : Fin n, Real.sign (v j) = Real.sign (v' j))) :
    ‖A - vecMulVec u v‖ ≤ ‖A - vecMulVec u' v'‖ := by
  obtain ⟨k, rowSeq, colSeq, h⟩ := hAlt
  exact daugavet_norm_sub_vecMulVec_le h u' v'
    (hsign.imp (fun hu s ↦ hu (rowSeq s)) (fun hv s ↦ hv (colSeq s)))

end Daugavet

/-! ### Part 4: Stencil monotonicity and two-dimensional alternance transfer -/

section StencilAlternance

variable {m n : ℕ}

private lemma sign_mul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hx), Real.sign_of_pos hx]

private lemma sign_mul_of_neg {c : ℝ} (hc : c < 0) (x : ℝ) :
    Real.sign (c * x) = -Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hc hx), Real.sign_of_neg hx]; norm_num
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hc hx), Real.sign_of_pos hx]

private lemma sign_mul_eq_neg_sign_mul_iff {c x y : ℝ} (hc : c ≠ 0) :
    Real.sign (c * x) = -Real.sign (c * y) ↔ Real.sign x = -Real.sign y := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [sign_mul_of_neg hc_neg, sign_mul_of_neg hc_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [sign_mul_of_pos hc_pos, sign_mul_of_pos hc_pos]

/-- Every row `i ∈ chebyshevStencilRows A (chebyshevPhi A v) v` contains two distinct columns in
`chebyshevStencil A (chebyshevPhi A v) v` with opposite values of `chebyshevSignTensor`. -/
theorem exists_row_alternance_of_mem_chebyshevStencilRows (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {i : Fin m}
    (hi : i ∈ chebyshevStencilRows A (chebyshevPhi A v) v) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧
      (i, j₁) ∈ chebyshevStencil A (chebyshevPhi A v) v ∧
      (i, j₂) ∈ chebyshevStencil A (chebyshevPhi A v) v ∧
      chebyshevSignTensor A (chebyshevPhi A v) v i j₁ =
        -chebyshevSignTensor A (chebyshevPhi A v) v i j₂ := by
  set u := chebyshevPhi A v
  obtain ⟨j₀, hj₀⟩ := mem_chebyshevStencilRows_iff.mp hi
  rw [mem_chebyshevStencil_iff] at hj₀
  have hrow_eq : ‖A i - u i • v‖ = ‖A - vecMulVec u v‖ := by
    refine le_antisymm (row_norm_le_matrix_norm A u v i) ?_
    rw [← hj₀]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
      norm_le_pi_norm (A i - u i • v) j₀
  obtain ⟨j₁, j₂, hj_ne, hj₁, hj₂, hsign⟩ := exists_alternance_chebyshevMu hn (A i) hv
  rw [← chebyshevPhi_apply A v i] at hj₁ hj₂ hsign
  have hui_ne : u i ≠ 0 := (hA.chebyshevPhi hv).apply_ne_zero i
  refine ⟨j₁, j₂, hj_ne, ?_, ?_, ?_⟩
  · rw [mem_chebyshevStencil_iff]; exact hj₁.trans hrow_eq
  · rw [mem_chebyshevStencil_iff]; exact hj₂.trans hrow_eq
  · simp only [chebyshevSignTensor_def, mul_assoc]
    exact (sign_mul_eq_neg_sign_mul_iff hui_ne).mpr hsign

private lemma col_norm_eq_of_mem_chebyshevStencil {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ} {i : Fin m} {j : Fin n}
    (hij : (i, j) ∈ chebyshevStencil A u v) :
    ‖Aᵀ j - v j • u‖ = ‖A - vecMulVec u v‖ := by
  rw [mem_chebyshevStencil_iff] at hij
  refine le_antisymm (col_norm_le_matrix_norm A u v j) ?_
  rw [← hij]
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, transpose_apply, Real.norm_eq_abs,
    mul_comm (v j) (u i)] using norm_le_pi_norm (Aᵀ j - v j • u) i

/-- For `1 < m` and a Chebyshev vector `u`, if `chebyshevPsi A u` leaves `‖A - vecMulVec u ·‖`
unchanged from `v`, then `j` lies in `chebyshevStencilCols A u (chebyshevPsi A u)` if and only if
`j ∈ chebyshevStencilCols A u v` and `v j = chebyshevPsi A u j`. -/
theorem mem_chebyshevStencilCols_chebyshevPsi_iff (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} (hu : IsChebyshevVec u) {v : Fin n → ℝ}
    (hnorm : ‖A - vecMulVec u v‖ = ‖A - vecMulVec u (chebyshevPsi A u)‖) (j : Fin n) :
    j ∈ chebyshevStencilCols A u (chebyshevPsi A u) ↔
      j ∈ chebyshevStencilCols A u v ∧ v j = chebyshevPsi A u j := by
  set v' := chebyshevPsi A u
  constructor
  · intro hj'
    obtain ⟨i₀, hi₀⟩ := mem_chebyshevStencilCols_iff.mp hj'
    have hv'j : v' j = chebyshevMu (Aᵀ j) u := chebyshevPsi_apply A u j
    have hcol_le1 : ‖Aᵀ j - v' j • u‖ ≤ ‖Aᵀ j - v j • u‖ := by
      rw [hv'j]; exact norm_sub_chebyshevMu_smul_le hm (Aᵀ j) hu (v j)
    have hcol_v' := col_norm_eq_of_mem_chebyshevStencil hi₀
    have hcol_ub := col_norm_le_matrix_norm A u v j
    have hcol_eq : ‖Aᵀ j - v j • u‖ = ‖A - vecMulVec u v‖ := by linarith
    have hv_eq : v j = v' j := by
      by_contra hne
      have hlt := norm_sub_chebyshevMu_smul_lt_of_ne hm (Aᵀ j) hu (by rwa [← hv'j])
      rw [← hv'j] at hlt
      linarith
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' hm_ne
      (fun r : Fin m ↦ |(Aᵀ j - v j • u) r|)
    have hi₁_norm : |(Aᵀ j - v j • u) i₁| = ‖Aᵀ j - v j • u‖ := by
      refine le_antisymm ?_ ?_
      · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Aᵀ j - v j • u) i₁
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun r ↦ ?_
        rw [Real.norm_eq_abs, ← hi₁]
        exact Finset.le_sup' (fun c : Fin m ↦ |(Aᵀ j - v j • u) c|) (Finset.mem_univ r)
    have hi₁_abs : |A i₁ j - u i₁ * v j| = ‖A - vecMulVec u v‖ := by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, transpose_apply,
        mul_comm (v j) (u i₁)] using hi₁_norm.trans hcol_eq
    exact ⟨mem_chebyshevStencilCols_iff.mpr ⟨i₁, mem_chebyshevStencil_iff.mpr hi₁_abs⟩, hv_eq⟩
  · rintro ⟨hj, hv_eq⟩
    obtain ⟨i, hi⟩ := mem_chebyshevStencilCols_iff.mp hj
    rw [mem_chebyshevStencil_iff] at hi
    refine mem_chebyshevStencilCols_iff.mpr ⟨i, mem_chebyshevStencil_iff.mpr ?_⟩
    dsimp only
    rw [← hv_eq, hi, hnorm]

/-- For `1 < m` and a Chebyshev vector `u`, if `‖A - vecMulVec u v‖ =
‖A - vecMulVec u (chebyshevPsi A u)‖`, then `chebyshevStencil A u (chebyshevPsi A u) ⊆
chebyshevStencil A u v`. -/
theorem chebyshevStencil_chebyshevPsi_subset (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} (hu : IsChebyshevVec u) {v : Fin n → ℝ}
    (hnorm : ‖A - vecMulVec u v‖ = ‖A - vecMulVec u (chebyshevPsi A u)‖) :
    chebyshevStencil A u (chebyshevPsi A u) ⊆ chebyshevStencil A u v := by
  rintro ⟨i, j⟩ hp
  have hj : j ∈ chebyshevStencilCols A u (chebyshevPsi A u) :=
    mem_chebyshevStencilCols_iff.mpr ⟨i, hp⟩
  have hv_eq := ((mem_chebyshevStencilCols_chebyshevPsi_iff hm hu hnorm j).mp hj).2
  rw [mem_chebyshevStencil_iff] at hp ⊢
  dsimp only at hp ⊢
  rw [hv_eq, hp, ← hnorm]

/-- Characterization of fixed active columns under `chebyshevPsi`: for `1 < m` and Chebyshev
vectors `u` and `v`, `j ∈ chebyshevStencilCols A u v ∧ v j = chebyshevPsi A u j` holds if and only
if column `j` contains two distinct rows in `chebyshevStencil A u v` with opposite values of
`chebyshevSignTensor`. -/
theorem mem_chebyshevStencilCols_and_eq_chebyshevPsi_iff (hm : 1 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} (hu : IsChebyshevVec u)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (j : Fin n) :
    (j ∈ chebyshevStencilCols A u v ∧ v j = chebyshevPsi A u j) ↔
      ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ (i₁, j) ∈ chebyshevStencil A u v ∧
        (i₂, j) ∈ chebyshevStencil A u v ∧
        chebyshevSignTensor A u v i₁ j = -chebyshevSignTensor A u v i₂ j := by
  have hvj_ne : v j ≠ 0 := hv.apply_ne_zero j
  have hmul : ∀ i : Fin m, u i * v j * (A i j - u i * v j) =
      v j * (u i * (Aᵀ j i - v j * u i)) := fun i ↦ by simp only [transpose_apply]; ring
  constructor
  · rintro ⟨hj, hv_eq⟩
    obtain ⟨i₀, hi₀⟩ := mem_chebyshevStencilCols_iff.mp hj
    have hcol_eq := col_norm_eq_of_mem_chebyshevStencil hi₀
    rw [chebyshevPsi_apply, eq_chebyshevMu_iff_exists_alternance hm (Aᵀ j) hu] at hv_eq
    obtain ⟨i₁, i₂, hi_ne, hi₁, hi₂, hsign⟩ := hv_eq
    refine ⟨i₁, i₂, hi_ne, ?_, ?_, ?_⟩
    · rw [mem_chebyshevStencil_iff]
      simpa only [transpose_apply, mul_comm (v j) (u i₁)] using hi₁.trans hcol_eq
    · rw [mem_chebyshevStencil_iff]
      simpa only [transpose_apply, mul_comm (v j) (u i₂)] using hi₂.trans hcol_eq
    · simp only [chebyshevSignTensor_def, hmul]
      exact (sign_mul_eq_neg_sign_mul_iff hvj_ne).mpr hsign
  · rintro ⟨i₁, i₂, hi_ne, hi₁, hi₂, hsign⟩
    have hcol_eq := col_norm_eq_of_mem_chebyshevStencil hi₁
    refine ⟨mem_chebyshevStencilCols_iff.mpr ⟨i₁, hi₁⟩, ?_⟩
    rw [mem_chebyshevStencil_iff] at hi₁ hi₂
    rw [chebyshevPsi_apply, eq_chebyshevMu_iff_exists_alternance hm (Aᵀ j) hu]
    refine ⟨i₁, i₂, hi_ne, ?_, ?_, ?_⟩
    · simpa only [transpose_apply, mul_comm (u i₁) (v j)] using hi₁.trans hcol_eq.symm
    · simpa only [transpose_apply, mul_comm (u i₂) (v j)] using hi₂.trans hcol_eq.symm
    · simp only [chebyshevSignTensor_def, hmul] at hsign
      exact (sign_mul_eq_neg_sign_mul_iff hvj_ne).mp hsign

private lemma sign_eq_neg_of_dichotomy {s s₁ s₂ : ℝ}
    (hs : s = -1 ∨ s = 1) (hs₁ : s₁ = -1 ∨ s₁ = 1) (hopp : s₁ = -s₂) :
    s₁ = -s ∨ s₂ = -s := by
  rcases hs with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> [right; left; left; right] <;> linarith

private lemma hasTwoDimAlternance_of_norm_eq_zero (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : IsChebyshevVec u) (hv : IsChebyshevVec v)
    (hR0 : ‖A - vecMulVec u v‖ = 0) :
    HasTwoDimAlternance A u v := by
  have hz : ∀ (i : Fin m) (j : Fin n), A i j - u i * v j = 0 := fun i j ↦
    abs_eq_zero.mp (le_antisymm ((abs_sub_mul_le_norm A u v i j).trans hR0.le) (abs_nonneg _))
  let rowSeq : Fin 2 → Fin m := fun s ↦ if s.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let colSeq : Fin 2 → Fin n := fun s ↦ if s.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  refine ⟨2, rowSeq, colSeq, hu, hv, le_rfl, ?_, ?_, ?_⟩
  · intro r₁ r₂ heq
    fin_cases r₁ <;> fin_cases r₂ <;> simp [alternancePoint, cyclicSucc, rowSeq, colSeq] at heq ⊢
  · intro s; simp [mem_chebyshevStencil_iff, hz, hR0]
  · intro s; simp [chebyshevSignTensor_def, hz]

private lemma hasTwoDimAlternance_of_row_col_step (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : IsChebyshevVec u) (hv : IsChebyshevVec v)
    (htau_ne : ∀ i j, (i, j) ∈ chebyshevStencil A u v → chebyshevSignTensor A u v i j ≠ 0)
    (hrow_step : ∀ i j, (i, j) ∈ chebyshevStencil A u v →
      ∃ j' : Fin n, (i, j') ∈ chebyshevStencil A u v ∧
        chebyshevSignTensor A u v i j' = -chebyshevSignTensor A u v i j)
    (hcol_step : ∀ i j, (i, j) ∈ chebyshevStencil A u v →
      ∃ i' : Fin m, (i', j) ∈ chebyshevStencil A u v ∧
        chebyshevSignTensor A u v i' j = -chebyshevSignTensor A u v i j) :
    HasTwoDimAlternance A u v := by
  classical
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := chebyshevStencil_nonempty hm hn A u v
  set σ := chebyshevSignTensor A u v i₀ j₀
  have hσ_ne : σ ≠ 0 := htau_ne i₀ j₀ hp₀
  let nextCol : Fin m → Fin n → Fin n := fun i j ↦
    if h : (i, j) ∈ chebyshevStencil A u v then (hrow_step i j h).choose else j
  let nextRow : Fin m → Fin n → Fin m := fun i j ↦
    if h : (i, j) ∈ chebyshevStencil A u v then (hcol_step i j h).choose else i
  let step : Fin m × Fin n → Fin m × Fin n := fun p ↦
    let j' := nextCol p.1 p.2; (nextRow p.1 j', j')
  let walk : ℕ → Fin m × Fin n := fun t ↦ step^[t] (i₀, j₀)
  let I : ℕ → Fin m := fun t ↦ (walk t).1
  let J : ℕ → Fin n := fun t ↦ (walk t).2
  have hwalk_succ : ∀ t : ℕ, walk (t + 1) = step (walk t) := fun t ↦
    Function.iterate_succ_apply' step t (i₀, j₀)
  have hJ_succ : ∀ t : ℕ, J (t + 1) = nextCol (I t) (J t) := fun t ↦
    congrArg Prod.snd (hwalk_succ t)
  have hI_succ : ∀ t : ℕ, I (t + 1) = nextRow (I t) (J (t + 1)) := fun t ↦ by
    rw [hJ_succ t]; exact congrArg Prod.fst (hwalk_succ t)
  have heven_prop : ∀ t : ℕ,
      (I t, J t) ∈ chebyshevStencil A u v ∧ chebyshevSignTensor A u v (I t) (J t) = σ := by
    intro t
    induction t with
    | zero => exact ⟨hp₀, rfl⟩
    | succ t ih =>
      have hj'_mem : (I t, J (t + 1)) ∈ chebyshevStencil A u v := by
        rw [hJ_succ t]; simp only [nextCol, ih.1, ↓reduceDIte]
        exact (hrow_step (I t) (J t) ih.1).choose_spec.1
      have hj'_tau : chebyshevSignTensor A u v (I t) (J (t + 1)) = -σ := by
        rw [hJ_succ t]; simp only [nextCol, ih.1, ↓reduceDIte]
        rw [(hrow_step (I t) (J t) ih.1).choose_spec.2, ih.2]
      rw [hI_succ t]
      simp only [nextRow, hj'_mem, ↓reduceDIte]
      exact ⟨(hcol_step (I t) (J (t + 1)) hj'_mem).choose_spec.1, by
        rw [(hcol_step (I t) (J (t + 1)) hj'_mem).choose_spec.2, hj'_tau, neg_neg]⟩
  have hodd_prop : ∀ t : ℕ,
      (I t, J (t + 1)) ∈ chebyshevStencil A u v ∧
        chebyshevSignTensor A u v (I t) (J (t + 1)) = -σ := by
    intro t
    have het := heven_prop t
    rw [hJ_succ t]; simp only [nextCol, het.1, ↓reduceDIte]
    exact ⟨(hrow_step (I t) (J t) het.1).choose_spec.1,
      by rw [(hrow_step (I t) (J t) het.1).choose_spec.2, het.2]⟩
  have hex_rep : ∃ b : ℕ, ∃ a < b, walk a = walk b := by
    obtain ⟨x, y, hxy, hw⟩ := Finite.exists_ne_map_eq_of_infinite walk
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨y, x, hlt, hw⟩
    · exact ⟨x, y, hgt, hw.symm⟩
  set b := Nat.find hex_rep
  obtain ⟨a, hab_lt, hab_eq⟩ := Nat.find_spec hex_rep
  change a < b at hab_lt; change walk a = walk b at hab_eq
  have hwalk_inj : ∀ {x y : ℕ}, x < b → y < b → walk x = walk y → x = y := by
    intro x y hx hy hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact False.elim (Nat.find_min hex_rep hy ⟨x, hlt, hxy⟩)
    · exact heq
    · exact False.elim (Nat.find_min hex_rep hx ⟨y, hgt, hxy.symm⟩)
  set k := b - a
  have hk_ge_two : 2 ≤ k := by
    by_contra hlt
    have hb1 : b = a + 1 := by omega
    have hJ_eq : J a = J (a + 1) := congrArg Prod.snd (hab_eq.trans (congrArg walk hb1))
    have hev_a := (heven_prop a).2
    have hod_a := (hodd_prop a).2
    rw [← hJ_eq] at hod_a
    exact hσ_ne (by linarith)
  let rowSeq : Fin k → Fin m := fun s ↦ I (a + s.1)
  let colSeq : Fin k → Fin n := fun s ↦ J (a + s.1)
  have hcol_succ : ∀ s : Fin k, colSeq (cyclicSucc s) = J (a + s.1 + 1) := by
    intro s
    have hs_lt := s.isLt
    simp only [colSeq, cyclicSucc]
    by_cases hs : s.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hs, Nat.add_assoc]
    · have hsk : s.1 + 1 = k := by omega
      have habk : a + s.1 + 1 = b := by omega
      rw [hsk, Nat.mod_self, Nat.add_zero, habk]
      exact congrArg Prod.snd hab_eq
  have hodd_lt : ∀ {x y : Fin k}, x.1 < y.1 → walk (a + x.1 + 1) = walk (a + y.1 + 1) → False := by
    intro x y hlt hw_next
    have hx_lt := x.isLt; have hy_lt := y.isLt
    by_cases hyb : a + y.1 + 1 < b
    · have hidx := hwalk_inj (by omega) hyb hw_next; omega
    · have hyeq : a + y.1 + 1 = b := by omega
      have hw_a : walk (a + x.1 + 1) = walk a := by rw [hw_next, hyeq]; exact hab_eq.symm
      have hidx := hwalk_inj (by omega) hab_lt hw_a; omega
  refine ⟨k, rowSeq, colSeq, hu, hv, hk_ge_two, ?_, ?_, ?_⟩
  · intro r₁ r₂ heq
    rcases fin_two_mul_cases r₁ with ⟨s₁, h1, rfl⟩ | ⟨s₁, h1, rfl⟩ <;>
      rcases fin_two_mul_cases r₂ with ⟨s₂, h2, rfl⟩ | ⟨s₂, h2, rfl⟩
    · rw [alternancePoint_two_mul, alternancePoint_two_mul] at heq
      have hw_eq : walk (a + s₁.1) = walk (a + s₂.1) :=
        Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
      have hs1_lt := s₁.isLt; have hs2_lt := s₂.isLt
      have hidx := hwalk_inj (by omega) (by omega) hw_eq
      exact Fin.ext (by dsimp only; omega)
    · rw [alternancePoint_two_mul, alternancePoint_two_mul_add_one, hcol_succ s₂] at heq
      have hs := congrArg (fun p ↦ chebyshevSignTensor A u v p.1 p.2) heq
      dsimp only [rowSeq, colSeq] at hs
      rw [(heven_prop (a + s₁.1)).2, (hodd_prop (a + s₂.1)).2] at hs
      exact False.elim (hσ_ne (by linarith))
    · rw [alternancePoint_two_mul_add_one, alternancePoint_two_mul, hcol_succ s₁] at heq
      have hs := congrArg (fun p ↦ chebyshevSignTensor A u v p.1 p.2) heq
      dsimp only [rowSeq, colSeq] at hs
      rw [(hodd_prop (a + s₁.1)).2, (heven_prop (a + s₂.1)).2] at hs
      exact False.elim (hσ_ne (by linarith))
    · rw [alternancePoint_two_mul_add_one, alternancePoint_two_mul_add_one,
        hcol_succ s₁, hcol_succ s₂] at heq
      obtain ⟨hI_eq, hJ_eq⟩ := Prod.mk.inj heq
      dsimp only [rowSeq] at hI_eq
      have hw_next : walk (a + s₁.1 + 1) = walk (a + s₂.1 + 1) := by
        refine Prod.ext ?_ hJ_eq
        change I (a + s₁.1 + 1) = I (a + s₂.1 + 1)
        rw [hI_succ, hI_succ, hI_eq, hJ_eq]
      rcases lt_trichotomy s₁.1 s₂.1 with hlt | hseq | hgt
      · exact False.elim (hodd_lt hlt hw_next)
      · exact Fin.ext (by dsimp only; omega)
      · exact False.elim (hodd_lt hgt hw_next.symm)
  · intro s; rw [hcol_succ s]; exact ⟨(heven_prop (a + s.1)).1, (hodd_prop (a + s.1)).1⟩
  · intro s
    have h0 : chebyshevSignTensor A u v (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩) = σ := by
      dsimp only [rowSeq, colSeq]; rw [Nat.add_zero]; exact (heven_prop a).2
    rw [h0, hcol_succ s]
    exact ⟨(heven_prop (a + s.1)).2, (hodd_prop (a + s.1)).2⟩

/-- If `‖A - vecMulVec u v‖ = ‖A - vecMulVec u v'‖` and `chebyshevStencil A u v' =
chebyshevStencil A u v` for `u = chebyshevPhi A v` and `v' = chebyshevPsi A u` (with `1 < m`,
`1 < n`, `PreservesChebyshev A`, and Chebyshev `v`), then `(A, u, v)` admits a two-dimensional
alternance. -/
theorem hasTwoDimAlternance_of_chebyshevStencil_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v)
    (hnorm : ‖A - vecMulVec (chebyshevPhi A v) v‖ =
      ‖A - vecMulVec (chebyshevPhi A v) (chebyshevPsi A (chebyshevPhi A v))‖)
    (hstencil : chebyshevStencil A (chebyshevPhi A v) (chebyshevPsi A (chebyshevPhi A v)) =
      chebyshevStencil A (chebyshevPhi A v) v) :
    HasTwoDimAlternance A (chebyshevPhi A v) v := by
  set u := chebyshevPhi A v
  set v' := chebyshevPsi A u
  have hu : IsChebyshevVec u := hA.chebyshevPhi hv
  rcases eq_or_lt_of_le (norm_nonneg (A - vecMulVec u v)) with hR0 | hRpos
  · exact hasTwoDimAlternance_of_norm_eq_zero hm hn hu hv hR0.symm
  · have htau_dich : ∀ i j, (i, j) ∈ chebyshevStencil A u v →
        chebyshevSignTensor A u v i j = -1 ∨ chebyshevSignTensor A u v i j = 1 := by
      intro i j hij
      rw [mem_chebyshevStencil_iff] at hij
      have hr_ne : A i j - u i * v j ≠ 0 := fun h0 ↦ by
        dsimp only at hij; rw [h0, abs_zero] at hij; linarith
      exact Real.sign_apply_eq_of_ne_zero _
        (mul_ne_zero (mul_ne_zero (hu.apply_ne_zero i) (hv.apply_ne_zero j)) hr_ne)
    refine hasTwoDimAlternance_of_row_col_step (by omega) (by omega) hu hv
      (fun i j hij ↦ by rcases htau_dich i j hij with h | h <;> linarith)
      (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · obtain ⟨j₁, j₂, -, hj₁, hj₂, hopp⟩ := exists_row_alternance_of_mem_chebyshevStencilRows hn hA
        hv (mem_chebyshevStencilRows_iff.mpr ⟨j, hij⟩)
      rcases sign_eq_neg_of_dichotomy (htau_dich i j hij) (htau_dich i j₁ hj₁) hopp with h1 | h2
      · exact ⟨j₁, hj₁, h1⟩
      · exact ⟨j₂, hj₂, h2⟩
    · have hj' : j ∈ chebyshevStencilCols A u v' :=
        mem_chebyshevStencilCols_iff.mpr ⟨i, hstencil.symm ▸ hij⟩
      have hjeq := (mem_chebyshevStencilCols_chebyshevPsi_iff hm hu hnorm j).mp hj'
      obtain ⟨i₁, i₂, -, hi₁, hi₂, hopp⟩ :=
        (mem_chebyshevStencilCols_and_eq_chebyshevPsi_iff hm hu hv j).mp hjeq
      rcases sign_eq_neg_of_dichotomy (htau_dich i j hij) (htau_dich i₁ j hi₁) hopp with h1 | h2
      · exact ⟨i₁, hi₁, h1⟩
      · exact ⟨i₂, hi₂, h2⟩

/-- If `‖A - vecMulVec u' v'‖ = ‖A - vecMulVec u v‖` across a full alternating minimization step
(`u = chebyshevPhi A v`, `v' = chebyshevPsi A u`, `u' = chebyshevPhi A v'`), then
`chebyshevStencil A u' v' ⊆ chebyshevStencil A u v`, `u` agrees with `u'` on
`chebyshevStencilRows A u' v'`, and `v` agrees with `v'` on `chebyshevStencilCols A u' v'`. -/
theorem chebyshevStencil_subset_and_eq_of_norm_eq_next_step (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v)
    (hnorm : ‖A - vecMulVec (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v))‖ =
      ‖A - vecMulVec (chebyshevPhi A v) v‖) :
    chebyshevStencil A (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v)) ⊆
      chebyshevStencil A (chebyshevPhi A v) v ∧
    (∀ i ∈ chebyshevStencilRows A (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v)),
      chebyshevPhi A v i = chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)) i) ∧
    (∀ j ∈ chebyshevStencilCols A (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v)),
      v j = chebyshevPsi A (chebyshevPhi A v) j) := by
  set u := chebyshevPhi A v
  set v' := chebyshevPsi A u
  set u' := chebyshevPhi A v'
  have hu : IsChebyshevVec u := hA.chebyshevPhi hv
  have hv' : IsChebyshevVec v' := hA.chebyshevPsi hu
  have hle1 : ‖A - vecMulVec u v'‖ ≤ ‖A - vecMulVec u v‖ :=
    norm_sub_vecMulVec_chebyshevPsi_le hm A hu v
  have hle2 : ‖A - vecMulVec u' v'‖ ≤ ‖A - vecMulVec u v'‖ :=
    norm_sub_vecMulVec_chebyshevPhi_le hn A hv' u
  have hnorm1 : ‖A - vecMulVec u v‖ = ‖A - vecMulVec u v'‖ := by linarith
  have hu'_eq : chebyshevPsi Aᵀ v' = u' := by
    rw [chebyshevPsi_eq_chebyshevPhi_transpose, transpose_transpose]
  have hnorm2T : ‖Aᵀ - vecMulVec v' u‖ = ‖Aᵀ - vecMulVec v' (chebyshevPsi Aᵀ v')‖ := by
    rw [hu'_eq, norm_transpose_sub_vecMulVec, norm_transpose_sub_vecMulVec]
    linarith
  have hsub1 : chebyshevStencil A u v' ⊆ chebyshevStencil A u v :=
    chebyshevStencil_chebyshevPsi_subset hm hu hnorm1
  have hsub2T := chebyshevStencil_chebyshevPsi_subset hn hv' hnorm2T
  rw [hu'_eq] at hsub2T
  have hsub2 : chebyshevStencil A u' v' ⊆ chebyshevStencil A u v' := fun p hp ↦
    swap_mem_chebyshevStencil_transpose_iff.mp
      (hsub2T (swap_mem_chebyshevStencil_transpose_iff.mpr hp))
  refine ⟨hsub2.trans hsub1, ?_, ?_⟩
  · intro i hi
    have hiT : i ∈ chebyshevStencilCols Aᵀ v' (chebyshevPsi Aᵀ v') := by
      rwa [hu'_eq, chebyshevStencilCols_transpose]
    have heq := ((mem_chebyshevStencilCols_chebyshevPsi_iff hn hv' hnorm2T i).mp hiT).2
    rwa [hu'_eq] at heq
  · intro j hj
    obtain ⟨i, hi⟩ := mem_chebyshevStencilCols_iff.mp hj
    have hj' : j ∈ chebyshevStencilCols A u v' :=
      mem_chebyshevStencilCols_iff.mpr ⟨i, hsub2 hi⟩
    exact ((mem_chebyshevStencilCols_chebyshevPsi_iff hm hu hnorm1 j).mp hj').2

/-- Backward transfer of a specific two-dimensional alternance across one alternating minimization
round when the Chebyshev residual norm is unchanged. -/
theorem isTwoDimAlternance_of_norm_eq_next_step (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hnorm : ‖A - vecMulVec (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v))‖ =
      ‖A - vecMulVec (chebyshevPhi A v) v‖)
    (hAlt : IsTwoDimAlternance A (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
      (chebyshevPsi A (chebyshevPhi A v)) rowSeq colSeq) :
    IsTwoDimAlternance A (chebyshevPhi A v) v rowSeq colSeq := by
  obtain ⟨hsub, hu_eq, hv_eq⟩ :=
    chebyshevStencil_subset_and_eq_of_norm_eq_next_step hm hn hA hv hnorm
  set u := chebyshevPhi A v
  set v' := chebyshevPsi A u
  set u' := chebyshevPhi A v'
  obtain ⟨-, -, hk, hinj, hmem', hsign'⟩ := hAlt
  have htau_eq : ∀ i j, (i, j) ∈ chebyshevStencil A u' v' →
      chebyshevSignTensor A u v i j = chebyshevSignTensor A u' v' i j := by
    intro i j hij
    have hi : u i = u' i := hu_eq i (mem_chebyshevStencilRows_iff.mpr ⟨j, hij⟩)
    have hj : v j = v' j := hv_eq j (mem_chebyshevStencilCols_iff.mpr ⟨i, hij⟩)
    simp only [chebyshevSignTensor_def, hi, hj]
  refine ⟨hA.chebyshevPhi hv, hv, hk, hinj, fun s ↦ ⟨hsub (hmem' s).1, hsub (hmem' s).2⟩,
    fun s ↦ ?_⟩
  rw [htau_eq _ _ (hmem' s).1, htau_eq _ _ (hmem' s).2, htau_eq _ _ (hmem' ⟨0, s.pos⟩).1]
  exact hsign' s

/-- Backward transfer of `HasTwoDimAlternance` across one alternating minimization round when the
Chebyshev residual norm is unchanged. -/
theorem hasTwoDimAlternance_of_norm_eq_next_step (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v)
    (hnorm : ‖A - vecMulVec (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
        (chebyshevPsi A (chebyshevPhi A v))‖ =
      ‖A - vecMulVec (chebyshevPhi A v) v‖)
    (hAlt : HasTwoDimAlternance A (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A v)))
      (chebyshevPsi A (chebyshevPhi A v))) :
    HasTwoDimAlternance A (chebyshevPhi A v) v := by
  obtain ⟨k, rowSeq, colSeq, h⟩ := hAlt
  exact ⟨k, rowSeq, colSeq, isTwoDimAlternance_of_norm_eq_next_step hm hn hA hv hnorm h⟩

end StencilAlternance

/-! ### Part 5: Normalized iterates, compactness, and existence of two-dimensional alternances -/

section ExistenceAlternance

variable {m n : ℕ}

/-- Normalized alternating minimization sequence $w_k = v^{(k)} / \|v^{(k)}\|_\infty$. -/
noncomputable def normalizedAltMinV (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  (‖altMinV A v k‖)⁻¹ • altMinV A v k

theorem normalizedAltMinV_def (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℕ) :
    normalizedAltMinV A v k = (‖altMinV A v k‖)⁻¹ • altMinV A v k := by rfl

/-- Every normalized iterate `normalizedAltMinV A v k` is a Chebyshev vector when `0 < n`,
`PreservesChebyshev A`, and `v` is Chebyshev. -/
theorem isChebyshevVec_normalizedAltMinV (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) (k : ℕ) :
    IsChebyshevVec (normalizedAltMinV A v k) := by
  have hvk := hA.isChebyshevVec_altMinV hv k
  exact hvk.smul (inv_ne_zero (hvk.norm_pos hn).ne')

/-- For `0 < n`, `PreservesChebyshev A`, and Chebyshev `v`, every normalized iterate
`normalizedAltMinV A v k` has Chebyshev norm `1`. -/
theorem norm_normalizedAltMinV_eq_one (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) (k : ℕ) :
    ‖normalizedAltMinV A v k‖ = 1 := by
  have hpos := (hA.isChebyshevVec_altMinV hv k).norm_pos hn
  rw [normalizedAltMinV_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

private lemma norm_normalizedAltMinV_le_one (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    (k : ℕ) :
    ‖normalizedAltMinV A v k‖ ≤ 1 := by
  rw [normalizedAltMinV_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  by_cases h0 : ‖altMinV A v k‖ = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0]

/-- Every sequence `normalizedAltMinV A v` admits at least one cluster point as `k → ∞`. -/
theorem exists_mapClusterPt_normalizedAltMinV (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, MapClusterPt w Filter.atTop (normalizedAltMinV A v) := by
  have hmem : Filter.Tendsto (normalizedAltMinV A v) Filter.atTop
      (Filter.principal (Metric.closedBall (0 : Fin n → ℝ) 1)) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_normalizedAltMinV_le_one A v k)
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : Fin n → ℝ) 1) hmem
  exact ⟨w, hw⟩

/-- Sequential compactness of `normalizedAltMinV A v`: there exists a strictly increasing index
sequence `φ : ℕ → ℕ` along which `normalizedAltMinV A v ∘ φ` converges in `Fin n → ℝ`. -/
theorem exists_tendsto_subseq_normalizedAltMinV (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∃ (w : Fin n → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Filter.Tendsto (normalizedAltMinV A v ∘ φ) Filter.atTop (nhds w) := by
  obtain ⟨w, hw⟩ := exists_mapClusterPt_normalizedAltMinV A v
  exact ⟨w, hw.tendsto_subseq⟩

private lemma tendsto_norm_sub_chebyshevPhi_altMinV (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) :
    Filter.Tendsto
      (fun k : ℕ ↦ ‖A - vecMulVec (chebyshevPhi A (altMinV A v k)) (altMinV A v k)‖)
      Filter.atTop (nhds (altMinEnergy A v)) := by
  have ht_low := tendsto_norm_sub_altMin_atTop hm hn hA hv
  have ht_high : Filter.Tendsto
      (fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v k) (altMinV A v k)‖)
      Filter.atTop (nhds (altMinEnergy A v)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp ht_low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_high
    (Filter.Eventually.of_forall fun k ↦ ?_)
    ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  · rw [← altMinU_succ]
    exact norm_sub_altMinV_le_prev hm hA hv (by omega)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [← altMinU_succ]
    exact norm_sub_altMinU_succ_le hn hA hv (r + 1)

/-- Convergent-subsequence form of limit-point regularity: if `normalizedAltMinV A v ∘ φ` converges
along a strictly increasing subsequence `φ` to `w` (with `1 < m`, `1 < n`, `PreservesChebyshev A`,
and Chebyshev `v`), then `w` is a unit-norm Chebyshev vector satisfying
`altMinEnergy A w = ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v`. -/
theorem isChebyshevVec_and_altMinEnergy_eq_of_tendsto_subseq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : Filter.Tendsto (normalizedAltMinV A v ∘ φ) Filter.atTop (nhds w)) :
    IsChebyshevVec w ∧ ‖w‖ = 1 ∧
      altMinEnergy A w = ‖A - vecMulVec (chebyshevPhi A w) w‖ ∧
      ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v := by
  set wSeq := normalizedAltMinV A v
  have hn_pos : 0 < n := by omega
  have hnorm_one : ∀ k : ℕ, ‖wSeq (φ k)‖ = 1 := fun k ↦
    norm_normalizedAltMinV_eq_one hn_pos hA hv (φ k)
  have hw_norm : ‖w‖ = 1 := tendsto_nhds_unique hw.norm
    (by simpa only [Function.comp_def, hnorm_one] using tendsto_const_nhds)
  set C := 4 * ‖A‖ / colMinGap A
  have hC_pos : 0 < C := by
    have h1 : 1 ≤ vecAmplitude (altMinV A v 1) :=
      one_le_vecAmplitude hn_pos (hA.isChebyshevVec_altMinV hv 1)
    exact lt_of_lt_of_le zero_lt_one (h1.trans (vecAmplitude_altMinV_le hm hn hA hv (le_refl 1)))
  have hw_cheb : IsChebyshevVec w := by
    rw [isChebyshevVec_def]
    intro j
    have hcoord_lim : Filter.Tendsto (fun k : ℕ ↦ |wSeq (φ k) j|) Filter.atTop (nhds |w j|) :=
      ((continuous_abs.comp (continuous_apply j)).tendsto w).comp hw
    have hbd : ∀ᶠ k : ℕ in Filter.atTop, 1 / C ≤ |wSeq (φ k) j| := by
      refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
      have hφk : 1 ≤ φ k := le_trans hk (hφ.id_le k)
      have hcheb_k := isChebyshevVec_normalizedAltMinV hn_pos hA hv (φ k)
      have hpos_vk := (hA.isChebyshevVec_altMinV hv (φ k)).norm_pos hn_pos
      have ham_le : vecAmplitude (wSeq (φ k)) ≤ C := by
        dsimp only [wSeq]
        rw [normalizedAltMinV_def, vecAmplitude_smul (inv_ne_zero hpos_vk.ne')]
        exact vecAmplitude_altMinV_le hm hn hA hv hφk
      have ham_pos : 0 < vecAmplitude (wSeq (φ k)) := vecAmplitude_pos hn_pos hcheb_k
      have hge := abs_apply_ge_norm_div_vecAmplitude hn_pos hcheb_k j
      rw [hnorm_one k] at hge
      exact (div_le_div_of_nonneg_left zero_le_one ham_pos ham_le).trans hge
    have hle : 1 / C ≤ |w j| := ge_of_tendsto hcoord_lim hbd
    exact abs_pos.mp (lt_of_lt_of_le (div_pos zero_lt_one hC_pos) hle)
  have hw_mem : w ∈ chebyshevVecSet n := mem_chebyshevVecSet_iff.mpr hw_cheb
  have hphi_cont : Filter.Tendsto (fun k : ℕ ↦ chebyshevPhi A (wSeq (φ k)))
      Filter.atTop (nhds (chebyshevPhi A w)) :=
    ((continuousOn_chebyshevPhi hn A).continuousAt
      ((isOpen_chebyshevVecSet n).mem_nhds hw_mem)).tendsto.comp hw
  have hmat_lim1 : Filter.Tendsto
      (fun k : ℕ ↦ ‖A - vecMulVec (chebyshevPhi A (wSeq (φ k))) (wSeq (φ k))‖)
      Filter.atTop (nhds ‖A - vecMulVec (chebyshevPhi A w) w‖) := by
    have hof : Continuous fun M : Fin m → Fin n → ℝ ↦ Matrix.of M := continuous_id
    have hvec : Filter.Tendsto
        (fun k : ℕ ↦ vecMulVec (chebyshevPhi A (wSeq (φ k))) (wSeq (φ k)))
        Filter.atTop (nhds (vecMulVec (chebyshevPhi A w) w)) :=
      (hof.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        (((continuous_apply i).tendsto _).comp hphi_cont).mul
          (((continuous_apply j).tendsto _).comp hw))
    exact (tendsto_const_nhds.sub hvec).norm
  have hvec_scale : ∀ k : ℕ,
      vecMulVec (chebyshevPhi A (wSeq k)) (wSeq k) =
        vecMulVec (chebyshevPhi A (altMinV A v k)) (altMinV A v k) := by
    intro k
    have hnz : ‖altMinV A v k‖ ≠ 0 := ((hA.isChebyshevVec_altMinV hv k).norm_pos hn_pos).ne'
    have hc : (‖altMinV A v k‖)⁻¹ ≠ 0 := inv_ne_zero hnz
    ext i j
    dsimp only [wSeq]
    rw [vecMulVec_apply, vecMulVec_apply, normalizedAltMinV_def,
      chebyshevPhi_smul_right A _ hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hnz]
  have hmat_lim2 : Filter.Tendsto
      (fun k : ℕ ↦ ‖A - vecMulVec (chebyshevPhi A (wSeq (φ k))) (wSeq (φ k))‖)
      Filter.atTop (nhds (altMinEnergy A v)) := by
    simp_rw [hvec_scale]
    exact (tendsto_norm_sub_chebyshevPhi_altMinV hm hn hA hv).comp hφ.tendsto_atTop
  have hnorm_eq_E : ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v :=
    tendsto_nhds_unique hmat_lim1 hmat_lim2
  have hEw_le : altMinEnergy A w ≤ ‖A - vecMulVec (chebyshevPhi A w) w‖ :=
    altMinEnergy_le_norm_sub_chebyshevPhi hm hA hw_cheb
  have hEv_le_Ew : altMinEnergy A v ≤ altMinEnergy A w := by
    by_contra hlt
    push Not at hlt
    have hy_gt : altMinEnergy A w < (altMinEnergy A w + altMinEnergy A v) / 2 := by linarith
    have husc := (upperSemicontinuousOn_altMinEnergy hm hn hA w hw_mem) _ hy_gt
    rw [(isOpen_chebyshevVecSet n).nhdsWithin_eq hw_mem] at husc
    obtain ⟨k, hk_lt⟩ := (hw.eventually husc).exists
    have hEk_eq : altMinEnergy A (wSeq (φ k)) = altMinEnergy A v := by
      have hc : (‖altMinV A v (φ k)‖)⁻¹ ≠ 0 :=
        inv_ne_zero ((hA.isChebyshevVec_altMinV hv (φ k)).norm_pos hn_pos).ne'
      dsimp only [wSeq]
      rw [normalizedAltMinV_def, altMinEnergy_smul A _ hc, altMinEnergy_altMinV hm hn hA hv (φ k)]
    rw [Function.comp_apply, hEk_eq] at hk_lt
    linarith
  exact ⟨hw_cheb, hw_norm, by linarith, hnorm_eq_E⟩

/-- Cluster-point form of limit-point regularity: if `w` is a `MapClusterPt` of
`normalizedAltMinV A v` as `k → ∞` (with `1 < m`, `1 < n`, `PreservesChebyshev A`, and Chebyshev
`v`), then `w` is a unit-norm Chebyshev vector satisfying
`altMinEnergy A w = ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v`. -/
theorem isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ}
    (hw : MapClusterPt w Filter.atTop (normalizedAltMinV A v)) :
    IsChebyshevVec w ∧ ‖w‖ = 1 ∧
      altMinEnergy A w = ‖A - vecMulVec (chebyshevPhi A w) w‖ ∧
      ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v := by
  obtain ⟨φ, hφ, hlim⟩ := hw.tendsto_subseq
  exact isChebyshevVec_and_altMinEnergy_eq_of_tendsto_subseq hm hn hA hv hφ hlim

/-- If `‖A - vecMulVec (chebyshevPhi A v) v‖ = altMinEnergy A v` (with `1 < m`, `1 < n`,
`PreservesChebyshev A`, and Chebyshev `v`), then `(A, chebyshevPhi A v, v)` admits a
two-dimensional alternance. -/
theorem hasTwoDimAlternance_of_norm_eq_altMinEnergy (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) (hE : ‖A - vecMulVec (chebyshevPhi A v) v‖ = altMinEnergy A v) :
    HasTwoDimAlternance A (chebyshevPhi A v) v := by
  have hall_eq : ∀ k : ℕ,
      ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v k)‖ = altMinEnergy A v ∧
        ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖ = altMinEnergy A v := by
    intro k
    induction k with
    | zero =>
      have h0 : ‖A - vecMulVec (altMinU A v 1) (altMinV A v 0)‖ = altMinEnergy A v := by
        simpa only [altMinU_succ, altMinV_zero] using hE
      have h1_le := norm_sub_altMinV_le_prev hm hA hv (k := 1) (le_refl 1)
      have h1_ge := altMinEnergy_le_norm_sub_altMin A v 0
      exact ⟨h0, by linarith⟩
    | succ k ih =>
      have hu_le := norm_sub_altMinU_succ_le hn hA hv (k + 1)
      have hv_le := norm_sub_altMinV_le_prev hm hA hv (k := k + 1 + 1) (by omega)
      rw [Nat.add_sub_cancel] at hv_le
      have hv_ge := altMinEnergy_le_norm_sub_altMin A v (k + 1)
      exact ⟨by linarith [ih.2], by linarith [ih.2]⟩
  let S : ℕ → Finset (Fin m × Fin n) :=
    fun k ↦ chebyshevStencil A (altMinU A v (k + 1)) (altMinV A v k)
  let Tmid : ℕ → Finset (Fin m × Fin n) :=
    fun k ↦ chebyshevStencil A (altMinU A v (k + 1)) (altMinV A v (k + 1))
  have hsub_mid : ∀ k : ℕ, Tmid k ⊆ S k := by
    intro k
    have hnorm_k : ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v k)‖ =
        ‖A - vecMulVec (altMinU A v (k + 1)) (chebyshevPsi A (altMinU A v (k + 1)))‖ := by
      rw [← altMinV_succ, (hall_eq k).1, (hall_eq k).2]
    simpa only [Tmid, S, altMinV_succ] using
      chebyshevStencil_chebyshevPsi_subset hm (hA.isChebyshevVec_altMinU hv (k + 1)) hnorm_k
  have hsub_next : ∀ k : ℕ, S (k + 1) ⊆ Tmid k := by
    intro k p hp
    have hv_k1 := hA.isChebyshevVec_altMinV hv (k + 1)
    have hu_eq : chebyshevPsi Aᵀ (altMinV A v (k + 1)) = altMinU A v (k + 2) := by
      rw [chebyshevPsi_eq_chebyshevPhi_transpose, transpose_transpose, altMinU_succ]
    have hnormT : ‖Aᵀ - vecMulVec (altMinV A v (k + 1)) (altMinU A v (k + 1))‖ =
        ‖Aᵀ - vecMulVec (altMinV A v (k + 1)) (chebyshevPsi Aᵀ (altMinV A v (k + 1)))‖ := by
      rw [hu_eq, norm_transpose_sub_vecMulVec, norm_transpose_sub_vecMulVec,
        (hall_eq k).2, (hall_eq (k + 1)).1]
    have hsubT := chebyshevStencil_chebyshevPsi_subset hn hv_k1 hnormT
    rw [hu_eq] at hsubT
    exact swap_mem_chebyshevStencil_transpose_iff.mp
      (hsubT (swap_mem_chebyshevStencil_transpose_iff.mpr hp))
  obtain ⟨k₀, hk₀_eq⟩ : ∃ k : ℕ, Tmid k = S k := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k : ℕ, (S (k + 1)).card < (S k).card := fun k ↦
      (Finset.card_le_card (hsub_next k)).trans_lt
        (Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub_mid k, hno k⟩))
    have hbound : ∀ t : ℕ, (S t).card + t ≤ (S 0).card := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => have := hstrict t; omega
    have hcontra := hbound ((S 0).card + 1)
    omega
  have hAlt_k₀ : HasTwoDimAlternance A (chebyshevPhi A (altMinV A v k₀)) (altMinV A v k₀) := by
    refine hasTwoDimAlternance_of_chebyshevStencil_eq hm hn hA (hA.isChebyshevVec_altMinV hv k₀)
      ?_ ?_
    · rw [← altMinU_succ, ← altMinV_succ, (hall_eq k₀).1, (hall_eq k₀).2]
    · simpa only [Tmid, S, altMinU_succ, altMinV_succ] using hk₀_eq
  have hdescend : ∀ k : ℕ,
      HasTwoDimAlternance A (chebyshevPhi A (altMinV A v k)) (altMinV A v k) →
        HasTwoDimAlternance A (chebyshevPhi A v) v := by
    intro k
    induction k with
    | zero => intro h; simpa only [altMinV_zero] using h
    | succ k ih =>
      intro hk1
      have hnorm_step :
          ‖A - vecMulVec (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A (altMinV A v k))))
              (chebyshevPsi A (chebyshevPhi A (altMinV A v k)))‖ =
            ‖A - vecMulVec (chebyshevPhi A (altMinV A v k)) (altMinV A v k)‖ := by
        rw [← altMinU_succ, ← altMinV_succ, ← altMinU_succ, (hall_eq (k + 1)).1, (hall_eq k).1]
      have hk1' :
          HasTwoDimAlternance A
            (chebyshevPhi A (chebyshevPsi A (chebyshevPhi A (altMinV A v k))))
            (chebyshevPsi A (chebyshevPhi A (altMinV A v k))) := by
        simpa only [altMinV_succ, altMinU_succ] using hk1
      exact ih (hasTwoDimAlternance_of_norm_eq_next_step hm hn hA
        (hA.isChebyshevVec_altMinV hv k) hnorm_step hk1')
  exact hdescend k₀ hAlt_k₀

/-- Combined compactness and alternance existence theorem: for `1 < m`, `1 < n`,
`PreservesChebyshev A`, and Chebyshev `v`, there exists a unit-norm Chebyshev limit point `w` of
`normalizedAltMinV A v` achieving `altMinEnergy A v` such that `(A, chebyshevPhi A w, w)` admits a
two-dimensional alternance. -/
theorem exists_limit_chebyshevVec_hasTwoDimAlternance (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) :
    ∃ w : Fin n → ℝ, MapClusterPt w Filter.atTop (normalizedAltMinV A v) ∧
      IsChebyshevVec w ∧ ‖w‖ = 1 ∧
      altMinEnergy A w = altMinEnergy A v ∧
      ‖A - vecMulVec (chebyshevPhi A w) w‖ = altMinEnergy A v ∧
      HasTwoDimAlternance A (chebyshevPhi A w) w := by
  obtain ⟨w, hw_cl⟩ := exists_mapClusterPt_normalizedAltMinV A v
  obtain ⟨hw_cheb, hw_norm, hEw, hnormE⟩ :=
    isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt hm hn hA hv hw_cl
  have hAlt := hasTwoDimAlternance_of_norm_eq_altMinEnergy hm hn hA hw_cheb hEw.symm
  exact ⟨w, hw_cl, hw_cheb, hw_norm, hEw.trans hnormE, hnormE, hAlt⟩

end ExistenceAlternance

/-! ### Benchmark non-vacuity on the nonsingular matrix `benchmarkMatrix3 ∈ PC_{3,3}` -/

/-- Non-vacuity witness on the nonsingular matrix `benchmarkMatrix3 ∈ PC_{3,3}`: starting from the
all-ones Chebyshev vector, `normalizedAltMinV benchmarkMatrix3 (fun _ ↦ 1)` admits a unit-norm
Chebyshev cluster point `w` achieving the limiting energy and admitting a two-dimensional
alternance. -/
theorem benchmarkMatrix3_exists_hasTwoDimAlternance :
    ∃ w : Fin 3 → ℝ,
      MapClusterPt w Filter.atTop (normalizedAltMinV benchmarkMatrix3 (fun _ ↦ 1)) ∧
        IsChebyshevVec w ∧ ‖w‖ = 1 ∧
        ‖benchmarkMatrix3 - vecMulVec (chebyshevPhi benchmarkMatrix3 w) w‖ =
          altMinEnergy benchmarkMatrix3 (fun _ ↦ 1) ∧
        HasTwoDimAlternance benchmarkMatrix3 (chebyshevPhi benchmarkMatrix3 w) w := by
  have hv : IsChebyshevVec (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    rw [isChebyshevVec_def]
    intro _
    exact one_ne_zero
  obtain ⟨w, hw_cl, hw_cheb, hw_norm, -, hnormE, hAlt⟩ :=
    exists_limit_chebyshevVec_hasTwoDimAlternance (by decide) (by decide)
      benchmarkMatrix3_preservesChebyshev hv
  exact ⟨w, hw_cl, hw_cheb, hw_norm, hnormE, hAlt⟩

end Matrix

end Papers.arxiv_2212_01438

end
