/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583,
   https://arxiv.org/abs/2208.12583, DOI: https://doi.org/10.1007/s10915-023-02171-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnreducedTridiagonal

/-!
# Grünbaum's Symmetric Tridiagonal Matrix `J(p, q)` for Periodic Prolate Submatrices

Formalization of Section 2.3 of Simon Dirckx, Daan Huybrechs, and
Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), built directly on
`PaperLib.Analysis.Matrix.UnreducedTridiagonal` inside `namespace Papers.arxiv_2208_12583`.

In `0`-based indexing (`k : Fin q` and `k : Fin (q - 1)` corresponding to `1`-based indices
`k + 1` in `fouriersub.tex` lines 167–171), Grünbaum's `q × q` real symmetric tridiagonal matrix
`prolateTridiag N p q` has diagonal entries
`cos(π * (2 * k + 1 - q) / N) * cos(p * π / N)` and super- and subdiagonal entries
`-sin(π * (k + 1) / N) * sin(π * (q - (k + 1)) / N)`. Under `[NeZero N]` and `q ≤ N`, every
off-diagonal entry is strictly negative, so `prolateTridiag N p q` is unreduced, has simple
strictly ordered spectrum, and forces every commuting matrix `S` to inherit its eigenvectors.

## Main declarations

- **Matrix and entry definitions**: `prolateTridiagDiag`,
  `prolateTridiagDiag_def`, `prolateTridiagDiag_apply`,
  `prolateTridiagOffDiag`, `prolateTridiagOffDiag_def`,
  `prolateTridiagOffDiag_apply`, `prolateTridiag`, `prolateTridiag_def`,
  `isSymm_prolateTridiag`, `isHermitian_prolateTridiag`,
  `prolateTridiag_apply_self`, `prolateTridiag_succ`,
  `prolateTridiag_pred`, `prolateTridiag_eq_zero_of_dist_gt_one`,
  `prolateTridiag_mulVec_apply`.
- **Unreducedness, simple spectrum, and commuting eigenvector inheritance** (for `[NeZero N]` and
  `q ≤ N`): `prolateTridiagOffDiag_neg`, `prolateTridiagOffDiag_ne_zero`,
  `prolateTridiag_finrank_eigenspace_le_one`,
  `prolateTridiag_map_finrank_eigenspace_le_one`,
  `prolateTridiag_injective_eigenvalues`, `prolateTridiag_strictAnti_eigenvalues₀`,
  `prolateTridiag_strictMono_eigenvaluesInc`,
  `prolateTridiag_map_injective_eigenvalues`,
  `prolateTridiag_map_strictAnti_eigenvalues₀`,
  `exists_smul_eq_of_prolateTridiag_mulVec_eq_smul`,
  `exists_smul_eq_of_prolateTridiag_map_mulVec_eq_smul`,
  `exists_smul_eq_of_commute_prolateTridiag`,
  `exists_real_smul_eq_of_commute_prolateTridiag_map`,
  `exists_smul_eigenvectorBasis_of_commute_prolateTridiag`,
  `exists_diag_of_commute_prolateTridiag`.
- **Concrete witnesses**: `prolateTridiag_three_two_two_witness`,
  `prolateTridiag_three_one_two_and_two_one_witness`.

## Source correspondence

Corresponds to `fouriersub.tex`, Section 2.3
(`\label{ss:tridiag}`, lines 161–180):
- Diagonal entry formula (`fouriersub.tex:167`): `prolateTridiagDiag`.
- Superdiagonal and symmetric subdiagonal entry formula (`fouriersub.tex:171–173`):
  `prolateTridiagOffDiag`, `prolateTridiag`, `isSymm_prolateTridiag`.
- Nonzero off-diagonal entries (`fouriersub.tex:173`): `prolateTridiagOffDiag_neg`,
  `prolateTridiagOffDiag_ne_zero`.
- Simple spectrum via unreducedness (`fouriersub.tex:173`):
  `prolateTridiag_finrank_eigenspace_le_one`,
  `prolateTridiag_map_finrank_eigenspace_le_one`,
  `prolateTridiag_injective_eigenvalues`, `prolateTridiag_strictAnti_eigenvalues₀`,
  `prolateTridiag_strictMono_eigenvaluesInc`,
  `prolateTridiag_map_injective_eigenvalues`,
  `prolateTridiag_map_strictAnti_eigenvalues₀`.
- Eigenvectors of `J(p, q)` inherited by commuting matrices (`fouriersub.tex:175–180`):
  `exists_smul_eq_of_commute_prolateTridiag`,
  `exists_real_smul_eq_of_commute_prolateTridiag_map`,
  `exists_smul_eigenvectorBasis_of_commute_prolateTridiag`,
  `exists_diag_of_commute_prolateTridiag`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Grünbaum's Symmetric Tridiagonal Matrix `J(p, q)` -/

section DefinitionAndBasic

/-- Diagonal entries of Grünbaum's symmetric tridiagonal matrix `J(p, q)` in `0`-based
indexing: `[J(p, q)]_{k, k} = cos(π (2k + 1 - q) / N) * cos(p π / N)`. -/
noncomputable def prolateTridiagDiag (N p q : ℕ) (k : Fin q) : ℝ :=
  Real.cos (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) *
    Real.cos ((p : ℝ) * Real.pi / (N : ℝ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.prolateTridiagDiag`. -/
theorem prolateTridiagDiag_def (N p q : ℕ) :
    prolateTridiagDiag N p q = fun k : Fin q ↦
      Real.cos (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) *
        Real.cos ((p : ℝ) * Real.pi / (N : ℝ)) := rfl

@[simp, grind =]
theorem prolateTridiagDiag_apply (N p q : ℕ) (k : Fin q) :
    prolateTridiagDiag N p q k =
      Real.cos (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) *
        Real.cos ((p : ℝ) * Real.pi / (N : ℝ)) := rfl

/-- Superdiagonal and subdiagonal entries of Grünbaum's symmetric tridiagonal matrix `J(p, q)` in
`0`-based indexing: `[J(p, q)]_{k, k + 1} = -sin(π (k + 1) / N) * sin(π (q - (k + 1)) / N)`. -/
noncomputable def prolateTridiagOffDiag (N q : ℕ) (k : Fin (q - 1)) : ℝ :=
  -Real.sin (Real.pi * ((k : ℝ) + 1) / (N : ℝ)) *
    Real.sin (Real.pi * ((q : ℝ) - ((k : ℝ) + 1)) / (N : ℝ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.prolateTridiagOffDiag`. -/
theorem prolateTridiagOffDiag_def (N q : ℕ) :
    prolateTridiagOffDiag N q = fun k : Fin (q - 1) ↦
      -Real.sin (Real.pi * ((k : ℝ) + 1) / (N : ℝ)) *
        Real.sin (Real.pi * ((q : ℝ) - ((k : ℝ) + 1)) / (N : ℝ)) := rfl

@[simp, grind =]
theorem prolateTridiagOffDiag_apply (N q : ℕ) (k : Fin (q - 1)) :
    prolateTridiagOffDiag N q k =
      -Real.sin (Real.pi * ((k : ℝ) + 1) / (N : ℝ)) *
        Real.sin (Real.pi * ((q : ℝ) - ((k : ℝ) + 1)) / (N : ℝ)) := rfl

/-- Grünbaum's `q × q` real symmetric tridiagonal matrix `J(p, q)` associated with a `p × q`
submatrix of the `N`-point discrete Fourier transform matrix. -/
noncomputable def prolateTridiag (N p q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  symTridiag q (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q)

/-- Definitional expansion of `Papers.arxiv_2208_12583.prolateTridiag`. -/
theorem prolateTridiag_def (N p q : ℕ) :
    prolateTridiag N p q = symTridiag q (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q) :=
  rfl

/-- Grünbaum's tridiagonal matrix `prolateTridiag N p q` is symmetric. -/
theorem isSymm_prolateTridiag (N p q : ℕ) : (prolateTridiag N p q).IsSymm :=
  isSymm_symTridiag q (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q)

/-- Grünbaum's tridiagonal matrix `prolateTridiag N p q` is Hermitian over `ℝ`. -/
theorem isHermitian_prolateTridiag (N p q : ℕ) : (prolateTridiag N p q).IsHermitian :=
  isHermitian_symTridiag q (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q)

/-- Diagonal entries of `Papers.arxiv_2208_12583.prolateTridiag`. -/
theorem prolateTridiag_apply_self (N p q : ℕ) (i : Fin q) :
    prolateTridiag N p q i i = prolateTridiagDiag N p q i :=
  symTridiag_apply_self (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q) i

/-- First superdiagonal entries of `Papers.arxiv_2208_12583.prolateTridiag`. -/
theorem prolateTridiag_succ (N p q : ℕ) (i : Fin (q - 1)) :
    prolateTridiag N p q ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = prolateTridiagOffDiag N q i :=
  symTridiag_succ (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q) i

/-- First subdiagonal entries of `Papers.arxiv_2208_12583.prolateTridiag`. -/
theorem prolateTridiag_pred (N p q : ℕ) (i : Fin (q - 1)) :
    prolateTridiag N p q ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = prolateTridiagOffDiag N q i :=
  symTridiag_pred (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q) i

/-- Off-tridiagonal entries of `Papers.arxiv_2208_12583.prolateTridiag` vanish. -/
theorem prolateTridiag_eq_zero_of_dist_gt_one (N p q : ℕ) {i j : Fin q}
    (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    prolateTridiag N p q i j = 0 :=
  symTridiag_eq_zero_of_dist_gt_one (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q)
    hij h1 h2

/-- Explicit three-term recurrence formula for applying `prolateTridiag N p q` to a vector `v`. -/
theorem prolateTridiag_mulVec_apply (N p q : ℕ) (v : Fin q → ℝ) (i : Fin q) :
    (prolateTridiag N p q *ᵥ v) i =
      (if h0 : 0 < i.1 then
        prolateTridiagOffDiag N q ⟨i.1 - 1, by omega⟩ * v ⟨i.1 - 1, by omega⟩
      else 0) +
        prolateTridiagDiag N p q i * v i +
        (if h1 : i.1 + 1 < q then
          prolateTridiagOffDiag N q ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩
        else 0) :=
  symTridiag_mulVec_apply q (prolateTridiagDiag N p q) (prolateTridiagOffDiag N q) v i

end DefinitionAndBasic

/-! ### 2. Unreducedness and Simple Spectrum -/

section UnreducedSpectrum

/-- When `N ≠ 0` and `q ≤ N`, every off-diagonal entry of `prolateTridiag N p q` is strictly
negative. -/
theorem prolateTridiagOffDiag_neg {N q : ℕ} [NeZero N] (hq : q ≤ N) (k : Fin (q - 1)) :
    prolateTridiagOffDiag N q k < 0 := by
  rw [prolateTridiagOffDiag_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_lt : k.1 + 1 < q := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_lt_N : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hk_lt.trans_le hq
  have hqk_pos : (0 : ℝ) < (q : ℝ) - ((k : ℝ) + 1) := by
    have : (k : ℝ) + 1 < (q : ℝ) := by exact_mod_cast hk_lt
    linarith
  have hqk_lt_N : (q : ℝ) - ((k : ℝ) + 1) < (N : ℝ) := by
    have hq_le : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq
    linarith
  have hsin1 : 0 < Real.sin (Real.pi * ((k : ℝ) + 1) / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos hk1_pos) hN_pos)
      ((div_lt_iff₀ hN_pos).mpr (mul_lt_mul_of_pos_left hk1_lt_N Real.pi_pos))
  have hsin2 : 0 < Real.sin (Real.pi * ((q : ℝ) - ((k : ℝ) + 1)) / (N : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos hqk_pos) hN_pos)
      ((div_lt_iff₀ hN_pos).mpr (mul_lt_mul_of_pos_left hqk_lt_N Real.pi_pos))
  rw [neg_mul, neg_lt_zero]
  exact mul_pos hsin1 hsin2

/-- When `N ≠ 0` and `q ≤ N`, every off-diagonal entry of `prolateTridiag N p q` is nonzero. -/
theorem prolateTridiagOffDiag_ne_zero {N q : ℕ} [NeZero N] (hq : q ≤ N) (k : Fin (q - 1)) :
    prolateTridiagOffDiag N q k ≠ 0 :=
  (prolateTridiagOffDiag_neg hq k).ne

/-- Every real eigenspace of `prolateTridiag N p q` has dimension at most `1` when `N ≠ 0` and
`q ≤ N`. -/
theorem prolateTridiag_finrank_eigenspace_le_one {N q : ℕ} [NeZero N] (p : ℕ) (hq : q ≤ N)
    (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (prolateTridiag N p q)) μ) ≤ 1 :=
  symTridiag_finrank_eigenspace_le_one (prolateTridiagDiag N p q)
    (prolateTridiagOffDiag_ne_zero hq) μ

/-- Over any field algebra `K` over `ℝ` (including `ℂ`), every eigenspace of the lifted matrix
`(prolateTridiag N p q).map (algebraMap ℝ K)` has `K`-dimension at most `1` when `N ≠ 0` and
`q ≤ N`. -/
theorem prolateTridiag_map_finrank_eigenspace_le_one {K : Type*} [Field K] [Algebra ℝ K]
    {N q : ℕ} [NeZero N] (p : ℕ) (hq : q ≤ N) (μ : K) :
    Module.finrank K
      (Module.End.eigenspace (Matrix.toLin' ((prolateTridiag N p q).map (algebraMap ℝ K))) μ) ≤ 1 :=
  symTridiag_map_finrank_eigenspace_le_one (prolateTridiagDiag N p q)
    (prolateTridiagOffDiag_ne_zero hq) μ

/-- The matrix-indexed eigenvalues of `prolateTridiag N p q` are pairwise distinct when `N ≠ 0`
and `q ≤ N`. -/
theorem prolateTridiag_injective_eigenvalues {N q : ℕ} [NeZero N] (p : ℕ) (hq : q ≤ N) :
    Function.Injective (isHermitian_prolateTridiag N p q).eigenvalues :=
  symTridiag_injective_eigenvalues (prolateTridiagDiag N p q) (prolateTridiagOffDiag_ne_zero hq)

/-- The decreasing eigenvalues `eigenvalues₀` of `prolateTridiag N p q` are strictly decreasing
when `N ≠ 0` and `q ≤ N`. -/
theorem prolateTridiag_strictAnti_eigenvalues₀ {N q : ℕ} [NeZero N] (p : ℕ) (hq : q ≤ N) :
    StrictAnti (isHermitian_prolateTridiag N p q).eigenvalues₀ :=
  symTridiag_strictAnti_eigenvalues₀ (prolateTridiagDiag N p q) (prolateTridiagOffDiag_ne_zero hq)

/-- The ascending eigenvalues `eigenvaluesInc` of `prolateTridiag N p q` are strictly increasing
when `N ≠ 0` and `q ≤ N`. -/
theorem prolateTridiag_strictMono_eigenvaluesInc {N q : ℕ} [NeZero N] (p : ℕ) (hq : q ≤ N) :
    StrictMono (isHermitian_prolateTridiag N p q).eigenvaluesInc :=
  symTridiag_strictMono_eigenvaluesInc (prolateTridiagDiag N p q) (prolateTridiagOffDiag_ne_zero hq)

/-- Casting `prolateTridiag N p q` to an `RCLike` scalar field `𝕜` preserves eigenvalue
injectivity when `N ≠ 0` and `q ≤ N`. -/
theorem prolateTridiag_map_injective_eigenvalues {𝕜 : Type*} [RCLike 𝕜] {N q : ℕ} [NeZero N]
    (p : ℕ) (hq : q ≤ N) :
    Function.Injective
      ((isHermitian_prolateTridiag N p q).map_algebraMap_real (𝕜 := 𝕜)).eigenvalues :=
  symTridiag_map_injective_eigenvalues (prolateTridiagDiag N p q) (prolateTridiagOffDiag_ne_zero hq)

/-- Casting `prolateTridiag N p q` to an `RCLike` scalar field `𝕜` preserves strict antitonicity
of `eigenvalues₀` when `N ≠ 0` and `q ≤ N`. -/
theorem prolateTridiag_map_strictAnti_eigenvalues₀ {𝕜 : Type*} [RCLike 𝕜] {N q : ℕ} [NeZero N]
    (p : ℕ) (hq : q ≤ N) :
    StrictAnti
      ((isHermitian_prolateTridiag N p q).map_algebraMap_real (𝕜 := 𝕜)).eigenvalues₀ :=
  symTridiag_map_strictAnti_eigenvalues₀ (prolateTridiagDiag N p q)
    (prolateTridiagOffDiag_ne_zero hq)

/-- Any two real eigenvectors of `prolateTridiag N p q` with the same eigenvalue are scalar
multiples when the second is nonzero (assuming `N ≠ 0` and `q ≤ N`). -/
theorem exists_smul_eq_of_prolateTridiag_mulVec_eq_smul {N p q : ℕ} [NeZero N] (hq : q ≤ N)
    {μ : ℝ} {u v : Fin q → ℝ} (hu : prolateTridiag N p q *ᵥ u = μ • u)
    (hv : prolateTridiag N p q *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ c : ℝ, u = c • v := by
  rw [prolateTridiag_def] at hu hv
  exact exists_smul_eq_of_symTridiag_mulVec_eq_smul (prolateTridiagOffDiag_ne_zero hq) hu hv hv0

/-- Over any field algebra `K` over `ℝ`, two eigenvectors of the lifted matrix
`(prolateTridiag N p q).map (algebraMap ℝ K)` with the same eigenvalue are scalar multiples when
the second is nonzero (assuming `N ≠ 0` and `q ≤ N`). -/
theorem exists_smul_eq_of_prolateTridiag_map_mulVec_eq_smul {K : Type*} [Field K] [Algebra ℝ K]
    {N p q : ℕ} [NeZero N] (hq : q ≤ N) {μ : K} {u v : Fin q → K}
    (hu : ((prolateTridiag N p q).map (algebraMap ℝ K)) *ᵥ u = μ • u)
    (hv : ((prolateTridiag N p q).map (algebraMap ℝ K)) *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    ∃ c : K, u = c • v := by
  rw [prolateTridiag_def] at hu hv
  exact exists_smul_eq_of_symTridiag_map_mulVec_eq_smul (prolateTridiagOffDiag_ne_zero hq) hu hv hv0

end UnreducedSpectrum

/-! ### 3. Simultaneous Eigenvectors and Diagonalization for Commuting Matrices -/

section CommutingInheritance

/-- When `N ≠ 0` and `q ≤ N`, every nonzero eigenvector of `prolateTridiag N p q` is an
eigenvector of any real matrix `S` commuting with `prolateTridiag N p q`. -/
theorem exists_smul_eq_of_commute_prolateTridiag {N p q : ℕ} [NeZero N] (hq : q ≤ N)
    {S : Matrix (Fin q) (Fin q) ℝ} (hcomm : Commute (prolateTridiag N p q) S)
    {μ : ℝ} {v : Fin q → ℝ} (hv0 : v ≠ 0) (hv : prolateTridiag N p q *ᵥ v = μ • v) :
    ∃ l : ℝ, S *ᵥ v = l • v := by
  rw [prolateTridiag_def] at hcomm hv
  exact exists_smul_eq_of_commute_symTridiag (prolateTridiagOffDiag_ne_zero hq) hcomm hv0 hv

/-- Over an `RCLike` scalar field `𝕜`, when `N ≠ 0` and `q ≤ N`, every nonzero eigenvector of
`(prolateTridiag N p q).map (algebraMap ℝ 𝕜)` is an eigenvector of any Hermitian matrix `S`
commuting with it, with a real eigenvalue `l : ℝ`. -/
theorem exists_real_smul_eq_of_commute_prolateTridiag_map {𝕜 : Type*} [RCLike 𝕜]
    {N p q : ℕ} [NeZero N] (hq : q ≤ N) {S : Matrix (Fin q) (Fin q) 𝕜} (hS : S.IsHermitian)
    (hcomm : Commute ((prolateTridiag N p q).map (algebraMap ℝ 𝕜)) S)
    {μ : 𝕜} {v : Fin q → 𝕜} (hv0 : v ≠ 0)
    (hv : ((prolateTridiag N p q).map (algebraMap ℝ 𝕜)) *ᵥ v = μ • v) :
    ∃ l : ℝ, S *ᵥ v = (l : 𝕜) • v := by
  rw [prolateTridiag_def] at hcomm hv
  exact exists_real_smul_eq_of_commute_symTridiag_map (prolateTridiagOffDiag_ne_zero hq) hS hcomm
    hv0 hv

/-- When `N ≠ 0` and `q ≤ N`, every basis eigenvector
`(isHermitian_prolateTridiag N p q).eigenvectorBasis k` of `prolateTridiag N p q` is an
eigenvector of any real matrix `S` commuting with `prolateTridiag N p q`. -/
theorem exists_smul_eigenvectorBasis_of_commute_prolateTridiag {N p q : ℕ} [NeZero N]
    (hq : q ≤ N) {S : Matrix (Fin q) (Fin q) ℝ} (hcomm : Commute (prolateTridiag N p q) S)
    (k : Fin q) :
    ∃ l : ℝ,
      S *ᵥ ⇑((isHermitian_prolateTridiag N p q).eigenvectorBasis k) =
        l • ⇑((isHermitian_prolateTridiag N p q).eigenvectorBasis k) := by
  rw [prolateTridiag_def] at hcomm
  exact exists_smul_eigenvectorBasis_of_commute_symTridiag (prolateTridiagOffDiag_ne_zero hq)
    hcomm k

/-- **Simultaneous diagonalization by the eigenbasis of `prolateTridiag N p q`**: when `N ≠ 0` and
`q ≤ N`, if `S` commutes with `prolateTridiag N p q`, then the orthogonal matrix
`U := (isHermitian_prolateTridiag N p q).eigenvectorUnitary` simultaneously diagonalizes `S`, i.e.,
`Uᵀ * S * U = diagonal l` for some `l : Fin q → ℝ`. -/
theorem exists_diag_of_commute_prolateTridiag {N p q : ℕ} [NeZero N] (hq : q ≤ N)
    {S : Matrix (Fin q) (Fin q) ℝ} (hcomm : Commute (prolateTridiag N p q) S) :
    let hJ := isHermitian_prolateTridiag N p q
    let U : Matrix (Fin q) (Fin q) ℝ := (hJ.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)
    ∃ l : Fin q → ℝ, Uᵀ * S * U = diagonal l := by
  rw [prolateTridiag_def] at hcomm
  exact exists_diag_of_commute_symTridiag (prolateTridiagOffDiag_ne_zero hq) hcomm

end CommutingInheritance

/-! ### 4. Concrete Low-Dimensional Witnesses -/

section Witnesses

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma prolateTridiagOffDiag_three_two :
    prolateTridiagOffDiag 3 2 = ![-3 / 4] := by
  ext k
  fin_cases k
  rw [prolateTridiagOffDiag_apply]
  have h1 : Real.pi * ((0 : ℕ) + 1 : ℝ) / (3 : ℕ) = Real.pi / 3 := by norm_num
  have h2 : Real.pi * ((2 : ℕ) - ((0 : ℕ) + 1 : ℝ)) / (3 : ℕ) = Real.pi / 3 := by norm_num
  rw [h1, h2, neg_mul, ← sq, Real.sq_sin_pi_div_three]
  norm_num

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h
  rfl

private lemma symTridiag_fin_two_const_diag_eigenvalues₀ (d c : ℝ) (hc : c ≤ 0) :
    let hJ := isHermitian_symTridiag 2 ![d, d] ![c]
    hJ.eigenvalues₀ 0 = d - c ∧ hJ.eigenvalues₀ 1 = d + c := by
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 ![d, d] ![c]
  have hS : J.IsSymm := isSymm_symTridiag 2 ![d, d] ![c]
  have htr : J.trace = 2 * d := by
    simp [J, Matrix.trace, Fin.sum_univ_two, symTridiag_def]
    ring
  have hdet : J.det = d ^ 2 - c ^ 2 := by
    rw [Matrix.det_fin_two]
    have h01 : J 0 1 = c := symTridiag_succ ![d, d] ![c] 0
    have h10 : J 1 0 = c := symTridiag_pred ![d, d] ![c] 0
    rw [h01, h10]
    simp [J, symTridiag_apply_self]
    ring
  have hdisc : Real.sqrt (J.trace ^ 2 - 4 * J.det) = -2 * c := by
    rw [show J.trace ^ 2 - 4 * J.det = (-2 * c) ^ 2 by rw [htr, hdet]; ring,
      Real.sqrt_sq (by linarith)]
  have hmax : (isHermitian_symTridiag 2 ![d, d] ![c]).maxEigenvalue = d - c := by
    rw [maxEigenvalue_fin_two_of_isSymm hS, hdisc, htr]
    ring
  have hmin : (isHermitian_symTridiag 2 ![d, d] ![c]).minEigenvalue = d + c := by
    rw [minEigenvalue_fin_two_of_isSymm hS, hdisc, htr]
    ring
  refine ⟨?_, ?_⟩
  · rw [IsHermitian.maxEigenvalue_def] at hmax
    exact (congrArg _ (Fin.ext rfl)).trans hmax
  · rw [IsHermitian.minEigenvalue_def, IsHermitian.eigenvaluesInc_def] at hmin
    exact (congrArg _ (Fin.ext (by simp))).trans hmin

/-- **Concrete `2 × 2` witness (`N = 3, p = 2, q = 2`)**: `prolateTridiag 3 2 2` equals
`symTridiag 2 ![-1 / 4, -1 / 4] ![-3 / 4]`, has strictly negative off-diagonal entry `-3 / 4`,
explicit eigenvectors `![1, 1]` (eigenvalue `-1`) and `![1, -1]` (eigenvalue `1 / 2`), and strictly
decreasing simple spectrum `λ₁ = -1 < 1 / 2 = λ₀`. -/
theorem prolateTridiag_three_two_two_witness :
    let J := prolateTridiag 3 2 2
    let hJ := isHermitian_prolateTridiag 3 2 2
    J = symTridiag 2 ![-1 / 4, -1 / 4] ![-3 / 4] ∧
      (∀ k : Fin 1, prolateTridiagOffDiag 3 2 k < 0) ∧
      J *ᵥ ![1, 1] = (-1 : ℝ) • ![1, 1] ∧
      J *ᵥ ![1, -1] = (1 / 2 : ℝ) • ![1, -1] ∧
      StrictAnti hJ.eigenvalues₀ ∧
      hJ.eigenvalues₀ 0 = 1 / 2 ∧
      hJ.eigenvalues₀ 1 = -1 ∧
      hJ.eigenvalues₀ 1 < hJ.eigenvalues₀ 0 := by
  dsimp only
  have hdiag : prolateTridiagDiag 3 2 2 = ![-1 / 4, -1 / 4] := by
    ext k
    fin_cases k
    · rw [prolateTridiagDiag_apply]
      have h1 : Real.pi * (2 * ((0 : ℕ) : ℝ) + 1 - (2 : ℕ)) / (3 : ℕ) = -(Real.pi / 3) := by
        ring
      have h2 : ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = 2 * Real.pi / 3 := by norm_num
      rw [h1, h2, Real.cos_neg, Real.cos_pi_div_three, cos_two_pi_div_three]
      norm_num
    · rw [prolateTridiagDiag_apply]
      have h1 : Real.pi * (2 * ((1 : ℕ) : ℝ) + 1 - (2 : ℕ)) / (3 : ℕ) = Real.pi / 3 := by
        norm_num
      have h2 : ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = 2 * Real.pi / 3 := by norm_num
      rw [h1, h2, Real.cos_pi_div_three, cos_two_pi_div_three]
      norm_num
  have hJ_eq : prolateTridiag 3 2 2 = symTridiag 2 ![-1 / 4, -1 / 4] ![-3 / 4] := by
    rw [prolateTridiag_def, hdiag, prolateTridiagOffDiag_three_two]
  have hoff_neg : ∀ k : Fin 1, prolateTridiagOffDiag 3 2 k < 0 :=
    prolateTridiagOffDiag_neg (by decide : 2 ≤ 3)
  have hv1 : prolateTridiag 3 2 2 *ᵥ ![1, 1] = (-1 : ℝ) • ![1, 1] := by
    rw [hJ_eq]
    ext i
    fin_cases i <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
        norm_num
  have hv2 : prolateTridiag 3 2 2 *ᵥ ![1, -1] = (1 / 2 : ℝ) • ![1, -1] := by
    rw [hJ_eq]
    ext i
    fin_cases i <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
        norm_num
  have hanti : StrictAnti (isHermitian_prolateTridiag 3 2 2).eigenvalues₀ :=
    prolateTridiag_strictAnti_eigenvalues₀ 2 (by decide : 2 ≤ 3)
  obtain ⟨heig0, heig1⟩ :=
    symTridiag_fin_two_const_diag_eigenvalues₀ (-1 / 4) (-3 / 4) (by norm_num)
  have h0 : (isHermitian_prolateTridiag 3 2 2).eigenvalues₀ 0 = 1 / 2 := by
    rw [eigenvalues₀_congr hJ_eq (isHermitian_prolateTridiag 3 2 2)
      (isHermitian_symTridiag 2 ![-1 / 4, -1 / 4] ![-3 / 4]), heig0]
    norm_num
  have h1 : (isHermitian_prolateTridiag 3 2 2).eigenvalues₀ 1 = -1 := by
    rw [eigenvalues₀_congr hJ_eq (isHermitian_prolateTridiag 3 2 2)
      (isHermitian_symTridiag 2 ![-1 / 4, -1 / 4] ![-3 / 4]), heig1]
    norm_num
  exact ⟨hJ_eq, hoff_neg, hv1, hv2, hanti, h0, h1, hanti (by decide : (0 : Fin 2) < 1)⟩

/-- **Concrete `2 × 2` (`N = 3, p = 1, q = 2`) and `1 × 1` (`N = 3, p = 2, q = 1`) witness**:
computes `prolateTridiag 3 1 2 = symTridiag 2 ![1 / 4, 1 / 4] ![-3 / 4]` with eigenvectors
`![1, -1]` (eigenvalue `1`) and `![1, 1]` (eigenvalue `-1 / 2`) and strictly decreasing spectrum,
together with `prolateTridiag 3 2 1 = Matrix.of (fun _ _ ↦ -1 / 2)`. -/
theorem prolateTridiag_three_one_two_and_two_one_witness :
    let J₁ := prolateTridiag 3 1 2
    let hJ₁ := isHermitian_prolateTridiag 3 1 2
    let J₂ := prolateTridiag 3 2 1
    J₁ = symTridiag 2 ![1 / 4, 1 / 4] ![-3 / 4] ∧
      J₁ *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] ∧
      J₁ *ᵥ ![1, 1] = (-1 / 2 : ℝ) • ![1, 1] ∧
      StrictAnti hJ₁.eigenvalues₀ ∧
      hJ₁.eigenvalues₀ 0 = 1 ∧
      hJ₁.eigenvalues₀ 1 = -1 / 2 ∧
      J₂ = Matrix.of fun _ _ ↦ (-1 / 2 : ℝ) := by
  dsimp only
  have hdiag1 : prolateTridiagDiag 3 1 2 = ![1 / 4, 1 / 4] := by
    ext k
    fin_cases k
    · rw [prolateTridiagDiag_apply]
      have h1 : Real.pi * (2 * ((0 : ℕ) : ℝ) + 1 - (2 : ℕ)) / (3 : ℕ) = -(Real.pi / 3) := by
        ring
      have h2 : ((1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 3 := by norm_num
      rw [h1, h2, Real.cos_neg, Real.cos_pi_div_three]
      norm_num
    · rw [prolateTridiagDiag_apply]
      have h1 : Real.pi * (2 * ((1 : ℕ) : ℝ) + 1 - (2 : ℕ)) / (3 : ℕ) = Real.pi / 3 := by
        norm_num
      have h2 : ((1 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 3 := by norm_num
      rw [h1, h2, Real.cos_pi_div_three]
      norm_num
  have hJ1_eq : prolateTridiag 3 1 2 = symTridiag 2 ![1 / 4, 1 / 4] ![-3 / 4] := by
    rw [prolateTridiag_def, hdiag1, prolateTridiagOffDiag_three_two]
  have hv1 : prolateTridiag 3 1 2 *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
    rw [hJ1_eq]
    ext i
    fin_cases i <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
        norm_num
  have hv2 : prolateTridiag 3 1 2 *ᵥ ![1, 1] = (-1 / 2 : ℝ) • ![1, 1] := by
    rw [hJ1_eq]
    ext i
    fin_cases i <;>
      · simp [mulVec, dotProduct, Fin.sum_univ_two, symTridiag_def]
        norm_num
  have hanti : StrictAnti (isHermitian_prolateTridiag 3 1 2).eigenvalues₀ :=
    prolateTridiag_strictAnti_eigenvalues₀ 1 (by decide : 2 ≤ 3)
  obtain ⟨heig0, heig1⟩ :=
    symTridiag_fin_two_const_diag_eigenvalues₀ (1 / 4) (-3 / 4) (by norm_num)
  have h0 : (isHermitian_prolateTridiag 3 1 2).eigenvalues₀ 0 = 1 := by
    rw [eigenvalues₀_congr hJ1_eq (isHermitian_prolateTridiag 3 1 2)
      (isHermitian_symTridiag 2 ![1 / 4, 1 / 4] ![-3 / 4]), heig0]
    norm_num
  have h1 : (isHermitian_prolateTridiag 3 1 2).eigenvalues₀ 1 = -1 / 2 := by
    rw [eigenvalues₀_congr hJ1_eq (isHermitian_prolateTridiag 3 1 2)
      (isHermitian_symTridiag 2 ![1 / 4, 1 / 4] ![-3 / 4]), heig1]
    norm_num
  have hJ2_eq : prolateTridiag 3 2 1 = Matrix.of fun _ _ ↦ (-1 / 2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [prolateTridiag_apply_self, prolateTridiagDiag_apply]
    have h1 : Real.pi * (2 * ((0 : ℕ) : ℝ) + 1 - (1 : ℕ)) / (3 : ℕ) = 0 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) * Real.pi / (3 : ℕ) = 2 * Real.pi / 3 := by norm_num
    rw [h1, h2, Real.cos_zero, cos_two_pi_div_three]
    norm_num
  exact ⟨hJ1_eq, hv1, hv2, hanti, h0, h1, hJ2_eq⟩

end Witnesses

end Papers.arxiv_2208_12583
