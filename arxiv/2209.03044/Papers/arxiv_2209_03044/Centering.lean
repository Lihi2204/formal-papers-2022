module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elia Saini,
"Centering toric arrangements of maximal rank", arXiv:2209.03044v5 (2026-06-29 revision),
https://arxiv.org/abs/2209.03044. Original paper copyright (c) 2022-2026 Elia Saini, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2209_03044.Basics

import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence

/-!
# Section 2: Centering Toric Arrangements of Maximal Rank, Minimality, and Integral Cohomology

This module formalizes Section 2 (*Results*) of Elia Saini, *Centering toric arrangements of
maximal rank* (`arXiv:2209.03044v5`, `2026-06-29` revision), proving that every toric arrangement
`A : ToricArrangement m n` in $(\mathbb{C}^\ast)^n$ (`1 ≤ m ≤ n`) whose associated integer exponent
matrix `A.matrix` has maximal rank `m` can be transformed by an explicit sequence of diffeomorphic
coordinate changes into a centered toric arrangement `B` whose complement manifold `B.complement` is
diffeomorphic to `A.complement`.

Following the four-step proof in Section 2 verbatim:

1. **Step 1 (Column permutation and integer upper triangularization)**:
   `Papers.arxiv_2209_03044.exists_perm_submatrix_det_ne_zero` permutes coordinates in
   `(Fin n → ℂ)ˣ` so that the leading $m \times m$ submatrix `M_A` of `(A.reindexCols σ).matrix` has
   nonzero determinant, and `Papers.arxiv_2209_03044.exists_unimodular_isUpperTriangular`
   applies Hermite normal form over `ℤ` to obtain a unimodular integer matrix `H_A ∈ GL_m(ℤ)` (with
   integer inverse `H_A⁻¹`) such that `M_A * H_A` is upper triangular with positive diagonal pivots.
2. **Step 2 (Block-diagonal unimodular monomial coordinate change)**:
   `Papers.arxiv_2209_03044.exists_upperTriangular_diffeomorph_complement` applies the
   block-diagonal monomial `C^r` diffeomorphism over `𝕜` induced by `blockDiagGL hmn H_A` to obtain
   an arrangement `C` with `C.complement` `C^r`-diffeomorphic to `A.complement` and upper-triangular
   leading $m \times m$ block.
3. **Step 3 (Recursive root-rescaling back-substitution)**:
   Starting with the explicit bottom-row pivot `m - 1` (`1 ≤ m`) in
   `Papers.arxiv_2209_03044.exists_first_pivot_coordScale` and iterating upward through rows
   `m - k` in `Papers.arxiv_2209_03044.exists_centered_of_isUpperTriangular`, single-coordinate
   complex root rescalings `coordScale` normalize every parameter to `1` without disturbing lower
   already-centered rows.
4. **Step 4, Corollaries, Non-Canonicity, and Concrete Non-Complexified Witness**:
   - `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement` (and its polymorphic
     `C^r`-over-`𝕜` generalization
     `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement_of_field`) establishes
     the main centering diffeomorphism theorem.
   - `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_rank_eq` and
     `Papers.arxiv_2209_03044.isTorsionFree_singularCohomology_complement_of_rank_eq` deduce
     minimality of `A.complement` and torsion-freeness of $H^k(M(\mathcal{A}), \mathbb{Z})$ (along
     with freeness over `ℤ` in
     `Papers.arxiv_2209_03044.free_singularCohomology_complement_of_rank_eq`).
   - `Papers.arxiv_2209_03044.exists_ne_coordScale_diffeomorph_of_two_le_natAbs` and
     `Papers.arxiv_2209_03044.nonempty_diffeomorph_complement_trans` formalize the closing note
     on the non-canonicity of the Step 3 root-rescaling diffeomorphisms whenever a pivot exponent
     satisfies `2 ≤ |d|` and the uniqueness of the diffeomorphism type of `A.complement`.
   - `Papers.arxiv_2209_03044.exampleMaximalRankArrangement` exhibits a concrete $2 \times 3$
     non-complexified maximal-rank arrangement instantiating all hypotheses and conclusions.

## Main declarations

- `Papers.arxiv_2209_03044.exists_perm_submatrix_det_ne_zero`,
  `Papers.arxiv_2209_03044.exists_unimodular_isUpperTriangular`: Step 1 coordinate permutation
  and unimodular integer upper triangularization.
- `Papers.arxiv_2209_03044.exists_upperTriangular_diffeomorph_complement`: Step 2
  block-diagonal monomial coordinate change on `(Fin n → ℂ)ˣ` and open complement manifolds.
- `Papers.arxiv_2209_03044.exists_first_pivot_coordScale`,
  `Papers.arxiv_2209_03044.exists_centered_of_isUpperTriangular`: Step 3 explicit first pivot
  rescaling and recursive back-substitution to a centered arrangement.
- `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement_of_field`,
  `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement`: polymorphic `C^r` (over
  any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]`) and smooth real (`C^∞` over `ℝ`)
  centering diffeomorphism theorems for maximal-rank toric arrangements.
- `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_rank_eq`: minimality of the
  complement manifold of a maximal-rank toric arrangement.
- `Papers.arxiv_2209_03044.free_singularCohomology_complement_of_rank_eq`,
  `Papers.arxiv_2209_03044.isTorsionFree_singularCohomology_complement_of_rank_eq`: freeness
  and torsion-freeness of the integral singular cohomology groups $H^k(M(\mathcal{A}), \mathbb{Z})$.
- `Papers.arxiv_2209_03044.exists_ne_coordScale_diffeomorph_of_two_le_natAbs`,
  `Papers.arxiv_2209_03044.nonempty_diffeomorph_complement_trans`: non-canonicity of Step 3
  root-rescaling diffeomorphisms when `2 ≤ |d|` and uniqueness of the complement diffeomorphism
  type.
- `Papers.arxiv_2209_03044.exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.not_isComplexified_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.one_mem_complement_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.rank_matrix_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.isTorsionFree_singularCohomology_exampleMaximalRankArrangement`,
  `Papers.arxiv_2209_03044.exists_ne_coordScale_diffeomorph_exampleMaximalRankArrangement`:
  concrete non-complexified $2 \times 3$ maximal-rank witness.

## Source correspondence

- `arXiv:2209.03044v5` (`2026-06-29` revision):
  - Section 2, Theorem 2.1 and Proof Steps 1–4:
    - Step 1: `Papers.arxiv_2209_03044.exists_perm_submatrix_det_ne_zero`,
      `Papers.arxiv_2209_03044.exists_unimodular_isUpperTriangular`.
    - Step 2: `Papers.arxiv_2209_03044.exists_upperTriangular_diffeomorph_complement`.
    - Step 3: `Papers.arxiv_2209_03044.exists_first_pivot_coordScale`,
      `Papers.arxiv_2209_03044.exists_centered_of_isUpperTriangular`.
    - Step 4 & Theorem 2.1:
      `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement_of_field`,
      `Papers.arxiv_2209_03044.exists_isCentered_diffeomorph_complement`.
  - Corollary 2.1:
    `Papers.arxiv_2209_03044.isMinimalCWSpace_complement_of_rank_eq`.
  - Corollary 2.2:
    `Papers.arxiv_2209_03044.free_singularCohomology_complement_of_rank_eq`,
    `Papers.arxiv_2209_03044.isTorsionFree_singularCohomology_complement_of_rank_eq`.
  - Note 2.1:
    `Papers.arxiv_2209_03044.exists_ne_coordScale_diffeomorph_of_two_le_natAbs`,
    `Papers.arxiv_2209_03044.nonempty_diffeomorph_complement_trans`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03044

open CategoryTheory PaperLib.TopologicalSpace ToricArrangement
open scoped Manifold ContDiff

/-! ### 1. Step 1: Coordinate Permutation and Integer Upper Triangularization -/

section Step1

/-- Extend any injective map `e : Fin m ↪ Fin n` (`m ≤ n`) to a permutation `σ : Equiv.Perm (Fin n)`
agreeing with `e` on the first `m` indices `Fin.castLE hmn`. -/
private theorem exists_perm_comp_castLE {m n : ℕ} (hmn : m ≤ n) (e : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin m, σ (Fin.castLE hmn i) = e i := by
  classical
  let s : Set (Fin n) := Set.range (Fin.castLE hmn)
  let t : Set (Fin n) := Set.range e
  let eLeft : s ≃ t :=
    (Equiv.ofInjective (Fin.castLE hmn) (Fin.castLE_injective hmn)).symm.trans
      (Equiv.ofInjective e e.injective)
  have hcard_st : Fintype.card s = Fintype.card t := Fintype.card_congr eLeft
  have hcard_compl : Fintype.card (sᶜ : Set (Fin n)) = Fintype.card (tᶜ : Set (Fin n)) := by
    have hs := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ s)
    have ht := Fintype.card_subtype_compl (fun x : Fin n ↦ x ∈ t)
    change Fintype.card {x : Fin n // x ∉ s} = Fintype.card {x : Fin n // x ∉ t}
    rw [hs, ht, hcard_st]
  let eRight : (sᶜ : Set (Fin n)) ≃ (tᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr eLeft eRight)).trans (Equiv.Set.sumCompl t)
  refine ⟨σ, fun i ↦ ?_⟩
  have hmem : Fin.castLE hmn i ∈ s := ⟨i, rfl⟩
  have hsymm : (Equiv.Set.sumCompl s).symm (Fin.castLE hmn i) =
      Sum.inl ⟨Fin.castLE hmn i, hmem⟩ := by
    apply (Equiv.Set.sumCompl s).injective
    simp
  have heLeft : eLeft ⟨Fin.castLE hmn i, hmem⟩ = ⟨e i, ⟨i, rfl⟩⟩ := by
    dsimp [eLeft]
    rw [Equiv.ofInjective_symm_apply (Fin.castLE_injective hmn) i]
    rfl
  simp [σ, hsymm, heLeft]

/-- If `m ≤ n` and `A : ToricArrangement m n` has `A.matrix.rank = m`, there exists a coordinate
permutation `σ : Equiv.Perm (Fin n)` such that the first `m` columns of `(A.reindexCols σ).matrix`
form an $m \times m$ integer matrix with nonzero determinant. -/
theorem exists_perm_submatrix_det_ne_zero {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (hrank : A.matrix.rank = m) :
    ∃ σ : Equiv.Perm (Fin n),
      (((A.reindexCols σ).matrix).submatrix id (Fin.castLE hmn)).det ≠ 0 := by
  obtain ⟨e, he⟩ := rank_eq_iff_exists_submatrix_det_ne_zero.mp hrank
  obtain ⟨σ, hσ⟩ := exists_perm_comp_castLE hmn e
  refine ⟨σ, ?_⟩
  have hsub : ((A.reindexCols σ).matrix).submatrix id (Fin.castLE hmn) =
      A.matrix.submatrix id e := by
    ext i j
    simp only [reindexCols_matrix, Matrix.submatrix_apply, id_eq, hσ j]
  rwa [hsub]

/-- For every nonsingular square integer matrix `M : Matrix (Fin m) (Fin m) ℤ` (`M.det ≠ 0`),
there exists `H : Matrix.GeneralLinearGroup (Fin m) ℤ` (hence unimodular with integer inverse
`H⁻¹`) such that `M * H` is upper triangular with strictly positive diagonal entries. -/
theorem exists_unimodular_isUpperTriangular {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (hdet : M.det ≠ 0) :
    ∃ H : Matrix.GeneralLinearGroup (Fin m) ℤ,
      IsUnimodular (H : Matrix (Fin m) (Fin m) ℤ) ∧
        (M * (H : Matrix (Fin m) (Fin m) ℤ)).IsUpperTriangular ∧
        ∀ i : Fin m, 0 < (M * (H : Matrix (Fin m) (Fin m) ℤ)) i i := by
  obtain ⟨k, T, H, hdecomp⟩ := Matrix.exists_isHermiteDecomposition M
  have hrank : M.rank = _ := rank_eq_of_det_ne_zero hdet
  have hk : k = _ := hdecomp.rank_eq.symm.trans hrank
  subst hk
  have hmul : M * (H : Matrix (Fin k) (Fin k) ℤ) = T := by
    simpa only [Matrix.hermitePad_self] using hdecomp.mul_eq_hermitePad
  refine ⟨H, isUnimodular_coe_gl H, ?_, ?_⟩
  · rw [hmul]
    exact hdecomp.isHermiteNormalForm.isUpperTriangular
  · intro i
    rw [hmul]
    exact hdecomp.isHermiteNormalForm.diag_pos i

end Step1

/-! ### 2. Step 2: Block-Diagonal Monomial Coordinate Change -/

section Step2

/-- For any nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]`, regularity `r : ℕ∞ω`,
dimensions `m ≤ n`, and maximal-rank arrangement `A : ToricArrangement m n` (`A.matrix.rank = m`),
there exists a toric arrangement `C : ToricArrangement m n` whose leading $m \times m$ block is
upper triangular with positive diagonal entries and whose complement `C.complement` is
`C^r`-diffeomorphic over `𝕜` to `A.complement`. -/
theorem exists_upperTriangular_diffeomorph_complement (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (hmn : m ≤ n) (A : ToricArrangement m n)
    (hrank : A.matrix.rank = m) :
    ∃ C : ToricArrangement m n,
      (C.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular ∧
        (∀ i : Fin m, 0 < C.matrix i (Fin.castLE hmn i)) ∧
        Nonempty (A.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ C.complement) := by
  obtain ⟨σ, hdet⟩ := exists_perm_submatrix_det_ne_zero hmn A hrank
  let A₁ : ToricArrangement m n := A.reindexCols σ
  obtain ⟨H, _, htri, hpos⟩ := exists_unimodular_isUpperTriangular hdet
  let U : Matrix.GeneralLinearGroup (Fin n) ℤ := blockDiagGL hmn H
  let C : ToricArrangement m n := A₁.mulRightGL U
  have hsub : C.matrix.submatrix id (Fin.castLE hmn) =
      A₁.matrix.submatrix id (Fin.castLE hmn) * (H : Matrix (Fin m) (Fin m) ℤ) :=
    mulRightGL_blockDiagGL_submatrix_castLE hmn A₁ H
  refine ⟨C, ?_, ?_, ⟨(complementReindexColsDiffeomorph 𝕜 r A σ).trans
    (complementMulRightGLDiffeomorph 𝕜 r A₁ U)⟩⟩
  · rw [hsub]
    exact htri
  · intro i
    change (C.matrix.submatrix id (Fin.castLE hmn)) i i > 0
    rw [hsub]
    exact hpos i

end Step2

/-! ### 3. Step 3: Recursive Single-Coordinate Root Rescaling (Back-Substitution) -/

section Step3

/-- Single back-substitution step at pivot row `p : Fin m`: if `C : ToricArrangement m n` has
upper-triangular leading $m \times m$ submatrix with nonzero pivot `C.matrix p (Fin.castLE hmn p)`,
and `C.param i = 1` already holds for every row `p < i`, then rescaling coordinate
`Fin.castLE hmn p` by a `d_p`-th root of `C.param p` preserves the exponent matrix, induces a `C^r`
diffeomorphism of complements over `𝕜`, and sets parameters to `1` for all rows `p ≤ i`. -/
private theorem exists_pivot_step_coordScale (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (hmn : m ≤ n) (C : ToricArrangement m n)
    (htri : (C.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular) (p : Fin m)
    (hpivot : C.matrix p (Fin.castLE hmn p) ≠ 0) (hprev : ∀ i : Fin m, p < i → C.param i = 1) :
    ∃ C' : ToricArrangement m n,
      C'.matrix = C.matrix ∧
        (∀ i : Fin m, p ≤ i → C'.param i = 1) ∧
        Nonempty (C.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ C'.complement) := by
  obtain ⟨γ, hγ⟩ := exists_unit_zpow_eq hpivot (C.param p)
  let g : (Fin n → ℂ)ˣ := coordScale (Fin.castLE hmn p) γ
  refine ⟨C.translate g, translate_matrix C g, ?_, ⟨complementTranslateDiffeomorph 𝕜 r C g⟩⟩
  intro i hpi
  rw [translate_coordScale_param]
  rcases lt_or_eq_of_le hpi with hlt | rfl
  · have hzero : C.matrix i (Fin.castLE hmn p) = 0 := htri hlt
    rw [hprev i hlt, hzero, zpow_zero, inv_one, mul_one]
  · rw [hγ, mul_inv_cancel]

/-- Rescaling coordinate `m - 1` of an upper-triangularized arrangement `C` (`1 ≤ m ≤ n`) by a
$d_m$-th root of `C.param ⟨m - 1, _⟩` normalizes the last subtorus parameter to `1` via a global
`C^r` diffeomorphism of complements over `𝕜`. -/
theorem exists_first_pivot_coordScale (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (C : ToricArrangement m n)
    (htri : (C.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular)
    (hdiag : ∀ i : Fin m, C.matrix i (Fin.castLE hmn i) ≠ 0) :
    ∃ C₁ : ToricArrangement m n,
      C₁.matrix = C.matrix ∧
        (∀ i : Fin m, m - 1 ≤ (i : ℕ) → C₁.param i = 1) ∧
        Nonempty (C.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ C₁.complement) := by
  let pLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  obtain ⟨C₁, hmat, hparam, hdiffeo⟩ :=
    exists_pivot_step_coordScale 𝕜 r hmn C htri pLast (hdiag pLast)
      (fun i hi ↦ absurd hi (by change ¬ m - 1 < (i : ℕ); omega))
  exact ⟨C₁, hmat, fun i hi ↦ hparam i (Fin.le_def.mpr hi), hdiffeo⟩

/-- Inductive upward back-substitution from `s` remaining top rows (`s ≤ m`) to all `m` rows. -/
private theorem exists_backSubst_from (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (r : ℕ∞ω) {m n : ℕ} (hmn : m ≤ n) :
    ∀ s : ℕ, s ≤ m → ∀ C : ToricArrangement m n,
      (C.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular →
      (∀ i : Fin m, C.matrix i (Fin.castLE hmn i) ≠ 0) →
      (∀ i : Fin m, s ≤ (i : ℕ) → C.param i = 1) →
      ∃ B : ToricArrangement m n,
        B.matrix = C.matrix ∧ B.IsCentered ∧
          Nonempty (C.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ B.complement)
  | 0, _, C, _, _, hprev =>
    ⟨C, rfl, isCentered_iff.mpr fun i ↦ hprev i (Nat.zero_le _),
      ⟨Diffeomorph.refl 𝓘(𝕜, Fin n → ℂ) C.complement r⟩⟩
  | s + 1, hsm, C, htri, hdiag, hprev => by
    let p : Fin m := ⟨s, Nat.lt_of_succ_le hsm⟩
    obtain ⟨C', hmat', hparam', ⟨e₁⟩⟩ :=
      exists_pivot_step_coordScale 𝕜 r hmn C htri p (hdiag p)
        (fun i hi ↦ hprev i (Nat.succ_le_of_lt hi))
    have htri' : (C'.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular := by
      rwa [hmat']
    have hdiag' : ∀ i : Fin m, C'.matrix i (Fin.castLE hmn i) ≠ 0 := by
      intro i
      rw [hmat']
      exact hdiag i
    obtain ⟨B, hmatB, hcentB, ⟨e₂⟩⟩ :=
      exists_backSubst_from 𝕜 r hmn s (Nat.le_of_succ_le hsm) C' htri' hdiag'
        (fun i hi ↦ hparam' i (Fin.le_def.mpr hi))
    exact ⟨B, hmatB.trans hmat', hcentB, ⟨e₁.trans e₂⟩⟩

/-- If `1 ≤ m ≤ n` and `C : ToricArrangement m n` has an upper-triangular leading $m \times m$
submatrix with nonzero diagonal pivots, then recursive single-coordinate root rescalings transform
`C` into a centered toric arrangement `B` with the same exponent matrix whose complement manifold
`B.complement` is `C^r`-diffeomorphic over `𝕜` to `C.complement`. -/
theorem exists_centered_of_isUpperTriangular (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (C : ToricArrangement m n)
    (htri : (C.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular)
    (hdiag : ∀ i : Fin m, C.matrix i (Fin.castLE hmn i) ≠ 0) :
    ∃ B : ToricArrangement m n,
      B.matrix = C.matrix ∧ B.IsCentered ∧
        Nonempty (C.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ B.complement) := by
  obtain ⟨C₁, hmat₁, hparam₁, ⟨e₁⟩⟩ := exists_first_pivot_coordScale 𝕜 r hm hmn C htri hdiag
  have htri₁ : (C₁.matrix.submatrix id (Fin.castLE hmn)).IsUpperTriangular := by
    rwa [hmat₁]
  have hdiag₁ : ∀ i : Fin m, C₁.matrix i (Fin.castLE hmn i) ≠ 0 := by
    intro i
    rw [hmat₁]
    exact hdiag i
  obtain ⟨B, hmatB, hcentB, ⟨e₂⟩⟩ :=
    exists_backSubst_from 𝕜 r hmn (m - 1) (Nat.sub_le m 1) C₁ htri₁ hdiag₁ hparam₁
  exact ⟨B, hmatB.trans hmat₁, hcentB, ⟨e₁.trans e₂⟩⟩

end Step3

/-! ### 4. Main Centering Theorem, Minimality, Cohomology, and Non-Canonicity -/

section MainResults

/-- **Polymorphic `C^r` centering theorem for maximal-rank toric arrangements**: over any
nontrivially normed field `𝕜` with `[NormedAlgebra 𝕜 ℂ]` and any regularity `r : ℕ∞ω` (covering both
smooth real diffeomorphisms at `𝕜 = ℝ, r = ∞` and complex biholomorphisms at `𝕜 = ℂ, r = ω`), if
`1 ≤ m ≤ n` and `A : ToricArrangement m n` has `A.matrix.rank = m`, then there exists a centered
toric arrangement `B : ToricArrangement m n` whose complement manifold `B.complement` is
`C^r`-diffeomorphic over `𝕜` to `A.complement`. -/
theorem exists_isCentered_diffeomorph_complement_of_field (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (A : ToricArrangement m n)
    (hrank : A.matrix.rank = m) :
    ∃ B : ToricArrangement m n,
      B.IsCentered ∧
        Nonempty (A.complement ≃ₘ^r⟮𝓘(𝕜, Fin n → ℂ), 𝓘(𝕜, Fin n → ℂ)⟯ B.complement) := by
  obtain ⟨C, htri, hpos, ⟨e₁⟩⟩ := exists_upperTriangular_diffeomorph_complement 𝕜 r hmn A hrank
  obtain ⟨B, _, hcent, ⟨e₂⟩⟩ :=
    exists_centered_of_isUpperTriangular 𝕜 r hm hmn C htri (fun i ↦ (hpos i).ne')
  exact ⟨B, hcent, ⟨e₁.trans e₂⟩⟩

/-- **Centering toric arrangements of maximal rank**: let `1 ≤ m ≤ n` and let
`A : ToricArrangement m n` be a toric arrangement in `(Fin n → ℂ)ˣ` whose associated integer matrix
`A.matrix` has rank `m`. Then there exists a centered toric arrangement `B : ToricArrangement m n`
in `(Fin n → ℂ)ˣ` such that the complement manifolds `A.complement` and `B.complement` are smoothly
(`C^∞`) diffeomorphic. -/
theorem exists_isCentered_diffeomorph_complement {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : ToricArrangement m n) (hrank : A.matrix.rank = m) :
    ∃ B : ToricArrangement m n,
      B.IsCentered ∧
        Nonempty (A.complement ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ B.complement) :=
  exists_isCentered_diffeomorph_complement_of_field ℝ ∞ hm hmn A hrank

/-- **Minimality of maximal-rank toric arrangement complements**: let `1 ≤ m ≤ n` and let
`A : ToricArrangement m n` be a toric arrangement in `(Fin n → ℂ)ˣ` whose associated integer matrix
`A.matrix` has rank `m`. Then the complement manifold `A.complement` is a minimal topological
space. -/
theorem isMinimalCWSpace_complement_of_rank_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : ToricArrangement m n) (hrank : A.matrix.rank = m) :
    IsMinimalCWSpace A.complement := by
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_isCentered_diffeomorph_complement hm hmn A hrank
  exact hB.isMinimalCWSpace_of_diffeomorph e

/-- **Freeness of integral singular cohomology for maximal-rank toric arrangements**: if
`1 ≤ m ≤ n` and `A : ToricArrangement m n` satisfies `A.matrix.rank = m`, then for every degree
`k : ℕ`, the integral singular cohomology group $H^k(M(\mathcal{A}), \mathbb{Z})$ is a free
`ℤ`-module. -/
theorem free_singularCohomology_complement_of_rank_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : ToricArrangement m n) (hrank : A.matrix.rank = m) (k : ℕ) :
    Module.Free ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  (isMinimalCWSpace_complement_of_rank_eq hm hmn A hrank).free_singularCohomology_int k

/-- **Torsion-freeness of integral singular cohomology for maximal-rank toric arrangements**: let
`1 ≤ m ≤ n` and let `A : ToricArrangement m n` be a toric arrangement in `(Fin n → ℂ)ˣ` whose
associated integer matrix `A.matrix` has rank `m`. Then for every degree `k : ℕ`, the integral
cohomology group $H^k(M(\mathcal{A}), \mathbb{Z})$ is torsion-free over `ℤ`. -/
theorem isTorsionFree_singularCohomology_complement_of_rank_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (A : ToricArrangement m n) (hrank : A.matrix.rank = m) (k : ℕ) :
    Module.IsTorsionFree ℤ
      ((TopCat.of A.complement).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  (isMinimalCWSpace_complement_of_rank_eq hm hmn A hrank).isTorsionFree_singularCohomology_int k

/-- **Non-canonicity of root-rescaling diffeomorphisms when `2 ≤ |d|`**: whenever a pivot exponent
`C.matrix i j₀` has absolute value at least `2`, there exist two distinct complex roots
`γ₁ ≠ γ₂ : ℂˣ` yielding distinct ambient torus diffeomorphisms
`torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₁) ≠
torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₂)` that both normalize the `i`-th parameter to `1`
and both induce smooth diffeomorphisms on `C.complement`. -/
theorem exists_ne_coordScale_diffeomorph_of_two_le_natAbs {m n : ℕ} (C : ToricArrangement m n)
    (i : Fin m) (j₀ : Fin n) (hd : 2 ≤ (C.matrix i j₀).natAbs) :
    ∃ γ₁ γ₂ : ℂˣ,
      γ₁ ≠ γ₂ ∧
        torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₁) ≠
          torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₂) ∧
        (C.translate (coordScale j₀ γ₁)).param i = 1 ∧
        (C.translate (coordScale j₀ γ₂)).param i = 1 ∧
        Nonempty (C.complement ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
          (C.translate (coordScale j₀ γ₁)).complement) ∧
        Nonempty (C.complement ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
          (C.translate (coordScale j₀ γ₂)).complement) := by
  obtain ⟨γ₁, γ₂, hne, hγ₁, hγ₂⟩ := exists_ne_unit_zpow_eq hd (C.param i)
  refine ⟨γ₁, γ₂, hne, ?_, ?_, ?_,
    ⟨complementTranslateDiffeomorph ℝ ∞ C (coordScale j₀ γ₁)⟩,
    ⟨complementTranslateDiffeomorph ℝ ∞ C (coordScale j₀ γ₂)⟩⟩
  · intro heq
    have h1 : torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₁) 1 =
        torusTranslateDiffeomorph ℝ ∞ (coordScale j₀ γ₂) 1 := congrArg (fun f ↦ f 1) heq
    simp only [torusTranslateDiffeomorph_apply, one_mul, inv_inj, coordScale_eq_iff] at h1
    exact hne h1
  · rw [translate_coordScale_param, hγ₁, mul_inv_cancel]
  · rw [translate_coordScale_param, hγ₂, mul_inv_cancel]

/-- **Uniqueness of the complement diffeomorphism type**: if `A₂.complement` and `A₃.complement`
are both `C^r`-diffeomorphic over `𝕜` to `A₁.complement`, then `A₂.complement` and `A₃.complement`
are `C^r`-diffeomorphic over `𝕜` to each other. -/
theorem nonempty_diffeomorph_complement_trans (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (r : ℕ∞ω) {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    {A₁ : ToricArrangement m₁ n₁} {A₂ : ToricArrangement m₂ n₂} {A₃ : ToricArrangement m₃ n₃}
    (h₁₂ : Nonempty (A₁.complement ≃ₘ^r⟮𝓘(𝕜, Fin n₁ → ℂ), 𝓘(𝕜, Fin n₂ → ℂ)⟯ A₂.complement))
    (h₁₃ : Nonempty (A₁.complement ≃ₘ^r⟮𝓘(𝕜, Fin n₁ → ℂ), 𝓘(𝕜, Fin n₃ → ℂ)⟯ A₃.complement)) :
    Nonempty (A₂.complement ≃ₘ^r⟮𝓘(𝕜, Fin n₂ → ℂ), 𝓘(𝕜, Fin n₃ → ℂ)⟯ A₃.complement) := by
  obtain ⟨e₁₂⟩ := h₁₂
  obtain ⟨e₁₃⟩ := h₁₃
  exact ⟨e₁₂.symm.trans e₁₃⟩

end MainResults

/-! ### 5. Concrete Non-Complexified Maximal-Rank Witness (`m = 2, n = 3`) -/

section ConcreteWitness

/-- A concrete two-subtorus toric arrangement in `(Fin 3 → ℂ)ˣ` with subtori
$z_1^2 z_2 z_3^3 = 2$ and $z_2^3 z_3^{-1} = 5$, having maximal rank `2` (`1 ≤ 2 ≤ 3`) and
non-unit-circle parameters (`‖(2 : ℂ)‖ = 2 ≠ 1`, `‖(5 : ℂ)‖ = 5 ≠ 1`). -/
@[expose] def exampleMaximalRankArrangement : ToricArrangement 2 3 where
  matrix := Matrix.of ![![2, 1, 3], ![0, 3, -1]]
  param := ![Units.mk0 2 two_ne_zero, Units.mk0 5 (by norm_num)]

/-- Explicit constructor unfolding of `exampleMaximalRankArrangement`. -/
theorem exampleMaximalRankArrangement_def :
    exampleMaximalRankArrangement =
      { matrix := Matrix.of ![![2, 1, 3], ![0, 3, -1]]
        param := ![Units.mk0 2 two_ne_zero, Units.mk0 5 (by norm_num)] } := rfl

/-- `exampleMaximalRankArrangement` is not complexified (`‖(2 : ℂ)‖ ≠ 1`). -/
theorem not_isComplexified_exampleMaximalRankArrangement :
    ¬ exampleMaximalRankArrangement.IsComplexified := by
  rw [isComplexified_iff]
  intro h
  have h0 := h 0
  simp [exampleMaximalRankArrangement_def] at h0

/-- The identity element `1 : (Fin 3 → ℂ)ˣ` lies in `exampleMaximalRankArrangement.complement`,
confirming that the complement manifold is nonempty. -/
theorem one_mem_complement_exampleMaximalRankArrangement :
    (1 : (Fin 3 → ℂ)ˣ) ∈ exampleMaximalRankArrangement.complement := by
  rw [mem_complement_iff]
  intro i
  rw [evalCharacter_one]
  fin_cases i <;> simp [exampleMaximalRankArrangement_def, Units.ext_iff]

/-- The $2 \times 3$ exponent matrix of `exampleMaximalRankArrangement` has maximal rank `2`
(witnessed by its leading $2 \times 2$ minor of determinant `6 ≠ 0`). -/
theorem rank_matrix_exampleMaximalRankArrangement :
    exampleMaximalRankArrangement.matrix.rank = 2 := by
  refine rank_eq_iff_exists_submatrix_det_ne_zero.mpr ⟨Fin.castLEEmb (by decide), ?_⟩
  rw [Matrix.det_fin_two]
  decide

/-- There exists a centered arrangement `B : ToricArrangement 2 3` whose complement manifold is
smoothly (`C^∞`) diffeomorphic to `exampleMaximalRankArrangement.complement`. -/
theorem exists_isCentered_diffeomorph_exampleMaximalRankArrangement :
    ∃ B : ToricArrangement 2 3,
      B.IsCentered ∧
        Nonempty (exampleMaximalRankArrangement.complement ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℂ), 𝓘(ℝ, Fin 3 → ℂ)⟯
          B.complement) :=
  exists_isCentered_diffeomorph_complement (by decide) (by decide) exampleMaximalRankArrangement
    rank_matrix_exampleMaximalRankArrangement

/-- The complement manifold of `exampleMaximalRankArrangement` is a minimal topological space. -/
theorem isMinimalCWSpace_complement_exampleMaximalRankArrangement :
    IsMinimalCWSpace exampleMaximalRankArrangement.complement :=
  isMinimalCWSpace_complement_of_rank_eq (by decide) (by decide) exampleMaximalRankArrangement
    rank_matrix_exampleMaximalRankArrangement

/-- Every integral singular cohomology group $H^k(M(\mathcal{A}), \mathbb{Z})$ of
`exampleMaximalRankArrangement` is torsion-free over `ℤ`. -/
theorem isTorsionFree_singularCohomology_exampleMaximalRankArrangement (k : ℕ) :
    Module.IsTorsionFree ℤ
      ((TopCat.of exampleMaximalRankArrangement.complement).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  isTorsionFree_singularCohomology_complement_of_rank_eq (by decide) (by decide)
    exampleMaximalRankArrangement rank_matrix_exampleMaximalRankArrangement k

/-- Non-canonicity of root-rescaling diffeomorphisms instantiated on
`exampleMaximalRankArrangement` at pivot row `0` and coordinate `0` (`|2| = 2 ≥ 2`). -/
theorem exists_ne_coordScale_diffeomorph_exampleMaximalRankArrangement :
    ∃ γ₁ γ₂ : ℂˣ,
      γ₁ ≠ γ₂ ∧
        torusTranslateDiffeomorph ℝ ∞ (coordScale (0 : Fin 3) γ₁) ≠
          torusTranslateDiffeomorph ℝ ∞ (coordScale (0 : Fin 3) γ₂) ∧
        (exampleMaximalRankArrangement.translate (coordScale (0 : Fin 3) γ₁)).param 0 = 1 ∧
        (exampleMaximalRankArrangement.translate (coordScale (0 : Fin 3) γ₂)).param 0 = 1 ∧
        Nonempty (exampleMaximalRankArrangement.complement ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℂ), 𝓘(ℝ, Fin 3 → ℂ)⟯
          (exampleMaximalRankArrangement.translate (coordScale (0 : Fin 3) γ₁)).complement) ∧
        Nonempty (exampleMaximalRankArrangement.complement ≃ₘ^∞⟮𝓘(ℝ, Fin 3 → ℂ), 𝓘(ℝ, Fin 3 → ℂ)⟯
          (exampleMaximalRankArrangement.translate (coordScale (0 : Fin 3) γ₂)).complement) :=
  exists_ne_coordScale_diffeomorph_of_two_le_natAbs exampleMaximalRankArrangement 0 0 (by decide)

end ConcreteWitness

end Papers.arxiv_2209_03044

end
