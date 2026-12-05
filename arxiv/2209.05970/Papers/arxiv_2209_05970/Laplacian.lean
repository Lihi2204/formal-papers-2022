module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Federico W. Pasini, Robin Delabays, Ján Mináč, Lyle E. Muller, "Broadcasting solutions on
   networked systems of phase oscillators", arXiv:2209.05970 (v2),
   https://arxiv.org/abs/2209.05970, DOI: https://doi.org/10.1016/j.chaos.2023.113166. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Papers.arxiv_2209_05970.BlockEquitable
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# Weighted Graph Laplacians and Joined Block-Matrix Spectra

This module develops the spectral theory of undirected connected weighted graph Laplacians and
the characteristic-polynomial, complex-spectrum, and transverse linear-stability decomposition for
joined Laplacian-shifted block matrices arising as Jacobians of multi-level phase-oscillator
networks in `arXiv:2209.05970v2`. All declarations reside in `namespace Papers.«arxiv-2209.05970»`.

## Main declarations (`Papers.«arxiv-2209.05970»`)

- **Complex spectrum and transverse linear stability**:
  - `complexSpectrum`, `mem_complexSpectrum_iff`, `mem_complexSpectrum_ofReal_iff`,
    `mem_complexSpectrum_iff_exists_eigenvector`, `complexSpectrum_eq_of_charpoly_eq`,
    `complexSpectrum_reindex`, `complexSpectrum_eq_of_isHermitian`.
  - `IsTransverselyStable`, `isTransverselyStable_iff`,
    `isTransverselyStable_iff_of_charpoly_eq`, `IsTransverselyStable.of_charpoly_eq`,
    `isTransverselyStable_reindex`, `not_isTransverselyStable_of_nonneg_re`,
    `zero_mem_complexSpectrum_of_mulVec_one_eq_zero`,
    `one_le_rootMultiplicity_zero_charpoly_of_mulVec_one_eq_zero`.
  - `isHermitian_of_isSymm`, `isTransverselyStable_iff_eigenvalues_of_isSymm`,
    `posSemidef_neg_of_isTransverselyStable`, `neg_diag_nonneg_of_isTransverselyStable`.
- **Undirected connected weighted graph Laplacians**:
  - `IsUndirectedConnectedWeighted`, `outLaplacian_eq_of_offDiag_eq`.
  - `IsUndirectedConnectedWeighted.isSymm_outLaplacian`,
    `IsUndirectedConnectedWeighted.isHermitian_outLaplacian`,
    `IsUndirectedConnectedWeighted.posSemidef_outLaplacian`,
    `IsUndirectedConnectedWeighted.eigenvalues_outLaplacian_nonneg`,
    `IsUndirectedConnectedWeighted.existsUnique_eigenvalue_outLaplacian_eq_zero`,
    `IsUndirectedConnectedWeighted.rootMultiplicity_zero_charpoly_outLaplacian`,
    `IsUndirectedConnectedWeighted.eigenvalue_outLaplacian_pos_of_ne_zero`,
    `IsUndirectedConnectedWeighted.complexSpectrum_outLaplacian_pos_of_ne_zero`,
    `IsUndirectedConnectedWeighted.isTransverselyStable_neg_smul_outLaplacian`.
- **Joined Laplacian-shifted block matrices**:
  - `joinedLaplacianMatrix`, `joinedLaplacianQuotient`,
    `isEquitablePartition_joinedLaplacianMatrix`, `joinedLaplacianMatrix_mulVec_one_eq_zero`.
  - `charpoly_joinedLaplacianMatrix`, `complexSpectrum_joinedLaplacianMatrix`,
    `isTransverselyStable_joinedLaplacianMatrix_iff`,
    `IsTransverselyStable.of_joinedLaplacianMatrix`,
    `isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm`.
- **Cubic sign-change criterion and concrete `Fin 3 × Fin 3` witness**:
  - `exists_eq_mul_X_sub_C_of_monic_natDegree_three_sign_changes`,
    `isTransverselyStable_of_charpoly_eq_X_mul_cubic`,
    `isTransverselyStable_fin4_of_charpoly_eq_X_mul`.
  - `isUndirectedConnectedWeighted_undirectedCycle3`,
    `joinedLaplacianMatrix_threeByThree_witness`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2209.05970v2`),
Section `\label{sec:stability_analysis}` (all names in `Papers.«arxiv-2209.05970»`):
- `\label{eq:laplacian_definition}` and `\label{prop:laplacian}`:
  `IsUndirectedConnectedWeighted`, `outLaplacian_eq_of_offDiag_eq`,
  `IsUndirectedConnectedWeighted.posSemidef_outLaplacian`,
  `IsUndirectedConnectedWeighted.eigenvalues_outLaplacian_nonneg`,
  `IsUndirectedConnectedWeighted.existsUnique_eigenvalue_outLaplacian_eq_zero`,
  `IsUndirectedConnectedWeighted.rootMultiplicity_zero_charpoly_outLaplacian`,
  `IsUndirectedConnectedWeighted.eigenvalue_outLaplacian_pos_of_ne_zero`,
  `IsUndirectedConnectedWeighted.complexSpectrum_outLaplacian_pos_of_ne_zero`.
- `\label{eq:jacobian_reduced system}`, `\label{eq:jacobian_multilayer_system}`, `\label{eq:Jbar}`,
  and `\label{prop:jacobian}` (block-matrix quotient structure):
  `joinedLaplacianMatrix`, `joinedLaplacianQuotient`,
  `isEquitablePartition_joinedLaplacianMatrix`.
- `\label{prop:spectrum}`: `charpoly_joinedLaplacianMatrix`,
  `complexSpectrum_joinedLaplacianMatrix`.
- Unlabelled linear-stability equivalence proposition following `\label{prop:spectrum}`:
  `posSemidef_neg_of_isTransverselyStable`, `neg_diag_nonneg_of_isTransverselyStable`,
  `IsTransverselyStable.of_joinedLaplacianMatrix`,
  `isTransverselyStable_joinedLaplacianMatrix_iff`,
  `isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_05970

open scoped Polynomial Matrix
open Matrix

/-! ### 1. Complex Spectrum and Transverse Linear Stability -/

/-- Over a ring with trivial star (such as `ℝ`), every symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {α n : Type*} [Star α] [TrivialStar α] {A : Matrix n n α}
    (hA : A.IsSymm) : A.IsHermitian :=
  isHermitian_iff_isSymm.mpr hA

section ComplexSpectrum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The complex spectrum of a real square matrix `M`, defined as the set of complex roots of its
characteristic polynomial `M.charpoly`. -/
def complexSpectrum (M : Matrix n n ℝ) : Set ℂ :=
  {z : ℂ | Polynomial.aeval z M.charpoly = 0}

theorem complexSpectrum_def (M : Matrix n n ℝ) :
    complexSpectrum M = {z : ℂ | Polynomial.aeval z M.charpoly = 0} := by
  rw [complexSpectrum]

@[simp, grind =]
theorem mem_complexSpectrum_iff {M : Matrix n n ℝ} {z : ℂ} :
    z ∈ complexSpectrum M ↔ Polynomial.aeval z M.charpoly = 0 := Iff.rfl

/-- A real scalar `r` belongs to `complexSpectrum M` (after coercion to `ℂ`) if and only if `r` is
a root of `M.charpoly`. -/
theorem mem_complexSpectrum_ofReal_iff {M : Matrix n n ℝ} {r : ℝ} :
    (r : ℂ) ∈ complexSpectrum M ↔ M.charpoly.IsRoot r := by
  rw [mem_complexSpectrum_iff, Polynomial.IsRoot.def]
  change Polynomial.aeval (algebraMap ℝ ℂ r) M.charpoly = 0 ↔ _
  rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    map_eq_zero_iff _ (RingHom.injective (algebraMap ℝ ℂ))]

/-- Complex eigenvector characterization of `complexSpectrum`: `z ∈ complexSpectrum M` if and only
if `z` is an eigenvalue of `M.map (algebraMap ℝ ℂ)` on `n → ℂ`. -/
theorem mem_complexSpectrum_iff_exists_eigenvector {M : Matrix n n ℝ} {z : ℂ} :
    z ∈ complexSpectrum M ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  have haeval : Polynomial.aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [mem_complexSpectrum_iff, haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- Real square matrices with equal characteristic polynomials have the same complex spectrum. -/
theorem complexSpectrum_eq_of_charpoly_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (h : A.charpoly = B.charpoly) :
    complexSpectrum A = complexSpectrum B := by
  ext z
  simp [h]

/-- Reindexing a real square matrix along an equivalence preserves `complexSpectrum`. -/
theorem complexSpectrum_reindex (e : m ≃ n) (M : Matrix m m ℝ) :
    complexSpectrum (Matrix.reindex e e M) = complexSpectrum M :=
  complexSpectrum_eq_of_charpoly_eq (Matrix.charpoly_reindex e M)

/-- Principal submatrix reindexing along an equivalence preserves `complexSpectrum`. -/
@[simp]
theorem complexSpectrum_submatrix_equiv (e : m ≃ n) (M : Matrix n n ℝ) :
    complexSpectrum (M.submatrix e e) = complexSpectrum M :=
  complexSpectrum_reindex e.symm M

/-- The complex spectrum of a real Hermitian matrix is the range of its real eigenvalues coerced
into `ℂ`. -/
theorem complexSpectrum_eq_of_isHermitian {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    complexSpectrum M = Set.range fun k : n ↦ (hM.eigenvalues k : ℂ) := by
  ext z
  rw [mem_complexSpectrum_iff, hM.charpoly_eq, map_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

end ComplexSpectrum

section TransverseStability

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A real square matrix `J` is **transversely linearly stable** if `0` is a simple root of
`J.charpoly` (algebraic multiplicity `1`, corresponding to a one-dimensional neutral shift
direction) and every nonzero complex eigenvalue of `J` has strictly negative real part. -/
def IsTransverselyStable (J : Matrix n n ℝ) : Prop :=
  Polynomial.rootMultiplicity 0 J.charpoly = 1 ∧ ∀ z ∈ complexSpectrum J, z ≠ 0 → z.re < 0

theorem isTransverselyStable_def (J : Matrix n n ℝ) :
    IsTransverselyStable J ↔
      Polynomial.rootMultiplicity 0 J.charpoly = 1 ∧
        ∀ z ∈ complexSpectrum J, z ≠ 0 → z.re < 0 := Iff.rfl

@[simp, grind =]
theorem isTransverselyStable_iff {J : Matrix n n ℝ} :
    IsTransverselyStable J ↔
      Polynomial.rootMultiplicity 0 J.charpoly = 1 ∧
        ∀ z ∈ complexSpectrum J, z ≠ 0 → z.re < 0 := Iff.rfl

/-- Transverse linear stability depends only on the characteristic polynomial. -/
theorem isTransverselyStable_iff_of_charpoly_eq {J₁ : Matrix m m ℝ} {J₂ : Matrix n n ℝ}
    (hchar : J₁.charpoly = J₂.charpoly) :
    IsTransverselyStable J₁ ↔ IsTransverselyStable J₂ := by
  rw [isTransverselyStable_iff, isTransverselyStable_iff, hchar,
    complexSpectrum_eq_of_charpoly_eq hchar]

/-- Transport `IsTransverselyStable` across equality of characteristic polynomials. -/
theorem IsTransverselyStable.of_charpoly_eq {J₁ : Matrix m m ℝ} {J₂ : Matrix n n ℝ}
    (h : IsTransverselyStable J₁) (hchar : J₁.charpoly = J₂.charpoly) :
    IsTransverselyStable J₂ :=
  (isTransverselyStable_iff_of_charpoly_eq hchar).mp h

/-- Reindexing a real square matrix preserves `IsTransverselyStable`. -/
theorem isTransverselyStable_reindex (e : m ≃ n) (J : Matrix m m ℝ) :
    IsTransverselyStable (Matrix.reindex e e J) ↔ IsTransverselyStable J :=
  isTransverselyStable_iff_of_charpoly_eq (Matrix.charpoly_reindex e J)

/-- Any nonzero complex eigenvalue with nonnegative real part obstructs transverse linear
stability. -/
theorem not_isTransverselyStable_of_nonneg_re {J : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ complexSpectrum J) (hne : z ≠ 0) (hre : 0 ≤ z.re) :
    ¬ IsTransverselyStable J :=
  fun h ↦ (h.2 z hz hne).not_ge hre

/-- On a nonempty finite index type, a real matrix annihilating the all-ones vector has `0` in its
complex spectrum. -/
theorem zero_mem_complexSpectrum_of_mulVec_one_eq_zero [Nonempty n] {J : Matrix n n ℝ}
    (hrow : J *ᵥ (fun _ : n ↦ (1 : ℝ)) = 0) :
    (0 : ℂ) ∈ complexSpectrum J := by
  rw [mem_complexSpectrum_iff_exists_eigenvector]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 (Classical.arbitrary n))
  · have hmap : (J.map (algebraMap ℝ ℂ)) *ᵥ (fun _ : n ↦ (1 : ℂ)) =
        fun i ↦ ((J *ᵥ (fun _ : n ↦ (1 : ℝ))) i : ℂ) := by
      ext i
      simp only [mulVec, dotProduct, map_apply, RCLike.algebraMap_eq_ofReal, mul_one,
        Complex.ofReal_sum]
      rfl
    rw [hmap, hrow]
    ext i
    simp

/-- On a nonempty finite index type, a real matrix annihilating the all-ones vector has root
multiplicity at least `1` at `0` in its characteristic polynomial. -/
theorem one_le_rootMultiplicity_zero_charpoly_of_mulVec_one_eq_zero [Nonempty n]
    {J : Matrix n n ℝ} (hrow : J *ᵥ (fun _ : n ↦ (1 : ℝ)) = 0) :
    1 ≤ Polynomial.rootMultiplicity 0 J.charpoly := by
  have h0 : ((0 : ℝ) : ℂ) ∈ complexSpectrum J := by
    simpa using zero_mem_complexSpectrum_of_mulVec_one_eq_zero hrow
  have hroot : J.charpoly.IsRoot 0 := mem_complexSpectrum_ofReal_iff.mp h0
  exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos J.charpoly_monic.ne_zero).mpr hroot)

private lemma rootMultiplicity_zero_charpoly_eq_card_filter_eigenvalues {H : Matrix n n ℝ}
    (hH : H.IsHermitian) :
    Polynomial.rootMultiplicity 0 H.charpoly =
      (Finset.univ.filter fun k : n ↦ hH.eigenvalues k = 0).card := by
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues]
  have hcomp : (RCLike.ofReal (K := ℝ) ∘ hH.eigenvalues) = hH.eigenvalues := rfl
  rw [hcomp, Multiset.count_map, ← Finset.filter_val, Finset.card_def]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm)

private lemma card_filter_eq_one_iff_existsUnique {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = 1 ↔ ∃! k : α, P k := by
  rw [Finset.card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨k₀, hk₀⟩
    have hmem : ∀ k, k ∈ Finset.univ.filter P ↔ k = k₀ := fun k ↦ by rw [hk₀, Finset.mem_singleton]
    exact ⟨k₀, (Finset.mem_filter.mp ((hmem k₀).mpr rfl)).2,
      fun k hk ↦ (hmem k).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
  · rintro ⟨k₀, hk₀, huniq⟩
    refine ⟨k₀, Finset.ext fun k ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq k, fun h ↦ h ▸ hk₀⟩

/-- Eigenvalue characterization of transverse linear stability for a real symmetric matrix:
`IsTransverselyStable J` holds iff `0` appears uniquely among
`(isHermitian_of_isSymm hJ).eigenvalues` and every nonzero eigenvalue is strictly negative. -/
theorem isTransverselyStable_iff_eigenvalues_of_isSymm {J : Matrix n n ℝ} (hJ : J.IsSymm) :
    IsTransverselyStable J ↔
      (∃! k : n, (isHermitian_of_isSymm hJ).eigenvalues k = 0) ∧
        ∀ k : n, (isHermitian_of_isSymm hJ).eigenvalues k ≠ 0 →
          (isHermitian_of_isSymm hJ).eigenvalues k < 0 := by
  rw [isTransverselyStable_iff,
    rootMultiplicity_zero_charpoly_eq_card_filter_eigenvalues (isHermitian_of_isSymm hJ),
    card_filter_eq_one_iff_existsUnique,
    complexSpectrum_eq_of_isHermitian (isHermitian_of_isSymm hJ)]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h z hz hzne ↦ ?_⟩
  · have hkℂ : ((isHermitian_of_isSymm hJ).eigenvalues k : ℂ) ≠ 0 := by exact_mod_cast hk
    simpa using h ((isHermitian_of_isSymm hJ).eigenvalues k : ℂ) ⟨k, rfl⟩ hkℂ
  · rcases hz with ⟨k, rfl⟩
    have hk : (isHermitian_of_isSymm hJ).eigenvalues k ≠ 0 := fun hk0 ↦ hzne (by simp [hk0])
    simpa using h k hk

/-- If a real symmetric matrix `J` is transversely linearly stable, then `-J` is positive
semidefinite (so `J` is negative semidefinite). -/
theorem posSemidef_neg_of_isTransverselyStable {J : Matrix n n ℝ} (hJ : J.IsSymm)
    (hstab : IsTransverselyStable J) :
    (-J).PosSemidef := by
  let hH := isHermitian_of_isSymm hJ
  have heig := ((isTransverselyStable_iff_eigenvalues_of_isSymm hJ).mp hstab).2
  have hspec : -J = (hH.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun k : n ↦ -(hH.eigenvalues k)) *
      (hH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    have h0 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    calc
      -J = -((hH.eigenvectorUnitary : Matrix n n ℝ) *
            diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            star (hH.eigenvectorUnitary : Matrix n n ℝ)) := congrArg Neg.neg h0
      _ = (hH.eigenvectorUnitary : Matrix n n ℝ) *
            diagonal (fun k : n ↦ -(hH.eigenvalues k)) *
            (hH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
          have hneg : -(diagonal (RCLike.ofReal (K := ℝ) ∘ hH.eigenvalues)) =
              diagonal (fun k : n ↦ -(hH.eigenvalues k)) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [← Matrix.neg_mul, ← Matrix.mul_neg, hneg]; rfl
  rw [hspec]
  refine (PosSemidef.diagonal fun k ↦ ?_).mul_mul_conjTranspose_same _
  change 0 ≤ -hH.eigenvalues k
  by_cases hk : hH.eigenvalues k = 0
  · simp [hk]
  · linarith [heig k hk]

/-- Sylvester diagonal sign criterion for a transversely stable real symmetric matrix: every
diagonal entry of `-J` is nonnegative (`J i i ≤ 0`). -/
theorem neg_diag_nonneg_of_isTransverselyStable {J : Matrix n n ℝ} (hJ : J.IsSymm)
    (hstab : IsTransverselyStable J) (i : n) :
    0 ≤ -J i i := by
  have hpsd := posSemidef_neg_of_isTransverselyStable hJ hstab
  have hquad := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
  simpa [mulVec_single_one] using hquad

end TransverseStability

/-! ### 2. Undirected Connected Weighted Graph Laplacians -/

section UndirectedConnectedLaplacian

/-- A real square matrix `B` represents an **undirected connected weighted graph** with
nonnegative edge weights if `B` is symmetric, its off-diagonal entries are nonnegative, and the
inclusive underlying simple graph of its positive support digraph is connected. -/
def IsUndirectedConnectedWeighted {V : Type*} (B : Matrix V V ℝ) : Prop :=
  B.IsSymm ∧ (∀ i j : V, i ≠ j → 0 ≤ B i j) ∧ B.supportDigraph.toSimpleGraphInclusive.Connected

theorem isUndirectedConnectedWeighted_def {V : Type*} (B : Matrix V V ℝ) :
    IsUndirectedConnectedWeighted B ↔
      B.IsSymm ∧ (∀ i j : V, i ≠ j → 0 ≤ B i j) ∧
        B.supportDigraph.toSimpleGraphInclusive.Connected := Iff.rfl

@[simp, grind =]
theorem isUndirectedConnectedWeighted_iff {V : Type*} {B : Matrix V V ℝ} :
    IsUndirectedConnectedWeighted B ↔
      B.IsSymm ∧ (∀ i j : V, i ≠ j → 0 ≤ B i j) ∧
        B.supportDigraph.toSimpleGraphInclusive.Connected := Iff.rfl

/-- Extract matrix symmetry from `IsUndirectedConnectedWeighted`. -/
theorem IsUndirectedConnectedWeighted.isSymm {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : B.IsSymm := hB.1

/-- Extract off-diagonal weight nonnegativity from `IsUndirectedConnectedWeighted`. -/
theorem IsUndirectedConnectedWeighted.offDiag_nonneg {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) {i j : V} (hij : i ≠ j) : 0 ≤ B i j := hB.2.1 i j hij

/-- Extract simple-graph connectivity from `IsUndirectedConnectedWeighted`. -/
theorem IsUndirectedConnectedWeighted.connected {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) :
    B.supportDigraph.toSimpleGraphInclusive.Connected := hB.2.2

/-- Every vertex type supporting an `IsUndirectedConnectedWeighted` matrix is nonempty. -/
theorem IsUndirectedConnectedWeighted.nonempty {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : Nonempty V :=
  hB.connected.nonempty

/-- Every undirected connected weighted graph matrix is strongly connected as a support digraph. -/
theorem IsUndirectedConnectedWeighted.isStronglyConnected {V : Type*} {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : B.IsStronglyConnected :=
  hB.isSymm.isStronglyConnected_iff_preconnected.mpr hB.connected.preconnected

/-- Diagonal entries do not affect `Matrix.outLaplacian`: two matrices with identical off-diagonal
entries have the exact same out-Laplacian. -/
theorem outLaplacian_eq_of_offDiag_eq {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    {A B : Matrix V V R} (h : ∀ i j : V, i ≠ j → A i j = B i j) :
    A.outLaplacian = B.outLaplacian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [outLaplacian_diag, outLaplacian_diag, outWeight_def, outWeight_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k ↦ B i k) (Finset.mem_univ i),
      add_sub_cancel_left, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k hk ↦ h i k (Finset.ne_of_mem_erase hk).symm
  · rw [outLaplacian_apply_of_ne A hij, outLaplacian_apply_of_ne B hij, h i j hij]

section FiniteVertex

private def zeroDiagCopy {V : Type*} [DecidableEq V] (B : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else B i j

private lemma zeroDiagCopy_isSymm {V : Type*} [DecidableEq V] {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (zeroDiagCopy B).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [zeroDiagCopy]
  · simp [zeroDiagCopy, hij, Ne.symm hij, hB.apply i j]

private lemma zeroDiagCopy_nonneg {V : Type*} [DecidableEq V] {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) (i j : V) : 0 ≤ zeroDiagCopy B i j := by
  by_cases hij : i = j
  · simp [zeroDiagCopy, hij]
  · simpa [zeroDiagCopy, hij] using hB.offDiag_nonneg hij

private lemma zeroDiagCopy_isStronglyConnected {V : Type*} [DecidableEq V] {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) :
    (zeroDiagCopy B).IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_ne_reflTransGen]
  have hrel : (fun x y : V ↦ x ≠ y ∧ 0 < zeroDiagCopy B x y) =
      fun x y : V ↦ x ≠ y ∧ 0 < B x y := by
    ext x y
    by_cases hxy : x = y <;> simp [zeroDiagCopy, hxy]
  rw [hrel]
  exact (isStronglyConnected_iff_forall_ne_reflTransGen B).mp hB.isStronglyConnected

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zeroDiagCopy_outLaplacian (B : Matrix V V ℝ) :
    (zeroDiagCopy B).outLaplacian = B.outLaplacian :=
  outLaplacian_eq_of_offDiag_eq fun i j hij ↦ by simp [zeroDiagCopy, hij]

/-- The out-Laplacian of an undirected connected weighted graph matrix is symmetric. -/
theorem IsUndirectedConnectedWeighted.isSymm_outLaplacian {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : B.outLaplacian.IsSymm :=
  (isSymm_outLaplacian_iff B).mpr hB.isSymm

/-- The out-Laplacian of an undirected connected weighted graph matrix is Hermitian. -/
theorem IsUndirectedConnectedWeighted.isHermitian_outLaplacian {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : B.outLaplacian.IsHermitian :=
  isHermitian_iff_isSymm.mpr hB.isSymm_outLaplacian

/-- The out-Laplacian of an undirected connected weighted graph matrix is positive semidefinite. -/
theorem IsUndirectedConnectedWeighted.posSemidef_outLaplacian {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) : B.outLaplacian.PosSemidef := by
  rw [← zeroDiagCopy_outLaplacian B, ← symOutLaplacian_eq_of_isSymm (zeroDiagCopy_isSymm hB.isSymm)]
  exact posSemidef_symOutLaplacian_of_isWeightBalanced (zeroDiagCopy_nonneg hB)
    (zeroDiagCopy_isSymm hB.isSymm).isWeightBalanced

/-- Every eigenvalue of the out-Laplacian of an undirected connected weighted graph is
nonnegative. -/
theorem IsUndirectedConnectedWeighted.eigenvalues_outLaplacian_nonneg {B : Matrix V V ℝ}
    (hB : IsUndirectedConnectedWeighted B) (k : V) :
    0 ≤ hB.isHermitian_outLaplacian.eigenvalues k :=
  hB.posSemidef_outLaplacian.eigenvalues_nonneg k

/-- **Simple zero Laplacian eigenvalue**: for an undirected connected weighted graph matrix `B`,
`0` occurs at a unique index among the eigenvalues of `B.outLaplacian`. -/
theorem IsUndirectedConnectedWeighted.existsUnique_eigenvalue_outLaplacian_eq_zero
    {B : Matrix V V ℝ} (hB : IsUndirectedConnectedWeighted B) :
    ∃! k : V, hB.isHermitian_outLaplacian.eigenvalues k = 0 := by
  have : Nonempty V := hB.nonempty
  let hH := hB.isHermitian_outLaplacian
  have h0_mem : (0 : ℂ) ∈ complexSpectrum B.outLaplacian :=
    zero_mem_complexSpectrum_of_mulVec_one_eq_zero (B.outLaplacian_mulVec_const 1)
  rw [complexSpectrum_eq_of_isHermitian hH] at h0_mem
  obtain ⟨k₀, hk₀⟩ := h0_mem
  have hk₀_real : hH.eigenvalues k₀ = 0 := Complex.ofReal_eq_zero.mp hk₀
  refine ⟨k₀, hk₀_real, fun k hk ↦ ?_⟩
  by_contra hne
  have hker : ∀ j : V, hH.eigenvalues j = 0 → ∃ c : ℝ, ⇑(hH.eigenvectorBasis j) = fun _ ↦ c := by
    intro j hj
    have hmv : (zeroDiagCopy B).outLaplacian *ᵥ ⇑(hH.eigenvectorBasis j) = 0 := by
      rw [zeroDiagCopy_outLaplacian, hH.mulVec_eigenvectorBasis j, hj, zero_smul]
    exact eq_const_of_outLaplacian_mulVec_eq_zero (zeroDiagCopy_nonneg hB)
      (zeroDiagCopy_isStronglyConnected hB) hmv
  obtain ⟨c, hc⟩ := hker k hk
  obtain ⟨c₀, hc₀⟩ := hker k₀ hk₀_real
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hH.eigenvectorBasis.orthonormal.ne_zero k
    ext i
    simpa [hc0] using congrFun hc i
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    apply hH.eigenvectorBasis.orthonormal.ne_zero k₀
    ext i
    simpa [hc0] using congrFun hc₀ i
  have horth : inner ℝ (hH.eigenvectorBasis k) (hH.eigenvectorBasis k₀) = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc, hc₀, dotProduct] at horth
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at horth
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_ne_zero hcard (mul_ne_zero hc₀_ne hc_ne) horth

/-- For an undirected connected weighted graph matrix `B`, the algebraic multiplicity of `0` as a
root of `B.outLaplacian.charpoly` is `1`. -/
theorem IsUndirectedConnectedWeighted.rootMultiplicity_zero_charpoly_outLaplacian
    {B : Matrix V V ℝ} (hB : IsUndirectedConnectedWeighted B) :
    Polynomial.rootMultiplicity 0 B.outLaplacian.charpoly = 1 := by
  rw [rootMultiplicity_zero_charpoly_eq_card_filter_eigenvalues hB.isHermitian_outLaplacian,
    card_filter_eq_one_iff_existsUnique]
  exact hB.existsUnique_eigenvalue_outLaplacian_eq_zero

/-- Every nonzero eigenvalue of the out-Laplacian of an undirected connected weighted graph is
strictly positive. -/
theorem IsUndirectedConnectedWeighted.eigenvalue_outLaplacian_pos_of_ne_zero
    {B : Matrix V V ℝ} (hB : IsUndirectedConnectedWeighted B) (k : V)
    (hk : hB.isHermitian_outLaplacian.eigenvalues k ≠ 0) :
    0 < hB.isHermitian_outLaplacian.eigenvalues k :=
  lt_of_le_of_ne (hB.eigenvalues_outLaplacian_nonneg k) hk.symm

/-- Every nonzero element of the complex spectrum of `B.outLaplacian` for an undirected connected
weighted graph `B` is real and strictly positive. -/
theorem IsUndirectedConnectedWeighted.complexSpectrum_outLaplacian_pos_of_ne_zero
    {B : Matrix V V ℝ} (hB : IsUndirectedConnectedWeighted B) {z : ℂ}
    (hz : z ∈ complexSpectrum B.outLaplacian) (hz_ne : z ≠ 0) :
    z.im = 0 ∧ 0 < z.re := by
  rw [complexSpectrum_eq_of_isHermitian hB.isHermitian_outLaplacian] at hz
  rcases hz with ⟨k, rfl⟩
  have hk : hB.isHermitian_outLaplacian.eigenvalues k ≠ 0 := fun hk0 ↦ hz_ne (by simp [hk0])
  exact ⟨Complex.ofReal_im _, by simpa using hB.eigenvalue_outLaplacian_pos_of_ne_zero k hk⟩

/-- For any positive coupling `c > 0` and undirected connected weighted graph matrix `B`, the
negated scaled Laplacian `-(c • B.outLaplacian)` is transversely linearly stable. -/
theorem IsUndirectedConnectedWeighted.isTransverselyStable_neg_smul_outLaplacian
    {B : Matrix V V ℝ} (hB : IsUndirectedConnectedWeighted B) {c : ℝ} (hc : 0 < c) :
    IsTransverselyStable (-(c • B.outLaplacian)) := by
  let hH := hB.isHermitian_outLaplacian
  obtain ⟨k₀, hk₀, huniq⟩ := hB.existsUnique_eigenvalue_outLaplacian_eq_zero
  have hchar : (-(c • B.outLaplacian)).charpoly =
      ∏ k : V, (Polynomial.X - Polynomial.C (-(c * hH.eigenvalues k))) := by
    have hspec : -(c • B.outLaplacian) =
        (hH.eigenvectorUnitary : Matrix V V ℝ) *
          diagonal (fun k : V ↦ -(c * hH.eigenvalues k)) *
          star (hH.eigenvectorUnitary : Matrix V V ℝ) := by
      have h0 := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      calc
        -(c • B.outLaplacian) =
            -(c • ((hH.eigenvectorUnitary : Matrix V V ℝ) *
              diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              star (hH.eigenvectorUnitary : Matrix V V ℝ))) := by rw [← h0]
        _ = (hH.eigenvectorUnitary : Matrix V V ℝ) *
              diagonal (fun k : V ↦ -(c * hH.eigenvalues k)) *
              star (hH.eigenvectorUnitary : Matrix V V ℝ) := by
            have hd : -(c • diagonal (RCLike.ofReal (K := ℝ) ∘ hH.eigenvalues)) =
                diagonal (fun k : V ↦ -(c * hH.eigenvalues k)) := by
              ext i j; by_cases hij : i = j <;> simp [hij]
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, ← hd]
    rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      charpoly_diagonal]
  have hP_ne : (∏ k ∈ Finset.univ.erase k₀,
      (Polynomial.X - Polynomial.C (-(c * hH.eigenvalues k)))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    have hpos := hB.eigenvalue_outLaplacian_pos_of_ne_zero k
      (fun h0 ↦ (Finset.ne_of_mem_erase hk) (huniq k h0))
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_neg]
    exact (mul_pos hc hpos).ne'
  have hX_mult : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
  rw [isTransverselyStable_iff]
  refine ⟨?_, fun z hz hzne ↦ ?_⟩
  · rw [hchar, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀, mul_zero,
      neg_zero, map_zero, sub_zero]
    have hmonic : (∏ k ∈ Finset.univ.erase k₀,
        (Polynomial.X - Polynomial.C (-(c * hH.eigenvalues k)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
    have hmul_ne := mul_ne_zero Polynomial.X_ne_zero hmonic.ne_zero
    rw [Polynomial.rootMultiplicity_mul hmul_ne, hX_mult,
      Polynomial.rootMultiplicity_eq_zero hP_ne]
  · rw [mem_complexSpectrum_iff, hchar, map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨k, _, hk⟩ := hz
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, RCLike.algebraMap_eq_ofReal,
      sub_eq_zero] at hk
    subst hk
    have hkne : hH.eigenvalues k ≠ 0 := fun hk0 ↦ hzne (by simp [hk0])
    have hpos := mul_pos hc (hB.eigenvalue_outLaplacian_pos_of_ne_zero k hkne)
    simpa using neg_lt_zero.mpr hpos

end FiniteVertex

end UndirectedConnectedLaplacian

/-! ### 3. Joined Laplacian-Shifted Block Matrix Spectral Decomposition -/

section JoinedLaplacian

/-- The **joined Laplacian-shifted block matrix** on `ι × Fin N`, with diagonal blocks
`-(lam l) • 1 - (A_intra l).outLaplacian` on layer `l` and constant inter-layer blocks `C_inter l k`
between distinct layers `l ≠ k`. -/
def joinedLaplacianMatrix {ι : Type*} [DecidableEq ι] {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ) :
    Matrix (ι × Fin N) (ι × Fin N) ℝ :=
  Matrix.of fun u v ↦
    if u.1 = v.1 then
      (-(lam u.1) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra u.1).outLaplacian) u.2 v.2
    else C_inter u.1 v.1

theorem joinedLaplacianMatrix_def {ι : Type*} [DecidableEq ι] {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ) :
    joinedLaplacianMatrix lam A_intra C_inter =
      Matrix.of fun u v ↦
        if u.1 = v.1 then
          (-(lam u.1) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra u.1).outLaplacian) u.2 v.2
        else C_inter u.1 v.1 := by
  rw [joinedLaplacianMatrix]

@[simp, grind =]
theorem joinedLaplacianMatrix_apply {ι : Type*} [DecidableEq ι] {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    (u v : ι × Fin N) :
    joinedLaplacianMatrix lam A_intra C_inter u v =
      if u.1 = v.1 then
        (-(lam u.1) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra u.1).outLaplacian) u.2 v.2
      else C_inter u.1 v.1 := by
  rw [joinedLaplacianMatrix]
  rfl

/-- Intra-layer block entry (`u.1 = v.1 = l`) of `joinedLaplacianMatrix`. -/
theorem joinedLaplacianMatrix_apply_same {ι : Type*} [DecidableEq ι] {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    (l : ι) (a b : Fin N) :
    joinedLaplacianMatrix lam A_intra C_inter (l, a) (l, b) =
      (-(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian) a b := by
  simp

/-- Inter-layer block entry (`u.1 ≠ v.1`) of `joinedLaplacianMatrix`. -/
theorem joinedLaplacianMatrix_apply_ne {ι : Type*} [DecidableEq ι] {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    {u v : ι × Fin N} (h : u.1 ≠ v.1) :
    joinedLaplacianMatrix lam A_intra C_inter u v = C_inter u.1 v.1 := by
  simp [h]

/-- The **quotient matrix** on `ι` associated with `joinedLaplacianMatrix`, with diagonal entries
`-(lam l)` and off-diagonal entries `N * C_inter l k`. -/
def joinedLaplacianQuotient (N : ℕ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (C_inter : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l k ↦ if l = k then -(lam l) else (N : ℝ) * C_inter l k

theorem joinedLaplacianQuotient_def (N : ℕ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (C_inter : Matrix ι ι ℝ) :
    joinedLaplacianQuotient N lam C_inter =
      Matrix.of fun l k ↦ if l = k then -(lam l) else (N : ℝ) * C_inter l k := by
  rw [joinedLaplacianQuotient]

@[simp, grind =]
theorem joinedLaplacianQuotient_apply (N : ℕ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (C_inter : Matrix ι ι ℝ) (l k : ι) :
    joinedLaplacianQuotient N lam C_inter l k =
      if l = k then -(lam l) else (N : ℝ) * C_inter l k := by
  rw [joinedLaplacianQuotient]
  rfl

/-- Diagonal entry (`l = k`) of `joinedLaplacianQuotient`. -/
theorem joinedLaplacianQuotient_apply_same (N : ℕ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (C_inter : Matrix ι ι ℝ) (l : ι) :
    joinedLaplacianQuotient N lam C_inter l l = -(lam l) := by
  simp

/-- Off-diagonal entry (`l ≠ k`) of `joinedLaplacianQuotient`. -/
theorem joinedLaplacianQuotient_apply_ne (N : ℕ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (C_inter : Matrix ι ι ℝ) {l k : ι} (h : l ≠ k) :
    joinedLaplacianQuotient N lam C_inter l k = (N : ℝ) * C_inter l k := by
  simp [h]

section FiniteLayers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Layer projection `Prod.fst : ι × Fin N → ι` is an equitable partition of
`joinedLaplacianMatrix lam A_intra C_inter` with quotient `joinedLaplacianQuotient N lam C_inter`,
with no symmetry assumptions on `A_intra` or `C_inter`. -/
theorem isEquitablePartition_joinedLaplacianMatrix {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ) :
    IsEquitablePartition Prod.fst (joinedLaplacianQuotient N lam C_inter)
      (joinedLaplacianMatrix lam A_intra C_inter) := by
  rw [isEquitablePartition_iff]
  intro ⟨l, a⟩ k
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · by_cases hlk : l = k
    · subst hlk
      let D : Matrix (Fin N) (Fin N) ℝ :=
        -(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian
      have hsum : ∑ x : Fin N,
          (if l = l then joinedLaplacianMatrix lam A_intra C_inter (l, a) (l, x) else 0) =
          (D *ᵥ fun _ : Fin N ↦ (1 : ℝ)) a := by
        simp only [↓reduceIte, joinedLaplacianMatrix_apply_same, mulVec, dotProduct, mul_one, D]
      have hD : (D *ᵥ fun _ : Fin N ↦ (1 : ℝ)) a = -(lam l) := by
        simp only [D, sub_mulVec, (A_intra l).outLaplacian_mulVec_const, sub_zero, smul_mulVec,
          one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [hsum, hD, joinedLaplacianQuotient_apply_same]
    · have hsum : ∑ x : Fin N,
          (if k = k then joinedLaplacianMatrix lam A_intra C_inter (l, a) (k, x) else 0) =
          ∑ _ : Fin N, C_inter l k :=
        Finset.sum_congr rfl fun b _ ↦ by
          simp only [↓reduceIte]
          exact joinedLaplacianMatrix_apply_ne lam A_intra C_inter (u := (l, a)) (v := (k, b)) hlk
      rw [hsum, joinedLaplacianQuotient_apply_ne N lam C_inter hlk]
      simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- If `joinedLaplacianQuotient N lam C_inter` annihilates the all-ones vector on `ι`, then
`joinedLaplacianMatrix lam A_intra C_inter` annihilates the all-ones vector on `ι × Fin N`. -/
theorem joinedLaplacianMatrix_mulVec_one_eq_zero {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    (hrow : joinedLaplacianQuotient N lam C_inter *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0) :
    joinedLaplacianMatrix lam A_intra C_inter *ᵥ (fun _ : ι × Fin N ↦ (1 : ℝ)) = 0 := by
  have hcomp := (isEquitablePartition_joinedLaplacianMatrix lam A_intra C_inter).mulVec_comp
    (fun _ : ι ↦ (1 : ℝ))
  ext u
  simpa [Function.comp_def, hrow] using congrFun hcomp u

private def sigmaJoinedMatrix {N : ℕ} (lam : ι → ℝ)
    (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ) :
    Matrix (Σ _ : ι, Fin N) (Σ _ : ι, Fin N) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd ι (Fin N)).symm (Equiv.sigmaEquivProd ι (Fin N)).symm
    (joinedLaplacianMatrix lam A_intra C_inter)

private lemma mulVec_sigmaJoinedMatrix_of_mem_blockConstSubspace {N : ℕ} (hN : 1 ≤ N)
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    {x : (Σ _ : ι, Fin N) → ℝ} (hx : x ∈ blockConstSubspace (fun _ : ι ↦ N))
    (l : ι) (a : Fin N) :
    (sigmaJoinedMatrix lam A_intra C_inter *ᵥ x) ⟨l, a⟩ =
      (joinedLaplacianQuotient N lam C_inter *ᵥ fun k ↦ x ⟨k, ⟨0, hN⟩⟩) l := by
  have hx_eq : x = (fun k ↦ x ⟨k, ⟨0, hN⟩⟩) ∘ Sigma.fst :=
    funext fun ⟨k, b⟩ ↦ (mem_blockConstSubspace_iff (fun _ : ι ↦ N) x).mp hx k b ⟨0, hN⟩
  have heq : IsEquitablePartition Sigma.fst (joinedLaplacianQuotient N lam C_inter)
      (sigmaJoinedMatrix lam A_intra C_inter) := by
    rw [isEquitablePartition_iff]
    intro ⟨l', a'⟩ k
    have hpart := (isEquitablePartition_iff _ _ _).mp
      (isEquitablePartition_joinedLaplacianMatrix lam A_intra C_inter) (l', a') k
    rw [Finset.sum_filter, Fintype.sum_sigma]
    rw [Finset.sum_filter, Fintype.sum_prod_type] at hpart
    exact hpart
  have hmv := congrFun (heq.mulVec_comp (fun k ↦ x ⟨k, ⟨0, hN⟩⟩)) ⟨l, a⟩
  rw [← hx_eq] at hmv
  exact hmv

private lemma mulVec_sigmaJoinedMatrix_of_mem_blockZeroSumSubspace {N : ℕ}
    (lam : ι → ℝ) (A_intra : ι → Matrix (Fin N) (Fin N) ℝ) (C_inter : Matrix ι ι ℝ)
    {x : (Σ _ : ι, Fin N) → ℝ} (hx : x ∈ blockZeroSumSubspace (fun _ : ι ↦ N))
    (l : ι) (a : Fin N) :
    (sigmaJoinedMatrix lam A_intra C_inter *ᵥ x) ⟨l, a⟩ =
      ((-(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian) *ᵥ
        fun b : Fin N ↦ x ⟨l, b⟩) a := by
  have hx_sum := (mem_blockZeroSumSubspace_iff (fun _ : ι ↦ N) x).mp hx
  rw [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single l]
  · simp [sigmaJoinedMatrix, mulVec, dotProduct]
  · intro k _ hkl
    have hconst : ∑ b : Fin N, sigmaJoinedMatrix lam A_intra C_inter ⟨l, a⟩ ⟨k, b⟩ * x ⟨k, b⟩ =
        ∑ b : Fin N, C_inter l k * x ⟨k, b⟩ :=
      Finset.sum_congr rfl fun b _ ↦ by simp [sigmaJoinedMatrix, Ne.symm hkl]
    rw [hconst, ← Finset.mul_sum, hx_sum k, mul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

private lemma sum_shifted_outLaplacian_mulVec_eq_zero {N : ℕ} (r : ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm) {y : Fin N → ℝ} (hy : ∑ a : Fin N, y a = 0) :
    ∑ a : Fin N, ((r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian) *ᵥ y) a = 0 := by
  have h1 : ∑ a : Fin N, (B.outLaplacian *ᵥ y) a = 0 := by
    have hbal := (isWeightBalanced_iff_vecMul_one_outLaplacian B).mp hB.isWeightBalanced
    have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (B.outLaplacian *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, hbal, zero_dotProduct]
    simpa [dotProduct] using hdot
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_zero, h1, sub_zero]

private lemma charpoly_blockDiagonal_prod {o m R : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] [CommRing R] (M : o → Matrix m m R) :
    (blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  have h : (blockDiagonal M).charmatrix = blockDiagonal fun i ↦ (M i).charmatrix := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [charmatrix, blockDiagonal_apply, hi, ha]
  rw [charpoly, h, det_blockDiagonal]
  rfl

private lemma charpoly_singleLayer_zeroSum {N : ℕ} (hN : 1 ≤ N) (r : ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsUndirectedConnectedWeighted B)
    {k₀ : Fin N} (hk₀ : hB.isHermitian_outLaplacian.eigenvalues k₀ = 0) :
    let S := blockZeroSumSubspace (fun _ : Fin 1 ↦ N)
    let e1 : (Σ _ : Fin 1, Fin N) ≃ Fin N :=
      { toFun := fun u ↦ u.2
        invFun := fun a ↦ ⟨0, a⟩
        left_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    let M1 := Matrix.reindex e1.symm e1.symm (r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian)
    ∀ hInv : ∀ x ∈ S, M1.mulVecLin x ∈ S,
      (M1.mulVecLin.restrict hInv).charpoly =
        ∏ k ∈ Finset.univ.erase k₀,
          (Polynomial.X - Polynomial.C (r - hB.isHermitian_outLaplacian.eigenvalues k)) := by
  intro S e1 M1 hInv
  let C1 := blockConstSubspace (fun _ : Fin 1 ↦ N)
  have hp1 : ∀ _ : Fin 1, 1 ≤ N := fun _ ↦ hN
  have hCInv : ∀ x ∈ C1, M1.mulVecLin x ∈ C1 := by
    intro x hx
    rw [mem_blockConstSubspace_iff] at hx ⊢
    intro i a b
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hconst : (fun c : Fin N ↦ x ⟨0, c⟩) = fun _ ↦ x ⟨0, ⟨0, hN⟩⟩ :=
      funext fun c ↦ hx 0 c ⟨0, hN⟩
    have hm : ∀ c : Fin N, (M1 *ᵥ x) ⟨0, c⟩ = r * x ⟨0, ⟨0, hN⟩⟩ := by
      intro c
      have hsub : (M1 *ᵥ x) ⟨0, c⟩ =
          ((r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian) *ᵥ
            (fun d : Fin N ↦ x ⟨0, d⟩)) c := by
        simp [M1, mulVec, dotProduct, Fintype.sum_sigma, e1]
      rw [hsub, hconst, sub_mulVec, B.outLaplacian_mulVec_const, sub_zero, smul_mulVec,
        one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp [hm]
  have hfac : M1.charpoly =
      (M1.mulVecLin.restrict hCInv).charpoly * (M1.mulVecLin.restrict hInv).charpoly := by
    rw [← charpoly_mulVecLin M1]
    exact charpoly_eq_mul_of_isCompl_invariant M1.mulVecLin
      (isCompl_blockConstSubspace_blockZeroSumSubspace _ hp1) hCInv hInv
  have hC_cp : (M1.mulVecLin.restrict hCInv).charpoly = Polynomial.X - Polynomial.C r := by
    let Q1 : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ ↦ r
    have hconj : (blockConstEquiv (fun _ : Fin 1 ↦ N) hp1).conj Q1.mulVecLin =
        M1.mulVecLin.restrict hCInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, a⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hconst : (fun c : Fin N ↦ (x : (Σ _ : Fin 1, Fin N) → ℝ) ⟨0, c⟩) =
          fun _ ↦ (x : (Σ _ : Fin 1, Fin N) → ℝ) ⟨0, ⟨0, hN⟩⟩ :=
        funext fun c ↦ (mem_blockConstSubspace_iff _ x.1).mp x.2 0 c ⟨0, hN⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        blockConstEquiv_apply, LinearMap.restrict_apply, mulVecLin_apply, Q1, mulVec_diagonal,
        blockConstEquiv_symm_apply]
      have hsub : (M1 *ᵥ (x : (Σ _ : Fin 1, Fin N) → ℝ)) ⟨0, a⟩ =
          ((r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian) *ᵥ
            (fun d : Fin N ↦ (x : (Σ _ : Fin 1, Fin N) → ℝ) ⟨0, d⟩)) a := by
        simp [M1, mulVec, dotProduct, Fintype.sum_sigma, e1]
      rw [hsub, hconst, sub_mulVec, B.outLaplacian_mulVec_const, sub_zero, smul_mulVec,
        one_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [← hconj, LinearEquiv.charpoly_conj, charpoly_mulVecLin, charpoly_diagonal,
      Fin.prod_univ_one]
  have hM1_cp : M1.charpoly =
      ∏ k : Fin N,
        (Polynomial.X - Polynomial.C (r - hB.isHermitian_outLaplacian.eigenvalues k)) := by
    let hH := hB.isHermitian_outLaplacian
    dsimp only [M1]
    rw [charpoly_reindex]
    have hspec : r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian =
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
          diagonal (fun k : Fin N ↦ r - hH.eigenvalues k) *
          star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
      have h0 := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      have h1 : r • (1 : Matrix (Fin N) (Fin N) ℝ) =
          (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
            diagonal (fun _ : Fin N ↦ r) *
            star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
        rw [show diagonal (fun _ : Fin N ↦ r) = r • 1 by ext i j; by_cases h : i = j <;> simp [h],
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2]
      have hd : diagonal (fun _ : Fin N ↦ r) - diagonal (RCLike.ofReal (K := ℝ) ∘ hH.eigenvalues) =
          diagonal (fun k : Fin N ↦ r - hH.eigenvalues k) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      calc
        r • (1 : Matrix (Fin N) (Fin N) ℝ) - B.outLaplacian =
            (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) * diagonal (fun _ ↦ r) *
              star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) -
            (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
              diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by rw [← h1, ← h0]
        _ = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
              diagonal (fun k : Fin N ↦ r - hH.eigenvalues k) *
              star (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
    rw [hspec, charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      charpoly_diagonal]
  rw [hM1_cp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hk₀, sub_zero,
    hC_cp] at hfac
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) hfac.symm

/-- **Joined Laplacian-shifted characteristic polynomial factorization**: when `1 ≤ N` and every
intra-layer matrix `A_intra l` represents an undirected connected weighted graph, there is a
choice `k₀ : ι → Fin N` selecting the unique zero Laplacian eigenvalue on each layer such that the
characteristic polynomial of `joinedLaplacianMatrix lam A_intra C_inter` factors into the quotient
characteristic polynomial times the shifted nonzero Laplacian linear factors across all layers,
with no symmetry assumption on `C_inter`. -/
theorem charpoly_joinedLaplacianMatrix {N : ℕ} (hN : 1 ≤ N) (lam : ι → ℝ)
    {A_intra : ι → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : ι, IsUndirectedConnectedWeighted (A_intra l)) (C_inter : Matrix ι ι ℝ) :
    ∃ k₀ : ι → Fin N,
      (∀ l : ι, (hA l).isHermitian_outLaplacian.eigenvalues (k₀ l) = 0) ∧
      (∀ l : ι, ∀ k : Fin N, k ≠ k₀ l →
        0 < (hA l).isHermitian_outLaplacian.eigenvalues k) ∧
      (joinedLaplacianMatrix lam A_intra C_inter).charpoly =
        (joinedLaplacianQuotient N lam C_inter).charpoly *
          ∏ l : ι, ∏ k ∈ Finset.univ.erase (k₀ l),
            (Polynomial.X -
              Polynomial.C (-(hA l).isHermitian_outLaplacian.eigenvalues k - lam l)) := by
  classical
  have hex : ∀ l : ι, ∃! k : Fin N, (hA l).isHermitian_outLaplacian.eigenvalues k = 0 :=
    fun l ↦ (hA l).existsUnique_eigenvalue_outLaplacian_eq_zero
  let k₀ : ι → Fin N := fun l ↦ Classical.choose (hex l).exists
  have hk₀_zero : ∀ l : ι, (hA l).isHermitian_outLaplacian.eigenvalues (k₀ l) = 0 :=
    fun l ↦ Classical.choose_spec (hex l).exists
  have hk₀_pos : ∀ l : ι, ∀ k : Fin N, k ≠ k₀ l →
      0 < (hA l).isHermitian_outLaplacian.eigenvalues k := by
    intro l k hne
    refine (hA l).eigenvalue_outLaplacian_pos_of_ne_zero k fun h0 ↦ hne ?_
    exact (hex l).unique h0 (hk₀_zero l)
  refine ⟨k₀, hk₀_zero, hk₀_pos, ?_⟩
  let p : ι → ℕ := fun _ ↦ N
  have hp : ∀ l : ι, 1 ≤ p l := fun _ ↦ hN
  let M' := sigmaJoinedMatrix lam A_intra C_inter
  let Q := joinedLaplacianQuotient N lam C_inter
  have hM'_cp : (joinedLaplacianMatrix lam A_intra C_inter).charpoly = M'.charpoly :=
    (charpoly_reindex _ _).symm
  have hConstInv : ∀ x ∈ blockConstSubspace p, M'.mulVecLin x ∈ blockConstSubspace p := by
    intro x hx
    rw [mem_blockConstSubspace_iff] at hx ⊢
    intro l a b
    dsimp only [M', p, mulVecLin_apply]
    rw [mulVec_sigmaJoinedMatrix_of_mem_blockConstSubspace hN lam A_intra C_inter
        ((mem_blockConstSubspace_iff p x).mpr hx),
      mulVec_sigmaJoinedMatrix_of_mem_blockConstSubspace hN lam A_intra C_inter
        ((mem_blockConstSubspace_iff p x).mpr hx)]
  have hZeroInv : ∀ x ∈ blockZeroSumSubspace p, M'.mulVecLin x ∈ blockZeroSumSubspace p := by
    intro x hx
    rw [mem_blockZeroSumSubspace_iff] at hx ⊢
    intro l
    have hcongr : ∑ a : Fin N, (M' *ᵥ x) ⟨l, a⟩ =
        ∑ a : Fin N, ((-(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian) *ᵥ
          fun b : Fin N ↦ x ⟨l, b⟩) a :=
      Finset.sum_congr rfl fun a _ ↦
        mulVec_sigmaJoinedMatrix_of_mem_blockZeroSumSubspace lam A_intra C_inter
          ((mem_blockZeroSumSubspace_iff p x).mpr hx) l a
    rw [mulVecLin_apply, hcongr]
    exact sum_shifted_outLaplacian_mulVec_eq_zero (-(lam l)) (hA l).isSymm (hx l)
  have hfac : M'.charpoly =
      (M'.mulVecLin.restrict hConstInv).charpoly * (M'.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← charpoly_mulVecLin M']
    exact charpoly_eq_mul_of_isCompl_invariant M'.mulVecLin
      (isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv hZeroInv
  have hConst_cp : (M'.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj : (blockConstEquiv p hp).conj Q.mulVecLin = M'.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨l, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        blockConstEquiv_apply, LinearMap.restrict_apply, mulVecLin_apply]
      have hvec : (blockConstEquiv p hp).symm x = fun k ↦ x.1 ⟨k, ⟨0, hN⟩⟩ :=
        funext fun k ↦ blockConstEquiv_symm_apply p hp x k
      rw [hvec]
      exact (mulVec_sigmaJoinedMatrix_of_mem_blockConstSubspace hN lam A_intra C_inter x.2 l a).symm
    rw [← hconj, LinearEquiv.charpoly_conj, charpoly_mulVecLin]
  --Conjugate `M'.mulVecLin.restrict hZeroInv` to a block-diagonal matrix over `ι` of size `N - 1`.
  let e1 : (Σ _ : Fin 1, Fin N) ≃ Fin N :=
    { toFun := fun u ↦ u.2
      invFun := fun a ↦ ⟨0, a⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let e1m : (Σ _ : Fin 1, Fin (N - 1)) ≃ Fin (N - 1) :=
    { toFun := fun u ↦ u.2
      invFun := fun a ↦ ⟨0, a⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  let p1 : Fin 1 → ℕ := fun _ ↦ N
  have hp1 : ∀ i : Fin 1, 1 ≤ p1 i := fun _ ↦ hN
  let S1 := blockZeroSumSubspace p1
  let eq1 : (Fin (N - 1) → ℝ) ≃ₗ[ℝ] S1 :=
    (LinearEquiv.funCongrLeft ℝ ℝ e1m).trans (blockZeroSumEquiv p1 hp1)
  let M1 : ι → Matrix (Σ _ : Fin 1, Fin N) (Σ _ : Fin 1, Fin N) ℝ := fun l ↦
    Matrix.reindex e1.symm e1.symm
      (-(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian)
  have hS1Inv : ∀ l : ι, ∀ y ∈ S1, (M1 l).mulVecLin y ∈ S1 := by
    intro l y hy
    rw [mem_blockZeroSumSubspace_iff] at hy ⊢
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hcongr : ∑ a : Fin N, (M1 l *ᵥ y) ⟨0, a⟩ =
        ∑ a : Fin N, ((-(lam l) • (1 : Matrix (Fin N) (Fin N) ℝ) - (A_intra l).outLaplacian) *ᵥ
          fun b : Fin N ↦ y ⟨0, b⟩) a :=
      Finset.sum_congr rfl fun a _ ↦ by simp [M1, mulVec, dotProduct, Fintype.sum_sigma, e1]
    rw [mulVecLin_apply, hcongr]
    exact sum_shifted_outLaplacian_mulVec_eq_zero (-(lam l)) (hA l).isSymm (hy 0)
  let B_sub : ι → Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := fun l ↦
    LinearMap.toMatrix' (eq1.symm.conj ((M1 l).mulVecLin.restrict (hS1Inv l)))
  have hB_sub_cp : ∀ l : ι, (B_sub l).charpoly =
      ∏ k ∈ Finset.univ.erase (k₀ l),
        (Polynomial.X -
          Polynomial.C (-(hA l).isHermitian_outLaplacian.eigenvalues k - lam l)) := by
    intro l
    rw [show B_sub l = LinearMap.toMatrix (Pi.basisFun ℝ (Fin (N - 1)))
        (Pi.basisFun ℝ (Fin (N - 1))) (eq1.symm.conj ((M1 l).mulVecLin.restrict (hS1Inv l))) from
          rfl,
      LinearMap.charpoly_toMatrix, LinearEquiv.charpoly_conj,
      charpoly_singleLayer_zeroSum hN (-(lam l)) (hA l) (hk₀_zero l) (hS1Inv l)]
    exact Finset.prod_congr rfl fun k _ ↦ by ring_nf
  let e_idx : (Σ _ : ι, Fin (N - 1)) ≃ Fin (N - 1) × ι :=
    (Equiv.sigmaEquivProd ι (Fin (N - 1))).trans (Equiv.prodComm ι (Fin (N - 1)))
  let eq_tot : ((Fin (N - 1) × ι) → ℝ) ≃ₗ[ℝ] blockZeroSumSubspace p :=
    (LinearEquiv.funCongrLeft ℝ ℝ e_idx).trans (blockZeroSumEquiv p hp)
  have hZero_conj : eq_tot.symm.conj (M'.mulVecLin.restrict hZeroInv) =
      (blockDiagonal B_sub).mulVecLin := by
    apply LinearMap.ext; intro w; ext ⟨j, l⟩
    have hbd : ((blockDiagonal B_sub).mulVecLin w) (j, l) =
        ((B_sub l) *ᵥ (fun j' : Fin (N - 1) ↦ w (j', l))) j := by
      simp only [mulVecLin_apply, mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single l]
      · simp [blockDiagonal_apply]
      · intro l' _ hl'; simp [blockDiagonal_apply, Ne.symm hl']
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hB_act : ((B_sub l) *ᵥ (fun j' : Fin (N - 1) ↦ w (j', l))) j =
        (eq1.symm.conj ((M1 l).mulVecLin.restrict (hS1Inv l)))
          (fun j' : Fin (N - 1) ↦ w (j', l)) j := by
      dsimp only [B_sub]
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rw [hbd, hB_act]
    change (eq_tot.symm ((M'.mulVecLin.restrict hZeroInv) (eq_tot w))) (j, l) =
      (eq1.symm (((M1 l).mulVecLin.restrict (hS1Inv l)) (eq1 (fun j' ↦ w (j', l))))) j
    have htot_eval : (eq_tot.symm ((M'.mulVecLin.restrict hZeroInv) (eq_tot w))) (j, l) =
        (M' *ᵥ (eq_tot w).1) ⟨l, ⟨j.1 + 1, by have := j.2; omega⟩⟩ := by
      simp [eq_tot, e_idx]
    have h1_eval :
        (eq1.symm (((M1 l).mulVecLin.restrict (hS1Inv l)) (eq1 (fun j' ↦ w (j', l))))) j =
          (M1 l *ᵥ (eq1 (fun j' ↦ w (j', l))).1) ⟨0, ⟨j.1 + 1, by have := j.2; omega⟩⟩ := by
      dsimp only [eq1, LinearEquiv.symm_trans_apply, LinearEquiv.funCongrLeft_symm,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, e1m]
      rw [blockZeroSumEquiv_symm_apply]
      rfl
    rw [htot_eval, h1_eval,
      mulVec_sigmaJoinedMatrix_of_mem_blockZeroSumSubspace lam A_intra C_inter (eq_tot w).2]
    have hslice : (fun b : Fin N ↦ (eq_tot w).1 ⟨l, b⟩) =
        fun b : Fin N ↦ (eq1 (fun j' ↦ w (j', l))).1 ⟨0, b⟩ := by
      ext b
      by_cases hb : b.1 = 0
      · have hb0 : b = ⟨0, hN⟩ := Fin.ext hb
        subst hb0
        dsimp only [eq_tot, eq1, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply, e_idx, e1m, p, p1]
        rw [blockZeroSumEquiv_apply_zero, blockZeroSumEquiv_apply_zero]
        rfl
      · dsimp only [eq_tot, eq1, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply, e_idx, e1m, p, p1]
        rw [blockZeroSumEquiv_apply_of_ne_zero p hp _ l hb,
          blockZeroSumEquiv_apply_of_ne_zero p1 hp1 _ 0 hb]
        rfl
    rw [hslice]
    simp [M1, mulVec, dotProduct, Fintype.sum_sigma, e1]
  have hZero_cp : (M'.mulVecLin.restrict hZeroInv).charpoly =
      ∏ l : ι, ∏ k ∈ Finset.univ.erase (k₀ l),
        (Polynomial.X -
          Polynomial.C (-(hA l).isHermitian_outLaplacian.eigenvalues k - lam l)) := by
    rw [← LinearEquiv.charpoly_conj eq_tot.symm, hZero_conj, charpoly_mulVecLin,
      charpoly_blockDiagonal_prod]
    exact Finset.prod_congr rfl fun l _ ↦ hB_sub_cp l
  rw [hM'_cp, hfac, hConst_cp, hZero_cp]

/-- **Complex spectrum decomposition for joined Laplacian-shifted block matrices**: when `1 ≤ N`
and every intra-layer matrix `A_intra l` represents an undirected connected weighted graph, the
complex spectrum of `joinedLaplacianMatrix lam A_intra C_inter` is the union of the negated and
`lam l`-shifted nonzero Laplacian spectra across all layers together with the complex spectrum of
`joinedLaplacianQuotient N lam C_inter`, with no symmetry assumption on `C_inter`. -/
theorem complexSpectrum_joinedLaplacianMatrix {N : ℕ} (hN : 1 ≤ N) (lam : ι → ℝ)
    {A_intra : ι → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ l : ι, IsUndirectedConnectedWeighted (A_intra l)) (C_inter : Matrix ι ι ℝ) :
    complexSpectrum (joinedLaplacianMatrix lam A_intra C_inter) =
      (⋃ l : ι, (fun z : ℂ ↦ -z - (lam l : ℂ)) ''
        (complexSpectrum (A_intra l).outLaplacian \ {0})) ∪
        complexSpectrum (joinedLaplacianQuotient N lam C_inter) := by
  obtain ⟨k₀, hk₀_zero, hk₀_pos, hcp⟩ := charpoly_joinedLaplacianMatrix hN lam hA C_inter
  ext w
  rw [mem_complexSpectrum_iff, hcp, map_mul, mul_eq_zero, ← mem_complexSpectrum_iff,
    Set.mem_union, or_comm]
  refine or_congr_left ?_
  rw [map_prod, Finset.prod_eq_zero_iff, Set.mem_iUnion]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun l ↦ ?_
  rw [map_prod, Finset.prod_eq_zero_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hwk⟩
    simp only [map_sub, map_neg, Polynomial.aeval_X, Polynomial.aeval_C,
      RCLike.algebraMap_eq_ofReal, sub_eq_zero] at hwk
    refine ⟨((hA l).isHermitian_outLaplacian.eigenvalues k : ℂ), ⟨?_, ?_⟩, hwk.symm⟩
    · rw [complexSpectrum_eq_of_isHermitian (hA l).isHermitian_outLaplacian]
      exact ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff]
      exact_mod_cast (hk₀_pos l k (Finset.ne_of_mem_erase hk)).ne'
  · rintro ⟨z, ⟨hz_spec, hz_ne⟩, rfl⟩
    rw [complexSpectrum_eq_of_isHermitian (hA l).isHermitian_outLaplacian] at hz_spec
    rcases hz_spec with ⟨k, rfl⟩
    have hkne : k ≠ k₀ l := by
      intro hkeq
      apply hz_ne
      rw [Set.mem_singleton_iff, hkeq]
      dsimp only
      rw [hk₀_zero l, Complex.ofReal_zero]
    refine ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩, ?_⟩
    simp [RCLike.algebraMap_eq_ofReal]

/-- **Necessary and sufficient transverse linear stability criterion for joined Laplacian-shifted
block matrices** (with arbitrary asymmetric `C_inter`): when `ι` is nonempty, `1 ≤ N`, each
`A_intra l` is an undirected connected weighted graph matrix, and `joinedLaplacianQuotient` has
zero row sums, `joinedLaplacianMatrix lam A_intra C_inter` is transversely linearly stable if and
only if `joinedLaplacianQuotient N lam C_inter` is transversely linearly stable and
`0 < z.re + lam l` for every layer `l` and every nonzero
`z ∈ complexSpectrum (A_intra l).outLaplacian`. -/
theorem isTransverselyStable_joinedLaplacianMatrix_iff [Nonempty ι] {N : ℕ} {lam : ι → ℝ}
    {A_intra : ι → Matrix (Fin N) (Fin N) ℝ} {C_inter : Matrix ι ι ℝ}
    (hN : 1 ≤ N) (hA : ∀ l : ι, IsUndirectedConnectedWeighted (A_intra l))
    (hrow : joinedLaplacianQuotient N lam C_inter *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0) :
    IsTransverselyStable (joinedLaplacianMatrix lam A_intra C_inter) ↔
      IsTransverselyStable (joinedLaplacianQuotient N lam C_inter) ∧
        ∀ l : ι, ∀ z ∈ complexSpectrum (A_intra l).outLaplacian, z ≠ 0 → 0 < z.re + lam l := by
  let M := joinedLaplacianMatrix lam A_intra C_inter
  let Q := joinedLaplacianQuotient N lam C_inter
  obtain ⟨k₀, hk₀_zero, hk₀_pos, hcp⟩ := charpoly_joinedLaplacianMatrix hN lam hA C_inter
  let P : ℝ[X] := ∏ l : ι, ∏ k ∈ Finset.univ.erase (k₀ l),
    (Polynomial.X - Polynomial.C (-(hA l).isHermitian_outLaplacian.eigenvalues k - lam l))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun l _ ↦
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hmult_add : Polynomial.rootMultiplicity 0 M.charpoly =
      Polynomial.rootMultiplicity 0 Q.charpoly + Polynomial.rootMultiplicity 0 P := by
    rw [hcp,
      Polynomial.rootMultiplicity_mul (mul_ne_zero Q.charpoly_monic.ne_zero hP_monic.ne_zero)]
  have hQ_ge_one : 1 ≤ Polynomial.rootMultiplicity 0 Q.charpoly :=
    one_le_rootMultiplicity_zero_charpoly_of_mulVec_one_eq_zero hrow
  have hspec := complexSpectrum_joinedLaplacianMatrix hN lam hA C_inter
  refine ⟨fun hM ↦ ?_, fun ⟨hQ, hall⟩ ↦ ?_⟩
  · have hM1 : Polynomial.rootMultiplicity 0 M.charpoly = 1 := hM.1
    have hQ_mult : Polynomial.rootMultiplicity 0 Q.charpoly = 1 := by omega
    have hP_mult : Polynomial.rootMultiplicity 0 P = 0 := by omega
    have hP_eval_ne : P.eval 0 ≠ 0 := fun h0 ↦ by
      have hpos := (Polynomial.rootMultiplicity_pos hP_monic.ne_zero).mpr h0
      omega
    refine ⟨⟨hQ_mult, fun z hz hzne ↦ hM.2 z (by rw [hspec]; exact Or.inr hz) hzne⟩,
      fun l z hz hzne ↦ ?_⟩
    have hz_mem : -z - (lam l : ℂ) ∈ complexSpectrum M := by
      rw [hspec]
      exact Or.inl (Set.mem_iUnion.mpr ⟨l, ⟨z, ⟨hz, hzne⟩, rfl⟩⟩)
    have hw_ne : -z - (lam l : ℂ) ≠ 0 := by
      intro hw0
      apply hP_eval_ne
      rw [complexSpectrum_eq_of_isHermitian (hA l).isHermitian_outLaplacian] at hz
      rcases hz with ⟨k, rfl⟩
      have hkne : k ≠ k₀ l := fun hkeq ↦ hzne (by simp [hkeq, hk₀_zero l])
      have hreal : -((hA l).isHermitian_outLaplacian.eigenvalues k) - lam l = 0 := by
        have hre := congrArg Complex.re hw0
        simpa using hre
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩) ?_
      simp [hreal]
    have hre_lt := hM.2 (-z - (lam l : ℂ)) hz_mem hw_ne
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre_lt
    linarith
  · have hP_eval_ne : P.eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro l _
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro k hk
      have hkne : k ≠ k₀ l := Finset.ne_of_mem_erase hk
      have heig_pos := hk₀_pos l k hkne
      have hz_mem : ((hA l).isHermitian_outLaplacian.eigenvalues k : ℂ) ∈
          complexSpectrum (A_intra l).outLaplacian := by
        rw [complexSpectrum_eq_of_isHermitian (hA l).isHermitian_outLaplacian]; exact ⟨k, rfl⟩
      have hz_ne : ((hA l).isHermitian_outLaplacian.eigenvalues k : ℂ) ≠ 0 := by
        exact_mod_cast heig_pos.ne'
      have hsum_pos := hall l _ hz_mem hz_ne
      simp only [Complex.ofReal_re] at hsum_pos
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      linarith
    have hP_mult : Polynomial.rootMultiplicity 0 P = 0 :=
      Polynomial.rootMultiplicity_eq_zero hP_eval_ne
    refine ⟨by rw [hmult_add, hQ.1, hP_mult], fun w hw hwne ↦ ?_⟩
    rw [hspec, Set.mem_union] at hw
    rcases hw with hw_intra | hw_quot
    · rw [Set.mem_iUnion] at hw_intra
      rcases hw_intra with ⟨l, z, ⟨hz_spec, hz_ne⟩, rfl⟩
      have hsum_pos := hall l z hz_spec (by simpa using hz_ne)
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      linarith
    · exact hQ.2 w hw_quot hwne

/-- Unconditional multilayer-to-quotient transverse stability implication (requiring no symmetry
on `C_inter`): if the joined multilayer matrix is transversely linearly stable and the quotient
matrix has zero row sums on a nonempty layer set, then the quotient matrix is transversely
linearly stable. -/
theorem IsTransverselyStable.of_joinedLaplacianMatrix [Nonempty ι] {N : ℕ} {lam : ι → ℝ}
    {A_intra : ι → Matrix (Fin N) (Fin N) ℝ} {C_inter : Matrix ι ι ℝ}
    (h : IsTransverselyStable (joinedLaplacianMatrix lam A_intra C_inter))
    (hN : 1 ≤ N) (hA : ∀ l : ι, IsUndirectedConnectedWeighted (A_intra l))
    (hrow : joinedLaplacianQuotient N lam C_inter *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0) :
    IsTransverselyStable (joinedLaplacianQuotient N lam C_inter) :=
  ((isTransverselyStable_joinedLaplacianMatrix_iff hN hA hrow).mp h).1

/-- **Symmetric quotient transverse stability equivalence**: when
`joinedLaplacianQuotient N lam C_inter` is symmetric with zero row sums on a nonempty layer set `ι`,
`1 ≤ N`, and every intra-layer matrix `A_intra l` represents an undirected connected weighted graph,
transverse linear stability of `joinedLaplacianMatrix lam A_intra C_inter` is equivalent to
transverse linear stability of `joinedLaplacianQuotient N lam C_inter`. -/
theorem isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm [Nonempty ι] {N : ℕ}
    {lam : ι → ℝ} {A_intra : ι → Matrix (Fin N) (Fin N) ℝ} {C_inter : Matrix ι ι ℝ}
    (hN : 1 ≤ N) (hA : ∀ l : ι, IsUndirectedConnectedWeighted (A_intra l))
    (hrow : joinedLaplacianQuotient N lam C_inter *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0)
    (hQsymm : (joinedLaplacianQuotient N lam C_inter).IsSymm) :
    IsTransverselyStable (joinedLaplacianMatrix lam A_intra C_inter) ↔
      IsTransverselyStable (joinedLaplacianQuotient N lam C_inter) := by
  rw [isTransverselyStable_joinedLaplacianMatrix_iff hN hA hrow]
  refine ⟨And.left, fun hQ ↦ ⟨hQ, fun l z hz hzne ↦ ?_⟩⟩
  have hlam_nonneg : 0 ≤ lam l := by
    have hdiag := neg_diag_nonneg_of_isTransverselyStable hQsymm hQ l
    simpa [joinedLaplacianQuotient_apply_same] using hdiag
  have hz_pos := ((hA l).complexSpectrum_outLaplacian_pos_of_ne_zero hz hzne).2
  linarith

end FiniteLayers

end JoinedLaplacian

/-! ### 4. Cubic Negative-Roots Criterion and Concrete `Fin 3 × Fin 3` Witness -/

section CubicCriterionAndWitness

/-- **Sign-change root factorization for monic real cubics**: if `p : ℝ[X]` is monic of degree `3`
and alternates strictly in sign across `a < b < c < d ≤ 0` (`p(a) < 0 < p(b)`, `p(c) < 0 < p(d)`),
then `p` factors as `(X - C r₁) * (X - C r₂) * (X - C r₃)` with three distinct strictly negative
real roots `r₁ < r₂ < r₃ < 0`. -/
theorem exists_eq_mul_X_sub_C_of_monic_natDegree_three_sign_changes {p : ℝ[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = 3) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 0)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) (hc : p.eval c < 0) (hd_val : 0 < p.eval d) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < 0 ∧
      p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
  have hcont : Continuous fun x : ℝ ↦ p.eval x := p.continuous
  obtain ⟨r₁, ⟨_, hr₁b⟩, hr₁_eval⟩ := intermediate_value_Ioo hab.le hcont.continuousOn ⟨ha, hb⟩
  have hcont_neg : Continuous fun x : ℝ ↦ -p.eval x := hcont.neg
  obtain ⟨r₂, ⟨hbr₂, hr₂c⟩, hr₂_neg⟩ := intermediate_value_Ioo hbc.le hcont_neg.continuousOn
    ⟨neg_lt_zero.mpr hb, neg_pos.mpr hc⟩
  have hr₂_eval : p.eval r₂ = 0 := neg_eq_zero.mp hr₂_neg
  obtain ⟨r₃, ⟨hcr₃, hr₃d⟩, hr₃_eval⟩ :=
    intermediate_value_Ioo hcd.le hcont.continuousOn ⟨hc, hd_val⟩
  dsimp only at hr₁_eval hr₃_eval
  have hr₁₂ : r₁ < r₂ := hr₁b.trans hbr₂
  have hr₂₃ : r₂ < r₃ := hr₂c.trans hcr₃
  have hr₃0 : r₃ < 0 := hr₃d.trans_le hd
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁_eval
  have hq₁_r₂ : q₁.eval r₂ = 0 := by
    have hev := congrArg (Polynomial.eval r₂) hq₁
    rw [hr₂_eval, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hr₁₂.ne')
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁_r₂
  have hq₂_r₃ : q₂.eval r₃ = 0 := by
    have hev := congrArg (Polynomial.eval r₃)
      (hq₁.trans (congrArg ((Polynomial.X - Polynomial.C r₁) * ·) hq₂))
    rw [hr₃_eval, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hev
    have hne1 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr (hr₁₂.trans hr₂₃).ne'
    have hne2 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr hr₂₃.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left hne1)).resolve_left hne2
  obtain ⟨q₃, hq₃⟩ := Polynomial.dvd_iff_isRoot.mpr hq₂_r₃
  have hp_fac : p = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃) * q₃ := by
    rw [hq₁, hq₂, hq₃]; ring
  have hprod_monic : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)).Monic :=
    ((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).mul
      (Polynomial.monic_X_sub_C r₃)
  have hprod_deg : ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)).natDegree = 3 := by
    rw [((Polynomial.monic_X_sub_C r₁).mul (Polynomial.monic_X_sub_C r₂)).natDegree_mul
        (Polynomial.monic_X_sub_C r₃),
      (Polynomial.monic_X_sub_C r₁).natDegree_mul (Polynomial.monic_X_sub_C r₂),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hq₃_ne : q₃ ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [hp_fac, h0, mul_zero])
  have hq₃_deg : q₃.natDegree = 0 := by
    have hnd := congrArg Polynomial.natDegree hp_fac
    rw [hdeg, Polynomial.natDegree_mul hprod_monic.ne_zero hq₃_ne, hprod_deg] at hnd
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq₃_deg] at hp_fac
  have hc₀ : q₃.coeff 0 = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hp_fac
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff,
      Polynomial.leadingCoeff_C, one_mul] at hlc
    exact hlc.symm
  rw [hc₀, map_one, mul_one] at hp_fac
  exact ⟨r₁, r₂, r₃, hr₁₂, hr₂₃, hr₃0, hp_fac⟩

/-- **Cubic sign-change transverse stability criterion**: if `J.charpoly = Polynomial.X * p` with
`p` monic of degree `3` alternating in sign across `a < b < c < d ≤ 0`, then `J` is transversely
linearly stable. -/
theorem isTransverselyStable_of_charpoly_eq_X_mul_cubic {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} {p : ℝ[X]} (hcp : J.charpoly = Polynomial.X * p)
    (hmonic : p.Monic) (hdeg : p.natDegree = 3) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 0)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) (hc : p.eval c < 0) (hd_val : 0 < p.eval d) :
    IsTransverselyStable J := by
  obtain ⟨r₁, r₂, r₃, hr₁₂, hr₂₃, hr₃0, hp_eq⟩ :=
    exists_eq_mul_X_sub_C_of_monic_natDegree_three_sign_changes
      hmonic hdeg hab hbc hcd hd ha hb hc hd_val
  have hr₁0 : r₁ < 0 := (hr₁₂.trans hr₂₃).trans hr₃0
  have hr₂0 : r₂ < 0 := hr₂₃.trans hr₃0
  have hp0_ne : p.eval 0 ≠ 0 := by
    rw [hp_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr₁0.ne) (neg_ne_zero.mpr hr₂0.ne))
      (neg_ne_zero.mpr hr₃0.ne)
  have hX_mult : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
  rw [isTransverselyStable_iff]
  refine ⟨?_, fun z hz hzne ↦ ?_⟩
  · rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hmonic.ne_zero),
      hX_mult, Polynomial.rootMultiplicity_eq_zero hp0_ne]
  · rw [mem_complexSpectrum_iff, hcp, hp_eq] at hz
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      RCLike.algebraMap_eq_ofReal, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | ((rfl | rfl) | rfl)
    · exact absurd rfl hzne
    · simpa using hr₁0
    · simpa using hr₂0
    · simpa using hr₃0

/-- Four-dimensional specialization of `isTransverselyStable_of_charpoly_eq_X_mul_cubic` on
`Fin 4`, inferring `p.Monic` and `p.natDegree = 3` automatically from `J.charpoly = X * p`. -/
theorem isTransverselyStable_fin4_of_charpoly_eq_X_mul {J : Matrix (Fin 4) (Fin 4) ℝ} {p : ℝ[X]}
    (hcp : J.charpoly = Polynomial.X * p) {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 0)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) (hc : p.eval c < 0) (hd_val : 0 < p.eval d) :
    IsTransverselyStable J := by
  have hp_ne : p ≠ 0 := fun h0 ↦ J.charpoly_monic.ne_zero (by rw [hcp, h0, mul_zero])
  have hmonic : p.Monic := by
    rw [Polynomial.Monic]
    calc
      p.leadingCoeff = Polynomial.X.leadingCoeff * p.leadingCoeff := by
        rw [(Polynomial.monic_X (R := ℝ)).leadingCoeff, one_mul]
      _ = (Polynomial.X * p).leadingCoeff := (Polynomial.leadingCoeff_mul _ _).symm
      _ = J.charpoly.leadingCoeff := by rw [hcp]
      _ = 1 := J.charpoly_monic.leadingCoeff
  have hdeg : p.natDegree = 3 := by
    have hnd := congrArg Polynomial.natDegree hcp
    rw [J.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hp_ne, Polynomial.natDegree_X] at hnd
    omega
  exact isTransverselyStable_of_charpoly_eq_X_mul_cubic hcp hmonic hdeg hab hbc hcd hd ha hb hc
    hd_val

/-- The complete loopless undirected `3`-cycle `Matrix.undirectedCycle3` satisfies
`IsUndirectedConnectedWeighted`. -/
theorem isUndirectedConnectedWeighted_undirectedCycle3 :
    IsUndirectedConnectedWeighted undirectedCycle3 := by
  have hsymm : undirectedCycle3.IsSymm := by
    ext i j; simp [transpose_apply, undirectedCycle3_apply, ne_comm]
  refine ⟨hsymm, fun i j hij ↦ by simp [undirectedCycle3_apply, hij], ⟨fun i j ↦ ?_⟩⟩
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · refine SimpleGraph.Adj.reachable ?_
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hij]

/-- Non-degenerate `Fin 3 × Fin 3` multilayer witness verifying `IsUndirectedConnectedWeighted`,
`complexSpectrum_joinedLaplacianMatrix`, and
`isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm` with distinct nonzero intra-layer
(`-12`) and quotient (`-9`) eigenvalues. -/
theorem joinedLaplacianMatrix_threeByThree_witness :
    let A_intra : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ (2 : ℝ) • undirectedCycle3
    let C_inter : Matrix (Fin 3) (Fin 3) ℝ := undirectedCycle3
    let lam : Fin 3 → ℝ := fun _ ↦ 6
    (∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l)) ∧
      IsTransverselyStable (joinedLaplacianQuotient 3 lam C_inter) ∧
      IsTransverselyStable (joinedLaplacianMatrix lam A_intra C_inter) ∧
      complexSpectrum (joinedLaplacianMatrix lam A_intra C_inter) = {0, -9, -12} := by
  intro A_intra C_inter lam
  have hC : IsUndirectedConnectedWeighted undirectedCycle3 :=
    isUndirectedConnectedWeighted_undirectedCycle3
  have hA : ∀ l : Fin 3, IsUndirectedConnectedWeighted (A_intra l) := by
    intro _
    refine ⟨hC.isSymm.smul 2, fun i j hij ↦ ?_, ⟨fun i j ↦ ?_⟩⟩
    · simp [A_intra, hij]
    · by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      · refine SimpleGraph.Adj.reachable ?_
        simp [A_intra, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hij]
  have hQ_eq :
      joinedLaplacianQuotient 3 lam C_inter = -((3 : ℝ) • undirectedCycle3.outLaplacian) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hw : undirectedCycle3.outWeight i = 2 := by
        rw [outWeight_def, Fin.sum_univ_three]
        fin_cases i <;> norm_num [undirectedCycle3_apply]
      simp [lam, hw]; norm_num
    · simp [C_inter, hij]
  have hQ_stab : IsTransverselyStable (joinedLaplacianQuotient 3 lam C_inter) := by
    rw [hQ_eq]
    exact hC.isTransverselyStable_neg_smul_outLaplacian (by norm_num)
  have hQ_row : joinedLaplacianQuotient 3 lam C_inter *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
    rw [hQ_eq, neg_mulVec, smul_mulVec, outLaplacian_mulVec_const, smul_zero, neg_zero]
  have hQ_symm : (joinedLaplacianQuotient 3 lam C_inter).IsSymm := by
    rw [hQ_eq]
    exact (hC.isSymm_outLaplacian.smul 3).neg
  have hM_stab : IsTransverselyStable (joinedLaplacianMatrix lam A_intra C_inter) :=
    (isTransverselyStable_joinedLaplacianMatrix_iff_of_isSymm (by omega) hA hQ_row hQ_symm).mpr
      hQ_stab
  have hL_eq : undirectedCycle3.outLaplacian =
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - onesSubOne (Fin 3) ℝ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hw : undirectedCycle3.outWeight i = 2 := by
        rw [outWeight_def, Fin.sum_univ_three]
        fin_cases i <;> norm_num [undirectedCycle3_apply]
      simp [hw]
    · simp [hij]
  have hA_spec : ∀ l : Fin 3, complexSpectrum (A_intra l).outLaplacian = {0, 6} := by
    intro l
    have hA_cp : (A_intra l).outLaplacian.charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C 6) ^ 2 := by
      have hsmul : (A_intra l).outLaplacian =
          (-2 : ℝ) • onesSubOne (Fin 3) ℝ - Matrix.scalar (Fin 3) (-4 : ℝ) := by
        have h2 : (A_intra l).outLaplacian = (2 : ℝ) • undirectedCycle3.outLaplacian := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [A_intra, outWeight_def, Finset.mul_sum]
          · simp [A_intra, hij]
        rw [h2, hL_eq]
        ext i j; by_cases hij : i = j <;> simp [hij]; ring
      rw [hsmul, Matrix.charpoly_sub_scalar, charpoly_smul_onesSubOne_fin3 (-2)]
      norm_num
      simp only [map_ofNat]
      ring
    ext z
    rw [mem_complexSpectrum_iff, hA_cp]
    simp [RCLike.algebraMap_eq_ofReal, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hQ_spec : complexSpectrum (joinedLaplacianQuotient 3 lam C_inter) = {0, -9} := by
    have hQ_cp : (joinedLaplacianQuotient 3 lam C_inter).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (-9)) ^ 2 := by
      have hsmul : joinedLaplacianQuotient 3 lam C_inter =
          (3 : ℝ) • onesSubOne (Fin 3) ℝ - Matrix.scalar (Fin 3) (6 : ℝ) := by
        rw [hQ_eq, hL_eq]
        ext i j; by_cases hij : i = j <;> simp [hij]; ring
      rw [hsmul, Matrix.charpoly_sub_scalar, charpoly_smul_onesSubOne_fin3 3]
      norm_num
      simp only [map_ofNat]
      ring
    ext z
    rw [mem_complexSpectrum_iff, hQ_cp]
    simp [RCLike.algebraMap_eq_ofReal, add_eq_zero_iff_eq_neg, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  refine ⟨hA, hQ_stab, hM_stab, ?_⟩
  rw [complexSpectrum_joinedLaplacianMatrix (by omega) lam hA C_inter, hQ_spec]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, hA_spec, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_singleton_iff, lam]
  constructor
  · rintro (⟨_, w, ⟨(rfl | rfl), hw0⟩, rfl⟩ | (rfl | rfl))
    · exact absurd rfl hw0
    · right; right; norm_num
    · left; rfl
    · right; left; rfl
  · rintro (rfl | rfl | rfl)
    · right; left; rfl
    · right; right; rfl
    · left; exact ⟨0, 6, ⟨Or.inr rfl, by norm_num⟩, by norm_num⟩

end CubicCriterionAndWitness

end Papers.arxiv_2209_05970
