/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Van Loan–Pitsianis Rearrangement and Structure-Preserving Nearest Kronecker Product

Formalization of Section 4.1 (Part 1) of Voet, Sande, and Buffa (`arXiv:2212.03614v1`):
- The Van Loan–Pitsianis rearrangement linear equivalence `nkpRearrange` (and flattened `Fin`
  counterpart `nkpRearrangeFin` with column-stacking `nkpVec`), proving
  `\mathcal{R}(B \otimes C) = \mathrm{vec}(B)\mathrm{vec}(C)^T`, exact Frobenius inner-product and
  norm preservation `\|\mathcal{R}(A)\|_F = \|A\|_F`, and equivalence between Kronecker rank at
  most `r` and matrix rank `\mathrm{rank}(\mathcal{R}(A)) \leq r`.
- Direct proofs under standard Lean axioms of Van Loan and Pitsianis (1993, Theorems 5.1, 5.3, and
  5.8), summarized in Theorem `exists_banded_nonneg_posDef_nearestKronecker`: if `M` is
  block-banded, entrywise nonnegative, and symmetric positive definite, there exist banded,
  entrywise nonnegative, symmetric positive-definite factor matrices `B` and `C` minimizing
  `\phi_M(B, C) = \|M - B \otimes C\|_F`.

## Main declarations

- **Rearrangement, Frobenius isometry, and Kronecker rank**:
  `Papers.arxiv_2212_03614.nkpRearrange`,
  `Papers.arxiv_2212_03614.nkpVec`,
  `Papers.arxiv_2212_03614.nkpRearrangeFin`,
  `Papers.arxiv_2212_03614.nkpRearrange_kronecker`,
  `Papers.arxiv_2212_03614.nkpRearrangeFin_kronecker`,
  `Papers.arxiv_2212_03614.frobenius_inner_nkpRearrange`,
  `Papers.arxiv_2212_03614.frobenius_norm_nkpRearrange`,
  `Papers.arxiv_2212_03614.nkpObjective`,
  `Papers.arxiv_2212_03614.nkpObjective_eq_frobenius_nkpRearrange`,
  `Papers.arxiv_2212_03614.HasKroneckerRankLe`,
  `Papers.arxiv_2212_03614.rank_nkpRearrange_le_iff_hasKroneckerRankLe`.
- **Structure-preserving nearest Kronecker product (Van Loan–Pitsianis Theorems 5.1, 5.3, 5.8)**:
  `Papers.arxiv_2212_03614.IsNearestKroneckerPair`,
  `Papers.arxiv_2212_03614.IsBlockBanded`,
  `Papers.arxiv_2212_03614.unit_maximizer_posDef_up_to_sign`,
  `Papers.arxiv_2212_03614.isBanded_of_isNearestKroneckerPair`,
  `Papers.arxiv_2212_03614.exists_posDef_nearestKronecker`,
  `Papers.arxiv_2212_03614.exists_banded_nonneg_posDef_nearestKronecker`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Section 4.1:
- Rearrangement `\mathcal{R}`, Kronecker rank, Frobenius norm isometry: `nkpRearrange`,
  `nkpRearrange_kronecker`, `frobenius_norm_nkpRearrange`,
  `rank_nkpRearrange_le_iff_hasKroneckerRankLe`.
- Van Loan–Pitsianis (1993, Theorems 5.1, 5.3, 5.8): `unit_maximizer_posDef_up_to_sign`,
  `isBanded_of_isNearestKroneckerPair`, `exists_posDef_nearestKronecker`,
  `exists_banded_nonneg_posDef_nearestKronecker`.
-/

public section

namespace Papers.arxiv_2212_03614

open Matrix
open scoped Kronecker InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Van Loan–Pitsianis Rearrangement, Frobenius Isometry, and Kronecker Rank -/

section Rearrangement

/-- The Van Loan–Pitsianis rearrangement linear equivalence `\mathcal{R}` mapping a block-indexed
matrix `A : Matrix (l₁ × l₂) (r₁ × r₂) R` to `Matrix (r₁ × l₁) (r₂ × l₂) R` so that
`\mathcal{R}(B \otimes C) = \mathrm{vec}(B)\mathrm{vec}(C)^T` under `Matrix.vec`
(`B.vec (j, i) = B i j`). -/
def nkpRearrange (R l₁ l₂ r₁ r₂ : Type*) [Semiring R] :
    Matrix (l₁ × l₂) (r₁ × r₂) R ≃ₗ[R] Matrix (r₁ × l₁) (r₂ × l₂) R where
  toFun A := Matrix.of fun p q ↦ A (p.2, q.2) (p.1, q.1)
  invFun M := Matrix.of fun p q ↦ M (q.1, p.1) (q.2, p.2)
  map_add' A₁ A₂ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
  map_smul' c A := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
  left_inv A := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
  right_inv M := by ext ⟨_, _⟩ ⟨_, _⟩; rfl

/-- Definitional evaluation of `nkpRearrange`. -/
@[simp, grind =]
theorem nkpRearrange_apply {R l₁ l₂ r₁ r₂ : Type*} [Semiring R]
    (A : Matrix (l₁ × l₂) (r₁ × r₂) R) (p : r₁ × l₁) (q : r₂ × l₂) :
    nkpRearrange R l₁ l₂ r₁ r₂ A p q = A (p.2, q.2) (p.1, q.1) := by rfl

/-- Definitional evaluation of `(nkpRearrange ...).symm`. -/
@[simp, grind =]
theorem nkpRearrange_symm_apply {R l₁ l₂ r₁ r₂ : Type*} [Semiring R]
    (M : Matrix (r₁ × l₁) (r₂ × l₂) R) (p : l₁ × l₂) (q : r₁ × r₂) :
    (nkpRearrange R l₁ l₂ r₁ r₂).symm M p q = M (q.1, p.1) (q.2, p.2) := by rfl

/-- Fundamental Kronecker-to-rank-1 identity
`\mathcal{R}(B \otimes C) = \mathrm{vec}(B)\mathrm{vec}(C)^T`. -/
@[simp]
theorem nkpRearrange_kronecker {R l₁ l₂ r₁ r₂ : Type*} [CommSemiring R]
    (B : Matrix l₁ r₁ R) (C : Matrix l₂ r₂ R) :
    nkpRearrange R l₁ l₂ r₁ r₂ (B ⊗ₖ C) = Matrix.vecMulVec B.vec C.vec := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rfl

/-- Inverse rearrangement maps `\mathrm{vec}(B)\mathrm{vec}(C)^T` back to `B \otimes C`. -/
@[simp]
theorem nkpRearrange_symm_vecMulVec {R l₁ l₂ r₁ r₂ : Type*} [CommSemiring R]
    (b : r₁ × l₁ → R) (c : r₂ × l₂ → R) :
    (nkpRearrange R l₁ l₂ r₁ r₂).symm (Matrix.vecMulVec b c) =
      (Matrix.vecLinearEquiv R l₁ r₁).symm b ⊗ₖ (Matrix.vecLinearEquiv R l₂ r₂).symm c := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.vecMulVec_apply]

/-- Flattened column-major vectorization `Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (n * m) → R)` via
`finProdFinEquiv`. -/
def nkpVec (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (n * m) → R) :=
  (Matrix.vecLinearEquiv R (Fin m) (Fin n)).trans
    (LinearEquiv.funCongrLeft R R finProdFinEquiv.symm)

/-- Evaluation of `nkpVec` at `finProdFinEquiv (j, i)`. -/
@[simp]
theorem nkpVec_finProdFinEquiv {R : Type*} [Semiring R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) (j : Fin n) (i : Fin m) :
    nkpVec R m n B (finProdFinEquiv (j, i)) = B i j := by
  simp [nkpVec]

/-- Flattened Van Loan–Pitsianis rearrangement
`\mathcal{R} : \mathbb{R}^{(n_1 n_2) \times (n_1 n_2)} \to \mathbb{R}^{n_1^2 \times n_2^2}`
on flattened finite indices `Fin (n₁ * n₂)` and `Fin (n₁ * n₁)` × `Fin (n₂ * n₂)`. -/
def nkpRearrangeFin (R : Type*) [Semiring R] (n₁ n₂ : ℕ) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) R ≃ₗ[R] Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) R :=
  ((Matrix.reindexLinearEquiv R R finProdFinEquiv.symm finProdFinEquiv.symm).trans
    (nkpRearrange R (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂))).trans
    (Matrix.reindexLinearEquiv R R finProdFinEquiv finProdFinEquiv)

/-- Flattened Kronecker-to-outer-product identity
`\mathcal{R}(B \otimes C) = \mathrm{vec}(B)\mathrm{vec}(C)^T`. -/
theorem nkpRearrangeFin_kronecker {R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    (B : Matrix (Fin n₁) (Fin n₁) R) (C : Matrix (Fin n₂) (Fin n₂) R) :
    nkpRearrangeFin R n₁ n₂ ((B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv) =
      Matrix.vecMulVec (nkpVec R n₁ n₁ B) (nkpVec R n₂ n₂ C) := by
  ext p q
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨l, k⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp [nkpRearrangeFin, nkpVec, Matrix.vecMulVec_apply]

/-- Exact preservation of the real Frobenius inner product under `nkpRearrange`. -/
theorem frobenius_inner_nkpRearrange {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (A₁ A₂ : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) :
    ⟪nkpRearrange ℝ l₁ l₂ r₁ r₂ A₁, nkpRearrange ℝ l₁ l₂ r₁ r₂ A₂⟫_ℝ = ⟪A₁, A₂⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, nkpRearrange_apply]
  let e : ((r₁ × l₁) × (r₂ × l₂)) ≃ ((l₁ × l₂) × (r₁ × r₂)) :=
    { toFun := fun x ↦ ((x.1.2, x.2.2), (x.1.1, x.2.1))
      invFun := fun y ↦ ((y.2.1, y.1.1), (y.2.2, y.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact e.sum_comp fun y ↦ A₁ y.1 y.2 * A₂ y.1 y.2

/-- Exact preservation of the Frobenius norm `\|\mathcal{R}(A)\|_F = \|A\|_F`. -/
theorem frobenius_norm_nkpRearrange {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (A : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) :
    ‖nkpRearrange ℝ l₁ l₂ r₁ r₂ A‖ = ‖A‖ := by
  have hsq : ‖nkpRearrange ℝ l₁ l₂ r₁ r₂ A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_nkpRearrange]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Nearest Kronecker product objective `\phi_M(B, C) = \|M - B \otimes C\|_F`. -/
noncomputable def nkpObjective {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (B : Matrix l₁ r₁ ℝ) (C : Matrix l₂ r₂ ℝ) : ℝ :=
  ‖M - B ⊗ₖ C‖

/-- Definitional unfolding of `nkpObjective`. -/
theorem nkpObjective_def {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (B : Matrix l₁ r₁ ℝ) (C : Matrix l₂ r₂ ℝ) :
    nkpObjective M B C = ‖M - B ⊗ₖ C‖ := by rfl

/-- Reduction of `\phi_M(B, C)` to rank-1 approximation of `\mathcal{R}(M)`:
`\|M - B \otimes C\|_F = \|\mathcal{R}(M) - \mathrm{vec}(B)\mathrm{vec}(C)^T\|_F`. -/
theorem nkpObjective_eq_frobenius_nkpRearrange {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (B : Matrix l₁ r₁ ℝ) (C : Matrix l₂ r₂ ℝ) :
    nkpObjective M B C =
      ‖nkpRearrange ℝ l₁ l₂ r₁ r₂ M - Matrix.vecMulVec B.vec C.vec‖ := by
  rw [nkpObjective_def, ← frobenius_norm_nkpRearrange, map_sub, nkpRearrange_kronecker]

/-- Predicate asserting that `A` can be expressed as a sum of at most `r` Kronecker products
(Kronecker rank `\leq r`). -/
def HasKroneckerRankLe {R l₁ l₂ r₁ r₂ : Type*} [CommSemiring R]
    (A : Matrix (l₁ × l₂) (r₁ × r₂) R) (r : ℕ) : Prop :=
  ∃ (B : Fin r → Matrix l₁ r₁ R) (C : Fin r → Matrix l₂ r₂ R), A = ∑ k : Fin r, B k ⊗ₖ C k

/-- Definitional unfolding of `HasKroneckerRankLe`. -/
theorem hasKroneckerRankLe_def {R l₁ l₂ r₁ r₂ : Type*} [CommSemiring R]
    (A : Matrix (l₁ × l₂) (r₁ × r₂) R) (r : ℕ) :
    HasKroneckerRankLe A r ↔
      ∃ (B : Fin r → Matrix l₁ r₁ R) (C : Fin r → Matrix l₂ r₂ R),
        A = ∑ k : Fin r, B k ⊗ₖ C k := by
  rfl

private lemma rank_le_iff_exists_sum_vecMulVec {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) (r : ℕ) :
    M.rank ≤ r ↔
      ∃ (u : Fin r → m → ℝ) (v : Fin r → n → ℝ), M = ∑ k : Fin r, vecMulVec (u k) (v k) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  constructor
  · intro hr
    let s := M.rank
    have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = s := rfl
    let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range M.mulVecLin) hfin
    have hmem : ∀ j : n, M.mulVec (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
      fun j ↦ ⟨Pi.single j 1, rfl⟩
    let u₀ : Fin s → m → ℝ := fun k ↦ (b k : m → ℝ)
    let v₀ : Fin s → n → ℝ := fun k j ↦ b.repr ⟨M.mulVec (Pi.single j 1), hmem j⟩ k
    have hM : M = ∑ k : Fin s, vecMulVec (u₀ k) (v₀ k) := by
      ext i j
      have hcol : M.mulVec (Pi.single j 1) = ∑ k : Fin s, v₀ k j • u₀ k := by
        have hrepr := congrArg Subtype.val (b.sum_repr ⟨M.mulVec (Pi.single j 1), hmem j⟩).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hrepr
      have hij : M i j = M.mulVec (Pi.single j 1) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hij, hcol]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
    refine ⟨fun k ↦ if hk : (k : ℕ) < s then u₀ ⟨k, hk⟩ else 0,
      fun k ↦ if hk : (k : ℕ) < s then v₀ ⟨k, hk⟩ else 0, ?_⟩
    rw [hM]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ hne ↦ ⟨k, by
        by_contra hge
        exact hne (by simp [hge])⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun k₁ k₂ _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin s → ℕ) heq))
      (fun k _ hne ↦ ⟨Fin.castLE hr k, Finset.mem_univ _, by simpa [k.isLt] using hne,
        Fin.ext rfl⟩)
      (fun k _ hne ↦ ?_)
    have hk : (k : ℕ) < s := by
      by_contra hge
      exact hne (by simp [hge])
    simp [hk]
  · rintro ⟨u, v, rfl⟩
    let U : Matrix m (Fin r) ℝ := Matrix.of fun i k ↦ u k i
    let V : Matrix (Fin r) n ℝ := Matrix.of fun k j ↦ v k j
    have hUV : (∑ k : Fin r, vecMulVec (u k) (v k)) = U * V := by
      ext i j
      simp [U, V, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hUV]
    have h1 : (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
    have h2 : U.rank ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width U
    rw [Fintype.card_fin] at h2
    exact h1.trans h2

/-- **Kronecker rank theorem**: `\mathrm{rank}(\mathcal{R}(A)) \leq r` if and only if `A` is a sum
of at most `r` Kronecker products. -/
theorem rank_nkpRearrange_le_iff_hasKroneckerRankLe {l₁ l₂ r₁ r₂ : Type*}
    [Finite l₁] [Fintype l₂] [Finite r₁] [Fintype r₂]
    (A : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (r : ℕ) :
    (nkpRearrange ℝ l₁ l₂ r₁ r₂ A).rank ≤ r ↔ HasKroneckerRankLe A r := by
  rw [rank_le_iff_exists_sum_vecMulVec, hasKroneckerRankLe_def]
  constructor
  · rintro ⟨u, v, hM⟩
    refine ⟨fun k ↦ (Matrix.vecLinearEquiv ℝ l₁ r₁).symm (u k),
      fun k ↦ (Matrix.vecLinearEquiv ℝ l₂ r₂).symm (v k), ?_⟩
    apply (nkpRearrange ℝ l₁ l₂ r₁ r₂).injective
    rw [hM, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nkpRearrange_kronecker]
    ext ⟨j, i⟩ ⟨l, m⟩
    simp [Matrix.vecMulVec_apply]
  · rintro ⟨B, C, rfl⟩
    refine ⟨fun k ↦ (B k).vec, fun k ↦ (C k).vec, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ nkpRearrange_kronecker (B k) (C k)

end Rearrangement

/-! ### 2. Structure-Preserving Nearest Kronecker Product (Van Loan–Pitsianis 1993) -/

section StructurePreserving

/-- Predicate asserting that `(B, C)` globally minimizes `\phi_M(B, C) = \|M - B \otimes C\|_F`. -/
def IsNearestKroneckerPair {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (B : Matrix l₁ r₁ ℝ) (C : Matrix l₂ r₂ ℝ) : Prop :=
  ∀ (B' : Matrix l₁ r₁ ℝ) (C' : Matrix l₂ r₂ ℝ), nkpObjective M B C ≤ nkpObjective M B' C'

/-- Definitional unfolding of `IsNearestKroneckerPair`. -/
theorem isNearestKroneckerPair_def {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    (M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ) (B : Matrix l₁ r₁ ℝ) (C : Matrix l₂ r₂ ℝ) :
    IsNearestKroneckerPair M B C ↔
      ∀ (B' : Matrix l₁ r₁ ℝ) (C' : Matrix l₂ r₂ ℝ), nkpObjective M B C ≤ nkpObjective M B' C' := by
  rfl

/-- Block-bandedness predicate on `Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ` with outer block
half-bandwidth `b₁` and inner block half-bandwidth `b₂`. -/
def IsBlockBanded {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) (b₁ b₂ : ℕ) : Prop :=
  ∀ p q : Fin n₁ × Fin n₂,
    (b₁ < Nat.dist (p.1 : ℕ) (q.1 : ℕ) ∨ b₂ < Nat.dist (p.2 : ℕ) (q.2 : ℕ)) → M p q = 0

/-- Definitional unfolding of `IsBlockBanded`. -/
theorem isBlockBanded_def {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) (b₁ b₂ : ℕ) :
    IsBlockBanded M b₁ b₂ ↔ ∀ p q : Fin n₁ × Fin n₂,
      (b₁ < Nat.dist (p.1 : ℕ) (q.1 : ℕ) ∨ b₂ < Nat.dist (p.2 : ℕ) (q.2 : ℕ)) → M p q = 0 := by
  rfl

/-- Stationary projection equations for any nonzero nearest Kronecker pair `(B, C)`:
`B = kroneckerLeftProj C M` and `C = kroneckerRightProj B M`. -/
theorem isNearestKroneckerPair_proj_eq {l₁ l₂ r₁ r₂ : Type*}
    [Fintype l₁] [Fintype l₂] [Fintype r₁] [Fintype r₂]
    {M : Matrix (l₁ × l₂) (r₁ × r₂) ℝ} {B : Matrix l₁ r₁ ℝ} {C : Matrix l₂ r₂ ℝ}
    (hmin : IsNearestKroneckerPair M B C) (hB : B ≠ 0) (hC : C ≠ 0) :
    B = Matrix.kroneckerLeftProj C M ∧ C = Matrix.kroneckerRightProj B M := by
  have hsq : ∀ B' C', ‖M - B ⊗ₖ C‖ ^ 2 ≤ ‖M - B' ⊗ₖ C'‖ ^ 2 := fun B' C' ↦
    pow_le_pow_left₀ (norm_nonneg _) (hmin B' C') 2
  exact ⟨(Matrix.kroneckerLeftProj_isMin_iff hC M B).mp fun B' ↦ hsq B' C,
    (Matrix.kroneckerRightProj_isMin_iff hB M C).mp fun C' ↦ hsq B C'⟩

/-- **Van Loan–Pitsianis (1993, Theorem 5.1)**: for any nonzero nearest Kronecker pair `(B, C)` of a
block-banded matrix `M` with half-bandwidths `(b₁, b₂)`, `B` has bandwidth `(b₁, b₁)` and `C` has
bandwidth `(b₂, b₂)`. -/
theorem isBanded_of_isNearestKroneckerPair {n₁ n₂ b₁ b₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    {B : Matrix (Fin n₁) (Fin n₁) ℝ} {C : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hband : IsBlockBanded M b₁ b₂) (hmin : IsNearestKroneckerPair M B C)
    (hB : B ≠ 0) (hC : C ≠ 0) :
    B.IsBanded b₁ b₁ ∧ C.IsBanded b₂ b₂ := by
  obtain ⟨hBproj, hCproj⟩ := isNearestKroneckerPair_proj_eq hmin hB hC
  rw [Matrix.isBanded_self_iff_natDist, Matrix.isBanded_self_iff_natDist]
  constructor
  · intro i j hij
    rw [hBproj, Matrix.kroneckerLeftProj_def, Matrix.smul_apply, Matrix.kroneckerLeftContract_apply]
    simp only [smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_)
    rw [hband (i, k) (j, l) (Or.inl hij), mul_zero]
  · intro k l hkl
    rw [hCproj, Matrix.kroneckerRightProj_def, Matrix.smul_apply,
      Matrix.kroneckerRightContract_apply]
    simp only [smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [hband (i, k) (j, l) (Or.inr hkl), mul_zero]

private lemma frobenius_inner_kronecker_eq_sum_svd {n₁ n₂ r₁ r₂ : ℕ}
    (M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)
    {B : Matrix (Fin n₁) (Fin n₁) ℝ} {C : Matrix (Fin n₂) (Fin n₂) ℝ}
    {DB : CompactSVD n₁ n₁ r₁} {DC : CompactSVD n₂ n₂ r₂}
    (hDB : DB.IsCompactSVD B) (hDC : DC.IsCompactSVD C) :
    ⟪M, B ⊗ₖ C⟫_ℝ =
      ∑ k : Fin r₁, ∑ l : Fin r₂, DB.s k * DC.s l *
        ((fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k * DC.U p.2 l) ⬝ᵥ
          M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ DB.V q.1 k * DC.V q.2 l)) := by
  have hB := hDB.eq_sum_smul_vecMulVec
  have hC := hDC.eq_sum_smul_vecMulVec
  rw [hB, hC, Matrix.frobenius_real_inner_eq_sum_mul]
  have hentry : ∀ p q : Fin n₁ × Fin n₂,
      ((∑ k : Fin r₁, DB.s k • Matrix.vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.V j k)) ⊗ₖ
        (∑ l : Fin r₂, DC.s l • Matrix.vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.V j l))) p q =
      (∑ k : Fin r₁, DB.s k * (DB.U p.1 k * DB.V q.1 k)) *
        (∑ l : Fin r₂, DC.s l * (DC.U p.2 l * DC.V q.2 l)) := by
    intro p q
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  simp_rw [hentry, dotProduct, Matrix.mulVec]
  calc ∑ p : Fin n₁ × Fin n₂, ∑ q : Fin n₁ × Fin n₂,
        M p q * ((∑ k : Fin r₁, DB.s k * (DB.U p.1 k * DB.V q.1 k)) *
          (∑ l : Fin r₂, DC.s l * (DC.U p.2 l * DC.V q.2 l)))
      = ∑ p : Fin n₁ × Fin n₂, ∑ q : Fin n₁ × Fin n₂, ∑ k : Fin r₁, ∑ l : Fin r₂,
          DB.s k * DC.s l * (DB.U p.1 k * DC.U p.2 l * (M p q * (DB.V q.1 k * DC.V q.2 l))) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : Fin r₁, ∑ l : Fin r₂, DB.s k * DC.s l *
          ∑ p : Fin n₁ × Fin n₂, DB.U p.1 k * DC.U p.2 l *
            ∑ q : Fin n₁ × Fin n₂, M p q * (DB.V q.1 k * DC.V q.2 l) := by
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]

private lemma posDef_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ M *ᵥ x := by
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx

private lemma posDef_bilinear_le_avg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y ≤ (x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y) / 2 ∧
      (x ⬝ᵥ M *ᵥ y = (x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y) / 2 ↔ x = y) := by
  have hsym : y ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ y := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      hM.isHermitian.isSymm.eq]
  have hexp : (x - y) ⬝ᵥ M *ᵥ (x - y) = x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y - 2 * (x ⬝ᵥ M *ᵥ y) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]
    ring
  have hnn : 0 ≤ (x - y) ⬝ᵥ M *ᵥ (x - y) := by
    by_cases hxy : x - y = 0
    · simp [hxy]
    · exact (posDef_dotProduct_mulVec_pos hM hxy).le
  constructor
  · linarith
  · constructor
    · intro heq
      have hz : (x - y) ⬝ᵥ M *ᵥ (x - y) = 0 := by linarith
      by_contra hne
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hne
      exact (posDef_dotProduct_mulVec_pos hM hxy).ne' hz
    · rintro rfl
      ring

private lemma frobenius_real_inner_smul_right {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (r : ℝ) (U V : Matrix m₁ m₂ ℝ) : ⟪U, r • V⟫_ℝ = r * ⟪U, V⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Van Loan & Pitsianis (1993, Theorem 5.8) sign-orientation principle**: if `M` is symmetric
positive definite on `Fin n₁ × Fin n₂` (`0 < n₁, 0 < n₂`) and unit-Frobenius-norm matrices
`B_u, C_u` attain the maximum `\langle M, B_u \otimes C_u \rangle_F = \sigma_1 > 0` over all pairs
with `\|X\|_F \le 1` and `\|Y\|_F \le 1`, then there exists `\varepsilon \in \{1, -1\}` such that
both `\varepsilon B_u` and `\varepsilon C_u` are symmetric positive definite. -/
theorem unit_maximizer_posDef_up_to_sign {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    {σ₁ : ℝ} (hσ₁_pos : 0 < σ₁)
    (hmax : ∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ⟪M, X ⊗ₖ Y⟫_ℝ ≤ σ₁)
    {B_u : Matrix (Fin n₁) (Fin n₁) ℝ} {C_u : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hBu_norm : ‖B_u‖ = 1) (hCu_norm : ‖C_u‖ = 1) (hatt : ⟪M, B_u ⊗ₖ C_u⟫_ℝ = σ₁) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (ε • B_u).PosDef ∧ (ε • C_u).PosDef := by
  let DB := Matrix.canonicalThinSVD B_u
  let DC := Matrix.canonicalThinSVD C_u
  have hDB := (Matrix.isOrderedThinSVD_canonicalThinSVD B_u).1
  have hDC := (Matrix.isOrderedThinSVD_canonicalThinSVD C_u).1
  have hDB_sq : ∑ k : Fin (min n₁ n₁), DB.s k ^ 2 = 1 := by
    rw [hDB.sum_sq_eq_sum_sq_entries]
    have h1 : ‖B_u‖ ^ 2 = 1 := by rw [hBu_norm]; norm_num
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul] at h1
    simpa only [sq] using h1
  have hDC_sq : ∑ l : Fin (min n₂ n₂), DC.s l ^ 2 = 1 := by
    rw [hDC.sum_sq_eq_sum_sq_entries]
    have h1 : ‖C_u‖ ^ 2 = 1 := by rw [hCu_norm]; norm_num
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul] at h1
    simpa only [sq] using h1
  let B_L : Matrix (Fin n₁) (Fin n₁) ℝ :=
    ∑ k : Fin (min n₁ n₁), DB.s k • Matrix.vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.U j k)
  let B_R : Matrix (Fin n₁) (Fin n₁) ℝ :=
    ∑ k : Fin (min n₁ n₁), DB.s k • Matrix.vecMulVec (fun i ↦ DB.V i k) (fun j ↦ DB.V j k)
  let C_L : Matrix (Fin n₂) (Fin n₂) ℝ :=
    ∑ l : Fin (min n₂ n₂), DC.s l • Matrix.vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.U j l)
  let C_R : Matrix (Fin n₂) (Fin n₂) ℝ :=
    ∑ l : Fin (min n₂ n₂), DC.s l • Matrix.vecMulVec (fun i ↦ DC.V i l) (fun j ↦ DC.V j l)
  have hDBL : (⟨DB.U, DB.s, DB.U⟩ : CompactSVD n₁ n₁ (min n₁ n₁)).IsCompactSVD B_L :=
    ⟨hDB.1, hDB.1, hDB.2.2.1,
      (CompactSVD.eval_eq_sum_vecMulVec ⟨DB.U, DB.s, DB.U⟩).symm⟩
  have hDBR : (⟨DB.V, DB.s, DB.V⟩ : CompactSVD n₁ n₁ (min n₁ n₁)).IsCompactSVD B_R :=
    ⟨hDB.2.1, hDB.2.1, hDB.2.2.1,
      (CompactSVD.eval_eq_sum_vecMulVec ⟨DB.V, DB.s, DB.V⟩).symm⟩
  have hDCL : (⟨DC.U, DC.s, DC.U⟩ : CompactSVD n₂ n₂ (min n₂ n₂)).IsCompactSVD C_L :=
    ⟨hDC.1, hDC.1, hDC.2.2.1,
      (CompactSVD.eval_eq_sum_vecMulVec ⟨DC.U, DC.s, DC.U⟩).symm⟩
  have hDCR : (⟨DC.V, DC.s, DC.V⟩ : CompactSVD n₂ n₂ (min n₂ n₂)).IsCompactSVD C_R :=
    ⟨hDC.2.1, hDC.2.1, hDC.2.2.1,
      (CompactSVD.eval_eq_sum_vecMulVec ⟨DC.V, DC.s, DC.V⟩).symm⟩
  have norm_le_one_of_svd : ∀ {m r : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {DX : CompactSVD m m r},
      DX.IsCompactSVD X → (∑ k, DX.s k ^ 2 = 1) → ‖X‖ ≤ 1 := by
    intro m r X DX hDX hsq
    have hXsq : ‖X‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simpa only [sq] using (hDX.sum_sq_eq_sum_sq_entries.symm.trans hsq)
    exact ((sq_eq_one_iff.mp hXsq).resolve_right fun hneg ↦ by linarith [norm_nonneg X]).le
  have hBL_le : ‖B_L‖ ≤ 1 := norm_le_one_of_svd hDBL hDB_sq
  have hBR_le : ‖B_R‖ ≤ 1 := norm_le_one_of_svd hDBR hDB_sq
  have hCL_le : ‖C_L‖ ≤ 1 := norm_le_one_of_svd hDCL hDC_sq
  have hCR_le : ‖C_R‖ ≤ 1 := norm_le_one_of_svd hDCR hDC_sq
  have h_upper_L : ⟪M, B_L ⊗ₖ C_L⟫_ℝ ≤ σ₁ := hmax B_L C_L hBL_le hCL_le
  have h_upper_R : ⟪M, B_R ⊗ₖ C_R⟫_ℝ ≤ σ₁ := hmax B_R C_R hBR_le hCR_le
  have h_sum_BuCu := frobenius_inner_kronecker_eq_sum_svd M hDB hDC
  have h_sum_LL := frobenius_inner_kronecker_eq_sum_svd M hDBL hDCL
  have h_sum_RR := frobenius_inner_kronecker_eq_sum_svd M hDBR hDCR
  let x_vec := fun (k : Fin (min n₁ n₁)) (l : Fin (min n₂ n₂)) (p : Fin n₁ × Fin n₂) ↦
    DB.U p.1 k * DC.U p.2 l
  let y_vec := fun (k : Fin (min n₁ n₁)) (l : Fin (min n₂ n₂)) (q : Fin n₁ × Fin n₂) ↦
    DB.V q.1 k * DC.V q.2 l
  have hterm_le : ∀ k l, DB.s k * DC.s l * (x_vec k l ⬝ᵥ M *ᵥ y_vec k l) ≤
      DB.s k * DC.s l * ((x_vec k l ⬝ᵥ M *ᵥ x_vec k l + y_vec k l ⬝ᵥ M *ᵥ y_vec k l) / 2) :=
    fun k l ↦ mul_le_mul_of_nonneg_left (posDef_bilinear_le_avg hM _ _).1
      (mul_nonneg (hDB.2.2.1 k) (hDC.2.2.1 l))
  have h_avg_eq : ∑ k, ∑ l, DB.s k * DC.s l *
        ((x_vec k l ⬝ᵥ M *ᵥ x_vec k l + y_vec k l ⬝ᵥ M *ᵥ y_vec k l) / 2) =
      (⟪M, B_L ⊗ₖ C_L⟫_ℝ + ⟪M, B_R ⊗ₖ C_R⟫_ℝ) / 2 := by
    rw [h_sum_LL, h_sum_RR, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [x_vec, y_vec]
    ring
  have h_all_eq : ∀ k l, 0 < DB.s k → 0 < DC.s l → x_vec k l = y_vec k l := by
    intro k₀ l₀ hk₀ hl₀
    by_contra hne
    have hlt_bilin : x_vec k₀ l₀ ⬝ᵥ M *ᵥ y_vec k₀ l₀ <
        (x_vec k₀ l₀ ⬝ᵥ M *ᵥ x_vec k₀ l₀ + y_vec k₀ l₀ ⬝ᵥ M *ᵥ y_vec k₀ l₀) / 2 :=
      lt_of_le_of_ne (posDef_bilinear_le_avg hM _ _).1
        (fun heq ↦ hne ((posDef_bilinear_le_avg hM _ _).2.mp heq))
    have hlt_term : DB.s k₀ * DC.s l₀ * (x_vec k₀ l₀ ⬝ᵥ M *ᵥ y_vec k₀ l₀) <
        DB.s k₀ * DC.s l₀ *
          ((x_vec k₀ l₀ ⬝ᵥ M *ᵥ x_vec k₀ l₀ + y_vec k₀ l₀ ⬝ᵥ M *ᵥ y_vec k₀ l₀) / 2) :=
      mul_lt_mul_of_pos_left hlt_bilin (mul_pos hk₀ hl₀)
    have hlt_inner : ∑ l, DB.s k₀ * DC.s l * (x_vec k₀ l ⬝ᵥ M *ᵥ y_vec k₀ l) <
        ∑ l, DB.s k₀ * DC.s l *
          ((x_vec k₀ l ⬝ᵥ M *ᵥ x_vec k₀ l + y_vec k₀ l ⬝ᵥ M *ᵥ y_vec k₀ l) / 2) :=
      Finset.sum_lt_sum (fun l _ ↦ hterm_le k₀ l) ⟨l₀, Finset.mem_univ _, hlt_term⟩
    have hlt_outer : ∑ k, ∑ l, DB.s k * DC.s l * (x_vec k l ⬝ᵥ M *ᵥ y_vec k l) <
        ∑ k, ∑ l, DB.s k * DC.s l *
          ((x_vec k l ⬝ᵥ M *ᵥ x_vec k l + y_vec k l ⬝ᵥ M *ᵥ y_vec k l) / 2) :=
      Finset.sum_lt_sum (fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm_le k l)
        ⟨k₀, Finset.mem_univ _, hlt_inner⟩
    linarith [hatt, h_sum_BuCu, h_avg_eq, h_upper_L, h_upper_R]
  have hk₀_pos : 0 < DB.s ⟨0, lt_min hn₁ hn₁⟩ := by
    by_contra hle
    have hanti := (Matrix.isOrderedThinSVD_canonicalThinSVD B_u).2
    have hzero : ∀ k, DB.s k = 0 := fun k ↦
      le_antisymm ((hanti (Nat.zero_le k.1)).trans (not_lt.mp hle)) (hDB.2.2.1 k)
    have : ∑ k : Fin (min n₁ n₁), DB.s k ^ 2 = 0 := by simp [hzero]
    linarith [hDB_sq]
  have hl₀_pos : 0 < DC.s ⟨0, lt_min hn₂ hn₂⟩ := by
    by_contra hle
    have hanti := (Matrix.isOrderedThinSVD_canonicalThinSVD C_u).2
    have hzero : ∀ l, DC.s l = 0 := fun l ↦
      le_antisymm ((hanti (Nat.zero_le l.1)).trans (not_lt.mp hle)) (hDC.2.2.1 l)
    have : ∑ l : Fin (min n₂ n₂), DC.s l ^ 2 = 0 := by simp [hzero]
    linarith [hDC_sq]
  let k₀ : Fin (min n₁ n₁) := ⟨0, lt_min hn₁ hn₁⟩
  let l₀ : Fin (min n₂ n₂) := ⟨0, lt_min hn₂ hn₂⟩
  let ε : ℝ := dotProduct (fun i ↦ DB.U i k₀) (fun i ↦ DB.V i k₀)
  have hcol_sign : ∀ (k : Fin (min n₁ n₁)) (l : Fin (min n₂ n₂)),
      0 < DB.s k → 0 < DC.s l →
      (let c := dotProduct (fun i ↦ DB.U i k) (fun i ↦ DB.V i k)
       (c = 1 ∨ c = -1) ∧
       (fun j ↦ DB.V j k) = c • (fun j ↦ DB.U j k) ∧
       (fun j ↦ DC.V j l) = c • (fun j ↦ DC.U j l)) := by
    intro k l hk hl
    have hxy := h_all_eq k l hk hl
    let c := dotProduct (fun i ↦ DB.U i k) (fun i ↦ DB.V i k)
    have hc_mul_V : ∀ q : Fin n₂, c * DC.V q l = DC.U q l := fun q ↦ by
      calc c * DC.V q l = ∑ p : Fin n₁, DB.U p k * (DB.V p k * DC.V q l) := by
            simp only [c, dotProduct, Finset.sum_mul, mul_assoc]
        _ = ∑ p : Fin n₁, DB.U p k * (DB.U p k * DC.U q l) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hpq := congrFun hxy (p, q)
            dsimp [x_vec, y_vec] at hpq
            rw [← hpq]
        _ = (dotProduct (fun p ↦ DB.U p k) (fun p ↦ DB.U p k)) * DC.U q l := by
            simp only [dotProduct, Finset.sum_mul, mul_assoc]
        _ = DC.U q l := by rw [hDB.dotProduct_col_U k k, ite_eq_left rfl, one_mul]
    have hcsq : c ^ 2 = 1 := by
      have h1 : dotProduct (fun q ↦ c * DC.V q l) (fun q ↦ c * DC.V q l) = 1 := by
        simp_rw [hc_mul_V]
        simpa using hDC.dotProduct_col_U l l
      have h2 : dotProduct (fun q ↦ c * DC.V q l) (fun q ↦ c * DC.V q l) = c ^ 2 := by
        calc dotProduct (fun q ↦ c * DC.V q l) (fun q ↦ c * DC.V q l)
            = c ^ 2 * dotProduct (fun q ↦ DC.V q l) (fun q ↦ DC.V q l) := by
              simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
          _ = c ^ 2 := by rw [hDC.dotProduct_col_V l l, ite_eq_left rfl, mul_one]
      linarith
    have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hcsq
    have hCV : (fun q ↦ DC.V q l) = c • (fun q ↦ DC.U q l) := by
      ext q
      simp only [Pi.smul_apply, smul_eq_mul, ← hc_mul_V q]
      rcases hc_pm with hc1 | hcn1
      · rw [hc1]; ring
      · rw [hcn1]; ring
    have hBV : (fun p ↦ DB.V p k) = c • (fun p ↦ DB.U p k) := by
      have hex_q : ∃ q : Fin n₂, DC.U q l ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdot := hDC.dotProduct_col_U l l
        have hz : dotProduct (fun q ↦ DC.U q l) (fun q ↦ DC.U q l) = 0 := by
          simp [dotProduct, hall]
        change dotProduct (fun q ↦ DC.U q l) (fun q ↦ DC.U q l) = if l = l then 1 else 0 at hdot
        rw [hz] at hdot
        norm_num at hdot
      obtain ⟨q, hq⟩ := hex_q
      ext p
      have hpq := congrFun hxy (p, q)
      dsimp [x_vec, y_vec] at hpq
      have hCVq := congrFun hCV q
      simp only [Pi.smul_apply, smul_eq_mul] at hCVq
      rw [hCVq] at hpq
      have hmul : (DB.U p k - c * DB.V p k) * DC.U q l = 0 := by linear_combination hpq
      rcases mul_eq_zero.mp hmul with hsub | hq0
      · simp only [Pi.smul_apply, smul_eq_mul]
        rcases hc_pm with hc1 | hcn1
        · rw [hc1] at hsub ⊢; linarith
        · rw [hcn1] at hsub ⊢; linarith
      · exact False.elim (hq hq0)
    exact ⟨hc_pm, hBV, hCV⟩
  obtain ⟨hε_pm, hBV₀, hCV₀⟩ := hcol_sign k₀ l₀ hk₀_pos hl₀_pos
  have hε_sq : ε * ε = 1 := by
    rcases hε_pm with h1 | hn1
    · change ε = 1 at h1; rw [h1]; norm_num
    · change ε = -1 at hn1; rw [hn1]; norm_num
  have hBu_eq : ε • B_u = B_L := by
    rw [hDB.eq_sum_smul_vecMulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : 0 < DB.s k
    · obtain ⟨_, hBVk, hCV₀'⟩ := hcol_sign k l₀ hk hl₀_pos
      have hc_eq_ε : dotProduct (fun i ↦ DB.U i k) (fun i ↦ DB.V i k) = ε := by
        have h1 : ((dotProduct (fun i ↦ DB.U i k) (fun i ↦ DB.V i k) - ε) •
            (fun j ↦ DC.U j l₀)) = 0 := by
          rw [sub_smul, ← hCV₀', ← hCV₀, sub_self]
        have hdot := congrArg (dotProduct (fun j ↦ DC.U j l₀)) h1
        rw [dotProduct_smul, dotProduct_zero, smul_eq_mul] at hdot
        have hunit : dotProduct (fun j ↦ DC.U j l₀) (fun j ↦ DC.U j l₀) = 1 := by
          simpa using hDC.dotProduct_col_U l₀ l₀
        rw [hunit, mul_one] at hdot
        linarith
      rw [hc_eq_ε] at hBVk
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hVj := congrFun hBVk j
      simp only [Pi.smul_apply, smul_eq_mul] at hVj
      rw [hVj]
      change ε * (DB.s k * (DB.U i k * (ε * DB.U j k))) = DB.s k * (DB.U i k * DB.U j k)
      linear_combination (DB.s k * DB.U i k * DB.U j k) * hε_sq
    · have hk0 : DB.s k = 0 := le_antisymm (not_lt.mp hk) (hDB.2.2.1 k)
      change ε • (DB.s k • vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.V j k)) =
        DB.s k • vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.U j k)
      simp [hk0]
  have hCu_eq : ε • C_u = C_L := by
    rw [hDC.eq_sum_smul_vecMulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : 0 < DC.s l
    · obtain ⟨_, _, hCVl⟩ := hcol_sign k₀ l hk₀_pos hl
      ext i j
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have hVj := congrFun hCVl j
      simp only [Pi.smul_apply, smul_eq_mul] at hVj
      rw [hVj]
      change ε * (DC.s l * (DC.U i l * (ε * DC.U j l))) = DC.s l * (DC.U i l * DC.U j l)
      linear_combination (DC.s l * DC.U i l * DC.U j l) * hε_sq
    · have hl0 : DC.s l = 0 := le_antisymm (not_lt.mp hl) (hDC.2.2.1 l)
      change ε • (DC.s l • vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.V j l)) =
        DC.s l • vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.U j l)
      simp [hl0]
  have hBL_psd : B_L.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [B_L, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hquad : star x ⬝ᵥ B_L *ᵥ x =
          ∑ k : Fin (min n₁ n₁), DB.s k * (dotProduct x (fun i ↦ DB.U i k)) ^ 2 := by
        simp only [B_L, star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hv : Matrix.vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.U j k) *ᵥ x =
            (dotProduct (fun j ↦ DB.U j k) x) • (fun i ↦ DB.U i k) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm (fun j ↦ DB.U j k) x]
        ring
      rw [hquad]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hDB.2.2.1 k) (sq_nonneg _)
  have hCL_psd : C_L.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [C_L, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hquad : star x ⬝ᵥ C_L *ᵥ x =
          ∑ l : Fin (min n₂ n₂), DC.s l * (dotProduct x (fun i ↦ DC.U i l)) ^ 2 := by
        simp only [C_L, star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hv : Matrix.vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.U j l) *ᵥ x =
            (dotProduct (fun j ↦ DC.U j l) x) • (fun i ↦ DC.U i l) := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hv, dotProduct_smul, smul_eq_mul, dotProduct_comm (fun j ↦ DC.U j l) x]
        ring
      rw [hquad]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hDC.2.2.1 l) (sq_nonneg _)
  have hBL_CL_att : ⟪M, B_L ⊗ₖ C_L⟫_ℝ = σ₁ := by
    rw [← hBu_eq, ← hCu_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hε_sq,
      one_smul, hatt]
  have hε_abs : |ε| = 1 := by
    rcases hε_pm with h1 | hn1
    · change ε = 1 at h1; rw [h1]; norm_num
    · change ε = -1 at hn1; rw [hn1]; norm_num
  have hBL_norm : ‖B_L‖ = 1 := by
    rw [← hBu_eq, norm_smul, Real.norm_eq_abs, hε_abs, one_mul, hBu_norm]
  have hCL_norm : ‖C_L‖ = 1 := by
    rw [← hCu_eq, norm_smul, Real.norm_eq_abs, hε_abs, one_mul, hCu_norm]
  have hContract_L : Matrix.kroneckerLeftContract C_L M = σ₁ • B_L := by
    let G := Matrix.kroneckerLeftContract C_L M
    have hG_inner : ⟪G, B_L⟫_ℝ = σ₁ := by
      rw [← Matrix.frobenius_inner_kronecker_left', hBL_CL_att]
    have hG_le : ‖G‖ ≤ σ₁ := by
      by_cases hG0 : G = 0
      · simp [hG0, hσ₁_pos.le]
      · have hGp : 0 < ‖G‖ := norm_pos_iff.mpr hG0
        have hu : ‖(‖G‖⁻¹) • G‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hGp), inv_mul_cancel₀ hGp.ne']
        have hm := hmax ((‖G‖⁻¹) • G) C_L hu hCL_le
        rw [Matrix.frobenius_inner_kronecker_left', frobenius_real_inner_smul_right,
          real_inner_self_eq_norm_sq] at hm
        have hmul : ‖G‖⁻¹ * ‖G‖ ^ 2 = ‖G‖ := by field_simp
        linarith
    have hdiff : ‖G - σ₁ • B_L‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hBL_norm, one_pow,
        mul_one, frobenius_real_inner_smul_right, hG_inner]
      have hGsq : ‖G‖ ^ 2 ≤ σ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg G) hG_le 2
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (G - σ₁ • B_L)]) (norm_nonneg _)))
  have hContract_R : Matrix.kroneckerRightContract B_L M = σ₁ • C_L := by
    let G := Matrix.kroneckerRightContract B_L M
    have hG_inner : ⟪G, C_L⟫_ℝ = σ₁ := by
      rw [← Matrix.frobenius_inner_kronecker_right', hBL_CL_att]
    have hG_le : ‖G‖ ≤ σ₁ := by
      by_cases hG0 : G = 0
      · simp [hG0, hσ₁_pos.le]
      · have hGp : 0 < ‖G‖ := norm_pos_iff.mpr hG0
        have hu : ‖(‖G‖⁻¹) • G‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hGp), inv_mul_cancel₀ hGp.ne']
        have hm := hmax B_L ((‖G‖⁻¹) • G) hBL_le hu
        rw [Matrix.frobenius_inner_kronecker_right', frobenius_real_inner_smul_right,
          real_inner_self_eq_norm_sq] at hm
        have hmul : ‖G‖⁻¹ * ‖G‖ ^ 2 = ‖G‖ := by field_simp
        linarith
    have hdiff : ‖G - σ₁ • C_L‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hCL_norm, one_pow,
        mul_one, frobenius_real_inner_smul_right, hG_inner]
      have hGsq : ‖G‖ ^ 2 ≤ σ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg G) hG_le 2
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (G - σ₁ • C_L)]) (norm_nonneg _)))
  have hBL_pd : B_L.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hBL_psd.isHermitian, fun x hx ↦ ?_⟩
    have hquad : σ₁ * (star x ⬝ᵥ B_L *ᵥ x) =
        ∑ l : Fin (min n₂ n₂), DC.s l *
          ((fun p : Fin n₁ × Fin n₂ ↦ x p.1 * DC.U p.2 l) ⬝ᵥ
            M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ x q.1 * DC.U q.2 l)) := by
      have hCL_def : C_L =
          ∑ l : Fin (min n₂ n₂),
            DC.s l • Matrix.vecMulVec (fun i ↦ DC.U i l) (fun j ↦ DC.U j l) := rfl
      have hlhs : σ₁ * (star x ⬝ᵥ B_L *ᵥ x) = x ⬝ᵥ (Matrix.kroneckerLeftContract C_L M) *ᵥ x := by
        rw [hContract_L, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
      rw [hlhs, hCL_def]
      simp only [Matrix.kroneckerLeftContract_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec]
      calc ∑ i, x i * ∑ j,
            (∑ k, ∑ m, (∑ l, DC.s l * (DC.U k l * DC.U m l)) * M (i, k) (j, m)) * x j
          = ∑ i, ∑ k, ∑ j, ∑ m, ∑ l,
              DC.s l * (x i * DC.U k l * (M (i, k) (j, m) * (x j * DC.U m l))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_mul, Finset.mul_sum]
              arg 2; ext k
              rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ p : Fin n₁ × Fin n₂, ∑ q : Fin n₁ × Fin n₂, ∑ l : Fin (min n₂ n₂),
              DC.s l * (x p.1 * DC.U p.2 l * (M p q * (x q.1 * DC.U q.2 l))) := by
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ l, DC.s l * ∑ p : Fin n₁ × Fin n₂, x p.1 * DC.U p.2 l *
              ∑ q : Fin n₁ × Fin n₂, M p q * (x q.1 * DC.U q.2 l) := by
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    have hterm_nn : ∀ l, 0 ≤ DC.s l *
        ((fun p : Fin n₁ × Fin n₂ ↦ x p.1 * DC.U p.2 l) ⬝ᵥ
          M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ x q.1 * DC.U q.2 l)) := fun l ↦ by
      refine mul_nonneg (hDC.2.2.1 l) ?_
      by_cases hv : (fun p : Fin n₁ × Fin n₂ ↦ x p.1 * DC.U p.2 l) = 0
      · simp [hv]
      · exact (posDef_dotProduct_mulVec_pos hM hv).le
    have hv₀_ne : (fun p : Fin n₁ × Fin n₂ ↦ x p.1 * DC.U p.2 l₀) ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨k₂, hk₂⟩ : ∃ k₂, DC.U k₂ l₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdot := hDC.dotProduct_col_U l₀ l₀
        have hz : dotProduct (fun q ↦ DC.U q l₀) (fun q ↦ DC.U q l₀) = 0 := by
          simp [dotProduct, hall]
        change dotProduct (fun q ↦ DC.U q l₀) (fun q ↦ DC.U q l₀) = if l₀ = l₀ then 1 else 0 at hdot
        rw [hz] at hdot
        norm_num at hdot
      intro hz
      exact mul_ne_zero hi₀ hk₂ (congrFun hz (i₀, k₂))
    have hpos₀ : 0 < DC.s l₀ *
        ((fun p : Fin n₁ × Fin n₂ ↦ x p.1 * DC.U p.2 l₀) ⬝ᵥ
          M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ x q.1 * DC.U q.2 l₀)) :=
      mul_pos hl₀_pos (posDef_dotProduct_mulVec_pos hM hv₀_ne)
    have hsum_pos : 0 < σ₁ * (star x ⬝ᵥ B_L *ᵥ x) := by
      rw [hquad]
      exact Finset.sum_pos' (fun l _ ↦ hterm_nn l) ⟨l₀, Finset.mem_univ _, hpos₀⟩
    exact pos_of_mul_pos_right hsum_pos hσ₁_pos.le
  have hCL_pd : C_L.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hCL_psd.isHermitian, fun y hy ↦ ?_⟩
    have hquad : σ₁ * (star y ⬝ᵥ C_L *ᵥ y) =
        ∑ k : Fin (min n₁ n₁), DB.s k *
          ((fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k * y p.2) ⬝ᵥ
            M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ DB.U q.1 k * y q.2)) := by
      have hBL_def : B_L =
          ∑ k : Fin (min n₁ n₁),
            DB.s k • Matrix.vecMulVec (fun i ↦ DB.U i k) (fun j ↦ DB.U j k) := rfl
      have hlhs : σ₁ * (star y ⬝ᵥ C_L *ᵥ y) = y ⬝ᵥ (Matrix.kroneckerRightContract B_L M) *ᵥ y := by
        rw [hContract_R, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
      rw [hlhs, hBL_def]
      simp only [Matrix.kroneckerRightContract_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec]
      calc ∑ k₂, y k₂ * ∑ l₂,
            (∑ i, ∑ j, (∑ k, DB.s k * (DB.U i k * DB.U j k)) * M (i, k₂) (j, l₂)) * y l₂
          = ∑ k₂, ∑ l₂, ∑ i, ∑ j, ∑ k,
              DB.s k * (DB.U i k * y k₂ * (M (i, k₂) (j, l₂) * (DB.U j k * y l₂))) := by
            refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i, ∑ k₂, ∑ j, ∑ l₂, ∑ k,
              DB.s k * (DB.U i k * y k₂ * (M (i, k₂) (j, l₂) * (DB.U j k * y l₂))) := by
            conv_lhs => arg 2; ext k₂; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ p : Fin n₁ × Fin n₂, ∑ q : Fin n₁ × Fin n₂, ∑ k : Fin (min n₁ n₁),
              DB.s k * (DB.U p.1 k * y p.2 * (M p q * (DB.U q.1 k * y q.2))) := by
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ k, DB.s k * ∑ p : Fin n₁ × Fin n₂, DB.U p.1 k * y p.2 *
              ∑ q : Fin n₁ × Fin n₂, M p q * (DB.U q.1 k * y q.2) := by
            conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    have hterm_nn : ∀ k, 0 ≤ DB.s k *
        ((fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k * y p.2) ⬝ᵥ
          M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ DB.U q.1 k * y q.2)) := fun k ↦ by
      refine mul_nonneg (hDB.2.2.1 k) ?_
      by_cases hv : (fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k * y p.2) = 0
      · simp [hv]
      · exact (posDef_dotProduct_mulVec_pos hM hv).le
    have hv₀_ne : (fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k₀ * y p.2) ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, y j₀ ≠ 0 := Function.ne_iff.mp hy
      obtain ⟨i₁, hi₁⟩ : ∃ i₁, DB.U i₁ k₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdot := hDB.dotProduct_col_U k₀ k₀
        have hz : dotProduct (fun i ↦ DB.U i k₀) (fun i ↦ DB.U i k₀) = 0 := by
          simp [dotProduct, hall]
        change dotProduct (fun i ↦ DB.U i k₀) (fun i ↦ DB.U i k₀) = if k₀ = k₀ then 1 else 0 at hdot
        rw [hz] at hdot
        norm_num at hdot
      intro hz
      exact mul_ne_zero hi₁ hj₀ (congrFun hz (i₁, j₀))
    have hpos₀ : 0 < DB.s k₀ *
        ((fun p : Fin n₁ × Fin n₂ ↦ DB.U p.1 k₀ * y p.2) ⬝ᵥ
          M *ᵥ (fun q : Fin n₁ × Fin n₂ ↦ DB.U q.1 k₀ * y q.2)) :=
      mul_pos hk₀_pos (posDef_dotProduct_mulVec_pos hM hv₀_ne)
    have hsum_pos : 0 < σ₁ * (star y ⬝ᵥ C_L *ᵥ y) := by
      rw [hquad]
      exact Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨k₀, Finset.mem_univ _, hpos₀⟩
    exact pos_of_mul_pos_right hsum_pos hσ₁_pos.le
  exact ⟨ε, hε_pm, hBu_eq.symm ▸ hBL_pd, hCu_eq.symm ▸ hCL_pd⟩

private lemma exists_unit_maximizer_and_min_sq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    ∃ (σ₁ : ℝ) (B_u : Matrix (Fin n₁) (Fin n₁) ℝ) (C_u : Matrix (Fin n₂) (Fin n₂) ℝ),
      0 < σ₁ ∧ ‖B_u‖ = 1 ∧ ‖C_u‖ = 1 ∧ ⟪M, B_u ⊗ₖ C_u⟫_ℝ = σ₁ ∧
      (∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
        ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ⟪M, X ⊗ₖ Y⟫_ℝ ≤ σ₁) ∧
      (∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
        ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 ≤ ‖M - X ⊗ₖ Y‖ ^ 2) := by
  let RFin := nkpRearrangeFin ℝ n₁ n₂ (M.reindex finProdFinEquiv finProdFinEquiv)
  let D := Matrix.canonicalThinSVD RFin
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD RFin
  have hmin_pos : 0 < min (n₁ * n₁) (n₂ * n₂) :=
    lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  let z0 : Fin (min (n₁ * n₁) (n₂ * n₂)) := ⟨0, hmin_pos⟩
  let σ₁ := D.s z0
  have hRFin_ne : RFin ≠ 0 := by
    intro hz
    have hdiag := hM.diag_pos (i := (⟨0, hn₁⟩, ⟨0, hn₂⟩))
    have h0 : RFin (finProdFinEquiv (⟨0, hn₁⟩, ⟨0, hn₁⟩))
        (finProdFinEquiv (⟨0, hn₂⟩, ⟨0, hn₂⟩)) = 0 := by rw [hz]; rfl
    simp only [RFin, nkpRearrangeFin, LinearEquiv.trans_apply, Matrix.coe_reindexLinearEquiv,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
      nkpRearrange_apply] at h0
    linarith
  have hσ₁_pos : 0 < σ₁ := by
    rw [hD.singularValues_pos_iff_lt_rank z0]
    refine Nat.pos_of_ne_zero fun hr0 ↦ hRFin_ne ?_
    obtain ⟨u, v, hsum⟩ := (rank_le_iff_exists_sum_vecMulVec RFin 0).mp hr0.le
    simpa using hsum
  let u₀ : Fin (n₁ * n₁) → ℝ := fun i ↦ D.U i z0
  let v₀ : Fin (n₂ * n₂) → ℝ := fun j ↦ D.V j z0
  let B_u : Matrix (Fin n₁) (Fin n₁) ℝ := (nkpVec ℝ n₁ n₁).symm u₀
  let C_u : Matrix (Fin n₂) (Fin n₂) ℝ := (nkpVec ℝ n₂ n₂).symm v₀
  have hRFin_norm : ∀ A : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ,
      ‖nkpRearrangeFin ℝ n₁ n₂ (A.reindex finProdFinEquiv finProdFinEquiv)‖ = ‖A‖ := by
    intro A
    have hsq : ‖nkpRearrangeFin ℝ n₁ n₂ (A.reindex finProdFinEquiv finProdFinEquiv)‖ ^ 2 =
        ‖nkpRearrange ℝ (Fin n₁) (Fin n₂) (Fin n₁) (Fin n₂) A‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        nkpRearrangeFin, LinearEquiv.trans_apply, Matrix.coe_reindexLinearEquiv,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← finProdFinEquiv.sum_comp]
      simp
    have h1 := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact h1.trans (frobenius_norm_nkpRearrange A)
  have hBu_norm : ‖B_u‖ = 1 := by
    have hsq : ‖B_u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      have hu := hD.1.dotProduct_col_U z0 z0
      simp only [ite_true, dotProduct] at hu
      rw [← hu, ← finProdFinEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, B_u, nkpVec, LinearEquiv.trans_symm,
        LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
        Matrix.vecLinearEquiv_symm_apply, Equiv.symm_symm, u₀]
      exact Finset.sum_comm
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by linarith [norm_nonneg B_u]
  have hCu_norm : ‖C_u‖ = 1 := by
    have hsq : ‖C_u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      have hv := hD.1.dotProduct_col_V z0 z0
      simp only [ite_true, dotProduct] at hv
      rw [← hv, ← finProdFinEquiv.sum_comp]
      simp only [Fintype.sum_prod_type, C_u, nkpVec, LinearEquiv.trans_symm,
        LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
        Matrix.vecLinearEquiv_symm_apply, Equiv.symm_symm, v₀]
      exact Finset.sum_comm
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by linarith [norm_nonneg C_u]
  have hRFin_BC : ∀ X Y,
      nkpRearrangeFin ℝ n₁ n₂ ((X ⊗ₖ Y).reindex finProdFinEquiv finProdFinEquiv) =
        Matrix.vecMulVec (nkpVec ℝ n₁ n₁ X) (nkpVec ℝ n₂ n₂ Y) :=
    fun X Y ↦ nkpRearrangeFin_kronecker X Y
  have hRFin_BuCu :
      nkpRearrangeFin ℝ n₁ n₂ ((B_u ⊗ₖ C_u).reindex finProdFinEquiv finProdFinEquiv) =
        Matrix.vecMulVec u₀ v₀ := by
    rw [hRFin_BC, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hRFin_inner : ∀ A₁ A₂ : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ,
      ⟪nkpRearrangeFin ℝ n₁ n₂ (A₁.reindex finProdFinEquiv finProdFinEquiv),
        nkpRearrangeFin ℝ n₁ n₂ (A₂.reindex finProdFinEquiv finProdFinEquiv)⟫_ℝ = ⟪A₁, A₂⟫_ℝ := by
    intro A₁ A₂
    have hpol := fun A : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ ↦
      congrArg (· ^ 2) (hRFin_norm A)
    have h1 := hpol (A₁ + A₂)
    have h2 := hpol A₁
    have h3 := hpol A₂
    have hexp : ∀ U V : Matrix (Fin (n₁ * n₁)) (Fin (n₂ * n₂)) ℝ,
        ‖U + V‖ ^ 2 = ‖U‖ ^ 2 + 2 * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := fun U V ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm V U, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hexp2 : ‖A₁ + A₂‖ ^ 2 = ‖A₁‖ ^ 2 + 2 * ⟪A₁, A₂⟫_ℝ + ‖A₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm A₂ A₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hlin : nkpRearrangeFin ℝ n₁ n₂ ((A₁ + A₂).reindex finProdFinEquiv finProdFinEquiv) =
        nkpRearrangeFin ℝ n₁ n₂ (A₁.reindex finProdFinEquiv finProdFinEquiv) +
          nkpRearrangeFin ℝ n₁ n₂ (A₂.reindex finProdFinEquiv finProdFinEquiv) := by
      have hre : (A₁ + A₂).reindex finProdFinEquiv finProdFinEquiv =
          A₁.reindex finProdFinEquiv finProdFinEquiv +
            A₂.reindex finProdFinEquiv finProdFinEquiv := by
        ext i j; simp
      rw [hre, map_add]
    rw [hlin, hexp, hexp2] at h1
    linarith
  have hatt : ⟪M, B_u ⊗ₖ C_u⟫_ℝ = σ₁ := by
    rw [← hRFin_inner, hRFin_BuCu]
    change ⟪RFin, Matrix.vecMulVec u₀ v₀⟫_ℝ = σ₁
    rw [hD.1.eq_sum_smul_vecMulVec, Matrix.frobenius_real_inner_eq_sum_mul]
    calc ∑ i, ∑ j,
          (∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)),
            D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) i j *
            Matrix.vecMulVec u₀ v₀ i j
        = ∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)),
            D.s k * (dotProduct (fun i ↦ D.U i k) u₀ * dotProduct (fun j ↦ D.V j k) v₀) := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            dotProduct]
          conv_lhs =>
            arg 2; ext i; arg 2; ext j
            rw [Finset.sum_mul]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)), if k = z0 then σ₁ else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hD.1.dotProduct_col_U k z0, hD.1.dotProduct_col_V k z0]
          by_cases hk : k = z0 <;> simp [hk, σ₁]
      _ = σ₁ := by simp
  have htail : ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin (n₂ * n₂))) (Fintype.card (Fin (n₁ * n₁)))) ↦
          1 ≤ (j : ℕ)),
        ((toEuclideanLin RFin).singularValues j) ^ 2 := by
    have hsub : ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 = ‖RFin - σ₁ • Matrix.vecMulVec u₀ v₀‖ ^ 2 := by
      rw [← hRFin_norm (M - σ₁ • (B_u ⊗ₖ C_u))]
      congr 1
      have : (M - σ₁ • (B_u ⊗ₖ C_u)).reindex finProdFinEquiv finProdFinEquiv =
          M.reindex finProdFinEquiv finProdFinEquiv -
            σ₁ • (B_u ⊗ₖ C_u).reindex finProdFinEquiv finProdFinEquiv := by
        ext i j; simp
      rw [this, map_sub, map_smul, hRFin_BuCu]
    rw [hsub]
    have hnorm_RFin : ‖RFin‖ ^ 2 = ∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)), D.s k ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        hD.1.sum_sq_eq_sum_sq_entries]
      simp only [sq]
    have hexp_diff : ‖RFin - σ₁ • Matrix.vecMulVec u₀ v₀‖ ^ 2 = ‖RFin‖ ^ 2 - σ₁ ^ 2 := by
      have hvec_norm : ‖Matrix.vecMulVec u₀ v₀‖ ^ 2 = 1 := by
        rw [← hRFin_BuCu, hRFin_norm, Matrix.frobenius_norm_sq_kronecker, hBu_norm, hCu_norm]
        norm_num
      have hinner_uv : ⟪RFin, Matrix.vecMulVec u₀ v₀⟫_ℝ = σ₁ := by
        rw [← hRFin_BuCu, hRFin_inner, hatt]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hvec_norm, mul_one,
        frobenius_real_inner_smul_right, hinner_uv]
      ring
    rw [hexp_diff, hnorm_RFin]
    have hsplit : (∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)), D.s k ^ 2) - σ₁ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (k : ℕ)),
          D.s k ^ 2 := by
      have hcompl : (Finset.univ : Finset (Fin (min (n₁ * n₁) (n₂ * n₂)))) =
          insert z0 (Finset.univ.filter fun k : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (k : ℕ)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkp
        · left; exact Fin.ext hk0
        · right; exact hkp
      have hnotmem :
          z0 ∉ Finset.univ.filter (fun k : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (k : ℕ)) := by
        simp [z0]
      have htot : ∑ k : Fin (min (n₁ * n₁) (n₂ * n₂)), D.s k ^ 2 =
          σ₁ ^ 2 +
            ∑ k ∈ Finset.univ.filter (fun k : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 1 ≤ (k : ℕ)),
              D.s k ^ 2 := by
        conv_lhs => rw [hcompl]
        rw [Finset.sum_insert hnotmem]
      linarith
    rw [hsplit]
    have hmin_eq : min (n₁ * n₁) (n₂ * n₂) =
        min (Fintype.card (Fin (n₂ * n₂))) (Fintype.card (Fin (n₁ * n₁))) := by
      simp [min_comm]
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hmin_eq k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hk ⊢
      exact hk
    · intro k₁ k₂ _ _ h
      exact Fin.cast_injective hmin_eq h
    · intro j hj
      refine ⟨Fin.cast hmin_eq.symm j, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hj ⊢
      exact hj
    · intro k _
      rw [hD.singularValues_eq k]
      rfl
  have hmin_all : ∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
      ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 ≤ ‖M - X ⊗ₖ Y‖ ^ 2 := by
    intro X Y
    rw [htail]
    have hsub : ‖M - X ⊗ₖ Y‖ ^ 2 =
        ‖RFin - Matrix.vecMulVec (nkpVec ℝ n₁ n₁ X) (nkpVec ℝ n₂ n₂ Y)‖ ^ 2 := by
      rw [← hRFin_norm (M - X ⊗ₖ Y)]
      congr 1
      have : (M - X ⊗ₖ Y).reindex finProdFinEquiv finProdFinEquiv =
          M.reindex finProdFinEquiv finProdFinEquiv -
            (X ⊗ₖ Y).reindex finProdFinEquiv finProdFinEquiv := by
        ext i j; simp
      rw [this, map_sub, hRFin_BC]
    rw [hsub]
    have hrk : (Matrix.vecMulVec (nkpVec ℝ n₁ n₁ X) (nkpVec ℝ n₂ n₂ Y)).rank ≤ 1 := by
      rw [rank_le_iff_exists_sum_vecMulVec]
      exact ⟨fun _ ↦ nkpVec ℝ n₁ n₁ X, fun _ ↦ nkpVec ℝ n₂ n₂ Y, by simp⟩
    exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le RFin hrk
  have hmax : ∀ (X : Matrix (Fin n₁) (Fin n₁) ℝ) (Y : Matrix (Fin n₂) (Fin n₂) ℝ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ⟪M, X ⊗ₖ Y⟫_ℝ ≤ σ₁ := by
    intro X Y hX hY
    by_cases hinner : ⟪M, X ⊗ₖ Y⟫_ℝ ≤ 0
    · exact hinner.trans hσ₁_pos.le
    · push Not at hinner
      let t := ⟪M, X ⊗ₖ Y⟫_ℝ
      have hXY_le : ‖X ⊗ₖ Y‖ ≤ 1 := by
        rw [Matrix.frobenius_norm_kronecker]
        exact (mul_le_of_le_one_left (norm_nonneg Y) hX).trans hY
      have hcmp := hmin_all (t • X) Y
      have hlhs : ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 = ‖M‖ ^ 2 - σ₁ ^ 2 := by
        have hBuCu : ‖B_u ⊗ₖ C_u‖ ^ 2 = 1 := by
          rw [Matrix.frobenius_norm_sq_kronecker, hBu_norm, hCu_norm]; norm_num
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hBuCu, mul_one,
          frobenius_real_inner_smul_right, hatt]
        ring
      have hrhs : ‖M - (t • X) ⊗ₖ Y‖ ^ 2 ≤ ‖M‖ ^ 2 - t ^ 2 := by
        rw [Matrix.smul_kronecker, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          frobenius_real_inner_smul_right]
        have hXY_sq : ‖X ⊗ₖ Y‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (X ⊗ₖ Y), hXY_le]
        change ‖M‖ ^ 2 - 2 * (t * t) + t ^ 2 * ‖X ⊗ₖ Y‖ ^ 2 ≤ ‖M‖ ^ 2 - t ^ 2
        nlinarith [sq_nonneg t]
      have htsq : t ^ 2 ≤ σ₁ ^ 2 := by linarith
      nlinarith [hinner, hσ₁_pos]
  exact ⟨σ₁, B_u, C_u, hσ₁_pos, hBu_norm, hCu_norm, hatt, hmax, hmin_all⟩

/-- **Van Loan–Pitsianis (1993, Theorem 5.8)**: for every symmetric positive-definite matrix `M`,
there exist symmetric positive-definite factor matrices `B` and `C` minimizing
`\|M - B \otimes C\|_F`. -/
theorem exists_posDef_nearestKronecker {n₁ n₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef) :
    ∃ (B : Matrix (Fin n₁) (Fin n₁) ℝ) (C : Matrix (Fin n₂) (Fin n₂) ℝ),
      B.PosDef ∧ C.PosDef ∧ IsNearestKroneckerPair M B C := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · refine ⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, fun B' C' ↦ ?_⟩
    rw [nkpObjective_def, nkpObjective_def]
    rw [Subsingleton.elim (1 ⊗ₖ 1) (B' ⊗ₖ C')]
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · refine ⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, fun B' C' ↦ ?_⟩
    rw [nkpObjective_def, nkpObjective_def]
    rw [Subsingleton.elim (1 ⊗ₖ 1) (B' ⊗ₖ C')]
  obtain ⟨σ₁, B_u, C_u, hσ₁_pos, hBu_norm, hCu_norm, hatt, hmax, hmin_all⟩ :=
    exists_unit_maximizer_and_min_sq hn₁ hn₂ hM
  obtain ⟨ε, hε_pm, hB_pd, hC_pd⟩ :=
    unit_maximizer_posDef_up_to_sign hn₁ hn₂ hM hσ₁_pos hmax hBu_norm hCu_norm hatt
  let s := Real.sqrt σ₁
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ₁_pos
  refine ⟨(s * ε) • B_u, (s * ε) • C_u, ?_, ?_, ?_⟩
  · rw [mul_smul]
    exact hB_pd.smul hs_pos
  · rw [mul_smul]
    exact hC_pd.smul hs_pos
  · intro B' C'
    have hprod : ((s * ε) • B_u) ⊗ₖ ((s * ε) • C_u) = σ₁ • (B_u ⊗ₖ C_u) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      congr 1
      have hss : s * s = σ₁ := Real.mul_self_sqrt hσ₁_pos.le
      rcases hε_pm with h1 | hn1
      · rw [h1]; linarith
      · rw [hn1]; linarith
    rw [nkpObjective_def, nkpObjective_def, hprod]
    exact le_of_sq_le_sq (hmin_all B' C') (norm_nonneg _)

/-- **Structure-preserving nearest Kronecker product (Van Loan & Pitsianis 1993, Theorems 5.1,
5.3, and 5.8)**:
if `M` is block-banded with bandwidths `(b₁, b₂)`, entrywise nonnegative, and symmetric positive
definite, then there exist banded, entrywise nonnegative, symmetric positive-definite factor
matrices `B` and `C` minimizing `\phi_M(B, C) = \|M - B \otimes C\|_F`. -/
theorem exists_banded_nonneg_posDef_nearestKronecker {n₁ n₂ b₁ b₂ : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    (hband : IsBlockBanded M b₁ b₂) (hnn : ∀ p q, 0 ≤ M p q) (hM : M.PosDef) :
    ∃ (B : Matrix (Fin n₁) (Fin n₁) ℝ) (C : Matrix (Fin n₂) (Fin n₂) ℝ),
      B.IsBanded b₁ b₁ ∧ C.IsBanded b₂ b₂ ∧
      (∀ i j, 0 ≤ B i j) ∧ (∀ k l, 0 ≤ C k l) ∧
      B.PosDef ∧ C.PosDef ∧ IsNearestKroneckerPair M B C := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · refine ⟨1, 1, ?_, ?_, fun i ↦ Fin.elim0 i, fun k l ↦ ?_, Matrix.PosDef.one, Matrix.PosDef.one,
      fun B' C' ↦ ?_⟩
    · rw [Matrix.isBanded_self_iff_natDist]; intro i; exact Fin.elim0 i
    · rw [Matrix.isBanded_self_iff_natDist]; intro k l hkl
      have hk_ne : k ≠ l := fun h ↦ by subst h; simp at hkl
      simp [Matrix.one_apply_ne hk_ne]
    · by_cases hkl : k = l
      · subst hkl; simp
      · simp [Matrix.one_apply_ne hkl]
    · rw [nkpObjective_def, nkpObjective_def]
      rw [Subsingleton.elim (1 ⊗ₖ 1) (B' ⊗ₖ C')]
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · refine ⟨1, 1, ?_, ?_, fun i j ↦ ?_, fun k ↦ Fin.elim0 k, Matrix.PosDef.one, Matrix.PosDef.one,
      fun B' C' ↦ ?_⟩
    · rw [Matrix.isBanded_self_iff_natDist]; intro i j hij
      have hi_ne : i ≠ j := fun h ↦ by subst h; simp at hij
      simp [Matrix.one_apply_ne hi_ne]
    · rw [Matrix.isBanded_self_iff_natDist]; intro k; exact Fin.elim0 k
    · by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    · rw [nkpObjective_def, nkpObjective_def]
      rw [Subsingleton.elim (1 ⊗ₖ 1) (B' ⊗ₖ C')]
  obtain ⟨σ₁, B_u, C_u, hσ₁_pos, hBu_norm, hCu_norm, hatt, hmax, hmin_all⟩ :=
    exists_unit_maximizer_and_min_sq hn₁ hn₂ hM
  let B_a : Matrix (Fin n₁) (Fin n₁) ℝ := Matrix.of fun i j ↦ |B_u i j|
  let C_a : Matrix (Fin n₂) (Fin n₂) ℝ := Matrix.of fun k l ↦ |C_u k l|
  have hBa_norm : ‖B_a‖ = 1 := by
    have hsq : ‖B_a‖ ^ 2 = ‖B_u‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, B_a,
        Matrix.of_apply, ← sq, sq_abs]
    rw [hBu_norm, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by linarith [norm_nonneg B_a]
  have hCa_norm : ‖C_a‖ = 1 := by
    have hsq : ‖C_a‖ ^ 2 = ‖C_u‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, C_a,
        Matrix.of_apply, ← sq, sq_abs]
    rw [hCu_norm, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right fun hneg ↦ by linarith [norm_nonneg C_a]
  have hatt_abs : ⟪M, B_a ⊗ₖ C_a⟫_ℝ = σ₁ := by
    refine le_antisymm (hmax B_a C_a hBa_norm.le hCa_norm.le) ?_
    rw [← hatt, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hnn p q)
    change B_u p.1 q.1 * C_u p.2 q.2 ≤ |B_u p.1 q.1| * |C_u p.2 q.2|
    rw [← abs_mul]
    exact le_abs_self _
  obtain ⟨ε, hε_pm, hBa_pd, hCa_pd⟩ :=
    unit_maximizer_posDef_up_to_sign hn₁ hn₂ hM hσ₁_pos hmax hBa_norm hCa_norm hatt_abs
  have hε_eq_one : ε = 1 := by
    rcases hε_pm with h1 | hn1
    · exact h1
    · exfalso
      have hdiag_pos := hBa_pd.diag_pos (i := ⟨0, hn₁⟩)
      have hdiag_nonneg : 0 ≤ B_a ⟨0, hn₁⟩ ⟨0, hn₁⟩ := abs_nonneg _
      simp [hn1] at hdiag_pos
      linarith
  subst hε_eq_one
  simp only [one_smul] at hBa_pd hCa_pd
  let s := Real.sqrt σ₁
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ₁_pos
  let B := s • B_a
  let C := s • C_a
  have hBC_prod : B ⊗ₖ C = σ₁ • (B_a ⊗ₖ C_a) := by
    dsimp [B, C]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Real.mul_self_sqrt hσ₁_pos.le]
  have hmin_BC : IsNearestKroneckerPair M B C := by
    intro B' C'
    rw [nkpObjective_def, nkpObjective_def, hBC_prod]
    have hnorm_eq : ‖M - σ₁ • (B_a ⊗ₖ C_a)‖ ^ 2 = ‖M - σ₁ • (B_u ⊗ₖ C_u)‖ ^ 2 := by
      have h1 : ‖B_a ⊗ₖ C_a‖ ^ 2 = 1 := by
        rw [Matrix.frobenius_norm_sq_kronecker, hBa_norm, hCa_norm]; norm_num
      have h2 : ‖B_u ⊗ₖ C_u‖ ^ 2 = 1 := by
        rw [Matrix.frobenius_norm_sq_kronecker, hBu_norm, hCu_norm]; norm_num
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, h1, h2, mul_one, frobenius_real_inner_smul_right,
        frobenius_real_inner_smul_right, hatt_abs, hatt]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm_eq]
    exact hmin_all B' C'
  have hB_pd : B.PosDef := hBa_pd.smul hs_pos
  have hC_pd : C.PosDef := hCa_pd.smul hs_pos
  have hB_ne : B ≠ 0 := by
    intro hz
    have := hB_pd.diag_pos (i := ⟨0, hn₁⟩)
    rw [hz] at this; simp at this
  have hC_ne : C ≠ 0 := by
    intro hz
    have := hC_pd.diag_pos (i := ⟨0, hn₂⟩)
    rw [hz] at this; simp at this
  obtain ⟨hB_band, hC_band⟩ := isBanded_of_isNearestKroneckerPair hband hmin_BC hB_ne hC_ne
  exact ⟨B, C, hB_band, hC_band,
    fun i j ↦ mul_nonneg hs_pos.le (abs_nonneg _),
    fun k l ↦ mul_nonneg hs_pos.le (abs_nonneg _),
    hB_pd, hC_pd, hmin_BC⟩

end StructurePreserving

end Papers.arxiv_2212_03614
