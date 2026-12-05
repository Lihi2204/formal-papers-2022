module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heide Gluesing-Luerssen, Benjamin Jany,
   "Representability of the Direct Sum of $q$-Matroids", arXiv:2211.11626,
   https://arxiv.org/abs/2211.11626, DOI: https://doi.org/10.1007/s10801-025-01438-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.Representable
public import PaperLib.Combinatorics.QMatroid.Union
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions and Upstream Bridges for Direct Sums and Representability of $q$-Matroids

This module establishes the coordinate-splitting equivalences, block-diagonal matrix constructors,
cryptomorphism uniqueness lemmas, representability bridges on `Fin n → F`, and paving predicate
used throughout the formalization of Gluesing-Luerssen and Jany (2025).

## Main declarations

- `Papers.arxiv_2211_11626.prodFinFunEquiv`, `Papers.arxiv_2211_11626.blockDiagMatrix`,
  `Papers.arxiv_2211_11626.appendZeroCols`, `Papers.arxiv_2211_11626.appendCols`:
  canonical splitting `F^{n₁} × F^{n₂} ≃ₗ[F] F^{n₁+n₂}`, block-diagonal matrix `diag(G₁, G₂)`,
  zero-padded matrix `(G | 0)`, and horizontal concatenation `(Y₁ | Y₂)`.
- `Papers.arxiv_2211_11626.isFlat_iff_maximal_rk_eq`: maximal-in-rank-fiber flat characterization.
- `Papers.arxiv_2211_11626.ext_of_isDep_iff`,
  `Papers.arxiv_2211_11626.ext_of_isCircuit_iff`,
  `Papers.arxiv_2211_11626.ext_of_isOpen_iff`: cryptomorphism uniqueness theorems.
- `Papers.arxiv_2211_11626.exists_matrix_rowSpace_eq`,
  `Papers.arxiv_2211_11626.ofMatrix_eq_of_span_range_eq`,
  `Papers.arxiv_2211_11626.isRepresentable_iff_exists_eq_ofMatrix`,
  `Papers.arxiv_2211_11626.exists_fullRowRank_ofMatrix_eq`: matrix representability bridges.
- `Papers.arxiv_2211_11626.IsPaving`, `Papers.arxiv_2211_11626.isPaving_iff_forall_isDep`,
  `Papers.arxiv_2211_11626.isCircuit_rk_add_one_eq_finrank`: paving $q$-matroids and circuit rank.
- `Papers.arxiv_2211_11626.exists_matrix_of_colSupport_eq`: representing a support subspace by a
  full-row-rank matrix over the base field.

## Source correspondence

In `main.tex`:
- Definition `D-qMatroid` (L221–234): `QMatroid`, `isFlat_iff_maximal_rk_eq`.
- Remark `R-Crypto` (L238–243): `QMatroid.ext_of_isIndep_iff`, `ext_of_isDep_iff`,
  `ext_of_isCircuit_iff`, `ext_of_isOpen_iff`, `QMatroid.ext_of_isCyclicFlat`.
- Theorem `T-ReprqMatr` (L249–266): `QMatroid.ofMatrix`, `exists_matrix_rowSpace_eq`,
  `ofMatrix_eq_of_span_range_eq`, `isRepresentable_iff_exists_eq_ofMatrix`,
  `exists_fullRowRank_ofMatrix_eq`.
- Notation `Nota` (L339–347): `prodFinFunEquiv`.
- Definition `D-Pav` (L442–444) and circuit-rank remark (L479): `IsPaving`,
  `isCircuit_rk_add_one_eq_finrank`.
- Definition `D-Supp` (L560–566): `RankMetric.colSupport`, `RankMetric.vectorRankWeight`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_11626

open QMatroid Submodule
open scoped Matrix

/-! ### 1. Coordinate Splitting and Block Matrices -/

section CoordinateSplitting

/-- Canonical `F`-linear equivalence `(Fin n₁ → F) × (Fin n₂ → F) ≃ₗ[F] (Fin (n₁ + n₂) → F)`
identifying `F^{n₁} ⊕ F^{n₂}` with `F^{n₁ + n₂}` via `finSumFinEquiv`. -/
@[expose] def prodFinFunEquiv (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    ((Fin n₁ → F) × (Fin n₂ → F)) ≃ₗ[F] (Fin (n₁ + n₂) → F) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm).trans
    (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm)

theorem prodFinFunEquiv_def (F : Type*) [Semiring F] (n₁ n₂ : ℕ) :
    prodFinFunEquiv F n₁ n₂ =
      ((LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).symm).trans
        (LinearEquiv.funCongrLeft F F finSumFinEquiv.symm) := rfl

@[simp] theorem prodFinFunEquiv_apply_castAdd {F : Type*} [Semiring F] {n₁ n₂ : ℕ}
    (x : Fin n₁ → F) (y : Fin n₂ → F) (i : Fin n₁) :
    prodFinFunEquiv F n₁ n₂ (x, y) (Fin.castAdd n₂ i) = x i := by
  simp [prodFinFunEquiv_def]

@[simp] theorem prodFinFunEquiv_apply_natAdd {F : Type*} [Semiring F] {n₁ n₂ : ℕ}
    (x : Fin n₁ → F) (y : Fin n₂ → F) (j : Fin n₂) :
    prodFinFunEquiv F n₁ n₂ (x, y) (Fin.natAdd n₁ j) = y j := by
  simp [prodFinFunEquiv_def]

@[simp] theorem prodFinFunEquiv_symm_fst {F : Type*} [Semiring F] {n₁ n₂ : ℕ}
    (z : Fin (n₁ + n₂) → F) (i : Fin n₁) :
    ((prodFinFunEquiv F n₁ n₂).symm z).1 i = z (Fin.castAdd n₂ i) := by
  simp [prodFinFunEquiv_def]

@[simp] theorem prodFinFunEquiv_symm_snd {F : Type*} [Semiring F] {n₁ n₂ : ℕ}
    (z : Fin (n₁ + n₂) → F) (j : Fin n₂) :
    ((prodFinFunEquiv F n₁ n₂).symm z).2 j = z (Fin.natAdd n₁ j) := by
  simp [prodFinFunEquiv_def]

/-- Block-diagonal matrix `diag(G₁, G₂) : Matrix (Fin (k₁ + k₂)) (Fin (n₁ + n₂)) K`. -/
@[expose] def blockDiagMatrix {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    Matrix (Fin (k₁ + k₂)) (Fin (n₁ + n₂)) K :=
  (Matrix.fromBlocks G₁ 0 0 G₂).reindex finSumFinEquiv finSumFinEquiv

theorem blockDiagMatrix_def {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    blockDiagMatrix G₁ G₂ =
      (Matrix.fromBlocks G₁ 0 0 G₂).reindex finSumFinEquiv finSumFinEquiv := rfl

@[simp] theorem blockDiagMatrix_castAdd_castAdd {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (i : Fin k₁) (j : Fin n₁) :
    blockDiagMatrix G₁ G₂ (Fin.castAdd k₂ i) (Fin.castAdd n₂ j) = G₁ i j := by
  simp [blockDiagMatrix_def]

@[simp] theorem blockDiagMatrix_castAdd_natAdd {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (i : Fin k₁) (j : Fin n₂) :
    blockDiagMatrix G₁ G₂ (Fin.castAdd k₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [blockDiagMatrix_def]

@[simp] theorem blockDiagMatrix_natAdd_castAdd {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (i : Fin k₂) (j : Fin n₁) :
    blockDiagMatrix G₁ G₂ (Fin.natAdd k₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [blockDiagMatrix_def]

@[simp] theorem blockDiagMatrix_natAdd_natAdd {K : Type*} [Zero K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (i : Fin k₂) (j : Fin n₂) :
    blockDiagMatrix G₁ G₂ (Fin.natAdd k₁ i) (Fin.natAdd n₁ j) = G₂ i j := by
  simp [blockDiagMatrix_def]

/-- Horizontal concatenation `(G | 0) : Matrix (Fin k) (Fin (n₁ + n₂)) K`. -/
@[expose] def appendZeroCols {K : Type*} [Zero K] {k n₁ : ℕ}
    (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) :
    Matrix (Fin k) (Fin (n₁ + n₂)) K :=
  Matrix.of fun i j ↦ Sum.elim (G i) (fun _ ↦ (0 : K)) (finSumFinEquiv.symm j)

theorem appendZeroCols_def {K : Type*} [Zero K] {k n₁ : ℕ}
    (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) :
    appendZeroCols G n₂ =
      Matrix.of fun i j ↦ Sum.elim (G i) (fun _ ↦ (0 : K)) (finSumFinEquiv.symm j) := rfl

@[simp] theorem appendZeroCols_castAdd {K : Type*} [Zero K] {k n₁ : ℕ}
    (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) (i : Fin k) (j : Fin n₁) :
    appendZeroCols G n₂ i (Fin.castAdd n₂ j) = G i j := by
  simp [appendZeroCols_def]

@[simp] theorem appendZeroCols_natAdd {K : Type*} [Zero K] {k n₁ : ℕ}
    (G : Matrix (Fin k) (Fin n₁) K) (n₂ : ℕ) (i : Fin k) (j : Fin n₂) :
    appendZeroCols G n₂ i (Fin.natAdd n₁ j) = 0 := by
  simp [appendZeroCols_def]

/-- Horizontal concatenation `(Y₁ | Y₂) : Matrix (Fin r) (Fin (n₁ + n₂)) F`. -/
@[expose] def appendCols {F : Type*} {r n₁ n₂ : ℕ}
    (Y₁ : Matrix (Fin r) (Fin n₁) F) (Y₂ : Matrix (Fin r) (Fin n₂) F) :
    Matrix (Fin r) (Fin (n₁ + n₂)) F :=
  Matrix.of fun i j ↦ Sum.elim (Y₁ i) (Y₂ i) (finSumFinEquiv.symm j)

theorem appendCols_def {F : Type*} {r n₁ n₂ : ℕ}
    (Y₁ : Matrix (Fin r) (Fin n₁) F) (Y₂ : Matrix (Fin r) (Fin n₂) F) :
    appendCols Y₁ Y₂ = Matrix.of fun i j ↦ Sum.elim (Y₁ i) (Y₂ i) (finSumFinEquiv.symm j) := rfl

@[simp] theorem appendCols_castAdd {F : Type*} {r n₁ n₂ : ℕ}
    (Y₁ : Matrix (Fin r) (Fin n₁) F) (Y₂ : Matrix (Fin r) (Fin n₂) F)
    (i : Fin r) (j : Fin n₁) :
    appendCols Y₁ Y₂ i (Fin.castAdd n₂ j) = Y₁ i j := by
  simp [appendCols_def]

@[simp] theorem appendCols_natAdd {F : Type*} {r n₁ n₂ : ℕ}
    (Y₁ : Matrix (Fin r) (Fin n₁) F) (Y₂ : Matrix (Fin r) (Fin n₂) F)
    (i : Fin r) (j : Fin n₂) :
    appendCols Y₁ Y₂ i (Fin.natAdd n₁ j) = Y₂ i j := by
  simp [appendCols_def]

/-- Reindexing relation between `ofMatrix F (blockDiagMatrix G₁ G₂)` and the product-map
representation pulled back along `prodFinFunEquiv F n₁ n₂`. -/
theorem ofMatrix_blockDiagMatrix_eq_mapEquiv {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k₁ k₂ n₁ n₂ : ℕ} (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    ofMatrix F (blockDiagMatrix G₁ G₂) =
      (ofLinearMap K ((matrixToLinearMap F G₁).prodMap (matrixToLinearMap F G₂))).mapEquiv
        (prodFinFunEquiv F n₁ n₂) := by
  have hre : ofMatrix F (blockDiagMatrix G₁ G₂) =
      (ofMatrix F (Matrix.fromBlocks G₁ 0 0 G₂)).comap
        (LinearEquiv.funCongrLeft F F finSumFinEquiv) := by
    rw [blockDiagMatrix_def]
    exact (ofMatrix_reindex (F := F) (Matrix.fromBlocks G₁ 0 0 G₂)
      finSumFinEquiv finSumFinEquiv).symm
  rw [hre, ofMatrix_fromBlocks_eq_comap]
  refine ext_rk fun V ↦ ?_
  rw [comap_rk_apply, comap_rk_apply, mapEquiv_rk_apply, ← Submodule.map_comp]
  congr 1

end CoordinateSplitting

/-! ### 2. Cryptomorphisms and Flats -/

section Cryptomorphisms

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- `M.IsFlat V` agrees with being inclusion-maximal among subspaces of rank `M.rk V`. -/
theorem isFlat_iff_maximal_rk_eq (M : QMatroid F E) (V : Submodule F E) :
    M.IsFlat V ↔ Maximal (fun W : Submodule F E ↦ M.rk W = M.rk V) V := by
  refine ⟨fun hV ↦ ⟨rfl, fun W hW hVW ↦ ?_⟩, fun ⟨_, hmax⟩ x hx ↦ ?_⟩
  · by_contra hnot
    have hlt : V < W := lt_of_le_not_ge hVW hnot
    obtain ⟨x, hxW, hxV⟩ := IsConcreteLE.exists_of_lt hlt
    have hrk := hV x hxV
    have hle := M.rk_mono (sup_le hVW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW)))
    omega
  · have hlo := M.rk_mono (le_sup_left : V ≤ V ⊔ F ∙ x)
    by_contra hnot
    have heq : M.rk (V ⊔ F ∙ x) = M.rk V := by omega
    have hle := hmax heq le_sup_left
    exact hx (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))

/-- Two $q$-matroids with the same dependent subspaces are identical. -/
theorem ext_of_isDep_iff {M₁ M₂ : QMatroid F E} (h : ∀ V, M₁.IsDep V ↔ M₂.IsDep V) :
    M₁ = M₂ :=
  ext_of_isIndep_iff fun I ↦ by simpa [isDep_def] using not_congr (h I)

/-- Two $q$-matroids with the same circuits are identical. -/
theorem ext_of_isCircuit_iff {M₁ M₂ : QMatroid F E}
    (h : ∀ C, M₁.IsCircuit C ↔ M₂.IsCircuit C) : M₁ = M₂ := by
  refine ext_of_isDep_iff fun V ↦ ?_
  have hiff (M : QMatroid F E) : M.IsDep V ↔ ∃ C ≤ V, M.IsCircuit C :=
    ⟨fun hV ↦ hV.exists_isCircuit_le, fun ⟨C, hCV, hC⟩ hV ↦ hC.1 (hV.mono hCV)⟩
  rw [hiff M₁, hiff M₂]
  simp_rw [h]

/-- Two $q$-matroids with the same open subspaces are identical. -/
theorem ext_of_isOpen_iff {M₁ M₂ : QMatroid F E} (h : ∀ V, M₁.IsOpen V ↔ M₂.IsOpen V) :
    M₁ = M₂ := by
  refine ext_of_isIndep_iff fun I ↦ ?_
  have hiff (M : QMatroid F E) : M.IsIndep I ↔ ∀ O ≤ I, M.IsOpen O → O = ⊥ := by
    refine ⟨?_, fun hO ↦ ?_⟩
    · rintro hI O hOI ⟨S, hS, hO⟩
      rw [hO]
      exact eq_bot_iff.mpr (sSup_le fun C hCS ↦
        False.elim ((hS C hCS).1 (hI.mono ((le_sSup hCS).trans (hO ▸ hOI)))))
    · by_contra hdep
      obtain ⟨C, hCI, hC⟩ := ((M.isDep_def I).mpr hdep).exists_isCircuit_le
      have hCopen : M.IsOpen C :=
        ⟨{C}, fun D hD ↦ (Set.mem_singleton_iff.mp hD) ▸ hC, sSup_singleton.symm⟩
      exact M.not_isCircuit_bot (hO C hCI hCopen ▸ hC)
  rw [hiff M₁, hiff M₂]
  simp_rw [h]

end Cryptomorphisms

/-! ### 3. Matrix Representability Bridges on `Fin n → F` -/

section MatrixRepresentability

private lemma span_finBasis_eq {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) :
    let Y : Matrix (Fin (Module.finrank F V)) (Fin n) F :=
      Matrix.of fun i ↦ ((Module.finBasis F V) i : Fin n → F)
    Submodule.span F (Set.range Y) = V ∧ Y.rank = Module.finrank F V := by
  intro Y
  let b := Module.finBasis F V
  have hspan : Submodule.span F (Set.range Y) = V := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact (b i).2
    · have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • Y i := by
        have h := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
        change ↑(∑ i, b.repr ⟨v, hv⟩ i • b i) = v at h
        rw [Submodule.coe_sum] at h
        have hY : ∀ i, Y i = (b i : Fin n → F) := fun _ ↦ rfl
        simpa [Submodule.coe_smul, hY] using h.symm
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrk : Y.rank = Module.finrank F V := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Module.finrank F (Submodule.span F (Set.range Y)) = Module.finrank F V
    rw [hspan]
  exact ⟨hspan, hrk⟩

/-- Every subspace `V ≤ Fin n → F` is the row space of a full-row-rank matrix `Y` with
`Module.finrank F V` rows. -/
theorem exists_matrix_rowSpace_eq {F : Type*} [Field F] {n : ℕ}
    (V : Submodule F (Fin n → F)) :
    ∃ Y : Matrix (Fin (Module.finrank F V)) (Fin n) F,
      Y.rank = Module.finrank F V ∧ Submodule.span F (Set.range Y) = V :=
  ⟨Matrix.of fun i ↦ ((Module.finBasis F V) i : Fin n → F),
    (span_finBasis_eq V).2, (span_finBasis_eq V).1⟩

private lemma ofMatrix_rk_le_of_rowSpace_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r₁ r₂ n : ℕ} (G₁ : Matrix (Fin r₁) (Fin n) K) (G₂ : Matrix (Fin r₂) (Fin n) K)
    (hle : Submodule.span K (Set.range G₁.row) ≤ Submodule.span K (Set.range G₂.row))
    (V : Submodule F (Fin n → F)) :
    (ofMatrix F G₁).rk V ≤ (ofMatrix F G₂).rk V := by
  obtain ⟨Y, _, hY⟩ := exists_matrix_rowSpace_eq V
  rw [← hY, ofMatrix_rk_rowSpace, ofMatrix_rk_rowSpace]
  have hrow : ∀ i : Fin r₁, ∃ c : Fin r₂ → K, G₁ i = ∑ j : Fin r₂, c j • G₂ j := by
    intro i
    have hi : G₁.row i ∈ Submodule.span K (Set.range G₂.row) :=
      hle (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hi
    obtain ⟨c, hc⟩ := hi
    exact ⟨c, hc.symm⟩
  choose C hC using hrow
  have hmul : G₁ = Matrix.of C * G₂ := by
    ext i l
    have hi := congrFun (hC i) l
    simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  rw [hmul, Matrix.mul_assoc]
  exact Matrix.rank_mul_le_right _ _

/-- Two representing matrices over `K` with the same `K`-row space represent the same $q$-matroid
(in particular `M_G = M_{U G}` for invertible `U`). -/
theorem ofMatrix_eq_of_span_range_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r₁ r₂ n : ℕ} (G₁ : Matrix (Fin r₁) (Fin n) K) (G₂ : Matrix (Fin r₂) (Fin n) K)
    (hspan : Submodule.span K (Set.range G₁.row) = Submodule.span K (Set.range G₂.row)) :
    ofMatrix F G₁ = ofMatrix F G₂ :=
  ext_rk fun V ↦ le_antisymm
    (ofMatrix_rk_le_of_rowSpace_le G₁ G₂ hspan.le V)
    (ofMatrix_rk_le_of_rowSpace_le G₂ G₁ hspan.ge V)

/-- Every matrix representation `ofMatrix F G` admits a representing matrix with `M.rank` rows
and full row rank `M.rank`. -/
theorem exists_fullRowRank_ofMatrix_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {r n : ℕ} {M : QMatroid F (Fin n → F)} {G : Matrix (Fin r) (Fin n) K}
    (hM : M = ofMatrix F G) :
    ∃ G' : Matrix (Fin M.rank) (Fin n) K, G'.rank = M.rank ∧ M = ofMatrix F G' := by
  let R : Submodule K (Fin n → K) := Submodule.span K (Set.range G.row)
  have hdimR : Module.finrank K R = M.rank := by
    rw [hM, ofMatrix_rank, Matrix.rank_eq_finrank_span_row]
  let b := Module.finBasis K R
  let G' : Matrix (Fin M.rank) (Fin n) K :=
    Matrix.of fun i ↦ (b (Fin.cast hdimR.symm i) : Fin n → K)
  have hspan : Submodule.span K (Set.range G'.row) = R := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact (b (Fin.cast hdimR.symm i)).2
    · have hv_eq : v = ∑ i : Fin M.rank, b.repr ⟨v, hv⟩ (Fin.cast hdimR.symm i) • G'.row i := by
        have h := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
        change ↑(∑ i, b.repr ⟨v, hv⟩ i • b i) = v at h
        rw [Submodule.coe_sum] at h
        have hsum : (∑ i : Fin (Module.finrank K R), b.repr ⟨v, hv⟩ i • (b i : Fin n → K)) =
            ∑ i : Fin M.rank, b.repr ⟨v, hv⟩ (Fin.cast hdimR.symm i) • G'.row i :=
          Fintype.sum_equiv (finCongr hdimR) _ _ fun i ↦ by
            simp [G']
        simpa [Submodule.coe_smul] using h.symm.trans hsum
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrk : G'.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    rw [hspan, hdimR]
  exact ⟨G', hrk, hM.trans (ofMatrix_eq_of_span_range_eq G G' hspan.symm)⟩

private lemma toMatrix'_mulVec_eq {F : Type*} [Field F] {n : ℕ}
    (f : (Fin n → F) →ₗ[F] (Fin n → F)) (y : Fin n → F) :
    LinearMap.toMatrix' f *ᵥ y = f y := by
  change (Matrix.toLin' (LinearMap.toMatrix' f)) y = f y
  rw [Matrix.toLin'_toMatrix']

/-- On ground space `Fin n → F`, `M.IsRepresentable K` holds iff `M = ofMatrix F G` for some
matrix `G` over `K`. -/
theorem isRepresentable_iff_exists_eq_ofMatrix {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (M : QMatroid F (Fin n → F)) :
    M.IsRepresentable K ↔ ∃ (k : ℕ) (G : Matrix (Fin k) (Fin n) K), M = ofMatrix F G := by
  constructor
  · rintro ⟨k, G₀, ⟨e⟩⟩
    have hdim : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
    let eCast : (Fin (Module.finrank F (Fin n → F)) → F) ≃ₗ[F] (Fin n → F) :=
      LinearEquiv.funCongrLeft F F (finCongr hdim).symm
    let G₁ : Matrix (Fin k) (Fin n) K :=
      G₀.reindex (_root_.Equiv.refl (Fin k)) (finCongr hdim)
    have hG₁ : ofMatrix F G₁ = (ofMatrix F G₀).comap eCast.symm :=
      (ofMatrix_reindex (F := F) G₀ (_root_.Equiv.refl (Fin k)) (finCongr hdim)).symm
    let φ : (Fin n → F) ≃ₗ[F] (Fin n → F) := e.toLinearEquiv.trans eCast
    let Q : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' φ.toLinearMap
    have hQ : IsUnit Q := by
      let Qinv : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' φ.symm.toLinearMap
      refine ⟨⟨Q, Qinv, ?_, ?_⟩, rfl⟩
      · rw [← LinearMap.toMatrix'_comp, show φ.toLinearMap.comp φ.symm.toLinearMap =
          LinearMap.id by ext x i; simp, LinearMap.toMatrix'_id]
      · rw [← LinearMap.toMatrix'_comp, show φ.symm.toLinearMap.comp φ.toLinearMap =
          LinearMap.id by ext x i; simp, LinearMap.toMatrix'_id]
    let G : Matrix (Fin k) (Fin n) K := G₁ * Q.map (algebraMap F K)
    refine ⟨k, G, ext_rk fun V ↦ ?_⟩
    have heq : ofMatrix F G = (ofMatrix F G₁).comap φ := by
      have hmul := (ofMatrixMulRightEquiv (F := F) G₁ hQ).comap_eq
      rw [← hmul]
      refine ext_rk fun W ↦ ?_
      rw [comap_rk_apply, comap_rk_apply]
      congr 1
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe,
        ofMatrixMulRightEquiv_toLinearEquiv_apply, Q, toMatrix'_mulVec_eq]
    rw [heq, comap_rk_apply, hG₁, comap_rk_apply, ← Submodule.map_comp,
      show eCast.symm.toLinearMap.comp φ.toLinearMap = e.toLinearEquiv.toLinearMap by
        ext x i; simp [φ],
      e.map_rk]
  · rintro ⟨k, G, rfl⟩
    exact isRepresentable_ofMatrix G

end MatrixRepresentability

/-! ### 4. Paving $q$-Matroids and Rank-Weight Helpers -/

section Paving

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-matroid `M` is **paving** (`D-Pav`) if every circuit `C` has dimension at least
`M.rank`. -/
@[expose] def IsPaving (M : QMatroid F E) : Prop :=
  ∀ C : Submodule F E, M.IsCircuit C → M.rank ≤ Module.finrank F C

theorem isPaving_def (M : QMatroid F E) :
    IsPaving M ↔ ∀ C : Submodule F E, M.IsCircuit C → M.rank ≤ Module.finrank F C := Iff.rfl

/-- `M` is paving iff every dependent subspace has dimension at least `M.rank`. -/
theorem isPaving_iff_forall_isDep (M : QMatroid F E) :
    IsPaving M ↔ ∀ V : Submodule F E, M.IsDep V → M.rank ≤ Module.finrank F V := by
  refine ⟨fun h V hV ↦ ?_, fun h C hC ↦ h C hC.1⟩
  obtain ⟨C, hCV, hC⟩ := hV.exists_isCircuit_le
  exact (h C hC).trans (Submodule.finrank_mono hCV)

/-- Every circuit `C` of a $q$-matroid satisfies `M.rk C + 1 = Module.finrank F C`. -/
theorem isCircuit_rk_add_one_eq_finrank {M : QMatroid F E} {C : Submodule F E}
    (hC : M.IsCircuit C) : M.rk C + 1 = Module.finrank F C := by
  have hlt : M.rk C < Module.finrank F C := (M.isDep_iff_rk_lt_finrank C).mp hC.1
  obtain ⟨D, hDC, hdimD⟩ :=
    Submodule.exists_le_and_finrank_eq C (by omega : Module.finrank F C - 1 ≤ _)
  have hDlt : D < C := lt_of_le_of_ne hDC fun heq ↦ by subst heq; omega
  have hDind : M.IsIndep D := hC.2 D hDlt
  have hle : M.rk D ≤ M.rk C := M.rk_mono hDC
  rw [hDind.rk_eq_finrank] at hle
  omega

end Paving

section RankWeightSupport

/-- Given an `F`-linearly independent family `α : Fin k → K` and `v : Fin n → K` whose
`F`-support equals `span F (Set.range α)`, there exists a full-row-rank matrix
`Y : Matrix (Fin k) (Fin n) F` such that `α ᵥ* (Y.map (algebraMap F K)) = v`. -/
theorem exists_matrix_of_colSupport_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k n : ℕ} {α : Fin k → K} (hα : LinearIndependent F α) {v : Fin n → K}
    (hsupp : RankMetric.colSupport F K v = Submodule.span F (Set.range α)) :
    ∃ Y : Matrix (Fin k) (Fin n) F,
      Y.rank = k ∧ α ᵥ* (Y.map (algebraMap F K)) = v := by
  let S : Submodule F K := Submodule.span F (Set.range α)
  let b : Module.Basis (Fin k) F S := Module.Basis.span hα
  have hvmem : ∀ j : Fin n, v j ∈ S := fun j ↦ by
    change v j ∈ Submodule.span F (Set.range α)
    rw [← hsupp, RankMetric.colSupport_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Y : Matrix (Fin k) (Fin n) F := Matrix.of fun i j ↦ b.repr ⟨v j, hvmem j⟩ i
  have hv_eq : α ᵥ* (Y.map (algebraMap F K)) = v := by
    ext j
    have hsum := congrArg Subtype.val (b.sum_repr ⟨v j, hvmem j⟩)
    change ↑(∑ i, b.repr ⟨v j, hvmem j⟩ i • b i) = v j at hsum
    rw [Submodule.coe_sum] at hsum
    have hb : ∀ i : Fin k, (b i : K) = α i := fun i ↦
      congrArg Subtype.val (Module.Basis.span_apply hα i)
    simp only [Submodule.coe_smul, Algebra.smul_def, hb] at hsum
    simpa [Matrix.vecMul, dotProduct, Y, mul_comm] using hsum
  have hspanY : Submodule.span F (Set.range Y.col) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hc_mem : (∑ i : Fin k, c i • α i) ∈ RankMetric.colSupport F K v := by
      rw [hsupp]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [RankMetric.colSupport_def, Submodule.mem_span_range_iff_exists_fun] at hc_mem
    obtain ⟨d, hd⟩ := hc_mem
    have hsum : (∑ j : Fin n, d j • v j) = ∑ i : Fin k, (∑ j : Fin n, d j * Y i j) • α i := by
      calc ∑ j : Fin n, d j • v j
          = ∑ j : Fin n, d j • ∑ i : Fin k, Y i j • α i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hvj := congrFun hv_eq j
              simp only [Matrix.vecMul, dotProduct, Matrix.map_apply] at hvj
              rw [← hvj]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Algebra.smul_def, mul_comm]
        _ = ∑ i : Fin k, (∑ j : Fin n, d j * Y i j) • α i := by
              simp_rw [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_smul]
    have hcoeff := Fintype.linearIndependent_iff.mp hα
      (fun i ↦ c i - ∑ j : Fin n, d j * Y i j) (by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← hsum, hd, sub_self])
    have hc_eq : c = ∑ j : Fin n, d j • Y.col j := by
      ext i
      have hi := hcoeff i
      rw [sub_eq_zero] at hi
      simp [hi, Matrix.col_apply, smul_eq_mul]
    rw [hc_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrk : Y.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    rw [hspanY, finrank_top, Module.finrank_fin_fun]
  exact ⟨Y, hrk, hv_eq⟩

end RankWeightSupport

end Papers.arxiv_2211_11626
