module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ahmadi-Asl, "An Efficient Randomized
   Fixed-Precision Algorithm for Tensor Singular Value Decomposition", arXiv:2207.08307 (v11),
   https://arxiv.org/abs/2207.08307. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2207_08307.Preliminaries

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tubal Singular Value Decomposition, Tubal QR, and Subspace Iteration

Third-order tubal rank and nonzero tube counts, full and truncated tubal singular value
decompositions (t-SVD) via conjugate-symmetric half-spectrum Fourier SVD, the Kilmer–Martin
Eckart–Young best low-tubal-rank approximation theorem, full and economy tubal QR decompositions
(t-QR) and orthogonalization (`tubalOrth`) with `I_3 = 1` matrix specializations, two-stage
compressed t-SVD recovery with Pythagorean error splitting, and subspace power iteration,
formalized under standard Lean axioms.

## Main declarations

* **Tubal rank**: `nonzeroTubeCount`, `tubalRank`, `tubalRank_eq_zero_iff`,
  `tubalRank_transposeTensor`, `tubalRank_tProd_le_left`, `tubalRank_tProd_le_right`,
  `tubalRank_le_nonzeroTubeCount_of_factorization`, `isLeast_tubalRank_factorization`,
  `isLeast_nonzeroTubeCount_factorization`.
* **t-SVD and Eckart–Young optimality**: `IsFullTSVD`, `IsCompactTSVD`, `fullTSVDFactors`,
  `isFullTSVD_fullTSVDFactors`, `exists_isFullTSVD`, `truncatedTSVDFactors`, `truncatedTSVD`,
  `isCompactTSVD_truncatedTSVDFactors`, `truncatedTSVDFactors_halfSpectrum_conj`,
  `tubalRank_truncatedTSVD_le`, `mul_tubalFrobNorm_sub_truncatedTSVD_sq`,
  `tubalFrobNorm_sub_truncatedTSVD_le`, `truncatedTSVD_eq_self_of_tubalRank_le`,
  `exists_isCompactTSVD_tubalRank`.
* **t-QR, `tubalOrth`, and `I_3 = 1` specialization**: `IsUpperTrapezoidalTensor`,
  `IsUpperTriangularTensor`, `IsFullTQR`, `IsThinTQR`, `fullTQRFactors`, `isFullTQR_fullTQRFactors`,
  `exists_isFullTQR`, `thinTQRFactors`, `isThinTQR_thinTQRFactors`, `tubalOrth`,
  `isPartiallyOrthogonalTensor_tubalOrth`, `exists_mulVec_fftTensor_tubalOrth`,
  `range_fftTensor_tubalOrth_eq_of_rank_eq`, `isThinTQR_fin_one_iff`, `isFullTSVD_fin_one_iff`.
* **Compressed t-SVD, power iteration, and witness**: `isCompactTSVD_tProd_left`,
  `tubalFrobNorm_sub_compressed_tsvd_le`, `tubalFrobNorm_sub_compressed_tsvd_sq`,
  `powerIterTensor`, `powerIterTensor_eq_general_of_isCompactTSVD`,
  `powerIterTensor_eq_of_isCompactTSVD`, `powerIterTensor_eq_truncatedTSVDFactors`,
  `not_powerIterTensor_eq_odd_pow_of_asymmetric_fdiag`, `singularValues_fftTensor_powerIterTensor`,
  `tubalDecompositions_witness_3x2x3`.

## Source correspondence

* `main.tex` (`arXiv:2207.08307v11`), Section II (`\label{Sec:TSVD}`,
  lines 283–370):
  * Line 286 (tubal rank, nonzero tubes, and least-squares optimality): `nonzeroTubeCount`,
    `tubalRank`, `isLeast_tubalRank_factorization`, `isLeast_nonzeroTubeCount_factorization`,
    `mul_tubalFrobNorm_sub_truncatedTSVD_sq`, `tubalFrobNorm_sub_truncatedTSVD_le`.
  * Eqs.,,, and Algorithm 2
    (`\label{ALG:t-SVD}`, lines 295–338): `IsFullTSVD`, `IsCompactTSVD`, `fullTSVDFactors`,
    `truncatedTSVDFactors`, `truncatedTSVD`, `isCompactTSVD_truncatedTSVDFactors`,
    `truncatedTSVDFactors_halfSpectrum_conj`.
  * Eq. and t-QR / `orth(X)` / `I_3 = 1` (lines 340–349): `IsFullTQR`,
    `IsThinTQR`, `fullTQRFactors`, `thinTQRFactors`, `tubalOrth`, `isThinTQR_fin_one_iff`,
    `isFullTSVD_fin_one_iff`.
  * Eq. and two-stage compressed t-SVD (lines 352–357):
    `isCompactTSVD_tProd_left`, `tubalFrobNorm_sub_compressed_tsvd_le`,
    `tubalFrobNorm_sub_compressed_tsvd_sq`.
  * Subspace power iteration `Y = (X * X^T)^q * X = U * S^{2q+1} * V^T` (line 358):
    `powerIterTensor`, `powerIterTensor_eq_general_of_isCompactTSVD`,
    `powerIterTensor_eq_of_isCompactTSVD`, `powerIterTensor_eq_truncatedTSVDFactors`,
    `not_powerIterTensor_eq_odd_pow_of_asymmetric_fdiag`,
    `singularValues_fftTensor_powerIterTensor`.

## Formalization Notes

* In Section II, Eq. (`\label{tmodel}`, line 299), `\underline{\mathbf{V}} \in
  \mathbb{R}^{R \times I_2 \times I_3}` is written alongside `\underline{\mathbf{X}} =
  \underline{\mathbf{U}} * \underline{\mathbf{S}} * \underline{\mathbf{V}}^T`, whereas Algorithm 2
  (`\label{ALG:t-SVD}`, line 324) uses the conforming dimension `\underline{\mathbf{V}}_R \in
  \mathbb{R}^{I_2 \times R \times I_3}`. `IsCompactTSVD` and `truncatedTSVDFactors` follow
  Algorithm 2 (`I_2 \times R \times I_3`) with `IsPartiallyOrthogonalTensor` on rectangular factors.
* In Section II (line 358), `(\underline{\mathbf{X}} * \underline{\mathbf{X}}^T)^q *
  \underline{\mathbf{X}} = \underline{\mathbf{U}} * \underline{\mathbf{S}}^{2q+1} *
  \underline{\mathbf{V}}^T` holds unconditionally for the Algorithm 2 t-SVD
  (`powerIterTensor_eq_truncatedTSVDFactors`), whereas for an arbitrary f-diagonal factorization
  `\underline{\mathbf{X}} = \underline{\mathbf{U}} * \underline{\mathbf{S}} *
  \underline{\mathbf{V}}^T` (`\eqref{tmodel}`) with `\underline{\mathbf{S}}^T \ne
  \underline{\mathbf{S}}` it requires `\underline{\mathbf{S}}^T = \underline{\mathbf{S}}`
  (`not_powerIterTensor_eq_odd_pow_of_asymmetric_fdiag`).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2207_08307

/-! ### 1. Nonzero tube count and Kilmer–Martin tubal rank -/

/-- Number of nonzero mode-3 fibers (tubes) `S(i, j, :) \neq 0` of a third-order tensor. -/
noncomputable def nonzeroTubeCount {I₁ I₂ I₃ : ℕ} (S : TubalTensor I₁ I₂ I₃) : ℕ :=
  by classical exact (Finset.univ.filter fun p : Fin I₁ × Fin I₂ ↦ tube S p.1 p.2 ≠ 0).card
theorem nonzeroTubeCount_def {I₁ I₂ I₃ : ℕ} [DecidableEq ℝ] (S : TubalTensor I₁ I₂ I₃) :
    nonzeroTubeCount S =
      (Finset.univ.filter fun p : Fin I₁ × Fin I₂ ↦ tube S p.1 p.2 ≠ 0).card := by
  unfold nonzeroTubeCount; convert rfl
@[simp, grind =] theorem nonzeroTubeCount_zero (I₁ I₂ I₃ : ℕ) :
    nonzeroTubeCount (0 : TubalTensor I₁ I₂ I₃) = 0 := by
  classical
  rw [nonzeroTubeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; simp only [ne_eq, Decidable.not_not]; ext k; rfl
@[simp] theorem nonzeroTubeCount_eq_zero_iff {I₁ I₂ I₃ : ℕ} {S : TubalTensor I₁ I₂ I₃} :
    nonzeroTubeCount S = 0 ↔ S = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ nonzeroTubeCount_zero I₁ I₂ I₃⟩
  rw [nonzeroTubeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  ext k i j; have hij : ¬ tube S i j ≠ 0 := h (Finset.mem_univ (i, j))
  rw [Decidable.not_not] at hij; exact congrFun hij k
@[simp] theorem nonzeroTubeCount_transposeTensor {I₁ I₂ I₃ : ℕ} (S : TubalTensor I₁ I₂ I₃) :
    nonzeroTubeCount (transposeTensor S) = nonzeroTubeCount S := by
  classical
  rw [nonzeroTubeCount_def, nonzeroTubeCount_def]
  refine Finset.card_bij (fun (p : Fin I₂ × Fin I₁) _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) ?_
  · intro ⟨j, i⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hp ⊢
    intro h0; apply hp; ext k; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
    simpa [tube_apply, transposeTensor_apply] using congrFun h0 (-k)
  · rintro ⟨i, j⟩ hp; refine ⟨(j, i), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hp ⊢
    intro h0; apply hp; ext k; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
    simpa [tube_apply, transposeTensor_apply] using congrFun h0 (-k)

private lemma tube_eq_zero_iff_fftTensor {I₁ I₂ I₃ : ℕ} (S : TubalTensor I₁ I₂ I₃)
    (i : Fin I₁) (j : Fin I₂) :
    tube S i j = 0 ↔ ∀ k : Fin I₃, fftTensor S k i j = 0 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hval : ∀ t : Fin I₃, S t i j = 0 := fun t ↦ congrFun h t
    simp [fftTensor_apply, hval]
  · ext t
    have hrec := congrFun (congrFun (congrFun (reTensor_ifftComplexTensor_fftTensor S) t) i) j
    rw [tube_apply, ← hrec, reTensor_apply, ifftComplexTensor_apply]
    simp only [h, mul_zero, Finset.sum_const_zero, Complex.zero_re, Pi.zero_apply]

/-- For an f-diagonal tensor `S`, `nonzeroTubeCount S` equals the count of nonzero diagonal
tubes. -/
theorem nonzeroTubeCount_eq_diag_of_isFDiagonalTensor {I₁ I₂ I₃ : ℕ} [DecidableEq ℝ]
    {S : TubalTensor I₁ I₂ I₃} (hS : IsFDiagonalTensor S) :
    nonzeroTubeCount S =
      (Finset.univ.filter fun r : Fin (min I₁ I₂) ↦
        tube S (Fin.castLE (min_le_left I₁ I₂) r)
          (Fin.castLE (min_le_right I₁ I₂) r) ≠ 0).card := by
  rw [nonzeroTubeCount_def]; symm
  refine Finset.card_bij
    (fun (r : Fin (min I₁ I₂)) _ ↦
      (Fin.castLE (min_le_left I₁ I₂) r, Fin.castLE (min_le_right I₁ I₂) r))
    (fun r hr ↦ by simpa using hr)
    (fun r₁ _ r₂ _ h ↦ Fin.castLE_injective (min_le_left I₁ I₂) (congrArg Prod.fst h)) ?_
  rintro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hij : (i : ℕ) = (j : ℕ) := by by_contra hne; apply hp; ext k; exact hS k i j hne
  let r : Fin (min I₁ I₂) := ⟨i, Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩⟩
  have hi : Fin.castLE (min_le_left I₁ I₂) r = i := Fin.ext rfl
  have hj : Fin.castLE (min_le_right I₁ I₂) r = j := Fin.ext hij
  exact ⟨r, by simpa [hi, hj] using hp, Prod.ext hi hj⟩

/-- An f-diagonal tensor in `\mathbb{R}^{I_1 \times I_2 \times I_3}` has at most `\min(I_1, I_2)`
nonzero tubes. -/
theorem nonzeroTubeCount_le_min_of_isFDiagonalTensor {I₁ I₂ I₃ : ℕ}
    {S : TubalTensor I₁ I₂ I₃} (hS : IsFDiagonalTensor S) :
    nonzeroTubeCount S ≤ min I₁ I₂ := by
  classical rw [nonzeroTubeCount_eq_diag_of_isFDiagonalTensor hS]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The Kilmer–Martin tubal rank `\mathrm{rank}_t(X) = \max_{k} \mathrm{rank}(\widehat{X}_k)` of a
third-order tensor `X \in \mathbb{R}^{I_1 \times I_2 \times I_3}`. -/
noncomputable def tubalRank {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) : ℕ :=
  Finset.univ.sup fun k : Fin I₃ ↦ (fftTensor X k).rank
theorem tubalRank_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalRank X = Finset.univ.sup fun k : Fin I₃ ↦ (fftTensor X k).rank := rfl
/-- Every Fourier frontal slice `\widehat{X}_k` has matrix rank at most `tubalRank X`. -/
theorem rank_fftTensor_le_tubalRank {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    (fftTensor X k).rank ≤ tubalRank X :=
  Finset.le_sup (f := fun m : Fin I₃ ↦ (fftTensor X m).rank) (Finset.mem_univ k)
/-- `tubalRank X \le R` if and only if every Fourier slice has matrix rank at most `R`. -/
theorem tubalRank_le_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃} {R : ℕ} :
    tubalRank X ≤ R ↔ ∀ k : Fin I₃, (fftTensor X k).rank ≤ R := by simp [tubalRank_def]
@[simp, grind =] theorem tubalRank_zero (I₁ I₂ I₃ : ℕ) :
    tubalRank (0 : TubalTensor I₁ I₂ I₃) = 0 := by
  have h0 : fftTensor (0 : TubalTensor I₁ I₂ I₃) = 0 := by ext k i j; simp [fftTensor_apply]
  simp [tubalRank_def, h0]
/-- `tubalRank X = 0` if and only if `X = 0`. -/
@[simp] theorem tubalRank_eq_zero_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃} :
    tubalRank X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tubalRank_zero I₁ I₂ I₃⟩
  have hle : tubalRank X ≤ 0 := h.le; rw [tubalRank_le_iff] at hle
  apply fftTensor_injective; ext k i j
  have hlin : (fftTensor X k).mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hle k)))
  simpa [Matrix.mulVec_single, fftTensor_apply] using
    congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i
/-- The tubal rank of `X \in \mathbb{R}^{I_1 \times I_2 \times I_3}` is at most `\min(I_1, I_2)`. -/
theorem tubalRank_le_min {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalRank X ≤ min I₁ I₂ := by
  rw [tubalRank_le_iff]; intro k
  exact le_min (by simpa using (fftTensor X k).rank_le_card_height)
    (by simpa using (fftTensor X k).rank_le_card_width)
/-- Tensor transposition preserves tubal rank. -/
@[simp] theorem tubalRank_transposeTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalRank (transposeTensor X) = tubalRank X := by
  rw [tubalRank_def, tubalRank_def]
  exact Finset.sup_congr rfl fun k _ ↦ by rw [fftTensor_transposeTensor, Matrix.rank_conjTranspose]
/-- Submultiplicativity of tubal rank on the left factor: `tubalRank (tProd X Y) ≤ tubalRank X`. -/
theorem tubalRank_tProd_le_left {I₁ I₂ I₄ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tubalRank (tProd X Y) ≤ tubalRank X := by
  rw [tubalRank_le_iff]; intro k; rw [fftTensor_tProd]
  exact (Matrix.rank_mul_le_left _ _).trans (rank_fftTensor_le_tubalRank X k)
/-- Submultiplicativity of tubal rank on the right factor: `tubalRank (tProd X Y) ≤ tubalRank Y`. -/
theorem tubalRank_tProd_le_right {I₁ I₂ I₄ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tubalRank (tProd X Y) ≤ tubalRank Y := by
  rw [tubalRank_le_iff]; intro k; rw [fftTensor_tProd]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_fftTensor_le_tubalRank Y k)
/-- Any t-product `X * Y` with inner mode dimension `R` has `tubalRank (tProd X Y) ≤ R`. -/
theorem tubalRank_tProd_le_inner {I₁ R I₂ I₃ : ℕ}
    (X : TubalTensor I₁ R I₃) (Y : TubalTensor R I₂ I₃) :
    tubalRank (tProd X Y) ≤ R :=
  (tubalRank_tProd_le_left X Y).trans ((tubalRank_le_min X).trans (min_le_right I₁ R))

/-- At each frequency slice `k`, the rank of `\widehat{S}_k` for an f-diagonal tensor `S` is at
most `nonzeroTubeCount S`. -/
theorem rank_fftTensor_le_nonzeroTubeCount_of_isFDiagonalTensor {I₁ I₂ I₃ : ℕ}
    {S : TubalTensor I₁ I₂ I₃} (hS : IsFDiagonalTensor S) (k : Fin I₃) :
    (fftTensor S k).rank ≤ nonzeroTubeCount S := by
  classical
  let A := fftTensor S k
  let supp : Finset (Fin I₁) := Finset.univ.filter fun i : Fin I₁ ↦ ∃ j : Fin I₂, A i j ≠ 0
  let B : Finset (Fin I₁ → ℂ) := supp.image fun i : Fin I₁ ↦ Pi.single i (1 : ℂ)
  let W : Submodule ℂ (Fin I₁ → ℂ) := Submodule.span ℂ (B : Set (Fin I₁ → ℂ))
  have hrange : LinearMap.range A.mulVecLin ≤ W := by
    rintro _ ⟨v, rfl⟩
    have hexp : A.mulVecLin v = ∑ i ∈ supp, (A.mulVecLin v i) • Pi.single i (1 : ℂ) := by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          Decidable.not_not] at hi
        simp [Matrix.mulVec, dotProduct, hi]
    rw [hexp]
    exact Submodule.sum_mem W fun i hi ↦ Submodule.smul_mem W _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  have hW_dim : Module.finrank ℂ W ≤ supp.card :=
    (finrank_span_finset_le_card B).trans Finset.card_image_le
  have hcard : supp.card ≤ nonzeroTubeCount S := by
    rcases Nat.eq_zero_or_pos I₂ with rfl | hI₂
    · have hempty : supp = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
        let ⟨j, _⟩ := (Finset.mem_filter.mp hi).2; j.elim0
      simp [hempty]
    · rw [nonzeroTubeCount_def]
      refine Finset.card_le_card_of_injOn
        (fun i : Fin I₁ ↦ (i, if hi : (i : ℕ) < I₂ then ⟨i, hi⟩ else ⟨0, hI₂⟩)) ?_
        (fun i₁ _ i₂ _ h ↦ congrArg Prod.fst h)
      intro i hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hij : (i : ℕ) = (j : ℕ) := by
        by_contra hne; exact hj (isFDiagonalTensor_iff_fftTensor.mp hS k i j hne)
      have hi₂ : (i : ℕ) < I₂ := hij ▸ j.2
      have hj_eq : (⟨i, hi₂⟩ : Fin I₂) = j := Fin.ext hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dite_eq_left hi₂, hj_eq]
      exact fun h0 ↦ hj ((tube_eq_zero_iff_fftTensor S i j).mp h0 k)
  exact (Submodule.finrank_mono hrange).trans (hW_dim.trans hcard)

/-- For an f-diagonal tensor `S`, `tubalRank S ≤ nonzeroTubeCount S`. -/
theorem tubalRank_le_nonzeroTubeCount_of_isFDiagonalTensor {I₁ I₂ I₃ : ℕ}
    {S : TubalTensor I₁ I₂ I₃} (hS : IsFDiagonalTensor S) :
    tubalRank S ≤ nonzeroTubeCount S :=
  tubalRank_le_iff.mpr (rank_fftTensor_le_nonzeroTubeCount_of_isFDiagonalTensor hS)

/-- In any f-diagonal factorization `X = U * S * V^T` with `S : TubalTensor R R I₃`, the tubal
rank of `X` is bounded by `nonzeroTubeCount S` and by `R`. -/
theorem tubalRank_le_nonzeroTubeCount_of_factorization {I₁ I₂ R I₃ : ℕ}
    {X : TubalTensor I₁ I₂ I₃} {U : TubalTensor I₁ R I₃}
    {S : TubalTensor R R I₃} {V : TubalTensor I₂ R I₃}
    (hS : IsFDiagonalTensor S) (hX : X = tProd (tProd U S) (transposeTensor V)) :
    tubalRank X ≤ nonzeroTubeCount S ∧ nonzeroTubeCount S ≤ R :=
  ⟨hX ▸ (tubalRank_tProd_le_left _ _).trans ((tubalRank_tProd_le_right U S).trans
    (tubalRank_le_nonzeroTubeCount_of_isFDiagonalTensor hS)),
   by simpa using nonzeroTubeCount_le_min_of_isFDiagonalTensor hS⟩

/-! ### 2. Conjugate-symmetric half-spectrum lifting, t-SVD, and Eckart–Young theorem -/

private lemma lt_halfSpectrumCount_of_neg_eq_self {I₃ : ℕ} {k : Fin I₃} (hk : -k = k) :
    (k : ℕ) < halfSpectrumCount I₃ := by
  have hk_lt := k.isLt; rw [halfSpectrumCount_def]
  by_cases hk0 : (k : ℕ) = 0
  · omega
  · have hneg : ((-k : Fin I₃) : ℕ) = I₃ - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    have heq : I₃ - (k : ℕ) = (k : ℕ) := by simpa [hneg] using congrArg Fin.val hk
    omega

private lemma halfSpectrumExtend_of_lt {m n I₃ : ℕ}
    (F : Fin I₃ → Matrix (Fin m) (Fin n) ℂ) {k : Fin I₃} (hk : (k : ℕ) < halfSpectrumCount I₃) :
    halfSpectrumExtend F k = F k := dite_eq_left hk
private lemma halfSpectrumExtend_of_not_lt {m n I₃ : ℕ}
    (F : Fin I₃ → Matrix (Fin m) (Fin n) ℂ) {k : Fin I₃}
    (hk : ¬ (k : ℕ) < halfSpectrumCount I₃) :
    halfSpectrumExtend F k =
      (F ⟨I₃ - k, by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩).map
        (starRingEnd ℂ) := dite_eq_right hk

private lemma isConjSymmetric_halfSpectrumExtend {m n I₃ : ℕ}
    {F : Fin I₃ → Matrix (Fin m) (Fin n) ℂ}
    (hself : ∀ k : Fin I₃, -k = k → F k = (F k).map (starRingEnd ℂ)) :
    IsConjSymmetric (halfSpectrumExtend F) := by
  intro k; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  by_cases hself_k : -k = k
  · have hk_lt : (k : ℕ) < halfSpectrumCount I₃ := lt_halfSpectrumCount_of_neg_eq_self hself_k
    rw [hself_k, halfSpectrumExtend_of_lt F hk_lt, ← hself k hself_k]
  · have hk0 : (k : ℕ) ≠ 0 := fun h0 ↦ by
      have hkz : k = 0 := Fin.ext h0; subst hkz; exact hself_k neg_zero
    have hneg_val : ((-k : Fin I₃) : ℕ) = I₃ - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    have h2k : 2 * (k : ℕ) ≠ I₃ := fun h2 ↦ hself_k (Fin.ext (by omega))
    rcases lt_or_ge (k : ℕ) (halfSpectrumCount I₃) with hk_lt | hk_ge
    · have hneg_ge : ¬ ((-k : Fin I₃) : ℕ) < halfSpectrumCount I₃ := by
        rw [hneg_val, halfSpectrumCount_def] at *; have := k.isLt; omega
      have hsub_sub : (⟨I₃ - ((-k : Fin I₃) : ℕ),
          by have := (-k).isLt; rw [halfSpectrumCount_def] at hneg_ge; omega⟩ : Fin I₃) = k := by
        ext; have := k.isLt; dsimp; omega
      rw [halfSpectrumExtend_of_not_lt F hneg_ge, halfSpectrumExtend_of_lt F hk_lt, hsub_sub]
    · have hk_not_lt : ¬ (k : ℕ) < halfSpectrumCount I₃ := not_lt.mpr hk_ge
      have hneg_lt : ((-k : Fin I₃) : ℕ) < halfSpectrumCount I₃ :=
        hneg_val ▸ (sub_lt_halfSpectrumCount hk_ge).1
      have hneg_eq : (⟨I₃ - (k : ℕ),
          by have := k.isLt; rw [halfSpectrumCount_def] at hk_not_lt; omega⟩ : Fin I₃) = -k :=
        Fin.ext hneg_val.symm
      rw [halfSpectrumExtend_of_lt F hneg_lt, halfSpectrumExtend_of_not_lt F hk_not_lt, hneg_eq]
      ext i j; simp

private lemma fftTensor_eq_map_re_of_neg_eq_self {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {k : Fin I₃} (hk : -k = k) :
    fftTensor X k = ((fftTensor X k).map Complex.re).map Complex.ofReal := by
  have hconj : (fftTensor X k).map (starRingEnd ℂ) = fftTensor X k := by
    rw [← fftTensor_neg X k, hk]
  ext i j
  have hij : starRingEnd ℂ (fftTensor X k i j) = fftTensor X k i j := by
    simpa using congrFun (congrFun hconj i) j
  exact Complex.ext rfl (by simpa using Complex.conj_eq_iff_im.mp hij)

private lemma map_ofReal_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hUU : Uᵀ * U = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  ext i j; have h1 := congrFun (congrFun hUU i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Matrix.one_apply] at h1 ⊢
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte] at h1 ⊢; exact_mod_cast h1
  · simp only [hij, ↓reduceIte] at h1 ⊢; exact_mod_cast h1

private lemma map_conj_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    U.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU]
  have hmap : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) =
      (Uᴴ * U).map (starRingEnd ℂ) := by ext i j; simp [Matrix.mul_apply]
  rw [hmap, hUU]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma isUnitaryFullSVD_map_ofReal {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix.unitaryGroup (Fin m) ℝ}
    {σ : Fin (min m n) → ℝ} {V : Matrix.unitaryGroup (Fin n) ℝ}
    (h : Matrix.IsUnitaryFullSVD A U σ V) :
    Matrix.IsUnitaryFullSVD (A.map Complex.ofReal)
      ⟨(U : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup U.2⟩ σ
      ⟨(V : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup V.2⟩ := by
  obtain ⟨hσ, hanti, hA⟩ := h; refine ⟨hσ, hanti, ?_⟩
  conv_lhs => rw [hA]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Matrix.rectDiagMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; split_ifs <;> simp

/-- Full tubal singular value decomposition predicate `X = U * S * V^T` with square orthogonal
factors `U, V` and f-diagonal middle factor `S`. -/
def IsFullTSVD {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (U : TubalTensor I₁ I₁ I₃) (S : TubalTensor I₁ I₂ I₃) (V : TubalTensor I₂ I₂ I₃) : Prop :=
  IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
    X = tProd (tProd U S) (transposeTensor V)
theorem isFullTSVD_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (U : TubalTensor I₁ I₁ I₃) (S : TubalTensor I₁ I₂ I₃) (V : TubalTensor I₂ I₂ I₃) :
    IsFullTSVD X U S V ↔
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
        X = tProd (tProd U S) (transposeTensor V) := Iff.rfl
@[simp, grind =] theorem isFullTSVD_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃}
    {U : TubalTensor I₁ I₁ I₃} {S : TubalTensor I₁ I₂ I₃} {V : TubalTensor I₂ I₂ I₃} :
    IsFullTSVD X U S V ↔
      IsOrthogonalTensor U ∧ IsOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
        X = tProd (tProd U S) (transposeTensor V) := Iff.rfl

/-- Compact or rank-`R` tubal singular value decomposition predicate `X = U * S * V^T` with
partially orthogonal `U \in \mathbb{R}^{I_1 \times R \times I_3}`,
`V \in \mathbb{R}^{I_2 \times R \times I_3}`, and f-diagonal `S`. -/
def IsCompactTSVD {I₁ I₂ R I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃) : Prop :=
  IsPartiallyOrthogonalTensor U ∧ IsPartiallyOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
    X = tProd (tProd U S) (transposeTensor V)
theorem isCompactTSVD_def {I₁ I₂ R I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃) :
    IsCompactTSVD X U S V ↔
      IsPartiallyOrthogonalTensor U ∧ IsPartiallyOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
        X = tProd (tProd U S) (transposeTensor V) := Iff.rfl
@[simp, grind =] theorem isCompactTSVD_iff {I₁ I₂ R I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃}
    {U : TubalTensor I₁ R I₃} {S : TubalTensor R R I₃} {V : TubalTensor I₂ R I₃} :
    IsCompactTSVD X U S V ↔
      IsPartiallyOrthogonalTensor U ∧ IsPartiallyOrthogonalTensor V ∧ IsFDiagonalTensor S ∧
        X = tProd (tProd U S) (transposeTensor V) := Iff.rfl

/-- At every frequency `k`, `fftTensor X k` admits a full unitary SVD whose factors are real
(fixed by entrywise complex conjugation) whenever `-k = k`. -/
theorem exists_conjSymm_slice_svd {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    ∃ p : Matrix.unitaryGroup (Fin I₁) ℂ × Matrix.unitaryGroup (Fin I₂) ℂ ×
        (Fin (min I₁ I₂) → ℝ),
      Matrix.IsUnitaryFullSVD (fftTensor X k) p.1 p.2.2 p.2.1 ∧
      (-k = k →
        (p.1 : Matrix (Fin I₁) (Fin I₁) ℂ) =
          (p.1 : Matrix (Fin I₁) (Fin I₁) ℂ).map (starRingEnd ℂ) ∧
        (p.2.1 : Matrix (Fin I₂) (Fin I₂) ℂ) =
          (p.2.1 : Matrix (Fin I₂) (Fin I₂) ℂ).map (starRingEnd ℂ)) := by
  classical
  by_cases hk : -k = k
  · obtain ⟨U_re, V_re, σ_re, hSVD_re, _⟩ :=
      Matrix.exists_unitary_full_svd ((fftTensor X k).map Complex.re)
    let U_c : Matrix.unitaryGroup (Fin I₁) ℂ :=
      ⟨(U_re : Matrix (Fin I₁) (Fin I₁) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup U_re.2⟩
    let V_c : Matrix.unitaryGroup (Fin I₂) ℂ :=
      ⟨(V_re : Matrix (Fin I₂) (Fin I₂) ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup V_re.2⟩
    have hSVD_c : Matrix.IsUnitaryFullSVD (fftTensor X k) U_c σ_re V_c := by
      rw [fftTensor_eq_map_re_of_neg_eq_self X hk]; exact isUnitaryFullSVD_map_ofReal hSVD_re
    exact ⟨(U_c, V_c, σ_re), hSVD_c, fun _ ↦ ⟨by ext i j; simp [U_c], by ext i j; simp [V_c]⟩⟩
  · obtain ⟨U_c, V_c, σ_c, hSVD_c, _⟩ := Matrix.exists_unitary_full_svd (fftTensor X k)
    exact ⟨(U_c, V_c, σ_c), hSVD_c, fun hcontra ↦ absurd hcontra hk⟩

/-- Canonical full t-SVD factor triple `(U, S, V)` constructed by half-spectrum conjugate-symmetric
Fourier SVD. -/
noncomputable def fullTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    TubalTensor I₁ I₁ I₃ × TubalTensor I₁ I₂ I₃ × TubalTensor I₂ I₂ I₃ :=
  let U_hat := halfSpectrumExtend fun k : Fin I₃ ↦
    ((Classical.choose (exists_conjSymm_slice_svd X k)).1 : Matrix (Fin I₁) (Fin I₁) ℂ)
  let S_hat : ComplexTubalTensor I₁ I₂ I₃ := fun k : Fin I₃ ↦
    Matrix.rectDiagMatrix fun i : Fin (min I₁ I₂) ↦
      (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)
  let V_hat := halfSpectrumExtend fun k : Fin I₃ ↦
    ((Classical.choose (exists_conjSymm_slice_svd X k)).2.1 : Matrix (Fin I₂) (Fin I₂) ℂ)
  (reTensor (ifftComplexTensor U_hat),
   reTensor (ifftComplexTensor S_hat),
   reTensor (ifftComplexTensor V_hat))

private lemma singularValues_map_conj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin (min m n)) :
    (Matrix.toEuclideanLin (A.map (starRingEnd ℂ))).singularValues i =
      (Matrix.toEuclideanLin A).singularValues i := by
  obtain ⟨U, V, σ, ⟨hnonneg, hanti, hA⟩, hσ⟩ := Matrix.exists_unitary_full_svd A
  have hSVD_conj : Matrix.IsUnitaryFullSVD (A.map (starRingEnd ℂ))
      ⟨_, map_conj_mem_unitaryGroup U.2⟩ σ ⟨_, map_conj_mem_unitaryGroup V.2⟩ := by
    refine ⟨hnonneg, hanti, ?_⟩
    conv_lhs => rw [hA]
    ext r c
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.conjTranspose_apply,
      RCLike.star_def, Matrix.rectDiagMatrix_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; split_ifs <;> simp
  rw [← Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD_conj i, hσ i]

private lemma fftTensor_fullTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    (∀ k : Fin I₃,
      fftTensor (fullTSVDFactors X).1 k =
        (halfSpectrumExtend fun m : Fin I₃ ↦
          ((Classical.choose (exists_conjSymm_slice_svd X m)).1 :
            Matrix (Fin I₁) (Fin I₁) ℂ)) k) ∧
    (∀ k : Fin I₃,
      fftTensor (fullTSVDFactors X).2.1 k =
        Matrix.rectDiagMatrix fun i : Fin (min I₁ I₂) ↦
          (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)) ∧
    (∀ k : Fin I₃,
      fftTensor (fullTSVDFactors X).2.2 k =
        (halfSpectrumExtend fun m : Fin I₃ ↦
          ((Classical.choose (exists_conjSymm_slice_svd X m)).2.1 :
            Matrix (Fin I₂) (Fin I₂) ℂ)) k) := by
  have hU_symm : IsConjSymmetric (halfSpectrumExtend fun m : Fin I₃ ↦
      ((Classical.choose (exists_conjSymm_slice_svd X m)).1 : Matrix (Fin I₁) (Fin I₁) ℂ)) :=
    isConjSymmetric_halfSpectrumExtend fun k hk ↦
      ((Classical.choose_spec (exists_conjSymm_slice_svd X k)).2 hk).1
  have hV_symm : IsConjSymmetric (halfSpectrumExtend fun m : Fin I₃ ↦
      ((Classical.choose (exists_conjSymm_slice_svd X m)).2.1 : Matrix (Fin I₂) (Fin I₂) ℂ)) :=
    isConjSymmetric_halfSpectrumExtend fun k hk ↦
      ((Classical.choose_spec (exists_conjSymm_slice_svd X k)).2 hk).2
  have hS_symm : IsConjSymmetric (fun k : Fin I₃ ↦
      Matrix.rectDiagMatrix fun i : Fin (min I₁ I₂) ↦
        (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)) := by
    intro k; ext i j; simp only [Matrix.rectDiagMatrix_apply, Matrix.map_apply]
    split_ifs with hij
    · have hsv := singularValues_map_conj_apply (fftTensor X k)
        ⟨i, Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩⟩
      rw [fftTensor_neg X k]; simpa using congrArg (Complex.ofReal : ℝ → ℂ) hsv
    · simp
  exact ⟨fun k ↦ congrFun (fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hU_symm) k,
    fun k ↦ congrFun (fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hS_symm) k,
    fun k ↦ congrFun (fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hV_symm) k⟩

/-- At every frequency slice `k`, the Fourier factors `(fftTensor U k, σ_k, fftTensor V k)` of
`fullTSVDFactors X` form a full unitary SVD of `fftTensor X k`. -/
theorem isUnitaryFullSVD_fftTensor_fullTSVDFactors {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    ∃ (hU : fftTensor (fullTSVDFactors X).1 k ∈ Matrix.unitaryGroup (Fin I₁) ℂ)
      (hV : fftTensor (fullTSVDFactors X).2.2 k ∈ Matrix.unitaryGroup (Fin I₂) ℂ),
      Matrix.IsUnitaryFullSVD (fftTensor X k) ⟨fftTensor (fullTSVDFactors X).1 k, hU⟩
        (fun i : Fin (min I₁ I₂) ↦ (Matrix.toEuclideanLin (fftTensor X k)).singularValues i)
        ⟨fftTensor (fullTSVDFactors X).2.2 k, hV⟩ ∧
      fftTensor (fullTSVDFactors X).2.1 k = Matrix.rectDiagMatrix
        (fun i ↦ (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)) := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  obtain ⟨hU_fft, hS_fft, hV_fft⟩ := fftTensor_fullTSVDFactors X
  rcases lt_or_ge (k : ℕ) (halfSpectrumCount I₃) with hk_lt | hk_ge
  · let p := Classical.choose (exists_conjSymm_slice_svd X k)
    have hp := Classical.choose_spec (exists_conjSymm_slice_svd X k)
    have hU_k : fftTensor (fullTSVDFactors X).1 k = (p.1 : Matrix (Fin I₁) (Fin I₁) ℂ) := by
      rw [hU_fft k, halfSpectrumExtend_of_lt _ hk_lt]
    have hV_k : fftTensor (fullTSVDFactors X).2.2 k = (p.2.1 : Matrix (Fin I₂) (Fin I₂) ℂ) := by
      rw [hV_fft k, halfSpectrumExtend_of_lt _ hk_lt]
    have hSVD : Matrix.IsUnitaryFullSVD (fftTensor X k) p.1 p.2.2 p.2.1 := hp.1
    have hσ : p.2.2 =
        fun i : Fin (min I₁ I₂) ↦ (Matrix.toEuclideanLin (fftTensor X k)).singularValues i :=
      funext (Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD)
    refine ⟨hU_k ▸ p.1.2, hV_k ▸ p.2.1.2, ?_, hS_fft k⟩
    obtain ⟨h1, h2, h3⟩ := hSVD; rw [hσ] at h1 h2 h3
    exact ⟨h1, h2, by simpa [hU_k, hV_k] using h3⟩
  · let k' : Fin I₃ := ⟨I₃ - k, by have := k.isLt; have := sub_lt_halfSpectrumCount hk_ge; omega⟩
    let p' := Classical.choose (exists_conjSymm_slice_svd X k')
    have hp' := Classical.choose_spec (exists_conjSymm_slice_svd X k')
    have hk'_neg : -k' = k := by
      have hneg : -k = k' := Fin.ext (sub_lt_halfSpectrumCount hk_ge).2; rw [← hneg, neg_neg]
    have hk_not_lt : ¬ (k : ℕ) < halfSpectrumCount I₃ := not_lt.mpr hk_ge
    have hU_k : fftTensor (fullTSVDFactors X).1 k =
        (p'.1 : Matrix (Fin I₁) (Fin I₁) ℂ).map (starRingEnd ℂ) := by
      rw [hU_fft k, halfSpectrumExtend_of_not_lt _ hk_not_lt]
    have hV_k : fftTensor (fullTSVDFactors X).2.2 k =
        (p'.2.1 : Matrix (Fin I₂) (Fin I₂) ℂ).map (starRingEnd ℂ) := by
      rw [hV_fft k, halfSpectrumExtend_of_not_lt _ hk_not_lt]
    have hσ'_eq : ∀ i : Fin (min I₁ I₂), p'.2.2 i =
        (Matrix.toEuclideanLin (fftTensor X k)).singularValues i := fun i ↦ by
      rw [Matrix.singularValues_eq_of_isUnitaryFullSVD hp'.1 i, ← hk'_neg,
        fftTensor_neg X k', singularValues_map_conj_apply]
    refine ⟨hU_k ▸ map_conj_mem_unitaryGroup p'.1.2,
      hV_k ▸ map_conj_mem_unitaryGroup p'.2.1.2, ?_, hS_fft k⟩
    refine ⟨fun i ↦ (Matrix.toEuclideanLin (fftTensor X k)).singularValues_nonneg i,
      fun _ _ hab ↦ (Matrix.toEuclideanLin (fftTensor X k)).singularValues_antitone hab, ?_⟩
    obtain ⟨_, _, hX'⟩ := hp'.1
    have hXk : fftTensor X k = (fftTensor X k').map (starRingEnd ℂ) := by
      rw [← hk'_neg, fftTensor_neg X k']
    conv_lhs => rw [hXk, hX']
    change ((p'.1 : Matrix (Fin I₁) (Fin I₁) ℂ) *
        Matrix.rectDiagMatrix (fun i ↦ (p'.2.2 i : ℂ)) *
        (p'.2.1 : Matrix (Fin I₂) (Fin I₂) ℂ)ᴴ).map (starRingEnd ℂ) =
      fftTensor (fullTSVDFactors X).1 k *
        Matrix.rectDiagMatrix
          (fun i : Fin (min I₁ I₂) ↦
            (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)) *
        (fftTensor (fullTSVDFactors X).2.2 k)ᴴ
    rw [hU_k, hV_k]; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.conjTranspose_apply,
      RCLike.star_def, Matrix.rectDiagMatrix_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
    split_ifs with hab
    · simp [hσ'_eq]
    · simp

/-- `fullTSVDFactors X` forms a valid full t-SVD of `X`. -/
theorem isFullTSVD_fullTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    IsFullTSVD X (fullTSVDFactors X).1 (fullTSVDFactors X).2.1 (fullTSVDFactors X).2.2 := by
  refine ⟨isOrthogonalTensor_iff_fftTensor_mem_unitaryGroup.mpr fun k ↦
      (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose,
    isOrthogonalTensor_iff_fftTensor_mem_unitaryGroup.mpr fun k ↦
      (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose,
    isFDiagonalTensor_iff_fftTensor.mpr fun k i j hij ↦ ?_,
    fftTensor_injective ?_⟩
  · rw [(isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose_spec.2,
      Matrix.rectDiagMatrix_apply, dite_eq_right hij]
  · ext k i j; obtain ⟨_, _, hSVD, hS⟩ := isUnitaryFullSVD_fftTensor_fullTSVDFactors X k
    rw [fftTensor_tProd, fftTensor_tProd, fftTensor_transposeTensor, hS]
    exact congrFun (congrFun hSVD.2.2 i) j

/-- Every third-order tensor `X \in \mathbb{R}^{I_1 \times I_2 \times I_3}` admits a full t-SVD
`X = U * S * V^T` with singular-value Fourier slices. -/
theorem exists_isFullTSVD {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ∃ (U : TubalTensor I₁ I₁ I₃) (S : TubalTensor I₁ I₂ I₃) (V : TubalTensor I₂ I₂ I₃),
      IsFullTSVD X U S V ∧
      ∀ k : Fin I₃, fftTensor S k = Matrix.rectDiagMatrix
        (fun i ↦ (((Matrix.toEuclideanLin (fftTensor X k)).singularValues i : ℝ) : ℂ)) :=
  ⟨(fullTSVDFactors X).1, (fullTSVDFactors X).2.1, (fullTSVDFactors X).2.2,
    isFullTSVD_fullTSVDFactors X,
    fun k ↦ (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose_spec.2⟩
/-- When `I_1 = I_2`, `transposeTensor (fullTSVDFactors X).2.1 = (fullTSVDFactors X).2.1`. -/
theorem transposeTensor_S_fullTSVDFactors {I₁ I₃ : ℕ} (X : TubalTensor I₁ I₁ I₃) :
    transposeTensor (fullTSVDFactors X).2.1 = (fullTSVDFactors X).2.1 := by
  apply fftTensor_injective; ext k : 1
  have hS := (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose_spec.2
  rw [fftTensor_transposeTensor, hS]; ext i j
  rw [Matrix.conjTranspose_apply, Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [dite_eq_left hij.symm, dite_eq_left hij]
    have hfin : (⟨j, Nat.lt_min.2 ⟨j.2, hij.symm ▸ i.2⟩⟩ : Fin (min I₁ I₁)) =
        ⟨i, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := Fin.ext hij.symm
    rw [hfin]; simp
  · rw [dite_eq_right (fun h ↦ hij h.symm), dite_eq_right hij, star_zero]

/-- Truncated t-SVD factors `(U_R, S_R, V_R)` for `R \le \min(I_1, I_2)`. -/
noncomputable def truncatedTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (R : ℕ) (hR : R ≤ min I₁ I₂) :
    TubalTensor I₁ R I₃ × TubalTensor R R I₃ × TubalTensor I₂ R I₃ :=
  let hR₁ := hR.trans (min_le_left I₁ I₂); let hR₂ := hR.trans (min_le_right I₁ I₂)
  (fun t ↦ ((fullTSVDFactors X).1 t).submatrix id (Fin.castLE hR₁),
   fun t ↦ ((fullTSVDFactors X).2.1 t).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂),
   fun t ↦ ((fullTSVDFactors X).2.2 t).submatrix id (Fin.castLE hR₂))
/-- Rank-`R` truncated t-SVD approximant `X_R` (`U_R * S_R * V_R^T` for `R \le \min(I_1, I_2)`,
and `X` otherwise). -/
noncomputable def truncatedTSVD {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (R : ℕ) :
    TubalTensor I₁ I₂ I₃ :=
  if hR : R ≤ min I₁ I₂ then
    tProd (tProd (truncatedTSVDFactors X R hR).1 (truncatedTSVDFactors X R hR).2.1)
      (transposeTensor (truncatedTSVDFactors X R hR).2.2)
  else X
theorem truncatedTSVD_of_le_min {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    {R : ℕ} (hR : R ≤ min I₁ I₂) :
    truncatedTSVD X R =
      tProd (tProd (truncatedTSVDFactors X R hR).1 (truncatedTSVDFactors X R hR).2.1)
        (transposeTensor (truncatedTSVDFactors X R hR).2.2) := by simp [truncatedTSVD, hR]
theorem truncatedTSVD_of_gt_min {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    {R : ℕ} (hR : min I₁ I₂ < R) :
    truncatedTSVD X R = X := by simp [truncatedTSVD, not_le.mpr hR]
@[simp, grind =] theorem truncatedTSVD_zero_rank {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    truncatedTSVD X 0 = 0 := by
  rw [truncatedTSVD_of_le_min X (Nat.zero_le _)]; ext k i j; simp [tProd_apply]

private lemma fftTensor_submatrix {I₁ I₂ M₁ M₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (f : Fin M₁ → Fin I₁) (g : Fin M₂ → Fin I₂) (k : Fin I₃) :
    fftTensor (fun t ↦ (X t).submatrix f g) k = (fftTensor X k).submatrix f g := by
  ext i j; simp [fftTensor_apply]

/-- Fourier-domain characterization of `truncatedTSVDFactors`: `(U_R, S_R, V_R)` forms a compact
t-SVD of `truncatedTSVD X R`, `S_R` has real diagonal Fourier slices matching the leading `R`
singular values of `fftTensor X k`, and `transposeTensor S_R = S_R`. -/
theorem isCompactTSVD_truncatedTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (R : ℕ) (hR : R ≤ min I₁ I₂) :
    IsCompactTSVD (truncatedTSVD X R)
      (truncatedTSVDFactors X R hR).1
      (truncatedTSVDFactors X R hR).2.1
      (truncatedTSVDFactors X R hR).2.2 ∧
    transposeTensor (truncatedTSVDFactors X R hR).2.1 = (truncatedTSVDFactors X R hR).2.1 ∧
    ∀ k : Fin I₃, fftTensor (truncatedTSVDFactors X R hR).2.1 k =
      Matrix.diagonal (fun r : Fin R ↦
        (((Matrix.toEuclideanLin (fftTensor X k)).singularValues (Fin.castLE hR r) : ℝ) : ℂ)) := by
  let hR₁ : R ≤ I₁ := hR.trans (min_le_left I₁ I₂)
  let hR₂ : R ≤ I₂ := hR.trans (min_le_right I₁ I₂)
  have hS_diag : ∀ k : Fin I₃, fftTensor (truncatedTSVDFactors X R hR).2.1 k =
      Matrix.diagonal (fun r : Fin R ↦
        (((Matrix.toEuclideanLin (fftTensor X k)).singularValues (Fin.castLE hR r) : ℝ) : ℂ)) := by
    intro k
    change fftTensor (fun t ↦ ((fullTSVDFactors X).2.1 t).submatrix
      (Fin.castLE hR₁) (Fin.castLE hR₂)) k = _
    rw [fftTensor_submatrix,
      (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose_spec.2]
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.rectDiagMatrix_apply, Fin.val_castLE,
      Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Fin.val_ne_of_ne hrc]
  have hU_part : IsPartiallyOrthogonalTensor (truncatedTSVDFactors X R hR).1 := by
    rw [isPartiallyOrthogonalTensor_iff_fftTensor]; intro k
    change ((fftTensor (fun t ↦ ((fullTSVDFactors X).1 t).submatrix id (Fin.castLE hR₁)) k)ᴴ *
      fftTensor (fun t ↦ ((fullTSVDFactors X).1 t).submatrix id (Fin.castLE hR₁)) k) = 1
    rw [fftTensor_submatrix]
    have hUU : (fftTensor (fullTSVDFactors X).1 k)ᴴ * fftTensor (fullTSVDFactors X).1 k = 1 := by
      rw [← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose]
    ext a b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hUU (Fin.castLE hR₁ a)) (Fin.castLE hR₁ b)
  have hV_part : IsPartiallyOrthogonalTensor (truncatedTSVDFactors X R hR).2.2 := by
    rw [isPartiallyOrthogonalTensor_iff_fftTensor]; intro k
    change ((fftTensor (fun t ↦ ((fullTSVDFactors X).2.2 t).submatrix id (Fin.castLE hR₂)) k)ᴴ *
      fftTensor (fun t ↦ ((fullTSVDFactors X).2.2 t).submatrix id (Fin.castLE hR₂)) k) = 1
    rw [fftTensor_submatrix]
    have hVV : (fftTensor (fullTSVDFactors X).2.2 k)ᴴ *
        fftTensor (fullTSVDFactors X).2.2 k = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp
        (isUnitaryFullSVD_fftTensor_fullTSVDFactors X k).choose_spec.choose]
    ext a b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hVV (Fin.castLE hR₂ a)) (Fin.castLE hR₂ b)
  have hS_fdiag : IsFDiagonalTensor (truncatedTSVDFactors X R hR).2.1 :=
    isFDiagonalTensor_iff_fftTensor.mpr fun k i j hij ↦ by
      rw [hS_diag k, Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne hij)]
  have hS_symm :
      transposeTensor (truncatedTSVDFactors X R hR).2.1 = (truncatedTSVDFactors X R hR).2.1 := by
    apply fftTensor_injective; ext k : 1
    rw [fftTensor_transposeTensor, hS_diag k, Matrix.diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨⟨hU_part, hV_part, hS_fdiag, truncatedTSVD_of_le_min X hR⟩, hS_symm, hS_diag⟩

/-- The singular-tube factor `S_R` of `truncatedTSVDFactors` satisfies
`transposeTensor S_R = S_R`. -/
theorem transposeTensor_S_truncatedTSVDFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (R : ℕ) (hR : R ≤ min I₁ I₂) :
    transposeTensor (truncatedTSVDFactors X R hR).2.1 = (truncatedTSVDFactors X R hR).2.1 :=
  (isCompactTSVD_truncatedTSVDFactors X R hR).2.1

/-- Conjugate-symmetry relations for `truncatedTSVDFactors`:
`\widehat{U}_R(-k) = \mathrm{conj}(\widehat{U}_R(k))`, `\widehat{S}_R(-k) = \widehat{S}_R(k)`, and
`\widehat{V}_R(-k) = \mathrm{conj}(\widehat{V}_R(k))`. -/
theorem truncatedTSVDFactors_halfSpectrum_conj {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (R : ℕ) (hR : R ≤ min I₁ I₂) (k : Fin I₃) :
    fftTensor (truncatedTSVDFactors X R hR).1 (-k) =
      (fftTensor (truncatedTSVDFactors X R hR).1 k).map (starRingEnd ℂ) ∧
    fftTensor (truncatedTSVDFactors X R hR).2.1 (-k) =
      fftTensor (truncatedTSVDFactors X R hR).2.1 k ∧
    fftTensor (truncatedTSVDFactors X R hR).2.2 (-k) =
      (fftTensor (truncatedTSVDFactors X R hR).2.2 k).map (starRingEnd ℂ) := by
  refine ⟨fftTensor_neg _ k, ?_, fftTensor_neg _ k⟩
  rw [fftTensor_neg _ k, (isCompactTSVD_truncatedTSVDFactors X R hR).2.2 k]
  ext r c; by_cases hrc : r = c <;> simp [hrc]

/-- For every target rank `R`, `tubalRank (truncatedTSVD X R) ≤ R`. -/
theorem tubalRank_truncatedTSVD_le {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (R : ℕ) :
    tubalRank (truncatedTSVD X R) ≤ R := by
  by_cases hR : R ≤ min I₁ I₂
  · rw [truncatedTSVD_of_le_min X hR]; exact tubalRank_tProd_le_inner _ _
  · rw [truncatedTSVD_of_gt_min X (lt_of_not_ge hR)]
    exact (tubalRank_le_min X).trans (le_of_lt (lt_of_not_ge hR))

private lemma frobenius_norm_mul_unitary_conjTranspose_sq {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖U * M * Vᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
  have htr (B : Matrix (Fin m) (Fin n) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU]
  have hVV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV]
  apply Complex.ofReal_injective; rw [htr, htr]
  have hgram : (U * M * Vᴴ)ᴴ * (U * M * Vᴴ) = V * (Mᴴ * M) * Vᴴ := by
    calc (U * M * Vᴴ)ᴴ * (U * M * Vᴴ)
        = V * Mᴴ * (Uᴴ * U) * M * Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = V * (Mᴴ * M) * Vᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hgram, Matrix.trace_mul_cycle, hVV, Matrix.one_mul]

/-- Exact slicewise Frobenius error of `truncatedTSVD`: at each frequency `k`,
`\|\widehat{X}_k - \widehat{X}_{R, k}\|_F^2 = \sum_{j \ge R} \sigma_j(\widehat{X}_k)^2`. -/
theorem frobenius_norm_fftTensor_sub_truncatedTSVD_sq {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (R : ℕ) (k : Fin I₃) :
    ‖fftTensor X k - fftTensor (truncatedTSVD X R) k‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min I₂ I₁) ↦ R ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (fftTensor X k)).singularValues j) ^ 2 := by
  by_cases hR : R ≤ min I₁ I₂
  · let hR₁ : R ≤ I₁ := hR.trans (min_le_left I₁ I₂)
    let hR₂ : R ≤ I₂ := hR.trans (min_le_right I₁ I₂)
    obtain ⟨hU, hV, hSVD, _⟩ := isUnitaryFullSVD_fftTensor_fullTSVDFactors X k
    let σ : Fin (min I₁ I₂) → ℝ :=
      fun i ↦ (Matrix.toEuclideanLin (fftTensor X k)).singularValues i
    let σ_trunc : Fin (min I₁ I₂) → ℂ := fun i ↦ if (i : ℕ) < R then (σ i : ℂ) else 0
    have hS_R : fftTensor (truncatedTSVDFactors X R hR).2.1 k =
        Matrix.diagonal (fun r : Fin R ↦ (σ (Fin.castLE hR r) : ℂ)) :=
      (isCompactTSVD_truncatedTSVDFactors X R hR).2.2 k
    have htrunc_slice : fftTensor (truncatedTSVD X R) k =
        fftTensor (fullTSVDFactors X).1 k * Matrix.rectDiagMatrix σ_trunc *
          (fftTensor (fullTSVDFactors X).2.2 k)ᴴ := by
      rw [truncatedTSVD_of_le_min X hR, fftTensor_tProd, fftTensor_tProd,
        fftTensor_transposeTensor, hS_R]
      change (fftTensor (fun t ↦ ((fullTSVDFactors X).1 t).submatrix id (Fin.castLE hR₁)) k) *
        Matrix.diagonal (fun r : Fin R ↦ (σ (Fin.castLE hR r) : ℂ)) *
        (fftTensor (fun t ↦ ((fullTSVDFactors X).2.2 t).submatrix id (Fin.castLE hR₂)) k)ᴴ = _
      rw [fftTensor_submatrix, fftTensor_submatrix]
      have hmid_mat :
          (fftTensor (fullTSVDFactors X).1 k).submatrix id (Fin.castLE hR₁) *
            Matrix.diagonal (fun r : Fin R ↦ (σ (Fin.castLE hR r) : ℂ)) =
          Matrix.of fun (a : Fin I₁) (r : Fin R) ↦
            fftTensor (fullTSVDFactors X).1 k a (Fin.castLE hR₁ r) *
              (σ (Fin.castLE hR r) : ℂ) := by
        ext a r; rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      rw [hmid_mat]
      have hmid (a : Fin I₁) (b : Fin I₂) :
          (fftTensor (fullTSVDFactors X).1 k * Matrix.rectDiagMatrix σ_trunc) a b =
            if hb : (b : ℕ) < R then
              fftTensor (fullTSVDFactors X).1 k a (Fin.castLE hR₁ ⟨b, hb⟩) *
                (σ (Fin.castLE hR ⟨b, hb⟩) : ℂ)
            else 0 := by
        rw [Matrix.mul_apply]
        by_cases hb : (b : ℕ) < R
        · rw [dite_eq_left hb, Finset.sum_eq_single (Fin.castLE hR₁ ⟨b, hb⟩)]
          · simp [Matrix.rectDiagMatrix_apply, σ_trunc, hb]
          · intro s _ hs
            simp [Matrix.rectDiagMatrix_apply,
              show (s : ℕ) ≠ (b : ℕ) from fun hsb ↦ hs (Fin.ext hsb)]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hb]; refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp only [Matrix.rectDiagMatrix_apply]
          split_ifs with hsb
          · simp [σ_trunc, hsb ▸ hb]
          · simp
      ext a c; rw [Matrix.mul_apply, Matrix.mul_apply]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hR₂)))]
      · rw [Finset.sum_image fun x _ y _ hxy ↦ Fin.castLE_injective hR₂ hxy]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr : ((Fin.castLE hR₂ r : Fin I₂) : ℕ) < R := r.isLt
        rw [hmid a (Fin.castLE hR₂ r), dite_eq_left hr]
        simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        rfl
      · intro b _ hb
        have hb_ge : ¬ (b : ℕ) < R := fun hlt ↦
          hb (Finset.mem_image.mpr ⟨⟨b, hlt⟩, Finset.mem_univ _, rfl⟩)
        rw [hmid a b, dite_eq_right hb_ge, zero_mul]
    let σ_tail : Fin (min I₁ I₂) → ℂ := fun i ↦ if R ≤ (i : ℕ) then (σ i : ℂ) else 0
    have hdiff_diag : Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) -
        Matrix.rectDiagMatrix σ_trunc = Matrix.rectDiagMatrix σ_tail := by
      ext i j; simp only [Matrix.sub_apply, Matrix.rectDiagMatrix_apply, σ_trunc, σ_tail]
      split_ifs with hij hlt hge; · omega
      · simp
      · simp
      · omega
      · simp
    have hdiff : fftTensor X k - fftTensor (truncatedTSVD X R) k =
        fftTensor (fullTSVDFactors X).1 k * Matrix.rectDiagMatrix σ_tail *
          (fftTensor (fullTSVDFactors X).2.2 k)ᴴ := by
      conv_lhs => rw [hSVD.2.2, htrunc_slice]
      change fftTensor (fullTSVDFactors X).1 k * Matrix.rectDiagMatrix (fun i ↦ (σ i : ℂ)) *
          (fftTensor (fullTSVDFactors X).2.2 k)ᴴ -
        fftTensor (fullTSVDFactors X).1 k * Matrix.rectDiagMatrix σ_trunc *
          (fftTensor (fullTSVDFactors X).2.2 k)ᴴ = _
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff_diag]
    rw [hdiff, frobenius_norm_mul_unitary_conjTranspose_sq hU hV,
      Matrix.frobenius_norm_sq_eq_sum_normSq]
    have hsum_rows :
        ∑ i : Fin I₁, ∑ j : Fin I₂, Complex.normSq (Matrix.rectDiagMatrix σ_tail i j) =
          ∑ p : Fin (min I₁ I₂), (if R ≤ (p : ℕ) then σ p ^ 2 else 0) := by
      trans ∑ i : Fin I₁,
        (if hi : (i : ℕ) < min I₁ I₂ then (if R ≤ (i : ℕ) then σ ⟨i, hi⟩ ^ 2 else 0) else 0)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : (i : ℕ) < min I₁ I₂
        · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, (Nat.lt_min.mp hi).2⟩]
          · simp only [Matrix.rectDiagMatrix_apply, ↓reduceDIte, σ_tail]
            split_ifs <;> simp [Complex.normSq_ofReal, sq]
          · exact fun j _ hj ↦ by
              simp [Matrix.rectDiagMatrix_apply,
                show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hi]; exact Finset.sum_eq_zero fun j _ ↦ by
            simp [Matrix.rectDiagMatrix_apply,
              show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hi (Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩)]
      · symm
        rw [← Finset.sum_subset
          (Finset.subset_univ (Finset.univ.image (Fin.castLE (min_le_left I₁ I₂))))]
        · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective _ hab]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hp : ((Fin.castLE (min_le_left I₁ I₂) p : Fin I₁) : ℕ) < min I₁ I₂ := p.isLt
          rw [dite_eq_left hp]; rfl
        · intro i _ hi
          rw [dite_eq_right fun hlt ↦ hi (Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩)]
    rw [hsum_rows, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ Fin.cast (min_comm I₁ I₂) p)
      (fun p hp ↦ by simpa using hp) (fun _ _ _ _ h ↦ (Fin.cast_injective _) h)
      (fun q hq ↦ ⟨Fin.cast (min_comm I₂ I₁) q, by simpa using hq, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  · have hgt : min I₁ I₂ < R := lt_of_not_ge hR
    rw [truncatedTSVD_of_gt_min X hgt, sub_self, norm_zero, zero_pow two_ne_zero]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : (j : ℕ) < min I₁ I₂ := by have := j.isLt; omega
    have hj_ge : R ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2; omega

/-- **Exact Frobenius error formula for `truncatedTSVD`.** Scaling by `I_3`,
`I_3 \|X - X_R\|_F^2 = \sum_{k=0}^{I_3 - 1} \sum_{j \ge R} \sigma_j(\widehat{X}_k)^2`. -/
theorem mul_tubalFrobNorm_sub_truncatedTSVD_sq {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (R : ℕ) :
    (I₃ : ℝ) * tubalFrobNorm (X - truncatedTSVD X R) ^ 2 =
      ∑ k : Fin I₃, ∑ j ∈ Finset.univ.filter (fun j : Fin (min I₂ I₁) ↦ R ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (fftTensor X k)).singularValues j) ^ 2 := by
  have hfft_sub : ∀ k : Fin I₃,
      fftTensor (X - truncatedTSVD X R) k = fftTensor X k - fftTensor (truncatedTSVD X R) k :=
    fun k ↦ by ext i j; simp [fftTensor_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← sum_frobenius_norm_sq_fftTensor]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hfft_sub k, frobenius_norm_fftTensor_sub_truncatedTSVD_sq]
/-- **Kilmer–Martin Eckart–Young Best Low-Tubal-Rank Approximation Theorem.** For every third-order
tensor `Y \in \mathbb{R}^{I_1 \times I_2 \times I_3}` with `tubalRank Y \le R`,
`\|X - \mathrm{truncatedTSVD}(X, R)\|_F \le \|X - Y\|_F`. -/
theorem tubalFrobNorm_sub_truncatedTSVD_le {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Y : TubalTensor I₁ I₂ I₃} {R : ℕ} (hY : tubalRank Y ≤ R) :
    tubalFrobNorm (X - truncatedTSVD X R) ≤ tubalFrobNorm (X - Y) := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃
  · have hzero (Z : TubalTensor I₁ I₂ 0) : Z = 0 := by ext k; exact k.elim0
    rw [hzero (X - truncatedTSVD X R), hzero (X - Y)]
  · refine (sq_le_sq₀ (tubalFrobNorm_nonneg _) (tubalFrobNorm_nonneg _)).mp <|
      le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hI₃)
    have hfft_sub : ∀ k : Fin I₃, fftTensor (X - Y) k = fftTensor X k - fftTensor Y k := fun k ↦ by
      ext i j; simp [fftTensor_apply, mul_sub, Finset.sum_sub_distrib]
    rw [mul_tubalFrobNorm_sub_truncatedTSVD_sq, ← sum_frobenius_norm_sq_fftTensor (X - Y)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hfft_sub k]
    have hrank : (fftTensor Y k).rank ≤ R := (rank_fftTensor_le_tubalRank Y k).trans hY
    have hcard : min (Fintype.card (Fin I₂)) (Fintype.card (Fin I₁)) = min I₂ I₁ := by simp
    exact le_trans (le_of_eq (Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j)
      (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ (Fin.cast_injective _) h)
      (fun q hq ↦ ⟨Fin.cast hcard q, by simpa using hq, Fin.ext rfl⟩) (fun _ _ ↦ rfl)))
      (Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (fftTensor X k) hrank)
/-- Exact recovery: whenever `tubalRank X ≤ R`, `truncatedTSVD X R = X`. -/
theorem truncatedTSVD_eq_self_of_tubalRank_le {I₁ I₂ I₃ : ℕ}
    {X : TubalTensor I₁ I₂ I₃} {R : ℕ} (hX : tubalRank X ≤ R) : truncatedTSVD X R = X := by
  have hle := tubalFrobNorm_sub_truncatedTSVD_le X hX
  rw [sub_self, tubalFrobNorm_zero] at hle
  exact (sub_eq_zero.mp (tubalFrobNorm_eq_zero_iff.mp
    (le_antisymm hle (tubalFrobNorm_nonneg _)))).symm
/-- Every tensor `X` admits a compact t-SVD at its exact tubal rank `R = tubalRank X` with
`transposeTensor S = S` and `nonzeroTubeCount S = tubalRank X`. -/
theorem exists_isCompactTSVD_tubalRank {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ∃ (U : TubalTensor I₁ (tubalRank X) I₃) (S : TubalTensor (tubalRank X) (tubalRank X) I₃)
      (V : TubalTensor I₂ (tubalRank X) I₃),
      IsCompactTSVD X U S V ∧ transposeTensor S = S ∧ nonzeroTubeCount S = tubalRank X := by
  obtain ⟨hcomp, hS_symm, _⟩ :=
    isCompactTSVD_truncatedTSVDFactors X (tubalRank X) (tubalRank_le_min X)
  rw [truncatedTSVD_eq_self_of_tubalRank_le le_rfl] at hcomp
  have hbounds := tubalRank_le_nonzeroTubeCount_of_factorization hcomp.2.2.1 hcomp.2.2.2
  exact ⟨_, _, _, hcomp, hS_symm, le_antisymm hbounds.2 hbounds.1⟩
/-- Variational characterization of `tubalRank X` as the minimum inner dimension `R` across all
f-diagonal factorizations `X = U * S * V^T`. -/
theorem isLeast_tubalRank_factorization {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    IsLeast {R : ℕ | ∃ (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃),
      IsFDiagonalTensor S ∧ X = tProd (tProd U S) (transposeTensor V)} (tubalRank X) :=
  ⟨let ⟨U, S, V, hcomp, _, _⟩ := exists_isCompactTSVD_tubalRank X
   ⟨U, S, V, hcomp.2.2.1, hcomp.2.2.2⟩,
   fun _ ⟨_, _, _, hS, hX⟩ ↦ (tubalRank_le_nonzeroTubeCount_of_factorization hS hX).1.trans
     (tubalRank_le_nonzeroTubeCount_of_factorization hS hX).2⟩
/-- Variational characterization of `tubalRank X` as the minimum number of nonzero tubes of `S`
across all f-diagonal factorizations `X = U * S * V^T` ("the number of nonzero tubes is called
tubal rank"). -/
theorem isLeast_nonzeroTubeCount_factorization {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    IsLeast {c : ℕ | ∃ (R : ℕ) (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃)
      (V : TubalTensor I₂ R I₃), IsFDiagonalTensor S ∧ X = tProd (tProd U S) (transposeTensor V) ∧
      nonzeroTubeCount S = c} (tubalRank X) :=
  ⟨let ⟨U, S, V, hcomp, _, hcnt⟩ := exists_isCompactTSVD_tubalRank X
   ⟨tubalRank X, U, S, V, hcomp.2.2.1, hcomp.2.2.2, hcnt⟩,
   fun _ ⟨_, _, _, _, hS, hX, hc⟩ ↦ hc ▸ (tubalRank_le_nonzeroTubeCount_of_factorization hS hX).1⟩
/-! ### 3. Tubal QR decomposition, orthogonalization (`tubalOrth`), and `I_3 = 1` specialization -/
/-- Tensor `R` is Fourier upper trapezoidal if every `\widehat{R}_k` is upper trapezoidal. -/
def IsUpperTrapezoidalTensor {I₁ I₂ I₃ : ℕ} (R : TubalTensor I₁ I₂ I₃) : Prop :=
  ∀ k : Fin I₃, (fftTensor R k).IsUpperTrapezoidal
theorem isUpperTrapezoidalTensor_def {I₁ I₂ I₃ : ℕ} (R : TubalTensor I₁ I₂ I₃) :
    IsUpperTrapezoidalTensor R ↔ ∀ k : Fin I₃, (fftTensor R k).IsUpperTrapezoidal := Iff.rfl
@[simp, grind =] theorem isUpperTrapezoidalTensor_iff {I₁ I₂ I₃ : ℕ} {R : TubalTensor I₁ I₂ I₃} :
    IsUpperTrapezoidalTensor R ↔ ∀ k : Fin I₃, (fftTensor R k).IsUpperTrapezoidal := Iff.rfl
/-- Square-slice tensor `R` is Fourier upper triangular if every `\widehat{R}_k` is upper
triangular. -/
def IsUpperTriangularTensor {I₂ I₃ : ℕ} (R : TubalTensor I₂ I₂ I₃) : Prop :=
  ∀ k : Fin I₃, (fftTensor R k).IsUpperTriangular
theorem isUpperTriangularTensor_def {I₂ I₃ : ℕ} (R : TubalTensor I₂ I₂ I₃) :
    IsUpperTriangularTensor R ↔ ∀ k : Fin I₃, (fftTensor R k).IsUpperTriangular := Iff.rfl
@[simp, grind =] theorem isUpperTriangularTensor_iff {I₂ I₃ : ℕ} {R : TubalTensor I₂ I₂ I₃} :
    IsUpperTriangularTensor R ↔ ∀ k : Fin I₃, (fftTensor R k).IsUpperTriangular := Iff.rfl
/-- Full t-QR decomposition `X = Q * R` with orthogonal `Q` and Fourier upper trapezoidal `R`. -/
def IsFullTQR {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Q : TubalTensor I₁ I₁ I₃) (R : TubalTensor I₁ I₂ I₃) : Prop :=
  IsOrthogonalTensor Q ∧ IsUpperTrapezoidalTensor R ∧ X = tProd Q R
theorem isFullTQR_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Q : TubalTensor I₁ I₁ I₃) (R : TubalTensor I₁ I₂ I₃) :
    IsFullTQR X Q R ↔ IsOrthogonalTensor Q ∧ IsUpperTrapezoidalTensor R ∧ X = tProd Q R := Iff.rfl
@[simp, grind =] theorem isFullTQR_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃}
    {Q : TubalTensor I₁ I₁ I₃} {R : TubalTensor I₁ I₂ I₃} :
    IsFullTQR X Q R ↔ IsOrthogonalTensor Q ∧ IsUpperTrapezoidalTensor R ∧ X = tProd Q R := Iff.rfl
/-- Economy tubal QR decomposition `X = Q * R` with partially orthogonal `Q` and Fourier upper
triangular `R`. -/
def IsThinTQR {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Q : TubalTensor I₁ I₂ I₃) (R : TubalTensor I₂ I₂ I₃) : Prop :=
  IsPartiallyOrthogonalTensor Q ∧ IsUpperTriangularTensor R ∧ X = tProd Q R
theorem isThinTQR_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Q : TubalTensor I₁ I₂ I₃) (R : TubalTensor I₂ I₂ I₃) :
    IsThinTQR X Q R ↔
      IsPartiallyOrthogonalTensor Q ∧ IsUpperTriangularTensor R ∧ X = tProd Q R := Iff.rfl
@[simp, grind =] theorem isThinTQR_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃}
    {Q : TubalTensor I₁ I₂ I₃} {R : TubalTensor I₂ I₂ I₃} :
    IsThinTQR X Q R ↔
      IsPartiallyOrthogonalTensor Q ∧ IsUpperTriangularTensor R ∧ X = tProd Q R := Iff.rfl

/-- At every frequency `k`, `fftTensor X k` admits a QR factorization with nonnegative real
diagonal entries whose factors are real whenever `-k = k`. -/
theorem exists_conjSymm_slice_qr {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    ∃ p : Matrix (Fin I₁) (Fin I₁) ℂ × Matrix (Fin I₁) (Fin I₂) ℂ,
      p.1 ∈ Matrix.unitaryGroup (Fin I₁) ℂ ∧ p.2.IsUpperTrapezoidal ∧
      (∀ (i : Fin I₁) (j : Fin I₂), (i : ℕ) = (j : ℕ) → 0 ≤ p.2 i j) ∧
      fftTensor X k = p.1 * p.2 ∧
      (-k = k → p.1 = p.1.map (starRingEnd ℂ) ∧ p.2 = p.2.map (starRingEnd ℂ)) := by
  classical
  by_cases hk : -k = k
  · obtain ⟨Q_re, hQ_re, R_re, hR_trap, hR_diag, hX_re⟩ :=
      Matrix.exists_qr_factorization ((fftTensor X k).map Complex.re)
    refine ⟨(Q_re.map Complex.ofReal, R_re.map Complex.ofReal),
      map_ofReal_mem_unitaryGroup hQ_re,
      Matrix.isUpperTrapezoidal_iff.mpr fun i j hji ↦ by
        simp [Matrix.isUpperTrapezoidal_iff.mp hR_trap i j hji],
      fun i j hij ↦ (RCLike.ofReal_nonneg (K := ℂ)).mpr (hR_diag i j hij),
      ?_, fun _ ↦ ⟨by ext i j; simp, by ext i j; simp⟩⟩
    rw [fftTensor_eq_map_re_of_neg_eq_self X hk, hX_re]; ext i j; simp [Matrix.mul_apply]
  · obtain ⟨Q_c, hQ_c, R_c, hR_trap, hR_diag, hX_c⟩ :=
      Matrix.exists_qr_factorization (fftTensor X k)
    exact ⟨(Q_c, R_c), hQ_c, hR_trap, hR_diag, hX_c, fun hc ↦ absurd hc hk⟩

/-- Canonical full t-QR factor pair `(Q, R)` constructed by half-spectrum conjugate-symmetric
Fourier QR factorization. -/
noncomputable def fullTQRFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    TubalTensor I₁ I₁ I₃ × TubalTensor I₁ I₂ I₃ :=
  (reTensor (ifftComplexTensor (halfSpectrumExtend fun k : Fin I₃ ↦
     (Classical.choose (exists_conjSymm_slice_qr X k)).1)),
   reTensor (ifftComplexTensor (halfSpectrumExtend fun k : Fin I₃ ↦
     (Classical.choose (exists_conjSymm_slice_qr X k)).2)))

/-- Fourier-domain QR properties of `fullTQRFactors X` at every frequency slice `k`. -/
theorem isQR_fftTensor_fullTQRFactors {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    fftTensor (fullTQRFactors X).1 k ∈ Matrix.unitaryGroup (Fin I₁) ℂ ∧
    (fftTensor (fullTQRFactors X).2 k).IsUpperTrapezoidal ∧
    (∀ (i : Fin I₁) (j : Fin I₂), (i : ℕ) = (j : ℕ) →
      0 ≤ fftTensor (fullTQRFactors X).2 k i j) ∧
    fftTensor X k = fftTensor (fullTQRFactors X).1 k * fftTensor (fullTQRFactors X).2 k := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  have hQ_symm : IsConjSymmetric (halfSpectrumExtend fun m : Fin I₃ ↦
      (Classical.choose (exists_conjSymm_slice_qr X m)).1) :=
    isConjSymmetric_halfSpectrumExtend fun m hm ↦
      ((Classical.choose_spec (exists_conjSymm_slice_qr X m)).2.2.2.2 hm).1
  have hR_symm : IsConjSymmetric (halfSpectrumExtend fun m : Fin I₃ ↦
      (Classical.choose (exists_conjSymm_slice_qr X m)).2) :=
    isConjSymmetric_halfSpectrumExtend fun m hm ↦
      ((Classical.choose_spec (exists_conjSymm_slice_qr X m)).2.2.2.2 hm).2
  have hQ_fft := congrFun (fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hQ_symm) k
  have hR_fft := congrFun (fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hR_symm) k
  change fftTensor (fullTQRFactors X).1 k = _ at hQ_fft
  change fftTensor (fullTQRFactors X).2 k = _ at hR_fft
  rcases lt_or_ge (k : ℕ) (halfSpectrumCount I₃) with hk_lt | hk_ge
  · let p := Classical.choose (exists_conjSymm_slice_qr X k)
    have hp := Classical.choose_spec (exists_conjSymm_slice_qr X k)
    have hQk : fftTensor (fullTQRFactors X).1 k = p.1 := by
      rw [hQ_fft, halfSpectrumExtend_of_lt _ hk_lt]
    have hRk : fftTensor (fullTQRFactors X).2 k = p.2 := by
      rw [hR_fft, halfSpectrumExtend_of_lt _ hk_lt]
    rw [hQk, hRk]; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · let k' : Fin I₃ := ⟨I₃ - k, by have := k.isLt; have := sub_lt_halfSpectrumCount hk_ge; omega⟩
    let p' := Classical.choose (exists_conjSymm_slice_qr X k')
    have hp' := Classical.choose_spec (exists_conjSymm_slice_qr X k')
    have hk'_neg : -k' = k := by
      have hneg : -k = k' := Fin.ext (sub_lt_halfSpectrumCount hk_ge).2; rw [← hneg, neg_neg]
    have hk_not_lt : ¬ (k : ℕ) < halfSpectrumCount I₃ := not_lt.mpr hk_ge
    have hQk : fftTensor (fullTQRFactors X).1 k = p'.1.map (starRingEnd ℂ) := by
      rw [hQ_fft, halfSpectrumExtend_of_not_lt _ hk_not_lt]
    have hRk : fftTensor (fullTQRFactors X).2 k = p'.2.map (starRingEnd ℂ) := by
      rw [hR_fft, halfSpectrumExtend_of_not_lt _ hk_not_lt]
    have hXk : fftTensor X k = p'.1.map (starRingEnd ℂ) * p'.2.map (starRingEnd ℂ) := by
      have hX' : fftTensor X k' = p'.1 * p'.2 := hp'.2.2.2.1
      rw [← hk'_neg, fftTensor_neg X k', hX']; ext i j; simp [Matrix.mul_apply]
    rw [hQk, hRk]
    refine ⟨map_conj_mem_unitaryGroup hp'.1,
      Matrix.isUpperTrapezoidal_iff.mpr fun i j hji ↦ by
        have hz : p'.2 i j = 0 := Matrix.isUpperTrapezoidal_iff.mp hp'.2.1 i j hji; simp [hz],
      fun i j hij ↦ ?_, hXk⟩
    have hd : 0 ≤ p'.2 i j := hp'.2.2.1 i j hij
    rw [Matrix.map_apply, ← RCLike.star_def]; exact star_nonneg_iff.mpr hd
/-- `fullTQRFactors X` forms a valid full tubal QR decomposition of `X`. -/
theorem isFullTQR_fullTQRFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    IsFullTQR X (fullTQRFactors X).1 (fullTQRFactors X).2 :=
  ⟨isOrthogonalTensor_iff_fftTensor_mem_unitaryGroup.mpr fun k ↦
      (isQR_fftTensor_fullTQRFactors X k).1,
    fun k ↦ (isQR_fftTensor_fullTQRFactors X k).2.1,
    fftTensor_injective (funext fun k ↦ by
      rw [fftTensor_tProd, (isQR_fftTensor_fullTQRFactors X k).2.2.2])⟩
/-- Every third-order tensor `X \in \mathbb{R}^{I_1 \times I_2 \times I_3}` admits a full t-QR
decomposition `X = Q * R`. -/
theorem exists_isFullTQR {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ∃ (Q : TubalTensor I₁ I₁ I₃) (R : TubalTensor I₁ I₂ I₃), IsFullTQR X Q R :=
  ⟨(fullTQRFactors X).1, (fullTQRFactors X).2, isFullTQR_fullTQRFactors X⟩

/-- Canonical economy (thin) t-QR factor pair `(Q_1, R_1)` when `I_2 \le I_1`, extracted from
`fullTQRFactors X`. -/
noncomputable def thinTQRFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) :
    TubalTensor I₁ I₂ I₃ × TubalTensor I₂ I₂ I₃ :=
  (fun t ↦ ((fullTQRFactors X).1 t).submatrix id (Fin.castLE h),
   fun t ↦ ((fullTQRFactors X).2 t).submatrix (Fin.castLE h) id)

/-- Tubal orthogonalization operator `orth(X) \in \mathbb{R}^{I_1 \times I_2 \times I_3}` for
`I_2 \le I_1`, returning the partially orthogonal factor `Q` of the economy t-QR decomposition. -/
noncomputable def tubalOrth {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) :
    TubalTensor I₁ I₂ I₃ := (thinTQRFactors X h).1
theorem tubalOrth_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) :
    tubalOrth X h = (thinTQRFactors X h).1 := rfl

/-- `thinTQRFactors X h` forms an economy t-QR decomposition of `X` with real nonnegative Fourier
diagonal entries on `R_1`. -/
theorem isThinTQR_thinTQRFactors {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) :
    IsThinTQR X (tubalOrth X h) (thinTQRFactors X h).2 ∧
    ∀ (k : Fin I₃) (j : Fin I₂), 0 ≤ fftTensor (thinTQRFactors X h).2 k j j := by
  have hQ₁ : IsPartiallyOrthogonalTensor (tubalOrth X h) := by
    rw [isPartiallyOrthogonalTensor_iff_fftTensor]; intro k
    change ((fftTensor (fun t ↦ ((fullTQRFactors X).1 t).submatrix id (Fin.castLE h)) k)ᴴ *
      fftTensor (fun t ↦ ((fullTQRFactors X).1 t).submatrix id (Fin.castLE h)) k) = 1
    rw [fftTensor_submatrix]
    have hUU : (fftTensor (fullTQRFactors X).1 k)ᴴ * fftTensor (fullTQRFactors X).1 k = 1 := by
      rw [← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp (isQR_fftTensor_fullTQRFactors X k).1]
    ext a b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hUU (Fin.castLE h a)) (Fin.castLE h b)
  have hR₁_tri : IsUpperTriangularTensor (thinTQRFactors X h).2 := fun k i j hji ↦ by
    change fftTensor (fun t ↦ ((fullTQRFactors X).2 t).submatrix (Fin.castLE h) id) k i j = 0
    rw [fftTensor_submatrix, Matrix.submatrix_apply, id_eq]
    exact Matrix.isUpperTrapezoidal_iff.mp (isQR_fftTensor_fullTQRFactors X k).2.1
      (Fin.castLE h i) j (by simpa using hji)
  have hR₁_diag : ∀ (k : Fin I₃) (j : Fin I₂), 0 ≤ fftTensor (thinTQRFactors X h).2 k j j :=
    fun k j ↦ by
      change 0 ≤ fftTensor (fun t ↦ ((fullTQRFactors X).2 t).submatrix (Fin.castLE h) id) k j j
      rw [fftTensor_submatrix, Matrix.submatrix_apply, id_eq]
      exact (isQR_fftTensor_fullTQRFactors X k).2.2.1 (Fin.castLE h j) j rfl
  have hX_eq : X = tProd (tubalOrth X h) (thinTQRFactors X h).2 := by
    apply fftTensor_injective; ext k i j
    obtain ⟨_, htrap, _, hXk⟩ := isQR_fftTensor_fullTQRFactors X k
    rw [fftTensor_tProd, hXk]
    change (fftTensor (fullTQRFactors X).1 k * fftTensor (fullTQRFactors X).2 k) i j =
      (fftTensor (fun t ↦ ((fullTQRFactors X).1 t).submatrix id (Fin.castLE h)) k *
       fftTensor (fun t ↦ ((fullTQRFactors X).2 t).submatrix (Fin.castLE h) id) k) i j
    rw [fftTensor_submatrix, fftTensor_submatrix, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective h hab]; rfl
    · intro r _ hr
      have hge : I₂ ≤ (r : ℕ) := by
        by_contra hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [Matrix.isUpperTrapezoidal_iff.mp htrap r j (lt_of_lt_of_le j.isLt hge), mul_zero]
  exact ⟨⟨hQ₁, hR₁_tri, hX_eq⟩, hR₁_diag⟩

/-- `tubalOrth X h` is partially orthogonal (`Q^T * Q = I_{I_2}`). -/
theorem isPartiallyOrthogonalTensor_tubalOrth {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) :
    IsPartiallyOrthogonalTensor (tubalOrth X h) := (isThinTQR_thinTQRFactors X h).1.1
/-- Conjugate-symmetry relations for `thinTQRFactors` across frequencies. -/
theorem thinTQRFactors_halfSpectrum_conj {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) (k : Fin I₃) :
    fftTensor (tubalOrth X h) (-k) = (fftTensor (tubalOrth X h) k).map (starRingEnd ℂ) ∧
    fftTensor (thinTQRFactors X h).2 (-k) =
      (fftTensor (thinTQRFactors X h).2 k).map (starRingEnd ℂ) :=
  ⟨fftTensor_neg _ k, fftTensor_neg _ k⟩
/-- Unconditional Fourier column-space inclusion for `tubalOrth`. -/
theorem exists_mulVec_fftTensor_tubalOrth {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) (k : Fin I₃) (v : Fin I₂ → ℂ) :
    ∃ w : Fin I₂ → ℂ, (fftTensor X k).mulVec v = (fftTensor (tubalOrth X h) k).mulVec w := by
  have hX := congrFun (congrArg fftTensor (isThinTQR_thinTQRFactors X h).1.2.2) k
  rw [fftTensor_tProd] at hX
  exact ⟨(fftTensor (thinTQRFactors X h).2 k).mulVec v, by rw [hX, Matrix.mulVec_mulVec]⟩
theorem range_fftTensor_le_tubalOrth {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) (k : Fin I₃) :
    LinearMap.range (fftTensor X k).mulVecLin ≤
      LinearMap.range (fftTensor (tubalOrth X h) k).mulVecLin := by
  rintro _ ⟨v, rfl⟩; obtain ⟨w, hw⟩ := exists_mulVec_fftTensor_tubalOrth X h k v; exact ⟨w, hw.symm⟩
/-- When slice `k` has full column rank `(fftTensor X k).rank = I_2`, `thinTQRFactors` has positive
diagonal entries and `tubalOrth` spans the exact column space of `fftTensor X k`. -/
theorem range_fftTensor_tubalOrth_eq_of_rank_eq {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (h : I₂ ≤ I₁) (k : Fin I₃) (hrank : (fftTensor X k).rank = I₂) :
    (∀ j : Fin I₂, 0 < fftTensor (thinTQRFactors X h).2 k j j) ∧
    LinearMap.range (fftTensor (tubalOrth X h) k).mulVecLin =
      LinearMap.range (fftTensor X k).mulVecLin := by
  obtain ⟨⟨_, htri, hX⟩, hdiag⟩ := isThinTQR_thinTQRFactors X h
  let Q₁ := fftTensor (tubalOrth X h) k; let R₁ := fftTensor (thinTQRFactors X h).2 k
  have hXk : fftTensor X k = Q₁ * R₁ := by
    simpa [Q₁, R₁, fftTensor_tProd] using congrFun (congrArg fftTensor hX) k
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hR₁_rank : R₁.rank = I₂ := by
      have := hXk ▸ Matrix.rank_mul_le_right Q₁ R₁
      have : R₁.rank ≤ I₂ := by simpa using R₁.rank_le_card_width
      omega
    have hsurj : R₁.mulVec.Surjective :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hR₁_rank.trans (Fintype.card_fin I₂).symm)
    have hdet_ne : R₁.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det R₁).mp
        (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero
    rw [Matrix.det_of_isUpperTriangular (htri k)] at hdet_ne
    exact lt_of_le_of_ne (hdiag k j)
      ((Finset.prod_ne_zero_iff.mp hdet_ne) j (Finset.mem_univ j)).symm
  · symm; refine Submodule.eq_of_le_of_finrank_le (range_fftTensor_le_tubalOrth X h k) ?_
    change Q₁.rank ≤ (fftTensor X k).rank; rw [hrank]; simpa using Q₁.rank_le_card_width

/-- Specialization of `fftTensor` at `I_3 = 1` to the real-to-complex embedding of slice `0`. -/
@[simp] theorem fftTensor_fin_one {I₁ I₂ : ℕ} (X : TubalTensor I₁ I₂ 1) :
    fftTensor X 0 = (X 0).map Complex.ofReal := by ext i j; simp [fftTensor_apply]
/-- Specialization of `tProd` at `I_3 = 1` to ordinary matrix multiplication of slice `0`. -/
@[simp] theorem tProd_fin_one {I₁ I₂ I₄ : ℕ}
    (X : TubalTensor I₁ I₂ 1) (Y : TubalTensor I₂ I₄ 1) :
    tProd X Y 0 = X 0 * Y 0 := by simp [tProd_slice]
/-- Specialization of `IsFDiagonalTensor` at `I_3 = 1` to vanishing off-diagonal entries. -/
theorem isFDiagonalTensor_fin_one_iff {I₁ I₂ : ℕ} (S : TubalTensor I₁ I₂ 1) :
    IsFDiagonalTensor S ↔ ∀ (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → S 0 i j = 0 :=
  ⟨fun h i j hij ↦ h 0 i j hij, fun h k i j hij ↦ by fin_cases k; exact h i j hij⟩
/-- Specialization of `IsPartiallyOrthogonalTensor` at `I_3 = 1` to `Matrix.IsOrthonormalCols`. -/
theorem isPartiallyOrthogonalTensor_fin_one_iff {I₁ R : ℕ} (Q : TubalTensor I₁ R 1) :
    IsPartiallyOrthogonalTensor Q ↔ (Q 0).IsOrthonormalCols := by
  rw [isPartiallyOrthogonalTensor_iff, Matrix.isOrthonormalCols_iff]
  exact ⟨fun h ↦ by simpa [tProd_fin_one, idTensor_slice] using congrFun h 0,
    fun h ↦ by ext k : 1; fin_cases k; simpa [tProd_fin_one, idTensor_slice] using h⟩
/-- Specialization of `IsOrthogonalTensor` at `I_3 = 1` to `Matrix.unitaryGroup (Fin I₁) ℝ`. -/
theorem isOrthogonalTensor_fin_one_iff {I₁ : ℕ} (Q : TubalTensor I₁ I₁ 1) :
    IsOrthogonalTensor Q ↔ Q 0 ∈ Matrix.unitaryGroup (Fin I₁) ℝ := by
  rw [isOrthogonalTensor_iff_isPartiallyOrthogonalTensor, isPartiallyOrthogonalTensor_fin_one_iff,
    Matrix.isOrthonormalCols_iff, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
/-- Specialization of `IsThinTQR` at `I_3 = 1` to economy matrix QR factorization. -/
theorem isThinTQR_fin_one_iff {I₁ I₂ : ℕ}
    (X : TubalTensor I₁ I₂ 1) (Q : TubalTensor I₁ I₂ 1) (R : TubalTensor I₂ I₂ 1) :
    IsThinTQR X Q R ↔
      (Q 0).IsOrthonormalCols ∧ (R 0).IsUpperTriangular ∧ X 0 = Q 0 * R 0 := by
  rw [isThinTQR_iff, isPartiallyOrthogonalTensor_fin_one_iff]
  refine ⟨fun ⟨hQ, hR, hX⟩ ↦ ⟨hQ, fun i j hji ↦ ?_, by simpa [tProd_fin_one] using congrFun hX 0⟩,
    fun ⟨hQ, hR, hX⟩ ↦ ⟨hQ, fun k ↦ ?_, by ext k : 1; fin_cases k; simpa [tProd_fin_one] using hX⟩⟩
  · have h0 : fftTensor R 0 i j = 0 := hR 0 hji; simpa [fftTensor_fin_one] using h0
  · fin_cases k; change (fftTensor R 0).IsUpperTriangular
    rw [fftTensor_fin_one]; intro i j hji; simp [hR hji]
/-- Specialization of `IsFullTSVD` at `I_3 = 1` to two-sided orthogonal matrix factorization. -/
theorem isFullTSVD_fin_one_iff {I₁ I₂ : ℕ}
    (X : TubalTensor I₁ I₂ 1) (U : TubalTensor I₁ I₁ 1)
    (S : TubalTensor I₁ I₂ 1) (V : TubalTensor I₂ I₂ 1) :
    IsFullTSVD X U S V ↔
      U 0 ∈ Matrix.unitaryGroup (Fin I₁) ℝ ∧ V 0 ∈ Matrix.unitaryGroup (Fin I₂) ℝ ∧
      (∀ (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → S 0 i j = 0) ∧
      X 0 = U 0 * S 0 * (V 0)ᵀ := by
  rw [isFullTSVD_iff, isOrthogonalTensor_fin_one_iff, isOrthogonalTensor_fin_one_iff,
    isFDiagonalTensor_fin_one_iff]
  exact ⟨fun ⟨hU, hV, hS, hX⟩ ↦ ⟨hU, hV, hS, by simpa [tProd_fin_one] using congrFun hX 0⟩,
    fun ⟨hU, hV, hS, hX⟩ ↦ ⟨hU, hV, hS, by ext k : 1; fin_cases k; simpa [tProd_fin_one] using hX⟩⟩

/-! ### 4. Two-stage compressed t-SVD, power iteration, and `3 × 2 × 3` witness -/

/-- Two-stage compressed t-SVD lifting: if `Q` is partially orthogonal and `(U_B, S, V)` is a
compact t-SVD of `B`, then `(Q * U_B, S, V)` is a compact t-SVD of `Q * B`. -/
theorem isCompactTSVD_tProd_left {I₁ M I₂ R I₃ : ℕ}
    {Q : TubalTensor I₁ M I₃} {B : TubalTensor M I₂ I₃}
    {U_B : TubalTensor M R I₃} {S : TubalTensor R R I₃} {V : TubalTensor I₂ R I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) (hB : IsCompactTSVD B U_B S V) :
    IsCompactTSVD (tProd Q B) (tProd Q U_B) S V := by
  obtain ⟨hUB, hV, hS, rfl⟩ := hB
  exact ⟨hQ.tProd hUB, hV, hS, by rw [← tProd_assoc, ← tProd_assoc]⟩
/-- Triangle-inequality Frobenius error bound for two-stage compressed t-SVD. -/
theorem tubalFrobNorm_sub_compressed_tsvd_le {I₁ M I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ M I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) (B B_R : TubalTensor M I₂ I₃) :
    tubalFrobNorm (X - tProd Q B_R) ≤
      tubalFrobNorm (X - tProd Q B) + tubalFrobNorm (B - B_R) := by
  have hsplit : X - tProd Q B_R = (X - tProd Q B) + tProd Q (B - B_R) := by rw [tProd_sub]; abel
  rw [hsplit, ← tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor hQ (B - B_R),
    ← norm_tubalEuclideanEquiv, map_add, ← norm_tubalEuclideanEquiv, ← norm_tubalEuclideanEquiv]
  exact norm_add_le _ _
/-- Orthogonality of `X - Q * (Q^T * X)` to `Q * W` when `Q` is partially orthogonal. -/
theorem tubalInner_sub_proj_tProd_eq_zero {I₁ M I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ M I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) (W : TubalTensor M I₂ I₃) :
    tubalInner (X - tProd Q (tProd (transposeTensor Q) X)) (tProd Q W) = 0 := by
  rw [tubalInner_comm, tubalInner_tProd_left, tProd_sub, ← tProd_assoc, hQ, idTensor_tProd,
    sub_self, tubalInner_zero_right]
/-- **Exact Pythagorean error identity for two-stage compressed t-SVD** (`B = Q^T * X`). -/
theorem tubalFrobNorm_sub_compressed_tsvd_sq {I₁ M I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ M I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) (Z : TubalTensor M I₂ I₃) :
    tubalFrobNorm (X - tProd Q Z) ^ 2 =
      tubalFrobNorm (X - tProd Q (tProd (transposeTensor Q) X)) ^ 2 +
        tubalFrobNorm (tProd (transposeTensor Q) X - Z) ^ 2 := by
  let B := tProd (transposeTensor Q) X
  have hsplit : X - tProd Q Z = (X - tProd Q B) + tProd Q (B - Z) := by rw [tProd_sub]; abel
  have horth : tubalInner (X - tProd Q B) (tProd Q (B - Z)) = 0 :=
    tubalInner_sub_proj_tProd_eq_zero X hQ (B - Z)
  rw [hsplit, tubalFrobNorm_sq, tubalInner_add_left, tubalInner_add_right, tubalInner_add_right,
    horth, tubalInner_comm (tProd Q (B - Z)), horth, ← tubalFrobNorm_sq, ← tubalFrobNorm_sq,
    tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor hQ (B - Z)]
  ring

/-- Subspace power-iteration tensor `(X * X^T)^{* q} * X`. -/
def powerIterTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (q : ℕ) :
    TubalTensor I₁ I₂ I₃ := tProd (tProdPow (tProd X (transposeTensor X)) q) X
theorem powerIterTensor_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (q : ℕ) :
    powerIterTensor X q = tProd (tProdPow (tProd X (transposeTensor X)) q) X := rfl
@[simp, grind =] theorem powerIterTensor_zero {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    powerIterTensor X 0 = X := idTensor_tProd X
/-- General compact t-SVD identity for `powerIterTensor X q` without assuming `S^T = S`. -/
theorem powerIterTensor_eq_general_of_isCompactTSVD {I₁ I₂ R I₃ : ℕ}
    {X : TubalTensor I₁ I₂ I₃} {U : TubalTensor I₁ R I₃}
    {S : TubalTensor R R I₃} {V : TubalTensor I₂ R I₃}
    (h : IsCompactTSVD X U S V) (q : ℕ) :
    powerIterTensor X q =
      tProd (tProd U (tProd (tProdPow (tProd S (transposeTensor S)) q) S)) (transposeTensor V) := by
  obtain ⟨hU, hV, _, hX⟩ := h
  have hXXT : tProd X (transposeTensor X) =
      tProd (tProd U (tProd S (transposeTensor S))) (transposeTensor U) := by
    conv_lhs => rw [hX]
    rw [transposeTensor_tProd, transposeTensor_transposeTensor, transposeTensor_tProd,
      tProd_assoc, ← tProd_assoc (transposeTensor V), hV, idTensor_tProd,
      ← tProd_assoc, ← tProd_assoc, tProd_assoc U S (transposeTensor S)]
  have hAU : tProd (tProd X (transposeTensor X)) U = tProd U (tProd S (transposeTensor S)) := by
    rw [hXXT, tProd_assoc (tProd U _) (transposeTensor U) U, hU, tProd_idTensor]
  have hpowU : ∀ n : ℕ, tProd (tProdPow (tProd X (transposeTensor X)) n) U =
      tProd U (tProdPow (tProd S (transposeTensor S)) n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [tProdPow_succ, tProd_assoc, hAU, ← tProd_assoc, ih, tProd_assoc, ← tProdPow_succ]
  rw [powerIterTensor_def]
  conv_lhs => rhs; rw [hX]
  rw [tProd_assoc U S (transposeTensor V), ← tProd_assoc, hpowU q,
    tProd_assoc U _ (tProd S (transposeTensor V)), ← tProd_assoc _ S (transposeTensor V),
    ← tProd_assoc]

/-- Odd singular-tube power identity `(X * X^T)^{* q} * X = U * S^{* (2q + 1)} * V^T` whenever
`transposeTensor S = S` (which holds automatically for `truncatedTSVDFactors`). -/
theorem powerIterTensor_eq_of_isCompactTSVD {I₁ I₂ R I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃}
    {U : TubalTensor I₁ R I₃} {S : TubalTensor R R I₃} {V : TubalTensor I₂ R I₃}
    (h : IsCompactTSVD X U S V) (hS_symm : transposeTensor S = S) (q : ℕ) :
    powerIterTensor X q = tProd (tProd U (tProdPow S (2 * q + 1))) (transposeTensor V) ∧
    IsCompactTSVD (powerIterTensor X q) U (tProdPow S (2 * q + 1)) V := by
  have hodd : ∀ n : ℕ, tProd (tProdPow (tProd S S) n) S = tProdPow S (2 * n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [tProdPow_succ, ← tProd_assoc (tProdPow (tProd S S) n) S S, ih, ← tProdPow_succ,
        ← tProdPow_succ, show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]
  have heq : powerIterTensor X q =
      tProd (tProd U (tProdPow S (2 * q + 1))) (transposeTensor V) := by
    rw [powerIterTensor_eq_general_of_isCompactTSVD h q, hS_symm, hodd q]
  exact ⟨heq, h.1, h.2.1, h.2.2.1.tProdPow (2 * q + 1), heq⟩
/-- Unconditional odd singular-tube power identity `(X * X^T)^{* q} * X = U * S^{* (2q + 1)} * V^T`
for the canonical Algorithm 2 t-SVD `truncatedTSVDFactors X (tubalRank X) (tubalRank_le_min X)`. -/
theorem powerIterTensor_eq_truncatedTSVDFactors {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) :
    let f := truncatedTSVDFactors X (tubalRank X) (tubalRank_le_min X)
    IsCompactTSVD X f.1 f.2.1 f.2.2 ∧
      powerIterTensor X q = tProd (tProd f.1 (tProdPow f.2.1 (2 * q + 1))) (transposeTensor f.2.2) ∧
      IsCompactTSVD (powerIterTensor X q) f.1 (tProdPow f.2.1 (2 * q + 1)) f.2.2 := by
  obtain ⟨hcomp, hS_symm, _⟩ :=
    isCompactTSVD_truncatedTSVDFactors X (tubalRank X) (tubalRank_le_min X)
  rw [truncatedTSVD_eq_self_of_tubalRank_le le_rfl] at hcomp
  exact ⟨hcomp, powerIterTensor_eq_of_isCompactTSVD hcomp hS_symm q⟩
/-- Counterexample on `1 \times 1 \times 3` tensors showing that for an arbitrary compact t-SVD
`X = U * S * V^T` with `S^T \ne S`, `(X * X^T)^q * X` need not equal `U * S^{* (2q + 1)} * V^T`. -/
theorem not_powerIterTensor_eq_odd_pow_of_asymmetric_fdiag :
    ∃ (X U S V : TubalTensor 1 1 3),
      IsCompactTSVD X U S V ∧
        powerIterTensor X 1 ≠ tProd (tProd U (tProdPow S 3)) (transposeTensor V) := by
  let S : TubalTensor 1 1 3 := fun k ↦ if k = 1 then 1 else 0
  have hU : IsPartiallyOrthogonalTensor (idTensor 1 3) := (isOrthogonalTensor_idTensor 1 3).1
  have hS : IsFDiagonalTensor S := fun _ i j hij ↦ absurd (Subsingleton.elim i j ▸ rfl) hij
  refine ⟨S, idTensor 1 3, S, idTensor 1 3, ⟨hU, hU, hS, by simp⟩, fun h ↦ ?_⟩
  have h000 := congrFun (congrFun (congrFun h 0) 0) 0
  have hk0 : (-1 : Fin 3) = 2 := by decide
  simp [powerIterTensor, tProdPow, tProd_apply, Fin.sum_univ_three, idTensor_slice, S, hk0] at h000
/-- Fourier singular-value amplification under subspace power iteration:
`\sigma_i(\widehat{(X * X^T)^{* q} * X}_k) = \sigma_i(\widehat{X}_k)^{2q + 1}`. -/
theorem singularValues_fftTensor_powerIterTensor {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (k : Fin I₃) (i : Fin (min I₁ I₂)) :
    (Matrix.toEuclideanLin (fftTensor (powerIterTensor X q) k)).singularValues i =
      ((Matrix.toEuclideanLin (fftTensor X k)).singularValues i) ^ (2 * q + 1) := by
  obtain ⟨U, V, σ, ⟨hnonneg, hanti, hA⟩, hσ⟩ := Matrix.exists_unitary_full_svd (fftTensor X k)
  let Um : Matrix (Fin I₁) (Fin I₁) ℂ := U; let Vm : Matrix (Fin I₂) (Fin I₂) ℂ := V
  have hUU : Umᴴ * Um = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.2]
  have hUUm : Um * Umᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2]
  have hVV : Vmᴴ * Vm = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp V.2]
  let D := Matrix.rectDiagMatrix (m := I₁) (n := I₂) (fun j ↦ (σ j : ℂ))
  let p : Fin I₁ → ℂ := fun a ↦ if ha : (a : ℕ) < min I₁ I₂ then (σ ⟨a, ha⟩ : ℂ) ^ 2 else 0
  have hDD : D * Dᴴ = Matrix.diagonal p := by
    ext a b; rw [Matrix.mul_apply]
    by_cases ha : (a : ℕ) < min I₁ I₂
    · rw [Finset.sum_eq_single ⟨a, (Nat.lt_min.mp ha).2⟩]
      · by_cases hab : a = b
        · subst hab; simp [D, p, Matrix.rectDiagMatrix_apply, (Nat.lt_min.mp ha).2, sq]
        · simp [D, hab, Matrix.rectDiagMatrix_apply, (Fin.val_ne_of_ne hab).symm]
      · exact fun c _ hc ↦ by
          simp [D, Matrix.rectDiagMatrix_apply, show (a : ℕ) ≠ c from fun h ↦ hc (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun c _ ↦ by simp [D, Matrix.rectDiagMatrix_apply,
        show (a : ℕ) ≠ c from fun h ↦ ha (Nat.lt_min.mpr ⟨a.2, h ▸ c.2⟩)]]
      by_cases hab : a = b
      · subst hab; rw [Matrix.diagonal_apply_eq]; simp only [p, dite_eq_right ha]
      · simp [hab]
  have hAAH : fftTensor X k * (fftTensor X k)ᴴ = Um * Matrix.diagonal p * Umᴴ := by
    conv_lhs => rw [hA]
    change (Um * D * Vmᴴ) * (Um * D * Vmᴴ)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vmᴴ, hVV, Matrix.one_mul, ← Matrix.mul_assoc D, hDD]
  have hconj_pow : ∀ n : ℕ,
      (Um * Matrix.diagonal p * Umᴴ) ^ n = Um * Matrix.diagonal (p ^ n) * Umᴴ := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, Pi.one_def, Matrix.diagonal_one, Matrix.mul_one, hUUm]
    | succ n ih =>
      rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umᴴ Um, hUU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
        Matrix.diagonal_mul_diagonal, pow_succ p n]; rfl
  have hD_pow : Matrix.diagonal (p ^ q) * D =
      Matrix.rectDiagMatrix (fun j ↦ ((σ j ^ (2 * q + 1) : ℝ) : ℂ)) := by
    ext r c; rw [Matrix.diagonal_mul, Pi.pow_apply]
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · have hr : (r : ℕ) < min I₁ I₂ := Nat.lt_min.mpr ⟨r.2, hrc ▸ c.2⟩
      simp only [p, dite_eq_left hr, D, Matrix.rectDiagMatrix_apply, dite_eq_left hrc,
        ← pow_mul, ← pow_succ]; push_cast; rfl
    · simp only [D, Matrix.rectDiagMatrix_apply, dite_eq_right hrc, mul_zero]
  have hSVD_q : Matrix.IsUnitaryFullSVD (fftTensor (powerIterTensor X q) k) U
      (fun j ↦ σ j ^ (2 * q + 1)) V := by
    refine ⟨fun j ↦ pow_nonneg (hnonneg j) _,
      fun a b hab ↦ pow_le_pow_left₀ (hnonneg b) (hanti hab) _, ?_⟩
    rw [powerIterTensor_def, fftTensor_tProd, fftTensor_tProdPow, fftTensor_tProd,
      fftTensor_transposeTensor, hAAH, hconj_pow q]
    conv_lhs => rhs; rw [hA]
    change (Um * Matrix.diagonal (p ^ q) * Umᴴ) * (Um * D * Vmᴴ) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Umᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _), hD_pow]
    rfl
  rw [← Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD_q i, hσ i]
/-- Genuine `3 × 2 × 3` non-diagonal witness tensor verifying joint consistency of `tubalRank`,
`fullTSVDFactors`, `truncatedTSVD`, `tubalOrth`, the compressed t-SVD Pythagorean identity, and
`powerIterTensor`. -/
theorem tubalDecompositions_witness_3x2x3 :
    ∃ X : TubalTensor 3 2 3,
      ¬ IsFDiagonalTensor X ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ tubalRank X = 2 ∧
      IsFullTSVD X (fullTSVDFactors X).1 (fullTSVDFactors X).2.1 (fullTSVDFactors X).2.2 ∧
      tubalRank (truncatedTSVD X 1) ≤ 1 ∧
      (∀ Y : TubalTensor 3 2 3, tubalRank Y ≤ 1 →
        tubalFrobNorm (X - truncatedTSVD X 1) ≤ tubalFrobNorm (X - Y)) ∧
      IsThinTQR X (tubalOrth X (by decide)) (thinTQRFactors X (by decide)).2 ∧
      (let Q := tubalOrth X (by decide); let B := tProd (transposeTensor Q) X
       tubalFrobNorm (X - tProd Q (truncatedTSVD B 1)) ^ 2 =
         tubalFrobNorm (X - tProd Q B) ^ 2 + tubalFrobNorm (B - truncatedTSVD B 1) ^ 2) := by
  let X : TubalTensor 3 2 3 := fun
    | 0 => Matrix.of fun | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | _, _ => 0
    | 1 => Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0
    | 2 => Matrix.of fun | 0, 1 => -1 | 1, 0 => -1 | _, _ => 0
  have hnot_fdiag : ¬ IsFDiagonalTensor X := fun h ↦ by
    have h10 := h 0 1 0 (by decide); norm_num [X] at h10
  have hX1 : X 1 ≠ 0 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [X] at h01
  have hX2 : X 2 ≠ 0 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; norm_num [X] at h01
  have hfft0 : fftTensor X 0 = Matrix.of fun
      | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | _, _ => 0 := by
    ext i j; rw [fftTensor_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [X]
  have hinj : Function.Injective (fftTensor X 0).mulVecLin := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h2 := congrFun huv 2; rw [hfft0] at h0 h2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h2; ext j; fin_cases j <;> assumption
  have hrank0 : (fftTensor X 0).rank = 2 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htrank : tubalRank X = 2 := by
    have := rank_fftTensor_le_tubalRank X 0; have := tubalRank_le_min X; omega
  have h23 : (2 : ℕ) ≤ 3 := by decide
  exact ⟨X, hnot_fdiag, hX1, hX2, htrank, isFullTSVD_fullTSVDFactors X,
    tubalRank_truncatedTSVD_le X 1, fun _ hY ↦ tubalFrobNorm_sub_truncatedTSVD_le X hY,
    (isThinTQR_thinTQRFactors X h23).1,
    tubalFrobNorm_sub_compressed_tsvd_sq X (isPartiallyOrthogonalTensor_tubalOrth X h23) _⟩
end Papers.arxiv_2207_08307
