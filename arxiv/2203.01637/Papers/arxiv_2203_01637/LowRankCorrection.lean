module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrine O Bangsgaard, Genoveva Burca,
   Evelina Ametova, Martin S Andersen, Jakob S Jørgensen, "Low-rank flat-field correction for
   artifact reduction in spectral computed tomography", arXiv:2203.01637,
   https://arxiv.org/abs/2203.01637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2203_01637.FlatFieldStacking
public import Papers.arxiv_2203_01637.ForwardModel

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Low-Rank Spectral Flat-Field Correction and Eckart–Young–Mirsky Bounds

This module formalizes Section 2.1 (low-rank approximation) of Bangsgaard, Burca, Ametova,
Andersen, and Jørgensen (2022), *Low-rank flat-field correction for artifact reduction in spectral
computed tomography* (`arXiv:2203.01637`), under standard Lean axioms.

Specifically, we formalize:

1. **Full SVD rank-$l$ truncation and Eckart–Young–Mirsky optimality**: the rank-$l$ truncated SVD
   $F^l = \sum_{i=1}^l \sigma_i U_i V_i^T$ from a full ordered SVD $F = U \Sigma V^T$, its
   residual factorization $F - F^l = U \Sigma_{>l} V^T$, rank bound $\mathrm{rank}(F^l) \le l$,
   exact residual norms in both the Euclidean spectral operator norm and the Frobenius norm,
   Eckart–Young–Mirsky global rank-$l$ optimality in both norms, and spectral-gap bridges to
   `Matrix.truncSvdTol` and `Matrix.truncatedSVD`.
2. **Relative approximation errors and Eq. (6) counterexample**: the repaired spectral-norm
   relative error $\|F^l - F\|_2 / \|F\|_2 = \sigma_{l+1} / \sigma_1$, the exact Frobenius-norm
   relative error $\|F^l - F\|_{\mathrm{F}} / \|F\|_{\mathrm{F}} =
   (\sum_{i > l} \sigma_i^2)^{1/2} / (\sum_i \sigma_i^2)^{1/2}$, and a compiling positive rank-2
   counterexample demonstrating that the Frobenius-norm formula in Eq. (6) differs from
   $\sigma_{l+1} / \sigma_1$.
3. **Low-rank flat-field estimator and bridges**: the estimator
   $\hat{Z} = \frac{1}{s}(\mathbf{1}_s^T \otimes I_{r \times r}) F^l$ (`lowRankFlatFieldEstWith`,
   `lowRankFlatFieldEst`), rank bounds, full-rank and $s = 1$ reductions, $1/\sqrt{s}$ contraction
   bounds relative to `flatFieldMean`, exact recovery of rank-1 separable spectral flat-fields,
   sinogram log-perturbation bridge to `ForwardModel.discreteForwardModel`, and concrete `s = 8`
   and `s = 1` positive witnesses.

## Main declarations

- `Papers.arxiv_2203_01637.fullSVDTrunc`, `fullSVDSigmaTail`,
  `fullSVDTrunc_eq_mul_diagonal_mul_transpose`,
  `sub_fullSVDTrunc_eq_full_mul_sigmaTail_mul_transpose`,
  `rank_fullSVDTrunc_le`: full SVD truncation and residual factorization.
- `Papers.arxiv_2203_01637.l2_opNorm_sub_fullSVDTrunc_eq`,
  `frobenius_norm_sub_fullSVDTrunc_sq`, `eckartYoungMirsky_l2_opNorm_opt`,
  `eckartYoungMirsky_frobenius_opt`, `fullSVDTrunc_eq_truncSvdTol_of_gap`,
  `fullSVDTrunc_eq_truncatedSVD_of_gap`: exact residual norms, Eckart–Young–Mirsky optimality, and
  bridges to `Matrix.truncSvdTol` and `Matrix.truncatedSVD`.
- `Papers.arxiv_2203_01637.l2_opNorm_relError_fullSVDTrunc_eq`,
  `frobenius_norm_relError_fullSVDTrunc_eq`, `exists_eq_approxerror_frobenius_counterexample`:
  relative error formulas and Frobenius counterexample to Eq. (6).
- `Papers.arxiv_2203_01637.lowRankFlatFieldEstWith`, `lowRankFlatFieldEst`,
  `l2_opNorm_lowRankFlatFieldEst_sub_flatFieldMean_le`,
  `frobenius_norm_lowRankFlatFieldEst_sub_flatFieldMean_le`,
  `lowRankFlatFieldEst_rankOne_separable`, `neg_log_div_discreteForwardModel_lowRank`,
  `exists_lowRankFlatFieldEst_witness`: low-rank flat-field estimator, contraction bounds,
  rank-1 separable recovery, sinogram bridge, and positive witnesses.

## Source correspondence

- `main_spectral.tex`, Section 2.1:
  - Eqs. (4)–(5) (full SVD and rank-$l$ truncation $F^l$): `fullSVDTrunc`,
    `fullSVDTrunc_eq_mul_diagonal_mul_transpose`, `rank_fullSVDTrunc_le`,
    `l2_opNorm_sub_fullSVDTrunc_eq`, `frobenius_norm_sub_fullSVDTrunc_sq`,
    `eckartYoungMirsky_l2_opNorm_opt`, `eckartYoungMirsky_frobenius_opt`.
  - Eq. (6), : `l2_opNorm_relError_fullSVDTrunc_eq`,
    `l2_opNorm_relError_fullSVDTrunc_eq_of_lt`, `frobenius_norm_relError_fullSVDTrunc_eq`,
    `exists_eq_approxerror_frobenius_counterexample`.
  - Eq. (7), : `lowRankFlatFieldEstWith`, `lowRankFlatFieldEst`,
    `l2_opNorm_lowRankFlatFieldEst_sub_flatFieldMean_le`,
    `frobenius_norm_lowRankFlatFieldEst_sub_flatFieldMean_le`,
    `lowRankFlatFieldEst_rankOne_separable`, `neg_log_div_discreteForwardModel_lowRank`.

## Formalization Notes

In `main_spectral.tex` (`arXiv:2203.01637`, Section 2.1,
), Eq. (6) writes the relative approximation error as
$\|F^l - F\|_{\mathrm{F}} / \|F\|_{\mathrm{F}} = \sigma_{l+1} / \sigma_1$ using the Frobenius
norm $\|\cdot\|_{\mathrm{F}}$ while stating the spectral-norm formula $\sigma_{l+1} / \sigma_1$.
The equality holds in the spectral norm $\|F^l - F\|_2 / \|F\|_2 = \sigma_{l+1} / \sigma_1$
(`l2_opNorm_relError_fullSVDTrunc_eq_of_lt`), whereas in the Frobenius norm the exact relative
error is $(\sum_{i > l} \sigma_i^2)^{1/2} / (\sum_i \sigma_i^2)^{1/2}$
(`frobenius_norm_relError_fullSVDTrunc_eq`), which fails to equal $\sigma_{l+1} / \sigma_1$ in
general (with strict inequality $< \sigma_{l+1} / \sigma_1$ whenever $l = \mathrm{rank}(F) - 1$
with $\mathrm{rank}(F) \ge 2$), as witnessed by the positive $s = 8, r = 2, m = 2$ rank-2 stack
`exists_eq_approxerror_frobenius_counterexample` (where the Frobenius relative error is
$1/\sqrt{5}$ while $\sigma_2/\sigma_1 = 1/2$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_01637

open scoped Matrix

/-! ### 1. Full SVD Truncation and Residual Factorization -/

section SVDTruncation

/-- Rank-`l` truncated SVD approximant constructed from a full SVD `D : Matrix.FullSVD a b`
by summing the leading `l` rank-one singular outer products `D.s i • (u_i ⊗ v_i)`. -/
def fullSVDTrunc {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) : Matrix (Fin a) (Fin b) ℝ :=
  ∑ i : Fin (min a b),
    if (i : ℕ) < l then
      D.s i • Matrix.vecMulVec (fun row ↦ D.U row (Fin.castLE (min_le_left a b) i))
        (fun col ↦ D.V col (Fin.castLE (min_le_right a b) i))
    else 0

/-- Definitional expansion of `fullSVDTrunc`. -/
theorem fullSVDTrunc_def {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    fullSVDTrunc D l =
      ∑ i : Fin (min a b),
        if (i : ℕ) < l then
          D.s i • Matrix.vecMulVec (fun row ↦ D.U row (Fin.castLE (min_le_left a b) i))
            (fun col ↦ D.V col (Fin.castLE (min_le_right a b) i))
        else 0 :=
  rfl

/-- Truncation to rank `0` vanishes identically. -/
@[simp, grind =]
theorem fullSVDTrunc_zero {a b : ℕ} (D : Matrix.FullSVD a b) : fullSVDTrunc D 0 = 0 := by
  simp [fullSVDTrunc_def]

/-- Entrywise expansion of `fullSVDTrunc`. -/
@[simp, grind =]
theorem fullSVDTrunc_apply {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) (row : Fin a)
    (col : Fin b) :
    fullSVDTrunc D l row col =
      ∑ i : Fin (min a b),
        if (i : ℕ) < l then
          D.s i * D.U row (Fin.castLE (min_le_left a b) i) *
            D.V col (Fin.castLE (min_le_right a b) i)
        else 0 := by
  simp only [fullSVDTrunc_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_assoc]
  · rw [Matrix.zero_apply]

/-- Matrix-product form of `fullSVDTrunc` via the thin factors `D.toThin.U` and `D.toThin.V`. -/
theorem fullSVDTrunc_eq_mul_diagonal_mul_transpose {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    fullSVDTrunc D l =
      D.toThin.U * Matrix.diagonal (fun i : Fin (min a b) ↦ if (i : ℕ) < l then D.s i else 0) *
        D.toThin.Vᵀ := by
  ext row col
  rw [fullSVDTrunc_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.FullSVD.toThin_U,
    Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, Matrix.submatrix_apply]
  simp only [id_eq]
  split_ifs <;> ring

/-- When `min a b ≤ l`, `fullSVDTrunc D l` recovers the full SVD matrix `D.eval`. -/
theorem fullSVDTrunc_eq_eval_of_le {a b : ℕ} (D : Matrix.FullSVD a b) {l : ℕ}
    (hl : min a b ≤ l) : fullSVDTrunc D l = D.eval := by
  have hdiag : (fun i : Fin (min a b) ↦ if (i : ℕ) < l then D.s i else 0) = D.s := by
    funext i
    simp [lt_of_lt_of_le i.isLt hl]
  rw [fullSVDTrunc_eq_mul_diagonal_mul_transpose, hdiag, ← Matrix.FullSVD.toThin_s,
    ← Matrix.CompactSVD.eval_def, Matrix.FullSVD.toThin_eval]

/-- The `a × b` rectangular tail singular-value matrix keeping diagonal entries `D.s i` with
`l ≤ i` and setting earlier entries and off-diagonal entries to `0`. -/
def fullSVDSigmaTail {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 = j.1 ∧ l ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩⟩ else 0

/-- Definitional expansion of `fullSVDSigmaTail`. -/
theorem fullSVDSigmaTail_def {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    fullSVDSigmaTail D l =
      Matrix.of fun i j ↦
        if h : i.1 = j.1 ∧ l ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩⟩ else 0 :=
  rfl

/-- Entrywise formula for `fullSVDSigmaTail`. -/
@[simp, grind =]
theorem fullSVDSigmaTail_apply {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) (i : Fin a)
    (j : Fin b) :
    fullSVDSigmaTail D l i j =
      if h : i.1 = j.1 ∧ l ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩⟩ else 0 :=
  rfl

private lemma eval_sub_fullSVDTrunc_eq_thin_tail {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    D.eval - fullSVDTrunc D l =
      D.toThin.U * Matrix.diagonal (fun i : Fin (min a b) ↦ if l ≤ (i : ℕ) then D.s i else 0) *
        D.toThin.Vᵀ := by
  rw [← Matrix.FullSVD.toThin_eval, Matrix.CompactSVD.eval_def, Matrix.FullSVD.toThin_s,
    fullSVDTrunc_eq_mul_diagonal_mul_transpose, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]
  refine congrArg (fun M ↦ D.toThin.U * M * D.toThin.Vᵀ) ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < l
    · have hnot : ¬ l ≤ (i : ℕ) := not_le_of_gt hi
      simp [hi, hnot]
    · have hle : l ≤ (i : ℕ) := not_lt.mp hi
      simp [hi, hle]
  · simp [hij]

private lemma thin_tail_eq_full_sigmaTail {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    D.toThin.U * Matrix.diagonal (fun i : Fin (min a b) ↦ if l ≤ (i : ℕ) then D.s i else 0) *
        D.toThin.Vᵀ =
      D.U * fullSVDSigmaTail D l * D.Vᵀ := by
  ext row col
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hleft_thin : ∀ k : Fin (min a b),
      (D.toThin.U *
          Matrix.diagonal (fun i : Fin (min a b) ↦ if l ≤ (i : ℕ) then D.s i else 0)) row k =
        if l ≤ (k : ℕ) then D.U row (Fin.castLE (min_le_left a b) k) * D.s k else 0 := by
    intro k
    rw [Matrix.mul_diagonal, Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq]
    split_ifs <;> simp
  have hleft_full : ∀ j : Fin b,
      (D.U * fullSVDSigmaTail D l) row j =
        if hj : j.1 < a ∧ l ≤ j.1 then
          D.U row ⟨j.1, hj.1⟩ * D.s ⟨j.1, Nat.lt_min.2 ⟨hj.1, j.2⟩⟩
        else 0 := by
    intro j
    rw [Matrix.mul_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1, hj.1⟩]
      · simp [fullSVDSigmaTail_apply, hj.2]
      · intro i _ hi
        have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        simp [fullSVDSigmaTail_apply, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ (i.1 = j.1 ∧ l ≤ i.1) := fun h ↦ hj ⟨h.1 ▸ i.2, h.1 ▸ h.2⟩
      simp [fullSVDSigmaTail_apply, hnot]
  have hterm_full :
      ∑ j : Fin b, (D.U * fullSVDSigmaTail D l) row j * D.Vᵀ j col =
        ∑ j : Fin b,
          if hj : j.1 < a ∧ l ≤ j.1 then
            D.U row ⟨j.1, hj.1⟩ * D.s ⟨j.1, Nat.lt_min.2 ⟨hj.1, j.2⟩⟩ * D.V col j
          else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hleft_full j, Matrix.transpose_apply]
    split_ifs <;> simp
  have hterm_thin :
      ∑ k : Fin (min a b),
          (D.toThin.U *
              Matrix.diagonal (fun i : Fin (min a b) ↦ if l ≤ (i : ℕ) then D.s i else 0))
            row k *
            D.toThin.Vᵀ k col =
        ∑ k : Fin (min a b),
          if l ≤ (k : ℕ) then
            D.U row (Fin.castLE (min_le_left a b) k) * D.s k *
              D.V col (Fin.castLE (min_le_right a b) k)
          else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hleft_thin k, Matrix.transpose_apply, Matrix.FullSVD.toThin_V, Matrix.submatrix_apply,
      id_eq]
    split_ifs <;> simp
  rw [hterm_thin, hterm_full]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin b ↦ j.1 < a)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij
      (fun k _ ↦ Fin.castLE (min_le_right a b) k)
      (fun k _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le k.2 (min_le_left a b)⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective (min_le_right a b) h)
      (fun j hj ↦ ⟨⟨j.1, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hj).2, j.2⟩⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    have hka : k.1 < a := lt_of_lt_of_le k.2 (min_le_left a b)
    by_cases hk : l ≤ (k : ℕ)
    · have hcond : (Fin.castLE (min_le_right a b) k).1 < a ∧
          l ≤ (Fin.castLE (min_le_right a b) k).1 := ⟨hka, hk⟩
      rw [ite_eq_left hk, dite_eq_left hcond]
      rfl
    · simp [hk]
  · intro j _ hj
    have hja : ¬ j.1 < a := by simpa using hj
    have hcond : ¬ (j.1 < a ∧ l ≤ j.1) := fun h ↦ hja h.1
    simp [hcond]

/-- Residual factorization `D.eval - fullSVDTrunc D l = D.U * fullSVDSigmaTail D l * D.Vᵀ`. -/
theorem eval_sub_fullSVDTrunc_eq_mul_sigmaTail_mul_transpose {a b : ℕ}
    (D : Matrix.FullSVD a b) (l : ℕ) :
    D.eval - fullSVDTrunc D l = D.U * fullSVDSigmaTail D l * D.Vᵀ :=
  (eval_sub_fullSVDTrunc_eq_thin_tail D l).trans (thin_tail_eq_full_sigmaTail D l)

/-- Full SVD residual factorization `F - fullSVDTrunc D l = D.U * fullSVDSigmaTail D l * D.Vᵀ`
whenever `D.IsFullSVD F`. -/
theorem sub_fullSVDTrunc_eq_full_mul_sigmaTail_mul_transpose {a b : ℕ}
    {D : Matrix.FullSVD a b} {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (l : ℕ) :
    F - fullSVDTrunc D l = D.U * fullSVDSigmaTail D l * D.Vᵀ := by
  have hF : F = D.eval := (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.2.2
  rw [hF]
  exact eval_sub_fullSVDTrunc_eq_mul_sigmaTail_mul_transpose D l

/-- The rank-`l` truncated SVD approximant has matrix rank at most `l`. -/
theorem rank_fullSVDTrunc_le {a b : ℕ} (D : Matrix.FullSVD a b) (l : ℕ) :
    (fullSVDTrunc D l).rank ≤ l := by
  let w : Fin (min a b) → ℝ := fun i ↦ if (i : ℕ) < l then D.s i else 0
  rw [fullSVDTrunc_eq_mul_diagonal_mul_transpose]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  rw [Matrix.rank_diagonal]
  have hsub :
      (Finset.univ.filter fun i : Fin (min a b) ↦ w i ≠ 0) ⊆
        Finset.univ.filter fun i : Fin (min a b) ↦ (i : ℕ) < l := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi ⊢
    by_contra hnot
    exact hi (by simp [hnot])
  calc
    Fintype.card {i : Fin (min a b) // w i ≠ 0}
        = (Finset.univ.filter fun i : Fin (min a b) ↦ w i ≠ 0).card :=
          Fintype.card_subtype _
    _ ≤ (Finset.univ.filter fun i : Fin (min a b) ↦ (i : ℕ) < l).card :=
          Finset.card_le_card hsub
    _ = min (min a b) l := Fin.card_filter_val_lt
    _ ≤ l := min_le_right _ _

end SVDTruncation

/-! ### 2. Exact Residual Norms, Eckart–Young–Mirsky Optimality, and TSVD Bridges -/

section ResidualNormsAndOptimality

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  (Matrix.mem_unitaryGroup_iff (A := Q)).mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma transpose_mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  (Matrix.mem_unitaryGroup_iff (A := Qᵀ)).mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma fullSVD_mem_unitary_U {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) :
    D.U ∈ Matrix.unitaryGroup (Fin a) ℝ :=
  mem_unitaryGroup_of_mem_orthogonalGroup (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).1

private lemma fullSVD_transpose_mem_unitary_V {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) :
    D.Vᵀ ∈ Matrix.unitaryGroup (Fin b) ℝ :=
  transpose_mem_unitaryGroup_of_mem_orthogonalGroup
    (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.1

private lemma fullSVDSigmaTail_eq_zero_of_le {a b : ℕ} (D : Matrix.FullSVD a b) {l : ℕ}
    (hl : min a b ≤ l) : fullSVDSigmaTail D l = 0 := by
  ext i j
  rw [fullSVDSigmaTail_apply, Matrix.zero_apply]
  have hnot : ¬ (i.1 = j.1 ∧ l ≤ i.1) := fun h ↦ by
    have hmin : i.1 < min a b := Nat.lt_min.2 ⟨i.2, h.1 ▸ j.2⟩
    omega
  simp [hnot]

section L2OpNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_fullSVDSigmaTail_of_le {a b : ℕ} (D : Matrix.FullSVD a b) {l : ℕ}
    (hl : min a b ≤ l) : ‖fullSVDSigmaTail D l‖ = 0 := by
  rw [fullSVDSigmaTail_eq_zero_of_le D hl, norm_zero]

private lemma l2_opNorm_fullSVDSigmaTail_of_lt {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} (hl : l < min a b) :
    ‖fullSVDSigmaTail D l‖ = D.s ⟨l, hl⟩ := by
  have hs_nonneg : ∀ i, 0 ≤ D.s i := (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.1
  have hs_anti : Antitone D.s := (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.2.1
  let S : Matrix (Fin a) (Fin b) ℝ := fullSVDSigmaTail D l
  let T : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) S
  have hnorm_eq : ‖S‖ = ‖T‖ := Matrix.l2_opNorm_def S
  rw [hnorm_eq]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (hs_nonneg ⟨l, hl⟩) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (hs_nonneg ⟨l, hl⟩) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin a,
        ‖(T x) i‖ ^ 2 =
          if hi : i.1 < b ∧ l ≤ i.1 then
            (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi.1⟩⟩ * x ⟨i.1, hi.1⟩) ^ 2
          else 0 := by
      intro i
      have hTx : (T x) i = ∑ j : Fin b, S i j * x j := rfl
      rw [hTx]
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1, hi.1⟩]
        · simp only [S, fullSVDSigmaTail_apply, hi.2, and_self, ↓reduceDIte, Real.norm_eq_abs,
            sq_abs]
        · intro j _ hj
          have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [S, fullSVDSigmaTail_apply, hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have hzero : (∑ j : Fin b, S i j * x j) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬ (i.1 = j.1 ∧ l ≤ i.1) := fun h ↦ hi ⟨h.1 ▸ j.2, h.2⟩
          simp [S, fullSVDSigmaTail_apply, hnot]
        rw [hzero, norm_zero, zero_pow two_ne_zero]
    have hterm_le : ∀ i : Fin a,
        ‖(T x) i‖ ^ 2 ≤
          if hi : i.1 < b then D.s ⟨l, hl⟩ ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0 := by
      intro i
      rw [hcoord i]
      by_cases h1 : i.1 < b <;> by_cases h2 : l ≤ i.1
      · have hcond : i.1 < b ∧ l ≤ i.1 := ⟨h1, h2⟩
        simp only [dite_eq_left h1, dite_eq_left hcond, mul_pow, Real.norm_eq_abs, sq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hle : D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h1⟩⟩ ≤ D.s ⟨l, hl⟩ :=
          hs_anti (show (⟨l, hl⟩ : Fin (min a b)) ≤ ⟨i.1, Nat.lt_min.2 ⟨i.2, h1⟩⟩ from h2)
        exact pow_le_pow_left₀ (hs_nonneg _) hle 2
      · have hcond : ¬ (i.1 < b ∧ l ≤ i.1) := fun h ↦ h2 h.2
        simp only [dite_eq_left h1, dite_eq_right hcond]
        positivity
      · have hcond : ¬ (i.1 < b ∧ l ≤ i.1) := fun h ↦ h1 h.1
        simp only [dite_eq_right h1, dite_eq_right hcond, le_rfl]
      · have hcond : ¬ (i.1 < b ∧ l ≤ i.1) := fun h ↦ h1 h.1
        simp only [dite_eq_right h1, dite_eq_right hcond, le_rfl]
    have hsum_le :
        (∑ i : Fin a, ‖(T x) i‖ ^ 2) ≤
          ∑ i : Fin a, if hi : i.1 < b then D.s ⟨l, hl⟩ ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0 :=
      Finset.sum_le_sum fun i _ ↦ hterm_le i
    have hsum_eq :
        (∑ i : Fin a, if hi : i.1 < b then D.s ⟨l, hl⟩ ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j.1 < a), D.s ⟨l, hl⟩ ^ 2 * ‖x j‖ ^ 2 := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin a ↦ i.1 < b)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij'
          (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ ↦ Fin.ext rfl)
          (fun _ _ ↦ Fin.ext rfl)
          (fun i hi ↦ by
            have h1 : i.1 < b := (Finset.mem_filter.mp hi).2
            simp [h1])
      · intro i _ hi
        have hnot : ¬ i.1 < b := by simpa using hi
        simp [hnot]
    have hsum_b :
        (∑ j ∈ Finset.univ.filter (fun j : Fin b ↦ j.1 < a),
            D.s ⟨l, hl⟩ ^ 2 * ‖x j‖ ^ 2) ≤
          ∑ j : Fin b, D.s ⟨l, hl⟩ ^ 2 * ‖x j‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    rw [Finset.mul_sum]
    exact hsum_le.trans (hsum_eq.le.trans hsum_b)
  · let i₀ : Fin a := ⟨l, lt_of_lt_of_le hl (min_le_left a b)⟩
    let j₀ : Fin b := ⟨l, lt_of_lt_of_le hl (min_le_right a b)⟩
    let e : EuclideanSpace ℝ (Fin b) := EuclideanSpace.single j₀ (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hTe : (T e) i₀ = D.s ⟨l, hl⟩ := by
      have hval : (T e) i₀ = ∑ j : Fin b, S i₀ j * e j := rfl
      rw [hval, Finset.sum_eq_single j₀]
      · have hj0 : e j₀ = 1 := by simp [e, EuclideanSpace.single]
        simp [S, fullSVDSigmaTail_apply, i₀, j₀, hj0]
      · intro j _ hj
        have hj0 : e j = 0 := by simp [e, EuclideanSpace.single, hj]
        simp [hj0]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    have hle1 : D.s ⟨l, hl⟩ ≤ ‖(T e) i₀‖ := by
      rw [hTe, Real.norm_eq_abs, abs_of_nonneg (hs_nonneg ⟨l, hl⟩)]
    exact hle1.trans ((PiLp.norm_apply_le (T e) i₀).trans
      ((T.le_opNorm e).trans_eq (by rw [he, mul_one])))

/-- Exact Euclidean operator norm of `F - fullSVDTrunc D l` for `l < min a b`. -/
theorem l2_opNorm_sub_fullSVDTrunc_eq_of_lt {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} (hl : l < min a b) :
    ‖F - fullSVDTrunc D l‖ = D.s ⟨l, hl⟩ := by
  rw [sub_fullSVDTrunc_eq_full_mul_sigmaTail_mul_transpose hD l,
    Matrix.l2_opNorm_mul_unitary _ ⟨D.Vᵀ, fullSVD_transpose_mem_unitary_V hD⟩,
    Matrix.l2_opNorm_unitary_mul ⟨D.U, fullSVD_mem_unitary_U hD⟩ _,
    l2_opNorm_fullSVDSigmaTail_of_lt hD hl]

/-- Exact vanishing of `F - fullSVDTrunc D l` in Euclidean operator norm when `min a b ≤ l`. -/
theorem l2_opNorm_sub_fullSVDTrunc_eq_of_le {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} (hl : min a b ≤ l) :
    ‖F - fullSVDTrunc D l‖ = 0 := by
  rw [sub_fullSVDTrunc_eq_full_mul_sigmaTail_mul_transpose hD l,
    Matrix.l2_opNorm_mul_unitary _ ⟨D.Vᵀ, fullSVD_transpose_mem_unitary_V hD⟩,
    Matrix.l2_opNorm_unitary_mul ⟨D.U, fullSVD_mem_unitary_U hD⟩ _,
    l2_opNorm_fullSVDSigmaTail_of_le D hl]

/-- Exact Euclidean operator norm of the rank-`l` SVD truncation residual:
`‖F - fullSVDTrunc D l‖ = (Matrix.toEuclideanLin F).singularValues l`. -/
theorem l2_opNorm_sub_fullSVDTrunc_eq {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (l : ℕ) :
    ‖F - fullSVDTrunc D l‖ = (Matrix.toEuclideanLin F).singularValues l := by
  rcases lt_or_ge l (min a b) with hl | hle
  · rw [l2_opNorm_sub_fullSVDTrunc_eq_of_lt hD hl, hD.singularValues_eq ⟨l, hl⟩, Fin.val_mk]
  · rw [l2_opNorm_sub_fullSVDTrunc_eq_of_le hD hle]
    rcases min_le_iff.mp hle with ha | hb
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) ≤ l := by
        simpa [finrank_euclideanSpace, Fintype.card_fin] using ha
      exact ((Matrix.toEuclideanLin F).singularValues_of_finrank_le_right hfin).symm
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) ≤ l := by
        simpa [finrank_euclideanSpace, Fintype.card_fin] using hb
      exact ((Matrix.toEuclideanLin F).singularValues_of_finrank_le hfin).symm

/-- **Eckart–Young–Mirsky optimality in the spectral norm**: among all matrices `Q` of rank at most
`l`, `fullSVDTrunc D l` minimizes `‖F - Q‖` in `Matrix.Norms.L2Operator`. -/
theorem eckartYoungMirsky_l2_opNorm_opt {a b l : ℕ} {D : Matrix.FullSVD a b}
    {F Q : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (hQ : Q.rank ≤ l) :
    ‖F - fullSVDTrunc D l‖ ≤ ‖F - Q‖ := by
  rw [l2_opNorm_sub_fullSVDTrunc_eq hD]
  exact Matrix.singularValues_le_l2_opNorm_sub_of_rank_le F hQ

end L2OpNorm

section FrobeniusNorm

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Exact squared Frobenius norm of the rank-`l` SVD truncation residual:
`‖F - fullSVDTrunc D l‖ ^ 2 = ∑ i : Fin (min a b), if l ≤ (i : ℕ) then D.s i ^ 2 else 0`. -/
theorem frobenius_norm_sub_fullSVDTrunc_sq {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (l : ℕ) :
    ‖F - fullSVDTrunc D l‖ ^ 2 =
      ∑ i : Fin (min a b), if l ≤ (i : ℕ) then D.s i ^ 2 else 0 := by
  rw [sub_fullSVDTrunc_eq_full_mul_sigmaTail_mul_transpose hD l,
    Matrix.frobenius_norm_mul_unitary _ ⟨D.Vᵀ, fullSVD_transpose_mem_unitary_V hD⟩,
    Matrix.frobenius_norm_unitary_mul ⟨D.U, fullSVD_mem_unitary_U hD⟩ _,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hinner : ∀ i : Fin a,
      ∑ j : Fin b, fullSVDSigmaTail D l i j * fullSVDSigmaTail D l i j =
        if hi : i.1 < b then
          (if l ≤ i.1 then D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 else 0)
        else 0 := by
    intro i
    split_ifs with hi1 hi2
    · rw [Finset.sum_eq_single ⟨i.1, hi1⟩]
      · simp [fullSVDSigmaTail_apply, hi2, sq]
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [fullSVDSigmaTail_apply, hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (i.1 = j.1 ∧ l ≤ i.1) := fun h ↦ hi2 h.2
      simp [fullSVDSigmaTail_apply, hnot]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (i.1 = j.1 ∧ l ≤ i.1) := fun h ↦ hi1 (h.1 ▸ j.2)
      simp [fullSVDSigmaTail_apply, hnot]
  simp_rw [hinner]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin a ↦ i.1 < b)
    (Finset.subset_univ _)]
  · symm
    refine Finset.sum_bij
      (fun k _ ↦ Fin.castLE (min_le_left a b) k)
      (fun k _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le k.2 (min_le_right a b)⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective (min_le_left a b) h)
      (fun i hi ↦ ⟨⟨i.1, Nat.lt_min.2 ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    have hkb : (Fin.castLE (min_le_left a b) k).1 < b :=
      lt_of_lt_of_le k.2 (min_le_right a b)
    rw [dite_eq_left hkb]
    simp only [Fin.val_castLE]
  · intro i _ hi
    have hnot : ¬ i.1 < b := by simpa using hi
    simp [hnot]

/-- **Eckart–Young–Mirsky optimality in the Frobenius norm**: among all matrices `Q` of rank at
most `l`, `fullSVDTrunc D l` minimizes `‖F - Q‖` in `Matrix.Norms.Frobenius`. -/
theorem eckartYoungMirsky_frobenius_opt {a b l : ℕ} {D : Matrix.FullSVD a b}
    {F Q : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (hQ : Q.rank ≤ l) :
    ‖F - fullSVDTrunc D l‖ ≤ ‖F - Q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_fullSVDTrunc_sq hD l]
  have hle := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le F hQ
  have hcard : min (Fintype.card (Fin b)) (Fintype.card (Fin a)) = min a b := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have heq :
      (∑ i : Fin (min a b), if l ≤ (i : ℕ) then D.s i ^ 2 else 0) =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (Fin b)) (Fintype.card (Fin a))) ↦ l ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin F).singularValues j) ^ 2 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j)
      (fun j hj ↦ by simpa [Finset.mem_filter] using hj)
      (fun _ _ _ _ h ↦ Fin.cast_injective hcard h)
      (fun i hi ↦ ⟨Fin.cast hcard.symm i, by simpa [Finset.mem_filter] using hi,
        by ext; rfl⟩)
      (fun j _ ↦ ?_)
    simp [hD.singularValues_eq (Fin.cast hcard j)]
  exact heq.trans_le hle

end FrobeniusNorm

section TruncatedSVDBridges

/-- Exact agreement between `fullSVDTrunc D l` and the functional-calculus tolerance truncation
`F.truncSvdTol tol` across any spectral gap separating singular indices `< l` from `≥ l`. -/
theorem fullSVDTrunc_eq_truncSvdTol_of_gap {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} {tol : ℝ}
    (hlo : ∀ i : Fin (min a b), (i : ℕ) < l → tol ≤ D.s i)
    (hhi : ∀ hl : l < min a b, D.s ⟨l, hl⟩ < tol) :
    fullSVDTrunc D l = F.truncSvdTol tol := by
  have hthin := hD.toOrderedThinSVD
  have hcomp := (Matrix.CompactSVD.isCompactSVD_iff D.toThin F).mp hthin.1
  have hF : F = D.toThin.U * Matrix.diagonal D.s * D.toThin.Vᴴ := by
    simpa only [Matrix.CompactSVD.eval_def, Matrix.FullSVD.toThin_s,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hcomp.2.2.2
  have hU : D.toThin.Uᴴ * D.toThin.U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hcomp.1
  have hV : D.toThin.Vᴴ * D.toThin.V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hcomp.2.1
  have htol := Matrix.truncSvdTol_eq_of_svd (𝕜 := ℝ) hF hU hV hcomp.2.2.1 tol
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial] at htol
  rw [fullSVDTrunc_eq_mul_diagonal_mul_transpose, htol]
  refine congrArg (fun M ↦ D.toThin.U * Matrix.diagonal M * D.toThin.Vᵀ) (funext fun i ↦ ?_)
  by_cases hi : (i : ℕ) < l
  · rw [ite_eq_left hi]
    by_cases hs : 0 < D.s i
    · have hcond : 0 < D.s i ∧ tol ≤ D.s i := ⟨hs, hlo i hi⟩
      exact (ite_eq_left hcond).symm
    · have h0 : D.s i = 0 := le_antisymm (not_lt.mp hs) (hcomp.2.2.1 i)
      simp [h0]
  · rw [ite_eq_right hi]
    have hl : l < min a b := lt_of_le_of_lt (not_lt.mp hi) i.isLt
    have hanti : D.s i ≤ D.s ⟨l, hl⟩ := hthin.2 (not_lt.mp hi)
    have hnot : ¬ (0 < D.s i ∧ tol ≤ D.s i) :=
      fun hc ↦ not_lt_of_ge (hc.2.trans hanti) (hhi hl)
    exact (ite_eq_right hnot).symm

/-- Spectral-gap bridge identifying `fullSVDTrunc D l` with `F.truncatedSVD l` whenever a
tolerance `tol` strictly separates the `l`-th singular value from all earlier singular values. -/
theorem fullSVDTrunc_eq_truncatedSVD_of_gap {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} {tol : ℝ}
    (hlo : ∀ i : ℕ, i < l → tol ≤ (Matrix.toEuclideanLin F).singularValues i)
    (hhi : (Matrix.toEuclideanLin F).singularValues l < tol) :
    fullSVDTrunc D l = F.truncatedSVD l := by
  have hlo' : ∀ i : Fin (min a b), (i : ℕ) < l → tol ≤ D.s i := by
    intro i hi
    rw [hD.singularValues_eq i]
    exact hlo i hi
  have hhi' : ∀ hl : l < min a b, D.s ⟨l, hl⟩ < tol := by
    intro hl
    simpa only [hD.singularValues_eq ⟨l, hl⟩, Fin.val_mk] using hhi
  exact (fullSVDTrunc_eq_truncSvdTol_of_gap hD hlo' hhi').trans
    (Matrix.truncSvdTol_eq_truncatedSVD F hlo hhi)

/-- Positive-index strict-gap bridge: whenever `0 < l < min a b` and `D.s l < D.s (l - 1)`,
`fullSVDTrunc D l = F.truncatedSVD l`. -/
theorem fullSVDTrunc_eq_truncatedSVD_of_strictGap {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} (hl0 : 0 < l)
    (hl : l < min a b)
    (hgap : D.s ⟨l, hl⟩ < D.s ⟨l - 1, lt_trans (Nat.sub_lt hl0 Nat.one_pos) hl⟩) :
    fullSVDTrunc D l = F.truncatedSVD l := by
  have hlt_prev : l - 1 < min a b := lt_trans (Nat.sub_lt hl0 Nat.one_pos) hl
  let idxPrev : Fin (min a b) := ⟨l - 1, hlt_prev⟩
  let tol : ℝ := (D.s idxPrev + D.s ⟨l, hl⟩) / 2
  have htol_lo : tol ≤ D.s idxPrev := by dsimp [tol]; linarith
  have htol_hi : D.s ⟨l, hl⟩ < tol := by dsimp [tol]; linarith
  have hanti : Antitone D.s := (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.2.1
  refine fullSVDTrunc_eq_truncatedSVD_of_gap hD (tol := tol) ?_ ?_
  · intro i hi
    have hlt : i < min a b := lt_trans hi hl
    have hle : (⟨i, hlt⟩ : Fin (min a b)) ≤ idxPrev := Nat.le_sub_one_of_lt hi
    have hDs : D.s idxPrev ≤ D.s ⟨i, hlt⟩ := hanti hle
    simpa only [hD.singularValues_eq ⟨i, hlt⟩, Fin.val_mk] using htol_lo.trans hDs
  · simpa only [hD.singularValues_eq ⟨l, hl⟩, Fin.val_mk] using htol_hi

end TruncatedSVDBridges

end ResidualNormsAndOptimality

/-! ### 3. Relative Error Formulas and Eq. (6) Counterexample -/

section RelativeErrors

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm relative error formula for rank-`l` truncation of a nonzero matrix `F`:
`‖fullSVDTrunc D l - F‖ / ‖F‖ = σ_l(F) / σ_0(F)` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_relError_fullSVDTrunc_eq {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (hF : F ≠ 0) (l : ℕ) :
    ‖fullSVDTrunc D l - F‖ / ‖F‖ =
      (Matrix.toEuclideanLin F).singularValues l / (Matrix.toEuclideanLin F).singularValues 0 := by
  have hnorm_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF
  have hnum : ‖fullSVDTrunc D l - F‖ = (Matrix.toEuclideanLin F).singularValues l := by
    rw [norm_sub_rev, l2_opNorm_sub_fullSVDTrunc_eq hD]
  have hden : ‖F‖ = (Matrix.toEuclideanLin F).singularValues 0 := by
    simpa only [fullSVDTrunc_zero, sub_zero] using l2_opNorm_sub_fullSVDTrunc_eq hD 0
  have hs0_pos : 0 < (Matrix.toEuclideanLin F).singularValues 0 := hden ▸ hnorm_pos
  rw [div_eq_div_iff hnorm_pos.ne' hs0_pos.ne', hnum, hden]

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm relative error formula in terms of `D.s` when `l < min a b`. -/
theorem l2_opNorm_relError_fullSVDTrunc_eq_of_lt {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (hF : F ≠ 0) {l : ℕ}
    (hl : l < min a b) :
    ‖fullSVDTrunc D l - F‖ / ‖F‖ =
      D.s ⟨l, hl⟩ / D.s ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le l) hl⟩ := by
  have h0 : 0 < min a b := Nat.lt_of_le_of_lt (Nat.zero_le l) hl
  have hl' : (Matrix.toEuclideanLin F).singularValues l = D.s ⟨l, hl⟩ := by
    simpa only [Fin.val_mk] using (hD.singularValues_eq ⟨l, hl⟩).symm
  have h0' : (Matrix.toEuclideanLin F).singularValues 0 = D.s ⟨0, h0⟩ := by
    simpa only [Fin.val_mk] using (hD.singularValues_eq ⟨0, h0⟩).symm
  rw [l2_opNorm_relError_fullSVDTrunc_eq hD hF l, hl', h0']

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius-norm relative error formula for rank-`l` truncation of a nonzero matrix `F`. -/
theorem frobenius_norm_relError_fullSVDTrunc_eq {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) (hF : F ≠ 0) (l : ℕ) :
    ‖fullSVDTrunc D l - F‖ / ‖F‖ =
      Real.sqrt (∑ i : Fin (min a b), if l ≤ (i : ℕ) then D.s i ^ 2 else 0) /
        Real.sqrt (∑ i : Fin (min a b), D.s i ^ 2) := by
  have hnorm_pos : 0 < ‖F‖ := norm_pos_iff.mpr hF
  have hnum : ‖fullSVDTrunc D l - F‖ =
      Real.sqrt (∑ i : Fin (min a b), if l ≤ (i : ℕ) then D.s i ^ 2 else 0) := by
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (F - fullSVDTrunc D l)),
      frobenius_norm_sub_fullSVDTrunc_sq hD l]
  have hden : ‖F‖ = Real.sqrt (∑ i : Fin (min a b), D.s i ^ 2) := by
    have h0 := frobenius_norm_sub_fullSVDTrunc_sq hD 0
    simp only [fullSVDTrunc_zero, sub_zero, Nat.zero_le, ↓reduceIte] at h0
    rw [← Real.sqrt_sq (norm_nonneg F), h0]
  have hsqrt_pos : 0 < Real.sqrt (∑ i : Fin (min a b), D.s i ^ 2) := hden ▸ hnorm_pos
  rw [div_eq_div_iff hnorm_pos.ne' hsqrt_pos.ne', hnum, hden]

private def rank2CounterexampleTile : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k ↦ if i = k then (3 : ℝ) else 1

private def rank2CounterexampleStack : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ rank2CounterexampleTile

private lemma rank2CounterexampleStack_pos (j : Fin 8) (i k : Fin 2) :
    0 < rank2CounterexampleStack j i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [rank2CounterexampleStack, rank2CounterexampleTile]

private lemma stackFlatFieldsFlat_rank2Counterexample_ne_zero :
    stackFlatFieldsFlat rank2CounterexampleStack ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (finProdFinEquiv ((0 : Fin 8), (0 : Fin 2)))) (0 : Fin 2)
  rw [stackFlatFieldsFlat_apply_finProdFinEquiv, Matrix.zero_apply] at h00
  norm_num [rank2CounterexampleStack, rank2CounterexampleTile] at h00

private lemma stackFlatFieldsFlat_rank2Counterexample_transpose_mul_self :
    (stackFlatFieldsFlat rank2CounterexampleStack)ᵀ *
        stackFlatFieldsFlat rank2CounterexampleStack =
      Matrix.of fun a b : Fin 2 ↦ if a = b then (80 : ℝ) else 48 := by
  ext a b
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, stackFlatFieldsFlat_apply_finProdFinEquiv]
  fin_cases a <;> fin_cases b <;>
    simp [rank2CounterexampleStack, rank2CounterexampleTile, Fin.sum_univ_two] <;> norm_num

private lemma rank2Counterexample_singularValues :
    (Matrix.toEuclideanLin (stackFlatFieldsFlat rank2CounterexampleStack)).singularValues 0 =
        8 * Real.sqrt 2 ∧
      (Matrix.toEuclideanLin (stackFlatFieldsFlat rank2CounterexampleStack)).singularValues 1 =
        4 * Real.sqrt 2 := by
  let F := stackFlatFieldsFlat rank2CounterexampleStack
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    if (k : ℕ) = 0 then WithLp.toLp 2 ![s2⁻¹, s2⁻¹] else WithLp.toLp 2 ![s2⁻¹, -s2⁻¹]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hsq_inv : s2⁻¹ * s2⁻¹ = 2⁻¹ := by rw [← sq, inv_pow, hs2_sq]
    have hhalves : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [v, hs2_sq, hsq_inv, hhalves]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hb_apply : ∀ k, b k = v k := fun k ↦ by simp [b, hb0]
  let μ : Fin 2 → ℝ := ![128, 32]
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp at hij <;> norm_num [μ]
  have heig : ∀ k : Fin 2,
      (LinearMap.adjoint (Matrix.toEuclideanLin F) ∘ₗ Matrix.toEuclideanLin F) (b k) =
        μ k • b k := by
    intro k
    rw [hb_apply, LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j
    dsimp [F]
    change ((stackFlatFieldsFlat rank2CounterexampleStack)ᵀ *ᵥ
        (stackFlatFieldsFlat rank2CounterexampleStack *ᵥ (v k).ofLp)) j = μ k * (v k).ofLp j
    rw [Matrix.mulVec_mulVec, stackFlatFieldsFlat_rank2Counterexample_transpose_mul_self]
    rcases k with ⟨k, hk⟩; rcases j with ⟨j, hj⟩
    interval_cases k <;> interval_cases j <;>
      simp [v, μ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hsq0 := (Matrix.toEuclideanLin F).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hμ_anti heig 0
  have hsq1 := (Matrix.toEuclideanLin F).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hμ_anti heig 1
  have h0_eq : (Matrix.toEuclideanLin F).singularValues 0 ^ 2 = (8 * s2) ^ 2 := by
    rw [Fin.val_zero] at hsq0
    rw [hsq0]
    simp [μ, s2, mul_pow, hs2_sq]
    norm_num
  have h1_eq : (Matrix.toEuclideanLin F).singularValues 1 ^ 2 = (4 * s2) ^ 2 := by
    rw [Fin.val_one] at hsq1
    rw [hsq1]
    simp [μ, s2, mul_pow, hs2_sq]
    norm_num
  refine ⟨?_, ?_⟩
  · exact (sq_eq_sq₀ ((Matrix.toEuclideanLin F).singularValues_nonneg 0)
      (by positivity)).mp h0_eq
  · exact (sq_eq_sq₀ ((Matrix.toEuclideanLin F).singularValues_nonneg 1)
      (by positivity)).mp h1_eq

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius-norm relative-error counterexample**: on the positive rank-2 flat-field stack
`s = 8, r = 2, m = 2` with repeated measurement `[[3, 1], [1, 3]]`, every full SVD `D` satisfies
`‖fullSVDTrunc D 1 - F‖_F / ‖F‖_F = (Real.sqrt 5)⁻¹ ≠ 1 / 2 = σ₁ / σ₀`. -/
theorem exists_eq_approxerror_frobenius_counterexample :
    ∃ F_meas : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j i k, 0 < F_meas j i k) ∧
      stackFlatFieldsFlat F_meas ≠ 0 ∧
      (∀ D : Matrix.FullSVD (8 * 2) 2,
        D.IsFullSVD (stackFlatFieldsFlat F_meas) →
        ‖fullSVDTrunc D 1 - stackFlatFieldsFlat F_meas‖ / ‖stackFlatFieldsFlat F_meas‖ =
            (Real.sqrt 5)⁻¹ ∧
          D.s ⟨1, by decide⟩ / D.s ⟨0, by decide⟩ = 1 / 2 ∧
          ‖fullSVDTrunc D 1 - stackFlatFieldsFlat F_meas‖ / ‖stackFlatFieldsFlat F_meas‖ ≠
            D.s ⟨1, by decide⟩ / D.s ⟨0, by decide⟩) := by
  refine ⟨rank2CounterexampleStack, rank2CounterexampleStack_pos,
    stackFlatFieldsFlat_rank2Counterexample_ne_zero, fun D hD ↦ ?_⟩
  have hs0_val := (hD.singularValues_eq ⟨0, by decide⟩).trans
    rank2Counterexample_singularValues.1
  have hs1_val := (hD.singularValues_eq ⟨1, by decide⟩).trans
    rank2Counterexample_singularValues.2
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hrel := frobenius_norm_relError_fullSVDTrunc_eq hD
    stackFlatFieldsFlat_rank2Counterexample_ne_zero 1
  let e2 : Fin (min (8 * 2) 2) ≃ Fin 2 := finCongr (by decide)
  have he0 : e2.symm 0 = ⟨0, by decide⟩ := rfl
  have he1 : e2.symm 1 = ⟨1, by decide⟩ := rfl
  have hnum_eq :
      Real.sqrt (∑ i : Fin (min (8 * 2) 2), if 1 ≤ (i : ℕ) then D.s i ^ 2 else 0) =
        4 * Real.sqrt 2 := by
    have hsum :
        (∑ i : Fin (min (8 * 2) 2), if 1 ≤ (i : ℕ) then D.s i ^ 2 else 0) =
          (4 * Real.sqrt 2) ^ 2 := by
      rw [← e2.symm.sum_comp, Fin.sum_univ_two, he0, he1, hs1_val]
      simp
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hden_eq :
      Real.sqrt (∑ i : Fin (min (8 * 2) 2), D.s i ^ 2) = Real.sqrt 5 * (4 * Real.sqrt 2) := by
    have hsum : (∑ i : Fin (min (8 * 2) 2), D.s i ^ 2) = 160 := by
      rw [← e2.symm.sum_comp, Fin.sum_univ_two, he0, he1, hs0_val, hs1_val, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum, show (160 : ℝ) = 5 * (4 * Real.sqrt 2) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hLHS :
      ‖fullSVDTrunc D 1 - stackFlatFieldsFlat rank2CounterexampleStack‖ /
          ‖stackFlatFieldsFlat rank2CounterexampleStack‖ =
        (Real.sqrt 5)⁻¹ := by
    rw [hrel, hnum_eq, hden_eq]
    field_simp [hs2_pos.ne', hs5_pos.ne']
  have hRHS : D.s ⟨1, by decide⟩ / D.s ⟨0, by decide⟩ = 1 / 2 := by
    rw [hs0_val, hs1_val]
    field_simp [hs2_pos.ne']
    ring
  have hne : (Real.sqrt 5)⁻¹ ≠ (1 / 2 : ℝ) := by
    intro h
    have h5 : Real.sqrt 5 = 2 := by
      have := congrArg Inv.inv h
      simpa using this
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h5
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; exact hne⟩

end RelativeErrors

/-! ### 4. Low-Rank Flat-Field Estimator, Contraction, Separable Recovery, and Bridges -/

section LowRankEstimator

/-- Low-rank spectral flat-field estimator computed from a supplied full SVD `D` of the stacked
flat-field matrix via Kronecker averaging `kronMeanMatrixFlat s r * fullSVDTrunc D l`. -/
def lowRankFlatFieldEstWith {s r m : ℕ} (D : Matrix.FullSVD (s * r) m) (l : ℕ) :
    Matrix (Fin r) (Fin m) ℝ :=
  kronMeanMatrixFlat s r * fullSVDTrunc D l

/-- Definitional expansion of `lowRankFlatFieldEstWith`. -/
theorem lowRankFlatFieldEstWith_def {s r m : ℕ} (D : Matrix.FullSVD (s * r) m) (l : ℕ) :
    lowRankFlatFieldEstWith D l = kronMeanMatrixFlat s r * fullSVDTrunc D l :=
  rfl

/-- Canonical rank-`l` low-rank flat-field estimator obtained by applying `lowRankFlatFieldEstWith`
to `Matrix.canonicalFullSVD (stackFlatFieldsFlat F)`. -/
noncomputable def lowRankFlatFieldEst {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ)
    (l : ℕ) : Matrix (Fin r) (Fin m) ℝ :=
  lowRankFlatFieldEstWith (Matrix.canonicalFullSVD (stackFlatFieldsFlat F)) l

/-- Definitional expansion of `lowRankFlatFieldEst`. -/
theorem lowRankFlatFieldEst_def {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (l : ℕ) :
    lowRankFlatFieldEst F l =
      lowRankFlatFieldEstWith (Matrix.canonicalFullSVD (stackFlatFieldsFlat F)) l :=
  rfl

/-- Rank-`0` truncation yields the zero flat-field estimate for `lowRankFlatFieldEstWith`. -/
@[simp, grind =]
theorem lowRankFlatFieldEstWith_zero {s r m : ℕ} (D : Matrix.FullSVD (s * r) m) :
    lowRankFlatFieldEstWith D 0 = 0 := by
  rw [lowRankFlatFieldEstWith_def, fullSVDTrunc_zero, Matrix.mul_zero]

/-- Rank-`0` truncation yields the zero flat-field estimate for `lowRankFlatFieldEst`. -/
@[simp, grind =]
theorem lowRankFlatFieldEst_zero {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    lowRankFlatFieldEst F 0 = 0 := by
  rw [lowRankFlatFieldEst_def, lowRankFlatFieldEstWith_zero]

/-- Matrix rank bound for `lowRankFlatFieldEstWith`. -/
theorem rank_lowRankFlatFieldEstWith_le {s r m : ℕ} (D : Matrix.FullSVD (s * r) m) (l : ℕ) :
    (lowRankFlatFieldEstWith D l).rank ≤ l := by
  rw [lowRankFlatFieldEstWith_def]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_fullSVDTrunc_le D l)

/-- Matrix rank bound for `lowRankFlatFieldEst`. -/
theorem rank_lowRankFlatFieldEst_le {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (l : ℕ) :
    (lowRankFlatFieldEst F l).rank ≤ l := by
  rw [lowRankFlatFieldEst_def]
  exact rank_lowRankFlatFieldEstWith_le _ l

/-- Without truncation (`min (s * r) m ≤ l`), `lowRankFlatFieldEstWith` equals `flatFieldMean`. -/
theorem lowRankFlatFieldEstWith_eq_flatFieldMean_of_le {s r m : ℕ}
    {D : Matrix.FullSVD (s * r) m} {F : Fin s → Matrix (Fin r) (Fin m) ℝ}
    (hD : D.IsFullSVD (stackFlatFieldsFlat F)) {l : ℕ} (hl : min (s * r) m ≤ l) :
    lowRankFlatFieldEstWith D l = flatFieldMean F := by
  have hF : stackFlatFieldsFlat F = D.eval :=
    (Matrix.FullSVD.isFullSVD_def D (stackFlatFieldsFlat F) |>.mp hD).2.2.2.2
  rw [lowRankFlatFieldEstWith_def, fullSVDTrunc_eq_eval_of_le D hl, ← hF,
    ← flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat]

/-- Without truncation (`min (s * r) m ≤ l`), `lowRankFlatFieldEst` equals `flatFieldMean`. -/
theorem lowRankFlatFieldEst_eq_flatFieldMean_of_le {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) {l : ℕ} (hl : min (s * r) m ≤ l) :
    lowRankFlatFieldEst F l = flatFieldMean F := by
  rw [lowRankFlatFieldEst_def]
  exact lowRankFlatFieldEstWith_eq_flatFieldMean_of_le
    (Matrix.isFullSVD_canonicalFullSVD (stackFlatFieldsFlat F)) hl

/-- When `s = 1`, `lowRankFlatFieldEstWith` reduces to row-reindexing `fullSVDTrunc D l`. -/
theorem lowRankFlatFieldEstWith_single {r m : ℕ} (D : Matrix.FullSVD (1 * r) m) (l : ℕ) :
    lowRankFlatFieldEstWith D l =
      (fullSVDTrunc D l).submatrix (Fin.cast (Nat.one_mul r).symm) id := by
  rw [lowRankFlatFieldEstWith_def, kronMeanMatrixFlat_single_mul]

/-- When `s = 1`, `lowRankFlatFieldEst` reduces to row-reindexing the rank-`l` truncated SVD of
the single flat-field matrix. -/
theorem lowRankFlatFieldEst_single {r m : ℕ} (F : Fin 1 → Matrix (Fin r) (Fin m) ℝ) (l : ℕ) :
    lowRankFlatFieldEst F l =
      (fullSVDTrunc (Matrix.canonicalFullSVD (stackFlatFieldsFlat F)) l).submatrix
        (Fin.cast (Nat.one_mul r).symm) id := by
  rw [lowRankFlatFieldEst_def, lowRankFlatFieldEstWith_single]

section EstimatorContraction

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm contraction bound between `lowRankFlatFieldEstWith D l` and
`flatFieldMean F`. -/
theorem l2_opNorm_lowRankFlatFieldEstWith_sub_flatFieldMean_le {s r m : ℕ}
    {D : Matrix.FullSVD (s * r) m} {F : Fin s → Matrix (Fin r) (Fin m) ℝ}
    (hD : D.IsFullSVD (stackFlatFieldsFlat F)) (l : ℕ) :
    ‖lowRankFlatFieldEstWith D l - flatFieldMean F‖ ≤
      (Real.sqrt s)⁻¹ * (Matrix.toEuclideanLin (stackFlatFieldsFlat F)).singularValues l := by
  rw [lowRankFlatFieldEstWith_def, flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat,
    ← Matrix.mul_sub]
  refine (l2_opNorm_kronMeanMatrixFlat_mul_le s r m _).trans ?_
  rw [norm_sub_rev, l2_opNorm_sub_fullSVDTrunc_eq hD]

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm contraction bound in terms of `D.s` when `l < min (s * r) m`. -/
theorem l2_opNorm_lowRankFlatFieldEstWith_sub_flatFieldMean_le_of_lt {s r m : ℕ}
    {D : Matrix.FullSVD (s * r) m} {F : Fin s → Matrix (Fin r) (Fin m) ℝ}
    (hD : D.IsFullSVD (stackFlatFieldsFlat F)) {l : ℕ} (hl : l < min (s * r) m) :
    ‖lowRankFlatFieldEstWith D l - flatFieldMean F‖ ≤ (Real.sqrt s)⁻¹ * D.s ⟨l, hl⟩ := by
  have hl' : (Matrix.toEuclideanLin (stackFlatFieldsFlat F)).singularValues l = D.s ⟨l, hl⟩ := by
    simpa only [Fin.val_mk] using (hD.singularValues_eq ⟨l, hl⟩).symm
  rw [← hl']
  exact l2_opNorm_lowRankFlatFieldEstWith_sub_flatFieldMean_le hD l

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator-norm contraction bound between `lowRankFlatFieldEst F l` and
`flatFieldMean F`. -/
theorem l2_opNorm_lowRankFlatFieldEst_sub_flatFieldMean_le {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (l : ℕ) :
    ‖lowRankFlatFieldEst F l - flatFieldMean F‖ ≤
      (Real.sqrt s)⁻¹ * (Matrix.toEuclideanLin (stackFlatFieldsFlat F)).singularValues l :=
  l2_opNorm_lowRankFlatFieldEstWith_sub_flatFieldMean_le
    (Matrix.isFullSVD_canonicalFullSVD (stackFlatFieldsFlat F)) l

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm contraction bound between `lowRankFlatFieldEstWith D l` and
`flatFieldMean F`. -/
theorem frobenius_norm_lowRankFlatFieldEstWith_sub_flatFieldMean_le {s r m : ℕ}
    {D : Matrix.FullSVD (s * r) m} {F : Fin s → Matrix (Fin r) (Fin m) ℝ}
    (hD : D.IsFullSVD (stackFlatFieldsFlat F)) (l : ℕ) :
    ‖lowRankFlatFieldEstWith D l - flatFieldMean F‖ ≤
      (Real.sqrt s)⁻¹ *
        Real.sqrt (∑ i : Fin (min (s * r) m), if l ≤ (i : ℕ) then D.s i ^ 2 else 0) := by
  rw [lowRankFlatFieldEstWith_def, flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat,
    ← Matrix.mul_sub]
  refine (frobenius_norm_kronMeanMatrixFlat_mul_le s r m _).trans ?_
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (stackFlatFieldsFlat F - fullSVDTrunc D l)),
    frobenius_norm_sub_fullSVDTrunc_sq hD l]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm contraction bound between `lowRankFlatFieldEst F l` and `flatFieldMean F`. -/
theorem frobenius_norm_lowRankFlatFieldEst_sub_flatFieldMean_le {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (l : ℕ) :
    ‖lowRankFlatFieldEst F l - flatFieldMean F‖ ≤
      (Real.sqrt s)⁻¹ *
        Real.sqrt (∑ i : Fin (min (s * r) m),
          if l ≤ (i : ℕ) then
            (Matrix.toEuclideanLin (stackFlatFieldsFlat F)).singularValues i ^ 2
          else 0) := by
  have hD := Matrix.isFullSVD_canonicalFullSVD (stackFlatFieldsFlat F)
  have hle := frobenius_norm_lowRankFlatFieldEstWith_sub_flatFieldMean_le hD l
  have hsum :
      (∑ i : Fin (min (s * r) m),
          if l ≤ (i : ℕ) then (Matrix.canonicalFullSVD (stackFlatFieldsFlat F)).s i ^ 2 else 0) =
        ∑ i : Fin (min (s * r) m),
          if l ≤ (i : ℕ) then
            (Matrix.toEuclideanLin (stackFlatFieldsFlat F)).singularValues i ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hD.singularValues_eq i]
  rw [lowRankFlatFieldEst_def, ← hsum]
  exact hle

end EstimatorContraction

private lemma fullSVDTrunc_eq_of_rank_le {a b : ℕ} {D : Matrix.FullSVD a b}
    {F : Matrix (Fin a) (Fin b) ℝ} (hD : D.IsFullSVD F) {l : ℕ} (hl : F.rank ≤ l) :
    fullSVDTrunc D l = F := by
  rcases le_or_gt (min a b) l with hle | hlt
  · have hF : F = D.eval := (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.2.2
    rw [fullSVDTrunc_eq_eval_of_le D hle, hF]
  · have hs_nonneg : 0 ≤ D.s ⟨l, hlt⟩ :=
      (Matrix.FullSVD.isFullSVD_def D F |>.mp hD).2.2.1 ⟨l, hlt⟩
    have hnot : ¬ 0 < D.s ⟨l, hlt⟩ := by
      rw [← Matrix.FullSVD.toThin_s D,
        hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨l, hlt⟩]
      exact not_lt.mpr hl
    have hs0 : D.s ⟨l, hlt⟩ = 0 := le_antisymm (not_lt.mp hnot) hs_nonneg
    open scoped Matrix.Norms.L2Operator in
    have hnorm : ‖F - fullSVDTrunc D l‖ = 0 := by
      rw [l2_opNorm_sub_fullSVDTrunc_eq_of_lt hD hlt, hs0]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- **Rank-1 separable recovery**: if the measured flat-fields have rank-1 separable form
`F j i k = w j * (g i * c k)`, then `stackFlatFieldsFlat F` has rank at most `1`,
`lowRankFlatFieldEst F 1 = flatFieldMean F`, and when `∀ j, w j = 1` with `0 < s`,
`lowRankFlatFieldEst F 1 i k = g i * c k`. -/
theorem lowRankFlatFieldEst_rankOne_separable {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (w : Fin s → ℝ) (g : Fin r → ℝ) (c : Fin m → ℝ)
    (hF : ∀ j i k, F j i k = w j * (g i * c k)) :
    (stackFlatFieldsFlat F).rank ≤ 1 ∧
      lowRankFlatFieldEst F 1 = flatFieldMean F ∧
      ((∀ j, w j = 1) → 0 < s → ∀ i k, lowRankFlatFieldEst F 1 i k = g i * c k) := by
  have houter :
      stackFlatFieldsFlat F = Matrix.vecMulVec (fun p ↦ w p.divNat * g p.modNat) c := by
    ext p k
    rw [stackFlatFieldsFlat_apply, Matrix.vecMulVec_apply, hF, mul_assoc]
  have hrank : (stackFlatFieldsFlat F).rank ≤ 1 := by
    rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  have hest : lowRankFlatFieldEst F 1 = flatFieldMean F := by
    rw [lowRankFlatFieldEst_def, lowRankFlatFieldEstWith_def,
      fullSVDTrunc_eq_of_rank_le (Matrix.isFullSVD_canonicalFullSVD _) hrank,
      ← flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat]
  refine ⟨hrank, hest, fun hw hs i k ↦ ?_⟩
  have hconst : ∀ j, F j = Matrix.of fun i' k' ↦ g i' * c k' := by
    intro j
    ext i' k'
    rw [hF j i' k', hw j, one_mul, Matrix.of_apply]
  rw [hest, flatFieldMean_const hs hconst, Matrix.of_apply]

/-- Sinogram log-perturbation bridge connecting `lowRankFlatFieldEst F 1` at energy channel `k`
to `discreteForwardModel` from `ForwardModel`. -/
theorem neg_log_div_discreteForwardModel_lowRank {s r m p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (F : Fin s → Matrix (Fin r) (Fin m) ℝ)
    (Z : Fin r → ℝ) (X : Fin n → ℝ) (k : Fin m) (j : Fin p) (i : Fin r)
    (hZ : 0 < Z i) (hZhat : 0 < lowRankFlatFieldEst F 1 i k) :
    -Real.log (discreteForwardModel A Z X (j, i) / lowRankFlatFieldEst F 1 i k) =
      (A *ᵥ X) (j, i) + Real.log (lowRankFlatFieldEst F 1 i k / Z i) :=
  neg_log_div_discreteForwardModel_perturbed A Z
    (fun idx ↦ lowRankFlatFieldEst F 1 idx k) X j i hZ hZhat

/-- Exact artifact-free log-sinogram inversion when the measured flat-fields are positive and
rank-1 separable (`F j i k = g i * c k` with `Z i = g i * c k`). -/
theorem neg_log_div_discreteForwardModel_lowRank_separable {s r m p n : ℕ}
    (hs : 0 < s) (A : Matrix (Fin p × Fin r) (Fin n) ℝ)
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (g : Fin r → ℝ) (c : Fin m → ℝ)
    (Z : Fin r → ℝ) (X : Fin n → ℝ) (k : Fin m) (j : Fin p) (i : Fin r)
    (hF : ∀ j' i' k', F j' i' k' = g i' * c k') (hZ : Z i = g i * c k) (hZpos : 0 < Z i) :
    -Real.log (discreteForwardModel A Z X (j, i) / lowRankFlatFieldEst F 1 i k) =
      (A *ᵥ X) (j, i) := by
  have hrec := (lowRankFlatFieldEst_rankOne_separable F (fun _ ↦ 1) g c
    (fun j' i' k' ↦ by simpa only [one_mul] using hF j' i' k')).2.2 (fun _ ↦ rfl) hs i k
  have hZhat : 0 < lowRankFlatFieldEst F 1 i k := by rw [hrec, ← hZ]; exact hZpos
  rw [neg_log_div_discreteForwardModel_lowRank A F Z X k j i hZpos hZhat, hrec, ← hZ,
    div_self hZpos.ne', Real.log_one, add_zero]

end LowRankEstimator

/-! ### 5. Positive Intended-Domain Witnesses (`s = 8`, `s = 1`, and Denoising Separation) -/

section Witness

private lemma rank2Stack_reference_svd :
    let F := stackFlatFieldsFlat rank2CounterexampleStack
    let u₀ : Fin (8 * 2) → ℝ := fun _ ↦ (4 : ℝ)⁻¹
    let u₁ : Fin (8 * 2) → ℝ := fun p ↦ if p.modNat = 0 then (4 : ℝ)⁻¹ else -(4 : ℝ)⁻¹
    let Uref : Matrix (Fin (8 * 2)) (Fin (min (8 * 2) 2)) ℝ :=
      Matrix.of fun p q ↦ if (q : ℕ) = 0 then u₀ p else u₁ p
    let sref : Fin (min (8 * 2) 2) → ℝ :=
      fun q ↦ if (q : ℕ) = 0 then 8 * Real.sqrt 2 else 4 * Real.sqrt 2
    let Vref : Matrix (Fin 2) (Fin (min (8 * 2) 2)) ℝ :=
      Matrix.of fun k q ↦
        if (q : ℕ) = 0 then (Real.sqrt 2)⁻¹
        else if k = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
    let Dref : Matrix.CompactSVD (8 * 2) 2 (min (8 * 2) 2) := ⟨Uref, sref, Vref⟩
    Dref.IsOrderedThinSVD F ∧ StrictAnti Dref.s := by
  intro F u₀ u₁ Uref sref Vref Dref
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmod_eq : ∀ (j : Fin 8) (i : Fin 2), (finProdFinEquiv (j, i)).modNat = i := by
    intro j i
    ext
    have hi : (i : ℕ) < 2 := i.isLt
    simp only [Fin.modNat, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    omega
  let e2 : Fin (min (8 * 2) 2) ≃ Fin 2 := finCongr (by decide)
  have he0 : e2.symm 0 = ⟨0, by decide⟩ := rfl
  have he1 : e2.symm 1 = ⟨1, by decide⟩ := rfl
  have hU_ortho : Uref.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext q₁ q₂
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp_rw [Matrix.transpose_apply]
    rcases q₁ with ⟨q₁, hq₁⟩; have hq₁' : q₁ < 2 := hq₁
    rcases q₂ with ⟨q₂, hq₂⟩; have hq₂' : q₂ < 2 := hq₂
    interval_cases q₁ <;> interval_cases q₂
    · simp only [Uref, u₀, Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq]
      norm_num [Fin.sum_univ_two, Fin.sum_univ_eight]
    · simp only [Uref, u₀, u₁, Matrix.of_apply, ↓reduceIte, one_ne_zero]
      simp_rw [hmod_eq]
      norm_num [Fin.sum_univ_two, Fin.sum_univ_eight]
    · simp only [Uref, u₀, u₁, Matrix.of_apply, ↓reduceIte, one_ne_zero]
      simp_rw [hmod_eq]
      norm_num [Fin.sum_univ_two, Fin.sum_univ_eight]
    · simp only [Uref, u₁, Matrix.of_apply, one_ne_zero, ↓reduceIte, Matrix.one_apply_eq]
      simp_rw [hmod_eq]
      norm_num [Fin.sum_univ_two, Fin.sum_univ_eight]
  have hV_ortho : Vref.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext q₁ q₂
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hsq_inv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by rw [← sq, inv_pow, hs2_sq]
    have hhalves : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
    rcases q₁ with ⟨q₁, hq₁⟩; have hq₁' : q₁ < 2 := hq₁
    rcases q₂ with ⟨q₂, hq₂⟩; have hq₂' : q₂ < 2 := hq₂
    interval_cases q₁ <;> interval_cases q₂ <;> simp [Vref, hsq_inv, hhalves]
  have hs_nonneg : ∀ q, 0 ≤ sref q := fun q ↦ by
    rcases q with ⟨q, hq⟩; have hq' : q < 2 := hq
    interval_cases q <;> dsimp [sref] <;> positivity
  have hs_strict : StrictAnti sref := fun q₁ q₂ hq ↦ by
    rcases q₁ with ⟨q₁, hq₁⟩; have hq₁' : q₁ < 2 := hq₁
    rcases q₂ with ⟨q₂, hq₂⟩; have hq₂' : q₂ < 2 := hq₂
    interval_cases q₁ <;> interval_cases q₂ <;> simp at hq
    simp only [sref, ↓reduceIte, one_ne_zero]
    linarith [hs2_pos]
  have hFeq : F = Dref.eval := by
    ext p k
    rw [Matrix.CompactSVD.eval_apply]
    have hsum :
        (∑ q : Fin (min (8 * 2) 2), Dref.U p q * Dref.s q * Dref.V k q) =
          u₀ p * (8 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ +
            u₁ p * (4 * Real.sqrt 2) * (if k = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹) := by
      rw [← e2.symm.sum_comp, Fin.sum_univ_two, he0, he1]
      simp [Dref, Uref, sref, Vref]
    rw [hsum]
    have hp_val : F p k = rank2CounterexampleTile p.modNat k :=
      stackFlatFieldsFlat_apply rank2CounterexampleStack p k
    rw [hp_val]
    by_cases hm : p.modNat = 0
    · rcases k with ⟨k, hk⟩
      interval_cases k <;>
        simp [rank2CounterexampleTile, u₀, u₁, hm, mul_assoc] <;> norm_num
    · have hm1 : p.modNat = 1 := Fin.ext (by
        have hlt : p.modNat.1 < 2 := p.modNat.isLt
        have hne : p.modNat.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
        omega)
      rcases k with ⟨k, hk⟩
      interval_cases k <;>
        simp [rank2CounterexampleTile, u₀, u₁, hm1, mul_assoc] <;> norm_num
  exact ⟨⟨⟨hU_ortho, hV_ortho, hs_nonneg, hFeq⟩, hs_strict.antitone⟩, hs_strict⟩

private lemma lowRankFlatFieldEst_rank2Stack_eq_two :
    lowRankFlatFieldEst rank2CounterexampleStack 1 = Matrix.of fun _ _ ↦ (2 : ℝ) := by
  let F := stackFlatFieldsFlat rank2CounterexampleStack
  let u₀ : Fin (8 * 2) → ℝ := fun _ ↦ (4 : ℝ)⁻¹
  let u₁ : Fin (8 * 2) → ℝ := fun p ↦ if p.modNat = 0 then (4 : ℝ)⁻¹ else -(4 : ℝ)⁻¹
  let Uref : Matrix (Fin (8 * 2)) (Fin (min (8 * 2) 2)) ℝ :=
    Matrix.of fun p q ↦ if (q : ℕ) = 0 then u₀ p else u₁ p
  let sref : Fin (min (8 * 2) 2) → ℝ :=
    fun q ↦ if (q : ℕ) = 0 then 8 * Real.sqrt 2 else 4 * Real.sqrt 2
  let Vref : Matrix (Fin 2) (Fin (min (8 * 2) 2)) ℝ :=
    Matrix.of fun k q ↦
      if (q : ℕ) = 0 then (Real.sqrt 2)⁻¹
      else if k = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
  let Dref : Matrix.CompactSVD (8 * 2) 2 (min (8 * 2) 2) := ⟨Uref, sref, Vref⟩
  have hDref : Dref.IsOrderedThinSVD F := rank2Stack_reference_svd.1
  have hstrict : StrictAnti Dref.s := rank2Stack_reference_svd.2
  let D := Matrix.canonicalFullSVD F
  have hD : D.IsFullSVD F := Matrix.isFullSVD_canonicalFullSVD F
  have hDthin : D.toThin.IsOrderedThinSVD F := hD.toOrderedThinSVD
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hvec := hDref.vecMulVec_col_eq_of_strictAnti hDthin hstrict ⟨0, by decide⟩
    (by dsimp [Dref, sref]; positivity)
  have hs0 : D.s ⟨0, by decide⟩ = 8 * Real.sqrt 2 := by
    rw [← Matrix.FullSVD.toThin_s D, hDthin.singularValues_unique hDref]
    simp [Dref, sref]
  let e2 : Fin (min (8 * 2) 2) ≃ Fin 2 := finCongr (by decide)
  have he0 : e2.symm 0 = ⟨0, by decide⟩ := rfl
  have he1 : e2.symm 1 = ⟨1, by decide⟩ := rfl
  have htrunc : fullSVDTrunc D 1 = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext p k
    rw [fullSVDTrunc_apply, ← e2.symm.sum_comp, Fin.sum_univ_two, he0, he1]
    simp only [Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero, Matrix.of_apply]
    have hcol :
        D.U p (Fin.castLE (min_le_left (8 * 2) 2) ⟨0, by decide⟩) *
            D.V k (Fin.castLE (min_le_right (8 * 2) 2) ⟨0, by decide⟩) =
          Uref p ⟨0, by decide⟩ * Vref k ⟨0, by decide⟩ := by
      have huv := congrFun (congrFun hvec p) k
      simpa only [Matrix.vecMulVec_apply, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_V,
        Matrix.submatrix_apply, id_eq, Dref] using huv
    rw [mul_assoc, hcol, hs0]
    simp only [Uref, Vref, u₀, Matrix.of_apply, ↓reduceIte]
    have hdiv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2_pos.ne'
    linear_combination 2 * hdiv
  rw [lowRankFlatFieldEst_def, lowRankFlatFieldEstWith_def, htrunc]
  ext i k
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [kronMeanMatrixFlat_apply_finProdFinEquiv, Matrix.of_apply]
  fin_cases i <;> simp [ite_mul, zero_mul]

/-- **Positive intended-domain witness (`s = 8` and `s = 1`, `r = 2`, `m = 2`)**:
1. Exact rank-1 separable recovery for both `s = 8` (`F_sep`) and `s = 1` (`F_one`) with positive
   distinct detector and channel factors `g = ![2, 4]`, `c = ![1, 3]`.
2. Strict rank-1 denoising separation on the positive rank-2 flat-field stack
   `F_meas j = [[3, 1], [1, 3]]` (`s = 8`): `lowRankFlatFieldEst F_meas 1` has all strictly
   positive entries `2`, differs from `flatFieldMean F_meas = [[3, 1], [1, 3]]`, and achieves
   strict rank reduction `1 < 2`. -/
theorem exists_lowRankFlatFieldEst_witness :
    ∃ (g c : Fin 2 → ℝ)
      (F_sep F_meas : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ)
      (F_one : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, 0 < g i) ∧ (∀ k, 0 < c k) ∧
      (∀ j i k, 0 < F_sep j i k) ∧
      (∀ j i k, 0 < F_one j i k) ∧
      (stackFlatFieldsFlat F_sep).rank = 1 ∧
      lowRankFlatFieldEst F_sep 1 = flatFieldMean F_sep ∧
      (∀ i k, lowRankFlatFieldEst F_sep 1 i k = g i * c k) ∧
      lowRankFlatFieldEst F_one 1 = flatFieldMean F_one ∧
      (∀ i k, lowRankFlatFieldEst F_one 1 i k = g i * c k) ∧
      (∀ j i k, 0 < F_meas j i k) ∧
      (stackFlatFieldsFlat F_meas).rank = 2 ∧
      flatFieldMean F_meas = Matrix.of (fun i k ↦ if i = k then (3 : ℝ) else 1) ∧
      lowRankFlatFieldEst F_meas 1 = Matrix.of (fun _ _ ↦ (2 : ℝ)) ∧
      (∀ i k, 0 < lowRankFlatFieldEst F_meas 1 i k) ∧
      lowRankFlatFieldEst F_meas 1 ≠ flatFieldMean F_meas ∧
      (lowRankFlatFieldEst F_meas 1).rank = 1 ∧
      (lowRankFlatFieldEst F_meas 1).rank < (stackFlatFieldsFlat F_meas).rank := by
  let g : Fin 2 → ℝ := ![2, 4]
  let c : Fin 2 → ℝ := ![1, 3]
  let F_sep : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i k ↦ g i * c k
  let F_one : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun i k ↦ g i * c k
  let F_meas : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ := rank2CounterexampleStack
  have hg_pos : ∀ i, 0 < g i := fun i ↦ by fin_cases i <;> norm_num [g]
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hsep_pos : ∀ j i k, 0 < F_sep j i k := fun _ i k ↦ mul_pos (hg_pos i) (hc_pos k)
  have hone_pos : ∀ j i k, 0 < F_one j i k := fun _ i k ↦ mul_pos (hg_pos i) (hc_pos k)
  have hrec8 := lowRankFlatFieldEst_rankOne_separable F_sep (fun _ ↦ 1) g c
    (fun _ i k ↦ by simp [F_sep])
  have hrec1 := lowRankFlatFieldEst_rankOne_separable F_one (fun _ ↦ 1) g c
    (fun _ i k ↦ by simp [F_one])
  have hsep_rank_ge : 1 ≤ (stackFlatFieldsFlat F_sep).rank := by
    by_contra hlt
    have hr0 : (stackFlatFieldsFlat F_sep).rank = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hbot : LinearMap.range (stackFlatFieldsFlat F_sep).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hcol : (stackFlatFieldsFlat F_sep).mulVecLin (Pi.single 0 1) = 0 :=
      (Submodule.mem_bot ℝ).mp
        (hbot ▸ LinearMap.mem_range_self (stackFlatFieldsFlat F_sep).mulVecLin (Pi.single 0 1))
    have h00 : stackFlatFieldsFlat F_sep (finProdFinEquiv ((0 : Fin 8), (0 : Fin 2))) 0 = 0 := by
      have := congrFun hcol (finProdFinEquiv ((0 : Fin 8), (0 : Fin 2)))
      simpa [Matrix.mulVec_single] using this
    rw [stackFlatFieldsFlat_apply_finProdFinEquiv] at h00
    exact (hsep_pos 0 0 0).ne' h00
  have hsep_rank : (stackFlatFieldsFlat F_sep).rank = 1 := le_antisymm hrec8.1 hsep_rank_ge
  have hmeas_rank : (stackFlatFieldsFlat F_meas).rank = 2 := by
    have hD := rank2Stack_reference_svd.1
    have hcard := hD.card_pos_eq_rank
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hfilt :
        (Finset.univ.filter fun q : Fin (min (8 * 2) 2) ↦
            0 < (if (q : ℕ) = 0 then 8 * Real.sqrt 2 else 4 * Real.sqrt 2)) = Finset.univ := by
      ext q
      rcases q with ⟨q, hq⟩; have hq' : q < 2 := hq
      interval_cases q <;> simp
    change _ = (stackFlatFieldsFlat F_meas).rank at hcard
    rw [← hcard]
    simp [hfilt]
  have hmean_meas : flatFieldMean F_meas = rank2CounterexampleTile :=
    flatFieldMean_const (by decide) fun _ ↦ rfl
  have hest_meas : lowRankFlatFieldEst F_meas 1 = Matrix.of fun _ _ ↦ (2 : ℝ) :=
    lowRankFlatFieldEst_rank2Stack_eq_two
  have hest_pos : ∀ i k, 0 < lowRankFlatFieldEst F_meas 1 i k := fun i k ↦ by
    rw [hest_meas, Matrix.of_apply]
    norm_num
  have hest_ne : lowRankFlatFieldEst F_meas 1 ≠ flatFieldMean F_meas := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hest_meas, hmean_meas] at h00
    norm_num [rank2CounterexampleTile] at h00
  have hest_rank_le : (lowRankFlatFieldEst F_meas 1).rank ≤ 1 :=
    rank_lowRankFlatFieldEst_le F_meas 1
  have hest_rank_ge : 1 ≤ (lowRankFlatFieldEst F_meas 1).rank := by
    by_contra hlt
    have hr0 : (lowRankFlatFieldEst F_meas 1).rank = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hbot : LinearMap.range (lowRankFlatFieldEst F_meas 1).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have hcol : (lowRankFlatFieldEst F_meas 1).mulVecLin (Pi.single 0 1) = 0 :=
      (Submodule.mem_bot ℝ).mp
        (hbot ▸ LinearMap.mem_range_self (lowRankFlatFieldEst F_meas 1).mulVecLin (Pi.single 0 1))
    have h00 : lowRankFlatFieldEst F_meas 1 0 0 = 0 := by
      have := congrFun hcol 0
      simpa [Matrix.mulVec_single] using this
    exact (hest_pos 0 0).ne' h00
  have hest_rank : (lowRankFlatFieldEst F_meas 1).rank = 1 :=
    le_antisymm hest_rank_le hest_rank_ge
  have hrank_lt : (lowRankFlatFieldEst F_meas 1).rank < (stackFlatFieldsFlat F_meas).rank := by
    rw [hest_rank, hmeas_rank]
    decide
  exact ⟨g, c, F_sep, F_meas, F_one, hg_pos, hc_pos, hsep_pos, hone_pos, hsep_rank, hrec8.2.1,
    hrec8.2.2 (fun _ ↦ rfl) (by decide), hrec1.2.1, hrec1.2.2 (fun _ ↦ rfl) (by decide),
    rank2CounterexampleStack_pos, hmeas_rank, hmean_meas, hest_meas, hest_pos, hest_ne,
    hest_rank, hrank_lt⟩

end Witness

end Papers.arxiv_2203_01637

end
