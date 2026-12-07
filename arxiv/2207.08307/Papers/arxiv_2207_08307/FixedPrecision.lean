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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_08307.TubalDecompositions

/-!
# Randomized Fixed-Precision Tubal Tensor Approximation, Error Recurrences, and Benchmarks

Blocked matrix `randQB` equivalence, Pythagorean residual identities for partially orthogonal tubal
projections, subspace-aware thin tubal QR orthogonalization and power-iterated randomized
fixed-precision block updates, horizontal-slice rank selection with two-stage t-SVD recovery,
compression ratios, synthetic decay and Hilbert-type benchmark tensors, and genuine multidimensional
witnesses, formalized under standard Lean axioms.

## Main declarations

* **Matrix blocked `randQB` equivalence**: `concatMatrixCols`, `concatMatrixRows`,
  `matrixRandQBResidual`, `transpose_mul_matrixRandQBResidual_eq`, `matrixRandQBResidual_eq_sub`,
  `isUnitaryCols_concatMatrixCols`, `frobenius_norm_sub_concatMatrixCols_mul_sq`,
  `range_concatMatrixCols_eq_range_mul_concatMatrixCols`.
* **Pythagorean tubal residual formula and dimension obstructions**:
  `tubalFrobNorm_sub_tProd_proj_sq`, `tubalFrobNorm_sub_tProd_proj_sq_of_eq`,
  `tubalFrobNorm_tProd_transposeTensor_le`, `tProd_proj_eq_self_of_isOrthogonalTensor`,
  `tubalFrobNorm_sub_tProd_proj_sq_of_isOrthogonalTensor`,
  `not_tProd_transposeTensor_eq_idTensor_of_lt`, `not_exists_twoSided_orthogonal_rect`,
  `exists_strict_tubal_residual_witness_3x2x3`.
* **Thin tubal QR, Algorithm 4 iteration, and block error recurrence**:
  `algOrth`, `isPartiallyOrthogonalTensor_algOrth`, `exists_algOrth_rFactor`,
  `algOrthCompl`, `isPartiallyOrthogonalTensor_algOrthCompl`,
  `tProd_transposeTensor_algOrthCompl_eq_zero`, `exists_algOrthCompl_rFactor`,
  `tProd_transposeTensor_eq_zero_of_fullRank`, `algPowerIter`, `AlgRRState`, `algRRInit`,
  `algRRStep`, `algRRIterate`, `algRR_residual_recurrence_of_orthogonalBlocks`,
  `algRRIterate_residual_recurrence`, `algRRIterate_E_succ`,
  `not_algRR_residual_recurrence_of_lt_mul`.
* **Precise tubal rank selection and two-stage t-SVD recovery**: `takeMode1`, `takeMode2`,
  `isPartiallyOrthogonalTensor_takeMode2`, `takeMode1_tProd_transposeTensor`,
  `isPartiallyOrthogonalTensor_concatMode2_takeMode2`, `tubalFrobNorm_sub_tProd_rankSel_sq`,
  `preciseTubalRankJ`, `preciseTubalRank_spec`, `exists_isCompactTSVD_of_fixedPrecision`.
* **Complexity ratios, synthetic benchmarks, and intended-domain witness**:
  `compressionRatio`, `randomized_sketch_cost_lt_deterministic`, `fastPolyDecayMiddleTensor`,
  `fastExpDecayMiddleTensor`, `noisySyntheticTensor`, `hilbertTubalTensor`,
  `sqrtHilbertTubalTensor`, `fixedPrecision_intended_domain_witness_4x3x3`.

## Source correspondence

* `main.tex` (`arXiv:2207.08307v11`):
  * Section III (`\label{ProApp}`, lines 404–468, Eqs. `\label{Err_1}`, Algorithm 3
    `\label{ALgRRM}`): `matrixRandQBResidual`, `frobenius_norm_sub_concatMatrixCols_mul_sq`,
    `range_concatMatrixCols_eq_range_mul_concatMatrixCols`,
    `exists_isCompactTSVD_of_fixedPrecision`.
  * Section III, Theorem 2 (`\label{ThmRU}`, lines 529–544): `tubalFrobNorm_sub_tProd_proj_sq`,
    `tubalFrobNorm_sub_tProd_proj_sq_of_eq`, `tProd_proj_eq_self_of_isOrthogonalTensor`.
  * Section III, Algorithm 4 (`\label{ALgRR}`, lines 471–502) and Theorem 3 (`\label{THM1}`,
    lines 549–570): `algOrth`, `algOrthCompl`, `algPowerIter`, `algRRStep`, `algRRIterate`,
    `algRR_residual_recurrence_of_orthogonalBlocks`, `algRRIterate_residual_recurrence`,
    `algRRIterate_E_succ`.
  * Section III, Algorithm 5 (`\label{Rank_sel}`, lines 506–524, 572–574): `takeMode1`,
    `takeMode2`, `tubalFrobNorm_sub_tProd_rankSel_sq`, `preciseTubalRankJ`,
    `preciseTubalRank_spec`.
  * Section IV (lines 613–618) and Section V (`\label{Sec:Sim}`, Examples `\label{Ex1}` and
    `\label{Exa_2}`, lines 659–760): `compressionRatio`, `fastPolyDecayMiddleTensor`,
    `fastExpDecayMiddleTensor`, `noisySyntheticTensor`, `hilbertTubalTensor`,
    `sqrtHilbertTubalTensor`, `fixedPrecision_intended_domain_witness_4x3x3`.

## Formalization Notes

* In Section III, Theorem 2 (`\label{ThmRU}`, line 530), `\underline{\mathbf{Q}} \in
  \mathbb{R}^{I_1 \times R \times I_2}` has a third-mode subscript typo for `I_3` (conforming with
  `\underline{\mathbf{X}} \in \mathbb{R}^{I_1 \times I_2 \times I_3}` and `\underline{\mathbf{B}}
  \in \mathbb{R}^{R \times I_2 \times I_3}`), and calls rectangular `\underline{\mathbf{Q}}` an
  orthogonal tensor even though Definition 5 (line 265) states two-sided orthogonality only for
  square tensors (`not_tProd_transposeTensor_eq_idTensor_of_lt`,
  `not_exists_twoSided_orthogonal_rect`). Theorem 2 holds for every left-orthogonal
  (`IsPartiallyOrthogonalTensor`) tensor without requiring `R < I_2`
  (`tubalFrobNorm_sub_tProd_proj_sq`).
* In Section III, Theorem 3 (`\label{THM1}`, lines 549–557), the recurrence
  `E_i = E_{i-1} - \|\underline{\mathbf{B}}^{(i)}\|_F^2` is written for `i = 1, 2, \dots` without
  the cumulative column bound `i \cdot b \le I_1` needed for `Q_i \in
  \mathbb{R}^{I_1 \times (i b) \times I_3}` to have mutually orthogonal partially orthogonal
  blocks; when `I_1 < i \cdot b` (for example `I_1 = I_2 = I_3 = 3`, `b = 2`, `i = 2`),
  `not_algRR_residual_recurrence_of_lt_mul` shows that no partially orthogonal `3 \times 2 \times 3`
  blocks can satisfy the recurrence on `X = idTensor 3 3`.
-/
@[expose] public section
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
namespace Papers.arxiv_2207_08307
/-! ### 1. Matrix Blocked `randQB` Equivalence -/

/-- Horizontal block concatenation `[Q^{(0)}, \dots, Q^{(s-1)}] \in \mathbb{R}^{I_1 \times (s b)}`
of `s` real matrices of size `I_1 \times b`. -/
def concatMatrixCols {I₁ s b : ℕ} (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) :
    Matrix (Fin I₁) (Fin (s * b)) ℝ := concatBlocksMode2 (I₃ := 1) (fun r _ ↦ Q r) 0
theorem concatMatrixCols_def {I₁ s b : ℕ} (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) :
    concatMatrixCols Q = concatBlocksMode2 (I₃ := 1) (fun r _ ↦ Q r) 0 := rfl
@[simp, grind =] theorem concatMatrixCols_apply_mul_add {I₁ s b : ℕ}
    (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) (i : Fin I₁) (r : Fin s) (c : Fin b)
    (hrc : (r : ℕ) * b + c < s * b) :
    concatMatrixCols Q i ⟨(r : ℕ) * b + c, hrc⟩ = Q r i c :=
  concatBlocksMode2_apply_mul_add (I₃ := 1) (fun r _ ↦ Q r) 0 i r c hrc
/-- Vertical block concatenation `[(B^{(0)})^{\mathsf{T}}, \dots,
(B^{(s-1)})^{\mathsf{T}}]^{\mathsf{T}} \in \mathbb{R}^{(s b) \times I_2}` of `s` real matrices of
size `b \times I_2`. -/
def concatMatrixRows {s b I₂ : ℕ} (B : Fin s → Matrix (Fin b) (Fin I₂) ℝ) :
    Matrix (Fin (s * b)) (Fin I₂) ℝ := concatBlocksMode1 (I₃ := 1) (fun r _ ↦ B r) 0
theorem concatMatrixRows_def {s b I₂ : ℕ} (B : Fin s → Matrix (Fin b) (Fin I₂) ℝ) :
    concatMatrixRows B = concatBlocksMode1 (I₃ := 1) (fun r _ ↦ B r) 0 := rfl
@[simp, grind =] theorem concatMatrixRows_apply_mul_add {s b I₂ : ℕ}
    (B : Fin s → Matrix (Fin b) (Fin I₂) ℝ) (r : Fin s) (c : Fin b) (j : Fin I₂)
    (hrc : (r : ℕ) * b + c < s * b) :
    concatMatrixRows B ⟨(r : ℕ) * b + c, hrc⟩ j = B r c j :=
  concatBlocksMode1_apply_mul_add (I₃ := 1) (fun r _ ↦ B r) 0 r c j hrc
private lemma oneSlice_tProd {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : tProd (I₃ := 1) (fun _ ↦ A) (fun _ ↦ B) 0 = A * B := by
  rw [tProd_slice, Fin.sum_univ_one]
private lemma frobenius_norm_sq_eq_tubalFrobNorm_oneSlice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = tubalFrobNorm (I₃ := 1) (fun _ ↦ A) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, tubalFrobNorm_sq,
    tubalInner_eq_sum_slices, Fin.sum_univ_one]
/-- Transpose of horizontal block concatenation is vertical block concatenation of transposes. -/
@[simp] theorem transpose_concatMatrixCols {I₁ s b : ℕ}
    (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) :
    (concatMatrixCols Q)ᵀ = concatMatrixRows (fun r ↦ (Q r)ᵀ) := by ext; rfl
/-- Block inner product expansion `concatMatrixCols Q * concatMatrixRows B = \sum_r Q_r B_r`. -/
theorem concatMatrixCols_mul_concatMatrixRows {I₁ s b I₂ : ℕ}
    (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) (B : Fin s → Matrix (Fin b) (Fin I₂) ℝ) :
    concatMatrixCols Q * concatMatrixRows B = ∑ r : Fin s, Q r * B r := by
  have h := congrFun
    (tProd_concatBlocksMode2_concatBlocksMode1 (I₃ := 1) (fun r _ ↦ Q r) (fun r _ ↦ B r)) 0
  rw [tProd_slice, Fin.sum_univ_one] at h
  calc concatMatrixCols Q * concatMatrixRows B
      = ∑ r : Fin s, tProd (I₃ := 1) (fun _ ↦ Q r) (fun _ ↦ B r) 0 := by
        simpa [concatMatrixCols, concatMatrixRows] using h
    _ = ∑ r : Fin s, Q r * B r := Finset.sum_congr rfl fun r _ ↦ oneSlice_tProd _ _
/-- Right multiplication of `X` by horizontally concatenated blocks `concatMatrixCols \Omega`. -/
theorem mul_concatMatrixCols {I₁ I₂ s b : ℕ} (X : Matrix (Fin I₁) (Fin I₂) ℝ)
    (Ω : Fin s → Matrix (Fin I₂) (Fin b) ℝ) :
    X * concatMatrixCols Ω = concatMatrixCols (fun r ↦ X * Ω r) := by
  have h := congrFun (tProd_concatBlocksMode2_right (I₃ := 1) (fun _ ↦ X) (fun r _ ↦ Ω r)) 0
  rw [tProd_slice, Fin.sum_univ_one] at h
  rw [show (fun r ↦ tProd (I₃ := 1) (fun _ ↦ X) (fun _ ↦ Ω r)) = fun r _ ↦ X * Ω r from by
    ext r k i j; fin_cases k; exact congrFun (congrFun (oneSlice_tProd X (Ω r)) i) j] at h
  exact h
/-- Left multiplication of `X` by vertically concatenated blocks `concatMatrixRows A`. -/
theorem concatMatrixRows_mul {s b I₁ I₂ : ℕ} (A : Fin s → Matrix (Fin b) (Fin I₁) ℝ)
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) :
    concatMatrixRows A * X = concatMatrixRows (fun r ↦ A r * X) := by
  have h := congrFun (tProd_concatBlocksMode1_left (I₃ := 1) (fun r _ ↦ A r) (fun _ ↦ X)) 0
  rw [tProd_slice, Fin.sum_univ_one] at h
  rw [show (fun r ↦ tProd (I₃ := 1) (fun _ ↦ A r) (fun _ ↦ X)) = fun r _ ↦ A r * X from by
    ext r k i j; fin_cases k; exact congrFun (congrFun (oneSlice_tProd (A r) X) i) j] at h
  exact h
/-- Horizontal concatenation of column-orthonormal, pairwise orthogonal real blocks has orthonormal
columns (`Q_{\mathrm{cat}}^{\mathsf{T}} Q_{\mathrm{cat}} = I_{s b}`). -/
theorem isUnitaryCols_concatMatrixCols {I₁ s b : ℕ}
    {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ} (hQ : ∀ r : Fin s, (Q r).IsUnitaryCols)
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0) :
    (concatMatrixCols Q).IsUnitaryCols := by
  have hpart : IsPartiallyOrthogonalTensor (I₃ := 1) (concatBlocksMode2 (fun r _ ↦ Q r)) := by
    refine isPartiallyOrthogonalTensor_concatBlocksMode2 (fun r ↦ ?_) (fun r₁ r₂ hne ↦ ?_)
    · rw [isPartiallyOrthogonalTensor_iff]; funext k; fin_cases k
      rw [tProd_slice, Fin.sum_univ_one]
      have hQr := Matrix.isUnitaryCols_iff.mp (hQ r)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQr
      simpa [transposeTensor, idTensor_slice] using hQr
    · funext k; fin_cases k; rw [tProd_slice, Fin.sum_univ_one]
      simpa [transposeTensor] using horth r₁ r₂ hne
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h0 := congrFun hpart 0; rw [tProd_slice, Fin.sum_univ_one] at h0
  simpa [concatMatrixCols, transposeTensor, idTensor_slice] using h0
/-- Iterative matrix `randQB` residual sequence `X^{(0)} = X` and
`X^{(k + 1)} = X^{(k)} - Q^{(k)} ((Q^{(k)})^{\mathsf{T}} X^{(k)})` for `k < s` (stabilizing for
`k \ge s`). -/
def matrixRandQBResidual {I₁ I₂ s b : ℕ} (X : Matrix (Fin I₁) (Fin I₂) ℝ)
    (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) : ℕ → Matrix (Fin I₁) (Fin I₂) ℝ
  | 0 => X
  | k + 1 =>
    let Xk := matrixRandQBResidual X Q k
    if hk : k < s then Xk - Q ⟨k, hk⟩ * ((Q ⟨k, hk⟩)ᵀ * Xk) else Xk
@[simp, grind =] theorem matrixRandQBResidual_zero {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) :
    matrixRandQBResidual X Q 0 = X := rfl
theorem matrixRandQBResidual_succ_of_lt {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) (Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ) {k : ℕ} (hk : k < s) :
    matrixRandQBResidual X Q (k + 1) =
      matrixRandQBResidual X Q k - Q ⟨k, hk⟩ * ((Q ⟨k, hk⟩)ᵀ * matrixRandQBResidual X Q k) := by
  simp [matrixRandQBResidual, hk]
/-- Closed-form expansion of the `k`-th blocked `randQB` residual under pairwise orthogonal blocks:
`X^{(k)} = X - \sum_{r < k} Q^{(r)} ((Q^{(r)})^{\mathsf{T}} X)`. -/
theorem matrixRandQBResidual_eq_sub_sum {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ}
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0) :
    ∀ {k : ℕ}, k ≤ s →
      matrixRandQBResidual X Q k =
        X - ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k), Q r * ((Q r)ᵀ * X)
  | 0, _ => by simp
  | k + 1, hk => by
    have hle : k ≤ s := Nat.le_of_succ_le hk
    rw [matrixRandQBResidual_succ_of_lt X Q hk, matrixRandQBResidual_eq_sub_sum X horth hle]
    have hproj : (Q ⟨k, hk⟩)ᵀ *
        (X - ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k), Q r * ((Q r)ᵀ * X)) =
        (Q ⟨k, hk⟩)ᵀ * X := by
      rw [Matrix.mul_sub, Matrix.mul_sum, Finset.sum_eq_zero, sub_zero]
      intro r hr; have hr_lt : (r : ℕ) < k := (Finset.mem_filter.mp hr).2
      have hne : (⟨k, hk⟩ : Fin s) ≠ r := fun h ↦ by
        have hv : k = (r : ℕ) := congrArg Fin.val h; omega
      rw [← Matrix.mul_assoc, horth _ _ hne, Matrix.zero_mul]
    have hfilter : Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hproj, hfilter, Finset.sum_insert (by simp), sub_sub, add_comm]
/-- Pairwise block orthogonality implies `(Q^{(i)})^{\mathsf{T}} X^{(i)} = (Q^{(i)})^{\mathsf{T}} X`
at every step `i < s`. -/
theorem transpose_mul_matrixRandQBResidual_eq {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ}
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0) (i : Fin s) :
    (Q i)ᵀ * matrixRandQBResidual X Q i = (Q i)ᵀ * X := by
  rw [matrixRandQBResidual_eq_sub_sum X horth i.isLt.le, Matrix.mul_sub, Matrix.mul_sum,
    Finset.sum_eq_zero, sub_zero]
  intro r hr; have hr_lt : (r : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hr).2
  rw [← Matrix.mul_assoc, horth _ _ (fun h ↦ by subst h; omega), Matrix.zero_mul]
/-- After `s` blocked updates, `X^{(s)} = X - Q_{\mathrm{cat}} B_{\mathrm{cat}}` where
`B_{\mathrm{cat}} = Q_{\mathrm{cat}}^{\mathsf{T}} X`. -/
theorem matrixRandQBResidual_eq_sub {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ}
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0) :
    concatMatrixRows (fun r ↦ (Q r)ᵀ * X) = (concatMatrixCols Q)ᵀ * X ∧
      matrixRandQBResidual X Q s =
        X - concatMatrixCols Q * concatMatrixRows (fun r ↦ (Q r)ᵀ * X) := by
  refine ⟨by rw [transpose_concatMatrixCols, concatMatrixRows_mul], ?_⟩
  rw [matrixRandQBResidual_eq_sub_sum X horth le_rfl, concatMatrixCols_mul_concatMatrixRows,
    Finset.filter_true_of_mem fun r _ ↦ r.isLt]
/-- Matrix Pythagorean residual formula for blocked `randQB`:
`\|X - Q_{\mathrm{cat}} (Q_{\mathrm{cat}}^{\mathsf{T}} X)\|_F^2 = \|X\|_F^2 -
\sum_{r=0}^{s-1} \|(Q^{(r)})^{\mathsf{T}} X\|_F^2`. -/
theorem frobenius_norm_sub_concatMatrixCols_mul_sq {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ) {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ}
    (hQ : ∀ r : Fin s, (Q r).IsUnitaryCols)
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0) :
    ‖X - concatMatrixCols Q * ((concatMatrixCols Q)ᵀ * X)‖ ^ 2 =
      ‖X‖ ^ 2 - ∑ r : Fin s, ‖(Q r)ᵀ * X‖ ^ 2 := by
  let Qcat := concatMatrixCols Q
  have hQTQ : Qcatᵀ * Qcat = 1 := by
    have hcat := Matrix.isUnitaryCols_iff.mp (isUnitaryCols_concatMatrixCols hQ horth)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcat
  have hinner_diff : ‖X - Qcat * (Qcatᵀ * X)‖ ^ 2 = ‖X‖ ^ 2 - ‖Qcatᵀ * X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq X,
      ← real_inner_self_eq_norm_sq (Qcatᵀ * X)]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hexp : (X - Qcat * (Qcatᵀ * X))ᵀ * (X - Qcat * (Qcatᵀ * X)) =
        Xᵀ * X - (Qcatᵀ * X)ᵀ * (Qcatᵀ * X) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qcatᵀ Qcat (Qcatᵀ * X), hQTQ, Matrix.one_mul, sub_self, sub_zero]
    rw [hexp, Matrix.trace_sub]
  rw [hinner_diff]; congr 1
  rw [show Qcatᵀ * X = concatMatrixRows (fun r ↦ (Q r)ᵀ * X) from by
    rw [transpose_concatMatrixCols, concatMatrixRows_mul],
    frobenius_norm_sq_eq_tubalFrobNorm_oneSlice, concatMatrixRows_def,
    show (fun _ : Fin 1 ↦ concatBlocksMode1 (I₃ := 1) (fun r _ ↦ (Q r)ᵀ * X) 0) =
      concatBlocksMode1 (I₃ := 1) (fun r _ ↦ (Q r)ᵀ * X) from by ext k i j; fin_cases k; rfl,
    tubalFrobNorm_concatBlocksMode1_sq]
  exact Finset.sum_congr rfl fun r _ ↦ (frobenius_norm_sq_eq_tubalFrobNorm_oneSlice _).symm

/-- Martinsson–Voronin column-space equivalence: if each block `Q^{(i)}` has the same column space
as the residual sketch `X^{(i)} \Omega^{(i)}`, then the horizontally concatenated matrix
`concatMatrixCols Q` has the same column space as the single-pass sketch
`X \cdot concatMatrixCols \Omega`. -/
theorem range_concatMatrixCols_eq_range_mul_concatMatrixCols {I₁ I₂ s b : ℕ}
    (X : Matrix (Fin I₁) (Fin I₂) ℝ)
    {Q : Fin s → Matrix (Fin I₁) (Fin b) ℝ}
    (Ω : Fin s → Matrix (Fin I₂) (Fin b) ℝ)
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → (Q r₁)ᵀ * Q r₂ = 0)
    (hrange : ∀ i : Fin s,
      LinearMap.range (Q i).mulVecLin =
        LinearMap.range (matrixRandQBResidual X Q i * Ω i).mulVecLin) :
    LinearMap.range (concatMatrixCols Q).mulVecLin =
      LinearMap.range (X * concatMatrixCols Ω).mulVecLin := by
  have hsup_cols (M : Fin s → Matrix (Fin I₁) (Fin b) ℝ) :
      LinearMap.range (concatMatrixCols M).mulVecLin =
        ⨆ r : Fin s, LinearMap.range (M r).mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : (concatMatrixCols M).mulVecLin v = ∑ r : Fin s, (M r).mulVecLin
          (fun c ↦ v ⟨(r : ℕ) * b + c, by have := r.isLt; have := c.isLt; nlinarith⟩) := by
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
        rcases Nat.eq_zero_or_pos b with rfl | hb; · simp
        · let e : Fin (s * b) ≃ Fin s × Fin b :=
            { toFun := fun j ↦ (⟨(j : ℕ) / b, (Nat.div_lt_iff_lt_mul hb).mpr j.isLt⟩,
                ⟨(j : ℕ) % b, Nat.mod_lt _ hb⟩)
              invFun := fun p ↦ ⟨(p.1 : ℕ) * b + p.2,
                by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
              left_inv := fun j ↦ Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
              right_inv := fun ⟨r, c⟩ ↦ Prod.ext
                (Fin.ext (by
                  dsimp; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt]; omega))
                (Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt])) }
          rw [Fintype.sum_equiv e _ (fun p ↦ M p.1 i p.2 *
            v ⟨(p.1 : ℕ) * b + p.2, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩) fun j ↦ ?_,
            Fintype.sum_prod_type]
          have hm : ((j : ℕ) / b) * b + (j : ℕ) % b = j := by rw [mul_comm, Nat.div_add_mod]
          rw [show concatMatrixCols M i j = concatMatrixCols M i
            ⟨((⟨(j : ℕ) / b, (Nat.div_lt_iff_lt_mul hb).mpr j.isLt⟩ : Fin s) : ℕ) * b +
              ((⟨(j : ℕ) % b, Nat.mod_lt _ hb⟩ : Fin b) : ℕ), by dsimp; rw [hm]; exact j.isLt⟩
            from congrArg (concatMatrixCols M i) (Fin.ext hm.symm), concatMatrixCols_apply_mul_add]
          simp [e, hm]
      rw [hv]; exact Submodule.sum_mem _ fun r _ ↦ Submodule.mem_iSup_of_mem r ⟨_, rfl⟩
    · refine iSup_le fun r ↦ ?_; rintro _ ⟨u, rfl⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact ⟨0, by ext i; simp [Matrix.mulVec, dotProduct]⟩
      · refine ⟨fun j ↦ if (j : ℕ) / b = (r : ℕ) then u ⟨(j : ℕ) % b, Nat.mod_lt _ hb⟩ else 0, ?_⟩
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c : Fin b ↦
          (⟨(r : ℕ) * b + c, by have := r.isLt; have := c.isLt; nlinarith⟩ : Fin (s * b))))]
        · rw [Finset.sum_image fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [concatMatrixCols_apply_mul_add]
          have hdiv : ((r : ℕ) * b + c) / b = r := by
            rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, add_zero]
          have hmod : ((r : ℕ) * b + c) % b = c := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          simp [hdiv, hmod]
        · intro j _ hj; simp [show (j : ℕ) / b ≠ (r : ℕ) from fun heq ↦ hj <| Finset.mem_image.mpr
            ⟨⟨(j : ℕ) % b, Nat.mod_lt _ hb⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; rw [← heq, mul_comm, Nat.div_add_mod])⟩]
  rw [mul_concatMatrixCols, hsup_cols, hsup_cols]
  suffices hprefix : ∀ k : ℕ, k ≤ s →
      (⨆ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
        LinearMap.range (Q r).mulVecLin) =
      (⨆ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
        LinearMap.range (X * Ω r).mulVecLin) by
    simpa [Finset.filter_true_of_mem fun (r : Fin s) _ ↦ r.isLt] using hprefix s le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ s := Nat.le_of_succ_le hk
    let rk : Fin s := ⟨k, hk⟩
    have hfilt : Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k + 1) =
        insert rk (Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rk]; omega
    rw [hfilt, Finset.iSup_insert, Finset.iSup_insert]
    let S := ⨆ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
      LinearMap.range (Q r).mulVecLin
    change LinearMap.range (Q rk).mulVecLin ⊔ S =
      LinearMap.range (X * Ω rk).mulVecLin ⊔
        (⨆ r ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
          LinearMap.range (X * Ω r).mulVecLin)
    rw [← ih hle, hrange rk]
    have hdiff : ∀ u : Fin b → ℝ,
        (matrixRandQBResidual X Q rk * Ω rk).mulVecLin u - (X * Ω rk).mulVecLin u ∈ S := fun u ↦ by
      rw [matrixRandQBResidual_eq_sub_sum X horth hle, Matrix.sub_mul, Matrix.sum_mul]
      have hexp : ((X * Ω rk -
          ∑ x ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
            Q x * ((Q x)ᵀ * X) * Ω rk).mulVecLin u) - (X * Ω rk).mulVecLin u =
          - ∑ x ∈ Finset.univ.filter (fun r : Fin s ↦ (r : ℕ) < k),
            (Q x).mulVecLin ((((Q x)ᵀ * X) * Ω rk).mulVecLin u) := by
        simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_sub_cancel_left]
        congr 1; ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hmul : (Q r * ((Q r)ᵀ * X) * Ω rk).mulVec u i =
            (Q r).mulVec ((((Q r)ᵀ * X) * Ω rk).mulVec u) i := by
          rw [Matrix.mul_assoc (Q r), ← Matrix.mulVec_mulVec]
        simpa [Matrix.mulVec, dotProduct] using hmul
      rw [hexp]
      exact neg_mem (Submodule.sum_mem _ fun r hr ↦
        Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr (LinearMap.mem_range_self _ _)))
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rintro _ ⟨u, rfl⟩
      rw [show (matrixRandQBResidual X Q rk * Ω rk).mulVecLin u = (X * Ω rk).mulVecLin u +
        ((matrixRandQBResidual X Q rk * Ω rk).mulVecLin u - (X * Ω rk).mulVecLin u) from by abel]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ u))
        (Submodule.mem_sup_right (hdiff u))
    · rintro _ ⟨u, rfl⟩
      rw [show (X * Ω rk).mulVecLin u = (matrixRandQBResidual X Q rk * Ω rk).mulVecLin u +
        -((matrixRandQBResidual X Q rk * Ω rk).mulVecLin u - (X * Ω rk).mulVecLin u) from by abel]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ u))
        (Submodule.mem_sup_right (neg_mem (hdiff u)))
/-! ### 2. Pythagorean Tubal Residual Formula (Theorem 2) & Dimension Obstructions -/
/-- Pythagorean tubal residual identity: for any `X \in \mathbb{R}^{I_1 \times I_2 \times I_3}` and
any partially orthogonal tensor `Q \in \mathbb{R}^{I_1 \times R \times I_3}` (`Q^T * Q = I_R`),
setting `B = Q^T * X` yields `\|X - Q * B\|_F^2 = \|X\|_F^2 - \|B\|_F^2`. -/
theorem tubalFrobNorm_sub_tProd_proj_sq {I₁ I₂ R I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ R I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) :
    tubalFrobNorm (X - tProd Q (tProd (transposeTensor Q) X)) ^ 2 =
      tubalFrobNorm X ^ 2 - tubalFrobNorm (tProd (transposeTensor Q) X) ^ 2 := by
  set B := tProd (transposeTensor Q) X
  rw [tubalFrobNorm_sub_sq, tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor hQ B,
    tubalInner_comm X (tProd Q B), tubalInner_tProd_left, ← tubalFrobNorm_sq B]; ring
/-- Form of `tubalFrobNorm_sub_tProd_proj_sq` carrying an explicit equality binder
`B = Q^T * X`. -/
theorem tubalFrobNorm_sub_tProd_proj_sq_of_eq {I₁ I₂ R I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ R I₃} {B : TubalTensor R I₂ I₃}
    (hQ : IsPartiallyOrthogonalTensor Q) (hB : B = tProd (transposeTensor Q) X) :
    tubalFrobNorm (X - tProd Q B) ^ 2 = tubalFrobNorm X ^ 2 - tubalFrobNorm B ^ 2 := by
  subst hB; exact tubalFrobNorm_sub_tProd_proj_sq X hQ
/-- Contraction bound `\|Q^T * X\|_F \le \|X\|_F` for any partially orthogonal tensor `Q`. -/
theorem tubalFrobNorm_tProd_transposeTensor_le {I₁ I₂ R I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ R I₃} (hQ : IsPartiallyOrthogonalTensor Q) :
    tubalFrobNorm (tProd (transposeTensor Q) X) ≤ tubalFrobNorm X := by
  have hnonneg : 0 ≤ tubalFrobNorm (X - tProd Q (tProd (transposeTensor Q) X)) ^ 2 := sq_nonneg _
  rw [tubalFrobNorm_sub_tProd_proj_sq X hQ] at hnonneg
  exact nonneg_le_nonneg_of_sq_le_sq (tubalFrobNorm_nonneg X) (by linarith)
/-- For a square orthogonal tensor `Q \in \mathbb{R}^{I_1 \times I_1 \times I_3}`, the tubal
projection `Q * (Q^T * X)` equals `X`. -/
theorem tProd_proj_eq_self_of_isOrthogonalTensor {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ I₁ I₃} (hQ : IsOrthogonalTensor Q) :
    tProd Q (tProd (transposeTensor Q) X) = X := by rw [← tProd_assoc, hQ.2, idTensor_tProd]
/-- For a square orthogonal tensor `Q \in \mathbb{R}^{I_1 \times I_1 \times I_3}`, both sides of
the Pythagorean residual identity vanish. -/
theorem tubalFrobNorm_sub_tProd_proj_sq_of_isOrthogonalTensor {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : TubalTensor I₁ I₁ I₃} (hQ : IsOrthogonalTensor Q) :
    tubalFrobNorm (X - tProd Q (tProd (transposeTensor Q) X)) ^ 2 = 0 ∧
      tubalFrobNorm X ^ 2 - tubalFrobNorm (tProd (transposeTensor Q) X) ^ 2 = 0 := by
  rw [← tubalFrobNorm_sub_tProd_proj_sq X hQ.1, tProd_proj_eq_self_of_isOrthogonalTensor X hQ,
    sub_self, tubalFrobNorm_zero, zero_pow two_ne_zero]
  exact ⟨rfl, rfl⟩
/-- When `R < I₁` and `0 < I₃`, no rectangular tensor `Q \in \mathbb{R}^{I_1 \times R \times I_3}`
can satisfy right-orthogonality `Q * Q^T = I_{I_1}`. -/
theorem not_tProd_transposeTensor_eq_idTensor_of_lt {I₁ R I₃ : ℕ}
    (hR : R < I₁) (hI₃ : 0 < I₃) (Q : TubalTensor I₁ R I₃) :
    tProd Q (transposeTensor Q) ≠ idTensor I₁ I₃ := fun heq ↦ by
  let k0 : Fin I₃ := ⟨0, hI₃⟩
  have hfft := congrFun (congrArg fftTensor heq) k0
  rw [fftTensor_tProd, fftTensor_transposeTensor, fftTensor_idTensor] at hfft
  have hrk1 : (fftTensor Q k0 * (fftTensor Q k0)ᴴ).rank ≤ R :=
    (Matrix.rank_mul_le_left _ _).trans (by simpa using (fftTensor Q k0).rank_le_card_width)
  have hrk2 : (1 : Matrix (Fin I₁) (Fin I₁) ℂ).rank = I₁ := by simp
  rw [hfft, hrk2] at hrk1; omega
/-- Concrete `3 \times 2 \times 3` witness (`R = 2 < I_1 = I_2 = 3`, `I_3 = 3`) showing that
two-sided orthogonality `Q^T * Q = I_R \land Q * Q^T = I_{I_1}` is impossible for rectangular
tensors. -/
theorem not_exists_twoSided_orthogonal_rect :
    ¬ ∃ Q : TubalTensor 3 2 3,
      tProd (transposeTensor Q) Q = idTensor 2 3 ∧ tProd Q (transposeTensor Q) = idTensor 3 3 :=
  fun ⟨Q, _, hright⟩ ↦ not_tProd_transposeTensor_eq_idTensor_of_lt (by decide) (by decide) Q hright
/-- Non-degenerate `3 \times 2 \times 3` witness with `R = 2 < I_2 = 3` and `I_1 = 3` where `Q`
has nonzero entries across slices `k = 1, 2`, satisfies `IsPartiallyOrthogonalTensor Q`, and
realizes strict inequality `0 < \|X - Q * B\|_F^2 < \|X\|_F^2` in Theorem 2. -/
theorem exists_strict_tubal_residual_witness_3x2x3 :
    ∃ (X : TubalTensor 3 3 3) (Q : TubalTensor 3 2 3),
      Q 1 ≠ 0 ∧ Q 2 ≠ 0 ∧ IsPartiallyOrthogonalTensor Q ∧
      let B := tProd (transposeTensor Q) X
      tubalFrobNorm (X - tProd Q B) ^ 2 = tubalFrobNorm X ^ 2 - tubalFrobNorm B ^ 2 ∧
      0 < tubalFrobNorm (X - tProd Q B) ^ 2 ∧
      tubalFrobNorm (X - tProd Q B) ^ 2 < tubalFrobNorm X ^ 2 := by
  let Q : TubalTensor 3 2 3 := fun
    | 0 => 0
    | 1 => Matrix.of fun | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | _, _ => 0
    | 2 => Matrix.of fun | 1, 0 => 4 / 5 | 1, 1 => 3 / 5 | _, _ => 0
  let X : TubalTensor 3 3 3 := idTensor 3 3
  have hQ : IsPartiallyOrthogonalTensor Q := by
    rw [isPartiallyOrthogonalTensor_iff]; ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Q, tProd_apply, Fin.sum_univ_three, idTensor_slice]
    all_goals norm_num
  have hX : tubalFrobNorm X ^ 2 = 3 := by
    simp [X, tubalFrobNorm_sq, tubalInner_eq_sum_slices, Fin.sum_univ_three, idTensor_slice]
    norm_num
  have hB : tubalFrobNorm (tProd (transposeTensor Q) X) ^ 2 = 2 := by
    rw [tProd_idTensor, tubalFrobNorm_transposeTensor]
    simp [Q, tubalFrobNorm_sq, tubalInner_eq_sum_slices, Fin.sum_univ_three]; norm_num
  refine ⟨X, Q, fun h1 ↦ by have h00 := congrFun (congrFun h1 0) 0; norm_num [Q] at h00,
    fun h2 ↦ by have h10 := congrFun (congrFun h2 1) 0; norm_num [Q] at h10, hQ,
    tubalFrobNorm_sub_tProd_proj_sq X hQ, ?_, ?_⟩
  · rw [tubalFrobNorm_sub_tProd_proj_sq X hQ, hX, hB]; norm_num
  · rw [tubalFrobNorm_sub_tProd_proj_sq X hQ, hX, hB]; norm_num

/-! ### 3. Conjugate-Symmetric Thin Tubal QR, Algorithm 4, and Theorem 3 -/

private lemma exists_compl_unitaryCols {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (hmn : n ≤ m)
    {U : Matrix (Fin m) (Fin n) 𝕜} (hU : U.IsUnitaryCols) :
    ∃ U_compl : Matrix (Fin m) (Fin (m - n)) 𝕜,
      U_compl.IsUnitaryCols ∧ Uᴴ * U_compl = 0 ∧ U * Uᴴ + U_compl * U_complᴴ = 1 := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hUQ⟩ := Matrix.exists_qr_factorization U
  let U₁ : Matrix (Fin m) (Fin n) 𝕜 := Q.submatrix id (Fin.castLE hmn)
  let R₁ : Matrix (Fin n) (Fin n) 𝕜 := R.submatrix (Fin.castLE hmn) id
  have hQ_gram : Qᴴ * Q = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ]
  have hU₁ : U₁.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    simpa [U₁, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congrFun (congrFun hQ_gram (Fin.castLE hmn i)) (Fin.castLE hmn j)
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    Matrix.isUpperTrapezoidal_iff.mp hR_trap (Fin.castLE hmn i) j (by simpa using hji)
  have hU_eq : U = U₁ * R₁ := by
    rw [hUQ]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn)))]
    · rw [Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro k _ hk
      have hkn : n ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [Matrix.isUpperTrapezoidal_iff.mp hR_trap k j (lt_of_lt_of_le j.isLt hkn), mul_zero]
  have hR₁_pos : ∀ j : Fin n, 0 < R₁ j j := fun j ↦ by
    have hgram : R₁ᴴ * R₁ = 1 := by
      have h1 := hU₁.conjTranspose_mul_self_mul R₁
      rw [← hU_eq, Matrix.isUnitaryCols_iff.mp hU] at h1; exact h1.symm
    have hdet : R₁.det ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hm : (R₁ᴴ * R₁).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
      rwa [hgram, Matrix.det_one] at hm
    rw [Matrix.det_of_isUpperTriangular hR₁_tri] at hdet
    exact lt_of_le_of_ne (hR_diag (Fin.castLE hmn j) j rfl)
      ((Finset.prod_ne_zero_iff.mp hdet) j (Finset.mem_univ j)).symm
  have hU₁_eq : U₁ = U := (Matrix.thin_qr_unique hU₁ hR₁_tri hR₁_pos hU_eq hU
    Matrix.blockTriangular_one (fun j ↦ by simp) (Matrix.mul_one U).symm).1
  let emb : Fin (m - n) → Fin m := fun j ↦ ⟨n + j, by omega⟩
  let U_compl : Matrix (Fin m) (Fin (m - n)) 𝕜 := Q.submatrix id emb
  refine ⟨U_compl, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]; ext i j
    simpa [U_compl, Matrix.mul_apply, Matrix.one_apply, show emb i = emb j ↔ i = j by
      simp [emb, Fin.ext_iff]] using congrFun (congrFun hQ_gram (emb i)) (emb j)
  · rw [← hU₁_eq]; ext i j
    have hne : Fin.castLE hmn i ≠ emb j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [emb] at hv; omega
    simpa [U₁, U_compl, Matrix.mul_apply, Matrix.one_apply, hne] using
      congrFun (congrFun hQ_gram (Fin.castLE hmn i)) (emb j)
  · rw [← hU₁_eq]
    have hQQ' : Q * Qᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hQ]
    ext i j; rw [← hQQ', Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [U₁, U_compl, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
      { toFun := Sum.elim (Fin.castLE hmn) emb
        invFun := fun k ↦ if hk : (k : ℕ) < n then Sum.inl ⟨k, hk⟩
          else Sum.inr ⟨(k : ℕ) - n, by omega⟩
        left_inv := fun
          | Sum.inl a => by simp [a.isLt]
          | Sum.inr b => by simp [emb, show ¬ n + (b : ℕ) < n by omega]
        right_inv := fun k ↦ by by_cases hk : (k : ℕ) < n <;> simp [hk, emb, Fin.ext_iff]; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; rfl
private lemma exists_thin_qr_orthogonal_to {𝕜 : Type*} [RCLike 𝕜] {I₁ m b : ℕ}
    (hmb : m + b ≤ I₁) {U_prev : Matrix (Fin I₁) (Fin m) 𝕜} (hU : U_prev.IsUnitaryCols)
    {W : Matrix (Fin I₁) (Fin b) 𝕜} (horth : U_prevᴴ * W = 0) :
    ∃ (Q_new : Matrix (Fin I₁) (Fin b) 𝕜) (R_new : Matrix (Fin b) (Fin b) 𝕜),
      Q_new.IsUnitaryCols ∧ R_new.IsUpperTriangular ∧ (∀ j : Fin b, 0 ≤ R_new j j) ∧
      W = Q_new * R_new ∧ U_prevᴴ * Q_new = 0 := by
  obtain ⟨U_compl, hUc_unit, hUc_orth, hUc_proj⟩ := exists_compl_unitaryCols (by omega) hU
  obtain ⟨Q₀, R_new, hQ₀, hR_tri, hR_diag, hW₀, _⟩ :=
    Matrix.exists_thin_qr_factorization (by omega) (U_complᴴ * W)
  refine ⟨U_compl * Q₀, R_new, hUc_unit.mul hQ₀, hR_tri, hR_diag, ?_, by
    rw [← Matrix.mul_assoc, hUc_orth, Matrix.zero_mul]⟩
  rw [Matrix.mul_assoc, ← hW₀, ← Matrix.mul_assoc]
  have hprojW : (U_prev * U_prevᴴ + U_compl * U_complᴴ) * W = W := by rw [hUc_proj, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.mul_assoc U_prev, horth, Matrix.mul_zero, zero_add] at hprojW
  exact hprojW.symm
private lemma fftTensor_self_conj_eq_ofReal_re {I₁ b I₃ : ℕ} (Y : TubalTensor I₁ b I₃)
    {k : Fin I₃} (hk : (-k : Fin I₃) = k) :
    ((fftTensor Y k).map Complex.re).map Complex.ofReal = fftTensor Y k := by
  have hneg := fftTensor_neg Y k; rw [hk] at hneg; ext i j; simp only [Matrix.map_apply]
  have hij := congrFun (congrFun hneg i) j; rw [Matrix.map_apply] at hij
  exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp hij.symm).symm)
private lemma halfSpectrumExtend_of_lt {I₁ I₂ I₃ : ℕ}
    (F : Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℂ) {k : Fin I₃}
    (hk : (k : ℕ) < halfSpectrumCount I₃) : halfSpectrumExtend F k = F k := by
  change (if hk' : (k : ℕ) < halfSpectrumCount I₃ then F k else _) = F k; split_ifs; rfl
private lemma halfSpectrumExtend_of_not_lt {I₁ I₂ I₃ : ℕ}
    (F : Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℂ) {k : Fin I₃}
    (hk : ¬ (k : ℕ) < halfSpectrumCount I₃) :
    halfSpectrumExtend F k =
      (F ⟨I₃ - k, by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩).map
        (starRingEnd ℂ) := by
  change (if hk' : (k : ℕ) < halfSpectrumCount I₃ then F k else _) = _; split_ifs; rfl
private lemma halfSpectrumExtend_isConjSymmetric {I₁ I₂ I₃ : ℕ}
    (F : Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℂ)
    (hself : ∀ k : Fin I₃, (k : ℕ) < halfSpectrumCount I₃ → (-k : Fin I₃) = k →
      (F k).map (starRingEnd ℂ) = F k) :
    IsConjSymmetric (halfSpectrumExtend F) := by
  intro k; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  by_cases hk0 : (k : ℕ) = 0
  · have h0 : k = 0 := Fin.ext hk0; subst h0
    have hlt : (0 : ℕ) < halfSpectrumCount I₃ := by
      have := NeZero.pos I₃; rw [halfSpectrumCount_def]; omega
    rw [neg_zero, halfSpectrumExtend_of_lt _ hlt, hself 0 hlt neg_zero]
  · have hneg_val : ((-k : Fin I₃) : ℕ) = I₃ - (k : ℕ) := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    by_cases hk : (k : ℕ) < halfSpectrumCount I₃
    · by_cases hself_k : (-k : Fin I₃) = k
      · rw [hself_k, halfSpectrumExtend_of_lt _ hk, hself k hk hself_k]
      · have h2k : 2 * (k : ℕ) ≠ I₃ := fun h2 ↦ hself_k (Fin.ext (by rw [hneg_val]; omega))
        have hneg_not_lt : ¬ ((-k : Fin I₃) : ℕ) < halfSpectrumCount I₃ := not_lt.mpr <| by
          rw [hneg_val]; have hk' : (k : ℕ) < halfSpectrumCount I₃ := hk
          rw [halfSpectrumCount_def] at hk' ⊢; omega
        rw [halfSpectrumExtend_of_lt _ hk, halfSpectrumExtend_of_not_lt _ hneg_not_lt,
          show (⟨I₃ - ((-k : Fin I₃) : ℕ), by have := k.isLt; omega⟩ : Fin I₃) = k from
            Fin.ext (by dsimp; rw [hneg_val]; have := k.isLt; omega)]
    · have hk_ge : halfSpectrumCount I₃ ≤ (k : ℕ) := not_lt.mp hk
      have hsub_lt : ((-k : Fin I₃) : ℕ) < halfSpectrumCount I₃ := by
        rw [hneg_val]; exact (sub_lt_halfSpectrumCount hk_ge).1
      rw [halfSpectrumExtend_of_not_lt _ hk, halfSpectrumExtend_of_lt _ hsub_lt,
        show (⟨I₃ - (k : ℕ), by have := k.isLt; omega⟩ : Fin I₃) = -k from Fin.ext hneg_val.symm]
      ext i j; simp
theorem exists_sliceComplThinQR {I₁ m b : ℕ} (hmb : m + b ≤ I₁) {I₃ : ℕ}
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) (k : Fin I₃) :
    ∃ (Q_new : Matrix (Fin I₁) (Fin b) ℂ) (R_new : Matrix (Fin b) (Fin b) ℂ),
      Q_new.IsUnitaryCols ∧ R_new.IsUpperTriangular ∧ (∀ j : Fin b, 0 ≤ R_new j j) ∧
      fftTensor W k = Q_new * R_new ∧ (fftTensor Q_prev k)ᴴ * Q_new = 0 ∧
      ((-k : Fin I₃) = k →
        Q_new.map (starRingEnd ℂ) = Q_new ∧ R_new.map (starRingEnd ℂ) = R_new) := by
  have hUk : (fftTensor Q_prev k).IsUnitaryCols :=
    Matrix.isUnitaryCols_iff.mpr (isPartiallyOrthogonalTensor_iff_fftTensor.mp hQp k)
  have hWk : (fftTensor Q_prev k)ᴴ * fftTensor W k = 0 := by
    have h0 := congrFun (congrArg fftTensor horth) k
    rw [fftTensor_tProd, fftTensor_transposeTensor] at h0
    rwa [show fftTensor (0 : TubalTensor m b I₃) k = 0 from by ext; simp] at h0
  by_cases hk : (-k : Fin I₃) = k
  · let Ur : Matrix (Fin I₁) (Fin m) ℝ := (fftTensor Q_prev k).map Complex.re
    let Wr : Matrix (Fin I₁) (Fin b) ℝ := (fftTensor W k).map Complex.re
    have hUr_coe : Ur.map Complex.ofReal = fftTensor Q_prev k :=
      fftTensor_self_conj_eq_ofReal_re Q_prev hk
    have hWr_coe : Wr.map Complex.ofReal = fftTensor W k :=
      fftTensor_self_conj_eq_ofReal_re W hk
    have hUr_unit : Ur.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a c; apply Complex.ofReal_injective
      have hac := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hUk) a) c; rw [← hUr_coe] at hac
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
        Complex.conj_ofReal, Matrix.one_apply] at hac ⊢
      split_ifs at hac ⊢ <;> simpa using hac
    have hUr_orth : Urᴴ * Wr = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; ext a c; apply Complex.ofReal_injective
      have hac := congrFun (congrFun hWk a) c; rw [← hUr_coe, ← hWr_coe] at hac
      simpa [Matrix.mul_apply] using hac
    obtain ⟨Qr, Rr, hQr_unit, hRr_tri, hRr_diag, hWr_eq, hQr_orth⟩ :=
      exists_thin_qr_orthogonal_to hmb hUr_unit hUr_orth
    refine ⟨Qr.map Complex.ofReal, Rr.map Complex.ofReal, ?_, fun i j hji ↦ by simp [hRr_tri hji],
      fun j ↦ by simp only [Matrix.map_apply]; exact RCLike.ofReal_nonneg.mpr (hRr_diag j),
      by rw [← hWr_coe, hWr_eq]; ext i j; simp [Matrix.mul_apply], ?_,
      fun _ ↦ ⟨by ext; simp, by ext; simp⟩⟩
    · rw [Matrix.isUnitaryCols_iff]; have hQr_tr := Matrix.isUnitaryCols_iff.mp hQr_unit
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQr_tr; ext i j
      have hij := congrFun (congrFun hQr_tr i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
        Complex.conj_ofReal, Matrix.one_apply] at hij ⊢
      split_ifs <;> simpa [‹_›] using congrArg Complex.ofReal hij
    · rw [← hUr_coe]; rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hQr_orth; ext i j
      simpa [Matrix.mul_apply] using congrArg Complex.ofReal (congrFun (congrFun hQr_orth i) j)
  · obtain ⟨Qc, Rc, hQc, hRc_tri, hRc_diag, hW_eq, hQc_orth⟩ :=
      exists_thin_qr_orthogonal_to hmb hUk hWk
    exact ⟨Qc, Rc, hQc, hRc_tri, hRc_diag, hW_eq, hQc_orth, fun h ↦ absurd h hk⟩
/-- Canonical slicewise thin QR pair `(Q_k, R_k)` of `\widehat{W}(k)` orthogonal to
`\widehat{Q}_{\mathrm{prev}}(k)` and real on self-conjugate frequencies. -/
noncomputable def chooseSliceComplThinQR {I₁ m b : ℕ} (hmb : m + b ≤ I₁) {I₃ : ℕ}
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) (k : Fin I₃) :
    Matrix (Fin I₁) (Fin b) ℂ × Matrix (Fin b) (Fin b) ℂ :=
  (Classical.choose (exists_sliceComplThinQR hmb hQp horth k),
   Classical.choose (Classical.choose_spec (exists_sliceComplThinQR hmb hQp horth k)))
lemma chooseSliceComplThinQR_spec {I₁ m b : ℕ} (hmb : m + b ≤ I₁) {I₃ : ℕ}
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) (k : Fin I₃) :
    (chooseSliceComplThinQR hmb hQp horth k).1.IsUnitaryCols ∧
      (chooseSliceComplThinQR hmb hQp horth k).2.IsUpperTriangular ∧
      (∀ j : Fin b, 0 ≤ (chooseSliceComplThinQR hmb hQp horth k).2 j j) ∧
      fftTensor W k = (chooseSliceComplThinQR hmb hQp horth k).1 *
        (chooseSliceComplThinQR hmb hQp horth k).2 ∧
      (fftTensor Q_prev k)ᴴ * (chooseSliceComplThinQR hmb hQp horth k).1 = 0 ∧
      ((-k : Fin I₃) = k →
        (chooseSliceComplThinQR hmb hQp horth k).1.map (starRingEnd ℂ) =
          (chooseSliceComplThinQR hmb hQp horth k).1 ∧
        (chooseSliceComplThinQR hmb hQp horth k).2.map (starRingEnd ℂ) =
          (chooseSliceComplThinQR hmb hQp horth k).2) :=
  Classical.choose_spec (Classical.choose_spec (exists_sliceComplThinQR hmb hQp horth k))
private lemma chooseSliceComplThinQR_isConjSymm₁ {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    IsConjSymmetric (halfSpectrumExtend fun k ↦ (chooseSliceComplThinQR hmb hQp horth k).1) :=
  halfSpectrumExtend_isConjSymmetric _ fun k _ hneg ↦
    ((chooseSliceComplThinQR_spec hmb hQp horth k).2.2.2.2.2 hneg).1
private lemma chooseSliceComplThinQR_isConjSymm₂ {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    IsConjSymmetric (halfSpectrumExtend fun k ↦ (chooseSliceComplThinQR hmb hQp horth k).2) :=
  halfSpectrumExtend_isConjSymmetric _ fun k _ hneg ↦
    ((chooseSliceComplThinQR_spec hmb hQp horth k).2.2.2.2.2 hneg).2
/-- Subspace-aware conjugate-symmetric thin tubal QR orthogonalizer `\mathrm{orth}(W)` for a
projected block `W \in \mathbb{R}^{I_1 \times b \times I_3}` satisfying `Q_{\mathrm{prev}}^T * W
= 0`, extending deficient columns within the orthogonal complement of `Q_{\mathrm{prev}}` whenever
`m + b \le I_1`. -/
noncomputable def algOrthCompl {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    TubalTensor I₁ b I₃ :=
  reTensor (ifftComplexTensor
    (halfSpectrumExtend fun k ↦ (chooseSliceComplThinQR hmb hQp horth k).1))
/-- Upper-triangular tubal factor `R \in \mathbb{R}^{b \times b \times I_3}` paired with
`algOrthCompl`. -/
noncomputable def algOrthComplRFactor {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    TubalTensor b b I₃ :=
  reTensor (ifftComplexTensor
    (halfSpectrumExtend fun k ↦ (chooseSliceComplThinQR hmb hQp horth k).2))
/-- `algOrthCompl` produces a partially orthogonal tensor (`Q_{\mathrm{new}}^T * Q_{\mathrm{new}}
= I_b`). -/
theorem isPartiallyOrthogonalTensor_algOrthCompl {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    IsPartiallyOrthogonalTensor (algOrthCompl hmb hQp horth) := by
  rw [isPartiallyOrthogonalTensor_iff_fftTensor]; intro k
  rw [algOrthCompl, fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric
    (chooseSliceComplThinQR_isConjSymm₁ hmb hQp horth)]
  by_cases hk : (k : ℕ) < halfSpectrumCount I₃
  · rw [halfSpectrumExtend_of_lt _ hk]
    exact Matrix.isUnitaryCols_iff.mp (chooseSliceComplThinQR_spec hmb hQp horth k).1
  · rw [halfSpectrumExtend_of_not_lt _ hk]
    set k' : Fin I₃ := ⟨I₃ - (k : ℕ), by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩
    have hmul := congrArg (Matrix.map · (starRingEnd ℂ))
      (Matrix.isUnitaryCols_iff.mp (chooseSliceComplThinQR_spec hmb hQp horth k').1)
    ext i j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hmul i) j
/-- `algOrthCompl` is strictly t-orthogonal to `Q_prev` (`Q_{\mathrm{prev}}^T * Q_{\mathrm{new}}
= 0`), even when `W` has rank-deficient Fourier slices. -/
theorem tProd_transposeTensor_algOrthCompl_eq_zero {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    tProd (transposeTensor Q_prev) (algOrthCompl hmb hQp horth) = 0 := by
  apply fftTensor_injective; ext k i j
  rw [fftTensor_tProd, fftTensor_transposeTensor, algOrthCompl,
    fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric
      (chooseSliceComplThinQR_isConjSymm₁ hmb hQp horth),
    show fftTensor (0 : TubalTensor m b I₃) k i j = 0 by simp]
  by_cases hk : (k : ℕ) < halfSpectrumCount I₃
  · rw [halfSpectrumExtend_of_lt _ hk]
    exact congrFun (congrFun (chooseSliceComplThinQR_spec hmb hQp horth k).2.2.2.2.1 i) j
  · have hk_ge : halfSpectrumCount I₃ ≤ (k : ℕ) := not_lt.mp hk
    let k' : Fin I₃ := ⟨I₃ - (k : ℕ), by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩
    have hk'_neg : -k' = k := by
      rw [← show -k = k' from Fin.ext (sub_lt_halfSpectrumCount hk_ge).2, neg_neg]
    have hneg := fftTensor_neg Q_prev k'; rw [hk'_neg] at hneg
    rw [halfSpectrumExtend_of_not_lt _ hk, hneg]
    have hconj := congrArg (Matrix.map · (starRingEnd ℂ))
      (chooseSliceComplThinQR_spec hmb hQp horth k').2.2.2.2.1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, k'] using congrFun (congrFun hconj i) j
/-- `algOrthCompl` and `algOrthComplRFactor` form a genuine thin t-QR decomposition
`W = Q_{\mathrm{new}} * R` with upper-triangular nonnegative-diagonal Fourier slices. -/
theorem exists_algOrthCompl_rFactor {I₁ m b I₃ : ℕ} (hmb : m + b ≤ I₁)
    {Q_prev : TubalTensor I₁ m I₃} (hQp : IsPartiallyOrthogonalTensor Q_prev)
    {W : TubalTensor I₁ b I₃} (horth : tProd (transposeTensor Q_prev) W = 0) :
    let R := algOrthComplRFactor hmb hQp horth
    W = tProd (algOrthCompl hmb hQp horth) R ∧
      ∀ k : Fin I₃, (fftTensor R k).IsUpperTriangular ∧ ∀ j : Fin b, 0 ≤ fftTensor R k j j := by
  refine ⟨?_, fun k ↦ ?_⟩
  · apply fftTensor_injective; ext k i j
    rw [fftTensor_tProd, algOrthCompl, algOrthComplRFactor,
      fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric
        (chooseSliceComplThinQR_isConjSymm₁ hmb hQp horth),
      fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric
        (chooseSliceComplThinQR_isConjSymm₂ hmb hQp horth)]
    by_cases hk : (k : ℕ) < halfSpectrumCount I₃
    · rw [halfSpectrumExtend_of_lt _ hk, halfSpectrumExtend_of_lt _ hk,
        ← (chooseSliceComplThinQR_spec hmb hQp horth k).2.2.2.1]
    · have hk_ge : halfSpectrumCount I₃ ≤ (k : ℕ) := not_lt.mp hk
      let k' : Fin I₃ := ⟨I₃ - (k : ℕ), by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩
      have hk'_neg : -k' = k := by
        rw [← show -k = k' from Fin.ext (sub_lt_halfSpectrumCount hk_ge).2, neg_neg]
      rw [halfSpectrumExtend_of_not_lt _ hk, halfSpectrumExtend_of_not_lt _ hk]
      conv_lhs => rw [← hk'_neg, fftTensor_neg W k',
        (chooseSliceComplThinQR_spec hmb hQp horth k').2.2.2.1]
      simp [Matrix.mul_apply, k']
  · rw [algOrthComplRFactor, fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric
      (chooseSliceComplThinQR_isConjSymm₂ hmb hQp horth)]
    by_cases hk : (k : ℕ) < halfSpectrumCount I₃
    · rw [halfSpectrumExtend_of_lt _ hk]
      exact ⟨(chooseSliceComplThinQR_spec hmb hQp horth k).2.1,
        (chooseSliceComplThinQR_spec hmb hQp horth k).2.2.1⟩
    · rw [halfSpectrumExtend_of_not_lt _ hk]
      set k' : Fin I₃ := ⟨I₃ - (k : ℕ), by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩
      refine ⟨fun a c hca ↦ by simp [(chooseSliceComplThinQR_spec hmb hQp horth k').2.1 hca],
        fun j ↦ ?_⟩
      simp only [Matrix.map_apply]
      obtain ⟨r, hr, hreq⟩ :=
        RCLike.nonneg_iff_exists_ofReal.mp ((chooseSliceComplThinQR_spec hmb hQp horth k').2.2.1 j)
      have hr_star : 0 ≤ starRingEnd ℂ (r : ℂ) := by
        simpa [RCLike.conj_ofReal (K := ℂ)] using RCLike.ofReal_nonneg (K := ℂ) |>.mpr hr
      simpa [← hreq] using hr_star
theorem zero_prev_partialOrth (I₁ I₃ : ℕ) :
    IsPartiallyOrthogonalTensor (0 : TubalTensor I₁ 0 I₃) := by ext k r; exact r.elim0
theorem zero_prev_tProd {I₁ b I₃ : ℕ} (Y : TubalTensor I₁ b I₃) :
    tProd (transposeTensor (0 : TubalTensor I₁ 0 I₃)) Y = 0 := by
  rw [transposeTensor_zero, zero_tProd]
/-- Conjugate-symmetric thin tubal QR orthogonalizer `\mathrm{orth}(Y) \in
\mathbb{R}^{I_1 \times b \times I_3}` for `b \le I_1`, computing a thin QR factorization in the
Fourier half-spectrum and extending by conjugate symmetry. -/
noncomputable def algOrth {I₁ b I₃ : ℕ} (hb : b ≤ I₁) (Y : TubalTensor I₁ b I₃) :
    TubalTensor I₁ b I₃ :=
  algOrthCompl (by omega : 0 + b ≤ I₁) (zero_prev_partialOrth I₁ I₃) (zero_prev_tProd Y)
theorem algOrth_def {I₁ b I₃ : ℕ} (hb : b ≤ I₁) (Y : TubalTensor I₁ b I₃) :
    algOrth hb Y =
      algOrthCompl (by omega : 0 + b ≤ I₁) (zero_prev_partialOrth I₁ I₃) (zero_prev_tProd Y) := rfl
/-- Upper-triangular tubal factor `R \in \mathbb{R}^{b \times b \times I_3}` paired with
`algOrth hb Y`. -/
noncomputable def algOrthRFactor {I₁ b I₃ : ℕ} (hb : b ≤ I₁) (Y : TubalTensor I₁ b I₃) :
    TubalTensor b b I₃ :=
  algOrthComplRFactor (by omega : 0 + b ≤ I₁) (zero_prev_partialOrth I₁ I₃) (zero_prev_tProd Y)
/-- `algOrth hb Y` is always a partially orthogonal tensor (`(\mathrm{orth}(Y))^T * \mathrm{orth}(Y)
= I_b`). -/
theorem isPartiallyOrthogonalTensor_algOrth {I₁ b I₃ : ℕ} (hb : b ≤ I₁)
    (Y : TubalTensor I₁ b I₃) : IsPartiallyOrthogonalTensor (algOrth hb Y) :=
  isPartiallyOrthogonalTensor_algOrthCompl _ _ _
/-- `algOrth hb Y` and `algOrthRFactor hb Y` form a genuine thin t-QR decomposition
`Y = \mathrm{orth}(Y) * R` whose Fourier slices are upper triangular with nonnegative real
diagonals. -/
theorem exists_algOrth_rFactor {I₁ b I₃ : ℕ} (hb : b ≤ I₁) (Y : TubalTensor I₁ b I₃) :
    let R := algOrthRFactor hb Y
    Y = tProd (algOrth hb Y) R ∧
      ∀ k : Fin I₃, (fftTensor R k).IsUpperTriangular ∧ ∀ j : Fin b, 0 ≤ fftTensor R k j j :=
  exists_algOrthCompl_rFactor (by omega : 0 + b ≤ I₁) (zero_prev_partialOrth I₁ I₃)
    (zero_prev_tProd Y)
/-- When every Fourier slice of the right t-QR factor `R` is invertible (full column rank `b` of
`W`), *any* thin t-QR factor `Q_{\mathrm{new}}` of `W = Q_{\mathrm{new}} * R` with
`Q_{\mathrm{prev}}^T * W = 0` automatically satisfies `Q_{\mathrm{prev}}^T * Q_{\mathrm{new}} =
0`. -/
theorem tProd_transposeTensor_eq_zero_of_fullRank {I₁ m b I₃ : ℕ}
    (Q_prev : TubalTensor I₁ m I₃) (Q_new : TubalTensor I₁ b I₃)
    (R_new : TubalTensor b b I₃) (W : TubalTensor I₁ b I₃)
    (hW : W = tProd Q_new R_new) (horth : tProd (transposeTensor Q_prev) W = 0)
    (hfull : ∀ k : Fin I₃, IsUnit (fftTensor R_new k).det) :
    tProd (transposeTensor Q_prev) Q_new = 0 := by
  apply fftTensor_injective; ext k i j
  have hk_eq : ((fftTensor Q_prev k)ᴴ * fftTensor Q_new k) * fftTensor R_new k = 0 := by
    have h0 := congrFun (congrArg fftTensor horth) k
    rw [hW, fftTensor_tProd, fftTensor_tProd, fftTensor_transposeTensor, ← Matrix.mul_assoc] at h0
    rwa [show fftTensor (0 : TubalTensor m b I₃) k = 0 from by ext; simp] at h0
  have hzero : (fftTensor Q_prev k)ᴴ * fftTensor Q_new k = 0 := by
    calc (fftTensor Q_prev k)ᴴ * fftTensor Q_new k
        = (((fftTensor Q_prev k)ᴴ * fftTensor Q_new k) * fftTensor R_new k) *
            (fftTensor R_new k)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hfull k), Matrix.mul_one]
      _ = 0 := by rw [hk_eq, Matrix.zero_mul]
  rw [fftTensor_tProd, fftTensor_transposeTensor, hzero]; simp
/-- Stabilized `q`-step subspace power iteration of Algorithm 4 (`Q \leftarrow
\mathrm{orth}(X^T * Q); Q \leftarrow \mathrm{orth}(X * Q)` repeated `q` times). -/
noncomputable def algPowerIter {I₁ I₂ b I₃ : ℕ} (hb₁ : b ≤ I₁) (X : TubalTensor I₁ I₂ I₃) :
    ∀ (q : ℕ), (1 ≤ q → b ≤ I₂) → TubalTensor I₁ b I₃ → TubalTensor I₁ b I₃
  | 0, _, Q => Q
  | q + 1, hq, Q =>
    let hb₂ : b ≤ I₂ := hq (Nat.succ_pos q)
    algOrth hb₁ (tProd X (algOrth hb₂ (tProd (transposeTensor X)
      (algPowerIter hb₁ X q (fun _ ↦ hb₂) Q))))
@[simp, grind =] theorem algPowerIter_zero {I₁ I₂ b I₃ : ℕ} (hb₁ : b ≤ I₁)
    (X : TubalTensor I₁ I₂ I₃) (hq : 1 ≤ 0 → b ≤ I₂) (Q : TubalTensor I₁ b I₃) :
    algPowerIter hb₁ X 0 hq Q = Q := rfl
theorem isPartiallyOrthogonalTensor_algPowerIter {I₁ I₂ b I₃ : ℕ} (hb₁ : b ≤ I₁)
    (X : TubalTensor I₁ I₂ I₃) :
    ∀ (q : ℕ) (hq : 1 ≤ q → b ≤ I₂) {Q : TubalTensor I₁ b I₃},
      IsPartiallyOrthogonalTensor Q → IsPartiallyOrthogonalTensor (algPowerIter hb₁ X q hq Q)
  | 0, _, _, hQ => hQ
  | _ + 1, _, _, _ => isPartiallyOrthogonalTensor_algOrth hb₁ _
/-- State after `s` iterations of Algorithm 4: accumulated partially orthogonal factor
`Q \in \mathbb{R}^{I_1 \times (s b) \times I_3}`, compressed factor
`B \in \mathbb{R}^{(s b) \times I_2 \times I_3}`, individual blocks `Q_blocks` and `B_blocks`, and
incremental squared residual scalar `E`. -/
structure AlgRRState (I₁ I₂ b I₃ s : ℕ) where
  /-- Accumulated mode-2 block tensor `Q_s = [Q^{(1)}, \dots, Q^{(s)}]`. -/
  Q : TubalTensor I₁ (s * b) I₃
  /-- Accumulated mode-1 block tensor `B_s = [B^{(1)}; \dots; B^{(s)}]`. -/
  B : TubalTensor (s * b) I₂ I₃
  /-- Individual `I_1 \times b \times I_3` blocks `Q^{(1)}, \dots, Q^{(s)}`. -/
  Q_blocks : Fin s → TubalTensor I₁ b I₃
  /-- Individual `b \times I_2 \times I_3` blocks `B^{(1)}, \dots, B^{(s)}`. -/
  B_blocks : Fin s → TubalTensor b I₂ I₃
  /-- Running squared Frobenius residual `E_s`. -/
  E : ℝ
/-- Initial state `Q_0 = []`, `B_0 = []`, `E_0 = \|X\|_F^2` before the main loop of Algorithm 4. -/
noncomputable def algRRInit {I₁ I₂ b I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    AlgRRState I₁ I₂ b I₃ 0 where
  Q := castMode2 (Nat.zero_mul b).symm 0
  B := castMode1 (Nat.zero_mul b).symm 0
  Q_blocks := Fin.elim0
  B_blocks := Fin.elim0
  E := tubalFrobNorm X ^ 2
/-- Gram–Schmidt projection orthogonality `Q_{\mathrm{prev}}^T * (Q_{\mathrm{pre}} -
Q_{\mathrm{prev}} * (Q_{\mathrm{prev}}^T * Q_{\mathrm{pre}})) = 0` for partially orthogonal
`Q_{\mathrm{prev}}`. -/
theorem tProd_transposeTensor_sub_proj_eq_zero {I₁ m b I₃ : ℕ} {Q_prev : TubalTensor I₁ m I₃}
    (hQp : IsPartiallyOrthogonalTensor Q_prev) (Q_pre : TubalTensor I₁ b I₃) :
    tProd (transposeTensor Q_prev) (Q_pre - tProd Q_prev (tProd (transposeTensor Q_prev) Q_pre)) =
      0 := by rw [tProd_sub, ← tProd_assoc, hQp, idTensor_tProd, sub_self]
/-- Single iteration (`s \mapsto s + 1`) of Algorithm 4 (`(s + 1) b \le I_1`), executing residual
sketching `Y_0 = X * \Omega - Q * (B * \Omega)`, `q` stabilized power iterations, Gram–Schmidt
reorthogonalization `W = Q_{\mathrm{pre}} - Q * (Q^T * Q_{\mathrm{pre}})` followed by thin t-QR,
`B_{\mathrm{curr}} = Q_{\mathrm{curr}}^T * X`, mode-2/mode-1 block concatenation, and incremental
error update `E \leftarrow E - \|B_{\mathrm{curr}}\|_F^2`. -/
noncomputable def algRRStep {I₁ I₂ b I₃ s : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (hs : (s + 1) * b ≤ I₁) (Ω : TubalTensor I₂ b I₃)
    (st : AlgRRState I₁ I₂ b I₃ s) (hQp : IsPartiallyOrthogonalTensor st.Q) :
    AlgRRState I₁ I₂ b I₃ (s + 1) :=
  have hb₁ : b ≤ I₁ := by
    have h1 : 1 * b ≤ (s + 1) * b := Nat.mul_le_mul_right b (Nat.succ_pos s); omega
  have hmb : s * b + b ≤ I₁ := by simpa [Nat.succ_mul] using hs
  let Q_pow := algPowerIter hb₁ X q hq
    (algOrth hb₁ (tProd X Ω - tProd st.Q (tProd st.B Ω)))
  let Q_curr := algOrthCompl hmb hQp (tProd_transposeTensor_sub_proj_eq_zero hQp Q_pow)
  let B_curr := tProd (transposeTensor Q_curr) X
  { Q := castMode2 (Nat.succ_mul s b).symm (concatMode2 st.Q Q_curr)
    B := castMode1 (Nat.succ_mul s b).symm (concatMode1 st.B B_curr)
    Q_blocks := Fin.snoc st.Q_blocks Q_curr
    B_blocks := Fin.snoc st.B_blocks B_curr
    E := st.E - tubalFrobNorm B_curr ^ 2 }
/-- Execute `i` iterations of Algorithm 4 (`i \cdot b \le I_1`) from `algRRInit X` using sketch
sequence `\Omega : \mathbb{N} \to \mathbb{R}^{I_2 \times b \times I_3}`, bundled with its invariant
`IsPartiallyOrthogonalTensor st.Q`. -/
noncomputable def algRRIterate {I₁ I₂ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (Ω : ℕ → TubalTensor I₂ b I₃) :
    ∀ (i : ℕ), i * b ≤ I₁ → { st : AlgRRState I₁ I₂ b I₃ i // IsPartiallyOrthogonalTensor st.Q }
  | 0, _ =>
    ⟨algRRInit X, by rw [algRRInit, isPartiallyOrthogonalTensor_castMode2]; ext k r; exact r.elim0⟩
  | s + 1, hs =>
    let prev := algRRIterate X q hq Ω s ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hs)
    ⟨algRRStep X q hq hs (Ω s) prev.1 prev.2, by
      dsimp [algRRStep]; rw [isPartiallyOrthogonalTensor_castMode2]
      exact isPartiallyOrthogonalTensor_concatMode2 prev.2
        (isPartiallyOrthogonalTensor_algOrthCompl _ _ _)
        (tProd_transposeTensor_algOrthCompl_eq_zero _ _ _)⟩
@[simp] theorem algRRIterate_zero_val {I₁ I₂ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (Ω : ℕ → TubalTensor I₂ b I₃) (hi : 0 * b ≤ I₁) :
    (algRRIterate X q hq Ω 0 hi).1 = algRRInit X := rfl
@[simp] theorem algRRIterate_succ_val {I₁ I₂ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (Ω : ℕ → TubalTensor I₂ b I₃) (s : ℕ) (hs : (s + 1) * b ≤ I₁) :
    (algRRIterate X q hq Ω (s + 1) hs).1 =
      algRRStep X q hq hs (Ω s)
        (algRRIterate X q hq Ω s ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hs)).1
        (algRRIterate X q hq Ω s ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hs)).2 := rfl
/-- Structural Theorem 3 for arbitrary mutually orthogonal partially orthogonal block sequences
`Q^{(0)}, \dots, Q^{(i-1)}`: `Q_i = concatBlocksMode2 Q` is partially orthogonal,
`B_i = concatBlocksMode1 B = Q_i^T * X`, and
`\|X - Q_i * B_i\|_F^2 = \|X\|_F^2 - \sum_r \|B_r\|_F^2`. -/
theorem algRR_residual_recurrence_of_orthogonalBlocks {I₁ I₂ i b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q : Fin i → TubalTensor I₁ b I₃}
    (hQ : ∀ r : Fin i, IsPartiallyOrthogonalTensor (Q r))
    (horth : ∀ r₁ r₂ : Fin i, r₁ ≠ r₂ → tProd (transposeTensor (Q r₁)) (Q r₂) = 0) :
    let B : Fin i → TubalTensor b I₂ I₃ := fun r ↦ tProd (transposeTensor (Q r)) X
    let Q_i := concatBlocksMode2 Q
    let B_i := concatBlocksMode1 B
    IsPartiallyOrthogonalTensor Q_i ∧
      B_i = tProd (transposeTensor Q_i) X ∧
      tubalFrobNorm (X - tProd Q_i B_i) ^ 2 =
        tubalFrobNorm X ^ 2 - ∑ r : Fin i, tubalFrobNorm (B r) ^ 2 := by
  intro B Q_i B_i
  have hQi : IsPartiallyOrthogonalTensor Q_i :=
    isPartiallyOrthogonalTensor_concatBlocksMode2 hQ horth
  have hBi : B_i = tProd (transposeTensor Q_i) X := by
    dsimp [B_i, Q_i, B]; rw [transposeTensor_concatBlocksMode2, tProd_concatBlocksMode1_left]
  refine ⟨hQi, hBi, ?_⟩
  rw [hBi, tubalFrobNorm_sub_tProd_proj_sq X hQi, ← hBi, tubalFrobNorm_concatBlocksMode1_sq]

/-- Full Theorem 3 correctness for executable Algorithm 4 (`algRRIterate`): for every step count
`i` with `i \cdot b \le I_1` (and `b \le I_2` if `q \ge 1`), the generated blocks are partially
orthogonal and pairwise t-orthogonal, `Q_i = concatBlocksMode2 Q_blocks`, `B_i = Q_i^T * X`, and
`E_i = \|X - Q_i * B_i\|_F^2 = \|X\|_F^2 - \sum_r \|B_r\|_F^2`. -/
theorem algRRIterate_residual_recurrence {I₁ I₂ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (Ω : ℕ → TubalTensor I₂ b I₃) (i : ℕ) (hi : i * b ≤ I₁) :
    let st := (algRRIterate X q hq Ω i hi).1
    (∀ r : Fin i, IsPartiallyOrthogonalTensor (st.Q_blocks r)) ∧
      (∀ r₁ r₂ : Fin i, r₁ ≠ r₂ →
        tProd (transposeTensor (st.Q_blocks r₁)) (st.Q_blocks r₂) = 0) ∧
      st.Q = concatBlocksMode2 st.Q_blocks ∧
      st.B = concatBlocksMode1 st.B_blocks ∧
      (∀ r : Fin i, st.B_blocks r = tProd (transposeTensor (st.Q_blocks r)) X) ∧
      st.B = tProd (transposeTensor st.Q) X ∧
      st.E = tubalFrobNorm (X - tProd st.Q st.B) ^ 2 ∧
      st.E = tubalFrobNorm X ^ 2 - ∑ r : Fin i, tubalFrobNorm (st.B_blocks r) ^ 2 := by
  induction i with
  | zero =>
    refine ⟨fun r ↦ r.elim0, fun r ↦ r.elim0,
      by ext k i j; exact (j.cast (Nat.zero_mul b)).elim0,
      by ext k r j; exact (r.cast (Nat.zero_mul b)).elim0, fun r ↦ r.elim0,
      by ext k r j; exact (r.cast (Nat.zero_mul b)).elim0,
      by dsimp [algRRInit]; rw [tProd_castMode2_castMode1, tProd_zero, sub_zero],
      by simp [algRRInit]⟩
  | succ s ih =>
    have hs_prev : s * b ≤ I₁ := (Nat.mul_le_mul_right b (Nat.le_succ s)).trans hi
    obtain ⟨hQ_blk, horth_blk, hQ_cat, hB_cat, hB_blk, _, _, hE_sum⟩ := ih hs_prev
    let prev := algRRIterate X q hq Ω s hs_prev
    have hmb : s * b + b ≤ I₁ := by simpa [Nat.succ_mul] using hi
    let hb₁ : b ≤ I₁ := by
      have h1 : 1 * b ≤ (s + 1) * b := Nat.mul_le_mul_right b (Nat.succ_pos s); omega
    let Q_pow := algPowerIter hb₁ X q hq
      (algOrth hb₁ (tProd X (Ω s) - tProd prev.1.Q (tProd prev.1.B (Ω s))))
    let Q_curr := algOrthCompl hmb prev.2 (tProd_transposeTensor_sub_proj_eq_zero prev.2 Q_pow)
    let B_curr := tProd (transposeTensor Q_curr) X
    have hQc_part : IsPartiallyOrthogonalTensor Q_curr :=
      isPartiallyOrthogonalTensor_algOrthCompl hmb prev.2 _
    have hQc_orth_prev : tProd (transposeTensor prev.1.Q) Q_curr = 0 :=
      tProd_transposeTensor_algOrthCompl_eq_zero hmb prev.2 _
    have hQc_orth_blk : ∀ r : Fin s, tProd (transposeTensor (prev.1.Q_blocks r)) Q_curr = 0 := by
      intro r
      rw [hQ_cat, transposeTensor_concatBlocksMode2, tProd_concatBlocksMode1_left] at hQc_orth_prev
      ext k a c; rcases Nat.eq_zero_or_pos b with rfl | _
      · exact a.elim0
      · have hrc : (r : ℕ) * b + a < s * b := by have := r.isLt; have := a.isLt; nlinarith
        simpa [concatBlocksMode1_apply_mul_add] using
          congrFun (congrFun (congrFun hQc_orth_prev k) ⟨(r : ℕ) * b + a, hrc⟩) c
    let next := algRRStep X q hq hi (Ω s) prev.1 prev.2
    have hQ_blocks_all : ∀ r : Fin (s + 1), IsPartiallyOrthogonalTensor (next.Q_blocks r) := by
      intro r; dsimp [next, algRRStep]; refine Fin.lastCases (by simpa using hQc_part)
        (fun r₀ ↦ by rw [Fin.snoc_castSucc]; exact hQ_blk r₀) r
    have horth_all : ∀ r₁ r₂ : Fin (s + 1), r₁ ≠ r₂ →
        tProd (transposeTensor (next.Q_blocks r₁)) (next.Q_blocks r₂) = 0 := by
      intro r₁ r₂ hne; dsimp [next, algRRStep]
      induction r₁ using Fin.lastCases with
      | last =>
        induction r₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast a₂ =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          simpa [transposeTensor_tProd] using congrArg transposeTensor (hQc_orth_blk a₂)
      | cast a₁ =>
        induction r₂ using Fin.lastCases with
        | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hQc_orth_blk a₁
        | cast a₂ =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact horth_blk a₁ a₂ fun h ↦ hne (by rw [h])
    have hQ_cat_next : next.Q = concatBlocksMode2 next.Q_blocks := by
      dsimp [next, algRRStep]
      have hsucc := concatBlocksMode2_succ (Fin.snoc prev.1.Q_blocks Q_curr)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsucc; rw [← hQ_cat] at hsucc
      ext k i j; rw [castMode2_apply]
      simpa using (congrFun (congrFun (congrFun hsucc k) i) (Fin.cast (Nat.succ_mul s b) j)).symm
    have hB_cat_next : next.B = concatBlocksMode1 next.B_blocks := by
      dsimp [next, algRRStep]
      have hsucc := concatBlocksMode1_succ (Fin.snoc prev.1.B_blocks B_curr)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsucc; rw [← hB_cat] at hsucc
      ext k i j; rw [castMode1_apply]
      simpa using (congrFun (congrFun (congrFun hsucc k) (Fin.cast (Nat.succ_mul s b) i)) j).symm
    have hB_blk_next : ∀ r : Fin (s + 1),
        next.B_blocks r = tProd (transposeTensor (next.Q_blocks r)) X := fun r ↦ by
      dsimp [next, algRRStep]; refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last])
        (fun r₀ ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hB_blk r₀) r
    obtain ⟨_, hBi_eq, hEi_formula⟩ :=
      algRR_residual_recurrence_of_orthogonalBlocks X hQ_blocks_all horth_all
    have hB_eq_next : next.B = tProd (transposeTensor next.Q) X := by
      rw [hQ_cat_next, hB_cat_next, funext hB_blk_next]; exact hBi_eq
    have hE_sum_next : next.E =
        tubalFrobNorm X ^ 2 - ∑ r : Fin (s + 1), tubalFrobNorm (next.B_blocks r) ^ 2 := by
      dsimp [next, algRRStep]; rw [hE_sum, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
    have hE_res_next : next.E = tubalFrobNorm (X - tProd next.Q next.B) ^ 2 := by
      rw [hE_sum_next, hQ_cat_next, hB_cat_next, funext hB_blk_next, hEi_formula]
    exact ⟨hQ_blocks_all, horth_all, hQ_cat_next, hB_cat_next, hB_blk_next, hB_eq_next,
      hE_res_next, hE_sum_next⟩
/-- One-step error recurrence `E_{s + 1} = E_s - \|B^{(s + 1)}\|_F^2` of `algRRIterate` when
`(s + 1) b \le I_1`. -/
theorem algRRIterate_E_succ {I₁ I₂ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (q : ℕ) (hq : 1 ≤ q → b ≤ I₂)
    (Ω : ℕ → TubalTensor I₂ b I₃) (s : ℕ) (hs : (s + 1) * b ≤ I₁) :
    let hs_prev : s * b ≤ I₁ := (Nat.mul_le_mul_right b (Nat.le_succ s)).trans hs
    let st_prev := (algRRIterate X q hq Ω s hs_prev).1
    let st_next := (algRRIterate X q hq Ω (s + 1) hs).1
    st_next.E = st_prev.E - tubalFrobNorm (st_next.B_blocks (Fin.last s)) ^ 2 := by
  change (algRRStep X q hq hs (Ω s) _ _).E =
    (algRRIterate X q hq Ω s ((Nat.mul_le_mul_right b (Nat.le_succ s)).trans hs)).1.E -
      tubalFrobNorm ((algRRStep X q hq hs (Ω s) _ _).B_blocks (Fin.last s)) ^ 2
  dsimp [algRRStep]; rw [Fin.snoc_last]
/-- Standing-assumption counterexample on `3 \times 3 \times 3` tensors (`I₁ = I₂ = I₃ = 3`,
`b = 2 < \min(I₁, I₂)`, `ε = 1 / 2`) when `i \cdot b > I₁` (`i = 2`, `i \cdot b = 4 > 3`): for
`X = idTensor 3 3` (`\|X\|_F^2 = 3`), at `i = 1` every partially orthogonal block `Q^{(1)}` gives
`E_1 = 1 \ge \varepsilon^2 = 1 / 4` (so Algorithm 4 does not terminate at `i = 1`), yet at `i = 2`
*no* partially orthogonal blocks `Q^{(1)}, Q^{(2)} \in \mathbb{R}^{3 \times 2 \times 3}` can satisfy
`\|X - Q_2 * B_2\|_F^2 = E_1 - \|B^{(2)}\|_F^2`. -/
theorem not_algRR_residual_recurrence_of_lt_mul :
    let X : TubalTensor 3 3 3 := idTensor 3 3
    let eps : ℝ := 1 / 2
    ∀ Q₁ Q₂ : TubalTensor 3 2 3,
      IsPartiallyOrthogonalTensor Q₁ → IsPartiallyOrthogonalTensor Q₂ →
        let B₁ := tProd (transposeTensor Q₁) X
        let B₂ := tProd (transposeTensor Q₂) X
        let E₁ := tubalFrobNorm (X - tProd Q₁ B₁) ^ 2
        let Q_two := concatMode2 Q₁ Q₂
        let B_two := concatMode1 B₁ B₂
        eps ^ 2 ≤ E₁ ∧
          tubalFrobNorm (X - tProd Q_two B_two) ^ 2 ≠ E₁ - tubalFrobNorm B₂ ^ 2 := by
  intro X eps Q₁ Q₂ hQ₁ hQ₂ B₁ B₂ E₁ Q_two B_two
  have hnorm_part (Q : TubalTensor 3 2 3) (hQ : IsPartiallyOrthogonalTensor Q) :
      tubalFrobNorm Q ^ 2 = 2 := by
    have htr0 : ((tProd (transposeTensor Q) Q) 0).trace = 2 := by
      simpa [idTensor_slice] using congrArg Matrix.trace (congrFun hQ 0)
    rw [tProd_slice, Matrix.trace_sum] at htr0
    rw [tubalFrobNorm_sq, tubalInner_eq_sum_slices, ← htr0]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (0 : Fin 3) - d = -d from zero_sub d]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transposeTensor_apply,
      neg_neg]
    rw [Finset.sum_comm]
  have hX_norm : tubalFrobNorm X ^ 2 = 3 := by
    simp [X, tubalFrobNorm_sq, tubalInner_eq_sum_slices, Fin.sum_univ_three, idTensor_slice]
    norm_num
  have hB₁_norm : tubalFrobNorm B₁ ^ 2 = 2 := by
    dsimp [B₁, X]; rw [tProd_idTensor, tubalFrobNorm_transposeTensor]; exact hnorm_part Q₁ hQ₁
  have hB₂_norm : tubalFrobNorm B₂ ^ 2 = 2 := by
    dsimp [B₂, X]; rw [tProd_idTensor, tubalFrobNorm_transposeTensor]; exact hnorm_part Q₂ hQ₂
  have hE₁ : E₁ = 1 := by
    dsimp [E₁]; rw [tubalFrobNorm_sub_tProd_proj_sq X hQ₁, hX_norm]
    change 3 - tubalFrobNorm B₁ ^ 2 = 1; rw [hB₁_norm]; norm_num
  refine ⟨by rw [hE₁]; norm_num [eps], ?_⟩
  have hrhs : E₁ - tubalFrobNorm B₂ ^ 2 = -1 := by rw [hE₁, hB₂_norm]; norm_num
  linarith [sq_nonneg (tubalFrobNorm (X - tProd Q_two B_two))]
/-! ### 4. Precise Tubal Rank Selection (Algorithm 5) -/
/-- Retain the first `j` horizontal slices (`0, \dots, j - 1`) of `B \in
\mathbb{R}^{b \times I_2 \times I_3}`, removing rows `j + 1 : b` in 1-based indexing. -/
def takeMode1 {b I₂ I₃ : ℕ} (j : ℕ) (hj : j ≤ b) (B : TubalTensor b I₂ I₃) :
    TubalTensor j I₂ I₃ := fun k ↦ (B k).submatrix (Fin.castLE hj) id
@[simp, grind =] theorem takeMode1_apply {b I₂ I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    (B : TubalTensor b I₂ I₃) (k : Fin I₃) (r : Fin j) (c : Fin I₂) :
    takeMode1 j hj B k r c = B k (Fin.castLE hj r) c := rfl
/-- Retain the first `j` lateral slices (`0, \dots, j - 1`) of `Q \in
\mathbb{R}^{I_1 \times b \times I_3}`, removing columns `j + 1 : b` in 1-based indexing. -/
def takeMode2 {I₁ b I₃ : ℕ} (j : ℕ) (hj : j ≤ b) (Q : TubalTensor I₁ b I₃) :
    TubalTensor I₁ j I₃ := fun k ↦ (Q k).submatrix id (Fin.castLE hj)
@[simp, grind =] theorem takeMode2_apply {I₁ b I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    (Q : TubalTensor I₁ b I₃) (k : Fin I₃) (r : Fin I₁) (c : Fin j) :
    takeMode2 j hj Q k r c = Q k r (Fin.castLE hj c) := rfl
@[simp] theorem transposeTensor_takeMode2 {I₁ b I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    (Q : TubalTensor I₁ b I₃) :
    transposeTensor (takeMode2 j hj Q) = takeMode1 j hj (transposeTensor Q) := by ext; rfl
/-- Retaining the first `j` lateral slices of a partially orthogonal tensor preserves
`IsPartiallyOrthogonalTensor`. -/
theorem isPartiallyOrthogonalTensor_takeMode2 {I₁ b I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    {Q : TubalTensor I₁ b I₃} (hQ : IsPartiallyOrthogonalTensor Q) :
    IsPartiallyOrthogonalTensor (takeMode2 j hj Q) := by
  rw [isPartiallyOrthogonalTensor_iff]; ext k r c
  have hrc := congrFun (congrFun (congrFun hQ k) (Fin.castLE hj r)) (Fin.castLE hj c)
  by_cases hk : (k : ℕ) = 0 <;>
    simpa [tProd_apply, idTensor_slice, hk, Matrix.one_apply, Fin.castLE_inj] using hrc
/-- Retaining the first `j` horizontal slices of `Q^T * X` equals `(takeMode2 j hj Q)^T * X`. -/
theorem takeMode1_tProd_transposeTensor {I₁ I₂ b I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    (Q : TubalTensor I₁ b I₃) (X : TubalTensor I₁ I₂ I₃) :
    takeMode1 j hj (tProd (transposeTensor Q) X) =
      tProd (transposeTensor (takeMode2 j hj Q)) X := by ext; simp [tProd_apply]
/-- Squared Frobenius norm of `takeMode1 j hj B` equals the sum of squared Frobenius norms of the
first `j` horizontal `rowSlice` sub-tensors of `B`. -/
theorem tubalFrobNorm_takeMode1_sq {b I₂ I₃ : ℕ} (j : ℕ) (hj : j ≤ b)
    (B : TubalTensor b I₂ I₃) :
    tubalFrobNorm (takeMode1 j hj B) ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < j), tubalFrobNorm (rowSlice B r) ^ 2 := by
  simp only [tubalFrobNorm_sq, tubalInner_def, Fin.sum_univ_one, rowSlice_apply, takeMode1_apply]
  have himg : Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < j) =
      Finset.univ.image (Fin.castLE hj) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, Fin.ext rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.isLt⟩
  rw [himg, Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hj h]
/-- Appending the first `j` lateral slices of a t-orthogonal partially orthogonal block `Q_curr` to
`Q_prev` preserves `IsPartiallyOrthogonalTensor`. -/
theorem isPartiallyOrthogonalTensor_concatMode2_takeMode2 {I₁ R₀ b I₃ : ℕ}
    (j : ℕ) (hj : j ≤ b) {Q_prev : TubalTensor I₁ R₀ I₃} {Q_curr : TubalTensor I₁ b I₃}
    (hQp : IsPartiallyOrthogonalTensor Q_prev) (hQc : IsPartiallyOrthogonalTensor Q_curr)
    (horth : tProd (transposeTensor Q_prev) Q_curr = 0) :
    IsPartiallyOrthogonalTensor (concatMode2 Q_prev (takeMode2 j hj Q_curr)) := by
  refine isPartiallyOrthogonalTensor_concatMode2 hQp
    (isPartiallyOrthogonalTensor_takeMode2 j hj hQc) ?_
  ext k r c
  simpa [tProd_apply] using congrFun (congrFun (congrFun horth k) r) (Fin.castLE hj c)
/-- Exact horizontal-slice residual identity and tubal rank bound for Algorithm 5: trimming
`Q_curr` and `B_curr = Q_curr^T * X` to their first `j` slices yields `tubalRank (Q_sel * B_sel)
\le R₀ + j`, Fourier slice ranks `\le R₀ + j`, and squared residual
`\|X - Q_{\mathrm{sel}} * B_{\mathrm{sel}}\|_F^2 = E_{\mathrm{prev}} -
\sum_{r < j} \|B_{\mathrm{curr}}(r, :, :)\|_F^2`. -/
theorem tubalFrobNorm_sub_tProd_rankSel_sq {I₁ I₂ R₀ b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (j : ℕ) (hj : j ≤ b)
    {Q_prev : TubalTensor I₁ R₀ I₃} {Q_curr : TubalTensor I₁ b I₃}
    (hQp : IsPartiallyOrthogonalTensor Q_prev) (hQc : IsPartiallyOrthogonalTensor Q_curr)
    (horth : tProd (transposeTensor Q_prev) Q_curr = 0) :
    let B_prev := tProd (transposeTensor Q_prev) X; let B_curr := tProd (transposeTensor Q_curr) X
    let Q_sel := concatMode2 Q_prev (takeMode2 j hj Q_curr)
    let B_sel := concatMode1 B_prev (takeMode1 j hj B_curr)
    IsPartiallyOrthogonalTensor Q_sel ∧ B_sel = tProd (transposeTensor Q_sel) X ∧
      tubalRank (tProd Q_sel B_sel) ≤ R₀ + j ∧
      (∀ k : Fin I₃, (fftTensor (tProd Q_sel B_sel) k).rank ≤ R₀ + j) ∧
      tubalFrobNorm (X - tProd Q_sel B_sel) ^ 2 = tubalFrobNorm (X - tProd Q_prev B_prev) ^ 2 -
        ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < j),
          tubalFrobNorm (rowSlice B_curr r) ^ 2 := by
  intro B_prev B_curr Q_sel B_sel
  have hQsel : IsPartiallyOrthogonalTensor Q_sel :=
    isPartiallyOrthogonalTensor_concatMode2_takeMode2 j hj hQp hQc horth
  have hBsel : B_sel = tProd (transposeTensor Q_sel) X := by
    dsimp [B_sel, Q_sel, B_prev, B_curr]
    rw [transposeTensor_concatMode2, tProd_concatMode1_left, takeMode1_tProd_transposeTensor]
  refine ⟨hQsel, hBsel, tubalRank_tProd_le_inner Q_sel B_sel, fun k ↦ ?_, ?_⟩
  · exact (rank_fftTensor_le_tubalRank _ k).trans (tubalRank_tProd_le_inner Q_sel B_sel)
  · rw [hBsel, tubalFrobNorm_sub_tProd_proj_sq X hQsel, ← hBsel, tubalFrobNorm_concatMode1_sq,
      tubalFrobNorm_takeMode1_sq, tubalFrobNorm_sub_tProd_proj_sq X hQp]; ring
/-- Constructive rank-selection index `j \in \{0, \dots, b\}` for Algorithm 5, returning the least
`j \le b` such that `E_{\mathrm{prev}} - \sum_{r < j} \|B_{\mathrm{curr}}(r, :, :)\|_F^2 <
\varepsilon^2` (and `b` if none `< b` satisfies the strict bound). -/
noncomputable def preciseTubalRankJ {b I₂ I₃ : ℕ} (E_prev eps : ℝ)
    (B_curr : TubalTensor b I₂ I₃) : ℕ := by
  classical
  exact if h : ∃ j, j ≤ b ∧ E_prev - ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < j),
      tubalFrobNorm (rowSlice B_curr r) ^ 2 < eps ^ 2 then Nat.find h else b
/-- Correctness and minimality of Algorithm 5 (`preciseTubalRankJ`): whenever the stopping guard
`E_{\mathrm{prev}} - \|B_{\mathrm{curr}}\|_F^2 < \varepsilon^2` holds at iteration `i \ge 1`,
`j = preciseTubalRankJ E_prev eps B_curr` satisfies `j \le b`, `1 \le j` when `\varepsilon^2 \le
E_{\mathrm{prev}}`, `(if j < b then (i - 1) b + j else i b) = (i - 1) b + j`,
`tubalRank (Q_sel * B_sel) ≤ (i - 1) b + j`, strict residual bound
`\|X - Q_{\mathrm{sel}} * B_{\mathrm{sel}}\|_F < \varepsilon` (for `\varepsilon > 0`), and
minimality for all `j' < j`. -/
theorem preciseTubalRank_spec {I₁ I₂ b I₃ i : ℕ} (hi : 1 ≤ i) (X : TubalTensor I₁ I₂ I₃) (eps : ℝ)
    {Q_prev : TubalTensor I₁ ((i - 1) * b) I₃} {Q_curr : TubalTensor I₁ b I₃}
    (hQp : IsPartiallyOrthogonalTensor Q_prev) (hQc : IsPartiallyOrthogonalTensor Q_curr)
    (horth : tProd (transposeTensor Q_prev) Q_curr = 0)
    (hstop : tubalFrobNorm (X - tProd Q_prev (tProd (transposeTensor Q_prev) X)) ^ 2 -
      tubalFrobNorm (tProd (transposeTensor Q_curr) X) ^ 2 < eps ^ 2) :
    let B_prev := tProd (transposeTensor Q_prev) X; let B_curr := tProd (transposeTensor Q_curr) X
    let E_prev := tubalFrobNorm (X - tProd Q_prev B_prev) ^ 2
    let j := preciseTubalRankJ E_prev eps B_curr
    ∃ hj : j ≤ b,
      (eps ^ 2 ≤ E_prev → 1 ≤ j) ∧
      (if j < b then (i - 1) * b + j else i * b) = (i - 1) * b + j ∧
      (∀ j' < j, eps ^ 2 ≤ E_prev - ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < j'),
        tubalFrobNorm (rowSlice B_curr r) ^ 2) ∧
      let Q_sel := concatMode2 Q_prev (takeMode2 j hj Q_curr)
      let B_sel := concatMode1 B_prev (takeMode1 j hj B_curr)
      tubalRank (tProd Q_sel B_sel) ≤ (i - 1) * b + j ∧
      tubalFrobNorm (X - tProd Q_sel B_sel) ^ 2 < eps ^ 2 ∧
        (0 < eps → tubalFrobNorm (X - tProd Q_sel B_sel) < eps) := by
  classical
  intro B_prev B_curr E_prev j
  let P : ℕ → Prop := fun m ↦ m ≤ b ∧
    E_prev - ∑ r ∈ Finset.univ.filter (fun r : Fin b ↦ (r : ℕ) < m),
      tubalFrobNorm (rowSlice B_curr r) ^ 2 < eps ^ 2
  have hex : ∃ m, P m := ⟨b, le_rfl, by
    rw [Finset.filter_true_of_mem fun (r : Fin b) _ ↦ r.isLt, sum_tubalFrobNorm_rowSlice_sq]
    exact hstop⟩
  have hj_eq : j = Nat.find hex := by
    dsimp [j, preciseTubalRankJ]; split_ifs with h
    · exact Nat.find_congr' Iff.rfl
    · exact absurd hex h
  have hjP : P j := hj_eq ▸ Nat.find_spec hex
  refine ⟨hjP.1, fun hge ↦ ?_, ?_, fun j' hj' ↦ ?_, ?_⟩
  · by_contra hlt1; have h0 := hjP.2; rw [show j = 0 by omega] at h0; simp at h0; linarith
  · split_ifs with hlt; · rfl
    · rw [le_antisymm hjP.1 (not_lt.mp hlt), ← Nat.succ_mul]; congr 1; omega
  · have hnot : ¬ P j' := Nat.find_min hex (hj_eq ▸ hj')
    by_contra hlt; exact hnot ⟨hj'.le.trans hjP.1, not_le.mp hlt⟩
  · obtain ⟨_, _, htrk, _, hres⟩ := tubalFrobNorm_sub_tProd_rankSel_sq X j hjP.1 hQp hQc horth
    have hsq_lt : tubalFrobNorm (X - tProd (concatMode2 Q_prev (takeMode2 j hjP.1 Q_curr))
        (concatMode1 B_prev (takeMode1 j hjP.1 B_curr))) ^ 2 < eps ^ 2 := by rw [hres]; exact hjP.2
    refine ⟨htrk, hsq_lt, fun heps ↦ ?_⟩
    by_contra hge; linarith [pow_le_pow_left₀ heps.le (not_lt.mp hge) 2]
/-- End-to-end two-stage t-SVD recovery from `(Q_sel, B_sel = Q_sel^T * X)` with
`\|X - Q_{\mathrm{sel}} * B_{\mathrm{sel}}\|_F < \varepsilon`: `truncatedTSVDFactors` on `B_sel` at
`\min(R, I_2)` yields a compact t-SVD of `Q_{\mathrm{sel}} * B_{\mathrm{sel}}` with `< \varepsilon`
Frobenius error. -/
theorem exists_isCompactTSVD_of_fixedPrecision {I₁ I₂ R I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) {Q_sel : TubalTensor I₁ R I₃} {eps : ℝ}
    (hQ : IsPartiallyOrthogonalTensor Q_sel)
    (heps : tubalFrobNorm (X - tProd Q_sel (tProd (transposeTensor Q_sel) X)) < eps) :
    let B_sel := tProd (transposeTensor Q_sel) X
    let f := truncatedTSVDFactors B_sel (min R I₂) le_rfl
    IsCompactTSVD (tProd Q_sel B_sel) (tProd Q_sel f.1) f.2.1 f.2.2 ∧
      tubalRank (tProd Q_sel B_sel) ≤ min R I₂ ∧
      tubalFrobNorm (X - tProd (tProd (tProd Q_sel f.1) f.2.1) (transposeTensor f.2.2)) < eps := by
  intro B_sel f
  have hc := (isCompactTSVD_truncatedTSVDFactors B_sel (min R I₂) le_rfl).1
  rw [truncatedTSVD_eq_self_of_tubalRank_le (tubalRank_le_min B_sel)] at hc
  have hcomp := isCompactTSVD_tProd_left hQ hc
  exact ⟨hcomp, (tubalRank_tProd_le_right Q_sel B_sel).trans (tubalRank_le_min B_sel),
    by rw [← hcomp.2.2.2]; exact heps⟩
/-! ### 5. Complexity Ratios, Synthetic Benchmarks, and Intended-Domain Witness -/
/-- Compression ratio `(\text{original parameter count}) / (\text{compressed parameter count})`. -/
noncomputable def compressionRatio (origParams compressedParams : ℕ) : ℝ :=
  (origParams : ℝ) / (compressedParams : ℝ)
theorem compressionRatio_def (origParams compressedParams : ℕ) :
    compressionRatio origParams compressedParams = (origParams : ℝ) / (compressedParams : ℝ) := rfl
theorem compressionRatio_pos {origParams compressedParams : ℕ}
    (horig : 0 < origParams) (hcomp : 0 < compressedParams) :
    0 < compressionRatio origParams compressedParams :=
  div_pos (Nat.cast_pos.mpr horig) (Nat.cast_pos.mpr hcomp)
theorem one_lt_compressionRatio {origParams compressedParams : ℕ}
    (hcomp : 0 < compressedParams) (hlt : compressedParams < origParams) :
    1 < compressionRatio origParams compressedParams := by
  rw [compressionRatio_def, one_lt_div (Nat.cast_pos.mpr hcomp)]; exact_mod_cast hlt
/-- Dominant sketching cost `I_1 I_2 I_3 b` vs deterministic truncated t-SVD term
`I_1 I_2 I_3 \min(I_1, I_2)` when `b < \min(I_1, I_2)`. -/
theorem randomized_sketch_cost_lt_deterministic {I₁ I₂ I₃ b : ℕ}
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hb : b < min I₁ I₂) :
    I₁ * I₂ * I₃ * b < I₁ * I₂ * I₃ * min I₁ I₂ :=
  Nat.mul_lt_mul_of_pos_left hb (Nat.mul_pos (Nat.mul_pos hI₁ hI₂) hI₃)
/-- Fast polynomial-decay f-diagonal middle tensor `S \in \mathbb{R}^{n \times n \times n}`
(Example 1, Case II), with diagonal entries `1` for `r < R` and `(r - R + 2)^{-2}` for `r \ge R`. -/
noncomputable def fastPolyDecayMiddleTensor (n R : ℕ) : TubalTensor n n n := fun _ ↦
  Matrix.diagonal fun r ↦ if (r : ℕ) < R then 1 else ((r : ℕ) - R + 2 : ℝ) ^ (-2 : ℤ)
theorem isFDiagonalTensor_fastPolyDecayMiddleTensor (n R : ℕ) :
    IsFDiagonalTensor (fastPolyDecayMiddleTensor n R) := by
  rw [isFDiagonalTensor_square_iff]; intro _; exact Matrix.isDiag_diagonal _
theorem fastPolyDecayMiddleTensor_diag_pos (n R : ℕ) (k r : Fin n) :
    0 < fastPolyDecayMiddleTensor n R k r r := by
  simp only [fastPolyDecayMiddleTensor, Matrix.diagonal_apply_eq]; split_ifs with hlt
  · exact zero_lt_one
  · have hsub : (0 : ℝ) ≤ (r : ℕ) - (R : ℝ) := sub_nonneg.mpr (by exact_mod_cast not_lt.mp hlt)
    exact zpow_pos (by linarith) (-2 : ℤ)
/-- Fast exponential-decay f-diagonal middle tensor `S \in \mathbb{R}^{n \times n \times n}`
(Example 1, Case III), with diagonal entries `1` for `r < R` and `10^{-(r - R + 1)}` for
`r \ge R`. -/
noncomputable def fastExpDecayMiddleTensor (n R : ℕ) : TubalTensor n n n := fun _ ↦
  Matrix.diagonal fun r : Fin n ↦
    if (r : ℕ) < R then (1 : ℝ) else (10 : ℝ) ^ (-(((r : ℕ) - R + 1 : ℕ) : ℤ))
theorem isFDiagonalTensor_fastExpDecayMiddleTensor (n R : ℕ) :
    IsFDiagonalTensor (fastExpDecayMiddleTensor n R) := by
  rw [isFDiagonalTensor_square_iff]; intro _; exact Matrix.isDiag_diagonal _
theorem fastExpDecayMiddleTensor_diag_pos (n R : ℕ) (k r : Fin n) :
    0 < fastExpDecayMiddleTensor n R k r r := by
  simp only [fastExpDecayMiddleTensor, Matrix.diagonal_apply_eq]; split_ifs
  · exact zero_lt_one
  · exact zpow_pos (by norm_num) _
/-- Synthetic noisy low-tubal-rank tensor `X = U * S * V^T + \delta (\|Y\|_F^{-1} Y)`
(Example 1). -/
noncomputable def noisySyntheticTensor {I₁ I₂ R I₃ : ℕ}
    (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃)
    (δ : ℝ) (Y : TubalTensor I₁ I₂ I₃) : TubalTensor I₁ I₂ I₃ :=
  tProd (tProd U S) (transposeTensor V) + δ • ((tubalFrobNorm Y)⁻¹ • Y)
theorem noisySyntheticTensor_def {I₁ I₂ R I₃ : ℕ}
    (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃)
    (δ : ℝ) (Y : TubalTensor I₁ I₂ I₃) :
    noisySyntheticTensor U S V δ Y =
      tProd (tProd U S) (transposeTensor V) + δ • ((tubalFrobNorm Y)⁻¹ • Y) := rfl
/-- When `Y \ne 0` and `0 \le \delta`, `\|X - U * S * V^T\|_F = \delta`. -/
theorem tubalFrobNorm_noisySyntheticTensor_sub {I₁ I₂ R I₃ : ℕ}
    (U : TubalTensor I₁ R I₃) (S : TubalTensor R R I₃) (V : TubalTensor I₂ R I₃)
    {δ : ℝ} (hδ : 0 ≤ δ) {Y : TubalTensor I₁ I₂ I₃} (hY : Y ≠ 0) :
    tubalFrobNorm (noisySyntheticTensor U S V δ Y - tProd (tProd U S) (transposeTensor V)) = δ := by
  have hnorm_ne : tubalFrobNorm Y ≠ 0 := mt tubalFrobNorm_eq_zero_iff.mp hY
  have hnorm_pos : 0 < tubalFrobNorm Y := lt_of_le_of_ne (tubalFrobNorm_nonneg Y) (Ne.symm hnorm_ne)
  rw [noisySyntheticTensor_def, add_sub_cancel_left, tubalFrobNorm_smul, tubalFrobNorm_smul,
    abs_of_nonneg hδ, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_ne, mul_one]
/-- Synthetic 1-based Hilbert third-order tensor `X(i, j, k) = 1 / ((i + 1) + (j + 1) + (k + 1))`
(Example 2, Case I). -/
noncomputable def hilbertTubalTensor (n : ℕ) : TubalTensor n n n := fun k ↦
  Matrix.of fun i j ↦ 1 / (((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ) + ((k : ℕ) + 1 : ℝ))
@[simp, grind =] theorem hilbertTubalTensor_apply (n : ℕ) (k i j : Fin n) :
    hilbertTubalTensor n k i j =
      1 / (((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ) + ((k : ℕ) + 1 : ℝ)) := rfl
theorem hilbertTubalTensor_pos_and_le (n : ℕ) (k i j : Fin n) :
    0 < hilbertTubalTensor n k i j ∧ hilbertTubalTensor n k i j ≤ 1 / 3 := by
  have hi : (1 : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast Nat.succ_pos i.1
  have hj : (1 : ℝ) ≤ (j : ℕ) + 1 := by exact_mod_cast Nat.succ_pos j.1
  have hk : (1 : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast Nat.succ_pos k.1
  rw [hilbertTubalTensor_apply]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
/-- Synthetic square-root Hilbert third-order tensor
`X(i, j, k) = 1 / (\sqrt{i + 1} + \sqrt{j + 1} + \sqrt{k + 1})^2` (Example 2, Case II). -/
noncomputable def sqrtHilbertTubalTensor (n : ℕ) : TubalTensor n n n := fun k ↦
  Matrix.of fun i j ↦
    1 / (Real.sqrt ((i : ℕ) + 1) + Real.sqrt ((j : ℕ) + 1) + Real.sqrt ((k : ℕ) + 1)) ^ 2
@[simp, grind =] theorem sqrtHilbertTubalTensor_apply (n : ℕ) (k i j : Fin n) :
    sqrtHilbertTubalTensor n k i j =
      1 / (Real.sqrt ((i : ℕ) + 1) + Real.sqrt ((j : ℕ) + 1) + Real.sqrt ((k : ℕ) + 1)) ^ 2 := rfl
theorem sqrtHilbertTubalTensor_pos_and_rpow_eq (n : ℕ) (k i j : Fin n) :
    0 < sqrtHilbertTubalTensor n k i j ∧ sqrtHilbertTubalTensor n k i j =
      1 / ((((i : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ) + ((j : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ) +
        ((k : ℕ) + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))) := by
  rw [sqrtHilbertTubalTensor_apply, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hi : 0 < Real.sqrt ((i : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hj : 0 < Real.sqrt ((j : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hk : 0 < Real.sqrt ((k : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨div_pos one_pos (sq_pos_of_pos (by linarith)), rfl⟩
/-- Joint intended-domain non-vacuity witness on genuine `4 \times 3 \times 3` tensors (`b = 1`,
`i = 2`, `q = 1`) with nonzero first-slice sketches `\Omega_0, \Omega_1`, verifying
`IsPartiallyOrthogonalTensor`, Theorem 2, Theorem 3 with `0 < E_2 < \|X\|_F^2`, Algorithm 5
rank selection `\|X - Q_{\mathrm{sel}} * B_{\mathrm{sel}}\|_F < \varepsilon`, and `tubalRank \le
2`. -/
theorem fixedPrecision_intended_domain_witness_4x3x3 :
    ∃ (X : TubalTensor 4 3 3) (Ω : ℕ → TubalTensor 3 1 3) (eps : ℝ),
      X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ Ω 0 0 ≠ 0 ∧ Ω 1 0 ≠ 0 ∧
      (∀ s (k : Fin 3), (k : ℕ) ≠ 0 → Ω s k = 0) ∧ 0 < eps ∧
      let hq : 1 ≤ 1 → 1 ≤ 3 := fun _ ↦ by decide
      let hi₁ : 1 * 1 ≤ 4 := (by decide); let hi₂ : 2 * 1 ≤ 4 := (by decide)
      let st₁ := (algRRIterate X 1 hq Ω 1 hi₁).1; let st₂ := (algRRIterate X 1 hq Ω 2 hi₂).1
      IsPartiallyOrthogonalTensor st₂.Q ∧ st₂.B = tProd (transposeTensor st₂.Q) X ∧
      st₂.E = tubalFrobNorm (X - tProd st₂.Q st₂.B) ^ 2 ∧
      st₂.E = st₁.E - tubalFrobNorm (st₂.B_blocks (Fin.last 1)) ^ 2 ∧
      0 < st₂.E ∧ st₂.E < tubalFrobNorm X ^ 2 ∧
      ∃ (j : ℕ) (hj : j ≤ 1),
        let Q_prev : TubalTensor 4 ((2 - 1) * 1) 3 := st₁.Q
        let Q_curr : TubalTensor 4 1 3 := st₂.Q_blocks (Fin.last 1)
        let Q_sel := concatMode2 Q_prev (takeMode2 j hj Q_curr)
        let B_sel := concatMode1 (tProd (transposeTensor Q_prev) X)
          (takeMode1 j hj (tProd (transposeTensor Q_curr) X))
        IsPartiallyOrthogonalTensor Q_sel ∧ tubalRank (tProd Q_sel B_sel) ≤ 2 ∧
        tubalFrobNorm (X - tProd Q_sel B_sel) < eps := by
  let X : TubalTensor 4 3 3 := fun
    | 0 => Matrix.of fun | 0, 0 => 4 | 1, 1 => 4 | 2, 2 => 4 | _, _ => 0
    | 1 => Matrix.of fun | 3, 0 => 1 | _, _ => 0
    | 2 => Matrix.of fun | 3, 1 => 1 | _, _ => 0
  let Ω : ℕ → TubalTensor 3 1 3 := fun s ↦
    firstSliceRandomTensor (Matrix.of fun i _ ↦ if (i : ℕ) = s % 3 then 1 else 0) 3
  let hq : 1 ≤ 1 → 1 ≤ 3 := fun _ ↦ by decide
  let hi₁ : 1 * 1 ≤ 4 := (by decide); let hi₂ : 2 * 1 ≤ 4 := (by decide)
  let st₁ := (algRRIterate X 1 hq Ω 1 hi₁).1; let st₂ := (algRRIterate X 1 hq Ω 2 hi₂).1
  have hQ₁_part := (algRRIterate X 1 hq Ω 1 hi₁).2
  have hQ₂_part := (algRRIterate X 1 hq Ω 2 hi₂).2
  obtain ⟨hQ_blk, horth_blk, _, _, hB_blk, hB₂_eq, hE₂_res, hE₂_sum⟩ :=
    algRRIterate_residual_recurrence X 1 hq Ω 2 hi₂
  obtain ⟨_, _, _, _, _, hB₁_eq, hE₁_res, _⟩ := algRRIterate_residual_recurrence X 1 hq Ω 1 hi₁
  have hE_step : st₂.E = st₁.E - tubalFrobNorm (st₂.B_blocks (Fin.last 1)) ^ 2 :=
    algRRIterate_E_succ X 1 hq Ω 1 hi₂
  have hX0_fft : fftTensor X 0 = Matrix.of fun
      | 0, 0 => 4 | 1, 1 => 4 | 2, 2 => 4 | 3, 0 => 1 | 3, 1 => 1 | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fftTensor_apply, Fin.sum_univ_three, X]
  have hX0_rank : (fftTensor X 0).rank = 3 := by
    apply le_antisymm (by simpa using (fftTensor X 0).rank_le_card_width)
    have hinj : Function.Injective (fftTensor X 0).mulVecLin := fun u v huv ↦ by
      have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
      rw [hX0_fft] at h0 h1 h2
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply] at h0 h1 h2; ext j; fin_cases j <;> simp_all
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hE₂_pos : 0 < st₂.E := by
    rw [hE₂_res]; refine sq_pos_of_pos (lt_of_le_of_ne (tubalFrobNorm_nonneg _)
      (Ne.symm (mt tubalFrobNorm_eq_zero_iff.mp fun hzero ↦ ?_)))
    have hrk : (fftTensor X 0).rank ≤ 2 := by
      rw [sub_eq_zero.mp hzero, fftTensor_tProd]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa [-algRRIterate_succ_val] using (fftTensor st₂.Q 0).rank_le_card_width)
    omega
  have hB₂_ne : st₂.B ≠ 0 := fun hB0 ↦ by
    have hmul : (fftTensor st₂.Q 0)ᴴ * fftTensor X 0 = 0 := by
      have h0 := congrFun (congrArg fftTensor (hB₂_eq.symm.trans hB0)) 0
      rw [fftTensor_tProd, fftTensor_transposeTensor] at h0
      rwa [show fftTensor (0 : TubalTensor (2 * 1) 3 3) 0 = 0 from by ext; simp] at h0
    obtain ⟨Uc, _, _, hUc_proj⟩ := exists_compl_unitaryCols (by decide : 2 ≤ 4)
      (Matrix.isUnitaryCols_iff.mpr (isPartiallyOrthogonalTensor_iff_fftTensor.mp hQ₂_part 0))
    have hX_proj : fftTensor X 0 = Uc * (Ucᴴ * fftTensor X 0) := by
      have hp : (fftTensor st₂.Q 0 * (fftTensor st₂.Q 0)ᴴ + Uc * Ucᴴ) * fftTensor X 0 =
          fftTensor X 0 := by rw [hUc_proj, Matrix.one_mul]
      rw [Matrix.add_mul, Matrix.mul_assoc (fftTensor st₂.Q 0), hmul, Matrix.mul_zero, zero_add,
        Matrix.mul_assoc] at hp; exact hp.symm
    have hrk : (fftTensor X 0).rank ≤ 2 := by
      rw [hX_proj]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Uc.rank_le_card_width)
    omega
  have hsum_pos : 0 < ∑ r : Fin 2, tubalFrobNorm (st₂.B_blocks r) ^ 2 := by
    have hcat := (algRRIterate_residual_recurrence X 1 hq Ω 2 hi₂).2.2.2.1
    rw [← tubalFrobNorm_concatBlocksMode1_sq, ← hcat]
    exact sq_pos_of_pos (lt_of_le_of_ne (tubalFrobNorm_nonneg _)
      (Ne.symm (mt tubalFrobNorm_eq_zero_iff.mp hB₂_ne)))
  have hE₂_lt : st₂.E < tubalFrobNorm X ^ 2 := by rw [hE₂_sum]; linarith
  let eps : ℝ := Real.sqrt (st₂.E + 1)
  have horth_prev_curr : tProd (transposeTensor st₁.Q) (st₂.Q_blocks (Fin.last 1)) = 0 := by
    have h1_cat : st₁.Q = concatBlocksMode2 st₁.Q_blocks :=
      (algRRIterate_residual_recurrence X 1 hq Ω 1 hi₁).2.2.1
    have hblk0 : st₁.Q_blocks 0 = st₂.Q_blocks 0 := by
      have hst2 : st₂.Q_blocks = Fin.snoc st₁.Q_blocks
          (algOrthCompl (by decide : 1 * 1 + 1 ≤ 4) hQ₁_part
            (tProd_transposeTensor_sub_proj_eq_zero hQ₁_part _)) := rfl
      rw [hst2, Fin.snoc_apply_zero]
    rw [h1_cat, transposeTensor_concatBlocksMode2, tProd_concatBlocksMode1_left]
    ext k r c; fin_cases r
    simpa [concatBlocksMode1_def, hblk0, -algRRIterate_succ_val] using
      congrFun (congrFun (congrFun (horth_blk 0 (Fin.last 1) (by decide)) k) 0) c
  have hstop : tubalFrobNorm (X - tProd st₁.Q (tProd (transposeTensor st₁.Q) X)) ^ 2 -
      tubalFrobNorm (tProd (transposeTensor (st₂.Q_blocks (Fin.last 1))) X) ^ 2 < eps ^ 2 := by
    rw [show tubalFrobNorm (X - tProd st₁.Q (tProd (transposeTensor st₁.Q) X)) ^ 2 = st₁.E from by
      rw [← hB₁_eq, ← hE₁_res], (hB_blk (Fin.last 1)).symm, ← hE_step, Real.sq_sqrt (by linarith)]
    linarith
  obtain ⟨hj, _, _, _, htrk, _, hlt_eps⟩ :=
    preciseTubalRank_spec (i := 2) (by decide) X eps hQ₁_part (hQ_blk (Fin.last 1))
      horth_prev_curr hstop
  exact ⟨X, Ω, eps, fun h ↦ by have h00 := congrFun (congrFun h 0) 0; norm_num [X] at h00,
    fun h ↦ by have h30 := congrFun (congrFun h 3) 0; norm_num [X] at h30,
    fun h ↦ by have h31 := congrFun (congrFun h 3) 1; norm_num [X] at h31,
    fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [Ω] at h00,
    fun h ↦ by have h10 := congrFun (congrFun h 1) 0; simp [Ω] at h10,
    fun _ _ hk ↦ by simp [Ω, hk],
    Real.sqrt_pos.mpr (by linarith), hQ₂_part, hB₂_eq, hE₂_res, hE_step, hE₂_pos, hE₂_lt, _, hj,
    isPartiallyOrthogonalTensor_concatMode2_takeMode2 _ hj hQ₁_part (hQ_blk (Fin.last 1))
      horth_prev_curr, htrk.trans (by omega), hlt_eps (Real.sqrt_pos.mpr (by linarith))⟩
end Papers.arxiv_2207_08307
