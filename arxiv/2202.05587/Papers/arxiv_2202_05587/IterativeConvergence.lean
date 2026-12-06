module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Joshua Miller,
   Jean-Baptiste Jeannin, "Formalization of Asymptotic Convergence for Stationary Iterative
   Methods", arXiv:2202.05587v3, https://arxiv.org/abs/2202.05587v3. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2202_05587.Preliminaries

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Necessary and Sufficient Conditions for Stationary Iterative Convergence

This module formalizes Sections 2--4 and Appendices A--E of Tekriwal, Miller, and Jeannin
(`arXiv:2202.05587v3`), establishing the necessary and sufficient spectral condition for asymptotic
convergence of stationary iterative methods `A1 * x_m + A2 * x_{m-1} = b` to `x = A⁻¹ *ᵥ b`
for every initial guess `x0` whenever `A = A1 + A2` with `A` and `A1` invertible.

## Main declarations

- **Stationary iteration and error recurrence**: `iterSeq`, `iterSeq_def`, `iterSeq_zero`,
  `iterSeq_succ`, `iterSeq_eq_splittingStep_iterate`, `iterError_succ`, `iter1_norm_eq`,
  `iterError_eq_pow`, `iter2_norm_eq`.
- **Operator-norm reduction (`subproof_1`)**: `matrixNorm_le_sum_eVec`, `lim_max`, `subproof_1`.
- **Real analysis and binomial bounds**: `is_lim_seq_geom_nec`, `ratio_test`,
  `lim_npowk_mul_to_zero`, `lim_npowk_mul_to_zero_nonneg`, `choice_to_ring_le`.
- **Jordan normal form convergence (`subproof_2`)**: `each_entry_zero_lim`,
  `tendsto_matFrobNorm_jordanNormalMatrix_pow`, `tendsto_matrixNorm_jordanNormalMatrix_pow`,
  `subproof_2`, `subproof_2_splitting`, `spectralRadius_lt_one_iff_forall_hasEigenvalue`,
  `tendsto_matrixNorm_pow_iff_spectralRadius_lt_one`.
- **Jordan-diagonal eigenvalue indexing (`lambda`)**: `jordanForm`, `jordanForm_isSimilar`,
  `lambda`, `lambda_def`, `jordan_ii_is_eigen`, `exists_lambda_eq_of_hasEigenvalue`,
  `forall_cMod_lambda_lt_one_iff`.
- **Main convergence equivalence**: `iter_convergence`, `iter_convergence_spectralRadius`,
  `iter_convergence_lambda`.

## Source correspondence

- `arXiv:2202.05587v3`, Sections 2--4 (`samplepaper.tex:92-735`) and Appendices A--E
  (`samplepaper.tex:1039-1346`):
  - Eq. (4) (`X_m`, `samplepaper.tex:124, 617-621`): `iterSeq` (with
    `iterSeq_eq_splittingStep_iterate` bridging to `Matrix.splittingStep A1 (-A2) b`).
  - Proof of Theorem 1 error recurrence, Eq. (8)--Eq. (9) (`samplepaper.tex:235-254`):
    `iterError_succ`, `iter1_norm_eq`, `iterError_eq_pow`, `iter2_norm_eq`.
  - Coordinate decomposition (`samplepaper.tex:1116`): `vec_eq_sum_smul_eVec` in
    `Preliminaries.lean`.
  - Lemma 1, Eq. (11) (`samplepaper.tex:256-264`), Eq. (28) (`samplepaper.tex:1070`), Appendix A
    (`samplepaper.tex:1039-1108`), Appendix B (`samplepaper.tex:1112-1148`):
    `matrixNorm_le_sum_eVec`, `lim_max`, `subproof_1`.
  - `is_lim_seq_geom_nec`, Lemma 3 (`ratio_test`, `samplepaper.tex:660-663, 1291-1293`, Appendix E
    at `samplepaper.tex:1329-1346`), Eq. (38) (`lim_npowk_mul_to_zero`,
    `samplepaper.tex:1282-1284`), Eq. (37) / Appendix D (`choice_to_ring_le`,
    `samplepaper.tex:1278-1280, 1310-1325`):
    `is_lim_seq_geom_nec`, `ratio_test`, `lim_npowk_mul_to_zero`, `lim_npowk_mul_to_zero_nonneg`,
    `choice_to_ring_le` (noting `choice_to_ring_le` holds unconditionally for all `n k : ℕ`).
  - Jordan block decomposition and eigenvalue-list linkage (`lambda_seq`, `lambda`,
    `Jordan_ii_is_eigen`, `total_eigen_val`, `samplepaper.tex:630-649`): formalized via
    `Matrix.sigmaBlockDiag_apply`, `Matrix.exists_isSimilar_jordanNormalMatrix`,
    `Matrix.hasEigenvalue_jordanNormalMatrix_iff`, `Matrix.IsSimilar.hasEigenvalue_iff`,
    `jordanForm`, `lambda`, `jordan_ii_is_eigen`, `forall_cMod_lambda_lt_one_iff`,
    `Module.End.HasEigenvalue`, and `spectralRadius`.
  - Eq. (36) (`each_entry_zero_lim`, `samplepaper.tex:708-715, 1268-1270`), Lemma 2, and Eq. (12)
    (`samplepaper.tex:266-273`): `each_entry_zero_lim`,
    `tendsto_matFrobNorm_jordanNormalMatrix_pow`, `tendsto_matrixNorm_jordanNormalMatrix_pow`,
    `subproof_2`, `subproof_2_splitting`, `spectralRadius_lt_one_iff_forall_hasEigenvalue`,
    `tendsto_matrixNorm_pow_iff_spectralRadius_lt_one`.
  - Theorem 1 (`samplepaper.tex:220-226`) and Coq `iter_convergence` (`samplepaper.tex:593-599`):
    `iter_convergence`, `iter_convergence_spectralRadius`, and `iter_convergence_lambda`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05587

open Filter
open scoped Matrix Topology ENNReal NNReal

/-! ### 1. Stationary Iteration Sequence and Error Recurrence -/

section IterSeqAndError

/-- Stationary iterative sequence `x_m` defined recursively by `x_0 = x0` and
`x_{m + 1} = (-(A1⁻¹ * A2)) *ᵥ x_m + A1⁻¹ *ᵥ b`. -/
noncomputable def iterSeq {n : ℕ} :
    ℕ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ →
      (Fin (n + 1) → ℝ)
  | 0, x0, _, _, _ => x0
  | m + 1, x0, b, A1, A2 => (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + A1⁻¹ *ᵥ b

/-- Definitional base-case equation for `iterSeq` at `0`. -/
@[simp, grind =]
theorem iterSeq_zero {n : ℕ} (x0 b : Fin (n + 1) → ℝ)
    (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    iterSeq 0 x0 b A1 A2 = x0 := by rfl

/-- Definitional successor equation for `iterSeq` at `m + 1`. -/
@[simp, grind =]
theorem iterSeq_succ {n : ℕ} (m : ℕ) (x0 b : Fin (n + 1) → ℝ)
    (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    iterSeq (m + 1) x0 b A1 A2 = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + A1⁻¹ *ᵥ b := by rfl

/-- Definitional characterization of `iterSeq` by recursion on `m`. -/
theorem iterSeq_def {n : ℕ} (m : ℕ) (x0 b : Fin (n + 1) → ℝ)
    (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    iterSeq m x0 b A1 A2 =
      Nat.rec x0 (fun _ acc ↦ (-(A1⁻¹ * A2)) *ᵥ acc + A1⁻¹ *ᵥ b) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterSeq_succ, ih]

/-- Bridge relating `iterSeq` to iterates of `Matrix.splittingStep A1 (-A2) b`. -/
theorem iterSeq_eq_splittingStep_iterate {n : ℕ} (m : ℕ) (x0 b : Fin (n + 1) → ℝ)
    (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    iterSeq m x0 b A1 A2 = (Matrix.splittingStep A1 (-A2) b)^[m] x0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterSeq_succ, Function.iterate_succ_apply', ih,
      Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add, Matrix.splittingIterMatrix_def,
      Matrix.mul_neg]

/-- One-step error recurrence for `iterSeq` under `A = A1 + A2` with `A` and `A1` invertible. -/
theorem iterError_succ {n : ℕ} {A A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2)
    (x0 b : Fin (n + 1) → ℝ) (m : ℕ) :
    iterSeq (m + 1) x0 b A1 A2 - A⁻¹ *ᵥ b =
      (-(A1⁻¹ * A2)) *ᵥ (iterSeq m x0 b A1 A2 - A⁻¹ *ᵥ b) := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetA1 : IsUnit A1.det := A1.isUnit_iff_isUnit_det.mp hA1
  have hb : b = A *ᵥ (A⁻¹ *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
  calc
    iterSeq (m + 1) x0 b A1 A2 - A⁻¹ *ᵥ b
        = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + A1⁻¹ *ᵥ b - A⁻¹ *ᵥ b := by rw [iterSeq_succ]
    _ = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + A1⁻¹ *ᵥ ((A1 + A2) *ᵥ (A⁻¹ *ᵥ b)) -
          A⁻¹ *ᵥ b := by nth_rw 2 [hb]; rw [hsplit]
    _ = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 +
          (A1⁻¹ *ᵥ (A1 *ᵥ (A⁻¹ *ᵥ b)) + A1⁻¹ *ᵥ (A2 *ᵥ (A⁻¹ *ᵥ b))) - A⁻¹ *ᵥ b := by
        rw [Matrix.add_mulVec, Matrix.mulVec_add]
    _ = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + A1⁻¹ *ᵥ (A2 *ᵥ (A⁻¹ *ᵥ b)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A1 hdetA1, Matrix.one_mulVec]
        abel
    _ = (-(A1⁻¹ * A2)) *ᵥ iterSeq m x0 b A1 A2 + (A1⁻¹ * A2) *ᵥ (A⁻¹ *ᵥ b) := by
        rw [Matrix.mulVec_mulVec]
    _ = (-(A1⁻¹ * A2)) *ᵥ (iterSeq m x0 b A1 A2 - A⁻¹ *ᵥ b) := by
        rw [Matrix.mulVec_sub, sub_eq_add_neg]
        congr 1
        rw [Matrix.neg_mulVec, neg_neg]

/-- One-step norm recurrence for the iterative convergence error. -/
theorem iter1_norm_eq {n : ℕ} {A A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2)
    (x0 b : Fin (n + 1) → ℝ) (m : ℕ) :
    vecNorm (iterSeq (m + 1) x0 b A1 A2 - A⁻¹ *ᵥ b) =
      vecNorm ((-(A1⁻¹ * A2)) *ᵥ (iterSeq m x0 b A1 A2 - A⁻¹ *ᵥ b)) := by
  rw [iterError_succ hA hA1 hsplit x0 b m]

/-- Closed-form power expression for the `m`-th iterative convergence error. -/
theorem iterError_eq_pow {n : ℕ} {A A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2)
    (x0 b : Fin (n + 1) → ℝ) (m : ℕ) :
    iterSeq m x0 b A1 A2 - A⁻¹ *ᵥ b = (-(A1⁻¹ * A2)) ^ m *ᵥ (x0 - A⁻¹ *ᵥ b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterError_succ hA hA1 hsplit x0 b m, ih, Matrix.mulVec_mulVec, pow_succ']

/-- Norm identity expressing the `m`-th error norm via the `m`-th power of `-(A1⁻¹ * A2)`. -/
theorem iter2_norm_eq {n : ℕ} {A A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2)
    (x0 b : Fin (n + 1) → ℝ) (m : ℕ) :
    vecNorm (iterSeq m x0 b A1 A2 - A⁻¹ *ᵥ b) =
      vecNorm ((-(A1⁻¹ * A2)) ^ m *ᵥ (x0 - A⁻¹ *ᵥ b)) := by
  rw [iterError_eq_pow hA hA1 hsplit x0 b m]

end IterSeqAndError

/-! ### 2. Operator-Norm Reduction (Part 1) -/

section OperatorNormReduction

/-- Coordinate upper bound on the induced 2-norm: `matrixNorm M ≤ ∑ j, vecNormC (M *ᵥ eVec j)`. -/
theorem matrixNorm_le_sum_eVec {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm M ≤ ∑ j : Fin (n + 1), vecNormC (M *ᵥ eVec j) := by
  rw [matrixNorm_def]
  refine csSup_le (matrixNorm_isFinite M).1 ?_
  rintro r ⟨v, hv, rfl⟩
  have hvpos : 0 < vecNormC v := vecNormC_pos_of_ne_zero hv
  have hmul : M *ᵥ v = ∑ j : Fin (n + 1), v j • (M *ᵥ eVec j) := by
    change M.mulVecLin v = ∑ j : Fin (n + 1), v j • M.mulVecLin (eVec j)
    conv_lhs => rw [vec_eq_sum_smul_eVec v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul M.mulVecLin (v j) (eVec j)
  have hnorm_v : vecNormC (M *ᵥ v) ≤ ∑ j : Fin (n + 1), cMod (v j) * vecNormC (M *ᵥ eVec j) := by
    rw [hmul]
    refine (vecNormC_sum_le Finset.univ fun j ↦ v j • (M *ᵥ eVec j)).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ vecNormC_smul (v j) (M *ᵥ eVec j)
  refine (div_le_iff₀ hvpos).mpr (hnorm_v.trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm (vecNormC (M *ᵥ eVec j)) (vecNormC v)]
  exact mul_le_mul_of_nonneg_right (abs_apply_le_vecNormC v j) (vecNormC_nonneg _)

/-- If `(RtoCMat (A ^ (m + 1))) *ᵥ RtoCVec (x0 - x) → 0` for all `x0`, then
`matrixNorm (RtoCMat (A ^ (m + 1))) → 0`. -/
theorem lim_max {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ)
    (h : ∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNormC (RtoCMat (A ^ (m + 1)) *ᵥ RtoCVec (x0 - x)))
        atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ matrixNorm (RtoCMat (A ^ (m + 1)))) atTop (nhds 0) := by
  have heVec_lim : ∀ j : Fin (n + 1),
      Tendsto (fun m : ℕ ↦ vecNormC (RtoCMat (A ^ (m + 1)) *ᵥ eVec j)) atTop (nhds 0) := by
    intro j
    have hsingle : RtoCVec (x + Pi.single j (1 : ℝ) - x) = eVec j := by
      rw [add_sub_cancel_left]
      ext i
      rw [RtoCVec_apply, Pi.single_apply, eVec_apply]
      split_ifs <;> simp
    have h0 := h (x + Pi.single j (1 : ℝ))
    simpa only [hsingle] using h0
  have hsum_lim :
      Tendsto (fun m : ℕ ↦ ∑ j : Fin (n + 1), vecNormC (RtoCMat (A ^ (m + 1)) *ᵥ eVec j))
        atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ heVec_lim j
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun m ↦ matrixNorm_nonneg _) (fun m ↦ matrixNorm_le_sum_eVec _)

/-- Equivalence between error convergence for every initial vector `x0` and convergence of the
matrix 2-norms `matrixNorm (RtoCMat ((-(A1⁻¹ * A2)) ^ (m + 1)))` to `0`. -/
theorem subproof_1 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b : Fin (n + 1) → ℝ)
    (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2) :
    (∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b A1 A2 - A⁻¹ *ᵥ b)) atTop (nhds 0)) ↔
      Tendsto (fun m : ℕ ↦ matrixNorm (RtoCMat ((-(A1⁻¹ * A2)) ^ (m + 1)))) atTop (nhds 0) := by
  have hnorm_eq : ∀ (x0 : Fin (n + 1) → ℝ) (m : ℕ),
      vecNorm (iterSeq (m + 1) x0 b A1 A2 - A⁻¹ *ᵥ b) =
        vecNormC (RtoCMat ((-(A1⁻¹ * A2)) ^ (m + 1)) *ᵥ RtoCVec (x0 - A⁻¹ *ᵥ b)) := by
    intro x0 m
    rw [iter2_norm_eq hA hA1 hsplit x0 b (m + 1), vecNorm_eq_vecNormC, RtoCVec_mulVec]
  constructor
  · intro hconv
    refine lim_max (-(A1⁻¹ * A2)) (A⁻¹ *ᵥ b) fun x0 ↦ ?_
    simpa only [← hnorm_eq x0] using hconv x0
  · intro hmat x0
    simp_rw [hnorm_eq x0]
    have hrhs : Tendsto
        (fun m : ℕ ↦
          matrixNorm (RtoCMat ((-(A1⁻¹ * A2)) ^ (m + 1))) * vecNormC (RtoCVec (x0 - A⁻¹ *ᵥ b)))
        atTop (nhds 0) := by
      simpa using hmat.mul_const (vecNormC (RtoCVec (x0 - A⁻¹ *ᵥ b)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun m ↦ vecNormC_nonneg _) (fun m ↦ matrixNorm_mulVec_le _ _)

end OperatorNormReduction

/-! ### 3. Real Analysis and Binomial Bounds -/

section RealAnalysisAndBinomial

/-- If `q ^ (n + 1) → 0` as `n → ∞`, then `|q| < 1`. -/
theorem is_lim_seq_geom_nec (q : ℝ)
    (hq : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (nhds 0)) : |q| < 1 := by
  by_contra hnot
  push Not at hnot
  have hge : ∀ n : ℕ, 1 ≤ |q ^ (n + 1)| := fun n ↦ by
    rw [abs_pow]
    exact one_le_pow₀ hnot
  have hlim_abs : Tendsto (fun n : ℕ ↦ |q ^ (n + 1)|) atTop (nhds 0) := by
    simpa using hq.abs
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim_abs (Eventually.of_forall hge)
  linarith

/-- Ratio test for positive sequences: if `a n > 0` for all `n` and `a (n + 1) / a n → L` with
`L < 1`, then `a n → 0`. -/
theorem ratio_test {a : ℕ → ℝ} {L : ℝ} (hL : L < 1) (ha : ∀ n : ℕ, 0 < a n)
    (hlim : Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (nhds L)) :
    Tendsto a atTop (nhds 0) := by
  have hL0 : 0 ≤ L :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (div_pos (ha (n + 1)) (ha n)).le)
  set r : ℝ := (L + 1) / 2
  have hr_gt_L : L < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := hL0.trans_lt hr_gt_L
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (r - L) (sub_pos.mpr hr_gt_L)
  have hstep : ∀ n : ℕ, N ≤ n → a (n + 1) ≤ a n * r := by
    intro n hn
    have hdist : |a (n + 1) / a n - L| < r - L := by
      simpa [Real.dist_eq] using hN n hn
    have hdiv_lt : a (n + 1) / a n < r := by linarith [(abs_lt.mp hdist).2]
    rw [mul_comm]
    exact ((div_lt_iff₀ (ha n)).mp hdiv_lt).le
  have hgeom : ∀ k : ℕ, a (N + k) ≤ a N * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        a (N + (k + 1)) = a ((N + k) + 1) := by ring_nf
        _ ≤ a (N + k) * r := hstep (N + k) (Nat.le_add_right N k)
        _ ≤ (a N * r ^ k) * r := mul_le_mul_of_nonneg_right ih hr_pos.le
        _ = a N * r ^ (k + 1) := by rw [pow_succ, mul_assoc]
  rw [← tendsto_add_atTop_iff_nat N]
  have hrhs : Tendsto (fun k : ℕ ↦ a N * r ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul (a N)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun k ↦ (ha (k + N)).le) (fun k ↦ by simpa only [add_comm k N] using hgeom k)

/-- Polynomial-geometric limit `((m + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1) → 0` for `0 < x` and
`|x| < 1`. -/
theorem lim_npowk_mul_to_zero (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : |x| < 1) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1)) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ by
    dsimp [a]
    positivity
  have hratio_eq : ∀ m : ℕ,
      a (m + 1) / a m = (1 + ((m + 1 : ℕ) : ℝ)⁻¹) ^ k * x := by
    intro m
    dsimp [a]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx0.ne'
    have hbase_eq : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
        1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hnum : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hnum, add_div, div_self hm_ne, one_div]
    calc
      ((m + 1 + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1 + 1) / (((m + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1))
          = (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ k *
              (x ^ (m + 1) * x / x ^ (m + 1)) := by
            rw [div_pow, pow_succ x (m + 1)]
            ring
      _ = (1 + ((m + 1 : ℕ) : ℝ)⁻¹) ^ k * x := by
            rw [hbase_eq, mul_div_cancel_left₀ _ (pow_ne_zero (m + 1) hx_ne)]
  have hinv_lim : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hratio_lim : Tendsto (fun m : ℕ ↦ a (m + 1) / a m) atTop (nhds x) := by
    simp_rw [hratio_eq]
    have hbase : Tendsto (fun m : ℕ ↦ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) ^ k * x) atTop
        (nhds ((1 + 0) ^ k * x)) :=
      ((tendsto_const_nhds.add hinv_lim).pow k).mul_const x
    simpa using hbase
  exact ratio_test (abs_lt.mp hx1).2 ha_pos hratio_lim

/-- Nonnegative extension of `lim_npowk_mul_to_zero`, covering `x = 0` as well as `0 < x`. -/
theorem lim_npowk_mul_to_zero_nonneg (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : |x| < 1) :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ k * x ^ (m + 1)) atTop (nhds 0) := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tendsto_const_nhds]
  · exact lim_npowk_mul_to_zero k hxpos hx1

/-- Real upper bound `(n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ)` for all `n k : ℕ`. -/
theorem choice_to_ring_le (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hnat : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hreal : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀' hk_pos]
  exact hreal

end RealAnalysisAndBinomial

/-! ### 4. Jordan Normal Form Convergence and Spectral Equivalence (Part 2) -/

section JordanNormalFormConvergence

/-- Every squared entry modulus of `(Matrix.jordanNormalMatrix r μ hsum) ^ (m + 1)` converges
to `0` when all Jordan block eigenvalues satisfy `cMod (μ k) < 1`. -/
theorem each_entry_zero_lim {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = n + 1) (hμ : ∀ k : Fin p, cMod (μ k) < 1) (a b : Fin (n + 1)) :
    Tendsto (fun m : ℕ ↦ cMod ((Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)) a b) ^ 2)
      atTop (nhds 0) := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin (n + 1) := finSigmaFinEquiv.trans (finCongr hsum)
  have hentry : ∀ m : ℕ, (Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)) a b =
      if h : (e.symm a).1 = (e.symm b).1 then
        (Matrix.upperJordanBlock (r (e.symm a).1) (μ (e.symm a).1) ^ (m + 1))
          (e.symm a).2 (Fin.cast (congrArg r h.symm) (e.symm b).2)
      else 0 := fun m ↦ by
    rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_pow, Matrix.sigmaBlockDiag_apply]
  simp_rw [hentry]
  split_ifs with hblk
  · simp_rw [Matrix.upperJordanBlock_pow_apply]
    split_ifs with hij
    · set k : Fin p := (e.symm a).1
      set ia : Fin (r k) := (e.symm a).2
      set jb : Fin (r k) := Fin.cast (congrArg r hblk.symm) (e.symm b).2
      set d : ℕ := (jb : ℕ) - ia
      set q : ℝ := cMod (μ k)
      have hq_nonneg : 0 ≤ q := cMod_nonneg (μ k)
      have hq_lt : q < 1 := hμ k
      have hmod_tend : Tendsto (fun m : ℕ ↦
          cMod ((((m + 1).choose d : ℕ) : ℂ) * μ k ^ (m + 1 - d))) atTop (nhds 0) := by
        have hmod_eq : ∀ m : ℕ,
            cMod ((((m + 1).choose d : ℕ) : ℂ) * μ k ^ (m + 1 - d)) =
              ((m + 1).choose d : ℝ) * q ^ (m + 1 - d) := fun m ↦ by
          rw [cMod_mul, cMod_pow, cMod_eq_norm, Complex.norm_natCast]
        simp_rw [hmod_eq]
        rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
        · have hev0 : ∀ᶠ m in atTop, ((m + 1).choose d : ℝ) * q ^ (m + 1 - d) = 0 := by
            refine eventually_atTop.mpr ⟨d, fun m hm ↦ ?_⟩
            have hne : m + 1 - d ≠ 0 := by omega
            rw [← hq0, zero_pow hne, mul_zero]
          exact tendsto_const_nhds.congr' (hev0.mono fun m hm ↦ hm.symm)
        · set C : ℝ := (d.factorial : ℝ)⁻¹ * (q ^ d)⁻¹
          have hbound : ∀ᶠ m in atTop,
              ((m + 1).choose d : ℝ) * q ^ (m + 1 - d) ≤
                C * (((m + 1 : ℕ) : ℝ) ^ d * q ^ (m + 1)) := by
            refine eventually_atTop.mpr ⟨d, fun m hm ↦ ?_⟩
            have hq_sub : q ^ (m + 1 - d) = (q ^ d)⁻¹ * q ^ (m + 1) := by
              have hexp : m + 1 = d + (m + 1 - d) := by omega
              have hqd : q ^ d ≠ 0 := (pow_pos hq_pos d).ne'
              conv_rhs => rw [hexp, pow_add]
              rw [← mul_assoc, inv_mul_cancel₀ hqd, one_mul]
            calc
              ((m + 1).choose d : ℝ) * q ^ (m + 1 - d)
                  ≤ (((m + 1 : ℕ) : ℝ) ^ d / (d.factorial : ℝ)) * q ^ (m + 1 - d) :=
                    mul_le_mul_of_nonneg_right (choice_to_ring_le (m + 1) d)
                      (pow_nonneg hq_pos.le _)
              _ = C * (((m + 1 : ℕ) : ℝ) ^ d * q ^ (m + 1)) := by
                    rw [hq_sub, div_eq_mul_inv]
                    dsimp [C]
                    ring
          have hrhs : Tendsto (fun m : ℕ ↦ C * (((m + 1 : ℕ) : ℝ) ^ d * q ^ (m + 1)))
              atTop (nhds 0) := by
            have hlim := lim_npowk_mul_to_zero d hq_pos (by rwa [abs_of_pos hq_pos])
            simpa using hlim.const_mul C
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
            (Eventually.of_forall fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le _))
            hbound
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hmod_tend.pow 2
    · simp
  · simp

/-- Frobenius norm convergence `(matFrobNorm (J ^ (m + 1))) → 0` when all Jordan block
eigenvalues have modulus strictly less than `1`. -/
theorem tendsto_matFrobNorm_jordanNormalMatrix_pow {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = n + 1)
    (hμ : ∀ k : Fin p, cMod (μ k) < 1) :
    Tendsto (fun m : ℕ ↦ matFrobNorm (Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)))
      atTop (nhds 0) := by
  have hsum_lim : Tendsto
      (fun m : ℕ ↦ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        cMod ((Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)) a b) ^ 2)
      atTop (nhds 0) := by
    have hinner : ∀ a : Fin (n + 1), Tendsto
        (fun m : ℕ ↦ ∑ b : Fin (n + 1),
          cMod ((Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)) a b) ^ 2)
        atTop (nhds 0) := fun a ↦ by
      simpa using tendsto_finsetSum Finset.univ fun b _ ↦
        each_entry_zero_lim r μ hsum hμ a b
    simpa using tendsto_finsetSum Finset.univ fun a _ ↦ hinner a
  have hsqrt : Tendsto (fun m : ℕ ↦
      Real.sqrt (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        cMod ((Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)) a b) ^ 2))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum_lim
  simpa only [matFrobNorm_def] using hsqrt

/-- Operator 2-norm convergence `matrixNorm (J ^ (m + 1)) → 0` when all Jordan block eigenvalues
have modulus strictly less than `1`. -/
theorem tendsto_matrixNorm_jordanNormalMatrix_pow {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = n + 1)
    (hμ : ∀ k : Fin p, cMod (μ k) < 1) :
    Tendsto (fun m : ℕ ↦ matrixNorm (Matrix.jordanNormalMatrix r μ hsum ^ (m + 1)))
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_matFrobNorm_jordanNormalMatrix_pow r μ hsum hμ)
    (fun _ ↦ matrixNorm_nonneg _) (fun _ ↦ matrixNorm_le_matFrobNorm' _)

/-- Matrix power convergence `matrixNorm (S_mat ^ (m + 1)) → 0` is equivalent to every
eigenvalue of `S_mat` having modulus strictly less than `1`. -/
theorem subproof_2 {n : ℕ} (S_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Tendsto (fun m : ℕ ↦ matrixNorm (S_mat ^ (m + 1))) atTop (nhds 0) ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue S_mat.mulVecLin μ → cMod μ < 1 := by
  constructor
  · intro hlim μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hSv : S_mat *ᵥ v = μ • v := by
      simpa [Matrix.mulVecLin_apply] using hv.apply_eq_smul
    have hpow_v : ∀ m : ℕ, S_mat ^ (m + 1) *ᵥ v = μ ^ (m + 1) • v := fun m ↦ by
      induction m with
      | zero => simpa using hSv
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hSv, smul_smul,
          ← pow_succ]
    have hnorm_v : ∀ m : ℕ,
        vecNormC (S_mat ^ (m + 1) *ᵥ v) = cMod μ ^ (m + 1) * vecNormC v := fun m ↦ by
      rw [hpow_v m, vecNormC_smul, cMod_pow]
    have hrhs : Tendsto (fun m : ℕ ↦ matrixNorm (S_mat ^ (m + 1)) * vecNormC v) atTop (nhds 0) := by
      simpa using hlim.mul_const (vecNormC v)
    have hmul_lim : Tendsto (fun m : ℕ ↦ cMod μ ^ (m + 1) * vecNormC v) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun m ↦ mul_nonneg (pow_nonneg (cMod_nonneg μ) _) (vecNormC_nonneg v))
        (fun m ↦ by rw [← hnorm_v m]; exact matrixNorm_mulVec_le _ _)
    have hpow_lim : Tendsto (fun m : ℕ ↦ cMod μ ^ (m + 1)) atTop (nhds 0) := by
      have hv_norm_ne : vecNormC v ≠ 0 := vecNormC_ne_zero_of_ne_zero hv_ne
      simpa [mul_assoc, mul_inv_cancel₀ hv_norm_ne] using hmul_lim.mul_const (vecNormC v)⁻¹
    have habs : |cMod μ| < 1 := is_lim_seq_geom_nec (cMod μ) hpow_lim
    rwa [abs_of_nonneg (cMod_nonneg μ)] at habs
  · intro hμ_all
    obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix S_mat
    let J : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.jordanNormalMatrix r μ hsum
    have hμ_lt : ∀ k : Fin p, cMod (μ k) < 1 := fun k ↦ by
      have hJ_eig : Module.End.HasEigenvalue J.mulVecLin (μ k) :=
        (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ k)).mpr ⟨k, rfl⟩
      exact hμ_all (μ k) ((hsim.hasEigenvalue_iff (μ k)).mpr hJ_eig)
    have hJ_lim : Tendsto (fun m : ℕ ↦ matrixNorm (J ^ (m + 1))) atTop (nhds 0) :=
      tendsto_matrixNorm_jordanNormalMatrix_pow r μ hsum hμ_lt
    obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
    have hS_conj : S_mat = P.inv * J * P.val := by
      dsimp only [J]
      rw [← hP]
      simp [Matrix.mul_assoc]
    have hpow_conj : ∀ m : ℕ, S_mat ^ (m + 1) = P.inv * J ^ (m + 1) * P.val := fun m ↦ by
      have hrec : ∀ k : ℕ, S_mat ^ k = P.inv * J ^ k * P.val := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, ih, hS_conj]
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc P.val P.inv _, P.val_inv, Matrix.one_mul]
      exact hrec (m + 1)
    have hbound : ∀ m : ℕ, matrixNorm (S_mat ^ (m + 1)) ≤
        (matrixNorm P.inv * matrixNorm P.val) * matrixNorm (J ^ (m + 1)) := fun m ↦ by
      rw [hpow_conj m]
      refine (matrixNorm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (matrixNorm_mul_le _ _) (matrixNorm_nonneg _)).trans_eq ?_
      ring
    have hrhs : Tendsto
        (fun m : ℕ ↦ (matrixNorm P.inv * matrixNorm P.val) * matrixNorm (J ^ (m + 1)))
        atTop (nhds 0) := by
      simpa using hJ_lim.const_mul (matrixNorm P.inv * matrixNorm P.val)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ matrixNorm_nonneg _) hbound

/-- Specialization of `subproof_2` to the real splitting iteration matrix `-(A1⁻¹ * A2)`. -/
theorem subproof_2_splitting {n : ℕ} (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Tendsto (fun m : ℕ ↦ matrixNorm (RtoCMat ((-(A1⁻¹ * A2)) ^ (m + 1)))) atTop (nhds 0) ↔
      let S_mat := RtoCMat (-(A1⁻¹ * A2))
      ∀ μ : ℂ, Module.End.HasEigenvalue S_mat.mulVecLin μ → cMod μ < 1 := by
  simp_rw [RtoCMat_pow]
  exact subproof_2 (RtoCMat (-(A1⁻¹ * A2)))

private lemma hasEigenvalue_mulVecLin_iff_mem_spectrum {n : ℕ}
    (S_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue S_mat.mulVecLin μ ↔ μ ∈ spectrum ℂ S_mat := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hscalar : Matrix.scalar (Fin (n + 1)) μ - S_mat = -(S_mat - μ • 1) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hscalar, Matrix.det_neg, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp_rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa [Matrix.mulVecLin_apply] using hv.apply_eq_smul⟩
  · rintro ⟨v, hv_ne, hSv⟩
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.mulVecLin_apply] using hSv

/-- Spectral radius criterion: `spectralRadius ℂ S_mat < 1` if and only if every eigenvalue of
`S_mat.mulVecLin` has modulus strictly less than `1`. -/
theorem spectralRadius_lt_one_iff_forall_hasEigenvalue {n : ℕ}
    (S_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    spectralRadius ℂ S_mat < 1 ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue S_mat.mulVecLin μ → cMod μ < 1 := by
  have hdeg : S_mat.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic S_mat).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits S_mat.charpoly).exists_eval_eq_zero hdeg
  let rootsFS : Finset ℂ := S_mat.charpoly.roots.toFinset
  have hroots_ne : rootsFS.Nonempty :=
    ⟨μ₁, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic S_mat).ne_zero).mpr hμ₁)⟩
  have hmem_iff : ∀ μ : ℂ, μ ∈ rootsFS ↔ μ ∈ spectrum ℂ S_mat := fun μ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic S_mat).ne_zero,
      Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  constructor
  · intro hrho μ hμ
    have hspec : μ ∈ spectrum ℂ S_mat := (hasEigenvalue_mulVecLin_iff_mem_spectrum S_mat μ).mp hμ
    have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ S_mat := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ S_mat) ↦ (‖k‖₊ : ℝ≥0∞)) μ hspec
    have hlt : (‖μ‖₊ : ℝ≥0∞) < 1 := hle.trans_lt hrho
    rw [cMod_eq_norm]
    exact_mod_cast hlt
  · intro hall
    obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image rootsFS (fun μ ↦ ‖μ‖) hroots_ne
    have hμ₀_spec : μ₀ ∈ spectrum ℂ S_mat := (hmem_iff μ₀).mp hμ₀_mem
    have hμ₀_eig : Module.End.HasEigenvalue S_mat.mulVecLin μ₀ :=
      (hasEigenvalue_mulVecLin_iff_mem_spectrum S_mat μ₀).mpr hμ₀_spec
    have hμ₀_lt : ‖μ₀‖ < 1 := by
      rw [← cMod_eq_norm]
      exact hall μ₀ hμ₀_eig
    have hrho_le : spectralRadius ℂ S_mat ≤ (‖μ₀‖₊ : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun k hk ↦ ?_
      have hk_le : ‖k‖ ≤ ‖μ₀‖ := hμ₀_max k ((hmem_iff k).mpr hk)
      exact_mod_cast hk_le
    have hμ₀_enn : (‖μ₀‖₊ : ℝ≥0∞) < 1 := by exact_mod_cast hμ₀_lt
    exact hrho_le.trans_lt hμ₀_enn

/-- Equivalence between `matrixNorm (S_mat ^ (m + 1)) → 0` and `spectralRadius ℂ S_mat < 1`. -/
theorem tendsto_matrixNorm_pow_iff_spectralRadius_lt_one {n : ℕ}
    (S_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Tendsto (fun m : ℕ ↦ matrixNorm (S_mat ^ (m + 1))) atTop (nhds 0) ↔
      spectralRadius ℂ S_mat < 1 :=
  (subproof_2 S_mat).trans (spectralRadius_lt_one_iff_forall_hasEigenvalue S_mat).symm

end JordanNormalFormConvergence

/-! ### 5. Jordan-Diagonal Eigenvalue Indexing (`lambda`) -/

section JordanDiagonalEigenvalues

private noncomputable def jordanP {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℕ :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose

private noncomputable def jordanR {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Fin (jordanP A) → ℕ :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose_spec.choose

private noncomputable def jordanMu {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Fin (jordanP A) → ℂ :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose_spec.choose_spec.choose

private lemma jordanSum {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∑ i : Fin (jordanP A), jordanR A i = n + 1 :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose_spec.choose_spec.choose_spec.choose

private lemma jordanPos {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∀ i : Fin (jordanP A), 0 < jordanR A i :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose_spec.choose_spec.choose_spec.choose_spec.1

private lemma jordanSim {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix.IsSimilar A (Matrix.jordanNormalMatrix (jordanR A) (jordanMu A) (jordanSum A)) :=
  (Matrix.exists_isSimilar_jordanNormalMatrix A).choose_spec.choose_spec.choose_spec.choose_spec.2

/-- A Jordan normal form matrix similar to `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`. -/
noncomputable def jordanForm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.jordanNormalMatrix (jordanR A) (jordanMu A) (jordanSum A)

/-- `A` is similar to `jordanForm A`. -/
theorem jordanForm_isSimilar {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix.IsSimilar A (jordanForm A) :=
  jordanSim A

/-- The `i`-th diagonal entry of `jordanForm A`, matching the paper's `lambda A i`
(`samplepaper.tex:636-637`). -/
noncomputable def lambda {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) : ℂ :=
  jordanForm A i i

/-- Definitional unfolding of `lambda`. -/
theorem lambda_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    lambda A i = jordanForm A i i := by rfl

/-- Every Jordan-diagonal entry `lambda A i` is an eigenvalue of `A.mulVecLin`, corresponding to
`Jordan_ii_is_eigen` (`samplepaper.tex:642-643`). -/
theorem jordan_ii_is_eigen {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    Module.End.HasEigenvalue A.mulVecLin (lambda A i) := by
  let e := finSigmaFinEquiv.trans (finCongr (jordanSum A))
  have hdiag : lambda A i = jordanMu A (e.symm i).1 := by
    rw [lambda_def, jordanForm, Matrix.jordanNormalMatrix_apply]
    simp [e]
  rw [hdiag]
  exact (jordanSim A).hasEigenvalue_iff _ |>.mpr
    ((Matrix.hasEigenvalue_jordanNormalMatrix_iff (jordanR A) (jordanMu A) (jordanSum A)
      (jordanPos A) (jordanMu A (e.symm i).1)).mpr ⟨(e.symm i).1, rfl⟩)

/-- Every eigenvalue `μ` of `A.mulVecLin` appears as `lambda A i` for some `i : Fin (n + 1)`. -/
theorem exists_lambda_eq_of_hasEigenvalue {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue A.mulVecLin μ) :
    ∃ i : Fin (n + 1), lambda A i = μ := by
  have hJ : Module.End.HasEigenvalue (jordanForm A).mulVecLin μ :=
    (jordanSim A).hasEigenvalue_iff μ |>.mp hμ
  obtain ⟨k, hk⟩ := (Matrix.hasEigenvalue_jordanNormalMatrix_iff
    (jordanR A) (jordanMu A) (jordanSum A) (jordanPos A) μ).mp hJ
  refine ⟨Fin.cast (jordanSum A) (finSigmaFinEquiv ⟨k, ⟨0, jordanPos A k⟩⟩), ?_⟩
  rw [lambda_def, jordanForm, Matrix.jordanNormalMatrix_apply_same,
    Matrix.upperJordanBlock_apply_diag, hk]

/-- Equivalence between the Jordan-diagonal eigenvalue modulus bound
`∀ i : Fin (n + 1), cMod (lambda A i) < 1` and quantifying over all eigenvalues
`μ` of `A.mulVecLin`. -/
theorem forall_cMod_lambda_lt_one_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∀ i : Fin (n + 1), cMod (lambda A i) < 1) ↔
      (∀ μ : ℂ, Module.End.HasEigenvalue A.mulVecLin μ → cMod μ < 1) := by
  constructor
  · intro hi μ hμ
    obtain ⟨i, rfl⟩ := exists_lambda_eq_of_hasEigenvalue A hμ
    exact hi i
  · intro hμ i
    exact hμ (lambda A i) (jordan_ii_is_eigen A i)

end JordanDiagonalEigenvalues

/-! ### 6. Main Iterative Convergence Equivalence -/

section MainTheorem

/-- Necessary and sufficient eigenvalue-modulus condition for asymptotic convergence of the
stationary iterative method `iterSeq` to `A⁻¹ *ᵥ b` for all initial vectors `x0`. -/
theorem iter_convergence {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2) :
    let x := A⁻¹ *ᵥ b
    let S_mat := RtoCMat (-(A1⁻¹ * A2))
    (∀ μ : ℂ, Module.End.HasEigenvalue S_mat.mulVecLin μ → cMod μ < 1) ↔
      (∀ x0 : Fin (n + 1) → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b A1 A2 - x)) atTop (nhds 0)) :=
  (subproof_2_splitting A1 A2).symm.trans (subproof_1 A b A1 A2 hA hA1 hsplit).symm

/-- Spectral-radius form of `iter_convergence`: `iterSeq` converges to `A⁻¹ *ᵥ b` for every
initial vector `x0` if and only if `spectralRadius ℂ (RtoCMat (-(A1⁻¹ * A2))) < 1`. -/
theorem iter_convergence_spectralRadius {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2) :
    let x := A⁻¹ *ᵥ b
    let S_mat := RtoCMat (-(A1⁻¹ * A2))
    spectralRadius ℂ S_mat < 1 ↔
      (∀ x0 : Fin (n + 1) → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b A1 A2 - x)) atTop (nhds 0)) :=
  (spectralRadius_lt_one_iff_forall_hasEigenvalue (RtoCMat (-(A1⁻¹ * A2)))).trans
    (iter_convergence A b A1 A2 hA hA1 hsplit)

/-- Jordan-diagonal indexed form of `iter_convergence` matching the Coq statement in
`samplepaper.tex:593-599`: `(∀ i : Fin (n + 1), cMod (lambda S_mat i) < 1)` if and only if
`iterSeq` converges to `A⁻¹ *ᵥ b` for every initial vector `x0`. -/
theorem iter_convergence_lambda {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (A1 A2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : IsUnit A) (hA1 : IsUnit A1) (hsplit : A = A1 + A2) :
    let x := A⁻¹ *ᵥ b
    let S_mat := RtoCMat (-(A1⁻¹ * A2))
    (∀ i : Fin (n + 1), cMod (lambda S_mat i) < 1) ↔
      (∀ x0 : Fin (n + 1) → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b A1 A2 - x)) atTop (nhds 0)) :=
  (forall_cMod_lambda_lt_one_iff (RtoCMat (-(A1⁻¹ * A2)))).trans
    (iter_convergence A b A1 A2 hA hA1 hsplit)

end MainTheorem

end Papers.arxiv_2202_05587
