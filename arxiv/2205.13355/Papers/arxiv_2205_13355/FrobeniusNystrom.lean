module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13355.NystromPerturbation

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Frobenius-Norm Nyström Conditioning, Heuristics, and Shift Guarantees

Formalization of the Frobenius-norm mixed-norm inequalities, sketch conditioning factor `κ̃(Ω)`,
shifted Section 2.2 weighted pseudoinverse and inverse Gram bounds, symmetric-perturbation positive
definiteness bounds, Section 2.4 Frobenius precision heuristics, and Section 2.5 assumption,
Cholesky-success, and shift-proposal guarantees from Erin Carson and Ieva Daužickaitė,
*Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Frobenius norm & sketch conditioning (`Sections 2.1–2.2`)**: `frobNorm`,
  `frobNorm_eq_frobenius_norm`, `l2_opNorm_le_frobNorm`,
  `frobNorm_le_sqrt_card_right_mul_l2_opNorm`, `frobNorm_mul_le_l2_opNorm_mul_frobNorm`,
  `frobNorm_mul_le_frobNorm_mul_l2_opNorm`, `frobNorm_mul_le`, `frobNorm_flMatMul_sub_le`,
  `sketchCondKappa`, `one_le_sketchCondKappa`, `frobNorm_sq_le_sketchCondKappa_sq_of_orthonormal`,
  `l2_opNorm_weightedPinv_le_sqrt_cond_mul_pinv`,
  `l2_opNorm_inv_transpose_mul_self_le_pinv_sq_mul_pinv`, `singularValues_add_smul_one`,
  `l2_opNorm_weightedPinv_shifted_le`, `l2_opNorm_inv_transpose_mul_shifted_le`.
- **Perturbation PD, heuristics & shift guarantees (`Sections 2.4–2.5`)**:
  `posDef_add_of_l2_opNorm_inv_mul_lt_one`, `frobHeuristicFull`, `frobHeuristicSimple`,
  `minEigenvalue_shiftedGram_ge`, `posDef_tildeB_of_frobNorm_lt_one`,
  `shift_proposal_satisfies_cond`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Frobenius Norm API and Mixed-Norm Inequalities -/

section FrobeniusNorm

/-- The **Frobenius norm** `√(tr(Mᵀ * M))` of a real matrix `M : Matrix m n ℝ`. Defined directly
via `Matrix.trace` so it coexists cleanly with `Matrix.Norms.L2Operator` in mixed-norm bounds, and
shown equal to Mathlib's `Matrix.frobeniusSeminormedAddCommGroup` norm in
`frobNorm_eq_frobenius_norm`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt ((Mᵀ * M).trace)

/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm M = Real.sqrt ((Mᵀ * M).trace) := by rfl

/-- Trace-of-Gram sum-of-squares expansion `(Mᵀ * M).trace = ∑ i, ∑ j, (M i j) ^ 2`. -/
theorem trace_transpose_mul_self_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (Mᵀ * M).trace = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Nonnegativity `0 ≤ (Mᵀ * M).trace`. -/
theorem trace_transpose_mul_self_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : 0 ≤ (Mᵀ * M).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity `0 ≤ frobNorm M`. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNorm M := Real.sqrt_nonneg _

/-- Squared Frobenius norm `frobNorm M ^ 2 = (Mᵀ * M).trace`. -/
theorem frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm M ^ 2 = (Mᵀ * M).trace :=
  Real.sq_sqrt (trace_transpose_mul_self_nonneg M)

/-- Agreement between `frobNorm M` and Mathlib's `Matrix.frobeniusSeminormedAddCommGroup` norm. -/
theorem frobNorm_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm M = @Norm.norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm M := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [Matrix.frobenius_norm_def, frobNorm_def, trace_transpose_mul_self_eq_sum_sq,
    Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

@[simp, grind =] theorem frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by simp [frobNorm_def]

@[simp, grind =] theorem frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNorm (-M) = frobNorm M := by simp [frobNorm_def]

@[simp, grind =] theorem frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobNorm Mᵀ = frobNorm M := by
  rw [frobNorm_def, frobNorm_def, transpose_transpose, Matrix.trace_mul_comm]

@[simp, grind =] theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (M : Matrix m n ℝ) : frobNorm (c • M) = |c| * frobNorm M := by
  rw [frobNorm_def, frobNorm_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, smul_eq_mul, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Triangle inequality `frobNorm (A + B) ≤ frobNorm A + frobNorm B`. -/
theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  simpa only [frobNorm_eq_frobenius_norm] using norm_add_le A B

/-- Subtraction triangle inequality `frobNorm (A - B) ≤ frobNorm A + frobNorm B`. -/
theorem frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans_eq (by rw [frobNorm_neg])

/-- Frobenius norm of the identity matrix `frobNorm (1 : Matrix n n ℝ) = √|n|`. -/
theorem frobNorm_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobNorm (1 : Matrix n n ℝ) = Real.sqrt (Fintype.card n) := by
  rw [frobNorm_def, transpose_one, Matrix.one_mul, Matrix.trace_one]

/-- Frobenius norm of a column-orthonormal matrix (`Qᵀ * Q = 1`) equals `√|k|`. -/
theorem frobNorm_of_orthonormal {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) : frobNorm Q = Real.sqrt (Fintype.card k) := by
  rw [frobNorm_def, hQ, Matrix.trace_one]

/-- Frobenius norm of a diagonal matrix `diagonal d` equals `√(∑ i, (d i) ^ 2)`. -/
theorem frobNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    frobNorm (diagonal d) = Real.sqrt (∑ i : n, (d i) ^ 2) := by
  rw [frobNorm_def, diagonal_transpose, diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [sq]

/-- Left orthogonal invariance `frobNorm (U * M) = frobNorm M` when `Uᵀ * U = 1`. -/
theorem frobNorm_mul_of_orthonormal_left {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) (M : Matrix n k ℝ) :
    frobNorm (U * M) = frobNorm M := by
  rw [frobNorm_def, frobNorm_def, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U M, hU,
    Matrix.one_mul]

/-- Right orthogonal invariance `frobNorm (M * Uᵀ) = frobNorm M` when `Uᵀ * U = 1`. -/
theorem frobNorm_mul_transpose_of_orthonormal_right {m n k : Type*} [Fintype m] [Fintype n]
    [Fintype k] [DecidableEq n] (M : Matrix m n ℝ) {U : Matrix k n ℝ} (hU : Uᵀ * U = 1) :
    frobNorm (M * Uᵀ) = frobNorm M := by
  rw [← frobNorm_transpose, transpose_mul, transpose_transpose,
    frobNorm_mul_of_orthonormal_left hU, frobNorm_transpose]

/-- Spectral operator norm is dominated by Frobenius norm: `‖M‖ ≤ frobNorm M`. -/
theorem l2_opNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ frobNorm M := by
  rw [Matrix.l2_opNorm_def, frobNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap) M v‖ ^ 2 ≤ (Mᵀ * M).trace * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, trace_transpose_mul_self_eq_sum_sq,
      EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ((M *ᵥ v.ofLp) i) ^ 2 ≤ (∑ j : n, (M i j) ^ 2) * ∑ j : n, (v.ofLp j) ^ 2
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v.ofLp j)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (trace_transpose_mul_self_nonneg M),
    Real.sqrt_sq (norm_nonneg _)] at h

/-- Frobenius norm vs. spectral norm via column count: `frobNorm M ≤ √|k| * ‖M‖`. -/
theorem frobNorm_le_sqrt_card_right_mul_l2_opNorm {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (M : Matrix m k ℝ) : frobNorm M ≤ Real.sqrt (Fintype.card k) * ‖M‖ := by
  have htr : (Mᵀ * M).trace ≤ (Fintype.card k : ℝ) * ‖M‖ ^ 2 := by
    rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
    have hcol : ∀ j : k, ∑ i : m, (M i j) ^ 2 ≤ ‖M‖ ^ 2 := fun j ↦ by
      let e : EuclideanSpace ℝ k := EuclideanSpace.single j 1
      have he : ‖e‖ = 1 := by simp [e]
      let v : EuclideanSpace ℝ m := WithLp.toLp 2 (M *ᵥ e.ofLp)
      have hv_sq : ‖v‖ ^ 2 = ∑ i : m, (M i j) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hvi : v.ofLp i = M i j := by simp [v, e, EuclideanSpace.single, PiLp.ofLp_single]
        rw [hvi]
      have hv_le : ‖v‖ ≤ ‖M‖ := by simpa [v, he] using M.l2_opNorm_mulVec e
      rw [← hv_sq]; exact pow_le_pow_left₀ (norm_nonneg v) hv_le 2
    calc ∑ j : k, ∑ i : m, (M i j) ^ 2 ≤ ∑ _j : k, ‖M‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card k : ℝ) * ‖M‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [frobNorm_def]
  calc Real.sqrt (Mᵀ * M).trace ≤ Real.sqrt ((Fintype.card k : ℝ) * ‖M‖ ^ 2) :=
        Real.sqrt_le_sqrt htr
    _ = Real.sqrt (Fintype.card k) * ‖M‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg M)]

/-- Mixed submultiplicativity `frobNorm (A * B) ≤ ‖A‖ * frobNorm B`. -/
theorem frobNorm_mul_le_l2_opNorm_mul_frobNorm {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    frobNorm (A * B) ≤ ‖A‖ * frobNorm B := by
  have hsq : ((A * B)ᵀ * (A * B)).trace ≤ ‖A‖ ^ 2 * (Bᵀ * B).trace := by
    conv_lhs => rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
    conv_rhs => rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let b : EuclideanSpace ℝ n := WithLp.toLp 2 fun r ↦ B r j
    let Ab : EuclideanSpace ℝ m := WithLp.toLp 2 (A *ᵥ b.ofLp)
    have hb_sq : ‖b‖ ^ 2 = ∑ r : n, (B r j) ^ 2 := EuclideanSpace.real_norm_sq_eq b
    have hAb_sq : ‖Ab‖ ^ 2 = ∑ i : m, ((A * B) i j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ r : n, A i r * B r j) ^ 2 = _
      rw [Matrix.mul_apply]
    have hle : ‖Ab‖ ≤ ‖A‖ * ‖b‖ := A.l2_opNorm_mulVec b
    rw [← hAb_sq, ← hb_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg Ab) hle 2
  rw [frobNorm_def, frobNorm_def]
  calc Real.sqrt ((A * B)ᵀ * (A * B)).trace ≤ Real.sqrt (‖A‖ ^ 2 * (Bᵀ * B).trace) :=
        Real.sqrt_le_sqrt hsq
    _ = ‖A‖ * Real.sqrt (Bᵀ * B).trace := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg A)]

/-- Mixed submultiplicativity `frobNorm (A * B) ≤ frobNorm A * ‖B‖`. -/
theorem frobNorm_mul_le_frobNorm_mul_l2_opNorm {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    frobNorm (A * B) ≤ frobNorm A * ‖B‖ := by
  classical
  have hBt : ‖Bᵀ‖ = ‖B‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  calc frobNorm (A * B) = frobNorm (Bᵀ * Aᵀ) := by rw [← frobNorm_transpose, transpose_mul]
    _ ≤ ‖Bᵀ‖ * frobNorm Aᵀ := frobNorm_mul_le_l2_opNorm_mul_frobNorm Bᵀ Aᵀ
    _ = frobNorm A * ‖B‖ := by rw [hBt, frobNorm_transpose, mul_comm]

/-- Submultiplicativity of the Frobenius norm: `frobNorm (A * B) ≤ frobNorm A * frobNorm B`. -/
theorem frobNorm_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) : frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  classical
  exact (frobNorm_mul_le_l2_opNorm_mul_frobNorm A B).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_le_frobNorm A) (frobNorm_nonneg B))

/-- Trace bound `|M.trace| ≤ √|k| * frobNorm M` for any square real matrix `M : Matrix k k ℝ`. -/
theorem abs_trace_le_sqrt_card_mul_frobNorm {k : Type*} [Fintype k] (M : Matrix k k ℝ) :
    |M.trace| ≤ Real.sqrt (Fintype.card k) * frobNorm M := by
  have hcs : (∑ i : k, |M i i|) ^ 2 ≤ (Fintype.card k : ℝ) * ∑ i : k, (M i i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : k ↦ (1 : ℝ)) (fun i ↦ |M i i|)
    simpa only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sq_abs] using h
  have hdiag_le : ∑ i : k, (M i i) ^ 2 ≤ (Mᵀ * M).trace := by
    rw [trace_transpose_mul_self_eq_sum_sq]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (M i j)) (Finset.mem_univ i)
  have hsq : |M.trace| ^ 2 ≤ (Fintype.card k : ℝ) * (Mᵀ * M).trace := by
    have habs : |M.trace| ≤ ∑ i : k, |M i i| := by
      simpa only [Matrix.trace, Matrix.diag] using Finset.abs_sum_le_sum_abs (fun i : k ↦ M i i) _
    calc |M.trace| ^ 2 ≤ (∑ i : k, |M i i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (Fintype.card k : ℝ) * ∑ i : k, (M i i) ^ 2 := hcs
      _ ≤ (Fintype.card k : ℝ) * (Mᵀ * M).trace :=
          mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), ← frobNorm_def] at h

/-- **Frobenius-norm `FloatingPoint.flMatMul` error bound (`arXiv:2205.13355v3`, eq. (2.18))**:
`frobNorm (flMatMul A Ω δ η - A * Ω) ≤ gammaConst n u_p * frobNorm A * frobNorm Ω`. -/
theorem frobNorm_flMatMul_sub_le {I K : Type*} [Fintype I] [Fintype K] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (Ω : Matrix (Fin n) K ℝ) (δ η : I → K → Fin n → ℝ) {u_p : ℝ}
    (hu : 0 ≤ u_p) (hnu : (n : ℝ) * u_p < 1) (hδ : ∀ i k j, |δ i k j| ≤ u_p)
    (hη : ∀ i k j, |η i k j| ≤ u_p) :
    frobNorm (FloatingPoint.flMatMul A Ω δ η - A * Ω) ≤
      FloatingPoint.gammaConst n u_p * frobNorm A * frobNorm Ω := by
  rw [show FloatingPoint.flMatMul A Ω δ η - A * Ω = -(A * Ω - FloatingPoint.flMatMul A Ω δ η) by
    abel, frobNorm_neg, frobNorm_def, frobNorm_def, frobNorm_def]
  exact FloatingPoint.sqrt_trace_sub_flMatMul_le_gammaConst A Ω δ η hu hnu hδ hη

end FrobeniusNorm

/-! ### 2. Sketch Conditioning `κ̃(Ω)` and Shifted Section 2.2 Preliminary Results -/

section PreliminaryShiftedBounds

/-- **Sketch conditioning factor** `κ̃(Ω) = frobNorm Ω * ‖(W₁ᵀ * Ω).pinv‖`
(`arXiv:2205.13355v3`, Section 2.1, eq. (2.10)). -/
noncomputable def sketchCondKappa {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hkn : k ≤ n) (Ω : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  frobNorm Ω * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖

/-- Definitional expansion of `sketchCondKappa`. -/
theorem sketchCondKappa_def {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hkn : k ≤ n) (Ω : Matrix (Fin n) (Fin k) ℝ) :
    sketchCondKappa hA hkn Ω = frobNorm Ω * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ := by rfl

/-- Nonnegativity `0 ≤ sketchCondKappa hA hkn Ω`. -/
theorem sketchCondKappa_nonneg {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hkn : k ≤ n) (Ω : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ sketchCondKappa hA hkn Ω :=
  mul_nonneg (frobNorm_nonneg Ω) (norm_nonneg _)

/-- Norm identity `‖(Ωᵀ * W₁).pinv‖ = ‖(W₁ᵀ * Ω).pinv‖`. -/
theorem l2_opNorm_pinv_transpose_mul_eq {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hkn : k ≤ n) (Ω : Matrix (Fin n) (Fin k) ℝ) :
    ‖(Ωᵀ * topEigenvectors hA hkn).pinv‖ = ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ := by
  have htr : Ωᵀ * topEigenvectors hA hkn = ((topEigenvectors hA hkn)ᵀ * Ω)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  rw [htr, pinv_conjTranspose, l2_opNorm_conjTranspose]

/-- Reciprocal smallest-singular-value formula for `‖(W₁ᵀ * Ω).pinv‖` when `W₁ᵀ * Ω` is
full-rank (`0 < σ_{k-1}(W₁ᵀ * Ω)`). -/
theorem l2_opNorm_pinv_topEigenvectors_mul_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ =
      ((toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))⁻¹ := by
  have h := l2_opNorm_pinv_of_pos_singularValues (M := (topEigenvectors hA hkn)ᵀ * Ω)
    (by simp [hk]) (by simpa only [Fintype.card_fin] using hσW)
  simpa only [Fintype.card_fin] using h

/-- Lower bound `√k ≤ sketchCondKappa hA hkn Ω` whenever `1 ≤ k ≤ n` and `W₁ᵀ * Ω` is
nonsingular (`0 < σ_{k-1}(W₁ᵀ * Ω)`). -/
theorem sqrt_le_sketchCondKappa {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    Real.sqrt k ≤ sketchCondKappa hA hkn Ω := by
  let B : Matrix (Fin k) (Fin k) ℝ := (topEigenvectors hA hkn)ᵀ * Ω
  have hB_unit : IsUnit B := by
    have hpd := posDef_self_mul_transpose_of_pos_singularValues (M := B) (by simp [hk])
      (by simpa only [Fintype.card_fin] using hσW)
    have hdet : IsUnit (B * Bᵀ).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
    rw [det_mul, det_transpose] at hdet
    exact (isUnit_iff_isUnit_det B).mpr (isUnit_of_mul_isUnit_left hdet)
  have hW1_norm : ‖(topEigenvectors hA hkn)ᵀ‖ ≤ 1 := by
    have hsq : ‖topEigenvectors hA hkn‖ * ‖topEigenvectors hA hkn‖ =
        ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_topEigenvectors_mul_self] using
        (l2_opNorm_conjTranspose_mul_self (topEigenvectors hA hkn)).symm
    have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    have hW1 : ‖topEigenvectors hA hkn‖ ≤ 1 := by nlinarith [norm_nonneg (topEigenvectors hA hkn)]
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hB_le : frobNorm B ≤ frobNorm Ω := by
    calc frobNorm B ≤ ‖(topEigenvectors hA hkn)ᵀ‖ * frobNorm Ω :=
          frobNorm_mul_le_l2_opNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm Ω := mul_le_mul_of_nonneg_right hW1_norm (frobNorm_nonneg Ω)
      _ = frobNorm Ω := one_mul _
  have hid : (1 : Matrix (Fin k) (Fin k) ℝ) = B * B.pinv := by
    rw [IsUnit.pinv_eq_inv hB_unit, mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB_unit)]
  calc Real.sqrt k = frobNorm (1 : Matrix (Fin k) (Fin k) ℝ) := by
        rw [frobNorm_one, Fintype.card_fin]
    _ = frobNorm (B * B.pinv) := by rw [hid]
    _ ≤ frobNorm B * ‖B.pinv‖ := frobNorm_mul_le_frobNorm_mul_l2_opNorm B B.pinv
    _ ≤ frobNorm Ω * ‖B.pinv‖ := mul_le_mul_of_nonneg_right hB_le (norm_nonneg _)

/-- Lower bound `1 ≤ sketchCondKappa hA hkn Ω` for `1 ≤ k ≤ n` and nonsingular `W₁ᵀ * Ω`. -/
theorem one_le_sketchCondKappa {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    1 ≤ sketchCondKappa hA hkn Ω :=
  (Real.one_le_sqrt.mpr (by exact_mod_cast hk)).trans (sqrt_le_sketchCondKappa hk hkn hA hσW)

/-- For orthonormal `Ω` (`Ωᵀ * Ω = 1`), `frobNorm Ω ≤ sketchCondKappa hA hkn Ω` (and hence
`frobNorm Ω ^ 2 ≤ sketchCondKappa hA hkn Ω ^ 2`). -/
theorem frobNorm_sq_le_sketchCondKappa_sq_of_orthonormal {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hΩ : Ωᵀ * Ω = 1)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    frobNorm Ω ^ 2 ≤ sketchCondKappa hA hkn Ω ^ 2 := by
  have hQ : frobNorm Ω = Real.sqrt k := by
    simpa only [Fintype.card_fin] using frobNorm_of_orthonormal hΩ
  rw [hQ]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_le_sketchCondKappa hk hkn hA hσW) 2

/-- **Section 2.2 weighted pseudoinverse bound (`arXiv:2205.13355v3`, eq. (2.14))**:
`‖weightedPinv A X‖ ≤ √(l2PinvCondNumber (A.truncatedSVD k)) * ‖(Xᵀ * W₁).pinv‖`. -/
theorem l2_opNorm_weightedPinv_le_sqrt_cond_mul_pinv {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {X : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    ‖weightedPinv A X‖ ≤
      Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) *
        ‖(Xᵀ * topEigenvectors hA hkn).pinv‖ := by
  rw [l2_opNorm_pinv_transpose_mul_eq, l2_opNorm_pinv_topEigenvectors_mul_eq hk hkn hA hσW,
    ← div_eq_mul_inv]
  exact l2_opNorm_weightedPinv_le_of_topEigenvectors hk hkn hA hσA hσW

/-- **Section 2.2 inverse Gram bound (`arXiv:2205.13355v3`, eq. (2.15))**:
`‖(Xᵀ * A * X)⁻¹‖ ≤ ‖(Xᵀ * W₁).pinv‖ ^ 2 * ‖(A.truncatedSVD k).pinv‖`. -/
theorem l2_opNorm_inv_transpose_mul_self_le_pinv_sq_mul_pinv {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {X : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1))
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * X)).singularValues (k - 1)) :
    ‖(Xᵀ * A * X)⁻¹‖ ≤
      ‖(Xᵀ * topEigenvectors hA hkn).pinv‖ ^ 2 * ‖(A.truncatedSVD k).pinv‖ := by
  rw [l2_opNorm_pinv_transpose_mul_eq, l2_opNorm_pinv_topEigenvectors_mul_eq hk hkn hA hσW,
    l2_opNorm_pinv_truncatedSVD hk hσA, inv_pow, ← mul_inv, mul_comm]
  exact l2_opNorm_inv_transpose_mul_self_le_of_topEigenvectors hk hkn hA hσA hσW

/-- Singular values of the shifted PSD matrix `A + ν • 1` (`0 ≤ ν`):
`σ_i(A + ν • 1) = σ_i(A) + ν` for every `i : Fin n`. -/
theorem singularValues_add_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {ν : ℝ} (hν : 0 ≤ ν) (i : Fin n) :
    (toEuclideanLin (A + ν • (1 : Matrix (Fin n) (Fin n) ℝ))).singularValues i =
      (toEuclideanLin A).singularValues i + ν := by
  let W : Matrix (Fin n) (Fin n) ℝ := sortedEigenmatrix hA
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      transpose_sortedEigenmatrix_mul_self hA
  let U : Matrix.unitaryGroup (Fin n) ℝ := ⟨W, hW_mem⟩
  have hfac : A + ν • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun j : Fin n ↦ (toEuclideanLin A).singularValues j + ν) *
        (star U : Matrix (Fin n) (Fin n) ℝ) := by
    have hI : ν • (1 : Matrix (Fin n) (Fin n) ℝ) =
        W * diagonal (fun _ : Fin n ↦ ν) * Wᵀ := by
      have hdiag : diagonal (fun _ : Fin n ↦ ν) = ν • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        sortedEigenmatrix_mul_transpose_self hA]
    have hdiag_add : diagonal (fun j : Fin n ↦ (toEuclideanLin A).singularValues j + ν) =
        diagonal (fun j : Fin n ↦ (toEuclideanLin A).singularValues j) +
          diagonal (fun _ : Fin n ↦ ν) := by
      ext r c; by_cases hrc : r = c <;> simp [hrc]
    rw [show (U : Matrix (Fin n) (Fin n) ℝ) = W from rfl,
      show (star U : Matrix (Fin n) (Fin n) ℝ) = Wᵀ by
        change Wᴴ = Wᵀ; exact conjTranspose_eq_transpose_of_trivial W,
      hdiag_add, Matrix.mul_add, Matrix.add_mul, ← sortedEigenmatrix_spec hA, ← hI]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary _
    (fun j ↦ (toEuclideanLin A).singularValues j + ν)
    (fun j ↦ add_nonneg ((toEuclideanLin A).singularValues_nonneg j) hν)
    (fun a b hab ↦ add_le_add ((toEuclideanLin A).singularValues_antitone hab) le_rfl)
    U (star U) hfac i

/-- Spectral norm of a shifted PSD matrix `A + ν • 1` (`1 ≤ n`, `0 ≤ ν`):
`‖A + ν • 1‖ = ‖A‖ + ν`. -/
theorem l2_opNorm_add_smul_one {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν) :
    ‖A + ν • (1 : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ + ν := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hAν : (A + ν • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    hA.add (PosSemidef.one.smul hν)
  rw [l2_opNorm_eq_singularValues_zero hAν, l2_opNorm_eq_singularValues_zero hA]
  exact singularValues_add_smul_one hA hν ⟨0, by omega⟩

/-- Shifted top-eigenvector Loewner lower bound:
`(σ_{k-1}(A) + ν) • (W₁ * W₁ᵀ) ≤ A + ν • 1` for `1 ≤ k ≤ n` and `0 ≤ ν`. -/
theorem smul_topEigenvectors_mul_transpose_le_add_smul {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν) :
    ((toEuclideanLin A).singularValues (k - 1) + ν) •
      (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ) ≤ A + ν • 1 := by
  rw [add_smul]
  have hP_le_one : topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ ≤ 1 := by
    have hproj : (1 : Matrix (Fin n) (Fin n) ℝ) -
        topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ =
        (1 - topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ) *
        (1 - topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ)ᴴ := by
      have hW := transpose_topEigenvectors_mul_self hA hkn
      have hsym : (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ)ᴴ =
          topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
      rw [conjTranspose_sub, conjTranspose_one, hsym, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc (topEigenvectors hA hkn)ᵀ, hW, Matrix.one_mul, Matrix.one_mul]
      abel
    rw [Matrix.le_iff, hproj]
    exact posSemidef_self_mul_conjTranspose _
  have hν_le : ν • (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ) ≤ ν • 1 := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hP_le_one).smul hν
  exact add_le_add (smul_topEigenvectors_mul_transpose_le hA hk) hν_le

private lemma sqrt_shifted_singularValues_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    (Ω : Matrix (Fin n) (Fin k) ℝ) :
    Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) *
        (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ≤
      (toEuclideanLin (Ωᵀ * CFC.sqrt (A + ν • 1))).singularValues (k - 1) := by
  let Aν : Matrix (Fin n) (Fin n) ℝ := A + ν • 1
  have hAν : Aν.PosSemidef := hA.add (PosSemidef.one.smul hν)
  let lam : ℝ := (toEuclideanLin A).singularValues (k - 1) + ν
  have hlam_nn : 0 ≤ lam := add_nonneg ((toEuclideanLin A).singularValues_nonneg _) hν
  by_cases hlam_zero : lam = 0
  · rw [show (toEuclideanLin A).singularValues (k - 1) + ν = lam from rfl, hlam_zero,
      Real.sqrt_zero, zero_mul]
    exact (toEuclideanLin (Ωᵀ * CFC.sqrt (A + ν • 1))).singularValues_nonneg _
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam_zero)
    have hSt : (CFC.sqrt Aν)ᵀ = CFC.sqrt Aν := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aν)).isHermitian.eq
    have hadj : (toEuclideanLin (Ωᵀ * CFC.sqrt Aν)).singularValues (k - 1) =
        (toEuclideanLin (CFC.sqrt Aν * Ω)).singularValues (k - 1) := by
      have htr : Ωᵀ * CFC.sqrt Aν = (CFC.sqrt Aν * Ω)ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hSt]
      rw [htr, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [hadj]
    have hloew := Matrix.le_iff.mp (smul_topEigenvectors_mul_transpose_le_add_smul hk hkn hA hν)
    have hgram_loew :
        (Aν - lam • (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ)).PosSemidef :=
      hloew
    have hgram : (Ωᵀ * Aν * Ω -
        lam • (((topEigenvectors hA hkn)ᵀ * Ω)ᵀ * ((topEigenvectors hA hkn)ᵀ * Ω))).PosSemidef := by
      have heq : Ωᵀ * Aν * Ω -
          lam • (((topEigenvectors hA hkn)ᵀ * Ω)ᵀ * ((topEigenvectors hA hkn)ᵀ * Ω)) =
          Ωᴴ * (Aν - lam • (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ)) * Ω := by
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [heq]
      exact hgram_loew.conjTranspose_mul_mul_same Ω
    have hSX : (CFC.sqrt Aν * Ω)ᵀ * (CFC.sqrt Aν * Ω) = Ωᵀ * Aν * Ω := by
      rw [transpose_mul, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt Aν) (CFC.sqrt Aν) Ω,
        CFC.sqrt_mul_sqrt_self Aν hAν.nonneg, ← Matrix.mul_assoc]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin k),
        ‖toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω) x‖ ≤
          (Real.sqrt lam)⁻¹ * ‖toEuclideanLin (CFC.sqrt Aν * Ω) x‖ := fun x ↦ by
      have hnn := hgram.dotProduct_mulVec_nonneg x.ofLp
      have hnorm_sq : ∀ {r : Type} [Fintype r] [DecidableEq r] (M : Matrix r (Fin k) ℝ),
          dotProduct x.ofLp ((Mᵀ * M) *ᵥ x.ofLp) = ‖toEuclideanLin M x‖ ^ 2 := fun M ↦ by
        symm
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
          ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
          toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rfl
      rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg, hnorm_sq, ← hSX, hnorm_sq] at hnn
      have hsq : ‖toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω) x‖ ^ 2 ≤
          ((Real.sqrt lam)⁻¹ * ‖toEuclideanLin (CFC.sqrt Aν * Ω) x‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le]
        exact (le_inv_mul_iff₀ hlam_pos).mpr hnn
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsv := LinearMap.singularValues_le_mul_of_norm_apply_le hpt (k - 1)
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hlam_pos)).mp hsv

/-- Positive definiteness of the shifted Gram matrix `Ωᵀ * (A + ν • 1) * Ω` whenever
`0 < σ_{k-1}(A) + ν` and `0 < σ_{k-1}(W₁ᵀ * Ω)`. -/
theorem posDef_transpose_mul_shifted_mul_self {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    (Ωᵀ * (A + ν • 1) * Ω).PosDef := by
  let Aν : Matrix (Fin n) (Fin n) ℝ := A + ν • 1
  have hAν : Aν.PosSemidef := hA.add (PosSemidef.one.smul hν)
  have hSt : (CFC.sqrt Aν)ᵀ = CFC.sqrt Aν := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aν)).isHermitian.eq
  have hgram : Ωᵀ * Aν * Ω = (Ωᵀ * CFC.sqrt Aν) * (Ωᵀ * CFC.sqrt Aν)ᵀ := by
    calc Ωᵀ * Aν * Ω = Ωᵀ * (CFC.sqrt Aν * CFC.sqrt Aν) * Ω := by
          rw [CFC.sqrt_mul_sqrt_self Aν hAν.nonneg]
      _ = (Ωᵀ * CFC.sqrt Aν) * (Ωᵀ * CFC.sqrt Aν)ᵀ := by
          rw [transpose_mul, transpose_transpose, hSt]; simp only [Matrix.mul_assoc]
  rw [hgram]
  have hp : 0 < Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) *
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr hσA) hσW
  exact posDef_self_mul_transpose_of_pos_singularValues (by simp [hk])
    (by simpa only [Fintype.card_fin] using
      lt_of_lt_of_le hp (sqrt_shifted_singularValues_le hk hkn hA hν Ω))

/-- **Shifted weighted pseudoinverse bound (`arXiv:2205.13355v3`, eq. (2.14) for `A + ν • 1`)**:
`‖weightedPinv (A + ν • 1) Ω‖ ≤ √(κ₂((A + ν • 1)_k)) * ‖(W₁ᵀ * Ω).pinv‖`. -/
theorem l2_opNorm_weightedPinv_shifted_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    ‖weightedPinv (A + ν • 1) Ω‖ ≤
      Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
        ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ := by
  let Aν : Matrix (Fin n) (Fin n) ℝ := A + ν • 1
  have hAν : Aν.PosSemidef := hA.add (PosSemidef.one.smul hν)
  have hσAν : (toEuclideanLin Aν).singularValues (k - 1) =
      (toEuclideanLin A).singularValues (k - 1) + ν := by
    have hlt : k - 1 < n := by omega
    exact singularValues_add_smul_one hA hν ⟨k - 1, hlt⟩
  have hle := sqrt_shifted_singularValues_le hk hkn hA hν Ω
  have hp : 0 < Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) *
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr hσA) hσW
  have hM : 0 < (toEuclideanLin (Ωᵀ * CFC.sqrt Aν)).singularValues (Fintype.card (Fin k) - 1) := by
    simpa only [Fintype.card_fin] using lt_of_lt_of_le hp hle
  rw [l2_opNorm_pinv_topEigenvectors_mul_eq hk hkn hA hσW, ← div_eq_mul_inv]
  calc ‖weightedPinv Aν Ω‖
      ≤ Real.sqrt (l2PinvCondNumber (Aν.truncatedSVD (Fintype.card (Fin k)))) *
          weightedPinvGapRatio Aν Ω (Fintype.card (Fin k)) :=
        l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio hAν (by simp [hk]) hM
    _ = Real.sqrt (l2PinvCondNumber (Aν.truncatedSVD k)) *
          (Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) /
            (toEuclideanLin (Ωᵀ * CFC.sqrt Aν)).singularValues (k - 1)) := by
        rw [Fintype.card_fin, weightedPinvGapRatio_def, hσAν]
    _ ≤ Real.sqrt (l2PinvCondNumber (Aν.truncatedSVD k)) *
          (Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) /
            (Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) *
              (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))) := by
        gcongr
    _ = Real.sqrt (l2PinvCondNumber (Aν.truncatedSVD k)) /
          (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) := by
        field_simp [(Real.sqrt_pos.mpr hσA).ne', hσW.ne']

/-- **Shifted inverse Gram bound (`arXiv:2205.13355v3`, eq. (2.15) for `A + ν • 1`)**:
`‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ ≤ ‖(W₁ᵀ * Ω).pinv‖ ^ 2 * ‖((A + ν • 1).truncatedSVD k).pinv‖`. -/
theorem l2_opNorm_inv_transpose_mul_shifted_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1)) :
    ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ ≤
      ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2 * ‖((A + ν • 1).truncatedSVD k).pinv‖ := by
  let Aν : Matrix (Fin n) (Fin n) ℝ := A + ν • 1
  have hAν : Aν.PosSemidef := hA.add (PosSemidef.one.smul hν)
  have hσAν : (toEuclideanLin Aν).singularValues (k - 1) =
      (toEuclideanLin A).singularValues (k - 1) + ν := by
    have hlt : k - 1 < n := by omega
    exact singularValues_add_smul_one hA hν ⟨k - 1, hlt⟩
  have hSt : (CFC.sqrt Aν)ᵀ = CFC.sqrt Aν := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Aν)).isHermitian.eq
  have hgram : Ωᵀ * Aν * Ω = (Ωᵀ * CFC.sqrt Aν) * (Ωᵀ * CFC.sqrt Aν)ᵀ := by
    calc Ωᵀ * Aν * Ω = Ωᵀ * (CFC.sqrt Aν * CFC.sqrt Aν) * Ω := by
          rw [CFC.sqrt_mul_sqrt_self Aν hAν.nonneg]
      _ = (Ωᵀ * CFC.sqrt Aν) * (Ωᵀ * CFC.sqrt Aν)ᵀ := by
          rw [transpose_mul, transpose_transpose, hSt]; simp only [Matrix.mul_assoc]
  have hle := sqrt_shifted_singularValues_le hk hkn hA hν Ω
  have hp : 0 < Real.sqrt ((toEuclideanLin A).singularValues (k - 1) + ν) *
      (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) :=
    mul_pos (Real.sqrt_pos.mpr hσA) hσW
  have hM : 0 < (toEuclideanLin (Ωᵀ * CFC.sqrt Aν)).singularValues (Fintype.card (Fin k) - 1) := by
    simpa only [Fintype.card_fin] using lt_of_lt_of_le hp hle
  rw [hgram, l2_opNorm_inv_self_mul_transpose_of_pos_singularValues (by simp [hk]) hM,
    Fintype.card_fin, l2_opNorm_pinv_topEigenvectors_mul_eq hk hkn hA hσW,
    l2_opNorm_pinv_truncatedSVD hk (hσAν.symm ▸ hσA), hσAν]
  have hinv := pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hp hle).le) (inv_anti₀ hp hle) 2
  refine hinv.trans_eq ?_
  rw [mul_inv, mul_pow, inv_pow, Real.sq_sqrt hσA.le, mul_comm]

end PreliminaryShiftedBounds

/-! ### 3. Symmetric Perturbation PD, Heuristics (Section 2.4) & Assumptions (Section 2.5) -/

section HeuristicsAndAssumptions

/-- **Positive definiteness and inverse spectral norm bound under symmetric perturbation**:
if `M.PosDef`, `E.IsSymm`, and `‖M⁻¹‖ * ‖E‖ < 1`, then `(M + E).PosDef`,
`‖(M + E)⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖E‖)`, and `‖M * (M + E)⁻¹‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖)`. -/
theorem posDef_add_of_l2_opNorm_inv_mul_lt_one {k : Type*} [Fintype k] [DecidableEq k]
    {M E : Matrix k k ℝ} (hM : M.PosDef) (hE : E.IsSymm) (hθ : ‖M⁻¹‖ * ‖E‖ < 1) :
    (M + E).PosDef ∧
      ‖(M + E)⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖E‖) ∧
      ‖M * (M + E)⁻¹‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖) ∧
      ‖(M + E)⁻¹ * M‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖) := by
  have hB_symm : (M + E).IsSymm := hM.isHermitian.isSymm.add hE
  have hB_herm : (M + E).IsHermitian := isHermitian_iff_isSymm.mpr hB_symm
  have hden_pos : 0 < 1 - ‖M⁻¹‖ * ‖E‖ := sub_pos.mpr hθ
  by_cases hk : Nonempty k
  · have hM_inv_norm : ‖M⁻¹‖ = (hM.isHermitian.isSymm.minEigenvalue)⁻¹ := by
      have heq : ‖LinearMap.toContinuousLinearMap (toEuclideanLin M⁻¹)‖ = ‖M⁻¹‖ := rfl
      rw [← heq, ← hM.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hM.maxEigenvalue_inv]
    have hE_lt : ‖E‖ < hM.isHermitian.isSymm.minEigenvalue := by
      have hlt : (hM.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖E‖ < 1 := hM_inv_norm ▸ hθ
      simpa only [mul_one] using (inv_mul_lt_iff₀ hM.isSymm_minEigenvalue_pos).mp hlt
    have hray : ∀ x : k → ℝ,
        (hM.isHermitian.isSymm.minEigenvalue - ‖E‖) * dotProduct x x ≤
          dotProduct x ((M + E) *ᵥ x) := fun x ↦ by
      rw [add_mulVec, dotProduct_add]
      have hM_ray := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x
      let u : EuclideanSpace ℝ k := WithLp.toLp 2 x
      have hu_sq : ‖u‖ ^ 2 = dotProduct x x := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [u, dotProduct, sq]
      have habs : |dotProduct x (E *ᵥ x)| ≤ ‖E‖ * dotProduct x x := by
        calc |dotProduct x (E *ᵥ x)| = |⟪u, toEuclideanLin E u⟫| := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
          _ ≤ ‖u‖ * (‖E‖ * ‖u‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              ((LinearMap.toContinuousLinearMap (toEuclideanLin E)).le_opNorm u) (norm_nonneg u))
          _ = ‖E‖ * dotProduct x x := by rw [← hu_sq]; ring
      linarith [(abs_le.mp habs).1]
    have hB_pd : (M + E).PosDef := PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ by
      rw [star_trivial]
      have hx_pos : 0 < dotProduct x x := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hE_lt) hx_pos) (hray x)
    have hB_min_ge : hM.isHermitian.isSymm.minEigenvalue - ‖E‖ ≤ hB_symm.minEigenvalue :=
      hB_symm.le_minEigenvalue_of_forall_dotProduct_le hray
    have hB_inv_norm : ‖(M + E)⁻¹‖ ≤ ‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖E‖) := by
      have hBeq : ‖(M + E)⁻¹‖ = (hB_pd.isHermitian.isSymm.minEigenvalue)⁻¹ := by
        have heq : ‖LinearMap.toContinuousLinearMap (toEuclideanLin (M + E)⁻¹)‖ = ‖(M + E)⁻¹‖ := rfl
        rw [← heq, ← hB_pd.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hB_pd.maxEigenvalue_inv]
      rw [hBeq]
      have hmin_eq : hB_pd.isHermitian.isSymm.minEigenvalue = hB_symm.minEigenvalue := rfl
      rw [hmin_eq]
      have hinv := inv_anti₀ (sub_pos.mpr hE_lt) hB_min_ge
      refine hinv.trans_eq ?_
      rw [hM_inv_norm]
      field_simp [hM.isSymm_minEigenvalue_pos.ne', (sub_pos.mpr hE_lt).ne']
    have h1_norm : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    have hdetB : IsUnit (M + E).det := (isUnit_iff_isUnit_det _).mp hB_pd.isUnit
    have hMB_inv : M * (M + E)⁻¹ = 1 - E * (M + E)⁻¹ := by
      calc M * (M + E)⁻¹ = ((M + E) - E) * (M + E)⁻¹ := by congr 1; abel
        _ = (M + E) * (M + E)⁻¹ - E * (M + E)⁻¹ := Matrix.sub_mul _ _ _
        _ = 1 - E * (M + E)⁻¹ := by rw [mul_nonsing_inv (M + E) hdetB]
    have hBM_inv : (M + E)⁻¹ * M = 1 - (M + E)⁻¹ * E := by
      calc (M + E)⁻¹ * M = (M + E)⁻¹ * ((M + E) - E) := by congr 1; abel
        _ = (M + E)⁻¹ * (M + E) - (M + E)⁻¹ * E := Matrix.mul_sub _ _ _
        _ = 1 - (M + E)⁻¹ * E := by rw [nonsing_inv_mul (M + E) hdetB]
    have hstep : 1 + ‖E‖ * ‖(M + E)⁻¹‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖) := by
      calc 1 + ‖E‖ * ‖(M + E)⁻¹‖
          ≤ 1 + ‖E‖ * (‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖E‖)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hB_inv_norm (norm_nonneg E))
        _ = 1 / (1 - ‖M⁻¹‖ * ‖E‖) := by
            have hne : 1 - ‖E‖ * ‖M⁻¹‖ ≠ 0 := by rw [mul_comm]; exact hden_pos.ne'
            rw [mul_comm ‖M⁻¹‖ ‖E‖]
            field_simp [hne]; ring
    have hMB_le : ‖M * (M + E)⁻¹‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖) := by
      rw [hMB_inv]
      exact (norm_sub_le _ _).trans <|
        (add_le_add h1_norm (l2_opNorm_mul E (M + E)⁻¹)).trans hstep
    have hBM_le : ‖(M + E)⁻¹ * M‖ ≤ 1 / (1 - ‖M⁻¹‖ * ‖E‖) := by
      rw [hBM_inv]
      refine (norm_sub_le _ _).trans ?_
      have hmul := (l2_opNorm_mul (M + E)⁻¹ E).trans_eq (mul_comm _ _)
      exact (add_le_add h1_norm hmul).trans hstep
    exact ⟨hB_pd, hB_inv_norm, hMB_le, hBM_le⟩
  · have : IsEmpty k := not_nonempty_iff.mp hk
    have hB_pd : (M + E).PosDef :=
      PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
    have hzero : ∀ X : Matrix k k ℝ, ‖X‖ = 0 := fun X ↦ by
      rw [show X = 0 from Subsingleton.elim X 0, norm_zero]
    exact ⟨hB_pd, by simp [hzero], by simp [hzero], by simp [hzero]⟩


/-- **Full practical Frobenius precision heuristic (`arXiv:2205.13355v3`, Section 2.4,
eq. (2.40))**:
`n⁻¹/² * (λ_k / λ_max) * ((∑_{i=k}^{n-1} λ_i) / frobNorm A)`. -/
noncomputable def frobHeuristicFull {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt n)⁻¹ * ((toEuclideanLin A).singularValues (k - 1) / ‖A‖) *
    ((∑ i ∈ Finset.Ico k n, (toEuclideanLin A).singularValues i) / frobNorm A)

/-- **Simplified practical Frobenius precision heuristic (`arXiv:2205.13355v3`, Section 2.4,
eq. (2.41))**: `n⁻¹/² * (λ_k / λ_max)`. -/
noncomputable def frobHeuristicSimple {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt n)⁻¹ * ((toEuclideanLin A).singularValues (k - 1) / ‖A‖)

/-- Nonnegativity of `frobHeuristicFull A k`. -/
theorem frobHeuristicFull_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    0 ≤ frobHeuristicFull A k := by
  unfold frobHeuristicFull
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (div_nonneg ((toEuclideanLin A).singularValues_nonneg _) (norm_nonneg _)))
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ (toEuclideanLin A).singularValues_nonneg _)
      (frobNorm_nonneg _))

/-- Nonnegativity of `frobHeuristicSimple A k`. -/
theorem frobHeuristicSimple_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    0 ≤ frobHeuristicSimple A k := by
  unfold frobHeuristicSimple
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (div_nonneg ((toEuclideanLin A).singularValues_nonneg _) (norm_nonneg _))

/-- **Shifted Gram minimum eigenvalue lower bound (`arXiv:2205.13355v3`, Section 2.5, eq. (2.42))**:
for `1 ≤ k ≤ n`, PSD `A`, and `0 ≤ ν`,
`σ_{k-1}(W₁ᵀ * Ω)² * σ_{k-1}(A) + ν * σ_{k-1}(Ω)² ≤ λ_min(Ωᵀ * (A + ν • 1) * Ω)`. -/
theorem minEigenvalue_shiftedGram_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    (Ω : Matrix (Fin n) (Fin k) ℝ) :
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hsym : (Ωᵀ * (A + ν • 1) * Ω).IsSymm := by
      have hAν := hA.isHermitian.isSymm.add (isSymm_one.smul ν)
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hAν.eq, Matrix.mul_assoc]
    (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ^ 2 *
        (toEuclideanLin A).singularValues (k - 1) +
      ν * (toEuclideanLin Ω).singularValues (k - 1) ^ 2 ≤ hsym.minEigenvalue := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hAν : (A + ν • 1).IsSymm := hA.isHermitian.isSymm.add (isSymm_one.smul ν)
  have hsym : (Ωᵀ * (A + ν • 1) * Ω).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hAν.eq, Matrix.mul_assoc]
  refine hsym.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
  have hquad_split : dotProduct x ((Ωᵀ * (A + ν • 1) * Ω) *ᵥ x) =
      dotProduct x ((Ωᵀ * A * Ω) *ᵥ x) + ν * dotProduct x ((Ωᵀ * Ω) *ᵥ x) := by
    have heq : Ωᵀ * (A + ν • 1) * Ω = Ωᵀ * A * Ω + ν • (Ωᵀ * Ω) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hquad_split]
  have hnorm_sq : ∀ {r : Type} [Fintype r] [DecidableEq r] (M : Matrix r (Fin k) ℝ),
      dotProduct x ((Mᵀ * M) *ᵥ x) = ‖toEuclideanLin M (WithLp.toLp 2 x)‖ ^ 2 := fun M ↦ by
    symm
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  have hσ_lb : ∀ {r : Type} [Fintype r] [DecidableEq r] (M : Matrix r (Fin k) ℝ),
      (toEuclideanLin M).singularValues (k - 1) * ‖WithLp.toLp 2 x‖ ≤
        ‖toEuclideanLin M (WithLp.toLp 2 x)‖ := fun M ↦ by
    let L := toEuclideanLin M
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hsq_lb : (L.singularValues (k - 1)) ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        ‖L (WithLp.toLp 2 x)‖ ^ 2 := by
      let v := L.rightSingularBasis
      have hx_norm := v.sum_sq_norm_inner_right (WithLp.toLp 2 x)
      have hLx_norm : ‖L (WithLp.toLp 2 x)‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))),
            (L.singularValues i) ^ 2 * ‖⟪v i, WithLp.toLp 2 x⟫‖ ^ 2 := by
        have hdecomp : WithLp.toLp 2 x = ∑ i, ⟪v i, WithLp.toLp 2 x⟫ • v i :=
          (v.sum_repr' (WithLp.toLp 2 x)).symm
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        have horth : ∀ i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))), i ≠ j →
            ⟪L (⟪v i, WithLp.toLp 2 x⟫ • v i), L (⟪v j, WithLp.toLp 2 x⟫ • v j)⟫ = 0 :=
          fun i j hij ↦ by
            rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
              L.inner_apply_rightSingularBasis]
            have h0 : ⟪L.rightSingularBasis i, v j⟫ = 0 := v.orthonormal.2 hij
            rw [h0, mul_zero, mul_zero, mul_zero]
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
          (fun h ↦ (h (Finset.mem_univ i)).elim), map_smul, inner_smul_left, inner_smul_right,
          L.inner_apply_rightSingularBasis]
        have h1 : ⟪L.rightSingularBasis i, v i⟫ = 1 := by
          change ⟪v i, v i⟫ = 1
          rw [real_inner_self_eq_norm_sq, v.orthonormal.1 i, one_pow]
        rw [h1, mul_one, Real.norm_eq_abs, sq_abs]
        simp only [conj_trivial, RCLike.ofReal_real_eq_id, id_eq]; ring
      rw [hLx_norm, ← hx_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_lt : (i : ℕ) < k := lt_of_lt_of_eq i.isLt hfin
      have hi_le : (i : ℕ) ≤ k - 1 := by omega
      have hmono := L.singularValues_antitone hi_le
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (L.singularValues_nonneg _) hmono 2) (sq_nonneg _)
    have h := Real.sqrt_le_sqrt hsq_lb
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (L.singularValues_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have h1 : (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ^ 2 *
      (toEuclideanLin A).singularValues (k - 1) * dotProduct x x ≤
      dotProduct x ((Ωᵀ * A * Ω) *ᵥ x) := by
    have hloew := Matrix.le_iff.mp (smul_topEigenvectors_mul_transpose_le (hkn := hkn) hA hk)
    have hconj := hloew.conjTranspose_mul_mul_same Ω
    have hnn := hconj.dotProduct_mulVec_nonneg x
    have heq : Ωᴴ * (A - ((toEuclideanLin A).singularValues (k - 1)) •
        (topEigenvectors hA hkn * (topEigenvectors hA hkn)ᵀ)) * Ω =
        Ωᵀ * A * Ω - ((toEuclideanLin A).singularValues (k - 1)) •
          (((topEigenvectors hA hkn)ᵀ * Ω)ᵀ * ((topEigenvectors hA hkn)ᵀ * Ω)) := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [heq, star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg, hnorm_sq] at hnn
    have hlb := hσ_lb ((topEigenvectors hA hkn)ᵀ * Ω)
    have hlb_sq : (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ^ 2 *
        dotProduct x x ≤
          ‖toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω) (WithLp.toLp 2 x)‖ ^ 2 := by
      have hx_sq : ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [← hx_sq, ← mul_pow]
      exact pow_le_pow_left₀
        (mul_nonneg ((toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues_nonneg _)
          (norm_nonneg _)) hlb 2
    have h2 := mul_le_mul_of_nonneg_left hlb_sq ((toEuclideanLin A).singularValues_nonneg (k - 1))
    calc (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ^ 2 *
            (toEuclideanLin A).singularValues (k - 1) * dotProduct x x
        = (toEuclideanLin A).singularValues (k - 1) *
            ((toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1) ^ 2 *
              dotProduct x x) := by ring
      _ ≤ (toEuclideanLin A).singularValues (k - 1) *
            ‖toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω) (WithLp.toLp 2 x)‖ ^ 2 := h2
      _ ≤ dotProduct x ((Ωᵀ * A * Ω) *ᵥ x) := hnn
  have h2 : ν * (toEuclideanLin Ω).singularValues (k - 1) ^ 2 * dotProduct x x ≤
      ν * dotProduct x ((Ωᵀ * Ω) *ᵥ x) := by
    rw [hnorm_sq Ω]
    have hlb := hσ_lb Ω
    have hx_sq : ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hlb_sq : (toEuclideanLin Ω).singularValues (k - 1) ^ 2 * dotProduct x x ≤
        ‖toEuclideanLin Ω (WithLp.toLp 2 x)‖ ^ 2 := by
      rw [← hx_sq, ← mul_pow]
      exact pow_le_pow_left₀
        (mul_nonneg ((toEuclideanLin Ω).singularValues_nonneg _) (norm_nonneg _)) hlb 2
    nlinarith [mul_le_mul_of_nonneg_left hlb_sq hν]
  linarith

/-- **Cholesky success guarantee (`arXiv:2205.13355v3`, Section 2.5.1, eq. (2.45))**:
if `M = Ωᵀ * (A + ν • 1) * Ω` is SPD, `Btilde = M + (Δ₂ - ΔCh)` is symmetric, and
`‖M⁻¹‖ * frobNorm (Δ₂ - ΔCh) < 1`, then `Btilde` is strictly positive definite (so Cholesky
factorization succeeds). -/
theorem posDef_tildeB_of_frobNorm_lt_one {k : Type*} [Fintype k] [DecidableEq k]
    {M Btilde Δ₂ ΔCh : Matrix k k ℝ} (hM : M.PosDef) (hBt : Btilde = M + (Δ₂ - ΔCh))
    (hE_symm : (Δ₂ - ΔCh).IsSymm) (hcond : ‖M⁻¹‖ * frobNorm (Δ₂ - ΔCh) < 1) :
    Btilde.PosDef := by
  rw [hBt]
  have hθ : ‖M⁻¹‖ * ‖Δ₂ - ΔCh‖ < 1 :=
    (mul_le_mul_of_nonneg_left (l2_opNorm_le_frobNorm _) (norm_nonneg _)).trans_lt hcond
  exact (posDef_add_of_l2_opNorm_inv_mul_lt_one hM hE_symm hθ).1

/-- **Proposed shift guarantee for orthonormal sketches (`arXiv:2205.13355v3`, Section 2.5.2,
eqs. (2.46)–(2.49))**: for orthonormal `Ω` (`Ωᵀ * Ω = 1`), `β = 1 - k * (3 * γ_n + k * γ_{k+1})`,
and `k * (3 * γ_n + k * γ_{k+1}) ≤ 1 / 2`, the proposed shift
`ν = 2 * k * (k + 7) * γ_n^{(p)} * ‖A‖_F`
strictly satisfies `(k + 6) * γ_n^{(p)} * ‖A‖_F * ‖Ω‖_F² < ν * β` whenever `0 < γ_n^{(p)}` and
`A ≠ 0`. -/
theorem shift_proposal_satisfies_cond {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ≠ 0) {Ω : Matrix (Fin n) (Fin k) ℝ} (hΩ : Ωᵀ * Ω = 1) {γ_p γ_n γ_kp1 : ℝ}
    (hγp : 0 < γ_p) (hβ_small : (k : ℝ) * (3 * γ_n + (k : ℝ) * γ_kp1) ≤ 1 / 2) :
    let β := 1 - (k : ℝ) * (3 * γ_n + (k : ℝ) * γ_kp1)
    let ν := 2 * (k : ℝ) * ((k : ℝ) + 7) * γ_p * frobNorm A
    ((k : ℝ) + 6) * γ_p * frobNorm A * frobNorm Ω ^ 2 < ν * β := by
  intro β ν
  have hΩ_sq : frobNorm Ω ^ 2 = k := by
    rw [frobNorm_of_orthonormal hΩ, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hA_pos : 0 < frobNorm A := by
    by_contra hle; push Not at hle
    have h0 : frobNorm A = 0 := le_antisymm hle (frobNorm_nonneg A)
    have htr0 : (Aᵀ * A).trace = 0 := by rw [← frobNorm_sq, h0, zero_pow two_ne_zero]
    rw [trace_transpose_mul_self_eq_sum_sq] at htr0
    apply hA; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg (A r c))).mp htr0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg (A i c))).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hβ_ge : (1 : ℝ) / 2 ≤ β := by dsimp [β]; linarith
  have hν_pos : 0 < ν := by dsimp [ν]; positivity
  rw [hΩ_sq]
  have hmul : ((k : ℝ) + 6) * γ_p * frobNorm A * (k : ℝ) <
      (k : ℝ) * ((k : ℝ) + 7) * γ_p * frobNorm A := by
    have hpos : 0 < (k : ℝ) * γ_p * frobNorm A := by positivity
    nlinarith
  have hνβ : (k : ℝ) * ((k : ℝ) + 7) * γ_p * frobNorm A ≤ ν * β := by
    have : ν * (1 / 2) ≤ ν * β := mul_le_mul_of_nonneg_left hβ_ge hν_pos.le
    dsimp [ν] at this ⊢; linarith
  exact lt_of_lt_of_le hmul hνβ

end HeuristicsAndAssumptions

end Papers.arxiv_2205_13355
