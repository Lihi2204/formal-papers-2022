module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Brand New
   K-FACs: Speeding up K-FAC with Online Decomposition Updates", arXiv:2210.08494 (v1),
   https://arxiv.org/abs/2210.08494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08494.CorrectionAndApplication

/-!
# Errata: Literal Algorithm 6 (Line 474) Light Correction Counterexample

Formalizes the counterexample refuting the literal assignment written in Algorithm 6
(line 474 of `B_KFAC_arxiv_V2.tex`):
`\tilde U_{\cdot,k}^{(l)}[:, \mathrm{col\_idx}] = U;`
`\tilde D_{\cdot,k}^{(l)}[:, \mathrm{col\_idx}] = D`,
where `Q := \tilde U_{\cdot,k}^{(l)}[:, \mathrm{col\_idx}] ∈ ℝ^{d × n_crc}` and
`U D Uᵀ = symmetric_EVD(Qᵀ M_k Q)` with `U, D ∈ ℝ^{n_crc × n_crc}`.

1. **Non-square shape obstruction (`n_crc < r ≤ d`)**: Algorithm 6 line 460 specifies
   `n_crc < r ≤ d`, so `d > n_crc`. Consequently `\tilde U[:, col_idx] ∈ ℝ^{d × n_crc}` and
   `U ∈ ℝ^{n_crc × n_crc}` have incompatible matrix shapes unless `U` is left-multiplied by `Q`
   (`Q * U`), and `\tilde D[:, col_idx] ∈ ℝ^{r × n_crc}` writes columns of `D` instead of updating
   the `n_crc` selected diagonal entries `\tilde D[col_idx, col_idx]`.
2. **Square boundary counterexample (`d = r = n_crc = 2`)**: Even when `d = r = n_crc = 2` and
   `colIdx = Equiv.refl (Fin 2)` so all shapes `2 × 2` agree literally, `literalAlg6Mat`
   reconstructs `U_tildeᵀ * M_k * U_tilde` instead of `U_tilde * (U_tildeᵀ * M_k * U_tilde) *
   U_tildeᵀ`. On the rational Givens rotation `alg6ErratumU`, `alg6ErratumDiag = ![5, 0]`, and
   `alg6ErratumTarget = alg6ErratumU * diagonal alg6ErratumDiag * alg6ErratumUᵀ`, the
   pre-correction Frobenius error is `0`, whereas `literalAlg6Mat` yields `diagonal ![5, 0]`,
   violating Footnote 8's projection-matching identity `Qᵀ * (M_k - M_new) * Q = 0` and strictly
   increasing the Frobenius error from `0` to `√32` (`alg6_literal_counterexample_fin_two`).
3. **Repaired update witness (`alg6_repaired_fin_two_witness`)**: On the same `Fin 2` input and in
   the strict sub-block case `n_crc = 1 < r = 2 = d`, the repaired update (`lightCorrectU`,
   `lightCorrectMat`) preserves orthonormal columns, achieves `Qᵀ * (M_k - M_corr) * Q = 0`, and
   never increases Frobenius approximation error.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_08494

open Matrix

/-! ### 1. Explicit `Fin 2` Counterexample Triple -/

section CounterexampleDefs

/-- Rational `2 × 2` Givens rotation matrix with columns `(3/5, 4/5)ᵀ` and `(-4/5, 3/5)ᵀ` used as
`U_tilde` in the Algorithm 6 line 474 counterexample. -/
noncomputable def alg6ErratumU : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]

/-- Definitional expansion of `alg6ErratumU`. -/
theorem alg6ErratumU_def :
    alg6ErratumU = !![(3 : ℝ) / 5, -(4 / 5); 4 / 5, 3 / 5] := by
  rfl

/-- Nonnegative eigenvalue vector `![5, 0]` used as `d_tilde` in the Algorithm 6 line 474
counterexample. -/
def alg6ErratumDiag : Fin 2 → ℝ :=
  ![5, 0]

/-- Definitional expansion of `alg6ErratumDiag`. -/
theorem alg6ErratumDiag_def : alg6ErratumDiag = ![5, 0] := by
  rfl

/-- Rank-1 symmetric PSD target matrix `alg6ErratumU * diagonal ![5, 0] * alg6ErratumUᵀ`. -/
noncomputable def alg6ErratumTarget : Matrix (Fin 2) (Fin 2) ℝ :=
  !![9 / 5, 12 / 5; 12 / 5, 16 / 5]

/-- Definitional expansion of `alg6ErratumTarget`. -/
theorem alg6ErratumTarget_def :
    alg6ErratumTarget = !![(9 : ℝ) / 5, 12 / 5; 12 / 5, 16 / 5] := by
  rfl

end CounterexampleDefs

/-! ### 2. Structural Properties of the Counterexample Triple -/

section CounterexampleProperties

/-- `alg6ErratumU` has orthonormal columns (`alg6ErratumUᵀ * alg6ErratumU = 1`). -/
theorem alg6ErratumU_isOrthonormalCols : alg6ErratumU.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, alg6ErratumU_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Every eigenvalue in `alg6ErratumDiag` is nonnegative. -/
theorem alg6ErratumDiag_nonneg : ∀ i : Fin 2, 0 ≤ alg6ErratumDiag i := by
  intro i
  rw [alg6ErratumDiag_def]
  fin_cases i <;> norm_num

/-- `alg6ErratumTarget` equals `alg6ErratumU * diagonal alg6ErratumDiag * alg6ErratumUᵀ`, so the
pre-correction approximation residual is zero. -/
theorem alg6ErratumTarget_eq_mul :
    alg6ErratumTarget =
      alg6ErratumU * Matrix.diagonal alg6ErratumDiag * alg6ErratumUᵀ := by
  rw [alg6ErratumTarget_def, alg6ErratumU_def, alg6ErratumDiag_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `alg6ErratumTarget` is symmetric. -/
theorem alg6ErratumTarget_isSymm : alg6ErratumTarget.IsSymm := by
  rw [Matrix.IsSymm, alg6ErratumTarget_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `alg6ErratumTarget` is symmetric positive semidefinite. -/
theorem alg6ErratumTarget_posSemidef : alg6ErratumTarget.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg alg6ErratumTarget_isSymm fun x ↦ ?_
  rw [star_trivial, dotProduct, alg6ErratumTarget_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq :
      x 0 * (9 / 5 * x 0 + 12 / 5 * x 1) + x 1 * (12 / 5 * x 0 + 16 / 5 * x 1) =
        (1 / 5 : ℝ) * (3 * x 0 + 4 * x 1) ^ 2 := by
    ring
  rw [hsq]
  positivity

open scoped Matrix.Norms.Frobenius in
/-- The pre-correction Frobenius error of `(alg6ErratumU, alg6ErratumDiag)` against
`alg6ErratumTarget` is zero. -/
theorem alg6Erratum_pre_error_zero :
    ‖alg6ErratumTarget -
      alg6ErratumU * Matrix.diagonal alg6ErratumDiag * alg6ErratumUᵀ‖ = 0 := by
  rw [← alg6ErratumTarget_eq_mul, sub_self, norm_zero]

end CounterexampleProperties

/-! ### 3. Disproof of Literal Algorithm 6 (Line 474) -/

section LiteralDisproof

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The projected matrix `Qᵀ * M_k * Q = U_tildeᵀ * M_k * U_tilde` equals `diagonal ![5, 0]`. -/
theorem alg6Erratum_lightCorrectSub_eq :
    lightCorrectSub alg6ErratumU alg6ErratumTarget = Matrix.diagonal ![5, 0] := by
  have hU : alg6ErratumUᵀ * alg6ErratumU = 1 :=
    Matrix.isOrthonormalCols_iff.mp alg6ErratumU_isOrthonormalCols
  calc
    lightCorrectSub alg6ErratumU alg6ErratumTarget
        = alg6ErratumUᵀ * (alg6ErratumU * Matrix.diagonal alg6ErratumDiag * alg6ErratumUᵀ) *
            alg6ErratumU := by rw [lightCorrectSub_def, alg6ErratumTarget_eq_mul]
    _ = (alg6ErratumUᵀ * alg6ErratumU) * Matrix.diagonal alg6ErratumDiag *
          (alg6ErratumUᵀ * alg6ErratumU) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal ![5, 0] := by
          rw [hU, Matrix.one_mul, Matrix.mul_one, alg6ErratumDiag_def]

/-- Literal Algorithm 6 line 474 reconstructs `literalAlg6Mat = diagonal ![5, 0]` on the `Fin 2`
counterexample triple. -/
theorem alg6Erratum_literalAlg6Mat_eq :
    literalAlg6Mat alg6ErratumU alg6ErratumTarget = Matrix.diagonal ![5, 0] := by
  rw [literalAlg6Mat_eq_sub alg6ErratumU alg6ErratumTarget_isSymm, ← lightCorrectSub_def]
  exact alg6Erratum_lightCorrectSub_eq

/-- Exact entrywise residual `M_k - literalAlg6Mat U_tilde M_k = !![-(16/5), 12/5; 12/5, 16/5]`.
-/
theorem alg6Erratum_literal_residual_eq :
    alg6ErratumTarget - literalAlg6Mat alg6ErratumU alg6ErratumTarget =
      !![-(16 / 5 : ℝ), 12 / 5; 12 / 5, 16 / 5] := by
  rw [alg6Erratum_literalAlg6Mat_eq, alg6ErratumTarget_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- Exact projected residual `U_tildeᵀ * (M_k - literalAlg6Mat U_tilde M_k) * U_tilde`. -/
theorem alg6Erratum_literal_proj_eq :
    alg6ErratumUᵀ * (alg6ErratumTarget - literalAlg6Mat alg6ErratumU alg6ErratumTarget) *
        alg6ErratumU =
      !![(16 : ℝ) / 5, 12 / 5; 12 / 5, -(16 / 5)] := by
  rw [alg6Erratum_literal_residual_eq, alg6ErratumU_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Literal Algorithm 6 line 474 fails Footnote 8's projection-matching identity
`U_tildeᵀ * (M_k - M_new) * U_tilde = 0`. -/
theorem alg6Erratum_literal_proj_ne_zero :
    alg6ErratumUᵀ * (alg6ErratumTarget - literalAlg6Mat alg6ErratumU alg6ErratumTarget) *
      alg6ErratumU ≠ 0 := by
  intro hzero
  have hent := congrFun (congrFun hzero 0) 0
  rw [alg6Erratum_literal_proj_eq] at hent
  simp at hent

open scoped Matrix.Norms.Frobenius in
/-- Exact squared Frobenius error of literal Algorithm 6 line 474 on the `Fin 2` counterexample:
`‖M_k - literalAlg6Mat U_tilde M_k‖ ^ 2 = 32`. -/
theorem alg6Erratum_literal_frobenius_sq_eq :
    ‖alg6ErratumTarget - literalAlg6Mat alg6ErratumU alg6ErratumTarget‖ ^ 2 = 32 := by
  rw [frobenius_norm_sq_eq_sum_sq, alg6Erratum_literal_residual_eq]
  simp [Fin.sum_univ_two]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- Counterexample to literal Algorithm 6 (line 474 of `B_KFAC_arxiv_V2.tex`) in the square
boundary case `d = r = n_crc = 2`: `U_tilde`, `d_tilde`, `M_k` satisfy all input assumptions with
zero pre-correction error, yet `literalAlg6Mat` yields `diagonal ![5, 0]`, violates Footnote 8's
projection-matching condition `U_tildeᵀ * (M_k - M_new) * U_tilde = 0`, and strictly increases the
Frobenius error from `0` to `√32`. -/
theorem alg6_literal_counterexample_fin_two :
    let U_tilde := alg6ErratumU
    let d_tilde := alg6ErratumDiag
    let M_k := alg6ErratumTarget
    U_tilde.IsOrthonormalCols ∧
    M_k.PosSemidef ∧
    (∀ i, 0 ≤ d_tilde i) ∧
    M_k = U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ ∧
    lightCorrectSub U_tilde M_k = Matrix.diagonal ![5, 0] ∧
    literalAlg6Mat U_tilde M_k = Matrix.diagonal ![5, 0] ∧
    U_tildeᵀ * (M_k - literalAlg6Mat U_tilde M_k) * U_tilde ≠ 0 ∧
    ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ = 0 ∧
    ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ <
      ‖M_k - literalAlg6Mat U_tilde M_k‖ := by
  refine ⟨alg6ErratumU_isOrthonormalCols, alg6ErratumTarget_posSemidef, alg6ErratumDiag_nonneg,
    alg6ErratumTarget_eq_mul, alg6Erratum_lightCorrectSub_eq, alg6Erratum_literalAlg6Mat_eq,
    alg6Erratum_literal_proj_ne_zero, alg6Erratum_pre_error_zero, ?_⟩
  rw [alg6Erratum_pre_error_zero]
  have hsq : (0 : ℝ) ^ 2 <
      ‖alg6ErratumTarget - literalAlg6Mat alg6ErratumU alg6ErratumTarget‖ ^ 2 := by
    rw [alg6Erratum_literal_frobenius_sq_eq]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

end LiteralDisproof

/-! ### 4. Repaired Algorithm 6 Witness on the Same Input (`Fin 2` and `n_crc = 1 < r = 2`) -/

section RepairedWitness

open scoped Matrix.Norms.Frobenius in
/-- On the exact same `Fin 2` counterexample triple with
`colIdx = (Equiv.refl (Fin 2)).toEmbedding`, the repaired Algorithm 6 update (`lightCorrectU`,
`lightCorrectMat`) preserves orthonormal columns, reconstructs `M_k` identically, satisfies
Footnote 8's projection-matching identity `U_tildeᵀ * (M_k - M_corr) * U_tilde = 0`, and
preserves zero Frobenius error. -/
theorem alg6_repaired_fin_two_witness :
    let U_tilde := alg6ErratumU
    let d_tilde := alg6ErratumDiag
    let M_k := alg6ErratumTarget
    let colIdx := (Equiv.refl (Fin 2)).toEmbedding
    (lightCorrectU U_tilde M_k colIdx).IsOrthonormalCols ∧
    lightCorrectMat U_tilde d_tilde M_k colIdx = M_k ∧
    U_tildeᵀ * (M_k - lightCorrectMat U_tilde d_tilde M_k colIdx) * U_tilde = 0 ∧
    ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ = 0 ∧
    ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ ≤
      ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ := by
  dsimp only
  set colIdx : Fin 2 ↪ Fin 2 := (Equiv.refl (Fin 2)).toEmbedding
  have hcorr :
      lightCorrectMat alg6ErratumU alg6ErratumDiag alg6ErratumTarget colIdx =
        alg6ErratumTarget := by
    rw [lightCorrectMat_eq_add_subspace alg6ErratumU_isOrthonormalCols alg6ErratumDiag
      alg6ErratumTarget_isSymm colIdx, ← alg6ErratumTarget_eq_mul, sub_self,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  refine ⟨lightCorrectU_isOrthonormalCols alg6ErratumU_isOrthonormalCols alg6ErratumTarget colIdx,
    hcorr, ?_, ?_, ?_⟩
  · rw [hcorr, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hcorr, sub_self, norm_zero]
  · exact lightCorrectMat_frobenius_norm_le alg6ErratumU_isOrthonormalCols alg6ErratumDiag
      alg6ErratumTarget_isSymm colIdx

open scoped Matrix.Norms.Frobenius in
/-- Strict sub-block witness (`n_crc = 1 < r = 2 = d`), where literal Algorithm 6 line 474 is
ill-typed (`Fin 2 × Fin 1` vs `Fin 1 × Fin 1`) while repaired `lightCorrectMat` selecting
column `0` of `alg6ErratumU` reduces the Frobenius error from `5` (for `d_tilde = ![0, 0]`) to
`0`. -/
theorem alg6_repaired_nonsquare_witness :
    let U_tilde := alg6ErratumU
    let d_tilde : Fin 2 → ℝ := ![0, 0]
    let M_k := alg6ErratumTarget
    let colIdx : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    let Q := U_tilde.submatrix id colIdx
    (lightCorrectU U_tilde M_k colIdx).IsOrthonormalCols ∧
    Qᵀ * (M_k - lightCorrectMat U_tilde d_tilde M_k colIdx) * Q = 0 ∧
    ‖M_k - lightCorrectMat U_tilde d_tilde M_k colIdx‖ <
      ‖M_k - U_tilde * Matrix.diagonal d_tilde * U_tildeᵀ‖ := by
  dsimp only
  set d_tilde : Fin 2 → ℝ := ![0, 0]
  set colIdx : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  set Q := alg6ErratumU.submatrix id colIdx
  have hM0 : alg6ErratumU * Matrix.diagonal d_tilde * alg6ErratumUᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d_tilde, Matrix.mul_apply, Fin.sum_univ_two]
  have hQcorr : Q * (Qᵀ * alg6ErratumTarget * Q) * Qᵀ = alg6ErratumTarget := by
    have hcol : colIdx 0 = 0 := rfl
    dsimp only [Q]
    rw [alg6ErratumTarget_def, alg6ErratumU_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.submatrix_apply, hcol, Fin.sum_univ_two] <;> norm_num
  have hcorr :
      lightCorrectMat alg6ErratumU d_tilde alg6ErratumTarget colIdx = alg6ErratumTarget := by
    rw [lightCorrectMat_eq_add_subspace alg6ErratumU_isOrthonormalCols d_tilde
      alg6ErratumTarget_isSymm colIdx, hM0, sub_zero, zero_add]
    exact hQcorr
  refine ⟨lightCorrectU_isOrthonormalCols alg6ErratumU_isOrthonormalCols alg6ErratumTarget colIdx,
    lightCorrectMat_proj_eq alg6ErratumU_isOrthonormalCols d_tilde
      alg6ErratumTarget_isSymm colIdx, ?_⟩
  rw [hcorr, sub_self, norm_zero, hM0, sub_zero]
  have hpos : (0 : ℝ) ^ 2 < ‖alg6ErratumTarget‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, alg6ErratumTarget_def]
    simp [Fin.sum_univ_two]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hpos

end RepairedWitness

end Papers.arxiv_2210_08494

end
