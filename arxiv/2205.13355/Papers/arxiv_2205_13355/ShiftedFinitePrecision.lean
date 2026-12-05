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

public import Papers.arxiv_2205_13355.FrobeniusNystrom

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Shifted Mixed-Precision Single-Pass Nyström Analysis (Theorem 2.1)

Formalization of the finite-precision analysis of the stabilized shifted single-pass Nyström
method (Algorithm 2.1) in two precisions `u ≤ u_p` from Section 2.3 and Appendix A of Erin Carson
and Ieva Daužickaitė, *Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Algorithm 2.1 backtracking & Cholesky conditioning (`Section 2.3`, `Appendix A`)**:
  `shiftRemovalError`, `shiftedNystromApprox_eq_sub_shift_sub_rem`,
  `frobNorm_shiftRemovalError_le`, `shiftedNystrom_backtrack_eq`, `frobNorm_choleskyFactor_sq_le`,
  `frobNorm_deltaFC_le`, `l2PinvCondNumber_cholesky_le`.
- **Theorem 2.1 nonlinear & `flMatMul` error bounds & witness**:
  `frobNorm_shiftedNystrom_diff_le`, `frobNorm_shiftedNystrom_simplified_le`,
  `frobNorm_sub_shiftedNystrom_simplified_le`, `frobNorm_sub_shiftedNystrom_flMatMul_le`,
  `exists_shifted_finitePrecision_witness_fin_three`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 3. Algorithm 2.1 Backtracking, Cholesky Conditioning & Theorem 2.1 -/

section ShiftedAlgorithm21

/-- **Shift-removal truncation matrix** `Δ_r` from Step 8 of Algorithm 2.1
(`arXiv:2205.13355v3`, Section 2.3, eq. (2.31)): zeroes out eigenvalues `σ_i ^ 2 < ν` when forming
`Θ = max(0, Σ² - ν I)`. -/
noncomputable def shiftRemovalError {n k : Type*} [Fintype k] [DecidableEq k]
    (U : Matrix n k ℝ) (σ : k → ℝ) (ν : ℝ) : Matrix n n ℝ :=
  U * diagonal (fun i ↦ if σ i ^ 2 < ν then σ i ^ 2 - ν else 0) * Uᵀ

/-- Definitional expansion of `shiftRemovalError`. -/
theorem shiftRemovalError_def {n k : Type*} [Fintype k] [DecidableEq k]
    (U : Matrix n k ℝ) (σ : k → ℝ) (ν : ℝ) :
    shiftRemovalError U σ ν =
      U * diagonal (fun i ↦ if σ i ^ 2 < ν then σ i ^ 2 - ν else 0) * Uᵀ := by rfl

/-- Exact shift-removal decomposition (`arXiv:2205.13355v3`, line 367):
`U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ =
  F * Fᵀ - ν • (U * Uᵀ) - shiftRemovalError U σ ν`
whenever `F = U * diagonal σ * Vᵀ` with `Vᵀ * V = 1`. -/
theorem shiftedNystromApprox_eq_sub_shift_sub_rem {n k : Type*} [Fintype k]
    [DecidableEq k] {F : Matrix n k ℝ} {U : Matrix n k ℝ} {σ : k → ℝ} {V : Matrix k k ℝ}
    (hF : F = U * diagonal σ * Vᵀ) (hV : Vᵀ * V = 1) (ν : ℝ) :
    U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ =
      F * Fᵀ - ν • (U * Uᵀ) - shiftRemovalError U σ ν := by
  rw [svd_factor_mul_transpose_eq_diagonal_sq hF hV, shiftRemovalError_def,
    show ν • (U * Uᵀ) = U * diagonal (fun _ : k ↦ ν) * Uᵀ by
      have hdiag : diagonal (fun _ : k ↦ ν) = ν • (1 : Matrix k k ℝ) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one],
    ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Matrix.sub_apply, shiftedNystromEigenvalues_apply]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  · simp [hij]

/-- **Frobenius bound on shift-removal error (`arXiv:2205.13355v3`, eq. (2.31))**:
for orthonormal `U` (`Uᵀ * U = 1`) and `0 ≤ ν`, `frobNorm (shiftRemovalError U σ ν) ≤ √|k| * ν`. -/
theorem frobNorm_shiftRemovalError_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) (σ : k → ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    frobNorm (shiftRemovalError U σ ν) ≤ Real.sqrt (Fintype.card k) * ν := by
  rw [shiftRemovalError_def, frobNorm_mul_transpose_of_orthonormal_right _ hU,
    frobNorm_mul_of_orthonormal_left hU, frobNorm_diagonal]
  have hsum : ∑ i : k, (if σ i ^ 2 < ν then σ i ^ 2 - ν else 0) ^ 2 ≤
      (Fintype.card k : ℝ) * ν ^ 2 := by
    calc ∑ i : k, (if σ i ^ 2 < ν then σ i ^ 2 - ν else 0) ^ 2
        ≤ ∑ _i : k, ν ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with h
          · have h1 : |σ i ^ 2 - ν| ≤ ν := abs_le.mpr ⟨by linarith [sq_nonneg (σ i)], by linarith⟩
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
          · simpa only [zero_pow two_ne_zero] using sq_nonneg ν
      _ = (Fintype.card k : ℝ) * ν ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc Real.sqrt (∑ i : k, (if σ i ^ 2 < ν then σ i ^ 2 - ν else 0) ^ 2)
      ≤ Real.sqrt ((Fintype.card k : ℝ) * ν ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card k) * ν := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hν]

/-- **Exact Algorithm 2.1 backtracking identity (`arXiv:2205.13355v3`, eq. (2.32) & Appendix A.2)**:
expresses the computed shifted Nyström approximation
`U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ`
directly in terms of the accumulated perturbations `Δ₁ = Δ + Δν + ΔFC` and
`Δ₂ = (1/2) • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh`. -/
theorem shiftedNystrom_backtrack_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (hA : A.IsSymm) (Ω : Matrix n k ℝ) (ν : ℝ)
    {Yhat Ynu Δ Δν ΔFC Fhat U : Matrix n k ℝ} {Bhat Btilde Chat ΔB Δs ΔCh V : Matrix k k ℝ}
    {σ : k → ℝ}
    (hY : Yhat = A * Ω + Δ) (hYν : Ynu = Yhat + ν • Ω + Δν)
    (hB : Bhat = Ωᵀ * Ynu + ΔB) (hBt : Btilde = (2 : ℝ)⁻¹ • (Bhat + Bhatᵀ) + Δs)
    (hCh : Btilde + ΔCh = Chatᵀ * Chat) (hC : IsUnit Chat)
    (hFC : ΔFC = Fhat * Chat - Ynu) (hSVD : Fhat = U * diagonal σ * Vᵀ) (hV : Vᵀ * V = 1) :
    let Δ₁ := Δ + Δν + ΔFC
    let Δ₂ := (2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh
    U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ =
      ((A + ν • 1) * Ω + Δ₁) * (Ωᵀ * (A + ν • 1) * Ω + Δ₂)⁻¹ * ((A + ν • 1) * Ω + Δ₁)ᵀ -
        ν • (U * Uᵀ) - shiftRemovalError U σ ν := by
  intro Δ₁ Δ₂
  have hFC_eq : Fhat * Chat = (A + ν • 1) * Ω + Δ₁ := by
    have h1 : Fhat * Chat = Ynu + ΔFC := by rw [hFC]; abel
    rw [h1, hYν, hY, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; dsimp [Δ₁]; abel
  have hgram_eq : Chatᵀ * Chat = Ωᵀ * (A + ν • 1) * Ω + Δ₂ := by
    have hAν_symm : (A + ν • 1).IsSymm := hA.add (isSymm_one.smul ν)
    have hM_symm : (Ωᵀ * (A + ν • 1) * Ω).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hAν_symm.eq, Matrix.mul_assoc]
    have hYnu_eq : Ynu = (A + ν • 1) * Ω + (Δ + Δν) := by
      rw [hYν, hY, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; abel
    have hB_eq : Bhat = Ωᵀ * (A + ν • 1) * Ω + Ωᵀ * (Δ + Δν) + ΔB := by
      rw [hB, hYnu_eq, Matrix.mul_add, ← Matrix.mul_assoc]
    have hBt_eq : Bhatᵀ = Ωᵀ * (A + ν • 1) * Ω + (Δ + Δν)ᵀ * Ω + ΔBᵀ := by
      rw [hB_eq, transpose_add, transpose_add, hM_symm.eq, transpose_mul, transpose_transpose]
    rw [← hCh, hBt, hBt_eq, hB_eq]
    have hsum : (Ωᵀ * (A + ν • 1) * Ω + Ωᵀ * (Δ + Δν) + ΔB) +
        (Ωᵀ * (A + ν • 1) * Ω + (Δ + Δν)ᵀ * Ω + ΔBᵀ) =
        (2 : ℝ) • (Ωᵀ * (A + ν • 1) * Ω) +
          (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) := by
      rw [two_smul]; abel
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    dsimp [Δ₂]; abel
  have hC_det : IsUnit Chat.det := (isUnit_iff_isUnit_det Chat).mp hC
  have hFFt : Fhat * Fhatᵀ =
      (Fhat * Chat) * (Chatᵀ * Chat)⁻¹ * (Fhat * Chat)ᵀ := by
    have hinv : (Chatᵀ * Chat)⁻¹ = Chat⁻¹ * (Chat⁻¹)ᵀ := by
      rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
    rw [hinv, transpose_mul]
    calc Fhat * Fhatᵀ = (Fhat * (Chat * Chat⁻¹)) * ((Chat * Chat⁻¹)ᵀ * Fhatᵀ) := by
          rw [mul_nonsing_inv Chat hC_det, transpose_one, Matrix.mul_one, Matrix.one_mul]
      _ = (Fhat * Chat) * (Chat⁻¹ * (Chat⁻¹)ᵀ) * (Chatᵀ * Fhatᵀ) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [shiftedNystromApprox_eq_sub_shift_sub_rem hSVD hV ν, hFFt, hFC_eq, hgram_eq]

/-- **Cholesky factor Frobenius bound (`arXiv:2205.13355v3`, Section 2.3)**:
from `Chatᵀ * Chat = Btilde + ΔCh` and `frobNorm ΔCh ≤ γ * frobNorm Chat ^ 2` with
`√|k| * γ < 1`, we obtain `(1 - √|k| * γ) * frobNorm Chat ^ 2 ≤ √|k| * frobNorm Btilde`. -/
theorem frobNorm_choleskyFactor_sq_le {k : Type*} [Fintype k] {Btilde Chat ΔCh : Matrix k k ℝ}
    {γ : ℝ} (hCh : Btilde + ΔCh = Chatᵀ * Chat) (hΔCh : frobNorm ΔCh ≤ γ * frobNorm Chat ^ 2)
    (hγ : Real.sqrt (Fintype.card k) * γ < 1) :
    frobNorm Chat ^ 2 ≤
      (Real.sqrt (Fintype.card k) / (1 - Real.sqrt (Fintype.card k) * γ)) * frobNorm Btilde := by
  have htr : frobNorm Chat ^ 2 = Btilde.trace + ΔCh.trace := by
    rw [frobNorm_sq, ← hCh, Matrix.trace_add]
  have hB := (le_abs_self Btilde.trace).trans (abs_trace_le_sqrt_card_mul_frobNorm Btilde)
  have hD := (le_abs_self ΔCh.trace).trans (abs_trace_le_sqrt_card_mul_frobNorm ΔCh)
  have hD' : ΔCh.trace ≤ Real.sqrt (Fintype.card k) * γ * frobNorm Chat ^ 2 := by
    calc ΔCh.trace ≤ Real.sqrt (Fintype.card k) * frobNorm ΔCh := hD
      _ ≤ Real.sqrt (Fintype.card k) * (γ * frobNorm Chat ^ 2) :=
          mul_le_mul_of_nonneg_left hΔCh (Real.sqrt_nonneg _)
      _ = Real.sqrt (Fintype.card k) * γ * frobNorm Chat ^ 2 := by ring
  have hlin : (1 - Real.sqrt (Fintype.card k) * γ) * frobNorm Chat ^ 2 ≤
      Real.sqrt (Fintype.card k) * frobNorm Btilde := by linarith
  have hpos : 0 < 1 - Real.sqrt (Fintype.card k) * γ := sub_pos.mpr hγ
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- **Triangular-solve backward-error Frobenius bound (`arXiv:2205.13355v3`, eq. (2.29))**:
from `ΔFC = Fhat * Chat - Ynu`, `IsUnit Chat`, and
`frobNorm ΔFC ≤ γ_k * frobNorm Fhat * frobNorm Chat`
with `γ_k * frobNorm Chat * ‖Chat⁻¹‖ < 1`, we obtain
`frobNorm ΔFC ≤
  (γ_k * frobNorm Chat * ‖Chat⁻¹‖ / (1 - γ_k * frobNorm Chat * ‖Chat⁻¹‖)) * frobNorm Ynu`. -/
theorem frobNorm_deltaFC_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {Ynu Fhat ΔFC : Matrix n k ℝ} {Chat : Matrix k k ℝ} {γ_k : ℝ}
    (hγ : 0 ≤ γ_k) (hC : IsUnit Chat) (hFC : ΔFC = Fhat * Chat - Ynu)
    (hΔFC : frobNorm ΔFC ≤ γ_k * frobNorm Fhat * frobNorm Chat)
    (hsmall : γ_k * frobNorm Chat * ‖Chat⁻¹‖ < 1) :
    frobNorm ΔFC ≤
      (γ_k * frobNorm Chat * ‖Chat⁻¹‖ / (1 - γ_k * frobNorm Chat * ‖Chat⁻¹‖)) * frobNorm Ynu := by
  have hFhat : Fhat = (Ynu + ΔFC) * Chat⁻¹ := by
    have h1 : Fhat * Chat = Ynu + ΔFC := by rw [hFC]; abel
    rw [← h1, Matrix.mul_assoc, mul_nonsing_inv Chat ((isUnit_iff_isUnit_det Chat).mp hC),
      Matrix.mul_one]
  have hF_le : frobNorm Fhat ≤ (frobNorm Ynu + frobNorm ΔFC) * ‖Chat⁻¹‖ := by
    rw [hFhat]
    exact (frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (frobNorm_add_le Ynu ΔFC) (norm_nonneg _))
  have hstep : frobNorm ΔFC ≤
      γ_k * frobNorm Chat * ‖Chat⁻¹‖ * (frobNorm Ynu + frobNorm ΔFC) := by
    calc frobNorm ΔFC ≤ γ_k * frobNorm Fhat * frobNorm Chat := hΔFC
      _ ≤ γ_k * ((frobNorm Ynu + frobNorm ΔFC) * ‖Chat⁻¹‖) * frobNorm Chat :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_le hγ) (frobNorm_nonneg _)
      _ = γ_k * frobNorm Chat * ‖Chat⁻¹‖ * (frobNorm Ynu + frobNorm ΔFC) := by ring
  have hpos : 0 < 1 - γ_k * frobNorm Chat * ‖Chat⁻¹‖ := sub_pos.mpr hsmall
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- **Cholesky factor condition number bound (`arXiv:2205.13355v3`, eq. (2.36) & Appendix A.3)**:
for `Chatᵀ * Chat = Ωᵀ * (A + ν • 1) * Ω + Δ₂` with `0 < σ_{k-1}(A) + ν`, `0 < σ_{k-1}(W₁ᵀ * Ω)`,
symmetric `Δ₂`, and `‖M⁻¹‖ * ‖Δ₂‖ < 1`,
`l2PinvCondNumber Chat ≤ √((1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * √(κ₂((A + ν • 1)_k)) * κ̃(Ω)`
where `ε = ‖Δ₂‖ / ‖M‖`. -/
theorem l2PinvCondNumber_cholesky_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {ν : ℝ} (hν : 0 ≤ ν)
    {Ω : Matrix (Fin n) (Fin k) ℝ} {Chat Δ₂ : Matrix (Fin k) (Fin k) ℝ}
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))
    (hΔ₂_symm : Δ₂.IsSymm) (hCh : Chatᵀ * Chat = Ωᵀ * (A + ν • 1) * Ω + Δ₂)
    (hθ : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ * ‖Δ₂‖ < 1) :
    let M := Ωᵀ * (A + ν • 1) * Ω
    let ε := ‖Δ₂‖ / ‖M‖
    l2PinvCondNumber Chat ≤
      Real.sqrt ((1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) *
        Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) * sketchCondKappa hA hkn Ω := by
  intro M ε
  have hM_pd : M.PosDef := posDef_transpose_mul_shifted_mul_self hk hkn hA hν hσA hσW
  obtain ⟨hB_pd, hB_inv_le, _, _⟩ := posDef_add_of_l2_opNorm_inv_mul_lt_one hM_pd hΔ₂_symm hθ
  have hC_unit : IsUnit Chat := by
    have hdet : IsUnit (Chatᵀ * Chat).det := hCh ▸ (isUnit_iff_isUnit_det _).mp hB_pd.isUnit
    rw [det_mul, det_transpose] at hdet
    exact (isUnit_iff_isUnit_det Chat).mpr (isUnit_of_mul_isUnit_left hdet)
  have hC_sq : ‖Chat‖ ^ 2 = ‖M + Δ₂‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self Chat, conjTranspose_eq_transpose_of_trivial, hCh]
  have hCinv_sq : ‖Chat⁻¹‖ ^ 2 = ‖(M + Δ₂)⁻¹‖ := by
    have hinv : (M + Δ₂)⁻¹ = Chat⁻¹ * (Chat⁻¹)ᴴ := by
      rw [← hCh, Matrix.mul_inv_rev, conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv]
    have heq := l2_opNorm_conjTranspose_mul_self (Chat⁻¹)ᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at heq
    rw [sq, ← heq, ← hinv]
  have hM_pos : 0 < ‖M‖ := by
    have hne : M ≠ 0 := fun h0 ↦ by
      have hdet := ((isUnit_iff_isUnit_det M).mp hM_pd.isUnit).ne_zero
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      rw [h0, det_zero] at hdet; exact hdet rfl
    exact norm_pos_iff.mpr hne
  have hB_norm : ‖M + Δ₂‖ ≤ (1 + ε) * ‖M‖ := by
    calc ‖M + Δ₂‖ ≤ ‖M‖ + ‖Δ₂‖ := norm_add_le M Δ₂
      _ = (1 + ε) * ‖M‖ := by dsimp [ε]; field_simp [hM_pos.ne']
  have hM_norm : ‖M‖ ≤ ‖A + ν • 1‖ * frobNorm Ω ^ 2 := by
    have hΩt : ‖Ωᵀ‖ = ‖Ω‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Ω
    calc ‖Ωᵀ * (A + ν • 1) * Ω‖ ≤ ‖Ωᵀ * (A + ν • 1)‖ * ‖Ω‖ := l2_opNorm_mul _ _
      _ ≤ (‖Ωᵀ‖ * ‖A + ν • 1‖) * ‖Ω‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖A + ν • 1‖ * ‖Ω‖ ^ 2 := by rw [hΩt]; ring
      _ ≤ ‖A + ν • 1‖ * frobNorm Ω ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg Ω) (l2_opNorm_le_frobNorm Ω) 2) (norm_nonneg _)
  have hcond_M : ‖M‖ * ‖M⁻¹‖ ≤
      l2PinvCondNumber ((A + ν • 1).truncatedSVD k) * sketchCondKappa hA hkn Ω ^ 2 := by
    have hMinv := l2_opNorm_inv_transpose_mul_shifted_le hk hkn hA hν hσA hσW
    have htr_norm : ‖(A + ν • 1).truncatedSVD k‖ = ‖A + ν • 1‖ :=
      l2_opNorm_truncatedSVD_eq_opNorm (A + ν • 1) hk
    calc ‖M‖ * ‖M⁻¹‖
        ≤ (‖A + ν • 1‖ * frobNorm Ω ^ 2) *
            (‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2 * ‖((A + ν • 1).truncatedSVD k).pinv‖) :=
          mul_le_mul hM_norm hMinv (norm_nonneg _) (by positivity)
      _ = (‖((A + ν • 1).truncatedSVD k).pinv‖ * ‖(A + ν • 1).truncatedSVD k‖) *
            (frobNorm Ω * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖) ^ 2 := by
          rw [htr_norm]; ring
      _ = l2PinvCondNumber ((A + ν • 1).truncatedSVD k) * sketchCondKappa hA hkn Ω ^ 2 := by
          rw [l2PinvCondNumber_def, sketchCondKappa_def]
  have hsq : l2PinvCondNumber Chat ^ 2 ≤
      ((1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) *
        l2PinvCondNumber ((A + ν • 1).truncatedSVD k) * sketchCondKappa hA hkn Ω ^ 2 := by
    rw [l2PinvCondNumber_def, IsUnit.pinv_eq_inv hC_unit, mul_pow, hCinv_sq, hC_sq]
    have hden_pos : 0 < 1 - ‖M⁻¹‖ * ‖Δ₂‖ := sub_pos.mpr hθ
    calc ‖(M + Δ₂)⁻¹‖ * ‖M + Δ₂‖
        ≤ (‖M⁻¹‖ / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ((1 + ε) * ‖M‖) :=
          mul_le_mul hB_inv_le hB_norm (norm_nonneg _) (div_nonneg (norm_nonneg _) hden_pos.le)
      _ = ((1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * (‖M‖ * ‖M⁻¹‖) := by ring
      _ ≤ ((1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) *
            (l2PinvCondNumber ((A + ν • 1).truncatedSVD k) * sketchCondKappa hA hkn Ω ^ 2) :=
          mul_le_mul_of_nonneg_left hcond_M (div_nonneg (by dsimp [ε]; positivity) hden_pos.le)
      _ = _ := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hfac_nn : 0 ≤ (1 + ε) / (1 - ‖M⁻¹‖ * ‖Δ₂‖) :=
    div_nonneg (by dsimp [ε]; positivity) (sub_nonneg.mpr hθ.le)
  have hκ_nn : 0 ≤ l2PinvCondNumber ((A + ν • 1).truncatedSVD k) := l2PinvCondNumber_nonneg _
  rwa [Real.sqrt_sq (l2PinvCondNumber_nonneg _), Real.sqrt_mul (mul_nonneg hfac_nn hκ_nn),
    Real.sqrt_mul hfac_nn, Real.sqrt_sq (sketchCondKappa_nonneg hA hkn Ω)] at hsqrt

/-- **Exact nonlinear Frobenius perturbation bound (`arXiv:2205.13355v3`, exact nonlinear
strengthening of eq. (2.33))**:
for symmetric `A`, `M = Ωᵀ * (A + ν • 1) * Ω` SPD, symmetric `Δ₂` with `θ = ‖M⁻¹‖ * ‖Δ₂‖ < 1`,
and orthonormal `U`,
`frobNorm (Â_N - psdNystromApprox (A + ν • 1) Ω) ≤ (2 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ +
 (1 / (1 - θ)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 + (1 / (1 - θ)) * ‖W‖ ^ 2 * frobNorm Δ₂ + 2 * √|k| * ν`. -/
theorem frobNorm_shiftedNystrom_diff_le {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] {A : Matrix n n ℝ} (Ω Δ₁ : Matrix n k ℝ)
    {Δ₂ : Matrix k k ℝ} {U : Matrix n k ℝ} {σ : k → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hU : Uᵀ * U = 1) (hM : (Ωᵀ * (A + ν • 1) * Ω).PosDef) (hΔ₂_symm : Δ₂.IsSymm)
    (hθ : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ * ‖Δ₂‖ < 1) :
    let Aν := A + ν • 1
    let M := Ωᵀ * Aν * Ω
    let W := weightedPinv Aν Ω
    let θ := ‖M⁻¹‖ * ‖Δ₂‖
    let Â := (Aν * Ω + Δ₁) * (M + Δ₂)⁻¹ * (Aν * Ω + Δ₁)ᵀ - ν • (U * Uᵀ) - shiftRemovalError U σ ν
    frobNorm (Â - psdNystromApprox Aν Ω) ≤
      (2 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ +
        (1 / (1 - θ)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 +
        (1 / (1 - θ)) * ‖W‖ ^ 2 * frobNorm Δ₂ +
        2 * Real.sqrt (Fintype.card k) * ν := by
  intro Aν M W θ Â
  obtain ⟨hB_pd, hB_inv_le, hMB_le, hBM_le⟩ :=
    posDef_add_of_l2_opNorm_inv_mul_lt_one hM hΔ₂_symm hθ
  set B : Matrix k k ℝ := M + Δ₂
  have hdetM : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM.isUnit
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB_pd.isUnit
  have hW_eq : W = Aν * Ω * M⁻¹ := weightedPinv_eq_mul_inv hM.isUnit
  have hWM : W * M = Aν * Ω := by
    rw [hW_eq, Matrix.mul_assoc, nonsing_inv_mul M hdetM, Matrix.mul_one]
  have hMt : Mᵀ = M := hM.isHermitian.isSymm.eq
  have hWt : Wᵀ = M⁻¹ * (Aν * Ω)ᵀ := by
    rw [hW_eq, transpose_mul, transpose_nonsing_inv, hMt]
  have hAN_eq : psdNystromApprox Aν Ω = Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ := by
    rw [psdNystromApprox_def, IsUnit.pinv_eq_inv hM.isUnit]
  have hdiff_inv : B⁻¹ - M⁻¹ = -M⁻¹ * Δ₂ * B⁻¹ := by
    calc B⁻¹ - M⁻¹ = M⁻¹ * (M - B) * B⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M⁻¹ B B⁻¹,
            mul_nonsing_inv B hdetB, Matrix.mul_one, nonsing_inv_mul M hdetM, Matrix.one_mul]
      _ = -M⁻¹ * Δ₂ * B⁻¹ := by
          rw [show M - B = -Δ₂ by dsimp [B]; abel, Matrix.mul_neg]
          simp only [Matrix.neg_mul]
  have hcore_split : (Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω =
      -(W * Δ₂ * (B⁻¹ * M) * Wᵀ) + W * (M * B⁻¹) * Δ₁ᵀ + Δ₁ * (B⁻¹ * M) * Wᵀ +
        Δ₁ * B⁻¹ * Δ₁ᵀ := by
    have ht1 : Aν * Ω * B⁻¹ * (Aν * Ω)ᵀ - Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ =
        -(W * Δ₂ * (B⁻¹ * M) * Wᵀ) := by
      have hsub : Aν * Ω * B⁻¹ * (Aν * Ω)ᵀ - Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ =
          Aν * Ω * (B⁻¹ - M⁻¹) * (Aν * Ω)ᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub, hdiff_inv, hWt]
      rw [hW_eq]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      congr 1; congr 1; congr 1
      calc M⁻¹ * (Δ₂ * (B⁻¹ * (Aν * Ω)ᵀ))
          = M⁻¹ * (Δ₂ * (B⁻¹ * (M * (M⁻¹ * (Aν * Ω)ᵀ)))) := by
            rw [← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv M hdetM, Matrix.one_mul]
        _ = M⁻¹ * (Δ₂ * (B⁻¹ * (M * (M⁻¹ * (Aν * Ω)ᵀ)))) := rfl
    have ht2 : Aν * Ω * B⁻¹ * Δ₁ᵀ = W * (M * B⁻¹) * Δ₁ᵀ := by
      rw [← hWM]; simp only [Matrix.mul_assoc]
    have ht3 : Δ₁ * B⁻¹ * (Aν * Ω)ᵀ = Δ₁ * (B⁻¹ * M) * Wᵀ := by
      rw [hWt]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv M hdetM, Matrix.one_mul]
    calc (Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω
        = (Aν * Ω * B⁻¹ + Δ₁ * B⁻¹) * ((Aν * Ω)ᵀ + Δ₁ᵀ) - Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ := by
          rw [hAN_eq, transpose_add, Matrix.add_mul (Aν * Ω) Δ₁ B⁻¹]
      _ = ((Aν * Ω * B⁻¹ * (Aν * Ω)ᵀ + Δ₁ * B⁻¹ * (Aν * Ω)ᵀ) +
            (Aν * Ω * B⁻¹ * Δ₁ᵀ + Δ₁ * B⁻¹ * Δ₁ᵀ)) - Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul (Aν * Ω * B⁻¹), Matrix.add_mul (Aν * Ω * B⁻¹)]
      _ = (Aν * Ω * B⁻¹ * (Aν * Ω)ᵀ - Aν * Ω * M⁻¹ * (Aν * Ω)ᵀ) +
            Aν * Ω * B⁻¹ * Δ₁ᵀ + Δ₁ * B⁻¹ * (Aν * Ω)ᵀ + Δ₁ * B⁻¹ * Δ₁ᵀ := by abel
      _ = _ := by rw [ht1, ht2, ht3]
  have hWt_norm : ‖Wᵀ‖ = ‖W‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose W
  have hden_pos : 0 < 1 - θ := sub_pos.mpr hθ
  have hterm1 : frobNorm (-(W * Δ₂ * (B⁻¹ * M) * Wᵀ)) ≤ (1 / (1 - θ)) * ‖W‖ ^ 2 * frobNorm Δ₂ := by
    rw [frobNorm_neg]
    calc frobNorm (W * Δ₂ * (B⁻¹ * M) * Wᵀ)
        ≤ frobNorm (W * Δ₂ * (B⁻¹ * M)) * ‖Wᵀ‖ := frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _
      _ ≤ (frobNorm (W * Δ₂) * ‖B⁻¹ * M‖) * ‖W‖ := by
          rw [hWt_norm]
          exact mul_le_mul_of_nonneg_right
            (frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _) (norm_nonneg _)
      _ ≤ ((‖W‖ * frobNorm Δ₂) * (1 / (1 - θ))) * ‖W‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (frobNorm_mul_le_l2_opNorm_mul_frobNorm _ _) hBM_le (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (frobNorm_nonneg _)))
            (norm_nonneg _)
      _ = (1 / (1 - θ)) * ‖W‖ ^ 2 * frobNorm Δ₂ := by ring
  have hterm2 : frobNorm (W * (M * B⁻¹) * Δ₁ᵀ) ≤ (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ := by
    calc frobNorm (W * (M * B⁻¹) * Δ₁ᵀ)
        ≤ ‖W * (M * B⁻¹)‖ * frobNorm Δ₁ᵀ := frobNorm_mul_le_l2_opNorm_mul_frobNorm _ _
      _ ≤ (‖W‖ * ‖M * B⁻¹‖) * frobNorm Δ₁ := by
          rw [frobNorm_transpose]
          exact mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (frobNorm_nonneg _)
      _ ≤ (‖W‖ * (1 / (1 - θ))) * frobNorm Δ₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMB_le (norm_nonneg _)) (frobNorm_nonneg _)
      _ = (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ := by ring
  have hterm3 : frobNorm (Δ₁ * (B⁻¹ * M) * Wᵀ) ≤ (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ := by
    calc frobNorm (Δ₁ * (B⁻¹ * M) * Wᵀ)
        ≤ frobNorm (Δ₁ * (B⁻¹ * M)) * ‖Wᵀ‖ := frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _
      _ ≤ (frobNorm Δ₁ * ‖B⁻¹ * M‖) * ‖W‖ := by
          rw [hWt_norm]
          exact mul_le_mul_of_nonneg_right
            (frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _) (norm_nonneg _)
      _ ≤ (frobNorm Δ₁ * (1 / (1 - θ))) * ‖W‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBM_le (frobNorm_nonneg _)) (norm_nonneg _)
      _ = (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ := by ring
  have hterm4 : frobNorm (Δ₁ * B⁻¹ * Δ₁ᵀ) ≤ (1 / (1 - θ)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 := by
    calc frobNorm (Δ₁ * B⁻¹ * Δ₁ᵀ)
        ≤ frobNorm (Δ₁ * B⁻¹) * frobNorm Δ₁ᵀ := frobNorm_mul_le _ _
      _ ≤ (frobNorm Δ₁ * ‖B⁻¹‖) * frobNorm Δ₁ := by
          rw [frobNorm_transpose]
          exact mul_le_mul_of_nonneg_right (frobNorm_mul_le_frobNorm_mul_l2_opNorm _ _)
            (frobNorm_nonneg _)
      _ ≤ (frobNorm Δ₁ * (‖M⁻¹‖ / (1 - θ))) * frobNorm Δ₁ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB_inv_le (frobNorm_nonneg _)) (frobNorm_nonneg _)
      _ = (1 / (1 - θ)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 := by ring
  have hUUt : frobNorm (ν • (U * Uᵀ)) = Real.sqrt (Fintype.card k) * ν := by
    rw [frobNorm_smul, abs_of_nonneg hν, frobNorm_mul_transpose_of_orthonormal_right U hU,
      frobNorm_of_orthonormal hU, mul_comm]
  have hrem := frobNorm_shiftRemovalError_le hU σ hν
  have hsplit : Â - psdNystromApprox Aν Ω =
      ((Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω) -
        ν • (U * Uᵀ) - shiftRemovalError U σ ν := by dsimp [Â, B]; abel
  rw [hsplit]
  have hcore_le : frobNorm ((Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω) ≤
      (2 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ + (1 / (1 - θ)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 +
        (1 / (1 - θ)) * ‖W‖ ^ 2 * frobNorm Δ₂ := by
    rw [hcore_split]
    have hadd : frobNorm (-(W * Δ₂ * (B⁻¹ * M) * Wᵀ) + W * (M * B⁻¹) * Δ₁ᵀ +
          Δ₁ * (B⁻¹ * M) * Wᵀ + Δ₁ * B⁻¹ * Δ₁ᵀ) ≤
        frobNorm (-(W * Δ₂ * (B⁻¹ * M) * Wᵀ)) + frobNorm (W * (M * B⁻¹) * Δ₁ᵀ) +
          frobNorm (Δ₁ * (B⁻¹ * M) * Wᵀ) + frobNorm (Δ₁ * B⁻¹ * Δ₁ᵀ) :=
      (frobNorm_add_le _ _).trans
        (add_le_add ((frobNorm_add_le _ _).trans (add_le_add (frobNorm_add_le _ _) le_rfl)) le_rfl)
    linarith [hterm1, hterm2, hterm3, hterm4,
      show (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ + (1 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ =
        (2 / (1 - θ)) * ‖W‖ * frobNorm Δ₁ by ring]
  have htot : frobNorm ((Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω -
        ν • (U * Uᵀ) - shiftRemovalError U σ ν) ≤
      frobNorm ((Aν * Ω + Δ₁) * B⁻¹ * (Aν * Ω + Δ₁)ᵀ - psdNystromApprox Aν Ω) +
        frobNorm (ν • (U * Uᵀ)) + frobNorm (shiftRemovalError U σ ν) :=
    (frobNorm_sub_le _ _).trans (add_le_add (frobNorm_sub_le _ _) le_rfl)
  linarith [hcore_le, hUUt, hrem, htot]

/-- **Simplified finite-precision shifted Nyström error bound (`arXiv:2205.13355v3`, eq. (2.39))**:
under explicit quantitative forms of Assumptions 1–7 (`u ≤ u_p`, Banach guard `‖M⁻¹‖ * ‖Δ₂‖ ≤ 1/2`,
Cholesky/triangular-solve conditioning guards `≤ 1/2`, and Appendix A.4 quadratic-absorption guard),
`frobNorm (Â_N - psdNystromApprox (A + ν • 1) Ω) ≤
  √k * highamTildeGamma (308 + c_shift) n u_p * κ₂((A + ν • 1)_k) * κ̃(Ω)^2 * frobNorm A`. -/
theorem frobNorm_shiftedNystrom_simplified_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    {u u_p ν c_shift : ℝ} (hu : 0 ≤ u) (hu_le : u ≤ u_p) (hν : 0 ≤ ν) (hν_le_A : ν ≤ frobNorm A)
    (hc_shift : 0 ≤ c_shift) (hγ_p_le1 : FloatingPoint.gammaConst n u_p ≤ 1)
    (hγ_ch_le : FloatingPoint.gammaConst (k + 1) u ≤ FloatingPoint.gammaConst n u_p)
    (hcnup : (308 + c_shift) * (n : ℝ) * u_p < 1)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))
    {Yhat Ynu Δ Δν ΔFC Fhat U : Matrix (Fin n) (Fin k) ℝ}
    {Bhat Btilde Chat ΔB Δs ΔCh V : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hY : Yhat = A * Ω + Δ) (hYν : Ynu = Yhat + ν • Ω + Δν)
    (hB : Bhat = Ωᵀ * Ynu + ΔB) (hBt : Btilde = (2 : ℝ)⁻¹ • (Bhat + Bhatᵀ) + Δs)
    (hCh : Btilde + ΔCh = Chatᵀ * Chat) (hC : IsUnit Chat)
    (hFC : ΔFC = Fhat * Chat - Ynu) (hSVD : Fhat = U * diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hΔ_symm : Δs.IsSymm) (hΔCh_symm : ΔCh.IsSymm)
    (hΔ : frobNorm Δ ≤ FloatingPoint.gammaConst n u_p * frobNorm A * frobNorm Ω)
    (hΔν : frobNorm Δν ≤ u * frobNorm (Yhat + ν • Ω))
    (hΔB : frobNorm ΔB ≤ FloatingPoint.gammaConst n u * frobNorm Ω * frobNorm Ynu)
    (hΔs : frobNorm Δs ≤ u * frobNorm Bhat)
    (hΔCh : frobNorm ΔCh ≤ FloatingPoint.gammaConst (k + 1) u * frobNorm Chat ^ 2)
    (hΔFC : frobNorm ΔFC ≤ FloatingPoint.gammaConst k u * frobNorm Fhat * frobNorm Chat)
    (hθ : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ *
        ‖(2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh‖ ≤ 1 / 2)
    (hCh_small : Real.sqrt k * FloatingPoint.gammaConst (k + 1) u ≤ 1 / 2)
    (hFC_small : FloatingPoint.gammaConst k u * frobNorm Chat * ‖Chat⁻¹‖ ≤ 1 / 2)
    (hquad : (FloatingPoint.gammaConst n u_p + 3 * FloatingPoint.gammaConst n u +
        24 * Real.sqrt k * FloatingPoint.gammaConst k u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
          sketchCondKappa hA hkn Ω) *
        (frobNorm A / (‖A‖ + ν)) *
        Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
        sketchCondKappa hA hkn Ω ≤ 1)
    (hshift_abs : 2 * ν ≤ c_shift * FloatingPoint.gammaConst n u_p *
        l2PinvCondNumber ((A + ν • 1).truncatedSVD k) *
        sketchCondKappa hA hkn Ω ^ 2 * frobNorm A) :
    frobNorm (U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ -
        psdNystromApprox (A + ν • 1) Ω) ≤
      Real.sqrt k * FloatingPoint.highamTildeGamma (308 + c_shift) n u_p *
        l2PinvCondNumber ((A + ν • 1).truncatedSVD k) *
        sketchCondKappa hA hkn Ω ^ 2 * frobNorm A := by
  set Aν : Matrix (Fin n) (Fin n) ℝ := A + ν • 1
  set M : Matrix (Fin k) (Fin k) ℝ := Ωᵀ * Aν * Ω
  set W : Matrix (Fin n) (Fin k) ℝ := weightedPinv Aν Ω
  set Δ₁ : Matrix (Fin n) (Fin k) ℝ := Δ + Δν + ΔFC
  set Δ₂ : Matrix (Fin k) (Fin k) ℝ :=
    (2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh
  set γ_p : ℝ := FloatingPoint.gammaConst n u_p
  set γ_u : ℝ := FloatingPoint.gammaConst n u
  set γ_k : ℝ := FloatingPoint.gammaConst k u
  set γ_ch : ℝ := FloatingPoint.gammaConst (k + 1) u
  set κ_A : ℝ := l2PinvCondNumber (Aν.truncatedSVD k)
  set κ_Ω : ℝ := sketchCondKappa hA hkn Ω
  have hn1 : 1 ≤ n := le_trans hk hkn
  have hu_p : 0 ≤ u_p := le_trans hu hu_le
  have hnup : (n : ℝ) * u_p < 1 := by
    have hc1 : (1 : ℝ) ≤ 308 + c_shift := by linarith
    have hle : (n : ℝ) * u_p ≤ (308 + c_shift) * (n : ℝ) * u_p := by
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hc1 (mul_nonneg (Nat.cast_nonneg n) hu_p)
    exact lt_of_le_of_lt hle hcnup
  have hnu : (n : ℝ) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg n)) hnup
  have hku : (k : ℝ) * u < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hu) hnu
  have hγp_nn : 0 ≤ γ_p := FloatingPoint.gammaConst_nonneg n hu_p hnup
  have hγu_nn : 0 ≤ γ_u := FloatingPoint.gammaConst_nonneg n hu hnu
  have hγk_nn : 0 ≤ γ_k := FloatingPoint.gammaConst_nonneg k hu hku
  have hu_le_γu : u ≤ γ_u := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2 : u ≤ (n : ℝ) * u := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hu
    exact h2.trans (FloatingPoint.mul_le_gammaConst n hu hnu)
  have hγu_le_γp : γ_u ≤ γ_p := FloatingPoint.gammaConst_mono_right n hu hu_le hnup
  have hγk_le_γu : γ_k ≤ γ_u := FloatingPoint.gammaConst_mono_left hkn hu hnu
  have hγu_le1 : γ_u ≤ 1 := hγu_le_γp.trans hγ_p_le1
  have hγk_le1 : γ_k ≤ 1 := hγk_le_γu.trans hγu_le1
  have hγch_nn : 0 ≤ γ_ch := by
    by_contra hneg; push Not at hneg
    have hge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * u := by
      by_contra hlt; push Not at hlt
      exact (FloatingPoint.gammaConst_nonneg (k + 1) hu hlt).not_gt hneg
    have hkp1_le : (k + 1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : k ≤ n := hkn; have : (1 : ℕ) ≤ n := hn1; exact_mod_cast (by omega : k + 1 ≤ 2 * n)
    have h2 : ((k + 1 : ℕ) : ℝ) * u ≤ 2 * (n : ℝ) * u_p := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      calc ((k : ℝ) + 1) * u ≤ (2 * (n : ℝ)) * u_p :=
            mul_le_mul hkp1_le hu_le hu (by positivity)
        _ = 2 * (n : ℝ) * u_p := by ring
    have h2lt : 2 * (n : ℝ) * u_p < 1 := by
      have hle : 2 * (n : ℝ) * u_p ≤ (308 + c_shift) * (n : ℝ) * u_p := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 308 + c_shift)
            (mul_nonneg (Nat.cast_nonneg n) hu_p)
      exact lt_of_le_of_lt hle hcnup
    linarith
  -- Step 1: Bounds on `Ynu`, `Bhat`, `Btilde`, `Chat`, and `Δ₂`.
  have hA_nn : 0 ≤ frobNorm A := frobNorm_nonneg A
  have hΩ_nn : 0 ≤ frobNorm Ω := frobNorm_nonneg Ω
  have hYshift_le : frobNorm (Yhat + ν • Ω) ≤ 3 * frobNorm A * frobNorm Ω := by
    rw [hY]
    have h1 := (frobNorm_add_le (A * Ω + Δ) (ν • Ω)).trans
      (add_le_add (frobNorm_add_le (A * Ω) Δ) le_rfl)
    rw [frobNorm_smul, abs_of_nonneg hν] at h1
    have hAΩ : frobNorm (A * Ω) ≤ frobNorm A * frobNorm Ω := frobNorm_mul_le A Ω
    have hΔ_le1 : frobNorm Δ ≤ frobNorm A * frobNorm Ω :=
      hΔ.trans <| by
        have h := mul_le_mul_of_nonneg_right hγ_p_le1 (mul_nonneg hA_nn hΩ_nn)
        linarith
    have hνΩ : ν * frobNorm Ω ≤ frobNorm A * frobNorm Ω :=
      mul_le_mul_of_nonneg_right hν_le_A hΩ_nn
    linarith
  have hΔν_le : frobNorm Δν ≤ 3 * γ_u * frobNorm A * frobNorm Ω := by
    calc frobNorm Δν ≤ u * frobNorm (Yhat + ν • Ω) := hΔν
      _ ≤ γ_u * (3 * frobNorm A * frobNorm Ω) :=
          mul_le_mul hu_le_γu hYshift_le (frobNorm_nonneg _) hγu_nn
      _ = 3 * γ_u * frobNorm A * frobNorm Ω := by ring
  have hYnu_le : frobNorm Ynu ≤ 6 * frobNorm A * frobNorm Ω := by
    rw [hYν]
    have h1 := frobNorm_add_le (Yhat + ν • Ω) Δν
    have hΔν_le3 : frobNorm Δν ≤ 3 * frobNorm A * frobNorm Ω :=
      hΔν_le.trans <| by
        have h := mul_le_mul_of_nonneg_right hγu_le1 (mul_nonneg hA_nn hΩ_nn)
        linarith
    linarith
  have hΔB_le : frobNorm ΔB ≤ 6 * γ_u * frobNorm A * frobNorm Ω ^ 2 := by
    calc frobNorm ΔB ≤ γ_u * frobNorm Ω * frobNorm Ynu := hΔB
      _ ≤ γ_u * frobNorm Ω * (6 * frobNorm A * frobNorm Ω) :=
          mul_le_mul_of_nonneg_left hYnu_le (mul_nonneg hγu_nn hΩ_nn)
      _ = 6 * γ_u * frobNorm A * frobNorm Ω ^ 2 := by ring
  have hBhat_le : frobNorm Bhat ≤ 12 * frobNorm A * frobNorm Ω ^ 2 := by
    rw [hB]
    have h1 := frobNorm_add_le (Ωᵀ * Ynu) ΔB
    have h2 : frobNorm (Ωᵀ * Ynu) ≤ 6 * frobNorm A * frobNorm Ω ^ 2 := by
      calc frobNorm (Ωᵀ * Ynu) ≤ frobNorm Ω * frobNorm Ynu := by
            simpa only [frobNorm_transpose] using frobNorm_mul_le Ωᵀ Ynu
        _ ≤ frobNorm Ω * (6 * frobNorm A * frobNorm Ω) := mul_le_mul_of_nonneg_left hYnu_le hΩ_nn
        _ = 6 * frobNorm A * frobNorm Ω ^ 2 := by ring
    have hΔB_le6 : frobNorm ΔB ≤ 6 * frobNorm A * frobNorm Ω ^ 2 :=
      hΔB_le.trans <| by
        have h := mul_le_mul_of_nonneg_right hγu_le1 (mul_nonneg hA_nn (sq_nonneg (frobNorm Ω)))
        linarith
    linarith
  have hΔs_le : frobNorm Δs ≤ 12 * γ_u * frobNorm A * frobNorm Ω ^ 2 := by
    calc frobNorm Δs ≤ u * frobNorm Bhat := hΔs
      _ ≤ γ_u * (12 * frobNorm A * frobNorm Ω ^ 2) :=
          mul_le_mul hu_le_γu hBhat_le (frobNorm_nonneg _) hγu_nn
      _ = 12 * γ_u * frobNorm A * frobNorm Ω ^ 2 := by ring
  have hBtilde_le : frobNorm Btilde ≤ 24 * frobNorm A * frobNorm Ω ^ 2 := by
    rw [hBt]
    have h1 := frobNorm_add_le ((2 : ℝ)⁻¹ • (Bhat + Bhatᵀ)) Δs
    have hsym_le : frobNorm ((2 : ℝ)⁻¹ • (Bhat + Bhatᵀ)) ≤ frobNorm Bhat := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      linarith [(frobNorm_add_le Bhat Bhatᵀ).trans_eq (by rw [frobNorm_transpose])]
    have hΔs_le12 : frobNorm Δs ≤ 12 * frobNorm A * frobNorm Ω ^ 2 :=
      hΔs_le.trans <| by
        have h := mul_le_mul_of_nonneg_right hγu_le1 (mul_nonneg hA_nn (sq_nonneg (frobNorm Ω)))
        linarith
    linarith
  have hChat_sq_le : frobNorm Chat ^ 2 ≤ 48 * Real.sqrt k * frobNorm A * frobNorm Ω ^ 2 := by
    have hch := frobNorm_choleskyFactor_sq_le hCh hΔCh (by
      simpa only [Fintype.card_fin] using lt_of_le_of_lt hCh_small (by norm_num))
    rw [Fintype.card_fin] at hch
    have hden : (1 : ℝ) / 2 ≤ 1 - Real.sqrt k * γ_ch := by linarith
    have hfrac : Real.sqrt k / (1 - Real.sqrt k * γ_ch) ≤ 2 * Real.sqrt k := by
      rw [div_le_iff₀ (by linarith)]
      have h := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt k)
      linarith
    calc frobNorm Chat ^ 2
        ≤ (Real.sqrt k / (1 - Real.sqrt k * γ_ch)) * frobNorm Btilde := hch
      _ ≤ (2 * Real.sqrt k) * (24 * frobNorm A * frobNorm Ω ^ 2) :=
          mul_le_mul hfrac hBtilde_le (frobNorm_nonneg _) (by positivity)
      _ = 48 * Real.sqrt k * frobNorm A * frobNorm Ω ^ 2 := by ring
  have hΔCh_le : frobNorm ΔCh ≤ 48 * Real.sqrt k * γ_ch * frobNorm A * frobNorm Ω ^ 2 := by
    calc frobNorm ΔCh ≤ γ_ch * frobNorm Chat ^ 2 := hΔCh
      _ ≤ γ_ch * (48 * Real.sqrt k * frobNorm A * frobNorm Ω ^ 2) :=
          mul_le_mul_of_nonneg_left hChat_sq_le hγch_nn
      _ = 48 * Real.sqrt k * γ_ch * frobNorm A * frobNorm Ω ^ 2 := by ring
  have hΔ₂_le : frobNorm Δ₂ ≤
      (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) * frobNorm A * frobNorm Ω ^ 2 := by
    have h1 : frobNorm ((2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh) ≤
        frobNorm ((2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ)) +
          frobNorm Δs + frobNorm ΔCh :=
      (frobNorm_add_le _ ΔCh).trans (add_le_add (frobNorm_add_le _ Δs) le_rfl)
    have hsym_part : frobNorm ((2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ)) ≤
        frobNorm Ω * (frobNorm Δ + frobNorm Δν) + frobNorm ΔB := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      have ha1 : frobNorm (Ωᵀ * (Δ + Δν)) ≤ frobNorm Ω * (frobNorm Δ + frobNorm Δν) := by
        calc frobNorm (Ωᵀ * (Δ + Δν)) ≤ frobNorm Ωᵀ * frobNorm (Δ + Δν) := frobNorm_mul_le _ _
          _ ≤ frobNorm Ω * (frobNorm Δ + frobNorm Δν) := by
              rw [frobNorm_transpose]
              exact mul_le_mul_of_nonneg_left (frobNorm_add_le Δ Δν) hΩ_nn
      have ha2 : frobNorm ((Δ + Δν)ᵀ * Ω) ≤ frobNorm Ω * (frobNorm Δ + frobNorm Δν) := by
        rw [← frobNorm_transpose, transpose_mul, transpose_transpose]; exact ha1
      have hsum : frobNorm (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) ≤
          frobNorm (Ωᵀ * (Δ + Δν)) + frobNorm ((Δ + Δν)ᵀ * Ω) + frobNorm ΔB + frobNorm ΔBᵀ :=
        (frobNorm_add_le _ _).trans <|
          add_le_add ((frobNorm_add_le _ _).trans (add_le_add (frobNorm_add_le _ _) le_rfl)) le_rfl
      rw [frobNorm_transpose] at hsum
      linarith
    have hΩΔ : frobNorm Ω * (frobNorm Δ + frobNorm Δν) ≤
        (γ_p + 3 * γ_u) * frobNorm A * frobNorm Ω ^ 2 := by
      have := mul_le_mul_of_nonneg_left (add_le_add hΔ hΔν_le) hΩ_nn
      linarith
    dsimp [Δ₂]
    linarith [h1, hsym_part, hΩΔ, hΔB_le, hΔs_le, hΔCh_le]
  -- Step 2: Bounds on `Chat` conditioning, `ΔFC`, and `Δ₁`.
  have hΔ₂_symm : Δ₂.IsSymm := by
    have hsym_core : (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ).IsSymm := by
      rw [IsSymm, transpose_add, transpose_add, transpose_add, transpose_mul, transpose_mul,
        transpose_transpose, transpose_transpose]; abel
    exact ((hsym_core.smul _).add hΔ_symm).add hΔCh_symm
  have hCh_eq : Chatᵀ * Chat = M + Δ₂ := by
    have hAν_symm : Aν.IsSymm := hA.isHermitian.isSymm.add (isSymm_one.smul ν)
    have hM_symm : M.IsSymm := by
      dsimp [M]; rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hAν_symm.eq,
        Matrix.mul_assoc]
    have hYnu_eq : Ynu = Aν * Ω + (Δ + Δν) := by
      rw [hYν, hY, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]; abel
    have hB_eq : Bhat = M + Ωᵀ * (Δ + Δν) + ΔB := by
      rw [hB, hYnu_eq, Matrix.mul_add, ← Matrix.mul_assoc]
    have hBt_eq : Bhatᵀ = M + (Δ + Δν)ᵀ * Ω + ΔBᵀ := by
      rw [hB_eq, transpose_add, transpose_add, hM_symm.eq, transpose_mul, transpose_transpose]
    rw [← hCh, hBt, hBt_eq, hB_eq]
    have hsum : (M + Ωᵀ * (Δ + Δν) + ΔB) + (M + (Δ + Δν)ᵀ * Ω + ΔBᵀ) =
        (2 : ℝ) • M + (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) := by rw [two_smul]; abel
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    dsimp [Δ₂]; abel
  have hM_pd : M.PosDef := posDef_transpose_mul_shifted_mul_self hk hkn hA hν hσA hσW
  have hChat_cond : l2PinvCondNumber Chat ≤ 2 * Real.sqrt κ_A * κ_Ω := by
    have hcond := l2PinvCondNumber_cholesky_le hk hkn hA hν hσA hσW hΔ₂_symm hCh_eq
      (lt_of_le_of_lt hθ (by norm_num))
    have h1_le_MM : (1 : ℝ) ≤ ‖M‖ * ‖M⁻¹‖ := by
      have h1 : (1 : Matrix (Fin k) (Fin k) ℝ) = M * M⁻¹ :=
        (mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM_pd.isUnit)).symm
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      have hnorm1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ = 1 := by
        rw [← diagonal_one, l2_opNorm_diagonal]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
        exact le_trans (by simp) (norm_le_pi_norm (fun _ : Fin k ↦ (1 : ℝ)) ⟨0, by omega⟩)
      exact (hnorm1 ▸ h1 ▸ l2_opNorm_mul M M⁻¹)
    have hM_pos : 0 < ‖M‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖M‖ = 0 := le_antisymm hle (norm_nonneg M)
      rw [h0, zero_mul] at h1_le_MM; linarith
    have hε_le : ‖Δ₂‖ / ‖M‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ hM_pos]
      have h := mul_le_mul_of_nonneg_right hθ (norm_nonneg M)
      have h2 : ‖Δ₂‖ ≤ ‖M‖ * ‖M⁻¹‖ * ‖Δ₂‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_MM (norm_nonneg Δ₂)
      linarith
    have hfac_le : Real.sqrt ((1 + ‖Δ₂‖ / ‖M‖) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hκΩ_nn : 0 ≤ κ_Ω := sketchCondKappa_nonneg hA hkn Ω
    calc l2PinvCondNumber Chat
        ≤ Real.sqrt ((1 + ‖Δ₂‖ / ‖M‖) / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * Real.sqrt κ_A * κ_Ω := hcond
      _ ≤ 2 * Real.sqrt κ_A * κ_Ω := by gcongr
  have hChat_frob_inv : frobNorm Chat * ‖Chat⁻¹‖ ≤ 2 * Real.sqrt k * Real.sqrt κ_A * κ_Ω := by
    have h1 : frobNorm Chat ≤ Real.sqrt k * ‖Chat‖ := by
      simpa only [Fintype.card_fin] using frobNorm_le_sqrt_card_right_mul_l2_opNorm Chat
    have h2 : ‖Chat‖ * ‖Chat⁻¹‖ = l2PinvCondNumber Chat := by
      rw [l2PinvCondNumber_def, IsUnit.pinv_eq_inv hC, mul_comm]
    calc frobNorm Chat * ‖Chat⁻¹‖ ≤ (Real.sqrt k * ‖Chat‖) * ‖Chat⁻¹‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = Real.sqrt k * l2PinvCondNumber Chat := by rw [← h2]; ring
      _ ≤ Real.sqrt k * (2 * Real.sqrt κ_A * κ_Ω) :=
          mul_le_mul_of_nonneg_left hChat_cond (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt k * Real.sqrt κ_A * κ_Ω := by ring
  have hΔFC_le : frobNorm ΔFC ≤
      24 * Real.sqrt k * γ_k * Real.sqrt κ_A * κ_Ω * frobNorm A * frobNorm Ω := by
    have hfc := frobNorm_deltaFC_le hγk_nn hC hFC hΔFC (lt_of_le_of_lt hFC_small (by norm_num))
    have hfrac : γ_k * frobNorm Chat * ‖Chat⁻¹‖ / (1 - γ_k * frobNorm Chat * ‖Chat⁻¹‖) ≤
        2 * (γ_k * frobNorm Chat * ‖Chat⁻¹‖) := by
      rw [div_le_iff₀ (by linarith)]
      have hden : (1 : ℝ) / 2 ≤ 1 - γ_k * frobNorm Chat * ‖Chat⁻¹‖ := by linarith
      have h := mul_le_mul_of_nonneg_left hden
        (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hγk_nn (frobNorm_nonneg Chat))
          (norm_nonneg Chat⁻¹)))
      linarith
    have hChat_nn : 0 ≤ frobNorm Chat := frobNorm_nonneg Chat
    calc frobNorm ΔFC
        ≤ (2 * (γ_k * frobNorm Chat * ‖Chat⁻¹‖)) * (6 * frobNorm A * frobNorm Ω) :=
          hfc.trans (mul_le_mul hfrac hYnu_le (frobNorm_nonneg _) (by positivity))
      _ = 12 * γ_k * (frobNorm Chat * ‖Chat⁻¹‖) * frobNorm A * frobNorm Ω := by ring
      _ ≤ 12 * γ_k * (2 * Real.sqrt k * Real.sqrt κ_A * κ_Ω) * frobNorm A * frobNorm Ω := by
          gcongr
      _ = 24 * Real.sqrt k * γ_k * Real.sqrt κ_A * κ_Ω * frobNorm A * frobNorm Ω := by ring
  have hΔ₁_le : frobNorm Δ₁ ≤
      (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k * Real.sqrt κ_A * κ_Ω) *
        frobNorm A * frobNorm Ω := by
    have h1 := (frobNorm_add_le (Δ + Δν) ΔFC).trans (add_le_add (frobNorm_add_le Δ Δν) le_rfl)
    dsimp [Δ₁]; linarith [h1, hΔ, hΔν_le, hΔFC_le]
  -- Step 3: Combine via the exact nonlinear perturbation bound.
  have hback := shiftedNystrom_backtrack_eq hA.isHermitian.isSymm Ω ν hY hYν hB hBt hCh hC hFC
    hSVD hV
  have hdiff := frobNorm_shiftedNystrom_diff_le (A := A) Ω Δ₁ (U := U) (σ := σ)
    hν hU hM_pd hΔ₂_symm (lt_of_le_of_lt hθ (by norm_num))
  rw [Fintype.card_fin] at hdiff
  have hinv_den : 1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hW_le : ‖W‖ ≤ Real.sqrt κ_A * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ :=
    l2_opNorm_weightedPinv_shifted_le hk hkn hA hν hσA hσW
  have hκA_ge1 : 1 ≤ κ_A := by
    have hσAν : 0 < (toEuclideanLin Aν).singularValues (k - 1) := by
      have hlt : k - 1 < n := by omega
      rw [show Aν = A + ν • 1 from rfl, singularValues_add_smul_one hA hν ⟨k - 1, hlt⟩]
      exact hσA
    exact one_le_l2PinvCondNumber_truncatedSVD hk hσAν
  have hsqrtκA_ge1 : 1 ≤ Real.sqrt κ_A := Real.one_le_sqrt.mpr hκA_ge1
  have hκΩ_ge1 : 1 ≤ κ_Ω := one_le_sketchCondKappa hk hkn hA hσW
  have hsqrtk_ge1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hκ_prod : Real.sqrt κ_A * κ_Ω ≤ κ_A * κ_Ω ^ 2 := by
    have h1 : Real.sqrt κ_A ≤ κ_A := by
      have := mul_le_mul_of_nonneg_left hsqrtκA_ge1 (Real.sqrt_nonneg κ_A)
      rwa [mul_one, Real.mul_self_sqrt (l2PinvCondNumber_nonneg _)] at this
    have h2 : κ_Ω ≤ κ_Ω ^ 2 := by
      have := mul_le_mul_of_nonneg_left hκΩ_ge1 (sketchCondKappa_nonneg hA hkn Ω)
      rwa [mul_one, ← sq] at this
    exact mul_le_mul h1 h2 (sketchCondKappa_nonneg hA hkn Ω) (l2PinvCondNumber_nonneg _)
  set C₁ : ℝ := γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k * Real.sqrt κ_A * κ_Ω
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hpinv_nn : 0 ≤ ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ := norm_nonneg _
  have hWΔ₁_le : ‖W‖ * frobNorm Δ₁ ≤
      (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * κ_A * κ_Ω ^ 2 * frobNorm A := by
    calc ‖W‖ * frobNorm Δ₁
        ≤ (Real.sqrt κ_A * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖) *
            (C₁ * frobNorm A * frobNorm Ω) :=
          mul_le_mul hW_le hΔ₁_le (frobNorm_nonneg _) (by positivity)
      _ = C₁ * Real.sqrt κ_A * κ_Ω * frobNorm A := by
          dsimp [κ_Ω]; rw [sketchCondKappa_def]; ring
      _ = (γ_p + 3 * γ_u) * (Real.sqrt κ_A * κ_Ω) * frobNorm A +
            24 * Real.sqrt k * γ_k * (Real.sqrt κ_A ^ 2) * κ_Ω ^ 2 * frobNorm A := by
          dsimp [C₁]; ring
      _ ≤ (γ_p + 3 * γ_u) * (κ_A * κ_Ω ^ 2) * frobNorm A +
            24 * Real.sqrt k * γ_k * κ_A * κ_Ω ^ 2 * frobNorm A := by
          rw [Real.sq_sqrt (l2PinvCondNumber_nonneg _)]
          gcongr
      _ = (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * κ_A * κ_Ω ^ 2 * frobNorm A := by ring
  have hMΔ₁_sq_le : ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 ≤
      (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * κ_A * κ_Ω ^ 2 * frobNorm A := by
    have hMinv := l2_opNorm_inv_transpose_mul_shifted_le hk hkn hA hν hσA hσW
    have hAν_norm : ‖Aν‖ = ‖A‖ + ν := l2_opNorm_add_smul_one hn1 hA hν
    have hAν_pos : 0 < ‖A‖ + ν := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hσ0_ge : (toEuclideanLin A).singularValues (k - 1) ≤ ‖A‖ := by
        rw [l2_opNorm_eq_singularValues_zero hA]
        exact (toEuclideanLin A).singularValues_antitone (Nat.zero_le _)
      linarith
    have hpinv_Aν : ‖(Aν.truncatedSVD k).pinv‖ = κ_A / (‖A‖ + ν) := by
      rw [show κ_A = ‖(Aν.truncatedSVD k).pinv‖ * ‖Aν.truncatedSVD k‖ from
          l2PinvCondNumber_def (Aν.truncatedSVD k),
        l2_opNorm_truncatedSVD_eq_opNorm Aν hk, hAν_norm]
      field_simp [hAν_pos.ne']
    have hΔ₁_sq : frobNorm Δ₁ ^ 2 ≤ (C₁ * frobNorm A * frobNorm Ω) ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) hΔ₁_le 2
    calc ‖M⁻¹‖ * frobNorm Δ₁ ^ 2
        ≤ (‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2 * (κ_A / (‖A‖ + ν))) *
            (C₁ * frobNorm A * frobNorm Ω) ^ 2 := by
          rw [← hpinv_Aν]
          exact mul_le_mul hMinv hΔ₁_sq (sq_nonneg _) (by positivity)
      _ = (C₁ * (frobNorm A / (‖A‖ + ν)) * Real.sqrt κ_A * κ_Ω) *
            (C₁ * Real.sqrt κ_A * κ_Ω * frobNorm A) := by
          have hsqκ : Real.sqrt κ_A * Real.sqrt κ_A = κ_A :=
            Real.mul_self_sqrt (l2PinvCondNumber_nonneg _)
          dsimp [κ_Ω]; rw [sketchCondKappa_def]
          field_simp [hAν_pos.ne']
          linear_combination -C₁ ^ 2 * frobNorm A ^ 2 * frobNorm Ω ^ 2 *
            ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2 * hsqκ
      _ ≤ 1 * (C₁ * Real.sqrt κ_A * κ_Ω * frobNorm A) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ = C₁ * Real.sqrt κ_A * κ_Ω * frobNorm A := one_mul _
      _ ≤ (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * κ_A * κ_Ω ^ 2 * frobNorm A := by
          have hsqκ : Real.sqrt κ_A ^ 2 = κ_A := Real.sq_sqrt (l2PinvCondNumber_nonneg _)
          have hexp : C₁ * Real.sqrt κ_A * κ_Ω * frobNorm A =
              (γ_p + 3 * γ_u) * (Real.sqrt κ_A * κ_Ω) * frobNorm A +
                24 * Real.sqrt k * γ_k * (Real.sqrt κ_A ^ 2) * κ_Ω ^ 2 * frobNorm A := by
            dsimp [C₁]; ring
          rw [hexp, hsqκ]
          have h1 : (γ_p + 3 * γ_u) * (Real.sqrt κ_A * κ_Ω) * frobNorm A ≤
              (γ_p + 3 * γ_u) * (κ_A * κ_Ω ^ 2) * frobNorm A := by gcongr
          linarith
  have hWsqΔ₂_le : ‖W‖ ^ 2 * frobNorm Δ₂ ≤
      (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) * κ_A * κ_Ω ^ 2 * frobNorm A := by
    have hWsq : ‖W‖ ^ 2 ≤ κ_A * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg W) hW_le 2
      rwa [mul_pow, Real.sq_sqrt (l2PinvCondNumber_nonneg _)] at h
    calc ‖W‖ ^ 2 * frobNorm Δ₂
        ≤ (κ_A * ‖((topEigenvectors hA hkn)ᵀ * Ω).pinv‖ ^ 2) *
            ((γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) * frobNorm A * frobNorm Ω ^ 2) :=
          mul_le_mul hWsq hΔ₂_le (frobNorm_nonneg _) (by positivity)
      _ = (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) * κ_A * κ_Ω ^ 2 * frobNorm A := by
          dsimp [κ_Ω]; rw [sketchCondKappa_def]; ring
  have hmain_comb :
      frobNorm (U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ - psdNystromApprox Aν Ω) ≤
        (308 + c_shift) * Real.sqrt k * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
    rw [hback]
    have h1 : (2 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖W‖ * frobNorm Δ₁ ≤ 4 * (‖W‖ * frobNorm Δ₁) := by
      have h2 : 2 / (1 - ‖M⁻¹‖ * ‖Δ₂‖) ≤ 4 := by
        rw [show (2 : ℝ) / (1 - ‖M⁻¹‖ * ‖Δ₂‖) = 2 * (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) by ring]; linarith
      calc (2 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖W‖ * frobNorm Δ₁
          = (2 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * (‖W‖ * frobNorm Δ₁) := by ring
        _ ≤ 4 * (‖W‖ * frobNorm Δ₁) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg W) (frobNorm_nonneg Δ₁))
    have h2 : (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2 ≤
        2 * (‖M⁻¹‖ * frobNorm Δ₁ ^ 2) := by
      calc (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖M⁻¹‖ * frobNorm Δ₁ ^ 2
          = (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * (‖M⁻¹‖ * frobNorm Δ₁ ^ 2) := by ring
        _ ≤ 2 * (‖M⁻¹‖ * frobNorm Δ₁ ^ 2) := mul_le_mul_of_nonneg_right hinv_den (by positivity)
    have h3 : (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖W‖ ^ 2 * frobNorm Δ₂ ≤
        2 * (‖W‖ ^ 2 * frobNorm Δ₂) := by
      calc (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * ‖W‖ ^ 2 * frobNorm Δ₂
          = (1 / (1 - ‖M⁻¹‖ * ‖Δ₂‖)) * (‖W‖ ^ 2 * frobNorm Δ₂) := by ring
        _ ≤ 2 * (‖W‖ ^ 2 * frobNorm Δ₂) :=
            mul_le_mul_of_nonneg_right hinv_den (mul_nonneg (sq_nonneg ‖W‖) (frobNorm_nonneg Δ₂))
    have hcoeff : 6 * (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) +
        2 * (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) ≤ 308 * Real.sqrt k * γ_p := by
      have h1' : γ_p ≤ Real.sqrt k * γ_p := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrtk_ge1 hγp_nn
      have h2' : γ_u ≤ Real.sqrt k * γ_p := hγu_le_γp.trans h1'
      have h3' : Real.sqrt k * γ_k ≤ Real.sqrt k * γ_p :=
        mul_le_mul_of_nonneg_left (hγk_le_γu.trans hγu_le_γp) (Real.sqrt_nonneg _)
      have h4' : Real.sqrt k * γ_ch ≤ Real.sqrt k * γ_p :=
        mul_le_mul_of_nonneg_left hγ_ch_le (Real.sqrt_nonneg _)
      linarith
    have hshift' : 2 * Real.sqrt k * ν ≤
        c_shift * Real.sqrt k * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
      calc 2 * Real.sqrt k * ν = Real.sqrt k * (2 * ν) := by ring
        _ ≤ Real.sqrt k * (c_shift * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A) :=
            mul_le_mul_of_nonneg_left hshift_abs (Real.sqrt_nonneg _)
        _ = c_shift * Real.sqrt k * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A := by ring
    have hprod_nn : 0 ≤ κ_A * κ_Ω ^ 2 * frobNorm A := by positivity
    have hcomb : (6 * (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) +
          2 * (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch)) * (κ_A * κ_Ω ^ 2 * frobNorm A) ≤
        308 * Real.sqrt k * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hprod_nn
    have hsum4 : 4 * (‖W‖ * frobNorm Δ₁) + 2 * (‖M⁻¹‖ * frobNorm Δ₁ ^ 2) +
          2 * (‖W‖ ^ 2 * frobNorm Δ₂) ≤
        308 * Real.sqrt k * γ_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
      have hW4 : 4 * (‖W‖ * frobNorm Δ₁) ≤
          4 * (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * (κ_A * κ_Ω ^ 2 * frobNorm A) := by
        linarith [hWΔ₁_le]
      have hM2 : 2 * (‖M⁻¹‖ * frobNorm Δ₁ ^ 2) ≤
          2 * (γ_p + 3 * γ_u + 24 * Real.sqrt k * γ_k) * (κ_A * κ_Ω ^ 2 * frobNorm A) := by
        linarith [hMΔ₁_sq_le]
      have hW2 : 2 * (‖W‖ ^ 2 * frobNorm Δ₂) ≤
          2 * (γ_p + 21 * γ_u + 48 * Real.sqrt k * γ_ch) * (κ_A * κ_Ω ^ 2 * frobNorm A) := by
        linarith [hWsqΔ₂_le]
      linarith
    refine hdiff.trans ?_
    linarith [h1, h2, h3, hsum4, hshift']
  have htilde := FloatingPoint.mul_gammaConst_le_highamTildeGamma
    (c := 308 + c_shift) (by linarith) hu_p hcnup
  calc frobNorm (U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ - psdNystromApprox Aν Ω)
      ≤ Real.sqrt k * ((308 + c_shift) * γ_p) * κ_A * κ_Ω ^ 2 * frobNorm A := by
        linarith [hmain_comb]
    _ ≤ Real.sqrt k * FloatingPoint.highamTildeGamma (308 + c_shift) n u_p *
          κ_A * κ_Ω ^ 2 * frobNorm A := by gcongr

/-- **Theorem 2.1 (`arXiv:2205.13355v3`, Section 2.3, eq. (2.16))**:
Total Frobenius-norm approximation error bound for the stabilized shifted single-pass Nyström
method in two precisions `u ≤ u_p`:
`frobNorm (A - Â_N) ≤ frobNorm ((A + ν • 1) - (A + ν • 1)_N) +
  √k * highamTildeGamma (308 + 3 * c_ν) n u_p * κ₂((A + ν • 1)_k) * κ̃(Ω)^2 * frobNorm A`. -/
theorem frobNorm_sub_shiftedNystrom_simplified_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    {u u_p ν c_ν : ℝ} (hu : 0 ≤ u) (hu_le : u ≤ u_p) (hν : 0 ≤ ν) (hν_le_A : ν ≤ frobNorm A)
    (hc_ν : 0 ≤ c_ν) (hγ_p_le1 : FloatingPoint.gammaConst n u_p ≤ 1)
    (hγ_ch_le : FloatingPoint.gammaConst (k + 1) u ≤ FloatingPoint.gammaConst n u_p)
    (hcnup : (308 + 3 * c_ν) * (n : ℝ) * u_p < 1)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))
    {Yhat Ynu Δ Δν ΔFC Fhat U : Matrix (Fin n) (Fin k) ℝ}
    {Bhat Btilde Chat ΔB Δs ΔCh V : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hY : Yhat = A * Ω + Δ) (hYν : Ynu = Yhat + ν • Ω + Δν)
    (hB : Bhat = Ωᵀ * Ynu + ΔB) (hBt : Btilde = (2 : ℝ)⁻¹ • (Bhat + Bhatᵀ) + Δs)
    (hCh : Btilde + ΔCh = Chatᵀ * Chat) (hC : IsUnit Chat)
    (hFC : ΔFC = Fhat * Chat - Ynu) (hSVD : Fhat = U * diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hΔ_symm : Δs.IsSymm) (hΔCh_symm : ΔCh.IsSymm)
    (hΔ : frobNorm Δ ≤ FloatingPoint.gammaConst n u_p * frobNorm A * frobNorm Ω)
    (hΔν : frobNorm Δν ≤ u * frobNorm (Yhat + ν • Ω))
    (hΔB : frobNorm ΔB ≤ FloatingPoint.gammaConst n u * frobNorm Ω * frobNorm Ynu)
    (hΔs : frobNorm Δs ≤ u * frobNorm Bhat)
    (hΔCh : frobNorm ΔCh ≤ FloatingPoint.gammaConst (k + 1) u * frobNorm Chat ^ 2)
    (hΔFC : frobNorm ΔFC ≤ FloatingPoint.gammaConst k u * frobNorm Fhat * frobNorm Chat)
    (hθ : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ *
        ‖(2 : ℝ)⁻¹ • (Ωᵀ * (Δ + Δν) + (Δ + Δν)ᵀ * Ω + ΔB + ΔBᵀ) + Δs + ΔCh‖ ≤ 1 / 2)
    (hCh_small : Real.sqrt k * FloatingPoint.gammaConst (k + 1) u ≤ 1 / 2)
    (hFC_small : FloatingPoint.gammaConst k u * frobNorm Chat * ‖Chat⁻¹‖ ≤ 1 / 2)
    (hquad : (FloatingPoint.gammaConst n u_p + 3 * FloatingPoint.gammaConst n u +
        24 * Real.sqrt k * FloatingPoint.gammaConst k u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
          sketchCondKappa hA hkn Ω) *
        (frobNorm A / (‖A‖ + ν)) *
        Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
        sketchCondKappa hA hkn Ω ≤ 1)
    (hν_bound : ν ≤ c_ν * u_p * frobNorm A * sketchCondKappa hA hkn Ω ^ 2) :
    frobNorm (A - U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ) ≤
      frobNorm ((A + ν • 1) - psdNystromApprox (A + ν • 1) Ω) +
        Real.sqrt k * FloatingPoint.highamTildeGamma (308 + 3 * c_ν) n u_p *
          l2PinvCondNumber ((A + ν • 1).truncatedSVD k) *
          sketchCondKappa hA hkn Ω ^ 2 * frobNorm A := by
  set Â := U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ
  set Aν := A + ν • 1
  set κ_A := l2PinvCondNumber (Aν.truncatedSVD k)
  set κ_Ω := sketchCondKappa hA hkn Ω
  have hn1 : 1 ≤ n := le_trans hk hkn
  have hu_p : 0 ≤ u_p := le_trans hu hu_le
  have hnup : (n : ℝ) * u_p < 1 := by
    have hle : (n : ℝ) * u_p ≤ (308 + 3 * c_ν) * (n : ℝ) * u_p := by
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 308 + 3 * c_ν)
          (mul_nonneg (Nat.cast_nonneg n) hu_p)
    exact lt_of_le_of_lt hle hcnup
  have hκA_ge1 : 1 ≤ κ_A := by
    have hσAν : 0 < (toEuclideanLin Aν).singularValues (k - 1) := by
      have hlt : k - 1 < n := by omega
      rw [show Aν = A + ν • 1 from rfl, singularValues_add_smul_one hA hν ⟨k - 1, hlt⟩]
      exact hσA
    exact one_le_l2PinvCondNumber_truncatedSVD hk hσAν
  have hA_nn : 0 ≤ frobNorm A := frobNorm_nonneg A
  have hκA_nn : 0 ≤ κ_A := l2PinvCondNumber_nonneg _
  have hγp_nn : 0 ≤ FloatingPoint.gammaConst n u_p := FloatingPoint.gammaConst_nonneg n hu_p hnup
  have hsqrtk_ge1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqrtn_le_n : Real.sqrt n ≤ n := by
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa only [mul_one, sq] using mul_le_mul_of_nonneg_left h1_le_n (Nat.cast_nonneg n)
    calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = n := Real.sqrt_sq (Nat.cast_nonneg n)
  have hu_le_γp : (n : ℝ) * u_p ≤ FloatingPoint.gammaConst n u_p :=
    FloatingPoint.mul_le_gammaConst n hu_p hnup
  have hshift_2c : 2 * ν ≤
      (2 * c_ν) * FloatingPoint.gammaConst n u_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
    have hnu_γ : u_p ≤ FloatingPoint.gammaConst n u_p := by
      have h1 : u_p ≤ (n : ℝ) * u_p := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_n hu_p
      exact h1.trans hu_le_γp
    calc 2 * ν ≤ 2 * (c_ν * u_p * frobNorm A * κ_Ω ^ 2) := by linarith
      _ ≤ 2 * (c_ν * FloatingPoint.gammaConst n u_p * frobNorm A * κ_Ω ^ 2) := by gcongr
      _ = (2 * c_ν) * FloatingPoint.gammaConst n u_p * 1 * κ_Ω ^ 2 * frobNorm A := by ring
      _ ≤ (2 * c_ν) * FloatingPoint.gammaConst n u_p * κ_A * κ_Ω ^ 2 * frobNorm A := by gcongr
  have hshift_n : Real.sqrt n * ν ≤
      c_ν * Real.sqrt k * FloatingPoint.gammaConst n u_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
    have hsn_u : Real.sqrt n * u_p ≤ FloatingPoint.gammaConst n u_p :=
      (mul_le_mul_of_nonneg_right hsqrtn_le_n hu_p).trans hu_le_γp
    calc Real.sqrt n * ν ≤ Real.sqrt n * (c_ν * u_p * frobNorm A * κ_Ω ^ 2) :=
          mul_le_mul_of_nonneg_left hν_bound (Real.sqrt_nonneg _)
      _ = c_ν * (Real.sqrt n * u_p) * κ_Ω ^ 2 * frobNorm A := by ring
      _ ≤ c_ν * FloatingPoint.gammaConst n u_p * κ_Ω ^ 2 * frobNorm A := by gcongr
      _ = c_ν * 1 * FloatingPoint.gammaConst n u_p * 1 * κ_Ω ^ 2 * frobNorm A := by ring
      _ ≤ c_ν * Real.sqrt k * FloatingPoint.gammaConst n u_p * κ_A * κ_Ω ^ 2 * frobNorm A := by
          gcongr
  have hcnup_2 : (308 + 2 * c_ν) * (n : ℝ) * u_p < 1 := by
    have hle : (308 + 2 * c_ν) * (n : ℝ) * u_p ≤ (308 + 3 * c_ν) * (n : ℝ) * u_p := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (by linarith : 308 + 2 * c_ν ≤ 308 + 3 * c_ν)
          (mul_nonneg (Nat.cast_nonneg n) hu_p)
    exact lt_of_le_of_lt hle hcnup
  have hdiff_shifted := frobNorm_shiftedNystrom_simplified_le hk hkn hA hu hu_le hν hν_le_A
    (by positivity : 0 ≤ 2 * c_ν) hγ_p_le1 hγ_ch_le hcnup_2 hσA hσW hY hYν hB hBt hCh hC hFC
    hSVD hU hV hΔ_symm hΔCh_symm hΔ hΔν hΔB hΔs hΔCh hΔFC hθ hCh_small hFC_small hquad hshift_2c
  have hsplit : A - Â = (Aν - psdNystromApprox Aν Ω) - (Â - psdNystromApprox Aν Ω) - ν • 1 := by
    dsimp [Aν]; abel
  have htri : frobNorm (A - Â) ≤
      frobNorm (Aν - psdNystromApprox Aν Ω) + frobNorm (Â - psdNystromApprox Aν Ω) +
        Real.sqrt n * ν := by
    rw [hsplit]
    have h1 : frobNorm ((Aν - psdNystromApprox Aν Ω) - (Â - psdNystromApprox Aν Ω) - ν • 1) ≤
        frobNorm (Aν - psdNystromApprox Aν Ω) + frobNorm (Â - psdNystromApprox Aν Ω) +
          frobNorm (ν • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (frobNorm_sub_le _ _).trans (add_le_add (frobNorm_sub_le _ _) le_rfl)
    rw [frobNorm_smul, abs_of_nonneg hν, frobNorm_one, Fintype.card_fin] at h1
    linarith
  have hγ_le_tilde : FloatingPoint.highamTildeGamma (308 + 2 * c_ν) n u_p +
      c_ν * FloatingPoint.gammaConst n u_p ≤
      FloatingPoint.highamTildeGamma (308 + 3 * c_ν) n u_p := by
    rw [FloatingPoint.highamTildeGamma_def, FloatingPoint.gammaConst_def,
      FloatingPoint.highamTildeGamma_def]
    have hden3 : 0 < 1 - (308 + 3 * c_ν) * (n : ℝ) * u_p := sub_pos.mpr hcnup
    have hden2 : 1 - (308 + 3 * c_ν) * (n : ℝ) * u_p ≤ 1 - (308 + 2 * c_ν) * (n : ℝ) * u_p := by
      have hle : (308 + 2 * c_ν) * (n : ℝ) * u_p ≤ (308 + 3 * c_ν) * (n : ℝ) * u_p := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (by linarith : 308 + 2 * c_ν ≤ 308 + 3 * c_ν)
            (mul_nonneg (Nat.cast_nonneg n) hu_p)
      linarith
    have hden1 : 1 - (308 + 3 * c_ν) * (n : ℝ) * u_p ≤ 1 - (n : ℝ) * u_p := by
      have hle : (n : ℝ) * u_p ≤ (308 + 3 * c_ν) * (n : ℝ) * u_p := by
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 308 + 3 * c_ν)
            (mul_nonneg (Nat.cast_nonneg n) hu_p)
      linarith
    have hp1 : ((308 + 2 * c_ν) * (n : ℝ) * u_p) / (1 - (308 + 2 * c_ν) * (n : ℝ) * u_p) ≤
        ((308 + 2 * c_ν) * (n : ℝ) * u_p) / (1 - (308 + 3 * c_ν) * (n : ℝ) * u_p) :=
      div_le_div_of_nonneg_left (by positivity) hden3 hden2
    have hp2 : c_ν * ((n : ℝ) * u_p / (1 - (n : ℝ) * u_p)) ≤
        (c_ν * (n : ℝ) * u_p) / (1 - (308 + 3 * c_ν) * (n : ℝ) * u_p) := by
      rw [mul_div_assoc', ← mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hden3 hden1
    calc ((308 + 2 * c_ν) * (n : ℝ) * u_p) / (1 - (308 + 2 * c_ν) * (n : ℝ) * u_p) +
          c_ν * ((n : ℝ) * u_p / (1 - (n : ℝ) * u_p))
        ≤ ((308 + 2 * c_ν) * (n : ℝ) * u_p) / (1 - (308 + 3 * c_ν) * (n : ℝ) * u_p) +
            (c_ν * (n : ℝ) * u_p) / (1 - (308 + 3 * c_ν) * (n : ℝ) * u_p) :=
          add_le_add hp1 hp2
      _ = ((308 + 3 * c_ν) * (n : ℝ) * u_p) / (1 - (308 + 3 * c_ν) * (n : ℝ) * u_p) := by
          rw [← add_div]; congr 1; ring
  have hprod_nn : 0 ≤ Real.sqrt k * κ_A * κ_Ω ^ 2 * frobNorm A := by positivity
  have hsum_le :
      Real.sqrt k * FloatingPoint.highamTildeGamma (308 + 2 * c_ν) n u_p * κ_A * κ_Ω ^ 2 *
          frobNorm A +
        c_ν * Real.sqrt k * FloatingPoint.gammaConst n u_p * κ_A * κ_Ω ^ 2 * frobNorm A ≤
      Real.sqrt k * FloatingPoint.highamTildeGamma (308 + 3 * c_ν) n u_p * κ_A * κ_Ω ^ 2 *
          frobNorm A := by
    have hmul := mul_le_mul_of_nonneg_right hγ_le_tilde hprod_nn
    linarith
  linarith [htri, hdiff_shifted, hshift_n, hsum_le]

/-- **Concrete IEEE `FloatingPoint.flMatMul` specialization of Theorem 2.1**:
instantiates Step 1 of Algorithm 2.1 directly with `Yhat = FloatingPoint.flMatMul A Ω δ η` under
floating-point rounding schedules `|δ|, |η| ≤ u_p` and orthonormal `Ω` (`Ωᵀ * Ω = 1`, where
Assumption 6 `ν ≤ c_ν * u_p * frobNorm A * frobNorm Ω ^ 2` implies the scale-invariant shift
condition automatically). -/
theorem frobNorm_sub_shiftedNystrom_flMatMul_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hΩ : Ωᵀ * Ω = 1) {u u_p ν c_ν : ℝ} (hu : 0 ≤ u) (hu_le : u ≤ u_p) (hν : 0 ≤ ν)
    (hν_le_A : ν ≤ frobNorm A) (hc_ν : 0 ≤ c_ν) (hγ_p_le1 : FloatingPoint.gammaConst n u_p ≤ 1)
    (hγ_ch_le : FloatingPoint.gammaConst (k + 1) u ≤ FloatingPoint.gammaConst n u_p)
    (hcnup : (308 + 3 * c_ν) * (n : ℝ) * u_p < 1)
    (hσA : 0 < (toEuclideanLin A).singularValues (k - 1) + ν)
    (hσW : 0 < (toEuclideanLin ((topEigenvectors hA hkn)ᵀ * Ω)).singularValues (k - 1))
    (δ η : Fin n → Fin k → Fin n → ℝ) (hδ : ∀ i j m, |δ i j m| ≤ u_p)
    (hη : ∀ i j m, |η i j m| ≤ u_p)
    {Ynu Δν ΔFC Fhat U : Matrix (Fin n) (Fin k) ℝ}
    {Bhat Btilde Chat ΔB Δs ΔCh V : Matrix (Fin k) (Fin k) ℝ} {σ : Fin k → ℝ}
    (hYν : Ynu = FloatingPoint.flMatMul A Ω δ η + ν • Ω + Δν)
    (hB : Bhat = Ωᵀ * Ynu + ΔB) (hBt : Btilde = (2 : ℝ)⁻¹ • (Bhat + Bhatᵀ) + Δs)
    (hCh : Btilde + ΔCh = Chatᵀ * Chat) (hC : IsUnit Chat)
    (hFC : ΔFC = Fhat * Chat - Ynu) (hSVD : Fhat = U * diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hΔ_symm : Δs.IsSymm) (hΔCh_symm : ΔCh.IsSymm)
    (hΔν : frobNorm Δν ≤ u * frobNorm (FloatingPoint.flMatMul A Ω δ η + ν • Ω))
    (hΔB : frobNorm ΔB ≤ FloatingPoint.gammaConst n u * frobNorm Ω * frobNorm Ynu)
    (hΔs : frobNorm Δs ≤ u * frobNorm Bhat)
    (hΔCh : frobNorm ΔCh ≤ FloatingPoint.gammaConst (k + 1) u * frobNorm Chat ^ 2)
    (hΔFC : frobNorm ΔFC ≤ FloatingPoint.gammaConst k u * frobNorm Fhat * frobNorm Chat)
    (hθ : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ *
        ‖(2 : ℝ)⁻¹ • (Ωᵀ * ((FloatingPoint.flMatMul A Ω δ η - A * Ω) + Δν) +
            ((FloatingPoint.flMatMul A Ω δ η - A * Ω) + Δν)ᵀ * Ω + ΔB + ΔBᵀ) +
          Δs + ΔCh‖ ≤ 1 / 2)
    (hCh_small : Real.sqrt k * FloatingPoint.gammaConst (k + 1) u ≤ 1 / 2)
    (hFC_small : FloatingPoint.gammaConst k u * frobNorm Chat * ‖Chat⁻¹‖ ≤ 1 / 2)
    (hquad : (FloatingPoint.gammaConst n u_p + 3 * FloatingPoint.gammaConst n u +
        24 * Real.sqrt k * FloatingPoint.gammaConst k u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
          sketchCondKappa hA hkn Ω) *
        (frobNorm A / (‖A‖ + ν)) *
        Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD k)) *
        sketchCondKappa hA hkn Ω ≤ 1)
    (hν_bound : ν ≤ c_ν * u_p * frobNorm A * frobNorm Ω ^ 2) :
    frobNorm (A - U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ) ≤
      frobNorm ((A + ν • 1) - psdNystromApprox (A + ν • 1) Ω) +
        Real.sqrt k * FloatingPoint.highamTildeGamma (308 + 3 * c_ν) n u_p *
          l2PinvCondNumber ((A + ν • 1).truncatedSVD k) *
          sketchCondKappa hA hkn Ω ^ 2 * frobNorm A := by
  have hu_p : 0 ≤ u_p := le_trans hu hu_le
  have hnup : (n : ℝ) * u_p < 1 := by
    have hle : (n : ℝ) * u_p ≤ (308 + 3 * c_ν) * (n : ℝ) * u_p := by
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 308 + 3 * c_ν)
          (mul_nonneg (Nat.cast_nonneg n) hu_p)
    exact lt_of_le_of_lt hle hcnup
  have hΔ : frobNorm (FloatingPoint.flMatMul A Ω δ η - A * Ω) ≤
      FloatingPoint.gammaConst n u_p * frobNorm A * frobNorm Ω :=
    frobNorm_flMatMul_sub_le A Ω δ η hu_p hnup hδ hη
  have hν_κ : ν ≤ c_ν * u_p * frobNorm A * sketchCondKappa hA hkn Ω ^ 2 :=
    hν_bound.trans (mul_le_mul_of_nonneg_left
      (frobNorm_sq_le_sketchCondKappa_sq_of_orthonormal hk hkn hA hΩ hσW)
      (mul_nonneg (mul_nonneg hc_ν hu_p) (frobNorm_nonneg A)))
  exact frobNorm_sub_shiftedNystrom_simplified_le hk hkn hA hu hu_le hν hν_le_A hc_ν hγ_p_le1
    hγ_ch_le hcnup hσA hσW (by abel : FloatingPoint.flMatMul A Ω δ η =
      A * Ω + (FloatingPoint.flMatMul A Ω δ η - A * Ω))
    hYν hB hBt hCh hC hFC hSVD hU hV hΔ_symm hΔCh_symm hΔ hΔν hΔB hΔs hΔCh hΔFC hθ hCh_small
    hFC_small hquad hν_κ

end ShiftedAlgorithm21

/-! ### 5. Non-Vacuity Witness for Theorem 2.1 (`Fin 3`, IEEE `binary32` / `binary64`) -/

section Witness

/-- **Non-vacuity witness for Theorem 2.1 (`frobNorm_sub_shiftedNystrom_flMatMul_le`)**:
on the `3 × 3` SPD matrix `A = diagonal ![16, 8, 1]` (`n = 3, k = 2`) with orthonormal coordinate
sketch `Ω`, IEEE `binary32` sketch precision `u_p = 2⁻²⁴`, IEEE `binary64` working precision
`u = 2⁻⁵³`, strictly positive shift `ν = 2⁻²⁴`, and nontrivial IEEE `binary32` `flMatMul` rounding
perturbation (`δ ≠ 0`), ALL hypotheses of `frobNorm_sub_shiftedNystrom_flMatMul_le` hold jointly
and the exact Frobenius error satisfies the Theorem 2.1 bound. -/
theorem exists_shifted_finitePrecision_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Matrix (Fin 3) (Fin 2) ℝ)
      (δ η : Fin 3 → Fin 2 → Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) (σ : Fin 2 → ℝ) (ν : ℝ)
      (hA : A.PosDef),
      Ωᵀ * Ω = 1 ∧ 0 < ν ∧
      (∀ i j m, |δ i j m| ≤ FloatingPoint.binary32UnitRoundoff) ∧
      (∀ i j m, |η i j m| ≤ FloatingPoint.binary32UnitRoundoff) ∧
      FloatingPoint.flMatMul A Ω δ η ≠ A * Ω ∧
      frobNorm (A - U * diagonal (shiftedNystromEigenvalues σ ν) * Uᵀ) ≤
        frobNorm ((A + ν • 1) - psdNystromApprox (A + ν • 1) Ω) +
          Real.sqrt 2 *
            FloatingPoint.highamTildeGamma (308 + 3 * (1 : ℝ)) 3
              FloatingPoint.binary32UnitRoundoff *
            l2PinvCondNumber ((A + ν • 1).truncatedSVD 2) *
            sketchCondKappa hA.posSemidef (by decide : 2 ≤ 3) Ω ^ 2 * frobNorm A := by
  let w : Fin 3 → ℝ := ![(16 : ℝ), 8, 1]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal w
  let Ω : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let u_p : ℝ := FloatingPoint.binary32UnitRoundoff
  let u : ℝ := FloatingPoint.binary64UnitRoundoff
  let ν : ℝ := u_p
  let δ : Fin 3 → Fin 2 → Fin 3 → ℝ := fun _ _ _ ↦ u_p
  let η : Fin 3 → Fin 2 → Fin 3 → ℝ := 0
  have hup_val : u_p = 1 / 16777216 := FloatingPoint.binary32UnitRoundoff_eq
  have hu_val : u = 1 / 9007199254740992 := by
    dsimp [u]
    rw [FloatingPoint.binary64UnitRoundoff_def, FloatingPoint.unitRoundoff_def]; norm_num
  have hu_nn : 0 ≤ u := by rw [hu_val]; positivity
  have hup_pos : 0 < u_p := by rw [hup_val]; norm_num
  have hu_le : u ≤ u_p := by rw [hu_val, hup_val]; norm_num
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [w]
  have hΩ : Ωᵀ * Ω = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, Matrix.mul_apply, Fin.sum_univ_three]
  have hδ : ∀ i j m, |δ i j m| ≤ u_p := fun _ _ _ ↦ by simp [δ, abs_of_nonneg hup_pos.le]
  have hη : ∀ i j m, |η i j m| ≤ u_p := fun _ _ _ ↦ by simp [η, hup_pos.le]
  have hfl_eq : FloatingPoint.flMatMul A Ω δ η = (1 + u_p) • (A * Ω) := by
    ext i j
    simp only [FloatingPoint.flMatMul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      FloatingPoint.flDot_def, δ, η, Pi.zero_apply]
    change FloatingPoint.flSum (fun m ↦ A i m * Ω m j * (1 + u_p)) 0 = _
    rw [FloatingPoint.flSum_zero_pert, ← Finset.sum_mul, mul_comm]
  have hfl_ne : FloatingPoint.flMatMul A Ω δ η ≠ A * Ω := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    rw [hfl_eq] at h00
    simp [A, w, Ω, Matrix.mul_apply, Fin.sum_univ_three, hup_val] at h00
  let Δ : Matrix (Fin 3) (Fin 2) ℝ := FloatingPoint.flMatMul A Ω δ η - A * Ω
  have hΔ_eq : Δ = u_p • (A * Ω) := by
    dsimp [Δ]; rw [hfl_eq, add_smul, one_smul, add_sub_cancel_left]
  let Ynu : Matrix (Fin 3) (Fin 2) ℝ := FloatingPoint.flMatMul A Ω δ η + ν • Ω
  let Bhat : Matrix (Fin 2) (Fin 2) ℝ := Ωᵀ * Ynu
  have hBhat_eq : Bhat = diagonal ![(1 + u_p) * 16 + ν, (1 + u_p) * 8 + ν] := by
    dsimp [Bhat, Ynu]; rw [hfl_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, w, Ω, Matrix.mul_apply, Fin.sum_univ_three]
  have hBhat_symm : Bhatᵀ = Bhat := by rw [hBhat_eq, diagonal_transpose]
  let d : Fin 2 → ℝ := ![Real.sqrt ((1 + u_p) * 16 + ν), Real.sqrt ((1 + u_p) * 8 + ν)]
  let Chat : Matrix (Fin 2) (Fin 2) ℝ := diagonal d
  have hd_pos : ∀ i : Fin 2, 0 < d i := fun i ↦ by
    fin_cases i <;> dsimp [d] <;> exact Real.sqrt_pos.mpr (by dsimp [ν]; rw [hup_val]; norm_num)
  have hChat_unit : IsUnit Chat :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd_pos i).ne'.isUnit)
  have hCh_eq : Bhat + 0 = Chatᵀ * Chat := by
    rw [add_zero, hBhat_eq]; dsimp [Chat]; rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> dsimp [d] <;>
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        (Real.mul_self_sqrt (by dsimp [ν]; rw [hup_val]; norm_num)).symm
  let Fhat : Matrix (Fin 3) (Fin 2) ℝ := Ynu * Chat⁻¹
  have hChat_inv : Chat⁻¹ = diagonal fun i ↦ (d i)⁻¹ :=
    inv_diagonal_eq_diagonal_inv fun i ↦ (hd_pos i).ne'
  have hSVD : Fhat = Ω * diagonal d * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    dsimp [Fhat, Ynu]; rw [hfl_eq, hChat_inv, transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, mul_zero, zero_mul, add_zero, mul_one, one_mul]
      have hp : 0 < (1 + u_p) * 16 + ν := by dsimp [ν]; rw [hup_val]; norm_num
      field_simp [(Real.sqrt_pos.mpr hp).ne']
      rw [Real.sq_sqrt hp.le]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, diagonal_apply_eq, diagonal_apply_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      have hp : 0 < (1 + u_p) * 8 + ν := by dsimp [ν]; rw [hup_val]; norm_num
      field_simp [(Real.sqrt_pos.mpr hp).ne']
      rw [Real.sq_sqrt hp.le]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, A, w, Ω, d]
  have hA_sv : ∀ i : Fin 3, (toEuclideanLin A).singularValues i = w i := fun i ↦
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A w
      (fun j ↦ by fin_cases j <;> norm_num [w])
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [w] at hab ⊢; norm_num)
      1 1 (by simp [A]) i
  have hσ0 : (toEuclideanLin A).singularValues 0 = 16 := by simpa [w] using hA_sv ⟨0, by decide⟩
  have hσ1 : (toEuclideanLin A).singularValues 1 = 8 := by simpa [w] using hA_sv ⟨1, by decide⟩
  have hA_norm : ‖A‖ = 16 := (l2_opNorm_eq_singularValues_zero hApd.posSemidef).trans hσ0
  have hA_frob : frobNorm A = Real.sqrt 321 := by
    rw [frobNorm_diagonal, Fin.sum_univ_three]; simp [w]; norm_num
  have hν_le_A : ν ≤ frobNorm A := by
    rw [hA_frob]; dsimp [ν]; rw [hup_val]
    exact le_trans (by norm_num : (1 / 16777216 : ℝ) ≤ 1) (Real.one_le_sqrt.mpr (by norm_num))
  have hA_frob_le : frobNorm A ≤ 18 := by
    rw [hA_frob, Real.sqrt_le_iff]; norm_num
  have hA_frob_ge : (17 : ℝ) ≤ frobNorm A := by
    rw [hA_frob, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hΩ_frob : frobNorm Ω = Real.sqrt 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using frobNorm_of_orthonormal hΩ
  have hW1_span : ∀ i : Fin 2,
      (toEuclideanLin ((topEigenvectors hApd.posSemidef
        (by decide : 2 ≤ 3))ᵀ * Ω)).singularValues i =
        1 := by
    let W₁ := topEigenvectors hApd.posSemidef (by decide : 2 ≤ 3)
    have hW1_orth : W₁ᵀ * W₁ = 1 := transpose_topEigenvectors_mul_self hApd.posSemidef (by decide)
    -- Every column of `W₁` is an eigenvector of `A = diagonal ![16, 8, 1]` with eigenvalue `≥ 8`,
    -- hence has zero third entry!
    have hW1_row2 : ∀ j : Fin 2, W₁ 2 j = 0 := fun j ↦ by
      have hspec := sortedEigenmatrix_spec hApd.posSemidef
      have hW_orth := transpose_sortedEigenmatrix_mul_self hApd.posSemidef
      have hAW : A * sortedEigenmatrix hApd.posSemidef =
          sortedEigenmatrix hApd.posSemidef *
            diagonal (fun r : Fin 3 ↦ (toEuclideanLin A).singularValues r) := by
        calc A * sortedEigenmatrix hApd.posSemidef
            = sortedEigenmatrix hApd.posSemidef *
                diagonal (fun r : Fin 3 ↦ (toEuclideanLin A).singularValues r) *
                (sortedEigenmatrix hApd.posSemidef)ᵀ * sortedEigenmatrix hApd.posSemidef :=
              congrArg (· * sortedEigenmatrix hApd.posSemidef) hspec
          _ = sortedEigenmatrix hApd.posSemidef *
                diagonal (fun r : Fin 3 ↦ (toEuclideanLin A).singularValues r) *
                ((sortedEigenmatrix hApd.posSemidef)ᵀ * sortedEigenmatrix hApd.posSemidef) := by
              simp only [Matrix.mul_assoc]
          _ = sortedEigenmatrix hApd.posSemidef *
                diagonal (fun r : Fin 3 ↦ (toEuclideanLin A).singularValues r) := by
              rw [hW_orth, Matrix.mul_one]
      have hrow := congr_fun₂ hAW 2 (Fin.castLE (by decide : 2 ≤ 3) j)
      simp only [A, diagonal_mul, mul_diagonal, w, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_mul] at hrow
      have hσ_ge8 : (8 : ℝ) ≤
          (toEuclideanLin A).singularValues (Fin.castLE (by decide : 2 ≤ 3) j) := by
        fin_cases j <;> simp [hσ0, hσ1]; norm_num
      have hW1_eq : W₁ 2 j =
          (sortedEigenmatrix hApd.posSemidef) 2 (Fin.castLE (by decide : 2 ≤ 3) j) := by
        simp [W₁, topEigenvectors_def]
      rw [hW1_eq]; nlinarith
    have hW1Ω_orth : (W₁ᵀ * Ω)ᵀ * (W₁ᵀ * Ω) = 1 := by
      have hΩΩt : Ω * Ωᵀ = diagonal ![(1 : ℝ), 1, 0] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [Ω, Matrix.mul_apply, Fin.sum_univ_two]
      have hW1_proj : W₁ᵀ * (Ω * Ωᵀ) * W₁ = W₁ᵀ * W₁ := by
        ext r c
        simp [hΩΩt, Matrix.mul_apply, Fin.sum_univ_three, hW1_row2]
      have hright : (W₁ᵀ * Ω) * (W₁ᵀ * Ω)ᵀ = 1 := by
        calc (W₁ᵀ * Ω) * (W₁ᵀ * Ω)ᵀ = W₁ᵀ * (Ω * Ωᵀ) * W₁ := by
              rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
          _ = W₁ᵀ * W₁ := hW1_proj
          _ = 1 := hW1_orth
      exact _root_.mul_eq_one_comm.mp hright
    have hmem : (W₁ᵀ * Ω) ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff']
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hW1Ω_orth
    let U₀ : Matrix.unitaryGroup (Fin 2) ℝ := ⟨W₁ᵀ * Ω, hmem⟩
    exact fun i ↦ singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (W₁ᵀ * Ω)
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) U₀ 1 (by simp [U₀]) i
  have hσW_eq : (toEuclideanLin ((topEigenvectors hApd.posSemidef
      (by decide : 2 ≤ 3))ᵀ * Ω)).singularValues (2 - 1) = 1 :=
    hW1_span ⟨1, by decide⟩
  have hκΩ_eq : sketchCondKappa hApd.posSemidef (by decide : 2 ≤ 3) Ω = Real.sqrt 2 := by
    rw [sketchCondKappa_def, hΩ_frob,
      l2_opNorm_pinv_topEigenvectors_mul_eq (by decide) (by decide) hApd.posSemidef
        (by rw [hσW_eq]; norm_num), hσW_eq, inv_one, mul_one]
  have hκA_le : l2PinvCondNumber ((A + ν • 1).truncatedSVD 2) ≤ 2 := by
    have hσAν : (toEuclideanLin (A + ν • 1)).singularValues (2 - 1) = 8 + ν := by
      simpa [hσ1] using singularValues_add_smul_one hApd.posSemidef hup_pos.le ⟨1, by decide⟩
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [hσAν]; dsimp [ν]; rw [hup_val]; norm_num),
      l2_opNorm_add_smul_one (by decide) hApd.posSemidef hup_pos.le, hA_norm, hσAν]
    rw [div_le_iff₀ (by dsimp [ν]; rw [hup_val]; norm_num)]
    dsimp [ν]; rw [hup_val]; norm_num
  have hκA_nn : 0 ≤ l2PinvCondNumber ((A + ν • 1).truncatedSVD 2) := l2PinvCondNumber_nonneg _
  have hsqrtκA_le : Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) ≤ 2 :=
    (Real.sqrt_le_sqrt hκA_le).trans (by rw [Real.sqrt_le_iff]; norm_num)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  -- Verify precision inequalities
  have hγp_le : FloatingPoint.gammaConst 3 u_p ≤ 1 / 1000000 := by
    rw [FloatingPoint.gammaConst_def, Nat.cast_ofNat, hup_val]; norm_num
  have hγu_le : FloatingPoint.gammaConst 3 u ≤ 1 / 1000000000000 := by
    rw [FloatingPoint.gammaConst_def, Nat.cast_ofNat, hu_val]; norm_num
  have hγk_le : FloatingPoint.gammaConst 2 u ≤ 1 / 1000000000000 := by
    rw [FloatingPoint.gammaConst_def, Nat.cast_ofNat, hu_val]; norm_num
  have hγch_le : FloatingPoint.gammaConst 3 u ≤ FloatingPoint.gammaConst 3 u_p :=
    FloatingPoint.gammaConst_mono_right 3 hu_nn hu_le (by rw [hup_val]; norm_num)
  have hθ_le : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ *
      ‖(2 : ℝ)⁻¹ • (Ωᵀ * (Δ + 0) + (Δ + 0)ᵀ * Ω + 0 + 0ᵀ) + 0 + 0‖ ≤ 1 / 2 := by
    have hM_eq : Ωᵀ * (A + ν • 1) * Ω = diagonal ![16 + ν, 8 + ν] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, w, Ω, Matrix.mul_apply, Fin.sum_univ_three]
    have hM_inv : (Ωᵀ * (A + ν • 1) * Ω)⁻¹ = diagonal ![(16 + ν)⁻¹, (8 + ν)⁻¹] := by
      rw [hM_eq]
      refine (inv_diagonal_eq_diagonal_inv fun i ↦ ?_).trans ?_
      · fin_cases i <;> dsimp [ν] <;> rw [hup_val] <;> norm_num
      · congr 1; ext i; fin_cases i <;> simp
    have hMinv_norm : ‖(Ωᵀ * (A + ν • 1) * Ω)⁻¹‖ ≤ 1 / 8 := by
      rw [hM_inv, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i <;> simp only [Real.norm_eq_abs] <;> dsimp [ν] <;> rw [hup_val] <;> norm_num
    have hΔ₂_eq : (2 : ℝ)⁻¹ • (Ωᵀ * (Δ + 0) + (Δ + 0)ᵀ * Ω + 0 + 0ᵀ) + 0 + 0 =
        diagonal ![u_p * 16, u_p * 8] := by
      rw [hΔ_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, w, Ω, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hΔ₂_norm : ‖(2 : ℝ)⁻¹ • (Ωᵀ * (Δ + 0) + (Δ + 0)ᵀ * Ω + 0 + 0ᵀ) + 0 + 0‖ ≤ 1 := by
      rw [hΔ₂_eq, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp only [Real.norm_eq_abs] <;> rw [hup_val] <;> norm_num
    exact (mul_le_mul hMinv_norm hΔ₂_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hChat_frob_le : frobNorm Chat ≤ 6 := by
    rw [frobNorm_diagonal, Fin.sum_univ_two]
    dsimp [d]
    rw [Real.sq_sqrt (by dsimp [ν]; rw [hup_val]; norm_num),
      Real.sq_sqrt (by dsimp [ν]; rw [hup_val]; norm_num), Real.sqrt_le_iff]
    dsimp [ν]; rw [hup_val]; norm_num
  have hChat_inv_le : ‖Chat⁻¹‖ ≤ 1 := by
    rw [hChat_inv, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i
    · change ‖(Real.sqrt ((1 + u_p) * 16 + ν))⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_le_one₀ (Real.sqrt_pos.mpr (by dsimp [ν]; rw [hup_val]; norm_num)), Real.one_le_sqrt]
      dsimp [ν]; rw [hup_val]; norm_num
    · change ‖(Real.sqrt ((1 + u_p) * 8 + ν))⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_le_one₀ (Real.sqrt_pos.mpr (by dsimp [ν]; rw [hup_val]; norm_num)), Real.one_le_sqrt]
      dsimp [ν]; rw [hup_val]; norm_num
  have hFC_small : FloatingPoint.gammaConst 2 u * frobNorm Chat * ‖Chat⁻¹‖ ≤ 1 / 2 := by
    have hγ2_nn : 0 ≤ FloatingPoint.gammaConst 2 u :=
      FloatingPoint.gammaConst_nonneg 2 hu_nn (by rw [hu_val]; norm_num)
    calc FloatingPoint.gammaConst 2 u * frobNorm Chat * ‖Chat⁻¹‖
        ≤ (1 / 1000000000000) * 6 * 1 :=
          mul_le_mul (mul_le_mul hγk_le hChat_frob_le (frobNorm_nonneg _) (by norm_num))
            hChat_inv_le (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hquad : (FloatingPoint.gammaConst 3 u_p + 3 * FloatingPoint.gammaConst 3 u +
      24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
        Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) *
        sketchCondKappa hApd.posSemidef (by decide : 2 ≤ 3) Ω) *
      (frobNorm A / (‖A‖ + ν)) *
      Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) *
      sketchCondKappa hApd.posSemidef (by decide : 2 ≤ 3) Ω ≤ 1 := by
    rw [hκΩ_eq, hA_norm]
    have h1 : FloatingPoint.gammaConst 3 u_p + 3 * FloatingPoint.gammaConst 3 u +
        24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2 ≤ 1 / 100000 := by
      have hsq2_2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hprod : 24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2 ≤
          96 * (1 / 1000000000000) := by
        have hγ2_nn : 0 ≤ FloatingPoint.gammaConst 2 u :=
          FloatingPoint.gammaConst_nonneg 2 hu_nn (by rw [hu_val]; norm_num)
        calc 24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
              Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2
            = 24 * (Real.sqrt 2 * Real.sqrt 2) * FloatingPoint.gammaConst 2 u *
                Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) := by ring
          _ = 48 * FloatingPoint.gammaConst 2 u *
                Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) := by rw [hsq2_2]; ring
          _ ≤ 48 * (1 / 1000000000000) * 2 := by gcongr
          _ = 96 * (1 / 1000000000000) := by ring
      linarith
    have hratio : frobNorm A / (16 + ν) ≤ 2 := by
      rw [div_le_iff₀ (by dsimp [ν]; rw [hup_val]; norm_num)]
      dsimp [ν]; rw [hup_val]; linarith
    have hprod_nn : 0 ≤ (FloatingPoint.gammaConst 3 u_p + 3 * FloatingPoint.gammaConst 3 u +
        24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2) := by
      have hγ3p := FloatingPoint.gammaConst_nonneg 3 hup_pos.le (by rw [hup_val]; norm_num)
      have hγ3u := FloatingPoint.gammaConst_nonneg 3 hu_nn (by rw [hu_val]; norm_num)
      have hγ2u := FloatingPoint.gammaConst_nonneg 2 hu_nn (by rw [hu_val]; norm_num)
      positivity
    calc (FloatingPoint.gammaConst 3 u_p + 3 * FloatingPoint.gammaConst 3 u +
            24 * Real.sqrt 2 * FloatingPoint.gammaConst 2 u *
              Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2) *
          (frobNorm A / (16 + ν)) *
          Real.sqrt (l2PinvCondNumber ((A + ν • 1).truncatedSVD 2)) * Real.sqrt 2
        ≤ (1 / 100000) * 2 * 2 * 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hν_bound : ν ≤ (1 : ℝ) * u_p * frobNorm A * frobNorm Ω ^ 2 := by
    rw [hΩ_frob, Real.sq_sqrt zero_le_two, one_mul]
    dsimp [ν]; nlinarith
  have hmain := frobNorm_sub_shiftedNystrom_flMatMul_le (hk := by decide) (hkn := by decide)
    hApd.posSemidef hΩ (u := u) (u_p := u_p) (ν := ν) (c_ν := 1)
    hu_nn hu_le hup_pos.le hν_le_A zero_le_one (hγp_le.trans (by norm_num)) hγch_le
    (by rw [hup_val]; norm_num) (by rw [hσ1]; dsimp [ν]; rw [hup_val]; norm_num)
    (by rw [hσW_eq]; norm_num) δ η hδ hη
    (Ynu := Ynu) (Δν := 0) (ΔFC := 0) (Fhat := Fhat) (U := Ω)
    (Bhat := Bhat) (Btilde := Bhat) (Chat := Chat) (ΔB := 0) (Δs := 0) (ΔCh := 0) (V := 1) (σ := d)
    (by simp [Ynu]) (by simp [Bhat])
    (by rw [hBhat_symm, add_zero, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])
    hCh_eq hChat_unit
    (by dsimp [Fhat]; rw [Matrix.mul_assoc, nonsing_inv_mul Chat
      ((isUnit_iff_isUnit_det Chat).mp hChat_unit), Matrix.mul_one, sub_self])
    hSVD hΩ (by simp) isSymm_zero isSymm_zero
    (by rw [frobNorm_zero]; exact mul_nonneg hu_nn (frobNorm_nonneg _))
    (by rw [frobNorm_zero]
        exact mul_nonneg (mul_nonneg
          (FloatingPoint.gammaConst_nonneg 3 hu_nn (by rw [hu_val]; norm_num))
          (frobNorm_nonneg _)) (frobNorm_nonneg _))
    (by rw [frobNorm_zero]; exact mul_nonneg hu_nn (frobNorm_nonneg _))
    (by rw [frobNorm_zero]
        exact mul_nonneg
          (FloatingPoint.gammaConst_nonneg 3 hu_nn (by rw [hu_val]; norm_num)) (sq_nonneg _))
    (by rw [frobNorm_zero]
        exact mul_nonneg (mul_nonneg
          (FloatingPoint.gammaConst_nonneg 2 hu_nn (by rw [hu_val]; norm_num))
          (frobNorm_nonneg _)) (frobNorm_nonneg _))
    hθ_le
    (by calc Real.sqrt 2 * FloatingPoint.gammaConst 3 u ≤ 2 * (1 / 1000000000000) :=
          mul_le_mul hsq2_le2 hγu_le (FloatingPoint.gammaConst_nonneg 3 hu_nn
            (by rw [hu_val]; norm_num)) zero_le_two
        _ ≤ 1 / 2 := by norm_num)
    hFC_small hquad hν_bound
  exact ⟨A, Ω, δ, η, Ω, d, ν, hApd, hΩ, hup_pos, hδ, hη, hfl_ne, hmain⟩

end Witness

end Papers.arxiv_2205_13355
