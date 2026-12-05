module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.TransferCertificates

/-!
# Block Closed-Loop Gramian Certificates and First-Order Transfer Norms

This module packages two reusable verification helpers built on top of `TransferCertificates`:

1. **`padTopZ`, `padBotZ`, `padLeftZ`, `padRightZ`**, **`closedLoop_blocks_matScaled`**, and
   **`lqgCost_eq_sum_traces_of_int_lyapunov`**: zero-padded integer input/output matrices that lift
   closed-loop `checkClosedLoopZ` + `checkIntLyapCert` + two `checkLyapEqZ` Gramian solutions
   directly to exact rational formulas for all four closed-loop blocks and `lqgCost`.
2. **`firstOrder_isHurwitzStable`**, **`firstOrder_hInfNorm_eq`**, and
   **`firstOrder_h2Norm_sq_eq`**: exact closed-form `H_∞` and `H₂²` norms for any `1 × 1`
   Hurwitz-stable SISO realization `transferMatrix !![-a] !![b] !![c]` (`0 < a`).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Zero-Padded Closed-Loop Block Realizations and Exact Rational `lqgCost` -/

section ClosedLoopBlockGramians

/-- Top-pad an `(n × m)` integer matrix to `Fin (n + q) × Fin m` by zeros in the bottom `q` rows. -/
def padTopZ {n q m : ℕ} (B_z : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin (n + q)) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if hi : i.1 < n then B_z ⟨i.1, hi⟩ j else 0

theorem padTopZ_def {n q m : ℕ} (B_z : Matrix (Fin n) (Fin m) ℤ) :
    padTopZ (q := q) B_z = Matrix.of fun i j ↦ if hi : i.1 < n then B_z ⟨i.1, hi⟩ j else 0 :=
  rfl

/-- Bottom-pad a `(q × p)` integer matrix to `Fin (n + q) × Fin p` by zeros in the top `n` rows. -/
def padBotZ {n q p : ℕ} (BK_z : Matrix (Fin q) (Fin p) ℤ) : Matrix (Fin (n + q)) (Fin p) ℤ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then 0 else BK_z ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2⟩ j

theorem padBotZ_def {n q p : ℕ} (BK_z : Matrix (Fin q) (Fin p) ℤ) :
    padBotZ (n := n) BK_z = Matrix.of fun i j ↦
      if hi : i.1 < n then 0
      else BK_z ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2⟩ j :=
  rfl

/-- Left-pad a `(p × n)` integer matrix to `Fin p × Fin (n + q)` by zeros in the right `q` cols. -/
def padLeftZ {n q p : ℕ} (C_z : Matrix (Fin p) (Fin n) ℤ) : Matrix (Fin p) (Fin (n + q)) ℤ :=
  Matrix.of fun i j ↦ if hj : j.1 < n then C_z i ⟨j.1, hj⟩ else 0

theorem padLeftZ_def {n q p : ℕ} (C_z : Matrix (Fin p) (Fin n) ℤ) :
    padLeftZ (q := q) C_z = Matrix.of fun i j ↦ if hj : j.1 < n then C_z i ⟨j.1, hj⟩ else 0 :=
  rfl

/-- Right-pad an `(m × q)` integer matrix to `Fin m × Fin (n + q)` by zeros in the left `n` cols. -/
def padRightZ {n q m : ℕ} (CK_z : Matrix (Fin m) (Fin q) ℤ) : Matrix (Fin m) (Fin (n + q)) ℤ :=
  Matrix.of fun i j ↦
    if hj : j.1 < n then 0 else CK_z i ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2⟩

theorem padRightZ_def {n q m : ℕ} (CK_z : Matrix (Fin m) (Fin q) ℤ) :
    padRightZ (n := n) CK_z = Matrix.of fun i j ↦
      if hj : j.1 < n then 0
      else CK_z i ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2⟩ :=
  rfl

private lemma fromRows_top_reindex {n q m : ℕ} (kB : ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ) :
    (Matrix.fromRows (matScaled kB B_z) (0 : Matrix (Fin q) (Fin m) ℝ)).reindex
      finSumFinEquiv (Equiv.refl (Fin m)) = matScaled kB (padTopZ (q := q) B_z) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hi : i.1 < n
  · have hi_eq : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hi_eq, Matrix.fromRows_apply_inl]
    simp [matScaled_def, padTopZ_def, hi]
  · have hi_lt : i.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2
    have hi_eq : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - n, hi_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hi)])
    rw [hi_eq, Matrix.fromRows_apply_inr]
    simp [matScaled_def, padTopZ_def, hi]

private lemma fromRows_bot_reindex {n q p : ℕ} (kBK : ℤ) (BK_z : Matrix (Fin q) (Fin p) ℤ) :
    (Matrix.fromRows (0 : Matrix (Fin n) (Fin p) ℝ) (matScaled kBK BK_z)).reindex
      finSumFinEquiv (Equiv.refl (Fin p)) = matScaled kBK (padBotZ (n := n) BK_z) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hi : i.1 < n
  · have hi_eq : finSumFinEquiv.symm i = Sum.inl ⟨i.1, hi⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hi_eq, Matrix.fromRows_apply_inl]
    simp [matScaled_def, padBotZ_def, hi]
  · have hi_lt : i.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hi) i.2
    have hi_eq : finSumFinEquiv.symm i = Sum.inr ⟨i.1 - n, hi_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hi)])
    rw [hi_eq, Matrix.fromRows_apply_inr]
    simp [matScaled_def, padBotZ_def, hi]

private lemma fromCols_left_reindex {n q p : ℕ} (kC : ℤ) (C_z : Matrix (Fin p) (Fin n) ℤ) :
    (Matrix.fromCols (matScaled kC C_z) (0 : Matrix (Fin p) (Fin q) ℝ)).reindex
      (Equiv.refl (Fin p)) finSumFinEquiv = matScaled kC (padLeftZ (q := q) C_z) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hj : j.1 < n
  · have hj_eq : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hj_eq, Matrix.fromCols_apply_inl]
    simp [matScaled_def, padLeftZ_def, hj]
  · have hj_lt : j.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2
    have hj_eq : finSumFinEquiv.symm j = Sum.inr ⟨j.1 - n, hj_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hj)])
    rw [hj_eq, Matrix.fromCols_apply_inr]
    simp [matScaled_def, padLeftZ_def, hj]

private lemma fromCols_right_reindex {n q m : ℕ} (kCK : ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ) :
    (Matrix.fromCols (0 : Matrix (Fin m) (Fin n) ℝ) (matScaled kCK CK_z)).reindex
      (Equiv.refl (Fin m)) finSumFinEquiv = matScaled kCK (padRightZ (n := n) CK_z) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hj : j.1 < n
  · have hj_eq : finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    rw [hj_eq, Matrix.fromCols_apply_inl]
    simp [matScaled_def, padRightZ_def, hj]
  · have hj_lt : j.1 - n < q := Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2
    have hj_eq : finSumFinEquiv.symm j = Sum.inr ⟨j.1 - n, hj_lt⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [Nat.add_sub_cancel' (not_lt.mp hj)])
    rw [hj_eq, Matrix.fromCols_apply_inr]
    simp [matScaled_def, padRightZ_def, hj]

/-- State-space transfer realizations on `Fin (n + q)` for the four closed-loop blocks
`X`, `X * K`, `K * X`, `K * Y`, lifted from `checkClosedLoopZ`. -/
theorem closedLoop_blocks_matScaled {n q m p : ℕ}
    {kM kA kB kC kAK kBK kCK : ℤ} (hkM : kM ≠ 0) (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (hkC : kC ≠ 0) (hkAK : kAK ≠ 0) (hkBK : kBK ≠ 0) (hkCK : kCK ≠ 0)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin n) ℤ) (AK_z : Matrix (Fin q) (Fin q) ℤ)
    (BK_z : Matrix (Fin q) (Fin p) ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ)
    (M_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ)
    (hcl : checkClosedLoopZ kM kA kB kC kAK kBK kCK A_z B_z C_z AK_z BK_z CK_z M_z = true) :
    let G := transferMatrix (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
    let K := transferMatrix (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z)
    let M := matScaled kM M_z
    (1 - G * K)⁻¹ * G =
      transferMatrix M (matScaled kB (padTopZ (q := q) B_z))
        (matScaled kC (padLeftZ (q := q) C_z)) ∧
    (1 - G * K)⁻¹ * G * K =
      transferMatrix M (matScaled kBK (padBotZ (n := n) BK_z))
        (matScaled kC (padLeftZ (q := q) C_z)) ∧
    K * (1 - G * K)⁻¹ * G =
      transferMatrix M (matScaled kB (padTopZ (q := q) B_z))
        (matScaled kCK (padRightZ (n := n) CK_z)) ∧
    K * (1 - G * K)⁻¹ =
      transferMatrix M (matScaled kBK (padBotZ (n := n) BK_z))
        (matScaled kCK (padRightZ (n := n) CK_z)) := by
  intro G K M
  obtain ⟨h11, h12, h21, h22⟩ := closedLoop_blocks_eq_transferMatrix
    (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
    (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z)
  have hA_re := closedLoopA_reindex_eq_matScaled hkM hkA hkB hkC hkAK hkBK hkCK
    A_z B_z C_z AK_z BK_z CK_z M_z hcl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h11, ← transferMatrix_reindex_eq finSumFinEquiv.symm]
    rw [Equiv.symm_symm, hA_re, fromRows_top_reindex, fromCols_left_reindex]
  · rw [h12, ← transferMatrix_reindex_eq finSumFinEquiv.symm]
    rw [Equiv.symm_symm, hA_re, fromRows_bot_reindex, fromCols_left_reindex]
  · rw [h21, ← transferMatrix_reindex_eq finSumFinEquiv.symm]
    rw [Equiv.symm_symm, hA_re, fromRows_top_reindex, fromCols_right_reindex]
  · rw [h22, ← transferMatrix_reindex_eq finSumFinEquiv.symm]
    rw [Equiv.symm_symm, hA_re, fromRows_bot_reindex, fromCols_right_reindex]

/-- Exact rational evaluation of all four closed-loop block `H₂²` norms and total `lqgCost` via
integer Lyapunov controllability Gramians `P₁_z` (for `padTopZ B_z`) and `P₂_z` (for
`padBotZ BK_z`). -/
theorem lqgCost_eq_sum_traces_of_int_lyapunov {n q m p : ℕ}
    {kM kA kB kC kAK kBK kCK kL kS kP₁ kP₂ : ℤ}
    (hkM : 0 < kM) (hkA : kA ≠ 0) (hkB : kB ≠ 0) (hkC : kC ≠ 0)
    (hkAK : kAK ≠ 0) (hkBK : kBK ≠ 0) (hkCK : kCK ≠ 0) (hkP₁ : kP₁ ≠ 0) (hkP₂ : kP₂ ≠ 0)
    (A_z : Matrix (Fin n) (Fin n) ℤ) (B_z : Matrix (Fin n) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin n) ℤ) (AK_z : Matrix (Fin q) (Fin q) ℤ)
    (BK_z : Matrix (Fin q) (Fin p) ℤ) (CK_z : Matrix (Fin m) (Fin q) ℤ)
    (M_z L_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ) (d_z : Fin (n + q) → ℤ)
    (S_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ)
    (P₁_z P₂_z : Matrix (Fin (n + q)) (Fin (n + q)) ℤ)
    (hcl : checkClosedLoopZ kM kA kB kC kAK kBK kCK A_z B_z C_z AK_z BK_z CK_z M_z = true)
    (hcert : checkIntLyapCert kL kS M_z L_z d_z S_z = true)
    (hlyap₁ : checkLyapEqZ kM kB kP₁ M_z (padTopZ (q := q) B_z) P₁_z = true)
    (hlyap₂ : checkLyapEqZ kM kBK kP₂ M_z (padBotZ (n := n) BK_z) P₂_z = true) :
    let G := transferMatrix (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
    let K := transferMatrix (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z)
    IsInternallyStabilizing (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
      (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z) ∧
    h2Norm ((1 - G * K)⁻¹ * G) ^ 2 =
      (intTraceProdZ (padLeftZ (q := q) C_z) P₁_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₁ : ℝ)) ∧
    h2Norm ((1 - G * K)⁻¹ * G * K) ^ 2 =
      (intTraceProdZ (padLeftZ (q := q) C_z) P₂_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₂ : ℝ)) ∧
    h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 =
      (intTraceProdZ (padRightZ (n := n) CK_z) P₁_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₁ : ℝ)) ∧
    h2Norm (K * (1 - G * K)⁻¹) ^ 2 =
      (intTraceProdZ (padRightZ (n := n) CK_z) P₂_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₂ : ℝ)) ∧
    lqgCost G K =
      (intTraceProdZ (padLeftZ (q := q) C_z) P₁_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₁ : ℝ)) +
      (intTraceProdZ (padLeftZ (q := q) C_z) P₂_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₂ : ℝ)) +
      (intTraceProdZ (padRightZ (n := n) CK_z) P₁_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₁ : ℝ)) +
      (intTraceProdZ (padRightZ (n := n) CK_z) P₂_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₂ : ℝ)) := by
  intro G K
  have hM : (matScaled kM M_z).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov hkM M_z L_z d_z S_z hcert
  have hstab : IsInternallyStabilizing (matScaled kA A_z) (matScaled kB B_z) (matScaled kC C_z)
      (matScaled kAK AK_z) (matScaled kBK BK_z) (matScaled kCK CK_z) :=
    isHurwitzStable_closedLoopA_of_int_lyapunov hkM hkA hkB hkC hkAK hkBK hkCK
      A_z B_z C_z AK_z BK_z CK_z M_z L_z d_z S_z hcl hcert
  obtain ⟨h11, h12, h21, h22⟩ := closedLoop_blocks_matScaled hkM.ne' hkA hkB hkC hkAK hkBK hkCK
    A_z B_z C_z AK_z BK_z CK_z M_z hcl
  have hn11 : h2Norm ((1 - G * K)⁻¹ * G) ^ 2 =
      (intTraceProdZ (padLeftZ (q := q) C_z) P₁_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₁ : ℝ)) := by
    rw [h11]
    exact h2Norm_sq_eq_trace_of_int_lyapunov hkM.ne' hkB hkC hkP₁
      M_z (padTopZ (q := q) B_z) (padLeftZ (q := q) C_z) P₁_z hM hlyap₁
  have hn12 : h2Norm ((1 - G * K)⁻¹ * G * K) ^ 2 =
      (intTraceProdZ (padLeftZ (q := q) C_z) P₂_z : ℝ) / ((kC : ℝ) ^ 2 * (kP₂ : ℝ)) := by
    rw [h12]
    exact h2Norm_sq_eq_trace_of_int_lyapunov hkM.ne' hkBK hkC hkP₂
      M_z (padBotZ (n := n) BK_z) (padLeftZ (q := q) C_z) P₂_z hM hlyap₂
  have hn21 : h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 =
      (intTraceProdZ (padRightZ (n := n) CK_z) P₁_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₁ : ℝ)) := by
    rw [h21]
    exact h2Norm_sq_eq_trace_of_int_lyapunov hkM.ne' hkB hkCK hkP₁
      M_z (padTopZ (q := q) B_z) (padRightZ (n := n) CK_z) P₁_z hM hlyap₁
  have hn22 : h2Norm (K * (1 - G * K)⁻¹) ^ 2 =
      (intTraceProdZ (padRightZ (n := n) CK_z) P₂_z : ℝ) / ((kCK : ℝ) ^ 2 * (kP₂ : ℝ)) := by
    rw [h22]
    exact h2Norm_sq_eq_trace_of_int_lyapunov hkM.ne' hkBK hkCK hkP₂
      M_z (padBotZ (n := n) BK_z) (padRightZ (n := n) CK_z) P₂_z hM hlyap₂
  refine ⟨hstab, hn11, hn12, hn21, hn22, ?_⟩
  rw [lqgCost_eq_sum_blocks (isStrictlyProper_transferMatrix _ _ _)
    (isStrictlyProper_transferMatrix _ _ _) (lemma_stability_frequency_forward hstab).2,
    hn11, hn12, hn21, hn22]

end ClosedLoopBlockGramians

/-! ### 2. Exact First-Order Transfer Formulas and Norms -/

section FirstOrderTransfer

/-- Any `1 × 1` matrix `!![-a]` with `0 < a` is Hurwitz-stable. -/
theorem firstOrder_isHurwitzStable {a : ℝ} (ha : 0 < a) :
    (!![-a] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro μ hμ
  have hc : (!![-a] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X + Polynomial.C a := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.charmatrix, sub_eq_add_neg]
  rw [hc, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hμ
  rw [hμ]
  simpa using ha

/-- Rational entry formula for `transferMatrix !![a] !![b] !![c]`. -/
theorem firstOrder_transfer_entry (a b c : ℝ) :
    transferMatrix !![a] !![b] !![c] 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (b * c)) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C a) := by
  rw [transferMatrix_def]
  set P : Matrix (Fin 1) (Fin 1) (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) -
      (!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ (RatFunc ℝ))
  have hP0 : P 0 0 = RatFunc.X - RatFunc.C a := by simp [P, RatFunc.algebraMap_eq_C]
  have hP_ne : P 0 0 ≠ 0 := by
    rw [hP0, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  have hPinv : P⁻¹ 0 0 = (P 0 0)⁻¹ := by
    have hmul : P * Matrix.of (fun _ _ : Fin 1 ↦ (P 0 0)⁻¹) = 1 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      simp [mul_inv_cancel₀ hP_ne]
    rw [Matrix.inv_eq_right_inv hmul]
    rfl
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique]
  simp only [Fin.default_eq_zero, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero]
  change _ * P⁻¹ 0 0 * _ = _
  rw [hPinv, hP0]
  simp only [RatFunc.algebraMap_eq_C, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    map_mul]
  ring

/-- Pointwise evaluation of `transferMatrix !![a] !![b] !![c]` on `s` with `s ≠ a`. -/
theorem evalEntry_firstOrder {a b c : ℝ} {s : ℂ} (hs : s ≠ (a : ℂ)) :
    evalEntry (transferMatrix !![a] !![b] !![c] 0 0) s = ((b * c : ℝ) : ℂ) / (s - (a : ℂ)) := by
  rw [firstOrder_transfer_entry]
  have hden : ((Polynomial.X - Polynomial.C a).map Complex.ofRealHom).eval s ≠ 0 := by
    simpa [sub_eq_zero] using hs
  rw [evalEntry_algebraMap_div hden]
  simp

/-- Exact `H_∞` norm `|b * c| / a` for `transferMatrix !![-a] !![b] !![c]` (`0 < a`). -/
theorem firstOrder_hInfNorm_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    MemRHInf (transferMatrix !![-a] !![b] !![c]) ∧
      hInfNorm (transferMatrix !![-a] !![b] !![c]) = |b * c| / a := by
  have hA : (!![-a] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := firstOrder_isHurwitzStable ha
  have hmem : MemRHInf (transferMatrix !![-a] !![b] !![c]) :=
    (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA).memRHInf
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · change lInfNorm (transferMatrix !![-a] !![b] !![c]) ≤ |b * c| / a
    rw [lInfNorm_def]
    refine ciSup_le fun ω ↦ ?_
    rw [siso_matrixOpNorm_eq_norm, evalTransfer_apply]
    have hne : Complex.I * (ω : ℂ) ≠ ((-a : ℝ) : ℂ) := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_self] at hre
      linarith
    change ‖evalEntry (transferMatrix !![-a] !![b] !![c] 0 0) (Complex.I * (ω : ℂ))‖ ≤ _
    rw [evalEntry_firstOrder hne, norm_div]
    have hnum : ‖((b * c : ℝ) : ℂ)‖ = |b * c| := by simp [Real.norm_eq_abs]
    have hden_ge : a ≤ ‖Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)‖ := by
      have hre : (Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)).re = a := by simp
      calc a = |(Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)).re| := by
              rw [hre, abs_of_pos ha]
        _ ≤ ‖Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    rw [hnum]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hden_ge
  · change |b * c| / a ≤ lInfNorm (transferMatrix !![-a] !![b] !![c])
    have hle := le_lInfNorm_siso_eval_imag hmem.memRLInf 0
    have hne0 : Complex.I * ((0 : ℝ) : ℂ) ≠ ((-a : ℝ) : ℂ) := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    change ‖evalEntry (transferMatrix !![-a] !![b] !![c] 0 0) (Complex.I * (0 : ℝ))‖ ≤ _ at hle
    rw [evalEntry_firstOrder hne0] at hle
    simpa [abs_of_pos ha] using hle

/-- Exact `H₂²` norm `(b * c)^2 / (2 * a)` for `transferMatrix !![-a] !![b] !![c]` (`0 < a`). -/
theorem firstOrder_h2Norm_sq_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    h2Norm (transferMatrix !![-a] !![b] !![c]) ^ 2 = (b * c) ^ 2 / (2 * a) := by
  have hA : (!![-a] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := firstOrder_isHurwitzStable ha
  let P : Matrix (Fin 1) (Fin 1) ℝ := !![b ^ 2 / (2 * a)]
  have hlyap : (!![-a] : Matrix (Fin 1) (Fin 1) ℝ) * P +
      P * (!![-a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = -((!![b] : Matrix (Fin 1) (Fin 1) ℝ) *
      (!![b] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [P, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_unique,
      Fin.default_eq_zero, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [ha.ne']
    ring
  have hgram : Matrix.infiniteControllabilityGramian !![-a] !![b] = P :=
    (hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap).symm
  rw [h2Norm_transferMatrix_sq_eq_trace_gramian hA, hgram]
  simp only [P, Matrix.trace, Matrix.diag_apply, Fintype.sum_unique, Fin.default_eq_zero,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero]
  field_simp [ha.ne']

end FirstOrderTransfer

end Papers.arxiv_2211_16291
