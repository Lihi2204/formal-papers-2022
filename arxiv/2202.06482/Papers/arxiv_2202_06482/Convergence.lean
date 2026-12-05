module

public import Papers.arxiv_2202_06482.Algorithm

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Song, "Splitting numerical
   integration for matrix completion", arXiv:2202.06482 (v1), https://arxiv.org/abs/2202.06482.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Convergence Analysis for Full-Observation Splitting Numerical Integration

Formalizes Subsection 3.3 (`Convergence Analysis`, Theorems 2 and 3, `main.tex` lines 606–647)
of Qianqian Song, *Splitting numerical integration for matrix completion* (`arXiv:2202.06482v1`):

1. **Frobenius-norm orthogonal projection identities**:
   - Left subspace projection: `‖U * W - M‖_F^2 = ‖P_U * M - M‖_F^2 + ‖U * W - P_U * M‖_F^2` for
     column-orthonormal `U`.
   - Right subspace projection: `‖W * Vᵀ - M‖_F^2 = ‖M * P_V - M‖_F^2 + ‖W * Vᵀ - M * P_V‖_F^2` for
     column-orthonormal `V`.
2. **Exact one-step error decomposition (`sniStep_frobenius_error_identity`)**:
   `‖Y_{i-1} - M‖_F^2 = ‖Y_i - M‖_F^2 + ‖Y_{i-1} - M * P_{V_{i-1}}‖_F^2`
   `+ ‖M * P_{V_{i-1}} - Y_i‖_F^2`.
3. **Theorem 2 (`thm:fullobservation`, `eqn:thmfull`)**: monotonic decrease of the Frobenius
   approximation error `‖Y_i - M‖_F ≤ ‖Y_{i-1} - M‖_F` for all `i ≥ 1`, with strict inequality
   `‖Y_i - M‖_F < ‖Y_{i-1} - M‖_F` if and only if `Y_i ≠ Y_{i-1}`.
4. **Theorem 3 (`thm:subspace`, `eqn:subspace`)**: monotonic decrease of subspace projection
   errors:
   - Right subspace error `‖M * P_{V_i} - M‖_F ≤ ‖M * P_{V_{i-1}} - M‖_F` for all `i ≥ 1`
     (strict `<` iff `M * P_{V_i} ≠ M * P_{V_{i-1}}`).
   - Left subspace error `‖P_{U_1} * M - M‖_F ≤ ‖M * P_{V_0} - M‖_F` at step `i = 1`, and
     `‖P_{U_i} * M - M‖_F ≤ ‖P_{U_{i-1}} * M - M‖_F` for all `i ≥ 2` (strict `<` iff
     `P_{U_i} * M ≠ P_{U_{i-1}} * M`).

## Main declarations

- `frobenius_norm_transpose`, `frobenius_norm_sq_sub_colProj_left`,
  `frobenius_norm_sq_sub_colProj_right`.
- `sniStep_frobenius_error_identity`, `sniStep_frobenius_error_le`,
  `sniStep_frobenius_error_lt_iff`.
- `thm_fullobservation_le`, `thm_fullobservation_lt_iff`, `thm_fullobservation_sniIter_le`.
- `thm_subspace_left_step_one`, `thm_subspace_right_le_left`, `thm_subspace_right_le`,
  `thm_subspace_right_lt_iff`, `thm_subspace_left_le`, `thm_subspace_left_lt_iff`.

## Source correspondence

- `main.tex`:
  - Theorem 2:
    `sniStep_frobenius_error_identity`, `thm_fullobservation_le`, `thm_fullobservation_lt_iff`,
    `thm_fullobservation_sniIter_le`.
  - Theorem 3:
    `thm_subspace_left_step_one`, `thm_subspace_right_le`, `thm_subspace_right_lt_iff`,
    `thm_subspace_left_le`, `thm_subspace_left_lt_iff`.

## Formalization Notes

- In `main.tex` (Theorems 2 and 3, lines 611–646), the displayed
  equations write strict inequalities `>` without an explicit non-stationarity assumption
  `Y_i ≠ Y_{i-1}` (even though the accompanying prose states "until convergence"), and the left
  subspace bound `‖U_{i-1} U_{i-1}^T M - M‖_F ≥ ‖U_i U_i^T M - M‖_F` holds for all `i ≥ 2`
  while at `i = 1` the algorithm bounds `‖U_1 U_1^T M - M‖_F ≤ ‖M V_0 V_0^T - M‖_F`. Both
  the unconditional non-strict inequalities and the exact strict-inequality equivalences are
  proved here, with counterexamples to the unguarded forms in `MatrixCompletion.lean`.
-/

public section

namespace Papers.arxiv_2202_06482

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section FrobeniusPythagoras

/-- Transposing a real matrix preserves its Frobenius norm. -/
theorem frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hsq : ‖Aᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    rw [Finset.sum_comm]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pythagorean decomposition for left projection onto `col(U)` (`Uᵀ * U = 1`):
`‖U * W - M‖_F ^ 2 = ‖P_U * M - M‖_F ^ 2 + ‖U * W - P_U * M‖_F ^ 2`. -/
theorem frobenius_norm_sq_sub_colProj_left {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : IsColumnOrthonormal U)
    (W : Matrix r n ℝ) (M : Matrix m n ℝ) :
    ‖U * W - M‖ ^ 2 = ‖colProj U * M - M‖ ^ 2 + ‖U * W - colProj U * M‖ ^ 2 := by
  classical
  have h_decomp : U * W - M = (U * W - colProj U * M) + (colProj U * M - M) := by abel
  have h_orth : ⟪U * W - colProj U * M, colProj U * M - M⟫_ℝ = 0 := by
    have h1 : U * W - colProj U * M = U * (W - Uᵀ * M) := by
      rw [colProj_def, Matrix.mul_sub, Matrix.mul_assoc]
    have h2 : colProj U * M - M = -(colProjOrth U * M) := by
      rw [colProj_def, colProjOrth_def, Matrix.sub_mul, Matrix.one_mul]
      abel
    rw [h1, h2, inner_neg_right, neg_eq_zero,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    have hzero : (W - Uᵀ * M)ᵀ * Uᵀ * (colProjOrth U * M) = 0 := by
      calc
        (W - Uᵀ * M)ᵀ * Uᵀ * (colProjOrth U * M) =
            (W - Uᵀ * M)ᵀ * (Uᵀ * colProjOrth U) * M := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [transpose_mul_colProjOrth hU, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero, Matrix.trace_zero]
  rw [h_decomp, norm_add_sq_real, h_orth]
  ring

/-- Pythagorean decomposition for right projection onto `col(V)` (`Vᵀ * V = 1`):
`‖W * Vᵀ - M‖_F ^ 2 = ‖M * P_V - M‖_F ^ 2 + ‖W * Vᵀ - M * P_V‖_F ^ 2`. -/
theorem frobenius_norm_sq_sub_colProj_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : IsColumnOrthonormal V)
    (W : Matrix m r ℝ) (M : Matrix m n ℝ) :
    ‖W * Vᵀ - M‖ ^ 2 = ‖M * colProj V - M‖ ^ 2 + ‖W * Vᵀ - M * colProj V‖ ^ 2 := by
  have h1 : ‖W * Vᵀ - M‖ = ‖V * Wᵀ - Mᵀ‖ := by
    rw [← frobenius_norm_transpose (W * Vᵀ - M), Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have h2 : ‖M * colProj V - M‖ = ‖colProj V * Mᵀ - Mᵀ‖ := by
    rw [← frobenius_norm_transpose (M * colProj V - M), Matrix.transpose_sub,
      Matrix.transpose_mul, colProj_transpose]
  have h3 : ‖W * Vᵀ - M * colProj V‖ = ‖V * Wᵀ - colProj V * Mᵀ‖ := by
    rw [← frobenius_norm_transpose (W * Vᵀ - M * colProj V), Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, colProj_transpose]
  rw [h1, h2, h3]
  exact frobenius_norm_sq_sub_colProj_left hV Wᵀ Mᵀ

end FrobeniusPythagoras

section FullObservationConvergence

/-- Exact one-step Frobenius error identity for Algorithm 1:
`‖Y - M‖_F ^ 2 = ‖Y_next - M‖_F ^ 2 + ‖Y - M * P_V‖_F ^ 2 + ‖M * P_V - Y_next‖_F ^ 2`. -/
theorem sniStep_frobenius_error_identity {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    let Y := U * S * Vᵀ
    let Y_next := U_next * S_next * V_nextᵀ
    ‖Y - M‖ ^ 2 = ‖Y_next - M‖ ^ 2 + ‖Y - M * colProj V‖ ^ 2 + ‖M * colProj V - Y_next‖ ^ 2 := by
  intro Y Y_next
  have h_stage1 : ‖Y - M‖ ^ 2 = ‖M * colProj V - M‖ ^ 2 + ‖Y - M * colProj V‖ ^ 2 :=
    frobenius_norm_sq_sub_colProj_right hV (U * S) M
  have h_mid : M * colProj V = U_next * (S_one_third * Vᵀ) := by
    calc
      M * colProj V = (M * V) * Vᵀ := by simp only [colProj_def, Matrix.mul_assoc]
      _ = (U_next * S_one_third) * Vᵀ := by rw [hstep.left_factor_mul_eq hV]
      _ = U_next * (S_one_third * Vᵀ) := by simp only [Matrix.mul_assoc]
  have h_stage2 :
      ‖M * colProj V - M‖ ^ 2 = ‖Y_next - M‖ ^ 2 + ‖M * colProj V - Y_next‖ ^ 2 := by
    have hY_next : Y_next = colProj U_next * M := hstep.yNext_eq hV
    rw [h_mid, frobenius_norm_sq_sub_colProj_left hstep.orthonormal_U (S_one_third * Vᵀ) M,
      ← h_mid, ← hY_next]
  rw [h_stage1, h_stage2]
  ring

/-- Single-step non-increase of Frobenius approximation error: `‖Y_next - M‖_F ≤ ‖Y - M‖_F`. -/
theorem sniStep_frobenius_error_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    ‖U_next * S_next * V_nextᵀ - M‖ ≤ ‖U * S * Vᵀ - M‖ := by
  have hid := sniStep_frobenius_error_identity hstep hV
  dsimp only at hid
  have hsq : ‖U_next * S_next * V_nextᵀ - M‖ ^ 2 ≤ ‖U * S * Vᵀ - M‖ ^ 2 := by
    have h1 : 0 ≤ ‖U * S * Vᵀ - M * colProj V‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖M * colProj V - U_next * S_next * V_nextᵀ‖ ^ 2 := sq_nonneg _
    linarith
  nlinarith [norm_nonneg (U_next * S_next * V_nextᵀ - M), norm_nonneg (U * S * Vᵀ - M)]

/-- Strict decrease characterization for a single step of Algorithm 1:
`‖Y_next - M‖_F < ‖Y - M‖_F` if and only if `Y_next ≠ Y`. -/
theorem sniStep_frobenius_error_lt_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsSNIStep M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    ‖U_next * S_next * V_nextᵀ - M‖ < ‖U * S * Vᵀ - M‖ ↔
      U_next * S_next * V_nextᵀ ≠ U * S * Vᵀ := by
  set Y := U * S * Vᵀ
  set Y_next := U_next * S_next * V_nextᵀ
  have hid := sniStep_frobenius_error_identity hstep hV
  dsimp only at hid
  have hle : ‖Y_next - M‖ ≤ ‖Y - M‖ := sniStep_frobenius_error_le hstep hV
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_contra hnotlt
    have heq_norm : ‖Y_next - M‖ = ‖Y - M‖ := le_antisymm hle (not_lt.mp hnotlt)
    have hsq_eq : ‖Y_next - M‖ ^ 2 = ‖Y - M‖ ^ 2 := congrArg (· ^ 2) heq_norm
    have h1 : 0 ≤ ‖Y - M * colProj V‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖M * colProj V - Y_next‖ ^ 2 := sq_nonneg _
    have hz1 : ‖Y - M * colProj V‖ ^ 2 = 0 := by linarith
    have hz2 : ‖M * colProj V - Y_next‖ ^ 2 = 0 := by linarith
    have he1 : Y = M * colProj V :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz1))
    have he2 : M * colProj V = Y_next :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz2))
    exact hne (he1.trans he2).symm

/-- Theorem 2 (`thm:fullobservation`, `eqn:thmfull`): for any sequence generated by Algorithm 1,
the Frobenius approximation error `‖Y_i - M‖_F` decreases monotonically (`‖Y_i - M‖_F ≤
‖Y_{i-1} - M‖_F` for all `i ≥ 1`). -/
theorem thm_fullobservation_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 1 ≤ i) :
    ‖U i * S i * (V i)ᵀ - M‖ ≤ ‖U (i - 1) * S (i - 1) * (V (i - 1))ᵀ - M‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  obtain ⟨_, hstep⟩ := hseq.step k
  exact sniStep_frobenius_error_le hstep (hseq.orthonormal_V k)

/-- Theorem 2 (`thm:fullobservation`, strict decrease until convergence): for any sequence
generated by Algorithm 1 and any `i ≥ 1`, `‖Y_i - M‖_F < ‖Y_{i-1} - M‖_F` if and only if
`Y_i ≠ Y_{i-1}`. -/
theorem thm_fullobservation_lt_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 1 ≤ i) :
    ‖U i * S i * (V i)ᵀ - M‖ < ‖U (i - 1) * S (i - 1) * (V (i - 1))ᵀ - M‖ ↔
      U i * S i * (V i)ᵀ ≠ U (i - 1) * S (i - 1) * (V (i - 1))ᵀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  obtain ⟨_, hstep⟩ := hseq.step k
  exact sniStep_frobenius_error_lt_iff hstep (hseq.orthonormal_V k)

/-- Specialization of Theorem 2 to the explicit Householder trajectory `sniIter`. -/
theorem thm_fullobservation_sniIter_le {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : IsColumnOrthonormal U₀) (hV₀ : IsColumnOrthonormal V₀)
    {i : ℕ} (hi : 1 ≤ i) :
    ‖sniY hr_m hr_n M U₀ S₀ V₀ i - M‖ ≤ ‖sniY hr_m hr_n M U₀ S₀ V₀ (i - 1) - M‖ := by
  rw [sniY_eq, sniY_eq]
  exact thm_fullobservation_le (sniIter_isSNISequence hr_m hr_n M S₀ hU₀ hV₀) hi

end FullObservationConvergence

section SubspaceConvergence

/-- Step-1 left subspace bound: `‖P_{U_1} * M - M‖_F ≤ ‖M * P_{V_0} - M‖_F`, with strict
inequality if and only if `P_{U_1} * M ≠ M * P_{V_0}`. -/
theorem thm_subspace_left_step_one {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) :
    ‖colProj (U 1) * M - M‖ ≤ ‖M * colProj (V 0) - M‖ ∧
      (‖colProj (U 1) * M - M‖ < ‖M * colProj (V 0) - M‖ ↔
        colProj (U 1) * M ≠ M * colProj (V 0)) := by
  obtain ⟨S₁₃, hstep⟩ := hseq.step 0
  have h_mid : M * colProj (V 0) = U 1 * (S₁₃ * (V 0)ᵀ) := by
    calc
      M * colProj (V 0) = (M * V 0) * (V 0)ᵀ := by simp only [colProj_def, Matrix.mul_assoc]
      _ = (U 1 * S₁₃) * (V 0)ᵀ := by rw [hstep.left_factor_mul_eq (hseq.orthonormal_V 0)]
      _ = U 1 * (S₁₃ * (V 0)ᵀ) := by simp only [Matrix.mul_assoc]
  have hpyth :
      ‖M * colProj (V 0) - M‖ ^ 2 =
        ‖colProj (U 1) * M - M‖ ^ 2 + ‖M * colProj (V 0) - colProj (U 1) * M‖ ^ 2 := by
    rw [h_mid, frobenius_norm_sq_sub_colProj_left hstep.orthonormal_U (S₁₃ * (V 0)ᵀ) M, ← h_mid]
  have hle : ‖colProj (U 1) * M - M‖ ≤ ‖M * colProj (V 0) - M‖ := by
    have hsq : ‖colProj (U 1) * M - M‖ ^ 2 ≤ ‖M * colProj (V 0) - M‖ ^ 2 := by
      have h0 : 0 ≤ ‖M * colProj (V 0) - colProj (U 1) * M‖ ^ 2 := sq_nonneg _
      linarith
    nlinarith [norm_nonneg (colProj (U 1) * M - M), norm_nonneg (M * colProj (V 0) - M)]
  refine ⟨hle, ⟨fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, fun hne ↦ ?_⟩⟩
  by_contra hnotlt
  have heq_norm : ‖colProj (U 1) * M - M‖ = ‖M * colProj (V 0) - M‖ :=
    le_antisymm hle (not_lt.mp hnotlt)
  have hsq_eq : ‖colProj (U 1) * M - M‖ ^ 2 = ‖M * colProj (V 0) - M‖ ^ 2 :=
    congrArg (· ^ 2) heq_norm
  have hz : ‖M * colProj (V 0) - colProj (U 1) * M‖ ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- Interlacing inequality `‖M * P_{V_{k+1}} - M‖_F ≤ ‖P_{U_{k+1}} * M - M‖_F` for every
`k : ℕ`, with strict inequality iff `M * P_{V_{k+1}} ≠ P_{U_{k+1}} * M`. -/
theorem thm_subspace_right_le_left {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) (k : ℕ) :
    ‖M * colProj (V (k + 1)) - M‖ ≤ ‖colProj (U (k + 1)) * M - M‖ ∧
      (‖M * colProj (V (k + 1)) - M‖ < ‖colProj (U (k + 1)) * M - M‖ ↔
        M * colProj (V (k + 1)) ≠ colProj (U (k + 1)) * M) := by
  obtain ⟨_, hstep⟩ := hseq.step k
  have hY : colProj (U (k + 1)) * M = (U (k + 1) * S (k + 1)) * (V (k + 1))ᵀ :=
    (hstep.yNext_eq (hseq.orthonormal_V k)).symm
  have hpyth :
      ‖colProj (U (k + 1)) * M - M‖ ^ 2 =
        ‖M * colProj (V (k + 1)) - M‖ ^ 2 +
          ‖colProj (U (k + 1)) * M - M * colProj (V (k + 1))‖ ^ 2 := by
    rw [hY, frobenius_norm_sq_sub_colProj_right hstep.orthonormal_V
      (U (k + 1) * S (k + 1)) M, ← hY]
  have hle : ‖M * colProj (V (k + 1)) - M‖ ≤ ‖colProj (U (k + 1)) * M - M‖ := by
    have hsq : ‖M * colProj (V (k + 1)) - M‖ ^ 2 ≤ ‖colProj (U (k + 1)) * M - M‖ ^ 2 := by
      have h0 : 0 ≤ ‖colProj (U (k + 1)) * M - M * colProj (V (k + 1))‖ ^ 2 := sq_nonneg _
      linarith
    nlinarith [norm_nonneg (M * colProj (V (k + 1)) - M),
      norm_nonneg (colProj (U (k + 1)) * M - M)]
  refine ⟨hle, ⟨fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, fun hne ↦ ?_⟩⟩
  by_contra hnotlt
  have heq_norm : ‖M * colProj (V (k + 1)) - M‖ = ‖colProj (U (k + 1)) * M - M‖ :=
    le_antisymm hle (not_lt.mp hnotlt)
  have hsq_eq : ‖M * colProj (V (k + 1)) - M‖ ^ 2 = ‖colProj (U (k + 1)) * M - M‖ ^ 2 :=
    congrArg (· ^ 2) heq_norm
  have hz : ‖colProj (U (k + 1)) * M - M * colProj (V (k + 1))‖ ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- Interlacing inequality `‖P_{U_{k+1}} * M - M‖_F ≤ ‖M * P_{V_k} - M‖_F` for every `k : ℕ`,
with strict inequality iff `P_{U_{k+1}} * M ≠ M * P_{V_k}`. -/
theorem thm_subspace_left_le_right {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) (k : ℕ) :
    ‖colProj (U (k + 1)) * M - M‖ ≤ ‖M * colProj (V k) - M‖ ∧
      (‖colProj (U (k + 1)) * M - M‖ < ‖M * colProj (V k) - M‖ ↔
        colProj (U (k + 1)) * M ≠ M * colProj (V k)) := by
  obtain ⟨S₁₃, hstep⟩ := hseq.step k
  have h_mid : M * colProj (V k) = U (k + 1) * (S₁₃ * (V k)ᵀ) := by
    calc
      M * colProj (V k) = (M * V k) * (V k)ᵀ := by simp only [colProj_def, Matrix.mul_assoc]
      _ = (U (k + 1) * S₁₃) * (V k)ᵀ := by rw [hstep.left_factor_mul_eq (hseq.orthonormal_V k)]
      _ = U (k + 1) * (S₁₃ * (V k)ᵀ) := by simp only [Matrix.mul_assoc]
  have hpyth :
      ‖M * colProj (V k) - M‖ ^ 2 =
        ‖colProj (U (k + 1)) * M - M‖ ^ 2 +
          ‖M * colProj (V k) - colProj (U (k + 1)) * M‖ ^ 2 := by
    rw [h_mid, frobenius_norm_sq_sub_colProj_left hstep.orthonormal_U (S₁₃ * (V k)ᵀ) M, ← h_mid]
  have hle : ‖colProj (U (k + 1)) * M - M‖ ≤ ‖M * colProj (V k) - M‖ := by
    have hsq : ‖colProj (U (k + 1)) * M - M‖ ^ 2 ≤ ‖M * colProj (V k) - M‖ ^ 2 := by
      have h0 : 0 ≤ ‖M * colProj (V k) - colProj (U (k + 1)) * M‖ ^ 2 := sq_nonneg _
      linarith
    nlinarith [norm_nonneg (colProj (U (k + 1)) * M - M), norm_nonneg (M * colProj (V k) - M)]
  refine ⟨hle, ⟨fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt, fun hne ↦ ?_⟩⟩
  by_contra hnotlt
  have heq_norm : ‖colProj (U (k + 1)) * M - M‖ = ‖M * colProj (V k) - M‖ :=
    le_antisymm hle (not_lt.mp hnotlt)
  have hsq_eq : ‖colProj (U (k + 1)) * M - M‖ ^ 2 = ‖M * colProj (V k) - M‖ ^ 2 :=
    congrArg (· ^ 2) heq_norm
  have hz : ‖M * colProj (V k) - colProj (U (k + 1)) * M‖ ^ 2 = 0 := by linarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- Theorem 3 (`thm:subspace`, right subspace monotonicity): for all `i ≥ 1`,
`‖M * V_i * V_iᵀ - M‖_F ≤ ‖M * V_{i-1} * V_{i-1}ᵀ - M‖_F`. -/
theorem thm_subspace_right_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 1 ≤ i) :
    ‖M * colProj (V i) - M‖ ≤ ‖M * colProj (V (i - 1)) - M‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  exact (thm_subspace_right_le_left hseq k).1.trans (thm_subspace_left_le_right hseq k).1

/-- Theorem 3 (`thm:subspace`, right subspace strict decrease until convergence): for all `i ≥ 1`,
`‖M * V_i * V_iᵀ - M‖_F < ‖M * V_{i-1} * V_{i-1}ᵀ - M‖_F` if and only if
`M * V_i * V_iᵀ ≠ M * V_{i-1} * V_{i-1}ᵀ`. -/
theorem thm_subspace_right_lt_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 1 ≤ i) :
    ‖M * colProj (V i) - M‖ < ‖M * colProj (V (i - 1)) - M‖ ↔
      M * colProj (V i) ≠ M * colProj (V (i - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  obtain ⟨hle1, hlt1⟩ := thm_subspace_right_le_left hseq k
  obtain ⟨hle2, hlt2⟩ := thm_subspace_left_le_right hseq k
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_cases h1 : M * colProj (V (k + 1)) = colProj (U (k + 1)) * M
    · have h2 : colProj (U (k + 1)) * M ≠ M * colProj (V k) := fun h ↦ hne (h1.trans h)
      exact lt_of_le_of_lt hle1 (hlt2.mpr h2)
    · exact lt_of_lt_of_le (hlt1.mpr h1) hle2

/-- Theorem 3 (`thm:subspace`, left subspace monotonicity): for all `i ≥ 2`,
`‖U_i * U_iᵀ * M - M‖_F ≤ ‖U_{i-1} * U_{i-1}ᵀ * M - M‖_F`. -/
theorem thm_subspace_left_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 2 ≤ i) :
    ‖colProj (U i) * M - M‖ ≤ ‖colProj (U (i - 1)) * M - M‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  exact (thm_subspace_left_le_right hseq (k + 1)).1.trans (thm_subspace_right_le_left hseq k).1

/-- Theorem 3 (`thm:subspace`, left subspace strict decrease until convergence): for all `i ≥ 2`,
`‖U_i * U_iᵀ * M - M‖_F < ‖U_{i-1} * U_{i-1}ᵀ * M - M‖_F` if and only if
`U_i * U_iᵀ * M ≠ U_{i-1} * U_{i-1}ᵀ * M`. -/
theorem thm_subspace_left_lt_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsSNISequence M U S V) {i : ℕ} (hi : 2 ≤ i) :
    ‖colProj (U i) * M - M‖ < ‖colProj (U (i - 1)) * M - M‖ ↔
      colProj (U i) * M ≠ colProj (U (i - 1)) * M := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨hle1, hlt1⟩ := thm_subspace_left_le_right hseq (k + 1)
  obtain ⟨hle2, hlt2⟩ := thm_subspace_right_le_left hseq k
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_cases h1 : colProj (U (k + 2)) * M = M * colProj (V (k + 1))
    · have h2 : M * colProj (V (k + 1)) ≠ colProj (U (k + 1)) * M := fun h ↦ hne (h1.trans h)
      exact lt_of_le_of_lt hle1 (hlt2.mpr h2)
    · exact lt_of_lt_of_le (hlt1.mpr h1) hle2

end SubspaceConvergence

end Papers.arxiv_2202_06482
