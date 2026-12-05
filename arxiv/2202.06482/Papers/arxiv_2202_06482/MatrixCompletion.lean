module

public import Papers.arxiv_2202_06482.Convergence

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
# Low-Rank Matrix Completion via Splitting Numerical Integration

Formalizes Subsection 3.4 (`Application in low-rank matrix completion`, Theorem 4, `main.tex`
lines 733–767) of Qianqian Song, *Splitting numerical integration for matrix completion*
(`arXiv:2202.06482v1`), together with concrete matrix counterexamples documenting the source
discrepancies recorded in `README.md#formalization-notes`:

1. **Observation mask projectors (`obsProj`, `obsProjCompl`)**: orthogonal entrywise projections
   onto an index set `Ω ⊆ m × n` and its complement, satisfying the Frobenius Pythagorean
   decomposition `‖X‖_F^2 = ‖P_Ω(X)‖_F^2 + ‖P_{Ω^c}(X)‖_F^2`.
2. **Matrix completion objective (`completionObj`)**: `f_1(Y) = (1 / 2) * ‖P_Ω(M) - P_Ω(Y)‖_F^2`
   (`eqn:object2`) with negative Euclidean gradient `Adot = -∇f_1(Y) = P_Ω(M) - P_Ω(Y)`.
3. **Reduction to full-observation splitting (`isCompletionSNIStep_iff_isSNIStep`)**: proves
   that `P_Ω(M) - P_Ω(Y) = M̃ - Y` for the completed matrix `M̃ = P_Ω(M) + P_{Ω^c}(Y)`, so
   one step of Algorithm 1 on `f_1` coincides with one full-observation step on `M̃`.
4. **Theorem 4 (`thm:convergence`, `eqn:thmpartial7`)**: proves monotonic decrease
   `f_1(Y_i) ≤ f_1(Y_{i-1})` for all `i ≥ 1` and the exact strict-decrease equivalence
   `f_1(Y_i) < f_1(Y_{i-1}) ↔ Y_i ≠ Y_{i-1}`.
5. **Source discrepancy counterexamples**: concrete `2 × 2` rank-`1` examples verifying why
   (a) the descent sign `Adot = -∇f(Y)` is necessary, (b) strict inequality `<` requires
   `Y_i ≠ Y_{i-1}`, and (c) left-subspace monotonicity holds for `i ≥ 2` rather than `i = 1`.

## Main declarations

- `obsProj`, `obsProjCompl`, `obsProj_add_obsProjCompl`,
  `frobenius_norm_sq_obsProj_add_obsProjCompl`, `completionObj`.
- `IsCompletionSNIStep`, `IsCompletionSNISequence`, `isCompletionSNIStep_iff_isSNIStep`,
  `completionSNIStep`, `completionSNIIter`, `completionSNIY`.
- `completionStep_obj_identity`, `thm_convergence_le`, `thm_convergence_lt_iff`,
  `thm_convergence_completionSNIIter_le`.
- `counterexample_positive_grad_sign`, `counterexample_stationary_point`,
  `counterexample_subspace_left_step_one`.

## Source correspondence

- `main.tex`:
  - : `obsProj`, `completionObj`.
  - Theorem 4:
    `isCompletionSNIStep_iff_isSNIStep`, `completionStep_obj_identity`, `thm_convergence_le`,
    `thm_convergence_lt_iff`, `thm_convergence_completionSNIIter_le`.

## Formalization Notes

- See `README.md#formalization-notes` and `counterexample_positive_grad_sign`,
  `counterexample_stationary_point`, and `counterexample_subspace_left_step_one` below.
-/

public section

namespace Papers.arxiv_2202_06482

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section ObservationProjection

/-- Entrywise observation projection `P_Ω : ℝ^{m × n} →ₗ[ℝ] ℝ^{m × n}` retaining entries in `Ω`
and zeroing entries outside `Ω`. -/
@[expose] def obsProj {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun X := Matrix.of fun i j ↦ if (i, j) ∈ Ω then X i j else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
theorem obsProj_apply {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix m n ℝ) (i : m) (j : n) :
    obsProj Ω X i j = if (i, j) ∈ Ω then X i j else 0 := rfl

/-- Complementary entrywise projection `P_{Ω^c}` retaining entries outside `Ω`. -/
@[expose] def obsProjCompl {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] :
    Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun X := Matrix.of fun i j ↦ if (i, j) ∈ Ω then 0 else X i j
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
theorem obsProjCompl_apply {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix m n ℝ) (i : m) (j : n) :
    obsProjCompl Ω X i j = if (i, j) ∈ Ω then 0 else X i j := rfl

/-- Orthogonal decomposition `P_Ω(X) + P_{Ω^c}(X) = X`. -/
@[simp]
theorem obsProj_add_obsProjCompl {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix m n ℝ) :
    obsProj Ω X + obsProjCompl Ω X = X := by
  ext i j
  simp only [Matrix.add_apply, obsProj_apply, obsProjCompl_apply]
  split_ifs <;> ring

/-- `P_Ω(X)` and `P_{Ω^c}(Y)` are Frobenius-orthogonal for all `X, Y`. -/
theorem frobenius_inner_obsProj_obsProjCompl {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (X Y : Matrix m n ℝ) :
    ⟪obsProj Ω X, obsProjCompl Ω Y⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp only [obsProj_apply, obsProjCompl_apply]
  split_ifs <;> ring

/-- Pythagorean identity `‖X‖_F ^ 2 = ‖P_Ω(X)‖_F ^ 2 + ‖P_{Ω^c}(X)‖_F ^ 2`. -/
theorem frobenius_norm_sq_obsProj_add_obsProjCompl {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = ‖obsProj Ω X‖ ^ 2 + ‖obsProjCompl Ω X‖ ^ 2 := by
  have h1 : X = obsProj Ω X + obsProjCompl Ω X := (obsProj_add_obsProjCompl Ω X).symm
  conv_lhs => rw [h1]
  rw [norm_add_sq_real, frobenius_inner_obsProj_obsProjCompl]
  ring

/-- Matrix completion objective `f_1(Y) = (1 / 2) * ‖P_Ω(M) - P_Ω(Y)‖_F ^ 2` (`eqn:object2`). -/
@[expose] noncomputable def completionObj {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (M Y : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖obsProj Ω M - obsProj Ω Y‖ ^ 2

theorem completionObj_def {m n : Type*} [Fintype m] [Fintype n]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (M Y : Matrix m n ℝ) :
    completionObj Ω M Y = (1 / 2 : ℝ) * ‖obsProj Ω M - obsProj Ω Y‖ ^ 2 := rfl

end ObservationProjection

section MatrixCompletionConvergence

/-- Predicate expressing one valid QR step of Algorithm 1 for the matrix completion objective
`f_1(Y) = (1 / 2) * ‖P_Ω(M) - P_Ω(Y)‖_F ^ 2`, where `Adot = -∇f_1(Y) = P_Ω(M) - P_Ω(Y)`. -/
structure IsCompletionSNIStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (M : Matrix m n ℝ)
    (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (U_next : Matrix m r ℝ) (S_one_third : Matrix r r ℝ)
    (V_next : Matrix n r ℝ) (S_next : Matrix r r ℝ) : Prop where
  /-- Left factor `U_next` has orthonormal columns. -/
  orthonormal_U : IsColumnOrthonormal U_next
  /-- First thin QR factorization with `Adot = P_Ω(M) - P_Ω(U * S * Vᵀ)`. -/
  qr_left :
    U_next * S_one_third =
      U * S + (obsProj Ω M - obsProj Ω (U * S * Vᵀ)) * V
  /-- Right factor `V_next` has orthonormal columns. -/
  orthonormal_V : IsColumnOrthonormal V_next
  /-- Second thin QR factorization with `Adot = P_Ω(M) - P_Ω(U * S * Vᵀ)`. -/
  qr_right :
    V_next * S_nextᵀ =
      V * (S_one_third - U_nextᵀ * ((obsProj Ω M - obsProj Ω (U * S * Vᵀ)) * V))ᵀ +
        (obsProj Ω M - obsProj Ω (U * S * Vᵀ))ᵀ * U_next

/-- Key algebraic identity: `P_Ω(M) - P_Ω(Y) = (P_Ω(M) + P_{Ω^c}(Y)) - Y`. -/
theorem obsProj_sub_eq_imputed_sub {m n : Type*}
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (M Y : Matrix m n ℝ) :
    obsProj Ω M - obsProj Ω Y = (obsProj Ω M + obsProjCompl Ω Y) - Y := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, obsProj_apply, obsProjCompl_apply]
  split_ifs <;> ring

/-- One step of Algorithm 1 on the partially observed objective `f_1` is identical to one
full-observation step on the imputed matrix `M̃ = P_Ω(M) + P_{Ω^c}(Y)`. -/
theorem isCompletionSNIStep_iff_isSNIStep {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (M : Matrix m n ℝ) (U : Matrix m r ℝ) (S : Matrix r r ℝ) (V : Matrix n r ℝ)
    (U_next : Matrix m r ℝ) (S_one_third : Matrix r r ℝ)
    (V_next : Matrix n r ℝ) (S_next : Matrix r r ℝ) :
    IsCompletionSNIStep Ω M U S V U_next S_one_third V_next S_next ↔
      IsSNIStep (obsProj Ω M + obsProjCompl Ω (U * S * Vᵀ))
        U S V U_next S_one_third V_next S_next := by
  have hgrad := obsProj_sub_eq_imputed_sub Ω M (U * S * Vᵀ)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [hgrad] at h2 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← hgrad] at h2 h4
    exact ⟨h1, h2, h3, h4⟩

/-- Exact one-step objective identity for matrix completion:
`f_1(Y) = f_1(Y_next) + (1 / 2) * ‖P_{Ω^c}(Y_next - Y)‖_F ^ 2 + (1 / 2) * ‖Y - M̃ * P_V‖_F ^ 2
+ (1 / 2) * ‖M̃ * P_V - Y_next‖_F ^ 2`, where `M̃ = P_Ω(M) + P_{Ω^c}(Y)`. -/
theorem completionStep_obj_identity {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    {M : Matrix m n ℝ} {U : Matrix m r ℝ} {S : Matrix r r ℝ} {V : Matrix n r ℝ}
    {U_next : Matrix m r ℝ} {S_one_third : Matrix r r ℝ}
    {V_next : Matrix n r ℝ} {S_next : Matrix r r ℝ}
    (hstep : IsCompletionSNIStep Ω M U S V U_next S_one_third V_next S_next)
    (hV : IsColumnOrthonormal V) :
    let Y := U * S * Vᵀ
    let Y_next := U_next * S_next * V_nextᵀ
    let M_tilde := obsProj Ω M + obsProjCompl Ω Y
    completionObj Ω M Y =
      completionObj Ω M Y_next +
        (1 / 2 : ℝ) * ‖obsProjCompl Ω (Y_next - Y)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖Y - M_tilde * colProj V‖ ^ 2 +
        (1 / 2 : ℝ) * ‖M_tilde * colProj V - Y_next‖ ^ 2 := by
  intro Y Y_next M_tilde
  have hstep' : IsSNIStep M_tilde U S V U_next S_one_third V_next S_next :=
    (isCompletionSNIStep_iff_isSNIStep Ω M U S V U_next S_one_third V_next S_next).mp hstep
  have hid := sniStep_frobenius_error_identity hstep' hV
  dsimp only at hid
  have h_lhs : ‖Y - M_tilde‖ ^ 2 = ‖obsProj Ω M - obsProj Ω Y‖ ^ 2 := by
    have h1 : Y - M_tilde = -(obsProj Ω M - obsProj Ω Y) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, obsProj_apply,
        obsProjCompl_apply, M_tilde]
      split_ifs <;> ring
    rw [h1, norm_neg]
  have h_rhs :
      ‖Y_next - M_tilde‖ ^ 2 =
        ‖obsProj Ω M - obsProj Ω Y_next‖ ^ 2 + ‖obsProjCompl Ω (Y_next - Y)‖ ^ 2 := by
    have hsplit : Y_next - M_tilde =
        obsProj Ω (Y_next - M) + obsProjCompl Ω (Y_next - Y) := by
      dsimp only [M_tilde]
      rw [map_sub, map_sub]
      have hY_next : Y_next = obsProj Ω Y_next + obsProjCompl Ω Y_next :=
        (obsProj_add_obsProjCompl Ω Y_next).symm
      conv_lhs => rw [hY_next]
      abel
    have h_orth :
        ⟪obsProj Ω (Y_next - M), obsProjCompl Ω (Y_next - Y)⟫_ℝ = 0 :=
      frobenius_inner_obsProj_obsProjCompl Ω (Y_next - M) (Y_next - Y)
    have h_obs : ‖obsProj Ω (Y_next - M)‖ ^ 2 = ‖obsProj Ω M - obsProj Ω Y_next‖ ^ 2 := by
      have h1 : obsProj Ω (Y_next - M) = -(obsProj Ω M - obsProj Ω Y_next) := by
        rw [map_sub]
        abel
      rw [h1, norm_neg]
    rw [hsplit, norm_add_sq_real, h_orth, h_obs]
    ring
  rw [completionObj_def, completionObj_def]
  linarith

/-- A sequence `(U_i, S_i, V_i)` generated by Algorithm 1 for the matrix completion objective
`f_1` under observation index set `Ω`. -/
structure IsCompletionSNISequence {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] (M : Matrix m n ℝ)
    (U : ℕ → Matrix m r ℝ) (S : ℕ → Matrix r r ℝ) (V : ℕ → Matrix n r ℝ) : Prop where
  /-- Initial left factor `U 0` has orthonormal columns. -/
  orthonormal_U₀ : IsColumnOrthonormal (U 0)
  /-- Initial right factor `V 0` has orthonormal columns. -/
  orthonormal_V₀ : IsColumnOrthonormal (V 0)
  /-- Each transition `i ↦ i + 1` is a valid matrix-completion Algorithm 1 step. -/
  step : ∀ i : ℕ, ∃ S_one_third : Matrix r r ℝ,
    IsCompletionSNIStep Ω M (U i) (S i) (V i) (U (i + 1)) S_one_third (V (i + 1)) (S (i + 1))

theorem IsCompletionSNISequence.orthonormal_V {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    {M : Matrix m n ℝ} {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsCompletionSNISequence Ω M U S V) (i : ℕ) : IsColumnOrthonormal (V i) := by
  cases i with
  | zero => exact hseq.orthonormal_V₀
  | succ k =>
    obtain ⟨_, hk⟩ := hseq.step k
    exact hk.orthonormal_V

/-- Theorem 4 (`thm:convergence`, `eqn:thmpartial7`): under any observation set `Ω`, splitting
numerical integration monotonically decreases the matrix completion objective:
`f_1(Y_i) ≤ f_1(Y_{i-1})` for all `i ≥ 1`. -/
theorem thm_convergence_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsCompletionSNISequence Ω M U S V) {i : ℕ} (hi : 1 ≤ i) :
    completionObj Ω M (U i * S i * (V i)ᵀ) ≤
      completionObj Ω M (U (i - 1) * S (i - 1) * (V (i - 1))ᵀ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  simp only [Nat.succ_sub_one]
  obtain ⟨_, hstep⟩ := hseq.step k
  have hid := completionStep_obj_identity Ω hstep (hseq.orthonormal_V Ω k)
  dsimp only at hid
  have h1 : 0 ≤ ‖obsProjCompl Ω
      (U (k + 1) * S (k + 1) * (V (k + 1))ᵀ - U k * S k * (V k)ᵀ)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖U k * S k * (V k)ᵀ -
      (obsProj Ω M + obsProjCompl Ω (U k * S k * (V k)ᵀ)) * colProj (V k)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖(obsProj Ω M + obsProjCompl Ω (U k * S k * (V k)ᵀ)) * colProj (V k) -
      U (k + 1) * S (k + 1) * (V (k + 1))ᵀ‖ ^ 2 := sq_nonneg _
  linarith

/-- Theorem 4 (`thm:convergence`, strict decrease until convergence): under any observation set
`Ω` and for any `i ≥ 1`, `f_1(Y_i) < f_1(Y_{i-1})` if and only if `Y_i ≠ Y_{i-1}`. -/
theorem thm_convergence_lt_iff {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] {M : Matrix m n ℝ}
    {U : ℕ → Matrix m r ℝ} {S : ℕ → Matrix r r ℝ} {V : ℕ → Matrix n r ℝ}
    (hseq : IsCompletionSNISequence Ω M U S V) {i : ℕ} (hi : 1 ≤ i) :
    completionObj Ω M (U i * S i * (V i)ᵀ) <
      completionObj Ω M (U (i - 1) * S (i - 1) * (V (i - 1))ᵀ) ↔
      U i * S i * (V i)ᵀ ≠ U (i - 1) * S (i - 1) * (V (i - 1))ᵀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
  simp only [Nat.succ_sub_one]
  obtain ⟨_, hstep⟩ := hseq.step k
  set Y := U k * S k * (V k)ᵀ
  set Y_next := U (k + 1) * S (k + 1) * (V (k + 1))ᵀ
  set M_tilde := obsProj Ω M + obsProjCompl Ω Y
  have hid := completionStep_obj_identity Ω hstep (hseq.orthonormal_V Ω k)
  dsimp only at hid
  have hle : completionObj Ω M Y_next ≤ completionObj Ω M Y :=
    thm_convergence_le Ω hseq (Nat.succ_pos k)
  constructor
  · intro hlt heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_contra hnotlt
    have heq_obj : completionObj Ω M Y_next = completionObj Ω M Y :=
      le_antisymm hle (not_lt.mp hnotlt)
    have h1 : 0 ≤ ‖obsProjCompl Ω (Y_next - Y)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖Y - M_tilde * colProj (V k)‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖M_tilde * colProj (V k) - Y_next‖ ^ 2 := sq_nonneg _
    have hz2 : ‖Y - M_tilde * colProj (V k)‖ ^ 2 = 0 := by linarith
    have hz3 : ‖M_tilde * colProj (V k) - Y_next‖ ^ 2 = 0 := by linarith
    have he1 : Y = M_tilde * colProj (V k) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz2))
    have he2 : M_tilde * colProj (V k) = Y_next :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz3))
    exact hne (he1.trans he2).symm

end MatrixCompletionConvergence

section ExplicitCompletionSNI

/-- Explicit single-step update of Algorithm 1 for matrix completion on `Matrix (Fin m) (Fin n) ℝ`
(`r ≤ m`, `r ≤ n`) using thin Householder QR factorizations. -/
noncomputable def completionSNIStep {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (M : Matrix (Fin m) (Fin n) ℝ)
    (state : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  sniStep hr_m hr_n (obsProj Ω M + obsProjCompl Ω (state.1 * state.2.1 * state.2.2ᵀ)) state

/-- Multi-step matrix-completion trajectory `(U_i, S_i, V_i)` generated by `completionSNIStep`.
-/
noncomputable def completionSNIIter {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ
  | 0 => (U₀, S₀, V₀)
  | i + 1 => completionSNIStep hr_m hr_n Ω M (completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ i)

/-- Low-rank matrix iterate `Y_i = U_i * S_i * V_iᵀ` for `completionSNIIter`. -/
noncomputable def completionSNIY {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (M : Matrix (Fin m) (Fin n) ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) (i : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  let st := completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ i
  st.1 * st.2.1 * st.2.2ᵀ

/-- Specialization of Theorem 4 to the explicit Householder matrix-completion trajectory
`completionSNIIter`. -/
theorem thm_convergence_completionSNIIter_le {m n r : ℕ} (hr_m : r ≤ m) (hr_n : r ≤ n)
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)] (M : Matrix (Fin m) (Fin n) ℝ)
    {U₀ : Matrix (Fin m) (Fin r) ℝ} (S₀ : Matrix (Fin r) (Fin r) ℝ)
    {V₀ : Matrix (Fin n) (Fin r) ℝ}
    (hU₀ : IsColumnOrthonormal U₀) (hV₀ : IsColumnOrthonormal V₀)
    {i : ℕ} (hi : 1 ≤ i) :
    completionObj Ω M (completionSNIY hr_m hr_n Ω M U₀ S₀ V₀ i) ≤
      completionObj Ω M (completionSNIY hr_m hr_n Ω M U₀ S₀ V₀ (i - 1)) := by
  have hseq : IsCompletionSNISequence Ω M
      (fun k ↦ (completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ k).1)
      (fun k ↦ (completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ k).2.1)
      (fun k ↦ (completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ k).2.2) := by
    refine ⟨hU₀, hV₀, fun k ↦ ?_⟩
    set st := completionSNIIter hr_m hr_n Ω M U₀ S₀ V₀ k
    obtain ⟨hstep, _, _⟩ :=
      sniStep_isSNIStep hr_m hr_n (obsProj Ω M + obsProjCompl Ω (st.1 * st.2.1 * st.2.2ᵀ))
        st.1 st.2.1 st.2.2
    exact ⟨_, (isCompletionSNIStep_iff_isSNIStep Ω M st.1 st.2.1 st.2.2 _ _ _ _).mpr hstep⟩
  exact thm_convergence_le Ω hseq hi

end ExplicitCompletionSNI

section SourceErrataCounterexamples

/-- First standard basis vector `e_0 ∈ ℝ^{2 × 1}` used in the errata counterexamples. -/
def errataBasisVec0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Second standard basis vector `e_1 ∈ ℝ^{2 × 1}` used in the errata counterexamples. -/
def errataBasisVec1 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Unit `1 × 1` core matrix `[1]` used in the rank-`1` errata counterexamples. -/
def errataUnitCore : Matrix (Fin 1) (Fin 1) ℝ :=
  1

private lemma errataBasisVec0_orthonormal : IsColumnOrthonormal errataBasisVec0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [errataBasisVec0, Matrix.mul_apply]

private lemma errataBasisVec1_orthonormal : IsColumnOrthonormal errataBasisVec1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [errataBasisVec1, Matrix.mul_apply]

/-- Counterexample 1 (`README.md#formalization-notes` Item 1): if Step 2 of Algorithm 1 uses
`+∇f(Y_0) = Y_0 - M`
instead of `-∇f(Y_0) = M - Y_0`, a valid QR update on `M = diagonal ![3, 1]` and
`Y_0 = errataBasisVec0 * 1 * errataBasisVec0ᵀ` produces `Y_1 = -Y_0`, strictly increasing the
Frobenius error from `√5` to `√17`. -/
theorem counterexample_positive_grad_sign :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let Y₀ := errataBasisVec0 * errataUnitCore * errataBasisVec0ᵀ
    let K_pos := errataBasisVec0 * errataUnitCore + (Y₀ - M) * errataBasisVec0
    let U₁ := errataBasisVec0
    let S₁₃ : Matrix (Fin 1) (Fin 1) ℝ := -1
    let Q_pos := (Y₀ - M) * errataBasisVec0
    let S₂₃ := S₁₃ - U₁ᵀ * Q_pos
    let L_pos := errataBasisVec0 * S₂₃ᵀ + (Y₀ - M)ᵀ * U₁
    let V₁ := errataBasisVec0
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := -1
    let Y₁ := U₁ * S₁ * V₁ᵀ
    IsColumnOrthonormal errataBasisVec0 ∧
      IsColumnOrthonormal U₁ ∧ U₁ * S₁₃ = K_pos ∧
      IsColumnOrthonormal V₁ ∧ V₁ * S₁ᵀ = L_pos ∧
      ‖Y₀ - M‖ ^ 2 < ‖Y₁ - M‖ ^ 2 := by
  intro M Y₀ K_pos U₁ S₁₃ Q_pos S₂₃ L_pos V₁ S₁ Y₁
  refine ⟨errataBasisVec0_orthonormal, errataBasisVec0_orthonormal, ?_,
    errataBasisVec0_orthonormal, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₁, S₁₃, K_pos, Y₀, M, errataBasisVec0, errataUnitCore, Matrix.mul_apply];
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₁, S₁, L_pos, S₂₃, S₁₃, Q_pos, U₁, Y₀, M, errataBasisVec0, errataUnitCore,
        Matrix.mul_apply]
  · have h0 : ‖Y₀ - M‖ ^ 2 = 5 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Y₀, M, errataBasisVec0, errataUnitCore, Matrix.mul_apply]
      norm_num
    have h1 : ‖Y₁ - M‖ ^ 2 = 17 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Y₁, U₁, S₁, V₁, M, errataBasisVec0, Matrix.mul_apply]
      norm_num
    linarith

/-- Counterexample 2 (`README.md#formalization-notes` Item 2): at a stationary point (`M = 1`,
`Y_0 = errataBasisVec0 * 1 * errataBasisVec0ᵀ`), Algorithm 1 satisfies `Y_1 = Y_0` and
`‖Y_1 - M‖_F = ‖Y_0 - M‖_F`, so strict inequality `>` fails without `Y_i ≠ Y_{i-1}`. -/
theorem counterexample_stationary_point :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₀ := errataBasisVec0 * errataUnitCore * errataBasisVec0ᵀ
    let U₁ := errataBasisVec0
    let S₁₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V₁ := errataBasisVec0
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y₁ := U₁ * S₁ * V₁ᵀ
    IsSNIStep M errataBasisVec0 errataUnitCore errataBasisVec0 U₁ S₁₃ V₁ S₁ ∧
      Y₁ = Y₀ ∧ ‖Y₁ - M‖ = ‖Y₀ - M‖ := by
  intro M Y₀ U₁ S₁₃ V₁ S₁ Y₁
  have hqr1 : U₁ * S₁₃ = errataBasisVec0 * errataUnitCore + (M - Y₀) * errataBasisVec0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₁, S₁₃, Y₀, M, errataBasisVec0, errataUnitCore, Matrix.mul_apply]
  have hqr2 : V₁ * S₁ᵀ =
      errataBasisVec0 * (S₁₃ - U₁ᵀ * ((M - Y₀) * errataBasisVec0))ᵀ + (M - Y₀)ᵀ * U₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₁, S₁, S₁₃, U₁, Y₀, M, errataBasisVec0, errataUnitCore, Matrix.mul_apply]
  have hY : Y₁ = Y₀ := rfl
  exact ⟨⟨errataBasisVec0_orthonormal, hqr1, errataBasisVec0_orthonormal, hqr2⟩,
    hY, congrArg (fun X ↦ ‖X - M‖) hY⟩

/-- Counterexample 3 (`README.md#formalization-notes` Item 3): at step `i = 1` on
`M = diagonal ![2, 1]` with
`U_0 = errataBasisVec0` and `V_0 = errataBasisVec1`, the left subspace error strictly increases
(`‖P_{U_0} * M - M‖_F ^ 2 = 1 < 4 = ‖P_{U_1} * M - M‖_F ^ 2`), whereas
`‖P_{U_1} * M - M‖_F ≤ ‖M * P_{V_0} - M‖_F` and left-subspace monotonicity holds for all `i ≥ 2`.
-/
theorem counterexample_subspace_left_step_one :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let U₁ := errataBasisVec1
    let S₁₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V₁ := errataBasisVec1
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    IsSNIStep M errataBasisVec0 errataUnitCore errataBasisVec1 U₁ S₁₃ V₁ S₁ ∧
      ‖colProj errataBasisVec0 * M - M‖ ^ 2 < ‖colProj U₁ * M - M‖ ^ 2 := by
  intro M U₁ S₁₃ V₁ S₁
  have hqr1 : U₁ * S₁₃ = errataBasisVec0 * errataUnitCore +
      (M - errataBasisVec0 * errataUnitCore * errataBasisVec1ᵀ) * errataBasisVec1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₁, S₁₃, M, errataBasisVec0, errataBasisVec1, errataUnitCore, Matrix.mul_apply]
  have hqr2 : V₁ * S₁ᵀ =
      errataBasisVec1 *
        (S₁₃ - U₁ᵀ * ((M - errataBasisVec0 * errataUnitCore * errataBasisVec1ᵀ) *
          errataBasisVec1))ᵀ +
        (M - errataBasisVec0 * errataUnitCore * errataBasisVec1ᵀ)ᵀ * U₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₁, S₁, S₁₃, U₁, M, errataBasisVec0, errataBasisVec1, errataUnitCore,
        Matrix.mul_apply]
  refine ⟨⟨errataBasisVec1_orthonormal, hqr1, errataBasisVec1_orthonormal, hqr2⟩, ?_⟩
  have h0 : ‖colProj errataBasisVec0 * M - M‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [colProj_def, M, errataBasisVec0, Matrix.mul_apply]
  have h1 : ‖colProj U₁ * M - M‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [colProj_def, U₁, M, errataBasisVec1, Matrix.mul_apply]
    norm_num
  linarith

end SourceErrataCounterexamples

end Papers.arxiv_2202_06482
