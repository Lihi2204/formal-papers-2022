module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.HInftyRiccati

/-!
# Finite-Horizon $\mathcal{H}_{\infty}$ Saddle-Point Optimality and Value

Formalizes the finite-horizon zero-sum soft-constrained game saddle-point properties from
Section II-A (`main.tex:195-234`) of Aren Karapetyan, Andrea Iannelli, and John Lygeros,
*On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`):

- Closed-loop trajectory equivalence between $u_t^\infty = -K_t^\infty x_t$ under $w^\star$ and
  the worst-case state evolution $x_{t+1}^\infty = \Lambda_t(\gamma)^{-1} A x_t^\infty$
  (`main.tex:219`).
- Single-step soft-constrained completion of squares (`hinf_step_completion_of_squares`).
- Finite-horizon saddle-point optimality $J^T(u^\infty, w^\star; x_0) \le J^T(u, w^\star; x_0)$,
  offline optimal cost equality $J^T(u^\star, w^\star; x_0) = J^T(u^\infty, w^\star; x_0)$, and
  vanishing finite-horizon dynamic regret $\mathcal{R}_T(u^\infty, w^\star) = 0$.
-/

public section

namespace Papers.arxiv_2203_16237

open Matrix
open scoped Matrix

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_mulVec_left {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma isSymm_add_dotProduct_mulVec_add {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have hsymm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct_mulVec]
    conv_lhs => rw [← hM.eq]
    rw [vecMul_transpose, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
  ring

private lemma inv_mul_self_mul_inv {m : Type*} [Fintype m] [DecidableEq m]
    (R : Matrix m m ℝ) : R⁻¹ * R * R⁻¹ = R⁻¹ := by
  by_cases hR : IsUnit R.det
  · rw [Matrix.nonsing_inv_mul R hR, Matrix.one_mul]
  · simp [Matrix.inv_def, Ring.inverse_non_unit _ hR]

private lemma mul_hinfLambdaStep_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) :
    M * hinfLambdaStep B R γ M =
      (M - (γ⁻¹ ^ 2) • (M * M)) + M * B * R⁻¹ * Bᵀ * M := by
  rw [hinfLambdaStep_def, Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]
  abel

end PrivateHelpers

/-! ### Finite-horizon saddle-point optimality at $w^\star$ -/

section FiniteSaddlePoint

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Along the finite-horizon worst-case disturbance $w^\star$, the closed-loop trajectory under the
time-varying feedback gain $K_t^\infty$ coincides with $x_t^\infty$ for all $t \le T$
(`main.tex:219`). -/
theorem hinfWorstTrajectoryFinite_eq_disturbedTrajectory {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (x₀ : n → ℝ) {t : ℕ} (ht : t ≤ T) :
    hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t =
      disturbedTrajectory A B x₀
        (policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          (hinfWorstDisturbanceFinite A B Q R QT γ T x₀))
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) t := by
  let K := hinfGainFinite A B Q R QT γ T
  let μ := timeFeedbackPolicy K
  let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
  let uInf := policyControl A B x₀ μ wStar
  have hpol : ∀ s : ℕ,
      policyTrajectory A B x₀ μ wStar s = disturbedTrajectory A B x₀ uInf wStar s := by
    intro s
    induction s with
    | zero => rw [policyTrajectory_zero, disturbedTrajectory_zero]
    | succ s ih =>
      rw [policyTrajectory_succ, disturbedTrajectory_succ, ih]
      rfl
  induction t with
  | zero => rw [hinfWorstTrajectoryFinite_zero, disturbedTrajectory_zero]
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    have htx : hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t =
        disturbedTrajectory A B x₀ uInf wStar t := ih (Nat.le_of_lt htT)
    let Mk := hinfRiccatiIter A B Q R QT γ (T - 1 - t)
    have hkT : T - 1 - t < T := by omega
    have hMk_psd : Mk.PosSemidef :=
      posSemidef_hinfRiccatiIter hadm hQ hR hQT (Nat.le_of_lt hkT)
    have hL : IsUnit (hinfLambdaStep B R γ Mk) :=
      isUnit_hinfLambdaStep B hadm.1 hR hMk_psd (hadm.2 (T - 1 - t) hkT)
    have hu_t : uInf t = -(hinfFeedbackGain A B R γ Mk *ᵥ
        hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t) := by
      dsimp only [uInf, μ, K]
      rw [policyControl_apply, timeFeedbackPolicy_apply, hinfGainFinite_of_lt _ _ _ _ _ _ _ htT,
        hpol t, htx]
    have hw_t : wStar t =
        (γ⁻¹ ^ 2 • (Mk * hinfSaddleStep A B R γ Mk)) *ᵥ
          hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t :=
      hinfWorstDisturbanceFinite_of_lt A B Q R QT γ T x₀ htT
    have hite : (if t < T then
          hinfSaddleStep A B R γ Mk *ᵥ hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t
        else 0) =
        hinfSaddleStep A B R γ Mk *ᵥ hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t :=
      ite_eq_left_iff.mpr fun h ↦ (h htT).elim
    change hinfWorstTrajectoryFinite A B Q R QT γ T x₀ (t + 1) =
      disturbedTrajectory A B x₀ uInf wStar (t + 1)
    rw [hinfWorstTrajectoryFinite_succ, hite, disturbedTrajectory_succ, ← htx, hu_t, hw_t,
      mulVec_neg, ← sub_eq_add_neg,
      mulVec_mulVec (hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t) B
        (hinfFeedbackGain A B R γ Mk),
      ← sub_mulVec, ← add_mulVec,
      hinfClosedLoop_add_worstDisturbance A B R γ Mk hL]

/-- Single-step soft-constrained completion of squares evaluated at the saddle disturbance
$w^\star(x) = \gamma^{-2} M' \Lambda(\gamma, M')^{-1} A x$. -/
theorem hinf_step_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {γ : ℝ} {M' : Matrix n n ℝ}
    (hM' : M'.IsSymm) (hR : R.IsSymm) (hRunit : IsUnit R)
    (hL : IsUnit (hinfLambdaStep B R γ M')) (hγ : γ ≠ 0)
    (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) -
        γ ^ 2 * (((γ⁻¹ ^ 2 • (M' * hinfSaddleStep A B R γ M')) *ᵥ x) ⬝ᵥ
          ((γ⁻¹ ^ 2 • (M' * hinfSaddleStep A B R γ M')) *ᵥ x)) +
        (A *ᵥ x + B *ᵥ u + (γ⁻¹ ^ 2 • (M' * hinfSaddleStep A B R γ M')) *ᵥ x) ⬝ᵥ
          (M' *ᵥ (A *ᵥ x + B *ᵥ u + (γ⁻¹ ^ 2 • (M' * hinfSaddleStep A B R γ M')) *ᵥ x)) =
      x ⬝ᵥ (hinfRiccatiStep A B Q R γ M' *ᵥ x) +
        (u + hinfFeedbackGain A B R γ M' *ᵥ x) ⬝ᵥ
          ((R + Bᵀ * M' * B) *ᵥ (u + hinfFeedbackGain A B R γ M' *ᵥ x)) := by
  let L := hinfLambdaStep B R γ M'
  let S := hinfSaddleStep A B R γ M'
  let KInf := hinfFeedbackGain A B R γ M'
  let H := R + Bᵀ * M' * B
  let wVec := (γ⁻¹ ^ 2 • (M' * S)) *ᵥ x
  have hLdet : IsUnit L.det := (isUnit_iff_isUnit_det L).mp hL
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hRunit
  have hLS : L * S = A := by
    dsimp only [S]
    rw [hinfSaddleStep_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hLdet, Matrix.one_mul]
  have hAw : A + (γ⁻¹ ^ 2) • (M' * S) = S + B * KInf := by
    have hLS_expand : L * S = S + B * KInf - (γ⁻¹ ^ 2) • (M' * S) := by
      dsimp only [L, S, KInf]
      rw [hinfLambdaStep_def, hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.add_mul,
        Matrix.one_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [← hLS, hLS_expand]
    abel
  have hy : A *ᵥ x + wVec = S *ᵥ x + B *ᵥ (KInf *ᵥ x) := by
    dsimp only [wVec]
    rw [← add_mulVec, hAw, add_mulVec, mulVec_mulVec]
  have hHsymm : H.IsSymm := hR.add (isSymm_transpose_mul_mul B hM')
  have hHKInf : H * KInf = Bᵀ * M' * (S + B * KInf) := by
    have hKInf_eq : KInf = R⁻¹ * Bᵀ * M' * S := by
      dsimp only [KInf, S]
      rw [hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    dsimp only [H]
    rw [Matrix.add_mul, Matrix.mul_add]
    congr 1
    · rw [hKInf_eq]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]
  have hcross : (A *ᵥ x + wVec) ⬝ᵥ (M' *ᵥ (B *ᵥ u)) = u ⬝ᵥ (H *ᵥ (KInf *ᵥ x)) := by
    have hy' : A *ᵥ x + wVec = (S + B * KInf) *ᵥ x := by
      rw [hy, add_mulVec, mulVec_mulVec]
    have hHKx : H *ᵥ (KInf *ᵥ x) = (H * KInf) *ᵥ x := mulVec_mulVec x H KInf
    rw [hy', hHKx, hHKInf,
      Matrix.mul_assoc Bᵀ M' (S + B * KInf), ← mulVec_mulVec x Bᵀ (M' * (S + B * KInf)),
      dotProduct_mulVec u Bᵀ ((M' * (S + B * KInf)) *ᵥ x), vecMul_transpose,
      dotProduct_comm ((S + B * KInf) *ᵥ x), dotProduct_mulVec_left M' (B *ᵥ u), hM'.eq,
      mulVec_mulVec x M' (S + B * KInf)]
  have hHu : u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (M' *ᵥ (B *ᵥ u)) := by
    dsimp only [H]
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  have hHKx : (KInf *ᵥ x) ⬝ᵥ (H *ᵥ (KInf *ᵥ x)) =
      (KInf *ᵥ x) ⬝ᵥ (R *ᵥ (KInf *ᵥ x)) + (B *ᵥ (KInf *ᵥ x)) ⬝ᵥ (M' *ᵥ (B *ᵥ (KInf *ᵥ x))) := by
    dsimp only [H]
    rw [add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  have hKRK : (KInf *ᵥ x) ⬝ᵥ (R *ᵥ (KInf *ᵥ x)) =
      x ⬝ᵥ ((Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S) *ᵥ x) := by
    have hKInf_eq : KInf = R⁻¹ * Bᵀ * M' * S := by
      dsimp only [KInf, S]
      rw [hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [hKInf_eq, dotProduct_mulVec_left (R⁻¹ * Bᵀ * M' * S) x, mulVec_mulVec, mulVec_mulVec,
      transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hM'.eq,
      transpose_nonsing_inv, hR.eq]
    have hmat : Sᵀ * M' * B * R⁻¹ * R * (R⁻¹ * Bᵀ * M' * S) =
        Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S := by
      calc
        Sᵀ * M' * B * R⁻¹ * R * (R⁻¹ * Bᵀ * M' * S)
            = Sᵀ * (M' * B * (R⁻¹ * R * R⁻¹) * Bᵀ * M') * S := by
              simp only [Matrix.mul_assoc]
        _ = Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S := by rw [inv_mul_self_mul_inv R]
    simp only [Matrix.mul_assoc] at hmat ⊢
    rw [hmat]
  have hSK : (S *ᵥ x) ⬝ᵥ (M' *ᵥ (B *ᵥ (KInf *ᵥ x))) =
      x ⬝ᵥ ((Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S) *ᵥ x) := by
    have hKInf_eq : KInf = R⁻¹ * Bᵀ * M' * S := by
      dsimp only [KInf, S]
      rw [hinfFeedbackGain_def, hinfSaddleStep_def, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [hKInf_eq]
    simp only [mulVec_mulVec]
    rw [dotProduct_mulVec_left S x, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have hw_norm : γ ^ 2 * (wVec ⬝ᵥ wVec) =
      x ⬝ᵥ ((Sᵀ * ((γ⁻¹ ^ 2) • (M' * M')) * S) *ᵥ x) := by
    dsimp only [wVec]
    rw [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hfac : γ ^ 2 * (γ⁻¹ ^ 2 * (γ⁻¹ ^ 2 * ((M' * S) *ᵥ x ⬝ᵥ (M' * S) *ᵥ x))) =
        γ⁻¹ ^ 2 * ((M' * S) *ᵥ x ⬝ᵥ (M' * S) *ᵥ x) := by
      have h1 : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by field_simp [hγ]
      calc
        γ ^ 2 * (γ⁻¹ ^ 2 * (γ⁻¹ ^ 2 * ((M' * S) *ᵥ x ⬝ᵥ (M' * S) *ᵥ x)))
            = (γ ^ 2 * γ⁻¹ ^ 2) * (γ⁻¹ ^ 2 * ((M' * S) *ᵥ x ⬝ᵥ (M' * S) *ᵥ x)) := by ring
        _ = γ⁻¹ ^ 2 * ((M' * S) *ᵥ x ⬝ᵥ (M' * S) *ᵥ x) := by rw [h1, one_mul]
    rw [hfac]
    have hmat : Sᵀ * ((γ⁻¹ ^ 2) • (M' * M')) * S =
        (γ⁻¹ ^ 2) • ((M' * S)ᵀ * (1 : Matrix n n ℝ) * (M' * S)) := by
      rw [transpose_mul, hM'.eq, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_mul_mulVec,
      one_mulVec]
  have hricc : x ⬝ᵥ (hinfRiccatiStep A B Q R γ M' *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) +
        x ⬝ᵥ ((Sᵀ * (M' - (γ⁻¹ ^ 2) • (M' * M')) * S) *ᵥ x) +
        x ⬝ᵥ ((Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S) *ᵥ x) := by
    have hMLinv_symm := isSymm_mul_inv_hinfLambdaStep B hR hM' hL
    have hSTM : Sᵀ * M' = Aᵀ * M' * L⁻¹ := by
      dsimp only [S]
      calc
        (L⁻¹ * A)ᵀ * M' = Aᵀ * (L⁻¹)ᵀ * M'ᵀ := by rw [transpose_mul, hM'.eq]
        _ = Aᵀ * (M' * L⁻¹)ᵀ := by rw [transpose_mul, Matrix.mul_assoc]
        _ = Aᵀ * (M' * L⁻¹) := by rw [hMLinv_symm.eq]
        _ = Aᵀ * M' * L⁻¹ := by rw [Matrix.mul_assoc]
    have hSTMLS : Sᵀ * (M' * L) * S = Aᵀ * M' * L⁻¹ * A := by
      calc
        Sᵀ * (M' * L) * S = (Sᵀ * M') * (L * S) := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * M' * L⁻¹ * A := by rw [hSTM, hLS]
    rw [hinfRiccatiStep_def, add_mulVec, dotProduct_add, ← hSTMLS, mul_hinfLambdaStep_eq,
      Matrix.mul_add, Matrix.add_mul, add_mulVec, dotProduct_add, add_assoc]
  have hnext : (A *ᵥ x + B *ᵥ u + wVec) ⬝ᵥ (M' *ᵥ (A *ᵥ x + B *ᵥ u + wVec)) =
      (A *ᵥ x + wVec) ⬝ᵥ (M' *ᵥ (A *ᵥ x + wVec)) +
        2 * (u ⬝ᵥ (H *ᵥ (KInf *ᵥ x))) + (B *ᵥ u) ⬝ᵥ (M' *ᵥ (B *ᵥ u)) := by
    have hrearr : A *ᵥ x + B *ᵥ u + wVec = (A *ᵥ x + wVec) + B *ᵥ u := by abel
    rw [hrearr, isSymm_add_dotProduct_mulVec_add hM', hcross]
  have hy_quad : (A *ᵥ x + wVec) ⬝ᵥ (M' *ᵥ (A *ᵥ x + wVec)) =
      x ⬝ᵥ ((Sᵀ * M' * S) *ᵥ x) +
        2 * x ⬝ᵥ ((Sᵀ * (M' * B * R⁻¹ * Bᵀ * M') * S) *ᵥ x) +
        (B *ᵥ (KInf *ᵥ x)) ⬝ᵥ (M' *ᵥ (B *ᵥ (KInf *ᵥ x))) := by
    rw [hy, isSymm_add_dotProduct_mulVec_add hM', hSK,
      ← dotProduct_transpose_mul_mul_mulVec]
  have hSsub : x ⬝ᵥ ((Sᵀ * (M' - (γ⁻¹ ^ 2) • (M' * M')) * S) *ᵥ x) =
      x ⬝ᵥ ((Sᵀ * M' * S) *ᵥ x) - x ⬝ᵥ ((Sᵀ * ((γ⁻¹ ^ 2) • (M' * M')) * S) *ᵥ x) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_mulVec, dotProduct_sub]
  change x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) - γ ^ 2 * (wVec ⬝ᵥ wVec) +
      (A *ᵥ x + B *ᵥ u + wVec) ⬝ᵥ (M' *ᵥ (A *ᵥ x + B *ᵥ u + wVec)) =
    x ⬝ᵥ (hinfRiccatiStep A B Q R γ M' *ᵥ x) +
      (u + KInf *ᵥ x) ⬝ᵥ (H *ᵥ (u + KInf *ᵥ x))
  rw [hnext, hy_quad, hw_norm, hricc, hSsub, isSymm_add_dotProduct_mulVec_add hHsymm,
    hHu, hHKx, hKRK]
  ring

private lemma finiteHorizonCost_sub_hinf_eq {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
    let uInf := policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) wStar
    finiteHorizonCost A B Q R QT T x₀ u wStar - finiteHorizonCost A B Q R QT T x₀ uInf wStar =
      finiteHorizonCost A B Q R QT T 0 (u - uInf) 0 := by
  intro wStar uInf
  let xInf := hinfWorstTrajectoryFinite A B Q R QT γ T x₀
  let x := disturbedTrajectory A B x₀ u wStar
  let dx := disturbedTrajectory A B 0 (u - uInf) 0
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hQTsymm : QT.IsSymm := hQT.isHermitian.isSymm
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hdx_eq : ∀ t ≤ T, x t = xInf t + dx t := by
    intro t ht
    dsimp only [x, xInf, dx]
    rw [hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ ht]
    have h1 : x₀ = x₀ + (0 : n → ℝ) := (add_zero x₀).symm
    have h2 : u = uInf + (u - uInf) := (add_sub_cancel uInf u).symm
    have h3 : wStar = wStar + (0 : ℕ → n → ℝ) := (add_zero wStar).symm
    conv_lhs => rw [h1, h2, h3]
    exact disturbedTrajectory_add A B x₀ 0 uInf (u - uInf) wStar 0 t
  have hstep : ∀ t < T,
      dx (t + 1) ⬝ᵥ (hinfRiccatiIter A B Q R QT γ (T - 1 - t) *ᵥ xInf (t + 1)) -
        dx t ⬝ᵥ (hinfRiccatiIter A B Q R QT γ (T - t) *ᵥ xInf t) +
        dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t) = 0 := by
    intro t ht
    let Mk := hinfRiccatiIter A B Q R QT γ (T - 1 - t)
    have hkT : T - 1 - t < T := by omega
    have hMk_psd : Mk.PosSemidef :=
      posSemidef_hinfRiccatiIter hadm hQ hR hQT (Nat.le_of_lt hkT)
    have hL : IsUnit (hinfLambdaStep B R γ Mk) :=
      isUnit_hinfLambdaStep B hadm.1 hR hMk_psd (hadm.2 (T - 1 - t) hkT)
    have hMt : hinfRiccatiIter A B Q R QT γ (T - t) = hinfRiccatiStep A B Q R γ Mk := by
      have hidx : T - t = (T - 1 - t) + 1 := by omega
      rw [hidx, hinfRiccatiIter_succ]
    have hxInf_succ : xInf (t + 1) = hinfSaddleStep A B R γ Mk *ᵥ xInf t := by
      dsimp only [xInf]
      rw [hinfWorstTrajectoryFinite_succ]
      exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    have hdx_succ : dx (t + 1) = A *ᵥ dx t + B *ᵥ (u t - uInf t) := by
      dsimp only [dx]
      rw [disturbedTrajectory_succ, Pi.sub_apply, Pi.zero_apply, add_zero]
    have huInf_t : uInf t = -(hinfFeedbackGain A B R γ Mk *ᵥ xInf t) := by
      have hpol_t : policyTrajectory A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          wStar t = xInf t := by
        dsimp only [xInf]
        rw [hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ (Nat.le_of_lt ht)]
        clear hdx_eq hdx_succ hxInf_succ hMt hL hMk_psd hkT Mk ht
        induction t with
        | zero => rw [policyTrajectory_zero, disturbedTrajectory_zero]
        | succ s ih =>
          rw [policyTrajectory_succ, disturbedTrajectory_succ, ih]
          rfl
      dsimp only [uInf]
      rw [policyControl_apply, timeFeedbackPolicy_apply, hinfGainFinite_of_lt _ _ _ _ _ _ _ ht,
        hpol_t]
    rw [hMt, hxInf_succ, hdx_succ, add_dotProduct,
      dotProduct_mulVec_left A (dx t) (Mk *ᵥ (hinfSaddleStep A B R γ Mk *ᵥ xInf t)),
      dotProduct_mulVec_left B (u t - uInf t) (Mk *ᵥ (hinfSaddleStep A B R γ Mk *ᵥ xInf t)),
      huInf_t, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
    have hR_cancel : R *ᵥ (-(hinfFeedbackGain A B R γ Mk *ᵥ xInf t)) =
        -((Bᵀ * Mk * hinfSaddleStep A B R γ Mk) *ᵥ xInf t) := by
      rw [mulVec_neg, mulVec_mulVec]
      congr 1
      rw [hinfFeedbackGain_def, hinfSaddleStep_def]
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]
    rw [hR_cancel, dotProduct_neg, hinfRiccatiStep_def, add_mulVec, dotProduct_add]
    have hricc_vec : (Aᵀ * Mk * (hinfLambdaStep B R γ Mk)⁻¹ * A) *ᵥ xInf t =
        (Aᵀ * Mk * hinfSaddleStep A B R γ Mk) *ᵥ xInf t := by
      rw [hinfSaddleStep_def]
      simp only [Matrix.mul_assoc]
    rw [hricc_vec]
    ring
  have htele : ∀ k ≤ T,
      dx k ⬝ᵥ (hinfRiccatiIter A B Q R QT γ (T - k) *ᵥ xInf k) +
        ∑ t ∈ Finset.range k, (dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t)) = 0 := by
    intro k hk
    induction k with
    | zero => simp [dx]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le hk
      have hidx : T - (k + 1) = T - 1 - k := by omega
      rw [Finset.sum_range_succ, hidx]
      have hih := ih (Nat.le_of_lt hkT)
      have hst := hstep k hkT
      linarith
  have hcross_zero :
      dx T ⬝ᵥ (QT *ᵥ xInf T) +
        ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t)) = 0 := by
    have ht := htele T le_rfl
    simpa [Nat.sub_self, hinfRiccatiIter_zero] using ht
  rw [finiteHorizonCost_def, finiteHorizonCost_def, finiteHorizonCost_def]
  have hterm : x T ⬝ᵥ (QT *ᵥ x T) - xInf T ⬝ᵥ (QT *ᵥ xInf T) =
      dx T ⬝ᵥ (QT *ᵥ dx T) + 2 * (dx T ⬝ᵥ (QT *ᵥ xInf T)) := by
    have hsymm : xInf T ⬝ᵥ (QT *ᵥ dx T) = dx T ⬝ᵥ (QT *ᵥ xInf T) := by
      rw [dotProduct_comm, dotProduct_mulVec]
      conv_rhs => rw [← hQTsymm.eq, vecMul_transpose]
    rw [hdx_eq T le_rfl, isSymm_add_dotProduct_mulVec_add hQTsymm, hsymm]
    ring
  have hsum : (∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) -
      (∑ t ∈ Finset.range T, (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t))) =
      (∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t)))) +
        2 * ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have hu_eq : u t = uInf t + (u t - uInf t) := (add_sub_cancel (uInf t) (u t)).symm
    have hsymmQ : xInf t ⬝ᵥ (Q *ᵥ dx t) = dx t ⬝ᵥ (Q *ᵥ xInf t) := by
      rw [dotProduct_comm, dotProduct_mulVec]
      conv_rhs => rw [← hQsymm.eq, vecMul_transpose]
    have hsymmR : uInf t ⬝ᵥ (R *ᵥ (u t - uInf t)) = (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t) := by
      rw [dotProduct_comm, dotProduct_mulVec]
      conv_rhs => rw [← hRsymm.eq, vecMul_transpose]
    rw [hdx_eq t (Nat.le_of_lt htT)]
    conv_lhs => rw [hu_eq]
    rw [isSymm_add_dotProduct_mulVec_add hQsymm, isSymm_add_dotProduct_mulVec_add hRsymm,
      hsymmQ, hsymmR]
    linarith
  have hxInf_T : disturbedTrajectory A B x₀ uInf wStar T = xInf T := by
    dsimp only [xInf]
    exact (hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ le_rfl).symm
  have hxInf_sum : (∑ t ∈ Finset.range T,
      (disturbedTrajectory A B x₀ uInf wStar t ⬝ᵥ (Q *ᵥ disturbedTrajectory A B x₀ uInf wStar t) +
        uInf t ⬝ᵥ (R *ᵥ uInf t))) =
      ∑ t ∈ Finset.range T, (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    dsimp only [xInf]
    rw [hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ (Nat.le_of_lt htT)]
  change x T ⬝ᵥ (QT *ᵥ x T) +
      (∑ t ∈ Finset.range T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) -
      (disturbedTrajectory A B x₀ uInf wStar T ⬝ᵥ
        (QT *ᵥ disturbedTrajectory A B x₀ uInf wStar T) +
        ∑ t ∈ Finset.range T,
          (disturbedTrajectory A B x₀ uInf wStar t ⬝ᵥ
            (Q *ᵥ disturbedTrajectory A B x₀ uInf wStar t) +
            uInf t ⬝ᵥ (R *ᵥ uInf t))) =
    dx T ⬝ᵥ (QT *ᵥ dx T) +
      ∑ t ∈ Finset.range T, (dx t ⬝ᵥ (Q *ᵥ dx t) + (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t)))
  rw [hxInf_T, hxInf_sum]
  linarith

omit [DecidableEq n] [DecidableEq m] in
private lemma finiteHorizonCost_nonneg {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    0 ≤ finiteHorizonCost A B Q R QT T x₀ u w := by
  rw [finiteHorizonCost_def]
  refine add_nonneg (posSemidef_quad_nonneg hQT _) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR.posSemidef _)

/-- Value of the finite-horizon soft-constrained zero-sum game at $(u^\infty, w^\star)$:
$J_\gamma^T(u^\infty, w^\star; x_0) = x_0^\top M_0(\gamma) x_0$ (`main.tex:209`). -/
theorem softGameFiniteCost_hinf_value {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (x₀ : n → ℝ) :
    softGameFiniteCost A B Q R QT γ T x₀
        (policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          (hinfWorstDisturbanceFinite A B Q R QT γ T x₀))
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) =
      x₀ ⬝ᵥ (hinfRiccatiIter A B Q R QT γ T *ᵥ x₀) := by
  let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
  let uInf := policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) wStar
  let xInf := hinfWorstTrajectoryFinite A B Q R QT γ T x₀
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hpol : ∀ s : ℕ,
      policyTrajectory A B x₀
        (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) wStar s =
      disturbedTrajectory A B x₀ uInf wStar s := by
    intro s
    induction s with
    | zero => rw [policyTrajectory_zero, disturbedTrajectory_zero]
    | succ s ihs =>
      rw [policyTrajectory_succ, disturbedTrajectory_succ, ihs]
      rfl
  have htele : ∀ k ≤ T,
      xInf k ⬝ᵥ (hinfRiccatiIter A B Q R QT γ (T - k) *ᵥ xInf k) +
        ∑ t ∈ Finset.range k,
          (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t) -
            γ ^ 2 * (wStar t ⬝ᵥ wStar t)) =
      x₀ ⬝ᵥ (hinfRiccatiIter A B Q R QT γ T *ᵥ x₀) := by
    intro k hk
    induction k with
    | zero =>
      simp [xInf, hinfWorstTrajectoryFinite_zero]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le hk
      have hidx1 : T - k = (T - 1 - k) + 1 := by omega
      have hidx2 : T - (k + 1) = T - 1 - k := by omega
      let Mk := hinfRiccatiIter A B Q R QT γ (T - 1 - k)
      have hkT' : T - 1 - k < T := by omega
      have hMk_psd : Mk.PosSemidef :=
        posSemidef_hinfRiccatiIter hadm hQ hR hQT (Nat.le_of_lt hkT')
      have hMk_symm : Mk.IsSymm := hMk_psd.isHermitian.isSymm
      have hL : IsUnit (hinfLambdaStep B R γ Mk) :=
        isUnit_hinfLambdaStep B hadm.1 hR hMk_psd (hadm.2 (T - 1 - k) hkT')
      have hu_k : uInf k = -(hinfFeedbackGain A B R γ Mk *ᵥ xInf k) := by
        have hpol_k : policyTrajectory A B x₀
            (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) wStar k = xInf k := by
          rw [hpol k]
          dsimp only [xInf]
          exact (hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀
            (Nat.le_of_lt hkT)).symm
        dsimp only [uInf]
        rw [policyControl_apply, timeFeedbackPolicy_apply, hinfGainFinite_of_lt _ _ _ _ _ _ _ hkT,
          hpol_k]
      have hw_k : wStar k = (γ⁻¹ ^ 2 • (Mk * hinfSaddleStep A B R γ Mk)) *ᵥ xInf k := by
        dsimp only [wStar, xInf]
        rw [hinfWorstDisturbanceFinite_of_lt A B Q R QT γ T x₀ hkT]
      have hx_succ : xInf (k + 1) =
          A *ᵥ xInf k + B *ᵥ uInf k +
            (γ⁻¹ ^ 2 • (Mk * hinfSaddleStep A B R γ Mk)) *ᵥ xInf k := by
        have hx_eq := hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀
          (Nat.succ_le_of_lt hkT)
        have hx_eq_k := hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀
          (Nat.le_of_lt hkT)
        dsimp only [xInf]
        rw [hx_eq, disturbedTrajectory_succ, ← hx_eq_k]
        exact congrArg (fun z ↦ A *ᵥ xInf k + B *ᵥ uInf k + z) hw_k
      have hcomp := hinf_step_completion_of_squares A B Q hMk_symm hRsymm hR.isUnit hL
        hadm.1.ne' (xInf k) (uInf k)
      have hu_zero : uInf k + hinfFeedbackGain A B R γ Mk *ᵥ xInf k = 0 := by
        rw [hu_k, neg_add_cancel]
      rw [hu_zero, mulVec_zero, dotProduct_zero, add_zero] at hcomp
      have hih := ih (Nat.le_of_lt hkT)
      rw [hidx1, hinfRiccatiIter_succ] at hih
      rw [Finset.sum_range_succ, hidx2, hx_succ, hw_k]
      dsimp only [Mk] at hcomp hih ⊢
      linarith
  have hT := htele T le_rfl
  simp only [Nat.sub_self, hinfRiccatiIter_zero] at hT
  have hxT : disturbedTrajectory A B x₀ uInf wStar T = xInf T := by
    dsimp only [xInf]
    exact (hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ le_rfl).symm
  have hx_sum : (∑ t ∈ Finset.range T,
      (disturbedTrajectory A B x₀ uInf wStar t ⬝ᵥ (Q *ᵥ disturbedTrajectory A B x₀ uInf wStar t) +
        uInf t ⬝ᵥ (R *ᵥ uInf t))) =
      ∑ t ∈ Finset.range T, (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    dsimp only [xInf]
    rw [hinfWorstTrajectoryFinite_eq_disturbedTrajectory hadm hQ hR hQT x₀ (Nat.le_of_lt htT)]
  rw [softGameFiniteCost_def, finiteHorizonCost_def, hxT, hx_sum, Finset.mul_sum,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  exact hT

/-- Saddle-point optimality of $u^\infty$ against $w^\star$ on the finite horizon:
$J^T(u^\infty, w^\star; x_0) \le J^T(u, w^\star; x_0)$ for every open-loop control sequence $u$. -/
theorem finiteHorizonCost_hinf_le_of_worstDisturbance {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    finiteHorizonCost A B Q R QT T x₀
        (policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          (hinfWorstDisturbanceFinite A B Q R QT γ T x₀))
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) ≤
      finiteHorizonCost A B Q R QT T x₀ u
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) := by
  have hdiff := finiteHorizonCost_sub_hinf_eq hadm hQ hR hQT x₀ u
  dsimp only at hdiff
  have hnonneg := finiteHorizonCost_nonneg (A := A) (B := B) hQ hR hQT T 0
    (u - policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
      (hinfWorstDisturbanceFinite A B Q R QT γ T x₀)) 0
  linarith

/-- Under $w^\star$, the offline optimal finite-horizon cost equals the cost attained by
$u^\infty$. -/
theorem finOfflineOptimalCost_hinf_worstDisturbance {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (x₀ : n → ℝ) :
    finOfflineOptimalCost A B Q R QT T x₀
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) =
      finiteHorizonCost A B Q R QT T x₀
        (policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          (hinfWorstDisturbanceFinite A B Q R QT γ T x₀))
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) := by
  set wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
  set uInf := policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) wStar
  rw [finOfflineOptimalCost_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨uInf, rfl⟩
    rintro _ ⟨u, rfl⟩
    exact finiteHorizonCost_nonneg hQ hR hQT T x₀ u wStar
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact finiteHorizonCost_hinf_le_of_worstDisturbance hadm hQ hR hQT x₀ u

/-- Finite-horizon dynamic regret vanishes at the worst-case disturbance $w^\star$:
$\mathcal{R}_T(u^\infty, w^\star) = 0$. -/
theorem finDynamicRegret_hinf_worstDisturbance {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {γ : ℝ} {T : ℕ} (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (x₀ : n → ℝ) :
    finDynamicRegret A B Q R QT T x₀
        (policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T))
          (hinfWorstDisturbanceFinite A B Q R QT γ T x₀))
        (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) = 0 := by
  rw [finDynamicRegret_def, finOfflineOptimalCost_hinf_worstDisturbance hadm hQ hR hQT x₀,
    sub_self]

end FiniteSaddlePoint

end Papers.arxiv_2203_16237
