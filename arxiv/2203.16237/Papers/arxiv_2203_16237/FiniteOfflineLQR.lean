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

public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2203_16237.CostToGo

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Horizon Exponential Stability and Offline Optimal LQR Controller

Formalizes the finite-horizon Lyapunov exponential stability decay bound (`main.tex:487`) and the
finite-horizon offline optimal LQR controller $u^\star$, its extended quadratic cost-to-go, and
its global optimality (`main.tex:166`, `main.tex:447-464`) for Aren Karapetyan, Andrea Iannelli,
and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).
-/

public section

namespace Papers.arxiv_2203_16237

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma norm_toLp_eq_sqrt_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

end PrivateHelpers

/-! ### Finite-horizon exponential stability via Lyapunov inequalities -/

section FiniteHorizonExponentialStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Finite-horizon exponential stability (`main.tex:487`)**: if a sequence of matrices $P_t$ on
$[0, T]$ satisfies $Q \preceq P_t \preceq \bar{P}'$ for all $t \le T$ and
$P_t - F_t^\top P_{t+1} F_t \succeq Q \succ 0$ for all $t < T$, then
$\|\Phi(j, i)\| \le \bar{\tau} \bar{\eta}^{j - i}$ for all $i \le j \le T$. -/
theorem norm_stateTransition_le_of_lyapunov_ineq [Nonempty n]
    {Q Pbar : Matrix n n ℝ} (hQ : Q.PosDef) (hPbar : Pbar.PosSemidef)
    {P F : ℕ → Matrix n n ℝ} {T : ℕ}
    (hstep : ∀ t < T, (P t - (F t)ᵀ * P (t + 1) * F t - Q).PosSemidef)
    (hlow : ∀ t ≤ T, (P t - Q).PosSemidef)
    (hhigh : ∀ t ≤ T, (Pbar - P t).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    0 ≤ ηBar ∧ ηBar < 1 ∧
      ∀ {i j : ℕ}, i ≤ j → j ≤ T → ‖stateTransition F j i‖ ≤ τBar * ηBar ^ (j - i) := by
  intro τBar ηBar
  set lmin := hQ.isHermitian.minEigenvalue
  set lmax := hPbar.isHermitian.maxEigenvalue
  have hlmin_pos : 0 < lmin := hQ.minEigenvalue_pos
  have hPt_bound : ∀ t ≤ T, ∀ x : n → ℝ,
      lmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ lmax * (x ⬝ᵥ x) := by
    intro t ht x
    have h1 : lmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := hQ.isHermitian.minEigenvalue_mul_dotProduct_le x
    have h2 : 0 ≤ x ⬝ᵥ ((P t - Q) *ᵥ x) := posSemidef_quad_nonneg (hlow t ht) x
    have h3 : 0 ≤ x ⬝ᵥ ((Pbar - P t) *ᵥ x) := posSemidef_quad_nonneg (hhigh t ht) x
    have h4 : x ⬝ᵥ (Pbar *ᵥ x) ≤ lmax * (x ⬝ᵥ x) :=
      hPbar.isHermitian.dotProduct_le_maxEigenvalue_mul x
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at h2 h3
    exact ⟨h1.trans h2, h3.trans h4⟩
  have hlmin_le_lmax : lmin ≤ lmax := by
    let e : n → ℝ := fun _ ↦ 1
    have he_pos : 0 < e ⬝ᵥ e := by
      simp [e, dotProduct, Fintype.card_pos]
    obtain ⟨h1, h2⟩ := hPt_bound 0 (Nat.zero_le T) e
    exact le_of_mul_le_mul_right (h1.trans h2) he_pos
  have hlmax_pos : 0 < lmax := lt_of_lt_of_le hlmin_pos hlmin_le_lmax
  have hratio_ge_one : 1 ≤ lmax / lmin := (one_le_div hlmin_pos).mpr hlmin_le_lmax
  have hτ_sq : τBar ^ 2 = lmax / lmin := Real.sq_sqrt (by positivity)
  have hinv_le_one : 1 / τBar ^ 2 ≤ 1 := by
    rw [hτ_sq]
    exact (one_div_le_one_div_of_le zero_lt_one hratio_ge_one).trans_eq (div_one 1)
  have hinv_pos : 0 < 1 / τBar ^ 2 := by
    rw [hτ_sq]
    exact div_pos zero_lt_one (div_pos hlmax_pos hlmin_pos)
  have hη_nonneg : 0 ≤ ηBar := Real.sqrt_nonneg _
  have hη_lt_one : ηBar < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hη_sq : ηBar ^ 2 = 1 - lmin / lmax := by
    rw [Real.sq_sqrt (by linarith), hτ_sq, one_div, inv_div]
  refine ⟨hη_nonneg, hη_lt_one, fun {i j} hij hjT ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg hη_nonneg _)) fun xe ↦ ?_
  rcases xe with ⟨x⟩
  let d := j - i
  let y : ℕ → n → ℝ := fun k ↦ stateTransition F (i + k) i *ᵥ x
  have hy0 : y 0 = x := by simp [y]
  have hysucc : ∀ k < d, y (k + 1) = F (i + k) *ᵥ y k := by
    intro k _
    dsimp only [y]
    rw [← add_assoc, stateTransition_succ_of_le F (Nat.le_add_right i k), mulVec_mulVec]
  have hyd : y d = stateTransition F j i *ᵥ x := by
    dsimp only [y, d]
    rw [Nat.add_sub_of_le hij]
  let V : ℕ → ℝ := fun k ↦ y k ⬝ᵥ (P (i + k) *ᵥ y k)
  have hV_decay : ∀ k < d, V (k + 1) ≤ ηBar ^ 2 * V k := by
    intro k hk
    have hik_lt : i + k < T := by omega
    have hik_le : i + k ≤ T := Nat.le_of_lt hik_lt
    have hdiff : 0 ≤ y k ⬝ᵥ ((P (i + k) - (F (i + k))ᵀ * P (i + k + 1) * F (i + k) - Q) *ᵥ y k) :=
      posSemidef_quad_nonneg (hstep (i + k) hik_lt) (y k)
    rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_transpose_mul_mul_mulVec, ← hysucc k hk] at hdiff
    have hVk1 : V (k + 1) = y (k + 1) ⬝ᵥ (P (i + k + 1) *ᵥ y (k + 1)) := by
      dsimp only [V]
      rw [← add_assoc]
    obtain ⟨hP_ge, _⟩ := hPt_bound (i + k) hik_le (y k)
    have hQ_le : lmin * (y k ⬝ᵥ y k) ≤ y k ⬝ᵥ (Q *ᵥ y k) :=
      hQ.isHermitian.minEigenvalue_mul_dotProduct_le (y k)
    have hV_nonneg : 0 ≤ V k :=
      (mul_nonneg hlmin_pos.le (dotProduct_self_star_nonneg _)).trans hP_ge
    have hyk_ge : V k / lmax ≤ y k ⬝ᵥ y k := (div_le_iff₀ hlmax_pos).mpr (by linarith)
    have hQ_ge : (lmin / lmax) * V k ≤ y k ⬝ᵥ (Q *ᵥ y k) := by
      calc (lmin / lmax) * V k = lmin * (V k / lmax) := by ring
        _ ≤ lmin * (y k ⬝ᵥ y k) := mul_le_mul_of_nonneg_left hyk_ge hlmin_pos.le
        _ ≤ y k ⬝ᵥ (Q *ᵥ y k) := hQ_le
    rw [hVk1, hη_sq]
    dsimp only [V] at hQ_ge ⊢
    linarith
  have hV_ind : ∀ k ≤ d, V k ≤ (ηBar ^ 2) ^ k * V 0 := by
    intro k hkd
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < d := Nat.lt_of_succ_le hkd
      calc V (k + 1) ≤ ηBar ^ 2 * V k := hV_decay k hk_lt
        _ ≤ ηBar ^ 2 * ((ηBar ^ 2) ^ k * V 0) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk_lt)) (sq_nonneg ηBar)
        _ = (ηBar ^ 2) ^ (k + 1) * V 0 := by rw [pow_succ']; ring
  have hVd_le : lmin * (y d ⬝ᵥ y d) ≤ (ηBar ^ 2) ^ d * (lmax * (x ⬝ᵥ x)) := by
    obtain ⟨hlow_d, _⟩ := hPt_bound (i + d) (by omega) (y d)
    obtain ⟨_, hhigh_0⟩ := hPt_bound (i + 0) (by omega) (y 0)
    calc lmin * (y d ⬝ᵥ y d) ≤ V d := hlow_d
      _ ≤ (ηBar ^ 2) ^ d * V 0 := hV_ind d le_rfl
      _ ≤ (ηBar ^ 2) ^ d * (lmax * (x ⬝ᵥ x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg ηBar) d)
          simpa only [V, hy0] using hhigh_0
  have hyd_sq : y d ⬝ᵥ y d ≤ (τBar * ηBar ^ d) ^ 2 * (x ⬝ᵥ x) := by
    have hdiv := (le_div_iff₀' hlmin_pos).mpr hVd_le
    have hpow : (ηBar ^ 2) ^ d = (ηBar ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    calc y d ⬝ᵥ y d ≤ ((ηBar ^ 2) ^ d * (lmax * (x ⬝ᵥ x))) / lmin := hdiv
      _ = (lmax / lmin) * (ηBar ^ 2) ^ d * (x ⬝ᵥ x) := by ring
      _ = τBar ^ 2 * (ηBar ^ d) ^ 2 * (x ⬝ᵥ x) := by rw [hτ_sq, hpow]
      _ = (τBar * ηBar ^ d) ^ 2 * (x ⬝ᵥ x) := by ring
  rw [Matrix.toEuclideanCLM_toLp, ← hyd, norm_toLp_eq_sqrt_dotProduct,
    norm_toLp_eq_sqrt_dotProduct]
  calc √(y d ⬝ᵥ y d) ≤ √((τBar * ηBar ^ d) ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hyd_sq
    _ = √((τBar * ηBar ^ d) ^ 2) * √(x ⬝ᵥ x) := Real.sqrt_mul (sq_nonneg _) _
    _ = (τBar * ηBar ^ d) * √(x ⬝ᵥ x) := by
        rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hη_nonneg d))]

end FiniteHorizonExponentialStability

/-! ### Finite-horizon offline optimal LQR controller and cost-to-go -/

section FiniteOfflineLQR

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Backward Riccati matrix sequence $P_t = \mathrm{riccatiIter}\ A\ B\ Q\ R\ Q_T\ (T - t)$ for
$t \le T$, and $0$ otherwise (`main.tex:456`). -/
noncomputable def riccatiBackwardSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T t : ℕ) : Matrix n n ℝ :=
  if t ≤ T then Matrix.riccatiIter A B Q R QT (T - t) else 0

omit [DecidableEq n] in
/-- Evaluates `riccatiBackwardSeq` at $t = T$. -/
@[simp]
lemma riccatiBackwardSeq_self (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ) :
    riccatiBackwardSeq A B Q R QT T T = QT := by
  simp [riccatiBackwardSeq]

omit [DecidableEq n] in
/-- Backward step for `riccatiBackwardSeq` when $t < T$. -/
lemma riccatiBackwardSeq_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) {T t : ℕ} (ht : t < T) :
    riccatiBackwardSeq A B Q R QT T t =
      Matrix.riccatiStep A B Q R (riccatiBackwardSeq A B Q R QT T (t + 1)) := by
  have hle : t ≤ T := Nat.le_of_lt ht
  have hle1 : t + 1 ≤ T := ht
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  simp [riccatiBackwardSeq, hle, hle1, hsub]

omit [DecidableEq n] in
/-- Positivity/semidefiniteness of `riccatiBackwardSeq`. -/
lemma posSemidef_riccatiBackwardSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (T t : ℕ) :
    (riccatiBackwardSeq A B Q R QT T t).PosSemidef := by
  by_cases ht : t ≤ T
  · simp only [riccatiBackwardSeq, ht, ↓reduceIte]
    exact Matrix.posSemidef_riccatiIter A B hQ hR hQT _
  · simp only [riccatiBackwardSeq, ht, ↓reduceIte]
    exact Matrix.PosSemidef.zero

/-- Finite-horizon LQR state-feedback gain sequence $K_t = (R + B^\top P_{t+1} B)^{-1} B^\top
P_{t+1} A$ for $t < T$, and $0$ otherwise (`main.tex:456`). -/
noncomputable def lqrGainFiniteSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T t : ℕ) : Matrix m n ℝ :=
  if t < T then
    Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1))
  else 0

omit [DecidableEq n] in
/-- Evaluates `lqrGainFiniteSeq` for $t < T$. -/
@[simp]
lemma lqrGainFiniteSeq_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) {T t : ℕ} (ht : t < T) :
    lqrGainFiniteSeq A B Q R QT T t =
      Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)) := by
  simp [lqrGainFiniteSeq, ht]

/-- Finite-horizon closed-loop LQR transition sequence $F_t = A - B K_t$ (`main.tex:456`). -/
noncomputable def lqrClosedLoopFiniteSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T t : ℕ) : Matrix n n ℝ :=
  A - B * lqrGainFiniteSeq A B Q R QT T t

omit [DecidableEq n] in
/-- Definitional formula for `lqrClosedLoopFiniteSeq`. -/
theorem lqrClosedLoopFiniteSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T t : ℕ) :
    lqrClosedLoopFiniteSeq A B Q R QT T t = A - B * lqrGainFiniteSeq A B Q R QT T t := by
  unfold lqrClosedLoopFiniteSeq; rfl

/-- When $Q \succ 0, R \succ 0, Q_T - Q \succeq 0$, and $P_t \preceq \bar{P}'$ for all $t \le T$,
the finite-horizon LQR closed-loop transition matrix $\Phi(j, i)$ satisfies the exponential decay
bound $\|\Phi(j, i)\| \le \bar{\tau} \bar{\eta}^{j - i}$ (`main.tex:487`). -/
theorem norm_stateTransition_lqr_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {T : ℕ}
    (hhigh : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    0 ≤ ηBar ∧ ηBar < 1 ∧
      ∀ {i j : ℕ}, i ≤ j → j ≤ T →
        ‖stateTransition (lqrClosedLoopFiniteSeq A B Q R QT T) j i‖ ≤ τBar * ηBar ^ (j - i) := by
  have hQT_psd : QT.PosSemidef := by
    have hsum := hQT.add hQ.posSemidef
    simpa only [sub_add_cancel] using hsum
  have hstep : ∀ t < T,
      (riccatiBackwardSeq A B Q R QT T t -
        (lqrClosedLoopFiniteSeq A B Q R QT T t)ᵀ *
          riccatiBackwardSeq A B Q R QT T (t + 1) *
          lqrClosedLoopFiniteSeq A B Q R QT T t - Q).PosSemidef := by
    intro t ht
    rw [riccatiBackwardSeq_of_lt A B Q R QT ht]
    have hP1 := posSemidef_riccatiBackwardSeq A B hQ.posSemidef hR hQT_psd T (t + 1)
    rw [Matrix.riccatiStep_eq_joseph A B hQ.posSemidef hR hP1]
    simp only [lqrClosedLoopFiniteSeq, lqrGainFiniteSeq_of_lt A B Q R QT ht]
    have heq :
        Q + (Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)))ᵀ * R *
            Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)) +
          (A - B * Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)))ᵀ *
            riccatiBackwardSeq A B Q R QT T (t + 1) *
            (A - B * Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1))) -
          (A - B * Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)))ᵀ *
            riccatiBackwardSeq A B Q R QT T (t + 1) *
            (A - B * Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1))) - Q =
        (Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)))ᵀ * R *
          Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (t + 1)) := by
      abel
    rw [heq]
    exact posSemidef_transpose_mul_mul _ hR.posSemidef
  have hlow : ∀ t ≤ T, (riccatiBackwardSeq A B Q R QT T t - Q).PosSemidef := by
    intro t ht
    by_cases heqT : t = T
    · subst heqT
      simpa only [riccatiBackwardSeq_self] using hQT
    · have htlt : t < T := Nat.lt_of_le_of_ne ht heqT
      have hs := hstep t htlt
      have hquad :
          ((lqrClosedLoopFiniteSeq A B Q R QT T t)ᵀ *
            riccatiBackwardSeq A B Q R QT T (t + 1) *
            lqrClosedLoopFiniteSeq A B Q R QT T t).PosSemidef :=
        posSemidef_transpose_mul_mul _
          (posSemidef_riccatiBackwardSeq A B hQ.posSemidef hR hQT_psd T (t + 1))
      have hsum := hs.add hquad
      have hsub :
          riccatiBackwardSeq A B Q R QT T t -
            (lqrClosedLoopFiniteSeq A B Q R QT T t)ᵀ *
              riccatiBackwardSeq A B Q R QT T (t + 1) *
              lqrClosedLoopFiniteSeq A B Q R QT T t - Q +
            (lqrClosedLoopFiniteSeq A B Q R QT T t)ᵀ *
              riccatiBackwardSeq A B Q R QT T (t + 1) *
              lqrClosedLoopFiniteSeq A B Q R QT T t =
          riccatiBackwardSeq A B Q R QT T t - Q := by
        abel
      rwa [hsub] at hsum
  exact norm_stateTransition_le_of_lyapunov_ineq hQ hPbar hstep hlow hhigh

/-- Auxiliary disturbance-preview vector $\underline{G}_i = \sum_{j=0}^{T-i-1}
\Phi(i+j+1, i+1)^\top P_{i+j+1} w_{i+j}$ (`main.tex:463`). -/
noncomputable def offlineGFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (w : ℕ → n → ℝ) (i : ℕ) : n → ℝ :=
  ∑ j ∈ Finset.range (T - i),
    (stateTransition (lqrClosedLoopFiniteSeq A B Q R QT T) (i + j + 1) (i + 1))ᵀ *ᵥ
      (riccatiBackwardSeq A B Q R QT T (i + j + 1) *ᵥ w (i + j))

/-- Definitional formula for `offlineGFinite`. -/
theorem offlineGFinite_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (w : ℕ → n → ℝ) (i : ℕ) :
    offlineGFinite A B Q R QT T w i =
      ∑ j ∈ Finset.range (T - i),
        (stateTransition (lqrClosedLoopFiniteSeq A B Q R QT T) (i + j + 1) (i + 1))ᵀ *ᵥ
          (riccatiBackwardSeq A B Q R QT T (i + j + 1) *ᵥ w (i + j)) := by
  unfold offlineGFinite; rfl

/-- Disturbance feedforward gain matrix $K_{t,i}^w = (R + B^\top P_{t+1} B)^{-1} B^\top
\Phi(t+i+1, t+1)^\top P_{t+i+1}$ (`main.tex:454`). -/
noncomputable def offlineGainWFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T t i : ℕ) : Matrix m n ℝ :=
  (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (t + 1)))⁻¹ * Bᵀ *
    (stateTransition (lqrClosedLoopFiniteSeq A B Q R QT T) (t + i + 1) (t + 1))ᵀ *
    riccatiBackwardSeq A B Q R QT T (t + i + 1)

/-- Finite-horizon offline optimal LQR state-disturbance feedback map (`main.tex:449`):
$u_t^\star(x) = -K_t x - (R + B^\top P_{t+1} B)^{-1} B^\top \underline{G}_t(w)$ for $t < T$. -/
noncomputable def offlineOptimalFeedbackFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (w : ℕ → n → ℝ) (t : ℕ) (x : n → ℝ) : m → ℝ :=
  if t < T then
    -(lqrGainFiniteSeq A B Q R QT T t *ᵥ x +
      (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (t + 1)))⁻¹ *ᵥ
        (Bᵀ *ᵥ offlineGFinite A B Q R QT T w t))
  else 0

/-- Agreement of `offlineOptimalFeedbackFinite` with the explicit sum
$-K_t x - \sum_{i=0}^{T-t-1} K_{t,i}^w w_{t+i}$ (`main.tex:449`). -/
theorem offlineOptimalFeedbackFinite_eq_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) {T t : ℕ} (ht : t < T)
    (w : ℕ → n → ℝ) (x : n → ℝ) :
    offlineOptimalFeedbackFinite A B Q R QT T w t x =
      -(lqrGainFiniteSeq A B Q R QT T t *ᵥ x +
        ∑ i ∈ Finset.range (T - t), offlineGainWFinite A B Q R QT T t i *ᵥ w (t + i)) := by
  simp only [offlineOptimalFeedbackFinite, ht, ↓reduceIte, offlineGFinite, offlineGainWFinite,
    mulVec_sum, Matrix.mul_assoc, mulVec_mulVec]

/-- Finite-horizon offline optimal LQR state trajectory $x_t^\star$ (`main.tex:167, 449`). -/
noncomputable def offlineOptimalTrajectoryFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ :=
  feedbackTrajectoryFrom A B (offlineOptimalFeedbackFinite A B Q R QT T w) 0 x₀ w

/-- Finite-horizon offline optimal LQR control sequence $u_t^\star$ (`main.tex:449`). -/
noncomputable def offlineOptimalControlFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → m → ℝ :=
  feedbackControl A B (offlineOptimalFeedbackFinite A B Q R QT T w) 0 x₀ w

/-- Finite-horizon constant cost-to-go scalar $q_i$ for the offline optimal controller
(`main.tex:461`):
$q_i = \sum_{j=0}^{T-i-1} (w_{i+j}^\top v_{i+j+1} + w_{i+j}^\top P_{i+j+1} w_{i+j} -
\underline{G}_{i+j}^\top H_{i+j} \underline{G}_{i+j})$. -/
noncomputable def offlineCostToGoConstFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ)
    (w : ℕ → n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (T - i),
    (w (i + j) ⬝ᵥ
        costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + j + 1) +
      w (i + j) ⬝ᵥ (riccatiBackwardSeq A B Q R QT T (i + j + 1) *ᵥ w (i + j)) -
      offlineGFinite A B Q R QT T w (i + j) ⬝ᵥ
        (lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + j + 1)) *ᵥ
          offlineGFinite A B Q R QT T w (i + j)))

/-- At $i = T$, `offlineCostToGoConstFinite` vanishes. -/
@[simp]
lemma offlineCostToGoConstFinite_self (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ) (w : ℕ → n → ℝ) :
    offlineCostToGoConstFinite A B Q R QT T w T = 0 := by
  simp [offlineCostToGoConstFinite]

/-- Backward recursion `q_i = q_{i+1} + w_iᵀ v_{i+1} + w_iᵀ P_{i+1} w_i - G_iᵀ H_i G_i` for
$i < T$ (`main.tex:461`). -/
lemma offlineCostToGoConstFinite_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) {T i : ℕ} (hi : i < T)
    (w : ℕ → n → ℝ) :
    offlineCostToGoConstFinite A B Q R QT T w i =
      offlineCostToGoConstFinite A B Q R QT T w (i + 1) +
        w i ⬝ᵥ costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + 1) +
        w i ⬝ᵥ (riccatiBackwardSeq A B Q R QT T (i + 1) *ᵥ w i) -
        offlineGFinite A B Q R QT T w i ⬝ᵥ
          (lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ
            offlineGFinite A B Q R QT T w i) := by
  have hsub : T - i = (T - (i + 1)) + 1 := by omega
  simp only [offlineCostToGoConstFinite, hsub, Finset.sum_range_succ', Nat.add_zero]
  have hshift :
      ∑ k ∈ Finset.range (T - (i + 1)),
        (w (i + (k + 1)) ⬝ᵥ
            costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + (k + 1) + 1) +
          w (i + (k + 1)) ⬝ᵥ
            (riccatiBackwardSeq A B Q R QT T (i + (k + 1) + 1) *ᵥ w (i + (k + 1))) -
          offlineGFinite A B Q R QT T w (i + (k + 1)) ⬝ᵥ
            (lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + (k + 1) + 1)) *ᵥ
              offlineGFinite A B Q R QT T w (i + (k + 1)))) =
      ∑ k ∈ Finset.range (T - (i + 1)),
        (w (i + 1 + k) ⬝ᵥ
            costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + 1 + k + 1) +
          w (i + 1 + k) ⬝ᵥ (riccatiBackwardSeq A B Q R QT T (i + 1 + k + 1) *ᵥ w (i + 1 + k)) -
          offlineGFinite A B Q R QT T w (i + 1 + k) ⬝ᵥ
            (lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1 + k + 1)) *ᵥ
              offlineGFinite A B Q R QT T w (i + 1 + k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : i + (k + 1) = i + 1 + k := by omega
    simp only [hidx]
  rw [hshift]
  ring

omit [DecidableEq n] [DecidableEq m] in
private lemma costToGo_step_of_lt
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ}
    {i T : ℕ} (hi : i < T) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    costToGo Q R QT i T x u =
      x i ⬝ᵥ (Q *ᵥ x i) + u i ⬝ᵥ (R *ᵥ u i) + costToGo Q R QT (i + 1) T x u := by
  simp only [costToGo_def]
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

omit [DecidableEq n] in
private lemma lyapunovBackwardIter_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (T i : ℕ) (hi : i ≤ T) :
    lyapunovBackwardIter A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T i =
      riccatiBackwardSeq A B Q R QT T i := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have hit : i = T := by omega
    subst hit
    simp
  | succ k ih =>
    have hilt : i < T := by omega
    rw [lyapunovBackwardIter_of_lt A B Q R QT _ T hilt,
      ih (i + 1) (by omega) (by omega),
      riccatiBackwardSeq_of_lt A B Q R QT hilt,
      lqrGainFiniteSeq_of_lt A B Q R QT hilt]
    have hP1 := posSemidef_riccatiBackwardSeq A B hQ hR hQT T (i + 1)
    rw [Matrix.riccatiStep_eq_joseph A B hQ hR hP1]
    abel

private lemma two_smul_offlineGFinite_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) {T i : ℕ} (hi : i < T) (w : ℕ → n → ℝ) :
    (2 : ℝ) • offlineGFinite A B Q R QT T w i =
      (2 : ℝ) • (riccatiBackwardSeq A B Q R QT T (i + 1) *ᵥ w i) +
        costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + 1) := by
  have hsub : T - i = (T - (i + 1)) + 1 := by omega
  simp only [offlineGFinite, hsub, Finset.sum_range_succ', Nat.add_zero, stateTransition_self,
    Matrix.transpose_one, Matrix.one_mulVec, smul_add]
  rw [add_comm]
  congr 1
  rw [costToGoLinearFinite_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < T - (i + 1) := Finset.mem_range.mp hk
  have hidx1 : i + (k + 1) + 1 = i + 1 + k + 1 := by omega
  have hidx2 : i + (k + 1) = i + 1 + k := by omega
  have hle : i + 1 + k + 1 ≤ T := by omega
  have hF_fun : lqrClosedLoopFiniteSeq A B Q R QT T =
      fun t ↦ A - B * lqrGainFiniteSeq A B Q R QT T t := rfl
  rw [hF_fun, hidx1, hidx2, lyapunovBackwardIter_lqr_eq A B hQ hR hQT T (i + 1 + k + 1) hle]

private lemma transpose_closedLoop_mulVec_offlineGFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) {T i : ℕ} (hi : i < T) (w : ℕ → n → ℝ) :
    (2 : ℝ) • ((lqrClosedLoopFiniteSeq A B Q R QT T i)ᵀ *ᵥ offlineGFinite A B Q R QT T w i) =
      costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w i := by
  rw [costToGoLinearFinite_of_lt A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w hi,
    lyapunovBackwardIter_lqr_eq A B hQ hR hQT T (i + 1) hi,
    ← mulVec_smul, two_smul_offlineGFinite_eq A B hQ hR hQT hi w]
  rfl

omit [DecidableEq n] in
/-- Single-step completion-of-squares algebraic identity for the offline LQR value function. -/
theorem offline_single_step_completion
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {P1 : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hP1 : P1.PosSemidef)
    (x w v1 G : n → ℝ) (u : m → ℝ) (q1 : ℝ)
    (h2G : (2 : ℝ) • G = (2 : ℝ) • (P1 *ᵥ w) + v1) :
    let K := Matrix.lqrGain A B R P1
    let F := A - B * K
    let S := Matrix.lqrControlHessian B R P1
    let uStar := -(K *ᵥ x + S⁻¹ *ᵥ (Bᵀ *ᵥ G))
    let q0 := q1 + w ⬝ᵥ v1 + w ⬝ᵥ (P1 *ᵥ w) - G ⬝ᵥ (lqrQuadCoupling B R P1 *ᵥ G)
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      (A *ᵥ x + B *ᵥ u + w) ⬝ᵥ (P1 *ᵥ (A *ᵥ x + B *ᵥ u + w)) +
      (A *ᵥ x + B *ᵥ u + w) ⬝ᵥ v1 + q1 =
    x ⬝ᵥ (Matrix.riccatiStep A B Q R P1 *ᵥ x) +
      x ⬝ᵥ ((2 : ℝ) • (Fᵀ *ᵥ G)) + q0 +
      (u - uStar) ⬝ᵥ (S *ᵥ (u - uStar)) := by
  intro K F S uStar q0
  have hS_unit : IsUnit S := Matrix.isUnit_lqrControlHessian B hR hP1
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_symm : S.IsSymm :=
    Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hP1.isHermitian.isSymm
  have hSinv_symm : S⁻¹.IsSymm :=
    (Matrix.posDef_inv_lqrControlHessian B hR hP1).isHermitian.isSymm
  have hSK : S * K = Bᵀ * P1 * A := Matrix.lqrControlHessian_mul_lqrGain A B hS_unit
  have hKS : Kᵀ * S = Aᵀ * P1 * B := by
    have h1 := congrArg Matrix.transpose hSK
    rw [transpose_mul, hS_symm.eq, transpose_mul, transpose_mul, hP1.isHermitian.isSymm.eq,
      transpose_transpose, ← Matrix.mul_assoc] at h1
    exact h1
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hP0 : Matrix.riccatiStep A B Q R P1 = Q + Aᵀ * P1 * A - Kᵀ * S * K := by
    rw [Matrix.riccatiStep_def, ← hKS, Matrix.mul_assoc (Kᵀ * S) S⁻¹, Matrix.mul_assoc Kᵀ S _,
      ← Matrix.mul_assoc S S⁻¹, hSSinv, Matrix.one_mul, ← hSK, ← Matrix.mul_assoc]
  have hv_half : P1 *ᵥ w + (1 / 2 : ℝ) • v1 = G := by
    have h1 := congrArg ((1 / 2 : ℝ) • ·) h2G
    simp only [smul_add, smul_smul] at h1
    norm_num at h1
    exact h1.symm
  have h_quad_u :
      (u - uStar) ⬝ᵥ (S *ᵥ (u - uStar)) =
        u ⬝ᵥ (S *ᵥ u) - 2 * (u ⬝ᵥ (S *ᵥ uStar)) + uStar ⬝ᵥ (S *ᵥ uStar) := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    have hsym_dot : uStar ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (S *ᵥ uStar) := by
      rw [dotProduct_mulVec uStar S u, ← hS_symm.eq, vecMul_transpose, dotProduct_comm]
      rw [hS_symm.eq]
    rw [hsym_dot]
    ring
  have hSuStar : S *ᵥ uStar = -(Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x) + G)) := by
    dsimp only [uStar]
    rw [mulVec_neg, mulVec_add, mulVec_mulVec, hSK, mulVec_mulVec, hSSinv, Matrix.one_mulVec,
      Matrix.mul_assoc Bᵀ P1 A, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  have huStar_quad :
      uStar ⬝ᵥ (S *ᵥ uStar) =
        x ⬝ᵥ ((Kᵀ * S * K) *ᵥ x) +
          2 * (x ⬝ᵥ ((Kᵀ * Bᵀ) *ᵥ G)) +
          G ⬝ᵥ (lqrQuadCoupling B R P1 *ᵥ G) := by
    have hleft : uStar = -(K *ᵥ x + S⁻¹ *ᵥ (Bᵀ *ᵥ G)) := rfl
    rw [hleft, hSuStar, mulVec_add]
    simp only [neg_dotProduct, add_dotProduct, dotProduct_neg, dotProduct_add]
    have h1 : (K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x))) = x ⬝ᵥ ((Kᵀ * S * K) *ᵥ x) := by
      rw [dotProduct_transpose_mul_mul_mulVec]
      conv_rhs => rw [mulVec_mulVec, hSK, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have h2 : (K *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ G) = x ⬝ᵥ ((Kᵀ * Bᵀ) *ᵥ G) := by
      conv_rhs => rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have h3 : (S⁻¹ *ᵥ (Bᵀ *ᵥ G)) ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x))) = x ⬝ᵥ ((Kᵀ * Bᵀ) *ᵥ G) := by
      have hB : Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x)) = S *ᵥ (K *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← hSK, ← mulVec_mulVec]
      have hsym_S : (S⁻¹ *ᵥ (Bᵀ *ᵥ G)) ⬝ᵥ (S *ᵥ (K *ᵥ x)) =
          (K *ᵥ x) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ (Bᵀ *ᵥ G))) := by
        rw [dotProduct_mulVec]
        conv_lhs => arg 1; arg 2; rw [← hS_symm.eq]
        rw [vecMul_transpose, dotProduct_comm]
      rw [hB, hsym_S, mulVec_mulVec, hSSinv, Matrix.one_mulVec, h2]
    have h4 : (S⁻¹ *ᵥ (Bᵀ *ᵥ G)) ⬝ᵥ (Bᵀ *ᵥ G) = G ⬝ᵥ (lqrQuadCoupling B R P1 *ᵥ G) := by
      have hH : lqrQuadCoupling B R P1 = (Bᵀ)ᵀ * S⁻¹ * Bᵀ := by
        rw [lqrQuadCoupling_def, transpose_transpose]
      rw [dotProduct_comm, hH, dotProduct_transpose_mul_mul_mulVec]
    rw [h1, h2, h3, h4]
    ring
  have hSu_expand :
      u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (P1 *ᵥ (B *ᵥ u)) := by
    dsimp only [S]
    rw [Matrix.lqrControlHessian_def, add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec]
  have hP1_expand :
      (A *ᵥ x + B *ᵥ u + w) ⬝ᵥ (P1 *ᵥ (A *ᵥ x + B *ᵥ u + w)) =
        x ⬝ᵥ ((Aᵀ * P1 * A) *ᵥ x) +
          (B *ᵥ u) ⬝ᵥ (P1 *ᵥ (B *ᵥ u)) +
          w ⬝ᵥ (P1 *ᵥ w) +
          2 * (u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x)))) +
          2 * (u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ w))) +
          2 * (x ⬝ᵥ (Aᵀ *ᵥ (P1 *ᵥ w))) := by
    have hsym_P1 : ∀ a b : n → ℝ, a ⬝ᵥ (P1 *ᵥ b) = b ⬝ᵥ (P1 *ᵥ a) := by
      intro a b
      calc a ⬝ᵥ (P1 *ᵥ b) = (a ᵥ* P1) ⬝ᵥ b := dotProduct_mulVec a P1 b
        _ = (a ᵥ* P1ᵀ) ⬝ᵥ b := by rw [hP1.isHermitian.isSymm.eq]
        _ = b ⬝ᵥ (P1 *ᵥ a) := by rw [vecMul_transpose, dotProduct_comm]
    have hAB : (A *ᵥ x) ⬝ᵥ (P1 *ᵥ (B *ᵥ u)) = u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x))) := by
      rw [hsym_P1, dotProduct_mulVec u Bᵀ, vecMul_transpose]
    have hBA : (B *ᵥ u) ⬝ᵥ (P1 *ᵥ (A *ᵥ x)) = u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ (A *ᵥ x))) := by
      rw [dotProduct_mulVec u Bᵀ, vecMul_transpose]
    have hwB : w ⬝ᵥ (P1 *ᵥ (B *ᵥ u)) = u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ w)) := by
      rw [hsym_P1, dotProduct_mulVec u Bᵀ, vecMul_transpose]
    have hBw : (B *ᵥ u) ⬝ᵥ (P1 *ᵥ w) = u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ w)) := by
      rw [dotProduct_mulVec u Bᵀ, vecMul_transpose]
    have hAw : (A *ᵥ x) ⬝ᵥ (P1 *ᵥ w) = x ⬝ᵥ (Aᵀ *ᵥ (P1 *ᵥ w)) := by
      rw [dotProduct_mulVec x Aᵀ, vecMul_transpose]
    have hwA : w ⬝ᵥ (P1 *ᵥ (A *ᵥ x)) = x ⬝ᵥ (Aᵀ *ᵥ (P1 *ᵥ w)) := by
      rw [hsym_P1, hAw]
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    rw [hAB, hBA, hwB, hBw, hAw, hwA, dotProduct_transpose_mul_mul_mulVec]
    ring
  have hv1_expand :
      (A *ᵥ x + B *ᵥ u + w) ⬝ᵥ v1 =
        2 * (x ⬝ᵥ (Aᵀ *ᵥ ((1 / 2 : ℝ) • v1))) +
          2 * (u ⬝ᵥ (Bᵀ *ᵥ ((1 / 2 : ℝ) • v1))) +
          w ⬝ᵥ v1 := by
    simp only [add_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec, vecMul_transpose]
    ring
  have hG_u :
      u ⬝ᵥ (Bᵀ *ᵥ (P1 *ᵥ w)) + u ⬝ᵥ (Bᵀ *ᵥ ((1 / 2 : ℝ) • v1)) = u ⬝ᵥ (Bᵀ *ᵥ G) := by
    rw [← dotProduct_add, ← mulVec_add, hv_half]
  have hG_x :
      x ⬝ᵥ (Aᵀ *ᵥ (P1 *ᵥ w)) + x ⬝ᵥ (Aᵀ *ᵥ ((1 / 2 : ℝ) • v1)) = x ⬝ᵥ (Aᵀ *ᵥ G) := by
    rw [← dotProduct_add, ← mulVec_add, hv_half]
  have hF_x :
      x ⬝ᵥ ((2 : ℝ) • (Fᵀ *ᵥ G)) =
        2 * (x ⬝ᵥ (Aᵀ *ᵥ G)) - 2 * (x ⬝ᵥ ((Kᵀ * Bᵀ) *ᵥ G)) := by
    dsimp only [F]
    rw [transpose_sub, transpose_mul, sub_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    ring
  have hP0_x :
      x ⬝ᵥ (Matrix.riccatiStep A B Q R P1 *ᵥ x) =
        x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Aᵀ * P1 * A) *ᵥ x) - x ⬝ᵥ ((Kᵀ * S * K) *ᵥ x) := by
    rw [hP0, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
  rw [h_quad_u, hSu_expand, huStar_quad, hP1_expand, hv1_expand, hF_x, hP0_x]
  rw [hSuStar, dotProduct_neg, mulVec_add, dotProduct_add]
  dsimp only [q0]
  linarith [hG_u, hG_x]

/-- **Completion-of-squares expansion of finite-horizon cost-to-go (`main.tex:447-464`)**:
for any control sequence $u$ and $i \le T$,
$J_i^T(u, w; x_i) = x_i^\top P_i x_i + x_i^\top v_i + q_i +
\sum_{t=i}^{T-1} (u_t - u_t^\star(x_t))^\top (R + B^\top P_{t+1} B) (u_t - u_t^\star(x_t))$. -/
theorem costToGo_eq_offlineQuadratic_add_excess (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (T : ℕ) (w : ℕ → n → ℝ) {i : ℕ} (hi : i ≤ T)
    (x : ℕ → n → ℝ) (uCtrl : ℕ → m → ℝ)
    (hx : ∀ t < T, x (t + 1) = A *ᵥ x t + B *ᵥ uCtrl t + w t) :
    costToGo Q R QT i T x uCtrl =
      x i ⬝ᵥ (riccatiBackwardSeq A B Q R QT T i *ᵥ x i) +
        x i ⬝ᵥ costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w i +
        offlineCostToGoConstFinite A B Q R QT T w i +
        ∑ t ∈ Finset.Ico i T,
          (uCtrl t - offlineOptimalFeedbackFinite A B Q R QT T w t (x t)) ⬝ᵥ
            (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (t + 1)) *ᵥ
              (uCtrl t - offlineOptimalFeedbackFinite A B Q R QT T w t (x t))) := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have hit : i = T := by omega
    subst hit
    simp [costToGo_self]
  | succ k ih =>
    have hilt : i < T := by omega
    rw [costToGo_step_of_lt hilt x uCtrl, ih (by omega) (by omega), hx i hilt,
      Finset.sum_eq_sum_Ico_succ_bot hilt]
    have hP1 := posSemidef_riccatiBackwardSeq A B hQ hR hQT T (i + 1)
    have hstep := offline_single_step_completion A B Q hR hP1 (x i) (w i)
      (costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + 1))
      (offlineGFinite A B Q R QT T w i) (uCtrl i)
      (offlineCostToGoConstFinite A B Q R QT T w (i + 1))
      (two_smul_offlineGFinite_eq A B hQ hR hQT hilt w)
    dsimp only at hstep
    rw [riccatiBackwardSeq_of_lt A B Q R QT hilt,
      ← transpose_closedLoop_mulVec_offlineGFinite A B hQ hR hQT hilt w,
      offlineCostToGoConstFinite_of_lt A B Q R QT hilt w]
    have hu_eq :
        offlineOptimalFeedbackFinite A B Q R QT T w i (x i) =
          -(Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ x i +
            (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (i + 1)))⁻¹ *ᵥ
              (Bᵀ *ᵥ offlineGFinite A B Q R QT T w i)) := by
      simp [offlineOptimalFeedbackFinite, hilt]
    have hF_eq : lqrClosedLoopFiniteSeq A B Q R QT T i =
        A - B * Matrix.lqrGain A B R (riccatiBackwardSeq A B Q R QT T (i + 1)) := by
      simp [lqrClosedLoopFiniteSeq, hilt]
    rw [← hu_eq] at hstep
    rw [hF_eq]
    linarith [hstep]

/-- **Finite-horizon offline optimal quadratic cost (`main.tex:456-462`)**:
$J^T(u^\star, w; x_0) = x_0^\top P_0 x_0 + x_0^\top v_0 + q_0$. -/
theorem finiteHorizonCost_offlineOptimalControl_eq_quadratic (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    finiteHorizonCost A B Q R QT T x₀ (offlineOptimalControlFinite A B Q R QT T x₀ w) w =
      x₀ ⬝ᵥ (riccatiBackwardSeq A B Q R QT T 0 *ᵥ x₀) +
        x₀ ⬝ᵥ costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w 0 +
        offlineCostToGoConstFinite A B Q R QT T w 0 := by
  let xStar := disturbedTrajectory A B x₀ (offlineOptimalControlFinite A B Q R QT T x₀ w) w
  have hx_eq : ∀ t : ℕ, xStar t = offlineOptimalTrajectoryFinite A B Q R QT T x₀ w t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only [xStar] at ih ⊢
      rw [disturbedTrajectory_succ, ih]
      simp only [offlineOptimalControlFinite, offlineOptimalTrajectoryFinite,
        feedbackControl_apply, feedbackTrajectoryFrom_succ, Nat.zero_add, Nat.sub_zero]
  have hu_eq : ∀ t : ℕ,
      offlineOptimalControlFinite A B Q R QT T x₀ w t =
        offlineOptimalFeedbackFinite A B Q R QT T w t (xStar t) := by
    intro t
    simp only [offlineOptimalControlFinite, feedbackControl_apply, Nat.sub_zero, hx_eq t,
      offlineOptimalTrajectoryFinite]
  have hmain := costToGo_eq_offlineQuadratic_add_excess A B hQ hR hQT T w (Nat.zero_le T)
    xStar (offlineOptimalControlFinite A B Q R QT T x₀ w)
    (fun t _ ↦ disturbedTrajectory_succ A B x₀ _ w t)
  have hfc : finiteHorizonCost A B Q R QT T x₀
      (offlineOptimalControlFinite A B Q R QT T x₀ w) w =
      costToGo Q R QT 0 T xStar (offlineOptimalControlFinite A B Q R QT T x₀ w) := by
    rw [finiteHorizonCost_def, costToGo_def, Nat.Ico_zero_eq_range]
  have hxStar0 : xStar 0 = x₀ := disturbedTrajectory_zero _ _ _ _ _
  rw [hfc, hmain, hxStar0]
  have hvanish :
      ∑ t ∈ Finset.Ico 0 T,
        (offlineOptimalControlFinite A B Q R QT T x₀ w t -
          offlineOptimalFeedbackFinite A B Q R QT T w t (xStar t)) ⬝ᵥ
          (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (t + 1)) *ᵥ
            (offlineOptimalControlFinite A B Q R QT T x₀ w t -
              offlineOptimalFeedbackFinite A B Q R QT T w t (xStar t))) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [hu_eq t, sub_self, zero_dotProduct]
  rw [hvanish, add_zero]

/-- **Global optimality of `offlineOptimalControlFinite` (`main.tex:166, 447`)**:
$\inf_u J^T(u, w; x_0) = J^T(u^\star, w; x_0)$. -/
theorem finOfflineOptimalCost_eq_offlineOptimalControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    finOfflineOptimalCost A B Q R QT T x₀ w =
      finiteHorizonCost A B Q R QT T x₀ (offlineOptimalControlFinite A B Q R QT T x₀ w) w := by
  have hle : ∀ u : ℕ → m → ℝ,
      finiteHorizonCost A B Q R QT T x₀ (offlineOptimalControlFinite A B Q R QT T x₀ w) w ≤
        finiteHorizonCost A B Q R QT T x₀ u w := by
    intro u
    rw [finiteHorizonCost_offlineOptimalControl_eq_quadratic A B hQ hR hQT T x₀ w]
    have hmain := costToGo_eq_offlineQuadratic_add_excess A B hQ hR hQT T w (Nat.zero_le T)
      (disturbedTrajectory A B x₀ u w) u
      (fun t _ ↦ disturbedTrajectory_succ A B x₀ u w t)
    have hfc : finiteHorizonCost A B Q R QT T x₀ u w =
        costToGo Q R QT 0 T (disturbedTrajectory A B x₀ u w) u := by
      rw [finiteHorizonCost_def, costToGo_def, Nat.Ico_zero_eq_range]
    rw [hfc, hmain, disturbedTrajectory_zero]
    have hnonneg :
        0 ≤ ∑ t ∈ Finset.Ico 0 T,
          (u t - offlineOptimalFeedbackFinite A B Q R QT T w t
              (disturbedTrajectory A B x₀ u w t)) ⬝ᵥ
            (Matrix.lqrControlHessian B R (riccatiBackwardSeq A B Q R QT T (t + 1)) *ᵥ
              (u t - offlineOptimalFeedbackFinite A B Q R QT T w t
                (disturbedTrajectory A B x₀ u w t))) := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      have hP1 := posSemidef_riccatiBackwardSeq A B hQ hR hQT T (t + 1)
      exact posSemidef_quad_nonneg
        (Matrix.posDef_lqrControlHessian B hR hP1).posSemidef _
    linarith
  rw [finOfflineOptimalCost_def]
  exact le_antisymm
    (ciInf_le ⟨finiteHorizonCost A B Q R QT T x₀
      (offlineOptimalControlFinite A B Q R QT T x₀ w) w,
      Set.forall_mem_range.mpr hle⟩ _)
    (le_ciInf hle)

end FiniteOfflineLQR

end Papers.arxiv_2203_16237

end
