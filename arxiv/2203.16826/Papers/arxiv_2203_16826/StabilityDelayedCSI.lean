module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Branka
   Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of Multiple Systems
   over Semi-Markov Fading Channels", arXiv:2203.16826 (v3), https://arxiv.org/abs/2203.16826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16826.StabilityCurrentCSI

import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Delayed Channel State Information Stability (Assumption 2, Theorem 2, and Remark 3)

This module formalizes the Section III Extension Scenario (Assumption 2 `\label{ass:pre-channel}`,
Theorem 2 `\label{theo:main1}`, `\label{eq:lambda_main}`, and Remark 3 `\label{coro:compare}`,
`draft_v1.tex:563-618`) of Wanchun Liu, Daniel E. Quevedo, Branka Vucetic, and Yonghui Li,
*"Stability Conditions for Remote State Estimation of Multiple Systems over Semi-Markov Fading
Channels"* (`arXiv:2203.16826v3`):

1. **Cyclic invariance and power-root identities for `Matrix.perronRoot`**:
   `perronRoot_mul_comm`, `perronRoot_pow_of_ne_zero`, and `perronRoot_pow_rpow_inv`.
2. **Delayed-CSI failure matrices, $\lambda_L$, $\lambda_\infty$, and Remark 3**:
   `delayedFailureMatrix`, `delayedFailureProd`, `delayedLambdaL`, `delayedLambdaInf`,
   entrywise domination $\tilde{\mathbf{M}}\mathbf{V}(\mathbf{v}^\star) \preccurlyeq
   \mathbf{E}(\mathbf{v})$, and Remark 3 (`remark3_criticalLambda_le_delayedLambdaL`,
   `remark3_criticalLambda_le_delayedLambdaInf`,
   `remark3_currentCSI_condition_of_delayedCSI_condition`).
3. **Theorem 2 (`\label{theo:main1}`, `\label{eq:lambda_main}`)**:
   both necessity (`theorem2_necessity`, via backward dynamic programming on `delayedCSIKernel`,
   Gelfand norm bound, Chapman–Kolmogorov decomposition, irreducible Cesàro convergence, and
   Lemma 1) and sufficiency (`theorem2_sufficiency`, via uniform boundedness for
   $\rho_{\max} < 1$ and periodic persistent serial scheduling for $\rho_{\max} \ge 1$) proving
   `theorem2_delayedCSI_stability_iff` on `StationarySchedulingPolicy`,
   `IsValidSchedulingAction`, and `IsAverageMeanSquareStable` for all $\rho_{\max} \ge 0$ under
   standard Lean axioms.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2203_16826

/-! ### 1. Cyclic Invariance and Power-Root Identities for `Matrix.perronRoot` -/

section PerronRootIdentities

variable {ι : Type*} [Fintype ι]

private theorem map_ofReal_pow_id [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private theorem map_ofReal_mul_id (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private theorem mul_pow_succ_eq_mul_pow_mul {R : Type*} [Monoid R] (a b : R) (k : ℕ) :
    (a * b) ^ (k + 1) = a * (b * a) ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ (a * b), ih, pow_succ (b * a)]; simp only [mul_assoc]

private theorem perronRoot_mul_le_swap (A B : Matrix ι ι ℝ) :
    (A * B).perronRoot ≤ (B * A).perronRoot := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius,
    map_ofReal_mul_id, map_ofReal_mul_id]
  set a : Matrix ι ι ℂ := A.map Complex.ofReal
  set b : Matrix ι ι ℂ := B.map Complex.ofReal
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  have hr0 : 0 < r := (gelfandRadius_nonneg (b * a)).trans_lt hr
  obtain ⟨D, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (b * a) hr
  refine gelfandRadius_le_of_bound (C := max ‖(1 : Matrix ι ι ℂ)‖ (‖a‖ * D * ‖b‖ * r⁻¹)) hr0.le
    fun n ↦ ?_
  rcases n with _ | k
  · simp only [pow_zero, mul_one]; exact le_max_left _ _
  · rw [mul_pow_succ_eq_mul_pow_mul a b k]
    have h1 : ‖a * (b * a) ^ k * b‖ ≤ ‖a‖ * (D * r ^ k) * ‖b‖ :=
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg b))).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound k) (norm_nonneg a)) (norm_nonneg b))
    have h2 : ‖a‖ * (D * r ^ k) * ‖b‖ = (‖a‖ * D * ‖b‖ * r⁻¹) * r ^ (k + 1) := by
      rw [pow_succ, show (‖a‖ * D * ‖b‖ * r⁻¹) * (r ^ k * r) =
        ‖a‖ * (D * r ^ k) * ‖b‖ * (r⁻¹ * r) from by ring, inv_mul_cancel₀ hr0.ne', mul_one]
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Cyclic invariance of the real Perron root**: $\rho(\mathbf{A}\mathbf{B}) =
\rho(\mathbf{B}\mathbf{A})$ for any real square matrices $\mathbf{A}, \mathbf{B}$. -/
theorem perronRoot_mul_comm (A B : Matrix ι ι ℝ) :
    (A * B).perronRoot = (B * A).perronRoot :=
  le_antisymm (perronRoot_mul_le_swap A B) (perronRoot_mul_le_swap B A)

/-- For any real square matrix $\mathbf{X}$ and positive integer $L \ge 1$,
$\rho(\mathbf{X}^L) = \rho(\mathbf{X})^L$. -/
theorem perronRoot_pow_of_ne_zero [DecidableEq ι] (X : Matrix ι ι ℝ) {L : ℕ} (hL : L ≠ 0) :
    (X ^ L).perronRoot = X.perronRoot ^ L := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius,
    ← map_ofReal_pow_id X L, gelfandRadius_pow_of_ne_zero _ hL]

/-- For any real square matrix $\mathbf{X}$ and positive integer $L \ge 1$,
$\rho(\mathbf{X}^L)^{1/L} = \rho(\mathbf{X})$ (`\label{coro:compare}`). -/
theorem perronRoot_pow_rpow_inv [DecidableEq ι] (X : Matrix ι ι ℝ) {L : ℕ} (hL : L ≠ 0) :
    ((X ^ L).perronRoot) ^ (1 / (L : ℝ)) = X.perronRoot := by
  rw [perronRoot_pow_of_ne_zero X hL, one_div,
    Real.pow_rpow_inv_natCast (Matrix.perronRoot_nonneg X) hL]

end PerronRootIdentities

/-! ### 2. Delayed-CSI Failure Matrices, $\lambda_L$, $\lambda_\infty$, and Remark 3 -/

section DelayedCSIAndRemark3

variable {M_tilde M_freq : Type*}

/-- Delayed-CSI single-step failure matrix $\mathbf{E}(\mathbf{v})$ generated by channel selection
vector $\mathbf{v} = [v_1, \dots, v_{\tilde{M}}] \in \mathcal{M}^{\tilde{M}}$ under Assumption 2
(`\label{ass:pre-channel}`, `\label{theo:main1}`, `draft_v1.tex:584-590`):
$$[\mathbf{E}(\mathbf{v})]_{i,j} \triangleq \tilde{\mathbf{M}}_{i,j} d_{j, v_i}.$$ -/
@[expose] def delayedFailureMatrix (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : M_tilde → M_freq) : Matrix M_tilde M_tilde ℝ :=
  fun i j ↦ M_mat i j * d j (v i)

theorem delayedFailureMatrix_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : M_tilde → M_freq) :
    delayedFailureMatrix d M_mat v = fun i j ↦ M_mat i j * d j (v i) := rfl

@[simp, grind =]
theorem delayedFailureMatrix_apply (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : M_tilde → M_freq) (i j : M_tilde) :
    delayedFailureMatrix d M_mat v i j = M_mat i j * d j (v i) := rfl

theorem delayedFailureMatrix_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (v : M_tilde → M_freq) (i j : M_tilde) :
    0 ≤ delayedFailureMatrix d M_mat v i j :=
  mul_nonneg (hM i j) ((isValidDropProbMatrix_def d).mp hd j (v i)).1

variable [Fintype M_tilde] [DecidableEq M_tilde]

/-- $L$-step delayed-CSI failure matrix product
$\mathbf{E}(\mathbf{v}_1)\mathbf{E}(\mathbf{v}_2)\cdots\mathbf{E}(\mathbf{v}_L)$
(`\label{eq:lambda_main}`, `draft_v1.tex:582`). -/
@[expose] def delayedFailureProd (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    (L : ℕ) → (Fin L → M_tilde → M_freq) → Matrix M_tilde M_tilde ℝ
  | 0, _ => 1
  | L + 1, v =>
      delayedFailureProd d M_mat L (fun l ↦ v l.castSucc) *
        delayedFailureMatrix d M_mat (v (Fin.last L))

@[simp, grind =]
theorem delayedFailureProd_zero (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (v : Fin 0 → M_tilde → M_freq) :
    delayedFailureProd d M_mat 0 v = 1 := rfl

@[simp, grind =]
theorem delayedFailureProd_succ (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (L : ℕ) (v : Fin (L + 1) → M_tilde → M_freq) :
    delayedFailureProd d M_mat (L + 1) v =
      delayedFailureProd d M_mat L (fun l ↦ v l.castSucc) *
        delayedFailureMatrix d M_mat (v (Fin.last L)) := rfl

theorem delayedFailureProd_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) :
    ∀ (L : ℕ) (v : Fin L → M_tilde → M_freq) (i j : M_tilde),
      0 ≤ delayedFailureProd d M_mat L v i j
  | 0, _, i, j => by by_cases h : i = j <;> simp [h]
  | L + 1, v, i, j => by
      rw [delayedFailureProd_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (delayedFailureProd_nonneg hd hM L (fun l ↦ v l.castSucc) i k)
          (delayedFailureMatrix_nonneg hd hM (v (Fin.last L)) k j)

variable [Fintype M_freq] [Nonempty M_freq]

/-- Finite-horizon minimal spectral radius $\lambda_L$ under delayed CSI (`\label{eq:lambda_main}`,
`draft_v1.tex:581-583`):
$$\lambda_L \triangleq \min_{\mathbf{v}_l \in \mathcal{M}^{\tilde{M}}}
\rho\left(\mathbf{E}(\mathbf{v}_1)\mathbf{E}(\mathbf{v}_2)\cdots
\mathbf{E}(\mathbf{v}_L)\right)^{1/L}.$$ -/
noncomputable def delayedLambdaL (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (L : ℕ) : ℝ :=
  if L = 0 then 1
  else Finset.univ.inf' Finset.univ_nonempty
    (fun v : Fin L → M_tilde → M_freq ↦
      ((delayedFailureProd d M_mat L v).perronRoot) ^ (1 / (L : ℝ)))

theorem delayedLambdaL_of_ne_zero (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) {L : ℕ} (hL : L ≠ 0) :
    delayedLambdaL d M_mat L = Finset.univ.inf' Finset.univ_nonempty
      (fun v : Fin L → M_tilde → M_freq ↦
        ((delayedFailureProd d M_mat L v).perronRoot) ^ (1 / (L : ℝ))) := by
  simp [delayedLambdaL, hL]

theorem delayedLambdaL_le_of_ne_zero (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) {L : ℕ} (hL : L ≠ 0)
    (v : Fin L → M_tilde → M_freq) :
    delayedLambdaL d M_mat L ≤ ((delayedFailureProd d M_mat L v).perronRoot) ^ (1 / (L : ℝ)) := by
  rw [delayedLambdaL_of_ne_zero d M_mat hL]
  exact Finset.inf'_le _ (Finset.mem_univ v)

theorem exists_tuple_eq_delayedLambdaL (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) {L : ℕ} (hL : L ≠ 0) :
    ∃ v : Fin L → M_tilde → M_freq,
      ((delayedFailureProd d M_mat L v).perronRoot) ^ (1 / (L : ℝ)) =
        delayedLambdaL d M_mat L := by
  rw [delayedLambdaL_of_ne_zero d M_mat hL]
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun v : Fin L → M_tilde → M_freq ↦
      ((delayedFailureProd d M_mat L v).perronRoot) ^ (1 / (L : ℝ)))
  exact ⟨v, hv.symm⟩

theorem delayedLambdaL_nonneg (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (L : ℕ) :
    0 ≤ delayedLambdaL d M_mat L := by
  by_cases hL : L = 0
  · simp [delayedLambdaL, hL]
  · obtain ⟨v, hv⟩ := exists_tuple_eq_delayedLambdaL d M_mat hL
    rw [← hv]
    exact Real.rpow_nonneg (Matrix.perronRoot_nonneg _) _

/-- Infinite-horizon delayed-CSI critical spectral radius
$\lambda_\infty \triangleq \inf_{L \in \mathbb{N}_{\ge 1}} \lambda_L$ (`\label{theo:main1}`). -/
@[expose] noncomputable def delayedLambdaInf (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : ℝ :=
  ⨅ L : {L : ℕ // 0 < L}, delayedLambdaL d M_mat L.1

theorem delayedLambdaInf_def (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    delayedLambdaInf d M_mat = ⨅ L : {L : ℕ // 0 < L}, delayedLambdaL d M_mat L.1 := by rfl

theorem delayedLambdaInf_le_delayedLambdaL (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) {L : ℕ} (hL : 0 < L) :
    delayedLambdaInf d M_mat ≤ delayedLambdaL d M_mat L := by
  rw [delayedLambdaInf_def]
  exact ciInf_le (f := fun k : {L : ℕ // 0 < L} ↦ delayedLambdaL d M_mat k.1)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact delayedLambdaL_nonneg d M_mat k.1⟩ ⟨L, hL⟩

theorem delayedLambdaInf_nonneg (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : 0 ≤ delayedLambdaInf d M_mat :=
  le_ciInf fun ⟨L, _⟩ ↦ delayedLambdaL_nonneg d M_mat L

theorem delayedLambdaInf_le_one {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde) :
    delayedLambdaInf d M_mat ≤ 1 := by
  obtain ⟨m₀⟩ := ‹Nonempty M_freq›
  let v₀ : M_tilde → M_freq := fun _ ↦ m₀
  let B : Matrix M_tilde M_tilde ℝ := delayedFailureProd d M_mat 1 (fun _ ↦ v₀)
  have hB_le : B.perronRoot ≤ 1 := by
    cases isEmpty_or_nonempty M_tilde with
    | inl _ => simp [Matrix.perronRoot_eq_zero_of_isEmpty]
    | inr _ =>
      refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
      have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt
        (delayedFailureProd_nonneg hd hM.1 1 (fun _ ↦ v₀)) Nat.one_pos (M := θ) fun i ↦ by
        change ∑ j : M_tilde, (delayedFailureProd d M_mat 1 (fun _ ↦ v₀) ^ 1) i j < θ
        rw [pow_one, delayedFailureProd_succ, delayedFailureProd_zero, Matrix.one_mul]
        have hrow : ∑ j : M_tilde, delayedFailureMatrix d M_mat v₀ i j ≤ 1 := by
          calc ∑ j : M_tilde, delayedFailureMatrix d M_mat v₀ i j
              = ∑ j : M_tilde, M_mat i j * d j (v₀ i) := rfl
            _ ≤ ∑ j : M_tilde, M_mat i j * 1 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                  ((isValidDropProbMatrix_def d).mp hd j (v₀ i)).2 (hM.1 i j)
            _ = 1 := by
                simp only [mul_one]
                exact sum_row_of_mem_rowStochastic hM i
        exact hrow.trans_lt hθ
      have hlt' : B.perronRoot < θ := by
        have hpow : (delayedFailureProd d M_mat 1 fun _ ↦ v₀).perronRoot ^ 1 < θ := hlt
        simpa only [pow_one] using hpow
      exact hlt'.le
  have hL1 : delayedLambdaL d M_mat 1 ≤ 1 := by
    have hle := delayedLambdaL_le_of_ne_zero d M_mat Nat.one_ne_zero (fun _ ↦ v₀)
    change delayedLambdaL d M_mat 1 ≤ B.perronRoot ^ (1 / ((1 : ℕ) : ℝ)) at hle
    rw [Nat.cast_one, one_div, inv_one, Real.rpow_one] at hle
    exact hle.trans hB_le
  exact (delayedLambdaInf_le_delayedLambdaL d M_mat Nat.one_pos).trans hL1

/-- Repaired single-step elementwise inequality for Remark 3 (`\label{coro:compare}`):
$$[\tilde{\mathbf{M}}\mathbf{V}(\mathbf{v}^\star)]_{i,j} =
\tilde{\mathbf{M}}_{i,j} d_{j, v_j^\star} \le \tilde{\mathbf{M}}_{i,j} d_{j, v_i} =
[\mathbf{E}(\mathbf{v})]_{i,j}, \quad \forall \mathbf{v} \in \mathcal{M}^{\tilde{M}}.$$ -/
theorem mul_optimalPacketDropDiag_le_delayedFailureMatrix
    (d : Matrix M_tilde M_freq ℝ) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (v : M_tilde → M_freq) (i j : M_tilde) :
    (M_mat * optimalPacketDropDiag d) i j ≤ delayedFailureMatrix d M_mat v i j := by
  rw [mul_optimalPacketDropDiag_apply, delayedFailureMatrix_apply]
  exact mul_le_mul_of_nonneg_left (minDropProb_le d j (v i)) (hM i j)

theorem mul_optimalPacketDropDiag_nonneg {d : Matrix M_tilde M_freq ℝ}
    (hd : IsValidDropProbMatrix d) {M_mat : Matrix M_tilde M_tilde ℝ}
    (hM : ∀ i j, 0 ≤ M_mat i j) (i j : M_tilde) :
    0 ≤ (M_mat * optimalPacketDropDiag d) i j := by
  rw [mul_optimalPacketDropDiag_apply]
  exact mul_nonneg (hM i j) (minDropProb_mem_Icc hd j).1

/-- $L$-step elementwise domination for Remark 3 (`\label{coro:compare}`):
$$[(\tilde{\mathbf{M}}\mathbf{V}(\mathbf{v}^\star))^L]_{i,j} \le
[\mathbf{E}(\mathbf{v}_1)\mathbf{E}(\mathbf{v}_2)\cdots\mathbf{E}(\mathbf{v}_L)]_{i,j}.$$ -/
theorem pow_mul_optimalPacketDropDiag_le_delayedFailureProd
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j) :
    ∀ (L : ℕ) (v : Fin L → M_tilde → M_freq) (i j : M_tilde),
      ((M_mat * optimalPacketDropDiag d) ^ L) i j ≤
        delayedFailureProd d M_mat L v i j
  | 0, _, _, _ => le_rfl
  | L + 1, v, i, j => by
      rw [pow_succ, delayedFailureProd_succ]
      exact mul_le_mul_of_nonneg_of_le
        (Matrix.pow_apply_nonneg (mul_optimalPacketDropDiag_nonneg hd hM) L)
        (mul_optimalPacketDropDiag_nonneg hd hM)
        (pow_mul_optimalPacketDropDiag_le_delayedFailureProd hd hM L (fun l ↦ v l.castSucc))
        (mul_optimalPacketDropDiag_le_delayedFailureMatrix d hM (v (Fin.last L))) i j

/-- **Remark 3 (`\label{coro:compare}`)**: for every horizon $L \ge 1$, the current-CSI critical
spectral radius $\lambda = \rho(\mathbf{V}(\mathbf{v}^\star)\tilde{\mathbf{M}})$ is bounded above by
the delayed-CSI horizon-$L$ spectral radius $\lambda_L$:
$$\lambda \le \lambda_L, \quad \forall L \ge 1.$$ -/
theorem remark3_criticalLambda_le_delayedLambdaL
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j)
    {L : ℕ} (hL : 0 < L) :
    criticalLambda d M_mat ≤ delayedLambdaL d M_mat L := by
  rw [delayedLambdaL_of_ne_zero d M_mat hL.ne', Finset.le_inf'_iff]
  intro v _
  have hswap : criticalLambda d M_mat = (M_mat * optimalPacketDropDiag d).perronRoot := by
    rw [criticalLambda_def, perronRoot_mul_comm]
  rw [hswap, ← perronRoot_pow_rpow_inv (M_mat * optimalPacketDropDiag d) hL.ne']
  have hle_per : ((M_mat * optimalPacketDropDiag d) ^ L).perronRoot ≤
      (delayedFailureProd d M_mat L v).perronRoot :=
    perronRoot_le_perronRoot_of_nonneg_of_le
      (Matrix.pow_apply_nonneg (mul_optimalPacketDropDiag_nonneg hd hM) L)
      (pow_mul_optimalPacketDropDiag_le_delayedFailureProd hd hM L v)
  exact Real.rpow_le_rpow (Matrix.perronRoot_nonneg _) hle_per (by positivity)

/-- **Remark 3 (`\label{coro:compare}`)**: the current-CSI critical spectral radius $\lambda$ is no
larger than the delayed-CSI critical spectral radius $\lambda_\infty$:
$$\lambda \le \lambda_\infty,$$
so the delayed-CSI stability condition $\rho_{\max}^2 \lambda_\infty < 1$ of Theorem 2 is always at
least as restrictive as the current-CSI stability condition $\rho_{\max}^2 \lambda < 1$ of
Theorem 1. -/
theorem remark3_criticalLambda_le_delayedLambdaInf
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j) :
    criticalLambda d M_mat ≤ delayedLambdaInf d M_mat :=
  le_ciInf fun k ↦ remark3_criticalLambda_le_delayedLambdaL hd hM k.2

/-- Corollary of Remark 3 (`\label{coro:compare}`): if the system satisfies the delayed-CSI
stability condition $\rho_{\max}^2 \lambda_\infty < 1$ of Theorem 2, then it automatically satisfies
the current-CSI stability condition $\rho_{\max}^2 \lambda < 1$ of Theorem 1. -/
theorem remark3_currentCSI_condition_of_delayedCSI_condition
    {N : Type*} [Fintype N] [Nonempty N]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A : ∀ n : N, Matrix (l n) (l n) ℝ)
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j)
    (hdelayed : maxProcessSpectralRadius A ^ 2 * delayedLambdaInf d M_mat < 1) :
    maxProcessSpectralRadius A ^ 2 * criticalLambda d M_mat < 1 :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (remark3_criticalLambda_le_delayedLambdaInf hd hM)
      (sq_nonneg (maxProcessSpectralRadius A)))
    hdelayed

end DelayedCSIAndRemark3

/-! ### 3. Theorem 2: Necessary and Sufficient Stability Condition under Delayed CSI
(`\label{theo:main1}`, `\label{eq:lambda_main}`) -/

section Theorem2DelayedCSI

/-- Expected estimation cost $\mathbb{E}[c_n(\phi_n(t))]$ of process $n$ at time $t$ under the
delayed-CSI multi-sensor Markov chain starting from $(\bm{\phi}_0, \tilde{\mathbf{h}}_0)$ with
stationary scheduling policy $\pi$ (`\label{ass:pre-channel}`, `\label{theo:main1}`). -/
noncomputable def delayedCSIExpectedCost {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ) (n : N) (t : ℕ) : ℝ :=
  expectedSensorCost (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) (A n) (W n) (PBar n) n t

theorem delayedCSIExpectedCost_def {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (d : Matrix M_tilde M_freq ℝ) (M_mat : Matrix M_tilde M_tilde ℝ)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (hd : IsValidDropProbMatrix d) (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde)
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ) (n : N) (t : ℕ) :
    delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n t =
      expectedSensorCost (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) (A n) (W n) (PBar n) n t := by rfl

section KernelBridgeHelpers

private theorem delayedCSILaw_add_eq_lintegral
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    (ϕ₀ : N → ℕ) (h₀ : M_tilde) (n : N) (s k : ℕ) :
    let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
      isMarkovKernel_delayedCSIKernel π hd hM
    delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω (s + k)).1 n} =
      ∫⁻ p, ((delayedCSIKernel d M_mat π ^ k) p) {y | k + 1 ≤ y.1 n}
        ∂((delayedCSIKernel d M_mat π ^ s) (ϕ₀, h₀)) := by
  dsimp only
  let κ := delayedCSIKernel d M_mat π
  have _ : IsMarkovKernel κ := isMarkovKernel_delayedCSIKernel π hd hM
  have hmeas_set : MeasurableSet {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n} :=
    (MeasurableSet.of_discrete (s := {m : ℕ | k + 1 ≤ m})).preimage
      ((measurable_pi_apply n).comp measurable_fst)
  have hmeas_eval : Measurable (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω (s + k)) :=
    measurable_pi_apply (s + k)
  have hmeas_ind : Measurable
      ({p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n}.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
    (measurable_indicator_const_iff 1).mpr hmeas_set
  have hmap : (delayedCSILaw d M_mat π hd hM ϕ₀ h₀).map (fun ω ↦ ω (s + k)) =
      (κ ^ (s + k)) (ϕ₀, h₀) := by
    rw [delayedCSILaw_def]
    rw [MeasureTheory.Measure.markovChainLaw_map_eval]
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
  have heq_law : delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω (s + k)).1 n} =
      ((κ ^ (s + k)) (ϕ₀, h₀)) {p | k + 1 ≤ p.1 n} := by
    rw [← show (fun ω : ℕ → (N → ℕ) × M_tilde ↦ ω (s + k)) ⁻¹'
        {p : (N → ℕ) × M_tilde | k + 1 ≤ p.1 n} =
        {ω : ℕ → (N → ℕ) × M_tilde | k + 1 ≤ (ω (s + k)).1 n} from rfl,
      ← Measure.map_apply hmeas_eval hmeas_set, hmap]
  have hpow_comm : κ ^ (s + k) = (κ ^ k) ∘ₖ (κ ^ s) := by rw [add_comm, Kernel.pow_add]
  rw [heq_law, hpow_comm, ← lintegral_indicator_one hmeas_set,
    Kernel.lintegral_comp _ _ _ hmeas_ind]
  exact lintegral_congr fun p ↦ lintegral_indicator_one hmeas_set

private theorem delayedCSIKernel_pow_ae_one_le
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ m, 1 ≤ ϕ₀ m) (h₀ : M_tilde) (s : ℕ) :
    let _ : IsMarkovKernel (delayedCSIKernel d M_mat π) :=
      isMarkovKernel_delayedCSIKernel π hd hM
    ∀ᵐ p ∂((delayedCSIKernel d M_mat π ^ s) (ϕ₀, h₀)), ∀ m : N, 1 ≤ p.1 m := by
  dsimp only
  let κ := delayedCSIKernel d M_mat π
  have _ : IsMarkovKernel κ := isMarkovKernel_delayedCSIKernel π hd hM
  have _ : IsProbabilityMeasure ((κ ^ s) (ϕ₀, h₀)) := IsMarkovKernel.isProbabilityMeasure (ϕ₀, h₀)
  rw [ae_iff, show {p : (N → ℕ) × M_tilde | ¬ ∀ m : N, 1 ≤ p.1 m} =
      ⋃ m : N, {p : (N → ℕ) × M_tilde | 1 ≤ p.1 m}ᶜ from by ext p; simp]
  refine measure_iUnion_null fun m ↦ ?_
  have hm1 : ((κ ^ s) (ϕ₀, h₀)) {p | 1 ≤ p.1 m} = 1 :=
    delayedCSIKernel_pow_apply_one_le_aoi d M_mat π hd hM hϕ₀ h₀ s m
  have hmeasm : MeasurableSet {p : (N → ℕ) × M_tilde | 1 ≤ p.1 m} :=
    (MeasurableSet.of_discrete (s := {x : ℕ | 1 ≤ x})).preimage
      ((measurable_pi_apply m).comp measurable_fst)
  rwa [prob_compl_eq_zero_iff hmeasm]

end KernelBridgeHelpers

section NecessityHelpers

variable {M_tilde M_freq : Type*} [Fintype M_tilde] [DecidableEq M_tilde]

private theorem delayedFailureProd_cons (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) (k : ℕ)
    (v₀ : M_tilde → M_freq) (u : Fin k → M_tilde → M_freq) :
    delayedFailureProd d M_mat (k + 1) (Fin.cons v₀ u) =
      delayedFailureMatrix d M_mat v₀ * delayedFailureProd d M_mat k u := by
  induction k generalizing v₀ with
  | zero =>
    rw [delayedFailureProd_succ]
    have hzero : delayedFailureProd d M_mat 0
        (fun l : Fin 0 ↦ (Fin.cons v₀ u : Fin 1 → M_tilde → M_freq) l.castSucc) = 1 :=
      delayedFailureProd_zero d M_mat _
    rw [hzero, delayedFailureProd_zero, Matrix.one_mul, Matrix.mul_one]
    have hlast : (Fin.cons v₀ u : Fin 1 → M_tilde → M_freq) (Fin.last 0) = v₀ := rfl
    rw [hlast]
  | succ k ih =>
    have hcast :
        (fun l : Fin (k + 1) ↦ (Fin.cons v₀ u : Fin (k + 2) → M_tilde → M_freq) l.castSucc) =
        (Fin.cons v₀ (fun l : Fin k ↦ u l.castSucc) : Fin (k + 1) → M_tilde → M_freq) := by
      ext l h
      induction l using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [delayedFailureProd_succ, hcast, ih v₀ (fun l ↦ u l.castSucc), delayedFailureProd_succ,
      Matrix.mul_assoc]
    rfl

variable [Fintype M_freq] [Nonempty M_freq]

private noncomputable def dpValue (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : ℕ → M_tilde → ℝ
  | 0, _ => 1
  | k + 1, h => Finset.univ.inf' Finset.univ_nonempty
      (fun m : M_freq ↦ ∑ h' : M_tilde, M_mat h h' * d h' m * dpValue d M_mat k h')

omit [DecidableEq M_tilde] in
private theorem dpValue_nonneg {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j) :
    ∀ (k : ℕ) (h : M_tilde), 0 ≤ dpValue d M_mat k h
  | 0, _ => zero_le_one
  | k + 1, h => (Finset.le_inf'_iff _ _).mpr fun m _ ↦ Finset.sum_nonneg fun h' _ ↦
      mul_nonneg (mul_nonneg (hM h h') ((isValidDropProbMatrix_def d).mp hd h' m).1)
        (dpValue_nonneg hd hM k h')

private noncomputable def dpPolicySeq (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) : (k : ℕ) → Fin k → M_tilde → M_freq
  | 0 => Fin.elim0
  | k + 1 => Fin.cons
      (fun h ↦ (Finset.exists_min_image Finset.univ
        (fun m : M_freq ↦ ∑ h' : M_tilde, M_mat h h' * d h' m * dpValue d M_mat k h')
        Finset.univ_nonempty).choose)
      (dpPolicySeq d M_mat k)

private theorem dpValue_eq_sum_delayedFailureProd (d : Matrix M_tilde M_freq ℝ)
    (M_mat : Matrix M_tilde M_tilde ℝ) :
    ∀ (k : ℕ) (h : M_tilde),
      dpValue d M_mat k h =
        ∑ h' : M_tilde, delayedFailureProd d M_mat k (dpPolicySeq d M_mat k) h h'
  | 0, h => by
    change (1 : ℝ) = ∑ h' : M_tilde, (1 : Matrix M_tilde M_tilde ℝ) h h'
    simp [Matrix.one_apply]
  | k + 1, h => by
    let v0 : M_tilde → M_freq := fun i ↦
      (Finset.exists_min_image Finset.univ
        (fun m : M_freq ↦ ∑ h' : M_tilde, M_mat i h' * d h' m * dpValue d M_mat k h')
        Finset.univ_nonempty).choose
    have hspec : ∀ m ∈ Finset.univ,
        ∑ h' : M_tilde, M_mat h h' * d h' (v0 h) * dpValue d M_mat k h' ≤
          ∑ h' : M_tilde, M_mat h h' * d h' m * dpValue d M_mat k h' :=
      (Finset.exists_min_image Finset.univ
        (fun m : M_freq ↦ ∑ h' : M_tilde, M_mat h h' * d h' m * dpValue d M_mat k h')
        Finset.univ_nonempty).choose_spec.2
    have hmin_eq : dpValue d M_mat (k + 1) h =
        ∑ h' : M_tilde, M_mat h h' * d h' (v0 h) * dpValue d M_mat k h' :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ (v0 h)))
        ((Finset.le_inf'_iff _ _).mpr hspec)
    change dpValue d M_mat (k + 1) h =
      ∑ h'' : M_tilde, delayedFailureProd d M_mat (k + 1)
        (Fin.cons v0 (dpPolicySeq d M_mat k)) h h''
    rw [hmin_eq, delayedFailureProd_cons]
    calc ∑ h' : M_tilde, M_mat h h' * d h' (v0 h) * dpValue d M_mat k h'
        = ∑ h' : M_tilde, M_mat h h' * d h' (v0 h) *
            ∑ h'' : M_tilde, delayedFailureProd d M_mat k (dpPolicySeq d M_mat k) h' h'' := by
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          rw [dpValue_eq_sum_delayedFailureProd d M_mat k h']
      _ = ∑ h' : M_tilde, ∑ h'' : M_tilde,
            delayedFailureMatrix d M_mat v0 h h' *
              delayedFailureProd d M_mat k (dpPolicySeq d M_mat k) h' h'' := by
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          rw [Finset.mul_sum, delayedFailureMatrix_apply]
      _ = ∑ h'' : M_tilde,
            (delayedFailureMatrix d M_mat v0 *
              delayedFailureProd d M_mat k (dpPolicySeq d M_mat k)) h h'' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h'' _ ↦ ?_
          rw [Matrix.mul_apply]

private theorem exists_delayedLambdaInf_pow_le_dpValue [Nonempty M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : ∀ i j, 0 ≤ M_mat i j)
    {k : ℕ} (hk : 0 < k) :
    ∃ h_k : M_tilde, delayedLambdaInf d M_mat ^ k ≤ dpValue d M_mat k h_k := by
  let u := dpPolicySeq d M_mat k
  let B := delayedFailureProd d M_mat k u
  have hB_nn := delayedFailureProd_nonneg hd hM k u
  have hpow_le : delayedLambdaInf d M_mat ^ k ≤ B.perronRoot :=
    (pow_le_pow_left₀ (delayedLambdaInf_nonneg d M_mat)
      ((delayedLambdaInf_le_delayedLambdaL d M_mat hk).trans
        (delayedLambdaL_le_of_ne_zero d M_mat hk.ne' u)) k).trans_eq
      (by rw [one_div, Real.rpow_inv_natCast_pow (Matrix.perronRoot_nonneg B) hk.ne'])
  have hper_le : B.perronRoot ≤
      Finset.univ.sup' Finset.univ_nonempty (fun h : M_tilde ↦ dpValue d M_mat k h) := by
    let _ : NormedRing (Matrix M_tilde M_tilde ℂ) := Matrix.linftyOpNormedRing
    rw [Matrix.perronRoot_eq_gelfandRadius]
    refine (gelfandRadius_le_norm (B.map Complex.ofReal)).trans ?_
    rw [Matrix.linfty_opNorm_def]
    obtain ⟨i₀⟩ := ‹Nonempty M_tilde›
    have hM_nn : 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun h : M_tilde ↦ dpValue d M_mat k h) :=
      (dpValue_nonneg hd hM k i₀).trans (Finset.le_sup' _ (Finset.mem_univ i₀))
    have hsup_nnreal : Finset.univ.sup (fun i : M_tilde ↦ ∑ j : M_tilde,
        ‖(B.map Complex.ofReal) i j‖₊) ≤
        ⟨Finset.univ.sup' Finset.univ_nonempty (fun h : M_tilde ↦ dpValue d M_mat k h), hM_nn⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      refine NNReal.coe_le_coe.mp ?_
      have hsum_eq : ((∑ j : M_tilde, ‖(B.map Complex.ofReal) i j‖₊ : NNReal) : ℝ) =
          dpValue d M_mat k i := by
        rw [NNReal.coe_sum, dpValue_eq_sum_delayedFailureProd d M_mat k i]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hB_nn i j)]
      rw [hsum_eq]
      exact Finset.le_sup' (fun h : M_tilde ↦ dpValue d M_mat k h) (Finset.mem_univ i)
    exact NNReal.coe_le_coe.mpr hsup_nnreal
  obtain ⟨h_k, _, hh_k⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun h : M_tilde ↦ dpValue d M_mat k h)
  exact ⟨h_k, (hpow_le.trans hper_le).trans hh_k.le⟩

private theorem ofReal_dpValue_le_delayedCSIKernel_pow
    {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (π : StationarySchedulingPolicy N M_tilde M_freq) (n₀ : N) :
    ∀ (r : ℕ) (ϕ : N → ℕ) (h : M_tilde),
      ENNReal.ofReal (dpValue d M_mat r h) ≤
        ((delayedCSIKernel d M_mat π ^ r) (ϕ, h)) {y | ϕ n₀ + r ≤ y.1 n₀}
  | 0, ϕ, h => by
    have hmeas : MeasurableSet {y : (N → ℕ) × M_tilde | ϕ n₀ + 0 ≤ y.1 n₀} :=
      (MeasurableSet.of_discrete (s := {m : ℕ | ϕ n₀ + 0 ≤ m})).preimage
        ((measurable_pi_apply n₀).comp measurable_fst)
    have hmem : (ϕ, h) ∈ {y : (N → ℕ) × M_tilde | ϕ n₀ + 0 ≤ y.1 n₀} :=
      show ϕ n₀ + 0 ≤ ϕ n₀ from le_rfl
    rw [← lintegral_indicator_one hmeas, pow_zero, show (1 : Kernel ((N → ℕ) × M_tilde)
      ((N → ℕ) × M_tilde)) (ϕ, h) = Measure.dirac (ϕ, h) from rfl, lintegral_dirac]
    simp [dpValue]
  | r + 1, ϕ, h => by
    classical
    let κ := delayedCSIKernel d M_mat π
    have _ : IsMarkovKernel κ := isMarkovKernel_delayedCSIKernel π hd hM
    let S : Set ((N → ℕ) × M_tilde) := {y | ϕ n₀ + (r + 1) ≤ y.1 n₀}
    have hS_meas : MeasurableSet S :=
      (MeasurableSet.of_discrete (s := {m : ℕ | ϕ n₀ + (r + 1) ≤ m})).preimage
        ((measurable_pi_apply n₀).comp measurable_fst)
    have hS_ind : Measurable (S.indicator (1 : (N → ℕ) × M_tilde → ℝ≥0∞)) :=
      (measurable_indicator_const_iff 1).mpr hS_meas
    change ENNReal.ofReal (dpValue d M_mat (r + 1) h) ≤ ((κ ^ (r + 1)) (ϕ, h)) S
    rw [← lintegral_indicator_one hS_meas, show κ ^ (r + 1) = (κ ^ r) ∘ₖ κ from by
        rw [Kernel.pow_add, pow_one],
      Kernel.lintegral_comp _ _ _ hS_ind, lintegral_delayedCSIKernel]
    let failSet : Finset (N → Bool) := Finset.univ.filter (fun γ : N → Bool ↦ γ n₀ = false)
    have hV_nn (h' : M_tilde) : 0 ≤ dpValue d M_mat r h' := dpValue_nonneg hd hM.1 r h'
    have hdp_le : dpValue d M_mat (r + 1) h ≤
        ∑ h' : M_tilde, M_mat h h' * sensorDropProb d h' (π ϕ h) n₀ * dpValue d M_mat r h' := by
      cases hact : π ϕ h n₀ with
      | some m =>
        simp_rw [show ∀ h', sensorDropProb d h' (π ϕ h) n₀ = d h' m from
          fun h' ↦ sensorDropProb_some d h' hact]
        exact Finset.inf'_le _ (Finset.mem_univ m)
      | none =>
        obtain ⟨m₀⟩ := ‹Nonempty M_freq›
        simp_rw [show ∀ h', sensorDropProb d h' (π ϕ h) n₀ = 1 from
          fun h' ↦ sensorDropProb_none d h' hact, mul_one]
        refine (Finset.inf'_le _ (Finset.mem_univ m₀)).trans (Finset.sum_le_sum fun h' _ ↦ ?_)
        refine mul_le_mul_of_nonneg_right ?_ (hV_nn h')
        calc M_mat h h' * d h' m₀ ≤ M_mat h h' * 1 :=
              mul_le_mul_of_nonneg_left ((isValidDropProbMatrix_def d).mp hd h' m₀).2 (hM.1 h h')
          _ = M_mat h h' := mul_one _
    have hreal_eq : ENNReal.ofReal (∑ h' : M_tilde,
          M_mat h h' * sensorDropProb d h' (π ϕ h) n₀ * dpValue d M_mat r h') =
        ∑ h' : M_tilde, ∑ γ ∈ failSet,
          ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) *
            ENNReal.ofReal (dpValue d M_mat r h') := by
      rw [ENNReal.ofReal_sum_of_nonneg fun h' _ ↦
        mul_nonneg (mul_nonneg (hM.1 h h') (sensorDropProb_mem_Icc hd h' (π ϕ h) n₀).1) (hV_nn h')]
      refine Finset.sum_congr rfl fun h' _ ↦ ?_
      have hdrop_eq : M_mat h h' * sensorDropProb d h' (π ϕ h) n₀ * dpValue d M_mat r h' =
          ∑ γ ∈ failSet,
            (M_mat h h' * receptionProb d h' (π ϕ h) γ) * dpValue d M_mat r h' := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_receptionProb_filter_false]
      rw [hdrop_eq, ENNReal.ofReal_sum_of_nonneg fun γ _ ↦
        mul_nonneg (mul_nonneg (hM.1 h h') (receptionProb_nonneg hd h' (π ϕ h) γ)) (hV_nn h')]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      exact ENNReal.ofReal_mul (mul_nonneg (hM.1 h h') (receptionProb_nonneg hd h' (π ϕ h) γ))
    have hih_sum : ∑ h' : M_tilde, ∑ γ ∈ failSet,
          ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) *
            ENNReal.ofReal (dpValue d M_mat r h') ≤
        ∑ h' : M_tilde, ∑ γ ∈ failSet,
          ENNReal.ofReal (M_mat h h' * receptionProb d h' (π ϕ h) γ) *
            ∫⁻ y, S.indicator 1 y ∂((κ ^ r) (aoiNextVec γ ϕ, h')) := by
      refine Finset.sum_le_sum fun h' _ ↦ Finset.sum_le_sum fun γ hγ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [lintegral_indicator_one hS_meas]
      have haoi_eq : aoiNextVec γ ϕ n₀ + r = ϕ n₀ + (r + 1) := by
        rw [aoiNextVec_apply, (Finset.mem_filter.mp hγ).2, aoiNext_false]; omega
      rw [← show {y : (N → ℕ) × M_tilde | aoiNextVec γ ϕ n₀ + r ≤ y.1 n₀} = S from by
        simp only [S, haoi_eq]]
      exact ofReal_dpValue_le_delayedCSIKernel_pow hd hM π n₀ r (aoiNextVec γ ϕ) h'
    exact (ENNReal.ofReal_le_ofReal hdp_le).trans
      (hreal_eq ▸ hih_sum.trans (Finset.sum_le_sum fun h' _ ↦
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))

private theorem sum_pow_mul_dpValue_le_delayedCSILaw
    {N : Type*} [Fintype N] [DecidableEq N]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) (n₀ : N) (s k : ℕ) :
    ∑ i : M_tilde, (M_mat ^ s) h₀ i * dpValue d M_mat k i ≤
      (delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω (s + k)).1 n₀}).toReal := by
  let κ := delayedCSIKernel d M_mat π
  have _ : IsMarkovKernel κ := isMarkovKernel_delayedCSIKernel π hd hM
  have _ : IsProbabilityMeasure (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) :=
    isProbabilityMeasure_delayedCSILaw d M_mat π hd hM ϕ₀ h₀
  have hpow_nn (i : M_tilde) : 0 ≤ (M_mat ^ s) h₀ i :=
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow s).nonneg h₀ i
  have hV_nn (i : M_tilde) : 0 ≤ dpValue d M_mat k i := dpValue_nonneg hd hM.1 k i
  have hlint_le : ENNReal.ofReal (∑ i : M_tilde, (M_mat ^ s) h₀ i * dpValue d M_mat k i) ≤
      delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω (s + k)).1 n₀} := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hpow_nn i) (hV_nn i)]
    simp_rw [ENNReal.ofReal_mul (hpow_nn _)]
    rw [← delayedCSIKernel_pow_lintegral_channel d M_mat π hd hM ϕ₀ h₀ s
      (fun i ↦ ENNReal.ofReal (dpValue d M_mat k i)),
      delayedCSILaw_add_eq_lintegral hd hM π ϕ₀ h₀ n₀ s k]
    refine lintegral_mono_ae ?_
    filter_upwards [delayedCSIKernel_pow_ae_one_le hd hM π hϕ₀ h₀ s] with ⟨ϕ, h⟩ hϕ
    have h1 : 1 ≤ ϕ n₀ := hϕ n₀
    exact (ofReal_dpValue_le_delayedCSIKernel_pow hd hM π n₀ k ϕ h).trans (measure_mono
      fun y (hy : ϕ n₀ + k ≤ y.1 n₀) ↦ show k + 1 ≤ y.1 n₀ by omega)
  have hsum_nn : 0 ≤ ∑ i : M_tilde, (M_mat ^ s) h₀ i * dpValue d M_mat k i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpow_nn i) (hV_nn i)
  calc ∑ i : M_tilde, (M_mat ^ s) h₀ i * dpValue d M_mat k i
      = (ENNReal.ofReal (∑ i : M_tilde, (M_mat ^ s) h₀ i * dpValue d M_mat k i)).toReal :=
        (ENNReal.toReal_ofReal hsum_nn).symm
    _ ≤ (delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω (s + k)).1 n₀}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hlint_le

end NecessityHelpers

/-- **Theorem 2, Necessity (`\label{theo:main1}`, `\label{eq:lambda_main}`)**: if a stationary
scheduling policy $\pi$ stabilizes the delayed-CSI multi-sensor remote estimation system (with
irreducible channel transition matrix $\tilde{\mathbf{M}}$, $\mathbf{W}_n \succ 0$, and
$\bar{\mathbf{P}}_n \succ 0$), then
$$\rho_{\max}^2 \lambda_\infty < 1.$$ -/
theorem theorem2_necessity
    {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef)
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde)
    (hstab : IsAverageMeanSquareStable
      (delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) :
    maxProcessSpectralRadius A ^ 2 * delayedLambdaInf d M_mat < 1 := by
  classical
  have _ : Nonempty M_tilde := ⟨h₀⟩
  by_contra! hge
  obtain ⟨n₀, hn₀⟩ := exists_perronRoot_eq_maxProcessSpectralRadius A
  set ρ₀ : ℝ := (A n₀).perronRoot
  have hge' : 1 ≤ ρ₀ ^ 2 * delayedLambdaInf d M_mat := by rwa [hn₀]
  have hlam_le_one : delayedLambdaInf d M_mat ≤ 1 := delayedLambdaInf_le_one hd hM
  have hlam_nn : 0 ≤ delayedLambdaInf d M_mat := delayedLambdaInf_nonneg d M_mat
  have hρ₀_ge_one : 1 ≤ ρ₀ := by
    by_contra! hlt
    have hnn := Matrix.perronRoot_nonneg (A n₀)
    have hsq_lt : ρ₀ ^ 2 < 1 := by nlinarith
    have hprod_lt : ρ₀ ^ 2 * delayedLambdaInf d M_mat < 1 :=
      (mul_le_mul_of_nonneg_left hlam_le_one (sq_nonneg ρ₀)).trans_lt (by linarith)
    linarith
  have hex_eta : ∃ η > 0, ∀ i : ℕ, 1 ≤ i →
      ∑ k ∈ Finset.Icc 1 (i - 1), η * ρ₀ ^ (2 * k) ≤ estimationCost (A n₀) (W n₀) (PBar n₀) i := by
    rcases eq_or_lt_of_le hρ₀_ge_one with hρ_eq | hρ_gt
    · obtain ⟨η, hη_pos, hlin⟩ := lemma1_estimationCost_linear_lower_bound_of_one_le
        (A n₀) (hW n₀) (hPBar n₀).posSemidef hρ₀_ge_one
      refine ⟨η, hη_pos, fun i _ ↦ ?_⟩
      rw [Finset.sum_congr rfl fun k _ ↦ show η * ρ₀ ^ (2 * k) = η from by
          rw [← hρ_eq, one_pow, mul_one],
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hη_pos.le).trans
        (by rw [mul_comm]; exact hlin i)
    · obtain ⟨η₁, hη₁_pos, hlo⟩ :=
        lemma1_estimationCost_lower_bound (A n₀) (hW n₀).posSemidef (hPBar n₀)
      have hsq_sub_pos : 0 < ρ₀ ^ 2 - 1 := by nlinarith
      refine ⟨η₁ * (ρ₀ ^ 2 - 1), mul_pos hη₁_pos hsq_sub_pos, fun i hi ↦ ?_⟩
      have hgeom_sum : (∑ k ∈ Finset.range i, (ρ₀ ^ 2) ^ k) * (ρ₀ ^ 2 - 1) = (ρ₀ ^ 2) ^ i - 1 := by
        clear hi
        induction i with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
      have hsub_le : ∑ k ∈ Finset.Icc 1 (i - 1), (ρ₀ ^ 2) ^ k ≤
          ∑ k ∈ Finset.range i, (ρ₀ ^ 2) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k _ _ ↦ by positivity)
      calc ∑ k ∈ Finset.Icc 1 (i - 1), (η₁ * (ρ₀ ^ 2 - 1)) * ρ₀ ^ (2 * k)
          = η₁ * ((∑ k ∈ Finset.Icc 1 (i - 1), (ρ₀ ^ 2) ^ k) * (ρ₀ ^ 2 - 1)) := by
            rw [Finset.sum_congr rfl fun k _ ↦ show (η₁ * (ρ₀ ^ 2 - 1)) * ρ₀ ^ (2 * k) =
                (η₁ * (ρ₀ ^ 2 - 1)) * (ρ₀ ^ 2) ^ k from by rw [pow_mul],
              ← Finset.mul_sum]
            ring
        _ ≤ η₁ * ((∑ k ∈ Finset.range i, (ρ₀ ^ 2) ^ k) * (ρ₀ ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_le hsq_sub_pos.le) hη₁_pos.le
        _ ≤ estimationCost (A n₀) (W n₀) (PBar n₀) i := by
            rw [hgeom_sum]
            exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hη₁_pos.le).trans
              (by rw [← pow_mul]; exact hlo i)
  obtain ⟨η, hη_pos, hlower⟩ := hex_eta
  obtain ⟨π_M, hπ_pos, _, hcesaro⟩ := exists_pos_stationary_tendsto_cesaro_shifted hM hM_irr
  set π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty π_M
  have hπ_min_pos : 0 < π_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ_pos i
  let μ := delayedCSILaw d M_mat π hd hM ϕ₀ h₀
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_delayedCSILaw d M_mat π hd hM ϕ₀ h₀
  let w : ℕ → ℝ := fun k ↦ η * ρ₀ ^ (2 * k)
  have hw_nn : ∀ k, 0 ≤ w k :=
    fun k ↦ mul_nonneg hη_pos.le (pow_nonneg (Matrix.perronRoot_nonneg _) _)
  let f : ℕ → ℕ → ℝ := fun k T ↦
    w k * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal)
  let E : ℕ → ℝ := delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n₀
  have hcesaro_bound (K : ℕ) : ENNReal.ofReal ((K : ℝ) * (η * π_min)) ≤ sensorLongTermCost E := by
    rw [show (K : ℝ) * (η * π_min) = ∑ _k ∈ Finset.Icc 1 K, η * π_min from by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel],
      sensorLongTermCost_def]
    refine ofReal_sum_le_limsup_of_eventually_ge K (fun _ ↦ η * π_min) f
      (fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, E t) (fun T _ ↦ ?_) (fun k hk ε hε ↦ ?_)
    · rw [show ∑ k ∈ Finset.Icc 1 K, f k T = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∑ k ∈ Finset.Icc 1 K, w k * (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal from by
        dsimp [f]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
        tail_sum_le_expectedSensorCost (hW n₀).posSemidef (hPBar n₀).posSemidef
          (B_aoi := ϕ₀ n₀ + t)
          (by filter_upwards [delayedCSILaw_ae_aoi_bounds d M_mat π hd hM ϕ₀ h₀ t] with ω hω
              exact ⟨(hω n₀).1 (hϕ₀ n₀), (hω n₀).2⟩) hw_nn hlower K) (by positivity)
    · obtain ⟨h_k, hh_k⟩ := exists_delayedLambdaInf_pow_le_dpValue hd hM.1 (Finset.mem_Icc.mp hk).1
      have hprod_ge : η ≤ w k * delayedLambdaInf d M_mat ^ k :=
        (mul_one η).symm.trans_le ((mul_le_mul_of_nonneg_left (one_le_pow₀ hge') hη_pos.le).trans_eq
          (by dsimp [w]; rw [mul_pow, ← pow_mul, mul_assoc]))
      have hlim_ge : η * π_min ≤ (w k * delayedLambdaInf d M_mat ^ k) * π_M h_k :=
        mul_le_mul hprod_ge (Finset.inf'_le π_M (Finset.mem_univ h_k)) hπ_min_pos.le
          (mul_nonneg (hw_nn k) (pow_nonneg hlam_nn k))
      filter_upwards [(tendsto_const_nhds.mul (hcesaro h₀ h_k k)).eventually (eventually_ge_nhds
          (by linarith : η * π_min - ε < (w k * delayedLambdaInf d M_mat ^ k) * π_M h_k)),
        eventually_ge_atTop (k + 1)] with T hT_lim _
      have hsub_t : Finset.Icc (k + 1) T ⊆ Finset.Icc 1 T := fun t ht ↦
        Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega, (Finset.mem_Icc.mp ht).2⟩
      have hsum_t : ∑ t ∈ Finset.Icc (k + 1) T,
            (M_mat ^ (t - k)) h₀ h_k * delayedLambdaInf d M_mat ^ k ≤
          ∑ t ∈ Finset.Icc 1 T, (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal := by
        refine (Finset.sum_le_sum fun t ht ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ ↦ ENNReal.toReal_nonneg)
        have htk : k + 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have hpow_nn (i : M_tilde) : 0 ≤ (M_mat ^ (t - k)) h₀ i :=
          (Matrix.IsRowSubstochastic.of_mem_rowStochastic hM |>.pow (t - k)).nonneg h₀ i
        calc (M_mat ^ (t - k)) h₀ h_k * delayedLambdaInf d M_mat ^ k
            ≤ (M_mat ^ (t - k)) h₀ h_k * dpValue d M_mat k h_k :=
              mul_le_mul_of_nonneg_left hh_k (hpow_nn h_k)
          _ ≤ ∑ i : M_tilde, (M_mat ^ (t - k)) h₀ i * dpValue d M_mat k i :=
              Finset.single_le_sum (fun i _ ↦ mul_nonneg (hpow_nn i) (dpValue_nonneg hd hM.1 k i))
                (Finset.mem_univ h_k)
          _ ≤ (μ {ω | k + 1 ≤ (ω t).1 n₀}).toReal := by
              have hsub_eq : (t - k) + k = t := Nat.sub_add_cancel (by omega)
              rw [← hsub_eq]
              simpa [hsub_eq] using
                sum_pow_mul_dpValue_le_delayedCSILaw hd hM π hϕ₀ h₀ n₀ (t - k) k
      have hf_ge : (w k * delayedLambdaInf d M_mat ^ k) *
            ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T, (M_mat ^ (t - k)) h₀ h_k) ≤ f k T := by
        dsimp [f]
        rw [show (w k * delayedLambdaInf d M_mat ^ k) *
            ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T, (M_mat ^ (t - k)) h₀ h_k) =
          w k * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) T,
            (M_mat ^ (t - k)) h₀ h_k * delayedLambdaInf d M_mat ^ k) from by
          rw [← Finset.sum_mul]; ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t (by positivity)) (hw_nn k)
      linarith
  have hlt_top : sensorLongTermCost E < ⊤ := (isAverageMeanSquareStable_iff_forall _).mp hstab n₀
  have hc_pos : 0 < η * π_min := mul_pos hη_pos hπ_min_pos
  obtain ⟨K, hK⟩ := exists_nat_gt ((sensorLongTermCost E).toReal / (η * π_min))
  have hK_gt : (sensorLongTermCost E).toReal < (K : ℝ) * (η * π_min) := (div_lt_iff₀ hc_pos).mp hK
  have hle_toReal : (K : ℝ) * (η * π_min) ≤ (sensorLongTermCost E).toReal := by
    have hkn : 0 ≤ (K : ℝ) * (η * π_min) := by positivity
    calc (K : ℝ) * (η * π_min)
        = (ENNReal.ofReal ((K : ℝ) * (η * π_min))).toReal := (ENNReal.toReal_ofReal hkn).symm
      _ ≤ (sensorLongTermCost E).toReal := ENNReal.toReal_mono hlt_top.ne (hcesaro_bound K)
  linarith

section SufficiencyHelpers

private theorem summable_nat_add_one_pow_mul (m : ℕ) {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ m * q ^ k)) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq_pos.le]; exact hq_lt
  have h0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hnorm
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * q ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  refine (h1.mul_left q⁻¹).congr fun k ↦ ?_
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
  rw [hcast, pow_succ']
  field_simp [hq_pos.ne']

private theorem delayedCSILaw_tail_prob_le
    {N M_tilde M_freq : Type*} [Fintype N] [DecidableEq N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (π : StationarySchedulingPolicy N M_tilde M_freq)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ m, 1 ≤ ϕ₀ m) (h₀ : M_tilde) (n : N)
    {C_exp ρ_run : ℝ} (hC_nn : 0 ≤ C_exp) (hρ_nn : 0 ≤ ρ_run)
    (hkernel_tail : ∀ (k : ℕ) {ϕ : N → ℕ}, (∀ m, 1 ≤ ϕ m) → ∀ (h : M_tilde),
      (((delayedCSIKernel d M_mat π ^ k) (ϕ, h)) {x | k + 1 ≤ x.1 n}).toReal ≤
        C_exp * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k))
    {k t : ℕ} (hkt : k ≤ t) :
    (delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω t).1 n}).toReal ≤
      C_exp * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) := by
  let κ := delayedCSIKernel d M_mat π
  have _ : IsMarkovKernel κ := isMarkovKernel_delayedCSIKernel π hd hM
  set tailVal : ℕ → ℝ := fun r ↦ C_exp * ((r + 1 : ℝ) ^ Fintype.card N * ρ_run ^ r)
  have htail_nn : 0 ≤ tailVal k := by dsimp [tailVal]; positivity
  set s : ℕ := t - k
  have hsk : s + k = t := Nat.sub_add_cancel hkt
  have _ : IsProbabilityMeasure ((κ ^ s) (ϕ₀, h₀)) := IsMarkovKernel.isProbabilityMeasure (ϕ₀, h₀)
  have hlint_le :
      delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω t).1 n} ≤ ENNReal.ofReal (tailVal k) := by
    rw [← hsk, delayedCSILaw_add_eq_lintegral hd hM π ϕ₀ h₀ n s k]
    calc ∫⁻ p, ((κ ^ k) p) {y | k + 1 ≤ y.1 n} ∂((κ ^ s) (ϕ₀, h₀))
        ≤ ∫⁻ _p, ENNReal.ofReal (tailVal k) ∂((κ ^ s) (ϕ₀, h₀)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [delayedCSIKernel_pow_ae_one_le hd hM π hϕ₀ h₀ s] with ⟨ϕ, h⟩ hϕ
          have _ : IsProbabilityMeasure ((κ ^ k) (ϕ, h)) :=
            IsMarkovKernel.isProbabilityMeasure (ϕ, h)
          exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (hkernel_tail k hϕ h))
      _ = ENNReal.ofReal (tailVal k) := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal htail_nn)

end SufficiencyHelpers

/-- **Theorem 2, Sufficiency (`\label{theo:main1}`, `\label{eq:lambda_main}`)**: if
$\rho_{\max}^2 \lambda_\infty < 1$ (with $\mathbf{W}_n \succeq 0$ and $\bar{\mathbf{P}}_n \succeq
0$),
then there exists a valid stationary scheduling policy $\pi$ (independent of the initial state) that
stabilizes the delayed-CSI multi-sensor remote estimation system for every initial state
$(\bm{\phi}_0, \tilde{\mathbf{h}}_0)$ with $\phi_{0,n} \ge 1$. -/
theorem theorem2_sufficiency
    {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosSemidef) (hPBar : ∀ n, (PBar n).PosSemidef)
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hkey : maxProcessSpectralRadius A ^ 2 * delayedLambdaInf d M_mat < 1) :
    ∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      ∀ (ϕ₀ : N → ℕ), (∀ n, 1 ≤ ϕ₀ n) → ∀ (h₀ : M_tilde),
        IsAverageMeanSquareStable
          (delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar) := by
  classical
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  by_cases hρ_lt : maxProcessSpectralRadius A < 1
  · obtain ⟨m₀⟩ := ‹Nonempty M_freq›
    let π := persistentSerialPolicyOf e (fun (_ : ℕ) (_ : M_tilde) ↦ m₀)
    refine ⟨π, isValidSchedulingAction_persistentSerialPolicyOf e _, fun ϕ₀ _ h₀ ↦ ?_⟩
    rw [isAverageMeanSquareStable_iff_forall]
    intro n
    obtain ⟨κ, _, hκ⟩ := exists_estimationCost_upper_bound_of_perronRoot_lt_one (A n) (W n) (PBar n)
      ((perronRoot_le_maxProcessSpectralRadius A n).trans_lt hρ_lt)
    have _ : IsProbabilityMeasure (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) :=
      isProbabilityMeasure_delayedCSILaw d M_mat π hd hM ϕ₀ h₀
    exact (sensorLongTermCost_le_of_forall_le fun t _ ↦
      expectedSensorCost_le_of_forall_le (hW n) (hPBar n) hκ n t).trans_lt ENNReal.ofReal_lt_top
  · push Not at hρ_lt
    cases isEmpty_or_nonempty M_tilde with
    | inl _ =>
      obtain ⟨m₀⟩ := ‹Nonempty M_freq›
      exact ⟨persistentSerialPolicyOf e (fun (_ : ℕ) (_ : M_tilde) ↦ m₀),
        isValidSchedulingAction_persistentSerialPolicyOf e _, fun _ _ h₀ ↦ isEmptyElim h₀⟩
    | inr _ =>
      set ρMax : ℝ := maxProcessSpectralRadius A
      have hρMax_pos : 0 < ρMax ^ 2 := by have : 1 ≤ ρMax := hρ_lt; positivity
      have hlt_div : delayedLambdaInf d M_mat < (ρMax ^ 2)⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀' hρMax_pos]; exact hkey
      obtain ⟨⟨L, hL⟩, hL_lt⟩ := exists_lt_of_ciInf_lt hlt_div
      obtain ⟨v_star, hv_star⟩ := exists_tuple_eq_delayedLambdaL d M_mat hL.ne'
      let freqRule : ℕ → M_tilde → M_freq := fun a h ↦ v_star ⟨a % L, Nat.mod_lt a hL⟩ h
      let π := persistentSerialPolicyOf e freqRule
      refine ⟨π, isValidSchedulingAction_persistentSerialPolicyOf e freqRule, fun ϕ₀ hϕ₀ h₀ ↦ ?_⟩
      let failMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ :=
        fun ϕ h h' ↦ M_mat h h' * d h' (freqRule (ϕ (maxAoiSensor e ϕ)) h)
      let succMat : (N → ℕ) → Matrix M_tilde M_tilde ℝ :=
        fun ϕ h h' ↦ M_mat h h' * (1 - d h' (freqRule (ϕ (maxAoiSensor e ϕ)) h))
      have hsucc_row : ∀ ϕ h, ∑ h' : M_tilde, succMat ϕ h h' ≤ 1 := fun ϕ h ↦ by
        calc ∑ h' : M_tilde, succMat ϕ h h'
            ≤ ∑ h' : M_tilde, M_mat h h' * 1 :=
              Finset.sum_le_sum fun h' _ ↦ mul_le_mul_of_nonneg_left
                (sub_le_self 1 ((isValidDropProbMatrix_def d).mp hd h' _).1) (hM.1 h h')
          _ = 1 := by
              simp only [mul_one]
              exact sum_row_of_mem_rowStochastic hM h
      let stepMat : Fin L → Matrix M_tilde M_tilde ℝ :=
        fun r ↦ delayedFailureMatrix d M_mat (v_star r)
      have hstep_row : ∀ r h, ∑ h' : M_tilde, stepMat r h h' ≤ 1 := fun r h ↦ by
        calc ∑ h' : M_tilde, stepMat r h h'
            = ∑ h' : M_tilde, M_mat h h' * d h' (v_star r h) := rfl
          _ ≤ ∑ h' : M_tilde, M_mat h h' * 1 :=
              Finset.sum_le_sum fun h' _ ↦ mul_le_mul_of_nonneg_left
                ((isValidDropProbMatrix_def d).mp hd h' (v_star r h)).2 (hM.1 h h')
          _ = 1 := by
              simp only [mul_one]
              exact sum_row_of_mem_rowStochastic hM h
      let blockProd : ℕ → Matrix M_tilde M_tilde ℝ :=
        Nat.rec 1 (fun r acc ↦ acc * stepMat ⟨r % L, Nat.mod_lt r hL⟩)
      have hblock_eq_le : ∀ r : ℕ, ∀ (hr : r ≤ L),
          blockProd r = delayedFailureProd d M_mat r
            (fun j : Fin r ↦ v_star ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) := by
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          have hr_lt : r < L := hr
          have hr_le : r ≤ L := Nat.le_of_succ_le hr
          change blockProd r * stepMat ⟨r % L, Nat.mod_lt r hL⟩ =
            delayedFailureProd d M_mat (r + 1)
              (fun j : Fin (r + 1) ↦ v_star ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
          rw [ih hr_le, delayedFailureProd_succ]
          have hmat : stepMat ⟨r % L, Nat.mod_lt r hL⟩ =
              delayedFailureMatrix d M_mat (v_star ⟨r, hr_lt⟩) := by
            dsimp [stepMat]
            congr 2
            exact Fin.ext (Nat.mod_eq_of_lt hr_lt)
          rw [hmat]
          congr 2
      have hblock_L : blockProd L = delayedFailureProd d M_mat L v_star :=
        hblock_eq_le L le_rfl
      set lam_L : ℝ := delayedLambdaL d M_mat L
      have hlam_L_nn : 0 ≤ lam_L := delayedLambdaL_nonneg d M_mat L
      set θ₁ : ℝ := (lam_L + (ρMax ^ 2)⁻¹) / 2
      have hθ₁_pos : 0 < θ₁ := by
        have hinv_pos : 0 < (ρMax ^ 2)⁻¹ := inv_pos.mpr hρMax_pos
        have h1 : lam_L + (ρMax ^ 2)⁻¹ > 0 := by linarith
        dsimp [θ₁]
        linarith
      have hlam_L_lt_θ₁ : lam_L < θ₁ := by
        have : lam_L < (ρMax ^ 2)⁻¹ := hL_lt
        dsimp [θ₁]
        linarith
      have hθ₁_lt_inv : θ₁ < (ρMax ^ 2)⁻¹ := by
        have : lam_L < (ρMax ^ 2)⁻¹ := hL_lt
        dsimp [θ₁]
        linarith
      have hinv_le_one : (ρMax ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      set θ_L : ℝ := θ₁ ^ L
      have hblock_lt : (blockProd L).perronRoot < θ_L := by
        rw [hblock_L, show (delayedFailureProd d M_mat L v_star).perronRoot = lam_L ^ L from by
          have h1 : (((delayedFailureProd d M_mat L v_star).perronRoot) ^ (1 / (L : ℝ))) ^ L =
              lam_L ^ L := by rw [hv_star]
          rwa [one_div, Real.rpow_inv_natCast_pow (Matrix.perronRoot_nonneg _) hL.ne'] at h1]
        exact pow_lt_pow_left₀ hlam_L_lt_θ₁ hlam_L_nn hL.ne'
      obtain ⟨C_run, ρ_run, hC_run_ge, hρ_run_pos, hρ_run_lt, hrun⟩ :=
        cyclic_failRun_rowSum_le e hL stepMat
          (fun r h h' ↦ delayedFailureMatrix_nonneg hd hM.1 (v_star r) h h')
          hstep_row (fun _ ↦ rfl) blockProd rfl (fun _ ↦ rfl) hblock_lt
          (pow_le_one₀ hθ₁_pos.le (hθ₁_lt_inv.le.trans hinv_le_one))
      rw [show θ_L ^ (1 / (L : ℝ)) = θ₁ from by
        dsimp [θ_L]; rw [one_div, Real.pow_rpow_inv_natCast hθ₁_pos.le hL.ne']] at hρ_run_lt
      have hρ_run_lt_one : ρ_run < 1 := hρ_run_lt.trans (hθ₁_lt_inv.trans_le hinv_le_one)
      have hprod_lt_one : ρMax ^ 2 * ρ_run < 1 :=
        (mul_lt_mul_of_pos_left (hρ_run_lt.trans hθ₁_lt_inv) hρMax_pos).trans_eq
          (mul_inv_cancel₀ hρMax_pos.ne')
      let κ_ker := delayedCSIKernel d M_mat π
      have _ : IsMarkovKernel κ_ker := isMarkovKernel_delayedCSIKernel π hd hM
      set C_exp : ℝ := (C_run / ρ_run) ^ Fintype.card N
      have hC_exp_nn : 0 ≤ C_exp := by positivity
      have hkernel_tail (n : N) (k : ℕ) {ϕ : N → ℕ} (hϕ : ∀ m, 1 ≤ ϕ m) (h : M_tilde) :
          (((κ_ker ^ k) (ϕ, h)) {x | k + 1 ≤ x.1 n}).toReal ≤
            C_exp * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k) :=
        persistentSerial_kernel_pow_tail_le_exp e
          (fun ϕ h h' ↦ mul_nonneg (hM.1 h h') ((isValidDropProbMatrix_def d).mp hd h' _).1)
          (fun ϕ h h' ↦ mul_nonneg (hM.1 h h')
            (sub_nonneg.mpr ((isValidDropProbMatrix_def d).mp hd h' _).2))
          hsucc_row hC_run_ge hρ_run_pos hρ_run_lt_one hrun κ_ker
          (lintegral_delayedCSIKernel_persistentSerial e d M_mat freqRule) k hϕ h n
      rw [isAverageMeanSquareStable_iff_forall]
      intro n
      set ε : ℝ := (1 - ρMax ^ 2 * ρ_run) / (2 * ρ_run)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hprod_lt_one) (by positivity)
      set r : ℝ := ρMax ^ 2 + ε
      have hr_gt_one : 1 < r := by
        have hsq : 1 ≤ ρMax ^ 2 := by nlinarith
        dsimp [r]
        linarith
      set q : ℝ := r * ρ_run
      have hq_pos : 0 < q := mul_pos (lt_trans zero_lt_one hr_gt_one) hρ_run_pos
      have hq_lt_one : q < 1 := by
        have hε_mul : ε * ρ_run = (1 - ρMax ^ 2 * ρ_run) / 2 := by
          dsimp [ε]; field_simp [hρ_run_pos.ne']
        dsimp [q, r]; linarith
      set ε_n : ℝ := r - (A n).perronRoot ^ 2
      have hρn_sq_le : (A n).perronRoot ^ 2 ≤ ρMax ^ 2 :=
        pow_le_pow_left₀ (Matrix.perronRoot_nonneg (A n))
          (perronRoot_le_maxProcessSpectralRadius A n) 2
      have hεn_pos : 0 < ε_n := by dsimp [ε_n, r]; linarith
      have hr_eq : (A n).perronRoot ^ 2 + ε_n = r := by dsimp [ε_n]; ring
      obtain ⟨κ_cost, _, hup⟩ := lemma1_estimationCost_upper_bound_of_one_lt
        (A n) (W n) (PBar n) hεn_pos (by rw [hr_eq]; exact hr_gt_one)
      let bound : ℕ → ℝ := fun i ↦ κ_cost * r ^ i
      let tail : ℕ → ℝ := fun k ↦ C_exp * ((k + 1 : ℝ) ^ Fintype.card N * ρ_run ^ k)
      have hsum_q : Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ Fintype.card N * q ^ k) :=
        summable_nat_add_one_pow_mul (Fintype.card N) hq_pos hq_lt_one
      set S_sum : ℝ := ∑' k : ℕ, (k + 1 : ℝ) ^ Fintype.card N * q ^ k
      let B_n : ℝ := (κ_cost * r ^ ϕ₀ n * C_exp) * S_sum + (κ_cost * r * C_exp) * S_sum
      have _ : IsProbabilityMeasure (delayedCSILaw d M_mat π hd hM ϕ₀ h₀) :=
        isProbabilityMeasure_delayedCSILaw d M_mat π hd hM ϕ₀ h₀
      have hstep_le : ∀ t : ℕ, 1 ≤ t →
          delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar n t ≤ B_n := by
        intro t _
        have htail_lt : ∀ k < t,
            (delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | k + 1 ≤ (ω t).1 n}).toReal ≤ tail k :=
          fun k hk ↦ delayedCSILaw_tail_prob_le hd hM π hϕ₀ h₀ n hC_exp_nn hρ_run_pos.le
            (hkernel_tail n) hk.le
        have htail_top :
            (delayedCSILaw d M_mat π hd hM ϕ₀ h₀ {ω | t + ϕ₀ n ≤ (ω t).1 n}).toReal ≤ tail t := by
          have h1 : 1 ≤ ϕ₀ n := hϕ₀ n
          have hsub : {ω : ℕ → (N → ℕ) × M_tilde | t + ϕ₀ n ≤ (ω t).1 n} ⊆
              {ω : ℕ → (N → ℕ) × M_tilde | t + 1 ≤ (ω t).1 n} := fun _ hω ↦ by
            change t + ϕ₀ n ≤ _ at hω; change t + 1 ≤ _; omega
          exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
            (delayedCSILaw_tail_prob_le hd hM π hϕ₀ h₀ n hC_exp_nn hρ_run_pos.le
              (hkernel_tail n) le_rfl)
        have hexp_le := expectedSensorCost_le_of_tail_bound (hW n) (hPBar n)
          (by filter_upwards [delayedCSILaw_ae_aoi_le_or_eq d M_mat π hd hM ϕ₀ h₀ t] with ω hω
              exact ⟨(hω n).1 (hϕ₀ n), (hω n).2⟩)
          (fun i ↦ show 0 ≤ κ_cost * r ^ i by positivity)
          (fun i ↦ (hr_eq ▸ hup i).le) htail_lt htail_top
        have h1_le : bound (t + ϕ₀ n) * tail t ≤ (κ_cost * r ^ ϕ₀ n * C_exp) * S_sum := by
          rw [show bound (t + ϕ₀ n) * tail t =
              (κ_cost * r ^ ϕ₀ n * C_exp) * ((t + 1 : ℝ) ^ Fintype.card N * q ^ t) from by
            dsimp [bound, tail]
            rw [pow_add, show q ^ t = r ^ t * ρ_run ^ t from mul_pow r ρ_run t]
            ring]
          exact mul_le_mul_of_nonneg_left (hsum_q.le_tsum t fun _ _ ↦ by positivity) (by positivity)
        have h2_le : ∑ k ∈ Finset.range t, bound (k + 1) * tail k ≤
            (κ_cost * r * C_exp) * S_sum := by
          rw [show ∑ k ∈ Finset.range t, bound (k + 1) * tail k =
              (κ_cost * r * C_exp) *
                ∑ k ∈ Finset.range t, (k + 1 : ℝ) ^ Fintype.card N * q ^ k from by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp [bound, tail]
            rw [pow_succ', show q ^ k = r ^ k * ρ_run ^ k from mul_pow r ρ_run k]
            ring]
          exact mul_le_mul_of_nonneg_left
            (hsum_q.sum_le_tsum (Finset.range t) fun _ _ ↦ by positivity) (by positivity)
        exact hexp_le.trans (add_le_add h1_le h2_le)
      exact (sensorLongTermCost_le_of_forall_le hstep_le).trans_lt ENNReal.ofReal_lt_top

/-- **Theorem 2 (`\label{theo:main1}`, `\label{eq:lambda_main}`)**: under Assumption 2 (Known
Previous Channel State), for an $N$-sensor-$M$-frequency remote estimation system with irreducible
cascaded channel transition matrix $\tilde{\mathbf{M}}$, $\mathbf{W}_n \succ 0$, and
$\bar{\mathbf{P}}_n \succ 0$, there exists a valid stationary scheduling policy $\pi$ stabilizing
the delayed-CSI multi-sensor Markov chain if and only if
$$\rho_{\max}^2 \lambda_\infty < 1.$$ -/
theorem theorem2_delayedCSI_stability_iff
    {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef)
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible)
    {ϕ₀ : N → ℕ} (hϕ₀ : ∀ n, 1 ≤ ϕ₀ n) (h₀ : M_tilde) :
    (∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      IsAverageMeanSquareStable
        (delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) ↔
      maxProcessSpectralRadius A ^ 2 * delayedLambdaInf d M_mat < 1 := by
  refine ⟨fun ⟨π, _, hstab⟩ ↦ theorem2_necessity A W PBar hW hPBar hd hM hM_irr π hϕ₀ h₀ hstab,
    fun hkey ↦ ?_⟩
  obtain ⟨π, hπ, hstab⟩ := theorem2_sufficiency A W PBar
    (fun n ↦ (hW n).posSemidef) (fun n ↦ (hPBar n).posSemidef) hd hM hkey
  exact ⟨π, hπ, hstab ϕ₀ hϕ₀ h₀⟩

/-- Uniform-over-initial-states equivalence for **Theorem 2 (`\label{theo:main1}`,
`\label{eq:lambda_main}`)**: there exists a valid stationary scheduling policy $\pi$ stabilizing
the delayed-CSI system for all initial states $(\bm{\phi}_0, \tilde{\mathbf{h}}_0)$ with
$\phi_{0,n} \ge 1$ if and only if $\rho_{\max}^2 \lambda_\infty < 1$. -/
theorem theorem2_delayedCSI_stability_forall_iff
    {N M_tilde M_freq : Type*}
    [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M_tilde] [Nonempty M_tilde] [DecidableEq M_tilde]
    [Fintype M_freq] [Nonempty M_freq]
    [MeasurableSpace M_tilde] [DiscreteMeasurableSpace M_tilde]
    {l : N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (A W PBar : ∀ n : N, Matrix (l n) (l n) ℝ)
    (hW : ∀ n, (W n).PosDef) (hPBar : ∀ n, (PBar n).PosDef)
    {d : Matrix M_tilde M_freq ℝ} (hd : IsValidDropProbMatrix d)
    {M_mat : Matrix M_tilde M_tilde ℝ} (hM : M_mat ∈ rowStochastic ℝ M_tilde)
    (hM_irr : M_mat.IsIrreducible) :
    (∃ π : StationarySchedulingPolicy N M_tilde M_freq,
      (∀ ϕ h, IsValidSchedulingAction (π ϕ h)) ∧
      ∀ (ϕ₀ : N → ℕ), (∀ n, 1 ≤ ϕ₀ n) → ∀ (h₀ : M_tilde),
        IsAverageMeanSquareStable
          (delayedCSIExpectedCost d M_mat π hd hM ϕ₀ h₀ A W PBar)) ↔
      maxProcessSpectralRadius A ^ 2 * delayedLambdaInf d M_mat < 1 :=
  ⟨fun ⟨π, _, hstab⟩ ↦ let ⟨h₀⟩ := ‹Nonempty M_tilde›
      theorem2_necessity A W PBar hW hPBar hd hM hM_irr π (fun _ ↦ le_rfl) h₀
        (hstab (fun _ ↦ 1) (fun _ ↦ le_rfl) h₀),
    fun hkey ↦ theorem2_sufficiency A W PBar
      (fun n ↦ (hW n).posSemidef) (fun n ↦ (hPBar n).posSemidef) hd hM hkey⟩

end Theorem2DelayedCSI

end Papers.arxiv_2203_16826
