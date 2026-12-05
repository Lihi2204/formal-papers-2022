module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Leung, Frank Permenter, Ilya
   Kolmanovsky, "A Computationally Governed Log-domain Interior-point Method for Model
   Predictive Control", arXiv:2205.05648, https://arxiv.org/abs/2205.05648. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05648.ProblemSetup

/-!
# Nominal Tracking MPC Stability and Target Admissibility (`arXiv:2205.05648`, Section II)

This module formalizes the nominal closed-loop MPC stability theorem and reference admissibility
assumption from Section II of Jordan Leung, Frank Permenter, and Ilya V. Kolmanovsky,
*A Computationally Governed Log-domain Interior-point Method for Model Predictive Control*
(`arXiv:2205.05648`):

- Shifted LQR-appended control sequence $\mu_{\mathrm{shift}}$ and one-step recursive
  feasibility of $\Gamma_N$.
- One-step Bellman value decrease $V_N(A x + B u^*(x, v), v) \le V_N(x, v) -
  \lVert x - \bar{x}_v \rVert_Q^2$ under the DARE.
- **Theorem 1**: Recursive feasibility $(x_k, v) \in \Gamma_N$,
  pointwise-in-time output constraint satisfaction $y_k \in \mathcal{Y}$, asymptotic convergence
  $\lim_{k \to \infty} x_k = \bar{x}_v$, and Lyapunov + asymptotic stability of $\bar{x}_v$
  when $v \in \mathrm{Int}\,\mathcal{V}$ under closed-loop MPC dynamics.
- **Assumption 4**: Target reference $r \in \mathrm{Int}\,\mathcal{V}$.

## Main declarations

- `Papers.arxiv_2205_05648.shiftedControlSeq`,
  `Papers.arxiv_2205_05648.isMPCFeasible_shiftedControlSeq`,
  `Papers.arxiv_2205_05648.mpcCost_shiftedControlSeq_le`,
  `Papers.arxiv_2205_05648.mpcOptimalValue_step_le`.
- `Papers.arxiv_2205_05648.closedLoopTrajectory`,
  `Papers.arxiv_2205_05648.stabilityOfMPC`,
  `Papers.arxiv_2205_05648.IsAssumption4`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2205.05648`):
- `\label{thm:stabilityOfMPC}`, `\label{eq:closedLoopMPCDynamics}` (lines 206–212).
- `\label{ass:referenceInV}` (lines 214–216).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. Quadratic-Form Bounds and Shifted LQR-Appended Control Sequence -/

section ShiftedFeasibility

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- Entrywise $\ell_1$ upper bound $\lvert x^\top M x \rvert \le C_M \lVert x \rVert_\infty^2$. -/
theorem abs_dotProduct_mulVec_le [Fintype ιx] (M : Matrix ιx ιx ℝ) (x : ιx → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (∑ i : ιx, ∑ j : ιx, |M i j|) * ‖x‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec]
  calc
    |∑ i : ιx, x i * ∑ j : ιx, M i j * x j|
        ≤ ∑ i : ιx, |x i * ∑ j : ιx, M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ιx, |x i| * |∑ j : ιx, M i j * x j| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ιx, ‖x‖ * (∑ j : ιx, |M i j| * ‖x‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul (norm_le_pi_norm x i) ?_ (abs_nonneg _) (norm_nonneg x)
          calc
            |∑ j : ιx, M i j * x j| ≤ ∑ j : ιx, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : ιx, |M i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
            _ ≤ ∑ j : ιx, |M i j| * ‖x‖ :=
                  Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ i : ιx, ∑ j : ιx, |M i j|) * ‖x‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coercive lower bound $c_Q \lVert x \rVert_\infty^2 \le x^\top Q x$ with $c_Q > 0$ for any
positive-definite matrix $Q \succ 0$. -/
theorem exists_pos_lower_bound_of_posDef [Fintype ιx] {Q : Matrix ιx ιx ℝ} (hQ : Q.PosDef) :
    ∃ cQ : ℝ, 0 < cQ ∧ ∀ x : ιx → ℝ, cQ * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Q *ᵥ x) := by
  by_cases hEmpty : IsEmpty ιx
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · rw [not_isEmpty_iff] at hEmpty
    have hSphereComp : IsCompact (Metric.sphere (0 : ιx → ℝ) 1) :=
      isCompact_sphere (0 : ιx → ℝ) 1
    have hSphereNe : (Metric.sphere (0 : ιx → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hCont : Continuous fun y : ιx → ℝ ↦ y ⬝ᵥ (Q *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨y₀, hy₀Mem, hy₀Min⟩ := hSphereComp.exists_isMinOn hSphereNe hCont.continuousOn
    have hy₀Norm : ‖y₀‖ = 1 := by simpa using hy₀Mem
    have hy₀Ne : y₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy₀Norm
      exact zero_ne_one hy₀Norm
    have hcQPos : 0 < y₀ ⬝ᵥ (Q *ᵥ y₀) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hy₀Ne
    refine ⟨y₀ ⬝ᵥ (Q *ᵥ y₀), hcQPos, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hNormPos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u : ιx → ℝ := ‖x‖⁻¹ • x
      have huMem : u ∈ Metric.sphere (0 : ιx → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hNormPos), inv_mul_cancel₀ (ne_of_gt hNormPos)]
      have hMinU : y₀ ⬝ᵥ (Q *ᵥ y₀) ≤ u ⬝ᵥ (Q *ᵥ u) := hy₀Min huMem
      have hScale : u ⬝ᵥ (Q *ᵥ u) = (‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x)) := by
        simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [ne_of_gt hNormPos]
      rw [hScale] at hMinU
      have hSqPos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hNormPos
      have hMul := mul_le_mul_of_nonneg_left hMinU (le_of_lt hSqPos)
      have hCancel : ‖x‖ ^ 2 * ((‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x))) = x ⬝ᵥ (Q *ᵥ x) := by
        field_simp [ne_of_gt hSqPos]
      linarith

/-- **Shifted LQR-appended control sequence**
$\mu_{\mathrm{shift}} = (\mu_1, \dots, \mu_{N-1}, u_{\mathrm{LQR}}(\xi_N, v))$ constructed from a
control sequence $\mu = (\mu_0, \dots, \mu_{N-1})$ starting at $x$. -/
def shiftedControlSeq [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) (N : ℕ) (μ : Fin N → (ιu → ℝ)) : Fin N → (ιu → ℝ) :=
  fun i ↦
    if hi : i.val + 1 < N then
      μ ⟨i.val + 1, hi⟩
    else
      lqrTrackingFeedback Gx Gu K (mpcStateSeq A B x μ N) v

/-- State trajectory generated by `shiftedControlSeq` starting from $x_+ = A x + B \mu_0$:
for $k < N$ it equals $\xi_{k+1}$, and at $k = N$ it equals $A \xi_N + B u_{\mathrm{LQR}}(\xi_N, v)
= x_1^{\mathrm{LQR}}(\xi_N, v)$. -/
theorem mpcStateSeq_shiftedControlSeq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → (ιu → ℝ))
    {k : ℕ} (hk : k ≤ N) :
    mpcStateSeq A B (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩)
        (shiftedControlSeq A B Gx Gu K x v N μ) k =
      if k < N then
        mpcStateSeq A B x μ (k + 1)
      else
        lqrTraj A B Gx K (mpcStateSeq A B x μ N) v 1 := by
  induction k with
  | zero =>
    have h0LtN : 0 < N := hN
    rw [mpcStateSeq_zero, ite_eq_left h0LtN]
    exact (mpcStateSeq_succ_fin A B x μ ⟨0, hN⟩).symm
  | succ k ih =>
    have hkLtN : k < N := Nat.lt_of_succ_le hk
    have hStep := mpcStateSeq_succ_fin A B (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩)
      (shiftedControlSeq A B Gx Gu K x v N μ) ⟨k, hkLtN⟩
    rw [hStep, ih (Nat.le_of_succ_le hk), ite_eq_left hkLtN]
    simp only [shiftedControlSeq]
    by_cases hk1 : k + 1 < N
    · rw [ite_eq_left hk1, dite_eq_left hk1]
      exact (mpcStateSeq_succ_fin A B x μ ⟨k + 1, hk1⟩).symm
    · have hk1Eq : k + 1 = N := Nat.le_antisymm hk (Nat.not_lt.mp hk1)
      rw [ite_eq_right hk1, dite_eq_right hk1, hk1Eq]
      rw [lqrTraj_succ hEq, lqrTraj_zero]

/-- **Recursive feasibility of `shiftedControlSeq`**: if $N \ge 1$ and $\mu$ is feasible for
$\mathcal{P}_N(x, v)$, then `shiftedControlSeq` is feasible for
$\mathcal{P}_N(A x + B \mu_0, v)$. -/
theorem isMPCFeasible_shiftedControlSeq [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μ) :
    IsMPCFeasible A B C D Gx Gu K Y h N (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩) v
      (shiftedControlSeq A B Gx Gu K x v N μ) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mpcStateSeq_shiftedControlSeq hEq K x v hN μ (Nat.le_of_lt i.isLt), ite_eq_left i.isLt]
    simp only [shiftedControlSeq]
    by_cases hi1 : i.val + 1 < N
    · rw [dite_eq_left hi1]
      exact hFeas.1 ⟨i.val + 1, hi1⟩
    · have hi1Eq : i.val + 1 = N := Nat.le_antisymm i.isLt (Nat.not_lt.mp hi1)
      rw [dite_eq_right hi1, hi1Eq]
      exact mem_maxAdmissibleSet_zero_output hFeas.2
  · rw [mpcStateSeq_shiftedControlSeq hEq K x v hN μ le_rfl, ite_eq_right (lt_irrefl N)]
    have hNext := mem_maxAdmissibleSet_step hEq K hFeas.2
    rw [lqrTraj_succ hEq, lqrTraj_zero]
    exact hNext

/-- One-step invariance of $\Gamma_N$ under any feasible control sequence $\mu$ when $N \ge 1$. -/
theorem feasibleParamSet_step_of_feasible [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μ) :
    (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N :=
  ⟨shiftedControlSeq A B Gx Gu K x v N μ, isMPCFeasible_shiftedControlSeq hEq K hN hFeas⟩

/-- Pointwise output constraint satisfaction $C x + D \mu_0 \in \mathcal{Y}$ for any feasible
control sequence $\mu$ when $N \ge 1$. -/
theorem zero_output_mem_constraintSet_of_feasible [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μ) :
    constrainedOutput C D x (μ ⟨0, hN⟩) ∈ constraintSet Y h := by
  simpa using hFeas.1 ⟨0, hN⟩

end ShiftedFeasibility

/-! ### 2. Shifted Bellman Cost Decrease and Nominal MPC Stability -/

section NominalMPCStability

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- **Shifted cost decrease identity**: under the DARE $P = \mathrm{riccatiStep}\ A\ B\ Q\ R\ P$
and $K = \mathrm{lqrGain}\ A\ B\ R\ P$, for any control sequence $\mu$ ($N \ge 1$),
$$J_N(A x + B \mu_0, v, \mu_{\mathrm{shift}}) =
  J_N(x, v, \mu) - \lVert x - \bar{x}_v \rVert_Q^2 - \lVert \mu_0 - \bar{u}_v \rVert_R^2.$$ -/
theorem mpcCost_shiftedControlSeq_eq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    {N : ℕ} (hN : 1 ≤ N) (x : ιx → ℝ) (v : ιv → ℝ) (μ : Fin N → (ιu → ℝ)) :
    mpcCost A B Q R P Gx Gu (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩) v
        (shiftedControlSeq A B Gx Gu (Matrix.lqrGain A B R P) x v N μ) =
      mpcCost A B Q R P Gx Gu x v μ -
        ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) -
        ((μ ⟨0, hN⟩ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ ⟨0, hN⟩ - eqControl Gu v))) := by
  set K := Matrix.lqrGain A B R P
  set μ_s := shiftedControlSeq A B Gx Gu K x v N μ
  set x₁ := A *ᵥ x + B *ᵥ μ ⟨0, hN⟩
  set ξN := mpcStateSeq A B x μ N
  set eN := ξN - eqState Gx v
  set uLQR := lqrTrackingFeedback Gx Gu K ξN v
  have hTermShift : mpcStateSeq A B x₁ μ_s N - eqState Gx v =
      A *ᵥ eN + B *ᵥ (uLQR - eqControl Gu v) := by
    rw [mpcStateSeq_shiftedControlSeq hEq K x v hN μ le_rfl]
    simp only [lt_irrefl, ↓reduceIte, lqrTraj_succ hEq, lqrTraj_zero]
    have hFixed := (eqState_fixed (C := (0 : Matrix PUnit.{1} ιx ℝ)) (D := 0) hEq v).1
    rw [Matrix.mulVec_sub (A := A), Matrix.mulVec_sub (A := B)]
    ext j
    have hFj := congrFun hFixed j
    simp only [Pi.add_apply, Pi.sub_apply, ξN, uLQR] at hFj ⊢
    linarith
  have hLQRBellman :
      (eN ⬝ᵥ (Q *ᵥ eN)) + ((uLQR - eqControl Gu v) ⬝ᵥ (R *ᵥ (uLQR - eqControl Gu v))) +
        ((mpcStateSeq A B x₁ μ_s N - eqState Gx v) ⬝ᵥ
          (P *ᵥ (mpcStateSeq A B x₁ μ_s N - eqState Gx v))) =
      eN ⬝ᵥ (P *ᵥ eN) := by
    rw [hTermShift]
    have hStep := (Matrix.lqr_step_cost_eq_iff A B Q hR hP eN (uLQR - eqControl Gu v)).mpr ?_
    · rw [hdare] at hStep
      exact hStep
    · exact sub_sub_cancel_left (eqControl Gu v) (K *ᵥ eN)
  -- Split `Fin N` sum on `x₁, μ_s` at `Fin.last (N - 1)` and on `x, μ` at `0`
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  change ((mpcStateSeq A B x₁ μ_s (M + 1) - eqState Gx v) ⬝ᵥ
        (P *ᵥ (mpcStateSeq A B x₁ μ_s (M + 1) - eqState Gx v))) +
      ∑ i : Fin (M + 1),
        (((mpcStateSeq A B x₁ μ_s i.val - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x₁ μ_s i.val - eqState Gx v))) +
          ((μ_s i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ_s i - eqControl Gu v)))) =
    ((mpcStateSeq A B x μ (M + 1) - eqState Gx v) ⬝ᵥ
          (P *ᵥ (mpcStateSeq A B x μ (M + 1) - eqState Gx v))) +
        ∑ i : Fin (M + 1),
          (((mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
              (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v))) +
            ((μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v)))) -
      ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) -
      ((μ ⟨0, hN⟩ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ ⟨0, hN⟩ - eqControl Gu v)))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hLast : ((mpcStateSeq A B x₁ μ_s (Fin.last M).val - eqState Gx v) ⬝ᵥ
        (Q *ᵥ (mpcStateSeq A B x₁ μ_s (Fin.last M).val - eqState Gx v))) +
      ((μ_s (Fin.last M) - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ_s (Fin.last M) - eqControl Gu v))) =
      (eN ⬝ᵥ (Q *ᵥ eN)) + ((uLQR - eqControl Gu v) ⬝ᵥ (R *ᵥ (uLQR - eqControl Gu v))) := by
    have hLt : (Fin.last M).val < M + 1 := (Fin.last M).isLt
    have hNotLt : ¬((Fin.last M).val + 1 < M + 1) := by simp
    rw [mpcStateSeq_shiftedControlSeq hEq K x v (Nat.le_add_left 1 M) μ (Nat.le_of_lt hLt),
      ite_eq_left hLt]
    simp only [Fin.val_last, μ_s, shiftedControlSeq, eN, ξN, uLQR]
    split_ifs with hBad
    · exact absurd hBad hNotLt
    · rfl
  have hMid : (∑ i : Fin M,
      (((mpcStateSeq A B x₁ μ_s i.castSucc.val - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (mpcStateSeq A B x₁ μ_s i.castSucc.val - eqState Gx v))) +
        ((μ_s i.castSucc - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ_s i.castSucc - eqControl Gu v))))) =
      ∑ i : Fin M,
        (((mpcStateSeq A B x μ i.succ.val - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x μ i.succ.val - eqState Gx v))) +
          ((μ i.succ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i.succ - eqControl Gu v)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiLt : i.castSucc.val < M + 1 := i.castSucc.isLt
    have hi1Lt : i.castSucc.val + 1 < M + 1 := Nat.succ_lt_succ i.isLt
    rw [mpcStateSeq_shiftedControlSeq hEq K x v (Nat.le_add_left 1 M) μ (Nat.le_of_lt hiLt),
      ite_eq_left hiLt]
    simp only [Fin.val_castSucc, Fin.val_succ, μ_s, shiftedControlSeq]
    split_ifs with hOk
    · rfl
    · exact absurd hi1Lt hOk
  rw [hLast, hMid]
  have hZeroState : mpcStateSeq A B x μ (0 : Fin (M + 1)).val = x := rfl
  have hZeroCtrl : (0 : Fin (M + 1)) = ⟨0, hN⟩ := rfl
  rw [hZeroState, hZeroCtrl]
  dsimp only [eN, ξN] at hLQRBellman
  linarith

/-- **One-step optimal value decrease**: for $N \ge 1$ and any optimal control sequence $\mu^*$ of
$\mathcal{P}_N(x, v)$,
$$V_N(A x + B u^*(x, v), v) \le V_N(x, v) - \lVert x - \bar{x}_v \rVert_Q^2.$$ -/
theorem mpcOptimalValue_step_le [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)}
    (hOpt : IsMPCOptimal A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v μ) :
    mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N
        (A *ᵥ x + B *ᵥ μ ⟨0, hN⟩) v ≤
      mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v -
        ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
  set K := Matrix.lqrGain A B R P
  have hShiftFeas := isMPCFeasible_shiftedControlSeq hEq K hN hOpt.1
  have hValLe := mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h hShiftFeas
  have hCostEq := mpcCost_shiftedControlSeq_eq hEq hR hP hdare hN x v μ
  have hRNonneg : 0 ≤ (μ ⟨0, hN⟩ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ ⟨0, hN⟩ - eqControl Gu v)) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
  linarith [hOpt.2]

/-- Closed-loop state trajectory $x_{k+1} = A x_k + B u_{\mathrm{law}}(x_k, v)$ starting from
$x_0$ under a feedback policy $u_{\mathrm{law}}$ and constant reference command $v$. -/
def closedLoopTrajectory [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (uLaw : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ))
    (x₀ : ιx → ℝ) (v : ιv → ℝ) : ℕ → (ιx → ℝ)
  | 0 => x₀
  | k + 1 => A *ᵥ closedLoopTrajectory A B uLaw x₀ v k +
      B *ᵥ uLaw (closedLoopTrajectory A B uLaw x₀ v k) v

/-- At $k = 0$, `closedLoopTrajectory` equals $x_0$. -/
@[simp, grind =]
lemma closedLoopTrajectory_zero [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (uLaw : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ)) (x₀ : ιx → ℝ) (v : ιv → ℝ) :
    closedLoopTrajectory A B uLaw x₀ v 0 = x₀ :=
  rfl

/-- One-step recursion for `closedLoopTrajectory`. -/
@[simp, grind =]
lemma closedLoopTrajectory_succ [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (uLaw : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ)) (x₀ : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) :
    closedLoopTrajectory A B uLaw x₀ v (k + 1) =
      A *ᵥ closedLoopTrajectory A B uLaw x₀ v k +
        B *ᵥ uLaw (closedLoopTrajectory A B uLaw x₀ v k) v :=
  rfl

/-- **Theorem 1**: Under Assumptions 1–3, the stabilizing DARE
solution $P \succ 0$ (`Matrix.IsStabilizingDARE A B Q R P`), horizon $N \ge 1$, and an optimal
tracking MPC feedback law $u^*(x, v) = \Xi \mu^*(x, v)$, for every $(x_0, v) \in \Gamma_N$:
1. $(x_k, v) \in \Gamma_N$ for all $k \in \mathbb{N}$ (recursive feasibility);
2. $y_k = C x_k + D u^*(x_k, v) \in \mathcal{Y}$ for all $k \in \mathbb{N}$ (pointwise output
   constraint satisfaction);
3. $\lim_{k \to \infty} x_k = \bar{x}_v$ (convergence to the target equilibrium);
4. If additionally $v \in \mathrm{Int}\,\mathcal{V}$, then $\bar{x}_v$ is Lyapunov and
   asymptotically stable: for every $\varepsilon > 0$ there exists $\delta > 0$ such that
   $\lVert x_0 - \bar{x}_v \rVert < \delta$ implies $(x_0, v) \in \Gamma_N$,
   $\lVert x_k - \bar{x}_v \rVert < \varepsilon$ for all $k \in \mathbb{N}$, and
   $\lim_{k \to \infty} x_k = \bar{x}_v$. -/
theorem stabilityOfMPC [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv] [DecidableEq ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιv ιx ℝ} {F : Matrix ιv ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιv ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h)
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (_hAss2 : IsAssumption2 Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hAss3 : IsAssumption3 Q R) (hP : P.PosDef)
    (hdare : Matrix.IsStabilizingDARE A B Q R P)
    {N : ℕ} [NeZero N]
    {μStar : (ιx → ℝ) → (ιv → ℝ) → Fin N → (ιu → ℝ)}
    (hμStar : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      IsMPCOptimal A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v (μStar x v)) :
    let K := Matrix.lqrGain A B R P
    let uStar : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
      fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μStar x v p.1 p.2)
    (∀ x₀ v, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uStar x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uStar x₀ v k)
        (uStar (closedLoopTrajectory A B uStar x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uStar x₀ v) atTop (𝓝 (eqState Gx v))) ∧
    (∀ v, v ∈ interior (admissibleRefSet C D Gx Gu Y h) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : ιx → ℝ, ‖x₀ - eqState Gx v‖ < δ →
        (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
        (∀ k : ℕ, ‖closedLoopTrajectory A B uStar x₀ v k - eqState Gx v‖ < ε) ∧
        Tendsto (closedLoopTrajectory A B uStar x₀ v) atTop (𝓝 (eqState Gx v))) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  set K := Matrix.lqrGain A B R P
  set uStar : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
    fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μStar x v p.1 p.2)
  have huStarEq : ∀ x v, uStar x v = μStar x v ⟨0, hN⟩ := fun x v ↦ by
    simpa [uStar] using firstControlSelector_mulVec N (μStar x v)
  obtain ⟨cQ, hcQPos, hQlb⟩ := exists_pos_lower_bound_of_posDef hAss3.1
  have hTrajProp : ∀ x₀ v, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uStar x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uStar x₀ v k)
        (uStar (closedLoopTrajectory A B uStar x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uStar x₀ v) atTop (𝓝 (eqState Gx v)) := by
    intro x₀ v hx₀
    have hFeasK : ∀ k : ℕ,
        (closedLoopTrajectory A B uStar x₀ v k, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N := by
      intro k
      induction k with
      | zero => exact hx₀
      | succ k ih =>
        rw [closedLoopTrajectory_succ, huStarEq]
        exact feasibleParamSet_step_of_feasible hEq K hN (hμStar _ v ih).1
    refine ⟨hFeasK, fun k ↦ ?_, ?_⟩
    · rw [huStarEq]
      exact zero_output_mem_constraintSet_of_feasible Gx Gu K hN (hμStar _ v (hFeasK k)).1
    · -- Prove convergence `x_k → x̄_v` via telescoping Lyapunov sum
      set V : ℕ → ℝ := fun k ↦
        mpcOptimalValue A B C D Q R P Gx Gu K Y h N (closedLoopTrajectory A B uStar x₀ v k) v
      set qStage : ℕ → ℝ := fun k ↦
        (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v))
      have hStepDec : ∀ k : ℕ, V (k + 1) ≤ V k - qStage k := by
        intro k
        dsimp only [V, qStage]
        rw [closedLoopTrajectory_succ, huStarEq]
        exact mpcOptimalValue_step_le hEq hAss3.1.posSemidef hAss3.2 hP.posSemidef hdare.2.1 hN
          (hμStar _ v (hFeasK k))
      have hVNonneg : ∀ k : ℕ, 0 ≤ V k := fun k ↦
        mpcOptimalValue_nonneg hAss3.1.posSemidef hAss3.2.posSemidef hP.posSemidef
          Gx Gu K Y h (hFeasK k)
      have hTeleSum : ∀ T : ℕ, ∑ k ∈ Finset.range T, qStage k ≤ V 0 := by
        intro T
        induction T with
        | zero => simp [hVNonneg 0]
        | succ T ih =>
          have hSplit : ∑ k ∈ Finset.range (T + 1), qStage k =
              (∑ k ∈ Finset.range T, qStage k) + qStage T := Finset.sum_range_succ _ _
          have hDiff : ∀ M : ℕ, (∑ k ∈ Finset.range M, qStage k) ≤ V 0 - V M := by
            intro M
            induction M with
            | zero => simp
            | succ M ihM =>
              rw [Finset.sum_range_succ]
              have hStep := hStepDec M
              linarith
          have hM := hDiff (T + 1)
          have hNonneg := hVNonneg (T + 1)
          linarith
      have hStageNonneg : ∀ k : ℕ, 0 ≤ qStage k := fun k ↦ by
        simpa only [star_trivial] using hAss3.1.posSemidef.dotProduct_mulVec_nonneg _
      have hSummable : Summable qStage :=
        summable_of_sum_range_le hStageNonneg hTeleSum
      have hStageZero : Tendsto qStage atTop (𝓝 0) := hSummable.tendsto_atTop_zero
      rw [Metric.tendsto_nhds] at hStageZero ⊢
      intro ε hε
      have hTolPos : 0 < cQ * (ε / 2) ^ 2 := by positivity
      refine (hStageZero (cQ * (ε / 2) ^ 2) hTolPos).mono fun k hk ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hStageNonneg k)] at hk
      have hLb := hQlb (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)
      have hSqLt : ‖closedLoopTrajectory A B uStar x₀ v k - eqState Gx v‖ ^ 2 < (ε / 2) ^ 2 := by
        nlinarith
      have hNormLt : ‖closedLoopTrajectory A B uStar x₀ v k - eqState Gx v‖ < ε / 2 := by
        nlinarith [norm_nonneg (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)]
      rw [dist_eq_norm]
      linarith
  refine ⟨hTrajProp, ?_⟩
  intro v hv ε hε
  have hInt : eqState Gx v ∈ interior (maxAdmissibleSetSlice A B C D Gx Gu K Y h v) :=
    eqState_mem_interior_maxAdmissibleSetSlice hdare.2.2 hAss1.2.2 hv
  obtain ⟨δ₀, hδ₀Pos, hBallOInf⟩ := Metric.isOpen_iff.mp isOpen_interior (eqState Gx v) hInt
  set CP : ℝ := ∑ i : ιx, ∑ j : ιx, |P i j|
  have hCPNonneg : 0 ≤ CP :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ₁ : ℝ := Real.sqrt (cQ * (ε / 2) ^ 2 / (CP + 1))
  have hδ₁Pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀Pos hδ₁Pos, fun x₀ hx₀ ↦ ?_⟩
  have hx₀Lt0 : ‖x₀ - eqState Gx v‖ < δ₀ := lt_of_lt_of_le hx₀ (min_le_left _ _)
  have hx₀Lt1 : ‖x₀ - eqState Gx v‖ < δ₁ := lt_of_lt_of_le hx₀ (min_le_right _ _)
  have hx₀OInf : (x₀, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h := by
    have hx₀Slice : x₀ ∈ maxAdmissibleSetSlice A B C D Gx Gu K Y h v :=
      interior_subset (hBallOInf (by simpa [Metric.mem_ball, dist_eq_norm] using hx₀Lt0))
    exact hx₀Slice
  obtain ⟨hFeasLQR, hV0LeP⟩ := mpcOptimalValue_le_quad_P_of_mem_maxAdmissibleSet
    hEq hAss3.1.posSemidef hAss3.2 hP.posSemidef hdare.2.1 N hx₀OInf
  have hx₀Gamma : (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N := ⟨_, hFeasLQR⟩
  obtain ⟨hFeasK, _, hConv⟩ := hTrajProp x₀ v hx₀Gamma
  refine ⟨hx₀Gamma, fun k ↦ ?_, hConv⟩
  -- Monotonicity of V along trajectory: V(x_k, v) ≤ V(x_0, v)
  have hVkLeV0 : mpcOptimalValue A B C D Q R P Gx Gu K Y h N
      (closedLoopTrajectory A B uStar x₀ v k) v ≤
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N x₀ v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [closedLoopTrajectory_succ, huStarEq]
      have hStep := mpcOptimalValue_step_le hEq hAss3.1.posSemidef hAss3.2 hP.posSemidef
        hdare.2.1 hN (hμStar _ v (hFeasK k))
      have hStageNonneg : 0 ≤ (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)) := by
        simpa only [star_trivial] using hAss3.1.posSemidef.dotProduct_mulVec_nonneg _
      linarith
  have hStageLeVk : (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v) ⬝ᵥ
      (Q *ᵥ (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)) ≤
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N
        (closedLoopTrajectory A B uStar x₀ v k) v :=
    stageZero_le_mpcOptimalValue hAss3.1.posSemidef hAss3.2.posSemidef hP.posSemidef
      Gx Gu K Y h hN (hFeasK k)
  have hP0Le : (x₀ - eqState Gx v) ⬝ᵥ (P *ᵥ (x₀ - eqState Gx v)) ≤
      (CP + 1) * ‖x₀ - eqState Gx v‖ ^ 2 := by
    have hAbs := abs_dotProduct_mulVec_le P (x₀ - eqState Gx v)
    have hLeAbs := le_abs_self ((x₀ - eqState Gx v) ⬝ᵥ (P *ᵥ (x₀ - eqState Gx v)))
    nlinarith [sq_nonneg ‖x₀ - eqState Gx v‖]
  have hNorm0Sq : ‖x₀ - eqState Gx v‖ ^ 2 < cQ * (ε / 2) ^ 2 / (CP + 1) := by
    have hSq : ‖x₀ - eqState Gx v‖ ^ 2 < δ₁ ^ 2 := by
      nlinarith [norm_nonneg (x₀ - eqState Gx v)]
    rw [Real.sq_sqrt (by positivity)] at hSq
    exact hSq
  have hLbK := hQlb (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)
  have hRHS : (CP + 1) * ‖x₀ - eqState Gx v‖ ^ 2 < cQ * (ε / 2) ^ 2 := by
    have hMul := mul_lt_mul_of_pos_left hNorm0Sq (by positivity : 0 < CP + 1)
    have hCancel : (CP + 1) * (cQ * (ε / 2) ^ 2 / (CP + 1)) = cQ * (ε / 2) ^ 2 := by
      field_simp [ne_of_gt (by positivity : 0 < CP + 1)]
    linarith
  have hSqK : ‖closedLoopTrajectory A B uStar x₀ v k - eqState Gx v‖ ^ 2 < (ε / 2) ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (closedLoopTrajectory A B uStar x₀ v k - eqState Gx v)]

/-- **Assumption 4**: The target reference $r$ lies in the
interior of the constraint-admissible reference set $\mathcal{V}$. -/
def IsAssumption4 [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (r : ιv → ℝ) : Prop :=
  r ∈ interior (admissibleRefSet C D Gx Gu Y h)

/-- Definitional formula for `IsAssumption4`. -/
theorem isAssumption4_def [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (r : ιv → ℝ) :
    IsAssumption4 C D Gx Gu Y h r = (r ∈ interior (admissibleRefSet C D Gx Gu Y h)) := rfl

end NominalMPCStability

end Papers.arxiv_2205_05648
