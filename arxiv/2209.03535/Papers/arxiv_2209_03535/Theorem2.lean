module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taewan Kim, Purnanand Elango, and Behcet Acikmese, "Joint Synthesis of Trajectory and Controlled
Invariant Funnel for Discrete-time Systems with Locally Lipschitz Nonlinearities",
arXiv:2209.03535v3, https://arxiv.org/abs/2209.03535v3.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_03535.SupportDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Support-Value Recurrence and Discrete-Time Funnel Invariance (Theorem 2)

Formalization of Corollary 1 (`\label{eq:cor_invariance}` of `wileyNJD-AMA.tex` `v3`; Theorem 2
and eq. `\eqref{eq:beta_update}` of Section 3.2.4 in `root.tex` `v1/v2`) and the end-to-end
nonlinear Lure closed-loop CIF bridge of Taewan Kim, Purnanand Elango, and Behcet Acikmese,
*Joint Synthesis of Trajectory and Controlled Invariant Funnel for Discrete-time Systems with
Locally Lipschitz Nonlinearities* (`arXiv:2209.03535v3`).

## Main declarations

- `supportValueSeq`, `supportValueSeq_zero`, `supportValueSeq_succ_zero`,
  `supportValueSeq_succ_of_pos`, `le_supportValueSeq_succ`, `supportValueSeq_pos`,
  `supportValueSeq_le_one`: recursive support-value sequence `\eqref{eq:beta_update}` and its
  monotonicity, positivity, and unit-bound properties.
- `IsDiffClosedLoopTrajectory`, `isDiffClosedLoopTrajectory_def`: closed-loop difference-dynamics
  trajectory predicate (`\eqref{eq:diff_closedloop}`).
- `scaledEllipsoid_invariant_of_lyapunovCondition`,
  `scaledEllipsoid_invariant_of_lyapunovCondition_dual`, `scaledEllipsoid_invariant_of_lmi`,
  `stateEllipsoid_invariant_of_lmi`, `stateEllipsoid_rescaled_invariant_of_lyapunovCondition`:
  **Theorem 2** and its dual, LMI, direct unit-ellipsoid, and rescaled-ellipsoid corollaries.
- `stateInvariant_of_converted_lmi`, `isQuadraticCIFInvariant_of_converted_lmi`,
  `isQuadraticCIF_of_converted_lmi`, `isMainSynthesisFeasible_of_funnelSDP`,
  `stateEllipsoid_rescaled_invariant_of_converted_lyapunovCondition`: end-to-end nonlinear
  closed-loop invariance, CIF, and main synthesis feasibility theorems from `IsConvertedModel` and
  `IsFunnelSDPFeasible`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open scoped Matrix MatrixOrder InnerProductSpace

/-! ### Theorem 2: Support-Value Recurrence and Discrete-Time Invariance -/

section Theorem2

variable {nx nu nw np nq : ℕ}

/-- Recursive support-value sequence (`eq:beta_update`, Theorem 2):
$\beta_0 = 1$, $\beta_1 = \hat\beta_1$, and
$\beta_{k+1} = \max\{\alpha \beta_k, \hat\beta_{k+1}\}$ for $k \ge 1$.
Here `betaHat : Fin N → ℝ` stores $\hat\beta_{k+1}$ at index `k : Fin N`. -/
def supportValueSeq (N : ℕ) (α : ℝ) (betaHat : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.induction 1
    (fun k prev ↦ if k.val = 0 then betaHat k else max (α * prev) (betaHat k))

/-- At `k = 0`, `supportValueSeq N α betaHat 0 = 1`. -/
@[simp]
theorem supportValueSeq_zero (N : ℕ) (α : ℝ) (betaHat : Fin N → ℝ) :
    supportValueSeq N α betaHat 0 = 1 := by rfl

/-- At `k = 0` (`k.succ = 1`), `supportValueSeq N α betaHat (Fin.succ 0) = betaHat 0`. -/
theorem supportValueSeq_succ_zero {N : ℕ} (hN : 0 < N) (α : ℝ) (betaHat : Fin N → ℝ) :
    supportValueSeq N α betaHat (Fin.succ ⟨0, hN⟩) = betaHat ⟨0, hN⟩ := by
  rw [supportValueSeq, Fin.induction_succ]
  rfl

/-- For `k.val ≥ 1`, `supportValueSeq N α betaHat k.succ =
max (α * supportValueSeq N α betaHat k.castSucc) (betaHat k)`. -/
theorem supportValueSeq_succ_of_pos {N : ℕ} (α : ℝ) (betaHat : Fin N → ℝ)
    {k : Fin N} (hk : 0 < k.val) :
    supportValueSeq N α betaHat k.succ =
      max (α * supportValueSeq N α betaHat k.castSucc) (betaHat k) := by
  simp [supportValueSeq, Nat.ne_of_gt hk]

/-- For every `k : Fin N`, `betaHat k ≤ supportValueSeq N α betaHat k.succ`. -/
theorem le_supportValueSeq_succ {N : ℕ} (α : ℝ) (betaHat : Fin N → ℝ) (k : Fin N) :
    betaHat k ≤ supportValueSeq N α betaHat k.succ := by
  by_cases hk : k.val = 0
  · simp [supportValueSeq, hk]
  · rw [supportValueSeq_succ_of_pos α betaHat (Nat.pos_of_ne_zero hk)]
    exact le_max_right _ _

/-- Positivity of `supportValueSeq` when `betaHat k > 0` for all `k`. -/
theorem supportValueSeq_pos {N : ℕ} (α : ℝ) {betaHat : Fin N → ℝ}
    (hpos : ∀ k : Fin N, 0 < betaHat k) (k : Fin (N + 1)) :
    0 < supportValueSeq N α betaHat k := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j _
    exact lt_of_lt_of_le (hpos j) (le_supportValueSeq_succ α betaHat j)

/-- When `0 ≤ α ≤ 1` and `betaHat k ≤ 1` for all `k`, every `supportValueSeq N α betaHat k ≤ 1`. -/
theorem supportValueSeq_le_one {N : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {betaHat : Fin N → ℝ} (hbh : ∀ k : Fin N, betaHat k ≤ 1) (k : Fin (N + 1)) :
    supportValueSeq N α betaHat k ≤ 1 := by
  refine Fin.induction (by simp) (fun j hj ↦ ?_) k
  by_cases hj0 : j.val = 0
  · simp [supportValueSeq, hj0, hbh j]
  · rw [supportValueSeq_succ_of_pos α betaHat (Nat.pos_of_ne_zero hj0)]
    exact max_le ((mul_le_of_le_one_right hα0 hj).trans hα1) (hbh j)

/-- Closed-loop difference-dynamics trajectory (`eq:diff_closedloop`):
$\eta_{k+1} = (A_k + B_k K_k)\eta_k + F_k w_k + E_k \delta p_k$ with
$\lVert \delta p_k \rVert_2 \le \gamma_k \lVert (C_k + D_k K_k)\eta_k + G_k w_k \rVert_2$ and
$\lVert w_k \rVert_2 \le 1$. -/
def IsDiffClosedLoopTrajectory (N : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (γ : Fin N → ℝ)
    (η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (δp : Fin N → EuclideanSpace ℝ (Fin np))
    (w : Fin N → EuclideanSpace ℝ (Fin nw)) : Prop :=
  (∀ k : Fin N,
    η k.succ =
      (A k + B k * K k).toEuclideanLin (η k.castSucc) +
        (F k).toEuclideanLin (w k) + (E k).toEuclideanLin (δp k)) ∧
  (∀ k : Fin N,
    ‖δp k‖ ≤ γ k *
      ‖(C k + D k * K k).toEuclideanLin (η k.castSucc) + (G k).toEuclideanLin (w k)‖) ∧
  (∀ k : Fin N, ‖w k‖ ≤ 1)

/-- Definitional expansion of `IsDiffClosedLoopTrajectory`. -/
lemma isDiffClosedLoopTrajectory_def (N : ℕ)
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) (γ : Fin N → ℝ)
    (η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (δp : Fin N → EuclideanSpace ℝ (Fin np))
    (w : Fin N → EuclideanSpace ℝ (Fin nw)) :
    IsDiffClosedLoopTrajectory N A B E F C D G K γ η δp w ↔
      (∀ k : Fin N,
        η k.succ =
          (A k + B k * K k).toEuclideanLin (η k.castSucc) +
            (F k).toEuclideanLin (w k) + (E k).toEuclideanLin (δp k)) ∧
      (∀ k : Fin N,
        ‖δp k‖ ≤ γ k *
          ‖(C k + D k * K k).toEuclideanLin (η k.castSucc) + (G k).toEuclideanLin (w k)‖) ∧
      (∀ k : Fin N, ‖w k‖ ≤ 1) := by exact Iff.rfl

private lemma scaledEllipsoid_step_invariant {N : ℕ}
    {A : Matrix (Fin nx) (Fin nx) ℝ} {B : Matrix (Fin nx) (Fin nu) ℝ}
    {E : Matrix (Fin nx) (Fin np) ℝ} {F : Matrix (Fin nx) (Fin nw) ℝ}
    {C : Matrix (Fin nq) (Fin nx) ℝ} {D : Matrix (Fin nq) (Fin nu) ℝ}
    {G : Matrix (Fin nq) (Fin nw) ℝ}
    {Q Qnext : Matrix (Fin nx) (Fin nx) ℝ} {K : Matrix (Fin nu) (Fin nx) ℝ}
    {α γ : ℝ} (betaHat : Fin N → ℝ) (j : Fin N)
    (hα : 0 ≤ α)
    (hlyap : SatisfiesLyapunovConditionStep A B E F C D G Q Qnext K α γ)
    (hdual : ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
      (w : EuclideanSpace ℝ (Fin nw)),
      η ∈ stateEllipsoid Q →
      ‖δp‖ ≤ γ * ‖(C + D * K).toEuclideanLin η + G.toEuclideanLin w‖ →
      ‖w‖ ≤ 1 →
      lyapunovValue Qnext
        ((A + B * K).toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp) ≤ betaHat j)
    {η : EuclideanSpace ℝ (Fin nx)} {δp : EuclideanSpace ℝ (Fin np)}
    {w : EuclideanSpace ℝ (Fin nw)}
    (hj : η ∈ scaledEllipsoid Q (supportValueSeq N α betaHat j.castSucc))
    (hlip : ‖δp‖ ≤ γ * ‖(C + D * K).toEuclideanLin η + G.toEuclideanLin w‖)
    (hw : ‖w‖ ≤ 1) :
    (A + B * K).toEuclideanLin η + F.toEuclideanLin w + E.toEuclideanLin δp ∈
      scaledEllipsoid Qnext (supportValueSeq N α betaHat j.succ) := by
  rw [satisfiesLyapunovConditionStep_def] at hlyap
  rw [mem_scaledEllipsoid_iff_lyapunovValue] at hj ⊢
  by_cases hj0 : j.val = 0
  · have hβj : supportValueSeq N α betaHat j.castSucc = 1 := by
      have hcast : j.castSucc = 0 := Fin.ext hj0
      rw [hcast, supportValueSeq_zero]
    have hη_in : η ∈ stateEllipsoid Q := by
      rw [mem_stateEllipsoid_iff_lyapunovValue]
      linarith
    exact (hdual η δp w hη_in hlip hw).trans (le_supportValueSeq_succ α betaHat j)
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    rw [supportValueSeq_succ_of_pos α betaHat hjpos]
    by_cases hle1 : lyapunovValue Q η ≤ 1
    · have hη_in : η ∈ stateEllipsoid Q := mem_stateEllipsoid_iff_lyapunovValue.mpr hle1
      exact (hdual η δp w hη_in hlip hw).trans (le_max_right _ _)
    · push Not at hle1
      have hw_sq : ‖w‖ ^ 2 ≤ lyapunovValue Q η := by
        have hw1 : ‖w‖ ^ 2 ≤ 1 := by
          have hsq : ‖w‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
          simpa using hsq
        linarith
      have hcontract := hlyap η δp w hlip hw_sq
      have hscale : α * lyapunovValue Q η ≤ α * supportValueSeq N α betaHat j.castSucc :=
        mul_le_mul_of_nonneg_left hj hα
      exact (hcontract.trans hscale).trans (le_max_left _ _)

/-- **Theorem 2 (Section 3.2.4, lines 495–508)**:
consider `Q_k, K_k` satisfying the quadratic Lyapunov contraction condition
`SatisfiesLyapunovCondition N A B E F C D G Q K α γ` with `0 ≤ α` (in particular `0 < α ≤ 1`),
and let `betaHat k` be any valid one-step dual upper bound (for instance the optimal dual value
`supportDualValue` of `\eqref{eq:dual_problem}`, or any dual-feasible objective `lam1 + lam3`).
Define `β := supportValueSeq N α betaHat` (`\eqref{eq:beta_update}`):
$\beta_0 = 1$, $\beta_1 = \hat\beta_1$, $\beta_{k+1} = \max\{\alpha \beta_k, \hat\beta_{k+1}\}$
for $k \ge 1$.
Then the scaled ellipsoidal funnel $\mathcal{S}(Q_k, \beta_k) = \{\eta \mid \eta^\top Q_k^{-1}\eta
\le \beta_k\}$ is forward invariant for the closed-loop difference system
`\eqref{eq:diff_closedloop}`: if $\eta_0 \in \mathcal{S}(Q_0, \beta_0)$, then
$\eta_k \in \mathcal{S}(Q_k, \beta_k)$ for every $k \in \{0, \ldots, N\}$. -/
theorem scaledEllipsoid_invariant_of_lyapunovCondition {N : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ betaHat : Fin N → ℝ}
    (hα : 0 ≤ α)
    (hlyap : SatisfiesLyapunovCondition N A B E F C D G Q K α γ)
    (hdual : ∀ k : Fin N,
      ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        η ∈ stateEllipsoid (Q k.castSucc) →
        ‖δp‖ ≤ γ k * ‖(C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin w‖ →
        ‖w‖ ≤ 1 →
        lyapunovValue (Q k.succ)
          ((A k + B k * K k).toEuclideanLin η + (F k).toEuclideanLin w +
            (E k).toEuclideanLin δp) ≤ betaHat k)
    {η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {δp : Fin N → EuclideanSpace ℝ (Fin np)}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    (htraj : IsDiffClosedLoopTrajectory N A B E F C D G K γ η δp w)
    (hη0 : η 0 ∈ scaledEllipsoid (Q 0) (supportValueSeq N α betaHat 0)) :
    ∀ k : Fin (N + 1), η k ∈ scaledEllipsoid (Q k) (supportValueSeq N α betaHat k) := by
  rw [satisfiesLyapunovCondition_def] at hlyap
  rw [isDiffClosedLoopTrajectory_def] at htraj
  intro k
  refine Fin.induction hη0 (fun j hj ↦ ?_) k
  rw [htraj.1 j]
  exact scaledEllipsoid_step_invariant betaHat j hα (hlyap j) (hdual j) hj (htraj.2.1 j)
    (htraj.2.2 j)

/-- **Theorem 2 instantiated directly with the optimal dual value `supportDualValue`** of
`\eqref{eq:dual_problem}`: no separate one-step bound hypothesis is needed beyond feasibility
of the dual SDP `\eqref{eq:dual_problem}`. -/
theorem scaledEllipsoid_invariant_of_lyapunovCondition_dual {N : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ : Fin N → ℝ}
    (hα : 0 ≤ α)
    (hlyap : SatisfiesLyapunovCondition N A B E F C D G Q K α γ)
    (hfeas : ∀ k : Fin N, ∃ lam1 lam2 lam3 : ℝ,
      IsSupportDualFeasible (A k + B k * K k) (E k) (F k) (C k + D k * K k) (G k)
        (Q k.castSucc) (Q k.succ) (γ k) lam1 lam2 lam3)
    {η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {δp : Fin N → EuclideanSpace ℝ (Fin np)}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    (htraj : IsDiffClosedLoopTrajectory N A B E F C D G K γ η δp w)
    (hη0 : η 0 ∈ stateEllipsoid (Q 0)) :
    let betaHat : Fin N → ℝ := fun k ↦
      supportDualValue (A k + B k * K k) (E k) (F k) (C k + D k * K k) (G k)
        (Q k.castSucc) (Q k.succ) (γ k)
    ∀ k : Fin (N + 1), η k ∈ scaledEllipsoid (Q k) (supportValueSeq N α betaHat k) := by
  intro betaHat
  refine scaledEllipsoid_invariant_of_lyapunovCondition hα hlyap (fun k η₀ δp₀ w₀ hη₀ hlip hw ↦ ?_)
    htraj ?_
  · exact lyapunovValue_next_le_supportDualValue (hfeas k) hη₀ hlip hw
  · simpa using hη0

/-- **End-to-end Theorem 1 + Theorem 2**: combining the 5-block LMI `\eqref{eq:LMI}` of
Theorem 1 with dual-feasible support multipliers `(lam1 k, lam2 k, lam3 k)`
of `\eqref{eq:dual_problem}` directly certifies forward invariance of
$\mathcal{S}(Q_k, \beta_k)$ with $K_k = Y_k Q_k^{-1}$ and
$\hat\beta_{k+1} = \lambda_k^1 + \lambda_k^3$. -/
theorem scaledEllipsoid_invariant_of_lmi {N : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW lam1 lam2 lam3 : Fin N → ℝ}
    (hα : 0 ≤ α)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k)
    (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef)
    (hdual : ∀ k : Fin N,
      IsSupportDualFeasible (A k + B k * (Y k * (Q k.castSucc)⁻¹)) (E k) (F k)
        (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc) (Q k.succ) (γ k) (lam1 k) (lam2 k) (lam3 k))
    {η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {δp : Fin N → EuclideanSpace ℝ (Fin np)}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    (htraj : IsDiffClosedLoopTrajectory N A B E F C D G (fun k ↦ Y k * (Q k.castSucc)⁻¹) γ η δp w)
    (hη0 : η 0 ∈ stateEllipsoid (Q 0)) :
    ∀ k : Fin (N + 1),
      η k ∈ scaledEllipsoid (Q k) (supportValueSeq N α (fun j ↦ lam1 j + lam3 j) k) := by
  have hlyap := lyapunovCondition_of_lmi A B E F C D G Q Y α γ νp lamW hQ hγ hνp hlamW hLMI
  refine scaledEllipsoid_invariant_of_lyapunovCondition hα hlyap
    (fun k η₀ δp₀ w₀ hη₀ hlip hw ↦
      lyapunovValue_next_le_of_supportDualFeasible (hdual k) hη₀ hlip hw)
    htraj ?_
  simpa using hη0

/-- **Direct LMI unit-ellipsoid invariance**: when `0 < nx`, `0 ≤ α ≤ 1`, and the 5-block LMI
`\eqref{eq:LMI}` holds at every step, Theorem 1's LMI automatically supplies dual feasibility with
`λ₁ + λ₃ = α ≤ 1`, certifying forward invariance of `stateEllipsoid (Q k)` directly with no
separate dual assumption. -/
theorem stateEllipsoid_invariant_of_lmi {N : ℕ} (hnx : 0 < nx)
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW : Fin N → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k)
    (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef)
    {η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {δp : Fin N → EuclideanSpace ℝ (Fin np)}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    (htraj : IsDiffClosedLoopTrajectory N A B E F C D G (fun k ↦ Y k * (Q k.castSucc)⁻¹) γ η δp w)
    (hη0 : η 0 ∈ stateEllipsoid (Q 0)) :
    ∀ k : Fin (N + 1), η k ∈ stateEllipsoid (Q k) := by
  have hdual : ∀ k : Fin N,
      IsSupportDualFeasible (A k + B k * (Y k * (Q k.castSucc)⁻¹)) (E k) (F k)
        (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc) (Q k.succ) (γ k) (α - lamW k) (νp k)⁻¹ (lamW k) := by
    intro k
    have hd := supportDualFeasible_of_lmi (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (hQ k.castSucc) (hQ k.succ) (Y k) (hγ k) (hνp k) (hlamW k) (hLMI k)
    have hle := lamW_le_alpha_of_lmi hnx (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (hQ k.castSucc) (Y k) (hLMI k)
    rwa [max_eq_left (sub_nonneg.mpr hle)] at hd
  have hinv := scaledEllipsoid_invariant_of_lmi hα0 hQ hγ hνp hlamW hLMI hdual htraj hη0
  intro k
  have hβ1 : supportValueSeq N α (fun j ↦ (α - lamW j) + lamW j) k ≤ 1 :=
    supportValueSeq_le_one hα0 hα1 (fun _ ↦ by linarith) k
  rw [← scaledEllipsoid_one (Q k)]
  exact scaledEllipsoid_mono hβ1 (hinv k)

/-- **Rescaled-ellipsoid form of Theorem 2** (Algorithm 1, line 4: $Q_k \leftarrow \beta_k Q_k$):
when $Q_k \succ 0$ and $\hat\beta_k > 0$, the updated matrices $Q_k' = \beta_k Q_k$ are positive
definite and satisfy unit-level invariance $\eta_0 \in \mathcal{E}_{Q_0'} \implies
\eta_k \in \mathcal{E}_{Q_k'}$ for all $k \in \{0, \ldots, N\}$. -/
theorem stateEllipsoid_rescaled_invariant_of_lyapunovCondition {N : ℕ}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ betaHat : Fin N → ℝ}
    (hα : 0 ≤ α)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hbetaPos : ∀ k : Fin N, 0 < betaHat k)
    (hlyap : SatisfiesLyapunovCondition N A B E F C D G Q K α γ)
    (hdual : ∀ k : Fin N,
      ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        η ∈ stateEllipsoid (Q k.castSucc) →
        ‖δp‖ ≤ γ k * ‖(C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin w‖ →
        ‖w‖ ≤ 1 →
        lyapunovValue (Q k.succ)
          ((A k + B k * K k).toEuclideanLin η + (F k).toEuclideanLin w +
            (E k).toEuclideanLin δp) ≤ betaHat k)
    {η : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {δp : Fin N → EuclideanSpace ℝ (Fin np)}
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    (htraj : IsDiffClosedLoopTrajectory N A B E F C D G K γ η δp w)
    (hη0 : η 0 ∈ stateEllipsoid (supportValueSeq N α betaHat 0 • Q 0)) :
    (∀ k : Fin (N + 1), (supportValueSeq N α betaHat k • Q k).PosDef) ∧
    ∀ k : Fin (N + 1), η k ∈ stateEllipsoid (supportValueSeq N α betaHat k • Q k) := by
  have hβpos : ∀ k : Fin (N + 1), 0 < supportValueSeq N α betaHat k :=
    supportValueSeq_pos α hbetaPos
  have hη0' : η 0 ∈ scaledEllipsoid (Q 0) (supportValueSeq N α betaHat 0) := by
    rwa [stateEllipsoid_smul_eq_scaledEllipsoid (hQ 0) (hβpos 0)] at hη0
  have hinv := scaledEllipsoid_invariant_of_lyapunovCondition hα hlyap hdual htraj hη0'
  refine ⟨fun k ↦ (hQ k).smul (hβpos k), fun k ↦ ?_⟩
  rw [stateEllipsoid_smul_eq_scaledEllipsoid (hQ k) (hβpos k)]
  exact hinv k

/-- **Singular-safe nonlinear Lure state-ellipsoid invariance (LMI form)**:
for a converted nonlinear system `f` around a nominal trajectory `(xBar, uBar)`, if `0 < nx`,
`0 ≤ α ≤ 1`, `Q_k ≻ 0`, `funnelLMIMatrix ... ⪰ 0`, and each `φ k` satisfies the local Lipschitz
bound `γ k` on `compactUncertaintySet qBar_k (C k + D k * K k) (G k) (Q k)` with
`K k = Y k * (Q k)⁻¹`, then every closed-loop trajectory initialized in `stateEllipsoid (Q 0)`
remains in `stateEllipsoid (Q k)` for all `k`, without requiring `(K_k Q_k K_kᵀ).PosDef`. -/
theorem stateInvariant_of_converted_lmi {N : ℕ} (hnx : 0 < nx)
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW : Fin N → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k)
    (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖) :
    ∀ (w : Fin N → EuclideanSpace ℝ (Fin nw)) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
      (u : Fin N → EuclideanSpace ℝ (Fin nu)),
      IsClosedLoopTrajectory N f xBar uBar (fun k ↦ Y k * (Q k.castSucc)⁻¹) w x u →
      x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
      ∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k) := by
  let K : Fin N → Matrix (Fin nu) (Fin nx) ℝ := fun k ↦ Y k * (Q k.castSucc)⁻¹
  have hlyap := lyapunovCondition_of_lmi A B E F C D G Q Y α γ νp lamW hQ hγ hνp hlamW hLMI
  rw [satisfiesLyapunovCondition_def] at hlyap
  have hdual : ∀ k : Fin N,
      IsSupportDualFeasible (A k + B k * K k) (E k) (F k)
        (C k + D k * K k) (G k) (Q k.castSucc) (Q k.succ) (γ k) (α - lamW k) (νp k)⁻¹
        (lamW k) := by
    intro k
    have hd := supportDualFeasible_of_lmi (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (hQ k.castSucc) (hQ k.succ) (Y k) (hγ k) (hνp k) (hlamW k) (hLMI k)
    have hle := lamW_le_alpha_of_lmi hnx (A k) (B k) (E k) (F k) (C k) (D k) (G k)
      (hQ k.castSucc) (Y k) (hLMI k)
    rwa [max_eq_left (sub_nonneg.mpr hle)] at hd
  let betaHat : Fin N → ℝ := fun k ↦ (α - lamW k) + lamW k
  intro w x u hcl hx0
  have hw : ∀ k : Fin N, ‖w k‖ ≤ 1 :=
    ((isClosedLoopTrajectory_def N f xBar uBar K w x u).mp hcl).1
  have hscaled : ∀ k : Fin (N + 1),
      x k - xBar k ∈ scaledEllipsoid (Q k) (supportValueSeq N α betaHat k) := by
    intro k
    refine Fin.induction (by simpa using hx0) (fun j hj ↦ ?_) k
    have hβj : supportValueSeq N α betaHat j.castSucc ≤ 1 :=
      supportValueSeq_le_one hα0 hα1 (fun _ ↦ by linarith) j.castSucc
    have hj_unit : x j.castSucc - xBar j.castSucc ∈ stateEllipsoid (Q j.castSucc) := by
      rw [← scaledEllipsoid_one]
      exact scaledEllipsoid_mono hβj hj
    let qBar := (C j).toEuclideanLin (xBar j.castSucc) + (D j).toEuclideanLin (uBar j)
    let δq := (C j + D j * K j).toEuclideanLin (x j.castSucc - xBar j.castSucc) +
      (G j).toEuclideanLin (w j)
    have hq_mem :
        qBar + δq ∈ compactUncertaintySet qBar (C j + D j * K j) (G j) (Q j.castSucc) :=
      add_mem_compactUncertaintySet qBar hj_unit (hw j)
    have hlip_j : ‖φ j (qBar + δq) - φ j qBar‖ ≤ γ j * ‖δq‖ := by
      have h0 : ‖φ j (qBar + δq) - φ j qBar‖ ≤ γ j * ‖(qBar + δq) - qBar‖ :=
        hlip j (qBar + δq) hq_mem
      simpa only [add_sub_cancel_left] using h0
    have hstep_dyn := convertedModel_diff_step hconv hnom hcl j
    change x j.succ - xBar j.succ =
      (A j + B j * K j).toEuclideanLin (x j.castSucc - xBar j.castSucc) +
        (F j).toEuclideanLin (w j) +
        (E j).toEuclideanLin (φ j (qBar + δq) - φ j qBar) at hstep_dyn
    rw [hstep_dyn]
    exact scaledEllipsoid_step_invariant betaHat j hα0 (hlyap j)
      (fun η₀ δp₀ w₀ hη₀ hl₀ hw₀ ↦
        lyapunovValue_next_le_of_supportDualFeasible (hdual j) hη₀ hl₀ hw₀)
      hj hlip_j (hw j)
  intro k
  have hβk : supportValueSeq N α betaHat k ≤ 1 :=
    supportValueSeq_le_one hα0 hα1 (fun _ ↦ by linarith) k
  rw [← scaledEllipsoid_one]
  exact scaledEllipsoid_mono hβk (hscaled k)

/-- **Nonlinear Lure invariance bridge (unrescaled LMI form)**: for a nonlinear system `f`
represented in converted form `IsConvertedModel N f A B E F C D G φ` around a nominal trajectory
`(xBar, uBar)`, if `0 < nx`, `0 ≤ α ≤ 1`, `Q_k ≻ 0`, `(K_k Q_k K_kᵀ) ≻ 0` with
`K_k = Y_k Q_k⁻¹`, `funnelLMIMatrix ... ⪰ 0`, and each `φ k` satisfies the local Lipschitz bound
`γ k` on `compactUncertaintySet qBar_k (C k + D k * K k) (G k) (Q k)`, then `(Q, K)` satisfies
`IsQuadraticCIFInvariant N f xBar uBar Q K`. -/
theorem isQuadraticCIFInvariant_of_converted_lmi {N : ℕ} (hnx : 0 < nx)
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ νp lamW : Fin N → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hKQK : ∀ k : Fin N,
      ((Y k * (Q k.castSucc)⁻¹) * Q k.castSucc * (Y k * (Q k.castSucc)⁻¹)ᵀ).PosDef)
    (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k)
    (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖) :
    IsQuadraticCIFInvariant N f xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) :=
  isQuadraticCIFInvariant_of_state_invariant hQ hKQK
    (stateInvariant_of_converted_lmi hnx hconv hnom hα0 hα1 hQ hγ hνp hlamW hLMI hlip)

/-- **Full nonlinear closed-loop CIF synthesis theorem (LMI + converted model + feasibility)**:
under the hypotheses of `isQuadraticCIFInvariant_of_converted_lmi` together with
state/input feasibility `IsQuadraticCIFFeasible`, the pair `(Q, fun k ↦ Y k * (Q k)⁻¹)` is a
genuine `IsQuadraticCIF` for the nonlinear system `f`. -/
theorem isQuadraticCIF_of_converted_lmi {N : ℕ} (hnx : 0 < nx)
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin nx))} {U : Set (EuclideanSpace ℝ (Fin nu))}
    {α : ℝ} {γ νp lamW : Fin N → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hKQK : ∀ k : Fin N,
      ((Y k * (Q k.castSucc)⁻¹) * Q k.castSucc * (Y k * (Q k.castSucc)⁻¹)ᵀ).PosDef)
    (hγ : ∀ k : Fin N, 0 < γ k)
    (hνp : ∀ k : Fin N, 0 < νp k)
    (hlamW : ∀ k : Fin N, 0 < lamW k)
    (hLMI : ∀ k : Fin N,
      (funnelLMIMatrix (A k) (B k) (E k) (F k) (C k) (D k) (G k)
        (Q k.castSucc) (Q k.succ) (Y k) α (γ k) (νp k) (lamW k)).PosSemidef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖)
    (hfeas : IsQuadraticCIFFeasible N xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) X U) :
    IsQuadraticCIF N f xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) X U := by
  rw [isQuadraticCIF_def]
  exact ⟨hQ, hKQK,
    isQuadraticCIFInvariant_of_converted_lmi hnx hconv hnom hα0 hα1 hQ hKQK hγ hνp hlamW hLMI hlip,
    hfeas⟩

/-- **End-to-end Funnel-SDP-to-Main-Synthesis bridge**: any feasible solution `(Q, Y, νp, lamW,
μ, ν)` of the Section 3.2.3 funnel update SDP (`IsFunnelSDPFeasible`, `\eqref{eq:funnel_update}`)
with `0 < nx`, `Qi.PosDef`, `0 ≤ α ≤ 1`, `γ k > 0`, `(K_k Q_k K_kᵀ).PosDef`, local Lipschitz
bounds on `compactUncertaintySet`, state/input feasibility `IsQuadraticCIFFeasible`, and nominal
boundary endpoints `xBar 0 = xi`, `xBar (Fin.last N) = xf` directly satisfies
`IsMainSynthesisFeasible` (`\eqref{eq:main_all}`) for `K k = Y k * (Q k)⁻¹` with initial set
`shiftedEllipsoid xi Qi` and terminal set `shiftedEllipsoid xf Qf`. -/
theorem isMainSynthesisFeasible_of_funnelSDP {N : ℕ} (hnx : 0 < nx)
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {Qi Qf : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {Y : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin nx))} {U : Set (EuclideanSpace ℝ (Fin nu))}
    {xi xf : EuclideanSpace ℝ (Fin nx)}
    {α : ℝ} {γ νp lamW μ : Fin N → ℝ} {ν : Fin (N + 1) → ℝ}
    (hQi : Qi.PosDef) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : ∀ k : Fin N, 0 < γ k)
    (hsdp : IsFunnelSDPFeasible N A B E F C D G Qi Qf Q Y α γ νp lamW μ ν)
    (hKQK : ∀ k : Fin N,
      ((Y k * (Q k.castSucc)⁻¹) * Q k.castSucc * (Y k * (Q k.castSucc)⁻¹)ᵀ).PosDef)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * (Y k * (Q k.castSucc)⁻¹)) (G k)
        (Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖)
    (hfeas : IsQuadraticCIFFeasible N xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) X U)
    (hx0 : xBar 0 = xi) (hxN : xBar (Fin.last N) = xf) :
    IsMainSynthesisFeasible N f X (shiftedEllipsoid xi Qi) (shiftedEllipsoid xf Qf) U
      xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) ν μ := by
  have hsdp' := (isFunnelSDPFeasible_def ..).mp hsdp
  rcases hsdp' with ⟨hQ, hpos, hQ_le_ν, -, hLMI, -, -⟩
  have hcons := hsdp.satisfiesLyapunovAndInputAndBoundary hQi hγ xi xf
  have hcif :
      IsQuadraticCIF N f xBar uBar Q (fun k ↦ Y k * (Q k.castSucc)⁻¹) X U :=
    isQuadraticCIF_of_converted_lmi hnx hconv hnom hα0 hα1 hQ hKQK hγ
      (fun k ↦ (hpos k).1) (fun k ↦ (hpos k).2) hLMI hlip hfeas
  have hinit : shiftedEllipsoid xi Qi ⊆ shiftedEllipsoid (xBar 0) (Q 0) := by
    rw [hx0]
    exact hcons.2.2.1
  have hfinal :
      shiftedEllipsoid (xBar (Fin.last N)) (Q (Fin.last N)) ⊆ shiftedEllipsoid xf Qf := by
    rw [hxN]
    exact hcons.2.2.2
  exact (isMainSynthesisFeasible_def ..).mpr
    ⟨hnom, hQ_le_ν, hcons.2.1, hcif, hinit, hfinal⟩

/-- **Nonlinear Lure invariance bridge (rescaled Algorithm 1 form)**:
for a converted nonlinear system `f` around a nominal trajectory `(xBar, uBar)`, suppose
`Q_k ≻ 0`, `betaHat k > 0`, `(Q, K)` satisfies `SatisfiesLyapunovCondition` with one-step dual
bounds `betaHat`, and `φ k` has local Lipschitz constant `γ k` on the rescaled uncertainty set
`compactUncertaintySet qBar_k (C_k + D_k K_k) G_k (β_k Q_k)`.
Then the rescaled ellipsoids `β_k Q_k` are positive definite and forward invariant for every
nonlinear closed-loop trajectory `(x, u)` initialized in `stateEllipsoid (β_0 Q_0)`. -/
theorem stateEllipsoid_rescaled_invariant_of_converted_lyapunovCondition {N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx)}
    {A : Fin N → Matrix (Fin nx) (Fin nx) ℝ} {B : Fin N → Matrix (Fin nx) (Fin nu) ℝ}
    {E : Fin N → Matrix (Fin nx) (Fin np) ℝ} {F : Fin N → Matrix (Fin nx) (Fin nw) ℝ}
    {C : Fin N → Matrix (Fin nq) (Fin nx) ℝ} {D : Fin N → Matrix (Fin nq) (Fin nu) ℝ}
    {G : Fin N → Matrix (Fin nq) (Fin nw) ℝ}
    {φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)}
    (hconv : IsConvertedModel N f A B E F C D G φ)
    {xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {uBar : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hnom : IsNominalTrajectory N f xBar uBar)
    {Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ}
    {K : Fin N → Matrix (Fin nu) (Fin nx) ℝ}
    {α : ℝ} {γ betaHat : Fin N → ℝ}
    (hα : 0 ≤ α)
    (hQ : ∀ k : Fin (N + 1), (Q k).PosDef)
    (hbetaPos : ∀ k : Fin N, 0 < betaHat k)
    (hlyap : SatisfiesLyapunovCondition N A B E F C D G Q K α γ)
    (hdual : ∀ k : Fin N,
      ∀ (η : EuclideanSpace ℝ (Fin nx)) (δp : EuclideanSpace ℝ (Fin np))
        (w : EuclideanSpace ℝ (Fin nw)),
        η ∈ stateEllipsoid (Q k.castSucc) →
        ‖δp‖ ≤ γ k * ‖(C k + D k * K k).toEuclideanLin η + (G k).toEuclideanLin w‖ →
        ‖w‖ ≤ 1 →
        lyapunovValue (Q k.succ)
          ((A k + B k * K k).toEuclideanLin η + (F k).toEuclideanLin w +
            (E k).toEuclideanLin δp) ≤ betaHat k)
    (hlip : ∀ k : Fin N,
      let qBar := (C k).toEuclideanLin (xBar k.castSucc) + (D k).toEuclideanLin (uBar k)
      ∀ q ∈ compactUncertaintySet qBar (C k + D k * K k) (G k)
        (supportValueSeq N α betaHat k.castSucc • Q k.castSucc),
        ‖φ k q - φ k qBar‖ ≤ γ k * ‖q - qBar‖)
    {w : Fin N → EuclideanSpace ℝ (Fin nw)}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx)}
    {u : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hcl : IsClosedLoopTrajectory N f xBar uBar K w x u)
    (hx0 : x 0 - xBar 0 ∈ stateEllipsoid (supportValueSeq N α betaHat 0 • Q 0)) :
    (∀ k : Fin (N + 1), (supportValueSeq N α betaHat k • Q k).PosDef) ∧
    ∀ k : Fin (N + 1),
      x k - xBar k ∈ stateEllipsoid (supportValueSeq N α betaHat k • Q k) := by
  rw [satisfiesLyapunovCondition_def] at hlyap
  have hw : ∀ k : Fin N, ‖w k‖ ≤ 1 :=
    ((isClosedLoopTrajectory_def N f xBar uBar K w x u).mp hcl).1
  have hβpos : ∀ k : Fin (N + 1), 0 < supportValueSeq N α betaHat k :=
    supportValueSeq_pos α hbetaPos
  have hx0' : x 0 - xBar 0 ∈ scaledEllipsoid (Q 0) (supportValueSeq N α betaHat 0) := by
    rwa [stateEllipsoid_smul_eq_scaledEllipsoid (hQ 0) (hβpos 0)] at hx0
  refine ⟨fun k ↦ (hQ k).smul (hβpos k), fun k ↦ ?_⟩
  rw [stateEllipsoid_smul_eq_scaledEllipsoid (hQ k) (hβpos k)]
  refine Fin.induction hx0' (fun j hj ↦ ?_) k
  have hj_ell :
      x j.castSucc - xBar j.castSucc ∈
        stateEllipsoid (supportValueSeq N α betaHat j.castSucc • Q j.castSucc) := by
    rwa [stateEllipsoid_smul_eq_scaledEllipsoid (hQ j.castSucc) (hβpos j.castSucc)]
  let qBar := (C j).toEuclideanLin (xBar j.castSucc) + (D j).toEuclideanLin (uBar j)
  let δq :=
    (C j + D j * K j).toEuclideanLin (x j.castSucc - xBar j.castSucc) + (G j).toEuclideanLin (w j)
  have hq_mem : qBar + δq ∈ compactUncertaintySet qBar (C j + D j * K j) (G j)
      (supportValueSeq N α betaHat j.castSucc • Q j.castSucc) :=
    add_mem_compactUncertaintySet qBar hj_ell (hw j)
  have hlip_j : ‖φ j (qBar + δq) - φ j qBar‖ ≤ γ j * ‖δq‖ := by
    have h0 : ‖φ j (qBar + δq) - φ j qBar‖ ≤ γ j * ‖(qBar + δq) - qBar‖ :=
      hlip j (qBar + δq) hq_mem
    simpa only [add_sub_cancel_left] using h0
  have hstep_dyn := convertedModel_diff_step hconv hnom hcl j
  change x j.succ - xBar j.succ =
    (A j + B j * K j).toEuclideanLin (x j.castSucc - xBar j.castSucc) +
      (F j).toEuclideanLin (w j) +
      (E j).toEuclideanLin (φ j (qBar + δq) - φ j qBar) at hstep_dyn
  rw [hstep_dyn]
  exact scaledEllipsoid_step_invariant betaHat j hα (hlyap j) (hdual j) hj hlip_j (hw j)

end Theorem2

end Papers.arxiv_2209_03535
