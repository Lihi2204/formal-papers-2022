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
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Core Definitions for Regret of $\mathcal{H}_{\infty}$ Control

Canonical definitions on `Matrix` and `lp` / `EuclideanSpace` carriers for Aren Karapetyan,
Andrea Iannelli, and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control*
(`arXiv:2203.16237`):

- Disturbed discrete-time LTI state trajectories, causal state-history policies, finite- and
  infinite-horizon $\ell_2$ disturbance norms, cost-to-go, offline optimal costs, and dynamic
  regret.
- Finite-horizon and stationary coupled generalized $\mathcal{H}_{\infty}$ Riccati equations,
  admissibility sets, feedback gains, worst-case disturbances, and initial-state sets $X_s$.
- Forward Lyapunov iteration, finite-horizon state transition matrices, and explicit regret-bound
  constants $k_1, k_2, k_1', k_2'$.

## Source correspondence

- `main.tex:111-169`: LTI dynamics, costs, $\mathcal{H}_\infty$ problem, regret.
- `main.tex:186-252`.
- `main.tex:258-415`: cost-to-go, transition matrices, and infinite-horizon $k_1, k_2$.

## Formalization Notes

- At `main.tex:319`, the infinite-horizon offline LQR gain is printed with a leading minus sign
  (`K = -(R + B^\top P B)^{-1} B^\top P A`); the definitions below use the consistent sign
  `Matrix.lqrGain A B R P = (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)` matching `main.tex:456`.
-/

@[expose] public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator

/-! ### Disturbed LTI dynamics, causal policies, and $\ell_2$ disturbance norms -/

section Dynamics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Disturbed discrete-time LTI state trajectory $x_{t+1} = A x_t + B u_t + w_t$ starting from
$x_0 \in \mathbb{R}^n$. -/
def disturbedTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ :=
  Dynamics.stateRollout (fun _ x uv ↦ A *ᵥ x + B *ᵥ uv.1 + uv.2) x₀ (fun t ↦ (u t, w t))

/-- Structural recursion characterization of `disturbedTrajectory`. -/
theorem disturbedTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    disturbedTrajectory A B x₀ u w =
      Nat.rec x₀ (fun t xt ↦ A *ᵥ xt + B *ᵥ u t + w t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [disturbedTrajectory, Dynamics.stateRollout_succ] at ih ⊢; rw [ih]

/-- At $t = 0$, `disturbedTrajectory` equals the initial state $x_0$. -/
@[simp]
lemma disturbedTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    disturbedTrajectory A B x₀ u w 0 = x₀ := rfl

/-- One-step recursion for `disturbedTrajectory`: $x_{t+1} = A x_t + B u_t + w_t$. -/
@[simp]
lemma disturbedTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    disturbedTrajectory A B x₀ u w (t + 1) =
      A *ᵥ disturbedTrajectory A B x₀ u w t + B *ᵥ u t + w t := rfl

/-- Causality of `disturbedTrajectory`: step $T$ depends only on $u_t, w_t$ for $t < T$. -/
theorem disturbedTrajectory_congr {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x₀ : n → ℝ}
    {u₁ u₂ : ℕ → m → ℝ} {w₁ w₂ : ℕ → n → ℝ} {T : ℕ}
    (hu : ∀ t < T, u₁ t = u₂ t) (hw : ∀ t < T, w₁ t = w₂ t) :
    disturbedTrajectory A B x₀ u₁ w₁ T = disturbedTrajectory A B x₀ u₂ w₂ T :=
  Dynamics.stateRollout_congr_control fun t ht ↦ Prod.ext (hu t ht) (hw t ht)

/-- Joint additivity of `disturbedTrajectory` in `(x₀, u, w)`. -/
theorem disturbedTrajectory_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ y₀ : n → ℝ)
    (u₁ u₂ : ℕ → m → ℝ) (w₁ w₂ : ℕ → n → ℝ) (t : ℕ) :
    disturbedTrajectory A B (x₀ + y₀) (u₁ + u₂) (w₁ + w₂) t =
      disturbedTrajectory A B x₀ u₁ w₁ t + disturbedTrajectory A B y₀ u₂ w₂ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [disturbedTrajectory_succ, ih, Pi.add_apply, Matrix.mulVec_add]
    abel

/-- Joint subtraction of `disturbedTrajectory` in `(x₀, u, w)`. -/
theorem disturbedTrajectory_sub (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ y₀ : n → ℝ)
    (u₁ u₂ : ℕ → m → ℝ) (w₁ w₂ : ℕ → n → ℝ) (t : ℕ) :
    disturbedTrajectory A B (x₀ - y₀) (u₁ - u₂) (w₁ - w₂) t =
      disturbedTrajectory A B x₀ u₁ w₁ t - disturbedTrajectory A B y₀ u₂ w₂ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [disturbedTrajectory_succ, ih, Pi.sub_apply, Matrix.mulVec_sub]
    abel

/-- Time-shift semigroup property of `disturbedTrajectory`. -/
theorem disturbedTrajectory_add_time (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k j : ℕ) :
    disturbedTrajectory A B x₀ u w (k + j) =
      disturbedTrajectory A B (disturbedTrajectory A B x₀ u w k)
        (fun s ↦ u (k + s)) (fun s ↦ w (k + s)) j :=
  Dynamics.stateRollout_add _ x₀ _ k j

/-- Causal state-feedback policies $\mu \in \mathcal{M}$ mapping current and past states
$(x_0, \dots, x_t)$ to control input $u_t \in \mathbb{R}^m$. -/
abbrev CausalPolicy (n m : Type*) : Type _ :=
  (t : ℕ) → (Fin (t + 1) → n → ℝ) → (m → ℝ)

/-- Closed-loop state trajectory under a causal policy $\mu$ and disturbance $w$. -/
def policyTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
    A *ᵥ policyTrajectory A B x₀ μ w t +
      B *ᵥ μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k) + w t

/-- At $t = 0$, `policyTrajectory` equals $x_0$. -/
@[simp]
lemma policyTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) :
    policyTrajectory A B x₀ μ w 0 = x₀ := by
  simp [policyTrajectory]

/-- One-step update for `policyTrajectory`. -/
@[simp]
lemma policyTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) (t : ℕ) :
    policyTrajectory A B x₀ μ w (t + 1) =
      A *ᵥ policyTrajectory A B x₀ μ w t +
        B *ᵥ μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k) + w t := by
  simp [policyTrajectory]

/-- Definitional recursion characterization of `policyTrajectory`. -/
theorem policyTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) :
    policyTrajectory A B x₀ μ w 0 = x₀ ∧
      ∀ t, policyTrajectory A B x₀ μ w (t + 1) =
        A *ᵥ policyTrajectory A B x₀ μ w t +
          B *ᵥ μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k) + w t :=
  ⟨policyTrajectory_zero _ _ _ _ _, policyTrajectory_succ _ _ _ _ _⟩

/-- Control sequence generated by causal policy $\mu$ on initial state $x_0$ and noise $w$. -/
def policyControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) (t : ℕ) : m → ℝ :=
  μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k)

/-- Definitional formula for `policyControl`. -/
theorem policyControl_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) :
    policyControl A B x₀ μ w =
      fun t ↦ μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k) := rfl

/-- Pointwise evaluation of `policyControl`. -/
@[simp]
lemma policyControl_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (μ : CausalPolicy n m) (w : ℕ → n → ℝ) (t : ℕ) :
    policyControl A B x₀ μ w t =
      μ t (fun k : Fin (t + 1) ↦ policyTrajectory A B x₀ μ w k) := rfl

/-- Closed-loop trajectory shifted to start at time $i$ from state $x_i$ under a time-varying
state-feedback map $\kappa_t(x)$. -/
def feedbackTrajectoryFrom (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ :=
  Dynamics.stateRollout (fun s x ws ↦ A *ᵥ x + B *ᵥ κ (i + s) x + ws) xᵢ
    (fun s ↦ w (i + s))

/-- At offset $0$, `feedbackTrajectoryFrom` equals $x_i$. -/
@[simp]
lemma feedbackTrajectoryFrom_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) :
    feedbackTrajectoryFrom A B κ i xᵢ w 0 = xᵢ := rfl

/-- One-step update for `feedbackTrajectoryFrom`. -/
@[simp]
lemma feedbackTrajectoryFrom_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) (s : ℕ) :
    feedbackTrajectoryFrom A B κ i xᵢ w (s + 1) =
      A *ᵥ feedbackTrajectoryFrom A B κ i xᵢ w s +
        B *ᵥ κ (i + s) (feedbackTrajectoryFrom A B κ i xᵢ w s) + w (i + s) := rfl

/-- Control input at global step $t \ge i$ produced by feedback law $\kappa$ from `(i, xᵢ)`. -/
def feedbackControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) : m → ℝ :=
  κ t (feedbackTrajectoryFrom A B κ i xᵢ w (t - i))

/-- Pointwise evaluation of `feedbackControl`. -/
@[simp]
lemma feedbackControl_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) (t : ℕ) :
    feedbackControl A B κ i xᵢ w t =
      κ t (feedbackTrajectoryFrom A B κ i xᵢ w (t - i)) := rfl

end Dynamics

section LinearFeedbackAndNorms

variable {n m : Type*} [Fintype n]

/-- Static linear state-feedback policy $\mu(x_0, \dots, x_t) = -K x_t$. -/
def staticFeedbackPolicy (K : Matrix m n ℝ) : CausalPolicy n m :=
  fun t hist ↦ -(K *ᵥ hist ⟨t, Nat.lt_succ_self t⟩)

/-- Evaluation of `staticFeedbackPolicy`. -/
@[simp]
lemma staticFeedbackPolicy_apply (K : Matrix m n ℝ) (t : ℕ) (hist : Fin (t + 1) → n → ℝ) :
    staticFeedbackPolicy K t hist = -(K *ᵥ hist ⟨t, Nat.lt_succ_self t⟩) := rfl

/-- Time-varying linear state-feedback policy $\mu(x_0, \dots, x_t) = -K_t x_t$. -/
def timeFeedbackPolicy (K : ℕ → Matrix m n ℝ) : CausalPolicy n m :=
  fun t hist ↦ -(K t *ᵥ hist ⟨t, Nat.lt_succ_self t⟩)

/-- Evaluation of `timeFeedbackPolicy`. -/
@[simp]
lemma timeFeedbackPolicy_apply (K : ℕ → Matrix m n ℝ) (t : ℕ) (hist : Fin (t + 1) → n → ℝ) :
    timeFeedbackPolicy K t hist = -(K t *ᵥ hist ⟨t, Nat.lt_succ_self t⟩) := rfl

/-- Finite-horizon $\ell_2(0, T)$ norm $\|w\|_{[0, T-1]} = (\sum_{t=0}^{T-1} \|w_t\|^2)^{1/2}$. -/
noncomputable def finL2Norm (T : ℕ) (w : ℕ → n → ℝ) : ℝ :=
  √(∑ t ∈ Finset.range T, w t ⬝ᵥ w t)

/-- Definitional formula for `finL2Norm`. -/
theorem finL2Norm_def (T : ℕ) (w : ℕ → n → ℝ) :
    finL2Norm T w = √(∑ t ∈ Finset.range T, w t ⬝ᵥ w t) := rfl

/-- Finite-horizon $\ell_2$ norm at horizon $0$ is $0$. -/
@[simp]
lemma finL2Norm_zero (w : ℕ → n → ℝ) : finL2Norm 0 w = 0 := by simp [finL2Norm_def]

/-- Predicate for finite-energy disturbance signals $w \in \mathcal{L}_2(0, \infty)$ using
Mathlib's canonical `Memℓp` on `EuclideanSpace ℝ n`. -/
def IsL2Signal (w : ℕ → n → ℝ) : Prop :=
  Memℓp (fun t : ℕ ↦ WithLp.toLp 2 (w t)) 2

/-- Definitional characterization of `IsL2Signal`. -/
theorem isL2Signal_def (w : ℕ → n → ℝ) :
    IsL2Signal w = Memℓp (fun t : ℕ ↦ WithLp.toLp 2 (w t)) 2 := rfl

/-- Infinite-horizon $\ell_2$ norm $\|w\| = (\sum_{t=0}^\infty \|w_t\|^2)^{1/2}$. -/
noncomputable def infL2Norm (w : ℕ → n → ℝ) : ℝ :=
  √(∑' t : ℕ, w t ⬝ᵥ w t)

/-- Definitional formula for `infL2Norm`. -/
theorem infL2Norm_def (w : ℕ → n → ℝ) :
    infL2Norm w = √(∑' t : ℕ, w t ⬝ᵥ w t) := rfl

/-- Unit $\ell_2$ ball $\bar{\mathcal{L}}_2 = \{ w \in \mathcal{L}_2 : \|w\| \le 1 \}$. -/
def UnitBallL2 (w : ℕ → n → ℝ) : Prop :=
  IsL2Signal w ∧ infL2Norm w ≤ 1

/-- Definitional characterization of `UnitBallL2`. -/
@[simp]
lemma unitBallL2_iff (w : ℕ → n → ℝ) :
    UnitBallL2 w ↔ IsL2Signal w ∧ infL2Norm w ≤ 1 := Iff.rfl

/-- Unit $\ell_2$ sphere $\{ w \in \mathcal{L}_2 : \|w\| = 1 \}$. -/
def UnitSphereL2 (w : ℕ → n → ℝ) : Prop :=
  IsL2Signal w ∧ infL2Norm w = 1

/-- Definitional characterization of `UnitSphereL2`. -/
@[simp]
lemma unitSphereL2_iff (w : ℕ → n → ℝ) :
    UnitSphereL2 w ↔ IsL2Signal w ∧ infL2Norm w = 1 := Iff.rfl

end LinearFeedbackAndNorms

/-! ### Quadratic cost functionals, offline optimal cost, and dynamic regret -/

section CostAndRegret

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Cost-to-go functional $J_i^T(u, w; x_i)$ along state sequence $x$ and control sequence $u$
over $[i, T]$ (`main.tex:258`). -/
def costToGo (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (i T : ℕ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  x T ⬝ᵥ (QT *ᵥ x T) + ∑ t ∈ Finset.Ico i T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))

/-- Definitional formula for `costToGo`. -/
theorem costToGo_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (i T : ℕ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    costToGo Q R QT i T x u =
      x T ⬝ᵥ (QT *ᵥ x T) +
        ∑ t ∈ Finset.Ico i T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := rfl

/-- At $i = T$, `costToGo` reduces to the terminal cost $x_T^\top Q_T x_T$. -/
@[simp]
lemma costToGo_self (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x : ℕ → n → ℝ) (u : ℕ → m → ℝ) :
    costToGo Q R QT T T x u = x T ⬝ᵥ (QT *ᵥ x T) := by
  simp [costToGo_def]

/-- Finite-horizon total cost $J^T(u, w; x_0)$ (`main.tex:118`). -/
def finiteHorizonCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  costToGo Q R QT 0 T (disturbedTrajectory A B x₀ u w) u

/-- Definitional formula for `finiteHorizonCost`. -/
theorem finiteHorizonCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    finiteHorizonCost A B Q R QT T x₀ u w =
      disturbedTrajectory A B x₀ u w T ⬝ᵥ (QT *ᵥ disturbedTrajectory A B x₀ u w T) +
        ∑ t ∈ Finset.range T,
          (disturbedTrajectory A B x₀ u w t ⬝ᵥ (Q *ᵥ disturbedTrajectory A B x₀ u w t) +
            u t ⬝ᵥ (R *ᵥ u t)) := by
  simp [finiteHorizonCost, costToGo_def, Nat.Ico_zero_eq_range]

/-- Infinite-horizon cost $J(u, w; x_0) = \lim_{T \to \infty} J^T(u, w; x_0)$ (`main.tex:121`). -/
noncomputable def infHorizonCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  limUnder atTop (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ u w)

/-- Definitional formula for `infHorizonCost`. -/
theorem infHorizonCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    infHorizonCost A B Q R QT x₀ u w =
      limUnder atTop (fun T : ℕ ↦ finiteHorizonCost A B Q R QT T x₀ u w) := rfl

/-- Finite-horizon cost-to-go $J_i^T(\kappa, w; x_i)$ under state-feedback law $\kappa$
(`main.tex:258`). -/
def feedbackCostToGo (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i T : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  costToGo Q R QT i T (fun t ↦ feedbackTrajectoryFrom A B κ i xᵢ w (t - i))
    (feedbackControl A B κ i xᵢ w)

/-- Definitional formula for `feedbackCostToGo`. -/
theorem feedbackCostToGo_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i T : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) :
    feedbackCostToGo A B Q R QT κ i T xᵢ w =
      costToGo Q R QT i T (fun t ↦ feedbackTrajectoryFrom A B κ i xᵢ w (t - i))
        (feedbackControl A B κ i xᵢ w) := rfl

/-- Infinite-horizon cost-to-go $J(\kappa, w; x_i) = \lim_{T \to \infty} J_i^T(\kappa, w; x_i)$
under state-feedback law $\kappa$ (`main.tex:261`). -/
noncomputable def infFeedbackCostToGo (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  limUnder atTop (fun T : ℕ ↦ feedbackCostToGo A B Q R QT κ i T xᵢ w)

/-- Definitional formula for `infFeedbackCostToGo`. -/
theorem infFeedbackCostToGo_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (κ : ℕ → (n → ℝ) → (m → ℝ)) (i : ℕ) (xᵢ : n → ℝ) (w : ℕ → n → ℝ) :
    infFeedbackCostToGo A B Q R QT κ i xᵢ w =
      limUnder atTop (fun T : ℕ ↦ feedbackCostToGo A B Q R QT κ i T xᵢ w) := rfl

/-- Optimal finite-horizon offline cost $\inf_u J^T(u, w; x_0)$. -/
noncomputable def finOfflineOptimalCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  sInf (Set.range fun u : ℕ → m → ℝ ↦ finiteHorizonCost A B Q R QT T x₀ u w)

/-- Definitional formula for `finOfflineOptimalCost`. -/
theorem finOfflineOptimalCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    finOfflineOptimalCost A B Q R QT T x₀ w =
      sInf (Set.range fun u : ℕ → m → ℝ ↦ finiteHorizonCost A B Q R QT T x₀ u w) := rfl

/-- Finite-horizon dynamic regret $\mathcal{R}_T(u, w) = J^T(u, w; x_0) - J^T(u^\star, w; x_0)$
(`main.tex:161`). -/
noncomputable def finDynamicRegret (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  finiteHorizonCost A B Q R QT T x₀ u w - finOfflineOptimalCost A B Q R QT T x₀ w

/-- Definitional formula for `finDynamicRegret`. -/
theorem finDynamicRegret_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    finDynamicRegret A B Q R QT T x₀ u w =
      finiteHorizonCost A B Q R QT T x₀ u w - finOfflineOptimalCost A B Q R QT T x₀ w := rfl

/-- Infinite-horizon dynamic regret $\mathcal{R}(\mathcal{A}, w) =
\lim_{T \to \infty} \mathcal{R}_T(\mathcal{A}, w)$ (`main.tex:329`). -/
noncomputable def infDynamicRegret (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  limUnder atTop (fun T : ℕ ↦ finDynamicRegret A B Q R QT T x₀ u w)

/-- Definitional formula for `infDynamicRegret`. -/
theorem infDynamicRegret_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    infDynamicRegret A B Q R QT x₀ u w =
      limUnder atTop (fun T : ℕ ↦ finDynamicRegret A B Q R QT T x₀ u w) := rfl

/-- Soft-constrained zero-sum game cost $J_\gamma^T(u, w; x_0)$ (`main.tex:188`). -/
def softGameFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  finiteHorizonCost A B Q R QT T x₀ u w - γ ^ 2 * ∑ t ∈ Finset.range T, w t ⬝ᵥ w t

/-- Definitional formula for `softGameFiniteCost`. -/
theorem softGameFiniteCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    softGameFiniteCost A B Q R QT γ T x₀ u w =
      finiteHorizonCost A B Q R QT T x₀ u w -
        γ ^ 2 * ∑ t ∈ Finset.range T, w t ⬝ᵥ w t := rfl

end CostAndRegret

/-! ### Coupled generalized $\mathcal{H}_{\infty}$ Riccati equations and policies -/

section HInftyRiccati

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Generalized Riccati coupling matrix $\Lambda(\gamma, M) = I + (B R^{-1} B^\top -
\gamma^{-2} I) M$ (`main.tex:204`). -/
noncomputable def hinfLambdaStep (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : ℝ)
    (M : Matrix n n ℝ) : Matrix n n ℝ :=
  1 + (B * R⁻¹ * Bᵀ - (γ⁻¹ ^ 2) • (1 : Matrix n n ℝ)) * M

/-- Definitional formula for `hinfLambdaStep`. -/
theorem hinfLambdaStep_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) :
    hinfLambdaStep B R γ M =
      1 + (B * R⁻¹ * Bᵀ - (γ⁻¹ ^ 2) • (1 : Matrix n n ℝ)) * M := rfl

/-- Single-step $\mathcal{H}_\infty$ generalized Riccati operator
$Q + A^\top M \Lambda(\gamma, M)^{-1} A$ (`main.tex:205`). -/
noncomputable def hinfRiccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * M * (hinfLambdaStep B R γ M)⁻¹ * A

/-- Definitional formula for `hinfRiccatiStep`. -/
theorem hinfRiccatiStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) :
    hinfRiccatiStep A B Q R γ M = Q + Aᵀ * M * (hinfLambdaStep B R γ M)⁻¹ * A := rfl

/-- Backward $\mathcal{H}_\infty$ generalized Riccati iteration indexed by remaining steps `k`,
with `hinfRiccatiIter ... 0 = QT` (`main.tex:208`). -/
noncomputable def hinfRiccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) : ℕ → Matrix n n ℝ
  | 0 => QT
  | k + 1 => hinfRiccatiStep A B Q R γ (hinfRiccatiIter A B Q R QT γ k)

/-- At remaining steps $0$, `hinfRiccatiIter` equals $Q_T$. -/
@[simp]
lemma hinfRiccatiIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) :
    hinfRiccatiIter A B Q R QT γ 0 = QT := rfl

/-- One-step backward recursion for `hinfRiccatiIter`. -/
@[simp]
lemma hinfRiccatiIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (k : ℕ) :
    hinfRiccatiIter A B Q R QT γ (k + 1) =
      hinfRiccatiStep A B Q R γ (hinfRiccatiIter A B Q R QT γ k) := rfl

/-- Finite-horizon $\gamma$-admissibility condition $\gamma^2 I - M_{t+1}(\gamma) \succ 0$ for
all $0 \le t < T$ (`main.tex:198`). -/
def IsHInfAdmissibleFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) : Prop :=
  0 < γ ∧ ∀ k < T, (γ ^ 2 • (1 : Matrix n n ℝ) - hinfRiccatiIter A B Q R QT γ k).PosDef

/-- Characterization of `IsHInfAdmissibleFinite`. -/
@[simp]
lemma isHInfAdmissibleFinite_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QT : Matrix n n ℝ} {γ : ℝ} {T : ℕ} :
    IsHInfAdmissibleFinite A B Q R QT γ T ↔
      0 < γ ∧ ∀ k < T, (γ ^ 2 • (1 : Matrix n n ℝ) - hinfRiccatiIter A B Q R QT γ k).PosDef :=
  Iff.rfl

/-- $\mathcal{H}_\infty$ state-feedback gain $R^{-1} B^\top M \Lambda(\gamma, M)^{-1} A$
(`main.tex:211`, `238`). -/
noncomputable def hinfFeedbackGain (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) : Matrix m n ℝ :=
  R⁻¹ * Bᵀ * M * (hinfLambdaStep B R γ M)⁻¹ * A

/-- Definitional formula for `hinfFeedbackGain`. -/
theorem hinfFeedbackGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) :
    hinfFeedbackGain A B R γ M = R⁻¹ * Bᵀ * M * (hinfLambdaStep B R γ M)⁻¹ * A := rfl

/-- Saddle-point closed-loop transition matrix $\Lambda(\gamma, M)^{-1} A$ (`main.tex:219`). -/
noncomputable def hinfSaddleStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (hinfLambdaStep B R γ M)⁻¹ * A

/-- Definitional formula for `hinfSaddleStep`. -/
theorem hinfSaddleStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) :
    hinfSaddleStep A B R γ M = (hinfLambdaStep B R γ M)⁻¹ * A := rfl

/-- Finite-horizon $\mathcal{H}_\infty$ feedback gain $K_t^\infty$ for $0 \le t < T$. -/
noncomputable def hinfGainFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T t : ℕ) : Matrix m n ℝ :=
  if t < T then
    hinfFeedbackGain A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t))
  else 0

/-- Evaluates `hinfGainFinite` for $t < T$. -/
@[simp]
lemma hinfGainFinite_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) {t : ℕ} (ht : t < T) :
    hinfGainFinite A B Q R QT γ T t =
      hinfFeedbackGain A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t)) := by
  simp [hinfGainFinite, ht]

/-- Evaluates `hinfGainFinite` for $T \le t$. -/
@[simp]
lemma hinfGainFinite_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) {t : ℕ} (ht : T ≤ t) :
    hinfGainFinite A B Q R QT γ T t = 0 := by
  simp [hinfGainFinite, not_lt_of_ge ht]

/-- Finite-horizon worst-case saddle-point state trajectory $x_t^\infty$ (`main.tex:219`). -/
noncomputable def hinfWorstTrajectoryFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ)
    (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
    if t < T then
      hinfSaddleStep A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t)) *ᵥ
        hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t
    else 0

/-- At $t = 0$, `hinfWorstTrajectoryFinite` equals $x_0$. -/
@[simp]
lemma hinfWorstTrajectoryFinite_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) (x₀ : n → ℝ) :
    hinfWorstTrajectoryFinite A B Q R QT γ T x₀ 0 = x₀ := rfl

/-- One-step recursion for `hinfWorstTrajectoryFinite`. -/
@[simp]
lemma hinfWorstTrajectoryFinite_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) (x₀ : n → ℝ) (t : ℕ) :
    hinfWorstTrajectoryFinite A B Q R QT γ T x₀ (t + 1) =
      if t < T then
        hinfSaddleStep A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t)) *ᵥ
          hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t
      else 0 := rfl

/-- Finite-horizon open-loop worst-case disturbance $w_t^\star$ (`main.tex:224`). -/
noncomputable def hinfWorstDisturbanceFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ)
    (x₀ : n → ℝ) (t : ℕ) : n → ℝ :=
  if t < T then
    (γ⁻¹ ^ 2 • (hinfRiccatiIter A B Q R QT γ (T - 1 - t) *
      hinfSaddleStep A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t)))) *ᵥ
      hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t
  else 0

/-- Evaluates `hinfWorstDisturbanceFinite` for $t < T$. -/
@[simp]
lemma hinfWorstDisturbanceFinite_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ)
    (x₀ : n → ℝ) {t : ℕ} (ht : t < T) :
    hinfWorstDisturbanceFinite A B Q R QT γ T x₀ t =
      (γ⁻¹ ^ 2 • (hinfRiccatiIter A B Q R QT γ (T - 1 - t) *
        hinfSaddleStep A B R γ (hinfRiccatiIter A B Q R QT γ (T - 1 - t)))) *ᵥ
        hinfWorstTrajectoryFinite A B Q R QT γ T x₀ t := by
  simp [hinfWorstDisturbanceFinite, ht]

/-- Evaluates `hinfWorstDisturbanceFinite` for $T \le t$. -/
@[simp]
lemma hinfWorstDisturbanceFinite_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ)
    (x₀ : n → ℝ) {t : ℕ} (ht : T ≤ t) :
    hinfWorstDisturbanceFinite A B Q R QT γ T x₀ t = 0 := by
  simp [hinfWorstDisturbanceFinite, not_lt_of_ge ht]

/-- Stationary nonnegative-definite solution predicate for the infinite-horizon generalized ARE
with $\gamma^2 I - M \succ 0$ (`main.tex:236-244`). -/
def IsHInfARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) : Prop :=
  0 < γ ∧ M.PosSemidef ∧ (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef ∧
    hinfRiccatiStep A B Q R γ M = M

/-- Characterization of `IsHInfARE`. -/
@[simp]
lemma isHInfARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ} :
    IsHInfARE A B Q R γ M ↔
      0 < γ ∧ M.PosSemidef ∧ (γ ^ 2 • (1 : Matrix n n ℝ) - M).PosDef ∧
        hinfRiccatiStep A B Q R γ M = M :=
  Iff.rfl

/-- Well-posed stationary solution predicate for the infinite-horizon generalized ARE where the
worst-case saddle transition matrix $\Lambda(\gamma, M)^{-1} A$ is Schur stable (`main.tex:244`). -/
def IsHInfStabilizingARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) : Prop :=
  IsHInfARE A B Q R γ M ∧ (hinfSaddleStep A B R γ M).IsSchurStable

/-- Characterization of `IsHInfStabilizingARE`. -/
@[simp]
lemma isHInfStabilizingARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ} :
    IsHInfStabilizingARE A B Q R γ M ↔
      IsHInfARE A B Q R γ M ∧ (hinfSaddleStep A B R γ M).IsSchurStable :=
  Iff.rfl

/-- Infinite-horizon worst-case trajectory $x_{t+1}^\infty = \Lambda(\bar{\gamma})^{-1} A
x_t^\infty$ (`main.tex:251`). -/
noncomputable def hinfWorstTrajectoryInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℕ) : n → ℝ :=
  (hinfSaddleStep A B R γ M ^ t) *ᵥ x₀

/-- Definitional formula for `hinfWorstTrajectoryInf`. -/
theorem hinfWorstTrajectoryInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    hinfWorstTrajectoryInf A B R γ M x₀ t = (hinfSaddleStep A B R γ M ^ t) *ᵥ x₀ := rfl

/-- At $t = 0$, `hinfWorstTrajectoryInf` equals $x_0$. -/
@[simp]
lemma hinfWorstTrajectoryInf_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) :
    hinfWorstTrajectoryInf A B R γ M x₀ 0 = x₀ := by
  simp [hinfWorstTrajectoryInf_def]

/-- One-step recursion for `hinfWorstTrajectoryInf`. -/
@[simp]
lemma hinfWorstTrajectoryInf_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    hinfWorstTrajectoryInf A B R γ M x₀ (t + 1) =
      hinfSaddleStep A B R γ M *ᵥ hinfWorstTrajectoryInf A B R γ M x₀ t := by
  simp [hinfWorstTrajectoryInf_def, pow_succ', Matrix.mulVec_mulVec]

/-- Infinite-horizon worst-case open-loop disturbance $w_t^\star$ (`main.tex:246`). -/
noncomputable def hinfWorstDisturbanceInf (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℕ) : n → ℝ :=
  (γ⁻¹ ^ 2 • (M * hinfSaddleStep A B R γ M)) *ᵥ hinfWorstTrajectoryInf A B R γ M x₀ t

/-- Definitional formula for `hinfWorstDisturbanceInf`. -/
theorem hinfWorstDisturbanceInf_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    hinfWorstDisturbanceInf A B R γ M x₀ t =
      (γ⁻¹ ^ 2 • (M * hinfSaddleStep A B R γ M)) *ᵥ
        hinfWorstTrajectoryInf A B R γ M x₀ t := rfl

/-- Admissible initial-state condition $x_0 \in X_s$ for the finite-horizon $\mathcal{H}_\infty$
saddle point at attenuation level $\gamma$ (`main.tex:230`). -/
def IsHInfAdmissibleInitFinite (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ) (γ : ℝ) (x₀ : n → ℝ) : Prop :=
  IsHInfAdmissibleFinite A B Q R QT γ T ∧
    finL2Norm T (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) = 1

/-- Characterization of `IsHInfAdmissibleInitFinite`. -/
@[simp]
lemma isHInfAdmissibleInitFinite_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ} {T : ℕ} {γ : ℝ} {x₀ : n → ℝ} :
    IsHInfAdmissibleInitFinite A B Q R QT T γ x₀ ↔
      IsHInfAdmissibleFinite A B Q R QT γ T ∧
        finL2Norm T (hinfWorstDisturbanceFinite A B Q R QT γ T x₀) = 1 :=
  Iff.rfl

/-- Admissible initial-state condition $x_0 \in X_s$ for the infinite-horizon $\mathcal{H}_\infty$
saddle point at level $(\bar{\gamma}, M)$ (`main.tex:230, 244`). -/
def IsHInfAdmissibleInitInf (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ) (x₀ : n → ℝ) : Prop :=
  IsHInfStabilizingARE A B Q R γ M ∧
    UnitSphereL2 (hinfWorstDisturbanceInf A B R γ M x₀)

/-- Characterization of `IsHInfAdmissibleInitInf`. -/
@[simp]
lemma isHInfAdmissibleInitInf_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ} {x₀ : n → ℝ} :
    IsHInfAdmissibleInitInf A B Q R γ M x₀ ↔
      IsHInfStabilizingARE A B Q R γ M ∧
        UnitSphereL2 (hinfWorstDisturbanceInf A B R γ M x₀) :=
  Iff.rfl

end HInftyRiccati

/-! ### Spectral radius, transition matrices, and regret-bound constants -/

section LyapunovAndCoupling

variable {n m : Type*} [Fintype n]

/-- Forward Lyapunov iteration $P_{i+1} = F^\top P_i F + Q$ (`main.tex:266`). -/
def lyapunovIter (F Q P₀ : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => P₀
  | i + 1 => Fᵀ * lyapunovIter F Q P₀ i * F + Q

/-- At step $0$, `lyapunovIter` equals $P_0$. -/
@[simp]
lemma lyapunovIter_zero (F Q P₀ : Matrix n n ℝ) : lyapunovIter F Q P₀ 0 = P₀ := rfl

/-- One-step recursion for `lyapunovIter`. -/
@[simp]
lemma lyapunovIter_succ (F Q P₀ : Matrix n n ℝ) (i : ℕ) :
    lyapunovIter F Q P₀ (i + 1) = Fᵀ * lyapunovIter F Q P₀ i * F + Q := rfl

/-- Infinite-horizon quadratic control-coupling matrix $H = B (R + B^\top P B)^{-1} B^\top$
(`main.tex:326`). -/
noncomputable def lqrQuadCoupling [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  B * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ

/-- Definitional formula for `lqrQuadCoupling`. -/
theorem lqrQuadCoupling_def [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrQuadCoupling B R P = B * (Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ := rfl

end LyapunovAndCoupling

section ConstantsAndTransitions

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- State transition matrix $\Phi(t, t_0) = F_{t-1} \cdots F_{t_0}$ for $t > t_0$, and $I_n$
otherwise (`main.tex:440`). -/
def stateTransition (F : ℕ → Matrix n n ℝ) : ℕ → ℕ → Matrix n n ℝ
  | 0, _ => 1
  | t + 1, t₀ => if t₀ ≤ t then F t * stateTransition F t t₀ else 1

/-- For $t \le t_0$, `stateTransition F t t₀ = 1`. -/
@[simp]
lemma stateTransition_of_le (F : ℕ → Matrix n n ℝ) {t t₀ : ℕ} (ht : t ≤ t₀) :
    stateTransition F t t₀ = 1 := by
  cases t with
  | zero => rfl
  | succ k => simp [stateTransition, Nat.not_le_of_gt ht]

/-- One-step forward product `stateTransition F (t + 1) t₀ = F t * stateTransition F t t₀` when
$t_0 \le t$. -/
@[simp]
lemma stateTransition_succ_of_le (F : ℕ → Matrix n n ℝ) {t t₀ : ℕ} (ht : t₀ ≤ t) :
    stateTransition F (t + 1) t₀ = F t * stateTransition F t t₀ := by
  simp [stateTransition, ht]

/-- Linear regret constant $k_1$ in Theorem 1 (`main.tex:411`). -/
noncomputable def hinfRegretK1 (PInf P H : Matrix n n ℝ) (c lamBar lam X : ℝ) : ℝ :=
  4 * max ‖PInf‖ ‖P‖ +
    4 * c * max ‖PInf‖ ‖P‖ * (2 + X) * (lamBar / (1 - lamBar)) +
    2 * ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2)

/-- Definitional formula for `hinfRegretK1`. -/
theorem hinfRegretK1_def (PInf P H : Matrix n n ℝ) (c lamBar lam X : ℝ) :
    hinfRegretK1 PInf P H c lamBar lam X =
      4 * max ‖PInf‖ ‖P‖ +
        4 * c * max ‖PInf‖ ‖P‖ * (2 + X) * (lamBar / (1 - lamBar)) +
        2 * ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) := rfl

/-- Quadratic regret constant $k_2$ in Theorem 1 (`main.tex:410`). -/
noncomputable def hinfRegretK2 (PInf P H : Matrix n n ℝ) (c lam : ℝ) : ℝ :=
  2 * max ‖PInf‖ ‖P‖ + ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2)

/-- Definitional formula for `hinfRegretK2`. -/
theorem hinfRegretK2_def (PInf P H : Matrix n n ℝ) (c lam : ℝ) :
    hinfRegretK2 PInf P H c lam =
      2 * max ‖PInf‖ ‖P‖ + ‖H‖ * ‖P‖ ^ 2 * (c ^ 2 / (1 - lam) ^ 2) := rfl

end ConstantsAndTransitions

end Papers.arxiv_2203_16237

end
