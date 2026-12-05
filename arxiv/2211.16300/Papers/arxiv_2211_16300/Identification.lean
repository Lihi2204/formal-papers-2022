module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2211_16300.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Membership Identification, Projected LMS, Feedback Stabilization, and Abstract Tubes

This module formalizes Section 3.1 (Set-membership identification, Lemma 1, and projected LMS
estimation, Equations (7)–(10)), Section 3.2 (Control policy, Assumption 1, and setpoint subspace,
Equations (11)–(12)), Section 3.4 (Assumption 2), and the abstract specifications of robust state
tubes (Section 3.3, Equation (13)), terminal invariant sets (Section 3.4, Equations (22)–(23)),
and predicted state tubes (Section 4.2, Equation (32)) from Anilkumar Parsi, Diyou Liu, Andrea
Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact set-membership reformulation"*
(`arXiv:2211.16300v1`).

## Main declarations

* `Papers.arxiv_2211_16300.UncertainLinearSystem.regressorD`,
  `Papers.arxiv_2211_16300.UncertainLinearSystem.residualVec`,
  `Papers.arxiv_2211_16300.UncertainLinearSystem.literalResidualVec`: regressor matrix
  $D(x_i, u_i)$, residual vector $d_{i+1}$ (Equation (8)), and the affine factorization
  `systemA_mulVec_add_systemB_mulVec`.
* `Papers.arxiv_2211_16300.nonFalsifiedSet`,
  `Papers.arxiv_2211_16300.nonFalsifiedPolyhedralSet`,
  `Papers.arxiv_2211_16300.nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet`: non-falsified set
  $\Delta_k$ and its hyperplane reformulation (Equation (7)).
* `Papers.arxiv_2211_16300.IsSetMembershipSequence`,
  `Papers.arxiv_2211_16300.IsRowwiseSetMembershipLPUpdate`,
  `Papers.arxiv_2211_16300.exists_setMembershipSequence_rowwiseLP`,
  `Papers.arxiv_2211_16300.true_param_mem_setMembership`: set-membership update scheme
  (Equations (7), (9)), explicit rowwise LP existence, and **Lemma 1** ($\theta^* \in \Theta_k$).
* `Papers.arxiv_2211_16300.euclideanProj`,
  `Papers.arxiv_2211_16300.lmsUnprojected`, `Papers.arxiv_2211_16300.lmsUpdate`,
  `Papers.arxiv_2211_16300.lmsUpdate_mem`, `Papers.arxiv_2211_16300.lmsUpdate_dist_le`:
  Euclidean metric projection via `Optimization.metricProj` and projected LMS update (Equation
  (10)).
* `Papers.arxiv_2211_16300.tubeControlLaw`,
  `Papers.arxiv_2211_16300.IsAsymptoticallyStabilizingGain`,
  `Papers.arxiv_2211_16300.isAsymptoticallyStabilizingGain_iff_forall_isSchurStable`,
  `Papers.arxiv_2211_16300.IsContractiveTubeMatrix`,
  `Papers.arxiv_2211_16300.SatisfiesSetpointSubspace`: feedback policy (Equation (11)),
  Assumption 1 and its `Matrix.IsSchurStable` equivalence, Assumption 2 (Equation (26)), and the
  setpoint subspace (Equation (12)).
* `Papers.arxiv_2211_16300.IsRobustStateTube`,
  `Papers.arxiv_2211_16300.IsTerminalInvariantSet`,
  `Papers.arxiv_2211_16300.IsPredictedStateTube`: abstract robust, terminal, and predicted
  tube specifications (Equations (13), (22)–(23), (32)).

## Source correspondence

* Section 3.1, `eq:SetInclusion` (Equation (7)), Equation (8), `eq:Theta_k` (Equation (9)),
  and Lemma 1: `UncertainLinearSystem.regressorD`, `UncertainLinearSystem.residualVec`,
  `UncertainLinearSystem.literalResidualVec`, `nonFalsifiedSet`, `nonFalsifiedPolyhedralSet`,
  `nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet`, `IsSetMembershipSequence`,
  `IsRowwiseSetMembershipLPUpdate`, `exists_setMembershipSequence_rowwiseLP`,
  `true_param_mem_setMembership`.
* Section 3.1, `eq:LMS` (Equation (10)): `euclideanProj`, `lmsUnprojected`, `lmsUpdate`,
  `lmsUpdate_mem`, `lmsUpdate_dist_le`.
* Section 3.2, `eq:InputParameterization` (Equation (11)), `As:Feedback` (Assumption 1),
  and `eq:SetpointSubspace` (Equation (12)): `tubeControlLaw`,
  `UncertainLinearSystem.closedLoopA`, `IsAsymptoticallyStabilizingGain`,
  `isAsymptoticallyStabilizingGain_iff_forall_isSchurStable`,
  `SatisfiesSetpointSubspace`, `exists_setpointSubspace_of_rightInverse`.
* Section 3.4, `As:Hx` (Assumption 2, Equation (26)): `IsContractiveTubeMatrix`,
  `contractive_closedLoopA_mulVec`, `contractive_closedLoopA_pow_mulVec`.
* Section 3.3, `eq:SetDynamics` (Equation (13)), Section 3.4, `eq:TerminalControlLaw` &
  `eq:TerminalCondition` (Equations (22)–(23)), and Section 4.2, `eq:PST_dynamics` (Equation (32)):
  `IsRobustStateTube`, `trajectory_mem_of_isRobustStateTube`, `IsTerminalInvariantSet`,
  `IsPredictedStateTube`, `IsRobustStateTube.to_isPredictedStateTube`.

## Formalization notes

* In Section 3.1, Equation (8) (`main_ESM.tex:153`), the residual vector is printed as
  $d_{i+1} := A_0 x_k + B_0 u_k - x_{i+1}$ for $i \in \mathbb{N}_{k-\tau}^{k-1}$, with subscript
  $k$ on $x_k$ and $u_k$. For the algebraic equality in Equation (7) (`main_ESM.tex:143–144`) to
  hold for window lengths $\tau \ge 2$, $d_{i+1}$ must evaluate $(A_0, B_0)$ at $(x_i, u_i)$, i.e.,
  $d_{i+1} := A_0 x_i + B_0 u_i - x_{i+1}$. Both the mathematically required form
  (`UncertainLinearSystem.residualVec`) and the literal printed form
  (`UncertainLinearSystem.literalResidualVec`) are formalized here.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Section 3.1: Regressor Factorization and Non-Falsified Parameter Sets -/

namespace UncertainLinearSystem

/-- The regressor matrix
$D(x, u) = \begin{bmatrix} A_1 x + B_1 u & \ldots & A_p x + B_p u \end{bmatrix}
\in \mathbb{R}^{n \times p}$ whose $j$-th column is $A_j x + B_j u$ (Equation (8)). -/
def regressorD {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun row col ↦ (sys.A col *ᵥ x + sys.B col *ᵥ u) row

theorem regressorD_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.regressorD x u = Matrix.of fun row col ↦ (sys.A col *ᵥ x + sys.B col *ᵥ u) row := by
  rfl

@[simp, grind =]
theorem regressorD_apply {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (row : Fin n) (col : Fin p) :
    sys.regressorD x u row col = (sys.A col *ᵥ x) row + (sys.B col *ᵥ u) row := by
  rfl

/-- Fundamental affine factorization of the parameter-dependent dynamics:
$A(\theta) x + B(\theta) u = A_0 x + B_0 u + D(x, u) \theta$ (Equations (2) and (8)). -/
theorem systemA_mulVec_add_systemB_mulVec {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ : Fin p → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ u =
      sys.A₀ *ᵥ x + sys.B₀ *ᵥ u + sys.regressorD x u *ᵥ θ := by
  ext row
  simp only [systemA_def, systemB_def, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, regressorD_apply, add_mul,
    Finset.sum_add_distrib]
  have hA :
      ∑ j : Fin n, (∑ col : Fin p, θ col * sys.A col row j) * x j =
        ∑ col : Fin p, θ col * ∑ j : Fin n, sys.A col row j * x j := by
    calc
      ∑ j : Fin n, (∑ col : Fin p, θ col * sys.A col row j) * x j
          = ∑ j : Fin n, ∑ col : Fin p, θ col * (sys.A col row j * x j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun col _ ↦ by ring
      _ = ∑ col : Fin p, ∑ j : Fin n, θ col * (sys.A col row j * x j) := Finset.sum_comm
      _ = ∑ col : Fin p, θ col * ∑ j : Fin n, sys.A col row j * x j := by
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            rw [← Finset.mul_sum]
  have hB :
      ∑ j : Fin m, (∑ col : Fin p, θ col * sys.B col row j) * u j =
        ∑ col : Fin p, θ col * ∑ j : Fin m, sys.B col row j * u j := by
    calc
      ∑ j : Fin m, (∑ col : Fin p, θ col * sys.B col row j) * u j
          = ∑ j : Fin m, ∑ col : Fin p, θ col * (sys.B col row j * u j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun col _ ↦ by ring
      _ = ∑ col : Fin p, ∑ j : Fin m, θ col * (sys.B col row j * u j) := Finset.sum_comm
      _ = ∑ col : Fin p, θ col * ∑ j : Fin m, sys.B col row j * u j := by
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            rw [← Finset.mul_sum]
  have hDA :
      ∑ col : Fin p, (∑ j : Fin n, sys.A col row j * x j) * θ col =
        ∑ col : Fin p, θ col * ∑ j : Fin n, sys.A col row j * x j :=
    Finset.sum_congr rfl fun col _ ↦ mul_comm _ _
  have hDB :
      ∑ col : Fin p, (∑ j : Fin m, sys.B col row j * u j) * θ col =
        ∑ col : Fin p, θ col * ∑ j : Fin m, sys.B col row j * u j :=
    Finset.sum_congr rfl fun col _ ↦ mul_comm _ _
  linarith

/-- The nominal one-step residual vector $d_{i+1} = A_0 x_i + B_0 u_i - x_{i+1}$ evaluated at step
$i$ (Equation (8), mathematically required index $i$ matching Equation (7) and Equation (23)). -/
def residualVec {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) : Fin n → ℝ :=
  sys.A₀ *ᵥ x_i + sys.B₀ *ᵥ u_i - x_next

theorem residualVec_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) :
    sys.residualVec x_i u_i x_next = sys.A₀ *ᵥ x_i + sys.B₀ *ᵥ u_i - x_next := by
  rfl

@[simp, grind =]
theorem residualVec_apply {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) (row : Fin n) :
    sys.residualVec x_i u_i x_next row =
      (sys.A₀ *ᵥ x_i) row + (sys.B₀ *ᵥ u_i) row - x_next row := by
  rfl

/-- The literal printed residual vector $d_{i+1} := A_0 x_k + B_0 u_k - x_{i+1}$ from Equation (8)
(`main_ESM.tex:153`), where $(x_k, u_k)$ appears with subscript $k$ rather than $i$. -/
def literalResidualVec {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) : Fin n → ℝ :=
  sys.A₀ *ᵥ x_k + sys.B₀ *ᵥ u_k - x_next

theorem literalResidualVec_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    sys.literalResidualVec x_k u_k x_next = sys.A₀ *ᵥ x_k + sys.B₀ *ᵥ u_k - x_next := by
  rfl

@[simp, grind =]
theorem literalResidualVec_apply {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) (row : Fin n) :
    sys.literalResidualVec x_k u_k x_next row =
      (sys.A₀ *ᵥ x_k) row + (sys.B₀ *ᵥ u_k) row - x_next row := by
  rfl

/-- Algebraic rearrangement relating the disturbance realization
$x_{i+1} - A(\theta) x_i - B(\theta) u_i$ to the residual vector $d_{i+1}$ and regressor matrix
$D_i$: $x_{i+1} - A(\theta) x_i - B(\theta) u_i = -d_{i+1} - D(x_i, u_i) \theta$. -/
theorem sub_systemA_sub_systemB_eq {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ : Fin p → ℝ) (x_i : Fin n → ℝ) (u_i : Fin m → ℝ) (x_next : Fin n → ℝ) :
    x_next - sys.systemA θ *ᵥ x_i - sys.systemB θ *ᵥ u_i =
      -sys.residualVec x_i u_i x_next - sys.regressorD x_i u_i *ᵥ θ := by
  rw [sub_sub, sys.systemA_mulVec_add_systemB_mulVec θ x_i u_i, residualVec_def]
  ext row
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

end UncertainLinearSystem

/-- The non-falsified parameter set
$\Delta_k = \{\theta \in \mathbb{R}^p \mid x_{i+1} - A(\theta) x_i - B(\theta) u_i \in \mathbb{W},
\forall i \in \mathbb{N}_{k-\tau}^{k-1}\}$ (first expression in Equation (7), `eq:SetInclusion`),
indexed over $\mathbb{Z}$ so the window $[k - \tau, k - 1]$ is never truncated when $k < \tau$. -/
def nonFalsifiedSet {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (τ : ℕ) (k : ℤ) : Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
    x (i + 1) - sys.systemA θ *ᵥ x i - sys.systemB θ *ᵥ u i ∈ W}

theorem nonFalsifiedSet_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (τ : ℕ) (k : ℤ) :
    nonFalsifiedSet sys W x u τ k =
      {θ | ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
        x (i + 1) - sys.systemA θ *ᵥ x i - sys.systemB θ *ᵥ u i ∈ W} := by
  rfl

@[simp, grind =]
theorem mem_nonFalsifiedSet_iff {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ)
    (τ : ℕ) (k : ℤ) (θ : Fin p → ℝ) :
    θ ∈ nonFalsifiedSet sys W x u τ k ↔
      ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
        x (i + 1) - sys.systemA θ *ᵥ x i - sys.systemB θ *ᵥ u i ∈ W := by
  rfl

/-- Convenience wrapper for the non-falsified parameter set $\Delta_k$ along $\mathbb{N}$-indexed
trajectories over the window $i \in [k - \tau, k)$. -/
def nonFalsifiedSetNat {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (τ k : ℕ) : Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Ico (k - τ) k,
    x (i + 1) - sys.systemA θ *ᵥ x i - sys.systemB θ *ᵥ u i ∈ W}

theorem nonFalsifiedSetNat_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (τ k : ℕ) :
    nonFalsifiedSetNat sys W x u τ k =
      {θ | ∀ i ∈ Finset.Ico (k - τ) k,
        x (i + 1) - sys.systemA θ *ᵥ x i - sys.systemB θ *ᵥ u i ∈ W} := by
  rfl

/-- When $k \ge \tau$, the $\mathbb{Z}$-indexed `nonFalsifiedSet` on an $\mathbb{N}$-extended
trajectory coincides with `nonFalsifiedSetNat`. -/
theorem nonFalsifiedSet_natExtend_eq {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (W : Set (Fin n → ℝ)) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    {τ k : ℕ} (hτk : τ ≤ k) :
    nonFalsifiedSet sys W (fun t : ℤ ↦ x t.toNat) (fun t : ℤ ↦ u t.toNat) τ (k : ℤ) =
      nonFalsifiedSetNat sys W x u τ k := by
  ext θ
  simp only [nonFalsifiedSet, nonFalsifiedSetNat, Set.mem_ofPred_eq, Finset.mem_Icc,
    Finset.mem_Ico]
  constructor
  · intro h i hi
    have h1 : (k : ℤ) - (τ : ℤ) ≤ (i : ℤ) := by omega
    have h2 : (i : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hi_spec := h (i : ℤ) ⟨h1, h2⟩
    have h_toNat1 : ((i : ℤ) + 1).toNat = i + 1 := by omega
    have h_toNat0 : (i : ℤ).toNat = i := Int.toNat_natCast i
    rwa [h_toNat1, h_toNat0] at hi_spec
  · intro h i hi
    have hi_nonneg : 0 ≤ i := by omega
    have hi_lt : i.toNat < k := by omega
    have hi_ge : k - τ ≤ i.toNat := by omega
    have hi_spec := h i.toNat ⟨hi_ge, hi_lt⟩
    have h_toNat1 : (i + 1).toNat = i.toNat + 1 := by omega
    rwa [h_toNat1]

/-- The polyhedral hyperplane representation of the non-falsified parameter set
$\Delta_k = \{\theta \in \mathbb{R}^p \mid -H_w D_i \theta \le h_w + H_w d_{i+1},
\forall i \in \mathbb{N}_{k-\tau}^{k-1}\}$ (second expression in Equation (7),
`eq:SetInclusion`) when $\mathbb{W} = \{w \mid H_w w \le h_w\}$. -/
def nonFalsifiedPolyhedralSet {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (k : ℤ) : Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
    -(H_w * sys.regressorD (x i) (u i)) *ᵥ θ ≤
      h_w + H_w *ᵥ sys.residualVec (x i) (u i) (x (i + 1))}

theorem nonFalsifiedPolyhedralSet_def {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (k : ℤ) :
    nonFalsifiedPolyhedralSet sys H_w h_w x u τ k =
      {θ | ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
        -(H_w * sys.regressorD (x i) (u i)) *ᵥ θ ≤
          h_w + H_w *ᵥ sys.residualVec (x i) (u i) (x (i + 1))} := by
  rfl

@[simp, grind =]
theorem mem_nonFalsifiedPolyhedralSet_iff {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (k : ℤ) (θ : Fin p → ℝ) :
    θ ∈ nonFalsifiedPolyhedralSet sys H_w h_w x u τ k ↔
      ∀ i ∈ Finset.Icc (k - (τ : ℤ)) (k - 1),
        -(H_w * sys.regressorD (x i) (u i)) *ᵥ θ ≤
          h_w + H_w *ᵥ sys.residualVec (x i) (u i) (x (i + 1)) := by
  rfl

/-- Exact equality of the disturbance-membership definition and the hyperplane-inequality definition
of $\Delta_k$ in Equation (7) (`eq:SetInclusion`) for
$\mathbb{W} = H_w.\mathrm{halfspacePolyhedron}\ h_w$. -/
theorem nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet {n m p n_w : ℕ}
    (sys : UncertainLinearSystem n m p) (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (k : ℤ) :
    nonFalsifiedSet sys (H_w.halfspacePolyhedron h_w) x u τ k =
      nonFalsifiedPolyhedralSet sys H_w h_w x u τ k := by
  ext θ
  simp only [mem_nonFalsifiedSet_iff, mem_nonFalsifiedPolyhedralSet_iff,
    Matrix.mem_halfspacePolyhedron_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [sys.sub_systemA_sub_systemB_eq θ (x i) (u i) (x (i + 1)),
    Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro h row
    have hrow := h row
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hrow ⊢
    linarith
  · intro h row
    have hrow := h row
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hrow ⊢
    linarith

/-- Predicate stating that a sequence of right-hand side vectors
$\{h_{\theta_k}\}_{k \in \mathbb{N}}$ defines a valid set-membership identification sequence
$\{\Theta_k\}_{k \in \mathbb{N}}$ with $\Theta_k = \{\theta \mid H_\theta \theta \le h_{\theta_k}\}$
satisfying $\Theta_0 = \Theta$ and
$\Theta_{k-1} \cap \Delta_k \subseteq \Theta_k \subseteq \Theta_{k-1}$ for all $k \ge 1$
(Equations (7) and (9)). -/
def IsSetMembershipSequence {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ)
    (h_θ_seq : ℕ → Fin n_θ → ℝ) : Prop :=
  h_θ_seq 0 = h_θ₀ ∧
    ∀ k : ℕ,
      H_θ.halfspacePolyhedron (h_θ_seq k) ∩
          nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) ⊆
        H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) ∧
      H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) ⊆
        H_θ.halfspacePolyhedron (h_θ_seq k)

theorem isSetMembershipSequence_def {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ)
    (h_θ_seq : ℕ → Fin n_θ → ℝ) :
    IsSetMembershipSequence sys W H_θ h_θ₀ x u τ h_θ_seq ↔
      h_θ_seq 0 = h_θ₀ ∧
        ∀ k : ℕ,
          H_θ.halfspacePolyhedron (h_θ_seq k) ∩
              nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) ⊆
            H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) ∧
          H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) ⊆
            H_θ.halfspacePolyhedron (h_θ_seq k) := by
  rfl

/-- If the state trajectory $x$ is generated by the true parameter $\theta^*$ with disturbances
$w_i \in \mathbb{W}$, then $\theta^*$ belongs to the non-falsified set $\Delta_k$ at every time step
$k$. -/
theorem true_param_mem_nonFalsifiedSet {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (θ_star : Fin p → ℝ)
    (hdyn : ∀ i : ℤ, ∃ w_i ∈ W, x (i + 1) = sys.step θ_star (x i) (u i) w_i)
    (k : ℤ) :
    θ_star ∈ nonFalsifiedSet sys W x u τ k := by
  intro i _
  rcases hdyn i with ⟨w_i, hw_i, hstep⟩
  have h_eq : x (i + 1) - sys.systemA θ_star *ᵥ x i - sys.systemB θ_star *ᵥ u i = w_i := by
    rw [hstep, UncertainLinearSystem.step_def]
    ext row
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rwa [h_eq]

/-- **Lemma 1** (Section 3.1, citing Lorenzen et al. 2019, Theorem 14(ii)): Under the
set-membership update scheme (Equations (7)–(9)), if the true parameter satisfies
$\theta^* \in \Theta_0 = \Theta$ and the state trajectory satisfies Equation (1) with disturbances
in $\mathbb{W}$, then $\theta^* \in \Theta_k$ for all $k \ge 0$. -/
theorem true_param_mem_setMembership {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ)
    (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_star : Fin p → ℝ)
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hdyn : ∀ i : ℤ, ∃ w_i ∈ W, x (i + 1) = sys.step θ_star (x i) (u i) w_i)
    (hseq : IsSetMembershipSequence sys W H_θ h_θ₀ x u τ h_θ_seq) :
    ∀ k : ℕ, θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k)
  | 0 => by
      rw [hseq.1]
      exact hθ₀
  | k + 1 => by
      have ih := true_param_mem_setMembership sys W H_θ h_θ₀ x u τ h_θ_seq θ_star hθ₀ hdyn hseq k
      have hΔ := true_param_mem_nonFalsifiedSet sys W x u τ θ_star hdyn ((k : ℤ) + 1)
      exact (hseq.2 k).1 ⟨ih, hΔ⟩

/-- Explicit row-wise linear programming update condition for `IsSetMembershipSequence`
(Section 3.1, `main_ESM.tex:161`, citing Lorenzen et al. 2019): each entry $[h_{\theta_{k+1}}]_i$
is the exact least upper bound $\sup \{[H_\theta \theta]_i \mid \theta \in \Theta_k \cap
\Delta_{k+1}\}$. -/
def IsRowwiseSetMembershipLPUpdate {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ k : ℕ)
    (h_next : Fin n_θ → ℝ) : Prop :=
  ∀ i : Fin n_θ,
    IsLUB
      ((fun θ ↦ (H_θ *ᵥ θ) i) ''
        (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)))
      (h_next i)

theorem isRowwiseSetMembershipLPUpdate_def {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ k : ℕ)
    (h_next : Fin n_θ → ℝ) :
    IsRowwiseSetMembershipLPUpdate sys W H_θ h_prev x u τ k h_next ↔
      ∀ i : Fin n_θ,
        IsLUB
          ((fun θ ↦ (H_θ *ᵥ θ) i) ''
            (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)))
          (h_next i) := by
  rfl

/-- Any row-wise LP update satisfies the set-membership inclusions
$\Theta_k \cap \Delta_{k+1} \subseteq \Theta_{k+1} \subseteq \Theta_k$ (Equation (7)) and
$h_{\theta_{k+1}} \le h_{\theta_k}$. -/
theorem rowwiseLPUpdate_subset_of_isRowwise {n m p n_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev h_next : Fin n_θ → ℝ}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {τ k : ℕ}
    (hlp : IsRowwiseSetMembershipLPUpdate sys W H_θ h_prev x u τ k h_next) :
    H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) ⊆
        H_θ.halfspacePolyhedron h_next ∧
      h_next ≤ h_prev ∧
      H_θ.halfspacePolyhedron h_next ⊆ H_θ.halfspacePolyhedron h_prev := by
  have hsub1 :
      H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) ⊆
        H_θ.halfspacePolyhedron h_next := by
    intro θ hθ i
    exact (hlp i).1 ⟨θ, hθ, rfl⟩
  have hle : h_next ≤ h_prev := by
    intro i
    refine (hlp i).2 ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hθ.1 i
  exact ⟨hsub1, hle, halfspacePolyhedron_mono hle⟩

/-- Whenever $\Theta_k \cap \Delta_{k+1}$ is nonempty, the row-wise LP supremum update vector
exists and satisfies `IsRowwiseSetMembershipLPUpdate`. -/
theorem exists_rowwiseSetMembershipLPUpdate {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ k : ℕ)
    (hne : (H_θ.halfspacePolyhedron h_prev ∩
      nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)).Nonempty) :
    ∃ h_next : Fin n_θ → ℝ,
      IsRowwiseSetMembershipLPUpdate sys W H_θ h_prev x u τ k h_next := by
  let h_next : Fin n_θ → ℝ := fun i ↦
    sSup ((fun θ ↦ (H_θ *ᵥ θ) i) ''
      (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)))
  refine ⟨h_next, fun i ↦ ?_⟩
  refine isLUB_csSup (hne.image _) ?_
  exact ⟨h_prev i, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.1 i⟩

/-- Along any true trajectory $\theta^* \in \Theta_0$, iterative row-wise LP updates generate a
well-defined sequence $\{h_{\theta_k}\}_{k \in \mathbb{N}}$ satisfying both
`IsRowwiseSetMembershipLPUpdate` at every step and `IsSetMembershipSequence` (Section 3.1,
`main_ESM.tex:161`). -/
theorem exists_setMembershipSequence_rowwiseLP {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (θ_star : Fin p → ℝ)
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hdyn : ∀ i : ℤ, ∃ w_i ∈ W, x (i + 1) = sys.step θ_star (x i) (u i) w_i) :
    ∃ h_θ_seq : ℕ → Fin n_θ → ℝ,
      (∀ k : ℕ, IsRowwiseSetMembershipLPUpdate sys W H_θ (h_θ_seq k) x u τ k (h_θ_seq (k + 1))) ∧
      IsSetMembershipSequence sys W H_θ h_θ₀ x u τ h_θ_seq := by
  let lpStep : (Fin n_θ → ℝ) → ℕ → (Fin n_θ → ℝ) := fun h_prev k i ↦
    sSup ((fun θ ↦ (H_θ *ᵥ θ) i) ''
      (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)))
  let h_θ_seq : ℕ → Fin n_θ → ℝ := Nat.rec h_θ₀ (fun k prev ↦ lpStep prev k)
  have hmain : ∀ k : ℕ,
      θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        IsRowwiseSetMembershipLPUpdate sys W H_θ (h_θ_seq k) x u τ k (h_θ_seq (k + 1)) := by
    intro k
    induction k with
    | zero =>
        have hne₀ : (H_θ.halfspacePolyhedron (h_θ_seq 0) ∩
            nonFalsifiedSet sys W x u τ 1).Nonempty :=
          ⟨θ_star, hθ₀, true_param_mem_nonFalsifiedSet sys W x u τ θ_star hdyn 1⟩
        refine ⟨hθ₀, fun i ↦ isLUB_csSup (hne₀.image _) ?_⟩
        exact ⟨h_θ_seq 0 i, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.1 i⟩
    | succ k ih =>
        have hsub := rowwiseLPUpdate_subset_of_isRowwise ih.2
        have hΔk : θ_star ∈ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) :=
          true_param_mem_nonFalsifiedSet sys W x u τ θ_star hdyn ((k : ℤ) + 1)
        have hmem_succ : θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) :=
          hsub.1 ⟨ih.1, hΔk⟩
        have hne_succ : (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) ∩
            nonFalsifiedSet sys W x u τ (((k + 1 : ℕ) : ℤ) + 1)).Nonempty :=
          ⟨θ_star, hmem_succ,
            true_param_mem_nonFalsifiedSet sys W x u τ θ_star hdyn (((k + 1 : ℕ) : ℤ) + 1)⟩
        refine ⟨hmem_succ, fun i ↦ isLUB_csSup (hne_succ.image _) ?_⟩
        exact ⟨h_θ_seq (k + 1) i, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.1 i⟩
  refine ⟨h_θ_seq, fun k ↦ (hmain k).2, rfl, fun k ↦ ?_⟩
  have hsub := rowwiseLPUpdate_subset_of_isRowwise (hmain k).2
  exact ⟨hsub.1, hsub.2.2⟩

/-! ### Section 3.1: Euclidean Projection and Projected LMS Estimation (Equation (10)) -/

/-- Canonical Euclidean metric projection $\Pi_S : \mathbb{R}^p \to \mathbb{R}^p$ onto a set
$S \subseteq \mathbb{R}^p$, implemented via `Optimization.metricProj` on
`EuclideanSpace ℝ (Fin p)` (Equation (10), `eq:LMS`). -/
noncomputable def euclideanProj {p : ℕ} (S : Set (Fin p → ℝ)) (θ : Fin p → ℝ) :
    Fin p → ℝ :=
  WithLp.ofLp
    (Optimization.metricProj ((WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) ⁻¹' S)
      (WithLp.toLp 2 θ))

theorem euclideanProj_def {p : ℕ} (S : Set (Fin p → ℝ)) (θ : Fin p → ℝ) :
    euclideanProj S θ =
      WithLp.ofLp
        (Optimization.metricProj ((WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) ⁻¹' S)
          (WithLp.toLp 2 θ)) := by
  rfl

private lemma continuous_withLp_ofLp (p : ℕ) :
    Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin p) → (Fin p → ℝ)) :=
  continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ ↦ ℝ) i

/-- On any nonempty closed convex set $S \subseteq \mathbb{R}^p$, the Euclidean projection
`euclideanProj S θ` belongs to $S$. -/
theorem euclideanProj_mem {p : ℕ} {S : Set (Fin p → ℝ)} (hne : S.Nonempty)
    (hclosed : IsClosed S) (hconv : Convex ℝ S) (θ : Fin p → ℝ) :
    euclideanProj S θ ∈ S := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  let S' : Set (EuclideanSpace ℝ (Fin p)) :=
    (WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) ⁻¹' S
  have hne' : S'.Nonempty := ⟨WithLp.toLp 2 θ₀, hθ₀⟩
  have hclosed' : IsClosed S' := hclosed.preimage (continuous_withLp_ofLp p)
  have hconv' : Convex ℝ S' := fun x hx y hy a b ha hb hab ↦ hconv hx hy ha hb hab
  exact Optimization.metricProj_mem hne' hclosed' hconv' (WithLp.toLp 2 θ)

/-- Every point already in $S$ is fixed by `euclideanProj S`. -/
@[simp]
theorem euclideanProj_eq_self {p : ℕ} {S : Set (Fin p → ℝ)} {θ : Fin p → ℝ} (hθ : θ ∈ S) :
    euclideanProj S θ = θ := by
  have hfix :
      Optimization.metricProj ((WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) ⁻¹' S)
        (WithLp.toLp 2 θ) = WithLp.toLp 2 θ :=
    Optimization.metricProj_eq_self hθ
  rw [euclideanProj_def, hfix]

/-- Non-expansiveness of the Euclidean metric projection toward any point $\theta \in S$:
$\|\Pi_S(\tilde{\theta}) - \theta\|_2 \le \|\tilde{\theta} - \theta\|_2$. -/
theorem euclideanProj_dist_le {p : ℕ} {S : Set (Fin p → ℝ)} (θ_tilde : Fin p → ℝ)
    {θ : Fin p → ℝ} (hθ : θ ∈ S) :
    ‖(WithLp.toLp 2 (euclideanProj S θ_tilde - θ) : EuclideanSpace ℝ (Fin p))‖ ≤
      ‖(WithLp.toLp 2 (θ_tilde - θ) : EuclideanSpace ℝ (Fin p))‖ := by
  let S' : Set (EuclideanSpace ℝ (Fin p)) :=
    (WithLp.ofLp : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) ⁻¹' S
  have hlip := (Optimization.lipschitzWith_one_metricProj S').dist_le_mul
    (WithLp.toLp 2 θ_tilde) (WithLp.toLp 2 θ)
  have hfix : Optimization.metricProj S' (WithLp.toLp 2 θ) = WithLp.toLp 2 θ :=
    Optimization.metricProj_eq_self hθ
  rw [hfix, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
  simpa [euclideanProj_def, S'] using hlip

/-- Coordinate dot-product form of Euclidean projection non-expansiveness:
$\sum_i (\Pi_S(\tilde{\theta})_i - \theta_i)^2 \le \sum_i (\tilde{\theta}_i - \theta_i)^2$
whenever $\theta \in S$. -/
theorem euclideanProj_dotProduct_le {p : ℕ} {S : Set (Fin p → ℝ)} (θ_tilde : Fin p → ℝ)
    {θ : Fin p → ℝ} (hθ : θ ∈ S) :
    dotProduct (euclideanProj S θ_tilde - θ) (euclideanProj S θ_tilde - θ) ≤
      dotProduct (θ_tilde - θ) (θ_tilde - θ) := by
  have hnorm := euclideanProj_dist_le θ_tilde hθ
  have hsq :
      ‖(WithLp.toLp 2 (euclideanProj S θ_tilde - θ) : EuclideanSpace ℝ (Fin p))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (θ_tilde - θ) : EuclideanSpace ℝ (Fin p))‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq

/-- Unprojected least-mean-squares (LMS) parameter update
$\tilde{\theta}_{k+1} = \bar{\theta}_k + \mu D(x_k, u_k)^\top
(x_{k+1} - A(\bar{\theta}_k) x_k - B(\bar{\theta}_k) u_k)$
(first line of Equation (10), `eq:LMS`). -/
def lmsUnprojected {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    (θ_bar : Fin p → ℝ) (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    Fin p → ℝ :=
  θ_bar + μ • (sys.regressorD x_k u_k).transpose *ᵥ
    (x_next - sys.systemA θ_bar *ᵥ x_k - sys.systemB θ_bar *ᵥ u_k)

theorem lmsUnprojected_def {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    (θ_bar : Fin p → ℝ) (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    lmsUnprojected sys μ θ_bar x_k u_k x_next =
      θ_bar + μ • (sys.regressorD x_k u_k).transpose *ᵥ
        (x_next - sys.systemA θ_bar *ᵥ x_k - sys.systemB θ_bar *ᵥ u_k) := by
  rfl

/-- Projected LMS point estimate update $\bar{\theta}_{k+1} = \Pi_S(\tilde{\theta}_{k+1})$
using canonical Euclidean projection onto $S \subseteq \mathbb{R}^p$ (second line of
Equation (10), `eq:LMS`). -/
noncomputable def lmsUpdate {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    (S : Set (Fin p → ℝ)) (θ_bar : Fin p → ℝ)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) : Fin p → ℝ :=
  euclideanProj S (lmsUnprojected sys μ θ_bar x_k u_k x_next)

theorem lmsUpdate_def {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    (S : Set (Fin p → ℝ)) (θ_bar : Fin p → ℝ)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    lmsUpdate sys μ S θ_bar x_k u_k x_next =
      euclideanProj S (lmsUnprojected sys μ θ_bar x_k u_k x_next) := by
  rfl

/-- Under nonempty closed convex $S$, the projected LMS update belongs to $S$. -/
theorem lmsUpdate_mem {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    {S : Set (Fin p → ℝ)} (hne : S.Nonempty) (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (θ_bar : Fin p → ℝ) (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    lmsUpdate sys μ S θ_bar x_k u_k x_next ∈ S :=
  euclideanProj_mem hne hclosed hconv _

/-- Specialization of `lmsUpdate_mem` to any nonempty polyhedral parameter set
$\Theta_k = H_\theta.\mathrm{halfspacePolyhedron}\ h_{\theta_k}$. -/
theorem lmsUpdate_mem_halfspacePolyhedron {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (μ : ℝ)
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ : Fin n_θ → ℝ}
    (hne : (H_θ.halfspacePolyhedron h_θ).Nonempty)
    (θ_bar : Fin p → ℝ) (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) :
    lmsUpdate sys μ (H_θ.halfspacePolyhedron h_θ) θ_bar x_k u_k x_next ∈
      H_θ.halfspacePolyhedron h_θ :=
  lmsUpdate_mem sys μ hne (H_θ.isClosed_halfspacePolyhedron h_θ)
    (H_θ.convex_halfspacePolyhedron h_θ) θ_bar x_k u_k x_next

/-- The projected LMS estimate is at least as close to any $\theta \in S$ in Euclidean norm as the
unprojected LMS step. -/
theorem lmsUpdate_dist_le {n m p : ℕ} (sys : UncertainLinearSystem n m p) (μ : ℝ)
    {S : Set (Fin p → ℝ)} (θ_bar : Fin p → ℝ)
    (x_k : Fin n → ℝ) (u_k : Fin m → ℝ) (x_next : Fin n → ℝ) {θ : Fin p → ℝ} (hθ : θ ∈ S) :
    ‖WithLp.toLp 2 (lmsUpdate sys μ S θ_bar x_k u_k x_next - θ)‖ ≤
      ‖WithLp.toLp 2 (lmsUnprojected sys μ θ_bar x_k u_k x_next - θ)‖ :=
  euclideanProj_dist_le _ hθ

/-! ### Section 3.2 & Section 3.4: Control Policies, Assumptions 1–2, Setpoint Subspace -/

/-- Affine feedback control parameterization $u_{l|k}(x) = K(x - r_{k+l}) + v_{l|k}$ (Equation (11),
`eq:InputParameterization`, and terminal form Equation (22), `eq:TerminalControlLaw`). -/
def tubeControlLaw {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  K *ᵥ (x - r_l) + v_l

theorem tubeControlLaw_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (x : Fin n → ℝ) :
    tubeControlLaw K r_l v_l x = K *ᵥ (x - r_l) + v_l := by
  rfl

@[simp, grind =]
theorem tubeControlLaw_apply {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    tubeControlLaw K r_l v_l x i = (K *ᵥ (x - r_l)) i + v_l i := by
  rfl

@[simp]
theorem tubeControlLaw_self {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) :
    tubeControlLaw K r_l v_l r_l = v_l := by
  simp [tubeControlLaw]

namespace UncertainLinearSystem

/-- The closed-loop state transition matrix $A_{\mathrm{cl}}(\theta) = A(\theta) + B(\theta) K$
under feedback gain $K$ (Assumption 1, `As:Feedback`). -/
def closedLoopA {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sys.systemA θ + sys.systemB θ * K

theorem closedLoopA_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) :
    sys.closedLoopA K θ = sys.systemA θ + sys.systemB θ * K := by
  rfl

/-- Matrix-vector action of the closed-loop state matrix:
$A_{\mathrm{cl}}(\theta) x = A(\theta) x + B(\theta) (K x)$. -/
theorem closedLoopA_mulVec {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) (x : Fin n → ℝ) :
    sys.closedLoopA K θ *ᵥ x = sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ (K *ᵥ x) := by
  rw [closedLoopA, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- One-step state evolution under the affine tube control law
$u(x) = K(x - r_l) + v_l$ decomposes into closed-loop state action and affine feedforward offset:
$A(\theta) x + B(\theta) u(x) + w = A_{\mathrm{cl}}(\theta) x + B(\theta)(v_l - K r_l) + w$. -/
theorem step_tubeControlLaw {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ)
    (r_l : Fin n → ℝ) (v_l : Fin m → ℝ) (x : Fin n → ℝ) (w : Fin n → ℝ) :
    sys.step θ x (tubeControlLaw K r_l v_l x) w =
      sys.closedLoopA K θ *ᵥ x + sys.systemB θ *ᵥ (v_l - K *ᵥ r_l) + w := by
  ext i
  simp only [step_def, tubeControlLaw, closedLoopA_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Pi.add_apply, Pi.sub_apply]
  ring

end UncertainLinearSystem

/-- **Assumption 1** (`As:Feedback`, Section 3.2): The feedback gain $K$ asymptotically stabilizes
$A_{\mathrm{cl}}(\theta) = A(\theta) + B(\theta) K$ for all $\theta \in \Theta$, i.e., for every
$\theta \in \Theta$ and initial state $x \in \mathbb{R}^n$,
$A_{\mathrm{cl}}(\theta)^t x \to 0$ as $t \to \infty$. -/
def IsAsymptoticallyStabilizingGain {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (Θ : Set (Fin p → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ x : Fin n → ℝ,
    Filter.Tendsto (fun t : ℕ ↦ (sys.closedLoopA K θ ^ t) *ᵥ x) Filter.atTop (nhds 0)

theorem isAsymptoticallyStabilizingGain_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (Θ : Set (Fin p → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsAsymptoticallyStabilizingGain sys Θ K ↔
      ∀ θ ∈ Θ, ∀ x : Fin n → ℝ,
        Filter.Tendsto (fun t : ℕ ↦ (sys.closedLoopA K θ ^ t) *ᵥ x) Filter.atTop (nhds 0) := by
  rfl

/-- **Assumption 1** holds for $K$ on $\Theta$ if and only if $A_{\mathrm{cl}}(\theta)$ is
Schur stable (`Matrix.IsSchurStable`) for every $\theta \in \Theta$. -/
theorem isAsymptoticallyStabilizingGain_iff_forall_isSchurStable {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (Θ : Set (Fin p → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsAsymptoticallyStabilizingGain sys Θ K ↔
      ∀ θ ∈ Θ, (sys.closedLoopA K θ).IsSchurStable := by
  constructor
  · intro h θ hθ
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have heq : (fun t : ℕ ↦ (sys.closedLoopA K θ ^ t) i j) =
        fun t : ℕ ↦ ((sys.closedLoopA K θ ^ t) *ᵥ Pi.single j 1) i := by
      ext t
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq]
    exact (tendsto_pi_nhds.mp (h θ hθ (Pi.single j 1)) i)
  · intro h θ hθ x
    have hschur := Matrix.isSchurStable_iff.mp (h θ hθ)
    rw [tendsto_pi_nhds]
    intro i
    have hterm : ∀ j : Fin n, Filter.Tendsto
        (fun t : ℕ ↦ (sys.closedLoopA K θ ^ t) i j * x j)
        Filter.atTop (nhds 0) := fun j ↦ by
      simpa using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hschur i) j).mul_const (x j)
    have hsum : ∀ s : Finset (Fin n), Filter.Tendsto
        (fun t : ℕ ↦ ∑ j ∈ s, (sys.closedLoopA K θ ^ t) i j * x j)
        Filter.atTop (nhds 0) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simpa [Finset.sum_insert ha] using (hterm a).add ih
    simpa [Matrix.mulVec, dotProduct] using hsum Finset.univ

/-- **Assumption 2** (`As:Hx`, Section 3.4, Equation (26)): The predefined state-tube matrix $H_x$
is contractive with factor $\lambda_c \in [0, 1)$ on the base polytope
$\{x \mid H_x x \le \mathbf{1}\}$ across all $\theta \in \Theta$, i.e.,
$H_x (A(\theta) x + B(\theta) K x) \le \lambda_c \mathbf{1}$ whenever $H_x x \le \mathbf{1}$. -/
def IsContractiveTubeMatrix {n m p n_x : ℕ}
    (sys : UncertainLinearSystem n m p) (Θ : Set (Fin p → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (lam_c : ℝ) : Prop :=
  0 ≤ lam_c ∧ lam_c < 1 ∧
    ∀ θ ∈ Θ, ∀ x : Fin n → ℝ,
      H_x *ᵥ x ≤ onesVec n_x →
        H_x *ᵥ (sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ (K *ᵥ x)) ≤ lam_c • onesVec n_x

theorem isContractiveTubeMatrix_def {n m p n_x : ℕ}
    (sys : UncertainLinearSystem n m p) (Θ : Set (Fin p → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (lam_c : ℝ) :
    IsContractiveTubeMatrix sys Θ K H_x lam_c ↔
      0 ≤ lam_c ∧ lam_c < 1 ∧
        ∀ θ ∈ Θ, ∀ x : Fin n → ℝ,
          H_x *ᵥ x ≤ onesVec n_x →
            H_x *ᵥ (sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ (K *ᵥ x)) ≤ lam_c • onesVec n_x := by
  rfl

/-- Single-step positive scaling consequence of Assumption 2: if $H_x x \le \alpha \mathbf{1}$ with
$\alpha > 0$, then $H_x (A_{\mathrm{cl}}(\theta) x) \le (\lambda_c \alpha) \mathbf{1}$. -/
theorem contractive_closedLoopA_mulVec_of_pos {n m p n_x : ℕ}
    {sys : UncertainLinearSystem n m p} {Θ : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ} {lam_c : ℝ}
    (hH : IsContractiveTubeMatrix sys Θ K H_x lam_c)
    {θ : Fin p → ℝ} (hθ : θ ∈ Θ) {x : Fin n → ℝ} {α : ℝ} (hα : 0 < α)
    (hx : H_x *ᵥ x ≤ α • onesVec n_x) :
    H_x *ᵥ (sys.closedLoopA K θ *ᵥ x) ≤ (lam_c * α) • onesVec n_x := by
  have h_scaled : H_x *ᵥ (α⁻¹ • x) ≤ onesVec n_x := by
    intro i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply]
    have hxi : (H_x *ᵥ x) i ≤ α := by
      simpa [Pi.smul_apply, smul_eq_mul, onesVec_apply] using hx i
    exact (inv_mul_le_iff₀ hα).mpr (by linarith)
  have h_step := hH.2.2 θ hθ (α⁻¹ • x) h_scaled
  rw [← sys.closedLoopA_mulVec K θ (α⁻¹ • x), Matrix.mulVec_smul, Matrix.mulVec_smul] at h_step
  intro i
  have hi := h_step i
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hi ⊢
  have hα_inv_ne : α ≠ 0 := ne_of_gt hα
  have h_eq : (H_x *ᵥ (sys.closedLoopA K θ *ᵥ x)) i =
      α * (α⁻¹ * (H_x *ᵥ (sys.closedLoopA K θ *ᵥ x)) i) := by
    rw [← mul_assoc, mul_inv_cancel₀ hα_inv_ne, one_mul]
  rw [h_eq]
  nlinarith

/-- Single-step nonnegative scaling consequence of Assumption 2: if $H_x x \le \alpha \mathbf{1}$
with $\alpha \ge 0$, then $H_x (A_{\mathrm{cl}}(\theta) x) \le (\lambda_c \alpha) \mathbf{1}$. -/
theorem contractive_closedLoopA_mulVec {n m p n_x : ℕ}
    {sys : UncertainLinearSystem n m p} {Θ : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ} {lam_c : ℝ}
    (hH : IsContractiveTubeMatrix sys Θ K H_x lam_c)
    {θ : Fin p → ℝ} (hθ : θ ∈ Θ) {x : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hx : H_x *ᵥ x ≤ α • onesVec n_x) :
    H_x *ᵥ (sys.closedLoopA K θ *ᵥ x) ≤ (lam_c * α) • onesVec n_x := by
  rcases lt_or_eq_of_le hα with hα_pos | rfl
  · exact contractive_closedLoopA_mulVec_of_pos hH hθ hα_pos hx
  · intro i
    simp only [mul_zero, zero_smul, Pi.zero_apply]
    by_contra h_not_le
    push Not at h_not_le
    set v := (H_x *ᵥ (sys.closedLoopA K θ *ᵥ x)) i
    have hv_pos : 0 < v := h_not_le
    have hx_le : H_x *ᵥ x ≤ v • onesVec n_x := by
      intro j
      have hxj : (H_x *ᵥ x) j ≤ 0 := by
        simpa using hx j
      simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
      linarith
    have h_step := contractive_closedLoopA_mulVec_of_pos hH hθ hv_pos hx_le i
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at h_step
    have hlam_lt : lam_c < 1 := hH.2.1
    nlinarith

/-- Multi-step scaling consequence of Assumption 2: if $H_x x \le \alpha \mathbf{1}$ with
$\alpha \ge 0$, then for every $t \in \mathbb{N}$ and $\theta \in \Theta$,
$H_x (A_{\mathrm{cl}}(\theta)^t x) \le (\lambda_c^t \alpha) \mathbf{1}$. -/
theorem contractive_closedLoopA_pow_mulVec {n m p n_x : ℕ}
    {sys : UncertainLinearSystem n m p} {Θ : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ} {lam_c : ℝ}
    (hH : IsContractiveTubeMatrix sys Θ K H_x lam_c)
    {θ : Fin p → ℝ} (hθ : θ ∈ Θ) {x : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hx : H_x *ᵥ x ≤ α • onesVec n_x) (t : ℕ) :
    H_x *ᵥ ((sys.closedLoopA K θ ^ t) *ᵥ x) ≤ (lam_c ^ t * α) • onesVec n_x := by
  induction t with
  | zero =>
      simpa [pow_zero, one_mul, Matrix.one_mulVec] using hx
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hα_t : 0 ≤ lam_c ^ t * α := mul_nonneg (pow_nonneg hH.1 t) hα
      have h_next := contractive_closedLoopA_mulVec hH hθ hα_t ih
      have h_pow : lam_c * (lam_c ^ t * α) = lam_c ^ (t + 1) * α := by
        rw [pow_succ', mul_assoc]
      rwa [h_pow] at h_next

/-- The setpoint subspace condition (Equation (12), `eq:SetpointSubspace`): at time step $k$,
given current parameter estimate $\bar{\theta}_k$ and reference trajectory $r$, the estimated input
setpoints $\{\bar{u}_{l|k}\}_{l=0}^N$ satisfy
$A(\bar{\theta}_k) r_{k+l} + B(\bar{\theta}_k) \bar{u}_{l|k} = r_{k+l+1}$ for all
$l \in \mathbb{N}_0^{N-1}$ and the equilibrium terminal condition
$A(\bar{\theta}_k) r_{k+N} + B(\bar{\theta}_k) \bar{u}_{N|k} = r_{k+N}$. -/
def SatisfiesSetpointSubspace {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_bar : Fin p → ℝ)
    (N k : ℕ) (r : ℕ → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ) : Prop :=
  (∀ l : Fin N,
    sys.systemA θ_bar *ᵥ r (k + l.val) +
      sys.systemB θ_bar *ᵥ u_bar (Fin.castSucc l) = r (k + l.val + 1)) ∧
  sys.systemA θ_bar *ᵥ r (k + N) +
    sys.systemB θ_bar *ᵥ u_bar (Fin.last N) = r (k + N)

theorem satisfiesSetpointSubspace_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_bar : Fin p → ℝ)
    (N k : ℕ) (r : ℕ → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ) :
    SatisfiesSetpointSubspace sys θ_bar N k r u_bar ↔
      (∀ l : Fin N,
        sys.systemA θ_bar *ᵥ r (k + l.val) +
          sys.systemB θ_bar *ᵥ u_bar (Fin.castSucc l) = r (k + l.val + 1)) ∧
      sys.systemA θ_bar *ᵥ r (k + N) +
        sys.systemB θ_bar *ᵥ u_bar (Fin.last N) = r (k + N) := by
  rfl

/-- If $B(\bar{\theta}_k)$ admits a right inverse $B_{\mathrm{right}}$ (full row rank condition
cited in Section 3.2 from Parsi et al. 2022, Assumption 2), then there exists a feasible input
setpoint sequence $\{\bar{u}_{l|k}\}_{l=0}^N$ satisfying Equation (12) (`eq:SetpointSubspace`). -/
theorem exists_setpointSubspace_of_rightInverse {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_bar : Fin p → ℝ)
    (N k : ℕ) (r : ℕ → Fin n → ℝ)
    {B_right : Matrix (Fin m) (Fin n) ℝ}
    (hB : sys.systemB θ_bar * B_right = 1) :
    ∃ u_bar : Fin (N + 1) → Fin m → ℝ,
      SatisfiesSetpointSubspace sys θ_bar N k r u_bar := by
  refine ⟨fun l ↦
    if l.val < N then
      B_right *ᵥ (r (k + l.val + 1) - sys.systemA θ_bar *ᵥ r (k + l.val))
    else
      B_right *ᵥ (r (k + N) - sys.systemA θ_bar *ᵥ r (k + N)), ?_⟩
  constructor
  · intro l
    have hl : l.val < N := l.isLt
    simp only [Fin.val_castSucc, hl, ↓reduceIte]
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, add_sub_cancel]
  · have hN : ¬ (Fin.last N).val < N := by
      rw [Fin.val_last]
      exact lt_irrefl N
    simp only [hN, ↓reduceIte]
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, add_sub_cancel]

/-! ### Sections 3.3, 3.4 & 4.2: Abstract State Tube, Terminal Set, and Predicted Tube Specs -/

/-- Specification of a robust state tube (RST) $\{\mathbb{X}_{l|k}\}_{l=0}^N$ at time step $k$
under the affine feedback control policy $u_{l|k}(x) = K(x - r_{k+l}) + v_{l|k}$
(Section 3.3, Equations (6) and (13), `eq:Constraints`, `eq:SetDynamics`). -/
def IsRobustStateTube {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (W : Set (Fin n → ℝ)) (Θ_k : Set (Fin p → ℝ)) (K : Matrix (Fin m) (Fin n) ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (X : Fin (N + 1) → Set (Fin n → ℝ)) : Prop :=
  x_k ∈ X 0 ∧
    (∀ l : Fin N, ∀ x ∈ X l.castSucc,
      (x, tubeControlLaw K (r (k + l.val)) (v l) x) ∈ Z.carrier) ∧
    (∀ l : Fin N, ∀ x ∈ X l.castSucc, ∀ θ ∈ Θ_k, ∀ w ∈ W,
      sys.step θ x (tubeControlLaw K (r (k + l.val)) (v l) x) w ∈ X l.succ)

theorem isRobustStateTube_def {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (W : Set (Fin n → ℝ)) (Θ_k : Set (Fin p → ℝ)) (K : Matrix (Fin m) (Fin n) ℝ)
    (N k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (X : Fin (N + 1) → Set (Fin n → ℝ)) :
    IsRobustStateTube sys Z W Θ_k K N k x_k r v X ↔
      x_k ∈ X 0 ∧
        (∀ l : Fin N, ∀ x ∈ X l.castSucc,
          (x, tubeControlLaw K (r (k + l.val)) (v l) x) ∈ Z.carrier) ∧
        (∀ l : Fin N, ∀ x ∈ X l.castSucc, ∀ θ ∈ Θ_k, ∀ w ∈ W,
          sys.step θ x (tubeControlLaw K (r (k + l.val)) (v l) x) w ∈ X l.succ) := by
  rfl

/-- Monotonicity of `IsRobustStateTube` with respect to shrinking the parameter uncertainty set:
if $\{\mathbb{X}_{l|k}\}_{l=0}^N$ is a robust state tube for $\Theta_k$ and
$\Theta_k' \subseteq \Theta_k$, then it is also a robust state tube for $\Theta_k'$. -/
theorem IsRobustStateTube.mono_theta {n m p n_c : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k Θ_k' : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {N k : ℕ} {x_k : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {v : Fin N → Fin m → ℝ} {X : Fin (N + 1) → Set (Fin n → ℝ)}
    (hRST : IsRobustStateTube sys Z W Θ_k K N k x_k r v X) (hsub : Θ_k' ⊆ Θ_k) :
    IsRobustStateTube sys Z W Θ_k' K N k x_k r v X :=
  ⟨hRST.1, hRST.2.1, fun l x hx θ hθ w hw ↦ hRST.2.2 l x hx θ (hsub hθ) w hw⟩

/-- Any multi-step state sequence $\{x_l\}_{l=0}^N$ starting at $x_0 = x_k$ and evolving under the
closed-loop tube policy $u_{l|k}(x_l) = K(x_l - r_{k+l}) + v_{l|k}$ with true parameter
$\theta^* \in \Theta_k$ and disturbances $w_l \in \mathbb{W}$ remains inside the robust state tube
($x_l \in \mathbb{X}_{l|k}$ for all $l \in \mathbb{N}_0^N$) and satisfies the joint state-input
constraints ($(x_l, u_{l|k}(x_l)) \in \mathbb{Z}$ for all $l \in \mathbb{N}_0^{N-1}$). -/
theorem trajectory_mem_of_isRobustStateTube {n m p n_c : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k : Set (Fin p → ℝ)} {K : Matrix (Fin m) (Fin n) ℝ}
    {N k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {v : Fin N → Fin m → ℝ}
    {X : Fin (N + 1) → Set (Fin n → ℝ)}
    (hRST : IsRobustStateTube sys Z W Θ_k K N k x_k r v X)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ Θ_k)
    {w : Fin N → Fin n → ℝ} (hw : ∀ l : Fin N, w l ∈ W)
    {x_seq : Fin (N + 1) → Fin n → ℝ} (hx₀ : x_seq 0 = x_k)
    (hstep : ∀ l : Fin N,
      x_seq l.succ =
        sys.step θ_star (x_seq l.castSucc)
          (tubeControlLaw K (r (k + l.val)) (v l) (x_seq l.castSucc)) (w l)) :
    (∀ l : Fin (N + 1), x_seq l ∈ X l) ∧
      (∀ l : Fin N,
        (x_seq l.castSucc,
          tubeControlLaw K (r (k + l.val)) (v l) (x_seq l.castSucc)) ∈ Z.carrier) := by
  have hmem : ∀ l : Fin (N + 1), x_seq l ∈ X l := fun l ↦ by
    induction l using Fin.induction with
    | zero => rw [hx₀]; exact hRST.1
    | succ l ih => rw [hstep l]; exact hRST.2.2 l (x_seq l.castSucc) ih θ_star hθ (w l) (hw l)
  exact ⟨hmem, fun l ↦ hRST.2.1 l (x_seq l.castSucc) (hmem l.castSucc)⟩

/-- Specification of a robust terminal invariant set $\mathbb{X}_{N|k}$ under the terminal control
law $u_{N|k}(x) = K(x - \tilde{x}_{N|k}) + v_{N|k}$ (Section 3.4, Equations (22)–(23),
`eq:TerminalControlLaw`, `eq:TerminalCondition`). -/
def IsTerminalInvariantSet {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (W : Set (Fin n → ℝ)) (Θ_k : Set (Fin p → ℝ)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde : Fin n → ℝ) (v_N : Fin m → ℝ) (X_N : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ X_N, ∀ θ ∈ Θ_k, ∀ w ∈ W,
    sys.step θ x (tubeControlLaw K x_tilde v_N x) w ∈ X_N) ∧
  (∀ x ∈ X_N, (x, tubeControlLaw K x_tilde v_N x) ∈ Z.carrier)

theorem isTerminalInvariantSet_def {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (W : Set (Fin n → ℝ)) (Θ_k : Set (Fin p → ℝ)) (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde : Fin n → ℝ) (v_N : Fin m → ℝ) (X_N : Set (Fin n → ℝ)) :
    IsTerminalInvariantSet sys Z W Θ_k K x_tilde v_N X_N ↔
      (∀ x ∈ X_N, ∀ θ ∈ Θ_k, ∀ w ∈ W,
        sys.step θ x (tubeControlLaw K x_tilde v_N x) w ∈ X_N) ∧
      (∀ x ∈ X_N, (x, tubeControlLaw K x_tilde v_N x) ∈ Z.carrier) := by
  rfl

/-- Monotonicity of `IsTerminalInvariantSet` with respect to shrinking the parameter uncertainty
set $\Theta_k' \subseteq \Theta_k$. -/
theorem IsTerminalInvariantSet.mono_theta {n m p n_c : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k Θ_k' : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {x_tilde : Fin n → ℝ} {v_N : Fin m → ℝ}
    {X_N : Set (Fin n → ℝ)}
    (hTerm : IsTerminalInvariantSet sys Z W Θ_k K x_tilde v_N X_N) (hsub : Θ_k' ⊆ Θ_k) :
    IsTerminalInvariantSet sys Z W Θ_k' K x_tilde v_N X_N :=
  ⟨fun x hx θ hθ w hw ↦ hTerm.1 x hx θ (hsub hθ) w hw, hTerm.2⟩

/-- Specification of a predicted state tube (PST) $\{\hat{\mathbb{X}}_{l|k}\}_{l=0}^N$ associated
with a sequence of predicted parameter uncertainty sets $\{\hat{\Theta}_{l|k}\}_{l=0}^{N-1}$ under
the affine tube control policy $u_{l|k}(x) = K(x - r_{k+l}) + v_{l|k}$ (Section 4.2, Equation (32),
`eq:PST_dynamics`). -/
def IsPredictedStateTube {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (N k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (Θ_hat : Fin N → Set (Fin p → ℝ))
    (X_hat : Fin (N + 1) → Set (Fin n → ℝ)) : Prop :=
  x_k ∈ X_hat 0 ∧
    ∀ l : Fin N, ∀ x ∈ X_hat l.castSucc, ∀ θ ∈ Θ_hat l, ∀ w ∈ W,
      sys.step θ x (tubeControlLaw K (r (k + l.val)) (v l) x) w ∈ X_hat l.succ

theorem isPredictedStateTube_def {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (N k : ℕ) (x_k : Fin n → ℝ)
    (r : ℕ → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (Θ_hat : Fin N → Set (Fin p → ℝ))
    (X_hat : Fin (N + 1) → Set (Fin n → ℝ)) :
    IsPredictedStateTube sys W K N k x_k r v Θ_hat X_hat ↔
      x_k ∈ X_hat 0 ∧
        ∀ l : Fin N, ∀ x ∈ X_hat l.castSucc, ∀ θ ∈ Θ_hat l, ∀ w ∈ W,
          sys.step θ x (tubeControlLaw K (r (k + l.val)) (v l) x) w ∈ X_hat l.succ := by
  rfl

/-- Whenever the predicted parameter sets satisfy $\hat{\Theta}_{l|k} \subseteq \Theta_k$ for all
$l \in \mathbb{N}_0^{N-1}$ (Section 4.2, `main_ESM.tex:397`), any robust state tube
$\{\mathbb{X}_{l|k}\}_{l=0}^N$ for $\Theta_k$ also satisfies the predicted state tube dynamics
(Equation (32)) for $\{\hat{\Theta}_{l|k}\}_{l=0}^{N-1}$. -/
theorem IsRobustStateTube.to_isPredictedStateTube {n m p n_c : ℕ}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {W : Set (Fin n → ℝ)} {Θ_k : Set (Fin p → ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {N k : ℕ} {x_k : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {v : Fin N → Fin m → ℝ}
    {X : Fin (N + 1) → Set (Fin n → ℝ)}
    (hRST : IsRobustStateTube sys Z W Θ_k K N k x_k r v X)
    {Θ_hat : Fin N → Set (Fin p → ℝ)} (hsub : ∀ l : Fin N, Θ_hat l ⊆ Θ_k) :
    IsPredictedStateTube sys W K N k x_k r v Θ_hat X :=
  ⟨hRST.1, fun l x hx θ hθ w hw ↦ hRST.2.2 l x hx θ (hsub l hθ) w hw⟩

end Papers.arxiv_2211_16300
