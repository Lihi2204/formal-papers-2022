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

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Uncertain Linear System, and Tracking Objective

This module formalizes Section 1.1 (Notation) and Section 2 (Problem formulation, Equations
(1)–(6)) of Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
*"Dual adaptive MPC using an exact set-membership reformulation"* (`arXiv:2211.16300v1`),
using `Matrix.halfspacePolyhedron` from `PaperLib.Optimization.IntegerProgramming.Basic` for
polyhedral parameter and disturbance sets.

## Main declarations

* `Papers.arxiv_2211_16300.onesVec`, `Papers.arxiv_2211_16300.matrixRow`,
  `Papers.arxiv_2211_16300.vecInfNorm`: Section 1.1 notation and the $\ell_\infty$ norm on
  $\mathbb{R}^d$.
* `Papers.arxiv_2211_16300.halfspacePolyhedron_mono`: monotonicity of
  `Matrix.halfspacePolyhedron` with respect to right-hand side vectors.
* `Papers.arxiv_2211_16300.UncertainLinearSystem`: structured affine-in-parameters discrete-time
  uncertain linear system $x_{t+1} = A(\theta) x_t + B(\theta) u_t + w_t$ (Equations (1)–(2)).
* `Papers.arxiv_2211_16300.StateInputConstraints`,
  `Papers.arxiv_2211_16300.isClosed_stateInputConstraints`,
  `Papers.arxiv_2211_16300.isCompact_stateInputConstraints_iff_isBounded`: joint polyhedral
  state-input constraint set $\mathbb{Z} = \{(x, u) \mid F x + G u \le \mathbf{1}\}$
  (Equation (6)), its closedness, convexity, and compactness characterization.
* `Papers.arxiv_2211_16300.IsValidCostWeights`,
  `Papers.arxiv_2211_16300.trackingStageCost`,
  `Papers.arxiv_2211_16300.trackingHorizonCost`,
  `Papers.arxiv_2211_16300.worstCaseTrackingCost`,
  `Papers.arxiv_2211_16300.optimalWorstCaseTrackingCost`,
  `Papers.arxiv_2211_16300.bddAbove_worstCaseTrackingCost`: reference-tracking stage,
  finite-horizon, worst-case disturbance, and optimal min-max tracking objectives (Equation (5)).

## Source correspondence

* Section 1.1 (Notation): `onesVec`, `matrixRow`, `vecInfNorm`.
* Section 2, `eq:Dynamics` (Equation (1)) & `eq:Parameterization` (Equation (2)):
  `UncertainLinearSystem`, `UncertainLinearSystem.systemA`, `UncertainLinearSystem.systemB`,
  `UncertainLinearSystem.step`, `UncertainLinearSystem.trajectory`.
* Section 2, `eq:ParameterBounds` (Equation (3)) & `eq:DisturbanceBounds` (Equation (4)):
  `Matrix.halfspacePolyhedron` and `halfspacePolyhedron_mono`.
* Section 2, `eq:Cost_to_min` (Equation (5)): `IsValidCostWeights`, `trackingStageCost`,
  `trackingHorizonCost`, `worstCaseTrackingCost`, `optimalWorstCaseTrackingCost`,
  `bddAbove_worstCaseTrackingCost`, `bddBelow_worstCaseTrackingCost`.
* Section 2, `eq:Constraints` (Equation (6)): `StateInputConstraints`,
  `StateInputConstraints.carrier`, `isClosed_stateInputConstraints`,
  `convex_stateInputConstraints`, `isCompact_stateInputConstraints_iff_isBounded`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Helper Order and Polyhedron Lemmas -/

/-- Matrix-vector multiplication by an entrywise nonnegative matrix is monotone. -/
theorem mulVec_mono_of_nonneg {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin c → ℝ} (huv : u ≤ v) :
    M *ᵥ u ≤ M *ᵥ v := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

/-- Dot product with a coordinatewise nonnegative left vector is monotone in the right vector. -/
theorem dotProduct_mono_right_of_nonneg {c : ℕ} {w u v : Fin c → ℝ}
    (hw : ∀ j, 0 ≤ w j) (huv : u ≤ v) :
    dotProduct w u ≤ dotProduct w v := by
  simp only [dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hw j)

/-- Monotonicity of `Matrix.halfspacePolyhedron` with respect to the right-hand side vector $h$:
if $h_1 \le h_2$, then $\{x \mid H x \le h_1\} \subseteq \{x \mid H x \le h_2\}$. -/
theorem halfspacePolyhedron_mono {d r : ℕ} {H : Matrix (Fin r) (Fin d) ℝ}
    {h₁ h₂ : Fin r → ℝ} (hle : h₁ ≤ h₂) :
    H.halfspacePolyhedron h₁ ⊆ H.halfspacePolyhedron h₂ :=
  fun _ hx i ↦ le_trans (hx i) (hle i)

/-! ### Section 1.1: Notation and $\ell_\infty$ Vector Norm -/

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^d$ (Section 1.1). -/
def onesVec (d : ℕ) : Fin d → ℝ := fun _ ↦ 1

theorem onesVec_def (d : ℕ) : onesVec d = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := by rfl

/-- The $i$-th row $[M]_i$ of a real matrix $M \in \mathbb{R}^{r \times c}$, represented as a vector
in $\mathbb{R}^c$ (Section 1.1). -/
def matrixRow {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) : Fin c → ℝ := M i

theorem matrixRow_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) :
    matrixRow M i = M i := by rfl

@[simp, grind =]
theorem matrixRow_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    matrixRow M i j = M i j := by rfl

/-- The $i$-th entry of the matrix-vector product $M x$ equals the dot product of the $i$-th row
$[M]_i$ with $x$. -/
theorem mulVec_apply_eq_dotProduct_matrixRow {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (x : Fin c → ℝ) (i : Fin r) :
    (M *ᵥ x) i = dotProduct (matrixRow M i) x := by rfl

/-- The $\ell_\infty$ norm $\|v\|_\infty$ of a vector $v \in \mathbb{R}^d$, defined via Mathlib's
canonical supremum norm on `Fin d → ℝ` (Section 1.1). -/
def vecInfNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ‖v‖

theorem vecInfNorm_def {d : ℕ} (v : Fin d → ℝ) : vecInfNorm v = ‖v‖ := by rfl

@[simp]
theorem vecInfNorm_zero (d : ℕ) : vecInfNorm (0 : Fin d → ℝ) = 0 := by simp [vecInfNorm]

theorem vecInfNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecInfNorm v :=
  norm_nonneg v

theorem vecInfNorm_neg {d : ℕ} (v : Fin d → ℝ) : vecInfNorm (-v) = vecInfNorm v :=
  norm_neg v

theorem vecInfNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    vecInfNorm (u + v) ≤ vecInfNorm u + vecInfNorm v :=
  norm_add_le u v

theorem vecInfNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    vecInfNorm (u - v) ≤ vecInfNorm u + vecInfNorm v :=
  norm_sub_le u v

theorem vecInfNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecInfNorm (c • v) = |c| * vecInfNorm v := by
  simpa [vecInfNorm, Real.norm_eq_abs] using norm_smul c v

theorem abs_apply_le_vecInfNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ vecInfNorm v := by
  simpa [vecInfNorm, Real.norm_eq_abs] using norm_le_pi_norm v i

theorem vecInfNorm_le_iff {d : ℕ} {v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecInfNorm v ≤ c ↔ ∀ i : Fin d, |v i| ≤ c := by
  rw [vecInfNorm, pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun i ↦ by rw [Real.norm_eq_abs]

theorem continuous_vecInfNorm {d : ℕ} : Continuous (vecInfNorm : (Fin d → ℝ) → ℝ) :=
  continuous_norm

/-! ### Section 2: Uncertain Linear System, Constraints, and Tracking Formulation -/

/-- A discrete-time linear system with affine structured parameter uncertainty in state dimension
$n$, input dimension $m$, and parameter dimension $p$ (Equations (1)–(2)). -/
@[ext]
structure UncertainLinearSystem (n m p : ℕ) where
  /-- Nominal state transition matrix $A_0 \in \mathbb{R}^{n \times n}$. -/
  A₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Nominal input matrix $B_0 \in \mathbb{R}^{n \times m}$. -/
  B₀ : Matrix (Fin n) (Fin m) ℝ
  /-- Directional state uncertainty basis matrices $\{A_i\}_{i=1}^p$. -/
  A : Fin p → Matrix (Fin n) (Fin n) ℝ
  /-- Directional input uncertainty basis matrices $\{B_i\}_{i=1}^p$. -/
  B : Fin p → Matrix (Fin n) (Fin m) ℝ

namespace UncertainLinearSystem

/-- The parameter-dependent state matrix $A(\theta) = A_0 + \sum_{i=1}^p A_i [\theta]_i$
(Equation (2), `eq:Parameterization`). -/
def systemA {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sys.A₀ + ∑ i : Fin p, θ i • sys.A i

theorem systemA_def {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ) :
    sys.systemA θ = sys.A₀ + ∑ i : Fin p, θ i • sys.A i := by
  rfl

/-- The parameter-dependent input matrix $B(\theta) = B_0 + \sum_{i=1}^p B_i [\theta]_i$
(Equation (2), `eq:Parameterization`). -/
def systemB {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  sys.B₀ + ∑ i : Fin p, θ i • sys.B i

theorem systemB_def {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ) :
    sys.systemB θ = sys.B₀ + ∑ i : Fin p, θ i • sys.B i := by
  rfl

/-- One-step state evolution $x_{t+1} = A(\theta) x_t + B(\theta) u_t + w_t$ of the uncertain
linear system (Equation (1), `eq:Dynamics`). -/
def step {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ u + w

theorem step_def {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ) :
    sys.step θ x u w = sys.systemA θ *ᵥ x + sys.systemB θ *ᵥ u + w := by
  rfl

@[simp, grind =]
theorem step_apply {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    sys.step θ x u w i = (sys.systemA θ *ᵥ x) i + (sys.systemB θ *ᵥ u) i + w i := by
  rfl

/-- State trajectory $x_t$ generated from initial state $x_0$ under parameter $\theta$, control
input sequence $u$, and disturbance sequence $w$ according to Equation (1). -/
def trajectory {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => sys.step θ (sys.trajectory θ x₀ u w t) (u t) (w t)

@[simp]
theorem trajectory_zero {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    sys.trajectory θ x₀ u w 0 = x₀ := by
  rfl

@[simp]
theorem trajectory_succ {n m p : ℕ} (sys : UncertainLinearSystem n m p) (θ : Fin p → ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    sys.trajectory θ x₀ u w (t + 1) =
      sys.step θ (sys.trajectory θ x₀ u w t) (u t) (w t) := by
  rfl

end UncertainLinearSystem

/-- Joint polyhedral state and input constraints
$\mathbb{Z} = \{(x, u) \in \mathbb{R}^n \times \mathbb{R}^m \mid F x + G u \le \mathbf{1}\}$
(Equation (6), `eq:Constraints`). -/
@[ext]
structure StateInputConstraints (n m n_c : ℕ) where
  /-- State constraint matrix $F \in \mathbb{R}^{n_c \times n}$. -/
  F : Matrix (Fin n_c) (Fin n) ℝ
  /-- Input constraint matrix $G \in \mathbb{R}^{n_c \times m}$. -/
  G : Matrix (Fin n_c) (Fin m) ℝ

namespace StateInputConstraints

/-- The feasible state-input set
$\{(x, u) \in \mathbb{R}^n \times \mathbb{R}^m \mid F x + G u \le \mathbf{1}\}$
(Equation (6), `eq:Constraints`). -/
def carrier {n m n_c : ℕ} (Z : StateInputConstraints n m n_c) :
    Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {xu | Z.F *ᵥ xu.1 + Z.G *ᵥ xu.2 ≤ onesVec n_c}

theorem carrier_def {n m n_c : ℕ} (Z : StateInputConstraints n m n_c) :
    Z.carrier = {xu | Z.F *ᵥ xu.1 + Z.G *ᵥ xu.2 ≤ onesVec n_c} := by
  rfl

end StateInputConstraints

@[simp, grind =]
theorem mem_stateInputConstraints_iff {n m n_c : ℕ} (Z : StateInputConstraints n m n_c)
    (xu : (Fin n → ℝ) × (Fin m → ℝ)) :
    xu ∈ Z.carrier ↔ Z.F *ᵥ xu.1 + Z.G *ᵥ xu.2 ≤ onesVec n_c := by
  rfl

private theorem continuous_mulVec_coord {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) :
    Continuous (fun x : Fin c → ℝ ↦ (M *ᵥ x) i) := by
  let ℓ : (Fin c → ℝ) →L[ℝ] ℝ := ∑ j : Fin c, M i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : Fin c → ℝ ↦ (M *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, Matrix.mulVec, dotProduct]
  exact hℓ ▸ ℓ.continuous

/-- The polyhedral state-input constraint set $\mathbb{Z}$ is closed in
$\mathbb{R}^n \times \mathbb{R}^m$. -/
theorem isClosed_stateInputConstraints {n m n_c : ℕ} (Z : StateInputConstraints n m n_c) :
    IsClosed Z.carrier := by
  have heq : Z.carrier =
      ⋂ i : Fin n_c,
        {xu : (Fin n → ℝ) × (Fin m → ℝ) | (Z.F *ᵥ xu.1 + Z.G *ᵥ xu.2) i ≤ 1} := by
    ext xu
    simp [StateInputConstraints.carrier, Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact ((continuous_mulVec_coord Z.F i).comp continuous_fst).add
    ((continuous_mulVec_coord Z.G i).comp continuous_snd)

/-- The polyhedral state-input constraint set $\mathbb{Z}$ is convex over $\mathbb{R}$. -/
theorem convex_stateInputConstraints {n m n_c : ℕ} (Z : StateInputConstraints n m n_c) :
    Convex ℝ Z.carrier := by
  rintro ⟨x₁, u₁⟩ hx₁ ⟨x₂, u₂⟩ hx₂ a b ha hb hab i
  simp only [StateInputConstraints.carrier, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, onesVec_apply] at hx₁ hx₂ ⊢
  have h1 := hx₁ i
  have h2 := hx₂ i
  simp only [Pi.add_apply, onesVec_apply] at h1 h2
  nlinarith

/-- Since $\mathbb{Z}$ is closed in finite-dimensional Euclidean space, $\mathbb{Z}$ is compact if
and only if it is bounded (Section 2, Equation (6)). -/
theorem isCompact_stateInputConstraints_iff_isBounded {n m n_c : ℕ}
    (Z : StateInputConstraints n m n_c) :
    IsCompact Z.carrier ↔ Bornology.IsBounded Z.carrier :=
  ⟨IsCompact.isBounded, Metric.isCompact_of_isClosed_isBounded (isClosed_stateInputConstraints Z)⟩

/-- Positive-definiteness condition on the tracking cost weight matrices $Q \succ 0$ and $R \succ 0$
(Section 2, Equation (5), `eq:Cost_to_min`). -/
def IsValidCostWeights {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Q.PosDef ∧ R.PosDef

theorem isValidCostWeights_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    IsValidCostWeights Q R ↔ Q.PosDef ∧ R.PosDef := by
  rfl

/-- Stage tracking cost $\|Q(x_t - r_t)\|_\infty + \|R(u_t - u_t^*)\|_\infty$ at a single time step
(summand of Equation (5), `eq:Cost_to_min`). -/
def trackingStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x r : Fin n → ℝ) (u u_star : Fin m → ℝ) : ℝ :=
  vecInfNorm (Q *ᵥ (x - r)) + vecInfNorm (R *ᵥ (u - u_star))

theorem trackingStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x r : Fin n → ℝ) (u u_star : Fin m → ℝ) :
    trackingStageCost Q R x r u u_star =
      vecInfNorm (Q *ᵥ (x - r)) + vecInfNorm (R *ᵥ (u - u_star)) := by
  rfl

theorem trackingStageCost_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x r : Fin n → ℝ) (u u_star : Fin m → ℝ) :
    0 ≤ trackingStageCost Q R x r u u_star :=
  add_nonneg (vecInfNorm_nonneg _) (vecInfNorm_nonneg _)

/-- Cumulative reference-tracking cost
$\sum_{t=0}^T \left(\|Q(x_t - r_t)\|_\infty + \|R(u_t - u_t^*)\|_\infty\right)$
over horizon $[0, T]$ (Equation (5), `eq:Cost_to_min`). -/
def trackingHorizonCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x r : ℕ → Fin n → ℝ) (u u_star : ℕ → Fin m → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), trackingStageCost Q R (x t) (r t) (u t) (u_star t)

theorem trackingHorizonCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x r : ℕ → Fin n → ℝ)
    (u u_star : ℕ → Fin m → ℝ) :
    trackingHorizonCost Q R T x r u u_star =
      ∑ t ∈ Finset.range (T + 1), trackingStageCost Q R (x t) (r t) (u t) (u_star t) := by
  rfl

theorem trackingHorizonCost_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x r : ℕ → Fin n → ℝ)
    (u u_star : ℕ → Fin m → ℝ) :
    0 ≤ trackingHorizonCost Q R T x r u u_star :=
  Finset.sum_nonneg fun _ _ ↦ trackingStageCost_nonneg Q R _ _ _ _

/-- Worst-case finite-horizon reference-tracking cost
$\sup_{w_t \in \mathbb{W}} \sum_{t=0}^T (\|Q(x_t - r_t)\|_\infty + \|R(u_t - u_t^*)\|_\infty)$
evaluated along the system trajectory from $x_0$ under true parameter $\theta^*$ and input
sequence $u$ (inner maximization of Equation (5), `eq:Cost_to_min`). -/
noncomputable def worstCaseTrackingCost {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ_star : Fin p → ℝ) (W : Set (Fin n → ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) (u : ℕ → Fin m → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) ∧
    c = trackingHorizonCost Q R T (sys.trajectory θ_star x₀ u w) r u u_star}

theorem worstCaseTrackingCost_def {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ_star : Fin p → ℝ) (W : Set (Fin n → ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) (u : ℕ → Fin m → ℝ) :
    worstCaseTrackingCost sys θ_star W Q R T x₀ r u_star u =
      sSup {c : ℝ | ∃ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) ∧
        c = trackingHorizonCost Q R T (sys.trajectory θ_star x₀ u w) r u u_star} := by
  rfl

private lemma matrixRowAbsSum_nonneg {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    0 ≤ ∑ i : Fin r, ∑ j : Fin c, |M i j| :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma norm_mulVec_le_absSum {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (x : Fin c → ℝ) :
    ‖M *ᵥ x‖ ≤ (∑ i : Fin r, ∑ j : Fin c, |M i j|) * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matrixRowAbsSum_nonneg M) (norm_nonneg x))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ j : Fin c, M i j * x j|
        ≤ ∑ j : Fin c, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin c, |M i j| * |x j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin c, |M i j| * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    _ = (∑ j : Fin c, |M i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin r, ∑ j : Fin c, |M i' j|) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
          exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin c, |M i' j|)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- The set of horizon costs over bounded disturbances `W` is bounded below by `0`. -/
theorem bddBelow_worstCaseTrackingCost {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ_star : Fin p → ℝ) (W : Set (Fin n → ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) (u : ℕ → Fin m → ℝ) :
    BddBelow {c : ℝ | ∃ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) ∧
      c = trackingHorizonCost Q R T (sys.trajectory θ_star x₀ u w) r u u_star} :=
  ⟨0, by rintro _ ⟨w, -, rfl⟩; exact trackingHorizonCost_nonneg Q R T _ r u u_star⟩

/-- The worst-case tracking cost is nonnegative. -/
theorem worstCaseTrackingCost_nonneg {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ_star : Fin p → ℝ) (W : Set (Fin n → ℝ)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) (u : ℕ → Fin m → ℝ) :
    0 ≤ worstCaseTrackingCost sys θ_star W Q R T x₀ r u_star u := by
  rw [worstCaseTrackingCost_def]
  exact Real.sSup_nonneg (by
    rintro _ ⟨w, -, rfl⟩
    exact trackingHorizonCost_nonneg Q R T _ r u u_star)

/-- Whenever the disturbance set $\mathbb{W}$ is bounded, the finite-horizon disturbance
realizations yield a bounded-above set of tracking costs in Equation (5). -/
theorem bddAbove_worstCaseTrackingCost {n m p : ℕ} (sys : UncertainLinearSystem n m p)
    (θ_star : Fin p → ℝ) {W : Set (Fin n → ℝ)} (hbdd : Bornology.IsBounded W)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) (u : ℕ → Fin m → ℝ) :
    BddAbove {c : ℝ | ∃ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) ∧
      c = trackingHorizonCost Q R T (sys.trajectory θ_star x₀ u w) r u u_star} := by
  obtain ⟨R_w, hW⟩ := hbdd.subset_closedBall (0 : Fin n → ℝ)
  let C_w : ℝ := max R_w 0
  let α : ℝ := ∑ i : Fin n, ∑ j : Fin n, |sys.systemA θ_star i j|
  let B_x : ℕ → ℝ := Nat.rec ‖x₀‖
    (fun t prev ↦ α * prev + ‖sys.systemB θ_star *ᵥ u t‖ + C_w)
  have htraj_bound : ∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) →
      ∀ t ≤ T, ‖sys.trajectory θ_star x₀ u w t‖ ≤ B_x t := by
    intro w hw t ht
    induction t with
    | zero =>
        simp [B_x]
    | succ t ih =>
        have ht_le : t ≤ T := Nat.le_of_succ_le ht
        have hw_t : ‖w t‖ ≤ C_w := by
          have hmem := hW (hw t ht_le)
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact le_trans hmem (le_max_left R_w 0)
        rw [UncertainLinearSystem.trajectory_succ, UncertainLinearSystem.step_def]
        calc
          ‖sys.systemA θ_star *ᵥ sys.trajectory θ_star x₀ u w t +
              sys.systemB θ_star *ᵥ u t + w t‖
              ≤ ‖sys.systemA θ_star *ᵥ sys.trajectory θ_star x₀ u w t‖ +
                  ‖sys.systemB θ_star *ᵥ u t‖ + ‖w t‖ := by
                exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ α * ‖sys.trajectory θ_star x₀ u w t‖ +
                  ‖sys.systemB θ_star *ᵥ u t‖ + C_w := by
                refine add_le_add (add_le_add ?_ le_rfl) hw_t
                exact norm_mulVec_le_absSum (sys.systemA θ_star) _
          _ ≤ α * B_x t + ‖sys.systemB θ_star *ᵥ u t‖ + C_w := by
                refine add_le_add (add_le_add ?_ le_rfl) le_rfl
                exact mul_le_mul_of_nonneg_left (ih ht_le) (matrixRowAbsSum_nonneg _)
  let q_norm : ℝ := ∑ i : Fin n, ∑ j : Fin n, |Q i j|
  let upper : ℝ := ∑ t ∈ Finset.range (T + 1),
    (q_norm * (B_x t + ‖r t‖) + vecInfNorm (R *ᵥ (u t - u_star t)))
  refine ⟨upper, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [trackingHorizonCost_def]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [trackingStageCost_def, vecInfNorm_def]
  refine add_le_add ?_ le_rfl
  calc
    ‖Q *ᵥ (sys.trajectory θ_star x₀ u w t - r t)‖
        ≤ q_norm * ‖sys.trajectory θ_star x₀ u w t - r t‖ := norm_mulVec_le_absSum Q _
    _ ≤ q_norm * (‖sys.trajectory θ_star x₀ u w t‖ + ‖r t‖) := by
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (matrixRowAbsSum_nonneg Q)
    _ ≤ q_norm * (B_x t + ‖r t‖) := by
          exact mul_le_mul_of_nonneg_left (add_le_add (htraj_bound w hw t ht_le) le_rfl)
            (matrixRowAbsSum_nonneg Q)

/-- Optimal min-max tracking cost $J$ over all disturbance-robust constraint-admissible input
sequences $\{u_t\}_{t=0}^T$ (outer minimization of Equation (5), `eq:Cost_to_min`, subject to
Equation (6)). -/
noncomputable def optimalWorstCaseTrackingCost {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_star : Fin p → ℝ)
    (W : Set (Fin n → ℝ)) (Z : StateInputConstraints n m n_c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) : ℝ :=
  sInf {J_val : ℝ | ∃ u : ℕ → Fin m → ℝ,
    (∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) →
      ∀ t ≤ T, (sys.trajectory θ_star x₀ u w t, u t) ∈ Z.carrier) ∧
    J_val = worstCaseTrackingCost sys θ_star W Q R T x₀ r u_star u}

theorem optimalWorstCaseTrackingCost_def {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_star : Fin p → ℝ)
    (W : Set (Fin n → ℝ)) (Z : StateInputConstraints n m n_c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) :
    optimalWorstCaseTrackingCost sys θ_star W Z Q R T x₀ r u_star =
      sInf {J_val : ℝ | ∃ u : ℕ → Fin m → ℝ,
        (∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) →
          ∀ t ≤ T, (sys.trajectory θ_star x₀ u w t, u t) ∈ Z.carrier) ∧
        J_val = worstCaseTrackingCost sys θ_star W Q R T x₀ r u_star u} := by
  rfl

/-- The feasible min-max cost values in Equation (5) are bounded below by `0`. -/
theorem bddBelow_optimalWorstCaseTrackingCost {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_star : Fin p → ℝ)
    (W : Set (Fin n → ℝ)) (Z : StateInputConstraints n m n_c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) :
    BddBelow {J_val : ℝ | ∃ u : ℕ → Fin m → ℝ,
      (∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ W) →
        ∀ t ≤ T, (sys.trajectory θ_star x₀ u w t, u t) ∈ Z.carrier) ∧
      J_val = worstCaseTrackingCost sys θ_star W Q R T x₀ r u_star u} :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; exact worstCaseTrackingCost_nonneg sys θ_star W Q R T x₀ r u_star u⟩

/-- The optimal min-max tracking cost in Equation (5) is nonnegative. -/
theorem optimalWorstCaseTrackingCost_nonneg {n m p n_c : ℕ}
    (sys : UncertainLinearSystem n m p) (θ_star : Fin p → ℝ)
    (W : Set (Fin n → ℝ)) (Z : StateInputConstraints n m n_c)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (u_star : ℕ → Fin m → ℝ) :
    0 ≤ optimalWorstCaseTrackingCost sys θ_star W Z Q R T x₀ r u_star := by
  rw [optimalWorstCaseTrackingCost_def]
  exact Real.sInf_nonneg (by
    rintro _ ⟨u, -, rfl⟩
    exact worstCaseTrackingCost_nonneg sys θ_star W Q R T x₀ r u_star u)

end Papers.arxiv_2211_16300
