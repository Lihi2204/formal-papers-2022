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

public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Controlled Invariant Funnels (`arXiv:2209.03535`)

Core mathematical definitions on canonical `EuclideanSpace ℝ (Fin d)` and
`Matrix (Fin d) (Fin d) ℝ` carriers for Taewan Kim, Purnanand Elango, and Behçet Açıkmeşe,
*Joint Synthesis of Trajectory and Controlled Invariant Funnel for Discrete-time Systems with
Locally Lipschitz Nonlinearities* (`arXiv:2209.03535`).

## Source correspondence

Anchored to `wileyNJD-AMA.tex` (`arXiv:2209.03535v3`):
- Section 2 (Definition 1, Eqs. (1)–(8), lines 211–274): quadratic state/input/scaled/shifted
  ellipsoids, nominal and closed-loop trajectories, `IsQuadraticCIF`, `mainSynthesisCost`,
  `IsMainSynthesisFeasible`.
- Section 3.1 (Eqs. (9)–(11c), lines 320–365): `trajUpdateCost`, `IsTrajUpdateFeasible`.
- Section 3.2.1 (Eqs. (13)–(16c), lines 377–421): `IsConvertedModel`, `deltaUncertaintySet`,
  `compactUncertaintySet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_03535

open Set Metric
open scoped Matrix MatrixOrder InnerProductSpace Pointwise

/-! ### 1. Quadratic State, Scaled, Shifted, and Input Ellipsoids -/

section Ellipsoids

variable {n m : ℕ}

/-- Origin-centered quadratic state ellipsoid
$\mathcal{E}_Q = \{\eta \in \mathbb{R}^n \mid \eta^\top Q^{-1} \eta \le 1\}$
(Section 2, Eq. (4)). -/
def stateEllipsoid (Q : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Matrix.quadraticEllipsoid 0 Q

/-- Definitional expansion of `stateEllipsoid`. -/
lemma stateEllipsoid_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    stateEllipsoid Q = Matrix.quadraticEllipsoid 0 Q := by rfl

/-- Membership characterization for `stateEllipsoid`. -/
@[simp, grind =]
lemma mem_stateEllipsoid_iff {Q : Matrix (Fin n) (Fin n) ℝ} {η : EuclideanSpace ℝ (Fin n)} :
    η ∈ stateEllipsoid Q ↔ ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ ≤ 1 := by
  simp [stateEllipsoid_def, Matrix.mem_quadraticEllipsoid_iff]

/-- Coordinate dot-product membership characterization for `stateEllipsoid`. -/
theorem mem_stateEllipsoid_iff_dotProduct {Q : Matrix (Fin n) (Fin n) ℝ}
    {η : EuclideanSpace ℝ (Fin n)} :
    η ∈ stateEllipsoid Q ↔ η.ofLp ⬝ᵥ Q⁻¹ *ᵥ η.ofLp ≤ 1 := by
  rw [mem_stateEllipsoid_iff, Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- Scaled quadratic ellipsoid
$\mathcal{S}(Q, \beta) = \{\eta \in \mathbb{R}^n \mid \eta^\top Q^{-1} \eta \le \beta\}$. -/
def scaledEllipsoid (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {η | ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ ≤ β}

/-- Definitional expansion of `scaledEllipsoid`. -/
lemma scaledEllipsoid_def (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    scaledEllipsoid Q β = {η | ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ ≤ β} := by rfl

/-- Membership characterization for `scaledEllipsoid`. -/
@[simp, grind =]
lemma mem_scaledEllipsoid_iff {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    {η : EuclideanSpace ℝ (Fin n)} :
    η ∈ scaledEllipsoid Q β ↔ ⟪η, Q⁻¹.toEuclideanLin η⟫_ℝ ≤ β := by exact Iff.rfl

/-- Coordinate dot-product membership characterization for `scaledEllipsoid`. -/
theorem mem_scaledEllipsoid_iff_dotProduct {Q : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    {η : EuclideanSpace ℝ (Fin n)} :
    η ∈ scaledEllipsoid Q β ↔ η.ofLp ⬝ᵥ Q⁻¹ *ᵥ η.ofLp ≤ β := by
  rw [mem_scaledEllipsoid_iff, Matrix.inner_toEuclideanLin_eq_dotProduct]

/-- At unit scale `β = 1`, `scaledEllipsoid Q 1` coincides with `stateEllipsoid Q`. -/
@[simp]
theorem scaledEllipsoid_one (Q : Matrix (Fin n) (Fin n) ℝ) :
    scaledEllipsoid Q 1 = stateEllipsoid Q := by
  ext η
  simp

/-- Shifted ellipsoid $\{c\} \oplus \mathcal{E}_Q = \mathrm{quadraticEllipsoid}\ c\ Q$. -/
def shiftedEllipsoid (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {c} + stateEllipsoid Q

/-- Definitional expansion of `shiftedEllipsoid`. -/
lemma shiftedEllipsoid_def (c : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    shiftedEllipsoid c Q = {c} + stateEllipsoid Q := by rfl

/-- The Minkowski sum `{c} + stateEllipsoid Q` coincides with `Matrix.quadraticEllipsoid c Q`. -/
theorem shiftedEllipsoid_eq_quadraticEllipsoid (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    shiftedEllipsoid c Q = Matrix.quadraticEllipsoid c Q := by
  ext x
  rw [shiftedEllipsoid_def, Set.mem_add]
  constructor
  · rintro ⟨c', hc', η, hη, rfl⟩
    rw [Set.mem_singleton_iff] at hc'
    subst hc'
    rw [Matrix.mem_quadraticEllipsoid_iff, add_sub_cancel_left]
    exact mem_stateEllipsoid_iff.mp hη
  · intro hx
    refine ⟨c, Set.mem_singleton c, x - c, ?_, add_sub_cancel c x⟩
    rw [mem_stateEllipsoid_iff]
    exact Matrix.mem_quadraticEllipsoid_iff.mp hx

/-- Membership characterization for `shiftedEllipsoid`. -/
@[simp, grind =]
lemma mem_shiftedEllipsoid_iff {c x : EuclideanSpace ℝ (Fin n)} {Q : Matrix (Fin n) (Fin n) ℝ} :
    x ∈ shiftedEllipsoid c Q ↔ ⟪x - c, Q⁻¹.toEuclideanLin (x - c)⟫_ℝ ≤ 1 := by
  rw [shiftedEllipsoid_eq_quadraticEllipsoid, Matrix.mem_quadraticEllipsoid_iff]

/-- Input ellipsoid $\mathcal{E}_{K Q K^\top}$ associated with state ellipsoid $\mathcal{E}_Q$
and linear feedback gain $K \in \mathbb{R}^{m \times n}$. -/
def inputEllipsoid (K : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  stateEllipsoid (K * Q * Kᵀ)

/-- Definitional expansion of `inputEllipsoid`. -/
lemma inputEllipsoid_def (K : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    inputEllipsoid K Q = stateEllipsoid (K * Q * Kᵀ) := by rfl

/-- Membership characterization for `inputEllipsoid`. -/
@[simp, grind =]
lemma mem_inputEllipsoid_iff {K : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {ξ : EuclideanSpace ℝ (Fin m)} :
    ξ ∈ inputEllipsoid K Q ↔ ⟪ξ, (K * Q * Kᵀ)⁻¹.toEuclideanLin ξ⟫_ℝ ≤ 1 := by
  simp [inputEllipsoid_def]

/-- Coordinate dot-product formula for the squared Euclidean norm `‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp`. -/
theorem euclidean_norm_sq_eq_dotProduct {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq]
  have hid : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin]
  conv_lhs => rhs; rw [← hid]
  rw [Matrix.inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec]

end Ellipsoids

/-! ### 2. Discrete-Time Uncertain Nonlinear Systems and Quadratic CIF (Definition 1) -/

section QuadraticCIF

variable {nx nu nw : ℕ}

/-- A nominal trajectory `xBar : Fin (N + 1) → ℝ^{nx}`, `uBar : Fin N → ℝ^{nu}` is dynamically
feasible for the discrete-time nonlinear dynamics `f` with zero disturbance (`eq:main_dynamics`). -/
def IsNominalTrajectory (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  ∀ k : Fin N, xBar k.succ = f k (xBar k.castSucc) (uBar k) 0

/-- Definitional expansion of `IsNominalTrajectory`. -/
lemma isNominalTrajectory_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu)) :
    IsNominalTrajectory N f xBar uBar ↔
      ∀ k : Fin N, xBar k.succ = f k (xBar k.castSucc) (uBar k) 0 := by exact Iff.rfl

/-- A disturbed closed-loop trajectory `(x, u)` driven by disturbance sequence `w` with
`‖w k‖ ≤ 1`, linear feedback law `u k = uBar k + K k (x k - xBar k)` (`eq:control_law`), and
nonlinear dynamics `x (k + 1) = f k (x k) (u k) (w k)` (`eq:nonlinear`). -/
def IsClosedLoopTrajectory (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin nw))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) : Prop :=
  (∀ k : Fin N, ‖w k‖ ≤ 1) ∧
  (∀ k : Fin N, u k = uBar k + (K k).toEuclideanLin (x k.castSucc - xBar k.castSucc)) ∧
  (∀ k : Fin N, x k.succ = f k (x k.castSucc) (u k) (w k))

/-- Definitional expansion of `IsClosedLoopTrajectory`. -/
lemma isClosedLoopTrajectory_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin nw))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)) :
    IsClosedLoopTrajectory N f xBar uBar K w x u ↔
      (∀ k : Fin N, ‖w k‖ ≤ 1) ∧
      (∀ k : Fin N, u k = uBar k + (K k).toEuclideanLin (x k.castSucc - xBar k.castSucc)) ∧
      (∀ k : Fin N, x k.succ = f k (x k.castSucc) (u k) (w k)) := by exact Iff.rfl

/-- Forward invariance of a quadratic funnel `(Q, K)` (`eq:funnel_invariant`). -/
def IsQuadraticCIFInvariant (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  ∀ (w : Fin N → EuclideanSpace ℝ (Fin nw))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu)),
    IsClosedLoopTrajectory N f xBar uBar K w x u →
    x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
    (∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k)) ∧
    (∀ k : Fin N, u k - uBar k ∈ inputEllipsoid (K k) (Q k.castSucc))

/-- Definitional expansion of `IsQuadraticCIFInvariant`. -/
lemma isQuadraticCIFInvariant_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ) :
    IsQuadraticCIFInvariant N f xBar uBar Q K ↔
      ∀ (w : Fin N → EuclideanSpace ℝ (Fin nw))
        (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
        (u : Fin N → EuclideanSpace ℝ (Fin nu)),
        IsClosedLoopTrajectory N f xBar uBar K w x u →
        x 0 - xBar 0 ∈ stateEllipsoid (Q 0) →
        (∀ k : Fin (N + 1), x k - xBar k ∈ stateEllipsoid (Q k)) ∧
        (∀ k : Fin N, u k - uBar k ∈ inputEllipsoid (K k) (Q k.castSucc)) := by exact Iff.rfl

/-- Feasibility of a quadratic funnel `(Q, K)` for state and input constraint sets `X, U`
(`eq:funnel_feasibility`). -/
def IsQuadraticCIFFeasible (N : ℕ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu))) : Prop :=
  (∀ k : Fin (N + 1), shiftedEllipsoid (xBar k) (Q k) ⊆ X) ∧
  (∀ k : Fin N, shiftedEllipsoid (uBar k) (K k * Q k.castSucc * (K k)ᵀ) ⊆ U)

/-- Definitional expansion of `IsQuadraticCIFFeasible`. -/
lemma isQuadraticCIFFeasible_def (N : ℕ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu))) :
    IsQuadraticCIFFeasible N xBar uBar Q K X U ↔
      (∀ k : Fin (N + 1), shiftedEllipsoid (xBar k) (Q k) ⊆ X) ∧
      (∀ k : Fin N, shiftedEllipsoid (uBar k) (K k * Q k.castSucc * (K k)ᵀ) ⊆ U) := by exact Iff.rfl

/-- **Quadratic Controlled Invariant Funnel (Definition 1)**: time-varying positive definite
state-ellipsoid matrices `Q k` and feedback gains `K k` with `(K_k Q_k K_kᵀ).PosDef` satisfying
forward invariance (`eq:funnel_invariant`) and feasibility (`eq:funnel_feasibility`). -/
def IsQuadraticCIF (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu))) : Prop :=
  (∀ k : Fin (N + 1), (Q k).PosDef) ∧
  (∀ k : Fin N, (K k * Q k.castSucc * (K k)ᵀ).PosDef) ∧
  IsQuadraticCIFInvariant N f xBar uBar Q K ∧
  IsQuadraticCIFFeasible N xBar uBar Q K X U

/-- Definitional expansion of `IsQuadraticCIF`. -/
lemma isQuadraticCIF_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu))) :
    IsQuadraticCIF N f xBar uBar Q K X U ↔
      (∀ k : Fin (N + 1), (Q k).PosDef) ∧
      (∀ k : Fin N, (K k * Q k.castSucc * (K k)ᵀ).PosDef) ∧
      IsQuadraticCIFInvariant N f xBar uBar Q K ∧
      IsQuadraticCIFFeasible N xBar uBar Q K X U := by exact Iff.rfl

/-- Objective function of the joint trajectory and CIF optimization problem
(`eq:maincost`, Section 2):
$$\sum_{k=0}^{N-1} J_t(\bar{x}_k, \bar{u}_k) + w_Q \sum_{k=0}^{N} \mu_k^Q
  + w_K \sum_{k=0}^{N-1} \mu_k^K.$$ -/
def mainSynthesisCost (N : ℕ)
    (Jt : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (wQ wK : ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, Jt (xBar k.castSucc) (uBar k)) +
    wQ * (∑ k : Fin (N + 1), ν k) + wK * (∑ k : Fin N, μ k)

/-- Definitional expansion of `mainSynthesisCost`. -/
lemma mainSynthesisCost_def (N : ℕ)
    (Jt : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (wQ wK : ℝ)
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) :
    mainSynthesisCost N Jt wQ wK xBar uBar ν μ =
      (∑ k : Fin N, Jt (xBar k.castSucc) (uBar k)) +
        wQ * (∑ k : Fin (N + 1), ν k) + wK * (∑ k : Fin N, μ k) := by rfl

/-- Feasibility of the joint trajectory and CIF optimization problem (`eq:main_all`). -/
def IsMainSynthesisFeasible (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (X X₀ XN : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu)))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) : Prop :=
  IsNominalTrajectory N f xBar uBar ∧
  (∀ k : Fin (N + 1), Q k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
  (∀ k : Fin N, K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ)) ∧
  IsQuadraticCIF N f xBar uBar Q K X U ∧
  X₀ ⊆ shiftedEllipsoid (xBar 0) (Q 0) ∧
  shiftedEllipsoid (xBar (Fin.last N)) (Q (Fin.last N)) ⊆ XN

/-- Definitional expansion of `IsMainSynthesisFeasible`. -/
lemma isMainSynthesisFeasible_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (X X₀ XN : Set (EuclideanSpace ℝ (Fin nx)))
    (U : Set (EuclideanSpace ℝ (Fin nu)))
    (xBar : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uBar : Fin N → EuclideanSpace ℝ (Fin nu))
    (Q : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (K : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ν : Fin (N + 1) → ℝ) (μ : Fin N → ℝ) :
    IsMainSynthesisFeasible N f X X₀ XN U xBar uBar Q K ν μ ↔
      IsNominalTrajectory N f xBar uBar ∧
      (∀ k : Fin (N + 1), Q k ≤ ν k • (1 : Matrix (Fin nx) (Fin nx) ℝ)) ∧
      (∀ k : Fin N, K k * Q k.castSucc * (K k)ᵀ ≤ μ k • (1 : Matrix (Fin nu) (Fin nu) ℝ)) ∧
      IsQuadraticCIF N f xBar uBar Q K X U ∧
      X₀ ⊆ shiftedEllipsoid (xBar 0) (Q 0) ∧
      shiftedEllipsoid (xBar (Fin.last N)) (Q (Fin.last N)) ⊆ XN := by exact Iff.rfl

/-- Objective function of the SOCP nominal trajectory update subproblem
(`eq:n_cost`, Section 3.1). -/
def trajUpdateCost (N : ℕ)
    (Jt : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (wv wtr : ℝ)
    (xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) : ℝ :=
  ∑ k : Fin N, (Jt (x k.castSucc) (u k) + wv * ∑ i : Fin nx, |(v k).ofLp i| +
    wtr * (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2))

/-- Definitional expansion of `trajUpdateCost`. -/
lemma trajUpdateCost_def (N : ℕ)
    (Jt : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (wv wtr : ℝ)
    (xHat : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (uHat : Fin N → EuclideanSpace ℝ (Fin nu))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) :
    trajUpdateCost N Jt wv wtr xHat uHat x u v =
      ∑ k : Fin N, (Jt (x k.castSucc) (u k) + wv * ∑ i : Fin nx, |(v k).ofLp i| +
        wtr * (‖x k.castSucc - xHat k.castSucc‖ ^ 2 + ‖u k - uHat k‖ ^ 2)) := by rfl

/-- Feasibility of the SOCP nominal trajectory update subproblem
(`eq:traj_update`, Section 3.1). -/
def IsTrajUpdateFeasible (N mx mu : ℕ)
    (Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (zbar : Fin N → EuclideanSpace ℝ (Fin nx))
    (QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (KHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xi xf : EuclideanSpace ℝ (Fin nx))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) : Prop :=
  (∀ k : Fin N,
    x k.succ = (Abar k).toEuclideanLin (x k.castSucc) + (Bbar k).toEuclideanLin (u k) +
      zbar k + v k) ∧
  (∀ (k : Fin N) (i : Fin mx),
    Real.sqrt ⟪ax k i, (QHat k.castSucc).toEuclideanLin (ax k i)⟫_ℝ +
      ⟪ax k i, x k.castSucc⟫_ℝ ≤ bx k i) ∧
  (∀ (k : Fin N) (j : Fin mu),
    Real.sqrt ⟪au k j,
        (KHat k * QHat k.castSucc * (KHat k)ᵀ).toEuclideanLin (au k j)⟫_ℝ +
      ⟪au k j, u k⟫_ℝ ≤ bu k j) ∧
  x 0 = xi ∧ x (Fin.last N) = xf

/-- Definitional expansion of `IsTrajUpdateFeasible`. -/
lemma isTrajUpdateFeasible_def (N mx mu : ℕ)
    (Abar : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (Bbar : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (zbar : Fin N → EuclideanSpace ℝ (Fin nx))
    (QHat : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ)
    (KHat : Fin N → Matrix (Fin nu) (Fin nx) ℝ)
    (ax : Fin N → Fin mx → EuclideanSpace ℝ (Fin nx)) (bx : Fin N → Fin mx → ℝ)
    (au : Fin N → Fin mu → EuclideanSpace ℝ (Fin nu)) (bu : Fin N → Fin mu → ℝ)
    (xi xf : EuclideanSpace ℝ (Fin nx))
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin nx))
    (u : Fin N → EuclideanSpace ℝ (Fin nu))
    (v : Fin N → EuclideanSpace ℝ (Fin nx)) :
    IsTrajUpdateFeasible N mx mu Abar Bbar zbar QHat KHat ax bx au bu xi xf x u v ↔
      (∀ k : Fin N,
        x k.succ = (Abar k).toEuclideanLin (x k.castSucc) + (Bbar k).toEuclideanLin (u k) +
          zbar k + v k) ∧
      (∀ (k : Fin N) (i : Fin mx),
        Real.sqrt ⟪ax k i, (QHat k.castSucc).toEuclideanLin (ax k i)⟫_ℝ +
          ⟪ax k i, x k.castSucc⟫_ℝ ≤ bx k i) ∧
      (∀ (k : Fin N) (j : Fin mu),
        Real.sqrt ⟪au k j,
            (KHat k * QHat k.castSucc * (KHat k)ᵀ).toEuclideanLin (au k j)⟫_ℝ +
          ⟪au k j, u k⟫_ℝ ≤ bu k j) ∧
      x 0 = xi ∧ x (Fin.last N) = xf := by exact Iff.rfl

end QuadraticCIF

/-! ### 3. Converted Lure Model and Compact Argument Sets -/

section LocalLipschitz

variable {nx nu nw nq np : ℕ}

/-- Lure / converted nonlinear dynamics representation (`eq:converted_model`, Section 3.2.1):
$$f_k(x, u, w) = A_k x + B_k u + F_k w + E_k \phi_k(C_k x + D_k u + G_k w).$$ -/
def IsConvertedModel (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)) : Prop :=
  ∀ (k : Fin N) (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nw)),
    f k x u w = (A k).toEuclideanLin x + (B k).toEuclideanLin u + (F k).toEuclideanLin w +
      (E k).toEuclideanLin (φ k ((C k).toEuclideanLin x + (D k).toEuclideanLin u +
        (G k).toEuclideanLin w))

/-- Definitional expansion of `IsConvertedModel`. -/
lemma isConvertedModel_def (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin nx))
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (E : Fin N → Matrix (Fin nx) (Fin np) ℝ) (F : Fin N → Matrix (Fin nx) (Fin nw) ℝ)
    (C : Fin N → Matrix (Fin nq) (Fin nx) ℝ) (D : Fin N → Matrix (Fin nq) (Fin nu) ℝ)
    (G : Fin N → Matrix (Fin nq) (Fin nw) ℝ)
    (φ : Fin N → EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin np)) :
    IsConvertedModel N f A B E F C D G φ ↔
      ∀ (k : Fin N) (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
        (w : EuclideanSpace ℝ (Fin nw)),
        f k x u w = (A k).toEuclideanLin x + (B k).toEuclideanLin u + (F k).toEuclideanLin w +
          (E k).toEuclideanLin (φ k ((C k).toEuclideanLin x + (D k).toEuclideanLin u +
            (G k).toEuclideanLin w)) := by exact Iff.rfl

/-- Compact perturbation set
$\delta\mathcal{Q} = \{C^{\mathrm{cl}} \eta + G w \mid \eta \in \mathcal{E}_Q,
\ \lVert w \rVert_2 \le 1\}$ (Section 3.2.1). -/
def deltaUncertaintySet (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) : Set (EuclideanSpace ℝ (Fin nq)) :=
  (Ccl.toEuclideanLin '' stateEllipsoid Q) +
    (G.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin nw)) 1)

/-- Shifted compact argument set $\mathcal{Q} = \{\bar{q}\} \oplus \delta\mathcal{Q}$. -/
def compactUncertaintySet (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) : Set (EuclideanSpace ℝ (Fin nq)) :=
  {qBar} + deltaUncertaintySet Ccl G Q

/-- Definitional expansion of `deltaUncertaintySet`. -/
lemma deltaUncertaintySet_def (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    deltaUncertaintySet Ccl G Q =
      (Ccl.toEuclideanLin '' stateEllipsoid Q) +
        (G.toEuclideanLin '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin nw)) 1) := by rfl

/-- Definitional expansion of `compactUncertaintySet`. -/
lemma compactUncertaintySet_def (qBar : EuclideanSpace ℝ (Fin nq))
    (Ccl : Matrix (Fin nq) (Fin nx) ℝ) (G : Matrix (Fin nq) (Fin nw) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) :
    compactUncertaintySet qBar Ccl G Q = {qBar} + deltaUncertaintySet Ccl G Q := by rfl

end LocalLipschitz

end Papers.arxiv_2209_03535
