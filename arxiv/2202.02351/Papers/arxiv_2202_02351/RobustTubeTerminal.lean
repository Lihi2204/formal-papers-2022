module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Papers.arxiv_2202_02351.Foundations

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Robust State Tube Propagation and Terminal Set Design

This module formalizes under standard Lean axioms the homothetic robust state-tube propagation,
its exact linear programming strong-duality reformulation, robust positive invariance, offline and
online polytopic terminal set designs, $\lambda$-contractivity of the base tube polytope, and
terminal constraint feasibility from Sections II.C and II.D of Parsi, Iannelli, and Smith
(`arXiv:2202.02351v1`).

## Main declarations

- **Robust state tube & LP duality**: `tubeVertex`, `tubeInputVertex`, `tubeRegressorVertex`,
  `tubeResidualVertex`, `SatisfiesRobustTubeSemantics`, `SatisfiesRobustTubeLP`,
  `robustTubeSemantics_iff_exists_dual`, `SatisfiesRobustTubeLP.mono_paramBound`,
  `SatisfiesRobustTubeSemantics.initial_mem_constraintSet`,
  `SatisfiesRobustTubeSemantics.step_zero_mem_homotheticSet`,
  `SatisfiesRobustTubeSemantics.closedLoopTraj_mem_homotheticSet`.
- **Robust invariance & offline terminal set**: `UncertainLinearSystem.IsRobustlyInvariantFor`,
  `UncertainLinearSystem.IsRobustlyInvariant`,
  `UncertainLinearSystem.isRobustlyInvariantFor_iff_isRobustPositiveInvariantSet`,
  `UncertainLinearSystem.IsRobustlyInvariantFor.mono_paramSet`, `offlineTerminalObj`,
  `SatisfiesOfflineTerminalConstraints`, `SatisfiesLiteralOfflineTerminalIneq`,
  `isRobustlyInvariant_of_satisfiesOfflineTerminalConstraints`,
  `isRobustlyInvariant_homotheticSet_iff_offline_vertex_bounds`.
- **Online terminal set, contractivity & feasibility**: `terminalVertex`, `terminalInputVertex`,
  `literalTerminalInputVertex`, `terminalRegressorVertex`, `literalTerminalRegressorVertex`,
  `terminalResidualVertex`, `literalTerminalResidualVertex`, `SatisfiesOnlineTerminalLP`,
  `SatisfiesLiteralOnlineTerminalLP`,
  `isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP`,
  `SatisfiesOnlineTerminalLP.mono_paramBound`, `IsLambdaContractive`, `IsContractiveTubeShape`,
  `IsLambdaContractive.isRobustlyStabilizing`,
  `exists_onlineTerminalLP_of_isContractiveTubeShape`,
  `exists_onlineTerminalSolution_of_isContractiveTubeShape`.

## Source correspondence

- Section II.C (`eq:SetDynamics`–`eq:lambdaConstraints`, Proposition `Pr:SetDynamics`, lines
  341–384): `tubeVertex`, `tubeInputVertex`, `tubeRegressorVertex`, `tubeResidualVertex`,
  `SatisfiesRobustTubeSemantics`, `SatisfiesRobustTubeLP`, `robustTubeSemantics_iff_exists_dual`,
  and closed-loop reachability corollaries.
- Section II.D (`De:RobustInvariance`–`Alg:Offline`, Assumption `As:Contractivity`, Proposition
  `Pr:TerminalSet`, lines 386–539): `IsRobustlyInvariantFor`, `IsRobustlyInvariant`,
  `offlineTerminalObj`, `SatisfiesOfflineTerminalConstraints`, `SatisfiesOnlineTerminalLP`,
  `isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP`,
  `SatisfiesOnlineTerminalLP.mono_paramBound`, `IsLambdaContractive`, `IsContractiveTubeShape`,
  `IsLambdaContractive.isRobustlyStabilizing`, and
  `exists_onlineTerminalLP_of_isContractiveTubeShape`.

## Formalization Notes

- In Section II.D.1 (`eq:OfflineTerminalSet3`, `main.tex` lines 414–415 of `arXiv:2202.02351v1`),
  the center subtraction $-\tilde{x}_{N|k,0}$ inside $H_x(\cdots - \tilde{x}_{N|k,0})$ is omitted;
  both repaired `SatisfiesOfflineTerminalConstraints` and literal
  `SatisfiesLiteralOfflineTerminalIneq` are provided.
- In Section II.D.2 (`eq:x_jNk`, `main.tex` line 438 of `arXiv:2202.02351v1`), $\tilde{u}_{N|k}^j$
  is written with $x_{N|k}^j = z_{N|k} + \alpha_{N|k} x^j$ instead of the terminal vertex
  $\tilde{x}_{N|k}^j = \tilde{x}_{N|k} + \tilde{\alpha}_{N|k} x^j$; both repaired
  `terminalInputVertex` (`SatisfiesOnlineTerminalLP`) and literal `literalTerminalInputVertex`
  (`SatisfiesLiteralOnlineTerminalLP`) are provided.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2202_02351

/-! ### 1. Robust state tube and affine LP duality (Section II.C) -/

section RobustStateTube

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Translated and scaled tube vertex $x_{l|k}^j = z + \alpha x^j$. -/
def tubeVertex (X0 : TubePolytope n n_x q) (z : Fin n → ℝ) (α : ℝ) (j : Fin q) : Fin n → ℝ :=
  z + α • X0.vertices j
lemma tubeVertex_def (X0 : TubePolytope n n_x q) (z : Fin n → ℝ) (α : ℝ) (j : Fin q) :
    tubeVertex X0 z α j = z + α • X0.vertices j := rfl
@[simp, grind =] lemma tubeVertex_apply (X0 : TubePolytope n n_x q) (z : Fin n → ℝ) (α : ℝ)
    (j : Fin q) (i : Fin n) : tubeVertex X0 z α j i = z i + α * X0.vertices j i := rfl

/-- Control input evaluated at a tube vertex, $u_{l|k}^j = K(x_{l|k}^j - \bar{x}) + v$. -/
def tubeInputVertex (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) : Fin m → ℝ :=
  affineControlLaw K x_bar v (tubeVertex X0 z α j)
lemma tubeInputVertex_def (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    tubeInputVertex X0 K z x_bar α v j = affineControlLaw K x_bar v (tubeVertex X0 z α j) := rfl
@[simp, grind =] lemma tubeInputVertex_apply (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    tubeInputVertex X0 K z x_bar α v j = K *ᵥ (tubeVertex X0 z α j - x_bar) + v := rfl

/-- Parametric regressor matrix $D_{l|k}^j = D(x_{l|k}^j, u_{l|k}^j)$ at tube vertex `j`. -/
def tubeRegressorVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ)
    (v : Fin m → ℝ) (j : Fin q) : Matrix (Fin n) (Fin p) ℝ :=
  sys.regressorMat (tubeVertex X0 z α j) (tubeInputVertex X0 K z x_bar α v j)
lemma tubeRegressorVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ)
    (v : Fin m → ℝ) (j : Fin q) :
    tubeRegressorVertex sys X0 K z x_bar α v j =
      sys.regressorMat (tubeVertex X0 z α j) (tubeInputVertex X0 K z x_bar α v j) := rfl
@[simp, grind =] lemma tubeRegressorVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q)
    (row : Fin n) (col : Fin p) :
    tubeRegressorVertex sys X0 K z x_bar α v j row col =
      (sys.A_param col *ᵥ tubeVertex X0 z α j) row +
        (sys.B_param col *ᵥ tubeInputVertex X0 K z x_bar α v j) row := rfl

/-- Nominal transition residual $d_{l|k}^j = A_0 x_{l|k}^j + B_0 u_{l|k}^j - z_{\mathrm{next}}$ at
tube vertex `j`. -/
def tubeResidualVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_cur z_next x_bar : Fin n → ℝ) (α_cur : ℝ) (v : Fin m → ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.nominalResidual (tubeVertex X0 z_cur α_cur j)
    (tubeInputVertex X0 K z_cur x_bar α_cur v j) z_next
lemma tubeResidualVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_cur z_next x_bar : Fin n → ℝ) (α_cur : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j =
      sys.nominalResidual (tubeVertex X0 z_cur α_cur j)
        (tubeInputVertex X0 K z_cur x_bar α_cur v j) z_next := rfl
@[simp, grind =] lemma tubeResidualVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_cur z_next x_bar : Fin n → ℝ) (α_cur : ℝ) (v : Fin m → ℝ)
    (j : Fin q) (row : Fin n) :
    tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j row =
      (sys.A0 *ᵥ tubeVertex X0 z_cur α_cur j) row +
        (sys.B0 *ᵥ tubeInputVertex X0 K z_cur x_bar α_cur v j) row - z_next row := rfl

/-- Semantic robust state-tube conditions over horizon `N`: initial state containment
$x_k \in \mathbb{X}_{0|k}$, stagewise state-input constraint satisfaction across
$\mathbb{X}_{l|k}$, and robust set-dynamics containment across all $\theta \in \Theta_k$ and
$w \in \mathbb{W}$. -/
def SatisfiesRobustTubeSemantics (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ) : Prop :=
  x_k ∈ X0.homotheticSet (z 0) (α 0) ∧
    (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
      (x, affineControlLaw K (x_bar l.castSucc) (v l) x) ∈ sys.constraintSet) ∧
    (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
      ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
        sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
          X0.homotheticSet (z l.succ) (α l.succ))
lemma satisfiesRobustTubeSemantics_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ) :
    SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v =
      (x_k ∈ X0.homotheticSet (z 0) (α 0) ∧
        (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
          (x, affineControlLaw K (x_bar l.castSucc) (v l) x) ∈ sys.constraintSet) ∧
        (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
          ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
            sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
              X0.homotheticSet (z l.succ) (α l.succ))) := rfl
@[simp, grind =] lemma satisfiesRobustTubeSemantics_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ} :
    SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v ↔
      x_k ∈ X0.homotheticSet (z 0) (α 0) ∧
        (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
          (x, affineControlLaw K (x_bar l.castSucc) (v l) x) ∈ sys.constraintSet) ∧
        (∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
          ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
            sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
              X0.homotheticSet (z l.succ) (α l.succ)) := Iff.rfl

/-- Affine linear-programming dual constraints for the robust state tube with entrywise
nonnegative Lagrange multiplier matrices $\Lambda_{l|k}^j \in \mathbb{R}_{\ge 0}^{n_x \times
n_\theta}$. -/
def SatisfiesRobustTubeLP (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ l : Fin N, ∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ l j r c) ∧
    (∀ l : Fin N, (sys.F + sys.G * K) *ᵥ z l.castSucc + sys.G *ᵥ v l -
      (sys.G * K) *ᵥ x_bar l.castSucc + α l.castSucc • supportFBar sys X0 K ≤ 1) ∧
    (-X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k) ∧
    (∀ l : Fin N, ∀ j : Fin q,
      Λ l j *ᵥ h_θ_k + X0.H_x *ᵥ tubeResidualVertex sys X0 K (z l.castSucc) (z l.succ)
        (x_bar l.castSucc) (α l.castSucc) (v l) j - α l.succ • 1 ≤ -supportWBar sys X0) ∧
    (∀ l : Fin N, ∀ j : Fin q, X0.H_x * tubeRegressorVertex sys X0 K (z l.castSucc)
      (x_bar l.castSucc) (α l.castSucc) (v l) j = Λ l j * sys.H_θ)
lemma satisfiesRobustTubeLP_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k x_bar z α v Λ =
      ((∀ l : Fin N, ∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ l j r c) ∧
        (∀ l : Fin N, (sys.F + sys.G * K) *ᵥ z l.castSucc + sys.G *ᵥ v l -
          (sys.G * K) *ᵥ x_bar l.castSucc + α l.castSucc • supportFBar sys X0 K ≤ 1) ∧
        (-X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ l j *ᵥ h_θ_k + X0.H_x *ᵥ tubeResidualVertex sys X0 K (z l.castSucc) (z l.succ)
            (x_bar l.castSucc) (α l.castSucc) (v l) j - α l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q, X0.H_x * tubeRegressorVertex sys X0 K (z l.castSucc)
          (x_bar l.castSucc) (α l.castSucc) (v l) j = Λ l j * sys.H_θ)) := rfl
@[simp, grind =] lemma satisfiesRobustTubeLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    {Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k x_bar z α v Λ ↔
      (∀ l : Fin N, ∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ l j r c) ∧
        (∀ l : Fin N, (sys.F + sys.G * K) *ᵥ z l.castSucc + sys.G *ᵥ v l -
          (sys.G * K) *ᵥ x_bar l.castSucc + α l.castSucc • supportFBar sys X0 K ≤ 1) ∧
        (-X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ l j *ᵥ h_θ_k + X0.H_x *ᵥ tubeResidualVertex sys X0 K (z l.castSucc) (z l.succ)
            (x_bar l.castSucc) (α l.castSucc) (v l) j - α l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q, X0.H_x * tubeRegressorVertex sys X0 K (z l.castSucc)
          (x_bar l.castSucc) (α l.castSucc) (v l) j = Λ l j * sys.H_θ) := Iff.rfl

private lemma convex_preimage_affine {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℝ)
    (b : Fin d₂ → ℝ) {S : Set (Fin d₂ → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ {x : Fin d₁ → ℝ | M *ᵥ x + b ∈ S} := by
  let f : (Fin d₁ → ℝ) →ᵃ[ℝ] (Fin d₂ → ℝ) :=
    M.mulVecLin.toAffineMap + AffineMap.const ℝ (Fin d₁ → ℝ) b
  have hf : {x : Fin d₁ → ℝ | M *ᵥ x + b ∈ S} = f ⁻¹' S := by ext x; simp [f]
  rw [hf]; exact hS.affine_preimage f

private lemma forall_mem_homotheticSet_constraintSet_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    (z x_bar : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) (v : Fin m → ℝ) :
    (∀ x ∈ X0.homotheticSet z α, (x, affineControlLaw K x_bar v x) ∈ sys.constraintSet) ↔
      (sys.F + sys.G * K) *ᵥ z + sys.G *ᵥ v - (sys.G * K) *ᵥ x_bar +
        α • supportFBar sys X0 K ≤ 1 := by
  have hexp : ∀ y : Fin n → ℝ,
      sys.F *ᵥ (z + α • y) + sys.G *ᵥ affineControlLaw K x_bar v (z + α • y) =
        ((sys.F + sys.G * K) *ᵥ z + sys.G *ᵥ v - (sys.G * K) *ᵥ x_bar) +
          α • ((sys.F + sys.G * K) *ᵥ y) := fun y ↦ by
    ext i; simp only [affineControlLaw_apply, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h i
    have hbase_eq : ∀ y : Fin n → ℝ,
        (sys.F *ᵥ (z + α • y) + sys.G *ᵥ affineControlLaw K x_bar v (z + α • y)) i =
          ((sys.F + sys.G * K) *ᵥ z + sys.G *ᵥ v - (sys.G * K) *ᵥ x_bar) i +
            α * ((sys.F + sys.G * K) *ᵥ y) i := fun y ↦ by rw [hexp y]; rfl
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hz : (sys.F *ᵥ (z + (0 : ℝ) • (0 : Fin n → ℝ)) +
          sys.G *ᵥ affineControlLaw K x_bar v (z + (0 : ℝ) • 0)) i ≤ 1 := by
        simpa using h z (X0.center_mem_homotheticSet z 0) i
      rw [hbase_eq 0, zero_mul, add_zero] at hz; simpa using hz
    · set b_i := ((sys.F + sys.G * K) *ᵥ z + sys.G *ᵥ v - (sys.G * K) *ᵥ x_bar) i
      have hall : ∀ y ∈ X0.halfspaceSet, ((sys.F + sys.G * K) *ᵥ y) i ≤ (1 - b_i) / α := by
        intro y hy
        have hy_c : (sys.F *ᵥ (z + α • y) + sys.G *ᵥ affineControlLaw K x_bar v (z + α • y)) i ≤
            1 := h (z + α • y) ⟨y, hy, rfl⟩ i
        rw [hbase_eq y, mul_comm α] at hy_c; exact (le_div_iff₀ hα_pos).mpr (by linarith)
      have hsup := (forall_mem_halfspaceSet_le_iff_supportFBar_le sys hX0 K i
        ((1 - b_i) / α)).mp hall
      have hmul := (le_div_iff₀ hα_pos).mp hsup
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      change b_i + α * supportFBar sys X0 K i ≤ 1; rw [mul_comm α]; linarith
  · intro hle x hx i
    rcases X0.mem_homotheticSet_iff.mp hx with ⟨y, hy, rfl⟩
    change (sys.F *ᵥ (z + α • y) + sys.G *ᵥ affineControlLaw K x_bar v (z + α • y)) i ≤ 1
    rw [hexp y]
    have hmul := mul_le_mul_of_nonneg_left (le_supportFBar sys hX0 K hy i) hα
    have hi := hle i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hi ⊢; linarith

private lemma forall_mem_homotheticSet_step_mem_iff_exists_dual
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) {h_θ_k : Fin n_θ → ℝ} (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_cur z_next x_bar : Fin n → ℝ)
    (α_cur : ℝ) {α_next : ℝ} (hα_next : 0 ≤ α_next) (v : Fin m → ℝ) :
    (∀ x ∈ X0.homotheticSet z_cur α_cur, ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
        sys.step θ x (affineControlLaw K x_bar v x) w ∈ X0.homotheticSet z_next α_next) ↔
      ∃ Λ : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
        (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ j r c) ∧
        (∀ j : Fin q,
          Λ j *ᵥ h_θ_k + X0.H_x *ᵥ tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j -
            α_next • 1 ≤ -supportWBar sys X0) ∧
        (∀ j : Fin q,
          X0.H_x * tubeRegressorVertex sys X0 K z_cur x_bar α_cur v j = Λ j * sys.H_θ) := by
  have hconv_iff :
      (∀ x ∈ X0.homotheticSet z_cur α_cur, ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
          sys.step θ x (affineControlLaw K x_bar v x) w ∈ X0.homotheticSet z_next α_next) ↔
        ∀ j : Fin q, ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
          sys.step θ (tubeVertex X0 z_cur α_cur j)
            (tubeInputVertex X0 K z_cur x_bar α_cur v j) w ∈ X0.homotheticSet z_next α_next := by
    refine ⟨fun h j θ hθ w hw ↦
      h _ (X0.translated_vertex_mem_homotheticSet hX0 z_cur α_cur j) θ hθ w hw, ?_⟩
    intro h x hx θ hθ w hw; rw [X0.homotheticSet_eq_convexHull_vertices hX0] at hx
    let b : Fin n → ℝ :=
      -sys.closedLoopMat K θ *ᵥ x_bar + sys.stateMat θ *ᵥ x_bar + sys.inputMat θ *ᵥ v + w
    have haff : ∀ y : Fin n → ℝ,
        sys.step θ y (affineControlLaw K x_bar v y) w = sys.closedLoopMat K θ *ᵥ y + b := by
      intro y; rw [sys.step_affineControlLaw]; ext i
      simp only [b, Matrix.mulVec_sub, Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    have hconv_pre :=
      convex_preimage_affine (sys.closedLoopMat K θ) b (X0.convex_homotheticSet z_next α_next)
    have hsub : Set.range (fun j : Fin q ↦ z_cur + α_cur • X0.vertices j) ⊆
        {y : Fin n → ℝ | sys.closedLoopMat K θ *ᵥ y + b ∈ X0.homotheticSet z_next α_next} := by
      rintro _ ⟨j, rfl⟩
      change sys.closedLoopMat K θ *ᵥ tubeVertex X0 z_cur α_cur j + b ∈
        X0.homotheticSet z_next α_next
      rw [← haff]; exact h j θ hθ w hw
    have hmem := convexHull_min hsub hconv_pre hx
    change sys.closedLoopMat K θ *ᵥ x + b ∈ X0.homotheticSet z_next α_next at hmem
    rwa [← haff] at hmem
  rw [hconv_iff]
  have hvertex_iff : ∀ j : Fin q,
      (∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
          sys.step θ (tubeVertex X0 z_cur α_cur j)
            (tubeInputVertex X0 K z_cur x_bar α_cur v j) w ∈ X0.homotheticSet z_next α_next) ↔
        ∃ Λ_j : Matrix (Fin n_x) (Fin n_θ) ℝ,
          (∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_j r c) ∧
          (Λ_j *ᵥ h_θ_k + X0.H_x *ᵥ tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j -
            α_next • 1 ≤ -supportWBar sys X0) ∧
          (X0.H_x * tubeRegressorVertex sys X0 K z_cur x_bar α_cur v j = Λ_j * sys.H_θ) := by
    intro j
    let x_j := tubeVertex X0 z_cur α_cur j
    let u_j := tubeInputVertex X0 K z_cur x_bar α_cur v j
    let D_j := tubeRegressorVertex sys X0 K z_cur x_bar α_cur v j
    let d_j := tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j
    have hstep_sub : ∀ (θ : Fin p → ℝ) (w : Fin n → ℝ),
        sys.step θ x_j u_j w - z_next = d_j + D_j *ᵥ θ + w := fun θ w ↦ by
      rw [sys.step_def, ← sys.nominal_add_regressorMat_mulVec x_j u_j θ]; dsimp [D_j, d_j]
      rw [tubeRegressorVertex_def, tubeResidualVertex_def, sys.nominalResidual_def]; abel
    have hw_iff :
        (∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
            sys.step θ x_j u_j w ∈ X0.homotheticSet z_next α_next) ↔
          ∀ θ ∈ Matrix.matrixPolyhedron sys.H_θ h_θ_k,
            (X0.H_x * D_j) *ᵥ θ + (X0.H_x *ᵥ d_j - α_next • 1) ≤ -supportWBar sys X0 := by
      rw [← sys.paramSetOf_def]; refine forall₂_congr fun θ _ ↦ ?_
      simp_rw [X0.mem_homotheticSet_iff_halfspace hX0 hα_next, hstep_sub θ]
      constructor
      · intro hw_all r
        have hw_r : ∀ w ∈ sys.disturbanceSet,
            (X0.H_x *ᵥ w) r ≤ α_next - (X0.H_x *ᵥ d_j + (X0.H_x * D_j) *ᵥ θ) r := fun w hw ↦ by
          have hr := hw_all w hw r
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec] at hr
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hr ⊢
          linarith
        have hsup := (forall_mem_disturbanceSet_le_iff_supportWBar_le hw_ne hw_comp X0 r _).mp hw_r
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.one_apply, mul_one] at hsup ⊢; linarith
      · intro hsup w hw r
        have hw_r := le_supportWBar hw_comp X0 hw r
        have hr := hsup r; rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.one_apply, mul_one] at hr ⊢; linarith
    rw [hw_iff]
    have hne_mp : (Matrix.matrixPolyhedron sys.H_θ h_θ_k).Nonempty := by rwa [← sys.paramSetOf_def]
    rw [Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_iff hne_mp (X0.H_x * D_j)
      (X0.H_x *ᵥ d_j - α_next • 1) (-supportWBar sys X0)]
    refine exists_congr fun Λ_j ↦ and_congr_right fun _ ↦ ?_; rw [← add_sub_assoc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ ↦ ⟨h1.symm, h2⟩⟩
  simp_rw [hvertex_iff]; constructor
  · intro hall; choose Λ h1 h2 h3 using hall; exact ⟨Λ, h1, h2, h3⟩
  · rintro ⟨Λ, h1, h2, h3⟩ j; exact ⟨Λ j, h1 j, h2 j, h3 j⟩

/-- **Exact LP strong-duality reformulation of robust state-tube constraints and set dynamics**:
for nonnegative tube scalings $\alpha_{l|k} \ge 0$, `SatisfiesRobustTubeSemantics` holds if and
only if there exist entrywise nonnegative dual multiplier matrices $\Lambda_{l|k}^j$ satisfying
`SatisfiesRobustTubeLP`. -/
theorem robustTubeSemantics_iff_exists_dual
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) {h_θ_k : Fin n_θ → ℝ} (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (K : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x_k : Fin n → ℝ)
    (x_bar z : Fin (N + 1) → Fin n → ℝ) {α : Fin (N + 1) → ℝ}
    (hα : ∀ l : Fin (N + 1), 0 ≤ α l) (v : Fin N → Fin m → ℝ) :
    SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v ↔
      ∃ Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k x_bar z α v Λ := by
  have hx0_iff :
      x_k ∈ X0.homotheticSet (z 0) (α 0) ↔ -X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k := by
    rw [X0.mem_homotheticSet_iff_halfspace hX0 (hα 0)]
    simp only [Matrix.mulVec_sub, Matrix.neg_mulVec, Pi.le_def, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [satisfiesRobustTubeSemantics_iff, hx0_iff]
  have hc_iff := forall_congr' fun l : Fin N ↦
    forall_mem_homotheticSet_constraintSet_iff (sys := sys) hX0 K
      (z l.castSucc) (x_bar l.castSucc) (hα l.castSucc) (v l)
  have hd_iff := forall_congr' fun l : Fin N ↦ forall_mem_homotheticSet_step_mem_iff_exists_dual
    hX0 hθ_ne hw_ne hw_comp K (z l.castSucc) (z l.succ) (x_bar l.castSucc) (α l.castSucc)
    (hα l.succ) (v l)
  rw [hc_iff, hd_iff]
  constructor
  · rintro ⟨hx0, hc, hd⟩; choose Λ hΛ_nn hΛ_ineq hΛ_eq using hd
    exact ⟨Λ, hΛ_nn, hc, hx0, hΛ_ineq, hΛ_eq⟩
  · rintro ⟨Λ, hΛ_nn, hc, hx0, hΛ_ineq, hΛ_eq⟩
    exact ⟨hx0, hc, fun l ↦ ⟨Λ l, hΛ_nn l, hΛ_ineq l, hΛ_eq l⟩⟩

/-- Initial-step constraint satisfaction corollary: when `0 < N` and `SatisfiesRobustTubeSemantics`
holds, the applied control input at `x_k` satisfies `(x_k, u_k) ∈ sys.constraintSet`. -/
theorem SatisfiesRobustTubeSemantics.initial_mem_constraintSet
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    (htube : SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v) (hN : 0 < N) :
    (x_k, affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k) ∈ sys.constraintSet := by
  have hcast0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := by ext; rfl
  simpa [hcast0] using htube.2.1 ⟨0, hN⟩ x_k (hcast0.symm ▸ htube.1)

/-- One-step tube reachability corollary: when `0 < N` and `SatisfiesRobustTubeSemantics` holds,
for any `θ_star ∈ sys.paramSetOf h_θ_k` and `w₀ ∈ sys.disturbanceSet`, the successor state lies in
`X0.homotheticSet (z ⟨1, Nat.succ_lt_succ hN⟩) (α ⟨1, Nat.succ_lt_succ hN⟩)`. -/
theorem SatisfiesRobustTubeSemantics.step_zero_mem_homotheticSet
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    (htube : SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v) (hN : 0 < N)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ sys.paramSetOf h_θ_k)
    {w₀ : Fin n → ℝ} (hw₀ : w₀ ∈ sys.disturbanceSet) :
    sys.step θ_star x_k (affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k) w₀ ∈
      X0.homotheticSet (z ⟨1, Nat.succ_lt_succ hN⟩) (α ⟨1, Nat.succ_lt_succ hN⟩) := by
  have hcast0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := by ext; rfl
  have hsucc0 : (⟨0, hN⟩ : Fin N).succ = ⟨1, Nat.succ_lt_succ hN⟩ := by ext; rfl
  simpa [hcast0, hsucc0] using htube.2.2 ⟨0, hN⟩ x_k (hcast0.symm ▸ htube.1) θ_star hθ w₀ hw₀

/-- Multi-step tube reachability along `closedLoopTraj` over `l : Fin (N + 1)`. -/
theorem SatisfiesRobustTubeSemantics.closedLoopTraj_mem_homotheticSet
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    (htube : SatisfiesRobustTubeSemantics sys X0 K N x_k h_θ_k x_bar z α v)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ sys.paramSetOf h_θ_k)
    {w : ℕ → Fin n → ℝ} (hw : ∀ t < N, w t ∈ sys.disturbanceSet)
    {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    (hπ : ∀ l : Fin N, π l.val = affineControlLaw K (x_bar l.castSucc) (v l))
    (l : Fin (N + 1)) :
    sys.closedLoopTraj θ_star π w x_k l.val ∈ X0.homotheticSet (z l) (α l) := by
  induction l using Fin.induction with
  | zero => simpa using htube.1
  | succ l ih =>
    rw [Fin.val_succ, sys.closedLoopTraj_succ, hπ l]
    exact htube.2.2 l _ ih θ_star hθ (w l.val) (hw l.val l.isLt)

private lemma nonneg_mulVec_mono {d₁ d₂ : ℕ} {M : Matrix (Fin d₁) (Fin d₂) ℝ}
    (hM : ∀ r c, 0 ≤ M r c) {h₁ h₂ : Fin d₂ → ℝ} (hle : h₁ ≤ h₂) :
    M *ᵥ h₁ ≤ M *ᵥ h₂ := fun r ↦ by
  change ∑ c : Fin d₂, M r c * h₁ c ≤ ∑ c : Fin d₂, M r c * h₂ c
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hle c) (hM r c)

/-- Parameter-bound shrink persistence for `SatisfiesRobustTubeLP`: tightening `h_θ_next ≤ h_θ_k`
preserves feasibility with the exact same multiplier family `Λ`. -/
theorem SatisfiesRobustTubeLP.mono_paramBound
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} {x_k : Fin n → ℝ} {h_θ_next h_θ_k : Fin n_θ → ℝ}
    {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    {Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hlp : SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k x_bar z α v Λ)
    (hle : h_θ_next ≤ h_θ_k) :
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_next x_bar z α v Λ := by
  rcases hlp with ⟨hnn, hc, hx0, hineq, heq⟩
  refine ⟨hnn, hc, hx0, fun l j r ↦ ?_, heq⟩
  have hmono := nonneg_mulVec_mono (hnn l j) hle r
  have hr := hineq l j r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith

end RobustStateTube

/-! ### 2. Robust invariance and offline terminal set design (Section II.D.1) -/

namespace UncertainLinearSystem

variable {n m p n_y n_θ n_w n_c : ℕ} (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)

/-- Robust positive invariance of a state set `S` for `sys` under feedback policy `π` across all
parameters `θ ∈ Θ_set` and disturbances `w ∈ sys.disturbanceSet`, enforcing joint state-input
constraints `(x, π x) ∈ sys.constraintSet`. -/
def IsRobustlyInvariantFor (Θ_set : Set (Fin p → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, (x, π x) ∈ sys.constraintSet ∧
    ∀ θ ∈ Θ_set, ∀ w ∈ sys.disturbanceSet, sys.step θ x (π x) w ∈ S
lemma isRobustlyInvariantFor_def (Θ_set : Set (Fin p → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ))
    (S : Set (Fin n → ℝ)) :
    sys.IsRobustlyInvariantFor Θ_set π S =
      (∀ x ∈ S, (x, π x) ∈ sys.constraintSet ∧
        ∀ θ ∈ Θ_set, ∀ w ∈ sys.disturbanceSet, sys.step θ x (π x) w ∈ S) := rfl
@[simp, grind =] lemma isRobustlyInvariantFor_iff {Θ_set : Set (Fin p → ℝ)}
    {π : (Fin n → ℝ) → (Fin m → ℝ)} {S : Set (Fin n → ℝ)} :
    sys.IsRobustlyInvariantFor Θ_set π S ↔
      ∀ x ∈ S, (x, π x) ∈ sys.constraintSet ∧
        ∀ θ ∈ Θ_set, ∀ w ∈ sys.disturbanceSet, sys.step θ x (π x) w ∈ S := Iff.rfl

/-- Robust positive invariance of `S` across the initial parameter set `sys.paramSet`. -/
def IsRobustlyInvariant (π : (Fin n → ℝ) → (Fin m → ℝ)) (S : Set (Fin n → ℝ)) : Prop :=
  sys.IsRobustlyInvariantFor sys.paramSet π S
lemma isRobustlyInvariant_def (π : (Fin n → ℝ) → (Fin m → ℝ)) (S : Set (Fin n → ℝ)) :
    sys.IsRobustlyInvariant π S = sys.IsRobustlyInvariantFor sys.paramSet π S := rfl
@[simp, grind =] lemma isRobustlyInvariant_iff {π : (Fin n → ℝ) → (Fin m → ℝ)}
    {S : Set (Fin n → ℝ)} :
    sys.IsRobustlyInvariant π S ↔ sys.IsRobustlyInvariantFor sys.paramSet π S := Iff.rfl

/-- Exact bridge from `UncertainLinearSystem.IsRobustlyInvariantFor` to
`Dynamics.IsRobustPositiveInvariantSet` over `Θ_set ×ˢ sys.disturbanceSet`. -/
theorem isRobustlyInvariantFor_iff_isRobustPositiveInvariantSet
    (Θ_set : Set (Fin p → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ)) (S : Set (Fin n → ℝ)) :
    sys.IsRobustlyInvariantFor Θ_set π S ↔
      Dynamics.IsRobustPositiveInvariantSet
        (fun x (θw : (Fin p → ℝ) × (Fin n → ℝ)) ↦ sys.step θw.1 x (π x) θw.2)
        {x | (x, π x) ∈ sys.constraintSet} (Θ_set ×ˢ sys.disturbanceSet) S := by
  rw [isRobustlyInvariantFor_iff, Dynamics.isRobustPositiveInvariantSet_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ⟨θ, w⟩ ⟨hθ, hw⟩ ↦ (h x hx).2 θ hθ w hw⟩,
    fun ⟨hsub, hstep⟩ x hx ↦ ⟨hsub hx, fun θ hθ w hw ↦ hstep x hx (θ, w) ⟨hθ, hw⟩⟩⟩

/-- Exact bridge from `UncertainLinearSystem.IsRobustlyInvariant` to
`Dynamics.IsRobustPositiveInvariantSet` over `sys.paramSet ×ˢ sys.disturbanceSet`. -/
theorem isRobustlyInvariant_iff_isRobustPositiveInvariantSet
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (S : Set (Fin n → ℝ)) :
    sys.IsRobustlyInvariant π S ↔
      Dynamics.IsRobustPositiveInvariantSet
        (fun x (θw : (Fin p → ℝ) × (Fin n → ℝ)) ↦ sys.step θw.1 x (π x) θw.2)
        {x | (x, π x) ∈ sys.constraintSet} (sys.paramSet ×ˢ sys.disturbanceSet) S :=
  sys.isRobustlyInvariantFor_iff_isRobustPositiveInvariantSet sys.paramSet π S

/-- Shrinking the parameter set `Θ₁ ⊆ Θ₂` preserves `IsRobustlyInvariantFor`. -/
theorem IsRobustlyInvariantFor.mono_paramSet {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {Θ₁ Θ₂ : Set (Fin p → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)} {S : Set (Fin n → ℝ)}
    (hsub : Θ₁ ⊆ Θ₂) (hinv : sys.IsRobustlyInvariantFor Θ₂ π S) :
    sys.IsRobustlyInvariantFor Θ₁ π S :=
  fun x hx ↦ ⟨(hinv x hx).1, fun θ hθ w hw ↦ (hinv x hx).2 θ (hsub hθ) w hw⟩

end UncertainLinearSystem

export UncertainLinearSystem
  (IsRobustlyInvariantFor IsRobustlyInvariant
   isRobustlyInvariantFor_iff_isRobustPositiveInvariantSet
   isRobustlyInvariant_iff_isRobustPositiveInvariantSet)

section OfflineTerminalSet

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Offline terminal quadratic-program objective
$\|\tilde{x} - \bar{x}\|_2^2 + \|\tilde{u} - \bar{u}\|_2^2 - \xi \tilde{\alpha}$. -/
noncomputable def offlineTerminalObj (ξ : ℝ) (x_tilde x_bar : Fin n → ℝ)
    (u_tilde u_bar : Fin m → ℝ) (α_tilde : ℝ) : ℝ :=
  ‖WithLp.toLp 2 (x_tilde - x_bar)‖ ^ 2 + ‖WithLp.toLp 2 (u_tilde - u_bar)‖ ^ 2 - ξ * α_tilde
lemma offlineTerminalObj_def (ξ : ℝ) (x_tilde x_bar : Fin n → ℝ)
    (u_tilde u_bar : Fin m → ℝ) (α_tilde : ℝ) :
    offlineTerminalObj ξ x_tilde x_bar u_tilde u_bar α_tilde =
      ‖WithLp.toLp 2 (x_tilde - x_bar)‖ ^ 2 +
        ‖WithLp.toLp 2 (u_tilde - u_bar)‖ ^ 2 - ξ * α_tilde := rfl
@[simp, grind =] lemma offlineTerminalObj_apply (ξ : ℝ) (x_tilde x_bar : Fin n → ℝ)
    (u_tilde u_bar : Fin m → ℝ) (α_tilde : ℝ) :
    offlineTerminalObj ξ x_tilde x_bar u_tilde u_bar α_tilde =
      ‖WithLp.toLp 2 (x_tilde - x_bar)‖ ^ 2 +
        ‖WithLp.toLp 2 (u_tilde - u_bar)‖ ^ 2 - ξ * α_tilde := rfl

/-- Repaired offline terminal QP constraint predicate including the center subtraction `- x_tilde`
in the vertex invariance inequalities across `θ_verts` and `X0.vertices`. -/
def SatisfiesOfflineTerminalConstraints (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ}
    (θ_verts : Fin q_θ → Fin p → ℝ) (r_term : Fin n_y → ℝ) (θ_bar_0 : Fin p → ℝ)
    (x_tilde x_bar : Fin n → ℝ) (u_tilde u_bar : Fin m → ℝ) (α_tilde : ℝ) : Prop :=
  0 ≤ α_tilde ∧ sys.IsTerminalSetpoint θ_bar_0 x_bar u_bar r_term ∧
    (∀ j : Fin q, sys.F *ᵥ (x_tilde + α_tilde • X0.vertices j) +
      sys.G *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) ≤ 1) ∧
    (∀ i : Fin q_θ, ∀ j : Fin q,
      X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
        sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) - x_tilde) +
        supportWBar sys X0 ≤ α_tilde • 1)
lemma satisfiesOfflineTerminalConstraints_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ}
    (θ_verts : Fin q_θ → Fin p → ℝ) (r_term : Fin n_y → ℝ) (θ_bar_0 : Fin p → ℝ)
    (x_tilde x_bar : Fin n → ℝ) (u_tilde u_bar : Fin m → ℝ) (α_tilde : ℝ) :
    SatisfiesOfflineTerminalConstraints sys X0 K θ_verts r_term θ_bar_0
        x_tilde x_bar u_tilde u_bar α_tilde =
      (0 ≤ α_tilde ∧ sys.IsTerminalSetpoint θ_bar_0 x_bar u_bar r_term ∧
        (∀ j : Fin q, sys.F *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.G *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) ≤ 1) ∧
        (∀ i : Fin q_θ, ∀ j : Fin q,
          X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
            sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) - x_tilde) +
            supportWBar sys X0 ≤ α_tilde • 1)) := rfl
@[simp, grind =] lemma satisfiesOfflineTerminalConstraints_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {q_θ : ℕ} {θ_verts : Fin q_θ → Fin p → ℝ}
    {r_term : Fin n_y → ℝ} {θ_bar_0 : Fin p → ℝ}
    {x_tilde x_bar : Fin n → ℝ} {u_tilde u_bar : Fin m → ℝ} {α_tilde : ℝ} :
    SatisfiesOfflineTerminalConstraints sys X0 K θ_verts r_term θ_bar_0
        x_tilde x_bar u_tilde u_bar α_tilde ↔
      0 ≤ α_tilde ∧ sys.IsTerminalSetpoint θ_bar_0 x_bar u_bar r_term ∧
        (∀ j : Fin q, sys.F *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.G *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) ≤ 1) ∧
        (∀ i : Fin q_θ, ∀ j : Fin q,
          X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
            sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) - x_tilde) +
            supportWBar sys X0 ≤ α_tilde • 1) := Iff.rfl

/-- Literal unshifted offline terminal vertex inequality omitting `- x_tilde` inside `H_x(...)`. -/
def SatisfiesLiteralOfflineTerminalIneq (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ}
    (θ_verts : Fin q_θ → Fin p → ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ)
    (α_tilde : ℝ) : Prop :=
  ∀ i : Fin q_θ, ∀ j : Fin q,
    X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
      sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j))) +
      supportWBar sys X0 ≤ α_tilde • 1
lemma satisfiesLiteralOfflineTerminalIneq_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ}
    (θ_verts : Fin q_θ → Fin p → ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ)
    (α_tilde : ℝ) :
    SatisfiesLiteralOfflineTerminalIneq sys X0 K θ_verts x_tilde u_tilde α_tilde =
      (∀ i : Fin q_θ, ∀ j : Fin q,
        X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j))) +
          supportWBar sys X0 ≤ α_tilde • 1) := rfl
@[simp, grind =] lemma satisfiesLiteralOfflineTerminalIneq_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {q_θ : ℕ} {θ_verts : Fin q_θ → Fin p → ℝ}
    {x_tilde : Fin n → ℝ} {u_tilde : Fin m → ℝ} {α_tilde : ℝ} :
    SatisfiesLiteralOfflineTerminalIneq sys X0 K θ_verts x_tilde u_tilde α_tilde ↔
      ∀ i : Fin q_θ, ∀ j : Fin q,
        X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j))) +
          supportWBar sys X0 ≤ α_tilde • 1 := Iff.rfl

private lemma affineControlLaw_translated_eq (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde v : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ) :
    affineControlLaw K x_tilde u_tilde (x_tilde + α_tilde • v) =
      u_tilde + α_tilde • (K *ᵥ v) := by
  rw [affineControlLaw_apply, add_sub_cancel_left, Matrix.mulVec_smul, add_comm]

private lemma forall_mem_homotheticSet_constraintSet_of_vertices
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (hc_vert : ∀ j : Fin q,
      sys.F *ᵥ (x_tilde + α_tilde • X0.vertices j) +
        sys.G *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) ≤ 1) :
    ∀ x ∈ X0.homotheticSet x_tilde α_tilde,
      (x, affineControlLaw K x_tilde u_tilde x) ∈ sys.constraintSet := by
  intro x hx; rw [X0.homotheticSet_eq_convexHull_vertices hX0] at hx
  let π := affineControlLaw K x_tilde u_tilde
  let f_xu : (Fin n → ℝ) →ᵃ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) :=
    (LinearMap.id.prod K.mulVecLin).toAffineMap +
      AffineMap.const ℝ (Fin n → ℝ) (0, u_tilde - K *ᵥ x_tilde)
  have hf_xu : (fun y : Fin n → ℝ ↦ (y, π y)) = f_xu := by
    ext y idx; · simp [f_xu]
    · simp [f_xu, π, affineControlLaw_apply, Matrix.mulVec_sub]; ring
  have hconv_c : Convex ℝ {y : Fin n → ℝ | (y, π y) ∈ sys.constraintSet} := by
    have hpre : {y : Fin n → ℝ | (y, π y) ∈ sys.constraintSet} = f_xu ⁻¹' sys.constraintSet := by
      ext y; simp [← hf_xu]
    rw [hpre]; exact sys.convex_constraintSet.affine_preimage f_xu
  refine convexHull_min ?_ hconv_c hx; rintro _ ⟨j, rfl⟩
  change (x_tilde + α_tilde • X0.vertices j, π (x_tilde + α_tilde • X0.vertices j)) ∈
    sys.constraintSet
  rw [sys.mem_constraintSet_iff]; dsimp only [π]; rw [affineControlLaw_translated_eq]
  exact hc_vert j

/-- **Offline terminal robust invariance equivalence**: when `sys.paramSet` is the convex hull of
`θ_verts`, `X0.homotheticSet x_tilde α_tilde` is robustly invariant under
`affineControlLaw K x_tilde u_tilde` if and only if the vertex state-input constraint and repaired
vertex invariance inequalities hold. -/
theorem isRobustlyInvariant_homotheticSet_iff_offline_vertex_bounds
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ}
    (θ_verts : Fin q_θ → Fin p → ℝ) (hΘ : sys.paramSet = convexHull ℝ (Set.range θ_verts))
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) {α_tilde : ℝ} (hα : 0 ≤ α_tilde) :
    sys.IsRobustlyInvariant (affineControlLaw K x_tilde u_tilde)
        (X0.homotheticSet x_tilde α_tilde) ↔
      (∀ j : Fin q,
        sys.F *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.G *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) ≤ 1) ∧
      (∀ i : Fin q_θ, ∀ j : Fin q,
        X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j)) - x_tilde) +
          supportWBar sys X0 ≤ α_tilde • 1) := by
  let π := affineControlLaw K x_tilde u_tilde
  constructor
  · intro hinv; refine ⟨fun j ↦ ?_, fun i j r ↦ ?_⟩
    · have hj := (hinv _ (X0.translated_vertex_mem_homotheticSet hX0 x_tilde α_tilde j)).1
      rw [sys.mem_constraintSet_iff] at hj; dsimp only [π] at hj
      rwa [affineControlLaw_translated_eq] at hj
    · have hθ_i : θ_verts i ∈ sys.paramSet := by
        rw [hΘ]; exact subset_convexHull ℝ (Set.range θ_verts) ⟨i, rfl⟩
      let x_j := x_tilde + α_tilde • X0.vertices j
      let u_j := u_tilde + α_tilde • (K *ᵥ X0.vertices j)
      have hu_j := affineControlLaw_translated_eq K x_tilde (X0.vertices j) u_tilde α_tilde
      have hw_all : ∀ w ∈ sys.disturbanceSet, (X0.H_x *ᵥ w) r ≤ α_tilde -
          (X0.H_x *ᵥ (sys.stateMat (θ_verts i) *ᵥ x_j +
            sys.inputMat (θ_verts i) *ᵥ u_j - x_tilde)) r := fun w hw ↦ by
        have hstep := (hinv x_j
          (X0.translated_vertex_mem_homotheticSet hX0 x_tilde α_tilde j)).2 (θ_verts i) hθ_i w hw
        rw [X0.mem_homotheticSet_iff_halfspace hX0 hα, hu_j, sys.step_def] at hstep
        have heq_sub : sys.stateMat (θ_verts i) *ᵥ x_j + sys.inputMat (θ_verts i) *ᵥ u_j + w -
            x_tilde = (sys.stateMat (θ_verts i) *ᵥ x_j + sys.inputMat (θ_verts i) *ᵥ u_j -
              x_tilde) + w := by abel
        rw [heq_sub, Matrix.mulVec_add] at hstep; have hr := hstep r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hr; linarith
      have hsup := (forall_mem_disturbanceSet_le_iff_supportWBar_le hw_ne hw_comp X0 r _).mp hw_all
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
      dsimp only [x_j, u_j] at hsup; linarith
  · rintro ⟨hc_vert, hinv_vert⟩
    have hc_all := forall_mem_homotheticSet_constraintSet_of_vertices hX0 K x_tilde u_tilde
      α_tilde hc_vert
    have hstep_θ_vert : ∀ (i : Fin q_θ) (w : Fin n → ℝ), w ∈ sys.disturbanceSet →
        ∀ x ∈ X0.homotheticSet x_tilde α_tilde,
          sys.step (θ_verts i) x (π x) w ∈ X0.homotheticSet x_tilde α_tilde := by
      intro i w hw x hx; rw [X0.homotheticSet_eq_convexHull_vertices hX0] at hx
      let b : Fin n → ℝ := -sys.closedLoopMat K (θ_verts i) *ᵥ x_tilde +
        sys.stateMat (θ_verts i) *ᵥ x_tilde + sys.inputMat (θ_verts i) *ᵥ u_tilde + w
      have haff : ∀ y : Fin n → ℝ,
          sys.step (θ_verts i) y (π y) w = sys.closedLoopMat K (θ_verts i) *ᵥ y + b := fun y ↦ by
        rw [sys.step_affineControlLaw]; ext idx; simp only [b, Matrix.mulVec_sub,
          Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      have hconv_x := convex_preimage_affine (sys.closedLoopMat K (θ_verts i)) b
        (X0.convex_homotheticSet x_tilde α_tilde)
      have hsub : Set.range (fun j : Fin q ↦ x_tilde + α_tilde • X0.vertices j) ⊆
          {y : Fin n → ℝ |
            sys.closedLoopMat K (θ_verts i) *ᵥ y + b ∈ X0.homotheticSet x_tilde α_tilde} := by
        rintro _ ⟨j, rfl⟩
        change sys.closedLoopMat K (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) + b ∈
          X0.homotheticSet x_tilde α_tilde
        rw [← haff, X0.mem_homotheticSet_iff_halfspace hX0 hα]; dsimp only [π]
        rw [affineControlLaw_translated_eq, sys.step_def]; intro r
        have hw_r := le_supportWBar hw_comp X0 hw r; have hij_r := hinv_vert i j r
        let v_ij := sys.stateMat (θ_verts i) *ᵥ (x_tilde + α_tilde • X0.vertices j) +
          sys.inputMat (θ_verts i) *ᵥ (u_tilde + α_tilde • (K *ᵥ X0.vertices j))
        have heq_sub : v_ij + w - x_tilde = (v_ij - x_tilde) + w := by abel
        change (X0.H_x *ᵥ (v_ij + w - x_tilde)) r ≤ (α_tilde • (1 : Fin n_x → ℝ)) r
        rw [heq_sub, Matrix.mulVec_add]
        dsimp only [v_ij] at hij_r ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hij_r ⊢
        linarith
      have hmem := convexHull_min hsub hconv_x hx
      change sys.closedLoopMat K (θ_verts i) *ᵥ x + b ∈ X0.homotheticSet x_tilde α_tilde at hmem
      rwa [← haff] at hmem
    intro x hx; refine ⟨hc_all x hx, fun θ hθ w hw ↦ ?_⟩; rw [hΘ] at hθ
    let b_θ : Fin n → ℝ := sys.A0 *ᵥ x + sys.B0 *ᵥ (π x) + w
    have haff_θ : ∀ θ' : Fin p → ℝ,
        sys.step θ' x (π x) w = sys.regressorMat x (π x) *ᵥ θ' + b_θ := fun θ' ↦ by
      rw [sys.step_def, ← sys.nominal_add_regressorMat_mulVec x (π x) θ']; dsimp [b_θ]; abel
    have hconv_θ := convex_preimage_affine (sys.regressorMat x (π x)) b_θ
      (X0.convex_homotheticSet x_tilde α_tilde)
    have hsub_θ : Set.range θ_verts ⊆ {θ' : Fin p → ℝ |
        sys.regressorMat x (π x) *ᵥ θ' + b_θ ∈ X0.homotheticSet x_tilde α_tilde} := by
      rintro _ ⟨i, rfl⟩
      change sys.regressorMat x (π x) *ᵥ θ_verts i + b_θ ∈ X0.homotheticSet x_tilde α_tilde
      rw [← haff_θ]; exact hstep_θ_vert i w hw x hx
    have hmem_θ := convexHull_min hsub_θ hconv_θ hθ
    change sys.regressorMat x (π x) *ᵥ θ + b_θ ∈ X0.homotheticSet x_tilde α_tilde at hmem_θ
    rwa [← haff_θ] at hmem_θ

/-- **Offline terminal set robust invariance**: if `SatisfiesOfflineTerminalConstraints` holds and
`sys.paramSet = convexHull ℝ (Set.range θ_verts)`, then `X0.homotheticSet x_tilde α_tilde` is
robustly invariant under `affineControlLaw K x_tilde u_tilde`. -/
theorem isRobustlyInvariant_of_satisfiesOfflineTerminalConstraints
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (hw_comp : IsCompact sys.disturbanceSet)
    (K : Matrix (Fin m) (Fin n) ℝ) {q_θ : ℕ} (θ_verts : Fin q_θ → Fin p → ℝ)
    (hΘ : sys.paramSet = convexHull ℝ (Set.range θ_verts))
    {r_term : Fin n_y → ℝ} {θ_bar_0 : Fin p → ℝ}
    {x_tilde x_bar : Fin n → ℝ} {u_tilde u_bar : Fin m → ℝ} {α_tilde : ℝ}
    (hoff : SatisfiesOfflineTerminalConstraints sys X0 K θ_verts r_term θ_bar_0
      x_tilde x_bar u_tilde u_bar α_tilde) :
    sys.IsRobustlyInvariant (affineControlLaw K x_tilde u_tilde)
      (X0.homotheticSet x_tilde α_tilde) := by
  by_cases hw_ne : sys.disturbanceSet.Nonempty
  · exact (isRobustlyInvariant_homotheticSet_iff_offline_vertex_bounds hX0 hw_ne hw_comp K
      θ_verts hΘ x_tilde u_tilde hoff.1).mpr ⟨hoff.2.2.1, hoff.2.2.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hw_ne
    exact fun x hx ↦ ⟨forall_mem_homotheticSet_constraintSet_of_vertices hX0 K x_tilde u_tilde
      α_tilde hoff.2.2.1 x hx, fun _ _ w hw ↦ by rw [hw_ne] at hw; exact False.elim hw⟩

end OfflineTerminalSet

/-! ### 3. Online terminal set, contractivity, and Proposition 2 (Section II.D.2–II.D.3) -/

section OnlineTerminalAndContractivity

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Translated and scaled terminal vertex $\tilde{x}_{N|k}^j = \tilde{x} + \tilde{\alpha} x^j$. -/
def terminalVertex (X0 : TubePolytope n n_x q) (x_tilde : Fin n → ℝ) (α_tilde : ℝ)
    (j : Fin q) : Fin n → ℝ := tubeVertex X0 x_tilde α_tilde j
lemma terminalVertex_def (X0 : TubePolytope n n_x q) (x_tilde : Fin n → ℝ) (α_tilde : ℝ)
    (j : Fin q) : terminalVertex X0 x_tilde α_tilde j = tubeVertex X0 x_tilde α_tilde j := rfl
@[simp, grind =] lemma terminalVertex_apply (X0 : TubePolytope n n_x q) (x_tilde : Fin n → ℝ)
    (α_tilde : ℝ) (j : Fin q) (i : Fin n) :
    terminalVertex X0 x_tilde α_tilde j i = x_tilde i + α_tilde * X0.vertices j i := rfl

/-- Repaired terminal control vertex $\tilde{u}_{N|k}^j = K(\tilde{x}_{N|k}^j - \tilde{x}) +
\tilde{u}$ evaluated at `terminalVertex`. -/
def terminalInputVertex (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) : Fin m → ℝ :=
  affineControlLaw K x_tilde u_tilde (tubeVertex X0 x_tilde α_tilde j)
lemma terminalInputVertex_def (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) :
    terminalInputVertex X0 K x_tilde u_tilde α_tilde j =
      affineControlLaw K x_tilde u_tilde (tubeVertex X0 x_tilde α_tilde j) := rfl
@[simp, grind =] lemma terminalInputVertex_apply (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (j : Fin q) : terminalInputVertex X0 K x_tilde u_tilde α_tilde j =
      K *ᵥ (tubeVertex X0 x_tilde α_tilde j - x_tilde) + u_tilde := rfl

/-- Literal terminal control vertex $K(x_{N|k}^j - \tilde{x}) + \tilde{u}$ evaluated at the tube
vertex `tubeVertex X0 z_N α_N j` rather than `terminalVertex`. -/
def literalTerminalInputVertex (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_N : ℝ) (j : Fin q) : Fin m → ℝ :=
  affineControlLaw K x_tilde u_tilde (tubeVertex X0 z_N α_N j)
lemma literalTerminalInputVertex_def (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_N : ℝ) (j : Fin q) :
    literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j =
      affineControlLaw K x_tilde u_tilde (tubeVertex X0 z_N α_N j) := rfl
@[simp, grind =] lemma literalTerminalInputVertex_apply (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_N : ℝ)
    (j : Fin q) : literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j =
      K *ᵥ (tubeVertex X0 z_N α_N j - x_tilde) + u_tilde := rfl

/-- Repaired terminal regressor matrix $D_{N|k}^j = D(\tilde{x}_{N|k}^j, \tilde{u}_{N|k}^j)$. -/
def terminalRegressorVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) : Matrix (Fin n) (Fin p) ℝ :=
  sys.regressorMat (terminalVertex X0 x_tilde α_tilde j)
    (terminalInputVertex X0 K x_tilde u_tilde α_tilde j)
lemma terminalRegressorVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) :
    terminalRegressorVertex sys X0 K x_tilde u_tilde α_tilde j =
      sys.regressorMat (terminalVertex X0 x_tilde α_tilde j)
        (terminalInputVertex X0 K x_tilde u_tilde α_tilde j) := rfl
@[simp, grind =] lemma terminalRegressorVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (j : Fin q) (row : Fin n) (col : Fin p) :
    terminalRegressorVertex sys X0 K x_tilde u_tilde α_tilde j row col =
      (sys.A_param col *ᵥ terminalVertex X0 x_tilde α_tilde j) row +
        (sys.B_param col *ᵥ terminalInputVertex X0 K x_tilde u_tilde α_tilde j) row := rfl

/-- Literal terminal regressor matrix pairing `terminalVertex` with `literalTerminalInputVertex`. -/
def literalTerminalRegressorVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ) (j : Fin q) : Matrix (Fin n) (Fin p) ℝ :=
  sys.regressorMat (terminalVertex X0 x_tilde α_tilde j)
    (literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j)
lemma literalTerminalRegressorVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ) (j : Fin q) :
    literalTerminalRegressorVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j =
      sys.regressorMat (terminalVertex X0 x_tilde α_tilde j)
        (literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j) := rfl
@[simp, grind =] lemma literalTerminalRegressorVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ)
    (α_N α_tilde : ℝ) (j : Fin q) (row : Fin n) (col : Fin p) :
    literalTerminalRegressorVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j row col =
      (sys.A_param col *ᵥ terminalVertex X0 x_tilde α_tilde j) row +
        (sys.B_param col *ᵥ literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j) row := rfl

/-- Repaired terminal nominal residual
$d_{N|k}^j = A_0 \tilde{x}_{N|k}^j + B_0 \tilde{u}_{N|k}^j - \tilde{x}$. -/
def terminalResidualVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.nominalResidual (terminalVertex X0 x_tilde α_tilde j)
    (terminalInputVertex X0 K x_tilde u_tilde α_tilde j) x_tilde
lemma terminalResidualVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_tilde : ℝ) (j : Fin q) :
    terminalResidualVertex sys X0 K x_tilde u_tilde α_tilde j =
      sys.nominalResidual (terminalVertex X0 x_tilde α_tilde j)
        (terminalInputVertex X0 K x_tilde u_tilde α_tilde j) x_tilde := rfl
@[simp, grind =] lemma terminalResidualVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (j : Fin q) (row : Fin n) :
    terminalResidualVertex sys X0 K x_tilde u_tilde α_tilde j row =
      (sys.A0 *ᵥ terminalVertex X0 x_tilde α_tilde j) row +
        (sys.B0 *ᵥ terminalInputVertex X0 K x_tilde u_tilde α_tilde j) row - x_tilde row := rfl

/-- Literal terminal nominal residual pairing `terminalVertex` with `literalTerminalInputVertex`. -/
def literalTerminalResidualVertex (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.nominalResidual (terminalVertex X0 x_tilde α_tilde j)
    (literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j) x_tilde
lemma literalTerminalResidualVertex_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ)
    (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ) (j : Fin q) :
    literalTerminalResidualVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j =
      sys.nominalResidual (terminalVertex X0 x_tilde α_tilde j)
        (literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j) x_tilde := rfl
@[simp, grind =] lemma literalTerminalResidualVertex_apply
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ)
    (α_N α_tilde : ℝ) (j : Fin q) (row : Fin n) :
    literalTerminalResidualVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j row =
      (sys.A0 *ᵥ terminalVertex X0 x_tilde α_tilde j) row +
        (sys.B0 *ᵥ literalTerminalInputVertex X0 K z_N x_tilde u_tilde α_N j) row -
          x_tilde row := rfl

/-- Repaired online terminal LP constraint predicate with Lagrange multipliers
$\tilde{\Lambda}_{N|k}^j \in \mathbb{R}_{\ge 0}^{n_x \times n_\theta}$. -/
def SatisfiesOnlineTerminalLP (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
    (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
    (∀ j : Fin q,
      Λ_tilde j *ᵥ h_θ_k + X0.H_x *ᵥ terminalResidualVertex sys X0 K x_tilde u_tilde α_tilde j -
        α_tilde • 1 ≤ -supportWBar sys X0) ∧
    (∀ j : Fin q,
      X0.H_x * terminalRegressorVertex sys X0 K x_tilde u_tilde α_tilde j = Λ_tilde j * sys.H_θ)
lemma satisfiesOnlineTerminalLP_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
    (Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde u_tilde α_tilde Λ_tilde =
      (0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
        (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
        (∀ j : Fin q, Λ_tilde j *ᵥ h_θ_k +
          X0.H_x *ᵥ terminalResidualVertex sys X0 K x_tilde u_tilde α_tilde j - α_tilde • 1 ≤
            -supportWBar sys X0) ∧
        (∀ j : Fin q, X0.H_x * terminalRegressorVertex sys X0 K x_tilde u_tilde α_tilde j =
          Λ_tilde j * sys.H_θ)) := rfl
@[simp, grind =] lemma satisfiesOnlineTerminalLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_k : Fin n_θ → ℝ} {x_tilde : Fin n → ℝ}
    {u_tilde : Fin m → ℝ} {α_tilde : ℝ} {Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde u_tilde α_tilde Λ_tilde ↔
      0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
        (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
        (∀ j : Fin q, Λ_tilde j *ᵥ h_θ_k +
          X0.H_x *ᵥ terminalResidualVertex sys X0 K x_tilde u_tilde α_tilde j - α_tilde • 1 ≤
            -supportWBar sys X0) ∧
        (∀ j : Fin q, X0.H_x * terminalRegressorVertex sys X0 K x_tilde u_tilde α_tilde j =
          Λ_tilde j * sys.H_θ) := Iff.rfl

/-- Literal online terminal LP constraint predicate evaluating the control vertex at `(z_N, α_N)`.
-/
def SatisfiesLiteralOnlineTerminalLP (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ)
    (Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
    (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
    (∀ j : Fin q, Λ_tilde j *ᵥ h_θ_k +
      X0.H_x *ᵥ literalTerminalResidualVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j -
        α_tilde • 1 ≤ -supportWBar sys X0) ∧
    (∀ j : Fin q, X0.H_x * literalTerminalRegressorVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j
      = Λ_tilde j * sys.H_θ)
lemma satisfiesLiteralOnlineTerminalLP_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (z_N x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_N α_tilde : ℝ)
    (Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesLiteralOnlineTerminalLP sys X0 K h_θ_k z_N x_tilde u_tilde α_N α_tilde Λ_tilde =
      (0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
        (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
        (∀ j : Fin q, Λ_tilde j *ᵥ h_θ_k +
          X0.H_x *ᵥ literalTerminalResidualVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j -
            α_tilde • 1 ≤ -supportWBar sys X0) ∧
        (∀ j : Fin q,
          X0.H_x * literalTerminalRegressorVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j =
            Λ_tilde j * sys.H_θ)) := rfl
@[simp, grind =] lemma satisfiesLiteralOnlineTerminalLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_k : Fin n_θ → ℝ} {z_N x_tilde : Fin n → ℝ}
    {u_tilde : Fin m → ℝ} {α_N α_tilde : ℝ} {Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesLiteralOnlineTerminalLP sys X0 K h_θ_k z_N x_tilde u_tilde α_N α_tilde Λ_tilde ↔
      0 ≤ α_tilde ∧ (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ Λ_tilde j r c) ∧
        (sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde + α_tilde • supportFBar sys X0 K ≤ 1) ∧
        (∀ j : Fin q, Λ_tilde j *ᵥ h_θ_k +
          X0.H_x *ᵥ literalTerminalResidualVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j -
            α_tilde • 1 ≤ -supportWBar sys X0) ∧
        (∀ j : Fin q,
          X0.H_x * literalTerminalRegressorVertex sys X0 K z_N x_tilde u_tilde α_N α_tilde j =
            Λ_tilde j * sys.H_θ) := Iff.rfl

/-- **Online terminal robust invariance LP equivalence**: for `0 ≤ α_tilde`, the homothetic set
`X0.homotheticSet x_tilde α_tilde` is robustly invariant over `sys.paramSetOf h_θ_k` under
`affineControlLaw K x_tilde u_tilde` if and only if there exist nonnegative dual multipliers
`Λ_tilde` satisfying `SatisfiesOnlineTerminalLP`. -/
theorem isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) {h_θ_k : Fin n_θ → ℝ} (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ)
    {α_tilde : ℝ} (hα : 0 ≤ α_tilde) :
    sys.IsRobustlyInvariantFor (sys.paramSetOf h_θ_k) (affineControlLaw K x_tilde u_tilde)
        (X0.homotheticSet x_tilde α_tilde) ↔
      ∃ Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde u_tilde α_tilde Λ_tilde := by
  have hsplit :
      sys.IsRobustlyInvariantFor (sys.paramSetOf h_θ_k) (affineControlLaw K x_tilde u_tilde)
          (X0.homotheticSet x_tilde α_tilde) ↔
        (∀ x ∈ X0.homotheticSet x_tilde α_tilde,
          (x, affineControlLaw K x_tilde u_tilde x) ∈ sys.constraintSet) ∧
        (∀ x ∈ X0.homotheticSet x_tilde α_tilde, ∀ θ ∈ sys.paramSetOf h_θ_k,
          ∀ w ∈ sys.disturbanceSet,
            sys.step θ x (affineControlLaw K x_tilde u_tilde x) w ∈
              X0.homotheticSet x_tilde α_tilde) :=
    ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩,
      fun ⟨h1, h2⟩ x hx ↦ ⟨h1 x hx, h2 x hx⟩⟩
  have hcancel : (sys.F + sys.G * K) *ᵥ x_tilde + sys.G *ᵥ u_tilde - (sys.G * K) *ᵥ x_tilde =
      sys.F *ᵥ x_tilde + sys.G *ᵥ u_tilde := by rw [Matrix.add_mulVec]; abel
  rw [hsplit, forall_mem_homotheticSet_constraintSet_iff hX0 K x_tilde x_tilde hα u_tilde, hcancel,
    forall_mem_homotheticSet_step_mem_iff_exists_dual hX0 hθ_ne hw_ne hw_comp K x_tilde x_tilde
      x_tilde α_tilde hα u_tilde]
  exact ⟨fun ⟨hc, Λ_tilde, hnn, hineq, heq⟩ ↦ ⟨Λ_tilde, hα, hnn, hc, hineq, heq⟩,
    fun ⟨Λ_tilde, _, hnn, hc, hineq, heq⟩ ↦ ⟨hc, Λ_tilde, hnn, hineq, heq⟩⟩

/-- **Parameter-bound shrink persistence for the online terminal LP**: if `h_θ_next ≤ h_θ_k`, the
exact same tuple `(x_tilde, u_tilde, α_tilde, Λ_tilde)` satisfies `SatisfiesOnlineTerminalLP` for
`h_θ_next`. -/
theorem SatisfiesOnlineTerminalLP.mono_paramBound
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_next h_θ_k : Fin n_θ → ℝ}
    {x_tilde : Fin n → ℝ} {u_tilde : Fin m → ℝ} {α_tilde : ℝ}
    {Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hlp : SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde u_tilde α_tilde Λ_tilde)
    (hle : h_θ_next ≤ h_θ_k) :
    SatisfiesOnlineTerminalLP sys X0 K h_θ_next x_tilde u_tilde α_tilde Λ_tilde := by
  rcases hlp with ⟨hα, hnn, hc, hineq, heq⟩; refine ⟨hα, hnn, hc, fun j r ↦ ?_, heq⟩
  have hmono := nonneg_mulVec_mono (hnn j) hle r
  have hr := hineq j r; simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢; linarith

/-- Undisturbed $\lambda$-contractivity of `X0.halfspaceSet` with factor $\lambda_c \in [0, 1)$
across all $\theta \in \Theta$ under linear feedback $u = K x$. -/
def IsLambdaContractive (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) : Prop :=
  0 ≤ lam_c ∧ lam_c < 1 ∧
    ∀ θ ∈ sys.paramSet, ∀ x ∈ X0.halfspaceSet, X0.H_x *ᵥ (sys.closedLoopMat K θ *ᵥ x) ≤ lam_c • 1
lemma isLambdaContractive_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) :
    IsLambdaContractive sys X0 K lam_c =
      (0 ≤ lam_c ∧ lam_c < 1 ∧ ∀ θ ∈ sys.paramSet, ∀ x ∈ X0.halfspaceSet,
        X0.H_x *ᵥ (sys.closedLoopMat K θ *ᵥ x) ≤ lam_c • 1) := rfl
@[simp, grind =] lemma isLambdaContractive_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {lam_c : ℝ} :
    IsLambdaContractive sys X0 K lam_c ↔
      0 ≤ lam_c ∧ lam_c < 1 ∧ ∀ θ ∈ sys.paramSet, ∀ x ∈ X0.halfspaceSet,
        X0.H_x *ᵥ (sys.closedLoopMat K θ *ᵥ x) ≤ lam_c • 1 := Iff.rfl

/-- Full offline contractive tube-shape design condition combining `IsLambdaContractive` with the
disturbance-constraint margin $\lambda_c \le 1 - [\bar{w}]_j \bar{\bar{f}}$. -/
def IsContractiveTubeShape (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) : Prop :=
  IsLambdaContractive sys X0 K lam_c ∧
    ∀ j : Fin n_x, lam_c ≤ 1 - supportWBar sys X0 j * maxSupportFBar sys X0 K
lemma isContractiveTubeShape_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) :
    IsContractiveTubeShape sys X0 K lam_c =
      (IsLambdaContractive sys X0 K lam_c ∧
        ∀ j : Fin n_x, lam_c ≤ 1 - supportWBar sys X0 j * maxSupportFBar sys X0 K) := rfl
@[simp, grind =] lemma isContractiveTubeShape_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {lam_c : ℝ} :
    IsContractiveTubeShape sys X0 K lam_c ↔
      IsLambdaContractive sys X0 K lam_c ∧
        ∀ j : Fin n_x, lam_c ≤ 1 - supportWBar sys X0 j * maxSupportFBar sys X0 K := Iff.rfl

/-- **Polytopic $\lambda$-contractivity implies robust Schur stabilization**: if `X0` is a valid
polytope and `IsLambdaContractive sys X0 K lam_c` holds, then `sys.IsRobustlyStabilizing K`. -/
theorem IsLambdaContractive.isRobustlyStabilizing
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {lam_c : ℝ}
    (hX0 : X0.IsValidPolytope) (hcontr : IsLambdaContractive sys X0 K lam_c) :
    sys.IsRobustlyStabilizing K := by
  rcases hcontr with ⟨hlam_nn, hlam_lt, hstep⟩; rw [sys.isRobustlyStabilizing_iff]; intro θ hθ
  let A := sys.closedLoopMat K θ
  have hpow_mem : ∀ (t : ℕ), ∀ x ∈ X0.halfspaceSet,
      (A ^ t) *ᵥ x ∈ X0.homotheticSet 0 (lam_c ^ t) := fun t ↦ by
    induction t with
    | zero => intro x hx; exact X0.mem_homotheticSet_iff.mpr ⟨x, hx, by simp⟩
    | succ t ih =>
      intro x hx; obtain ⟨y, hy, hy_eq⟩ := X0.mem_homotheticSet_iff.mp (ih x hx)
      rw [zero_add] at hy_eq
      have hAy_mem : A *ᵥ y ∈ X0.homotheticSet 0 lam_c := by
        rw [X0.mem_homotheticSet_iff_halfspace hX0 hlam_nn, sub_zero]; exact hstep θ hθ y hy
      obtain ⟨z, hz, hz_eq⟩ := X0.mem_homotheticSet_iff.mp hAy_mem
      rw [zero_add] at hz_eq; refine X0.mem_homotheticSet_iff.mpr ⟨z, hz, ?_⟩
      rw [zero_add, pow_succ' A t, ← Matrix.mulVec_mulVec, ← hy_eq, Matrix.mulVec_smul, ← hz_eq,
        smul_smul, pow_succ]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (X0.isBounded_halfspaceSet hX0)
  let M : ℝ := max 0 C
  have hvec_lim : ∀ x ∈ X0.halfspaceSet, ∀ i : Fin n,
      Tendsto (fun t : ℕ ↦ ((A ^ t) *ᵥ x) i) atTop (𝓝 0) := fun x hx i ↦ by
    have hpow_lim : Tendsto (fun t : ℕ ↦ M * lam_c ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt).const_mul M
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun t ↦ ?_) hpow_lim
    obtain ⟨z, hz, hz_eq⟩ := X0.mem_homotheticSet_iff.mp (hpow_mem t x hx)
    rw [zero_add] at hz_eq
    have hz_norm : ‖z i‖ ≤ M := (norm_le_pi_norm z i).trans ((hC z hz).trans (le_max_right 0 C))
    have hcoord : ((A ^ t) *ᵥ x) i = lam_c ^ t * z i := by rw [← hz_eq]; rfl
    rw [hcoord, norm_mul, Real.norm_of_nonneg (pow_nonneg hlam_nn t), mul_comm]
    exact mul_le_mul_of_nonneg_right hz_norm (pow_nonneg hlam_nn t)
  have hmat_lim : Tendsto (fun t : ℕ ↦ fun i j : Fin n ↦ (A ^ t) i j) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    obtain ⟨ε, hε_pos, hε_mem⟩ := X0.exists_pos_smul_mem_halfspaceSet (Pi.single j (1 : ℝ))
    have hlim_eps := (hvec_lim _ hε_mem i).const_mul ε⁻¹; rw [mul_zero] at hlim_eps
    refine hlim_eps.congr fun t ↦ ?_
    have heval : ((A ^ t) *ᵥ (ε • Pi.single j (1 : ℝ))) i = ε * (A ^ t) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [heval, inv_mul_cancel_left₀ (ne_of_gt hε_pos)]
  exact Matrix.isSchurStable_iff.mpr hmat_lim

/-- **Online terminal set feasibility at the origin**: under `IsContractiveTubeShape`, setting
$\tilde{x} = 0$, $\tilde{u} = 0$, and $\tilde{\alpha} = 1 / \bar{\bar{f}}$ admits nonnegative dual
multipliers `Λ_tilde` satisfying `SatisfiesOnlineTerminalLP`. -/
theorem exists_onlineTerminalLP_of_isContractiveTubeShape
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_k : Fin n_θ → ℝ} {lam_c : ℝ}
    (hn : 0 < n) (hX0 : X0.IsValidPolytope) (hZ : IsCompact sys.constraintSet)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty) (hθ_sub : sys.paramSetOf h_θ_k ⊆ sys.paramSet)
    (hshape : IsContractiveTubeShape sys X0 K lam_c) :
    ∃ Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ,
      SatisfiesOnlineTerminalLP sys X0 K h_θ_k 0 0 (1 / maxSupportFBar sys X0 K) Λ_tilde := by
  have hf_pos : 0 < maxSupportFBar sys X0 K := maxSupportFBar_pos hn hX0 hZ K
  let α_0 : ℝ := 1 / maxSupportFBar sys X0 K
  have hα_pos : 0 < α_0 := div_pos one_pos hf_pos
  rw [← isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP hX0 hθ_ne hw_ne hw_comp K
    0 0 hα_pos.le]
  rcases hshape with ⟨⟨_, _, hcontr⟩, hbound⟩; intro x hx
  rcases X0.mem_homotheticSet_iff.mp hx with ⟨y, hy, rfl⟩; rw [zero_add]
  refine ⟨?_, fun θ hθ w hw ↦ ?_⟩
  · rw [sys.mem_constraintSet_iff]; intro i
    have hlin : (sys.F *ᵥ (α_0 • y) + sys.G *ᵥ affineControlLaw K 0 0 (α_0 • y)) i =
        α_0 * ((sys.F + sys.G * K) *ᵥ y) i := by
      simp [affineControlLaw_apply, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.mulVec_mulVec,
        mul_add]
    rw [hlin]
    have hy_le := (le_supportFBar sys hX0 K hy i).trans (supportFBar_le_maxSupportFBar sys X0 K i)
    have hmul := mul_le_mul_of_nonneg_left hy_le hα_pos.le
    dsimp only [α_0] at hmul ⊢; rwa [one_div_mul_cancel (ne_of_gt hf_pos)] at hmul
  · rw [X0.mem_homotheticSet_iff_halfspace hX0 hα_pos.le, sub_zero]; intro r
    have hstep_eq : sys.step θ (α_0 • y) (affineControlLaw K 0 0 (α_0 • y)) w =
        α_0 • (sys.closedLoopMat K θ *ᵥ y) + w := by
      rw [sys.step_affineControlLaw]; simp [Matrix.mulVec_smul]
    rw [hstep_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hcl_r : (X0.H_x *ᵥ (sys.closedLoopMat K θ *ᵥ y)) r ≤ lam_c := by
      simpa using hcontr θ (hθ_sub hθ) y hy r
    have hw_r := le_supportWBar hw_comp X0 hw r
    have hb_r : α_0 * lam_c + supportWBar sys X0 r ≤ α_0 := by
      have h1 := mul_le_mul_of_nonneg_left (hbound r) hα_pos.le
      have h2 : α_0 * maxSupportFBar sys X0 K = 1 := one_div_mul_cancel (ne_of_gt hf_pos)
      calc α_0 * lam_c + supportWBar sys X0 r
          ≤ α_0 * (1 - supportWBar sys X0 r * maxSupportFBar sys X0 K) + supportWBar sys X0 r := by
            linarith
        _ = α_0 - supportWBar sys X0 r * (α_0 * maxSupportFBar sys X0 K) +
              supportWBar sys X0 r := by ring
        _ = α_0 := by rw [h2]; ring
    have hmul_cl := mul_le_mul_of_nonneg_left hcl_r hα_pos.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]; linarith

/-- Existential corollary of `exists_onlineTerminalLP_of_isContractiveTubeShape` packaging all four
online terminal decision variables `(x_tilde, u_tilde, α_tilde, Λ_tilde)`. -/
theorem exists_onlineTerminalSolution_of_isContractiveTubeShape
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_k : Fin n_θ → ℝ} {lam_c : ℝ}
    (hn : 0 < n) (hX0 : X0.IsValidPolytope) (hZ : IsCompact sys.constraintSet)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty) (hθ_sub : sys.paramSetOf h_θ_k ⊆ sys.paramSet)
    (hshape : IsContractiveTubeShape sys X0 K lam_c) :
    ∃ (x_tilde : Fin n → ℝ) (u_tilde : Fin m → ℝ) (α_tilde : ℝ)
      (Λ_tilde : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ),
      SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde u_tilde α_tilde Λ_tilde := by
  obtain ⟨Λ_tilde, hΛ⟩ := exists_onlineTerminalLP_of_isContractiveTubeShape hn hX0 hZ hw_ne
    hw_comp hθ_ne hθ_sub hshape
  exact ⟨0, 0, 1 / maxSupportFBar sys X0 K, Λ_tilde, hΛ⟩

end OnlineTerminalAndContractivity

end Papers.arxiv_2202_02351
