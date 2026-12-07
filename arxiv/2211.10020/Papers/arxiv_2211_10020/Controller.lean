module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Steady-State Optimization Problem and Perception-Based Sampled-Data Controller

This module formalizes Subsection 2.2 (Regulation to Solutions of an Optimization Problem) and
Section 3 (Perception-Based System Regulation) of Cothren, Bianchin, Dean, and
Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.steadyStateObjective`,
  `Papers.arxiv_2211_10020.IsConstrainedSteadyStateOptimum`,
  `Papers.arxiv_2211_10020.IsReducedSteadyStateOptimum`,
  `Papers.arxiv_2211_10020.isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum`:
  equivalence of the constrained time-varying steady-state optimization problem Eq. (2)
  (Eqs. (2a)–(2b)) and its reduced form Eq. (3).
- `Papers.arxiv_2211_10020.approxCompositeGrad`,
  `Papers.arxiv_2211_10020.trueCompositeGrad`,
  `Papers.arxiv_2211_10020.IsStronglyMonotoneCostPair`,
  `Papers.arxiv_2211_10020.compositeLipschitzConst`,
  `Papers.arxiv_2211_10020.norm_approxCompositeGrad_sub_right_le`,
  `Papers.arxiv_2211_10020.norm_trueCompositeGrad_sub_le`,
  `Papers.arxiv_2211_10020.existsUnique_variationalOptimizer`,
  `Papers.arxiv_2211_10020.isVariationalInequalitySol_iff_metricProj_eq`,
  `Papers.arxiv_2211_10020.HasSteadyStateObjectiveGradients`,
  `Papers.arxiv_2211_10020.hasFDerivAt_steadyStateObjective`,
  `Papers.arxiv_2211_10020.norm_jacobian_le_of_steadyStateEquilibriumMap`,
  `Papers.arxiv_2211_10020.isStronglyMonotoneOperatorOn_of_strongConvexOn`,
  `Papers.arxiv_2211_10020.isStronglyMonotoneCostPair_of_scalarObjectives`,
  `Papers.arxiv_2211_10020.isVariationalInequalitySol_iff_isReducedSteadyStateOptimum`,
  `Papers.arxiv_2211_10020.isVariationalInequalitySol_and_eq_iff_isConstrainedSteadyStateOptimum`:
  Assumption 5, Fréchet gradient/Jacobian and strong
  convexity bridges to scalar objectives, optimality equivalence, composite Lipschitz constant
  `\ell := \ell_u + \ell_{h_u}^2 \ell_x` (see `README.md#formalization-notes`, Sections 6 and 10),
  and unique projected-gradient fixed-point optimizer.
- `Papers.arxiv_2211_10020.samplingTime`,
  `Papers.arxiv_2211_10020.samplingTimeSet`,
  `Papers.arxiv_2211_10020.sampledGradMap`,
  `Papers.arxiv_2211_10020.projectedGradStep`,
  `Papers.arxiv_2211_10020.IsIdealControllerSequence`: sampling instants `\mathbb{S}` and ideal
  full-state projected-gradient controller Eq. (4).
- `Papers.arxiv_2211_10020.IsTrainingSetInDomain`,
  `Papers.arxiv_2211_10020.perceptionTrainingSet`,
  `Papers.arxiv_2211_10020.isCompact_closedThickenedEquilibriumSet`,
  `Papers.arxiv_2211_10020.isCompact_perceptionTrainingSet`,
  `Papers.arxiv_2211_10020.zohControl`,
  `Papers.arxiv_2211_10020.IsPerceptionClosedLoopTrajectory`: Assumption 6,
  compactness of the perception training domain `\mathcal{Q}`,
  zero-order hold control signal, and Algorithm 1 (Eq. (5)).

## Source correspondence

- `main-corrected-2.tex`, lines 363–537:
  Subsection 2.2, Eq. (2) (Eqs. (2a)–(2b)), Eq. (3), Remark 1,
  Assumption 5, Section 3, Eq. (4), Assumption 6, Algorithm 1, Eq. (5).
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace

namespace Papers.arxiv_2211_10020

/-! ### Subsection 2.2: Regulation to Solutions of an Optimization Problem -/

section TargetOptimizationProblem

variable {E_x E_u E_w : Type*}

/-- Reduced steady-state objective function
`\bar u \mapsto \phi(\bar u, t) + \psi(h(\bar u, w), t)` (Eq. (3),
`main-corrected-2.tex:387`). -/
def steadyStateObjective (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (w : E_w) (t : ℝ) (u : E_u) : ℝ :=
  ϕ u t + ψ (h u w) t

theorem steadyStateObjective_def (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (w : E_w) (t : ℝ) (u : E_u) :
    steadyStateObjective ϕ ψ h w t u = ϕ u t + ψ (h u w) t := by
  rfl

@[simp] theorem steadyStateObjective_apply (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u : E_u) :
    steadyStateObjective ϕ ψ h w t u = ϕ u t + ψ (h u w) t := by
  rfl

/-- Optimality of a state-input pair `(u^*(t), x^*(t))` for the constrained steady-state
optimization problem Eq. (2) (`main-corrected-2.tex:368–375`):
`\min_{\bar u \in \mathcal{U}_c} \phi(\bar u, t) + \psi(\bar x, t)` subject to
`\bar x = h(\bar u, w(t))`. -/
def IsConstrainedSteadyStateOptimum (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) (x_star : E_x) : Prop :=
  u_star ∈ U_c ∧ x_star = h u_star w ∧
    ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t

theorem isConstrainedSteadyStateOptimum_def (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) (x_star : E_x) :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star =
      (u_star ∈ U_c ∧ x_star = h u_star w ∧
        ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t) := by
  rfl

theorem isConstrainedSteadyStateOptimum_iff {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ}
    {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x} {w : E_w} {t : ℝ} {u_star : E_u} {x_star : E_x} :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star ↔
      u_star ∈ U_c ∧ x_star = h u_star w ∧
        ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t :=
  Iff.rfl

/-- Optimality of `u^*(t) \in \mathcal{U}_c` for the reduced steady-state optimization problem
Eq. (3) (`main-corrected-2.tex:387`):
`u^*(t) \in \arg\min_{\bar u \in \mathcal{U}_c} \phi(\bar u, t) + \psi(h(\bar u, w(t)), t)`. -/
def IsReducedSteadyStateOptimum (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) : Prop :=
  u_star ∈ U_c ∧
    ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u

theorem isReducedSteadyStateOptimum_def (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) :
    IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star =
      (u_star ∈ U_c ∧
        ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u) := by
  rfl

theorem isReducedSteadyStateOptimum_iff {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ}
    {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x} {w : E_w} {t : ℝ} {u_star : E_u} :
    IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star ↔
      u_star ∈ U_c ∧
        ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u :=
  Iff.rfl

/-- Equivalence of the constrained problem Eq. (2) and the reduced problem
Eq. (3) (`main-corrected-2.tex:368–395`). -/
theorem isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum
    {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {w : E_w} {t : ℝ} {u_star : E_u} {x_star : E_x} :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star ↔
      IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star ∧ x_star = h u_star w := by
  constructor
  · rintro ⟨hu, rfl, hmin⟩
    exact ⟨⟨hu, fun u hu' ↦ hmin u hu' (h u w) rfl⟩, rfl⟩
  · rintro ⟨⟨hu, hmin⟩, rfl⟩
    refine ⟨hu, rfl, ?_⟩
    rintro u hu' _ rfl
    exact hmin u hu'

variable [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Approximate composite gradient map
`\Psi(t, u, x) := \nabla \phi(u, t) + H(u)^\top \nabla \psi(x, t)` evaluated at control `u` and
state estimate `x`, where `H(u) : E_u →L[ℝ] E_x` is the Jacobian of the steady-state map `h_u` at
`u` and `(H u).adjoint : E_x →L[ℝ] E_u` is its Hilbert transpose (`main-corrected-2.tex`,
lines 440, 450, 477–481). -/
noncomputable def approxCompositeGrad (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) : E_u :=
  grad_ϕ t u + (H u).adjoint (grad_ψ t x)

theorem approxCompositeGrad_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) :
    approxCompositeGrad grad_ϕ grad_ψ H t u x = grad_ϕ t u + (H u).adjoint (grad_ψ t x) := by
  rfl

@[simp] theorem approxCompositeGrad_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) :
    approxCompositeGrad grad_ϕ grad_ψ H t u x = grad_ϕ t u + (H u).adjoint (grad_ψ t x) := by
  rfl

/-- Exact steady-state composite gradient map
`u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)`
(`main-corrected-2.tex`, lines 440–441, 450). -/
noncomputable def trueCompositeGrad (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) : E_u :=
  approxCompositeGrad grad_ϕ grad_ψ H t u (h u w)

theorem trueCompositeGrad_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) :
    trueCompositeGrad grad_ϕ grad_ψ H h t w u =
      approxCompositeGrad grad_ϕ grad_ψ H t u (h u w) := by
  rfl

@[simp] theorem trueCompositeGrad_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) :
    trueCompositeGrad grad_ϕ grad_ψ H h t w u =
      grad_ϕ t u + (H u).adjoint (grad_ψ t (h u w)) := by
  rfl

/-- **Assumption 5** (`main-corrected-2.tex:433–444`):
- (i) `u \mapsto \nabla \phi(u, t)` is `\ell_u`-Lipschitz on `\mathcal{U}` for all `t`;
- (ii) `x \mapsto \nabla \psi(x, t)` is `\ell_x`-Lipschitz on `\mathcal{X}` for all `t`;
- (iii) `u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)` is
  `\mu`-strongly monotone on `\mathcal{U}` (`\mu > 0`) for all `t` and `w \in \mathcal{W}`;
- (iv) `\mathcal{U}_c \subseteq \mathcal{U}` is convex (and `\|H(u)\| \le \ell_{h_u}` on
  `\mathcal{U}`). -/
def IsStronglyMonotoneCostPair (U U_c : Set E_u) (X : Set E_x) (W : Set E_w)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x)
    (ℓ_u ℓ_x ℓ_hu μ : ℝ) : Prop :=
  0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
    (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
    (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
    (∀ t, ∀ w ∈ W,
      GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
    U_c ⊆ U ∧ Convex ℝ U_c ∧
    ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu

theorem isStronglyMonotoneCostPair_def (U U_c : Set E_u) (X : Set E_x) (W : Set E_w)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x)
    (ℓ_u ℓ_x ℓ_hu μ : ℝ) :
    IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ =
      (0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
        (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
        (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
        (∀ t, ∀ w ∈ W,
          GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
        U_c ⊆ U ∧ Convex ℝ U_c ∧
        ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu) := by
  rfl

theorem isStronglyMonotoneCostPair_iff {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ} :
    IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ ↔
      0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
        (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
        (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
        (∀ t, ∀ w ∈ W,
          GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
        U_c ⊆ U ∧ Convex ℝ U_c ∧
        ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu :=
  Iff.rfl

/-- Composite gradient Lipschitz constant `\ell := \ell_u + \ell_{h_u}^2 \ell_x`
(`main-corrected-2.tex`, line 450). -/
def compositeLipschitzConst (ℓ_u ℓ_hu ℓ_x : ℝ) : ℝ :=
  ℓ_u + ℓ_hu ^ 2 * ℓ_x

theorem compositeLipschitzConst_def (ℓ_u ℓ_hu ℓ_x : ℝ) :
    compositeLipschitzConst ℓ_u ℓ_hu ℓ_x = ℓ_u + ℓ_hu ^ 2 * ℓ_x := by
  rfl

@[simp] theorem compositeLipschitzConst_apply (ℓ_u ℓ_hu ℓ_x : ℝ) :
    compositeLipschitzConst ℓ_u ℓ_hu ℓ_x = ℓ_u + ℓ_hu ^ 2 * ℓ_x := by
  rfl

theorem compositeLipschitzConst_nonneg {ℓ_u ℓ_hu ℓ_x : ℝ}
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) :
    0 ≤ compositeLipschitzConst ℓ_u ℓ_hu ℓ_x :=
  add_nonneg hℓ_u (mul_nonneg (sq_nonneg ℓ_hu) hℓ_x)

/-- Sensitivity of `\Psi(t, u, x)` with respect to the state argument `x` (`main-corrected-2.tex`,
Section 4 / Appendix A):
`\|\Psi(t, u, x₁) - \Psi(t, u, x₂)\| \le \ell_x \ell_{h_u} \|x₁ - x₂\|`. -/
theorem norm_approxCompositeGrad_sub_right_le
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ}
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (t : ℝ) {u : E_u} (hu : u ∈ U) {x₁ x₂ : E_x} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    ‖approxCompositeGrad grad_ϕ grad_ψ H t u x₁ -
        approxCompositeGrad grad_ϕ grad_ψ H t u x₂‖ ≤
      ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by
  rcases hcost with ⟨_, hℓ_x, hℓ_hu, _, _, hlip_ψ, _, _, _, hH⟩
  have hsub : approxCompositeGrad grad_ϕ grad_ψ H t u x₁ -
      approxCompositeGrad grad_ϕ grad_ψ H t u x₂ =
        (H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂) := by
    simp [approxCompositeGrad, map_sub]
  rw [hsub]
  have h1 : ‖(H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂)‖ ≤
      ‖(H u).adjoint‖ * ‖grad_ψ t x₁ - grad_ψ t x₂‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖(H u).adjoint‖ = ‖H u‖ := LinearIsometryEquiv.norm_map _ _
  rw [h2] at h1
  calc ‖(H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂)‖
      ≤ ‖H u‖ * ‖grad_ψ t x₁ - grad_ψ t x₂‖ := h1
    _ ≤ ℓ_hu * (ℓ_x * ‖x₁ - x₂‖) :=
        mul_le_mul (hH u hu) (hlip_ψ t x₁ hx₁ x₂ hx₂) (norm_nonneg _) hℓ_hu
    _ = ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by ring

/-- Under Assumption 1 and Assumption 5 with constant steady-state Jacobian `H` on `U`, the
composite gradient map
`u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)`
is `\ell`-Lipschitz continuous on `U` with constant `\ell := \ell_u + \ell_{h_u}^2 \ell_x`
(`main-corrected-2.tex`, line 450). -/
theorem norm_trueCompositeGrad_sub_le
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ}
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (hH_const : ∀ u₁ ∈ U, ∀ u₂ ∈ U, H u₁ = H u₂)
    (hh_mem : ∀ u ∈ U, ∀ w ∈ W, h u w ∈ X)
    (hh_lip : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w ∈ W, ‖h u₁ w - h u₂ w‖ ≤ ℓ_hu * ‖u₁ - u₂‖)
    (t : ℝ) {w : E_w} (hw : w ∈ W) {u₁ u₂ : E_u} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤
      compositeLipschitzConst ℓ_u ℓ_hu ℓ_x * ‖u₁ - u₂‖ := by
  have hcost' := hcost
  rcases hcost with ⟨_, hℓ_x, hℓ_hu, _, hlip_ϕ, _, _, _, _, _⟩
  have hrew : trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
      trueCompositeGrad grad_ϕ grad_ψ H h t w u₂ =
        (grad_ϕ t u₁ - grad_ϕ t u₂) +
          (approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w)) := by
    simp [trueCompositeGrad, approxCompositeGrad, hH_const u₁ hu₁ u₂ hu₂]
    abel
  rw [hrew]
  have h1 := hlip_ϕ t u₁ hu₁ u₂ hu₂
  have h2 := norm_approxCompositeGrad_sub_right_le hcost' t hu₁
    (hh_mem u₁ hu₁ w hw) (hh_mem u₂ hu₂ w hw)
  have h3 : ℓ_x * ℓ_hu * ‖h u₁ w - h u₂ w‖ ≤ ℓ_x * ℓ_hu * (ℓ_hu * ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left (hh_lip u₁ hu₁ u₂ hu₂ w hw) (mul_nonneg hℓ_x hℓ_hu)
  calc ‖(grad_ϕ t u₁ - grad_ϕ t u₂) +
          (approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w))‖
      ≤ ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ +
          ‖approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w)‖ := norm_add_le _ _
    _ ≤ ℓ_u * ‖u₁ - u₂‖ + ℓ_x * ℓ_hu * (ℓ_hu * ‖u₁ - u₂‖) := add_le_add h1 (le_trans h2 h3)
    _ = compositeLipschitzConst ℓ_u ℓ_hu ℓ_x * ‖u₁ - u₂‖ := by
        simp [compositeLipschitzConst]
        ring

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x] in
/-- Existence and uniqueness of the steady-state variational optimizer `u^*(t) \in \mathcal{U}_c`
for a nonempty closed convex constraint set `\mathcal{U}_c \subseteq \mathcal{U}` when the
steady-state composite gradient is `\mu`-strongly monotone and `\ell`-Lipschitz on
`\mathcal{U}_c`. -/
theorem existsUnique_variationalOptimizer {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    {G : E_u → E_u} {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : μ ≤ ℓ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn U_c μ G)
    (hlip : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖G u₁ - G u₂‖ ≤ ℓ * ‖u₁ - u₂‖) :
    ∃! u_star, GameTheory.IsVariationalInequalitySol U_c G u_star :=
  GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hμ hℓ hstrong hlip

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x] in
/-- Fixed-point characterization of a variational optimizer `u^* \in \mathcal{U}_c` via the
proof-irrelevant Euclidean projection `Optimization.metricProj`: for any step size `\eta > 0`,
`u^*` solves `VI(\mathcal{U}_c, G)` if and only if
`u^* = \Pi_{\mathcal{U}_c}(u^* - \eta G(u^*))` (`main-corrected-2.tex`, Section 2.2 / Appendix
A). -/
theorem isVariationalInequalitySol_iff_metricProj_eq {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    {G : E_u → E_u} {η : ℝ} (hη : 0 < η) {u_star : E_u} :
    GameTheory.IsVariationalInequalitySol U_c G u_star ↔
      Optimization.metricProj U_c (u_star - η • G u_star) = u_star := by
  rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hne hclosed.isComplete hconv hη

/-- Fréchet gradient and Jacobian link tying the scalar objectives `\phi, \psi` and steady-state
map `h` to `grad_ϕ`, `grad_ψ`, and `H` (`main-corrected-2.tex`, Assumption 5 and Eq. (4)). -/
def HasSteadyStateObjectiveGradients (U : Set E_u) (X : Set E_x) (W : Set E_w)
    (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) : Prop :=
  (∀ t, ∀ u ∈ U, HasFDerivAt (fun u' ↦ ϕ u' t) (innerSL ℝ (grad_ϕ t u)) u) ∧
    (∀ t, ∀ x ∈ X, HasFDerivAt (fun x' ↦ ψ x' t) (innerSL ℝ (grad_ψ t x)) x) ∧
    ∀ w ∈ W, ∀ u ∈ U, HasFDerivAt (fun u' ↦ h u' w) (H u) u

omit [CompleteSpace E_x] [CompleteSpace E_u] in
theorem hasSteadyStateObjectiveGradients_def (U : Set E_u) (X : Set E_x) (W : Set E_w)
    (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) :
    HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H =
      ((∀ t, ∀ u ∈ U, HasFDerivAt (fun u' ↦ ϕ u' t) (innerSL ℝ (grad_ϕ t u)) u) ∧
        (∀ t, ∀ x ∈ X, HasFDerivAt (fun x' ↦ ψ x' t) (innerSL ℝ (grad_ψ t x)) x) ∧
        ∀ w ∈ W, ∀ u ∈ U, HasFDerivAt (fun u' ↦ h u' w) (H u) u) := by
  rfl

omit [CompleteSpace E_x] [CompleteSpace E_u] in
theorem hasSteadyStateObjectiveGradients_iff {U : Set E_u} {X : Set E_x} {W : Set E_w}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} :
    HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H ↔
      (∀ t, ∀ u ∈ U, HasFDerivAt (fun u' ↦ ϕ u' t) (innerSL ℝ (grad_ϕ t u)) u) ∧
        (∀ t, ∀ x ∈ X, HasFDerivAt (fun x' ↦ ψ x' t) (innerSL ℝ (grad_ψ t x)) x) ∧
        ∀ w ∈ W, ∀ u ∈ U, HasFDerivAt (fun u' ↦ h u' w) (H u) u :=
  Iff.rfl

/-- Chain rule for `steadyStateObjective`: when `grad_ϕ`, `grad_ψ`, and `H` are the Fréchet
gradients and partial Jacobian of `ϕ`, `ψ`, and `h(\cdot, w)`, `trueCompositeGrad` is the Fréchet
gradient of `steadyStateObjective ϕ ψ h w t` (`main-corrected-2.tex`, line 440). -/
theorem hasFDerivAt_steadyStateObjective {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {h : E_u → E_w → E_x} {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {w : E_w} {t : ℝ} {u : E_u}
    (hϕ : HasFDerivAt (fun u' ↦ ϕ u' t) (innerSL ℝ (grad_ϕ t u)) u)
    (hψ : HasFDerivAt (fun x' ↦ ψ x' t) (innerSL ℝ (grad_ψ t (h u w))) (h u w))
    (hh : HasFDerivAt (fun u' ↦ h u' w) (H u) u) :
    HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u)) u := by
  have hcomp : HasFDerivAt (fun u' ↦ ψ (h u' w) t)
      ((innerSL ℝ (grad_ψ t (h u w))).comp (H u)) u := by
    change HasFDerivAt ((fun x' ↦ ψ x' t) ∘ fun u' ↦ h u' w) _ u
    exact hψ.comp u hh
  change HasFDerivAt (fun u' ↦ ϕ u' t + ψ (h u' w) t) _ u
  convert hϕ.add hcomp using 1
  rw [trueCompositeGrad_apply, map_add, ContinuousLinearMap.innerSL_apply_comp]

/-- Pointwise Fréchet differentiability of `steadyStateObjective` from
`HasSteadyStateObjectiveGradients` and `h(u, w) \in X`. -/
theorem HasSteadyStateObjectiveGradients.hasFDerivAt_steadyStateObjective
    {U : Set E_u} {X : Set E_x} {W : Set E_w}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hh_mem : ∀ u ∈ U, ∀ w ∈ W, h u w ∈ X)
    {t : ℝ} {w : E_w} (hw : w ∈ W) {u : E_u} (hu : u ∈ U) :
    HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u)) u :=
  Papers.arxiv_2211_10020.hasFDerivAt_steadyStateObjective
    (hgrad.1 t u hu) (hgrad.2.1 t (h u w) (hh_mem u hu w hw)) (hgrad.2.2 w hw u hu)

omit [CompleteSpace E_x] [CompleteSpace E_u] in
/-- Bridge from `norm_fderiv_steadyState_le` (`Defs.lean`) to the Jacobian bound `‖H u‖ ≤ ℓ_hu`
for any `H(u)` representing `\partial_u h(u, w)` on an open control domain `U`
(`main-corrected-2.tex`, lines 297–298). -/
theorem norm_jacobian_le_of_steadyStateEquilibriumMap [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]
    {f : E_x → E_u → E_w → E_x} {X : Set E_x} {U : Set E_u} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {H : E_u → (E_u →L[ℝ] E_x)}
    (hU_open : IsOpen U) (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    {w : E_w} (hw : w ∈ W) {u : E_u} (hu : u ∈ U)
    (hderiv : HasFDerivAt (fun u' ↦ h u' w) (H u) u) :
    ‖H u‖ ≤ (ℓ_hu : ℝ) := by
  rw [← hderiv.fderiv]
  exact norm_fderiv_steadyState_le hU_open hh hu hw

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [CompleteSpace E_u] in
/-- A Fréchet-differentiable `\mu`-strongly convex function on `U` has `\mu`-strongly monotone
gradient on `U` (`main-corrected-2.tex`, Assumption 5(iii)). -/
theorem isStronglyMonotoneOperatorOn_of_strongConvexOn {U : Set E_u} {μ : ℝ}
    {F : E_u → ℝ} {G : E_u → E_u}
    (hF : StrongConvexOn U μ F) (hgrad : ∀ u ∈ U, HasFDerivAt F (innerSL ℝ (G u)) u) :
    GameTheory.IsStronglyMonotoneOperatorOn U μ G := by
  have hconv : ConvexOn ℝ U (fun u ↦ F u - (μ / 2) * ‖u‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hF
  have h_tan : ∀ x ∈ U, ∀ y ∈ U,
      (F x - (μ / 2) * ‖x‖ ^ 2) + ⟪G x - μ • x, y - x⟫_ℝ ≤ F y - (μ / 2) * ‖y‖ ^ 2 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · let g : E_u → ℝ := fun u ↦ F u - (μ / 2) * ‖u‖ ^ 2
      have hg_deriv : HasFDerivAt g (innerSL ℝ (G x - μ • x)) x := by
        have hsq : HasFDerivAt (fun u : E_u ↦ (μ / 2) * ‖u‖ ^ 2)
            (innerSL ℝ (μ • x)) x := by
          have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2)
          convert h1 using 1
          ext v
          simp [smul_eq_mul]
          ring
        convert (hgrad x hx).sub hsq using 1
        simp [map_sub]
      let γ : ℝ → ℝ := fun s ↦ g (x + s • (y - x))
      have hγ_deriv : HasDerivAt γ ⟪G x - μ • x, y - x⟫_ℝ (0 : ℝ) := by
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
        have hg0 : HasFDerivAt g (innerSL ℝ (G x - μ • x)) (x + (0 : ℝ) • (y - x)) := by
          simpa using hg_deriv
        have hc := hg0.comp_hasDerivAt (0 : ℝ) hline
        simpa only [γ, Function.comp_def, innerSL_apply_apply] using hc
      have hslope_le : ∀ s ∈ Ioc (0 : ℝ) 1, s⁻¹ * (γ (0 + s) - γ 0) ≤ g y - g x := by
        intro s hs
        have hconv_ineq := hconv.2 hx hy (sub_nonneg.mpr hs.2) (le_of_lt hs.1) (by ring)
        have heq : (1 - s) • x + s • y = x + s • (y - x) := by module
        rw [heq, smul_eq_mul, smul_eq_mul] at hconv_ineq
        have hnum : g (x + s • (y - x)) - g x ≤ s * (g y - g x) := by
          dsimp [g]
          linarith
        rw [zero_add, inv_mul_eq_div]
        exact (div_le_iff₀ hs.1).mpr (by simpa [γ, mul_comm] using hnum)
      have htend := hγ_deriv.tendsto_slope_zero_right
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (γ (0 + s) - γ 0) ≤ g y - g x := by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
        simpa only [smul_eq_mul] using hslope_le s hs
      have hle := le_of_tendsto htend hev
      dsimp [g] at hle
      linarith
  intro x hx y hy
  have h1 := h_tan x hx y hy
  have h2 := h_tan y hy x hx
  have h3 : ⟪G x - μ • x, y - x⟫_ℝ + ⟪G y - μ • y, x - y⟫_ℝ ≤ 0 := by linarith
  have hid : ⟪G x - μ • x, y - x⟫_ℝ + ⟪G y - μ • y, x - y⟫_ℝ =
      μ * ‖x - y‖ ^ 2 - ⟪G x - G y, x - y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (x - y)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
    rw [real_inner_comm y x]
    ring
  linarith

/-- Bridge constructing `IsStronglyMonotoneCostPair` directly from scalar objectives `\phi, \psi`,
Assumption 1 (`IsSteadyStateEquilibriumMap`), `HasSteadyStateObjectiveGradients`, Lipschitz
gradients, and `\mu`-strong convexity of `steadyStateObjective` (`main-corrected-2.tex`,
Assumption 5). -/
theorem isStronglyMonotoneCostPair_of_scalarObjectives
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]
    {f : E_x → E_u → E_w → E_x} {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {ℓ_u ℓ_x μ : ℝ}
    (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c) :
    IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ := by
  refine ⟨hℓ_u, hℓ_x, NNReal.coe_nonneg ℓ_hu, hμ, hlip_ϕ, hlip_ψ, ?_, hUc_sub, hUc_conv, ?_⟩
  · intro t w hw
    exact isStronglyMonotoneOperatorOn_of_strongConvexOn (hsc t w hw)
      (fun u hu ↦ hgrad.hasFDerivAt_steadyStateObjective
        (fun u' hu' w' hw' ↦ ((isSteadyStateEquilibriumMap_iff.mp hh).2.1 u' hu' w' hw').1)
        hw hu)
  · intro u hu
    obtain ⟨w, hw⟩ := hW_ne
    exact norm_jacobian_le_of_steadyStateEquilibriumMap hU_open hh hw hu (hgrad.2.2 w hw u hu)

/-- First-order necessary optimality condition: on convex `U_c`, any minimizer `u_star` of the
reduced steady-state problem Eq. (3) (`IsReducedSteadyStateOptimum`) solves the variational
inequality `VI(U_c, trueCompositeGrad ...)` (`main-corrected-2.tex`, Eqs. (2)–(3)). -/
theorem IsReducedSteadyStateOptimum.isVariationalInequalitySol
    {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {w : E_w} {t : ℝ} {u_star : E_u}
    (hconv : Convex ℝ U_c)
    (hopt : IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star)
    (hderiv : HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u_star)) u_star) :
    GameTheory.IsVariationalInequalitySol U_c (trueCompositeGrad grad_ϕ grad_ψ H h t w) u_star := by
  refine ⟨hopt.1, fun y hy ↦ ?_⟩
  let γ : ℝ → ℝ := fun s ↦ steadyStateObjective ϕ ψ h w t (u_star + s • (y - u_star))
  have hline : HasDerivAt (fun s : ℝ ↦ u_star + s • (y - u_star)) (y - u_star) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - u_star)).const_add u_star
  have hd0 : HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u_star))
      (u_star + (0 : ℝ) • (y - u_star)) := by
    simpa using hderiv
  have hγ_deriv : HasDerivAt γ
      ⟪trueCompositeGrad grad_ϕ grad_ψ H h t w u_star, y - u_star⟫_ℝ (0 : ℝ) := by
    simpa only [γ, Function.comp_def, innerSL_apply_apply] using
      hd0.comp_hasDerivAt (0 : ℝ) hline
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ • (γ (0 + s) - γ 0) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    have hmem : u_star + s • (y - u_star) ∈ U_c := by
      have h_eq : (1 - s) • u_star + s • y = u_star + s • (y - u_star) := by module
      rw [← h_eq]
      exact hconv hopt.1 hy (sub_nonneg.mpr hs.2) (le_of_lt hs.1) (by ring)
    have hle : γ 0 ≤ γ s := by
      dsimp [γ]
      simpa using hopt.2 _ hmem
    rw [smul_eq_mul, zero_add, inv_mul_eq_div]
    exact div_nonneg (sub_nonneg.mpr hle) hs.1.le
  exact ge_of_tendsto hγ_deriv.tendsto_slope_zero_right hev

/-- Bidirectional equivalence between `GameTheory.IsVariationalInequalitySol` and
`IsReducedSteadyStateOptimum` (Eq. (3)) when `trueCompositeGrad` is monotone on convex `U_c` and
represents the Fréchet gradient of `steadyStateObjective` on `U_c`. -/
theorem isVariationalInequalitySol_iff_isReducedSteadyStateOptimum
    {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {w : E_w} {t : ℝ} {u_star : E_u}
    (hconv : Convex ℝ U_c)
    (hmono : GameTheory.IsMonotoneOperatorOn U_c (trueCompositeGrad grad_ϕ grad_ψ H h t w))
    (hderiv : ∀ u ∈ U_c, HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u)) u) :
    GameTheory.IsVariationalInequalitySol U_c (trueCompositeGrad grad_ϕ grad_ψ H h t w) u_star ↔
      IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star := by
  constructor
  · intro hvi
    refine ⟨hvi.1, fun y hy ↦ ?_⟩
    let γ : ℝ → ℝ := fun s ↦ steadyStateObjective ϕ ψ h w t (u_star + s • (y - u_star))
    have hmem_seg : ∀ s ∈ Icc (0 : ℝ) 1, u_star + s • (y - u_star) ∈ U_c := by
      intro s hs
      have h_eq : (1 - s) • u_star + s • y = u_star + s • (y - u_star) := by module
      rw [← h_eq]
      exact hconv hvi.1 hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt γ
          ⟪trueCompositeGrad grad_ϕ grad_ψ H h t w (u_star + s • (y - u_star)), y - u_star⟫_ℝ
          s := by
      intro s hs
      have hline : HasDerivAt (fun r : ℝ ↦ u_star + r • (y - u_star)) (y - u_star) s := by
        simpa using ((hasDerivAt_id s).smul_const (y - u_star)).const_add u_star
      simpa only [γ, Function.comp_def, innerSL_apply_apply] using
        (hderiv _ (hmem_seg s hs)).comp_hasDerivAt s hline
    have hγ_cont : ContinuousOn γ (Icc 0 1) :=
      fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt
    have hγ_nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv γ s := by
      intro s hs
      rw [(hγ_deriv s (Ioo_subset_Icc_self hs)).deriv]
      have hm := hmono (u_star + s • (y - u_star)) (hmem_seg s (Ioo_subset_Icc_self hs))
        u_star hvi.1
      rw [show u_star + s • (y - u_star) - u_star = s • (y - u_star) by abel,
        inner_smul_right, inner_sub_left] at hm
      have hdiff : 0 ≤ ⟪trueCompositeGrad grad_ϕ grad_ψ H h t w (u_star + s • (y - u_star)),
          y - u_star⟫_ℝ - ⟪trueCompositeGrad grad_ϕ grad_ψ H h t w u_star, y - u_star⟫_ℝ :=
        nonneg_of_mul_nonneg_right hm hs.1
      linarith [hvi.2 y hy]
    have hmono_γ : MonotoneOn γ (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hγ_cont
        (fun s hs ↦ (hγ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ hγ_nonneg s (by simpa [interior_Icc] using hs))
    simpa [γ] using hmono_γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
  · intro hopt
    exact hopt.isVariationalInequalitySol hconv (hderiv u_star hopt.1)

/-- Equivalence between `(IsVariationalInequalitySol U_c (trueCompositeGrad ...) u_star ∧
x_star = h u_star w)` and `IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star`
(Eqs. (2)–(3)). -/
theorem isVariationalInequalitySol_and_eq_iff_isConstrainedSteadyStateOptimum
    {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {w : E_w} {t : ℝ} {u_star : E_u} {x_star : E_x}
    (hconv : Convex ℝ U_c)
    (hmono : GameTheory.IsMonotoneOperatorOn U_c (trueCompositeGrad grad_ϕ grad_ψ H h t w))
    (hderiv : ∀ u ∈ U_c, HasFDerivAt (steadyStateObjective ϕ ψ h w t)
      (innerSL ℝ (trueCompositeGrad grad_ϕ grad_ψ H h t w u)) u) :
    (GameTheory.IsVariationalInequalitySol U_c (trueCompositeGrad grad_ϕ grad_ψ H h t w) u_star ∧
        x_star = h u_star w) ↔
      IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star := by
  rw [isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum,
    isVariationalInequalitySol_iff_isReducedSteadyStateOptimum hconv hmono hderiv]

end TargetOptimizationProblem

/-! ### Section 3: Perception-Based System Regulation -/

section SampledDataRegulation

variable {E_x E_u E_w E_z : Type*}

/-- Sampling instant `t_k := k \tau` for sampling index `k \in \mathbb{N}` and period `\tau > 0`
(`main-corrected-2.tex:466`). -/
def samplingTime (τ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * τ

theorem samplingTime_def (τ : ℝ) (k : ℕ) : samplingTime τ k = (k : ℝ) * τ := by
  rfl

@[simp] theorem samplingTime_zero (τ : ℝ) : samplingTime τ 0 = 0 := by
  simp [samplingTime]

@[simp] theorem samplingTime_succ (τ : ℝ) (k : ℕ) :
    samplingTime τ (k + 1) = samplingTime τ k + τ := by
  simp [samplingTime, add_mul]

/-- The discrete set of sampling instants `\mathbb{S} := \{k \tau : k \in \mathbb{N}\}`
(`main-corrected-2.tex:466`). -/
def samplingTimeSet (τ : ℝ) : Set ℝ :=
  Set.range (samplingTime τ)

theorem samplingTimeSet_def (τ : ℝ) : samplingTimeSet τ = Set.range (samplingTime τ) := by
  rfl

theorem mem_samplingTimeSet_iff {τ : ℝ} {t : ℝ} :
    t ∈ samplingTimeSet τ ↔ ∃ k : ℕ, (k : ℝ) * τ = t :=
  Iff.rfl

/-- Zero-order hold piecewise-constant signal `u(t) := u_k` for `t \in [k \tau, (k + 1) \tau)`
(`main-corrected-2.tex:530–535`). -/
noncomputable def zohControl (τ : ℝ) (u_seq : ℕ → E_u) (t : ℝ) : E_u :=
  u_seq ⌊t / τ⌋₊

theorem zohControl_def (τ : ℝ) (u_seq : ℕ → E_u) (t : ℝ) :
    zohControl τ u_seq t = u_seq ⌊t / τ⌋₊ := by
  rfl

/-- On each sampling interval `[k \tau, (k + 1) \tau)` with `\tau > 0`, the zero-order hold signal
`zohControl τ u_seq` equals `u_seq k` (Eq. (5), `main-corrected-2.tex:528–537`). -/
theorem zohControl_eq_of_mem_Ico {τ : ℝ} (hτ : 0 < τ) (u_seq : ℕ → E_u) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    zohControl τ u_seq t = u_seq k := by
  rw [zohControl_def]
  congr 1
  have hk0 : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hτ)
  have ht0 : 0 ≤ t := le_trans hk0 ht.1
  rw [Nat.floor_eq_iff (div_nonneg ht0 (le_of_lt hτ))]
  exact ⟨(le_div_iff₀ hτ).mpr ht.1, (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add] using ht.2)⟩

@[simp] theorem zohControl_samplingTime {τ : ℝ} (hτ : 0 < τ) (u_seq : ℕ → E_u) (k : ℕ) :
    zohControl τ u_seq (samplingTime τ k) = u_seq k :=
  zohControl_eq_of_mem_Ico hτ u_seq
    ⟨le_rfl, by simp [samplingTime, add_mul, hτ]⟩

variable [NormedAddCommGroup E_x]

/-- **Assumption 6** (`main-corrected-2.tex:495–497`): the training points
`\{x^{(i)}\}_{i=1}^N` are drawn from the compact set
`\mathcal{X}_{\mathrm{tr}} := \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]` with
`0 < r₀ \le r_{\mathrm{tr}} \le r`. -/
def IsTrainingSetInDomain (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r₀ r_tr r : ℝ) {N : ℕ} (x_train : Fin N → E_x) : Prop :=
  0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
    ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr

theorem isTrainingSetInDomain_def (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r₀ r_tr r : ℝ) {N : ℕ} (x_train : Fin N → E_x) :
    IsTrainingSetInDomain h U_c W_c r₀ r_tr r x_train =
      (0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
        ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr) := by
  rfl

theorem isTrainingSetInDomain_iff {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    {r₀ r_tr r : ℝ} {N : ℕ} {x_train : Fin N → E_x} :
    IsTrainingSetInDomain h U_c W_c r₀ r_tr r x_train ↔
      0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
        ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr :=
  Iff.rfl

/-- The perception training set `\mathcal{Q} := q(\mathcal{X}_{\mathrm{tr}})` associated with the
state training set `\mathcal{X}_{\mathrm{tr}} := \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]`
(`main-corrected-2.tex:495–505`). -/
def perceptionTrainingSet (q : E_x → E_z) (h : E_u → E_w → E_x)
    (U_c : Set E_u) (W_c : Set E_w) (r_tr : ℝ) : Set E_z :=
  q '' closedThickenedEquilibriumSet h U_c W_c r_tr

theorem perceptionTrainingSet_def (q : E_x → E_z) (h : E_u → E_w → E_x)
    (U_c : Set E_u) (W_c : Set E_w) (r_tr : ℝ) :
    perceptionTrainingSet q h U_c W_c r_tr =
      q '' closedThickenedEquilibriumSet h U_c W_c r_tr := by
  rfl

theorem mem_perceptionTrainingSet_iff {q : E_x → E_z} {h : E_u → E_w → E_x}
    {U_c : Set E_u} {W_c : Set E_w} {r_tr : ℝ} {ζ : E_z} :
    ζ ∈ perceptionTrainingSet q h U_c W_c r_tr ↔
      ∃ x ∈ closedThickenedEquilibriumSet h U_c W_c r_tr, q x = ζ :=
  Iff.rfl

/-- In a proper normed space (such as `\mathbb{R}^{n_x}`), the training domain
`\mathcal{X}_{\mathrm{tr}} = \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]` is compact whenever
`\mathcal{X}_{eq}` is compact (`main-corrected-2.tex:495–505`). -/
theorem isCompact_closedThickenedEquilibriumSet [ProperSpace E_x]
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    (hXeq : IsCompact (equilibriumSet h U_c W_c)) (r_tr : ℝ) :
    IsCompact (closedThickenedEquilibriumSet h U_c W_c r_tr) := by
  rw [closedThickenedEquilibriumSet_def]
  exact hXeq.add (isCompact_closedBall (0 : E_x) r_tr)

/-- Under Assumption 4 and Assumption 6, the perception set
`\mathcal{Q} := q(\mathcal{X}_{\mathrm{tr}})` is compact (`main-corrected-2.tex:495–505`). -/
theorem isCompact_perceptionTrainingSet [ProperSpace E_x] [TopologicalSpace E_z]
    {X : Set E_x} {q : E_x → E_z} {p : E_z → E_x} {ε_bar : ℝ}
    (hp : IsPerceptionObservationPair X q p ε_bar)
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w} {r_tr : ℝ}
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hsub : closedThickenedEquilibriumSet h U_c W_c r_tr ⊆ X) :
    IsCompact (perceptionTrainingSet q h U_c W_c r_tr) := by
  rw [perceptionTrainingSet_def]
  exact (isPerceptionObservationPair_iff.mp hp).2.1 _ hsub
    (isCompact_closedThickenedEquilibriumSet hXeq r_tr)

variable [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Sampled gradient map `\Psi_k(u, x) := \nabla \phi_k(u) + H(u)^\top \nabla \psi_k(x)` at
sampling time `k \tau` (`main-corrected-2.tex:472`). -/
noncomputable def sampledGradMap (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) : E_u :=
  approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x

theorem sampledGradMap_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    sampledGradMap grad_ϕ grad_ψ H τ k u x =
      approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x := by
  rfl

@[simp] theorem sampledGradMap_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    sampledGradMap grad_ϕ grad_ψ H τ k u x =
      grad_ϕ ((k : ℝ) * τ) u + (H u).adjoint (grad_ψ ((k : ℝ) * τ) x) := by
  rfl

/-- Projected-gradient update map
`T_k(u, x) := \Pi_{\mathcal{U}_c}\{u - \eta \Psi_k(u, x)\}` used in both the ideal controller
Eq. (4) (`main-corrected-2.tex:472`) and the perception-based controller
Eq. (5) (`main-corrected-2.tex:528–537`). -/
noncomputable def projectedGradStep (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) : E_u :=
  Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x)

theorem projectedGradStep_def (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x =
      Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x) := by
  rfl

@[simp] theorem projectedGradStep_apply (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x =
      Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x) := by
  rfl

/-- Every iterate produced by `projectedGradStep` belongs to the nonempty closed convex control
constraint set `\mathcal{U}_c`. -/
theorem projectedGradStep_mem {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x ∈ U_c :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Ideal full-state feedback projected-gradient controller recursion
`u_{k+1} = \Pi_{\mathcal{U}_c}\{u_k - \eta \Psi_{k+1}(u_k, x_{k+1})\}`
(Eq. (4), `main-corrected-2.tex:472`). -/
def IsIdealControllerSequence (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) : Prop :=
  u_seq 0 ∈ U_c ∧
    ∀ k : ℕ, u_seq (k + 1) =
      projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1))

theorem isIdealControllerSequence_def (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) :
    IsIdealControllerSequence U_c grad_ϕ grad_ψ H τ η x_seq u_seq =
      (u_seq 0 ∈ U_c ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1))) := by
  rfl

theorem isIdealControllerSequence_iff {U_c : Set E_u}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ} {x_seq : ℕ → E_x} {u_seq : ℕ → E_u} :
    IsIdealControllerSequence U_c grad_ϕ grad_ψ H τ η x_seq u_seq ↔
      u_seq 0 ∈ U_c ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1)) :=
  Iff.rfl

/-- **Algorithm 1** (Eq. (5), `main-corrected-2.tex:508–537`): closed-loop perception-based
sampled-data dynamical system
- `x` is continuous on `[0, \infty)` and satisfies `\dot x(t) = f(x(t), u_k, w(t))` on every open
  sampling interval `(k \tau, (k + 1) \tau)` (where `u(t) = u_k` is held constant by the
  zero-order hold),
- `\zeta_k = q(x(k \tau))`,
- `u_{k+1} = \Pi_{\mathcal{U}_c}\{u_k - \eta \Psi_{k+1}(u_k, \hat p(\zeta_{k+1}))\}`,
- `u(t) = u_k` for `t \in [k \tau, (k + 1) \tau)`. -/
def IsPerceptionClosedLoopTrajectory (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x : ℝ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) : Prop :=
  0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
    ContinuousOn x (Ici 0) ∧
    (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
    (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
      HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
    (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
    ∀ k : ℕ, u_seq (k + 1) =
      projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1)))

theorem isPerceptionClosedLoopTrajectory_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x : ℝ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) :
    IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x u_seq ζ_seq =
      (0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        ContinuousOn x (Ici 0) ∧
        (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
        (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
          HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
        (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1)))) := by
  rfl

theorem isPerceptionClosedLoopTrajectory_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U_c : Set E_u} {W : Set E_w}
    {q : E_x → E_z} {p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ}
    {w : ℝ → E_w} {x : ℝ → E_x} {u_seq : ℕ → E_u} {ζ_seq : ℕ → E_z} :
    IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x u_seq ζ_seq ↔
      0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        ContinuousOn x (Ici 0) ∧
        (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
        (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
          HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
        (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1))) :=
  Iff.rfl

end SampledDataRegulation

end Papers.arxiv_2211_10020
