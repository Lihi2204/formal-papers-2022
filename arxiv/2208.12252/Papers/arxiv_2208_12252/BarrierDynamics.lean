module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaskaran Singh Grover, Changliu Liu, Katia
   Sycara, "Control Barrier Functions-based Semi-Definite Programs (CBF-SDPs): Robust Safe
   Control For Dynamic Systems with Relative Degree Two Safety Indices", arXiv:2208.12252v1,
   https://arxiv.org/abs/2208.12252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Relative-Degree-Two Control Barrier Dynamics and Forward Invariance

Formalization under standard Lean axioms of the coupled parameter-affine human-robot single-
integrator dynamics, first and second time derivatives of a planar control barrier function (safety
index) $h : \mathbb{R}^2 \to \mathbb{R}$, affine-in-control second-order CBF inequality
coefficients, smoothness bridges, and second-order scalar comparison forward-invariance theorems on
`EuclideanSpace ℝ (Fin 2)` and parameter space `EuclideanSpace ℝ (Fin p)`.

## Main declarations

* `Papers.arxiv_2208_12252.humanVelocity`, `Papers.arxiv_2208_12252.IsCoupledTrajectoryOn`,
  `Papers.arxiv_2208_12252.safeSet`: coupled parameter-affine human velocity
  $\dot{\boldsymbol{x}}_A = \boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R)\boldsymbol{\theta}
  + \boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R)$, velocity-controlled robot trajectory
  predicate on a time domain $I \subseteq \mathbb{R}$, and superlevel safe set
  $\mathcal{S} = \{\boldsymbol{x} \in \mathbb{R}^2 \mid h(\boldsymbol{x}) \ge 0\}$.
* `Papers.arxiv_2208_12252.barrierW`, `Papers.arxiv_2208_12252.barrierV`,
  `Papers.arxiv_2208_12252.barrierFirstDeriv`,
  `Papers.arxiv_2208_12252.barrierFirstDeriv_eq_inner_gradient`,
  `Papers.arxiv_2208_12252.hasDerivAt_barrier_comp`,
  `Papers.arxiv_2208_12252.hasDerivWithinAt_barrier_comp`: first barrier derivative
  $\dot{h} = \boldsymbol{w}(\boldsymbol{x}_A, \boldsymbol{x}_R)^\top \boldsymbol{\theta}
  + v(\boldsymbol{x}_A, \boldsymbol{x}_R)$ and chain-rule differentiation along trajectories.
* `Papers.arxiv_2208_12252.jacobianWA`, `Papers.arxiv_2208_12252.jacobianWR`,
  `Papers.arxiv_2208_12252.gradVA`, `Papers.arxiv_2208_12252.gradVR`,
  `Papers.arxiv_2208_12252.cbfMatC`, `Papers.arxiv_2208_12252.cbfVecD`,
  `Papers.arxiv_2208_12252.cbfMatH`, `Papers.arxiv_2208_12252.cbfVecF`,
  `Papers.arxiv_2208_12252.cbfScalarG`, `Papers.arxiv_2208_12252.barrierSecondDeriv`:
  partial Jacobians, partial gradients, relative-degree-two CBF coefficients
  $(C, \boldsymbol{d}, H, \boldsymbol{f}, g)$, and second barrier derivative $\ddot{h}$.
* `Papers.arxiv_2208_12252.hasDerivAt_barrierFirstDeriv_comp`,
  `Papers.arxiv_2208_12252.hasDerivWithinAt_barrierFirstDeriv_comp`,
  `Papers.arxiv_2208_12252.differentiable_of_contDiff_two`,
  `Papers.arxiv_2208_12252.contDiff_uncurry_barrierW`,
  `Papers.arxiv_2208_12252.differentiable_uncurry_barrierW`,
  `Papers.arxiv_2208_12252.contDiff_uncurry_barrierV`,
  `Papers.arxiv_2208_12252.differentiable_uncurry_barrierV`,
  `Papers.arxiv_2208_12252.cbfSecondOrderIneq_iff_affine_ineq`: chain-rule differentiation for
  $\ddot{h}$, $C^2$/$C^1$ smoothness bridges, and equivalence between
  $\ddot{h} + \alpha \dot{h} + \beta h \ge 0$ and the affine control inequality
  $(\boldsymbol{\theta}^\top C + \boldsymbol{d})\boldsymbol{u}_R \le
  \boldsymbol{\theta}^\top H \boldsymbol{\theta} + \boldsymbol{f}^\top \boldsymbol{\theta} + g$.
* `Papers.arxiv_2208_12252.secondOrder_barrier_nonneg_of_real_roots`,
  `Papers.arxiv_2208_12252.secondOrder_barrier_nonneg_of_discriminant`,
  `Papers.arxiv_2208_12252.mem_safeSet_of_coupledTrajectory_affine_ineq`,
  `Papers.arxiv_2208_12252.mem_safeSet_of_coupledTrajectory_affine_ineq_roots`:
  second-order comparison theorem on $[0, \infty)$ under real characteristic roots and forward
  invariance of $\mathcal{S}$ along coupled closed-loop trajectories, instantiated on a concrete
  planar disk-avoidance benchmark (`planarDiskBarrier`).

## Source correspondence

* Section 1 (eqs. (1)–(2), `main.tex`, lines 71–80): `humanVelocity`, `IsCoupledTrajectoryOn`.
* Subsection 1.1 (eq. (3), `main.tex`, line 111): `safeSet`.
* Subsection 1.1 (eqs. (4)–(5), `main.tex`, lines 114–122): `barrierW`, `barrierV`,
  `barrierFirstDeriv`, `barrierFirstDeriv_eq_inner_gradient`, `hasDerivAt_barrier_comp`,
  `hasDerivWithinAt_barrier_comp`.
* Subsection 1.1 (eqs. (6)–(9), `main.tex`, lines 123–155): `jacobianWA`, `jacobianWR`, `gradVA`,
  `gradVR`, `cbfMatC`, `cbfVecD`, `cbfMatH`, `cbfVecF`, `cbfScalarG`, `barrierSecondDeriv`,
  `hasDerivAt_barrierFirstDeriv_comp`, `hasDerivWithinAt_barrierFirstDeriv_comp`,
  `cbfSecondOrderIneq_iff_affine_ineq`.
* Subsection 1.1 (`main.tex`, line 136): `secondOrder_barrier_nonneg_of_real_roots`,
  `secondOrder_barrier_nonneg_of_discriminant`, `mem_safeSet_of_coupledTrajectory_affine_ineq`,
  `mem_safeSet_of_coupledTrajectory_affine_ineq_roots`.

## Formalization Notes

* `cbfMatH` is formalized verbatim as $\frac{\partial \boldsymbol{w}}{\partial \boldsymbol{x}_A}
  \boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R)$ without assuming matrix symmetry.
* For "suitably chosen constants $\alpha, \beta$" in `main.tex` (Subsection 1.1, line 136),
  `secondOrder_barrier_nonneg_of_discriminant` and `mem_safeSet_of_coupledTrajectory_affine_ineq`
  explicitly state the real-root condition `4 * β ≤ α ^ 2` and initial barrier-rate inequality
  `0 ≤ ḣ(0) + ((α - √(α ^ 2 - 4 * β)) / 2) * h(0)` (while
  `secondOrder_barrier_nonneg_of_real_roots` and
  `mem_safeSet_of_coupledTrajectory_affine_ineq_roots` handle arbitrary factored real roots).
-/

public section

namespace Papers.arxiv_2208_12252

open Filter Function Set
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

/-! ## Private Inner-Product, Matrix, and Partial-Derivative Helpers -/

private lemma inner_transpose_toEuclideanLin_left {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have htr : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [htr, LinearMap.adjoint_inner_left]

private lemma inner_transpose_toEuclideanLin_right {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm, inner_transpose_toEuclideanLin_left, real_inner_comm]

private lemma hasDerivWithinAt_uncurry_comp
    {E₁ E₂ Z : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : E₁ → E₂ → Z} {x₁ : ℝ → E₁} {x₂ : ℝ → E₂} {dx₁ : E₁} {dx₂ : E₂} {I : Set ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₁ t, x₂ t))
    (hx₁ : HasDerivWithinAt x₁ dx₁ I t) (hx₂ : HasDerivWithinAt x₂ dx₂ I t) :
    HasDerivWithinAt (fun s ↦ F (x₁ s) (x₂ s))
      (fderiv ℝ (fun y ↦ F y (x₂ t)) (x₁ t) dx₁ +
        fderiv ℝ (fun z ↦ F (x₁ t) z) (x₂ t) dx₂) I t := by
  let L := fderiv ℝ (Function.uncurry F) (x₁ t, x₂ t)
  have hL : HasFDerivAt (Function.uncurry F) L (x₁ t, x₂ t) := hF.hasFDerivAt
  have h1 : HasFDerivAt (fun y ↦ F y (x₂ t))
      (L.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) (x₁ t) := by
    change HasFDerivAt (Function.uncurry F ∘ fun y ↦ (y, x₂ t))
      (L.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) (x₁ t)
    exact HasFDerivAt.comp (x₁ t) hL (hasFDerivAt_prodMk_left (𝕜 := ℝ) (x₁ t) (x₂ t))
  have h2 : HasFDerivAt (fun z ↦ F (x₁ t) z)
      (L.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) (x₂ t) := by
    change HasFDerivAt (Function.uncurry F ∘ fun z ↦ (x₁ t, z))
      (L.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) (x₂ t)
    exact HasFDerivAt.comp (x₂ t) hL (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x₁ t) (x₂ t))
  have hpair : HasDerivWithinAt (fun s ↦ (x₁ s, x₂ s)) (dx₁, dx₂) I t :=
    HasDerivWithinAt.prodMk hx₁ hx₂
  have hchain : HasDerivWithinAt (Function.uncurry F ∘ fun s ↦ (x₁ s, x₂ s)) (L (dx₁, dx₂)) I t :=
    hL.comp_hasDerivWithinAt t hpair
  refine hchain.congr_deriv ?_
  have hsplit : (dx₁, dx₂) = (dx₁, 0) + (0, dx₂) := by ext <;> simp
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, ← hsplit]

/-! ## 1. Parameter-Affine Coupled System Dynamics and Safe Set -/

section DynamicsAndSafeSet

/-- Parameter-affine closed-loop velocity
$\dot{\boldsymbol{x}}_A = \boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R)\boldsymbol{\theta}
+ \boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R)$ of the planar human state
`xA : EuclideanSpace ℝ (Fin 2)` given robot state `xR : EuclideanSpace ℝ (Fin 2)` and parameter
vector `θ : EuclideanSpace ℝ (Fin p)`. -/
noncomputable def humanVelocity {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin p)) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (G xA xR).toEuclideanLin θ + f xA xR

theorem humanVelocity_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin p)) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    humanVelocity G f θ xA xR = (G xA xR).toEuclideanLin θ + f xA xR := by rfl

@[simp, grind =]
theorem humanVelocity_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin p)) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    humanVelocity G f θ xA xR = (G xA xR).toEuclideanLin θ + f xA xR := by rfl

/-- Coupled continuous-time human-robot single-integrator trajectory predicate on a time domain
`I : Set ℝ`: both curves `xA` and `xR` are continuous on `I`, `xA` evolves with velocity
`humanVelocity G f θ (xA t) (xR t)` within `I`, and `xR` evolves with velocity control `uR t`
within `I`. -/
def IsCoupledTrajectoryOn {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin p)) (uR : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ)
    (xA xR : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContinuousOn xA I ∧ ContinuousOn xR I ∧
    (∀ t ∈ I, HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt xR (uR t) I t)

theorem isCoupledTrajectoryOn_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (θ : EuclideanSpace ℝ (Fin p)) (uR : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ)
    (xA xR : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTrajectoryOn G f θ uR I xA xR =
      (ContinuousOn xA I ∧ ContinuousOn xR I ∧
        (∀ t ∈ I, HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt xR (uR t) I t)) := by rfl

@[simp, grind =]
theorem isCoupledTrajectoryOn_iff {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ : EuclideanSpace ℝ (Fin p)} {uR : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledTrajectoryOn G f θ uR I xA xR ↔
      ContinuousOn xA I ∧ ContinuousOn xR I ∧
        (∀ t ∈ I, HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt xR (uR t) I t) := by rfl

namespace IsCoupledTrajectoryOn

variable {p : ℕ}
  {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
  {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {θ : EuclideanSpace ℝ (Fin p)} {uR : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
  {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)}

theorem continuousOn_human (h : IsCoupledTrajectoryOn G f θ uR I xA xR) : ContinuousOn xA I :=
  h.1

theorem continuousOn_robot (h : IsCoupledTrajectoryOn G f θ uR I xA xR) : ContinuousOn xR I :=
  h.2.1

theorem hasDerivWithinAt_human (h : IsCoupledTrajectoryOn G f θ uR I xA xR) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t :=
  h.2.2.1 t ht

theorem hasDerivWithinAt_robot (h : IsCoupledTrajectoryOn G f θ uR I xA xR) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt xR (uR t) I t :=
  h.2.2.2 t ht

/-- Restricting the time domain preserves `IsCoupledTrajectoryOn`. -/
theorem mono (h : IsCoupledTrajectoryOn G f θ uR I xA xR) (hJI : J ⊆ I) :
    IsCoupledTrajectoryOn G f θ uR J xA xR :=
  ⟨h.1.mono hJI, h.2.1.mono hJI,
    fun _ ht ↦ (h.hasDerivWithinAt_human (hJI ht)).mono hJI,
    fun _ ht ↦ (h.hasDerivWithinAt_robot (hJI ht)).mono hJI⟩

/-- At any interior time `t > 0` of `Set.Ici 0`, a coupled trajectory on `[0, ∞)` has two-sided
derivatives `humanVelocity G f θ (xA t) (xR t)` and `uR t`. -/
theorem hasDerivAt_of_pos (h : IsCoupledTrajectoryOn G f θ uR (Ici 0) xA xR) {t : ℝ} (ht : 0 < t) :
    HasDerivAt xA (humanVelocity G f θ (xA t) (xR t)) t ∧ HasDerivAt xR (uR t) t :=
  ⟨(h.hasDerivWithinAt_human ht.le).hasDerivAt (Ici_mem_nhds ht),
    (h.hasDerivWithinAt_robot ht.le).hasDerivAt (Ici_mem_nhds ht)⟩

end IsCoupledTrajectoryOn

/-- Pointwise two-sided `HasDerivAt` at every point of `I` yields `IsCoupledTrajectoryOn` on `I`. -/
theorem isCoupledTrajectoryOn_of_hasDerivAt {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ : EuclideanSpace ℝ (Fin p)} {uR : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxA : ∀ t ∈ I, HasDerivAt xA (humanVelocity G f θ (xA t) (xR t)) t)
    (hxR : ∀ t ∈ I, HasDerivAt xR (uR t) t) :
    IsCoupledTrajectoryOn G f θ uR I xA xR :=
  ⟨fun t ht ↦ (hxA t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (hxR t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (hxA t ht).hasDerivWithinAt,
    fun t ht ↦ (hxR t ht).hasDerivWithinAt⟩

/-- On `Set.univ`, `IsCoupledTrajectoryOn` is equivalent to global two-sided `HasDerivAt` for both
trajectories. -/
theorem isCoupledTrajectoryOn_univ_iff {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ : EuclideanSpace ℝ (Fin p)} {uR : ℝ → EuclideanSpace ℝ (Fin 2)}
    {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledTrajectoryOn G f θ uR univ xA xR ↔
      (∀ t, HasDerivAt xA (humanVelocity G f θ (xA t) (xR t)) t) ∧
        (∀ t, HasDerivAt xR (uR t) t) := by
  refine ⟨fun h ↦ ⟨fun t ↦ hasDerivWithinAt_univ.mp (h.hasDerivWithinAt_human (mem_univ t)),
    fun t ↦ hasDerivWithinAt_univ.mp (h.hasDerivWithinAt_robot (mem_univ t))⟩,
    fun h ↦ isCoupledTrajectoryOn_of_hasDerivAt (fun t _ ↦ h.1 t) (fun t _ ↦ h.2 t)⟩

/-- Planar superlevel safe set $\mathcal{S} = \{\boldsymbol{x} \in \mathbb{R}^2 \mid
h(\boldsymbol{x}) \ge 0\}$ defined by a scalar safety index `h`. -/
def safeSet (h : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ h x}

theorem safeSet_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    safeSet h = {x | 0 ≤ h x} := by rfl

@[simp, grind =]
theorem mem_safeSet_iff {h : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ safeSet h ↔ 0 ≤ h x := by rfl

/-- For any continuous safety index `h`, `safeSet h` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_safeSet {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Continuous h) :
    IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh

end DynamicsAndSafeSet

/-! ## 2. First Barrier Derivative and Auxiliary Maps $\boldsymbol{w}, v$ -/

section FirstBarrierDerivative

/-- Parameter-sensitivity vector
$\boldsymbol{w}(\boldsymbol{x}_A, \boldsymbol{x}_R) \coloneqq
\boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R)^\top
\nabla_{\boldsymbol{x}_A} h(\boldsymbol{x}_A)$ in the first time derivative of `h`. -/
noncomputable def barrierW {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin p) :=
  (G xA xR)ᵀ.toEuclideanLin (gradient h xA)

theorem barrierW_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierW G h xA xR = (G xA xR)ᵀ.toEuclideanLin (gradient h xA) := by rfl

@[simp, grind =]
theorem barrierW_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierW G h xA xR = (G xA xR)ᵀ.toEuclideanLin (gradient h xA) := by rfl

/-- Drift Lie-derivative term
$v(\boldsymbol{x}_A, \boldsymbol{x}_R) \coloneqq
\boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R)^\top
\nabla_{\boldsymbol{x}_A} h(\boldsymbol{x}_A)$ in the first time derivative of `h`. -/
noncomputable def barrierV
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪f xA xR, gradient h xA⟫_ℝ

theorem barrierV_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierV f h xA xR = ⟪f xA xR, gradient h xA⟫_ℝ := by rfl

@[simp, grind =]
theorem barrierV_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierV f h xA xR = ⟪f xA xR, gradient h xA⟫_ℝ := by rfl

/-- First barrier time derivative expression
$\dot{h} = \boldsymbol{w}(\boldsymbol{x}_A, \boldsymbol{x}_R)^\top \boldsymbol{\theta}
+ v(\boldsymbol{x}_A, \boldsymbol{x}_R)$, affine in $\boldsymbol{\theta}$ and independent of the
robot velocity input $\boldsymbol{u}_R$. -/
noncomputable def barrierFirstDeriv {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪barrierW G h xA xR, θ⟫_ℝ + barrierV f h xA xR

theorem barrierFirstDeriv_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierFirstDeriv G f h θ xA xR = ⟪barrierW G h xA xR, θ⟫_ℝ + barrierV f h xA xR := by rfl

@[simp, grind =]
theorem barrierFirstDeriv_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR : EuclideanSpace ℝ (Fin 2)) :
    barrierFirstDeriv G f h θ xA xR = ⟪barrierW G h xA xR, θ⟫_ℝ + barrierV f h xA xR := by rfl

/-- The directional inner product $\langle \nabla h(\boldsymbol{x}_A), \dot{\boldsymbol{x}}_A
\rangle$ equals the parameter-affine expression `barrierFirstDeriv G f h θ xA xR`. -/
theorem barrierFirstDeriv_eq_inner_gradient {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradient h xA, humanVelocity G f θ xA xR⟫_ℝ = barrierFirstDeriv G f h θ xA xR := by
  rw [humanVelocity_apply, inner_add_right, ← inner_transpose_toEuclideanLin_left,
    real_inner_comm (f xA xR) (gradient h xA), barrierFirstDeriv_apply, barrierW_apply,
    barrierV_apply]

/-- Chain rule for `h ∘ xA` within a time domain `I`: if `h` is differentiable at `xA t` and `xA`
has derivative `humanVelocity G f θ (xA t) (xR t)` within `I` at `t`, then `h ∘ xA` has derivative
`barrierFirstDeriv G f h θ (xA t) (xR t)` within `I` at `t`. -/
theorem hasDerivWithinAt_barrier_comp {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h (xA t))
    (hxA : HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t) :
    HasDerivWithinAt (h ∘ xA) (barrierFirstDeriv G f h θ (xA t) (xR t)) I t := by
  rw [← barrierFirstDeriv_eq_inner_gradient, inner_gradient_left]
  exact hh.hasFDerivAt.comp_hasDerivWithinAt t hxA

/-- Two-sided chain rule for `h ∘ xA` at time `t`: if `h` is differentiable at `xA t` and `xA` has
derivative `humanVelocity G f θ (xA t) (xR t)` at `t`, then `h ∘ xA` has derivative
`barrierFirstDeriv G f h θ (xA t) (xR t)` at `t`. -/
theorem hasDerivAt_barrier_comp {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {xA xR : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hh : DifferentiableAt ℝ h (xA t))
    (hxA : HasDerivAt xA (humanVelocity G f θ (xA t) (xR t)) t) :
    HasDerivAt (h ∘ xA) (barrierFirstDeriv G f h θ (xA t) (xR t)) t := by
  rw [← hasDerivWithinAt_univ] at hxA ⊢
  exact hasDerivWithinAt_barrier_comp hh hxA

end FirstBarrierDerivative

/-! ## 3. Second Barrier Derivative, CBF Coefficients, and Smoothness Bridges -/

section SecondBarrierDerivative

/-- Partial Jacobian matrix $\frac{\partial \boldsymbol{w}}{\partial \boldsymbol{x}_A} \in
\mathbb{R}^{p \times 2}$ of `barrierW G h` with respect to the human state `xA`. -/
noncomputable def jacobianWA {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin p) (Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (fun y ↦ barrierW G h y xR) xA).toLinearMap

theorem jacobianWA_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    jacobianWA G h xA xR =
      Matrix.toEuclideanLin.symm (fderiv ℝ (fun y ↦ barrierW G h y xR) xA).toLinearMap := by rfl

@[simp, grind =]
theorem jacobianWA_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    jacobianWA G h xA xR =
      Matrix.toEuclideanLin.symm (fderiv ℝ (fun y ↦ barrierW G h y xR) xA).toLinearMap := by rfl

/-- Partial Jacobian matrix $\frac{\partial \boldsymbol{w}}{\partial \boldsymbol{x}_R} \in
\mathbb{R}^{p \times 2}$ of `barrierW G h` with respect to the robot state `xR`. -/
noncomputable def jacobianWR {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin p) (Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (fun z ↦ barrierW G h xA z) xR).toLinearMap

theorem jacobianWR_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    jacobianWR G h xA xR =
      Matrix.toEuclideanLin.symm (fderiv ℝ (fun z ↦ barrierW G h xA z) xR).toLinearMap := by rfl

@[simp, grind =]
theorem jacobianWR_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    jacobianWR G h xA xR =
      Matrix.toEuclideanLin.symm (fderiv ℝ (fun z ↦ barrierW G h xA z) xR).toLinearMap := by rfl

/-- Partial gradient $\nabla_{\boldsymbol{x}_A} v(\boldsymbol{x}_A, \boldsymbol{x}_R) \in
\mathbb{R}^2$ of `barrierV f h` with respect to the human state `xA`. -/
noncomputable def gradVA
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  gradient (fun y ↦ barrierV f h y xR) xA

theorem gradVA_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    gradVA f h xA xR = gradient (fun y ↦ barrierV f h y xR) xA := by rfl

@[simp, grind =]
theorem gradVA_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    gradVA f h xA xR = gradient (fun y ↦ barrierV f h y xR) xA := by rfl

/-- Partial gradient $\nabla_{\boldsymbol{x}_R} v(\boldsymbol{x}_A, \boldsymbol{x}_R) \in
\mathbb{R}^2$ of `barrierV f h` with respect to the robot state `xR`. -/
noncomputable def gradVR
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  gradient (fun z ↦ barrierV f h xA z) xR

theorem gradVR_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    gradVR f h xA xR = gradient (fun z ↦ barrierV f h xA z) xR := by rfl

@[simp, grind =]
theorem gradVR_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    gradVR f h xA xR = gradient (fun z ↦ barrierV f h xA z) xR := by rfl

/-- Control-matrix coefficient $C \coloneqq -\frac{\partial \boldsymbol{w}}{\partial
\boldsymbol{x}_R} \in \mathbb{R}^{p \times 2}$ in the relative-degree-two CBF inequality. -/
noncomputable def cbfMatC {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin p) (Fin 2) ℝ :=
  -jacobianWR G h xA xR

theorem cbfMatC_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfMatC G h xA xR = -jacobianWR G h xA xR := by rfl

@[simp, grind =]
theorem cbfMatC_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfMatC G h xA xR = -jacobianWR G h xA xR := by rfl

/-- Control-vector coefficient $\boldsymbol{d} \coloneqq -\nabla_{\boldsymbol{x}_R} v \in
\mathbb{R}^2$ in the relative-degree-two CBF inequality. -/
noncomputable def cbfVecD
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -gradVR f h xA xR

theorem cbfVecD_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfVecD f h xA xR = -gradVR f h xA xR := by rfl

@[simp, grind =]
theorem cbfVecD_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfVecD f h xA xR = -gradVR f h xA xR := by rfl

/-- Quadratic parameter matrix $H \coloneqq \frac{\partial \boldsymbol{w}}{\partial
\boldsymbol{x}_A}\boldsymbol{G}(\boldsymbol{x}_A, \boldsymbol{x}_R) \in \mathbb{R}^{p \times p}$ in
the relative-degree-two CBF inequality. -/
noncomputable def cbfMatH {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin p) (Fin p) ℝ :=
  jacobianWA G h xA xR * G xA xR

theorem cbfMatH_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfMatH G h xA xR = jacobianWA G h xA xR * G xA xR := by rfl

@[simp, grind =]
theorem cbfMatH_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfMatH G h xA xR = jacobianWA G h xA xR * G xA xR := by rfl

/-- Linear parameter vector
$\boldsymbol{f} \coloneqq \frac{\partial \boldsymbol{w}}{\partial \boldsymbol{x}_A}
\boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R) + \boldsymbol{G}(\boldsymbol{x}_A,
\boldsymbol{x}_R)^\top \nabla_{\boldsymbol{x}_A} v + \alpha \boldsymbol{w}(\boldsymbol{x}_A,
\boldsymbol{x}_R) \in \mathbb{R}^p$ in the relative-degree-two CBF inequality. -/
noncomputable def cbfVecF {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin p) :=
  (jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
    (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR) +
    α • barrierW G h xA xR

theorem cbfVecF_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfVecF G f h α xA xR =
      (jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
        (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR) +
        α • barrierW G h xA xR := by rfl

@[simp, grind =]
theorem cbfVecF_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfVecF G f h α xA xR =
      (jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
        (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR) +
        α • barrierW G h xA xR := by rfl

/-- Constant scalar term
$g \coloneqq \nabla_{\boldsymbol{x}_A} v^\top \boldsymbol{f}(\boldsymbol{x}_A, \boldsymbol{x}_R)
+ \alpha v(\boldsymbol{x}_A, \boldsymbol{x}_R) + \beta h(\boldsymbol{x}_A)$ in the
relative-degree-two CBF inequality. -/
noncomputable def cbfScalarG
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α β : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪gradVA f h xA xR, f xA xR⟫_ℝ + α * barrierV f h xA xR + β * h xA

theorem cbfScalarG_def
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α β : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfScalarG f h α β xA xR =
      ⟪gradVA f h xA xR, f xA xR⟫_ℝ + α * barrierV f h xA xR + β * h xA := by rfl

@[simp, grind =]
theorem cbfScalarG_apply
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (α β : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfScalarG f h α β xA xR =
      ⟪gradVA f h xA xR, f xA xR⟫_ℝ + α * barrierV f h xA xR + β * h xA := by rfl

/-- Second barrier time derivative $\ddot{h}$ expanded in terms of the robot velocity control
`uR` and parameter vector `θ`. -/
noncomputable def barrierSecondDeriv {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR uR : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪(jacobianWR G h xA xR)ᵀ.toEuclideanLin θ + gradVR f h xA xR, uR⟫_ℝ +
    ⟪θ, (cbfMatH G h xA xR).toEuclideanLin θ⟫_ℝ +
    ⟪(jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
      (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR), θ⟫_ℝ +
    ⟪gradVA f h xA xR, f xA xR⟫_ℝ

theorem barrierSecondDeriv_def {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR uR : EuclideanSpace ℝ (Fin 2)) :
    barrierSecondDeriv G f h θ xA xR uR =
      ⟪(jacobianWR G h xA xR)ᵀ.toEuclideanLin θ + gradVR f h xA xR, uR⟫_ℝ +
        ⟪θ, (cbfMatH G h xA xR).toEuclideanLin θ⟫_ℝ +
        ⟪(jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
          (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR), θ⟫_ℝ +
        ⟪gradVA f h xA xR, f xA xR⟫_ℝ := by rfl

@[simp, grind =]
theorem barrierSecondDeriv_apply {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (xA xR uR : EuclideanSpace ℝ (Fin 2)) :
    barrierSecondDeriv G f h θ xA xR uR =
      ⟪(jacobianWR G h xA xR)ᵀ.toEuclideanLin θ + gradVR f h xA xR, uR⟫_ℝ +
        ⟪θ, (cbfMatH G h xA xR).toEuclideanLin θ⟫_ℝ +
        ⟪(jacobianWA G h xA xR).toEuclideanLin (f xA xR) +
          (G xA xR)ᵀ.toEuclideanLin (gradVA f h xA xR), θ⟫_ℝ +
        ⟪gradVA f h xA xR, f xA xR⟫_ℝ := by rfl

/-- Chain rule for the second barrier derivative within a time domain `I`: if `Function.uncurry
(barrierW G h)` and `Function.uncurry (barrierV f h)` are differentiable at `(xA t, xR t)` and
`(xA, xR)` have derivatives `(humanVelocity G f θ (xA t) (xR t), uR t)` within `I` at `t`, then
`s ↦ barrierFirstDeriv G f h θ (xA s) (xR s)` has derivative
`barrierSecondDeriv G f h θ (xA t) (xR t) (uR t)` within `I` at `t`. -/
theorem hasDerivWithinAt_barrierFirstDeriv_comp {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {t : ℝ}
    (hW : DifferentiableAt ℝ (Function.uncurry (barrierW G h)) (xA t, xR t))
    (hV : DifferentiableAt ℝ (Function.uncurry (barrierV f h)) (xA t, xR t))
    (hxA : HasDerivWithinAt xA (humanVelocity G f θ (xA t) (xR t)) I t)
    (hxR : HasDerivWithinAt xR (uR t) I t) :
    HasDerivWithinAt (fun s ↦ barrierFirstDeriv G f h θ (xA s) (xR s))
      (barrierSecondDeriv G f h θ (xA t) (xR t) (uR t)) I t := by
  let a := xA t
  let b := xR t
  let da := humanVelocity G f θ a b
  have hdW : HasDerivWithinAt (fun s ↦ barrierW G h (xA s) (xR s))
      ((jacobianWA G h a b).toEuclideanLin da +
        (jacobianWR G h a b).toEuclideanLin (uR t)) I t := by
    refine (hasDerivWithinAt_uncurry_comp hW hxA hxR).congr_deriv ?_
    simp [a, b, da, jacobianWA_apply, jacobianWR_apply]
  have hdWθ : HasDerivWithinAt (fun s ↦ ⟪barrierW G h (xA s) (xR s), θ⟫_ℝ)
      ⟪(jacobianWA G h a b).toEuclideanLin da + (jacobianWR G h a b).toEuclideanLin (uR t), θ⟫_ℝ
      I t := by
    simpa only [inner_zero_right, zero_add] using
      hdW.inner ℝ (hasDerivWithinAt_const t I θ)
  have hdV : HasDerivWithinAt (fun s ↦ barrierV f h (xA s) (xR s))
      (⟪gradVA f h a b, da⟫_ℝ + ⟪gradVR f h a b, uR t⟫_ℝ) I t := by
    refine (hasDerivWithinAt_uncurry_comp hV hxA hxR).congr_deriv ?_
    simp [a, b, da, gradVA_apply, gradVR_apply, inner_gradient_left]
  refine (hdWθ.add hdV).congr_deriv ?_
  have hJA_G : (jacobianWA G h a b).toEuclideanLin ((G a b).toEuclideanLin θ) =
      (cbfMatH G h a b).toEuclideanLin θ := by
    rw [cbfMatH_apply, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply]
  have hJR_u : ⟪(jacobianWR G h a b).toEuclideanLin (uR t), θ⟫_ℝ =
      ⟪(jacobianWR G h a b)ᵀ.toEuclideanLin θ, uR t⟫_ℝ := by
    rw [← inner_transpose_toEuclideanLin_right, real_inner_comm]
  have hVA_G : ⟪gradVA f h a b, (G a b).toEuclideanLin θ⟫_ℝ =
      ⟪(G a b)ᵀ.toEuclideanLin (gradVA f h a b), θ⟫_ℝ :=
    (inner_transpose_toEuclideanLin_left (G a b) (gradVA f h a b) θ).symm
  dsimp only [da]
  rw [humanVelocity_apply, map_add, inner_add_left, inner_add_left, hJA_G, hJR_u,
    real_inner_comm θ ((cbfMatH G h a b).toEuclideanLin θ), inner_add_right, hVA_G,
    barrierSecondDeriv_apply, inner_add_left, inner_add_left]
  ring

/-- Two-sided chain rule for the second barrier derivative at time `t`: if `Function.uncurry
(barrierW G h)` and `Function.uncurry (barrierV f h)` are differentiable at `(xA t, xR t)` and
`(xA, xR)` have derivatives `(humanVelocity G f θ (xA t) (xR t), uR t)` at `t`, then
`s ↦ barrierFirstDeriv G f h θ (xA s) (xR s)` has derivative
`barrierSecondDeriv G f h θ (xA t) (xR t) (uR t)` at `t`. -/
theorem hasDerivAt_barrierFirstDeriv_comp {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hW : DifferentiableAt ℝ (Function.uncurry (barrierW G h)) (xA t, xR t))
    (hV : DifferentiableAt ℝ (Function.uncurry (barrierV f h)) (xA t, xR t))
    (hxA : HasDerivAt xA (humanVelocity G f θ (xA t) (xR t)) t)
    (hxR : HasDerivAt xR (uR t) t) :
    HasDerivAt (fun s ↦ barrierFirstDeriv G f h θ (xA s) (xR s))
      (barrierSecondDeriv G f h θ (xA t) (xR t) (uR t)) t := by
  rw [← hasDerivWithinAt_univ] at hxA hxR ⊢
  exact hasDerivWithinAt_barrierFirstDeriv_comp hW hV hxA hxR

/-! ### Smoothness Bridge Lemmas from $C^2$ Barrier and $C^1$ Dynamics -/

private lemma contDiff_one_gradient_of_contDiff_two {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (gradient h) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
    (hh.fderiv_right (by norm_num))

/-- Any $C^2$ planar barrier function `h : EuclideanSpace ℝ (Fin 2) → ℝ` is differentiable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_of_contDiff_two {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ 2 h) : Differentiable ℝ h :=
  hh.differentiable (by norm_num)

/-- Entrywise $C^1$ regularity of `G` and $C^2$ regularity of `h` imply joint $C^1$ regularity of
`Function.uncurry (barrierW G h)`. -/
theorem contDiff_uncurry_barrierW_of_entrywise {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hG : ∀ i j,
      ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ G q.1 q.2 i j)) :
    ContDiff ℝ 1 (Function.uncurry (barrierW G h)) := by
  have hgrad : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      gradient h q.1) := (contDiff_one_gradient_of_contDiff_two hh).comp contDiff_fst
  have hgrad_coord := contDiff_euclidean.mp hgrad
  refine contDiff_euclidean.mpr fun j ↦ ?_
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Function.uncurry (barrierW G h) q j) =
      fun q ↦ ∑ i : Fin 2, G q.1 q.2 i j * gradient h q.1 i := by
    ext q
    simp [Function.uncurry, barrierW_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (hG i j).mul (hgrad_coord i)

/-- Entrywise $C^1$ regularity of `G` and $C^2$ regularity of `h` imply joint differentiability of
`Function.uncurry (barrierW G h)`. -/
theorem differentiable_uncurry_barrierW_of_entrywise {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hG : ∀ i j,
      ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ G q.1 q.2 i j)) :
    Differentiable ℝ (Function.uncurry (barrierW G h)) :=
  (contDiff_uncurry_barrierW_of_entrywise hh hG).differentiable one_ne_zero

/-- Joint $C^1$ regularity of `Function.uncurry G` (under the elementwise matrix norm) and $C^2$
regularity of `h` imply $C^1$ regularity of `Function.uncurry (barrierW G h)`. -/
theorem contDiff_uncurry_barrierW {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    ContDiff ℝ 1 (Function.uncurry (barrierW G h)) := by
  have hG_pi : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ fun i j ↦ G q.1 q.2 i j) := hG
  exact contDiff_uncurry_barrierW_of_entrywise hh
    (fun i j ↦ contDiff_pi.mp (contDiff_pi.mp hG_pi i) j)

/-- Joint $C^1$ regularity of `Function.uncurry G` (under the elementwise matrix norm) and $C^2$
regularity of `h` imply differentiability of `Function.uncurry (barrierW G h)`. -/
theorem differentiable_uncurry_barrierW {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    Differentiable ℝ (Function.uncurry (barrierW G h)) :=
  (contDiff_uncurry_barrierW hh hG).differentiable one_ne_zero

/-- Joint $C^1$ regularity of `Function.uncurry f` and $C^2$ regularity of `h` imply $C^1$
regularity of `Function.uncurry (barrierV f h)`. -/
theorem contDiff_uncurry_barrierV
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (barrierV f h)) :=
  hf.inner ℝ ((contDiff_one_gradient_of_contDiff_two hh).comp contDiff_fst)

/-- Joint $C^1$ regularity of `Function.uncurry f` and $C^2$ regularity of `h` imply
differentiability of `Function.uncurry (barrierV f h)`. -/
theorem differentiable_uncurry_barrierV
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ 2 h)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Differentiable ℝ (Function.uncurry (barrierV f h)) :=
  (contDiff_uncurry_barrierV hh hf).differentiable one_ne_zero

/-! ### Equivalence of $\ddot{h} + \alpha \dot{h} + \beta h \ge 0$ and Affine Control Inequality -/

/-- Exact algebraic decomposition of $\ddot{h} + \alpha \dot{h} + \beta h$ in terms of the CBF
coefficients $(C, \boldsymbol{d}, H, \boldsymbol{f}, g)$. -/
theorem barrierSecondOrderExpr_eq {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (α β : ℝ)
    (xA xR uR : EuclideanSpace ℝ (Fin 2)) :
    barrierSecondDeriv G f h θ xA xR uR + α * barrierFirstDeriv G f h θ xA xR + β * h xA =
      -⟪(cbfMatC G h xA xR)ᵀ.toEuclideanLin θ + cbfVecD f h xA xR, uR⟫_ℝ +
        (⟪θ, (cbfMatH G h xA xR).toEuclideanLin θ⟫_ℝ +
          ⟪cbfVecF G f h α xA xR, θ⟫_ℝ + cbfScalarG f h α β xA xR) := by
  simp only [barrierSecondDeriv_apply, barrierFirstDeriv_apply, cbfMatC_apply, cbfVecD_apply,
    cbfVecF_apply, cbfScalarG_apply, Matrix.transpose_neg, map_neg, LinearMap.neg_apply,
    inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The second-order CBF differential inequality $\ddot{h} + \alpha \dot{h} + \beta h \ge 0$ holds
if and only if the robot velocity input `uR` satisfies the affine constraint
$(\boldsymbol{\theta}^\top C + \boldsymbol{d})\boldsymbol{u}_R \le
\boldsymbol{\theta}^\top H \boldsymbol{\theta} + \boldsymbol{f}^\top \boldsymbol{\theta} + g$. -/
theorem cbfSecondOrderIneq_iff_affine_ineq {p : ℕ}
    (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (α β : ℝ)
    (xA xR uR : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ barrierSecondDeriv G f h θ xA xR uR + α * barrierFirstDeriv G f h θ xA xR + β * h xA ↔
      ⟪(cbfMatC G h xA xR)ᵀ.toEuclideanLin θ + cbfVecD f h xA xR, uR⟫_ℝ ≤
        ⟪θ, (cbfMatH G h xA xR).toEuclideanLin θ⟫_ℝ +
          ⟪cbfVecF G f h α xA xR, θ⟫_ℝ + cbfScalarG f h α β xA xR := by
  rw [barrierSecondOrderExpr_eq]
  constructor <;> intro hle <;> linarith

end SecondBarrierDerivative

/-! ## 4. Second-Order CBF Differential Inequality and Safe-Set Forward Invariance -/

section ForwardInvariance

private lemma exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg {ψ ψ' : ℝ → ℝ} {r : ℝ}
    (hψ' : ∀ t ∈ Ici 0, HasDerivWithinAt ψ (ψ' t) (Ici 0) t)
    (hineq : ∀ t ∈ Ici 0, 0 ≤ ψ' t + r * ψ t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-r * t) * ψ 0 ≤ ψ t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) * ψ s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (ψ' s + r * ψ s)
  have hψ_cont : ContinuousOn ψ (Ici 0) := fun s hs ↦ (hψ' s hs).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hψ_cont
  have hg_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt g (g' s) (interior (Ici (0 : ℝ))) s := fun s hs ↦ by
    have hs0 : s ∈ Ici (0 : ℝ) := interior_subset hs
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * s))
        (interior (Ici (0 : ℝ))) s := by
      have hd : HasDerivAt (fun τ ↦ Real.exp (r * τ)) (Real.exp (r * s) * (r * 1)) s :=
        ((hasDerivAt_id' s).const_mul r).exp
      simpa only [mul_one, mul_comm] using hd.hasDerivWithinAt
    refine (hexp.mul ((hψ' s hs0).mono interior_subset)).congr_deriv ?_
    dsimp only [g']
    ring
  have hg_nonneg : ∀ s ∈ interior (Ici (0 : ℝ)), 0 ≤ g' s := fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (hineq s (interior_subset hs))
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv hg_nonneg
  have hle : ψ 0 ≤ Real.exp (r * t) * ψ t := by
    simpa only [g, mul_zero, Real.exp_zero, one_mul] using hmono le_rfl ht ht
  calc Real.exp (-r * t) * ψ 0
    _ ≤ Real.exp (-r * t) * (Real.exp (r * t) * ψ t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (Real.exp (-r * t) * Real.exp (r * t)) * ψ t := by ring
    _ = ψ t := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Second-order scalar CBF comparison theorem (factored real roots)**: if `φ` and `φ'` have
derivatives `φ'` and `φ''` within `[0, ∞)` satisfying
`0 ≤ φ'' t + (r₁ + r₂) * φ' t + (r₁ * r₂) * φ t` for all `t ≥ 0`, with `0 ≤ φ 0` and
`0 ≤ φ' 0 + r₁ * φ 0`, then for every `t ≥ 0` both `0 ≤ φ' t + r₁ * φ t` and
`Real.exp (-r₁ * t) * φ 0 ≤ φ t` (hence `0 ≤ φ t`) hold. -/
theorem secondOrder_barrier_nonneg_of_real_roots {φ φ' φ'' : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hφ' : ∀ t ∈ Ici 0, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hφ'' : ∀ t ∈ Ici 0, HasDerivWithinAt φ' (φ'' t) (Ici 0) t)
    (hineq : ∀ t ∈ Ici 0, 0 ≤ φ'' t + (r₁ + r₂) * φ' t + (r₁ * r₂) * φ t)
    (hφ0 : 0 ≤ φ 0) (hd0 : 0 ≤ φ' 0 + r₁ * φ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ' t + r₁ * φ t ∧ Real.exp (-r₁ * t) * φ 0 ≤ φ t ∧ 0 ≤ φ t := by
  have hψ_deriv : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ φ' τ + r₁ * φ τ) (φ'' s + r₁ * φ' s) (Ici 0) s :=
    fun s hs ↦ (hφ'' s hs).add ((hφ' s hs).const_mul r₁)
  have hψ_ineq : ∀ s ∈ Ici 0,
      0 ≤ (φ'' s + r₁ * φ' s) + r₂ * (φ' s + r₁ * φ s) := fun s hs ↦ by
    have h := hineq s hs
    linarith
  have hψ_nonneg : ∀ s ∈ Ici 0, 0 ≤ φ' s + r₁ * φ s := fun s hs ↦
    (mul_nonneg (Real.exp_pos _).le hd0).trans
      (exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg hψ_deriv hψ_ineq hs)
  have hφ_exp : Real.exp (-r₁ * t) * φ 0 ≤ φ t :=
    exp_neg_mul_le_of_hasDerivWithinAt_add_mul_nonneg hφ' hψ_nonneg ht
  exact ⟨hψ_nonneg t ht, hφ_exp, (mul_nonneg (Real.exp_pos _).le hφ0).trans hφ_exp⟩

/-- **Second-order scalar CBF comparison theorem (discriminant form)**: for gains `α, β : ℝ` with
real characteristic roots (`4 * β ≤ α ^ 2`, setting `r₁ = (α - Real.sqrt (α ^ 2 - 4 * β)) / 2`),
if `0 ≤ φ'' t + α * φ' t + β * φ t` on `[0, ∞)` with `0 ≤ φ 0` and
`0 ≤ φ' 0 + ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * φ 0`, then `0 ≤ φ t` for all `t ≥ 0`. -/
theorem secondOrder_barrier_nonneg_of_discriminant {φ φ' φ'' : ℝ → ℝ} {α β : ℝ}
    (hφ' : ∀ t ∈ Ici 0, HasDerivWithinAt φ (φ' t) (Ici 0) t)
    (hφ'' : ∀ t ∈ Ici 0, HasDerivWithinAt φ' (φ'' t) (Ici 0) t)
    (hdisc : 4 * β ≤ α ^ 2)
    (hineq : ∀ t ∈ Ici 0, 0 ≤ φ'' t + α * φ' t + β * φ t)
    (hφ0 : 0 ≤ φ 0)
    (hd0 : 0 ≤ φ' 0 + ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * φ 0) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * t) * φ 0 ≤ φ t ∧ 0 ≤ φ t := by
  let d := Real.sqrt (α ^ 2 - 4 * β)
  let r₁ := (α - d) / 2
  let r₂ := (α + d) / 2
  have hsum : r₁ + r₂ = α := by dsimp only [r₁, r₂]; ring
  have hprod : r₁ * r₂ = β := by
    have hd_sq : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
    calc r₁ * r₂ = (α ^ 2 - d ^ 2) / 4 := by dsimp only [r₁, r₂]; ring
      _ = β := by rw [hd_sq]; ring
  have h := secondOrder_barrier_nonneg_of_real_roots (r₁ := r₁) (r₂ := r₂) hφ' hφ''
    (fun s hs ↦ by rw [hsum, hprod]; exact hineq s hs) hφ0 hd0 ht
  exact ⟨h.2.1, h.2.2⟩

/-- **Safe-set forward invariance (factored gains)**: along any coupled trajectory `(xA, xR)` on
`[0, ∞)` with differentiable `h`, `barrierW G h`, and `barrierV f h`, if `xA 0 ∈ safeSet h`,
`0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) + r₁ * h (xA 0)`, and the affine CBF inequality holds
with `α = r₁ + r₂` and `β = r₁ * r₂` at all `t ≥ 0`, then `xA t ∈ safeSet h` for all `t ≥ 0`. -/
theorem mem_safeSet_of_coupledTrajectory_affine_ineq_roots {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)} {r₁ r₂ : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Ici 0) xA xR)
    (hh : ∀ t ∈ Ici 0, DifferentiableAt ℝ h (xA t))
    (hW : ∀ t ∈ Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierW G h)) (xA t, xR t))
    (hV : ∀ t ∈ Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierV f h)) (xA t, xR t))
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) + r₁ * h (xA 0))
    (haff : ∀ t ∈ Ici 0,
      ⟪(cbfMatC G h (xA t) (xR t))ᵀ.toEuclideanLin θ + cbfVecD f h (xA t) (xR t), uR t⟫_ℝ ≤
        ⟪θ, (cbfMatH G h (xA t) (xR t)).toEuclideanLin θ⟫_ℝ +
          ⟪cbfVecF G f h (r₁ + r₂) (xA t) (xR t), θ⟫_ℝ +
          cbfScalarG f h (r₁ + r₂) (r₁ * r₂) (xA t) (xR t))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h := by
  rw [mem_safeSet_iff] at h0 ⊢
  have hφ' : ∀ s ∈ Ici 0,
      HasDerivWithinAt (h ∘ xA) (barrierFirstDeriv G f h θ (xA s) (xR s)) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_barrier_comp (hh s hs) (htraj.hasDerivWithinAt_human hs)
  have hφ'' : ∀ s ∈ Ici 0,
      HasDerivWithinAt (fun τ ↦ barrierFirstDeriv G f h θ (xA τ) (xR τ))
        (barrierSecondDeriv G f h θ (xA s) (xR s) (uR s)) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_barrierFirstDeriv_comp (hW s hs) (hV s hs)
      (htraj.hasDerivWithinAt_human hs) (htraj.hasDerivWithinAt_robot hs)
  have hineq : ∀ s ∈ Ici 0,
      0 ≤ barrierSecondDeriv G f h θ (xA s) (xR s) (uR s) +
        (r₁ + r₂) * barrierFirstDeriv G f h θ (xA s) (xR s) +
        (r₁ * r₂) * (h ∘ xA) s :=
    fun s hs ↦ (cbfSecondOrderIneq_iff_affine_ineq G f h θ (r₁ + r₂) (r₁ * r₂)
      (xA s) (xR s) (uR s)).mpr (haff s hs)
  exact (secondOrder_barrier_nonneg_of_real_roots hφ' hφ'' hineq h0 hd0 ht).2.2

/-- **Safe-set forward invariance along coupled trajectories**: along any coupled trajectory
`(xA, xR)` on `[0, ∞)` with differentiable `h`, `barrierW G h`, and `barrierV f h`, real-root gains
`α, β` (`4 * β ≤ α ^ 2`), initial safe state `xA 0 ∈ safeSet h`, initial barrier rate condition
`0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) + ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0)`,
and robot control `uR` satisfying the affine CBF inequality at all `t ≥ 0`, the human state stays
in `safeSet h` for all `t ≥ 0`. -/
theorem mem_safeSet_of_coupledTrajectory_affine_ineq {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)} {α β : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Ici 0) xA xR)
    (hh : ∀ t ∈ Ici 0, DifferentiableAt ℝ h (xA t))
    (hW : ∀ t ∈ Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierW G h)) (xA t, xR t))
    (hV : ∀ t ∈ Ici 0, DifferentiableAt ℝ (Function.uncurry (barrierV f h)) (xA t, xR t))
    (hdisc : 4 * β ≤ α ^ 2)
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0))
    (haff : ∀ t ∈ Ici 0,
      ⟪(cbfMatC G h (xA t) (xR t))ᵀ.toEuclideanLin θ + cbfVecD f h (xA t) (xR t), uR t⟫_ℝ ≤
        ⟪θ, (cbfMatH G h (xA t) (xR t)).toEuclideanLin θ⟫_ℝ +
          ⟪cbfVecF G f h α (xA t) (xR t), θ⟫_ℝ +
          cbfScalarG f h α β (xA t) (xR t))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h := by
  let d := Real.sqrt (α ^ 2 - 4 * β)
  let r₁ := (α - d) / 2
  let r₂ := (α + d) / 2
  have hsum : r₁ + r₂ = α := by dsimp only [r₁, r₂]; ring
  have hprod : r₁ * r₂ = β := by
    have hd_sq : d ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
    calc r₁ * r₂ = (α ^ 2 - d ^ 2) / 4 := by dsimp only [r₁, r₂]; ring
      _ = β := by rw [hd_sq]; ring
  exact mem_safeSet_of_coupledTrajectory_affine_ineq_roots (r₁ := r₁) (r₂ := r₂)
    htraj hh hW hV h0 hd0 (fun s hs ↦ by rw [hsum, hprod]; exact haff s hs) ht

/-- Smoothness-discharged corollary of `mem_safeSet_of_coupledTrajectory_affine_ineq` for $C^2$
barrier `h`, $C^1$ dynamics `(G, f)`, and nonnegative real-root gains (`0 ≤ α`, `0 ≤ β`,
`4 * β ≤ α ^ 2`) with nonnegative initial barrier velocity `0 ≤ barrierFirstDeriv G f h θ (xA 0)
(xR 0)`. -/
theorem mem_safeSet_of_coupledTrajectory_contDiff {p : ℕ}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin p)} {α β : ℝ}
    {xA xR uR : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htraj : IsCoupledTrajectoryOn G f θ uR (Ici 0) xA xR)
    (hh : ContDiff ℝ 2 h) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hdisc : 4 * β ≤ α ^ 2)
    (h0 : xA 0 ∈ safeSet h)
    (hd0 : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0))
    (haff : ∀ t ∈ Ici 0,
      ⟪(cbfMatC G h (xA t) (xR t))ᵀ.toEuclideanLin θ + cbfVecD f h (xA t) (xR t), uR t⟫_ℝ ≤
        ⟪θ, (cbfMatH G h (xA t) (xR t)).toEuclideanLin θ⟫_ℝ +
          ⟪cbfVecF G f h α (xA t) (xR t), θ⟫_ℝ +
          cbfScalarG f h α β (xA t) (xR t))
    {t : ℝ} (ht : 0 ≤ t) :
    xA t ∈ safeSet h := by
  have hr₁_nonneg : 0 ≤ (α - Real.sqrt (α ^ 2 - 4 * β)) / 2 := by
    have hle : Real.sqrt (α ^ 2 - 4 * β) ≤ α := by
      calc Real.sqrt (α ^ 2 - 4 * β)
        _ ≤ Real.sqrt (α ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = α := Real.sqrt_sq hα
    linarith
  have hd0' : 0 ≤ barrierFirstDeriv G f h θ (xA 0) (xR 0) +
      ((α - Real.sqrt (α ^ 2 - 4 * β)) / 2) * h (xA 0) :=
    add_nonneg hd0 (mul_nonneg hr₁_nonneg (mem_safeSet_iff.mp h0))
  exact mem_safeSet_of_coupledTrajectory_affine_ineq htraj
    (fun s _ ↦ differentiable_of_contDiff_two hh (xA s))
    (fun s _ ↦ differentiable_uncurry_barrierW hh hG (xA s, xR s))
    (fun s _ ↦ differentiable_uncurry_barrierV hh hf (xA s, xR s))
    hdisc h0 hd0' haff ht

end ForwardInvariance

/-! ## 5. Concrete Relative-Degree-Two Planar Disk-Avoidance Benchmark -/

section PlanarBenchmark

/-- Planar exterior-disk safety index $h(\boldsymbol{x}) = \|\boldsymbol{x}\|^2 - R^2$ on
`EuclideanSpace ℝ (Fin 2)`, representing avoidance of a disk of radius `R` centered at the
origin. -/
noncomputable def planarDiskBarrier (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 - R ^ 2

theorem planarDiskBarrier_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskBarrier R x = ‖x‖ ^ 2 - R ^ 2 := by rfl

@[simp, grind =]
theorem planarDiskBarrier_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiskBarrier R x = ‖x‖ ^ 2 - R ^ 2 := by rfl

/-- `planarDiskBarrier R` is $C^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarDiskBarrier (R : ℝ) : ContDiff ℝ 2 (planarDiskBarrier R) :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- The gradient of `planarDiskBarrier R` at `x` is `2 • x`. -/
@[simp]
theorem gradient_planarDiskBarrier (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (planarDiskBarrier R) x = (2 : ℝ) • x := by
  have hf : fderiv ℝ (planarDiskBarrier R) x = (2 : ℕ) • innerSL ℝ x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - R ^ 2)
        ((2 : ℕ) • innerSL ℝ x - 0) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub (hasFDerivAt_const (R ^ 2) x)
    have h2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - R ^ 2) = planarDiskBarrier R := by
      ext y; simp
    rw [← h2, h1.fderiv, sub_zero]
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, hf]
  simp [two_smul, inner_add_left]

/-- Relative-degree-two actuation of `planarDiskBarrier R`: under repulsive coupling
`f xA xR = xA - xR`, the control-vector coefficient satisfies
`cbfVecD f (planarDiskBarrier R) xA xR = (2 : ℝ) • xA` (nonzero for every `xA ≠ 0`). -/
theorem cbfVecD_planarDiskBarrier_repulsive (R : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    cbfVecD (fun y z ↦ y - z) (planarDiskBarrier R) xA xR = (2 : ℝ) • xA := by
  have hV_eq : (fun z ↦ barrierV (fun y w ↦ y - w) (planarDiskBarrier R) xA z) =
      (fun _ ↦ ⟪xA, (2 : ℝ) • xA⟫_ℝ) - ⇑(innerSL ℝ ((2 : ℝ) • xA)) := by
    ext z
    rw [Pi.sub_apply, barrierV_apply, gradient_planarDiskBarrier, inner_sub_left,
      innerSL_apply_apply, real_inner_comm ((2 : ℝ) • xA) z]
  have hf : fderiv ℝ ((fun _ ↦ ⟪xA, (2 : ℝ) • xA⟫_ℝ) - ⇑(innerSL ℝ ((2 : ℝ) • xA))) xR =
      -innerSL ℝ ((2 : ℝ) • xA) := by
    have h1 := (hasFDerivAt_const ⟪xA, (2 : ℝ) • xA⟫_ℝ xR).sub
      (innerSL ℝ ((2 : ℝ) • xA)).hasFDerivAt
    rw [h1.fderiv, zero_sub]
  rw [cbfVecD_apply, gradVR_apply, hV_eq]
  apply ext_inner_right ℝ
  intro y
  rw [inner_neg_left, inner_gradient_left, hf, neg_apply,
    innerSL_apply_apply, neg_neg]

/-- Partial human-state gradient of `barrierV` for `planarDiskBarrier R` under repulsive coupling
`f y z = y - z`: `gradVA f (planarDiskBarrier R) xA xR = (4 : ℝ) • xA - (2 : ℝ) • xR`. -/
theorem gradVA_planarDiskBarrier_repulsive (R : ℝ) (xA xR : EuclideanSpace ℝ (Fin 2)) :
    gradVA (fun y z ↦ y - z) (planarDiskBarrier R) xA xR =
      (4 : ℝ) • xA - (2 : ℝ) • xR := by
  have hV_eq : (fun y ↦ barrierV (fun w z ↦ w - z) (planarDiskBarrier R) y xR) =
      (fun y ↦ (2 : ℝ) * ‖y‖ ^ 2) - ⇑(innerSL ℝ ((2 : ℝ) • xR)) := by
    ext y
    rw [Pi.sub_apply, barrierV_apply, gradient_planarDiskBarrier, inner_sub_left,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real]
  have hf : fderiv ℝ ((fun y ↦ (2 : ℝ) * ‖y‖ ^ 2) - ⇑(innerSL ℝ ((2 : ℝ) • xR))) xA =
      (2 : ℝ) • ((2 : ℕ) • innerSL ℝ xA) - innerSL ℝ ((2 : ℝ) • xR) := by
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) * ‖y‖ ^ 2)
        ((2 : ℝ) • ((2 : ℕ) • innerSL ℝ xA)) xA :=
      (hasStrictFDerivAt_norm_sq xA).hasFDerivAt.const_mul (2 : ℝ)
    exact (hnorm.sub (innerSL ℝ ((2 : ℝ) • xR)).hasFDerivAt).fderiv
  rw [gradVA_apply, hV_eq]
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, hf, sub_apply, smul_apply, smul_apply, innerSL_apply_apply,
    innerSL_apply_apply, inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, RCLike.conj_to_real]
  ring

/-- Non-degenerate coupled trajectory witness instantiating
`mem_safeSet_of_coupledTrajectory_contDiff` with `p = 2`, zero basis matrix `G _ _ = 0`, nonzero
parameter `θ = (2, 0)`, repulsive drift `f y z = y - z`, and exponentially growing planar
trajectory `xA s = exp s • θ` remaining in `safeSet (planarDiskBarrier 1)` for all `t ≥ 0`. -/
theorem mem_safeSet_planarDiskBarrier_exp_trajectory {t : ℝ} (ht : 0 ≤ t) :
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    (Real.exp t • θ) ∈ safeSet (planarDiskBarrier 1) := by
  intro θ
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y z ↦ y - z
  let xA : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.exp s • θ
  let xR : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let uR : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hθ_inner : ⟪θ, θ⟫_ℝ = 4 := by
    simp [θ]
    norm_num
  have hθ_norm : ‖θ‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, hθ_inner]
  have htraj : IsCoupledTrajectoryOn G f θ uR (Ici 0) xA xR := by
    refine isCoupledTrajectoryOn_of_hasDerivAt (fun s _ ↦ ?_) (fun s _ ↦ hasDerivAt_const s 0)
    have hvel : humanVelocity G f θ (xA s) (xR s) = Real.exp s • θ := by
      simp [G, f, xA, xR, humanVelocity_apply]
    rw [hvel]
    exact (Real.hasDerivAt_exp s).smul_const θ
  have hJA : ∀ y z, jacobianWA G (planarDiskBarrier 1) y z = 0 := by
    intro y z
    have hW_eq : (fun w ↦ barrierW G (planarDiskBarrier 1) w z) = fun _ ↦ 0 := by
      ext w i
      simp [G, barrierW_apply]
    have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) y =
        0 := (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) y).fderiv
    rw [jacobianWA_apply, hW_eq, hfd, ContinuousLinearMap.toLinearMap_zero, map_zero]
  refine mem_safeSet_of_coupledTrajectory_contDiff htraj (contDiff_planarDiskBarrier 1)
    contDiff_const (contDiff_fst.sub contDiff_snd) (α := 2) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (fun s _ ↦ ?_) ht
  · rw [mem_safeSet_iff, planarDiskBarrier_apply]
    dsimp only [xA]
    rw [Real.exp_zero, one_smul, hθ_norm]
    norm_num
  · simp only [G, f, xA, xR, Real.exp_zero, one_smul, sub_zero, barrierFirstDeriv_apply,
      barrierW_apply, barrierV_apply, Matrix.transpose_zero, map_zero, LinearMap.zero_apply,
      inner_zero_left, zero_add, gradient_planarDiskBarrier, inner_smul_right, hθ_inner]
    norm_num
  · rw [inner_zero_right]
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hgradVA : gradVA f (planarDiskBarrier 1) (xA s) (xR s) = (4 : ℝ) • xA s := by
      simpa [f, xR] using gradVA_planarDiskBarrier_repulsive 1 (xA s) 0
    have hxA_inner : ⟪xA s, xA s⟫_ℝ = (Real.exp s) ^ 2 * 4 := by
      dsimp only [xA]
      rw [inner_smul_left, inner_smul_right, hθ_inner, RCLike.conj_to_real]
      ring
    have hxA_norm : ‖xA s‖ ^ 2 = (Real.exp s) ^ 2 * 4 := by
      rw [← real_inner_self_eq_norm_sq, hxA_inner]
    simp only [cbfMatH_apply, hJA, Matrix.zero_mul, map_zero, LinearMap.zero_apply,
      inner_zero_right, cbfVecF_apply, cbfScalarG_apply, hgradVA, barrierW_apply, barrierV_apply,
      planarDiskBarrier_apply, gradient_planarDiskBarrier, G, Matrix.transpose_zero, smul_zero,
      add_zero, inner_zero_left]
    dsimp only [f, xR]
    simp only [sub_zero, inner_smul_left, inner_smul_right, hxA_inner, hxA_norm,
      RCLike.conj_to_real]
    have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp (by assumption)
    nlinarith [sq_nonneg (Real.exp s - 1)]

end PlanarBenchmark

end Papers.arxiv_2208_12252
