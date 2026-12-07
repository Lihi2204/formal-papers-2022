module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Melchers, Daan Crommelin, Barry Koren,
   Vlado Menkovski, Benjamin Sanderse, "Comparison of neural closure models for discretised
   PDEs", arXiv:2210.14675 (v2), https://arxiv.org/abs/2210.14675, DOI:
   https://doi.org/10.1016/j.camwa.2023.04.030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

/-!
# Preliminaries: Neural Closure Models and Training Approaches for Neural ODEs

This module formalizes the mathematical framework of neural closure models for discretised partial
differential equations and the three training methodologies analyzed in Melchers, Crommelin, Koren,
Menkovski, and Sanderse, *Comparison of neural closure models for discretised PDEs*
(`arXiv:2210.14675v2`):

1. **Neural closure models and momentum-conserving forward-difference layers**:
   semi-discrete closure systems $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = f(\mathbf{u}) +
   \mathrm{NN}(\mathbf{u}; \vartheta)$, pure neural ODEs
   $\frac{\mathrm{d}\mathbf{u}}{\mathrm{d}t} = \mathrm{NN}(\mathbf{u}; \vartheta)$, and the
   non-trainable periodic forward-difference output layer $\Delta_{\mathrm{fwd}}$ (defined via
   Mathlib's `fwdDiff`) ensuring discrete momentum conservation and invariance to output bias
   shifts.
2. **Derivative fitting (non-intrusive training)**:
   the mean-square error loss matching predicted and reference time derivatives, its non-negativity
   and exact-fit characterization, zero-closure exactness on non-downsampled coarse trajectories,
   and collocation derivative-estimation perturbation bounds.
3. **Trajectory fitting via discretise-then-optimise**:
   autonomous discrete solver rollouts, trajectory mean-square error and root-mean-square error
   (RMSE) metrics, and zero-closure exactness on coarse ODE rollouts.
4. **Trajectory fitting via optimise-then-discretise (continuous adjoint ODE method)**:
   the continuous-time adjoint ODE system for state adjoints $\mathbf{y}(t)$ and scalar or
   parameter-space gradient accumulators $\mathbf{z}(t)$, the adjoint-sensitivity conservation law,
   terminal gradient recovery at $t = 0$, multi-snapshot interpolating adjoint jumps directly
   coupled to piecewise-smooth adjoint ODE solutions, and the perturbed stationarity
   characterization under adjoint ODE integration error.
5. **Training utilities for chaotic and stiff trajectories**:
   norm-threshold gradient clipping with descent-direction preservation, and contiguous trajectory
   splitting into overlapping sub-trajectories sharing boundary snapshots.

## Main declarations

* `Papers.arxiv_2210_14675.closureModelRHS`: right-hand side
  $f(\mathbf{u}) + \mathrm{NN}(\mathbf{u}; \vartheta)$ of a neural closure model.
* `Papers.arxiv_2210_14675.pureNeuralODERHS`: right-hand side
  $\mathrm{NN}(\mathbf{u}; \vartheta)$ of a pure neural ODE.
* `Papers.arxiv_2210_14675.fwdDiff`: periodic forward-difference operator
  $(\Delta_{\mathrm{fwd}} \mathbf{v})_i = \mathbf{v}_{i+1} - \mathbf{v}_i$ on
  $\mathbb{Z}/N_x\mathbb{Z}$, realized via Mathlib's `fwdDiff 1`.
* `Papers.arxiv_2210_14675.sum_fwdDiff_eq_zero`: discrete momentum conservation
  $\sum_i (\Delta_{\mathrm{fwd}} \mathbf{v})_i = 0$.
* `Papers.arxiv_2210_14675.conservingClosureRHS`: neural closure model with terminal
  $\Delta_{\mathrm{fwd}}$ layer.
* `Papers.arxiv_2210_14675.derivativeFittingLoss`: derivative-fitting MSE loss.
* `Papers.arxiv_2210_14675.discreteTrajectory`: discrete time-stepping rollout of an ODE solver.
* `Papers.arxiv_2210_14675.trajectoryFittingLoss` and
  `Papers.arxiv_2210_14675.trajectoryRMSE`: trajectory-fitting MSE loss and test RMSE.
* `Papers.arxiv_2210_14675.hasDerivAt_adjoint_conservation`,
  `Papers.arxiv_2210_14675.hasDerivAt_adjoint_vector_conservation`,
  `Papers.arxiv_2210_14675.adjoint_vector_terminal_recovery`, and
  `Papers.arxiv_2210_14675.adjoint_multi_snapshot_ode_recovery`: continuous adjoint ODE
  conservation and gradient recovery at $t = 0$.
* `Papers.arxiv_2210_14675.gradientClip`: norm-threshold gradient clipping operator.
* `Papers.arxiv_2210_14675.splitTrajectory` and
  `Papers.arxiv_2210_14675.splitTrajectory_last_eq_next_init`: trajectory splitting and
  inter-segment endpoint continuity.

## Source correspondence

* `2-preliminaries.tex`, Equations (1)–(3) and lines 37–41.
* `2-preliminaries.tex`, Section 2.1, Equation (4).
* `2-preliminaries.tex`, Section 2.2, Equations (5)–(6).
* `2-preliminaries.tex`, Section 2.3, Equations (7a)–(7b).
* `4-numerical-experiments.tex`, lines 75–87 (test RMSE), lines 156–161 (perturbed adjoint
  stationarity), lines 251–255 (gradient clipping), and lines 300–322 / Figure 4
  (, trajectory splitting).
* `6-appendix.tex`, lines 60–62 (zero-closure consistency on non-downsampled coarse data) and
  lines 238–243 / Tables 4–5 (, , forward
  difference conservation and bias invariance).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2210_14675

/-!
### Section 1: Neural Closure Models, Pure Neural ODEs & Forward Difference Layer
-/

/-- The right-hand side $g(\mathbf{u}; \vartheta) = f(\mathbf{u}) +
\mathrm{NN}(\mathbf{u}; \vartheta)$ of a neural closure model combining a coarse semi-discrete PDE
operator $f$ with a parametric neural network closure term $\mathrm{NN}$. -/
def closureModelRHS {E Θ : Type*} [Add E] (f : E → E) (nn : E → Θ → E) (u : E) (ϑ : Θ) : E :=
  f u + nn u ϑ

theorem closureModelRHS_def {E Θ : Type*} [Add E] (f : E → E) (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    closureModelRHS f nn u ϑ = f u + nn u ϑ := by rfl

@[simp, grind =]
theorem closureModelRHS_apply {E Θ : Type*} [Add E] (f : E → E) (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    closureModelRHS f nn u ϑ = f u + nn u ϑ := by rfl

/-- The right-hand side $g(\mathbf{u}; \vartheta) = \mathrm{NN}(\mathbf{u}; \vartheta)$ of a pure
neural ordinary differential equation without a baseline physics term. -/
def pureNeuralODERHS {E Θ : Type*} (nn : E → Θ → E) (u : E) (ϑ : Θ) : E := nn u ϑ

theorem pureNeuralODERHS_def {E Θ : Type*} (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    pureNeuralODERHS nn u ϑ = nn u ϑ := by rfl

@[simp, grind =]
theorem pureNeuralODERHS_apply {E Θ : Type*} (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    pureNeuralODERHS nn u ϑ = nn u ϑ := by rfl

/-- A neural closure model with identically zero baseline operator $f = 0$ reduces to a pure
neural ODE. -/
theorem closureModelRHS_zero {E Θ : Type*} [AddZeroClass E] (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    closureModelRHS (fun _ ↦ (0 : E)) nn u ϑ = pureNeuralODERHS nn u ϑ := by
  simp [closureModelRHS, pureNeuralODERHS]

/-- A neural closure model with identically zero neural network output reduces to the baseline
coarse semi-discrete operator $f$. -/
theorem closureModelRHS_zero_nn {E Θ : Type*} [AddZeroClass E] (f : E → E) (u : E) (ϑ : Θ) :
    closureModelRHS f (fun _ _ ↦ (0 : E)) u ϑ = f u := by simp [closureModelRHS]

/-- The neural closure term equals the residual between the full closure right-hand side and the
coarse semi-discrete operator $f(\mathbf{u})$. -/
theorem closureModelRHS_sub_coarse {E Θ : Type*} [AddCommGroup E]
    (f : E → E) (nn : E → Θ → E) (u : E) (ϑ : Θ) :
    closureModelRHS f nn u ϑ - f u = nn u ϑ := by simp [closureModelRHS]

/-- The periodic forward-difference operator $\Delta_{\mathrm{fwd}}$ on a 1D periodic spatial grid
$\mathbb{Z}/N_x\mathbb{Z}$, defined via Mathlib's forward difference `_root_.fwdDiff 1` so that
$(\Delta_{\mathrm{fwd}} \mathbf{v})_i = \mathbf{v}_{i+1} - \mathbf{v}_i$. -/
def fwdDiff {N_x : ℕ} (v : ZMod N_x → ℝ) : ZMod N_x → ℝ := _root_.fwdDiff (1 : ZMod N_x) v

theorem fwdDiff_def {N_x : ℕ} (v : ZMod N_x → ℝ) :
    fwdDiff v = fun i ↦ v (i + 1) - v i := by rfl

@[simp, grind =]
theorem fwdDiff_apply {N_x : ℕ} (v : ZMod N_x → ℝ) (i : ZMod N_x) :
    fwdDiff v i = v (i + 1) - v i := by rfl

/-- The periodic forward-difference operator distributes over vector addition. -/
theorem fwdDiff_add {N_x : ℕ} (u v : ZMod N_x → ℝ) : fwdDiff (u + v) = fwdDiff u + fwdDiff v :=
  _root_.fwdDiff_add (1 : ZMod N_x) u v

/-- The periodic forward-difference operator commutes with scalar multiplication. -/
theorem fwdDiff_smul {N_x : ℕ} (c : ℝ) (v : ZMod N_x → ℝ) :
    fwdDiff (c • v) = c • fwdDiff v :=
  _root_.fwdDiff_const_smul (1 : ZMod N_x) c v

/-- The periodic forward-difference operator distributes over vector subtraction. -/
theorem fwdDiff_sub {N_x : ℕ} (u v : ZMod N_x → ℝ) : fwdDiff (u - v) = fwdDiff u - fwdDiff v := by
  ext i; simp only [fwdDiff_apply, Pi.sub_apply]; ring

/-- The periodic forward-difference operator commutes with negation. -/
theorem fwdDiff_neg {N_x : ℕ} (v : ZMod N_x → ℝ) : fwdDiff (-v) = -fwdDiff v := by
  ext i; simp only [fwdDiff_apply, Pi.neg_apply]; ring

/-- The periodic forward-difference operator maps the zero vector to zero. -/
@[simp]
theorem fwdDiff_zero {N_x : ℕ} : fwdDiff (0 : ZMod N_x → ℝ) = 0 := by
  ext i; simp only [fwdDiff_apply, Pi.zero_apply, sub_self]

/-- The periodic forward-difference operator packaged as a linear map on
$\mathbb{R}^{\mathbb{Z}/N_x\mathbb{Z}}$. -/
def fwdDiffLinearMap (N_x : ℕ) : (ZMod N_x → ℝ) →ₗ[ℝ] (ZMod N_x → ℝ) where
  toFun := fwdDiff
  map_add' := fwdDiff_add
  map_smul' := fwdDiff_smul

@[simp]
theorem fwdDiffLinearMap_apply {N_x : ℕ} (v : ZMod N_x → ℝ) :
    fwdDiffLinearMap N_x v = fwdDiff v := by rfl

/-- Adding a spatially constant scalar bias $c$ to a grid vector leaves its forward difference
unchanged, explaining why the scalar bias in the final convolutional layer before
$\Delta_{\mathrm{fwd}}$ has no effect on the model output. -/
@[simp]
theorem fwdDiff_add_const {N_x : ℕ} (v : ZMod N_x → ℝ) (c : ℝ) :
    fwdDiff (fun i ↦ v i + c) = fwdDiff v := by ext i; simp only [fwdDiff_apply]; ring

/-- Adding a spatially constant scalar bias on the left leaves the forward difference unchanged. -/
@[simp]
theorem fwdDiff_const_add {N_x : ℕ} (v : ZMod N_x → ℝ) (c : ℝ) :
    fwdDiff (fun i ↦ c + v i) = fwdDiff v := by ext i; simp only [fwdDiff_apply]; ring

/-- The forward difference of any spatially constant vector is identically zero. -/
@[simp]
theorem fwdDiff_const {N_x : ℕ} (c : ℝ) : fwdDiff (fun (_ : ZMod N_x) ↦ c) = 0 :=
  _root_.fwdDiff_const (1 : ZMod N_x) c

/-- Discrete momentum conservation of the forward-difference output layer: the components of
$\Delta_{\mathrm{fwd}} \mathbf{v}$ over a periodic grid $\mathbb{Z}/N_x\mathbb{Z}$ always sum to
zero. -/
theorem sum_fwdDiff_eq_zero {N_x : ℕ} [NeZero N_x] (v : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, fwdDiff v i = 0 := by
  simp only [fwdDiff_apply, Finset.sum_sub_distrib]
  have hshift : (∑ i : ZMod N_x, v (i + 1)) = ∑ i : ZMod N_x, v i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N_x)) v
  linarith

/-- Spatial translation (periodic shift) of a grid function on $\mathbb{Z}/N_x\mathbb{Z}$ by $s$
grid cells. -/
def periodicShift {N_x : ℕ} (s : ZMod N_x) (v : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ := v (i + s)

theorem periodicShift_def {N_x : ℕ} (s : ZMod N_x) (v : ZMod N_x → ℝ) :
    periodicShift s v = fun i ↦ v (i + s) := by rfl

@[simp, grind =]
theorem periodicShift_apply {N_x : ℕ} (s : ZMod N_x) (v : ZMod N_x → ℝ) (i : ZMod N_x) :
    periodicShift s v i = v (i + s) := by rfl

@[simp]
theorem periodicShift_zero {N_x : ℕ} (v : ZMod N_x → ℝ) : periodicShift 0 v = v := by
  ext i; simp [periodicShift]

theorem periodicShift_add {N_x : ℕ} (s t : ZMod N_x) (v : ZMod N_x → ℝ) :
    periodicShift s (periodicShift t v) = periodicShift (s + t) v := by
  ext i; simp [periodicShift, add_assoc]

/-- Periodic spatial shifts preserve the total discrete integral (sum of entries). -/
theorem sum_periodicShift {N_x : ℕ} [NeZero N_x] (s : ZMod N_x) (v : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, periodicShift s v i = ∑ i : ZMod N_x, v i :=
  Equiv.sum_comp (Equiv.addRight s) v

/-- The forward-difference operator $\Delta_{\mathrm{fwd}}$ commutes with periodic spatial shifts
(translation equivariance). -/
theorem fwdDiff_periodicShift {N_x : ℕ} (s : ZMod N_x) (v : ZMod N_x → ℝ) :
    fwdDiff (periodicShift s v) = periodicShift s (fwdDiff v) := by
  ext i; simp only [fwdDiff_apply, periodicShift_apply]
  have h : i + 1 + s = i + s + 1 := by ring
  rw [h]

/-- A momentum-conserving neural closure model right-hand side
$g(\mathbf{u}; \vartheta) = f(\mathbf{u}) + \Delta_{\mathrm{fwd}}\,\mathrm{NN}(\mathbf{u};
\vartheta)$ whose neural network output is passed through the non-trainable forward-difference
layer $\Delta_{\mathrm{fwd}}$. -/
def conservingClosureRHS {N_x : ℕ} {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u : ZMod N_x → ℝ) (ϑ : Θ) : ZMod N_x → ℝ :=
  closureModelRHS f (fun w θ ↦ fwdDiff (nn w θ)) u ϑ

theorem conservingClosureRHS_def {N_x : ℕ} {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u : ZMod N_x → ℝ) (ϑ : Θ) :
    conservingClosureRHS f nn u ϑ = f u + fwdDiff (nn u ϑ) := by rfl

@[simp, grind =]
theorem conservingClosureRHS_apply {N_x : ℕ} {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u : ZMod N_x → ℝ) (ϑ : Θ) (i : ZMod N_x) :
    conservingClosureRHS f nn u ϑ i = f u i + fwdDiff (nn u ϑ) i := by rfl

/-- The sum of the entries of `conservingClosureRHS` equals the sum of the entries of the baseline
coarse operator $f(\mathbf{u})$, regardless of the neural network parameters $\vartheta$. -/
theorem sum_conservingClosureRHS_eq_sum_coarse {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u : ZMod N_x → ℝ) (ϑ : Θ) :
    ∑ i : ZMod N_x, conservingClosureRHS f nn u ϑ i = ∑ i : ZMod N_x, f u i := by
  simp only [conservingClosureRHS_apply, Finset.sum_add_distrib, sum_fwdDiff_eq_zero, add_zero]

/-- If the coarse semi-discrete operator $f$ conserves total momentum
($\sum_i f(\mathbf{u})_i = 0$), then the neural closure model with terminal $\Delta_{\mathrm{fwd}}$
layer also conserves total momentum ($\sum_i g(\mathbf{u}; \vartheta)_i = 0$). -/
theorem sum_conservingClosureRHS_eq_zero {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u : ZMod N_x → ℝ) (ϑ : Θ) (hf : ∑ i : ZMod N_x, f u i = 0) :
    ∑ i : ZMod N_x, conservingClosureRHS f nn u ϑ i = 0 := by
  rw [sum_conservingClosureRHS_eq_sum_coarse, hf]

/-- Adding a spatially uniform scalar bias $c$ to the pre-difference neural network output does not
change `conservingClosureRHS`. -/
theorem conservingClosureRHS_add_const_bias {N_x : ℕ} {Θ : Type*}
    (f : (ZMod N_x → ℝ) → (ZMod N_x → ℝ)) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (c : ℝ) (u : ZMod N_x → ℝ) (ϑ : Θ) :
    conservingClosureRHS f (fun w θ i ↦ nn w θ i + c) u ϑ = conservingClosureRHS f nn u ϑ := by
  simp [conservingClosureRHS_def]

/-!
### Section 2: Derivative Fitting MSE Loss
-/

/-- The derivative-fitting mean-square error (MSE) loss comparing reference time derivatives
$\frac{\mathrm{d}\mathbf{u}_{\mathrm{ref}}^{(j)}}{\mathrm{d}t}(t_i)$ against the neural ODE
right-hand side $g(\mathbf{u}_{\mathrm{ref}}^{(j)}(t_i); \vartheta)$ across $N_p$ trajectories,
$N_s$ snapshots per trajectory, and $N_x$ spatial degrees of freedom:
$$\mathrm{Loss}(\vartheta, \mathbf{u}_{\mathrm{ref}}, \dot{\mathbf{u}}_{\mathrm{ref}})
  = \frac{1}{N_x N_s N_p} \sum_{i=1}^{N_s} \sum_{j=1}^{N_p}
    \left\|\dot{\mathbf{u}}_{\mathrm{ref}}^{(j)}(t_i)
      - g(\mathbf{u}_{\mathrm{ref}}^{(j)}(t_i); \vartheta)\right\|_2^2.$$ -/
noncomputable def derivativeFittingLoss {N_x N_s N_p : ℕ} {Θ : Type*}
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  (1 / ((N_x : ℝ) * (N_s : ℝ) * (N_p : ℝ))) *
    ∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2

theorem derivativeFittingLoss_def {N_x N_s N_p : ℕ} {Θ : Type*}
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x)) :
    derivativeFittingLoss g ϑ u_ref du_ref =
      (1 / ((N_x : ℝ) * (N_s : ℝ) * (N_p : ℝ))) *
        ∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2 := by rfl

/-- The derivative-fitting MSE loss is always non-negative. -/
theorem derivativeFittingLoss_nonneg {N_x N_s N_p : ℕ} {Θ : Type*}
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ derivativeFittingLoss g ϑ u_ref du_ref := by
  unfold derivativeFittingLoss
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  positivity

/-- For positive spatial dimension $N_x > 0$, the derivative-fitting MSE loss vanishes if and only
if the predicted right-hand side $g(\mathbf{u}_{\mathrm{ref}}^{(j)}(t_i); \vartheta)$ matches the
reference time derivative at every snapshot $i$ and trajectory $j$. -/
theorem derivativeFittingLoss_eq_zero_iff {N_x N_s N_p : ℕ} {Θ : Type*} (hNx : 0 < N_x)
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x)) :
    derivativeFittingLoss g ϑ u_ref du_ref = 0 ↔
      ∀ i : Fin N_s, ∀ j : Fin N_p, du_ref j i = g (u_ref j i) ϑ := by
  constructor
  · intro hloss i j
    rcases Nat.eq_zero_or_pos N_s with rfl | hNs
    · exact Fin.elim0 i
    rcases Nat.eq_zero_or_pos N_p with rfl | hNp
    · exact Fin.elim0 j
    unfold derivativeFittingLoss at hloss
    have hcoeff : (1 / ((N_x : ℝ) * (N_s : ℝ) * (N_p : ℝ))) ≠ 0 := by positivity
    have hsum : (∑ i' : Fin N_s, ∑ j' : Fin N_p, ‖du_ref j' i' - g (u_ref j' i') ϑ‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hloss).resolve_left hcoeff
    have houter : (∑ j' : Fin N_p, ‖du_ref j' i - g (u_ref j' i) ϑ‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hinner : ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)).mp houter j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
  · intro hmatch
    unfold derivativeFittingLoss
    have hsum : (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hmatch i j, sub_self, norm_zero, sq, mul_zero]
    rw [hsum, mul_zero]

/-- On non-downsampled training data generated directly from the coarse ODE
$\dot{\mathbf{u}}_{\mathrm{ref}} = f(\mathbf{u}_{\mathrm{ref}})$, a neural closure model with zero
neural network contribution achieves identically zero derivative-fitting loss. -/
theorem derivativeFittingLoss_closure_zero_eq_zero {N_x N_s N_p : ℕ} {Θ : Type*}
    (f : EuclideanSpace ℝ (Fin N_x) → EuclideanSpace ℝ (Fin N_x))
    (nn : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x))
    (hcoarse : ∀ i : Fin N_s, ∀ j : Fin N_p, du_ref j i = f (u_ref j i))
    (hnn : ∀ i : Fin N_s, ∀ j : Fin N_p, nn (u_ref j i) ϑ = 0) :
    derivativeFittingLoss (closureModelRHS f nn) ϑ u_ref du_ref = 0 := by
  unfold derivativeFittingLoss
  have hsum : (∑ i : Fin N_s, ∑ j : Fin N_p,
      ‖du_ref j i - closureModelRHS f nn (u_ref j i) ϑ‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [closureModelRHS_apply, hcoarse i j, hnn i j, add_zero, sub_self, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

private theorem norm_sub_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E]
    (a b c : E) : ‖a - c‖ ^ 2 ≤ 2 * ‖b - c‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have htri : ‖a - c‖ ≤ ‖b - c‖ + ‖a - b‖ := by
    calc
      ‖a - c‖ = ‖(a - b) + (b - c)‖ := by abel_nf
      _ ≤ ‖a - b‖ + ‖b - c‖ := norm_add_le (a - b) (b - c)
      _ = ‖b - c‖ + ‖a - b‖ := add_comm _ _
  have hsq : ‖a - c‖ ^ 2 ≤ (‖b - c‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have : 0 ≤ (‖b - c‖ - ‖a - b‖) ^ 2 := sq_nonneg _
  linarith

/-- Perturbation bound for derivative fitting with estimated (collocation) time derivatives
$\dot{\mathbf{u}}_{\mathrm{approx}}$ in place of exact reference time derivatives
$\dot{\mathbf{u}}_{\mathrm{ref}}$: the true derivative-fitting loss is bounded by twice the
approximate derivative-fitting loss plus twice the mean-square derivative estimation error. -/
theorem derivativeFittingLoss_le_of_approx {N_x N_s N_p : ℕ} {Θ : Type*}
    (g : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x)) (ϑ : Θ)
    (u_ref du_ref du_approx : Fin N_p → Fin N_s → EuclideanSpace ℝ (Fin N_x)) :
    derivativeFittingLoss g ϑ u_ref du_ref ≤
      2 * derivativeFittingLoss g ϑ u_ref du_approx +
        2 * ((1 / ((N_x : ℝ) * (N_s : ℝ) * (N_p : ℝ))) *
          ∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - du_approx j i‖ ^ 2) := by
  unfold derivativeFittingLoss
  have hsum :
      (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2) ≤
        2 * (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_approx j i - g (u_ref j i) ϑ‖ ^ 2) +
          2 * (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - du_approx j i‖ ^ 2) := by
    calc
      (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - g (u_ref j i) ϑ‖ ^ 2) ≤
          ∑ i : Fin N_s, ∑ j : Fin N_p,
            (2 * ‖du_approx j i - g (u_ref j i) ϑ‖ ^ 2 +
              2 * ‖du_ref j i - du_approx j i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          norm_sub_sq_le_two_mul_add_two_mul (du_ref j i) (du_approx j i) (g (u_ref j i) ϑ)
      _ = 2 * (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_approx j i - g (u_ref j i) ϑ‖ ^ 2) +
            2 * (∑ i : Fin N_s, ∑ j : Fin N_p, ‖du_ref j i - du_approx j i‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoeff : 0 ≤ (1 / ((N_x : ℝ) * (N_s : ℝ) * (N_p : ℝ))) := by positivity
  linarith [mul_le_mul_of_nonneg_left hsum hcoeff]

/-!
### Section 3: Trajectory Fitting & Discretise-then-Optimise
-/

/-- Discrete trajectory rollout generated by repeatedly applying a one-step ODE solver map
$G(\cdot; \vartheta)$ from an initial condition $\mathbf{u}_0$:
$$\mathbf{u}(0) = \mathbf{u}_0, \qquad \mathbf{u}(k + 1) = G(\mathbf{u}(k); \vartheta).$$ -/
def discreteTrajectory {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) : ℕ → E
  | 0 => u0
  | k + 1 => G (discreteTrajectory G ϑ u0 k) ϑ

@[simp, grind =]
theorem discreteTrajectory_zero {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) :
    discreteTrajectory G ϑ u0 0 = u0 := by rfl

@[simp, grind =]
theorem discreteTrajectory_succ {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) (k : ℕ) :
    discreteTrajectory G ϑ u0 (k + 1) = G (discreteTrajectory G ϑ u0 k) ϑ := by rfl

theorem discreteTrajectory_one {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) :
    discreteTrajectory G ϑ u0 1 = G u0 ϑ := by rfl

/-- The $k$-th step of `discreteTrajectory` coincides with the $k$-fold functional iterate
$(x \mapsto G(x; \vartheta))^{[k]}(\mathbf{u}_0)$. -/
theorem discreteTrajectory_eq_iterate {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) (k : ℕ) :
    discreteTrajectory G ϑ u0 k = (fun x ↦ G x ϑ)^[k] u0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discreteTrajectory_succ, ih, Function.iterate_succ_apply']

/-- Semigroup property of autonomous solver rollouts: advancing $m + k$ steps from $\mathbf{u}_0$
equals advancing $k$ steps from the $m$-th snapshot $\mathbf{u}(m)$. -/
theorem discreteTrajectory_add {E Θ : Type*} (G : E → Θ → E) (ϑ : Θ) (u0 : E) (m k : ℕ) :
    discreteTrajectory G ϑ u0 (m + k) =
      discreteTrajectory G ϑ (discreteTrajectory G ϑ u0 m) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, discreteTrajectory_succ, ih, discreteTrajectory_succ]

/-- If two one-step solver maps agree at parameter $\vartheta$, they generate identical discrete
trajectories. -/
theorem discreteTrajectory_congr {E Θ : Type*} (G₁ G₂ : E → Θ → E) (ϑ : Θ) (u0 : E)
    (hG : ∀ x, G₁ x ϑ = G₂ x ϑ) (k : ℕ) :
    discreteTrajectory G₁ ϑ u0 k = discreteTrajectory G₂ ϑ u0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discreteTrajectory_succ, discreteTrajectory_succ, ih, hG]

/-- The trajectory-fitting mean-square error (MSE) loss comparing predicted trajectories
$\mathbf{u}^{(j)}(t_i)$ against reference trajectories $\mathbf{u}_{\mathrm{ref}}^{(j)}(t_i)$ over
$N_p$ trajectories, $N_t$ predicted time steps, and $N_x$ spatial degrees of freedom:
$$\mathrm{Loss}(\vartheta, \mathbf{u}_{\mathrm{ref}})
  = \frac{1}{N_x N_t N_p} \sum_{i=1}^{N_t} \sum_{j=1}^{N_p}
    \left\|\mathbf{u}^{(j)}(t_i) - \mathbf{u}_{\mathrm{ref}}^{(j)}(t_i)\right\|_2^2.$$ -/
noncomputable def trajectoryFittingLoss {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  (1 / ((N_x : ℝ) * (N_t : ℝ) * (N_p : ℝ))) *
    ∑ i : Fin N_t, ∑ j : Fin N_p, ‖u j i - u_ref j i‖ ^ 2

theorem trajectoryFittingLoss_def {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryFittingLoss u u_ref =
      (1 / ((N_x : ℝ) * (N_t : ℝ) * (N_p : ℝ))) *
        ∑ i : Fin N_t, ∑ j : Fin N_p, ‖u j i - u_ref j i‖ ^ 2 := by rfl

/-- The trajectory-fitting MSE loss is always non-negative. -/
theorem trajectoryFittingLoss_nonneg {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ trajectoryFittingLoss u u_ref := by
  unfold trajectoryFittingLoss
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  positivity

/-- The trajectory-fitting MSE loss is symmetric in its two trajectory arguments. -/
theorem trajectoryFittingLoss_symm {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryFittingLoss u u_ref = trajectoryFittingLoss u_ref u := by
  unfold trajectoryFittingLoss
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sub_rev]

@[simp]
theorem trajectoryFittingLoss_self {N_x N_t N_p : ℕ}
    (u : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryFittingLoss u u = 0 := by
  unfold trajectoryFittingLoss; simp

/-- For positive spatial dimension $N_x > 0$, the trajectory-fitting MSE loss vanishes if and only
if the predicted trajectory equals the reference trajectory at every snapshot $i$ and trajectory
$j$. -/
theorem trajectoryFittingLoss_eq_zero_iff {N_x N_t N_p : ℕ} (hNx : 0 < N_x)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryFittingLoss u u_ref = 0 ↔
      ∀ i : Fin N_t, ∀ j : Fin N_p, u j i = u_ref j i := by
  constructor
  · intro hloss i j
    rcases Nat.eq_zero_or_pos N_t with rfl | hNt
    · exact Fin.elim0 i
    rcases Nat.eq_zero_or_pos N_p with rfl | hNp
    · exact Fin.elim0 j
    unfold trajectoryFittingLoss at hloss
    have hcoeff : (1 / ((N_x : ℝ) * (N_t : ℝ) * (N_p : ℝ))) ≠ 0 := by positivity
    have hsum : (∑ i' : Fin N_t, ∑ j' : Fin N_p, ‖u j' i' - u_ref j' i'‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hloss).resolve_left hcoeff
    have houter : (∑ j' : Fin N_p, ‖u j' i - u_ref j' i‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hinner : ‖u j i - u_ref j i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg _)).mp houter j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
  · intro hmatch
    unfold trajectoryFittingLoss
    have hsum : (∑ i : Fin N_t, ∑ j : Fin N_p, ‖u j i - u_ref j i‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hmatch i j, sub_self, norm_zero, sq, mul_zero]
    rw [hsum, mul_zero]

/-- The root-mean-square error (RMSE) over a set of predicted and reference trajectories, defined
as the square root of the trajectory-fitting MSE loss. -/
noncomputable def trajectoryRMSE {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) : ℝ :=
  Real.sqrt (trajectoryFittingLoss u u_ref)

theorem trajectoryRMSE_def {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryRMSE u u_ref = Real.sqrt (trajectoryFittingLoss u u_ref) := by rfl

/-- The trajectory RMSE is always non-negative. -/
theorem trajectoryRMSE_nonneg {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    0 ≤ trajectoryRMSE u u_ref := Real.sqrt_nonneg _

/-- Squaring the trajectory RMSE recovers the trajectory-fitting MSE loss. -/
@[simp]
theorem trajectoryRMSE_sq {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryRMSE u u_ref ^ 2 = trajectoryFittingLoss u u_ref :=
  Real.sq_sqrt (trajectoryFittingLoss_nonneg u u_ref)

/-- The trajectory RMSE is symmetric in its two trajectory arguments. -/
theorem trajectoryRMSE_symm {N_x N_t N_p : ℕ}
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryRMSE u u_ref = trajectoryRMSE u_ref u := by
  rw [trajectoryRMSE, trajectoryFittingLoss_symm, ← trajectoryRMSE]

@[simp]
theorem trajectoryRMSE_self {N_x N_t N_p : ℕ}
    (u : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryRMSE u u = 0 := by simp [trajectoryRMSE]

/-- For positive spatial dimension $N_x > 0$, the trajectory RMSE vanishes if and only if the
predicted trajectory equals the reference trajectory at every snapshot $i$ and trajectory $j$. -/
theorem trajectoryRMSE_eq_zero_iff {N_x N_t N_p : ℕ} (hNx : 0 < N_x)
    (u u_ref : Fin N_p → Fin N_t → EuclideanSpace ℝ (Fin N_x)) :
    trajectoryRMSE u u_ref = 0 ↔ ∀ i : Fin N_t, ∀ j : Fin N_p, u j i = u_ref j i := by
  rw [trajectoryRMSE, Real.sqrt_eq_zero (trajectoryFittingLoss_nonneg u u_ref),
    trajectoryFittingLoss_eq_zero_iff hNx]

/-- On non-downsampled reference trajectories generated directly by the coarse solver
$G_{\mathrm{coarse}}$, any closure solver $G(\cdot; \vartheta)$ that agrees with
$G_{\mathrm{coarse}}$ at $\vartheta$ (corresponding to $\mathrm{NN}(\cdot; \vartheta) \equiv 0$)
achieves identically zero trajectory MSE loss. -/
theorem trajectoryFittingLoss_coarse_zero_closure {N_x N_t N_p : ℕ} {Θ : Type*}
    (G : EuclideanSpace ℝ (Fin N_x) → Θ → EuclideanSpace ℝ (Fin N_x))
    (G_coarse : EuclideanSpace ℝ (Fin N_x) → EuclideanSpace ℝ (Fin N_x))
    (ϑ : Θ) (u0 : Fin N_p → EuclideanSpace ℝ (Fin N_x)) (hG : ∀ x, G x ϑ = G_coarse x) :
    trajectoryFittingLoss
      (fun j (i : Fin N_t) ↦ discreteTrajectory G ϑ (u0 j) (i.val + 1))
      (fun j (i : Fin N_t) ↦
        discreteTrajectory (fun x (_ : Θ) ↦ G_coarse x) ϑ (u0 j) (i.val + 1)) = 0 := by
  have htraj : (fun j (i : Fin N_t) ↦ discreteTrajectory G ϑ (u0 j) (i.val + 1)) =
      (fun j (i : Fin N_t) ↦
        discreteTrajectory (fun x (_ : Θ) ↦ G_coarse x) ϑ (u0 j) (i.val + 1)) := by
    ext j i m
    rw [discreteTrajectory_congr G (fun x (_ : Θ) ↦ G_coarse x) ϑ (u0 j) hG (i.val + 1)]
  rw [htraj, trajectoryFittingLoss_self]

/-!
### Section 4: Optimise-then-Discretise & Continuous Adjoint ODE System
-/

/-- Time derivative of the inner product $\langle \mathbf{y}(t), \mathbf{s}(t)\rangle_{\mathbb{R}}$
between a solution $\mathbf{y}(t)$ of the continuous adjoint state ODE
$\dot{\mathbf{y}}^\top = -\mathbf{y}^\top \frac{\partial g}{\partial \mathbf{u}}$ and a solution
$\mathbf{s}(t)$ of the forward parameter sensitivity ODE
$\dot{\mathbf{s}} = \frac{\partial g}{\partial \mathbf{u}} \mathbf{s} +
\frac{\partial g}{\partial \vartheta_m}$: the state-Jacobian terms cancel identically, leaving
$\langle \mathbf{y}(t), \frac{\partial g}{\partial \vartheta_m}(t)\rangle_{\mathbb{R}}$. -/
theorem hasDerivAt_inner_adjoint_sensitivity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s y y' : ℝ → E) (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → E) (t : ℝ)
    (hs : HasDerivAt s (Ju t (s t) + Jθ t) t) (hy : HasDerivAt y (y' t) t)
    (hadj : ⟪y' t, s t⟫_ℝ = -⟪y t, Ju t (s t)⟫_ℝ) :
    HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ) (⟪y t, Jθ t⟫_ℝ) t := by
  have hprod := hy.inner ℝ hs
  have hval : ⟪y t, Ju t (s t) + Jθ t⟫_ℝ + ⟪y' t, s t⟫_ℝ = ⟪y t, Jθ t⟫_ℝ := by
    rw [hadj, inner_add_right]; ring
  rwa [hval] at hprod

/-- Continuous-time adjoint conservation law for the optimise-then-discretise system: if the forward
sensitivity $\mathbf{s}(t)$ satisfies $\dot{\mathbf{s}} = J_u(t)\mathbf{s}(t) + J_\vartheta(t)$,
the adjoint state $\mathbf{y}(t)$ satisfies $\langle \dot{\mathbf{y}}(t), \mathbf{s}(t)\rangle =
-\langle \mathbf{y}(t), J_u(t)\mathbf{s}(t)\rangle$, and the adjoint parameter accumulator $z(t)$
satisfies $\dot{z}(t) = -\langle \mathbf{y}(t), J_\vartheta(t)\rangle$, then the quantity
$\langle \mathbf{y}(t), \mathbf{s}(t)\rangle + z(t)$ has zero time derivative. -/
theorem hasDerivAt_adjoint_conservation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s y y' : ℝ → E) (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → E) (z : ℝ → ℝ) (t : ℝ)
    (hs : HasDerivAt s (Ju t (s t) + Jθ t) t) (hy : HasDerivAt y (y' t) t)
    (hadj : ⟪y' t, s t⟫_ℝ = -⟪y t, Ju t (s t)⟫_ℝ) (hz : HasDerivAt z (-⟪y t, Jθ t⟫_ℝ) t) :
    HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ + z τ) 0 t := by
  have hsum := (hasDerivAt_inner_adjoint_sensitivity s y y' Ju Jθ t hs hy hadj).add hz
  rwa [add_neg_cancel] at hsum

/-- On a Hilbert space (`CompleteSpace E`), the adjoint state ODE written explicitly with the
Hilbert-space adjoint operator $\dot{\mathbf{y}}(t) = -J_u(t)^* \mathbf{y}(t)$ satisfies the
continuous-time adjoint conservation law $\frac{\mathrm{d}}{\mathrm{d}t}(\langle \mathbf{y}(t),
\mathbf{s}(t)\rangle + z(t)) = 0$. -/
theorem hasDerivAt_adjoint_conservation_of_adjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s y : ℝ → E) (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → E) (z : ℝ → ℝ) (t : ℝ)
    (hs : HasDerivAt s (Ju t (s t) + Jθ t) t) (hy : HasDerivAt y (-(Ju t).adjoint (y t)) t)
    (hz : HasDerivAt z (-⟪y t, Jθ t⟫_ℝ) t) :
    HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ + z τ) 0 t := by
  refine hasDerivAt_adjoint_conservation s y (fun τ ↦ -(Ju τ).adjoint (y τ)) Ju Jθ z t hs hy ?_ hz
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- Across any time interval $[a, b]$ ($a \le b$) on which $\Phi(t) = \langle \mathbf{y}(t),
\mathbf{s}(t)\rangle + z(t)$ has zero time derivative, the quantity $\langle \mathbf{y}(t),
\mathbf{s}(t)\rangle + z(t)$ is conserved between $t = a$ and $t = b$. -/
theorem adjoint_conservation_eq_on_interval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s y : ℝ → E) (z : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ + z τ) 0 t) :
    ⟪y a, s a⟫_ℝ + z a = ⟪y b, s b⟫_ℝ + z b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · let Φ : ℝ → ℝ := fun τ ↦ ⟪y τ, s τ⟫_ℝ + z τ
    have hdiff : DifferentiableOn ℝ Φ (Set.Icc a b) :=
      fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    have hfderiv : ∀ t ∈ Set.Icc a b, fderivWithin ℝ Φ (Set.Icc a b) t = 0 := by
      intro t ht
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hlt t ht) (hderiv t ht).differentiableAt]
      ext; exact (hderiv t ht).deriv
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b) hdiff hfderiv
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)

/-- Terminal gradient recovery for the continuous adjoint ODE on $[0, T]$ ($0 \le T$): when the
initial state $\mathbf{u}(0) = \mathbf{u}_{\mathrm{ref}}(0)$ is independent of the parameters
$\vartheta$ (so $\mathbf{s}(0) = 0$) and the adjoint parameter accumulator is initialized at the
terminal time with $z(T) = 0$, backward integration to $t = 0$ yields
$z(0) = \langle \mathbf{y}(T), \mathbf{s}(T)\rangle_{\mathbb{R}}$. -/
theorem adjoint_terminal_recovery {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s y : ℝ → E) (z : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ + z τ) 0 t)
    (hs0 : s 0 = 0) (hzT : z T = 0) : z 0 = ⟪y T, s T⟫_ℝ := by
  have hcons := adjoint_conservation_eq_on_interval s y z 0 T hT hderiv
  rwa [hs0, inner_zero_right, zero_add, hzT, add_zero] at hcons

/-- Multi-snapshot interpolating adjoint gradient recovery across $N_t$ time steps: if between
consecutive snapshots $k$ and $k + 1$ the continuous adjoint ODE preserves
$\langle \mathbf{y}^+(t_k), \mathbf{s}(t_k)\rangle + z(t_k) =
\langle \mathbf{y}^-(t_{k+1}), \mathbf{s}(t_{k+1})\rangle + z(t_{k+1})$, and at each snapshot time
$t_{k+1}$ the adjoint state receives the discrete loss-gradient update
$\mathbf{y}^-(t_{k+1}) = \mathbf{y}^+(t_{k+1}) + \delta\mathbf{y}_{k+1}$, then with
$\mathbf{s}(t_0) = 0$, $\mathbf{y}^+(t_{N_t}) = 0$, and $z(t_{N_t}) = 0$, the terminal accumulator
at $t_0 = 0$ equals the sum of all snapshot sensitivity pairings:
$$z(t_0) = \sum_{k=0}^{N_t - 1} \langle \delta\mathbf{y}_{k+1}, \mathbf{s}(t_{k+1})\rangle.$$ -/
theorem adjoint_multi_snapshot_recovery {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N_t : ℕ) (s y_plus y_minus dy : ℕ → E) (z : ℕ → ℝ)
    (hstep : ∀ k < N_t, ⟪y_plus k, s k⟫_ℝ + z k = ⟪y_minus (k + 1), s (k + 1)⟫_ℝ + z (k + 1))
    (hjump : ∀ k < N_t, y_minus (k + 1) = y_plus (k + 1) + dy (k + 1))
    (hs0 : s 0 = 0) (hyT : y_plus N_t = 0) (hzT : z N_t = 0) :
    z 0 = ∑ k ∈ Finset.range N_t, ⟪dy (k + 1), s (k + 1)⟫_ℝ := by
  have htele : ∀ n ≤ N_t, ⟪y_plus 0, s 0⟫_ℝ + z 0 =
      ⟪y_plus n, s n⟫_ℝ + z n + ∑ k ∈ Finset.range n, ⟪dy (k + 1), s (k + 1)⟫_ℝ := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < N_t := Nat.lt_of_succ_le hn
      rw [ih (Nat.le_of_lt hn'), hstep n hn', hjump n hn', inner_add_left, Finset.sum_range_succ]
      ring
  have hN := htele N_t le_rfl
  rwa [hs0, inner_zero_right, zero_add, hyT, inner_zero_left, zero_add, hzT, zero_add] at hN

/-- Vector-valued parameter-space continuous adjoint conservation law (Equations (7a)–(7b)):
when the forward sensitivity $\mathbf{s}(t)$ along a perturbation $\delta\vartheta \in \Theta$
satisfies $\dot{\mathbf{s}} = J_u(t)\mathbf{s}(t) + J_\vartheta(t)\delta\vartheta$, the adjoint
state satisfies $\dot{\mathbf{y}}(t) = -J_u(t)^* \mathbf{y}(t)$, and the vector parameter
accumulator $\mathbf{z}(t) \in \Theta$ satisfies $\dot{\mathbf{z}}(t) = -J_\vartheta(t)^*
\mathbf{y}(t)$, the pairing $\langle \mathbf{y}(t), \mathbf{s}(t)\rangle_{\mathbb{R}} +
\langle \mathbf{z}(t), \delta\vartheta\rangle_{\mathbb{R}}$ has zero time derivative. -/
theorem hasDerivAt_adjoint_vector_conservation {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (s y : ℝ → E) (z : ℝ → Θ) (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → (Θ →L[ℝ] E))
    (δϑ : Θ) (t : ℝ)
    (hs : HasDerivAt s (Ju t (s t) + Jθ t δϑ) t)
    (hy : HasDerivAt y (-(Ju t).adjoint (y t)) t)
    (hz : HasDerivAt z (-(Jθ t).adjoint (y t)) t) :
    HasDerivAt (fun τ ↦ ⟪y τ, s τ⟫_ℝ + ⟪z τ, δϑ⟫_ℝ) 0 t := by
  have hz_inner : HasDerivAt (fun τ ↦ ⟪z τ, δϑ⟫_ℝ) (-⟪y t, Jθ t δϑ⟫_ℝ) t := by
    have h1 := hz.inner ℝ (hasDerivAt_const t δϑ)
    rw [inner_zero_right, zero_add, inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at h1
    exact h1
  exact hasDerivAt_adjoint_conservation_of_adjoint s y Ju (fun τ ↦ Jθ τ δϑ)
    (fun τ ↦ ⟪z τ, δϑ⟫_ℝ) t hs hy hz_inner

/-- Terminal vector-gradient recovery for the continuous adjoint ODE on $[0, T]$ ($0 \le T$):
if $\mathbf{s}(0) = 0$ and $\mathbf{z}(T) = 0$, then the directional derivative of the terminal
loss along any parameter perturbation $\delta\vartheta \in \Theta$ is recovered by
$\langle \mathbf{z}(0), \delta\vartheta\rangle_{\mathbb{R}} =
\langle \mathbf{y}(T), \mathbf{s}(T)\rangle_{\mathbb{R}}$. -/
theorem adjoint_vector_terminal_recovery {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (s y : ℝ → E) (z : ℝ → Θ) (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → (Θ →L[ℝ] E))
    (δϑ : Θ) (T : ℝ) (hT : 0 ≤ T)
    (hs : ∀ t ∈ Set.Icc 0 T, HasDerivAt s (Ju t (s t) + Jθ t δϑ) t)
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (-(Ju t).adjoint (y t)) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (-(Jθ t).adjoint (y t)) t)
    (hs0 : s 0 = 0) (hzT : z T = 0) :
    ⟪z 0, δϑ⟫_ℝ = ⟪y T, s T⟫_ℝ := by
  refine adjoint_terminal_recovery s y (fun τ ↦ ⟪z τ, δϑ⟫_ℝ) T hT ?_ hs0 ?_
  · intro t ht
    exact hasDerivAt_adjoint_vector_conservation s y z Ju Jθ δϑ t (hs t ht) (hy t ht) (hz t ht)
  · simp [hzT]

/-- Full ODE-coupled multi-snapshot interpolating adjoint gradient recovery (Equations (7a)–(7b)):
given monotone snapshot times $t_0 \le t_1 \le \dots \le t_{N_t}$ and piecewise-smooth solutions
$(\mathbf{y}_k, \mathbf{z}_k)$ of the backward adjoint ODE on each subinterval $[t_k, t_{k+1}]$
coupled by discrete loss-gradient jumps $\mathbf{y}_k(t_{k+1}) = \mathbf{y}_{k+1}(t_{k+1}) +
\delta\mathbf{y}_{k+1}$ and continuous accumulators $\mathbf{z}_k(t_{k+1}) =
\mathbf{z}_{k+1}(t_{k+1})$, initializing $\mathbf{s}(t_0) = 0$, $\mathbf{y}_{N_t}(t_{N_t}) = 0$,
and $\mathbf{z}_{N_t}(t_{N_t}) = 0$ yields
$\langle \mathbf{z}_0(t_0), \delta\vartheta\rangle_{\mathbb{R}} =
\sum_{k=0}^{N_t - 1} \langle \delta\mathbf{y}_{k+1}, \mathbf{s}(t_{k+1})\rangle_{\mathbb{R}}$. -/
theorem adjoint_multi_snapshot_ode_recovery {E Θ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (N_t : ℕ) (t : ℕ → ℝ) (ht : ∀ k < N_t, t k ≤ t (k + 1))
    (s : ℝ → E) (y : ℕ → ℝ → E) (z : ℕ → ℝ → Θ) (dy : ℕ → E)
    (Ju : ℝ → (E →L[ℝ] E)) (Jθ : ℝ → (Θ →L[ℝ] E)) (δϑ : Θ)
    (hs : ∀ k < N_t, ∀ τ ∈ Set.Icc (t k) (t (k + 1)), HasDerivAt s (Ju τ (s τ) + Jθ τ δϑ) τ)
    (hy : ∀ k < N_t, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
      HasDerivAt (y k) (-(Ju τ).adjoint (y k τ)) τ)
    (hz : ∀ k < N_t, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
      HasDerivAt (z k) (-(Jθ τ).adjoint (y k τ)) τ)
    (hjump : ∀ k < N_t, y k (t (k + 1)) = y (k + 1) (t (k + 1)) + dy (k + 1))
    (hz_cont : ∀ k < N_t, z k (t (k + 1)) = z (k + 1) (t (k + 1)))
    (hs0 : s (t 0) = 0) (hyT : y N_t (t N_t) = 0) (hzT : z N_t (t N_t) = 0) :
    ⟪z 0 (t 0), δϑ⟫_ℝ = ∑ k ∈ Finset.range N_t, ⟪dy (k + 1), s (t (k + 1))⟫_ℝ := by
  have hstep : ∀ k < N_t,
      ⟪y k (t k), s (t k)⟫_ℝ + ⟪z k (t k), δϑ⟫_ℝ =
        ⟪y k (t (k + 1)), s (t (k + 1))⟫_ℝ + ⟪z (k + 1) (t (k + 1)), δϑ⟫_ℝ := by
    intro k hk
    have hcons := adjoint_conservation_eq_on_interval s (y k) (fun τ ↦ ⟪z k τ, δϑ⟫_ℝ)
      (t k) (t (k + 1)) (ht k hk) fun τ hτ ↦
        hasDerivAt_adjoint_vector_conservation s (y k) (z k) Ju Jθ δϑ τ
          (hs k hk τ hτ) (hy k hk τ hτ) (hz k hk τ hτ)
    simpa [hz_cont k hk] using hcons
  exact adjoint_multi_snapshot_recovery N_t (fun k ↦ s (t k)) (fun k ↦ y k (t k))
    (fun k ↦ y (k - 1) (t k)) dy (fun k ↦ ⟪z k (t k), δϑ⟫_ℝ)
    (fun k hk ↦ by simpa using hstep k hk) (fun k hk ↦ by simpa using hjump k hk)
    hs0 hyT (by simp [hzT])

/-- The approximate loss gradient computed by a numerical adjoint ODE solve, decomposed as the
sum of the true loss gradient $\frac{\mathrm{d}\mathrm{Loss}}{\mathrm{d}\vartheta}$ and the
numerical adjoint ODE integration error. -/
def perturbedAdjointGrad {G : Type*} [Add G] (gradLoss errAdj : G) : G := gradLoss + errAdj

theorem perturbedAdjointGrad_def {G : Type*} [Add G] (gradLoss errAdj : G) :
    perturbedAdjointGrad gradLoss errAdj = gradLoss + errAdj := by rfl

@[simp, grind =]
theorem perturbedAdjointGrad_apply {G : Type*} [Add G] (gradLoss errAdj : G) :
    perturbedAdjointGrad gradLoss errAdj = gradLoss + errAdj := by rfl

/-- A parameter vector is a stationary point of the optimise-then-discretise training procedure
($\frac{\mathrm{d}\mathrm{Loss}}{\mathrm{d}\vartheta} + \text{adjoint ODE error} = 0$) if and only
if the true loss gradient equals the negative of the adjoint ODE error. -/
theorem perturbedAdjointGrad_eq_zero_iff {G : Type*} [AddCommGroup G] (gradLoss errAdj : G) :
    perturbedAdjointGrad gradLoss errAdj = 0 ↔ gradLoss = -errAdj :=
  add_eq_zero_iff_eq_neg

/-- At an optimise-then-discretise stationary point where
$\frac{\mathrm{d}\mathrm{Loss}}{\mathrm{d}\vartheta} + \text{adjoint ODE error} = 0$, the true
loss gradient vanishes if and only if the adjoint ODE integration error vanishes. -/
theorem gradLoss_eq_zero_of_perturbedAdjointGrad_eq_zero_iff {G : Type*} [AddCommGroup G]
    {gradLoss errAdj : G} (hstat : perturbedAdjointGrad gradLoss errAdj = 0) :
    gradLoss = 0 ↔ errAdj = 0 := by
  rw [(perturbedAdjointGrad_eq_zero_iff gradLoss errAdj).mp hstat, neg_eq_zero]

/-- At an optimise-then-discretise stationary point, the norm of the residual true loss gradient
equals the norm of the numerical adjoint ODE integration error. -/
theorem norm_gradLoss_eq_of_perturbedAdjointGrad_eq_zero {G : Type*} [SeminormedAddCommGroup G]
    {gradLoss errAdj : G} (hstat : perturbedAdjointGrad gradLoss errAdj = 0) :
    ‖gradLoss‖ = ‖errAdj‖ := by
  rw [(perturbedAdjointGrad_eq_zero_iff gradLoss errAdj).mp hstat, norm_neg]

/-!
### Section 5: Section 4 Training Operators: Gradient Clipping & Trajectory Splitting
-/

/-- Norm-threshold gradient clipping with threshold $r$: leaves vectors with $\|\mathbf{v}\| \le r$
unchanged and rescales vectors with $\|\mathbf{v}\| > r$ to have norm $r$ along the same
direction. -/
noncomputable def gradientClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : E) : E :=
  if ‖v‖ ≤ r then v else (r / ‖v‖) • v

theorem gradientClip_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (v : E) :
    gradientClip r v = if ‖v‖ ≤ r then v else (r / ‖v‖) • v := by rfl

/-- Gradient clipping leaves any gradient with $\|\mathbf{v}\| \le r$ unchanged. -/
theorem gradientClip_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (h : ‖v‖ ≤ r) : gradientClip r v = v := by simp [gradientClip, h]

/-- Gradient clipping rescales any gradient with $\|\mathbf{v}\| > r$ by $r / \|\mathbf{v}\|$. -/
theorem gradientClip_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (h : r < ‖v‖) : gradientClip r v = (r / ‖v‖) • v := by
  simp [gradientClip, not_le.mpr h]

@[simp]
theorem gradientClip_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) : gradientClip r (0 : E) = 0 := by
  rw [gradientClip_of_le]; simpa using hr

/-- When $\|\mathbf{v}\| \le r$, the clipped gradient retains norm $\|\mathbf{v}\|$. -/
theorem norm_gradientClip_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (h : ‖v‖ ≤ r) : ‖gradientClip r v‖ = ‖v‖ := by rw [gradientClip_of_le h]

/-- When $\|\mathbf{v}\| > r$ and $r \ge 0$, the clipped gradient has norm exactly $r$. -/
theorem norm_gradientClip_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (hr : 0 ≤ r) (h : r < ‖v‖) : ‖gradientClip r v‖ = r := by
  rw [gradientClip_of_gt h, norm_smul, Real.norm_eq_abs]
  have hnorm_pos : 0 < ‖v‖ := lt_of_le_of_lt hr h
  rw [abs_of_nonneg (div_nonneg hr hnorm_pos.le), div_mul_cancel₀ r (ne_of_gt hnorm_pos)]

/-- For $r \ge 0$, the norm of `gradientClip r v` equals $\min(\|\mathbf{v}\|, r)$. -/
theorem norm_gradientClip_eq_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖gradientClip r v‖ = min ‖v‖ r := by
  by_cases h : ‖v‖ ≤ r
  · rw [norm_gradientClip_of_le h, min_eq_left h]
  · push Not at h; rw [norm_gradientClip_of_gt hr h, min_eq_right h.le]

/-- For $r \ge 0$, the norm of the clipped gradient never exceeds the threshold $r$. -/
theorem norm_gradientClip_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖gradientClip r v‖ ≤ r := by
  rw [norm_gradientClip_eq_min hr]; exact min_le_right ‖v‖ r

/-- For $r \ge 0$, gradient clipping is a contraction in norm: $\|\mathrm{clip}_r(\mathbf{v})\| \le
\|\mathbf{v}\|$. -/
theorem norm_gradientClip_le_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖gradientClip r v‖ ≤ ‖v‖ := by
  rw [norm_gradientClip_eq_min hr]; exact min_le_left ‖v‖ r

/-- The inner product of the clipped gradient with the original gradient equals
$\min(\|\mathbf{v}\|, r) \|\mathbf{v}\|$. -/
theorem inner_gradientClip_self_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) : ⟪gradientClip r v, v⟫_ℝ = min ‖v‖ r * ‖v‖ := by
  by_cases h : ‖v‖ ≤ r
  · rw [gradientClip_of_le h, real_inner_self_eq_norm_mul_norm, min_eq_left h]
  · push Not at h
    have hnorm_pos : 0 < ‖v‖ := lt_of_le_of_lt hr h
    rw [gradientClip_of_gt h, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
      min_eq_right h.le, ← mul_assoc, div_mul_cancel₀ r (ne_of_gt hnorm_pos)]

/-- Gradient clipping preserves the descent direction: for $r \ge 0$, the inner product between the
clipped gradient and the unclipped gradient is always non-negative. -/
theorem inner_gradientClip_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (v : E) : 0 ≤ ⟪gradientClip r v, v⟫_ℝ := by
  rw [inner_gradientClip_self_eq hr]
  exact mul_nonneg (le_min (norm_nonneg v) hr) (norm_nonneg v)

/-- For a positive clipping threshold $r > 0$, the clipped gradient vanishes if and only if the
original gradient vanishes. -/
theorem gradientClip_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (v : E) : gradientClip r v = 0 ↔ v = 0 := by
  rw [← norm_eq_zero, norm_gradientClip_eq_min hr.le]
  constructor
  · intro hmin
    rcases min_cases ‖v‖ r with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact norm_eq_zero.mp (h1.symm.trans hmin)
    · linarith
  · rintro rfl; simp [min_eq_left hr.le]

/-- Trajectory splitting operator partitioning a long discrete trajectory `traj : ℕ → α` into
contiguous sub-trajectories of $N_t$ time steps ($N_t + 1$ snapshots indexed by `Fin (N_t + 1)`),
where the $m$-th sub-trajectory samples snapshot indices $m N_t + j$ for $0 \le j \le N_t$. -/
def splitTrajectory {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) (j : Fin (N_t + 1)) : α :=
  traj (m * N_t + j.val)

theorem splitTrajectory_def {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) (j : Fin (N_t + 1)) :
    splitTrajectory N_t traj m j = traj (m * N_t + j.val) := by rfl

@[simp, grind =]
theorem splitTrajectory_apply {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) (j : Fin (N_t + 1)) :
    splitTrajectory N_t traj m j = traj (m * N_t + j.val) := by rfl

/-- The initial sub-trajectory ($m = 0$) simply restricts the original trajectory to its first
$N_t + 1$ snapshots. -/
theorem splitTrajectory_zero_subtraj {α : Type*} (N_t : ℕ) (traj : ℕ → α) (j : Fin (N_t + 1)) :
    splitTrajectory N_t traj 0 j = traj j.val := by simp [splitTrajectory]

/-- The initial condition ($j = 0$) of the $m$-th split sub-trajectory is the snapshot at global
time step $m N_t$. -/
theorem splitTrajectory_init {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) :
    splitTrajectory N_t traj m 0 = traj (m * N_t) := by simp [splitTrajectory]

/-- The final snapshot ($j = N_t$) of the $m$-th split sub-trajectory is the snapshot at global
time step $(m + 1) N_t$. -/
theorem splitTrajectory_last {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) :
    splitTrajectory N_t traj m (Fin.last N_t) = traj ((m + 1) * N_t) := by
  simp only [splitTrajectory_apply, Fin.val_last]; congr 1; ring

/-- Inter-segment boundary continuity of trajectory splitting: the last snapshot of the $m$-th
sub-trajectory equals the initial condition of the $(m + 1)$-th sub-trajectory. -/
theorem splitTrajectory_last_eq_next_init {α : Type*} (N_t : ℕ) (traj : ℕ → α) (m : ℕ) :
    splitTrajectory N_t traj m (Fin.last N_t) = splitTrajectory N_t traj (m + 1) 0 := by
  rw [splitTrajectory_last, splitTrajectory_init]

/-- Autonomous rollout consistency under trajectory splitting: every split sub-trajectory of an
autonomous discrete solver trajectory `discreteTrajectory G ϑ u0` is itself the exact discrete
solver rollout starting from the sub-trajectory's initial condition. -/
theorem splitTrajectory_discreteTrajectory {E Θ : Type*}
    (G : E → Θ → E) (ϑ : Θ) (u0 : E) (N_t m : ℕ) (j : Fin (N_t + 1)) :
    splitTrajectory N_t (discreteTrajectory G ϑ u0) m j =
      discreteTrajectory G ϑ (splitTrajectory N_t (discreteTrajectory G ϑ u0) m 0) j.val := by
  simp only [splitTrajectory_apply, Fin.val_zero, add_zero]
  exact discreteTrajectory_add G ϑ u0 (m * N_t) j.val

/-- Concrete trajectory-splitting decomposition for the Kuramoto-Sivashinsky
discretise-then-optimise experiments with $N_t = 30$: a 121-snapshot training trajectory
($0 \le k \le 120$) splits into $4$ sub-trajectories of $31$ snapshots each ($4 \times 30 + 1 =
121$), and every accessed global snapshot index lies strictly below $121$. -/
theorem ks_splitTrajectory_30_bounds (m : Fin 4) (j : Fin 31) :
    4 * 30 + 1 = 121 ∧ 30 + 1 = 31 ∧ m.val * 30 + j.val < 121 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hm : m.val ≤ 3 := Nat.le_of_lt_succ m.isLt
  have hj : j.val < 31 := j.isLt
  omega

/-- Concrete trajectory-splitting decomposition for the Kuramoto-Sivashinsky
discretise-then-optimise experiments with $N_t = 8$: a 121-snapshot training trajectory
($0 \le k \le 120$) splits into $15$ sub-trajectories of $9$ snapshots each ($15 \times 8 + 1 =
121$), and every accessed global snapshot index lies strictly below $121$. -/
theorem ks_splitTrajectory_8_bounds (m : Fin 15) (j : Fin 9) :
    15 * 8 + 1 = 121 ∧ 8 + 1 = 9 ∧ m.val * 8 + j.val < 121 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hm : m.val ≤ 14 := Nat.le_of_lt_succ m.isLt
  have hj : j.val < 9 := j.isLt
  omega

end Papers.arxiv_2210_14675
