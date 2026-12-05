module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Budzinski, Tung T. Nguyen,
Gabriel B. Benigno, Jacqueline Đoàn, Ján Mináč, Terrence J. Sejnowski, and Lyle E. Muller,
"Analytical prediction of specific spatiotemporal patterns in nonlinear oscillator networks with
distance-dependent time delays", arXiv:2207.13785 (v1), https://arxiv.org/abs/2207.13785
(DOI: 10.1103/PhysRevResearch.5.013159). Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Delay-Operator and Complex-Valued Phase Formulation of the Kuramoto Model

This module formalizes the non-delayed, time-delayed, and phase-lagged Kuramoto oscillator
equations on finite weighted networks, the phase-lag approximation $\eta = \omega_0 \tau$ with its
exact linear-trajectory coincidence and quantitative Lipschitz error bound, the complex-valued
delay-operator matrix $W = \epsilon e^{-\mathrm{i}\eta} \circ A$, and the exponential change of
variables $x(t) = e^{\mathrm{i}\psi(t)}$ linking the complexified Kuramoto phase ODE to the linear
generator $\mathrm{diag}(\mathrm{i}\omega) + W$.

## Main declarations

- `phaseLagMatrix`: phase-lag matrix $\eta = \omega_0 \tau$ associated with reference frequency
  $\omega_0$ and delay matrix $\tau$.
- `kuramotoRHS`, `IsKuramotoSolution`: non-delayed Kuramoto vector field and solution predicate.
- `delayedKuramotoRHS`, `IsDelayedKuramotoSolution`, `delayedKuramotoRHS_zero_delay`:
  time-delayed Kuramoto vector field, solution predicate, and zero-delay reduction.
- `phaseLagKuramotoRHS`, `IsPhaseLagKuramotoSolution`,
  `delayedKuramotoRHS_eq_phaseLagKuramotoRHS`, `delayedKuramotoRHS_uniform_rotation`,
  `abs_delayedKuramotoRHS_sub_phaseLagKuramotoRHS_le`: phase-lag Kuramoto vector field, exact
  reduction on linear-phase and uniformly rotating trajectories, and Lipschitz error bound.
- `delayOperatorMatrix`, `isSymm_delayOperatorMatrix`: complex delay-operator matrix
  $W = \epsilon e^{-\mathrm{i}\eta} \circ A$ and symmetry preservation.
- `complexStateOfPhase`, `complexKuramotoGenerator`, `complexKuramotoGenerator_mulVec_apply`:
  exponential state map $x = e^{\mathrm{i}\psi}$ and linear generator
  $\mathrm{diag}(\mathrm{i}\omega) + W$.
- `complexPhaseRHS`, `re_complexPhaseRHS_ofReal`, `I_mul_complexPhaseRHS`,
  `complexPhaseRHS_eq_matrix_form`: complexified Kuramoto phase vector field, real-part agreement
  with the phase-lag model, and Euler-identity matrix reformulation.
- `hasDerivAt_complexStateOfPhase`, `hasDerivAt_complexPhase_of_hasDerivAt_complexState`,
  `hasDerivAt_complexPhaseLog_of_hasDerivAt_linear`: exact equivalence between the complexified
  phase ODE and the linear complex matrix ODE $\dot{x} = (\mathrm{diag}(\mathrm{i}\omega) + W) x$.

## Source correspondence

Corresponds to Section II and Appendix A of
`arXiv:2207.13785v1`:
-  (Eq. (1)): `kuramotoRHS`, `IsKuramotoSolution`.
-  (Eq. (2)): `delayedKuramotoRHS`, `IsDelayedKuramotoSolution`,
  `delayedKuramotoRHS_zero_delay`.
-  (Eq. (8)): `phaseLagMatrix`, `phaseLagKuramotoRHS`,
  `IsPhaseLagKuramotoSolution`, `delayedKuramotoRHS_eq_phaseLagKuramotoRHS`,
  `abs_delayedKuramotoRHS_sub_phaseLagKuramotoRHS_le`.
-  (Eq. (4) and Eq. (11)): `delayOperatorMatrix`,
  `isSymm_delayOperatorMatrix`.
-  (Eqs. (9)–(13)): `complexPhaseRHS`, `re_complexPhaseRHS_ofReal`,
  `I_mul_complexPhaseRHS`, `complexPhaseRHS_eq_matrix_form`.
-  (Eq. (14)): `complexStateOfPhase`, `complexKuramotoGenerator`,
  `hasDerivAt_complexStateOfPhase`, `hasDerivAt_complexPhase_of_hasDerivAt_complexState`,
  `hasDerivAt_complexPhaseLog_of_hasDerivAt_linear`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2207_13785

section PhaseLagMatrix

variable {n : Type*}

/-- Phase-lag matrix $\eta = \omega_0 \tau$ associated with reference frequency $\omega_0$ and
time-delay matrix $\tau$. -/
def phaseLagMatrix (ω₀ : ℝ) (τ : Matrix n n ℝ) : Matrix n n ℝ :=
  ω₀ • τ

theorem phaseLagMatrix_def (ω₀ : ℝ) (τ : Matrix n n ℝ) :
    phaseLagMatrix ω₀ τ = ω₀ • τ := by
  rfl

@[simp, grind =]
theorem phaseLagMatrix_apply (ω₀ : ℝ) (τ : Matrix n n ℝ) (i j : n) :
    phaseLagMatrix ω₀ τ i j = ω₀ * τ i j := by
  rfl

@[simp]
theorem phaseLagMatrix_zero_freq (τ : Matrix n n ℝ) :
    phaseLagMatrix 0 τ = 0 := by
  ext i j
  simp [phaseLagMatrix]

@[simp]
theorem phaseLagMatrix_zero_delay (ω₀ : ℝ) :
    phaseLagMatrix (n := n) ω₀ 0 = 0 := by
  ext i j
  simp [phaseLagMatrix]

end PhaseLagMatrix

section KuramotoModels

variable {n : Type*} [Fintype n]

/-- Non-delayed Kuramoto vector field on a finite weighted network:
$\omega_i + \epsilon \sum_j A_{ij} \sin(\theta_j - \theta_i)$. -/
noncomputable def kuramotoRHS (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ) (θ : n → ℝ) (i : n) : ℝ :=
  ω i + ε * ∑ j : n, A i j * Real.sin (θ j - θ i)

theorem kuramotoRHS_def (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ) (θ : n → ℝ) (i : n) :
    kuramotoRHS ω ε A θ i = ω i + ε * ∑ j : n, A i j * Real.sin (θ j - θ i) := by
  rfl

@[simp, grind =]
theorem kuramotoRHS_zero_eps (ω : n → ℝ) (A : Matrix n n ℝ) (θ : n → ℝ) (i : n) :
    kuramotoRHS ω 0 A θ i = ω i := by
  simp [kuramotoRHS]

@[simp, grind =]
theorem kuramotoRHS_zero_adj (ω : n → ℝ) (ε : ℝ) (θ : n → ℝ) (i : n) :
    kuramotoRHS ω ε 0 θ i = ω i := by
  simp [kuramotoRHS]

/-- Predicate asserting that a trajectory $\theta : \mathbb{R} \to (n \to \mathbb{R})$ solves the
non-delayed Kuramoto differential equations entrywise at every time $t \in \mathbb{R}$. -/
def IsKuramotoSolution (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ) (θ : ℝ → n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (kuramotoRHS ω ε A (θ t) i) t

theorem isKuramotoSolution_iff (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ) (θ : ℝ → n → ℝ) :
    IsKuramotoSolution ω ε A θ ↔
      ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (kuramotoRHS ω ε A (θ t) i) t :=
  Iff.rfl

/-- Time-delayed Kuramoto vector field evaluated at time $t$ along a trajectory $\theta$:
$\omega_i + \epsilon \sum_j A_{ij} \sin(\theta_j(t - \tau_{ij}) - \theta_i(t))$. -/
noncomputable def delayedKuramotoRHS (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ) (τ : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) (t : ℝ) (i : n) : ℝ :=
  ω i + ε * ∑ j : n, A i j * Real.sin (θ (t - τ i j) j - θ t i)

theorem delayedKuramotoRHS_def (ω : n → ℝ) (ε : ℝ) (A τ : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) (t : ℝ) (i : n) :
    delayedKuramotoRHS ω ε A τ θ t i =
      ω i + ε * ∑ j : n, A i j * Real.sin (θ (t - τ i j) j - θ t i) := by
  rfl

@[simp, grind =]
theorem delayedKuramotoRHS_zero_delay (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) (t : ℝ) (i : n) :
    delayedKuramotoRHS ω ε A 0 θ t i = kuramotoRHS ω ε A (θ t) i := by
  simp [delayedKuramotoRHS, kuramotoRHS]

/-- Predicate asserting that a trajectory $\theta : \mathbb{R} \to (n \to \mathbb{R})$ solves the
time-delayed Kuramoto differential equations entrywise at every time $t \in \mathbb{R}$. -/
def IsDelayedKuramotoSolution (ω : n → ℝ) (ε : ℝ) (A τ : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (delayedKuramotoRHS ω ε A τ θ t i) t

theorem isDelayedKuramotoSolution_iff (ω : n → ℝ) (ε : ℝ) (A τ : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) :
    IsDelayedKuramotoSolution ω ε A τ θ ↔
      ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (delayedKuramotoRHS ω ε A τ θ t i) t :=
  Iff.rfl

@[simp]
theorem isDelayedKuramotoSolution_zero_delay (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) :
    IsDelayedKuramotoSolution ω ε A 0 θ ↔ IsKuramotoSolution ω ε A θ := by
  simp [IsDelayedKuramotoSolution, IsKuramotoSolution]

/-- Phase-lag Kuramoto vector field on a finite weighted network with lag matrix $\eta$:
$\omega_i + \epsilon \sum_j A_{ij} \sin(\theta_j - \theta_i - \eta_{ij})$. -/
noncomputable def phaseLagKuramotoRHS (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (θ : n → ℝ) (i : n) : ℝ :=
  ω i + ε * ∑ j : n, A i j * Real.sin (θ j - θ i - η i j)

theorem phaseLagKuramotoRHS_def (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (θ : n → ℝ) (i : n) :
    phaseLagKuramotoRHS ω ε A η θ i =
      ω i + ε * ∑ j : n, A i j * Real.sin (θ j - θ i - η i j) := by
  rfl

@[simp, grind =]
theorem phaseLagKuramotoRHS_zero_lag (ω : n → ℝ) (ε : ℝ) (A : Matrix n n ℝ)
    (θ : n → ℝ) (i : n) :
    phaseLagKuramotoRHS ω ε A 0 θ i = kuramotoRHS ω ε A θ i := by
  simp [phaseLagKuramotoRHS, kuramotoRHS]

/-- Predicate asserting that a trajectory $\theta : \mathbb{R} \to (n \to \mathbb{R})$ solves the
phase-lag Kuramoto differential equations entrywise at every time $t \in \mathbb{R}$. -/
def IsPhaseLagKuramotoSolution (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (phaseLagKuramotoRHS ω ε A η (θ t) i) t

theorem isPhaseLagKuramotoSolution_iff (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (θ : ℝ → n → ℝ) :
    IsPhaseLagKuramotoSolution ω ε A η θ ↔
      ∀ t : ℝ, ∀ i : n, HasDerivAt (fun s ↦ θ s i) (phaseLagKuramotoRHS ω ε A η (θ t) i) t :=
  Iff.rfl

/-- Exact phase-lag reduction: whenever the delayed phases satisfy the linear shift relation
$\theta_j(t - \tau_{ij}) = \theta_j(t) - \omega_0 \tau_{ij}$ for all $j$, the time-delayed
Kuramoto vector field coincides identically with the phase-lag Kuramoto vector field for
$\eta = \omega_0 \tau$. -/
theorem delayedKuramotoRHS_eq_phaseLagKuramotoRHS (ω : n → ℝ) (ε ω₀ : ℝ)
    (A τ : Matrix n n ℝ) (θ : ℝ → n → ℝ) (t : ℝ) (i : n)
    (hshift : ∀ j : n, θ (t - τ i j) j = θ t j - ω₀ * τ i j) :
    delayedKuramotoRHS ω ε A τ θ t i =
      phaseLagKuramotoRHS ω ε A (phaseLagMatrix ω₀ τ) (θ t) i := by
  simp only [delayedKuramotoRHS, phaseLagKuramotoRHS, phaseLagMatrix_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hshift j]
  ring_nf

/-- On any uniformly rotating trajectory $\theta_j(t) = \omega_0 t + \phi_j$, the time-delayed
Kuramoto vector field agrees identically with the phase-lag vector field for $\eta = \omega_0 \tau$.
-/
theorem delayedKuramotoRHS_uniform_rotation (ω : n → ℝ) (ε ω₀ : ℝ)
    (A τ : Matrix n n ℝ) (ϕ : n → ℝ) (t : ℝ) (i : n) :
    delayedKuramotoRHS ω ε A τ (fun s j ↦ ω₀ * s + ϕ j) t i =
      phaseLagKuramotoRHS ω ε A (phaseLagMatrix ω₀ τ) (fun j ↦ ω₀ * t + ϕ j) i := by
  refine delayedKuramotoRHS_eq_phaseLagKuramotoRHS ω ε ω₀ A τ _ t i fun j ↦ ?_
  ring

/-- Quantitative Lipschitz error bound for the phase-lag approximation: if the linear-delay
approximation error $|\theta_j(t - \tau_{ij}) - (\theta_j(t) - \omega_0 \tau_{ij})|$ is bounded by
$\delta$ for every $j$, then the delayed and phase-lagged vector fields at node $i$ differ by at
most $|\epsilon| (\sum_j |A_{ij}|) \delta$. -/
theorem abs_delayedKuramotoRHS_sub_phaseLagKuramotoRHS_le (ω : n → ℝ) (ε ω₀ δ : ℝ)
    (A τ : Matrix n n ℝ) (θ : ℝ → n → ℝ) (t : ℝ) (i : n)
    (hδ : ∀ j : n, |θ (t - τ i j) j - (θ t j - ω₀ * τ i j)| ≤ δ) :
    |delayedKuramotoRHS ω ε A τ θ t i -
        phaseLagKuramotoRHS ω ε A (phaseLagMatrix ω₀ τ) (θ t) i| ≤
      |ε| * (∑ j : n, |A i j|) * δ := by
  simp only [delayedKuramotoRHS, phaseLagKuramotoRHS, phaseLagMatrix_apply]
  have hsub :
      (ω i + ε * ∑ j : n, A i j * Real.sin (θ (t - τ i j) j - θ t i)) -
        (ω i + ε * ∑ j : n, A i j * Real.sin (θ t j - θ t i - ω₀ * τ i j)) =
      ε * ∑ j : n,
        A i j * (Real.sin (θ (t - τ i j) j - θ t i) -
          Real.sin (θ t j - θ t i - ω₀ * τ i j)) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub, abs_mul]
  have hsum :
      |∑ j : n,
          A i j * (Real.sin (θ (t - τ i j) j - θ t i) -
            Real.sin (θ t j - θ t i - ω₀ * τ i j))| ≤
        (∑ j : n, |A i j|) * δ := by
    calc
      |∑ j : n,
          A i j * (Real.sin (θ (t - τ i j) j - θ t i) -
            Real.sin (θ t j - θ t i - ω₀ * τ i j))|
        ≤ ∑ j : n,
            |A i j * (Real.sin (θ (t - τ i j) j - θ t i) -
              Real.sin (θ t j - θ t i - ω₀ * τ i j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : n, |A i j| * δ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsin :=
            Real.abs_sin_sub_sin_le (θ (t - τ i j) j - θ t i) (θ t j - θ t i - ω₀ * τ i j)
          have harg :
              (θ (t - τ i j) j - θ t i) - (θ t j - θ t i - ω₀ * τ i j) =
                θ (t - τ i j) j - (θ t j - ω₀ * τ i j) := by
            ring
          rw [harg] at hsin
          exact hsin.trans (hδ j)
      _ = (∑ j : n, |A i j|) * δ := (Finset.sum_mul _ _ _).symm
  calc
    |ε| * |∑ j : n,
        A i j * (Real.sin (θ (t - τ i j) j - θ t i) -
          Real.sin (θ t j - θ t i - ω₀ * τ i j))|
      ≤ |ε| * ((∑ j : n, |A i j|) * δ) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |ε| * (∑ j : n, |A i j|) * δ := (mul_assoc _ _ _).symm

end KuramotoModels

section DelayOperator

variable {n : Type*}

/-- Complex delay-operator matrix $W = \epsilon e^{-\mathrm{i}\eta} \circ A$, whose $(i, j)$ entry
is $\epsilon e^{-\mathrm{i}\eta_{ij}} A_{ij}$. -/
noncomputable def delayOperatorMatrix (ε : ℝ) (η A : Matrix n n ℝ) : Matrix n n ℂ :=
  (ε : ℂ) • (Matrix.of (fun i j ↦ Complex.exp (-Complex.I * (η i j : ℂ))) ⊙ A.map Complex.ofReal)

theorem delayOperatorMatrix_def (ε : ℝ) (η A : Matrix n n ℝ) :
    delayOperatorMatrix ε η A =
      (ε : ℂ) •
        (Matrix.of (fun i j ↦ Complex.exp (-Complex.I * (η i j : ℂ))) ⊙ A.map Complex.ofReal) := by
  rfl

@[simp, grind =]
theorem delayOperatorMatrix_apply (ε : ℝ) (η A : Matrix n n ℝ) (i j : n) :
    delayOperatorMatrix ε η A i j =
      (ε : ℂ) * Complex.exp (-Complex.I * (η i j : ℂ)) * (A i j : ℂ) := by
  simp [delayOperatorMatrix, mul_assoc]

@[simp]
theorem delayOperatorMatrix_zero_eps (η A : Matrix n n ℝ) :
    delayOperatorMatrix 0 η A = 0 := by
  ext i j
  simp

@[simp]
theorem delayOperatorMatrix_zero_adj (ε : ℝ) (η : Matrix n n ℝ) :
    delayOperatorMatrix ε η 0 = 0 := by
  ext i j
  simp

@[simp]
theorem delayOperatorMatrix_zero_lag (ε : ℝ) (A : Matrix n n ℝ) :
    delayOperatorMatrix ε 0 A = (ε : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp

theorem transpose_delayOperatorMatrix (ε : ℝ) (η A : Matrix n n ℝ) :
    (delayOperatorMatrix ε η A)ᵀ = delayOperatorMatrix ε ηᵀ Aᵀ := by
  ext i j
  simp

/-- Symmetry of the complex delay-operator matrix: if both the phase-lag matrix $\eta$ and the
adjacency matrix $A$ are symmetric, then $W = \epsilon e^{-\mathrm{i}\eta} \circ A$ is symmetric
(complex symmetric, i.e. $W^{\mathsf{T}} = W$). -/
theorem isSymm_delayOperatorMatrix {ε : ℝ} {η A : Matrix n n ℝ}
    (hη : η.IsSymm) (hA : A.IsSymm) :
    (delayOperatorMatrix ε η A).IsSymm := by
  rw [Matrix.IsSymm, transpose_delayOperatorMatrix, hη.eq, hA.eq]

/-- Exponential state map $x(t) = e^{\mathrm{i}\psi(t)}$ sending complex phases
$\psi : n \to \mathbb{C}$ to complex oscillator states. -/
noncomputable def complexStateOfPhase (ψ : n → ℂ) : n → ℂ :=
  fun i ↦ Complex.exp (Complex.I * ψ i)

theorem complexStateOfPhase_def (ψ : n → ℂ) :
    complexStateOfPhase ψ = fun i ↦ Complex.exp (Complex.I * ψ i) := by
  rfl

@[simp, grind =]
theorem complexStateOfPhase_apply (ψ : n → ℂ) (i : n) :
    complexStateOfPhase ψ i = Complex.exp (Complex.I * ψ i) := by
  rfl

theorem complexStateOfPhase_apply_ne_zero (ψ : n → ℂ) (i : n) :
    complexStateOfPhase ψ i ≠ 0 :=
  Complex.exp_ne_zero _

/-- Linear generator matrix $\mathrm{diag}(\mathrm{i}\omega) + W$ governing the exponential state
evolution $\dot{x} = (\mathrm{diag}(\mathrm{i}\omega) + W) x$. -/
noncomputable def complexKuramotoGenerator [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i ↦ Complex.I * (ω i : ℂ)) + delayOperatorMatrix ε η A

theorem complexKuramotoGenerator_def [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) :
    complexKuramotoGenerator ω ε η A =
      Matrix.diagonal (fun i ↦ Complex.I * (ω i : ℂ)) + delayOperatorMatrix ε η A := by
  rfl

@[simp, grind =]
theorem complexKuramotoGenerator_apply [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (i j : n) :
    complexKuramotoGenerator ω ε η A i j =
      (if i = j then Complex.I * (ω i : ℂ) else 0) + delayOperatorMatrix ε η A i j := by
  simp [complexKuramotoGenerator, Matrix.diagonal_apply]

end DelayOperator

section ComplexValuedLinearization

variable {n : Type*} [Fintype n]

/-- Complexified Kuramoto phase vector field with phase-lag matrix $\eta$:
$\omega_i + \epsilon \sum_j A_{ij} (\sin(\psi_j - \psi_i - \eta_{ij}) -
\mathrm{i}\cos(\psi_j - \psi_i - \eta_{ij}))$. -/
noncomputable def complexPhaseRHS (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (ψ : n → ℂ) (i : n) : ℂ :=
  (ω i : ℂ) +
    (ε : ℂ) * ∑ j : n, (A i j : ℂ) *
      (Complex.sin (ψ j - ψ i - (η i j : ℂ)) -
        Complex.I * Complex.cos (ψ j - ψ i - (η i j : ℂ)))

theorem complexPhaseRHS_def (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ) (ψ : n → ℂ) (i : n) :
    complexPhaseRHS ω ε A η ψ i =
      (ω i : ℂ) +
        (ε : ℂ) * ∑ j : n, (A i j : ℂ) *
          (Complex.sin (ψ j - ψ i - (η i j : ℂ)) -
            Complex.I * Complex.cos (ψ j - ψ i - (η i j : ℂ))) := by
  rfl

/-- For real phase vectors $\psi_j = \theta_j \in \mathbb{R}$, the real part of the complexified
phase vector field coincides identically with the nonlinear phase-lag Kuramoto vector field. -/
theorem re_complexPhaseRHS_ofReal (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (θ : n → ℝ) (i : n) :
    (complexPhaseRHS ω ε A η (fun j ↦ (θ j : ℂ)) i).re =
      phaseLagKuramotoRHS ω ε A η θ i := by
  have hterm : ∀ j : n,
      (Complex.sin ((θ j : ℂ) - (θ i : ℂ) - (η i j : ℂ)) -
          Complex.I * Complex.cos ((θ j : ℂ) - (θ i : ℂ) - (η i j : ℂ))).re =
        Real.sin (θ j - θ i - η i j) := by
    intro j
    have hcast : (θ j : ℂ) - (θ i : ℂ) - (η i j : ℂ) = ((θ j - θ i - η i j : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  simp only [complexPhaseRHS, phaseLagKuramotoRHS, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j]

/-- Euler-identity reformulation of the complexified phase vector field:
$\mathrm{i} \cdot \mathrm{complexPhaseRHS}_i(\psi) = \mathrm{i}\omega_i +
e^{-\mathrm{i}\psi_i} \sum_j W_{ij} e^{\mathrm{i}\psi_j}$. -/
theorem I_mul_complexPhaseRHS (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (ψ : n → ℂ) (i : n) :
    Complex.I * complexPhaseRHS ω ε A η ψ i =
      Complex.I * (ω i : ℂ) +
        Complex.exp (-Complex.I * ψ i) *
          ∑ j : n, delayOperatorMatrix ε η A i j * Complex.exp (Complex.I * ψ j) := by
  have heuler : ∀ z : ℂ, Complex.I * (Complex.sin z - Complex.I * Complex.cos z) =
      Complex.exp (Complex.I * z) := by
    intro z
    rw [mul_comm Complex.I z, Complex.exp_mul_I]
    ring_nf
    simp [Complex.I_sq]
  simp only [complexPhaseRHS, delayOperatorMatrix_apply]
  rw [mul_add, ← mul_assoc Complex.I (ε : ℂ), mul_comm Complex.I (ε : ℂ), mul_assoc (ε : ℂ),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : Complex.I * ((A i j : ℂ) *
      (Complex.sin (ψ j - ψ i - (η i j : ℂ)) -
        Complex.I * Complex.cos (ψ j - ψ i - (η i j : ℂ)))) =
      (A i j : ℂ) * Complex.exp (Complex.I * (ψ j - ψ i - (η i j : ℂ))) := by
    rw [← mul_assoc, mul_comm Complex.I (A i j : ℂ), mul_assoc, heuler]
  rw [h1]
  have hexp :
      Complex.exp (Complex.I * (ψ j - ψ i - (η i j : ℂ))) =
        Complex.exp (-Complex.I * ψ i) *
          Complex.exp (-Complex.I * (η i j : ℂ)) * Complex.exp (Complex.I * ψ j) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Matrix-vector form of the complexified phase vector field:
$\mathrm{complexPhaseRHS}(\psi) = \omega + \mathrm{i}^{-1} \mathrm{diag}(e^{-\mathrm{i}\psi})
W e^{\mathrm{i}\psi}$. -/
theorem complexPhaseRHS_eq_matrix_form [DecidableEq n] (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (ψ : n → ℂ) :
    complexPhaseRHS ω ε A η ψ =
      (fun i ↦ (ω i : ℂ)) +
        (Complex.I)⁻¹ •
          (Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * ψ i)) *
            delayOperatorMatrix ε η A).mulVec (fun j ↦ Complex.exp (Complex.I * ψ j)) := by
  funext i
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  rw [I_mul_complexPhaseRHS]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
    mul_inv_cancel₀ hI, one_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]

/-- Entrywise evaluation of `(complexKuramotoGenerator ω ε η A).mulVec x`. -/
theorem complexKuramotoGenerator_mulVec_apply [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (η A : Matrix n n ℝ) (x : n → ℂ) (i : n) :
    (complexKuramotoGenerator ω ε η A).mulVec x i =
      Complex.I * (ω i : ℂ) * x i + ∑ j : n, delayOperatorMatrix ε η A i j * x j := by
  rw [complexKuramotoGenerator_def, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  rfl

/-- Exact algebraic bridge between `complexPhaseRHS` and `complexKuramotoGenerator` under the
exponential map $x = e^{\mathrm{i}\psi}$. -/
private lemma exp_I_mul_I_mul_complexPhaseRHS [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ) (ψ : n → ℂ) (i : n) :
    Complex.exp (Complex.I * ψ i) * (Complex.I * complexPhaseRHS ω ε A η ψ i) =
      (complexKuramotoGenerator ω ε η A).mulVec (complexStateOfPhase ψ) i := by
  rw [I_mul_complexPhaseRHS, complexKuramotoGenerator_mulVec_apply]
  simp only [complexStateOfPhase_apply]
  have hprod : Complex.exp (Complex.I * ψ i) * Complex.exp (-Complex.I * ψ i) = 1 := by
    rw [← Complex.exp_add]
    have hzero : Complex.I * ψ i + -Complex.I * ψ i = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * ψ i) *
        (Complex.I * (ω i : ℂ) +
          Complex.exp (-Complex.I * ψ i) *
            ∑ j : n, delayOperatorMatrix ε η A i j * Complex.exp (Complex.I * ψ j))
      = Complex.I * (ω i : ℂ) * Complex.exp (Complex.I * ψ i) +
          (Complex.exp (Complex.I * ψ i) * Complex.exp (-Complex.I * ψ i)) *
            ∑ j : n, delayOperatorMatrix ε η A i j * Complex.exp (Complex.I * ψ j) := by
        ring
    _ = Complex.I * (ω i : ℂ) * Complex.exp (Complex.I * ψ i) +
          ∑ j : n, delayOperatorMatrix ε η A i j * Complex.exp (Complex.I * ψ j) := by
        rw [hprod, one_mul]

/-- Exact linearization by the exponential change of variables $x(t) = e^{\mathrm{i}\psi(t)}$: if
$\psi$ satisfies the complexified phase ODE at time $t$, then $x(t) = e^{\mathrm{i}\psi(t)}$
satisfies the linear ODE $\dot{x}(t) = (\mathrm{diag}(\mathrm{i}\omega) + W) x(t)$ at $t$. -/
theorem hasDerivAt_complexStateOfPhase [DecidableEq n] (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ)
    (ψ : ℝ → n → ℂ) (t : ℝ)
    (hψ : ∀ i : n, HasDerivAt (fun s ↦ ψ s i) (complexPhaseRHS ω ε A η (ψ t) i) t) :
    ∀ i : n, HasDerivAt (fun s ↦ complexStateOfPhase (ψ s) i)
      ((complexKuramotoGenerator ω ε η A).mulVec (complexStateOfPhase (ψ t)) i) t := by
  intro i
  have hexp := ((hψ i).const_mul Complex.I).cexp
  simpa only [complexStateOfPhase_apply, exp_I_mul_I_mul_complexPhaseRHS] using hexp

/-- Converse linearization on complex phase lifts: if $s \mapsto \psi_i(s)$ is differentiable at
$t$ and its exponential $x(s) = e^{\mathrm{i}\psi(s)}$ solves the linear ODE
$\dot{x}(t) = (\mathrm{diag}(\mathrm{i}\omega) + W) x(t)$ at $t$, then $\psi$ solves the
complexified phase ODE at $t$. -/
theorem hasDerivAt_complexPhase_of_hasDerivAt_complexState [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ) (ψ : ℝ → n → ℂ) (t : ℝ)
    (hdiff : ∀ i : n, DifferentiableAt ℝ (fun s ↦ ψ s i) t)
    (hx : ∀ i : n, HasDerivAt (fun s ↦ complexStateOfPhase (ψ s) i)
      ((complexKuramotoGenerator ω ε η A).mulVec (complexStateOfPhase (ψ t)) i) t) :
    ∀ i : n, HasDerivAt (fun s ↦ ψ s i) (complexPhaseRHS ω ε A η (ψ t) i) t := by
  intro i
  have hv : HasDerivAt (fun s ↦ ψ s i) (deriv (fun s ↦ ψ s i) t) t := (hdiff i).hasDerivAt
  have hexp : HasDerivAt (fun s ↦ complexStateOfPhase (ψ s) i)
      (Complex.exp (Complex.I * ψ t i) * (Complex.I * deriv (fun s ↦ ψ s i) t)) t := by
    simpa only [complexStateOfPhase_apply] using (hv.const_mul Complex.I).cexp
  have heq : Complex.exp (Complex.I * ψ t i) * (Complex.I * deriv (fun s ↦ ψ s i) t) =
      Complex.exp (Complex.I * ψ t i) * (Complex.I * complexPhaseRHS ω ε A η (ψ t) i) := by
    rw [hexp.unique (hx i), exp_I_mul_I_mul_complexPhaseRHS]
  have hv_eq : deriv (fun s ↦ ψ s i) t = complexPhaseRHS ω ε A η (ψ t) i :=
    mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  rwa [hv_eq] at hv

/-- Converse linearization on slit-plane trajectories via the principal complex logarithm: if
$x : \mathbb{R} \to (n \to \mathbb{C})$ solves the linear ODE
$\dot{x}(t) = (\mathrm{diag}(\mathrm{i}\omega) + W) x(t)$ at $t$ and every entry $x_j(t)$ lies in
`Complex.slitPlane`, then the logarithmic phase lift $\psi_i(s) = -\mathrm{i}\log(x_i(s))$ solves
the complexified Kuramoto phase ODE at $t$. -/
theorem hasDerivAt_complexPhaseLog_of_hasDerivAt_linear [DecidableEq n]
    (ω : n → ℝ) (ε : ℝ) (A η : Matrix n n ℝ) (x : ℝ → n → ℂ) (t : ℝ)
    (hx : ∀ i : n, HasDerivAt (fun s ↦ x s i)
      ((complexKuramotoGenerator ω ε η A).mulVec (x t) i) t)
    (hslit : ∀ i : n, x t i ∈ Complex.slitPlane) :
    let ψ : ℝ → n → ℂ := fun s i ↦ -Complex.I * Complex.log (x s i)
    ∀ i : n, HasDerivAt (fun s ↦ ψ s i) (complexPhaseRHS ω ε A η (ψ t) i) t := by
  intro ψ i
  have hlog : HasDerivAt (fun s ↦ Complex.log (x s i))
      ((complexKuramotoGenerator ω ε η A).mulVec (x t) i / x t i) t :=
    (hx i).clog_real (hslit i)
  have hψ : HasDerivAt (fun s ↦ ψ s i)
      (-Complex.I * ((complexKuramotoGenerator ω ε η A).mulVec (x t) i / x t i)) t :=
    hlog.const_mul (-Complex.I)
  have hstate : complexStateOfPhase (ψ t) = x t := by
    funext j
    have hmul : Complex.I * (-Complex.I * Complex.log (x t j)) = Complex.log (x t j) := by
      have hI : Complex.I * -Complex.I = 1 := by simp
      rw [← mul_assoc, hI, one_mul]
    simp only [ψ, complexStateOfPhase_apply]
    rw [hmul]
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit j))
  have hval :
      -Complex.I * ((complexKuramotoGenerator ω ε η A).mulVec (x t) i / x t i) =
        complexPhaseRHS ω ε A η (ψ t) i := by
    have hne : x t i ≠ 0 := Complex.slitPlane_ne_zero (hslit i)
    apply mul_left_cancel₀ Complex.I_ne_zero
    apply mul_left_cancel₀ hne
    have hI : Complex.I * -Complex.I = 1 := by simp
    have hL :
        x t i * (Complex.I *
            (-Complex.I * ((complexKuramotoGenerator ω ε η A).mulVec (x t) i / x t i))) =
          (complexKuramotoGenerator ω ε η A).mulVec (x t) i := by
      rw [← mul_assoc Complex.I (-Complex.I), hI, one_mul, mul_div_cancel₀ _ hne]
    have hR :
        x t i * (Complex.I * complexPhaseRHS ω ε A η (ψ t) i) =
          (complexKuramotoGenerator ω ε η A).mulVec (x t) i := by
      have hxi : x t i = Complex.exp (Complex.I * ψ t i) := (congrFun hstate i).symm
      rw [hxi, exp_I_mul_I_mul_complexPhaseRHS, hstate]
    rw [hL, hR]
  rwa [hval] at hψ

end ComplexValuedLinearization

end Papers.arxiv_2207_13785
