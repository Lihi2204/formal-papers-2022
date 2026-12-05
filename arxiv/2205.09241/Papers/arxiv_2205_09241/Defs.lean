module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogSumExpActivation.Activations
public import PaperLib.Optimization.Convex.PiecewiseConstantControls.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Bounded
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Definitions for Neural ODE Trajectory Approximation of the Continuity Equation

This module defines the core mathematical objects, activation functions, piecewise constant
control spaces, vector-field regularity assumptions, single-hidden-layer neural network
approximation classes, and weak continuity-equation solution predicates for the formalization of
Elamvazhuthi, Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`).

The coordinate map `coordMap`, unit-interval sigmoidal predicate `IsSigmoidal`, neural ODE
vector field `neuralODEField`, and piecewise-constant control definitions `IsPiecewiseConstantOn`,
`PiecewiseConstantControls`, and `controlVectorField` re-export the general foundations from
`PaperLib.Optimization.Convex.PiecewiseConstantControls.Basic` (alongside `Real.sigmoid`,
`SpecialActivation.reluFn`, and `Matrix.toEuclideanLin`).

## Main declarations

* `Papers.«arxiv-2205.09241».coordMap`: coordinatewise application $\Sigma(x)$ of a scalar
  activation function $\sigma : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}^d$.
* `Papers.«arxiv-2205.09241».IsSigmoidal`, `Papers.«arxiv-2205.09241».logisticActivation`,
  `Papers.«arxiv-2205.09241».reluActivation`: sigmoidal predicate and canonical logistic and
  ReLU activation functions with Lipschitz and asymptotic properties.
* `Papers.«arxiv-2205.09241».neuralODEField`: the controlled neural ODE vector field
  $x \mapsto A \Sigma(W x + \theta)$.
* `Papers.«arxiv-2205.09241».IsPiecewiseConstantOn`,
  `Papers.«arxiv-2205.09241».PiecewiseConstantControls`: piecewise constant time-dependent
  weight schedules on $[0, T]$.
* `Papers.«arxiv-2205.09241».IsCaratheodoryUniformLip`: measurable-in-time, uniformly
  spatially Lipschitz vector-field condition (Assumption 3.1).
* `Papers.«arxiv-2205.09241».singleLayerScalarSet`,
  `Papers.«arxiv-2205.09241».singleLayerVectorSet`,
  `Papers.«arxiv-2205.09241».IsAdmissibleActivation`, and
  `Papers.«arxiv-2205.09241».exists_mem_singleLayerVectorSet_norm_lt`: single-hidden-layer
  superposition classes $\mathcal{F}$ and $\mathcal{F}_d$, regularity/density assumption
  (Assumption 3.2), and vector-valued uniform approximation on compact sets.
* `Papers.«arxiv-2205.09241».IsWeakContinuitySolution`,
  `Papers.«arxiv-2205.09241».HasCompactSupportMeasure`: weak continuity-equation curves in
  `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` and equivalence with the initial-value
  distributional test identity.

## Source correspondence

* Section 2 (`\label{sec:prob}`): equations `\eqref{eq:log}`, `\eqref{eq:relu}`,
  `\eqref{eq:node}`, `\eqref{eq:neurtra}`.
* Section 3 (`\label{sec:not}`): $2$-Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$,
  distributional continuity equation `\eqref{eq:cteq}`, Assumption 3.1 (`\label{asmp:vec}`),
  classes $\mathcal{F}$ and $\mathcal{F}_d$, and Assumption 3.2 (`\label{asmp:neura}`).

## Formalization notes

* Note that prose in Section 2 writes $W : [0,T] \to \mathbb{R}^d$ while equation `\eqref{eq:node}`
  and the Section 3 definition of $\mathcal{F}_d$ use $W(t) \in \mathbb{R}^{d \times d}$ so that
  $W(t)x \in \mathbb{R}^d$; we use `Matrix (Fin d) (Fin d) ℝ`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal Matrix NNReal

namespace Papers.arxiv_2205_09241

/-! ### Activation functions and neural ODE vector fields -/

/-- Coordinatewise application $\Sigma(x) = (\sigma(x_1), \dots, \sigma(x_d))^T$ of a scalar
activation function $\sigma : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}^d$. -/
noncomputable abbrev coordMap {d : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.coordMap σ x

theorem coordMap_apply {d : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (coordMap σ x).ofLp i = σ (x.ofLp i) :=
  Optimization.coordMap_apply σ x i

/-- Coordinatewise application of a `K`-Lipschitz scalar activation function is `K`-Lipschitz on
$\mathbb{R}^d$. -/
theorem lipschitzWith_coordMap {d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    LipschitzWith K (coordMap σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  Optimization.lipschitzWith_coordMap hσ

/-- A scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$ is *sigmoidal* if its range
lies in $[0, 1]$ and $\lim_{x \to -\infty} \sigma(x) = 0$, $\lim_{x \to +\infty} \sigma(x) = 1$. -/
abbrev IsSigmoidal (σ : ℝ → ℝ) : Prop :=
  Optimization.IsUnitSigmoidal σ

/-- The standard logistic sigmoidal activation function $\sigma(x) = (1 + e^{-x})^{-1}$. -/
noncomputable abbrev logisticActivation (x : ℝ) : ℝ :=
  Real.sigmoid x

theorem logisticActivation_def (x : ℝ) :
    logisticActivation x = 1 / (1 + Real.exp (-x)) :=
  (Real.sigmoid_def x).trans (one_div _).symm

/-- The logistic activation function is sigmoidal. -/
theorem isSigmoidal_logisticActivation : IsSigmoidal logisticActivation :=
  Optimization.isUnitSigmoidal_sigmoid

/-- The logistic activation function is `1`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_logisticActivation : LipschitzWith 1 logisticActivation :=
  Optimization.lipschitzWith_one_sigmoid

/-- The Rectified Linear Unit (ReLU) activation function $\sigma(x) = \max(x, 0)$. -/
abbrev reluActivation (x : ℝ) : ℝ :=
  SpecialActivation.reluFn x

theorem reluActivation_def (x : ℝ) : reluActivation x = max x 0 :=
  SpecialActivation.reluFn_def x

/-- The ReLU activation function is `1`-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 reluActivation :=
  SpecialActivation.lipschitzWith_one_reluFn

/-- Action of a real $d \times d$ matrix on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev mulVecEuclidean {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin M x

theorem mulVecEuclidean_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mulVecEuclidean M x).ofLp i = (M *ᵥ x.ofLp) i :=
  rfl

/-- Operator norm bound for `mulVecEuclidean M` via the Frobenius bound `d * ∑ i, ∑ j, |M i j|`. -/
theorem norm_mulVecEuclidean_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖mulVecEuclidean M x‖ ≤ (d : ℝ) * (∑ i, ∑ j, |M i j|) * ‖x‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (mulVecEuclidean M x) 0, norm_zero]
    positivity
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc ‖mulVecEuclidean M x‖
        ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ := Optimization.norm_toEuclideanLin_le_sum_abs M x
      _ ≤ (d : ℝ) * ((∑ i, ∑ j, |M i j|) * ‖x‖) :=
          le_mul_of_one_le_left (by positivity) hd1
      _ = (d : ℝ) * (∑ i, ∑ j, |M i j|) * ‖x‖ := by ring

/-- Linearity of `mulVecEuclidean M`. -/
theorem mulVecEuclidean_sub {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    mulVecEuclidean M (x - y) = mulVecEuclidean M x - mulVecEuclidean M y :=
  map_sub (Matrix.toEuclideanLin M) x y

/-- The controlled neural ODE vector field $x \mapsto A \Sigma(W x + \theta)$. -/
noncomputable abbrev neuralODEField {d : ℕ} (σ : ℝ → ℝ)
    (A W : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.neuralODEField σ A W θ x

theorem neuralODEField_def {d : ℕ} (σ : ℝ → ℝ)
    (A W : Matrix (Fin d) (Fin d) ℝ) (θ x : EuclideanSpace ℝ (Fin d)) :
    neuralODEField σ A W θ x = mulVecEuclidean A (coordMap σ (mulVecEuclidean W x + θ)) :=
  Optimization.neuralODEField_def σ A W θ x

/-- For a Lipschitz activation $\sigma$, `neuralODEField σ A W θ` is globally Lipschitz. -/
theorem lipschitzWith_neuralODEField {d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (A W : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∃ L : ℝ≥0, LipschitzWith L (neuralODEField σ A W θ) :=
  Optimization.exists_lipschitzWith_neuralODEField hσ A W θ

/-! ### Piecewise constant controls on `[0, T]` -/

/-- A time-dependent function `u : ℝ → α` is *piecewise constant on `[0, T]`* if there is a
strictly increasing partition `0 = t₀ < t₁ < ... < t_M = T` (`M ≥ 1`) such that `u` is constant on
each half-open interval `[t_k, t_{k+1})` (and `[t_{M-1}, T]` on the last piece). -/
abbrev IsPiecewiseConstantOn {α : Type*} (u : ℝ → α) (T : ℝ) : Prop :=
  Optimization.IsPiecewiseConstantOn u T

/-- Piecewise constant neural ODE weight inputs $(A(\cdot), W(\cdot), \theta(\cdot))$
on $[0, T]$. -/
abbrev PiecewiseConstantControls (d : ℕ) (T : ℝ) :=
  Optimization.PiecewiseConstantControls (Fin d) (Fin d) T

/-- The time-dependent vector field induced by neural ODE controls `(A, W, θ)`
and activation `σ`. -/
noncomputable abbrev controlVectorField {d : ℕ} (σ : ℝ → ℝ)
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.controlVectorField σ A W θ t x

theorem controlVectorField_apply {d : ℕ} (σ : ℝ → ℝ)
    (A W : ℝ → Matrix (Fin d) (Fin d) ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    controlVectorField σ A W θ t x = neuralODEField σ (A t) (W t) (θ t) x :=
  rfl

/-! ### Vector field and neural network assumptions (Section 3) -/

/-- **Assumption 3.1 (`\label{asmp:vec}`):** $V : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}^d$ is
measurable in time for every $x \in \mathbb{R}^d$ and uniformly Lipschitz in space on $[0, T]$. -/
def IsCaratheodoryUniformLip {d : ℕ}
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin d), Measurable fun t ↦ V t x) ∧
    ∃ K : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (V t)

/-- A time-dependent vector field `V` is *uniformly bounded on `[0, T]`* if there exists `C ≥ 0`
such that `‖V t x‖ ≤ C` for all `(t, x) ∈ [0, T] × ℝ^d`. -/
def IsUniformlyBoundedOn {d : ℕ}
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖V t x‖ ≤ C

/-- The set $\mathcal{F}$ of single-hidden-layer scalar neural networks
$x \mapsto \sum_{i=1}^m \alpha_i \sigma(\langle w_i, x \rangle + \theta_i)$ on $\mathbb{R}^d$. -/
def singleLayerScalarSet (σ : ℝ → ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : Fin m → ℝ),
    g = fun x ↦ ∑ i : Fin m, α i * σ (inner ℝ (w i) x + θ i)}

/-- The set $\mathcal{F}_d$ of finite superpositions
$x \mapsto \sum_{i=1}^m A_i \Sigma(W_i x + \theta_i)$ on $\mathbb{R}^d$. -/
def singleLayerVectorSet (σ : ℝ → ℝ) (d : ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  {g | ∃ (m : ℕ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (θ : Fin m → EuclideanSpace ℝ (Fin d)),
    g = fun x ↦ ∑ i : Fin m, neuralODEField σ (A i) (W i) (θ i) x}

/-- **Assumption 3.2 (`\label{asmp:neura}`):** the activation function $\sigma : \mathbb{R} \to
\mathbb{R}$ is globally Lipschitz and the single-hidden-layer superposition class $\mathcal{F}$ is
dense in $C(\mathbb{R}^d; \mathbb{R})$ in the topology of uniform convergence on compact sets. -/
def IsAdmissibleActivation (σ : ℝ → ℝ) (d : ℕ) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K σ) ∧
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))), IsCompact Ω →
        ∀ δ : ℝ, 0 < δ → ∃ g ∈ singleLayerScalarSet σ d, ∀ x ∈ Ω, |f x - g x| < δ

/-- Rank-one embedding of a scalar single-layer unit
$\alpha \sigma(\langle w, x \rangle + \theta)$ along coordinate $k \in \mathrm{Fin}\,d$ as a
vector-valued neural ODE term $A \Sigma(W x + \theta')$. -/
private noncomputable def rankOneUnit {d : ℕ} (k : Fin d) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) :=
  (Matrix.of (fun i j ↦ if i = k ∧ j = k then α else 0),
   Matrix.of (fun i j ↦ if i = k then w.ofLp j else 0),
   WithLp.toLp 2 (fun i ↦ if i = k then θ else 0))

private theorem rankOneUnit_apply {d : ℕ} (σ : ℝ → ℝ) (k : Fin d) (α : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    neuralODEField σ (rankOneUnit k α w θ).1 (rankOneUnit k α w θ).2.1
        (rankOneUnit k α w θ).2.2 x =
      (α * σ (inner ℝ w x + θ)) • WithLp.toLp 2 (Pi.single k (1 : ℝ)) := by
  ext i
  simp only [neuralODEField_def, mulVecEuclidean_apply, coordMap_apply, rankOneUnit,
    Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    have hsum1 : ∑ j : Fin d, (if i = i ∧ j = i then α else 0) *
        σ ((∑ l : Fin d, (if j = i then w.ofLp l else 0) * x.ofLp l) +
          if j = i then θ else 0) =
        α * σ ((∑ l : Fin d, w.ofLp l * x.ofLp l) + θ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hinner : inner ℝ w x = ∑ l : Fin d, w.ofLp l * x.ofLp l := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_comm]
    rw [hsum1, hinner]
    simp
  · have hsum0 : ∑ j : Fin d, (if i = k ∧ j = k then α else 0) *
        σ ((∑ l : Fin d, (if j = k then w.ofLp l else 0) * x.ofLp l) +
          if j = k then θ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hik]
    rw [hsum0]
    simp [hik]

/-- Under Assumption 3.2, the vector-valued superposition class $\mathcal{F}_d$ is dense in
$C(\mathbb{R}^d; \mathbb{R}^d)$ with respect to uniform convergence on compact sets (Section 3,
equation for $\mathcal{F}_d$). -/
theorem exists_mem_singleLayerVectorSet_norm_lt {d : ℕ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hf : Continuous f)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsCompact Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ singleLayerVectorSet σ d, ∀ x ∈ Ω, ‖f x - g x‖ < δ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ 0, ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩, fun x _ ↦ ?_⟩
    · ext x i
      exact i.elim0
    · have h0 : f x = 0 := by ext i; exact i.elim0
      simpa [h0] using hδ
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hcoord (k : Fin d) :
        ∃ (m : ℕ) (α : Fin m → ℝ) (w : Fin m → EuclideanSpace ℝ (Fin d)) (θ : Fin m → ℝ),
          ∀ x ∈ Ω, |(f x).ofLp k - ∑ i : Fin m, α i * σ (inner ℝ (w i) x + θ i)| <
            δ / (d : ℝ) := by
      have hfk : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (f x).ofLp k :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp hf
      obtain ⟨gk, ⟨m, α, w, θ, rfl⟩, hgk⟩ :=
        hσ.2 _ hfk Ω hΩ (δ / (d : ℝ)) (by positivity)
      exact ⟨m, α, w, θ, hgk⟩
    choose m α w θ happrox using hcoord
    let idx := Σ k : Fin d, Fin (m k)
    let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
    let term (q : idx) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
      neuralODEField σ (rankOneUnit q.1 (α q.1 q.2) (w q.1 q.2) (θ q.1 q.2)).1
        (rankOneUnit q.1 (α q.1 q.2) (w q.1 q.2) (θ q.1 q.2)).2.1
        (rankOneUnit q.1 (α q.1 q.2) (w q.1 q.2) (θ q.1 q.2)).2.2 x
    refine ⟨fun x ↦ ∑ p : Fin (Fintype.card idx), term (e p) x,
      ⟨Fintype.card idx, _, _, _, rfl⟩, fun x hx ↦ ?_⟩
    have hrewrite :
        (∑ p : Fin (Fintype.card idx), term (e p) x) =
        WithLp.toLp 2 (fun k : Fin d ↦
          ∑ i : Fin (m k), α k i * σ (inner ℝ (w k i) x + θ k i)) := by
      rw [Equiv.sum_comp e (fun q ↦ term q x)]
      simp_rw [term, rankOneUnit_apply]
      rw [Fintype.sum_sigma]
      have hlin : ∀ (S : Finset (Fin d)) (g : Fin d → Fin d → ℝ),
          (∑ k ∈ S, WithLp.toLp 2 (g k)) = WithLp.toLp 2 (∑ k ∈ S, g k) := by
        intro S g
        induction S using Finset.induction_on with
        | empty => rfl
        | @insert a S' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          rfl
      have hlin_inner (k : Fin d) :
          (∑ i : Fin (m k),
            (α k i * σ (inner ℝ (w k i) x + θ k i)) • WithLp.toLp 2 (Pi.single k (1 : ℝ))) =
          WithLp.toLp 2 (∑ i : Fin (m k),
            (α k i * σ (inner ℝ (w k i) x + θ k i)) • Pi.single k (1 : ℝ)) := by
        induction (Finset.univ : Finset (Fin (m k))) using Finset.induction_on with
        | empty => rfl
        | @insert a S' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          rfl
      simp_rw [hlin_inner]
      rw [hlin]
      congr 1
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        exact Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    dsimp only
    rw [hrewrite, EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin d, ‖(f x - WithLp.toLp 2 (fun j : Fin d ↦
          ∑ i : Fin (m j), α j i * σ (inner ℝ (w j i) x + θ j i))).ofLp k‖ ^ 2 < δ ^ 2 := by
      calc ∑ k : Fin d, ‖(f x - WithLp.toLp 2 (fun j : Fin d ↦
              ∑ i : Fin (m j), α j i * σ (inner ℝ (w j i) x + θ j i))).ofLp k‖ ^ 2
          < ∑ _k : Fin d, (δ / (d : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            have hk := happrox k x hx
            nlinarith [abs_nonneg ((f x).ofLp k -
              ∑ i : Fin (m k), α k i * σ (inner ℝ (w k i) x + θ k i)),
              show 0 ≤ δ / (d : ℝ) by positivity]
        _ = (d : ℝ) * (δ / (d : ℝ)) ^ 2 := by simp
        _ ≤ δ ^ 2 := by
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
            have hdpos : (0 : ℝ) < d := by positivity
            have h1 : (d : ℝ) * (δ / (d : ℝ)) ^ 2 = δ ^ 2 / (d : ℝ) := by field_simp
            rw [h1, div_le_iff₀ hdpos]
            nlinarith [sq_nonneg δ]
    calc Real.sqrt (∑ k : Fin d, ‖(f x - WithLp.toLp 2 (fun j : Fin d ↦
            ∑ i : Fin (m j), α j i * σ (inner ℝ (w j i) x + θ j i))).ofLp k‖ ^ 2)
        < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
      _ = δ := Real.sqrt_sq hδ.le

/-! ### Weak solutions of the continuity equation in `W₂` -/

/-- A Carathéodory vector field satisfying `IsCaratheodoryUniformLip V T` is jointly measurable
on `ℝ × ℝ^d` when clamped to `[0, T]`. -/
theorem measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) :
    Measurable (uncurry fun t x ↦ if t ∈ Icc (0 : ℝ) T then V t x else 0) := by
  obtain ⟨K, hK⟩ := hV.2
  let u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun x t ↦ if t ∈ Icc (0 : ℝ) T then V t x else 0
  have hu_meas : Measurable (uncurry u) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun t ↦ ?_) (fun x ↦ ?_)
    · by_cases ht : t ∈ Icc (0 : ℝ) T
      · simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        exact (hK t ht).continuous
      · simp only [u, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
        exact continuous_const
    · exact (hV.1 x).ite measurableSet_Icc measurable_const
  exact hu_meas.comp measurable_swap

/-- A probability measure in $\mathcal{P}_2(\mathbb{R}^d)$ has *compact support* if its
topological support `Measure.support` is compact (equivalently bounded, since $\mathbb{R}^d$ is
finite-dimensional). -/
def HasCompactSupportMeasure {d : ℕ}
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact (((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d))).support)

/-- A curve $\mu : \mathbb{R} \to \mathcal{P}_2(\mathbb{R}^d)$ is a *weak solution* of the
continuity equation $\partial_t \mu_t + \nabla \cdot (V_t \mu_t) = 0$ on $[0, T]$ with initial
datum $\mu_0$ if $\mu$ is $W_2$-continuous on $[0, T]$, solves `TauCeti.IsContinuityEquation` on
$(0, T)$ (for $V$ restricted to $[0, T]$), and satisfies $\mu(0) = \mu_0$. -/
def IsWeakContinuitySolution {d : ℕ}
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContinuousOn μ (Icc (0 : ℝ) T) ∧
    TauCeti.IsContinuityEquation
      (fun t ↦ ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (fun t x ↦ if t ∈ Icc (0 : ℝ) T then V t x else 0) 0 T ∧
    μ 0 = μ₀

/-- Every weak solution in the sense of `IsWeakContinuitySolution` satisfies the initial-value
distributional identity (Section 3, equation `\eqref{eq:cteq}`): for every smooth compactly
supported $\phi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ vanishing near $t = T$,
$\int_0^T \int_{\mathbb{R}^d} (\partial_t \phi(t,x) + \langle \nabla_x \phi(t,x), V_t(x) \rangle)
\,d\mu_t(x)\,dt = -\int_{\mathbb{R}^d} \phi(0,x)\,d\mu_0(x)$. -/
theorem IsWeakContinuitySolution.integral_fderiv_eq_neg_initial {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφT : ∀ x, φ (T, x) = 0) :
    ∫ t in (0 : ℝ)..T, ∫ x, fderiv ℝ φ (t, x) (1, V t x) ∂
        ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) =
      -∫ x, φ (0, x) ∂
        ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  let ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))).toFiniteMeasure
  have hcont1 : Continuous (ProbabilityMeasure.toFiniteMeasure
      (Ω := EuclideanSpace ℝ (Fin d))) :=
    continuous_induced_dom (f := ProbabilityMeasure.toFiniteMeasure)
  have hν_cont : ContinuousOn ν (Icc 0 T) :=
    (hcont1.comp TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn hμ.1
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨M', hM'⟩ :=
    (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hφc.fderiv ℝ)
  have hsrc : MeasureTheory.IsContinuityEquationWithSource
      (fun t ↦ (ν t : Measure (EuclideanSpace ℝ (Fin d))))
      (fun t x ↦ if t ∈ Icc (0 : ℝ) T then V t x else 0) 0 0 T :=
    MeasureTheory.isContinuityEquationWithSource_zero_iff.2 hμ.2.1
  have hbd := hsrc.intervalIntegral_integral_fderiv_eq_sub hν_cont (hφ.of_le (by simp))
    hM hM' (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  simp only [Pi.zero_apply, integral_zero_measure, intervalIntegral.integral_zero, add_zero,
    ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    hφT, integral_zero, zero_sub, hμ.2.2] at hbd
  rw [← hbd]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  simp only [ht, ↓reduceIte]

end Papers.arxiv_2205_09241
