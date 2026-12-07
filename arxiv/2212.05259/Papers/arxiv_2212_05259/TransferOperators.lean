module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, S. P. Nandanoori,
   D. A. Barajas-Solano, "Online Real-time Learning of Dynamical Systems from Noisy Streaming
   Data: A Koopman Operator Approach", arXiv:2212.05259 (v2), https://arxiv.org/abs/2212.05259.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Transfer Operators for Discrete-Time Dynamical Systems

This module formalizes the transfer-operator foundations for discrete-time dynamical systems on
measurable and compact Euclidean state spaces:

1. **Discrete-time trajectories and $C^1$ Euclidean state-space restrictions**:
   `Dynamics.discreteTrajectory` for $x_{t+1} = T(x_t)$, semigroup iteration laws, forward
   invariance on subsets, and continuity and Borel measurability of restricted $C^1$ self-maps on
   subsets of `EuclideanSpace ℝ (Fin N)`.
2. **Perron–Frobenius operator on bounded complex measures and nonnegative measures**:
   `Dynamics.perronFrobeniusComplex` as a $\mathbb{C}$-linear endomorphism on
   `MeasureTheory.ComplexMeasure X` (with automatic bounded total variation via
   `MeasureTheory.VectorMeasure.HasBoundedVariation`), the one-step Dirac transition function
   `Dynamics.diracTransition`, the vector-measure integral identity
   $(\mathbb{P}\mu)(A) = \int_X \delta_{T(x)}(A)\,d\mu(x) = \mu(T^{-1}(A))$, and compatibility with
   `Dynamics.perronFrobeniusMeasure` on nonnegative Borel measures.
3. **Invariant probability measures and Krylov–Bogoliubov existence on compact state spaces**:
   `Dynamics.IsInvariantProbabilityMeasure`, equivalence with `MeasureTheory.MeasurePreserving`,
   fixed-point embedding into `MeasureTheory.ComplexMeasure X`, and existence of regular invariant
   Borel probability measures on compact Hausdorff state spaces and forward-invariant nonempty
   compact subsets of $\mathbb{R}^N$ under $C^1$ dynamics.
4. **Koopman operator, invariant observable subspaces, and Perron–Frobenius / Koopman duality**:
   `Dynamics.IsKoopmanInvariantSubspace`, the restricted linear Koopman operator
   `Dynamics.koopmanRestrictLinearMap` built directly over
   `Dynamics.Semigroup.discreteKoopmanOp` and `Dynamics.Semigroup.discreteKoopmanLinearMap`,
   iteration along `Dynamics.discreteTrajectory`, integral duality against both nonnegative and
   complex measures, and $L^2$ norm preservation under invariant probability measures.
5. **Multidimensional nonlinear smooth Euclidean witness**:
   `Dynamics.cubicRadialContraction` on `EuclideanSpace ℝ (Fin 2)` preserving the compact closed
   unit ball, demonstrating joint non-vacuity of all hypotheses, nonlinearity, invariant-measure
   existence, and nontrivial Koopman action lifting degree-$2$ observables to degree-$6$.

## Main declarations

- `discreteTrajectory`, `discreteTrajectory_succ`, `discreteTrajectory_add`,
  `continuous_restrict_of_contDiffOn`, `measurable_restrict_of_contDiffOn`.
- `perronFrobeniusComplex`, `hasBoundedVariation_complexMeasure`,
  `hasBoundedVariation_perronFrobeniusComplex`, `variation_perronFrobeniusComplex_univ_le`,
  `diracTransition`, `integral_diracTransition_complexMeasure`,
  `perronFrobeniusComplex_apply_eq_integral_diracTransition`, `perronFrobeniusMeasure`,
  `integrable_diracTransition_measure`, `integral_diracTransition_measure`,
  `perronFrobeniusComplex_toComplexMeasure`.
- `IsInvariantProbabilityMeasure`, `isInvariantProbabilityMeasure_iff_measurePreserving`,
  `IsInvariantProbabilityMeasure.perronFrobeniusComplex_toComplexMeasure_eq`,
  `exists_isInvariantProbabilityMeasure_of_compactSpace`,
  `exists_isInvariantProbabilityMeasure_of_contDiffOn_compact`,
  `exists_ambient_isInvariantProbabilityMeasure_of_contDiffOn_compact`.
- `IsKoopmanInvariantSubspace`, `koopmanRestrictLinearMap`,
  `koopmanRestrictLinearMap_pow_apply`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusMeasure`,
  `integral_discreteKoopmanOp_of_isInvariantProbabilityMeasure`,
  `eLpNorm_discreteKoopmanOp_of_isInvariantProbabilityMeasure`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusComplex`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusComplex_of_bound`.
- `cubicRadialContraction`, `contDiff_cubicRadialContraction`,
  `mapsTo_cubicRadialContraction_unitClosedBall`,
  `not_exists_linearMap_eq_cubicRadialContraction`,
  `exists_isInvariantProbabilityMeasure_cubicRadialContraction`,
  `exists_discreteKoopmanOp_cubicRadialContraction_ne`.

## Source correspondence

Formalizes Section 2 (`\label{sec_transfer_operator}`, lines 210–244) of S. Sinha,
S. P. Nandanoori, and D. A. Barajas-Solano, *"Online Real-time Learning of Dynamical Systems from
Noisy Streaming Data: A Koopman Operator Approach"*, `arXiv:2212.05259v2` inside
`namespace Papers.arxiv_2212_05259`:

- Equation (1) (`\label{system}`, lines 212–216, modeling the self-map $T : X \subset \mathbb{R}^N
  \to X$, written $Z$ in line 216, via `ContDiffOn ℝ 1 T S` and forward invariance
  `Set.MapsTo T S S`): `discreteTrajectory`, `discreteTrajectory_zero`,
  `discreteTrajectory_succ`, `discreteTrajectory_add`, `mem_of_discreteTrajectory`,
  `coe_discreteTrajectory_restrict`, `continuous_restrict_of_contDiffOn`,
  `measurable_restrict_of_contDiffOn`.
- Definition 1 (Perron–Frobenius operator on $\mathcal{M}(X)$, lines 217–221 and 242):
  `perronFrobeniusComplex`, `hasBoundedVariation_complexMeasure`,
  `hasBoundedVariation_perronFrobeniusComplex`, `perronFrobeniusComplex_apply`,
  `perronFrobeniusComplex_id`, `perronFrobeniusComplex_comp`, `diracTransition`,
  `integral_diracTransition_complexMeasure`,
  `integral_diracTransition_complexMeasure_eq_preimage`,
  `perronFrobeniusComplex_apply_eq_integral_diracTransition`, `perronFrobeniusMeasure`,
  `perronFrobeniusMeasure_apply`, `integrable_diracTransition_measure`,
  `integral_diracTransition_measure`, `perronFrobeniusComplex_toComplexMeasure`.
- Definition 2 & compact state-space invariant measure existence (lines 223–230):
  `IsInvariantProbabilityMeasure`, `isInvariantProbabilityMeasure_iff_measurePreserving`,
  `IsInvariantProbabilityMeasure.perronFrobeniusComplex_toComplexMeasure_eq`,
  `IsInvariantProbabilityMeasure.toComplexMeasure_univ`,
  `exists_isInvariantProbabilityMeasure_of_compactSpace`,
  `exists_complexMeasure_fixedPoint_of_compactSpace`,
  `exists_isInvariantProbabilityMeasure_of_contDiffOn_compact`,
  `exists_ambient_isInvariantProbabilityMeasure_of_contDiffOn_compact`.
- Definition 3, Figure 1, & linearity / infinite-dimensional lift
  remarks (lines 231–244): `IsKoopmanInvariantSubspace`, `isKoopmanInvariantSubspace_top`,
  `koopmanRestrictLinearMap`, `koopmanRestrictLinearMap_pow_apply`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusMeasure`,
  `integral_discreteKoopmanOp_of_isInvariantProbabilityMeasure`,
  `eLpNorm_discreteKoopmanOp_of_isInvariantProbabilityMeasure`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusComplex`,
  `integral_discreteKoopmanOp_eq_perronFrobeniusComplex_of_bound`,
  `cubicRadialContraction`, `discreteKoopmanOp_cubicRadialContraction_norm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05259

open Dynamics MeasureTheory Set
open scoped ENNReal

/-! ### 1. Discrete-time dynamical trajectories and $C^1$ Euclidean restrictions -/

section DiscreteTrajectory

variable {X : Type*}

/-- Orbit trajectory $t \mapsto T^{[t]}(x_0)$ of a discrete-time dynamical system $T : X \to X$
starting from initial state $x_0 \in X$. -/
def discreteTrajectory (T : X → X) (x₀ : X) (t : ℕ) : X :=
  T^[t] x₀

lemma discreteTrajectory_def (T : X → X) (x₀ : X) (t : ℕ) :
    discreteTrajectory T x₀ t = T^[t] x₀ := by
  rfl

@[simp, grind =]
lemma discreteTrajectory_zero (T : X → X) (x₀ : X) :
    discreteTrajectory T x₀ 0 = x₀ := by
  rfl

/-- Single-step evaluation $x_1 = T(x_0)$ of a discrete-time dynamical trajectory. -/
lemma discreteTrajectory_one (T : X → X) (x₀ : X) :
    discreteTrajectory T x₀ 1 = T x₀ := by
  rfl

/-- One-step recurrence $x_{t+1} = T(x_t)$ for a discrete-time dynamical trajectory. -/
@[simp, grind =]
theorem discreteTrajectory_succ (T : X → X) (x₀ : X) (t : ℕ) :
    discreteTrajectory T x₀ (t + 1) = T (discreteTrajectory T x₀ t) := by
  exact Function.iterate_succ_apply' T t x₀

/-- Initial-step shift $x_{t+1}(x_0) = x_t(T(x_0))$ along a discrete-time trajectory. -/
theorem discreteTrajectory_succ_initial (T : X → X) (x₀ : X) (t : ℕ) :
    discreteTrajectory T x₀ (t + 1) = discreteTrajectory T (T x₀) t := by
  exact Function.iterate_succ_apply T t x₀

/-- Additive semigroup cocycle law $x_{t + s}(x_0) = x_s(x_t(x_0))$ for discrete-time
trajectories. -/
theorem discreteTrajectory_add (T : X → X) (x₀ : X) (t s : ℕ) :
    discreteTrajectory T x₀ (t + s) = discreteTrajectory T (discreteTrajectory T x₀ t) s := by
  rw [discreteTrajectory_def, discreteTrajectory_def, discreteTrajectory_def, add_comm,
    Function.iterate_add_apply]

@[simp]
lemma discreteTrajectory_id (x₀ : X) (t : ℕ) :
    discreteTrajectory id x₀ t = x₀ := by
  simp [discreteTrajectory_def]

/-- Any forward-invariant subset $S \subseteq X$ under $T$ contains the entire forward trajectory
starting from any $x_0 \in S$. -/
theorem mem_of_discreteTrajectory {T : X → X} {S : Set X} (hMaps : MapsTo T S S) {x₀ : X}
    (hx₀ : x₀ ∈ S) (t : ℕ) : discreteTrajectory T x₀ t ∈ S := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    rw [discreteTrajectory_succ]
    exact hMaps ih

end DiscreteTrajectory

/-- Coercing the trajectory of the restricted map `hMaps.restrict T S S : S → S` back to the
ambient space recovers the ambient trajectory. -/
@[simp]
theorem coe_discreteTrajectory_restrict {X : Type*} {T : X → X} {S : Set X}
    (hMaps : MapsTo T S S) (x₀ : S) (t : ℕ) :
    ((discreteTrajectory (hMaps.restrict T S S) x₀ t : S) : X) =
      discreteTrajectory T (x₀ : X) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [discreteTrajectory_succ, discreteTrajectory_succ, ← ih]
    rfl

section ContDiffEuclidean

/-- If $T : \mathbb{R}^N \to \mathbb{R}^N$ is of class $C^1$ on a forward-invariant subset
$S \subseteq \mathbb{R}^N$, then its state-space restriction $S \to S$ is continuous. -/
theorem continuous_restrict_of_contDiffOn {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hT : ContDiffOn ℝ 1 T S) (hMaps : MapsTo T S S) :
    Continuous (hMaps.restrict T S S) :=
  hT.continuousOn.mapsToRestrict hMaps

/-- If $T : \mathbb{R}^N \to \mathbb{R}^N$ is of class $C^1$ on a forward-invariant subset
$S \subseteq \mathbb{R}^N$, then its state-space restriction $S \to S$ is Borel measurable. -/
theorem measurable_restrict_of_contDiffOn {N : ℕ} {S : Set (EuclideanSpace ℝ (Fin N))}
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hT : ContDiffOn ℝ 1 T S) (hMaps : MapsTo T S S) :
    Measurable (hMaps.restrict T S S) :=
  (continuous_restrict_of_contDiffOn hT hMaps).measurable

end ContDiffEuclidean

/-! ### 2. Perron–Frobenius operator and Dirac transition integral representation -/

section PerronFrobenius

variable {X : Type*} [MeasurableSpace X]

/-- The **Perron–Frobenius operator** $\mathbb{P}_T : \mathcal{M}(X) \to \mathcal{M}(X)$ on bounded
complex-valued Borel measures, defined as the $\mathbb{C}$-linear pushforward map
$\mu \mapsto \mu \circ T^{-1}$. -/
noncomputable def perronFrobeniusComplex (T : X → X) :
    ComplexMeasure X →ₗ[ℂ] ComplexMeasure X :=
  VectorMeasure.mapₗ T

theorem perronFrobeniusComplex_def (T : X → X) (μ : ComplexMeasure X) :
    perronFrobeniusComplex T μ = μ.map T := by
  rfl

/-- Every complex measure $\mu \in \mathcal{M}(X)$ automatically has finite total variation on
$X$. -/
theorem hasBoundedVariation_complexMeasure (μ : ComplexMeasure X) :
    VectorMeasure.HasBoundedVariation μ :=
  inferInstance

/-- For any map $T : X \to X$ and $\mu \in \mathcal{M}(X)$, the Perron–Frobenius image
$\mathbb{P}_T \mu$ has bounded total variation. -/
theorem hasBoundedVariation_perronFrobeniusComplex (T : X → X) (μ : ComplexMeasure X) :
    VectorMeasure.HasBoundedVariation (perronFrobeniusComplex T μ) :=
  inferInstance

/-- Total-variation contraction $|\mathbb{P}_T \mu|(X) \le |\mu|(X)$ for the Perron–Frobenius
operator on complex measures. -/
theorem variation_perronFrobeniusComplex_univ_le (T : X → X) (μ : ComplexMeasure X) :
    (perronFrobeniusComplex T μ).variation univ ≤ μ.variation univ := by
  rw [perronFrobeniusComplex_def]
  by_cases hT : Measurable T
  · calc
      (μ.map T).variation univ ≤ (μ.variation.map T) univ := VectorMeasure.variation_map_le univ
      _ = μ.variation univ := by
        rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ]
  · simp [VectorMeasure.map_not_measurable μ hT]

/-- Evaluation of the complex Perron–Frobenius operator on a measurable set:
$(\mathbb{P}_T \mu)(A) = \mu(T^{-1}(A))$. -/
theorem perronFrobeniusComplex_apply {T : X → X} (hT : Measurable T) (μ : ComplexMeasure X)
    {A : Set X} (hA : MeasurableSet A) :
    perronFrobeniusComplex T μ A = μ (T ⁻¹' A) := by
  exact VectorMeasure.map_apply μ hT hA

/-- The Perron–Frobenius operator of the identity map is the identity $\mathbb{C}$-linear
operator. -/
@[simp, grind =]
theorem perronFrobeniusComplex_id :
    perronFrobeniusComplex (id : X → X) = LinearMap.id := by
  refine LinearMap.ext fun μ ↦ ?_
  rw [perronFrobeniusComplex_def, LinearMap.id_apply, VectorMeasure.map_id]

/-- Covariant functoriality $\mathbb{P}_{S \circ T} = \mathbb{P}_S \circ \mathbb{P}_T$ of the
complex Perron–Frobenius operator for measurable maps $S, T : X \to X$. -/
theorem perronFrobeniusComplex_comp {S T : X → X} (hS : Measurable S) (hT : Measurable T) :
    perronFrobeniusComplex (S ∘ T) =
      perronFrobeniusComplex S ∘ₗ perronFrobeniusComplex T := by
  refine LinearMap.ext fun μ ↦ VectorMeasure.ext fun A hA ↦ ?_
  rw [LinearMap.comp_apply, perronFrobeniusComplex_apply (hS.comp hT) μ hA,
    perronFrobeniusComplex_apply hS _ hA, perronFrobeniusComplex_apply hT μ (hS hA), preimage_comp]

/-- Iterating the complex Perron–Frobenius operator $n$ times coincides with the Perron–Frobenius
operator of the $n$-fold iterate $T^{[n]}$. -/
theorem perronFrobeniusComplex_pow {T : X → X} (hT : Measurable T) (n : ℕ) :
    perronFrobeniusComplex T ^ n = perronFrobeniusComplex (T^[n]) := by
  induction n with
  | zero =>
    rw [pow_zero, Function.iterate_zero, perronFrobeniusComplex_id]
    rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ', perronFrobeniusComplex_comp hT (hT.iterate n), ih]
    rfl

/-- Evaluating $(\mathbb{P}_T^n \mu)(A)$ yields the $\mu$-measure of initial states whose time-$n$
trajectory lands in $A$. -/
theorem perronFrobeniusComplex_pow_apply {T : X → X} (hT : Measurable T) (n : ℕ)
    (μ : ComplexMeasure X) {A : Set X} (hA : MeasurableSet A) :
    (perronFrobeniusComplex T ^ n) μ A = μ {x | discreteTrajectory T x n ∈ A} := by
  rw [perronFrobeniusComplex_pow hT n, perronFrobeniusComplex_apply (hT.iterate n) μ hA]
  rfl

/-- Deterministic one-step Dirac transition function $\delta_{T(x)}(A) \in \{0, 1\} \subset
\mathbb{R}$, measuring the probability that $x$ reaches $A$ in one step under $T$. -/
noncomputable def diracTransition (T : X → X) (x : X) (A : Set X) : ℝ :=
  (Measure.dirac (T x)).real A

lemma diracTransition_def (T : X → X) (x : X) (A : Set X) :
    diracTransition T x A = (Measure.dirac (T x)).real A := by
  rfl

/-- For any measurable set $A$, $\delta_{T(x)}(A)$ equals the indicator of $T^{-1}(A)$ at $x$. -/
theorem diracTransition_eq_indicator_preimage (T : X → X) {A : Set X} (hA : MeasurableSet A)
    (x : X) :
    diracTransition T x A = (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [diracTransition_def, Measure.real, Measure.dirac_apply' (T x) hA]
  by_cases hx : T x ∈ A
  · have hx' : x ∈ T ⁻¹' A := hx
    rw [indicator_of_mem hx, indicator_of_mem hx', Pi.one_apply, ENNReal.toReal_one]
  · have hx' : x ∉ T ⁻¹' A := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx', ENNReal.toReal_zero]

@[simp]
lemma diracTransition_of_mem {T : X → X} {A : Set X} (hA : MeasurableSet A) {x : X}
    (hx : T x ∈ A) : diracTransition T x A = 1 := by
  rw [diracTransition_eq_indicator_preimage T hA x]
  exact indicator_of_mem hx (fun _ ↦ (1 : ℝ))

@[simp]
lemma diracTransition_of_notMem {T : X → X} {A : Set X} (hA : MeasurableSet A) {x : X}
    (hx : T x ∉ A) : diracTransition T x A = 0 := by
  rw [diracTransition_eq_indicator_preimage T hA x]
  exact indicator_of_notMem hx (fun _ ↦ (1 : ℝ))

/-- The one-step Dirac transition function evaluates to $1$ on the ambient space `Set.univ`. -/
lemma diracTransition_univ (T : X → X) (x : X) :
    diracTransition T x univ = 1 :=
  diracTransition_of_mem MeasurableSet.univ (mem_univ _)

/-- The one-step Dirac transition function evaluates to $0$ on the empty set. -/
lemma diracTransition_empty (T : X → X) (x : X) :
    diracTransition T x ∅ = 0 :=
  diracTransition_of_notMem MeasurableSet.empty (notMem_empty _)

/-- Integrating the Dirac transition kernel $\delta_{T(x)}(A)$ against a complex measure $\mu$
yields $\mu(T^{-1}(A))$. -/
theorem integral_diracTransition_complexMeasure_eq_preimage {T : X → X} (hT : Measurable T)
    (μ : ComplexMeasure X) {A : Set X} (hA : MeasurableSet A) :
    ∫ᵛ x, diracTransition T x A ∂•μ = μ (T ⁻¹' A) := by
  have hfun : (fun x ↦ diracTransition T x A) = (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    exact diracTransition_eq_indicator_preimage T hA x
  rw [hfun, VectorMeasure.integral_indicator_const (1 : ℝ) (hT hA),
    ContinuousLinearMap.lsmul_apply, one_smul]

/-- **Dirac transition integral representation on complex measures.** For measurable $T$ and
measurable $A$, $\int_X \delta_{T(x)}(A)\,d\mu(x) = (\mathbb{P}_T \mu)(A)$. -/
theorem integral_diracTransition_complexMeasure {T : X → X} (hT : Measurable T)
    (μ : ComplexMeasure X) {A : Set X} (hA : MeasurableSet A) :
    ∫ᵛ x, diracTransition T x A ∂•μ = perronFrobeniusComplex T μ A := by
  rw [integral_diracTransition_complexMeasure_eq_preimage hT μ hA,
    perronFrobeniusComplex_apply hT μ hA]

/-- Combined set-wise and integral formula
$(\mathbb{P}_T \mu)(A) = \int_X \delta_{T(x)}(A)\,d\mu(x)$ for the complex Perron–Frobenius
operator. -/
theorem perronFrobeniusComplex_apply_eq_integral_diracTransition {T : X → X} (hT : Measurable T)
    (μ : ComplexMeasure X) {A : Set X} (hA : MeasurableSet A) :
    perronFrobeniusComplex T μ A = ∫ᵛ x, diracTransition T x A ∂•μ :=
  (integral_diracTransition_complexMeasure hT μ hA).symm

/-- The **Perron–Frobenius operator** on nonnegative Borel measures $\mu : \mathrm{Measure}\;X$,
defined as the pushforward measure $\mu \circ T^{-1}$. -/
noncomputable def perronFrobeniusMeasure (T : X → X) (μ : Measure X) : Measure X :=
  μ.map T

lemma perronFrobeniusMeasure_def (T : X → X) (μ : Measure X) :
    perronFrobeniusMeasure T μ = μ.map T := by
  rfl

/-- Evaluation of the nonnegative Perron–Frobenius operator on a measurable set:
$(\mathbb{P}_T \mu)(A) = \mu(T^{-1}(A))$. -/
theorem perronFrobeniusMeasure_apply {T : X → X} (hT : Measurable T) (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) :
    perronFrobeniusMeasure T μ A = μ (T ⁻¹' A) := by
  exact Measure.map_apply hT hA

@[simp, grind =]
lemma perronFrobeniusMeasure_id (μ : Measure X) :
    perronFrobeniusMeasure id μ = μ := by
  exact Measure.map_id

/-- Covariant composition law $\mathbb{P}_{S \circ T}(\mu) = \mathbb{P}_S(\mathbb{P}_T \mu)$ on
nonnegative Borel measures. -/
theorem perronFrobeniusMeasure_comp {S T : X → X} (hS : Measurable S) (hT : Measurable T)
    (μ : Measure X) :
    perronFrobeniusMeasure (S ∘ T) μ = perronFrobeniusMeasure S (perronFrobeniusMeasure T μ) := by
  exact (Measure.map_map hS hT).symm

/-- Pushforward under `perronFrobeniusMeasure` preserves finiteness of a measure. -/
instance instIsFiniteMeasurePerronFrobeniusMeasure (T : X → X) (μ : Measure X)
    [IsFiniteMeasure μ] : IsFiniteMeasure (perronFrobeniusMeasure T μ) := by
  rw [perronFrobeniusMeasure_def]
  infer_instance

/-- For any finite Borel measure $\mu$, measurable map $T : X \to X$, and measurable set $A$, the
one-step Dirac transition function $x \mapsto \delta_{T(x)}(A)$ is $\mu$-integrable. -/
theorem integrable_diracTransition_measure {T : X → X} (hT : Measurable T) (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (fun x ↦ diracTransition T x A) μ := by
  have hfun : (fun x ↦ diracTransition T x A) = (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    exact diracTransition_eq_indicator_preimage T hA x
  rw [hfun, integrable_indicator_iff (hT hA)]
  exact integrableOn_const (measure_ne_top μ (T ⁻¹' A))

/-- **Dirac transition integral representation on finite nonnegative measures.** For a finite
measure $\mu$, measurable $T$, and measurable $A$, the function $x \mapsto \delta_{T(x)}(A)$ is
$\mu$-integrable and $\int_X \delta_{T(x)}(A)\,d\mu(x) = (\mathbb{P}_T \mu)_{\mathbb{R}}(A)$. -/
theorem integral_diracTransition_measure {T : X → X} (hT : Measurable T) (μ : Measure X)
    [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    Integrable (fun x ↦ diracTransition T x A) μ ∧
      ∫ x, diracTransition T x A ∂μ = (perronFrobeniusMeasure T μ).real A := by
  refine ⟨integrable_diracTransition_measure hT μ hA, ?_⟩
  have hfun : (fun x ↦ diracTransition T x A) = (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    exact diracTransition_eq_indicator_preimage T hA x
  rw [hfun, integral_indicator (hT hA), setIntegral_const, smul_eq_mul, mul_one,
    perronFrobeniusMeasure_def, map_measureReal_apply hT hA]

/-- **Compatibility of nonnegative and complex Perron–Frobenius operators.** Embedding a finite
nonnegative Borel measure $\mu$ into `ComplexMeasure X` via `μ.toSignedMeasure.toComplexMeasure 0`
intertwines `perronFrobeniusMeasure T` with `perronFrobeniusComplex T`. -/
theorem perronFrobeniusComplex_toComplexMeasure {T : X → X} (hT : Measurable T) (μ : Measure X)
    [IsFiniteMeasure μ] :
    perronFrobeniusComplex T (μ.toSignedMeasure.toComplexMeasure 0) =
      (perronFrobeniusMeasure T μ).toSignedMeasure.toComplexMeasure 0 := by
  refine VectorMeasure.ext fun A hA ↦ ?_
  rw [perronFrobeniusComplex_apply hT _ hA, SignedMeasure.toComplexMeasure_apply,
    SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable (hT hA),
    Measure.toSignedMeasure_apply_measurable hA, perronFrobeniusMeasure_def,
    map_measureReal_apply hT hA]
  rfl

end PerronFrobenius

/-! ### 3. Invariant probability measures and Krylov–Bogoliubov existence -/

section InvariantMeasures

/-- An **invariant measure** of $T : X \to X$ is a Borel probability measure $\bar{\mu}$ on $X$
that is a fixed point $\mathbb{P}_T \bar{\mu} = \bar{\mu}$ of the Perron–Frobenius operator. -/
def IsInvariantProbabilityMeasure {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : Measure X) : Prop :=
  perronFrobeniusMeasure T μ = μ ∧ IsProbabilityMeasure μ

lemma isInvariantProbabilityMeasure_def {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : Measure X) :
    IsInvariantProbabilityMeasure T μ =
      (perronFrobeniusMeasure T μ = μ ∧ IsProbabilityMeasure μ) := by
  rfl

@[simp, grind =]
lemma isInvariantProbabilityMeasure_iff {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} :
    IsInvariantProbabilityMeasure T μ ↔
      perronFrobeniusMeasure T μ = μ ∧ IsProbabilityMeasure μ := by
  rfl

section BasicInvariant

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

lemma IsInvariantProbabilityMeasure.perronFrobeniusMeasure_eq
    (hμ : IsInvariantProbabilityMeasure T μ) :
    perronFrobeniusMeasure T μ = μ := by
  exact hμ.1

lemma IsInvariantProbabilityMeasure.isProbabilityMeasure
    (hμ : IsInvariantProbabilityMeasure T μ) :
    IsProbabilityMeasure μ := by
  exact hμ.2

lemma IsInvariantProbabilityMeasure.isFiniteMeasure
    (hμ : IsInvariantProbabilityMeasure T μ) :
    IsFiniteMeasure μ := by
  have := hμ.isProbabilityMeasure
  infer_instance

/-- For a measurable map $T : X \to X$, `IsInvariantProbabilityMeasure T μ` is equivalent to
`MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ`. -/
theorem isInvariantProbabilityMeasure_iff_measurePreserving (hT : Measurable T) :
    IsInvariantProbabilityMeasure T μ ↔ MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ := by
  exact ⟨fun ⟨hmap, hprob⟩ ↦ ⟨⟨hT, hmap⟩, hprob⟩, fun ⟨hmp, hprob⟩ ↦ ⟨hmp.map_eq, hprob⟩⟩

/-- Every invariant probability measure for a measurable map $T$ makes $T$ measure-preserving. -/
theorem IsInvariantProbabilityMeasure.measurePreserving
    (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T) :
    MeasurePreserving T μ μ := by
  exact ⟨hT, hμ.1⟩

/-- Embedding an invariant probability measure $\mu$ into `ComplexMeasure X` produces a fixed
point of `perronFrobeniusComplex T`. -/
theorem IsInvariantProbabilityMeasure.perronFrobeniusComplex_toComplexMeasure_eq
    [IsFiniteMeasure μ] (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T) :
    perronFrobeniusComplex T (μ.toSignedMeasure.toComplexMeasure 0) =
      μ.toSignedMeasure.toComplexMeasure 0 := by
  rw [perronFrobeniusComplex_toComplexMeasure hT μ]
  exact congrArg (fun ν : SignedMeasure X ↦ ν.toComplexMeasure 0)
    (Measure.toSignedMeasure_congr hμ.perronFrobeniusMeasure_eq)

/-- The complex-measure embedding of an invariant probability measure has total mass $1$ on
`Set.univ`. -/
theorem IsInvariantProbabilityMeasure.toComplexMeasure_univ
    [IsFiniteMeasure μ] (hμ : IsInvariantProbabilityMeasure T μ) :
    (μ.toSignedMeasure.toComplexMeasure 0) univ = 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [SignedMeasure.toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, probReal_univ, zero_apply]
  rfl

end BasicInvariant

section CompactExistence

/-- **Krylov–Bogoliubov invariant measure existence.** Every continuous self-map $T : X \to X$ of a
nonempty compact Hausdorff Borel state space admits at least one regular invariant Borel
probability measure. -/
theorem exists_isInvariantProbabilityMeasure_of_compactSpace {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [Nonempty X] {T : X → X}
    (hT : Continuous T) :
    ∃ μ : Measure X, IsInvariantProbabilityMeasure T μ ∧ μ.Regular := by
  obtain ⟨μ, hmp, hreg, hprob⟩ := exists_measurePreserving_probabilityMeasure hT
  exact ⟨μ, ⟨hmp.map_eq, hprob⟩, hreg⟩

/-- Corollary of Krylov–Bogoliubov in $\mathcal{M}(X)$: every continuous self-map $T : X \to X$ on
a nonempty compact Hausdorff Borel space admits a complex measure $\nu$ of total mass $1$ satisfying
$\mathbb{P}_T \nu = \nu$. -/
theorem exists_complexMeasure_fixedPoint_of_compactSpace {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] [Nonempty X] {T : X → X}
    (hT : Continuous T) :
    ∃ ν : ComplexMeasure X, perronFrobeniusComplex T ν = ν ∧ ν univ = 1 := by
  obtain ⟨μ, hμ, _⟩ := exists_isInvariantProbabilityMeasure_of_compactSpace hT
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  exact ⟨μ.toSignedMeasure.toComplexMeasure 0,
    hμ.perronFrobeniusComplex_toComplexMeasure_eq hT.measurable,
    hμ.toComplexMeasure_univ⟩

/-- **$C^1$ Euclidean compact state-space invariant measure existence (restricted system).** For
any nonempty compact subset $S \subseteq \mathbb{R}^N$ and forward-invariant map
$T : \mathbb{R}^N \to \mathbb{R}^N$ of class $C^1$ on $S$, the restricted system $S \to S$ admits a
regular invariant Borel probability measure. -/
theorem exists_isInvariantProbabilityMeasure_of_contDiffOn_compact {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hComp : IsCompact S) (hNe : S.Nonempty)
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hT : ContDiffOn ℝ 1 T S) (hMaps : MapsTo T S S) :
    ∃ μ : Measure S, IsInvariantProbabilityMeasure (hMaps.restrict T S S) μ ∧ μ.Regular := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hComp
  have : Nonempty S := hNe.to_subtype
  exact exists_isInvariantProbabilityMeasure_of_compactSpace
    (continuous_restrict_of_contDiffOn hT hMaps)

/-- **$C^1$ Euclidean compact state-space invariant measure existence (ambient pushforward).** If
$T : \mathbb{R}^N \to \mathbb{R}^N$ is Borel measurable and of class $C^1$ on a nonempty compact
forward-invariant subset $S \subseteq \mathbb{R}^N$, then $T$ admits a regular invariant Borel
probability measure on $\mathbb{R}^N$ supported in $S$. -/
theorem exists_ambient_isInvariantProbabilityMeasure_of_contDiffOn_compact {N : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin N))} (hComp : IsCompact S) (hNe : S.Nonempty)
    {T : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hT : ContDiffOn ℝ 1 T S) (hMaps : MapsTo T S S) (hT_meas : Measurable T) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin N)),
      IsInvariantProbabilityMeasure T μ ∧ μ.Regular ∧ μ.support ⊆ S := by
  obtain ⟨μ, hmp, hreg, hprob, hsupp⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      hComp hNe hT.continuousOn hMaps hT_meas
  exact ⟨μ, ⟨hmp.map_eq, hprob⟩, hreg, hsupp⟩

end CompactExistence

end InvariantMeasures

/-! ### 4. Koopman operator, invariant subspaces, and Perron–Frobenius / Koopman duality -/

section KoopmanSubspace

/-- A `𝕜`-submodule $\mathcal{F} \le (X \to \mathbb{K})$ of observables is **Koopman-invariant**
under $T : X \to X$ if $\mathbb{U}_T h = h \circ T \in \mathcal{F}$ for every $h \in \mathcal{F}$.
-/
def IsKoopmanInvariantSubspace {X 𝕜 : Type*} [Semiring 𝕜] (T : X → X)
    (F : Submodule 𝕜 (X → 𝕜)) : Prop :=
  ∀ h ∈ F, Semigroup.discreteKoopmanOp T h ∈ F

lemma isKoopmanInvariantSubspace_def {X 𝕜 : Type*} [Semiring 𝕜] (T : X → X)
    (F : Submodule 𝕜 (X → 𝕜)) :
    IsKoopmanInvariantSubspace T F = ∀ h ∈ F, Semigroup.discreteKoopmanOp T h ∈ F := by
  rfl

@[simp, grind =]
lemma isKoopmanInvariantSubspace_iff {X 𝕜 : Type*} [Semiring 𝕜] {T : X → X}
    {F : Submodule 𝕜 (X → 𝕜)} :
    IsKoopmanInvariantSubspace T F ↔ ∀ h ∈ F, Semigroup.discreteKoopmanOp T h ∈ F := by
  rfl

section SubspaceProperties

variable {X 𝕜 : Type*} [Semiring 𝕜]

/-- The full observable space $\top = (X \to \mathbb{K})$ is invariant under the Koopman operator
of any map $T : X \to X$. -/
theorem isKoopmanInvariantSubspace_top (T : X → X) :
    IsKoopmanInvariantSubspace T (⊤ : Submodule 𝕜 (X → 𝕜)) := by
  exact fun _ _ ↦ trivial

/-- The zero observable subspace $\bot$ is invariant under the Koopman operator of any map
$T : X \to X$. -/
theorem isKoopmanInvariantSubspace_bot (T : X → X) :
    IsKoopmanInvariantSubspace T (⊥ : Submodule 𝕜 (X → 𝕜)) := by
  intro h hh
  rw [Submodule.mem_bot] at hh ⊢
  subst hh
  rfl

/-- Every submodule of observables is Koopman-invariant under the identity map. -/
theorem isKoopmanInvariantSubspace_id (F : Submodule 𝕜 (X → 𝕜)) :
    IsKoopmanInvariantSubspace id F :=
  fun _ hh ↦ by simpa using hh

/-- Intersection of two Koopman-invariant observable subspaces is Koopman-invariant. -/
theorem IsKoopmanInvariantSubspace.inf {T : X → X} {F₁ F₂ : Submodule 𝕜 (X → 𝕜)}
    (h₁ : IsKoopmanInvariantSubspace T F₁) (h₂ : IsKoopmanInvariantSubspace T F₂) :
    IsKoopmanInvariantSubspace T (F₁ ⊓ F₂) := by
  exact fun h hh ↦ ⟨h₁ h hh.1, h₂ h hh.2⟩

/-- Over a commutative semiring, the span of the constant observable $1$ is Koopman-invariant,
reflecting that `Dynamics.Semigroup.discreteKoopmanAlgHom` preserves the algebra unit. -/
theorem isKoopmanInvariantSubspace_span_one {R : Type*} [CommSemiring R] (T : X → X) :
    IsKoopmanInvariantSubspace T (Submodule.span R {(1 : X → R)}) := by
  intro h hh
  rcases Submodule.mem_span_singleton.mp hh with ⟨c, rfl⟩
  have h_alg : Semigroup.discreteKoopmanOp T (c • (1 : X → R)) = c • (1 : X → R) := by
    change Semigroup.discreteKoopmanAlgHom R R T (c • 1) = c • 1
    rw [map_smul, map_one]
  rw [h_alg]
  exact Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton _))

/-- Restriction $\mathbb{U}_T|_{\mathcal{F}} : \mathcal{F} \to_{\mathbb{K}} \mathcal{F}$ of the
discrete-time Koopman linear operator to a Koopman-invariant subspace $\mathcal{F}$ of observables.
-/
def koopmanRestrictLinearMap (T : X → X) (F : Submodule 𝕜 (X → 𝕜))
    (hF : IsKoopmanInvariantSubspace T F) : F →ₗ[𝕜] F where
  toFun h := ⟨Semigroup.discreteKoopmanLinearMap 𝕜 T h.1, hF h.1 h.2⟩
  map_add' h₁ h₂ := by ext x; simp
  map_smul' c h := by ext x; simp

lemma koopmanRestrictLinearMap_coe (T : X → X) (F : Submodule 𝕜 (X → 𝕜))
    (hF : IsKoopmanInvariantSubspace T F) (h : F) :
    ((koopmanRestrictLinearMap T F hF h : F) : X → 𝕜) =
      Semigroup.discreteKoopmanOp T (h : X → 𝕜) := by
  rfl

@[simp, grind =]
lemma koopmanRestrictLinearMap_apply (T : X → X) (F : Submodule 𝕜 (X → 𝕜))
    (hF : IsKoopmanInvariantSubspace T F) (h : F) (x : X) :
    ((koopmanRestrictLinearMap T F hF h : F) : X → 𝕜) x = (h : X → 𝕜) (T x) := by
  rfl

/-- Iterating the restricted Koopman operator $n$ times evaluates an observable $h \in \mathcal{F}$
along the discrete-time trajectory $x \mapsto T^{[n]}(x)$. -/
@[simp]
theorem koopmanRestrictLinearMap_pow_apply (T : X → X) (F : Submodule 𝕜 (X → 𝕜))
    (hF : IsKoopmanInvariantSubspace T F) (n : ℕ) (h : F) (x : X) :
    (((koopmanRestrictLinearMap T F hF ^ n) h : F) : X → 𝕜) x =
      (h : X → 𝕜) (discreteTrajectory T x n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, koopmanRestrictLinearMap_apply,
      ← discreteTrajectory_succ T x n]

end SubspaceProperties

end KoopmanSubspace

section Duality

variable {X : Type*} [MeasurableSpace X]

/-- Equivalence of integrability of $\mathbb{U}_T h$ against $\mu$ and integrability of $h$ against
$\mathbb{P}_T \mu$. -/
theorem integrable_discreteKoopmanOp_iff_perronFrobeniusMeasure {E : Type*}
    [NormedAddCommGroup E] {T : X → X} (hT : Measurable T) (μ : Measure X) {h : X → E}
    (hh : AEStronglyMeasurable h (perronFrobeniusMeasure T μ)) :
    Integrable (Semigroup.discreteKoopmanOp T h) μ ↔
      Integrable h (perronFrobeniusMeasure T μ) := by
  rw [Semigroup.discreteKoopmanOp_def, perronFrobeniusMeasure_def]
  exact (integrable_map_measure hh hT.aemeasurable).symm

/-- **Perron–Frobenius / Koopman duality on nonnegative measures.** For any Borel measure $\mu$,
measurable map $T : X \to X$, and $(\mathbb{P}_T \mu)$-a.e. strongly measurable observable $h$,
$\int_X (\mathbb{U}_T h)(x)\,d\mu(x) = \int_X h(y)\,d(\mathbb{P}_T \mu)(y)$. -/
theorem integral_discreteKoopmanOp_eq_perronFrobeniusMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} (hT : Measurable T) (μ : Measure X)
    {h : X → E} (hh : AEStronglyMeasurable h (perronFrobeniusMeasure T μ)) :
    ∫ x, Semigroup.discreteKoopmanOp T h x ∂μ = ∫ y, h y ∂(perronFrobeniusMeasure T μ) := by
  rw [perronFrobeniusMeasure_def, integral_map hT.aemeasurable hh]
  rfl

/-- **Koopman integral invariance under an invariant probability measure.** If $\mu$ is an
invariant probability measure for a measurable map $T : X \to X$, then
$\int_X (\mathbb{U}_T h)(x)\,d\mu(x) = \int_X h(x)\,d\mu(x)$ for every $\mu$-a.e. strongly
measurable observable $h$. -/
theorem integral_discreteKoopmanOp_of_isInvariantProbabilityMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : X → X} {μ : Measure X}
    (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T) {h : X → E}
    (hh : AEStronglyMeasurable h μ) :
    ∫ x, Semigroup.discreteKoopmanOp T h x ∂μ = ∫ x, h x ∂μ := by
  have hh_pf : AEStronglyMeasurable h (perronFrobeniusMeasure T μ) := by
    rwa [hμ.perronFrobeniusMeasure_eq]
  rw [integral_discreteKoopmanOp_eq_perronFrobeniusMeasure hT μ hh_pf,
    hμ.perronFrobeniusMeasure_eq]

/-- **$L^2$ norm preservation of the Koopman operator** with respect to an invariant probability
measure $\mu$. -/
theorem eLpNorm_discreteKoopmanOp_of_isInvariantProbabilityMeasure {E : Type*}
    [NormedAddCommGroup E] {T : X → X} {μ : Measure X}
    (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T) {h : X → E}
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm (Semigroup.discreteKoopmanOp T h) 2 μ = eLpNorm h 2 μ := by
  have hh_map : AEStronglyMeasurable h (μ.map T) := by
    rwa [← perronFrobeniusMeasure_def, hμ.perronFrobeniusMeasure_eq]
  rw [Semigroup.discreteKoopmanOp_def, ← eLpNorm_map_measure hh_map hT.aemeasurable,
    ← perronFrobeniusMeasure_def, hμ.perronFrobeniusMeasure_eq]

/-- Every invariant probability measure for a measurable map $T$ yields a bounded $L^2(\mu)$
Koopman pullback with constant $C = 1$. -/
theorem IsInvariantProbabilityMeasure.hasBoundedKoopmanPullback {T : X → X} {μ : Measure X}
    (hμ : IsInvariantProbabilityMeasure T μ) (hT : Measurable T) :
    Semigroup.HasBoundedKoopmanPullback μ T 1 :=
  (hμ.measurePreserving hT).hasBoundedKoopmanPullback

/-- **Perron–Frobenius / Koopman duality on bounded complex measures.** For
$\mu \in \mathcal{M}(X)$, measurable $T : X \to X$, and real observable $h : X \to \mathbb{R}$
integrable along $T$ against $|\mu|$,
$\int_X (\mathbb{U}_T h)(x)\,d\mu(x) = \int_X h(y)\,d(\mathbb{P}_T \mu)(y)$. -/
theorem integral_discreteKoopmanOp_eq_perronFrobeniusComplex {T : X → X} (hT : Measurable T)
    (μ : ComplexMeasure X) {h : X → ℝ} (hfm : AEStronglyMeasurable h (μ.variation.map T))
    (hfi : μ.Integrable (Semigroup.discreteKoopmanOp T h)) :
    ∫ᵛ x, Semigroup.discreteKoopmanOp T h x ∂•μ =
      ∫ᵛ y, h y ∂•(perronFrobeniusComplex T μ) := by
  rw [Semigroup.discreteKoopmanOp_def] at hfi
  exact (VectorMeasure.integral_map hT hfm hfi).symm

/-- **Perron–Frobenius / Koopman duality on complex measures for bounded measurable observables.**
Because every $\mu \in \mathcal{M}(X)$ has bounded total variation, every bounded measurable real
observable $h : X \to \mathbb{R}$ is automatically integrable and satisfies
$\int_X (\mathbb{U}_T h)(x)\,d\mu(x) = \int_X h(y)\,d(\mathbb{P}_T \mu)(y)$. -/
theorem integral_discreteKoopmanOp_eq_perronFrobeniusComplex_of_bound {T : X → X}
    (hT : Measurable T) (μ : ComplexMeasure X) {h : X → ℝ} (hh_meas : Measurable h)
    {C : ℝ} (hh_bdd : ∀ x, ‖h x‖ ≤ C) :
    ∫ᵛ x, Semigroup.discreteKoopmanOp T h x ∂•μ =
      ∫ᵛ y, h y ∂•(perronFrobeniusComplex T μ) := by
  have hfi : μ.Integrable (Semigroup.discreteKoopmanOp T h) := by
    rw [Semigroup.discreteKoopmanOp_def]
    exact Integrable.of_bound (hh_meas.comp hT).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hh_bdd (T x))
  exact integral_discreteKoopmanOp_eq_perronFrobeniusComplex hT μ
    hh_meas.aestronglyMeasurable hfi

end Duality

/-! ### 5. Non-vacuity witness: smooth nonlinear 2D Euclidean dynamical system -/

section NonlinearEuclideanWitness

/-- Concrete nonlinear smooth ($C^\infty$) dynamical map $T(x) = \frac{1}{2}\|x\|^2 x$ on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def cubicRadialContraction (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2 / 2 : ℝ) • x

lemma cubicRadialContraction_def (x : EuclideanSpace ℝ (Fin 2)) :
    cubicRadialContraction x = (‖x‖ ^ 2 / 2 : ℝ) • x := by
  rfl

@[simp, grind =]
lemma cubicRadialContraction_zero :
    cubicRadialContraction 0 = 0 := by
  simp [cubicRadialContraction_def]

/-- Norm identity $\|T(x)\| = \|x\|^3 / 2$ for `cubicRadialContraction`. -/
theorem norm_cubicRadialContraction (x : EuclideanSpace ℝ (Fin 2)) :
    ‖cubicRadialContraction x‖ = ‖x‖ ^ 3 / 2 := by
  rw [cubicRadialContraction_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- `cubicRadialContraction` is smooth ($C^n$ for all $n$, including $C^\infty$ and $C^1$) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_cubicRadialContraction {n : WithTop ℕ∞} :
    ContDiff ℝ n cubicRadialContraction := by
  exact ((contDiff_norm_sq ℝ).div_const 2).smul contDiff_id

/-- `cubicRadialContraction` is of class $C^1$ on any subset $S \subseteq \mathbb{R}^2$. -/
theorem contDiffOn_cubicRadialContraction (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ 1 cubicRadialContraction S :=
  contDiff_cubicRadialContraction.contDiffOn

/-- `cubicRadialContraction` is genuinely nonlinear: no $\mathbb{R}$-linear map on $\mathbb{R}^2$
agrees with it, even on the compact closed unit ball. -/
theorem not_exists_linearMap_eq_cubicRadialContraction :
    ¬ ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      EqOn cubicRadialContraction L (Metric.closedBall 0 1) := by
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [he₀_norm]
  have hhalf_mem : (1 / 2 : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, he₀_norm]
    norm_num
  have h1 : cubicRadialContraction ((1 / 2 : ℝ) • e₀) =
      (1 / 2 : ℝ) • cubicRadialContraction e₀ := by
    rw [hL hhalf_mem, map_smul, ← hL he₀_mem]
  have hnorm := congrArg norm h1
  rw [norm_cubicRadialContraction, norm_smul, norm_smul, norm_cubicRadialContraction, he₀_norm]
    at hnorm
  norm_num at hnorm

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` is compact and nonempty. -/
theorem isCompact_and_nonempty_unitClosedBall_finTwo :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
  ⟨isCompact_closedBall 0 1, Metric.nonempty_closedBall.mpr zero_le_one⟩

/-- `cubicRadialContraction` maps the closed unit ball in $\mathbb{R}^2$ into itself. -/
theorem mapsTo_cubicRadialContraction_unitClosedBall :
    MapsTo cubicRadialContraction
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  rw [norm_cubicRadialContraction]
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hpow : ‖x‖ ^ 3 ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
  linarith

/-- Joint non-vacuity of the $C^1$ compact Euclidean invariant-measure theorem on
`cubicRadialContraction` restricted to the closed unit ball, together with ambient support in the
closed unit ball. -/
theorem exists_isInvariantProbabilityMeasure_cubicRadialContraction :
    (∃ μ : Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsInvariantProbabilityMeasure
        (mapsTo_cubicRadialContraction_unitClosedBall.restrict _ _ _) μ ∧ μ.Regular) ∧
    (∃ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsInvariantProbabilityMeasure cubicRadialContraction ν ∧ ν.Regular ∧
        ν.support ⊆ Metric.closedBall 0 1) := by
  obtain ⟨hComp, hNe⟩ := isCompact_and_nonempty_unitClosedBall_finTwo
  exact ⟨exists_isInvariantProbabilityMeasure_of_contDiffOn_compact hComp hNe
      (contDiffOn_cubicRadialContraction _) mapsTo_cubicRadialContraction_unitClosedBall,
    exists_ambient_isInvariantProbabilityMeasure_of_contDiffOn_compact hComp hNe
      (contDiffOn_cubicRadialContraction _) mapsTo_cubicRadialContraction_unitClosedBall
      (contDiff_cubicRadialContraction (n := ⊤)).continuous.measurable⟩

/-- Under `cubicRadialContraction`, the Koopman operator sends the quadratic observable
$h(x) = \|x\|^2$ to the degree-$6$ observable $\frac{1}{4}\|x\|^6$, illustrating nonlinear degree
growth. -/
theorem discreteKoopmanOp_cubicRadialContraction_norm_sq :
    Semigroup.discreteKoopmanOp cubicRadialContraction (fun x ↦ ‖x‖ ^ 2) =
      fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 6 := by
  ext x
  rw [Semigroup.discreteKoopmanOp_apply, norm_cubicRadialContraction]
  ring

/-- Nontriviality of the Koopman operator of `cubicRadialContraction` both on $\mathbb{R}^2$ and on
the restricted compact closed unit ball. -/
theorem exists_discreteKoopmanOp_cubicRadialContraction_ne :
    (∃ h : EuclideanSpace ℝ (Fin 2) → ℝ,
      Semigroup.discreteKoopmanOp cubicRadialContraction h ≠ h) ∧
    (∃ h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ,
      Semigroup.discreteKoopmanOp
        (mapsTo_cubicRadialContraction_unitClosedBall.restrict _ _ _) h ≠ h) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [he₀_norm]
  refine ⟨⟨fun x ↦ ‖x‖ ^ 2, fun h_eq ↦ ?_⟩,
    ⟨fun x ↦ ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2, fun h_eq ↦ ?_⟩⟩
  · have hval := congrFun h_eq e₀
    rw [discreteKoopmanOp_cubicRadialContraction_norm_sq] at hval
    dsimp at hval
    rw [he₀_norm] at hval
    norm_num at hval
  · have hval := congrFun h_eq ⟨e₀, he₀_mem⟩
    rw [Semigroup.discreteKoopmanOp_apply] at hval
    dsimp at hval
    change ‖cubicRadialContraction e₀‖ ^ 2 = ‖e₀‖ ^ 2 at hval
    rw [norm_cubicRadialContraction, he₀_norm] at hval
    norm_num at hval

end NonlinearEuclideanWitness

end Papers.arxiv_2212_05259
