module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2211_04919.IFSm
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Holonomic Measures and Disintegrations on Compact Metric Spaces

Formalization of Definition 4.1 and Theorem 4.2 from Section 4 (`\label{sec-holonomic}`, lines
683–778) of
Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general
iterated function systems with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `thetaDiff`, `IsHolonomicProb`, `holonomicProbSet`, `isClosed_holonomicProbSet`,
  `isCompact_holonomicProbSet`, `convex_toMeasure_holonomicProbSet`,
  `convex_toWeakDualBCF_holonomicProbSet`: $\Theta$-differentials and holonomic probability measures
  $\mathcal{H}(\mathcal{R})$.
- `ifsEmpiricalHolonomicProb`, `integral_thetaDiff_ifsEmpiricalHolonomicProb`,
  `mem_holonomicProbSet_of_mapClusterPt_ifsEmpiricalHolonomicProb`, `nonempty_holonomicProbSet`:
  empirical orbit averages and nonemptiness of $\mathcal{H}(\mathcal{R})$.
- `disintegrationKernel`, `ae_disintegrationKernel_compl_preimage_singleton`,
  `integral_disintegrationKernel_fiber`, `ae_eq_disintegrationKernel`,
  `exists_disintegration_compactMetric`, `fstMarginal`, `fstCondKernel`,
  `compProd_fstMarginal_fstCondKernel`, `integral_fstCondKernel`,
  `ae_eq_fstCondKernel_of_compProd_eq`: disintegration of probability measures and
  product-projection specialization.

## Source correspondence

- `arXiv:2211.04919v1`, Section 4 (`\label{sec-holonomic}`, lines 683–778):
  - Definition 4.1 (`\label{invariance}`, lines 699–744): `thetaDiff`, `IsHolonomicProb`,
    `holonomicProbSet`, `isClosed_holonomicProbSet`, `isCompact_holonomicProbSet`,
    `convex_toMeasure_holonomicProbSet`, `ifsEmpiricalHolonomicProb`,
    `integral_thetaDiff_ifsEmpiricalHolonomicProb`,
    `mem_holonomicProbSet_of_mapClusterPt_ifsEmpiricalHolonomicProb`, `nonempty_holonomicProbSet`.
  - Theorem 4.2 (`\label{disintegration thm}`, lines 746–778): `disintegrationKernel`,
    `exists_disintegration_compactMetric`, `ae_eq_disintegrationKernel`, `fstMarginal`,
    `fstCondKernel`.

## Formalization Notes

None in Definition 4.1 or Theorem 4.2 (see `HolonomicLifting` for lines 780–803).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 1. $\Theta$-Differentials, Holonomic Measures, and Empirical Orbit Averages -/

section ThetaDiffAndHolonomic

/-- Continuous $\Theta$-differential $df : X \times \Theta \to \mathbb{R}$ of
$f \in C(X, \mathbb{R})$, given by $(x, \theta) \mapsto f(\tau_\theta(x)) - f(x)$. -/
def thetaDiff {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (f : C(X, ℝ)) : C(X × Θ, ℝ) :=
  ⟨fun p ↦ f (τ p.2 p.1) - f p.1,
    (f.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).sub
      (f.continuous.comp continuous_fst)⟩

theorem thetaDiff_def {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (f : C(X, ℝ)) :
    thetaDiff hτ f = ⟨fun p ↦ f (τ p.2 p.1) - f p.1,
      (f.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).sub
        (f.continuous.comp continuous_fst)⟩ := by rfl

@[simp, grind =]
theorem thetaDiff_apply {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (f : C(X, ℝ)) (p : X × Θ) :
    thetaDiff hτ f p = f (τ p.2 p.1) - f p.1 := by rfl

/-- Holonomy of $\hat{\mu} \in \mathscr{M}_1(X \times \Theta)$:
$\int_\Omega (f(\tau_\theta(x)) - f(x)) \, d\hat{\mu}(x, \theta) = 0$ for all
$f \in C(X, \mathbb{R})$ (Definition 4.1). -/
def IsHolonomicProb {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Θ]
    (τ : Θ → X → X) (μHat : ProbabilityMeasure (X × Θ)) : Prop :=
  ∀ f : C(X, ℝ), ∫ p, (f (τ p.2 p.1) - f p.1) ∂(μHat : Measure (X × Θ)) = 0

theorem isHolonomicProb_def {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Θ] (τ : Θ → X → X) (μHat : ProbabilityMeasure (X × Θ)) :
    IsHolonomicProb τ μHat =
      ∀ f : C(X, ℝ), ∫ p, (f (τ p.2 p.1) - f p.1) ∂(μHat : Measure (X × Θ)) = 0 := by rfl

@[simp, grind =]
theorem isHolonomicProb_iff {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Θ] {τ : Θ → X → X} {μHat : ProbabilityMeasure (X × Θ)} :
    IsHolonomicProb τ μHat ↔
      ∀ f : C(X, ℝ), ∫ p, (f (τ p.2 p.1) - f p.1) ∂(μHat : Measure (X × Θ)) = 0 := by rfl

/-- Characterization of `IsHolonomicProb` via `thetaDiff hτ f`. -/
theorem isHolonomicProb_iff_forall_thetaDiff {Θ X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace Θ] [MeasurableSpace Θ] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) {μHat : ProbabilityMeasure (X × Θ)} :
    IsHolonomicProb τ μHat ↔
      ∀ f : C(X, ℝ), ∫ p, thetaDiff hτ f p ∂(μHat : Measure (X × Θ)) = 0 := by rfl

/-- The set $\mathcal{H}(\mathcal{R})$ of holonomic probability measures on $X \times \Theta$. -/
def holonomicProbSet {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Θ]
    (τ : Θ → X → X) : Set (ProbabilityMeasure (X × Θ)) := {μHat | IsHolonomicProb τ μHat}

theorem holonomicProbSet_def {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Θ] (τ : Θ → X → X) :
    holonomicProbSet τ = {μHat | IsHolonomicProb τ μHat} := by rfl

@[simp, grind =]
theorem mem_holonomicProbSet_iff {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Θ] {τ : Θ → X → X} {μHat : ProbabilityMeasure (X × Θ)} :
    μHat ∈ holonomicProbSet τ ↔ IsHolonomicProb τ μHat := by rfl

section CompactHolonomic

variable {Θ X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace (X × Θ)]
  {τ : Θ → X → X}

/-- On compact spaces, holonomy of $\hat{\mu}$ is equivalent to
$\int_\Omega f(\tau_\theta(x)) \, d\hat{\mu}(x, \theta) = \int_\Omega f(x) \, d\hat{\mu}(x, \theta)$
for all $f \in C(X, \mathbb{R})$. -/
theorem isHolonomicProb_iff_forall_integral_eq (hτ : IsContinuousIFS τ)
    {μHat : ProbabilityMeasure (X × Θ)} :
    IsHolonomicProb τ μHat ↔ ∀ f : C(X, ℝ),
      ∫ p, f (τ p.2 p.1) ∂(μHat : Measure (X × Θ)) = ∫ p, f p.1 ∂(μHat : Measure (X × Θ)) := by
  rw [isHolonomicProb_iff]; refine forall_congr' fun f ↦ ?_
  have hint₁ : Integrable (fun p : X × Θ ↦ f (τ p.2 p.1)) (μHat : Measure (X × Θ)) :=
    (f.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).integrable_of_compactSpace
  have hint₂ : Integrable (fun p : X × Θ ↦ f p.1) (μHat : Measure (X × Θ)) :=
    (f.continuous.comp continuous_fst).integrable_of_compactSpace
  rw [integral_sub hint₁ hint₂, sub_eq_zero]

/-- The set $\mathcal{H}(\mathcal{R})$ of holonomic probability measures is weakly closed. -/
theorem isClosed_holonomicProbSet (hτ : IsContinuousIFS τ) : IsClosed (holonomicProbSet τ) := by
  have heq : holonomicProbSet τ = ⋂ f : C(X, ℝ), {μHat : ProbabilityMeasure (X × Θ) |
      ∫ p, thetaDiff hτ f p ∂(μHat : Measure (X × Θ)) = 0} := by
    ext μHat; simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_holonomicProbSet_iff,
      isHolonomicProb_iff_forall_thetaDiff hτ]
  rw [heq]; exact isClosed_iInter fun f ↦
    isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap (thetaDiff hτ f))
      continuous_const

/-- Convexity over $\mathbb{R}_{\ge 0}$ of the underlying measures in $\mathcal{H}(\mathcal{R})$. -/
theorem convex_toMeasure_holonomicProbSet (hτ : IsContinuousIFS τ) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure (X × Θ) → Measure (X × Θ)) '' holonomicProbSet τ) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b _ _ hab
  let μMix : ProbabilityMeasure (X × Θ) :=
    ⟨a • (μ₁ : Measure (X × Θ)) + b • (μ₂ : Measure (X × Θ)),
      ⟨by simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
        mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩⟩
  refine ⟨μMix, ?_, rfl⟩
  rw [mem_holonomicProbSet_iff, isHolonomicProb_iff_forall_thetaDiff hτ]; intro f
  have hcoe : (μMix : Measure (X × Θ)) =
      a • (μ₁ : Measure (X × Θ)) + b • (μ₂ : Measure (X × Θ)) := rfl
  rw [hcoe, integral_add_measure (thetaDiff hτ f).continuous.integrable_of_compactSpace
      (thetaDiff hτ f).continuous.integrable_of_compactSpace,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    (isHolonomicProb_iff_forall_thetaDiff hτ).mp hμ₁ f,
    (isHolonomicProb_iff_forall_thetaDiff hτ).mp hμ₂ f, smul_zero, smul_zero, add_zero]

/-- Real convexity of the image of $\mathcal{H}(\mathcal{R})$ in `WeakDual ℝ ((X × Θ) →ᵇ ℝ)`. -/
theorem convex_toWeakDualBCF_holonomicProbSet (hτ : IsContinuousIFS τ) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' holonomicProbSet τ) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure (convex_toMeasure_holonomicProbSet hτ)

end CompactHolonomic

/-- Weak compactness of $\mathcal{H}(\mathcal{R})$ on compact metric Borel spaces. -/
theorem isCompact_holonomicProbSet {Θ X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {τ : Θ → X → X} (hτ : IsContinuousIFS τ) :
    IsCompact (holonomicProbSet τ) := (isClosed_holonomicProbSet hτ).isCompact

/-! ### Empirical Orbit Probability Measures and Nonemptiness of $\mathcal{H}(\mathcal{R})$ -/

section EmpiricalHolonomic

/-- Empirical orbit Borel probability measure
$\hat{\mu}_N = \frac{1}{N} \sum_{j=0}^{N-1} \delta_{(x_j, \omega_j)}$ on $X \times \Theta$. -/
noncomputable def ifsEmpiricalHolonomicProb {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) (N : ℕ) (hN : 1 ≤ N) : ProbabilityMeasure (X × Θ) :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range N, Measure.dirac (ifsStepOrbit τ x₀ ω j, ω j), ⟨by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
    rw [smul_apply, sum_apply, smul_eq_mul]
    have hsum : (∑ j ∈ Finset.range N,
        (Measure.dirac (ifsStepOrbit τ x₀ ω j, ω j)) Set.univ) = (N : ℝ≥0∞) := by
      simp [Measure.dirac_apply' _ MeasurableSet.univ]
    rw [hsum]; exact ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)⟩⟩

theorem ifsEmpiricalHolonomicProb_def {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (τ : Θ → X → X) (x₀ : X) (ω : ℕ → Θ) (N : ℕ) (hN : 1 ≤ N) :
    (ifsEmpiricalHolonomicProb τ x₀ ω N hN : Measure (X × Θ)) =
      (N : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range N, Measure.dirac (ifsStepOrbit τ x₀ ω j, ω j) := by rfl

/-- Telescoping identity $\int_\Omega df \, d\hat{\mu}_N = \frac{1}{N}(f(x_N) - f(x_0))$. -/
theorem integral_thetaDiff_ifsEmpiricalHolonomicProb {Θ X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace (X × Θ)] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (x₀ : X) (ω : ℕ → Θ) (N : ℕ) (hN : 1 ≤ N) (f : C(X, ℝ)) :
    ∫ p, thetaDiff hτ f p ∂(ifsEmpiricalHolonomicProb τ x₀ ω N hN : Measure (X × Θ)) =
      (f (ifsStepOrbit τ x₀ ω N) - f x₀) / (N : ℝ) := by
  have hsm : StronglyMeasurable (thetaDiff hτ f) := (thetaDiff hτ f).continuous.stronglyMeasurable
  rw [ifsEmpiricalHolonomicProb_def, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac' hsm eNorm_lt_top)]
  have hsum : (∑ j ∈ Finset.range N,
      ∫ p, thetaDiff hτ f p ∂Measure.dirac (ifsStepOrbit τ x₀ ω j, ω j)) =
      f (ifsStepOrbit τ x₀ ω N) - f x₀ := by
    calc
      (∑ j ∈ Finset.range N, ∫ p, thetaDiff hτ f p ∂Measure.dirac (ifsStepOrbit τ x₀ ω j, ω j))
        = ∑ j ∈ Finset.range N,
            (f (ifsStepOrbit τ x₀ ω (j + 1)) - f (ifsStepOrbit τ x₀ ω j)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [integral_dirac' _ _ hsm, thetaDiff_apply, ifsStepOrbit_succ]
      _ = f (ifsStepOrbit τ x₀ ω N) - f (ifsStepOrbit τ x₀ ω 0) :=
            Finset.sum_range_sub (fun j ↦ f (ifsStepOrbit τ x₀ ω j)) N
      _ = f (ifsStepOrbit τ x₀ ω N) - f x₀ := by rw [ifsStepOrbit_zero]
  rw [hsum, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Every weak$^*$ cluster point of $n \mapsto \hat{\mu}_{n+1}$ belongs to
$\mathcal{H}(\mathcal{R})$. -/
theorem mem_holonomicProbSet_of_mapClusterPt_ifsEmpiricalHolonomicProb {Θ X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace (X × Θ)]
    {τ : Θ → X → X} (hτ : IsContinuousIFS τ) (x₀ : X) (ω : ℕ → Θ)
    {μHat : ProbabilityMeasure (X × Θ)}
    (hcl : MapClusterPt μHat atTop
      (fun n : ℕ ↦ ifsEmpiricalHolonomicProb τ x₀ ω (n + 1) (Nat.succ_pos n))) :
    μHat ∈ holonomicProbSet τ := by
  rw [mem_holonomicProbSet_iff, isHolonomicProb_iff_forall_thetaDiff hτ]; intro f
  let F : ProbabilityMeasure (X × Θ) → ℝ := fun ν ↦ ∫ p, thetaDiff hτ f p ∂(ν : Measure (X × Θ))
  let u : ℕ → ProbabilityMeasure (X × Θ) :=
    fun n ↦ ifsEmpiricalHolonomicProb τ x₀ ω (n + 1) (Nat.succ_pos n)
  have hcl_F : MapClusterPt (F μHat) atTop (F ∘ u) := hcl.continuousAt_comp
    (ProbabilityMeasure.continuous_integral_continuousMap (thetaDiff hτ f)).continuousAt
  have htend : Tendsto (F ∘ u) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (2 * ‖f‖) / ((n + 1 : ℕ) : ℝ)) (fun n ↦ ?_) ?_
    · simp only [Function.comp_apply, F, u, integral_thetaDiff_ifsEmpiricalHolonomicProb]
      rw [norm_div, Real.norm_natCast]; gcongr
      calc
        ‖f (ifsStepOrbit τ x₀ ω (n + 1)) - f x₀‖
          ≤ ‖f (ifsStepOrbit τ x₀ ω (n + 1))‖ + ‖f x₀‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
    · have hcast : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hcast)
  have : NeBot (𝓝 (F μHat) ⊓ Filter.map (F ∘ u) atTop) := hcl_F
  exact tendsto_nhds_unique (f := id) (l := 𝓝 (F μHat) ⊓ Filter.map (F ∘ u) atTop)
    inf_le_left (inf_le_right.trans htend)

/-- On nonempty compact metric Borel spaces $X$ and $\Theta$, $\mathcal{H}(\mathcal{R})$ is
nonempty. -/
theorem nonempty_holonomicProbSet {Θ X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {τ : Θ → X → X} (hτ : IsContinuousIFS τ) :
    (holonomicProbSet τ).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  obtain ⟨μHat, -, hcl⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure (X × Θ))))
      |>.exists_mapClusterPt (f := atTop)
        (u := fun n ↦ ifsEmpiricalHolonomicProb τ x₀ (fun _ ↦ θ₀) (n + 1) (Nat.succ_pos n))
        (by simp)
  exact ⟨μHat, mem_holonomicProbSet_of_mapClusterPt_ifsEmpiricalHolonomicProb hτ x₀ _ hcl⟩

end EmpiricalHolonomic

end ThetaDiffAndHolonomic

/-! ### 2. Disintegration on Compact Metric Spaces and Product-Projection Specialization -/

section Disintegration

private lemma finiteMeasure_eq_of_forall_integral_continuousMap {Ω : Type*} [MetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ₁ μ₂ : Measure Ω}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ f : C(Ω, ℝ), ∫ z, f z ∂μ₁ = ∫ z, f z ∂μ₂) : μ₁ = μ₂ := by
  have hfin : (⟨μ₁, inferInstance⟩ : FiniteMeasure Ω) = ⟨μ₂, inferInstance⟩ :=
    FiniteMeasure.ext_of_forall_integral_eq fun f ↦ h ⟨f, f.continuous⟩
  exact congrArg FiniteMeasure.toMeasure hfin

section DisintegrationDef

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Disintegration Markov kernel $x \mapsto \mu_x$ of $\hat{\mu} \in \mathscr{M}_1(Y)$ along
$T : Y \to X$ (Theorem 4.2). -/
noncomputable def disintegrationKernel (μHat : ProbabilityMeasure Y) {T : Y → X}
    (_hT : Measurable T) : Kernel X Y :=
  have : Nonempty Y := μHat.nonempty
  ((μHat : Measure Y).map (fun y ↦ (T y, y))).condKernel

theorem disintegrationKernel_def (μHat : ProbabilityMeasure Y) {T : Y → X} (hT : Measurable T) :
    disintegrationKernel μHat hT =
      have : Nonempty Y := μHat.nonempty
      ((μHat : Measure Y).map (fun y ↦ (T y, y))).condKernel := by rfl

/-- Each fiber measure `disintegrationKernel μHat hT x` is a Borel probability measure on $Y$. -/
instance instIsMarkovKernelDisintegrationKernel (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) : IsMarkovKernel (disintegrationKernel μHat hT) := by
  have : Nonempty Y := μHat.nonempty; rw [disintegrationKernel_def]; infer_instance

/-- Graph composition-product identity for `disintegrationKernel`. -/
theorem compProd_map_disintegrationKernel (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) :
    ((μHat : Measure Y).map T) ⊗ₘ disintegrationKernel μHat hT =
      (μHat : Measure Y).map (fun y ↦ (T y, y)) := by
  have : Nonempty Y := μHat.nonempty
  have hfst : ((μHat : Measure Y).map (fun y ↦ (T y, y))).fst = (μHat : Measure Y).map T :=
    Measure.fst_map_prodMk hT measurable_id
  rw [disintegrationKernel_def, ← hfst, Measure.disintegrate]

/-- Theorem 4.2(2) (full-fiber form):
$\int_Y f \, d\hat{\mu} = \int_X (\int_Y f(y) \, d\mu_x(y)) \, d(\hat{\mu}_* T)(x)$. -/
theorem integral_disintegrationKernel (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) {f : Y → ℝ} (hf : Integrable f (μHat : Measure Y)) :
    ∫ y, f y ∂(μHat : Measure Y) =
      ∫ x, (∫ y, f y ∂disintegrationKernel μHat hT x) ∂((μHat : Measure Y).map T) := by
  have hgraph : Measurable (fun y : Y ↦ (T y, y)) := hT.prodMk measurable_id
  have hint_graph :
      Integrable (fun p : X × Y ↦ f p.2) ((μHat : Measure Y).map (fun y ↦ (T y, y))) :=
    hf.comp_snd_map_prodMk hT.aemeasurable
  have hint_cp : Integrable (fun p : X × Y ↦ f p.2)
      (((μHat : Measure Y).map T) ⊗ₘ disintegrationKernel μHat hT) := by
    rwa [compProd_map_disintegrationKernel μHat hT]
  calc
    ∫ y, f y ∂(μHat : Measure Y)
      = ∫ p, f p.2 ∂((μHat : Measure Y).map (fun y ↦ (T y, y))) :=
          (integral_map hgraph.aemeasurable hint_graph.aestronglyMeasurable).symm
    _ = ∫ p, f p.2 ∂(((μHat : Measure Y).map T) ⊗ₘ disintegrationKernel μHat hT) := by
          rw [compProd_map_disintegrationKernel μHat hT]
    _ = ∫ x, (∫ y, f y ∂disintegrationKernel μHat hT x) ∂((μHat : Measure Y).map T) :=
          Measure.integral_compProd hint_cp

end DisintegrationDef

section GeneralCompactMetric

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Theorem 4.2(1): for $(\hat{\mu}_* T)$-a.e. $x \in X$, $\mu_x(Y \setminus T^{-1}\{x\}) = 0$. -/
theorem ae_disintegrationKernel_compl_preimage_singleton (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) :
    ∀ᵐ x ∂((μHat : Measure Y).map T),
      disintegrationKernel μHat hT x (Set.univ \ (T ⁻¹' {x})) = 0 := by
  let S : Set (X × Y) := {p : X × Y | p.1 ≠ T p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_eq_fun measurable_fst (hT.comp measurable_snd)).compl
  have hgraph : Measurable (fun y : Y ↦ (T y, y)) := hT.prodMk measurable_id
  have hmap0 : ((μHat : Measure Y).map (fun y ↦ (T y, y))) S = 0 := by
    rw [Measure.map_apply hgraph hS_meas]
    have hempty : (fun y ↦ (T y, y)) ⁻¹' S = ∅ := by ext y; simp [S]
    simp [hempty]
  rw [← compProd_map_disintegrationKernel μHat hT, Measure.compProd_apply hS_meas,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS_meas)] at hmap0
  filter_upwards [hmap0] with x hx
  have hset : Set.univ \ (T ⁻¹' {x}) = Prod.mk x ⁻¹' S := by ext y; simp [S, eq_comm]
  rw [hset]; exact hx

/-- Theorem 4.2(2) (restricted-fiber form):
$\int_Y f \, d\hat{\mu} = \int_X (\int_{T^{-1}\{x\}} f(y) \, d\mu_x(y)) \, d(\hat{\mu}_* T)(x)$. -/
theorem integral_disintegrationKernel_fiber (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) {f : Y → ℝ} (hf : Integrable f (μHat : Measure Y)) :
    ∫ y, f y ∂(μHat : Measure Y) =
      ∫ x, (∫ y in T ⁻¹' {x}, f y ∂disintegrationKernel μHat hT x) ∂((μHat : Measure Y).map T) := by
  rw [integral_disintegrationKernel μHat hT hf]; refine integral_congr_ae ?_
  filter_upwards [ae_disintegrationKernel_compl_preimage_singleton μHat hT] with x hx
  have hmem : ∀ᵐ y ∂(disintegrationKernel μHat hT x), y ∈ T ⁻¹' {x} := by
    rw [ae_iff]; have hset : {y : Y | y ∉ T ⁻¹' {x}} = Set.univ \ (T ⁻¹' {x}) := by ext y; simp
    rwa [hset]
  have hrest : (disintegrationKernel μHat hT x).restrict (T ⁻¹' {x}) =
      disintegrationKernel μHat hT x :=
    (Measure.restrict_congr_set (eventuallyEqSet_univ.mpr hmem)).trans Measure.restrict_univ
  rw [hrest]

/-- Continuous-function specialization of Theorem 4.2(2). -/
theorem integral_disintegrationKernel_fiber_continuousMap (μHat : ProbabilityMeasure Y)
    {T : Y → X} (hT : Measurable T) (f : C(Y, ℝ)) :
    ∫ y, f y ∂(μHat : Measure Y) =
      ∫ x, (∫ y in T ⁻¹' {x}, f y ∂disintegrationKernel μHat hT x) ∂((μHat : Measure Y).map T) :=
  integral_disintegrationKernel_fiber μHat hT f.continuous.integrable_of_compactSpace

/-- Theorem 4.2 uniqueness: any Markov kernel $\kappa : \mathrm{Kernel}\,X\,Y$ supported
$(\hat{\mu}_* T)$-a.e. on $T^{-1}\{x\}$ and satisfying the fiber integral identity on
$C(Y, \mathbb{R})$ coincides $(\hat{\mu}_* T)$-a.e. with `disintegrationKernel μHat hT`. -/
theorem ae_eq_disintegrationKernel (μHat : ProbabilityMeasure Y) {T : Y → X} (hT : Measurable T)
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hsupp : ∀ᵐ x ∂((μHat : Measure Y).map T), κ x (Set.univ \ (T ⁻¹' {x})) = 0)
    (hint : ∀ f : C(Y, ℝ),
      ∫ y, f y ∂(μHat : Measure Y) =
        ∫ x, (∫ y in T ⁻¹' {x}, f y ∂κ x) ∂((μHat : Measure Y).map T)) :
    ∀ᵐ x ∂((μHat : Measure Y).map T), κ x = disintegrationKernel μHat hT x := by
  have : Nonempty Y := μHat.nonempty
  have : IsProbabilityMeasure ((μHat : Measure Y).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hrest_ae : ∀ᵐ x ∂((μHat : Measure Y).map T), (κ x).restrict (T ⁻¹' {x}) = κ x := by
    filter_upwards [hsupp] with x hx
    have hmem : ∀ᵐ y ∂(κ x), y ∈ T ⁻¹' {x} := by
      rw [ae_iff]; have hset : {y : Y | y ∉ T ⁻¹' {x}} = Set.univ \ (T ⁻¹' {x}) := by ext y; simp
      rwa [hset]
    exact (Measure.restrict_congr_set (eventuallyEqSet_univ.mpr hmem)).trans Measure.restrict_univ
  have hbind : κ ∘ₘ ((μHat : Measure Y).map T) = (μHat : Measure Y) := by
    refine finiteMeasure_eq_of_forall_integral_continuousMap fun f ↦ ?_
    have hf_snd : Integrable (fun p : X × Y ↦ f p.2) (((μHat : Measure Y).map T) ⊗ₘ κ) :=
      (f.continuous.comp continuous_snd).integrable_of_compactSpace
    rw [← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
      Measure.integral_compProd hf_snd, hint f]
    refine integral_congr_ae ?_; filter_upwards [hrest_ae] with x hx using by rw [hx]
  refine Kernel.ae_eq_of_compProd_eq ?_
  rw [compProd_map_disintegrationKernel μHat hT]
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  have hgraph : Measurable (fun y : Y ↦ (T y, y)) := hT.prodMk measurable_id
  have hgraph_AB : ((μHat : Measure Y).map (fun y ↦ (T y, y))) (A ×ˢ B) =
      (μHat : Measure Y) (T ⁻¹' A ∩ B) := by rw [Measure.map_apply hgraph (hA.prod hB)]; rfl
  have hrhs : (μHat : Measure Y) (T ⁻¹' A ∩ B) =
      ∫⁻ x, κ x (T ⁻¹' A ∩ B) ∂((μHat : Measure Y).map T) :=
    (congrArg (fun m : Measure Y ↦ m (T ⁻¹' A ∩ B)) hbind.symm).trans
      (Measure.bind_apply ((hT hA).inter hB) κ.aemeasurable)
  rw [Measure.compProd_apply_prod hA hB, hgraph_AB, hrhs, ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [hrest_ae] with x hrest_x
  by_cases hxA : x ∈ A
  · have hinter : (T ⁻¹' A ∩ B) ∩ T ⁻¹' {x} = B ∩ T ⁻¹' {x} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨_, hyB⟩, hTx⟩ ↦ ⟨hyB, hTx⟩, fun ⟨hyB, hTx⟩ ↦ ⟨⟨hTx ▸ hxA, hyB⟩, hTx⟩⟩
    rw [Set.indicator_of_mem hxA, ← hrest_x, Measure.restrict_apply hB,
      Measure.restrict_apply ((hT hA).inter hB), hinter]
  · have hinter : (T ⁻¹' A ∩ B) ∩ T ⁻¹' {x} = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hyA, _⟩, hTx⟩; exact hxA (hTx ▸ hyA)
    rw [Set.indicator_of_notMem hxA, ← hrest_x, Measure.restrict_apply ((hT hA).inter hB),
      hinter, measure_empty]

/-- **Theorem 4.2**: existence and $(\hat{\mu}_* T)$-a.e. uniqueness
of Markov-kernel disintegration along any Borel measurable $T : Y \to X$. -/
theorem exists_disintegration_compactMetric (μHat : ProbabilityMeasure Y) {T : Y → X}
    (hT : Measurable T) :
    ∃ κ : Kernel X Y, ∃ _ : IsMarkovKernel κ,
      (∀ᵐ x ∂((μHat : Measure Y).map T), κ x (Set.univ \ (T ⁻¹' {x})) = 0) ∧
      (∀ {f : Y → ℝ}, Integrable f (μHat : Measure Y) →
        ∫ y, f y ∂(μHat : Measure Y) =
          ∫ x, (∫ y in T ⁻¹' {x}, f y ∂κ x) ∂((μHat : Measure Y).map T)) ∧
      (∀ κ' : Kernel X Y, IsMarkovKernel κ' →
        (∀ᵐ x ∂((μHat : Measure Y).map T), κ' x (Set.univ \ (T ⁻¹' {x})) = 0) →
        (∀ f : C(Y, ℝ),
          ∫ y, f y ∂(μHat : Measure Y) =
            ∫ x, (∫ y in T ⁻¹' {x}, f y ∂κ' x) ∂((μHat : Measure Y).map T)) →
        ∀ᵐ x ∂((μHat : Measure Y).map T), κ' x = κ x) :=
  ⟨disintegrationKernel μHat hT, inferInstance,
    ae_disintegrationKernel_compl_preimage_singleton μHat hT,
    fun hf ↦ integral_disintegrationKernel_fiber μHat hT hf,
    fun κ' hκ' hsupp' hint' ↦
      @ae_eq_disintegrationKernel _ _ _ _ _ _ _ _ _ _ μHat T hT κ' hκ' hsupp' hint'⟩

end GeneralCompactMetric

section ProductProjection

/-- First-coordinate marginal $\Phi(\hat{\mu}) = \pi_{X*} \hat{\mu} \in \mathscr{M}_1(X)$. -/
noncomputable def fstMarginal {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μHat : ProbabilityMeasure (X × Θ)) : ProbabilityMeasure X := μHat.map Prod.fst

theorem fstMarginal_def {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μHat : ProbabilityMeasure (X × Θ)) : fstMarginal μHat = μHat.map Prod.fst := by rfl

@[simp, grind =]
theorem coe_fstMarginal {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μHat : ProbabilityMeasure (X × Θ)) :
    (fstMarginal μHat : Measure X) = (μHat : Measure (X × Θ)).fst := by rfl

/-- Weak$^*$-continuity of `fstMarginal : ProbabilityMeasure (X × Θ) → ProbabilityMeasure X`. -/
theorem continuous_fstMarginal {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace (X × Θ)] :
    Continuous (fstMarginal (Θ := Θ) (X := X)) := ProbabilityMeasure.continuous_map continuous_fst

/-- Integral of a first-coordinate function against $\hat{\mu}$ reduces to `fstMarginal μHat`. -/
theorem integral_fstMarginal {Θ X : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μHat : ProbabilityMeasure (X × Θ)) {f : X → ℝ}
    (hf : AEStronglyMeasurable f (fstMarginal μHat : Measure X)) :
    ∫ x, f x ∂(fstMarginal μHat : Measure X) = ∫ p, f p.1 ∂(μHat : Measure (X × Θ)) := by
  rw [coe_fstMarginal, Measure.fst, integral_map measurable_fst.aemeasurable hf]

variable {Θ X : Type*} [MeasurableSpace X] [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Conditional Markov kernel disintegrating $\hat{\mu} \in \mathscr{M}_1(X \times \Theta)$ along
$\pi_X : X \times \Theta \to X$. -/
noncomputable def fstCondKernel (μHat : ProbabilityMeasure (X × Θ)) : Kernel X Θ :=
  have : Nonempty Θ := μHat.nonempty.map Prod.snd; (μHat : Measure (X × Θ)).condKernel

theorem fstCondKernel_def (μHat : ProbabilityMeasure (X × Θ)) :
    fstCondKernel μHat = (have : Nonempty Θ := μHat.nonempty.map Prod.snd
      (μHat : Measure (X × Θ)).condKernel) := by rfl

/-- `fstCondKernel μHat` is a Markov kernel from $X$ to $\Theta$. -/
instance instIsMarkovKernelFstCondKernel (μHat : ProbabilityMeasure (X × Θ)) :
    IsMarkovKernel (fstCondKernel μHat) := by
  have : Nonempty Θ := μHat.nonempty.map Prod.snd; rw [fstCondKernel_def]; infer_instance

/-- Product disintegration identity `(fstMarginal μHat) ⊗ₘ fstCondKernel μHat = μHat`. -/
@[grind =]
theorem compProd_fstMarginal_fstCondKernel (μHat : ProbabilityMeasure (X × Θ)) :
    (fstMarginal μHat : Measure X) ⊗ₘ fstCondKernel μHat = (μHat : Measure (X × Θ)) := by
  have : Nonempty Θ := μHat.nonempty.map Prod.snd
  rw [coe_fstMarginal, fstCondKernel_def, Measure.disintegrate]

/-- Iterated Bochner integral decomposition for product disintegration on $X \times \Theta$. -/
theorem integral_fstCondKernel (μHat : ProbabilityMeasure (X × Θ)) {F : X × Θ → ℝ}
    (hF : Integrable F (μHat : Measure (X × Θ))) :
    ∫ p, F p ∂(μHat : Measure (X × Θ)) =
      ∫ x, (∫ θ, F (x, θ) ∂fstCondKernel μHat x) ∂(fstMarginal μHat : Measure X) := by
  conv_lhs => rw [← compProd_fstMarginal_fstCondKernel μHat]
  rw [← compProd_fstMarginal_fstCondKernel μHat] at hF; exact Measure.integral_compProd hF

/-- Iterated Lebesgue integral decomposition for product disintegration on $X \times \Theta$. -/
theorem lintegral_fstCondKernel (μHat : ProbabilityMeasure (X × Θ)) {F : X × Θ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂(μHat : Measure (X × Θ)) =
      ∫⁻ x, (∫⁻ θ, F (x, θ) ∂fstCondKernel μHat x) ∂(fstMarginal μHat : Measure X) := by
  conv_lhs => rw [← compProd_fstMarginal_fstCondKernel μHat]; exact Measure.lintegral_compProd hF

/-- Almost-everywhere uniqueness of `fstCondKernel μHat`. -/
theorem ae_eq_fstCondKernel_of_compProd_eq (μHat : ProbabilityMeasure (X × Θ))
    {κ : Kernel X Θ} [IsFiniteKernel κ]
    (hκ : (fstMarginal μHat : Measure X) ⊗ₘ κ = (μHat : Measure (X × Θ))) :
    κ =ᵐ[(fstMarginal μHat : Measure X)] fstCondKernel μHat := by
  have : Nonempty Θ := μHat.nonempty.map Prod.snd
  exact Kernel.ae_eq_of_compProd_eq (hκ.trans (compProd_fstMarginal_fstCondKernel μHat).symm)

end ProductProjection

end Disintegration

end Papers.arxiv_2211_04919
