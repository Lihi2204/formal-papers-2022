module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.Nonlinearity
public import Papers.arxiv_2212_03585.SemigroupGeneration

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Semigroups.Duhamel
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Orbit.Algebra
import TauCeti.Analysis.Semigroups.Orbit.Continuity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Solution Concepts, Total Energy Functional, and Energy Dissipation (Lemma 3.3)

This module defines mild and strong solutions of the abstract semilinear Cauchy problem
`\eqref{3:1}`, defines the total nonlinear energy functional `E(t)` (`\eqref{3:17}`), establishes
its coercivity bound `E(t) ≥ (1/2) ‖U(t)‖_ℋ²` (`\eqref{3:23-2}`) and continuity on `ℋ`, proves
that every strong solution is a mild solution, and proves Lemma 3.3 (`\label{L:3:3}`,
`\eqref{3:20}`): along strong solutions under closed `\eqref{3:4}`, the energy is
non-increasing with `C_E ≥ 0` (`energy_hasDerivWithinAt_le`), and under strict
`τ μ₂ < η < τ (2 μ₁ - μ₂)` (`energy_hasDerivWithinAt_strict_le`), `C_E > 0`.

## Main declarations

* `IsPorousElasticMildSolutionOn`, `IsPorousElasticMildSolution`: mild solution to `\eqref{3:1}`
  (Definition, Section 2).
* `IsPorousElasticStrongSolution`: strong solution to `\eqref{3:1}` (Theorem 3.1(iii)).
* `porousElasticEnergy`: total energy functional `E(U)` from `\eqref{3:17}`.
* `half_norm_sq_le_energy`: energy lower bound `\eqref{3:23-2}`.
* `continuous_porousElasticEnergy`: continuity of `E` on `ℋ`.
* `energy_hasDerivWithinAt_le`, `energy_hasDerivWithinAt_strict_le`: Lemma 3.3 (`\label{L:3:3}`,
  `\eqref{3:20}`).
* `energy_le_initial_of_strong`: energy monotonicity `\eqref{3:23-1}` along strong solutions.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: Definition of mild solution (`\eqref{3:1}`), `\eqref{3:17}` (`porousElasticEnergy`).
  - Section 3: Lemma 3.3 `\label{L:3:3}` (`energy_hasDerivWithinAt_le`,
    `energy_hasDerivWithinAt_strict_le`, `\eqref{3:20}`),
    Remark 1 (`\eqref{3:23-1}`–`\eqref{3:23-2}`).

## Formalization Notes

* Lemma 3.3 `\label{L:3:3}` (`\eqref{3:20}`, lines 418–452): literal `∃ C_E > 0` fails under
  closed `\eqref{3:4}` when `μ₁ = μ₂` or `η ∈ {τ μ₂, τ (2 μ₁ - μ₂)}` (disproved in
  `Errata.lean` by `erratum_3_20_endpoint_not_strictly_coercive`). Repaired here via
  `energy_hasDerivWithinAt_le` (`C_E ≥ 0` on closed `\eqref{3:4}`) and
  `energy_hasDerivWithinAt_strict_le` (`C_E > 0` on open `τ μ₂ < η < τ (2 μ₁ - μ₂)`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalEE : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Section 1: Mild and strong solutions of the abstract Cauchy problem `\eqref{3:1}` -/

/-- A function `U : ℝ → ℋ` is a **mild solution** to `\eqref{3:1}` on `[0, T]` with initial datum
`U₀ ∈ ℋ` if `U` is continuous on `[0, T]`, `U(0) = U₀`, and `U` satisfies Duhamel's formula
`U(t) = S(t) U₀ + ∫₀ᵗ S(t - s) ℱ(U(s)) ds` for all `0 ≤ t ≤ T` (Definition, Section 2). -/
def IsPorousElasticMildSolutionOn {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η))
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η) (T : ℝ)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
  U 0 = U₀ ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ T →
    U t = S.realOperator t U₀ +
      ∫ s in (0 : ℝ)..t,
        S.realOperator (t - s) (porousElasticNonlinearity ρ μ J δ ξ b η f (U s))

@[simp]
theorem isPorousElasticMildSolutionOn_iff {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η))
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η) (T : ℝ)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) :
    IsPorousElasticMildSolutionOn S f U₀ T U ↔
      ContinuousOn U (Icc 0 T) ∧
      U 0 = U₀ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ T →
        U t = S.realOperator t U₀ +
          ∫ s in (0 : ℝ)..t,
            S.realOperator (t - s) (porousElasticNonlinearity ρ μ J δ ξ b η f (U s)) :=
  by rw [IsPorousElasticMildSolutionOn]

/-- A function `U : ℝ → ℋ` is a **global mild solution** to `\eqref{3:1}` on `[0, ∞)` with initial
datum `U₀ ∈ ℋ` if `U` is continuous on `[0, ∞)`, `U(0) = U₀`, and `U` satisfies Duhamel's formula
for all `t ≥ 0` (Theorem 3.1(i)). -/
def IsPorousElasticMildSolution {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η))
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) : Prop :=
  ContinuousOn U (Ici 0) ∧
  U 0 = U₀ ∧
  ∀ t : ℝ, 0 ≤ t →
    U t = S.realOperator t U₀ +
      ∫ s in (0 : ℝ)..t,
        S.realOperator (t - s) (porousElasticNonlinearity ρ μ J δ ξ b η f (U s))

@[simp]
theorem isPorousElasticMildSolution_iff {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η))
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) :
    IsPorousElasticMildSolution S f U₀ U ↔
      ContinuousOn U (Ici 0) ∧
      U 0 = U₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        U t = S.realOperator t U₀ +
          ∫ s in (0 : ℝ)..t,
            S.realOperator (t - s) (porousElasticNonlinearity ρ μ J δ ξ b η f (U s)) :=
  by rw [IsPorousElasticMildSolution]

theorem IsPorousElasticMildSolution.isMildSolutionOn {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    {S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    {f : ℝ → ℝ} {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticMildSolution S f U₀ U) (T : ℝ) :
    IsPorousElasticMildSolutionOn S f U₀ T U :=
  ⟨hU.1.mono Icc_subset_Ici_self, hU.2.1, fun t ht _ => hU.2.2 t ht⟩

/-- A function `U : ℝ → ℋ` is a **strong solution** to `\eqref{3:1}` on `[0, ∞)` with initial
datum `U₀ ∈ D(𝒜)` if `U` is continuous on `[0, ∞)`, `U(0) = U₀`, and `U` admits a continuous
derivative `U'` on `[0, ∞)` with `U(t) ∈ D(𝒜)` and `U'(t) = 𝒜 U(t) + ℱ(U(t))` for all `t ≥ 0`
(Pazy Definition 4.2.1 / Theorem 6.1.5; Theorem 3.1(iii)). -/
def IsPorousElasticStrongSolution {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) : Prop :=
  ContinuousOn U (Ici 0) ∧
  U 0 = U₀ ∧
  ∃ U' : ℝ → EnergySpace ρ μ J δ ξ b η,
    ContinuousOn U' (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      ∃ hU : U t ∈ operatorDomain ρ μ J δ ξ b η,
        HasDerivWithinAt U (U' t) (Ici 0) t ∧
        U' t = porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hU⟩ +
          porousElasticNonlinearity ρ μ J δ ξ b η f (U t)

@[simp]
theorem isPorousElasticStrongSolution_iff {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (f : ℝ → ℝ) (U₀ : EnergySpace ρ μ J δ ξ b η)
    (U : ℝ → EnergySpace ρ μ J δ ξ b η) :
    IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ↔
      ContinuousOn U (Ici 0) ∧
      U 0 = U₀ ∧
      ∃ U' : ℝ → EnergySpace ρ μ J δ ξ b η,
        ContinuousOn U' (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          ∃ hU : U t ∈ operatorDomain ρ μ J δ ξ b η,
            HasDerivWithinAt U (U' t) (Ici 0) t ∧
            U' t = porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hU⟩ +
              porousElasticNonlinearity ρ μ J δ ξ b η f (U t) :=
  by rw [IsPorousElasticStrongSolution]

/-- Continuity of `s ↦ S(t - s) g(s)` on `Icc 0 t` when `g` is continuous on `Icc 0 t`. -/
theorem continuousOn_realOperator_sub_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X) {g : ℝ → X} {t : ℝ}
    (hg : ContinuousOn g (Icc 0 t)) :
    ContinuousOn (fun s => S.realOperator (t - s) (g s)) (Icc 0 t) := by
  rw [continuousOn_iff_continuous_domRestrict] at hg ⊢
  let K := Icc (0 : ℝ) t
  have h1 : Continuous (fun p : K × K => S.realOperator (t - (p.1 : ℝ)) (g (p.2 : ℝ))) := by
    rw [continuous_iff_continuousAt]
    intro ⟨s₁, s₂⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have horb : ContinuousAt (fun r : ℝ => S.realOperator r (g (s₂ : ℝ))) (t - (s₁ : ℝ)) :=
      (S.continuous_realOperator_apply (g (s₂ : ℝ))).continuousAt
    rw [Metric.continuousAt_iff] at horb
    obtain ⟨δ₁, hδ₁, h1'⟩ := horb (ε / 2) (half_pos hε)
    have hg_at : ContinuousAt (fun q : K => g (q : ℝ)) s₂ := hg.continuousAt
    rw [Metric.continuousAt_iff] at hg_at
    obtain ⟨δ₂, hδ₂, h2'⟩ := hg_at (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨r₁, r₂⟩ hr => ?_⟩
    have hr1 : dist (t - (r₁ : ℝ)) (t - (s₁ : ℝ)) < δ₁ := by
      have hd : dist r₁ s₁ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (hr.trans_le (min_le_left _ _))
      calc dist (t - (r₁ : ℝ)) (t - (s₁ : ℝ)) = |(s₁ : ℝ) - r₁| := by
            rw [Real.dist_eq]; ring_nf
        _ = dist r₁ s₁ := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        _ < δ₁ := hd
    have hr2 : dist r₂ s₂ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (hr.trans_le (min_le_right _ _))
    have ha := h1' hr1
    have hb := h2' hr2
    rw [dist_eq_norm] at ha hb ⊢
    have hsplit : S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ)) -
        S.realOperator (t - (s₁ : ℝ)) (g (s₂ : ℝ)) =
        S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ) - g (s₂ : ℝ)) +
        (S.realOperator (t - (r₁ : ℝ)) (g (s₂ : ℝ)) -
          S.realOperator (t - (s₁ : ℝ)) (g (s₂ : ℝ))) := by
      rw [map_sub]; abel
    have hcon : ‖S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ) - g (s₂ : ℝ))‖ ≤
        ‖g (r₂ : ℝ) - g (s₂ : ℝ)‖ := by
      calc ‖S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ) - g (s₂ : ℝ))‖
          ≤ ‖S.realOperator (t - (r₁ : ℝ))‖ * ‖g (r₂ : ℝ) - g (s₂ : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖g (r₂ : ℝ) - g (s₂ : ℝ)‖ :=
            mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)
        _ = ‖g (r₂ : ℝ) - g (s₂ : ℝ)‖ := one_mul _
    calc ‖S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ)) -
          S.realOperator (t - (s₁ : ℝ)) (g (s₂ : ℝ))‖
        ≤ ‖S.realOperator (t - (r₁ : ℝ)) (g (r₂ : ℝ) - g (s₂ : ℝ))‖ +
            ‖S.realOperator (t - (r₁ : ℝ)) (g (s₂ : ℝ)) -
              S.realOperator (t - (s₁ : ℝ)) (g (s₂ : ℝ))‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖g (r₂ : ℝ) - g (s₂ : ℝ)‖ +
            ‖S.realOperator (t - (r₁ : ℝ)) (g (s₂ : ℝ)) -
              S.realOperator (t - (s₁ : ℝ)) (g (s₂ : ℝ))‖ :=
          add_le_add hcon le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hb ha
      _ = ε := add_halves ε
  exact h1.comp (continuous_id.prodMk continuous_id)

/-! ### Section 2: Total energy functional `E(U)` (`\eqref{3:17}`) -/

/-- **Total energy functional `E(U)` defined in `\eqref{3:17}`**:
`E(u, v, φ, ψ, z) = (1/2) ‖U‖_ℋ² + ∫₀¹ \hat{f}(φ(x)) dx`. -/
def porousElasticEnergy (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) : ℝ :=
  (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState +
    ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)

theorem porousElasticEnergy_def (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    porousElasticEnergy ρ μ J δ ξ b η f U =
      (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState +
        ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x) :=
  by rw [porousElasticEnergy]

/-- Explicit integral formula `\eqref{3:17}` for `porousElasticEnergy`. -/
theorem porousElasticEnergy_eq_integral (ρ μ J δ ξ b η : ℝ) (f : ℝ → ℝ)
    (U : EnergySpace ρ μ J δ ξ b η) :
    porousElasticEnergy ρ μ J δ ξ b η f U =
      (1 / 2 : ℝ) *
        ((∫ x in Ioo (0 : ℝ) 1,
          (ρ * (U.toState.2.1 x) ^ 2 + J * (U.toState.2.2.2.1 x) ^ 2 +
            δ * (h10Deriv U.toState.2.2.1 x) ^ 2 + μ * (h10Deriv U.toState.1 x) ^ 2 +
            2 * b * h10Deriv U.toState.1 x * h10Val U.toState.2.2.1 x +
            ξ * (h10Val U.toState.2.2.1 x) ^ 2)) +
        η * ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure) +
      ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x) := by
  rcases U with ⟨⟨u, v, phi, psi, z⟩⟩
  rw [porousElasticEnergy, energyNormSq_eq]

/-- **Energy lower bound `\eqref{3:23-2}`**: under `\eqref{2:2}`, `(1/2) ‖U‖_ℋ² ≤ E(U)`. -/
theorem half_norm_sq_le_energy {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityPotential f) (U : EnergySpace ρ μ J δ ξ b η) :
    (1 / 2 : ℝ) * ‖U‖ ^ 2 ≤ porousElasticEnergy ρ μ J δ ξ b η f U := by
  rw [porousElasticEnergy, EnergySpace.norm_sq_eq]
  have hint : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x) :=
    integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf (h10Val U.toState.2.2.1 x)).1
  linarith

/-- Non-negativity of `porousElasticEnergy` under `\eqref{2:2}`. -/
theorem porousElasticEnergy_nonneg {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityPotential f) (U : EnergySpace ρ μ J δ ξ b η) :
    0 ≤ porousElasticEnergy ρ μ J δ ξ b η f U := by
  have h1 := half_norm_sq_le_energy (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b)
    (η := η) hf U
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖U‖ ^ 2 := by positivity
  exact h2.trans h1

/-- Potential bound `|\hat{f}(x) - \hat{f}(y)| ≤ M_f |x - y|` on `[-R, R]`. -/
private lemma abs_nonlinearityPotential_sub_le {f : ℝ → ℝ} {k₀ θ R : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (hR : 0 ≤ R) {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |nonlinearityPotential f x - nonlinearityPotential f y| ≤
      (2 * k₀ * R ^ (θ + 1) + |f 0|) * |x - y| := by
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  obtain ⟨hk₀, hθ, hlip⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  have hsub : nonlinearityPotential f x - nonlinearityPotential f y = ∫ s in y..x, f s := by
    simp only [nonlinearityPotential_eq]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 y) (hcont.intervalIntegrable (μ := volume) y x)
    linarith
  rw [hsub]
  have hbnd : ∀ s ∈ uIcc y x, ‖f s‖ ≤ 2 * k₀ * R ^ (θ + 1) + |f 0| := by
    intro s hs
    have hs_abs : |s| ≤ R := by
      rcases le_total y x with hyx | hxy
      · rw [uIcc_of_le hyx] at hs
        exact abs_le.mpr ⟨(abs_le.mp hy).1.trans hs.1, hs.2.trans (abs_le.mp hx).2⟩
      · rw [uIcc_of_ge hxy] at hs
        exact abs_le.mpr ⟨(abs_le.mp hx).1.trans hs.1, hs.2.trans (abs_le.mp hy).2⟩
    rw [Real.norm_eq_abs]
    have h0 : |f s - f 0| ≤ k₀ * (|s| ^ θ + |0| ^ θ) * |s - 0| := hlip s 0
    rw [abs_zero, Real.zero_rpow hθ.ne', add_zero, sub_zero] at h0
    have hp1 : |s| ^ θ ≤ R ^ θ := Real.rpow_le_rpow (abs_nonneg _) hs_abs hθ.le
    have hp2 : |s| ^ θ * |s| ≤ R ^ θ * R :=
      mul_le_mul hp1 hs_abs (abs_nonneg _) (Real.rpow_nonneg hR _)
    have hrpow : R ^ θ * R = R ^ (θ + 1) := by
      rw [Real.rpow_add_one' hR (by positivity)]
    have htri : |f s| ≤ |f s - f 0| + |f 0| := by
      calc |f s| = |(f s - f 0) + f 0| := by ring_nf
        _ ≤ |f s - f 0| + |f 0| := abs_add_le _ _
    nlinarith [abs_nonneg (f s - f 0)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => hbnd s (uIoc_subset_uIcc hs))
  rw [Real.norm_eq_abs] at hint
  exact hint

/-- Continuity of the total energy `E` on the Hilbert space `ℋ` under `\eqref{2:1}`. -/
theorem continuous_porousElasticEnergy {ρ μ J δ ξ b η k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) :
    Continuous (porousElasticEnergy ρ μ J δ ξ b η f) := by
  have hρ : 0 < ρ := Fact.out
  have hμ : 0 < μ := Fact.out
  have hJ : 0 < J := Fact.out
  have hδ : 0 < δ := Fact.out
  have hξ : 0 < ξ := Fact.out
  have hη : 0 < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  rw [continuous_iff_continuousAt]
  intro U₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := (‖U₀‖ + 1) / Real.sqrt c₁
  have hR : 0 ≤ R := by positivity
  set M_f : ℝ := 2 * k₀ * R ^ (θ + 1) + |f 0|
  have hMf : 0 ≤ M_f := by
    obtain ⟨hk₀, _, _⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
    positivity
  have hquad_cont : ContinuousAt (fun U : EnergySpace ρ μ J δ ξ b η =>
      (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState) U₀ := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η =>
        (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState) =
        fun U => (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
      ext U; rw [EnergySpace.norm_sq_eq]
    rw [heq]
    fun_prop
  rw [Metric.continuousAt_iff] at hquad_cont
  obtain ⟨δ₁, hδ₁, hq_bound⟩ := hquad_cont (ε / 2) (half_pos hε)
  set C_lip : ℝ := (M_f + 1) / Real.sqrt c₁
  have hClip : 0 < C_lip := by positivity
  set δ₂ : ℝ := (ε / 2) / C_lip
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ (by positivity)), fun U hU => ?_⟩
  have hU1 : ‖U - U₀‖ < 1 := by
    rw [dist_eq_norm] at hU; exact lt_of_lt_of_le hU (min_le_left _ _)
  have hUδ₁ : dist U U₀ < δ₁ :=
    lt_of_lt_of_le hU (le_trans (min_le_right _ _) (min_le_left _ _))
  have hUδ₂ : ‖U - U₀‖ < δ₂ := by
    rw [dist_eq_norm] at hU
    exact lt_of_lt_of_le hU (le_trans (min_le_right _ _) (min_le_right _ _))
  have hphi_le : ∀ W : EnergySpace ρ μ J δ ξ b η,
      ‖h10Deriv W.toState.2.2.1‖ ≤ ‖W‖ / Real.sqrt c₁ := by
    intro W
    have h1 := (hbnd W.toState).1
    rw [← EnergySpace.norm_sq_eq] at h1
    have h2 : ‖h10Deriv W.toState.2.2.1‖ ^ 2 ≤ ‖W.toState.2.2.1‖ ^ 2 := by
      have h := h10_norm_sq_eq W.toState.2.2.1
      linarith [sq_nonneg ‖h10Val W.toState.2.2.1‖]
    have h3 : c₁ * ‖h10Deriv W.toState.2.2.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.1‖,
        sq_nonneg ‖W.toState.2.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
    have h4 : (Real.sqrt c₁ * ‖h10Deriv W.toState.2.2.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h3
    have h5 : Real.sqrt c₁ * ‖h10Deriv W.toState.2.2.1‖ ≤ ‖W‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h4
    exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h5
  have hφ₀R : ‖h10Deriv U₀.toState.2.2.1‖ ≤ R := by
    calc ‖h10Deriv U₀.toState.2.2.1‖ ≤ ‖U₀‖ / Real.sqrt c₁ := hphi_le U₀
      _ ≤ (‖U₀‖ + 1) / Real.sqrt c₁ := by gcongr; linarith
  have hφR : ‖h10Deriv U.toState.2.2.1‖ ≤ R := by
    have hUn : ‖U‖ ≤ ‖U₀‖ + 1 := by
      calc ‖U‖ = ‖U₀ + (U - U₀)‖ := by congr 1; abel
        _ ≤ ‖U₀‖ + ‖U - U₀‖ := norm_add_le _ _
        _ ≤ ‖U₀‖ + 1 := by linarith
    calc ‖h10Deriv U.toState.2.2.1‖ ≤ ‖U‖ / Real.sqrt c₁ := hphi_le U
      _ ≤ (‖U₀‖ + 1) / Real.sqrt c₁ := by gcongr
  have hdiff_phi : ‖h10Deriv (U - U₀).toState.2.2.1‖ ≤ ‖U - U₀‖ / Real.sqrt c₁ :=
    hphi_le (U - U₀)
  have hint_diff :
      |(∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
        (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))| ≤
      M_f * (‖U - U₀‖ / Real.sqrt c₁) := by
    have hi1 : Integrable (fun x => nonlinearityPotential f (h10Val U.toState.2.2.1 x))
        unitIntervalMeasure := by
      have hpc : Continuous (fun x => nonlinearityPotential f x) := by
        simp only [nonlinearityPotential_eq]
        exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
      set B : ℝ := ‖h10Deriv U.toState.2.2.1‖
      obtain ⟨y₀, _, hmax⟩ := (isCompact_Icc (a := -B) (b := B)).exists_isMaxOn
        ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩ hpc.norm.continuousOn
      refine (integrable_const ‖nonlinearityPotential f y₀‖).mono'
        (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv U.toState.2.2.1] with x hx
      exact hmax (abs_le.mp hx)
    have hi2 : Integrable (fun x => nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))
        unitIntervalMeasure := by
      have hpc : Continuous (fun x => nonlinearityPotential f x) := by
        simp only [nonlinearityPotential_eq]
        exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
      set B : ℝ := ‖h10Deriv U₀.toState.2.2.1‖
      obtain ⟨y₀, _, hmax⟩ := (isCompact_Icc (a := -B) (b := B)).exists_isMaxOn
        ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩ hpc.norm.continuousOn
      refine (integrable_const ‖nonlinearityPotential f y₀‖).mono'
        (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv U₀.toState.2.2.1] with x hx
      exact hmax (abs_le.mp hx)
    have hidiff : (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
        (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x)) =
        ∫ x in Ioo (0 : ℝ) 1,
          (nonlinearityPotential f (h10Val U.toState.2.2.1 x) -
            nonlinearityPotential f (h10Val U₀.toState.2.2.1 x)) :=
      (integral_sub hi1 hi2).symm
    rw [hidiff]
    have hae : ∀ᵐ x ∂unitIntervalMeasure,
        ‖nonlinearityPotential f (h10Val U.toState.2.2.1 x) -
          nonlinearityPotential f (h10Val U₀.toState.2.2.1 x)‖ ≤
        M_f * |h10Val (U - U₀).toState.2.2.1 x| := by
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv U.toState.2.2.1,
        ae_abs_h10Val_le_norm_h10Deriv U₀.toState.2.2.1,
        Lp.coeFn_sub (h10Val U.toState.2.2.1) (h10Val U₀.toState.2.2.1)] with x h1 h2 hsub
      rw [Real.norm_eq_abs]
      have hst : (U - U₀).toState.2.2.1 = U.toState.2.2.1 - U₀.toState.2.2.1 := by
        rw [EnergySpace.toState_sub]; rfl
      rw [hst, h10Val_sub, hsub, Pi.sub_apply]
      exact abs_nonlinearityPotential_sub_le hf hR (h1.trans hφR) (h2.trans hφ₀R)
    have hi_abs : Integrable (fun x => M_f * |h10Val (U - U₀).toState.2.2.1 x|)
        unitIntervalMeasure :=
      ((Lp.memLp (h10Val (U - U₀).toState.2.2.1)).integrable (by norm_num)).norm.const_mul M_f
    calc |∫ x in Ioo (0 : ℝ) 1,
          (nonlinearityPotential f (h10Val U.toState.2.2.1 x) -
            nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))|
        ≤ ∫ x in Ioo (0 : ℝ) 1,
            ‖nonlinearityPotential f (h10Val U.toState.2.2.1 x) -
              nonlinearityPotential f (h10Val U₀.toState.2.2.1 x)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, M_f * |h10Val (U - U₀).toState.2.2.1 x| :=
          integral_mono_ae (hi1.sub hi2).norm hi_abs hae
      _ = M_f * ∫ x in Ioo (0 : ℝ) 1, |h10Val (U - U₀).toState.2.2.1 x| :=
          integral_const_mul M_f _
      _ ≤ M_f * ‖h10Deriv (U - U₀).toState.2.2.1‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hMf
          have hae2 : ∀ᵐ x ∂unitIntervalMeasure,
              |h10Val (U - U₀).toState.2.2.1 x| ≤ ‖h10Deriv (U - U₀).toState.2.2.1‖ :=
            ae_abs_h10Val_le_norm_h10Deriv _
          calc ∫ x in Ioo (0 : ℝ) 1, |h10Val (U - U₀).toState.2.2.1 x|
              ≤ ∫ _ in Ioo (0 : ℝ) 1, ‖h10Deriv (U - U₀).toState.2.2.1‖ :=
                integral_mono_ae
                  ((Lp.memLp (h10Val (U - U₀).toState.2.2.1)).integrable (by norm_num)).norm
                  (integrable_const _) hae2
            _ = ‖h10Deriv (U - U₀).toState.2.2.1‖ := by
                rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]
      _ ≤ M_f * (‖U - U₀‖ / Real.sqrt c₁) :=
          mul_le_mul_of_nonneg_left hdiff_phi hMf
  have hpot_lt : M_f * (‖U - U₀‖ / Real.sqrt c₁) < ε / 2 := by
    have h1 : M_f * (‖U - U₀‖ / Real.sqrt c₁) ≤ C_lip * ‖U - U₀‖ := by
      dsimp only [C_lip]
      calc M_f * (‖U - U₀‖ / Real.sqrt c₁) = (M_f / Real.sqrt c₁) * ‖U - U₀‖ := by ring
        _ ≤ ((M_f + 1) / Real.sqrt c₁) * ‖U - U₀‖ := by
            gcongr; linarith
    have h2 : C_lip * ‖U - U₀‖ < ε / 2 := by
      calc C_lip * ‖U - U₀‖ < C_lip * δ₂ := mul_lt_mul_of_pos_left hUδ₂ hClip
        _ = ε / 2 := by dsimp only [δ₂]; field_simp [hClip.ne']
    exact h1.trans_lt h2
  have hqb := hq_bound hUδ₁
  rw [Real.dist_eq] at hqb
  rw [dist_eq_norm, Real.norm_eq_abs]
  simp only [porousElasticEnergy]
  have htri : |((1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState +
      ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
      ((1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U₀.toState +
      ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))| ≤
      |(1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState -
        (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U₀.toState| +
      |(∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
        (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))| := by
    calc |((1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState +
          ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
          ((1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U₀.toState +
          ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x))|
        = |((1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U.toState -
            (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η U₀.toState) +
            ((∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) -
            (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U₀.toState.2.2.1 x)))| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith [hqb, hint_diff, hpot_lt]

/-! ### Section 3: Time derivative of total energy and Lemma 3.3 (`\label{L:3:3}`) -/

/-- Time derivative of the nonlinear potential integral `t ↦ ∫₀¹ \hat{f}(φ(t, x)) dx` along a
differentiable curve `φ : ℝ → H¹₀(0, 1)`. -/
theorem hasDerivWithinAt_integral_nonlinearityPotential {f : ℝ → ℝ} {k₀ θ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ)
    {φ : ℝ → H10Space} {φ' : H10Space} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' (Ici 0) t) :
    HasDerivWithinAt
      (fun s => ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ s) x))
      (⟪compH10L2 f (φ t), h10Val φ'⟫_ℝ) (Ici 0) t := by
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  obtain ⟨hk₀, hθ, hlip⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hφ_lim : Tendsto (fun s => (s - t)⁻¹ • (φ s - φ t)) (𝓝[Ici 0 \ {t}] t) (𝓝 φ') := by
    refine (hasDerivWithinAt_iff_tendsto_slope.mp hφ).congr fun s => ?_
    rw [slope_def_module]
  have hφ_cont : ContinuousWithinAt φ (Ici 0) t := hφ.continuousWithinAt
  have hnhds : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, ‖φ s - φ t‖ ≤ 1 := by
    have h1 : ∀ᶠ s in 𝓝[Ici 0] t, dist (φ s) (φ t) < 1 :=
      Metric.tendsto_nhds.mp hφ_cont.tendsto 1 zero_lt_one
    filter_upwards [nhdsWithin_mono t sdiff_subset h1] with s hs
    rw [dist_eq_norm] at hs; exact hs.le
  set R : ℝ := ‖h10Deriv (φ t)‖ + 1
  have hR : 0 ≤ R := by positivity
  set L : ℝ := 2 * k₀ * R ^ θ
  have hL : 0 ≤ L := by positivity
  have hint_pot : ∀ w : H10Space,
      Integrable (fun x => nonlinearityPotential f (h10Val w x)) unitIntervalMeasure := by
    intro w
    have hpc : Continuous (fun x => nonlinearityPotential f x) := by
      simp only [nonlinearityPotential_eq]
      exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
    obtain ⟨y₀, _, hmax⟩ :=
      (isCompact_Icc (a := -‖h10Deriv w‖) (b := ‖h10Deriv w‖)).exists_isMaxOn
        ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩ hpc.norm.continuousOn
    refine (integrable_const ‖nonlinearityPotential f y₀‖).mono'
      (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv w] with x hx
    exact hmax (abs_le.mp hx)
  have hrem_bound : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t,
      |slope (fun r => ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ r) x)) t s -
        ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ| ≤
      (L / 2) * |s - t| * ‖(s - t)⁻¹ • (φ s - φ t)‖ ^ 2 := by
    filter_upwards [hnhds, self_mem_nhdsWithin] with s hs_norm hs_mem
    have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs_mem.2
    have hφs_R : ‖h10Deriv (φ s)‖ ≤ R := by
      have hd : ‖h10Deriv (φ s - φ t)‖ ≤ 1 := by
        have h := h10_norm_sq_eq (φ s - φ t)
        have hsq : ‖φ s - φ t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (φ s - φ t)]
        exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one
          (by nlinarith [sq_nonneg ‖h10Val (φ s - φ t)‖])
      calc ‖h10Deriv (φ s)‖ = ‖h10Deriv (φ t) + h10Deriv (φ s - φ t)‖ := by
            rw [← h10Deriv_add, add_sub_cancel]
        _ ≤ ‖h10Deriv (φ t)‖ + ‖h10Deriv (φ s - φ t)‖ := norm_add_le _ _
        _ ≤ ‖h10Deriv (φ t)‖ + 1 := by linarith
    have hφt_R : ‖h10Deriv (φ t)‖ ≤ R := by dsimp only [R]; linarith
    have hae_tay : ∀ᵐ x ∂unitIntervalMeasure,
        |nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
          f (h10Val (φ t) x) * h10Val (φ s - φ t) x| ≤
        (L / 2) * (h10Val (φ s - φ t) x) ^ 2 := by
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv (φ s),
        ae_abs_h10Val_le_norm_h10Deriv (φ t),
        Lp.coeFn_sub (h10Val (φ s)) (h10Val (φ t))] with x hxs hxt hsub
      set a : ℝ := h10Val (φ t) x
      set b' : ℝ := h10Val (φ s) x
      have hab : h10Val (φ s - φ t) x = b' - a := by rw [h10Val_sub, hsub, Pi.sub_apply]
      rw [hab]
      have haR : |a| ≤ R := hxt.trans hφt_R
      have hbR : |b'| ≤ R := hxs.trans hφs_R
      have hpot_sub : nonlinearityPotential f b' - nonlinearityPotential f a - f a * (b' - a) =
          ∫ r in a..b', (f r - f a) := by
        have h1 : nonlinearityPotential f b' - nonlinearityPotential f a = ∫ r in a..b', f r := by
          simp only [nonlinearityPotential_eq]
          have h := intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (μ := volume) 0 a)
            (hcont.intervalIntegrable (μ := volume) a b')
          linarith
        have h2 : ∫ _ in a..b', f a = f a * (b' - a) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [h1, ← h2, ← intervalIntegral.integral_sub (hcont.intervalIntegrable a b')
          intervalIntegrable_const]
      rw [hpot_sub]
      have hsub_var : (∫ r in a..b', (f r - f a)) =
          (b' - a) * ∫ u in (0 : ℝ)..1, (f (a + u * (b' - a)) - f a) := by
        by_cases hba : b' - a = 0
        · simp [sub_eq_zero.mp hba]
        · have h' := intervalIntegral.integral_comp_mul_add (fun r => f r - f a)
            (a := 0) (b := 1) hba a
          simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at h'
          have hlim : (b' - a) + a = b' := sub_add_cancel b' a
          have hcomm : (∫ u in (0 : ℝ)..1, f ((b' - a) * u + a) - f a) =
              ∫ u in (0 : ℝ)..1, (f (a + u * (b' - a)) - f a) :=
            intervalIntegral.integral_congr fun u _ => by ring_nf
          rw [hlim, hcomm] at h'
          have hmul := congrArg ((b' - a) * ·) h'
          rw [← mul_assoc, mul_inv_cancel₀ hba, one_mul] at hmul
          exact hmul.symm
      rw [hsub_var, abs_mul]
      have hu_bound : |∫ u in (0 : ℝ)..1, (f (a + u * (b' - a)) - f a)| ≤
          ∫ u in (0 : ℝ)..1, L * |b' - a| * u := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        have hi_l : IntegrableOn (fun u => f (a + u * (b' - a)) - f a) (Ioc 0 1) := by
          have hc : Continuous (fun u => f (a + u * (b' - a)) - f a) := by fun_prop
          exact hc.integrableOn_Ioc
        have hi_r : IntegrableOn (fun u => L * |b' - a| * u) (Ioc 0 1) := by
          have hc : Continuous (fun u => L * |b' - a| * u) := by fun_prop
          exact hc.integrableOn_Ioc
        calc |∫ u in Ioc (0 : ℝ) 1, (f (a + u * (b' - a)) - f a)|
            ≤ ∫ u in Ioc (0 : ℝ) 1, ‖f (a + u * (b' - a)) - f a‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ u in Ioc (0 : ℝ) 1, L * |b' - a| * u := by
              refine setIntegral_mono_on hi_l.norm hi_r measurableSet_Ioc fun u hu => ?_
              rw [Real.norm_eq_abs]
              have hu0 : 0 ≤ u := hu.1.le
              have hu1 : u ≤ 1 := hu.2
              have hpt_R : |a + u * (b' - a)| ≤ R := by
                have hconv : a + u * (b' - a) = (1 - u) * a + u * b' := by ring
                rw [hconv]
                calc |(1 - u) * a + u * b'| ≤ |(1 - u) * a| + |u * b'| := abs_add_le _ _
                  _ = (1 - u) * |a| + u * |b'| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
                  _ ≤ (1 - u) * R + u * R := by gcongr
                  _ = R := by ring
              have h0 := (nonlinearityGrowth_lipschitzOnWith_Icc hf hR).dist_le_mul
                (a + u * (b' - a)) (abs_le.mp hpt_R) a (abs_le.mp haR)
              rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul,
                abs_of_nonneg hu0] at h0
              have h0' : |f (a + u * (b' - a)) - f a| ≤ (2 * k₀ * R ^ θ) * (u * |b' - a|) := h0
              exact h0'.trans_eq (by dsimp only [L]; ring)
      have hu_eval : ∫ u in (0 : ℝ)..1, L * |b' - a| * u = L * |b' - a| * (1 / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
      rw [hu_eval] at hu_bound
      calc |b' - a| * |∫ u in (0 : ℝ)..1, (f (a + u * (b' - a)) - f a)|
          ≤ |b' - a| * (L * |b' - a| * (1 / 2)) :=
            mul_le_mul_of_nonneg_left hu_bound (abs_nonneg _)
        _ = (L / 2) * |b' - a| ^ 2 := by ring
        _ = (L / 2) * (b' - a) ^ 2 := by rw [sq_abs]
    have hinner_eq : ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ =
        (s - t)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, f (h10Val (φ t) x) * h10Val (φ s - φ t) x := by
      rw [h10Val_smul, real_inner_smul_right, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [compH10L2_ae_eq hcont (φ t)] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hslope_eq :
        slope (fun r => ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ r) x)) t s -
        ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ =
        (s - t)⁻¹ * ∫ x in Ioo (0 : ℝ) 1,
          (nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
            f (h10Val (φ t) x) * h10Val (φ s - φ t) x) := by
      rw [slope_def_field, hinner_eq, div_eq_inv_mul, ← mul_sub]
      congr 1
      have hi_f : Integrable (fun x => f (h10Val (φ t) x) * h10Val (φ s - φ t) x)
          unitIntervalMeasure :=
        ((memLp_compH10 hcont (φ t)).integrable_mul (Lp.memLp (h10Val (φ s - φ t))))
      calc (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ s) x)) -
            (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ t) x)) -
            (∫ x in Ioo (0 : ℝ) 1, f (h10Val (φ t) x) * h10Val (φ s - φ t) x)
          = (∫ x, (nonlinearityPotential f (h10Val (φ s) x) -
                nonlinearityPotential f (h10Val (φ t) x)) ∂unitIntervalMeasure) -
              (∫ x, f (h10Val (φ t) x) * h10Val (φ s - φ t) x ∂unitIntervalMeasure) := by
            rw [← unitIntervalMeasure_def, ← integral_sub (hint_pot (φ s)) (hint_pot (φ t))]
        _ = ∫ x in Ioo (0 : ℝ) 1,
              (nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
                f (h10Val (φ t) x) * h10Val (φ s - φ t) x) :=
            (integral_sub ((hint_pot (φ s)).sub (hint_pot (φ t))) hi_f).symm
    rw [hslope_eq, abs_mul, abs_inv]
    have hi_rem : Integrable
        (fun x => nonlinearityPotential f (h10Val (φ s) x) -
          nonlinearityPotential f (h10Val (φ t) x) -
          f (h10Val (φ t) x) * h10Val (φ s - φ t) x) unitIntervalMeasure :=
      ((hint_pot (φ s)).sub (hint_pot (φ t))).sub
        ((memLp_compH10 hcont (φ t)).integrable_mul (Lp.memLp (h10Val (φ s - φ t))))
    have hi_sq : Integrable (fun x => (L / 2) * (h10Val (φ s - φ t) x) ^ 2)
        unitIntervalMeasure := by
      have h1 : Integrable (fun x => (h10Val (φ s - φ t) x) ^ 2) unitIntervalMeasure := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (h10Val (φ s - φ t))).norm.integrable_sq
      exact h1.const_mul (L / 2)
    have hint_le : |∫ x in Ioo (0 : ℝ) 1,
        (nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
          f (h10Val (φ t) x) * h10Val (φ s - φ t) x)| ≤
        (L / 2) * ‖φ s - φ t‖ ^ 2 := by
      calc |∫ x in Ioo (0 : ℝ) 1,
            (nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
              f (h10Val (φ t) x) * h10Val (φ s - φ t) x)|
          ≤ ∫ x in Ioo (0 : ℝ) 1,
              ‖nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
                f (h10Val (φ t) x) * h10Val (φ s - φ t) x‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioo (0 : ℝ) 1, (L / 2) * (h10Val (φ s - φ t) x) ^ 2 :=
            integral_mono_ae hi_rem.norm hi_sq
              (by filter_upwards [hae_tay] with x hx; rwa [Real.norm_eq_abs])
        _ = (L / 2) * ∫ x in Ioo (0 : ℝ) 1, (h10Val (φ s - φ t) x) ^ 2 :=
            integral_const_mul (L / 2) _
        _ = (L / 2) * ‖h10Val (φ s - φ t)‖ ^ 2 := by rw [← l2_norm_sq_eq_integral]
        _ ≤ (L / 2) * ‖φ s - φ t‖ ^ 2 := by
            have h := h10_norm_sq_eq (φ s - φ t)
            have hle : ‖h10Val (φ s - φ t)‖ ^ 2 ≤ ‖φ s - φ t‖ ^ 2 := by
              linarith [sq_nonneg ‖h10Deriv (φ s - φ t)‖]
            exact mul_le_mul_of_nonneg_left hle (by positivity)
    calc |s - t|⁻¹ * |∫ x in Ioo (0 : ℝ) 1,
          (nonlinearityPotential f (h10Val (φ s) x) - nonlinearityPotential f (h10Val (φ t) x) -
            f (h10Val (φ t) x) * h10Val (φ s - φ t) x)|
        ≤ |s - t|⁻¹ * ((L / 2) * ‖φ s - φ t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (L / 2) * |s - t| * ‖(s - t)⁻¹ • (φ s - φ t)‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow]
          field_simp [abs_ne_zero.mpr hst_ne]
  have hinner_lim : Tendsto
      (fun s => ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ)
      (𝓝[Ici 0 \ {t}] t) (𝓝 ⟪compH10L2 f (φ t), h10Val φ'⟫_ℝ) := by
    have h1 : Tendsto (fun s => h10Val ((s - t)⁻¹ • (φ s - φ t)))
        (𝓝[Ici 0 \ {t}] t) (𝓝 (h10Val φ')) := by
      have hlin : h10Val = ⇑(TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen)
          (p := 2)) := by
        funext w; exact (TauCeti.W1p0.valueL_apply w).symm
      rw [hlin]
      exact (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen)
        (p := 2)).continuous.continuousAt.tendsto.comp hφ_lim
    exact tendsto_const_nhds.inner h1
  have hzero_lim : Tendsto (fun s => (L / 2) * |s - t| * ‖(s - t)⁻¹ • (φ s - φ t)‖ ^ 2)
      (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
    have h1 : Tendsto (fun s => |s - t|) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ => s - t) t := by fun_prop
      have h : Tendsto (fun s => s - t) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h.abs
    have h2 : Tendsto (fun s => ‖(s - t)⁻¹ • (φ s - φ t)‖ ^ 2)
        (𝓝[Ici 0 \ {t}] t) (𝓝 (‖φ'‖ ^ 2)) :=
      (hφ_lim.norm).pow 2
    simpa using ((tendsto_const_nhds.mul h1).mul h2)
  rw [Metric.tendsto_nhds] at hinner_lim hzero_lim ⊢
  intro ε hε
  filter_upwards [hrem_bound, hinner_lim (ε / 2) (half_pos hε),
    hzero_lim (ε / 2) (half_pos hε)] with s hr hi hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hz
  rw [Real.dist_eq] at hi ⊢
  calc |slope (fun r => ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ r) x)) t s -
        ⟪compH10L2 f (φ t), h10Val φ'⟫_ℝ|
      ≤ |slope (fun r => ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (φ r) x)) t s -
          ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ| +
        |⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ -
          ⟪compH10L2 f (φ t), h10Val φ'⟫_ℝ| := by
        calc _ = |(slope (fun r => ∫ x in Ioo (0 : ℝ) 1,
                nonlinearityPotential f (h10Val (φ r) x)) t s -
              ⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ) +
              (⟪compH10L2 f (φ t), h10Val ((s - t)⁻¹ • (φ s - φ t))⟫_ℝ -
              ⟪compH10L2 f (φ t), h10Val φ'⟫_ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hr.trans_lt hz) hi
    _ = ε := add_halves ε

private lemma energy_hasDerivWithinAt_min_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U) :
    let C_E : ℝ := min (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
    ∀ t : ℝ, 0 ≤ t →
      ∃ dE : ℝ,
        HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) t ∧
        dE ≤ -C_E *
          ((∫ x in Ioo (0 : ℝ) 1, (U t).toState.2.2.2.1 x ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, delayTraceOne (U t).toState.2.2.2.2 x ^ 2)) := by
  have hJ : (0 : ℝ) < J := Fact.out
  set C_E : ℝ := min (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hη : (0 : ℝ) < η := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds hρ hμ hJ hδ hξ hη hb hb_bound
  let projPhi : EnergySpace ρ μ J δ ξ b η →L[ℝ] H10Space :=
    LinearMap.mkContinuous
      { toFun := fun W => W.toState.2.2.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (1 / Real.sqrt c₁) fun W => by
        have h1 := (hbnd W.toState).1
        rw [← EnergySpace.norm_sq_eq] at h1
        have h2 : c₁ * ‖W.toState.2.2.1‖ ^ 2 ≤ ‖W‖ ^ 2 := by
          nlinarith [sq_nonneg ‖W.toState.1‖, sq_nonneg ‖W.toState.2.1‖,
            sq_nonneg ‖W.toState.2.2.2.1‖, sq_nonneg ‖W.toState.2.2.2.2‖]
        have h3 : (Real.sqrt c₁ * ‖W.toState.2.2.1‖) ^ 2 ≤ ‖W‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc₁.le]; exact h2
        have h4 : Real.sqrt c₁ * ‖W.toState.2.2.1‖ ≤ ‖W‖ :=
          le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀' (Real.sqrt_pos.mpr hc₁)).mpr h4
  obtain ⟨U'fun, _, hU'spec⟩ := hU.2.2
  refine fun t ht => ?_
  obtain ⟨hUt_dom, hUt_deriv, hUt_eq⟩ := hU'spec t ht
  rw [hUt_eq] at hUt_deriv
  set U' : EnergySpace ρ μ J δ ξ b η :=
    porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩ +
      porousElasticNonlinearity ρ μ J δ ξ b η f (U t)
  have hφ_deriv : HasDerivWithinAt (fun s => (U s).toState.2.2.1)
      (h10Lift (U t).toState.2.2.2.1) (Ici 0) t := by
    have hcomp : HasDerivWithinAt (fun s => projPhi (U s)) (projPhi U') (Ici 0) t :=
      projPhi.hasFDerivAt.comp_hasDerivWithinAt t hUt_deriv
    have hval : projPhi U' = h10Lift (U t).toState.2.2.2.1 := by
      dsimp only [projPhi, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, U']
      rw [EnergySpace.toState_add, Prod.snd_add, Prod.snd_add, Prod.fst_add,
        porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    rwa [hval] at hcomp
  have hpot_deriv := hasDerivWithinAt_integral_nonlinearityPotential hf hφ_deriv
  have hquad_deriv :
      HasDerivWithinAt (fun s => (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η (U s).toState)
        ⟪U', U t⟫_ℝ (Ici 0) t := by
    have heq : (fun s => (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η (U s).toState) =
        fun s => (1 / 2 : ℝ) * ⟪U s, U s⟫_ℝ := by
      ext s; rw [← EnergySpace.norm_sq_eq, real_inner_self_eq_norm_sq]
    rw [heq]
    have h1 := (hUt_deriv.inner ℝ hUt_deriv).const_mul (1 / 2 : ℝ)
    have hsc : (1 / 2 : ℝ) * (⟪U t, U'⟫_ℝ + ⟪U', U t⟫_ℝ) = ⟪U', U t⟫_ℝ := by
      rw [real_inner_comm (U t) U']; ring
    rwa [hsc] at h1
  have hF_inner :
      ⟪porousElasticNonlinearity ρ μ J δ ξ b η f (U t), U t⟫_ℝ =
        -⟪compH10L2 f (U t).toState.2.2.1, (U t).toState.2.2.2.1⟫_ℝ := by
    rw [EnergySpace.inner_eq, energyInner_eq_inner, porousElasticNonlinearity_toState]
    simp only [h10Deriv_zero, h10Val_zero, inner_zero_left, inner_zero_right,
      mul_zero, zero_add, add_zero, inner_smul_left, RCLike.conj_to_real]
    field_simp [hJ.ne']
  have htot_deriv :
      HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s))
        ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩, U t⟫_ℝ (Ici 0) t := by
    have hsum := hquad_deriv.add hpot_deriv
    rw [h10Val_h10Lift hUt_dom.2.2.2.1] at hsum
    have hval : ⟪U', U t⟫_ℝ + ⟪compH10L2 f (U t).toState.2.2.1, (U t).toState.2.2.2.1⟫_ℝ =
        ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩, U t⟫_ℝ := by
      dsimp only [U']
      rw [inner_add_left, hF_inner]
      ring
    rwa [hval] at hsum
  refine ⟨⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩, U t⟫_ℝ, htot_deriv, ?_⟩
  rw [inner_porousElasticOperator_self_eq hτ.ne' ⟨U t, hUt_dom⟩]
  set ψ := (U t).toState.2.2.2.1
  set z1 := delayTraceOne (U t).toState.2.2.2.2
  have hint_z1 : Integrable (fun x => (z1 x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z1).norm.integrable_sq
  have hint_ψ : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hint_cross : Integrable (fun x => z1 x * ψ x) unitIntervalMeasure :=
    (Lp.memLp z1).integrable_mul (Lp.memLp ψ)
  have hyoung : -(μ₂ * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x) ≤
      (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) +
        (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    have hpt : ∀ x, -μ₂ * (z1 x * ψ x) ≤ (μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2 := by
      intro x; nlinarith [sq_nonneg (z1 x + ψ x)]
    calc -(μ₂ * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x)
        = (-μ₂) * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x := by ring
      _ = ∫ x in Ioo (0 : ℝ) 1, -μ₂ * (z1 x * ψ x) := (integral_const_mul (-μ₂) _).symm
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, ((μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2) :=
          integral_mono (hint_cross.const_mul _)
            ((hint_z1.const_mul _).add (hint_ψ.const_mul _)) hpt
      _ = (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) +
            (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
          change (∫ x, ((μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2) ∂unitIntervalMeasure) = _
          rw [integral_add (hint_z1.const_mul _) (hint_ψ.const_mul _),
            integral_const_mul, integral_const_mul]
          rfl
  have h1 : (-μ₁ + η / (2 * τ) + μ₂ / 2) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 ≤
      -C_E * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    have hle : -μ₁ + η / (2 * τ) + μ₂ / 2 ≤ -C_E := by
      have := min_le_left (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
      linarith
    exact mul_le_mul_of_nonneg_right hle
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (ψ x))
  have h2 : (μ₂ / 2 - η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2 ≤
      -C_E * ∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2 := by
    have hle : μ₂ / 2 - η / (2 * τ) ≤ -C_E := by
      have := min_le_right (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
      linarith
    exact mul_le_mul_of_nonneg_right hle
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (z1 x))
  linarith [hyoung, h1, h2]

/-- **Lemma 3.3 (`\label{L:3:3}`, `\eqref{3:20}`), closed-`\eqref{3:4}` non-increasing bound**:
under `\eqref{2:1}` and `\eqref{3:4}` (`τ μ₂ ≤ η ≤ τ (2 μ₁ - μ₂)`), along any strong solution
`U(t)` there exists `C_E ≥ 0` such that
`dE(U(t))/dt ≤ -C_E (∫₀¹ ψ(t)² dx + ∫₀¹ z(x, 1, t)² dx) ≤ 0`. Note that `C_E = 0` at `μ₁ = μ₂`
or `\eqref{3:4}` endpoints (see `energy_hasDerivWithinAt_strict_le` for the strict `C_E > 0`
variant on the open interval). -/
theorem energy_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧
      ∀ t : ℝ, 0 ≤ t →
        ∃ dE : ℝ,
          HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) t ∧
          dE ≤ -C_E *
            ((∫ x in Ioo (0 : ℝ) 1, (U t).toState.2.2.2.1 x ^ 2) +
              (∫ x in Ioo (0 : ℝ) 1, delayTraceOne (U t).toState.2.2.2.2 x ^ 2)) := by
  have hc1 : 0 ≤ μ₁ - μ₂ / 2 - η / (2 * τ) := by
    have hmul : 0 ≤ 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) := by
      have hsimp : 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) = τ * (2 * μ₁ - μ₂) - η := by
        field_simp [hτ.ne']
      linarith
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  have hc2 : 0 ≤ η / (2 * τ) - μ₂ / 2 := by
    have hmul : 0 ≤ 2 * τ * (η / (2 * τ) - μ₂ / 2) := by
      have hsimp : 2 * τ * (η / (2 * τ) - μ₂ / 2) = η - τ * μ₂ := by field_simp [hτ.ne']
      linarith
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  exact ⟨_, le_min hc1 hc2, energy_hasDerivWithinAt_min_le hτ hμ₂ hf hU⟩

/-- **Lemma 3.3 (`\label{L:3:3}`, `\eqref{3:20}`), strict-interior variant**: under
`\eqref{2:1}` and the strict condition `τ μ₂ < η < τ (2 μ₁ - μ₂)`, there exists `C_E > 0`
such that `dE(U(t))/dt ≤ -C_E (∫₀¹ ψ(t)² dx + ∫₀¹ z(x, 1, t)² dx)` along every strong
solution `U(t)`. -/
theorem energy_hasDerivWithinAt_strict_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ < η) (hη_hi : η < τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U) :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ t : ℝ, 0 ≤ t →
        ∃ dE : ℝ,
          HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) t ∧
          dE ≤ -C_E *
            ((∫ x in Ioo (0 : ℝ) 1, (U t).toState.2.2.2.1 x ^ 2) +
              (∫ x in Ioo (0 : ℝ) 1, delayTraceOne (U t).toState.2.2.2.2 x ^ 2)) := by
  have hc1 : 0 < μ₁ - μ₂ / 2 - η / (2 * τ) := by
    have hmul : 0 < 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) := by
      have hsimp : 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) = τ * (2 * μ₁ - μ₂) - η := by
        field_simp [hτ.ne']
      linarith
    exact pos_of_mul_pos_right hmul (by positivity)
  have hc2 : 0 < η / (2 * τ) - μ₂ / 2 := by
    have hmul : 0 < 2 * τ * (η / (2 * τ) - μ₂ / 2) := by
      have hsimp : 2 * τ * (η / (2 * τ) - μ₂ / 2) = η - τ * μ₂ := by field_simp [hτ.ne']
      linarith
    exact pos_of_mul_pos_right hmul (by positivity)
  exact ⟨_, lt_min hc1 hc2, energy_hasDerivWithinAt_min_le hτ hμ₂ hf hU⟩

/-- **Energy monotonicity `\eqref{3:23-1}` along strong solutions**:
`E(U(t)) ≤ E(U(0))` for all `t ≥ 0`. -/
theorem energy_le_initial_of_strong {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
      porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
  obtain ⟨C_E, hCE, hderiv⟩ := energy_hasDerivWithinAt_le hτ hμ₂ hη_lo hη_hi hf hU
  have hcont : ContinuousOn (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) (Ici 0) :=
    (continuous_porousElasticEnergy hf).comp_continuousOn hU.1
  have hnonpos : ∀ s ∈ interior (Ici (0 : ℝ)),
      ∃ dE : ℝ, HasDerivWithinAt (fun r => porousElasticEnergy ρ μ J δ ξ b η f (U r)) dE
        (Ici 0) s ∧ dE ≤ 0 := by
    intro s hs
    rw [interior_Ici] at hs
    obtain ⟨dE, hd, hle⟩ := hderiv s hs.le
    have hnn : 0 ≤ C_E *
        ((∫ x in Ioo (0 : ℝ) 1, (U s).toState.2.2.2.1 x ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, delayTraceOne (U s).toState.2.2.2.2 x ^ 2)) := by
      refine mul_nonneg hCE (add_nonneg ?_ ?_)
      · exact integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg _
      · exact integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg _
    exact ⟨dE, hd, by linarith⟩
  have hant : AntitoneOn (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · intro s hs
      obtain ⟨dE, hd, _⟩ := hnonpos s hs
      rw [interior_Ici] at hs
      exact (hd.hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨dE, hd, hle⟩ := hnonpos s hs
      rw [interior_Ici] at hs
      have hds := (hd.hasDerivAt (Ici_mem_nhds hs)).deriv
      linarith
  have hle0 := hant self_mem_Ici ht ht
  simpa only [hU.2.1] using hle0

/-- **A priori norm bound `\eqref{3:23-2}` + `\eqref{3:23-1}` along strong solutions**:
`(1/2) ‖U(t)‖_ℋ² ≤ E(U(0))` for all `t ≥ 0`. -/
theorem half_norm_sq_le_energy_initial_of_strong {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖U t‖ ^ 2 ≤ porousElasticEnergy ρ μ J δ ξ b η f U₀ :=
  (half_norm_sq_le_energy hf_pot (U t)).trans
    (energy_le_initial_of_strong hτ hμ₂ hη_lo hη_hi hf hU ht)

/-- Every strong solution to `\eqref{3:1}` is a global mild solution (Theorem 3.1(iii)). -/
theorem IsPorousElasticStrongSolution.isMildSolution {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ)
    {S : TauCeti.Semigroups.ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U) :
    IsPorousElasticMildSolution S f U₀ U := by
  let g : ℝ → EnergySpace ρ μ J δ ξ b η :=
    fun s => porousElasticNonlinearity ρ μ J δ ξ b η f (U s)
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hF_cont : Continuous (porousElasticNonlinearity ρ μ J δ ξ b η f) := by
      rw [continuous_iff_continuousAt]
      intro W₀
      obtain ⟨L, hL⟩ := lipschitzOnWith_porousElasticNonlinearity (ρ := ρ) (μ := μ) (J := J)
        (δ := δ) (ξ := ξ) (b := b) (η := η) (M := ‖W₀‖ + 1) hf
      have hnhds : Metric.closedBall W₀ 1 ⊆ Metric.closedBall (0 : EnergySpace ρ μ J δ ξ b η)
          (‖W₀‖ + 1) := by
        intro W hW
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_eq_norm] at hW
        calc ‖W‖ = ‖W₀ + (W - W₀)‖ := by congr 1; abel
          _ ≤ ‖W₀‖ + ‖W - W₀‖ := norm_add_le _ _
          _ ≤ ‖W₀‖ + 1 := by linarith
      exact ((hL.mono hnhds).continuousOn).continuousAt (Metric.closedBall_mem_nhds W₀ zero_lt_one)
    exact hF_cont.comp_continuousOn hU.1
  obtain ⟨U'fun, hU'cont, hU'spec⟩ := hU.2.2
  have hclass : TauCeti.Semigroups.IsInhomogeneousClassicalSolution
      S.toStronglyContinuousSemigroup.generator g U₀ U := by
    rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
    refine ⟨hU.2.1, U'fun, hU'cont, fun t ht => ?_⟩
    obtain ⟨hUt_dom, hUt_deriv, hUt_eq⟩ := hU'spec t ht
    have hUt_dom' : U t ∈ S.toStronglyContinuousSemigroup.generator.domain := by
      rw [hgen]; exact hUt_dom
    refine ⟨hUt_dom', hUt_deriv, ?_⟩
    rw [hUt_eq]
    congr 1
    exact LinearPMap.congr_fun hgen.symm hUt_dom hUt_dom'
  have hmild := hclass.isInhomogeneousMildSolution
    S.toStronglyContinuousSemigroup.isClosed_generator hg_cont
  refine ⟨hU.1, hU.2.1, fun t ht => ?_⟩
  rw [hmild.eq_duhamel ht,
    S.toStronglyContinuousSemigroup.duhamel_eq_add_intervalIntegral g U₀ ht]

end Papers.arxiv_2212_03585

end
