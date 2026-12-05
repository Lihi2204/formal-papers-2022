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

public import Papers.arxiv_2212_03585.BoundaryMultipliers
public import Papers.arxiv_2212_03585.GlobalExistence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Stability of the Nonlinear Porous-Elastic Delay System (Theorem 4.1)

This module combines the Section 4 multiplier differential inequalities from
`MultiplierDerivatives.lean` and `BoundaryMultipliers.lean` with the energy equivalence of Lemma 4.7
(`LyapunovFunctional.lean`) and Lemma 4.1 (`EnergyLowerBound.lean`) to prove the main stability
theorem of the paper, Theorem 4.1 (`\label{T:4:1}`, `\eqref{4:39}`): under
`\eqref{2:1}`–`\eqref{2:2}`, `\eqref{1:6}` (`ρ / μ = J / δ`), and `0 < μ₂ < μ₁`, the energy
`E(U(t))` of every mild solution decays exponentially as `t → ∞`.

## Main declarations

* `energyDecayRate`, `energy_hasDerivWithinAt_pos_le`: strict energy dissipation inequality
  `\eqref{3:20}` with `C_E > 0` when `τ μ₂ < η < τ (2 μ₁ - μ₂)`.
* `continuous_lyapunovFunctional`: continuity of `ℒ` on `ℋ`.
* `exponential_decay_strongSolution_sublevel`: uniform exponential decay
  `E(U(t)) ≤ K E(U₀) e^{-γ t}` on each initial-energy sublevel `E(U₀) ≤ E_bd` for strong
  solutions (`U₀ ∈ D(𝒜)`).
* `exponential_decay_mildSolution`: extension to all mild solutions `U₀ ∈ ℋ` by density of
  `D(𝒜)` in `ℋ`.
* `exists_strict_eta_of_mu2_lt_mu1`, `porousElastic_exponential_stability`: full Theorem 4.1
  (`\label{T:4:1}`, `\eqref{4:39}`).
* `nonempty_admissible_porousElastic_witness`: non-vacuity witness showing all hypotheses of
  Theorems 3.1 and 4.1 hold jointly on a concrete nontrivial strong solution.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2 & Section 4: Theorem 4.1 `\label{T:4:1}` (`\eqref{4:39}`–`\eqref{4:43}`).

## Formalization notes

* Under `\eqref{2:1}` with `θ > 0`, the nonlinear estimates in Lemmas 4.2 and 4.4 (`c₁ = k₀ R₀^θ`)
  depend on the initial energy `E(U₀)` via `R₀ = √(2 E(U₀) / δ)`, so `C, γ` in Theorem 4.1 hold
  per initial datum (and uniformly on each bounded energy sublevel `E(U₀) ≤ E_bd`).
* `\eqref{4:42}` and `\eqref{4:43}` (lines 889–893) swap `γ₁` and `γ₂` in the decay exponent and
  carry a spurious minus sign in `\eqref{4:43}`; the proved exponential estimate has the positive
  bound `E(U(t)) ≤ (γ₂ / γ₁) E(U₀) e^{-(β₂ / γ₂) t}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalES :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Section 1: Strict energy dissipation and continuity of `ℒ` -/

/-- Strict energy dissipation constant `C_E = min (μ₁ - μ₂/2 - η/(2τ), η/(2τ) - μ₂/2)` from
Lemma 3.3 (`\eqref{3:20}`). -/
def energyDecayRate (τ μ₁ μ₂ η : ℝ) : ℝ :=
  min (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)

theorem energyDecayRate_pos {τ μ₁ μ₂ η : ℝ} (hτ : 0 < τ)
    (hη_lo : τ * μ₂ < η) (hη_hi : η < τ * (2 * μ₁ - μ₂)) :
    0 < energyDecayRate τ μ₁ μ₂ η := by
  have hc1 : 0 < μ₁ - μ₂ / 2 - η / (2 * τ) := by
    have hmul : 0 < 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) := by
      have hsimp : 2 * τ * (μ₁ - μ₂ / 2 - η / (2 * τ)) = τ * (2 * μ₁ - μ₂) - η := by
        field_simp [hτ.ne']
      linarith
    exact pos_of_mul_pos_right hmul (by positivity)
  have hc2 : 0 < η / (2 * τ) - μ₂ / 2 := by
    have hmul : 0 < 2 * τ * (η / (2 * τ) - μ₂ / 2) := by
      have hsimp : 2 * τ * (η / (2 * τ) - μ₂ / 2) = η - τ * μ₂ := by
        field_simp [hτ.ne']
      linarith
    exact pos_of_mul_pos_right hmul (by positivity)
  exact lt_min hc1 hc2

/-- Exact energy time-derivative identity along strong solutions:
`dE(U(t))/dt = ⟪𝒜 U(t), U(t)⟫_ℋ`. -/
theorem energy_hasDerivWithinAt_exact {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ hdom : U t ∈ operatorDomain ρ μ J δ ξ b η,
      HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s))
        ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hdom⟩, U t⟫_ℝ (Ici 0) t := by
  have hJ : (0 : ℝ) < J := Fact.out
  obtain ⟨_, _, U'fun, _, hU'spec⟩ := (isPorousElasticStrongSolution_iff f U₀ U).mp hU
  obtain ⟨hUt_dom, hUt_deriv, hUt_eq⟩ := hU'spec t ht
  rw [hUt_eq] at hUt_deriv
  set U' : EnergySpace ρ μ J δ ξ b η :=
    porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩ +
      porousElasticNonlinearity ρ μ J δ ξ b η f (U t)
  have hφ_deriv : HasDerivWithinAt (fun s => (U s).toState.2.2.1)
      (h10Lift (U t).toState.2.2.2.1) (Ici 0) t := by
    have hcomp := (projPhi ρ μ J δ ξ b η).hasFDerivAt.comp_hasDerivWithinAt t hUt_deriv
    have hval : projPhi ρ μ J δ ξ b η U' = h10Lift (U t).toState.2.2.2.1 := by
      dsimp only [U']
      rw [projPhi_apply, EnergySpace.toState_add, Prod.snd_add, Prod.snd_add, Prod.fst_add,
        porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    have hcomp' := hcomp.congr (f₁ := fun s => (U s).toState.2.2.1)
      (fun s _ => (projPhi_apply (U s)).symm) (projPhi_apply (U t)).symm
    rwa [hval] at hcomp'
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
  have hsum := hquad_deriv.add hpot_deriv
  rw [h10Val_h10Lift hUt_dom.2.2.2.1] at hsum
  have hval : ⟪U', U t⟫_ℝ + ⟪compH10L2 f (U t).toState.2.2.1, (U t).toState.2.2.2.1⟫_ℝ =
      ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_dom⟩, U t⟫_ℝ := by
    dsimp only [U']
    rw [inner_add_left, hF_inner]
    ring
  rw [hval] at hsum
  refine ⟨hUt_dom, hsum.congr (fun s _ => ?_) ?_⟩
  · rw [Pi.add_apply, porousElasticEnergy_def]
  · rw [Pi.add_apply, porousElasticEnergy_def]

/-- Strict energy dissipation inequality `\eqref{3:20}` with explicit rate `energyDecayRate`:
`dE(U(t))/dt ≤ -energyDecayRate τ μ₁ μ₂ η * (∫₀¹ ψ² dx + ∫₀¹ z(x, 1, t)² dx)`. -/
theorem energy_hasDerivWithinAt_pos_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 ≤ μ₂)
    (hf : NonlinearityGrowth f k₀ θ)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (_, _, _, ψ, z) := (U t).toState
    ∃ dE : ℝ,
      HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) t ∧
      dE ≤ -energyDecayRate τ μ₁ μ₂ η *
        ((∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2)) := by
  obtain ⟨hUt_dom, htot_deriv⟩ := energy_hasDerivWithinAt_exact hf hU ht
  refine ⟨_, htot_deriv, ?_⟩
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
      intro x
      have h0 : 0 ≤ (μ₂ / 2) * (z1 x + ψ x) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      nlinarith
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
      -energyDecayRate τ μ₁ μ₂ η * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    have hle : -μ₁ + η / (2 * τ) + μ₂ / 2 ≤ -energyDecayRate τ μ₁ μ₂ η := by
      have := min_le_left (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
      rw [energyDecayRate]; linarith
    exact mul_le_mul_of_nonneg_right hle
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (ψ x))
  have h2 : (μ₂ / 2 - η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2 ≤
      -energyDecayRate τ μ₁ μ₂ η * ∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2 := by
    have hle : μ₂ / 2 - η / (2 * τ) ≤ -energyDecayRate τ μ₁ μ₂ η := by
      have := min_le_right (μ₁ - μ₂ / 2 - η / (2 * τ)) (η / (2 * τ) - μ₂ / 2)
      rw [energyDecayRate]; linarith
    exact mul_le_mul_of_nonneg_right hle
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (z1 x))
  linarith [hyoung, h1, h2]

/-- Continuity of the Lyapunov functional `ℒ` (`\eqref{4:31}`) on the Hilbert space `ℋ`. -/
theorem continuous_lyapunovFunctional {ρ μ J δ ξ b η τ μ₁ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) (M N cφ cu : ℝ) :
    Continuous (lyapunovFunctional (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b)
      (η := η) τ μ₁ f M N cφ cu) := by
  have hE : Continuous (porousElasticEnergy ρ μ J δ ξ b η f) :=
    continuous_porousElasticEnergy hf
  have hI1 : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => functionalI1 μ₁ U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => functionalI1 μ₁ U) =
        fun U => -ρ * ⟪h10ValCLM (projU ρ μ J δ ξ b η U), projV ρ μ J δ ξ b η U⟫_ℝ -
          J * ⟪h10ValCLM (projPhi ρ μ J δ ξ b η U), projPsi ρ μ J δ ξ b η U⟫_ℝ -
          (μ₁ / 2) * ⟪h10ValCLM (projPhi ρ μ J δ ξ b η U),
            h10ValCLM (projPhi ρ μ J δ ξ b η U)⟫_ℝ := by
      ext U; rw [functionalI1_eq_inner]
      simp only [projU_apply, projV_apply, projPhi_apply, projPsi_apply, h10ValCLM_apply]
    rw [heq]; fun_prop
  have hI2 : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => functionalI2 μ₁ U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => functionalI2 μ₁ U) =
        fun U => J * ⟪projPsi ρ μ J δ ξ b η U, h10ValCLM (projPhi ρ μ J δ ξ b η U)⟫_ℝ +
          ρ * ⟪projV ρ μ J δ ξ b η U,
            h10ValCLM (ellipticMultiplierW b μ (h10ValCLM (projPhi ρ μ J δ ξ b η U)))⟫_ℝ +
          (μ₁ / 2) * ⟪h10ValCLM (projPhi ρ μ J δ ξ b η U),
            h10ValCLM (projPhi ρ μ J δ ξ b η U)⟫_ℝ := by
      ext U; rw [functionalI2_eq_inner]
      simp only [projV_apply, projPhi_apply, projPsi_apply, h10ValCLM_apply]
    rw [heq]; fun_prop
  have hI3 : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => functionalI3 U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => functionalI3 U) =
        fun U => J * ⟪(b / Real.sqrt ξ) • h10DerivCLM (projU ρ μ J δ ξ b η U) +
            Real.sqrt ξ • h10ValCLM (projPhi ρ μ J δ ξ b η U),
            projPsi ρ μ J δ ξ b η U⟫_ℝ +
          (b * J / Real.sqrt ξ) *
            ⟪h10DerivCLM (projPhi ρ μ J δ ξ b η U), projV ρ μ J δ ξ b η U⟫_ℝ := by
      ext U; rw [functionalI3_eq_inner]
      simp only [projU_apply, projV_apply, projPhi_apply, projPsi_apply,
        h10ValCLM_apply, h10DerivCLM_apply]
    rw [heq]; fun_prop
  have hbPhi : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => boundaryMultPhi U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => boundaryMultPhi U) =
        fun U => ⟪mulQL2 (projPsi ρ μ J δ ξ b η U), h10DerivCLM (projPhi ρ μ J δ ξ b η U)⟫_ℝ := by
      ext U; rw [boundaryMultPhi_eq_inner]
      simp only [projPhi_apply, projPsi_apply, h10DerivCLM_apply]
    rw [heq]; fun_prop
  have hbU : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => boundaryMultU U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => boundaryMultU U) =
        fun U => ⟪mulQL2 (projV ρ μ J δ ξ b η U), h10DerivCLM (projU ρ μ J δ ξ b η U)⟫_ℝ := by
      ext U; rw [boundaryMultU_eq_inner]
      simp only [projU_apply, projV_apply, h10DerivCLM_apply]
    rw [heq]; fun_prop
  have hI4 : Continuous (fun U : EnergySpace ρ μ J δ ξ b η => functionalI4 τ U) := by
    have heq : (fun U : EnergySpace ρ μ J δ ξ b η => functionalI4 τ U) =
        fun U => ⟪delayWeightL2 τ (projZ ρ μ J δ ξ b η U),
          delayWeightL2 τ (projZ ρ μ J δ ξ b η U)⟫_ℝ := by
      ext U; rw [functionalI4_eq_inner]; simp only [projZ_apply]
    rw [heq]; fun_prop
  have hsum : (lyapunovFunctional (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b)
      (η := η) τ μ₁ f M N cφ cu) = fun U =>
        M * porousElasticEnergy ρ μ J δ ξ b η f U +
          (Real.sqrt ξ / 8) * lyapunovBeta μ ξ b * functionalI1 μ₁ U +
          N * functionalI2 μ₁ U + functionalI3 U +
          cφ * boundaryMultPhi U + cu * boundaryMultU U + functionalI4 τ U := by
    ext U; rw [lyapunovFunctional_def]
  rw [hsum]
  exact ((((((hE.const_mul M).add (hI1.const_mul _)).add (hI2.const_mul N)).add hI3).add
    (hbPhi.const_mul cφ)).add (hbU.const_mul cu)).add hI4

/-! ### Section 2: Strong-solution sublevel exponential decay -/

private lemma integral_rho_v_sq_add_J_psi_sq (ρ J : ℝ) (v ψ : L2Space) :
    ∫ x in Ioo (0 : ℝ) 1, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2) =
      ρ * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) + J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
  have hv : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have hψ : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  change ∫ x, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2) ∂unitIntervalMeasure =
    ρ * (∫ x, (v x) ^ 2 ∂unitIntervalMeasure) + J * (∫ x, (ψ x) ^ 2 ∂unitIntervalMeasure)
  rw [integral_add (hv.const_mul ρ) (hψ.const_mul J), integral_const_mul, integral_const_mul]

private lemma strongSolution_h10Deriv_phi_norm_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ} [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {E_bd : ℝ} (hE_le : porousElasticEnergy ρ μ J δ ξ b η f U₀ ≤ E_bd)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖h10Deriv (U t).toState.2.2.1‖ ≤ Real.sqrt (2 * E_bd / δ) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hη : (0 : ℝ) < η := Fact.out
  have hE_t := energy_le_initial_of_strong hτ hμ₂ hη_lo hη_hi hf hU ht
  have hcoup := half_coupled_energy_le hf_pot (U t)
  dsimp only at hcoup
  have hv_nn : 0 ≤ ρ * ∫ x in Ioo (0 : ℝ) 1, (U t).toState.2.1 x ^ 2 :=
    mul_nonneg hρ.le (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  have hψ_nn : 0 ≤ J * ∫ x in Ioo (0 : ℝ) 1, (U t).toState.2.2.2.1 x ^ 2 :=
    mul_nonneg hJ.le (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  have hS_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1,
      (b / Real.sqrt ξ * h10Deriv (U t).toState.1 x +
        Real.sqrt ξ * h10Val (U t).toState.2.2.1 x) ^ 2 :=
    integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hz_nn : 0 ≤ η * ∫ p, (U t).toState.2.2.2.2 p ^ 2 ∂unitSquareMeasure :=
    mul_nonneg hη.le (integral_nonneg (μ := unitSquareMeasure) fun _ => sq_nonneg _)
  have hphix_le : (1 / 2 : ℝ) * (δ * ∫ x in Ioo (0 : ℝ) 1,
      (h10Deriv (U t).toState.2.2.1 x) ^ 2) ≤ E_bd := by linarith
  rw [← l2_norm_sq_eq_integral] at hphix_le
  have hsq : ‖h10Deriv (U t).toState.2.2.1‖ ^ 2 ≤ 2 * E_bd / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  exact Real.le_sqrt_of_sq_le hsq

private lemma exponential_decay_of_lyapunov_deriv {ρ μ J δ ξ b η τ μ₁ k₀ θ : ℝ}
    {f : ℝ → ℝ} [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) {M N cφ cu γ₁ γ₂ γ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ_equiv : ∀ U : EnergySpace ρ μ J δ ξ b η,
      γ₁ * porousElasticEnergy ρ μ J δ ξ b η f U ≤
        lyapunovFunctional τ μ₁ f M N cφ cu U ∧
      lyapunovFunctional τ μ₁ f M N cφ cu U ≤
        γ₂ * porousElasticEnergy ρ μ J δ ξ b η f U)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU_cont : ContinuousOn U (Ici 0)) (hU0 : U 0 = U₀)
    (hderiv_lyap : ∀ r : ℝ, 0 ≤ r →
      ∃ dℒ : ℝ,
        HasDerivWithinAt (fun q => lyapunovFunctional τ μ₁ f M N cφ cu (U q)) dℒ (Ici 0) r ∧
        dℒ ≤ -γ * lyapunovFunctional τ μ₁ f M N cφ cu (U r))
    {t : ℝ} (ht : 0 ≤ t) :
    porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
      (γ₂ / γ₁) * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
  let g : ℝ → ℝ := fun s =>
    Real.exp (γ * s) * lyapunovFunctional τ μ₁ f M N cφ cu (U s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((continuous_lyapunovFunctional hf M N cφ cu).comp_continuousOn hU_cont)
  have hg_antitone : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      obtain ⟨dℒ, hdℒ, _⟩ := hderiv_lyap r hr.le
      have hexp : HasDerivAt (fun s => Real.exp (γ * s)) (γ * Real.exp (γ * r)) r := by
        have h := ((hasDerivAt_id r).const_mul γ).exp
        rwa [mul_one, mul_comm _ γ] at h
      have hdℒ' : HasDerivAt (fun s => lyapunovFunctional τ μ₁ f M N cφ cu (U s)) dℒ r :=
        hdℒ.hasDerivAt (Ici_mem_nhds hr)
      exact (hexp.mul hdℒ').differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      obtain ⟨dℒ, hdℒ, hd_le⟩ := hderiv_lyap r hr.le
      have hexp : HasDerivAt (fun s => Real.exp (γ * s)) (γ * Real.exp (γ * r)) r := by
        have h := ((hasDerivAt_id r).const_mul γ).exp
        rwa [mul_one, mul_comm _ γ] at h
      have hdℒ' : HasDerivAt (fun s => lyapunovFunctional τ μ₁ f M N cφ cu (U s)) dℒ r :=
        hdℒ.hasDerivAt (Ici_mem_nhds hr)
      have hmul_d : HasDerivAt g
          (γ * Real.exp (γ * r) * lyapunovFunctional τ μ₁ f M N cφ cu (U r) +
            Real.exp (γ * r) * dℒ) r := hexp.mul hdℒ'
      have hderiv := hmul_d.deriv
      change deriv g r ≤ 0
      rw [hderiv]
      have hfac : γ * Real.exp (γ * r) * lyapunovFunctional τ μ₁ f M N cφ cu (U r) +
          Real.exp (γ * r) * dℒ =
          Real.exp (γ * r) * (γ * lyapunovFunctional τ μ₁ f M N cφ cu (U r) + dℒ) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hgt_le : g t ≤ g 0 := hg_antitone self_mem_Ici ht ht
  dsimp only [g] at hgt_le
  rw [mul_zero, Real.exp_zero, one_mul, hU0] at hgt_le
  have hLt : lyapunovFunctional τ μ₁ f M N cφ cu (U t) ≤
      lyapunovFunctional τ μ₁ f M N cφ cu U₀ * Real.exp (-γ * t) := by
    have hm := mul_le_mul_of_nonneg_left hgt_le (Real.exp_pos (-γ * t)).le
    have hcan : Real.exp (-γ * t) *
        (Real.exp (γ * t) * lyapunovFunctional τ μ₁ f M N cφ cu (U t)) =
        lyapunovFunctional τ μ₁ f M N cφ cu (U t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : -γ * t + γ * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    linarith
  have hlow := (hγ_equiv (U t)).1
  have hupp := (hγ_equiv U₀).2
  have h1 : γ₁ * porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
      γ₂ * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
    have hmul := mul_le_mul_of_nonneg_right hupp (Real.exp_pos (-γ * t)).le
    linarith
  calc porousElasticEnergy ρ μ J δ ξ b η f (U t)
      = (γ₁ * porousElasticEnergy ρ μ J δ ξ b η f (U t)) / γ₁ := by field_simp [hγ₁.ne']
    _ ≤ (γ₂ * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t)) / γ₁ :=
        div_le_div_of_nonneg_right h1 hγ₁.le
    _ = (γ₂ / γ₁) * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by ring

private lemma integrable_potential_h10 {f : ℝ → ℝ} (hf_cont : Continuous f) (φ : H10Space) :
    Integrable (fun x => nonlinearityPotential f (h10Val φ x)) unitIntervalMeasure := by
  have hpc : Continuous (nonlinearityPotential f) := by
    simp only [funext (nonlinearityPotential_eq f)]
    exact intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -‖h10Deriv φ‖) (b := ‖h10Deriv φ‖)).bddAbove_image
    hpc.norm.continuousOn
  refine (integrable_const C).mono' (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
  exact hC ⟨h10Val φ x, abs_le.mp hx, rfl⟩

private lemma energy_le_delta0_split {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_cont : Continuous f) (hf_pot : NonlinearityPotential f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ U : EnergySpace ρ μ J δ ξ b η,
        porousElasticEnergy ρ μ J δ ξ b η f U ≤
          δ₀ * ((∫ x in Ioo (0 : ℝ) 1, (U.toState.2.1 x) ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, (U.toState.2.2.2.1 x) ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv U.toState.2.2.1 x) ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv U.toState.1 x +
                Real.sqrt ξ * h10Val U.toState.2.2.1 x) ^ 2) +
            (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val U.toState.2.2.1 x)) +
            ∫ p, (U.toState.2.2.2.2 p) ^ 2 ∂unitSquareMeasure) := by
  obtain ⟨δ₀, hδ₀, hL⟩ := energy_le_delta0_mul_modified (ρ := ρ) (μ := μ) (J := J) (δ := δ)
    (ξ := ξ) (b := b) (η := η) (f := f) hf_cont hf_pot
  refine ⟨δ₀, hδ₀, fun U => ?_⟩
  have hLU := hL U
  rcases U with ⟨⟨u, v, φ, ψ, z⟩⟩
  dsimp only at hLU ⊢
  have hiv : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have hipsi : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hiphix : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
  have hiux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
  have hiφ : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
  have hiS : Integrable
      (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
      unitIntervalMeasure := by
    refine (((hiux.const_mul ((b / Real.sqrt ξ) ^ 2)).add
      (hiφ.const_mul ((Real.sqrt ξ) ^ 2))).const_mul 2).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (b / Real.sqrt ξ * h10Deriv u x - Real.sqrt ξ * h10Val φ x)]
  have hiF := integrable_potential_h10 hf_cont φ
  have hsum :
      ∫ x in Ioo (0 : ℝ) 1,
        ((v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2 +
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
          nonlinearityPotential f (h10Val φ x)) =
        (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) + (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          (∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)) := by
    have ha1 : Integrable (fun x => (v x) ^ 2 + (ψ x) ^ 2) unitIntervalMeasure := hiv.add hipsi
    have ha2 : Integrable (fun x => (v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2)
        unitIntervalMeasure := ha1.add hiphix
    have ha3 : Integrable (fun x => (v x) ^ 2 + (ψ x) ^ 2 + (h10Deriv φ x) ^ 2 +
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
        unitIntervalMeasure := ha2.add hiS
    change ∫ x, _ ∂unitIntervalMeasure = _
    rw [integral_add ha3 hiF, integral_add ha2 hiS, integral_add ha1 hiphix,
      integral_add hiv hipsi]
    rfl
  rwa [hsum] at hLU

private lemma le_neg_add_sub {a b c d : ℝ} (h : a ≤ -b - c + d) : b + c ≤ -a + d := by
  linarith

/-- Uniform exponential decay of strong solutions on each initial-energy sublevel `E(U₀) ≤ E_bd`
under `\eqref{2:1}`–`\eqref{2:2}`, `\eqref{1:6}`, and `τ μ₂ < η < τ (2 μ₁ - μ₂)`. -/
theorem exponential_decay_strongSolution_sublevel {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ} [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ < η) (hη_hi : η < τ * (2 * μ₁ - μ₂))
    (hsp : ρ / μ = J / δ)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) (E_bd : ℝ) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
      ∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U : ℝ → EnergySpace ρ μ J δ ξ b η),
        IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U →
        porousElasticEnergy ρ μ J δ ξ b η f U₀ ≤ E_bd →
        ∀ t : ℝ, 0 ≤ t →
          porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
            K * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hδ : (0 : ℝ) < δ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  obtain ⟨hk₀, _, _⟩ := (nonlinearityGrowth_iff f k₀ θ).mp hf
  set C_E : ℝ := energyDecayRate τ μ₁ μ₂ η
  have hCE : 0 < C_E := energyDecayRate_pos hτ hη_lo hη_hi
  set s : ℝ := (Real.sqrt ξ / 8) * lyapunovBeta μ ξ b
  have hs_pos : 0 < s := mul_pos (by positivity) (lyapunovBeta_pos hb hb_bound)
  have hs_beta : s * (3 * (μ * ξ / b ^ 2 - 1) + 1) = Real.sqrt ξ / 8 := by
    have hden_ne : 3 * (μ * ξ / b ^ 2 - 1) + 1 ≠ 0 := by
      have hge : 1 ≤ μ * ξ / b ^ 2 := (one_le_div (sq_pos_iff.mpr hb)).mpr hb_bound
      linarith
    dsimp only [s]
    rw [lyapunovBeta_def, mul_assoc, inv_mul_cancel₀ hden_ne, mul_one]
  set R₀ : ℝ := Real.sqrt (2 * E_bd / δ)
  have hR₀ : 0 ≤ R₀ := Real.sqrt_nonneg _
  set l₂ : ℝ := δ / (2 * μ₂)
  have hl₂ : 0 < l₂ := by positivity
  set A_S : ℝ := b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2
  have hAS : 0 < A_S := by positivity
  set ε : ℝ := min (Real.sqrt ξ / (8 * A_S)) (s * μ / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  set K_phi1 : ℝ := s * (δ + 1 + k₀ * R₀ ^ θ + (2 * ξ ^ 2 / b ^ 2) * (μ - b ^ 2 / ξ))
  set K_phi3 : ℝ := ξ ^ 2 / (12 * Real.sqrt ξ) + 6 * (k₀ * R₀ ^ θ) ^ 2 / Real.sqrt ξ
  set K_phib : ℝ := b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
    b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2
  set K_phi : ℝ := K_phi1 + K_phi3 + K_phib
  have hmu_diff : 0 ≤ μ - b ^ 2 / ξ := sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb_bound)
  have hK_phi_nn : 0 ≤ K_phi := by positivity
  set N : ℝ := 2 * (K_phi + 1) / δ
  have hN : 0 < N := by positivity
  set l₂' : ℝ := s / (4 * N)
  have hl₂' : 0 < l₂' := by positivity
  set cφ : ℝ := J * δ * b ^ 2 / (4 * ξ * ε)
  set cu : ℝ := ρ * ε / μ
  have hcφ : 0 < cφ := by positivity
  have hcu : 0 < cu := by positivity
  set B_psi : ℝ := N * (J + ρ * b ^ 2 / (4 * μ ^ 2 * l₂')) +
    (J * Real.sqrt ξ + μ₁ ^ 2 / Real.sqrt ξ) +
    (J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2)) + 1 / τ
  set B_z1 : ℝ := s * (μ₂ ^ 2 / 4) + N * (μ₂ / (4 * l₂)) + μ₂ ^ 2 / Real.sqrt ξ +
    b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2)
  have hBpsi_nn : 0 ≤ B_psi := by positivity
  have hBz1_nn : 0 ≤ B_z1 := by positivity
  obtain ⟨M₀, hM₀, hL_equiv⟩ := lyapunovFunctional_equiv (ρ := ρ) (μ := μ) (J := J) (δ := δ)
    (ξ := ξ) (b := b) (η := η) (f := f) hτ hμ₁ hf_pot hN.le hcφ.le hcu.le
  set M : ℝ := max M₀ ((max B_psi B_z1 + 1) / C_E)
  have hM_ge : M₀ ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀ hM_ge
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hγ_equiv⟩ := hL_equiv M hM_ge
  obtain ⟨δ₀, hδ₀, hL1⟩ := energy_le_delta0_split (ρ := ρ) (μ := μ) (J := J) (δ := δ)
    (ξ := ξ) (b := b) (η := η) (f := f) (nonlinearityGrowth_continuous hf) hf_pot
  set β₁ : ℝ := min (s * ρ / 4)
    (min 1 (min (Real.sqrt ξ / 8) (min (N + Real.sqrt ξ) (2 * Real.exp (-2 * τ)))))
  have hβ₁ : 0 < β₁ := lt_min (by positivity)
    (lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  set γ : ℝ := (β₁ / δ₀) / γ₂
  have hγ : 0 < γ := by positivity
  refine ⟨γ₂ / γ₁, γ, by positivity, hγ, fun U₀ U hU hE₀ t ht => ?_⟩
  have hderiv_lyap : ∀ r : ℝ, 0 ≤ r →
      ∃ dℒ : ℝ,
        HasDerivWithinAt (fun q => lyapunovFunctional τ μ₁ f M N cφ cu (U q)) dℒ (Ici 0) r ∧
        dℒ ≤ -γ * lyapunovFunctional τ μ₁ f M N cφ cu (U r) := by
    intro r hr
    have hφ_bd : ‖h10Deriv (U r).toState.2.2.1‖ ≤ R₀ :=
      strongSolution_h10Deriv_phi_norm_le hτ hμ₂ hη_lo.le hη_hi.le hf hf_pot hU hE₀ hr
    obtain ⟨dE, hdE, hE_le⟩ := energy_hasDerivWithinAt_pos_le hτ hμ₂.le hf hU hr
    obtain ⟨dI₁, hdI₁, hI1_le⟩ :=
      functionalI1_hasDerivWithinAt_le hf hf_pot hR₀ zero_lt_one hU hr hφ_bd
    obtain ⟨dI₂, hdI₂, hI2_le⟩ :=
      functionalI2_hasDerivWithinAt_le (nonlinearityGrowth_continuous hf) hf_pot hμ₂.le hl₂ hl₂'
        hU hr
    obtain ⟨dI₃, hdI₃, hI3_le⟩ :=
      functionalI3_hasDerivWithinAt_le hsp hf hf_pot hR₀ hU hr hφ_bd
    obtain ⟨dΦ, dU, hdΦ, hdU, hbr_le⟩ := boundary_bracket_rescaled_le hf hf_pot hε hU hr
    have hdI₄ := functionalI4_hasDerivWithinAt hτ hU hr
    dsimp only at hdI₄
    have htot := ((((((hdE.const_mul M).add (hdI₁.const_mul s)).add (hdI₂.const_mul N)).add
      hdI₃).add hdΦ).add hdU).add hdI₄
    have htot' := htot.congr
      (f₁ := fun q => lyapunovFunctional τ μ₁ f M N cφ cu (U q))
      (fun q _ => by dsimp only [cφ, cu]; rw [lyapunovFunctional_def]; rfl)
      (by dsimp only [cφ, cu]; rw [lyapunovFunctional_def]; rfl)
    refine ⟨_, htot', ?_⟩
    set u := (U r).toState.1
    set v := (U r).toState.2.1
    set φ := (U r).toState.2.2.1
    set ψ := (U r).toState.2.2.2.1
    set z := (U r).toState.2.2.2.2
    set V_int := ∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2
    set Psi_int := ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2
    set PhiX_int := ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2
    set S_int := ∫ x in Ioo (0 : ℝ) 1,
      (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2
    set Z1_int := ∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2
    set F_int := ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x)
    set Z_int := ∫ p, (z p) ^ 2 ∂unitSquareMeasure
    have hV_nn : 0 ≤ V_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    have hPsi_nn : 0 ≤ Psi_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    have hPhiX_nn : 0 ≤ PhiX_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    have hS_nn : 0 ≤ S_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    have hZ1_nn : 0 ≤ Z1_int := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
    have hF_nn : 0 ≤ F_int := integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf_pot _).1
    have hZ_nn : 0 ≤ Z_int := integral_nonneg (μ := unitSquareMeasure) fun _ => sq_nonneg _
    rw [integral_rho_v_sq_add_J_psi_sq ρ J v ψ] at hI1_le
    have hE_mul := mul_le_mul_of_nonneg_left hE_le hM_pos.le
    have hI1_mul := mul_le_mul_of_nonneg_left hI1_le hs_pos.le
    have hI2_mul := mul_le_mul_of_nonneg_left hI2_le hN.le
    have hI4_bd := exp_neg_two_tau_mul_integral_le_functionalI4 hτ.le (U r)
    have hMC_ge : max B_psi B_z1 + 1 ≤ M * C_E :=
      (div_le_iff₀ hCE).mp (le_max_right M₀ _)
    have hV_c : -(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ ≤ -(s * ρ / 4) := by
      have h1 : N * (ρ * l₂') = s * ρ / 4 := by dsimp only [l₂']; field_simp [hN.ne']
      have h2 : 2 * ρ * ε / μ ≤ s * ρ / 2 := by
        have hε2 : ε ≤ s * μ / 4 := min_le_right _ _
        calc 2 * ρ * ε / μ ≤ 2 * ρ * (s * μ / 4) / μ := by gcongr
          _ = s * ρ / 2 := by field_simp [hμ.ne']; ring
      linarith only [h1, h2]
    have hPhi_c : K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib = -1 := by
      have hNl : N * (μ₂ * l₂ - δ) = -(K_phi + 1) := by
        dsimp only [N, l₂]
        field_simp [hμ₂.ne', hδ.ne']
        ring
      dsimp only [K_phi] at hNl
      linarith only [hNl]
    have hS_c : s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S ≤
        -(Real.sqrt ξ / 8) := by
      have hε1 : ε * A_S ≤ Real.sqrt ξ / 8 := by
        have hle := mul_le_mul_of_nonneg_right (min_le_left (Real.sqrt ξ / (8 * A_S)) (s * μ / 4))
          hAS.le
        have hid : Real.sqrt ξ / (8 * A_S) * A_S = Real.sqrt ξ / 8 := by
          field_simp [hAS.ne']
        linarith only [hle, hid]
      linarith only [hs_beta, hε1]
    have hPsi_c : -M * C_E - s * J + B_psi ≤ -1 := by
      have h1 : B_psi ≤ max B_psi B_z1 := le_max_left _ _
      have h2 : 0 ≤ s * J := mul_nonneg hs_pos.le hJ.le
      linarith only [hMC_ge, h1, h2]
    have hZ1_c : -M * C_E + B_z1 - Real.exp (-2 * τ) / τ ≤ 0 := by
      have h1 : B_z1 ≤ max B_psi B_z1 := le_max_right _ _
      have h2 : 0 ≤ Real.exp (-2 * τ) / τ := by positivity
      linarith only [hMC_ge, h1, h2]
    have hbr_le' := le_neg_add_sub (hbr_le.trans_eq (by ring :
      -dΦ - dU + 2 * ρ * ε / μ * V_int +
        (b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
          b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
          PhiX_int +
        (J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2)) * Psi_int +
        ε * (b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2) * S_int +
        b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2) * Z1_int =
      -dΦ - dU + (2 * ρ * ε / μ * V_int +
        (b ^ 2 * δ ^ 2 / (2 * ξ * ε) + b ^ 2 * δ ^ 2 / (4 * ξ * ε ^ 3) +
          b ^ 2 * δ ^ 2 / (2 * ξ) + ε / μ + 2 * ξ ^ 2 * ε / μ + 4 * ξ ^ 2 * ε / b ^ 2) *
          PhiX_int +
        (J * δ * b ^ 2 / (2 * ξ * ε) + b ^ 2 * μ₁ ^ 2 / (4 * ξ * ε ^ 2)) * Psi_int +
        ε * (b ^ 2 / 4 + 3 * ξ / μ + 6 * ξ / b ^ 2) * S_int +
        b ^ 2 * μ₂ ^ 2 / (4 * ξ * ε ^ 2) * Z1_int)))
    have h_sum_ineq :
        M * dE + s * dI₁ + N * dI₂ + dI₃ + dΦ + dU +
            (-2 * functionalI4 τ (U r) - (Real.exp (-2 * τ) / τ) * Z1_int +
              (1 / τ) * Psi_int) ≤
          (-(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ) * V_int +
            (-M * C_E - s * J + B_psi) * Psi_int +
            (K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib) * PhiX_int +
            (s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S) * S_int +
            (-(N + Real.sqrt ξ)) * F_int +
            (-M * C_E + B_z1 - Real.exp (-2 * τ) / τ) * Z1_int +
            (-2 * Real.exp (-2 * τ)) * Z_int := by
      have hsum5 := add_le_add (add_le_add (add_le_add hE_mul hI1_mul) (add_le_add hI2_mul hI3_le))
        hbr_le'
      have h2I4 : -2 * functionalI4 τ (U r) ≤ (-2 * Real.exp (-2 * τ)) * Z_int :=
        (mul_le_mul_of_nonpos_left hI4_bd (by norm_num)).trans_eq (by ring)
      have hI4_neg := add_le_add
        (sub_le_sub_right h2I4 (Real.exp (-2 * τ) / τ * Z1_int)) (le_refl ((1 / τ) * Psi_int))
      have hsum6 := add_le_add hsum5 hI4_neg
      have hLHS :
          M * dE + s * dI₁ + N * dI₂ + dI₃ + dΦ + dU +
              (-2 * functionalI4 τ (U r) - (Real.exp (-2 * τ) / τ) * Z1_int +
                (1 / τ) * Psi_int) =
            M * dE + s * dI₁ + (N * dI₂ + dI₃) + (dΦ + dU) +
              (-2 * functionalI4 τ (U r) - (Real.exp (-2 * τ) / τ) * Z1_int +
                (1 / τ) * Psi_int) := by
        ring
      refine hLHS.trans_le (hsum6.trans_eq ?_)
      dsimp only [C_E, K_phi1, K_phi3, K_phib, B_psi, B_z1, A_S]
      ring
    have hV_term : (-(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ) * V_int ≤ -β₁ * V_int :=
      mul_le_mul_of_nonneg_right
        (hV_c.trans (neg_le_neg (min_le_left _ _))) hV_nn
    have hPsi_term : (-M * C_E - s * J + B_psi) * Psi_int ≤ -β₁ * Psi_int :=
      mul_le_mul_of_nonneg_right
        (hPsi_c.trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _)))) hPsi_nn
    have hPhi_term : (K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib) * PhiX_int ≤ -β₁ * PhiX_int :=
      mul_le_mul_of_nonneg_right
        (hPhi_c.le.trans (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _)))) hPhiX_nn
    have hS_term :
        (s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S) * S_int ≤
          -β₁ * S_int :=
      mul_le_mul_of_nonneg_right
        (hS_c.trans (neg_le_neg (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))))) hS_nn
    have hF_term : (-(N + Real.sqrt ξ)) * F_int ≤ -β₁ * F_int :=
      mul_le_mul_of_nonneg_right
        (neg_le_neg (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _))))) hF_nn
    have hZ1_term : (-M * C_E + B_z1 - Real.exp (-2 * τ) / τ) * Z1_int ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hZ1_c hZ1_nn
    have hZ_term : (-2 * Real.exp (-2 * τ)) * Z_int ≤ -β₁ * Z_int := by
      have hcZ : -2 * Real.exp (-2 * τ) ≤ -β₁ :=
        (neg_mul 2 (Real.exp (-2 * τ))).trans_le
          (neg_le_neg (le_trans (min_le_right (s * ρ / 4) _)
            (le_trans (min_le_right 1 _) (le_trans (min_le_right (Real.sqrt ξ / 8) _)
              (min_le_right (N + Real.sqrt ξ) (2 * Real.exp (-2 * τ)))))))
      exact mul_le_mul_of_nonneg_right hcZ hZ_nn
    have hE_bd_r : porousElasticEnergy ρ μ J δ ξ b η f (U r) ≤
        δ₀ * (V_int + Psi_int + PhiX_int + S_int + F_int + Z_int) := hL1 (U r)
    have hE_div : porousElasticEnergy ρ μ J δ ξ b η f (U r) / δ₀ ≤
        V_int + Psi_int + PhiX_int + S_int + F_int + Z_int :=
      (div_le_iff₀ hδ₀).mpr (hE_bd_r.trans_eq (mul_comm _ _))
    have hL_bd_r := (hγ_equiv (U r)).2
    have h_sum_neg :
        (-(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ) * V_int +
            (-M * C_E - s * J + B_psi) * Psi_int +
            (K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib) * PhiX_int +
            (s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S) * S_int +
            (-(N + Real.sqrt ξ)) * F_int +
            (-M * C_E + B_z1 - Real.exp (-2 * τ) / τ) * Z1_int +
            (-2 * Real.exp (-2 * τ)) * Z_int ≤
          -(β₁ * (V_int + Psi_int + PhiX_int + S_int + F_int + Z_int)) := by
      have hsum7 := add_le_add
        (add_le_add (add_le_add (add_le_add hV_term hPsi_term) (add_le_add hPhi_term hS_term))
          (add_le_add hF_term hZ1_term))
        hZ_term
      exact (by ring :
        (-(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ) * V_int +
            (-M * C_E - s * J + B_psi) * Psi_int +
            (K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib) * PhiX_int +
            (s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S) * S_int +
            (-(N + Real.sqrt ξ)) * F_int +
            (-M * C_E + B_z1 - Real.exp (-2 * τ) / τ) * Z1_int +
            (-2 * Real.exp (-2 * τ)) * Z_int =
          ((-(s * ρ) + N * (ρ * l₂') + 2 * ρ * ε / μ) * V_int +
              (-M * C_E - s * J + B_psi) * Psi_int +
              ((K_phi1 + N * (μ₂ * l₂ - δ) + K_phi3 + K_phib) * PhiX_int +
                (s * (3 * (μ * ξ / b ^ 2 - 1) + 1) - 3 * Real.sqrt ξ / 8 + ε * A_S) * S_int)) +
            (-(N + Real.sqrt ξ) * F_int +
              (-M * C_E + B_z1 - Real.exp (-2 * τ) / τ) * Z1_int) +
            (-2 * Real.exp (-2 * τ)) * Z_int).trans_le (hsum7.trans_eq (by ring))
    have h1 : -(β₁ * (V_int + Psi_int + PhiX_int + S_int + F_int + Z_int)) ≤
        -(β₁ * (porousElasticEnergy ρ μ J δ ξ b η f (U r) / δ₀)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hE_div hβ₁.le)
    have h2 : -(β₁ * (porousElasticEnergy ρ μ J δ ξ b η f (U r) / δ₀)) =
        -((β₁ / δ₀) * porousElasticEnergy ρ μ J δ ξ b η f (U r)) := by ring
    have h3 : -((β₁ / δ₀) * porousElasticEnergy ρ μ J δ ξ b η f (U r)) ≤
        -γ * lyapunovFunctional τ μ₁ f M N cφ cu (U r) := by
      have hm := neg_le_neg (mul_le_mul_of_nonneg_left hL_bd_r hγ.le)
      refine (Eq.trans_le ?_ hm).trans_eq (by ring)
      dsimp only [γ]
      field_simp [hγ₂.ne', hδ₀.ne']
    exact (h_sum_ineq.trans h_sum_neg).trans ((h1.trans_eq h2).trans h3)
  obtain ⟨hU_cont, hU0, _⟩ := (isPorousElasticStrongSolution_iff f U₀ U).mp hU
  exact exponential_decay_of_lyapunov_deriv hf hγ₁ hγ_equiv hU_cont hU0 hderiv_lyap ht

/-! ### Section 3: Extension to mild solutions and Theorem 4.1 (`\label{T:4:1}`) -/

private lemma lipschitz_ball_porousElasticNonlinearityES {ρ μ J δ ξ b η k₀ θ : ℝ}
    {f : ℝ → ℝ} [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) :
    ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Metric.closedBall (0 : EnergySpace ρ μ J δ ξ b η) r,
        ∀ y ∈ Metric.closedBall (0 : EnergySpace ρ μ J δ ξ b η) r,
          ‖porousElasticNonlinearity ρ μ J δ ξ b η f x -
            porousElasticNonlinearity ρ μ J δ ξ b η f y‖ ≤ L * ‖x - y‖ := by
  intro r _
  obtain ⟨L, hL⟩ := lipschitzOnWith_porousElasticNonlinearity
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) (M := r) hf
  refine ⟨(L : ℝ), L.2, fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy

/-- **Exponential decay along mild solutions (`\eqref{4:39}`)**: for any initial datum `U₀ ∈ ℋ`
and global mild solution `U` starting at `U₀`, under `\eqref{2:1}`–`\eqref{2:2}`, `\eqref{1:6}`,
and `τ μ₂ < η < τ (2 μ₁ - μ₂)`, there exist `K > 0` and `γ > 0` such that
`E(U(t)) ≤ K E(U₀) e^{-γ t}` for all `t ≥ 0`. -/
theorem exponential_decay_mildSolution {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ < η) (hη_hi : η < τ * (2 * μ₁ - μ₂))
    (hsp : ρ / μ = J / δ)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticMildSolution S f U₀ U) :
    ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
      ∀ t : ℝ, 0 ≤ t →
        porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
          K * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
  set E_bd : ℝ := porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := exponential_decay_strongSolution_sublevel
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η)
    hτ hμ₁ hμ₂ hη_lo hη_hi hsp hf hf_pot E_bd
  refine ⟨K, γ, hK, hγ, fun t ht => ?_⟩
  have hdense : ∀ n : ℕ, ∃ W : EnergySpace ρ μ J δ ξ b η,
      W ∈ operatorDomain ρ μ J δ ξ b η ∧ dist W U₀ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨W, hW_dom, hW_dist⟩ := Metric.mem_closure_iff.mp (dense_operatorDomain U₀)
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨W, hW_dom, by rwa [dist_comm]⟩
  choose W hW_dom hW_dist using hdense
  have hW_tend : Tendsto W atTop (𝓝 U₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun n hn => (hW_dist n).trans (lt_of_le_of_lt ?_ hN₀)⟩
    gcongr
  have hEW_tend : Tendsto (fun n => porousElasticEnergy ρ μ J δ ξ b η f (W n))
      atTop (𝓝 (porousElasticEnergy ρ μ J δ ξ b η f U₀)) :=
    (continuous_porousElasticEnergy hf).continuousAt.tendsto.comp hW_tend
  have hEW_ev : ∀ᶠ n in atTop, porousElasticEnergy ρ μ J δ ξ b η f (W n) ≤ E_bd := by
    have hball : Iio E_bd ∈ 𝓝 (porousElasticEnergy ρ μ J δ ξ b η f U₀) :=
      Iio_mem_nhds (by dsimp only [E_bd]; linarith)
    filter_upwards [hEW_tend hball] with n hn
    exact hn.le
  have hUn : ∀ n : ℕ, ∃ U_n : ℝ → EnergySpace ρ μ J δ ξ b η,
      IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f (W n) U_n :=
    fun n => exists_strongSolution_of_mem_operatorDomain hτ hμ₂ hη_lo.le hη_hi.le hf hf_pot hgen
      (hW_dom n)
  choose U_n hU_n using hUn
  set R : ℝ := Real.sqrt (2 * E_bd) + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨L_R, hLR_nn, hLR⟩ := lipschitz_ball_porousElasticNonlinearityES
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) hf R hR_nn
  let F_R := truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R
  have hF_lip : ∀ x y : EnergySpace ρ μ J δ ξ b η, ‖F_R x - F_R y‖ ≤ (2 * L_R) * ‖x - y‖ :=
    fun x y => norm_truncateLipschitz_sub_le hR_nn hLR_nn hLR x y
  have hU_bd : ∀ s : ℝ, 0 ≤ s → ‖U s‖ ≤ R := by
    intro s hs
    have hE := energy_le_initial_of_mild hτ hμ₂ hη_lo.le hη_hi.le hf hf_pot hgen hU hs
    have hn := half_norm_sq_le_energy hf_pot (U s)
    have hsq : ‖U s‖ ^ 2 ≤ 2 * E_bd := by dsimp only [E_bd]; linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans (by dsimp only [R]; linarith)
  have hUn_bd : ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s → ‖U_n n s‖ ≤ R := by
    filter_upwards [hEW_ev] with n hn s hs
    have hE := energy_le_initial_of_strong hτ hμ₂ hη_lo.le hη_hi.le hf (hU_n n) hs
    have hnorm := half_norm_sq_le_energy hf_pot (U_n n s)
    have hsq : ‖U_n n s‖ ^ 2 ≤ 2 * E_bd := by linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans (by dsimp only [R]; linarith)
  have hmU : FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
      F_R U₀ t U := by
    have hU' := (isPorousElasticMildSolution_iff S f U₀ U).mp hU
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨hU'.1.mono Icc_subset_Ici_self, fun s hs => ?_⟩
    rw [hU'.2.2 s hs.1]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    dsimp only [F_R]
    rw [truncateLipschitz_eq_of_norm_le _ (hU_bd r hr.1)]
  have hUn_dist : ∀ᶠ n in atTop,
      ‖U_n n t - U t‖ ≤ Real.exp (2 * L_R * t) * ‖W n - U₀‖ := by
    filter_upwards [hUn_bd] with n hbd
    have hm_n : FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
        F_R (W n) t (U_n n) := by
      have hm := (hU_n n).isMildSolution hf hgen
      have hU' := (isPorousElasticMildSolution_iff S f (W n) (U_n n)).mp hm
      rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
      refine ⟨hU'.1.mono Icc_subset_Ici_self, fun s hs => ?_⟩
      rw [hU'.2.2 s hs.1]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.1] at hr
      dsimp only [F_R]
      rw [truncateLipschitz_eq_of_norm_le _ (hbd r hr.1)]
    have hgr := norm_semilinearMildSolutionOn_sub_le S.hasGrowthBound
      (by positivity : 0 ≤ 2 * L_R) hF_lip hm_n hmU t (right_mem_Icc.mpr ht)
    simpa only [max_self, zero_mul, Real.exp_zero, one_mul, zero_add] using hgr
  have hUnt_tend : Tendsto (fun n => U_n n t) atTop (𝓝 (U t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC_pos : 0 < Real.exp (2 * L_R * t) := Real.exp_pos _
    rw [Metric.tendsto_atTop] at hW_tend
    obtain ⟨N₁, hN₁⟩ := hW_tend (ε / Real.exp (2 * L_R * t)) (div_pos hε hC_pos)
    rw [Filter.eventually_atTop] at hUn_dist
    obtain ⟨N₂, hN₂⟩ := hUn_dist
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hd : ‖W n - U₀‖ < ε / Real.exp (2 * L_R * t) := by
      rw [← dist_eq_norm]; exact hN₁ n (le_trans (le_max_left _ _) hn)
    calc ‖U_n n t - U t‖
        ≤ Real.exp (2 * L_R * t) * ‖W n - U₀‖ := hN₂ n (le_trans (le_max_right _ _) hn)
      _ < Real.exp (2 * L_R * t) * (ε / Real.exp (2 * L_R * t)) :=
          mul_lt_mul_of_pos_left hd hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hLHS_tend : Tendsto (fun n => porousElasticEnergy ρ μ J δ ξ b η f (U_n n t))
      atTop (𝓝 (porousElasticEnergy ρ μ J δ ξ b η f (U t))) :=
    (continuous_porousElasticEnergy hf).continuousAt.tendsto.comp hUnt_tend
  have hRHS_tend :
      Tendsto (fun n => K * porousElasticEnergy ρ μ J δ ξ b η f (W n) * Real.exp (-γ * t))
        atTop (𝓝 (K * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t))) :=
    (tendsto_const_nhds.mul hEW_tend).mul tendsto_const_nhds
  have hbound_ev : ∀ᶠ n in atTop,
      porousElasticEnergy ρ μ J δ ξ b η f (U_n n t) ≤
        K * porousElasticEnergy ρ μ J δ ξ b η f (W n) * Real.exp (-γ * t) := by
    filter_upwards [hEW_ev] with n hn
    exact hdecay (W n) (U_n n) (hU_n n) hn t ht
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend hbound_ev

/-- Under `0 < τ`, `0 < μ₂`, and `μ₂ < μ₁`, the open weight interval `(τ μ₂, τ (2 μ₁ - μ₂))`
is nonempty (`η = τ μ₁`). -/
theorem exists_strict_eta_of_mu2_lt_mu1 {τ μ₁ μ₂ : ℝ} (hτ : 0 < τ) (hμ₂ : 0 < μ₂)
    (hμ₂₁ : μ₂ < μ₁) :
    ∃ η : ℝ, 0 < η ∧ τ * μ₂ < η ∧ η < τ * (2 * μ₁ - μ₂) := by
  refine ⟨τ * μ₁, mul_pos hτ (hμ₂.trans hμ₂₁), ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left hμ₂₁ hτ
  · exact mul_lt_mul_of_pos_left (by linarith) hτ

/-- **Theorem 4.1 (`\label{T:4:1}`, `\eqref{4:39}`)**: assuming `\eqref{2:1}`–`\eqref{2:2}`,
`0 < μ₂ < μ₁`, and `\eqref{1:6}` (`ρ / μ = J / δ`), for the admissible weight `η = τ μ₁` from
`\eqref{3:4}` and the contraction semigroup `S` generated by `𝒜`, every mild solution `U(t)` of
`\eqref{3:1}` satisfies `E(U(t)) ≤ C e^{-γ t}` (`\eqref{4:39}`) and
`E(U(t)) ≤ C' E(U₀) e^{-γ t}` for all `t ≥ 0` with constants `C, C', γ > 0`. -/
theorem porousElastic_exponential_stability {ρ μ J δ ξ b τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₂₁ : μ₂ < μ₁)
    (hsp : ρ / μ = J / δ)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) :
    ∃ η : ℝ, ∃ hη : 0 < η,
      let _ : Fact (0 < η) := ⟨hη⟩
      τ * μ₂ < η ∧ η < τ * (2 * μ₁ - μ₂) ∧
      ∃ S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η),
        S.toStronglyContinuousSemigroup.generator =
          porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ∧
        ∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U : ℝ → EnergySpace ρ μ J δ ξ b η),
          IsPorousElasticMildSolution S f U₀ U →
            ∃ C C' γ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ ∧
              ∀ t : ℝ, 0 ≤ t →
                porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤ C * Real.exp (-γ * t) ∧
                porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
                  C' * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
  obtain ⟨η, hη, hη_lo, hη_hi⟩ := exists_strict_eta_of_mu2_lt_mu1 hτ hμ₂ hμ₂₁
  let : Fact (0 < η) := ⟨hη⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := ρ) (μ := μ) (J := J)
    (δ := δ) (ξ := ξ) (b := b) (η := η) hτ hμ₁ hμ₂ hη_lo.le hη_hi.le
  refine ⟨η, hη, hη_lo, hη_hi, S, hgen, fun U₀ U hU => ?_⟩
  obtain ⟨C', γ, hC', hγ, hdec⟩ :=
    exponential_decay_mildSolution hτ hμ₁ hμ₂ hη_lo hη_hi hsp hf hf_pot hgen hU
  set C : ℝ := max (C' * porousElasticEnergy ρ μ J δ ξ b η f U₀) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, C', γ, hC, hC', hγ, fun t ht => ?_⟩
  have hdt := hdec t ht
  have hC_ge : C' * porousElasticEnergy ρ μ J δ ξ b η f U₀ ≤ C := le_max_left _ _
  exact ⟨hdt.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le), hdt⟩

/-! ### Section 4: Non-vacuity witness on a nontrivial strong solution -/

/-- The cubic nonlinearity `f(x) = x³` satisfies `\eqref{2:1}` with `k₀ = 3` and `θ = 2`. -/
theorem cubic_nonlinearityGrowth : NonlinearityGrowth (fun x : ℝ => x ^ 3) 3 2 := by
  rw [nonlinearityGrowth_iff]
  refine ⟨by norm_num, by norm_num, fun x y => ?_⟩
  have hfac : x ^ 3 - y ^ 3 = (x ^ 2 + x * y + y ^ 2) * (x - y) := by ring
  have hq : |x ^ 2 + x * y + y ^ 2| ≤ 3 * (|x| ^ (2 : ℝ) + |y| ^ (2 : ℝ)) := by
    have h2x : |x| ^ (2 : ℝ) = x ^ 2 := by norm_cast; exact sq_abs x
    have h2y : |y| ^ (2 : ℝ) = y ^ 2 := by norm_cast; exact sq_abs y
    rw [h2x, h2y, abs_of_nonneg (by nlinarith [sq_nonneg (x + y / 2)])]
    nlinarith [sq_nonneg (x - y)]
  rw [hfac, abs_mul]
  calc |x ^ 2 + x * y + y ^ 2| * |x - y|
      ≤ (3 * (|x| ^ (2 : ℝ) + |y| ^ (2 : ℝ))) * |x - y| :=
        mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    _ = 3 * (|x| ^ (2 : ℝ) + |y| ^ (2 : ℝ)) * |x - y| := by ring

/-- The cubic nonlinearity `f(x) = x³` satisfies `\eqref{2:2}` with `\hat{f}(x) = x⁴ / 4`. -/
theorem cubic_nonlinearityPotential : NonlinearityPotential (fun x : ℝ => x ^ 3) := by
  rw [nonlinearityPotential_iff]
  intro x
  have hpot : nonlinearityPotential (fun x : ℝ => x ^ 3) x = x ^ 4 / 4 := by
    rw [nonlinearityPotential_eq]
    simp [integral_pow]; ring
  rw [hpot]
  exact ⟨by positivity, by nlinarith [sq_nonneg (x ^ 2)]⟩

private lemma nonempty_admissible_porousElastic_witness_gen
    {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ < η) (hη_hi : η < τ * (2 * μ₁ - μ₂)) (hsp : ρ / μ = J / δ) :
    ∃ (U₀ : EnergySpace ρ μ J δ ξ b η)
      (S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η))
      (U : ℝ → EnergySpace ρ μ J δ ξ b η),
      let f : ℝ → ℝ := fun x => x ^ 3
      U₀ ∈ operatorDomain ρ μ J δ ξ b η ∧
      U₀ ≠ 0 ∧
      0 < porousElasticEnergy ρ μ J δ ξ b η f U₀ ∧
      NonlinearityGrowth f 3 2 ∧
      NonlinearityPotential f ∧
      S.toStronglyContinuousSemigroup.generator =
        porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ∧
      IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ∧
      IsPorousElasticMildSolution S f U₀ U ∧
      ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
        ∀ t : ℝ, 0 ≤ t →
          porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
            K * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-γ * t) := by
  let f : ℝ → ℝ := fun x => x ^ 3
  have hf : NonlinearityGrowth f 3 2 := cubic_nonlinearityGrowth
  have hf_pot : NonlinearityPotential f := cubic_nonlinearityPotential
  let V : EnergySpace ρ μ J δ ξ b η := ⟨(0, constUnitL2 1, 0, 0, 0)⟩
  have hV_ne : V ≠ 0 := by
    intro h0
    have h1 := congrArg (fun W : EnergySpace ρ μ J δ ξ b η => ‖W.toState.2.1‖ ^ 2) h0
    dsimp only [V] at h1
    rw [EnergySpace.toState_zero, Prod.snd_zero, Prod.fst_zero, norm_zero, zero_pow two_ne_zero,
      l2_norm_sq_eq_integral] at h1
    have hae : (fun x => (constUnitL2 1 x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => (1 : ℝ) := by
      filter_upwards [constUnitL2_ae_eq 1] with x hx
      rw [hx]; norm_num
    have hint : ∫ x in Ioo (0 : ℝ) 1, (constUnitL2 1 x) ^ 2 = 1 := by
      change ∫ x, (constUnitL2 1 x) ^ 2 ∂unitIntervalMeasure = 1
      rw [integral_congr_ae hae, integral_const, Measure.real, unitIntervalMeasure_def,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, one_smul]
    linarith
  obtain ⟨⟨U₀, hU₀_dom⟩, hU₀_eq⟩ := surjective_id_sub_porousElasticOperator
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η)
    (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) hτ hμ₁ hμ₂ V
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    have h0_sub : U₀ - porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U₀, hU₀_dom⟩ = 0 := by
      have hdom0 :
          (⟨U₀, hU₀_dom⟩ : (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain) = 0 :=
        Subtype.ext h0
      rw [hdom0, (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).map_zero, h0, sub_zero]
    exact hV_ne (hU₀_eq.symm.trans h0_sub)
  have hE₀_pos : 0 < porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
    have h1 := half_norm_sq_le_energy hf_pot U₀
    have hnorm_pos : 0 < (1 / 2 : ℝ) * ‖U₀‖ ^ 2 := by
      have hn : 0 < ‖U₀‖ := norm_pos_iff.mpr hU₀_ne
      positivity
    exact lt_of_lt_of_le hnorm_pos h1
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η)
    hτ hμ₁ hμ₂ hη_lo.le hη_hi.le
  obtain ⟨U, hU_str⟩ := exists_strongSolution_of_mem_operatorDomain
    (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) hτ hμ₂ hη_lo.le hη_hi.le hf hf_pot hgen hU₀_dom
  have hU_mild := hU_str.isMildSolution hf hgen
  obtain ⟨K, γ, hK, hγ, hdec⟩ := exponential_decay_mildSolution
    hτ hμ₁ hμ₂ hη_lo hη_hi hsp hf hf_pot hgen hU_mild
  exact ⟨U₀, S, U, hU₀_dom, hU₀_ne, hE₀_pos, hf, hf_pot, hgen, hU_str, hU_mild, K, γ, hK, hγ, hdec⟩

/-- Non-vacuity witness: concrete parameters `(ρ, μ, J, δ, ξ, b, τ, μ₁, μ₂, η)` with
`b² ≤ μ ξ`, `ρ / μ = J / δ`, `τ μ₂ < η < τ (2 μ₁ - μ₂)`, cubic forcing `f(x) = x³` satisfying
`\eqref{2:1}`–`\eqref{2:2}`, and a nonzero strong (and mild) solution `U(t)` with positive initial
energy satisfying both global well-posedness (Theorem 3.1) and exponential decay (Theorem 4.1). -/
theorem nonempty_admissible_porousElastic_witness :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
    let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
    ∃ (U₀ : EnergySpace 1 1 1 1 1 1 2)
      (S : ContractionSemigroup (EnergySpace 1 1 1 1 1 1 2))
      (U : ℝ → EnergySpace 1 1 1 1 1 1 2),
      let f : ℝ → ℝ := fun x => x ^ 3
      U₀ ∈ operatorDomain 1 1 1 1 1 1 2 ∧
      U₀ ≠ 0 ∧
      0 < porousElasticEnergy 1 1 1 1 1 1 2 f U₀ ∧
      NonlinearityGrowth f 3 2 ∧
      NonlinearityPotential f ∧
      S.toStronglyContinuousSemigroup.generator =
        porousElasticOperator 1 1 1 1 1 1 2 1 2 1 ∧
      IsPorousElasticStrongSolution (τ := 1) (μ₁ := 2) (μ₂ := 1) f U₀ U ∧
      IsPorousElasticMildSolution S f U₀ U ∧
      ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
        ∀ t : ℝ, 0 ≤ t →
          porousElasticEnergy 1 1 1 1 1 1 2 f (U t) ≤
            K * porousElasticEnergy 1 1 1 1 1 1 2 f U₀ * Real.exp (-γ * t) :=
  @nonempty_admissible_porousElastic_witness_gen 1 1 1 1 1 1 2 1 2 1
    ⟨zero_lt_one⟩ ⟨zero_lt_one⟩ ⟨zero_lt_one⟩ ⟨zero_lt_one⟩ ⟨zero_lt_one⟩
    ⟨zero_lt_two⟩ ⟨one_ne_zero⟩ ⟨by norm_num⟩
    zero_lt_one zero_lt_two zero_lt_one (by norm_num) (by norm_num) rfl

end Papers.arxiv_2212_03585

end
