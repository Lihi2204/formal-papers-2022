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

public import Papers.arxiv_2212_03585.LyapunovFunctional

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multiplier Time Derivatives Along Strong Solutions (Lemmas 4.2 and 4.3)

This module proves componentwise `HasDerivWithinAt` differentiation along strong solutions of
`\eqref{3:1}`, derives the exact time derivative identity `\eqref{4:4}` and inequality
`\eqref{4:3}` for `I₁(t)` (Lemma 4.2 `\label{L:4:2}`), and derives the exact time derivative
identity `\eqref{4:8}` and repaired inequality `\eqref{4:7}` for `I₂(t)`
(Lemma 4.3 `\label{L:4:3}`).

## Main declarations

* `strongSolution_component_derivs`: componentwise `HasDerivWithinAt` on `[0, ∞)` along any
  `IsPorousElasticStrongSolution`.
* `functionalI1_hasDerivWithinAt`: exact time derivative `\eqref{4:4}` of `I₁(t)`.
* `functionalI1_hasDerivWithinAt_le`: Lemma 4.2 (`\label{L:4:2}`, `\eqref{4:3}`).
* `functionalI2_hasDerivWithinAt`: exact time derivative `\eqref{4:8}` of `I₂(t)`.
* `functionalI2_hasDerivWithinAt_le`: Lemma 4.3 (`\label{L:4:3}`, `\eqref{4:7}` repaired).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 4:
  Lemma 4.2 `\label{L:4:2}` (`\eqref{4:3}`–`\eqref{4:6a}`), Lemma 4.3 `\label{L:4:3}`
  (`\eqref{4:7}`–`\eqref{4:12}`).

## Formalization notes

* `\eqref{4:6a}` (line 570) omits the `‖φ_x‖^θ` factor arising from `‖φ‖_{2(θ+1)}^θ`; here
  `functionalI1_hasDerivWithinAt_le` uses `integral_nonlinearity_mul_le` under `‖φ_x‖ ≤ R₀` with
  `c₁ = k₀ R₀^θ`.
* `\eqref{4:7}` (line 580) writes `μ₂² c_p / (4 λ₂)` instead of `μ₂ c_p / (4 λ₂)` from
  `\eqref{4:11}` (line 601); `functionalI2_hasDerivWithinAt_le` proves the true `μ₂ / (4 λ₂)`
  bound (with Poincaré constant `c_p = 1`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalMD :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma l2_inner_eq_integralMD (g h : L2Space) :
    ⟪g, h⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, g x * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

/-! ### Section 1: Componentwise derivatives along a strong solution -/

/-- Along any strong solution `U(t)` to `\eqref{3:1}`, all five state components and their
`H¹₀(0, 1)` values and derivatives are differentiable within `[0, ∞)` at every `t ≥ 0` with
derivatives given by `𝒜 U(t) + ℱ(U(t))`. -/
theorem strongSolution_component_derivs {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ _ : U t ∈ operatorDomain ρ μ J δ ξ b η,
      let (u, v, φ, ψ, z) := (U t).toState
      HasDerivWithinAt (fun s => h10Val (U s).toState.1) v (Ici 0) t ∧
      HasDerivWithinAt (fun s => h10Deriv (U s).toState.1) (h10Deriv (h10Lift v)) (Ici 0) t ∧
      HasDerivWithinAt (fun s => (U s).toState.2.1)
        ((μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ) (Ici 0) t ∧
      HasDerivWithinAt (fun s => h10Val (U s).toState.2.2.1) ψ (Ici 0) t ∧
      HasDerivWithinAt (fun s => h10Deriv (U s).toState.2.2.1)
        (h10Deriv (h10Lift ψ)) (Ici 0) t ∧
      HasDerivWithinAt (fun s => (U s).toState.2.2.2.1)
        ((δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ) (Ici 0) t ∧
      HasDerivWithinAt (fun s => (U s).toState.2.2.2.2) ((-τ⁻¹) • delayDerivY z) (Ici 0) t := by
  obtain ⟨_, _, U'fun, _, hU'spec⟩ := (isPorousElasticStrongSolution_iff f U₀ U).mp hU
  obtain ⟨hdom, hder, heq⟩ := hU'spec t ht
  rw [heq] at hder
  set U' : EnergySpace ρ μ J δ ξ b η :=
    porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hdom⟩ +
      porousElasticNonlinearity ρ μ J δ ξ b η f (U t)
  refine ⟨hdom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp : HasDerivWithinAt (fun s => h10ValCLM (projU ρ μ J δ ξ b η (U s)))
        (h10ValCLM (projU ρ μ J δ ξ b η U')) (Ici 0) t :=
      (h10ValCLM.comp (projU ρ μ J δ ξ b η)).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => h10ValCLM (projU ρ μ J δ ξ b η (U s))) =
        fun s => h10Val (U s).toState.1 := by
      ext1 s; simp
    have hval : h10ValCLM (projU ρ μ J δ ξ b η U') = (U t).toState.2.1 := by
      dsimp only [U']
      rw [h10ValCLM_apply, projU_apply, EnergySpace.toState_add, Prod.fst_add,
        porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
      exact h10Val_h10Lift hdom.2.1
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => h10DerivCLM (projU ρ μ J δ ξ b η (U s)))
        (h10DerivCLM (projU ρ μ J δ ξ b η U')) (Ici 0) t :=
      (h10DerivCLM.comp (projU ρ μ J δ ξ b η)).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => h10DerivCLM (projU ρ μ J δ ξ b η (U s))) =
        fun s => h10Deriv (U s).toState.1 := by
      ext1 s; simp
    have hval : h10DerivCLM (projU ρ μ J δ ξ b η U') = h10Deriv (h10Lift (U t).toState.2.1) := by
      dsimp only [U']
      rw [h10DerivCLM_apply, projU_apply, EnergySpace.toState_add, Prod.fst_add,
        porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => projV ρ μ J δ ξ b η (U s))
        (projV ρ μ J δ ξ b η U') (Ici 0) t :=
      (projV ρ μ J δ ξ b η).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => projV ρ μ J δ ξ b η (U s)) = fun s => (U s).toState.2.1 := by
      ext1 s; simp
    have hval : projV ρ μ J δ ξ b η U' =
        (μ / ρ) • weakSecondDeriv (U t).toState.1 + (b / ρ) • h10Deriv (U t).toState.2.2.1 := by
      dsimp only [U']
      rw [projV_apply, EnergySpace.toState_add, Prod.snd_add, Prod.fst_add,
        porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => h10ValCLM (projPhi ρ μ J δ ξ b η (U s)))
        (h10ValCLM (projPhi ρ μ J δ ξ b η U')) (Ici 0) t :=
      (h10ValCLM.comp (projPhi ρ μ J δ ξ b η)).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => h10ValCLM (projPhi ρ μ J δ ξ b η (U s))) =
        fun s => h10Val (U s).toState.2.2.1 := by
      ext1 s; simp
    have hval : h10ValCLM (projPhi ρ μ J δ ξ b η U') = (U t).toState.2.2.2.1 := by
      dsimp only [U']
      rw [h10ValCLM_apply, projPhi_apply, EnergySpace.toState_add, Prod.snd_add, Prod.snd_add,
        Prod.fst_add, porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
      exact h10Val_h10Lift hdom.2.2.2.1
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => h10DerivCLM (projPhi ρ μ J δ ξ b η (U s)))
        (h10DerivCLM (projPhi ρ μ J δ ξ b η U')) (Ici 0) t :=
      (h10DerivCLM.comp (projPhi ρ μ J δ ξ b η)).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => h10DerivCLM (projPhi ρ μ J δ ξ b η (U s))) =
        fun s => h10Deriv (U s).toState.2.2.1 := by
      ext1 s; simp
    have hval : h10DerivCLM (projPhi ρ μ J δ ξ b η U') =
        h10Deriv (h10Lift (U t).toState.2.2.2.1) := by
      dsimp only [U']
      rw [h10DerivCLM_apply, projPhi_apply, EnergySpace.toState_add, Prod.snd_add, Prod.snd_add,
        Prod.fst_add, porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => projPsi ρ μ J δ ξ b η (U s))
        (projPsi ρ μ J δ ξ b η U') (Ici 0) t :=
      (projPsi ρ μ J δ ξ b η).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => projPsi ρ μ J δ ξ b η (U s)) = fun s => (U s).toState.2.2.2.1 := by
      ext1 s; simp
    have hval : projPsi ρ μ J δ ξ b η U' =
        (δ / J) • weakSecondDeriv (U t).toState.2.2.1 - (b / J) • h10Deriv (U t).toState.1 -
          (ξ / J) • h10Val (U t).toState.2.2.1 - (μ₁ / J) • (U t).toState.2.2.2.1 -
          (μ₂ / J) • delayTraceOne (U t).toState.2.2.2.2 +
          (-J⁻¹) • compH10L2 f (U t).toState.2.2.1 := by
      dsimp only [U']
      rw [projPsi_apply, EnergySpace.toState_add, Prod.snd_add, Prod.snd_add, Prod.snd_add,
        Prod.fst_add, porousElasticOperator_apply, porousElasticNonlinearity_toState]
    rwa [hfn, hval] at hcomp
  · have hcomp : HasDerivWithinAt (fun s => projZ ρ μ J δ ξ b η (U s))
        (projZ ρ μ J δ ξ b η U') (Ici 0) t :=
      (projZ ρ μ J δ ξ b η).hasFDerivAt.comp_hasDerivWithinAt t hder
    have hfn : (fun s => projZ ρ μ J δ ξ b η (U s)) = fun s => (U s).toState.2.2.2.2 := by
      ext1 s; simp
    have hval : projZ ρ μ J δ ξ b η U' = (-τ⁻¹) • delayDerivY (U t).toState.2.2.2.2 := by
      dsimp only [U']
      rw [projZ_apply, EnergySpace.toState_add, Prod.snd_add, Prod.snd_add, Prod.snd_add,
        Prod.snd_add, porousElasticOperator_apply, porousElasticNonlinearity_toState]
      simp only [add_zero]
    rwa [hfn, hval] at hcomp

/-! ### Section 2: Derivative of `I₁(t)` and Lemma 4.2 (`\label{L:4:2}`) -/

/-- Exact time derivative `\eqref{4:4}` of `I₁(t)` along a strong solution to `\eqref{3:1}`. -/
theorem functionalI1_hasDerivWithinAt {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_cont : Continuous f)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (u, v, φ, ψ, z) := (U t).toState
    HasDerivWithinAt (fun s => functionalI1 μ₁ (U s))
      (-(∫ x in Ioo (0 : ℝ) 1, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2)) +
        δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (μ - b ^ 2 / ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) +
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)
      (Ici 0) t := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  obtain ⟨hdom, hdu, hdux, hdv, hdφ, hdφx, hdψ, _⟩ := strongSolution_component_derivs hU ht
  set u := (U t).toState.1
  set v := (U t).toState.2.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  have huH2 : IsH2Dirichlet u := hdom.1
  have hφH2 : IsH2Dirichlet φ := hdom.2.2.1
  have h1 := ((hdu.inner ℝ hdv).const_mul (-ρ))
  have h2 := ((hdφ.inner ℝ hdψ).const_mul J)
  have h3 := ((hdφ.inner ℝ hdφ).const_mul (μ₁ / 2))
  have htot := (h1.sub h2).sub h3
  have hfn :
      (fun s =>
        -ρ * ⟪h10Val (U s).toState.1, (U s).toState.2.1⟫_ℝ -
          J * ⟪h10Val (U s).toState.2.2.1, (U s).toState.2.2.2.1⟫_ℝ -
          (μ₁ / 2) * ⟪h10Val (U s).toState.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ) =
      fun s => functionalI1 μ₁ (U s) := by
    ext1 s
    exact (functionalI1_eq_inner μ₁ (U s)).symm
  change HasDerivWithinAt (fun s =>
    -ρ * ⟪h10Val (U s).toState.1, (U s).toState.2.1⟫_ℝ -
      J * ⟪h10Val (U s).toState.2.2.1, (U s).toState.2.2.2.1⟫_ℝ -
      (μ₁ / 2) * ⟪h10Val (U s).toState.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ) _ (Ici 0) t at htot
  rw [hfn] at htot
  have h_uxx_u : ⟪h10Val u, weakSecondDeriv u⟫_ℝ = -∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
    rw [l2_inner_eq_integralMD]
    have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Val u x * weakSecondDeriv u x) =
        ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val u x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hcomm, weakSecondDeriv_spec huH2 u]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h_φx_u : ⟪h10Val u, h10Deriv φ⟫_ℝ = -⟪h10Deriv u, h10Val φ⟫_ℝ := by
    rw [l2_inner_eq_integralMD, l2_inner_eq_integralMD, h10_ibp_first u φ]
  have h_φxx_φ : ⟪h10Val φ, weakSecondDeriv φ⟫_ℝ = -∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
    rw [l2_inner_eq_integralMD]
    have hcomm : (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * weakSecondDeriv φ x) =
        ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv φ x * h10Val φ x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    rw [hcomm, weakSecondDeriv_spec hφH2 φ]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h_z1_φ : ⟪h10Val φ, delayTraceOne z⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x := by
    rw [l2_inner_eq_integralMD]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have h_fφ_φ : ⟪h10Val φ, compH10L2 f φ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    rw [l2_inner_eq_integralMD]
    refine integral_congr_ae ?_
    filter_upwards [compH10L2_ae_eq hf_cont φ] with x hx
    rw [hx, mul_comm]
  have h_vsq : ⟪v, v⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_ψsq : ⟪ψ, ψ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_φsq : ⟪h10Val φ, h10Val φ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_uxsq : ⟪h10Deriv u, h10Deriv u⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_c2 :
      μ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
        2 * b * ⟪h10Deriv u, h10Val φ⟫_ℝ +
        ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) =
      (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (μ - b ^ 2 / ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) := by
    have hi_ux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
    have hi_φ : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
    have hi_cross : Integrable (fun x => h10Deriv u x * h10Val φ x) unitIntervalMeasure :=
      (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val φ))
    have hi_S : Integrable
        (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2)
        unitIntervalMeasure := by
      have hlin : MemLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) 2
          unitIntervalMeasure := Lp.memLp _
      have hae : (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) =ᵐ[
          unitIntervalMeasure]
          fun x => ‖((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val φ) x‖ ^ 2 := by
        filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val φ),
          Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
          Lp.coeFn_smul (Real.sqrt ξ) (h10Val φ)] with x a1 a2 a3
        rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
      exact hlin.norm.integrable_sq.congr hae.symm
    rw [l2_inner_eq_integralMD]
    have hpt : (fun x => μ * (h10Deriv u x) ^ 2 + 2 * b * (h10Deriv u x * h10Val φ x) +
        ξ * (h10Val φ x) ^ 2) =
        fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
          (μ - b ^ 2 / ξ) * (h10Deriv u x) ^ 2 := by
      ext x
      have hid := coupled_quadratic_identity (μ := μ) (b := b) hξ (h10Deriv u x) (h10Val φ x)
      linarith
    have hsum12 : ∫ x, (μ * (h10Deriv u x) ^ 2 + 2 * b * (h10Deriv u x * h10Val φ x))
        ∂unitIntervalMeasure =
        μ * (∫ x, (h10Deriv u x) ^ 2 ∂unitIntervalMeasure) +
          2 * b * (∫ x, h10Deriv u x * h10Val φ x ∂unitIntervalMeasure) := by
      have ha1 := integral_add (hi_ux.const_mul μ) (hi_cross.const_mul (2 * b))
      rw [ha1, integral_const_mul, integral_const_mul]
    have h12 : Integrable (fun x => μ * (h10Deriv u x) ^ 2 +
        2 * b * (h10Deriv u x * h10Val φ x)) unitIntervalMeasure :=
      (hi_ux.const_mul μ).add (hi_cross.const_mul (2 * b))
    have hsumL : ∫ x, (μ * (h10Deriv u x) ^ 2 + 2 * b * (h10Deriv u x * h10Val φ x) +
        ξ * (h10Val φ x) ^ 2) ∂unitIntervalMeasure =
        μ * (∫ x, (h10Deriv u x) ^ 2 ∂unitIntervalMeasure) +
          2 * b * (∫ x, h10Deriv u x * h10Val φ x ∂unitIntervalMeasure) +
          ξ * (∫ x, (h10Val φ x) ^ 2 ∂unitIntervalMeasure) := by
      have ha2 := integral_add h12 (hi_φ.const_mul ξ)
      rw [ha2, hsum12, integral_const_mul]
    have hsumR : ∫ x, ((b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2 +
        (μ - b ^ 2 / ξ) * (h10Deriv u x) ^ 2) ∂unitIntervalMeasure =
        (∫ x, (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2
          ∂unitIntervalMeasure) +
          (μ - b ^ 2 / ξ) * (∫ x, (h10Deriv u x) ^ 2 ∂unitIntervalMeasure) := by
      have ha3 := integral_add hi_S (hi_ux.const_mul (μ - b ^ 2 / ξ))
      rw [ha3, integral_const_mul]
    change μ * (∫ x, (h10Deriv u x) ^ 2 ∂unitIntervalMeasure) +
        2 * b * (∫ x, h10Deriv u x * h10Val φ x ∂unitIntervalMeasure) +
        ξ * (∫ x, (h10Val φ x) ^ 2 ∂unitIntervalMeasure) =
      (∫ x, (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2
        ∂unitIntervalMeasure) +
      (μ - b ^ 2 / ξ) * (∫ x, (h10Deriv u x) ^ 2 ∂unitIntervalMeasure)
    rw [← hsumL, ← hsumR, hpt]
  have hiv : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
  have hiψ : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hvψ_int : ∫ x in Ioo (0 : ℝ) 1, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2) =
      ρ * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) + J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    change ∫ x, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2) ∂unitIntervalMeasure =
      ρ * (∫ x, (v x) ^ 2 ∂unitIntervalMeasure) + J * (∫ x, (ψ x) ^ 2 ∂unitIntervalMeasure)
    rw [integral_add (hiv.const_mul ρ) (hiψ.const_mul J), integral_const_mul, integral_const_mul]
  change HasDerivWithinAt (fun s => functionalI1 μ₁ (U s))
    (-ρ * (⟪h10Val u, (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ⟫_ℝ + ⟪v, v⟫_ℝ) -
      J * (⟪h10Val φ, (δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ⟫_ℝ + ⟪ψ, ψ⟫_ℝ) -
      (μ₁ / 2) * (⟪h10Val φ, ψ⟫_ℝ + ⟪ψ, h10Val φ⟫_ℝ))
    (Ici 0) t at htot
  have hder_eq :
      -ρ * (⟪h10Val u, (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ⟫_ℝ + ⟪v, v⟫_ℝ) -
        J * (⟪h10Val φ, (δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
            (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ⟫_ℝ + ⟪ψ, ψ⟫_ℝ) -
        (μ₁ / 2) * (⟪h10Val φ, ψ⟫_ℝ + ⟪ψ, h10Val φ⟫_ℝ) =
      -(∫ x in Ioo (0 : ℝ) 1, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2)) +
        δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (μ - b ^ 2 / ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) +
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_sub_right,
      inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, h_uxx_u, h_φx_u,
      h_φxx_φ, h_z1_φ, h_fφ_φ, h_vsq, h_ψsq, h_φsq, hvψ_int,
      real_inner_comm (h10Deriv u) (h10Val φ), real_inner_comm (h10Val φ) ψ]
    have hrhs :
        -ρ * (((μ / ρ) * -(∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) +
              (b / ρ) * -⟪h10Deriv u, h10Val φ⟫_ℝ) +
            (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2)) -
          J * (((δ / J) * -(∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
              (b / J) * ⟪h10Deriv u, h10Val φ⟫_ℝ -
              (ξ / J) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) -
              (μ₁ / J) * ⟪h10Val φ, ψ⟫_ℝ -
              (μ₂ / J) * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) +
              (-J⁻¹) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)) +
            (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2)) -
          (μ₁ / 2) * (⟪h10Val φ, ψ⟫_ℝ + ⟪h10Val φ, ψ⟫_ℝ) =
        -(ρ * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) + J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2)) +
          δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          (μ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) + 2 * b * ⟪h10Deriv u, h10Val φ⟫_ℝ +
            ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2)) +
          μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) +
          (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) := by
      field_simp [hρ.ne', hJ.ne']
      ring
    rw [hrhs, h_c2]
    ring
  rwa [hder_eq] at htot

/-- **Lemma 4.2 (`\label{L:4:2}`, `\eqref{4:3}`)**: for any `ε > 0` and any strong solution
with `‖φ_x(t)‖_{L²} ≤ R₀`, `I₁` satisfies
`dI₁/dt ≤ -∫₀¹ (ρ v² + J ψ²) dx + [δ + ε + k₀ R₀^θ + (2 ξ² / b²)(μ - b²/ξ)] ∫₀¹ φ_x² dx`
`+ [3(μ ξ / b² - 1) + 1] ∫₀¹ ((b/√ξ) u_x + √ξ φ)² dx + (μ₂² / (4 ε)) ∫₀¹ z(x, 1, t)² dx`. -/
theorem functionalI1_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ R₀ ε : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    (hR₀ : 0 ≤ R₀) (hε : 0 < ε)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) (hφ_bd : ‖h10Deriv (U t).toState.2.2.1‖ ≤ R₀) :
    let (u, v, φ, ψ, z) := (U t).toState
    ∃ dI₁ : ℝ,
      HasDerivWithinAt (fun s => functionalI1 μ₁ (U s)) dI₁ (Ici 0) t ∧
      dI₁ ≤ -(∫ x in Ioo (0 : ℝ) 1, (ρ * (v x) ^ 2 + J * (ψ x) ^ 2)) +
        (δ + ε + k₀ * R₀ ^ θ + (2 * ξ ^ 2 / b ^ 2) * (μ - b ^ 2 / ξ)) *
          (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (3 * (μ * ξ / b ^ 2 - 1) + 1) *
          (∫ x in Ioo (0 : ℝ) 1,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
        (μ₂ ^ 2 / (4 * ε)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
  have hμ : (0 : ℝ) < μ := Fact.out
  have hξ : (0 : ℝ) < ξ := Fact.out
  have hb : b ≠ 0 := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  have hf_cont : Continuous f := nonlinearityGrowth_continuous hf
  set u := (U t).toState.1
  set φ := (U t).toState.2.2.1
  set z := (U t).toState.2.2.2.2
  refine ⟨_, functionalI1_hasDerivWithinAt hf_cont hU ht, ?_⟩
  have hyoung : μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) ≤
      ε * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (μ₂ ^ 2 / (4 * ε)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
    have hi_cross : Integrable (fun x => μ₂ * (delayTraceOne z x * h10Val φ x))
        unitIntervalMeasure :=
      ((Lp.memLp (delayTraceOne z)).integrable_mul (Lp.memLp (h10Val φ))).const_mul μ₂
    have hi_φ : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
    have hi_z1 : Integrable (fun x => (delayTraceOne z x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceOne z)).norm.integrable_sq
    have hpt : ∀ x, μ₂ * (delayTraceOne z x * h10Val φ x) ≤
        ε * (h10Val φ x) ^ 2 + (μ₂ ^ 2 / (4 * ε)) * (delayTraceOne z x) ^ 2 := by
      intro x
      have h0 : 0 ≤ (2 * ε * h10Val φ x - μ₂ * delayTraceOne z x) ^ 2 / (4 * ε) := by positivity
      have hid : (2 * ε * h10Val φ x - μ₂ * delayTraceOne z x) ^ 2 / (4 * ε) =
          ε * (h10Val φ x) ^ 2 + (μ₂ ^ 2 / (4 * ε)) * (delayTraceOne z x) ^ 2 -
            μ₂ * (delayTraceOne z x * h10Val φ x) := by
        field_simp [hε.ne']; ring
      linarith
    have hmono : μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) ≤
        ε * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
          (μ₂ ^ 2 / (4 * ε)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
      change μ₂ * (∫ x, delayTraceOne z x * h10Val φ x ∂unitIntervalMeasure) ≤
        ε * (∫ x, (h10Val φ x) ^ 2 ∂unitIntervalMeasure) +
          (μ₂ ^ 2 / (4 * ε)) * (∫ x, (delayTraceOne z x) ^ 2 ∂unitIntervalMeasure)
      rw [← integral_const_mul μ₂, ← integral_const_mul ε,
        ← integral_const_mul (μ₂ ^ 2 / (4 * ε)),
        ← integral_add (hi_φ.const_mul ε) (hi_z1.const_mul _)]
      exact integral_mono hi_cross ((hi_φ.const_mul ε).add (hi_z1.const_mul _)) hpt
    have hpoin := mul_le_mul_of_nonneg_left (poincare_h10_sq φ) hε.le
    linarith
  have hnonlin := integral_nonlinearity_mul_le hf hf_pot hR₀ hφ_bd
  have hux := ux_sq_le_coupled_and_phix_sq hξ hb u φ
  have hcoeff_nn : 0 ≤ μ - b ^ 2 / ξ := sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb_bound)
  have hux_mul := mul_le_mul_of_nonneg_left hux hcoeff_nn
  have hux_dist :
      (μ - b ^ 2 / ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) ≤
        (3 * (μ * ξ / b ^ 2 - 1)) *
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          ((2 * ξ ^ 2 / b ^ 2) * (μ - b ^ 2 / ξ)) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
    calc (μ - b ^ 2 / ξ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2)
        ≤ (μ - b ^ 2 / ξ) *
            ((3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
            (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2)) := hux_mul
      _ = (3 * (μ * ξ / b ^ 2 - 1)) *
            (∫ x in Ioo (0 : ℝ) 1,
              (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val φ x) ^ 2) +
          ((2 * ξ ^ 2 / b ^ 2) * (μ - b ^ 2 / ξ)) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) := by
          field_simp [hb, hξ.ne']
  linarith

/-! ### Section 3: Derivative of `I₂(t)` and Lemma 4.3 (`\label{L:4:3}`) -/

private lemma mu_integral_h10Deriv_ellipticMultiplierW_le_val {μ ξ b : ℝ} (hμ : 0 < μ)
    (hb_bound : b ^ 2 ≤ μ * ξ) (φ : H10Space) :
    μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2 ≤
      ξ * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
  have hm : ∫ x in Ioo (0 : ℝ) 1,
      (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2 ≤
      (b / μ) ^ 2 * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral, h10Deriv_ellipticMultiplierW,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, h10Val φ x
    let mL2 : L2Space := constUnitL2 m
    have hm_sq : ‖mL2‖ ^ 2 = m ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      have hae : (fun x => (mL2 x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => m ^ 2 := by
        filter_upwards [constUnitL2_ae_eq m] with x hx; rw [hx]
      change ∫ x, (mL2 x) ^ 2 ∂unitIntervalMeasure = m ^ 2
      rw [integral_congr_ae hae, integral_const, Measure.real, unitIntervalMeasure_def,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one, one_smul]
    have hm_g : ⟪mL2, h10Val φ⟫_ℝ = m ^ 2 := by
      rw [l2_inner_eq_integralMD]
      have hae : (fun x => mL2 x * h10Val φ x) =ᵐ[unitIntervalMeasure] fun x => m * h10Val φ x := by
        filter_upwards [constUnitL2_ae_eq m] with x hx; rw [hx]
      change ∫ x, mL2 x * h10Val φ x ∂unitIntervalMeasure = m ^ 2
      rw [integral_congr_ae hae, integral_const_mul]
      change m * m = m ^ 2; ring
    have hnorm : ‖mL2 - h10Val φ‖ ^ 2 ≤ ‖h10Val φ‖ ^ 2 := by
      rw [norm_sub_sq_real, hm_sq, hm_g]
      nlinarith [sq_nonneg m]
    exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
  have h1 : μ * ∫ x in Ioo (0 : ℝ) 1,
      (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2 ≤
      (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    calc μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2
        ≤ μ * ((b / μ) ^ 2 * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) :=
          mul_le_mul_of_nonneg_left hm hμ.le
      _ = (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by field_simp [hμ.ne']
  have h2 : (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 ≤
      ξ * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hμ).mpr (by linarith))
      (integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _)
  exact h1.trans h2

/-- Exact time derivative `\eqref{4:8}` of `I₂(t)` along a strong solution to `\eqref{3:1}`. -/
theorem functionalI2_hasDerivWithinAt {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_cont : Continuous f)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (_, v, φ, ψ, z) := (U t).toState
    let w := ellipticMultiplierW b μ (h10Val φ)
    HasDerivWithinAt (fun s => functionalI2 μ₁ (U s))
      (-δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) -
        ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
        ρ * ⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
        μ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) -
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x)
      (Ici 0) t := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  obtain ⟨hdom, _, _, hdv, hdφ, _, hdψ, _⟩ := strongSolution_component_derivs hU ht
  set u := (U t).toState.1
  set v := (U t).toState.2.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  set w := ellipticMultiplierW b μ (h10Val φ)
  have huH2 : IsH2Dirichlet u := hdom.1
  have hφH2 : IsH2Dirichlet φ := hdom.2.2.1
  have hdw : HasDerivWithinAt
      (fun s => h10Val (ellipticMultiplierW b μ (h10Val (U s).toState.2.2.1)))
      (h10Val (ellipticMultiplierW b μ ψ)) (Ici 0) t := by
    have h2 := (h10ValCLM.comp (ellipticMultiplierW b μ)).hasFDerivAt.comp_hasDerivWithinAt
      t hdφ
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, h10ValCLM_apply] using h2
  have h1 := ((hdψ.inner ℝ hdφ).const_mul J)
  have h2 := ((hdv.inner ℝ hdw).const_mul ρ)
  have h3 := ((hdφ.inner ℝ hdφ).const_mul (μ₁ / 2))
  have htot := (h1.add h2).add h3
  have hfn :
      (fun s =>
        J * ⟪(U s).toState.2.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ +
          ρ * ⟪(U s).toState.2.1,
            h10Val (ellipticMultiplierW b μ (h10Val (U s).toState.2.2.1))⟫_ℝ +
          (μ₁ / 2) * ⟪h10Val (U s).toState.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ) =
      fun s => functionalI2 μ₁ (U s) := by
    ext1 s
    exact (functionalI2_eq_inner μ₁ (U s)).symm
  change HasDerivWithinAt (fun s =>
    J * ⟪(U s).toState.2.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ +
      ρ * ⟪(U s).toState.2.1,
        h10Val (ellipticMultiplierW b μ (h10Val (U s).toState.2.2.1))⟫_ℝ +
      (μ₁ / 2) * ⟪h10Val (U s).toState.2.2.1, h10Val (U s).toState.2.2.1⟫_ℝ) _ (Ici 0) t at htot
  rw [hfn] at htot
  change HasDerivWithinAt (fun s => functionalI2 μ₁ (U s))
    (J * (⟪ψ, ψ⟫_ℝ + ⟪(δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
          (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ, h10Val φ⟫_ℝ) +
      ρ * (⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
        ⟪(μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ, h10Val w⟫_ℝ) +
      (μ₁ / 2) * (⟪h10Val φ, ψ⟫_ℝ + ⟪ψ, h10Val φ⟫_ℝ))
    (Ici 0) t at htot
  have h_φxx_φ : ⟪weakSecondDeriv φ, h10Val φ⟫_ℝ = -∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
    rw [l2_inner_eq_integralMD, weakSecondDeriv_spec hφH2 φ]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h_z1_φ : ⟪delayTraceOne z, h10Val φ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x := l2_inner_eq_integralMD _ _
  have h_fφ_φ : ⟪compH10L2 f φ, h10Val φ⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    rw [l2_inner_eq_integralMD]
    refine integral_congr_ae ?_
    filter_upwards [compH10L2_ae_eq hf_cont φ] with x hx
    rw [hx]
  have h_ψsq : ⟪ψ, ψ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_φsq : ⟪h10Val φ, h10Val φ⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have hbal := inner_ellipticMultiplierW_balance hμ.ne' b huH2 φ
  dsimp only at hbal
  have hder_eq :
      J * (⟪ψ, ψ⟫_ℝ + ⟪(δ / J) • weakSecondDeriv φ - (b / J) • h10Deriv u - (ξ / J) • h10Val φ -
            (μ₁ / J) • ψ - (μ₂ / J) • delayTraceOne z + (-J⁻¹) • compH10L2 f φ, h10Val φ⟫_ℝ) +
        ρ * (⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
          ⟪(μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv φ, h10Val w⟫_ℝ) +
        (μ₁ / 2) * (⟪h10Val φ, ψ⟫_ℝ + ⟪ψ, h10Val φ⟫_ℝ) =
      -δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) -
        ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
        ρ * ⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
        μ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) -
        ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    rw [inner_add_left, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [h_φxx_φ, h_z1_φ, h_fφ_φ, h_ψsq, h_φsq, real_inner_comm ψ (h10Val φ)]
    have hsplit :
        J * ((∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
            ((δ / J) * -(∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) -
              (b / J) * ⟪h10Deriv u, h10Val φ⟫_ℝ -
              (ξ / J) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) -
              (μ₁ / J) * ⟪ψ, h10Val φ⟫_ℝ -
              (μ₂ / J) * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) +
              (-J⁻¹) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x))) +
          ρ * (⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
            ((μ / ρ) * ⟪weakSecondDeriv u, h10Val w⟫_ℝ +
              (b / ρ) * ⟪h10Deriv φ, h10Val w⟫_ℝ)) +
          (μ₁ / 2) * (⟪ψ, h10Val φ⟫_ℝ + ⟪ψ, h10Val φ⟫_ℝ) =
        -δ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
          J * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) -
          ξ * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
          ρ * ⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ +
          (μ * ⟪weakSecondDeriv u, h10Val w⟫_ℝ + b * ⟪h10Deriv φ, h10Val w⟫_ℝ -
            b * ⟪h10Deriv u, h10Val φ⟫_ℝ) -
          μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) -
          (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) := by
      field_simp [hρ.ne', hJ.ne']
      ring
    rw [hsplit, hbal]
    ring
  rwa [hder_eq] at htot

/-- **Lemma 4.3 (`\label{L:4:3}`, `\eqref{4:7}` repaired)**: for any `λ₂, λ̃₂ > 0`, along any
strong solution `U(t)`,
`dI₂/dt ≤ (μ₂ λ₂ - δ) ∫₀¹ φ_x² dx + (J + ρ b² / (4 μ² λ̃₂)) ∫₀¹ ψ² dx + ρ λ̃₂ ∫₀¹ v² dx`
`+ (μ₂ / (4 λ₂)) ∫₀¹ z(x, 1, t)² dx - ∫₀¹ \hat{f}(φ) dx`. -/
theorem functionalI2_hasDerivWithinAt_le {ρ μ J δ ξ b η τ μ₁ μ₂ l₂ l₂' : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf_cont : Continuous f) (hf_pot : NonlinearityPotential f)
    (hμ₂ : 0 ≤ μ₂) (hl₂ : 0 < l₂) (hl₂' : 0 < l₂')
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let (_, v, φ, ψ, z) := (U t).toState
    ∃ dI₂ : ℝ,
      HasDerivWithinAt (fun s => functionalI2 μ₁ (U s)) dI₂ (Ici 0) t ∧
      dI₂ ≤ (μ₂ * l₂ - δ) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (J + ρ * b ^ 2 / (4 * μ ^ 2 * l₂')) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
        (ρ * l₂') * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (μ₂ / (4 * l₂)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hb_bound : b ^ 2 ≤ μ * ξ := Fact.out
  set v := (U t).toState.2.1
  set φ := (U t).toState.2.2.1
  set ψ := (U t).toState.2.2.2.1
  set z := (U t).toState.2.2.2.2
  refine ⟨_, functionalI2_hasDerivWithinAt hf_cont hU ht, ?_⟩
  have hw_le := mu_integral_h10Deriv_ellipticMultiplierW_le_val hμ hb_bound φ
  have hv_w' : ρ * ⟪v, h10Val (ellipticMultiplierW b μ ψ)⟫_ℝ ≤
      (ρ * l₂') * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
        (ρ * b ^ 2 / (4 * μ ^ 2 * l₂')) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    set w' := ellipticMultiplierW b μ ψ
    have hi_cross : Integrable (fun x => v x * h10Val w' x) unitIntervalMeasure :=
      (Lp.memLp v).integrable_mul (Lp.memLp (h10Val w'))
    have hi_v : Integrable (fun x => (v x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).norm.integrable_sq
    have hi_w : Integrable (fun x => (h10Val w' x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val w')).norm.integrable_sq
    have hpt : ∀ x, v x * h10Val w' x ≤
        l₂' * (v x) ^ 2 + (1 / (4 * l₂')) * (h10Val w' x) ^ 2 := by
      intro x
      have h0 : 0 ≤ (2 * l₂' * v x - h10Val w' x) ^ 2 / (4 * l₂') := by positivity
      have hid : (2 * l₂' * v x - h10Val w' x) ^ 2 / (4 * l₂') =
          l₂' * (v x) ^ 2 + (1 / (4 * l₂')) * (h10Val w' x) ^ 2 - v x * h10Val w' x := by
        field_simp [hl₂'.ne']; ring
      linarith
    have hmono : ⟪v, h10Val w'⟫_ℝ ≤
        l₂' * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
          (1 / (4 * l₂')) * (∫ x in Ioo (0 : ℝ) 1, (h10Val w' x) ^ 2) := by
      rw [l2_inner_eq_integralMD]
      change ∫ x, v x * h10Val w' x ∂unitIntervalMeasure ≤
        l₂' * (∫ x, (v x) ^ 2 ∂unitIntervalMeasure) +
          (1 / (4 * l₂')) * (∫ x, (h10Val w' x) ^ 2 ∂unitIntervalMeasure)
      rw [← integral_const_mul l₂', ← integral_const_mul (1 / (4 * l₂')),
        ← integral_add (hi_v.const_mul l₂') (hi_w.const_mul _)]
      exact integral_mono hi_cross ((hi_v.const_mul l₂').add (hi_w.const_mul _)) hpt
    have hw_norm := integral_h10Val_ellipticMultiplierW_le b μ ψ
    have h1 := mul_le_mul_of_nonneg_left hmono hρ.le
    have h2 := mul_le_mul_of_nonneg_left hw_norm (show 0 ≤ ρ * (1 / (4 * l₂')) by positivity)
    have hcoeff : ρ * ((1 / (4 * l₂')) * (b ^ 2 / μ ^ 2 * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2)) =
        (ρ * b ^ 2 / (4 * μ ^ 2 * l₂')) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2 := by
      field_simp [hμ.ne', hl₂'.ne']
    linarith
  have hz_φ : -(μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x)) ≤
      (μ₂ * l₂) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        (μ₂ / (4 * l₂)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
    have hi_cross : Integrable (fun x => -μ₂ * (delayTraceOne z x * h10Val φ x))
        unitIntervalMeasure :=
      ((Lp.memLp (delayTraceOne z)).integrable_mul (Lp.memLp (h10Val φ))).const_mul (-μ₂)
    have hi_φ : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
    have hi_z1 : Integrable (fun x => (delayTraceOne z x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceOne z)).norm.integrable_sq
    have hpt : ∀ x, -μ₂ * (delayTraceOne z x * h10Val φ x) ≤
        (μ₂ * l₂) * (h10Val φ x) ^ 2 + (μ₂ / (4 * l₂)) * (delayTraceOne z x) ^ 2 := by
      intro x
      have h0 : 0 ≤ (2 * l₂ * h10Val φ x + delayTraceOne z x) ^ 2 / (4 * l₂) := by positivity
      have hid : (2 * l₂ * h10Val φ x + delayTraceOne z x) ^ 2 / (4 * l₂) =
          l₂ * (h10Val φ x) ^ 2 + (1 / (4 * l₂)) * (delayTraceOne z x) ^ 2 +
            delayTraceOne z x * h10Val φ x := by
        field_simp [hl₂.ne']; ring
      have hsub : -(delayTraceOne z x * h10Val φ x) ≤
          l₂ * (h10Val φ x) ^ 2 + (1 / (4 * l₂)) * (delayTraceOne z x) ^ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsub hμ₂
      calc -μ₂ * (delayTraceOne z x * h10Val φ x)
          = μ₂ * -(delayTraceOne z x * h10Val φ x) := by ring
        _ ≤ μ₂ * (l₂ * (h10Val φ x) ^ 2 + (1 / (4 * l₂)) * (delayTraceOne z x) ^ 2) := hm
        _ = (μ₂ * l₂) * (h10Val φ x) ^ 2 + (μ₂ / (4 * l₂)) * (delayTraceOne z x) ^ 2 := by ring
    have hmono : -(μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x)) ≤
        (μ₂ * l₂) * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) +
          (μ₂ / (4 * l₂)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) := by
      have heq : -(μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x)) =
          (-μ₂) * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * h10Val φ x) := by ring
      rw [heq]
      change (-μ₂) * (∫ x, delayTraceOne z x * h10Val φ x ∂unitIntervalMeasure) ≤
        (μ₂ * l₂) * (∫ x, (h10Val φ x) ^ 2 ∂unitIntervalMeasure) +
          (μ₂ / (4 * l₂)) * (∫ x, (delayTraceOne z x) ^ 2 ∂unitIntervalMeasure)
      rw [← integral_const_mul (-μ₂), ← integral_const_mul (μ₂ * l₂),
        ← integral_const_mul (μ₂ / (4 * l₂)),
        ← integral_add (hi_φ.const_mul (μ₂ * l₂)) (hi_z1.const_mul _)]
      exact integral_mono hi_cross ((hi_φ.const_mul (μ₂ * l₂)).add (hi_z1.const_mul _)) hpt
    have hpoin := mul_le_mul_of_nonneg_left (poincare_h10_sq φ) (mul_nonneg hμ₂ hl₂.le)
    linarith
  have hf_pot_int : ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) ≤
      ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x := by
    have hi_pot : Integrable (fun x => nonlinearityPotential f (h10Val φ x))
        unitIntervalMeasure := by
      have hpc : Continuous (fun x => nonlinearityPotential f x) := by
        simp only [nonlinearityPotential_eq]
        exact intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
      obtain ⟨y₀, _, hmax⟩ :=
        (isCompact_Icc (a := -‖h10Deriv φ‖) (b := ‖h10Deriv φ‖)).exists_isMaxOn
          ⟨0, neg_nonpos.mpr (norm_nonneg _), norm_nonneg _⟩ hpc.norm.continuousOn
      refine (integrable_const ‖nonlinearityPotential f y₀‖).mono'
        (hpc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
      exact hmax (abs_le.mp hx)
    have hi_fx : Integrable (fun x => f (h10Val φ x) * h10Val φ x) unitIntervalMeasure :=
      (memLp_compH10 hf_cont φ).integrable_mul (Lp.memLp (h10Val φ))
    exact integral_mono hi_pot hi_fx fun x => ((nonlinearityPotential_iff f).mp hf_pot _).2
  linarith

end Papers.arxiv_2212_03585

end
