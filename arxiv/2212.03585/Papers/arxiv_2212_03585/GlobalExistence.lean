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

public import Papers.arxiv_2212_03585.EnergyEstimates
public import Papers.arxiv_2212_03585.SemilinearStrong

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Global Well-Posedness of the Nonlinear Porous-Elastic Delay System (Theorem 3.1)

This module proves Theorem 3.1 (`\label{T:3:1}`) for the abstract semilinear Cauchy problem
`\eqref{3:1}`:
* **(i) Global existence and uniqueness of mild solutions** for all `U₀ ∈ ℋ` under
  `\eqref{2:1}`–`\eqref{2:2}` and `μ₂ ≤ μ₁` (using `\eqref{3:4}`), together with the global
  energy decay bound `E(U(t)) ≤ E(U₀)` (`\eqref{3:23-1}`).
* **(ii) Continuous dependence on initial data** `\eqref{3:24}` with `C₀ = C(U₁(0), U₂(0)) > 0`
  independent of the horizon `T ≥ 0`.
* **(iii) Strong-solution regularity** on `[0, ∞)` whenever `U₀ ∈ D(𝒜)`.

## Main declarations

* `isPorousElasticMildSolutionOn_iff_semilinear`: equivalence between
  `IsPorousElasticMildSolutionOn` and `FractionalEvolution.IsSemilinearMildSolutionOn`.
* `exists_strongSolution_of_mem_operatorDomain`: global strong solution for `U₀ ∈ D(𝒜)`.
* `exists_global_mildSolution`: global mild solution existence and energy bound for `U₀ ∈ ℋ`.
* `unique_mildSolution`: uniqueness of global mild solutions on `[0, ∞)`.
* `energy_le_initial_of_mild`: global energy bound `E(U(t)) ≤ E(U₀)` along mild solutions.
* `continuous_dependence_mildSolution`: continuous dependence estimate `\eqref{3:24}`.
* `strongSolution_of_mildSolution`: strong regularity of mild solutions with `U₀ ∈ D(𝒜)`.
* `porousElastic_global_wellposedness`: combined Theorem 3.1 (`\label{T:3:1}`) under `\eqref{3:4}`.
* `porousElastic_global_wellposedness_of_mu2_le_mu1`: Theorem 3.1 directly from `μ₂ ≤ μ₁`
  with witness `η = τ μ₁`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2 & Section 3: Theorem 3.1 `\label{T:3:1}` (`\eqref{3:24}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2212_03585

private lemma lipschitz_ball_porousElasticNonlinearity {ρ μ J δ ξ b η k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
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

private lemma lipschitz_norm_porousElasticNonlinearity {ρ μ J δ ξ b η k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ) :
    ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : EnergySpace ρ μ J δ ξ b η, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖porousElasticNonlinearity ρ μ J δ ξ b η f x -
          porousElasticNonlinearity ρ μ J δ ξ b η f y‖ ≤ L * ‖x - y‖ := by
  intro r hr
  obtain ⟨L, hL0, hLip⟩ := lipschitz_ball_porousElasticNonlinearity
    (ρ := ρ) (μ := μ) (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) hf r hr
  refine ⟨L, hL0, fun x y hx hy => hLip x ?_ y ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hx
  · simpa [Metric.mem_closedBall, dist_zero_right] using hy

/-- On `[0, T]` with `0 ≤ T`, `IsPorousElasticMildSolutionOn` coincides with
`FractionalEvolution.IsSemilinearMildSolutionOn` for `S.toStronglyContinuousSemigroup` and
`porousElasticNonlinearity`. -/
theorem isPorousElasticMildSolutionOn_iff_semilinear {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    {f : ℝ → ℝ} {U₀ : EnergySpace ρ μ J δ ξ b η} {T : ℝ} (hT : 0 ≤ T)
    {U : ℝ → EnergySpace ρ μ J δ ξ b η} :
    IsPorousElasticMildSolutionOn S f U₀ T U ↔
      FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
        (porousElasticNonlinearity ρ μ J δ ξ b η f) U₀ T U := by
  rw [isPorousElasticMildSolutionOn_iff]
  constructor
  · intro ⟨hc, h0, heq⟩
    exact (FractionalEvolution.isSemilinearMildSolutionOn_iff).mpr
      ⟨hc, fun t ht => heq t ht.1 ht.2⟩
  · intro h
    exact ⟨h.continuousOn, h.apply_zero hT, fun t ht1 ht2 => h.eq_integral ⟨ht1, ht2⟩⟩

/-- Every global mild solution restricts to a `FractionalEvolution.IsSemilinearMildSolutionOn`
on `[0, T]` for any `T ≥ 0`. -/
private lemma isSemilinearMildSolutionOn_of_mild {ρ μ J δ ξ b η : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    {f : ℝ → ℝ} {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticMildSolution S f U₀ U) {T : ℝ} (hT : 0 ≤ T) :
    FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
      (porousElasticNonlinearity ρ μ J δ ξ b η f) U₀ T U :=
  (isPorousElasticMildSolutionOn_iff_semilinear hT).mp (hU.isMildSolutionOn T)

/-- Along any curve `U : ℝ → ℋ` that solves `U'(t) = 𝒜 U(t) + ℱ_R(U(t))`, at every time
`t ≥ 0` where `‖U t‖ ≤ R`, the total energy `E(U(t))` has nonpositive derivative along `Ici 0`. -/
private lemma energy_deriv_nonpos_of_truncate_strong {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ R : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hstr : ∀ t : ℝ, 0 ≤ t →
      ∃ hdom : U t ∈ S.toStronglyContinuousSemigroup.domain,
        HasDerivWithinAt U
          (S.toStronglyContinuousSemigroup.generator
            ⟨U t, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hdom⟩ +
            truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R (U t))
          (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) (hbd : ‖U t‖ ≤ R) :
    ∃ dE : ℝ,
      HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) t ∧
      dE ≤ 0 := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hμ : (0 : ℝ) < μ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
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
  obtain ⟨hUt_dom, hUt_deriv⟩ := hstr t ht
  have hUt_gen : U t ∈ S.toStronglyContinuousSemigroup.generator.domain := by
    rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hUt_dom
  have hUt_op : U t ∈ operatorDomain ρ μ J δ ξ b η := by
    change U t ∈ (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain
    rw [← hgen]; exact hUt_gen
  have hgen_eq : S.toStronglyContinuousSemigroup.generator ⟨U t, hUt_gen⟩ =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_op⟩ :=
    LinearPMap.congr_fun hgen hUt_gen hUt_op
  have htrunc : truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R (U t) =
      porousElasticNonlinearity ρ μ J δ ξ b η f (U t) :=
    truncateLipschitz_eq_of_norm_le _ hbd
  rw [hgen_eq, htrunc] at hUt_deriv
  set U' : EnergySpace ρ μ J δ ξ b η :=
    porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_op⟩ +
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
        ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_op⟩, U t⟫_ℝ (Ici 0) t := by
    have hsum := hquad_deriv.add hpot_deriv
    rw [h10Val_h10Lift hUt_op.2.2.2.1] at hsum
    have hval : ⟪U', U t⟫_ℝ + ⟪compH10L2 f (U t).toState.2.2.1, (U t).toState.2.2.2.1⟫_ℝ =
        ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_op⟩, U t⟫_ℝ := by
      dsimp only [U']
      rw [inner_add_left, hF_inner]
      ring
    have heqE : (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) =
        fun s => (1 / 2 : ℝ) * energyNormSq ρ μ J δ ξ b η (U s).toState +
          ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val (U s).toState.2.2.1 x) := by
      ext s; exact porousElasticEnergy_def _ _ _ _ _ _ _ _ _
    rw [heqE]
    rwa [hval] at hsum
  refine ⟨⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ⟨U t, hUt_op⟩, U t⟫_ℝ, htot_deriv, ?_⟩
  have hdiss := isDissipative_porousElasticOperator (ρ := ρ) (μ := μ) (J := J) (δ := δ)
    (ξ := ξ) (b := b) (η := η) hτ hμ₂ hη_lo hη_hi
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos] at hdiss
  exact hdiss ⟨U t, hUt_op⟩

private lemma semilinearMildFlow_truncate_apriori {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ R : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} (hU₀ : U₀ ∈ operatorDomain ρ μ J δ ξ b η)
    (hR : Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) < R)
    (hF_lip : ∃ L ≥ 0, ∀ x y : EnergySpace ρ μ J δ ξ b η,
      ‖truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R x -
        truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R y‖ ≤ L * ‖x - y‖) :
    let U := fun t => semilinearMildFlow S.toStronglyContinuousSemigroup
      (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀
    (∀ t : ℝ, 0 ≤ t → ‖U t‖ < R) ∧
    (∀ t : ℝ, 0 ≤ t → porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
      porousElasticEnergy ρ μ J δ ξ b η f U₀) := by
  intro U
  have hU₀_dom : U₀ ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain, hgen]
    exact hU₀
  have hF_lip' := hF_lip
  obtain ⟨L, hL0, hLip⟩ := hF_lip'
  obtain ⟨hU_cont, hU0, U', _, hU'⟩ := strongSolution_semilinearMildFlow_of_lipschitz
    S hL0 hLip hF_lip hU₀_dom
  have hstr : ∀ t : ℝ, 0 ≤ t →
      ∃ hdom : U t ∈ S.toStronglyContinuousSemigroup.domain,
        HasDerivWithinAt U
          (S.toStronglyContinuousSemigroup.generator
            ⟨U t, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hdom⟩ +
            truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R (U t))
          (Ici 0) t := by
    intro t ht
    obtain ⟨hdom, hder, heq⟩ := hU' t ht
    refine ⟨hdom, ?_⟩
    rwa [← heq]
  have hinterval_bound : ∀ T : ℝ, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖U s‖ ≤ R) →
      ∀ t ∈ Icc 0 T,
        porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
          porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
    intro T hT hbd t ht
    have hcontE : ContinuousOn (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) (Icc 0 T) :=
      (continuous_porousElasticEnergy hf).comp_continuousOn (hU_cont.mono Icc_subset_Ici_self)
    have hanti : AntitoneOn (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcontE ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨dE, hd, _⟩ := energy_deriv_nonpos_of_truncate_strong hτ hμ₂ hη_lo hη_hi hf hgen
          hstr hs.1.le (hbd s ⟨hs.1.le, hs.2.le⟩)
        exact (hd.hasDerivAt (Ici_mem_nhds hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨dE, hd, hle⟩ := energy_deriv_nonpos_of_truncate_strong hτ hμ₂ hη_lo hη_hi hf hgen
          hstr hs.1.le (hbd s ⟨hs.1.le, hs.2.le⟩)
        have hds := (hd.hasDerivAt (Ici_mem_nhds hs.1)).deriv
        linarith
    have hle := hanti (left_mem_Icc.mpr hT) ht ht.1
    dsimp only [U] at hle
    rw [semilinearMildFlow_zero] at hle
    exact hle
  have hU_lt : ∀ t : ℝ, 0 ≤ t → ‖U t‖ < R := by
    by_contra hnot
    push Not at hnot
    let Sbad : Set ℝ := {t : ℝ | 0 ≤ t ∧ R ≤ ‖U t‖}
    have hSne : Sbad.Nonempty := hnot
    have hSclosed : IsClosed Sbad := by
      have hUglob : Continuous U := continuous_semilinearMildFlow_time
        S.toStronglyContinuousSemigroup
        (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip U₀
      exact isClosed_Ici.inter (isClosed_Ici.preimage (continuous_norm.comp hUglob))
    have hSbb : BddBelow Sbad := ⟨0, fun _ ht => ht.1⟩
    set tstar : ℝ := sInf Sbad
    have htstar_mem : tstar ∈ Sbad := hSclosed.csInf_mem hSne hSbb
    have h0_lt : ‖U 0‖ < R := by
      dsimp only [U]
      rw [semilinearMildFlow_zero]
      have h1 := half_norm_sq_le_energy hf_pot U₀
      have hsq : ‖U₀‖ ^ 2 ≤ 2 * porousElasticEnergy ρ μ J δ ξ b η f U₀ := by linarith
      have hle : ‖U₀‖ ≤ Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) :=
        Real.le_sqrt_of_sq_le hsq
      exact hle.trans_lt hR
    have htstar_pos : 0 < tstar := by
      rcases htstar_mem.1.eq_or_lt with h0 | hpos
      · exfalso
        have hbad : R ≤ ‖U 0‖ := by simpa only [← h0] using htstar_mem.2
        linarith
      · exact hpos
    have hIco : ∀ s ∈ Ico (0 : ℝ) tstar, ‖U s‖ < R := by
      intro s hs
      by_contra hge
      push Not at hge
      have hmem : s ∈ Sbad := ⟨hs.1, hge⟩
      have hle : tstar ≤ s := csInf_le hSbb hmem
      linarith [hs.2]
    have hIcc : ∀ s ∈ Icc (0 : ℝ) tstar, ‖U s‖ ≤ R := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hlt
      · have hUglob : Continuous U := continuous_semilinearMildFlow_time
          S.toStronglyContinuousSemigroup
          (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip U₀
        have hlim : Tendsto (fun s => ‖U s‖) (𝓝[<] tstar) (𝓝 ‖U tstar‖) :=
          (continuous_norm.comp hUglob).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hmem_nhds : Ico (0 : ℝ) tstar ∈ 𝓝[<] tstar :=
          Ico_mem_nhdsLT htstar_pos
        exact le_of_tendsto hlim (Filter.mem_of_superset hmem_nhds fun r hr => (hIco r hr).le)
      · exact (hIco s ⟨hs.1, hlt⟩).le
    have hE_le := hinterval_bound tstar htstar_mem.1 hIcc tstar (right_mem_Icc.mpr htstar_mem.1)
    have h1 := half_norm_sq_le_energy hf_pot (U tstar)
    have hsq : ‖U tstar‖ ^ 2 ≤ 2 * porousElasticEnergy ρ μ J δ ξ b η f U₀ := by linarith
    have hle : ‖U tstar‖ ≤ Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) :=
      Real.le_sqrt_of_sq_le hsq
    have hlt := hle.trans_lt hR
    linarith [htstar_mem.2]
  refine ⟨hU_lt, fun t ht => ?_⟩
  exact hinterval_bound t ht (fun s hs => (hU_lt s hs.1).le) t (right_mem_Icc.mpr ht)

/-- **Global strong solution existence (Theorem 3.1(iii))**: for `U₀ ∈ D(𝒜)`, `\eqref{3:1}` admits
a global strong solution `U` on `[0, ∞)`. -/
theorem exists_strongSolution_of_mem_operatorDomain {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} (hU₀ : U₀ ∈ operatorDomain ρ μ J δ ξ b η) :
    ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η,
      IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U := by
  set R : ℝ := Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) + 1
  have hR_nn : 0 ≤ R := by positivity
  have hR_lt : Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) < R := by
    dsimp only [R]; linarith
  have hF_lip := exists_lipschitz_truncateLipschitz
    (lipschitz_ball_porousElasticNonlinearity (ρ := ρ) (μ := μ) (J := J) (δ := δ)
      (ξ := ξ) (b := b) (η := η) hf) hR_nn
  have hF_lip' := hF_lip
  obtain ⟨L, hL0, hLip⟩ := hF_lip'
  have hU₀_dom : U₀ ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain, hgen]
    exact hU₀
  obtain ⟨hU_cont, hU0, U', hU'_cont, hU'⟩ := strongSolution_semilinearMildFlow_of_lipschitz
    S hL0 hLip hF_lip hU₀_dom
  obtain ⟨hU_lt, _⟩ := semilinearMildFlow_truncate_apriori hτ hμ₂ hη_lo hη_hi hf hf_pot
    hgen hU₀ hR_lt hF_lip
  refine ⟨fun t => semilinearMildFlow S.toStronglyContinuousSemigroup
    (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀, ?_⟩
  rw [isPorousElasticStrongSolution_iff]
  refine ⟨hU_cont, hU0, U', hU'_cont, fun t ht => ?_⟩
  obtain ⟨hdom, hder, heq⟩ := hU' t ht
  have hgen_dom : semilinearMildFlow S.toStronglyContinuousSemigroup
      (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀ ∈
      S.toStronglyContinuousSemigroup.generator.domain := by
    rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hdom
  have hop : semilinearMildFlow S.toStronglyContinuousSemigroup
      (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀ ∈
      operatorDomain ρ μ J δ ξ b η := by
    change _ ∈ (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain
    rw [← hgen]; exact hgen_dom
  refine ⟨hop, hder, ?_⟩
  have hgen_eq :
      S.toStronglyContinuousSemigroup.generator
        ⟨semilinearMildFlow S.toStronglyContinuousSemigroup
          (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀,
          hgen_dom⟩ =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂
        ⟨semilinearMildFlow S.toStronglyContinuousSemigroup
          (truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R) hF_lip t U₀,
          hop⟩ :=
    LinearPMap.congr_fun hgen hgen_dom hop
  have htrunc := truncateLipschitz_eq_of_norm_le
    (porousElasticNonlinearity ρ μ J δ ξ b η f) (hU_lt t ht).le
  rw [heq, hgen_eq, htrunc]

/-- **Theorem 3.1(i), global existence and energy bound**: for every `U₀ ∈ ℋ`, `\eqref{3:1}`
admits a global mild solution `U ∈ C([0, ∞), ℋ)` with `E(U(t)) ≤ E(U₀)` for all `t ≥ 0`. -/
theorem exists_global_mildSolution {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    (U₀ : EnergySpace ρ μ J δ ξ b η) :
    ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η,
      IsPorousElasticMildSolution S f U₀ U ∧
      ∀ t : ℝ, 0 ≤ t →
        porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
          porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
  set R : ℝ := Real.sqrt (2 * (porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1)) + 1
  have hE0_nn : 0 ≤ porousElasticEnergy ρ μ J δ ξ b η f U₀ := porousElasticEnergy_nonneg hf_pot U₀
  have hR_nn : 0 ≤ R := by positivity
  have hF_lip := exists_lipschitz_truncateLipschitz
    (lipschitz_ball_porousElasticNonlinearity (ρ := ρ) (μ := μ) (J := J) (δ := δ)
      (ξ := ξ) (b := b) (η := η) hf) hR_nn
  have hF_lip' := hF_lip
  obtain ⟨L, hL0, hLip⟩ := hF_lip'
  let F_R := truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R
  let U : ℝ → EnergySpace ρ μ J δ ξ b η :=
    fun t => semilinearMildFlow S.toStronglyContinuousSemigroup F_R hF_lip t U₀
  have hdense : ∀ n : ℕ, ∃ W : EnergySpace ρ μ J δ ξ b η,
      W ∈ operatorDomain ρ μ J δ ξ b η ∧ dist W U₀ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hmem : U₀ ∈ closure (operatorDomain ρ μ J δ ξ b η : Set (EnergySpace ρ μ J δ ξ b η)) :=
      dense_operatorDomain U₀
    obtain ⟨W, hW_dom, hW_dist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨W, hW_dom, by rwa [dist_comm]⟩
  choose W hW_dom hW_dist using hdense
  have hW_tend : Tendsto W atTop (𝓝 U₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    refine (hW_dist n).trans ?_
    calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hE_tend : Tendsto (fun n => porousElasticEnergy ρ μ J δ ξ b η f (W n))
      atTop (𝓝 (porousElasticEnergy ρ μ J δ ξ b η f U₀)) :=
    (continuous_porousElasticEnergy hf).continuousAt.tendsto.comp hW_tend
  have hE_ev : ∀ᶠ n in atTop,
      porousElasticEnergy ρ μ J δ ξ b η f (W n) ≤
        porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1 := by
    have hball : Iio (porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1) ∈
        𝓝 (porousElasticEnergy ρ μ J δ ξ b η f U₀) :=
      Iio_mem_nhds (by linarith)
    filter_upwards [hE_tend hball] with n hn
    exact hn.le
  have hV_prop : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t →
      porousElasticEnergy ρ μ J δ ξ b η f
          (semilinearMildFlow S.toStronglyContinuousSemigroup F_R hF_lip t (W n)) ≤
        porousElasticEnergy ρ μ J δ ξ b η f (W n) := by
    filter_upwards [hE_ev] with n hn
    have hRn : Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f (W n)) < R := by
      have hsq : Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f (W n)) ≤
          Real.sqrt (2 * (porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1)) :=
        Real.sqrt_le_sqrt (by linarith)
      dsimp only [R]; linarith
    exact (semilinearMildFlow_truncate_apriori hτ hμ₂ hη_lo hη_hi hf hf_pot hgen (hW_dom n)
      hRn hF_lip).2
  have hE_U : ∀ t : ℝ, 0 ≤ t →
      porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
        porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
    intro t ht
    have hVt_tend : Tendsto
        (fun n => semilinearMildFlow S.toStronglyContinuousSemigroup F_R hF_lip t (W n))
        atTop (𝓝 (U t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hC_pos : 0 < Real.exp (L * t) := Real.exp_pos _
      rw [Metric.tendsto_atTop] at hW_tend
      obtain ⟨N, hN⟩ := hW_tend (ε / Real.exp (L * t)) (div_pos hε hC_pos)
      refine ⟨N, fun n hn => ?_⟩
      have hflow := norm_semilinearMildFlow_sub_le S.hasGrowthBound hL0 hLip hF_lip ht (W n) U₀
      simp only [max_self, zero_mul, Real.exp_zero, one_mul, zero_add] at hflow
      rw [dist_eq_norm]
      have hd : ‖W n - U₀‖ < ε / Real.exp (L * t) := by
        rw [← dist_eq_norm]; exact hN n hn
      calc ‖semilinearMildFlow S.toStronglyContinuousSemigroup F_R hF_lip t (W n) - U t‖
          ≤ Real.exp (L * t) * ‖W n - U₀‖ := hflow
        _ < Real.exp (L * t) * (ε / Real.exp (L * t)) := mul_lt_mul_of_pos_left hd hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have hEV_tend : Tendsto
        (fun n => porousElasticEnergy ρ μ J δ ξ b η f
          (semilinearMildFlow S.toStronglyContinuousSemigroup F_R hF_lip t (W n)))
        atTop (𝓝 (porousElasticEnergy ρ μ J δ ξ b η f (U t))) :=
      (continuous_porousElasticEnergy hf).continuousAt.tendsto.comp hVt_tend
    exact le_of_tendsto_of_tendsto hEV_tend hE_tend
      (Filter.mem_of_superset hV_prop fun n hn => hn t ht)
  have hU_lt : ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ R := by
    intro t ht
    have h1 := half_norm_sq_le_energy hf_pot (U t)
    have h2 := hE_U t ht
    have hsq : ‖U t‖ ^ 2 ≤ 2 * porousElasticEnergy ρ μ J δ ξ b η f U₀ := by linarith
    have hle : ‖U t‖ ≤ Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) :=
      Real.le_sqrt_of_sq_le hsq
    have hle2 : Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₀) ≤
        Real.sqrt (2 * (porousElasticEnergy ρ μ J δ ξ b η f U₀ + 1)) :=
      Real.sqrt_le_sqrt (by linarith)
    dsimp only [R]; linarith
  refine ⟨U, ?_, hE_U⟩
  rw [isPorousElasticMildSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_semilinearMildFlow_time S.toStronglyContinuousSemigroup F_R hF_lip U₀
  · exact semilinearMildFlow_zero S.toStronglyContinuousSemigroup F_R hF_lip U₀
  · intro t ht
    have hm := isSemilinearMildSolutionOn_semilinearMildFlow
      S.toStronglyContinuousSemigroup F_R hF_lip U₀ ht
    have heq := hm.eq_integral (right_mem_Icc.mpr ht)
    change U t = S.realOperator t U₀ +
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F_R (U s)) at heq
    rw [heq]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    dsimp only [F_R]
    rw [truncateLipschitz_eq_of_norm_le _ (hU_lt s hs.1)]

/-- **Theorem 3.1(i), uniqueness**: any two global mild solutions of `\eqref{3:1}` starting from
the same datum `U₀ ∈ ℋ` coincide on `[0, ∞)`. -/
theorem unique_mildSolution {ρ μ J δ ξ b η k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hf : NonlinearityGrowth f k₀ θ)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU₁ : IsPorousElasticMildSolution S f U₀ U₁)
    (hU₂ : IsPorousElasticMildSolution S f U₀ U₂)
    {t : ℝ} (ht : 0 ≤ t) :
    U₁ t = U₂ t := by
  have hm₁ := isSemilinearMildSolutionOn_of_mild hU₁ ht
  have hm₂ := isSemilinearMildSolutionOn_of_mild hU₂ ht
  have huniq := FractionalEvolution.unique_semilinear_mild_solution ht
    (lipschitz_norm_porousElasticNonlinearity (ρ := ρ) (μ := μ) (J := J) (δ := δ)
      (ξ := ξ) (b := b) (η := η) hf) hm₁ hm₂
  exact huniq (right_mem_Icc.mpr ht)

/-- **Energy bound `\eqref{3:23-1}` along mild solutions**: every global mild solution satisfies
`E(U(t)) ≤ E(U₀)` and `(1/2) ‖U(t)‖_ℋ² ≤ E(U₀)` for all `t ≥ 0`. -/
theorem energy_le_initial_of_mild {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU : IsPorousElasticMildSolution S f U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
      porousElasticEnergy ρ μ J δ ξ b η f U₀ := by
  obtain ⟨U_can, hU_can, hE_can⟩ := exists_global_mildSolution hτ hμ₂ hη_lo hη_hi hf hf_pot
    hgen U₀
  rw [unique_mildSolution hf hU hU_can ht]
  exact hE_can t ht

/-- **Theorem 3.1(ii), continuous dependence `\eqref{3:24}`**: for any two global mild solutions
`U₁, U₂` of `\eqref{3:1}`, there exists `C₀ > 0` depending only on `U₁(0)` and `U₂(0)`
(independent of `T ≥ 0`) such that
`‖U₁(t) - U₂(t)‖_ℋ ≤ exp (C₀ * T) * ‖U₁(0) - U₂(0)‖_ℋ` for all `0 ≤ t ≤ T`. -/
theorem continuous_dependence_mildSolution {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₁₀ U₂₀ : EnergySpace ρ μ J δ ξ b η} {U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η}
    (hU₁ : IsPorousElasticMildSolution S f U₁₀ U₁)
    (hU₂ : IsPorousElasticMildSolution S f U₂₀ U₂) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ T : ℝ, 0 ≤ T → ∀ t : ℝ, 0 ≤ t → t ≤ T →
        ‖U₁ t - U₂ t‖ ≤ Real.exp (C₀ * T) * ‖U₁₀ - U₂₀‖ := by
  set R : ℝ := max
    (Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₁₀))
    (Real.sqrt (2 * porousElasticEnergy ρ μ J δ ξ b η f U₂₀))
  have hR_nn : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  obtain ⟨L_R, hLR_nn, hLR⟩ := lipschitz_ball_porousElasticNonlinearity (ρ := ρ) (μ := μ)
    (J := J) (δ := δ) (ξ := ξ) (b := b) (η := η) hf R hR_nn
  set C₀ : ℝ := max (2 * L_R) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, fun T hT t ht1 ht2 => ?_⟩
  let F_R := truncateLipschitz (porousElasticNonlinearity ρ μ J δ ξ b η f) R
  have hF_lip : ∀ x y : EnergySpace ρ μ J δ ξ b η, ‖F_R x - F_R y‖ ≤ (2 * L_R) * ‖x - y‖ :=
    fun x y => norm_truncateLipschitz_sub_le hR_nn hLR_nn hLR x y
  have hU₁_bd : ∀ s : ℝ, 0 ≤ s → ‖U₁ s‖ ≤ R := by
    intro s hs
    have hE := energy_le_initial_of_mild hτ hμ₂ hη_lo hη_hi hf hf_pot hgen hU₁ hs
    have hn := half_norm_sq_le_energy hf_pot (U₁ s)
    have hsq : ‖U₁ s‖ ^ 2 ≤ 2 * porousElasticEnergy ρ μ J δ ξ b η f U₁₀ := by linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_left _ _)
  have hU₂_bd : ∀ s : ℝ, 0 ≤ s → ‖U₂ s‖ ≤ R := by
    intro s hs
    have hE := energy_le_initial_of_mild hτ hμ₂ hη_lo hη_hi hf hf_pot hgen hU₂ hs
    have hn := half_norm_sq_le_energy hf_pot (U₂ s)
    have hsq : ‖U₂ s‖ ^ 2 ≤ 2 * porousElasticEnergy ρ μ J δ ξ b η f U₂₀ := by linarith
    exact (Real.le_sqrt_of_sq_le hsq).trans (le_max_right _ _)
  have hU₁' := (isPorousElasticMildSolution_iff S f U₁₀ U₁).mp hU₁
  have hU₂' := (isPorousElasticMildSolution_iff S f U₂₀ U₂).mp hU₂
  have hm₁ : FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
      F_R U₁₀ T U₁ := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨hU₁'.1.mono Icc_subset_Ici_self, fun s hs => ?_⟩
    have heq := hU₁'.2.2 s hs.1
    rw [heq]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    dsimp only [F_R]
    rw [truncateLipschitz_eq_of_norm_le _ (hU₁_bd r hr.1)]
  have hm₂ : FractionalEvolution.IsSemilinearMildSolutionOn S.toStronglyContinuousSemigroup
      F_R U₂₀ T U₂ := by
    rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
    refine ⟨hU₂'.1.mono Icc_subset_Ici_self, fun s hs => ?_⟩
    have heq := hU₂'.2.2 s hs.1
    rw [heq]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    dsimp only [F_R]
    rw [truncateLipschitz_eq_of_norm_le _ (hU₂_bd r hr.1)]
  have hgron := norm_semilinearMildSolutionOn_sub_le S.hasGrowthBound
    (by positivity : 0 ≤ 2 * L_R) hF_lip hm₁ hm₂ t ⟨ht1, ht2⟩
  simp only [max_self, zero_mul, Real.exp_zero, one_mul, zero_add] at hgron
  have hexp : Real.exp (2 * L_R * t) ≤ Real.exp (C₀ * T) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 * L_R ≤ C₀ := le_max_left _ _
    calc 2 * L_R * t ≤ C₀ * t := mul_le_mul_of_nonneg_right h1 ht1
      _ ≤ C₀ * T := mul_le_mul_of_nonneg_left ht2 hC₀_pos.le
  calc ‖U₁ t - U₂ t‖ ≤ Real.exp (2 * L_R * t) * ‖U₁₀ - U₂₀‖ := hgron
    _ ≤ Real.exp (C₀ * T) * ‖U₁₀ - U₂₀‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- **Theorem 3.1(iii), regularity**: any mild solution `U` starting in `D(𝒜)` is a strong
solution on `[0, ∞)`. -/
theorem strongSolution_of_mildSolution {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f)
    {S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η)}
    (hgen : S.toStronglyContinuousSemigroup.generator =
      porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂)
    {U₀ : EnergySpace ρ μ J δ ξ b η} (hU₀ : U₀ ∈ operatorDomain ρ μ J δ ξ b η)
    {U : ℝ → EnergySpace ρ μ J δ ξ b η} (hU : IsPorousElasticMildSolution S f U₀ U) :
    IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U := by
  obtain ⟨U_str, hU_str⟩ := exists_strongSolution_of_mem_operatorDomain hτ hμ₂ hη_lo hη_hi hf
    hf_pot hgen hU₀
  have hU_str_mild := hU_str.isMildSolution hf hgen
  have heq : ∀ t : ℝ, 0 ≤ t → U t = U_str t :=
    fun t ht => unique_mildSolution hf hU hU_str_mild ht
  have hU' := (isPorousElasticMildSolution_iff S f U₀ U).mp hU
  rw [isPorousElasticStrongSolution_iff] at hU_str ⊢
  rcases hU_str with ⟨_, _, U', hU'_cont, hU'_spec⟩
  refine ⟨hU'.1, hU'.2.1, U', hU'_cont, fun t ht => ?_⟩
  obtain ⟨hdom, hder, heq_der⟩ := hU'_spec t ht
  have hU_eq : U t = U_str t := heq t ht
  have hdom' : U t ∈ operatorDomain ρ μ J δ ξ b η := by rwa [hU_eq]
  refine ⟨hdom', ?_, ?_⟩
  · exact hder.congr_of_eventuallyEq
      (Filter.mem_of_superset self_mem_nhdsWithin fun s hs => heq s hs) hU_eq
  · rw [heq_der]
    congr 2
    · exact Subtype.ext hU_eq.symm
    · rw [hU_eq]

/-- Under `τ > 0`, `μ₂ > 0`, and `μ₂ ≤ μ₁`, the admissible weight interval `[τ μ₂, τ (2 μ₁ - μ₂)]`
from `\eqref{3:4}` is nonempty (e.g., `η = τ μ₁ > 0`). -/
theorem exists_eta_of_mu2_le_mu1 {τ μ₁ μ₂ : ℝ} (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hμ₂₁ : μ₂ ≤ μ₁) :
    ∃ η : ℝ, 0 < η ∧ τ * μ₂ ≤ η ∧ η ≤ τ * (2 * μ₁ - μ₂) := by
  refine ⟨τ * μ₁, mul_pos hτ (lt_of_lt_of_le hμ₂ hμ₂₁), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hμ₂₁ hτ.le
  · exact mul_le_mul_of_nonneg_left (by linarith) hτ.le

/-- **Theorem 3.1 (`\label{T:3:1}`)**: complete global well-posedness of `\eqref{3:1}` under
`\eqref{2:1}`–`\eqref{2:2}` and `\eqref{3:4}` (`τ μ₂ ≤ η ≤ τ (2 μ₁ - μ₂)`, which implies
`μ₂ ≤ μ₁`). -/
theorem porousElastic_global_wellposedness {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) :
    ∃ S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η),
      S.toStronglyContinuousSemigroup.generator =
        porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ∧
      (∀ U₀ : EnergySpace ρ μ J δ ξ b η,
        ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η, IsPorousElasticMildSolution S f U₀ U) ∧
      (∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η),
        IsPorousElasticMildSolution S f U₀ U₁ →
        IsPorousElasticMildSolution S f U₀ U₂ →
        ∀ t : ℝ, 0 ≤ t → U₁ t = U₂ t) ∧
      (∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U : ℝ → EnergySpace ρ μ J δ ξ b η),
        IsPorousElasticMildSolution S f U₀ U →
          (∀ t : ℝ, 0 ≤ t →
            porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
              porousElasticEnergy ρ μ J δ ξ b η f U₀) ∧
          (U₀ ∈ operatorDomain ρ μ J δ ξ b η →
            IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)) ∧
      (∀ (U₁₀ U₂₀ : EnergySpace ρ μ J δ ξ b η) (U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η),
        IsPorousElasticMildSolution S f U₁₀ U₁ →
        IsPorousElasticMildSolution S f U₂₀ U₂ →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ T : ℝ, 0 ≤ T → ∀ t : ℝ, 0 ≤ t → t ≤ T →
            ‖U₁ t - U₂ t‖ ≤ Real.exp (C₀ * T) * ‖U₁₀ - U₂₀‖) := by
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := ρ) (μ := μ) (J := J)
    (δ := δ) (ξ := ξ) (b := b) (η := η) hτ hμ₁ hμ₂ hη_lo hη_hi
  refine ⟨S, hgen, ?_, ?_, ?_, ?_⟩
  · intro U₀
    obtain ⟨U, hU, _⟩ := exists_global_mildSolution hτ hμ₂ hη_lo hη_hi hf hf_pot hgen U₀
    exact ⟨U, hU⟩
  · intro _ U₁ U₂ hU₁ hU₂ t ht
    exact unique_mildSolution hf hU₁ hU₂ ht
  · intro U₀ U hU
    exact ⟨fun t ht => energy_le_initial_of_mild hτ hμ₂ hη_lo hη_hi hf hf_pot hgen hU ht,
      fun hdom => strongSolution_of_mildSolution hτ hμ₂ hη_lo hη_hi hf hf_pot hgen hdom hU⟩
  · intro U₁₀ U₂₀ U₁ U₂ hU₁ hU₂
    exact continuous_dependence_mildSolution hτ hμ₂ hη_lo hη_hi hf hf_pot hgen hU₁ hU₂

/-- **Theorem 3.1 (`\label{T:3:1}`) under `μ₂ ≤ μ₁`**: constructs an admissible delay weight
`η = τ μ₁` satisfying `\eqref{3:4}` and establishes global mild well-posedness, energy
monotonicity, strong-solution regularity for `U₀ ∈ D(𝒜)`, and continuous dependence `\eqref{3:24}`
on `[0, T]`. -/
theorem porousElastic_global_wellposedness_of_mu2_le_mu1 {ρ μ J δ ξ b τ μ₁ μ₂ k₀ θ : ℝ}
    {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₂₁ : μ₂ ≤ μ₁)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) :
    ∃ η : ℝ, ∃ hη : 0 < η,
      let _ : Fact (0 < η) := ⟨hη⟩
      τ * μ₂ ≤ η ∧ η ≤ τ * (2 * μ₁ - μ₂) ∧
      ∃ S : ContractionSemigroup (EnergySpace ρ μ J δ ξ b η),
        S.toStronglyContinuousSemigroup.generator =
          porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ ∧
        (∀ U₀ : EnergySpace ρ μ J δ ξ b η,
          ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η, IsPorousElasticMildSolution S f U₀ U) ∧
        (∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η),
          IsPorousElasticMildSolution S f U₀ U₁ →
          IsPorousElasticMildSolution S f U₀ U₂ →
          ∀ t : ℝ, 0 ≤ t → U₁ t = U₂ t) ∧
        (∀ (U₀ : EnergySpace ρ μ J δ ξ b η) (U : ℝ → EnergySpace ρ μ J δ ξ b η),
          IsPorousElasticMildSolution S f U₀ U →
            (∀ t : ℝ, 0 ≤ t →
              porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
                porousElasticEnergy ρ μ J δ ξ b η f U₀) ∧
            (U₀ ∈ operatorDomain ρ μ J δ ξ b η →
              IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U)) ∧
        (∀ (U₁₀ U₂₀ : EnergySpace ρ μ J δ ξ b η) (U₁ U₂ : ℝ → EnergySpace ρ μ J δ ξ b η),
          IsPorousElasticMildSolution S f U₁₀ U₁ →
          IsPorousElasticMildSolution S f U₂₀ U₂ →
          ∃ C₀ : ℝ, 0 < C₀ ∧
            ∀ T : ℝ, 0 ≤ T → ∀ t : ℝ, 0 ≤ t → t ≤ T →
              ‖U₁ t - U₂ t‖ ≤ Real.exp (C₀ * T) * ‖U₁₀ - U₂₀‖) := by
  obtain ⟨η, hη, hη_lo, hη_hi⟩ := exists_eta_of_mu2_le_mu1 hτ hμ₂ hμ₂₁
  let : Fact (0 < η) := ⟨hη⟩
  exact ⟨η, hη, hη_lo, hη_hi,
    porousElastic_global_wellposedness hτ hμ₁ hμ₂ hη_lo hη_hi hf hf_pot⟩

end Papers.arxiv_2212_03585

end
