module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_09678.AdjointIBP
public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs
public import Papers.arxiv_2207_09678.SecondDerivatives

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! # Continuous Adjoint System and Trajectory Sensitivities

Continuous augmented objective, explicit design-sensitivity integrand, continuous adjoint
evolution equations, plastic-hardening history cancellation, and the full continuous adjoint
sensitivity cancellation theorem for Andrew Akerson, *Optimal Structures for Failure Resistance
Under Impact* (`arXiv:2207.09678v1`), formalized under standard Lean axioms.

## Main declarations

- **Augmented objective & sensitivities**: `fractureGradCoeff`, `damageResidualDa`,
  `augmentedIntegrand`, `sensitivityIntegrand`, `hasDerivAt_augmentedIntegrand_design`.
- **Adjoint fluxes & evolution RHS**: `adjointDispStress`, `isSymm_adjointDispStress`,
  `adjointPlasticMomentum`, `adjointPlasticRHS`, `adjointPlasticStrainRHS`,
  `adjointPlasticStrainRHS_eq_sub_adjointDispStress`, `adjointDamageMomentum`, `adjointDamageRHS`.
- **Variation cancellation**: `adjoint_plasticHardening_variation_cancel`,
  `continuous_adjoint_sensitivity_cancellation`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Section 2.2
  (Eqs. (12)–(15)) and Appendix A (Eqs. (67)–(70), (73)–(74)).
- Uses the repaired $-\partial\bar{g}^*/\partial\dot{q}$ term from Appendix A Eq. (69);
  the Eq. (14b) / Eq. (74) plastic dual-momentum discrepancy and counterexample are isolated in
  `AdjointErrataAndMinimization.lean`.
-/

public section

namespace Papers.arxiv_2207_09678

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

section ContinuousAdjointAndSensitivities

private lemma hasDerivAt_matrix_inner {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℝ}
    {A' B' : Matrix ι ι ℝ} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ ⟪A s, B s⟫_ℝ) (⟪A', B t⟫_ℝ + ⟪A t, B'⟫_ℝ) t :=
  (hA.inner ℝ hB).congr_deriv (add_comm _ _)

private lemma intervalIntegral_setIntegral_swap_bdd {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : Bornology.IsBounded Ω) {a b : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ t in a..b, ∫ x in Ω, f t x = ∫ x in Ω, ∫ t in a..b, f t x := by
  refine MeasureTheory.intervalIntegral_integral_swap ?_; rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod hΩ.isCompact_closure)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc subset_closure)

private lemma continuous_prefix_integral {E : Type*} [TopologicalSpace E] {f : ℝ → E → ℝ}
    (hf : Continuous (Function.uncurry f)) (a : ℝ) :
    Continuous (fun p : ℝ × E ↦ ∫ τ in a..p.1, f τ p.2) :=
  (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (f := fun x τ ↦ f τ x) (hf.comp continuous_swap) (a₀ := a)).comp
    (continuous_snd.prodMk continuous_fst)

private lemma continuous_tail_integral {E : Type*} [TopologicalSpace E] {f : ℝ → E → ℝ}
    (hf : Continuous (Function.uncurry f)) (T : ℝ) :
    Continuous (fun p : ℝ × E ↦ ∫ τ in p.1..T, f τ p.2) := by
  have hT : Continuous (fun p : ℝ × E ↦ ∫ τ in (0 : ℝ)..T, f τ p.2) :=
    (continuous_prefix_integral hf 0).comp (continuous_const.prodMk continuous_snd)
  refine (hT.sub (continuous_prefix_integral hf 0)).congr fun p ↦ ?_
  have hc : Continuous (fun τ ↦ f τ p.2) := hf.comp (continuous_id.prodMk continuous_const)
  change (∫ τ in (0 : ℝ)..T, f τ p.2) - (∫ τ in (0 : ℝ)..p.1, f τ p.2) = ∫ τ in p.1..T, f τ p.2
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 p.1) (hc.intervalIntegrable (μ := volume) p.1 T)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Phase-field fracture gradient stiffness coefficient `(G_c * ℓ) / (2 * c_w)`. -/
noncomputable def fractureGradCoeff (p : ElastoplasticMaterial) : ℝ :=
  (p.toughness * p.lengthScale) / (2 * p.cw)

theorem fractureGradCoeff_def (p : ElastoplasticMaterial) :
    fractureGradCoeff p = (p.toughness * p.lengthScale) / (2 * p.cw) := by rfl

/-- Pointwise damage KKT residual `D_a` coupling elastic, plastic, gradient, and rate terms. -/
noncomputable def damageResidualDa (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG divFlux psiDeriv : ℝ) : ℝ :=
  elasticEnergyDerivDamage p ε εp a +
    degradationDeriv p.residualStiffness a * (plasticPotential p q + intG) - divFlux +
    (p.toughness / (4 * p.lengthScale * p.cw)) * damageHardeningDeriv p.damageLinearWeight a +
    psiDeriv

theorem damageResidualDa_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q a intG divFlux psiDeriv : ℝ) : damageResidualDa p ε εp q a intG divFlux psiDeriv =
      elasticEnergyDerivDamage p ε εp a +
        degradationDeriv p.residualStiffness a * (plasticPotential p q + intG) - divFlux +
        (p.toughness / (4 * p.lengthScale * p.cw)) * damageHardeningDeriv p.damageLinearWeight a +
        psiDeriv := by rfl

/-- Pointwise Lagrangian integrand of the augmented trajectory objective. -/
noncomputable def augmentedIntegrand (p : ElastoplasticMaterial) (oVal : ℝ)
    (uDDot fb xi : EuclideanSpace ℝ ι) (ε gradXi εp εpDot mu : Matrix ι ι ℝ)
    (q qDot gamma a aDot b intG divFlux psiDeriv : ℝ) : ℝ :=
  oVal + p.rho * ⟪uDDot, xi⟫_ℝ + ⟪cauchyStress p ε εp a, gradXi⟫_ℝ - ⟪fb, xi⟫_ℝ +
    gamma * qDot * (normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot) +
    ⟪mu, εpDot - qDot • plasticFlowDir p ε εp⟫_ℝ +
    b * aDot * damageResidualDa p ε εp q a intG divFlux psiDeriv

theorem augmentedIntegrand_def (p : ElastoplasticMaterial) (oVal : ℝ)
    (uDDot fb xi : EuclideanSpace ℝ ι) (ε gradXi εp εpDot mu : Matrix ι ι ℝ)
    (q qDot gamma a aDot b intG divFlux psiDeriv : ℝ) :
    augmentedIntegrand p oVal uDDot fb xi ε gradXi εp εpDot mu q qDot gamma a aDot b intG
        divFlux psiDeriv =
      oVal + p.rho * ⟪uDDot, xi⟫_ℝ + ⟪cauchyStress p ε εp a, gradXi⟫_ℝ - ⟪fb, xi⟫_ℝ +
        gamma * qDot *
          (normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot) +
        ⟪mu, εpDot - qDot • plasticFlowDir p ε εp⟫_ℝ +
        b * aDot * damageResidualDa p ε εp q a intG divFlux psiDeriv := by rfl

/-- Pointwise explicit design-sensitivity coefficient multiplying `δη` in the total variation. -/
noncomputable def sensitivityIntegrand (mat : ℝ → ElastoplasticMaterial) (η doDeta : ℝ)
    (uDDot xi gradBa gradA : EuclideanSpace ℝ ι) (ε gradXi εp : Matrix ι ι ℝ)
    (q qDot gamma a aDot b intDg dPsiDeta : ℝ) : ℝ :=
  let p := mat η
  doDeta + deriv (fun η' ↦ (mat η').rho) η * ⟪uDDot, xi⟫_ℝ +
    ⟪deriv (fun η' ↦ cauchyStress (mat η') ε εp a) η, gradXi⟫_ℝ +
    b * aDot * (deriv (fun η' ↦ elasticEnergyDerivDamage (mat η') ε εp a) η +
      degradationDeriv p.residualStiffness a * deriv (fun η' ↦ plasticPotential (mat η') q) η +
      degradationDeriv p.residualStiffness a * intDg) +
    (1 / (2 * p.cw)) * deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) η *
      ⟪gradBa, gradA⟫_ℝ +
    b * aDot * ((damageHardeningDeriv p.damageLinearWeight a / (4 * p.cw)) *
      deriv (fun η' ↦ (mat η').toughness / (mat η').lengthScale) η + dPsiDeta) +
    gamma * qDot * (deriv (fun η' ↦ normalizedMisesStress (mat η') ε εp) η -
      deriv (fun η' ↦ hardeningStress (mat η') q) η -
      deriv (fun η' ↦ plasticRateDeriv (mat η') qDot) η)

theorem sensitivityIntegrand_def (mat : ℝ → ElastoplasticMaterial) (η doDeta : ℝ)
    (uDDot xi gradBa gradA : EuclideanSpace ℝ ι) (ε gradXi εp : Matrix ι ι ℝ)
    (q qDot gamma a aDot b intDg dPsiDeta : ℝ) :
    sensitivityIntegrand mat η doDeta uDDot xi gradBa gradA ε gradXi εp q qDot gamma a aDot b
        intDg dPsiDeta =
      doDeta + deriv (fun η' ↦ (mat η').rho) η * ⟪uDDot, xi⟫_ℝ +
        ⟪deriv (fun η' ↦ cauchyStress (mat η') ε εp a) η, gradXi⟫_ℝ +
        b * aDot * (deriv (fun η' ↦ elasticEnergyDerivDamage (mat η') ε εp a) η +
          degradationDeriv (mat η).residualStiffness a *
            deriv (fun η' ↦ plasticPotential (mat η') q) η +
          degradationDeriv (mat η).residualStiffness a * intDg) +
        (1 / (2 * (mat η).cw)) * deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) η *
          ⟪gradBa, gradA⟫_ℝ +
        b * aDot * ((damageHardeningDeriv (mat η).damageLinearWeight a / (4 * (mat η).cw)) *
          deriv (fun η' ↦ (mat η').toughness / (mat η').lengthScale) η + dPsiDeta) +
        gamma * qDot * (deriv (fun η' ↦ normalizedMisesStress (mat η') ε εp) η -
          deriv (fun η' ↦ hardeningStress (mat η') q) η -
          deriv (fun η' ↦ plasticRateDeriv (mat η') qDot) η) := by rfl

/-- Adjoint stress tensor contracting with `∇δu` in the adjoint displacement weak equation. -/
noncomputable def adjointDispStress (p : ElastoplasticMaterial)
    (ε εp gradXi mu : Matrix ι ι ℝ) (qDot gamma a aDot b : ℝ) : Matrix ι ι ℝ :=
  elasticTangentCLM p ε εp a gradXi + (b * aDot) • cauchyStressDerivDamage p ε εp a +
    (gamma * qDot * (2 * p.shearModulus)) • plasticFlowDir p ε εp -
    qDot • plasticFlowDerivStrainCLM p ε εp mu

theorem adjointDispStress_def (p : ElastoplasticMaterial) (ε εp gradXi mu : Matrix ι ι ℝ)
    (qDot gamma a aDot b : ℝ) : adjointDispStress p ε εp gradXi mu qDot gamma a aDot b =
      elasticTangentCLM p ε εp a gradXi + (b * aDot) • cauchyStressDerivDamage p ε εp a +
        (gamma * qDot * (2 * p.shearModulus)) • plasticFlowDir p ε εp -
        qDot • plasticFlowDerivStrainCLM p ε εp mu := by rfl

/-- Symmetry of `adjointDispStress` when `ε`, `ε^p`, `gradXi`, and `μ` are symmetric. -/
theorem isSymm_adjointDispStress (p : ElastoplasticMaterial) {ε εp gradXi mu : Matrix ι ι ℝ}
    (hε : ε.IsSymm) (hεp : εp.IsSymm) (hxi : gradXi.IsSymm) (hmu : mu.IsSymm)
    (qDot gamma a aDot b : ℝ) :
    (adjointDispStress p ε εp gradXi mu qDot gamma a aDot b).IsSymm := by
  rw [adjointDispStress_def]
  exact (((isSymm_elasticTangentCLM p ε εp a hxi).add
    ((isSymm_cauchyStressDerivDamage p hε hεp a).smul _)).add
    ((isSymm_plasticFlowDir p hε hεp).smul _)).sub
    ((isSymm_plasticFlowDerivStrainCLM p hε hεp hmu).smul _)

/-- Repaired plastic hardening dual momentum retaining `-∂ḡ* / ∂q̇` inside the `γ` bracket. -/
noncomputable def adjointPlasticMomentum (p : ElastoplasticMaterial) (ε εp mu : Matrix ι ι ℝ)
    (q qDot gamma tailInt : ℝ) : ℝ :=
  gamma * (normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot) -
    gamma * qDot * plasticRateDeriv2 p qDot + plasticRateDeriv p qDot * tailInt -
    ⟪mu, plasticFlowDir p ε εp⟫_ℝ

theorem adjointPlasticMomentum_def (p : ElastoplasticMaterial) (ε εp mu : Matrix ι ι ℝ)
    (q qDot gamma tailInt : ℝ) : adjointPlasticMomentum p ε εp mu q qDot gamma tailInt =
      gamma * (normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot) -
        gamma * qDot * plasticRateDeriv2 p qDot + plasticRateDeriv p qDot * tailInt -
        ⟪mu, plasticFlowDir p ε εp⟫_ℝ := by rfl

/-- Source right-hand side of the plastic hardening adjoint equation. -/
noncomputable def adjointPlasticRHS (p : ElastoplasticMaterial)
    (doDq q qDot gamma a aDot b : ℝ) : ℝ :=
  doDq + b * aDot * degradationDeriv p.residualStiffness a * hardeningStress p q -
    gamma * qDot * hardeningStressDeriv p q

theorem adjointPlasticRHS_def (p : ElastoplasticMaterial) (doDq q qDot gamma a aDot b : ℝ) :
    adjointPlasticRHS p doDq q qDot gamma a aDot b =
      doDq + b * aDot * degradationDeriv p.residualStiffness a * hardeningStress p q -
        gamma * qDot * hardeningStressDeriv p q := by rfl

/-- Right-hand side of the plastic-strain adjoint ODE `dμ / dt = ...`. -/
noncomputable def adjointPlasticStrainRHS (p : ElastoplasticMaterial)
    (doDεp ε εp gradXi mu : Matrix ι ι ℝ) (qDot gamma a aDot b : ℝ) : Matrix ι ι ℝ :=
  doDεp - elasticTangentCLM p ε εp a gradXi - (b * aDot) • cauchyStressDerivDamage p ε εp a -
    (gamma * qDot * (2 * p.shearModulus)) • plasticFlowDir p ε εp +
    qDot • plasticFlowDerivStrainCLM p ε εp mu

theorem adjointPlasticStrainRHS_def (p : ElastoplasticMaterial)
    (doDεp ε εp gradXi mu : Matrix ι ι ℝ) (qDot gamma a aDot b : ℝ) :
    adjointPlasticStrainRHS p doDεp ε εp gradXi mu qDot gamma a aDot b =
      doDεp - elasticTangentCLM p ε εp a gradXi - (b * aDot) • cauchyStressDerivDamage p ε εp a -
        (gamma * qDot * (2 * p.shearModulus)) • plasticFlowDir p ε εp +
        qDot • plasticFlowDerivStrainCLM p ε εp mu := by rfl

/-- Relation `adjointPlasticStrainRHS = doDεp - adjointDispStress` via `ε - ε^p` coupling. -/
theorem adjointPlasticStrainRHS_eq_sub_adjointDispStress (p : ElastoplasticMaterial)
    (doDεp ε εp gradXi mu : Matrix ι ι ℝ) (qDot gamma a aDot b : ℝ) :
    adjointPlasticStrainRHS p doDεp ε εp gradXi mu qDot gamma a aDot b =
      doDεp - adjointDispStress p ε εp gradXi mu qDot gamma a aDot b := by
  rw [adjointPlasticStrainRHS_def, adjointDispStress_def]; abel

/-- Damage adjoint dual momentum `D_a b + (∂²ψ̄* / ∂ȧ²) b ȧ`. -/
def adjointDamageMomentum (da b aDot psiDeriv2 : ℝ) : ℝ := da * b + psiDeriv2 * b * aDot

theorem adjointDamageMomentum_def (da b aDot psiDeriv2 : ℝ) :
    adjointDamageMomentum da b aDot psiDeriv2 = da * b + psiDeriv2 * b * aDot := by rfl

/-- Right-hand side of the damage adjoint evolution equation. -/
noncomputable def adjointDamageRHS (p : ElastoplasticMaterial) (doDa : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q a aDot b intG divBaFlux : ℝ) : ℝ :=
  doDa + ⟪cauchyStressDerivDamage p ε εp a, gradXi⟫_ℝ +
    b * aDot * (elasticEnergyDeriv2Damage p ε εp a +
      (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight) +
    b * aDot * degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) - divBaFlux

theorem adjointDamageRHS_def (p : ElastoplasticMaterial) (doDa : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q a aDot b intG divBaFlux : ℝ) :
    adjointDamageRHS p doDa ε εp gradXi q a aDot b intG divBaFlux =
      doDa + ⟪cauchyStressDerivDamage p ε εp a, gradXi⟫_ℝ +
        b * aDot * (elasticEnergyDeriv2Damage p ε εp a +
          (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight) +
        b * aDot * degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) -
        divBaFlux := by rfl

/-- Explicit design derivative of `augmentedIntegrand` at fixed forward state (`∂M / ∂η = 0`). -/
theorem hasDerivAt_augmentedIntegrand_design {mat : ℝ → ElastoplasticMaterial} {η : ℝ}
    {oEta intGEta divFluxEta psiEta : ℝ → ℝ}
    {uDDot fb xi : EuclideanSpace ℝ ι} {ε gradXi εp εpDot mu : Matrix ι ι ℝ}
    {q qDot gamma a aDot b doDeta intDg dDivFlux dPsiDeta : ℝ}
    (hcw : (fun η' ↦ (mat η').cw) =ᶠ[𝓝 η] fun _ ↦ (mat η).cw)
    (hd1 : (fun η' ↦ (mat η').residualStiffness) =ᶠ[𝓝 η] fun _ ↦ (mat η).residualStiffness)
    (hw1 : (fun η' ↦ (mat η').damageLinearWeight) =ᶠ[𝓝 η] fun _ ↦ (mat η).damageLinearWeight)
    (hμ : ∀ᶠ η' in 𝓝 η, 0 < (mat η').shearModulus)
    (hrho : DifferentiableAt ℝ (fun η' ↦ (mat η').rho) η)
    (hsig : DifferentiableAt ℝ (fun η' ↦ cauchyStress (mat η') ε εp a) η)
    (hwed : DifferentiableAt ℝ (fun η' ↦ elasticEnergyDerivDamage (mat η') ε εp a) η)
    (hwp : DifferentiableAt ℝ (fun η' ↦ plasticPotential (mat η') q) η)
    (hgc : DifferentiableAt ℝ (fun η' ↦ (mat η').toughness / (mat η').lengthScale) η)
    (hmises : DifferentiableAt ℝ (fun η' ↦ normalizedMisesStress (mat η') ε εp) η)
    (hsig0 : DifferentiableAt ℝ (fun η' ↦ hardeningStress (mat η') q) η)
    (hrate : DifferentiableAt ℝ (fun η' ↦ plasticRateDeriv (mat η') qDot) η)
    (ho : HasDerivAt oEta doDeta η) (hintG : HasDerivAt intGEta intDg η)
    (hdiv : HasDerivAt divFluxEta dDivFlux η) (hpsi : HasDerivAt psiEta dPsiDeta η) :
    HasDerivAt (fun η' ↦ augmentedIntegrand (mat η') (oEta η') uDDot fb xi ε gradXi εp εpDot mu
        q qDot gamma a aDot b (intGEta η') (divFluxEta η') (psiEta η'))
      (sensitivityIntegrand mat η doDeta uDDot xi 0 0 ε gradXi εp q qDot gamma a aDot b intDg
        dPsiDeta - b * aDot * dDivFlux) η := by
  have hflow : HasDerivAt (fun η' ↦ ⟪mu, εpDot - qDot • plasticFlowDir (mat η') ε εp⟫_ℝ) 0 η := by
    refine (hasDerivAt_const η
      ⟪mu, εpDot - qDot • plasticFlowDir (mat η) ε εp⟫_ℝ).congr_of_eventuallyEq ?_
    filter_upwards [hμ] with η' hη'
    rw [plasticFlowDir_eq_of_shearModulus_pos hη',
      plasticFlowDir_eq_of_shearModulus_pos hμ.self_of_nhds]
  have hsig_in : HasDerivAt (fun η' ↦ ⟪cauchyStress (mat η') ε εp a, gradXi⟫_ℝ)
      ⟪deriv (fun η' ↦ cauchyStress (mat η') ε εp a) η, gradXi⟫_ℝ η := by
    have h := hasDerivAt_matrix_inner hsig.hasDerivAt (hasDerivAt_const η gradXi)
    change HasDerivAt (fun η' ↦ ⟪cauchyStress (mat η') ε εp a, gradXi⟫_ℝ)
      (⟪deriv (fun η' ↦ cauchyStress (mat η') ε εp a) η, gradXi⟫_ℝ +
        ⟪cauchyStress (mat η) ε εp a, 0⟫_ℝ) η at h
    simpa only [inner_zero_right, add_zero] using h
  have hda := (((hwed.hasDerivAt.add ((hwp.hasDerivAt.add hintG).const_mul
      (degradationDeriv (mat η).residualStiffness a))).sub hdiv).add
    (hgc.hasDerivAt.mul_const (damageHardeningDeriv (mat η).damageLinearWeight a /
      (4 * (mat η).cw)))).add hpsi
  have htot := (((((ho.add (hrho.hasDerivAt.mul_const ⟪uDDot, xi⟫_ℝ)).add hsig_in).sub
    (hasDerivAt_const η ⟪fb, xi⟫_ℝ)).add
      (((hmises.hasDerivAt.sub hsig0.hasDerivAt).sub hrate.hasDerivAt).const_mul
        (gamma * qDot))).add hflow).add (hda.const_mul (b * aDot))
  refine (htot.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hcw, hd1, hw1] with η' hcw' hd1' hw1'
    rw [augmentedIntegrand_def, damageResidualDa_def, hcw', hd1', hw1']; dsimp; ring
  · rw [sensitivityIntegrand_def, inner_zero_left, mul_zero]; ring

/-- Temporal history and integration-by-parts cancellation of the plastic hardening `(δq, δq̇)`
variation over `[0, T]` under `δq 0 = 0`, `γ T = 0`, `μ T = 0`, and repaired plastic adjoint
evolution. -/
theorem adjoint_plasticHardening_variation_cancel (p : ElastoplasticMaterial) {T : ℝ} (hT : 0 ≤ T)
    {ε εp mu : ℝ → Matrix ι ι ℝ} {q qDot gamma a aDot b doDq δq δqDot : ℝ → ℝ}
    (hq0 : δq 0 = 0) (hγT : gamma T = 0) (hμT : mu T = 0)
    (hq_d : ∀ t ∈ Icc 0 T, HasDerivAt δq (δqDot t) t)
    (hadj_q : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s ↦ adjointPlasticMomentum p (ε s) (εp s) (mu s) (q s) (qDot s) (gamma s)
        (∫ τ in s..T, b τ * aDot τ * degradationDeriv p.residualStiffness (a τ)))
      (adjointPlasticRHS p (doDq t) (q t) (qDot t) (gamma t) (a t) (aDot t) (b t)) t)
    (hw_c : ContinuousOn (fun t ↦ b t * aDot t * degradationDeriv p.residualStiffness (a t))
      (Icc 0 T))
    (hrate_c : ContinuousOn (fun t ↦ plasticRateDeriv p (qDot t)) (Icc 0 T))
    (hPq_c : ContinuousOn (fun s ↦ adjointPlasticMomentum p (ε s) (εp s) (mu s) (q s) (qDot s)
      (gamma s) (∫ τ in s..T, b τ * aDot τ * degradationDeriv p.residualStiffness (a τ)))
      (Icc 0 T))
    (hRq_c : ContinuousOn (fun t ↦ adjointPlasticRHS p (doDq t) (q t) (qDot t) (gamma t) (a t)
      (aDot t) (b t)) (Icc 0 T))
    (hδq_c : ContinuousOn δq (Icc 0 T)) (hδq'_c : ContinuousOn δqDot (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T,
      (adjointPlasticRHS p (doDq t) (q t) (qDot t) (gamma t) (a t) (aDot t) (b t) * δq t +
        (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
            plasticRateDeriv p (qDot t)) -
          gamma t * qDot t * plasticRateDeriv2 p (qDot t) -
          ⟪mu t, plasticFlowDir p (ε t) (εp t)⟫_ℝ) * δqDot t +
        (b t * aDot t * degradationDeriv p.residualStiffness (a t)) *
          ∫ τ in (0 : ℝ)..t, plasticRateDeriv p (qDot τ) * δqDot τ) = 0 := by
  let Pq := fun s ↦ adjointPlasticMomentum p (ε s) (εp s) (mu s) (q s) (qDot s) (gamma s)
    (∫ τ in s..T, b τ * aDot τ * degradationDeriv p.residualStiffness (a τ))
  let Rq := fun t ↦ adjointPlasticRHS p (doDq t) (q t) (qDot t) (gamma t) (a t) (aDot t) (b t)
  let w := fun t ↦ b t * aDot t * degradationDeriv p.residualStiffness (a t)
  let g := fun τ ↦ plasticRateDeriv p (qDot τ) * δqDot τ
  have hg_c : ContinuousOn g (Icc 0 T) := hrate_c.mul hδq'_c
  have hW_c : ContinuousOn (fun s ↦ ∫ τ in s..T, w τ) (Icc 0 T) := by
    let wExt : ℝ → ℝ := fun x ↦ w (projIcc 0 T hT x)
    have hwC : Continuous wExt := hw_c.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 T hT x).2
    have hW_g : Continuous (fun s ↦ ∫ τ in s..T, wExt τ) :=
      ((continuous_const (y := ∫ τ in (0 : ℝ)..T, wExt τ)).sub
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a b ↦ hwC.intervalIntegrable (μ := volume) a b) 0)).congr fun s ↦ by
        change (∫ τ in (0 : ℝ)..T, wExt τ) - (∫ τ in (0 : ℝ)..s, wExt τ) = ∫ τ in s..T, wExt τ
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hwC.intervalIntegrable (μ := volume) 0 s) (hwC.intervalIntegrable (μ := volume) s T)]
    refine hW_g.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.2] at hτ
    exact congrArg w (congrArg Subtype.val (projIcc_of_mem hT ⟨hs.1.trans hτ.1, hτ.2⟩)).symm
  have hG_c : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 T) := by
    let gExt : ℝ → ℝ := fun x ↦ g (projIcc 0 T hT x)
    have hgC : Continuous gExt := hg_c.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 T hT x).2
    refine (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hgC.intervalIntegrable (μ := volume) a b) 0 |>.continuousOn).congr fun t ht ↦
      intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    exact congrArg g (congrArg Subtype.val (projIcc_of_mem hT ⟨hτ.1, hτ.2.trans ht.2⟩)).symm
  have hPq0_c : ContinuousOn (fun t ↦ Pq t - plasticRateDeriv p (qDot t) * ∫ τ in t..T, w τ)
      (Icc 0 T) := hPq_c.sub (hrate_c.mul hW_c)
  have h1_int : IntervalIntegrable (fun t ↦ Rq t * δq t +
      (Pq t - plasticRateDeriv p (qDot t) * ∫ τ in t..T, w τ) * δqDot t) volume 0 T :=
    ((hRq_c.mul hδq_c).add (hPq0_c.mul hδq'_c)).intervalIntegrable_of_Icc (μ := volume) hT
  have h2_int : IntervalIntegrable (fun t ↦ w t * ∫ τ in (0 : ℝ)..t, g τ) volume 0 T :=
    (hw_c.mul hG_c).intervalIntegrable_of_Icc (μ := volume) hT
  have h3_int : IntervalIntegrable (fun t ↦ (∫ τ in t..T, w τ) * g t) volume 0 T :=
    (hW_c.mul hg_c).intervalIntegrable_of_Icc (μ := volume) hT
  have h_eq : ∫ t in (0 : ℝ)..T, (Rq t * δq t +
      (gamma t * (normalizedMisesStress p (ε t) (εp t) - hardeningStress p (q t) -
          plasticRateDeriv p (qDot t)) -
        gamma t * qDot t * plasticRateDeriv2 p (qDot t) -
        ⟪mu t, plasticFlowDir p (ε t) (εp t)⟫_ℝ) * δqDot t + w t * ∫ τ in (0 : ℝ)..t, g τ) =
      ∫ t in (0 : ℝ)..T, (Rq t * δq t + Pq t * δqDot t) := by
    have hsplit1 := intervalIntegral.integral_add h1_int h2_int
    have hsplit2 := intervalIntegral.integral_add h1_int h3_int
    calc _ = ∫ t in (0 : ℝ)..T, (Rq t * δq t +
            (Pq t - plasticRateDeriv p (qDot t) * ∫ τ in t..T, w τ) * δqDot t +
              w t * ∫ τ in (0 : ℝ)..t, g τ) :=
          intervalIntegral.integral_congr fun _ _ ↦ by
            simp only [Pq, w, adjointPlasticMomentum_def]; ring
      _ = ∫ t in (0 : ℝ)..T, (Rq t * δq t +
            (Pq t - plasticRateDeriv p (qDot t) * ∫ τ in t..T, w τ) * δqDot t +
              (∫ τ in t..T, w τ) * g t) := by
          rw [hsplit1, integral_history_ibp hT hw_c hg_c, ← hsplit2]
      _ = ∫ t in (0 : ℝ)..T, (Rq t * δq t + Pq t * δqDot t) :=
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp [g]; ring
  rw [h_eq]; have hPT : Pq T = 0 := by simp [Pq, adjointPlasticMomentum_def, hγT, hμT]
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real, RCLike.re_to_real,
    mul_comm] using integral_inner_deriv_cancel hT hq0 hPT hadj_q hq_d hPq_c hRq_c hδq_c hδq'_c

/-- Continuous Adjoint Sensitivity Cancellation Theorem: over `[0, T]` (`0 ≤ T`) and bounded `Ω`,
under quiescent initial forward variations, quiescent terminal adjoints, compact support of
`b * ȧ` in `Ω`, and the continuous adjoint evolution equations, spatial and temporal integration
by parts annihilates all state variations `(δu, δq, δε^p, δa)`, leaving the explicit sensitivity
integral. -/
theorem continuous_adjoint_sensitivity_cancellation {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {mat : ℝ → ElastoplasticMaterial} {η δη : EuclideanSpace ℝ ι → ℝ}
    {δu δuDot δuDDot xi xiDot xiDDot doDu uDDot : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ε εp mu doDεp δεp δεpDot : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {q qDot gamma a aDot b doDeta doDq δq δqDot doDa δa δaDot intG intDg dPsiDeta psiDeriv
      psiDeriv2 : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 fun x ↦ fractureGradCoeff (mat (η x)))
    (hdκ_cd : ContDiff ℝ 1 fun x ↦ (1 / (2 * (mat (η x)).cw)) *
      deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) (η x) * δη x)
    (ha_cd : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (a t)) (hδa_cd : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (δa t))
    (hba_cd : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 fun x ↦ b t x * aDot t x)
    (hba_supp : ∀ t ∈ Icc 0 T, HasCompactSupport fun x ↦ b t x * aDot t x)
    (hba_Ω : ∀ t ∈ Icc 0 T, tsupport (fun x ↦ b t x * aDot t x) ⊆ Ω)
    (hε_symm : ∀ t ∈ Icc 0 T, ∀ x, (ε t x).IsSymm)
    (hεp_symm : ∀ t ∈ Icc 0 T, ∀ x, (εp t x).IsSymm)
    (hmu_symm : ∀ t ∈ Icc 0 T, ∀ x, (mu t x).IsSymm)
    (hu0 : ∀ x ∈ Ω, δu 0 x = 0) (hu'0 : ∀ x ∈ Ω, δuDot 0 x = 0)
    (hq0 : ∀ x ∈ Ω, δq 0 x = 0) (hεp0 : ∀ x ∈ Ω, δεp 0 x = 0) (ha0 : ∀ x ∈ Ω, δa 0 x = 0)
    (hxiT : ∀ x ∈ Ω, xi T x = 0) (hxi'T : ∀ x ∈ Ω, xiDot T x = 0)
    (hγT : ∀ x ∈ Ω, gamma T x = 0) (hμT : ∀ x ∈ Ω, mu T x = 0) (hbT : ∀ x ∈ Ω, b T x = 0)
    (hu_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ δu s x) (δuDot t x) t)
    (hu'_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ δuDot s x) (δuDDot t x) t)
    (hξ_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ xi s x) (xiDot t x) t)
    (hξ'_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ xiDot s x) (xiDDot t x) t)
    (hq_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ δq s x) (δqDot t x) t)
    (hεp_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ δεp s x) (δεpDot t x) t)
    (ha_d : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ δa s x) (δaDot t x) t)
    (hadj_u : ∀ t ∈ Icc 0 T, ∫ x in Ω,
      ((mat (η x)).rho * ⟪xiDDot t x, δu t x⟫_ℝ + ⟪doDu t x, δu t x⟫_ℝ +
        ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x) (mu t x)
          (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
          Matrix.deformationMatrix (δu t) x⟫_ℝ) = 0)
    (hadj_q : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s ↦ adjointPlasticMomentum (mat (η x)) (ε s x) (εp s x) (mu s x) (q s x) (qDot s x)
        (gamma s x)
        (∫ τ in s..T, b τ x * aDot τ x * degradationDeriv (mat (η x)).residualStiffness (a τ x)))
      (adjointPlasticRHS (mat (η x)) (doDq t x) (q t x) (qDot t x) (gamma t x) (a t x)
        (aDot t x) (b t x)) t)
    (hadj_εp : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ mu s x)
      (adjointPlasticStrainRHS (mat (η x)) (doDεp t x) (ε t x) (εp t x) (symmStrain (xi t) x)
        (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x)) t)
    (hadj_a : ∀ x ∈ Ω, ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s ↦ adjointDamageMomentum
        (damageResidualDa (mat (η x)) (ε s x) (εp s x) (q s x) (a s x) (intG s x)
          (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (a s) y) x)
          (psiDeriv s x)) (b s x) (aDot s x) (psiDeriv2 s x))
      (adjointDamageRHS (mat (η x)) (doDa t x) (ε t x) (εp t x) (symmStrain (xi t) x) (q t x)
        (a t x) (aDot t x) (b t x) (intG t x)
        (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
          gradient (fun z ↦ b t z * aDot t z) y) x)) t)
    (h_reg : Continuous (fun x ↦ (mat (η x)).rho) ∧ Continuous (Function.uncurry δu) ∧
      Continuous (Function.uncurry δuDot) ∧ Continuous (Function.uncurry δuDDot) ∧
      Continuous (Function.uncurry xi) ∧ Continuous (Function.uncurry xiDot) ∧
      Continuous (Function.uncurry xiDDot) ∧ Continuous (Function.uncurry doDu) ∧
      Continuous (Function.uncurry δq) ∧ Continuous (Function.uncurry δqDot) ∧
      Continuous (Function.uncurry δεp) ∧ Continuous (Function.uncurry δεpDot) ∧
      Continuous (Function.uncurry mu) ∧ Continuous (Function.uncurry δa) ∧
      Continuous (Function.uncurry δaDot) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ b p.1 p.2 * aDot p.1 p.2 *
        degradationDeriv (mat (η p.2)).residualStiffness (a p.1 p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ plasticRateDeriv (mat (η p.2)) (qDot p.1 p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointPlasticMomentum (mat (η p.2))
        (ε p.1 p.2) (εp p.1 p.2) (mu p.1 p.2) (q p.1 p.2) (qDot p.1 p.2) (gamma p.1 p.2)
        (∫ τ in p.1..T, b τ p.2 * aDot τ p.2 *
          degradationDeriv (mat (η p.2)).residualStiffness (a τ p.2))) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointPlasticRHS (mat (η p.2)) (doDq p.1 p.2)
        (q p.1 p.2) (qDot p.1 p.2) (gamma p.1 p.2) (a p.1 p.2) (aDot p.1 p.2) (b p.1 p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointPlasticStrainRHS (mat (η p.2))
        (doDεp p.1 p.2) (ε p.1 p.2) (εp p.1 p.2) (symmStrain (xi p.1) p.2) (mu p.1 p.2)
        (qDot p.1 p.2) (gamma p.1 p.2) (a p.1 p.2) (aDot p.1 p.2) (b p.1 p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointDamageMomentum
        (damageResidualDa (mat (η p.2)) (ε p.1 p.2) (εp p.1 p.2) (q p.1 p.2) (a p.1 p.2)
          (intG p.1 p.2) (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
            gradient (a p.1) y) p.2) (psiDeriv p.1 p.2))
        (b p.1 p.2) (aDot p.1 p.2) (psiDeriv2 p.1 p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointDamageRHS (mat (η p.2)) (doDa p.1 p.2)
        (ε p.1 p.2) (εp p.1 p.2) (symmStrain (xi p.1) p.2) (q p.1 p.2) (a p.1 p.2) (aDot p.1 p.2)
        (b p.1 p.2) (intG p.1 p.2) (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
          gradient (fun z ↦ b p.1 z * aDot p.1 z) y) p.2)) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ adjointDamageRHS (mat (η p.2)) (doDa p.1 p.2)
        (ε p.1 p.2) (εp p.1 p.2) (symmStrain (xi p.1) p.2) (q p.1 p.2) (a p.1 p.2) (aDot p.1 p.2)
        (b p.1 p.2) (intG p.1 p.2) 0) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ sensitivityIntegrand mat (η x) (doDeta t x)
        (uDDot t x) (xi t x) 0 0 (ε t x) (symmStrain (xi t) x) (εp t x) (q t x) (qDot t x)
        (gamma t x) (a t x) (aDot t x) (b t x) (intDg t x) (dPsiDeta t x) * δη x) Ω) ∧
      (∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x)
        (symmStrain (xi t) x) (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
        symmStrain (δu t) x⟫_ℝ) Ω)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (sensitivityIntegrand mat (η x) (doDeta t x) (uDDot t x) (xi t x) 0 0 (ε t x)
            (symmStrain (xi t) x) (εp t x) (q t x) (qDot t x) (gamma t x) (a t x) (aDot t x)
            (b t x) (intDg t x) (dPsiDeta t x) * δη x +
          (b t x * aDot t x) * (-spatialDiv (fun y ↦ ((1 / (2 * (mat (η y)).cw)) *
            deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) (η y) * δη y) •
              gradient (a t) y) x))) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (⟪doDu t x, δu t x⟫_ℝ + (mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ +
          ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x) (mu t x)
            (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x), symmStrain (δu t) x⟫_ℝ)) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (adjointPlasticRHS (mat (η x)) (doDq t x) (q t x) (qDot t x) (gamma t x) (a t x)
            (aDot t x) (b t x) * δq t x +
          (gamma t x * (normalizedMisesStress (mat (η x)) (ε t x) (εp t x) -
              hardeningStress (mat (η x)) (q t x) - plasticRateDeriv (mat (η x)) (qDot t x)) -
            gamma t x * qDot t x * plasticRateDeriv2 (mat (η x)) (qDot t x) -
            ⟪mu t x, plasticFlowDir (mat (η x)) (ε t x) (εp t x)⟫_ℝ) * δqDot t x +
          (b t x * aDot t x * degradationDeriv (mat (η x)).residualStiffness (a t x)) *
            ∫ τ in (0 : ℝ)..t, plasticRateDeriv (mat (η x)) (qDot τ x) * δqDot τ x)) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (⟪mu t x, δεpDot t x⟫_ℝ +
          ⟪adjointPlasticStrainRHS (mat (η x)) (doDεp t x) (ε t x) (εp t x)
            (symmStrain (xi t) x) (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
            δεp t x⟫_ℝ)) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (adjointDamageRHS (mat (η x)) (doDa t x) (ε t x) (εp t x) (symmStrain (xi t) x) (q t x)
            (a t x) (aDot t x) (b t x) (intG t x) 0 * δa t x +
          (-(b t x * aDot t x) * spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
            gradient (δa t) y) x) +
          adjointDamageMomentum
            (damageResidualDa (mat (η x)) (ε t x) (εp t x) (q t x) (a t x) (intG t x)
              (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (a t) y) x)
              (psiDeriv t x)) (b t x) (aDot t x) (psiDeriv2 t x) * δaDot t x)) =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        sensitivityIntegrand mat (η x) (doDeta t x) (uDDot t x) (xi t x)
          (gradient (fun z ↦ b t z * aDot t z) x) (gradient (a t) x) (ε t x)
          (symmStrain (xi t) x) (εp t x) (q t x) (qDot t x) (gamma t x) (a t x) (aDot t x)
          (b t x) (intDg t x) (dPsiDeta t x) * δη x := by
  obtain ⟨hcρ, hcu, hcu', hcu'', hcξ, hcξ', hcξ'', hcdo, hcdq, hcdq', hcdep, hcdep', hcmu, hcda,
    hcda', hcw, hcrate, hcPq, hcRq, hcRep, hcPa, hcRa, hcRa0, hexp_i, hdisp_i⟩ := h_reg
  have hint_bdd : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Continuous f → IntegrableOn f Ω := fun hf ↦
    (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  let mk_t := fun t : ℝ ↦ (continuous_const.prodMk continuous_id : Continuous fun x :
    EuclideanSpace ℝ ι ↦ (t, x))
  let mk_x := fun x : EuclideanSpace ℝ ι ↦
    (continuous_id.prodMk continuous_const : Continuous fun t : ℝ ↦ (t, x))
  have hI0 : ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (sensitivityIntegrand mat (η x) (doDeta t x) (uDDot t x) (xi t x) 0 0 (ε t x)
            (symmStrain (xi t) x) (εp t x) (q t x) (qDot t x) (gamma t x) (a t x) (aDot t x)
            (b t x) (intDg t x) (dPsiDeta t x) * δη x +
          (b t x * aDot t x) * (-spatialDiv (fun y ↦ ((1 / (2 * (mat (η y)).cw)) *
            deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) (η y) * δη y) •
              gradient (a t) y) x)) =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        sensitivityIntegrand mat (η x) (doDeta t x) (uDDot t x) (xi t x)
          (gradient (fun z ↦ b t z * aDot t z) x) (gradient (a t) x) (ε t x)
          (symmStrain (xi t) x) (εp t x) (q t x) (qDot t x) (gamma t x) (a t x) (aDot t x)
          (b t x) (intDg t x) (dPsiDeta t x) * δη x :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      have hga : ContDiff ℝ 1 (gradient (a t)) :=
        (InnerProductSpace.toDual ℝ _).symm.contDiff.comp ((ha_cd t ht).fderiv_right (by norm_num))
      have hgba : ContDiff ℝ 1 (gradient fun z ↦ b t z * aDot t z) :=
        (InnerProductSpace.toDual ℝ _).symm.contDiff.comp ((hba_cd t ht).fderiv_right (by norm_num))
      have hκga : ContDiff ℝ 1 (fun y ↦ ((1 / (2 * (mat (η y)).cw)) *
          deriv (fun η' ↦ (mat η').toughness * (mat η').lengthScale) (η y) * δη y) •
            gradient (a t) y) := hdκ_cd.smul hga
      have hdiv_i : IntegrableOn (fun x ↦ (b t x * aDot t x) * (-spatialDiv (fun y ↦
          ((1 / (2 * (mat (η y)).cw)) * deriv (fun η' ↦ (mat η').toughness *
            (mat η').lengthScale) (η y) * δη y) • gradient (a t) y) x)) Ω :=
        hint_bdd ((hba_cd t ht).continuous.mul (continuous_spatialDiv hκga).neg)
      have hibp := setIntegral_mul_neg_spatialDiv_eq_inner_gradient
        ((hba_cd t ht).of_le (by norm_num)) hκga (Or.inl ⟨hba_supp t ht, hba_Ω t ht⟩)
      have hg_int : IntegrableOn (fun x ↦ ⟪gradient (fun z ↦ b t z * aDot t z) x,
          ((1 / (2 * (mat (η x)).cw)) * deriv (fun η' ↦ (mat η').toughness *
            (mat η').lengthScale) (η x) * δη x) • gradient (a t) x⟫_ℝ) Ω :=
        hint_bdd (hgba.continuous.inner hκga.continuous)
      rw [integral_add (hexp_i t ht) hdiv_i, hibp, ← integral_add (hexp_i t ht) hg_int]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_smul_right, sensitivityIntegrand_def, sensitivityIntegrand_def,
          inner_zero_left, mul_zero]; ring)
  have hIu : ∫ t in (0 : ℝ)..T, ∫ x in Ω, (⟪doDu t x, δu t x⟫_ℝ +
      (mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ + ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x)
        (symmStrain (xi t) x) (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
        symmStrain (δu t) x⟫_ℝ) = 0 := by
    have ht_eq : ∀ t ∈ uIcc 0 T, ∫ x in Ω, (⟪doDu t x, δu t x⟫_ℝ +
        (mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ + ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x)
          (symmStrain (xi t) x) (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
          symmStrain (δu t) x⟫_ℝ) =
        ∫ x in Ω, (mat (η x)).rho * (⟪δuDDot t x, xi t x⟫_ℝ - ⟪xiDDot t x, δu t x⟫_ℝ) := by
      intro t ht; rw [uIcc_of_le hT] at ht
      have i_do : IntegrableOn (fun x ↦ ⟪doDu t x, δu t x⟫_ℝ) Ω :=
        hint_bdd ((hcdo.comp (mk_t t)).inner (hcu.comp (mk_t t)))
      have i_a1 : IntegrableOn (fun x ↦ (mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ) Ω :=
        hint_bdd (hcρ.mul ((hcu''.comp (mk_t t)).inner (hcξ.comp (mk_t t))))
      have i_a2 : IntegrableOn (fun x ↦ (mat (η x)).rho * ⟪xiDDot t x, δu t x⟫_ℝ) Ω :=
        hint_bdd (hcρ.mul ((hcξ''.comp (mk_t t)).inner (hcu.comp (mk_t t))))
      have hsymm : ∀ x, (adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x)
          (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x)).IsSymm := fun x ↦
        isSymm_adjointDispStress _ (hε_symm t ht x) (hεp_symm t ht x)
          (by rw [symmStrain_def]; exact Matrix.isSymm_infinitesimalStrain _)
          (hmu_symm t ht x) _ _ _ _ _
      have h_sym_eq : ∀ x, ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x)
            (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x), symmStrain (δu t) x⟫_ℝ =
          ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x) (mu t x)
            (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
            Matrix.deformationMatrix (δu t) x⟫_ℝ := fun x ↦ by
        rw [symmStrain_def (δu t) x]
        exact (Elasticity.frobenius_inner_eq_infinitesimalStrain (hsymm x)).symm
      have i_S' : IntegrableOn (fun x ↦ ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x)
          (symmStrain (xi t) x) (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
          Matrix.deformationMatrix (δu t) x⟫_ℝ) Ω :=
        (hdisp_i t ht).congr (Eventually.of_forall fun x ↦ h_sym_eq x)
      have hS_eq : ∫ x in Ω, ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x)
            (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x), symmStrain (δu t) x⟫_ℝ =
          ∫ x in Ω, ⟪adjointDispStress (mat (η x)) (ε t x) (εp t x) (symmStrain (xi t) x) (mu t x)
            (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x),
            Matrix.deformationMatrix (δu t) x⟫_ℝ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ h_sym_eq x)
      have hu_z := hadj_u t ht
      have i_a2do : IntegrableOn (fun x ↦ (mat (η x)).rho * ⟪xiDDot t x, δu t x⟫_ℝ +
          ⟪doDu t x, δu t x⟫_ℝ) Ω := i_a2.add i_do
      have i_doa1 : IntegrableOn (fun x ↦ ⟪doDu t x, δu t x⟫_ℝ +
          (mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ) Ω := i_do.add i_a1
      rw [integral_add i_a2do i_S', integral_add i_a2 i_do] at hu_z
      rw [integral_add i_doa1 (hdisp_i t ht), integral_add i_do i_a1,
        show ∫ x in Ω, (mat (η x)).rho * (⟪δuDDot t x, xi t x⟫_ℝ - ⟪xiDDot t x, δu t x⟫_ℝ) =
          ∫ x in Ω, ((mat (η x)).rho * ⟪δuDDot t x, xi t x⟫_ℝ -
            (mat (η x)).rho * ⟪xiDDot t x, δu t x⟫_ℝ) from
          integral_congr_ae (Eventually.of_forall fun _ ↦ mul_sub _ _ _),
        integral_sub i_a1 i_a2, hS_eq]; linarith
    rw [intervalIntegral.integral_congr ht_eq, intervalIntegral_setIntegral_swap_bdd
      (f := fun t x ↦ (mat (η x)).rho * (⟪δuDDot t x, xi t x⟫_ℝ - ⟪xiDDot t x, δu t x⟫_ℝ)) hΩ
      ((hcρ.comp continuous_snd).mul ((hcu''.inner hcξ).sub (hcξ''.inner hcu)))]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_inner_second_deriv_ibp hT (hu0 x hx) (hu'0 x hx) (hxiT x hx) (hxi'T x hx)
      (hu_d x hx) (hu'_d x hx) (hξ_d x hx) (hξ'_d x hx)
      (hcu.comp (mk_x x)).continuousOn (hcu''.comp (mk_x x)).continuousOn
      (hcξ.comp (mk_x x)).continuousOn (hcξ''.comp (mk_x x)).continuousOn, mul_zero]
  have hIq : ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (adjointPlasticRHS (mat (η x)) (doDq t x) (q t x) (qDot t x) (gamma t x) (a t x)
          (aDot t x) (b t x) * δq t x +
        (gamma t x * (normalizedMisesStress (mat (η x)) (ε t x) (εp t x) -
            hardeningStress (mat (η x)) (q t x) - plasticRateDeriv (mat (η x)) (qDot t x)) -
          gamma t x * qDot t x * plasticRateDeriv2 (mat (η x)) (qDot t x) -
          ⟪mu t x, plasticFlowDir (mat (η x)) (ε t x) (εp t x)⟫_ℝ) * δqDot t x +
        (b t x * aDot t x * degradationDeriv (mat (η x)).residualStiffness (a t x)) *
          ∫ τ in (0 : ℝ)..t, plasticRateDeriv (mat (η x)) (qDot τ x) * δqDot τ x) = 0 := by
    have hc_int_g := continuous_prefix_integral
      (f := fun τ x ↦ plasticRateDeriv (mat (η x)) (qDot τ x) * δqDot τ x) (hcrate.mul hcdq') 0
    have hc_tail := continuous_tail_integral
      (f := fun τ x ↦ b τ x * aDot τ x * degradationDeriv (mat (η x)).residualStiffness (a τ x))
      hcw T
    have hc_Pq0 : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦
        gamma p.1 p.2 * (normalizedMisesStress (mat (η p.2)) (ε p.1 p.2) (εp p.1 p.2) -
          hardeningStress (mat (η p.2)) (q p.1 p.2) -
          plasticRateDeriv (mat (η p.2)) (qDot p.1 p.2)) -
        gamma p.1 p.2 * qDot p.1 p.2 * plasticRateDeriv2 (mat (η p.2)) (qDot p.1 p.2) -
        ⟪mu p.1 p.2, plasticFlowDir (mat (η p.2)) (ε p.1 p.2) (εp p.1 p.2)⟫_ℝ) :=
      (hcPq.sub (hcrate.mul hc_tail)).congr fun p ↦ by
        change (adjointPlasticMomentum (mat (η p.2)) (ε p.1 p.2) (εp p.1 p.2) (mu p.1 p.2)
          (q p.1 p.2) (qDot p.1 p.2) (gamma p.1 p.2) (∫ τ in p.1..T, b τ p.2 * aDot τ p.2 *
            degradationDeriv (mat (η p.2)).residualStiffness (a τ p.2)) -
          plasticRateDeriv (mat (η p.2)) (qDot p.1 p.2) * ∫ τ in p.1..T, b τ p.2 * aDot τ p.2 *
            degradationDeriv (mat (η p.2)).residualStiffness (a τ p.2)) = _
        rw [adjointPlasticMomentum_def]; ring
    rw [intervalIntegral_setIntegral_swap_bdd (f := fun t x ↦
      adjointPlasticRHS (mat (η x)) (doDq t x) (q t x) (qDot t x) (gamma t x) (a t x) (aDot t x)
        (b t x) * δq t x + (gamma t x * (normalizedMisesStress (mat (η x)) (ε t x) (εp t x) -
          hardeningStress (mat (η x)) (q t x) - plasticRateDeriv (mat (η x)) (qDot t x)) -
        gamma t x * qDot t x * plasticRateDeriv2 (mat (η x)) (qDot t x) -
        ⟪mu t x, plasticFlowDir (mat (η x)) (ε t x) (εp t x)⟫_ℝ) * δqDot t x +
      (b t x * aDot t x * degradationDeriv (mat (η x)).residualStiffness (a t x)) *
        ∫ τ in (0 : ℝ)..t, plasticRateDeriv (mat (η x)) (qDot τ x) * δqDot τ x) hΩ
      (((hcRq.mul hcdq).add (hc_Pq0.mul hcdq')).add (hcw.mul hc_int_g))]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      adjoint_plasticHardening_variation_cancel (mat (η x)) hT (hq0 x hx) (hγT x hx) (hμT x hx)
        (hq_d x hx) (hadj_q x hx) (hcw.comp (mk_x x)).continuousOn
        (hcrate.comp (mk_x x)).continuousOn (hcPq.comp (mk_x x)).continuousOn
        (hcRq.comp (mk_x x)).continuousOn (hcdq.comp (mk_x x)).continuousOn
        (hcdq'.comp (mk_x x)).continuousOn
  have hIep : ∫ t in (0 : ℝ)..T, ∫ x in Ω, (⟪mu t x, δεpDot t x⟫_ℝ +
      ⟪adjointPlasticStrainRHS (mat (η x)) (doDεp t x) (ε t x) (εp t x) (symmStrain (xi t) x)
        (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x), δεp t x⟫_ℝ) = 0 := by
    let Rep : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ := fun t x ↦
      adjointPlasticStrainRHS (mat (η x)) (doDεp t x) (ε t x) (εp t x) (symmStrain (xi t) x)
        (mu t x) (qDot t x) (gamma t x) (a t x) (aDot t x) (b t x)
    rw [intervalIntegral_setIntegral_swap_bdd (f := fun t x ↦
        ⟪mu t x, δεpDot t x⟫_ℝ + ⟪Rep t x, δεp t x⟫_ℝ) hΩ
      ((hcmu.inner hcdep').add (hcRep.inner hcdep))]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hcont : ContinuousOn (fun t ↦ ⟪mu t x, δεpDot t x⟫_ℝ + ⟪Rep t x, δεp t x⟫_ℝ)
        (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact ((hcmu.comp (mk_x x)).continuousOn.inner (hcdep'.comp (mk_x x)).continuousOn).add
        ((hcRep.comp (mk_x x)).continuousOn.inner (hcdep.comp (mk_x x)).continuousOn)
    have hderiv : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ ⟪mu s x, δεp s x⟫_ℝ)
        (⟪mu t x, δεpDot t x⟫_ℝ + ⟪Rep t x, δεp t x⟫_ℝ) t := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      exact (hasDerivAt_matrix_inner (hadj_εp x hx t ht) (hεp_d x hx t ht)).congr_deriv
        (add_comm _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      hμT x hx, hεp0 x hx, inner_zero_left, inner_zero_right, sub_self]
  have hIa : ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (adjointDamageRHS (mat (η x)) (doDa t x) (ε t x) (εp t x) (symmStrain (xi t) x) (q t x)
          (a t x) (aDot t x) (b t x) (intG t x) 0 * δa t x +
        (-(b t x * aDot t x) * spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
          gradient (δa t) y) x) +
        adjointDamageMomentum
          (damageResidualDa (mat (η x)) (ε t x) (εp t x) (q t x) (a t x) (intG t x)
            (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (a t) y) x)
            (psiDeriv t x)) (b t x) (aDot t x) (psiDeriv2 t x) * δaDot t x) = 0 := by
    let Ra0 : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
      adjointDamageRHS (mat (η x)) (doDa t x) (ε t x) (εp t x) (symmStrain (xi t) x) (q t x)
        (a t x) (aDot t x) (b t x) (intG t x) 0
    let Pa : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
      adjointDamageMomentum (damageResidualDa (mat (η x)) (ε t x) (εp t x) (q t x) (a t x)
        (intG t x) (spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (a t) y) x)
        (psiDeriv t x)) (b t x) (aDot t x) (psiDeriv2 t x)
    let divB : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦
      spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (fun z ↦ b t z * aDot t z) y) x
    have hcRa_diff : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ Ra0 p.1 p.2 - divB p.1 p.2) :=
      hcRa.congr fun p ↦ by simp only [Ra0, divB, adjointDamageRHS_def]; ring
    have ht_eq : ∀ t ∈ uIcc 0 T, ∫ x in Ω, (Ra0 t x * δa t x +
        (-(b t x * aDot t x) * spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) •
          gradient (δa t) y) x) + Pa t x * δaDot t x) =
        ∫ x in Ω, ((Ra0 t x - divB t x) * δa t x + Pa t x * δaDot t x) := by
      intro t ht; rw [uIcc_of_le hT] at ht
      have hgδa : ContDiff ℝ 1 (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (δa t) y) :=
        hκ_cd.smul ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
          ((hδa_cd t ht).fderiv_right (by norm_num)))
      have hgba : ContDiff ℝ 1 (fun y ↦ fractureGradCoeff (mat (η y)) •
          gradient (fun z ↦ b t z * aDot t z) y) :=
        hκ_cd.smul ((InnerProductSpace.toDual ℝ _).symm.contDiff.comp
          ((hba_cd t ht).fderiv_right (by norm_num)))
      have i_0 : IntegrableOn (fun x ↦ Ra0 t x * δa t x) Ω :=
        hint_bdd ((hcRa0.comp (mk_t t)).mul (hcda.comp (mk_t t)))
      have i_d1 : IntegrableOn (fun x ↦ -(b t x * aDot t x) *
          spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (δa t) y) x) Ω :=
        hint_bdd ((hba_cd t ht).continuous.neg.mul (continuous_spatialDiv hgδa))
      have i_d2 : IntegrableOn (fun x ↦ (-divB t x) * δa t x) Ω :=
        hint_bdd ((continuous_spatialDiv hgba).neg.mul (hcda.comp (mk_t t)))
      have i_p : IntegrableOn (fun x ↦ Pa t x * δaDot t x) Ω :=
        hint_bdd ((hcPa.comp (mk_t t)).mul (hcda'.comp (mk_t t)))
      have i_0d1 : IntegrableOn (fun x ↦ Ra0 t x * δa t x + (-(b t x * aDot t x) *
          spatialDiv (fun y ↦ fractureGradCoeff (mat (η y)) • gradient (δa t) y) x)) Ω :=
        i_0.add i_d1
      have i_0d2 : IntegrableOn (fun x ↦ Ra0 t x * δa t x + (-divB t x) * δa t x) Ω :=
        i_0.add i_d2
      have hgreen := setIntegral_selfAdjoint_div_grad (hba_cd t ht) (hδa_cd t ht) hκ_cd
        (hba_supp t ht) (hba_Ω t ht)
      rw [integral_add i_0d1 i_p, integral_add i_0 i_d1, hgreen]
      rw [show ∫ x in Ω, ((Ra0 t x - divB t x) * δa t x + Pa t x * δaDot t x) =
          (∫ x in Ω, Ra0 t x * δa t x) + (∫ x in Ω, (-divB t x) * δa t x) +
            ∫ x in Ω, Pa t x * δaDot t x from by
        rw [← integral_add i_0 i_d2, ← integral_add i_0d2 i_p]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
    rw [intervalIntegral.integral_congr ht_eq, intervalIntegral_setIntegral_swap_bdd
      (f := fun t x ↦ (Ra0 t x - divB t x) * δa t x + Pa t x * δaDot t x) hΩ
      ((hcRa_diff.mul hcda).add (hcPa.mul hcda'))]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hRa_eq : ∀ t, adjointDamageRHS (mat (η x)) (doDa t x) (ε t x) (εp t x)
        (symmStrain (xi t) x) (q t x) (a t x) (aDot t x) (b t x) (intG t x) (divB t x) =
        Ra0 t x - divB t x := fun _ ↦ by simp only [Ra0, divB, adjointDamageRHS_def]; ring
    have hPaT : Pa T x = 0 := by simp [Pa, adjointDamageMomentum_def, hbT x hx]
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real,
      RCLike.re_to_real, mul_comm] using integral_inner_deriv_cancel hT (ha0 x hx) hPaT
      (fun t ht ↦ (hadj_a x hx t ht).congr_deriv (hRa_eq t)) (ha_d x hx)
      (hcPa.comp (mk_x x)).continuousOn (hcRa_diff.comp (mk_x x)).continuousOn
      (hcda.comp (mk_x x)).continuousOn (hcda'.comp (mk_x x)).continuousOn
  rw [hI0, hIu, hIq, hIep, hIa]; simp

end ContinuousAdjointAndSensitivities

end Papers.arxiv_2207_09678
