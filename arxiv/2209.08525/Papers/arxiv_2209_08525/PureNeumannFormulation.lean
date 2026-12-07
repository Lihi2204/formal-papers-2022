module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08525.SemidiscreteMatrix

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Pure-Neumann Continuous and Semidiscrete Mixed `hp`-FEM Formulations (Section 3)

This module formalizes under standard Lean axioms the pure-Neumann boundary-condition
specialization used in Section 3 ("Numerical experiments", `q(t, 0) = \tilde{q}_0(t)` and
`q(t, \ell) = \tilde{q}_\ell(t)`) of Balázs Tóth, Zsombor Molnár, and Róbert Kovács,
*Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
thermodynamics* (`arXiv:2209.08525v2`).

## Main declarations

* Continuous pure-Neumann variational formulations: `HasLeftNeumannFluxBC`,
  `homogBothDirichletSubmodule`, `mcvNeumannVarEq1`, `gkNeumannVarEq1`,
  `strong_implies_mcv_neumann_variational`, `mcv_neumann_variational_iff_strong`,
  `strong_implies_gk_neumann_variational`, `gk_neumann_variational_iff_strong`.
* Pure-Neumann discrete spaces & DOF counts: `HpHomogBothDOF`, `homogBothToConforming`,
  `extendHomogBothCoeff`, `gkBoundaryLiftCoeff`, `card_hpHomogBothDOF`,
  `card_hpHomogBothDOF_uniform`, `section3_neumann_dof_counts`.
* Pure-Neumann Sobolev lifts, bases, and spatial matrices: `hpHomogBothToSobolevH1`,
  `gkBoundaryLiftSobolevH1`, `phiNeumannBasis`, `psiGKHomogBasis`,
  `specificHeatNeumannMatrix`, `negSpecificHeatNeumannMatrix`, `mcvNeumannCouplingMatrix`,
  `gkNeumannRelaxationMatrix`, `gkNeumannConductivityMatrix`, `gkNeumannCouplingMatrix`,
  symmetry & positive definiteness (`posDef_specificHeatNeumannMatrix`,
  `posDef_gkNeumannRelaxationMatrix`, `posDef_gkNeumannConductivityMatrix`), and constant-mode
  kernel characterization `mcvNeumannCouplingMatrix_mulVec_eq_zero_iff`.

## Source correspondence

* Section 3 (pure-Neumann BCs `q(t, 0) = \tilde{q}_0(t)`, `q(t, \ell) = \tilde{q}_\ell(t)`):
  `HasLeftNeumannFluxBC`, `mcvNeumannVarEq1`, `gkNeumannVarEq1`,
  `mcv_neumann_variational_iff_strong`, `gk_neumann_variational_iff_strong`.
* Section 2.2 & Section 3 (pure-Neumann `hp`-FEM spaces, DOFs, consistent matrices):
  `HpHomogBothDOF`, `section3_neumann_dof_counts`, `specificHeatNeumannMatrix` ..
  `gkNeumannCouplingMatrix`, `mcvNeumannCouplingMatrix_mulVec_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix

/-! ### Part 1: Continuous Pure-Neumann Variational Formulations -/

section ContinuousPureNeumann

/-- Left-boundary Neumann heat-flux condition `q(t, 0) = \tilde{q}_0(t)` at `x = 0`. -/
def HasLeftNeumannFluxBC (q : ℝ → ℝ → ℝ) (q₀_tilde : ℝ → ℝ) (t : ℝ) : Prop :=
  q t 0 = q₀_tilde t

/-- Definitional unfolding lemma for `HasLeftNeumannFluxBC`. -/
theorem hasLeftNeumannFluxBC_def (q : ℝ → ℝ → ℝ) (q₀_tilde : ℝ → ℝ) (t : ℝ) :
    HasLeftNeumannFluxBC q q₀_tilde t ↔ q t 0 = q₀_tilde t := Iff.rfl

/-- Characterization of `HasLeftNeumannFluxBC`. -/
@[simp, grind =]
theorem hasLeftNeumannFluxBC_iff (q : ℝ → ℝ → ℝ) (q₀_tilde : ℝ → ℝ) (t : ℝ) :
    HasLeftNeumannFluxBC q q₀_tilde t ↔ q t 0 = q₀_tilde t := Iff.rfl

/-- Subspace of `H^1(0, \ell)` satisfying homogeneous endpoint traces `u(0) = 0` and
`u(\ell) = 0`. -/
def homogBothDirichletSubmodule {ℓ : ℝ} (hℓ : 0 < ℓ) : Submodule ℝ (SobolevH1 ℓ) :=
  LinearMap.ker (leftTraceL hℓ).toLinearMap ⊓ LinearMap.ker (rightTraceL hℓ).toLinearMap

/-- Membership in `homogBothDirichletSubmodule` is equivalent to `u(0) = 0 ∧ u(\ell) = 0`. -/
@[grind =]
theorem mem_homogBothDirichletSubmodule_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    u ∈ homogBothDirichletSubmodule hℓ ↔ leftTraceL hℓ u = 0 ∧ rightTraceL hℓ u = 0 := by
  simp [homogBothDirichletSubmodule]

/-- `W^{1,2}_0(0, \ell)` is contained in `homogBothDirichletSubmodule`. -/
theorem w1p0Submodule_le_homogBothDirichletSubmodule {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (TauCeti.w1p0Submodule MeasureTheory.volume (omegaOpen ℓ) 2).toSubmodule ≤
      homogBothDirichletSubmodule hℓ := fun u hu ↦
  (mem_homogBothDirichletSubmodule_iff hℓ u).mpr (trace_eq_zero_of_mem_w1p0Submodule hℓ hu)

/-- Pure-Neumann first MCV mixed variational equation tested against arbitrary `u \in H^1(0, \ell)`:
`-\int_\Omega \rho c_V \dot{T} u + \int_\Omega q u' = q_\ell u(\ell) - q_0 u(0)`. -/
def mcvNeumannVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ)
    (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) : Prop :=
  -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
    (∫ x in Set.Ioo 0 ℓ, q x * TauCeti.W1p.gradient u x) =
      q_ell * rightTraceL hℓ u - q_zero * leftTraceL hℓ u

/-- Definitional unfolding lemma for `mcvNeumannVarEq1`. -/
theorem mcvNeumannVarEq1_def (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ)
    (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) :
    mcvNeumannVarEq1 ρ cV hℓ T_dot q q_zero q_ell u ↔
      -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ, q x * TauCeti.W1p.gradient u x) =
          q_ell * rightTraceL hℓ u - q_zero * leftTraceL hℓ u := Iff.rfl

/-- Characterization of `mcvNeumannVarEq1` in terms of `omegaL2Inner`. -/
theorem mcvNeumannVarEq1_eq_omegaL2Inner (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ)
    (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) :
    mcvNeumannVarEq1 ρ cV hℓ T_dot q q_zero q_ell u ↔
      -(ρ * cV) * omegaL2Inner T_dot (TauCeti.W1p.value u) +
        omegaL2Inner q (TauCeti.W1p.gradient u) =
          q_ell * rightTraceL hℓ u - q_zero * leftTraceL hℓ u := by
  rw [mcvNeumannVarEq1_def, omegaL2Inner_def, omegaL2Inner_def]
  have h1 : ∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x =
      (ρ * cV) * ∫ x in Set.Ioo 0 ℓ, T_dot x * TauCeti.W1p.value u x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1, neg_mul]

/-- Pure-Neumann first GK mixed variational equation tested against arbitrary `u \in H^1(0, \ell)`.
-/
def gkNeumannVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ) (q : SobolevH1 ℓ)
    (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) : Prop :=
  -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
    (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.gradient u x) =
      q_ell * rightTraceL hℓ u - q_zero * leftTraceL hℓ u

/-- Definitional unfolding lemma for `gkNeumannVarEq1`. -/
theorem gkNeumannVarEq1_def (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ)
    (q : SobolevH1 ℓ) (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) :
    gkNeumannVarEq1 ρ cV hℓ T_dot q q_zero q_ell u ↔
      -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.gradient u x) =
          q_ell * rightTraceL hℓ u - q_zero * leftTraceL hℓ u := Iff.rfl

/-- `gkNeumannVarEq1` agrees with `mcvNeumannVarEq1` applied to `TauCeti.W1p.value q`. -/
theorem gkNeumannVarEq1_iff_mcvNeumannVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (T_dot : LebesgueL2 ℓ) (q : SobolevH1 ℓ) (q_zero q_ell : ℝ) (u : SobolevH1 ℓ) :
    gkNeumannVarEq1 ρ cV hℓ T_dot q q_zero q_ell u ↔
      mcvNeumannVarEq1 ρ cV hℓ T_dot (TauCeti.W1p.value q) q_zero q_ell u := Iff.rfl

private lemma integrableOn_mul_of_L2' {ℓ : ℝ} (f g : LebesgueL2 ℓ) :
    IntegrableOn (fun x ↦ f x * g x) (Set.Ioo 0 ℓ) := by
  simpa [IntegrableOn, mul_comm, RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f g

private lemma integrableOn_const_mul_L2' {ℓ : ℝ} (c : ℝ) (f g : LebesgueL2 ℓ) :
    IntegrableOn (fun x ↦ c * f x * g x) (Set.Ioo 0 ℓ) := by
  simpa only [IntegrableOn, mul_assoc] using (integrableOn_mul_of_L2' f g).const_mul c

private lemma value_contDiffOn_eq_continuousOnToLebesgueL2' {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    TauCeti.W1p.value (contDiffOnToSobolevH1 hℓ f hf) =
      continuousOnToLebesgueL2 hℓ f hf.continuousOn :=
  Lp.ext <| (value_contDiffOnToSobolevH1_ae hℓ f hf).trans
    (continuousOnToLebesgueL2_ae hℓ f hf.continuousOn).symm

private lemma integral_mul_gradient_of_sobolev' {ℓ : ℝ} (hℓ : 0 < ℓ) (w u : SobolevH1 ℓ) :
    ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value w x * TauCeti.W1p.gradient u x =
      rightTraceL hℓ w * rightTraceL hℓ u - leftTraceL hℓ w * leftTraceL hℓ u -
        ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient w x * TauCeti.W1p.value u x := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hℓ w u
  have hL : ∫ x in (0 : ℝ)..ℓ, TauCeti.W1p.intervalRepresentativeL hℓ w
        (projIcc 0 ℓ hℓ.le x) * TauCeti.W1p.gradient u x =
      ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value w x * TauCeti.W1p.gradient u x := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hℓ w] with x hx; rw [hx]
  have hR : ∫ x in (0 : ℝ)..ℓ, TauCeti.W1p.gradient w x *
        TauCeti.W1p.intervalRepresentativeL hℓ u (projIcc 0 ℓ hℓ.le x) =
      ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient w x * TauCeti.W1p.value u x := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hℓ u] with x hx; rw [hx]
  rw [hL, hR] at hibp
  simpa only [leftTraceL_def, rightTraceL_def] using hibp

private lemma mcvNeumannVarEq1_residual_identity {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ}
    {t : ℝ} (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (u : SobolevH1 ℓ) :
    ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x =
      q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
        (-(∫ x in Set.Ioo 0 ℓ,
            ρ * cV * continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont x *
              TauCeti.W1p.value u x) +
          (∫ x in Set.Ioo 0 ℓ,
            continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn x *
              TauCeti.W1p.gradient u x)) := by
  let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
  let q_H1 : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (q t) hq_cd
  have hibp := integral_mul_gradient_of_sobolev' hℓ q_H1 u
  rw [value_contDiffOn_eq_continuousOnToLebesgueL2', leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hibp
  have hi1 := integrableOn_const_mul_L2' (ρ * cV) T_dot_L2 (TauCeti.W1p.value u)
  have hi2 := integrableOn_mul_of_L2' (TauCeti.W1p.gradient q_H1) (TauCeti.W1p.value u)
  have hae : (fun x ↦
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
      fun x ↦ ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x +
        TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.value u x := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ _ hT_dt_cont,
      gradient_contDiffOnToSobolevH1_ae hℓ (q t) hq_cd] with x hTd hqg
    rw [hTd, hqg]; ring
  rw [integral_congr_ae hae, integral_add hi1 hi2]
  change (∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
      (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.value u x) =
    q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
      (-(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ,
          continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn x * TauCeti.W1p.gradient u x))
  linarith

private lemma strong_implies_mcvNeumannVarEq1 {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ}
    {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hLNeu : HasLeftNeumannFluxBC q q₀_tilde t)
    (hRNeu : HasNeumannFluxBC ℓ q q_ell_tilde t) :
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    ∀ u : SobolevH1 ℓ, mcvNeumannVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q₀_tilde t) (q_ell_tilde t) u := by
  intro T_dot_L2 q_L2 u
  rw [mcvNeumannVarEq1_def]
  have hres := mcvNeumannVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u
  have hzero : ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x = 0 := by
    have hae : (fun x ↦
        (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨_, _, hbal⟩ := (isEnergyBalanceOn_iff ρ cV ℓ T q t).mp heb x hx
      simp [hbal]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [hzero, (hasLeftNeumannFluxBC_iff q q₀_tilde t).mp hLNeu,
    (hasNeumannFluxBC_iff ℓ q q_ell_tilde t).mp hRNeu] at hres
  linarith

private lemma energyBalance_and_both_neumann_of_mcvNeumannVarEq1
    {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hvar1 : ∀ u : SobolevH1 ℓ,
      mcvNeumannVarEq1 ρ cV hℓ
        (continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont)
        (continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn)
        (q₀_tilde t) (q_ell_tilde t) u) :
    IsEnergyBalanceOn ρ cV ℓ T q t ∧
      HasLeftNeumannFluxBC q q₀_tilde t ∧ HasNeumannFluxBC ℓ q q_ell_tilde t := by
  let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
  let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
  let r₁ : ℝ → ℝ := fun x ↦ ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x
  have hr₁_cont : ContinuousOn r₁ (Set.Ioo 0 ℓ) :=
    (continuousOn_const.mul (hT_dt_cont.mono Ioo_subset_Icc_self)).add
      ((hq_cd.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  have heb : IsEnergyBalanceOn ρ cV ℓ T q t := by
    have hzero_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo 0 ℓ → r₁ x = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hr₁_cont.locallyIntegrableOn measurableSet_Ioo) fun g hg hgc hgs ↦ ?_
      let φ : 𝓓(omegaOpen ℓ, ℝ) := ⟨g, hg, hgc, hgs⟩
      let u : SobolevH1 ℓ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume (omegaOpen ℓ) 2 φ
      have htr := trace_eq_zero_of_mem_w1p0Submodule hℓ
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
      have hmcv := (mcvNeumannVarEq1_def ρ cV hℓ T_dot_L2 q_L2
        (q₀_tilde t) (q_ell_tilde t) u).mp (hvar1 u)
      have hres := mcvNeumannVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u
      have hres0 : ∫ x in Set.Ioo 0 ℓ,
          (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x = 0 := by
        calc ∫ x in Set.Ioo 0 ℓ,
              (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x
            = q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
                (-(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
                  (∫ x in Set.Ioo 0 ℓ, q_L2 x * TauCeti.W1p.gradient u x)) := hres
          _ = 0 := by rw [htr.1, htr.2, hmcv, htr.1, htr.2]; ring
      have htrunc : ∫ x, g x • r₁ x = ∫ x in Set.Ioo 0 ℓ, g x • r₁ x := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgs hmem), zero_smul]
      have hae_u : (fun x ↦ g x • r₁ x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
          fun x ↦ r₁ x * TauCeti.W1p.value u x := by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
            (Omega := omegaOpen ℓ) (p := 2) φ] with x huval
        have hφx : (φ : ℝ → ℝ) x = g x := rfl
        rw [huval, hφx]; exact mul_comm (g x) (r₁ x)
      rw [htrunc, integral_congr_ae hae_u, hres0]
    have heq_on := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hzero_ae)
      isOpen_Ioo hr₁_cont continuousOn_const
    rw [isEnergyBalanceOn_iff]
    intro x hx
    exact ⟨hT_dt_diff x hx, (hq_cd.differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2), heq_on hx⟩
  have hzero_int (u : SobolevH1 ℓ) : ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x = 0 := by
    have hae : (fun x ↦
        (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨_, _, hbal⟩ := (isEnergyBalanceOn_iff ρ cV ℓ T q t).mp heb x hx
      simp [hbal]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  let u_R : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (fun x : ℝ ↦ x) contDiff_id.contDiffOn
  have hvar_R := (mcvNeumannVarEq1_def ρ cV hℓ T_dot_L2 q_L2
    (q₀_tilde t) (q_ell_tilde t) u_R).mp (hvar1 u_R)
  have hres_R := mcvNeumannVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u_R
  rw [hzero_int u_R, hvar_R, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hres_R
  have hR : q t ℓ = q_ell_tilde t :=
    mul_right_cancel₀ hℓ.ne' (by linarith : q t ℓ * ℓ = q_ell_tilde t * ℓ)
  let u_L : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (fun x : ℝ ↦ ℓ - x)
    (contDiff_const.sub contDiff_id).contDiffOn
  have hvar_L := (mcvNeumannVarEq1_def ρ cV hℓ T_dot_L2 q_L2
    (q₀_tilde t) (q_ell_tilde t) u_L).mp (hvar1 u_L)
  have hres_L := mcvNeumannVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u_L
  rw [hzero_int u_L, hvar_L, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hres_L
  have hL : q t 0 = q₀_tilde t :=
    mul_right_cancel₀ hℓ.ne' (by linarith : q t 0 * ℓ = q₀_tilde t * ℓ)
  exact ⟨heb, (hasLeftNeumannFluxBC_iff q q₀_tilde t).mpr hL,
    (hasNeumannFluxBC_iff ℓ q q_ell_tilde t).mpr hR⟩

/-- Strong-to-weak theorem for the pure-Neumann MCV two-field variational formulation. -/
theorem strong_implies_mcv_neumann_variational
    {ρ cV τ lam ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hmcv : IsMCVConstitutiveOn τ lam ℓ T q t)
    (hLNeu : HasLeftNeumannFluxBC q q₀_tilde t)
    (hRNeu : HasNeumannFluxBC ℓ q q_ell_tilde t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    (∀ u : SobolevH1 ℓ,
      mcvNeumannVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q₀_tilde t) (q_ell_tilde t) u) ∧
    (∀ v : LebesgueL2 ℓ, mcvVarEq2 τ lam q_dot_L2 q_L2 T_H1 v) := by
  intro T_H1 q_L2 T_dot_L2 q_dot_L2
  refine ⟨strong_implies_mcvNeumannVarEq1 hℓ hq_cd hT_dt_cont heb hLNeu hRNeu,
    (strong_implies_mcv_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont heb hmcv
      (q_tilde := q_ell_tilde) hRNeu).2⟩

/-- Weak-to-strong equivalence for the pure-Neumann MCV two-field variational formulation. -/
theorem mcv_neumann_variational_iff_strong
    {ρ cV τ lam ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hq_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ((∀ u : SobolevH1 ℓ,
        mcvNeumannVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q₀_tilde t) (q_ell_tilde t) u) ∧
     (∀ v : LebesgueL2 ℓ, mcvVarEq2 τ lam q_dot_L2 q_L2 T_H1 v)) ↔
      (IsEnergyBalanceOn ρ cV ℓ T q t ∧
       IsMCVConstitutiveOn τ lam ℓ T q t ∧
       HasLeftNeumannFluxBC q q₀_tilde t ∧
       HasNeumannFluxBC ℓ q q_ell_tilde t) := by
  intro T_H1 q_L2 T_dot_L2 q_dot_L2
  refine ⟨fun ⟨hvar1, hvar2⟩ ↦ ?_, fun ⟨heb, hmcv, hLNeu, hRNeu⟩ ↦
    strong_implies_mcv_neumann_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont heb hmcv
      hLNeu hRNeu⟩
  obtain ⟨heb, hLNeu, hRNeu⟩ :=
    energyBalance_and_both_neumann_of_mcvNeumannVarEq1 hℓ hq_cd hT_dt_cont hT_dt_diff hvar1
  refine ⟨heb, ?_, hLNeu, hRNeu⟩
  have hequiv := (mcv_variational_iff_strong hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont hT_dt_diff
    hq_dt_diff (q_tilde := q_ell_tilde)).mp
    ⟨fun u hu ↦ by
      rw [mem_homogLeftDirichletSubmodule_iff] at hu
      have hu1 := (mcvNeumannVarEq1_def ρ cV hℓ T_dot_L2 q_L2 (q₀_tilde t) (q_ell_tilde t) u).mp
        (hvar1 u)
      rw [hu, mul_zero, sub_zero] at hu1
      exact (mcvVarEq1_def ρ cV hℓ T_dot_L2 q_L2 (q_ell_tilde t) u).mpr hu1, hvar2⟩
  exact hequiv.2.1

/-- Strong-to-weak theorem for the pure-Neumann GK two-field variational formulation:
`T` is tested against `u \in H^1(0, \ell)` and `q` has essential endpoint traces
`q(t, 0) = \tilde{q}_0(t)`, `q(t, \ell) = \tilde{q}_\ell(t)` with test functions
`v \in H^1_0(0, \ell)` (so boundary flux-gradient terms vanish identically). -/
theorem strong_implies_gk_neumann_variational
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hgk : IsGKConstitutiveOn τ lam κ ℓ T q t)
    (hLNeu : HasLeftNeumannFluxBC q q₀_tilde t)
    (hRNeu : HasNeumannFluxBC ℓ q q_ell_tilde t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    (∀ u : SobolevH1 ℓ,
      gkNeumannVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q₀_tilde t) (q_ell_tilde t) u) ∧
    (∀ v ∈ homogBothDirichletSubmodule hℓ,
      gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1 0 0 v) ∧
    leftTraceL hℓ q_H1 = q₀_tilde t ∧
    rightTraceL hℓ q_H1 = q_ell_tilde t := by
  intro T_H1 q_H1 T_dot_L2 q_dot_L2
  have h1 : ∀ u : SobolevH1 ℓ,
      gkNeumannVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q₀_tilde t) (q_ell_tilde t) u := fun u ↦ by
    rw [gkNeumannVarEq1_iff_mcvNeumannVarEq1, value_contDiffOn_eq_continuousOnToLebesgueL2']
    exact strong_implies_mcvNeumannVarEq1 hℓ (hq_cd.of_le (by norm_num)) hT_dt_cont
      heb hLNeu hRNeu u
  have h2_full := (strong_implies_gk_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont
    heb hgk hRNeu).2
  have h2 : ∀ v ∈ homogBothDirichletSubmodule hℓ,
      gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1 0 0 v := fun v hv ↦ by
    rw [mem_homogBothDirichletSubmodule_iff] at hv
    have hv_full := h2_full v
    rw [gkVarEq2_homog_rhs hℓ q_dot_L2 T_H1 q_H1 (Or.inl hv)] at hv_full
    exact (gkVarEq2_homog_rhs hℓ q_dot_L2 T_H1 q_H1 (Or.inl hv)).mpr hv_full
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [leftTraceL_contDiffOnToSobolevH1]; exact (hasLeftNeumannFluxBC_iff q q₀_tilde t).mp hLNeu
  · rw [rightTraceL_contDiffOnToSobolevH1]; exact (hasNeumannFluxBC_iff ℓ q q_ell_tilde t).mp hRNeu

private lemma gkVarEq2_residual_identity'
    {τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (v : SobolevH1 ℓ) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ∫ x in Set.Ioo 0 ℓ,
      (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
        κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x =
      ((∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x)) -
      κ ^ 2 * (derivWithin (q t) (Set.Icc 0 ℓ) ℓ * rightTraceL hℓ v -
        derivWithin (q t) (Set.Icc 0 ℓ) 0 * leftTraceL hℓ v) := by
  intro T_H1 q_H1 q_dot_L2
  have hq1_cd : ContDiffOn ℝ 1 (derivWithin (q t) (Set.Icc 0 ℓ)) (Set.Icc 0 ℓ) :=
    hq_cd.derivWithin (uniqueDiffOn_Icc hℓ) (by norm_num)
  let q'_H1 : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (derivWithin (q t) (Set.Icc 0 ℓ)) hq1_cd
  have hq'_val : TauCeti.W1p.value q'_H1 = TauCeti.W1p.gradient q_H1 := by
    apply Lp.ext
    filter_upwards [value_contDiffOnToSobolevH1_ae hℓ _ hq1_cd,
      continuousOnToLebesgueL2_ae hℓ (derivWithin (q t) (Set.Icc 0 ℓ))
        ((hq_cd.of_le (by norm_num)).continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl)]
      with x h1 h2
    rw [gradient_contDiffOnToSobolevH1]; exact h1.trans h2.symm
  have hibp := integral_mul_gradient_of_sobolev' hℓ q'_H1 v
  rw [hq'_val, leftTraceL_contDiffOnToSobolevH1, rightTraceL_contDiffOnToSobolevH1] at hibp
  have hlhs : ∫ x in Set.Ioo 0 ℓ,
      κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x =
      κ ^ 2 * ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x := by
    rw [← MeasureTheory.integral_const_mul]; simp only [mul_assoc]
  have hrhs : ∫ x in Set.Ioo 0 ℓ,
      κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x =
      κ ^ 2 * ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x := by
    rw [← MeasureTheory.integral_const_mul]; simp only [mul_assoc]
  have hae_q'' : TauCeti.W1p.gradient q'_H1 =ᵐ[
      MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] deriv (deriv (q t)) := by
    filter_upwards [gradient_contDiffOnToSobolevH1_ae hℓ _ hq1_cd,
      ae_restrict_mem measurableSet_Ioo] with x hgx hx
    rw [hgx]
    have hev : derivWithin (q t) (Set.Icc 0 ℓ) =ᶠ[nhds x] deriv (q t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    exact hev.deriv_eq
  have hae : (fun x ↦
      (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
        κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
      fun x ↦ τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x -
        κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ _ hq_dt_cont,
      value_contDiffOnToSobolevH1_ae hℓ (q t) (hq_cd.of_le (by norm_num)),
      gradient_contDiffOnToSobolevH1_ae hℓ (T t) hT_cd, hae_q''] with x hqd hq hTd hqdd
    rw [hqd, hq, hTd, hqdd]; ring
  have hi1 := integrableOn_const_mul_L2' τ q_dot_L2 (TauCeti.W1p.value v)
  have hi2 := integrableOn_mul_of_L2' (TauCeti.W1p.value q_H1) (TauCeti.W1p.value v)
  have hi3 := integrableOn_const_mul_L2' lam (TauCeti.W1p.gradient T_H1) (TauCeti.W1p.value v)
  have hi4 := integrableOn_const_mul_L2' (κ ^ 2) (TauCeti.W1p.gradient q'_H1) (TauCeti.W1p.value v)
  have h12 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
      (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) :=
    (MeasureTheory.integral_add hi1 hi2).symm
  have h123 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
      (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) := by
    simpa only [Pi.add_apply] using (MeasureTheory.integral_add (hi1.add hi2) hi3).symm
  have h1234 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) -
      (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x -
        κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x) := by
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (MeasureTheory.integral_sub ((hi1.add hi2).add hi3) hi4).symm
  have hhibp := congrArg (κ ^ 2 * ·) hibp
  rw [integral_congr_ae hae]
  linarith

/-- Weak-to-strong equivalence for the pure-Neumann GK two-field variational formulation. -/
theorem gk_neumann_variational_iff_strong
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q₀_tilde q_ell_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hq_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ((∀ u : SobolevH1 ℓ,
        gkNeumannVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q₀_tilde t) (q_ell_tilde t) u) ∧
     (∀ v ∈ homogBothDirichletSubmodule hℓ,
        gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1 0 0 v)) ↔
      (IsEnergyBalanceOn ρ cV ℓ T q t ∧
       IsGKConstitutiveOn τ lam κ ℓ T q t ∧
       HasLeftNeumannFluxBC q q₀_tilde t ∧
       HasNeumannFluxBC ℓ q q_ell_tilde t) := by
  intro T_H1 q_H1 T_dot_L2 q_dot_L2
  refine ⟨fun ⟨hvar1, hvar2⟩ ↦ ?_, fun ⟨heb, hgk, hLNeu, hRNeu⟩ ↦ ?_⟩
  · have hq1_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ) := hq_cd.of_le (by norm_num)
    have hvar1' : ∀ u : SobolevH1 ℓ,
        mcvNeumannVarEq1 ρ cV hℓ T_dot_L2 (continuousOnToLebesgueL2 hℓ (q t) hq1_cd.continuousOn)
          (q₀_tilde t) (q_ell_tilde t) u := fun u ↦ by
      have hu := hvar1 u
      rwa [gkNeumannVarEq1_iff_mcvNeumannVarEq1,
        value_contDiffOn_eq_continuousOnToLebesgueL2'] at hu
    obtain ⟨heb, hLNeu, hRNeu⟩ := energyBalance_and_both_neumann_of_mcvNeumannVarEq1 hℓ hq1_cd
      hT_dt_cont hT_dt_diff hvar1'
    refine ⟨heb, ?_, hLNeu, hRNeu⟩
    have hq'_cd_ioo : ContDiffOn ℝ 1 (deriv (q t)) (Set.Ioo 0 ℓ) :=
      (hq_cd.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hq''_cont : ContinuousOn (deriv (deriv (q t))) (Set.Ioo 0 ℓ) :=
      hq'_cd_ioo.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    let r₂ : ℝ → ℝ := fun x ↦
      τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x - κ ^ 2 * deriv (deriv (q t)) x
    have hr₂_cont : ContinuousOn r₂ (Set.Ioo 0 ℓ) :=
      (((continuousOn_const.mul (hq_dt_cont.mono Ioo_subset_Icc_self)).add
        (hq_cd.continuousOn.mono Ioo_subset_Icc_self)).add
        (continuousOn_const.mul ((hT_cd.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen
          isOpen_Ioo le_rfl))).sub (continuousOn_const.mul hq''_cont)
    have hzero_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo 0 ℓ → r₂ x = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hr₂_cont.locallyIntegrableOn measurableSet_Ioo) fun g hg hgc hgs ↦ ?_
      let φ : 𝓓(omegaOpen ℓ, ℝ) := ⟨g, hg, hgc, hgs⟩
      let v : SobolevH1 ℓ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume (omegaOpen ℓ) 2 φ
      have htr := trace_eq_zero_of_mem_w1p0Submodule hℓ
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
      have hv_mem : v ∈ homogBothDirichletSubmodule hℓ :=
        (mem_homogBothDirichletSubmodule_iff hℓ v).mpr htr
      have hv2 := (gkVarEq2_def τ lam κ hℓ q_dot_L2 T_H1 q_H1 0 0 v).mp (hvar2 v hv_mem)
      have hres := gkVarEq2_residual_identity' (τ := τ) (lam := lam) (κ := κ) hℓ hT_cd hq_cd
        hq_dt_cont v
      have hres0 : ∫ x in Set.Ioo 0 ℓ,
          (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
            κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x = 0 := by
        calc ∫ x in Set.Ioo 0 ℓ,
              (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
                κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x
            = ((∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
                (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
                (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) +
                (∫ x in Set.Ioo 0 ℓ,
                  κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x)) -
              κ ^ 2 * (derivWithin (q t) (Set.Icc 0 ℓ) ℓ * rightTraceL hℓ v -
                derivWithin (q t) (Set.Icc 0 ℓ) 0 * leftTraceL hℓ v) := hres
          _ = 0 := by rw [hv2, htr.1, htr.2]; ring
      have htrunc : ∫ x, g x • r₂ x = ∫ x in Set.Ioo 0 ℓ, g x • r₂ x := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgs hmem), zero_smul]
      have hae_v : (fun x ↦ g x • r₂ x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
          fun x ↦ r₂ x * TauCeti.W1p.value v x := by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
            (Omega := omegaOpen ℓ) (p := 2) φ] with x hvval
        have hφx : (φ : ℝ → ℝ) x = g x := rfl
        rw [hvval, hφx]; exact mul_comm (g x) (r₂ x)
      rw [htrunc, integral_congr_ae hae_v, hres0]
    have heq_on := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hzero_ae)
      isOpen_Ioo hr₂_cont continuousOn_const
    rw [isGKConstitutiveOn_iff]
    intro x hx
    have hqx := (hq_cd.differentiableOn (by norm_num) x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hqxx := (hq'_cd_ioo.differentiableOn one_ne_zero x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
    exact ⟨hq_dt_diff x hx, (hT_cd.differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2), hqx, hqxx, heq_on hx⟩
  · have hs := strong_implies_gk_neumann_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont
      heb hgk hLNeu hRNeu
    exact ⟨hs.1, hs.2.1⟩

end ContinuousPureNeumann

/-! ### Part 2: Pure-Neumann `hp`-FEM Spaces, Boundary Lifts, and Section 3 DOF Counts -/

section DiscretePureNeumannSpaces

/-- Both-endpoint-homogeneous (`v(0) = 0, v(\ell) = 0`) `C^0` conforming `hp`-FEM DOF index
type `Fin (n - 1) ⊕ (Σ i : Fin n, Fin (d i - 1))`. -/
abbrev HpHomogBothDOF (n : ℕ) (d : Fin n → ℕ) : Type :=
  Fin (n - 1) ⊕ (Σ i : Fin n, Fin (d i - 1))

/-- Canonical embedding of `HpHomogBothDOF n d` into `HpConformingDOF n d` mapping interior
vertex `k : Fin (n - 1)` to `⟨k.val + 1, _⟩ : Fin (n + 1)`. -/
@[expose] def homogBothToConforming {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} :
    HpHomogBothDOF n d → HpConformingDOF n d
  | Sum.inl k => Sum.inl ⟨k.val + 1, by omega⟩
  | Sum.inr b => Sum.inr b

/-- Extension by zero of both-endpoint-homogeneous DOF coefficients to full conforming DOF
coefficients (setting vertex `0` and vertex `n` to `0`). -/
@[expose] def extendHomogBothCoeff {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} :
    (HpHomogBothDOF n d → ℝ) →ₗ[ℝ] (HpConformingDOF n d → ℝ) where
  toFun c :=
    Sum.elim
      (fun v : Fin (n + 1) ↦
        if hv0 : v.val = 0 then 0
        else if hv : v.val < n then c (Sum.inl ⟨v.val - 1, by omega⟩) else 0)
      (fun b ↦ c (Sum.inr b))
  map_add' c₁ c₂ := by
    ext x; rcases x with v | b
    · simp only [Pi.add_apply, Sum.elim_inl]
      split_ifs <;> simp
    · simp
  map_smul' r c := by
    ext x; rcases x with v | b
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sum.elim_inl]
      split_ifs <;> simp
    · simp

@[simp] theorem extendHomogBothCoeff_inl_zero {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (c : HpHomogBothDOF n d → ℝ) :
    extendHomogBothCoeff hn c (Sum.inl 0) = 0 := by
  simp [extendHomogBothCoeff]

@[simp] theorem extendHomogBothCoeff_inl_last {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (c : HpHomogBothDOF n d → ℝ) :
    extendHomogBothCoeff hn c (Sum.inl (Fin.last n)) = 0 := by
  simp [extendHomogBothCoeff, hn.ne']

@[simp] theorem extendHomogBothCoeff_inl_interior {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (c : HpHomogBothDOF n d → ℝ) (k : Fin (n - 1)) :
    extendHomogBothCoeff hn c (Sum.inl ⟨k.val + 1, by omega⟩) = c (Sum.inl k) := by
  have hk : k.val + 1 < n := by have := k.isLt; omega
  simp [extendHomogBothCoeff, hk]

@[simp] theorem extendHomogBothCoeff_inr {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    (c : HpHomogBothDOF n d → ℝ) (b : Σ i : Fin n, Fin (d i - 1)) :
    extendHomogBothCoeff hn c (Sum.inr b) = c (Sum.inr b) := rfl

/-- Injectivity of `extendHomogBothCoeff` for `0 < n`. -/
theorem extendHomogBothCoeff_injective {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ} :
    Function.Injective (extendHomogBothCoeff hn (d := d)) := by
  intro c₁ c₂ h; ext x; rcases x with k | b
  · have hk := congrFun h (Sum.inl ⟨k.val + 1, by omega⟩)
    simpa [extendHomogBothCoeff_inl_interior hn] using hk
  · have hb := congrFun h (Sum.inr b)
    simpa [extendHomogBothCoeff_inr hn] using hb

/-- Boundary-lifting conforming coefficient vector taking value `q₀` at vertex `0` and `q_ℓ` at
vertex `n`, and `0` at all interior vertices and bubble modes. -/
@[expose] def gkBoundaryLiftCoeff (n : ℕ) (d : Fin n → ℕ) (q₀ q_ℓ : ℝ) :
    HpConformingDOF n d → ℝ :=
  Sum.elim (fun v : Fin (n + 1) ↦ if v.val = 0 then q₀ else if v.val = n then q_ℓ else 0)
    (fun _ ↦ 0)

@[simp] theorem gkBoundaryLiftCoeff_zero (n : ℕ) (d : Fin n → ℕ) :
    gkBoundaryLiftCoeff n d 0 0 = 0 := by
  ext x; rcases x with v | b <;> simp [gkBoundaryLiftCoeff]

theorem gkBoundaryLiftCoeff_add (n : ℕ) (d : Fin n → ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    gkBoundaryLiftCoeff n d (q₀ + q₀') (q_ℓ + q_ℓ') =
      gkBoundaryLiftCoeff n d q₀ q_ℓ + gkBoundaryLiftCoeff n d q₀' q_ℓ' := by
  ext x; rcases x with v | b
  · simp only [gkBoundaryLiftCoeff, Sum.elim_inl, Pi.add_apply]; split_ifs <;> ring
  · simp [gkBoundaryLiftCoeff]

theorem gkBoundaryLiftCoeff_smul (n : ℕ) (d : Fin n → ℕ) (c q₀ q_ℓ : ℝ) :
    gkBoundaryLiftCoeff n d (c * q₀) (c * q_ℓ) = c • gkBoundaryLiftCoeff n d q₀ q_ℓ := by
  ext x; rcases x with v | b
  · simp only [gkBoundaryLiftCoeff, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  · simp [gkBoundaryLiftCoeff]

@[simp] theorem gkBoundaryLiftCoeff_inl_zero (n : ℕ) (d : Fin n → ℕ) (q₀ q_ℓ : ℝ) :
    gkBoundaryLiftCoeff n d q₀ q_ℓ (Sum.inl 0) = q₀ := by
  simp [gkBoundaryLiftCoeff]

@[simp] theorem gkBoundaryLiftCoeff_inl_last {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (q₀ q_ℓ : ℝ) : gkBoundaryLiftCoeff n d q₀ q_ℓ (Sum.inl (Fin.last n)) = q_ℓ := by
  simp [gkBoundaryLiftCoeff, hn.ne']

/-- Exact DOF cardinality of `HpHomogBothDOF n d`: `(n - 1) + ∑ i, (d i - 1)`. -/
theorem card_hpHomogBothDOF (n : ℕ) (d : Fin n → ℕ) :
    Fintype.card (HpHomogBothDOF n d) = (n - 1) + ∑ i : Fin n, (d i - 1) := by
  simp [HpHomogBothDOF]

/-- Uniform degree-`d` both-endpoint-homogeneous DOF count equals `n * d - 1` whenever
`0 < n` and `1 ≤ d`. -/
theorem card_hpHomogBothDOF_uniform {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) :
    Fintype.card (HpHomogBothDOF n (fun _ ↦ d)) = n * d - 1 := by
  rw [card_hpHomogBothDOF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : 1 ≤ n * d := Nat.mul_pos hn hd
  zify [hn, hd, h1]
  ring

/-- Section 3 pure-Neumann benchmark DOF counts (`T` unconstrained in `HpConformingDOF`, MCV
`q` broken in `HpBrokenDOF`, GK interior `q` in `HpHomogBothDOF` with essential endpoint flux BCs)
for the Section 3 `p`-convergence meshes (`p = 2, 8`) and `h`-convergence endpoint meshes (`p = 2`).
-/
theorem section3_neumann_dof_counts :
    Fintype.card (HpConformingDOF 20 (fun _ ↦ tempPolyDegree .mcv 2)) +
        Fintype.card (HpBrokenDOF 20 (fun _ ↦ fluxPolyDegree .mcv 2)) = 121 ∧
      Fintype.card (HpConformingDOF 20 (fun _ ↦ tempPolyDegree .mcv 8)) +
        Fintype.card (HpBrokenDOF 20 (fun _ ↦ fluxPolyDegree .mcv 8)) = 361 ∧
      Fintype.card (HpConformingDOF 44 (fun _ ↦ tempPolyDegree .mcv 2)) +
        Fintype.card (HpBrokenDOF 44 (fun _ ↦ fluxPolyDegree .mcv 2)) = 265 ∧
      Fintype.card (HpConformingDOF 8 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpHomogBothDOF 8 (fun _ ↦ fluxPolyDegree .gk 2)) = 48 ∧
      Fintype.card (HpConformingDOF 8 (fun _ ↦ tempPolyDegree .gk 8)) +
        Fintype.card (HpHomogBothDOF 8 (fun _ ↦ fluxPolyDegree .gk 8)) = 144 ∧
      Fintype.card (HpConformingDOF 20 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpHomogBothDOF 20 (fun _ ↦ fluxPolyDegree .gk 2)) = 120 ∧
      Fintype.card (HpConformingDOF 52 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpHomogBothDOF 52 (fun _ ↦ fluxPolyDegree .gk 2)) = 312 ∧
      Fintype.card (HpConformingDOF 52 (fun _ ↦ tempPolyDegree .gk 8)) +
        Fintype.card (HpHomogBothDOF 52 (fun _ ↦ fluxPolyDegree .gk 8)) = 936 ∧
      Fintype.card (HpConformingDOF 88 (fun _ ↦ tempPolyDegree .gk 2)) +
        Fintype.card (HpHomogBothDOF 88 (fun _ ↦ fluxPolyDegree .gk 2)) = 528 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_hpConformingDOF_uniform 20 _ (by rw [tempPolyDegree_mcv]; omega),
      card_hpBrokenDOF_uniform, tempPolyDegree_mcv, fluxPolyDegree_mcv]
  · rw [card_hpConformingDOF_uniform 20 _ (by rw [tempPolyDegree_mcv]; omega),
      card_hpBrokenDOF_uniform, tempPolyDegree_mcv, fluxPolyDegree_mcv]
  · rw [card_hpConformingDOF_uniform 44 _ (by rw [tempPolyDegree_mcv]; omega),
      card_hpBrokenDOF_uniform, tempPolyDegree_mcv, fluxPolyDegree_mcv]
  all_goals
    rw [card_hpConformingDOF_uniform _ _ (by rw [tempPolyDegree_gk]; omega),
      card_hpHomogBothDOF_uniform (by omega) (by rw [fluxPolyDegree_gk]; omega),
      tempPolyDegree_gk, fluxPolyDegree_gk]

end DiscretePureNeumannSpaces

/-! ### Part 3: Pure-Neumann Sobolev Lifts, Bases, and Spatial Matrices -/

section PureNeumannSpatialMatrices

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

/-- Linear lift of `HpHomogBothDOF` into `SobolevH1 ℓ`. -/
@[expose] def hpHomogBothToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ) :
    (HpHomogBothDOF n d → ℝ) →ₗ[ℝ] SobolevH1 ℓ :=
  (hpConformingToSobolevH1 hn hmesh d).comp (extendHomogBothCoeff hn)

theorem hpHomogBothToSobolevH1_def (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogBothDOF n d → ℝ) :
    hpHomogBothToSobolevH1 hn hmesh d c =
      hpConformingToSobolevH1 hn hmesh d (extendHomogBothCoeff hn c) := rfl

theorem leftTraceL_hpHomogBothToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogBothDOF n d → ℝ) :
    leftTraceL (hmesh.lt_of_pos hn) (hpHomogBothToSobolevH1 hn hmesh d c) = 0 := by
  rw [hpHomogBothToSobolevH1_def, leftTraceL_hpConformingToSobolevH1]
  conv_lhs => rw [← hmesh.isIntervalSubdivision.apply_zero]
  rw [hpConformingEval_node hn, extendHomogBothCoeff_inl_zero hn]

theorem rightTraceL_hpHomogBothToSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogBothDOF n d → ℝ) :
    rightTraceL (hmesh.lt_of_pos hn) (hpHomogBothToSobolevH1 hn hmesh d c) = 0 := by
  rw [hpHomogBothToSobolevH1_def, rightTraceL_hpConformingToSobolevH1]
  rw [← (by rw [hmesh.isIntervalSubdivision.apply_last] :
    hpConformingEval hmesh d (extendHomogBothCoeff hn c) (nodes (Fin.last n)) =
      hpConformingEval hmesh d (extendHomogBothCoeff hn c) ℓ)]
  rw [hpConformingEval_node hn, extendHomogBothCoeff_inl_last hn]

theorem hpHomogBothToSobolevH1_mem (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (c : HpHomogBothDOF n d → ℝ) :
    hpHomogBothToSobolevH1 hn hmesh d c ∈ homogBothDirichletSubmodule (hmesh.lt_of_pos hn) :=
  (mem_homogBothDirichletSubmodule_iff (hmesh.lt_of_pos hn) _).mpr
    ⟨leftTraceL_hpHomogBothToSobolevH1 hn hmesh d c,
     rightTraceL_hpHomogBothToSobolevH1 hn hmesh d c⟩

theorem hpHomogBothToSobolevH1_injective (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) : Function.Injective (hpHomogBothToSobolevH1 hn hmesh d) :=
  (hpConformingToSobolevH1_injective hn hmesh d hd).comp (extendHomogBothCoeff_injective hn)

/-- Boundary-lifting `H^1(0, \ell)` function in `V_h` taking values `q₀` at `0` and `q_ℓ` at
`\ell`. -/
@[expose] def gkBoundaryLiftSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) : SobolevH1 ℓ :=
  hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1)
    (gkBoundaryLiftCoeff n (fun _ ↦ p + 1) q₀ q_ℓ)

theorem gkBoundaryLiftSobolevH1_def (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ =
      hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1)
        (gkBoundaryLiftCoeff n (fun _ ↦ p + 1) q₀ q_ℓ) := rfl

@[simp] theorem gkBoundaryLiftSobolevH1_zero (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBoundaryLiftSobolevH1 hn hmesh p 0 0 = 0 := by
  rw [gkBoundaryLiftSobolevH1_def, gkBoundaryLiftCoeff_zero, map_zero]

theorem gkBoundaryLiftSobolevH1_add (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    gkBoundaryLiftSobolevH1 hn hmesh p (q₀ + q₀') (q_ℓ + q_ℓ') =
      gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ + gkBoundaryLiftSobolevH1 hn hmesh p q₀' q_ℓ' := by
  rw [gkBoundaryLiftSobolevH1_def, gkBoundaryLiftCoeff_add, map_add]; rfl

theorem gkBoundaryLiftSobolevH1_smul (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (c q₀ q_ℓ : ℝ) :
    gkBoundaryLiftSobolevH1 hn hmesh p (c * q₀) (c * q_ℓ) =
      c • gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ := by
  rw [gkBoundaryLiftSobolevH1_def, gkBoundaryLiftCoeff_smul, map_smul]; rfl

theorem leftTraceL_gkBoundaryLiftSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    leftTraceL (hmesh.lt_of_pos hn) (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ) = q₀ := by
  rw [gkBoundaryLiftSobolevH1_def, leftTraceL_hpConformingToSobolevH1]
  conv_lhs => rw [← hmesh.isIntervalSubdivision.apply_zero]
  rw [hpConformingEval_node hn, gkBoundaryLiftCoeff_inl_zero]

theorem rightTraceL_gkBoundaryLiftSobolevH1 (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    rightTraceL (hmesh.lt_of_pos hn) (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ) = q_ℓ := by
  rw [gkBoundaryLiftSobolevH1_def, rightTraceL_hpConformingToSobolevH1]
  rw [← (by rw [hmesh.isIntervalSubdivision.apply_last] :
    hpConformingEval hmesh (fun _ ↦ p + 1) (gkBoundaryLiftCoeff n (fun _ ↦ p + 1) q₀ q_ℓ)
      (nodes (Fin.last n)) =
    hpConformingEval hmesh (fun _ ↦ p + 1) (gkBoundaryLiftCoeff n (fun _ ↦ p + 1) q₀ q_ℓ) ℓ)]
  rw [hpConformingEval_node hn, gkBoundaryLiftCoeff_inl_last hn]

/-- Unconstrained global conforming `H^1` pure-Neumann temperature/test basis `\phi_i`
(degree `p + 1`). -/
@[expose] def phiNeumannBasis (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (i : HpConformingDOF n (fun _ ↦ p + 1)) : SobolevH1 ℓ :=
  psiGKBasis hn hmesh p i

theorem phiNeumannBasis_def (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (i : HpConformingDOF n (fun _ ↦ p + 1)) :
    phiNeumannBasis hn hmesh p i =
      hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single i 1) := by
  rw [phiNeumannBasis, psiGKBasis_def]

/-- Interior conforming `H^1_0` GK heat-flux/test basis `\psi_k` (degree `p + 1`). -/
@[expose] def psiGKHomogBasis (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (k : HpHomogBothDOF n (fun _ ↦ p + 1)) : SobolevH1 ℓ :=
  hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single k 1)

theorem psiGKHomogBasis_def (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    psiGKHomogBasis hn hmesh p k =
      hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) (Pi.single k 1) := rfl

private lemma linearMap_fun_eq_sum_single' {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (L : (ι → ℝ) →ₗ[ℝ] V) (c : ι → ℝ) :
    L c = ∑ i : ι, c i • L (Pi.single i 1) := by
  simp_rw [← map_smul]; rw [← map_sum]
  exact congrArg L (by ext j; simp [Finset.sum_apply, Pi.single_apply])

theorem hpHomogBothToSobolevH1_eq_sum_basis (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (c : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) c =
      ∑ k, c k • psiGKHomogBasis hn hmesh p k :=
  linearMap_fun_eq_sum_single' _ c

private lemma value_phiNeumann_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.value (phiNeumannBasis hn hmesh p j) := by
  rw [hpConformingToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul, phiNeumannBasis]

private lemma gradient_phiNeumann_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j) := by
  rw [hpConformingToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul, phiNeumannBasis]

private lemma value_psiGKHomog_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k) := by
  rw [hpHomogBothToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul]

private lemma gradient_psiGKHomog_sum (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k) := by
  rw [hpHomogBothToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul]

private lemma omegaL2Inner_sum_left' {ι : Type*} (s : Finset ι) (f : ι → LebesgueL2 ℓ)
    (g : LebesgueL2 ℓ) : omegaL2Inner (∑ i ∈ s, f i) g = ∑ i ∈ s, omegaL2Inner (f i) g := by
  simp only [omegaL2Inner_eq_inner, sum_inner]

private lemma omegaL2Inner_sum_right' {ι : Type*} (s : Finset ι) (f : LebesgueL2 ℓ)
    (g : ι → LebesgueL2 ℓ) : omegaL2Inner f (∑ i ∈ s, g i) = ∑ i ∈ s, omegaL2Inner f (g i) := by
  simp only [omegaL2Inner_eq_inner, inner_sum]

private lemma mat_mulVec_inner' {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (c : ℝ)
    (b₁ : ι → LebesgueL2 ℓ) (b₂ : κ → LebesgueL2 ℓ)
    (hM : ∀ i j, M i j = c * omegaL2Inner (b₁ i) (b₂ j)) (w : κ → ℝ) (i : ι) :
    (M *ᵥ w) i = c * omegaL2Inner (b₁ i) (∑ j, w j • b₂ j) := by
  rw [Matrix.mulVec, dotProduct, omegaL2Inner_sum_right', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hM i j, omegaL2Inner_smul_right]; ring

private lemma mat_transpose_mulVec_inner' {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (c : ℝ)
    (b₁ : κ → LebesgueL2 ℓ) (b₂ : ι → LebesgueL2 ℓ)
    (hM : ∀ i j, M i j = c * omegaL2Inner (b₁ j) (b₂ i)) (v : ι → ℝ) (j : κ) :
    (Mᵀ *ᵥ v) j = c * omegaL2Inner (b₁ j) (∑ i, v i • b₂ i) := by
  rw [Matrix.mulVec, dotProduct, omegaL2Inner_sum_right', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.transpose_apply, hM i j, omegaL2Inner_smul_right]; ring

private lemma dotProduct_mat_mulVec_inner' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (c : ℝ) (b₁ : ι → LebesgueL2 ℓ) (b₂ : κ → LebesgueL2 ℓ)
    (hM : ∀ i w, (M *ᵥ w) i = c * omegaL2Inner (b₁ i) (∑ j, w j • b₂ j))
    (u : ι → ℝ) (w : κ → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = c * omegaL2Inner (∑ i, u i • b₁ i) (∑ j, w j • b₂ j) := by
  simp only [dotProduct, hM, omegaL2Inner_sum_left', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [omegaL2Inner_smul_left]; ring

private lemma posDef_of_symm_pos' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hp : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs) fun w hw ↦ by
    rw [star_trivial]; exact hp w hw

/-- Pure-Neumann positive specific-heat mass matrix on unconstrained `HpConformingDOF`. -/
@[expose] def specificHeatNeumannMatrix (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpConformingDOF n (fun _ ↦ p + 1)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  fun i j ↦ ρ * cV * omegaL2Inner (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
    (TauCeti.W1p.value (phiNeumannBasis hn hmesh p j))

@[simp] theorem specificHeatNeumannMatrix_apply (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i j : HpConformingDOF n (fun _ ↦ p + 1)) :
    specificHeatNeumannMatrix ρ cV hn hmesh p i j = ρ * cV *
      omegaL2Inner (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
        (TauCeti.W1p.value (phiNeumannBasis hn hmesh p j)) := rfl

/-- Pure-Neumann negative-definite specific-heat matrix `-\lambda \mathcal{C}^+_{\mathrm{neu}}`.
-/
@[expose] def negSpecificHeatNeumannMatrix (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpConformingDOF n (fun _ ↦ p + 1)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  (-lam) • specificHeatNeumannMatrix ρ cV hn hmesh p

theorem negSpecificHeatNeumannMatrix_def (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p =
      (-lam) • specificHeatNeumannMatrix ρ cV hn hmesh p := rfl

@[simp] theorem negSpecificHeatNeumannMatrix_apply (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (i j : HpConformingDOF n (fun _ ↦ p + 1)) :
    negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p i j = -(lam * (ρ * cV)) *
      omegaL2Inner (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
        (TauCeti.W1p.value (phiNeumannBasis hn hmesh p j)) := by
  rw [negSpecificHeatNeumannMatrix_def, Matrix.smul_apply, specificHeatNeumannMatrix_apply,
    smul_eq_mul]; ring

/-- Pure-Neumann MCV coupling matrix `\mathcal{Q}_{\mathrm{MCV,neu}}`. -/
@[expose] def mcvNeumannCouplingMatrix (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpBrokenDOF n (fun _ ↦ p)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k j ↦ lam *
    omegaL2Inner (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j)) (psiMCVBasis hmesh p k)

@[simp] theorem mcvNeumannCouplingMatrix_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpBrokenDOF n (fun _ ↦ p)) (j : HpConformingDOF n (fun _ ↦ p + 1)) :
    mcvNeumannCouplingMatrix lam hn hmesh p k j = lam *
      omegaL2Inner (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
        (psiMCVBasis hmesh p k) := rfl

/-- Pure-Neumann interior GK relaxation matrix `\mathcal{T}_{\mathrm{GK,neu}}` on
`HpHomogBothDOF`. -/
@[expose] def gkNeumannRelaxationMatrix (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpHomogBothDOF n (fun _ ↦ p + 1)) (HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k l ↦ τ * omegaL2Inner (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
    (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p l))

@[simp] theorem gkNeumannRelaxationMatrix_apply (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    gkNeumannRelaxationMatrix τ hn hmesh p k l = τ *
      omegaL2Inner (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
        (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p l)) := rfl

/-- Pure-Neumann interior GK conductivity matrix `\mathcal{K}_{\mathrm{GK,neu}}` on
`HpHomogBothDOF`. -/
@[expose] def gkNeumannConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpHomogBothDOF n (fun _ ↦ p + 1)) (HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k l ↦ omegaL2Inner (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p l)) +
    κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k))
      (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p l))

@[simp] theorem gkNeumannConductivityMatrix_apply (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k l : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    gkNeumannConductivityMatrix κ hn hmesh p k l =
      omegaL2Inner (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
          (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p l)) +
        κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k))
          (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p l)) := rfl

/-- Pure-Neumann interior GK coupling matrix `\mathcal{Q}_{\mathrm{GK,neu}}`. -/
@[expose] def gkNeumannCouplingMatrix (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    Matrix (HpHomogBothDOF n (fun _ ↦ p + 1)) (HpConformingDOF n (fun _ ↦ p + 1)) ℝ :=
  fun k j ↦ lam * omegaL2Inner (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
    (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))

@[simp] theorem gkNeumannCouplingMatrix_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (k : HpHomogBothDOF n (fun _ ↦ p + 1)) (j : HpConformingDOF n (fun _ ↦ p + 1)) :
    gkNeumannCouplingMatrix lam hn hmesh p k j = lam *
      omegaL2Inner (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
        (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k)) := rfl

theorem specificHeatNeumannMatrix_mulVec (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (i : HpConformingDOF n (fun _ ↦ p + 1)) :
    (specificHeatNeumannMatrix ρ cV hn hmesh p *ᵥ w) i = ρ * cV * omegaL2Inner
      (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_phiNeumann_sum]; exact mat_mulVec_inner' _ (ρ * cV) _ _ (fun _ _ ↦ rfl) w i

theorem dotProduct_specificHeatNeumannMatrix_mulVec (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (specificHeatNeumannMatrix ρ cV hn hmesh p *ᵥ w) = ρ * cV * omegaL2Inner
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_phiNeumann_sum, value_phiNeumann_sum]
  exact dotProduct_mat_mulVec_inner' (specificHeatNeumannMatrix ρ cV hn hmesh p) (ρ * cV)
    (fun i ↦ TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
    (fun j ↦ TauCeti.W1p.value (phiNeumannBasis hn hmesh p j))
    (fun i v ↦ by rw [specificHeatNeumannMatrix_mulVec, value_phiNeumann_sum]) u w

theorem negSpecificHeatNeumannMatrix_mulVec (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (i : HpConformingDOF n (fun _ ↦ p + 1)) :
    (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ w) i = -(lam * (ρ * cV)) * omegaL2Inner
      (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [negSpecificHeatNeumannMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    specificHeatNeumannMatrix_mulVec]; ring

theorem dotProduct_negSpecificHeatNeumannMatrix_mulVec (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ w) = -(lam * (ρ * cV)) * omegaL2Inner
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [negSpecificHeatNeumannMatrix_def, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_specificHeatNeumannMatrix_mulVec, smul_eq_mul]; ring

theorem mcvNeumannCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (k : HpBrokenDOF n (fun _ ↦ p)) :
    (mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (psiMCVBasis hmesh p k) := by
  rw [gradient_phiNeumann_sum]
  have h1 : (mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (psiMCVBasis hmesh p k) (∑ j, w j • TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j)) :=
    mat_mulVec_inner' _ lam _ _
      (fun _ _ ↦ by rw [mcvNeumannCouplingMatrix_apply, omegaL2Inner_symm]) w k
  rwa [omegaL2Inner_symm] at h1

theorem mcvNeumannCouplingMatrix_transpose_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpBrokenDOF n (fun _ ↦ p) → ℝ) (j : HpConformingDOF n (fun _ ↦ p + 1)) :
    ((mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ v) j = lam * omegaL2Inner
      (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
      (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) v) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis]
  exact mat_transpose_mulVec_inner' _ lam _ _ (fun _ _ ↦ rfl) v j

theorem dotProduct_mcvNeumannCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpBrokenDOF n (fun _ ↦ p) → ℝ) (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    v ⬝ᵥ (mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ w) = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) v) := by
  rw [hpBrokenToLebesgueL2_eq_sum_basis, gradient_phiNeumann_sum, omegaL2Inner_symm]
  exact dotProduct_mat_mulVec_inner' (mcvNeumannCouplingMatrix lam hn hmesh p) lam
    (psiMCVBasis hmesh p) (fun j ↦ TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
    (fun k u ↦ by rw [mcvNeumannCouplingMatrix_mulVec, gradient_phiNeumann_sum, omegaL2Inner_symm])
    v w

theorem gkNeumannRelaxationMatrix_mulVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    (gkNeumannRelaxationMatrix τ hn hmesh p *ᵥ w) k = τ * omegaL2Inner
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_psiGKHomog_sum]; exact mat_mulVec_inner' _ τ _ _ (fun _ _ ↦ rfl) w k

theorem dotProduct_gkNeumannRelaxationMatrix_mulVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (gkNeumannRelaxationMatrix τ hn hmesh p *ᵥ w) = τ * omegaL2Inner
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [value_psiGKHomog_sum, value_psiGKHomog_sum]
  exact dotProduct_mat_mulVec_inner' (gkNeumannRelaxationMatrix τ hn hmesh p) τ
    (fun k ↦ TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
    (fun l ↦ TauCeti.W1p.value (psiGKHomogBasis hn hmesh p l))
    (fun k v ↦ by rw [gkNeumannRelaxationMatrix_mulVec, value_psiGKHomog_sum]) u w

theorem gkNeumannConductivityMatrix_mulVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    (gkNeumannConductivityMatrix κ hn hmesh p *ᵥ w) k =
      omegaL2Inner (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) +
        κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k))
          (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  rw [Matrix.mulVec, dotProduct]
  simp only [gkNeumannConductivityMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [value_psiGKHomog_sum, omegaL2Inner_sum_right']
    exact Finset.sum_congr rfl fun l _ ↦ by rw [omegaL2Inner_smul_right]; ring
  · rw [gradient_psiGKHomog_sum, omegaL2Inner_sum_right', Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [omegaL2Inner_smul_right]; ring

theorem dotProduct_gkNeumannConductivityMatrix_mulVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (u w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    u ⬝ᵥ (gkNeumannConductivityMatrix κ hn hmesh p *ᵥ w) =
      omegaL2Inner (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) +
        κ ^ 2 * omegaL2Inner
          (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) u))
          (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) := by
  simp only [dotProduct, gkNeumannConductivityMatrix_mulVec, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [value_psiGKHomog_sum (w := u), value_psiGKHomog_sum (w := w), omegaL2Inner_sum_left']
    exact Finset.sum_congr rfl fun k _ ↦ by rw [omegaL2Inner_smul_left]
  · rw [gradient_psiGKHomog_sum (w := u), gradient_psiGKHomog_sum (w := w),
      omegaL2Inner_sum_left', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [omegaL2Inner_smul_left]; ring

theorem gkNeumannCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    (gkNeumannCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k)) := by
  rw [gradient_phiNeumann_sum]
  have h1 : (gkNeumannCouplingMatrix lam hn hmesh p *ᵥ w) k = lam * omegaL2Inner
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
      (∑ j, w j • TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j)) :=
    mat_mulVec_inner' (gkNeumannCouplingMatrix lam hn hmesh p) lam
      (fun k ↦ TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
      (fun j ↦ TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
      (fun k j ↦ by rw [gkNeumannCouplingMatrix_apply, omegaL2Inner_symm]) w k
  rwa [omegaL2Inner_symm] at h1

theorem gkNeumannCouplingMatrix_transpose_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) (j : HpConformingDOF n (fun _ ↦ p + 1)) :
    ((gkNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ v) j = lam * omegaL2Inner
      (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) v)) := by
  rw [value_psiGKHomog_sum]; exact mat_transpose_mulVec_inner' _ lam _ _ (fun _ _ ↦ rfl) v j

theorem dotProduct_gkNeumannCouplingMatrix_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (v : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    v ⬝ᵥ (gkNeumannCouplingMatrix lam hn hmesh p *ᵥ w) = lam * omegaL2Inner
      (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) v)) := by
  rw [value_psiGKHomog_sum, gradient_phiNeumann_sum, omegaL2Inner_symm]
  exact dotProduct_mat_mulVec_inner' (gkNeumannCouplingMatrix lam hn hmesh p) lam
    (fun k ↦ TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
    (fun j ↦ TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j))
    (fun k u ↦ by rw [gkNeumannCouplingMatrix_mulVec, gradient_phiNeumann_sum, omegaL2Inner_symm])
    v w

private lemma integral_sq_eq_zero_of_toLp_eq_zero' {ℓ : ℝ} {f : ℝ → ℝ} {g : LebesgueL2 ℓ}
    (hg0 : g = 0) (hgf : (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] f) :
    ∫ x in Set.Ioo 0 ℓ, (f x) ^ 2 = 0 := by
  have hae : (fun x ↦ (f x) ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hgf, show (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ)] 0 from
      hg0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 ℓ))] with x h1 h2
    rw [← h1, h2, Pi.zero_apply, sq, mul_zero]
  rw [integral_congr_ae hae, MeasureTheory.integral_zero]

private lemma omegaL2Inner_value_hpConforming_pos (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) {w : HpConformingDOF n d → ℝ} (hw : w ≠ 0) :
    0 < omegaL2Inner (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh d w))
      (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh d w)) :=
  lt_of_le_of_ne (omegaL2Inner_self_nonneg _) fun h0 ↦ hw <|
    (integral_sq_hpConformingEval_eq_zero_iff hn hmesh d hd w).mp
      (integral_sq_eq_zero_of_toLp_eq_zero' ((omegaL2Inner_self_eq_zero_iff _).mp h0.symm)
        (value_hpConformingToSobolevH1_ae hn hmesh d w))

private lemma omegaL2Inner_value_hpHomogBoth_pos (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ)
    (hd : ∀ i : Fin n, 1 ≤ d i) {w : HpHomogBothDOF n d → ℝ} (hw : w ≠ 0) :
    0 < omegaL2Inner (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh d w))
      (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh d w)) :=
  omegaL2Inner_value_hpConforming_pos hn hmesh d hd
    (fun h ↦ hw (extendHomogBothCoeff_injective hn (h.trans (map_zero _).symm)))

theorem isSymm_specificHeatNeumannMatrix (ρ cV : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (specificHeatNeumannMatrix ρ cV hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [specificHeatNeumannMatrix_apply, omegaL2Inner_symm]

theorem posDef_specificHeatNeumannMatrix {ρ cV : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (specificHeatNeumannMatrix ρ cV hn hmesh p).PosDef :=
  posDef_of_symm_pos' (isSymm_specificHeatNeumannMatrix ρ cV hn hmesh p) fun w hw ↦ by
    rw [dotProduct_specificHeatNeumannMatrix_mulVec]
    exact mul_pos (mul_pos hρ hcV)
      (omegaL2Inner_value_hpConforming_pos hn hmesh _ (fun _ ↦ by omega) hw)

theorem isSymm_negSpecificHeatNeumannMatrix (ρ cV lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [negSpecificHeatNeumannMatrix_apply, omegaL2Inner_symm]

theorem negDef_negSpecificHeatNeumannMatrix {ρ cV lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hlam : 0 < lam) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ} (hw : w ≠ 0) :
    star w ⬝ᵥ (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ w) < 0 := by
  rw [star_trivial, dotProduct_negSpecificHeatNeumannMatrix_mulVec]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hlam (mul_pos hρ hcV)))
    (omegaL2Inner_value_hpConforming_pos hn hmesh _ (fun _ ↦ by omega) hw)

theorem isSymm_gkNeumannRelaxationMatrix (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannRelaxationMatrix τ hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [gkNeumannRelaxationMatrix_apply, omegaL2Inner_symm]

theorem posDef_gkNeumannRelaxationMatrix {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannRelaxationMatrix τ hn hmesh p).PosDef :=
  posDef_of_symm_pos' (isSymm_gkNeumannRelaxationMatrix τ hn hmesh p) fun w hw ↦ by
    rw [dotProduct_gkNeumannRelaxationMatrix_mulVec]
    exact mul_pos hτ (omegaL2Inner_value_hpHomogBoth_pos hn hmesh _ (fun _ ↦ by omega) hw)

theorem isSymm_gkNeumannConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannConductivityMatrix κ hn hmesh p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [gkNeumannConductivityMatrix_apply, omegaL2Inner_symm]

theorem posDef_gkNeumannConductivityMatrix (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannConductivityMatrix κ hn hmesh p).PosDef :=
  posDef_of_symm_pos' (isSymm_gkNeumannConductivityMatrix κ hn hmesh p) fun w hw ↦ by
    rw [dotProduct_gkNeumannConductivityMatrix_mulVec]
    have hval := omegaL2Inner_value_hpHomogBoth_pos hn hmesh _ (fun _ ↦ by omega) hw
    have hgrad : 0 ≤ κ ^ 2 * omegaL2Inner
        (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w))
        (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w)) :=
      mul_nonneg (sq_nonneg κ) (omegaL2Inner_self_nonneg _)
    linarith

/-- Constant-temperature coefficient vector on `HpConformingDOF n d` (equal to `c` at all vertices
and `0` on all bubble modes). -/
@[expose] def constTempCoeff (n : ℕ) (d : Fin n → ℕ) (c : ℝ) : HpConformingDOF n d → ℝ :=
  Sum.elim (fun _ ↦ c) (fun _ ↦ 0)

@[simp] theorem constTempCoeff_inl (n : ℕ) (d : Fin n → ℕ) (c : ℝ) (v : Fin (n + 1)) :
    constTempCoeff n d c (Sum.inl v) = c := rfl

@[simp] theorem constTempCoeff_inr (n : ℕ) (d : Fin n → ℕ) (c : ℝ)
    (b : Σ i : Fin n, Fin (d i - 1)) : constTempCoeff n d c (Sum.inr b) = 0 := rfl

theorem hpConformingEval_constTempCoeff (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (d : Fin n → ℕ) (c : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 ℓ) :
    hpConformingEval hmesh d (constTempCoeff n d c) x = c := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · conv_lhs => rw [← hmesh.isIntervalSubdivision.apply_zero]
    rw [hpConformingEval_node hn, constTempCoeff_inl]
  · obtain ⟨i, hi, _⟩ := hmesh.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hx0, hx.2⟩
    rw [hpConformingEval_on_cell hmesh d (constTempCoeff n d c) i (Set.Ioc_subset_Icc_self hi)]
    simp only [constTempCoeff_inl, constTempCoeff_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← mul_add, externalShape₁_add_externalShape₂, mul_one]

theorem gradient_hpConformingToSobolevH1_constTempCoeff (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (d : Fin n → ℕ) (c : ℝ) :
    TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh d (constTempCoeff n d c)) = 0 := by
  have heq : hpConformingToSobolevH1 hn hmesh d (constTempCoeff n d c) =
      contDiffOnToSobolevH1 (hmesh.lt_of_pos hn) (fun _ ↦ c) contDiffOn_const := by
    apply TauCeti.W1p.intervalRepresentativeL_injective (hmesh.lt_of_pos hn)
    ext x
    rw [intervalRepresentativeL_hpConformingToSobolevH1,
      intervalRepresentativeL_contDiffOnToSobolevH1,
      hpConformingEval_constTempCoeff hn hmesh d c x.2]
  rw [heq, gradient_contDiffOnToSobolevH1]
  apply Lp.ext
  filter_upwards [continuousOnToLebesgueL2_ae (hmesh.lt_of_pos hn) _ _,
    Lp.coeFn_zero ℝ 2 (volume.restrict (omegaOpen ℓ : Set ℝ)),
    ae_restrict_mem measurableSet_Ioo] with x hx hz hxoo
  rw [hx, hz, Pi.zero_apply]
  exact congrFun (derivWithin_const (Set.Icc 0 ℓ) c) x

/-- Exact kernel characterization of `mcvNeumannCouplingMatrix` when `\lambda \ne 0`:
`Q_{\mathrm{MCV,neu}} t = 0` iff `t` represents a spatially constant temperature field. -/
theorem mcvNeumannCouplingMatrix_mulVec_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec = 0 ↔
      ∃ c : ℝ, t_vec = constTempCoeff n (fun _ ↦ p + 1) c := by
  constructor
  · intro hQ
    let c₀ : ℝ := t_vec (Sum.inl 0)
    have hdiff_eq : ∃ t_hom : HpHomogLeftDOF n (fun _ ↦ p + 1) → ℝ,
        t_vec - constTempCoeff n (fun _ ↦ p + 1) c₀ = extendHomogLeftCoeff t_hom := by
      refine ⟨Sum.elim (fun j : Fin n ↦ t_vec (Sum.inl j.succ) - c₀)
          (fun b ↦ t_vec (Sum.inr b)), ?_⟩
      ext x; rcases x with v | b
      · refine Fin.cases ?_ (fun j ↦ ?_) v
        · simp [c₀]
        · simp
      · simp
    obtain ⟨t_hom, hthom⟩ := hdiff_eq
    have hgrad_eq : TauCeti.W1p.gradient
          (hpHomogLeftToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_hom) =
        TauCeti.W1p.gradient
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) := by
      rw [hpHomogLeftToSobolevH1_def, ← hthom, map_sub, ← TauCeti.W1p.gradientL_apply, map_sub,
        TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply,
        gradient_hpConformingToSobolevH1_constTempCoeff, sub_zero]
    have hQhom : mcvCouplingMatrix lam hn hmesh p *ᵥ t_hom = 0 := by
      ext k
      rw [mcvCouplingMatrix_mulVec, hgrad_eq, ← mcvNeumannCouplingMatrix_mulVec, hQ, Pi.zero_apply]
    have hhom0 : t_hom = 0 := (mcvCouplingMatrix_mulVec_eq_zero_iff hlam hn hmesh p t_hom).mp hQhom
    rw [hhom0, map_zero] at hthom
    exact ⟨c₀, sub_eq_zero.mp hthom⟩
  · rintro ⟨c, rfl⟩
    ext k
    rw [mcvNeumannCouplingMatrix_mulVec, gradient_hpConformingToSobolevH1_constTempCoeff]
    simp [omegaL2Inner_eq_inner]

end PureNeumannSpatialMatrices

end Papers.arxiv_2209_08525
end
