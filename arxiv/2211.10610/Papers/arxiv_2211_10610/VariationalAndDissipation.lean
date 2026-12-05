/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2211_10610.ModelDefs
public import Papers.arxiv_2211_10610.PhaseSpaceManifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Equations, Regular Curves, and Dissipation

This file formalizes Section 1 (`sec:models`, Subsections 1.2–1.5) of Calin Iuliu Lazaroiu,
*On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`).

## Main declarations

* `hubbleParam`, `flrwLagrangian`, `flrw_isActionStationary_iff`, `scaleFactorOfCurve`: FLRW
  mini-superspace variational equivalence and integral scale factor recovery.
* `isCosmoCurve_translate`, `exists_pointed_translate`, `isCosmoCurve_iff_isCosmoFlowCurve`,
  `isCosmoFlowCurve_proj`, `cosmoFlowCurve_unique_on`, `cosmoCurve_unique_on`: translation
  invariance, phase lift, and Picard–Lindelöf uniqueness.
* `isCosmoCurve_const_iff_image_eq_singleton_critSet`, `countable_singularTimes`,
  `isNondegInterval_connectedComponentIn_regularTimes`, `regularHomeomorph`,
  `connectedComponent_regularTimes_homeomorph`: constant curves, singular times, and topology.
* `curveSignature_mul_derivWithin_pos`, `contDiffOn_timeParamFn`, `contDiffOn_speedFn`,
  `prop_cO`, `prop_floworbiteq`: regular curves, speed function, and flow orbit equation.
* `dissipEq_energy_iff_hubble`, `prop_dissip`, `hubble_inequality`, `hubble_inequality_mul`,
  `prop_regdissip`: energy/Hubble dissipation, Hubble inequality, and regular equivalence.

## Source correspondence

* `single.tex` (`sec:models`, lines 665–1077; Propositions
  `eomsingle`, `prop:cO`, `prop:floworbiteq`, `prop:dissip`, `cHineq`, `prop:regdissip`).
-/

public section

namespace Papers.arxiv_2211_10610

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

/-! ### 1. FLRW mini-superspace action and scale factor -/

/-- The FLRW Hubble parameter `H(t) = a'(t) / a(t)`. -/
noncomputable def hubbleParam (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv a t / a t

theorem hubbleParam_def (a : ℝ → ℝ) (t : ℝ) : hubbleParam a t = deriv a t / a t := by rfl

@[simp]
theorem hubbleParam_apply (a : ℝ → ℝ) (t : ℝ) : hubbleParam a t = deriv a t / a t := by rfl

/-- The FLRW mini-superspace Lagrangian `L(t, (N, a, φ), (N', a', φ'))`:
`-3 M² a a'² / N + a³ φ'² / (2 N) - N a³ Φ(φ)`. -/
noncomputable def flrwLagrangian (M : ℝ) (Φ : ℝ → ℝ) :
    ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ :=
  fun _ qd ↦
    -3 * M ^ 2 * qd.1.2.1 * qd.2.2.1 ^ 2 / qd.1.1 +
      qd.1.2.1 ^ 3 * qd.2.2.2 ^ 2 / (2 * qd.1.1) - qd.1.1 * qd.1.2.1 ^ 3 * Φ qd.1.2.2

theorem flrwLagrangian_def (M : ℝ) (Φ : ℝ → ℝ) :
    flrwLagrangian M Φ = fun _ qd ↦
      -3 * M ^ 2 * qd.1.2.1 * qd.2.2.1 ^ 2 / qd.1.1 +
        qd.1.2.1 ^ 3 * qd.2.2.2 ^ 2 / (2 * qd.1.1) - qd.1.1 * qd.1.2.1 ^ 3 * Φ qd.1.2.2 := by rfl

@[simp]
theorem flrwLagrangian_apply (M : ℝ) (Φ : ℝ → ℝ) (t : ℝ) (q dq : ℝ × ℝ × ℝ) :
    flrwLagrangian M Φ t (q, dq) =
      -3 * M ^ 2 * q.2.1 * dq.2.1 ^ 2 / q.1 +
        q.2.1 ^ 3 * dq.2.2 ^ 2 / (2 * q.1) - q.1 * q.2.1 ^ 3 * Φ q.2.2 := by rfl

private noncomputable def flrwProj1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private noncomputable def flrwProj2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def flrwProj3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem hasFDerivAt_flrw_vel (M : ℝ) (Φ : ℝ → ℝ) (s a₀ φ₀ da dφ : ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ flrwLagrangian M Φ s ((1, a₀, φ₀), u))
      ((-6 * M ^ 2 * a₀ * da) • flrwProj2 + (a₀ ^ 3 * dφ) • flrwProj3) (0, da, dφ) := by
  have h2 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1) flrwProj2 (0, da, dφ) :=
    hasFDerivAt_fst.comp (0, da, dφ) hasFDerivAt_snd
  have h3 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2) flrwProj3 (0, da, dφ) :=
    hasFDerivAt_snd.comp (0, da, dφ) hasFDerivAt_snd
  have ht1 := ((h2.pow 2).const_mul (-3 * M ^ 2 * a₀)).mul_const (1 : ℝ)⁻¹
  have ht2 := ((h3.pow 2).const_mul (a₀ ^ 3)).mul_const (2 * 1 : ℝ)⁻¹
  have ht3 := hasFDerivAt_const (𝕜 := ℝ) ((1 : ℝ) * a₀ ^ 3 * Φ φ₀) ((0, da, dφ) : ℝ × ℝ × ℝ)
  have hfun : (fun u : ℝ × ℝ × ℝ ↦ flrwLagrangian M Φ s ((1, a₀, φ₀), u)) = fun u ↦
      (-3 * M ^ 2 * a₀ * u.2.1 ^ 2) * (1 : ℝ)⁻¹ +
        (a₀ ^ 3 * u.2.2 ^ 2) * (2 * 1 : ℝ)⁻¹ - (1 : ℝ) * a₀ ^ 3 * Φ φ₀ := by
    funext u; simp [div_eq_mul_inv]
  rw [hfun]
  refine ((ht1.add ht2).sub ht3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [flrwProj2, flrwProj3]; ring

private theorem hasFDerivAt_flrw_pos (M : ℝ) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    (t a₀ φ₀ da dφ : ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ flrwLagrangian M Φ t (y, (0, da, dφ)))
      ((3 * M ^ 2 * a₀ * da ^ 2 - a₀ ^ 3 * dφ ^ 2 / 2 - a₀ ^ 3 * Φ φ₀) • flrwProj1 +
        (-3 * M ^ 2 * da ^ 2 + 3 * a₀ ^ 2 * dφ ^ 2 / 2 - 3 * a₀ ^ 2 * Φ φ₀) • flrwProj2 +
        (-a₀ ^ 3 * deriv Φ φ₀) • flrwProj3) (1, a₀, φ₀) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.1) flrwProj1 (1, a₀, φ₀) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.2.1) flrwProj2 (1, a₀, φ₀) :=
    hasFDerivAt_fst.comp (1, a₀, φ₀) hasFDerivAt_snd
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.2.2) flrwProj3 (1, a₀, φ₀) :=
    hasFDerivAt_snd.comp (1, a₀, φ₀) hasFDerivAt_snd
  have hΦy : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ Φ y.2.2)
      ((deriv Φ φ₀) • flrwProj3) (1, a₀, φ₀) :=
    (hΦ.contDiff.differentiable (by simp) φ₀).hasDerivAt.comp_hasFDerivAt (1, a₀, φ₀) h3
  have hinv1 := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).comp_hasFDerivAt (1, a₀, φ₀) h1
  have hinv2 := (hasDerivAt_inv (by norm_num : (2 * (1 : ℝ)) ≠ 0)).comp_hasFDerivAt
    (1, a₀, φ₀) (h1.const_mul 2)
  have ht1 := ((h2.const_mul (-3 * M ^ 2)).mul_const (da ^ 2)).mul hinv1
  have ht2 := ((h2.pow 3).mul_const (dφ ^ 2)).mul hinv2
  have hfun : (fun y : ℝ × ℝ × ℝ ↦ flrwLagrangian M Φ t (y, (0, da, dφ))) = fun y ↦
      (-3 * M ^ 2 * y.2.1 * da ^ 2) * (fun z : ℝ ↦ z⁻¹) y.1 +
        (y.2.1 ^ 3 * dφ ^ 2) * (fun z : ℝ ↦ z⁻¹) (2 * y.1) -
        (y.1 * y.2.1 ^ 3) * Φ y.2.2 := by
    funext y; simp [div_eq_mul_inv, mul_assoc]
  rw [hfun]
  refine ((ht1.add ht2).sub ((h1.mul (h2.pow 3)).mul hΦy)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [flrwProj1, flrwProj2, flrwProj3]; ring

private theorem contDiffAt_flrwLagrangian (M : ℝ) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    (t a₀ φ₀ da dφ : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (flrwLagrangian M Φ)) (t, ((1, a₀, φ₀), (0, da, dφ))) := by
  let p : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := (t, ((1, a₀, φ₀), (0, da, dφ)))
  have h1 : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.1.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd.fst
  have h2 : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.1.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd.fst)
  have hda : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd.snd)
  have hdφ : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ z.2.2.2.2) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_snd.snd)
  have hΦc : ContDiffAt ℝ 2 (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ Φ z.2.1.2.2) p :=
    (hΦ.contDiff.of_le (by simp)).contDiffAt.comp p (contDiffAt_snd.snd.comp p contDiffAt_snd.fst)
  have ht1 := (((contDiffAt_const (c := -3 * M ^ 2)).mul h2).mul (hda.pow 2)).div h1
    (by dsimp [p]; norm_num)
  have ht2 := ((h2.pow 3).mul (hdφ.pow 2)).div
    ((contDiffAt_const (c := (2 : ℝ))).mul h1) (by dsimp [p]; norm_num)
  convert (ht1.add ht2).sub ((h1.mul (h2.pow 3)).mul hΦc) using 1
  ext z; simp [Function.uncurry, flrwLagrangian_def]

/-- **Proposition (`single.tex:684–697`, eqs. `eomsingle`, `Hvarphi`)**: When `H > 0`, a `C²`
FLRW mini-superspace configuration `(1, a(t), φ(t))` is a stationary point of the action of
`flrwLagrangian` on `[a, b]` if and only if the Hubble relation `H(t) = (1/3) H(φ(t), φ'(t))` and
the cosmological ODE `φ''(t) + H(φ(t), φ'(t)) φ'(t) + Φ'(φ(t)) = 0` hold on `(a, b)`.
The `a`-component Euler–Lagrange equation follows automatically from the Bianchi identity. -/
theorem flrw_isActionStationary_iff {M : ℝ} (hM : 0 < M) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {a b : ℝ} (hab : a < b) {scaleFactor φ : ℝ → ℝ}
    (hscale_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 scaleFactor t)
    (hφ_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 φ t)
    (hscale_pos : ∀ t ∈ uIcc a b, 0 < scaleFactor t)
    (hH_pos : ∀ t ∈ Ioo a b, 0 < hubbleParam scaleFactor t) :
    TauCeti.IsActionStationary 2 (flrwLagrangian M Φ) (fun t ↦ (1, scaleFactor t, φ t)) a b ↔
      ∀ t ∈ Ioo a b,
        hubbleParam scaleFactor t =
            (1 / 3 : ℝ) * rescaledHubble (rescaledPlanckMass M) Φ (φ t, deriv φ t) ∧
          deriv (deriv φ) t +
              rescaledHubble (rescaledPlanckMass M) Φ (φ t, deriv φ t) * deriv φ t +
              deriv Φ (φ t) = 0 := by
  let M₀ := rescaledPlanckMass M
  let q : ℝ → ℝ × ℝ × ℝ := fun t ↦ (1, scaleFactor t, φ t)
  have hM₀ : 0 < M₀ := by
    rw [show M₀ = M * Real.sqrt (2 / 3) from rescaledPlanckMass_def M]; positivity
  have hM₀_sq : M₀ ^ 2 = (2 / 3 : ℝ) * M ^ 2 := rescaledPlanckMass_sq M
  have h_ders : ∀ t ∈ uIcc a b, HasDerivAt scaleFactor (deriv scaleFactor t) t ∧
      HasDerivAt (deriv scaleFactor) (deriv (deriv scaleFactor) t) t ∧
      HasDerivAt φ (deriv φ t) t ∧ HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t ht ↦
    ⟨((hscale_cd t ht).differentiableAt two_ne_zero).hasDerivAt,
     (((hscale_cd t ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt,
     ((hφ_cd t ht).differentiableAt two_ne_zero).hasDerivAt,
     (((hφ_cd t ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt⟩
  have hq_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 q t := fun t ht ↦
    contDiffAt_const.prodMk ((hscale_cd t ht).prodMk (hφ_cd t ht))
  have hderiv_q : ∀ t ∈ uIcc a b, deriv q t = (0, deriv scaleFactor t, deriv φ t) := fun t ht ↦
    (HasDerivAt.prodMk (hasDerivAt_const t (1 : ℝ))
      (HasDerivAt.prodMk (h_ders t ht).1 (h_ders t ht).2.2.1)).deriv
  have hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2
      (Function.uncurry (flrwLagrangian M Φ)) (t, (q t, deriv q t)) := fun t ht ↦ by
    rw [hderiv_q t ht]
    exact contDiffAt_flrwLagrangian M hΦ t (scaleFactor t) (φ t) (deriv scaleFactor t) (deriv φ t)
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hq_cd hL, uIoo_of_le hab.le]
  let p : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fun s ↦ (-6 * M ^ 2 * scaleFactor s *
    deriv scaleFactor s) • flrwProj2 + (scaleFactor s ^ 3 * deriv φ s) • flrwProj3
  have hp_eq : ∀ t ∈ Ioo a b,
      (fun s ↦ fderiv ℝ (fun u ↦ flrwLagrangian M Φ s (q s, u)) (deriv q s)) =ᶠ[𝓝 t] p := by
    intro t ht; filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hderiv_q s (uIoo_subset_uIcc_self (uIoo_of_le hab.le ▸ hs))]
    exact (hasFDerivAt_flrw_vel M Φ s (scaleFactor s) (φ s)
      (deriv scaleFactor s) (deriv φ s)).fderiv
  have hp_deriv : ∀ t ∈ Ioo a b, HasDerivAt p
      ((-6 * M ^ 2 * (deriv scaleFactor t ^ 2 + scaleFactor t * deriv (deriv scaleFactor) t)) •
          flrwProj2 + (3 * scaleFactor t ^ 2 * deriv scaleFactor t * deriv φ t +
          scaleFactor t ^ 3 * deriv (deriv φ) t) • flrwProj3) t := fun t ht ↦ by
    obtain ⟨hs1, hs2, _, hφ2⟩ := h_ders t (uIoo_subset_uIcc_self (uIoo_of_le hab.le ▸ ht))
    exact ((by convert ((hs1.const_mul (-6 * M ^ 2)).mul hs2) using 1; ring :
      HasDerivAt (fun s ↦ -6 * M ^ 2 * scaleFactor s * deriv scaleFactor s)
        (-6 * M ^ 2 * (deriv scaleFactor t ^ 2 + scaleFactor t * deriv (deriv scaleFactor) t))
        t).smul_const flrwProj2).add (((hs1.pow 3).mul hφ2).smul_const flrwProj3)
  have hF_eq : ∀ t ∈ Ioo a b, fderiv ℝ (fun y ↦ flrwLagrangian M Φ t (y, deriv q t)) (q t) =
      (3 * M ^ 2 * scaleFactor t * deriv scaleFactor t ^ 2 -
        scaleFactor t ^ 3 * deriv φ t ^ 2 / 2 - scaleFactor t ^ 3 * Φ (φ t)) • flrwProj1 +
      (-3 * M ^ 2 * deriv scaleFactor t ^ 2 + 3 * scaleFactor t ^ 2 * deriv φ t ^ 2 / 2 -
        3 * scaleFactor t ^ 2 * Φ (φ t)) • flrwProj2 +
      (-scaleFactor t ^ 3 * deriv Φ (φ t)) • flrwProj3 := fun t ht ↦ by
    rw [hderiv_q t (uIoo_subset_uIcc_self (uIoo_of_le hab.le ▸ ht))]
    exact (hasFDerivAt_flrw_pos M hΦ t (scaleFactor t) (φ t)
      (deriv scaleFactor t) (deriv φ t)).fderiv
  constructor
  · intro hEL t ht
    have hat := hscale_pos t (uIoo_subset_uIcc_self (uIoo_of_le hab.le ▸ ht))
    have heq := ((hp_deriv t ht).congr_of_eventuallyEq (hp_eq t ht)).unique (hEL t ht)
    rw [hF_eq t ht] at heq
    have heq1 := congr_arg (fun f : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ f (1, 0, 0)) heq
    have heq3 := congr_arg (fun f : (ℝ × ℝ × ℝ) →L[ℝ] ℝ ↦ f (0, 0, 1)) heq
    simp only [add_apply, smul_apply, smul_eq_mul, flrwProj1, flrwProj2, flrwProj3,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, mul_zero, mul_one, zero_add, add_zero] at heq1 heq3
    have hN : 3 * M ^ 2 * deriv scaleFactor t ^ 2 =
        scaleFactor t ^ 2 * (deriv φ t ^ 2 / 2 + Φ (φ t)) := by
      apply mul_left_cancel₀ hat.ne'; linear_combination -heq1
    have hH_sq : (3 * hubbleParam scaleFactor t) ^ 2 =
        rescaledHubble M₀ Φ (φ t, deriv φ t) ^ 2 := by
      rw [hubbleParam_apply, rescaledHubble_apply, div_pow,
        Real.sq_sqrt (by linarith [sq_nonneg (deriv φ t), hΦ.pos (φ t)]), hM₀_sq]
      field_simp [hM.ne', hat.ne']; linarith [hN]
    have hH_eq : hubbleParam scaleFactor t =
        (1 / 3 : ℝ) * rescaledHubble (rescaledPlanckMass M) Φ (φ t, deriv φ t) := by
      have hHt := hH_pos t ht
      have := (sq_eq_sq₀ (by positivity) (rescaledHubble_pos hM₀ hΦ.pos _).le).mp hH_sq
      change 3 * hubbleParam scaleFactor t =
        rescaledHubble (rescaledPlanckMass M) Φ (φ t, deriv φ t) at this; linarith
    refine ⟨hH_eq, ?_⟩
    have hφ_eq : 3 * hubbleParam scaleFactor t * deriv φ t + deriv (deriv φ) t =
        -deriv Φ (φ t) := by
      rw [hubbleParam_apply]; field_simp [hat.ne']
      exact mul_left_cancel₀ (pow_ne_zero 2 hat.ne') (by linear_combination heq3)
    rw [hH_eq] at hφ_eq; linarith
  · intro hEOM t ht
    refine ((hp_deriv t ht).congr_of_eventuallyEq (hp_eq t ht)).congr_deriv ?_
    rw [hF_eq t ht]
    have ht' := uIoo_subset_uIcc_self (uIoo_of_le hab.le ▸ ht)
    have hat := hscale_pos t ht'; have hHt := hH_pos t ht
    obtain ⟨hs1, hs2, hφ1, hφ2⟩ := h_ders t ht'
    have hN_on : ∀ s ∈ Ioo a b, 3 * M ^ 2 * hubbleParam scaleFactor s ^ 2 =
        deriv φ s ^ 2 / 2 + Φ (φ s) := fun s hs ↦ by
      have hsq : (3 * hubbleParam scaleFactor s) ^ 2 =
          rescaledHubble M₀ Φ (φ s, deriv φ s) ^ 2 := by rw [(hEOM s hs).1]; ring
      rw [rescaledHubble_apply, div_pow,
        Real.sq_sqrt (by linarith [sq_nonneg (deriv φ s), hΦ.pos (φ s)]), hM₀_sq] at hsq
      field_simp [hM.ne'] at hsq ⊢; linarith
    have hH_d : HasDerivAt (hubbleParam scaleFactor) ((deriv (deriv scaleFactor) t *
        scaleFactor t - deriv scaleFactor t ^ 2) / scaleFactor t ^ 2) t := by
      convert hs2.div hs1 hat.ne' using 1
      · ext s; rfl
      · ring
    have h_diff_N : HasDerivAt (fun s ↦ 3 * M ^ 2 * hubbleParam scaleFactor s ^ 2)
        (6 * M ^ 2 * hubbleParam scaleFactor t * ((deriv (deriv scaleFactor) t * scaleFactor t -
          deriv scaleFactor t ^ 2) / scaleFactor t ^ 2)) t := by
      convert (hH_d.pow 2).const_mul (3 * M ^ 2) using 1; ring
    have h_diff_RHS : HasDerivAt (fun s ↦ deriv φ s ^ 2 / 2 + Φ (φ s))
        (deriv φ t * deriv (deriv φ) t + deriv Φ (φ t) * deriv φ t) t := by
      have hΦd := (hΦ.contDiff.differentiable (by simp) (φ t)).hasDerivAt
      convert (((hφ2.pow 2).mul_const (1 / 2 : ℝ)).add (hΦd.comp t hφ1)) using 1
      · ext s; simp [div_eq_mul_inv]
      · simp; ring
    have hBianchi := (h_diff_N.congr_of_eventuallyEq (EventuallyEq.symm (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hN_on s hs))).unique h_diff_RHS
    have ⟨h1_eq, h2_eq⟩ := hEOM t ht
    have hNt := hN_on t ht; rw [hubbleParam_apply] at hNt
    have hNt' : 3 * M ^ 2 * deriv scaleFactor t ^ 2 =
        scaleFactor t ^ 2 * (deriv φ t ^ 2 / 2 + Φ (φ t)) := by
      rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hat.ne')] at hNt; linarith
    have hc1 : 0 = 3 * M ^ 2 * scaleFactor t * deriv scaleFactor t ^ 2 -
        scaleFactor t ^ 3 * deriv φ t ^ 2 / 2 - scaleFactor t ^ 3 * Φ (φ t) := by
      linear_combination -scaleFactor t * hNt'
    have h3H : rescaledHubble (rescaledPlanckMass M) Φ (φ t, deriv φ t) =
        3 * hubbleParam scaleFactor t := by linarith
    have hc3 : 3 * scaleFactor t ^ 2 * deriv scaleFactor t * deriv φ t +
        scaleFactor t ^ 3 * deriv (deriv φ) t = -scaleFactor t ^ 3 * deriv Φ (φ t) := by
      rw [h3H, hubbleParam_apply] at h2_eq; field_simp [hat.ne'] at h2_eq ⊢; linarith
    have hc2 : -6 * M ^ 2 * (deriv scaleFactor t ^ 2 +
        scaleFactor t * deriv (deriv scaleFactor) t) = -3 * M ^ 2 * deriv scaleFactor t ^ 2 +
          3 * scaleFactor t ^ 2 * deriv φ t ^ 2 / 2 - 3 * scaleFactor t ^ 2 * Φ (φ t) := by
      have hφ_sub : deriv (deriv φ) t + deriv Φ (φ t) =
          -(3 * hubbleParam scaleFactor t * deriv φ t) := by rw [h3H] at h2_eq; linarith
      have hdH : 2 * M ^ 2 * ((deriv (deriv scaleFactor) t * scaleFactor t -
          deriv scaleFactor t ^ 2) / scaleFactor t ^ 2) = -deriv φ t ^ 2 := by
        have hB2 : 6 * M ^ 2 * hubbleParam scaleFactor t * ((deriv (deriv scaleFactor) t *
            scaleFactor t - deriv scaleFactor t ^ 2) / scaleFactor t ^ 2) =
            -(3 * hubbleParam scaleFactor t * deriv φ t ^ 2) := by
          rw [hBianchi]; linear_combination deriv φ t * hφ_sub
        exact mul_left_cancel₀ (show 3 * hubbleParam scaleFactor t ≠ 0 by positivity)
          (by linear_combination hB2)
      have hdH' : 2 * M ^ 2 * (deriv (deriv scaleFactor) t * scaleFactor t -
          deriv scaleFactor t ^ 2) = -(deriv φ t ^ 2 * scaleFactor t ^ 2) := by
        rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hat.ne')] at hdH; linarith
      linear_combination -3 * hNt' - 3 * hdH'
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, flrwProj1, flrwProj2, flrwProj3,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply]
    linear_combination hc1 * v.1 + hc2 * v.2.1 + hc3 * v.2.2

/-- The FLRW scale factor `a(t) = C exp((1/3) ∫_{t₀}^t H_φ(s) ds)` reconstructed from a
cosmological curve (`single.tex:729–731`, eq. `a`). -/
noncomputable def scaleFactorOfCurve (C t₀ M₀ : ℝ) (Φ φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) : ℝ :=
  C * Real.exp ((1 / 3 : ℝ) * ∫ s in t₀..t, rescaledHubble M₀ Φ (phaseLift φ I s))

theorem scaleFactorOfCurve_def (C t₀ M₀ : ℝ) (Φ φ : ℝ → ℝ) (I : Set ℝ) (t : ℝ) :
    scaleFactorOfCurve C t₀ M₀ Φ φ I t =
      C * Real.exp ((1 / 3 : ℝ) * ∫ s in t₀..t, rescaledHubble M₀ Φ (phaseLift φ I s)) := by
  rfl

@[simp]
theorem scaleFactorOfCurve_self (C t₀ M₀ : ℝ) (Φ φ : ℝ → ℝ) (I : Set ℝ) :
    scaleFactorOfCurve C t₀ M₀ Φ φ I t₀ = C := by simp [scaleFactorOfCurve_def]

theorem scaleFactorOfCurve_pos {C : ℝ} (hC : 0 < C) (t₀ M₀ : ℝ) (Φ φ : ℝ → ℝ) (I : Set ℝ)
    (t : ℝ) : 0 < scaleFactorOfCurve C t₀ M₀ Φ φ I t := by
  rw [scaleFactorOfCurve_def]; exact mul_pos hC (Real.exp_pos _)

private theorem integral_hasDerivWithinAt_of_continuousOn_interval {I : Set ℝ}
    (hI : IsNondegInterval I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f s) (f t) I t := by
  have hint : IntervalIntegrable f volume t₀ t :=
    (hf.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  obtain ⟨a, b, htIcc, hsub, hmem⟩ : ∃ a b : ℝ, t ∈ Icc a b ∧ Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t := by
    by_cases hlt : ∃ a ∈ I, a < t
    · obtain ⟨a, ha, hat⟩ := hlt
      by_cases hgt : ∃ b ∈ I, t < b
      · obtain ⟨b, hb, htb⟩ := hgt
        exact ⟨a, b, ⟨hat.le, htb.le⟩, hI.ordConnected.out ha hb, mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (Ioo_mem_nhds hat htb) Ioo_subset_Icc_self)⟩
      · push Not at hgt
        exact ⟨a, t, ⟨hat.le, le_rfl⟩, hI.ordConnected.out ha ht, mem_nhdsWithin.mpr
          ⟨Ioi a, isOpen_Ioi, hat, fun u ⟨hua, huI⟩ ↦ ⟨hua.le, hgt u huI⟩⟩⟩
    · push Not at hlt
      obtain ⟨b, hb, htb⟩ := hI.nontrivial.exists_ne t
      have htb' : t < b := lt_of_le_of_ne (hlt b hb) htb.symm
      exact ⟨t, b, ⟨le_rfl, htb'.le⟩, hI.ordConnected.out ht hb, mem_nhdsWithin.mpr
        ⟨Iio b, isOpen_Iio, htb', fun u ⟨hub, huI⟩ ↦ ⟨hlt u huI, hub.le⟩⟩⟩
  have : Fact (t ∈ Icc a b) := ⟨htIcc⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right hint
    ⟨Icc a b, self_mem_nhdsWithin, (hf.mono hsub).aestronglyMeasurable measurableSet_Icc⟩
    ((hf.mono hsub) t htIcc)).mono_of_mem_nhdsWithin hmem

/-- The scale factor `scaleFactorOfCurve` satisfies the ODE `a'(t) / a(t) = (1/3) H_φ(t)` along
the curve's domain interval `I` (`single.tex:725–731`). -/
theorem hasDerivWithinAt_scaleFactorOfCurve (C M₀ : ℝ) {Φ φ : ℝ → ℝ} {I : Set ℝ}
    (hI : IsNondegInterval I) (hΦ : Continuous Φ) (hφ : ContDiffOn ℝ 1 φ I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivWithinAt (scaleFactorOfCurve C t₀ M₀ Φ φ I)
      ((1 / 3 : ℝ) * rescaledHubble M₀ Φ (phaseLift φ I t) *
        scaleFactorOfCurve C t₀ M₀ Φ φ I t) I t := by
  have hlift : ContinuousOn (phaseLift φ I) I := by
    rw [phaseLift_def]
    exact hφ.continuousOn.prodMk (hφ.continuousOn_derivWithin hI.uniqueDiffOn le_rfl)
  have hH : Continuous (rescaledHubble M₀ Φ) := by
    rw [show rescaledHubble M₀ Φ = fun p ↦ Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀ from
      funext (rescaledHubble_def M₀ Φ)]
    exact ((continuous_snd.pow 2).add (continuous_const.mul
      (hΦ.comp continuous_fst))).sqrt.div_const _
  convert (((integral_hasDerivWithinAt_of_continuousOn_interval hI
    (hH.comp_continuousOn hlift) ht₀ ht).const_mul (1 / 3 : ℝ)).exp).const_mul C using 1
  · ext u; simp [scaleFactorOfCurve_def]
  · simp [scaleFactorOfCurve_def]; ring

theorem derivWithin_div_scaleFactorOfCurve {C : ℝ} (hC : C ≠ 0) (M₀ : ℝ)
    {Φ φ : ℝ → ℝ} {I : Set ℝ} (hI : IsNondegInterval I) (hΦ : Continuous Φ)
    (hφ : ContDiffOn ℝ 1 φ I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    derivWithin (scaleFactorOfCurve C t₀ M₀ Φ φ I) I t /
        scaleFactorOfCurve C t₀ M₀ Φ φ I t =
      (1 / 3 : ℝ) * rescaledHubble M₀ Φ (phaseLift φ I t) := by
  rw [(hasDerivWithinAt_scaleFactorOfCurve C M₀ hI hΦ hφ ht₀ ht).derivWithin
    (hI.uniqueDiffOn t ht)]
  have ha : scaleFactorOfCurve C t₀ M₀ Φ φ I t ≠ 0 := by
    rw [scaleFactorOfCurve_def]; exact mul_ne_zero hC (Real.exp_ne_zero _)
  field_simp [ha]

/-! ### 2. Translation invariance, phase-space lift, ODE uniqueness, and singular times -/

private theorem derivWithin_const_of_eqOn {I : Set ℝ} (hI : IsNondegInterval I) {φ : ℝ → ℝ}
    {c : ℝ} (hc : EqOn φ (fun _ ↦ c) I) {t : ℝ} (ht : t ∈ I) : derivWithin φ I t = 0 :=
  ((hasDerivWithinAt_const t I c).congr (fun _ hs ↦ hc hs) (hc ht)).derivWithin
    (hI.uniqueDiffOn t ht)

private theorem derivWithin_translate_eq {I : Set ℝ} (hI : IsNondegInterval I) (φ : ℝ → ℝ)
    (T : ℝ) {t : ℝ} (ht : t ∈ (fun s ↦ s - T) '' I) (hφ : DifferentiableOn ℝ φ I) :
    derivWithin (fun s ↦ φ (s + T)) ((fun s ↦ s - T) '' I) t = derivWithin φ I (t + T) := by
  have hmap : MapsTo (fun s ↦ s + T) ((fun s ↦ s - T) '' I) I := by
    rintro _ ⟨s, hs, rfl⟩; simpa using hs
  have hcomp := (hφ (t + T) (hmap ht)).hasDerivWithinAt.comp t
    ((hasDerivWithinAt_id t _).add_const T) hmap
  simpa [Function.comp_def] using hcomp.derivWithin ((hI.translate T).uniqueDiffOn t ht)

/-- Translation invariance of the cosmological ODE (`single.tex:742–747`). -/
theorem isCosmoCurve_translate_iff (M₀ : ℝ) (Φ : ℝ → ℝ) {I : Set ℝ} (φ : ℝ → ℝ) (T : ℝ) :
    IsCosmoCurve M₀ Φ ((fun s ↦ s - T) '' I) (fun t ↦ φ (t + T)) ↔ IsCosmoCurve M₀ Φ I φ := by
  have fwd : ∀ (J : Set ℝ) (ψ : ℝ → ℝ) (S : ℝ), IsCosmoCurve M₀ Φ J ψ →
      IsCosmoCurve M₀ Φ ((fun s ↦ s - S) '' J) (fun t ↦ ψ (t + S)) := by
    intro J ψ S hJψ
    rcases (isCosmoCurve_def M₀ Φ J ψ).mp hJψ with ⟨hJ, hψ, heq⟩
    have hmap : MapsTo (fun s ↦ s + S) ((fun s ↦ s - S) '' J) J := by
      rintro _ ⟨s, hs, rfl⟩; simpa using hs
    have hψd : DifferentiableOn ℝ ψ J := hψ.differentiableOn (by simp)
    have hψ'd : DifferentiableOn ℝ (derivWithin ψ J) J :=
      (hψ.derivWithin (m := ∞) hJ.uniqueDiffOn (by simp)).differentiableOn (by simp)
    refine (isCosmoCurve_def M₀ Φ _ _).mpr ⟨hJ.translate S,
      hψ.comp (contDiff_id.add contDiff_const).contDiffOn hmap, fun t ht ↦ ?_⟩
    have hd_eq : EqOn (derivWithin (fun s ↦ ψ (s + S)) ((fun s ↦ s - S) '' J))
        (fun s ↦ derivWithin ψ J (s + S)) ((fun s ↦ s - S) '' J) :=
      fun s hs ↦ derivWithin_translate_eq hJ ψ S hs hψd
    rw [hd_eq ht, derivWithin_congr hd_eq (hd_eq ht),
      derivWithin_translate_eq hJ (derivWithin ψ J) S ht hψ'd]
    exact heq (t + S) (hmap ht)
  refine ⟨fun h ↦ ?_, fwd I φ T⟩
  have hback := fwd _ _ (-T) h
  have hset : (fun s ↦ s - (-T)) '' ((fun s ↦ s - T) '' I) = I :=
    ext fun x ↦ ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs,
      fun hx ↦ ⟨x - T, ⟨x, hx, rfl⟩, by ring⟩⟩
  rwa [hset, show (fun t ↦ (fun s ↦ φ (s + T)) (t + -T)) = φ by ext t; simp] at hback

theorem isCosmoCurve_translate (M₀ : ℝ) (Φ : ℝ → ℝ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) (T : ℝ) :
    IsCosmoCurve M₀ Φ ((fun s ↦ s - T) '' I) (fun t ↦ φ (t + T)) :=
  (isCosmoCurve_translate_iff M₀ Φ φ T).mpr h

theorem isCosmoCurve_smoothCurve_translate (M₀ : ℝ) (Φ : ℝ → ℝ) {γ : SmoothCurve}
    (h : IsCosmoCurve M₀ Φ γ.interval γ) (T : ℝ) :
    IsCosmoCurve M₀ Φ (γ.translate T).interval (γ.translate T) := by
  rcases (isCosmoCurve_def M₀ Φ _ _).mp (isCosmoCurve_translate M₀ Φ h T) with ⟨_, _, heq'⟩
  let J := (γ.translate T).interval
  have hJ : J = (fun s ↦ s - T) '' γ.interval := SmoothCurve.translate_interval T γ
  have h_eq : EqOn (γ.translate T) (fun t ↦ γ (t + T)) J := fun _ ht ↦
    SmoothCurve.translate_apply T γ ht
  have hd_eq : EqOn (derivWithin (γ.translate T) J)
      (derivWithin (fun t ↦ γ (t + T)) J) J := fun _ ht ↦ derivWithin_congr h_eq (h_eq ht)
  refine (isCosmoCurve_def M₀ Φ _ _).mpr
    ⟨(SmoothCurve.translate_interval T γ).symm ▸ γ.nondeg.translate T,
      (γ.translate T).smooth, fun t ht ↦ ?_⟩
  change derivWithin (derivWithin (γ.translate T) J) J t +
      rescaledHubble M₀ Φ (γ.translate T t, derivWithin (γ.translate T) J t) *
        derivWithin (γ.translate T) J t + deriv Φ (γ.translate T t) = 0
  rw [derivWithin_congr hd_eq (hd_eq ht), hd_eq ht, h_eq ht, hJ]; exact heq' t (hJ ▸ ht)

/-- Every cosmological `SmoothCurve` admits a pointed translate (`single.tex:746–747`). -/
theorem exists_pointed_translate (M₀ : ℝ) (Φ : ℝ → ℝ) {γ : SmoothCurve}
    (h : IsCosmoCurve M₀ Φ γ.interval γ) :
    ∃ T : ℝ, (γ.translate T).IsPointed ∧
      IsCosmoCurve M₀ Φ (γ.translate T).interval (γ.translate T) := by
  obtain ⟨t₀, ht₀⟩ := γ.nondeg.nonempty
  exact ⟨t₀, (SmoothCurve.isPointed_def _).mpr ((SmoothCurve.translate_interval t₀ γ).symm ▸
    ⟨t₀, ht₀, sub_self t₀⟩), isCosmoCurve_smoothCurve_translate M₀ Φ h t₀⟩

/-- Equivalence between cosmological curves and cosmological flow curves via canonical phase-space
lifting (`single.tex:780–790`, `820–829`). -/
theorem isCosmoCurve_iff_isCosmoFlowCurve (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    IsCosmoCurve M₀ Φ I φ ↔ IsCosmoFlowCurve M₀ Φ I (phaseLift φ I) := by
  rw [isCosmoCurve_def, isCosmoFlowCurve_def]
  constructor
  · rintro ⟨hI, hφ, heq⟩
    have hφ' := hφ.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
    refine ⟨hI, (by rw [phaseLift_def]; exact hφ.prodMk hφ'), fun t ht ↦ ?_⟩
    have h1 := (hφ.differentiableOn (by simp) t ht).hasDerivWithinAt
    have h2 := (hφ'.differentiableOn (by simp) t ht).hasDerivWithinAt
    rw [show derivWithin (derivWithin φ I) I t = -rescaledHubble M₀ Φ
      (φ t, derivWithin φ I t) * derivWithin φ I t - deriv Φ (φ t) by linarith [heq t ht] ] at h2
    have hprod := h1.prodMk h2
    rw [(phaseLift_def φ I).symm, ← phaseLift_apply φ I t] at hprod
    simpa only [phaseLift_apply, cosmoVectorField_apply] using hprod
  · rintro ⟨hI, hlift, hflow⟩
    have hφ : ContDiffOn ℝ ∞ φ I := by
      have hf := contDiffOn_fst.comp hlift (mapsTo_univ _ _)
      have hfst : Prod.fst ∘ phaseLift φ I = φ := by
        ext t; rw [Function.comp_apply, phaseLift_apply]
      rwa [hfst] at hf
    refine ⟨hI, hφ, fun t ht ↦ ?_⟩
    have h2 := hasFDerivAt_snd.comp_hasDerivWithinAt t (hflow t ht)
    rw [show Prod.snd ∘ phaseLift φ I = derivWithin φ I by
      ext s; rw [Function.comp_apply, phaseLift_apply], phaseLift_apply,
      cosmoVectorField_apply] at h2
    change HasDerivWithinAt (derivWithin φ I) (-rescaledHubble M₀ Φ
      (φ t, derivWithin φ I t) * derivWithin φ I t - deriv Φ (φ t)) I t at h2
    rw [h2.derivWithin (hI.uniqueDiffOn t ht)]; ring

/-- Projection of a cosmological flow curve `γ` onto position `π₁ ∘ γ` yields a cosmological curve
whose canonical phase-space lift agrees with `γ` on `I` (`single.tex:822–829`). -/
theorem isCosmoFlowCurve_proj {M₀ : ℝ} {Φ : ℝ → ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCosmoFlowCurve M₀ Φ I γ) :
    IsCosmoCurve M₀ Φ I (Prod.fst ∘ γ) ∧ EqOn (phaseLift (Prod.fst ∘ γ) I) γ I := by
  rcases (isCosmoFlowCurve_def M₀ Φ I γ).mp hγ with ⟨hI, hcd, hflow⟩
  have hlift_eq : EqOn (phaseLift (Prod.fst ∘ γ) I) γ I := fun t ht ↦ by
    have hd1 : derivWithin (Prod.fst ∘ γ) I t = (γ t).2 := by
      simpa [cosmoVectorField_def] using
        (hasFDerivAt_fst.comp_hasDerivWithinAt t (hflow t ht)).derivWithin (hI.uniqueDiffOn t ht)
    rw [phaseLift_apply]; exact Prod.ext rfl hd1
  refine ⟨(isCosmoCurve_def M₀ Φ I (Prod.fst ∘ γ)).mpr
      ⟨hI, contDiffOn_fst.comp hcd (mapsTo_univ _ _), fun t ht ↦ ?_⟩, hlift_eq⟩
  have hd_eq : EqOn (derivWithin (Prod.fst ∘ γ) I) (Prod.snd ∘ γ) I := fun s hs ↦ by
    have := congr_arg Prod.snd (hlift_eq hs); rwa [phaseLift_apply] at this
  have hd2 : derivWithin (Prod.snd ∘ γ) I t =
      -rescaledHubble M₀ Φ (γ t) * (γ t).2 - deriv Φ (γ t).1 := by
    simpa [cosmoVectorField_def] using
      (hasFDerivAt_snd.comp_hasDerivWithinAt t (hflow t ht)).derivWithin (hI.uniqueDiffOn t ht)
  rw [derivWithin_congr hd_eq (hd_eq ht), hd2, hd_eq ht]; simp [rescaledHubble_def]; ring

/-- Zeros of the cosmological vector field `S` are precisely trivial lifts `(x, 0)` of critical
points of `Φ` (`single.tex:806–808`). -/
theorem cosmoVectorField_eq_zero_iff (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    cosmoVectorField M₀ Φ (x, v) = 0 ↔ v = 0 ∧ x ∈ critSet Φ := by
  rw [cosmoVectorField_apply, Prod.ext_iff, mem_critSet_iff]
  exact ⟨fun ⟨hv, h2⟩ ↦ by subst hv; exact ⟨rfl, by simpa using h2⟩,
    fun ⟨hv, hx⟩ ↦ by simp [hv, hx]⟩

/-- Smoothness of the cosmological semispray vector field `S` on `ℝ²`. -/
theorem contDiff_cosmoVectorField {M₀ : ℝ} (_hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) : ContDiff ℝ ∞ (cosmoVectorField M₀ Φ) := by
  have hS_eq : cosmoVectorField M₀ Φ = fun p : ℝ × ℝ ↦
      (p.2, -(Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀) * p.2 - deriv Φ p.1) := by
    funext p; rw [cosmoVectorField_def, rescaledHubble_def]
  rw [hS_eq]
  have harg := (contDiff_snd.pow 2).add
    ((contDiff_const (c := (2 : ℝ))).mul (hΦ.contDiff.comp contDiff_fst))
  have hsqrt := harg.sqrt fun p ↦ ne_of_gt (by dsimp; linarith [sq_nonneg p.2, hΦ.pos p.1])
  exact contDiff_snd.prodMk (((hsqrt.div_const M₀).neg.mul contDiff_snd).sub
    (((contDiff_infty_iff_deriv.mp hΦ.contDiff).2).comp contDiff_fst))

private theorem lipschitzOnWith_cosmoVectorField_closedBall {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (cosmoVectorField M₀ Φ) (Metric.closedBall (0 : ℝ × ℝ) R) := by
  by_cases hne : (Metric.closedBall (0 : ℝ × ℝ) R).Nonempty
  · have hS1 : ContDiff ℝ 1 (cosmoVectorField M₀ Φ) :=
      (contDiff_cosmoVectorField hM₀ hΦ).of_le (by simp)
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ ‖fderiv ℝ (cosmoVectorField M₀ Φ) p‖₊) := by
      obtain ⟨f', hf'_cont, hf'⟩ := contDiff_one_iff_hasFDerivAt.mp hS1
      rw [show fderiv ℝ (cosmoVectorField M₀ Φ) = f' from funext fun p ↦ (hf' p).fderiv]
      exact hf'_cont.nnNorm
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMaxOn
      hne hcont_fd.continuousOn
    exact ⟨‖fderiv ℝ (cosmoVectorField M₀ Φ) p₀‖₊,
      (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun p _ ↦ hS1.differentiable one_ne_zero p) (fun _ hp ↦ hp₀ hp)⟩
  · exact ⟨0, (Set.not_nonempty_iff_eq_empty.mp hne) ▸ lipschitzOnWith_empty _ _⟩

/-- Uniqueness of cosmological flow curves on any non-degenerate interval via Picard–Lindelöf
uniqueness (`ODE_solution_unique_of_mem_Icc_right`/`_left`). -/
theorem cosmoFlowCurve_unique_on {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : IsCosmoFlowCurve M₀ Φ I γ₁) (h₂ : IsCosmoFlowCurve M₀ Φ I γ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (heq : γ₁ t₀ = γ₂ t₀) : EqOn γ₁ γ₂ I := by
  rcases (isCosmoFlowCurve_def M₀ Φ I γ₁).mp h₁ with ⟨hI, hcd₁, hfl₁⟩
  rcases (isCosmoFlowCurve_def M₀ Φ I γ₂).mp h₂ with ⟨_, hcd₂, hfl₂⟩
  have hRK : ∀ a b : ℝ, a ∈ I → b ∈ I →
      ∃ K : ℝ≥0, ∃ R : ℝ, (∀ s ∈ Icc a b, γ₁ s ∈ Metric.closedBall (0 : ℝ × ℝ) R ∧
        γ₂ s ∈ Metric.closedBall (0 : ℝ × ℝ) R) ∧
      LipschitzOnWith K (cosmoVectorField M₀ Φ) (Metric.closedBall (0 : ℝ × ℝ) R) := by
    intro a b ha hb; have hsub := hI.ordConnected.out ha hb
    obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn (hcd₁.continuousOn.mono hsub)).union
      (isCompact_Icc.image_of_continuousOn
        (hcd₂.continuousOn.mono hsub))).isBounded.subset_closedBall (0 : ℝ × ℝ)
    obtain ⟨K, hLip⟩ := lipschitzOnWith_cosmoVectorField_closedBall hM₀ hΦ R
    exact ⟨K, R, fun s hs ↦ ⟨hR (Or.inl ⟨s, hs, rfl⟩), hR (Or.inr ⟨s, hs, rfl⟩)⟩, hLip⟩
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · obtain ⟨K, R, hbd, hLip⟩ := hRK t t₀ ht ht₀; have hsub := hI.ordConnected.out ht ht₀
    have hd : ∀ {γ}, (∀ s ∈ I, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ s)) I s) →
        ∀ s ∈ Ioc t t₀, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ s)) (Iic s) s :=
      fun hfl s hs ↦ (hfl s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi t, isOpen_Ioi, hs.1, fun _ h ↦ hsub ⟨h.1.le, h.2.trans hs.2⟩⟩)
    exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hLip) (hcd₁.continuousOn.mono hsub)
      (hd hfl₁) (fun s hs ↦ (hbd s (Ioc_subset_Icc_self hs)).1) (hcd₂.continuousOn.mono hsub)
      (hd hfl₂) (fun s hs ↦ (hbd s (Ioc_subset_Icc_self hs)).2) heq (left_mem_Icc.mpr hlt.le)
  · exact heq
  · obtain ⟨K, R, hbd, hLip⟩ := hRK t₀ t ht₀ ht; have hsub := hI.ordConnected.out ht₀ ht
    have hd : ∀ {γ}, (∀ s ∈ I, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ s)) I s) →
        ∀ s ∈ Ico t₀ t, HasDerivWithinAt γ (cosmoVectorField M₀ Φ (γ s)) (Ici s) s :=
      fun hfl s hs ↦ (hfl s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, hs.2, fun _ h ↦ hsub ⟨hs.1.trans h.2, h.1.le⟩⟩)
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) (hcd₁.continuousOn.mono hsub)
      (hd hfl₁) (fun s hs ↦ (hbd s (Ico_subset_Icc_self hs)).1) (hcd₂.continuousOn.mono hsub)
      (hd hfl₂) (fun s hs ↦ (hbd s (Ico_subset_Icc_self hs)).2) heq (right_mem_Icc.mpr hgt.le)

/-- Uniqueness of cosmological curves on a non-degenerate interval determined by
`(φ(t₀), φ'(t₀))`. -/
theorem cosmoCurve_unique_on {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsCosmoCurve M₀ Φ I φ₁) (h₂ : IsCosmoCurve M₀ Φ I φ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hval : φ₁ t₀ = φ₂ t₀)
    (hder : derivWithin φ₁ I t₀ = derivWithin φ₂ I t₀) : EqOn φ₁ φ₂ I := by
  have hlift := cosmoFlowCurve_unique_on hM₀ hΦ
    ((isCosmoCurve_iff_isCosmoFlowCurve M₀ Φ I φ₁).mp h₁)
    ((isCosmoCurve_iff_isCosmoFlowCurve M₀ Φ I φ₂).mp h₂) ht₀
    (by simp only [phaseLift_apply, hval, hder])
  exact fun t ht ↦ by simpa only [phaseLift_apply] using congr_arg Prod.fst (hlift ht)

private theorem isCosmoCurve_const_of_mem_critSet (M₀ : ℝ) (Φ : ℝ → ℝ) {I : Set ℝ}
    (hI : IsNondegInterval I) {c : ℝ} (hc : c ∈ critSet Φ) :
    IsCosmoCurve M₀ Φ I (fun _ ↦ c) := by
  have hd1 : ∀ t ∈ I, derivWithin (fun _ : ℝ ↦ c) I t = 0 := fun _ ht ↦
    derivWithin_const_of_eqOn hI (fun _ _ ↦ rfl) ht
  refine (isCosmoCurve_def M₀ Φ I _).mpr ⟨hI, contDiffOn_const, fun t ht ↦ ?_⟩
  rw [hd1 t ht, derivWithin_const_of_eqOn hI hd1 ht, (mem_critSet_iff Φ c).mp hc]; ring

/-- **Constant cosmological curves (`single.tex:769–776`)**: A cosmological curve is constant on
`I` iff its image is a singleton `{c}` for a critical point `c ∈ Crit Φ`. -/
theorem isCosmoCurve_const_iff_image_eq_singleton_critSet {M₀ : ℝ} {Φ : ℝ → ℝ}
    {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ) :
    (∃ c, ∀ t ∈ I, φ t = c) ↔ ∃ c ∈ critSet Φ, φ '' I = {c} := by
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, _, heq⟩
  constructor
  · rintro ⟨c, hc⟩
    have hd1 : ∀ t ∈ I, derivWithin φ I t = 0 := fun _ ht ↦ derivWithin_const_of_eqOn hI hc ht
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    have hcrit : c ∈ critSet Φ := (mem_critSet_iff Φ c).mpr <| by
      have := heq t₀ ht₀
      rw [hc t₀ ht₀, hd1 t₀ ht₀, derivWithin_const_of_eqOn hI hd1 ht₀] at this; linarith
    exact ⟨c, hcrit, Subset.antisymm (fun _ ⟨t, ht, hxt⟩ ↦ hxt ▸ hc t ht)
      fun _ hx ↦ ⟨t₀, ht₀, by rw [mem_singleton_iff.mp hx, hc t₀ ht₀]⟩⟩
  · rintro ⟨c, _, himg⟩; exact ⟨c, fun t ht ↦ mem_singleton_iff.mp (himg ▸ ⟨t, ht, rfl⟩)⟩

/-- **Constant cosmological curves (`single.tex:769–776`)**: A cosmological curve is constant on
`I` iff `I_sing ∩ I_crit ≠ ∅`. -/
theorem isCosmoCurve_const_iff_exists_mem_singular_inter_critical {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) :
    (∃ c, ∀ t ∈ I, φ t = c) ↔ ∃ t ∈ I, t ∈ singularTimes φ I ∩ criticalTimes Φ φ I := by
  have hI : IsNondegInterval I := (isCosmoCurve_def M₀ Φ I φ).mp h |>.1
  constructor
  · intro hc
    obtain ⟨c, hcrit, himg⟩ := (isCosmoCurve_const_iff_image_eq_singleton_critSet h).mp hc
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    have hval : EqOn φ (fun _ ↦ c) I := fun t ht ↦ mem_singleton_iff.mp (himg ▸ ⟨t, ht, rfl⟩)
    exact ⟨t₀, ht₀, (mem_singularTimes_iff φ I t₀).mpr
      ⟨ht₀, derivWithin_const_of_eqOn hI hval ht₀⟩,
      (mem_criticalTimes_iff Φ φ I t₀).mpr ⟨ht₀, hval ht₀ ▸ hcrit⟩⟩
  · rintro ⟨t₀, ht₀, hsing, hcrit⟩
    have hd := ((mem_singularTimes_iff φ I t₀).mp hsing).2.trans
      (derivWithin_const_of_eqOn hI (φ := fun _ ↦ φ t₀) (c := φ t₀) (fun _ _ ↦ rfl) ht₀).symm
    exact ⟨φ t₀, fun t ht ↦ cosmoCurve_unique_on hM₀ hΦ h
      (isCosmoCurve_const_of_mem_critSet M₀ Φ hI
        ((mem_criticalTimes_iff Φ φ I t₀).mp hcrit).2) ht₀ rfl hd ht⟩

/-- For a non-constant cosmological curve, `I_sing ∩ I_crit = ∅` (`single.tex:773–776`). -/
theorem singularTimes_inter_criticalTimes_eq_empty {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) (hnc : ¬ ∃ c, ∀ t ∈ I, φ t = c) :
    singularTimes φ I ∩ criticalTimes Φ φ I = ∅ := by
  ext t; simp only [mem_empty_iff_false, iff_false]; intro ht
  exact hnc ((isCosmoCurve_const_iff_exists_mem_singular_inter_critical hM₀ hΦ h).mpr
    ⟨t, ((mem_singularTimes_iff φ I t).mp ht.1).1, ht⟩)

/-- Characterization of constant cosmological flow curves (`single.tex:808–815`). -/
theorem isCosmoFlowCurve_const_iff {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCosmoFlowCurve M₀ Φ I γ) :
    ((∃ p, ∀ t ∈ I, γ t = p) ↔ ∃ x ∈ critSet Φ, γ '' I = {(x, 0)}) ∧
      ((∃ p, ∀ t ∈ I, γ t = p) ↔ ∃ t ∈ I, (γ t).2 = 0 ∧ (γ t).1 ∈ critSet Φ) := by
  obtain ⟨hφ, hlift⟩ := isCosmoFlowCurve_proj hγ
  have hI := ((isCosmoCurve_def M₀ Φ I (Prod.fst ∘ γ)).mp hφ).1
  have hc_iff : (∃ p, ∀ t ∈ I, γ t = p) ↔ ∃ c, ∀ t ∈ I, (Prod.fst ∘ γ) t = c :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, fun t ht ↦ congr_arg Prod.fst (hp t ht)⟩, fun ⟨c, hc⟩ ↦
      ⟨(c, 0), fun t ht ↦ by
        rw [← hlift ht, phaseLift_apply, hc t ht, derivWithin_const_of_eqOn hI hc ht]⟩⟩
  have h1 : (∃ p, ∀ t ∈ I, γ t = p) ↔ ∃ x ∈ critSet Φ, γ '' I = {(x, 0)} := by
    rw [hc_iff, isCosmoCurve_const_iff_image_eq_singleton_critSet hφ]
    obtain ⟨t₀, ht₀⟩ := hI.nonempty
    constructor
    · rintro ⟨x, hx, himg⟩
      have hall : EqOn (Prod.fst ∘ γ) (fun _ ↦ x) I :=
        fun s hs ↦ mem_singleton_iff.mp (himg ▸ ⟨s, hs, rfl⟩)
      have hγ_eq : ∀ t ∈ I, γ t = (x, 0) := fun t ht ↦ by
        rw [← hlift ht, phaseLift_apply, hall ht, derivWithin_const_of_eqOn hI hall ht]
      exact ⟨x, hx, Subset.antisymm (fun _ ⟨t, ht, hpt⟩ ↦ hpt ▸ hγ_eq t ht)
        fun _ hpt ↦ ⟨t₀, ht₀, (hγ_eq t₀ ht₀).trans (mem_singleton_iff.mp hpt).symm⟩⟩
    · rintro ⟨x, hx, himg⟩
      have hγ_eq : ∀ t ∈ I, γ t = (x, 0) := fun t ht ↦ mem_singleton_iff.mp (himg ▸ ⟨t, ht, rfl⟩)
      exact ⟨x, hx, Subset.antisymm (fun _ ⟨t, ht, hxt⟩ ↦ hxt ▸ congr_arg Prod.fst (hγ_eq t ht))
        fun _ hpt ↦ ⟨t₀, ht₀, by rw [mem_singleton_iff.mp hpt, Function.comp_apply,
          congr_arg Prod.fst (hγ_eq t₀ ht₀)]⟩⟩
  have h2 : (∃ p, ∀ t ∈ I, γ t = p) ↔ ∃ t ∈ I, (γ t).2 = 0 ∧ (γ t).1 ∈ critSet Φ := by
    rw [hc_iff, isCosmoCurve_const_iff_exists_mem_singular_inter_critical hM₀ hΦ hφ]
    have hsn : ∀ t ∈ I, (γ t).2 = derivWithin (Prod.fst ∘ γ) I t := fun t ht ↦ by
      have := (congr_arg Prod.snd (hlift ht)).symm; rwa [phaseLift_apply] at this
    exact ⟨fun ⟨t, ht, hA, hB⟩ ↦ ⟨t, ht, (hsn t ht).trans ((mem_singularTimes_iff _ I t).mp hA).2,
      ((mem_criticalTimes_iff Φ _ I t).mp hB).2⟩, fun ⟨t, ht, hA, hB⟩ ↦
      ⟨t, ht, (mem_singularTimes_iff _ I t).mpr ⟨ht, (hsn t ht).symm.trans hA⟩,
        (mem_criticalTimes_iff Φ _ I t).mpr ⟨ht, hB⟩⟩⟩
  exact ⟨h1, h2⟩

theorem secondDeriv_eq_neg_deriv_potential_of_mem_singularTimes (M₀ : ℝ) (Φ : ℝ → ℝ)
    {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ) {t : ℝ}
    (ht : t ∈ singularTimes φ I) : derivWithin (derivWithin φ I) I t = -deriv Φ (φ t) := by
  rw [mem_singularTimes_iff] at ht
  have heq := ((isCosmoCurve_def M₀ Φ I φ).mp h).2.2 t ht.1
  rw [ht.2, mul_zero, add_zero] at heq; linarith

/-- Every singular time of a non-constant cosmological curve is isolated (`single.tex:756`). -/
theorem exists_ball_inter_singularTimes_eq_singleton {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) (hnc : ¬ ∃ c, ∀ t ∈ I, φ t = c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ singularTimes φ I) :
    ∃ r > 0, Metric.ball t₀ r ∩ singularTimes φ I = {t₀} := by
  have ht₀_mem := (mem_singularTimes_iff φ I t₀).mp ht₀
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, hφ, _⟩
  have hd_ne : derivWithin (derivWithin φ I) I t₀ ≠ 0 := by
    rw [secondDeriv_eq_neg_deriv_potential_of_mem_singularTimes M₀ Φ h ht₀]
    intro hzero
    have hmem : t₀ ∈ singularTimes φ I ∩ criticalTimes Φ φ I :=
      ⟨ht₀, (mem_criticalTimes_iff Φ φ I t₀).mpr
        ⟨ht₀_mem.1, (mem_critSet_iff Φ (φ t₀)).mpr (by linarith)⟩⟩
    rw [singularTimes_inter_criticalTimes_eq_empty hM₀ hΦ h hnc] at hmem; exact hmem
  have hderiv := ((hφ.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn (by simp)
    t₀ ht₀_mem.1).hasDerivWithinAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hderiv.eventually_ne (c := 0) hd_ne)
  refine ⟨r, hr, Subset.antisymm (fun t ⟨htb, hts⟩ ↦ by
    by_contra hne; have hts' := (mem_singularTimes_iff φ I t).mp hts
    exact hball ⟨htb, hts'.1, hne⟩ hts'.2) fun t ht ↦ ?_⟩
  rw [mem_singleton_iff.mp ht]; exact ⟨Metric.mem_ball_self hr, ht₀⟩

/-- The singular time set `I_sing` of a non-constant cosmological curve is at most countable
(`single.tex:756–757`). -/
theorem countable_singularTimes {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) (hnc : ¬ ∃ c, ∀ t ∈ I, φ t = c) :
    (singularTimes φ I).Countable := by
  classical
  choose r hr_pos hr_iso using fun (t : singularTimes φ I) ↦
    exists_ball_inter_singularTimes_eq_singleton hM₀ hΦ h hnc t.2
  let U : ℝ → Set ℝ := fun t ↦
    if ht : t ∈ singularTimes φ I then Metric.ball t (r ⟨t, ht⟩ / 2) else ∅
  have hdisj : (singularTimes φ I).PairwiseDisjoint U := fun t₁ ht₁ t₂ ht₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
    simp only [U, dite_eq_left ht₁, dite_eq_left ht₂, Metric.mem_ball] at hz₁ hz₂
    have htri := dist_triangle t₁ z t₂; have hcomm := dist_comm t₁ t₂
    rw [dist_comm z t₁] at hz₁
    rcases lt_or_ge (r ⟨t₁, ht₁⟩) (r ⟨t₂, ht₂⟩) with hlt | hle
    · have hmem : t₁ ∈ Metric.ball t₂ (r ⟨t₂, ht₂⟩) ∩ singularTimes φ I :=
        ⟨by rw [Metric.mem_ball, dist_comm]; linarith, ht₁⟩
      rw [hr_iso ⟨t₂, ht₂⟩, mem_singleton_iff] at hmem; exact hne hmem
    · have hmem : t₂ ∈ Metric.ball t₁ (r ⟨t₁, ht₁⟩) ∩ singularTimes φ I :=
        ⟨by rw [Metric.mem_ball]; linarith, ht₂⟩
      rw [hr_iso ⟨t₁, ht₁⟩, mem_singleton_iff] at hmem; exact hne hmem.symm
  refine hdisj.countable_of_isOpen
    (fun t ht ↦ by simp only [U, dite_eq_left ht, Metric.isOpen_ball])
    (fun t ht ↦ ⟨t, by simp only [U, dite_eq_left ht,
      Metric.mem_ball_self (half_pos (hr_pos ⟨t, ht⟩))]⟩)

/-- Density of regular times in any open subinterval of a non-constant cosmological curve. -/
theorem regularTimes_inter_Ioo_nonempty {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (h : IsCosmoCurve M₀ Φ I φ) (hnc : ¬ ∃ c, ∀ t ∈ I, φ t = c)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hlt : t₁ < t₂) :
    (Ioo t₁ t₂ ∩ regularTimes φ I).Nonempty := by
  have hI := ((isCosmoCurve_def M₀ Φ I φ).mp h).1
  let m := (t₁ + t₂) / 2
  have hm_Ioo : m ∈ Ioo t₁ t₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_I : m ∈ I := hI.ordConnected.out ht₁ ht₂ (Ioo_subset_Icc_self hm_Ioo)
  by_cases hm_reg : m ∈ regularTimes φ I
  · exact ⟨m, hm_Ioo, hm_reg⟩
  · have hm_sing : m ∈ singularTimes φ I := (mem_singularTimes_iff φ I m).mpr
      ⟨hm_I, not_not.mp fun hne ↦ hm_reg ((mem_regularTimes_iff φ I m).mpr ⟨hm_I, hne⟩)⟩
    obtain ⟨r, hr, hiso⟩ := exists_ball_inter_singularTimes_eq_singleton hM₀ hΦ h hnc hm_sing
    let δ := min (r / 2) ((t₂ - t₁) / 4)
    have hδ : 0 < δ := lt_min (half_pos hr) (by linarith)
    have h_Ioo : m + δ ∈ Ioo t₁ t₂ :=
      ⟨by linarith [hm_Ioo.1], by dsimp [m, δ]; linarith [min_le_right (r / 2) ((t₂ - t₁) / 4)]⟩
    have h_I : m + δ ∈ I := hI.ordConnected.out ht₁ ht₂ (Ioo_subset_Icc_self h_Ioo)
    refine ⟨m + δ, h_Ioo, (mem_regularTimes_iff φ I _).mpr ⟨h_I, fun h0 ↦ ?_⟩⟩
    have hmem : m + δ ∈ Metric.ball m r ∩ singularTimes φ I := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, show m + δ - m = δ by ring, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hr), (mem_singularTimes_iff φ I _).mpr
        ⟨h_I, h0⟩⟩
    rw [hiso, mem_singleton_iff] at hmem; linarith

/-- Restriction of a smooth curve on `I` to any non-degenerate interval `K ⊆ I_reg` is regular. -/
theorem isRegularCurve_of_subset_regularTimes {I K : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ I) (hK : IsNondegInterval K) (hKI : K ⊆ regularTimes φ I) :
    IsRegularCurve K φ := by
  have hKsub : K ⊆ I := fun t ht ↦ ((mem_regularTimes_iff φ I t).mp (hKI ht)).1
  refine (isRegularCurve_def K φ).mpr ⟨hK, hφ.mono hKsub, fun t ht ↦ ?_⟩
  have hreg := (mem_regularTimes_iff φ I t).mp (hKI ht)
  rw [(((hφ.differentiableOn (by simp) t hreg.1).hasDerivWithinAt).mono hKsub).derivWithin
    (hK.uniqueDiffOn t ht)]
  exact hreg.2

/-- Every connected component of `I_reg` is a non-degenerate interval (`single.tex:757–759`). -/
theorem isNondegInterval_connectedComponentIn_regularTimes {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsNondegInterval I) (hφ : ContDiffOn ℝ ∞ φ I) {t : ℝ}
    (ht : t ∈ regularTimes φ I) :
    IsNondegInterval (connectedComponentIn (regularTimes φ I) t) := by
  have ht_mem := (mem_regularTimes_iff φ I t).mp ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
    ((hφ.continuousOn_derivWithin hI.uniqueDiffOn (by simp)) t ht_mem.1).eventually_ne ht_mem.2
  obtain ⟨u, hu, hne⟩ := hI.nontrivial.exists_ne t
  have hsub : ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Icc a b ⊆ regularTimes φ I := by
    rcases lt_or_gt_of_ne hne with hut | htu
    · let a := max u (t - r / 2)
      have ha_I : a ∈ I := hI.ordConnected.out hu ht_mem.1
        ⟨le_max_left _ _, max_le hut.le (by linarith)⟩
      refine ⟨a, t, max_lt hut (by linarith), ⟨(max_lt hut (by linarith)).le, le_rfl⟩,
        fun s hs ↦ (mem_regularTimes_iff φ I s).mpr ⟨hI.ordConnected.out ha_I ht_mem.1 hs,
          hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
            linarith [hs.1, hs.2, le_max_right u (t - r / 2)],
            hI.ordConnected.out ha_I ht_mem.1 hs⟩⟩⟩
    · let b := min u (t + r / 2)
      have hb_I : b ∈ I := hI.ordConnected.out ht_mem.1 hu
        ⟨le_min htu.le (by linarith), min_le_left _ _⟩
      refine ⟨t, b, lt_min htu (by linarith), ⟨le_rfl, (lt_min htu (by linarith)).le⟩,
        fun s hs ↦ (mem_regularTimes_iff φ I s).mpr ⟨hI.ordConnected.out ht_mem.1 hb_I hs,
          hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
            linarith [hs.1, hs.2, min_le_right u (t + r / 2)],
            hI.ordConnected.out ht_mem.1 hb_I hs⟩⟩⟩
  obtain ⟨a, b, hab, ht_ab, hab_reg⟩ := hsub
  have hcc := isPreconnected_Icc.subset_connectedComponentIn ht_ab hab_reg
  exact (isNondegInterval_def _).mpr ⟨isPreconnected_connectedComponentIn.ordConnected,
    ⟨a, hcc (left_mem_Icc.mpr hab.le), b, hcc (right_mem_Icc.mpr hab.le), hab.ne⟩⟩

/-! ### 3. Regular curves, signature, inverse time, speed, `prop:cO`, `prop:floworbiteq` -/

theorem curveSignature_mul_derivWithin_pos {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    ∀ t ∈ I, 0 < curveSignature I φ * derivWithin φ I t := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, hne⟩
  have hord := (hI.isPreconnected.image (derivWithin φ I)
    (hcd.continuousOn_derivWithin hI.uniqueDiffOn (by simp))).ordConnected
  have hne0 : (0 : ℝ) ∉ (derivWithin φ I) '' I := fun ⟨t, ht, h0⟩ ↦ hne t ht h0
  intro t ht; rw [curveSignature_of_nonempty hI.nonempty]
  set t₀ := hI.nonempty.some; have ht₀ : t₀ ∈ I := hI.nonempty.some_mem
  have hsame : 0 < derivWithin φ I t₀ ↔ 0 < derivWithin φ I t := by
    constructor <;> intro hpos <;> by_contra! hle
    · exact hne0 (hord.out ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩
        ⟨(lt_of_le_of_ne hle (hne t ht)).le, hpos.le⟩)
    · exact hne0 (hord.out ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩
        ⟨(lt_of_le_of_ne hle (hne t₀ ht₀)).le, hpos.le⟩)
  split_ifs with hpos
  · simpa only [one_mul] using hsame.mp hpos
  · have := lt_of_le_of_ne (not_lt.mp (mt hsame.mpr hpos)) (hne t ht); nlinarith

theorem curveSignature_sq {I : Set ℝ} (φ : ℝ → ℝ) : curveSignature I φ ^ 2 = 1 := by
  rcases curveSignature_eq_one_or_neg_one I φ with h | h <;> simp [h]

theorem curveSignature_ne_zero (I : Set ℝ) (φ : ℝ → ℝ) : curveSignature I φ ≠ 0 := by
  rcases curveSignature_eq_one_or_neg_one I φ with h | h <;> simp [h]

theorem derivWithin_pos_of_curveSignature_eq_one {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) (hζ : curveSignature I φ = 1) {t : ℝ} (ht : t ∈ I) :
    0 < derivWithin φ I t := by
  have := curveSignature_mul_derivWithin_pos hφ t ht; rwa [hζ, one_mul] at this

theorem derivWithin_neg_of_curveSignature_eq_neg_one {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) (hζ : curveSignature I φ = -1) {t : ℝ} (ht : t ∈ I) :
    derivWithin φ I t < 0 := by
  have := curveSignature_mul_derivWithin_pos hφ t ht; rw [hζ] at this; linarith

theorem strictMonoOn_of_curveSignature_eq_one {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) (hζ : curveSignature I φ = 1) : StrictMonoOn φ I := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, _⟩
  refine strictMonoOn_of_deriv_pos hI.convex hcd.continuousOn fun t ht ↦ ?_
  rw [← derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_interior.mem_nhds ht)
    interior_subset)]
  exact derivWithin_pos_of_curveSignature_eq_one hφ hζ (interior_subset ht)

theorem strictAntiOn_of_curveSignature_eq_neg_one {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) (hζ : curveSignature I φ = -1) : StrictAntiOn φ I := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, _⟩
  refine strictAntiOn_of_deriv_neg hI.convex hcd.continuousOn fun t ht ↦ ?_
  rw [← derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_interior.mem_nhds ht)
    interior_subset)]
  exact derivWithin_neg_of_curveSignature_eq_neg_one hφ hζ (interior_subset ht)

theorem strictMonoOn_or_strictAntiOn_of_isRegularCurve {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) : StrictMonoOn φ I ∨ StrictAntiOn φ I := by
  rcases curveSignature_eq_one_or_neg_one I φ with h | h
  · exact Or.inl (strictMonoOn_of_curveSignature_eq_one hφ h)
  · exact Or.inr (strictAntiOn_of_curveSignature_eq_neg_one hφ h)

theorem injOn_of_isRegularCurve {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    InjOn φ I := by
  rcases strictMonoOn_or_strictAntiOn_of_isRegularCurve hφ with h | h <;> exact h.injOn

theorem isNondegInterval_image_of_isRegularCurve {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) : IsNondegInterval (φ '' I) := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, _⟩
  exact (isNondegInterval_def _).mpr ⟨(hI.isPreconnected.image φ hcd.continuousOn).ordConnected,
    hI.nontrivial.image_of_injOn (injOn_of_isRegularCurve hφ)⟩

private theorem invFunOn_eq_of_injOn {φ : ℝ → ℝ} {I : Set ℝ} (hinj : InjOn φ I)
    {t : ℝ} (ht : t ∈ I) : Function.invFunOn φ I (φ t) = t :=
  hinj (Function.invFunOn_apply_mem ht) ht (Function.invFunOn_apply_eq ht)

theorem timeParamFn_leftInvOn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    LeftInvOn (timeParamFn I φ) φ I := fun t ht ↦ by
  rw [timeParamFn_apply]; exact invFunOn_eq_of_injOn (injOn_of_isRegularCurve hφ) ht

theorem timeParamFn_rightInvOn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    RightInvOn (timeParamFn I φ) φ (φ '' I) := by
  rintro x ⟨t, ht, rfl⟩; rw [timeParamFn_leftInvOn hφ ht]

theorem mapsTo_timeParamFn {I : Set ℝ} {φ : ℝ → ℝ} (_hφ : IsRegularCurve I φ) :
    MapsTo (timeParamFn I φ) (φ '' I) I := by
  rintro _ ⟨t, ht, rfl⟩; rw [timeParamFn_apply]; exact Function.invFunOn_mem ⟨t, ht, rfl⟩

private theorem continuousOn_invFunOn_of_strictMonoOn {I : Set ℝ} (hI : IsNondegInterval I)
    {φ : ℝ → ℝ} (hmono : StrictMonoOn φ I) :
    ContinuousOn (Function.invFunOn φ I) (φ '' I) := by
  have hleft : ∀ t ∈ I, Function.invFunOn φ I (φ t) = t :=
    fun _ ht ↦ invFunOn_eq_of_injOn hmono.injOn ht
  have hg_mono : StrictMonoOn (Function.invFunOn φ I) (φ '' I) := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hlt
    rw [hleft t₁ ht₁, hleft t₂ ht₂]; exact (hmono.lt_iff_lt ht₁ ht₂).mp hlt
  rintro x ⟨t₀, ht₀, rfl⟩
  dsimp only [ContinuousWithinAt]; rw [hleft t₀ ht₀, tendsto_order]
  constructor
  · intro l hl
    by_cases hbelow : ∃ a ∈ I, a < t₀
    · obtain ⟨a, ha, hat⟩ := hbelow
      have ha'I : max a l ∈ I := hI.ordConnected.out ha ht₀ ⟨le_max_left _ _, max_le hat.le hl.le⟩
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Ioi_mem_nhds (hmono ha'I ht₀ (max_lt hat hl))))] with y ⟨hy, hy_gt⟩
      have hga' := hg_mono ⟨_, ha'I, rfl⟩ hy hy_gt
      rw [hleft _ ha'I] at hga'; exact (le_max_right a l).trans_lt hga'
    · push Not at hbelow
      filter_upwards [self_mem_nhdsWithin] with y ⟨t, ht, hyt⟩
      rw [← hyt, hleft t ht]; exact hl.trans_le (hbelow t ht)
  · intro u hu
    by_cases habove : ∃ b ∈ I, t₀ < b
    · obtain ⟨b, hb, htb⟩ := habove
      have hb'I : min b u ∈ I := hI.ordConnected.out ht₀ hb ⟨le_min htb.le hu.le, min_le_left _ _⟩
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Iio_mem_nhds (hmono ht₀ hb'I (lt_min htb hu))))] with y ⟨hy, hy_lt⟩
      have hgb' := hg_mono hy ⟨_, hb'I, rfl⟩ hy_lt
      rw [hleft _ hb'I] at hgb'; exact hgb'.trans_le (min_le_right b u)
    · push Not at habove
      filter_upwards [self_mem_nhdsWithin] with y ⟨t, ht, hyt⟩
      rw [← hyt, hleft t ht]; exact (habove t ht).trans_lt hu

theorem continuousOn_timeParamFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    ContinuousOn (timeParamFn I φ) (φ '' I) := by
  have hI := (isRegularCurve_def I φ).mp hφ |>.1
  rw [(continuousOn_congr (fun _ _ ↦ by rw [timeParamFn_apply]) :
    ContinuousOn (timeParamFn I φ) (φ '' I) ↔ ContinuousOn (Function.invFunOn φ I) (φ '' I))]
  rcases strictMonoOn_or_strictAntiOn_of_isRegularCurve hφ with hmono | hanti
  · exact continuousOn_invFunOn_of_strictMonoOn hI hmono
  · have hmono' : StrictMonoOn (fun t ↦ -φ t) I :=
      fun _ ht₁ _ ht₂ hlt ↦ neg_lt_neg (hanti ht₁ ht₂ hlt)
    refine ((continuousOn_invFunOn_of_strictMonoOn hI hmono').comp continuous_neg.continuousOn
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)).congr (by
      rintro _ ⟨t, ht, rfl⟩; simp only [Function.comp_apply]
      rw [invFunOn_eq_of_injOn hanti.injOn ht, invFunOn_eq_of_injOn hmono'.injOn ht])

/-- A regular curve `φ : I → ℝ` restricts to a homeomorphism `I ≃ₜ φ '' I` (`single.tex:854`). -/
noncomputable def regularHomeomorph {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    I ≃ₜ (φ '' I) where
  toFun := (mapsTo_image φ I).restrict φ I (φ '' I)
  invFun := (mapsTo_timeParamFn hφ).restrict (timeParamFn I φ) (φ '' I) I
  left_inv t := Subtype.ext (timeParamFn_leftInvOn hφ t.2)
  right_inv x := Subtype.ext (timeParamFn_rightInvOn hφ x.2)
  continuous_toFun :=
    (((isRegularCurve_def I φ).mp hφ).2.1.continuousOn).mapsToRestrict (mapsTo_image φ I)
  continuous_invFun := (continuousOn_timeParamFn hφ).mapsToRestrict (mapsTo_timeParamFn hφ)

/-- Restriction of a smooth curve `φ : I → ℝ` to any connected component `K` of `I_reg` is a
homeomorphism `K ≃ₜ φ '' K` (`single.tex:757–759`). -/
noncomputable def connectedComponent_regularTimes_homeomorph {I : Set ℝ} {φ : ℝ → ℝ}
    (hI : IsNondegInterval I) (hφ : ContDiffOn ℝ ∞ φ I) {t : ℝ}
    (ht : t ∈ regularTimes φ I) :
    connectedComponentIn (regularTimes φ I) t ≃ₜ
      (φ '' connectedComponentIn (regularTimes φ I) t) :=
  regularHomeomorph (isRegularCurve_of_subset_regularTimes hφ
    (isNondegInterval_connectedComponentIn_regularTimes hI hφ ht)
    (connectedComponentIn_subset _ _))

theorem hasDerivWithinAt_timeParamFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {x : ℝ} (hx : x ∈ φ '' I) :
    HasDerivWithinAt (timeParamFn I φ) (speedFn I φ x)⁻¹ (φ '' I) x := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨_, hcd, hne⟩
  let t := timeParamFn I φ x; have htI : t ∈ I := mapsTo_timeParamFn hφ hx
  have htend_φ := hasDerivWithinAt_iff_tendsto_slope.mp
    (hcd.differentiableOn (by simp) t htI).hasDerivWithinAt
  have htend_g : Tendsto (timeParamFn I φ) (𝓝[φ '' I \ {x}] x) (𝓝[I \ {t}] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousOn_timeParamFn hφ x hx).mono_left (nhdsWithin_mono _ sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y ⟨hyJ, hyx⟩
    exact ⟨mapsTo_timeParamFn hφ hyJ, fun hgt ↦ hyx <|
      (timeParamFn_rightInvOn hφ hyJ).symm.trans (by rw [hgt, timeParamFn_rightInvOn hφ hx])⟩
  have hslope_eq : (fun y ↦ (slope φ t (timeParamFn I φ y))⁻¹) =ᶠ[𝓝[φ '' I \ {x}] x]
      slope (timeParamFn I φ) x := by
    filter_upwards [self_mem_nhdsWithin] with y ⟨hyJ, _⟩
    simp only [t, slope_def_field, timeParamFn_rightInvOn hφ hyJ,
      timeParamFn_rightInvOn hφ hx, inv_div]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [speedFn_apply] using ((htend_φ.comp htend_g).inv₀ (hne t htI)).congr' hslope_eq

theorem derivWithin_timeParamFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {x : ℝ} (hx : x ∈ φ '' I) :
    derivWithin (timeParamFn I φ) (φ '' I) x = (speedFn I φ x)⁻¹ :=
  (hasDerivWithinAt_timeParamFn hφ hx).derivWithin
    ((isNondegInterval_image_of_isRegularCurve hφ).uniqueDiffOn x hx)

/-- Smoothness (`C^∞`) of the inverse time parameterization `t_φ : φ(I) → ℝ`
(`single.tex:854–858`). -/
theorem contDiffOn_timeParamFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    ContDiffOn ℝ ∞ (timeParamFn I φ) (φ '' I) := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, hne⟩
  have hJ := isNondegInterval_image_of_isRegularCurve hφ
  have hd_cd := hcd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (continuousOn_timeParamFn hφ)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin hJ.uniqueDiffOn]
    refine ⟨fun x hx ↦ (hasDerivWithinAt_timeParamFn hφ hx).differentiableWithinAt,
      fun h ↦ by simp at h, (((hd_cd.of_le (by simp)).comp ih (mapsTo_timeParamFn hφ)).inv
        fun x hx ↦ hne _ (mapsTo_timeParamFn hφ hx)).congr fun x hx ↦ ?_⟩
    simp only [Pi.inv_apply, Function.comp_apply, derivWithin_timeParamFn hφ hx, speedFn_apply]

theorem speedFn_comp_eq_derivWithin {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {t : ℝ} (ht : t ∈ I) : speedFn I φ (φ t) = derivWithin φ I t := by
  rw [speedFn_apply, timeParamFn_leftInvOn hφ ht]

theorem speedFn_ne_zero {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {x : ℝ} (hx : x ∈ φ '' I) : speedFn I φ x ≠ 0 := by
  rw [speedFn_apply]; exact ((isRegularCurve_def I φ).mp hφ).2.2 _ (mapsTo_timeParamFn hφ hx)

theorem curveSignature_mul_speedFn_pos {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {x : ℝ} (hx : x ∈ φ '' I) : 0 < curveSignature I φ * speedFn I φ x := by
  rw [speedFn_apply]; exact curveSignature_mul_derivWithin_pos hφ _ (mapsTo_timeParamFn hφ hx)

/-- Smoothness (`C^∞`) of the speed function `v_φ : φ(I) → ℝ^×` (`single.tex:862–868`). -/
theorem contDiffOn_speedFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    ContDiffOn ℝ ∞ (speedFn I φ) (φ '' I) := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, _⟩
  rw [speedFn_def]
  exact (hcd.derivWithin hI.uniqueDiffOn (by simp)).comp
    (contDiffOn_timeParamFn hφ) (mapsTo_timeParamFn hφ)

theorem derivWithin_speedFn_eq {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (speedFn I φ) (φ '' I) (φ t) =
      derivWithin (derivWithin φ I) I t / derivWithin φ I t := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, _⟩
  have hd_φ' := ((hcd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).differentiableOn
    (by simp) t ht).hasDerivWithinAt
  have hd_t := hasDerivWithinAt_timeParamFn hφ ⟨t, ht, rfl⟩
  rw [speedFn_comp_eq_derivWithin hφ ht] at hd_t
  rw [← timeParamFn_leftInvOn hφ ht] at hd_φ'
  have hcomp := hd_φ'.comp (φ t) hd_t (mapsTo_timeParamFn hφ)
  rw [show speedFn I φ = derivWithin φ I ∘ timeParamFn I φ by ext x; simp [speedFn_apply],
    hcomp.derivWithin ((isNondegInterval_image_of_isRegularCurve hφ).uniqueDiffOn (φ t)
      ⟨t, ht, rfl⟩), div_eq_mul_inv, timeParamFn_leftInvOn hφ ht]

theorem phaseOrbit_eq_graph_speedFn {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    phaseOrbit φ I = { p : ℝ × ℝ | p.1 ∈ φ '' I ∧ p.2 = speedFn I φ p.1 } := by
  ext ⟨x, v⟩; rw [mem_phaseOrbit_iff]
  constructor
  · rintro ⟨t, ht, hpt⟩; rw [phaseLift_apply] at hpt
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpt
    exact ⟨⟨t, ht, rfl⟩, (speedFn_comp_eq_derivWithin hφ ht).symm⟩
  · rintro ⟨hx, hv⟩; refine ⟨timeParamFn I φ x, mapsTo_timeParamFn hφ hx, ?_⟩
    rw [phaseLift_apply]
    exact Prod.ext (timeParamFn_rightInvOn hφ hx) (by rw [hv, speedFn_apply])

/-- **Proposition (`prop:cO`, `single.tex:905–926`)**: For a smooth curve `φ : I → ℝ`, regularity
of `φ`, regularity of its phase-space lift `c(φ)`, and regularity of its phase-space orbit `O_φ`
are equivalent; in this case `O_φ ⊂ T^{ζ_φ}` and `O_φ` is the graph of `v_φ` over `φ(I)`. -/
theorem prop_cO {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsNondegInterval I) (hφ : ContDiffOn ℝ ∞ φ I) :
    (IsRegularCurve I φ ↔ IsRegularPhaseCurve I (phaseLift φ I)) ∧
      (IsRegularCurve I φ ↔ IsRegularSubmanifold (phaseOrbit φ I)) := by
  have h1 : IsRegularCurve I φ ↔ IsRegularPhaseCurve I (phaseLift φ I) := by
    rw [isRegularCurve_def, isRegularPhaseCurve_def]
    have hcd' : ContDiffOn ℝ ∞ (phaseLift φ I) I := by
      rw [phaseLift_def]; exact hφ.prodMk (hφ.derivWithin hI.uniqueDiffOn (by simp))
    exact ⟨fun ⟨_, _, hne⟩ ↦ ⟨hI, hcd', fun t ht ↦ by rw [phaseLift_apply]; exact hne t ht⟩,
      fun ⟨_, _, hne⟩ ↦ ⟨hI, hφ, fun t ht ↦ by have := hne t ht; rwa [phaseLift_apply] at this⟩⟩
  have h2 : IsRegularCurve I φ ↔ IsRegularSubmanifold (phaseOrbit φ I) := by
    constructor
    · intro hreg
      rw [phaseOrbit_eq_graph_speedFn hreg]
      exact isRegularSubmanifold_graph (isNondegInterval_image_of_isRegularCurve hreg)
        (contDiffOn_speedFn hreg) (fun x hx ↦ speedFn_ne_zero hreg hx)
    · intro hsub
      rw [isRegularCurve_def]
      refine ⟨hI, hφ, fun t ht hzero ↦ ?_⟩
      have hmem : phaseLift φ I t ∈ phaseOrbit φ I := (mem_phaseOrbit_iff φ I _).mpr ⟨t, ht, rfl⟩
      have hz : phaseLift φ I t ∈ zeroSection := by
        rw [mem_zeroSection_iff, phaseLift_apply]; exact hzero
      exact Set.disjoint_left.mp ((isRegularSubmanifold_def _).mp hsub).2.2 hmem hz
  exact ⟨h1, h2⟩

theorem phaseOrbit_subset_signedSheet {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    phaseOrbit φ I ⊆ signedSheet (curveSignature I φ) := by
  rintro p hp; rw [mem_phaseOrbit_iff] at hp; obtain ⟨t, ht, rfl⟩ := hp
  rw [mem_signedSheet_iff, phaseLift_apply]; exact curveSignature_mul_derivWithin_pos hφ t ht

/-- **Proposition (`prop:floworbiteq`, `single.tex:928–947`)**: A regular curve `φ` is
cosmological iff its speed function `v_φ` satisfies
`v_φ'(x) = -H(x, v_φ(x)) - Φ'(x) / v_φ(x)` on `φ(I)`. -/
theorem prop_floworbiteq {M₀ : ℝ} (_hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (_hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    IsCosmoCurve M₀ Φ I φ ↔
      ∀ x ∈ φ '' I,
        derivWithin (speedFn I φ) (φ '' I) x =
          -rescaledHubble M₀ Φ (x, speedFn I φ x) - deriv Φ x / speedFn I φ x := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, hne⟩
  rw [isCosmoCurve_def]; constructor
  · rintro ⟨_, _, heq⟩ _ ⟨t, ht, rfl⟩
    have hv_ne := hne t ht
    rw [derivWithin_speedFn_eq hφ ht, speedFn_comp_eq_derivWithin hφ ht]
    field_simp [hv_ne]; linarith [heq t ht]
  · intro horb; refine ⟨hI, hcd, fun t ht ↦ ?_⟩
    have horb_t := horb (φ t) ⟨t, ht, rfl⟩
    rw [derivWithin_speedFn_eq hφ ht, speedFn_comp_eq_derivWithin hφ ht] at horb_t
    have hv_ne := hne t ht; field_simp [hv_ne] at horb_t; linarith

/-! ### 4. Dissipation equation, Hubble inequality, and regular equivalence -/

theorem cosmoEnergy_eq_kin_add_pot (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    cosmoEnergy Φ p = cosmoKineticEnergy p + cosmoPotentialEnergy Φ p := by
  rw [cosmoEnergy_def, cosmoKineticEnergy_def, cosmoPotentialEnergy_def]

theorem rescaledHubble_eq_sqrt_two_cosmoEnergy (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    rescaledHubble M₀ Φ p = Real.sqrt (2 * cosmoEnergy Φ p) / M₀ := by
  rw [rescaledHubble_def, cosmoEnergy_def]; congr 2; ring

theorem rescaledHubble_sq {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x) (M₀ : ℝ) (p : ℝ × ℝ) :
    rescaledHubble M₀ Φ p ^ 2 = (p.2 ^ 2 + 2 * Φ p.1) / M₀ ^ 2 := by
  rw [rescaledHubble_def, div_pow, Real.sq_sqrt (by linarith [sq_nonneg p.2, hΦ p.1])]

/-- Equivalence of the cosmological energy and Hubble dissipation equations along any smooth curve
(`single.tex:1019`). -/
theorem dissipEq_energy_iff_hubble {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} (hI : IsNondegInterval I) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ I) {t : ℝ} (ht : t ∈ I) :
    derivWithin (dynamicalReduction (cosmoEnergy Φ) φ I) I t =
        -(Real.sqrt (2 * dynamicalReduction (cosmoEnergy Φ) φ I t) / M₀) *
          derivWithin φ I t ^ 2 ↔
      derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
        -(derivWithin φ I t ^ 2 / M₀ ^ 2) := by
  let Eφ := dynamicalReduction (cosmoEnergy Φ) φ I
  have hφ' := hφ.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hE_eq : Eφ = fun s ↦ (1 / 2 : ℝ) * derivWithin φ I s ^ 2 + Φ (φ s) := by
    ext s; simp only [Eφ, dynamicalReduction_apply, cosmoEnergy_apply]
  have hE_d : HasDerivWithinAt Eφ (derivWithin Eφ I t) I t := by
    have h1' : DifferentiableWithinAt ℝ
        (fun s ↦ (1 / 2 : ℝ) * derivWithin φ I s ^ 2 + Φ (φ s)) I t :=
      (((((hφ'.differentiableOn (by simp) t ht).hasDerivWithinAt).pow 2).const_mul (1 / 2)).add
        ((hΦ.contDiff.differentiable (by simp) (φ t)).hasDerivAt.comp_hasDerivWithinAt t
          (hφ.differentiableOn (by simp) t ht).hasDerivWithinAt)).differentiableWithinAt
    rw [← hE_eq] at h1'; exact h1'.hasDerivWithinAt
  have h2E_pos : 0 < 2 * Eφ t := by
    dsimp [Eφ]; rw [dynamicalReduction_apply, cosmoEnergy_apply]
    linarith [sq_nonneg (derivWithin φ I t), hΦ.pos (φ t)]
  have hsq_pos := Real.sqrt_pos.mpr h2E_pos
  have hH_eq : dynamicalReduction (rescaledHubble M₀ Φ) φ I =
      fun s ↦ Real.sqrt (2 * Eφ s) / M₀ := by
    ext s; dsimp only [Eφ]; rw [dynamicalReduction_def, dynamicalReduction_def]
    exact rescaledHubble_eq_sqrt_two_cosmoEnergy M₀ Φ (phaseLift φ I s)
  have hM₀S := mul_ne_zero hM₀.ne' hsq_pos.ne'
  have hH_d : derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
      derivWithin Eφ I t / (M₀ * Real.sqrt (2 * Eφ t)) := by
    rw [hH_eq, (((hE_d.const_mul 2).sqrt h2E_pos.ne').div_const M₀).derivWithin
      (hI.uniqueDiffOn t ht), div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsq_pos.ne') hM₀.ne') hM₀S]; ring
  rw [hH_d]; dsimp only [Eφ]
  exact ⟨fun h ↦ by rw [h, div_eq_iff hM₀S]; field_simp [hM₀.ne']; ring,
    fun h ↦ by rw [div_eq_iff hM₀S] at h; rw [h]; field_simp [hM₀.ne']; ring⟩

/-- **Proposition (`prop:dissip`, `single.tex:1012–1027`, derivative identities)**: Along any
cosmological curve `φ`, `E_φ'(t) = -(√(2 E_φ(t)) / M₀) φ'(t)²` and `H_φ'(t) = -φ'(t)² / M₀²`. -/
theorem hasDerivWithinAt_dynamicalReduction_dissip {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (dynamicalReduction (cosmoEnergy Φ) φ I)
        (-(Real.sqrt (2 * dynamicalReduction (cosmoEnergy Φ) φ I t) / M₀) *
          derivWithin φ I t ^ 2) I t ∧
      HasDerivWithinAt (dynamicalReduction (rescaledHubble M₀ Φ) φ I)
        (-(derivWithin φ I t ^ 2 / M₀ ^ 2)) I t := by
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, hcd, heq⟩
  have hφ' := hcd.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)
  have hE_eq : dynamicalReduction (cosmoEnergy Φ) φ I =
      fun s ↦ (1 / 2 : ℝ) * derivWithin φ I s ^ 2 + Φ (φ s) := by
    ext s; simp only [dynamicalReduction_apply, cosmoEnergy_apply]
  have hE_d : HasDerivWithinAt (dynamicalReduction (cosmoEnergy Φ) φ I)
      (-(Real.sqrt (2 * dynamicalReduction (cosmoEnergy Φ) φ I t) / M₀) *
        derivWithin φ I t ^ 2) I t := by
    rw [hE_eq]
    convert ((((hφ'.differentiableOn (by simp) t ht).hasDerivWithinAt).pow 2).const_mul
      (1 / 2 : ℝ)).add ((hΦ.contDiff.differentiable (by simp)
      (φ t)).hasDerivAt.comp_hasDerivWithinAt t
      (hcd.differentiableOn (by simp) t ht).hasDerivWithinAt) using 1
    · ext s; simp
    · rw [← hE_eq, dynamicalReduction_apply, ← rescaledHubble_eq_sqrt_two_cosmoEnergy]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination -derivWithin φ I t * heq t ht
  have h2E_pos : 0 < 2 * dynamicalReduction (cosmoEnergy Φ) φ I t := by
    rw [dynamicalReduction_apply, cosmoEnergy_apply]
    linarith [sq_nonneg (derivWithin φ I t), hΦ.pos (φ t)]
  have hsq_pos := Real.sqrt_pos.mpr h2E_pos
  have hH_eq : dynamicalReduction (rescaledHubble M₀ Φ) φ I =
      fun s ↦ Real.sqrt (2 * dynamicalReduction (cosmoEnergy Φ) φ I s) / M₀ := by
    ext s; rw [dynamicalReduction_def, dynamicalReduction_def]
    exact rescaledHubble_eq_sqrt_two_cosmoEnergy M₀ Φ (phaseLift φ I s)
  refine ⟨hE_d, ?_⟩
  rw [hH_eq]
  convert ((hE_d.const_mul 2).sqrt h2E_pos.ne').div_const M₀ using 1
  rw [div_div, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsq_pos.ne') hM₀.ne')]
  field_simp [hM₀.ne']

private theorem antitoneOn_of_interval_dissip {I : Set ℝ} (hI : IsNondegInterval I)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t) (hf' : ∀ t ∈ I, f' t ≤ 0) :
    AntitoneOn f I := fun t₁ ht₁ t₂ ht₂ hle ↦ by
  have hsub : Icc t₁ t₂ ⊆ I := hI.ordConnected.out ht₁ ht₂
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun t ht ↦ ((hf t (hsub ht)).continuousWithinAt).mono hsub)
    (fun t ht ↦ (hf t (hsub (interior_subset ht))).mono (interior_subset.trans hsub))
    (fun t ht ↦ hf' t (hsub (interior_subset ht)))
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

private theorem strictAntiOn_of_interval_dissip {I : Set ℝ} (hI : IsNondegInterval I)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t) (hf' : ∀ t ∈ I, f' t ≤ 0)
    (hstrict : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ → ∃ a b : ℝ,
      t₁ ≤ a ∧ a < b ∧ b ≤ t₂ ∧ ∀ s ∈ Ioo a b, f' s < 0) : StrictAntiOn f I := by
  have hanti := antitoneOn_of_interval_dissip hI hf hf'
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨a, b, hta, hab, hbt, hneg⟩ := hstrict t₁ ht₁ t₂ ht₂ hlt
  have hsub : Icc a b ⊆ I := (Icc_subset_Icc hta hbt).trans (hI.ordConnected.out ht₁ ht₂)
  have hsanti : StrictAntiOn f (Icc a b) := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b)
    (fun s hs ↦ ((hf s (hsub hs)).continuousWithinAt).mono hsub)
    (fun s hs ↦ (hf s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
    fun s hs ↦ by rw [interior_Icc] at hs; exact hneg s hs
  calc f t₂ ≤ f b := hanti (hsub (right_mem_Icc.mpr hab.le)) ht₂ hbt
    _ < f a := hsanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    _ ≤ f t₁ := hanti ht₁ (hsub (left_mem_Icc.mpr hab.le)) hta

/-- **Proposition (`prop:dissip`, `single.tex:1012–1023`)**: Dissipation equations and strict
monotonicity of `E_φ` and `H_φ` along non-constant cosmological curves. -/
theorem prop_dissip {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ) :
    (∀ t ∈ I,
      HasDerivWithinAt (dynamicalReduction (cosmoEnergy Φ) φ I)
          (-(Real.sqrt (2 * dynamicalReduction (cosmoEnergy Φ) φ I t) / M₀) *
            derivWithin φ I t ^ 2) I t ∧
        HasDerivWithinAt (dynamicalReduction (rescaledHubble M₀ Φ) φ I)
          (-(derivWithin φ I t ^ 2 / M₀ ^ 2)) I t) ∧
      (¬ (∃ c, ∀ t ∈ I, φ t = c) →
        StrictAntiOn (dynamicalReduction (cosmoEnergy Φ) φ I) I ∧
          StrictAntiOn (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I) := by
  refine ⟨fun t ht ↦ hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ h ht, fun hnc ↦ ?_⟩
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, hcd, _⟩
  have hsub_reg : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ → ∃ a b : ℝ,
      t₁ ≤ a ∧ a < b ∧ b ≤ t₂ ∧ ∀ s ∈ Ioo a b, derivWithin φ I s ≠ 0 := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    obtain ⟨m, hm_Ioo, hm_reg⟩ := regularTimes_inter_Ioo_nonempty hM₀ hΦ h hnc ht₁ ht₂ hlt
    obtain ⟨hm_I, hm_ne⟩ := (mem_regularTimes_iff φ I m).mp hm_reg
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
      ((hcd.continuousOn_derivWithin hI.uniqueDiffOn (by simp)) m hm_I).eventually_ne hm_ne
    let δ := min (r / 2) (min ((m - t₁) / 2) ((t₂ - m) / 2))
    have hδ : 0 < δ :=
      lt_min (half_pos hr) (lt_min (by linarith [hm_Ioo.1]) (by linarith [hm_Ioo.2]))
    have hδ1 : δ ≤ (m - t₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (t₂ - m) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    refine ⟨m - δ, m + δ, by linarith, by linarith, by linarith, fun s hs ↦ hball ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact hI.ordConnected.out ht₁ ht₂ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨strictAntiOn_of_interval_dissip hI
    (fun t ht ↦ (hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ h ht).1)
    (fun _ _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (Real.sqrt_nonneg _) hM₀.le)) (sq_nonneg _))
    (fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_), strictAntiOn_of_interval_dissip hI
    (fun t ht ↦ (hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ h ht).2)
    (fun _ _ ↦ neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg M₀)))
    (fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_)⟩
  · obtain ⟨a, b, hta, hab, hbt, hne⟩ := hsub_reg t₁ ht₁ t₂ ht₂ hlt
    exact ⟨a, b, hta, hab, hbt, fun s hs ↦ mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos
      (Real.sqrt_pos.mpr (by rw [dynamicalReduction_apply, cosmoEnergy_apply]
                             linarith [sq_nonneg (derivWithin φ I s), hΦ.pos (φ s)])) hM₀))
      (sq_pos_of_ne_zero (hne s hs))⟩
  · obtain ⟨a, b, hta, hab, hbt, hne⟩ := hsub_reg t₁ ht₁ t₂ ht₂ hlt
    exact ⟨a, b, hta, hab, hbt, fun s hs ↦
      neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero (hne s hs)) (sq_pos_of_pos hM₀))⟩

/-- Every non-constant cosmological flow curve is an injective immersion
(`single.tex:815–820`). -/
theorem injOn_and_immersion_of_nonconst_isCosmoFlowCurve {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsCosmoFlowCurve M₀ Φ I γ) (hnc : ¬ ∃ p, ∀ t ∈ I, γ t = p) :
    InjOn γ I ∧ ∀ t ∈ I, derivWithin γ I t ≠ 0 := by
  rcases (isCosmoFlowCurve_def M₀ Φ I γ).mp hγ with ⟨hI, _, hfl⟩
  obtain ⟨hφ, hlift⟩ := isCosmoFlowCurve_proj hγ
  have hnc_φ : ¬ ∃ c, ∀ t ∈ I, (Prod.fst ∘ γ) t = c := fun ⟨c, hc⟩ ↦ hnc ⟨(c, 0), fun t ht ↦ by
    rw [← hlift ht, phaseLift_apply, hc t ht, derivWithin_const_of_eqOn hI hc ht]⟩
  have hE_anti := (prop_dissip hM₀ hΦ hφ).2 hnc_φ |>.1
  refine ⟨fun t₁ ht₁ t₂ ht₂ hgam ↦ hE_anti.injOn ht₁ ht₂ ?_, fun t ht hzero ↦ ?_⟩
  · simp only [dynamicalReduction_def]; rw [hlift ht₁, hlift ht₂, hgam]
  · have hdt := (hfl t ht).derivWithin (hI.uniqueDiffOn t ht); rw [hzero] at hdt
    exact hnc ((isCosmoFlowCurve_const_iff hM₀ hΦ hγ).2.mpr
      ⟨t, ht, (cosmoVectorField_eq_zero_iff M₀ Φ (γ t).1 (γ t).2).mp hdt.symm⟩)

/-- Exact integral identity for the Hubble drop along a cosmological curve
(`single.tex:1040–1043`). -/
theorem hubble_diff_eq_integral {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    dynamicalReduction (rescaledHubble M₀ Φ) φ I t₁ -
        dynamicalReduction (rescaledHubble M₀ Φ) φ I t₂ =
      (1 / M₀ ^ 2) * ∫ s in t₁..t₂, derivWithin φ I s ^ 2 := by
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, hcd, _⟩
  have hsub := hI.ordConnected.uIcc_subset ht₁ ht₂
  let Hφ := dynamicalReduction (rescaledHubble M₀ Φ) φ I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (fun t ht ↦ ((hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ h
      (hsub ht)).2.continuousWithinAt).mono hsub)
    (fun t ht ↦ ((hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ h
      (hsub (Ioo_subset_Icc_self ht))).2.hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
        (Ioo_subset_Icc_self.trans hsub))).hasDerivWithinAt)
    ((((hcd.continuousOn_derivWithin hI.uniqueDiffOn (by simp)).mono hsub).pow 2).div_const
      (M₀ ^ 2)).neg.intervalIntegrable
  rw [show Hφ t₁ - Hφ t₂ = -(Hφ t₂ - Hφ t₁) by ring]
  dsimp only [Hφ]
  rw [← hftc, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  congr 1; ext s; ring

private theorem integral_sq_ge_sq_div {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsNondegInterval I)
    (hcd : ContDiffOn ℝ ∞ φ I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hlt : t₁ < t₂) :
    (φ t₁ - φ t₂) ^ 2 / (t₂ - t₁) ≤ ∫ s in t₁..t₂, derivWithin φ I s ^ 2 := by
  have hsub_u : uIcc t₁ t₂ ⊆ I := by rw [uIcc_of_le hlt.le]; exact hI.ordConnected.out ht₁ ht₂
  have hcont_d := hcd.continuousOn_derivWithin hI.uniqueDiffOn (by simp)
  have hint_d : IntervalIntegrable (derivWithin φ I) volume t₁ t₂ :=
    (hcont_d.mono hsub_u).intervalIntegrable
  have hint_d2 : IntervalIntegrable (fun s ↦ derivWithin φ I s ^ 2) volume t₁ t₂ :=
    ((hcont_d.mono hsub_u).pow 2).intervalIntegrable
  let c := (φ t₂ - φ t₁) / (t₂ - t₁)
  have hftc : ∫ s in t₁..t₂, derivWithin φ I s = φ t₂ - φ t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcd.continuousOn.mono hsub_u)
      (fun s hs ↦ ((hcd.differentiableOn (by simp) s
        (hsub_u (Ioo_subset_Icc_self hs))).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
            (Ioo_subset_Icc_self.trans hsub_u))).hasDerivWithinAt) hint_d
  have hnonneg : 0 ≤ ∫ s in t₁..t₂, (derivWithin φ I s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  rw [show (fun s ↦ (derivWithin φ I s - c) ^ 2) = fun s ↦
      derivWithin φ I s ^ 2 - (2 * c) * derivWithin φ I s + c ^ 2 from by ext s; ring,
    intervalIntegral.integral_add (hint_d2.sub (hint_d.const_mul (2 * c)))
    intervalIntegrable_const, intervalIntegral.integral_sub hint_d2 (hint_d.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const, smul_eq_mul]
    at hnonneg
  have hident : 2 * c * (φ t₂ - φ t₁) - c ^ 2 * (t₂ - t₁) = (φ t₁ - φ t₂) ^ 2 / (t₂ - t₁) := by
    dsimp [c]; field_simp [(sub_ne_zero.mpr hlt.ne')]; ring
  linarith

/-- **Corollary (`cHineq`, `single.tex:1029–1053`, strict division form)**: The Hubble inequality
`H_φ(t₁) - H_φ(t₂) ≥ (φ(t₁) - φ(t₂))² / (M₀² (t₂ - t₁))` for `t₁ < t₂` in `I`. -/
theorem hubble_inequality {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hlt : t₁ < t₂) :
    (φ t₁ - φ t₂) ^ 2 / (M₀ ^ 2 * (t₂ - t₁)) ≤
      dynamicalReduction (rescaledHubble M₀ Φ) φ I t₁ -
        dynamicalReduction (rescaledHubble M₀ Φ) φ I t₂ := by
  rcases (isCosmoCurve_def M₀ Φ I φ).mp h with ⟨hI, hcd, _⟩
  rw [hubble_diff_eq_integral hM₀ hΦ h ht₁ ht₂]
  rw [show (φ t₁ - φ t₂) ^ 2 / (M₀ ^ 2 * (t₂ - t₁)) =
    (1 / M₀ ^ 2) * ((φ t₁ - φ t₂) ^ 2 / (t₂ - t₁)) by
    field_simp [hM₀.ne', (sub_pos.mpr hlt).ne'] ]
  exact mul_le_mul_of_nonneg_left (integral_sq_ge_sq_div hI hcd ht₁ ht₂ hlt) (by positivity)

/-- **Corollary (`cHineq`, `single.tex:1029–1053`, non-strict multiplied form)**: For all
`t₁ ≤ t₂` in `I`, `(t₂ - t₁) * (H_φ(t₁) - H_φ(t₂)) ≥ (φ(t₁) - φ(t₂))² / M₀²`. -/
theorem hubble_inequality_mul {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (h : IsCosmoCurve M₀ Φ I φ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hle : t₁ ≤ t₂) :
    (φ t₁ - φ t₂) ^ 2 / M₀ ^ 2 ≤
      (t₂ - t₁) * (dynamicalReduction (rescaledHubble M₀ Φ) φ I t₁ -
        dynamicalReduction (rescaledHubble M₀ Φ) φ I t₂) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · have hdt : 0 < t₂ - t₁ := sub_pos.mpr hlt
    rw [show (φ t₁ - φ t₂) ^ 2 / M₀ ^ 2 =
      (t₂ - t₁) * ((φ t₁ - φ t₂) ^ 2 / (M₀ ^ 2 * (t₂ - t₁))) by field_simp [hdt.ne'] ]
    exact mul_le_mul_of_nonneg_left (hubble_inequality hM₀ hΦ h ht₁ ht₂ hlt) hdt.le

/-- **Proposition (`prop:regdissip`, `single.tex:1055–1076`)**: For a regular curve `φ : I → ℝ`,
the cosmological equation, the Hubble dissipation equation `dH_φ/dt = -φ'² / M₀²`, and the regular
flow orbit equation for `v_φ` are pairwise equivalent. -/
theorem prop_regdissip {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    (IsCosmoCurve M₀ Φ I φ ↔
      ∀ t ∈ I, derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
        -(derivWithin φ I t ^ 2 / M₀ ^ 2)) ∧
      ((∀ t ∈ I, derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
        -(derivWithin φ I t ^ 2 / M₀ ^ 2)) ↔
        ∀ x ∈ φ '' I,
          derivWithin (speedFn I φ) (φ '' I) x =
            -rescaledHubble M₀ Φ (x, speedFn I φ x) - deriv Φ x / speedFn I φ x) := by
  rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, hne⟩
  have hH_eq_speed : EqOn (dynamicalReduction (rescaledHubble M₀ Φ) φ I)
      (fun t ↦ rescaledHubble M₀ Φ (φ t, speedFn I φ (φ t))) I := fun t ht ↦ by
    dsimp only; rw [dynamicalReduction_apply, speedFn_comp_eq_derivWithin hφ ht]
  have hH_chain : ∀ t ∈ I, derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
      ((speedFn I φ (φ t) * derivWithin (speedFn I φ) (φ '' I) (φ t) + deriv Φ (φ t)) /
        (M₀ ^ 2 * rescaledHubble M₀ Φ (φ t, speedFn I φ (φ t)))) *
        derivWithin φ I t := fun t ht ↦ by
    have hv_d := ((contDiffOn_speedFn hφ).differentiableOn (by simp) (φ t)
      ⟨t, ht, rfl⟩).hasDerivWithinAt
    have hΦ_d := (hΦ.contDiff.differentiable (by simp) (φ t)).hasDerivAt
    have harg_pos : 0 < speedFn I φ (φ t) ^ 2 + 2 * Φ (φ t) := by
      linarith [sq_nonneg (speedFn I φ (φ t)), hΦ.pos (φ t)]
    have harg_d : HasDerivWithinAt (fun x ↦ speedFn I φ x ^ 2 + 2 * Φ x)
        (2 * speedFn I φ (φ t) * derivWithin (speedFn I φ) (φ '' I) (φ t) + 2 * deriv Φ (φ t))
        (φ '' I) (φ t) := by
      convert (hv_d.pow 2).add ((hΦ_d.hasDerivWithinAt).const_mul 2) using 1; ring
    have hHx_d : HasDerivWithinAt (fun x ↦ rescaledHubble M₀ Φ (x, speedFn I φ x))
        ((speedFn I φ (φ t) * derivWithin (speedFn I φ) (φ '' I) (φ t) + deriv Φ (φ t)) /
          (M₀ ^ 2 * rescaledHubble M₀ Φ (φ t, speedFn I φ (φ t)))) (φ '' I) (φ t) := by
      rw [show (fun x ↦ rescaledHubble M₀ Φ (x, speedFn I φ x)) =
          fun x ↦ Real.sqrt (speedFn I φ x ^ 2 + 2 * Φ x) / M₀ from
        funext fun x ↦ rescaledHubble_apply M₀ Φ x (speedFn I φ x)]
      convert (harg_d.sqrt harg_pos.ne').div_const M₀ using 1
      rw [rescaledHubble_apply]; have hsq_pos := Real.sqrt_pos.mpr harg_pos
      field_simp [hM₀.ne', hsq_pos.ne']
    exact ((hHx_d.comp t (hcd.differentiableOn (by simp) t ht).hasDerivWithinAt
      (mapsTo_image φ I)).congr hH_eq_speed (hH_eq_speed ht)).derivWithin (hI.uniqueDiffOn t ht)
  have h1 : IsCosmoCurve M₀ Φ I φ →
      ∀ t ∈ I, derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
        -(derivWithin φ I t ^ 2 / M₀ ^ 2) := fun hc t ht ↦
    ((hasDerivWithinAt_dynamicalReduction_dissip hM₀ hΦ hc ht).2).derivWithin
      (hI.uniqueDiffOn t ht)
  have h2 : (∀ t ∈ I, derivWithin (dynamicalReduction (rescaledHubble M₀ Φ) φ I) I t =
      -(derivWithin φ I t ^ 2 / M₀ ^ 2)) →
      ∀ x ∈ φ '' I, derivWithin (speedFn I φ) (φ '' I) x =
        -rescaledHubble M₀ Φ (x, speedFn I φ x) - deriv Φ x / speedFn I φ x := by
    rintro hdiss _ ⟨t, ht, rfl⟩
    have hdt := hdiss t ht; rw [hH_chain t ht] at hdt
    have hv_eq := speedFn_comp_eq_derivWithin hφ ht; have hv_ne := hne t ht
    have hH_pos := rescaledHubble_pos hM₀ hΦ.pos (φ t, speedFn I φ (φ t))
    rw [hv_eq] at hdt hH_pos ⊢; field_simp [hM₀.ne', hv_ne, hH_pos.ne'] at hdt ⊢; linarith
  have h3 := (prop_floworbiteq hM₀ hΦ hφ).mpr
  exact ⟨⟨h1, fun hdiss ↦ h3 (h2 hdiss)⟩, ⟨h2, fun horb ↦ h1 (h3 horb)⟩⟩

end Papers.arxiv_2211_10610
