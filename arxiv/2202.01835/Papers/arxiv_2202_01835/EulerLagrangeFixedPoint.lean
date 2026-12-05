module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01835.FixedPointIntegrand

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact

/-!
# Uniqueness, Local Existence, and Right-Extension of Fixed-Point Solutions

This module establishes uniqueness, local existence, and local right-extension for continuous
positive sub-horizon solutions of the Volterra fixed-point formulation of the radial
Euler--Lagrange equation from Håkan Andréasson and Markus Kunze, *Static solutions to the
spherically symmetric Einstein-Vlasov system: a particle-number-Casimir approach*
(arXiv:2202.01835). All results are proved under standard Lean axioms.

## Main declarations

- **Structural congruence and restriction**: `massFunction_congr`, `fixedPointIntegrand_congr`,
  `isFixedPointSol_mono_radius`, `isFixedPointSol_congr`, `isFixedPointSol_apply_zero`.
- **Uniqueness via Gronwall's inequality**: `eqOn_of_isFixedPointSol`.
- **Local existence via Banach's fixed-point theorem**: `IsLocalRadius`, `isLocalRadius_def`,
  `isLocalRadius_iff`, `exists_isLocalRadius`, `exists_isFixedPointSol_local`,
  `eqOn_of_isFixedPointSol_local`.
- **Local right-extension beyond a positive sub-horizon endpoint**:
  `exists_extension_of_isFixedPointSol`.

## Source correspondence

- Section 4 (, lines 842--874): `eqOn_of_isFixedPointSol`.
- Section 4 (, , lines 876--929): `IsLocalRadius`,
  `exists_isLocalRadius`, `exists_isFixedPointSol_local`, `eqOn_of_isFixedPointSol_local`.
- Section 4 (local right-extension argument, lines 1145--1150):
  `exists_extension_of_isFixedPointSol`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2202_01835

section BasicProperties

/-- The mass function `m(r)` depends on `\rho` only through its restriction to `[0, r]`. -/
theorem massFunction_congr {ρ ρ' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn ρ ρ' (Set.Icc 0 r)) :
    massFunction ρ r = massFunction ρ' r := by
  rw [massFunction_def, massFunction_def]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hr] at hs
  rw [h hs]

/-- The fixed-point integrand `I_\rho(r)` depends on `\rho` only through its restriction to
`[0, r]`. -/
theorem fixedPointIntegrand_congr {α σ r : ℝ} {ρ ρ' : ℝ → ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn ρ ρ' (Set.Icc 0 r)) :
    fixedPointIntegrand α σ ρ r = fixedPointIntegrand α σ ρ' r := by
  have hrr : ρ r = ρ' r := h ⟨hr, le_rfl⟩
  have hm : massFunction ρ r = massFunction ρ' r := massFunction_congr hr h
  rw [fixedPointIntegrand_def, fixedPointIntegrand_def, hrr, compactnessRatio_def,
    compactnessRatio_def, hm]

/-- Any solution of the Volterra fixed-point equation on `[0, R_2]` restricts to a solution on
`[0, R_1]` whenever `R_1 \le R_2`. -/
theorem isFixedPointSol_mono_radius {α σ η R₁ R₂ : ℝ} {ρ : ℝ → ℝ}
    (hR : R₁ ≤ R₂) (hsol : IsFixedPointSol α σ η R₂ ρ) :
    IsFixedPointSol α σ η R₁ ρ := by
  rw [isFixedPointSol_iff] at hsol ⊢
  exact fun r hr ↦ hsol r ⟨hr.1, hr.2.trans hR⟩

/-- Whether a density profile solves the Volterra fixed-point equation on `[0, R]` depends only on
its values on `[0, R]`. -/
theorem isFixedPointSol_congr {α σ η R : ℝ} {ρ ρ' : ℝ → ℝ}
    (h : Set.EqOn ρ ρ' (Set.Icc 0 R)) :
    IsFixedPointSol α σ η R ρ ↔ IsFixedPointSol α σ η R ρ' := by
  rw [isFixedPointSol_iff, isFixedPointSol_iff]
  constructor <;> intro hsol r hr
  · rw [← h hr, hsol r hr]; congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    exact fixedPointIntegrand_congr hs.1 (h.mono (Icc_subset_Icc le_rfl (hs.2.trans hr.2)))
  · rw [h hr, hsol r hr]; congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    exact fixedPointIntegrand_congr hs.1 (h.symm.mono (Icc_subset_Icc le_rfl (hs.2.trans hr.2)))

/-- Any fixed-point solution on `[0, R]` with `0 \le R` satisfies `\rho(0) = \eta`. -/
theorem isFixedPointSol_apply_zero {α σ η R : ℝ} {ρ : ℝ → ℝ} (hR : 0 ≤ R)
    (hsol : IsFixedPointSol α σ η R ρ) : ρ 0 = η := by
  have h := (isFixedPointSol_iff α σ η R ρ).1 hsol 0 ⟨le_rfl, hR⟩
  simpa using h

end BasicProperties

section Uniqueness

private noncomputable def runningMax (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (g '' Set.Icc 0 r)

private lemma exists_mem_Icc_eq_runningMax {g : ℝ → ℝ} {R r : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr : r ∈ Set.Icc 0 R) :
    ∃ s ∈ Set.Icc 0 r, runningMax g r = g s ∧ ∀ t ∈ Set.Icc 0 r, g t ≤ g s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1⟩
    (hg.mono (Icc_subset_Icc le_rfl hr.2))
  have hgreat : IsGreatest (g '' Set.Icc 0 r) (g s) :=
    ⟨mem_image_of_mem g hs, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hmax ht⟩
  exact ⟨s, hs, hgreat.csSup_eq, fun t ht ↦ hmax ht⟩

private lemma le_runningMax {g : ℝ → ℝ} {R r s : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr : r ∈ Set.Icc 0 R) (hs : s ∈ Set.Icc 0 r) :
    g s ≤ runningMax g r := by
  obtain ⟨s₀, _, heq, hmax⟩ := exists_mem_Icc_eq_runningMax hg hr
  exact heq.symm ▸ hmax s hs

private lemma runningMax_le {g : ℝ → ℝ} {R r M : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr : r ∈ Set.Icc 0 R)
    (hM : ∀ s ∈ Set.Icc 0 r, g s ≤ M) :
    runningMax g r ≤ M := by
  obtain ⟨s₀, hs₀, heq, _⟩ := exists_mem_Icc_eq_runningMax hg hr
  exact heq.symm ▸ hM s₀ hs₀

private lemma runningMax_mono {g : ℝ → ℝ} {R r₁ r₂ : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr₁ : r₁ ∈ Set.Icc 0 R) (hr₂ : r₂ ∈ Set.Icc 0 R)
    (h12 : r₁ ≤ r₂) :
    runningMax g r₁ ≤ runningMax g r₂ :=
  runningMax_le hg hr₁ fun _ hs ↦ le_runningMax hg hr₂ ⟨hs.1, hs.2.trans h12⟩

private lemma continuousOn_runningMax {g : ℝ → ℝ} {R : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 R)) :
    ContinuousOn (runningMax g) (Set.Icc 0 R) := by
  refine UniformContinuousOn.continuousOn ?_
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨δ, hδ, fun r₁ hr₁ r₂ hr₂ hdist ↦ ?_⟩
  wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [dist_comm]
    exact this r₂ hr₂ r₁ hr₁ (by rwa [dist_comm]) (le_of_not_ge h12)
  have hmono : runningMax g r₁ ≤ runningMax g r₂ := runningMax_mono hg hr₁ hr₂ h12
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono)]
  obtain ⟨s₂, hs₂, heq₂, _⟩ := exists_mem_Icc_eq_runningMax hg hr₂
  rw [heq₂]
  by_cases hs : s₂ ≤ r₁
  · have hle : g s₂ ≤ runningMax g r₁ := le_runningMax hg hr₁ ⟨hs₂.1, hs⟩
    linarith
  · have hs_lt : r₁ < s₂ := not_le.1 hs
    have hs₂_mem : s₂ ∈ Set.Icc 0 R := ⟨hs₂.1, hs₂.2.trans hr₂.2⟩
    have hdist_s : dist s₂ r₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs_lt)]
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)] at hdist
      linarith [hs₂.2]
    have hg_lt : |g s₂ - g r₁| < ε := by
      simpa only [Real.dist_eq] using huc s₂ hs₂_mem r₁ hr₁ hdist_s
    have hgr₁ : g r₁ ≤ runningMax g r₁ := le_runningMax hg hr₁ ⟨hr₁.1, le_rfl⟩
    linarith [(abs_lt.1 hg_lt).2]

private lemma gronwall_zero_of_le_integral {R K : ℝ} {Δ : ℝ → ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hΔ_cont : ContinuousOn Δ (Set.Icc 0 R))
    (hΔ_nn : ∀ r ∈ Set.Icc 0 R, 0 ≤ Δ r)
    (hΔ_le : ∀ r ∈ Set.Icc 0 R, Δ r ≤ K * ∫ s in (0 : ℝ)..r, Δ s) :
    ∀ r ∈ Set.Icc 0 R, Δ r = 0 := by
  let Δ_ext : ℝ → ℝ := fun s ↦ Δ (max 0 (min s R))
  have hΔ_ext_cont : Continuous Δ_ext :=
    hΔ_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun s ↦
      ⟨le_max_left 0 _, max_le hR (min_le_right s R)⟩
  have hΔ_ext_eq : ∀ s ∈ Set.Icc 0 R, Δ_ext s = Δ s := fun s hs ↦ by
    dsimp only [Δ_ext]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let J : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, Δ_ext s
  have hJ_eq : ∀ r ∈ Set.Icc 0 R, J r = ∫ s in (0 : ℝ)..r, Δ s := fun r hr ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    exact hΔ_ext_eq s ⟨hs.1, hs.2.trans hr.2⟩
  have hJ_deriv : ∀ r : ℝ, HasDerivAt J (Δ_ext r) r := fun r ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hΔ_ext_cont.intervalIntegrable 0 r)
      (hΔ_ext_cont.stronglyMeasurableAtFilter _ _) hΔ_ext_cont.continuousAt).hasDerivAt
  let G : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * J r
  have hG_deriv : ∀ r : ℝ,
      HasDerivAt G (Real.exp (-K * r) * (Δ_ext r - K * J r)) r := fun r ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-K * x)) (Real.exp (-K * r) * (-K)) r := by
      have h1 := ((hasDerivAt_id r).const_mul (-K)).exp
      simpa only [id_eq, mul_one] using h1
    have hprod := hexp.mul (hJ_deriv r)
    convert hprod using 1; ring
  have hG_anti : AntitoneOn G (Set.Icc 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
      (fun r _ ↦ (hG_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hG_deriv r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have hr_mem : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2.le⟩
    rw [(hG_deriv r).deriv, hΔ_ext_eq r hr_mem, hJ_eq r hr_mem]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (hΔ_le r hr_mem))
  intro r hr
  have hG_le : G r ≤ G 0 := hG_anti ⟨le_rfl, hR⟩ hr hr.1
  have hG0 : G 0 = 0 := by simp [G, J]
  have hJ_nonpos : J r ≤ 0 := by
    rw [hG0] at hG_le
    exact nonpos_of_mul_nonpos_right hG_le (Real.exp_pos _)
  rw [hJ_eq r hr] at hJ_nonpos
  have hle0 : Δ r ≤ 0 := (hΔ_le r hr).trans (mul_nonpos_of_nonneg_of_nonpos hK hJ_nonpos)
  exact le_antisymm hle0 (hΔ_nn r hr)

/-- Two continuous positive sub-horizon solutions of the Volterra fixed-point equation on `[0, R]`
with the same central density coincide on `[0, R]`. -/
theorem eqOn_of_isFixedPointSol {α σ η R : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hρ_bd : ∀ r ∈ Set.Icc 0 R, 0 < ρ r ∧ ρ r ≤ η)
    (hρ'_bd : ∀ r ∈ Set.Icc 0 R, 0 < ρ' r ∧ ρ' r ≤ η)
    (hcomp : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1)
    (hcomp' : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ') r < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hsol' : IsFixedPointSol α σ η R ρ') :
    Set.EqOn ρ ρ' (Set.Icc 0 R) := by
  obtain ⟨CHat, hCHat_pos, hLip⟩ := abs_fixedPointIntegrand_sub_le hα hσ hη hη_le hR hρ hρ'
    hρ_bd hρ'_bd hcomp hcomp'
  set A₁ : ℝ := constC10 σ * CHat *
    (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
        (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
      η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
      α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * R
  set A₂ : ℝ := constC10 σ * CHat *
    (R ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
      α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)))
  set Ctilde : ℝ := max A₁ A₂
  have hc10_pos : 0 < constC10 σ := constC10_pos hσ
  have hCtilde_nn : 0 ≤ Ctilde := le_trans (by positivity : 0 ≤ A₁) (le_max_left A₁ A₂)
  let g : ℝ → ℝ := fun s ↦ |ρ' s - ρ s|
  have hg_cont : ContinuousOn g (Set.Icc 0 R) := (hρ'.sub hρ).abs
  let Δ : ℝ → ℝ := runningMax g
  have hΔ_cont : ContinuousOn Δ (Set.Icc 0 R) := continuousOn_runningMax hg_cont
  have hΔ_nn : ∀ r ∈ Set.Icc 0 R, 0 ≤ Δ r := fun r hr ↦
    (abs_nonneg _).trans (le_runningMax hg_cont hr ⟨hr.1, le_rfl⟩)
  have hI_cont : ContinuousOn (fixedPointIntegrand α σ ρ) (Set.Icc 0 R) :=
    continuousOn_fixedPointIntegrand hα hσ hR hρ (fun s hs ↦ (hρ_bd s hs).1) hcomp
  have hI'_cont : ContinuousOn (fixedPointIntegrand α σ ρ') (Set.Icc 0 R) :=
    continuousOn_fixedPointIntegrand hα hσ hR hρ' (fun s hs ↦ (hρ'_bd s hs).1) hcomp'
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  set cκ : ℝ := 1 / (4 * Real.pi * casimirKappa σ ^ 2)
  have hcκ_pos : 0 < cκ := by positivity
  set K : ℝ := cκ * Ctilde * (1 + R)
  have hK_nn : 0 ≤ K := by positivity
  have hI_bd : ∀ s ∈ Set.Icc 0 R,
      |fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s| ≤
        Ctilde * (1 + R) * Δ s := by
    intro s hs
    have h1 := hLip s hs
    have hgs : g s ≤ Δ s := le_runningMax hg_cont hs ⟨hs.1, le_rfl⟩
    have hint_g : ∫ τ in (0 : ℝ)..s, g τ ≤ s * Δ s := by
      have hi_g : IntervalIntegrable g volume 0 s :=
        (hg_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
      have hmono := intervalIntegral.integral_mono_on hs.1 hi_g intervalIntegrable_const
        fun τ hτ ↦ le_runningMax hg_cont hs hτ
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hint_le : ∫ τ in (0 : ℝ)..s, g τ ≤ R * Δ s :=
      hint_g.trans (mul_le_mul_of_nonneg_right hs.2 (hΔ_nn s hs))
    have hJ_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, g τ :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
    have hA1 : A₁ * g s ≤ Ctilde * Δ s :=
      mul_le_mul (le_max_left A₁ A₂) hgs (abs_nonneg _) hCtilde_nn
    have hA2 : A₂ * ∫ τ in (0 : ℝ)..s, g τ ≤ Ctilde * (R * Δ s) :=
      mul_le_mul (le_max_right A₁ A₂) hint_le hJ_nn hCtilde_nn
    linarith
  have hg_le : ∀ rb ∈ Set.Icc 0 R, g rb ≤ K * ∫ s in (0 : ℝ)..rb, Δ s := by
    intro rb hrb
    have hi : IntervalIntegrable (fixedPointIntegrand α σ ρ) volume 0 rb :=
      (hI_cont.mono (Icc_subset_Icc le_rfl hrb.2)).intervalIntegrable_of_Icc hrb.1
    have hi' : IntervalIntegrable (fixedPointIntegrand α σ ρ') volume 0 rb :=
      (hI'_cont.mono (Icc_subset_Icc le_rfl hrb.2)).intervalIntegrable_of_Icc hrb.1
    have hsub : ρ' rb - ρ rb =
        -(cκ * ∫ s in (0 : ℝ)..rb,
          (fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s)) := by
      rw [(isFixedPointSol_iff α σ η R ρ').1 hsol' rb hrb,
        (isFixedPointSol_iff α σ η R ρ).1 hsol rb hrb, intervalIntegral.integral_sub hi' hi]
      dsimp only [cκ]; ring
    have hi_abs : IntervalIntegrable
        (fun s ↦ |fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s|) volume 0 rb :=
      (((hI'_cont.sub hI_cont).abs).mono
        (Icc_subset_Icc le_rfl hrb.2)).intervalIntegrable_of_Icc hrb.1
    have hi_Δ : IntervalIntegrable (fun s ↦ Ctilde * (1 + R) * Δ s) volume 0 rb :=
      ((continuousOn_const.mul hΔ_cont).mono
        (Icc_subset_Icc le_rfl hrb.2)).intervalIntegrable_of_Icc hrb.1
    have hint_le : ∫ s in (0 : ℝ)..rb,
          |fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s| ≤
        Ctilde * (1 + R) * ∫ s in (0 : ℝ)..rb, Δ s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hrb.1 hi_abs hi_Δ fun s hs ↦
        hI_bd s ⟨hs.1, hs.2.trans hrb.2⟩
    calc
      g rb = |ρ' rb - ρ rb| := rfl
      _ = cκ * |∫ s in (0 : ℝ)..rb,
            (fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s)| := by
          rw [hsub, abs_neg, abs_mul, abs_of_pos hcκ_pos]
      _ ≤ cκ * ∫ s in (0 : ℝ)..rb,
            |fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hrb.1) hcκ_pos.le
      _ ≤ cκ * (Ctilde * (1 + R) * ∫ s in (0 : ℝ)..rb, Δ s) :=
          mul_le_mul_of_nonneg_left hint_le hcκ_pos.le
      _ = K * ∫ s in (0 : ℝ)..rb, Δ s := by dsimp only [K]; ring
  have hΔ_le : ∀ r ∈ Set.Icc 0 R, Δ r ≤ K * ∫ s in (0 : ℝ)..r, Δ s := by
    intro r hr
    refine runningMax_le hg_cont hr fun rb hrb ↦ ?_
    have hrb_mem : rb ∈ Set.Icc 0 R := ⟨hrb.1, hrb.2.trans hr.2⟩
    have hi1 : IntervalIntegrable Δ volume 0 rb :=
      (hΔ_cont.mono (Icc_subset_Icc le_rfl hrb_mem.2)).intervalIntegrable_of_Icc hrb.1
    have hi2 : IntervalIntegrable Δ volume rb r :=
      (hΔ_cont.mono (Icc_subset_Icc hrb.1 hr.2)).intervalIntegrable_of_Icc hrb.2
    have hnn_tail : 0 ≤ ∫ s in rb..r, Δ s :=
      intervalIntegral.integral_nonneg hrb.2 fun s hs ↦ hΔ_nn s ⟨hrb.1.trans hs.1, hs.2.trans hr.2⟩
    have hint_mono : ∫ s in (0 : ℝ)..rb, Δ s ≤ ∫ s in (0 : ℝ)..r, Δ s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      linarith
    exact (hg_le rb hrb_mem).trans (mul_le_mul_of_nonneg_left hint_mono hK_nn)
  have hΔ_zero := gronwall_zero_of_le_integral hR.le hK_nn hΔ_cont hΔ_nn hΔ_le
  intro r hr
  have hgr_le : |ρ' r - ρ r| ≤ 0 := by
    have h1 : g r ≤ Δ r := le_runningMax hg_cont hr ⟨hr.1, le_rfl⟩
    rw [hΔ_zero r hr] at h1
    exact h1
  have hgr_eq : |ρ' r - ρ r| = 0 := le_antisymm hgr_le (abs_nonneg _)
  exact (sub_eq_zero.1 (abs_eq_zero.1 hgr_eq)).symm

end Uniqueness

section LocalExistence

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    ContinuousOn (fun r ↦ ∫ s in a..r, g s) (Set.Icc a b) := by
  have hi : IntegrableOn g (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hg.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hi

private lemma isClosed_fixedPointBox {a b : ℝ} (x0 : Set.Icc a b) (c lo hi : ℝ) :
    IsClosed {f : Set.Icc a b →ᵇ ℝ | f x0 = c ∧ ∀ x : Set.Icc a b, lo ≤ f x ∧ f x ≤ hi} := by
  have hev : ∀ x : Set.Icc a b, Continuous fun f : Set.Icc a b →ᵇ ℝ ↦ f x :=
    fun x ↦ (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  have hset : {f : Set.Icc a b →ᵇ ℝ | f x0 = c ∧ ∀ x, lo ≤ f x ∧ f x ≤ hi} =
      {f | f x0 = c} ∩ ⋂ x, ({f | lo ≤ f x} ∩ {f | f x ≤ hi}) := by
    ext f; simp
  rw [hset]
  exact (isClosed_eq (hev x0) continuous_const).inter
    (isClosed_iInter fun x ↦
      (isClosed_le continuous_const (hev x)).inter (isClosed_le (hev x) continuous_const))

/-- Quantitative smallness conditions on a local radius `R \in (0, 1]` ensuring that the Volterra
fixed-point operator is a `1/2`-contraction preserving `\eta / 2 \le \rho \le \eta` and
`2 m(r)/r \le 1/2`. -/
def IsLocalRadius (α σ η R : ℝ) : Prop :=
  R ∈ Set.Ioc 0 1 ∧
  (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η) * R ^ 2 ≤
    2 * Real.pi * casimirKappa σ ^ 2 / constC9 σ ∧
  η * R ^ 2 ≤ 3 / (16 * Real.pi) ∧
  constCBar α σ η * R ^ 2 ≤ 2 * Real.pi * casimirKappa σ ^ 2 / 3

theorem isLocalRadius_def (α σ η R : ℝ) :
    IsLocalRadius α σ η R ↔
      R ∈ Set.Ioc 0 1 ∧
      (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η) * R ^ 2 ≤
        2 * Real.pi * casimirKappa σ ^ 2 / constC9 σ ∧
      η * R ^ 2 ≤ 3 / (16 * Real.pi) ∧
      constCBar α σ η * R ^ 2 ≤ 2 * Real.pi * casimirKappa σ ^ 2 / 3 := Iff.rfl

@[simp] theorem isLocalRadius_iff (α σ η R : ℝ) :
    IsLocalRadius α σ η R ↔
      R ∈ Set.Ioc 0 1 ∧
      (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η) * R ^ 2 ≤
        2 * Real.pi * casimirKappa σ ^ 2 / constC9 σ ∧
      η * R ^ 2 ≤ 3 / (16 * Real.pi) ∧
      constCBar α σ η * R ^ 2 ≤ 2 * Real.pi * casimirKappa σ ^ 2 / 3 := Iff.rfl

/-- For every positive triple `(\alpha, \sigma, \eta)` there exists a local radius satisfying all
smallness conditions. -/
theorem exists_isLocalRadius {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) :
    ∃ R, IsLocalRadius α σ η R := by
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hc9_pos : 0 < constC9 σ := constC9_pos hσ
  have hcBar_pos : 0 < constCBar α σ η := constCBar_pos hα hσ hη
  set A : ℝ := α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η
  have hA_pos : 0 < A := by positivity
  set B₁ : ℝ := (2 * Real.pi * casimirKappa σ ^ 2 / constC9 σ) / A
  set B₂ : ℝ := (3 / (16 * Real.pi)) / η
  set B₃ : ℝ := (2 * Real.pi * casimirKappa σ ^ 2 / 3) / constCBar α σ η
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  have hB₃_pos : 0 < B₃ := by positivity
  set S : ℝ := min 1 (min B₁ (min B₂ B₃))
  have hS_pos : 0 < S := lt_min zero_lt_one (lt_min hB₁_pos (lt_min hB₂_pos hB₃_pos))
  have hS_le1 : S ≤ 1 := min_le_left _ _
  have hS_le1' : S ≤ B₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hS_le2 : S ≤ B₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hS_le3 : S ≤ B₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Real.sqrt S, ⟨Real.sqrt_pos.2 hS_pos, ?_⟩, ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt hS_le1
  · rw [Real.sq_sqrt hS_pos.le]
    exact (mul_le_mul_of_nonneg_left hS_le1' hA_pos.le).trans_eq (mul_div_cancel₀ _ hA_pos.ne')
  · rw [Real.sq_sqrt hS_pos.le]
    exact (mul_le_mul_of_nonneg_left hS_le2 hη.le).trans_eq (mul_div_cancel₀ _ hη.ne')
  · rw [Real.sq_sqrt hS_pos.le]
    exact (mul_le_mul_of_nonneg_left hS_le3 hcBar_pos.le).trans_eq
      (mul_div_cancel₀ _ hcBar_pos.ne')

private lemma compactnessRatio_le_half_of_le_eta {ρ : ℝ → ℝ} {η R r : ℝ}
    (hη : 0 < η) (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ_le : ∀ s ∈ Set.Icc 0 R, ρ s ≤ η)
    (hRη : η * R ^ 2 ≤ 3 / (16 * Real.pi)) (hr : r ∈ Set.Icc 0 R) :
    compactnessRatio (massFunction ρ) r ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp [compactnessRatio_def]
  · rw [compactnessRatio_eq_div]
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 r :=
      (((continuousOn_pow 2).mul hρ).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc
        hr_pos.le
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * η) volume 0 r :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 r
    have hint : ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * η :=
      intervalIntegral.integral_mono_on hr_pos.le hi1 hi2 fun s hs ↦
        mul_le_mul_of_nonneg_left (hρ_le s ⟨hs.1, hs.2.trans hr.2⟩) (sq_nonneg s)
    have heval : ∫ s in (0 : ℝ)..r, s ^ 2 * η = η * (r ^ 3 / 3) := by
      rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring
    have hm : massFunction ρ r ≤ (4 * Real.pi / 3) * η * r ^ 3 := by
      rw [massFunction_def]
      have hmul := mul_le_mul_of_nonneg_left (hint.trans_eq heval)
        (by positivity : 0 ≤ 4 * Real.pi)
      linarith
    have hdiv : 2 * massFunction ρ r / r ≤ (8 * Real.pi / 3) * η * r ^ 2 := by
      rw [div_le_iff₀ hr_pos]
      nlinarith [show r ^ 3 = r ^ 2 * r by ring]
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2 2
    have hstep : (8 * Real.pi / 3) * η * r ^ 2 ≤ (8 * Real.pi / 3) * (η * R ^ 2) := by
      have h1 : (8 * Real.pi / 3) * η * r ^ 2 ≤ (8 * Real.pi / 3) * η * R ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      linarith
    have hfin : (8 * Real.pi / 3) * (η * R ^ 2) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hRη (by positivity : 0 ≤ 8 * Real.pi / 3)
      refine h1.trans_eq ?_
      field_simp [Real.pi_pos.ne']; ring
    exact hdiv.trans (hstep.trans hfin)

private lemma massFunction_nonneg_of_nonneg {ρ : ℝ → ℝ} {R r : ℝ}
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s) (hr : r ∈ Set.Icc 0 R) :
    0 ≤ massFunction ρ r := by
  rw [massFunction_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr.1 fun s hs ↦ ?_)
  exact mul_nonneg (sq_nonneg s) (hρ_nn s ⟨hs.1, hs.2.trans hr.2⟩)

/-- Local existence of a positive sub-horizon fixed-point solution on `[0, R]` for any radius `R`
satisfying `IsLocalRadius`, constructed by Banach's fixed-point theorem. -/
theorem exists_isFixedPointSol_local {α σ η R : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hR : IsLocalRadius α σ η R) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Set.Icc 0 R) ∧ IsFixedPointSol α σ η R ρ ∧
      ρ 0 = η ∧
      (∀ r ∈ Set.Icc 0 R, η / 2 ≤ ρ r ∧ ρ r ≤ η) ∧
      (∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r ≤ 1 / 2) := by
  rcases hR with ⟨⟨hR_pos, hR_le1⟩, hR_c9, hR_mass, hR_cBar⟩
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hc9_pos : 0 < constC9 σ := constC9_pos hσ
  set cκ : ℝ := 1 / (4 * Real.pi * casimirKappa σ ^ 2)
  have hcκ_pos : 0 < cκ := by positivity
  let : CompactSpace (Set.Icc (0 : ℝ) R) := isCompact_iff_compactSpace.1 isCompact_Icc
  let x0 : Set.Icc (0 : ℝ) R := ⟨0, le_rfl, hR_pos.le⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) R := fun r ↦
    ⟨max 0 (min r R), le_max_left 0 _, max_le hR_pos.le (min_le_right r R)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let ext (f : Set.Icc (0 : ℝ) R →ᵇ ℝ) : ℝ → ℝ := fun r ↦ f (clamp r)
  have hext_cont : ∀ f : Set.Icc (0 : ℝ) R →ᵇ ℝ, Continuous (ext f) :=
    fun f ↦ f.continuous.comp hclamp_cont
  have hext_eq : ∀ (f : Set.Icc (0 : ℝ) R →ᵇ ℝ) {r : ℝ} (hr : r ∈ Set.Icc 0 R),
      ext f r = f ⟨r, hr⟩ := fun f r hr ↦ by
    dsimp only [ext, clamp]; congr 1; ext; dsimp only
    rw [min_eq_left hr.2, max_eq_right hr.1]
  let D : Set (Set.Icc (0 : ℝ) R →ᵇ ℝ) :=
    {f | f x0 = η ∧ (∀ x : Set.Icc (0 : ℝ) R, η / 2 ≤ f x ∧ f x ≤ η) ∧
      ∀ x : Set.Icc (0 : ℝ) R, compactnessRatio (massFunction (ext f)) x.1 ≤ 1 / 2}
  have hD_eq : D = {f | f x0 = η ∧ ∀ x : Set.Icc (0 : ℝ) R, η / 2 ≤ f x ∧ f x ≤ η} := by
    ext f
    refine ⟨fun hf ↦ ⟨hf.1, hf.2.1⟩, fun hf ↦ ⟨hf.1, hf.2, fun x ↦ ?_⟩⟩
    exact compactnessRatio_le_half_of_le_eta hη (hext_cont f).continuousOn
      (fun s hs ↦ by rw [hext_eq f hs]; exact (hf.2 ⟨s, hs⟩).2) hR_mass x.2
  have hD_closed : IsClosed D := by
    rw [hD_eq]; exact isClosed_fixedPointBox x0 η (η / 2) η
  have hconst_mem : BoundedContinuousFunction.const (Set.Icc (0 : ℝ) R) η ∈ D := by
    rw [hD_eq]
    exact ⟨rfl, fun _ ↦ ⟨by simp only [BoundedContinuousFunction.const_apply]; linarith, le_rfl⟩⟩
  have : CompleteSpace D := hD_closed.completeSpace_coe
  have : Nonempty D := ⟨⟨BoundedContinuousFunction.const _ η, hconst_mem⟩⟩
  have hI_cont_D : ∀ u : D, ContinuousOn (fixedPointIntegrand α σ (ext u.1)) (Set.Icc 0 R) := by
    intro u
    refine continuousOn_fixedPointIntegrand hα hσ hR_pos (hext_cont u.1).continuousOn
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [hext_eq u.1 hr]; linarith [(u.2.2.1 ⟨r, hr⟩).1]
    · exact lt_of_le_of_lt (u.2.2.2 ⟨r, hr⟩) (by norm_num)
  let Φ (u : D) (r : ℝ) : ℝ :=
    η - cκ * ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ (ext u.1) s
  have hΦ_cont : ∀ u : D, ContinuousOn (Φ u) (Set.Icc 0 R) := fun u ↦
    continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_primitive_Icc hR_pos.le (hI_cont_D u)))
  let F_raw (u : D) : Set.Icc (0 : ℝ) R →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ Φ u x.1, (hΦ_cont u).domRestrict⟩
  have hF_mem : ∀ u : D, F_raw u ∈ D := by
    intro u
    rw [hD_eq]
    refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
    · change Φ u 0 = η; simp [Φ]
    · change η / 2 ≤ η - cκ * ∫ s in (0 : ℝ)..x.1, fixedPointIntegrand α σ (ext u.1) s
      set M : ℝ := constC9 σ *
        (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)) + η ^ 2) * R
      have hbd_s : ∀ s ∈ Set.Icc 0 x.1, fixedPointIntegrand α σ (ext u.1) s ≤ M := fun s hs ↦
        fixedPointIntegrand_le_c9 hα hσ hη hη_le (hext_cont u.1).continuousOn
          (fun t ht ↦ by
            rw [hext_eq u.1 ht]
            exact ⟨by linarith [(u.2.2.1 ⟨t, ht⟩).1], (u.2.2.1 ⟨t, ht⟩).2⟩)
          (u.2.2.2 ⟨s, ⟨hs.1, hs.2.trans x.2.2⟩⟩) ⟨hs.1, hs.2.trans x.2.2⟩
      have hi : IntervalIntegrable (fixedPointIntegrand α σ (ext u.1)) volume 0 x.1 :=
        ((hI_cont_D u).mono (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
      have hint_le : ∫ s in (0 : ℝ)..x.1, fixedPointIntegrand α σ (ext u.1) s ≤ x.1 * M := by
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on x.2.1 hi intervalIntegrable_const hbd_s
      have hM_nn : 0 ≤ M := by positivity
      have hRM : x.1 * M ≤ R * M := mul_le_mul_of_nonneg_right x.2.2 hM_nn
      have hη_exp : η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η = η ^ (4 * (1 + σ) / (3 + 2 * σ)) := by
        rw [← Real.rpow_add_one hη.ne']; congr 1; field_simp; ring
      have hRM_eq : cκ * (R * M) =
          (constC9 σ * η / (4 * Real.pi * casimirKappa σ ^ 2)) *
            ((α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η) * R ^ 2) := by
        dsimp only [cκ, M]
        have h1 : α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)) + η ^ 2 =
            η * (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) + η) := by
          rw [← hη_exp]; ring
        rw [h1]; ring
      have hRM_le : cκ * (R * M) ≤ η / 2 := by
        rw [hRM_eq]
        have hfac_nn : 0 ≤ constC9 σ * η / (4 * Real.pi * casimirKappa σ ^ 2) := by positivity
        refine (mul_le_mul_of_nonneg_left hR_c9 hfac_nn).trans_eq ?_
        field_simp [hc9_pos.ne', Real.pi_pos.ne', hk_pos.ne']; ring
      have hle : cκ * ∫ s in (0 : ℝ)..x.1, fixedPointIntegrand α σ (ext u.1) s ≤ η / 2 :=
        (mul_le_mul_of_nonneg_left (hint_le.trans hRM) hcκ_pos.le).trans hRM_le
      linarith
    · change η - cκ * ∫ s in (0 : ℝ)..x.1, fixedPointIntegrand α σ (ext u.1) s ≤ η
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..x.1, fixedPointIntegrand α σ (ext u.1) s := by
        refine intervalIntegral.integral_nonneg x.2.1 fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 R := ⟨hs.1, hs.2.trans x.2.2⟩
        have hρ_nn : ∀ t ∈ Set.Icc 0 R, 0 ≤ ext u.1 t := fun t ht ↦ by
          rw [hext_eq u.1 ht]; linarith [(u.2.2.1 ⟨t, ht⟩).1]
        exact fixedPointIntegrand_nonneg hα hσ hs.1 (hρ_nn s hs_mem)
          (massFunction_nonneg_of_nonneg hρ_nn hs_mem)
          (lt_of_le_of_lt (u.2.2.2 ⟨s, hs_mem⟩) (by norm_num))
      nlinarith
  let F : D → D := fun u ↦ ⟨F_raw u, hF_mem u⟩
  have hF_contr : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (F_raw u) (F_raw v) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    rw [Real.dist_eq]
    have hdiff : F_raw u x - F_raw v x =
        cκ * ∫ s in (0 : ℝ)..x.1,
          (fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s) := by
      change Φ u x.1 - Φ v x.1 = _
      have hi_u : IntervalIntegrable (fixedPointIntegrand α σ (ext u.1)) volume 0 x.1 :=
        ((hI_cont_D u).mono (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
      have hi_v : IntervalIntegrable (fixedPointIntegrand α σ (ext v.1)) volume 0 x.1 :=
        ((hI_cont_D v).mono (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
      dsimp only [Φ]
      rw [intervalIntegral.integral_sub hi_v hi_u]; ring
    have hLip_s : ∀ s ∈ Set.Icc 0 x.1,
        |fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s| ≤
          constCBar α σ η * R * (R ^ 2 + 2) * dist u.1 v.1 := by
      intro s hs
      have hs_mem : s ∈ Set.Icc 0 R := ⟨hs.1, hs.2.trans x.2.2⟩
      have h1 := abs_fixedPointIntegrand_sub_le_cBar hα hσ hη hη_le
        (hext_cont u.1).continuousOn (hext_cont v.1).continuousOn
        (fun t ht ↦ by rw [hext_eq u.1 ht]; exact u.2.2.1 ⟨t, ht⟩)
        (fun t ht ↦ by rw [hext_eq v.1 ht]; exact v.2.2.1 ⟨t, ht⟩)
        (fun t ht ↦ u.2.2.2 ⟨t, ht⟩) (fun t ht ↦ v.2.2.2 ⟨t, ht⟩) hs_mem
      have hpt : ∀ t ∈ Set.Icc 0 R, |ext v.1 t - ext u.1 t| ≤ dist u.1 v.1 := fun t ht ↦ by
        rw [hext_eq v.1 ht, hext_eq u.1 ht, ← Real.dist_eq, dist_comm]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) R)
      have hi_diff : IntervalIntegrable (fun τ ↦ |ext v.1 τ - ext u.1 τ|) volume 0 s :=
        (((hext_cont v.1).sub (hext_cont u.1)).abs).intervalIntegrable 0 s
      have hint_diff : ∫ τ in (0 : ℝ)..s, |ext v.1 τ - ext u.1 τ| ≤ R * dist u.1 v.1 := by
        have hm := intervalIntegral.integral_mono_on hs.1 hi_diff intervalIntegrable_const
          fun τ hτ ↦ hpt τ ⟨hτ.1, hτ.2.trans hs_mem.2⟩
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right hs_mem.2 dist_nonneg)
      have hcBar_nn : 0 ≤ constCBar α σ η := (constCBar_pos hα hσ hη).le
      have hA : constCBar α σ η * R * |ext v.1 s - ext u.1 s| ≤
          constCBar α σ η * R * dist u.1 v.1 :=
        mul_le_mul_of_nonneg_left (hpt s hs_mem) (by positivity)
      have hB : constCBar α σ η * (R ^ 2 + 1) * ∫ τ in (0 : ℝ)..s, |ext v.1 τ - ext u.1 τ| ≤
          constCBar α σ η * (R ^ 2 + 1) * (R * dist u.1 v.1) :=
        mul_le_mul_of_nonneg_left hint_diff (by positivity)
      linarith
    have hi_abs : IntervalIntegrable
        (fun s ↦ |fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s|)
        volume 0 x.1 :=
      (((hI_cont_D v).sub (hI_cont_D u)).abs.mono
        (Icc_subset_Icc le_rfl x.2.2)).intervalIntegrable_of_Icc x.2.1
    have hint_bd : ∫ s in (0 : ℝ)..x.1,
          |fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s| ≤
        R * (constCBar α σ η * R * (R ^ 2 + 2) * dist u.1 v.1) := by
      have hm := intervalIntegral.integral_mono_on x.2.1 hi_abs intervalIntegrable_const hLip_s
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hnn : 0 ≤ constCBar α σ η * R * (R ^ 2 + 2) * dist u.1 v.1 := by
        have := (constCBar_pos hα hσ hη).le; positivity
      exact hm.trans (mul_le_mul_of_nonneg_right x.2.2 hnn)
    have hcoeff : cκ * (constCBar α σ η * R ^ 2 * (R ^ 2 + 2)) ≤ 1 / 2 := by
      have hR2_le : R ^ 2 + 2 ≤ 3 := by nlinarith
      have h1 : constCBar α σ η * R ^ 2 * (R ^ 2 + 2) ≤
          (2 * Real.pi * casimirKappa σ ^ 2 / 3) * 3 :=
        mul_le_mul hR_cBar hR2_le (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hcκ_pos.le
      refine h2.trans_eq ?_
      dsimp only [cκ]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
    calc
      |F_raw u x - F_raw v x| = cκ * |∫ s in (0 : ℝ)..x.1,
            (fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s)| := by
          rw [hdiff, abs_mul, abs_of_pos hcκ_pos]
      _ ≤ cκ * ∫ s in (0 : ℝ)..x.1,
            |fixedPointIntegrand α σ (ext v.1) s - fixedPointIntegrand α σ (ext u.1) s| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs x.2.1) hcκ_pos.le
      _ ≤ cκ * (R * (constCBar α σ η * R * (R ^ 2 + 2) * dist u.1 v.1)) :=
          mul_le_mul_of_nonneg_left hint_bd hcκ_pos.le
      _ = (cκ * (constCBar α σ η * R ^ 2 * (R ^ 2 + 2))) * dist u.1 v.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist u.1 v.1 := mul_le_mul_of_nonneg_right hcoeff dist_nonneg
  let uStar : D := hF_contr.fixedPoint F
  have huStar : F uStar = uStar := hF_contr.fixedPoint_isFixedPt
  refine ⟨ext uStar.1, (hext_cont uStar.1).continuousOn, ?_, ?_, ?_, ?_⟩
  · rw [isFixedPointSol_iff]
    intro r hr
    have hpt : F_raw uStar ⟨r, hr⟩ = uStar.1 ⟨r, hr⟩ :=
      congrArg (fun z : D ↦ z.1 ⟨r, hr⟩) huStar
    rw [hext_eq uStar.1 hr, ← hpt]; rfl
  · rw [hext_eq uStar.1 ⟨le_rfl, hR_pos.le⟩]; exact uStar.2.1
  · intro r hr; rw [hext_eq uStar.1 hr]; exact uStar.2.2.1 ⟨r, hr⟩
  · intro r hr; exact uStar.2.2.2 ⟨r, hr⟩

/-- Uniqueness of the local fixed-point solution on `[0, R]` for any radius `R` satisfying
`IsLocalRadius`. -/
theorem eqOn_of_isFixedPointSol_local {α σ η R : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hR : IsLocalRadius α σ η R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hρ_bd : ∀ r ∈ Set.Icc 0 R, η / 2 ≤ ρ r ∧ ρ r ≤ η)
    (hρ'_bd : ∀ r ∈ Set.Icc 0 R, η / 2 ≤ ρ' r ∧ ρ' r ≤ η)
    (hcomp : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r ≤ 1 / 2)
    (hcomp' : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ') r ≤ 1 / 2)
    (hsol : IsFixedPointSol α σ η R ρ) (hsol' : IsFixedPointSol α σ η R ρ') :
    Set.EqOn ρ ρ' (Set.Icc 0 R) :=
  eqOn_of_isFixedPointSol hα hσ hη hη_le hR.1.1 hρ hρ'
    (fun r hr ↦ ⟨by linarith [(hρ_bd r hr).1], (hρ_bd r hr).2⟩)
    (fun r hr ↦ ⟨by linarith [(hρ'_bd r hr).1], (hρ'_bd r hr).2⟩)
    (fun r hr ↦ lt_of_le_of_lt (hcomp r hr) (by norm_num))
    (fun r hr ↦ lt_of_le_of_lt (hcomp' r hr) (by norm_num))
    hsol hsol'

end LocalExistence

section LocalExtension

private lemma continuousOn_compactnessRatio_Icc {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) :
    ContinuousOn (compactnessRatio (massFunction ρ)) (Set.Icc 0 R) := by
  have hcl : ContinuousOn (fun s ↦ ρ (min s R)) (Set.Ici 0) :=
    hρ.comp (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
      ⟨le_min hs hR.le, min_le_right s R⟩
  have hcont := (contDiffOn_compactnessRatio hcl).continuousOn.mono
    (Icc_subset_Ici_self : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0)
  refine hcont.congr fun s hs ↦ ?_
  rw [compactnessRatio_def, compactnessRatio_def]
  have hm : massFunction ρ s = massFunction (fun t ↦ ρ (min t R)) s :=
    massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]
  rw [hm]

private lemma neg_polytropicZeta_div_alpha_mem_Ico {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : x ∈ Set.Ioc 0 (etaThreshold α σ)) :
    -(polytropicZeta α σ x) / α ∈ Set.Ico (1 / Real.sqrt 2) 1 := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hx_pos : 0 < x := hx.1
  have hmem1 := neg_polytropicZeta_mem_Icc hα hσ ⟨hx_pos.le, hx.2⟩
  have hs_pos : 0 < 4 * Real.pi * casimirKappa σ * x := by positivity
  have hnegζ_lt : -polytropicZeta α σ x < α := by
    have h1 := (cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs_pos)).2
    have h2 : polytropicZeta α σ x =
        -cutoffDerivInv α (polytropicG α σ) (-(4 * Real.pi * casimirKappa σ * x)) := by
      rw [polytropicZeta_def, polytropicCalG_def,
        derivWithin_cutoffCalG_Ici hG hs_pos.le]
    linarith
  refine ⟨?_, (div_lt_one hα).2 hnegζ_lt⟩
  rw [le_div_iff₀ hα, one_div_mul_eq_div]; exact hmem1.1

private lemma neg_polytropicZeta_le_of_ge {α σ x y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    -polytropicZeta α σ y ≤ -polytropicZeta α σ x := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  refine neg_le_neg ?_
  rw [polytropicZeta_def, polytropicZeta_def, polytropicCalG_def]
  exact (strictMonoOn_derivWithin_cutoffCalG hG).monotoneOn
    (mul_nonneg hk_pos.le hx) (mul_nonneg hk_pos.le (hx.trans hxy))
    (mul_le_mul_of_nonneg_left hxy hk_pos.le)

private noncomputable def extLipConst (α σ η δ q Rmax : ℝ) : ℝ :=
  constC10 σ * constCHat σ δ q *
    (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
        (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
      η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
      α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * Rmax +
  constC10 σ * constCHat σ δ q *
    (Rmax ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
      α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)))

private lemma extLipConst_pos {α σ η δ q Rmax : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η)
    (hδ : 0 < δ) (hRmax : 0 < Rmax) : 0 < extLipConst α σ η δ q Rmax := by
  have hc10 := constC10_pos hσ
  have hchat := constCHat_pos (σ := σ) (q := q) hδ
  unfold extLipConst; positivity

private lemma extension_compactness_le {ρ₀ ρ : ℝ → ℝ} {R₀ ε Rmax η δc δ : ℝ}
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hR₁_le : R₀ + ε ≤ Rmax) (hη : 0 < η)
    (hδc : 0 < δc) (hδ_le : δ ≤ δc / 2)
    (hKm : (8 * Real.pi * Rmax ^ 2 * η / R₀) * ε ≤ δc / 2)
    (hρ₀_nn : ∀ r ∈ Set.Icc 0 R₀, 0 ≤ ρ₀ r)
    (hcomp₀ : ∀ r ∈ Set.Icc 0 R₀, compactnessRatio (massFunction ρ₀) r ≤ 1 - δc)
    (hρ_cont : ContinuousOn ρ (Set.Icc 0 (R₀ + ε)))
    (hρ_eq : Set.EqOn ρ ρ₀ (Set.Icc 0 R₀))
    (hρ_bd : ∀ r ∈ Set.Icc 0 (R₀ + ε), 0 ≤ ρ r ∧ ρ r ≤ η) :
    ∀ r ∈ Set.Icc 0 (R₀ + ε), compactnessRatio (massFunction ρ) r ≤ 1 - δ := by
  intro r hr
  by_cases hle : r ≤ R₀
  · have hm : massFunction ρ r = massFunction ρ₀ r :=
      massFunction_congr hr.1 (hρ_eq.mono (Icc_subset_Icc le_rfl hle))
    rw [compactnessRatio_def, hm, ← compactnessRatio_def]
    linarith [hcomp₀ r ⟨hr.1, hle⟩]
  · have hlt : R₀ < r := not_le.1 hle
    have hr_pos : 0 < r := hR₀.trans hlt
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 R₀ :=
      (((continuousOn_pow 2).mul hρ_cont).mono
        (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hR₀.le
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume R₀ r :=
      (((continuousOn_pow 2).mul hρ_cont).mono
        (Icc_subset_Icc hR₀.le hr.2)).intervalIntegrable_of_Icc hlt.le
    have hm_split : massFunction ρ r =
        massFunction ρ₀ R₀ + 4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s := by
      rw [massFunction_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, mul_add]
      congr 1
      rw [← massFunction_def]
      exact massFunction_congr hR₀.le hρ_eq
    have htail : ∫ s in R₀..r, s ^ 2 * ρ s ≤ ε * (Rmax ^ 2 * η) := by
      have hm := intervalIntegral.integral_mono_on hlt.le hi2 intervalIntegrable_const
        fun s hs ↦ by
          have hs_mem : s ∈ Set.Icc 0 (R₀ + ε) := ⟨hR₀.le.trans hs.1, hs.2.trans hr.2⟩
          exact mul_le_mul (pow_le_pow_left₀ hs_mem.1 (hs_mem.2.trans hR₁_le) 2)
            (hρ_bd s hs_mem).2 (hρ_bd s hs_mem).1 (sq_nonneg Rmax)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [hr.2]) (by positivity))
    have hm₀_nn : 0 ≤ massFunction ρ₀ R₀ :=
      massFunction_nonneg_of_nonneg hρ₀_nn ⟨hR₀.le, le_rfl⟩
    have hcomp_step : compactnessRatio (massFunction ρ) r ≤
        compactnessRatio (massFunction ρ₀) R₀ + (8 * Real.pi * Rmax ^ 2 * η / R₀) * ε := by
      rw [compactnessRatio_eq_div, compactnessRatio_eq_div, hm_split, mul_add, add_div]
      have h1 : 2 * massFunction ρ₀ R₀ / r ≤ 2 * massFunction ρ₀ R₀ / R₀ :=
        div_le_div_of_nonneg_left (by positivity) hR₀ hlt.le
      have h2 : 2 * (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s) / r ≤
          (8 * Real.pi * Rmax ^ 2 * η / R₀) * ε := by
        have ha : 2 * (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s) ≤
            8 * Real.pi * Rmax ^ 2 * η * ε := by nlinarith [Real.pi_pos]
        have hb : 2 * (4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s) / r ≤
            8 * Real.pi * Rmax ^ 2 * η * ε / R₀ :=
          (div_le_div_of_nonneg_right ha hr_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) hR₀ hlt.le)
        refine hb.trans_eq ?_; ring
      linarith
    linarith [hcomp₀ R₀ ⟨hR₀.le, le_rfl⟩]

private lemma extension_integrand_sub_le {α σ η R₀ ε Rmax δ q d s : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hR₀ : 0 < R₀) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hRmax : R₀ + ε ≤ Rmax)
    (hδ : 0 < δ) (hq : q ∈ Set.Ico (1 / Real.sqrt 2) 1) (hqα : q * α = -polytropicZeta α σ δ)
    (hd : 0 ≤ d)
    (hρ : ContinuousOn ρ (Set.Icc 0 (R₀ + ε))) (hρ' : ContinuousOn ρ' (Set.Icc 0 (R₀ + ε)))
    (hρ_bd : ∀ t ∈ Set.Icc 0 (R₀ + ε), δ ≤ ρ t ∧ ρ t ≤ η)
    (hρ'_bd : ∀ t ∈ Set.Icc 0 (R₀ + ε), δ ≤ ρ' t ∧ ρ' t ≤ η)
    (hcomp : ∀ t ∈ Set.Icc 0 (R₀ + ε), compactnessRatio (massFunction ρ) t ≤ 1 - δ)
    (hcomp' : ∀ t ∈ Set.Icc 0 (R₀ + ε), compactnessRatio (massFunction ρ') t ≤ 1 - δ)
    (heq_left : Set.EqOn ρ' ρ (Set.Icc 0 R₀))
    (hdist_right : ∀ t ∈ Set.Icc R₀ (R₀ + ε), |ρ' t - ρ t| ≤ d)
    (hs : s ∈ Set.Icc R₀ (R₀ + ε)) :
    |fixedPointIntegrand α σ ρ' s - fixedPointIntegrand α σ ρ s| ≤
      extLipConst α σ η δ q Rmax * d := by
  have hs_mem : s ∈ Set.Icc 0 (R₀ + ε) := ⟨hR₀.le.trans hs.1, hs.2⟩
  have h1 := abs_fixedPointIntegrand_sub_le_of_delta hα hσ hη hη_le hδ hq hρ hρ'
    hρ_bd hρ'_bd hcomp hcomp'
    (fun t ht ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ hδ.le (hρ_bd t ht).1)
    (fun t ht ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ hδ.le (hρ'_bd t ht).1)
    hs_mem
  have hc10 := constC10_pos hσ
  have hchat := constCHat_pos (σ := σ) (q := q) hδ
  have hi_l : IntervalIntegrable (fun τ ↦ |ρ' τ - ρ τ|) volume 0 R₀ :=
    ((hρ'.sub hρ).abs.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hR₀.le
  have hi_r : IntervalIntegrable (fun τ ↦ |ρ' τ - ρ τ|) volume R₀ s :=
    ((hρ'.sub hρ).abs.mono (Icc_subset_Icc hR₀.le hs.2)).intervalIntegrable_of_Icc hs.1
  have hzero_l : ∫ τ in (0 : ℝ)..R₀, |ρ' τ - ρ τ| = 0 := by
    have hcongr : ∫ τ in (0 : ℝ)..R₀, |ρ' τ - ρ τ| = ∫ _ in (0 : ℝ)..R₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hR₀.le] at hτ
      rw [heq_left hτ, sub_self, abs_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hint_diff : ∫ τ in (0 : ℝ)..s, |ρ' τ - ρ τ| ≤ d := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r, hzero_l, zero_add]
    have hm := intervalIntegral.integral_mono_on hs.1 hi_r intervalIntegrable_const
      fun τ hτ ↦ hdist_right τ ⟨hτ.1, hτ.2.trans hs.2⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : s - R₀ ≤ 1 := by linarith [hs.2]
    exact hm.trans (by nlinarith)
  have hJ_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, |ρ' τ - ρ τ| :=
    intervalIntegral.integral_nonneg hs_mem.1 fun _ _ ↦ abs_nonneg _
  have hR1sq : (R₀ + ε) ^ 2 ≤ Rmax ^ 2 := pow_le_pow_left₀ (by linarith) hRmax 2
  have hRmax_nn : 0 ≤ Rmax := by linarith
  have hterm1 : constC10 σ * constCHat σ δ q *
        (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
            (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
          η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
          α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * (R₀ + ε) * |ρ' s - ρ s| ≤
      constC10 σ * constCHat σ δ q *
        (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
            (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
          η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
          α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * Rmax * d :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRmax (by positivity))
      (hdist_right s hs) (abs_nonneg _) (by positivity)
  have hterm2 : constC10 σ * constCHat σ δ q *
        ((R₀ + ε) ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
          α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
        ∫ τ in (0 : ℝ)..s, |ρ' τ - ρ τ| ≤
      constC10 σ * constCHat σ δ q *
        (Rmax ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
          α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * d := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) hint_diff hJ_nn (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hR1sq
      (by positivity : 0 ≤ η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)))
    linarith
  rw [extLipConst, add_mul]
  linarith

/-- Any continuous positive sub-horizon fixed-point solution on `[0, R_0]` extends slightly to the
right onto `[0, R_0 + \varepsilon]` for some `\varepsilon > 0`, preserving positivity, the upper
bound `\eta`, and the sub-horizon condition `2 m(r)/r < 1`. -/
theorem exists_extension_of_isFixedPointSol {α σ η R₀ : ℝ} {ρ₀ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hR₀ : 0 < R₀) (hρ₀ : ContinuousOn ρ₀ (Set.Icc 0 R₀))
    (hsol₀ : IsFixedPointSol α σ η R₀ ρ₀)
    (hρ₀_bd : ∀ r ∈ Set.Icc 0 R₀, 0 < ρ₀ r ∧ ρ₀ r ≤ η)
    (hcomp₀ : ∀ r ∈ Set.Icc 0 R₀, compactnessRatio (massFunction ρ₀) r < 1) :
    ∃ ε > 0, ∃ ρ : ℝ → ℝ,
      ContinuousOn ρ (Set.Icc 0 (R₀ + ε)) ∧
      Set.EqOn ρ ρ₀ (Set.Icc 0 R₀) ∧
      IsFixedPointSol α σ η (R₀ + ε) ρ ∧
      (∀ r ∈ Set.Icc 0 (R₀ + ε), 0 < ρ r ∧ ρ r ≤ η) ∧
      (∀ r ∈ Set.Icc 0 (R₀ + ε), compactnessRatio (massFunction ρ) r < 1) := by
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  set cκ : ℝ := 1 / (4 * Real.pi * casimirKappa σ ^ 2)
  have hcκ_pos : 0 < cκ := by positivity
  -- Positive lower margin on ρ₀ (using strict decrease on [0, R₀]) and on 1 - 2 m₀(r)/r
  have hanti₀ : StrictAntiOn ρ₀ (Set.Icc 0 R₀) :=
    strictAntiOn_of_isFixedPointSol hα hσ hR₀ hρ₀ (fun s hs ↦ (hρ₀_bd s hs).1) hcomp₀ hsol₀
  set y₀ : ℝ := ρ₀ R₀
  have hy₀_pos : 0 < y₀ := (hρ₀_bd R₀ ⟨hR₀.le, le_rfl⟩).1
  have hy₀_le : y₀ ≤ η := (hρ₀_bd R₀ ⟨hR₀.le, le_rfl⟩).2
  have hρ₀_ge : ∀ r ∈ Set.Icc 0 R₀, y₀ ≤ ρ₀ r := fun r hr ↦
    hanti₀.antitoneOn hr ⟨hR₀.le, le_rfl⟩ hr.2
  obtain ⟨r₂, hr₂, hmin_c⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hR₀.le⟩
    ((continuousOn_const (c := (1 : ℝ))).sub (continuousOn_compactnessRatio_Icc hR₀ hρ₀))
  set δc : ℝ := 1 - compactnessRatio (massFunction ρ₀) r₂
  have hδc_pos : 0 < δc := sub_pos.2 (hcomp₀ r₂ hr₂)
  have hcomp₀_le : ∀ r ∈ Set.Icc 0 R₀, compactnessRatio (massFunction ρ₀) r ≤ 1 - δc := by
    intro r hr; have h1 : δc ≤ 1 - compactnessRatio (massFunction ρ₀) r := hmin_c hr; linarith
  set δ : ℝ := min (y₀ / 2) (δc / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hy₀_pos) (half_pos hδc_pos)
  have hδ_le_y : δ ≤ y₀ / 2 := min_le_left _ _
  have hδ_le_c : δ ≤ δc / 2 := min_le_right _ _
  have hδ_le_η : δ ≤ η := by linarith
  set q : ℝ := -(polytropicZeta α σ δ) / α
  have hq_mem : q ∈ Set.Ico (1 / Real.sqrt 2) 1 :=
    neg_polytropicZeta_div_alpha_mem_Ico hα hσ ⟨hδ_pos, hδ_le_η.trans hη_le⟩
  have hqα : q * α = -polytropicZeta α σ δ := div_mul_cancel₀ _ hα.ne'
  -- Uniform growth, Lipschitz, and compactness constants valid for all ε ∈ (0, 1]
  set Rmax : ℝ := R₀ + 1
  have hRmax_pos : 0 < Rmax := by linarith
  have hc9_pos : 0 < constC9 σ := constC9_pos hσ
  set M : ℝ := (2 * δ)⁻¹ * constC9 σ *
    (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)) + η ^ 2) * Rmax
  have hM_pos : 0 < M := by positivity
  set L : ℝ := extLipConst α σ η δ q Rmax
  have hL_pos : 0 < L := extLipConst_pos hα hσ hη hδ_pos hRmax_pos
  set Km : ℝ := 8 * Real.pi * Rmax ^ 2 * η / R₀
  have hKm_pos : 0 < Km := by positivity
  -- Explicit step size ε ∈ (0, 1]
  set ε₁ : ℝ := (δc / 2) / Km
  set ε₂ : ℝ := (y₀ / 2) / (cκ * M)
  set ε₃ : ℝ := (1 / 2) / (cκ * L)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₃_pos : 0 < ε₃ := by positivity
  set ε : ℝ := min 1 (min ε₁ (min ε₂ ε₃))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le1' : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le3 : ε ≤ ε₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKmε : Km * ε ≤ δc / 2 :=
    (mul_le_mul_of_nonneg_left hε_le1' hKm_pos.le).trans_eq (mul_div_cancel₀ _ hKm_pos.ne')
  have hMε : cκ * (ε * M) ≤ y₀ / 2 := by
    have h1 : (cκ * M) * ε ≤ y₀ / 2 :=
      (mul_le_mul_of_nonneg_left hε_le2 (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    linarith
  have hLε : cκ * (ε * L) ≤ 1 / 2 := by
    have h1 : (cκ * L) * ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hε_le3 (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    linarith
  set R₁ : ℝ := R₀ + ε
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_le : R₁ ≤ Rmax := by linarith
  -- Banach space on [R₀, R₁]
  let : CompactSpace (Set.Icc R₀ R₁) := isCompact_iff_compactSpace.1 isCompact_Icc
  let xR₀ : Set.Icc R₀ R₁ := ⟨R₀, le_rfl, by linarith⟩
  let clamp : ℝ → Set.Icc R₀ R₁ := fun r ↦
    ⟨max R₀ (min r R₁), le_max_left R₀ _, max_le (by linarith) (min_le_right r R₁)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let glue (u : Set.Icc R₀ R₁ →ᵇ ℝ) (r : ℝ) : ℝ :=
    if r ≤ R₀ then ρ₀ r else u (clamp r)
  have hglue_left : ∀ (u : Set.Icc R₀ R₁ →ᵇ ℝ), Set.EqOn (glue u) ρ₀ (Set.Icc 0 R₀) :=
    fun u r hr ↦ by simp [glue, hr.2]
  have hglue_right : ∀ (u : Set.Icc R₀ R₁ →ᵇ ℝ), u xR₀ = y₀ →
      ∀ (r : ℝ) (hr : r ∈ Set.Icc R₀ R₁), glue u r = u ⟨r, hr⟩ := by
    intro u hu r hr
    dsimp only [glue]
    split_ifs with hle
    · have hreq : r = R₀ := le_antisymm hle hr.1
      subst hreq; exact hu.symm
    · dsimp only [clamp]; congr 1; ext; dsimp only
      rw [min_eq_left hr.2, max_eq_right hr.1]
  let D : Set (Set.Icc R₀ R₁ →ᵇ ℝ) :=
    {u | u xR₀ = y₀ ∧ ∀ x : Set.Icc R₀ R₁, y₀ / 2 ≤ u x ∧ u x ≤ y₀}
  have hD_closed : IsClosed D := isClosed_fixedPointBox xR₀ y₀ (y₀ / 2) y₀
  have hconst_mem : BoundedContinuousFunction.const (Set.Icc R₀ R₁) y₀ ∈ D :=
    ⟨rfl, fun _ ↦ ⟨by simp only [BoundedContinuousFunction.const_apply]; linarith, le_rfl⟩⟩
  have : CompleteSpace D := hD_closed.completeSpace_coe
  have : Nonempty D := ⟨⟨BoundedContinuousFunction.const _ y₀, hconst_mem⟩⟩
  -- Continuity, density bounds, and compactness bounds for glue u on [0, R₁]
  have hglue_cont : ∀ u : D, ContinuousOn (glue u.1) (Set.Icc 0 R₁) := by
    intro u
    have hunion : Set.Icc 0 R₁ = Set.Icc 0 R₀ ∪ Set.Icc R₀ R₁ :=
      (Set.Icc_union_Icc_eq_Icc hR₀.le (by linarith)).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed (hρ₀.congr (hglue_left u.1)) ?_ isClosed_Icc isClosed_Icc
    refine (u.1.continuous.comp hclamp_cont).continuousOn.congr fun r hr ↦ ?_
    rw [hglue_right u.1 u.2.1 r hr]
    dsimp only [clamp]; congr 1; ext; dsimp only
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hglue_bd : ∀ (u : D), ∀ r ∈ Set.Icc 0 R₁, δ ≤ glue u.1 r ∧ glue u.1 r ≤ η := by
    intro u r hr
    by_cases hle : r ≤ R₀
    · rw [hglue_left u.1 ⟨hr.1, hle⟩]
      exact ⟨by linarith [hρ₀_ge r ⟨hr.1, hle⟩], (hρ₀_bd r ⟨hr.1, hle⟩).2⟩
    · have hr_R : r ∈ Set.Icc R₀ R₁ := ⟨(not_le.1 hle).le, hr.2⟩
      rw [hglue_right u.1 u.2.1 r hr_R]
      exact ⟨by linarith [(u.2.2 ⟨r, hr_R⟩).1], (u.2.2 ⟨r, hr_R⟩).2.trans hy₀_le⟩
  have hglue_comp : ∀ (u : D), ∀ r ∈ Set.Icc 0 R₁,
      compactnessRatio (massFunction (glue u.1)) r ≤ 1 - δ := fun u ↦
    extension_compactness_le hR₀ hε_pos hR₁_le hη hδc_pos hδ_le_c hKmε
      (fun r hr ↦ (hρ₀_bd r hr).1.le) hcomp₀_le (hglue_cont u) (hglue_left u.1)
      (fun r hr ↦ ⟨hδ_pos.le.trans (hglue_bd u r hr).1, (hglue_bd u r hr).2⟩)
  have hI_cont_D : ∀ u : D, ContinuousOn (fixedPointIntegrand α σ (glue u.1)) (Set.Icc 0 R₁) :=
    fun u ↦ continuousOn_fixedPointIntegrand hα hσ hR₁_pos (hglue_cont u)
      (fun r hr ↦ lt_of_lt_of_le hδ_pos (hglue_bd u r hr).1)
      (fun r hr ↦ by linarith [hglue_comp u r hr])
  -- Contraction operator T on D
  let Ψ (u : D) (r : ℝ) : ℝ :=
    y₀ - cκ * ∫ s in R₀..r, fixedPointIntegrand α σ (glue u.1) s
  have hΨ_cont : ∀ u : D, ContinuousOn (Ψ u) (Set.Icc R₀ R₁) := fun u ↦
    continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_primitive_Icc (show R₀ ≤ R₁ by linarith)
        ((hI_cont_D u).mono (Icc_subset_Icc hR₀.le le_rfl))))
  let T_raw (u : D) : Set.Icc R₀ R₁ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ Ψ u x.1, (hΨ_cont u).domRestrict⟩
  have hT_mem : ∀ u : D, T_raw u ∈ D := by
    intro u
    refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
    · change Ψ u R₀ = y₀; simp [Ψ]
    · change y₀ / 2 ≤ y₀ - cκ * ∫ s in R₀..x.1, fixedPointIntegrand α σ (glue u.1) s
      have hbd_s : ∀ s ∈ Set.Icc R₀ x.1, fixedPointIntegrand α σ (glue u.1) s ≤ M := by
        intro s hs
        have hs_mem : s ∈ Set.Icc 0 R₁ := ⟨hR₀.le.trans hs.1, hs.2.trans x.2.2⟩
        have h1 := fixedPointIntegrand_le_of_delta hα hσ hη hη_le hδ_pos (hglue_cont u)
          (fun t ht ↦ ⟨hδ_pos.le.trans (hglue_bd u t ht).1, (hglue_bd u t ht).2⟩)
          (hglue_comp u s hs_mem) hs_mem
        exact h1.trans (mul_le_mul_of_nonneg_left hR₁_le (by positivity))
      have hi : IntervalIntegrable (fixedPointIntegrand α σ (glue u.1)) volume R₀ x.1 :=
        ((hI_cont_D u).mono (Icc_subset_Icc hR₀.le x.2.2)).intervalIntegrable_of_Icc x.2.1
      have hint_le : ∫ s in R₀..x.1, fixedPointIntegrand α σ (glue u.1) s ≤ ε * M := by
        have hm := intervalIntegral.integral_mono_on x.2.1 hi intervalIntegrable_const hbd_s
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [x.2.2]) hM_pos.le)
      nlinarith [mul_le_mul_of_nonneg_left hint_le hcκ_pos.le]
    · change y₀ - cκ * ∫ s in R₀..x.1, fixedPointIntegrand α σ (glue u.1) s ≤ y₀
      have hnn : 0 ≤ ∫ s in R₀..x.1, fixedPointIntegrand α σ (glue u.1) s := by
        refine intervalIntegral.integral_nonneg x.2.1 fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc 0 R₁ := ⟨hR₀.le.trans hs.1, hs.2.trans x.2.2⟩
        have hρ_nn : ∀ t ∈ Set.Icc 0 R₁, 0 ≤ glue u.1 t := fun t ht ↦
          hδ_pos.le.trans (hglue_bd u t ht).1
        exact fixedPointIntegrand_nonneg hα hσ hs_mem.1 (hρ_nn s hs_mem)
          (massFunction_nonneg_of_nonneg hρ_nn hs_mem) (by linarith [hglue_comp u s hs_mem])
      nlinarith
  let T : D → D := fun u ↦ ⟨T_raw u, hT_mem u⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (T_raw u) (T_raw v) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    rw [Real.dist_eq]
    have hdiff : T_raw u x - T_raw v x =
        cκ * ∫ s in R₀..x.1,
          (fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s) := by
      change Ψ u x.1 - Ψ v x.1 = _
      have hi_u : IntervalIntegrable (fixedPointIntegrand α σ (glue u.1)) volume R₀ x.1 :=
        ((hI_cont_D u).mono (Icc_subset_Icc hR₀.le x.2.2)).intervalIntegrable_of_Icc x.2.1
      have hi_v : IntervalIntegrable (fixedPointIntegrand α σ (glue v.1)) volume R₀ x.1 :=
        ((hI_cont_D v).mono (Icc_subset_Icc hR₀.le x.2.2)).intervalIntegrable_of_Icc x.2.1
      dsimp only [Ψ]
      rw [intervalIntegral.integral_sub hi_v hi_u]; ring
    have hLip_s : ∀ s ∈ Set.Icc R₀ x.1,
        |fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s| ≤
          L * dist u.1 v.1 := fun s hs ↦
      extension_integrand_sub_le hα hσ hη hη_le hR₀ hε_pos hε_le1 hR₁_le hδ_pos hq_mem hqα
        dist_nonneg (hglue_cont u) (hglue_cont v) (hglue_bd u) (hglue_bd v)
        (hglue_comp u) (hglue_comp v)
        (fun t ht ↦ by rw [hglue_left v.1 ht, hglue_left u.1 ht])
        (fun t ht ↦ by
          rw [hglue_right v.1 v.2.1 t ht, hglue_right u.1 u.2.1 t ht, ← Real.dist_eq, dist_comm]
          exact BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc R₀ R₁))
        ⟨hs.1, hs.2.trans x.2.2⟩
    have hi_abs : IntervalIntegrable
        (fun s ↦ |fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s|)
        volume R₀ x.1 :=
      (((hI_cont_D v).sub (hI_cont_D u)).abs.mono
        (Icc_subset_Icc hR₀.le x.2.2)).intervalIntegrable_of_Icc x.2.1
    have hint_bd : ∫ s in R₀..x.1,
          |fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s| ≤
        ε * (L * dist u.1 v.1) := by
      have hm := intervalIntegral.integral_mono_on x.2.1 hi_abs intervalIntegrable_const hLip_s
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [x.2.2]) (by positivity))
    calc
      |T_raw u x - T_raw v x| = cκ * |∫ s in R₀..x.1,
            (fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s)| := by
          rw [hdiff, abs_mul, abs_of_pos hcκ_pos]
      _ ≤ cκ * ∫ s in R₀..x.1,
            |fixedPointIntegrand α σ (glue v.1) s - fixedPointIntegrand α σ (glue u.1) s| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs x.2.1) hcκ_pos.le
      _ ≤ cκ * (ε * (L * dist u.1 v.1)) :=
          mul_le_mul_of_nonneg_left hint_bd hcκ_pos.le
      _ = (cκ * (ε * L)) * dist u.1 v.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist u.1 v.1 := mul_le_mul_of_nonneg_right hLε dist_nonneg
  let uStar : D := hT_contr.fixedPoint T
  have huStar : T uStar = uStar := hT_contr.fixedPoint_isFixedPt
  refine ⟨ε, hε_pos, glue uStar.1, hglue_cont uStar, hglue_left uStar.1, ?_, ?_, ?_⟩
  · rw [isFixedPointSol_iff]
    intro r hr
    by_cases hle : r ≤ R₀
    · have hr0 : r ∈ Set.Icc 0 R₀ := ⟨hr.1, hle⟩
      rw [hglue_left uStar.1 hr0, (isFixedPointSol_iff α σ η R₀ ρ₀).1 hsol₀ r hr0]
      congr 2
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hr.1] at hs
      exact fixedPointIntegrand_congr hs.1
        ((hglue_left uStar.1).symm.mono (Icc_subset_Icc le_rfl (hs.2.trans hle)))
    · have hlt : R₀ < r := not_le.1 hle
      have hrR : r ∈ Set.Icc R₀ R₁ := ⟨hlt.le, hr.2⟩
      have hfix : T_raw uStar ⟨r, hrR⟩ = uStar.1 ⟨r, hrR⟩ :=
        congrArg (fun z : D ↦ z.1 ⟨r, hrR⟩) huStar
      have hgr : glue uStar.1 r =
          y₀ - cκ * ∫ s in R₀..r, fixedPointIntegrand α σ (glue uStar.1) s := by
        rw [hglue_right uStar.1 uStar.2.1 r hrR, ← hfix]; rfl
      have hy₀_eq : y₀ =
          η - cκ * ∫ s in (0 : ℝ)..R₀, fixedPointIntegrand α σ (glue uStar.1) s := by
        dsimp only [y₀]
        rw [(isFixedPointSol_iff α σ η R₀ ρ₀).1 hsol₀ R₀ ⟨hR₀.le, le_rfl⟩]
        congr 2
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hR₀.le] at hs
        exact fixedPointIntegrand_congr hs.1
          ((hglue_left uStar.1).symm.mono (Icc_subset_Icc le_rfl hs.2))
      have hi1 : IntervalIntegrable (fixedPointIntegrand α σ (glue uStar.1)) volume 0 R₀ :=
        ((hI_cont_D uStar).mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
          hR₀.le
      have hi2 : IntervalIntegrable (fixedPointIntegrand α σ (glue uStar.1)) volume R₀ r :=
        ((hI_cont_D uStar).mono (Icc_subset_Icc hR₀.le hr.2)).intervalIntegrable_of_Icc hlt.le
      rw [hgr, hy₀_eq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      dsimp only [cκ]; ring
  · intro r hr
    exact ⟨lt_of_lt_of_le hδ_pos (hglue_bd uStar r hr).1, (hglue_bd uStar r hr).2⟩
  · intro r hr
    linarith [hglue_comp uStar r hr]

end LocalExtension

end Papers.arxiv_2202_01835
