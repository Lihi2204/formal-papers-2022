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

public import Papers.arxiv_2202_01835.EulerLagrangeFiniteSupport

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endpoint Analysis, Horizon Exclusion, and Existence of Euler--Lagrange Solutions

This module completes the proof of Theorem `\ref{EL_exi}` from Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835). Starting from the finite maximal radius `R_\ast < \infty` of
`maximalDensity`, it establishes existence of the endpoint limit `\rho_\ast(R_\ast)`, excludes
horizon formation `2 m_\ast(R_\ast) / R_\ast = 1` via the logarithmic integral estimate, deduces
boundary vanishing `\rho_\ast(R_\ast) = 0` from local right-extension maximality, proves
`C^1([0, R_\ast])` regularity of `\rho_\ast` and `C^2([0, R_\ast])` regularity of `m_\ast`, and
packages the unconditional existence theorem for the radial Euler--Lagrange equation. All results
are proved under standard Lean axioms.

## Main declarations

- **Endpoint limit and horizon exclusion**: `maximalDensityLimit`, `maximalDensityLimit_def`,
  `tendsto_maximalDensity_nhdsLT`, `maximalDensity_compactnessRatio_lt_one_Icc`,
  `maximalDensityLimit_eq_zero`.
- **Global continuity, fixed-point equation, and regularity**:
  `maximalDensity_continuousOn_Ici`, `maximalDensity_isFixedPointSol_maximalRadius`,
  `maximalDensity_strictAntiOn_Icc`, `contDiffOn_maximalDensity_Icc`,
  `contDiffOn_massFunction_maximalDensity_Icc`.
- **Unconditional existence theorem**: `exists_eulerLagrange_solution`.

## Source correspondence

- Section 3 (Theorem `\ref{EL_exi}`, lines 556--561) and Section 4 (lines 1139--1195, including
  ): `maximalDensityLimit`, `tendsto_maximalDensity_nhdsLT`,
  `maximalDensity_compactnessRatio_lt_one_Icc`, `maximalDensityLimit_eq_zero`,
  `contDiffOn_massFunction_maximalDensity_Icc`, `exists_eulerLagrange_solution`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Endpoint Limit and Continuous Extension to `[0, R_\ast]` -/

section EndpointLimits

/-- Left endpoint limit `\lim_{r \to R_\ast^-} \rho_\ast(r)` defined as the infimum of
`maximalDensity` over `[0, R_\ast)`. -/
noncomputable def maximalDensityLimit (α σ η : ℝ) : ℝ :=
  sInf (maximalDensity α σ η '' Set.Ico 0 (maximalRadius α σ η))

theorem maximalDensityLimit_def (α σ η : ℝ) :
    maximalDensityLimit α σ η =
      sInf (maximalDensity α σ η '' Set.Ico 0 (maximalRadius α σ η)) := (rfl)

private lemma maximalDensity_strictAntiOn_Ico {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    StrictAntiOn (maximalDensity α σ η) (Set.Ico 0 (maximalRadius α σ η)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  set R : ℝ := (r₂ + maximalRadius α σ η) / 2
  have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
    dsimp only [R]; constructor <;> linarith [hr₂.1, hr₂.2]
  have hR_adm := isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem
  exact maximalDensity_strictAntiOn hα hσ hη hη_le hR_adm
    ⟨hr₁.1, by dsimp only [R]; linarith [hr₂.2]⟩
    ⟨hr₂.1, by dsimp only [R]; linarith [hr₂.2]⟩ hlt

private lemma maximalDensity_bounds_Ico {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Ico 0 (maximalRadius α σ η)) :
    0 < maximalDensity α σ η r ∧ maximalDensity α σ η r ≤ η := by
  set R : ℝ := (r + maximalRadius α σ η) / 2
  have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
    dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
  exact maximalDensity_bounds hα hσ hη hη_le
    (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
    ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩

private lemma maximalDensityLimit_mem_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    maximalDensityLimit α σ η ∈ Set.Icc 0 η := by
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hne : (maximalDensity α σ η '' Set.Ico 0 (maximalRadius α σ η)).Nonempty :=
    ⟨maximalDensity α σ η 0, 0, ⟨le_rfl, hRstar_pos⟩, rfl⟩
  have hbdd : BddBelow (maximalDensity α σ η '' Set.Ico 0 (maximalRadius α σ η)) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (maximalDensity_bounds_Ico hα hσ hη hη_le hr).1.le⟩
  refine ⟨le_csInf hne fun y hy ↦ ?_, ?_⟩
  · rcases hy with ⟨r, hr, rfl⟩
    exact (maximalDensity_bounds_Ico hα hσ hη hη_le hr).1.le
  · calc
      maximalDensityLimit α σ η ≤ maximalDensity α σ η 0 :=
        csInf_le hbdd ⟨0, ⟨le_rfl, hRstar_pos⟩, rfl⟩
      _ = η := maximalDensity_zero hα hσ hη hη_le

/-- Left-hand convergence `\lim_{r \to R_\ast^-} \rho_\ast(r) = \mathrm{maximalDensityLimit}`. -/
theorem tendsto_maximalDensity_nhdsLT {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    Tendsto (maximalDensity α σ η) (𝓝[<] (maximalRadius α σ η))
      (𝓝 (maximalDensityLimit α σ η)) := by
  set Rstar : ℝ := maximalRadius α σ η
  set L : ℝ := maximalDensityLimit α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hne : (maximalDensity α σ η '' Set.Ico 0 Rstar).Nonempty :=
    ⟨maximalDensity α σ η 0, 0, ⟨le_rfl, hRstar_pos⟩, rfl⟩
  have hbdd : BddBelow (maximalDensity α σ η '' Set.Ico 0 Rstar) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact (maximalDensity_bounds_Ico hα hσ hη hη_le hr).1.le⟩
  have hanti := (maximalDensity_strictAntiOn_Ico hα hσ hη hη_le).antitoneOn
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with r hr
    exact lt_of_lt_of_le ha (csInf_le hbdd ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩)
  · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsLT hr₀.2] with r hr
    exact lt_of_le_of_lt (hanti hr₀ ⟨hr₀.1.trans hr.1.le, hr.2⟩ hr.1.le) hr₀_lt

private noncomputable def closedProfile (α σ η : ℝ) (r : ℝ) : ℝ :=
  if r < maximalRadius α σ η then maximalDensity α σ η r else maximalDensityLimit α σ η

private lemma closedProfile_eq_of_lt {α σ η r : ℝ} (hr : r < maximalRadius α σ η) :
    closedProfile α σ η r = maximalDensity α σ η r := by
  simp [closedProfile, hr]

private lemma closedProfile_at_maximalRadius (α σ η : ℝ) :
    closedProfile α σ η (maximalRadius α σ η) = maximalDensityLimit α σ η := by
  simp [closedProfile]

private lemma continuousOn_closedProfile_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ContinuousOn (closedProfile α σ η) (Set.Icc 0 (maximalRadius α σ η)) := by
  set Rstar : ℝ := maximalRadius α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · rw [ContinuousWithinAt, closedProfile_at_maximalRadius, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend := Metric.tendsto_nhdsWithin_nhds.1
      (tendsto_maximalDensity_nhdsLT hα hσ hσ_lt hη hη_le) ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := htend
    refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [closedProfile_at_maximalRadius, dist_self]; exact hε
    · rw [closedProfile_eq_of_lt hs_lt]
      exact hδ hs_lt hdist
  · set R : ℝ := (r + Rstar) / 2
    have hR_mem : R ∈ Set.Ioo 0 Rstar := by dsimp only [R]; constructor <;> linarith [hr.1]
    have hR_adm := isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem
    have hcont_R := maximalDensity_continuousOn hα hσ hη hη_le hR_adm r
      ⟨hr.1, by dsimp only [R]; linarith⟩
    have hnhds : Set.Icc 0 R ∈ 𝓝[Set.Icc 0 Rstar] r := by
      refine mem_nhdsWithin.2 ⟨Set.Iio R, isOpen_Iio, show r < R by dsimp only [R]; linarith, ?_⟩
      intro s hs
      exact ⟨hs.2.1, hs.1.le⟩
    have hev : closedProfile α σ η =ᶠ[𝓝[Set.Icc 0 Rstar] r] maximalDensity α σ η := by
      filter_upwards [hnhds] with s hs
      exact closedProfile_eq_of_lt (lt_of_le_of_lt hs.2 hR_mem.2)
    have hcont_w : ContinuousWithinAt (maximalDensity α σ η) (Set.Icc 0 Rstar) r :=
      hcont_R.mono_of_mem_nhdsWithin hnhds
    exact hcont_w.congr_of_eventuallyEq hev (closedProfile_eq_of_lt hlt)

private lemma massFunction_closedProfile_eq_of_lt {α σ η r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < maximalRadius α σ η) :
    massFunction (closedProfile α σ η) r = massFunction (maximalDensity α σ η) r :=
  massFunction_congr hr0 fun _ hs ↦ closedProfile_eq_of_lt (lt_of_le_of_lt hs.2 hr)

private lemma continuousOn_compactnessRatio_closedProfile {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ContinuousOn (compactnessRatio (massFunction (closedProfile α σ η)))
      (Set.Icc 0 (maximalRadius α σ η)) := by
  set Rstar : ℝ := maximalRadius α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hcl : ContinuousOn (fun s ↦ closedProfile α σ η (min s Rstar)) (Set.Ici 0) :=
    (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
      (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
        ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
  have hcont := (contDiffOn_compactnessRatio hcl).continuousOn.mono
    (Icc_subset_Ici_self : Set.Icc (0 : ℝ) Rstar ⊆ Set.Ici 0)
  refine hcont.congr fun r hr ↦ ?_
  have hm : massFunction (closedProfile α σ η) r =
      massFunction (fun s ↦ closedProfile α σ η (min s Rstar)) r :=
    massFunction_congr hr.1 fun s hs ↦ by rw [min_eq_left (hs.2.trans hr.2)]
  rw [compactnessRatio_def, compactnessRatio_def, hm]

private lemma compactnessRatio_closedProfile_le_one {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Icc 0 (maximalRadius α σ η)) :
    compactnessRatio (massFunction (closedProfile α σ η)) r ≤ 1 := by
  set Rstar : ℝ := maximalRadius α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hcont := continuousOn_compactnessRatio_closedProfile hα hσ hσ_lt hη hη_le Rstar
      ⟨hRstar_pos.le, le_rfl⟩
    have htend : Tendsto (compactnessRatio (massFunction (closedProfile α σ η)))
        (𝓝[<] Rstar) (𝓝 (compactnessRatio (massFunction (closedProfile α σ η)) Rstar)) := by
      refine hcont.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs using ⟨hs.1.le, hs.2.le⟩
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs
    have hcomp_s := maximalDensity_compactnessRatio_lt hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hs) ⟨hs.1.le, le_rfl⟩
    rw [compactnessRatio_def, massFunction_closedProfile_eq_of_lt hs.1.le hs.2,
      ← compactnessRatio_def]
    exact hcomp_s.le
  · set R : ℝ := (r + Rstar) / 2
    have hR_mem : R ∈ Set.Ioo 0 Rstar := by dsimp only [R]; constructor <;> linarith [hr.1]
    have hcomp := maximalDensity_compactnessRatio_lt hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
      ⟨hr.1, by dsimp only [R]; linarith⟩
    rw [compactnessRatio_def, massFunction_closedProfile_eq_of_lt hr.1 hlt,
      ← compactnessRatio_def]
    exact hcomp.le

end EndpointLimits

/-! ### Part 2: Horizon Exclusion (`2 m_\ast(R_\ast) / R_\ast < 1`) -/

section HorizonExclusion

private lemma hasDerivAt_massFunction_closedProfile {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Ioo 0 (maximalRadius α σ η)) :
    HasDerivAt (massFunction (closedProfile α σ η))
      (4 * Real.pi * r ^ 2 * closedProfile α σ η r) r := by
  set Rstar : ℝ := maximalRadius α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hcl : ContinuousOn (fun s ↦ closedProfile α σ η (min s Rstar)) (Set.Ici 0) :=
    (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
      (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
        ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
  have hd := hasDerivAt_massFunction hcl hr.1
  rw [min_eq_left hr.2.le] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
  exact massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]

private lemma horizon_log_integral_bound {α σ η rStar R : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hrStar : rStar ∈ Set.Ioo 0 (maximalRadius α σ η))
    (hrStar_half : (1 / 2 : ℝ) ≤ compactnessRatio (massFunction (closedProfile α σ η)) rStar)
    (hR : R ∈ Set.Ioo rStar (maximalRadius α σ η)) :
    ∫ r in rStar..R, (maximalRadius α σ η - 2 * massFunction (closedProfile α σ η) r)⁻¹ ≤
      4 * Real.log (Real.sqrt 2) * (maximalRadius α σ η / rStar) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρb : ℝ → ℝ := closedProfile α σ η
  set mb : ℝ → ℝ := massFunction ρb
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hR_pos : 0 < R := hrStar.1.trans hR.1
  have hR_adm := isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le ⟨hR_pos, hR.2⟩
  have hmb_mono : ∀ r ∈ Set.Icc rStar R, mb rStar ≤ mb r := by
    intro r hr
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρb s) volume 0 rStar :=
      (((continuousOn_pow 2).mul (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le)).mono
        (Icc_subset_Icc le_rfl hrStar.2.le)).intervalIntegrable_of_Icc hrStar.1.le
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρb s) volume rStar r :=
      (((continuousOn_pow 2).mul (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le)).mono
        (Icc_subset_Icc hrStar.1.le (hr.2.trans hR.2.le))).intervalIntegrable_of_Icc hr.1
    dsimp only [mb]
    rw [massFunction_def, massFunction_def,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hnn : 0 ≤ ∫ s in rStar..r, s ^ 2 * ρb s :=
      intervalIntegral.integral_nonneg hr.1 fun s hs ↦ by
        have hs_lt : s < Rstar := lt_of_le_of_lt (hs.2.trans hr.2) hR.2
        have hρ_pos := (maximalDensity_bounds_Ico hα hσ hη hη_le
          ⟨hrStar.1.le.trans hs.1, hs_lt⟩).1
        dsimp only [ρb]; rw [closedProfile_eq_of_lt hs_lt]; positivity
    nlinarith [Real.pi_pos]
  have hm_rStar_ge : rStar / 4 ≤ mb rStar := by
    have h1 := hrStar_half
    rw [compactnessRatio_eq_div, le_div_iff₀ hrStar.1] at h1
    linarith
  -- Derivative of g(r) = log(-ζ(ρb(r))) on [rStar, R]
  let g : ℝ → ℝ := fun r ↦ Real.log (-polytropicZeta α σ (ρb r))
  set Rmid : ℝ := (R + Rstar) / 2
  have hRmid_mem : Rmid ∈ Set.Ioo 0 Rstar := by dsimp only [Rmid]; constructor <;> linarith [hR.2]
  have hRmid_adm := isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hRmid_mem
  have hg_deriv : ∀ r ∈ Set.Icc rStar R,
      ∃ g' : ℝ, HasDerivAt g g' r ∧
        (rStar / (4 * Rstar)) * (Rstar - 2 * mb r)⁻¹ ≤ g' := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hrStar.1 hr.1
    have hr_lt_mid : r < Rmid := lt_of_le_of_lt hr.2 (by dsimp only [Rmid]; linarith [hR.2])
    have hr_lt_Rstar : r < Rstar := hr_lt_mid.trans hRmid_mem.2
    have hζ_d := hasDerivAt_polytropicZeta_maximalDensity hα hσ hη hη_le hRmid_adm
      ⟨hr_pos, hr_lt_mid⟩
    have hev : (fun s ↦ -polytropicZeta α σ (ρb s)) =ᶠ[𝓝 r]
        fun s ↦ -polytropicZeta α σ (maximalDensity α σ η s) := by
      filter_upwards [Iio_mem_nhds hr_lt_Rstar] with s hs
      dsimp only [ρb]; rw [closedProfile_eq_of_lt hs]
    have hnegζ_d : HasDerivAt (fun s ↦ -polytropicZeta α σ (ρb s))
        (-((massFunction (maximalDensity α σ η) r / r ^ 2) *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicZeta α σ (maximalDensity α σ η r) -
          (casimirKappa σ)⁻¹ * (r *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r))))) r :=
      hζ_d.neg.congr_of_eventuallyEq hev
    have hρ_mem : maximalDensity α σ η r ∈ Set.Icc 0 (etaThreshold α σ) := by
      have hbd := maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr_pos.le, hr_lt_Rstar⟩
      exact ⟨hbd.1.le, hbd.2.trans hη_le⟩
    have hnegζ_mem := neg_polytropicZeta_mem_Icc hα hσ hρ_mem
    have hnegζ_pos : 0 < -polytropicZeta α σ (ρb r) := by
      dsimp only [ρb]; rw [closedProfile_eq_of_lt hr_lt_Rstar]
      exact lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hnegζ_mem.1
    have hd_g := hnegζ_d.log hnegζ_pos.ne'
    refine ⟨_, hd_g, ?_⟩
    have hmb_eq : massFunction (maximalDensity α σ η) r = mb r :=
      (massFunction_closedProfile_eq_of_lt hr_pos.le hr_lt_Rstar).symm
    have hcomp_lt : compactnessRatio mb r < 1 := by
      have hc := maximalDensity_compactnessRatio_lt hα hσ hη hη_le hRmid_adm
        ⟨hr_pos.le, hr_lt_mid.le⟩
      rwa [compactnessRatio_def, hmb_eq, ← compactnessRatio_def] at hc
    have hden_pos : 0 < r - 2 * mb r := by
      rw [compactnessRatio_eq_div, div_lt_one hr_pos] at hcomp_lt
      exact sub_pos.2 hcomp_lt
    have hden_le : r - 2 * mb r ≤ Rstar - 2 * mb r := by linarith [hr_lt_Rstar]
    have hG_nn : 0 ≤ polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r)) := by
      have hpos' : 0 < -polytropicZeta α σ (maximalDensity α σ η r) := by
        simpa only [ρb, closedProfile_eq_of_lt hr_lt_Rstar] using hnegζ_pos
      exact (isCutoffConvexProfile_polytropicG hα hσ).nonneg_of_pos hpos'
    have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
    have hcomp_pos : 0 < 1 - compactnessRatio mb r := sub_pos.2 hcomp_lt
    have hrew : -((massFunction (maximalDensity α σ η) r / r ^ 2) *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicZeta α σ (maximalDensity α σ η r) -
          (casimirKappa σ)⁻¹ * (r *
            (1 - compactnessRatio (massFunction (maximalDensity α σ η)) r)⁻¹ *
            polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r)))) /
          (-polytropicZeta α σ (ρb r)) =
        mb r / (r * (r - 2 * mb r)) +
          (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio mb r)⁻¹ *
            polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r))) /
            (-polytropicZeta α σ (maximalDensity α σ η r)) := by
      have hρ_eq : ρb r = maximalDensity α σ η r := closedProfile_eq_of_lt hr_lt_Rstar
      have hcomp_eq : compactnessRatio (massFunction (maximalDensity α σ η)) r =
          compactnessRatio mb r := by
        rw [compactnessRatio_def, hmb_eq, ← compactnessRatio_def]
      have hinv_eq : (1 - compactnessRatio mb r)⁻¹ = r / (r - 2 * mb r) := by
        rw [compactnessRatio_eq_div]; field_simp [hr_pos.ne', hden_pos.ne']
      have hne_z : polytropicZeta α σ (maximalDensity α σ η r) ≠ 0 := by
        have h1 : -polytropicZeta α σ (maximalDensity α σ η r) ≠ 0 := by
          rw [← hρ_eq]; exact hnegζ_pos.ne'
        exact neg_ne_zero.1 h1
      rw [hmb_eq, hcomp_eq, hρ_eq, hinv_eq]
      field_simp [hr_pos.ne', hden_pos.ne', hne_z, hk_pos.ne']
      ring
    rw [hrew]
    have hterm2_nn : 0 ≤ (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio mb r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (maximalDensity α σ η r))) /
          (-polytropicZeta α σ (maximalDensity α σ η r)) := by
      have hpos' : 0 < -polytropicZeta α σ (maximalDensity α σ η r) := by
        simpa only [ρb, closedProfile_eq_of_lt hr_lt_Rstar] using hnegζ_pos
      positivity
    have hterm1_ge : (rStar / (4 * Rstar)) * (Rstar - 2 * mb r)⁻¹ ≤
        mb r / (r * (r - 2 * mb r)) := by
      have hm_ge : rStar / 4 ≤ mb r := hm_rStar_ge.trans (hmb_mono r hr)
      have hprod_le : r * (r - 2 * mb r) ≤ Rstar * (Rstar - 2 * mb r) :=
        mul_le_mul hr_lt_Rstar.le hden_le hden_pos.le hRstar_pos.le
      have h1 : (rStar / 4) / (Rstar * (Rstar - 2 * mb r)) ≤
          mb r / (r * (r - 2 * mb r)) :=
        div_le_div₀ (by linarith [hrStar.1]) hm_ge (mul_pos hr_pos hden_pos) hprod_le
      refine le_trans ?_ h1
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_inv]
      ring_nf; exact le_rfl
    linarith
  -- Integrate lower bound via clamped FTC on Φ(r) = g(r) - (rStar/(4 Rstar)) ∫_{rStar}^r h(s)
  have hcont_inv : ContinuousOn (fun s ↦ (Rstar - 2 * mb s)⁻¹) (Set.Icc rStar R) := by
    have hmb_cont : ContinuousOn mb (Set.Icc 0 Rstar) := by
      have hcl : ContinuousOn (fun s ↦ ρb (min s Rstar)) (Set.Ici 0) :=
        (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
          (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
            ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
      exact ((contDiffOn_massFunction hcl).continuousOn.mono Icc_subset_Ici_self).congr fun s hs ↦
        massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]
    refine (continuousOn_const.sub (continuousOn_const.mul
      (hmb_cont.mono (Icc_subset_Icc hrStar.1.le hR.2.le)))).inv₀ fun s hs ↦ ?_
    have hs_pos : 0 < s := lt_of_lt_of_le hrStar.1 hs.1
    have hs_lt : s < Rstar := lt_of_le_of_lt hs.2 hR.2
    have hcomp_s := maximalDensity_compactnessRatio_lt hα hσ hη hη_le hR_adm
      ⟨hs_pos.le, hs.2⟩
    rw [compactnessRatio_eq_div, div_lt_one hs_pos,
      ← massFunction_closedProfile_eq_of_lt hs_pos.le hs_lt] at hcomp_s
    change Rstar - 2 * mb s ≠ 0
    dsimp only [mb]; linarith
  let hcl_inv : ℝ → ℝ := fun s ↦ (Rstar - 2 * mb (max rStar (min s R)))⁻¹
  have hhcl_cont : Continuous hcl_inv := hcont_inv.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun s ↦
      ⟨le_max_left rStar _, max_le hR.1.le (min_le_right s R)⟩
  let Φ : ℝ → ℝ := fun r ↦ g r - (rStar / (4 * Rstar)) * ∫ s in rStar..r, hcl_inv s
  have hΦ_deriv : ∀ r ∈ Set.Icc rStar R, ∃ Φ' ≥ 0, HasDerivAt Φ Φ' r := by
    intro r hr
    obtain ⟨g', hd_g, hge⟩ := hg_deriv r hr
    have hint_d : HasDerivAt (fun x ↦ ∫ s in rStar..x, hcl_inv s) (hcl_inv r) r :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hhcl_cont.intervalIntegrable rStar r)
        (hhcl_cont.stronglyMeasurableAtFilter _ _) hhcl_cont.continuousAt).hasDerivAt
    have hcl_r : hcl_inv r = (Rstar - 2 * mb r)⁻¹ := by
      dsimp only [hcl_inv]; rw [min_eq_left hr.2, max_eq_right hr.1]
    rw [hcl_r] at hint_d
    exact ⟨g' - (rStar / (4 * Rstar)) * (Rstar - 2 * mb r)⁻¹, by linarith,
      hd_g.sub (hint_d.const_mul _)⟩
  have hΦ_mono : Φ rStar ≤ Φ R := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun t ↦ deriv Φ t) hR.1
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΦ_deriv t ht
        exact hd.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΦ_deriv t ⟨ht.1.le, ht.2.le⟩
        rw [hd.deriv]; exact hd)
    obtain ⟨Φ', hΦ'_nn, hd⟩ := hΦ_deriv c ⟨hc.1.le, hc.2.le⟩
    rw [hd.deriv] at hslope
    have hdiv_nn : 0 ≤ (Φ R - Φ rStar) / (R - rStar) := by linarith
    have hsub_nn : 0 ≤ Φ R - Φ rStar :=
      (div_nonneg_iff.1 hdiv_nn).elim (fun h ↦ h.1) (fun h ↦ by linarith [hR.1])
    linarith
  have hg_diff_le : g R - g rStar ≤ Real.log (Real.sqrt 2) := by
    have hρR_mem : maximalDensity α σ η R ∈ Set.Icc 0 (etaThreshold α σ) := by
      have hbd := maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hR_pos.le, hR.2⟩
      exact ⟨hbd.1.le, hbd.2.trans hη_le⟩
    have hρ0_mem : maximalDensity α σ η rStar ∈ Set.Icc 0 (etaThreshold α σ) := by
      have hbd := maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hrStar.1.le, hrStar.2⟩
      exact ⟨hbd.1.le, hbd.2.trans hη_le⟩
    have hR_le := (neg_polytropicZeta_mem_Icc hα hσ hρR_mem).2
    have h0_ge := (neg_polytropicZeta_mem_Icc hα hσ hρ0_mem).1
    have hR_pos_z : 0 < -polytropicZeta α σ (ρb R) := by
      dsimp only [ρb]; rw [closedProfile_eq_of_lt hR.2]
      exact lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos))
        (neg_polytropicZeta_mem_Icc hα hσ hρR_mem).1
    have h0_pos_z : 0 < -polytropicZeta α σ (ρb rStar) := by
      dsimp only [ρb]; rw [closedProfile_eq_of_lt hrStar.2]
      exact lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) h0_ge
    dsimp only [g]
    rw [← Real.log_div hR_pos_z.ne' h0_pos_z.ne']
    refine Real.log_le_log (div_pos hR_pos_z h0_pos_z) ?_
    rw [div_le_iff₀ h0_pos_z]
    have hR_le' : -polytropicZeta α σ (ρb R) ≤ α := by
      dsimp only [ρb]; rwa [closedProfile_eq_of_lt hR.2]
    have h0_ge' : α / Real.sqrt 2 ≤ -polytropicZeta α σ (ρb rStar) := by
      dsimp only [ρb]; rwa [closedProfile_eq_of_lt hrStar.2]
    calc
      -polytropicZeta α σ (ρb R) ≤ α := hR_le'
      _ = Real.sqrt 2 * (α / Real.sqrt 2) := by
          field_simp [(Real.sqrt_pos.2 two_pos).ne']
      _ ≤ Real.sqrt 2 * (-polytropicZeta α σ (ρb rStar)) :=
          mul_le_mul_of_nonneg_left h0_ge' (Real.sqrt_nonneg 2)
  have hint_eq : ∫ s in rStar..R, hcl_inv s = ∫ s in rStar..R, (Rstar - 2 * mb s)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hR.1.le] at hs
    dsimp only [hcl_inv]; rw [min_eq_left hs.2, max_eq_right hs.1]
  dsimp only [Φ] at hΦ_mono
  rw [intervalIntegral.integral_same, mul_zero, sub_zero, hint_eq] at hΦ_mono
  have h1 : (rStar / (4 * Rstar)) * ∫ s in rStar..R, (Rstar - 2 * mb s)⁻¹ ≤
      Real.log (Real.sqrt 2) := by linarith
  have hfac_pos : 0 < rStar / (4 * Rstar) := div_pos hrStar.1 (mul_pos (by norm_num) hRstar_pos)
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hfac_pos).le
  rw [inv_mul_cancel_left₀ hfac_pos.ne'] at h2
  refine h2.trans_eq ?_
  field_simp [hrStar.1.ne', hRstar_pos.ne']

private lemma compactnessRatio_closedProfile_lt_one_maximalRadius {α σ η : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    compactnessRatio (massFunction (closedProfile α σ η)) (maximalRadius α σ η) < 1 := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρb : ℝ → ℝ := closedProfile α σ η
  set mb : ℝ → ℝ := massFunction ρb
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  by_contra hnot
  have hcomp_eq : compactnessRatio mb Rstar = 1 :=
    le_antisymm (compactnessRatio_closedProfile_le_one hα hσ hσ_lt hη hη_le ⟨hRstar_pos.le, le_rfl⟩)
      (not_lt.1 hnot)
  have hm_Rstar : 2 * mb Rstar = Rstar := by
    rw [compactnessRatio_eq_div, div_eq_one_iff_eq hRstar_pos.ne'] at hcomp_eq
    exact hcomp_eq
  -- Intermediate value theorem finds rStar ∈ (0, Rstar) with compactnessRatio mb rStar = 1/2
  have hcont_c := continuousOn_compactnessRatio_closedProfile hα hσ hσ_lt hη hη_le
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (compactnessRatio mb 0) (compactnessRatio mb Rstar) := by
    rw [compactnessRatio_zero, hcomp_eq]; norm_num
  obtain ⟨rStar, hrStar_Icc, hrStar_eq⟩ :=
    intermediate_value_Icc hRstar_pos.le hcont_c hhalf_mem
  have hrStar_pos : 0 < rStar := lt_of_le_of_ne hrStar_Icc.1 fun h0 ↦ by
    rw [← h0, compactnessRatio_zero] at hrStar_eq; norm_num at hrStar_eq
  have hrStar_lt : rStar < Rstar := lt_of_le_of_ne hrStar_Icc.2 fun h1 ↦ by
    rw [h1, hcomp_eq] at hrStar_eq; norm_num at hrStar_eq
  -- Bound log((Rstar - 2 mb rStar) / (Rstar - 2 mb R)) uniformly for all R ∈ (rStar, Rstar)
  set C : ℝ := 32 * Real.pi * (Rstar ^ 3 / rStar) * η * Real.log (Real.sqrt 2)
  have hlog_bd : ∀ R ∈ Set.Ioo rStar Rstar,
      Real.log (Rstar - 2 * mb rStar) - Real.log (Rstar - 2 * mb R) ≤ C := by
    intro R hR
    have hint_bd := horizon_log_integral_bound hα hσ hσ_lt hη hη_le ⟨hrStar_pos, hrStar_lt⟩
      hrStar_eq.ge hR
    have hmb_lt : ∀ r ∈ Set.Icc rStar R, 0 < Rstar - 2 * mb r := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hrStar_pos hr.1
      have hr_lt : r < Rstar := lt_of_le_of_lt hr.2 hR.2
      have hcomp_r := maximalDensity_compactnessRatio_lt hα hσ hη hη_le
        (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le ⟨hr_pos, hr_lt⟩) ⟨hr_pos.le, le_rfl⟩
      rw [compactnessRatio_eq_div, div_lt_one hr_pos,
        ← massFunction_closedProfile_eq_of_lt hr_pos.le hr_lt] at hcomp_r
      linarith
    have hd_log : ∀ r ∈ Set.Icc rStar R,
        HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * Real.log (Rstar - 2 * mb s))
          ((4 * Real.pi * r ^ 2 * ρb r) / (Rstar - 2 * mb r)) r := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hrStar_pos hr.1
      have hr_lt : r < Rstar := lt_of_le_of_lt hr.2 hR.2
      have hd_m := hasDerivAt_massFunction_closedProfile hα hσ hσ_lt hη hη_le ⟨hr_pos, hr_lt⟩
      have hd_sub : HasDerivAt (fun s ↦ Rstar - 2 * mb s)
          (-(2 * (4 * Real.pi * r ^ 2 * ρb r))) r := by
        simpa only [zero_sub] using (hd_m.const_mul 2).const_sub Rstar
      have hd_l := (hd_sub.log (hmb_lt r hr).ne').const_mul (-(1 / 2 : ℝ))
      refine hd_l.congr_deriv ?_
      ring
    have hcont_num : ContinuousOn (fun r ↦ (4 * Real.pi * r ^ 2 * ρb r) / (Rstar - 2 * mb r))
        (Set.Icc rStar R) := by
      have hmb_cont : ContinuousOn mb (Set.Icc 0 Rstar) := by
        have hcl : ContinuousOn (fun s ↦ ρb (min s Rstar)) (Set.Ici 0) :=
          (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
            (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
              ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
        exact ((contDiffOn_massFunction hcl).continuousOn.mono Icc_subset_Ici_self).congr fun s hs ↦
          massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]
      exact ((continuousOn_const.mul (continuousOn_pow 2)).mul
        ((continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).mono
          (Icc_subset_Icc hrStar_pos.le hR.2.le))).div
        (continuousOn_const.sub (continuousOn_const.mul
          (hmb_cont.mono (Icc_subset_Icc hrStar_pos.le hR.2.le))))
        fun r hr ↦ (hmb_lt r hr).ne'
    have hcont_den : ContinuousOn (fun r ↦ (Rstar - 2 * mb r)⁻¹) (Set.Icc rStar R) := by
      have hmb_cont : ContinuousOn mb (Set.Icc 0 Rstar) := by
        have hcl : ContinuousOn (fun s ↦ ρb (min s Rstar)) (Set.Ici 0) :=
          (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
            (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
              ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
        exact ((contDiffOn_massFunction hcl).continuousOn.mono Icc_subset_Ici_self).congr fun s hs ↦
          massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]
      exact (continuousOn_const.sub (continuousOn_const.mul
        (hmb_cont.mono (Icc_subset_Icc hrStar_pos.le hR.2.le)))).inv₀ fun r hr ↦ (hmb_lt r hr).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -(1 / 2 : ℝ) * Real.log (Rstar - 2 * mb s))
      (f' := fun r ↦ (4 * Real.pi * r ^ 2 * ρb r) / (Rstar - 2 * mb r))
      (fun r hr ↦ hd_log r (by rwa [Set.uIcc_of_le hR.1.le] at hr))
      (hcont_num.intervalIntegrable_of_Icc hR.1.le)
    have hmono : ∫ r in rStar..R, (4 * Real.pi * r ^ 2 * ρb r) / (Rstar - 2 * mb r) ≤
        ∫ r in rStar..R, (4 * Real.pi * Rstar ^ 2 * η) * (Rstar - 2 * mb r)⁻¹ := by
      refine intervalIntegral.integral_mono_on hR.1.le
        (hcont_num.intervalIntegrable_of_Icc hR.1.le)
        ((continuousOn_const.mul hcont_den).intervalIntegrable_of_Icc hR.1.le) fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hrStar_pos hr.1
      have hr_lt : r < Rstar := lt_of_le_of_lt hr.2 hR.2
      have hρ_le : ρb r ≤ η := by
        dsimp only [ρb]; rw [closedProfile_eq_of_lt hr_lt]
        exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr_pos.le, hr_lt⟩).2
      have hρ_nn : 0 ≤ ρb r := by
        dsimp only [ρb]; rw [closedProfile_eq_of_lt hr_lt]
        exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr_pos.le, hr_lt⟩).1.le
      have hnum : 4 * Real.pi * r ^ 2 * ρb r ≤ 4 * Real.pi * Rstar ^ 2 * η :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_lt.le 2) (by positivity))
          hρ_le hρ_nn (by positivity)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum (inv_pos.2 (hmb_lt r hr)).le
    rw [hftc, intervalIntegral.integral_const_mul] at hmono
    have hstep := mul_le_mul_of_nonneg_left hint_bd
      (by positivity : 0 ≤ 4 * Real.pi * Rstar ^ 2 * η)
    have hcomb : (1 / 2 : ℝ) * (Real.log (Rstar - 2 * mb rStar) - Real.log (Rstar - 2 * mb R)) ≤
        (4 * Real.pi * Rstar ^ 2 * η) * (4 * Real.log (Real.sqrt 2) * (Rstar / rStar)) := by
      linarith
    have hC_eq : 2 * ((4 * Real.pi * Rstar ^ 2 * η) *
          (4 * Real.log (Real.sqrt 2) * (Rstar / rStar))) = C := by
      dsimp only [C]; field_simp [hrStar_pos.ne']; ring
    linarith
  -- As R → Rstar⁻, Rstar - 2 mb R → 0⁺ so -log(Rstar - 2 mb R) → +∞, contradicting C
  have hmb_cont : ContinuousOn mb (Set.Icc 0 Rstar) := by
    have hcl : ContinuousOn (fun s ↦ ρb (min s Rstar)) (Set.Ici 0) :=
      (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).comp
        (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
          ⟨le_min hs hRstar_pos.le, min_le_right s Rstar⟩
    exact ((contDiffOn_massFunction hcl).continuousOn.mono Icc_subset_Ici_self).congr fun s hs ↦
      massFunction_congr hs.1 fun t ht ↦ by rw [min_eq_left (ht.2.trans hs.2)]
  have htend_gap : Tendsto (fun R ↦ Rstar - 2 * mb R) (𝓝[<] Rstar) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hgap_cont : ContinuousOn (fun s ↦ Rstar - 2 * mb s) (Set.Icc 0 Rstar) :=
        continuousOn_const.sub (continuousOn_const.mul hmb_cont)
      have hcont_at : Tendsto (fun s ↦ Rstar - 2 * mb s) (𝓝[Set.Icc 0 Rstar] Rstar) (𝓝 0) := by
        simpa only [hm_Rstar, sub_self] using (hgap_cont Rstar ⟨hRstar_pos.le, le_rfl⟩).tendsto
      refine hcont_at.mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs using ⟨hs.1.le, hs.2.le⟩
    · filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs
      have hcomp_s := maximalDensity_compactnessRatio_lt hα hσ hη hη_le
        (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hs) ⟨hs.1.le, le_rfl⟩
      rw [compactnessRatio_eq_div, div_lt_one hs.1,
        ← massFunction_closedProfile_eq_of_lt hs.1.le hs.2] at hcomp_s
      change 0 < Rstar - 2 * mb s
      linarith [hs.2]
  have htend_log : Tendsto (fun R ↦ Real.log (Rstar - 2 * mb R)) (𝓝[<] Rstar) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp htend_gap
  have hev_lt : ∀ᶠ R in 𝓝[<] Rstar,
      Real.log (Rstar - 2 * mb R) < Real.log (Rstar - 2 * mb rStar) - C :=
    htend_log.eventually (eventually_lt_atBot _)
  have hev_in : ∀ᶠ R in 𝓝[<] Rstar, R ∈ Set.Ioo rStar Rstar := Ioo_mem_nhdsLT hrStar_lt
  obtain ⟨R, hR_lt, hR_in⟩ := (hev_lt.and hev_in).exists
  linarith [hlog_bd R hR_in]

end HorizonExclusion

/-! ### Part 3: Boundary Vanishing, Regularity, and Theorem `EL_exi` -/

section BoundaryAndExistence

private lemma compactnessRatio_closedProfile_lt_one_Icc {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Icc 0 (maximalRadius α σ η)) :
    compactnessRatio (massFunction (closedProfile α σ η)) r < 1 := by
  set Rstar : ℝ := maximalRadius α σ η
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact compactnessRatio_closedProfile_lt_one_maximalRadius hα hσ hσ_lt hη hη_le
  · have hc := maximalDensity_compactnessRatio_lt hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le
        ⟨by linarith [hr.1, hlt], by linarith [hlt]⟩ :
        IsAdmissibleRadius α σ η ((r + Rstar) / 2))
      ⟨hr.1, by linarith⟩
    rwa [compactnessRatio_def, ← massFunction_closedProfile_eq_of_lt hr.1 hlt,
      ← compactnessRatio_def] at hc

private lemma isFixedPointSol_closedProfile {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    IsFixedPointSol α σ η (maximalRadius α σ η) (closedProfile α σ η) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρb : ℝ → ℝ := closedProfile α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hρb_cont := continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le
  have hρb_nn : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρb r := fun r hr ↦ by
    dsimp only [ρb]
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [closedProfile_at_maximalRadius]
      exact (maximalDensityLimit_mem_Icc hα hσ hσ_lt hη hη_le).1
    · rw [closedProfile_eq_of_lt hlt]
      exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr.1, hlt⟩).1.le
  have hcomp_all : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρb) r < 1 := fun r hr ↦
    compactnessRatio_closedProfile_lt_one_Icc hα hσ hσ_lt hη hη_le hr
  have hI_cont := continuousOn_fixedPointIntegrand_of_nonneg hα hσ hRstar_pos hρb_cont hρb_nn
    hcomp_all
  have hRHS_cont : ContinuousOn
      (fun r ↦ η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
        ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρb s) (Set.Icc 0 Rstar) := by
    have hi : IntegrableOn (fixedPointIntegrand α σ ρb) (Set.uIcc 0 Rstar) volume := by
      rw [Set.uIcc_of_le hRstar_pos.le]; exact hI_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρb s)
        (Set.Icc 0 Rstar) :=
      Set.uIcc_of_le hRstar_pos.le ▸ intervalIntegral.continuousOn_primitive_interval hi
    exact continuousOn_const.sub (continuousOn_const.mul hprim)
  rw [isFixedPointSol_iff]
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hLHS_t : Tendsto ρb (𝓝[<] Rstar) (𝓝 (ρb Rstar)) := by
      refine (hρb_cont Rstar ⟨hRstar_pos.le, le_rfl⟩).mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs using ⟨hs.1.le, hs.2.le⟩
    have hRHS_t : Tendsto
        (fun x ↦ η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
          ∫ s in (0 : ℝ)..x, fixedPointIntegrand α σ ρb s)
        (𝓝[<] Rstar)
        (𝓝 (η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
          ∫ s in (0 : ℝ)..Rstar, fixedPointIntegrand α σ ρb s)) := by
      refine (hRHS_cont Rstar ⟨hRstar_pos.le, le_rfl⟩).mono_left ?_
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs using ⟨hs.1.le, hs.2.le⟩
    have hev : ρb =ᶠ[𝓝[<] Rstar]
        fun x ↦ η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
          ∫ s in (0 : ℝ)..x, fixedPointIntegrand α σ ρb s := by
      filter_upwards [Ioo_mem_nhdsLT hRstar_pos] with s hs
      have hsol_s := (isFixedPointSol_iff α σ η s (maximalDensity α σ η)).1
        (maximalDensity_isFixedPointSol hα hσ hη hη_le
          (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hs)) s ⟨hs.1.le, le_rfl⟩
      dsimp only [ρb]
      rw [closedProfile_eq_of_lt hs.2, hsol_s]
      congr 2
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hs.1.le] at ht
      exact (fixedPointIntegrand_congr ht.1 fun u hu ↦
        closedProfile_eq_of_lt (lt_of_le_of_lt (hu.2.trans ht.2) hs.2)).symm
    exact tendsto_nhds_unique hLHS_t (hRHS_t.congr' hev.symm)
  · set R : ℝ := (r + Rstar) / 2
    have hR_mem : R ∈ Set.Ioo 0 Rstar := by dsimp only [R]; constructor <;> linarith [hr.1]
    have hsol_R := (isFixedPointSol_iff α σ η R (maximalDensity α σ η)).1
      (maximalDensity_isFixedPointSol hα hσ hη hη_le
        (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem))
      r ⟨hr.1, by dsimp only [R]; linarith⟩
    dsimp only [ρb]
    rw [closedProfile_eq_of_lt hlt, hsol_R]
    congr 2
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hr.1] at ht
    exact (fixedPointIntegrand_congr ht.1 fun u hu ↦
      closedProfile_eq_of_lt (lt_of_le_of_lt (hu.2.trans ht.2) hlt)).symm

/-- Boundary vanishing `\lim_{r \to R_\ast^-} \rho_\ast(r) = 0`: if the limit were strictly
positive, `closedProfile` would define an admissible solution on `[0, R_\ast]`, contradicting
maximality of `R_\ast`. -/
theorem maximalDensityLimit_eq_zero {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    maximalDensityLimit α σ η = 0 := by
  set Rstar : ℝ := maximalRadius α σ η
  have hL_mem := maximalDensityLimit_mem_Icc hα hσ hσ_lt hη hη_le
  refine le_antisymm ?_ hL_mem.1
  by_contra! hL_pos
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hadm : IsAdmissibleRadius α σ η Rstar := by
    rw [isAdmissibleRadius_iff]
    refine ⟨hRstar_pos, closedProfile α σ η,
      continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le,
      isFixedPointSol_closedProfile hα hσ hσ_lt hη hη_le, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · rw [closedProfile_at_maximalRadius]; exact ⟨hL_pos, hL_mem.2⟩
      · rw [closedProfile_eq_of_lt hlt]
        exact maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr.1, hlt⟩
    · exact compactnessRatio_closedProfile_lt_one_Icc hα hσ hσ_lt hη hη_le hr
  exact not_isAdmissibleRadius_maximalRadius hα hσ hσ_lt hη hη_le hadm

private lemma closedProfile_eqOn_maximalDensity {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    Set.EqOn (closedProfile α σ η) (maximalDensity α σ η) (Set.Icc 0 (maximalRadius α σ η)) := by
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · rw [closedProfile_at_maximalRadius, maximalDensityLimit_eq_zero hα hσ hσ_lt hη hη_le,
      maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl]
  · exact closedProfile_eq_of_lt hlt

/-- Horizon-free compactness `0 \le 2 m_\ast(r) / r < 1` on the closed interval `[0, R_\ast]`. -/
theorem maximalDensity_compactnessRatio_lt_one_Icc {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hr : r ∈ Set.Icc 0 (maximalRadius α σ η)) :
    0 ≤ compactnessRatio (massFunction (maximalDensity α σ η)) r ∧
      compactnessRatio (massFunction (maximalDensity α σ η)) r < 1 := by
  have hEq := closedProfile_eqOn_maximalDensity hα hσ hσ_lt hη hη_le
  have hm_eq : massFunction (maximalDensity α σ η) r = massFunction (closedProfile α σ η) r :=
    massFunction_congr hr.1 (hEq.symm.mono (Icc_subset_Icc le_rfl hr.2))
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · rw [compactnessRatio_eq_div, massFunction_def]
      refine div_nonneg (mul_nonneg zero_le_two (mul_nonneg (by positivity) ?_)) hr_pos.le
      refine intervalIntegral.integral_nonneg hr_pos.le fun s hs ↦ mul_nonneg (sq_nonneg s) ?_
      rcases eq_or_lt_of_le (hs.2.trans hr.2) with hEqR | hlt
      · rw [hEqR, maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl]
      · exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hs.1, hlt⟩).1.le
  · rw [compactnessRatio_def, hm_eq, ← compactnessRatio_def]
    exact compactnessRatio_closedProfile_lt_one_Icc hα hσ hσ_lt hη hη_le hr

/-- Global continuity of `maximalDensity` on `[0, \infty)`, matching `0` continuously at `R_\ast`.
-/
theorem maximalDensity_continuousOn_Ici {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ContinuousOn (maximalDensity α σ η) (Set.Ici 0) := by
  set Rstar : ℝ := maximalRadius α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 Rstar ∪ Set.Ici Rstar := by
    ext r; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hr; rcases le_or_gt r Rstar with hle | hgt
      · exact Or.inl ⟨hr, hle⟩
      · exact Or.inr hgt.le
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact hRstar_pos.le.trans hr
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
  · exact (continuousOn_closedProfile_Icc hα hσ hσ_lt hη hη_le).congr
      (closedProfile_eqOn_maximalDensity hα hσ hσ_lt hη hη_le).symm
  · exact continuousOn_const.congr fun r (hr : Rstar ≤ r) ↦
      maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hr

/-- `maximalDensity` solves the Volterra fixed-point equation on the closed interval `[0, R_\ast]`.
-/
theorem maximalDensity_isFixedPointSol_maximalRadius {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    IsFixedPointSol α σ η (maximalRadius α σ η) (maximalDensity α σ η) :=
  (isFixedPointSol_congr (closedProfile_eqOn_maximalDensity hα hσ hσ_lt hη hη_le)).1
    (isFixedPointSol_closedProfile hα hσ hσ_lt hη hη_le)

/-- Strict decrease of `maximalDensity` on the closed support `[0, R_\ast]`. -/
theorem maximalDensity_strictAntiOn_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    StrictAntiOn (maximalDensity α σ η) (Set.Icc 0 (maximalRadius α σ η)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases eq_or_lt_of_le hr₂.2 with rfl | hlt2
  · rw [maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl]
    exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr₁.1, hlt⟩).1
  · exact maximalDensity_strictAntiOn_Ico hα hσ hη hη_le ⟨hr₁.1, hlt.trans hlt2⟩
      ⟨hr₂.1, hlt2⟩ hlt

/-- `C^1([0, R_\ast])` regularity of `maximalDensity`. -/
theorem contDiffOn_maximalDensity_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ContDiffOn ℝ 1 (maximalDensity α σ η) (Set.Icc 0 (maximalRadius α σ η)) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρ : ℝ → ℝ := maximalDensity α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 Rstar) :=
    (maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le).mono Icc_subset_Ici_self
  have hρ_nn : ∀ r ∈ Set.Icc 0 Rstar, 0 ≤ ρ r := fun r hr ↦ by
    dsimp only [ρ]
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl]
    · exact (maximalDensity_bounds_Ico hα hσ hη hη_le ⟨hr.1, hlt⟩).1.le
  have hcomp : ∀ r ∈ Set.Icc 0 Rstar, compactnessRatio (massFunction ρ) r < 1 := fun r hr ↦
    (maximalDensity_compactnessRatio_lt_one_Icc hα hσ hσ_lt hη hη_le hr).2
  have hI_cont := continuousOn_fixedPointIntegrand_of_nonneg hα hσ hRstar_pos hρ_cont hρ_nn hcomp
  let g : ℝ → ℝ := fun s ↦ -(1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
    fixedPointIntegrand α σ ρ (max 0 (min s Rstar))
  have hg_cont : Continuous g := continuous_const.mul (hI_cont.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun s ↦
      ⟨le_max_left 0 _, max_le hRstar_pos.le (min_le_right s Rstar)⟩)
  have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ η + ∫ s in (0 : ℝ)..x, g s) (g r) r := fun r ↦ by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 r)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).hasDerivAt.const_add η
  have hc1 : ContDiff ℝ 1 (fun x ↦ η + ∫ s in (0 : ℝ)..x, g s) :=
    contDiff_one_iff_deriv.2 ⟨fun r ↦ (hd r).differentiableAt,
      by rwa [funext fun r ↦ (hd r).deriv]⟩
  refine hc1.contDiffOn.congr fun r hr ↦ ?_
  have hsol := (isFixedPointSol_iff α σ η Rstar ρ).1
    (maximalDensity_isFixedPointSol_maximalRadius hα hσ hσ_lt hη hη_le) r hr
  have hint_eq : ∫ s in (0 : ℝ)..r, g s =
      -(1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
        ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρ s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    dsimp only [g]; rw [min_eq_left (hs.2.trans hr.2), max_eq_right hs.1]
  rw [hsol, hint_eq]; ring

/-- `C^2([0, R_\ast])` regularity of the enclosed mass function `m_\ast = \mathrm{massFunction}
\rho_\ast`. -/
theorem contDiffOn_massFunction_maximalDensity_Icc {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ContDiffOn ℝ 2 (massFunction (maximalDensity α σ η)) (Set.Icc 0 (maximalRadius α σ η)) := by
  set Rstar : ℝ := maximalRadius α σ η
  set ρ : ℝ → ℝ := maximalDensity α σ η
  have hRstar_pos := maximalRadius_pos hα hσ hσ_lt hη hη_le
  have hρ_cont := maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le
  have hρ_c1 := contDiffOn_maximalDensity_Icc hα hσ hσ_lt hη hη_le
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hRstar_pos)]
  refine ⟨fun r hr ↦ (hasDerivWithinAt_massFunction_Ici hρ_cont hr.1).mono Icc_subset_Ici_self
      |>.differentiableWithinAt, by simp, ?_⟩
  have hc1_rhs : ContDiffOn ℝ 1 (fun r : ℝ ↦ 4 * Real.pi * r ^ 2 * ρ r) (Set.Icc 0 Rstar) :=
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hρ_c1)
  refine hc1_rhs.congr fun r hr ↦ ?_
  exact ((hasDerivWithinAt_massFunction_Ici hρ_cont hr.1).mono Icc_subset_Ici_self).derivWithin
    (uniqueDiffOn_Icc hRstar_pos r hr)

/-- Unconditional existence of a compactly supported, horizon-free `C^2([0, R_\ast])` solution
`m_\ast` (with strictly decreasing `C^1([0, R_\ast])` energy density `\rho_\ast`) to the radial
Euler--Lagrange equation for every `\alpha > 0`, `\sigma \in (0, 3/2)`, and
`0 < \eta \le \mathrm{etaThreshold}(\alpha, \sigma)`. -/
theorem exists_eulerLagrange_solution {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ∃ (Rstar : ℝ) (ρstar : ℝ → ℝ),
      0 < Rstar ∧
      ContDiffOn ℝ 2 (massFunction ρstar) (Set.Icc 0 Rstar) ∧
      ContDiffOn ℝ 1 ρstar (Set.Icc 0 Rstar) ∧
      ContinuousOn ρstar (Set.Ici 0) ∧
      (∀ r ∈ Set.Ioo 0 Rstar, eulerLagrangeResidual α σ ρstar r = 0) ∧
      (∀ r ∈ Set.Ioo 0 Rstar,
        -casimirKappa σ * deriv (eulerLagrangeMomentum α σ (massFunction ρstar)) r =
          r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρstar r) ^ (3 / 2 : ℝ) *
            polytropicCalG α σ (casimirKappa σ * (deriv (massFunction ρstar) r / r ^ 2))) ∧
      (∀ r ∈ Set.Icc 0 Rstar,
        0 ≤ compactnessRatio (massFunction ρstar) r ∧
          compactnessRatio (massFunction ρstar) r < 1) ∧
      (∀ r ∈ Set.Ico 0 Rstar, 0 < ρstar r ∧ ρstar r ≤ η) ∧
      ρstar 0 = η ∧
      ρstar Rstar = 0 ∧
      (∀ r ≥ Rstar, ρstar r = 0) ∧
      StrictAntiOn ρstar (Set.Icc 0 Rstar) := by
  refine ⟨maximalRadius α σ η, maximalDensity α σ η,
    maximalRadius_pos hα hσ hσ_lt hη hη_le,
    contDiffOn_massFunction_maximalDensity_Icc hα hσ hσ_lt hη hη_le,
    contDiffOn_maximalDensity_Icc hα hσ hσ_lt hη hη_le,
    maximalDensity_continuousOn_Ici hα hσ hσ_lt hη hη_le,
    fun r hr ↦ ?_, fun r hr ↦ ?_,
    fun r hr ↦ maximalDensity_compactnessRatio_lt_one_Icc hα hσ hσ_lt hη hη_le hr,
    fun r hr ↦ maximalDensity_bounds_Ico hα hσ hη hη_le hr,
    maximalDensity_zero hα hσ hη hη_le,
    maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le le_rfl,
    fun r hr ↦ maximalDensity_eq_zero_of_ge hα hσ hσ_lt hη hη_le hr,
    maximalDensity_strictAntiOn_Icc hα hσ hσ_lt hη hη_le⟩
  · set R : ℝ := (r + maximalRadius α σ η) / 2
    have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
      dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
    exact eulerLagrangeResidual_maximalDensity_eq_zero hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
      ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩
  · set R : ℝ := (r + maximalRadius α σ η) / 2
    have hR_mem : R ∈ Set.Ioo 0 (maximalRadius α σ η) := by
      dsimp only [R]; constructor <;> linarith [hr.1, hr.2]
    have hl := eulerLagrangeResidual_maximalDensity_eq_zero hα hσ hη hη_le
      (isAdmissibleRadius_of_mem_Ioo hα hσ hη hη_le hR_mem)
      ⟨hr.1, by dsimp only [R]; linarith [hr.2]⟩
    rw [eulerLagrangeResidual_def] at hl
    linarith

end BoundaryAndExistence

end Papers.arxiv_2202_01835
