module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.Defs
public import PaperLib.Analysis.KineticTransport.PlanckDistribution
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Errata, Repaired Identities, and Non-Vacuity Witnesses (`arXiv:2211.16695v1`)

This module records mathematical errata identified in `arXiv:2211.16695v1`, proves the
corresponding repaired results, proves the global equilibrium uniqueness theorem for Planck
weights, and provides non-degenerate intended-domain witnesses for all PDE predicates in
`Papers.arxiv-2211.16695.Defs`.

## Main results

- `Papers.arxiv_2211_16695.planckWeights_equilibrium_unique`: global uniqueness of
  `(T_r, ρ)` for Planck-weighted group equilibrium `σ^1_{a,g}(T_r) ρ_g = σ^2_{a,g}(T) B_g(T)`
  with total energy balance `∑_g ρ_g = ∑_g B_g(T_r)`.
- `Papers.arxiv_2211_16695.erratum_eq3_2a_sign_error`: counterexample showing the sign error
  in eq. (3.2a) (`- L_s σ_s (ρ - I)` vs `+ L_s σ_s (ρ - I)`).
- `Papers.arxiv_2211_16695.erratum_eq3_25a_printed_energy_sign` and
  `erratum_eq3_25a_sign_error`: reversed diffusion/energy flux sign for printed eq. (3.25a)
  (`+ ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)`) and explicit `FreqGrid 1` witness violating the printed
  sign while satisfying the repaired `- ∇ · (...)` system.
- `Papers.arxiv_2211_16695.erratum_eq4_10_general_weights_counterexample` and
  `erratum_eq4_11_to_eq4_12_counterexample`: refutation of eq. (4.10) → (4.12) (and eqs.
  5.4 → 5.6, 6.12 → 6.14) for general normalized weights and via eq. (4.11).
- `Papers.arxiv_2211_16695.erratum_eq5_7_sign_theorem` and
  `erratum_eq5_7_counterexample`: repaired minus sign in eq. (5.7) and counterexample to the
  printed positive sign.
- `Papers.arxiv_2211_16695.evenPart_eq_slabRho_add_evenPart_slabQ` and
  `erratum_eq6_5_missing_half`: repaired eq. (6.5) with factor `1/2` and counterexample to
  the printed unscaled expression.
- `nonvacuity_*`: non-degenerate intended-domain solutions of all seven PDE systems in
  `Defs.lean`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. Global uniqueness for Planck-weighted equilibrium -/

private lemma groupPlanck_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ} (hT : 0 < T) :
    0 < grid.groupPlanck g T := by
  rw [FreqGrid.groupPlanck_def, FreqGrid.groupInt_def]
  have hle : grid.lo g ≤ grid.hi g := by
    rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact (grid.strictMono g.castSucc_lt_succ).le
  have hsub : Ioc (grid.lo g) (grid.hi g) ⊆ Ioi (0 : ℝ) :=
    fun _ hν ↦ lt_of_le_of_lt (grid.lo_nonneg g) hν.1
  have hint : IntervalIntegrable (fun ν ↦ dimensionlessPlanck ν T) volume
      (grid.lo g) (grid.hi g) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      ((integrableOn_dimensionlessPlanck hT).mono_set hsub)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun ν hν ↦ dimensionlessPlanck_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT)
    (by rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ)

private lemma groupInt_sigma_planck_pos {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {σ_a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσ_pos : ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a ν)
    (hσ_int : IntervalIntegrable (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) volume
      (grid.lo g) (grid.hi g)) :
    0 < grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) := by
  rw [FreqGrid.groupInt_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hσ_int
    (fun ν hν ↦ mul_pos (hσ_pos ν hν)
      (dimensionlessPlanck_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT))
    (by rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ)

private lemma groupInt_sigma_planck_lt {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {σ_a : ℝ → ℝ} {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ < T₂)
    (hσ_pos : ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a ν)
    (hσ_int1 : IntervalIntegrable (fun ν ↦ σ_a ν * dimensionlessPlanck ν T₁) volume
      (grid.lo g) (grid.hi g))
    (hσ_int2 : IntervalIntegrable (fun ν ↦ σ_a ν * dimensionlessPlanck ν T₂) volume
      (grid.lo g) (grid.hi g)) :
    grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T₁) <
      grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T₂) := by
  have hdiff_pos : 0 < grid.groupInt g (fun ν ↦
      σ_a ν * dimensionlessPlanck ν T₂ - σ_a ν * dimensionlessPlanck ν T₁) := by
    rw [FreqGrid.groupInt_def]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hσ_int2.sub hσ_int1)
      (fun ν hν ↦ ?_)
      (by rw [FreqGrid.lo_def, FreqGrid.hi_def]; exact grid.strictMono g.castSucc_lt_succ)
    have hν_pos : 0 < ν := lt_of_le_of_lt (grid.lo_nonneg g) hν.1
    have hB : dimensionlessPlanck ν T₁ < dimensionlessPlanck ν T₂ :=
      dimensionlessPlanck_strictMono_temp hν_pos hT₁ (hT₁.trans hT₁₂) hT₁₂
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hB (hσ_pos ν hν))
  rw [FreqGrid.groupInt_def, intervalIntegral.integral_sub hσ_int2 hσ_int1] at hdiff_pos
  rw [FreqGrid.groupInt_def, FreqGrid.groupInt_def]; linarith

/-- **Global uniqueness for Planck-weighted group equilibrium**:
for any strictly positive integrable opacity `σ_a` and any frequency partition `grid` (`G ≥ 1`),
if the Planck-weighted balance `σ^1_{a,g}(T_r) ρ_g = σ^2_{a,g}(T) B_g(T)` holds in every group
together with total radiation-temperature energy matching `∑ g, ρ g = ∑ g, B_g(T_r)`, then
necessarily `T_r = T` and `ρ_g = B_g(T)` for all `g`. -/
theorem planckWeights_equilibrium_unique {G : ℕ} [NeZero G] (grid : FreqGrid G)
    {σ_a : ℝ → ℝ} {T T_r : ℝ} {ρ : Fin G → ℝ} (hT : 0 < T) (hTr : 0 < T_r)
    (hσ_pos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a ν)
    (hσ_int_T : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) volume (grid.lo g) (grid.hi g))
    (hσ_int_Tr : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) volume (grid.lo g) (grid.hi g))
    (hbal : ∀ g : Fin G,
      planckMeanAbsorb grid g σ_a T_r * ρ g =
        planckMeanAbsorb grid g σ_a T * grid.groupPlanck g T)
    (hsum : ∑ g : Fin G, ρ g = ∑ g : Fin G, grid.groupPlanck g T_r) :
    T_r = T ∧ ∀ g : Fin G, ρ g = grid.groupPlanck g T := by
  have hrel : ∀ g : Fin G,
      grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) * ρ g =
        grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T) * grid.groupPlanck g T_r := by
    intro g
    have hb := hbal g
    rw [planckMeanAbsorb_def, planckMeanAbsorb_def,
      div_mul_cancel₀ _ (groupPlanck_pos grid g hT).ne'] at hb
    have hTr_ne := (groupPlanck_pos grid g hTr).ne'
    calc grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) * ρ g
        = (grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanck ν T_r) /
            grid.groupPlanck g T_r * ρ g) * grid.groupPlanck g T_r := by
          field_simp [hTr_ne]
      _ = _ := by rw [hb]
  have hTeq : T_r = T := by
    rcases lt_trichotomy T_r T with hlt | heq | hgt
    · have hgt_g : ∀ g : Fin G, grid.groupPlanck g T_r < ρ g := fun g ↦ by
        have hA_lt := groupInt_sigma_planck_lt grid g hTr hlt (hσ_pos g)
          (hσ_int_Tr g) (hσ_int_T g)
        have hA_pos := groupInt_sigma_planck_pos grid g hTr (hσ_pos g) (hσ_int_Tr g)
        have hB_pos := groupPlanck_pos grid g hTr
        nlinarith [hrel g]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun g _ ↦ hgt_g g)
      linarith
    · exact heq
    · have hlt_g : ∀ g : Fin G, ρ g < grid.groupPlanck g T_r := fun g ↦ by
        have hA_lt := groupInt_sigma_planck_lt grid g hT hgt (hσ_pos g)
          (hσ_int_T g) (hσ_int_Tr g)
        have hA_pos := groupInt_sigma_planck_pos grid g hTr (hσ_pos g) (hσ_int_Tr g)
        have hB_pos := groupPlanck_pos grid g hTr
        nlinarith [hrel g]
      have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun g _ ↦ hlt_g g)
      linarith
  refine ⟨hTeq, fun g ↦ ?_⟩
  subst hTeq
  have hmean_pos : 0 < planckMeanAbsorb grid g σ_a T_r := by
    rw [planckMeanAbsorb_def]
    exact div_pos (groupInt_sigma_planck_pos grid g hTr (hσ_pos g) (hσ_int_Tr g))
      (groupPlanck_pos grid g hTr)
  exact mul_left_cancel₀ hmean_pos.ne' (hbal g)

/-! ### 2. Erratum 1: Sign error in eq. (3.2a) (`main.tex` L551) -/

/-- **Erratum 1 (`arXiv:2211.16695v1`, Section 3.1, eq. 3.2a, `main.tex` L551)**:
eq. (3.2a) prints `- L_s σ_s (ρ - I)` instead of `+ L_s σ_s (ρ - I)` as obtained by integrating
eq. (3.1) (`L546`). For `I(Ω, ν) = 1 + (1/2) Ω₀`, `σ_a = 0`, `σ_s = 1`, `L_s = 1` on `[1, 2]`,
the printed eq. (3.2a) RHS evaluates to `+1/2 ≠ -1/2` (the true eq. 3.1 RHS) at `Ω = e₀`, and
reverses the angular dissipation sign `(I - ρ) · rhs > 0` instead of `< 0`. -/
theorem erratum_eq3_2a_sign_error :
    ∃ (I : Sphere3 → ℝ → ℝ) (L_a L_s σ_a σ_s B : ℝ) (Ω₀ : Sphere3),
      0 < L_a ∧ 0 < L_s ∧ 0 ≤ σ_a ∧ 0 < σ_s ∧
      (let rhs31 : Sphere3 → ℝ := fun Ω ↦ ∫ ν in (1 : ℝ)..2,
          (L_a * σ_a * (B - I Ω ν) + L_s * σ_s * (angAvg (fun Ω' ↦ I Ω' ν) - I Ω ν))
        let rhs32a : Sphere3 → ℝ := fun Ω ↦ ∫ ν in (1 : ℝ)..2,
          (L_a * σ_a * (B - I Ω ν) - L_s * σ_s * (angAvg (fun Ω' ↦ I Ω' ν) - I Ω ν))
        rhs31 Ω₀ = -(1 / 2 : ℝ) ∧ rhs32a Ω₀ = (1 / 2 : ℝ) ∧ rhs32a Ω₀ ≠ rhs31 Ω₀ ∧
        angAvg (fun Ω ↦ (I Ω 1 - angAvg (fun Ω' ↦ I Ω' 1)) * rhs31 Ω) < 0 ∧
        0 < angAvg (fun Ω ↦ (I Ω 1 - angAvg (fun Ω' ↦ I Ω' 1)) * rhs32a Ω)) := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let Ω₀ : Sphere3 := ⟨e₀, by simp [e₀]⟩
  let I : Sphere3 → ℝ → ℝ := fun Ω _ ↦ 1 + (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ
  have hang : ∀ ν : ℝ, angAvg (fun Ω' ↦ I Ω' ν) = 1 := fun _ ↦ by
    have hcont : Continuous (fun Ω' : Sphere3 ↦ (1 / 2 : ℝ) * ⟪Ω'.1, e₀⟫_ℝ) :=
      continuous_const.mul (continuous_subtype_val.inner continuous_const)
    have hint2 : Integrable (fun Ω' : Sphere3 ↦ (1 / 2 : ℝ) * ⟪Ω'.1, e₀⟫_ℝ) (sphereMeasure 3) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [I]
    rw [angAvg_add (integrable_const (1 : ℝ)) hint2, angAvg_const, angAvg_const_mul,
      angAvg_inner, mul_zero, add_zero]
  have he₀_norm : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  refine ⟨I, 1, 1, 0, 1, 1, Ω₀, one_pos, one_pos, le_refl 0, one_pos, ?_⟩
  dsimp only
  have hrhs31 : ∀ Ω : Sphere3, ∫ ν in (1 : ℝ)..2,
      (1 * 0 * (1 - I Ω ν) + 1 * 1 * (angAvg (fun Ω' ↦ I Ω' ν) - I Ω ν)) =
      -(1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ := fun Ω ↦ by
    simp_rw [hang]; dsimp only [I]; norm_num
  have hrhs32a : ∀ Ω : Sphere3, ∫ ν in (1 : ℝ)..2,
      (1 * 0 * (1 - I Ω ν) - 1 * 1 * (angAvg (fun Ω' ↦ I Ω' ν) - I Ω ν)) =
      (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ := fun Ω ↦ by
    simp_rw [hang]; dsimp only [I]; norm_num
  simp_rw [hrhs31, hrhs32a, hang]
  have h1 : -(1 / 2 : ℝ) * ⟪Ω₀.1, e₀⟫_ℝ = -(1 / 2 : ℝ) := by
    rw [show Ω₀.1 = e₀ from rfl, he₀_norm]; norm_num
  have h2 : (1 / 2 : ℝ) * ⟪Ω₀.1, e₀⟫_ℝ = (1 / 2 : ℝ) := by
    rw [show Ω₀.1 = e₀ from rfl, he₀_norm]; norm_num
  have hdiss1 : angAvg (fun Ω ↦ (I Ω 1 - 1) * (-(1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ)) = -(1 / 12 : ℝ) := by
    have heq : (fun Ω : Sphere3 ↦ (I Ω 1 - 1) * (-(1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ)) =
        fun Ω ↦ -(1 / 4 : ℝ) * (⟪Ω.1, e₀⟫_ℝ * ⟪Ω.1, e₀⟫_ℝ) := funext fun Ω ↦ by
      simp only [I]; ring
    rw [heq, angAvg_const_mul, angAvg_inner_mul_inner, he₀_norm]; norm_num
  have hdiss2 : angAvg (fun Ω ↦ (I Ω 1 - 1) * ((1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ)) = (1 / 12 : ℝ) := by
    have heq : (fun Ω : Sphere3 ↦ (I Ω 1 - 1) * ((1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ)) =
        fun Ω ↦ (1 / 4 : ℝ) * (⟪Ω.1, e₀⟫_ℝ * ⟪Ω.1, e₀⟫_ℝ) := funext fun Ω ↦ by
      simp only [I]; ring
    rw [heq, angAvg_const_mul, angAvg_inner_mul_inner, he₀_norm]; norm_num
  refine ⟨h1, h2, by linarith, by linarith, by linarith⟩

/-! ### 3. Erratum 2: Non-uniqueness for general weights in eqs. (4.10)–(4.12) -/

private lemma intervalIntegrable_id_var (a b : ℝ) :
    IntervalIntegrable (fun ν : ℝ ↦ ν) volume a b :=
  continuous_id.intervalIntegrable a b

private lemma intervalIntegrable_const_mul_var (a b c : ℝ) :
    IntervalIntegrable (fun ν : ℝ ↦ c * ν) volume a b :=
  (continuous_const.mul continuous_id).intervalIntegrable a b

/-- **Erratum 2a (`arXiv:2211.16695v1`, eqs. 4.10 → 4.12, 5.4 → 5.6, 6.12 → 6.14)**:
for general positive normalized group weights `ω₁, ω₂`, the leading-order balance
`σ^1_{a,g} ρ_g = σ^2_{a,g} B_g` together with `∑_g ρ_g = ∑_g B_g` does **not** imply
`ρ_g = B_g`. -/
theorem erratum_eq4_10_general_weights_counterexample :
    ∃ (grid : FreqGrid 2) (σ_a ω₁ ω₂ : ℝ → ℝ) (B ρ : Fin 2 → ℝ),
      (∀ ν, 0 < σ_a ν) ∧ (∀ ν, 0 < ω₁ ν) ∧ (∀ ν, 0 < ω₂ ν) ∧
      (∀ g, (grid.width g)⁻¹ * grid.groupInt g ω₁ = 1) ∧
      (∀ g, (grid.width g)⁻¹ * grid.groupInt g ω₂ = 1) ∧
      (∀ g, 0 < B g ∧ 0 < ρ g) ∧
      (∀ g, weightedAbsorb grid g ω₁ σ_a * ρ g = weightedAbsorb grid g ω₂ σ_a * B g) ∧
      (∑ g, ρ g = ∑ g, B g) ∧
      ρ 0 ≠ B 0 ∧ ρ 1 ≠ B 1 := by
  let grid : FreqGrid 2 :=
    { bounds := ![1, 2, 3]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i <;> norm_num) }
  let σ_a : ℝ → ℝ := fun ν ↦ if 1 ≤ ν then ν else 1
  let ω₁ : ℝ → ℝ := fun _ ↦ 1
  let ω₂ : ℝ → ℝ := fun ν ↦ if ν ≤ 2 then 5 / 2 - ν else if ν ≤ 3 then ν - 3 / 2 else 1
  let B : Fin 2 → ℝ := ![9, 15]
  let ρ : Fin 2 → ℝ := ![17 / 2, 31 / 2]
  have hw0 : grid.width 0 = 1 := by
    simp [grid, FreqGrid.width_def, FreqGrid.hi_def, FreqGrid.lo_def]; norm_num
  have hw1 : grid.width 1 = 1 := by
    simp [grid, FreqGrid.width_def, FreqGrid.hi_def, FreqGrid.lo_def]; norm_num
  have hσ_pos : ∀ ν, 0 < σ_a ν := fun ν ↦ by dsimp [σ_a]; split_ifs with h <;> linarith
  have hω2_pos : ∀ ν, 0 < ω₂ ν := fun ν ↦ by dsimp [ω₂]; split_ifs with h1 h2 <;> linarith
  have hω2_int0 : grid.groupInt 0 ω₂ = 1 := by
    have hlo : grid.lo 0 = 1 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 0 = 2 := by simp [grid, FreqGrid.hi_def]
    rw [FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn ω₂ (fun ν ↦ 5 / 2 - ν) (uIcc 1 2) := fun ν hν ↦ by
      rw [uIcc_of_le (by norm_num)] at hν
      simp [ω₂, hν.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
      (intervalIntegrable_const (μ := volume) (a := 1) (b := 2) (c := (5 / 2 : ℝ)))
      (intervalIntegrable_id_var 1 2),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hω2_int1 : grid.groupInt 1 ω₂ = 1 := by
    have hlo : grid.lo 1 = 2 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 1 = 3 := by simp [grid, FreqGrid.hi_def]
    rw [FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn ω₂ (fun ν ↦ ν - 3 / 2) (uIcc 2 3) := fun ν hν ↦ by
      rw [uIcc_of_le (by norm_num)] at hν
      dsimp [ω₂]
      split_ifs with h1 h2
      · have : ν = 2 := le_antisymm h1 hν.1
        subst this; norm_num
      · rfl
      · exact absurd hν.2 h2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
      (intervalIntegrable_id_var 2 3)
      (intervalIntegrable_const (μ := volume) (a := 2) (b := 3) (c := (3 / 2 : ℝ))),
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hσ1_0 : weightedAbsorb grid 0 ω₁ σ_a = 3 / 2 := by
    have hlo : grid.lo 0 = 1 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 0 = 2 := by simp [grid, FreqGrid.hi_def]
    rw [weightedAbsorb_def, hw0, FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn (fun ν ↦ ω₁ ν * σ_a ν) (fun ν ↦ ν) (uIcc 1 2) := fun ν hν ↦ by
      rw [uIcc_of_le (by norm_num)] at hν; simp [ω₁, σ_a, hν.1]
    rw [intervalIntegral.integral_congr heq, integral_id]; norm_num
  have hσ1_1 : weightedAbsorb grid 1 ω₁ σ_a = 5 / 2 := by
    have hlo : grid.lo 1 = 2 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 1 = 3 := by simp [grid, FreqGrid.hi_def]
    rw [weightedAbsorb_def, hw1, FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn (fun ν ↦ ω₁ ν * σ_a ν) (fun ν ↦ ν) (uIcc 2 3) := fun ν hν ↦ by
      rw [uIcc_of_le (by norm_num)] at hν
      have h1le : 1 ≤ ν := by linarith [hν.1]
      simp [ω₁, σ_a, h1le]
    rw [intervalIntegral.integral_congr heq, integral_id]; norm_num
  have hσ2_0 : weightedAbsorb grid 0 ω₂ σ_a = 17 / 12 := by
    have hlo : grid.lo 0 = 1 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 0 = 2 := by simp [grid, FreqGrid.hi_def]
    rw [weightedAbsorb_def, hw0, FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn (fun ν ↦ ω₂ ν * σ_a ν) (fun ν ↦ (5 / 2) * ν - ν ^ 2) (uIcc 1 2) :=
      fun ν hν ↦ by
        rw [uIcc_of_le (by norm_num)] at hν
        have hσ_eq : σ_a ν = ν := by dsimp [σ_a]; split_ifs <;> linarith [hν.1]
        dsimp only; rw [hσ_eq]; dsimp [ω₂]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hν.2 h)]
        ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
      (intervalIntegrable_const_mul_var 1 2 (5 / 2))
      ((continuous_pow 2).intervalIntegrable 1 2),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  have hσ2_1 : weightedAbsorb grid 1 ω₂ σ_a = 31 / 12 := by
    have hlo : grid.lo 1 = 2 := by simp [grid, FreqGrid.lo_def]
    have hhi : grid.hi 1 = 3 := by simp [grid, FreqGrid.hi_def]
    rw [weightedAbsorb_def, hw1, FreqGrid.groupInt_def, hlo, hhi]
    have heq : EqOn (fun ν ↦ ω₂ ν * σ_a ν) (fun ν ↦ ν ^ 2 - (3 / 2) * ν) (uIcc 2 3) :=
      fun ν hν ↦ by
        rw [uIcc_of_le (by norm_num)] at hν
        have hσ_eq : σ_a ν = ν := by dsimp [σ_a]; split_ifs <;> linarith [hν.1]
        dsimp only; rw [hσ_eq]; dsimp [ω₂]
        split_ifs with h1 h2
        · have : ν = 2 := le_antisymm h1 hν.1
          subst this; norm_num
        · ring
        · exact absurd hν.2 h2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
      ((continuous_pow 2).intervalIntegrable 2 3)
      (intervalIntegrable_const_mul_var 2 3 (3 / 2)),
      integral_pow, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  refine ⟨grid, σ_a, ω₁, ω₂, B, ρ, hσ_pos, fun _ ↦ one_pos, hω2_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; fin_cases g <;> dsimp
    · simp [ω₁, hw0]
    · simp [ω₁, hw1]
  · intro g; fin_cases g <;> dsimp
    · rw [hw0, hω2_int0]; norm_num
    · rw [hw1, hω2_int1]; norm_num
  · intro g; fin_cases g <;> norm_num [B, ρ]
  · intro g; fin_cases g <;> dsimp
    · rw [hσ1_0, hσ2_0]; norm_num [B, ρ]
    · rw [hσ1_1, hσ2_1]; norm_num [B, ρ]
  · simp [Fin.sum_univ_two, B, ρ]; norm_num
  · refine ⟨by norm_num [B, ρ], by norm_num [B, ρ]⟩

/-- **Erratum 2b (`arXiv:2211.16695v1`, eq. 4.11 → 4.12, `main.tex` L1091–1096)**:
the scalar summed identity `∑_g ∫_{I_g} σ_a(ν) ρ_g dν = ∑_g ∫_{I_g} σ_a(ν) B_g dν` (even together
with `∑_g ρ_g = ∑_g B_g`) does **not** imply componentwise equality `ρ_g = B_g` when `G ≥ 2`. -/
theorem erratum_eq4_11_to_eq4_12_counterexample :
    ∃ (grid : FreqGrid 3) (σ_a : ℝ → ℝ) (B ρ : Fin 3 → ℝ),
      (∀ ν, 0 < σ_a ν) ∧ (∀ g, 0 < B g ∧ 0 < ρ g) ∧
      (∑ g : Fin 3, grid.groupInt g (fun ν ↦ σ_a ν * ρ g) =
        ∑ g : Fin 3, grid.groupInt g (fun ν ↦ σ_a ν * B g)) ∧
      (∑ g : Fin 3, ρ g = ∑ g : Fin 3, B g) ∧
      ρ 0 ≠ B 0 ∧ ρ 1 ≠ B 1 ∧ ρ 2 ≠ B 2 := by
  let grid : FreqGrid 3 :=
    { bounds := ![1, 2, 3, 4]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i <;> norm_num) }
  let σ_a : ℝ → ℝ := fun ν ↦ if 1 ≤ ν then ν else 1
  let B : Fin 3 → ℝ := ![10, 10, 10]
  let ρ : Fin 3 → ℝ := ![11, 8, 11]
  have hint : ∀ (a b : ℝ), 1 ≤ a → a ≤ b → ∀ c : ℝ,
      (∫ ν in a..b, σ_a ν * c) = ((a + b) / 2 * (b - a)) * c := fun a b ha hab c ↦ by
    have heq : EqOn (fun ν ↦ σ_a ν * c) (fun ν ↦ ν * c) (uIcc a b) := fun ν hν ↦ by
      rw [uIcc_of_le hab] at hν
      simp [σ_a, ha.trans hν.1]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_mul_const, integral_id]
    ring
  have hb0 : grid.lo 0 = 1 ∧ grid.hi 0 = 2 := by
    simp [grid, FreqGrid.lo_def, FreqGrid.hi_def]
  have hb1 : grid.lo 1 = 2 ∧ grid.hi 1 = 3 := by
    simp [grid, FreqGrid.lo_def, FreqGrid.hi_def]
  have hb2 : grid.lo 2 = 3 ∧ grid.hi 2 = 4 := by
    simp [grid, FreqGrid.lo_def, FreqGrid.hi_def]
  have hσ_int : ∀ (g : Fin 3) (c : ℝ), grid.groupInt g (fun ν ↦ σ_a ν * c) =
      ((g : ℝ) + 3 / 2) * c := fun g c ↦ by
    fin_cases g <;> dsimp
    · rw [FreqGrid.groupInt_def, hb0.1, hb0.2, hint _ _ (by norm_num) (by norm_num)]; norm_num
    · rw [FreqGrid.groupInt_def, hb1.1, hb1.2, hint _ _ (by norm_num) (by norm_num)]; norm_num
    · rw [FreqGrid.groupInt_def, hb2.1, hb2.2, hint _ _ (by norm_num) (by norm_num)]; norm_num
  refine ⟨grid, σ_a, B, ρ, fun ν ↦ by dsimp [σ_a]; split_ifs <;> linarith,
    fun g ↦ by fin_cases g <;> norm_num [B, ρ], ?_, ?_, ?_⟩
  · simp_rw [Fin.sum_univ_three, hσ_int]
    norm_num [B, ρ]
  · simp [Fin.sum_univ_three, B, ρ]; norm_num
  · norm_num [B, ρ]

/-! ### 4. Erratum 3: Missing minus sign in eq. (5.7) (`main.tex` L1289) -/

/-- **Repaired eq. (5.7) (`arXiv:2211.16695v1`, Section 5.1)**:
from the semi-discrete macroscopic equations (5.2a) and (5.2c) (`main.tex` L1258, L1261) with
`C = 1/ε`, `P_0 = 1`, `L_a = 1/ε`, summing over `g` and applying
`angAvg_directional_grad_inner_eq_div` gives
`4π (∑ ρ^{n+1} - ∑ ρ^n) / Δt + C_v (T^{n+1} - T^n) / Δt = -(4π / (3ε)) ∑ ∇ · R^{n+1}`. -/
theorem erratum_eq5_7_sign_theorem {G : ℕ} {ε C_v Δt : ℝ} (hε : ε ≠ 0)
    {σ_a1 σ_a2 B_next ρ_prev ρ_next : Fin G → ℝ} {R_next : Fin G → Space3 → Space3}
    {T_prev T_next : ℝ} {x₀ : Space3}
    (hR : ∀ g, DifferentiableAt ℝ (R_next g) x₀)
    (h1 : ∀ g : Fin G, ε * (ρ_next g - ρ_prev g) / Δt +
        angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R_next g y⟫_ℝ) x₀⟫_ℝ) =
      (1 / ε) * (σ_a2 g * B_next g - σ_a1 g * ρ_next g))
    (h3 : C_v * ε * (T_next - T_prev) / Δt =
      ∑ g : Fin G, 4 * Real.pi * (1 / ε) * (σ_a1 g * ρ_next g - σ_a2 g * B_next g)) :
    4 * Real.pi * (∑ g : Fin G, ρ_next g - ∑ g : Fin G, ρ_prev g) / Δt +
        C_v * (T_next - T_prev) / Δt =
      -(4 * Real.pi / (3 * ε)) * ∑ g : Fin G, pointwiseDiv (R_next g) x₀ := by
  have h1' : ∀ g : Fin G, (4 * Real.pi / ε) *
      (ε * (ρ_next g - ρ_prev g) / Δt + (1 / 3 : ℝ) * pointwiseDiv (R_next g) x₀) =
      (4 * Real.pi / ε) * ((1 / ε) * (σ_a2 g * B_next g - σ_a1 g * ρ_next g)) := fun g ↦ by
    have hg := h1 g
    rw [angAvg_directional_grad_inner_eq_div (hR g)] at hg
    rw [hg]
  have hT_div : C_v * (T_next - T_prev) / Δt =
      ∑ g : Fin G, (4 * Real.pi / ε) * ((1 / ε) * (σ_a1 g * ρ_next g - σ_a2 g * B_next g)) := by
    calc C_v * (T_next - T_prev) / Δt
        = (1 / ε) * (C_v * ε * (T_next - T_prev) / Δt) := by field_simp [hε]
      _ = (1 / ε) * ∑ g : Fin G, 4 * Real.pi * (1 / ε) *
            (σ_a1 g * ρ_next g - σ_a2 g * B_next g) := by rw [h3]
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ by ring
  have hsum : ∑ g : Fin G, (4 * Real.pi / ε) *
        (ε * (ρ_next g - ρ_prev g) / Δt + (1 / 3 : ℝ) * pointwiseDiv (R_next g) x₀) +
      C_v * (T_next - T_prev) / Δt = 0 := by
    rw [Finset.sum_congr rfl (fun g _ ↦ h1' g), hT_div, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun g _ ↦ by ring
  have hsplit : ∑ g : Fin G, (4 * Real.pi / ε) *
        (ε * (ρ_next g - ρ_prev g) / Δt + (1 / 3 : ℝ) * pointwiseDiv (R_next g) x₀) =
      4 * Real.pi * (∑ g : Fin G, ρ_next g - ∑ g : Fin G, ρ_prev g) / Δt +
        (4 * Real.pi / (3 * ε)) * ∑ g : Fin G, pointwiseDiv (R_next g) x₀ := by
    simp_rw [show ∀ g : Fin G, (4 * Real.pi / ε) *
        (ε * (ρ_next g - ρ_prev g) / Δt + (1 / 3 : ℝ) * pointwiseDiv (R_next g) x₀) =
      (4 * Real.pi / Δt) * (ρ_next g - ρ_prev g) +
        (4 * Real.pi / (3 * ε)) * pointwiseDiv (R_next g) x₀ from
      fun _ ↦ by field_simp [hε], Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  linarith

private lemma pointwiseDiv_id_space3 (x : Space3) : pointwiseDiv (id : Space3 → Space3) x = 3 := by
  rw [pointwiseDiv_eq_sum differentiableAt_id]
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun w : Space3 ↦ w.ofLp i) x (EuclideanSpace.single i 1) = 1 := fun i ↦ by
    have hproj : HasFDerivAt (fun w : Space3 ↦ w.ofLp i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [hproj.fderiv]; simp
  simp [hterm]

/-- **Erratum 3 (`arXiv:2211.16695v1`, Section 5.1, eq. 5.7, `main.tex` L1289)**:
eq. (5.7) omits the minus sign on the right-hand side. On an explicit `G = 1` solution with
`R_next(x) = x` (`∇ · R_next = 3`), `LHS = -4π ≠ +4π` (printed eq. 5.7 RHS). -/
theorem erratum_eq5_7_counterexample :
    ∃ (ε C_v Δt : ℝ) (σ_a1 σ_a2 B_next ρ_prev ρ_next : Fin 1 → ℝ)
      (R_next : Fin 1 → Space3 → Space3) (T_prev T_next : ℝ) (x₀ : Space3),
      0 < ε ∧ 0 < C_v ∧ 0 < Δt ∧
      (∀ g, DifferentiableAt ℝ (R_next g) x₀) ∧
      (∀ g : Fin 1, ε * (ρ_next g - ρ_prev g) / Δt +
          angAvg (fun Ω ↦ ⟪Ω.1, gradient (fun y ↦ ⟪Ω.1, R_next g y⟫_ℝ) x₀⟫_ℝ) =
        (1 / ε) * (σ_a2 g * B_next g - σ_a1 g * ρ_next g)) ∧
      (C_v * ε * (T_next - T_prev) / Δt =
        ∑ g : Fin 1, 4 * Real.pi * (1 / ε) * (σ_a1 g * ρ_next g - σ_a2 g * B_next g)) ∧
      (4 * Real.pi * (∑ g : Fin 1, ρ_next g - ∑ g : Fin 1, ρ_prev g) / Δt +
          C_v * (T_next - T_prev) / Δt =
        -(4 * Real.pi / (3 * ε)) * ∑ g : Fin 1, pointwiseDiv (R_next g) x₀) ∧
      (4 * Real.pi * (∑ g : Fin 1, ρ_next g - ∑ g : Fin 1, ρ_prev g) / Δt +
          C_v * (T_next - T_prev) / Δt ≠
        (4 * Real.pi / (3 * ε)) * ∑ g : Fin 1, pointwiseDiv (R_next g) x₀) := by
  refine ⟨1, 4 * Real.pi, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4, fun _ ↦ 2,
    fun _ ↦ id, 1, 2, 0, one_pos, by positivity, one_pos, fun _ ↦ differentiableAt_id,
    ?_, ?_, ?_, ?_⟩
  · intro g
    rw [angAvg_directional_grad_inner_eq_div differentiableAt_id, pointwiseDiv_id_space3]
    norm_num
  · simp
  · dsimp only
    rw [Finset.sum_const, Finset.card_fin, pointwiseDiv_id_space3]
    simp; ring
  · dsimp only
    rw [Finset.sum_const, Finset.card_fin, pointwiseDiv_id_space3]
    intro h
    simp only [one_smul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_const, Finset.card_singleton, div_one, mul_one, isUnit_iff_ne_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, IsUnit.div_mul_cancel] at h
    have hpi : Real.pi = 0 := by linarith
    exact Real.pi_ne_zero hpi

/-! ### 5. Erratum 4: Missing factor `1/2` in eq. (6.5) (`main.tex` L1387) -/

/-- **Repaired eq. (6.5) (`arXiv:2211.16695v1`, Section 6.1)**:
with `E_{Q_g}(Ω) = (1/2)(Q_g(Ω) + Q_g(-Ω))`, the even parity of `I_g` satisfies
`E_g(Ω) = ρ_g + E_{Q_g}(Ω)`. -/
theorem evenPart_eq_slabRho_add_evenPart_slabQ (I_g : ℝ → ℝ) (Ω : ℝ) :
    let ρ_g := slabAvg I_g
    let R_g := 3 * slabAvg (fun η ↦ η * I_g η)
    let Q_g := fun μ ↦ I_g μ - ρ_g - μ * R_g
    evenPart I_g Ω = ρ_g + evenPart Q_g Ω := by
  dsimp only; rw [evenPart_def, evenPart_def]; ring

/-- **Erratum 4 (`arXiv:2211.16695v1`, Section 6.1, eq. 6.5, `main.tex` L1387)**:
eq. (6.5) omits the factor `1/2` in `E_{Q_g}(Ω) = Q_g(Ω) + Q_g(-Ω)`. For `I_g(Ω) = 3 Ω^2 - 1`
(which has `ρ_g = 0`, `R_g = 0`, `Q_g = I_g`), `E_g(1) = 2 ≠ 4 = ρ_g + Q_g(1) + Q_g(-1)`. -/
theorem erratum_eq6_5_missing_half :
    ∃ (I_g : ℝ → ℝ) (Ω : ℝ),
      let ρ_g := slabAvg I_g
      let R_g := 3 * slabAvg (fun η ↦ η * I_g η)
      let Q_g := fun μ ↦ I_g μ - ρ_g - μ * R_g
      ρ_g = 0 ∧ R_g = 0 ∧ evenPart I_g Ω = 2 ∧
      ρ_g + evenPart Q_g Ω = evenPart I_g Ω ∧
      ρ_g + (Q_g Ω + Q_g (-Ω)) ≠ evenPart I_g Ω := by
  let I_g : ℝ → ℝ := fun Ω ↦ 3 * Ω ^ 2 - 1
  refine ⟨I_g, 1, ?_⟩
  dsimp only
  have hrho : slabAvg I_g = 0 := by
    rw [slabAvg_def]
    have hsq : IntervalIntegrable (fun Ω : ℝ ↦ (3 : ℝ) * Ω ^ 2) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 1 :=
      intervalIntegrable_const
    change (1 / 2 : ℝ) * ∫ Ω in (-1 : ℝ)..1, ((3 : ℝ) * Ω ^ 2 - 1) = 0
    rw [intervalIntegral.integral_sub hsq h1,
      intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    norm_num
  have hR : 3 * slabAvg (fun η ↦ η * I_g η) = 0 := by
    rw [slabAvg_def]
    change 3 * ((1 / 2 : ℝ) * ∫ η in (-1 : ℝ)..1, η * (3 * η ^ 2 - 1)) = 0
    have heq : (fun η : ℝ ↦ η * (3 * η ^ 2 - 1)) = fun η ↦ (3 : ℝ) * η ^ 3 - η :=
      funext fun _ ↦ by ring
    have hcu : IntervalIntegrable (fun η : ℝ ↦ (3 : ℝ) * η ^ 3) volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable (-1) 1
    rw [heq, intervalIntegral.integral_sub hcu (intervalIntegrable_id_var (-1) 1),
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  have hev : evenPart I_g 1 = 2 := by rw [evenPart_def]; norm_num [I_g]
  have hrep : slabAvg I_g + evenPart (fun μ ↦ I_g μ - slabAvg I_g -
      μ * (3 * slabAvg (fun η ↦ η * I_g η))) 1 = evenPart I_g 1 :=
    (evenPart_eq_slabRho_add_evenPart_slabQ I_g 1).symm
  refine ⟨hrho, hR, hev, hrep, ?_⟩
  rw [hrho, hR, hev]; norm_num [I_g]

/-! ### 6. Erratum 5: Sign error in eq. (3.25a) (`main.tex` L765) -/

/-- **Printed vs. repaired eq. (3.25a) energy balance (`arXiv:2211.16695v1`, Section 3.3,
`main.tex` L765)**: any solution of the printed eq. (3.25a) sign
`∂_t ρ_g + ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g) = σ^e_{a,g} B_g - σ^a_{a,g} ρ_g` and eq. (3.25b)
satisfies `4π ∑ ∂_t ρ_g + C_v ∂_t T = -4π ∑ ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)`, reversing the
diffusion flux sign relative to the repaired `- ∇ · (...)` system (`SolvesPlanckFDDL`). -/
theorem erratum_eq3_25a_printed_energy_sign {G : ℕ} {C_v : ℝ}
    {σ_a_e σ_a_a σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {ρ_g : Fin G → ℝ → Space3 → ℝ} {T_r T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hprinted : ∀ g : Fin G,
      deriv (fun s ↦ ρ_g g s x) t +
        pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g g y (T_r t y))) •
          gradient (fun z ↦ ρ_g g t z) y) x =
      σ_a_e g x (T t x) * B_g g (T t x) - σ_a_a g x (T_r t x) * ρ_g g t x)
    (hT : C_v * deriv (fun s ↦ T s x) t =
      4 * Real.pi * ∑ g : Fin G,
        (σ_a_a g x (T_r t x) * ρ_g g t x - σ_a_e g x (T t x) * B_g g (T t x))) :
    4 * Real.pi * ∑ g : Fin G, deriv (fun s ↦ ρ_g g s x) t + C_v * deriv (fun s ↦ T s x) t =
      -(4 * Real.pi * ∑ g : Fin G, pointwiseDiv (fun y ↦
        (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x) := by
  have hsum : ∑ g : Fin G, (deriv (fun s ↦ ρ_g g s x) t + pointwiseDiv (fun y ↦
      (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x) =
      ∑ g : Fin G, (σ_a_e g x (T t x) * B_g g (T t x) -
        σ_a_a g x (T_r t x) * ρ_g g t x) :=
    Finset.sum_congr rfl fun g _ ↦ hprinted g
  rw [Finset.sum_add_distrib] at hsum
  have hneg : ∑ g : Fin G, (σ_a_a g x (T_r t x) * ρ_g g t x -
      σ_a_e g x (T t x) * B_g g (T t x)) =
      -(∑ g : Fin G, (σ_a_e g x (T t x) * B_g g (T t x) -
        σ_a_a g x (T_r t x) * ρ_g g t x)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hT, hneg, ← hsum]; ring

/-- **Erratum 5 (`arXiv:2211.16695v1`, Section 3.3, eq. 3.25a, `main.tex` L765)**:
eq. (3.25a) prints `+ ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)` on the left-hand side instead of
`- ∇ · ((1 / (3 σ_{s,g})) ∇ ρ_g)` (compare eq. 3.23 at `main.tex` L719). On an explicit
non-degenerate `FreqGrid 1` Planck-group witness with `0 < C_v`, strictly positive opacities and
temperatures, `∂_t T ≠ 0`, `∂_t ρ₀ ≠ 0`, and strictly positive divergence
`0 < ∇ · ((1 / (3 σ_{s,0})) ∇ ρ₀)`, the repaired `- ∇ · (...)` system (`SolvesPlanckFDDL`) and
its `+4π ∑ ∇ · (...)` energy conservation law hold, whereas the printed `+ ∇ · (...)` equation
and reversed `-4π ∑ ∇ · (...)` energy sign fail. -/
theorem erratum_eq3_25a_sign_error :
    ∃ (grid : FreqGrid 1) (C_v : ℝ) (σ_a_e σ_a_a σ_s_g : Fin 1 → Space3 → ℝ → ℝ)
      (B_g : Fin 1 → ℝ → ℝ) (ρ_g : Fin 1 → ℝ → Space3 → ℝ) (T_r T : ℝ → Space3 → ℝ)
      (t : ℝ) (x : Space3),
      (∀ g τ, B_g g τ = grid.groupPlanck g τ) ∧
      0 < C_v ∧
      (∀ g y τ, 0 < σ_a_e g y τ ∧ 0 < σ_a_a g y τ ∧ 0 < σ_s_g g y τ) ∧
      0 < T_r t x ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧ deriv (fun s ↦ ρ_g 0 s x) t ≠ 0 ∧
      0 < pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g 0 y (T_r t y))) •
        gradient (fun z ↦ ρ_g 0 t z) y) x ∧
      (∀ g : Fin 1,
        deriv (fun s ↦ ρ_g g s x) t -
          pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g g y (T_r t y))) •
            gradient (fun z ↦ ρ_g g t z) y) x =
        σ_a_e g x (T t x) * B_g g (T t x) - σ_a_a g x (T_r t x) * ρ_g g t x) ∧
      (C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin 1,
          (σ_a_a g x (T_r t x) * ρ_g g t x - σ_a_e g x (T t x) * B_g g (T t x))) ∧
      (4 * Real.pi * ∑ g : Fin 1, deriv (fun s ↦ ρ_g g s x) t + C_v * deriv (fun s ↦ T s x) t =
        4 * Real.pi * ∑ g : Fin 1, pointwiseDiv (fun y ↦
          (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x) ∧
      (deriv (fun s ↦ ρ_g 0 s x) t +
          pointwiseDiv (fun y ↦ (1 / (3 * σ_s_g 0 y (T_r t y))) •
            gradient (fun z ↦ ρ_g 0 t z) y) x ≠
        σ_a_e 0 x (T t x) * B_g 0 (T t x) - σ_a_a 0 x (T_r t x) * ρ_g 0 t x) ∧
      (4 * Real.pi * ∑ g : Fin 1, deriv (fun s ↦ ρ_g g s x) t + C_v * deriv (fun s ↦ T s x) t ≠
        -(4 * Real.pi * ∑ g : Fin 1, pointwiseDiv (fun y ↦
          (1 / (3 * σ_s_g g y (T_r t y))) • gradient (fun z ↦ ρ_g g t z) y) x)) := by
  let grid : FreqGrid 1 :=
    { bounds := ![1, 2]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i; norm_num) }
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let B_g : Fin 1 → ℝ → ℝ := fun g τ ↦ grid.groupPlanck g τ
  let b : ℝ := B_g 0 1
  let C_v : ℝ := 8 * Real.pi * b
  let ρ_g : Fin 1 → ℝ → Space3 → ℝ :=
    fun _ t z ↦ b * (3 - t + (3 / 2 : ℝ) * (z.ofLp 0) ^ 2)
  let T : ℝ → Space3 → ℝ := fun t _ ↦ 1 + t
  have hb_pos : 0 < b := groupPlanck_pos grid 0 one_pos
  have hCv_pos : 0 < C_v := by dsimp [C_v]; positivity
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  have hdtρ : deriv (fun s : ℝ ↦ ρ_g 0 s 0) 0 = -b := by
    have heq : (fun s : ℝ ↦ ρ_g 0 s 0) = fun s ↦ b * (3 - s) := funext fun s ↦ by
      simp [ρ_g]
    have hd : HasDerivAt (fun s : ℝ ↦ b * (3 - s)) (b * (-1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 3).const_mul b)
    rw [heq, hd.deriv]; ring
  have hgrad : ∀ y : Space3,
      gradient (fun z : Space3 ↦ ρ_g 0 0 z) y = (3 * b * y.ofLp 0) • e₀ := fun y ↦ by
    have heq : (fun z : Space3 ↦ ρ_g 0 0 z) =
        fun z ↦ b * (3 + (3 / 2 : ℝ) * ⟪z, e₀⟫_ℝ ^ 2) := funext fun z ↦ by
      simp [ρ_g, e₀, EuclideanSpace.inner_single_right]
    rw [heq]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have h0 : HasFDerivAt (fun z : Space3 ↦ ⟪z, e₀⟫_ℝ) (innerSL ℝ e₀) y :=
      (innerSL ℝ e₀).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [innerSL_apply_apply, real_inner_comm])
    have hpow := (hasDerivAt_pow 2 ⟪y, e₀⟫_ℝ).comp_hasFDerivAt y h0
    have hderiv := ((hpow.const_mul (3 / 2 : ℝ)).const_add (3 : ℝ)).const_mul b
    have hfderiv : InnerProductSpace.toDual ℝ Space3 ((3 * b * y.ofLp 0) • e₀) =
        b • ((3 / 2 : ℝ) • ((↑(2 : ℕ) * ⟪y, e₀⟫_ℝ ^ (2 - 1)) • innerSL ℝ e₀)) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
        e₀, EuclideanSpace.inner_single_right]
      ring
    rw [hfderiv]
    exact hderiv
  have hdiv : pointwiseDiv (fun y : Space3 ↦
      (1 / (3 * (1 : ℝ))) • gradient (fun z ↦ ρ_g 0 0 z) y) 0 = b := by
    have hfun : (fun y : Space3 ↦ (1 / (3 * (1 : ℝ))) • gradient (fun z ↦ ρ_g 0 0 z) y) =
        fun y ↦ (b * y.ofLp 0) • e₀ := funext fun y ↦ by
      rw [hgrad y, smul_smul]; congr 1; ring
    have hdiff : DifferentiableAt ℝ (fun y : Space3 ↦ (b * y.ofLp 0) • e₀) 0 :=
      ((differentiableAt_const b).mul
        (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt).smul (differentiableAt_const e₀)
    rw [hfun, pointwiseDiv_eq_sum hdiff, Fin.sum_univ_three]
    have hc0 : fderiv ℝ (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 0) 0
        (EuclideanSpace.single 0 1) = b := by
      have hf : HasFDerivAt (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 0)
          (b • EuclideanSpace.proj (𝕜 := ℝ) 0) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul b).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w ↦ by simp [e₀])
      rw [hf.fderiv]
      simp [EuclideanSpace.proj]
    have hc1 : fderiv ℝ (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 1) 0
        (EuclideanSpace.single 1 1) = 0 := by
      have hz : (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 1) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [e₀]
      rw [hz]; simp
    have hc2 : fderiv ℝ (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 2) 0
        (EuclideanSpace.single 2 1) = 0 := by
      have hz : (fun w : Space3 ↦ ((b * w.ofLp 0) • e₀).ofLp 2) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp [e₀]
      rw [hz]; simp
    rw [hc0, hc1, hc2]; ring
  refine ⟨grid, C_v, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, B_g, ρ_g, T, T, 0, 0,
    fun _ _ ↦ rfl, hCv_pos, fun _ _ _ ↦ ⟨one_pos, one_pos, one_pos⟩,
    by norm_num [T], by norm_num [T], by rw [hdtT]; exact one_ne_zero,
    by rw [hdtρ]; exact neg_ne_zero.mpr hb_pos.ne', by dsimp only; rw [hdiv]; exact hb_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [Fin.eq_zero g, hdtρ, hdiv]
    simp only [T, add_zero, one_mul, ρ_g, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, b]
    ring
  · rw [hdtT]
    simp only [C_v, mul_one, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, T, add_zero, one_mul, ρ_g, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, b]
    ring
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hdtρ, hdtT, hdiv]
    simp only [C_v, b]; ring
  · rw [hdtρ, hdiv]
    simp only [T, add_zero, one_mul, ρ_g, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, b]
    intro h
    have : B_g 0 1 = 0 := by linarith
    exact hb_pos.ne' this
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hdtρ, hdtT, hdiv]
    simp only [C_v, b]
    intro h
    have hpi : 4 * Real.pi * B_g 0 1 = 0 := by linarith
    have hpos : 0 < 4 * Real.pi * B_g 0 1 := by positivity
    exact hpos.ne' hpi

/-! ### 7. Non-vacuity witnesses for all seven PDE systems in `Defs.lean` -/

private lemma deriv_sub_add_mul (a c : ℝ) :
    deriv (fun s : ℝ ↦ (a - s) * c) 0 = -c := by
  have h : HasDerivAt (fun s : ℝ ↦ (a - s) * c) (-1 * c) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_sub a).mul_const c)
  rw [h.deriv]; ring

private lemma gradient_linear_coord_mul (c b : ℝ) (x : Space3) :
    gradient (fun y : Space3 ↦ (c + y.ofLp 0) * b) x = b • EuclideanSpace.single 0 1 := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  have heq : (fun y : Space3 ↦ (c + y.ofLp 0) * b) =
      fun y ↦ (c + ⟪y, e₀⟫_ℝ) * b :=
    funext fun y ↦ by simp [e₀, EuclideanSpace.inner_single_right]
  rw [heq]
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  have h0 : HasFDerivAt (fun y : Space3 ↦ ⟪y, e₀⟫_ℝ) (innerSL ℝ e₀) x :=
    (innerSL ℝ e₀).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have hlin : HasFDerivAt (fun y : Space3 ↦ (c + ⟪y, e₀⟫_ℝ) * b) (b • innerSL ℝ e₀) x :=
    (h0.const_add c).mul_const b
  have hfderiv : InnerProductSpace.toDual ℝ Space3 (b • e₀) = b • innerSL ℝ e₀ := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_comm]
  rw [show (b • EuclideanSpace.single 0 (1 : ℝ) : Space3) = b • e₀ from rfl, hfderiv]
  exact hlin

private lemma angAvg_two_sub_half_inner (c : ℝ) :
    angAvg (fun Ω : Sphere3 ↦ (2 + (0 : Space3).ofLp 0 -
      (1 / 2 : ℝ) * ⟪Ω.1, EuclideanSpace.single 0 1⟫_ℝ) * c) = 2 * c := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  have hcont : Continuous (fun Ω : Sphere3 ↦ (-(1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ) :=
    continuous_const.mul (continuous_subtype_val.inner continuous_const)
  have hint : Integrable (fun Ω : Sphere3 ↦ (-(1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ)
      (sphereMeasure 3) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (fun Ω : Sphere3 ↦ (2 + (0 : Space3).ofLp 0 -
        (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * c) =
      fun Ω ↦ 2 * c + (-(1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ := funext fun Ω ↦ by
    simp only [PiLp.zero_apply]; ring
  rw [heq, angAvg_add (integrable_const (2 * c)) hint, angAvg_const, angAvg_const_mul,
    angAvg_inner, mul_zero, add_zero]

private lemma integral_sphere_sub_half_inner (c : ℝ) :
    ∫ Ω : Sphere3, (1 - (1 / 2 : ℝ) * ⟪Ω.1, EuclideanSpace.single 0 1⟫_ℝ) * c
      ∂sphereMeasure 3 = 4 * Real.pi * c := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  have hcont : Continuous (fun Ω : Sphere3 ↦ ((1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ) :=
    continuous_const.mul (continuous_subtype_val.inner continuous_const)
  have hint : Integrable (fun Ω : Sphere3 ↦ ((1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ)
      (sphereMeasure 3) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (fun Ω : Sphere3 ↦ (1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * c) =
      fun Ω ↦ c - ((1 / 2 : ℝ) * c) * ⟪Ω.1, e₀⟫_ℝ := funext fun Ω ↦ by ring
  rw [heq, integral_sub (integrable_const c) hint, integral_const, smul_eq_mul, ← sphereArea_def,
    sphereArea_three, integral_const_mul, integral_sphere_inner_eq_zero, mul_zero, sub_zero]

private noncomputable def frteWitnessI (B₀ : ℝ → ℝ) (t : ℝ) (x : Space3)
    (Ω : Sphere3) (ν : ℝ) : ℝ :=
  (2 - t + x.ofLp 0 - (1 / 2 : ℝ) * ⟪Ω.1, EuclideanSpace.single 0 1⟫_ℝ) * B₀ ν

private def frteWitnessT (t : ℝ) (_ : Space3) : ℝ := 1 + t

private lemma frteWitnessT_deriv_zero : deriv (fun s : ℝ ↦ frteWitnessT s 0) 0 = 1 := by
  simp only [frteWitnessT]
  exact ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv

private lemma frte_witness_transport (B₀ : ℝ → ℝ) (Ω : Sphere3) (ν : ℝ) :
    deriv (fun s ↦ frteWitnessI B₀ s 0 Ω ν) 0 +
        ⟪Ω.1, gradient (fun y ↦ frteWitnessI B₀ 0 y Ω ν) 0⟫_ℝ =
      (B₀ ν - frteWitnessI B₀ 0 0 Ω ν) +
        (angAvg (fun Ω' ↦ frteWitnessI B₀ 0 0 Ω' ν) - frteWitnessI B₀ 0 0 Ω ν) := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  have hdt : deriv (fun s ↦ frteWitnessI B₀ s 0 Ω ν) 0 = -B₀ ν := by
    simp [frteWitnessI]
  have hdx : gradient (fun y ↦ frteWitnessI B₀ 0 y Ω ν) 0 = (B₀ ν) • e₀ := by
    simpa [frteWitnessI, sub_zero, sub_add_eq_add_sub] using
      gradient_linear_coord_mul (2 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) (B₀ ν) 0
  have hang : angAvg (fun Ω' ↦ frteWitnessI B₀ 0 0 Ω' ν) = 2 * B₀ ν := by
    simpa [frteWitnessI] using angAvg_two_sub_half_inner (B₀ ν)
  rw [hdt, hdx, real_inner_smul_right, hang]
  simp only [frteWitnessI, sub_zero, add_zero, PiLp.zero_apply]
  ring

private lemma frte_dimensionless_energy_rhs :
    let B₀ : ℝ → ℝ := fun ν ↦ dimensionlessPlanck ν 1
    ∫ Ω, (∫ ν in Ioi (0 : ℝ),
        1 * 1 * (frteWitnessI B₀ 0 0 Ω ν - dimensionlessPlanck ν 1)) ∂sphereMeasure 3 =
      1 := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  intro B₀
  have hint_ν : ∀ Ω : Sphere3,
      ∫ ν in Ioi (0 : ℝ), 1 * 1 * (frteWitnessI B₀ 0 0 Ω ν - dimensionlessPlanck ν 1) =
        (1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * (4 * Real.pi)⁻¹ := fun Ω ↦ by
    have heq : (fun ν ↦ 1 * 1 * (frteWitnessI B₀ 0 0 Ω ν - dimensionlessPlanck ν 1)) =
        fun ν ↦ ((1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) / (4 * Real.pi)) *
          (4 * Real.pi * B₀ ν) := funext fun ν ↦ by
      simp only [frteWitnessI, B₀, PiLp.zero_apply, sub_zero, add_zero, e₀]
      have hpi : 4 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]; ring
    rw [heq, integral_const_mul, integral_four_pi_mul_dimensionlessPlanck one_pos]
    ring
  simp_rw [hint_ν]
  rw [integral_sphere_sub_half_inner]
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Non-vacuity witness for `SolvesDimensionalFRTE` (eq. 2.1) with strictly positive constants,
positive temperature, and nontrivial time/space/angle dependence. -/
theorem nonvacuity_solvesDimensionalFRTE :
    ∃ (h k c C_v : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
      (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < h ∧ 0 < k ∧ 0 < c ∧ 0 < C_v ∧
      (∀ y ν τ, 0 < σ_a y ν τ ∧ 0 < σ_s y ν τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesDimensionalFRTE h k c C_v σ_a σ_s I T t x := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let B₀ : ℝ → ℝ := fun ν ↦ planckDistribution 1 1 1 ν 1
  refine ⟨1, 1, 1, radiationConstant 1 1 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    frteWitnessI B₀, frteWitnessT, 0, 0,
    one_pos, one_pos, one_pos, radiationConstant_pos one_pos one_pos one_pos,
    fun _ _ _ ↦ ⟨one_pos, one_pos⟩, by norm_num [frteWitnessT],
    by rw [frteWitnessT_deriv_zero]; exact one_ne_zero, ?_⟩
  rw [solvesDimensionalFRTE_iff]; constructor
  · intro Ω ν _
    simp only [frteWitnessT, add_zero, one_div, inv_one, one_mul]
    exact frte_witness_transport B₀ Ω ν
  · have hint_ν : ∀ Ω : Sphere3,
        ∫ ν in Ioi (0 : ℝ), 1 * (frteWitnessI B₀ 0 0 Ω ν - planckDistribution 1 1 1 ν 1) =
          (1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * (radiationConstant 1 1 1 / (4 * Real.pi)) :=
      fun Ω ↦ by
        have heq : (fun ν ↦ 1 * (frteWitnessI B₀ 0 0 Ω ν - planckDistribution 1 1 1 ν 1)) =
            fun ν ↦ ((1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) / (4 * Real.pi)) *
              (4 * Real.pi * B₀ ν) := funext fun ν ↦ by
          simp only [frteWitnessI, B₀, PiLp.zero_apply, sub_zero, add_zero, e₀]
          have hpi : 4 * Real.pi ≠ 0 := by positivity
          field_simp [hpi]; ring
        rw [heq, integral_const_mul, integral_four_pi_mul_planckDistribution
          one_pos one_pos one_pos one_pos]
        ring
    rw [frteWitnessT_deriv_zero, mul_one]
    simp only [frteWitnessT, add_zero]
    simp_rw [hint_ν]
    rw [integral_sphere_sub_half_inner]
    have hpi : 4 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]

/-- Non-vacuity witness for `SolvesDimensionlessFRTE` (eq. 2.2) with strictly positive constants,
positive temperature, and nontrivial time/space/angle dependence. -/
theorem nonvacuity_solvesDimensionlessFRTE :
    ∃ (C P_0 C_v L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
      (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < C ∧ 0 < P_0 ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧
      (∀ y ν τ, 0 < σ_a y ν τ ∧ 0 < σ_s y ν τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesDimensionlessFRTE C P_0 C_v L_a L_s σ_a σ_s I T t x := by
  let B₀ : ℝ → ℝ := fun ν ↦ dimensionlessPlanck ν 1
  refine ⟨1, 1, 1, 1, 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, frteWitnessI B₀, frteWitnessT, 0, 0,
    one_pos, one_pos, one_pos, one_pos, one_pos, fun _ _ _ ↦ ⟨one_pos, one_pos⟩,
    by norm_num [frteWitnessT], by rw [frteWitnessT_deriv_zero]; exact one_ne_zero, ?_⟩
  rw [solvesDimensionlessFRTE_iff]; constructor
  · intro Ω ν _
    simp only [frteWitnessT, add_zero, one_div, inv_one, one_mul]
    exact frte_witness_transport B₀ Ω ν
  · rw [frteWitnessT_deriv_zero]
    simp only [frteWitnessT, add_zero]
    rw [frte_dimensionless_energy_rhs]
    norm_num

/-- Non-vacuity witness for `SolvesScaledFRTE` (eq. 2.4). -/
theorem nonvacuity_solvesScaledFRTE :
    ∃ (ε C_v L_a L_s : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
      (I : ℝ → Space3 → Sphere3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < ε ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧
      (∀ y ν τ, 0 < σ_a y ν τ ∧ 0 < σ_s y ν τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesScaledFRTE ε C_v L_a L_s σ_a σ_s I T t x := by
  let B₀ : ℝ → ℝ := fun ν ↦ dimensionlessPlanck ν 1
  refine ⟨1, 1, 1, 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, frteWitnessI B₀, frteWitnessT, 0, 0,
    one_pos, one_pos, one_pos, one_pos, fun _ _ _ ↦ ⟨one_pos, one_pos⟩,
    by norm_num [frteWitnessT], by rw [frteWitnessT_deriv_zero]; exact one_ne_zero, ?_⟩
  rw [solvesScaledFRTE_iff]; constructor
  · intro Ω ν _
    simp only [frteWitnessT, add_zero, one_mul]
    exact frte_witness_transport B₀ Ω ν
  · rw [frteWitnessT_deriv_zero]
    simp only [frteWitnessT, add_zero]
    rw [frte_dimensionless_energy_rhs]
    norm_num

/-- Non-vacuity witness for `SolvesGrayDiffusion` (eq. 2.6) with `T(t, x) = 2 + t + x₀`,
exhibiting strictly positive `C_v`, `invSigma`, `T`, and nonzero `∂_t T` and `∇(T⁴)`. -/
theorem nonvacuity_solvesGrayDiffusion :
    ∃ (C_v : ℝ) (invSigma : Space3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < C_v ∧ (∀ y τ, 0 < invSigma y τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧ gradient (fun z ↦ (T t z) ^ 4) x ≠ 0 ∧
      SolvesGrayDiffusion C_v invSigma T t x := by
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let T : ℝ → Space3 → ℝ := fun t x ↦ 2 + t + x.ofLp 0
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 := by
    simp only [T, PiLp.zero_apply, add_zero]
    exact ((hasDerivAt_id (0 : ℝ)).const_add 2).deriv
  have hgrad : ∀ y : Space3,
      gradient (fun z : Space3 ↦ (T 0 z) ^ 4) y = (4 * (2 + y.ofLp 0) ^ 3) • e₀ := fun y ↦ by
    have heq : (fun z : Space3 ↦ (T 0 z) ^ 4) =
        fun z ↦ (2 + ⟪z, e₀⟫_ℝ) ^ 4 := funext fun z ↦ by
      simp [T, e₀, EuclideanSpace.inner_single_right]
    rw [heq]
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    have h0 : HasFDerivAt (fun z : Space3 ↦ ⟪z, e₀⟫_ℝ) (innerSL ℝ e₀) y :=
      (innerSL ℝ e₀).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [innerSL_apply_apply, real_inner_comm])
    have hpow := (hasDerivAt_pow 4 (2 + ⟪y, e₀⟫_ℝ)).comp_hasFDerivAt y (h0.const_add (2 : ℝ))
    have hfderiv : InnerProductSpace.toDual ℝ Space3 ((4 * (2 + y.ofLp 0) ^ 3) • e₀) =
        (↑(4 : ℕ) * (2 + ⟪y, e₀⟫_ℝ) ^ (4 - 1)) • innerSL ℝ e₀ := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left]
      simp [e₀, EuclideanSpace.inner_single_right]
    rw [hfderiv]
    exact hpow
  refine ⟨16, fun _ _ ↦ 3, T, 0, 0, by norm_num, fun _ _ ↦ by norm_num,
    by norm_num [T], by rw [hdtT]; exact one_ne_zero, ?_, ?_⟩
  · rw [hgrad 0]; simp only [PiLp.zero_apply, add_zero, ne_eq, smul_eq_zero, not_or]
    exact ⟨by norm_num, by simp [e₀]⟩
  · rw [solvesGrayDiffusion_iff]
    have hd1 : deriv (fun s : ℝ ↦ (T s 0) ^ 4) 0 = 32 := by
      have heq : (fun s : ℝ ↦ (T s 0) ^ 4) = fun s ↦ (2 + s) ^ 4 := funext fun s ↦ by
        simp [T]
      have h4 : HasDerivAt (fun s : ℝ ↦ (2 + s) ^ 4)
          (↑(4 : ℕ) * (2 + (0 : ℝ)) ^ (4 - 1) * 1) 0 :=
        (hasDerivAt_pow 4 (2 + (0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add 2)
      rw [heq, h4.deriv]; norm_num
    have hrhs : pointwiseDiv (fun y : Space3 ↦
        ((1 / 3 : ℝ) * 3) • gradient (fun z ↦ (T 0 z) ^ 4) y) 0 = 48 := by
      have hfun : (fun y : Space3 ↦ ((1 / 3 : ℝ) * 3) • gradient (fun z ↦ (T 0 z) ^ 4) y) =
          fun y ↦ (4 * (2 + y.ofLp 0) ^ 3) • e₀ := funext fun y ↦ by
        rw [hgrad y]; norm_num
      have hdiff : DifferentiableAt ℝ (fun y : Space3 ↦ (4 * (2 + y.ofLp 0) ^ 3) • e₀) 0 :=
        ((differentiableAt_const (4 : ℝ)).mul
          (((differentiableAt_const (2 : ℝ)).add
            (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt).pow 3)).smul
          (differentiableAt_const e₀)
      rw [hfun, pointwiseDiv_eq_sum hdiff, Fin.sum_univ_three]
      have hcoord0 : fderiv ℝ (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 0) 0
          (EuclideanSpace.single 0 1) = 48 := by
        have hbase : HasFDerivAt (fun w : Space3 ↦ 2 + w.ofLp 0)
            (EuclideanSpace.proj (𝕜 := ℝ) 0) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_add (2 : ℝ)
        have hf : HasFDerivAt (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 0)
            ((4 * (3 * (2 + (0 : Space3).ofLp 0) ^ 2)) •
              EuclideanSpace.proj (𝕜 := ℝ) 0) 0 := by
          have h3 := ((hasDerivAt_pow 3 (2 + (0 : Space3).ofLp 0)).comp_hasFDerivAt 0
            hbase).const_mul (4 : ℝ)
          convert h3 using 1
          · ext w; simp [e₀]
          · ext v; simp [smul_smul]
        rw [hf.fderiv]
        norm_num [EuclideanSpace.proj]
      have hcoord1 : fderiv ℝ (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 1) 0
          (EuclideanSpace.single 1 1) = 0 := by
        have hz : (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 1) = fun _ ↦ 0 :=
          funext fun _ ↦ by simp [e₀]
        rw [hz]; simp
      have hcoord2 : fderiv ℝ (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 2) 0
          (EuclideanSpace.single 2 1) = 0 := by
        have hz : (fun w : Space3 ↦ ((4 * (2 + w.ofLp 0) ^ 3) • e₀).ofLp 2) = fun _ ↦ 0 :=
          funext fun _ ↦ by simp [e₀]
        rw [hz]; simp
      rw [hcoord0, hcoord1, hcoord2]; norm_num
    rw [hd1, hdtT, hrhs]; norm_num

/-- Non-vacuity witness for `SolvesFDDL` (eq. 2.10). -/
theorem nonvacuity_solvesFDDL :
    ∃ (C_v : ℝ) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ)
      (ρ : ℝ → Space3 → ℝ → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < C_v ∧ (∀ y ν τ, 0 < σ_a y ν τ ∧ 0 < σ_s y ν τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧ SolvesFDDL C_v σ_a σ_s ρ T t x := by
  let ρ : ℝ → Space3 → ℝ → ℝ := fun t _ ν ↦ (2 - t) * dimensionlessPlanck ν 1
  let T : ℝ → Space3 → ℝ := fun t _ ↦ 1 + t
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  refine ⟨1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, ρ, T, 0, 0, one_pos,
    fun _ _ _ ↦ ⟨one_pos, one_pos⟩, by norm_num [T], by rw [hdtT]; exact one_ne_zero, ?_⟩
  rw [solvesFDDL_iff]; constructor
  · intro ν _
    have hdt : deriv (fun s ↦ ρ s 0 ν) 0 = -dimensionlessPlanck ν 1 :=
      deriv_sub_add_mul 2 (dimensionlessPlanck ν 1)
    have hdiv : pointwiseDiv (fun y : Space3 ↦
        ((1 / (3 * (1 : ℝ)))) • gradient (fun z ↦ ρ 0 z ν) y) 0 = 0 := by
      have hz : (fun y : Space3 ↦ ((1 / (3 * (1 : ℝ)))) •
          gradient (fun z ↦ ρ 0 z ν) y) = fun _ ↦ 0 := funext fun _ ↦ by
        simp [ρ]
      rw [hz, pointwiseDiv_eq_sum (differentiableAt_const (0 : Space3))]
      simp
    rw [hdt, hdiv]
    simp [ρ, T]
    ring
  · simp only [T, add_zero, hdtT, mul_one]
    have heq : (fun ν ↦ 4 * Real.pi * (ρ 0 0 ν - dimensionlessPlanck ν 1)) =
        fun ν ↦ 4 * Real.pi * dimensionlessPlanck ν 1 := funext fun ν ↦ by
      simp only [ρ, sub_zero]; ring
    rw [heq, integral_four_pi_mul_dimensionlessPlanck one_pos]
    norm_num

/-- Non-vacuity witness for `SolvesClassicalMultiGroup` (eq. 3.6) on a two-group `FreqGrid 2`. -/
theorem nonvacuity_solvesClassicalMultiGroup :
    ∃ (C P_0 C_v L_a L_s : ℝ) (σ_a_g σ_s_g : Fin 2 → Space3 → ℝ → ℝ) (B_g : Fin 2 → ℝ → ℝ)
      (I_g : Fin 2 → ℝ → Space3 → Sphere3 → ℝ) (T : ℝ → Space3 → ℝ) (t : ℝ) (x : Space3),
      0 < C ∧ 0 < P_0 ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧
      (∀ g y τ, 0 < σ_a_g g y τ ∧ 0 < σ_s_g g y τ) ∧ 0 < T t x ∧
      deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesClassicalMultiGroup C P_0 C_v L_a L_s σ_a_g σ_s_g B_g I_g T t x := by
  let grid : FreqGrid 2 :=
    { bounds := ![1, 2, 3]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i <;> norm_num) }
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let B_g : Fin 2 → ℝ → ℝ := fun g τ ↦ grid.groupPlanck g τ
  let I_g : Fin 2 → ℝ → Space3 → Sphere3 → ℝ :=
    fun g t x Ω ↦ (2 - t + x.ofLp 0 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * B_g g 1
  let T : ℝ → Space3 → ℝ := fun t _ ↦ 1 + t
  let C_v : ℝ := 4 * Real.pi * ∑ g : Fin 2, B_g g 1
  have hCv_pos : 0 < C_v := mul_pos (by positivity)
    (Finset.sum_pos (fun g _ ↦ groupPlanck_pos grid g one_pos) Finset.univ_nonempty)
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  refine ⟨1, 1, C_v, 1, 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, B_g, I_g, T, 0, 0,
    one_pos, one_pos, hCv_pos, one_pos, one_pos, fun _ _ _ ↦ ⟨one_pos, one_pos⟩,
    by norm_num [T], by rw [hdtT]; exact one_ne_zero, ?_⟩
  rw [solvesClassicalMultiGroup_iff]; constructor
  · intro g Ω
    have hdt : deriv (fun s ↦ I_g g s 0 Ω) 0 = -B_g g 1 := by
      simp [I_g, sub_add_eq_add_sub]
    have hdx : gradient (fun y ↦ I_g g 0 y Ω) 0 = (B_g g 1) • e₀ := by
      simpa [I_g, sub_zero, sub_add_eq_add_sub] using
        gradient_linear_coord_mul (2 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) (B_g g 1) 0
    have hang : angAvg (fun Ω' ↦ I_g g 0 0 Ω') = 2 * B_g g 1 := by
      simpa [I_g] using angAvg_two_sub_half_inner (B_g g 1)
    rw [hdt, hdx, real_inner_smul_right, hang]
    simp only [I_g, T, sub_zero, add_zero, PiLp.zero_apply, one_div, inv_one, one_mul]
    ring
  · simp only [T, add_zero, hdtT, mul_one, one_mul]
    have heq : (fun Ω : Sphere3 ↦ ∑ g : Fin 2, (I_g g 0 0 Ω - B_g g 1)) =
        fun Ω ↦ (1 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * ∑ g : Fin 2, B_g g 1 := funext fun Ω ↦ by
      simp only [I_g, PiLp.zero_apply, sub_zero, add_zero]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [heq, integral_sphere_sub_half_inner]

/-- Non-vacuity witness for `SolvesDecomposedMultiGroup` (eq. 4.6) on a two-group `FreqGrid 2`. -/
theorem nonvacuity_solvesDecomposedMultiGroup :
    ∃ (C P_0 C_v L_a L_s : ℝ) (σ_a1 σ_a2 σ_a σ_s σ_t : Fin 2 → Space3 → ℝ → ℝ)
      (B_g : Fin 2 → ℝ → ℝ) (I_g : Fin 2 → ℝ → Space3 → Sphere3 → ℝ) (T : ℝ → Space3 → ℝ)
      (t : ℝ) (x : Space3),
      0 < C ∧ 0 < P_0 ∧ 0 < C_v ∧ 0 < L_a ∧ 0 < L_s ∧
      (∀ g y τ, 0 < σ_a1 g y τ ∧ 0 < σ_a2 g y τ ∧
        0 < σ_a g y τ ∧ 0 < σ_s g y τ ∧ 0 < σ_t g y τ) ∧
      0 < T t x ∧ deriv (fun s ↦ T s x) t ≠ 0 ∧
      SolvesDecomposedMultiGroup C P_0 C_v L_a L_s σ_a1 σ_a2 σ_a σ_s σ_t B_g I_g T t x := by
  let grid : FreqGrid 2 :=
    { bounds := ![1, 2, 3]
      bounds_nonneg := by simp
      strictMono := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by fin_cases i <;> norm_num) }
  let e₀ : Space3 := EuclideanSpace.single 0 1
  let B_g : Fin 2 → ℝ → ℝ := fun g τ ↦ grid.groupPlanck g τ
  let I_g : Fin 2 → ℝ → Space3 → Sphere3 → ℝ :=
    fun g t x Ω ↦ (2 - t + x.ofLp 0 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) * B_g g 1
  let T : ℝ → Space3 → ℝ := fun t _ ↦ 1 + t
  let C_v : ℝ := 4 * Real.pi * ∑ g : Fin 2, B_g g 1
  have hCv_pos : 0 < C_v := mul_pos (by positivity)
    (Finset.sum_pos (fun g _ ↦ groupPlanck_pos grid g one_pos) Finset.univ_nonempty)
  have hdtT : deriv (fun s : ℝ ↦ T s 0) 0 = 1 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).deriv
  have hρ_g : ∀ g : Fin 2, angRho (I_g g 0 0) = 2 * B_g g 1 := fun g ↦ by
    rw [angRho_def]; simpa [I_g] using angAvg_two_sub_half_inner (B_g g 1)
  have hR_g : ∀ g : Fin 2, angR (I_g g 0 0) = (-(1 / 2 : ℝ) * B_g g 1) • e₀ := fun g ↦ by
    have hcont : Continuous (I_g g 0 0) := by
      dsimp only [I_g]
      exact (continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.inner continuous_const))).mul continuous_const
    have hint : Integrable (I_g g 0 0) (sphereMeasure 3) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ext_inner_right ℝ fun ξ ↦ ?_
    rw [inner_angR hint ξ, real_inner_smul_left]
    have heq : (fun Ω : Sphere3 ↦ I_g g 0 0 Ω * ⟪Ω.1, ξ⟫_ℝ) =
        fun Ω ↦ (2 * B_g g 1) * ⟪Ω.1, ξ⟫_ℝ +
          (-(1 / 2 : ℝ) * B_g g 1) * (⟪Ω.1, e₀⟫_ℝ * ⟪Ω.1, ξ⟫_ℝ) := funext fun Ω ↦ by
      simp only [I_g, PiLp.zero_apply, sub_zero, add_zero]; ring
    have hint1 : Integrable (fun Ω : Sphere3 ↦ (2 * B_g g 1) * ⟪Ω.1, ξ⟫_ℝ)
        (sphereMeasure 3) :=
      (continuous_const.mul
        (continuous_subtype_val.inner continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        (fun Ω : Sphere3 ↦ (-(1 / 2 : ℝ) * B_g g 1) * (⟪Ω.1, e₀⟫_ℝ * ⟪Ω.1, ξ⟫_ℝ))
        (sphereMeasure 3) :=
      (continuous_const.mul ((continuous_subtype_val.inner continuous_const).mul
        (continuous_subtype_val.inner continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [heq, angAvg_add hint1 hint2, angAvg_const_mul, angAvg_inner, mul_zero, zero_add,
      angAvg_const_mul, angAvg_inner_mul_inner]
    ring
  have hQ_g : ∀ g Ω, angQ (I_g g 0 0) Ω = 0 := fun g Ω ↦ by
    rw [angQ_eq, hρ_g g, hR_g g, real_inner_smul_right]
    simp only [I_g, PiLp.zero_apply, sub_zero, add_zero]; ring
  refine ⟨1, 1, C_v, 1, 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    fun _ _ _ ↦ 1, fun _ _ _ ↦ 1, B_g, I_g, T, 0, 0,
    one_pos, one_pos, hCv_pos, one_pos, one_pos,
    fun _ _ _ ↦ ⟨one_pos, one_pos, one_pos, one_pos, one_pos⟩,
    by norm_num [T], by rw [hdtT]; exact one_ne_zero, ?_⟩
  rw [solvesDecomposedMultiGroup_iff]; constructor
  · intro g Ω
    have hdt : deriv (fun s ↦ I_g g s 0 Ω) 0 = -B_g g 1 := by
      simp [I_g, sub_add_eq_add_sub]
    have hdx : gradient (fun y ↦ I_g g 0 y Ω) 0 = (B_g g 1) • e₀ := by
      simpa [I_g, sub_zero, sub_add_eq_add_sub] using
        gradient_linear_coord_mul (2 - (1 / 2 : ℝ) * ⟪Ω.1, e₀⟫_ℝ) (B_g g 1) 0
    rw [hdt, hdx, real_inner_smul_right, hρ_g g, hR_g g, hQ_g g Ω, real_inner_smul_right]
    simp only [T, add_zero, one_div, inv_one, one_mul, mul_zero, sub_zero]
    ring
  · simp only [T, add_zero, hdtT, mul_one, one_mul]
    simp_rw [hρ_g]
    simp only [two_mul, add_sub_cancel_right, C_v]

end Papers.arxiv_2211_16695

end
