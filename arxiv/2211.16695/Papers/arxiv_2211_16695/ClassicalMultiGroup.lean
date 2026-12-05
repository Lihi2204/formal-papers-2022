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

public import Papers.arxiv_2211_16695.MomentCalculus

import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Multi-Group Discretization and Gray Diffusion Limit (`arXiv:2211.16695v1`)

Formalizes Sections 3.1 and 3.2.1 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
1. Frequency-group integration of the dimensionless FRTE, equivalence with
   `SolvesClassicalMultiGroup` under the multi-group closure relations, and the Rosseland
   total-opacity identity.
2. Gray radiation diffusion limit (`L_a = L_s = 1/ε`): Chapman–Enskog expansion,
   `ρ_g = B_g + O(ε)` asymptotics, exact energy balance, limiting gray diffusion PDE,
   piecewise-constant coefficient `1 / σ̂_t^c`, and Rosseland coefficients `1 / σ̂_t^r` and
   `1 / σ̂_a^r`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter Topology KineticTransport TauCeti.PDE
open scoped InnerProductSpace

/-! ### 1. Group integration and classical multi-group closure -/

/-- Summing `grid.groupInt g f` over `Fin G` equals the integral over `[bounds 0, bounds G]`. -/
theorem group_sum_eq_intervalIntegral {G : ℕ} (grid : FreqGrid G) {f : ℝ → ℝ}
    (hf : ∀ g : Fin G, IntervalIntegrable f volume (grid.lo g) (grid.hi g)) :
    ∑ g : Fin G, grid.groupInt g f = ∫ ν in grid.bounds 0..grid.bounds (Fin.last G), f ν :=
  grid.sum_groupInt_eq hf

/-- Group integration of `SolvesDimensionlessFRTE` over each `[grid.lo g, grid.hi g]` yields
the group-integrated FRTE and, under partition coverage of `(0, ∞)` (vanishing tail above
`bounds G`), the group-summed temperature equation. -/
theorem group_integrated_frte {G : ℕ} (grid : FreqGrid G) {C P_0 C_v L_a L_s : ℝ}
    {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsol : SolvesDimensionlessFRTE C P_0 C_v L_a L_s σ_a σ_s I T t x)
    (ht_reg : ∀ (g : Fin G) (Ω : Sphere3),
      ContinuousOn (fun p : ℝ × ℝ ↦ I p.1 x Ω p.2)
        (Metric.ball t δ ×ˢ Icc (grid.lo g) (grid.hi g)) ∧
      (∀ s ∈ Metric.ball t δ, ∀ ν ∈ Icc (grid.lo g) (grid.hi g),
        DifferentiableAt ℝ (fun u ↦ I u x Ω ν) s) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ I u x Ω p.2) p.1)
        (Metric.ball t δ ×ˢ Icc (grid.lo g) (grid.hi g)))
    (hx_reg : ∀ (g : Fin G) (Ω : Sphere3),
      ContinuousOn (fun p : Space3 × ℝ ↦ I t p.1 Ω p.2)
        (Metric.ball x r ×ˢ Icc (grid.lo g) (grid.hi g)) ∧
      (∀ y ∈ Metric.ball x r, ∀ ν ∈ Icc (grid.lo g) (grid.hi g),
        DifferentiableAt ℝ (fun z ↦ I t z Ω ν) y) ∧
      ContinuousOn (fun p : Space3 × ℝ ↦ fderiv ℝ (fun z ↦ I t z Ω p.2) p.1)
        (Metric.ball x r ×ˢ Icc (grid.lo g) (grid.hi g)))
    (hint_coll : ∀ (g : Fin G) (Ω : Sphere3),
      IntervalIntegrable (fun ν ↦ deriv (fun s ↦ I s x Ω ν) t) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ ⟪Ω.1, gradient (fun y ↦ I t y Ω ν) x⟫_ℝ)
        volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν))
        volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν))
        volume (grid.lo g) (grid.hi g))
    (h0 : grid.bounds 0 = 0)
    (hint_Ioi : ∀ Ω : Sphere3, IntegrableOn
      (fun ν ↦ L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))) (Ioi (0 : ℝ)))
    (htail : ∀ (Ω : Sphere3) (ν : ℝ), grid.bounds (Fin.last G) < ν →
      L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x)) = 0) :
    (∀ (g : Fin G) (Ω : Sphere3),
      (1 / C) * deriv (fun s ↦ grid.groupInt g (I s x Ω)) t +
        ⟪Ω.1, gradient (fun y ↦ grid.groupInt g (I t y Ω)) x⟫_ℝ =
      L_a * grid.groupInt g (fun ν ↦ σ_a x ν (T t x) *
          (dimensionlessPlanck ν (T t x) - I t x Ω ν)) +
        L_s * grid.groupInt g (fun ν ↦ σ_s x ν (T t x) *
          (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν))) ∧
    C_v * deriv (fun s ↦ T s x) t =
      C * P_0 * ∫ Ω, (∑ g : Fin G, L_a * grid.groupInt g (fun ν ↦
        σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x)))) ∂sphereMeasure 3 := by
  rw [solvesDimensionlessFRTE_iff] at hsol
  refine ⟨fun g Ω ↦ ?_, ?_⟩
  · obtain ⟨hct, hdt, hdct⟩ := ht_reg g Ω
    obtain ⟨hcx, hdx, hdcx⟩ := hx_reg g Ω
    obtain ⟨h_dt_int, h_gr_int, ha_int, hs_int⟩ := hint_coll g Ω
    rw [(hasDerivAt_groupInt_of_reg grid g hδ hct hdt hdct).deriv,
      inner_gradient_groupInt_of_reg grid g hr Ω hcx hdx hdcx,
      ← grid.groupInt_const_mul, ← grid.groupInt_const_mul, ← grid.groupInt_const_mul,
      ← grid.groupInt_add g (h_dt_int.const_mul _) h_gr_int,
      ← grid.groupInt_add g (ha_int.const_mul _) (hs_int.const_mul _)]
    rw [FreqGrid.groupInt_def, FreqGrid.groupInt_def,
      intervalIntegral.integral_of_le (grid.lo_le_hi g),
      intervalIntegral.integral_of_le (grid.lo_le_hi g)]
    refine setIntegral_congr_fun measurableSet_Ioc fun ν hν ↦ ?_
    simpa only [mul_assoc] using hsol.1 Ω ν (lt_of_le_of_lt (grid.lo_nonneg g) hν.1)
  · rw [hsol.2]; congr 1
    refine integral_congr_ae (ae_of_all _ fun Ω ↦ ?_)
    let f : ℝ → ℝ := fun ν ↦ L_a * σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))
    have hle0 : 0 ≤ grid.bounds (Fin.last G) := by
      rw [← h0]; exact grid.strictMono.monotone (Fin.zero_le _)
    have htail_zero : ∫ ν in Ioi (grid.bounds (Fin.last G)), f ν = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ν hν ↦ htail Ω ν hν
    have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint_Ioi Ω).mono_set Ioc_subset_Ioi_self) ((hint_Ioi Ω).mono_set (Ioi_subset_Ioi hle0))
    rw [Ioc_union_Ioi_eq_Ioi hle0, htail_zero, add_zero,
      ← intervalIntegral.integral_of_le hle0] at hsplit
    dsimp only
    rw [hsplit, ← h0, ← grid.sum_groupInt_eq fun g ↦
      grid.intervalIntegrable_of_integrableOn_Ioi g (hint_Ioi Ω)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by ring

/-- Equivalence between the group-integrated FRTE and `SolvesClassicalMultiGroup` under the
classical multi-group opacity closure relations. -/
theorem group_integrated_iff_solvesClassicalMultiGroup {G : ℕ} (grid : FreqGrid G)
    {C P_0 C_v L_a L_s : ℝ} {σ_a σ_s : Space3 → ℝ → ℝ → ℝ}
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ}
    {I : ℝ → Space3 → Sphere3 → ℝ → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hσa_def : ∀ (g : Fin G) (Ω : Sphere3),
      grid.groupPlanck g (T t x) - grid.groupInt g (I t x Ω) ≠ 0 ∧
      σ_a_g g x (T t x) =
        grid.groupInt g (fun ν ↦ σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν)) /
          (grid.groupPlanck g (T t x) - grid.groupInt g (I t x Ω)))
    (hσs_def : ∀ (g : Fin G) (Ω : Sphere3),
      angAvg (fun Ω' ↦ grid.groupInt g (I t x Ω')) - grid.groupInt g (I t x Ω) ≠ 0 ∧
      σ_s_g g x (T t x) =
        grid.groupInt g (fun ν ↦ σ_s x ν (T t x) *
            (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) /
          (angAvg (fun Ω' ↦ grid.groupInt g (I t x Ω')) - grid.groupInt g (I t x Ω))) :
    ((∀ (g : Fin G) (Ω : Sphere3),
        (1 / C) * deriv (fun s ↦ grid.groupInt g (I s x Ω)) t +
          ⟪Ω.1, gradient (fun y ↦ grid.groupInt g (I t y Ω)) x⟫_ℝ =
        L_a * grid.groupInt g (fun ν ↦ σ_a x ν (T t x) *
            (dimensionlessPlanck ν (T t x) - I t x Ω ν)) +
          L_s * grid.groupInt g (fun ν ↦ σ_s x ν (T t x) *
            (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν))) ∧
      C_v * deriv (fun s ↦ T s x) t =
        C * P_0 * ∫ Ω, (∑ g : Fin G, L_a * grid.groupInt g (fun ν ↦
          σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x)))) ∂sphereMeasure 3) ↔
    SolvesClassicalMultiGroup C P_0 C_v L_a L_s σ_a_g σ_s_g
      (fun g τ ↦ grid.groupPlanck g τ) (fun g s y Ω ↦ grid.groupInt g (I s y Ω)) T t x := by
  have ha_eq : ∀ g Ω,
      σ_a_g g x (T t x) * (grid.groupPlanck g (T t x) - grid.groupInt g (I t x Ω)) =
        grid.groupInt g (fun ν ↦ σ_a x ν (T t x) * (dimensionlessPlanck ν (T t x) - I t x Ω ν)) :=
    fun g Ω ↦ by rw [(hσa_def g Ω).2, div_mul_cancel₀ _ (hσa_def g Ω).1]
  have hs_eq : ∀ g Ω, σ_s_g g x (T t x) *
      (angAvg (fun Ω' ↦ grid.groupInt g (I t x Ω')) - grid.groupInt g (I t x Ω)) =
      grid.groupInt g (fun ν ↦ σ_s x ν (T t x) * (angAvg (fun Ω' ↦ I t x Ω' ν) - I t x Ω ν)) :=
    fun g Ω ↦ by rw [(hσs_def g Ω).2, div_mul_cancel₀ _ (hσs_def g Ω).1]
  have hT_eq : ∀ g Ω,
      σ_a_g g x (T t x) * (grid.groupInt g (I t x Ω) - grid.groupPlanck g (T t x)) =
        grid.groupInt g (fun ν ↦ σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))) :=
    fun g Ω ↦ by
      have hneg := congrArg Neg.neg (ha_eq g Ω)
      have h1 : -(σ_a_g g x (T t x) * (grid.groupPlanck g (T t x) - grid.groupInt g (I t x Ω))) =
          σ_a_g g x (T t x) * (grid.groupInt g (I t x Ω) - grid.groupPlanck g (T t x)) := by ring
      have h2 : -grid.groupInt g (fun ν ↦ σ_a x ν (T t x) *
          (dimensionlessPlanck ν (T t x) - I t x Ω ν)) =
          grid.groupInt g (fun ν ↦ σ_a x ν (T t x) * (I t x Ω ν - dimensionlessPlanck ν (T t x))) :=
        by
          rw [← neg_one_mul (grid.groupInt g _), ← grid.groupInt_const_mul]
          exact grid.groupInt_congr g fun ν _ ↦ by ring
      linarith
  rw [solvesClassicalMultiGroup_iff]
  refine and_congr (forall₂_congr fun g Ω ↦ ?_) ?_
  · rw [mul_assoc L_a, ha_eq g Ω, mul_assoc L_s, hs_eq g Ω]
  · simp_rw [mul_assoc L_a, hT_eq]

/-- Exact Rosseland total-opacity identity: for `T_r = T`, `L_a = L_s = 1/ε` (`ε > 0`),
`(σ_{a,g} + σ_{s,g})⁻¹ = ∫_{I_g} (σ_a + σ_s)⁻¹ ∂_T B dν / ∂_T B_g`. -/
theorem rosseland_inv_sum_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) {σ_a σ_s : ℝ → ℝ}
    (hpos : ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a ν + σ_s ν)
    (hne : ∀ ν ∈ uIcc (grid.lo g) (grid.hi g), σ_a ν + σ_s ν ≠ 0)
    (hDa : IntervalIntegrable (fun ν ↦ (σ_a ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g))
    (hDs : IntervalIntegrable (fun ν ↦ (σ_s ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g))
    (hD : IntervalIntegrable (fun ν ↦ (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T)
      volume (grid.lo g) (grid.hi g)) :
    (rosselandAbsorb grid g (1 / ε) (1 / ε) σ_a σ_s T +
      rosselandScatter grid g (1 / ε) (1 / ε) σ_a σ_s T)⁻¹ =
      grid.groupInt g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T := by
  have hden_pos : 0 < grid.groupInt g (fun ν ↦
      (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) :=
    grid.groupInt_pos_of_pos g hD fun ν hν ↦ mul_pos (one_div_pos.mpr (hpos ν hν))
      (dimensionlessPlanckDerivT_pos (lt_of_le_of_lt (grid.lo_nonneg g) hν.1) hT)
  have ha_fac : grid.groupInt g (fun ν ↦
      (σ_a ν / ((1 / ε) * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (σ_a ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  have hs_fac : grid.groupInt g (fun ν ↦
      (σ_s ν / ((1 / ε) * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (σ_s ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  have hd_fac : grid.groupInt g (fun ν ↦
      (1 / ((1 / ε) * σ_a ν + (1 / ε) * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      ε * grid.groupInt g (fun ν ↦ (1 / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) := by
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by field_simp [hε.ne']
  have hnum_sum : grid.groupInt g (fun ν ↦
      (σ_a ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) +
      grid.groupInt g (fun ν ↦ (σ_s ν / (σ_a ν + σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      grid.groupPlanckDerivT g T := by
    rw [← grid.groupInt_add g hDa hDs, FreqGrid.groupPlanckDerivT_def]
    exact grid.groupInt_congr g fun ν hν ↦ by have h := hne ν hν; field_simp [h]
  rw [rosselandAbsorb_def, rosselandScatter_def, ha_fac, hs_fac, hd_fac, ← add_div,
    ← mul_add, hnum_sum]
  have hP := (grid.groupPlanckDerivT_pos g hT).ne'
  field_simp [hε.ne', hden_pos.ne', hP]

/-! ### 2. Gray radiation diffusion limit of classical multi-group -/

/-- Exact Chapman–Enskog rearrangement in the gray regime `L_a = L_s = 1/ε`. -/
theorem classicalMultiGroup_chapmanEnskog_gray {G : ℕ} {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    (hsol : SolvesClassicalMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a_g σ_s_g B_g I_g T t x)
    (g : Fin G) (Ω : Sphere3) (hσt : σ_a_g g x (T t x) + σ_s_g g x (T t x) ≠ 0) :
    I_g g t x Ω =
      (σ_a_g g x (T t x) / (σ_a_g g x (T t x) + σ_s_g g x (T t x))) * B_g g (T t x) +
        (σ_s_g g x (T t x) / (σ_a_g g x (T t x) + σ_s_g g x (T t x))) *
          angAvg (fun Ω' ↦ I_g g t x Ω') -
        (ε / (σ_a_g g x (T t x) + σ_s_g g x (T t x))) *
          (ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) := by
  have h1 := (solvesClassicalMultiGroup_iff.mp hsol).1 g Ω
  simp only [one_div, inv_inv] at h1
  rw [h1]; field_simp [hε, hσt]; ring

/-- Exact `ρ_g - B_g = O(ε)` identity in the gray regime. -/
theorem classicalMultiGroup_gray_rho_sub_planck {G : ℕ} {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsol : SolvesClassicalMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a_g σ_s_g B_g I_g T t x)
    (g : Fin G) (hσa : σ_a_g g x (T t x) ≠ 0)
    (ht_reg : (∀ s ∈ Metric.ball t δ, Continuous (I_g g s x)) ∧
      (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g g u x Ω) s) ∧
      ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g g u x p.2) p.1)
        (Metric.ball t δ ×ˢ Set.univ))
    (hx_reg : (∀ y ∈ Metric.ball x r, Continuous (I_g g t y)) ∧
      (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g g t z Ω) y) ∧
      ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g g t z p.2) p.1)
        (Metric.ball x r ×ˢ Set.univ)) :
    angAvg (fun Ω ↦ I_g g t x Ω) - B_g g (T t x) =
      -(ε / σ_a_g g x (T t x)) *
        (ε * deriv (fun s ↦ angAvg (fun Ω ↦ I_g g s x Ω)) t +
          pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x) := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hI_int : Integrable (I_g g t x) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (hx_reg.1 x hx_mem)
  have hdt_int : Integrable (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t) (sphereMeasure 3) :=
    integrable_of_continuous_sphere3
      (ht_reg.2.2.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ht_mem, trivial⟩)
  have hgrad_int : Integrable (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ)
      (sphereMeasure 3) :=
    integrable_of_continuous_sphere3 (continuous_inner_gradient_of_reg hx_mem hx_reg.2.2)
  have havg : angAvg (fun Ω ↦ ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) =
      angAvg (fun Ω ↦ (1 / ε) * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
        (1 / ε) * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω)) := by
    congr 1; funext Ω
    simpa only [one_div, inv_inv] using (solvesClassicalMultiGroup_iff.mp hsol).1 g Ω
  have ha_int : Integrable (fun Ω : Sphere3 ↦
      (1 / ε) * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω)) (sphereMeasure 3) :=
    ((integrable_const _).sub hI_int).const_mul _
  have hs_int : Integrable (fun Ω : Sphere3 ↦
      (1 / ε) * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω))
      (sphereMeasure 3) := ((integrable_const _).sub hI_int).const_mul _
  rw [angAvg_add (hdt_int.const_mul ε) hgrad_int, angAvg_const_mul,
    ← (hasDerivAt_angAvg ((sphereTimeReg_iff _ _).mpr ⟨δ, hδ, ht_reg⟩)).deriv,
    ← pointwiseDiv_third_angR ((sphereSpaceReg_iff _ _).mpr ⟨r, hr, hx_reg⟩),
    angAvg_add ha_int hs_int,
    angAvg_const_mul, angAvg_const_mul, angAvg_sub (integrable_const _) hI_int,
    angAvg_sub (integrable_const _) hI_int, angAvg_const, angAvg_const, sub_self, mul_zero,
    add_zero] at havg
  have h2 := congrArg (fun z ↦ -(ε / σ_a_g g x (T t x)) * z) havg
  rw [h2]; field_simp [hε, hσa]; ring

/-- Asymptotic convergence `ρ_g - B_g → 0` as `ε → 0⁺` in the gray regime. -/
theorem classicalMultiGroup_gray_rho_tendsto {G : ℕ} {C_v : ℝ}
    {σ_a_g_ε σ_s_g_ε : ℝ → Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g_ε : ℝ → Fin G → ℝ → Space3 → Sphere3 → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, SolvesClassicalMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε)
      (σ_a_g_ε ε) (σ_s_g_ε ε) B_g (I_g_ε ε) (T_ε ε) t x)
    (g : Fin G) {σa0 L_dt L_div : ℝ} (hσa0 : σa0 ≠ 0)
    (hσa_lim : Tendsto (fun ε ↦ σ_a_g_ε ε g x (T_ε ε t x)) (𝓝[>] 0) (𝓝 σa0))
    (hdt_lim : Tendsto (fun ε ↦ deriv (fun s ↦ angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t)
      (𝓝[>] 0) (𝓝 L_dt))
    (hdiv_lim : Tendsto (fun ε ↦ pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x)
      (𝓝[>] 0) (𝓝 L_div))
    (hreg : ∀ᶠ ε in 𝓝[>] 0,
      ((∀ s ∈ Metric.ball t δ, Continuous (I_g_ε ε g s x)) ∧
        (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g_ε ε g u x Ω) s) ∧
        ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g_ε ε g u x p.2) p.1)
          (Metric.ball t δ ×ˢ Set.univ)) ∧
      ((∀ y ∈ Metric.ball x r, Continuous (I_g_ε ε g t y)) ∧
        (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g_ε ε g t z Ω) y) ∧
        ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g_ε ε g t z p.2) p.1)
          (Metric.ball x r ×ˢ Set.univ))) :
    Tendsto (fun ε ↦ angAvg (fun Ω ↦ I_g_ε ε g t x Ω) - B_g g (T_ε ε t x)) (𝓝[>] 0) (𝓝 0) := by
  have hrhs : Tendsto (fun ε ↦ -(ε / σ_a_g_ε ε g x (T_ε ε t x)) *
      (ε * deriv (fun s ↦ angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun ε ↦ -(ε / σ_a_g_ε ε g x (T_ε ε t x))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.div_apply, zero_div, neg_zero] using (hid.div hσa_lim hσa0).neg
    have h2 : Tendsto (fun ε ↦ ε * deriv (fun s ↦ angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t +
        pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x) (𝓝[>] 0) (𝓝 L_div) := by
      simpa only [Pi.mul_apply, zero_mul, zero_add] using (hid.mul hdt_lim).add hdiv_lim
    simpa only [zero_mul] using h1.mul h2
  refine hrhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsol, hσa_lim.eventually_ne hσa0, hreg]
    with ε (hε : 0 < ε) hε_sol hε_σ ⟨ht_r, hx_r⟩
  exact (classicalMultiGroup_gray_rho_sub_planck hε.ne' hδ hr hε_sol g hε_σ ht_r hx_r).symm

/-- Exact classical multi-group energy balance in the gray regime. -/
theorem classicalMultiGroup_gray_energy_balance {G : ℕ} {ε C_v : ℝ} (hε : ε ≠ 0)
    {σ_a_g σ_s_g : Fin G → Space3 → ℝ → ℝ} {B_g : Fin G → ℝ → ℝ}
    {I_g : Fin G → ℝ → Space3 → Sphere3 → ℝ} {T : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3}
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hsol : SolvesClassicalMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) σ_a_g σ_s_g B_g I_g T t x)
    (ht_reg : ∀ g : Fin G,
      (∀ s ∈ Metric.ball t δ, Continuous (I_g g s x)) ∧
      (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g g u x Ω) s) ∧
      ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g g u x p.2) p.1)
        (Metric.ball t δ ×ˢ Set.univ))
    (hx_reg : ∀ g : Fin G,
      (∀ y ∈ Metric.ball x r, Continuous (I_g g t y)) ∧
      (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g g t z Ω) y) ∧
      ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g g t z p.2) p.1)
        (Metric.ball x r ×ˢ Set.univ)) :
    4 * Real.pi * deriv (fun s ↦ ∑ g : Fin G, angAvg (fun Ω ↦ I_g g s x Ω)) t +
      (4 * Real.pi / ε) *
        ∑ g : Fin G, pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x +
      C_v * deriv (fun s ↦ T s x) t = 0 := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have ht_mem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hsum_deriv : deriv (fun s ↦ ∑ g : Fin G, angAvg (fun Ω ↦ I_g g s x Ω)) t =
      ∑ g : Fin G, angAvg (fun Ω ↦ deriv (fun s ↦ I_g g s x Ω) t) :=
    (HasDerivAt.fun_sum fun g _ ↦
      hasDerivAt_angAvg ((sphereTimeReg_iff _ _).mpr ⟨δ, hδ, ht_reg g⟩)).deriv
  have h1 := (solvesClassicalMultiGroup_iff.mp hsol).1
  have h2 := (solvesClassicalMultiGroup_iff.mp hsol).2
  simp only [one_div, mul_one] at h1 h2
  have h_int_eq : ∀ g : Fin G, ∫ Ω, (ε * deriv (fun s ↦ I_g g s x Ω) t +
        ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) ∂sphereMeasure 3 =
      ∫ Ω, (ε⁻¹ * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
        ε⁻¹ * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω))
        ∂sphereMeasure 3 := fun g ↦
    integral_congr_ae (ae_of_all _ fun Ω ↦ by simpa only [inv_inv] using h1 g Ω)
  have hI_int : ∀ g : Fin G, Integrable (I_g g t x) (sphereMeasure 3) := fun g ↦
    integrable_of_continuous_sphere3 ((hx_reg g).1 x hx_mem)
  have hdt_int : ∀ g : Fin G, Integrable (fun Ω : Sphere3 ↦ deriv (fun s ↦ I_g g s x Ω) t)
      (sphereMeasure 3) := fun g ↦ integrable_of_continuous_sphere3
    ((ht_reg g).2.2.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨ht_mem, trivial⟩)
  have hgrad_int : ∀ g : Fin G, Integrable
      (fun Ω : Sphere3 ↦ ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ) (sphereMeasure 3) := fun g ↦
    integrable_of_continuous_sphere3 (continuous_inner_gradient_of_reg hx_mem (hx_reg g).2.2)
  have hlhs_g : ∀ g : Fin G,
      ∫ Ω, (ε * deriv (fun s ↦ I_g g s x Ω) t + ⟪Ω.1, gradient (fun y ↦ I_g g t y Ω) x⟫_ℝ)
        ∂sphereMeasure 3 =
      4 * Real.pi * ε * angAvg (fun Ω ↦ deriv (fun s ↦ I_g g s x Ω) t) +
        4 * Real.pi * pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x := fun g ↦ by
    rw [integral_add ((hdt_int g).const_mul ε) (hgrad_int g), integral_const_mul,
      ← four_pi_mul_angAvg, ← four_pi_mul_angAvg,
      ← pointwiseDiv_third_angR ((sphereSpaceReg_iff _ _).mpr ⟨r, hr, hx_reg g⟩)]
    ring
  have hrhs_g : ∀ g : Fin G,
      ∫ Ω, (ε⁻¹ * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω) +
          ε⁻¹ * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω))
        ∂sphereMeasure 3 =
      -(∫ Ω, ε⁻¹ * σ_a_g g x (T t x) * (I_g g t x Ω - B_g g (T t x)) ∂sphereMeasure 3) := fun g ↦ by
    have ha_int : Integrable (fun Ω : Sphere3 ↦
        ε⁻¹ * σ_a_g g x (T t x) * (B_g g (T t x) - I_g g t x Ω)) (sphereMeasure 3) :=
      ((integrable_const _).sub (hI_int g)).const_mul _
    have hs_int : Integrable (fun Ω : Sphere3 ↦
        ε⁻¹ * σ_s_g g x (T t x) * (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω))
        (sphereMeasure 3) := ((integrable_const _).sub (hI_int g)).const_mul _
    have hscat_0 : ∫ Ω, ε⁻¹ * σ_s_g g x (T t x) *
        (angAvg (fun Ω' ↦ I_g g t x Ω') - I_g g t x Ω) ∂sphereMeasure 3 = 0 := by
      rw [integral_const_mul, ← four_pi_mul_angAvg, angAvg_sub (integrable_const _) (hI_int g),
        angAvg_const, sub_self, mul_zero, mul_zero]
    rw [integral_add ha_int hs_int, hscat_0, add_zero, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun Ω ↦ by ring)
  have hsum_int : ∑ g : Fin G, ∫ Ω, ε⁻¹ * σ_a_g g x (T t x) * (I_g g t x Ω - B_g g (T t x))
        ∂sphereMeasure 3 = ε * C_v * deriv (fun s ↦ T s x) t := by
    have hterm_int : ∀ g : Fin G, Integrable (fun Ω : Sphere3 ↦
        ε⁻¹ * σ_a_g g x (T t x) * (I_g g t x Ω - B_g g (T t x))) (sphereMeasure 3) := fun g ↦
      ((hI_int g).sub (integrable_const _)).const_mul _
    rw [← integral_finsetSum Finset.univ fun g _ ↦ hterm_int g]
    have hmul := congrArg (fun z ↦ ε * z) h2
    rw [← mul_assoc ε ε⁻¹, mul_inv_cancel₀ hε, one_mul] at hmul
    rw [← hmul]; ring
  have htot : ∑ g : Fin G, (4 * Real.pi * ε * angAvg (fun Ω ↦ deriv (fun s ↦ I_g g s x Ω) t) +
        4 * Real.pi * pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x) =
      -(ε * C_v * deriv (fun s ↦ T s x) t) := by
    rw [← hsum_int, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [← hlhs_g g, h_int_eq g, hrhs_g g]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hsum_deriv] at htot
  have hdiv := congrArg (fun z ↦ ε⁻¹ * z) htot
  have h0 : ε⁻¹ * (4 * Real.pi * ε * deriv (fun s ↦ ∑ g : Fin G, angAvg (fun Ω ↦ I_g g s x Ω)) t +
      4 * Real.pi * ∑ g : Fin G, pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x) =
      4 * Real.pi * deriv (fun s ↦ ∑ g : Fin G, angAvg (fun Ω ↦ I_g g s x Ω)) t +
        (4 * Real.pi / ε) *
          ∑ g : Fin G, pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g g t y)) x := by
    field_simp [hε]
  rw [← h0, hdiv]; field_simp [hε]; ring

/-- Gray radiation diffusion limit of the classical multi-group method over the full `(0, ∞)`
frequency partition (`Fin (G + 1)` groups via `extGroupPlanck`), deriving the group-summed
diffusion PDE and `SolvesGrayDiffusion` unconditionally from `four_pi_sum_extGroupPlanck_eq_pow4`.
-/
theorem classicalMultiGroup_gray_limit {G : ℕ} (grid : FreqGrid G)
    (h0 : grid.bounds 0 = 0) {C_v : ℝ}
    {σ_a_g_ε σ_s_g_ε : ℝ → Fin (G + 1) → Space3 → ℝ → ℝ}
    {σ_a_g_lim σ_s_g_lim : Fin (G + 1) → Space3 → ℝ → ℝ}
    {I_g_ε : ℝ → Fin (G + 1) → ℝ → Space3 → Sphere3 → ℝ} {T_ε : ℝ → ℝ → Space3 → ℝ}
    {T0 : ℝ → Space3 → ℝ} {t : ℝ} {x : Space3} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hT0_pos_t : ∀ s ∈ Metric.ball t δ, 0 < T0 s x)
    (hT0_pos_x : ∀ y ∈ Metric.ball x r, 0 < T0 t y)
    (hT0_diff_x : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ (T0 t) y)
    (hσt_ne : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y) ≠ 0)
    (hsol : ∀ᶠ ε in 𝓝[>] 0, ∀ y ∈ Metric.ball x r,
      SolvesClassicalMultiGroup (1 / ε) 1 C_v (1 / ε) (1 / ε) (σ_a_g_ε ε) (σ_s_g_ε ε)
        (fun g τ ↦ extGroupPlanck grid g τ) (I_g_ε ε) (T_ε ε) t y)
    (hσ_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ σ_a_g_ε ε g y (T_ε ε t y)) (𝓝[>] 0) (𝓝 (σ_a_g_lim g y (T0 t y))) ∧
      Tendsto (fun ε ↦ σ_s_g_ε ε g y (T_ε ε t y)) (𝓝[>] 0) (𝓝 (σ_s_g_lim g y (T0 t y))))
    (hI_dt_grad : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r, ∃ M_g : ℝ,
      (∀ᶠ ε in 𝓝[>] 0, ∀ Ω : Sphere3,
        ‖ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ‖ ≤ M_g) ∧
      ∀ Ω : Sphere3,
        Tendsto (fun ε ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ gradient (fun z ↦ I_g_ε ε g t z Ω) y) (𝓝[>] 0)
          (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)))
    (hreg : ∀ᶠ ε in 𝓝[>] 0, ∀ g : Fin (G + 1),
      ((∀ s ∈ Metric.ball t δ, Continuous (I_g_ε ε g s x)) ∧
        (∀ s ∈ Metric.ball t δ, ∀ Ω, DifferentiableAt ℝ (fun u ↦ I_g_ε ε g u x Ω) s) ∧
        ContinuousOn (fun p : ℝ × Sphere3 ↦ deriv (fun u ↦ I_g_ε ε g u x p.2) p.1)
          (Metric.ball t δ ×ˢ Set.univ)) ∧
      ((∀ y ∈ Metric.ball x r, Continuous (I_g_ε ε g t y)) ∧
        (∀ y ∈ Metric.ball x r, ∀ Ω, DifferentiableAt ℝ (fun z ↦ I_g_ε ε g t z Ω) y) ∧
        ContinuousOn (fun p : Space3 × Sphere3 ↦ fderiv ℝ (fun z ↦ I_g_ε ε g t z p.2) p.1)
          (Metric.ball x r ×ˢ Set.univ)) ∧
      ∀ y ∈ Metric.ball x r, Continuous (fun Ω ↦ deriv (fun s ↦ I_g_ε ε g s y Ω) t))
    (hflux_unif : ∀ g : Fin (G + 1), ∃ G' : Space3 → Space3 →L[ℝ] Space3,
      (∀ᶠ p : ℝ × Space3 in (𝓝[>] 0) ×ˢ 𝓝 x, HasFDerivAt
        (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y)))
        (fderiv ℝ (fun y ↦ (1 / p.1) • ((1 / 3 : ℝ) • angR (I_g_ε p.1 g t y))) p.2) p.2) ∧
      TendstoUniformlyOnFilter
        (fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
        G' (𝓝[>] 0) (𝓝 x))
    (hrho_dt_lim : Tendsto
      (fun ε ↦ deriv (fun s ↦ ∑ g : Fin (G + 1), angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t)
      (𝓝[>] 0) (𝓝 (deriv (fun s ↦ ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x)) t)))
    (hT_dt_lim : Tendsto (fun ε ↦ deriv (fun s ↦ T_ε ε s x) t) (𝓝[>] 0)
      (𝓝 (deriv (fun s ↦ T0 s x) t))) :
    (deriv (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) t +
        C_v * deriv (fun s ↦ T0 s x) t =
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x) ∧
    SolvesGrayDiffusion C_v
      (fun y T_val ↦ (4 * T_val ^ 3)⁻¹ * ∑ g : Fin (G + 1),
        (4 * Real.pi / (σ_a_g_lim g y T_val + σ_s_g_lim g y T_val)) *
          extGroupPlanckDerivT grid g T_val)
      T0 t x := by
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let F_lim : Fin (G + 1) → Space3 → Space3 := fun g y ↦
    -(1 / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
      gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y
  have hF_lim : ∀ g : Fin (G + 1), ∀ y ∈ Metric.ball x r,
      Tendsto (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) (𝓝[>] 0)
        (𝓝 (F_lim g y)) := fun g y hy ↦ by
    obtain ⟨M_g, hM_ev, hlim_pt⟩ := hI_dt_grad g y hy
    have hCE : (fun ε ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) =ᶠ[𝓝[>] 0]
        fun ε ↦ -(1 / (3 * (σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y)))) •
          angR (fun Ω ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
            ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) := by
      have hne_ev := ((hσ_lim g y hy).1.add (hσ_lim g y hy).2).eventually_ne (hσt_ne g y hy)
      filter_upwards [self_mem_nhdsWithin, hsol, hne_ev, hreg]
        with ε (hε : 0 < ε) hε_sol hε_σ hε_reg
      obtain ⟨_, hx_r, hdt_cont⟩ := hε_reg g
      have h_rhs : Continuous (fun Ω : Sphere3 ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) :=
        (continuous_const.mul (hdt_cont y hy)).add (continuous_inner_gradient_of_reg hy hx_r.2.2)
      have hpt : I_g_ε ε g t y = fun Ω ↦
          ((σ_a_g_ε ε g y (T_ε ε t y) /
              (σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            extGroupPlanck grid g (T_ε ε t y) +
           (σ_s_g_ε ε g y (T_ε ε t y) /
              (σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            angAvg (fun Ω' ↦ I_g_ε ε g t y Ω')) -
          (ε / (σ_a_g_ε ε g y (T_ε ε t y) + σ_s_g_ε ε g y (T_ε ε t y))) *
            (ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
              ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ) :=
        funext fun Ω ↦ classicalMultiGroup_chapmanEnskog_gray hε.ne' (hε_sol y hy) g Ω hε_σ
      conv_lhs => rw [hpt]
      rw [angR_sub (integrable_const _) ((integrable_of_continuous_sphere3 h_rhs).const_mul _),
        angR_const, zero_sub,
        angR_const_mul _ (integrable_of_continuous_sphere3 h_rhs), smul_neg, smul_neg,
        smul_smul, smul_smul, ← neg_smul]
      congr 1; field_simp [hε.ne', hε_σ]
    have h_angR_lim : Tendsto (fun ε ↦ angR (fun Ω ↦ ε * deriv (fun s ↦ I_g_ε ε g s y Ω) t +
          ⟪Ω.1, gradient (fun z ↦ I_g_ε ε g t z Ω) y⟫_ℝ)) (𝓝[>] 0)
        (𝓝 (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)) := by
      rw [← angR_inner_self (gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)]
      simp_rw [angR_def, sphereFirstMoment_def]
      refine tendsto_const_nhds.smul (tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max M_g 0) ?_ ?_ (integrable_const _) ?_)
      · filter_upwards [hreg] with ε hε_reg
        obtain ⟨_, hx_r, hdt_cont⟩ := hε_reg g
        exact (((continuous_const.mul (hdt_cont y hy)).add
          (continuous_inner_gradient_of_reg hy hx_r.2.2)).smul
            continuous_subtype_val).aestronglyMeasurable
      · filter_upwards [hM_ev] with ε hM
        refine ae_of_all _ fun Ω ↦ ?_
        rw [norm_smul, mem_sphere_zero_iff_norm.mp Ω.2, mul_one]
        exact (hM Ω).trans (le_max_left _ _)
      · refine ae_of_all _ fun Ω ↦ ?_
        have h1 := (hlim_pt Ω).1.add
          ((innerSL ℝ Ω.1).continuous.continuousAt.tendsto.comp (hlim_pt Ω).2)
        rw [zero_add] at h1
        exact h1.smul tendsto_const_nhds
    have hcoeff : Tendsto (fun ε ↦ -(1 / (3 * (σ_a_g_ε ε g y (T_ε ε t y) +
        σ_s_g_ε ε g y (T_ε ε t y))))) (𝓝[>] 0)
        (𝓝 (-(1 / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))))) :=
      ((tendsto_const_nhds.div (tendsto_const_nhds.mul
        ((hσ_lim g y hy).1.add (hσ_lim g y hy).2))
        (mul_ne_zero three_ne_zero (hσt_ne g y hy))).neg)
    exact (hcoeff.smul h_angR_lim).congr' hCE.symm
  have hdiv_lim : ∀ g : Fin (G + 1), ∃ G', HasFDerivAt (F_lim g) G' x ∧
      Tendsto (fun ε ↦ pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x)
        (𝓝[>] 0) (𝓝 (pointwiseDiv (F_lim g) x)) := fun g ↦ by
    obtain ⟨G', hF_ev, hUnif⟩ := hflux_unif g
    exact ⟨G' x, hasFDerivAt_and_tendsto_pointwiseDiv_of_tendstoUniformlyOnFilter
      (F' := fun ε y ↦ fderiv ℝ (fun z ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t z))) y)
      hUnif hF_ev (Filter.Eventually.mono (Metric.ball_mem_nhds x hr) fun y hy ↦ hF_lim g y hy)⟩
  have heq_bal : (fun ε ↦
      4 * Real.pi * deriv (fun s ↦ ∑ g : Fin (G + 1), angAvg (fun Ω ↦ I_g_ε ε g s x Ω)) t +
      4 * Real.pi * ∑ g : Fin (G + 1),
        pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x +
      C_v * deriv (fun s ↦ T_ε ε s x) t) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin, hsol, hreg] with ε (hε : 0 < ε) hε_sol hε_reg
    have hbal := classicalMultiGroup_gray_energy_balance hε.ne' hδ hr (hε_sol x hx_mem)
      (fun g ↦ (hε_reg g).1) (fun g ↦ (hε_reg g).2.1)
    have hswap : ∀ g : Fin (G + 1),
        pointwiseDiv (fun y ↦ (1 / ε) • ((1 / 3 : ℝ) • angR (I_g_ε ε g t y))) x =
          (1 / ε) * pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x := fun g ↦
      pointwiseDiv_const_smul (1 / ε)
        ((differentiableAt_angR_of_spaceReg
          ((sphereSpaceReg_iff _ _).mpr ⟨r, hr, (hε_reg g).2.1⟩)).const_smul (1 / 3 : ℝ))
    simp_rw [hswap, ← Finset.mul_sum]
    have hmul : 4 * Real.pi * ((1 / ε) *
          ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x) =
        (4 * Real.pi / ε) *
          ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦ (1 / 3 : ℝ) • angR (I_g_ε ε g t y)) x := by ring
    linarith
  have hlim_zero :
      4 * Real.pi * deriv (fun s ↦ ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x)) t +
        4 * Real.pi * ∑ g : Fin (G + 1), pointwiseDiv (F_lim g) x +
        C_v * deriv (fun s ↦ T0 s x) t = 0 :=
    tendsto_nhds_unique (((tendsto_const_nhds.mul hrho_dt_lim).add
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun g _ ↦
        (hdiv_lim g).choose_spec.2))).add
      (tendsto_const_nhds.mul hT_dt_lim)) (tendsto_const_nhds.congr' heq_bal.symm)
  have hF_diff : ∀ g : Fin (G + 1), DifferentiableAt ℝ (F_lim g) x := fun g ↦
    (hdiv_lim g).choose_spec.1.differentiableAt
  have hdiff_4pi : ∀ g : Fin (G + 1), DifferentiableAt ℝ (fun y ↦
      (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := fun g ↦ by
    have h1 : DifferentiableAt ℝ (fun y ↦ (-(4 * Real.pi)) • F_lim g y) x :=
      (hF_diff g).const_smul (-(4 * Real.pi))
    have heq : (fun y ↦ (-(4 * Real.pi)) • F_lim g y) = fun y ↦
        (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y := funext fun y ↦ by
      dsimp only [F_lim]; rw [smul_smul]; congr 1; ring
    rwa [heq] at h1
  have hneg_F : ∀ g : Fin (G + 1), -pointwiseDiv (F_lim g) x =
      pointwiseDiv (fun y ↦ (4 * Real.pi)⁻¹ •
        ((4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y)) x := fun g ↦ by
    have heq : (fun y ↦ -(F_lim g y)) = fun y ↦ (4 * Real.pi)⁻¹ •
        ((4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) := funext fun y ↦ by
      dsimp only [F_lim]; rw [← neg_smul, neg_neg, smul_smul]; congr 1
      field_simp [Real.pi_ne_zero]
    rw [← neg_one_mul, ← pointwiseDiv_const_smul (-1 : ℝ) (hF_diff g)]
    have h1 : (fun y ↦ (-1 : ℝ) • F_lim g y) = fun y ↦ -(F_lim g y) := funext fun _ ↦ by simp
    rw [h1, heq]
  have hF_4pi : ∀ g : Fin (G + 1), 4 * Real.pi * (-pointwiseDiv (F_lim g) x) =
      pointwiseDiv (fun y ↦
        (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := fun g ↦ by
    rw [hneg_F g, pointwiseDiv_const_smul (4 * Real.pi)⁻¹ (hdiff_4pi g)]
    field_simp [Real.pi_ne_zero]
  have heq_315 :
      deriv (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) t +
        C_v * deriv (fun s ↦ T0 s x) t =
      ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x := by
    have hpull : (fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x)) =
        fun s ↦ 4 * Real.pi * ∑ g : Fin (G + 1), extGroupPlanck grid g (T0 s x) :=
      funext fun s ↦ by rw [← Finset.mul_sum]
    rw [hpull, deriv_const_mul_field]
    have hsum_eq : ∑ g : Fin (G + 1), pointwiseDiv (fun y ↦
        (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
          gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) x =
        -(4 * Real.pi * ∑ g : Fin (G + 1), pointwiseDiv (F_lim g) x) := by
      rw [← Finset.sum_congr rfl fun g _ ↦ hF_4pi g, ← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    linarith
  refine ⟨heq_315, ?_⟩
  rw [solvesGrayDiffusion_iff]
  have hev_t : (fun s ↦ (T0 s x) ^ 4) =ᶠ[𝓝 t]
      fun s ↦ ∑ g : Fin (G + 1), 4 * Real.pi * extGroupPlanck grid g (T0 s x) := by
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [← Finset.mul_sum, four_pi_sum_extGroupPlanck_eq_pow4 grid h0 (hT0_pos_t s hs)]
  have hgrad_Bg : ∀ (g : Fin (G + 1)) (y : Space3), y ∈ Metric.ball x r →
      gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y =
        extGroupPlanckDerivT grid g (T0 t y) • gradient (T0 t) y := fun g y hy ↦
    ((hasDerivAt_extGroupPlanck grid h0 g (hT0_pos_x y hy)).comp_hasGradientAt
      (hT0_diff_x y hy).hasFDerivAt.hasGradientAt).gradient
  have hsum_flux : (fun y ↦ ∑ g : Fin (G + 1),
      (4 * Real.pi / (3 * (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y)))) •
        gradient (fun z ↦ extGroupPlanck grid g (T0 t z)) y) =ᶠ[𝓝 x]
      fun y ↦ ((1 / 3 : ℝ) * ((4 * (T0 t y) ^ 3)⁻¹ * ∑ g : Fin (G + 1),
        (4 * Real.pi / (σ_a_g_lim g y (T0 t y) + σ_s_g_lim g y (T0 t y))) *
          extGroupPlanckDerivT grid g (T0 t y))) • gradient (fun z ↦ (T0 t z) ^ 4) y := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hT_ne : T0 t y ≠ 0 := (hT0_pos_x y hy).ne'
    simp_rw [hgrad_Bg _ y hy, smul_smul, ← Finset.sum_smul,
      gradient_pow4_comp (hT0_diff_x y hy), smul_smul]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hσ_ne := hσt_ne g y hy
    field_simp [hT_ne, hσ_ne]
  rw [hev_t.deriv_eq, heq_315,
    ← Papers.arxiv_2211_16695.pointwiseDiv_sum Finset.univ (fun g _ ↦ hdiff_4pi g),
    pointwiseDiv_congr_of_eventuallyEq hsum_flux]

/-- Piecewise-constant coefficient `1 / σ̂_t^c` in the gray diffusion limit. -/
theorem classicalMultiGroup_gray_piecewise {G : ℕ} (grid : FreqGrid G)
    (σ_a σ_s : Space3 → ℝ → ℝ → ℝ) (y : Space3) (T_val : ℝ)
    (hσ_int : ∀ g : Fin G,
      IntervalIntegrable (fun ν ↦ σ_a y ν T_val) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ σ_s y ν T_val) volume (grid.lo g) (grid.hi g)) :
    (4 * T_val ^ 3)⁻¹ * ∑ g : Fin G,
      (4 * Real.pi / (piecewiseMean grid g (fun ν ↦ σ_a y ν T_val) +
        piecewiseMean grid g (fun ν ↦ σ_s y ν T_val))) * grid.groupPlanckDerivT g T_val =
      (1 / (4 * T_val ^ 3)) * ∑ g : Fin G,
        (4 * Real.pi / piecewiseMean grid g (fun ν ↦ σ_a y ν T_val + σ_s y ν T_val)) *
          grid.groupPlanckDerivT g T_val := by
  rw [one_div]; congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [piecewiseMean_def, piecewiseMean_def, piecewiseMean_def, ← mul_add,
    ← grid.groupInt_add g (hσ_int g).1 (hσ_int g).2]

/-- Rosseland mean coefficient `1 / σ̂_t^r` in the gray diffusion limit. -/
theorem classicalMultiGroup_gray_rosseland {G : ℕ} (grid : FreqGrid G)
    {ε : ℝ} (hε : 0 < ε) (σ_a σ_s : Space3 → ℝ → ℝ → ℝ) (y : Space3) {T_val : ℝ}
    (hT : 0 < T_val)
    (hpos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a y ν T_val + σ_s y ν T_val)
    (hne : ∀ g : Fin G, ∀ ν ∈ uIcc (grid.lo g) (grid.hi g), σ_a y ν T_val + σ_s y ν T_val ≠ 0)
    (hint : ∀ g : Fin G,
      IntervalIntegrable (fun ν ↦ (σ_a y ν T_val / (σ_a y ν T_val + σ_s y ν T_val)) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ (σ_s y ν T_val / (σ_a y ν T_val + σ_s y ν T_val)) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ (1 / (σ_a y ν T_val + σ_s y ν T_val)) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g)) :
    (4 * T_val ^ 3)⁻¹ * ∑ g : Fin G,
      (4 * Real.pi / (rosselandAbsorb grid g (1 / ε) (1 / ε)
          (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val +
        rosselandScatter grid g (1 / ε) (1 / ε)
          (fun ν ↦ σ_a y ν T_val) (fun ν ↦ σ_s y ν T_val) T_val)) *
        grid.groupPlanckDerivT g T_val =
      (1 / (4 * T_val ^ 3)) * ∑ g : Fin G, grid.groupInt g (fun ν ↦
        (4 * Real.pi / (σ_a y ν T_val + σ_s y ν T_val)) * dimensionlessPlanckDerivT ν T_val) := by
  rw [show (1 / (4 * T_val ^ 3) : ℝ) = (4 * T_val ^ 3)⁻¹ from one_div _]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hinv := rosseland_inv_sum_eq grid g hε hT (hpos g) (hne g) (hint g).1 (hint g).2.1
    (hint g).2.2
  have hP := (grid.groupPlanckDerivT_pos g hT).ne'
  rw [div_eq_mul_inv, hinv, mul_assoc (4 * Real.pi), div_mul_cancel₀ _ hP,
    ← grid.groupInt_const_mul]
  exact grid.groupInt_congr g fun ν _ ↦ by ring

/-- Pure-absorption specialization `1 / σ̂_a^r` when `σ_s = 0`. -/
theorem classicalMultiGroup_gray_rosseland_noScatter {G : ℕ} (grid : FreqGrid G)
    {ε : ℝ} (hε : 0 < ε) (σ_a : Space3 → ℝ → ℝ → ℝ) (y : Space3) {T_val : ℝ} (hT : 0 < T_val)
    (hpos : ∀ g : Fin G, ∀ ν ∈ Ioo (grid.lo g) (grid.hi g), 0 < σ_a y ν T_val)
    (hne : ∀ g : Fin G, ∀ ν ∈ uIcc (grid.lo g) (grid.hi g), σ_a y ν T_val ≠ 0)
    (hint : ∀ g : Fin G, IntervalIntegrable
      (fun ν ↦ (1 / σ_a y ν T_val) * dimensionlessPlanckDerivT ν T_val)
      volume (grid.lo g) (grid.hi g)) :
    (4 * T_val ^ 3)⁻¹ * ∑ g : Fin G,
      (4 * Real.pi / (rosselandAbsorb grid g (1 / ε) (1 / ε)
          (fun ν ↦ σ_a y ν T_val) (fun _ ↦ 0) T_val +
        rosselandScatter grid g (1 / ε) (1 / ε)
          (fun ν ↦ σ_a y ν T_val) (fun _ ↦ 0) T_val)) *
        grid.groupPlanckDerivT g T_val =
      (1 / (4 * T_val ^ 3)) * ∑ g : Fin G, grid.groupInt g (fun ν ↦
        (4 * Real.pi / σ_a y ν T_val) * dimensionlessPlanckDerivT ν T_val) := by
  have hint' : ∀ g : Fin G,
      IntervalIntegrable (fun ν ↦ (σ_a y ν T_val / (σ_a y ν T_val + (0 : ℝ))) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ ((0 : ℝ) / (σ_a y ν T_val + (0 : ℝ))) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g) ∧
      IntervalIntegrable (fun ν ↦ (1 / (σ_a y ν T_val + (0 : ℝ))) *
        dimensionlessPlanckDerivT ν T_val) volume (grid.lo g) (grid.hi g) := fun g ↦ by
    refine ⟨?_, ?_, ?_⟩
    · refine (grid.intervalIntegrable_dimensionlessPlanckDerivT g hT).congr fun ν hν ↦ ?_
      simp [add_zero, div_self (hne g ν (uIoc_subset_uIcc hν))]
    · simp only [zero_div, zero_mul]
      exact IntervalIntegrable.zero
    · simpa [add_zero] using hint g
  have hmain := classicalMultiGroup_gray_rosseland grid hε σ_a (fun _ _ _ ↦ 0) y hT
    (fun g ν hν ↦ by simpa using hpos g ν hν) (fun g ν hν ↦ by simpa using hne g ν hν) hint'
  simpa [add_zero] using hmain

end Papers.arxiv_2211_16695

end
