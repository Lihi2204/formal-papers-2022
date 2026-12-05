module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Mathieu Desroches, G.
   Bard Ermentrout, "Cross-scale excitability in networks of synaptically-coupled quadratic
   integrate-and-fire neurons", arXiv:2203.08634 (v1), https://arxiv.org/abs/2203.08634, DOI:
   https://doi.org/10.1371/journal.pcbi.1010569. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08634.Models
public import Papers.arxiv_2203_08634.GeneralNetworks

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ExistUnique

/-!
# Local and Global Initial-Value Theory and Forward Invariance for Mean-Field ODEs

Formalizes local and global initial-value existence, uniqueness, `{r > 0, s ≥ 0}` forward
invariance, and slow-time rescaling for the single-population mean-field models of Avitabile,
Desroches, and Ermentrout (`arXiv:2203.08634v1`):
- `existsUnique_isGeneralQIFMeanFieldSol_local`, `isGeneralQIFMeanFieldSol_forward_invariant_pos`,
  `existsUnique_isGeneralQIFMeanFieldSol_pos_local`, `isReducedGeneralQIFSol_forward_invariant_pos`,
  `exists_isReducedGeneralQIFSol_local`, `existsUnique_isReducedGeneralQIFSol_local`,
  `exists_generalQIF_cases_local`, `exists_generalQIF_case1_mpr_instantaneous_local`: local IVP
  theory and `{r > 0, s ≥ 0}` forward invariance for `eq:oasgen`, `eq:meanFieldGen`, and special
  cases;
- `existsUnique_isMPRMeanFieldSol_local`, `isMPRMeanFieldSol_forward_invariant_pos`,
  `existsUnique_isMPRMeanFieldSol_pos_local`, `isSlowExtendedMPRSol_iff_mul`,
  `isSlowExtendedMPRSol_of_fast_Ioo`, `exists_isFastExtendedMPRSol_local`,
  `exists_isSlowExtendedMPRSol_local`, `existsUnique_isFastExtendedMPRSol_local`,
  `existsUnique_isSlowExtendedMPRSol_local`, `exists_isFastExtendedMPRSol_univ_of_critical`,
  `exists_isSlowExtendedMPRSol_univ_of_critical`: local/global IVP theory, `{r > 0, s ≥ 0}`
  invariance, slow-time rescaling, and critical-manifold steady states for `eq:oas` and
  `eq:meanFieldExt`;
- `exists_nonEquilibrium_mprMeanFieldSol`, `exists_nonEquilibrium_generalQIFMeanFieldSol`:
  benchmark non-equilibrium witnesses.
-/

namespace Papers.arxiv_2203_08634
open Real Filter Set
open scoped Topology
public section
noncomputable section

/-! ### Unified 3D Mean-Field Autonomous Lift and Forward Invariance -/

private def IsUnifiedMPRSol (c_r Δ J tildeGamma τ_s ηBar A ε : ℝ)
    (r v s : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivAt r (Δ / Real.pi + 2 * r t * v t + tildeGamma * s t) t ∧
    HasDerivAt v (v t ^ 2 - c_r * r t ^ 2 + J * s t + ηBar + slowForcing A ε t) t ∧
    HasDerivAt s ((-s t + r t) / τ_s) t

private def unifiedMPRVecField (c_r Δ J tildeGamma τ_s ηBar A ε : ℝ) :
    ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ :=
  fun x ↦
    (1,
     Δ / Real.pi + 2 * x.2.1 * x.2.2.1 + tildeGamma * x.2.2.2,
     x.2.2.1 ^ 2 - c_r * x.2.1 ^ 2 + J * x.2.2.2 + ηBar + slowForcing A ε x.1,
     (-x.2.2.2 + x.2.1) / τ_s)

private lemma contDiff_unifiedMPRVecField (c_r Δ J tildeGamma τ_s ηBar A ε : ℝ) :
    ContDiff ℝ 1 (unifiedMPRVecField c_r Δ J tildeGamma τ_s ηBar A ε) := by
  have hx1 : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.1) := contDiff_fst
  have hxr : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
  have hxv : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hxs : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hforce : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ slowForcing A ε x.1) := by
    simp only [slowForcing_def]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx1))
  exact contDiff_const.prodMk (((contDiff_const.add ((contDiff_const.mul hxr).mul hxv)).add
    (contDiff_const.mul hxs)).prodMk (((((hxv.pow 2).sub (contDiff_const.mul (hxr.pow 2))).add
      (contDiff_const.mul hxs)).add contDiff_const).add hforce |>.prodMk
      ((hxs.neg.add hxr).div_const τ_s)))

private lemma hasDerivAt_prod4_proj {γ : ℝ → ℝ × ℝ × ℝ × ℝ} {a b c d t : ℝ}
    (h : HasDerivAt γ (a, b, c, d) t) :
    HasDerivAt (fun u ↦ (γ u).1) a t ∧ HasDerivAt (fun u ↦ (γ u).2.1) b t ∧
    HasDerivAt (fun u ↦ (γ u).2.2.1) c t ∧ HasDerivAt (fun u ↦ (γ u).2.2.2) d t := by
  have h234 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h34 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h234
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h234,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h34,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h34⟩

private lemma eq_of_hasDerivAt_one_Ioo {f : ℝ → ℝ} {t₀ δ t : ℝ}
    (hf0 : f t₀ = t₀) (hf : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt f 1 u)
    (ht : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ)) : f t = t := by
  let g : ℝ → ℝ := fun u ↦ f u - u
  have hg : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt g 0 u := fun u hu ↦ by
    simpa [g] using (hf u hu).fun_sub (hasDerivAt_id u)
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hconst := (convex_Ioo (t₀ - δ) (t₀ + δ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
    (fun u hu ↦ (HasDerivAt.differentiableAt (hg u hu)).differentiableWithinAt)
    (fun u hu ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        (HasDerivAt.hasFDerivAt (hg u hu)).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Ioo (t₀ - δ) (t₀ + δ) u hu))
    ht ht₀
  linarith [show g t = 0 from hconst.trans (by simp [g, hf0])]

private lemma existsUnique_shiftedAutonomousODE_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ContDiff ℝ 1 F) (τ₀ : ℝ) (x₀ : E) :
    ∃ δ > 0, ∃ γ : ℝ → E,
      γ τ₀ = x₀ ∧
      (∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), HasDerivAt γ (F (γ t)) t) ∧
      ∀ η : ℝ → E,
        η τ₀ = x₀ →
        (∀ t ∈ Set.Ioo (τ₀ - δ) (τ₀ + δ), HasDerivAt η (F (η t)) t) →
        Set.EqOn η γ (Set.Ioo (τ₀ - δ) (τ₀ + δ)) := by
  obtain ⟨γ, hγ0, δ, hδ, hγ_sol⟩ :=
    (hF.contDiffAt (x := x₀)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ τ₀
  refine ⟨δ, hδ, γ, hγ0, hγ_sol, fun η hη0 hη_sol ↦ ?_⟩
  exact isPreconnected_Ioo.ode_eqOn_of_contDiffAt (V := fun p : ℝ × E ↦ F p.2)
    (fun _ _ ↦ (hF.comp contDiff_snd).contDiffAt)
    ⟨sub_lt_self τ₀ hδ, lt_add_of_pos_right τ₀ hδ⟩ (hη0.trans hγ0.symm)
    (fun t ht ↦ (hη_sol t ht).hasDerivWithinAt)
    (fun t ht ↦ (hγ_sol t ht).hasDerivWithinAt)

private lemma existsUnique_unifiedMPRSol_local
    (c_r Δ J tildeGamma τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsUnifiedMPRSol c_r Δ J tildeGamma τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsUnifiedMPRSol c_r Δ J tildeGamma τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  let F := unifiedMPRVecField c_r Δ J tildeGamma τ_s ηBar A ε
  obtain ⟨δ, hδ, γ, hγ0, hγ_sol, huniq⟩ :=
    existsUnique_shiftedAutonomousODE_local
      (contDiff_unifiedMPRVecField c_r Δ J tildeGamma τ_s ηBar A ε) t₀ (t₀, r₀, v₀, s₀)
  have hγ_time : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), (γ t).1 = t := fun t ht ↦
    eq_of_hasDerivAt_one_Ioo (by simp [hγ0])
      (fun u hu ↦ (hasDerivAt_prod4_proj (hγ_sol u hu)).1) ht
  let r : ℝ → ℝ := fun t ↦ (γ t).2.1
  let v : ℝ → ℝ := fun t ↦ (γ t).2.2.1; let s : ℝ → ℝ := fun t ↦ (γ t).2.2.2
  refine ⟨δ, hδ, r, v, s, by simp [r, hγ0], by simp [v, hγ0], by simp [s, hγ0], ?_, ?_⟩
  · intro t ht
    have hproj := hasDerivAt_prod4_proj (hγ_sol t ht)
    have htime_eq : (γ t).1 = t := hγ_time t ht
    exact ⟨by simpa [r, v, s, F, unifiedMPRVecField] using hproj.2.1,
      by simpa [r, v, s, F, unifiedMPRVecField, htime_eq] using hproj.2.2.1,
      by simpa [r, v, s, F, unifiedMPRVecField] using hproj.2.2.2⟩
  · intro r' v' s' hr'0 hv'0 hs'0 hsol'
    let η : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦ (t, r' t, v' t, s' t)
    have hη_sol : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt η (F (η t)) t := by
      intro t ht
      obtain ⟨hdr', hdv', hds'⟩ := hsol' t ht
      simpa [η, F, unifiedMPRVecField] using
        (hasDerivAt_id t).prodMk (hdr'.prodMk (hdv'.prodMk hds'))
    have heq := huniq η (by simp [η, hr'0, hv'0, hs'0]) hη_sol
    have hval : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        r' t = r t ∧ v' t = v t ∧ s' t = s t := fun t ht ↦
      (by simpa [η, r, v, s, Prod.ext_iff] using heq ht :
        t = (γ t).1 ∧ r' t = r t ∧ v' t = v t ∧ s' t = s t).2
    exact ⟨fun t ht ↦ (hval t ht).1, fun t ht ↦ (hval t ht).2.1, fun t ht ↦ (hval t ht).2.2⟩

private lemma s_nonneg_of_r_nonneg
    {c_r Δ J tildeGamma τ_s ηBar A ε t₀ t₁ T : ℝ} {r v s : ℝ → ℝ}
    (hτ : 0 < τ_s) (hs₀ : 0 ≤ s t₀)
    (hsol : IsUnifiedMPRSol c_r Δ J tildeGamma τ_s ηBar A ε r v s (Set.Ico t₀ t₁))
    (hT : T ∈ Set.Ico t₀ t₁) (hr_nonneg : ∀ u ∈ Set.Ico t₀ T, 0 ≤ r u) : 0 ≤ s T := by
  rcases eq_or_lt_of_le hT.1 with rfl | hlt
  · exact hs₀
  · let φ : ℝ → ℝ := fun u ↦ s u * Real.exp (u / τ_s)
    have hdφ : ∀ u ∈ Set.Icc t₀ T, HasDerivAt φ ((r u / τ_s) * Real.exp (u / τ_s)) u := by
      intro u hu
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / τ_s))
          (Real.exp (u / τ_s) * (1 / τ_s)) u := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (u / τ_s)).comp u ((hasDerivAt_id u).div_const τ_s)
      convert (hsol u ⟨hu.1, hu.2.trans_lt hT.2⟩).2.2.mul hexp using 1
      field_simp [hτ.ne']; ring
    have hmono : MonotoneOn φ (Set.Icc t₀ T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T)
        (fun u hu ↦ (HasDerivAt.continuousAt (hdφ u hu)).continuousWithinAt)
        (fun u hu ↦
          (HasDerivAt.differentiableAt (hdφ u (interior_subset hu))).differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [(hdφ u (Ioo_subset_Icc_self hu)).deriv]
      have hru : 0 ≤ r u := hr_nonneg u ⟨hu.1.le, hu.2⟩
      positivity
    have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    exact nonneg_of_mul_nonneg_left
      ((show 0 ≤ φ t₀ by dsimp only [φ]; positivity).trans hle) (Real.exp_pos (T / τ_s))

private theorem unifiedMPRSol_forward_invariant_pos
    {c_r Δ J tildeGamma τ_s ηBar A ε t₀ t₁ : ℝ} {r v s : ℝ → ℝ}
    (hΔ : 0 < Δ) (htg : 0 ≤ tildeGamma) (hτ : 0 < τ_s) (hr₀ : 0 < r t₀) (hs₀ : 0 ≤ s t₀)
    (hsol : IsUnifiedMPRSol c_r Δ J tildeGamma τ_s ηBar A ε r v s (Set.Ico t₀ t₁)) :
    ∀ t ∈ Set.Ico t₀ t₁, 0 < r t ∧ 0 ≤ s t := by
  have hr_pos : ∀ t ∈ Set.Ico t₀ t₁, 0 < r t := by
    by_contra hnot; push Not at hnot
    obtain ⟨t, ht, hrt⟩ := hnot
    let E : Set ℝ := {u ∈ Set.Icc t₀ t | r u ≤ 0}
    have hE_bdd : BddBelow E := ⟨t₀, fun _ hx ↦ hx.1.1⟩
    have hcont_r : ContinuousOn r (Set.Icc t₀ t) := fun u hu ↦
      (HasDerivAt.continuousAt (hsol u ⟨hu.1, hu.2.trans_lt ht.2⟩).1).continuousWithinAt
    let tstar : ℝ := sInf E
    have htstar_mem : tstar ∈ E :=
      (hcont_r.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
        ⟨t, ⟨ht.1, le_rfl⟩, hrt⟩ hE_bdd
    have htstar_ico : tstar ∈ Set.Ico t₀ t₁ :=
      ⟨htstar_mem.1.1, htstar_mem.1.2.trans_lt ht.2⟩
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h ↦ by
      linarith [h ▸ htstar_mem.2]
    have hr_before : ∀ u ∈ Set.Ico t₀ tstar, 0 < r u := by
      intro u hu; by_contra hle; push Not at hle
      exact (not_le_of_gt hu.2)
        (csInf_le hE_bdd ⟨⟨hu.1, hu.2.le.trans htstar_mem.1.2⟩, hle⟩)
    have hs_tstar : 0 ≤ s tstar :=
      s_nonneg_of_r_nonneg hτ hs₀ hsol htstar_ico fun u hu ↦ (hr_before u hu).le
    have hr_ge : 0 ≤ r tstar :=
      ge_of_tendsto ((HasDerivAt.continuousAt
        (hsol tstar htstar_ico).1).tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_lt)
          fun u hu ↦ (hr_before u ⟨hu.1.le, hu.2⟩).le)
    have hr_eq : r tstar = 0 := le_antisymm htstar_mem.2 hr_ge
    have hdr := (hsol tstar htstar_ico).1
    rw [hr_eq, mul_zero, zero_mul, add_zero] at hdr
    have hd_pos : 0 < Δ / Real.pi + tildeGamma * s tstar := by positivity [Real.pi_pos]
    have hd_le : Δ / Real.pi + tildeGamma * s tstar ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdr).mono_left
        (nhdsLT_le_nhdsNE (a := tstar))) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with u hu
      rw [slope_def_field, hr_eq, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (hr_before u ⟨hu.1.le, hu.2⟩).le (sub_nonpos.mpr hu.2.le)
    linarith
  exact fun t ht ↦ ⟨hr_pos t ht,
    s_nonneg_of_r_nonneg hτ hs₀ hsol ht fun u hu ↦ (hr_pos u ⟨hu.1, hu.2.trans ht.2⟩).le⟩

/-! ### 1. Generalized Single-Population Mean-Field ODE (`IsGeneralQIFMeanFieldSol`) -/

private lemma isGeneralQIFMeanFieldSol_iff_unified
    (Δ J Γ g a τ_s ηBar A ε : ℝ) (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s S ↔
      IsUnifiedMPRSol (Real.pi ^ 2) Δ (J + g * Real.log a)
        (Γ / Real.pi - g) τ_s ηBar A ε r v s S := by
  rw [isGeneralQIFMeanFieldSol_iff]; rfl

/-- Local initial-value existence and uniqueness for the generalized single-population QIF
mean-field ODE system (`eq:oasgen`, `ade_excitability.tex`, lines 891–898). -/
theorem existsUnique_isGeneralQIFMeanFieldSol_local
    (Δ J Γ g a τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  simpa only [isGeneralQIFMeanFieldSol_iff_unified] using
    existsUnique_unifiedMPRSol_local (Real.pi ^ 2) Δ (J + g * Real.log a)
      (Γ / Real.pi - g) τ_s ηBar A ε t₀ r₀ v₀ s₀

/-- Forward invariance of `{r > 0, s ≥ 0}` on `[t₀, t₁)` for the generalized single-population
QIF mean-field ODE when `Δ > 0`, `Γ / π - g ≥ 0`, and `τ_s > 0`. -/
theorem isGeneralQIFMeanFieldSol_forward_invariant_pos
    {Δ J Γ g a τ_s ηBar A ε t₀ t₁ : ℝ} {r v s : ℝ → ℝ}
    (hΔ : 0 < Δ) (hΓg : 0 ≤ Γ / Real.pi - g) (hτ : 0 < τ_s)
    (hr₀ : 0 < r t₀) (hs₀ : 0 ≤ s t₀)
    (hsol : IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s
      (Set.Ico t₀ t₁)) :
    ∀ t ∈ Set.Ico t₀ t₁, 0 < r t ∧ 0 ≤ s t :=
  unifiedMPRSol_forward_invariant_pos hΔ hΓg hτ hr₀ hs₀
    ((isGeneralQIFMeanFieldSol_iff_unified Δ J Γ g a τ_s ηBar A ε r v s
      (Set.Ico t₀ t₁)).mp hsol)

/-- Local initial-value existence, uniqueness, and forward `{r > 0, s ≥ 0}` invariance on
`[t₀, t₀ + δ)` for the generalized single-population QIF mean-field ODE (`eq:oasgen`). -/
theorem existsUnique_isGeneralQIFMeanFieldSol_pos_local
    (Δ J Γ g a τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ)
    (hΔ : 0 < Δ) (hΓg : 0 ≤ Γ / Real.pi - g) (hτ : 0 < τ_s)
    (hr₀ : 0 < r₀) (hs₀ : 0 ≤ s₀) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Set.Ico t₀ (t₀ + δ), 0 < r t ∧ 0 ≤ s t) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, huniq⟩ :=
    existsUnique_isGeneralQIFMeanFieldSol_local Δ J Γ g a τ_s ηBar A ε t₀ r₀ v₀ s₀
  have hsol_ico : IsGeneralQIFMeanFieldSol Δ J Γ g a τ_s ηBar A ε r v s
      (Set.Ico t₀ (t₀ + δ)) := by
    rw [isGeneralQIFMeanFieldSol_iff] at hsol ⊢
    exact fun t ht ↦ hsol t ⟨by linarith [ht.1], ht.2⟩
  exact ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol,
    isGeneralQIFMeanFieldSol_forward_invariant_pos hΔ hΓg hτ
      (hr0.symm ▸ hr₀) (hs0.symm ▸ hs₀) hsol_ico, huniq⟩

private lemma isReducedGeneralQIFSol_iff_unified
    (Δ tildeGamma tildeJ τ_s ηBar A ε : ℝ) (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r v s S ↔
      IsUnifiedMPRSol (Real.pi ^ 2) Δ tildeJ tildeGamma τ_s ηBar A ε r v s S := by
  simp only [isReducedGeneralQIFSol_iff, IsUnifiedMPRSol,
    show ∀ x y z : ℝ, x + y + z = x + z + y by intro x y z; ring]

/-- Forward invariance of `{r > 0, s ≥ 0}` on `[t₀, t₁)` for the rewritten generalized
single-population QIF mean-field ODE (`eq:meanFieldGen`) when `Δ > 0`, `tildeGamma ≥ 0`, and
`τ_s > 0`. -/
theorem isReducedGeneralQIFSol_forward_invariant_pos
    {Δ tildeGamma tildeJ τ_s ηBar A ε t₀ t₁ : ℝ} {r v s : ℝ → ℝ}
    (hΔ : 0 < Δ) (htg : 0 ≤ tildeGamma) (hτ : 0 < τ_s)
    (hr₀ : 0 < r t₀) (hs₀ : 0 ≤ s t₀)
    (hsol : IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r v s
      (Set.Ico t₀ t₁)) :
    ∀ t ∈ Set.Ico t₀ t₁, 0 < r t ∧ 0 ≤ s t :=
  unifiedMPRSol_forward_invariant_pos hΔ htg hτ hr₀ hs₀
    ((isReducedGeneralQIFSol_iff_unified Δ tildeGamma tildeJ τ_s ηBar A ε r v s
      (Set.Ico t₀ t₁)).mp hsol)

/-- Unconditional local initial-value existence and uniqueness for the rewritten generalized
single-population QIF mean-field system (`eq:meanFieldGen`, `ade_excitability.tex`,
lines 936–942). -/
theorem exists_isReducedGeneralQIFSol_local
    (Δ tildeGamma tildeJ τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  simpa only [isReducedGeneralQIFSol_iff_unified] using
    existsUnique_unifiedMPRSol_local (Real.pi ^ 2) Δ tildeJ tildeGamma τ_s ηBar A ε t₀ r₀ v₀ s₀

/-- Local initial-value existence and uniqueness for the rewritten generalized single-population
QIF mean-field system (`eq:meanFieldGen`, `ade_excitability.tex`, lines 936–942). -/
theorem existsUnique_isReducedGeneralQIFSol_local
    (Δ tildeGamma tildeJ τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsReducedGeneralQIFSol Δ tildeGamma tildeJ τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) :=
  exists_isReducedGeneralQIFSol_local Δ tildeGamma tildeJ τ_s ηBar A ε t₀ r₀ v₀ s₀

/-- Unconditional local IVP corollaries for the four nonzero-`τ_s` special cases of `eq:oasgen`
(`generalQIF_case2_hetero_coupling`, `generalQIF_case3_synaptic_filter`,
`generalQIF_case4_electrical_symmetric`, `generalQIF_case5_electrical_asymmetric`). -/
theorem exists_generalQIF_cases_local
    (Δ J Γ g a τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) (hτ : τ_s ≠ 0) :
    (∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsReducedGeneralQIFSol Δ (Γ / Real.pi) J τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) ∧
    (∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsMPRMeanFieldSol (Real.pi ^ 2) Δ J τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) ∧
    (∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsReducedGeneralQIFSol Δ (-g) J τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) ∧
    (∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsReducedGeneralQIFSol Δ (-g) (J + g * Real.log a) τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) := by
  have mkCase : ∀ {P : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Set ℝ → Prop} (Γ' g' a' : ℝ),
      (∀ {r v s S}, IsGeneralQIFMeanFieldSol Δ J Γ' g' a' τ_s ηBar A ε r v s S →
        P r v s S ∧ ∀ t ∈ S, ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t) →
      ∃ δ > 0, ∃ r v s : ℝ → ℝ,
        r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧ P r v s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∃ s' : ℝ, HasDerivAt s s' t ∧ τ_s * s' = -s t + r t := by
    intro P Γ' g' a' hconv
    obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, -⟩ :=
      existsUnique_isGeneralQIFMeanFieldSol_local Δ J Γ' g' a' τ_s ηBar A ε t₀ r₀ v₀ s₀
    obtain ⟨hP, hmul⟩ := hconv hsol
    exact ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hP, hmul⟩
  exact ⟨mkCase Γ 0 a (generalQIF_case2_hetero_coupling hτ),
    mkCase 0 0 a (generalQIF_case3_synaptic_filter hτ),
    mkCase 0 g 1 (generalQIF_case4_electrical_symmetric hτ),
    mkCase 0 g a (generalQIF_case5_electrical_asymmetric hτ)⟩

/-- Local initial-value existence for the 2D instantaneous-synapse MPR mean-field ODE
(`generalQIF_case1_mpr_instantaneous`, `ade_excitability.tex`, lines 904–908). -/
theorem exists_generalQIF_case1_mpr_instantaneous_local
    (Δ J ηBar A ε t₀ r₀ v₀ : ℝ) :
    ∃ δ > 0, ∃ r v : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        HasDerivAt r (Δ / Real.pi + 2 * r t * v t) t ∧
        HasDerivAt v (v t ^ 2 - Real.pi ^ 2 * r t ^ 2 + J * r t +
          ηBar + slowForcing A ε t) t := by
  let F : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun x ↦
    (1, Δ / Real.pi + 2 * x.2.1 * x.2.2.1,
     x.2.2.1 ^ 2 - Real.pi ^ 2 * x.2.1 ^ 2 + J * x.2.1 + ηBar + slowForcing A ε x.1, 0)
  have hF : ContDiff ℝ 1 F := by
    have hx1 : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.1) := contDiff_fst
    have hxr : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
    have hxv : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hforce : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ ↦ slowForcing A ε x.1) := by
      simp only [slowForcing_def]
      exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx1))
    exact contDiff_const.prodMk (((contDiff_const.add ((contDiff_const.mul hxr).mul hxv)).prodMk
      (((((hxv.pow 2).sub (contDiff_const.mul (hxr.pow 2))).add (contDiff_const.mul hxr)).add
        contDiff_const).add hforce |>.prodMk contDiff_const)))
  obtain ⟨δ, hδ, γ, hγ0, hγ_sol, -⟩ :=
    existsUnique_shiftedAutonomousODE_local hF t₀ (t₀, r₀, v₀, 0)
  have hγ_time : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), (γ t).1 = t := fun t ht ↦
    eq_of_hasDerivAt_one_Ioo (by simp [hγ0])
      (fun u hu ↦ (hasDerivAt_prod4_proj (hγ_sol u hu)).1) ht
  refine ⟨δ, hδ, fun t ↦ (γ t).2.1, fun t ↦ (γ t).2.2.1,
    by simp [hγ0], by simp [hγ0], generalQIF_case1_mpr_instantaneous (a := 1) fun t ht ↦ ?_⟩
  have hproj := hasDerivAt_prod4_proj (hγ_sol t ht)
  have htime_eq : (γ t).1 = t := hγ_time t ht
  exact ⟨by simpa [F, htime_eq] using hproj.2.1, by simpa [F, htime_eq] using hproj.2.2.1⟩

/-! ### 2. MPR Mean-Field ODE and Fast/Slow Autonomous Extensions -/

private lemma isMPRMeanFieldSol_iff_unified
    (c_r Δ J τ_s ηBar A ε : ℝ) (r v s : ℝ → ℝ) (S : Set ℝ) :
    IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s S ↔
      IsUnifiedMPRSol c_r Δ J 0 τ_s ηBar A ε r v s S := by
  simp only [isMPRMeanFieldSol_iff, IsUnifiedMPRSol, zero_mul, add_zero]

/-- Local initial-value existence and uniqueness for the Montbrió–Pazó–Roxin (MPR) mean-field
ODE system (`eq:oas`, `ade_excitability.tex`, lines 498–505). -/
theorem existsUnique_isMPRMeanFieldSol_local
    (c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  simpa only [isMPRMeanFieldSol_iff_unified] using
    existsUnique_unifiedMPRSol_local c_r Δ J 0 τ_s ηBar A ε t₀ r₀ v₀ s₀

/-- Forward invariance of `{r > 0, s ≥ 0}` on `[t₀, t₁)` for the MPR mean-field ODE when
`Δ > 0` and `τ_s > 0`. -/
theorem isMPRMeanFieldSol_forward_invariant_pos
    {c_r Δ J τ_s ηBar A ε t₀ t₁ : ℝ} {r v s : ℝ → ℝ}
    (hΔ : 0 < Δ) (hτ : 0 < τ_s) (hr₀ : 0 < r t₀) (hs₀ : 0 ≤ s t₀)
    (hsol : IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s (Set.Ico t₀ t₁)) :
    ∀ t ∈ Set.Ico t₀ t₁, 0 < r t ∧ 0 ≤ s t :=
  unifiedMPRSol_forward_invariant_pos hΔ le_rfl hτ hr₀ hs₀
    ((isMPRMeanFieldSol_iff_unified c_r Δ J τ_s ηBar A ε r v s (Set.Ico t₀ t₁)).mp hsol)

/-- Local initial-value existence, uniqueness, and forward `{r > 0, s ≥ 0}` invariance on
`[t₀, t₀ + δ)` for the Montbrió–Pazó–Roxin (MPR) mean-field ODE (`eq:oas`). -/
theorem existsUnique_isMPRMeanFieldSol_pos_local
    (c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ)
    (hΔ : 0 < Δ) (hτ : 0 < τ_s) (hr₀ : 0 < r₀) (hs₀ : 0 ≤ s₀) :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Set.Ico t₀ (t₀ + δ), 0 < r t ∧ 0 ≤ s t) ∧
      ∀ r' v' s' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ →
        IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r' v' s'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, huniq⟩ :=
    existsUnique_isMPRMeanFieldSol_local c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀
  have hsol_ico : IsMPRMeanFieldSol c_r Δ J τ_s ηBar A ε r v s (Set.Ico t₀ (t₀ + δ)) := by
    rw [isMPRMeanFieldSol_iff] at hsol ⊢
    exact fun t ht ↦ hsol t ⟨by linarith [ht.1], ht.2⟩
  exact ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol,
    isMPRMeanFieldSol_forward_invariant_pos hΔ hτ
      (hr0.symm ▸ hr₀) (hs0.symm ▸ hs₀) hsol_ico, huniq⟩

/-- Equivalence between `IsSlowExtendedMPRSol` and the multiplicative slow-fast equations
(`eq:meanFieldExt`, `ade_excitability.tex`, lines 659–667) when `ε ≠ 0`:
`ε * r' = Δ / π + 2 * r * v`, `ε * v' = v^2 - c_r * r^2 + J * s + K`,
`ε * s' = (-s + r) / τ_s`, `K' = Q`, `Q' = -(K - ηBar)`. -/
theorem isSlowExtendedMPRSol_iff_mul {c_r Δ J τ_s ηBar ε : ℝ} (hε : ε ≠ 0)
    (r v s K Q : ℝ → ℝ) (S : Set ℝ) :
    IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q S ↔
      ∀ τ ∈ S,
        (∃ r' : ℝ, HasDerivAt r r' τ ∧ ε * r' = Δ / Real.pi + 2 * r τ * v τ) ∧
        (∃ v' : ℝ, HasDerivAt v v' τ ∧
          ε * v' = v τ ^ 2 - c_r * r τ ^ 2 + J * s τ + K τ) ∧
        (∃ s' : ℝ, HasDerivAt s s' τ ∧ ε * s' = (-s τ + r τ) / τ_s) ∧
        HasDerivAt K (Q τ) τ ∧
        HasDerivAt Q (-(K τ - ηBar)) τ := by
  rw [isSlowExtendedMPRSol_iff]
  constructor
  · intro h τ hτ
    obtain ⟨hdr, hdv, hds, hdK, hdQ⟩ := h τ hτ
    exact ⟨⟨_, hdr, mul_div_cancel₀ _ hε⟩, ⟨_, hdv, mul_div_cancel₀ _ hε⟩,
      ⟨_, hds, mul_div_cancel₀ _ hε⟩, hdK, hdQ⟩
  · intro h τ hτ
    obtain ⟨⟨r', hdr, hr'⟩, ⟨v', hdv, hv'⟩, ⟨s', hds, hs'⟩, hdK, hdQ⟩ := h τ hτ
    exact ⟨((eq_div_iff hε).mpr (mul_comm ε r' ▸ hr')) ▸ hdr,
      ((eq_div_iff hε).mpr (mul_comm ε v' ▸ hv')) ▸ hdv,
      ((eq_div_iff hε).mpr (mul_comm ε s' ▸ hs')) ▸ hds, hdK, hdQ⟩

/-- Local slow-time rescaling (`τ = ε * t`, `ε ≠ 0`) mapping any fast-time extended MPR solution
on `(t₀ - δ, t₀ + δ)` to a slow-time solution on `(ε * t₀ - |ε| * δ, ε * t₀ + |ε| * δ)`. -/
theorem isSlowExtendedMPRSol_of_fast_Ioo {c_r Δ J τ_s ηBar ε t₀ δ : ℝ} (hε : ε ≠ 0)
    {r v s K Q : ℝ → ℝ}
    (h : IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q (Set.Ioo (t₀ - δ) (t₀ + δ))) :
    IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε
      (fun τ ↦ r (τ / ε)) (fun τ ↦ v (τ / ε)) (fun τ ↦ s (τ / ε))
      (fun τ ↦ K (τ / ε)) (fun τ ↦ Q (τ / ε))
      (Set.Ioo (ε * t₀ - |ε| * δ) (ε * t₀ + |ε| * δ)) := by
  rw [isFastExtendedMPRSol_iff] at h
  rw [isSlowExtendedMPRSol_iff]
  intro τ hτ
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  have h1 : |τ / ε - t₀| < δ := by
    rw [show τ / ε - t₀ = (τ - ε * t₀) / ε by field_simp [hε], abs_div, div_lt_iff₀ habs_pos]
    simpa [mul_comm] using abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨hdr, hdv, hds, hdK, hdQ⟩ := h (τ / ε)
    ⟨by linarith [(abs_sub_lt_iff.mp h1).2], by linarith [(abs_sub_lt_iff.mp h1).1]⟩
  have hlin : HasDerivAt (fun u : ℝ ↦ u / ε) (1 / ε) τ := by
    simpa using (hasDerivAt_id τ).div_const ε
  exact ⟨by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hdr.comp τ hlin,
    by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hdv.comp τ hlin,
    by simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hds.comp τ hlin,
    (hdK.comp τ hlin).congr_deriv (by field_simp [hε]),
    (hdQ.comp τ hlin).congr_deriv (by field_simp [hε])⟩

/-- Unconditional local initial-value existence for the autonomous 5D fast-time extended MPR
system (`eq:oas` coupled with `eq:forcing`, `ade_excitability.tex`, lines 645–650). -/
theorem exists_isFastExtendedMPRSol_local
    (c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧
      K t₀ = ηBar + slowForcing A ε t₀ ∧ Q t₀ = A * Real.cos (ε * t₀) ∧
      IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q
        (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, -⟩ :=
    existsUnique_isMPRMeanFieldSol_local c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀
  exact ⟨δ, hδ, r, v, s, fun t ↦ ηBar + slowForcing A ε t, fun t ↦ A * Real.cos (ε * t),
    hr0, hv0, hs0, rfl, rfl, isFastExtendedMPRSol_of_nonautonomous hsol⟩

/-- Unconditional local initial-value existence for the slow-time (`τ = ε * t`, `ε ≠ 0`)
rescaled 5D extended MPR system (`eq:meanFieldExt`, `ade_excitability.tex`, lines 659–667). -/
theorem exists_isSlowExtendedMPRSol_local
    (c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀ : ℝ) (hε : ε ≠ 0) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r (ε * t₀) = r₀ ∧ v (ε * t₀) = v₀ ∧ s (ε * t₀) = s₀ ∧
      K (ε * t₀) = ηBar + slowForcing A ε t₀ ∧
      Q (ε * t₀) = A * Real.cos (ε * t₀) ∧
      IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q
        (Set.Ioo (ε * t₀ - δ) (ε * t₀ + δ)) := by
  obtain ⟨δf, hδf, rf, vf, sf, Kf, Qf, hrf0, hvf0, hsf0, hKf0, hQf0, hfast⟩ :=
    exists_isFastExtendedMPRSol_local c_r Δ J τ_s ηBar A ε t₀ r₀ v₀ s₀
  exact ⟨|ε| * δf, mul_pos (abs_pos.mpr hε) hδf,
    fun τ ↦ rf (τ / ε), fun τ ↦ vf (τ / ε), fun τ ↦ sf (τ / ε),
    fun τ ↦ Kf (τ / ε), fun τ ↦ Qf (τ / ε),
    by simp [mul_div_cancel_left₀ _ hε, hrf0], by simp [mul_div_cancel_left₀ _ hε, hvf0],
    by simp [mul_div_cancel_left₀ _ hε, hsf0], by simp [mul_div_cancel_left₀ _ hε, hKf0],
    by simp [mul_div_cancel_left₀ _ hε, hQf0], isSlowExtendedMPRSol_of_fast_Ioo hε hfast⟩

/-- Local initial-value existence and uniqueness for the autonomous 5D fast-time extended MPR
system (`eq:oas` coupled with `eq:forcing`, `ade_excitability.tex`, lines 645–650) with arbitrary
initial state `(r₀, v₀, s₀, K₀, Q₀)`. -/
theorem existsUnique_isFastExtendedMPRSol_local
    (c_r Δ J τ_s ηBar ε t₀ r₀ v₀ s₀ K₀ Q₀ : ℝ) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧ K t₀ = K₀ ∧ Q t₀ = Q₀ ∧
      IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' K' Q' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ → K' t₀ = K₀ → Q' t₀ = Q₀ →
        IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r' v' s' K' Q'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn K' K (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  let F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun x ↦
    (Δ / Real.pi + 2 * x.1 * x.2.1,
     x.2.1 ^ 2 - c_r * x.1 ^ 2 + J * x.2.2.1 + x.2.2.2.1,
     (-x.2.2.1 + x.1) / τ_s,
     ε * x.2.2.2.2,
     -ε * (x.2.2.2.1 - ηBar))
  have hF : ContDiff ℝ 1 F := by
    have hr : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.1) := contDiff_fst
    have hv : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
    have hs : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hK : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hQ : ContDiff ℝ 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ ↦ x.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    exact (contDiff_const.add ((contDiff_const.mul hr).mul hv)).prodMk
      (((((hv.pow 2).sub (contDiff_const.mul (hr.pow 2))).add
        (contDiff_const.mul hs)).add hK).prodMk
        (((hs.neg.add hr).div_const τ_s).prodMk
          ((contDiff_const.mul hQ).prodMk (contDiff_const.mul (hK.sub contDiff_const)))))
  obtain ⟨δ, hδ, γ, hγ0, hγ_sol, huniq⟩ :=
    existsUnique_shiftedAutonomousODE_local hF t₀ (r₀, v₀, s₀, K₀, Q₀)
  let r : ℝ → ℝ := fun t ↦ (γ t).1
  let v : ℝ → ℝ := fun t ↦ (γ t).2.1
  let s : ℝ → ℝ := fun t ↦ (γ t).2.2.1
  let K : ℝ → ℝ := fun t ↦ (γ t).2.2.2.1
  let Q : ℝ → ℝ := fun t ↦ (γ t).2.2.2.2
  refine ⟨δ, hδ, r, v, s, K, Q, by simp [r, hγ0], by simp [v, hγ0], by simp [s, hγ0],
    by simp [K, hγ0], by simp [Q, hγ0], ?_, ?_⟩
  · rw [isFastExtendedMPRSol_iff]; intro t ht
    have hcomp := hγ_sol t ht
    have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hcomp
    have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
    have h4 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h3
    dsimp only [r, v, s, K, Q, F]
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hcomp,
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2,
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h3,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h4,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h4⟩
  · intro r' v' s' K' Q' hr'0 hv'0 hs'0 hK'0 hQ'0 hsol'
    rw [isFastExtendedMPRSol_iff] at hsol'
    let η : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦ (r' t, v' t, s' t, K' t, Q' t)
    have hη_sol : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), HasDerivAt η (F (η t)) t := by
      intro t ht
      obtain ⟨hdr', hdv', hds', hdK', hdQ'⟩ := hsol' t ht
      simpa [η, F] using hdr'.prodMk (hdv'.prodMk (hds'.prodMk (hdK'.prodMk hdQ')))
    have heq := huniq η (by simp [η, hr'0, hv'0, hs'0, hK'0, hQ'0]) hη_sol
    have hval : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        r' t = r t ∧ v' t = v t ∧ s' t = s t ∧ K' t = K t ∧ Q' t = Q t := fun t ht ↦ by
      simpa [η, r, v, s, K, Q, Prod.ext_iff] using heq ht
    exact ⟨fun t ht ↦ (hval t ht).1, fun t ht ↦ (hval t ht).2.1, fun t ht ↦ (hval t ht).2.2.1,
      fun t ht ↦ (hval t ht).2.2.2.1, fun t ht ↦ (hval t ht).2.2.2.2⟩

/-- Local initial-value existence and uniqueness for the slow-time rescaled 5D extended MPR
system (`eq:meanFieldExt`, `ade_excitability.tex`, lines 659–667) with `ε ≠ 0` and arbitrary
initial state `(r₀, v₀, s₀, K₀, Q₀)`, proved via time rescaling `t = τ / ε`. -/
theorem existsUnique_isSlowExtendedMPRSol_local
    (c_r Δ J τ_s ηBar ε t₀ r₀ v₀ s₀ K₀ Q₀ : ℝ) (hε : ε ≠ 0) :
    ∃ δ > 0, ∃ r v s K Q : ℝ → ℝ,
      r t₀ = r₀ ∧ v t₀ = v₀ ∧ s t₀ = s₀ ∧ K t₀ = K₀ ∧ Q t₀ = Q₀ ∧
      IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q
        (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ r' v' s' K' Q' : ℝ → ℝ,
        r' t₀ = r₀ → v' t₀ = v₀ → s' t₀ = s₀ → K' t₀ = K₀ → Q' t₀ = Q₀ →
        IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r' v' s' K' Q'
          (Set.Ioo (t₀ - δ) (t₀ + δ)) →
        Set.EqOn r' r (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn v' v (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn s' s (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn K' K (Set.Ioo (t₀ - δ) (t₀ + δ)) ∧
        Set.EqOn Q' Q (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨δf, hδf, rf, vf, sf, Kf, Qf, hrf0, hvf0, hsf0, hKf0, hQf0, hfast, huniq⟩ :=
    existsUnique_isFastExtendedMPRSol_local c_r Δ J τ_s ηBar ε (t₀ / ε) r₀ v₀ s₀ K₀ Q₀
  have habs_pos : 0 < |ε| := abs_pos.mpr hε
  have hslow := isSlowExtendedMPRSol_of_fast_Ioo hε hfast
  rw [mul_div_cancel₀ t₀ hε] at hslow
  refine ⟨|ε| * δf, mul_pos habs_pos hδf,
    fun τ ↦ rf (τ / ε), fun τ ↦ vf (τ / ε), fun τ ↦ sf (τ / ε),
    fun τ ↦ Kf (τ / ε), fun τ ↦ Qf (τ / ε),
    hrf0, hvf0, hsf0, hKf0, hQf0, hslow, ?_⟩
  intro r' v' s' K' Q' hr'0 hv'0 hs'0 hK'0 hQ'0 hslow'
  rw [isSlowExtendedMPRSol_iff] at hslow'
  have hfast' : IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε
      (fun t ↦ r' (ε * t)) (fun t ↦ v' (ε * t)) (fun t ↦ s' (ε * t))
      (fun t ↦ K' (ε * t)) (fun t ↦ Q' (ε * t)) (Set.Ioo (t₀ / ε - δf) (t₀ / ε + δf)) := by
    rw [isFastExtendedMPRSol_iff]; intro t ht
    have h1 : |ε * t - t₀| < |ε| * δf := by
      rw [show ε * t - t₀ = ε * (t - t₀ / ε) by field_simp [hε], abs_mul]
      exact mul_lt_mul_of_pos_left
        (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩) habs_pos
    obtain ⟨hdr', hdv', hds', hdK', hdQ'⟩ := hslow' (ε * t)
      ⟨by linarith [(abs_sub_lt_iff.mp h1).2], by linarith [(abs_sub_lt_iff.mp h1).1]⟩
    have hlin : HasDerivAt (fun u : ℝ ↦ ε * u) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    exact ⟨(hdr'.comp t hlin).congr_deriv (div_mul_cancel₀ _ hε),
      (hdv'.comp t hlin).congr_deriv (div_mul_cancel₀ _ hε),
      (hds'.comp t hlin).congr_deriv (div_mul_cancel₀ _ hε),
      (hdK'.comp t hlin).congr_deriv (by ring),
      (hdQ'.comp t hlin).congr_deriv (by ring)⟩
  obtain ⟨her, hev, hes, heK, heQ⟩ := huniq _ _ _ _ _
    (by simpa [mul_div_cancel₀ t₀ hε] using hr'0)
    (by simpa [mul_div_cancel₀ t₀ hε] using hv'0)
    (by simpa [mul_div_cancel₀ t₀ hε] using hs'0)
    (by simpa [mul_div_cancel₀ t₀ hε] using hK'0)
    (by simpa [mul_div_cancel₀ t₀ hε] using hQ'0) hfast'
  have hmem : ∀ τ ∈ Set.Ioo (t₀ - |ε| * δf) (t₀ + |ε| * δf),
      τ / ε ∈ Set.Ioo (t₀ / ε - δf) (t₀ / ε + δf) := fun τ hτ ↦ by
    have h1 : |τ / ε - t₀ / ε| < δf := by
      rw [← sub_div, abs_div, div_lt_iff₀ habs_pos]
      simpa [mul_comm] using abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    exact ⟨by linarith [(abs_sub_lt_iff.mp h1).2], by linarith [(abs_sub_lt_iff.mp h1).1]⟩
  exact ⟨fun τ hτ ↦ by simpa [mul_div_cancel₀ τ hε] using her (hmem τ hτ),
    fun τ hτ ↦ by simpa [mul_div_cancel₀ τ hε] using hev (hmem τ hτ),
    fun τ hτ ↦ by simpa [mul_div_cancel₀ τ hε] using hes (hmem τ hτ),
    fun τ hτ ↦ by simpa [mul_div_cancel₀ τ hε] using heK (hmem τ hτ),
    fun τ hτ ↦ by simpa [mul_div_cancel₀ τ hε] using heQ (hmem τ hτ)⟩

/-- Global steady-state solution on `ℝ` for the fast-time autonomous 5D extended MPR system
(`IsFastExtendedMPRSol`) lying on the critical manifold `S_0` at `(v_*, r_*, s_*, K_*, 0)`
whenever `τ_s ≠ 0`, `v_* ≠ 0`, and `ηBar + ψ(v_*) = 0`. -/
theorem exists_isFastExtendedMPRSol_univ_of_critical
    {c_r Δ J τ_s ηBar ε v_star : ℝ}
    (hτ : τ_s ≠ 0) (hv : v_star ≠ 0) (hη : ηBar + mprPsi c_r Δ J v_star = 0) :
    ∃ r v s K Q : ℝ → ℝ,
      (∀ t : ℝ, InMPRCriticalManifold c_r Δ J (r t) (v t) (s t) (K t) ∧
        v t = v_star ∧ K t = ηBar ∧ Q t = 0) ∧
      IsFastExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q Set.univ := by
  let r_star : ℝ := -Δ / (2 * Real.pi * v_star)
  obtain ⟨hr0, hv0, hs0⟩ :=
    (mpr_critical_algebraic_iff (c_r := c_r) (Δ := Δ) (J := J) (r := r_star) (v := v_star)
      (s := r_star) (K := ηBar) hτ hv).mpr ⟨rfl, rfl, hη⟩
  refine ⟨fun _ ↦ r_star, fun _ ↦ v_star, fun _ ↦ r_star, fun _ ↦ ηBar, fun _ ↦ 0,
    fun _ ↦ ⟨(inMPRCriticalManifold_iff ..).mpr ⟨hv, rfl, rfl, hη⟩, rfl, rfl, rfl⟩, ?_⟩
  rw [isFastExtendedMPRSol_iff]; intro t _
  exact ⟨hr0.symm ▸ hasDerivAt_const t r_star, hv0.symm ▸ hasDerivAt_const t v_star,
    hs0.symm ▸ hasDerivAt_const t r_star,
    (mul_zero ε).symm ▸ hasDerivAt_const t ηBar,
    (by simp : -ε * (ηBar - ηBar) = 0).symm ▸ hasDerivAt_const t (0 : ℝ)⟩

/-- Global steady-state solution on `ℝ` for the slow-time rescaled 5D extended MPR system
(`IsSlowExtendedMPRSol`, `ε ≠ 0`) lying on the critical manifold `S_0` at
`(v_*, r_*, s_*, K_*, 0)`, obtained by instantiating `isSlowExtendedMPRSol_of_fast`. -/
theorem exists_isSlowExtendedMPRSol_univ_of_critical
    {c_r Δ J τ_s ηBar ε v_star : ℝ}
    (hτ : τ_s ≠ 0) (hv : v_star ≠ 0) (hη : ηBar + mprPsi c_r Δ J v_star = 0)
    (hε : ε ≠ 0) :
    ∃ r v s K Q : ℝ → ℝ,
      (∀ τ : ℝ, InMPRCriticalManifold c_r Δ J (r τ) (v τ) (s τ) (K τ) ∧
        v τ = v_star ∧ K τ = ηBar ∧ Q τ = 0) ∧
      IsSlowExtendedMPRSol c_r Δ J τ_s ηBar ε r v s K Q Set.univ := by
  obtain ⟨r, v, s, K, Q, hcrit, hfast⟩ :=
    exists_isFastExtendedMPRSol_univ_of_critical (ε := ε) hτ hv hη
  exact ⟨fun τ ↦ r (τ / ε), fun τ ↦ v (τ / ε), fun τ ↦ s (τ / ε),
    fun τ ↦ K (τ / ε), fun τ ↦ Q (τ / ε), fun τ ↦ hcrit (τ / ε),
    isSlowExtendedMPRSol_of_fast hε hfast⟩

/-! ### 3. Non-Equilibrium IVP Witnesses -/

private lemma exists_ne_of_hasDerivAt_ne_zero_Ioo {f : ℝ → ℝ} {δ d : ℝ} (hδ : 0 < δ)
    (hd : HasDerivAt f d 0) (hd0 : d ≠ 0) : ∃ t ∈ Set.Ioo (-δ) δ, f t ≠ f 0 := by
  by_contra hconst; push Not at hconst
  exact hd0 (hd.unique ((hasDerivAt_const 0 (f 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) hconst)))

/-- Explicit non-equilibrium benchmark witness (`c_r = π^2`, `Δ = 1`, `J = 15`, `τ_s = 1`,
`ηBar = -5`, `A = 1`, `ε = 1`) for `IsMPRMeanFieldSol` with `{r > 0, s ≥ 0}` forward invariance
and `r'(0) = 1 / π > 0`. -/
theorem exists_nonEquilibrium_mprMeanFieldSol :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r 0 = 1 ∧ v 0 = 0 ∧ s 0 = 0 ∧
      IsMPRMeanFieldSol (Real.pi ^ 2) 1 15 1 (-5) 1 1 r v s (Set.Ioo (-δ) δ) ∧
      (∀ t ∈ Set.Ico 0 δ, 0 < r t ∧ 0 ≤ s t) ∧
      ∃ t ∈ Set.Ioo (-δ) δ, r t ≠ r 0 := by
  obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, hpos, -⟩ :=
    existsUnique_isMPRMeanFieldSol_pos_local (Real.pi ^ 2) 1 15 1 (-5) 1 1 0 1 0 0
      one_pos one_pos one_pos le_rfl
  rw [zero_sub, zero_add] at hsol; rw [zero_add] at hpos
  refine ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, hpos, ?_⟩
  rw [isMPRMeanFieldSol_iff] at hsol
  have hdr0 := (hsol 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
  rw [hr0, hv0, mul_zero, add_zero] at hdr0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdr0 (one_div_ne_zero Real.pi_ne_zero)

/-- Explicit non-equilibrium benchmark witness (`Δ = 1`, `J = 15`, `Γ = π`, `g = 0`, `a = 1`,
`τ_s = 1`, `ηBar = -5`, `A = 1`, `ε = 1`) for `IsGeneralQIFMeanFieldSol` with `{r > 0, s ≥ 0}`
forward invariance and `r'(0) = 1 / π > 0`. -/
theorem exists_nonEquilibrium_generalQIFMeanFieldSol :
    ∃ δ > 0, ∃ r v s : ℝ → ℝ,
      r 0 = 1 ∧ v 0 = 0 ∧ s 0 = 0 ∧
      IsGeneralQIFMeanFieldSol 1 15 Real.pi 0 1 1 (-5) 1 1 r v s (Set.Ioo (-δ) δ) ∧
      (∀ t ∈ Set.Ico 0 δ, 0 < r t ∧ 0 ≤ s t) ∧
      ∃ t ∈ Set.Ioo (-δ) δ, r t ≠ r 0 := by
  have hΓg : 0 ≤ Real.pi / Real.pi - 0 := by
    rw [div_self Real.pi_ne_zero, sub_zero]
    exact zero_le_one
  obtain ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, hpos, -⟩ :=
    existsUnique_isGeneralQIFMeanFieldSol_pos_local 1 15 Real.pi 0 1 1 (-5) 1 1 0 1 0 0
      one_pos hΓg one_pos one_pos le_rfl
  rw [zero_sub, zero_add] at hsol; rw [zero_add] at hpos
  refine ⟨δ, hδ, r, v, s, hr0, hv0, hs0, hsol, hpos, ?_⟩
  rw [isGeneralQIFMeanFieldSol_iff] at hsol
  have hdr0 := (hsol 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1
  rw [hr0, hv0, hs0, mul_zero, add_zero, mul_zero, add_zero] at hdr0
  exact exists_ne_of_hasDerivAt_ne_zero_Ioo hδ hdr0 (one_div_ne_zero Real.pi_ne_zero)

end
end
end Papers.arxiv_2203_08634
