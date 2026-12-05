module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_07222.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Change of Variables and Constructive Speed-Reparametrization Toolkit

This module formalizes Proposition 4.2 (Section 4.2) and the constructive speed-reparametrization
toolkit for Section 4.3 of Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional
non autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».strictMonoOn_of_ac_ae_deriv_pos`,
  `Papers.«arxiv-2201.07222».endpoints_eq_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».setLIntegral_eq_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».preimage_null_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».aestronglyMeasurable_comp_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».integrableOn_iff_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».setIntegral_eq_of_ac_bijOn`,
  `Papers.«arxiv-2201.07222».prop_bernal`:
  monotonicity, null-set pullback, and Lebesgue/Bochner change of variables.
* `Papers.«arxiv-2201.07222».reparamFromLeft`, `Papers.«arxiv-2201.07222».reparamFromRight`,
  `Papers.«arxiv-2201.07222».reparamInvOn`,
  `Papers.«arxiv-2201.07222».lipschitzOnWith_comp_reparamInvOn`,
  `Papers.«arxiv-2201.07222».memW1pInterval_comp_reparamInvOn`,
  `Papers.«arxiv-2201.07222».ae_deriv_comp_reparamInvOn_apply`,
  `Papers.«arxiv-2201.07222».factoredEnergy_comp_reparamInvOn_eq`,
  `Papers.«arxiv-2201.07222».setIntegral_norm_deriv_comp_reparamInvOn_sub_rpow_eq`:
  initial/final-endpoint speed reparametrizations, Lipschitz/`W^{1,p}` regularity of `y ∘ ψ`,
  almost-everywhere chain rule, and energy/derivative integral identities for Section 4.3.

## Source correspondence

* Section 4.2 (`\label{prop:bernal}`): `prop_bernal`, `setLIntegral_eq_of_ac_bijOn`,
  `setIntegral_eq_of_ac_bijOn`, `ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn`,
  `aestronglyMeasurable_comp_of_ac_bijOn`, `integrableOn_iff_of_ac_bijOn`,
  `measure_image_eq_setLIntegral_deriv_of_ac_ae_deriv_pos`.
* Section 4.3 (Steps `ix`–`xii`, `xv`, `xviii`, Claim 1, final-endpoint Remark):
  `reparamFromLeft`, `reparamFromRight`, `reparamInvOn`, `lipschitzOnWith_comp_reparamInvOn`,
  `memW1pInterval_comp_reparamInvOn`, `ae_deriv_comp_reparamInvOn_apply`,
  `factoredEnergy_comp_reparamInvOn_eq`, `setIntegral_norm_deriv_comp_reparamInvOn_sub_rpow_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Monotonicity, Measure Pushforward, and Proposition 4.2 -/

section ChangeOfVariables

private lemma ac_sub_of_mem_Icc {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {t T a b : ℝ}
    (htT : t ≤ T) (ha : a ∈ Icc t T) (hb : b ∈ Icc t T) (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ t T) :
    AbsolutelyContinuousOnInterval γ a b :=
  hγ.mono (by rw [uIcc_of_le hab, uIcc_of_le htT]; exact Icc_subset_Icc ha.1 hb.2)

/-- An absolutely continuous function on `[t, T]` (`t ≤ T`) whose derivative is strictly positive
almost everywhere on `[t, T]` is strictly increasing on `[t, T]`. -/
theorem strictMonoOn_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ) :
    StrictMonoOn γ (Icc t T) := by
  intro a ha b hb hab
  have hγ_ab := ac_sub_of_mem_Icc htT ha hb hab.le hγ
  have hsub : γ b - γ a = ∫ τ in Icc a b, deriv γ τ := by
    rw [← hγ_ab.integral_deriv_eq_sub_of_finiteDimensional,
      intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  have hint : IntegrableOn (deriv γ) (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
      hγ_ab.intervalIntegrable_deriv_of_finiteDimensional
  have hpos_ab : ∀ᵐ τ ∂volume.restrict (Icc a b), 0 < deriv γ τ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.1 hb.2) hderiv
  have hsupp_compl : (volume.restrict (Icc a b)) (Function.support (deriv γ))ᶜ = 0 :=
    ae_iff.mp (hpos_ab.mono fun _ hτ ↦ Function.mem_support.mpr hτ.ne')
  have hsupp_pos : 0 < (volume.restrict (Icc a b)) (Function.support (deriv γ)) := by
    have hmeas : MeasurableSet (Function.support (deriv γ)) :=
      (measurable_deriv γ (measurableSet_singleton (0 : ℝ))).compl
    have hadd := measure_add_measure_compl (μ := volume.restrict (Icc a b)) hmeas
    rw [hsupp_compl, add_zero, Measure.restrict_apply_univ, Real.volume_Icc] at hadd
    exact hadd.symm ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith [(integral_pos_iff_support_of_nonneg_ae (hpos_ab.mono fun _ h ↦ h.le) hint).mpr
    hsupp_pos]

/-- Image of `[t, T]` under an absolutely continuous map with almost everywhere positive
derivative. -/
theorem image_Icc_eq_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ) :
    γ '' Icc t T = Icc (γ t) (γ T) := by
  have hmono := (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv).monotoneOn
  refine Subset.antisymm ?_ (intermediate_value_Icc htT (uIcc_of_le htT ▸ hγ.continuousOn))
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨hmono (left_mem_Icc.mpr htT) hτ hτ.1, hmono hτ (right_mem_Icc.mpr htT) hτ.2⟩

/-- Bijectivity of `γ` from `[t, T]` onto `[γ t, γ T]` when `γ` is absolutely continuous with
almost everywhere positive derivative. -/
theorem bijOn_Icc_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ) :
    BijOn γ (Icc t T) (Icc (γ t) (γ T)) := by
  have himg := image_Icc_eq_of_ac_ae_deriv_pos htT hγ hderiv
  exact ⟨mapsTo_iff_image_subset.mpr himg.subset,
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv).injOn, himg.superset⟩

/-- If `γ` is absolutely continuous on `[t, T]` (`t ≤ T`), maps `[t, T]` bijectively onto
`[t', T']` (`t' ≤ T'`), and satisfies `0 < deriv γ` a.e. on `[t, T]`, then `γ t = t'` and
`γ T = T'`. -/
theorem endpoints_eq_of_ac_bijOn {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ) :
    γ t = t' ∧ γ T = T' := by
  have hγtT := (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv).monotoneOn
    (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT) htT
  have himg : Icc (γ t) (γ T) = Icc t' T' :=
    (image_Icc_eq_of_ac_ae_deriv_pos htT hγ hderiv).symm.trans hbij.image_eq
  have h1 : γ t ∈ Icc t' T' := himg ▸ left_mem_Icc.mpr hγtT
  have h2 : t' ∈ Icc (γ t) (γ T) := himg.symm ▸ left_mem_Icc.mpr ht'T'
  have h3 : γ T ∈ Icc t' T' := himg ▸ right_mem_Icc.mpr hγtT
  have h4 : T' ∈ Icc (γ t) (γ T) := himg.symm ▸ right_mem_Icc.mpr ht'T'
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h3.2 h4.2⟩

/-- Global strictly increasing continuous extension of `γ : [t, T] → ℝ` by unit-slope rays outside
`[t, T]`. -/
private def extendStrictMonoIcc (γ : ℝ → ℝ) (t T x : ℝ) : ℝ :=
  if x < t then γ t + (x - t) else if T < x then γ T + (x - T) else γ x

private lemma extendStrictMonoIcc_of_mem {γ : ℝ → ℝ} {t T x : ℝ} (hx : x ∈ Icc t T) :
    extendStrictMonoIcc γ t T x = γ x := by
  simp only [extendStrictMonoIcc, not_lt.mpr hx.1, not_lt.mpr hx.2, ↓reduceIte]

private lemma extendStrictMonoIcc_of_le {γ : ℝ → ℝ} {t T x : ℝ} (htT : t ≤ T) (hx : x ≤ t) :
    extendStrictMonoIcc γ t T x = γ t + (x - t) := by
  rcases hx.lt_or_eq with hlt | rfl <;> simp [extendStrictMonoIcc, not_lt.mpr htT, *]

private lemma extendStrictMonoIcc_of_ge {γ : ℝ → ℝ} {t T x : ℝ} (htT : t ≤ T) (hx : T ≤ x) :
    extendStrictMonoIcc γ t T x = γ T + (x - T) := by
  rcases hx.lt_or_eq with hlt | rfl
  · simp [extendStrictMonoIcc, not_lt.mpr (htT.trans hlt.le), hlt]
  · simp [extendStrictMonoIcc, not_lt.mpr htT]

private lemma strictMono_extendStrictMonoIcc {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hmono : StrictMonoOn γ (Icc t T)) :
    StrictMono (extendStrictMonoIcc γ t T) := by
  intro x y hxy
  have hγtT := hmono.monotoneOn (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT) htT
  by_cases hyt : y ≤ t
  · rw [extendStrictMonoIcc_of_le htT (hxy.le.trans hyt), extendStrictMonoIcc_of_le htT hyt]
    linarith
  · push Not at hyt
    by_cases hxt : x ≤ t
    · rw [extendStrictMonoIcc_of_le htT hxt]
      by_cases hyT : y ≤ T
      · rw [extendStrictMonoIcc_of_mem ⟨hyt.le, hyT⟩]
        linarith [hmono (left_mem_Icc.mpr htT) ⟨hyt.le, hyT⟩ hyt]
      · push Not at hyT; rw [extendStrictMonoIcc_of_ge htT hyT.le]; linarith
    · push Not at hxt
      by_cases hyT : y ≤ T
      · rw [extendStrictMonoIcc_of_mem ⟨hxt.le, hxy.le.trans hyT⟩,
          extendStrictMonoIcc_of_mem ⟨hyt.le, hyT⟩]
        exact hmono ⟨hxt.le, hxy.le.trans hyT⟩ ⟨hyt.le, hyT⟩ hxy
      · push Not at hyT; rw [extendStrictMonoIcc_of_ge htT hyT.le]
        by_cases hxT : x ≤ T
        · rw [extendStrictMonoIcc_of_mem ⟨hxt.le, hxT⟩]
          linarith [hmono.monotoneOn ⟨hxt.le, hxT⟩ (right_mem_Icc.mpr htT) hxT]
        · push Not at hxT; rw [extendStrictMonoIcc_of_ge htT hxT.le]; linarith

private lemma surjective_extendStrictMonoIcc {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hcont : ContinuousOn γ (Icc t T)) :
    Function.Surjective (extendStrictMonoIcc γ t T) := by
  intro w
  by_cases hw1 : w ≤ γ t
  · exact ⟨t + (w - γ t), by rw [extendStrictMonoIcc_of_le htT (by linarith)]; ring⟩
  · push Not at hw1
    by_cases hw2 : γ T ≤ w
    · exact ⟨T + (w - γ T), by rw [extendStrictMonoIcc_of_ge htT (by linarith)]; ring⟩
    · push Not at hw2
      obtain ⟨x, hx, hγx⟩ := intermediate_value_Icc htT hcont ⟨hw1.le, hw2.le⟩
      exact ⟨x, (extendStrictMonoIcc_of_mem hx).trans hγx⟩

private lemma measurableEmbedding_extendStrictMonoIcc {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hcont : ContinuousOn γ (Icc t T)) (hmono : StrictMonoOn γ (Icc t T)) :
    MeasurableEmbedding (extendStrictMonoIcc γ t T) :=
  ((strictMono_extendStrictMonoIcc htT hmono).orderIsoOfSurjective _
    (surjective_extendStrictMonoIcc htT hcont)).toHomeomorph.measurableEmbedding

private lemma ae_restrict_mem_of_subset_measurable {E S : Set ℝ} (hS : MeasurableSet S)
    (hES : E ⊆ S) : ∀ᵐ τ ∂volume.restrict E, τ ∈ S := by
  rw [ae_iff]
  change (volume.restrict E) Sᶜ = 0
  rw [Measure.restrict_apply hS.compl]
  have hemp : Sᶜ ∩ E = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h1 (hES h2)
  simp [hemp]

private lemma ae_deriv_extendStrictMonoIcc_eq {γ : ℝ → ℝ} {t T : ℝ} {E : Set ℝ}
    (hE : E ⊆ Icc t T) :
    deriv (extendStrictMonoIcc γ t T) =ᵐ[volume.restrict E] deriv γ := by
  have hsub : {τ | deriv (extendStrictMonoIcc γ t T) τ ≠ deriv γ τ} ∩ E ⊆ ({t, T} : Set ℝ) := by
    intro τ ⟨hneq, hτE⟩
    have hτ := hE hτE
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hIoo : τ ∈ Ioo t T := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hnot.1),
      lt_of_le_of_ne hτ.2 hnot.2⟩
    have heq : extendStrictMonoIcc γ t T =ᶠ[𝓝 τ] γ := by
      filter_upwards [Ioo_mem_nhds hIoo.1 hIoo.2] with u hu
      exact extendStrictMonoIcc_of_mem (Ioo_subset_Icc_self hu)
    exact hneq heq.deriv_eq
  have hm : MeasurableSet {τ | deriv (extendStrictMonoIcc γ t T) τ ≠ deriv γ τ} :=
    (measurableSet_eq_fun (measurable_deriv _) (measurable_deriv _)).compl
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply hm]
  exact measure_mono_null hsub ((Set.toFinite ({t, T} : Set ℝ)).measure_zero volume)

private lemma ae_restrict_deriv_pos_of_subset {γ : ℝ → ℝ} {t T : ℝ} {E : Set ℝ}
    (hE : E ⊆ Icc t T) (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ) :
    ∀ᵐ τ ∂volume.restrict E, 0 < deriv γ τ := by
  have hm : MeasurableSet {τ | ¬ 0 < deriv γ τ} :=
    (measurableSet_lt measurable_const (measurable_deriv γ)).compl
  have h0 : volume ({τ | ¬ 0 < deriv γ τ} ∩ Icc t T) = 0 := by
    rw [← Measure.restrict_apply hm]; exact mem_ae_iff.mp hderiv
  rw [ae_iff, Measure.restrict_apply hm]
  exact measure_mono_null (inter_subset_inter_right _ hE) h0

private lemma map_extendStrictMonoIcc_withDensity_deriv {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc (γ t) (γ T)) :
    Measure.map (extendStrictMonoIcc γ t T)
      ((volume.restrict (Icc t T ∩ γ ⁻¹' A)).withDensity
        (fun τ ↦ ENNReal.ofReal (deriv γ τ))) = volume.restrict A := by
  let g := extendStrictMonoIcc γ t T
  have hmono := strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv
  have hcont : ContinuousOn γ (Icc t T) := uIcc_of_le htT ▸ hγ.continuousOn
  have hemb : MeasurableEmbedding g := measurableEmbedding_extendStrictMonoIcc htT hcont hmono
  have hg_eq : EqOn g γ (uIcc t T) := uIcc_of_le htT ▸ fun _ hx ↦ extendStrictMonoIcc_of_mem hx
  have hg_ac : AbsolutelyContinuousOnInterval g t T := hγ.congr hg_eq.symm
  have hg_mono : MonotoneOn g (Icc t T) :=
    (strictMono_extendStrictMonoIcc htT hmono).monotone.monotoneOn _
  have hgt : g t = γ t := extendStrictMonoIcc_of_mem (left_mem_Icc.mpr htT)
  have hgT : g T = γ T := extendStrictMonoIcc_of_mem (right_mem_Icc.mpr htT)
  have hmap_full := hg_ac.map_withDensity_deriv_of_monotoneOn htT hg_mono
  rw [hgt, hgT] at hmap_full
  have hfin : IsFiniteMeasure (volume.restrict (Icc t T)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Icc_lt_top⟩
  have hpre : g ⁻¹' A ∩ Icc t T = Icc t T ∩ γ ⁻¹' A := by
    ext τ; simp only [mem_inter_iff, mem_preimage, g]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, extendStrictMonoIcc_of_mem (γ := γ) h2 ▸ h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(extendStrictMonoIcc_of_mem (γ := γ) h1).symm ▸ h2, h1⟩⟩
  have hrestrict := congr_arg (fun μ : Measure ℝ ↦ μ.restrict A) hmap_full
  rw [Measure.restrict_restrict_of_subset hA, hemb.restrict_map,
    restrict_withDensity', Measure.restrict_restrict' measurableSet_Icc, hpre] at hrestrict
  have hd_eq : (fun τ ↦ ENNReal.ofReal (deriv g τ)) =ᵐ[volume.restrict (Icc t T ∩ γ ⁻¹' A)]
      (fun τ ↦ ENNReal.ofReal (deriv γ τ)) :=
    (ae_deriv_extendStrictMonoIcc_eq (γ := γ) inter_subset_left).mono fun τ hτ ↦ by
      dsimp [g]; rw [hτ]
  rwa [withDensity_congr_ae hd_eq] at hrestrict

/-- Lebesgue outer-integral (`lintegral`) change of variables along an absolutely continuous map
`γ` on `[t, T]` with almost everywhere positive derivative, for any subset
`A ⊆ Icc (γ t) (γ T)`. -/
theorem setLIntegral_eq_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc (γ t) (γ T)) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in A, f s =
      ∫⁻ τ in Icc t T ∩ γ ⁻¹' A, f (γ τ) * ENNReal.ofReal (deriv γ τ) := by
  have hemb := measurableEmbedding_extendStrictMonoIcc htT (uIcc_of_le htT ▸ hγ.continuousOn)
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)
  rw [← map_extendStrictMonoIcc_withDensity_deriv htT hγ hderiv hA, hemb.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_deriv γ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem_of_subset_measurable measurableSet_Icc inter_subset_left]
    with τ hτ
  simp [Pi.mul_apply, extendStrictMonoIcc_of_mem hτ, mul_comm]

/-- `lintegral` change of variables along an absolutely continuous bijection
`γ : [t, T] → [t', T']` with `0 < deriv γ` a.e. on `[t, T]`, for any `A ⊆ [t', T']`. -/
theorem setLIntegral_eq_of_ac_bijOn {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc t' T') (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in A, f s =
      ∫⁻ τ in Icc t T ∩ γ ⁻¹' A, f (γ τ) * ENNReal.ofReal (deriv γ τ) := by
  obtain ⟨rfl, rfl⟩ := endpoints_eq_of_ac_bijOn htT ht'T' hγ hbij hderiv
  exact setLIntegral_eq_of_ac_ae_deriv_pos htT hγ hderiv hA f

/-- Null-set pullback along an absolutely continuous bijection `γ : [t, T] → [t', T']` whose
derivative is strictly positive almost everywhere on `[t, T]`. -/
theorem preimage_null_of_ac_bijOn {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {N : Set ℝ} (hN_sub : N ⊆ Icc t' T') (hN_null : volume N = 0) :
    volume (Icc t T ∩ γ ⁻¹' N) = 0 := by
  have hlint : ∫⁻ τ in Icc t T ∩ γ ⁻¹' N, ENNReal.ofReal (deriv γ τ) = 0 := by
    have h := setLIntegral_eq_of_ac_bijOn htT ht'T' hγ hbij hderiv hN_sub 1
    simpa using h.symm.trans (by simp [hN_null])
  have hae0 :
      (fun τ ↦ ENNReal.ofReal (deriv γ τ)) =ᵐ[volume.restrict (Icc t T ∩ γ ⁻¹' N)] 0 :=
    (lintegral_eq_zero_iff (measurable_deriv γ).ennreal_ofReal).mp hlint
  have hfalse : ∀ᵐ _ ∂volume.restrict (Icc t T ∩ γ ⁻¹' N), False := by
    filter_upwards [hae0, ae_restrict_deriv_pos_of_subset inter_subset_left hderiv] with τ h0 hpos
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  rw [ae_iff] at hfalse
  simpa using hfalse

/-- Almost-everywhere equivalence between a subset `A ⊆ [t', T']` and its restricted preimage
`[t, T] ∩ γ ⁻¹' A` under an absolutely continuous bijection `γ : [t, T] → [t', T']` with
`0 < deriv γ` a.e. on `[t, T]`. -/
theorem ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn {γ : ℝ → ℝ} {t T t' T' : ℝ}
    (htT : t ≤ T) (ht'T' : t' ≤ T') (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc t' T') {P : ℝ → Prop} :
    (∀ᵐ s ∂volume.restrict A, P s) ↔
      (∀ᵐ τ ∂volume.restrict (Icc t T ∩ γ ⁻¹' A), P (γ τ)) := by
  obtain ⟨rfl, rfl⟩ := endpoints_eq_of_ac_bijOn htT ht'T' hγ hbij hderiv
  let E := Icc t T ∩ γ ⁻¹' A
  let d : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (deriv γ τ)
  have hemb := measurableEmbedding_extendStrictMonoIcc htT (uIcc_of_le htT ▸ hγ.continuousOn)
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)
  rw [← map_extendStrictMonoIcc_withDensity_deriv htT hγ hderiv hA, hemb.ae_map_iff]
  have hd_pos : ∀ᵐ τ ∂volume.restrict E, 0 < deriv γ τ :=
    ae_restrict_deriv_pos_of_subset inter_subset_left hderiv
  have hac_rev : volume.restrict E ≪ (volume.restrict E).withDensity d := by
    refine Measure.AbsolutelyContinuous.mk fun S _ hS ↦ ?_
    rw [withDensity_apply_eq_zero (measurable_deriv γ).ennreal_ofReal] at hS
    have hzero : (volume.restrict E) {τ | d τ = 0} = 0 := by
      simpa [d] using ae_iff.mp (hd_pos.mono fun _ hτ ↦ (ENNReal.ofReal_pos.mpr hτ).ne')
    have hcov : S ⊆ ({τ | ENNReal.ofReal (deriv γ τ) ≠ 0} ∩ S) ∪ {τ | d τ = 0} := fun τ hτ ↦
      if h : d τ = 0 then Or.inr h else Or.inl ⟨h, hτ⟩
    exact nonpos_iff_eq_zero.mp
      ((measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [hS, hzero, add_zero])))
  have hmem := ae_restrict_mem_of_subset_measurable measurableSet_Icc (E := E) inter_subset_left
  refine ⟨fun h ↦ ?_, fun h ↦ (withDensity_absolutelyContinuous (volume.restrict E) d).ae_le ?_⟩
  · filter_upwards [hac_rev.ae_le h, hmem] with τ hτ hτI
    rwa [extendStrictMonoIcc_of_mem hτI] at hτ
  · filter_upwards [h, hmem] with τ hτ hτI
    rwa [extendStrictMonoIcc_of_mem hτI]

/-- `AEStronglyMeasurable` pullback along an absolutely continuous bijection
`γ : [t, T] → [t', T']` with `0 < deriv γ` a.e. on `[t, T]`, for any `A ⊆ [t', T']`. -/
theorem aestronglyMeasurable_comp_of_ac_bijOn {E : Type*} [TopologicalSpace E]
    {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc t' T') {h : ℝ → E}
    (hh : AEStronglyMeasurable h (volume.restrict A)) :
    AEStronglyMeasurable (fun τ ↦ h (γ τ)) (volume.restrict (Icc t T ∩ γ ⁻¹' A)) := by
  let h₀ := hh.mk h
  have hh₀_sm : StronglyMeasurable h₀ := hh.stronglyMeasurable_mk
  have hh₀_ae : h =ᵐ[volume.restrict A] h₀ := hh.ae_eq_mk
  have hγ_meas := (measurableEmbedding_extendStrictMonoIcc htT
    (uIcc_of_le htT ▸ hγ.continuousOn)
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)).measurable
  have hae_comp : (fun τ ↦ h (γ τ)) =ᵐ[volume.restrict (Icc t T ∩ γ ⁻¹' A)]
      (fun τ ↦ h₀ (extendStrictMonoIcc γ t T τ)) := by
    have hae1 := (ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn htT ht'T' hγ hbij
      hderiv hA (P := fun s ↦ h s = h₀ s)).mp hh₀_ae
    filter_upwards [hae1,
      ae_restrict_mem_of_subset_measurable measurableSet_Icc inter_subset_left] with τ h1 hτ
    rw [extendStrictMonoIcc_of_mem hτ, h1]
  exact (hh₀_sm.comp_measurable hγ_meas).aestronglyMeasurable.congr hae_comp.symm

/-- Normed-space `IntegrableOn` equivalence along an absolutely continuous bijection
`γ : [t, T] → [t', T']` with `0 < deriv γ` a.e. on `[t, T]`, for any `A ⊆ [t', T']`. -/
theorem integrableOn_iff_of_ac_bijOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc t' T') {f : ℝ → F} :
    IntegrableOn f A volume ↔
      IntegrableOn (fun τ ↦ deriv γ τ • f (γ τ)) (Icc t T ∩ γ ⁻¹' A) volume := by
  obtain ⟨rfl, rfl⟩ := endpoints_eq_of_ac_bijOn htT ht'T' hγ hbij hderiv
  have hemb := measurableEmbedding_extendStrictMonoIcc htT (uIcc_of_le htT ▸ hγ.continuousOn)
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)
  simp only [IntegrableOn]
  rw [← map_extendStrictMonoIcc_withDensity_deriv htT hγ hderiv hA, hemb.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' (measurable_deriv γ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_deriv_pos_of_subset inter_subset_left hderiv,
    ae_restrict_mem_of_subset_measurable measurableSet_Icc inter_subset_left] with τ hpos hτ
  simp [Function.comp_apply, extendStrictMonoIcc_of_mem hτ, ENNReal.toReal_ofReal hpos.le]

/-- Bochner integral change of variables along an absolutely continuous bijection
`γ : [t, T] → [t', T']` with `0 < deriv γ` a.e. on `[t, T]`, for any `A ⊆ [t', T']`. -/
theorem setIntegral_eq_of_ac_bijOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → ℝ} {t T t' T' : ℝ} (htT : t ≤ T) (ht'T' : t' ≤ T')
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t' T'))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {A : Set ℝ} (hA : A ⊆ Icc t' T') (f : ℝ → F) :
    ∫ s in A, f s = ∫ τ in Icc t T ∩ γ ⁻¹' A, deriv γ τ • f (γ τ) := by
  obtain ⟨rfl, rfl⟩ := endpoints_eq_of_ac_bijOn htT ht'T' hγ hbij hderiv
  have hemb := measurableEmbedding_extendStrictMonoIcc htT (uIcc_of_le htT ▸ hγ.continuousOn)
    (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)
  rw [← map_extendStrictMonoIcc_withDensity_deriv htT hγ hderiv hA, hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul (measurable_deriv γ).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_deriv_pos_of_subset inter_subset_left hderiv,
    ae_restrict_mem_of_subset_measurable measurableSet_Icc inter_subset_left] with τ hpos hτ
  simp [extendStrictMonoIcc_of_mem hτ, ENNReal.toReal_ofReal hpos.le]

/-- Change of variables for Lebesgue integrals (Proposition 4.2 in the source): if `f ≥ 0` is
measurable and `γ : [t, T] → [t, T]` is bijective and absolutely continuous with `deriv γ > 0`
almost everywhere on `[t, T]`, then for every subset `A ⊆ [t, T]`, `f` is integrable on `A` if and
only if `(f ∘ γ) * deriv γ` is integrable on `[t, T] ∩ γ ⁻¹' A`, and their integrals coincide. -/
theorem prop_bernal {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T) (hbij : BijOn γ (Icc t T) (Icc t T))
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ s ∈ Icc t T, 0 ≤ f s)
    {A : Set ℝ} (hA : A ⊆ Icc t T) :
    (IntegrableOn f A volume ↔
      IntegrableOn (fun τ ↦ f (γ τ) * deriv γ τ) (Icc t T ∩ γ ⁻¹' A) volume) ∧
      (∫ s in A, f s) = ∫ τ in Icc t T ∩ γ ⁻¹' A, f (γ τ) * deriv γ τ := by
  have hmem_Icc : ∀ᵐ τ ∂volume.restrict (Icc t T ∩ γ ⁻¹' A), τ ∈ Icc t T :=
    ae_restrict_mem_of_subset_measurable measurableSet_Icc inter_subset_left
  have hlint : ∫⁻ s in A, ENNReal.ofReal (f s) =
      ∫⁻ τ in Icc t T ∩ γ ⁻¹' A, ENNReal.ofReal (f (γ τ) * deriv γ τ) := by
    rw [setLIntegral_eq_of_ac_bijOn htT htT hγ hbij hderiv hA]
    exact lintegral_congr_ae (hmem_Icc.mono fun τ hτ ↦
      (ENNReal.ofReal_mul (hf_nonneg _ (hbij.mapsTo hτ))).symm)
  have hae_A : 0 ≤ᵐ[volume.restrict A] f :=
    (ae_restrict_mem_of_subset_measurable measurableSet_Icc hA).mono fun s hs ↦ hf_nonneg s hs
  have hae_pre : 0 ≤ᵐ[volume.restrict (Icc t T ∩ γ ⁻¹' A)] fun τ ↦ f (γ τ) * deriv γ τ := by
    filter_upwards [ae_restrict_deriv_pos_of_subset inter_subset_left hderiv, hmem_Icc]
      with τ hpos hτ using mul_nonneg (hf_nonneg _ (hbij.mapsTo hτ)) hpos.le
  have haesm_pre : AEStronglyMeasurable (fun τ ↦ f (γ τ) * deriv γ τ)
      (volume.restrict (Icc t T ∩ γ ⁻¹' A)) := by
    have hg_meas := (measurableEmbedding_extendStrictMonoIcc htT
      (uIcc_of_le htT ▸ hγ.continuousOn) (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv)).measurable
    refine (((hf_meas.comp hg_meas).mul (measurable_deriv γ)).aestronglyMeasurable).congr ?_
    exact hmem_Icc.mono fun τ hτ ↦ by simp [extendStrictMonoIcc_of_mem hτ]
  exact ⟨by simp only [IntegrableOn]; rw [
      ← lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hae_A, hlint,
      lintegral_ofReal_ne_top_iff_integrable haesm_pre hae_pre],
    by rw [integral_eq_lintegral_of_nonneg_ae hae_A hf_meas.aestronglyMeasurable, hlint,
      ← integral_eq_lintegral_of_nonneg_ae hae_pre haesm_pre]⟩

private lemma inter_preimage_image_of_ac {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {B : Set ℝ} (hB : B ⊆ Icc t T) :
    γ '' B ⊆ Icc (γ t) (γ T) ∧ Icc t T ∩ γ ⁻¹' (γ '' B) = B := by
  have hinj := (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv).injOn
  refine ⟨(image_mono hB).trans (image_Icc_eq_of_ac_ae_deriv_pos htT hγ hderiv).subset, ?_⟩
  ext τ
  exact ⟨fun ⟨hτ, τ', hτ'B, hγeq⟩ ↦ hinj (hB hτ'B) hτ hγeq ▸ hτ'B,
    fun hτB ↦ ⟨hB hτB, τ, hτB, rfl⟩⟩

/-- Image-side `lintegral` change of variables: for any `B ⊆ [t, T]`, integrating `f` over
`γ '' B` equals integrating `(f ∘ γ) * deriv γ` over `B`. -/
theorem setLIntegral_image_eq_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {B : Set ℝ} (hB : B ⊆ Icc t T) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in γ '' B, f s = ∫⁻ τ in B, f (γ τ) * ENNReal.ofReal (deriv γ τ) := by
  obtain ⟨himg_sub, hpre⟩ := inter_preimage_image_of_ac htT hγ hderiv hB
  rw [setLIntegral_eq_of_ac_ae_deriv_pos htT hγ hderiv himg_sub f, hpre]

/-- Image-side Bochner integral change of variables: for any `B ⊆ [t, T]`, integrating `f` over
`γ '' B` equals integrating `deriv γ • (f ∘ γ)` over `B`. -/
theorem setIntegral_image_eq_of_ac_ae_deriv_pos {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {γ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {B : Set ℝ} (hB : B ⊆ Icc t T) (f : ℝ → F) :
    ∫ s in γ '' B, f s = ∫ τ in B, deriv γ τ • f (γ τ) := by
  obtain ⟨himg_sub, hpre⟩ := inter_preimage_image_of_ac htT hγ hderiv hB
  have hγtT := (strictMonoOn_of_ac_ae_deriv_pos htT hγ hderiv).monotoneOn
    (left_mem_Icc.mpr htT) (right_mem_Icc.mpr htT) htT
  rw [setIntegral_eq_of_ac_bijOn htT hγtT hγ (bijOn_Icc_of_ac_ae_deriv_pos htT hγ hderiv)
    hderiv himg_sub f, hpre]

/-- Lebesgue measure of the image `γ '' B` (`B ⊆ [t, T]`) equals the integral of `deriv γ` over
`B`. -/
theorem measure_image_eq_setLIntegral_deriv_of_ac_ae_deriv_pos {γ : ℝ → ℝ} {t T : ℝ}
    (htT : t ≤ T) (hγ : AbsolutelyContinuousOnInterval γ t T)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv γ τ)
    {B : Set ℝ} (hB : B ⊆ Icc t T) :
    volume (γ '' B) = ∫⁻ τ in B, ENNReal.ofReal (deriv γ τ) := by
  simpa using setLIntegral_image_eq_of_ac_ae_deriv_pos htT hγ hderiv hB 1

end ChangeOfVariables

/-! ### 2. Constructive Speed-Reparametrization Toolkit -/

section ReparamToolkit

/-- Initial-endpoint speed reparametrization `φ(τ) = t + ∫_t^τ w(u) du` anchored at `t`. -/
def reparamFromLeft (t : ℝ) (w : ℝ → ℝ) (τ : ℝ) : ℝ := t + ∫ u in t..τ, w u

theorem reparamFromLeft_def (t : ℝ) (w : ℝ → ℝ) :
    reparamFromLeft t w = fun τ ↦ t + ∫ u in t..τ, w u := by rfl

@[simp, grind =]
theorem reparamFromLeft_apply (t : ℝ) (w : ℝ → ℝ) (τ : ℝ) :
    reparamFromLeft t w τ = t + ∫ u in t..τ, w u := by rfl

theorem reparamFromLeft_self (t : ℝ) (w : ℝ → ℝ) : reparamFromLeft t w t = t := by
  simp [reparamFromLeft]

/-- Final-endpoint speed reparametrization `φ(τ) = T - ∫_τ^T w(u) du` anchored at `T`. -/
def reparamFromRight (T : ℝ) (w : ℝ → ℝ) (τ : ℝ) : ℝ := T - ∫ u in τ..T, w u

theorem reparamFromRight_def (T : ℝ) (w : ℝ → ℝ) :
    reparamFromRight T w = fun τ ↦ T - ∫ u in τ..T, w u := by rfl

@[simp, grind =]
theorem reparamFromRight_apply (T : ℝ) (w : ℝ → ℝ) (τ : ℝ) :
    reparamFromRight T w τ = T - ∫ u in τ..T, w u := by rfl

theorem reparamFromRight_self (T : ℝ) (w : ℝ → ℝ) : reparamFromRight T w T = T := by
  simp [reparamFromRight]

/-- Restricted inverse `ψ := Function.invFunOn φ (Icc t T)` of a reparametrization `φ` on
`[t, T]`. -/
def reparamInvOn (φ : ℝ → ℝ) (t T s : ℝ) : ℝ := Function.invFunOn φ (Icc t T) s

theorem reparamInvOn_def (φ : ℝ → ℝ) (t T : ℝ) :
    reparamInvOn φ t T = fun s ↦ Function.invFunOn φ (Icc t T) s := by rfl

@[simp, grind =]
theorem reparamInvOn_apply (φ : ℝ → ℝ) (t T s : ℝ) :
    reparamInvOn φ t T s = Function.invFunOn φ (Icc t T) s := by rfl

/-- On `[t, T]`, `reparamFromRight T w` differs from `reparamFromLeft t w` by the constant shift
`T - reparamFromLeft t w T`. -/
theorem reparamFromRight_eq_reparamFromLeft_add {t T : ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc t T) volume) {τ : ℝ} (hτ : τ ∈ Icc t T) :
    reparamFromRight T w τ = reparamFromLeft t w τ + (T - reparamFromLeft t w T) := by
  have hi_tτ : IntervalIntegrable w volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      (hw.mono_set (Icc_subset_Icc_right hτ.2))
  have hi_τT : IntervalIntegrable w volume τ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
      (hw.mono_set (Icc_subset_Icc_left hτ.1))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi_tτ hi_τT
  simp only [reparamFromRight_apply, reparamFromLeft_apply]
  linarith

/-- Absolute continuity of `reparamFromLeft t w` on `[t, T]` when `w` is integrable on `[t, T]`. -/
theorem absolutelyContinuousOnInterval_reparamFromLeft {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume) :
    AbsolutelyContinuousOnInterval (reparamFromLeft t w) t T := by
  have hi : IntervalIntegrable w volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hw
  exact ((LipschitzWith.const t).lipschitzOnWith.absolutelyContinuousOnInterval).add
    (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)

/-- Absolute continuity of `reparamFromRight T w` on `[t, T]` when `w` is integrable on `[t, T]`. -/
theorem absolutelyContinuousOnInterval_reparamFromRight {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume) :
    AbsolutelyContinuousOnInterval (reparamFromRight T w) t T := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ T - reparamFromLeft t w T) t T :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ((absolutelyContinuousOnInterval_reparamFromLeft htT hw).add hconst).congr ?_
  exact uIcc_of_le htT ▸ fun _ hτ ↦ (reparamFromRight_eq_reparamFromLeft_add hw hτ).symm

/-- Almost-everywhere derivative formula `deriv (reparamFromLeft t w) =ᵐ w` on `[t, T]`. -/
theorem ae_deriv_reparamFromLeft {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume) :
    deriv (reparamFromLeft t w) =ᵐ[volume.restrict (Icc t T)] w := by
  have hi : IntervalIntegrable w volume t T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hw
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with τ hderiv hτ
  exact ((hderiv (uIcc_of_le htT ▸ Ioo_subset_Icc_self hτ) t left_mem_uIcc).const_add t).deriv

/-- Almost-everywhere derivative formula `deriv (reparamFromRight T w) =ᵐ w` on `[t, T]`. -/
theorem ae_deriv_reparamFromRight {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume) :
    deriv (reparamFromRight T w) =ᵐ[volume.restrict (Icc t T)] w := by
  have hleft := ae_deriv_reparamFromLeft htT hw
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hleft ⊢
  filter_upwards [hleft, ae_restrict_mem measurableSet_Ioo] with τ hτ_deriv hτ
  have heq : reparamFromRight T w =ᶠ[𝓝 τ]
      fun x ↦ reparamFromLeft t w x + (T - reparamFromLeft t w T) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
    exact reparamFromRight_eq_reparamFromLeft_add hw (Ioo_subset_Icc_self hx)
  rw [heq.deriv_eq, deriv_add_const, hτ_deriv]

/-- Uniform deviation bound `|reparamFromLeft t w τ - τ| ≤ ∫ u in Icc t T, |w u - 1|` on
`[t, T]`. -/
theorem abs_reparamFromLeft_sub_self_le {t T : ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc t T) volume) {τ : ℝ} (hτ : τ ∈ Icc t T) :
    |reparamFromLeft t w τ - τ| ≤ ∫ u in Icc t T, |w u - 1| := by
  have hw1 : IntegrableOn (fun u ↦ w u - 1) (Icc t T) volume :=
    hw.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hi_w : IntervalIntegrable w volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
      (hw.mono_set (Icc_subset_Icc_right hτ.2))
  have hdiff : reparamFromLeft t w τ - τ = ∫ u in Icc t τ, (w u - 1) := by
    have hsub := intervalIntegral.integral_sub hi_w (intervalIntegrable_const (c := (1 : ℝ)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc] at hsub
    simp only [reparamFromLeft_apply]
    linarith [intervalIntegral.integral_of_le hτ.1 (f := w) (μ := volume)]
  rw [hdiff]
  have hnorm : |∫ u in Icc t τ, (w u - 1)| ≤ ∫ u in Icc t τ, |w u - 1| := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Icc t τ)) (fun u ↦ w u - 1))
  exact hnorm.trans
    (setIntegral_mono_set hw1.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall (Icc_subset_Icc_right hτ.2)))

/-- Uniform deviation bound `|reparamFromRight T w τ - τ| ≤ ∫ u in Icc t T, |w u - 1|` on
`[t, T]`. -/
theorem abs_reparamFromRight_sub_self_le {t T : ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc t T) volume) {τ : ℝ} (hτ : τ ∈ Icc t T) :
    |reparamFromRight T w τ - τ| ≤ ∫ u in Icc t T, |w u - 1| := by
  have hw1 : IntegrableOn (fun u ↦ w u - 1) (Icc t T) volume :=
    hw.sub (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hi_w : IntervalIntegrable w volume τ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
      (hw.mono_set (Icc_subset_Icc_left hτ.1))
  have hdiff : reparamFromRight T w τ - τ = -∫ u in Icc τ T, (w u - 1) := by
    have hsub := intervalIntegral.integral_sub hi_w (intervalIntegrable_const (c := (1 : ℝ)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_of_le hτ.2, ← integral_Icc_eq_integral_Ioc] at hsub
    simp only [reparamFromRight_apply]
    linarith [intervalIntegral.integral_of_le hτ.2 (f := w) (μ := volume)]
  rw [hdiff, abs_neg]
  have hnorm : |∫ u in Icc τ T, (w u - 1)| ≤ ∫ u in Icc τ T, |w u - 1| := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Icc τ T)) (fun u ↦ w u - 1))
  exact hnorm.trans
    (setIntegral_mono_set hw1.norm (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall (Icc_subset_Icc_left hτ.1)))

/-- If `∫ u in Icc t T, w u = T - t` and `0 < w` a.e. on `[t, T]`, then `reparamFromLeft t w` maps
`[t, T]` bijectively onto `[t, T]`. -/
theorem bijOn_Icc_reparamFromLeft_of_integral_eq {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume)
    (hw_pos : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < w τ)
    (hw_int_eq : ∫ u in Icc t T, w u = T - t) :
    BijOn (reparamFromLeft t w) (Icc t T) (Icc t T) := by
  have hac := absolutelyContinuousOnInterval_reparamFromLeft htT hw
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (reparamFromLeft t w) τ := by
    filter_upwards [ae_deriv_reparamFromLeft htT hw, hw_pos] with _ hd hp using hd.symm ▸ hp
  have hbij := bijOn_Icc_of_ac_ae_deriv_pos htT hac hderiv
  have hT : reparamFromLeft t w T = T := by
    rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT,
      ← integral_Icc_eq_integral_Ioc, hw_int_eq]; ring
  rwa [reparamFromLeft_self, hT] at hbij

/-- If `1 ≤ w` a.e. on `[t, T]`, then `[t, T] ⊆ reparamFromLeft t w '' Icc t T` (Claim 1). -/
theorem subset_image_reparamFromLeft_of_one_le {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume)
    (hw_ge1 : ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w τ) :
    Icc t T ⊆ reparamFromLeft t w '' Icc t T := by
  have hac := absolutelyContinuousOnInterval_reparamFromLeft htT hw
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (reparamFromLeft t w) τ := by
    filter_upwards [ae_deriv_reparamFromLeft htT hw, hw_ge1] with _ hd h1; linarith
  rw [image_Icc_eq_of_ac_ae_deriv_pos htT hac hderiv, reparamFromLeft_self]
  refine Icc_subset_Icc_right ?_
  have hge := integral_mono_ae (integrableOn_const (hs := measure_Icc_lt_top.ne)) hw hw_ge1
  simp only [setIntegral_const, Real.volume_real_Icc_of_le htT, smul_eq_mul, mul_one] at hge
  rw [reparamFromLeft_apply, intervalIntegral.integral_of_le htT, ← integral_Icc_eq_integral_Ioc]
  linarith

/-- If `1 ≤ w` a.e. on `[t, T]`, then `[t, T] ⊆ reparamFromRight T w '' Icc t T` (final-endpoint
Claim 1). -/
theorem subset_image_reparamFromRight_of_one_le {t T : ℝ} {w : ℝ → ℝ} (htT : t ≤ T)
    (hw : IntegrableOn w (Icc t T) volume)
    (hw_ge1 : ∀ᵐ τ ∂volume.restrict (Icc t T), 1 ≤ w τ) :
    Icc t T ⊆ reparamFromRight T w '' Icc t T := by
  have hac := absolutelyContinuousOnInterval_reparamFromRight htT hw
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (reparamFromRight T w) τ := by
    filter_upwards [ae_deriv_reparamFromRight htT hw, hw_ge1] with _ hd h1; linarith
  rw [image_Icc_eq_of_ac_ae_deriv_pos htT hac hderiv, reparamFromRight_self]
  refine Icc_subset_Icc_left ?_
  have hge := integral_mono_ae (integrableOn_const (hs := measure_Icc_lt_top.ne)) hw hw_ge1
  simp only [setIntegral_const, Real.volume_real_Icc_of_le htT, smul_eq_mul, mul_one] at hge
  rw [reparamFromRight_apply, intervalIntegral.integral_of_le htT, ← integral_Icc_eq_integral_Ioc]
  linarith

/-- Bijectivity and inverse identities for `reparamInvOn φ t T` on `[φ t, φ T]`. -/
theorem invOn_and_bijOn_reparamInvOn {φ : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hφ_deriv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv φ τ) :
    InvOn (reparamInvOn φ t T) φ (Icc t T) (Icc (φ t) (φ T)) ∧
      BijOn (reparamInvOn φ t T) (Icc (φ t) (φ T)) (Icc t T) ∧
      StrictMonoOn (reparamInvOn φ t T) (Icc (φ t) (φ T)) ∧
      reparamInvOn φ t T (φ t) = t ∧ reparamInvOn φ t T (φ T) = T := by
  have hbij := bijOn_Icc_of_ac_ae_deriv_pos htT hφ_ac hφ_deriv
  have hmono := strictMonoOn_of_ac_ae_deriv_pos htT hφ_ac hφ_deriv
  have hinv : InvOn (reparamInvOn φ t T) φ (Icc t T) (Icc (φ t) (φ T)) := hbij.invOn_invFunOn
  have hbij_inv : BijOn (reparamInvOn φ t T) (Icc (φ t) (φ T)) (Icc t T) :=
    hinv.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  have hmono_inv : StrictMonoOn (reparamInvOn φ t T) (Icc (φ t) (φ T)) := by
    intro s₁ hs₁ s₂ hs₂ hs
    by_contra hle; push Not at hle
    have hφ_le := hmono.monotoneOn (hbij_inv.mapsTo hs₂) (hbij_inv.mapsTo hs₁) hle
    rw [hinv.2 hs₂, hinv.2 hs₁] at hφ_le; linarith
  exact ⟨hinv, hbij_inv, hmono_inv, hinv.1 (left_mem_Icc.mpr htT), hinv.1 (right_mem_Icc.mpr htT)⟩

/-- If `μ ≤ deriv φ` a.e. on `[t, T]` with `0 < μ`, then `reparamInvOn φ t T` is `μ⁻¹`-Lipschitz
on `[φ t, φ T]`. -/
theorem lipschitzOnWith_reparamInvOn {φ : ℝ → ℝ} {t T μ : ℝ} (htT : t ≤ T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T) (hμ : 0 < μ)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ) :
    LipschitzOnWith (Real.toNNReal μ⁻¹) (reparamInvOn φ t T) (Icc (φ t) (φ T)) := by
  obtain ⟨hinv, hbij_inv, hmono_inv, -, -⟩ :=
    invOn_and_bijOn_reparamInvOn htT hφ_ac (hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h)
  have hbound : ∀ s₁ ∈ Icc (φ t) (φ T), ∀ s₂ ∈ Icc (φ t) (φ T), s₁ ≤ s₂ →
      reparamInvOn φ t T s₂ - reparamInvOn φ t T s₁ ≤ μ⁻¹ * (s₂ - s₁) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    have hτ₁ := hbij_inv.mapsTo hs₁
    have hτ₂ := hbij_inv.mapsTo hs₂
    have hτ12 := hmono_inv.monotoneOn hs₁ hs₂ hs12
    have hφ_ac_sub := ac_sub_of_mem_Icc htT hτ₁ hτ₂ hτ12 hφ_ac
    have hint_d : IntegrableOn (deriv φ) (Icc (reparamInvOn φ t T s₁) (reparamInvOn φ t T s₂))
        volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ12).mp
        hφ_ac_sub.intervalIntegrable_deriv_of_finiteDimensional
    have hs_diff : s₂ - s₁ =
        ∫ u in Icc (reparamInvOn φ t T s₁) (reparamInvOn φ t T s₂), deriv φ u := by
      have hftc := hφ_ac_sub.integral_deriv_eq_sub_of_finiteDimensional
      rw [intervalIntegral.integral_of_le hτ12, ← integral_Icc_eq_integral_Ioc,
        hinv.2 hs₁, hinv.2 hs₂] at hftc
      exact hftc.symm
    have hge := integral_mono_ae (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_d
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hτ₁.1 hτ₂.2) hφ_deriv_ge)
    simp only [setIntegral_const, Real.volume_real_Icc_of_le hτ12, smul_eq_mul, mul_comm _ μ,
      ← hs_diff] at hge
    exact ((le_div_iff₀' hμ).mpr hge).trans_eq (div_eq_inv_mul _ _)
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hμ.le), Real.dist_eq, Real.dist_eq]
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono_inv.monotoneOn hs₁ hs₂ h12)),
      abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hbound s₁ hs₁ s₂ hs₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono_inv.monotoneOn hs₂ hs₁ h21)),
      abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hbound s₂ hs₂ s₁ hs₁ h21

/-- Subinterval preimage identity `[t, T] ∩ φ ⁻¹' [a, b] = [ψ a, ψ b]` and restricted bijectivity
for `[a, b] ⊆ [φ t, φ T]`. -/
theorem preimage_Icc_eq_Icc_reparamInvOn {φ : ℝ → ℝ} {t T a b : ℝ} (htT : t ≤ T) (hab : a ≤ b)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hφ_deriv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    reparamInvOn φ t T a ∈ Icc t T ∧ reparamInvOn φ t T b ∈ Icc t T ∧
      reparamInvOn φ t T a ≤ reparamInvOn φ t T b ∧
      Icc t T ∩ φ ⁻¹' Icc a b = Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b) ∧
      BijOn φ (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)) (Icc a b) ∧
      BijOn (reparamInvOn φ t T) (Icc a b)
        (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)) := by
  obtain ⟨hinv, hbij_inv, hmono_inv, -, -⟩ := invOn_and_bijOn_reparamInvOn htT hφ_ac hφ_deriv
  have hmono := strictMonoOn_of_ac_ae_deriv_pos htT hφ_ac hφ_deriv
  have ha_mem := hab_sub (left_mem_Icc.mpr hab)
  have hb_mem := hab_sub (right_mem_Icc.mpr hab)
  have hψa := hbij_inv.mapsTo ha_mem
  have hψb := hbij_inv.mapsTo hb_mem
  have hψab := hmono_inv.monotoneOn ha_mem hb_mem hab
  have hφψa := hinv.2 ha_mem
  have hφψb := hinv.2 hb_mem
  have hpre : Icc t T ∩ φ ⁻¹' Icc a b = Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b) := by
    ext τ; refine ⟨fun ⟨hτ, hφ1, hφ2⟩ ↦ ⟨(hmono.le_iff_le hψa hτ).mp (hφψa.trans_le hφ1),
      (hmono.le_iff_le hτ hψb).mp (hφ2.trans_eq hφψb.symm)⟩, fun hτ ↦ ?_⟩
    have hτ_Icc : τ ∈ Icc t T := ⟨hψa.1.trans hτ.1, hτ.2.trans hψb.2⟩
    exact ⟨hτ_Icc, hφψa.symm.trans_le (hmono.monotoneOn hψa hτ_Icc hτ.1),
      (hmono.monotoneOn hτ_Icc hψb hτ.2).trans_eq hφψb⟩
  have hbij_sub : BijOn φ (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)) (Icc a b) := by
    have hb0 := bijOn_Icc_of_ac_ae_deriv_pos hψab (ac_sub_of_mem_Icc htT hψa hψb hψab hφ_ac)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hψa.1 hψb.2) hφ_deriv)
    rwa [hφψa, hφψb] at hb0
  have hinv_sub : InvOn (reparamInvOn φ t T) φ
      (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)) (Icc a b) :=
    ⟨fun τ hτ ↦ hinv.1 ⟨hψa.1.trans hτ.1, hτ.2.trans hψb.2⟩, fun s hs ↦ hinv.2 (hab_sub hs)⟩
  have hmaps_inv : MapsTo (reparamInvOn φ t T) (Icc a b)
      (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)) := fun s hs ↦
    ⟨hmono_inv.monotoneOn ha_mem (hab_sub hs) hs.1,
      hmono_inv.monotoneOn (hab_sub hs) hb_mem hs.2⟩
  exact ⟨hψa, hψb, hψab, hpre, hbij_sub, hinv_sub.symm.bijOn hmaps_inv hbij_sub.mapsTo⟩

/-- Key speed-bound theorem (Steps `x`–`xi` of Section 4.3): if `y` is absolutely continuous on
`[t, T]` and `‖deriv y τ‖ ≤ ν * deriv φ τ` a.e. on `[t, T]`, then `y ∘ reparamInvOn φ t T` is
`ν`-Lipschitz on every subset `Icc a b ⊆ Icc (φ t) (φ T)`. -/
theorem lipschitzOnWith_comp_reparamInvOn {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {t T a b μ ν : ℝ} (htT : t ≤ T)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    LipschitzOnWith (Real.toNNReal ν) (y ∘ reparamInvOn φ t T) (Icc a b) := by
  obtain ⟨hinv, hbij_inv, hmono_inv, -, -⟩ :=
    invOn_and_bijOn_reparamInvOn htT hφ_ac (hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h)
  have hbound : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ →
      ‖y (reparamInvOn φ t T s₂) - y (reparamInvOn φ t T s₁)‖ ≤ ν * (s₂ - s₁) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    have hτ₁ := hbij_inv.mapsTo (hab_sub hs₁)
    have hτ₂ := hbij_inv.mapsTo (hab_sub hs₂)
    have hτ12 := hmono_inv.monotoneOn (hab_sub hs₁) (hab_sub hs₂) hs12
    have hy_sub := ac_sub_of_mem_Icc htT hτ₁ hτ₂ hτ12 hy_ac
    have hφ_sub := ac_sub_of_mem_Icc htT hτ₁ hτ₂ hτ12 hφ_ac
    have hy_ftc : y (reparamInvOn φ t T s₂) - y (reparamInvOn φ t T s₁) =
        ∫ u in Icc (reparamInvOn φ t T s₁) (reparamInvOn φ t T s₂), deriv y u := by
      rw [← hy_sub.integral_deriv_eq_sub_of_finiteDimensional,
        intervalIntegral.integral_of_le hτ12, ← integral_Icc_eq_integral_Ioc]
    have hφ_ftc : s₂ - s₁ =
        ∫ u in Icc (reparamInvOn φ t T s₁) (reparamInvOn φ t T s₂), deriv φ u := by
      have h := hφ_sub.integral_deriv_eq_sub_of_finiteDimensional
      rw [intervalIntegral.integral_of_le hτ12, ← integral_Icc_eq_integral_Ioc,
        hinv.2 (hab_sub hs₁), hinv.2 (hab_sub hs₂)] at h
      exact h.symm
    have hint_dy := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ12).mp
      hy_sub.intervalIntegrable_deriv_of_finiteDimensional
    have hint_dφ := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ12).mp
      hφ_sub.intervalIntegrable_deriv_of_finiteDimensional
    rw [hy_ftc, hφ_ftc, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_dy.norm
      (hint_dφ.const_mul ν)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hτ₁.1 hτ₂.2) hy_speed))
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Real.coe_toNNReal _ hν, dist_eq_norm, Real.dist_eq]
  rcases le_total s₁ s₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hbound s₁ hs₁ s₂ hs₂ h12
  · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hbound s₂ hs₂ s₁ hs₁ h21

/-- Every speed-reparametrized trajectory `y ∘ reparamInvOn φ t T` belongs to `IsLipschitzCurveOn`
and `MemW1pInterval p a b` for every `p`, with `‖deriv (y ∘ ψ)‖ ≤ ν` a.e. on `[a, b]` and image
contained in `y '' Icc t T`. -/
theorem memW1pInterval_comp_reparamInvOn {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {p t T a b μ ν : ℝ} (htT : t ≤ T) (hab : a ≤ b)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    IsLipschitzCurveOn a b (y ∘ reparamInvOn φ t T) ∧
      MemW1pInterval p a b (y ∘ reparamInvOn φ t T) ∧
      (∀ᵐ s ∂volume.restrict (Icc a b), ‖deriv (y ∘ reparamInvOn φ t T) s‖ ≤ ν) ∧
      (y ∘ reparamInvOn φ t T) '' Icc a b ⊆ y '' Icc t T := by
  have hlip := lipschitzOnWith_comp_reparamInvOn htT hy_ac hφ_ac hμ hν hφ_deriv_ge hy_speed hab_sub
  have hlip_curve : IsLipschitzCurveOn a b (y ∘ reparamInvOn φ t T) :=
    isLipschitzCurveOn_iff.mpr ⟨Real.toNNReal ν, hlip⟩
  have hae_norm : ∀ᵐ s ∂volume.restrict (Icc a b), ‖deriv (y ∘ reparamInvOn φ t T) s‖ ≤ ν := by
    rcases hab.eq_or_lt with rfl | hlt
    · rw [Icc_self, Measure.restrict_zero_set (measure_singleton a)]; simp
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa [Real.coe_toNNReal _ hν] using
        norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) hlip
  obtain ⟨-, hbij_inv, -, -, -⟩ :=
    invOn_and_bijOn_reparamInvOn htT hφ_ac (hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h)
  refine ⟨hlip_curve, hlip_curve.memW1pInterval hab, hae_norm, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨reparamInvOn φ t T s, hbij_inv.mapsTo (hab_sub hs), rfl⟩

/-- Almost-everywhere chain rule along `φ` for `y ∘ reparamInvOn φ t T` in `τ`-coordinates: for
almost every `τ ∈ [ψ a, ψ b]`, `deriv (y ∘ ψ) (φ τ) = (deriv φ τ)⁻¹ • deriv y τ`. -/
theorem ae_deriv_comp_reparamInvOn_apply {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {t T a b μ ν : ℝ} (htT : t ≤ T) (hab : a ≤ b)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    ∀ᵐ τ ∂volume.restrict (Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b)),
      deriv (y ∘ reparamInvOn φ t T) (φ τ) = (deriv φ τ)⁻¹ • deriv y τ := by
  have hφ_pos : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv φ τ :=
    hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h
  obtain ⟨hψa, hψb, hψab, -, hbij_sub, -⟩ :=
    preimage_Icc_eq_Icc_reparamInvOn htT hab hφ_ac hφ_pos hab_sub
  obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT hφ_ac hφ_pos
  rcases hψab.eq_or_lt with heq | hlt
  · rw [heq, Icc_self, Measure.restrict_zero_set (measure_singleton _)]; simp
  · have hyψ_ac : AbsolutelyContinuousOnInterval (y ∘ reparamInvOn φ t T) a b :=
      (uIcc_of_le hab ▸ lipschitzOnWith_comp_reparamInvOn htT hy_ac hφ_ac hμ hν
        hφ_deriv_ge hy_speed hab_sub).absolutelyContinuousOnInterval
    have hφ_sub := ac_sub_of_mem_Icc htT hψa hψb hψab hφ_ac
    have hmono_sub := (strictMonoOn_of_ac_ae_deriv_pos htT hφ_ac hφ_pos).monotoneOn.mono
      (Icc_subset_Icc hψa.1 hψb.2)
    have hchain := hyψ_ac.ae_deriv_comp_of_monotoneOn hφ_sub hψab hmono_sub
      (uIcc_of_le hab ▸ hbij_sub.mapsTo)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hchain, ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc hψa.1 hψb.2)) hφ_pos,
      ae_restrict_mem measurableSet_Ioo] with τ hτ_chain hτ_pos hτ_Ioo
    have heq_nhds : ((y ∘ reparamInvOn φ t T) ∘ φ) =ᶠ[𝓝 τ] y := by
      filter_upwards [Ioo_mem_nhds hτ_Ioo.1 hτ_Ioo.2] with u hu
      change y (reparamInvOn φ t T (φ u)) = y u
      rw [hinv.1 ⟨hψa.1.trans hu.1.le, hu.2.le.trans hψb.2⟩]
    have hcr := heq_nhds.deriv_eq.symm.trans
      (hτ_chain (uIcc_of_le hψab ▸ Ioo_subset_Icc_self hτ_Ioo))
    rw [hcr, inv_smul_smul₀ hτ_pos.ne']

/-- Almost-everywhere chain rule in `s`-coordinates on `[a, b] ⊆ [φ t, φ T]`:
`deriv (y ∘ ψ) s = (deriv φ (ψ s))⁻¹ • deriv y (ψ s)` for a.e. `s ∈ [a, b]`. -/
theorem ae_deriv_comp_reparamInvOn {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} {t T a b μ ν : ℝ} (htT : t ≤ T) (hab : a ≤ b)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    ∀ᵐ s ∂volume.restrict (Icc a b),
      deriv (y ∘ reparamInvOn φ t T) s =
        (deriv φ (reparamInvOn φ t T s))⁻¹ • deriv y (reparamInvOn φ t T s) := by
  have hφ_pos := hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h
  obtain ⟨hψa, hψb, hψab, -, hbij_sub, -⟩ :=
    preimage_Icc_eq_Icc_reparamInvOn htT hab hφ_ac hφ_pos hab_sub
  obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT hφ_ac hφ_pos
  rw [ae_restrict_iff_ae_restrict_preimage_of_ac_bijOn hψab hab
    (ac_sub_of_mem_Icc htT hψa hψb hψab hφ_ac) hbij_sub
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hψa.1 hψb.2) hφ_pos) Subset.rfl,
    inter_eq_left.mpr hbij_sub.mapsTo]
  filter_upwards [ae_deriv_comp_reparamInvOn_apply htT hab hy_ac hφ_ac hμ hν hφ_deriv_ge
    hy_speed hab_sub, ae_restrict_mem measurableSet_Icc] with τ hτ_cr hτ_mem
  rwa [hinv.1 ⟨hψa.1.trans hτ_mem.1, hτ_mem.2.trans hψb.2⟩]

/-- Factored energy identity for a speed-reparametrized trajectory `y ∘ reparamInvOn φ t T` on
`[a, b] ⊆ [φ t, φ T]` (Step `xv` / `xv'` of Section 4.3). -/
theorem factoredEnergy_comp_reparamInvOn_eq {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {t T a b μ ν : ℝ}
    (htT : t ≤ T) (hab : a ≤ b)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    factoredEnergy a b Λ Ψ (y ∘ reparamInvOn φ t T) =
      ∫⁻ τ in Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b),
        Λ (φ τ, y τ, (deriv φ τ)⁻¹ • deriv y τ) * Ψ (φ τ, y τ) *
          ENNReal.ofReal (deriv φ τ) := by
  have hφ_pos := hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h
  obtain ⟨hψa, hψb, hψab, -, hbij_sub, -⟩ :=
    preimage_Icc_eq_Icc_reparamInvOn htT hab hφ_ac hφ_pos hab_sub
  obtain ⟨hinv, -, -, -, -⟩ := invOn_and_bijOn_reparamInvOn htT hφ_ac hφ_pos
  rw [factoredEnergy_apply, setLIntegral_eq_of_ac_bijOn hψab hab
    (ac_sub_of_mem_Icc htT hψa hψb hψab hφ_ac) hbij_sub
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hψa.1 hψb.2) hφ_pos) Subset.rfl,
    inter_eq_left.mpr hbij_sub.mapsTo]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_deriv_comp_reparamInvOn_apply htT hab hy_ac hφ_ac hμ hν hφ_deriv_ge
    hy_speed hab_sub, ae_restrict_mem measurableSet_Icc] with τ hτ_cr hτ_mem
  have hleft : reparamInvOn φ t T (φ τ) = τ :=
    hinv.1 ⟨hψa.1.trans hτ_mem.1, hτ_mem.2.trans hψb.2⟩
  change Λ (φ τ, y (reparamInvOn φ t T (φ τ)), deriv (y ∘ reparamInvOn φ t T) (φ τ)) *
      Ψ (φ τ, y (reparamInvOn φ t T (φ τ))) * ENNReal.ofReal (deriv φ τ) = _
  rw [hleft, hτ_cr]

/-- Derivative `Lᵖ` distance change-of-variables identity for `y ∘ reparamInvOn φ t T` on
`[a, b] ⊆ [φ t, φ T]` (Step `xviii` / `xviii'` of Section 4.3). -/
theorem setIntegral_norm_deriv_comp_reparamInvOn_sub_rpow_eq {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ} {p t T a b μ ν : ℝ}
    (htT : t ≤ T) (hab : a ≤ b)
    (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hφ_deriv_ge : ∀ᵐ τ ∂volume.restrict (Icc t T), μ ≤ deriv φ τ)
    (hy_speed : ∀ᵐ τ ∂volume.restrict (Icc t T), ‖deriv y τ‖ ≤ ν * deriv φ τ)
    (hab_sub : Icc a b ⊆ Icc (φ t) (φ T)) :
    ∫ s in Icc a b, ‖deriv (y ∘ reparamInvOn φ t T) s - deriv y s‖ ^ p =
      ∫ τ in Icc (reparamInvOn φ t T a) (reparamInvOn φ t T b),
        ‖(deriv φ τ)⁻¹ • deriv y τ - deriv y (φ τ)‖ ^ p * deriv φ τ := by
  have hφ_pos := hφ_deriv_ge.mono fun _ h ↦ hμ.trans_le h
  obtain ⟨hψa, hψb, hψab, -, hbij_sub, -⟩ :=
    preimage_Icc_eq_Icc_reparamInvOn htT hab hφ_ac hφ_pos hab_sub
  rw [setIntegral_eq_of_ac_bijOn hψab hab (ac_sub_of_mem_Icc htT hψa hψb hψab hφ_ac) hbij_sub
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hψa.1 hψb.2) hφ_pos) Subset.rfl,
    inter_eq_left.mpr hbij_sub.mapsTo]
  refine integral_congr_ae ?_
  filter_upwards [ae_deriv_comp_reparamInvOn_apply htT hab hy_ac hφ_ac hμ hν hφ_deriv_ge
    hy_speed hab_sub] with τ hτ_cr
  change deriv φ τ • ‖deriv (y ∘ reparamInvOn φ t T) (φ τ) - deriv y (φ τ)‖ ^ p = _
  rw [hτ_cr, smul_eq_mul, mul_comm]

end ReparamToolkit

end Papers.arxiv_2201_07222
