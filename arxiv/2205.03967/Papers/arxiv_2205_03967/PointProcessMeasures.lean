module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v1), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2205_03967.ModelAndInference

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Point-Configuration Decoding, Gibbs Density Measurability, and Poisson Tilting

Provides the canonical point-process infrastructure on `PointConfig (Plane × ℝ)` needed for the
stochastic conditional distribution propositions in Supplementary §2 (`supplementary_material.tex`
lines 94–195) of `arXiv:2205.03967v1`:

1. **Measurable finite-configuration decoding**: recovers the finite point set `configFinset ω`
   (and multi-species finite configuration `jointFinset ω` on `Fin p → PointConfig (Plane × ℝ)`)
   via a measurable rank-ordered selector `kthPt` constructed from `unitInterval.sigmoid ∘
   embeddingReal S` and countable rational level sets.
2. **Gibbs density measurability**: proves measurability of `ω ↦ modelDensity ... (jointFinset ω)`
   for both unmarked (`unmarkedU`, `unmarkedV`) and marked (`markedU`, `markedV`) models across all
   saturation parameters `N : ℕ∞`.
3. **Exponential tilting of finite diffuse Poisson point processes**: proves that normalizing the
   exponentially tilted law `(poissonConfigMeasure 1 Λ₀).withDensity (tiltedDensity g)` yields
   `poissonConfigMeasure 1 (Λ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))))` for all
   real-valued measurable log-intensities `g` with finite exponential integral `∫⁻ exp(g) ∂Λ₀ < ∞`.

## Main declarations

- `Papers.«arxiv-2205.03967».configFinset`, `jointFinset`, `refMeasure`, `gibbsDensity`,
  `gibbsMeasure`: canonical point-process carriers and Gibbs probability measure on
  `Fin p → PointConfig (Plane × ℝ)`.
- `Papers.«arxiv-2205.03967».ae_finite_pts_poissonConfigMeasure`,
  `ae_finite_jointFinset_refMeasure`: almost-sure finiteness under finite reference intensity
  measures.
- `Papers.«arxiv-2205.03967».measurable_jointModelDensity_unmarked`,
  `measurable_jointModelDensity_marked`: joint measurability of `modelDensity ... (jointFinset ω)`
  for all `N : ℕ∞`.
- `Papers.«arxiv-2205.03967».tiltedDensity`, `measurable_tiltedDensity`,
  `lintegral_exp_tilted_poissonConfigMeasure`,
  `lintegral_exp_lt_top_of_lintegral_tiltedDensity_lt_top`,
  `withDensity_tiltedDensity_poissonConfigMeasure`: all-sign finite diffuse Poisson exponential
  tilting theorem and integrability converse.

## Source correspondence

- `supplementary_material.tex`:
  - §2 (lines 94–159): measure-theoretic Poisson exponential tilting supporting
    `\label{prop:ConditionalIntensity}` and `\label{prop:ConditionalIntensityTwoSpecies}`.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Measurable finite-configuration selector on `PointConfig S` -/

private noncomputable def configKey {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (x : S) : ℝ :=
  (unitInterval.sigmoid (embeddingReal S x) : ℝ)

private theorem measurableEmbedding_configKey (S : Type*) [MeasurableSpace S]
    [StandardBorelSpace S] : MeasurableEmbedding (configKey (S := S)) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
    (measurableEmbedding_sigmoid_comp_embeddingReal S)

private theorem configKey_mem_Ioo {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (x : S) : configKey x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := unitInterval.range_sigmoid ▸ Set.mem_range_self (embeddingReal S x)
  simpa [configKey] using hs

private noncomputable def configKeyInv {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] (r : ℝ) : S := by
  classical
  exact if h : r ∈ Set.range (configKey (S := S)) then h.choose else Classical.arbitrary S

private theorem configKeyInv_configKey {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] (x : S) : configKeyInv (configKey x) = x := by
  classical
  have hx : configKey x ∈ Set.range (configKey (S := S)) := Set.mem_range_self x
  rw [configKeyInv, dite_eq_left hx]
  exact (measurableEmbedding_configKey S).injective hx.choose_spec

private theorem measurable_configKeyInv {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] : Measurable (configKeyInv (S := S)) := by
  classical
  have hEmb := measurableEmbedding_configKey S
  intro U hU
  by_cases hA : Classical.arbitrary S ∈ U
  · have heq : configKeyInv (S := S) ⁻¹' U =
        (configKey '' U) ∪ (Set.range (configKey (S := S)))ᶜ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
      rw [configKeyInv]
      split_ifs with hr
      · constructor
        · intro hu; left; exact ⟨hr.choose, hu, hr.choose_spec⟩
        · rintro (⟨x, hx, hrx⟩ | hnr)
          · have : hr.choose = x := hEmb.injective (hr.choose_spec.trans hrx.symm)
            rwa [this]
          · exact False.elim (hnr hr)
      · exact ⟨fun _ ↦ Or.inr hr, fun _ ↦ hA⟩
    rw [heq]
    exact (hEmb.measurableSet_image.mpr hU).union hEmb.measurableSet_range.compl
  · have heq : configKeyInv (S := S) ⁻¹' U = configKey '' U := by
      ext r
      simp only [Set.mem_preimage, Set.mem_image]
      rw [configKeyInv]
      split_ifs with hr
      · constructor
        · intro hu; exact ⟨hr.choose, hu, hr.choose_spec⟩
        · rintro ⟨x, hx, hrx⟩
          have : hr.choose = x := hEmb.injective (hr.choose_spec.trans hrx.symm)
          rwa [this]
      · exact ⟨fun h ↦ False.elim (hA h), fun ⟨x, _, hrx⟩ ↦ False.elim (hr ⟨x, hrx⟩)⟩
    rw [heq]
    exact hEmb.measurableSet_image.mpr hU

private noncomputable def kthKeyVal {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] (ω : PointConfig S) (k : ℕ) : ℝ≥0∞ :=
  ⨅ q : {q : ℚ // (0 : ℚ) < q ∧ q < 1},
    if k + 1 ≤ (ω.pts ∩ {x | configKey x ≤ (q.1 : ℝ)}).ncard then ENNReal.ofReal (q.1 : ℝ)
    else 1

private theorem measurable_kthKeyVal {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [StandardBorelSpace S] (k : ℕ) :
    Measurable (fun ω : PointConfig S ↦ kthKeyVal ω k) := by
  refine Measurable.iInf (fun q ↦ ?_)
  have hm : MeasurableSet {x : S | configKey x ≤ (q.1 : ℝ)} :=
    measurableSet_le (measurableEmbedding_configKey S).measurable measurable_const
  have hc := measurable_ncard_inter_pointConfig (S := S) hm
  exact Measurable.ite
    (hc ((Set.to_countable {n : ℕ | k + 1 ≤ n}).measurableSet)) measurable_const measurable_const

private noncomputable def kthPt {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (ω : PointConfig S) (k : ℕ) : S :=
  configKeyInv (kthKeyVal ω k).toReal

private theorem measurable_kthPt {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [StandardBorelSpace S] [Nonempty S] (k : ℕ) :
    Measurable (fun ω : PointConfig S ↦ kthPt ω k) :=
  measurable_configKeyInv.comp (ENNReal.measurable_toReal.comp (measurable_kthKeyVal k))

private theorem kthKeyVal_le_one {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] (ω : PointConfig S) (k : ℕ) : kthKeyVal ω k ≤ 1 := by
  have h12 : (0 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) < 1 := by norm_num
  refine iInf_le_of_le ⟨1 / 2, h12⟩ ?_
  split_ifs
  · exact ENNReal.ofReal_le_one.mpr (by norm_num)
  · exact le_rfl

private theorem card_filter_le_iff_orderEmb {t : Finset ℝ} {k : ℕ} (hk : k < t.card) (r : ℝ) :
    k + 1 ≤ (t.filter (· ≤ r)).card ↔ t.orderEmbOfFin rfl ⟨k, hk⟩ ≤ r := by
  classical
  let e := t.orderEmbOfFin rfl
  constructor
  · intro hcard
    by_contra hlt
    rw [not_le] at hlt
    have hsub : t.filter (· ≤ r) ⊆
        ((Finset.univ : Finset (Fin t.card)).filter (fun j : Fin t.card ↦ j.1 < k)).image e := by
      intro b hb
      rw [mem_filter] at hb
      have hb_rng : b ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hb.1
      obtain ⟨j, hj⟩ := Set.mem_range.mp hb_rng
      rw [mem_image]
      refine ⟨j, mem_filter.mpr ⟨mem_univ j, ?_⟩, hj⟩
      have hlt_e : e j < e ⟨k, hk⟩ := hj ▸ hb.2.trans_lt hlt
      exact e.lt_iff_lt.mp hlt_e
    have hcard_le : (t.filter (· ≤ r)).card ≤ k := by
      calc (t.filter (· ≤ r)).card
          ≤ (((Finset.univ : Finset (Fin t.card)).filter
              (fun j : Fin t.card ↦ j.1 < k)).image e).card := card_le_card hsub
        _ ≤ ((Finset.univ : Finset (Fin t.card)).filter
              (fun j : Fin t.card ↦ j.1 < k)).card := card_image_le
        _ ≤ k := by
          have hinj :
              ((Finset.univ : Finset (Fin t.card)).filter
                (fun j : Fin t.card ↦ j.1 < k)).image Fin.val ⊆ Finset.range k := by
            intro m hm
            rw [mem_image] at hm
            rcases hm with ⟨j, hj, rfl⟩
            rw [mem_filter] at hj
            exact mem_range.mpr hj.2
          rw [← card_image_of_injective _ Fin.val_injective]
          exact (card_le_card hinj).trans (by rw [card_range])
    omega
  · intro har
    let S₀ : Finset (Fin t.card) := (Finset.univ : Finset (Fin (k + 1))).map
      ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    have hsub : S₀.image e ⊆ t.filter (· ≤ r) := by
      intro b hb
      rw [mem_image] at hb
      rcases hb with ⟨j, hj, rfl⟩
      rw [mem_filter]
      refine ⟨Finset.orderEmbOfFin_mem t rfl j, ?_⟩
      rw [mem_map] at hj
      rcases hj with ⟨m, _, rfl⟩
      have hm_le : (Fin.castLE hk m : Fin t.card) ≤ ⟨k, hk⟩ := Nat.lt_succ_iff.mp m.2
      exact (e.monotone hm_le).trans har
    have hcard_eq : (S₀.image e).card = k + 1 := by
      rw [card_image_of_injective _ e.injective, card_map, card_univ, Fintype.card_fin]
    rw [← hcard_eq]
    exact card_le_card hsub

private theorem kthPt_eq_orderEmb {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {ω : PointConfig S} (hfin : ω.pts.Finite)
    {k : ℕ} (hk : k < hfin.toFinset.card) :
    let t := hfin.toFinset.image (configKey (S := S))
    have ht : k < t.card := by
      rwa [card_image_of_injective _ (measurableEmbedding_configKey S).injective]
    configKey (kthPt ω k) = t.orderEmbOfFin rfl ⟨k, ht⟩ := by
  classical
  intro t ht
  let a := t.orderEmbOfFin rfl ⟨k, ht⟩
  have ha_mem : a ∈ t := Finset.orderEmbOfFin_mem t rfl ⟨k, ht⟩
  rcases mem_image.mp ha_mem with ⟨x₀, _, hx₀⟩
  have ha_Ioo : a ∈ Set.Ioo (0 : ℝ) 1 := hx₀ ▸ configKey_mem_Ioo x₀
  have hncard_eq : ∀ r : ℝ,
      (ω.pts ∩ {x | configKey x ≤ r}).ncard = (t.filter (· ≤ r)).card := by
    intro r
    have hset : ω.pts ∩ {x | configKey x ≤ r} =
        ((hfin.toFinset.filter (fun x ↦ configKey x ≤ r)) : Set S) := by
      ext x; simp [hfin.mem_toFinset]
    rw [hset, Set.ncard_coe_finset]
    have him : (hfin.toFinset.filter (fun x ↦ configKey x ≤ r)).image configKey =
        t.filter (· ≤ r) := by
      ext y
      simp only [t, mem_filter, mem_image, hfin.mem_toFinset]
      constructor
      · rintro ⟨a, ⟨ha, har⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, har⟩
      · rintro ⟨⟨a, ha, rfl⟩, hyr⟩; exact ⟨a, ⟨ha, hyr⟩, rfl⟩
    rw [← him, card_image_of_injective _ (measurableEmbedding_configKey S).injective]
  have hkth_eq : kthKeyVal ω k = ENNReal.ofReal a := by
    apply le_antisymm
    · by_contra hlt
      rw [not_le] at hlt
      have hkth_le1 : kthKeyVal ω k ≤ 1 := kthKeyVal_le_one ω k
      have hreal_lt : a < (kthKeyVal ω k).toReal := by
        rw [← ENNReal.toReal_ofReal ha_Ioo.1.le]
        exact ENNReal.toReal_strict_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hkth_le1) hlt
      have hmin_lt : a < min (kthKeyVal ω k).toReal 1 := lt_min hreal_lt ha_Ioo.2
      obtain ⟨q, hqa, hqmin⟩ := exists_rat_btwn hmin_lt
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast ha_Ioo.1.trans hqa
      have hq_lt1 : q < 1 := by exact_mod_cast hqmin.trans_le (min_le_right _ _)
      have hk_cond : k + 1 ≤ (ω.pts ∩ {x | configKey x ≤ (q : ℝ)}).ncard := by
        rw [hncard_eq, card_filter_le_iff_orderEmb ht]
        exact hqa.le
      have hle_q : kthKeyVal ω k ≤ ENNReal.ofReal (q : ℝ) := by
        refine iInf_le_of_le ⟨q, hq_pos, hq_lt1⟩ ?_
        simp only [hk_cond, ite_true, le_rfl]
      have hkth_ne_top : kthKeyVal ω k ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hkth_le1
      have hkth_pos : 0 < (kthKeyVal ω k).toReal :=
        (ha_Ioo.1.trans hqa).trans (hqmin.trans_le (min_le_left _ _))
      have hq_lt_kth : ENNReal.ofReal (q : ℝ) < kthKeyVal ω k := by
        calc ENNReal.ofReal (q : ℝ)
            < ENNReal.ofReal (kthKeyVal ω k).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hkth_pos).mpr (hqmin.trans_le (min_le_left _ _))
          _ = kthKeyVal ω k := ENNReal.ofReal_toReal hkth_ne_top
      exact (hle_q.trans_lt hq_lt_kth).false
    · refine le_iInf (fun q ↦ ?_)
      split_ifs with hk_cond
      · rw [hncard_eq, card_filter_le_iff_orderEmb ht] at hk_cond
        exact ENNReal.ofReal_le_ofReal hk_cond
      · exact ENNReal.ofReal_le_one.mpr ha_Ioo.2.le
  rw [kthPt, hkth_eq, ENNReal.toReal_ofReal ha_Ioo.1.le]
  rw [← hx₀, configKeyInv_configKey, hx₀]

private theorem kthPt_mem_of_finite {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {ω : PointConfig S} (hfin : ω.pts.Finite)
    {k : ℕ} (hk : k < hfin.toFinset.card) :
    kthPt ω k ∈ hfin.toFinset := by
  classical
  let t := hfin.toFinset.image (configKey (S := S))
  have ht : k < t.card := by
    rwa [card_image_of_injective _ (measurableEmbedding_configKey S).injective]
  have hmem : configKey (kthPt ω k) ∈ t := by
    rw [kthPt_eq_orderEmb hfin hk]
    exact Finset.orderEmbOfFin_mem t rfl ⟨k, ht⟩
  rcases mem_image.mp hmem with ⟨x, hx, hkx⟩
  rwa [(measurableEmbedding_configKey S).injective hkx.symm]

private theorem kthPt_injOn_of_finite {S : Type*} [Bornology S] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {ω : PointConfig S} (hfin : ω.pts.Finite) :
    Function.Injective (fun k : Fin hfin.toFinset.card ↦ kthPt ω k.1) := by
  classical
  let t := hfin.toFinset.image (configKey (S := S))
  intro k₁ k₂ hEq
  have hck : configKey (kthPt ω k₁.1) = configKey (kthPt ω k₂.1) := congrArg configKey hEq
  rw [kthPt_eq_orderEmb hfin k₁.2, kthPt_eq_orderEmb hfin k₂.2] at hck
  have hfin_eq := (t.orderEmbOfFin rfl).injective hck
  exact Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) hfin_eq)

private theorem image_kthPt_eq_toFinset {S : Type*} [DecidableEq S] [Bornology S]
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] {ω : PointConfig S}
    (hfin : ω.pts.Finite) :
    (Finset.univ : Finset (Fin hfin.toFinset.card)).image (fun k ↦ kthPt ω k.1) =
      hfin.toFinset := by
  classical
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact kthPt_mem_of_finite hfin k.2
  · intro hx
    let t := hfin.toFinset.image (configKey (S := S))
    have ht : t.card = hfin.toFinset.card :=
      card_image_of_injective _ (measurableEmbedding_configKey S).injective
    have hkx : configKey x ∈ Set.range (t.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact mem_image_of_mem _ hx
    obtain ⟨k, hk⟩ := Set.mem_range.mp hkx
    have hk_lt : k.1 < hfin.toFinset.card := ht ▸ k.2
    refine ⟨⟨k.1, hk_lt⟩, mem_univ _, ?_⟩
    apply (measurableEmbedding_configKey S).injective
    rw [kthPt_eq_orderEmb hfin hk_lt]
    exact (congrArg (t.orderEmbOfFin rfl) (Fin.ext rfl)).trans hk

/-- Finite point set decoded from `ω : PointConfig S` (returning `∅` when `ω.pts` is infinite,
which has measure `0` under any finite Poisson reference measure). -/
noncomputable def configFinset {S : Type*} [Bornology S] (ω : PointConfig S) : Finset S := by
  classical
  exact if h : ω.pts.Finite then h.toFinset else ∅

theorem configFinset_of_finite {S : Type*} [Bornology S] {ω : PointConfig S}
    (hfin : ω.pts.Finite) : configFinset ω = hfin.toFinset := by
  classical
  rw [configFinset, dite_eq_left_of_eq_true (eq_true hfin)]

theorem configFinset_of_infinite {S : Type*} [Bornology S] {ω : PointConfig S}
    (hinf : ¬ ω.pts.Finite) : configFinset ω = ∅ := by
  classical
  rw [configFinset, dite_eq_right_of_eq_false (eq_false hinf)]

/-- Multi-species finite individual configuration decoded from
`ω : Fin p → PointConfig (Plane × ℝ)`. -/
noncomputable def jointFinset {p : ℕ} (ω : Fin p → PointConfig (Plane × ℝ)) :
    Finset (Individual p) := by
  classical
  exact Finset.univ.biUnion (fun i ↦ (configFinset (ω i)).image (fun x ↦ (x.1, i, x.2)))

theorem jointFinset_def {p : ℕ} (ω : Fin p → PointConfig (Plane × ℝ)) :
    jointFinset ω = by
      classical
      exact Finset.univ.biUnion
        (fun i ↦ (configFinset (ω i)).image (fun x ↦ (x.1, i, x.2))) := (rfl)

theorem mem_jointFinset_iff {p : ℕ} {ω : Fin p → PointConfig (Plane × ℝ)}
    {z : Individual p} :
    z ∈ jointFinset ω ↔ (z.1, z.2.2) ∈ configFinset (ω z.2.1) := by
  classical
  rw [jointFinset, mem_biUnion]
  constructor
  · rintro ⟨i, _, hz⟩
    rw [mem_image] at hz
    rcases hz with ⟨⟨x, m⟩, hx, rfl⟩
    exact hx
  · intro hz
    refine ⟨z.2.1, mem_univ _, mem_image.mpr ⟨(z.1, z.2.2), hz, ?_⟩⟩
    ext <;> rfl

theorem speciesSubconfig_jointFinset {p : ℕ} (ω : Fin p → PointConfig (Plane × ℝ)) (i : Fin p) :
    speciesSubconfig (jointFinset ω) i =
      (configFinset (ω i)).image (fun x ↦ (x.1, i, x.2)) := by
  classical
  ext z
  rw [mem_speciesSubconfig, mem_jointFinset_iff, mem_image]
  constructor
  · rintro ⟨hz, hsp⟩
    rcases z with ⟨x, j, m⟩
    rw [indSpecies_mk] at hsp
    subst hsp
    exact ⟨(x, m), hz, rfl⟩
  · rintro ⟨⟨x, m⟩, hx, rfl⟩
    exact ⟨hx, indSpecies_mk _ _ _⟩

/-- Product unit-rate Poisson reference measure $\bigotimes_{i=1}^p \mathbb{P}_{\zeta_i}$ on
`Fin p → PointConfig (Plane × ℝ)`. -/
noncomputable def refMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] : Measure (Fin p → PointConfig (Plane × ℝ)) :=
  Measure.pi (fun i ↦ poissonConfigMeasure 1 (Λ i))

theorem refMeasure_def {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ)) [∀ i, SigmaFinite (Λ i)] :
    refMeasure Λ = Measure.pi (fun i ↦ poissonConfigMeasure 1 (Λ i)) := (rfl)

instance instIsProbabilityMeasureRefMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] : IsProbabilityMeasure (refMeasure Λ) := by
  unfold refMeasure
  infer_instance

/-- Unnormalized Gibbs density $j(\omega)$ evaluated on a multi-species point configuration
`ω : Fin p → PointConfig (Plane × ℝ)`. -/
noncomputable def gibbsDensity {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Fin p → PointConfig (Plane × ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (modelDensity β₀ X β u v α γ C (jointFinset ω))

theorem gibbsDensity_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Fin p → PointConfig (Plane × ℝ)) :
    gibbsDensity β₀ X β u v α γ C ω =
      ENNReal.ofReal (modelDensity β₀ X β u v α γ C (jointFinset ω)) := (rfl)

/-- Normalized Gibbs point process probability distribution on `Fin p → PointConfig (Plane × ℝ)`. -/
noncomputable def gibbsMeasure {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) : Measure (Fin p → PointConfig (Plane × ℝ)) :=
  let Z := ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ
  Z⁻¹ • (refMeasure Λ).withDensity (gibbsDensity β₀ X β u v α γ C)

theorem gibbsMeasure_def {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) :
    gibbsMeasure Λ β₀ X β u v α γ C =
      (∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ)⁻¹ •
        (refMeasure Λ).withDensity (gibbsDensity β₀ X β u v α γ C) := (rfl)

theorem isProbabilityMeasure_gibbsMeasure {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, SigmaFinite (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (hZ_pos : 0 < ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ ≠ ∞) :
    IsProbabilityMeasure (gibbsMeasure Λ β₀ X β u v α γ C) := by
  refine ⟨?_⟩
  rw [gibbsMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_top

/-! ### Almost-sure finiteness under finite Poisson reference measures -/

private theorem poissonLaw_eq_finitePoissonLawOf_local {S : Type*} [MeasurableSpace S]
    (Λ₀ : Measure S) [IsFiniteMeasure Λ₀] :
    Λ₀.poissonLaw = Λ₀.finitePoissonLawOf := by
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure Λ₀.finitePoissonLawOf id Λ₀ :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
      Measure.laplaceFunctional_finitePoissonLawOf Λ₀ hf
  simpa only [Measure.map_id] using hprm.map_eq_poissonLaw.symm

private theorem poissonLaw_one_smul {S : Type*} [MeasurableSpace S]
    (Λ₀ : Measure S) [SigmaFinite Λ₀] :
    ((1 : ℝ≥0) • Λ₀).poissonLaw = Λ₀.poissonLaw := by
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure
      ((1 : ℝ≥0) • Λ₀).poissonLaw id Λ₀ := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_poissonLaw ((1 : ℝ≥0) • Λ₀) hf, one_smul]
  simpa only [Measure.map_id] using hprm.map_eq_poissonLaw

theorem measurableSet_finite_pts {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    MeasurableSet {ω : PointConfig S | ω.pts.Finite} := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have heq : {ω : PointConfig S | ω.pts.Finite} =
        ⋃ k : ℕ, {ω : PointConfig S | ω.pts ∩ (Metric.closedBall x₀ k)ᶜ = ∅} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hfin
        let rads := hfin.toFinset.image (fun x ↦ dist x x₀)
        let k : ℕ := if h : rads.Nonempty then ⌈rads.max' h⌉₊ else 0
        refine ⟨k, Set.eq_empty_of_forall_notMem fun x ⟨hxω, hxc⟩ ↦ hxc ?_⟩
        have hx_mem : dist x x₀ ∈ rads := mem_image_of_mem _ (hfin.mem_toFinset.mpr hxω)
        have hne_rads : rads.Nonempty := ⟨_, hx_mem⟩
        have hk_eq : k = ⌈rads.max' hne_rads⌉₊ := dite_eq_left_of_eq_true (eq_true hne_rads)
        rw [Metric.mem_closedBall, hk_eq]
        exact (le_max' rads _ hx_mem).trans (Nat.le_ceil _)
      · rintro ⟨k, hk⟩
        have hsub : ω.pts ⊆ ω.pts ∩ Metric.closedBall x₀ k := fun x hx ↦
          ⟨hx, by_contra fun hnot ↦ Set.eq_empty_iff_forall_notMem.mp hk x ⟨hx, hnot⟩⟩
        exact (ω.finite_inter Metric.isBounded_closedBall).subset hsub
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      measurableSet_pts_inter_eq_empty measurableSet_closedBall.compl
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have heq : {ω : PointConfig S | ω.pts.Finite} = Set.univ := by
      ext ω; simp [Set.toFinite]
    rw [heq]
    exact MeasurableSet.univ

private theorem finite_positiveSingletons_of_isFinite_integerValued {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]
    (hμ : μ.IsIntegerValued) : μ.positiveSingletons.Finite := by
  classical
  by_contra hinf
  have hinf' : μ.positiveSingletons.Infinite := hinf
  obtain ⟨k, hk⟩ := exists_nat_gt (μ Set.univ).toReal
  obtain ⟨t, hts, hcard⟩ := hinf'.exists_subset_card_eq (k + 1)
  have hle : ((k + 1 : ℕ) : ℝ≥0∞) ≤ μ Set.univ := by
    calc ((k + 1 : ℕ) : ℝ≥0∞)
        = ∑ _ ∈ t, (1 : ℝ≥0∞) := by simp [hcard]
      _ ≤ ∑ x ∈ t, μ {x} := Finset.sum_le_sum fun x hx ↦
          hμ.one_le_apply ((Measure.mem_positiveSingletons_iff μ x).mp (hts hx))
      _ = μ (↑t : Set S) := by
          rw [← measure_biUnion_finset
            (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            (fun x _ ↦ measurableSet_singleton x)]
          congr 1; ext y; simp
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  have hreal : (k + 1 : ℝ) ≤ (μ Set.univ).toReal := by
    have htr := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle
    rwa [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at htr
  linarith

theorem ae_finite_pts_poissonConfigMeasure {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (Λ₀ : Measure S) [IsFiniteMeasure Λ₀] :
    ∀ᵐ ω ∂(poissonConfigMeasure 1 Λ₀), ω.pts.Finite := by
  rw [poissonConfigMeasure_def]
  refine (ae_map_iff PointConfig.measurable_ofMeasure.aemeasurable
    measurableSet_finite_pts).mpr ?_
  have : IsFiniteMeasure ((1 : ℝ≥0) • Λ₀) := inferInstance
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ((1 : ℝ≥0) • Λ₀)
  filter_upwards [hprm.ae_lt_top MeasurableSet.univ (measure_lt_top ((1 : ℝ≥0) • Λ₀) Set.univ),
    hprm.ae_isIntegerValued] with μ hμ_univ hμ_int
  have hμ_lt : μ Set.univ < ∞ := hμ_univ
  have : IsFiniteMeasure μ := ⟨hμ_lt⟩
  classical
  rw [PointConfig.ofMeasure_def]
  split_ifs
  · exact finite_positiveSingletons_of_isFinite_integerValued hμ_int
  · simp

theorem ae_finite_jointFinset_refMeasure {p : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] :
    ∀ᵐ ω ∂(refMeasure Λ), ∀ i : Fin p, (ω i).pts.Finite := by
  rw [refMeasure_def, ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun j ↦ poissonConfigMeasure 1 (Λ j)) i).quasiMeasurePreserving.ae
    (ae_finite_pts_poissonConfigMeasure (Λ i))

/-! ### Measurability of `modelDensity ... (jointFinset ω)` on `Fin p → PointConfig (Plane × ℝ)` -/

private theorem measurableSet_cardSlice {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] (n : ℕ) :
    MeasurableSet {ω : PointConfig S | ω.pts.Finite ∧ ω.pts.ncard = n} := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have heq : {ω : PointConfig S | ω.pts.Finite ∧ ω.pts.ncard = n} =
        ⋃ k : ℕ, ({ω : PointConfig S | ω.pts ∩ (Metric.closedBall x₀ k)ᶜ = ∅} ∩
          {ω : PointConfig S | (ω.pts ∩ Metric.closedBall x₀ k).ncard = n}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨hfin, hcard⟩
        let rads := hfin.toFinset.image (fun x ↦ dist x x₀)
        let k : ℕ := if h : rads.Nonempty then ⌈rads.max' h⌉₊ else 0
        have hsub : ω.pts ⊆ Metric.closedBall x₀ k := by
          intro x hx
          have hx_mem : dist x x₀ ∈ rads := mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
          have hne_rads : rads.Nonempty := ⟨_, hx_mem⟩
          have hk_eq : k = ⌈rads.max' hne_rads⌉₊ := dite_eq_left_of_eq_true (eq_true hne_rads)
          rw [Metric.mem_closedBall, hk_eq]
          exact (le_max' rads _ hx_mem).trans (Nat.le_ceil _)
        refine ⟨k, Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ hx2 (hsub hx1), ?_⟩
        rwa [Set.inter_eq_left.mpr hsub]
      · rintro ⟨k, hk_empty, hk_card⟩
        have hsub : ω.pts ⊆ Metric.closedBall x₀ k := fun x hx ↦
          by_contra fun hnot ↦ Set.eq_empty_iff_forall_notMem.mp hk_empty x ⟨hx, hnot⟩
        have hfin : ω.pts.Finite :=
          (ω.finite_inter Metric.isBounded_closedBall).subset (fun x hx ↦ ⟨hx, hsub hx⟩)
        refine ⟨hfin, ?_⟩
        rwa [← Set.inter_eq_left.mpr hsub]
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ (measurableSet_pts_inter_eq_empty
      measurableSet_closedBall.compl).inter ?_
    exact (measurable_ncard_inter_of_isBounded Metric.isBounded_closedBall
      measurableSet_closedBall) (measurableSet_singleton n)
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have hfin_all : ∀ ω : PointConfig S, ω.pts.Finite ∧ ω.pts.ncard = 0 := by
      intro ω
      have hempty : ω.pts = ∅ := Set.eq_empty_of_isEmpty _
      simp [hempty]
    by_cases hn : n = 0
    · subst hn
      have : {ω : PointConfig S | ω.pts.Finite ∧ ω.pts.ncard = 0} = Set.univ := by
        ext ω
        exact iff_true_intro (hfin_all ω)
      rw [this]
      exact MeasurableSet.univ
    · have : {ω : PointConfig S | ω.pts.Finite ∧ ω.pts.ncard = n} = ∅ := by
        ext ω
        exact iff_false_intro fun h ↦ hn (h.2.symm.trans (hfin_all ω).2)
      rw [this]
      exact MeasurableSet.empty

private theorem measurable_of_countable_partition {Ω α ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] {S : ι → Set Ω} (hSm : ∀ c, MeasurableSet (S c))
    (hScov : ∀ ω : Ω, ∃ c, ω ∈ S c) {f : Ω → α} {g : ι → Ω → α}
    (hgm : ∀ c, Measurable (g c)) (hfg : ∀ c, ∀ ω ∈ S c, f ω = g c ω) :
    Measurable f := by
  intro A hA
  have heq : f ⁻¹' A = ⋃ c : ι, (S c ∩ (g c) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      obtain ⟨c, hc⟩ := hScov ω
      exact ⟨c, hc, hfg c ω hc ▸ hω⟩
    · rintro ⟨c, hc, hgc⟩
      rwa [hfg c ω hc]
  rw [heq]
  exact MeasurableSet.iUnion fun c ↦ (hSm c).inter (hgm c hA)

private theorem measurable_finset_max' {Ω ι : Type*} [MeasurableSpace Ω]
    (T : Finset ι) (hT : T.Nonempty) (g : ι → Ω → ℝ) (hg : ∀ t ∈ T, Measurable (g t)) :
    Measurable fun ω ↦ (T.image (fun t ↦ g t ω)).max' (hT.image _) := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.image_singleton, Finset.max'_singleton] using hg a (mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : (fun ω ↦ ((Finset.cons a s ha).image (fun t ↦ g t ω)).max'
        (⟨_, mem_image_of_mem _ (mem_cons_self a s)⟩)) =
        fun ω ↦ max (g a ω) ((s.image (fun t ↦ g t ω)).max' (hs.image _)) := by
      funext ω
      simp only [Finset.cons_eq_insert, Finset.image_insert]
      exact Finset.max'_insert _ _ (hs.image _)
    rw [hcons]
    exact (hg a (mem_cons_self a s)).max
      (ih (fun t ht ↦ hg t (mem_cons_of_mem ht)))

private theorem saturatedSum_image_of_injective {I α : Type*} [DecidableEq α]
    {f : I → α} (hf : Function.Injective f) (w : α → ℝ) (S₀ : Finset I) (N : ℕ∞) :
    let T := S₀.powerset.filter (fun t ↦ (t.card : ℕ∞) ≤ N)
    have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S₀, by simp⟩⟩
    saturatedSum w (S₀.image f) N =
      (T.image (fun t ↦ ∑ r ∈ t, w (f r))).max' (hT.image _) := by
  classical
  intro T hT
  apply le_antisymm
  · rw [saturatedSum_le_iff]
    intro η hη hcard
    let t : Finset I := S₀.filter (fun r ↦ f r ∈ η)
    have ht_eq : t.image f = η := by
      ext y
      rw [mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact (mem_filter.mp hr).2
      · intro hy
        obtain ⟨r, hr, rfl⟩ := mem_image.mp (hη hy)
        exact ⟨r, mem_filter.mpr ⟨hr, hy⟩, rfl⟩
    have ht_mem : t ∈ T := by
      rw [mem_filter, mem_powerset]
      refine ⟨filter_subset _ _, ?_⟩
      have hcard_t : t.card = η.card := by
        rw [← ht_eq, card_image_of_injective t hf]
      rwa [hcard_t]
    have hsum_eq : ∑ y ∈ η, w y = ∑ r ∈ t, w (f r) := by
      rw [← ht_eq, sum_image (fun a _ b _ hab ↦ hf hab)]
    rw [hsum_eq]
    exact le_max' _ _ (mem_image_of_mem (fun t ↦ ∑ r ∈ t, w (f r)) ht_mem)
  · rw [max'_le_iff]
    intro y hy
    rcases mem_image.mp hy with ⟨t, ht, rfl⟩
    rw [mem_filter, mem_powerset] at ht
    have hcard' : ((t.image f).card : ℕ∞) ≤ N := by
      rw [card_image_of_injective t hf]
      exact ht.2
    have hsum_eq : ∑ r ∈ t, w (f r) = ∑ y ∈ t.image f, w y :=
      (sum_image (fun a _ b _ hab ↦ hf hab)).symm
    rw [hsum_eq]
    exact sum_le_saturatedSum w (image_subset_image ht.1) hcard'

private theorem measurable_saturatedSum_eval {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (sp : I → Fin p)
    {W : Fin p → Fin p → Individual p → Individual p → ℝ}
    (hW : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      W i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2))
    (N : ℕ∞) (q : I) (i₂ : Fin p) :
    let evalPts : (I → Plane × ℝ) → I → Individual p := fun y r ↦ ((y r).1, sp r, (y r).2)
    let S₀ : Finset I := (Finset.univ.erase q).filter (fun r ↦ sp r = i₂)
    let T := S₀.powerset.filter (fun t ↦ (t.card : ℕ∞) ≤ N)
    have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S₀, by simp⟩⟩
    Measurable fun y : I → Plane × ℝ ↦
      (T.image (fun t ↦ ∑ r ∈ t, W (sp q) i₂ (evalPts y q) (evalPts y r))).max' (hT.image _) := by
  intro evalPts S₀ T hT
  refine measurable_finset_max' T hT _ fun t ht ↦ ?_
  refine Finset.measurable_sum t fun r hr ↦ ?_
  have hr_sub : sp r = i₂ := (mem_filter.mp ((mem_powerset.mp (mem_filter.mp ht).1) hr)).2
  have hmeas_r : Measurable fun y : I → Plane × ℝ ↦
      W (sp q) (sp r) (evalPts y q) (evalPts y r) := by
    have hp : Measurable fun y : I → Plane × ℝ ↦ (y q, y r) :=
      (measurable_pi_apply q).prodMk (measurable_pi_apply r)
    dsimp only [evalPts]
    exact (hW (sp q) (sp r)).comp hp
  simpa only [hr_sub] using hmeas_r

theorem measurable_jointModelDensity_of {p K : ℕ} (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ)
    {Wu Wv : Fin p → Fin p → Individual p → Individual p → ℝ}
    (hWu : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wu i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2))
    (hWv : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wv i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2))
    (N : ℕ∞) (α γ : Fin p → Fin p → ℝ) (C : ℝ) :
    Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β
        (fun i₂ z η ↦ saturatedSum (fun w ↦ Wu (indSpecies z) i₂ z w) η N)
        (fun i₂ z η ↦ saturatedSum (fun w ↦ Wv (indSpecies z) i₂ z w) η N)
        α γ C (jointFinset ω) := by
  let slice : (Fin p → Bool) × (Fin p → ℕ) → Set (Fin p → PointConfig (Plane × ℝ)) :=
    fun c ↦ {ω | ∀ i : Fin p,
      if c.1 i then (ω i).pts.Finite ∧ (ω i).pts.ncard = c.2 i else ¬ (ω i).pts.Finite}
  have hSm : ∀ c, MeasurableSet (slice c) := fun c ↦ by
    have heq : slice c = ⋂ i : Fin p, (fun ω : Fin p → PointConfig (Plane × ℝ) ↦ ω i) ⁻¹'
        (if c.1 i then {η : PointConfig (Plane × ℝ) | η.pts.Finite ∧ η.pts.ncard = c.2 i}
         else {η : PointConfig (Plane × ℝ) | ¬ η.pts.Finite}) := by
      ext ω; simp only [slice, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun i ↦ ?_
      cases c.1 i <;> rfl
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ measurable_pi_apply i ?_
    cases c.1 i
    · exact measurableSet_finite_pts.compl
    · exact measurableSet_cardSlice (c.2 i)
  have hScov : ∀ ω : Fin p → PointConfig (Plane × ℝ), ∃ c, ω ∈ slice c := by
    classical
    intro ω
    refine ⟨(fun i ↦ decide (ω i).pts.Finite, fun i ↦ (ω i).pts.ncard), fun i ↦ ?_⟩
    by_cases hfin : (ω i).pts.Finite <;> simp [hfin]
  let I (c : (Fin p → Bool) × (Fin p → ℕ)) := (i : Fin p) × Fin (if c.1 i then c.2 i else 0)
  let decode (c : (Fin p → Bool) × (Fin p → ℕ))
      (ω : Fin p → PointConfig (Plane × ℝ)) : I c → Plane × ℝ :=
    fun q ↦ kthPt (ω q.1) q.2.1
  have hdec_m (c : (Fin p → Bool) × (Fin p → ℕ)) : Measurable (decode c) :=
    Measurable.of_eval fun q : I c ↦ (measurable_kthPt q.2.1).comp (measurable_pi_apply q.1)
  let evalPts (c : (Fin p → Bool) × (Fin p → ℕ)) (y : I c → Plane × ℝ) (q : I c) :
      Individual p := ((y q).1, q.1, (y q).2)
  let polyFn (c : (Fin p → Bool) × (Fin p → ℕ)) (y : I c → Plane × ℝ) : ℝ :=
    C * Real.exp
      ((∑ q : I c, (β₀ q.1 + ∑ k : Fin K, β q.1 k * X k (y q).1)) +
      (∑ i₂ : Fin p, ∑ q : I c,
        let S₀ := (Finset.univ.erase q).filter (fun r : I c ↦ r.1 = i₂)
        let T := S₀.powerset.filter (fun t ↦ (t.card : ℕ∞) ≤ N)
        have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S₀, by simp⟩⟩
        α q.1 i₂ * (T.image (fun t ↦ ∑ r ∈ t,
          Wu q.1 i₂ (evalPts c y q) (evalPts c y r))).max' (hT.image _)) +
      (∑ i₂ : Fin p, ∑ q : I c,
        let S₀ := (Finset.univ.erase q).filter (fun r : I c ↦ r.1 = i₂)
        let T := S₀.powerset.filter (fun t ↦ (t.card : ℕ∞) ≤ N)
        have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S₀, by simp⟩⟩
        γ q.1 i₂ * (T.image (fun t ↦ ∑ r ∈ t,
          Wv q.1 i₂ (evalPts c y q) (evalPts c y r))).max' (hT.image _)))
  have hpoly_m (c : (Fin p → Bool) × (Fin p → ℕ)) : Measurable (polyFn c) := by
    refine measurable_const.mul (Real.continuous_exp.measurable.comp ?_)
    refine (Finset.measurable_sum _ fun q _ ↦ measurable_const.add
      (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((hX k).comp ((measurable_fst (α := Plane) (β := ℝ)).comp
          (measurable_pi_apply q))))).add ?_ |>.add ?_
    · refine Finset.measurable_sum _ fun i₂ _ ↦ Finset.measurable_sum _ fun q _ ↦ ?_
      exact measurable_const.mul (measurable_saturatedSum_eval Sigma.fst hWu N q i₂)
    · refine Finset.measurable_sum _ fun i₂ _ ↦ Finset.measurable_sum _ fun q _ ↦ ?_
      exact measurable_const.mul (measurable_saturatedSum_eval Sigma.fst hWv N q i₂)
  refine measurable_of_countable_partition hSm hScov (fun c ↦ (hpoly_m c).comp (hdec_m c)) ?_
  classical
  intro c ω hω
  let y := decode c ω
  have hinj : Function.Injective (evalPts c y) := by
    intro q₁ q₂ hEq
    have hsp : q₁.1 = q₂.1 := by
      simpa only [evalPts, indSpecies_mk] using congrArg indSpecies hEq
    cases q₁ with
    | mk i₁ k₁ =>
      cases q₂ with
      | mk i₂ k₂ =>
        dsimp only at hsp
        subst hsp
        have hi := hω i₁
        cases hb : c.1 i₁
        · exact Fin.elim0 (Fin.cast (by simp [hb]) k₁)
        · simp only [hb, ite_true] at hi
          have hcard : hi.1.toFinset.card = c.2 i₁ := by
            rw [← Set.ncard_coe_finset, hi.1.coe_toFinset, hi.2]
          have hxy : kthPt (ω i₁) k₁.1 = kthPt (ω i₁) k₂.1 := by
            have h1 := congrArg (fun z : Individual p ↦ z.1) hEq
            have h2 := congrArg (fun z : Individual p ↦ z.2.2) hEq
            dsimp only [evalPts, y, decode] at h1 h2
            exact Prod.ext h1 h2
          have hkinj := kthPt_injOn_of_finite hi.1
          have hk_lt₁ : k₁.1 < hi.1.toFinset.card := by
            rw [hcard]; simpa only [I, hb, ite_true] using k₁.2
          have hk_lt₂ : k₂.1 < hi.1.toFinset.card := by
            rw [hcard]; simpa only [I, hb, ite_true] using k₂.2
          have hk12 : k₁.1 = k₂.1 := by
            have hfin_eq : (⟨k₁.1, hk_lt₁⟩ : Fin hi.1.toFinset.card) =
                ⟨k₂.1, hk_lt₂⟩ := hkinj hxy
            exact congrArg (Fin.val : Fin hi.1.toFinset.card → ℕ) hfin_eq
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hk12))
  have hjoint : jointFinset ω = (Finset.univ : Finset (I c)).image (evalPts c y) := by
    ext z
    rw [mem_jointFinset_iff, mem_image]
    constructor
    · intro hz
      have hi := hω z.2.1
      cases hb : c.1 z.2.1
      · simp only [hb, Bool.false_eq_true, ite_false] at hi
        rw [configFinset_of_infinite hi] at hz; simp at hz
      · simp only [hb, ite_true] at hi
        rw [configFinset_of_finite hi.1, ← image_kthPt_eq_toFinset hi.1, mem_image] at hz
        rcases hz with ⟨k, _, hkz⟩
        have hcard : hi.1.toFinset.card = c.2 z.2.1 := by
          rw [← Set.ncard_coe_finset, hi.1.coe_toFinset, hi.2]
        let q : I c := ⟨z.2.1, ⟨k.1, by simp only [hb, ite_true]; omega⟩⟩
        refine ⟨q, mem_univ _, ?_⟩
        change ((kthPt (ω z.2.1) k.1).1, z.2.1, (kthPt (ω z.2.1) k.1).2) = z
        rw [hkz]
    · rintro ⟨q, _, rfl⟩
      have hi := hω q.1
      cases hb : c.1 q.1
      · exact Fin.elim0 (Fin.cast (by simp [hb]) q.2)
      · simp only [hb, ite_true] at hi
        have hcard : hi.1.toFinset.card = c.2 q.1 := by
          rw [← Set.ncard_coe_finset, hi.1.coe_toFinset, hi.2]
        have hq_lt : q.2.1 < hi.1.toFinset.card := by
          rw [hcard]; simpa only [I, hb, ite_true] using q.2.2
        change kthPt (ω q.1) q.2.1 ∈ configFinset (ω q.1)
        rw [configFinset_of_finite hi.1, ← image_kthPt_eq_toFinset hi.1, mem_image]
        exact ⟨⟨q.2.1, hq_lt⟩, mem_univ _, rfl⟩
  rw [modelDensity_def, modelLogWeight_def, hjoint]
  dsimp only [polyFn]
  congr 2
  have hcov_eq :
      ∑ z ∈ (Finset.univ : Finset (I c)).image (evalPts c y),
        covariateLogIntensity β₀ X β (indLoc z) (indSpecies z) =
      ∑ q : I c, (β₀ q.1 + ∑ k : Fin K, β q.1 k * X k (y q).1) := by
    rw [sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine sum_congr rfl fun q _ ↦ ?_
    simp [covariateLogIntensity_def, evalPts]
  have hinter_eq (W : Fin p → Fin p → Individual p → Individual p → ℝ)
      (M : Fin p → Fin p → ℝ) :
      ∑ i₂ : Fin p, ∑ z ∈ (Finset.univ : Finset (I c)).image (evalPts c y),
        M (indSpecies z) i₂ *
          saturatedSum (fun w ↦ W (indSpecies z) i₂ z w)
            (speciesSubconfig (((Finset.univ : Finset (I c)).image (evalPts c y)).erase z) i₂) N =
      ∑ i₂ : Fin p, ∑ q : I c,
        let S₀ := (Finset.univ.erase q).filter (fun r : I c ↦ r.1 = i₂)
        let T := S₀.powerset.filter (fun t ↦ (t.card : ℕ∞) ≤ N)
        have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset S₀, by simp⟩⟩
        M q.1 i₂ * (T.image (fun t ↦ ∑ r ∈ t,
          W q.1 i₂ (evalPts c y q) (evalPts c y r))).max' (hT.image _) := by
    refine sum_congr rfl fun i₂ _ ↦ ?_
    rw [sum_image (fun a _ b _ hab ↦ hinj hab)]
    refine sum_congr rfl fun q _ ↦ ?_
    have hsp_eq : speciesSubconfig
        (((Finset.univ : Finset (I c)).image (evalPts c y)).erase (evalPts c y q)) i₂ =
        ((Finset.univ.erase q).filter (fun r : I c ↦ r.1 = i₂)).image (evalPts c y) := by
      ext w
      rw [mem_speciesSubconfig, mem_erase, mem_image, mem_image]
      constructor
      · rintro ⟨⟨hne, r, _, rfl⟩, hr⟩
        refine ⟨r, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h ↦ hne (congrArg _ h), mem_univ _⟩, ?_⟩,
          rfl⟩
        simpa [evalPts, indSpecies_mk] using hr
      · rintro ⟨r, hr, rfl⟩
        rw [mem_filter, mem_erase] at hr
        exact ⟨⟨fun h ↦ hr.1.1 (hinj h), r, mem_univ _, rfl⟩,
          by simpa [evalPts, indSpecies_mk] using hr.2⟩
    rw [indSpecies_mk, hsp_eq,
      saturatedSum_image_of_injective hinj (fun w ↦ W q.1 i₂ (evalPts c y q) w) _ N]
  rw [hcov_eq, hinter_eq Wu α, hinter_eq Wv γ]

theorem measurable_jointModelDensity_unmarked {p K : ℕ} (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ : ∀ i j, Measurable (φ i j)) (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) :
    Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C (jointFinset ω) := by
  let Wu : Fin p → Fin p → Individual p → Individual p → ℝ :=
    fun i₁ i₂ z w ↦ φ i₁ i₂ ‖indLoc z - indLoc w‖
  let Wv : Fin p → Fin p → Individual p → Individual p → ℝ :=
    fun i₁ i₂ z w ↦ ψ i₁ i₂ ‖indLoc z - indLoc w‖
  have hWu : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wu i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2) := by
    intro i₁ i₂
    dsimp only [Wu]
    simp_rw [indLoc_mk]
    exact (hφ i₁ i₂).comp (continuous_norm.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hWv : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wv i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2) := by
    intro i₁ i₂
    dsimp only [Wv]
    simp_rw [indLoc_mk]
    exact (hψ i₁ i₂).comp (continuous_norm.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
  have hu_eq : unmarkedU φ N =
      fun i₂ z η ↦ saturatedSum (fun w ↦ Wu (indSpecies z) i₂ z w) η N := by
    ext i₂ z η; rw [unmarkedU_def]
  have hv_eq : unmarkedV ψ N =
      fun i₂ z η ↦ saturatedSum (fun w ↦ Wv (indSpecies z) i₂ z w) η N := by
    ext i₂ z η; rw [unmarkedV_def]
  simp_rw [hu_eq, hv_eq]
  exact measurable_jointModelDensity_of β₀ hX β (Wu := Wu) (Wv := Wv) hWu hWv N α γ C

theorem measurable_jointModelDensity_marked {p K : ℕ} (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ : ∀ i j, Measurable (φ i j)) (hψ : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) :
    Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C (jointFinset ω) := by
  let Wu : Fin p → Fin p → Individual p → Individual p → ℝ :=
    fun i₁ i₂ z w ↦ φ i₁ i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))
  let Wv : Fin p → Fin p → Individual p → Individual p → ℝ :=
    fun i₁ i₂ z w ↦ ψ i₁ i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))
  have hratio : Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      2 * ‖r.1.1 - r.2.1‖ / (r.1.2 + r.2.2) :=
    (measurable_const.mul (continuous_norm.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))).div
      ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))
  have hWu : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wu i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2) := by
    intro i₁ i₂
    dsimp only [Wu]
    simp_rw [indLoc_mk, indMark_mk]
    exact (hφ i₁ i₂).comp hratio
  have hWv : ∀ i₁ i₂, Measurable fun r : (Plane × ℝ) × (Plane × ℝ) ↦
      Wv i₁ i₂ (r.1.1, i₁, r.1.2) (r.2.1, i₂, r.2.2) := by
    intro i₁ i₂
    dsimp only [Wv]
    simp_rw [indLoc_mk, indMark_mk]
    exact (hψ i₁ i₂).comp hratio
  have hu_eq : markedU φ N =
      fun i₂ z η ↦ saturatedSum (fun w ↦ Wu (indSpecies z) i₂ z w) η N := by
    ext i₂ z η; rw [markedU_def]
  have hv_eq : markedV ψ N =
      fun i₂ z η ↦ saturatedSum (fun w ↦ Wv (indSpecies z) i₂ z w) η N := by
    ext i₂ z η; rw [markedV_def]
  simp_rw [hu_eq, hv_eq]
  exact measurable_jointModelDensity_of β₀ hX β (Wu := Wu) (Wv := Wv) hWu hWv N α γ C

/-! ### Exponential tilting of finite diffuse Poisson point processes -/

/-- Exponentially tilted Gibbs density $\prod_{x \in \omega.\mathrm{pts}} e^{g(x)}$ with respect
to a unit-rate Poisson point process (returning `0` on the null event of infinite
configurations). -/
noncomputable def tiltedDensity {S : Type*} [Bornology S]
    (g : S → ℝ) (ω : PointConfig S) : ℝ≥0∞ := by
  classical
  exact if h : ω.pts.Finite then ENNReal.ofReal (Real.exp (∑ x ∈ h.toFinset, g x)) else 0

theorem tiltedDensity_of_finite {S : Type*} [Bornology S]
    (g : S → ℝ) {ω : PointConfig S} (hfin : ω.pts.Finite) :
    tiltedDensity g ω = ENNReal.ofReal (Real.exp (∑ x ∈ hfin.toFinset, g x)) := by
  classical
  rw [tiltedDensity, dite_eq_left_of_eq_true (eq_true hfin)]

theorem tiltedDensity_of_infinite {S : Type*} [Bornology S]
    (g : S → ℝ) {ω : PointConfig S} (hinf : ¬ ω.pts.Finite) :
    tiltedDensity g ω = 0 := by
  classical
  rw [tiltedDensity, dite_eq_right_of_eq_false (eq_false hinf)]

private theorem measurable_tiltedDensity_nonempty {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] [Nonempty S] {g : S → ℝ} (hg : Measurable g) :
    Measurable (tiltedDensity g) := by
  classical
  let S_all : Option ℕ → Set (PointConfig S)
    | none => {ω | ¬ ω.pts.Finite}
    | some n => {ω | ω.pts.Finite ∧ ω.pts.ncard = n}
  let G_all : Option ℕ → PointConfig S → ℝ≥0∞
    | none => fun _ ↦ 0
    | some n => fun ω ↦ ENNReal.ofReal (Real.exp (∑ k : Fin n, g (kthPt ω k.1)))
  have hSm : ∀ c, MeasurableSet (S_all c)
    | none => measurableSet_finite_pts.compl
    | some n => measurableSet_cardSlice n
  have hScov : ∀ ω : PointConfig S, ∃ c, ω ∈ S_all c := by
    intro ω
    by_cases hfin : ω.pts.Finite
    · exact ⟨some ω.pts.ncard, hfin, rfl⟩
    · exact ⟨none, hfin⟩
  have hGm : ∀ c, Measurable (G_all c)
    | none => measurable_const
    | some n => ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum _ fun k _ ↦ hg.comp (measurable_kthPt k.1)))
  refine measurable_of_countable_partition hSm hScov hGm ?_
  intro c ω hω
  cases c with
  | none => exact tiltedDensity_of_infinite g hω
  | some n =>
    rcases hω with ⟨hfin, hcard⟩
    have hcard' : hfin.toFinset.card = n := by
      rw [← hcard, ← Set.ncard_coe_finset, hfin.coe_toFinset]
    have hsum : ∑ x ∈ hfin.toFinset, g x = ∑ k : Fin n, g (kthPt ω k.1) := by
      rw [← image_kthPt_eq_toFinset hfin,
        sum_image (fun a _ b _ hab ↦ kthPt_injOn_of_finite hfin hab)]
      refine Fintype.sum_equiv (finCongr hcard') _ _ fun k ↦ ?_
      rfl
    rw [tiltedDensity_of_finite g hfin, hsum]

theorem measurable_tiltedDensity {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {g : S → ℝ} (hg : Measurable g) :
    Measurable (tiltedDensity g) := by
  classical
  by_cases hne : Nonempty S
  · exact measurable_tiltedDensity_nonempty hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have hconst : tiltedDensity g = fun _ ↦ 1 := by
      ext ω
      have hfin : ω.pts.Finite := Set.toFinite _
      have hempty : hfin.toFinset = ∅ := Finset.eq_empty_of_isEmpty _
      rw [tiltedDensity_of_finite g hfin, hempty, sum_empty, Real.exp_zero, ENNReal.ofReal_one]
    rw [hconst]
    exact measurable_const

private theorem ae_pairwise_ne_infinitePi {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    (Q : Measure S) [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ i j : ℕ, i ≠ j → x i ≠ x j := by
  have hpair : ∀ p : ℕ × ℕ,
      ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ Q), p.1 ≠ p.2 → x p.1 ≠ x p.2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ False.elim (h hij)
    · filter_upwards [TauCeti.Probability.ae_eval_ne_eval_infinitePi
        (fun _ : ℕ ↦ Q) hij] with x hx _
      exact hx
  filter_upwards [ae_all_iff.mpr hpair] with x hx i j hij
  exact hx (i, j) hij

private theorem tilted_laplace_identity {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (Λ₀ : Measure S) [IsFiniteMeasure Λ₀]
    [NullSingletonClass Λ₀] {g : S → ℝ} (hg : Measurable g)
    (hg_int : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀ < ∞)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, tiltedDensity g ω * (ENNReal.expNeg (∫⁻ y, f y ∂ω.toMeasure) : ℝ≥0∞)
        ∂poissonConfigMeasure 1 Λ₀ =
      ENNReal.ofReal (Real.exp
        ((∫⁻ x, ENNReal.ofReal (Real.exp (g x)) * (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ₀).toReal -
          (Λ₀ Set.univ).toReal)) := by
  classical
  by_cases hΛ0 : Λ₀ Set.univ = 0
  · have hΛ : Λ₀ = 0 := Measure.measure_univ_eq_zero.mp hΛ0
    subst hΛ
    rw [poissonConfigMeasure_zero_right, lintegral_dirac']
    · have hfin0 : (PointConfig.empty : PointConfig S).pts.Finite := by simp
      have hto0 : hfin0.toFinset = ∅ := by simp
      rw [tiltedDensity_of_finite g hfin0, hto0, sum_empty, Real.exp_zero, ENNReal.ofReal_one,
        PointConfig.toMeasure_empty, lintegral_zero_measure, ENNReal.expNeg_zero, ENNReal.coe_one,
        mul_one]
      simp
    · exact (measurable_tiltedDensity hg).mul
        (Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure hf)
  · let r : ℝ≥0 := (Λ₀ Set.univ).toNNReal
    let Q : Measure S := (Λ₀ Set.univ)⁻¹ • Λ₀
    have hΛ_ne_top : Λ₀ Set.univ ≠ ∞ := measure_ne_top Λ₀ Set.univ
    have hr_pos : 0 < r := ENNReal.toNNReal_pos hΛ0 hΛ_ne_top
    have hQ_prob : IsProbabilityMeasure Q := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 hΛ_ne_top]⟩
    have hQ_null : NullSingletonClass Q := ⟨fun x ↦ by
      rw [smul_apply, smul_eq_mul, measure_singleton, mul_zero]⟩
    have hrQ : (r : ℝ≥0∞) • Q = Λ₀ := by
      rw [ENNReal.coe_toNNReal hΛ_ne_top, smul_smul, ENNReal.mul_inv_cancel hΛ0 hΛ_ne_top, one_smul]
    have hmap : poissonConfigMeasure 1 Λ₀ =
        (TauCeti.Probability.finitePoissonLaw r Q).map PointConfig.ofMeasure := by
      rw [poissonConfigMeasure_def, poissonLaw_one_smul Λ₀,
        poissonLaw_eq_finitePoissonLawOf_local, Measure.finitePoissonLawOf_def]
    have hM : Measurable fun μ : Measure S ↦
        tiltedDensity g (PointConfig.ofMeasure μ) *
          (ENNReal.expNeg (∫⁻ y, f y ∂(PointConfig.ofMeasure μ).toMeasure) : ℝ≥0∞) :=
      ((measurable_tiltedDensity hg).comp PointConfig.measurable_ofMeasure).mul
        (Measure.measurable_expNeg_lintegral
          (PointConfig.measurable_toMeasure.comp PointConfig.measurable_ofMeasure) hf)
    rw [hmap, lintegral_map (f := fun ω : PointConfig S ↦
      tiltedDensity g ω * (ENNReal.expNeg (∫⁻ y, f y ∂ω.toMeasure) : ℝ≥0∞))
      ((measurable_tiltedDensity hg).mul
        (Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure hf))
      PointConfig.measurable_ofMeasure,
      TauCeti.Probability.lintegral_finitePoissonLaw r Q hM]
    let w : S → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (g x)) * (ENNReal.expNeg (f x) : ℝ≥0∞)
    have hw_m : Measurable w :=
      (ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hg)).mul
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
    have hinner (n : ℕ) :
        ∫⁻ x : ℕ → S,
          tiltedDensity g (PointConfig.ofMeasure (∑ i ∈ Finset.range n, Measure.dirac (x i))) *
            (ENNReal.expNeg (∫⁻ y, f y ∂(PointConfig.ofMeasure
              (∑ i ∈ Finset.range n, Measure.dirac (x i))).toMeasure) : ℝ≥0∞)
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
          (∫⁻ y, w y ∂Q) ^ n := by
      have hae : (fun x : ℕ → S ↦
          tiltedDensity g (PointConfig.ofMeasure (∑ i ∈ Finset.range n, Measure.dirac (x i))) *
            (ENNReal.expNeg (∫⁻ y, f y ∂(PointConfig.ofMeasure
              (∑ i ∈ Finset.range n, Measure.dirac (x i))).toMeasure) : ℝ≥0∞)) =ᵐ[
            Measure.infinitePi (fun _ : ℕ ↦ Q)]
          fun x ↦ ∏ i ∈ Finset.range n, w (x i) := by
        filter_upwards [ae_pairwise_ne_infinitePi Q] with x hx_ne
        let μ : Measure S := ∑ i ∈ Finset.range n, Measure.dirac (x i)
        have hint_μ : μ.IsIntegerValued :=
          Finset.isIntegerValued_sum _ fun _ _ ↦ Measure.isIntegerValued_dirac _
        have hsimp_μ : ∀ y : S, μ {y} ≤ 1 := by
          intro y
          change (∑ i ∈ Finset.range n, Measure.dirac (x i)) {y} ≤ 1
          rw [FunLike.coe_sum, Finset.sum_apply]
          by_cases hy : ∃ i ∈ Finset.range n, y = x i
          · rcases hy with ⟨i₀, hi₀, rfl⟩
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hji
              simp [hx_ne i₀ j hji.symm]
            · intro hi₀'; exact False.elim (hi₀' hi₀)
          · push Not at hy
            rw [Finset.sum_eq_zero]
            · exact zero_le_one
            · intro j hj
              simp [hy j hj]
        rw [PointConfig.toMeasure_ofMeasure hint_μ hsimp_μ]
        have hpos_eq : μ.positiveSingletons = ↑((Finset.range n).image x) := by
          ext y
          rw [Measure.mem_positiveSingletons_iff, Finset.mem_coe, mem_image]
          change (∑ i ∈ Finset.range n, Measure.dirac (x i)) {y} ≠ 0 ↔ _
          rw [FunLike.coe_sum, Finset.sum_apply]
          constructor
          · intro hne0
            by_contra hnot
            push Not at hnot
            exact hne0 (Finset.sum_eq_zero fun j hj ↦ by
              simp [Ne.symm (hnot j hj)])
          · rintro ⟨i₀, hi₀, rfl⟩
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hji; simp [hx_ne i₀ j hji.symm]
            · intro hi₀'; exact False.elim (hi₀' hi₀)
        have hpts_eq : (PointConfig.ofMeasure μ).pts = ↑((Finset.range n).image x) := by
          have hlf : ProbabilityTheory.IsLocallyFiniteSet μ.positiveSingletons :=
            ProbabilityTheory.PointConfig.isLocallyFiniteSet_positiveSingletons hint_μ
          have hcond : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ (∀ y, μ {y} ≤ 1) ∧
              ProbabilityTheory.IsLocallyFiniteSet μ.positiveSingletons :=
            ⟨inferInstance, hint_μ, hsimp_μ, hlf⟩
          rw [PointConfig.ofMeasure_def, dite_eq_left_of_eq_true (eq_true hcond)]
          exact hpos_eq
        have hfin_pts : (PointConfig.ofMeasure μ).pts.Finite := by
          rw [hpts_eq]; exact Finset.finite_toSet _
        have htoFinset_eq : hfin_pts.toFinset = (Finset.range n).image x := by
          ext y; simp [hpts_eq]
        have hlint_sum : ∀ m : ℕ,
            ∫⁻ y, f y ∂(∑ i ∈ Finset.range m, Measure.dirac (x i)) =
              ∑ i ∈ Finset.range m, f (x i) := by
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure, ih,
              lintegral_dirac' _ hf]
        rw [tiltedDensity_of_finite g hfin_pts, htoFinset_eq,
          sum_image (fun a _ b _ hab ↦ by_contra fun hne' ↦ hx_ne a b hne' hab),
          Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
          show ∫⁻ y, f y ∂μ = ∑ i ∈ Finset.range n, f (x i) from hlint_sum n,
          ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]
      rw [lintegral_congr_ae hae,
        lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _
          (iIndepFun_infinitePi fun _ ↦ hw_m) (fun i ↦ hw_m.comp (measurable_pi_apply i))]
      simp only [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) _).lintegral_comp hw_m,
        Finset.prod_const, Finset.card_range]
    simp_rw [hinner]
    let a : ℝ≥0∞ := ∫⁻ y, w y ∂Q
    have hra_eq : (r : ℝ≥0∞) * a = ∫⁻ y, w y ∂Λ₀ := by
      dsimp only [a]
      rw [← smul_eq_mul, ← lintegral_smul_measure, hrQ]
    have hra_lt_top : (r : ℝ≥0∞) * a < ∞ := by
      rw [hra_eq]
      refine (lintegral_mono fun y ↦ ?_).trans_lt hg_int
      exact mul_le_of_le_one_right' (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
    have ha_ne_top : a ≠ ∞ := fun ha_top ↦ by
      rw [ha_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr_pos.ne')] at hra_lt_top
      exact hra_lt_top.false
    have hpow (n : ℕ) : (∫⁻ y, w y ∂Q) ^ n = ENNReal.ofReal (a.toReal ^ n) := by
      change a ^ n = _
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha_ne_top]
    simp_rw [hpow]
    convert TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) r
      (TauCeti.Probability.hasSum_pow_poissonMeasure r a.toReal) using 1
    congr 2
    have h1 : (r : ℝ) * a.toReal = (∫⁻ y, w y ∂Λ₀).toReal := by
      rw [← hra_eq, ENNReal.toReal_mul, ENNReal.coe_toReal]
    have h2 : (r : ℝ) = (Λ₀ Set.univ).toReal := rfl
    linarith

theorem lintegral_exp_tilted_poissonConfigMeasure {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (Λ₀ : Measure S) [IsFiniteMeasure Λ₀]
    [NullSingletonClass Λ₀] {g : S → ℝ} (hg : Measurable g)
    (hg_int : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀ < ∞) :
    ∫⁻ ω, tiltedDensity g ω ∂poissonConfigMeasure 1 Λ₀ =
      ENNReal.ofReal (Real.exp
        ((∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀).toReal - (Λ₀ Set.univ).toReal)) := by
  have h0 := tilted_laplace_identity Λ₀ hg hg_int 0 measurable_const
  simpa only [Pi.zero_apply, lintegral_zero, ENNReal.expNeg_zero, ENNReal.coe_one,
    mul_one] using h0

/-- Finiteness of the unit-rate Poisson expectation of `tiltedDensity g` implies finiteness of
the tilted intensity measure `∫⁻ x, exp (g x) ∂Λ₀ < ∞`. -/
theorem lintegral_exp_lt_top_of_lintegral_tiltedDensity_lt_top {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (Λ₀ : Measure S) [IsFiniteMeasure Λ₀]
    {g : S → ℝ} (hg : Measurable g)
    (hfin : ∫⁻ ω, tiltedDensity g ω ∂poissonConfigMeasure 1 Λ₀ < ∞) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀ < ∞ := by
  classical
  by_cases hΛ0 : Λ₀ Set.univ = 0
  · have hΛ : Λ₀ = 0 := Measure.measure_univ_eq_zero.mp hΛ0
    subst hΛ
    simp
  · let r : ℝ≥0 := (Λ₀ Set.univ).toNNReal
    let Q : Measure S := (Λ₀ Set.univ)⁻¹ • Λ₀
    have hΛ_ne_top : Λ₀ Set.univ ≠ ∞ := measure_ne_top Λ₀ Set.univ
    have hr_pos : 0 < r := ENNReal.toNNReal_pos hΛ0 hΛ_ne_top
    have hQ_prob : IsProbabilityMeasure Q := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hΛ0 hΛ_ne_top]⟩
    have hrQ : (r : ℝ≥0∞) • Q = Λ₀ := by
      rw [ENNReal.coe_toNNReal hΛ_ne_top, smul_smul, ENNReal.mul_inv_cancel hΛ0 hΛ_ne_top, one_smul]
    have hmap : poissonConfigMeasure 1 Λ₀ =
        (TauCeti.Probability.finitePoissonLaw r Q).map PointConfig.ofMeasure := by
      rw [poissonConfigMeasure_def, poissonLaw_one_smul Λ₀,
        poissonLaw_eq_finitePoissonLawOf_local, Measure.finitePoissonLawOf_def]
    have hM : Measurable fun μ : Measure S ↦ tiltedDensity g (PointConfig.ofMeasure μ) :=
      (measurable_tiltedDensity hg).comp PointConfig.measurable_ofMeasure
    have hrepr : ∫⁻ ω, tiltedDensity g ω ∂poissonConfigMeasure 1 Λ₀ =
        ∫⁻ n : ℕ, ∫⁻ x : ℕ → S,
          tiltedDensity g (PointConfig.ofMeasure (∑ i ∈ Finset.range n, Measure.dirac (x i)))
          ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ∂poissonMeasure r := by
      rw [hmap, lintegral_map (measurable_tiltedDensity hg) PointConfig.measurable_ofMeasure,
        TauCeti.Probability.lintegral_finitePoissonLaw r Q hM]
    let F : ℕ → ℝ≥0∞ := fun n ↦
      ∫⁻ x : ℕ → S,
        tiltedDensity g (PointConfig.ofMeasure (∑ i ∈ Finset.range n, Measure.dirac (x i)))
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
    have hle : (poissonMeasure r) {1} * F 1 ≤
        ∫⁻ ω, tiltedDensity g ω ∂poissonConfigMeasure 1 Λ₀ := by
      rw [hrepr]
      calc (poissonMeasure r) {1} * F 1
          = ∫⁻ n in ({1} : Set ℕ), F n ∂poissonMeasure r := by
            rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
        _ ≤ ∫⁻ n, F n ∂poissonMeasure r := setLIntegral_le_lintegral {1} F
    have hF1 : F 1 = ∫⁻ y, ENNReal.ofReal (Real.exp (g y)) ∂Q := by
      have hfun : (fun x : ℕ → S ↦
          tiltedDensity g (PointConfig.ofMeasure (∑ i ∈ Finset.range 1, Measure.dirac (x i)))) =
          fun x : ℕ → S ↦ ENNReal.ofReal (Real.exp (g (x 0))) := by
        ext1 x
        have hsum : ∑ i ∈ Finset.range 1, Measure.dirac (x i) = Measure.dirac (x 0) := by
          simp
        rw [hsum]
        let μ : Measure S := Measure.dirac (x 0)
        have hint_μ : μ.IsIntegerValued := Measure.isIntegerValued_dirac (x 0)
        have hsimp_μ : ∀ y : S, μ {y} ≤ 1 := fun y ↦ by
          dsimp [μ]
          rw [Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply]
          split_ifs <;> norm_num
        have hlf : ProbabilityTheory.IsLocallyFiniteSet μ.positiveSingletons :=
          ProbabilityTheory.PointConfig.isLocallyFiniteSet_positiveSingletons hint_μ
        have hpos_eq : μ.positiveSingletons = {x 0} := by
          ext y
          rw [Measure.mem_positiveSingletons_iff, Set.mem_singleton_iff]
          dsimp [μ]
          rw [Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply]
          split_ifs with hy
          · simp only [Set.mem_singleton_iff] at hy
            simp [hy]
          · simp only [Set.mem_singleton_iff] at hy
            simp [Ne.symm hy]
        have hcond : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ (∀ y, μ {y} ≤ 1) ∧
            ProbabilityTheory.IsLocallyFiniteSet μ.positiveSingletons :=
          ⟨inferInstance, hint_μ, hsimp_μ, hlf⟩
        have hpts_eq : (PointConfig.ofMeasure μ).pts = {x 0} := by
          rw [PointConfig.ofMeasure_def, dite_eq_left_of_eq_true (eq_true hcond)]
          exact hpos_eq
        have hfin_pts : (PointConfig.ofMeasure μ).pts.Finite := by
          rw [hpts_eq]; exact Set.finite_singleton _
        have htoFinset_eq : hfin_pts.toFinset = {x 0} := by
          ext y; simp [hpts_eq]
        rw [tiltedDensity_of_finite g hfin_pts, htoFinset_eq, sum_singleton]
      dsimp only [F]
      rw [hfun]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).lintegral_comp
        (ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hg))
    have hp1_ne0 : (poissonMeasure r) {1} ≠ 0 :=
      (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff r 1).mpr (Or.inl hr_pos.ne')
    have hmul_lt : (poissonMeasure r) {1} * F 1 < ∞ := hle.trans_lt hfin
    have hF1_lt : F 1 < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hp1_ne0] at hmul_lt
      exact hmul_lt.false
    rw [← hrQ, lintegral_smul_measure, ← hF1]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hF1_lt

theorem withDensity_tiltedDensity_poissonConfigMeasure {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (Λ₀ : Measure S) [IsFiniteMeasure Λ₀]
    [NullSingletonClass Λ₀] {g : S → ℝ} (hg : Measurable g)
    (hg_int : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀ < ∞) :
    let Z := ∫⁻ ω, tiltedDensity g ω ∂poissonConfigMeasure 1 Λ₀
    let Λ₁ := Λ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x)))
    Z⁻¹ • (poissonConfigMeasure 1 Λ₀).withDensity (tiltedDensity g) =
      poissonConfigMeasure 1 Λ₁ := by
  intro Z Λ₁
  let P := Z⁻¹ • (poissonConfigMeasure 1 Λ₀).withDensity (tiltedDensity g)
  have hZ_eq : Z = ENNReal.ofReal (Real.exp
      ((∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀).toReal - (Λ₀ Set.univ).toReal)) :=
    lintegral_exp_tilted_poissonConfigMeasure Λ₀ hg hg_int
  have hZ_pos : 0 < Z := hZ_eq ▸ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hZ_ne_top : Z ≠ ∞ := hZ_eq ▸ ENNReal.ofReal_ne_top
  have hΛ₁_fin : IsFiniteMeasure Λ₁ := ⟨by
    dsimp [Λ₁]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hg_int⟩
  have hexp_m : Measurable fun x ↦ ENNReal.ofReal (Real.exp (g x)) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hg)
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P PointConfig.toMeasure Λ₁ := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
      PointConfig.measurable_toMeasure fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_def]
    simp_rw [P, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltedDensity hg)
      (Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure hf)]
    simp_rw [Pi.mul_apply]
    rw [tilted_laplace_identity Λ₀ hg hg_int f hf, hZ_eq]
    have hsplit : (∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁) +
        (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) * (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ₀) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀ := by
      have hm_sub : Measurable fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) :=
        measurable_const.sub
          (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
      have hm1 : Measurable fun x ↦ ENNReal.ofReal (Real.exp (g x)) *
          (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) :=
        hexp_m.mul hm_sub
      dsimp [Λ₁]
      rw [lintegral_withDensity_eq_lintegral_mul _ hexp_m hm_sub]
      simp_rw [Pi.mul_apply]
      rw [← lintegral_add_left hm1]
      refine lintegral_congr fun x ↦ ?_
      rw [← mul_add, tsub_add_cancel_of_le
        (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)), mul_one]
    have hsub_ne_top : ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁ ≠ ∞ := by
      have hle := le_self_add.trans_eq hsplit
      exact ne_top_of_le_ne_top hg_int.ne hle
    have hf_ne_top : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) *
        (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ₀) ≠ ∞ := by
      have hle := le_add_self.trans_eq hsplit
      exact ne_top_of_le_ne_top hg_int.ne hle
    have hreal : (∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁).toReal =
        (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂Λ₀).toReal -
          (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) * (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ₀).toReal := by
      have hr := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add hsub_ne_top hf_ne_top] at hr
      linarith
    have hs_ereal :
        (∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁).toEReal =
          (((∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁).toReal : ℝ) : EReal) := by
      have h1 : ((∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁).toNNReal : ℝ≥0∞) =
          ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂Λ₁ := ENNReal.coe_toNNReal hsub_ne_top
      rw [← h1]
      exact congrArg Real.toEReal (ENNReal.coe_toReal _).symm
    rw [ENNReal.coe_expNeg, hs_ereal, ← EReal.coe_neg, EReal.exp_coe, hreal,
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hmap_to : P.map PointConfig.toMeasure = Λ₁.poissonLaw :=
    hprm.map_eq_poissonLaw
  have hmap_back : (P.map PointConfig.toMeasure).map PointConfig.ofMeasure = P := by
    rw [Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure]
    have hid : PointConfig.ofMeasure ∘ PointConfig.toMeasure = (id : PointConfig S → _) := by
      ext ω : 1; exact PointConfig.ofMeasure_toMeasure ω
    rw [hid, Measure.map_id]
  change P = poissonConfigMeasure 1 Λ₁
  rw [← hmap_back, hmap_to, poissonConfigMeasure_def, poissonLaw_one_smul Λ₁]

end Papers.arxiv_2205_03967
