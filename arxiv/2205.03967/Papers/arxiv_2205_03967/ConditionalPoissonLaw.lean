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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2205_03967.SpeciesCoordinates

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.WithDensity

/-!
# Conditional Poisson Law (`arXiv:2205.03967v1`, Supplementary §2 Proposition 1)

Formalizes Proposition 1 of `supplementary_material.tex` §2 (`\label{prop:ConditionalIntensity}`,
lines 100–159) on the Gibbs point process probability measure `gibbsMeasure` over
`Fin p → PointConfig (Plane × ℝ)`, together with Gibbs partition positivity/normalizability helpers
and a non-degenerate joint non-vacuity witness:

- When $N = \infty$ (`⊤ : ℕ∞`) and $\alpha_{i_0, i_0} = \gamma_{i_0, i_0} = 0$, the regular
  conditional distribution `condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ` agrees almost surely
  with the inhomogeneous Poisson configuration law
  `poissonConfigMeasure 1 ((Λ i₀).withDensity (fun x ↦ ENNReal.ofReal (papangelouIntensity ...
  (x.1, i₀, x.2) (otherFinset i₀ ωm))))` (in both the unmarked and marked cases, without assuming
  $\gamma_{i, j} = 0$ for $i, j \ne i_0$).
- Also proves strict positivity (`gibbsPartitionZ_pos`) and finiteness under non-positive
  interactions and bounded covariate log-intensity (`gibbsPartitionZ_lt_top_of_nonpos`), plus
  regular conditional disintegration infrastructure shared with `ConditionalIndependence.lean`.

## Main declarations

- `Papers.«arxiv-2205.03967».gibbsPartitionZ_pos`, `gibbsPartitionZ_lt_top_of_nonpos`:
  strict positivity and finiteness of the Gibbs normalizing constant $Z$.
- `Papers.«arxiv-2205.03967».condDistrib_species_unmarked`,
  `isPoissonRandomMeasure_condDistrib_species_unmarked`,
  `condDistrib_species_marked`,
  `isPoissonRandomMeasure_condDistrib_species_marked`: stochastic Proposition 1 in both
  distributional (`condDistrib =ᵐ ...`) and `IsPoissonRandomMeasure` forms.
- `Papers.«arxiv-2205.03967».exists_prop_conditionalIntensity_witness`: explicit non-degenerate
  witness on $p = 2, K = 1, N = \infty$ over $[0, 1]^2 \times [1, 2]$.

## Source correspondence

- `supplementary_material.tex`:
  - §2, `\label{prop:ConditionalIntensity}` (lines 100–159): conditional Poisson law of
    $\xi_{i_0} \mid \xi_{-i_0}$.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Partition positivity and disintegration helpers -/

/-- The Gibbs partition function $\int j(\omega)\, \mathrm{d}\mathbb{P}_\zeta(\omega)$ is strictly
positive whenever $C > 0$ and every reference intensity measure $\Lambda_i$ is finite. -/
theorem gibbsPartitionZ_pos {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) {C : ℝ} (hC : 0 < C) :
    0 < ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ := by
  classical
  let ω₀ : Fin p → PointConfig (Plane × ℝ) := fun _ ↦ PointConfig.empty
  have hsingle : ∀ i : Fin p,
      (ENNReal.expNeg (Λ i Set.univ) : ℝ≥0∞) ≤
        poissonConfigMeasure 1 (Λ i) {PointConfig.empty} := by
    intro i
    have hprm := TauCeti.Probability.isPoissonRandomMeasure_poissonLaw ((1 : ℝ≥0) • Λ i)
    have hv := hprm.voidProb_eq (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Plane × ℝ)))
    rw [Measure.voidProb_def] at hv
    conv_rhs at hv => rw [one_smul]
    have hsub : {μ : Measure (Plane × ℝ) | μ Set.univ = 0} ⊆
        PointConfig.ofMeasure ⁻¹' ({PointConfig.empty} : Set (PointConfig (Plane × ℝ))) := by
      intro μ hμ
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      rw [Set.mem_ofPred_eq, Measure.measure_univ_eq_zero] at hμ
      rw [hμ, PointConfig.ofMeasure_zero]
    rw [poissonConfigMeasure_def, Measure.map_apply PointConfig.measurable_ofMeasure
      (measurableSet_singleton _)]
    exact hv.ge.trans (measure_mono hsub)
  have hpi :
      (∏ i : Fin p, (ENNReal.expNeg (Λ i Set.univ) : ℝ≥0∞)) ≤ refMeasure Λ {ω₀} := by
    have hset : ({ω₀} : Set (Fin p → PointConfig (Plane × ℝ))) =
        Set.univ.pi (fun _ ↦ ({PointConfig.empty} : Set (PointConfig (Plane × ℝ)))) := by
      ext ω
      simp [ω₀, Set.mem_pi, funext_iff]
    rw [refMeasure_def, hset, Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ ↦ hsingle i
  have h0_joint : jointFinset ω₀ = ∅ := by
    ext z
    simp only [mem_jointFinset_iff, notMem_empty, iff_false]
    dsimp [ω₀]
    have hfin : (PointConfig.empty : PointConfig (Plane × ℝ)).pts.Finite := by
      rw [PointConfig.pts_empty]; exact Set.finite_empty
    have hce : configFinset (PointConfig.empty : PointConfig (Plane × ℝ)) = ∅ := by
      rw [configFinset_of_finite hfin]; ext y; simp [PointConfig.pts_empty]
    simp [hce]
  have hd0 : gibbsDensity β₀ X β u v α γ C ω₀ = ENNReal.ofReal C := by
    rw [gibbsDensity_def, h0_joint, modelDensity_empty]
  have hle : ENNReal.ofReal C * (∏ i : Fin p, (ENNReal.expNeg (Λ i Set.univ) : ℝ≥0∞)) ≤
      ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ := by
    calc ENNReal.ofReal C * (∏ i : Fin p, (ENNReal.expNeg (Λ i Set.univ) : ℝ≥0∞))
        ≤ gibbsDensity β₀ X β u v α γ C ω₀ * refMeasure Λ {ω₀} := by
          rw [hd0]
          exact mul_le_mul_right hpi _
      _ = ∫⁻ _ in ({ω₀} : Set (Fin p → PointConfig (Plane × ℝ))),
            gibbsDensity β₀ X β u v α γ C ω₀ ∂refMeasure Λ := by
          rw [setLIntegral_const, mul_comm]
      _ = ∫⁻ ω in ({ω₀} : Set (Fin p → PointConfig (Plane × ℝ))),
            gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ := by
          refine setLIntegral_congr_fun (measurableSet_singleton ω₀) fun ω hω ↦ ?_
          rw [Set.mem_singleton_iff.mp hω]
      _ ≤ ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ :=
          setLIntegral_le_lintegral _ _
  have hpos_prod : (∏ i : Fin p, (ENNReal.expNeg (Λ i Set.univ) : ℝ≥0∞)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      ENNReal.coe_ne_zero.mpr (mt ENNReal.expNeg_eq_zero_iff.mp (measure_ne_top (Λ i) Set.univ))
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hC).ne' hpos_prod |>.trans_le hle

/-- Pushforward of a scaled `withDensity` measure along a measure-preserving measurable
equivalence. -/
theorem map_smul_withDensity_equiv {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    (e : Ω ≃ᵐ γ) {μ₀ : Measure Ω} {ν : Measure γ} (hmp : MeasurePreserving e μ₀ ν)
    (c : ℝ≥0∞) {f : Ω → ℝ≥0∞} (_hf : Measurable f) :
    (c • μ₀.withDensity f).map e = c • ν.withDensity (fun q ↦ f (e.symm q)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  congr 1
  have heq : (e ⁻¹' s).indicator f = fun ω ↦ s.indicator (fun q ↦ f (e.symm q)) (e ω) := by
    ext ω
    by_cases hω : e ω ∈ s <;> simp [hω]
  rw [← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs, heq,
    ← hmp.lintegral_comp_emb e.measurableEmbedding]

/-- First marginal of a `withDensity` measure on a product with an `SFinite` second marginal. -/
theorem fst_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₀ : Measure α) (ρ : Measure β) [SFinite ρ]
    {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ((μ₀.prod ρ).withDensity f).fst = μ₀.withDensity (fun a ↦ ∫⁻ b, f (a, b) ∂ρ) := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ s <;> simp [ha]

/-- Disintegration criterion identifying `condDistrib Y X μ` with a `Kernel.withDensity`
against a constant reference probability kernel when `(X, Y)_* μ` has a scaled product density. -/
theorem condDistrib_of_prod_withDensity {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y)
    (μ₀ : Measure α) (ρ : Measure β) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ρ]
    (h : α → β → ℝ≥0∞) (hm : Measurable (Function.uncurry h))
    (Z : ℝ≥0∞)
    (hmap : μ.map (fun ω ↦ (X ω, Y ω)) = Z⁻¹ • (μ₀.prod ρ).withDensity (fun p ↦ h p.1 p.2))
    (d : α → β → ℝ≥0∞) (hd_m : Measurable (Function.uncurry d))
    (κ : Kernel α β) [IsMarkovKernel κ]
    (hκ_eq : κ = (Kernel.const α ρ).withDensity d)
    (hd_ae : ∀ᵐ a ∂μ₀, ∀ b, (∫⁻ b', h a b' ∂ρ) * d a b = h a b) :
    condDistrib Y X μ =ᵐ[μ.map X] κ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY ?_
  have hm_int : Measurable fun a ↦ ∫⁻ b, h a b ∂ρ := hm.lintegral_prod_right'
  have hfst : μ.map X = μ₀.withDensity (fun a ↦ Z⁻¹ * ∫⁻ b, h a b ∂ρ) := by
    have h1 : μ.map X = (μ.map (fun ω ↦ (X ω, Y ω))).fst := by
      ext s hs
      rw [Measure.map_apply hX hs, Measure.fst_apply hs,
        Measure.map_apply (hX.prodMk hY) (measurable_fst hs)]
      rfl
    ext s hs
    have hm_ind : Measurable ((Prod.fst ⁻¹' s).indicator fun p : α × β ↦ h p.1 p.2) :=
      hm.indicator (measurable_fst hs)
    rw [h1, hmap, Measure.fst_apply hs, smul_apply, smul_eq_mul,
      withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
      lintegral_prod _ hm_ind.aemeasurable,
      ← lintegral_const_mul Z⁻¹ hm_ind.lintegral_prod_right']
    refine lintegral_congr fun a ↦ ?_
    by_cases ha : a ∈ s <;> simp [ha]
  have hsf : IsSFiniteKernel ((Kernel.const α ρ).withDensity d) :=
    hκ_eq ▸ (inferInstance : IsSFiniteKernel κ)
  have hcomp : (μ.map X) ⊗ₘ κ =
      (μ₀.prod ρ).withDensity (fun p ↦ Z⁻¹ * ((∫⁻ b, h p.1 b ∂ρ) * d p.1 p.2)) := by
    rw [hfst, hκ_eq, Measure.withDensity_compProd_withDensity (hm_int.const_mul Z⁻¹) hd_m,
      Measure.compProd_const]
    exact congrArg ((μ₀.prod ρ).withDensity) (funext fun p ↦ mul_assoc _ _ _)
  rw [hcomp, hmap]
  ext s hs
  have hm_ind : Measurable (s.indicator fun p : α × β ↦ h p.1 p.2) := hm.indicator hs
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator hs, ← lintegral_const_mul Z⁻¹ hm_ind]
  refine lintegral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := ρ)).ae hd_ae] with p hp
  by_cases hp_s : p ∈ s
  · simp [hp_s, hp p.2]
  · simp [hp_s]

private theorem ae_map_otherConfigs_ll_refOtherMeasure {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (i₀ : Fin p) :
    (gibbsMeasure Λ β₀ X β u v α γ C).map (otherConfigs i₀) ≪ refOtherMeasure Λ i₀ := by
  have hac : gibbsMeasure Λ β₀ X β u v α γ C ≪ refMeasure Λ := by
    rw [gibbsMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hmap_ac := hac.map (measurable_otherConfigs i₀)
  have href : (refMeasure Λ).map (otherConfigs i₀) = refOtherMeasure Λ i₀ := by
    have hcomp : otherConfigs i₀ = Prod.fst ∘ splitSpeciesEquiv i₀ := by
      ext ω j
      rw [Function.comp_apply, splitSpeciesEquiv_apply]
    rw [hcomp, ← Measure.map_map measurable_fst (splitSpeciesEquiv i₀).measurable,
      (measurePreserving_splitSpeciesEquiv Λ i₀).map_eq, ← Measure.fst, Measure.fst_prod]
  rwa [href] at hmap_ac

/-! ### Stochastic Proposition 1 (`prop:ConditionalIntensity`, Supplementary §2) -/

private theorem condDistrib_species_of {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (i₀ : Fin p) {C : ℝ} (hC : 0 < C)
    (hm_joint : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β u v α γ C (jointFinset ω))
    (hm_pi : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
        (Plane × ℝ) ↦
      papangelouIntensity β₀ X β u v α γ C (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1))
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ ≠ ∞)
    (hfac : ∀ᵐ ωm ∂refOtherMeasure Λ i₀, ∀ᵐ ω₀ ∂poissonConfigMeasure 1 (Λ i₀),
      ∀ hfin : ω₀.pts.Finite,
        modelDensity β₀ X β u v α γ C (jointFinset (joinConfigs i₀ ωm ω₀)) =
          modelDensity β₀ X β u v α γ C (otherFinset i₀ ωm) *
            ∏ x ∈ hfin.toFinset,
              papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2) (otherFinset i₀ ωm)) :
    let μ := gibbsMeasure Λ β₀ X β u v α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
      (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
    condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ =ᵐ[μ.map (otherConfigs i₀)]
      fun ωm ↦ poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
          (x.1, i₀, x.2) (otherFinset i₀ ωm))) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
    (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
  let ν := refOtherMeasure Λ i₀
  let ρ := poissonConfigMeasure 1 (Λ i₀)
  let Z := ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ
  let h : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ωm ω₀ ↦ gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ ωm ω₀)
  have hm_dens : Measurable (gibbsDensity β₀ X β u v α γ C) := by
    have hgd : gibbsDensity β₀ X β u v α γ C =
        fun ω ↦ ENNReal.ofReal (modelDensity β₀ X β u v α γ C (jointFinset ω)) :=
      funext (gibbsDensity_def β₀ X β u v α γ C)
    exact hgd ▸ ENNReal.continuous_ofReal.measurable.comp hm_joint
  have hm_h : Measurable (Function.uncurry h) :=
    hm_dens.comp (measurable_joinConfigs i₀)
  have hZ_prod : Z = ∫⁻ q, h q.1 q.2 ∂(ν.prod ρ) := by
    have heq : ∀ ω, gibbsDensity β₀ X β u v α γ C ω =
        (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
          PointConfig (Plane × ℝ) ↦ h q.1 q.2) (splitSpeciesEquiv i₀ ω) := fun ω ↦ by
      dsimp only [h]
      rw [← splitSpeciesEquiv_symm_apply i₀, MeasurableEquiv.symm_apply_apply]
    dsimp only [Z]
    simp_rw [heq]
    exact (measurePreserving_splitSpeciesEquiv Λ i₀).lintegral_comp_emb
      (f := fun q ↦ h q.1 q.2) (splitSpeciesEquiv i₀).measurableEmbedding
  let Z₀ : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) → ℝ≥0∞ :=
    fun ωm ↦ ∫⁻ ω₀, h ωm ω₀ ∂ρ
  have hm_Z₀ : Measurable Z₀ := hm_h.lintegral_prod_right'
  let d : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ωm ω₀ ↦ if 0 < Z₀ ωm ∧ Z₀ ωm < ∞ then (Z₀ ωm)⁻¹ * h ωm ω₀ else 1
  have hm_d : Measurable (Function.uncurry d) := by
    have hset : MeasurableSet {q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) | 0 < Z₀ q.1 ∧ Z₀ q.1 < ∞} :=
      (measurableSet_lt measurable_const (hm_Z₀.comp measurable_fst)).inter
        (measurableSet_lt (hm_Z₀.comp measurable_fst) measurable_const)
    exact Measurable.ite hset
      ((hm_Z₀.comp measurable_fst).inv.mul hm_h) measurable_const
  let κ : Kernel ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ))
      (PointConfig (Plane × ℝ)) :=
    (Kernel.const _ ρ).withDensity d
  have : IsMarkovKernel κ := ⟨fun ωm ↦ ⟨by
    rw [Kernel.withDensity_apply' _ hm_d, setLIntegral_univ, Kernel.const_apply]
    by_cases hgood : 0 < Z₀ ωm ∧ Z₀ ωm < ∞
    · have hd_eq : d ωm = fun ω₀ ↦ (Z₀ ωm)⁻¹ * h ωm ω₀ := by
        ext ω₀; dsimp [d]; rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hgood)]
      rw [hd_eq, lintegral_const_mul _ (f := h ωm) (hm_h.comp measurable_prodMk_left)]
      exact ENNReal.inv_mul_cancel hgood.1.ne' hgood.2.ne
    · have hd_eq : d ωm = fun _ ↦ (1 : ℝ≥0∞) := by
        ext ω₀; dsimp [d]; simp only [hgood, ↓reduceIte]
      rw [hd_eq, lintegral_one, measure_univ]⟩⟩
  have hmap_eq : μ.map (fun ω ↦ (otherConfigs i₀ ω, ω i₀)) =
      Z⁻¹ • (ν.prod ρ).withDensity (fun p ↦ h p.1 p.2) := by
    have hmp := measurePreserving_splitSpeciesEquiv Λ i₀
    have hsp : (fun ω ↦ (otherConfigs i₀ ω, ω i₀)) = splitSpeciesEquiv i₀ := by
      ext1 ω; rw [splitSpeciesEquiv_apply]
    rw [hsp]
    dsimp only [μ]
    rw [gibbsMeasure_def, map_smul_withDensity_equiv (splitSpeciesEquiv i₀) hmp Z⁻¹ hm_dens]
    congr 2
    ext q : 1
    rw [splitSpeciesEquiv_symm_apply]
  let g : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) → (Plane × ℝ) → ℝ :=
    fun ωm x ↦ Real.log (papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2) (otherFinset i₀ ωm))
  have hg_m : ∀ ωm, Measurable (g ωm) := fun ωm ↦
    Real.measurable_log.comp (hm_pi.comp (measurable_const.prodMk measurable_id))
  have hZ₀_lt : ∀ᵐ ωm ∂ν, Z₀ ωm < ∞ := by
    refine ae_lt_top hm_Z₀ ?_
    have hZ₀_int : ∫⁻ ωm, Z₀ ωm ∂ν = ∫⁻ q, h q.1 q.2 ∂(ν.prod ρ) := by
      dsimp only [Z₀]
      exact (lintegral_prod (fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦ h q.1 q.2) hm_h.aemeasurable).symm
    rw [hZ₀_int]
    exact ne_of_eq_of_ne hZ_prod.symm hZ_top
  have hae_ωm : ∀ᵐ ωm ∂ν,
      0 < Z₀ ωm ∧ Z₀ ωm < ∞ ∧
        κ ωm = poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
          ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2)
            (otherFinset i₀ ωm))) := by
    filter_upwards [hfac, hZ₀_lt] with ωm hωm hZ₀_fin
    let c : ℝ≥0∞ := ENNReal.ofReal (modelDensity β₀ X β u v α γ C (otherFinset i₀ ωm))
    have hc_pos : 0 < c :=
      ENNReal.ofReal_pos.mpr (modelDensity_pos β₀ X β u v α γ hC _)
    have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hae_h : h ωm =ᵐ[ρ] fun ω₀ ↦ c * tiltedDensity (g ωm) ω₀ := by
      filter_upwards [hωm, ae_finite_pts_poissonConfigMeasure (Λ i₀)] with ω₀ hfac0 hfin
      dsimp only [h]
      rw [gibbsDensity_def, hfac0 hfin, ENNReal.ofReal_mul
          (modelDensity_pos β₀ X β u v α γ hC _).le,
        tiltedDensity_of_finite _ hfin]
      congr 1
      have hprod_exp : ∏ x ∈ hfin.toFinset,
            papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2) (otherFinset i₀ ωm) =
          Real.exp (∑ x ∈ hfin.toFinset, g ωm x) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        exact (Real.exp_log (papangelouIntensity_pos β₀ X β u v α γ hC.ne' _ _)).symm
      rw [hprod_exp]
    have hZ₀_eq : Z₀ ωm = c * ∫⁻ ω₀, tiltedDensity (g ωm) ω₀ ∂ρ := by
      dsimp only [Z₀]
      rw [lintegral_congr_ae hae_h,
        lintegral_const_mul _ (measurable_tiltedDensity (hg_m ωm))]
    have hZ_tilt_lt : ∫⁻ ω₀, tiltedDensity (g ωm) ω₀ ∂ρ < ∞ := by
      have hmul_lt : c * ∫⁻ ω₀, tiltedDensity (g ωm) ω₀ ∂ρ < ∞ := hZ₀_eq ▸ hZ₀_fin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_pos.ne'] at hmul_lt
      exact hmul_lt.false
    have hg_int : ∫⁻ x, ENNReal.ofReal (Real.exp (g ωm x)) ∂(Λ i₀) < ∞ :=
      lintegral_exp_lt_top_of_lintegral_tiltedDensity_lt_top (Λ i₀) (hg_m ωm) hZ_tilt_lt
    have hZ_tilt_eq := lintegral_exp_tilted_poissonConfigMeasure (Λ i₀) (hg_m ωm) hg_int
    have hZ_tilt_pos : 0 < ∫⁻ ω₀, tiltedDensity (g ωm) ω₀ ∂ρ :=
      hZ_tilt_eq ▸ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hZ₀_pos : 0 < Z₀ ωm := hZ₀_eq ▸ ENNReal.mul_pos hc_pos.ne' hZ_tilt_pos.ne'
    refine ⟨hZ₀_pos, hZ₀_fin, ?_⟩
    rw [Kernel.withDensity_apply _ hm_d, Kernel.const_apply]
    have hd_ae0 : d ωm =ᵐ[ρ] fun ω₀ ↦
        (∫⁻ ω₀', tiltedDensity (g ωm) ω₀' ∂ρ)⁻¹ * c⁻¹ * (c * tiltedDensity (g ωm) ω₀) := by
      filter_upwards [hae_h] with ω₀ hω₀
      dsimp only [d]
      simp only [hZ₀_pos, hZ₀_fin, and_self, ↓reduceIte]
      rw [hω₀, hZ₀_eq, ENNReal.mul_inv (Or.inl hc_pos.ne') (Or.inl hc_ne_top), mul_comm c⁻¹]
    have hd_ae1 : d ωm =ᵐ[ρ] fun ω₀ ↦
        (∫⁻ ω₀', tiltedDensity (g ωm) ω₀' ∂ρ)⁻¹ * tiltedDensity (g ωm) ω₀ := by
      filter_upwards [hd_ae0] with ω₀ hω₀
      rw [hω₀, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc_pos.ne' hc_ne_top, one_mul]
    rw [withDensity_congr_ae hd_ae1,
      show (fun ω₀ ↦ (∫⁻ ω₀', tiltedDensity (g ωm) ω₀' ∂ρ)⁻¹ * tiltedDensity (g ωm) ω₀) =
        (∫⁻ ω₀', tiltedDensity (g ωm) ω₀' ∂ρ)⁻¹ • tiltedDensity (g ωm) from rfl,
      withDensity_smul _ (measurable_tiltedDensity (hg_m ωm)),
      withDensity_tiltedDensity_poissonConfigMeasure (Λ i₀) (hg_m ωm) hg_int]
    congr 2
    ext x
    dsimp only [g]
    rw [Real.exp_log (papangelouIntensity_pos β₀ X β u v α γ hC.ne' _ _)]
  have hcd : condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ =ᵐ[μ.map (otherConfigs i₀)] κ := by
    refine condDistrib_of_prod_withDensity (measurable_otherConfigs i₀) (measurable_pi_apply i₀)
      ν ρ h hm_h Z hmap_eq d hm_d κ rfl ?_
    filter_upwards [hae_ωm] with ωm ⟨hpos, hfin, _⟩ ω₀
    dsimp only [d]
    simp only [hpos, hfin, and_self, ↓reduceIte]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_mul]
  have hae_map : ∀ᵐ ωm ∂(μ.map (otherConfigs i₀)),
      κ ωm = poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2)
          (otherFinset i₀ ωm))) := by
    refine (ae_map_otherConfigs_ll_refOtherMeasure Λ β₀ X β u v α γ C i₀).ae_le ?_
    filter_upwards [hae_ωm] with ωm ⟨_, _, hκ⟩
    exact hκ
  filter_upwards [hcd, hae_map] with ωm h1 h2
  exact h1.trans h2

private theorem isPoissonRandomMeasure_condDistrib_species_of {p K : ℕ}
    (Λ : Fin p → Measure (Plane × ℝ)) [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (i₀ : Fin p) {C : ℝ} (hC : 0 < C)
    (hm_joint : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β u v α γ C (jointFinset ω))
    (hm_pi : Measurable fun q : ({j : Fin p // j ≠ i₀} → PointConfig (Plane × ℝ)) ×
        (Plane × ℝ) ↦
      papangelouIntensity β₀ X β u v α γ C (q.2.1, i₀, q.2.2) (otherFinset i₀ q.1))
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ ≠ ∞)
    (hfac : ∀ᵐ ωm ∂refOtherMeasure Λ i₀, ∀ᵐ ω₀ ∂poissonConfigMeasure 1 (Λ i₀),
      ∀ hfin : ω₀.pts.Finite,
        modelDensity β₀ X β u v α γ C (jointFinset (joinConfigs i₀ ωm ω₀)) =
          modelDensity β₀ X β u v α γ C (otherFinset i₀ ωm) *
            ∏ x ∈ hfin.toFinset,
              papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2) (otherFinset i₀ ωm)) :
    let μ := gibbsMeasure Λ β₀ X β u v α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
      (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
    ∀ᵐ ω ∂μ, TauCeti.Probability.IsPoissonRandomMeasure
      (condDistrib (fun ω' ↦ ω' i₀) (otherConfigs i₀) μ (otherConfigs i₀ ω))
      PointConfig.toMeasure
      ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
          (x.1, i₀, x.2) (otherFinset i₀ (otherConfigs i₀ ω)))) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
    (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
  have hcd := condDistrib_species_of Λ β₀ X β u v α γ i₀ hC hm_joint hm_pi hZ_top hfac
  have hm_dens : Measurable (gibbsDensity β₀ X β u v α γ C) := by
    have hgd : gibbsDensity β₀ X β u v α γ C =
        fun ω ↦ ENNReal.ofReal (modelDensity β₀ X β u v α γ C (jointFinset ω)) :=
      funext (gibbsDensity_def β₀ X β u v α γ C)
    exact hgd ▸ ENNReal.continuous_ofReal.measurable.comp hm_joint
  have hZ_lt : ∀ᵐ ωm ∂refOtherMeasure Λ i₀,
      ∫⁻ ω₀, gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ ωm ω₀)
        ∂poissonConfigMeasure 1 (Λ i₀) < ∞ := by
    refine ae_lt_top (hm_dens.comp (measurable_joinConfigs i₀)).lintegral_prod_right' ?_
    have heq : (fun ω ↦ gibbsDensity β₀ X β u v α γ C ω) = fun ω ↦
        gibbsDensity β₀ X β u v α γ C
          (joinConfigs i₀ (splitSpeciesEquiv i₀ ω).1 (splitSpeciesEquiv i₀ ω).2) :=
      funext fun ω ↦ by rw [← splitSpeciesEquiv_symm_apply i₀, MeasurableEquiv.symm_apply_apply]
    have hZ_eq : ∫⁻ q, gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ q.1 q.2)
          ∂((refOtherMeasure Λ i₀).prod (poissonConfigMeasure 1 (Λ i₀))) =
        ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ := by
      conv_rhs => rw [heq]
      exact ((measurePreserving_splitSpeciesEquiv Λ i₀).lintegral_comp_emb
        (f := fun q ↦ gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ q.1 q.2))
        (splitSpeciesEquiv i₀).measurableEmbedding).symm
    rw [← lintegral_prod (fun q ↦ gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ q.1 q.2))
      (hm_dens.comp (measurable_joinConfigs i₀)).aemeasurable, hZ_eq]
    exact hZ_top
  have hae_fin : ∀ᵐ ωm ∂(refOtherMeasure Λ i₀),
      ∫⁻ x, ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
        (x.1, i₀, x.2) (otherFinset i₀ ωm)) ∂(Λ i₀) < ∞ := by
    filter_upwards [hfac, hZ_lt] with ωm hωm hZ₀
    let g : (Plane × ℝ) → ℝ := fun x ↦
      Real.log (papangelouIntensity β₀ X β u v α γ C (x.1, i₀, x.2) (otherFinset i₀ ωm))
    have hg_m : Measurable g :=
      Real.measurable_log.comp (hm_pi.comp (measurable_const.prodMk measurable_id))
    let c : ℝ≥0∞ := ENNReal.ofReal (modelDensity β₀ X β u v α γ C (otherFinset i₀ ωm))
    have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (modelDensity_pos β₀ X β u v α γ hC _)
    have hae_t : (fun ω₀ ↦ gibbsDensity β₀ X β u v α γ C (joinConfigs i₀ ωm ω₀)) =ᵐ[
        poissonConfigMeasure 1 (Λ i₀)]
        fun ω₀ ↦ c * tiltedDensity g ω₀ := by
      filter_upwards [hωm, ae_finite_pts_poissonConfigMeasure (Λ i₀)] with ω₀ hfac0 hfin
      rw [gibbsDensity_def, hfac0 hfin,
        ENNReal.ofReal_mul (modelDensity_pos β₀ X β u v α γ hC _).le,
        tiltedDensity_of_finite _ hfin]
      congr 1
      rw [Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      exact (Real.exp_log (papangelouIntensity_pos β₀ X β u v α γ hC.ne' _ _)).symm
    have hZ_tilt : ∫⁻ ω₀, tiltedDensity g ω₀ ∂poissonConfigMeasure 1 (Λ i₀) < ∞ := by
      rw [lintegral_congr_ae hae_t,
        lintegral_const_mul _ (measurable_tiltedDensity hg_m)] at hZ₀
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_pos.ne'] at hZ₀
      exact hZ₀.false
    have hg_int := lintegral_exp_lt_top_of_lintegral_tiltedDensity_lt_top (Λ i₀) hg_m hZ_tilt
    simpa only [g, Real.exp_log (papangelouIntensity_pos β₀ X β u v α γ hC.ne' _ _)] using hg_int
  have hae_fin_μ :=
    (ae_map_otherConfigs_ll_refOtherMeasure Λ β₀ X β u v α γ C i₀).ae_le hae_fin
  have hae_both : ∀ᵐ ωm ∂(μ.map (otherConfigs i₀)),
      condDistrib (fun ω' ↦ ω' i₀) (otherConfigs i₀) μ ωm =
        poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
          ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
            (x.1, i₀, x.2) (otherFinset i₀ ωm))) ∧
      ∫⁻ x, ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
        (x.1, i₀, x.2) (otherFinset i₀ ωm)) ∂(Λ i₀) < ∞ :=
    hcd.and hae_fin_μ
  filter_upwards [ae_of_ae_map (measurable_otherConfigs i₀).aemeasurable hae_both] with ω
    ⟨hω_cd, hω_lt⟩
  let Λ₁ := (Λ i₀).withDensity fun x ↦ ENNReal.ofReal (papangelouIntensity β₀ X β u v α γ C
    (x.1, i₀, x.2) (otherFinset i₀ (otherConfigs i₀ ω)))
  have : IsFiniteMeasure Λ₁ := ⟨by
    dsimp [Λ₁]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hω_lt⟩
  have : NullSingletonClass Λ₁ := ⟨fun x ↦
    (withDensity_absolutelyContinuous _ _) (measure_singleton x)⟩
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (1 : ℝ≥0) Λ₁
  rw [one_smul] at hprm
  rwa [hω_cd]

private theorem hfac_unmarked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (φ ψ : Fin p → Fin p → ℝ → ℝ)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C) :
    ∀ᵐ ωm ∂refOtherMeasure Λ i₀, ∀ᵐ ω₀ ∂poissonConfigMeasure 1 (Λ i₀),
      ∀ hfin : ω₀.pts.Finite,
        modelDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
            (jointFinset (joinConfigs i₀ ωm ω₀)) =
          modelDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C (otherFinset i₀ ωm) *
            ∏ x ∈ hfin.toFinset,
              papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
                (x.1, i₀, x.2) (otherFinset i₀ ωm) := by
  filter_upwards [ae_finite_otherConfigs_refOtherMeasure Λ i₀] with ωm _
  refine Filter.Eventually.of_forall fun ω₀ hfin ↦ ?_
  rw [jointFinset_joinConfigs,
    modelDensity_conditional_singleSpecies_unmarked β₀ X β φ ψ hα hγ hα₀ hγ₀
      hφ_symm hψ_symm hφ_nonneg hψ_nonneg hC.ne' _ (fun _ hz ↦ mem_speciesFinset hz)
      (fun _ hz ↦ mem_otherFinset hz)]
  congr 1
  classical
  rw [speciesFinset_def, configFinset_of_finite hfin, prod_image]
  intro a _ b _ hab
  exact Prod.ext (congrArg (fun z : Individual p ↦ z.1) hab)
    (congrArg (fun z : Individual p ↦ z.2.2) hab)

private theorem hfac_marked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (hΛ_pos : ∀ i : Fin p, ∀ᵐ x ∂(Λ i), 0 < x.2)
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C) :
    ∀ᵐ ωm ∂refOtherMeasure Λ i₀, ∀ᵐ ω₀ ∂poissonConfigMeasure 1 (Λ i₀),
      ∀ hfin : ω₀.pts.Finite,
        modelDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
            (jointFinset (joinConfigs i₀ ωm ω₀)) =
          modelDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C (otherFinset i₀ ωm) *
            ∏ x ∈ hfin.toFinset,
              papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
                (x.1, i₀, x.2) (otherFinset i₀ ωm) := by
  filter_upwards [ae_finite_otherConfigs_refOtherMeasure Λ i₀,
    ae_posMark_otherFinset_refOtherMeasure Λ hΛ_pos i₀] with ωm _ hωm_pos
  filter_upwards [ae_posMark_poissonConfigMeasure (hΛ_pos i₀)] with ω₀ hω₀_pos hfin
  have hsp_pos : ∀ z ∈ speciesFinset i₀ ω₀, 0 < indMark z := by
    intro z hz
    classical
    rw [speciesFinset_def, mem_image, configFinset_of_finite hfin] at hz
    rcases hz with ⟨⟨x, m⟩, hx, rfl⟩
    rw [indMark_mk]
    exact hω₀_pos (x, m) (hfin.mem_toFinset.mp hx)
  rw [jointFinset_joinConfigs,
    modelDensity_conditional_singleSpecies_marked β₀ X β φ ψ hα hγ hα₀ hγ₀
      hφ_symm hψ_symm hφ_nonneg hψ_nonneg hC.ne' _ (fun _ hz ↦ mem_speciesFinset hz)
      hsp_pos (fun _ hz ↦ mem_otherFinset hz) hωm_pos]
  congr 1
  classical
  rw [speciesFinset_def, configFinset_of_finite hfin, prod_image]
  intro a _ b _ hab
  exact Prod.ext (congrArg (fun z : Individual p ↦ z.1) hab)
    (congrArg (fun z : Individual p ↦ z.2.2) hab)

/-- Stochastic Proposition 1 (`supplementary_material.tex` §2, `\label{prop:ConditionalIntensity}`,
unmarked case): when $N = \infty$ (`⊤ : ℕ∞`) and $\alpha_{i_0, i_0} = \gamma_{i_0, i_0} = 0$, the
regular conditional distribution `condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ` is a.s. the
inhomogeneous Poisson configuration measure with intensity
$\pi((x, i_0, m), \xi_{-i_0}) \,\mathrm{d}\Lambda_{i_0}(x, m)$. -/
theorem condDistrib_species_unmarked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k))
    (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j))
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ =ᵐ[μ.map (otherConfigs i₀)]
      fun ωm ↦ poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
          (x.1, i₀, x.2) (otherFinset i₀ ωm))) :=
  condDistrib_species_of Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ i₀ hC
    (measurable_jointModelDensity_unmarked β₀ hX β hφ_m hψ_m ⊤ α γ C)
    (measurable_papangelou_otherFinset_unmarked β₀ hX β hφ_m hψ_m ⊤ α γ hC.ne' i₀)
    hZ_top
    (hfac_unmarked Λ β₀ X β φ ψ hφ_symm hψ_symm hφ_nonneg hψ_nonneg hα hγ hα₀ hγ₀ hC)

/-- `IsPoissonRandomMeasure` formulation of `condDistrib_species_unmarked`
(`supplementary_material.tex` §2, `\label{prop:ConditionalIntensity}`). -/
theorem isPoissonRandomMeasure_condDistrib_species_unmarked {p K : ℕ}
    (Λ : Fin p → Measure (Plane × ℝ)) [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k))
    (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j))
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    ∀ᵐ ω ∂μ, TauCeti.Probability.IsPoissonRandomMeasure
      (condDistrib (fun ω' ↦ ω' i₀) (otherConfigs i₀) μ (otherConfigs i₀ ω))
      PointConfig.toMeasure
      ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
          (x.1, i₀, x.2) (otherFinset i₀ (otherConfigs i₀ ω)))) :=
  isPoissonRandomMeasure_condDistrib_species_of Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ i₀
    hC (measurable_jointModelDensity_unmarked β₀ hX β hφ_m hψ_m ⊤ α γ C)
    (measurable_papangelou_otherFinset_unmarked β₀ hX β hφ_m hψ_m ⊤ α γ hC.ne' i₀)
    hZ_top
    (hfac_unmarked Λ β₀ X β φ ψ hφ_symm hψ_symm hφ_nonneg hψ_nonneg hα hγ hα₀ hγ₀ hC)

/-- Marked counterpart of `condDistrib_species_unmarked` (`supplementary_material.tex` §2,
`\label{prop:ConditionalIntensity}`, lines 139, 100–159). -/
theorem condDistrib_species_marked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (hΛ_pos : ∀ i : Fin p, ∀ᵐ x ∂(Λ i), 0 < x.2)
    (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k))
    (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j))
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    condDistrib (fun ω ↦ ω i₀) (otherConfigs i₀) μ =ᵐ[μ.map (otherConfigs i₀)]
      fun ωm ↦ poissonConfigMeasure 1 ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
          (x.1, i₀, x.2) (otherFinset i₀ ωm))) :=
  condDistrib_species_of Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ i₀ hC
    (measurable_jointModelDensity_marked β₀ hX β hφ_m hψ_m ⊤ α γ C)
    (measurable_papangelou_otherFinset_marked β₀ hX β hφ_m hψ_m ⊤ α γ hC.ne' i₀)
    hZ_top
    (hfac_marked Λ hΛ_pos β₀ X β φ ψ hφ_symm hψ_symm hφ_nonneg hψ_nonneg hα hγ hα₀ hγ₀ hC)

/-- `IsPoissonRandomMeasure` formulation of `condDistrib_species_marked`
(`supplementary_material.tex` §2, `\label{prop:ConditionalIntensity}`). -/
theorem isPoissonRandomMeasure_condDistrib_species_marked {p K : ℕ}
    (Λ : Fin p → Measure (Plane × ℝ)) [∀ i, IsFiniteMeasure (Λ i)] [∀ i, NullSingletonClass (Λ i)]
    (hΛ_pos : ∀ i : Fin p, ∀ᵐ x ∂(Λ i), 0 < x.2)
    (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ} (hX : ∀ k, Measurable (X k))
    (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j))
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ : Fin p} (hα₀ : α i₀ i₀ = 0) (hγ₀ : γ i₀ i₀ = 0) {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    ∀ᵐ ω ∂μ, TauCeti.Probability.IsPoissonRandomMeasure
      (condDistrib (fun ω' ↦ ω' i₀) (otherConfigs i₀) μ (otherConfigs i₀ ω))
      PointConfig.toMeasure
      ((Λ i₀).withDensity fun x ↦
        ENNReal.ofReal (papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
          (x.1, i₀, x.2) (otherFinset i₀ (otherConfigs i₀ ω)))) :=
  isPoissonRandomMeasure_condDistrib_species_of Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ i₀ hC
    (measurable_jointModelDensity_marked β₀ hX β hφ_m hψ_m ⊤ α γ C)
    (measurable_papangelou_otherFinset_marked β₀ hX β hφ_m hψ_m ⊤ α γ hC.ne' i₀)
    hZ_top
    (hfac_marked Λ hΛ_pos β₀ X β φ ψ hφ_symm hψ_symm hφ_nonneg hψ_nonneg hα hγ hα₀ hγ₀ hC)

/-! ### Partition finiteness and joint non-vacuity witness for Proposition 1 -/

private noncomputable def unitBoxMarkMap (q : ℝ × ℝ × ℝ) : Plane × ℝ :=
  (WithLp.toLp 2 ![q.1, q.2.1], q.2.2)

private theorem measurable_unitBoxMarkMap : Measurable unitBoxMarkMap := by
  have he1 : Continuous fun q : ℝ × ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2.1] :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun j ↦ by
        fin_cases j
        · dsimp; exact continuous_fst
        · dsimp; exact continuous_fst.comp continuous_snd)
  exact (he1.prodMk (continuous_snd.comp continuous_snd)).measurable

/-- Uniform product measure on $[0, 1]^2 \times [1, 2] \subset \mathbb{R}^2 \times \mathbb{R}$
used to verify joint non-vacuity of the Gibbs probability models. -/
noncomputable def unitBoxMarkMeasure : Measure (Plane × ℝ) :=
  ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (1 : ℝ) 2)))).map unitBoxMarkMap

theorem isFiniteMeasure_unitBoxMarkMeasure : IsFiniteMeasure unitBoxMarkMeasure := by
  unfold unitBoxMarkMeasure
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  infer_instance

theorem nullSingletonClass_unitBoxMarkMeasure :
    NullSingletonClass unitBoxMarkMeasure := by
  refine ⟨fun p ↦ ?_⟩
  let μ₀ := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (1 : ℝ) 2)))
  have hsub : unitBoxMarkMap ⁻¹' {p} ⊆ {(p.1 0, p.1 1, p.2)} := by
    rintro ⟨x, y, z⟩ hq
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
    have h1 : x = p.1 0 := congrArg (fun r : Plane × ℝ ↦ r.1 0) hq
    have h2 : y = p.1 1 := congrArg (fun r : Plane × ℝ ↦ r.1 1) hq
    have h3 : z = p.2 := congrArg Prod.snd hq
    simp [h1, h2, h3]
  have h0 : μ₀ {(p.1 0, p.1 1, p.2)} = 0 := by
    have hprod_eq : ({(p.1 0, p.1 1, p.2)} : Set (ℝ × ℝ × ℝ)) =
        {p.1 0} ×ˢ ({p.1 1} ×ˢ {p.2}) := by
      ext ⟨x, y, z⟩; simp [Prod.ext_iff]
    rw [hprod_eq, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton _),
      measure_mono_null Set.inter_subset_left (measure_singleton _), zero_mul]
  unfold unitBoxMarkMeasure
  rw [Measure.map_apply measurable_unitBoxMarkMap (measurableSet_singleton p)]
  exact measure_mono_null hsub h0

theorem ae_posMark_unitBoxMarkMeasure :
    ∀ᵐ x ∂unitBoxMarkMeasure, 0 < x.2 := by
  have hm : MeasurableSet {x : Plane × ℝ | 0 < x.2} :=
    measurableSet_lt measurable_const measurable_snd
  unfold unitBoxMarkMeasure
  rw [ae_map_iff measurable_unitBoxMarkMap.aemeasurable hm]
  have hIcc : ∀ᵐ z ∂(volume.restrict (Set.Icc (1 : ℝ) 2)), 0 < z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    linarith [hz.1]
  have hprod1 : ∀ᵐ yz ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (1 : ℝ) 2))), 0 < yz.2 :=
    Measure.quasiMeasurePreserving_snd.ae hIcc
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hprod1] with q hq
  exact hq

theorem unitBoxMarkMeasure_univ : unitBoxMarkMeasure Set.univ = 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have : IsFiniteMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  unfold unitBoxMarkMeasure
  rw [Measure.map_apply measurable_unitBoxMarkMap MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Icc, Real.volume_Icc]
  norm_num

/-- Finiteness of the Gibbs partition function $Z$ whenever covariates are uniformly bounded above,
short- and medium-range interactions are non-positive ($\alpha_{i, j} \le 0, \gamma_{i, j} \le 0$),
and the interaction functionals $u, v$ are non-negative. -/
theorem gibbsPartitionZ_lt_top_of_nonpos {p K : ℕ}
    (Λ : Fin p → Measure (Plane × ℝ)) [∀ i, IsFiniteMeasure (Λ i)]
    [∀ i, NullSingletonClass (Λ i)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (hC : 0 < C)
    (B : ℝ) (hcov : ∀ x i, covariateLogIntensity β₀ X β x i ≤ B)
    (hα_le : ∀ i₁ i₂, α i₁ i₂ ≤ 0) (hγ_le : ∀ i₁ i₂, γ i₁ i₂ ≤ 0)
    (hu_nn : ∀ i₂ z η, 0 ≤ u i₂ z η) (hv_nn : ∀ i₂ z η, 0 ≤ v i₂ z η) :
    ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ ≠ ∞ := by
  classical
  have hae_le : ∀ᵐ ω ∂refMeasure Λ,
      gibbsDensity β₀ X β u v α γ C ω ≤
        ENNReal.ofReal C * ∏ i : Fin p, tiltedDensity (fun _ ↦ B) (ω i) := by
    filter_upwards [ae_finite_jointFinset_refMeasure Λ] with ω hω_fin
    have hlog : modelLogWeight β₀ X β u v α γ (jointFinset ω) ≤
        ((jointFinset ω).card : ℝ) * B := by
      rw [modelLogWeight_def]
      have h1 : (∑ z ∈ jointFinset ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) ≤
          ((jointFinset ω).card : ℝ) * B := by
        calc (∑ z ∈ jointFinset ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))
            ≤ ∑ _z ∈ jointFinset ω, B := sum_le_sum fun z _ ↦ hcov (indLoc z) (indSpecies z)
          _ = ((jointFinset ω).card : ℝ) * B := by simp
      have h2 : (∑ i₂ : Fin p, ∑ z ∈ jointFinset ω,
          α (indSpecies z) i₂ * u i₂ z (speciesSubconfig ((jointFinset ω).erase z) i₂)) ≤ 0 :=
        sum_nonpos fun i₂ _ ↦ sum_nonpos fun z _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hα_le _ _) (hu_nn _ _ _)
      have h3 : (∑ i₂ : Fin p, ∑ z ∈ jointFinset ω,
          γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig ((jointFinset ω).erase z) i₂)) ≤ 0 :=
        sum_nonpos fun i₂ _ ↦ sum_nonpos fun z _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hγ_le _ _) (hv_nn _ _ _)
      linarith
    have hcard_eq : ∑ i : Fin p, (configFinset (ω i)).card = (jointFinset ω).card := by
      rw [jointFinset_def, card_biUnion]
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [card_image_of_injective _ fun ⟨x₁, m₁⟩ ⟨x₂, m₂⟩ hab ↦ by cases hab; rfl]
      · intro i _ j _ hij
        rw [Function.onFun, disjoint_left]
        intro z hzi hzj
        rw [mem_image] at hzi hzj
        rcases hzi with ⟨x, _, rfl⟩
        rcases hzj with ⟨y, _, hxy⟩
        exact hij (congrArg (fun w : Individual p ↦ w.2.1) hxy.symm)
    have hexp_le : modelDensity β₀ X β u v α γ C (jointFinset ω) ≤
        C * ∏ i : Fin p, Real.exp (((configFinset (ω i)).card : ℝ) * B) := by
      rw [modelDensity_def]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      calc Real.exp (modelLogWeight β₀ X β u v α γ (jointFinset ω))
          ≤ Real.exp (((jointFinset ω).card : ℝ) * B) := Real.exp_le_exp.mpr hlog
        _ = Real.exp (∑ i : Fin p, ((configFinset (ω i)).card : ℝ) * B) := by
            rw [← hcard_eq, Nat.cast_sum, sum_mul]
        _ = ∏ i : Fin p, Real.exp (((configFinset (ω i)).card : ℝ) * B) := Real.exp_sum _ _
    have hprod_tilt :
        (∏ i : Fin p, ENNReal.ofReal (Real.exp (((configFinset (ω i)).card : ℝ) * B))) =
          ∏ i : Fin p, tiltedDensity (fun _ ↦ B) (ω i) := by
      refine prod_congr rfl fun i _ ↦ ?_
      rw [configFinset_of_finite (hω_fin i), tiltedDensity_of_finite _ (hω_fin i), sum_const,
        nsmul_eq_mul]
    rw [gibbsDensity_def]
    refine (ENNReal.ofReal_le_ofReal hexp_le).trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, hprod_tilt]
  have hm_tilt : Measurable (tiltedDensity (S := Plane × ℝ) fun _ ↦ B) :=
    measurable_tiltedDensity measurable_const
  have hm_prod : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      ∏ i : Fin p, tiltedDensity (fun _ ↦ B) (ω i) :=
    Finset.measurable_prod _ fun i _ ↦ hm_tilt.comp (measurable_pi_apply i)
  have hindep :
      iIndepFun (fun i (ω : Fin p → PointConfig (Plane × ℝ)) ↦ tiltedDensity (fun _ ↦ B) (ω i))
        (refMeasure Λ) := by
    rw [refMeasure_def]
    exact iIndepFun_pi fun _ ↦ hm_tilt.aemeasurable
  have hint_prod :
      (∫⁻ ω, ∏ i : Fin p, tiltedDensity (fun _ ↦ B) (ω i) ∂refMeasure Λ) < ∞ := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hindep
      fun i ↦ hm_tilt.comp (measurable_pi_apply i)]
    refine ENNReal.prod_lt_top fun i _ ↦ ?_
    have heval : ∫⁻ ω, tiltedDensity (fun _ ↦ B) (ω i) ∂refMeasure Λ =
        ∫⁻ η, tiltedDensity (fun _ ↦ B) η ∂poissonConfigMeasure 1 (Λ i) := by
      rw [refMeasure_def]
      exact (measurePreserving_eval (fun j ↦ poissonConfigMeasure 1 (Λ j)) i).lintegral_comp
        hm_tilt
    have hconst_int : ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂(Λ i) < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (Λ i) Set.univ)
    rw [heval, lintegral_exp_tilted_poissonConfigMeasure (Λ i) measurable_const hconst_int]
    exact ENNReal.ofReal_lt_top
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae_le)
  rw [lintegral_const_mul _ hm_prod]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_prod.ne

/-- Joint non-vacuity witness for `condDistrib_species_unmarked`,
`isPoissonRandomMeasure_condDistrib_species_unmarked`, `condDistrib_species_marked`, and
`isPoissonRandomMeasure_condDistrib_species_marked` on $p = 2, K = 1, N = \infty$ with
strictly positive intensity measures `unitBoxMarkMeasure` over $[0, 1]^2 \times [1, 2]$,
non-constant spatial covariate $X_0(x) = \sin(x_0)$, non-zero $\beta$, and non-zero inter-species
short- and medium-range interactions. -/
theorem exists_prop_conditionalIntensity_witness :
    ∃ (Λ : Fin 2 → Measure (Plane × ℝ)) (hΛ_fin : ∀ i, IsFiniteMeasure (Λ i))
      (hΛ_null : ∀ i, NullSingletonClass (Λ i)) (β₀ : Fin 2 → ℝ) (X : Fin 1 → Plane → ℝ)
      (β : Fin 2 → Fin 1 → ℝ) (φ ψ : Fin 2 → Fin 2 → ℝ → ℝ) (α γ : Fin 2 → Fin 2 → ℝ)
      (C : ℝ),
      let : ∀ i, IsFiniteMeasure (Λ i) := hΛ_fin
      let : ∀ i, NullSingletonClass (Λ i) := hΛ_null
      (∀ i, 0 < Λ i Set.univ) ∧
      (∀ i, ∀ᵐ x ∂(Λ i), 0 < x.2) ∧
      (∀ k, Measurable (X k)) ∧
      (∃ x y, X 0 x ≠ X 0 y) ∧
      (∀ i k, β i k ≠ 0) ∧
      (∀ i j, Measurable (φ i j)) ∧ (∀ i j, Measurable (ψ i j)) ∧
      (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
      (∀ i₁ i₂, IsMediumRangePotential 1 2 (ψ i₁ i₂)) ∧
      IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧
      α 0 0 = 0 ∧ γ 0 0 = 0 ∧ α 0 1 ≠ 0 ∧ γ 0 1 ≠ 0 ∧ 0 < C ∧
      ∫⁻ ω, gibbsDensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C ω ∂refMeasure Λ ≠ ∞ ∧
      ∫⁻ ω, gibbsDensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C ω ∂refMeasure Λ ≠ ∞ ∧
      (∃ hμ_u : IsProbabilityMeasure
          (gibbsMeasure Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C),
        let μ := gibbsMeasure Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
        let : IsProbabilityMeasure μ := hμ_u
        ∀ᵐ ω ∂μ, TauCeti.Probability.IsPoissonRandomMeasure
          (condDistrib (fun ω' ↦ ω' 0) (otherConfigs 0) μ (otherConfigs 0 ω))
          PointConfig.toMeasure
          ((Λ 0).withDensity fun x ↦
            ENNReal.ofReal (papangelouIntensity β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ C
              (x.1, 0, x.2) (otherFinset 0 (otherConfigs 0 ω))))) ∧
      (∃ hμ_m : IsProbabilityMeasure
          (gibbsMeasure Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C),
        let μ := gibbsMeasure Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
        let : IsProbabilityMeasure μ := hμ_m
        ∀ᵐ ω ∂μ, TauCeti.Probability.IsPoissonRandomMeasure
          (condDistrib (fun ω' ↦ ω' 0) (otherConfigs 0) μ (otherConfigs 0 ω))
          PointConfig.toMeasure
          ((Λ 0).withDensity fun x ↦
            ENNReal.ofReal (papangelouIntensity β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ C
              (x.1, 0, x.2) (otherFinset 0 (otherConfigs 0 ω))))) := by
  classical
  have : IsFiniteMeasure unitBoxMarkMeasure := isFiniteMeasure_unitBoxMarkMeasure
  have : NullSingletonClass unitBoxMarkMeasure := nullSingletonClass_unitBoxMarkMeasure
  let Λ : Fin 2 → Measure (Plane × ℝ) := fun _ ↦ unitBoxMarkMeasure
  have hΛ_fin : ∀ i, IsFiniteMeasure (Λ i) := fun _ ↦ isFiniteMeasure_unitBoxMarkMeasure
  have hΛ_null : ∀ i, NullSingletonClass (Λ i) := fun _ ↦ nullSingletonClass_unitBoxMarkMeasure
  let β₀ : Fin 2 → ℝ := fun _ ↦ 0
  let X : Fin 1 → Plane → ℝ := fun _ x ↦ Real.sin (x 0)
  let β : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
  let ψ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ ↦ normalPotential 1 2
  let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else -1 / 2
  let γ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else -1 / 4
  have hX_m : ∀ k, Measurable (X k) := fun _ ↦
    Real.continuous_sin.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hX_nc : ∃ x y, X 0 x ≠ X 0 y := by
    refine ⟨0, WithLp.toLp 2 ![Real.pi / 2, 0], ?_⟩
    change Real.sin ((0 : Plane) 0) ≠ Real.sin ((WithLp.toLp 2 ![Real.pi / 2, 0] : Plane) 0)
    simp only [PiLp.zero_apply, Real.sin_zero]
    change (0 : ℝ) ≠ Real.sin (Real.pi / 2)
    rw [Real.sin_pi_div_two]
    exact zero_ne_one
  have hφ_m : ∀ i j, Measurable (φ i j) := fun _ _ ↦ by
    have hst : stepPotential 1 = fun r ↦ if r ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) else 0 :=
      funext (stepPotential_def 1)
    rw [show φ 0 0 = stepPotential 1 from rfl, hst]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hψ_m : ∀ i j, Measurable (ψ i j) := fun _ _ ↦ by
    have hnm : normalPotential 1 2 = fun r ↦
        Real.exp (-4 * (r - (1 + 2) / 2) ^ 2 * Real.log 2 / (2 - 1) ^ 2) :=
      funext (normalPotential_def 1 2)
    rw [show ψ 0 0 = normalPotential 1 2 from rfl, hnm]
    exact (Real.continuous_exp.comp (by fun_prop)).measurable
  have hφ_sr : ∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂) :=
    fun _ _ ↦ isShortRangePotential_stepPotential zero_le_one
  have hψ_mr : ∀ i₁ i₂, IsMediumRangePotential 1 2 (ψ i₁ i₂) :=
    fun _ _ ↦ isMediumRangePotential_normalPotential (by norm_num : (1 : ℝ) < 2)
  have hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r := fun _ _ _ ↦ rfl
  have hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r := fun _ _ _ ↦ rfl
  have hφ_nn : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r := fun i₁ i₂ r hr ↦
    ((isShortRangePotential_iff 1 (φ i₁ i₂)).mp (hφ_sr i₁ i₂)).1 r hr |>.1
  have hψ_nn : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r := fun i₁ i₂ r hr ↦
    ((isMediumRangePotential_iff 1 2 (ψ i₁ i₂)).mp (hψ_mr i₁ i₂)).1 r hr |>.1
  have hα_s : IsSymmetricMatrix α := (isSymmetricMatrix_iff α).mpr fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> rfl
  have hγ_s : IsSymmetricMatrix γ := (isSymmetricMatrix_iff γ).mpr fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> rfl
  have hcov : ∀ x i, covariateLogIntensity β₀ X β x i ≤ 1 := fun x i ↦ by
    rw [covariateLogIntensity_def]
    simp only [β₀, β, X, Fin.sum_univ_one, zero_add, one_mul]
    exact Real.sin_le_one _
  have hα_le : ∀ i₁ i₂, α i₁ i₂ ≤ 0 := fun i₁ i₂ ↦ by
    dsimp [α]; split_ifs <;> norm_num
  have hγ_le : ∀ i₁ i₂, γ i₁ i₂ ≤ 0 := fun i₁ i₂ ↦ by
    dsimp [γ]; split_ifs <;> norm_num
  have hZ_u := gibbsPartitionZ_lt_top_of_nonpos Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ 1
    one_pos 1 hcov hα_le hγ_le (unmarkedU_nonneg φ ⊤) (unmarkedV_nonneg ψ ⊤)
  have hZ_m := gibbsPartitionZ_lt_top_of_nonpos Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ 1
    one_pos 1 hcov hα_le hγ_le (markedU_nonneg φ ⊤) (markedV_nonneg ψ ⊤)
  have hμ_u : IsProbabilityMeasure
      (gibbsMeasure Λ β₀ X β (unmarkedU φ ⊤) (unmarkedV ψ ⊤) α γ 1) :=
    isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ 1
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ one_pos) hZ_u
  have hμ_m : IsProbabilityMeasure
      (gibbsMeasure Λ β₀ X β (markedU φ ⊤) (markedV ψ ⊤) α γ 1) :=
    isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ 1
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ one_pos) hZ_m
  refine ⟨Λ, hΛ_fin, hΛ_null, β₀, X, β, φ, ψ, α, γ, 1,
    fun _ ↦ unitBoxMarkMeasure_univ.symm ▸ one_pos,
    fun _ ↦ ae_posMark_unitBoxMarkMeasure, hX_m, hX_nc, fun _ _ ↦ one_ne_zero,
    hφ_m, hψ_m, hφ_sr, hψ_mr, hα_s, hγ_s,
    by simp [α], by simp [γ], by simp [α], by simp [γ], one_pos,
    hZ_u, hZ_m, ⟨hμ_u, ?_⟩, ⟨hμ_m, ?_⟩⟩
  · exact isPoissonRandomMeasure_condDistrib_species_unmarked Λ β₀ hX_m β hφ_m hψ_m
      hφ_symm hψ_symm hφ_nn hψ_nn hα_s hγ_s (by simp [α]) (by simp [γ]) one_pos hZ_u
  · exact isPoissonRandomMeasure_condDistrib_species_marked Λ
      (fun _ ↦ ae_posMark_unitBoxMarkMeasure) β₀ hX_m β hφ_m hψ_m hφ_symm hψ_symm
      hφ_nn hψ_nn hα_s hγ_s (by simp [α]) (by simp [γ]) one_pos hZ_m

end Papers.arxiv_2205_03967
