module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.QuantileExample

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Cdf

/-!
# Positive 1-Homogeneity and Global `W^g`-Lipschitzness of the Quantile PVF

Formalizes positive 1-homogeneity and global `W^g`-Lipschitzness for `quantilePVF` and its 1D
lift `liftPVF1D (quantilePVF φ)` from Example 2.10 (`ex:2`) of Xiaoqian Gong and Benedetto
Piccoli, *A measure model for the spread of viral infections with mutations* (`arXiv:2203.14515`),
using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2203_14515.quantilePVF_smul_ofReal`:
  Positive 1-homogeneity of `quantilePVF φ` under `ENNReal.ofReal c • I` for `0 < c`.
- `Papers.arxiv_2203_14515.liftPVF1D_quantilePVF_smul_ofReal`:
  Positive 1-homogeneity of `liftPVF1D (quantilePVF φ)` on `Euc 1`.
- `Papers.arxiv_2203_14515.velocityGWassOp_quantilePVF_le`:
  Global Lipschitz bound `𝒲^g(V_φ[μ₁], V_φ[μ₂]) ≤ L_φ * W^g(μ₁, μ₂)` on compactly supported
  finite Borel measures `μ₁, μ₂` on `ℝ^1`.

## Proof summary

Given compactly supported finite measures `μ₁, μ₂` on `Euc 1`, push forward via the linear
isometry `euc1ToReal : Euc 1 ≃ₗᵢ[ℝ] ℝ` to `I₁, I₂ : Measure ℝ`, obtain optimal dominated
sub-measures `Ĩ₁ ≤ I₁`, `Ĩ₂ ≤ I₂` realizing `W^g(I₁, I₂)` with equal mass `m`, pull the
Radon–Nikodym density `dĨₖ / dIₖ` back along the quantile `Qₖ` of `Mₖ⁻¹ • Iₖ` to a density
`ρₖ ∈ [0, 1]` on `(0, 1)`, and couple `V₁', V₂'` along `(Q₁ ∘ U₁, φ ∘ U₁)` and
`(Q₂ ∘ U₂, φ ∘ U₂)` using the quantile `Uₖ` of the rescaled measure `νₖ = (Mₖ / m) • ρₖ λ`.
By monotone quantile uniqueness `Qₖ ∘ Uₖ =ᵐ (m⁻¹ • Ĩₖ).quantile`, the spatial projection is
an optimal `W₁`-coupling of `Ĩ₁` and `Ĩ₂`, while `m |Uₖ(t) - t| ≤ Mₖ - m` pointwise on `(0, 1)`.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Positive 1-homogeneity of `quantilePVF` -/

/-- Positive 1-homogeneity of `quantilePVF φ` under positive real scalar multiplication. -/
theorem quantilePVF_smul_ofReal {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {I : Measure ℝ} :
    quantilePVF φ (ENNReal.ofReal c • I) = ENNReal.ofReal c • quantilePVF φ I := by
  rw [quantilePVF_def, quantilePVF_def]
  have hc0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_pos.mpr hc |>.ne'
  have hc_top : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hI0 : I univ = 0
  · simp [hI0]
  · have hsmul0 : (ENNReal.ofReal c • I) univ ≠ 0 := by
      rw [smul_apply, smul_eq_mul]
      exact mul_ne_zero hc0 hI0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsmul0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hI0]
    have hnorm : ((ENNReal.ofReal c • I) univ)⁻¹ • (ENNReal.ofReal c • I) = (I univ)⁻¹ • I := by
      rw [smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (Or.inl hc0) (Or.inl hc_top),
        mul_right_comm, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
    rw [hnorm, smul_apply, smul_eq_mul, smul_smul]

/-- Positive 1-homogeneity of `liftPVF1D (quantilePVF φ)` on `Euc 1`. -/
theorem liftPVF1D_quantilePVF_smul_ofReal {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    {μ : Measure (Euc 1)} [IsFiniteMeasure μ] :
    liftPVF1D (quantilePVF φ) (ENNReal.ofReal c • μ) =
      ENNReal.ofReal c • liftPVF1D (quantilePVF φ) μ := by
  have hfin : IsFiniteMeasure (μ.map euc1ToReal) := Measure.isFiniteMeasure_map μ _
  rw [liftPVF1D_def, liftPVF1D_def,
    Measure.map_smul _ euc1ToReal.continuous.measurable.aemeasurable,
    quantilePVF_smul_ofReal hc,
    Measure.map_smul _ (euc1ToReal.symm.continuous.measurable.prodMap
      euc1ToReal.symm.continuous.measurable).aemeasurable]

/-! ### 2. Isometric 1D reduction for `W^g` and `𝒲^g` -/

private lemma measure_map_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} (h : μ ≤ ν) {f : α → β} (hf : Measurable f) :
    μ.map f ≤ ν.map f :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    exact h (f ⁻¹' s)

private lemma genWassersteinEDist_map_le {X Y : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist 1 1 1 (μ.map e) (ν.map e) ≤ genWassersteinEDist 1 1 1 μ ν := by
  let em : X ≃ᵐ Y := e.toHomeomorph.toMeasurableEquiv
  have he : (⇑e : X → Y) = ⇑em := rfl
  have hiso : Isometry (⇑em) := e.isometry
  have hu (ρ : Measure X) : (ρ.map e) univ = ρ univ := by
    rw [Measure.map_apply e.continuous.measurable .univ, preimage_univ]
  have := Measure.isFiniteMeasure_map μ (⇑e)
  have := Measure.isFiniteMeasure_map ν (⇑e)
  obtain ⟨μ', ν', hmin⟩ := exists_isGWassMinimizer μ ν
  rw [isGWassMinimizer_iff] at hmin
  rcases hmin with ⟨h1, h2, hmass, hmin⟩
  have := isFiniteMeasure_of_le μ h1
  have := isFiniteMeasure_of_le ν h2
  have := Measure.isFiniteMeasure_map μ' (⇑e)
  have := Measure.isFiniteMeasure_map ν' (⇑e)
  have h1m := measure_map_mono h1 e.continuous.measurable
  have h2m := measure_map_mono h2 e.continuous.measurable
  have hmassm : (μ'.map e) univ = (ν'.map e) univ := by rw [hu, hu, hmass]
  refine (genWassersteinEDist_le hmassm).trans_eq ?_
  rw [etvDist_of_ge h1m, etvDist_of_ge h2m, hu, hu, hu, hu, one_mul, one_mul, he,
    TauCeti.wassersteinEDist_map_eq em.measurableEmbedding hiso μ' ν', hmin]

private theorem genWassersteinEDist_map_euc1ToReal (μ₁ μ₂ : Measure (Euc 1))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    genWassersteinEDist 1 1 1 (μ₁.map euc1ToReal) (μ₂.map euc1ToReal) =
      genWassersteinEDist 1 1 1 μ₁ μ₂ := by
  have hm1 := Measure.isFiniteMeasure_map μ₁ (⇑euc1ToReal)
  have hm2 := Measure.isFiniteMeasure_map μ₂ (⇑euc1ToReal)
  refine le_antisymm (genWassersteinEDist_map_le euc1ToReal.toIsometryEquiv μ₁ μ₂) ?_
  calc genWassersteinEDist 1 1 1 μ₁ μ₂
      = genWassersteinEDist 1 1 1 ((μ₁.map euc1ToReal).map euc1ToReal.symm)
          ((μ₂.map euc1ToReal).map euc1ToReal.symm) := by
        rw [Measure.map_map euc1ToReal.symm.continuous.measurable euc1ToReal.continuous.measurable,
          Measure.map_map euc1ToReal.symm.continuous.measurable euc1ToReal.continuous.measurable]
        simp
    _ ≤ genWassersteinEDist 1 1 1 (μ₁.map euc1ToReal) (μ₂.map euc1ToReal) :=
        genWassersteinEDist_map_le euc1ToReal.symm.toIsometryEquiv _ _

private theorem velocityGWassOp_liftPVF1D_le_of_1d {φ : ℝ → ℝ}
    {μ₁ μ₂ : Measure (Euc 1)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hfst1 : (liftPVF1D (quantilePVF φ) μ₁).fst = μ₁)
    (hfst2 : (liftPVF1D (quantilePVF φ) μ₂).fst = μ₂)
    {V₁' V₂' : Measure (ℝ × ℝ)} {T : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (hV₁ : V₁' ≤ quantilePVF φ (μ₁.map euc1ToReal))
    (hV₂ : V₂' ≤ quantilePVF φ (μ₂.map euc1ToReal))
    (hT : TauCeti.IsCoupling T V₁' V₂')
    (hmin : IsGWassMinimizer (μ₁.map euc1ToReal) (μ₂.map euc1ToReal) V₁'.fst V₂'.fst)
    (hopt : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2)
      (T.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1))) V₁'.fst V₂'.fst) :
    velocityGWassOp (liftPVF1D (quantilePVF φ) μ₁) (liftPVF1D (quantilePVF φ) μ₂) ≤
      ∫⁻ p, edist p.1.2 p.2.2 ∂T := by
  let e1 : ℝ ≃ᵐ Euc 1 := euc1ToReal.symm.toHomeomorph.toMeasurableEquiv
  let e2 : (ℝ × ℝ) ≃ᵐ TangentEuc 1 :=
    (euc1ToReal.symm.toHomeomorph.prodCongr euc1ToReal.symm.toHomeomorph).toMeasurableEquiv
  have he2_eq : (⇑e2 : ℝ × ℝ → TangentEuc 1) = Prod.map euc1ToReal.symm euc1ToReal.symm := rfl
  have he2_meas : Measurable (⇑e2) := e2.measurable
  have hle1 : V₁'.map e2 ≤ liftPVF1D (quantilePVF φ) μ₁ := by
    rw [liftPVF1D_def, ← he2_eq]; exact measure_map_mono hV₁ he2_meas
  have hle2 : V₂'.map e2 ≤ liftPVF1D (quantilePVF φ) μ₂ := by
    rw [liftPVF1D_def, ← he2_eq]; exact measure_map_mono hV₂ he2_meas
  have hTc : TauCeti.IsCoupling (T.map (Prod.map e2 e2)) (V₁'.map e2) (V₂'.map e2) :=
    hT.map he2_meas he2_meas
  have hfst_sub : ∀ W : Measure (ℝ × ℝ), (W.map e2).fst = W.fst.map e1 := fun W ↦ by
    rw [Measure.fst, Measure.map_map measurable_fst he2_meas,
      show Prod.fst ∘ ⇑e2 = (⇑e1) ∘ Prod.fst from rfl,
      ← Measure.map_map e1.measurable measurable_fst, ← Measure.fst]
  have hmin_lift : IsGWassMinimizer (liftPVF1D (quantilePVF φ) μ₁).fst
      (liftPVF1D (quantilePVF φ) μ₂).fst (V₁'.map e2).fst (V₂'.map e2).fst := by
    rw [hfst1, hfst2, hfst_sub V₁', hfst_sub V₂', isGWassMinimizer_iff]
    rw [isGWassMinimizer_iff] at hmin
    rcases hmin with ⟨h1, h2, hm, heq⟩
    have hu1 (ν : Measure ℝ) : (ν.map e1) univ = ν univ := by
      rw [Measure.map_apply e1.measurable .univ, preimage_univ]
    have hback (μ : Measure (Euc 1)) : (μ.map euc1ToReal).map e1 = μ := by
      rw [Measure.map_map e1.measurable euc1ToReal.continuous.measurable]; simp [e1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hback μ₁]; exact measure_map_mono h1 e1.measurable
    · rw [← hback μ₂]; exact measure_map_mono h2 e1.measurable
    · rw [hu1, hu1, hm]
    · rw [← genWassersteinEDist_map_euc1ToReal μ₁ μ₂, ← heq, hu1, hu1,
        show μ₁ univ = (μ₁.map euc1ToReal) univ by
          rw [Measure.map_apply euc1ToReal.continuous.measurable .univ, preimage_univ],
        show μ₂ univ = (μ₂.map euc1ToReal) univ by
          rw [Measure.map_apply euc1ToReal.continuous.measurable .univ, preimage_univ],
        TauCeti.wassersteinEDist_map_eq e1.measurableEmbedding euc1ToReal.symm.isometry]
  have hopt_lift : TauCeti.IsOptimalCoupling (fun z : Euc 1 × Euc 1 ↦ edist z.1 z.2)
      ((T.map (Prod.map e2 e2)).map projBasePair) (V₁'.map e2).fst (V₂'.map e2).fst := by
    have hcomp_eq : projBasePair ∘ Prod.map (⇑e2) (⇑e2) =
        Prod.map (⇑e1) (⇑e1) ∘ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1)) := by
      ext p <;> simp [e1, e2]
    rw [hfst_sub V₁', hfst_sub V₂',
      Measure.map_map measurable_projBasePair (he2_meas.prodMap he2_meas), hcomp_eq,
      ← Measure.map_map (e1.measurable.prodMap e1.measurable) (by fun_prop)]
    have hopt' : TauCeti.IsOptimalCoupling
        (fun z : ℝ × ℝ ↦ edist (e1 z.1) (e1 z.2))
        (T.map fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1)) V₁'.fst V₂'.fst := by
      simpa [e1, euc1ToReal.symm.isometry.edist_eq] using hopt
    exact hopt'.map e1 e1
  refine (velocityGWassOp_le hle1 hle2 hTc hmin_lift hopt_lift).trans_eq ?_
  rw [lintegral_map (by fun_prop) (he2_meas.prodMap he2_meas)]
  exact lintegral_congr fun p ↦ euc1ToReal.symm.isometry.edist_eq p.1.2 p.2.2

/-! ### 3. 1D Radon–Nikodym quantile coupling and transport cost bound -/

private lemma isOptimalCoupling_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {cost : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞)
    (hopt : TauCeti.IsOptimalCoupling cost π μ ν) :
    TauCeti.IsOptimalCoupling cost (c • π) (c • μ) (c • ν) := by
  refine TauCeti.isOptimalCoupling_iff.mpr ⟨hopt.toIsCoupling.smul c, fun σ hσ ↦ ?_⟩
  have hσ' : TauCeti.IsCoupling (c⁻¹ • σ) μ ν := by
    simpa [smul_smul, ENNReal.inv_mul_cancel hc0 hc_top] using hσ.smul c⁻¹
  have hle := hopt.lintegral_le hσ'
  calc ∫⁻ z, cost z ∂(c • π)
      = c * ∫⁻ z, cost z ∂π := by rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ c * ∫⁻ z, cost z ∂(c⁻¹ • σ) := mul_le_mul_right hle c
    _ = c * (c⁻¹ * ∫⁻ z, cost z ∂σ) := by rw [lintegral_smul_measure, smul_eq_mul]
    _ = (c * c⁻¹) * ∫⁻ z, cost z ∂σ := (mul_assoc _ _ _).symm
    _ = ∫⁻ z, cost z ∂σ := by rw [ENNReal.mul_inv_cancel hc0 hc_top, one_mul]

private lemma quantile_withDensity_dist_bound {M m : ℝ≥0∞} (hm0 : m ≠ 0) (hm_top : m ≠ ∞)
    (hm_le : m ≤ M) (hM_top : M ≠ ∞) {ρ : ℝ → ℝ} (hρ_le : ∀ u, ρ u ≤ 1)
    (hmass : M * (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun u ↦ ENNReal.ofReal (ρ u)) univ = m) :
    let ν := (M / m) • (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun u ↦ ENNReal.ofReal (ρ u))
    IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Ioo (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ν.quantile t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, m.toReal * |ν.quantile t - t| ≤ (M - m).toReal) := by
  let leb0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let lebm : Measure ℝ := leb0.withDensity (fun u ↦ ENNReal.ofReal (ρ u))
  let ν : Measure ℝ := (M / m) • lebm
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    change (M / m) * lebm univ = 1
    rw [div_eq_mul_inv, mul_comm M m⁻¹, mul_assoc, hmass, ENNReal.inv_mul_cancel hm0 hm_top]⟩
  have hν_noAtoms : NullSingletonClass ν := ⟨fun x ↦ by
    change (M / m) * lebm {x} = 0
    have hleb0 : leb0 {x} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null inter_subset_left (measure_singleton x)
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_eq_zero.mpr hleb0,
      lintegral_zero_measure, mul_zero]⟩
  have hν_compl : ν (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    change (M / m) * lebm (Ioo (0 : ℝ) 1)ᶜ = 0
    have hleb0 : leb0 (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo.compl]; simp
    rw [withDensity_apply _ measurableSet_Ioo.compl, Measure.restrict_eq_zero.mpr hleb0,
      lintegral_zero_measure, mul_zero]
  have hq_mem : ∀ t ∈ Ioo (0 : ℝ) 1, ν.quantile t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    Set.ordConnected_Ioo.quantile_mem (ae_iff.mpr hν_compl) ht.1 ht.2
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_top
  have hm_le_real : m.toReal ≤ M.toReal := ENNReal.toReal_mono hM_top hm_le
  have hMm_top : M / m ≠ ∞ := ENNReal.div_ne_top hM_top hm0
  have hle1 : lebm ≤ leb0 :=
    le_trans (withDensity_mono (.of_forall fun u ↦ ENNReal.ofReal_le_one.mpr (hρ_le u))) (by simp)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, m.toReal * |ν.quantile t - t| ≤ (M - m).toReal := by
    intro t ht
    have hqt := hq_mem t ht
    have hcdf_eq : cdf ν (ν.quantile t) = t := Measure.cdf_quantile_of_noAtoms ν ht.1 ht.2
    have hIic : ν (Iic (ν.quantile t)) ≤ (M / m) * ENNReal.ofReal (ν.quantile t) := by
      change (M / m) * lebm (Iic (ν.quantile t)) ≤ (M / m) * ENNReal.ofReal (ν.quantile t)
      refine mul_le_mul_right ((hle1 (Iic _)).trans ?_) (M / m)
      rw [Measure.restrict_apply measurableSet_Iic,
        show ENNReal.ofReal (ν.quantile t) = volume (Ioc (0 : ℝ) (ν.quantile t)) by
          rw [Real.volume_Ioc, sub_zero]]
      exact measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1⟩
    have hIoi : ν (Ioi (ν.quantile t)) ≤ (M / m) * ENNReal.ofReal (1 - ν.quantile t) := by
      change (M / m) * lebm (Ioi (ν.quantile t)) ≤ (M / m) * ENNReal.ofReal (1 - ν.quantile t)
      refine mul_le_mul_right ((hle1 (Ioi _)).trans ?_) (M / m)
      rw [Measure.restrict_apply measurableSet_Ioi, ← Real.volume_Ioo]
      exact measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.2⟩
    have hIic_real : t ≤ (M.toReal / m.toReal) * ν.quantile t := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hMm_top ENNReal.ofReal_ne_top) hIic
      rwa [← Measure.real, ← cdf_eq_real, hcdf_eq, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_ofReal hqt.1.le] at h
    have hIoi_real : 1 - t ≤ (M.toReal / m.toReal) * (1 - ν.quantile t) := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hMm_top ENNReal.ofReal_ne_top) hIoi
      rwa [← Measure.real, Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_eq, ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_ofReal (sub_nonneg.mpr hqt.2.le)] at h
    have h1 : m.toReal * t ≤ M.toReal * ν.quantile t := by
      calc m.toReal * t ≤ m.toReal * ((M.toReal / m.toReal) * ν.quantile t) :=
            mul_le_mul_of_nonneg_left hIic_real hm_pos.le
        _ = M.toReal * ν.quantile t := by field_simp [hm_pos.ne']
    have h2 : m.toReal * (1 - t) ≤ M.toReal * (1 - ν.quantile t) := by
      calc m.toReal * (1 - t) ≤ m.toReal * ((M.toReal / m.toReal) * (1 - ν.quantile t)) :=
            mul_le_mul_of_nonneg_left hIoi_real hm_pos.le
        _ = M.toReal * (1 - ν.quantile t) := by field_simp [hm_pos.ne']
    have hsub1 : m.toReal * (t - ν.quantile t) ≤ M.toReal - m.toReal := by nlinarith [hqt.2]
    have hsub2 : m.toReal * (ν.quantile t - t) ≤ M.toReal - m.toReal := by nlinarith [hqt.1]
    have hmul : |m.toReal * (ν.quantile t - t)| ≤ M.toReal - m.toReal :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hm_pos] at hmul
    rwa [ENNReal.toReal_sub_of_le hm_le hM_top]
  exact ⟨hν_prob, hν_noAtoms, hν_compl, hq_mem, hbound⟩

private lemma map_quantile_withDensity_rnDeriv (I Ĩ : Measure ℝ) [IsFiniteMeasure I]
    (hĨ_le : Ĩ ≤ I) (hI0 : I univ ≠ 0) :
    let M := I univ
    let P := M⁻¹ • I
    let Q := P.quantile
    let r := Ĩ.rnDeriv I
    let ρ : ℝ → ℝ := fun u ↦ min 1 (r (Q u)).toReal
    let leb0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let lebm : Measure ℝ := leb0.withDensity (fun u ↦ ENNReal.ofReal (ρ u))
    (∀ u, ρ u ≤ 1) ∧ M • lebm.map Q = Ĩ ∧ M * lebm univ = Ĩ univ := by
  intro M P Q r ρ leb0 lebm
  have hM_top : M ≠ ∞ := measure_ne_top I univ
  have : IsFiniteMeasure Ĩ := isFiniteMeasure_of_le I hĨ_le
  have : IsProbabilityMeasure P := ⟨by simp [P, M, ENNReal.inv_mul_cancel hI0 hM_top]⟩
  have hr_meas : Measurable r := Measure.measurable_rnDeriv Ĩ I
  have hQ_meas : Measurable Q := Measure.measurable_quantile P
  have hρ_le : ∀ u, ρ u ≤ 1 := fun u ↦ min_le_left 1 _
  have hr_ae_I : r ≤ᵐ[I] 1 := Measure.rnDeriv_le_one_of_le hĨ_le
  have hr_ae_P : ∀ᵐ x ∂P, r x ≤ 1 := by
    change ∀ᵐ x ∂I, r x ≤ 1 at hr_ae_I
    rw [ae_iff] at hr_ae_I ⊢
    have hsm : (M • P) {x | ¬ r x ≤ 1} = 0 := by
      simpa [P, M, smul_smul, ENNReal.mul_inv_cancel hI0 hM_top] using hr_ae_I
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hsm
    exact hsm.resolve_left hI0
  have hrQ_ae : ∀ᵐ u ∂leb0, r (Q u) ≤ 1 := by
    have hmap : ∀ᵐ x ∂(leb0.map Q), r x ≤ 1 := by
      dsimp only [Q, leb0]
      rwa [Measure.map_quantile_volume_Ioo P]
    exact ae_of_ae_map (p := fun x ↦ r x ≤ 1) hQ_meas.aemeasurable hmap
  have hdens_ae : (fun u ↦ ENNReal.ofReal (ρ u)) =ᵐ[leb0] (fun u ↦ r (Q u)) := by
    filter_upwards [hrQ_ae] with u hu
    have hne_top : r (Q u) ≠ ∞ := (lt_of_le_of_lt hu ENNReal.one_lt_top).ne
    have htoReal : (r (Q u)).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hu
    change ENNReal.ofReal (min 1 (r (Q u)).toReal) = r (Q u)
    rw [min_eq_right htoReal, ENNReal.ofReal_toReal hne_top]
  have hmap_Q : lebm.map Q = P.withDensity r := by
    rw [show lebm = leb0.withDensity (fun u ↦ r (Q u)) from withDensity_congr_ae hdens_ae]
    ext s hs
    rw [Measure.map_apply hQ_meas hs, withDensity_apply _ (hs.preimage hQ_meas),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hQ_meas),
      ← lintegral_indicator hs, ← Measure.map_quantile_volume_Ioo P,
      lintegral_map (hr_meas.indicator hs) hQ_meas]
    congr 1
  have hM_eq : M • lebm.map Q = Ĩ := by
    rw [hmap_Q, ← withDensity_smul_measure M r,
      show M • P = I by simp [P, M, smul_smul, ENNReal.mul_inv_cancel hI0 hM_top]]
    exact Measure.withDensity_rnDeriv_eq Ĩ I (Measure.absolutelyContinuous_of_le hĨ_le)
  have hM_mass : M * lebm univ = Ĩ univ := by
    have := congrArg (fun ν : Measure ℝ ↦ ν univ) hM_eq
    simpa [smul_apply, smul_eq_mul, Measure.map_apply hQ_meas MeasurableSet.univ] using this
  exact ⟨hρ_le, hM_eq, hM_mass⟩

private lemma quantile_sub_coupling_side {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {I Ĩ : Measure ℝ} [IsFiniteMeasure I] (hĨ_le : Ĩ ≤ I) {m : ℝ≥0∞}
    (hm_eq : Ĩ univ = m) (hm0 : m ≠ 0) (hm_top : m ≠ ∞) :
    ∃ (V' : Measure (ℝ × ℝ)) (Q U : ℝ → ℝ),
      V' ≤ quantilePVF φ I ∧ V'.fst = Ĩ ∧ Measurable Q ∧ Measurable U ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, U t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, m.toReal * |U t - t| ≤ (I univ - m).toReal) ∧
      (fun t ↦ Q (U t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (m⁻¹ • Ĩ).quantile ∧
      m • (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ (Q (U t), φ (U t))) = V' := by
  have hI0 : I univ ≠ 0 :=
    fun h0 ↦ hm0 (le_antisymm (by rw [← hm_eq, ← h0]; exact hĨ_le univ) bot_le)
  let M := I univ
  have hM_top : M ≠ ∞ := measure_ne_top I univ
  let P := M⁻¹ • I; let Q := P.quantile
  let leb0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ρ : ℝ → ℝ := fun u ↦ min 1 ((Ĩ.rnDeriv I) (Q u)).toReal
  let lebm : Measure ℝ := leb0.withDensity (fun u ↦ ENNReal.ofReal (ρ u))
  obtain ⟨hρ_le, hQ_eq, hm_mass⟩ := map_quantile_withDensity_rnDeriv I Ĩ hĨ_le hI0
  let V' : Measure (ℝ × ℝ) := M • lebm.map (fun u ↦ (Q u, φ u))
  have hV_le : V' ≤ quantilePVF φ I := by
    rw [quantilePVF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hI0]
    have hleb_le : lebm ≤ leb0 :=
      le_trans (withDensity_mono (.of_forall fun u ↦ ENNReal.ofReal_le_one.mpr (hρ_le u))) (by simp)
    refine Measure.le_iff.mpr fun s _ ↦ ?_
    simp only [V', smul_apply, smul_eq_mul]
    exact mul_le_mul_right
      (measure_map_mono hleb_le ((Measure.measurable_quantile P).prodMk hφ_meas) s) M
  have hV_fst : V'.fst = Ĩ := by
    rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst ((Measure.measurable_quantile P).prodMk hφ_meas)]
    exact hQ_eq
  obtain ⟨hν_prob, _, _, hU_mem, hU_bd⟩ := quantile_withDensity_dist_bound hm0 hm_top
    (hm_eq ▸ hĨ_le univ) hM_top hρ_le (hm_mass.trans hm_eq)
  let ν := (M / m) • lebm; let U := ν.quantile; let J := m⁻¹ • Ĩ
  have hJ_prob : IsProbabilityMeasure J :=
    ⟨by rw [smul_apply, smul_eq_mul, hm_eq, ENNReal.inv_mul_cancel hm0 hm_top]⟩
  have hQU_ae : (fun t ↦ Q (U t)) =ᵐ[leb0] J.quantile := by
    have hmono : MonotoneOn (fun t ↦ Q (U t)) (Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦
      (Measure.monotoneOn_quantile P) (hU_mem s hs) (hU_mem t ht)
        ((Measure.monotoneOn_quantile ν) hs ht hst)
    have hmap : leb0.map (fun t ↦ Q (U t)) = J := by
      change leb0.map (Q ∘ U) = J
      rw [← Measure.map_map (Measure.measurable_quantile P) (Measure.measurable_quantile ν),
        Measure.map_quantile_volume_Ioo ν,
        Measure.map_smul _ (Measure.measurable_quantile P).aemeasurable,
        div_eq_mul_inv, mul_comm M m⁻¹, ← smul_smul, hQ_eq]
    exact (hmap ▸ Measure.quantile_map_volume_Ioo_ae hmono).symm
  have hm_f : m • leb0.map (fun t ↦ (Q (U t), φ (U t))) = V' := by
    change m • leb0.map ((fun u ↦ (Q u, φ u)) ∘ U) = V'
    rw [← Measure.map_map ((Measure.measurable_quantile P).prodMk hφ_meas)
        (Measure.measurable_quantile ν),
      Measure.map_quantile_volume_Ioo ν,
      Measure.map_smul _ ((Measure.measurable_quantile P).prodMk hφ_meas).aemeasurable,
      smul_smul, div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hm0 hm_top, mul_one]
  exact ⟨V', Q, U, hV_le, hV_fst, Measure.measurable_quantile P, Measure.measurable_quantile ν,
    hU_mem, hU_bd, hQU_ae, hm_f⟩

private theorem velocityGWassOp_quantilePVF_1d_witness {φ : ℝ → ℝ} {Lφ : ℝ} (hLφ : 0 ≤ Lφ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hφ_meas : Measurable φ) (I₁ I₂ : Measure ℝ) [IsFiniteMeasure I₁] [IsFiniteMeasure I₂] :
    ∃ (V₁' V₂' : Measure (ℝ × ℝ)) (T : Measure ((ℝ × ℝ) × (ℝ × ℝ))),
      V₁' ≤ quantilePVF φ I₁ ∧ V₂' ≤ quantilePVF φ I₂ ∧
      TauCeti.IsCoupling T V₁' V₂' ∧ IsGWassMinimizer I₁ I₂ V₁'.fst V₂'.fst ∧
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2)
        (T.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1))) V₁'.fst V₂'.fst ∧
      ∫⁻ p, edist p.1.2 p.2.2 ∂T ≤ ENNReal.ofReal Lφ * genWassersteinEDist 1 1 1 I₁ I₂ := by
  obtain ⟨Ĩ₁, Ĩ₂, hmin⟩ := exists_isGWassMinimizer I₁ I₂
  rw [isGWassMinimizer_iff] at hmin
  rcases hmin with ⟨h1_le, h2_le, hmass, hmin⟩
  have := isFiniteMeasure_of_le I₁ h1_le; have := isFiniteMeasure_of_le I₂ h2_le
  let m : ℝ≥0∞ := Ĩ₁ univ
  have hm_top : m ≠ ∞ := measure_ne_top Ĩ₁ univ
  by_cases hm0 : m = 0
  · have hĨ₁0 : Ĩ₁ = 0 := Measure.measure_univ_eq_zero.mp hm0
    have hĨ₂0 : Ĩ₂ = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans hm0)
    refine ⟨0, 0, 0, bot_le, bot_le, TauCeti.isCoupling_zero, ?_, ?_, by simp⟩
    · rw [isGWassMinimizer_iff]
      simpa [hĨ₁0, hĨ₂0] using And.intro h1_le (And.intro h2_le (And.intro hmass hmin))
    · simp only [Measure.map_zero, Measure.fst_zero]
      exact TauCeti.isOptimalCoupling_iff.mpr ⟨TauCeti.isCoupling_zero, fun _ _ ↦ by simp⟩
  · obtain ⟨V₁', Q₁, U₁, hV₁_le, hV₁_fst, hQ₁_m, hU₁_m, hU₁_mem, hU₁_bd, hQU₁_ae, hm_f₁⟩ :=
      quantile_sub_coupling_side hφ_meas h1_le rfl hm0 hm_top
    obtain ⟨V₂', Q₂, U₂, hV₂_le, hV₂_fst, hQ₂_m, hU₂_m, hU₂_mem, hU₂_bd, hQU₂_ae, hm_f₂⟩ :=
      quantile_sub_coupling_side hφ_meas h2_le hmass.symm hm0 hm_top
    let leb0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let J₁ := m⁻¹ • Ĩ₁; let J₂ := m⁻¹ • Ĩ₂
    have hJ₁_prob : IsProbabilityMeasure J₁ :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hm_top]⟩
    have hJ₂_prob : IsProbabilityMeasure J₂ :=
      ⟨by rw [smul_apply, smul_eq_mul, ← hmass, ENNReal.inv_mul_cancel hm0 hm_top]⟩
    let f₁ : ℝ → ℝ × ℝ := fun t ↦ (Q₁ (U₁ t), φ (U₁ t))
    let f₂ : ℝ → ℝ × ℝ := fun t ↦ (Q₂ (U₂ t), φ (U₂ t))
    have hf₁_m : Measurable f₁ := (hQ₁_m.comp hU₁_m).prodMk (hφ_meas.comp hU₁_m)
    have hf₂_m : Measurable f₂ := (hQ₂_m.comp hU₂_m).prodMk (hφ_meas.comp hU₂_m)
    let T : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := m • leb0.map fun t ↦ (f₁ t, f₂ t)
    have hT_coup : TauCeti.IsCoupling T V₁' V₂' := by
      rw [← hm_f₁, ← hm_f₂]
      exact (TauCeti.isCoupling_map_prodMk_of_aemeasurable
        hf₁_m.aemeasurable hf₂_m.aemeasurable rfl rfl).smul m
    have hT_proj : T.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1)) =
        m • (J₁.quantileCoupling J₂) := by
      have hproj_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1)) := by fun_prop
      rw [Measure.map_smul _ hproj_m.aemeasurable, Measure.map_map hproj_m (hf₁_m.prodMk hf₂_m),
        Measure.quantileCoupling_def]
      congr 1; refine Measure.map_congr ?_
      filter_upwards [hQU₁_ae, hQU₂_ae] with t ht₁ ht₂
      simp [f₁, f₂, ht₁, ht₂, J₁, J₂, m]
    have hT_opt : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2)
        (T.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.1.1, p.2.1))) V₁'.fst V₂'.fst := by
      have hqopt' : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2)
          (J₁.quantileCoupling J₂) J₁ J₂ := by
        simpa [ENNReal.rpow_one] using
          Measure.isOptimalCoupling_quantileCoupling J₁ J₂ (p := 1) le_rfl
      rw [hT_proj, hV₁_fst, hV₂_fst,
        show Ĩ₁ = m • J₁ by simp [J₁, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top],
        show Ĩ₂ = m • J₂ by simp [J₂, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top]]
      exact isOptimalCoupling_smul hm0 hm_top hqopt'
    have hcost : ∫⁻ p, edist p.1.2 p.2.2 ∂T ≤
        ENNReal.ofReal Lφ * genWassersteinEDist 1 1 1 I₁ I₂ := by
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_map (by fun_prop) (hf₁_m.prodMk hf₂_m), ← lintegral_const_mul _ (by fun_prop)]
      have hmU (U : ℝ → ℝ) (M : ℝ≥0∞) (hM_top : M ≠ ∞) (t : ℝ)
          (hb : m.toReal * |U t - t| ≤ (M - m).toReal) :
          m * ENNReal.ofReal |U t - t| ≤ M - m := by
        calc m * ENNReal.ofReal |U t - t|
            = ENNReal.ofReal (m.toReal * |U t - t|) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm_top]
          _ ≤ ENNReal.ofReal (M - m).toReal := ENNReal.ofReal_le_ofReal hb
          _ = M - m := ENNReal.ofReal_toReal (ENNReal.sub_ne_top hM_top)
      calc ∫⁻ t, m * edist (φ (U₁ t)) (φ (U₂ t)) ∂leb0
          ≤ ∫⁻ _, ENNReal.ofReal Lφ * ((I₁ univ - m) + (I₂ univ - m)) ∂leb0 := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hlip : edist (φ (U₁ t)) (φ (U₂ t)) ≤
                ENNReal.ofReal Lφ * (ENNReal.ofReal |U₁ t - t| + ENNReal.ofReal |U₂ t - t|) := by
              rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
                ← ENNReal.ofReal_mul hLφ]
              refine ENNReal.ofReal_le_ofReal ((hφ_lip _ (hU₁_mem t ht) _ (hU₂_mem t ht)).trans ?_)
              exact mul_le_mul_of_nonneg_left
                ((abs_sub_le (U₁ t) t (U₂ t)).trans_eq (by rw [abs_sub_comm t (U₂ t)])) hLφ
            calc m * edist (φ (U₁ t)) (φ (U₂ t))
                ≤ m * (ENNReal.ofReal Lφ *
                    (ENNReal.ofReal |U₁ t - t| + ENNReal.ofReal |U₂ t - t|)) :=
                  mul_le_mul_right hlip m
              _ = ENNReal.ofReal Lφ *
                    (m * ENNReal.ofReal |U₁ t - t| + m * ENNReal.ofReal |U₂ t - t|) := by ring
              _ ≤ ENNReal.ofReal Lφ * ((I₁ univ - m) + (I₂ univ - m)) :=
                  mul_le_mul_right (add_le_add (hmU U₁ (I₁ univ) (measure_ne_top I₁ univ) t
                    (hU₁_bd t ht)) (hmU U₂ (I₂ univ) (measure_ne_top I₂ univ) t (hU₂_bd t ht))) _
        _ = ENNReal.ofReal Lφ * ((I₁ univ - m) + (I₂ univ - m)) := by
            rw [lintegral_const, show leb0 univ = 1 by simp [leb0], mul_one]
        _ ≤ ENNReal.ofReal Lφ * genWassersteinEDist 1 1 1 I₁ I₂ := by
            refine mul_le_mul_right ?_ _
            change (I₁ univ - Ĩ₁ univ) + (I₂ univ - Ĩ₁ univ) ≤ _
            rw [← hmin, hmass]; exact le_self_add
    refine ⟨V₁', V₂', T, hV₁_le, hV₂_le, hT_coup, ?_, hT_opt, hcost⟩
    rw [isGWassMinimizer_iff]
    simpa [hV₁_fst, hV₂_fst] using And.intro h1_le (And.intro h2_le (And.intro hmass hmin))

/-! ### 4. Global `W^g`-Lipschitzness of `liftPVF1D (quantilePVF φ)` -/

/-- Global `W^g`-Lipschitzness of the lifted quantile PVF `liftPVF1D (quantilePVF φ)` on
`𝓜(ℝ^1)` (Example 2.10, `ex:2`). -/
theorem velocityGWassOp_quantilePVF_le {φ : ℝ → ℝ} {Lφ Mφ : ℝ} (hLφ : 0 ≤ Lφ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    {μ₁ μ₂ : Measure (Euc 1)} (hμ₁ : IsCompactFiniteMeasure μ₁)
    (hμ₂ : IsCompactFiniteMeasure μ₂) :
    velocityGWassOp (liftPVF1D (quantilePVF φ) μ₁) (liftPVF1D (quantilePVF φ) μ₂) ≤
      ENNReal.ofReal (Lφ * gWassDist μ₁ μ₂) := by
  have := hμ₁.isFiniteMeasure; have := hμ₂.isFiniteMeasure
  have := Measure.isFiniteMeasure_map μ₁ (⇑euc1ToReal)
  have := Measure.isFiniteMeasure_map μ₂ (⇑euc1ToReal)
  have hpvf := isPVF_iff.mp (isPVF_quantilePVF hφ_meas hφ_bdd)
  obtain ⟨V₁', V₂', T, hV₁, hV₂, hT, hmin, hopt, hcost⟩ :=
    velocityGWassOp_quantilePVF_1d_witness hLφ hφ_lip hφ_meas
      (μ₁.map euc1ToReal) (μ₂.map euc1ToReal)
  refine (velocityGWassOp_liftPVF1D_le_of_1d (hpvf μ₁ hμ₁).2 (hpvf μ₂ hμ₂).2
    hV₁ hV₂ hT hmin hopt).trans (hcost.trans_eq ?_)
  rw [genWassersteinEDist_map_euc1ToReal μ₁ μ₂, ← ofReal_gWassDist μ₁ μ₂, ENNReal.ofReal_mul hLφ]

end

end

end Papers.arxiv_2203_14515
