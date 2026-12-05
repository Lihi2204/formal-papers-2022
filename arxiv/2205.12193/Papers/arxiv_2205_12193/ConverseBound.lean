module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2205_12193.ChannelModel

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Genie-Aided Converse Capacity Bound and Compactness of the WDM Capacity Region

This module proves the genie-aided Kullback–Leibler projection and Fano converse upper bound on
achievable rates and single-user capacity for the multi-user peak-power-constrained optical
wavelength-division multiplexing (WDM) interference channel, together with universal boundedness
and compactness of the operational capacity region and maximum-attainment of single-user capacity,
under standard Lean axioms.

## Main declarations

- **Genie-aided block mutual information bound and non-asymptotic Fano converse**:
  `mutualInfoRV_wdmCodeUserOutput_le_of_sq_xpmPhase_le`,
  `one_sub_userAvgError_mul_logb_le_of_sq_xpmPhase_le`.
- **Universal sign-free converse, compactness of `capacityRegion`, and `IsGreatest` attainment**:
  `absXPMPhaseSum`, `wdmAbsCapacityUpperBound`, `sq_xpmPhase_le_sq_absXPMPhaseSum`,
  `le_general_converse_of_isAchievableWDMRateTuple`, `achievableRate_le_wdmAbsCapacityUpperBound`,
  `mem_capacityRegion_le_wdmAbsCapacityUpperBound`, `isCompact_capacityRegion`,
  `bddAbove_image_capacityRegion_of_pos_sigma`, `bddAbove_image_capacityRegion`,
  `isGreatest_singleUserCapacity`, `exists_mem_capacityRegion_eq_singleUserCapacity`,
  `singleUserCapacity_nonneg`.
- **Genie-aided single-user capacity upper bound**:
  `achievableRate_le_wdmCapacityUpperBound`, `mem_capacityRegion_le_wdmCapacityUpperBound`,
  `singleUserCapacity_le_wdmCapacityUpperBound`,
  `singleUserCapacity_xpmCouplingFromFiber_le_wdmCapacityUpperBound`,
  `exists_threeUser_wdm_converse_witness`.

## Source correspondence

In `SPPCom_2pages.tex` (Section 2):
- : `absXPMPhaseSum`, `sq_xpmPhase_le_sq_absXPMPhaseSum`,
  `mutualInfoRV_wdmCodeUserOutput_le_of_sq_xpmPhase_le`.
-  and :
  `one_sub_userAvgError_mul_logb_le_of_sq_xpmPhase_le`,
  `le_general_converse_of_isAchievableWDMRateTuple`, `isCompact_capacityRegion`,
  `isGreatest_singleUserCapacity`, `achievableRate_le_wdmCapacityUpperBound`,
  `mem_capacityRegion_le_wdmCapacityUpperBound`, `singleUserCapacity_le_wdmCapacityUpperBound`,
  `singleUserCapacity_xpmCouplingFromFiber_le_wdmCapacityUpperBound`.
- : `exists_threeUser_wdm_converse_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Complex Gaussian relative entropy and `n`-fold block product bound -/

section ComplexGaussianKL

/-- When `‖μ‖ ^ 2 ≤ 2 * s ^ 2 - 2 * σ ^ 2`, the relative entropy from
`InformationTheory.complexGaussian1D μ (2 * σ ^ 2)` to
`InformationTheory.complexGaussian1D 0 (2 * s ^ 2)` is at most
`ENNReal.ofReal (Real.log (s ^ 2 / σ ^ 2))`. -/
private theorem klDiv_complexGaussian1D_le_of_norm_sq_le {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ : ℂ} (hμ : ‖μ‖ ^ 2 ≤ 2 * s ^ 2 - 2 * σ ^ 2) :
    InformationTheory.klDiv (InformationTheory.complexGaussian1D μ (2 * σ ^ 2))
      (InformationTheory.complexGaussian1D 0 (2 * s ^ 2)) ≤
        ENNReal.ofReal (Real.log (s ^ 2 / σ ^ 2)) := by
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hs2 : 0 < 2 * s ^ 2 := by positivity
  rw [InformationTheory.klDiv_complexGaussian1D μ 0 hσ2 hs2, sub_zero,
    mul_div_mul_left _ _ two_ne_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : (2 * σ ^ 2 + ‖μ‖ ^ 2) / (2 * s ^ 2) ≤ 1 :=
    (div_le_one hs2).mpr (by linarith)
  linarith

/-- Coordinatewise mean-power bound `‖μ i‖ ^ 2 ≤ 2 * s ^ 2 - 2 * σ ^ 2` across `i : Fin n` implies
`klDiv ≤ ENNReal.ofReal (n * Real.log (s ^ 2 / σ ^ 2))` for `n`-fold complex Gaussian products. -/
private theorem klDiv_pi_complexGaussian1D_le {n : ℕ} {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ : Fin n → ℂ} (hμ : ∀ i : Fin n, ‖μ i‖ ^ 2 ≤ 2 * s ^ 2 - 2 * σ ^ 2) :
    InformationTheory.klDiv
      (Measure.pi fun i : Fin n ↦ InformationTheory.complexGaussian1D (μ i) (2 * σ ^ 2))
      (Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * s ^ 2)) ≤
        ENNReal.ofReal ((n : ℝ) * Real.log (s ^ 2 / σ ^ 2)) := by
  rw [InformationTheory.klDiv_pi_eq_multiInfo_add_sum, InformationTheory.multiInfo_pi, zero_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcoord : ∀ i : Fin n,
        InformationTheory.klDiv
          ((Measure.pi fun j : Fin n ↦
            InformationTheory.complexGaussian1D (μ j) (2 * σ ^ 2)).map (Function.eval i))
          (InformationTheory.complexGaussian1D 0 (2 * s ^ 2)) ≤
            ENNReal.ofReal (Real.log (s ^ 2 / σ ^ 2)) := fun i ↦ by
      rw [(measurePreserving_eval
        (fun j : Fin n ↦ InformationTheory.complexGaussian1D (μ j) (2 * σ ^ 2)) i).map_eq]
      exact klDiv_complexGaussian1D_le_of_norm_sq_le hσ hs (hμ i)
    have hlog_nn : 0 ≤ Real.log (s ^ 2 / σ ^ 2) := by
      have hi₀ := hμ ⟨0, hn⟩
      have h0 : 0 ≤ ‖μ ⟨0, hn⟩‖ ^ 2 := sq_nonneg _
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      exact Real.log_nonneg ((one_le_div hσ2).mpr (by linarith))
    refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

end ComplexGaussianKL

/-! ### Genie-aided block mutual information and non-asymptotic Fano converse -/

section GenieFanoConverse

private lemma dirac_prod_eq_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (x : X) (ν : Measure Y) [SigmaFinite ν] :
    (Measure.dirac x).prod ν = ν.map (fun y ↦ (x, y)) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hmeas : Measurable (fun y : Y ↦ (x, y)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s
  · have hpre : (fun y : Y ↦ (x, y)) ⁻¹' (s ×ˢ t) = t := by ext y; simp [hx]
    simp [hx, hpre]
  · have hpre : (fun y : Y ↦ (x, y)) ⁻¹' (s ×ˢ t) = ∅ := by ext y; simp [hx]
    simp [hx, hpre]

private lemma map_graph_dirac_prod {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (x : X) (ν : Measure Y) [IsProbabilityMeasure ν]
    {g : X → Y → Z} (hjoint : Measurable (fun p : X × Y ↦ (p.1, g p.1 p.2)))
    (hgx : Measurable (g x)) :
    ((Measure.dirac x).prod ν).map (fun p : X × Y ↦ (p.1, g p.1 p.2)) =
      (Measure.dirac x).prod (ν.map (g x)) := by
  have hmeas_x : Measurable (fun y : Y ↦ (x, y)) := measurable_const.prodMk measurable_id
  have hmeas_z : Measurable (fun z : Z ↦ (x, z)) := measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure (ν.map (g x)) :=
    ⟨by rw [Measure.map_apply hgx .univ, preimage_univ, measure_univ]⟩
  rw [dirac_prod_eq_map x ν, dirac_prod_eq_map x (ν.map (g x)),
    Measure.map_map hjoint hmeas_x, Measure.map_map hmeas_z hgx]
  rfl

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (E : Set X) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma coe_finset_sum_nnreal {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) :
    (∑ i ∈ s, (w i : ℝ≥0∞)) = ((∑ i ∈ s, w i : ℝ≥0) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih]

private lemma finset_sum_smul_prod {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (w : ι → ℝ≥0) (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure Y) [IsFiniteMeasure ν] :
    (∑ i ∈ s, w i • μ i).prod ν = ∑ i ∈ s, w i • ((μ i).prod ν) := by
  have : IsFiniteMeasure (∑ i ∈ s, w i • μ i) :=
    ⟨by
      rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top (w i • μ i) _⟩
  refine Measure.prod_eq fun A B _ _ ↦ ?_
  rw [finset_sum_measure_apply, finset_sum_measure_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_apply, Measure.prod_prod, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma map_finset_sum_smul {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (w : ι → ℝ≥0) (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, w i • μ i).map f = ∑ i ∈ s, w i • ((μ i).map f) := by
  ext E hE
  simp [Measure.map_apply hf hE]

private lemma discrete_prob_eq_sum_dirac {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (μ : Measure I) [IsProbabilityMeasure μ] :
    (∑ i : I, (μ {i}).toNNReal = 1) ∧ μ = ∑ i : I, (μ {i}).toNNReal • Measure.dirac i := by
  classical
  have hcoe : ∀ i : I, (((μ {i}).toNNReal : ℝ≥0) : ℝ≥0∞) = μ {i} :=
    fun i ↦ ENNReal.coe_toNNReal (measure_ne_top μ {i})
  refine ⟨?_, ?_⟩
  · apply ENNReal.coe_inj.mp
    rw [← coe_finset_sum_nnreal]
    simp_rw [hcoe]
    rw [sum_measure_singleton]
    simp
  · ext s hs
    have hs_eq : s = ((Finset.univ.filter (· ∈ s) : Finset I) : Set I) := by ext x; simp
    conv_lhs => rw [hs_eq]
    rw [← sum_measure_singleton, Finset.sum_filter, finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hcoe i, Measure.dirac_apply' i hs]
    by_cases hi : i ∈ s <;> simp [hi]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (P.map e) (Q.map e) = InformationTheory.klDiv P Q := by
  refine le_antisymm (InformationTheory.klDiv_map_le P Q e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (P.map e) (Q.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma map_userShift_complexGaussianPi {n : ℕ} (μ : Fin n → ℂ) (σ : ℝ) :
    (Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * σ ^ 2)).map
        (fun η i ↦ μ i + η i) =
      Measure.pi fun i : Fin n ↦ InformationTheory.complexGaussian1D (μ i) (2 * σ ^ 2) := by
  change (Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * σ ^ 2)).map
      (fun η i ↦ (fun z ↦ μ i + z) (η i)) = _
  rw [Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
  congr 1; funext i
  rw [complexGaussian1D_map_add_left, add_zero]

/-- **Genie-aided block mutual information upper bound**: if `(xpmPhase ... k i) ^ 2 ≤ B ^ 2`
holds across all multi-user codewords and symbol indices `i : Fin n`, then the mutual information
between user `k`'s message and user `k`'s received length-`n` output vector is at most
`ENNReal.ofReal (n * log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)))`. -/
theorem mutualInfoRV_wdmCodeUserOutput_le_of_sq_xpmPhase_le {K n : ℕ} {P σ : Fin K → ℝ}
    {L : Fin K → ℕ} {M : ℕ} {c : Fin K → Fin K → ℤ → ℝ}
    (code : WDMBlockCode K n P L) (hL : ∀ v : Fin K, 1 ≤ L v)
    {k : Fin K} (hPk : 0 ≤ P k) (hσk : 0 < σ k) {B : ℝ}
    (hB : ∀ (m : ∀ v : Fin K, Fin (L v)) (i : Fin n),
      (xpmPhase M c (fun v ↦ code.encoder v (m v)) k i) ^ 2 ≤ B ^ 2) :
    InformationTheory.mutualInfoRV (fun ω ↦ ω.1 k) (wdmCodeUserOutput M c code k)
      (wdmCodeSampleMeasure (n := n) L σ) ≤
        ENNReal.ofReal ((n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))) := by
  cases K with
  | zero => exact k.elim0
  | succ K' =>
    have hprob_u : ∀ v : Fin (K' + 1), IsProbabilityMeasure (uniformFinMeasure (L v)) :=
      fun v ↦ isProbabilityMeasure_uniformFinMeasure (hL v)
    have hprob_msg : IsProbabilityMeasure (wdmMsgMeasure L) := isProbabilityMeasure_wdmMsgMeasure hL
    have hprob_P : IsProbabilityMeasure (wdmCodeSampleMeasure (n := n) L σ) :=
      isProbabilityMeasure_wdmCodeSampleMeasure (n := n) hL σ
    let α : Fin (K' + 1) → Type := fun v ↦ Fin (L v)
    let MAll := ∀ v : Fin (K' + 1), α v
    let A := α k
    let BRest := ∀ j : Fin K', α (k.succAbove j)
    let Y := Fin n → ℂ
    let eSplit : MAll ≃ᵐ A × BRest := MeasurableEquiv.piFinSuccAbove α k
    let μSample := wdmCodeSampleMeasure (n := n) L σ
    let Z : (MAll × (Fin (K' + 1) → Y)) → Y × BRest :=
      fun ω ↦ (wdmCodeUserOutput M c code k ω, Fin.removeNth k ω.1)
    have hmeas_rem : Measurable (Fin.removeNth (α := α) k) :=
      measurable_snd.comp eSplit.measurable
    have hmeas_mk : Measurable (fun ω : MAll × (Fin (K' + 1) → Y) ↦ ω.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have hmeas_yk : Measurable (wdmCodeUserOutput M c code k) :=
      measurable_wdmCodeUserOutput M c code k
    have hmeas_Z : Measurable Z := hmeas_yk.prodMk (hmeas_rem.comp measurable_fst)
    have hdpi :
        InformationTheory.mutualInfoRV (fun ω ↦ ω.1 k) (wdmCodeUserOutput M c code k) μSample ≤
          InformationTheory.mutualInfoRV (fun ω ↦ ω.1 k) Z μSample :=
      InformationTheory.mutualInfoRV_comp_le (f := id) (g := Prod.fst)
        hmeas_mk.aemeasurable hmeas_Z.aemeasurable measurable_id measurable_fst
    let s := Real.sqrt ((σ k) ^ 2 + P k * (1 + B ^ 2) / 2)
    have hs_sq_pos : 0 < (σ k) ^ 2 + P k * (1 + B ^ 2) / 2 := by
      have : 0 ≤ P k * (1 + B ^ 2) / 2 := div_nonneg (mul_nonneg hPk (by positivity)) zero_le_two
      have : 0 < (σ k) ^ 2 := sq_pos_of_pos hσk
      linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_sq_pos
    have hs_sq : s ^ 2 = (σ k) ^ 2 + P k * (1 + B ^ 2) / 2 := Real.sq_sqrt hs_sq_pos.le
    have hs_diff : 2 * s ^ 2 - 2 * (σ k) ^ 2 = P k * (1 + B ^ 2) := by linarith
    have hs_ratio : s ^ 2 / (σ k) ^ 2 = 1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2) := by
      have hσ_ne : (σ k) ^ 2 ≠ 0 := (sq_pos_of_pos hσk).ne'
      rw [hs_sq]; field_simp [hσ_ne]
    let QY : Measure Y :=
      Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * s ^ 2)
    let uA : Measure A := uniformFinMeasure (L k)
    let uB : Measure BRest := Measure.pi fun j : Fin K' ↦ uniformFinMeasure (L (k.succAbove j))
    let ρ : Measure (A × (Y × BRest)) := μSample.map (fun ω ↦ (ω.1 k, Z ω))
    have hρ_fst : ρ.fst = uA := by
      rw [Measure.fst, Measure.map_map measurable_fst (hmeas_mk.prodMk hmeas_Z)]
      have hfst_comp : (Prod.fst ∘ fun ω : MAll × (Fin (K' + 1) → Y) ↦ (ω.1 k, Z ω)) =
          Function.eval k ∘ Prod.fst := rfl
      rw [hfst_comp, ← Measure.map_map (measurable_pi_apply k) measurable_fst]
      change (μSample.map Prod.fst).map (Function.eval k) = uA
      dsimp only [μSample]
      rw [wdmCodeSampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul, wdmMsgMeasure_def,
        (measurePreserving_eval (fun v : Fin (K' + 1) ↦ uniformFinMeasure (L v)) k).map_eq]
    have hgolden : InformationTheory.mutualInfoRV (fun ω ↦ ω.1 k) Z μSample ≤
        InformationTheory.klDiv ρ (uA.prod (QY.prod uB)) := by
      rw [InformationTheory.mutualInfoRV_def, ← hρ_fst]
      exact InformationTheory.mutualInfo_le_klDiv_fst_prod ρ (QY.prod uB)
    let e₁ : A × (Y × BRest) ≃ᵐ A × (BRest × Y) :=
      (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
    let e₂ : A × (BRest × Y) ≃ᵐ (A × BRest) × Y := MeasurableEquiv.prodAssoc.symm
    let e₃ : (A × BRest) × Y ≃ᵐ MAll × Y := eSplit.symm.prodCongr (MeasurableEquiv.refl Y)
    let ψ : A × (Y × BRest) ≃ᵐ MAll × Y := (e₁.trans e₂).trans e₃
    have hψ_ref : (uA.prod (QY.prod uB)).map ψ = (wdmMsgMeasure L).prod QY := by
      have hcoe : (ψ : A × (Y × BRest) → MAll × Y) = e₃ ∘ e₂ ∘ e₁ := rfl
      rw [hcoe, ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
        ← Measure.map_map e₂.measurable e₁.measurable]
      have h1 : (uA.prod (QY.prod uB)).map e₁ = uA.prod (uB.prod QY) := by
        change (uA.prod (QY.prod uB)).map (Prod.map id Prod.swap) = _
        rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
          Measure.prod_swap]
      have h2 : (uA.prod (uB.prod QY)).map e₂ = (uA.prod uB).prod QY := by
        refine Measure.ext_prod₃' fun {s₁ s₂ s₃} hs₁ hs₂ hs₃ ↦ ?_
        have hpre : e₂ ⁻¹' ((s₁ ×ˢ s₂) ×ˢ s₃) = s₁ ×ˢ (s₂ ×ˢ s₃) := by
          ext x; simp [e₂, MeasurableEquiv.prodAssoc]
        rw [Measure.map_apply e₂.measurable ((hs₁.prod hs₂).prod hs₃), hpre,
          Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]
      have h3 : ((uA.prod uB).prod QY).map e₃ = (wdmMsgMeasure L).prod QY := by
        change ((uA.prod uB).prod QY).map (Prod.map eSplit.symm id) = _
        rw [← Measure.map_prod_map _ _ eSplit.symm.measurable measurable_id, Measure.map_id]
        congr 1
        have hsplit : (wdmMsgMeasure L).map eSplit = uA.prod uB := by
          rw [wdmMsgMeasure_def]
          exact (measurePreserving_piFinSuccAbove
            (fun v : Fin (K' + 1) ↦ uniformFinMeasure (L v)) k).map_eq
        rw [← hsplit, MeasurableEquiv.map_symm_map]
      rw [h1, h2, h3]
    let μVec : MAll → Y :=
      fun m i ↦ code.encoder k (m k) i * xpmGain M c (fun v ↦ code.encoder v (m v)) k i
    let Nk : Measure Y :=
      Measure.pi fun _ : Fin n ↦ InformationTheory.complexGaussian1D 0 (2 * (σ k) ^ 2)
    let Φ : MAll × Y → MAll × Y := fun p ↦ (p.1, fun i ↦ μVec p.1 i + p.2 i)
    have hmeas_Φ : Measurable Φ := by
      refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
      have hsig : Measurable (fun m : MAll ↦ μVec m i) := measurable_of_countable _
      exact (hsig.comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
    have hψ_ρ : ρ.map ψ = ((wdmMsgMeasure L).prod Nk).map Φ := by
      dsimp only [ρ]
      rw [Measure.map_map ψ.measurable (hmeas_mk.prodMk hmeas_Z)]
      have hcomp_eq : (ψ ∘ fun ω : MAll × (Fin (K' + 1) → Y) ↦ (ω.1 k, Z ω)) =
          Φ ∘ Prod.map id (Function.eval k) := by
        funext ω
        have hm : eSplit.symm (ω.1 k, Fin.removeNth k ω.1) = ω.1 :=
          eSplit.symm_apply_apply ω.1
        refine Prod.ext hm (funext fun i ↦ ?_)
        change wdmCodeUserOutput M c code k ω i = μVec ω.1 i + ω.2 k i
        exact wdmCodeUserOutput_apply M c code k ω i
      rw [hcomp_eq, ← Measure.map_map hmeas_Φ (measurable_id.prodMap (measurable_pi_apply k))]
      congr 1
      dsimp only [μSample]
      rw [wdmCodeSampleMeasure_def,
        ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k), Measure.map_id,
        wdmNoiseMeasure_def,
        (measurePreserving_eval
          (fun v : Fin (K' + 1) ↦ Measure.pi fun _ : Fin n ↦
            InformationTheory.complexGaussian1D 0 (2 * (σ v) ^ 2))
          k).map_eq]
    obtain ⟨hw_sum, hmsg_sum⟩ := discrete_prob_eq_sum_dirac (wdmMsgMeasure L)
    let w : MAll → ℝ≥0 := fun m ↦ ((wdmMsgMeasure L) {m}).toNNReal
    let W : MAll → Measure Y := fun m ↦
      Measure.pi fun i : Fin n ↦ InformationTheory.complexGaussian1D (μVec m i) (2 * (σ k) ^ 2)
    have hΦ_dirac : ∀ m : MAll,
        (((Measure.dirac m).prod Nk).map Φ) = (Measure.dirac m).prod (W m) := fun m ↦ by
      have hgm : Measurable (fun ηk : Y ↦ fun i : Fin n ↦ μVec m i + ηk i) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_const_add _).comp (measurable_pi_apply i)
      dsimp only [Φ]
      rw [map_graph_dirac_prod (g := fun m' ηk i ↦ μVec m' i + ηk i) m Nk hmeas_Φ hgm,
        map_userShift_complexGaussianPi]
    have hkl_m : ∀ m : MAll,
        InformationTheory.klDiv ((Measure.dirac m).prod (W m)) ((Measure.dirac m).prod QY) ≤
          ENNReal.ofReal
            ((n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))) := fun m ↦ by
      rw [Measure.klDiv_prod_right, measure_univ, one_mul, ← hs_ratio]
      refine klDiv_pi_complexGaussian1D_le hσk hs_pos fun i ↦ ?_
      dsimp only [μVec]
      rw [norm_mul, mul_pow, norm_sq_xpmGain]
      have hpeak := code.peak_le k (m k) i
      have hphase := hB m i
      have hprod : ‖code.encoder k (m k) i‖ ^ 2 *
          (1 + (xpmPhase M c (fun v ↦ code.encoder v (m v)) k i) ^ 2) ≤ P k * (1 + B ^ 2) :=
        mul_le_mul hpeak (by linarith) (by positivity) hPk
      linarith
    have hsum_one : (∑ m : MAll, (w m : ℝ≥0∞)) = 1 := by
      rw [coe_finset_sum_nnreal]
      exact ENNReal.coe_eq_one.mpr hw_sum
    have hkl_bound : InformationTheory.klDiv (ρ.map ψ) ((uA.prod (QY.prod uB)).map ψ) ≤
        ENNReal.ofReal ((n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))) := by
      rw [hψ_ρ, hψ_ref, hmsg_sum, finset_sum_smul_prod, map_finset_sum_smul _ _ _ hmeas_Φ,
        finset_sum_smul_prod]
      simp_rw [hΦ_dirac]
      refine (InformationTheory.klDiv_finset_sum_le hw_sum).trans ?_
      refine (Finset.sum_le_sum fun m _ ↦ mul_le_mul_right (hkl_m m) (w m : ℝ≥0∞)).trans_eq ?_
      change (∑ m : MAll, (w m : ℝ≥0∞) *
        ENNReal.ofReal ((n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)))) = _
      rw [← Finset.sum_mul, hsum_one, one_mul]
    rw [klDiv_map_measurableEquiv] at hkl_bound
    exact hdpi.trans (hgolden.trans hkl_bound)

/-- **Non-asymptotic genie-aided Fano converse inequality**: if `(xpmPhase ... k i) ^ 2 ≤ B ^ 2`
for all multi-user codewords and symbol indices `i : Fin n`, then user `k`'s message cardinality
`L k` and individual error probability `userAvgError σ M c code k` satisfy
`(1 - userAvgError σ M c code k) * log₂ (L k) ≤ n * log₂ (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))
+ 1`. -/
theorem one_sub_userAvgError_mul_logb_le_of_sq_xpmPhase_le {K n : ℕ} {P σ : Fin K → ℝ}
    {L : Fin K → ℕ} {M : ℕ} {c : Fin K → Fin K → ℤ → ℝ}
    (code : WDMBlockCode K n P L) (hL : ∀ v : Fin K, 1 ≤ L v)
    {k : Fin K} (hPk : 0 ≤ P k) (hσk : 0 < σ k) {B : ℝ}
    (hB : ∀ (m : ∀ v : Fin K, Fin (L v)) (i : Fin n),
      (xpmPhase M c (fun v ↦ code.encoder v (m v)) k i) ^ 2 ≤ B ^ 2) :
    (1 - userAvgError σ M c code k) * Real.logb 2 (L k) ≤
      (n : ℝ) * Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) + 1 := by
  have hsnr_nn : 0 ≤ P k / (2 * (σ k) ^ 2) * (1 + B ^ 2) :=
    mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
  rcases eq_or_lt_of_le (hL k) with hLk1 | hLk2
  · rw [← hLk1, Nat.cast_one, Real.logb_one, mul_zero]
    have hlogb_nn : 0 ≤ Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) :=
      Real.logb_nonneg one_lt_two (by linarith)
    linarith [mul_nonneg (Nat.cast_nonneg n) hlogb_nn]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : ∀ v : Fin K, IsProbabilityMeasure (uniformFinMeasure (L v)) :=
      fun v ↦ isProbabilityMeasure_uniformFinMeasure (hL v)
    have : IsProbabilityMeasure (uniformFinMeasure (L k)) :=
      isProbabilityMeasure_uniformFinMeasure (hL k)
    let μSample := wdmCodeSampleMeasure (n := n) L σ
    have := isProbabilityMeasure_wdmCodeSampleMeasure (n := n) hL σ
    let U : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ) → Fin (L k) := fun ω ↦ ω.1 k
    let Yk := wdmCodeUserOutput M c code k
    let UHat : (∀ v : Fin K, Fin (L v)) × (Fin K → Fin n → ℂ) → Fin (L k) :=
      code.decoder k ∘ Yk
    have hU : Measurable U := (measurable_pi_apply k).comp measurable_fst
    have hYk : Measurable Yk := measurable_wdmCodeUserOutput M c code k
    have hUHat : Measurable UHat := (code.measurable_decoder k).comp hYk
    have hdpi : InformationTheory.mutualInfoRV U UHat μSample ≤
        InformationTheory.mutualInfoRV U Yk μSample :=
      InformationTheory.mutualInfoRV_comp_le (f := id) (g := code.decoder k)
        hU.aemeasurable hYk.aemeasurable measurable_id (code.measurable_decoder k)
    have hmi_enn := hdpi.trans (mutualInfoRV_wdmCodeUserOutput_le_of_sq_xpmPhase_le
      code hL hPk hσk hB)
    have hrhs_nn : 0 ≤ (n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith))
    have hmi_real : (InformationTheory.mutualInfoRV U UHat μSample).toReal ≤
        (n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi_enn).trans_eq (ENNReal.toReal_ofReal hrhs_nn)
    have hmap_U : μSample.map U = uniformFinMeasure (L k) := by
      have := isProbabilityMeasure_wdmMsgMeasure hL
      have hU_eq : U = Function.eval k ∘ Prod.fst := rfl
      dsimp only [μSample]
      rw [hU_eq, ← Measure.map_map (measurable_pi_apply k) measurable_fst,
        wdmCodeSampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul, wdmMsgMeasure_def,
        (measurePreserving_eval (fun v : Fin K ↦ uniformFinMeasure (L v)) k).map_eq]
    have hent_U : InformationTheory.shannonEntropyRVReal U μSample = Real.log (L k) := by
      rw [InformationTheory.shannonEntropyRVReal_def, hmap_U,
        (InformationTheory.shannonEntropyReal_eq_log_card_iff (uniformFinMeasure (L k))).mpr
          fun m ↦ by rw [Fintype.card_fin]; exact uniformFinMeasure_singleton (hL k) m,
        Fintype.card_fin]
    have hcond_eq := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (P := μSample) hU.aemeasurable hUHat.aemeasurable
    rw [hent_U] at hcond_eq
    have hfano := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error (P := μSample)
      (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin (L k)))
      hU.aemeasurable hUHat.aemeasurable measurable_id
    have herr_eq : μSample.real {ω | id (UHat ω) ≠ U ω} = userAvgError σ M c code k := by
      rw [userAvgError_def]; rfl
    rw [Fintype.card_fin, herr_eq] at hfano
    have hLk_ge2 : (2 : ℝ) ≤ L k := by exact_mod_cast hLk2
    have hlog_mono : Real.log ((L k : ℝ) - 1) ≤ Real.log (L k) :=
      Real.log_le_log (by linarith) (by linarith)
    have hmul_log : userAvgError σ M c code k * Real.log ((L k : ℝ) - 1) ≤
        userAvgError σ M c code k * Real.log (L k) :=
      mul_le_mul_of_nonneg_left hlog_mono (userAvgError_nonneg σ M c code k)
    have hmain : (1 - userAvgError σ M c code k) * Real.log (L k) ≤
        (n : ℝ) * Real.log (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) + Real.log 2 := by
      linarith
    rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hlog2, add_mul,
      div_mul_cancel₀ _ hlog2.ne', one_mul]
    exact hmain

end GenieFanoConverse

/-! ### Asymptotic converse, compactness of `capacityRegion`, and `singleUserCapacity` bounds -/

section AsymptoticConverseAndCompactness

/-- Absolute-value XPM coupling sum bounding user `k`'s phase rotation for arbitrary coupling
signs under peak power budgets `P`. -/
def absXPMPhaseSum {K : ℕ} (P : Fin K → ℝ) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  ∑ w ∈ Finset.univ.erase k, P w * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |c k w m|

/-- Definitional unfolding of `absXPMPhaseSum`. -/
theorem absXPMPhaseSum_def {K : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    absXPMPhaseSum P M c k =
      ∑ w ∈ Finset.univ.erase k, P w * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |c k w m| := by
  rfl

/-- For nonnegative peak power budgets `0 ≤ P w`, `absXPMPhaseSum P M c k` is nonnegative. -/
theorem absXPMPhaseSum_nonneg {K : ℕ} {P : Fin K → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : 0 ≤ absXPMPhaseSum P M c k := by
  rw [absXPMPhaseSum_def]
  exact Finset.sum_nonneg fun w _ ↦
    mul_nonneg (hP w) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Universal genie-aided capacity upper bound for user `k` valid for arbitrary XPM coupling
signs without uniform-sign assumptions. -/
def wdmAbsCapacityUpperBound {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + (absXPMPhaseSum P M c k) ^ 2))

/-- Definitional unfolding of `wdmAbsCapacityUpperBound`. -/
theorem wdmAbsCapacityUpperBound_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    wdmAbsCapacityUpperBound P σ M c k =
      Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + (absXPMPhaseSum P M c k) ^ 2)) := by
  rfl

/-- For `0 ≤ P k`, `wdmAbsCapacityUpperBound P σ M c k` is nonnegative. -/
theorem wdmAbsCapacityUpperBound_nonneg {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) :
    0 ≤ wdmAbsCapacityUpperBound P σ M c k := by
  rw [wdmAbsCapacityUpperBound_def]
  refine Real.logb_nonneg one_lt_two ?_
  have : 0 ≤ P k / (2 * (σ k) ^ 2) * (1 + (absXPMPhaseSum P M c k) ^ 2) :=
    mul_nonneg (div_nonneg hPk (by positivity)) (by positivity)
  linarith

/-- For arbitrary real XPM couplings `c`, peak power bounds `IsPeakPowerBounded P x` and
`0 ≤ P w` imply `(xpmPhase M c x k i) ^ 2 ≤ (absXPMPhaseSum P M c k) ^ 2`. -/
theorem sq_xpmPhase_le_sq_absXPMPhaseSum {K n : ℕ} {P : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {x : Fin K → Fin n → ℂ}
    (hx : IsPeakPowerBounded P x) (hP : ∀ w : Fin K, 0 ≤ P w) (k : Fin K) (i : Fin n) :
    (xpmPhase M c x k i) ^ 2 ≤ (absXPMPhaseSum P M c k) ^ 2 := by
  have habs_le : |xpmPhase M c x k i| ≤ absXPMPhaseSum P M c k := by
    rw [xpmPhase_def, Finset.sum_comm, absXPMPhaseSum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖zeroPadWord (x w) ((i : ℤ) - m)‖), mul_comm (P w)]
    exact mul_le_mul_of_nonneg_left
      (norm_sq_zeroPadWord_le (hP w) (isPeakPowerBounded_iff.mp hx w) ((i : ℤ) - m))
      (abs_nonneg _)
  have h0 : 0 ≤ |xpmPhase M c x k i| := abs_nonneg _
  rw [← sq_abs (xpmPhase M c x k i)]
  nlinarith

/-- **General asymptotic genie-aided converse**: for any achievable rate tuple `R`, if `0 ≤ P k`,
`0 < σ k`, and `(xpmPhase M c x k i) ^ 2 ≤ B ^ 2` holds for all peak-power-bounded inputs `x`,
then `R k ≤ log₂ (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))`. -/
theorem le_general_converse_of_isAchievableWDMRateTuple {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : IsAchievableWDMRateTuple P σ M c R) {k : Fin K} (hPk : 0 ≤ P k) (hσk : 0 < σ k)
    {B : ℝ}
    (hB : ∀ ⦃n : ℕ⦄ (x : Fin K → Fin n → ℂ),
      IsPeakPowerBounded P x → ∀ i : Fin n, (xpmPhase M c x k i) ^ 2 ≤ B ^ 2) :
    R k ≤ Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2)) := by
  rw [isAchievableWDMRateTuple_def] at hR
  obtain ⟨_, L, code, hrate, herr⟩ := hR
  let U := Real.logb 2 (1 + P k / (2 * (σ k) ^ 2) * (1 + B ^ 2))
  let pe : ℕ → ℝ := fun n ↦ if hn : 1 ≤ n then userAvgError σ M c (code n hn) k else 0
  have hpe_tendsto : Filter.Tendsto pe Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ herr
    · dsimp only [pe]; split_ifs with hn
      · exact userAvgError_nonneg σ M c (code n hn) k
      · exact le_rfl
    · filter_upwards [hrate, eventually_ge_atTop 1] with n hLn hn1
      dsimp only [pe]
      rw [dite_eq_left_of_eq_true (eq_true hn1), dite_eq_left_of_eq_true (eq_true hn1)]
      exact userAvgError_le_jointAvgError (fun v ↦ (hLn v).1) σ M c (code n hn1) k
  have hev : ∀ᶠ n in Filter.atTop, (1 - pe n) * R k ≤ U + 1 / (n : ℝ) := by
    filter_upwards [hrate, eventually_ge_atTop 1] with n hLn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hL_all : ∀ v : Fin K, 1 ≤ L n v := fun v ↦ (hLn v).1
    have hpe_eq : pe n = userAvgError σ M c (code n hn1) k :=
      dite_eq_left_of_eq_true (eq_true hn1)
    have hpe_le : pe n ≤ 1 := by
      rw [hpe_eq]; exact userAvgError_le_one hL_all σ M c (code n hn1) k
    have hfano : (1 - pe n) * Real.logb 2 (L n k) ≤ (n : ℝ) * U + 1 := by
      rw [hpe_eq]
      exact one_sub_userAvgError_mul_logb_le_of_sq_xpmPhase_le (code n hn1) hL_all hPk hσk
        fun m i ↦ hB _ ((code n hn1).isPeakPowerBounded m) i
    calc (1 - pe n) * R k
        ≤ (1 - pe n) * (Real.logb 2 (L n k) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hLn k).2 (sub_nonneg.mpr hpe_le)
      _ = ((1 - pe n) * Real.logb 2 (L n k)) / (n : ℝ) := (mul_div_assoc _ _ _).symm
      _ ≤ ((n : ℝ) * U + 1) / (n : ℝ) := div_le_div_of_nonneg_right hfano hn_pos.le
      _ = U + 1 / (n : ℝ) := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
  have hlhs : Filter.Tendsto (fun n : ℕ ↦ (1 - pe n) * R k) Filter.atTop (nhds (R k)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpe_tendsto).mul_const (R k)
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ U + 1 / (n : ℝ)) Filter.atTop (nhds U) := by
    simpa [one_div] using (tendsto_const_nhds (x := U)).add tendsto_one_div_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- For arbitrary XPM coupling signs, every achievable rate tuple satisfies
`R k ≤ wdmAbsCapacityUpperBound P σ M c k`. -/
theorem achievableRate_le_wdmAbsCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : IsAchievableWDMRateTuple P σ M c R) (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k) :
    R k ≤ wdmAbsCapacityUpperBound P σ M c k := by
  rw [wdmAbsCapacityUpperBound_def]
  exact le_general_converse_of_isAchievableWDMRateTuple hR (hP k) hσk
    fun _ _ hx i ↦ sq_xpmPhase_le_sq_absXPMPhaseSum hx hP k i

/-- For arbitrary XPM coupling signs and `0 < σ k`, every rate tuple in `capacityRegion P σ M c`
satisfies `R k ≤ wdmAbsCapacityUpperBound P σ M c k`. -/
theorem mem_capacityRegion_le_wdmAbsCapacityUpperBound_of_pos_sigma {K : ℕ}
    {P σ : Fin K → ℝ} {M : ℕ} {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : R ∈ capacityRegion P σ M c) (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k) :
    R k ≤ wdmAbsCapacityUpperBound P σ M c k := by
  rw [capacityRegion_def] at hR
  exact closure_minimal
    (fun _ h ↦ achievableRate_le_wdmAbsCapacityUpperBound h hP hσk)
    (isClosed_le (continuous_apply k) continuous_const) hR

/-- Every rate tuple in `capacityRegion P σ M c` is coordinatewise bounded above by
`wdmAbsCapacityUpperBound P σ M c`. -/
theorem mem_capacityRegion_le_wdmAbsCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v)
    (hR : R ∈ capacityRegion P σ M c) (v : Fin K) :
    R v ≤ wdmAbsCapacityUpperBound P σ M c v :=
  mem_capacityRegion_le_wdmAbsCapacityUpperBound_of_pos_sigma hR hP (hσ v)

/-- The `k`-th coordinate projection of `capacityRegion P σ M c` is bounded above whenever
`∀ w, 0 ≤ P w` and `0 < σ k`. -/
theorem bddAbove_image_capacityRegion_of_pos_sigma {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k) :
    BddAbove ((fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c) := by
  refine ⟨wdmAbsCapacityUpperBound P σ M c k, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact mem_capacityRegion_le_wdmAbsCapacityUpperBound_of_pos_sigma hR hP hσk

/-- For arbitrary XPM coupling signs, user `k`'s single-user capacity satisfies
`singleUserCapacity P σ M c k ≤ wdmAbsCapacityUpperBound P σ M c k`. -/
theorem singleUserCapacity_le_wdmAbsCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k) :
    singleUserCapacity P σ M c k ≤ wdmAbsCapacityUpperBound P σ M c k := by
  rw [singleUserCapacity_def]
  refine csSup_le ⟨0, 0, zero_mem_capacityRegion hP σ M c, rfl⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  exact mem_capacityRegion_le_wdmAbsCapacityUpperBound_of_pos_sigma hR hP hσk

/-- Under nonnegative peak powers and positive noise standard deviations, user `k`'s projection of
`capacityRegion` is bounded above. -/
theorem bddAbove_image_capacityRegion {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v)
    (k : Fin K) :
    BddAbove ((fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c) :=
  bddAbove_image_capacityRegion_of_pos_sigma hP (hσ k)

/-- **Compactness of the WDM operational capacity region**: for nonnegative peak powers `0 ≤ P w`
and positive noise parameters `0 < σ v`, `capacityRegion P σ M c` is compact in `Fin K → ℝ`. -/
theorem isCompact_capacityRegion {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v) :
    IsCompact (capacityRegion P σ M c) := by
  have hbox : IsCompact (Set.Icc (0 : Fin K → ℝ) (wdmAbsCapacityUpperBound P σ M c)) := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_capacityRegion P σ M c) fun R hR ↦ ?_
  exact ⟨fun v ↦ nonneg_of_mem_capacityRegion hR v,
    fun v ↦ mem_capacityRegion_le_wdmAbsCapacityUpperBound hP hσ hR v⟩

/-- **Maximum attainment of single-user capacity**: `singleUserCapacity P σ M c k` is the greatest
element of the `k`-th coordinate image of `capacityRegion P σ M c`. -/
theorem isGreatest_singleUserCapacity {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v)
    (k : Fin K) :
    IsGreatest ((fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c)
      (singleUserCapacity P σ M c k) := by
  let S := (fun R : Fin K → ℝ ↦ R k) '' capacityRegion P σ M c
  have hS_compact : IsCompact S := (isCompact_capacityRegion hP hσ).image (continuous_apply k)
  have hS_ne : S.Nonempty := ⟨0, 0, zero_mem_capacityRegion hP σ M c, rfl⟩
  rw [singleUserCapacity_def]
  exact ⟨hS_compact.sSup_mem hS_ne, fun _ hx ↦ le_csSup hS_compact.bddAbove hx⟩

/-- There exists a rate tuple in `capacityRegion P σ M c` attaining `singleUserCapacity P σ M c k`
in coordinate `k`. -/
theorem exists_mem_capacityRegion_eq_singleUserCapacity {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) (hσ : ∀ v : Fin K, 0 < σ v)
    (k : Fin K) :
    ∃ R ∈ capacityRegion P σ M c, R k = singleUserCapacity P σ M c k :=
  (isGreatest_singleUserCapacity hP hσ k).1

/-- Single-user capacity `singleUserCapacity P σ M c k` is nonnegative whenever `∀ w, 0 ≤ P w` and
`0 < σ k`. -/
theorem singleUserCapacity_nonneg {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k) :
    0 ≤ singleUserCapacity P σ M c k := by
  rw [singleUserCapacity_def]
  exact le_csSup (bddAbove_image_capacityRegion_of_pos_sigma hP hσk)
    ⟨0, zero_mem_capacityRegion hP σ M c, rfl⟩

/-- **Genie-aided converse for achievable WDM rate tuples**: under uniformly signed XPM couplings
for user `k`, every achievable rate tuple satisfies `R k ≤ wdmCapacityUpperBound P σ M c k`. -/
theorem achievableRate_le_wdmCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : IsAchievableWDMRateTuple P σ M c R) (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    R k ≤ wdmCapacityUpperBound P σ M c k := by
  rw [wdmCapacityUpperBound_def]
  exact le_general_converse_of_isAchievableWDMRateTuple hR (hP k) hσk
    fun _ _ hx i ↦ sq_xpmPhase_le_sq_maxXPMPhaseSum hx hP k hc i

/-- Under uniformly signed XPM couplings for user `k`, every rate tuple in `capacityRegion P σ M c`
satisfies `R k ≤ wdmCapacityUpperBound P σ M c k`. -/
theorem mem_capacityRegion_le_wdmCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} {R : Fin K → ℝ}
    (hR : R ∈ capacityRegion P σ M c) (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    R k ≤ wdmCapacityUpperBound P σ M c k := by
  rw [capacityRegion_def] at hR
  exact closure_minimal
    (fun _ h ↦ achievableRate_le_wdmCapacityUpperBound h hP hσk hc)
    (isClosed_le (continuous_apply k) continuous_const) hR

/-- **Genie-aided single-user capacity upper bound**: under nonnegative peak powers `0 ≤ P w`,
positive noise standard deviation `0 < σ k`, and uniformly signed XPM couplings `c k w m` on
`[-M, M]`, user `k`'s single-user capacity satisfies
`singleUserCapacity P σ M c k ≤ wdmCapacityUpperBound P σ M c k`. -/
theorem singleUserCapacity_le_wdmCapacityUpperBound {K : ℕ} {P σ : Fin K → ℝ} {M : ℕ}
    {c : Fin K → Fin K → ℤ → ℝ} (hP : ∀ w : Fin K, 0 ≤ P w)
    {k : Fin K} (hσk : 0 < σ k)
    (hc : (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), 0 ≤ c k w m) ∨
      (∀ w ≠ k, ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≤ 0)) :
    singleUserCapacity P σ M c k ≤ wdmCapacityUpperBound P σ M c k := by
  rw [singleUserCapacity_def]
  refine csSup_le ⟨0, 0, zero_mem_capacityRegion hP σ M c, rfl⟩ ?_
  rintro _ ⟨R, hR, rfl⟩
  exact mem_capacityRegion_le_wdmCapacityUpperBound hR hP hσk hc

/-- For physical fiber-derived XPM couplings `xpmCouplingFromFiber γ L α T g`, user `k`'s
single-user capacity satisfies `singleUserCapacity ≤ wdmCapacityUpperBound` for any nonlinearity
`γ`, span length `L`, attenuation `α`, symbol period `T`, and dispersed pulse waveforms `g`. -/
theorem singleUserCapacity_xpmCouplingFromFiber_le_wdmCapacityUpperBound {K : ℕ}
    {P σ : Fin K → ℝ} (M : ℕ) (γ L α T : ℝ) (g : Fin K → ℝ → ℝ → ℂ)
    (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k) :
    singleUserCapacity P σ M (xpmCouplingFromFiber γ L α T g) k ≤
      wdmCapacityUpperBound P σ M (xpmCouplingFromFiber γ L α T g) k := by
  refine singleUserCapacity_le_wdmCapacityUpperBound hP hσk ?_
  exact (xpmCouplingFromFiber_uniformSign γ L α T g).imp
    (fun hpos w _ m _ ↦ hpos k w m) (fun hneg w _ m _ ↦ hneg k w m)

end AsymptoticConverseAndCompactness

/-! ### Non-degenerate multi-user WDM converse witness -/

section Witnesses

/-- Non-degenerate `3`-user, memory-`5` WDM witness demonstrating joint satisfiability of the
converse hypotheses, compactness of `capacityRegion`, maximum attainment of `singleUserCapacity`,
strict positivity of `wdmCapacityUpperBound`, and operational inadmissibility of rates strictly
exceeding `wdmCapacityUpperBound`. -/
theorem exists_threeUser_wdm_converse_witness :
    ∃ (P σ : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → ℤ → ℝ),
      (∀ w : Fin 3, 0 < P w) ∧ (∀ v : Fin 3, 0 < σ v) ∧
      IsCompact (capacityRegion P σ 5 c) ∧
      IsGreatest ((fun R : Fin 3 → ℝ ↦ R 0) '' capacityRegion P σ 5 c)
        (singleUserCapacity P σ 5 c 0) ∧
      0 < wdmCapacityUpperBound P σ 5 c 0 ∧
      singleUserCapacity P σ 5 c 0 ≤ wdmCapacityUpperBound P σ 5 c 0 ∧
      ¬ IsAchievableWDMRateTuple P σ 5 c (fun _ ↦ wdmCapacityUpperBound P σ 5 c 0 + 1) := by
  let P : Fin 3 → ℝ := fun _ ↦ 2
  let σ : Fin 3 → ℝ := fun _ ↦ 1
  let c : Fin 3 → Fin 3 → ℤ → ℝ := fun _ _ _ ↦ 1 / 10
  have hP_pos : ∀ w : Fin 3, 0 < P w := fun _ ↦ by norm_num [P]
  have hP_nn : ∀ w : Fin 3, 0 ≤ P w := fun w ↦ (hP_pos w).le
  have hσ_pos : ∀ v : Fin 3, 0 < σ v := fun _ ↦ by norm_num [σ]
  have hc : (∀ w ≠ (0 : Fin 3), ∀ m ∈ Finset.Icc (-(5 : ℤ)) (5 : ℤ), 0 ≤ c 0 w m) ∨
      (∀ w ≠ (0 : Fin 3), ∀ m ∈ Finset.Icc (-(5 : ℤ)) (5 : ℤ), c 0 w m ≤ 0) :=
    Or.inl fun _ _ _ _ ↦ by norm_num [c]
  refine ⟨P, σ, c, hP_pos, hσ_pos, isCompact_capacityRegion hP_nn hσ_pos,
    isGreatest_singleUserCapacity hP_nn hσ_pos 0, ?_,
    singleUserCapacity_le_wdmCapacityUpperBound hP_nn (hσ_pos 0) hc, fun hach ↦ ?_⟩
  · rw [wdmCapacityUpperBound_def]
    refine Real.logb_pos one_lt_two ?_
    have : 0 < P 0 / (2 * (σ 0) ^ 2) * (1 + (maxXPMPhaseSum P 5 c 0) ^ 2) :=
      mul_pos (by norm_num [P, σ]) (by positivity)
    linarith
  · have hle := achievableRate_le_wdmCapacityUpperBound hach hP_nn (hσ_pos 0) hc
    linarith

end Witnesses

end Papers.arxiv_2205_12193

end
