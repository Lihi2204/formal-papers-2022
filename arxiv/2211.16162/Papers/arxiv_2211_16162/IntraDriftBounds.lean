module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.DiscrepancyNoise
public import Papers.arxiv_2211_16162.PrefixNoiseBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Intra-Cluster Drift Regularity, Squared-Norm, and Gradient Alignment Bounds

Defines `roundIntraDrift` and `roundIntraGradNormSq`, proves deterministic convexity/Cauchy-Schwarz
norm bounds, $L^2$ regularity and chronological adaptivity, and proves the repaired intra-cluster
gradient-alignment inequality (`intra_drift_inner_bound`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».roundIntraDrift`, `roundIntraDrift_def`, `roundIntraDrift_apply`:
  round-`r` weighted intra-cluster true-gradient drift vector.
* `Papers.«arxiv-2211.16162».roundIntraGradNormSq`, `roundIntraGradNormSq_def`,
  `roundIntraGradNormSq_apply`: weighted sum of squared intra-cluster gradients.
* `Papers.«arxiv-2211.16162».norm_roundIntraDrift_sq_le`,
  `Papers.«arxiv-2211.16162».regularity_roundIntraDrift`,
  `Papers.«arxiv-2211.16162».intra_drift_inner_bound`: squared-drift, regularity, and alignment
  bounds for intra-cluster iterations.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
  `\label{curlexp}`-`\label{1RHS1}`). See `README.md#formalization-notes` for notes on
  discrepancy, cumulative drift, and prefix-noise cross-terms.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

section IntraDriftDefs
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Round-`r` weighted intra-cluster true-gradient drift vector. -/
noncomputable def roundIntraDrift (r : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
    ∑ x ∈ C, ((AInter r x ω).card : ℝ) •
      ∑ i ∈ Finset.range τ,
        intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x ω

theorem roundIntraDrift_def :
    roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ((AInter r x ω).card : ℝ) •
          ∑ i ∈ Finset.range τ,
            intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
              εuInter εdInter wInit r i x ω := by rfl

@[simp]
theorem roundIntraDrift_apply (r : ℕ) (ω : Ω) :
    roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r ω =
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ((AInter r x ω).card : ℝ) •
          ∑ i ∈ Finset.range τ,
            intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
              εuInter εdInter wInit r i x ω := by rfl

/-- Weighted average of squared gradient norms across all `τ` intra-cluster steps. -/
noncomputable def roundIntraGradNormSq (r : ℕ) (ω : Ω) : ℝ :=
  (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
    ∑ x ∈ C, ((AInter r x ω).card : ℝ) *
      ∑ i ∈ Finset.range τ, ((AIntra r i x ω).card : ℝ)⁻¹ *
        ∑ y' ∈ AIntra r i x ω,
          ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r i x y' ω)‖ ^ 2

theorem roundIntraGradNormSq_def :
    roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
        ∑ x ∈ C, ((AInter r x ω).card : ℝ) *
          ∑ i ∈ Finset.range τ, ((AIntra r i x ω).card : ℝ)⁻¹ *
            ∑ y' ∈ AIntra r i x ω,
              ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r i x y' ω)‖ ^ 2 := by rfl

@[simp]
theorem roundIntraGradNormSq_apply (r : ℕ) (ω : Ω) :
    roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r ω =
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
        ∑ x ∈ C, ((AInter r x ω).card : ℝ) *
          ∑ i ∈ Finset.range τ, ((AIntra r i x ω).card : ℝ)⁻¹ *
            ∑ y' ∈ AIntra r i x ω,
              ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r i x y' ω)‖ ^ 2 := by rfl

theorem roundIntraGradNormSq_nonneg (r : ℕ) (ω : Ω) :
    0 ≤ roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r ω := by
  rw [roundIntraGradNormSq_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Pointwise deterministic quadratic bound `‖roundIntraDrift‖² ≤ τ * roundIntraGradNormSq`. -/
theorem norm_roundIntraDrift_sq_le (hC : C.Nonempty) (r : ℕ) (ω : Ω)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, (AInter r x ω).Nonempty) :
    ‖roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r ω‖ ^ 2 ≤
      (τ : ℝ) * roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r ω := by
  let Ntot : ℝ := (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)
  have hNpos : 0 < Ntot := Nat.cast_pos.mpr (totalActiveDevices_pos_of_nonempty hC hAInterNE)
  let p : Cluster → ℝ := fun x ↦ Ntot⁻¹ * ((AInter r x ω).card : ℝ)
  have hp0 : ∀ x ∈ C, 0 ≤ p x := fun x _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hpSum : ∑ x ∈ C, p x = 1 := by
    simp_rw [p, ← Finset.mul_sum]
    have htot : ∑ x ∈ C, ((AInter r x ω).card : ℝ) = Ntot := by
      simp [Ntot, totalActiveDevices_apply]
    rw [htot, inv_mul_cancel₀ hNpos.ne']
  rw [roundIntraDrift_apply, Finset.smul_sum]
  have hConv := norm_convex_sum_sq_le C hp0 hpSum fun x ↦ ∑ i ∈ Finset.range τ,
    intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r i x ω
  simp_rw [p, mul_smul] at hConv
  refine hConv.trans ?_
  rw [roundIntraGradNormSq_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [← mul_assoc Ntot⁻¹, mul_left_comm (τ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr hNpos.le) (Nat.cast_nonneg _))
  refine (norm_finset_sum_sq_le' (Finset.range τ) _).trans ?_
  rw [Finset.card_range]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (Nat.cast_nonneg _)
  rw [intraStepGradDrift_apply, intraClusterGradAvg_apply]
  exact norm_avg_sq_le' (hAIntraNE i (Finset.mem_range.mp hi) x hx) _

end IntraDriftDefs

section IntraDriftBounds
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)

private noncomputable def wgtIntra (r i : ℕ) (x : Cluster) (y' : Device) (ω : Ω) : ℝ :=
  (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) *
    ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω)

private theorem wgtIntra_bdd (r i : ℕ) {x : Cluster} (hx : x ∈ C) (y' : Device) (ω : Ω) :
    0 ≤ wgtIntra C AIntra AInter r i x y' ω ∧ wgtIntra C AIntra AInter r i x y' ω ≤ 1 := by
  have h1 : (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ *
      ((AInter r x ω).card : ℝ) ≤ 1 := by
    rw [totalActiveDevices_apply]
    rcases (∑ x' ∈ C, (AInter r x' ω).card).eq_zero_or_pos with h0 | hpos
    · rw [h0]; norm_num
    · have hle : ((AInter r x ω).card : ℝ) ≤
          ((∑ x' ∈ C, (AInter r x' ω).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.single_le_sum (f := fun x' ↦ (AInter r x' ω).card)
          (fun _ _ ↦ Nat.zero_le _) hx
      rw [← div_eq_inv_mul, div_le_one (Nat.cast_pos.mpr hpos)]; exact hle
  have h01 : 0 ≤ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ *
      ((AInter r x ω).card : ℝ) := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
  have h2 : 0 ≤ ((AIntra r i x ω).card : ℝ)⁻¹ ∧ ((AIntra r i x ω).card : ℝ)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_nat_le_one _⟩
  have h3 : 0 ≤ finsetInd y' (AIntra r i x ω) ∧ finsetInd y' (AIntra r i x ω) ≤ 1 :=
    ⟨finsetInd_nonneg _ _, finsetInd_le_one _ _⟩
  refine ⟨by dsimp only [wgtIntra]; exact mul_nonneg (mul_nonneg h01 h2.1) h3.1, ?_⟩
  dsimp only [wgtIntra]
  have h12 : (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) *
      ((AIntra r i x ω).card : ℝ)⁻¹ ≤ 1 :=
    (mul_le_of_le_one_left h2.1 h1).trans h2.2
  exact (mul_le_of_le_one_left h3.1 h12).trans h3.2

private theorem wgtIntra_measurable [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (r i : ℕ) (x : Cluster) (y' : Device)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) :
    Measurable (wgtIntra C AIntra AInter r i x y') := by
  have hAInter : Measurable fun ω x' ↦ AInter r x' ω := by
    rw [show (fun ω x' ↦ AInter r x' ω) = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ)
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aInter r) ω).down from
      funext fun ω ↦ by simp only [multiAirFedPrimitiveDraw_aInter]]
    exact measurable_down.comp (hMeas (.aInter r))
  have hAIntra : Measurable (AIntra r i x) := by
    rw [show AIntra r i x = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aIntra r i x) ω).down from
      funext fun ω ↦ by simp only [multiAirFedPrimitiveDraw_aIntra]]
    exact measurable_down.comp (hMeas (.aIntra r i x))
  exact ((((measurable_inv_totalActiveDevices C).comp hAInter).mul
    (measurable_card.comp ((measurable_pi_apply x).comp hAInter))).mul
      (measurable_card.inv.comp hAIntra)).mul ((measurable_finsetInd y').comp hAIntra)

private theorem adaptedBefore_wgtIntra_sqrt [Finite Device] [MeasurableSpace Ξ]
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (r i : ℕ) (x : Cluster) (y' : Device) (T : ℕ) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ T true
      (fun ω ↦ Real.sqrt (wgtIntra C AIntra AInter r i x y' ω)) := by
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  have hAInterAd := adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter τ γ r T
  have hAIntraAd : AdaptedBefore Z τ γ T true (AIntra r i x) :=
    adaptedBefore_comp measurable_down
      (adaptedBefore_active_slot Z τ γ T (isActiveSetSlot_aIntra r i x))
  have hwgtAd : AdaptedBefore Z τ γ T true (wgtIntra C AIntra AInter r i x y') :=
    adaptedBefore_comp₂ continuous_mul.measurable
      (adaptedBefore_comp₂ continuous_mul.measurable
        (adaptedBefore_comp₂ continuous_mul.measurable
          (adaptedBefore_comp (measurable_inv_totalActiveDevices C) hAInterAd)
          (adaptedBefore_comp (measurable_card.comp (measurable_pi_apply x :
            Measurable fun A : Cluster → Finset Device ↦ A x)) hAInterAd))
        (adaptedBefore_comp measurable_card.inv hAIntraAd))
      (adaptedBefore_comp (measurable_finsetInd y') hAIntraAd)
  exact adaptedBefore_comp Real.continuous_sqrt.measurable hwgtAd

private theorem sum_wgtIntra_eq_one [Fintype Device] (hC : C.Nonempty) (r i : ℕ)
    (hAIntraNE : ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty) (ω : Ω) :
    ∑ x ∈ C, ∑ y' : Device, wgtIntra C AIntra AInter r i x y' ω = 1 := by
  have hNpos : (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (totalActiveDevices_pos_of_nonempty hC (fun x hx ↦ hAInterNE x hx ω))).ne'
  have hInner : ∀ x ∈ C, ∑ y' : Device, wgtIntra C AIntra AInter r i x y' ω =
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) := by
    intro x hx
    have hpos : ((AIntra r i x ω).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (hAIntraNE x hx ω).card_pos).ne'
    simp_rw [wgtIntra, ← Finset.mul_sum, sum_univ_finsetInd_eq_card]
    field_simp
  rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum,
    show ∑ x ∈ C, ((AInter r x ω).card : ℝ) =
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) by
      simp [totalActiveDevices_apply], inv_mul_cancel₀ hNpos]

private theorem integrable_bdd_mul_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ} (hwMeas : Measurable w) (hwBdd : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1)
    (hf : Integrable f μ) (hf0 : ∀ ω, 0 ≤ f ω) : Integrable (fun ω ↦ w ω * f ω) μ :=
  Integrable.mono' hf (hwMeas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hwBdd ω).1 (hf0 ω))]
      exact mul_le_of_le_one_left (hf0 ω) (hwBdd ω).2)

private theorem sum_range_natCast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

section WithHypotheses
variable (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))
  [Finite Cluster] [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {L σ B vuo vdo vu vd : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
  (hLip : TauCeti.HasLipschitzGrad L F gradF)
  (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
  (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter) P)
  (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter s))
  (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
  (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
  (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
  (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
  (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
  (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
  (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
    ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
  (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
    ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
  (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
    ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
  (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
    ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
theorem memLp_intraStepGradDrift (r j : ℕ) (hj : j ≤ τ) (x : Cluster) :
    MemLp (intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r j x) 2 P ∧
      AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter) τ γ (r * (2 * τ + γ + 3) + 2 * j) true
        (intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r j x) := by
  let _instD := Fintype.ofFinite Device
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hA : Measurable (AIntra r j x) := by
    rw [show AIntra r j x = fun ω ↦ (Z (.aIntra r j x) ω).down from
      funext fun ω ↦ by simp only [Z, multiAirFedPrimitiveDraw_aIntra]]
    exact measurable_down.comp (hMeas (.aIntra r j x))
  have hAAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * j) true (AIntra r j x) :=
    adaptedBefore_comp measurable_down
      (adaptedBefore_active_slot Z τ γ _ (isActiveSetSlot_aIntra r j x))
  have hEq : intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r j x = fun ω ↦ ((AIntra r j x ω).card : ℝ)⁻¹ •
      ∑ y' : Device, finsetInd y' (AIntra r j x ω) •
        gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r j x y' ω) := funext fun ω ↦ by
    rw [intraStepGradDrift_apply, intraClusterGradAvg_apply, sum_mem_eq_univ_finsetInd]
  rw [hEq]
  refine ⟨memLp_bdd_smul' (measurable_card.inv.comp hA)
      (fun ω ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _)
      (memLp_finset_sum_fun' Finset.univ fun y' _ ↦
        memLp_bdd_smul' ((measurable_finsetInd y').comp hA) (fun ω ↦ abs_finsetInd_le_one y' _)
          (memLp_grad_comp hLip (hReg.2.1 j hj x y').memLp)),
    adaptedBefore_comp₂ continuous_smul.measurable (adaptedBefore_comp measurable_card.inv hAAd)
      (adaptedBefore_finset_sum Finset.univ fun y' _ ↦
        adaptedBefore_comp₂ continuous_smul.measurable
          (adaptedBefore_comp (measurable_finsetInd y') hAAd)
          (adaptedBefore_comp hLip.continuous_grad.measurable
            (hReg.2.1 j hj x y').adaptedBefore.allowTrue))⟩

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- `L²` integrability and chronological adaptivity of `roundIntraDrift` before the inter-cluster
error slots, plus integrability of `roundIntraGradNormSq`. -/
theorem regularity_roundIntraDrift (r : ℕ) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    MemLp (roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r) 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ) true (roundIntraDrift C μ τ γ gradF gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r) ∧
      Integrable (roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r) P := by
  let _instD := Fintype.ofFinite Device
  intro Z
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hAInterMeas : Measurable fun ω x ↦ AInter r x ω := by
    rw [show (fun ω x ↦ AInter r x ω) = fun ω ↦ (Z (.aInter r) ω).down from
      funext fun ω ↦ by simp only [Z, multiAirFedPrimitiveDraw_aInter]]
    exact measurable_down.comp (hMeas (.aInter r))
  have hAInterAd := adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter τ γ r (r * (2 * τ + γ + 3) + 2 * τ)
  have hTerm : ∀ x ∈ C, MemLp (fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ •
        ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x ω) 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ) true (fun ω ↦ (totalActiveDevices C
        (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ • ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r i x ω) := by
    intro x hx
    let c : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ *
      ((AInter r x ω).card : ℝ)
    have hcM : Measurable c := ((measurable_inv_totalActiveDevices C).comp hAInterMeas).mul
      (measurable_card.comp ((measurable_pi_apply x).comp hAInterMeas))
    have hcB : ∀ ω, |c ω| ≤ 1 := fun ω ↦ by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))]
      dsimp only [c]
      rw [totalActiveDevices_apply]
      rcases (∑ x' ∈ C, (AInter r x' ω).card).eq_zero_or_pos with h0 | hpos
      · simp [h0]
      · have hle : ((AInter r x ω).card : ℝ) ≤
            ((∑ x' ∈ C, (AInter r x' ω).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.single_le_sum (f := fun x' ↦ (AInter r x' ω).card)
            (fun _ _ ↦ Nat.zero_le _) hx
        rw [← div_eq_inv_mul, div_le_one (Nat.cast_pos.mpr hpos)]
        exact hle
    have hcAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ) true c :=
      adaptedBefore_comp₂ continuous_mul.measurable
        (adaptedBefore_comp (measurable_inv_totalActiveDevices C) hAInterAd)
        (adaptedBefore_comp (measurable_card.comp (measurable_pi_apply x :
          Measurable fun A : Cluster → Finset Device ↦ A x)) hAInterAd)
    have hSumLp : MemLp (fun ω ↦ ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x ω) 2 P :=
      memLp_finset_sum_fun' (Finset.range τ) fun i hi ↦ (memLp_intraStepGradDrift C μ τ γ gradF
        gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind
        hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra
        hErrUInter hErrDInter r i (Finset.mem_range.mp hi).le x).1
    have hSumAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ) true (fun ω ↦
        ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
          εuIntra εdIntra εuInter εdInter wInit r i x ω) :=
      adaptedBefore_finset_sum (Finset.range τ) fun i hi ↦
        ((memLp_intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
          hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r i
          (Finset.mem_range.mp hi).le x).2).mono (by have hi' := Finset.mem_range.mp hi; omega) id
    have hCEq : (fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ •
        ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x ω) =
        fun ω ↦ c ω • ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x ω :=
      funext fun ω ↦ by dsimp only [c]; rw [smul_smul]
    exact hCEq ▸ ⟨memLp_bdd_smul' hcM hcB hSumLp,
      adaptedBefore_comp₂ continuous_smul.measurable hcAd hSumAd⟩
  have hRw : roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r = fun ω ↦ ∑ x ∈ C,
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ • ((AInter r x ω).card : ℝ) •
        ∑ i ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
          εuIntra εdIntra εuInter εdInter wInit r i x ω := funext fun ω ↦ by
    rw [roundIntraDrift_apply, Finset.smul_sum]
  have hGInt : Integrable (roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit r) P := by
    rw [show roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit r = fun ω ↦ ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
        wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 from
      funext fun ω ↦ by
        rw [roundIntraGradNormSq_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_mem_eq_univ_finsetInd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        dsimp only [wgtIntra]; rw [smul_eq_mul]; ring]
    refine integrable_finset_sum_fun' C fun x hx ↦ integrable_finset_sum_fun' (Finset.range τ)
      fun i hi ↦ integrable_finset_sum_fun' Finset.univ fun y' _ ↦ ?_
    exact integrable_bdd_mul_nonneg (wgtIntra_measurable C AIntra AInter r i x y' hMeas)
      (wgtIntra_bdd C AIntra AInter r i hx y')
      ((memLp_grad_comp hLip
        (hReg.2.1 i (Finset.mem_range.mp hi).le x y').memLp).integrable_norm_pow (by norm_num))
      (fun _ ↦ sq_nonneg _)
  exact ⟨hRw ▸ memLp_finset_sum_fun' C fun x hx ↦ (hTerm x hx).1,
    hRw ▸ adaptedBefore_finset_sum C fun x hx ↦ (hTerm x hx).2, hGInt⟩

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
private theorem intra_pointwise_diff_bound {eInvAo eInvSqAo eInvSqA : ℝ}
    (r i : ℕ) (hi : i < τ) {x : Cluster} (hx : x ∈ C) (o : Cluster)
    (y₀ y' : Device)
    (hAIntraNE : ∀ j < τ, ∀ x ∈ C, ∀ ω, (AIntra r j x ω).Nonempty)
    (heInvAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let wIntra := trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit
    let wgt := wgtIntra C AIntra AInter r i x y'
    ∫ ω, wgt ω * ‖w r o y₀ ω - wIntra r i x y' ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd) +
      3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 ∂P +
      2 * ((∫ ω, wgt ω ∂P) *
        (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)))) := by
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro w wIntra wgt
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  let S₀ : Finset (MultiAirFedSlot Cluster Device) := {.aInter r, .aIntra r i x}
  let f₀ : (∀ q : S₀, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ := fun p ↦
    (totalActiveDevices C (p ⟨.aInter r, by simp [S₀]⟩).down : ℝ)⁻¹ *
      (((p ⟨.aInter r, by simp [S₀]⟩).down x).card : ℝ) *
      (((p ⟨.aIntra r i x, by simp [S₀]⟩).down).card : ℝ)⁻¹ *
      finsetInd y' (p ⟨.aIntra r i x, by simp [S₀]⟩).down
  have hf₀Meas : Measurable f₀ :=
    (((measurable_inv_totalActiveDevices C).comp (measurable_down.comp (measurable_pi_apply _))).mul
      (measurable_card.comp ((measurable_pi_apply x).comp
        (measurable_down.comp (measurable_pi_apply _))))).mul
      (measurable_card.inv.comp (measurable_down.comp (measurable_pi_apply _))) |>.mul
      ((measurable_finsetInd y').comp (measurable_down.comp (measurable_pi_apply _)))
  have hwgtEq : ∀ ω, wgt ω = f₀ (fun q ↦ Z q.1 ω) := fun ω ↦ by
    dsimp only [wgt, wgtIntra, f₀, Z]
    rw [multiAirFedPrimitiveDraw_aInter, multiAirFedPrimitiveDraw_aIntra]
  have hS₀Act : ∀ s ∈ S₀, isActiveSetSlot s = true := fun s hs ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> rfl
  have hS₀Disj : ∀ j < i, MultiAirFedSlot.aIntra r j x ∉ S₀ := fun j hj hmem ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · cases h
    · cases h; exact Nat.ne_of_lt hj rfl
  have hDisjRef : Disjoint S₀ (roundRefDiffSlots r o x y₀ y') := by
    rcases r with _ | s
    · simp
    · rw [roundRefDiffSlots_succ]
      simp only [S₀, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro sl (rfl | rfl) (h | h | h) <;> cases h
  have hDiffRef := round_ref_diff_sq_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o x y₀ y' heInvSqA0
    heInvSqA_prev
  have hDiffRefMul := round_ref_diff_mul_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o x y₀ y' heInvSqA0
    heInvSqA_prev hDisjRef hf₀Meas hwgtEq (wgtIntra_bdd C AIntra AInter r i hx y')
  have hPref := weighted_intraPrefixNoise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r i hi.le x y'
    (fun j hj ↦ hAIntraNE j (hj.trans hi) x hx)
    (fun j hj ↦ heInvAo j (hj.trans hi) x hx)
    (fun j hj ↦ heInvSqAo j (hj.trans hi) x hx)
    (wgtIntra_bdd C AIntra AInter r i hx y') hS₀Act hS₀Disj hf₀Meas hwgtEq
  let sqw : Ω → ℝ := fun ω ↦ Real.sqrt (wgt ω)
  have hSqwMeas : Measurable sqw :=
    Real.continuous_sqrt.measurable.comp (wgtIntra_measurable C AIntra AInter r i x y' hMeas)
  have hSqwBdd : ∀ ω, |sqw ω| ≤ 1 := fun ω ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (wgtIntra_bdd C AIntra AInter r i hx y' ω).2
  have hSqwAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true sqw :=
    adaptedBefore_wgtIntra_sqrt C τ γ AIntra AInter r i x y' (r * (2 * τ + γ + 3))
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ sqw ω • (w r o y₀ ω - w r x y' ω)
  let b : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    sqw ω • (μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω)
  have haLp : MemLp a 2 P := memLp_bdd_smul' hSqwMeas hSqwBdd hDiffRef.1
  have haAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true a :=
    adaptedBefore_comp₂ continuous_smul.measurable hSqwAd hDiffRef.2.1.allowTrue
  have hbLp : MemLp b 2 P :=
    memLp_bdd_smul' hSqwMeas hSqwBdd ((memLp_finset_sum_fun' (Finset.range i) fun j hj ↦
      (memLp_intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
        hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r j
        ((Finset.mem_range.mp hj).le.trans hi.le) x).1).const_smul μ)
  have hTri := integral_norm_add_three_sq_le_of_orth haLp hbLp hPref.1 (hPref.2.1 haLp haAd)
  have hEqSum : ∀ ω, wgt ω * ‖w r o y₀ ω - wIntra r i x y' ω‖ ^ 2 =
      ‖a ω + b ω + Real.sqrt (wgt ω) • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 := fun ω ↦ by
    have hsub : w r o y₀ ω - wIntra r i x y' ω = (w r o y₀ ω - w r x y' ω) +
        (μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
        intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x y' ω) := by
      rw [← w_sub_trajIntra_eq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit r i x y' ω]
      abel
    dsimp only [a, b, sqw]
    rw [← smul_add, ← smul_add, add_assoc (w r o y₀ ω - w r x y' ω), ← hsub, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (wgtIntra_bdd C AIntra AInter r i hx y' ω).1]
  have hEqA : ∀ ω, ‖a ω‖ ^ 2 = wgt ω * ‖w r o y₀ ω - w r x y' ω‖ ^ 2 := fun ω ↦ by
    dsimp only [a, sqw]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (wgtIntra_bdd C AIntra AInter r i hx y' ω).1]
  have hEqB : ∀ ω, ‖b ω‖ ^ 2 = wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ
      gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 :=
    fun ω ↦ by
      dsimp only [b, sqw]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (wgtIntra_bdd C AIntra AInter r i hx y' ω).1]
  have hLhsEq : ∫ ω, wgt ω * ‖w r o y₀ ω - wIntra r i x y' ω‖ ^ 2 ∂P =
      ∫ ω, ‖a ω + b ω + Real.sqrt (wgt ω) • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqSum)
  have hIntA : ∫ ω, ‖a ω‖ ^ 2 ∂P = ∫ ω, wgt ω * ‖w r o y₀ ω - w r x y' ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqA)
  have hIntB : ∫ ω, ‖b ω‖ ^ 2 ∂P = ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift
      C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x
      ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqB)
  calc ∫ ω, wgt ω * ‖w r o y₀ ω - wIntra r i x y' ω‖ ^ 2 ∂P
    _ = ∫ ω, ‖a ω + b ω + Real.sqrt (wgt ω) • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 ∂P := hLhsEq
    _ ≤ 2 * ∫ ω, ‖a ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖b ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖Real.sqrt (wgt ω) • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
            ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 ∂P := hTri
    _ = 2 * ∫ ω, wgt ω * ‖w r o y₀ ω - w r x y' ω‖ ^ 2 ∂P +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖Real.sqrt (wgt ω) • intraPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
            ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 ∂P := by
        rw [hIntA, hIntB]
    _ ≤ 2 * ((∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd)) +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 ∂P +
          2 * ((∫ ω, wgt ω ∂P) *
            (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)))) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDiffRefMul (by norm_num)) le_rfl)
          (mul_le_mul_of_nonneg_left hPref.2.2 (by norm_num))
    _ = 2 * (∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd) +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 ∂P +
          2 * ((∫ ω, wgt ω ∂P) *
            (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)))) := by
        rw [mul_assoc 2 (∫ ω, wgt ω ∂P) (2 * eInvSqA * vd)]


include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Repaired intra-cluster gradient-alignment inequality for `-μ E[⟪∇F(w_r), D_intra⟫]`. -/
theorem intra_drift_inner_bound {eInvAo eInvSqAo eInvSqA : ℝ} (hC : C.Nonempty) (r : ℕ)
    (o : Cluster) (y₀ : Device)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA) (hμ0 : 0 ≤ μ) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit;
    let dIntra := roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r;
    let gIntra := roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r;
    -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dIntra ω⟫ ∂P ≤
      -(μ * (τ : ℝ) / 2) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
      (μ / 2) * ∫ ω, gIntra ω ∂P +
      (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
      L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
        ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
      2 * L ^ 2 * μ * (τ : ℝ) * eInvSqA * vd := by
  let _instD := Fintype.ofFinite Device
  intro w dIntra gIntra
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hdReg := regularity_roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hwGradLp : MemLp (fun ω ↦ gradF (w r o y₀ ω)) 2 P :=
    memLp_grad_comp hLip (hReg.1 o y₀).memLp
  have hL : 0 ≤ L := hLip.nonneg
  have hTermPt : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
      Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω *
        (-⟪gradF (w r o y₀ ω), gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r i x y' ω)⟫)) P ∧
      Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω *
        (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
         (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
           εuInter εdInter wInit r i x y' ω)‖ ^ 2 +
         (L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
           εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2)) P := by
    intro x hx i hi y'
    have hhi := (Finset.mem_range.mp hi).le
    have hwgtM := wgtIntra_measurable C AIntra AInter r i x y' hMeas
    have hwgtB := wgtIntra_bdd C AIntra AInter r i hx y'
    have hgiLp : MemLp (fun ω ↦ gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r i x y' ω)) 2 P :=
      memLp_grad_comp hLip (hReg.2.1 i hhi x y').memLp
    have hDiffSq : Integrable (fun ω ↦ ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2) P :=
      ((hReg.1 o y₀).memLp.sub (hReg.2.1 i hhi x y').memLp).integrable_norm_pow (by norm_num)
    have hInn : Integrable (fun ω ↦ -⟪gradF (w r o y₀ ω), gradF (trajIntra C μ τ γ gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)⟫) P :=
      (hwGradLp.integrable_inner (𝕜 := ℝ) hgiLp).neg
    have h1 : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * (-⟪gradF (w r o y₀ ω),
        gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r i x y' ω)⟫)) P :=
      Integrable.mono' hInn.norm (hwgtM.aestronglyMeasurable.mul hInn.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hwgtB ω).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hwgtB ω).2)
    have hA : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω *
        ((1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg hwgtM hwgtB
        ((hwGradLp.integrable_norm_pow (by norm_num)).const_mul (1 / 2)) (fun _ ↦ by positivity)
    have hB' : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω *
        ((1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x y' ω)‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg hwgtM hwgtB
        ((hgiLp.integrable_norm_pow (by norm_num)).const_mul (1 / 2)) (fun _ ↦ by positivity)
    have hC' : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω *
        ((L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg hwgtM hwgtB (hDiffSq.const_mul (L ^ 2 / 2)) (fun _ ↦ by positivity)
    have hEq2 : (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖
          ^ 2 - (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C
          μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y'
          ω‖ ^ 2)) =
        fun ω ↦ -(wgtIntra C AIntra AInter r i x y' ω * ((1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2)) -
          wgtIntra C AIntra AInter r i x y' ω * ((1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2) +
          wgtIntra C AIntra AInter r i x y' ω * ((L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C μ τ γ
            gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2)
      := funext fun _ ↦ by ring
    exact ⟨h1, hEq2 ▸ (hA.neg.sub hB').add hC'⟩
  have hInnerEq : -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dIntra ω⟫ ∂P =
      μ * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
        ∫ ω, wgtIntra C AIntra AInter r i x y' ω *
          (-⟪gradF (w r o y₀ ω), gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
            εdIntra εuInter εdInter wInit r i x y' ω)⟫) ∂P := by
    rw [← integral_const_mul,
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum Finset.univ fun y' _ ↦ (hTermPt x hx i hi y').1).symm,
      Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ (hTermPt x hx i hi y').1).symm,
      ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ (hTermPt x hx i hi y').1,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [dIntra]
    rw [roundIntraDrift_apply, neg_mul, ← mul_neg]
    congr 1
    rw [inner_smul_right, ← mul_neg, inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_smul_right, ← mul_neg, inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intraStepGradDrift_apply, intraClusterGradAvg_apply,
      sum_mem_eq_univ_finsetInd (AIntra r i x ω), inner_smul_right, ← mul_neg, inner_sum,
      ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [inner_smul_right]
    dsimp only [wgtIntra]
    ring
  have hStepMono : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-⟪gradF (w r o y₀ ω), gradF (trajIntra C μ τ γ
        gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)⟫) ∂P ≤
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x y' ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2)
      ∂P := by
    intro x hx i hi y'
    refine integral_mono (hTermPt x hx i hi y').1 (hTermPt x hx i hi y').2 fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wgtIntra_bdd C AIntra AInter r i hx y' ω).1
    have hId : -⟪gradF (w r o y₀ ω), gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r i x y' ω)⟫ =
        -(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 - (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖gradF (w r o y₀ ω) - gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra
          ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 := by
      linarith [norm_sub_sq_real (gradF (w r o y₀ ω)) (gradF (trajIntra C μ τ γ gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω))]
    have hLipSq : ‖gradF (w r o y₀ ω) - gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 ≤
        L ^ 2 * ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x y' ω‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hLip.lipschitz (w r o y₀ ω) (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r i x y' ω)) 2
    linarith
  have hDiffSum : (L ^ 2 / 2) * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω *
        ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit r i x y' ω‖ ^ 2 ∂P ≤
      (3 / 4) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
      L ^ 2 * μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
        ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
      2 * L ^ 2 * (τ : ℝ) * eInvSqA * vd := by
    have hTermB : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
        (L ^ 2 / 2) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω *
          ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r i x y' ω‖ ^ 2 ∂P ≤
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) * (2 * eInvSqA * vd)) +
        (L ^ 2 / 2) * (3 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖μ • ∑ j ∈ Finset.range i,
          intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r j x ω‖ ^ 2 ∂P) +
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) *
          (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)))) :=
      fun x hx i hi y' ↦ (mul_le_mul_of_nonneg_left
        (intra_pointwise_diff_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
          hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r i
          (Finset.mem_range.mp hi) hx o y₀ y' hAIntraNE heInvAo heInvSqAo heInvSqA0 heInvSqA_prev)
        (by positivity)).trans_eq (by ring)
    have hRaw := Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.range τ)
      fun i hi ↦ Finset.sum_le_sum (s := Finset.univ) fun y' _ ↦ hTermB x hx i hi y'
    simp_rw [← Finset.mul_sum] at hRaw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hRaw
    have hWgtInt : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
        Integrable (wgtIntra C AIntra AInter r i x y') P := fun x hx i _ y' ↦
      Integrable.of_bound (wgtIntra_measurable C AIntra AInter r i x y' hMeas).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (wgtIntra_bdd C AIntra AInter r i hx y' ω).1]
          exact (wgtIntra_bdd C AIntra AInter r i hx y' ω).2)
    have hSumWgt_i : ∀ i ∈ Finset.range τ, ∑ x ∈ C, ∑ y' : Device,
        ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P = 1 := fun i hi ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum Finset.univ fun y' _ ↦
        hWgtInt x hx i hi y').symm,
        ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' Finset.univ fun y' _ ↦
          hWgtInt x hx i hi y',
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          sum_wgtIntra_eq_one C AIntra AInter hC r i
            (fun x hx ↦ hAIntraNE i (Finset.mem_range.mp hi) x hx) hAInterNE ω),
        integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hTerm1 : (L ^ 2 / 2) * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
        (2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) * (2 * eInvSqA * vd) =
        2 * L ^ 2 * (τ : ℝ) * eInvSqA * vd := by
      have hS1 : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
          (2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) * (2 * eInvSqA * vd) =
          4 * eInvSqA * vd * ∑ i ∈ Finset.range τ,
            ∑ x ∈ C, ∑ y' : Device, ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ by ring
      rw [hS1, Finset.sum_congr rfl hSumWgt_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      ring
    have hTerm3 : (L ^ 2 / 2) * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
        (2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) *
          (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) =
        L ^ 2 * μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
          ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) := by
      have hS3 : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
          (2 * ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P) *
            (μ ^ 2 * (i : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))) =
          2 * μ ^ 2 * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) *
            ∑ i ∈ Finset.range τ, (i : ℝ) * ∑ x ∈ C, ∑ y' : Device,
              ∫ ω, wgtIntra C AIntra AInter r i x y' ω ∂P := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ by ring
      rw [hS3, Finset.sum_congr rfl fun i hi ↦ by rw [hSumWgt_i i hi, mul_one],
        sum_range_natCast τ]
      ring
    have hDriftInt : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device, Integrable (fun ω ↦
        wgtIntra C AIntra AInter r i x y' ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift C μ τ
          γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^
          2) P := fun x hx i hi y' ↦ integrable_bdd_mul_nonneg
      (wgtIntra_measurable C AIntra AInter r i x y' hMeas) (wgtIntra_bdd C AIntra AInter r i hx y')
      (((memLp_finset_sum_fun' (Finset.range i) fun j hj ↦ (memLp_intraStepGradDrift C μ τ γ gradF
        gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind
        hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra
        hErrUInter hErrDInter r j ((Finset.mem_range.mp hj).le.trans (Finset.mem_range.mp hi).le)
        x).1).const_smul μ).integrable_norm_pow (by norm_num))
      (fun _ ↦ sq_nonneg _)
    have hTerm2 : (L ^ 2 / 2) * (3 * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
        ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift
          C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r
          j x ω‖ ^ 2 ∂P) ≤
        (3 / 4) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P := by
      rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum Finset.univ fun y' _ ↦ hDriftInt x hx i hi y').symm,
        Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum (Finset.range τ) fun i hi ↦
          integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hDriftInt x hx i hi y').symm,
        ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' (Finset.range τ) fun i hi ↦
          integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hDriftInt x hx i hi y']
      have hPtLe : ∀ ω, ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
          wgtIntra C AIntra AInter r i x y' ω * ‖μ • ∑ j ∈ Finset.range i, intraStepGradDrift
            C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
            r j x ω‖ ^ 2 ≤ μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * gIntra ω := fun ω ↦ by
        have hY : ∀ x ∈ C, ∀ i ∈ Finset.range τ,
            ∑ y' : Device, wgtIntra C AIntra AInter r i x y' ω * ‖μ • ∑ j ∈ Finset.range i,
              intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
                εuInter εdInter wInit r j x ω‖ ^ 2 =
            (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) *
              μ ^ 2 * ‖∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
                ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 := by
          intro x hx i hi
          have hpos : ((AIntra r i x ω).card : ℝ) ≠ 0 :=
            (Nat.cast_pos.mpr (hAIntraNE i (Finset.mem_range.mp hi) x hx ω).card_pos).ne'
          simp_rw [← Finset.sum_mul, wgtIntra, ← Finset.mul_sum, sum_univ_finsetInd_eq_card,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp
        dsimp only [gIntra]
        rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦ hY x hx i hi,
          roundIntraGradNormSq_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        rw [← Finset.mul_sum]
        have hSumJ : ∑ i ∈ Finset.range τ, ‖∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ
            gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^
            2 ≤ ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * ∑ j ∈ Finset.range τ, ((AIntra r j x ω).card : ℝ)⁻¹
              * ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal
                εuIntra εdIntra εuInter εdInter wInit r j x y' ω)‖ ^ 2 := by
          calc ∑ i ∈ Finset.range τ, ‖∑ j ∈ Finset.range i, intraStepGradDrift C μ τ γ gradF gLoc
                AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2
            _ ≤ ∑ i ∈ Finset.range τ, (i : ℝ) * ∑ j ∈ Finset.range i,
                  ((AIntra r j x ω).card : ℝ)⁻¹ * ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ
                    γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x
                    y' ω)‖ ^ 2 := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                refine (norm_finset_sum_sq_le' (Finset.range i) _).trans ?_
                rw [Finset.card_range]
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
                  (Nat.cast_nonneg i)
                rw [intraStepGradDrift_apply, intraClusterGradAvg_apply]
                exact norm_avg_sq_le' (hAIntraNE j ((Finset.mem_range.mp hj).trans
                  (Finset.mem_range.mp hi)) x hx ω) _
            _ ≤ ((τ : ℝ) * ((τ : ℝ) - 1) / 2) * ∑ j ∈ Finset.range τ,
                  ((AIntra r j x ω).card : ℝ)⁻¹ * ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ
                    γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x
                    y' ω)‖ ^ 2 :=
                sum_mul_range_sum_le' τ fun j _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine (mul_le_mul_of_nonneg_left hSumJ (by positivity)).trans_eq (by ring)
      have hMono := integral_mono (integrable_finset_sum_fun' C fun x hx ↦
          integrable_finset_sum_fun' (Finset.range τ) fun i hi ↦
            integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hDriftInt x hx i hi y')
        (hdReg.2.2.const_mul _) hPtLe
      rw [integral_const_mul] at hMono
      calc (L ^ 2 / 2) * (3 * _) ≤ (L ^ 2 / 2) * (3 * (μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
            ∫ ω, gIntra ω ∂P)) := by gcongr
        _ = (3 / 4) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P := by ring
    linarith
  have hRHS := Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.range τ)
    fun i hi ↦ Finset.sum_le_sum (s := Finset.univ) fun y' _ ↦ hStepMono x hx i hi y'
  have hSplit : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r i x y' ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajIntra C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2)
      ∂P =
      (-(1 / 2 : ℝ) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
        (1 / 2 : ℝ) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 ∂P) +
      (L ^ 2 / 2) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖w r o y₀ ω - trajIntra C μ τ γ
        gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2 ∂P :=
    fun x hx i hi y' ↦ by
      have hwgtM := wgtIntra_measurable C AIntra AInter r i x y' hMeas
      have hwgtB := wgtIntra_bdd C AIntra AInter r i hx y'
      have hgiLp : MemLp (fun ω ↦ gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r i x y' ω)) 2 P :=
        memLp_grad_comp hLip (hReg.2.1 i (Finset.mem_range.mp hi).le x y').memLp
      have hA : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * ‖gradF (w r o y₀ ω)‖ ^ 2)
          P := integrable_bdd_mul_nonneg hwgtM hwgtB (hwGradLp.integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
      have hB' : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ τ
          γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2)
          P := integrable_bdd_mul_nonneg hwgtM hwgtB (hgiLp.integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
      have hC' : Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * ‖w r o y₀ ω - trajIntra
          C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y'
          ω‖ ^ 2) P := integrable_bdd_mul_nonneg hwgtM hwgtB (((hReg.1 o y₀).memLp.sub
        (hReg.2.1 i (Finset.mem_range.mp hi).le x y').memLp).integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
      have hA' : Integrable (fun ω ↦ -(1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
          ‖gradF (w r o y₀ ω)‖ ^ 2)) P := hA.const_mul (-(1 / 2 : ℝ))
      have hB'' : Integrable (fun ω ↦ (1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
          ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r i x y' ω)‖ ^ 2)) P := hB'.const_mul (1 / 2 : ℝ)
      have hC'' : Integrable (fun ω ↦ (L ^ 2 / 2) * (wgtIntra C AIntra AInter r i x y' ω *
          ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r i x y' ω‖ ^ 2)) P := hC'.const_mul (L ^ 2 / 2)
      calc ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖
            ^ 2 - (1 / 2 : ℝ) * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal
            εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω -
            trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
            wInit r i x y' ω‖ ^ 2) ∂P
        _ = ∫ ω, (-(1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
              ‖gradF (w r o y₀ ω)‖ ^ 2) - (1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
              ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r i x y' ω)‖ ^ 2)) + (L ^ 2 / 2) * (wgtIntra C AIntra AInter r i x
              y' ω * ‖w r o y₀ ω - trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
              εdIntra εuInter εdInter wInit r i x y' ω‖ ^ 2) ∂P :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = ∫ ω, (-(1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
              ‖gradF (w r o y₀ ω)‖ ^ 2) - (1 / 2 : ℝ) * (wgtIntra C AIntra AInter r i x y' ω *
              ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r i x y' ω)‖ ^ 2)) ∂P +
            ∫ ω, (L ^ 2 / 2) * (wgtIntra C AIntra AInter r i x y' ω * ‖w r o y₀ ω - trajIntra C μ
              τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y'
              ω‖ ^ 2) ∂P := integral_add (hA'.sub hB'') hC''
        _ = (-(1 / 2 : ℝ) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (w r o y₀ ω)‖ ^ 2
              ∂P - (1 / 2 : ℝ) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ
              τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y'
              ω)‖ ^ 2 ∂P) +
            (L ^ 2 / 2) * ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖w r o y₀ ω - trajIntra C μ τ
              γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω‖
              ^ 2 ∂P := by
            rw [integral_sub hA' hB'', integral_const_mul, integral_const_mul, integral_const_mul]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl
    fun y' _ ↦ hSplit x hx i hi y'] at hRHS
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hRHS
  have hGradW : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P =
      (τ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P := by
    have hIntW : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device,
        Integrable (fun ω ↦ wgtIntra C AIntra AInter r i x y' ω * ‖gradF (w r o y₀ ω)‖ ^ 2) P :=
      fun x hx i _ y' ↦ integrable_bdd_mul_nonneg
        (wgtIntra_measurable C AIntra AInter r i x y' hMeas)
        (wgtIntra_bdd C AIntra AInter r i hx y') (hwGradLp.integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum Finset.univ fun y' _ ↦ hIntW x hx i hi y').symm,
      Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hIntW x hx i hi y').symm,
      ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hIntW x hx i hi y',
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp_rw [← Finset.sum_mul]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi ↦
          sum_wgtIntra_eq_one C AIntra AInter hC r i
            (fun x hx ↦ hAIntraNE i (Finset.mem_range.mp hi) x hx) hAInterNE ω,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]),
      integral_const_mul]
  have hGradG : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2 ∂P =
      ∫ ω, gIntra ω ∂P := by
    have hIntG : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y' : Device, Integrable (fun ω ↦
        wgtIntra C AIntra AInter r i x y' ω * ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra
          ξLocal εuIntra εdIntra εuInter εdInter wInit r i x y' ω)‖ ^ 2) P := fun x hx i hi y' ↦
      integrable_bdd_mul_nonneg (wgtIntra_measurable C AIntra AInter r i x y' hMeas)
        (wgtIntra_bdd C AIntra AInter r i hx y')
        ((memLp_grad_comp hLip
          (hReg.2.1 i (Finset.mem_range.mp hi).le x y').memLp).integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦
        (integral_finsetSum Finset.univ fun y' _ ↦ hIntG x hx i hi y').symm,
      Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hIntG x hx i hi y').symm,
      ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' (Finset.range τ) fun i hi ↦
        integrable_finset_sum_fun' Finset.univ fun y' _ ↦ hIntG x hx i hi y']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [gIntra]
    rw [roundIntraGradNormSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_mem_eq_univ_finsetInd (AIntra r i x ω), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y' _ ↦ by dsimp only [wgtIntra]; rw [smul_eq_mul]; ring
  rw [hGradW, hGradG] at hRHS
  have hSumStep : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
      ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-⟪gradF (w r o y₀ ω),
        gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r i x y' ω)⟫) ∂P ≤
      (-(1 / 2 : ℝ) * ((τ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P) -
        (1 / 2 : ℝ) * ∫ ω, gIntra ω ∂P) +
      ((3 / 4) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
        L ^ 2 * μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
          ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
        2 * L ^ 2 * (τ : ℝ) * eInvSqA * vd) :=
    hRHS.trans (add_le_add le_rfl hDiffSum)
  calc -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dIntra ω⟫ ∂P
    _ = μ * ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
          ∫ ω, wgtIntra C AIntra AInter r i x y' ω * (-⟪gradF (w r o y₀ ω),
            gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
              εdInter wInit r i x y' ω)⟫) ∂P := hInnerEq
    _ ≤ μ * ((-(1 / 2 : ℝ) * ((τ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P) -
          (1 / 2 : ℝ) * ∫ ω, gIntra ω ∂P) +
        ((3 / 4) * L ^ 2 * μ ^ 2 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
          L ^ 2 * μ ^ 2 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
            ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
          2 * L ^ 2 * (τ : ℝ) * eInvSqA * vd)) :=
        mul_le_mul_of_nonneg_left hSumStep hμ0
    _ = -(μ * (τ : ℝ) / 2) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
        (μ / 2) * ∫ ω, gIntra ω ∂P +
        (3 / 4) * L ^ 2 * μ ^ 3 * (τ : ℝ) * ((τ : ℝ) - 1) * ∫ ω, gIntra ω ∂P +
        L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2) *
          ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
        2 * L ^ 2 * μ * (τ : ℝ) * eInvSqA * vd := by ring

end WithHypotheses

end IntraDriftBounds

end Papers.arxiv_2211_16162
