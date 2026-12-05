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

public import Papers.arxiv_2211_16162.IntraDriftBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Local-Step Drift Regularity, Squared-Norm, and Gradient Alignment Bounds

Defines `roundLocalDrift` and `roundLocalGradNormSq`, proves deterministic convexity/Cauchy-Schwarz
norm bounds, $L^2$ regularity and chronological adaptivity, and proves the repaired local-SGD
gradient-alignment inequality (`local_drift_inner_bound`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».roundLocalDrift`, `roundLocalDrift_def`, `roundLocalDrift_apply`:
  round-`r` weighted local true-gradient drift vector.
* `Papers.«arxiv-2211.16162».roundLocalGradNormSq`, `roundLocalGradNormSq_def`,
  `roundLocalGradNormSq_apply`: weighted sum of squared local-step gradients.
* `Papers.«arxiv-2211.16162».norm_roundLocalDrift_sq_le`,
  `Papers.«arxiv-2211.16162».regularity_roundLocalDrift`,
  `Papers.«arxiv-2211.16162».local_drift_inner_bound`: squared-drift, regularity, and alignment
  bounds for local iterations.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
  `\label{new_prod}`, `\label{2RHS21}`). See `README.md#formalization-notes` for notes on
  intra-to-local drift coupling, discrepancy cross-terms, and Young bounds.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

section LocalDriftDefs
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

/-- Round-`r` weighted local true-gradient drift vector across `γ` local SGD steps. -/
noncomputable def roundLocalDrift (r : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
    ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
      gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r k x y ω)

theorem roundLocalDrift_def :
    roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
            wInit r k x y ω) := by rfl

@[simp]
theorem roundLocalDrift_apply (r : ℕ) (ω : Ω) :
    roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r ω =
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
            wInit r k x y ω) := by rfl

/-- Weighted average of squared gradient norms across all `γ` local SGD steps. -/
noncomputable def roundLocalGradNormSq (r : ℕ) (ω : Ω) : ℝ :=
  (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
    ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
      ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r k x y ω)‖ ^ 2

theorem roundLocalGradNormSq_def :
    roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
        ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
            wInit r k x y ω)‖ ^ 2 := by rfl

@[simp]
theorem roundLocalGradNormSq_apply (r : ℕ) (ω : Ω) :
    roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r ω =
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ *
        ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
            wInit r k x y ω)‖ ^ 2 := by rfl

theorem roundLocalGradNormSq_nonneg (r : ℕ) (ω : Ω) :
    0 ≤ roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r ω := by
  rw [roundLocalGradNormSq_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Pointwise deterministic quadratic bound `‖roundLocalDrift‖² ≤ γ * roundLocalGradNormSq`. -/
theorem norm_roundLocalDrift_sq_le (hC : C.Nonempty) (r : ℕ) (ω : Ω)
    (hAInterNE : ∀ x ∈ C, (AInter r x ω).Nonempty) :
    ‖roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r ω‖ ^ 2 ≤
      (γ : ℝ) * roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r ω := by
  rw [roundLocalDrift_apply]
  refine (norm_core_active_avg_sq_le' hC hAInterNE fun x y ↦ ∑ k ∈ Finset.range γ,
    gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      wInit r k x y ω)).trans ?_
  rw [roundLocalGradNormSq_apply]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  exact (norm_finset_sum_sq_le' (Finset.range γ) _).trans_eq (by rw [Finset.card_range])

end LocalDriftDefs

section LocalDriftBounds
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)

private noncomputable def wgtLocal (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) : ℝ :=
  (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * finsetInd y (AInter r x ω)

private theorem wgtLocal_bdd (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    0 ≤ wgtLocal C AInter r x y ω ∧ wgtLocal C AInter r x y ω ≤ 1 := by
  have h1 : 0 ≤ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ ∧
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_nat_le_one _⟩
  have h2 : 0 ≤ finsetInd y (AInter r x ω) ∧ finsetInd y (AInter r x ω) ≤ 1 :=
    ⟨finsetInd_nonneg _ _, finsetInd_le_one _ _⟩
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩

private theorem wgtLocal_measurable [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (r : ℕ) (x : Cluster) (y : Device)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) :
    Measurable (wgtLocal C AInter r x y) := by
  have hAInter : Measurable fun ω x' ↦ AInter r x' ω := by
    rw [show (fun ω x' ↦ AInter r x' ω) = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ)
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aInter r) ω).down from
      funext fun ω ↦ by simp only [multiAirFedPrimitiveDraw_aInter]]
    exact measurable_down.comp (hMeas (.aInter r))
  exact ((measurable_inv_totalActiveDevices C).comp hAInter).mul
    ((measurable_finsetInd y).comp ((measurable_pi_apply x).comp hAInter))

private theorem adaptedBefore_wgtLocal_sqrt [Finite Device] [MeasurableSpace Ξ]
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (r : ℕ) (x : Cluster) (y : Device) (T : ℕ) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ T true
      (fun ω ↦ Real.sqrt (wgtLocal C AInter r x y ω)) := by
  have hAInterAd := adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter τ γ r T
  have hwgtAd := adaptedBefore_comp₂ continuous_mul.measurable
    (adaptedBefore_comp (measurable_inv_totalActiveDevices C) hAInterAd)
    (adaptedBefore_comp ((measurable_finsetInd y).comp (measurable_pi_apply x :
      Measurable fun A : Cluster → Finset Device ↦ A x)) hAInterAd)
  exact adaptedBefore_comp Real.continuous_sqrt.measurable hwgtAd

private theorem sum_wgtLocal_eq_one [Fintype Device] (hC : C.Nonempty) (r : ℕ)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty) (ω : Ω) :
    ∑ x ∈ C, ∑ y : Device, wgtLocal C AInter r x y ω = 1 := by
  have hNpos : (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (totalActiveDevices_pos_of_nonempty hC (fun x hx ↦ hAInterNE x hx ω))).ne'
  have hInner : ∀ x ∈ C, ∑ y : Device, wgtLocal C AInter r x y ω =
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) := by
    intro x _; simp_rw [wgtLocal, ← Finset.mul_sum, sum_univ_finsetInd_eq_card]
  rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum,
    show ∑ x ∈ C, ((AInter r x ω).card : ℝ) =
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) by
      simp [totalActiveDevices_apply], inv_mul_cancel₀ hNpos]

private theorem integrable_bdd_mul_nonneg' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ} (hwMeas : Measurable w) (hwBdd : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1)
    (hf : Integrable f μ) (hf0 : ∀ ω, 0 ≤ f ω) : Integrable (fun ω ↦ w ω * f ω) μ :=
  Integrable.mono' hf (hwMeas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hwBdd ω).1 (hf0 ω))]
      exact mul_le_of_le_one_left (hf0 ω) (hwBdd ω).2)

private theorem sum_range_natCast' (n : ℕ) :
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
/-- `L²` integrability and chronological adaptivity of `roundLocalDrift` before the inter-cluster
error slots, plus integrability of `roundLocalGradNormSq`. -/
theorem regularity_roundLocalDrift (r : ℕ) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    MemLp (roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r) 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true (roundLocalDrift C μ τ γ
        gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r) ∧
      Integrable (roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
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
    εuInter εdInter τ γ r (r * (2 * τ + γ + 3) + 2 * τ + γ + 1)
  have hInvMeas : Measurable fun ω ↦ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ :=
    (measurable_inv_totalActiveDevices C).comp hAInterMeas
  have hInvAd := (adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter (r := r) (T := r * (2 * τ + γ + 3) + 2 * τ + γ + 1)
    (by omega)).allowTrue
  have hTerm : ∀ x ∈ C, ∀ y : Device, MemLp (fun ω ↦ finsetInd y (AInter r x ω) •
      ∑ k ∈ Finset.range γ, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r k x y ω)) 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true (fun ω ↦
        finsetInd y (AInter r x ω) • ∑ k ∈ Finset.range γ, gradF (trajLocal C μ τ γ gLoc AIntra
          AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)) := fun x _ y ↦ by
    have hIndM : Measurable fun ω ↦ finsetInd y (AInter r x ω) :=
      (measurable_finsetInd y).comp ((measurable_pi_apply x).comp hAInterMeas)
    have hIndAd := adaptedBefore_comp
      ((measurable_finsetInd y).comp (measurable_pi_apply x :
        Measurable fun A : Cluster → Finset Device ↦ A x)) hAInterAd
    have hSumLp : MemLp (fun ω ↦ ∑ k ∈ Finset.range γ, gradF (trajLocal C μ τ γ gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)) 2 P :=
      memLp_finset_sum_fun' (Finset.range γ) fun k hk ↦
        memLp_grad_comp hLip (hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).memLp
    have hSumAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 1) true (fun ω ↦
        ∑ k ∈ Finset.range γ, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r k x y ω)) :=
      adaptedBefore_finset_sum (Finset.range γ) fun k hk ↦
        adaptedBefore_comp hLip.continuous_grad.measurable
          (((hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).adaptedBefore.mono
            (by have hk' := Finset.mem_range.mp hk; omega) id).allowTrue)
    exact ⟨memLp_bdd_smul' hIndM (fun ω ↦ abs_finsetInd_le_one y _) hSumLp,
      adaptedBefore_comp₂ continuous_smul.measurable hIndAd hSumAd⟩
  have hRw : roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r = fun ω ↦ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
      ∑ x ∈ C, ∑ y : Device, finsetInd y (AInter r x ω) • ∑ k ∈ Finset.range γ,
        gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r k x y ω) := funext fun ω ↦ by
    rw [roundLocalDrift_apply]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ sum_mem_eq_univ_finsetInd _ _
  have hGInt : Integrable (roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit r) P := by
    rw [show roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit r = fun ω ↦ ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
        wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
          εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 from funext fun ω ↦ by
      rw [roundLocalGradNormSq_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_mem_eq_univ_finsetInd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [wgtLocal]; ring]
    refine integrable_finset_sum_fun' C fun x _ ↦ integrable_finset_sum_fun' Finset.univ
      fun y _ ↦ integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ ?_
    exact integrable_bdd_mul_nonneg' (wgtLocal_measurable C AIntra AInter r x y hMeas)
      (wgtLocal_bdd C AInter r x y)
      ((memLp_grad_comp hLip
        (hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).memLp).integrable_norm_pow (by norm_num))
      (fun _ ↦ sq_nonneg _)
  refine ⟨hRw ▸ memLp_bdd_smul' hInvMeas
      (fun ω ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _)
      (memLp_finset_sum_fun' C fun x hx ↦ memLp_finset_sum_fun' Finset.univ fun y _ ↦
        (hTerm x hx y).1),
    hRw ▸ adaptedBefore_comp₂ continuous_smul.measurable hInvAd
      (adaptedBefore_finset_sum C fun x hx ↦ adaptedBefore_finset_sum Finset.univ fun y _ ↦
        (hTerm x hx y).2), hGInt⟩

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
private theorem local_pointwise_diff_bound {eInvAo eInvSqAo eInvSqA : ℝ}
    (r k : ℕ) (hk : k < γ) {x : Cluster} (hx : x ∈ C) (o : Cluster) (y₀ y : Device)
    (hAIntraNE : ∀ j < τ, ∀ x ∈ C, ∀ ω, (AIntra r j x ω).Nonempty)
    (heInvAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let wLoc := trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit
    let wgt := wgtLocal C AInter r x y
    ∫ ω, wgt ω * ‖w r o y₀ ω - wLoc r k x y ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd) +
      3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
        μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 ∂P +
      2 * ((∫ ω, wgt ω ∂P) *
        (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
          (k : ℝ) * (σ ^ 2 / B)))) := by
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro w wLoc wgt
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  let S₀ : Finset (MultiAirFedSlot Cluster Device) := {.aInter r}
  let f₀ : (∀ q : S₀, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ := fun p ↦
    (totalActiveDevices C (p ⟨.aInter r, Finset.mem_singleton_self _⟩).down : ℝ)⁻¹ *
      finsetInd y ((p ⟨.aInter r, Finset.mem_singleton_self _⟩).down x)
  have hf₀Meas : Measurable f₀ :=
    ((measurable_inv_totalActiveDevices C).comp (measurable_down.comp (measurable_pi_apply _))).mul
      ((measurable_finsetInd y).comp ((measurable_pi_apply x).comp
        (measurable_down.comp (measurable_pi_apply _))))
  have hwgtEq : ∀ ω, wgt ω = f₀ (fun q ↦ Z q.1 ω) := fun ω ↦ by
    dsimp only [wgt, wgtLocal, f₀, Z]; rw [multiAirFedPrimitiveDraw_aInter]
  have hS₀Act : ∀ s ∈ S₀, isActiveSetSlot s = true := fun s hs ↦ by
    rw [Finset.mem_singleton.mp hs]; rfl
  have hS₀Disj : ∀ j < τ, MultiAirFedSlot.aIntra r j x ∉ S₀ := fun j _ hmem ↦ by
    cases Finset.mem_singleton.mp hmem
  have hDisjRef : Disjoint S₀ (roundRefDiffSlots r o x y₀ y) := by
    rcases r with _ | s
    · simp
    · rw [roundRefDiffSlots_succ]
      simp only [S₀, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> cases h
  have hDiffRef := round_ref_diff_sq_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o x y₀ y heInvSqA0
    heInvSqA_prev
  have hDiffRefMul := round_ref_diff_mul_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r o x y₀ y heInvSqA0
    heInvSqA_prev hDisjRef hf₀Meas hwgtEq (wgtLocal_bdd C AInter r x y)
  have hPref := weighted_localPrefixNoise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r k hk.le x y
    (fun j hj ↦ hAIntraNE j hj x hx) (fun j hj ↦ heInvAo j hj x hx)
    (fun j hj ↦ heInvSqAo j hj x hx) (wgtLocal_bdd C AInter r x y) hS₀Act hS₀Disj hf₀Meas hwgtEq
  let sqw : Ω → ℝ := fun ω ↦ Real.sqrt (wgt ω)
  have hSqwMeas : Measurable sqw :=
    Real.continuous_sqrt.measurable.comp (wgtLocal_measurable C AIntra AInter r x y hMeas)
  have hSqwBdd : ∀ ω, |sqw ω| ≤ 1 := fun ω ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (wgtLocal_bdd C AInter r x y ω).2
  have hSqwAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true sqw :=
    adaptedBefore_wgtLocal_sqrt C τ γ AIntra AInter r x y (r * (2 * τ + γ + 3))
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ sqw ω • (w r o y₀ ω - w r x y ω)
  let b : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    sqw ω • (μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
      μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω))
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have haLp : MemLp a 2 P := memLp_bdd_smul' hSqwMeas hSqwBdd hDiffRef.1
  have haAd : AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true a :=
    adaptedBefore_comp₂ continuous_smul.measurable hSqwAd hDiffRef.2.1.allowTrue
  have hbLp : MemLp b 2 P := by
    have h1 : MemLp (fun ω ↦ μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω) 2 P :=
      (memLp_finset_sum_fun' (Finset.range τ) fun j hj ↦
        (memLp_intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
          hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r j
          (Finset.mem_range.mp hj).le x).1).const_smul μ
    have h2 : MemLp (fun ω ↦ μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)) 2 P :=
      (memLp_finset_sum_fun' (Finset.range k) fun m hm ↦ memLp_grad_comp hLip
        (hReg.2.2.1 m ((Finset.mem_range.mp hm).le.trans hk.le) x y).memLp).const_smul μ
    exact memLp_bdd_smul' hSqwMeas hSqwBdd (h1.add h2)
  have hTri := integral_norm_add_three_sq_le_of_orth haLp hbLp hPref.1 (hPref.2.1 haLp haAd)
  have hEqSum : ∀ ω, wgt ω * ‖w r o y₀ ω - wLoc r k x y ω‖ ^ 2 =
      ‖a ω + b ω + Real.sqrt (wgt ω) • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 := fun ω ↦ by
    have hsub : w r o y₀ ω - wLoc r k x y ω = (w r o y₀ ω - w r x y ω) +
        ((μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
          μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)) +
        localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r k x y ω) := by
      rw [← w_sub_trajLocal_eq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit r k x y ω]
      abel
    dsimp only [a, b, sqw]
    rw [← smul_add, ← smul_add, add_assoc (w r o y₀ ω - w r x y ω), ← hsub, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (wgtLocal_bdd C AInter r x y ω).1]
  have hEqA : ∀ ω, ‖a ω‖ ^ 2 = wgt ω * ‖w r o y₀ ω - w r x y ω‖ ^ 2 := fun ω ↦ by
    dsimp only [a, sqw]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (wgtLocal_bdd C AInter r x y ω).1]
  have hEqB : ∀ ω, ‖b ω‖ ^ 2 = wgt ω * ‖μ • ∑ j ∈ Finset.range τ,
      intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r j x ω + μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 :=
    fun ω ↦ by
      dsimp only [b, sqw]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (wgtLocal_bdd C AInter r x y ω).1]
  have hLhsEq : ∫ ω, wgt ω * ‖w r o y₀ ω - wLoc r k x y ω‖ ^ 2 ∂P =
      ∫ ω, ‖a ω + b ω + Real.sqrt (wgt ω) • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqSum)
  have hIntA : ∫ ω, ‖a ω‖ ^ 2 ∂P = ∫ ω, wgt ω * ‖w r o y₀ ω - w r x y ω‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqA)
  have hIntB : ∫ ω, ‖b ω‖ ^ 2 ∂P = ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range τ,
      intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r j x ω + μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hEqB)
  calc ∫ ω, wgt ω * ‖w r o y₀ ω - wLoc r k x y ω‖ ^ 2 ∂P
    _ = ∫ ω, ‖a ω + b ω + Real.sqrt (wgt ω) • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P := hLhsEq
    _ ≤ 2 * ∫ ω, ‖a ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖b ω‖ ^ 2 ∂P +
          2 * ∫ ω, ‖Real.sqrt (wgt ω) • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
            ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P := hTri
    _ = 2 * ∫ ω, wgt ω * ‖w r o y₀ ω - w r x y ω‖ ^ 2 ∂P +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
            μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 ∂P +
          2 * ∫ ω, ‖Real.sqrt (wgt ω) • localPrefixNoise C μ τ γ gradF gLoc AIntra AInter ξIntra
            ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P := by
        rw [hIntA, hIntB]
    _ ≤ 2 * ((∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd)) +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
            μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 ∂P +
          2 * ((∫ ω, wgt ω ∂P) *
            (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
              (k : ℝ) * (σ ^ 2 / B)))) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hDiffRefMul (by norm_num)) le_rfl)
          (mul_le_mul_of_nonneg_left hPref.2.2 (by norm_num))
    _ = 2 * (∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd) +
          3 * ∫ ω, wgt ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
            μ • ∑ m ∈ Finset.range k, gradF (wLoc r m x y ω)‖ ^ 2 ∂P +
          2 * ((∫ ω, wgt ω ∂P) *
            (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
              (k : ℝ) * (σ ^ 2 / B)))) := by
        rw [mul_assoc 2 (∫ ω, wgt ω ∂P) (2 * eInvSqA * vd)]


include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Repaired local-SGD gradient-alignment inequality for `-μ E[⟪∇F(w_r), D_local⟫]`. -/
theorem local_drift_inner_bound {eInvAo eInvSqAo eInvSqA : ℝ} (hC : C.Nonempty) (r : ℕ)
    (o : Cluster) (y₀ : Device)
    (hAIntraNE : ∀ j < τ, ∀ x ∈ C, ∀ ω, (AIntra r j x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, ((AIntra r j x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ j < τ, ∀ x ∈ C, ∫ ω, (((AIntra r j x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA) (hμ0 : 0 ≤ μ) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit;
    let dLocal := roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r;
    let gIntra := roundIntraGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r;
    let gLocal := roundLocalGradNormSq C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r;
    -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dLocal ω⟫ ∂P ≤
      -(μ * (γ : ℝ) / 2) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
      (μ / 2) * ∫ ω, gLocal ω ∂P +
      3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
      (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
      L ^ 2 * μ ^ 3 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
      L ^ 2 * μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
      2 * L ^ 2 * μ * (γ : ℝ) * eInvSqA * vd := by
  let _instD := Fintype.ofFinite Device
  intro w dLocal gIntra gLocal
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hIReg := regularity_roundIntraDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hLReg := regularity_roundLocalDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hwGradLp : MemLp (fun ω ↦ gradF (w r o y₀ ω)) 2 P :=
    memLp_grad_comp hLip (hReg.1 o y₀).memLp
  have hL : 0 ≤ L := hLip.nonneg
  have hTermPt : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ,
      Integrable (fun ω ↦ wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω),
        gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r k x y ω)⟫)) P ∧
      Integrable (fun ω ↦ wgtLocal C AInter r x y ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r k x y ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajLocal C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2))
      P := by
    intro x _ y k hk
    have hhk := (Finset.mem_range.mp hk).le
    have hwgtM := wgtLocal_measurable C AIntra AInter r x y hMeas
    have hwgtB := wgtLocal_bdd C AInter r x y
    have hgkLp : MemLp (fun ω ↦ gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r k x y ω)) 2 P :=
      memLp_grad_comp hLip (hReg.2.2.1 k hhk x y).memLp
    have hDiffSq : Integrable (fun ω ↦ ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2) P :=
      ((hReg.1 o y₀).memLp.sub (hReg.2.2.1 k hhk x y).memLp).integrable_norm_pow (by norm_num)
    have hInn : Integrable (fun ω ↦ -⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫) P :=
      (hwGradLp.integrable_inner (𝕜 := ℝ) hgkLp).neg
    have h1 : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω), gradF
        (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
          r k x y ω)⟫)) P :=
      Integrable.mono' hInn.norm (hwgtM.aestronglyMeasurable.mul hInn.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hwgtB ω).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hwgtB ω).2)
    have hA : Integrable (fun ω ↦ wgtLocal C AInter r x y ω *
        ((1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg' hwgtM hwgtB
        ((hwGradLp.integrable_norm_pow (by norm_num)).const_mul (1 / 2)) (fun _ ↦ by positivity)
    have hB' : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * ((1 / 2 : ℝ) * ‖gradF (trajLocal C
        μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y
        ω)‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg' hwgtM hwgtB
        ((hgkLp.integrable_norm_pow (by norm_num)).const_mul (1 / 2)) (fun _ ↦ by positivity)
    have hC' : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * ((L ^ 2 / 2) * ‖w r o y₀ ω -
        trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
          r k x y ω‖ ^ 2)) P :=
      integrable_bdd_mul_nonneg' hwgtM hwgtB (hDiffSq.const_mul (L ^ 2 / 2))
        (fun _ ↦ by positivity)
    have hEq2 : (fun ω ↦ wgtLocal C AInter r x y ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r k x y ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajLocal C μ τ γ
            gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2))
        = fun ω ↦ -(wgtLocal C AInter r x y ω * ((1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2)) -
          wgtLocal C AInter r x y ω * ((1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter
            ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2) +
          wgtLocal C AInter r x y ω * ((L ^ 2 / 2) * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra
            AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2) :=
      funext fun _ ↦ by ring
    exact ⟨h1, hEq2 ▸ (hA.neg.sub hB').add hC'⟩
  have hInnerEq : -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dLocal ω⟫ ∂P =
      μ * ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
        ∫ ω, wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫) ∂P := by
    rw [← integral_const_mul,
      Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦
        (integral_finsetSum (Finset.range γ) fun k hk ↦ (hTermPt x hx y k hk).1).symm,
      Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum Finset.univ fun y _ ↦
        integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ (hTermPt x hx y k hk).1).symm,
      ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
        integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ (hTermPt x hx y k hk).1,
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [dLocal]
    rw [roundLocalDrift_apply, neg_mul, ← mul_neg]
    congr 1
    rw [inner_smul_right, ← mul_neg, inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_mem_eq_univ_finsetInd (AInter r x ω), inner_sum, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_right, ← mul_neg, inner_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [wgtLocal]
    ring
  have hStepMono : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫) ∂P ≤
      ∫ ω, wgtLocal C AInter r x y ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r k x y ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajLocal C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2)
      ∂P := by
    intro x hx y k hk
    refine integral_mono (hTermPt x hx y k hk).1 (hTermPt x hx y k hk).2 fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (wgtLocal_bdd C AInter r x y ω).1
    have hId : -⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫ =
        -(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 - (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖gradF (w r o y₀ ω) - gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra
          ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 := by
      linarith [norm_sub_sq_real (gradF (w r o y₀ ω)) (gradF (trajLocal C μ τ γ gLoc AIntra AInter
        ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω))]
    have hLipSq : ‖gradF (w r o y₀ ω) - gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 ≤
        L ^ 2 * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r k x y ω‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hLip.lipschitz (w r o y₀ ω) (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r k x y ω)) 2
    linarith
  have hDiffSum : (L ^ 2 / 2) * ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω *
        ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit r k x y ω‖ ^ 2 ∂P ≤
      3 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
      (3 / 2) * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
      L ^ 2 * μ ^ 2 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
      L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
      2 * L ^ 2 * (γ : ℝ) * eInvSqA * vd := by
    have hTermB : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ,
        (L ^ 2 / 2) * ∫ ω, wgtLocal C AInter r x y ω *
          ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P ≤
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (2 * eInvSqA * vd)) +
        (L ^ 2 / 2) * (3 * ∫ ω, wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ,
          intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r j x ω + μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ
            gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2
          ∂P) +
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) *
          (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
            (k : ℝ) * (σ ^ 2 / B)))) :=
      fun x hx y k hk ↦ (mul_le_mul_of_nonneg_left
        (local_pointwise_diff_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp
          hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r k (Finset.mem_range.mp hk) hx
          o y₀ y hAIntraNE heInvAo heInvSqAo heInvSqA0 heInvSqA_prev)
        (by positivity)).trans_eq (by ring)
    have hRaw := Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.univ)
      fun y _ ↦ Finset.sum_le_sum (s := Finset.range γ) fun k hk ↦ hTermB x hx y k hk
    simp_rw [Finset.sum_add_distrib] at hRaw
    have hWgtInt : ∀ x (y : Device), Integrable (wgtLocal C AInter r x y) P := fun x y ↦
      Integrable.of_bound (wgtLocal_measurable C AIntra AInter r x y hMeas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (wgtLocal_bdd C AInter r x y ω).1]
          exact (wgtLocal_bdd C AInter r x y ω).2)
    have hSumWgt : ∑ x ∈ C, ∑ y : Device, ∫ ω, wgtLocal C AInter r x y ω ∂P = 1 := by
      rw [Finset.sum_congr rfl fun x _ ↦ (integral_finsetSum Finset.univ fun y _ ↦
        hWgtInt x y).symm,
        ← integral_finsetSum C fun x _ ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
          hWgtInt x y,
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
          sum_wgtLocal_eq_one C AInter hC r hAInterNE ω),
        integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hTerm1 : ∑ x ∈ C, ∑ y : Device, ∑ _k ∈ Finset.range γ,
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (2 * eInvSqA * vd)) =
        2 * L ^ 2 * (γ : ℝ) * eInvSqA * vd := by
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      have hS1 : ∑ x ∈ C, ∑ y : Device, (γ : ℝ) * ((L ^ 2 / 2) *
          ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (2 * eInvSqA * vd))) =
          (2 * L ^ 2 * (γ : ℝ) * eInvSqA * vd) *
            ∑ x ∈ C, ∑ y : Device, ∫ ω, wgtLocal C AInter r x y ω ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hS1, hSumWgt, mul_one]
    have hTerm3 : ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
        (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) *
          (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
            (k : ℝ) * (σ ^ 2 / B)))) =
        L ^ 2 * μ ^ 2 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
        L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) := by
      have hK : ∀ x (y : Device), ∑ k ∈ Finset.range γ, (L ^ 2 / 2) *
          ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) *
            (μ ^ 2 * ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
              (k : ℝ) * (σ ^ 2 / B)))) =
          (∫ ω, wgtLocal C AInter r x y ω ∂P) * (L ^ 2 * μ ^ 2 * ((τ : ℝ) * (γ : ℝ) *
            ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
            ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B))) := fun x y ↦ by
        rw [show (fun k : ℕ ↦ (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (μ ^ 2 *
            ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) + (k : ℝ) * (σ ^ 2 / B)))))
            = fun k : ℕ ↦ (L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (μ ^ 2 *
              ((τ : ℝ) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo))))) +
              ((L ^ 2 / 2) * ((2 * ∫ ω, wgtLocal C AInter r x y ω ∂P) * (μ ^ 2 * (σ ^ 2 / B)))) *
              (k : ℝ) from funext fun _ ↦ by ring,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, sum_range_natCast' γ]
        ring
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hK x y,
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul], ← Finset.sum_mul, hSumWgt,
        one_mul]
      ring
    have hDriftInt : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ, Integrable (fun ω ↦
        wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
          μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
            εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2) P := fun x _ y k hk ↦
      integrable_bdd_mul_nonneg' (wgtLocal_measurable C AIntra AInter r x y hMeas)
        (wgtLocal_bdd C AInter r x y)
        (((memLp_finset_sum_fun' (Finset.range τ) fun j hj ↦ (memLp_intraStepGradDrift C μ τ γ
          gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas
          hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra
          hErrUInter hErrDInter r j (Finset.mem_range.mp hj).le x).1).const_smul μ |>.add
          ((memLp_finset_sum_fun' (Finset.range k) fun m hm ↦ memLp_grad_comp hLip
            (hReg.2.2.1 m ((Finset.mem_range.mp hm).le.trans (Finset.mem_range.mp hk).le) x
              y).memLp).const_smul μ)).integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
    have hTerm2 : ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
        (L ^ 2 / 2) * (3 * ∫ ω, wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ,
          intraStepGradDrift C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r j x ω +
          μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
            εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2 ∂P) ≤
        3 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
        (3 / 2) * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P := by
      have hPull : ∀ f : Cluster → Device → ℕ → ℝ, ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
          (L ^ 2 / 2) * (3 * f x y k) =
          (L ^ 2 / 2) * (3 * ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ, f x y k) := fun f ↦ by
        rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.mul_sum, ← Finset.mul_sum],
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum],
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hPull,
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦
          (integral_finsetSum (Finset.range γ) fun k hk ↦ hDriftInt x hx y k hk).symm,
        Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum Finset.univ fun y _ ↦
          integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ hDriftInt x hx y k hk).symm,
        ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
          integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ hDriftInt x hx y k hk]
      have hPtLe : ∀ ω, ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
          wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF
            gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω +
            μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
              εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2 ≤
          2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * gIntra ω +
          μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * gLocal ω := fun ω ↦ by
        have hTwo : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ,
            wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ
              gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω
              + μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra
              ξLocal εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2 ≤
            wgtLocal C AInter r x y ω * (2 * μ ^ 2 * (τ : ℝ) * ∑ j ∈ Finset.range τ,
              ((AIntra r j x ω).card : ℝ)⁻¹ * ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ γ
                gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x y'
                ω)‖ ^ 2) +
            wgtLocal C AInter r x y ω * (2 * μ ^ 2 * ((k : ℝ) * ∑ m ∈ Finset.range k,
              ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r m x y ω)‖ ^ 2)) := by
          intro x hx y k hk
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (wgtLocal_bdd C AInter r x y ω).1
          have hSq2 : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
            fun u v ↦ by linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]
          refine (hSq2 _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            have hIntraNorm : ‖∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ gradF gLoc AIntra
                AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x ω‖ ^ 2 ≤
                (τ : ℝ) * ∑ j ∈ Finset.range τ, ((AIntra r j x ω).card : ℝ)⁻¹ *
                  ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra
                    ξLocal εuIntra εdIntra εuInter εdInter wInit r j x y' ω)‖ ^ 2 := by
              refine (norm_finset_sum_sq_le' (Finset.range τ) _).trans ?_
              rw [Finset.card_range]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
                (Nat.cast_nonneg _)
              rw [intraStepGradDrift_apply, intraClusterGradAvg_apply]
              exact norm_avg_sq_le' (hAIntraNE j (Finset.mem_range.mp hj) x hx ω) _
            calc 2 * (μ ^ 2 * ‖∑ j ∈ Finset.range τ, _‖ ^ 2)
              _ ≤ 2 * (μ ^ 2 * ((τ : ℝ) * _)) := by gcongr
              _ = _ := by ring
          · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
            have hLocNorm := norm_finset_sum_sq_le' (Finset.range k) fun m ↦
              gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
                εdInter wInit r m x y ω)
            rw [Finset.card_range] at hLocNorm
            calc 2 * (μ ^ 2 * ‖∑ m ∈ Finset.range k, _‖ ^ 2)
              _ ≤ 2 * (μ ^ 2 * ((k : ℝ) * _)) := by gcongr
              _ = _ := by ring
        refine (Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.univ)
          fun y _ ↦ Finset.sum_le_sum (s := Finset.range γ) fun k hk ↦ hTwo x hx y k hk).trans ?_
        simp_rw [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · have h1 : ∀ x ∈ C, ∀ y : Device, ∑ _k ∈ Finset.range γ, wgtLocal C AInter r x y ω *
              (2 * μ ^ 2 * (τ : ℝ) * ∑ j ∈ Finset.range τ, ((AIntra r j x ω).card : ℝ)⁻¹ *
                ∑ y' ∈ AIntra r j x ω, ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal
                  εuIntra εdIntra εuInter εdInter wInit r j x y' ω)‖ ^ 2) =
              wgtLocal C AInter r x y ω * (2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) *
                ∑ j ∈ Finset.range τ, ((AIntra r j x ω).card : ℝ)⁻¹ * ∑ y' ∈ AIntra r j x ω,
                  ‖gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
                    εuInter εdInter wInit r j x y' ω)‖ ^ 2) := fun x _ y ↦ by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          have hY : ∀ x ∈ C, ∑ y : Device, wgtLocal C AInter r x y ω =
              (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ *
                ((AInter r x ω).card : ℝ) := fun x _ ↦ by
            simp_rw [wgtLocal, ← Finset.mul_sum, sum_univ_finsetInd_eq_card]
          rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ h1 x hx y,
            Finset.sum_congr rfl fun x hx ↦ by rw [← Finset.sum_mul, hY x hx]]
          dsimp only [gIntra]
          rw [roundIntraGradNormSq_apply, Finset.mul_sum, Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
          ring
        · have hSumK : ∀ x ∈ C, ∀ y : Device,
              ∑ k ∈ Finset.range γ, wgtLocal C AInter r x y ω * (2 * μ ^ 2 * ((k : ℝ) *
                ∑ m ∈ Finset.range k, ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
                  εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2)) ≤
              wgtLocal C AInter r x y ω * (2 * μ ^ 2 * (((γ : ℝ) * ((γ : ℝ) - 1) / 2) *
                ∑ m ∈ Finset.range γ, ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
                  εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2)) := fun x _ y ↦ by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (wgtLocal_bdd C AInter r x y ω).1
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_mul_range_sum_le' γ fun _ _ ↦ sq_nonneg _)
              (by positivity)
          refine (Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.univ)
            fun y _ ↦ hSumK x hx y).trans ?_
          dsimp only [gLocal]
          rw [roundLocalGradNormSq_apply, Finset.mul_sum, Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)
          rw [sum_mem_eq_univ_finsetInd (AInter r x ω), Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [smul_eq_mul]
          dsimp only [wgtLocal]; ring
      have hIntI := hIReg.2.2.const_mul (2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ))
      have hIntL := hLReg.2.2.const_mul (μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1))
      have hSumInt : Integrable (fun ω ↦ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * gIntra ω +
          μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * gLocal ω) P := hIntI.add hIntL
      have hMono := integral_mono (integrable_finset_sum_fun' C fun x hx ↦
          integrable_finset_sum_fun' Finset.univ fun y _ ↦
            integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ hDriftInt x hx y k hk)
        hSumInt hPtLe
      have hMono' : ∫ ω, ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
            wgtLocal C AInter r x y ω * ‖μ • ∑ j ∈ Finset.range τ, intraStepGradDrift C μ τ γ
              gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r j x
              ω + μ • ∑ m ∈ Finset.range k, gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra
              ξLocal εuIntra εdIntra εuInter εdInter wInit r m x y ω)‖ ^ 2 ∂P ≤
          2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
            μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P := by
        calc _
          _ ≤ ∫ ω, 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * gIntra ω +
                μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * gLocal ω ∂P := hMono
          _ = ∫ ω, 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * gIntra ω ∂P +
                ∫ ω, μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * gLocal ω ∂P := integral_add hIntI hIntL
          _ = 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
                μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P := by
              rw [integral_const_mul, integral_const_mul]
      calc (L ^ 2 / 2) * (3 * _)
        _ ≤ (L ^ 2 / 2) * (3 * (2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
              μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P)) := by gcongr
        _ = 3 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
              (3 / 2) * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P := by ring
    have hLhsEq : (L ^ 2 / 2) * ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
        ∫ ω, wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter
          ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P =
        ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ, (L ^ 2 / 2) *
          ∫ ω, wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter
            ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hLhsEq]
    linarith [hRaw, hTerm1, hTerm2, hTerm3]
  have hRHS := Finset.sum_le_sum (s := C) fun x hx ↦ Finset.sum_le_sum (s := Finset.univ)
    fun y _ ↦ Finset.sum_le_sum (s := Finset.range γ) fun k hk ↦ hStepMono x hx y k hk
  have hSplit : ∀ x ∈ C, ∀ y : Device, ∀ k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r k x y ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω - trajLocal C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2)
      ∂P =
      (-(1 / 2 : ℝ) * ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
        (1 / 2 : ℝ) * ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra
          AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 ∂P) +
      (L ^ 2 / 2) * ∫ ω, wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra
        AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2 ∂P :=
    fun x _ y k hk ↦ by
      have hwgtM := wgtLocal_measurable C AIntra AInter r x y hMeas
      have hwgtB := wgtLocal_bdd C AInter r x y
      have hgkLp : MemLp (fun ω ↦ gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
          εdIntra εuInter εdInter wInit r k x y ω)) 2 P :=
        memLp_grad_comp hLip (hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).memLp
      have hA : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2) P :=
        integrable_bdd_mul_nonneg' hwgtM hwgtB (hwGradLp.integrable_norm_pow (by norm_num))
          (fun _ ↦ sq_nonneg _)
      have hB' : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2) P :=
        integrable_bdd_mul_nonneg' hwgtM hwgtB (hgkLp.integrable_norm_pow (by norm_num))
          (fun _ ↦ sq_nonneg _)
      have hC' : Integrable (fun ω ↦ wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ
          gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2)
          P := integrable_bdd_mul_nonneg' hwgtM hwgtB (((hReg.1 o y₀).memLp.sub
        (hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).memLp).integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
      have hA' : Integrable (fun ω ↦ -(1 / 2 : ℝ) * (wgtLocal C AInter r x y ω *
          ‖gradF (w r o y₀ ω)‖ ^ 2)) P := hA.const_mul (-(1 / 2 : ℝ))
      have hB'' : Integrable (fun ω ↦ (1 / 2 : ℝ) * (wgtLocal C AInter r x y ω *
          ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r k x y ω)‖ ^ 2)) P := hB'.const_mul (1 / 2 : ℝ)
      have hC'' : Integrable (fun ω ↦ (L ^ 2 / 2) * (wgtLocal C AInter r x y ω *
          ‖w r o y₀ ω - trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
            εdInter wInit r k x y ω‖ ^ 2)) P := hC'.const_mul (L ^ 2 / 2)
      calc ∫ ω, wgtLocal C AInter r x y ω * (-(1 / 2 : ℝ) * ‖gradF (w r o y₀ ω)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
              εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 + (L ^ 2 / 2) * ‖w r o y₀ ω -
              trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
              wInit r k x y ω‖ ^ 2) ∂P
        _ = ∫ ω, (-(1 / 2 : ℝ) * (wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2) -
              (1 / 2 : ℝ) * (wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra
                AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2)) +
              (L ^ 2 / 2) * (wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc
                AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2)
              ∂P := integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = ∫ ω, (-(1 / 2 : ℝ) * (wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2) -
              (1 / 2 : ℝ) * (wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra
                AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2)) ∂P +
              ∫ ω, (L ^ 2 / 2) * (wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc
                AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2)
              ∂P := integral_add (hA'.sub hB'') hC''
        _ = (-(1 / 2 : ℝ) * ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
              (1 / 2 : ℝ) * ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc
                AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2
                ∂P) +
              (L ^ 2 / 2) * ∫ ω, wgtLocal C AInter r x y ω * ‖w r o y₀ ω - trajLocal C μ τ γ gLoc
                AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω‖ ^ 2
                ∂P := by
            rw [integral_sub hA' hB'', integral_const_mul, integral_const_mul, integral_const_mul]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl
    fun k hk ↦ hSplit x hx y k hk] at hRHS
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hRHS
  have hGradW : ∑ x ∈ C, ∑ y : Device, ∑ _k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P =
      (γ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P := by
    have hIntW : ∀ x (y : Device), Integrable (fun ω ↦
        wgtLocal C AInter r x y ω * ‖gradF (w r o y₀ ω)‖ ^ 2) P := fun x y ↦
      integrable_bdd_mul_nonneg' (wgtLocal_measurable C AIntra AInter r x y hMeas)
        (wgtLocal_bdd C AInter r x y) (hwGradLp.integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul],
      Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum],
      ← Finset.mul_sum,
      Finset.sum_congr rfl fun x _ ↦ (integral_finsetSum Finset.univ fun y _ ↦ hIntW x y).symm,
      ← integral_finsetSum C fun x _ ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦ hIntW x y,
      integral_congr_ae (g := fun ω ↦ ‖gradF (w r o y₀ ω)‖ ^ 2) (Filter.Eventually.of_forall
        fun ω ↦ by simp_rw [← Finset.sum_mul, sum_wgtLocal_eq_one C AInter hC r hAInterNE ω,
          one_mul])]
  have hGradL : ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2 ∂P =
      ∫ ω, gLocal ω ∂P := by
    have hIntL : ∀ x (y : Device), ∀ k ∈ Finset.range γ, Integrable (fun ω ↦
        wgtLocal C AInter r x y ω * ‖gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
          εuIntra εdIntra εuInter εdInter wInit r k x y ω)‖ ^ 2) P := fun x y k hk ↦
      integrable_bdd_mul_nonneg' (wgtLocal_measurable C AIntra AInter r x y hMeas)
        (wgtLocal_bdd C AInter r x y)
        ((memLp_grad_comp hLip
          (hReg.2.2.1 k (Finset.mem_range.mp hk).le x y).memLp).integrable_norm_pow (by norm_num))
        (fun _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        (integral_finsetSum (Finset.range γ) fun k hk ↦ hIntL x y k hk).symm,
      Finset.sum_congr rfl fun x _ ↦ (integral_finsetSum Finset.univ fun y _ ↦
        integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ hIntL x y k hk).symm,
      ← integral_finsetSum C fun x _ ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
        integrable_finset_sum_fun' (Finset.range γ) fun k hk ↦ hIntL x y k hk]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [gLocal]
    rw [roundLocalGradNormSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_mem_eq_univ_finsetInd (AInter r x ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [wgtLocal]; ring
  rw [hGradW, hGradL] at hRHS
  have hSumStep : ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
      ∫ ω, wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc
        AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫) ∂P ≤
      (-(1 / 2 : ℝ) * ((γ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P) -
        (1 / 2 : ℝ) * ∫ ω, gLocal ω ∂P) +
      (3 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
        (3 / 2) * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
        L ^ 2 * μ ^ 2 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
        L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
        2 * L ^ 2 * (γ : ℝ) * eInvSqA * vd) :=
    hRHS.trans (add_le_add le_rfl hDiffSum)
  calc -μ * ∫ ω, ⟪gradF (w r o y₀ ω), dLocal ω⟫ ∂P
    _ = μ * ∑ x ∈ C, ∑ y : Device, ∑ k ∈ Finset.range γ,
          ∫ ω, wgtLocal C AInter r x y ω * (-⟪gradF (w r o y₀ ω), gradF (trajLocal C μ τ γ gLoc
            AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r k x y ω)⟫)
            ∂P := hInnerEq
    _ ≤ μ * ((-(1 / 2 : ℝ) * ((γ : ℝ) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P) -
          (1 / 2 : ℝ) * ∫ ω, gLocal ω ∂P) +
        (3 * L ^ 2 * μ ^ 2 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
          (3 / 2) * L ^ 2 * μ ^ 2 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
          L ^ 2 * μ ^ 2 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
          L ^ 2 * μ ^ 2 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
          2 * L ^ 2 * (γ : ℝ) * eInvSqA * vd)) :=
        mul_le_mul_of_nonneg_left hSumStep hμ0
    _ = -(μ * (γ : ℝ) / 2) * ∫ ω, ‖gradF (w r o y₀ ω)‖ ^ 2 ∂P -
        (μ / 2) * ∫ ω, gLocal ω ∂P +
        3 * L ^ 2 * μ ^ 3 * (τ : ℝ) * (γ : ℝ) * ∫ ω, gIntra ω ∂P +
        (3 / 2) * L ^ 2 * μ ^ 3 * (γ : ℝ) * ((γ : ℝ) - 1) * ∫ ω, gLocal ω ∂P +
        L ^ 2 * μ ^ 3 * ((τ : ℝ) * (γ : ℝ)) * ((σ ^ 2 / B) * eInvAo + eInvSqAo * (vuo + vdo)) +
        L ^ 2 * μ ^ 3 * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) * (σ ^ 2 / B) +
        2 * L ^ 2 * μ * (γ : ℝ) * eInvSqA * vd := by ring

end WithHypotheses

end LocalDriftBounds

end Papers.arxiv_2211_16162
