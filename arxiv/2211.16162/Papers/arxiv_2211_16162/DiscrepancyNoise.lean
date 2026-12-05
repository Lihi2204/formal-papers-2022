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

public import Papers.arxiv_2211_16162.RoundBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Reference-Device Discrepancy Regularity, Orthogonality, and Second-Moment Bounds

Regularity, chronological adaptivity, pre-downlink gradient orthogonality, and $L^2$ bounds for
the previous-round reference-device discrepancy `roundPrevDisc` and pairwise reference-device
differences in noisy `MultiAirFed` under standard Lean axioms.

Main declarations:
* `Papers.«arxiv-2211.16162».roundPrevDisc`, `roundPrevDisc_def`, `roundPrevDisc_apply`,
  `roundPrevDisc_zero`
* `Papers.«arxiv-2211.16162».memLp_roundPrevDisc`, `adaptedBefore_roundPrevDisc`,
  `disc_orth_and_sq_bound`
* `Papers.«arxiv-2211.16162».roundRefDiffSlots`, `round_ref_diff_sq_bound`,
  `round_ref_diff_mul_bound`

Source: `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
`\label{diffnorm}`, `\label{RHS1}`, `\label{2RHS21}`). See `README.md#formalization-notes` for
notes on inter-round reference-device discrepancy cross-terms and factor-of-2 Young bounds.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

/-! ### Previous-Round Reference-Device Discrepancy -/

section DiscrepancyDef
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Previous-round reference-device discrepancy average
`(1 / |AInter r|) ∑_{x ∈ C} ∑_{y ∈ AInter r x} (w(r, x, y) - w(r, o, y₀))`. -/
noncomputable def roundPrevDisc (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit
  (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
    ∑ x ∈ C, ∑ y ∈ AInter r x ω, (w r x y ω - w r o y₀ ω)

theorem roundPrevDisc_def (r : ℕ) (o : Cluster) (y₀ : Device) :
    roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r o y₀ = fun ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ∑ y ∈ AInter r x ω,
          (stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r x y ω -
          stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r o y₀ ω) := by rfl

@[simp]
theorem roundPrevDisc_apply (r : ℕ) (o : Cluster) (y₀ : Device) (ω : Ω) :
    roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r o y₀ ω =
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ∑ y ∈ AInter r x ω,
          (stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r x y ω -
          stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r o y₀ ω) := by rfl

@[simp]
theorem roundPrevDisc_zero (o : Cluster) (y₀ : Device) :
    roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit 0 o y₀ = 0 := by
  funext ω; change _ = (0 : EuclideanSpace ℝ (Fin d))
  simp [roundPrevDisc_apply, stochasticMultiAirFed_apply]

private theorem roundPrevDisc_eq_univ [Fintype Device] (r : ℕ) (o : Cluster) (y₀ : Device) :
    roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r o y₀ = fun ω ↦
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ •
        ∑ x ∈ C, ∑ y : Device, finsetInd y (AInter r x ω) •
          (stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r x y ω -
          stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
            εuInter εdInter wInit r o y₀ ω) :=
  funext fun ω ↦ by
    simp only [roundPrevDisc_apply]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ sum_mem_eq_univ_finsetInd _ _

end DiscrepancyDef

private theorem abs_inv_nat_le_one (n : ℕ) : |((n : ℝ)⁻¹)| ≤ 1 := by
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _

private theorem measurable_finsetInd_apply {Cluster : Type u₁} {Device : Type u₂}
    (x : Cluster) (y : Device) :
    Measurable fun A : Cluster → Finset Device ↦ finsetInd y (A x) :=
  (measurable_finsetInd y).comp (measurable_pi_apply x)

private theorem measurable_aInter {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {AIntra : ℕ → ℕ → Cluster → Ω → Finset Device} {AInter : ℕ → Cluster → Ω → Finset Device}
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) (r : ℕ) :
    Measurable fun ω x ↦ AInter r x ω := by
  rw [show (fun ω x ↦ AInter r x ω) = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ)
      AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aInter r) ω).down from
    funext fun ω ↦ congrArg ULift.down (multiAirFedPrimitiveDraw_aInter ..).symm]
  exact measurable_down.comp (hMeas (.aInter r))

section SharedBounds
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

private noncomputable def cDisc (s r : ℕ) (o : Cluster) (y₀ : Device) (x : Cluster)
    (y : Device) (ω : Ω) : ℝ :=
  by classical exact (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹ *
    ((totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * finsetInd y (AInter r x ω) -
      if x = o ∧ y = y₀ then 1 else 0)

omit [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω] P in
private theorem round_succ_diff_eq (s : ℕ) (x o : Cluster) (y y₀ : Device) (ω : Ω) :
    stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit (s + 1) x y ω -
      stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit (s + 1) o y₀ ω =
      (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹ •
        (εdInter s x y ω - εdInter s o y₀ ω) := by
  rw [stochasticMultiAirFed_succ_eq_trajPreRef_add, stochasticMultiAirFed_succ_eq_trajPreRef_add,
    add_sub_add_left_eq_sub, smul_sub]

omit [Finite Device] [MeasurableSpace Ξ] [MeasurableSpace Ω] in
private theorem roundPrevDisc_succ_eq_sum [Fintype Device] (hC : C.Nonempty) (s : ℕ) {o : Cluster}
    (ho : o ∈ C) (y₀ : Device) (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter (s + 1) x ω).Nonempty)
    (ω : Ω) :
    roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit (s + 1) o y₀ ω =
      ∑ x ∈ C, ∑ y : Device, cDisc C AInter s (s + 1) o y₀ x y ω •
        slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit (.errDInter s x y) ω := by
  classical
  let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter wInit
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let N0 : ℝ := totalActiveDevices C (fun x' ↦ AInter s x' ω)
  let N1 : ℝ := totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω)
  have hNne : N1 ≠ 0 :=
    (Nat.cast_pos.mpr (totalActiveDevices_pos_of_nonempty hC (hAInterNE · · ω))).ne'
  have hSum1 : ∑ x ∈ C, ∑ y : Device, N1⁻¹ * finsetInd y (AInter (s + 1) x ω) = 1 := by
    simp_rw [← Finset.mul_sum, sum_univ_finsetInd_eq_card]
    rw [show ∑ x ∈ C, ((AInter (s + 1) x ω).card : ℝ) = N1 by simp [N1, totalActiveDevices_apply],
      inv_mul_cancel₀ hNne]
  have hDiff : ∀ x y, N1⁻¹ • (finsetInd y (AInter (s + 1) x ω) • (w (s + 1) x y ω -
      w (s + 1) o y₀ ω)) = (N0⁻¹ * (N1⁻¹ * finsetInd y (AInter (s + 1) x ω))) •
        nv (.errDInter s x y) ω - (N0⁻¹ * (N1⁻¹ * finsetInd y (AInter (s + 1) x ω))) •
          nv (.errDInter s o y₀) ω := fun x y ↦ by
    dsimp only [w, nv, N0]
    rw [round_succ_diff_eq, ← slotNoiseVal_errDInter C μ τ γ gradF gLoc AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter wInit s x y, ← slotNoiseVal_errDInter C μ τ γ gradF
      gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit s o y₀]
    simp only [smul_sub, smul_smul]; ring_nf
  rw [roundPrevDisc_apply, Finset.smul_sum,
    Finset.sum_congr rfl fun x _ ↦ by rw [sum_mem_eq_univ_finsetInd, Finset.smul_sum],
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hDiff x y]
  simp_rw [Finset.sum_sub_distrib]
  have hRefSum : (∑ x ∈ C, ∑ y : Device,
      (N0⁻¹ * (N1⁻¹ * finsetInd y (AInter (s + 1) x ω))) • nv (.errDInter s o y₀) ω) =
      ∑ x ∈ C, ∑ y : Device,
        (N0⁻¹ * (if x = o ∧ y = y₀ then (1 : ℝ) else 0)) • nv (.errDInter s x y) ω := by
    have hL : (∑ x ∈ C, ∑ y : Device,
        (N0⁻¹ * (N1⁻¹ * finsetInd y (AInter (s + 1) x ω))) • nv (.errDInter s o y₀) ω) =
        (∑ x ∈ C, ∑ y : Device, N1⁻¹ * finsetInd y (AInter (s + 1) x ω)) •
          (N0⁻¹ • nv (.errDInter s o y₀) ω) := by
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_smul, mul_comm (N1⁻¹ * finsetInd y (AInter (s + 1) x ω)) N0⁻¹]
    rw [hL, hSum1, one_smul, eq_comm]
    trans ∑ x ∈ C, if x = o then N0⁻¹ • nv (.errDInter s o y₀) ω else 0
    · exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxo : x = o <;> simp [hxo]
    · simp [ho]
  rw [hRefSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by simp only [cDisc, N0, N1, mul_sub, sub_smul]; rfl

omit [Finite Device] in
private theorem cDisc_sq_sum_le [Fintype Device] {eInvA eInvSqA vd : ℝ} (hC : C.Nonempty)
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s))
    (hVd : 0 ≤ vd) (s : ℕ) {o : Cluster} (ho : o ∈ C) (y₀ : Device)
    (hAInterNE : ∀ r' ≤ s + 1, ∀ x ∈ C, ∀ ω, (AInter r' x ω).Nonempty)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter (s + 1) x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heInvSqA : ∫ ω, ((totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqA)
    (hcBdd : ∀ x ∈ C, ∀ y ω, |cDisc C AInter s (s + 1) o y₀ x y ω| ≤ 2) :
    ∑ x ∈ C, ∑ y : Device, vd * ∫ ω, (cDisc C AInter s (s + 1) o y₀ x y ω) ^ 2 ∂P ≤
      (eInvA + 1) * eInvSqA * vd := by
  classical
  have hmInv := measurable_inv_totalActiveDevices (Device := Device) C
  have hmInvSq : Measurable fun A : Cluster → Finset Device ↦
      ((totalActiveDevices C A : ℝ) ^ 2)⁻¹ := by
    simp_rw [← inv_pow]; exact hmInv.pow_const 2
  have hNs := measurable_aInter hMeas s; have hNr := measurable_aInter hMeas (s + 1)
  have hIntC : ∀ x ∈ C, ∀ y : Device,
      Integrable (fun ω ↦ (cDisc C AInter s (s + 1) o y₀ x y ω) ^ 2) P := fun x hx y ↦
    Integrable.of_bound ((((hmInv.comp hNs).mul (((hmInv.comp hNr).mul
      ((measurable_finsetInd_apply x y).comp hNr)).sub measurable_const)).pow_const
      2).aestronglyMeasurable) 4 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcBdd x hx y ω) 2
        rw [sq_abs] at hsq; linarith)
  have hPtSum : ∀ ω, ∑ x ∈ C, ∑ y : Device, (cDisc C AInter s (s + 1) o y₀ x y ω) ^ 2 ≤
      ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹ *
        (1 + (totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹) := fun ω ↦ by
    let N0 : ℝ := totalActiveDevices C (fun x' ↦ AInter s x' ω)
    let N1 : ℝ := totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω)
    have hN1_0 : 0 ≤ N1⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hNne : N1 ≠ 0 := (Nat.cast_pos.mpr
      (totalActiveDevices_pos_of_nonempty hC (hAInterNE (s + 1) le_rfl · · ω))).ne'
    have hPsum : ∑ x ∈ C, ∑ y : Device, (N1⁻¹ * finsetInd y (AInter (s + 1) x ω)) ^ 2 = N1⁻¹ := by
      simp_rw [mul_pow, inv_pow, finsetInd_sq, ← Finset.mul_sum, sum_univ_finsetInd_eq_card]
      rw [show ∑ x ∈ C, ((AInter (s + 1) x ω).card : ℝ) = N1 by
        simp [N1, totalActiveDevices_apply]]
      field_simp [hNne]
    have hEach : ∀ x ∈ C, ∀ y : Device, (N1⁻¹ * finsetInd y (AInter (s + 1) x ω) -
          if x = o ∧ y = y₀ then 1 else 0) ^ 2 ≤
        (N1⁻¹ * finsetInd y (AInter (s + 1) x ω)) ^ 2 + if x = o ∧ y = y₀ then 1 else 0 := by
      intro x _ y; split_ifs with hxy
      · nlinarith [mul_nonneg hN1_0 (finsetInd_nonneg y (AInter (s + 1) x ω))]
      · simp
    have hIteSum : ∑ x ∈ C, ∑ y : Device, (if x = o ∧ y = y₀ then (1 : ℝ) else 0) = 1 := by
      trans ∑ x ∈ C, if x = o then (1 : ℝ) else 0
      · exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxo : x = o <;> simp [hxo]
      · simp [ho]
    have hSumLe := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := C) fun x hx ↦
      Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hEach x hx y) (inv_nonneg.mpr (sq_nonneg N0))
    simp_rw [Finset.sum_add_distrib, hPsum, hIteSum, add_comm] at hSumLe
    simpa only [cDisc, N0, N1, mul_pow, inv_pow, ← Finset.mul_sum] using hSumLe
  have hMulInt : Integrable (fun ω ↦
      ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹ *
        (1 + (totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹)) P :=
    Integrable.of_bound (((hmInvSq.comp hNs).mul
      (measurable_const.add (hmInv.comp hNr))).aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by positivity))]
        have h1 : ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹ ≤ 1 := by
          rw [← inv_pow]
          exact pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nat_le_one _)
        nlinarith [inv_nat_le_one (totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω)),
          inv_nonneg.mpr (sq_nonneg (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ))])
  have hFac := integral_mul_slots_eq_mul hind hMeas (by simp : (MultiAirFedSlot.aInter s :
      MultiAirFedSlot Cluster Device) ≠ .aInter (s + 1)) (hmInvSq.comp measurable_down)
    ((measurable_const (a := (1 : ℝ))).add (hmInv.comp measurable_down))
  simp only [Pi.add_apply, Function.comp_def, multiAirFedPrimitiveDraw_aInter] at hFac
  have hInvInt : Integrable (fun ω ↦
      (totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹) P :=
    Integrable.of_bound ((hmInv.comp hNr).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_nat_le_one _)
  rw [integral_add (integrable_const 1) hInvInt, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hFac
  have hLe1 := (integral_mono (integrable_finset_sum_fun' C fun x hx ↦
    integrable_finset_sum_fun' Finset.univ fun y _ ↦ hIntC x hx y) hMulInt hPtSum).trans_eq hFac
  rw [show (∑ x ∈ C, ∑ y : Device, vd * ∫ ω, (cDisc C AInter s (s + 1) o y₀ x y ω) ^ 2 ∂P) =
      vd * ∫ ω, ∑ x ∈ C, ∑ y : Device, (cDisc C AInter s (s + 1) o y₀ x y ω) ^ 2 ∂P by
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl fun x hx ↦ (integral_finsetSum Finset.univ fun y _ ↦
      hIntC x hx y).symm, ← integral_finsetSum C fun x hx ↦ integrable_finset_sum_fun'
        Finset.univ fun y _ ↦ hIntC x hx y]]
  have hSumInv : 1 + ∫ ω, (totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹ ∂P ≤
      eInvA + 1 := by linarith
  exact (mul_le_mul_of_nonneg_left (hLe1.trans ((mul_le_mul heInvSqA hSumInv
    (add_nonneg zero_le_one (integral_nonneg fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)))
    ((integral_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)).trans heInvSqA)).trans_eq
    (mul_comm _ _))) hVd).trans_eq (by ring)

variable {L σ B vuo vdo vu vd : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {μΞ : Cluster → Device → Measure Ξ}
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
/-- Square-integrability of `roundPrevDisc` under trajectory regularity. -/
theorem memLp_roundPrevDisc [Finite Cluster] (r : ℕ) (o : Cluster) (y₀ : Device) :
    MemLp (roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r o y₀) 2 P := by
  classical let _instC := Fintype.ofFinite Cluster; let _instD := Fintype.ofFinite Device
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hA := measurable_aInter hMeas r
  rw [roundPrevDisc_eq_univ]
  exact memLp_bdd_smul' ((measurable_inv_totalActiveDevices C).comp hA)
    (fun _ ↦ abs_inv_nat_le_one _)
    (memLp_finset_sum_fun' C fun x _ ↦ memLp_finset_sum_fun' Finset.univ fun y _ ↦
      memLp_bdd_smul' ((measurable_finsetInd_apply x y).comp hA)
        (fun _ ↦ abs_finsetInd_le_one y _) ((hReg.1 x y).memLp.sub (hReg.1 o y₀).memLp))

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Chronological adaptivity of `roundPrevDisc` before timestamp `r * (2 * τ + γ + 3)` (allowing
active-set slots). -/
theorem adaptedBefore_roundPrevDisc [Finite Cluster] (r : ℕ) (o : Cluster) (y₀ : Device) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ (r * (2 * τ + γ + 3)) true
      (roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r o y₀) := by
  classical let _instC := Fintype.ofFinite Cluster; let _instD := Fintype.ofFinite Device
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  have hA := adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter τ γ r (r * (2 * τ + γ + 3))
  rw [roundPrevDisc_eq_univ]
  exact adaptedBefore_comp₂ continuous_smul.measurable
    (adaptedBefore_comp (measurable_inv_totalActiveDevices C) hA)
    (adaptedBefore_finset_sum C fun a _ ↦ adaptedBefore_finset_sum Finset.univ fun y _ ↦
      adaptedBefore_comp₂ continuous_smul.measurable
        (adaptedBefore_comp (measurable_finsetInd_apply a y) hA)
        (adaptedBefore_comp₂ continuous_sub.measurable
          (hReg.1 a y).adaptedBefore.allowTrue (hReg.1 o y₀).adaptedBefore.allowTrue))

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Second-moment bound `E[‖disc‖²] ≤ (eInvA + 1) * eInvSqA * vd` and reference-gradient inner
product bound `E[⟨∇F(w_r), disc⟩] ≤ (L/2) * eInvSqA * vd + (L/2) * (eInvA + 1) * eInvSqA * vd`.
-/
theorem disc_orth_and_sq_bound [Finite Cluster] {eInvA eInvSqA : ℝ} (hC : C.Nonempty)
    (r : ℕ) {o : Cluster} (ho : o ∈ C) (y₀ : Device)
    (hAInterNE : ∀ s ≤ r, ∀ x ∈ C, ∀ ω, (AInter s x ω).Nonempty)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heInvSqA : ∀ s ≤ r, ∫ ω, ((totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ) ^ 2)⁻¹ ∂P ≤
      eInvSqA) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let disc := roundPrevDisc C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r o y₀
    ∫ ω, ‖disc ω‖ ^ 2 ∂P ≤ (eInvA + 1) * eInvSqA * vd ∧
      ∫ ω, ⟪gradF (w r o y₀ ω), disc ω⟫ ∂P ≤
        (L / 2) * eInvSqA * vd + (L / 2) * (eInvA + 1) * eInvSqA * vd := by
  classical
  let _instC := Fintype.ofFinite Cluster; let _instD := Fintype.ofFinite Device
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro w disc
  rcases r with _ | s
  · have hL : 0 ≤ L := hLip.nonneg
    have heInvA0 : 0 ≤ eInvA :=
      (integral_nonneg fun ω ↦ inv_nonneg.mpr (Nat.cast_nonneg _)).trans heInvA
    have heInvSqA0 : 0 ≤ eInvSqA :=
      (integral_nonneg fun ω ↦ inv_nonneg.mpr (sq_nonneg _)).trans (heInvSqA 0 le_rfl)
    simp_rw [disc, roundPrevDisc_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      inner_zero_right, integral_zero]
    exact ⟨by positivity, by positivity⟩
  · let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let I := (C ×ˢ (Finset.univ : Finset Device)).image
      fun p : Cluster × Device ↦ MultiAirFedSlot.errDInter s p.1 p.2
    let c : MultiAirFedSlot Cluster Device → Ω → ℝ := fun sl ω ↦ match sl with
      | .errDInter _ x y => cDisc C AInter s (s + 1) o y₀ x y ω
      | _ => 0
    have hInj : Set.InjOn (fun p : Cluster × Device ↦ MultiAirFedSlot.errDInter s p.1 p.2)
        ↑(C ×ˢ (Finset.univ : Finset Device)) := fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl
    have hEqSum : ∀ ω, disc ω = ∑ sl ∈ I, c sl ω • nv sl ω := fun ω ↦ by
      rw [Finset.sum_image hInj, Finset.sum_product]
      exact roundPrevDisc_succ_eq_sum C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit hC s ho y₀ (hAInterNE (s + 1) le_rfl) ω
    have hcAd : ∀ sl ∈ I, AdaptedBefore Z τ γ (slotTime τ γ sl) true (c sl) := fun sl hsl ↦ by
      rcases Finset.mem_image.mp hsl with ⟨⟨x, y⟩, _, rfl⟩
      have hAr := adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter τ γ (s + 1) (slotTime (Cluster := Cluster) (Device := Device) τ γ
          (.errDInter s x y))
      exact adaptedBefore_comp₂ continuous_mul.measurable
        (adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter (r := s) (by simp only [slotTime_errDInter]; omega)).allowTrue
        (adaptedBefore_comp₂ continuous_sub.measurable (adaptedBefore_comp₂
          continuous_mul.measurable (adaptedBefore_comp (measurable_inv_totalActiveDevices C) hAr)
          (adaptedBefore_comp (measurable_finsetInd_apply x y) hAr))
          (adaptedBefore_const Z τ γ _ true _))
    have hcDiscBdd : ∀ x ∈ C, ∀ y ω, |cDisc C AInter s (s + 1) o y₀ x y ω| ≤ 2 := fun x _ y ω ↦ by
      have ha : |(totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹ *
          finsetInd y (AInter (s + 1) x ω)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_inv_nat_le_one _) (abs_finsetInd_le_one y _) (abs_nonneg _)
          zero_le_one).trans (by norm_num)
      have hb : |(if x = o ∧ y = y₀ then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |(totalActiveDevices C (fun x' ↦ AInter (s + 1) x' ω) : ℝ)⁻¹ *
          finsetInd y (AInter (s + 1) x ω) - if x = o ∧ y = y₀ then 1 else 0| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      dsimp only [cDisc]; rw [abs_mul]
      exact (mul_le_mul (abs_inv_nat_le_one _) h2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hSlot := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
      hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter I
      (fun sl hsl ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hsl; exact isActiveSetSlot_errDInter _ _ _)
      (fun sl hsl ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hsl; exact adaptedBefore_const Z τ γ _ false 0)
      c hcAd (fun sl hsl ω ↦ by
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hsl
        exact hcDiscBdd x (Finset.mem_product.mp hxy).1 y ω)
    have hDiscSq : ∫ ω, ‖disc ω‖ ^ 2 ∂P ≤ (eInvA + 1) * eInvSqA * vd := by
      simp_rw [hEqSum]; refine hSlot.2.1.trans ?_
      rw [Finset.sum_image hInj, Finset.sum_product]; simp_rw [c, slotVarBound_errDInter]
      exact cDisc_sq_sum_le C AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter hC hind
        hMeas hVd s ho y₀ (fun r' hr' ↦ hAInterNE r' hr') heInvA (heInvSqA s (Nat.le_succ s))
        hcDiscBdd
    refine ⟨hDiscSq, ?_⟩
    have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
      hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter
    let u := trajPreRef C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit s
    have hPreGradLp : MemLp (fun ω ↦ gradF (u ω)) 2 P := memLp_grad_comp hLip (hReg s).2.2.2.memLp
    have hOrthPre : ∫ ω, ⟪gradF (u ω), disc ω⟫ ∂P = 0 := by
      simp_rw [hEqSum]; refine hSlot.2.2 hPreGradLp fun sl hsl ↦ ?_
      obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hsl
      exact notMem_of_adaptedBefore (isActiveSetSlot_errDInter s x y)
        (by simp only [slotTime_errDInter]; omega)
        (adaptedBefore_comp hLip.continuous_grad.measurable (hReg s).2.2.2.adaptedBefore)
    have hDiscLp : MemLp disc 2 P := (funext hEqSum) ▸ hSlot.1
    let δ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹ • nv (.errDInter s o y₀) ω
    have hDelEq : ∀ ω, w (s + 1) o y₀ ω - u ω = δ ω := fun ω ↦ by
      dsimp only [w, u, δ, nv]
      rw [stochasticMultiAirFed_succ_eq_trajPreRef_add, slotNoiseVal_errDInter,
        add_sub_cancel_left]
    have hDelSlot := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd
      hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter
      {.errDInter s o y₀} (by simp)
      (fun _ hsl ↦ by rw [Finset.mem_singleton.mp hsl]; exact adaptedBefore_const Z τ γ _ false 0)
      (fun _ ω ↦ (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹)
      (fun _ hsl ↦ by
        rw [Finset.mem_singleton.mp hsl, slotTime_errDInter]
        exact (adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter (r := s) (by omega)).allowTrue)
      (M := 1) (fun _ _ ω ↦ abs_inv_nat_le_one _)
    simp only [Finset.sum_singleton, slotVarBound_errDInter] at hDelSlot
    have hInvS : ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹) ^ 2 ∂P ≤
        eInvSqA := by
      simpa only [inv_pow] using heInvSqA s (Nat.le_succ s)
    have hDelSq : ∫ ω, ‖δ ω‖ ^ 2 ∂P ≤ eInvSqA * vd :=
      (hDelSlot.2.1.trans (mul_le_mul_of_nonneg_left hInvS hVd)).trans_eq (mul_comm _ _)
    have hPt : ∀ ω, ⟪gradF (w (s + 1) o y₀ ω), disc ω⟫ ≤
        ⟪gradF (u ω), disc ω⟫ + (L / 2 * ‖δ ω‖ ^ 2 + L / 2 * ‖disc ω‖ ^ 2) := fun ω ↦ by
      have h1 := inner_sub_left (𝕜 := ℝ) (gradF (w (s + 1) o y₀ ω)) (gradF (u ω)) (disc ω)
      have hcs := real_inner_le_norm (gradF (w (s + 1) o y₀ ω) - gradF (u ω)) (disc ω)
      have hL' := hLip.lipschitz (w (s + 1) o y₀ ω) (u ω); rw [hDelEq ω] at hL'
      nlinarith [sq_nonneg (‖δ ω‖ - ‖disc ω‖), hLip.nonneg,
        mul_le_mul_of_nonneg_right hL' (norm_nonneg (disc ω))]
    have hIntL : Integrable (fun ω ↦ L / 2 * ‖δ ω‖ ^ 2) P :=
      (hDelSlot.1.integrable_norm_pow (by norm_num)).const_mul (L / 2)
    have hIntR : Integrable (fun ω ↦ L / 2 * ‖disc ω‖ ^ 2) P :=
      (hDiscLp.integrable_norm_pow (by norm_num)).const_mul (L / 2)
    have hIntLR : Integrable (fun ω ↦ L / 2 * ‖δ ω‖ ^ 2 + L / 2 * ‖disc ω‖ ^ 2) P :=
      hIntL.add hIntR
    have hIntPre := hPreGradLp.integrable_inner (𝕜 := ℝ) hDiscLp
    have hInt2 : Integrable (fun ω ↦ ⟪gradF (u ω), disc ω⟫ +
        (L / 2 * ‖δ ω‖ ^ 2 + L / 2 * ‖disc ω‖ ^ 2)) P := hIntPre.add hIntLR
    refine (integral_mono ((memLp_grad_comp hLip ((hReg (s + 1)).1 o y₀).memLp).integrable_inner
      (𝕜 := ℝ) hDiscLp) hInt2 hPt).trans ?_
    rw [integral_add hIntPre hIntLR, hOrthPre, zero_add, integral_add hIntL hIntR,
      integral_const_mul, integral_const_mul]
    nlinarith [hLip.nonneg]

/-! ### Pairwise Reference-Device Round Differences -/

/-- Primitive random-draw slots determining the pairwise difference `w r o y₀ - w r x y'`. -/
noncomputable def roundRefDiffSlots {Cluster Device : Type*} (r : ℕ) (o x : Cluster)
    (y₀ y' : Device) : Finset (MultiAirFedSlot Cluster Device) :=
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  match r with
  | 0 => ∅
  | s + 1 => {.aInter s, .errDInter s o y₀, .errDInter s x y'}

@[simp]
theorem roundRefDiffSlots_zero {Cluster Device : Type*} (o x : Cluster) (y₀ y' : Device) :
    roundRefDiffSlots 0 o x y₀ y' = ∅ := by rfl

@[simp]
theorem roundRefDiffSlots_succ {Cluster Device : Type*} (s : ℕ) (o x : Cluster)
    (y₀ y' : Device) :
    roundRefDiffSlots (s + 1) o x y₀ y' =
      let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
      {.aInter s, .errDInter s o y₀, .errDInter s x y'} := by rfl

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Regularity, chronological adaptivity, and second-moment bound `E[‖w r o y₀ - w r x y'‖²] ≤
2 * eInvSqA * vd` for the pairwise round-`r` model difference. -/
theorem round_ref_diff_sq_bound {eInvSqA : ℝ} (r : ℕ) (o x : Cluster) (y₀ y' : Device)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    MemLp (fun ω ↦ w r o y₀ ω - w r x y' ω) 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) false (fun ω ↦ w r o y₀ ω - w r x y' ω) ∧
      ∫ ω, ‖w r o y₀ ω - w r x y' ω‖ ^ 2 ∂P ≤ 2 * eInvSqA * vd := by
  intro Z w
  rcases r with _ | s
  · simp_rw [show ∀ ω, w 0 o y₀ ω - w 0 x y' ω = 0 from fun ω ↦ by
      simp [w, stochasticMultiAirFed_apply], norm_zero, zero_pow two_ne_zero, integral_zero]
    exact ⟨MemLp.zero, adaptedBefore_const Z τ γ _ false 0, by positivity⟩
  · by_cases hEq : x = o ∧ y' = y₀
    · simp_rw [hEq.1, hEq.2, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]
      exact ⟨MemLp.zero, adaptedBefore_const Z τ γ _ false 0, by positivity⟩
    · let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
      let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit
      let N0inv : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ)⁻¹
      let I : Finset (MultiAirFedSlot Cluster Device) := {.errDInter s o y₀, .errDInter s x y'}
      have hNe : (MultiAirFedSlot.errDInter s o y₀ : MultiAirFedSlot Cluster Device) ≠
          .errDInter s x y' := fun h ↦ by cases h; exact hEq ⟨rfl, rfl⟩
      let c : MultiAirFedSlot Cluster Device → Ω → ℝ := fun sl ω ↦
        if sl = .errDInter s o y₀ then N0inv ω else if sl = .errDInter s x y' then -N0inv ω else 0
      have hc1 : ∀ ω, c (.errDInter s o y₀) ω = N0inv ω := fun ω ↦ by simp [c]
      have hc2 : ∀ ω, c (.errDInter s x y') ω = -N0inv ω := fun ω ↦ by simp [c, hNe.symm]
      have hDiffEq : ∀ ω, w (s + 1) o y₀ ω - w (s + 1) x y' ω =
          ∑ sl ∈ I, c sl ω • nv sl ω := fun ω ↦ by
        rw [Finset.sum_pair hNe, hc1, hc2]; dsimp only [nv, w, N0inv]
        rw [slotNoiseVal_errDInter, slotNoiseVal_errDInter,
          round_succ_diff_eq, smul_sub, neg_smul, ← sub_eq_add_neg]
      have hInvSlot := adaptedBefore_inv_card_aInter C τ γ AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter (r := s) (T := s * (2 * τ + γ + 3) + 2 * τ + γ + 2) (by omega)
      have hSlot := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
        hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter I
        (fun sl hsl ↦ by
          rcases (by simpa [I] using hsl) with rfl | rfl <;>
            exact isActiveSetSlot_errDInter _ _ _)
        (fun sl hsl ↦ by
          rcases (by simpa [I] using hsl) with rfl | rfl <;>
            exact adaptedBefore_const Z τ γ _ false 0)
        c (fun sl hsl ↦ by
          rcases (by simpa [I] using hsl) with rfl | rfl
          · rw [funext hc1, slotTime_errDInter]; exact hInvSlot.allowTrue
          · rw [funext hc2, slotTime_errDInter]
            exact (adaptedBefore_comp continuous_neg.measurable hInvSlot).allowTrue)
        (M := 1) (fun sl hsl ω ↦ by
          rcases (by simpa [I] using hsl) with rfl | rfl
          · rw [hc1]; exact abs_inv_nat_le_one _
          · rw [hc2, abs_neg]; exact abs_inv_nat_le_one _)
      have hAd : AdaptedBefore Z τ γ ((s + 1) * (2 * τ + γ + 3)) false
          (fun ω ↦ w (s + 1) o y₀ ω - w (s + 1) x y' ω) := by
        dsimp only [w]; simp_rw [round_succ_diff_eq]
        have hE : ∀ x₀ y₁, AdaptedBefore Z τ γ ((s + 1) * (2 * τ + γ + 3)) false
            (εdInter s x₀ y₁) := fun x₀ y₁ ↦ by
          rw [show εdInter s x₀ y₁ = fun ω ↦ (Z (.errDInter s x₀ y₁) ω).down from
            funext fun ω ↦ congrArg ULift.down (multiAirFedPrimitiveDraw_errDInter ..).symm]
          exact adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
            (by rw [slotTime_errDInter, add_mul, one_mul]; omega))
        exact adaptedBefore_comp₂ continuous_smul.measurable
          (hInvSlot.mono (by rw [add_mul, one_mul]; omega) id)
          (adaptedBefore_comp₂ continuous_sub.measurable (hE o y₀) (hE x y'))
      refine ⟨(funext hDiffEq) ▸ hSlot.1, hAd, ?_⟩
      simp_rw [hDiffEq]; refine hSlot.2.1.trans ?_
      rw [Finset.sum_pair hNe, slotVarBound_errDInter, slotVarBound_errDInter]
      simp_rw [hc1, hc2, neg_sq, N0inv, inv_pow]
      nlinarith [mul_le_mul_of_nonneg_left (heInvSqA_prev s (Nat.lt_succ_self s)) hVd]

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Weighted second-moment bound `E[wgt * ‖w r o y₀ - w r x y'‖²] ≤ E[wgt] * (2 * eInvSqA * vd)`
when `wgt` is bounded in `[0, 1]` and measurable with respect to slots disjoint from
`roundRefDiffSlots r o x y₀ y'`. -/
theorem round_ref_diff_mul_bound {eInvSqA : ℝ} (r : ℕ) (o x : Cluster) (y₀ y' : Device)
    (heInvSqA0 : 0 ≤ eInvSqA)
    (heInvSqA_prev : ∀ s < r, ∫ ω, ((totalActiveDevices C (fun x' ↦ AInter s x' ω) : ℝ) ^ 2)⁻¹
      ∂P ≤ eInvSqA)
    {S₁ : Finset (MultiAirFedSlot Cluster Device)}
    (hDisj : Disjoint S₁ (roundRefDiffSlots r o x y₀ y'))
    {f₀ : (∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ}
    (hf₀ : Measurable f₀) {wgt : Ω → ℝ}
    (hwgtEq : ∀ ω, wgt ω = f₀ (fun q : S₁ ↦ multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter q.1 ω))
    (hwgtBdd : ∀ ω, 0 ≤ wgt ω ∧ wgt ω ≤ 1) :
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    ∫ ω, wgt ω * ‖w r o y₀ ω - w r x y' ω‖ ^ 2 ∂P ≤ (∫ ω, wgt ω ∂P) * (2 * eInvSqA * vd) := by
  intro w
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter
  rcases r with _ | s
  · rw [show (fun ω ↦ wgt ω * ‖w 0 o y₀ ω - w 0 x y' ω‖ ^ 2) = fun _ ↦ 0 from funext fun ω ↦ by
      simp [w, stochasticMultiAirFed_apply], integral_zero]
    exact mul_nonneg (integral_nonneg fun ω ↦ (hwgtBdd ω).1) (by positivity)
  · let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
    let S₂ := roundRefDiffSlots (s + 1) o x y₀ y'
    let gDiff : (∀ q : S₂, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) → ℝ := fun p ↦
      ‖(totalActiveDevices C (p ⟨.aInter s, by simp [S₂]⟩).down : ℝ)⁻¹ •
        ((p ⟨.errDInter s o y₀, by simp [S₂]⟩).down -
          (p ⟨.errDInter s x y', by simp [S₂]⟩).down)‖ ^ 2
    have hgDiffMeas : Measurable gDiff :=
      (((measurable_inv_totalActiveDevices C).comp
        (measurable_down.comp (measurable_pi_apply _))).smul
        ((measurable_down.comp (measurable_pi_apply _)).sub
          (measurable_down.comp (measurable_pi_apply _)))).norm.pow_const 2
    have hgDiffEq : ∀ ω, gDiff (fun q : S₂ ↦ Z q.1 ω) =
        ‖w (s + 1) o y₀ ω - w (s + 1) x y' ω‖ ^ 2 := fun ω ↦ by
      dsimp only [gDiff, Z, w]
      rw [multiAirFedPrimitiveDraw_aInter, multiAirFedPrimitiveDraw_errDInter,
        multiAirFedPrimitiveDraw_errDInter, round_succ_diff_eq]
    let X₁ := fun ω (q : S₁) ↦ Z q.1 ω; let X₂ := fun ω (q : S₂) ↦ Z q.1 ω
    have hX₁ : Measurable X₁ := Measurable.of_eval fun q ↦ hMeas q.1
    have hX₂ : Measurable X₂ := Measurable.of_eval fun q ↦ hMeas q.1
    have hfgMeas : Measurable (fun p : _ × _ ↦ f₀ p.1 * gDiff p.2) :=
      (hf₀.comp measurable_fst).mul (hgDiffMeas.comp measurable_snd)
    rw [show (fun ω ↦ wgt ω * ‖w (s + 1) o y₀ ω - w (s + 1) x y' ω‖ ^ 2) =
        fun ω ↦ (fun p : _ × _ ↦ f₀ p.1 * gDiff p.2) (X₁ ω, X₂ ω) from
          funext fun ω ↦ by dsimp only [X₁, X₂, Z]; rw [← hwgtEq ω, hgDiffEq ω],
      ← integral_map (hX₁.prodMk hX₂).aemeasurable hfgMeas.aestronglyMeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp
        (hind.indepFun_finset S₁ S₂ hDisj hMeas),
      integral_prod_mul, integral_map hX₁.aemeasurable hf₀.aestronglyMeasurable,
      integral_map hX₂.aemeasurable hgDiffMeas.aestronglyMeasurable,
      show (fun ω ↦ f₀ (X₁ ω)) = wgt from funext fun ω ↦ (hwgtEq ω).symm,
      show (fun ω ↦ gDiff (X₂ ω)) = fun ω ↦ ‖w (s + 1) o y₀ ω - w (s + 1) x y' ω‖ ^ 2 from
        funext hgDiffEq]
    exact mul_le_mul_of_nonneg_left ((round_ref_diff_sq_bound C μ τ γ gradF gLoc AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu
      hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter (s + 1) o
      x y₀ y' heInvSqA0 heInvSqA_prev).2.2) (integral_nonneg fun ω ↦ (hwgtBdd ω).1)

end SharedBounds

end Papers.arxiv_2211_16162
