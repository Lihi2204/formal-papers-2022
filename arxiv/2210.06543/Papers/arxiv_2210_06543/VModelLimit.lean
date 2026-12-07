module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Letif Mones, Sean Lovett, "A General
   Stochastic Optimization Framework for Convergence Bidding", arXiv:2210.06543,
   https://arxiv.org/abs/2210.06543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06543.ModelReductions
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Asymptotic Limit for Self-Scheduling (V-Model) Marginalization

Formalization of the asymptotic clearing limit `p̄ → -∞, p̲ → +∞` from Section II-E
(`main.tex:378-390`) of Mones and Lovett, "A General Stochastic Optimization Framework for
Convergence Bidding" (`arXiv:2210.06543v4`), showing that even when day-ahead LMPs have unbounded
support (so no finite clearing price clears almost surely), both expected cleared revenue and
Expected Shortfall converge to the marginalized V-model functionals on `P.map Prod.fst`.

## Main declarations

- `vModelApproxBid`: single-segment bid family `(wSup, wDem, pSup, pDem)`.
- `bidClearedRevenue_tendsto_vModelRevenue`: pointwise convergence to `vModelRevenue` as
  `pSup → -∞` and `pDem → +∞`.
- `vModel_expectedRevenue_tendsto_atBot_atTop`: convergence of expected cleared revenue to
  the V-model expected revenue on `P.map Prod.fst`.
- `vModel_expectedShortfall_tendsto_atBot_atTop`: convergence of Expected Shortfall of cleared
  loss to the V-model Expected Shortfall on `P.map Prod.fst`.
- `vModel_tendsto_gaussian_fin2`: non-degenerate 2-node witness with unbounded standard Gaussian
  day-ahead LMPs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_06543

/-- Single-segment `ConvergenceBid 1 N` with nodal volumes `(wSup, wDem)` and bid prices
`(pSup, pDem)` used for the asymptotic self-scheduling limit `pSup → -∞`, `pDem → +∞`. -/
def vModelApproxBid {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) : ConvergenceBid 1 N where
  supplyVol _ n := wSup n
  supplyPrice _ n := pSup n
  demandVol _ n := wDem n
  demandPrice _ n := pDem n

theorem vModelApproxBid_def {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) :
    vModelApproxBid wSup wDem pSup pDem =
      ⟨fun _ ↦ wSup, fun _ ↦ pSup, fun _ ↦ wDem, fun _ ↦ pDem⟩ := by
  rfl

@[simp, grind =]
theorem vModelApproxBid_supplyVol {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) (s : Fin 1)
    (n : Fin N) : (vModelApproxBid wSup wDem pSup pDem).supplyVol s n = wSup n := by
  rfl

@[simp, grind =]
theorem vModelApproxBid_supplyPrice {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) (s : Fin 1)
    (n : Fin N) : (vModelApproxBid wSup wDem pSup pDem).supplyPrice s n = pSup n := by
  rfl

@[simp, grind =]
theorem vModelApproxBid_demandVol {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) (s : Fin 1)
    (n : Fin N) : (vModelApproxBid wSup wDem pSup pDem).demandVol s n = wDem n := by
  rfl

@[simp, grind =]
theorem vModelApproxBid_demandPrice {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ) (s : Fin 1)
    (n : Fin N) : (vModelApproxBid wSup wDem pSup pDem).demandPrice s n = pDem n := by
  rfl

private lemma abs_bidClearedRevenue_vModelApproxBid_le {N : ℕ} (wSup wDem pSup pDem : Fin N → ℝ)
    (ω : PricePairSpace N) :
    ‖bidClearedRevenue (vModelApproxBid wSup wDem pSup pDem) ω‖ ≤
      ∑ n : Fin N, (|wSup n| + |wDem n|) * |ω.1.ofLp n| := by
  rw [Real.norm_eq_abs, bidClearedRevenue_apply, clearedRevenue_eq_sum_nodes_segments]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  simp only [Fin.sum_univ_one, vModelApproxBid_supplyVol, vModelApproxBid_supplyPrice,
    vModelApproxBid_demandVol, vModelApproxBid_demandPrice, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp [abs_nonneg]

private lemma integrable_vModelBound {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (wSup wDem : Fin N → ℝ) :
    Integrable (fun ω : PricePairSpace N ↦ ∑ n : Fin N, (|wSup n| + |wDem n|) * |ω.1.ofLp n|)
      P :=
  integrable_finsetSum Finset.univ fun n _ ↦ ((hInt n).abs).const_mul _

private lemma integrable_neg_bidClearedRevenue_vModelApproxBid {N : ℕ}
    (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (wSup wDem pSup pDem : Fin N → ℝ) :
    Integrable (fun ω ↦ -bidClearedRevenue (vModelApproxBid wSup wDem pSup pDem) ω) P := by
  refine (integrable_vModelBound P hInt wSup wDem).mono'
    (measurable_bidClearedRevenue _).neg.aestronglyMeasurable ?_
  refine ae_of_all P fun ω ↦ ?_
  simpa only [norm_neg] using abs_bidClearedRevenue_vModelApproxBid_le wSup wDem pSup pDem ω

/-- Pointwise convergence of cleared revenue to `vModelRevenue wSup wDem ω.1` as
`pSup k n → -∞` and `pDem k n → +∞` at every node `n`. -/
theorem bidClearedRevenue_tendsto_vModelRevenue {N : ℕ} (wSup wDem : Fin N → ℝ)
    (pSup pDem : ℕ → Fin N → ℝ)
    (hpSup : ∀ n, Tendsto (fun k ↦ pSup k n) atTop atBot)
    (hpDem : ∀ n, Tendsto (fun k ↦ pDem k n) atTop atTop)
    (ω : PricePairSpace N) :
    Tendsto (fun k ↦ bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω)
      atTop (𝓝 (vModelRevenue wSup wDem ω.1)) := by
  refine tendsto_const_nhds.congr' ?_
  have hEv : ∀ᶠ k in atTop,
      ∀ n : Fin N, pSup k n ≤ ω.2.ofLp n ∧ ω.2.ofLp n ≤ pDem k n := by
    rw [eventually_all]
    intro n
    exact ((hpSup n).eventually (eventually_le_atBot (ω.2.ofLp n))).and
      ((hpDem n).eventually (eventually_ge_atTop (ω.2.ofLp n)))
  filter_upwards [hEv] with k hk
  rw [vModelRevenue_apply, bidClearedRevenue_apply, clearedRevenue_eq_sum_nodes_segments]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Fin.sum_univ_one, vModelApproxBid_supplyVol, vModelApproxBid_supplyPrice,
    vModelApproxBid_demandVol, vModelApproxBid_demandPrice, (hk n).1, (hk n).2, ↓reduceIte]

/-- Asymptotic V-model expected revenue limit (`main.tex:378-388`): as `pSup k n → -∞` and
`pDem k n → +∞`, expected cleared revenue converges to V-model expected revenue under
`P.map Prod.fst` without requiring finite a.e.-clearing prices. -/
theorem vModel_expectedRevenue_tendsto_atBot_atTop {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (wSup wDem : Fin N → ℝ) (pSup pDem : ℕ → Fin N → ℝ)
    (hpSup : ∀ n, Tendsto (fun k ↦ pSup k n) atTop atBot)
    (hpDem : ∀ n, Tendsto (fun k ↦ pDem k n) atTop atTop) :
    Tendsto (fun k ↦ ∫ ω, bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω ∂P)
      atTop (𝓝 (∫ delta, vModelRevenue wSup wDem delta ∂(P.map Prod.fst))) := by
  have hMap : ∫ delta, vModelRevenue wSup wDem delta ∂(P.map Prod.fst) =
      ∫ ω, vModelRevenue wSup wDem ω.1 ∂P :=
    integral_map measurable_fst.aemeasurable
      ((measurable_vModelRevenue wSup wDem).aestronglyMeasurable)
  rw [hMap]
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ ∑ n : Fin N, (|wSup n| + |wDem n|) * |ω.1.ofLp n|)
    (fun k ↦ (measurable_bidClearedRevenue _).aestronglyMeasurable)
    (integrable_vModelBound P hInt wSup wDem)
    (fun k ↦ ae_of_all P fun ω ↦ abs_bidClearedRevenue_vModelApproxBid_le wSup wDem _ _ ω)
    (ae_of_all P (bidClearedRevenue_tendsto_vModelRevenue wSup wDem pSup pDem hpSup hpDem))

private lemma rvExpectedShortfall_sub_le_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvExpectedShortfall P β X - rvExpectedShortfall P β Y ≤
      (1 - β)⁻¹ * ∫ ω, |X ω - Y ω| ∂P := by
  have hPmapX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hPmapY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hIdX : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hIdY : Integrable id (P.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  set t := valueAtRisk (P.map Y) β
  have hAtt : rockafellarUryasevObj (P.map Y) β t = rvExpectedShortfall P β Y := by
    rw [rvExpectedShortfall_apply]
    exact rockafellarUryasevObj_valueAtRisk hIdY hβ
  have hLe : rvExpectedShortfall P β X ≤ rockafellarUryasevObj (P.map X) β t := by
    rw [rvExpectedShortfall_apply]
    exact expectedShortfall_le_rockafellarUryasevObj hIdX hβ t
  have hIntX : Integrable (fun ω ↦ max (X ω - t) 0) P := (hX.sub (integrable_const t)).pos_part
  have hIntY : Integrable (fun ω ↦ max (Y ω - t) 0) P := (hY.sub (integrable_const t)).pos_part
  have hMapX : ∫ x, max (x - t) 0 ∂(P.map X) = ∫ ω, max (X ω - t) 0 ∂P :=
    integral_map hX.aemeasurable
      ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable
  have hMapY : ∫ x, max (x - t) 0 ∂(P.map Y) = ∫ ω, max (Y ω - t) 0 ∂P :=
    integral_map hY.aemeasurable
      ((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable
  have hPt : ∀ ω, max (X ω - t) 0 ≤ max (Y ω - t) 0 + |X ω - Y ω| := fun ω ↦ by
    have h1 := le_abs_self (X ω - Y ω)
    rcases le_total (X ω) t with hx | hx <;> rcases le_total (Y ω) t with hy | hy <;>
      simp [hx, hy] <;> linarith [abs_nonneg (X ω - Y ω)]
  have hIntDiff : Integrable (fun ω ↦ |X ω - Y ω|) P := (hX.sub hY).abs
  have hIntLe : ∫ ω, max (X ω - t) 0 ∂P ≤
      (∫ ω, max (Y ω - t) 0 ∂P) + ∫ ω, |X ω - Y ω| ∂P := by
    rw [← integral_add hIntY hIntDiff]
    exact integral_mono hIntX (hIntY.add hIntDiff) hPt
  have hInv : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hβ.2).le
  rw [rockafellarUryasevObj_apply, hMapX] at hLe
  rw [← hAtt, rockafellarUryasevObj_apply, hMapY]
  nlinarith [mul_le_mul_of_nonneg_left hIntLe hInv]

private lemma abs_rvExpectedShortfall_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    |rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤
      (1 - β)⁻¹ * ∫ ω, |X ω - Y ω| ∂P := by
  refine abs_sub_le_iff.mpr ⟨rvExpectedShortfall_sub_le_integral_abs hβ hX hY, ?_⟩
  have hSwap := rvExpectedShortfall_sub_le_integral_abs hβ hY hX
  simpa only [abs_sub_comm] using hSwap

/-- Asymptotic V-model Expected Shortfall limit (`main.tex:378, 390`): as `pSup k n → -∞` and
`pDem k n → +∞`, Expected Shortfall of cleared loss converges to V-model Expected Shortfall under
`P.map Prod.fst` without requiring bounded day-ahead LMPs. -/
theorem vModel_expectedShortfall_tendsto_atBot_atTop {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (wSup wDem : Fin N → ℝ) (pSup pDem : ℕ → Fin N → ℝ)
    (hpSup : ∀ n, Tendsto (fun k ↦ pSup k n) atTop atBot)
    (hpDem : ∀ n, Tendsto (fun k ↦ pDem k n) atTop atTop) :
    Tendsto (fun k ↦ rvExpectedShortfall P (1 - α)
        (fun ω ↦ -bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω))
      atTop (𝓝 (rvExpectedShortfall (P.map Prod.fst) (1 - α)
        (fun delta ↦ -vModelRevenue wSup wDem delta))) := by
  have hBeta : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  let Y : PricePairSpace N → ℝ := fun ω ↦ -vModelRevenue wSup wDem ω.1
  have hYInt : Integrable Y P := by
    refine Integrable.neg ?_
    simp_rw [vModelRevenue_apply]
    exact integrable_finsetSum Finset.univ fun n _ ↦ (hInt n).const_mul _
  have hMapProd : (P.map Prod.fst).map (fun delta ↦ -vModelRevenue wSup wDem delta) =
      P.map Y :=
    Measure.map_map ((measurable_vModelRevenue wSup wDem).neg) measurable_fst
  have hMapES : rvExpectedShortfall (P.map Prod.fst) (1 - α)
      (fun delta ↦ -vModelRevenue wSup wDem delta) = rvExpectedShortfall P (1 - α) Y := by
    rw [rvExpectedShortfall_apply, rvExpectedShortfall_apply, hMapProd]
  rw [hMapES]
  let B : PricePairSpace N → ℝ := fun ω ↦ 2 * ∑ n : Fin N, (|wSup n| + |wDem n|) * |ω.1.ofLp n|
  have hBInt : Integrable B P := (integrable_vModelBound P hInt wSup wDem).const_mul 2
  have hVBound : ∀ ω : PricePairSpace N,
      |vModelRevenue wSup wDem ω.1| ≤ ∑ n : Fin N, (|wSup n| + |wDem n|) * |ω.1.ofLp n| := by
    intro ω
    rw [vModelRevenue_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add le_rfl le_rfl)) (abs_nonneg _)
  have hL1 : Tendsto (fun k ↦ ∫ ω,
      |-bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω - Y ω| ∂P)
      atTop (𝓝 0) := by
    have hZero : (0 : ℝ) = ∫ _ : PricePairSpace N, (0 : ℝ) ∂P := by simp
    rw [hZero]
    refine tendsto_integral_of_dominated_convergence B
      (fun k ↦ continuous_abs.measurable.comp ((measurable_bidClearedRevenue _).neg.sub
        ((measurable_vModelRevenue wSup wDem).comp measurable_fst).neg) |>.aestronglyMeasurable)
      hBInt ?_ ?_
    · intro k
      refine ae_of_all P fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_bidClearedRevenue_vModelApproxBid_le wSup wDem (pSup k) (pDem k) ω
      rw [Real.norm_eq_abs] at h1
      have h2 := hVBound ω
      dsimp only [Y, B]
      have htri := abs_sub
        (-bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω)
        (-vModelRevenue wSup wDem ω.1)
      rw [abs_neg, abs_neg] at htri
      linarith
    · refine ae_of_all P fun ω ↦ ?_
      have hLim := bidClearedRevenue_tendsto_vModelRevenue wSup wDem pSup pDem hpSup hpDem ω
      have hSub := hLim.neg.sub (tendsto_const_nhds (x := -vModelRevenue wSup wDem ω.1))
      simpa only [Y, sub_self, abs_zero] using hSub.abs
  have hScaled : Tendsto (fun k ↦ (1 - (1 - α))⁻¹ * ∫ ω,
      |-bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω - Y ω| ∂P)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 - (1 - α))⁻¹)).mul hL1
  rw [Metric.tendsto_atTop] at hScaled ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hScaled ε hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hXInt := integrable_neg_bidClearedRevenue_vModelApproxBid P hInt wSup wDem (pSup k) (pDem k)
  have hBound := abs_rvExpectedShortfall_sub_le hBeta hXInt hYInt
  have hDiffNonneg : 0 ≤ (1 - (1 - α))⁻¹ * ∫ ω,
      |-bidClearedRevenue (vModelApproxBid wSup wDem (pSup k) (pDem k)) ω - Y ω| ∂P :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hBeta.2).le)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hDist := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hDiffNonneg] at hDist
  rw [Real.dist_eq]
  exact hBound.trans_lt hDist

/-- Non-degenerate 2-node witness with unbounded standard Gaussian day-ahead LMPs: even though
no finite bid price clears almost surely, both expected revenue and Expected Shortfall converge
to the marginalized V-model values as `pSup k _ = -k → -∞` and `pDem k _ = k → +∞`. -/
theorem vModel_tendsto_gaussian_fin2 :
    let P_delta : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (!₂[(3 : ℝ), (-1 : ℝ)])
    let P_lam : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ !₂[x, x])
    let P : Measure (PricePairSpace 2) := P_delta.prod P_lam
    let wSup : Fin 2 → ℝ := ![2, 0]
    let wDem : Fin 2 → ℝ := ![0, -1]
    Tendsto (fun k : ℕ ↦ ∫ ω,
        bidClearedRevenue (vModelApproxBid wSup wDem (fun _ ↦ -(k : ℝ)) (fun _ ↦ (k : ℝ))) ω ∂P)
      atTop (𝓝 (∫ delta, vModelRevenue wSup wDem delta ∂(P.map Prod.fst))) ∧
    Tendsto (fun k : ℕ ↦ rvExpectedShortfall P (1 - (1 / 2 : ℝ))
        (fun ω ↦ -bidClearedRevenue
          (vModelApproxBid wSup wDem (fun _ ↦ -(k : ℝ)) (fun _ ↦ (k : ℝ))) ω))
      atTop (𝓝 (rvExpectedShortfall (P.map Prod.fst) (1 - (1 / 2 : ℝ))
        (fun delta ↦ -vModelRevenue wSup wDem delta))) := by
  intro P_delta P_lam P wSup wDem
  have hMeasLam : Measurable (fun x : ℝ ↦ (!₂[x, x] : EuclideanSpace ℝ (Fin 2))) :=
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
      (measurable_pi_iff.mpr fun n ↦ by fin_cases n <;> exact measurable_id)
  have : IsProbabilityMeasure P_lam :=
    (Measure.isProbabilityMeasure_map_iff hMeasLam.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hInt : ∀ n : Fin 2, Integrable (fun ω : PricePairSpace 2 ↦ ω.1.ofLp n) P := by
    intro n
    have hMeas : Measurable (fun ω : PricePairSpace 2 ↦ ω.1.ofLp n) :=
      (EuclideanSpace.proj n).continuous.measurable.comp measurable_fst
    refine Integrable.of_bound hMeas.aestronglyMeasurable 3 ?_
    have hAE : ∀ᵐ ω ∂P, ω.1 = !₂[(3 : ℝ), (-1 : ℝ)] := by
      rw [ae_iff]
      have hNull : P ({ω : PricePairSpace 2 | ω.1 ≠ !₂[(3 : ℝ), (-1 : ℝ)]}) = 0 := by
        have hEq : {ω : PricePairSpace 2 | ω.1 ≠ !₂[(3 : ℝ), (-1 : ℝ)]} =
            ({(!₂[(3 : ℝ), (-1 : ℝ)] : EuclideanSpace ℝ (Fin 2))}ᶜ) ×ˢ Set.univ := by
          ext ω
          simp
        rw [hEq, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
      exact hNull
    filter_upwards [hAE] with ω hω
    rw [hω, Real.norm_eq_abs]
    fin_cases n <;> norm_num
  have hpSup : ∀ n : Fin 2, Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot := fun _ ↦
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hpDem : ∀ n : Fin 2, Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := fun _ ↦
    tendsto_natCast_atTop_atTop
  exact ⟨vModel_expectedRevenue_tendsto_atBot_atTop P hInt wSup wDem _ _ hpSup hpDem,
    vModel_expectedShortfall_tendsto_atBot_atTop P hInt ⟨by norm_num, by norm_num⟩
      wSup wDem _ _ hpSup hpDem⟩

end Papers.arxiv_2210_06543
