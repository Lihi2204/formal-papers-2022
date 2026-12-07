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

public import Papers.arxiv_2210_06543.BidCurves
public import Papers.arxiv_2210_06543.SampleCVaR
public import Papers.arxiv_2210_06543.SampleVP

import Mathlib.Tactic

/-!
# Sample-Based Self-Scheduling (sample-V), Opportunistic (sample-P), and Dominance

Formalization of the sample-based mean-Expected Shortfall self-scheduling LP (`sample-V`, Eq. (14)),
single-node supply and demand opportunistic MILP and LP models (`sample-P`, Eqs. (17)–(18)), the
strict LP-relaxation gap for `sample-P`, portfolio embedding under volume-normalized risk
`ρ = W * ρ̃`, and non-degenerate 2x2 witnesses from Mones and Lovett,
"A General Stochastic Optimization Framework for Convergence Bidding" (`arXiv:2210.06543v4`).

## Main declarations

- **Sample-V self-scheduling LP (Eq. (14))**: `sampleVLPRevenue`, `IsFeasibleSampleVLP`,
  `sampleVLPObj`, `sampleVLPVal`, `bddAbove_sampleVLP`, `convex_sampleVLP_feasible`,
  `sampleVLP_feasible_to_vpSampleMILP`, `sampleVLP_val_le_vpSampleMILP_val`,
  `sampleVLP_feasible_to_sampleVPLP`, `sampleVLP_val_le_sampleVPLP_val`.
- **Sample-P supply and demand models (Eqs. (17)–(18))**: `dnlSupplyMILPObj`,
  `IsFeasibleDNLSupplyMILP`, `dnlSupplyMILPVal`, `samplePLPRevenue`, `IsFeasibleSamplePLP`,
  `samplePLPObj`, `samplePLPVal`, `bddAbove_samplePLP`, `convex_samplePLP_feasible`,
  `dnlSupplyMILP_feasible_to_samplePLP`, `dnlSupplyMILP_val_le_samplePLP_val`,
  `dnlDemandMILPObj`, `IsFeasibleDNLDemandMILP`, `dnlDemandMILPVal`, `samplePDemandLPRevenue`,
  `IsFeasibleSamplePDemandLP`, `samplePDemandLPObj`, `samplePDemandLPVal`,
  `bddAbove_samplePDemandLP`, `convex_samplePDemandLP_feasible`,
  `dnlDemandMILP_feasible_to_samplePDemandLP`, `dnlDemandMILP_val_le_samplePDemandLP_val`,
  and the strict LP-relaxation example `samplePLP_gt_dnlSupplyMILP_fin2`.
- **Portfolio scaling (`ρ = W * ρ̃`)**: `sampleP_portfolio_feasible_in_sampleVP`,
  `sampleP_portfolio_val_le_sampleVPLP_val`.
- **Non-degenerate 2x2 benchmark witnesses**: `sampleMarket2x2`, `sampleNodalBounds2`,
  `sampleBoxPriceBounds2`, `exists_feasible_sampleVP_witness`, `exists_feasible_sampleV_witness`,
  `exists_feasible_sampleP_portfolio_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`):

- Section II-E (Eq. (14), `main.tex:446-456`): `sampleVLPRevenue`, `IsFeasibleSampleVLP`,
  `sampleVLPVal`, `convex_sampleVLP_feasible`, `sampleVLP_val_le_vpSampleMILP_val`, and
  `sampleVLP_val_le_sampleVPLP_val`.
- Section II-F (Eqs. (17)–(18), `main.tex:489-526`):
  `dnlSupplyMILPVal`, `samplePLPVal`, `dnlDemandMILPVal`, `samplePDemandLPVal`,
  `dnlSupplyMILP_val_le_samplePLP_val`, `dnlDemandMILP_val_le_samplePDemandLP_val`, and
  `samplePLP_gt_dnlSupplyMILP_fin2`.
- Section II-G (`ρ = W * ρ̃`): `sampleP_portfolio_feasible_in_sampleVP` and
  `sampleP_portfolio_val_le_sampleVPLP_val`.

## Formalization Notes

In Eq. (18), the revenue definition `r_t = \overline{\Delta}^n
\overline{w}^n` omits the row subscript `t` (`(\overline{\Delta}^n \overline{w}^n)_t`), and the
simplex/sub-simplex relaxation (`w ≥ 0`, `1^T w ≤ 1`) permits strictly higher expected revenue
under the same risk budget than the unit-volume MILP in Eq. (17)
(`samplePLP_gt_dnlSupplyMILP_fin2`).
-/

public section

namespace Papers.arxiv_2210_06543

open scoped BigOperators

/-! ### `sample-V` Self-Scheduling LP (Eq. 14) and Dominance -/

section SampleVLPDefs
variable {T N : ℕ} (M : MarketSample T N)

/-- Sample revenue at period `t` for single-segment self-scheduling volume vectors. -/
def sampleVLPRevenue (wSup wDem : Fin N → ℝ) (t : Fin T) : ℝ :=
  ∑ n, (wSup n + wDem n) * spread M t n

theorem sampleVLPRevenue_def (wSup wDem : Fin N → ℝ) (t : Fin T) :
    sampleVLPRevenue M wSup wDem t = ∑ n, (wSup n + wDem n) * spread M t n := by
  rfl

@[simp, grind =]
theorem sampleVLPRevenue_apply (wSup wDem : Fin N → ℝ) (t : Fin T) :
    sampleVLPRevenue M wSup wDem t = ∑ n, (wSup n + wDem n) * spread M t n := by
  rfl

/-- Feasibility predicate for the `sample-V` self-scheduling LP (Eq. (14)). -/
def IsFeasibleSampleVLP (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (K rho : ℝ)
    (wSup wDem : Fin N → ℝ) : Prop :=
  (wSup, wDem) ∈ Wset ∧ IsSampleCVaRFeasible T K rho (sampleVLPRevenue M wSup wDem)

theorem isFeasibleSampleVLP_def (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (K rho : ℝ)
    (wSup wDem : Fin N → ℝ) :
    IsFeasibleSampleVLP M Wset K rho wSup wDem ↔
      (wSup, wDem) ∈ Wset ∧ IsSampleCVaRFeasible T K rho (sampleVLPRevenue M wSup wDem) :=
  Iff.rfl

@[grind =]
theorem isFeasibleSampleVLP_iff (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (K rho : ℝ)
    (wSup wDem : Fin N → ℝ) :
    IsFeasibleSampleVLP M Wset K rho wSup wDem ↔
      (wSup, wDem) ∈ Wset ∧ IsSampleCVaRFeasible T K rho (sampleVLPRevenue M wSup wDem) :=
  Iff.rfl

/-- Sample-average revenue objective of the `sample-V` LP (Eq. (14)). -/
noncomputable def sampleVLPObj (wSup wDem : Fin N → ℝ) : ℝ :=
  (∑ t, sampleVLPRevenue M wSup wDem t) / T

theorem sampleVLPObj_def (wSup wDem : Fin N → ℝ) :
    sampleVLPObj M wSup wDem = (∑ t, sampleVLPRevenue M wSup wDem t) / T := by
  rfl

@[simp, grind =]
theorem sampleVLPObj_apply (wSup wDem : Fin N → ℝ) :
    sampleVLPObj M wSup wDem = (∑ t, sampleVLPRevenue M wSup wDem t) / T := by
  rfl

end SampleVLPDefs

/-- Optimal objective value of the `sample-V` LP (Eq. (14)). -/
noncomputable def sampleVLPVal {T N : ℕ} (M : MarketSample T N)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (K rho : ℝ) : ℝ :=
  sSup ((fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ sampleVLPObj M w.1 w.2) ''
    {w | IsFeasibleSampleVLP M Wset K rho w.1 w.2})

theorem sampleVLPVal_def {T N : ℕ} (M : MarketSample T N)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (K rho : ℝ) :
    sampleVLPVal M Wset K rho =
      sSup ((fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ sampleVLPObj M w.1 w.2) ''
        {w | IsFeasibleSampleVLP M Wset K rho w.1 w.2}) :=
  by rfl

/-- Upper bound on `sampleVLPObj` over single-segment nodal volume bounds `B`. -/
theorem bddAbove_sampleVLP {T N : ℕ} (M : MarketSample T N) (B : NodalVolumeBounds N)
    (K rho : ℝ) :
    BddAbove ((fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ sampleVLPObj M w.1 w.2) ''
      {w | IsFeasibleSampleVLP M
        {v | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ v.1) (fun _ : Fin 1 ↦ v.2)}
        K rho w.1 w.2}) := by
  refine ⟨(∑ t, ∑ n, |spread M t n| * (B.nodeSupplyMax n + (-B.nodeDemandMin n))) / T, ?_⟩
  rintro _ ⟨⟨wSup, wDem⟩, ⟨hwGrid, _⟩, rfl⟩
  change IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ wSup) (fun _ : Fin 1 ↦ wDem) at hwGrid
  rw [isFeasibleGridVolumes_iff] at hwGrid
  rcases hwGrid with ⟨hSup0, hDem0, hBoxSup, hBoxDem, _, _, _⟩
  simp only [Fin.forall_fin_one, Fin.sum_univ_one] at hSup0 hDem0 hBoxSup hBoxDem
  dsimp only
  rw [sampleVLPObj_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg T)
  rw [sampleVLPRevenue_apply]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hS : wSup n * spread M t n ≤ |spread M t n| * B.nodeSupplyMax n :=
    calc
      wSup n * spread M t n ≤ wSup n * |spread M t n| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (hSup0 n)
      _ ≤ B.nodeSupplyMax n * |spread M t n| :=
        mul_le_mul_of_nonneg_right (hBoxSup n).2 (abs_nonneg _)
      _ = |spread M t n| * B.nodeSupplyMax n := mul_comm _ _
  have hD : wDem n * spread M t n ≤ |spread M t n| * (-B.nodeDemandMin n) :=
    calc
      wDem n * spread M t n = (-wDem n) * (-spread M t n) := by ring
      _ ≤ (-wDem n) * |spread M t n| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (neg_nonneg.mpr (hDem0 n))
      _ ≤ (-B.nodeDemandMin n) * |spread M t n| :=
        mul_le_mul_of_nonneg_right (neg_le_neg (hBoxDem n).1) (abs_nonneg _)
      _ = |spread M t n| * (-B.nodeDemandMin n) := mul_comm _ _
  linarith

/-- Convexity of the `sample-V` LP feasible set whenever `Wset` is convex. -/
theorem convex_sampleVLP_feasible {T N : ℕ} (M : MarketSample T N)
    {Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))} (hW : Convex ℝ Wset) (K rho : ℝ) :
    Convex ℝ {w : (Fin N → ℝ) × (Fin N → ℝ) |
      IsFeasibleSampleVLP M Wset K rho w.1 w.2} := by
  rw [convex_iff_add_mem]
  rintro ⟨wSup₁, wDem₁⟩ ⟨hw₁, hcvar₁⟩ ⟨wSup₂, wDem₂⟩ ⟨hw₂, hcvar₂⟩ a b ha hb hab
  dsimp only at hw₁ hcvar₁ hw₂ hcvar₂
  refine ⟨hW hw₁ hw₂ ha hb hab, ?_⟩
  change IsSampleCVaRFeasible T K rho
    (sampleVLPRevenue M (a • wSup₁ + b • wSup₂) (a • wDem₁ + b • wDem₂))
  have hRev : sampleVLPRevenue M (a • wSup₁ + b • wSup₂) (a • wDem₁ + b • wDem₂) =
      fun t ↦ a * sampleVLPRevenue M wSup₁ wDem₁ t + b * sampleVLPRevenue M wSup₂ wDem₂ t := by
    ext t
    simp only [sampleVLPRevenue_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hRev]
  have hcomb := isSampleCVaRFeasible_add_mul hcvar₁ hcvar₂ ha hb
  rwa [(by linear_combination rho * hab : a * rho + b * rho = rho)] at hcomb

private lemma exists_canonical_always_clear {T N : ℕ} (M : MarketSample T N)
    (pSupMin pSupMax pDemMin pDemMax : Fin N → ℝ)
    (hSupClear : ∀ t n, pSupMin n ≤ M.dayAhead t n)
    (hDemClear : ∀ t n, M.dayAhead t n ≤ pDemMax n) :
    (∀ n : Fin N, ∃ q : Fin (T + 1), ∀ t : Fin T,
      canonicalSupplyGrid M pSupMin pSupMax q n ≤ M.dayAhead t n) ∧
    (∀ n : Fin N, ∃ q : Fin (T + 1), ∀ t : Fin T,
      M.dayAhead t n ≤ canonicalDemandGrid M pDemMin pDemMax q n) := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · cases T with
    | zero => exact ⟨0, fun t ↦ t.elim0⟩
    | succ T' =>
      obtain ⟨t0, _, ht0⟩ := Finset.univ.exists_min_image
        (fun t : Fin (T' + 1) ↦ M.dayAhead t n) Finset.univ_nonempty
      exact ⟨Fin.castSucc t0, fun t ↦ by
        simp only [canonicalSupplyGrid_castSucc]
        exact max_le (hSupClear t n) ((min_le_right _ _).trans (ht0 t (Finset.mem_univ t)))⟩
  · cases T with
    | zero => exact ⟨0, fun t ↦ t.elim0⟩
    | succ T' =>
      obtain ⟨t0, _, ht0⟩ := Finset.univ.exists_max_image
        (fun t : Fin (T' + 1) ↦ M.dayAhead t n) Finset.univ_nonempty
      exact ⟨Fin.castSucc t0, fun t ↦ by
        simp only [canonicalDemandGrid_castSucc, min_eq_right (hDemClear t0 n)]
        exact (ht0 t (Finset.mem_univ t)).trans (le_max_right _ _)⟩

private lemma singleton_grid_sum {P : ℕ} [DecidableEq (Fin P)] (q0 : Fin P)
    (d : Fin P → ℝ) (v : ℝ) : (∑ q, d q * (if q = q0 then v else 0)) = d q0 * v := by
  simp [Finset.sum_ite_eq']

section SampleVDominance
variable {T N : ℕ} (M : MarketSample T N) (B : NodalVolumeBounds N) (P : BoxPriceBounds N)

/-- **Self-Scheduling Embedding (`sample-V` into single-segment `sample-VP` MILP)**: when
`pSupMin n ≤ M.dayAhead t n ≤ pDemMax n`, every feasible `sample-V` solution lifts to a
single-segment convergence bid `b` in `sample-VP` (Eq. (6)) with identical sample revenues. -/
theorem sampleVLP_feasible_to_vpSampleMILP
    (hPBox : ∀ n, P.pSupMin n ≤ P.pSupMax n ∧ P.pDemMin n ≤ P.pDemMax n)
    (hSupClear : ∀ t n, P.pSupMin n ≤ M.dayAhead t n)
    (hDemClear : ∀ t n, M.dayAhead t n ≤ P.pDemMax n)
    (K rho : ℝ) {wSup wDem : Fin N → ℝ}
    (hw : IsFeasibleSampleVLP M
      {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
      K rho wSup wDem) :
    ∃ b : ConvergenceBid 1 N,
      IsFeasibleVPSampleMILP M (nodalVolumeSet B 1)
        (orderedPriceSet (P.toPriceBounds 1)) K rho b ∧
      (∀ t : Fin T,
        clearedRevenue b (spread M t) (M.dayAhead t) = sampleVLPRevenue M wSup wDem t) := by
  rcases hw with ⟨hwGrid, hwCVaR⟩
  let b : ConvergenceBid 1 N :=
    { supplyVol := fun _ n ↦ wSup n
      supplyPrice := fun _ n ↦ P.pSupMin n
      demandVol := fun _ n ↦ wDem n
      demandPrice := fun _ n ↦ P.pDemMax n }
  have hRev : ∀ t : Fin T,
      clearedRevenue b (spread M t) (M.dayAhead t) = sampleVLPRevenue M wSup wDem t := fun t ↦ by
    rw [clearedRevenue_eq_sum_nodes_segments, sampleVLPRevenue_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp only [b, hSupClear t n, hDemClear t n, ↓reduceIte]
  refine ⟨b, ?_, hRev⟩
  · rw [isFeasibleVPSampleMILP_iff, mem_nodalVolumeSet_iff, mem_orderedPriceSet_iff]
    simp only [BoxPriceBounds.toPriceBounds_supplyMin, BoxPriceBounds.toPriceBounds_supplyMax,
      BoxPriceBounds.toPriceBounds_demandMin, BoxPriceBounds.toPriceBounds_demandMax,
      BoxPriceBounds.toPriceBounds_supplyMinGap, BoxPriceBounds.toPriceBounds_demandMinGap]
    refine ⟨hwGrid, ⟨fun _ n ↦ ⟨le_rfl, (hPBox n).1⟩, fun _ n ↦ ⟨(hPBox n).2, le_rfl⟩,
      fun s h _ ↦ ?_, fun s h _ ↦ ?_⟩, ?_⟩
    · fin_cases s; omega
    · fin_cases s; omega
    · rwa [(funext hRev : (fun t ↦ clearedRevenue b (spread M t) (M.dayAhead t)) = _)]

/-- **Self-Scheduling vs. Single-Segment MILP Dominance**: when `pSupMin ≤ M.dayAhead ≤ pDemMax`,
box price intervals are nonempty, and `sample-V` is feasible, `sampleVLPVal ≤ vpSampleMILPVal`. -/
theorem sampleVLP_val_le_vpSampleMILP_val
    (hPBox : ∀ n, P.pSupMin n ≤ P.pSupMax n ∧ P.pDemMin n ≤ P.pDemMax n)
    (hSupClear : ∀ t n, P.pSupMin n ≤ M.dayAhead t n)
    (hDemClear : ∀ t n, M.dayAhead t n ≤ P.pDemMax n)
    (K rho : ℝ)
    (hFeas : ∃ wSup wDem : Fin N → ℝ, IsFeasibleSampleVLP M
      {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
      K rho wSup wDem) :
    sampleVLPVal M {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
        K rho ≤
      vpSampleMILPVal M (nodalVolumeSet B 1) (orderedPriceSet (P.toPriceBounds 1)) K rho := by
  obtain ⟨wSup0, wDem0, hw0⟩ := hFeas
  have hBdd : BddAbove (vpSampleMILPObj M ''
      {b | IsFeasibleVPSampleMILP M (nodalVolumeSet B 1)
        (orderedPriceSet (P.toPriceBounds 1)) K rho b}) := by
    obtain ⟨U, hU⟩ := bddAbove_sampleVPLP M
      (canonicalSupplyGrid M P.pSupMin P.pSupMax)
      (canonicalDemandGrid M P.pDemMin P.pDemMax) B K rho
    refine ⟨U, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨wS, wD, hwG, hRev⟩ := vpSampleMILP_feasible_to_sampleVPLP M B P K rho hb
    refine (le_of_eq ?_).trans (hU ⟨(wS, wD), hwG, rfl⟩)
    simp only [vpSampleMILPObj_apply, sampleVPLPObj_apply, hRev]
  rw [sampleVLPVal_def, vpSampleMILPVal_def]
  refine csSup_le_csSup hBdd ⟨sampleVLPObj M wSup0 wDem0, (wSup0, wDem0), hw0, rfl⟩ ?_
  rintro _ ⟨⟨wSup, wDem⟩, hw, rfl⟩
  obtain ⟨b, hb, hRev⟩ :=
    sampleVLP_feasible_to_vpSampleMILP M B P hPBox hSupClear hDemClear K rho hw
  exact ⟨b, hb, by simp only [vpSampleMILPObj_apply, sampleVLPObj_apply, hRev]⟩

/-- **Self-Scheduling Embedding (`sample-V` into `sample-VP` LP)**: whenever clearance prices lie
in `[pSupMin n, pSupMax n]` and `[pDemMin n, pDemMax n]` covering `M.dayAhead t n`, every
feasible `sample-V` solution embeds into `sample-VP` on the canonical `(T + 1)`-point grids
with identical sample revenues. -/
theorem sampleVLP_feasible_to_sampleVPLP
    (hSupClear : ∀ t n, P.pSupMin n ≤ M.dayAhead t n)
    (hDemClear : ∀ t n, M.dayAhead t n ≤ P.pDemMax n)
    (K rho : ℝ) {wSup wDem : Fin N → ℝ}
    (hw : IsFeasibleSampleVLP M
      {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
      K rho wSup wDem) :
    ∃ (wSupGrid : Fin (T + 1) → Fin N → ℝ) (wDemGrid : Fin (T + 1) → Fin N → ℝ),
      IsFeasibleSampleVPLP M (canonicalSupplyGrid M P.pSupMin P.pSupMax)
        (canonicalDemandGrid M P.pDemMin P.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho wSupGrid wDemGrid ∧
      (∀ t : Fin T,
        sampleVPLPRevenue M (canonicalSupplyGrid M P.pSupMin P.pSupMax)
          (canonicalDemandGrid M P.pDemMin P.pDemMax) wSupGrid wDemGrid t =
          sampleVLPRevenue M wSup wDem t) := by
  classical
  rw [isFeasibleSampleVLP_iff] at hw
  rcases hw with ⟨hwGrid, hwCVaR⟩
  change IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ wSup) (fun _ : Fin 1 ↦ wDem) at hwGrid
  obtain ⟨hqSup, hqDem⟩ := exists_canonical_always_clear M P.pSupMin P.pSupMax P.pDemMin P.pDemMax
    hSupClear hDemClear
  let wSupGrid : Fin (T + 1) → Fin N → ℝ := fun q n ↦ if q = (hqSup n).choose then wSup n else 0
  let wDemGrid : Fin (T + 1) → Fin N → ℝ := fun q n ↦ if q = (hqDem n).choose then wDem n else 0
  have hRev : ∀ t : Fin T, sampleVPLPRevenue M (canonicalSupplyGrid M P.pSupMin P.pSupMax)
      (canonicalDemandGrid M P.pDemMin P.pDemMax) wSupGrid wDemGrid t =
      sampleVLPRevenue M wSup wDem t := fun t ↦ by
    rw [sampleVPLPRevenue_apply, sampleVLPRevenue_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [wSupGrid, wDemGrid]
    rw [singleton_grid_sum, singleton_grid_sum, clearedSupplyDelta_apply, clearedDemandDelta_apply,
      ite_eq_left ((hqSup n).choose_spec t), ite_eq_left ((hqDem n).choose_spec t)]
    ring
  refine ⟨wSupGrid, wDemGrid, ?_, hRev⟩
  · rw [isFeasibleSampleVPLP_iff]
    refine ⟨?_, ?_⟩
    · change IsFeasibleGridVolumes B wSupGrid wDemGrid
      rw [isFeasibleGridVolumes_iff] at hwGrid ⊢
      rcases hwGrid with ⟨hSup0, hDem0, hBoxSup, hBoxDem, hCap, hNetMin, hNetMax⟩
      simp only [Fin.forall_fin_one, Fin.sum_univ_one] at hSup0 hDem0 hBoxSup hBoxDem
      simp only [Fin.sum_univ_one] at hCap hNetMin hNetMax
      have hSumS : ∀ n, ∑ q, wSupGrid q n = wSup n := fun n ↦ by simp [wSupGrid]
      have hSumD : ∀ n, ∑ q, wDemGrid q n = wDem n := fun n ↦ by simp [wDemGrid]
      simp_rw [hSumS, hSumD]
      exact ⟨fun q n ↦ by dsimp only [wSupGrid]; split_ifs; exacts [hSup0 n, le_rfl],
        fun q n ↦ by dsimp only [wDemGrid]; split_ifs; exacts [hDem0 n, le_rfl],
        hBoxSup, hBoxDem, hCap, hNetMin, hNetMax⟩
    · rwa [(funext hRev : sampleVPLPRevenue M (canonicalSupplyGrid M P.pSupMin P.pSupMax)
        (canonicalDemandGrid M P.pDemMin P.pDemMax) wSupGrid wDemGrid = _)]

/-- **`sample-V` vs. `sample-VP` Dominance Theorem**: when clearance prices lie in
`[P.pSupMin n, P.pSupMax n]` and `[P.pDemMin n, P.pDemMax n]` covering `M.dayAhead t n` and
`sample-V` is feasible, `sampleVLPVal ≤ sampleVPLPVal`. -/
theorem sampleVLP_val_le_sampleVPLP_val
    (hSupClear : ∀ t n, P.pSupMin n ≤ M.dayAhead t n)
    (hDemClear : ∀ t n, M.dayAhead t n ≤ P.pDemMax n)
    (K rho : ℝ)
    (hFeas : ∃ wSup wDem : Fin N → ℝ, IsFeasibleSampleVLP M
      {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
      K rho wSup wDem) :
    sampleVLPVal M {w | IsFeasibleGridVolumes B (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
        K rho ≤
      sampleVPLPVal M (canonicalSupplyGrid M P.pSupMin P.pSupMax)
        (canonicalDemandGrid M P.pDemMin P.pDemMax)
        {w | IsFeasibleGridVolumes B w.1 w.2} K rho := by
  obtain ⟨wSup0, wDem0, hw0⟩ := hFeas
  rw [sampleVLPVal_def, sampleVPLPVal_def]
  refine csSup_le_csSup (bddAbove_sampleVPLP M _ _ B K rho)
    ⟨sampleVLPObj M wSup0 wDem0, (wSup0, wDem0), hw0, rfl⟩ ?_
  rintro _ ⟨⟨wSup, wDem⟩, hw, rfl⟩
  obtain ⟨wSupG, wDemG, hwG, hRev⟩ :=
    sampleVLP_feasible_to_sampleVPLP M B P hSupClear hDemClear K rho hw
  exact ⟨(wSupG, wDemG), hwG, by simp only [sampleVPLPObj_apply, sampleVLPObj_apply, hRev]⟩

end SampleVDominance

/-! ### `sample-P` Opportunistic Models (Eqs. 17–18, Supply & Demand) -/

section SamplePSupplyMILPDefs
variable {T N : ℕ} (M : MarketSample T N)

/-- Sample-average revenue objective of the single-node supply `sample-P` MILP (Eq. (17)). -/
noncomputable def dnlSupplyMILPObj (n : Fin N) (pSup : ℝ) : ℝ :=
  (∑ t, if pSup ≤ M.dayAhead t n then spread M t n else 0) / T

theorem dnlSupplyMILPObj_def (n : Fin N) (pSup : ℝ) :
    dnlSupplyMILPObj M n pSup = (∑ t, if pSup ≤ M.dayAhead t n then spread M t n else 0) / T := by
  rfl

@[simp, grind =]
theorem dnlSupplyMILPObj_apply (n : Fin N) (pSup : ℝ) :
    dnlSupplyMILPObj M n pSup = (∑ t, if pSup ≤ M.dayAhead t n then spread M t n else 0) / T := by
  rfl

/-- Feasibility predicate for the single-node supply `sample-P` MILP (Eq. (17)) at node `n`. -/
def IsFeasibleDNLSupplyMILP (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pSup : ℝ) : Prop :=
  (pMin ≤ pSup ∧ pSup ≤ pMax) ∧
    IsSampleCVaRFeasible T K rhoTilde (fun t ↦ if pSup ≤ M.dayAhead t n then spread M t n else 0)

theorem isFeasibleDNLSupplyMILP_def (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pSup : ℝ) :
    IsFeasibleDNLSupplyMILP M pMin pMax n K rhoTilde pSup ↔ (pMin ≤ pSup ∧ pSup ≤ pMax) ∧
      IsSampleCVaRFeasible T K rhoTilde
        (fun t ↦ if pSup ≤ M.dayAhead t n then spread M t n else 0) :=
  Iff.rfl

@[grind =]
theorem isFeasibleDNLSupplyMILP_iff (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pSup : ℝ) :
    IsFeasibleDNLSupplyMILP M pMin pMax n K rhoTilde pSup ↔ (pMin ≤ pSup ∧ pSup ≤ pMax) ∧
      IsSampleCVaRFeasible T K rhoTilde
        (fun t ↦ if pSup ≤ M.dayAhead t n then spread M t n else 0) :=
  Iff.rfl

/-- Optimal objective value of the single-node supply `sample-P` MILP (Eq. (17)). -/
noncomputable def dnlSupplyMILPVal (pMin pMax : ℝ) (n : Fin N) (K rhoTilde : ℝ) : ℝ :=
  sSup (dnlSupplyMILPObj M n '' {pSup | IsFeasibleDNLSupplyMILP M pMin pMax n K rhoTilde pSup})

end SamplePSupplyMILPDefs

section SamplePDemandMILPDefs
variable {T N : ℕ} (M : MarketSample T N)

/-- Sample-average revenue objective of the single-node demand `sample-P` MILP (unit volume `-1`
MWh clearing whenever `λ_t^n ≤ pDem`, yielding `-Δ_t^n`). -/
noncomputable def dnlDemandMILPObj (n : Fin N) (pDem : ℝ) : ℝ :=
  (∑ t, if M.dayAhead t n ≤ pDem then -spread M t n else 0) / T

theorem dnlDemandMILPObj_def (n : Fin N) (pDem : ℝ) :
    dnlDemandMILPObj M n pDem =
      (∑ t, if M.dayAhead t n ≤ pDem then -spread M t n else 0) / T := by
  rfl

@[simp, grind =]
theorem dnlDemandMILPObj_apply (n : Fin N) (pDem : ℝ) :
    dnlDemandMILPObj M n pDem =
      (∑ t, if M.dayAhead t n ≤ pDem then -spread M t n else 0) / T := by
  rfl

/-- Feasibility predicate for the single-node demand `sample-P` MILP at node `n`. -/
def IsFeasibleDNLDemandMILP (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pDem : ℝ) : Prop :=
  (pMin ≤ pDem ∧ pDem ≤ pMax) ∧
    IsSampleCVaRFeasible T K rhoTilde (fun t ↦ if M.dayAhead t n ≤ pDem then -spread M t n else 0)

theorem isFeasibleDNLDemandMILP_def (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pDem : ℝ) :
    IsFeasibleDNLDemandMILP M pMin pMax n K rhoTilde pDem ↔ (pMin ≤ pDem ∧ pDem ≤ pMax) ∧
      IsSampleCVaRFeasible T K rhoTilde
        (fun t ↦ if M.dayAhead t n ≤ pDem then -spread M t n else 0) :=
  Iff.rfl

@[grind =]
theorem isFeasibleDNLDemandMILP_iff (pMin pMax : ℝ) (n : Fin N) (K rhoTilde pDem : ℝ) :
    IsFeasibleDNLDemandMILP M pMin pMax n K rhoTilde pDem ↔ (pMin ≤ pDem ∧ pDem ≤ pMax) ∧
      IsSampleCVaRFeasible T K rhoTilde
        (fun t ↦ if M.dayAhead t n ≤ pDem then -spread M t n else 0) :=
  Iff.rfl

/-- Optimal objective value of the single-node demand `sample-P` MILP at node `n`. -/
noncomputable def dnlDemandMILPVal (pMin pMax : ℝ) (n : Fin N) (K rhoTilde : ℝ) : ℝ :=
  sSup (dnlDemandMILPObj M n '' {pDem | IsFeasibleDNLDemandMILP M pMin pMax n K rhoTilde pDem})

end SamplePDemandMILPDefs

section SamplePSupplyLPDefs
variable {T P N : ℕ} (M : MarketSample T N) (pSupGrid : Fin P → Fin N → ℝ) (n : Fin N)

/-- Sample revenue sequence at node `n` for unit-bounded supply grid weights `w : Fin P → ℝ`. -/
noncomputable def samplePLPRevenue (w : Fin P → ℝ) (t : Fin T) : ℝ :=
  ∑ q, clearedSupplyDelta M pSupGrid t q n * w q

theorem samplePLPRevenue_def (w : Fin P → ℝ) (t : Fin T) :
    samplePLPRevenue M pSupGrid n w t = ∑ q, clearedSupplyDelta M pSupGrid t q n * w q := by
  rfl

@[simp, grind =]
theorem samplePLPRevenue_apply (w : Fin P → ℝ) (t : Fin T) :
    samplePLPRevenue M pSupGrid n w t = ∑ q, clearedSupplyDelta M pSupGrid t q n * w q := by
  rfl

/-- Feasibility predicate for the single-node supply `sample-P` LP (Eq. (18)) at node `n`. -/
def IsFeasibleSamplePLP (K rhoTilde : ℝ) (w : Fin P → ℝ) : Prop :=
  (∀ q, 0 ≤ w q) ∧ (∑ q, w q ≤ 1) ∧
    IsSampleCVaRFeasible T K rhoTilde (samplePLPRevenue M pSupGrid n w)

theorem isFeasibleSamplePLP_def (K rhoTilde : ℝ) (w : Fin P → ℝ) :
    IsFeasibleSamplePLP M pSupGrid n K rhoTilde w ↔ (∀ q, 0 ≤ w q) ∧ (∑ q, w q ≤ 1) ∧
      IsSampleCVaRFeasible T K rhoTilde (samplePLPRevenue M pSupGrid n w) :=
  Iff.rfl

@[grind =]
theorem isFeasibleSamplePLP_iff (K rhoTilde : ℝ) (w : Fin P → ℝ) :
    IsFeasibleSamplePLP M pSupGrid n K rhoTilde w ↔ (∀ q, 0 ≤ w q) ∧ (∑ q, w q ≤ 1) ∧
      IsSampleCVaRFeasible T K rhoTilde (samplePLPRevenue M pSupGrid n w) :=
  Iff.rfl

/-- Sample-average revenue objective of the single-node supply `sample-P` LP (Eq. (18)). -/
noncomputable def samplePLPObj (w : Fin P → ℝ) : ℝ :=
  (∑ t, samplePLPRevenue M pSupGrid n w t) / T

theorem samplePLPObj_def (w : Fin P → ℝ) :
    samplePLPObj M pSupGrid n w = (∑ t, samplePLPRevenue M pSupGrid n w t) / T := by
  rfl

@[simp, grind =]
theorem samplePLPObj_apply (w : Fin P → ℝ) :
    samplePLPObj M pSupGrid n w = (∑ t, samplePLPRevenue M pSupGrid n w t) / T := by
  rfl

end SamplePSupplyLPDefs

/-- Optimal objective value of the single-node supply `sample-P` LP (Eq. (18)). -/
noncomputable def samplePLPVal {T P N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) : ℝ :=
  sSup (samplePLPObj M pSupGrid n '' {w | IsFeasibleSamplePLP M pSupGrid n K rhoTilde w})

section SamplePDemandLPDefs
variable {T P N : ℕ} (M : MarketSample T N) (pDemGrid : Fin P → Fin N → ℝ) (n : Fin N)

/-- Sample revenue sequence at node `n` for unit-bounded demand grid weights `w : Fin P → ℝ`. -/
noncomputable def samplePDemandLPRevenue (w : Fin P → ℝ) (t : Fin T) : ℝ :=
  ∑ q, clearedDemandDelta M pDemGrid t q n * w q

theorem samplePDemandLPRevenue_def (w : Fin P → ℝ) (t : Fin T) :
    samplePDemandLPRevenue M pDemGrid n w t = ∑ q, clearedDemandDelta M pDemGrid t q n * w q := by
  rfl

@[simp, grind =]
theorem samplePDemandLPRevenue_apply (w : Fin P → ℝ) (t : Fin T) :
    samplePDemandLPRevenue M pDemGrid n w t = ∑ q, clearedDemandDelta M pDemGrid t q n * w q := by
  rfl

/-- Feasibility predicate for the single-node demand `sample-P` LP at node `n`. -/
def IsFeasibleSamplePDemandLP (K rhoTilde : ℝ) (w : Fin P → ℝ) : Prop :=
  (∀ q, w q ≤ 0) ∧ (∑ q, (-w q) ≤ 1) ∧
    IsSampleCVaRFeasible T K rhoTilde (samplePDemandLPRevenue M pDemGrid n w)

theorem isFeasibleSamplePDemandLP_def (K rhoTilde : ℝ) (w : Fin P → ℝ) :
    IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde w ↔ (∀ q, w q ≤ 0) ∧ (∑ q, (-w q) ≤ 1) ∧
      IsSampleCVaRFeasible T K rhoTilde (samplePDemandLPRevenue M pDemGrid n w) :=
  Iff.rfl

@[grind =]
theorem isFeasibleSamplePDemandLP_iff (K rhoTilde : ℝ) (w : Fin P → ℝ) :
    IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde w ↔ (∀ q, w q ≤ 0) ∧ (∑ q, (-w q) ≤ 1) ∧
      IsSampleCVaRFeasible T K rhoTilde (samplePDemandLPRevenue M pDemGrid n w) :=
  Iff.rfl

/-- Sample-average revenue objective of the single-node demand `sample-P` LP. -/
noncomputable def samplePDemandLPObj (w : Fin P → ℝ) : ℝ :=
  (∑ t, samplePDemandLPRevenue M pDemGrid n w t) / T

theorem samplePDemandLPObj_def (w : Fin P → ℝ) :
    samplePDemandLPObj M pDemGrid n w = (∑ t, samplePDemandLPRevenue M pDemGrid n w t) / T := by
  rfl

@[simp, grind =]
theorem samplePDemandLPObj_apply (w : Fin P → ℝ) :
    samplePDemandLPObj M pDemGrid n w = (∑ t, samplePDemandLPRevenue M pDemGrid n w t) / T := by
  rfl

end SamplePDemandLPDefs

/-- Optimal objective value of the single-node demand `sample-P` LP at node `n`. -/
noncomputable def samplePDemandLPVal {T P N : ℕ} (M : MarketSample T N)
    (pDemGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) : ℝ :=
  sSup (samplePDemandLPObj M pDemGrid n ''
    {w | IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde w})

/-- Upper bound on `samplePLPObj` over feasible single-node supply grid weights. -/
theorem bddAbove_samplePLP {T P N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) :
    BddAbove (samplePLPObj M pSupGrid n ''
      {w | IsFeasibleSamplePLP M pSupGrid n K rhoTilde w}) := by
  refine ⟨(∑ t, |spread M t n|) / T, ?_⟩
  rintro _ ⟨w, ⟨hw0, hw1, _⟩, rfl⟩
  rw [samplePLPObj_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg T)
  rw [samplePLPRevenue_apply]
  calc
    ∑ q, clearedSupplyDelta M pSupGrid t q n * w q
        ≤ ∑ q, |spread M t n| * w q := Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (by
            rw [clearedSupplyDelta_apply]
            split_ifs
            · exact le_abs_self _
            · exact abs_nonneg _) (hw0 q)
    _ = |spread M t n| * ∑ q, w q := (Finset.mul_sum _ _ _).symm
    _ ≤ |spread M t n| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
    _ = |spread M t n| := mul_one _

/-- Upper bound on `samplePDemandLPObj` over feasible single-node demand grid weights. -/
theorem bddAbove_samplePDemandLP {T P N : ℕ} (M : MarketSample T N)
    (pDemGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) :
    BddAbove (samplePDemandLPObj M pDemGrid n ''
      {w | IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde w}) := by
  refine ⟨(∑ t, |spread M t n|) / T, ?_⟩
  rintro _ ⟨w, ⟨hw0, hw1, _⟩, rfl⟩
  rw [samplePDemandLPObj_apply]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg T)
  rw [samplePDemandLPRevenue_apply]
  calc
    ∑ q, clearedDemandDelta M pDemGrid t q n * w q
        = ∑ q, (-clearedDemandDelta M pDemGrid t q n) * (-w q) :=
          Finset.sum_congr rfl fun q _ ↦ by ring
    _ ≤ ∑ q, |spread M t n| * (-w q) := Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (by
            rw [clearedDemandDelta_apply]
            split_ifs
            · exact neg_le_abs _
            · simp) (neg_nonneg.mpr (hw0 q))
    _ = |spread M t n| * ∑ q, (-w q) := (Finset.mul_sum _ _ _).symm
    _ ≤ |spread M t n| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
    _ = |spread M t n| := mul_one _

/-- Convexity of the single-node supply `sample-P` LP feasible weight set (Eq. (18)). -/
theorem convex_samplePLP_feasible {T P N : ℕ} (M : MarketSample T N)
    (pSupGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) :
    Convex ℝ {w : Fin P → ℝ | IsFeasibleSamplePLP M pSupGrid n K rhoTilde w} := by
  rw [convex_iff_add_mem]
  rintro w₁ ⟨h0₁, h1₁, hc₁⟩ w₂ ⟨h0₂, h1₂, hc₂⟩ a b ha hb hab
  refine ⟨fun q ↦ add_nonneg (mul_nonneg ha (h0₁ q)) (mul_nonneg hb (h0₂ q)), ?_, ?_⟩
  · have hsum : ∑ q, (a • w₁ + b • w₂) q = a * ∑ q, w₁ q + b * ∑ q, w₂ q := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    calc
      a * ∑ q, w₁ q + b * ∑ q, w₂ q ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1₁ ha) (mul_le_mul_of_nonneg_left h1₂ hb)
      _ = 1 := by linear_combination hab
  · have hRev : samplePLPRevenue M pSupGrid n (a • w₁ + b • w₂) =
        fun t ↦ a * samplePLPRevenue M pSupGrid n w₁ t +
          b * samplePLPRevenue M pSupGrid n w₂ t := by
      ext t
      simp only [samplePLPRevenue_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hRev]
    have hcomb := isSampleCVaRFeasible_add_mul hc₁ hc₂ ha hb
    rwa [(by linear_combination rhoTilde * hab : a * rhoTilde + b * rhoTilde = rhoTilde)] at hcomb

/-- Convexity of the single-node demand `sample-P` LP feasible weight set. -/
theorem convex_samplePDemandLP_feasible {T P N : ℕ} (M : MarketSample T N)
    (pDemGrid : Fin P → Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ) :
    Convex ℝ {w : Fin P → ℝ | IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde w} := by
  rw [convex_iff_add_mem]
  rintro w₁ ⟨h0₁, h1₁, hc₁⟩ w₂ ⟨h0₂, h1₂, hc₂⟩ a b ha hb hab
  refine ⟨fun q ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h0₁ q))
      (mul_nonpos_of_nonneg_of_nonpos hb (h0₂ q)), ?_, ?_⟩
  · have hsum : ∑ q, -(a • w₁ + b • w₂) q = a * ∑ q, (-w₁ q) + b * ∑ q, (-w₂ q) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]
    calc
      a * ∑ q, (-w₁ q) + b * ∑ q, (-w₂ q) ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1₁ ha) (mul_le_mul_of_nonneg_left h1₂ hb)
      _ = 1 := by linear_combination hab
  · have hRev : samplePDemandLPRevenue M pDemGrid n (a • w₁ + b • w₂) =
        fun t ↦ a * samplePDemandLPRevenue M pDemGrid n w₁ t +
          b * samplePDemandLPRevenue M pDemGrid n w₂ t := by
      ext t
      simp only [samplePDemandLPRevenue_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hRev]
    have hcomb := isSampleCVaRFeasible_add_mul hc₁ hc₂ ha hb
    rwa [(by linear_combination rhoTilde * hab : a * rhoTilde + b * rhoTilde = rhoTilde)] at hcomb

section SamplePDominance
variable {T N : ℕ} (M : MarketSample T N) (pMin pMax : Fin N → ℝ) (n : Fin N) (K rhoTilde : ℝ)

/-- **Supply `sample-P` MILP-to-LP Embedding**: every feasible price `pSup` of the single-node
supply MILP (Eq. (17)) maps to a feasible unit-weight vector `w` of the single-node supply LP
(Eq. (18)) on `canonicalSupplyGrid` with the exact same sample revenue vector. -/
theorem dnlSupplyMILP_feasible_to_samplePLP {pSup : ℝ}
    (hp : IsFeasibleDNLSupplyMILP M (pMin n) (pMax n) n K rhoTilde pSup) :
    ∃ w : Fin (T + 1) → ℝ,
      IsFeasibleSamplePLP M (canonicalSupplyGrid M pMin pMax) n K rhoTilde w ∧
      (∀ t : Fin T, samplePLPRevenue M (canonicalSupplyGrid M pMin pMax) n w t =
        if pSup ≤ M.dayAhead t n then spread M t n else 0) := by
  classical
  rcases hp with ⟨⟨hpMin, hpMax⟩, hpCVaR⟩
  obtain ⟨q0, hq0⟩ := exists_canonicalSupplyGrid_idx M pMin pMax n hpMin hpMax
  let w : Fin (T + 1) → ℝ := fun q ↦ if q = q0 then 1 else 0
  have hRev : ∀ t : Fin T, samplePLPRevenue M (canonicalSupplyGrid M pMin pMax) n w t =
      if pSup ≤ M.dayAhead t n then spread M t n else 0 := fun t ↦ by
    rw [samplePLPRevenue_apply]
    dsimp only [w]
    simp only [singleton_grid_sum q0, clearedSupplyDelta_apply, hq0 t, mul_one]
  refine ⟨w, ⟨fun q ↦ by dsimp only [w]; split_ifs <;> norm_num, by simp [w], ?_⟩, hRev⟩
  rwa [(funext hRev : samplePLPRevenue M (canonicalSupplyGrid M pMin pMax) n w = _)]

/-- **Supply `sample-P` Value Inequality**: `dnlSupplyMILPVal ≤ samplePLPVal` whenever the
single-node supply MILP (Eq. (17)) is feasible. -/
theorem dnlSupplyMILP_val_le_samplePLP_val
    (hFeas : ∃ pSup : ℝ, IsFeasibleDNLSupplyMILP M (pMin n) (pMax n) n K rhoTilde pSup) :
    dnlSupplyMILPVal M (pMin n) (pMax n) n K rhoTilde ≤
      samplePLPVal M (canonicalSupplyGrid M pMin pMax) n K rhoTilde := by
  obtain ⟨p0, hp0⟩ := hFeas
  refine csSup_le_csSup (bddAbove_samplePLP M _ n K rhoTilde)
    ⟨dnlSupplyMILPObj M n p0, p0, hp0, rfl⟩ ?_
  rintro _ ⟨pSup, hp, rfl⟩
  obtain ⟨w, hw, hRev⟩ := dnlSupplyMILP_feasible_to_samplePLP M pMin pMax n K rhoTilde hp
  exact ⟨w, hw, by simp only [samplePLPObj_apply, dnlSupplyMILPObj_apply, hRev]⟩

/-- **Demand `sample-P` MILP-to-LP Embedding**: every feasible price `pDem` of the single-node
demand MILP maps to a feasible unit-weight vector `w` of the single-node demand LP on
`canonicalDemandGrid` with the exact same sample revenue vector. -/
theorem dnlDemandMILP_feasible_to_samplePDemandLP {pDem : ℝ}
    (hp : IsFeasibleDNLDemandMILP M (pMin n) (pMax n) n K rhoTilde pDem) :
    ∃ w : Fin (T + 1) → ℝ,
      IsFeasibleSamplePDemandLP M (canonicalDemandGrid M pMin pMax) n K rhoTilde w ∧
      (∀ t : Fin T, samplePDemandLPRevenue M (canonicalDemandGrid M pMin pMax) n w t =
        if M.dayAhead t n ≤ pDem then -spread M t n else 0) := by
  classical
  rcases hp with ⟨⟨hpMin, hpMax⟩, hpCVaR⟩
  obtain ⟨q0, hq0⟩ := exists_canonicalDemandGrid_idx M pMin pMax n hpMin hpMax
  let w : Fin (T + 1) → ℝ := fun q ↦ if q = q0 then -1 else 0
  have hRev : ∀ t : Fin T, samplePDemandLPRevenue M (canonicalDemandGrid M pMin pMax) n w t =
      if M.dayAhead t n ≤ pDem then -spread M t n else 0 := fun t ↦ by
    rw [samplePDemandLPRevenue_apply]
    dsimp only [w]
    rw [singleton_grid_sum q0, clearedDemandDelta_apply]
    simp only [hq0 t]
    split_ifs <;> ring
  refine ⟨w, ⟨fun q ↦ by dsimp only [w]; split_ifs <;> norm_num, by simp [w], ?_⟩, hRev⟩
  rwa [(funext hRev : samplePDemandLPRevenue M (canonicalDemandGrid M pMin pMax) n w = _)]

/-- **Demand `sample-P` Value Inequality**: `dnlDemandMILPVal ≤ samplePDemandLPVal` whenever
the single-node demand MILP is feasible. -/
theorem dnlDemandMILP_val_le_samplePDemandLP_val
    (hFeas : ∃ pDem : ℝ, IsFeasibleDNLDemandMILP M (pMin n) (pMax n) n K rhoTilde pDem) :
    dnlDemandMILPVal M (pMin n) (pMax n) n K rhoTilde ≤
      samplePDemandLPVal M (canonicalDemandGrid M pMin pMax) n K rhoTilde := by
  obtain ⟨p0, hp0⟩ := hFeas
  refine csSup_le_csSup (bddAbove_samplePDemandLP M _ n K rhoTilde)
    ⟨dnlDemandMILPObj M n p0, p0, hp0, rfl⟩ ?_
  rintro _ ⟨pDem, hp, rfl⟩
  obtain ⟨w, hw, hRev⟩ := dnlDemandMILP_feasible_to_samplePDemandLP M pMin pMax n K rhoTilde hp
  exact ⟨w, hw, by simp only [samplePDemandLPObj_apply, dnlDemandMILPObj_apply, hRev]⟩

end SamplePDominance

/-- Counterexample showing that Eq. (18) (`sample-P` LP) is a strict relaxation of Eq. (17)
(`sample-P` MILP): on `T = 2, N = 1, K = 1, ρ̃ = 2` with `dayAhead = ![10, 10]` and
`realTime = ![14, 2]`, the unit-volume MILP optimal value is `0` whereas a convex weight
combination summing to `1` in the `sample-P` LP achieves `1`. -/
theorem samplePLP_gt_dnlSupplyMILP_fin2 :
    let M : MarketSample 2 1 :=
      { dayAhead := fun _ _ ↦ 10
        realTime := fun t _ ↦ if t.1 = 0 then 14 else 2 }
    let pMin : Fin 1 → ℝ := fun _ ↦ 0
    let pMax : Fin 1 → ℝ := fun _ ↦ 50
    dnlSupplyMILPVal M 0 50 0 1 2 = 0 ∧
    (1 : ℝ) ≤ samplePLPVal M (canonicalSupplyGrid M pMin pMax) 0 1 2 := by
  intro M pMin pMax
  have h20 : IsFeasibleDNLSupplyMILP M 0 50 0 1 2 20 := by
    rw [isFeasibleDNLSupplyMILP_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [isSampleCVaRFeasible_iff]
    refine ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
    simp [M]
    norm_num
  have hpGt : ∀ pSup, IsFeasibleDNLSupplyMILP M 0 50 0 1 2 pSup → 10 < pSup := by
    intro pSup hpSup
    rw [isFeasibleDNLSupplyMILP_iff] at hpSup
    obtain ⟨_, hpCVaR⟩ := hpSup
    rw [isSampleCVaRFeasible_iff] at hpCVaR
    rcases hpCVaR with ⟨_, z, tau, hObj, hz, hzr⟩
    by_contra hle
    have hp10 : pSup ≤ 10 := not_lt.mp hle
    have hzr0 := hzr 0
    have hz1 := hz 1
    simp only [M, spread_apply, Fin.sum_univ_two, div_one] at hObj hzr0
    simp only [hp10, ↓reduceIte] at hzr0
    norm_num at hzr0
    linarith
  have h20Obj : dnlSupplyMILPObj M 0 20 = 0 := by
    simp [dnlSupplyMILPObj_apply, M]
    norm_num
  have hBdd0 : ∀ x ∈ dnlSupplyMILPObj M 0 '' {pSup | IsFeasibleDNLSupplyMILP M 0 50 0 1 2 pSup},
      x ≤ 0 := by
    rintro _ ⟨pSup, hpFeas, rfl⟩
    have hpNot : ∀ t : Fin 2, ¬ pSup ≤ M.dayAhead t 0 := fun t ↦ by
      simpa [M] using hpGt pSup hpFeas
    simp [dnlSupplyMILPObj_apply, hpNot]
  have hMILP0 : dnlSupplyMILPVal M 0 50 0 1 2 = 0 :=
    le_antisymm (csSup_le ⟨0, 20, h20, h20Obj⟩ hBdd0)
      (le_csSup ⟨0, hBdd0⟩ ⟨20, h20, h20Obj⟩)
  refine ⟨hMILP0, ?_⟩
  let w : Fin 3 → ℝ := fun q ↦ if q.1 = 0 then 1 / 2 else if q.1 = 2 then 1 / 2 else 0
  have hSum3 : ∀ f : Fin 3 → ℝ, ∑ q : Fin 3, f q = f 0 + f 1 + f 2 := fun f ↦ by
    simp [Fin.sum_univ_three, add_assoc]
  have hRev : ∀ t : Fin 2,
      samplePLPRevenue M (canonicalSupplyGrid M pMin pMax) 0 w t =
        if t.1 = 0 then -2 else 4 := fun t ↦ by
    fin_cases t <;>
    · rw [samplePLPRevenue_apply, hSum3]
      simp [canonicalSupplyGrid_def, clearedSupplyDelta_apply, spread_apply, M, pMin, pMax, w,
        Fin.snoc]
      norm_num
  have hwFeas : IsFeasibleSamplePLP M (canonicalSupplyGrid M pMin pMax) 0 1 2 w := by
    rw [isFeasibleSamplePLP_iff]
    refine ⟨fun q ↦ by dsimp only [w]; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [hSum3]
      simp [w]
      norm_num
    · rw [isSampleCVaRFeasible_iff]
      refine ⟨by norm_num, fun _ ↦ 0, -2, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
      rw [hRev t]
      split_ifs <;> norm_num
  have hObj : samplePLPObj M (canonicalSupplyGrid M pMin pMax) 0 w = 1 := by
    rw [samplePLPObj_apply, Fin.sum_univ_two, hRev 0, hRev 1]
    norm_num
  calc
    (1 : ℝ) = samplePLPObj M (canonicalSupplyGrid M pMin pMax) 0 w := hObj.symm
    _ ≤ samplePLPVal M (canonicalSupplyGrid M pMin pMax) 0 1 2 :=
      le_csSup (bddAbove_samplePLP M _ 0 1 2) ⟨w, hwFeas, rfl⟩

/-! ### `sample-P` Portfolio Embedding and `ρ = W * ρ̃` Dominance -/

section SamplePPortfolio
variable {T Psup Pdem N : ℕ} (M : MarketSample T N)
  (pSupGrid : Fin Psup → Fin N → ℝ) (pDemGrid : Fin Pdem → Fin N → ℝ)
  (B : NodalVolumeBounds N) (W K rhoTilde : ℝ)

/-- **`sample-P` Portfolio Embedding into `sample-VP` (`ρ = W * ρ̃`)**: scaling feasible per-node
`sample-P` LP weights at normalized risk level `ρ̃ ≥ 0` by allocations `cSup, cDem : Fin N → ℝ`
summing to at most `W` yields a feasible `sample-VP` portfolio at risk bound `ρ = W * ρ̃`. -/
theorem sampleP_portfolio_feasible_in_sampleVP
    (hK : 0 < K) (hrho : 0 ≤ rhoTilde)
    (wSupNode : Fin N → Fin Psup → ℝ) (wDemNode : Fin N → Fin Pdem → ℝ)
    (hwSup : ∀ n, IsFeasibleSamplePLP M pSupGrid n K rhoTilde (wSupNode n))
    (hwDem : ∀ n, IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde (wDemNode n))
    (cSup cDem : Fin N → ℝ) (hcSup0 : ∀ n, 0 ≤ cSup n) (hcDem0 : ∀ n, 0 ≤ cDem n)
    (hcSum : ∑ n, (cSup n + cDem n) ≤ W)
    (hSupBox : ∀ n, B.nodeSupplyMin n ≤ 0 ∧ cSup n ≤ B.nodeSupplyMax n)
    (hDemBox : ∀ n, B.nodeDemandMin n ≤ -cDem n ∧ 0 ≤ B.nodeDemandMax n)
    (hWCap : W ≤ B.totalVolCap) (hNet : B.netVolMin ≤ -W ∧ W ≤ B.netVolMax) :
    let wSup : Fin Psup → Fin N → ℝ := fun q n ↦ cSup n * wSupNode n q
    let wDem : Fin Pdem → Fin N → ℝ := fun q n ↦ cDem n * wDemNode n q
    IsFeasibleSampleVPLP M pSupGrid pDemGrid {w | IsFeasibleGridVolumes B w.1 w.2}
      K (W * rhoTilde) wSup wDem ∧
    sampleVPLPObj M pSupGrid pDemGrid wSup wDem =
      ∑ n, (cSup n * samplePLPObj M pSupGrid n (wSupNode n) +
        cDem n * samplePDemandLPObj M pDemGrid n (wDemNode n)) := by
  classical
  intro wSup wDem
  simp only [isFeasibleSamplePLP_iff] at hwSup
  simp only [isFeasibleSamplePDemandLP_iff] at hwDem
  have hSupBd : ∀ n, 0 ≤ cSup n * ∑ q, wSupNode n q ∧ cSup n * ∑ q, wSupNode n q ≤ cSup n :=
    fun n ↦ ⟨mul_nonneg (hcSup0 n) (Finset.sum_nonneg fun q _ ↦ (hwSup n).1 q),
      mul_le_of_le_one_right (hcSup0 n) (hwSup n).2.1⟩
  have hDemBd : ∀ n, -cDem n ≤ cDem n * ∑ q, wDemNode n q ∧ cDem n * ∑ q, wDemNode n q ≤ 0 :=
    fun n ↦ by
      have hneg : ∑ q, (-wDemNode n q) ≤ 1 := (hwDem n).2.1
      rw [Finset.sum_neg_distrib] at hneg
      have hge1 : -1 ≤ ∑ q, wDemNode n q := by linarith
      have hle : cDem n * (-1) ≤ cDem n * ∑ q, wDemNode n q :=
        mul_le_mul_of_nonneg_left hge1 (hcDem0 n)
      exact ⟨by linarith, mul_nonpos_of_nonneg_of_nonpos (hcDem0 n)
        (Finset.sum_nonpos fun q _ ↦ (hwDem n).1 q)⟩
  have hRev : ∀ t : Fin T, sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem t =
      ∑ n, (cSup n * samplePLPRevenue M pSupGrid n (wSupNode n) t +
        cDem n * samplePDemandLPRevenue M pDemGrid n (wDemNode n) t) := fun t ↦ by
    rw [sampleVPLPRevenue_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [wSup, wDem, samplePLPRevenue_apply, samplePDemandLPRevenue_apply, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [isFeasibleSampleVPLP_iff]
    refine ⟨?_, ?_⟩
    · change IsFeasibleGridVolumes B wSup wDem
      rw [isFeasibleGridVolumes_iff]
      have hSumS : ∀ n, ∑ q, wSup q n = cSup n * ∑ q, wSupNode n q := fun n ↦
        (Finset.mul_sum _ _ _).symm
      have hSumD : ∀ n, ∑ q, wDem q n = cDem n * ∑ q, wDemNode n q := fun n ↦
        (Finset.mul_sum _ _ _).symm
      simp_rw [hSumS, hSumD]
      refine ⟨fun q n ↦ mul_nonneg (hcSup0 n) ((hwSup n).1 q),
        fun q n ↦ mul_nonpos_of_nonneg_of_nonpos (hcDem0 n) ((hwDem n).1 q),
        fun n ↦ ⟨(hSupBox n).1.trans (hSupBd n).1, (hSupBd n).2.trans (hSupBox n).2⟩,
        fun n ↦ ⟨(hDemBox n).1.trans (hDemBd n).1, (hDemBd n).2.trans (hDemBox n).2⟩,
        (Finset.sum_le_sum fun n _ ↦ by linarith [(hSupBd n).2, (hDemBd n).1]).trans
          (hcSum.trans hWCap), ?_,
        (Finset.sum_le_sum fun n _ ↦ by
          linarith [(hSupBd n).2, (hDemBd n).2, hcDem0 n]).trans (hcSum.trans hNet.2)⟩
      refine hNet.1.trans ((neg_le_neg hcSum).trans ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun n _ ↦ by linarith [(hSupBd n).1, (hDemBd n).1, hcSup0 n]
    · have hCVaRAdd := isSampleCVaRFeasible_add_mul
          (isSampleCVaRFeasible_sum Finset.univ hK (fun _ : Fin N ↦ rhoTilde) cSup
            (fun n ↦ samplePLPRevenue M pSupGrid n (wSupNode n)) (fun n _ ↦ hcSup0 n)
            (fun n _ ↦ (hwSup n).2.2))
          (isSampleCVaRFeasible_sum Finset.univ hK (fun _ : Fin N ↦ rhoTilde) cDem
            (fun n ↦ samplePDemandLPRevenue M pDemGrid n (wDemNode n)) (fun n _ ↦ hcDem0 n)
            (fun n _ ↦ (hwDem n).2.2)) zero_le_one zero_le_one
      rw [isSampleCVaRFeasible_iff] at hCVaRAdd
      obtain ⟨_, z, tau, hO, hz, hr⟩ := hCVaRAdd
      have hf : 1 * (∑ n, cSup n * rhoTilde) + 1 * (∑ n, cDem n * rhoTilde) =
          (∑ n, (cSup n + cDem n)) * rhoTilde := by
        simp only [one_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hRev' : sampleVPLPRevenue M pSupGrid pDemGrid wSup wDem =
          fun t ↦ 1 * ∑ n, cSup n * samplePLPRevenue M pSupGrid n (wSupNode n) t +
            1 * ∑ n, cDem n * samplePDemandLPRevenue M pDemGrid n (wDemNode n) t := by
        ext t
        rw [hRev t, Finset.sum_add_distrib, one_mul, one_mul]
      rw [hRev', isSampleCVaRFeasible_iff]
      exact ⟨hK, z, tau, hO.trans (hf ▸ mul_le_mul_of_nonneg_right hcSum hrho), hz, hr⟩
  · simp only [sampleVPLPObj_apply, samplePLPObj_apply, samplePDemandLPObj_apply]
    simp_rw [hRev]
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div]
      ring

/-- **`sample-P` Portfolio Value Dominance**: the scaled expected revenue of any feasible
per-node `sample-P` portfolio at normalized risk `ρ̃ ≥ 0` is at most `sampleVPLPVal` at
portfolio risk bound `ρ = W * ρ̃`. -/
theorem sampleP_portfolio_val_le_sampleVPLP_val
    (hK : 0 < K) (hrho : 0 ≤ rhoTilde)
    (wSupNode : Fin N → Fin Psup → ℝ) (wDemNode : Fin N → Fin Pdem → ℝ)
    (hwSup : ∀ n, IsFeasibleSamplePLP M pSupGrid n K rhoTilde (wSupNode n))
    (hwDem : ∀ n, IsFeasibleSamplePDemandLP M pDemGrid n K rhoTilde (wDemNode n))
    (cSup cDem : Fin N → ℝ) (hcSup0 : ∀ n, 0 ≤ cSup n) (hcDem0 : ∀ n, 0 ≤ cDem n)
    (hcSum : ∑ n, (cSup n + cDem n) ≤ W)
    (hSupBox : ∀ n, B.nodeSupplyMin n ≤ 0 ∧ cSup n ≤ B.nodeSupplyMax n)
    (hDemBox : ∀ n, B.nodeDemandMin n ≤ -cDem n ∧ 0 ≤ B.nodeDemandMax n)
    (hWCap : W ≤ B.totalVolCap) (hNet : B.netVolMin ≤ -W ∧ W ≤ B.netVolMax) :
    ∑ n, (cSup n * samplePLPObj M pSupGrid n (wSupNode n) +
      cDem n * samplePDemandLPObj M pDemGrid n (wDemNode n)) ≤
      sampleVPLPVal M pSupGrid pDemGrid {w | IsFeasibleGridVolumes B w.1 w.2} K
        (W * rhoTilde) := by
  obtain ⟨hFeas, hObj⟩ := sampleP_portfolio_feasible_in_sampleVP M pSupGrid pDemGrid B W K
    rhoTilde hK hrho wSupNode wDemNode hwSup hwDem cSup cDem hcSup0 hcDem0 hcSum hSupBox hDemBox
    hWCap hNet
  rw [← hObj, sampleVPLPVal_def]
  exact le_csSup (bddAbove_sampleVPLP M pSupGrid pDemGrid B K (W * rhoTilde)) ⟨(_, _), hFeas, rfl⟩

end SamplePPortfolio

/-! ### Non-Degenerate 2-Period, 2-Node Benchmark Witnesses -/

/-- Non-degenerate 2-period, 2-node market sample dataset with day-ahead LMPs `[[30, 25], [20, 35]]`
and real-time LMPs `[[26, 28], [22, 31]]` (spreads `[[4, -3], [-2, 4]]`). -/
def sampleMarket2x2 : MarketSample 2 2 where
  dayAhead t n := if t.1 = 0 then (if n.1 = 0 then 30 else 25) else (if n.1 = 0 then 20 else 35)
  realTime t n := if t.1 = 0 then (if n.1 = 0 then 26 else 28) else (if n.1 = 0 then 22 else 31)

/-- Non-degenerate nodal-aggregate volume bounds on `2` nodes. -/
def sampleNodalBounds2 : NodalVolumeBounds 2 where
  nodeSupplyMin _ := 0
  nodeSupplyMax _ := 30
  nodeDemandMin _ := -30
  nodeDemandMax _ := 0
  totalVolCap := 60
  netVolMin := -10
  netVolMax := 10

/-- Non-degenerate box price bounds on `2` nodes covering `[10, 50]`. -/
def sampleBoxPriceBounds2 : BoxPriceBounds 2 where
  pSupMin _ := 10
  pSupMax _ := 50
  pDemMin _ := 10
  pDemMax _ := 50

/-- Non-vacuity witness showing `sampleBid2x2` (from `BidCurves`) is feasible in the
`sample-VP` MILP (Eq. (6)) on `sampleMarket2x2` at `K = 1` and `rho = 100`. -/
theorem exists_feasible_sampleVP_witness :
    IsFeasibleVPSampleMILP sampleMarket2x2 (nodalVolumeSet sampleNodalBounds2 2)
      (orderedPriceSet (sampleBoxPriceBounds2.toPriceBounds 2)) 1 100 sampleBid2x2 := by
  rw [isFeasibleVPSampleMILP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_nodalVolumeSet_iff, isFeasibleGridVolumes_iff]
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, sampleBid2x2_supplyVol,
      sampleBid2x2_demandVol, sampleNodalBounds2]
    norm_num
  · rw [mem_orderedPriceSet_iff]
    refine ⟨fun s n ↦ ?_, fun s n ↦ ?_, fun s h n ↦ ?_, fun s h n ↦ ?_⟩
    · fin_cases s <;> fin_cases n <;>
        simp [sampleBid2x2_supplyPrice, sampleBoxPriceBounds2] <;> norm_num
    · fin_cases s <;> fin_cases n <;>
        simp [sampleBid2x2_demandPrice, sampleBoxPriceBounds2] <;> norm_num
    · fin_cases s
      · fin_cases n <;> simp [sampleBid2x2_supplyPrice, sampleBoxPriceBounds2] <;> norm_num
      · dsimp at h; omega
    · fin_cases s
      · fin_cases n <;> simp [sampleBid2x2_demandPrice, sampleBoxPriceBounds2] <;> norm_num
      · dsimp at h; omega
  · rw [isSampleCVaRFeasible_iff]
    refine ⟨by norm_num, fun _ ↦ 0, -100, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
    fin_cases t <;>
      simp only [clearedRevenue_def, blockClearedSupply_def, blockClearedDemand_def,
        Fin.sum_univ_two, sampleBid2x2_supplyVol, sampleBid2x2_supplyPrice,
        sampleBid2x2_demandVol, sampleBid2x2_demandPrice, sampleMarket2x2, spread_apply] <;>
      norm_num

/-- Non-vacuity witness showing feasibility of `sample-V` (`IsFeasibleSampleVLP`) with nonzero
supply and demand volumes `wSup = ![5, 0]`, `wDem = ![0, -2]` on `sampleMarket2x2` at `K = 1` and
`rho = 20`, yielding strictly positive expected revenue `4`. -/
theorem exists_feasible_sampleV_witness :
    let wSup : Fin 2 → ℝ := ![5, 0]
    let wDem : Fin 2 → ℝ := ![0, -2]
    IsFeasibleSampleVLP sampleMarket2x2
      {w | IsFeasibleGridVolumes sampleNodalBounds2 (fun _ : Fin 1 ↦ w.1) (fun _ : Fin 1 ↦ w.2)}
      1 20 wSup wDem ∧
    sampleVLPObj sampleMarket2x2 wSup wDem = 4 := by
  intro wSup wDem
  have hRev0 : sampleVLPRevenue sampleMarket2x2 wSup wDem 0 = 26 := by
    simp [sampleVLPRevenue_apply, Fin.sum_univ_two, wSup, wDem, sampleMarket2x2, spread_apply]
    norm_num
  have hRev1 : sampleVLPRevenue sampleMarket2x2 wSup wDem 1 = -18 := by
    simp [sampleVLPRevenue_apply, Fin.sum_univ_two, wSup, wDem, sampleMarket2x2, spread_apply]
    norm_num
  rw [isFeasibleSampleVLP_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change IsFeasibleGridVolumes sampleNodalBounds2 _ _
    rw [isFeasibleGridVolumes_iff]
    simp only [Fin.forall_fin_two, Fin.sum_univ_one, wSup, wDem, sampleNodalBounds2]
    norm_num
  · rw [isSampleCVaRFeasible_iff]
    refine ⟨by norm_num, fun _ ↦ 0, -20, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
    fin_cases t
    · change -20 - sampleVLPRevenue sampleMarket2x2 wSup wDem 0 ≤ 0; rw [hRev0]; norm_num
    · change -20 - sampleVLPRevenue sampleMarket2x2 wSup wDem 1 ≤ 0; rw [hRev1]; norm_num
  · rw [sampleVLPObj_apply, Fin.sum_univ_two, hRev0, hRev1]
    norm_num

/-- Joint non-vacuity witness instantiating all hypotheses of
`sampleP_portfolio_feasible_in_sampleVP` on `sampleMarket2x2` (`W = 10`, `K = 1`, `ρ̃ = 2`,
`ρ = W * ρ̃ = 20`), with nonzero supply allocation `cSup = ![5, 0]` and demand allocation
`cDem = ![0, 5]` yielding `35 / 2 ≤ sampleVPLPVal`. -/
theorem exists_feasible_sampleP_portfolio_witness :
    (35 / 2 : ℝ) ≤ sampleVPLPVal sampleMarket2x2
      (canonicalSupplyGrid sampleMarket2x2 sampleBoxPriceBounds2.pSupMin
        sampleBoxPriceBounds2.pSupMax)
      (canonicalDemandGrid sampleMarket2x2 sampleBoxPriceBounds2.pDemMin
        sampleBoxPriceBounds2.pDemMax)
      {w | IsFeasibleGridVolumes sampleNodalBounds2 w.1 w.2} 1 (10 * 2) := by
  let pSupGrid := canonicalSupplyGrid sampleMarket2x2 sampleBoxPriceBounds2.pSupMin
    sampleBoxPriceBounds2.pSupMax
  let pDemGrid := canonicalDemandGrid sampleMarket2x2 sampleBoxPriceBounds2.pDemMin
    sampleBoxPriceBounds2.pDemMax
  let wSupNode : Fin 2 → Fin 3 → ℝ := fun n q ↦
    if n.1 = 0 ∧ q.1 = 0 then 1 else 0
  let wDemNode : Fin 2 → Fin 3 → ℝ := fun n q ↦
    if n.1 = 1 ∧ q.1 = 0 then -1 else 0
  let cSup : Fin 2 → ℝ := ![5, 0]
  let cDem : Fin 2 → ℝ := ![0, 5]
  have hSum3 : ∀ f : Fin 3 → ℝ, ∑ q : Fin 3, f q = f 0 + f 1 + f 2 := fun f ↦ by
    simp [Fin.sum_univ_three, add_assoc]
  have hwSup : ∀ n : Fin 2, IsFeasibleSamplePLP sampleMarket2x2 pSupGrid n 1 2 (wSupNode n) := by
    intro n
    rw [isFeasibleSamplePLP_iff]
    refine ⟨fun q ↦ by dsimp only [wSupNode]; split_ifs <;> norm_num, ?_, ?_⟩
    · fin_cases n <;> (rw [hSum3]; simp [wSupNode])
    · rw [isSampleCVaRFeasible_iff]
      refine ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
      fin_cases n
      · fin_cases t <;>
        · rw [samplePLPRevenue_apply, hSum3]
          simp [pSupGrid, canonicalSupplyGrid_def, clearedSupplyDelta_apply, spread_apply,
            sampleMarket2x2, sampleBoxPriceBounds2, wSupNode, Fin.snoc]
          norm_num
      · fin_cases t <;>
        · rw [samplePLPRevenue_apply, hSum3]
          simp [wSupNode]
  have hwDem : ∀ n : Fin 2,
      IsFeasibleSamplePDemandLP sampleMarket2x2 pDemGrid n 1 2 (wDemNode n) := by
    intro n
    rw [isFeasibleSamplePDemandLP_iff]
    refine ⟨fun q ↦ by dsimp only [wDemNode]; split_ifs <;> norm_num, ?_, ?_⟩
    · fin_cases n <;> (rw [hSum3]; simp [wDemNode])
    · rw [isSampleCVaRFeasible_iff]
      refine ⟨by norm_num, fun _ ↦ 0, 0, by simp, fun _ ↦ le_rfl, fun t ↦ ?_⟩
      fin_cases n
      · fin_cases t <;>
        · rw [samplePDemandLPRevenue_apply, hSum3]
          simp [wDemNode]
      · fin_cases t <;>
        · rw [samplePDemandLPRevenue_apply, hSum3]
          simp [pDemGrid, canonicalDemandGrid_def, clearedDemandDelta_apply, spread_apply,
            sampleMarket2x2, sampleBoxPriceBounds2, wDemNode, Fin.snoc]
          norm_num
  have hDom := sampleP_portfolio_val_le_sampleVPLP_val sampleMarket2x2 pSupGrid pDemGrid
    sampleNodalBounds2 10 1 2 (by norm_num) (by norm_num) wSupNode wDemNode hwSup hwDem cSup cDem
    (fun n ↦ by fin_cases n <;> norm_num [cSup])
    (fun n ↦ by fin_cases n <;> norm_num [cDem])
    (by simp [Fin.sum_univ_two, cSup, cDem]; norm_num)
    (fun n ↦ by fin_cases n <;> (dsimp [sampleNodalBounds2, cSup]; norm_num))
    (fun n ↦ by fin_cases n <;> (dsimp [sampleNodalBounds2, cDem]; norm_num))
    (by dsimp [sampleNodalBounds2]; norm_num)
    (by dsimp [sampleNodalBounds2]; norm_num)
  have hObjVal : ∑ n, (cSup n * samplePLPObj sampleMarket2x2 pSupGrid n (wSupNode n) +
      cDem n * samplePDemandLPObj sampleMarket2x2 pDemGrid n (wDemNode n)) = 35 / 2 := by
    rw [Fin.sum_univ_two]
    simp only [cSup, cDem, samplePLPObj_apply, samplePDemandLPObj_apply, Fin.sum_univ_two,
      samplePLPRevenue_apply, samplePDemandLPRevenue_apply, hSum3]
    simp [pSupGrid, pDemGrid, canonicalSupplyGrid_def, canonicalDemandGrid_def,
      clearedSupplyDelta_apply, clearedDemandDelta_apply, spread_apply, sampleMarket2x2,
      sampleBoxPriceBounds2, wSupNode, wDemNode, Fin.snoc]
    norm_num
  exact hObjVal ▸ hDom

end Papers.arxiv_2210_06543
