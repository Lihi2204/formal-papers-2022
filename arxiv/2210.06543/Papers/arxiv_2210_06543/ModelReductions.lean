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

public import Papers.arxiv_2210_06543.GeneralFramework
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic

/-!
# V-Model and P-Model Reductions, Coherent Risk Bounds, and Figure 1 Analysis

Formalization of the self-scheduling (V-model) and opportunistic (P-model) reductions from
Mones and Lovett, "A General Stochastic Optimization Framework for Convergence Bidding"
(`arXiv:2210.06543v4`), Sections II-C, II-E, II-F, and `figures/vp_v_p_models.pdf` (Figure 1):

1. **V-model marginalization, single-segment collapse, and dominance (Eqs. (9)–(10))**:
   `vModelRevenue`, `vModel_marginal_law_eq`, `vModel_expectedRevenue_eq_marginal`,
   `vModel_expectedShortfall_eq_marginal`, `vModel_variance_eq_marginal`,
   `collapseToSingleSegmentBid`, `vModel_multiSegment_collapse`, `IsFeasibleVModel`, `vModelVal`,
   `IsFeasibleVModelESSO`, `vModelESSOVal`, `vModelGeneralVal_le_returnGeneralSOVal`, and
   `vModelESSOVal_le_returnESSOVal`.
2. **P-model decomposition and Eq. (15)/(16) optimization**: `pModelNodeSupplyRev`,
   `pModelNodeDemandRev`, `pModelNodeRev`, `pModelBid`, `bidClearedRevenue_pModel_eq_sum_nodes`,
   `nodalMarginal`, `pModel_expectedRevenue_eq_sum_marginals`, `IsFeasiblePModel`, `pModelVal`,
   `pModelGeneralSO`, `pModel_feasible_iff_returnGeneralSO`, `pModelVal_eq_returnGeneralSOVal`,
   `pModelVal_le_returnGeneralSOVal`, `IsFeasiblePModelESSO`, `pModelESSOVal`.
3. **Coherent risk subadditivity on `Lp ℝ 1 P` and Figure 1 comparison**:
   `coherentRisk_finset_sum_le`, `coherentRisk_pModel_le_sum_nodes`,
   `expectedShortfall_pModel_le_sum_nodes`, `expectedShortfall_pModel_le_sum_nodalMarginals`,
   `expectedShortfall_pModel_le_sum_marginals`, `IsFeasibleFig1PModel`, `fig1PModelVal`,
   `IsFeasibleFig1PModelESSO`, `fig1PModelESSOVal`, `fig1PModel_expectedRevenue_eq_pModel`,
   `fig1PModel_expectedShortfall_feasible_implies_pModel`, `fig1PModelESSOVal_le_pModelESSOVal`.
4. **Benchmarks and counterexamples (correlated and independent-node)**:
   `samplePModelBid2`, `sampleReturnESSO_feasible`,
   `strict_expectedShortfall_pModel_lt_sum_marginals`,
   `strict_expectedShortfall_pModel_lt_sum_marginals_indep`, and
   `fig1_infeasible_pModel_feasible_indep`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`), Sections II-C
(`figures/vp_v_p_models.pdf`, Figure 1), II-E (Eqs. (9)–(10)), and II-F (Eqs. (15)–(16)).

## Formalization Notes

Figure 1 (`figures/vp_v_p_models.pdf`) writes the P-model constraint as a sum of nodal marginal
risks `∑_n G_{p(Δ^n, λ^n)}[...] ≤ 0` under `p(Δ, λ) → ∏_n p(Δ^n, λ^n)`, whereas Eq. (15)
applies `G_{p(Δ, λ)}[...]` jointly. Even for `rvExpectedShortfall` under an exact product measure
`∏_n p(Δ^n, λ^n)`, the Figure 1 nodal sum upper-bounds the joint risk and can be strictly greater
(`strict_expectedShortfall_pModel_lt_sum_marginals_indep`, `fig1_infeasible_pModel_feasible_indep`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_06543

/-! ### Self-Scheduling (V-Model) Marginalization and Single-Segment Collapse -/

/-- Self-scheduling (V-model) cleared portfolio revenue `(wSup + wDem)^T Δ` for total nodal supply
volumes `wSup`, total nodal demand volumes `wDem`, and spread vector `delta`. -/
def vModelRevenue {N : ℕ} (wSup wDem : Fin N → ℝ) (delta : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, (wSup n + wDem n) * delta.ofLp n

theorem vModelRevenue_def {N : ℕ} (wSup wDem : Fin N → ℝ) (delta : EuclideanSpace ℝ (Fin N)) :
    vModelRevenue wSup wDem delta = ∑ n : Fin N, (wSup n + wDem n) * delta.ofLp n := by
  rfl

@[simp, grind =]
theorem vModelRevenue_apply {N : ℕ} (wSup wDem : Fin N → ℝ) (delta : EuclideanSpace ℝ (Fin N)) :
    vModelRevenue wSup wDem delta = ∑ n : Fin N, (wSup n + wDem n) * delta.ofLp n := by
  rfl

/-- Inner-product representation `⟪WithLp.toLp 2 (wSup + wDem), delta⟫` of `vModelRevenue`. -/
theorem vModelRevenue_eq_inner {N : ℕ} (wSup wDem : Fin N → ℝ)
    (delta : EuclideanSpace ℝ (Fin N)) :
    vModelRevenue wSup wDem delta = ⟪WithLp.toLp 2 (wSup + wDem), delta⟫ := by
  rw [vModelRevenue_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hAt : (WithLp.toLp 2 (wSup + wDem)).ofLp n = wSup n + wDem n := rfl
  rw [hAt]
  simp [mul_comm]

/-- For any nodal volume vectors `wSup` and `wDem`, `vModelRevenue wSup wDem` is Borel measurable
on `EuclideanSpace ℝ (Fin N)`. -/
theorem measurable_vModelRevenue {N : ℕ} (wSup wDem : Fin N → ℝ) :
    Measurable (vModelRevenue wSup wDem) := by
  rw [funext (vModelRevenue_apply wSup wDem)]
  refine Finset.measurable_sum Finset.univ fun n _ ↦ ?_
  exact measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).measurable

/-- When all supply and demand segments of bid `b` clear `P`-almost surely, `bidClearedRevenue b`
equals `vModelRevenue` applied to the aggregated nodal supply and demand volumes `P`-a.e. -/
theorem bidClearedRevenue_ae_eq_vModelRevenue {S N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid S N)
    (hSup : ∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n)
    (hDem : ∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) :
    bidClearedRevenue b =ᵐ[P]
      fun ω ↦ vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n)
        (fun n ↦ ∑ s, b.demandVol s n) ω.1 := by
  have hSupAll : ∀ᵐ ω ∂P, ∀ s n, b.supplyPrice s n ≤ ω.2.ofLp n :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr (hSup s)
  have hDemAll : ∀ᵐ ω ∂P, ∀ s n, ω.2.ofLp n ≤ b.demandPrice s n :=
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr (hDem s)
  filter_upwards [hSupAll, hDemAll] with ω hωSup hωDem
  rw [bidClearedRevenue_apply, clearedRevenue_eq_sum_nodes_segments, vModelRevenue_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hNode : (∑ s : Fin S,
      ((if b.supplyPrice s n ≤ ω.2.ofLp n then b.supplyVol s n else 0) +
        (if ω.2.ofLp n ≤ b.demandPrice s n then b.demandVol s n else 0)) * ω.1.ofLp n) =
      ∑ s : Fin S, (b.supplyVol s n + b.demandVol s n) * ω.1.ofLp n := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ite_eq_left_iff.mpr (fun hNot ↦ False.elim (hNot (hωSup s n))),
      ite_eq_left_iff.mpr (fun hNot ↦ False.elim (hNot (hωDem s n)))]
  rw [hNode, ← Finset.sum_mul, Finset.sum_add_distrib]

/-- Pushforward distribution invariance (V-model marginalization): when all segments clear `P`-a.e.,
the pushforward law of `bidClearedRevenue b` under `P` equals the pushforward law of
`vModelRevenue` under the marginal distribution `P.map Prod.fst` of spread prices `Δ`. -/
theorem vModel_marginal_law_eq {S N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid S N)
    (hSup : ∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n)
    (hDem : ∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) :
    P.map (bidClearedRevenue b) =
      (P.map Prod.fst).map
        (vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n) (fun n ↦ ∑ s, b.demandVol s n)) := by
  rw [Measure.map_congr (bidClearedRevenue_ae_eq_vModelRevenue P b hSup hDem),
    Measure.map_map (measurable_vModelRevenue _ _) measurable_fst]
  rfl

/-- Expected revenue marginalization (Eq. (9)): when all segments clear `P`-a.e., the expected
cleared revenue under `P` equals the expected V-model revenue under `P.map Prod.fst`. -/
theorem vModel_expectedRevenue_eq_marginal {S N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid S N)
    (hSup : ∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n)
    (hDem : ∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) :
    ∫ ω, bidClearedRevenue b ω ∂P =
      ∫ delta, vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n)
        (fun n ↦ ∑ s, b.demandVol s n) delta ∂(P.map Prod.fst) := by
  rw [integral_congr_ae (bidClearedRevenue_ae_eq_vModelRevenue P b hSup hDem),
    integral_map measurable_fst.aemeasurable (measurable_vModelRevenue _ _).aestronglyMeasurable]

/-- Expected Shortfall marginalization: when all segments clear `P`-a.e., the Expected Shortfall of
portfolio loss `-bidClearedRevenue b` under `P` equals the Expected Shortfall of `-vModelRevenue`
under `P.map Prod.fst`. -/
theorem vModel_expectedShortfall_eq_marginal {S N : ℕ} (P : Measure (PricePairSpace N))
    (α : ℝ) (b : ConvergenceBid S N)
    (hSup : ∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n)
    (hDem : ∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) :
    ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) =
      ProbabilityTheory.rvExpectedShortfall (P.map Prod.fst) (1 - α)
        (fun delta ↦ -vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n)
          (fun n ↦ ∑ s, b.demandVol s n) delta) := by
  rw [ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.rvExpectedShortfall_apply]
  have hL : (fun ω : PricePairSpace N ↦ -bidClearedRevenue b ω) =
      (fun r : ℝ ↦ -r) ∘ (bidClearedRevenue b) := rfl
  have hR : (fun delta : EuclideanSpace ℝ (Fin N) ↦
      -vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n) (fun n ↦ ∑ s, b.demandVol s n) delta) =
      (fun r : ℝ ↦ -r) ∘
        (vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n) (fun n ↦ ∑ s, b.demandVol s n)) := rfl
  rw [hL, hR, ← Measure.map_map measurable_neg (measurable_bidClearedRevenue b),
    ← Measure.map_map measurable_neg (measurable_vModelRevenue _ _),
    vModel_marginal_law_eq P b hSup hDem]

/-- Variance marginalization: when all segments clear `P`-a.e., the variance of
`bidClearedRevenue b` under `P` equals the variance of `vModelRevenue` under `P.map Prod.fst`. -/
theorem vModel_variance_eq_marginal {S N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid S N)
    (hSup : ∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n)
    (hDem : ∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) :
    ProbabilityTheory.variance (bidClearedRevenue b) P =
      ProbabilityTheory.variance
        (vModelRevenue (fun n ↦ ∑ s, b.supplyVol s n) (fun n ↦ ∑ s, b.demandVol s n))
        (P.map Prod.fst) := by
  rw [ProbabilityTheory.variance_congr (bidClearedRevenue_ae_eq_vModelRevenue P b hSup hDem),
    ProbabilityTheory.variance_map (measurable_vModelRevenue _ _).aemeasurable
      measurable_fst.aemeasurable]
  rfl

/-- Collapse an `S`-segment convergence bid `b` into a single-segment bid (`ConvergenceBid 1 N`) by
summing segment volumes at each node and taking the worst-case segment bid prices (supremum of
supply prices and infimum of demand prices when `0 < S`). -/
noncomputable def collapseToSingleSegmentBid {S N : ℕ} (b : ConvergenceBid S N) :
    ConvergenceBid 1 N where
  supplyVol _ n := ∑ s : Fin S, b.supplyVol s n
  supplyPrice _ n := if h : 0 < S then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun s ↦ b.supplyPrice s n) else 0
  demandVol _ n := ∑ s : Fin S, b.demandVol s n
  demandPrice _ n := if h : 0 < S then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun s ↦ b.demandPrice s n) else 0

@[simp, grind =]
theorem collapseToSingleSegmentBid_supplyVol {S N : ℕ} (b : ConvergenceBid S N)
    (s : Fin 1) (n : Fin N) :
    (collapseToSingleSegmentBid b).supplyVol s n = ∑ j : Fin S, b.supplyVol j n := by rfl

@[simp, grind =]
theorem collapseToSingleSegmentBid_supplyPrice {S N : ℕ} (b : ConvergenceBid S N)
    (s : Fin 1) (n : Fin N) :
    (collapseToSingleSegmentBid b).supplyPrice s n =
      if h : 0 < S then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ b.supplyPrice j n)
      else 0 := by rfl

@[simp, grind =]
theorem collapseToSingleSegmentBid_demandVol {S N : ℕ} (b : ConvergenceBid S N)
    (s : Fin 1) (n : Fin N) :
    (collapseToSingleSegmentBid b).demandVol s n = ∑ j : Fin S, b.demandVol j n := by rfl

@[simp, grind =]
theorem collapseToSingleSegmentBid_demandPrice {S N : ℕ} (b : ConvergenceBid S N)
    (s : Fin 1) (n : Fin N) :
    (collapseToSingleSegmentBid b).demandPrice s n =
      if h : 0 < S then
        Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ b.demandPrice j n)
      else 0 := by rfl

/-- Collapsing a multi-segment bid preserves total nodal supply volume. -/
theorem collapseToSingleSegmentBid_sum_supplyVol {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    (∑ s : Fin 1, (collapseToSingleSegmentBid b).supplyVol s n) = ∑ s : Fin S, b.supplyVol s n :=
  Fin.sum_univ_one (fun s ↦ (collapseToSingleSegmentBid b).supplyVol s n)

/-- Collapsing a multi-segment bid preserves total nodal demand volume. -/
theorem collapseToSingleSegmentBid_sum_demandVol {S N : ℕ} (b : ConvergenceBid S N) (n : Fin N) :
    (∑ s : Fin 1, (collapseToSingleSegmentBid b).demandVol s n) = ∑ s : Fin S, b.demandVol s n :=
  Fin.sum_univ_one (fun s ↦ (collapseToSingleSegmentBid b).demandVol s n)

/-- Collapsing a sign-valid multi-segment bid preserves sign validity (`IsValidBid`). -/
theorem isValidBid_collapseToSingleSegmentBid {S N : ℕ} {b : ConvergenceBid S N}
    (hb : IsValidBid b) : IsValidBid (collapseToSingleSegmentBid b) := by
  rw [isValidBid_iff]
  simp only [collapseToSingleSegmentBid_supplyVol, collapseToSingleSegmentBid_demandVol]
  refine ⟨fun _ n ↦ Finset.sum_nonneg fun s _ ↦ hb.supplyVol_nonneg s n,
    fun _ n ↦ Finset.sum_nonpos fun s _ ↦ hb.demandVol_nonpos s n⟩

/-- Multi-segment V-model collapse: collapsing an `S`-segment bid `b` into `ConvergenceBid 1 N`
preserves total nodal volumes, `vModelRevenue`, and (under a.e. clearance) `bidClearedRevenue`. -/
theorem vModel_multiSegment_collapse {S N : ℕ} (b : ConvergenceBid S N) :
    let b1 := collapseToSingleSegmentBid b
    (∀ n, (∑ s : Fin 1, b1.supplyVol s n) = ∑ s : Fin S, b.supplyVol s n) ∧
    (∀ n, (∑ s : Fin 1, b1.demandVol s n) = ∑ s : Fin S, b.demandVol s n) ∧
    (∀ delta : EuclideanSpace ℝ (Fin N),
      vModelRevenue (fun n ↦ ∑ s : Fin 1, b1.supplyVol s n)
          (fun n ↦ ∑ s : Fin 1, b1.demandVol s n) delta =
        vModelRevenue (fun n ↦ ∑ s : Fin S, b.supplyVol s n)
          (fun n ↦ ∑ s : Fin S, b.demandVol s n) delta) ∧
    (∀ (P : Measure (PricePairSpace N)),
      (∀ s n, ∀ᵐ ω ∂P, b.supplyPrice s n ≤ ω.2.ofLp n) →
      (∀ s n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b.demandPrice s n) →
      bidClearedRevenue b1 =ᵐ[P] bidClearedRevenue b) := by
  intro b1
  refine ⟨collapseToSingleSegmentBid_sum_supplyVol b, collapseToSingleSegmentBid_sum_demandVol b,
    fun delta ↦ by simp [b1], fun P hSup hDem ↦ ?_⟩
  by_cases hS : 0 < S
  · have hSup1 : ∀ s : Fin 1, ∀ n : Fin N, ∀ᵐ ω ∂P, b1.supplyPrice s n ≤ ω.2.ofLp n := by
      intro s n
      have hAll : ∀ᵐ ω ∂P, ∀ j : Fin S, b.supplyPrice j n ≤ ω.2.ofLp n :=
        ae_all_iff.mpr fun j ↦ hSup j n
      filter_upwards [hAll] with ω hω
      simp only [b1, collapseToSingleSegmentBid_supplyPrice]
      split_ifs
      exact Finset.sup'_le _ _ fun j _ ↦ hω j
    have hDem1 : ∀ s : Fin 1, ∀ n : Fin N, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ b1.demandPrice s n := by
      intro s n
      have hAll : ∀ᵐ ω ∂P, ∀ j : Fin S, ω.2.ofLp n ≤ b.demandPrice j n :=
        ae_all_iff.mpr fun j ↦ hDem j n
      filter_upwards [hAll] with ω hω
      simp only [b1, collapseToSingleSegmentBid_demandPrice]
      split_ifs
      exact Finset.le_inf' _ _ fun j _ ↦ hω j
    have hAE1 := bidClearedRevenue_ae_eq_vModelRevenue P b1 hSup1 hDem1
    have hAE := bidClearedRevenue_ae_eq_vModelRevenue P b hSup hDem
    filter_upwards [hAE1, hAE] with ω h1 h2
    rw [h1, h2]
    simp [b1]
  · have hS0 : S = 0 := Nat.eq_zero_of_not_pos hS
    subst hS0
    filter_upwards with ω
    have hZ1 : bidClearedRevenue b1 ω = 0 :=
      bidClearedRevenue_zero_vol (fun _ _ ↦ by simp [b1]) (fun _ _ ↦ by simp [b1]) ω
    have hZ : bidClearedRevenue b ω = 0 :=
      bidClearedRevenue_zero_vol (fun s _ ↦ Fin.elim0 s) (fun s _ ↦ Fin.elim0 s) ω
    rw [hZ1, hZ]

/-! ### Self-Scheduling (V-Model) Optimization Problem (Eq. 10) and VP Dominance -/

/-- Lift a nodal volume constraint set `Wset ⊆ ℝ^N × ℝ^N` into single-segment bid volume matrices
`Fin 1 → Fin N → ℝ`. -/
def singleSegVolLift {N : ℕ} (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) :
    Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)) :=
  {w | (w.1 0, w.2 0) ∈ Wset}

@[simp, grind =]
theorem mem_singleSegVolLift_iff {N : ℕ} (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (w : (Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)) :
    w ∈ singleSegVolLift Wset ↔ (w.1 0, w.2 0) ∈ Wset :=
  Iff.rfl

/-- Feasibility predicate for the general self-scheduling (V-model) optimization problem
(Eq. (10), `main.tex:392-399`) under spread distribution `P_delta = p(Δ)`. -/
def IsFeasibleVModel {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (G_stat : Measure (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (wSup wDem : Fin N → ℝ) : Prop :=
  G_stat P_delta (fun delta ↦ vModelRevenue wSup wDem delta) ≤ 0 ∧ (wSup, wDem) ∈ Wset

theorem isFeasibleVModel_def {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (G_stat : Measure (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (wSup wDem : Fin N → ℝ) :
    IsFeasibleVModel P_delta G_stat Wset wSup wDem ↔
      G_stat P_delta (fun delta ↦ vModelRevenue wSup wDem delta) ≤ 0 ∧ (wSup, wDem) ∈ Wset :=
  Iff.rfl

@[grind =]
theorem isFeasibleVModel_iff {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (G_stat : Measure (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (wSup wDem : Fin N → ℝ) :
    IsFeasibleVModel P_delta G_stat Wset wSup wDem ↔
      G_stat P_delta (fun delta ↦ vModelRevenue wSup wDem delta) ≤ 0 ∧ (wSup, wDem) ∈ Wset :=
  Iff.rfl

/-- Optimal objective value of the general self-scheduling V-model (Eq. (10)). -/
noncomputable def vModelVal {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (F_stat G_stat : Measure (EuclideanSpace ℝ (Fin N)) → (EuclideanSpace ℝ (Fin N) → ℝ) → ℝ)
    (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  sSup ((fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ F_stat P_delta (vModelRevenue w.1 w.2)) ''
    {w | IsFeasibleVModel P_delta G_stat Wset w.1 w.2})

/-- Expected revenue of V-model volumes `(wSup, wDem)` under spread distribution `P_delta`. -/
noncomputable def vModelESSOExpectedRev {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (wSup wDem : Fin N → ℝ) : ℝ :=
  ∫ delta, vModelRevenue wSup wDem delta ∂P_delta

@[simp, grind =]
theorem vModelESSOExpectedRev_apply {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (wSup wDem : Fin N → ℝ) :
    vModelESSOExpectedRev P_delta wSup wDem = ∫ delta, vModelRevenue wSup wDem delta ∂P_delta := by
  rfl

/-- Feasibility predicate for the mean-Expected Shortfall self-scheduling V-model. -/
def IsFeasibleVModelESSO {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (wSup wDem : Fin N → ℝ) : Prop :=
  ProbabilityTheory.rvExpectedShortfall P_delta (1 - α)
      (fun delta ↦ -vModelRevenue wSup wDem delta) ≤ rho ∧
    (wSup, wDem) ∈ Wset

@[grind =]
theorem isFeasibleVModelESSO_iff {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) (wSup wDem : Fin N → ℝ) :
    IsFeasibleVModelESSO P_delta α rho Wset wSup wDem ↔
      ProbabilityTheory.rvExpectedShortfall P_delta (1 - α)
          (fun delta ↦ -vModelRevenue wSup wDem delta) ≤ rho ∧
        (wSup, wDem) ∈ Wset :=
  Iff.rfl

/-- Optimal expected revenue of the mean-Expected Shortfall self-scheduling V-model. -/
noncomputable def vModelESSOVal {N : ℕ} (P_delta : Measure (EuclideanSpace ℝ (Fin N)))
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ))) : ℝ :=
  sSup ((fun w : (Fin N → ℝ) × (Fin N → ℝ) ↦ vModelESSOExpectedRev P_delta w.1 w.2) ''
    {w | IsFeasibleVModelESSO P_delta α rho Wset w.1 w.2})

/-- Any V-model feasible volume pair lifts to a single-segment bid in `returnGeneralSO` when
clearing prices `(pSupClear, pDemClear) ∈ Pset` clear `P`-almost surely, preserving law-invariant
objective and risk functionals. -/
theorem vModel_feasible_to_returnGeneralSO {N : ℕ} (P : Measure (PricePairSpace N))
    (F_law G_law : Measure ℝ → ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSupClear pDemClear : Fin 1 → Fin N → ℝ) (hP : (pSupClear, pDemClear) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSupClear 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDemClear 0 n)
    {wSup wDem : Fin N → ℝ}
    (hw : IsFeasibleVModel (P.map Prod.fst) (fun Q f ↦ G_law (Q.map f)) Wset wSup wDem) :
    let b : ConvergenceBid 1 N :=
      { supplyVol := fun _ ↦ wSup
        supplyPrice := pSupClear
        demandVol := fun _ ↦ wDem
        demandPrice := pDemClear }
    IsFeasibleGeneralSO (returnGeneralSO P (fun Q f ↦ F_law (Q.map f))
        (fun Q f ↦ G_law (Q.map f)) (singleSegVolLift Wset) Pset) b ∧
      F_law (P.map (bidClearedRevenue b)) =
        F_law ((P.map Prod.fst).map (vModelRevenue wSup wDem)) := by
  intro b
  have hLaw : P.map (bidClearedRevenue b) =
      (P.map Prod.fst).map (vModelRevenue wSup wDem) := by
    simpa [b, Fin.sum_univ_one] using
      vModel_marginal_law_eq P b (fun s n ↦ by fin_cases s; exact hSup n)
        (fun s n ↦ by fin_cases s; exact hDem n)
  rw [isFeasibleGeneralSO_returnGeneralSO_iff, mem_singleSegVolLift_iff]
  refine ⟨⟨?_, hw.2, hP⟩, congrArg F_law hLaw⟩
  rw [hLaw]
  exact hw.1

private lemma returnGeneralSO_obj_eq {S N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) (b : ConvergenceBid S N) :
    (returnGeneralSO P F_stat G_stat Wset Pset).objFunctional
      (returnGeneralSO P F_stat G_stat Wset Pset).priceDist
      (fun ω ↦ (returnGeneralSO P F_stat G_stat Wset Pset).phi ω b) =
    F_stat P (fun ω ↦ bidClearedRevenue b ω) := by
  simp only [returnGeneralSO_def]

/-- **V-Model vs. VP-Model Dominance (General Law-Invariant Functionals)**: under `P`-a.e. clearing
prices `(pSupClear, pDemClear) ∈ Pset`, `vModelVal ≤ generalSOVal (returnGeneralSO ...)` whenever
the V-model is feasible and `returnGeneralSO` is bounded above. -/
theorem vModelGeneralVal_le_returnGeneralSOVal {N : ℕ} (P : Measure (PricePairSpace N))
    (F_law G_law : Measure ℝ → ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSupClear pDemClear : Fin 1 → Fin N → ℝ) (hP : (pSupClear, pDemClear) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSupClear 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDemClear 0 n)
    (hFeas : ∃ w : (Fin N → ℝ) × (Fin N → ℝ),
      IsFeasibleVModel (P.map Prod.fst) (fun Q f ↦ G_law (Q.map f)) Wset w.1 w.2)
    (hBdd : BddAbove ((fun b : ConvergenceBid 1 N ↦ F_law (P.map (bidClearedRevenue b))) ''
      {b | IsFeasibleGeneralSO (returnGeneralSO P (fun Q f ↦ F_law (Q.map f))
        (fun Q f ↦ G_law (Q.map f)) (singleSegVolLift Wset) Pset) b})) :
    vModelVal (P.map Prod.fst) (fun Q f ↦ F_law (Q.map f)) (fun Q f ↦ G_law (Q.map f)) Wset ≤
      generalSOVal (returnGeneralSO P (fun Q f ↦ F_law (Q.map f))
        (fun Q f ↦ G_law (Q.map f)) (singleSegVolLift Wset) Pset) := by
  obtain ⟨⟨wSup0, wDem0⟩, hw0⟩ := hFeas
  rw [vModelVal, generalSOVal_def]
  simp_rw [returnGeneralSO_obj_eq]
  refine csSup_le_csSup hBdd
    ⟨F_law ((P.map Prod.fst).map (vModelRevenue wSup0 wDem0)), ⟨wSup0, wDem0⟩, hw0, rfl⟩ ?_
  rintro _ ⟨⟨wSup, wDem⟩, hw, rfl⟩
  obtain ⟨hbFeas, hbEq⟩ := vModel_feasible_to_returnGeneralSO P F_law G_law Wset Pset
    pSupClear pDemClear hP hSup hDem hw
  exact ⟨_, hbFeas, hbEq⟩

/-- Every feasible V-model mean-Expected Shortfall portfolio embeds into `IsFeasibleReturnESSO`
under `P`-a.e. clearing prices `(pSupClear, pDemClear) ∈ Pset`. -/
theorem vModelESSO_feasible_to_returnESSO {N : ℕ} (P : Measure (PricePairSpace N))
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSupClear pDemClear : Fin 1 → Fin N → ℝ) (hP : (pSupClear, pDemClear) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSupClear 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDemClear 0 n)
    {wSup wDem : Fin N → ℝ} (hw : IsFeasibleVModelESSO (P.map Prod.fst) α rho Wset wSup wDem) :
    let b : ConvergenceBid 1 N :=
      { supplyVol := fun _ ↦ wSup
        supplyPrice := pSupClear
        demandVol := fun _ ↦ wDem
        demandPrice := pDemClear }
    IsFeasibleReturnESSO P α rho (singleSegVolLift Wset) Pset b ∧
      returnESSOExpectedRev P b = vModelESSOExpectedRev (P.map Prod.fst) wSup wDem := by
  intro b
  have hExp : returnESSOExpectedRev P b = vModelESSOExpectedRev (P.map Prod.fst) wSup wDem := by
    simpa [b, returnESSOExpectedRev_apply, vModelESSOExpectedRev_apply, Fin.sum_univ_one] using
      vModel_expectedRevenue_eq_marginal P b (fun s n ↦ by fin_cases s; exact hSup n)
        (fun s n ↦ by fin_cases s; exact hDem n)
  have hES : ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) =
      ProbabilityTheory.rvExpectedShortfall (P.map Prod.fst) (1 - α)
        (fun delta ↦ -vModelRevenue wSup wDem delta) := by
    simpa [b, Fin.sum_univ_one] using
      vModel_expectedShortfall_eq_marginal P α b (fun s n ↦ by fin_cases s; exact hSup n)
        (fun s n ↦ by fin_cases s; exact hDem n)
  rw [isFeasibleReturnESSO_iff, mem_singleSegVolLift_iff]
  exact ⟨⟨hES ▸ hw.1, hw.2, hP⟩, hExp⟩

/-- **V-Model vs. VP-Model Dominance (Mean-Expected Shortfall)**: when clearing prices
`(pSupClear, pDemClear) ∈ Pset` clear `P`-a.e., the V-model is feasible, and `returnESSO` is
bounded above, `vModelESSOVal (P.map Prod.fst) α rho Wset ≤ returnESSOVal P α rho ...`. -/
theorem vModelESSOVal_le_returnESSOVal {N : ℕ} (P : Measure (PricePairSpace N))
    (α rho : ℝ) (Wset : Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSupClear pDemClear : Fin 1 → Fin N → ℝ) (hP : (pSupClear, pDemClear) ∈ Pset)
    (hSup : ∀ n, ∀ᵐ ω ∂P, pSupClear 0 n ≤ ω.2.ofLp n)
    (hDem : ∀ n, ∀ᵐ ω ∂P, ω.2.ofLp n ≤ pDemClear 0 n)
    (hFeas : ∃ w : (Fin N → ℝ) × (Fin N → ℝ),
      IsFeasibleVModelESSO (P.map Prod.fst) α rho Wset w.1 w.2)
    (hBdd : BddAbove ((returnESSOExpectedRev P) ''
      {b | IsFeasibleReturnESSO P α rho (singleSegVolLift Wset) Pset b})) :
    vModelESSOVal (P.map Prod.fst) α rho Wset ≤
      returnESSOVal P α rho (singleSegVolLift Wset) Pset := by
  obtain ⟨⟨wSup0, wDem0⟩, hw0⟩ := hFeas
  rw [vModelESSOVal, returnESSOVal_def]
  refine csSup_le_csSup hBdd
    ⟨vModelESSOExpectedRev (P.map Prod.fst) wSup0 wDem0, ⟨wSup0, wDem0⟩, hw0, rfl⟩ ?_
  rintro _ ⟨⟨wSup, wDem⟩, hw, rfl⟩
  obtain ⟨hbFeas, hbExp⟩ := vModelESSO_feasible_to_returnESSO P α rho Wset Pset
    pSupClear pDemClear hP hSup hDem hw
  exact ⟨_, hbFeas, hbExp⟩

/-! ### Opportunistic (P-Model) Decomposition, Optimization (Eq. 15), and Coherent Risk -/

/-- Nodal supply revenue `(if pSup ≤ λ then 1 else 0) * Δ` for a unit-volume (`+1` MWh) supply
bid at price `pSup` evaluated at nodal price pair `x = (Δ, λ) ∈ ℝ × ℝ`. -/
noncomputable def pModelNodeSupplyRev (pSup : ℝ) (x : ℝ × ℝ) : ℝ :=
  (if pSup ≤ x.2 then 1 else 0) * x.1

theorem pModelNodeSupplyRev_def (pSup : ℝ) (x : ℝ × ℝ) :
    pModelNodeSupplyRev pSup x = (if pSup ≤ x.2 then 1 else 0) * x.1 := by rfl

@[simp, grind =]
theorem pModelNodeSupplyRev_apply (pSup : ℝ) (x : ℝ × ℝ) :
    pModelNodeSupplyRev pSup x = (if pSup ≤ x.2 then 1 else 0) * x.1 := by rfl

/-- Borel measurability of `pModelNodeSupplyRev pSup` on `ℝ × ℝ`. -/
theorem measurable_pModelNodeSupplyRev (pSup : ℝ) : Measurable (pModelNodeSupplyRev pSup) := by
  rw [funext (pModelNodeSupplyRev_apply pSup)]
  exact (Measurable.ite (measurableSet_le measurable_const measurable_snd)
    measurable_const measurable_const).mul measurable_fst

/-- Nodal demand revenue `-((if λ ≤ pDem then 1 else 0) * Δ)` for a unit-volume (`-1` MWh) demand
bid at price `pDem` evaluated at nodal price pair `x = (Δ, λ) ∈ ℝ × ℝ`. -/
noncomputable def pModelNodeDemandRev (pDem : ℝ) (x : ℝ × ℝ) : ℝ :=
  -((if x.2 ≤ pDem then 1 else 0) * x.1)

theorem pModelNodeDemandRev_def (pDem : ℝ) (x : ℝ × ℝ) :
    pModelNodeDemandRev pDem x = -((if x.2 ≤ pDem then 1 else 0) * x.1) := by rfl

@[simp, grind =]
theorem pModelNodeDemandRev_apply (pDem : ℝ) (x : ℝ × ℝ) :
    pModelNodeDemandRev pDem x = -((if x.2 ≤ pDem then 1 else 0) * x.1) := by rfl

/-- Borel measurability of `pModelNodeDemandRev pDem` on `ℝ × ℝ`. -/
theorem measurable_pModelNodeDemandRev (pDem : ℝ) : Measurable (pModelNodeDemandRev pDem) := by
  rw [funext (pModelNodeDemandRev_apply pDem)]
  exact ((Measurable.ite (measurableSet_le measurable_snd measurable_const)
    measurable_const measurable_const).mul measurable_fst).neg

/-- Combined unit-volume P-model nodal revenue `(1_{λ ≥ pSup} - 1_{λ ≤ pDem}) * Δ` at node
price pair `x = (Δ, λ)`. -/
noncomputable def pModelNodeRev (pSup pDem : ℝ) (x : ℝ × ℝ) : ℝ :=
  pModelNodeSupplyRev pSup x + pModelNodeDemandRev pDem x

theorem pModelNodeRev_def (pSup pDem : ℝ) (x : ℝ × ℝ) :
    pModelNodeRev pSup pDem x = pModelNodeSupplyRev pSup x + pModelNodeDemandRev pDem x := by rfl

@[simp, grind =]
theorem pModelNodeRev_apply (pSup pDem : ℝ) (x : ℝ × ℝ) :
    pModelNodeRev pSup pDem x = pModelNodeSupplyRev pSup x + pModelNodeDemandRev pDem x := by rfl

/-- Borel measurability of `pModelNodeRev pSup pDem` on `ℝ × ℝ`. -/
theorem measurable_pModelNodeRev (pSup pDem : ℝ) : Measurable (pModelNodeRev pSup pDem) :=
  (measurable_pModelNodeSupplyRev pSup).add (measurable_pModelNodeDemandRev pDem)

/-- Canonical single-segment unit-volume P-model bid (`supplyVol = 1`, `demandVol = -1`). -/
def pModelBid {N : ℕ} (pSup pDem : Fin N → ℝ) : ConvergenceBid 1 N where
  supplyVol _ _ := 1
  supplyPrice _ n := pSup n
  demandVol _ _ := -1
  demandPrice _ n := pDem n

@[simp, grind =]
theorem pModelBid_supplyVol {N : ℕ} (pSup pDem : Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (pModelBid pSup pDem).supplyVol s n = 1 := by rfl

@[simp, grind =]
theorem pModelBid_supplyPrice {N : ℕ} (pSup pDem : Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (pModelBid pSup pDem).supplyPrice s n = pSup n := by rfl

@[simp, grind =]
theorem pModelBid_demandVol {N : ℕ} (pSup pDem : Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (pModelBid pSup pDem).demandVol s n = -1 := by rfl

@[simp, grind =]
theorem pModelBid_demandPrice {N : ℕ} (pSup pDem : Fin N → ℝ) (s : Fin 1) (n : Fin N) :
    (pModelBid pSup pDem).demandPrice s n = pDem n := by rfl

/-- Bivariate nodal marginal law `p(Δ^n, λ^n)` pushed forward from `P : Measure (PricePairSpace N)`.
-/
noncomputable def nodalMarginal {N : ℕ} (P : Measure (PricePairSpace N)) (n : Fin N) :
    Measure (ℝ × ℝ) :=
  P.map (fun ω ↦ (ω.1.ofLp n, ω.2.ofLp n))

theorem nodalMarginal_def {N : ℕ} (P : Measure (PricePairSpace N)) (n : Fin N) :
    nodalMarginal P n = P.map (fun ω ↦ (ω.1.ofLp n, ω.2.ofLp n)) := by rfl

private lemma measurable_nodePair {N : ℕ} (n : Fin N) :
    Measurable (fun ω : PricePairSpace N ↦ (ω.1.ofLp n, ω.2.ofLp n)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_fst).measurable.prodMk
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_snd).measurable

/-- Pointwise nodal-and-position decomposition of `bidClearedRevenue` for a single-segment
opportunistic (P-model) bid with unit nodal volumes `supplyVol 0 n = 1` and
`demandVol 0 n = -1`. -/
theorem bidClearedRevenue_pModel_eq_sum_nodes {N : ℕ} (b : ConvergenceBid 1 N)
    (hSup : ∀ n, b.supplyVol 0 n = 1) (hDem : ∀ n, b.demandVol 0 n = -1)
    (ω : PricePairSpace N) :
    bidClearedRevenue b ω =
      ∑ n : Fin N,
        (pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n) +
          pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) := by
  rw [bidClearedRevenue_apply b, clearedRevenue_eq_sum_nodes_segments b]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.sum_univ_one, hSup n, hDem n, pModelNodeSupplyRev_apply, pModelNodeDemandRev_apply]
  split_ifs <;> ring

/-- Integrability of the P-model nodal supply revenue component under integrable nodal spreads. -/
theorem integrable_pModelNodeSupplyRev {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (pSup : ℝ) (n : Fin N) :
    Integrable
      (fun ω : PricePairSpace N ↦ pModelNodeSupplyRev pSup (ω.1.ofLp n, ω.2.ofLp n)) P := by
  have h1 : Measurable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_fst).measurable
  have h2 : Measurable (fun ω : PricePairSpace N ↦ ω.2.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_snd).measurable
  have hMeas : AEStronglyMeasurable
      (fun ω : PricePairSpace N ↦ pModelNodeSupplyRev pSup (ω.1.ofLp n, ω.2.ofLp n)) P :=
    ((measurable_pModelNodeSupplyRev pSup).comp (h1.prodMk h2)).aestronglyMeasurable
  refine (hInt n).norm.mono' hMeas (ae_of_all _ fun ω ↦ ?_)
  rw [pModelNodeSupplyRev_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hInd : |(if pSup ≤ ω.2.ofLp n then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_right hInd (abs_nonneg _)).trans_eq (one_mul _)

/-- Integrability of the P-model nodal demand revenue component under integrable nodal spreads. -/
theorem integrable_pModelNodeDemandRev {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (pDem : ℝ) (n : Fin N) :
    Integrable
      (fun ω : PricePairSpace N ↦ pModelNodeDemandRev pDem (ω.1.ofLp n, ω.2.ofLp n)) P := by
  have h1 : Measurable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_fst).measurable
  have h2 : Measurable (fun ω : PricePairSpace N ↦ ω.2.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_snd).measurable
  have hMeas : AEStronglyMeasurable
      (fun ω : PricePairSpace N ↦ pModelNodeDemandRev pDem (ω.1.ofLp n, ω.2.ofLp n)) P :=
    ((measurable_pModelNodeDemandRev pDem).comp (h1.prodMk h2)).aestronglyMeasurable
  refine (hInt n).norm.mono' hMeas (ae_of_all _ fun ω ↦ ?_)
  rw [pModelNodeDemandRev_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul]
  have hInd : |(if ω.2.ofLp n ≤ pDem then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_right hInd (abs_nonneg _)).trans_eq (one_mul _)

/-- Exact expectation decomposition (Eq. (16)): under any joint price distribution `P` with
integrable nodal spreads, the expected revenue of a unit-volume P-model bid equals the sum over
nodes `n` of expected supply and demand revenues under `nodalMarginal P n`. -/
theorem pModel_expectedRevenue_eq_sum_marginals {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (b : ConvergenceBid 1 N) (hSup : ∀ n, b.supplyVol 0 n = 1)
    (hDem : ∀ n, b.demandVol 0 n = -1) :
    ∫ ω, bidClearedRevenue b ω ∂P =
      ∑ n : Fin N,
        (∫ x, pModelNodeSupplyRev (b.supplyPrice 0 n) x ∂(nodalMarginal P n) +
          ∫ x, pModelNodeDemandRev (b.demandPrice 0 n) x ∂(nodalMarginal P n)) := by
  simp_rw [bidClearedRevenue_pModel_eq_sum_nodes b hSup hDem]
  trans ∑ n : Fin N, ∫ ω,
      (pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n) +
        pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) ∂P
  · exact integral_finsetSum Finset.univ fun n _ ↦
      (integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n).add
        (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n)
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_add (integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n)
    (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n)]
  have hProj := measurable_nodePair n
  rw [nodalMarginal_def,
    integral_map hProj.aemeasurable
      (measurable_pModelNodeSupplyRev (b.supplyPrice 0 n)).aestronglyMeasurable,
    integral_map hProj.aemeasurable
      (measurable_pModelNodeDemandRev (b.demandPrice 0 n)).aestronglyMeasurable]

/-- Feasibility predicate for the opportunistic P-model stochastic optimization problem
(Eq. (15), `main.tex:464-471`) under joint distribution `P`. -/
def IsFeasiblePModel {N : ℕ} (P : Measure (PricePairSpace N))
    (G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin N → ℝ) : Prop :=
  G_stat P (fun ω ↦ bidClearedRevenue (pModelBid pSup pDem) ω) ≤ 0 ∧
    (fun _ : Fin 1 ↦ pSup, fun _ : Fin 1 ↦ pDem) ∈ Pset

@[grind =]
theorem isFeasiblePModel_iff {N : ℕ} (P : Measure (PricePairSpace N))
    (G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (pSup pDem : Fin N → ℝ) :
    IsFeasiblePModel P G_stat Pset pSup pDem ↔
      G_stat P (fun ω ↦ bidClearedRevenue (pModelBid pSup pDem) ω) ≤ 0 ∧
        (fun _ : Fin 1 ↦ pSup, fun _ : Fin 1 ↦ pDem) ∈ Pset :=
  Iff.rfl

/-- Optimal objective value of Eq. (15) (joint P-model). -/
noncomputable def pModelVal {N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : ℝ :=
  sSup ((fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      F_stat P (fun ω ↦ bidClearedRevenue (pModelBid p.1 p.2) ω)) ''
    {p | IsFeasiblePModel P G_stat Pset p.1 p.2})

/-- Instantiation of `returnGeneralSO` with fixed single-segment unit P-model volumes
`(wSup = 1, wDem = -1)`. -/
noncomputable def pModelGeneralSO {N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : GeneralSO 1 N :=
  returnGeneralSO P F_stat G_stat {(fun _ _ ↦ 1, fun _ _ ↦ -1)} Pset

private lemma pModel_bid_eq_of_mem_singleton {N : ℕ} {b : ConvergenceBid 1 N}
    (hbW : (b.supplyVol, b.demandVol) ∈
      ({(fun _ _ ↦ (1 : ℝ), fun _ _ ↦ (-1 : ℝ))} :
        Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))) :
    b = pModelBid (b.supplyPrice 0) (b.demandPrice 0) := by
  rw [Set.mem_singleton_iff, Prod.ext_iff] at hbW
  ext s n <;> fin_cases s
  · exact congrFun (congrFun hbW.1 0) n
  · rfl
  · exact congrFun (congrFun hbW.2 0) n
  · rfl

/-- Feasibility in Eq. (15) coincides with feasibility of `pModelBid` in `pModelGeneralSO`. -/
theorem pModel_feasible_iff_returnGeneralSO {N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) (pSup pDem : Fin N → ℝ) :
    IsFeasiblePModel P G_stat Pset pSup pDem ↔
      IsFeasibleGeneralSO (pModelGeneralSO P F_stat G_stat Pset) (pModelBid pSup pDem) := by
  rw [pModelGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff, isFeasiblePModel_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hG, hP⟩
    exact ⟨hG, Prod.ext rfl rfl, hP⟩
  · rintro ⟨hG, _, hP⟩
    exact ⟨hG, hP⟩

/-- Exact objective-value equality between Eq. (15) `pModelVal` and `generalSOVal` of
`pModelGeneralSO`. -/
theorem pModelVal_eq_returnGeneralSOVal {N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) :
    pModelVal P F_stat G_stat Pset = generalSOVal (pModelGeneralSO P F_stat G_stat Pset) := by
  rw [pModelVal, generalSOVal_def]
  simp_rw [show ∀ b : ConvergenceBid 1 N,
      (pModelGeneralSO P F_stat G_stat Pset).objFunctional
        (pModelGeneralSO P F_stat G_stat Pset).priceDist
        (fun ω ↦ (pModelGeneralSO P F_stat G_stat Pset).phi ω b) =
      F_stat P (fun ω ↦ bidClearedRevenue b ω)
    from fun _ ↦ by simp only [pModelGeneralSO, returnGeneralSO_def]]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨pSup, pDem, hp, rfl⟩
    exact ⟨pModelBid pSup pDem,
      (pModel_feasible_iff_returnGeneralSO P F_stat G_stat Pset pSup pDem).mp hp, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    have hb' := hb
    rw [pModelGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff] at hb'
    have hEq := pModel_bid_eq_of_mem_singleton hb'.2.1
    refine ⟨b.supplyPrice 0, b.demandPrice 0, ?_, by rw [← hEq]⟩
    rw [pModel_feasible_iff_returnGeneralSO]
    exact hEq ▸ hb

/-- **P-Model vs. VP-Model Dominance**: whenever unit volumes `(1, -1)` lie in `Wset`, the
P-model is feasible, and `returnGeneralSO` is bounded above,
`pModelVal ≤ generalSOVal (returnGeneralSO ...)`. -/
theorem pModelVal_le_returnGeneralSOVal {N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (hUnit : (fun _ _ ↦ (1 : ℝ), fun _ _ ↦ (-1 : ℝ)) ∈ Wset)
    (hFeas : ∃ p : (Fin N → ℝ) × (Fin N → ℝ), IsFeasiblePModel P G_stat Pset p.1 p.2)
    (hBdd : BddAbove ((fun b ↦ F_stat P (fun ω ↦ bidClearedRevenue b ω)) ''
      {b | IsFeasibleGeneralSO (returnGeneralSO P F_stat G_stat Wset Pset) b})) :
    pModelVal P F_stat G_stat Pset ≤
      generalSOVal (returnGeneralSO P F_stat G_stat Wset Pset) := by
  obtain ⟨⟨pSup0, pDem0⟩, hp0⟩ := hFeas
  rw [pModelVal, generalSOVal_def]
  simp_rw [returnGeneralSO_obj_eq]
  refine csSup_le_csSup hBdd
    ⟨F_stat P (fun ω ↦ bidClearedRevenue (pModelBid pSup0 pDem0) ω), ⟨pSup0, pDem0⟩, hp0, rfl⟩ ?_
  rintro _ ⟨⟨pSup, pDem⟩, hp, rfl⟩
  refine ⟨pModelBid pSup pDem, ?_, rfl⟩
  change IsFeasibleGeneralSO (returnGeneralSO P F_stat G_stat Wset Pset) (pModelBid pSup pDem)
  rw [isFeasibleGeneralSO_returnGeneralSO_iff]
  change IsFeasiblePModel P G_stat Pset pSup pDem at hp
  rw [isFeasiblePModel_iff] at hp
  exact ⟨hp.1, hUnit, hp.2⟩

/-- Expected revenue of unit-volume P-model prices `(pSup, pDem)` under `P`. -/
noncomputable def pModelESSOExpectedRev {N : ℕ} (P : Measure (PricePairSpace N))
    (pSup pDem : Fin N → ℝ) : ℝ :=
  ∫ ω, bidClearedRevenue (pModelBid pSup pDem) ω ∂P

/-- Feasibility predicate for the mean-Expected Shortfall Eq. (15) P-model. -/
def IsFeasiblePModelESSO {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) (pSup pDem : Fin N → ℝ) : Prop :=
  ProbabilityTheory.rvExpectedShortfall P (1 - α)
      (fun ω ↦ -bidClearedRevenue (pModelBid pSup pDem) ω) ≤ rho ∧
    (fun _ : Fin 1 ↦ pSup, fun _ : Fin 1 ↦ pDem) ∈ Pset

/-- Optimal objective value of the mean-Expected Shortfall Eq. (15) P-model. -/
noncomputable def pModelESSOVal {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : ℝ :=
  sSup ((fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ pModelESSOExpectedRev P p.1 p.2) ''
    {p | IsFeasiblePModelESSO P α rho Pset p.1 p.2})

/-! ### Coherent Risk Subadditivity on `Lp ℝ 1 P` and Figure 1 Comparison -/

/-- Finite-sum subadditivity of any coherent risk measure `ρ : E → ℝ`. -/
theorem coherentRisk_finset_sum_le {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]
    {u : E} {ρ : E → ℝ} (hρ : ProbabilityTheory.IsCoherentRiskMeasure u ρ)
    (s : Finset ι) (f : ι → E) :
    ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hρ.map_zero, le_rfl]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hρ.map_add_le (f i) (∑ j ∈ t, f j)).trans (add_le_add le_rfl ih)

/-- Integrability of `bidClearedRevenue b` for a single-segment unit-volume P-model bid when
nodal spreads are `P`-integrable. -/
theorem integrable_bidClearedRevenue_pModel {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (b : ConvergenceBid 1 N) (hSup : ∀ n, b.supplyVol 0 n = 1)
    (hDem : ∀ n, b.demandVol 0 n = -1) :
    Integrable (bidClearedRevenue b) P := by
  have hEq : bidClearedRevenue b = fun ω ↦ ∑ n : Fin N,
      (pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n) +
        pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) :=
    funext (bidClearedRevenue_pModel_eq_sum_nodes b hSup hDem)
  rw [hEq]
  exact integrable_finsetSum Finset.univ fun n _ ↦
    (integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n).add
      (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n)

/-- Coherent risk subadditive upper bound across nodes and positions on `Lp ℝ 1 P`: for any
coherent risk measure `ρ : Lp ℝ 1 P → ℝ` relative to `Lp.const 1 P (1 : ℝ)`, portfolio loss risk
is bounded above by the sum of nodal supply and demand loss risks. -/
theorem coherentRisk_pModel_le_sum_nodes {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {ρ : Lp ℝ 1 P → ℝ} (hρ : ProbabilityTheory.IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) ρ)
    (b : ConvergenceBid 1 N) (hSup : ∀ n, b.supplyVol 0 n = 1)
    (hDem : ∀ n, b.demandVol 0 n = -1) :
    let hTot : Integrable (fun ω ↦ -bidClearedRevenue b ω) P :=
      (integrable_bidClearedRevenue_pModel P hInt b hSup hDem).neg
    let hS : ∀ n, Integrable
        (fun ω : PricePairSpace N ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n)
          (ω.1.ofLp n, ω.2.ofLp n)) P :=
      fun n ↦ (integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n).neg
    let hD : ∀ n, Integrable
        (fun ω : PricePairSpace N ↦ -pModelNodeDemandRev (b.demandPrice 0 n)
          (ω.1.ofLp n, ω.2.ofLp n)) P :=
      fun n ↦ (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n).neg
    ρ ((memLp_one_iff_integrable.mpr hTot).toLp (fun ω ↦ -bidClearedRevenue b ω)) ≤
      ∑ n : Fin N,
        (ρ ((memLp_one_iff_integrable.mpr (hS n)).toLp _) +
          ρ ((memLp_one_iff_integrable.mpr (hD n)).toLp _)) := by
  intro hTot hS hD
  let gTot : Lp ℝ 1 P := (memLp_one_iff_integrable.mpr hTot).toLp _
  let gSup : Fin N → Lp ℝ 1 P := fun n ↦ (memLp_one_iff_integrable.mpr (hS n)).toLp _
  let gDem : Fin N → Lp ℝ 1 P := fun n ↦ (memLp_one_iff_integrable.mpr (hD n)).toLp _
  have hEq : gTot = ∑ n : Fin N, (gSup n + gDem n) := by
    refine Lp.ext ?_
    have hFin : ∀ s : Finset (Fin N),
        ((∑ n ∈ s, (gSup n + gDem n) : Lp ℝ 1 P) : PricePairSpace N → ℝ) =ᵐ[P]
          ∑ n ∈ s, ((fun ω : PricePairSpace N ↦
              -pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) +
            (fun ω : PricePairSpace N ↦
              -pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Lp.coeFn_zero ℝ 1 P
      | insert n t hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn]
        filter_upwards [Lp.coeFn_add (gSup n + gDem n) (∑ j ∈ t, (gSup j + gDem j)),
          Lp.coeFn_add (gSup n) (gDem n),
          (memLp_one_iff_integrable.mpr (hS n)).coeFn_toLp,
          (memLp_one_iff_integrable.mpr (hD n)).coeFn_toLp, ih] with
            ω hAdd1 hAdd2 hSn hDn hTail
        simp only [Pi.add_apply, Finset.sum_apply] at hAdd1 hAdd2 hTail ⊢
        rw [hAdd1, hAdd2, hSn, hDn, hTail]
    filter_upwards [(memLp_one_iff_integrable.mpr hTot).coeFn_toLp,
      hFin Finset.univ] with ω hL hR
    rw [hL, hR]
    simp only [Finset.sum_apply, Pi.add_apply, bidClearedRevenue_pModel_eq_sum_nodes b hSup hDem ω,
      ← Finset.sum_neg_distrib, neg_add]
  change ρ gTot ≤ ∑ n : Fin N, (ρ (gSup n) + ρ (gDem n))
  rw [hEq]
  exact (coherentRisk_finset_sum_le hρ Finset.univ (fun n ↦ gSup n + gDem n)).trans
    (Finset.sum_le_sum fun n _ ↦ hρ.map_add_le (gSup n) (gDem n))

/-- Expected Shortfall subadditive upper bound across nodes and positions for opportunistic
(P-model) bids at lower-tail level `α ∈ (0, 1)`, derived from `coherentRisk_pModel_le_sum_nodes`
via `isCoherentRiskMeasure_l1ExpectedShortfall`. -/
theorem expectedShortfall_pModel_le_sum_nodes {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (b : ConvergenceBid 1 N)
    (hSup : ∀ n, b.supplyVol 0 n = 1) (hDem : ∀ n, b.demandVol 0 n = -1) :
    ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤
      ∑ n : Fin N,
        (ProbabilityTheory.rvExpectedShortfall P (1 - α)
            (fun ω ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) +
          ProbabilityTheory.rvExpectedShortfall P (1 - α)
            (fun ω ↦ -pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n))) := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hSub := coherentRisk_pModel_le_sum_nodes P hInt
    (ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall (P := P) h1α) b hSup hDem
  dsimp only at hSub
  simp only [ProbabilityTheory.l1ExpectedShortfall_apply] at hSub
  have hTotInt : Integrable (fun ω : PricePairSpace N ↦ -bidClearedRevenue b ω) P :=
    (integrable_bidClearedRevenue_pModel P hInt b hSup hDem).neg
  rw [ProbabilityTheory.rvExpectedShortfall_congr_ae
    ((memLp_one_iff_integrable.mpr hTotInt).coeFn_toLp)] at hSub
  refine hSub.trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  have hSInt : Integrable (fun ω : PricePairSpace N ↦
      -pModelNodeSupplyRev (b.supplyPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) P :=
    (integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n).neg
  have hDInt : Integrable (fun ω : PricePairSpace N ↦
      -pModelNodeDemandRev (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) P :=
    (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n).neg
  rw [ProbabilityTheory.rvExpectedShortfall_congr_ae
      ((memLp_one_iff_integrable.mpr hSInt).coeFn_toLp),
    ProbabilityTheory.rvExpectedShortfall_congr_ae
      ((memLp_one_iff_integrable.mpr hDInt).coeFn_toLp)]

private lemma rvExpectedShortfall_nodalProj_eq {N : ℕ} (P : Measure (PricePairSpace N))
    (α : ℝ) (n : Fin N) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ g (ω.1.ofLp n, ω.2.ofLp n)) =
      ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n) (1 - α) g := by
  have hM : P.map (fun ω ↦ g (ω.1.ofLp n, ω.2.ofLp n)) =
      (P.map (fun ω ↦ (ω.1.ofLp n, ω.2.ofLp n))).map g :=
    (Measure.map_map hg (measurable_nodePair n)).symm
  rw [ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    nodalMarginal_def, hM]

/-- Nodal-marginal Expected Shortfall upper bound combining supply and demand per node (comparing
Eq. (15) joint risk with Figure 1's nodal marginal risk sum). -/
theorem expectedShortfall_pModel_le_sum_nodalMarginals {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (b : ConvergenceBid 1 N)
    (hSup : ∀ n, b.supplyVol 0 n = 1) (hDem : ∀ n, b.demandVol 0 n = -1) :
    ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤
      ∑ n : Fin N,
        ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n) (1 - α)
          (fun x ↦ -pModelNodeRev (b.supplyPrice 0 n) (b.demandPrice 0 n) x) := by
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hCoh := ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall (P := P) h1α
  have hNodeInt : ∀ n : Fin N, Integrable (fun ω : PricePairSpace N ↦
      -pModelNodeRev (b.supplyPrice 0 n) (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n)) P :=
    fun n ↦ ((integrable_pModelNodeSupplyRev P hInt (b.supplyPrice 0 n) n).add
      (integrable_pModelNodeDemandRev P hInt (b.demandPrice 0 n) n)).neg
  let gNode : Fin N → Lp ℝ 1 P := fun n ↦ (memLp_one_iff_integrable.mpr (hNodeInt n)).toLp _
  have hSumAE : ((∑ n : Fin N, gNode n : Lp ℝ 1 P) : PricePairSpace N → ℝ) =ᵐ[P]
      fun ω ↦ -bidClearedRevenue b ω := by
    have hFin : ∀ s : Finset (Fin N),
        ((∑ n ∈ s, gNode n : Lp ℝ 1 P) : PricePairSpace N → ℝ) =ᵐ[P]
          ∑ n ∈ s, fun ω : PricePairSpace N ↦
            -pModelNodeRev (b.supplyPrice 0 n) (b.demandPrice 0 n) (ω.1.ofLp n, ω.2.ofLp n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using Lp.coeFn_zero ℝ 1 P
      | insert n t hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn]
        filter_upwards [Lp.coeFn_add (gNode n) (∑ j ∈ t, gNode j),
          (memLp_one_iff_integrable.mpr (hNodeInt n)).coeFn_toLp, ih] with ω hAdd hN hTail
        simp only [Pi.add_apply, Finset.sum_apply] at hAdd hTail ⊢
        rw [hAdd, hN, hTail]
    filter_upwards [hFin Finset.univ] with ω hω
    rw [hω]
    simp only [Finset.sum_apply, pModelNodeRev_apply,
      bidClearedRevenue_pModel_eq_sum_nodes b hSup hDem ω, ← Finset.sum_neg_distrib]
  have hL : ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) =
      ProbabilityTheory.l1ExpectedShortfall P (1 - α) (∑ n : Fin N, gNode n) := by
    rw [ProbabilityTheory.l1ExpectedShortfall_apply]
    exact ProbabilityTheory.rvExpectedShortfall_congr_ae hSumAE.symm
  rw [hL]
  refine (coherentRisk_finset_sum_le hCoh Finset.univ gNode).trans_eq
    (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [ProbabilityTheory.l1ExpectedShortfall_apply,
    ProbabilityTheory.rvExpectedShortfall_congr_ae
      ((memLp_one_iff_integrable.mpr (hNodeInt n)).coeFn_toLp)]
  exact rvExpectedShortfall_nodalProj_eq P α n
    (g := fun x ↦ -pModelNodeRev (b.supplyPrice 0 n) (b.demandPrice 0 n) x)
    (measurable_pModelNodeRev _ _).neg

/-- Position-split nodal-marginal Expected Shortfall upper bound for opportunistic (P-model) bids:
the joint Expected Shortfall of `-bidClearedRevenue b` is at most the sum of nodal supply and
demand Expected Shortfalls under `nodalMarginal P n`. -/
theorem expectedShortfall_pModel_le_sum_marginals {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (b : ConvergenceBid 1 N)
    (hSup : ∀ n, b.supplyVol 0 n = 1) (hDem : ∀ n, b.demandVol 0 n = -1) :
    ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤
      ∑ n : Fin N,
        (ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n) (1 - α)
            (fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) x) +
          ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n) (1 - α)
            (fun x ↦ -pModelNodeDemandRev (b.demandPrice 0 n) x)) := by
  refine (expectedShortfall_pModel_le_sum_nodes P hInt hα b hSup hDem).trans_eq
    (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [rvExpectedShortfall_nodalProj_eq P α n
      (g := fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) x)
      (measurable_pModelNodeSupplyRev _).neg,
    rvExpectedShortfall_nodalProj_eq P α n
      (g := fun x ↦ -pModelNodeDemandRev (b.demandPrice 0 n) x)
      (measurable_pModelNodeDemandRev _).neg]

/-- Figure 1 P-model objective: sum over nodes of `F_node` evaluated on `nodalMarginal P n`. -/
noncomputable def fig1PModelObj {N : ℕ} (P : Measure (PricePairSpace N))
    (F_node : Measure (ℝ × ℝ) → (ℝ × ℝ → ℝ) → ℝ) (pSup pDem : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, F_node (nodalMarginal P n) (pModelNodeRev (pSup n) (pDem n))

/-- Feasibility predicate for Figure 1's nodal-additive P-model (`figures/vp_v_p_models.pdf`):
sum of nodal `G_node` risks under `nodalMarginal P n` is `≤ 0` and `(pSup, pDem) ∈ Pset`. -/
def IsFeasibleFig1PModel {N : ℕ} (P : Measure (PricePairSpace N))
    (G_node : Measure (ℝ × ℝ) → (ℝ × ℝ → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) (pSup pDem : Fin N → ℝ) : Prop :=
  (∑ n : Fin N, G_node (nodalMarginal P n) (pModelNodeRev (pSup n) (pDem n))) ≤ 0 ∧
    (fun _ : Fin 1 ↦ pSup, fun _ : Fin 1 ↦ pDem) ∈ Pset

/-- Optimal objective value of Figure 1's nodal-additive P-model. -/
noncomputable def fig1PModelVal {N : ℕ} (P : Measure (PricePairSpace N))
    (F_node G_node : Measure (ℝ × ℝ) → (ℝ × ℝ → ℝ) → ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : ℝ :=
  sSup ((fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fig1PModelObj P F_node p.1 p.2) ''
    {p | IsFeasibleFig1PModel P G_node Pset p.1 p.2})

/-- Expected revenue in Figure 1's P-model. -/
noncomputable def fig1PModelESSOExpectedRev {N : ℕ} (P : Measure (PricePairSpace N))
    (pSup pDem : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ∫ x, pModelNodeRev (pSup n) (pDem n) x ∂(nodalMarginal P n)

/-- Feasibility predicate for Figure 1's nodal-additive Expected Shortfall P-model:
`∑ n, ES_{1 - α}(-pModelNodeRev ...) ≤ rho` and `(pSup, pDem) ∈ Pset`. -/
def IsFeasibleFig1PModelESSO {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) (pSup pDem : Fin N → ℝ) : Prop :=
  (∑ n : Fin N, ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n) (1 - α)
      (fun x ↦ -pModelNodeRev (pSup n) (pDem n) x)) ≤ rho ∧
    (fun _ : Fin 1 ↦ pSup, fun _ : Fin 1 ↦ pDem) ∈ Pset

/-- Optimal objective value of Figure 1's nodal-additive Expected Shortfall P-model. -/
noncomputable def fig1PModelESSOVal {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : ℝ :=
  sSup ((fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ fig1PModelESSOExpectedRev P p.1 p.2) ''
    {p | IsFeasibleFig1PModelESSO P α rho Pset p.1 p.2})

/-- Figure 1's P-model expected revenue objective equals Eq. (15)'s joint expected revenue for
every `pSup, pDem : Fin N → ℝ` whenever nodal spreads are `P`-integrable. -/
theorem fig1PModel_expectedRevenue_eq_pModel {N : ℕ} (P : Measure (PricePairSpace N))
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    (pSup pDem : Fin N → ℝ) :
    fig1PModelESSOExpectedRev P pSup pDem = pModelESSOExpectedRev P pSup pDem := by
  rw [fig1PModelESSOExpectedRev, pModelESSOExpectedRev,
    pModel_expectedRevenue_eq_sum_marginals P hInt (pModelBid pSup pDem)
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hProj := measurable_nodePair n
  have hIntMap : Integrable (pModelNodeSupplyRev (pSup n)) (nodalMarginal P n) ∧
      Integrable (pModelNodeDemandRev (pDem n)) (nodalMarginal P n) := by
    rw [nodalMarginal_def]
    exact ⟨(integrable_map_measure (measurable_pModelNodeSupplyRev _).aestronglyMeasurable
        hProj.aemeasurable).mpr (integrable_pModelNodeSupplyRev P hInt (pSup n) n),
      (integrable_map_measure (measurable_pModelNodeDemandRev _).aestronglyMeasurable
        hProj.aemeasurable).mpr (integrable_pModelNodeDemandRev P hInt (pDem n) n)⟩
  simp only [pModelBid_supplyPrice, pModelBid_demandPrice, pModelNodeRev_apply]
  exact integral_add hIntMap.1 hIntMap.2

/-- Every bid feasible in Figure 1's nodal-additive Expected Shortfall P-model is feasible in
Eq. (15)'s joint Expected Shortfall P-model. -/
theorem fig1PModel_expectedShortfall_feasible_implies_pModel {N : ℕ}
    (P : Measure (PricePairSpace N)) [IsProbabilityMeasure P]
    (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) {pSup pDem : Fin N → ℝ}
    (hp : IsFeasibleFig1PModelESSO P α rho Pset pSup pDem) :
    IsFeasiblePModelESSO P α rho Pset pSup pDem := by
  have hBound := expectedShortfall_pModel_le_sum_nodalMarginals P hInt hα
    (pModelBid pSup pDem) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [pModelBid_supplyPrice, pModelBid_demandPrice] at hBound
  exact ⟨hBound.trans hp.1, hp.2⟩

/-- Figure 1's nodal-additive Expected Shortfall P-model optimum is bounded above by Eq. (15)'s
joint Expected Shortfall P-model optimum whenever Figure 1 is feasible and Eq. (15) is bounded
above. -/
theorem fig1PModelESSOVal_le_pModelESSOVal {N : ℕ} (P : Measure (PricePairSpace N))
    [IsProbabilityMeasure P] (hInt : ∀ n, Integrable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (rho : ℝ)
    (Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (hFeas : ∃ p : (Fin N → ℝ) × (Fin N → ℝ), IsFeasibleFig1PModelESSO P α rho Pset p.1 p.2)
    (hBdd : BddAbove ((fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ pModelESSOExpectedRev P p.1 p.2) ''
      {p | IsFeasiblePModelESSO P α rho Pset p.1 p.2})) :
    fig1PModelESSOVal P α rho Pset ≤ pModelESSOVal P α rho Pset := by
  obtain ⟨⟨pSup0, pDem0⟩, hp0⟩ := hFeas
  rw [fig1PModelESSOVal, pModelESSOVal]
  refine csSup_le_csSup hBdd
    ⟨fig1PModelESSOExpectedRev P pSup0 pDem0, ⟨pSup0, pDem0⟩, hp0, rfl⟩ ?_
  rintro _ ⟨⟨pSup, pDem⟩, hp, rfl⟩
  exact ⟨⟨pSup, pDem⟩, fig1PModel_expectedShortfall_feasible_implies_pModel P hInt hα rho Pset hp,
    (fig1PModel_expectedRevenue_eq_pModel P hInt pSup pDem).symm⟩

/-! ### Non-Degenerate Benchmarks and Correlated / Independent Counterexamples -/

/-- Concrete single-segment unit-volume P-model bid on 2 nodes with supply prices `(30, 35)` and
demand prices `(25, 26)`. -/
def samplePModelBid2 : ConvergenceBid 1 2 :=
  pModelBid (fun n ↦ if n.1 = 0 then 30 else 35) (fun n ↦ if n.1 = 0 then 25 else 26)

/-- Evaluation of `bidClearedRevenue samplePModelBid2` on `samplePriceMeasure2`'s two scenarios. -/
theorem bidClearedRevenue_samplePModelBid2 :
    bidClearedRevenue samplePModelBid2 (!₂[6, -4], !₂[32, 24]) = 10 ∧
      bidClearedRevenue samplePModelBid2 (!₂[2, 2], !₂[28, 30]) = 0 := by
  constructor <;>
  · simp only [bidClearedRevenue_apply, clearedRevenue_eq_sum_nodes_segments,
      Fin.sum_univ_two, Fin.sum_univ_one, samplePModelBid2, pModelBid]
    norm_num

/-- Verification of `pModel_expectedRevenue_eq_sum_marginals` on `samplePriceMeasure2`. -/
theorem samplePModel_expectedRevenue_eq :
    ∫ ω, bidClearedRevenue samplePModelBid2 ω ∂samplePriceMeasure2 = 5 := by
  rw [samplePriceMeasure2_def, integral_add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
  simp only [integral_smul_measure, smul_eq_mul, integral_dirac,
    bidClearedRevenue_samplePModelBid2.1, bidClearedRevenue_samplePModelBid2.2]
  norm_num

/-- Joint feasibility witness for `IsFeasibleReturnESSO` on `samplePriceMeasure2` and
`samplePModelBid2` at tail level `α = 1 / 2` and risk budget `rho = 0`. -/
theorem sampleReturnESSO_feasible :
    IsFeasibleReturnESSO samplePriceMeasure2 (1 / 2) 0 Set.univ Set.univ samplePModelBid2 := by
  rw [isFeasibleReturnESSO_iff]
  refine ⟨?_, Set.mem_univ _, Set.mem_univ _⟩
  have h12 : (1 - (1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hInt : Integrable (fun ω ↦ -bidClearedRevenue samplePModelBid2 ω) samplePriceMeasure2 := by
    rw [samplePriceMeasure2_def]
    exact ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
  have hAE : (fun ω ↦ -bidClearedRevenue samplePModelBid2 ω) ≤ᵐ[samplePriceMeasure2] 0 := by
    rw [samplePriceMeasure2_def]
    change ∀ᵐ ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[6, -4], !₂[32, 24]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, 2], !₂[28, 30])),
      -bidClearedRevenue samplePModelBid2 ω ≤ 0
    rw [ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · refine (ae_dirac_iff (measurableSet_le (measurable_bidClearedRevenue samplePModelBid2).neg
        measurable_const)).mpr ?_
      rw [Pi.neg_apply, bidClearedRevenue_samplePModelBid2.1]
      norm_num
    · refine (ae_dirac_iff (measurableSet_le (measurable_bidClearedRevenue samplePModelBid2).neg
        measurable_const)).mpr ?_
      rw [Pi.neg_apply, bidClearedRevenue_samplePModelBid2.2]
      norm_num
  exact (ProbabilityTheory.rvExpectedShortfall_mono_ae h12 hInt
    (integrable_zero _ ℝ samplePriceMeasure2) hAE).trans_eq
    (ProbabilityTheory.rvExpectedShortfall_zero h12)

private lemma ge_two_expectedShortfall_symm_twoPoint :
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
    (2 : ℝ) ≤ ProbabilityTheory.expectedShortfall μ (1 - (1 / 2 : ℝ)) := by
  intro μ
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hInt : Integrable id μ :=
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
  have h12 : (1 - (1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set t := ProbabilityTheory.valueAtRisk μ (1 - (1 / 2 : ℝ))
  have hRU := (ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hInt h12).symm
  rw [ProbabilityTheory.rockafellarUryasevObj_apply] at hRU
  have hIntMax : ∫ x, max (x - t) 0 ∂μ =
      (1 / 2 : ℝ) * max (-2 - t) 0 + (1 / 2 : ℝ) * max (2 - t) 0 := by
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
    simp only [integral_smul_measure, smul_eq_mul, integral_dirac]
    norm_num
  have hInv : (1 - (1 - (1 / 2 : ℝ)))⁻¹ = 2 := by norm_num
  change ProbabilityTheory.expectedShortfall μ (1 - (1 / 2 : ℝ)) =
    t + (1 - (1 - (1 / 2 : ℝ)))⁻¹ * ∫ x, max (x - t) 0 ∂μ at hRU
  rw [hIntMax, hInv] at hRU
  linarith [le_max_right (-2 - t) (0 : ℝ), le_max_left (2 - t) (0 : ℝ)]

private lemma dirac2_spread_integrable (P : Measure (PricePairSpace 2))
    (hP : P = (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, -2], !₂[10, 10]) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[-2, 2], !₂[10, 10]))
    (m : Fin 2) : Integrable (fun ω : PricePairSpace 2 ↦ ω.1.ofLp m) P := by
  rw [hP]
  exact ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))

/-- Counterexample showing strict subadditivity between joint P-model Expected Shortfall and the
sum of nodal marginal Expected Shortfalls (`Figure 1` vs. `Eq. (15)`) under correlated spreads. -/
theorem strict_expectedShortfall_pModel_lt_sum_marginals :
    let P : Measure (PricePairSpace 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, -2], !₂[10, 10]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[-2, 2], !₂[10, 10])
    let b := pModelBid (fun _ ↦ 0) (fun _ ↦ -10)
    ProbabilityTheory.rvExpectedShortfall P (1 - (1 / 2 : ℝ)) (fun ω ↦ -bidClearedRevenue b ω) <
      ∑ n : Fin 2,
        (ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n)
            (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) x) +
          ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n)
            (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeDemandRev (b.demandPrice 0 n) x)) := by
  intro P b
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have h12 : (1 - (1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hRev0 : bidClearedRevenue b (!₂[2, -2], !₂[10, 10]) = 0 := by
    simp only [b, pModelBid, bidClearedRevenue_apply, clearedRevenue_def, blockClearedSupply_def,
      blockClearedDemand_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hRev1 : bidClearedRevenue b (!₂[-2, 2], !₂[10, 10]) = 0 := by
    simp only [b, pModelBid, bidClearedRevenue_apply, clearedRevenue_def, blockClearedSupply_def,
      blockClearedDemand_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  have hJointAE : (fun ω : PricePairSpace 2 ↦ -bidClearedRevenue b ω) =ᵐ[P] 0 := by
    change ∀ᵐ ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, -2], !₂[10, 10]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[-2, 2], !₂[10, 10])),
      -bidClearedRevenue b ω = 0
    rw [ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;>
      refine (ae_dirac_iff (measurableSet_eq_fun (measurable_bidClearedRevenue b).neg
        measurable_const)).mpr ?_
    · rw [Pi.neg_apply, hRev0, neg_zero]
    · rw [Pi.neg_apply, hRev1, neg_zero]
  have hJointZero : ProbabilityTheory.rvExpectedShortfall P (1 - (1 / 2 : ℝ))
      (fun ω ↦ -bidClearedRevenue b ω) = 0 := by
    rw [ProbabilityTheory.rvExpectedShortfall_congr_ae hJointAE,
      ProbabilityTheory.rvExpectedShortfall_zero h12]
  have hNode0 :
      (2 : ℝ) ≤ ProbabilityTheory.rvExpectedShortfall (nodalMarginal P 0) (1 - (1 / 2 : ℝ))
        (fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 0) x) := by
    have hProj := measurable_nodePair (N := 2) 0
    let proj0 : PricePairSpace 2 → ℝ × ℝ := fun ω ↦ (ω.1.ofLp 0, ω.2.ofLp 0)
    have hMap : P.map proj0 =
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (10 : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac ((-2 : ℝ), (10 : ℝ)) := by
      rw [Measure.map_add, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (f := proj0), Measure.map_dirac (f := proj0)]
      · simp [proj0]
      · exact hProj.aemeasurable
      · exact hProj.aemeasurable
      · exact hProj
    let fS0 : ℝ × ℝ → ℝ := fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 0) x
    have hfS0 : Measurable fS0 := (measurable_pModelNodeSupplyRev _).neg
    have hPush : (P.map proj0).map fS0 =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
      rw [hMap, Measure.map_add, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (f := fS0), Measure.map_dirac (f := fS0)]
      · simp [fS0, b, pModelBid, pModelNodeSupplyRev_apply]
      · exact hfS0.aemeasurable
      · exact hfS0.aemeasurable
      · exact hfS0
    rw [nodalMarginal_def, ProbabilityTheory.rvExpectedShortfall_apply]
    change (2 : ℝ) ≤ ProbabilityTheory.expectedShortfall ((P.map proj0).map fS0) (1 - (1 / 2 : ℝ))
    rw [hPush]
    exact ge_two_expectedShortfall_symm_twoPoint
  have hNonneg : ∀ (n : Fin 2),
      0 ≤ ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n)
        (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) x) ∧
      0 ≤ ProbabilityTheory.rvExpectedShortfall (nodalMarginal P n)
        (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeDemandRev (b.demandPrice 0 n) x) := by
    intro n
    let proj : PricePairSpace 2 → ℝ × ℝ := fun ω ↦ (ω.1.ofLp n, ω.2.ofLp n)
    let fS : ℝ × ℝ → ℝ := fun x ↦ -pModelNodeSupplyRev (b.supplyPrice 0 n) x
    let fD : ℝ × ℝ → ℝ := fun x ↦ -pModelNodeDemandRev (b.demandPrice 0 n) x
    have hProj : Measurable proj := measurable_nodePair n
    have hfS : Measurable fS := (measurable_pModelNodeSupplyRev _).neg
    have hfD : Measurable fD := (measurable_pModelNodeDemandRev _).neg
    have : IsProbabilityMeasure (P.map proj) :=
      (Measure.isProbabilityMeasure_map_iff hProj.aemeasurable).mpr inferInstance
    have hIntS : Integrable (fun ω ↦ fS (proj ω)) P :=
      (integrable_pModelNodeSupplyRev P (dirac2_spread_integrable P rfl)
        (b.supplyPrice 0 n) n).neg
    have hIntD : Integrable (fun ω ↦ fD (proj ω)) P :=
      (integrable_pModelNodeDemandRev P (dirac2_spread_integrable P rfl)
        (b.demandPrice 0 n) n).neg
    have hIntMapS : Integrable fS (P.map proj) :=
      (integrable_map_measure hfS.aestronglyMeasurable hProj.aemeasurable).mpr hIntS
    have hIntMapD : Integrable fD (P.map proj) :=
      (integrable_map_measure hfD.aestronglyMeasurable hProj.aemeasurable).mpr hIntD
    have : IsProbabilityMeasure ((P.map proj).map fS) :=
      (Measure.isProbabilityMeasure_map_iff hfS.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((P.map proj).map fD) :=
      (Measure.isProbabilityMeasure_map_iff hfD.aemeasurable).mpr inferInstance
    have hIntPushS : Integrable id ((P.map proj).map fS) :=
      (integrable_map_measure aestronglyMeasurable_id hfS.aemeasurable).mpr hIntMapS
    have hIntPushD : Integrable id ((P.map proj).map fD) :=
      (integrable_map_measure aestronglyMeasurable_id hfD.aemeasurable).mpr hIntMapD
    have hExpS : ∫ x, id x ∂((P.map proj).map fS) = 0 := by
      rw [integral_map hfS.aemeasurable aestronglyMeasurable_id]
      change ∫ x, fS x ∂(P.map proj) = 0
      rw [integral_map hProj.aemeasurable hfS.aestronglyMeasurable]
      dsimp only [P]
      rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
        ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
      fin_cases n <;>
        simp [proj, fS, b, pModelBid, pModelNodeSupplyRev_apply, integral_smul_measure]
    have hExpD : ∫ x, id x ∂((P.map proj).map fD) = 0 := by
      rw [integral_map hfD.aemeasurable aestronglyMeasurable_id]
      change ∫ x, fD x ∂(P.map proj) = 0
      rw [integral_map hProj.aemeasurable hfD.aestronglyMeasurable]
      dsimp only [P]
      rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
        ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
      fin_cases n <;>
        simp [proj, fD, b, pModelBid, pModelNodeDemandRev_apply, integral_smul_measure] <;>
        norm_num
    refine ⟨?_, ?_⟩
    · rw [nodalMarginal_def, ProbabilityTheory.rvExpectedShortfall_apply]
      exact hExpS.symm.trans_le
        (ProbabilityTheory.integral_le_expectedShortfall hIntPushS ⟨h12.1.le, h12.2⟩)
    · rw [nodalMarginal_def, ProbabilityTheory.rvExpectedShortfall_apply]
      exact hExpD.symm.trans_le
        (ProbabilityTheory.integral_le_expectedShortfall hIntPushD ⟨h12.1.le, h12.2⟩)
  rw [hJointZero, Fin.sum_univ_two]
  linarith [hNode0, (hNonneg 0).2, (hNonneg 1).1, (hNonneg 1).2]

private lemma measurable_toPricePair2 :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((!₂[p.1.1, p.2.1], !₂[p.1.2, p.2.2]) : PricePairSpace 2)) := by
  have hVec : ∀ f g : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ, Measurable f → Measurable g →
      Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ !₂[f p, g p]) := fun f g hf hg ↦
    (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun n ↦ by
      fin_cases n <;> simpa using ‹_›)
  exact (hVec _ _ measurable_fst.fst measurable_snd.fst).prodMk
    (hVec _ _ measurable_fst.snd measurable_snd.snd)

/-- Product-measure counterexample for `Figure 1` vs `Eq. (15)`: even when nodes are genuinely
independent (`P_indep` is the pushforward of `μ × μ`), joint Expected Shortfall (`≤ 2`) is
strictly less than Figure 1's sum of nodal marginal Expected Shortfalls (`≥ 4`). -/
theorem strict_expectedShortfall_pModel_lt_sum_marginals_indep :
    let μ : Measure (ℝ × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (10 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((-2 : ℝ), (10 : ℝ))
    let toPair2 : (ℝ × ℝ) × (ℝ × ℝ) → PricePairSpace 2 :=
      fun p ↦ (!₂[p.1.1, p.2.1], !₂[p.1.2, p.2.2])
    let P_indep : Measure (PricePairSpace 2) := (μ.prod μ).map toPair2
    let pSup : Fin 2 → ℝ := fun _ ↦ 0
    let pDem : Fin 2 → ℝ := fun _ ↦ -10
    P_indep.map (fun ω ↦ ((ω.1.ofLp 0, ω.2.ofLp 0), (ω.1.ofLp 1, ω.2.ofLp 1))) = μ.prod μ ∧
      ProbabilityTheory.rvExpectedShortfall P_indep (1 - (1 / 2 : ℝ))
          (fun ω ↦ -bidClearedRevenue (pModelBid pSup pDem) ω) ≤ 2 ∧
      4 ≤ ∑ n : Fin 2, ProbabilityTheory.rvExpectedShortfall (nodalMarginal P_indep n)
          (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeRev (pSup n) (pDem n) x) := by
  intro μ toPair2 P_indep pSup pDem
  have hμProb : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hProdProb : IsProbabilityMeasure (μ.prod μ) := inferInstance
  have hIndepProb : IsProbabilityMeasure P_indep :=
    (Measure.isProbabilityMeasure_map_iff measurable_toPricePair2.aemeasurable).mpr inferInstance
  have hSplitMeas : Measurable (fun ω : PricePairSpace 2 ↦
      ((ω.1.ofLp 0, ω.2.ofLp 0), (ω.1.ofLp 1, ω.2.ofLp 1))) :=
    (measurable_nodePair (N := 2) 0).prodMk (measurable_nodePair (N := 2) 1)
  have hSplitEq : P_indep.map (fun ω ↦ ((ω.1.ofLp 0, ω.2.ofLp 0), (ω.1.ofLp 1, ω.2.ofLp 1))) =
      μ.prod μ := by
    rw [show P_indep.map _ = (μ.prod μ).map (_ ∘ toPair2) from
      Measure.map_map hSplitMeas measurable_toPricePair2]
    have hid : (fun ω : PricePairSpace 2 ↦
        ((ω.1.ofLp 0, ω.2.ofLp 0), (ω.1.ofLp 1, ω.2.ofLp 1))) ∘ toPair2 = id := by
      ext p <;> simp [toPair2]
    rw [hid, Measure.map_id]
  have h12 : (1 - (1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμAdd : ∀ g : ℝ × ℝ → ℝ,
      ∫ x, g x ∂μ = (1 / 2 : ℝ) * g (2, 10) + (1 / 2 : ℝ) * g (-2, 10) := fun g ↦ by
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
    simp only [integral_smul_measure, smul_eq_mul, integral_dirac]
    norm_num
  let S2 : Set (ℝ × ℝ) := {((2 : ℝ), (10 : ℝ)), ((-2 : ℝ), (10 : ℝ))}
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_singleton _).insert _
  have hμ_null : μ S2ᶜ = 0 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS2_meas.compl]
    simp [S2]
  have hProd_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ S2 ×ˢ S2 := by
    rw [ae_iff]
    have hU1 : (μ.prod μ) (S2ᶜ ×ˢ (Set.univ : Set (ℝ × ℝ))) = 0 := by
      rw [Measure.prod_prod, hμ_null, zero_mul]
    have hU2 : (μ.prod μ) ((Set.univ : Set (ℝ × ℝ)) ×ˢ S2ᶜ) = 0 := by
      rw [Measure.prod_prod, hμ_null, mul_zero]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hU1 hU2)
    change ¬ (p.1 ∈ S2 ∧ p.2 ∈ S2) at hp
    by_cases h1 : p.1 ∈ S2
    · exact Or.inr ⟨Set.mem_univ _, fun h2 ↦ hp ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, Set.mem_univ _⟩
  let X : PricePairSpace 2 → ℝ := fun ω ↦ -bidClearedRevenue (pModelBid pSup pDem) ω
  have hX_meas : Measurable X := (measurable_bidClearedRevenue _).neg
  have hX_eval : ∀ p ∈ S2 ×ˢ S2,
      X (toPair2 p) = -(p.1.1 + p.2.1) ∧ |X (toPair2 p)| ≤ 4 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [S2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    · simp only [X, toPair2, pModelBid, bidClearedRevenue_apply,
        clearedRevenue_eq_sum_nodes_segments, Fin.sum_univ_two, Fin.sum_univ_one, pSup, pDem]
      norm_num
  have hX_prod_int : Integrable (fun p ↦ X (toPair2 p)) (μ.prod μ) :=
    Integrable.of_bound (hX_meas.comp measurable_toPricePair2).aestronglyMeasurable 4
      (hProd_ae.mono fun p hp ↦ by simpa [Real.norm_eq_abs] using (hX_eval p hp).2)
  have hX_indep_int : Integrable X P_indep :=
    (integrable_map_measure hX_meas.aestronglyMeasurable
      measurable_toPricePair2.aemeasurable).mpr hX_prod_int
  have hX_push_int : Integrable id (P_indep.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX_indep_int
  have hMax_int : Integrable (fun p ↦ max (X (toPair2 p)) 0) (μ.prod μ) :=
    Integrable.of_bound
      ((hX_meas.comp measurable_toPricePair2).max measurable_const).aestronglyMeasurable
      4 (hProd_ae.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_trans (le_abs_self _) (hX_eval p hp).2) (by norm_num))
  have hMax_eq : ∫ x, max (x - 0) 0 ∂(P_indep.map X) = 1 := by
    simp_rw [sub_zero]
    have hM1 : ∫ x : ℝ, max x 0 ∂(P_indep.map X) = ∫ ω, max (X ω) 0 ∂P_indep :=
      integral_map hX_meas.aemeasurable
        (measurable_id.max measurable_const).aestronglyMeasurable
    have hM2 : ∫ ω, max (X ω) 0 ∂P_indep = ∫ p, max (X (toPair2 p)) 0 ∂(μ.prod μ) :=
      integral_map measurable_toPricePair2.aemeasurable
        (hX_meas.max measurable_const).aestronglyMeasurable
    rw [hM1, hM2, integral_prod _ hMax_int]
    have hEval : ∀ x ∈ S2, ∫ y, max (X (toPair2 (x, y))) 0 ∂μ =
        (1 / 2 : ℝ) * max (-(x.1 + 2)) 0 + (1 / 2 : ℝ) * max (-(x.1 + (-2))) 0 :=
      fun x hx ↦ by
        rw [hμAdd, (hX_eval (x, (2, 10)) ⟨hx, by simp [S2]⟩).1,
          (hX_eval (x, (-2, 10)) ⟨hx, by simp [S2]⟩).1]
    have hOuter : ∫ x, ∫ y, max (X (toPair2 (x, y))) 0 ∂μ ∂μ =
        (1 / 2 : ℝ) * ∫ y, max (X (toPair2 ((2, 10), y))) 0 ∂μ +
          (1 / 2 : ℝ) * ∫ y, max (X (toPair2 ((-2, 10), y))) 0 ∂μ :=
      hμAdd (fun x ↦ ∫ y, max (X (toPair2 (x, y))) 0 ∂μ)
    rw [hOuter, hEval (2, 10) (by simp [S2]), hEval (-2, 10) (by simp [S2])]
    norm_num
  have hJointLe : ProbabilityTheory.rvExpectedShortfall P_indep (1 - (1 / 2 : ℝ))
      (fun ω ↦ -bidClearedRevenue (pModelBid pSup pDem) ω) ≤ 2 := by
    rw [ProbabilityTheory.rvExpectedShortfall_apply]
    change ProbabilityTheory.expectedShortfall (P_indep.map X) (1 - (1 / 2 : ℝ)) ≤ 2
    refine (ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj hX_push_int h12 0).trans ?_
    rw [ProbabilityTheory.rockafellarUryasevObj_apply, hMax_eq]
    norm_num
  have hMargEq : ∀ n : Fin 2, nodalMarginal P_indep n = μ := fun n ↦ by
    rw [nodalMarginal_def, Measure.map_map (measurable_nodePair n) measurable_toPricePair2]
    fin_cases n
    · have hComp : (fun ω : PricePairSpace 2 ↦ (ω.1.ofLp 0, ω.2.ofLp 0)) ∘ toPair2 =
          Prod.fst := by ext p <;> simp [toPair2]
      change Measure.map
        ((fun ω : PricePairSpace 2 ↦ (ω.1.ofLp 0, ω.2.ofLp 0)) ∘ toPair2) (μ.prod μ) = μ
      rw [hComp, Measure.map_fst_prod, measure_univ, one_smul]
    · have hComp : (fun ω : PricePairSpace 2 ↦ (ω.1.ofLp 1, ω.2.ofLp 1)) ∘ toPair2 =
          Prod.snd := by ext p <;> simp [toPair2]
      change Measure.map
        ((fun ω : PricePairSpace 2 ↦ (ω.1.ofLp 1, ω.2.ofLp 1)) ∘ toPair2) (μ.prod μ) = μ
      rw [hComp, Measure.map_snd_prod, measure_univ, one_smul]
  have hNodeGe : ∀ n : Fin 2,
      (2 : ℝ) ≤ ProbabilityTheory.rvExpectedShortfall (nodalMarginal P_indep n)
        (1 - (1 / 2 : ℝ)) (fun x ↦ -pModelNodeRev (pSup n) (pDem n) x) := fun n ↦ by
    rw [hMargEq n, ProbabilityTheory.rvExpectedShortfall_apply]
    let fN : ℝ × ℝ → ℝ := fun x ↦ -pModelNodeRev (pSup n) (pDem n) x
    have hfN : Measurable fN := (measurable_pModelNodeRev _ _).neg
    have hPush : μ.map fN =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
      rw [Measure.map_add, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac (f := fN), Measure.map_dirac (f := fN)]
      · simp [fN, pSup, pDem, pModelNodeRev_apply, pModelNodeSupplyRev_apply,
          pModelNodeDemandRev_apply]
        norm_num
      · exact hfN.aemeasurable
      · exact hfN.aemeasurable
      · exact hfN
    change (2 : ℝ) ≤ ProbabilityTheory.expectedShortfall (μ.map fN) (1 - (1 / 2 : ℝ))
    rw [hPush]
    exact ge_two_expectedShortfall_symm_twoPoint
  refine ⟨hSplitEq, hJointLe, ?_⟩
  rw [Fin.sum_univ_two]
  linarith [hNodeGe 0, hNodeGe 1]

/-- At risk budget `rho = 3` under the independent-node product measure `P_indep`, the unit-volume
bid `(pSup = 0, pDem = -10)` is feasible in Eq. (15)'s joint P-model (`IsFeasiblePModelESSO`),
yet infeasible in Figure 1's nodal-additive P-model (`IsFeasibleFig1PModelESSO`). -/
theorem fig1_infeasible_pModel_feasible_indep :
    let μ : Measure (ℝ × ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ), (10 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ((-2 : ℝ), (10 : ℝ))
    let toPair2 : (ℝ × ℝ) × (ℝ × ℝ) → PricePairSpace 2 :=
      fun p ↦ (!₂[p.1.1, p.2.1], !₂[p.1.2, p.2.2])
    let P_indep : Measure (PricePairSpace 2) := (μ.prod μ).map toPair2
    let pSup : Fin 2 → ℝ := fun _ ↦ 0
    let pDem : Fin 2 → ℝ := fun _ ↦ -10
    IsFeasiblePModelESSO P_indep (1 / 2) 3 Set.univ pSup pDem ∧
      ¬ IsFeasibleFig1PModelESSO P_indep (1 / 2) 3 Set.univ pSup pDem := by
  intro μ toPair2 P_indep pSup pDem
  obtain ⟨_, hJoint, hSum⟩ := strict_expectedShortfall_pModel_lt_sum_marginals_indep
  refine ⟨⟨hJoint.trans (by norm_num), Set.mem_univ _⟩, fun hFig ↦ ?_⟩
  have hContra : (4 : ℝ) ≤ 3 := hSum.trans hFig.1
  norm_num at hContra

end Papers.arxiv_2210_06543
