module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yonglong Li, Pengfei Huang, Paul H.
   Siegel, "Rate-Constrained Shaping Codes for Finite-State Channels With Cost",
   arXiv:2205.03731 (v1), https://arxiv.org/abs/2205.03731v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03731.GeneralizedVarn

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Varn Optimality, Complete Extension, and Flash Witness (`arXiv:2205.03731v1`)

This module formalizes Lemma 10 (`state::lemma::generalized_varn`), Remark 3, and the Example 2
SLC NAND flash channel witnesses from Section V.B of Liu–Li–Huang–Siegel (`arXiv:2205.03731v1`):
1. Modified total cost `codeTotalCost`, equivalence with `expectedEdgeCount` and
   `expansionFactor * edgeFlowAvgCost`, the Kraft-KL lower bound `≥ log₂ |X|`, the non-asymptotic
   upper bound `≤ log₂ M / q + max w' / q`, and `Tendsto` to `log₂ |X|` as `q → ∞`.
2. Remark 3 (`completeExtendFSCode`): for `|V| ≤ |X|^q`, extending `|V|` designated codewords by
   shortest walks of length `< |V|` makes the state graph $\mathcal{G}_0$ complete on `Finset.univ`
   while preserving prefix-freeness and asymptotic optimality `→ log₂ |X|`.
3. Example 2 non-vacuity witnesses on `flashMemoryChannel` at `S = type2ExpStar flashMemoryChannel`
   for both general alphabets `2 ≤ |X|` and binary `X = Bool` (`q ≥ 2`).

## Main declarations

- `codeTotalCost`, `isStationaryEdgeFlow_asympEdgeProb`,
  `codeTotalCost_modifiedCostChannel_type2ExpStar`, `generalizedVarnCode_modifiedTotalCost_le`,
  `generalizedVarnCode_modifiedTotalCost_ge`, `tendsto_generalizedVarnCode_modifiedTotalCost`.
- `completeExtendFSCode`, `isClosedIrredStateSet_completeExtendFSCode`,
  `completeExtendFSCode_modifiedTotalCost_le`, `completeExtendFSCode_modifiedTotalCost_ge`,
  `tendsto_completeExtendFSCode_modifiedTotalCost`.
- `flashMemoryChannel_type2_modified_properties`, `flashMemoryChannel_generalizedVarn_witness`,
  `flashMemoryChannel_completeExtend_bool_witness`.

## Source correspondence

- `paper.tex:901-976`: Lemma 10 (`state::lemma::generalized_varn`),
  Remark 3, and Example 2 (`flashMemoryChannel`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open Filter InformationTheory ProbabilityTheory TauCeti
open scoped BigOperators Matrix Topology

section Lemma7TotalCost

variable {V : Type*} [Fintype V]

/-- Total cost per source symbol of a finite-state code `φ` measured under edge costs `costCh`
(`paper.tex:760, 909`). -/
def codeTotalCost {ch : CostlyChannel V} (costCh : CostlyChannel V) {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    ℝ :=
  (∑ e : V × V, expectedEdgeCount φ src hVG e * costCh.cost e.1 e.2) / (q : ℝ)

lemma codeTotalCost_def {ch : CostlyChannel V} (costCh : CostlyChannel V) {X : Type*} [Fintype X]
    {q : ℕ} (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost costCh φ src hVG =
      (∑ e : V × V, expectedEdgeCount φ src hVG e * costCh.cost e.1 e.2) / (q : ℝ) := by
  simp only [codeTotalCost]

lemma codeTotalCost_eq_sum_walkCost {ch : CostlyChannel V} {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] {q : ℕ} (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp) φ src hVG =
      (∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p *
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk p.1.1 p.2)) / (q : ℝ) := by
  classical
  rw [codeTotalCost_def]
  congr 1
  simp_rw [expectedEdgeCount_def, Finset.sum_mul, Finset.sum_comm (s := Finset.univ)
    (t := (Finset.univ : Finset (StateSub VG × (Fin q → X))))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [walkCost_modifiedCostChannel_eq_edgeSeqCost ch hP_stoch hP_supp,
    edgeSeqCost_eq_sum_countEdgeOcc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

lemma codeTotalCost_eq_expansionFactor_mul_edgeFlowAvgCost {ch : CostlyChannel V}
    (costCh : CostlyChannel V) {X : Type*} [Fintype X] {q : ℕ} (φ : FSCode ch X q)
    (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost costCh φ src hVG =
      expansionFactor φ src hVG *
        edgeFlowAvgCost costCh
          (fun e ↦ expectedEdgeCount φ src hVG e / expectedCodewordLength φ src hVG) := by
  have hlen_ne : expectedCodewordLength φ src hVG ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)).ne'
  rw [codeTotalCost_def, expansionFactor_def, edgeFlowAvgCost_eq_sum_prod, div_mul_eq_mul_div,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  field_simp [hlen_ne]

lemma isStationaryEdgeFlow_asympEdgeProb {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) :
    IsStationaryEdgeFlow ch
      (fun e ↦ expectedEdgeCount φ src hVG e / expectedCodewordLength φ src hVG) := by
  classical
  have hlen_pos : 0 < expectedCodewordLength φ src hVG :=
    lt_of_lt_of_le zero_lt_one (expectedCodewordLength_ge_one φ src hVG)
  rw [isStationaryEdgeFlow_def]
  refine ⟨isProbDist_iff.mpr ⟨fun e ↦ div_nonneg (expectedEdgeCount_nonneg φ src hVG e) hlen_pos.le,
    ?_⟩, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [← Finset.sum_div, sum_expectedEdgeCount_eq_expectedCodewordLength, div_self hlen_pos.ne']
  · have hzero : expectedEdgeCount φ src hVG (i, j) = 0 := by
      rw [expectedEdgeCount_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hval := ((isValidEdgeSeq_def ch _).mp (isValidEdgeSeq_walkEdges ch
        (φ.codewalk p.1.1 p.2))).1
      have hc0 : countEdgeOcc (i, j) (walkEdges ch (φ.codewalk p.1.1 p.2)) = 0 := by
        rw [countEdgeOcc_def, List.count_eq_zero]
        exact fun hmem ↦ hij (hval (i, j) hmem)
      simp [hc0]
    rw [hzero, zero_div]
  · simp_rw [← Finset.sum_div, expectedEdgeCount_flowConservation]

/-- Bridge between Section V.A (`type2ExpStar`) and Section V.B: at `S = type2ExpStar ch`,
the modified total cost equals `S⋆ * T(φ)`. -/
theorem codeTotalCost_modifiedCostChannel_type2ExpStar [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) {X : Type*} [Fintype X]
    {q : ℕ} (φ : FSCode ch X q) (src : IIDSource X) {VG : Finset V}
    (hVG : IsClosedIrredStateSet φ VG) :
    codeTotalCost (modifiedCostChannel ch (maxentropicKernel ch (type2ExpStar ch))
        (isStochasticMatrix_maxentropicKernel ch (type2ExpStar ch))
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj ch)) φ src hVG =
      type2ExpStar ch * codeTotalCost ch φ src hVG := by
  rw [codeTotalCost_eq_expansionFactor_mul_edgeFlowAvgCost,
    codeTotalCost_eq_expansionFactor_mul_edgeFlowAvgCost ch,
    edgeFlowAvgCost_modifiedCostChannel_maxentropic ch (type2ExpStar ch)
      (isStationaryEdgeFlow_asympEdgeProb φ src hVG),
    perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one, add_zero]
  ring

private lemma wordPMF_uniformSource_toReal {X : Type*} [Fintype X] [Nonempty X] (q : ℕ)
    (w : Fin q → X) :
    (wordPMF (uniformSource X) q w).toReal = (Fintype.card (Fin q → X) : ℝ)⁻¹ := by
  rw [wordPMF_apply, uniformSource_pmf]
  simp only [PMF.uniformFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
    Nat.cast_pow, inv_pow]

lemma codeTotalCost_ge_of_kraft_le_one {ch : CostlyChannel V} {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] [Nonempty X] {q : ℕ} (hq : 1 ≤ q)
    (φ : FSCode ch X q) {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG)
    (hkraft : ∀ v_k : V, ∑ w : Fin q → X, (2 : ℝ) ^
      (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w)) ≤ 1) :
    Real.logb 2 (Fintype.card X) ≤
      codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp) φ (uniformSource X) hVG := by
  let K : ℕ := Fintype.card (Fin q → X)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hrow_ge : ∀ v_k : V, (q : ℝ) * Real.logb 2 (Fintype.card X) ≤
      ∑ w : Fin q → X, (wordPMF (uniformSource X) q w).toReal *
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) := fun v_k ↦ by
    let Z : ℝ := ∑ w : Fin q → X,
      (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w))
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun w _ ↦ Real.rpow_pos_of_pos zero_lt_two _) Finset.univ_nonempty
    let U : (Fin q → X) → ℝ := fun _ ↦ (K : ℝ)⁻¹
    let Q : (Fin q → X) → ℝ := fun w ↦
      (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w)) / Z
    have hQ_pos : ∀ w, 0 < Q w := fun w ↦ div_pos (Real.rpow_pos_of_pos zero_lt_two _) hZ_pos
    have hKL : 0 ≤ discreteKLDiv U Q := by
      refine discreteKLDiv_nonneg (fun _ ↦ inv_nonneg.mpr hK_pos.le) (fun w ↦ (hQ_pos w).le)
        ?_ ?_ (fun w hq0 ↦ absurd hq0 (hQ_pos w).ne')
      · simp [U, K]
      · simp_rw [Q, ← Finset.sum_div]; exact div_self hZ_pos.ne'
    have hKL_eq : discreteKLDiv U Q =
        -Real.log (K : ℝ) + Real.log Z + Real.log 2 * ∑ w : Fin q → X,
          (K : ℝ)⁻¹ * walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) := by
      rw [discreteKLDiv_eq_sum]
      have hterm : ∀ w : Fin q → X, U w * Real.log (U w / Q w) =
          (K : ℝ)⁻¹ * (-Real.log (K : ℝ) + Real.log Z) +
            Real.log 2 * ((K : ℝ)⁻¹ *
              walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w)) := fun w ↦ by
        rw [div_div_eq_mul_div, Real.log_div (mul_pos (inv_pos.mpr hK_pos) hZ_pos).ne'
            (Real.rpow_pos_of_pos zero_lt_two _).ne',
          Real.log_mul (inv_pos.mpr hK_pos).ne' hZ_pos.ne', Real.log_inv,
          Real.log_rpow zero_lt_two]
        dsimp only [U]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hc : (Fintype.card (Fin q → X) : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hK_pos.ne'
      rw [← mul_assoc, hc, one_mul]
    rw [hKL_eq] at hKL
    have hlogZ : Real.log Z ≤ 0 := Real.log_nonpos hZ_pos.le (hkraft v_k)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log (K : ℝ) / Real.log 2 ≤ ∑ w : Fin q → X,
        (K : ℝ)⁻¹ * walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) :=
      (div_le_iff₀ hlog2).mpr (by linarith)
    have hcard_log : Real.log (K : ℝ) / Real.log 2 = (q : ℝ) * Real.logb 2 (Fintype.card X) := by
      simp [K, Fintype.card_fin, Real.logb, Real.log_pow]; ring
    rw [hcard_log] at hdiv
    simpa only [wordPMF_uniformSource_toReal, K] using hdiv
  have hsum_ge : (q : ℝ) * Real.logb 2 (Fintype.card X) ≤
      ∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ (uniformSource X) hVG p *
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk p.1.1 p.2) := by
    simp_rw [codewordStationaryDist_apply, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    have hsum_vg : ∑ v : StateSub VG, stateStationaryDist φ (uniformSource X) hVG v.1 = 1 := by
      have h1 := (stateStationaryDist_isProbDist φ (uniformSource X) hVG).sum_eq_one
      have hsub : (∑ v : StateSub VG, stateStationaryDist φ (uniformSource X) hVG v.1) =
          ∑ v ∈ VG, stateStationaryDist φ (uniformSource X) hVG v :=
        Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsub, Finset.sum_subset (Finset.subset_univ VG) fun v _ hv ↦
        stateStationaryDist_eq_zero_of_notMem φ (uniformSource X) hVG hv, h1]
    calc (q : ℝ) * Real.logb 2 (Fintype.card X)
        = ∑ v : StateSub VG, stateStationaryDist φ (uniformSource X) hVG v.1 *
            ((q : ℝ) * Real.logb 2 (Fintype.card X)) := by
          rw [← Finset.sum_mul, hsum_vg, one_mul]
      _ ≤ ∑ v : StateSub VG, stateStationaryDist φ (uniformSource X) hVG v.1 *
            ∑ w : Fin q → X, (wordPMF (uniformSource X) q w).toReal *
              walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v.1 w) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hrow_ge v.1)
            (stateStationaryDist_nonneg φ (uniformSource X) hVG v.1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [codeTotalCost_eq_sum_walkCost hP_stoch hP_supp]
  exact (le_div_iff₀ hq_pos).mpr (by linarith)

lemma codeTotalCost_le_of_walkCost_le {ch : CostlyChannel V} {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] {q : ℕ} (hq : 1 ≤ q) (φ : FSCode ch X q) (src : IIDSource X)
    {VG : Finset V} (hVG : IsClosedIrredStateSet φ VG) {B : ℝ}
    (hB : ∀ v w, walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v w) ≤ B) :
    codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp) φ src hVG ≤ B / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [codeTotalCost_eq_sum_walkCost hP_stoch hP_supp]
  refine div_le_div_of_nonneg_right ?_ hq_pos.le
  have hprob := codewordStationaryDist_isProbDist φ src hVG
  calc ∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p *
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk p.1.1 p.2)
      ≤ ∑ p : StateSub VG × (Fin q → X), codewordStationaryDist φ src hVG p * B :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hB p.1.1 p.2) (hprob.nonneg p)
    _ = B := by rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]

/-- **Lemma 10 (`state::lemma::generalized_varn`, `paper.tex:901-914`), upper bound**: the
modified total cost of `generalizedVarnCode` is at most `log₂ M / q + max w' / q`. -/
theorem generalizedVarnCode_modifiedTotalCost_le (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (q : ℕ) (hq : 1 ≤ q)
    (v₀ : V) {VG : Finset V}
    (hVG : IsClosedIrredStateSet (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) VG) :
    codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) (uniformSource X) hVG ≤
      Real.logb 2 (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) / (q : ℝ) +
        maxCost (modifiedCostChannel ch P hP_stoch hP_supp) / (q : ℝ) := by
  rw [← add_div]
  exact codeTotalCost_le_of_walkCost_le hP_stoch hP_supp hq _ (uniformSource X) hVG
    (fun v w ↦ generalizedVarnCode_walkCost_le ch hP_stoch hP_supp hlt X q v₀ v w)

/-- **Lemma 10, lower bound**: the modified total cost of `generalizedVarnCode` under a uniform
source is at least `log₂ |X|`. -/
theorem generalizedVarnCode_modifiedTotalCost_ge (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (q : ℕ) (hq : 1 ≤ q)
    (v₀ : V) {VG : Finset V}
    (hVG : IsClosedIrredStateSet (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) VG) :
    Real.logb 2 (Fintype.card X) ≤
      codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) (uniformSource X) hVG :=
  codeTotalCost_ge_of_kraft_le_one hP_stoch hP_supp hq _ hVG
    (fun v_k ↦ generalizedVarnCode_kraft_sum_le_one ch hP_stoch hP_supp hlt X q v₀ v_k)

lemma tendsto_of_logb_card_sandwich {a : ℕ} (b : ℕ) (ha : 2 ≤ a) (C : ℝ)
    (f : ℕ → ℝ) (hf_ev : ∀ᶠ q : ℕ in atTop,
      1 ≤ q ∧ Real.logb 2 (a : ℝ) ≤ f q ∧
        f q ≤ Real.logb 2 ((a ^ q + b : ℕ) : ℝ) / (q : ℝ) + C / (q : ℝ)) :
    Tendsto f atTop (𝓝 (Real.logb 2 (a : ℝ))) := by
  let D : ℝ := Real.logb 2 (1 + (b : ℝ)) + C
  have hupper : ∀ᶠ q : ℕ in atTop, f q ≤ Real.logb 2 (a : ℝ) + D / (q : ℝ) := by
    refine hf_ev.mono fun q ⟨hq, _, hfu⟩ ↦ ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have ha_ge : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hap_pos : (0 : ℝ) < (a : ℝ) ^ q := pow_pos (by linarith) q
    have hap_ge : (1 : ℝ) ≤ (a : ℝ) ^ q := one_le_pow₀ (by linarith)
    have hfac : ((a ^ q + b : ℕ) : ℝ) = (a : ℝ) ^ q * (1 + (b : ℝ) / (a : ℝ) ^ q) := by
      push_cast; field_simp [hap_pos.ne']
    have h1b : 1 + (b : ℝ) / (a : ℝ) ^ q ≤ 1 + (b : ℝ) := by
      gcongr; exact div_le_self (Nat.cast_nonneg b) hap_ge
    have h1b_pos : 0 < 1 + (b : ℝ) / (a : ℝ) ^ q := by positivity
    have hlog_eq : Real.logb 2 ((a ^ q + b : ℕ) : ℝ) =
        (q : ℝ) * Real.logb 2 (a : ℝ) + Real.logb 2 (1 + (b : ℝ) / (a : ℝ) ^ q) := by
      rw [hfac, Real.logb_mul hap_pos.ne' h1b_pos.ne']
      simp only [Real.logb, Real.log_pow]
      ring
    have hlog_le : Real.logb 2 (1 + (b : ℝ) / (a : ℝ) ^ q) ≤ Real.logb 2 (1 + (b : ℝ)) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) h1b_pos h1b
    calc f q ≤ Real.logb 2 ((a ^ q + b : ℕ) : ℝ) / (q : ℝ) + C / (q : ℝ) := hfu
      _ ≤ ((q : ℝ) * Real.logb 2 (a : ℝ) + Real.logb 2 (1 + (b : ℝ))) / (q : ℝ) + C / (q : ℝ) := by
          rw [hlog_eq]; gcongr
      _ = Real.logb 2 (a : ℝ) + D / (q : ℝ) := by dsimp only [D]; field_simp [hq_pos.ne']; ring
  have hlim : Tendsto (fun q : ℕ ↦ Real.logb 2 (a : ℝ) + D / (q : ℝ)) atTop
      (𝓝 (Real.logb 2 (a : ℝ))) := by
    have hz : Tendsto (fun q : ℕ ↦ D / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hf_ev.mono fun q hq ↦ hq.2.1) hupper

/-- **Lemma 10 (`state::lemma::generalized_varn`, `paper.tex:909`), asymptotic optimality**: as
`q → ∞`, the modified total cost of `generalizedVarnCode` converges to `log₂ |X|`. -/
theorem tendsto_generalizedVarnCode_modifiedTotalCost (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (hX : 2 ≤ Fintype.card X)
    (v₀ : V) (VG : ℕ → Finset V)
    (hVG : ∀ q, 1 ≤ q →
      IsClosedIrredStateSet (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) (VG q)) :
    Tendsto (fun q : ℕ ↦
      if hq : 1 ≤ q then
        codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
          (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) (uniformSource X) (hVG q hq)
      else 0) atTop (𝓝 (Real.logb 2 (Fintype.card X))) := by
  have : Nonempty V := ⟨v₀⟩
  refine tendsto_of_logb_card_sandwich (Fintype.card V) hX
    (maxCost (modifiedCostChannel ch P hP_stoch hP_supp)) _ ?_
  refine (eventually_ge_atTop 1).mono fun q hq ↦ ?_
  split_ifs with hq'
  · refine ⟨hq, generalizedVarnCode_modifiedTotalCost_ge ch hP_stoch hP_supp hlt X q hq v₀
      (hVG q hq'), ?_⟩
    have hle1 := generalizedVarnCode_modifiedTotalCost_le ch hP_stoch hP_supp hlt X q hq' v₀
      (hVG q hq')
    have hM := (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt X q).2
    have hM_pos : (0 : ℝ) < (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) := by
      exact_mod_cast (Nat.one_le_pow q _ (by omega)).trans
        (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt X q).1
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_pos
      (show (_ : ℝ) ≤ (((Fintype.card X) ^ q + Fintype.card V : ℕ) : ℝ) from
        by exact_mod_cast hM)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact hle1.trans (by gcongr)
  · exact absurd hq hq'

end Lemma7TotalCost

section Remark3CompleteExtension

variable {V : Type*} [Fintype V]

private lemma exists_short_arrowWalk (ch : CostlyChannel V) (u v : V) :
    ∃ p : ArrowWalk ch.graph.AdjHom u v, p.length < Fintype.card V := by
  have : Nonempty V := ⟨u⟩
  obtain ⟨p₀⟩ := nonempty_arrowWalk ch u v
  obtain ⟨p, hp, _⟩ := ArrowWalk.exists_isPath_arrows_subset p₀
  have hnd : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp hp
  have hlen : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
  have hv : ∀ {a b : V} (r : ArrowWalk ch.graph.AdjHom a b),
      r.vertices.length = r.length + 1 := by
    let _ : Quiver V := ⟨ch.graph.AdjHom⟩
    intro a b r
    induction r with
    | nil => rfl
    | cons _ _ ih => rw [ArrowWalk.vertices_cons, List.length_concat]; exact congrArg Nat.succ ih
  exact ⟨p, by have := hv p; omega⟩

private def shortestWalk (ch : CostlyChannel V) (u v : V) : ArrowWalk ch.graph.AdjHom u v :=
  (exists_short_arrowWalk ch u v).choose

private lemma shortestWalk_length_lt (ch : CostlyChannel V) (u v : V) :
    (shortestWalk ch u v).length < Fintype.card V :=
  (exists_short_arrowWalk ch u v).choose_spec

private lemma prefix_or_prefix_of_prefix_append {α : Type*} {l₁ l₂ L : List α}
    (h₁ : l₁ <+: L) (h₂ : l₂ <+: L) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have e₁ : l₁ = L.take l₁.length := by rw [← ht₁, List.take_left]
  have e₂ : l₂ = L.take l₂.length := by rw [← ht₂, List.take_left]
  rcases le_total l₁.length l₂.length with hle | hle
  · left; have h := List.take_prefix l₁.length (L.take l₂.length)
    rw [List.take_take, min_eq_left hle] at h; rwa [← e₁, ← e₂] at h
  · right; have h := List.take_prefix l₂.length (L.take l₁.length)
    rw [List.take_take, min_eq_left hle] at h; rwa [← e₁, ← e₂] at h

private lemma walkCost_modifiedCostChannel_comp (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {s t x : V} (p : ArrowWalk ch.graph.AdjHom s t) (q : ArrowWalk ch.graph.AdjHom t x) :
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (p.comp q) =
      walkCost (modifiedCostChannel ch P hP_stoch hP_supp) p +
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) q := by
  simp [walkCost_modifiedCostChannel_eq_edgeSeqCost, walkEdges_comp]

private lemma edgeSeqCost_le_length_mul_maxCost (costCh : CostlyChannel V) (es : List (V × V)) :
    edgeSeqCost costCh es ≤ (es.length : ℝ) * maxCost costCh := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [edgeSeqCost_def, List.map_cons, List.sum_cons, ← edgeSeqCost_def, List.length_cons,
      Nat.cast_succ, add_mul, one_mul]
    linarith [cost_le_maxCost costCh e.1 e.2]

private lemma walkCost_modifiedCostChannel_le_length_mul_maxCost (ch : CostlyChannel V)
    {P : Matrix V V ℝ} (hP_stoch : IsStochasticMatrix P)
    (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j) {s t : V}
    (p : ArrowWalk ch.graph.AdjHom s t) :
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp) p ≤
      (p.length : ℝ) * maxCost (modifiedCostChannel ch P hP_stoch hP_supp) := by
  rw [walkCost_modifiedCostChannel_eq_edgeSeqCost, ← length_walkEdges ch p]
  exact edgeSeqCost_le_length_mul_maxCost _ (walkEdges ch p)

private def completeExtendEmb (X : Type*) [Fintype X] (q : ℕ)
    (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) : V ↪ (Fin q → X) :=
  (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard)).some

private def completeExtendPair {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q)
    (v_k : V) (w : Fin q → X) : RootedWalk ch v_k := by
  classical
  exact if h : ∃ j : V, completeExtendEmb (V := V) X q hcard j = w then
    ⟨h.choose, (φ.codewalk v_k w).comp (shortestWalk ch (φ.endState v_k w) h.choose)⟩
  else
    ⟨φ.endState v_k w, φ.codewalk v_k w⟩

private lemma completeExtendPair_pos {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q)
    (v_k : V) (w : Fin q → X) (h : ∃ j : V, completeExtendEmb (V := V) X q hcard j = w) :
    completeExtendPair φ hcard v_k w =
      ⟨h.choose, (φ.codewalk v_k w).comp (shortestWalk ch (φ.endState v_k w) h.choose)⟩ := by
  dsimp only [completeExtendPair]; split_ifs; rfl

private lemma completeExtendPair_neg {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q)
    (v_k : V) (w : Fin q → X) (h : ¬ ∃ j : V, completeExtendEmb (V := V) X q hcard j = w) :
    completeExtendPair φ hcard v_k w = ⟨φ.endState v_k w, φ.codewalk v_k w⟩ := by
  dsimp only [completeExtendPair]; split_ifs; rfl

/-- **Remark 3 (`paper.tex:925-928`)**: given `|V| ≤ |X|^q`, extend `|V|` designated codewords
from each state `v_k` by a shortest directed walk (`length < |V|`) to each vertex `j : V`, making
the state graph $\mathcal{G}_0$ complete on `V` while preserving prefix-freeness. -/
def completeExtendFSCode {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) : FSCode ch X q where
  endState v_k w := (completeExtendPair φ hcard v_k w).1
  codewalk v_k w := (completeExtendPair φ hcard v_k w).2
  pos_length v_k w := by
    by_cases h : ∃ j : V, completeExtendEmb (V := V) X q hcard j = w
    · rw [completeExtendPair_pos φ hcard v_k w h]
      dsimp only
      have hp := φ.pos_length v_k w
      rw [← length_walkEdges ch, walkEdges_comp, List.length_append, length_walkEdges]
      omega
    · rw [completeExtendPair_neg φ hcard v_k w h]
      exact φ.pos_length v_k w
  prefix_free v_k := InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun w₁ w₂ hpref ↦ by
    have horig : ∀ w : Fin q → X,
        walkEdges ch (φ.codewalk v_k w) <+: walkEdges ch (completeExtendPair φ hcard v_k w).2 :=
      fun w ↦ by
        by_cases h : ∃ j : V, completeExtendEmb (V := V) X q hcard j = w
        · rw [completeExtendPair_pos φ hcard v_k w h]
          dsimp only
          rw [walkEdges_comp]
          exact List.prefix_append _ _
        · rw [completeExtendPair_neg φ hcard v_k w h]
    have hp1 : walkEdges ch (φ.codewalk v_k w₁) <+:
        walkEdges ch (completeExtendPair φ hcard v_k w₂).2 := (horig w₁).trans hpref
    rcases prefix_or_prefix_of_prefix_append hp1 (horig w₂) with h | h
    · exact (InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp (φ.prefix_free v_k)) w₁ w₂ h
    · exact ((InformationTheory.isPrefixFreeCode_iff_forall_prefix.mp
        (φ.prefix_free v_k)) w₂ w₁ h).symm
  startState := φ.startState

@[simp]
lemma completeExtendFSCode_startState {ch : CostlyChannel V} {X : Type*} [Fintype X] {q : ℕ}
    (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) :
    (completeExtendFSCode φ hcard).startState = φ.startState := by
  simp only [completeExtendFSCode]

/-- **Remark 3 (`paper.tex:925-928`)**: the state graph of `completeExtendFSCode` is complete on
`V`, so `Finset.univ` is a closed irreducible state component (and any `v₀ : V` lies in it). -/
theorem isClosedIrredStateSet_completeExtendFSCode {ch : CostlyChannel V} {X : Type*} [Fintype X]
    {q : ℕ} (φ : FSCode ch X q) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) :
    IsClosedIrredStateSet (completeExtendFSCode φ hcard) Finset.univ := by
  classical
  have : Nonempty (StateSub (Finset.univ : Finset V)) := ⟨⟨φ.startState, Finset.mem_univ _⟩⟩
  rw [isClosedIrredStateSet_def]
  refine ⟨Finset.mem_univ _, fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
  have hnonneg : ∀ a b : StateSub (Finset.univ : Finset V),
      0 ≤ (stateGraph (completeExtendFSCode φ hcard) Finset.univ).adjMatrix ℝ a b := fun a b ↦ by
    simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnonneg]
  intro u v
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [pow_one, Digraph.adjMatrix_apply_of_adj]
  · exact zero_lt_one
  · rw [stateGraph_adj]
    let emb := completeExtendEmb (V := V) X q hcard
    refine ⟨emb v.1, ?_⟩
    have hex : ∃ j : V, completeExtendEmb (V := V) X q hcard j = emb v.1 := ⟨v.1, rfl⟩
    have hch : hex.choose = v.1 := emb.injective hex.choose_spec
    change (completeExtendPair φ hcard u.1 (emb v.1)).1 = v.1
    rw [completeExtendPair_pos φ hcard u.1 (emb v.1) hex, hch]

lemma completeExtendFSCode_walkCost_le {ch : CostlyChannel V} {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] {q : ℕ} (φ : FSCode ch X q)
    (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) (v_k : V) (w : Fin q → X) :
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) ≤
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
          ((completeExtendFSCode φ hcard).codewalk v_k w) ∧
      walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
          ((completeExtendFSCode φ hcard).codewalk v_k w) ≤
        walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) +
          (Fintype.card V : ℝ) * maxCost (modifiedCostChannel ch P hP_stoch hP_supp) := by
  change walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) ≤
      walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (completeExtendPair φ hcard v_k w).2 ∧
    walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (completeExtendPair φ hcard v_k w).2 ≤
      walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w) +
        (Fintype.card V : ℝ) * maxCost (modifiedCostChannel ch P hP_stoch hP_supp)
  by_cases h : ∃ j : V, completeExtendEmb (V := V) X q hcard j = w
  · rw [completeExtendPair_pos φ hcard v_k w h]
    dsimp only
    rw [walkCost_modifiedCostChannel_comp ch hP_stoch hP_supp]
    have hnn := walkCost_nonneg (modifiedCostChannel ch P hP_stoch hP_supp)
      (shortestWalk ch (φ.endState v_k w) h.choose)
    have hlen : ((shortestWalk ch (φ.endState v_k w) h.choose).length : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (shortestWalk_length_lt ch (φ.endState v_k w) h.choose).le
    have hle := (walkCost_modifiedCostChannel_le_length_mul_maxCost ch hP_stoch hP_supp
      (shortestWalk ch (φ.endState v_k w) h.choose)).trans
      (mul_le_mul_of_nonneg_right hlen
        (maxCost_nonneg (modifiedCostChannel ch P hP_stoch hP_supp)))
    exact ⟨le_add_of_nonneg_right hnn, by linarith⟩
  · rw [completeExtendPair_neg φ hcard v_k w h]
    exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (maxCost_nonneg (modifiedCostChannel ch P hP_stoch hP_supp)))⟩

lemma completeExtendFSCode_kraft_sum_le_one {ch : CostlyChannel V} {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    {X : Type*} [Fintype X] {q : ℕ} (φ : FSCode ch X q)
    (hcard : Fintype.card V ≤ (Fintype.card X) ^ q)
    (hkraft : ∀ v_k : V, ∑ w : Fin q → X, (2 : ℝ) ^
      (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp) (φ.codewalk v_k w)) ≤ 1)
    (v_k : V) :
    ∑ w : Fin q → X, (2 : ℝ) ^ (-walkCost (modifiedCostChannel ch P hP_stoch hP_supp)
      ((completeExtendFSCode φ hcard).codewalk v_k w)) ≤ 1 := by
  refine (Finset.sum_le_sum fun w _ ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (completeExtendFSCode_walkCost_le hP_stoch hP_supp φ hcard v_k w).1)).trans
    (hkraft v_k)

/-- **Remark 3, non-asymptotic upper bound**: extending `generalizedVarnCode` to make
$\mathcal{G}_0$ complete adds at most `|V| * max w'` to each codeword cost, giving modified total
cost `≤ log₂ M / q + (|V| + 1) * max w' / q` on `Finset.univ`. -/
theorem completeExtendFSCode_modifiedTotalCost_le (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (q : ℕ) (hq : 1 ≤ q)
    (v₀ : V) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) :
    codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (completeExtendFSCode (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) hcard)
        (uniformSource X)
        (isClosedIrredStateSet_completeExtendFSCode _ hcard) ≤
      Real.logb 2 (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) / (q : ℝ) +
        ((Fintype.card V + 1 : ℕ) : ℝ) *
          maxCost (modifiedCostChannel ch P hP_stoch hP_supp) / (q : ℝ) := by
  rw [← add_div]
  refine codeTotalCost_le_of_walkCost_le hP_stoch hP_supp hq _ (uniformSource X) _ fun v w ↦ ?_
  have h1 := (completeExtendFSCode_walkCost_le hP_stoch hP_supp
    (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) hcard v w).2
  have h2 := generalizedVarnCode_walkCost_le ch hP_stoch hP_supp hlt X q v₀ v w
  push_cast
  linarith

/-- **Remark 3, lower bound**: the complete extension of `generalizedVarnCode` has modified total
cost at least `log₂ |X|`. -/
theorem completeExtendFSCode_modifiedTotalCost_ge (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (q : ℕ) (hq : 1 ≤ q)
    (v₀ : V) (hcard : Fintype.card V ≤ (Fintype.card X) ^ q) :
    Real.logb 2 (Fintype.card X) ≤
      codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
        (completeExtendFSCode (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) hcard)
        (uniformSource X)
        (isClosedIrredStateSet_completeExtendFSCode _ hcard) :=
  codeTotalCost_ge_of_kraft_le_one hP_stoch hP_supp hq _ _
    (completeExtendFSCode_kraft_sum_le_one hP_stoch hP_supp _ hcard
      (generalizedVarnCode_kraft_sum_le_one ch hP_stoch hP_supp hlt X q v₀))

/-- **Remark 3, asymptotic optimality**: as `q → ∞`, the complete-state-graph extension
`completeExtendFSCode` on `Finset.univ` still achieves modified total cost `→ log₂ |X|`. -/
theorem tendsto_completeExtendFSCode_modifiedTotalCost (ch : CostlyChannel V) {P : Matrix V V ℝ}
    (hP_stoch : IsStochasticMatrix P) (hP_supp : ∀ i j, 0 < P i j ↔ ch.graph.Adj i j)
    (hlt : 1 < perronRootS ch 0) (X : Type*) [Fintype X] [Nonempty X] (hX : 2 ≤ Fintype.card X)
    (v₀ : V) :
    Tendsto (fun q : ℕ ↦
      if hq : 1 ≤ q ∧ Fintype.card V ≤ (Fintype.card X) ^ q then
        codeTotalCost (modifiedCostChannel ch P hP_stoch hP_supp)
          (completeExtendFSCode (generalizedVarnCode ch hP_stoch hP_supp hlt X q v₀) hq.2)
          (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hq.2)
      else 0) atTop (𝓝 (Real.logb 2 (Fintype.card X))) := by
  have : Nonempty V := ⟨v₀⟩
  let C : ℝ := ((Fintype.card V + 1 : ℕ) : ℝ) * maxCost (modifiedCostChannel ch P hP_stoch hP_supp)
  refine tendsto_of_logb_card_sandwich (Fintype.card V) hX C _ ?_
  refine (eventually_ge_atTop (max 1 (Fintype.card V))).mono fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (le_max_left 1 (Fintype.card V)).trans hq
  have hqV : Fintype.card V ≤ q := (le_max_right 1 (Fintype.card V)).trans hq
  have hcard : Fintype.card V ≤ (Fintype.card X) ^ q :=
    (Nat.lt_two_pow_self.le).trans
      ((Nat.pow_le_pow_right (by omega) hqV).trans (Nat.pow_le_pow_left hX q))
  split_ifs with hcond
  · refine ⟨hq1, completeExtendFSCode_modifiedTotalCost_ge ch hP_stoch hP_supp hlt X q hq1 v₀
      hcond.2, ?_⟩
    have hle1 := completeExtendFSCode_modifiedTotalCost_le ch hP_stoch hP_supp hlt X q hq1 v₀
      hcond.2
    have hM := (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt X q).2
    have hM_pos : (0 : ℝ) < (varnMaxLeaves ch hP_stoch hP_supp hlt X q : ℝ) := by
      exact_mod_cast (Nat.one_le_pow q _ (by omega)).trans
        (varnMaxLeaves_bounds ch hP_stoch hP_supp hlt X q).1
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_pos
      (show (_ : ℝ) ≤ (((Fintype.card X) ^ q + Fintype.card V : ℕ) : ℝ) from
        by exact_mod_cast hM)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    exact hle1.trans (by gcongr)
  · exact absurd ⟨hq1, hcard⟩ hcond

end Remark3CompleteExtension

section Example3FlashWitness

/-- **Example 2 (`paper.tex:930-976`), modified channel properties**: at `S⋆ = type2ExpStar`,
`flashMemoryChannel` satisfies stochasticity, edge-support equivalence, `1 < λ(0)`, absence of
cost-0 cycles, and the unit-Kraft property on `modifiedCostChannel`. -/
theorem flashMemoryChannel_type2_modified_properties :
    let SStar := type2ExpStar flashMemoryChannel
    let P := maxentropicKernel flashMemoryChannel SStar
    IsStochasticMatrix P ∧
      (∀ i j, 0 < P i j ↔ flashMemoryChannel.graph.Adj i j) ∧
      1 < perronRootS flashMemoryChannel 0 ∧
      NoCostZeroCycle (modifiedCostChannel flashMemoryChannel P
        (isStochasticMatrix_maxentropicKernel flashMemoryChannel SStar)
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj flashMemoryChannel)) ∧
      IsUnitKraftChannel (modifiedCostChannel flashMemoryChannel P
        (isStochasticMatrix_maxentropicKernel flashMemoryChannel SStar)
        (fun _ _ ↦ maxentropicKernel_pos_iff_adj flashMemoryChannel)) := by
  have h1 := flashMemoryChannel_type2_witness.1
  refine ⟨isStochasticMatrix_maxentropicKernel flashMemoryChannel _,
    fun _ _ ↦ maxentropicKernel_pos_iff_adj flashMemoryChannel, h1,
    modifiedChannel_noCostZeroCycle flashMemoryChannel _ _ h1,
    isUnitKraftChannel_modifiedCostChannel flashMemoryChannel _ _⟩

/-- **Example 2, general alphabet witness**: for every finite alphabet `X` with `2 ≤ |X|`,
`flashMemoryChannel` at `S = type2ExpStar flashMemoryChannel` supports `generalizedVarnCode` and
its complete extension `completeExtendFSCode` on `Finset.univ` (whenever `4 ≤ |X|^q`), with
modified total cost converging to `log₂ |X|` and original total cost converging to
`log₂ |X| / S⋆`. -/
theorem flashMemoryChannel_generalizedVarn_witness {X : Type*} [Fintype X] [Nonempty X]
    (hX : 2 ≤ Fintype.card X) (v₀ : Bool × Bool) :
    let SStar := type2ExpStar flashMemoryChannel
    let P := maxentropicKernel flashMemoryChannel SStar
    let hP_stoch := isStochasticMatrix_maxentropicKernel flashMemoryChannel SStar
    let hP_supp := fun _ _ ↦ maxentropicKernel_pos_iff_adj flashMemoryChannel (S := SStar)
    let hlt := flashMemoryChannel_type2_witness.1
    (∀ q, 1 ≤ q → ∀ (hcard : Fintype.card (Bool × Bool) ≤ (Fintype.card X) ^ q),
      IsClosedIrredStateSet (completeExtendFSCode
        (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀) hcard) Finset.univ ∧
      Real.logb 2 (Fintype.card X) ≤ codeTotalCost
        (modifiedCostChannel flashMemoryChannel P hP_stoch hP_supp)
        (completeExtendFSCode (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀)
          hcard) (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hcard) ∧
      codeTotalCost (modifiedCostChannel flashMemoryChannel P hP_stoch hP_supp)
        (completeExtendFSCode (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀)
          hcard) (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hcard) ≤
        Real.logb 2 (varnMaxLeaves flashMemoryChannel hP_stoch hP_supp hlt X q : ℝ) / (q : ℝ) +
          ((Fintype.card (Bool × Bool) + 1 : ℕ) : ℝ) *
            maxCost (modifiedCostChannel flashMemoryChannel P hP_stoch hP_supp) / (q : ℝ)) ∧
    Tendsto (fun q : ℕ ↦
      if hq : 1 ≤ q ∧ Fintype.card (Bool × Bool) ≤ (Fintype.card X) ^ q then
        codeTotalCost (modifiedCostChannel flashMemoryChannel P hP_stoch hP_supp)
          (completeExtendFSCode
            (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀) hq.2)
          (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hq.2)
      else 0) atTop (𝓝 (Real.logb 2 (Fintype.card X))) ∧
    Tendsto (fun q : ℕ ↦
      if hq : 1 ≤ q ∧ Fintype.card (Bool × Bool) ≤ (Fintype.card X) ^ q then
        codeTotalCost flashMemoryChannel
          (completeExtendFSCode
            (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀) hq.2)
          (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hq.2)
      else 0) atTop (𝓝 (Real.logb 2 (Fintype.card X) / SStar)) := by
  intro SStar P hP_stoch hP_supp hlt
  have hS_pos : 0 < SStar := flashMemoryChannel_type2_witness.2.1
  have hlim_mod := tendsto_completeExtendFSCode_modifiedTotalCost flashMemoryChannel
    hP_stoch hP_supp hlt X hX v₀
  have hlim_orig : Tendsto (fun q : ℕ ↦
      if hq : 1 ≤ q ∧ Fintype.card (Bool × Bool) ≤ (Fintype.card X) ^ q then
        codeTotalCost flashMemoryChannel
          (completeExtendFSCode
            (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt X q v₀) hq.2)
          (uniformSource X) (isClosedIrredStateSet_completeExtendFSCode _ hq.2)
      else 0) atTop (𝓝 (Real.logb 2 (Fintype.card X) / SStar)) := by
    have hdiv := hlim_mod.div_const SStar
    refine hdiv.congr fun q ↦ ?_
    split_ifs with hq
    · rw [codeTotalCost_modifiedCostChannel_type2ExpStar flashMemoryChannel
        flashMemoryChannel_noCostZeroCycle hlt]
      exact mul_div_cancel_left₀ _ hS_pos.ne'
    · exact zero_div SStar
  refine ⟨fun q hq hcard ↦ ⟨isClosedIrredStateSet_completeExtendFSCode _ hcard,
    completeExtendFSCode_modifiedTotalCost_ge flashMemoryChannel hP_stoch hP_supp hlt X q hq v₀
      hcard,
    completeExtendFSCode_modifiedTotalCost_le flashMemoryChannel hP_stoch hP_supp hlt X q hq v₀
      hcard⟩, hlim_mod, hlim_orig⟩

/-- **Example 2, binary uniform source witness (`X = Bool`)**: for all `q ≥ 2`, `4 ≤ 2^q` holds,
so `completeExtendFSCode` on `flashMemoryChannel` has `Finset.univ` as its closed irreducible
state component and achieves asymptotic modified total cost `1` (`= log₂ 2`) and original total
cost `1 / type2ExpStar flashMemoryChannel`. -/
theorem flashMemoryChannel_completeExtend_bool_witness (v₀ : Bool × Bool) :
    let SStar := type2ExpStar flashMemoryChannel
    let P := maxentropicKernel flashMemoryChannel SStar
    let hP_stoch := isStochasticMatrix_maxentropicKernel flashMemoryChannel SStar
    let hP_supp := fun _ _ ↦ maxentropicKernel_pos_iff_adj flashMemoryChannel (S := SStar)
    let hlt := flashMemoryChannel_type2_witness.1
    Tendsto (fun q : ℕ ↦
      if hq : 2 ≤ q then
        codeTotalCost (modifiedCostChannel flashMemoryChannel P hP_stoch hP_supp)
          (completeExtendFSCode
            (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt Bool q v₀)
            (by simp only [Fintype.card_prod, Fintype.card_bool]
                exact (by decide : 2 * 2 ≤ 2 ^ 2).trans
                  (Nat.pow_le_pow_right (n := 2) (by norm_num) hq)))
          (uniformSource Bool) (isClosedIrredStateSet_completeExtendFSCode _ _)
      else 0) atTop (𝓝 1) ∧
    Tendsto (fun q : ℕ ↦
      if hq : 2 ≤ q then
        codeTotalCost flashMemoryChannel
          (completeExtendFSCode
            (generalizedVarnCode flashMemoryChannel hP_stoch hP_supp hlt Bool q v₀)
            (by simp only [Fintype.card_prod, Fintype.card_bool]
                exact (by decide : 2 * 2 ≤ 2 ^ 2).trans
                  (Nat.pow_le_pow_right (n := 2) (by norm_num) hq)))
          (uniformSource Bool) (isClosedIrredStateSet_completeExtendFSCode _ _)
      else 0) atTop (𝓝 (1 / SStar)) := by
  intro SStar P hP_stoch hP_supp hlt
  obtain ⟨_, hmod, horig⟩ := flashMemoryChannel_generalizedVarn_witness (X := Bool)
    (by decide) v₀
  have hlog2 : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by simp
  rw [hlog2] at hmod horig
  have hcard_fn : ∀ q, 2 ≤ q → Fintype.card (Bool × Bool) ≤ (Fintype.card Bool) ^ q := fun q hq ↦ by
    simp only [Fintype.card_prod, Fintype.card_bool]
    exact (by decide : 2 * 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (n := 2) (by norm_num) hq)
  refine ⟨hmod.congr' ?_, horig.congr' ?_⟩
  · refine (eventually_ge_atTop 2).mono fun q hq ↦ ?_
    have hcard := hcard_fn q hq; have hq1 : 1 ≤ q := by omega
    simp only [hq, hq1, hcard, and_self, ↓reduceDIte]; rfl
  · refine (eventually_ge_atTop 2).mono fun q hq ↦ ?_
    have hcard := hcard_fn q hq; have hq1 : 1 ≤ q := by omega
    simp only [hq, hq1, hcard, and_self, ↓reduceDIte]

end Example3FlashWitness

end Papers.arxiv_2205_03731

end
