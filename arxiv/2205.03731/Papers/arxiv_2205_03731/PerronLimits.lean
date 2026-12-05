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

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2205_03731.PerronChannel

import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Continuity, Monotonicity, Limits, and Capacities (`arXiv:2205.03731v1`, Section II)

This module proves Collatz–Wielandt spectral comparisons, Lipschitz continuity of `log₂ λ(S)`,
strict decrease and `S → ∞` vanishing of `λ(S)` without cost-0 cycles, simplex-compactness
continuity of the Perron eigenvectors and maxentropic parameters, monotonicity of `W(S)` and
`H(S)`, the permutation-matrix criterion at `S = 0`, uniqueness of `S⋆` with `λ(S⋆) = 1`, and
the Type-I and Type-II probabilistic capacity formulas (Equations (6) and (9)).

## Main declarations

- `perronRoot_le_mul_of_le`, `lipschitz_logb_perronRootS`,
  `strictAnti_perronRootS_of_noCostZeroCycle`, `tendsto_perronRootS_atTop_zero_of_noCostZeroCycle`.
- `continuous_rightPerronVec`, `continuous_maxentropicKernel`, `continuous_maxentropicDist`,
  `continuous_maxentropicAvgCost`, `continuous_maxentropicEntropyRate`.
- `strictAntiOn_maxentropicEntropyRate_of_isCostDiverse`, `type2ExpStar`, `type2ExpStar_pos`,
  `probabilisticCapacityType1_maxentropicAvgCost`, `probabilisticCapacityType2_eq_type2ExpStar`,
  `flashMemoryChannel_type2_witness`.

## Source correspondence

- `paper.tex:358-431`: Section II.A–B, Eqs. (2), (6), (8), and (9).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03731

open Filter TauCeti
open scoped BigOperators Matrix NNReal Topology
open InformationTheory ProbabilityTheory

section CollatzAndSpectralLimits

variable {V : Type*} [Fintype V]

/-- **Collatz–Wielandt comparison**: if `0 ≤ A ≤ c • B` entrywise and `B` is irreducible, then
`perronRoot A ≤ c * perronRoot B`. -/
theorem perronRoot_le_mul_of_le {A B : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : B.IsIrreducible) {c : ℝ} (hAB : ∀ i j, A i j ≤ c * B i j) :
    A.perronRoot ≤ c * B.perronRoot := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Matrix.perronRoot_eq_zero_of_isEmpty]
  · obtain ⟨r, hr, u, hu, hBu⟩ := hB.exists_mulVec_eq_smul
    have hr_eq : B.perronRoot = r :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hB hr.le hu hBu
    have hq : Matrix.collatzQuotient A u ≤ c * B.perronRoot := by
      rw [Matrix.collatzQuotient_def, hr_eq]
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hmul : (A *ᵥ u) i ≤ c * (r * u i) := by
        calc (A *ᵥ u) i = ∑ j : V, A i j * u j := rfl
          _ ≤ ∑ j : V, (c * B i j) * u j :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hu j).le
          _ = c * ∑ j : V, B i j * u j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = c * (r * u i) := by
              change c * (B *ᵥ u) i = _; rw [hBu, Pi.smul_apply, smul_eq_mul]
      exact (div_le_iff₀ (hu i)).mpr (by linarith)
    exact (Matrix.perronRoot_le_collatzQuotient (fun i j ↦ hA i j) hu).trans hq

/-- Monotonicity of `perronRootS`: `S ↦ λ(S)` is antitone on `ℝ`. -/
theorem antitone_perronRootS (ch : CostlyChannel V) : Antitone (perronRootS ch) := by
  intro S₁ S₂ hS
  rw [perronRootS_def, perronRootS_def]
  refine Matrix.perronRoot_le_of_entrywise_le (costEnumMatrix_nonneg ch S₂) fun i j ↦ ?_
  by_cases hadj : ch.graph.Adj i j
  · rw [costEnumMatrix_apply_of_adj ch hadj, costEnumMatrix_apply_of_adj ch hadj]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg hS) (ch.cost_nonneg i j))
  · rw [costEnumMatrix_apply_of_not_adj ch hadj, costEnumMatrix_apply_of_not_adj ch hadj]

/-- Maximum edge cost of a finite-state channel (`0` if `V` is empty). -/
@[expose] def maxCost (ch : CostlyChannel V) : ℝ :=
  by classical exact
    (if h : (Finset.univ : Finset (V × V)).Nonempty then
      Finset.univ.sup' h (fun e ↦ ch.cost e.1 e.2)
    else 0)

lemma maxCost_def (ch : CostlyChannel V) :
    maxCost ch = by classical exact
      (if h : (Finset.univ : Finset (V × V)).Nonempty then
        Finset.univ.sup' h (fun e ↦ ch.cost e.1 e.2)
      else 0) := rfl

lemma maxCost_nonneg (ch : CostlyChannel V) : 0 ≤ maxCost ch := by
  classical rw [maxCost_def]; split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact (ch.cost_nonneg e.1 e.2).trans (Finset.le_sup' (fun x : V × V ↦ ch.cost x.1 x.2) he)
  · rfl

lemma cost_le_maxCost (ch : CostlyChannel V) (i j : V) : ch.cost i j ≤ maxCost ch := by
  classical rw [maxCost_def]; split_ifs with h
  · exact Finset.le_sup' (fun x : V × V ↦ ch.cost x.1 x.2) (Finset.mem_univ (i, j))
  · exact False.elim (h ⟨(i, j), Finset.mem_univ _⟩)

private lemma logb_perronRootS_sub_le [Nonempty V] (ch : CostlyChannel V) (S₁ S₂ : ℝ) :
    Real.logb 2 (perronRootS ch S₁) - Real.logb 2 (perronRootS ch S₂) ≤
      maxCost ch * |S₁ - S₂| := by
  have hle : ∀ i j : V, costEnumMatrix ch S₁ i j ≤
      (2 : ℝ) ^ (maxCost ch * |S₁ - S₂|) * costEnumMatrix ch S₂ i j := fun i j ↦ by
    by_cases hadj : ch.graph.Adj i j
    · rw [costEnumMatrix_apply_of_adj ch hadj, costEnumMatrix_apply_of_adj ch hadj,
        ← Real.rpow_add zero_lt_two]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : (S₂ - S₁) * ch.cost i j ≤ |S₁ - S₂| * ch.cost i j :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_sub_comm S₂ S₁))
          (ch.cost_nonneg i j)
      have h2 : |S₁ - S₂| * ch.cost i j ≤ |S₁ - S₂| * maxCost ch :=
        mul_le_mul_of_nonneg_left (cost_le_maxCost ch i j) (abs_nonneg _)
      linarith
    · rw [costEnumMatrix_apply_of_not_adj ch hadj, costEnumMatrix_apply_of_not_adj ch hadj,
        mul_zero]
  have hroot : perronRootS ch S₁ ≤ (2 : ℝ) ^ (maxCost ch * |S₁ - S₂|) * perronRootS ch S₂ := by
    rw [perronRootS_def, perronRootS_def]
    exact perronRoot_le_mul_of_le (costEnumMatrix_nonneg ch S₁)
      (costEnumMatrix_isIrreducible ch S₂) hle
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (perronRootS_pos ch S₁) hroot
  rw [Real.logb_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' (perronRootS_pos ch S₂).ne',
    Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  linarith

theorem abs_logb_perronRootS_sub_le [Nonempty V] (ch : CostlyChannel V) (S₁ S₂ : ℝ) :
    |Real.logb 2 (perronRootS ch S₁) - Real.logb 2 (perronRootS ch S₂)| ≤
      maxCost ch * |S₁ - S₂| := by
  refine abs_sub_le_iff.mpr ⟨logb_perronRootS_sub_le ch S₁ S₂, ?_⟩
  simpa [abs_sub_comm] using logb_perronRootS_sub_le ch S₂ S₁

theorem lipschitzWith_logb_perronRootS [Nonempty V] (ch : CostlyChannel V) :
    LipschitzWith (Real.toNNReal (maxCost ch)) (fun S ↦ Real.logb 2 (perronRootS ch S)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro S₁ S₂
  rw [Real.coe_toNNReal _ (maxCost_nonneg ch), Real.dist_eq, Real.dist_eq]
  exact abs_logb_perronRootS_sub_le ch S₁ S₂

theorem continuous_logb_perronRootS (ch : CostlyChannel V) :
    Continuous (fun S ↦ Real.logb 2 (perronRootS ch S)) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hc : ∀ S : ℝ, Real.logb 2 (perronRootS ch S) = 0 := fun S ↦ by
      rw [perronRootS_def, Matrix.perronRoot_eq_zero_of_isEmpty, Real.logb_zero]
    simp_rw [hc]; exact continuous_const
  · exact (lipschitzWith_logb_perronRootS ch).continuous

theorem continuous_perronRootS (ch : CostlyChannel V) : Continuous (perronRootS ch) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hc : ∀ S : ℝ, perronRootS ch S = 0 := fun S ↦ by
      rw [perronRootS_def, Matrix.perronRoot_eq_zero_of_isEmpty]
    rw [show perronRootS ch = fun _ ↦ 0 from funext hc]
    exact continuous_const
  · have heq : perronRootS ch = fun S ↦ (2 : ℝ) ^ Real.logb 2 (perronRootS ch S) :=
      funext fun S ↦ (Real.rpow_logb zero_lt_two (by norm_num) (perronRootS_pos ch S)).symm
    rw [heq]
    exact Continuous.rpow continuous_const (continuous_logb_perronRootS ch)
      (fun _ ↦ Or.inl (by norm_num))

/-- Under `NoCostZeroCycle ch`, `perronRootS ch` is strictly antitone on `ℝ`. -/
theorem strictAnti_perronRootS_of_noCostZeroCycle [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) : StrictAnti (perronRootS ch) := by
  intro S₁ S₂ hS
  rw [perronRootS_def, perronRootS_def]
  refine Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible (costEnumMatrix_nonneg ch S₂)
    (fun i j ↦ ?_) ?_ (costEnumMatrix_isIrreducible ch S₁)
  · by_cases hadj : ch.graph.Adj i j
    · rw [costEnumMatrix_apply_of_adj ch hadj, costEnumMatrix_apply_of_adj ch hadj]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (neg_le_neg hS.le) (ch.cost_nonneg i j))
    · rw [costEnumMatrix_apply_of_not_adj ch hadj, costEnumMatrix_apply_of_not_adj ch hadj]
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨c₀, hc₀_len⟩ := exists_pos_arrowWalk ch v₀ v₀
    rw [noCostZeroCycle_def, hasCostZeroCycle_def] at hno
    have hc₀_pos : 0 < walkCost ch c₀ :=
      lt_of_le_of_ne (walkCost_nonneg ch c₀) fun h0 ↦ hno ⟨v₀, c₀, hc₀_len, h0.symm⟩
    obtain ⟨a, _, ha_pos⟩ := (walkCost_pos_iff ch c₀).mp hc₀_pos
    have hadj : ch.graph.Adj a.1 a.2.1 := a.2.2.down
    intro heq
    have hent := congrFun (congrFun heq a.1) a.2.1
    rw [costEnumMatrix_apply_of_adj ch hadj, costEnumMatrix_apply_of_adj ch hadj] at hent
    have hexp : -S₂ * ch.cost a.1 a.2.1 < -S₁ * ch.cost a.1 a.2.1 := by nlinarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
    linarith

/-- Under `NoCostZeroCycle ch`, `perronRootS ch S → 0` as `S → ∞`. -/
theorem tendsto_perronRootS_atTop_zero_of_noCostZeroCycle [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) : Tendsto (perronRootS ch) atTop (𝓝 0) := by
  classical
  obtain ⟨cmin, hcmin_pos, hcmin⟩ := exists_walkCost_ge_div_card_of_noCostZeroCycle ch hno
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  let M₀ : ℝ := 1 + ∑ i : V, ∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i j
  have hrow_lt : ∀ i : V, ∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i j < M₀ := fun i ↦ by
    have hle : ∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i j ≤
        ∑ i' : V, ∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i' j :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
        Matrix.pow_apply_nonneg ch.irreducible.nonneg n i' j) (Finset.mem_univ i)
    linarith
  have hpow_bd : ∀ {S : ℝ}, 0 ≤ S →
      perronRootS ch S ^ n < M₀ * (2 : ℝ) ^ (-S * cmin) := fun {S} hS ↦ by
    rw [perronRootS_def]
    refine Matrix.perronRoot_lt_of_pow_rowSum_lt (costEnumMatrix_nonneg ch S) hn_pos fun i ↦ ?_
    have hpow_le : ∀ j : V, (costEnumMatrix ch S ^ n) i j ≤
        ((ch.graph.adjMatrix ℝ) ^ n) i j * (2 : ℝ) ^ (-S * cmin) := fun j ↦ by
      have h := pow_costEnumMatrix_entry_le_of_nonneg ch hS hcmin n i j
      rwa [Nat.div_self hn_pos, Nat.cast_one, mul_one] at h
    calc ∑ j : V, (costEnumMatrix ch S ^ n) i j
        ≤ ∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i j * (2 : ℝ) ^ (-S * cmin) :=
          Finset.sum_le_sum fun j _ ↦ hpow_le j
      _ = (∑ j : V, ((ch.graph.adjMatrix ℝ) ^ n) i j) * (2 : ℝ) ^ (-S * cmin) :=
          (Finset.sum_mul _ _ _).symm
      _ < M₀ * (2 : ℝ) ^ (-S * cmin) :=
          mul_lt_mul_of_pos_right (hrow_lt i) (Real.rpow_pos_of_pos zero_lt_two _)
  have hlim_exp : Tendsto (fun S : ℝ ↦ M₀ * (2 : ℝ) ^ (-S * cmin)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun S : ℝ ↦ (-S * cmin) * Real.log 2) atTop atBot :=
      (Tendsto.atBot_mul_const hcmin_pos tendsto_neg_atTop_atBot).atBot_mul_const
        (Real.log_pos (by norm_num))
    have hrpow : Tendsto (fun S : ℝ ↦ (2 : ℝ) ^ (-S * cmin)) atTop (𝓝 0) := by
      simp_rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hrpow.const_mul M₀
  have hpow_tend : Tendsto (fun S : ℝ ↦ perronRootS ch S ^ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Eventually.of_forall fun S ↦ pow_nonneg (perronRootS_nonneg ch S) n)
      ((eventually_ge_atTop 0).mono fun S hS ↦ (hpow_bd hS).le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hpow_tend (ε ^ n) (pow_pos hε n)
  refine ⟨S₀, fun S hS ↦ ?_⟩
  have hpow_lt : perronRootS ch S ^ n < ε ^ n := by
    have h := hS₀ S hS
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (perronRootS_nonneg ch S) n)] at h
  have hlt : perronRootS ch S < ε := by
    by_contra! hge; exact not_lt.mpr (pow_le_pow_left₀ hε.le hge n) hpow_lt
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (perronRootS_nonneg ch S)]

end CollatzAndSpectralLimits

section SimplexCompactnessAndContinuity

variable {V : Type*} [Fintype V]

private lemma isCompact_isProbDist : IsCompact {p : V → ℝ | IsProbDist p} := by
  have hset : {p : V → ℝ | IsProbDist p} =
      Set.range (fun t : Convexity.StdSimplex ℝ V ↦ (t.weights : V → ℝ)) :=
    Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex
  rw [hset]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous

private lemma continuous_eigenvector_of_simplex {A : ℝ → Matrix V V ℝ}
    (hA_cont : ∀ i j : V, Continuous (fun S ↦ A S i j)) {r : ℝ → ℝ} (hr_cont : Continuous r)
    {u : ℝ → V → ℝ} (hu_prob : ∀ S, IsProbDist (u S)) (hAu : ∀ S, A S *ᵥ u S = r S • u S)
    (huniq : ∀ S (w : V → ℝ), IsProbDist w → A S *ᵥ w = r S • w → w = u S) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro S₀
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨w, hw_mem, ψ, hψ_mono, hw_lim⟩ :=
    isCompact_isProbDist.tendsto_subseq (fun k ↦ hu_prob (ns k))
  have hsub_s : Tendsto (fun k ↦ ns (ψ k)) atTop (𝓝 S₀) := hns.comp hψ_mono.tendsto_atTop
  have hAw : A S₀ *ᵥ w = r S₀ • w := by
    ext i
    have hL : Tendsto (fun k ↦ (A (ns (ψ k)) *ᵥ u (ns (ψ k))) i) atTop (𝓝 ((A S₀ *ᵥ w) i)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun j _ ↦
        ((hA_cont i j).continuousAt.tendsto.comp hsub_s).mul ((tendsto_pi_nhds.mp hw_lim) j)
    have hR : Tendsto (fun k ↦ (r (ns (ψ k)) • u (ns (ψ k))) i) atTop (𝓝 ((r S₀ • w) i)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (hr_cont.continuousAt.tendsto.comp hsub_s).mul ((tendsto_pi_nhds.mp hw_lim) i)
    rw [show (fun k ↦ (A (ns (ψ k)) *ᵥ u (ns (ψ k))) i) =
        fun k ↦ (r (ns (ψ k)) • u (ns (ψ k))) i from funext fun k ↦ congrFun (hAu (ns (ψ k))) i]
      at hL
    exact tendsto_nhds_unique hL hR
  exact ⟨ψ, (huniq S₀ w hw_mem hAw) ▸ hw_lim⟩

private lemma continuous_costEnumMatrix (ch : CostlyChannel V) (i j : V) :
    Continuous (fun S : ℝ ↦ costEnumMatrix ch S i j) := by
  classical
  have heq : (fun S : ℝ ↦ costEnumMatrix ch S i j) =
      fun S ↦ if ch.graph.Adj i j then (2 : ℝ) ^ (-S * ch.cost i j) else 0 :=
    funext fun S ↦ costEnumMatrix_apply ch S i j
  rw [heq]
  split_ifs
  · exact Continuous.rpow continuous_const (continuous_neg.mul continuous_const)
      (fun _ ↦ Or.inl (by norm_num))
  · exact continuous_const

theorem continuous_rightPerronVec [Nonempty V] (ch : CostlyChannel V) :
    Continuous (rightPerronVec ch) :=
  continuous_eigenvector_of_simplex (continuous_costEnumMatrix ch) (continuous_perronRootS ch)
    (fun S ↦ ⟨fun i ↦ (rightPerronVec_pos ch S i).le, sum_rightPerronVec ch S⟩)
    (mulVec_rightPerronVec ch) fun S _ hw hDw ↦ eq_rightPerronVec_of_mulVec_eq ch S hw hDw

private def leftPerronProbVec [Nonempty V] (ch : CostlyChannel V) (S : ℝ) : V → ℝ :=
  (∑ i : V, leftPerronVec ch S i)⁻¹ • leftPerronVec ch S

private lemma leftPerronProbVec_isProbDist [Nonempty V] (ch : CostlyChannel V) (S : ℝ) :
    IsProbDist (leftPerronProbVec ch S) := by
  have hc : 0 < ∑ i : V, leftPerronVec ch S i :=
    Finset.sum_pos (fun i _ ↦ leftPerronVec_pos ch S i) Finset.univ_nonempty
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hc.le) (leftPerronVec_pos ch S i).le, ?_⟩
  simp only [leftPerronProbVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hc.ne'

private lemma continuous_leftPerronProbVec [Nonempty V] (ch : CostlyChannel V) :
    Continuous (leftPerronProbVec ch) := by
  have hT_cont : ∀ i j : V, Continuous (fun S ↦ (costEnumMatrix ch S)ᵀ i j) := fun i j ↦ by
    simpa only [Matrix.transpose_apply] using continuous_costEnumMatrix ch j i
  refine continuous_eigenvector_of_simplex hT_cont (continuous_perronRootS ch)
    (leftPerronProbVec_isProbDist ch) (fun S ↦ ?_) (fun S w hw hTw ↦ ?_)
  · rw [leftPerronProbVec, Matrix.mulVec_smul, Matrix.mulVec_transpose,
      vecMul_leftPerronVec ch S, smul_comm]
  · have hw_ne : w ≠ 0 := fun h0 ↦ by have hsum := hw.sum_eq_one; simp [h0] at hsum
    have hT_irr := (costEnumMatrix_isIrreducible ch S).transpose
    have hTv : (costEnumMatrix ch S)ᵀ *ᵥ leftPerronVec ch S =
        perronRootS ch S • leftPerronVec ch S := by
      rw [Matrix.mulVec_transpose]; exact vecMul_leftPerronVec ch S
    obtain ⟨c, _, hwc⟩ := hT_irr.exists_pos_eq_smul_of_mulVec_eq_smul
      (leftPerronVec_pos ch S) hTv hw.nonneg hw_ne hTw
    have hc_eq : c = (∑ i : V, leftPerronVec ch S i)⁻¹ := by
      have hsum := congrArg (∑ i : V, · i) hwc
      simp only [hw.sum_eq_one, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
      exact eq_inv_of_mul_eq_one_left hsum.symm
    rw [hwc, hc_eq, leftPerronProbVec]

theorem continuous_leftPerronVec [Nonempty V] (ch : CostlyChannel V) :
    Continuous (leftPerronVec ch) := by
  have hsum_pos : ∀ S, 0 < ∑ j : V, leftPerronVec ch S j := fun S ↦
    Finset.sum_pos (fun j _ ↦ leftPerronVec_pos ch S j) Finset.univ_nonempty
  have hdot : ∀ S, leftPerronProbVec ch S ⬝ᵥ rightPerronVec ch S =
      (∑ j : V, leftPerronVec ch S j)⁻¹ := fun S ↦ by
    rw [leftPerronProbVec, smul_dotProduct, dotProduct_leftPerronVec_rightPerronVec ch S,
      smul_eq_mul, mul_one]
  have heq : leftPerronVec ch = fun S ↦
      (leftPerronProbVec ch S ⬝ᵥ rightPerronVec ch S)⁻¹ • leftPerronProbVec ch S := by
    ext S i
    rw [hdot, inv_inv, leftPerronProbVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (hsum_pos S).ne', one_mul]
  rw [heq]
  have hdot_cont : Continuous (fun S ↦ leftPerronProbVec ch S ⬝ᵥ rightPerronVec ch S) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp (continuous_leftPerronProbVec ch)).mul
        ((continuous_apply i).comp (continuous_rightPerronVec ch))
  exact (hdot_cont.inv₀ fun S ↦ (hdot S) ▸ inv_ne_zero (hsum_pos S).ne').smul
    (continuous_leftPerronProbVec ch)

theorem continuous_maxentropicDist [Nonempty V] (ch : CostlyChannel V) :
    Continuous (maxentropicDist ch) :=
  continuous_pi fun i ↦
    ((continuous_apply i).comp (continuous_leftPerronVec ch)).mul
      ((continuous_apply i).comp (continuous_rightPerronVec ch))

theorem continuous_maxentropicKernel [Nonempty V] (ch : CostlyChannel V) :
    Continuous (maxentropicKernel ch) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_costEnumMatrix ch i j).mul
        ((continuous_apply j).comp (continuous_rightPerronVec ch))).div
      ((continuous_perronRootS ch).mul ((continuous_apply i).comp (continuous_rightPerronVec ch)))
      fun S ↦ (mul_pos (perronRootS_pos ch S) (rightPerronVec_pos ch S i)).ne'

theorem continuous_maxentropicEdgeDist [Nonempty V] (ch : CostlyChannel V) :
    Continuous (maxentropicEdgeDist ch) :=
  continuous_pi fun e ↦
    ((continuous_apply e.1).comp (continuous_maxentropicDist ch)).mul
      ((continuous_apply e.2).comp ((continuous_apply e.1).comp (continuous_maxentropicKernel ch)))

theorem continuous_maxentropicAvgCost [Nonempty V] (ch : CostlyChannel V) :
    Continuous (maxentropicAvgCost ch) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply (i, j)).comp (continuous_maxentropicEdgeDist ch)).mul continuous_const

theorem continuous_maxentropicEntropyRate [Nonempty V] (ch : CostlyChannel V) :
    Continuous (maxentropicEntropyRate ch) := by
  rw [show maxentropicEntropyRate ch =
      fun S ↦ Real.logb 2 (perronRootS ch S) + S * maxentropicAvgCost ch S from
    funext (maxentropicEntropyRate_eq ch)]
  exact (continuous_logb_perronRootS ch).add (continuous_id.mul (continuous_maxentropicAvgCost ch))

end SimplexCompactnessAndContinuity

section MonotonicityAndType2ExpStar

variable {V : Type*} [Fintype V]

theorem symmetrizedKL_maxentropic_eq [Nonempty V] (ch : CostlyChannel V) (S₁ S₂ : ℝ) :
    edgeFlowCondKL (maxentropicEdgeDist ch S₂) (maxentropicKernel ch S₁) +
        edgeFlowCondKL (maxentropicEdgeDist ch S₁) (maxentropicKernel ch S₂) =
      (S₂ - S₁) * (maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂) := by
  have h12 := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂) S₁
  have h21 := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₁) S₂
  rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch S₂,
    ← maxentropicAvgCost_eq_edgeFlowAvgCost ch S₂, maxentropicEntropyRate_eq ch S₂] at h12
  rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch S₁,
    ← maxentropicAvgCost_eq_edgeFlowAvgCost ch S₁, maxentropicEntropyRate_eq ch S₁] at h21
  linarith

theorem antitone_maxentropicAvgCost [Nonempty V] (ch : CostlyChannel V) :
    Antitone (maxentropicAvgCost ch) := by
  intro S₁ S₂ hS
  rcases eq_or_lt_of_le hS with rfl | hlt
  · exact le_rfl
  · have hkl1 := edgeFlowCondKL_maxentropicKernel_nonneg ch
      (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂) S₁
    have hkl2 := edgeFlowCondKL_maxentropicKernel_nonneg ch
      (isStationaryEdgeFlow_maxentropicEdgeDist ch S₁) S₂
    have hid := symmetrizedKL_maxentropic_eq ch S₁ S₂
    have hdiff : 0 ≤ maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂ :=
      nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlt)
    linarith

theorem strictAnti_maxentropicAvgCost_of_isCostDiverse [Nonempty V] (ch : CostlyChannel V)
    (hdiv : IsCostDiverse ch) : StrictAnti (maxentropicAvgCost ch) := by
  intro S₁ S₂ hlt
  have hkl1 := edgeFlowCondKL_maxentropicEdgeDist_pos_of_isCostDiverse ch hdiv hlt.ne
  have hkl2 := edgeFlowCondKL_maxentropicKernel_nonneg ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₁) S₂
  have hid := symmetrizedKL_maxentropic_eq ch S₁ S₂
  have hdiff : 0 < maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂ :=
    pos_of_mul_pos_right (by linarith) (sub_pos.mpr hlt).le
  linarith

theorem maxentropicEntropyRate_sub_eq [Nonempty V] (ch : CostlyChannel V) (S₁ S₂ : ℝ) :
    maxentropicEntropyRate ch S₁ - maxentropicEntropyRate ch S₂ =
      S₁ * (maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂) +
        edgeFlowCondKL (maxentropicEdgeDist ch S₂) (maxentropicKernel ch S₁) := by
  have h12 := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂) S₁
  rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch S₂,
    ← maxentropicAvgCost_eq_edgeFlowAvgCost ch S₂] at h12
  rw [maxentropicEntropyRate_eq ch S₁]
  linarith

theorem antitoneOn_maxentropicEntropyRate [Nonempty V] (ch : CostlyChannel V) :
    AntitoneOn (maxentropicEntropyRate ch) (Set.Ici 0) := by
  intro S₁ hS₁ S₂ _ hle
  have hW : maxentropicAvgCost ch S₂ ≤ maxentropicAvgCost ch S₁ :=
    antitone_maxentropicAvgCost ch hle
  have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch
    (isStationaryEdgeFlow_maxentropicEdgeDist ch S₂) S₁
  have hid := maxentropicEntropyRate_sub_eq ch S₁ S₂
  have hprod : 0 ≤ S₁ * (maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂) :=
    mul_nonneg hS₁ (sub_nonneg.mpr hW)
  linarith

theorem strictAntiOn_maxentropicEntropyRate_of_isCostDiverse [Nonempty V] (ch : CostlyChannel V)
    (hdiv : IsCostDiverse ch) : StrictAntiOn (maxentropicEntropyRate ch) (Set.Ici 0) := by
  intro S₁ hS₁ S₂ _ hlt
  have hW : maxentropicAvgCost ch S₂ ≤ maxentropicAvgCost ch S₁ :=
    antitone_maxentropicAvgCost ch hlt.le
  have hkl := edgeFlowCondKL_maxentropicEdgeDist_pos_of_isCostDiverse ch hdiv hlt.ne
  have hid := maxentropicEntropyRate_sub_eq ch S₁ S₂
  have hprod : 0 ≤ S₁ * (maxentropicAvgCost ch S₁ - maxentropicAvgCost ch S₂) :=
    mul_nonneg hS₁ (sub_nonneg.mpr hW)
  linarith

theorem one_le_perronRootS_zero [Nonempty V] (ch : CostlyChannel V) :
    1 ≤ perronRootS ch 0 := by
  classical
  rw [perronRootS_def]
  refine Matrix.le_perronRoot_of_le_rowSum (costEnumMatrix_nonneg ch 0) zero_le_one fun i ↦ ?_
  obtain ⟨m, hm1, hm⟩ := (costEnumMatrix_isIrreducible ch 0).hasAccess i i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm1)
  rw [pow_succ', Matrix.mul_apply] at hm
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦ mul_nonneg
    (costEnumMatrix_nonneg ch 0 i l)
    (Matrix.pow_apply_nonneg (costEnumMatrix_nonneg ch 0) k l i)).mp hm
  have hij_pos : 0 < costEnumMatrix ch 0 i j := by
    by_contra! hle
    have h0 : costEnumMatrix ch 0 i j = 0 := le_antisymm hle (costEnumMatrix_nonneg ch 0 i j)
    rw [h0, zero_mul] at hj; exact lt_irrefl 0 hj
  have hadj : ch.graph.Adj i j := by
    by_contra hn; rw [costEnumMatrix_apply_of_not_adj ch hn] at hij_pos; exact lt_irrefl 0 hij_pos
  calc (1 : ℝ) = costEnumMatrix ch 0 i j := by
        rw [costEnumMatrix_apply_of_adj ch hadj, neg_zero, zero_mul, Real.rpow_zero]
    _ ≤ ∑ l : V, costEnumMatrix ch 0 i l :=
        Finset.single_le_sum (fun l _ ↦ costEnumMatrix_nonneg ch 0 i l) (Finset.mem_univ j)

theorem perronRootS_zero_eq_one_iff_isPermutationMatrix [Nonempty V] [DecidableEq V]
    (ch : CostlyChannel V) :
    perronRootS ch 0 = 1 ↔ (costEnumMatrix ch 0).IsPermutationMatrix := by
  constructor
  · intro h1
    have h01 : ∀ i j, costEnumMatrix ch 0 i j = 0 ∨ 1 ≤ costEnumMatrix ch 0 i j := fun i j ↦ by
      by_cases hadj : ch.graph.Adj i j
      · right; rw [costEnumMatrix_apply_of_adj ch hadj, neg_zero, zero_mul, Real.rpow_zero]
      · left; exact costEnumMatrix_apply_of_not_adj ch hadj
    have hmul : costEnumMatrix ch 0 *ᵥ rightPerronVec ch 0 = rightPerronVec ch 0 := by
      rw [mulVec_rightPerronVec ch 0, h1, one_smul]
    exact Matrix.isPermutationMatrix_of_isIrreducible_of_pos_eigenvector
      (costEnumMatrix_isIrreducible ch 0) h01 (rightPerronVec_pos ch 0) hmul
  · intro hperm
    obtain ⟨hrow, _⟩ := (Matrix.isPermutationMatrix_iff_unique_one (costEnumMatrix ch 0)).mp hperm
    have hmul : costEnumMatrix ch 0 *ᵥ (fun _ : V ↦ (1 : ℝ)) =
        (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
      ext i
      obtain ⟨j, hj1, hj0⟩ := hrow i
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · exact hj1
      · intro k _ hk; exact hj0 k hk
      · intro hn; exact False.elim (hn (Finset.mem_univ j))
    rw [perronRootS_def]
    exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible ch 0)
      zero_le_one (fun _ ↦ zero_lt_one) hmul

theorem one_lt_perronRootS_zero_iff_not_isPermutationMatrix [Nonempty V] [DecidableEq V]
    (ch : CostlyChannel V) :
    1 < perronRootS ch 0 ↔ ¬ (costEnumMatrix ch 0).IsPermutationMatrix := by
  rw [← perronRootS_zero_eq_one_iff_isPermutationMatrix,
    lt_iff_le_and_ne, and_iff_right (one_le_perronRootS_zero ch), ne_comm]

theorem existsUnique_perronRootS_eq_one [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) :
    ∃! S : ℝ, perronRootS ch S = 1 := by
  have htend := tendsto_perronRootS_atTop_zero_of_noCostZeroCycle ch hno
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let S₁ : ℝ := max S₀ 1
  have hS₁_lt : perronRootS ch S₁ < 1 := by
    have h := hS₀ S₁ (le_max_left S₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (perronRootS_nonneg ch S₁)] at h; linarith
  have hivt := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ S₁)
    (continuous_perronRootS ch).continuousOn
  obtain ⟨S, _, hS_eq⟩ := hivt ⟨hS₁_lt.le, hlt.le⟩
  refine ⟨S, hS_eq, fun S' hS' ↦ ?_⟩
  exact (strictAnti_perronRootS_of_noCostZeroCycle ch hno).injective (hS'.trans hS_eq.symm)

/-- The unique exponent `S⋆ > 0` satisfying `λ(S⋆) = 1` when no cost-0 cycle exists and
`1 < λ(0)` (`0` otherwise). -/
@[expose] def type2ExpStar (ch : CostlyChannel V) : ℝ :=
  by classical exact if h : ∃ S : ℝ, perronRootS ch S = 1 then h.choose else 0

lemma type2ExpStar_def (ch : CostlyChannel V) :
    type2ExpStar ch =
      by classical exact if h : ∃ S : ℝ, perronRootS ch S = 1 then h.choose else 0 := rfl

theorem perronRootS_type2ExpStar_eq_one [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) :
    perronRootS ch (type2ExpStar ch) = 1 := by
  classical
  obtain ⟨S, hS, _⟩ := existsUnique_perronRootS_eq_one ch hno hlt
  rw [type2ExpStar_def]
  split_ifs with h
  · exact h.choose_spec
  · exact False.elim (h ⟨S, hS⟩)

theorem eq_type2ExpStar_of_perronRootS_eq_one [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) {S : ℝ} (hS : perronRootS ch S = 1) :
    S = type2ExpStar ch := by
  classical
  rw [type2ExpStar_def]
  split_ifs with h
  · exact (strictAnti_perronRootS_of_noCostZeroCycle ch hno).injective (hS.trans h.choose_spec.symm)
  · exact False.elim (h ⟨S, hS⟩)

theorem type2ExpStar_pos [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) : 0 < type2ExpStar ch := by
  by_contra! hle
  have hge := antitone_perronRootS ch hle
  rw [perronRootS_type2ExpStar_eq_one ch hno hlt] at hge
  linarith

private def seqArrowWalk (ch : CostlyChannel V) (x : ℕ → V)
    (hx : ∀ k, ch.graph.Adj (x k) (x (k + 1))) (a : ℕ) :
    ∀ d : ℕ, ArrowWalk ch.graph.AdjHom (x a) (x (a + d))
  | 0 => ArrowWalk.nil (x a)
  | d + 1 => (seqArrowWalk ch x hx a d).cons (PLift.up (hx (a + d)))

private def arrowWalkCastEnd (ch : CostlyChannel V) {s t₁ t₂ : V} (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s t₁) : ArrowWalk ch.graph.AdjHom s t₂ := ht ▸ p

private lemma length_seqArrowWalk (ch : CostlyChannel V) (x : ℕ → V)
    (hx : ∀ k, ch.graph.Adj (x k) (x (k + 1))) (a d : ℕ) :
    (seqArrowWalk ch x hx a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => change (seqArrowWalk ch x hx a d).length + 1 = d + 1; rw [ih]

private lemma length_arrowWalkCastEnd (ch : CostlyChannel V) {s t₁ t₂ : V} (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s t₁) : (arrowWalkCastEnd ch ht p).length = p.length := by
  subst ht; rfl

private lemma walkCost_seqArrowWalk_eq_zero (ch : CostlyChannel V) (x : ℕ → V)
    (hx : ∀ k, ch.graph.Adj (x k) (x (k + 1))) (h0 : ∀ k, ch.cost (x k) (x (k + 1)) = 0)
    (a d : ℕ) : walkCost ch (seqArrowWalk ch x hx a d) = 0 := by
  induction d with
  | zero => simp [seqArrowWalk]
  | succ d ih => rw [seqArrowWalk, walkCost_cons, ih, ← add_assoc, h0 (a + d), add_zero]

private lemma walkCost_arrowWalkCastEnd (ch : CostlyChannel V) {s t₁ t₂ : V} (ht : t₁ = t₂)
    (p : ArrowWalk ch.graph.AdjHom s t₁) :
    walkCost ch (arrowWalkCastEnd ch ht p) = walkCost ch p := by
  subst ht; rfl

private def flowPairSeq {P_e : V × V → ℝ}
    (hstep : ∀ v : V, (∃ u : V, 0 < P_e (u, v)) → ∃ w : V, 0 < P_e (v, w))
    (i₀ j₀ : V) (hij₀ : 0 < P_e (i₀, j₀)) : ℕ → Σ' uv : V × V, 0 < P_e uv
  | 0 => ⟨(i₀, j₀), hij₀⟩
  | k + 1 =>
    let prev := flowPairSeq hstep i₀ j₀ hij₀ k
    let next := hstep prev.1.2 ⟨prev.1.1, prev.2⟩
    ⟨(prev.1.2, next.choose), next.choose_spec⟩

/-- On a channel with no cost-0 cycle, every stationary edge flow has strictly positive average
cost. -/
theorem edgeFlowAvgCost_pos_of_noCostZeroCycle (ch : CostlyChannel V) (hno : NoCostZeroCycle ch)
    {P_e : V × V → ℝ} (hP : IsStationaryEdgeFlow ch P_e) : 0 < edgeFlowAvgCost ch P_e := by
  by_contra! hle
  have hzero : edgeFlowAvgCost ch P_e = 0 := le_antisymm hle hP.avgCost_nonneg
  have hterm0 : ∀ i j : V, P_e (i, j) * ch.cost i j = 0 := by
    rw [edgeFlowAvgCost_def] at hzero
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hP.isProbDist.nonneg (i, j)) (ch.cost_nonneg i j)).mp hzero
    intro i j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hP.isProbDist.nonneg (i, k)) (ch.cost_nonneg i k)).mp
      (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hstep : ∀ v : V, (∃ u : V, 0 < P_e (u, v)) → ∃ w : V, 0 < P_e (v, w) := by
    rintro v ⟨u, huv⟩
    have hsum_pos : 0 < ∑ j : V, P_e (v, j) := by
      rw [← edgeFlowVertexMarginal_apply P_e v, ← hP.flow_conservation v]
      exact huv.trans_le (Finset.single_le_sum (fun j _ ↦ hP.isProbDist.nonneg (j, v))
        (Finset.mem_univ u))
    obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
      hP.isProbDist.nonneg (v, j)).mp hsum_pos
    exact ⟨w, hw⟩
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hP.isProbDist.exists_pos
  let x : ℕ → V := fun k ↦ (flowPairSeq hstep i₀ j₀ hij₀ k).1.1
  have hx_pos : ∀ k : ℕ, 0 < P_e (x k, x (k + 1)) := fun k ↦
    (flowPairSeq hstep i₀ j₀ hij₀ k).2
  have hx_adj : ∀ k : ℕ, ch.graph.Adj (x k) (x (k + 1)) := fun k ↦ by
    by_contra hn; have h0 := hP.eq_zero_of_not_adj hn; linarith [hx_pos k]
  have hx_cost0 : ∀ k : ℕ, ch.cost (x k) (x (k + 1)) = 0 := fun k ↦
    (mul_eq_zero.mp (hterm0 (x k) (x (k + 1)))).resolve_left (hx_pos k).ne'
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite x
  have hcyc : ∃ a b : ℕ, a < b ∧ x a = x b :=
    hab.lt_or_gt.elim (fun hlt ↦ ⟨a, b, hlt, heq⟩) (fun hgt ↦ ⟨b, a, hgt, heq.symm⟩)
  obtain ⟨a, b, hlt, heq⟩ := hcyc
  let d : ℕ := b - a - 1
  have hb : a + (d + 1) = b := by omega
  let c := arrowWalkCastEnd ch (by rw [hb, heq.symm]) (seqArrowWalk ch x hx_adj a (d + 1))
  have hc_len : 1 ≤ c.length := by
    dsimp only [c]; rw [length_arrowWalkCastEnd, length_seqArrowWalk]; omega
  have hc_cost : walkCost ch c = 0 := by
    dsimp only [c]
    rw [walkCost_arrowWalkCastEnd, walkCost_seqArrowWalk_eq_zero ch x hx_adj hx_cost0]
  rw [noCostZeroCycle_def, hasCostZeroCycle_def] at hno
  exact hno ⟨x a, c, hc_len, hc_cost⟩

theorem maxentropicAvgCost_pos_of_noCostZeroCycle [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (S : ℝ) : 0 < maxentropicAvgCost ch S :=
  edgeFlowAvgCost_pos_of_noCostZeroCycle ch hno (isStationaryEdgeFlow_maxentropicEdgeDist ch S)

theorem maxentropicEntropyRate_type2ExpStar_pos [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) :
    0 < maxentropicEntropyRate ch (type2ExpStar ch) := by
  rw [maxentropicEntropyRate_eq ch, perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one,
    zero_add]
  exact mul_pos (type2ExpStar_pos ch hno hlt)
    (maxentropicAvgCost_pos_of_noCostZeroCycle ch hno (type2ExpStar ch))

end MonotonicityAndType2ExpStar

section ProbabilisticCapacitiesAndWitness

variable {V : Type*} [Fintype V]

/-- Type-I probabilistic capacity `C_{I,prob}(W)` (`paper.tex:375`). -/
@[expose] def probabilisticCapacityType1 (ch : CostlyChannel V) (W : ℝ) : ℝ :=
  sSup {edgeFlowEntropyRate P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : edgeFlowAvgCost ch P_e ≤ W)}

lemma probabilisticCapacityType1_def (ch : CostlyChannel V) (W : ℝ) :
    probabilisticCapacityType1 ch W =
      sSup {edgeFlowEntropyRate P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
        (_ : edgeFlowAvgCost ch P_e ≤ W)} := rfl

/-- Equation (6) capacity formula (`paper.tex:402`): for `0 ≤ S`,
`C_{I,prob}(W(S)) = H(S) = log₂ λ(S) + S * W(S)`. -/
theorem probabilisticCapacityType1_maxentropicAvgCost [Nonempty V] (ch : CostlyChannel V)
    {S : ℝ} (hS : 0 ≤ S) :
    probabilisticCapacityType1 ch (maxentropicAvgCost ch S) = maxentropicEntropyRate ch S := by
  rw [probabilisticCapacityType1_def]
  let E := {edgeFlowEntropyRate P_e | (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e)
    (_ : edgeFlowAvgCost ch P_e ≤ maxentropicAvgCost ch S)}
  have hmem : maxentropicEntropyRate ch S ∈ E := ⟨maxentropicEdgeDist ch S,
    isStationaryEdgeFlow_maxentropicEdgeDist ch S, le_rfl,
    (maxentropicEntropyRate_eq_edgeFlowEntropyRate ch S).symm⟩
  have hupper : ∀ x ∈ E, x ≤ maxentropicEntropyRate ch S := by
    rintro x ⟨P_e, hP, hW, rfl⟩
    have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP S
    have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP S
    rw [maxentropicEntropyRate_eq ch S]
    nlinarith
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- Type-II probabilistic capacity `C_{II,prob}` (`paper.tex:418`). -/
@[expose] def probabilisticCapacityType2 (ch : CostlyChannel V) : ℝ :=
  sSup {edgeFlowEntropyRate P_e / edgeFlowAvgCost ch P_e |
    (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e) (_ : 0 < edgeFlowAvgCost ch P_e)}

lemma probabilisticCapacityType2_def (ch : CostlyChannel V) :
    probabilisticCapacityType2 ch =
      sSup {edgeFlowEntropyRate P_e / edgeFlowAvgCost ch P_e |
        (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e) (_ : 0 < edgeFlowAvgCost ch P_e)} :=
  rfl

/-- Equation (9) (`paper.tex:426`): when no cost-0 cycle exists and `1 < λ(0)`,
`C_{II,prob} = S⋆`. -/
theorem probabilisticCapacityType2_eq_type2ExpStar [Nonempty V] (ch : CostlyChannel V)
    (hno : NoCostZeroCycle ch) (hlt : 1 < perronRootS ch 0) :
    probabilisticCapacityType2 ch = type2ExpStar ch := by
  rw [probabilisticCapacityType2_def]
  let SStar := type2ExpStar ch
  let E := {edgeFlowEntropyRate P_e / edgeFlowAvgCost ch P_e |
    (P_e : V × V → ℝ) (_ : IsStationaryEdgeFlow ch P_e) (_ : 0 < edgeFlowAvgCost ch P_e)}
  have hW_star_pos : 0 < edgeFlowAvgCost ch (maxentropicEdgeDist ch SStar) :=
    edgeFlowAvgCost_pos_of_noCostZeroCycle ch hno
      (isStationaryEdgeFlow_maxentropicEdgeDist ch SStar)
  have hH_star : edgeFlowEntropyRate (maxentropicEdgeDist ch SStar) /
      edgeFlowAvgCost ch (maxentropicEdgeDist ch SStar) = SStar := by
    rw [← maxentropicEntropyRate_eq_edgeFlowEntropyRate ch SStar,
      ← maxentropicAvgCost_eq_edgeFlowAvgCost ch SStar, maxentropicEntropyRate_eq ch SStar,
      perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one, zero_add]
    exact mul_div_cancel_right₀ SStar hW_star_pos.ne'
  have hmem : SStar ∈ E := ⟨maxentropicEdgeDist ch SStar,
    isStationaryEdgeFlow_maxentropicEdgeDist ch SStar, hW_star_pos, hH_star⟩
  have hupper : ∀ x ∈ E, x ≤ SStar := by
    rintro x ⟨P_e, hP, hW_pos, rfl⟩
    have hid := edgeFlowEntropyRate_add_condKL_maxentropicKernel ch hP SStar
    have hkl := edgeFlowCondKL_maxentropicKernel_nonneg ch hP SStar
    rw [perronRootS_type2ExpStar_eq_one ch hno hlt, Real.logb_one, add_zero] at hid
    exact (div_le_iff₀ hW_pos).mpr (by linarith)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- Example 1 non-vacuity witness: on `flashMemoryChannel`, `λ(0) = 2 > 1`, so all
`NoCostZeroCycle`, `IsCostDiverse`, `1 < λ(0)`, `type2ExpStar > 0`, and `C_{II,prob} = S⋆`
hypotheses hold. -/
theorem perronRootS_flashMemoryChannel_zero : perronRootS flashMemoryChannel 0 = 2 := by
  rw [perronRootS_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (costEnumMatrix_isIrreducible _ 0)
    (by norm_num) (fun _ ↦ zero_lt_one) flashMemoryChannel_eq5_discrepancy.1

theorem flashMemoryChannel_type2_witness :
    1 < perronRootS flashMemoryChannel 0 ∧
      0 < type2ExpStar flashMemoryChannel ∧
      perronRootS flashMemoryChannel (type2ExpStar flashMemoryChannel) = 1 ∧
      0 < maxentropicEntropyRate flashMemoryChannel (type2ExpStar flashMemoryChannel) ∧
      probabilisticCapacityType2 flashMemoryChannel = type2ExpStar flashMemoryChannel := by
  have h1 : 1 < perronRootS flashMemoryChannel 0 := by
    rw [perronRootS_flashMemoryChannel_zero]; norm_num
  exact ⟨h1,
    type2ExpStar_pos flashMemoryChannel flashMemoryChannel_noCostZeroCycle h1,
    perronRootS_type2ExpStar_eq_one flashMemoryChannel flashMemoryChannel_noCostZeroCycle h1,
    maxentropicEntropyRate_type2ExpStar_pos flashMemoryChannel
      flashMemoryChannel_noCostZeroCycle h1,
    probabilisticCapacityType2_eq_type2ExpStar flashMemoryChannel
      flashMemoryChannel_noCostZeroCycle h1⟩

end ProbabilisticCapacitiesAndWitness

end Papers.arxiv_2205_03731
