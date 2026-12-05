/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "Inexact reduced gradient methods in nonconvex optimization", arXiv:2204.01806,
   https://arxiv.org/abs/2204.01806. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Papers.arxiv_2204_01806.Defs

import PaperLib.Optimization.TrustRegion.ConvergenceRate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2204_01806.Preliminaries

/-!
# Abstract Convergence and Rates for Linesearch Methods (`arXiv:2204.01806v1`, Section 3)

This module formalizes Section 3 (abstract convergence results and Kurdyka–Łojasiewicz convergence
rates for general linesearch methods) of:

- Pham Duy Khanh, Boris S. Mordukhovich, Dat Ba Tran,
  *Inexact reduced gradient methods in nonconvex optimization*, `arXiv:2204.01806v1` (2022).

## Main declarations

- `exists_infinite_tendsto_of_summable_step_mul_dir` — Lemma `\ref{stationary point lemma}`
  (joint subsequence convergence `x^k →_J xBar` and `d^k →_J 0`).
- `exists_tendsto_of_summable_step_mul_dir_of_not_cluster_zero` — Remark 3.2 (convergence of `x^k`
  when `0` is not a cluster point of `d^k`).
- `ostrowski_clusterSet_properties`, `ostrowski_tendsto_of_isolated` — Lemma
  `\ref{lemma: ostrowski}` (Ostrowski cluster-set and isolated accumulation-point properties).
- `stationary_point_of_linesearch`, `stationary_point_theorem_bounded_stepsize` — Theorem
  `\ref{stationary point theorem}` (stationarity and Ostrowski consequences).
- `f_sub_succ_ge_of_descentCondition`, `convergence_of_descent_linesearch` — Corollary
  `\ref{convergence diminishing}` (descent inequality and convergence under `L`-descent and
  non-summable bounded-above stepsizes).
- `sufficientDescent_and_gradientAssociated_of_bertsekas_1_28`, `bertsekas_prop_1_2_2`,
  `bertsekas_prop_1_2_3` — Remark 3.6 comparisons with Bertsekas Propositions 1.2.2 and 1.2.3.
- `tendsto_of_absilKLAt_of_descent`, `powerKL_step_le_sub_rpow` — Proposition
  `\ref{general convergence under KL}` and `\eqref{kl induction}`.
- `lemma_KL_sign_typo_counterexample`, `lemma_KL_repaired_linear`, `lemma_KL_repaired_sublinear` —
  counterexample to Lemma `\ref{lemma KL}` sign/index typo and repaired rate lemmas.
- `general_rate_of_powerKL` — Theorem `\ref{general rate}` (linear and polynomial rates under KL).

## Source correspondence

Compiled `main.tex` (`arXiv:2204.01806v1`), Section 3
(lines 312–659): Lemma `\ref{stationary point lemma}`, Remark 3.2, Lemma `\ref{lemma: ostrowski}`,
Theorem `\ref{stationary point theorem}`, Corollary `\ref{convergence diminishing}`, Remark 3.6
(Bertsekas Propositions 1.2.2 and 1.2.3), Proposition `\ref{general convergence under KL}`,
`\eqref{kl induction}`, Lemma `\ref{lemma KL}`, and Theorem `\ref{general rate}`.

## Formalization Notes

In `main.tex:578` (Lemma `\ref{lemma KL}`) and `main.tex:648` (proof of Theorem
`\ref{general rate}`), the differential-type discrete recurrence is printed as
`s_k ^ α ≤ β (s_k - s_{k-1})` instead of `s_k ^ α ≤ β (s_k - s_{k+1})`. Both
`lemma_KL_sign_typo_counterexample` and the repaired lemmas `lemma_KL_repaired_linear` /
`lemma_KL_repaired_sublinear` are proved below. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01806

/-! ### Private auxiliary lemmas -/

section PrivateHelpers

private lemma neBot_atTop_inf_principal {J : Set ℕ} (hJ : J.Infinite) :
    (atTop ⊓ 𝓟 J).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  obtain ⟨k, hkJ, hkN⟩ := hJ.exists_gt N
  exact ⟨k, hN k hkN.le, hkJ⟩

private lemma tendsto_inf_principal_range_of_strictMono {α : Type*} {u : ℕ → α} {l : Filter α}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : Tendsto (u ∘ φ) atTop l) :
    Tendsto u (atTop ⊓ 𝓟 (Set.range φ)) l := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu hs)
  refine Filter.mem_inf_principal.2 ?_
  filter_upwards [eventually_ge_atTop (φ N)] with k hk hmem
  rcases hmem with ⟨n, rfl⟩
  exact hN n (hφ.le_iff_le.1 hk)

private lemma tendsto_inf_principal_range_of_lt_one_div {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {a : E} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hbd : ∀ n : ℕ, ‖u (φ n) - a‖ < 1 / ((n : ℝ) + 1)) :
    Tendsto u (atTop ⊓ 𝓟 (Set.range φ)) (𝓝 a) := by
  refine tendsto_inf_principal_range_of_strictMono hφ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Function.comp_apply, dist_eq_norm]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact ((hbd n).trans_le hle).trans hN

private noncomputable def strictMonoSeqOf {Q : ℕ → ℕ → Prop}
    (h : ∀ n N : ℕ, ∃ k ≥ N, Q n k) : ℕ → ℕ
  | 0 => (h 0 0).choose
  | n + 1 => (h (n + 1) (strictMonoSeqOf h n + 1)).choose

private lemma strictMonoSeqOf_spec {Q : ℕ → ℕ → Prop}
    (h : ∀ n N : ℕ, ∃ k ≥ N, Q n k) :
    StrictMono (strictMonoSeqOf h) ∧ ∀ n : ℕ, Q n (strictMonoSeqOf h n) := by
  refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · exact Nat.lt_of_succ_le (h (n + 1) (strictMonoSeqOf h n + 1)).choose_spec.1
  · cases n with
    | zero => exact (h 0 0).choose_spec.2
    | succ n => exact (h (n + 1) (strictMonoSeqOf h n + 1)).choose_spec.2

private lemma exists_infinite_tendsto_of_mapClusterPt {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} {xBar : E} (hx : MapClusterPt xBar atTop x) :
    ∃ J : Set ℕ, J.Infinite ∧ Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) := by
  have hfreq : ∀ n N : ℕ, ∃ k ≥ N, ‖x k - xBar‖ < 1 / ((n : ℝ) + 1) := by
    intro n N
    have hmem : Metric.ball xBar (1 / ((n : ℝ) + 1)) ∈ 𝓝 xBar :=
      Metric.ball_mem_nhds xBar (by positivity)
    obtain ⟨k, hkN, hkx⟩ := Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 hx) _ hmem) N
    rw [Metric.mem_ball, dist_eq_norm] at hkx
    exact ⟨k, hkN, hkx⟩
  obtain ⟨hφ_mono, hφ_spec⟩ := strictMonoSeqOf_spec hfreq
  exact ⟨Set.range (strictMonoSeqOf hfreq), Set.infinite_range_of_injective hφ_mono.injective,
    tendsto_inf_principal_range_of_lt_one_div hφ_mono hφ_spec⟩

private lemma exists_pos_eventually_le_norm_of_not_mapClusterPt_zero {E : Type*}
    [NormedAddCommGroup E] {d : ℕ → E} (h : ¬ MapClusterPt (0 : E) atTop d) :
    ∃ τ > 0, ∃ K : ℕ, ∀ k ≥ K, τ ≤ ‖d k‖ := by
  rw [mapClusterPt_iff_frequently] at h
  push Not at h
  obtain ⟨s, hs_nhds, hs_not_freq⟩ := h
  obtain ⟨τ, hτ, hball⟩ := Metric.mem_nhds_iff.1 hs_nhds
  obtain ⟨K, hK⟩ := eventually_atTop.1 hs_not_freq
  refine ⟨τ, hτ, K, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hK k hk (hball (by rwa [Metric.mem_ball, dist_zero_right]))

private lemma norm_sub_le_sum_Ico {E : Type*} [NormedAddCommGroup E] (x : ℕ → E)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖x n - x m‖ ≤ ∑ i ∈ Finset.Ico m n, ‖x (i + 1) - x i‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : x (m + (d + 1)) - x m =
        (x (m + d + 1) - x (m + d)) + (x (m + d) - x m) := by
      rw [← add_assoc, sub_add_sub_cancel]
    rw [hsplit]
    have htri := norm_add_le (x (m + d + 1) - x (m + d)) (x (m + d) - x m)
    have hih := ih (Nat.le_add_right m d)
    have hsum : ∑ i ∈ Finset.Ico m (m + (d + 1)), ‖x (i + 1) - x i‖ =
        (∑ i ∈ Finset.Ico m (m + d), ‖x (i + 1) - x i‖) + ‖x (m + d + 1) - x (m + d)‖ := by
      rw [show m + (d + 1) = (m + d) + 1 by omega,
        Finset.sum_Ico_succ_top (Nat.le_add_right m d)]
    linarith

private lemma exists_tail_sum_Ico_lt {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (hsum : Summable a) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → ∑ i ∈ Finset.Ico m n, a i < ε := by
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hsum.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨M, fun m n hMm hmn ↦ ?_⟩
  have hdist := hM n (hMm.trans hmn) m hMm
  rw [Real.dist_eq] at hdist
  have hsub : ∑ i ∈ Finset.Ico m n, a i =
      (∑ i ∈ Finset.range n, a i) - ∑ i ∈ Finset.range m, a i := by
    have hadd := Finset.sum_range_add_sum_Ico a hmn
    linarith
  rw [← hsub, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ ha_nn i)] at hdist
  exact hdist

private lemma antitone_tail {a : ℕ → ℝ} {N : ℕ} (hanti : ∀ k ≥ N, a (k + 1) ≤ a k)
    {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) : a k ≤ a j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (hanti (j + d) (hj.trans (Nat.le_add_right j d))).trans (ih (Nat.le_add_right j d))

private lemma tendsto_of_antitone_tail_of_mapClusterPt {a : ℕ → ℝ} {L : ℝ} {N : ℕ}
    (hanti : ∀ k ≥ N, a (k + 1) ≤ a k) (hcluster : MapClusterPt L atTop a) :
    (∀ k ≥ N, L ≤ a k) ∧ Tendsto a atTop (𝓝 L) := by
  have hge : ∀ k ≥ N, L ≤ a k := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have hf := (mapClusterPt_iff_frequently.1 hcluster) _ (Metric.ball_mem_nhds L (sub_pos.2 hlt))
    obtain ⟨j, hjk, hjball⟩ := Filter.frequently_atTop.1 hf k
    rw [Metric.mem_ball, Real.dist_eq] at hjball
    linarith [(abs_lt.1 hjball).1, antitone_tail hanti hk hjk]
  refine ⟨hge, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf := (mapClusterPt_iff_frequently.1 hcluster) _ (Metric.ball_mem_nhds L hε)
  obtain ⟨k₀, hk₀N, hk₀⟩ := Filter.frequently_atTop.1 hf N
  rw [Metric.mem_ball, Real.dist_eq] at hk₀
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hlow := hge k (hk₀N.trans hk)
  have hhigh := antitone_tail hanti hk₀N hk
  exact ⟨by linarith, by linarith [(abs_lt.1 hk₀).2]⟩

private lemma summable_of_nonneg_le_sub_succ {a g : ℕ → ℝ} {N : ℕ}
    (ha_nn : ∀ k, 0 ≤ a k) (hbdd : ∃ m : ℝ, ∀ k ≥ N, m ≤ g k)
    (hstep : ∀ k ≥ N, a k ≤ g k - g (k + 1)) :
    Summable a := by
  obtain ⟨m, hm⟩ := hbdd
  have hshift : Summable (fun k : ℕ ↦ a (k + N)) := by
    refine summable_of_sum_range_le (c := g N - m) (fun k ↦ ha_nn (k + N)) fun n ↦ ?_
    have htele : ∑ k ∈ Finset.range n, a (k + N) ≤ g N - g (n + N) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep (n + N) (Nat.le_add_left N n)
        rw [show n + 1 + N = n + N + 1 by omega]
        linarith
    linarith [hm (n + N) (Nat.le_add_left N n)]
  exact (summable_nat_add_iff N).1 hshift

private lemma tendsto_norm_step_zero_of_summable_step_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x d : ℕ → E} {t : ℕ → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (hsum : Summable (fun k ↦ t k * ‖d k‖ ^ 2)) (ht_bdd : ∃ τ : ℝ, ∀ k, t k ≤ τ) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨τ, hτ⟩ := ht_bdd
  have hsum_sq : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum.mul_left τ)
    have hdiff : ‖x (k + 1) - x k‖ = t k * ‖d k‖ := by
      rw [hx_succ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_nn k)]
    rw [hdiff, mul_pow]
    have hle : t k * (t k * ‖d k‖ ^ 2) ≤ τ * (t k * ‖d k‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hτ k) (mul_nonneg (ht_nn k) (sq_nonneg _))
    linarith
  have hlim_sqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum_sq.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hlim_sqrt
  exact hlim_sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end PrivateHelpers

/-! ### Lemma 3.1, Remark 3.2, and Lemma 3.3 (Ostrowski) -/

section FundamentalLemmas

private lemma exists_joint_lt_of_not_tendsto {E : Type*} [NormedAddCommGroup E]
    {x d : ℕ → E} {xBar : E} {δ₀ δ : ℝ}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hx : MapClusterPt xBar atTop x)
    (hδ₀_freq : ∀ N : ℕ, ∃ k ≥ N, δ₀ ≤ dist (x k) xBar)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀) (N : ℕ) :
    ∃ k ≥ N, ‖x k - xBar‖ < δ ∧ ‖d k‖ < δ := by
  let A₂ : Set ℕ := {k : ℕ | N ≤ k ∧ ‖x k - xBar‖ < δ}
  by_contra hcontra
  push Not at hcontra
  have hge_d : ∀ k ∈ A₂, δ ≤ ‖d k‖ := fun k hk ↦ hcontra k hk.1 hk.2
  classical
  let a : ℕ → ℝ := fun k ↦ if k ∈ A₂ then ‖x (k + 1) - x k‖ else 0
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hsum_a : Summable a := by
    have hmul : Summable (fun k ↦ δ * a k) := by
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hδ_pos.le (ha_nn k)) (fun k ↦ ?_) hsum
      dsimp [a]
      split_ifs with hk
      · calc δ * ‖x (k + 1) - x k‖ = ‖x (k + 1) - x k‖ * δ := mul_comm _ _
          _ ≤ ‖x (k + 1) - x k‖ * ‖d k‖ :=
            mul_le_mul_of_nonneg_left (hge_d k hk) (norm_nonneg _)
      · rw [mul_zero]; positivity
    exact (hmul.mul_left δ⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hδ_pos.ne' _
  obtain ⟨M, hM⟩ := exists_tail_sum_Ico_lt ha_nn hsum_a (half_pos hδ_pos)
  obtain ⟨K, hK_ge, hK_ball⟩ := Filter.frequently_atTop.1
    ((mapClusterPt_iff_frequently.1 hx) _ (Metric.ball_mem_nhds xBar (half_pos hδ_pos))) (max M N)
  rw [Metric.mem_ball, dist_eq_norm] at hK_ball
  have hK_M : M ≤ K := (le_max_left M N).trans hK_ge
  have hK_N : N ≤ K := (le_max_right M N).trans hK_ge
  have hexA1 : ∃ m : ℕ, K ≤ m ∧ δ ≤ ‖x m - xBar‖ := by
    obtain ⟨m, hmK, hm_dist⟩ := hδ₀_freq K
    rw [dist_eq_norm] at hm_dist
    exact ⟨m, hmK, hδ_le.trans hm_dist⟩
  let Khat : ℕ := Nat.find hexA1
  have hKhat_spec : K ≤ Khat ∧ δ ≤ ‖x Khat - xBar‖ := Nat.find_spec hexA1
  have hsum_eq : ∑ i ∈ Finset.Ico K Khat, ‖x (i + 1) - x i‖ =
      ∑ i ∈ Finset.Ico K Khat, a i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hi_lt : ‖x i - xBar‖ < δ := by
      by_contra hge
      push Not at hge
      exact Nat.find_min hexA1 hi.2 ⟨hi.1, hge⟩
    have hi_A2 : i ∈ A₂ := ⟨hK_N.trans hi.1, hi_lt⟩
    dsimp [a]
    split_ifs
    rfl
  have hjump : δ / 2 < ‖x Khat - x K‖ := by
    have htri : ‖x Khat - xBar‖ ≤ ‖x Khat - x K‖ + ‖x K - xBar‖ := by
      have hsub := norm_add_le (x Khat - x K) (x K - xBar)
      rwa [sub_add_sub_cancel] at hsub
    linarith [hKhat_spec.2]
  have hupper : ‖x Khat - x K‖ < δ / 2 :=
    ((norm_sub_le_sum_Ico x hKhat_spec.1).trans_eq hsum_eq).trans_lt
      (hM K Khat hK_M hKhat_spec.1)
  linarith

/-- Lemma `\ref{stationary point lemma}` (`main.tex:329–373`): if
`∑ ‖x (k + 1) - x k‖ * ‖d k‖ < ∞`, `xBar` is an accumulation point of `x`, and `0` is an
accumulation point of `d`, then there exists an infinite set `J ⊆ ℕ` along which `x → xBar`
and `d → 0` simultaneously. -/
theorem exists_infinite_tendsto_of_summable_step_mul_dir {E : Type*} [NormedAddCommGroup E]
    {x d : ℕ → E} {xBar : E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hx : MapClusterPt xBar atTop x) (hd : MapClusterPt (0 : E) atTop d) :
    ∃ J : Set ℕ, J.Infinite ∧
      Tendsto x (atTop ⊓ 𝓟 J) (𝓝 xBar) ∧ Tendsto d (atTop ⊓ 𝓟 J) (𝓝 0) := by
  by_cases hx_lim : Tendsto x atTop (𝓝 xBar)
  · obtain ⟨J, hJ, hdJ⟩ := exists_infinite_tendsto_of_mapClusterPt hd
    exact ⟨J, hJ, hx_lim.mono_left inf_le_left, hdJ⟩
  · rw [Metric.tendsto_atTop] at hx_lim
    push Not at hx_lim
    obtain ⟨δ₀, hδ₀_pos, hδ₀_freq⟩ := hx_lim
    let Q : ℕ → ℕ → Prop := fun n k ↦
      ‖x k - xBar‖ < min δ₀ (1 / ((n : ℝ) + 1)) ∧ ‖d k‖ < min δ₀ (1 / ((n : ℝ) + 1))
    have hbuild : ∀ n N : ℕ, ∃ k ≥ N, Q n k := fun n N ↦
      exists_joint_lt_of_not_tendsto hsum hx hδ₀_freq
        (lt_min hδ₀_pos (by positivity)) (min_le_left _ _) N
    let φ : ℕ → ℕ := strictMonoSeqOf hbuild
    obtain ⟨hφ_mono, hφ_spec⟩ := strictMonoSeqOf_spec hbuild
    have hx_bd : ∀ n : ℕ, ‖x (φ n) - xBar‖ < 1 / ((n : ℝ) + 1) := fun n ↦
      (hφ_spec n).1.trans_le (min_le_right _ _)
    have hd_bd : ∀ n : ℕ, ‖d (φ n) - 0‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [sub_zero]
      exact (hφ_spec n).2.trans_le (min_le_right _ _)
    exact ⟨Set.range φ, Set.infinite_range_of_injective hφ_mono.injective,
      tendsto_inf_principal_range_of_lt_one_div hφ_mono hx_bd,
      tendsto_inf_principal_range_of_lt_one_div hφ_mono hd_bd⟩

/-- Remark 3.2 (`main.tex:375–386`): if `∑ ‖x (k + 1) - x k‖ * ‖d k‖ < ∞` and `0` is not an
accumulation point of `d`, then `x` is Cauchy and therefore converges in `E`. -/
theorem exists_tendsto_of_summable_step_mul_dir_of_not_cluster_zero
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {x d : ℕ → E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖))
    (hd : ¬ MapClusterPt (0 : E) atTop d) :
    ∃ xBar : E, Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨τ, hτ, K, hK⟩ := exists_pos_eventually_le_norm_of_not_mapClusterPt_zero hd
  have hsum_shift : Summable (fun k : ℕ ↦ ‖x (k + K + 1) - x (k + K)‖) := by
    have hmul : Summable (fun k : ℕ ↦ τ * ‖x (k + K + 1) - x (k + K)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hτ.le (norm_nonneg _))
        (fun k ↦ ?_) ((summable_nat_add_iff K).2 hsum)
      calc τ * ‖x (k + K + 1) - x (k + K)‖
          = ‖x (k + K + 1) - x (k + K)‖ * τ := mul_comm _ _
        _ ≤ ‖x (k + K + 1) - x (k + K)‖ * ‖d (k + K)‖ :=
          mul_le_mul_of_nonneg_left (hK (k + K) (Nat.le_add_left K k)) (norm_nonneg _)
    exact (hmul.mul_left τ⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hτ.ne' _
  have hsum_norm : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) :=
    (summable_nat_add_iff K).1 hsum_shift
  have hsum_dist : Summable (fun k : ℕ ↦ dist (x k) (x (k + 1))) :=
    hsum_norm.congr fun k ↦ by rw [dist_comm, dist_eq_norm]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)

/-- Lemma `\ref{lemma: ostrowski}`(i) (`main.tex:389–397`): for a bounded sequence in a proper
normed space satisfying the Ostrowski condition `‖x (k + 1) - x k‖ → 0`, the set of accumulation
points `Optimization.clusterSet x` is nonempty, compact, and connected. -/
theorem ostrowski_clusterSet_properties {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {x : ℕ → E} (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hbdd : Bornology.IsBounded (Set.range x)) :
    (Optimization.clusterSet x).Nonempty ∧
      IsCompact (Optimization.clusterSet x) ∧
      IsConnected (Optimization.clusterSet x) :=
  ⟨Optimization.clusterSet_nonempty_of_isBounded_properSpace hbdd,
    Optimization.isCompact_clusterSet_of_isBounded_properSpace hbdd,
    Optimization.isConnected_clusterSet_of_isBounded_normed_properSpace hbdd hstep⟩

/-- Lemma `\ref{lemma: ostrowski}`(ii) (`main.tex:389–399`): if `x` satisfies the Ostrowski
condition `‖x (k + 1) - x k‖ → 0` in a proper normed space and `xBar` is an isolated accumulation
point of `x`, then `x` converges to `xBar`. -/
theorem ostrowski_tendsto_of_isolated {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {x : ℕ → E} {xBar : E} (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hcluster : MapClusterPt xBar atTop x)
    (hisol : ∃ r > 0, ∀ y ∈ Metric.closedBall xBar r, MapClusterPt y atTop x → y = xBar) :
    Tendsto x atTop (𝓝 xBar) := by
  rcases hisol with ⟨r, hr, hball⟩
  exact Optimization.tendsto_of_isolated_mapClusterPt_normed_properSpace hr hcluster hstep hball

end FundamentalLemmas

/-! ### Theorem 3.4, Corollary 3.5, and Remark 3.6 -/

section AbstractLinesearchConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Theorem `\ref{stationary point theorem}` (first assertion, `main.tex:404–422`): for a
linesearch sequence `x (k + 1) = x k + t k • d k` (`t k ≥ 0`) with continuous `∇ f`,
gradient-associated directions `d` clustering at `0`, and `∑ t k * ‖d k‖ ^ 2 < ∞`, every
accumulation point of `x` is a stationary point of `f`. -/
theorem stationary_point_of_linesearch {f : E → ℝ} (hgrad_cont : Continuous (∇ f))
    {x d : ℕ → E} {t : ℕ → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (hga : IsGradientAssociated f x d) (hd0 : MapClusterPt (0 : E) atTop d)
    (hsum : Summable (fun k ↦ t k * ‖d k‖ ^ 2)) :
    ∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryPoint f xBar := by
  have hsum_prod : Summable (fun k ↦ ‖x (k + 1) - x k‖ * ‖d k‖) := by
    refine hsum.congr fun k ↦ ?_
    rw [hx_succ k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_nn k), sq]
    ring
  intro xBar hxBar
  obtain ⟨J, hJ, hxJ, hdJ⟩ :=
    exists_infinite_tendsto_of_summable_step_mul_dir hsum_prod hxBar hd0
  have hgrad0 : Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 0) :=
    (isGradientAssociated_iff.1 hga) J hJ hdJ
  have hgrad_xBar : Tendsto (fun k ↦ ∇ f (x k)) (atTop ⊓ 𝓟 J) (𝓝 (∇ f xBar)) :=
    (hgrad_cont.continuousAt.tendsto).comp hxJ
  have : (atTop ⊓ 𝓟 J).NeBot := neBot_atTop_inf_principal hJ
  rw [isStationaryPoint_iff]
  exact tendsto_nhds_unique hgrad_xBar hgrad0

/-- Theorem `\ref{stationary point theorem}` (full statement with bounded stepsizes,
`main.tex:404–428`): under the hypotheses of `stationary_point_of_linesearch` together with an upper
bound `t k ≤ τ` in a proper space, every accumulation point of `x` is stationary, bounded `x` has
a nonempty compact connected cluster set, and any isolated accumulation point is the limit of `x`.
-/
theorem stationary_point_theorem_bounded_stepsize [ProperSpace E]
    {f : E → ℝ} (hgrad_cont : Continuous (∇ f))
    {x d : ℕ → E} {t : ℕ → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (hga : IsGradientAssociated f x d) (hd0 : MapClusterPt (0 : E) atTop d)
    (hsum : Summable (fun k ↦ t k * ‖d k‖ ^ 2))
    (ht_bdd : ∃ τ : ℝ, ∀ k, t k ≤ τ) :
    (∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryPoint f xBar) ∧
      (Bornology.IsBounded (Set.range x) →
        (Optimization.clusterSet x).Nonempty ∧
          IsCompact (Optimization.clusterSet x) ∧
          IsConnected (Optimization.clusterSet x)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x →
        (∃ r > 0, ∀ y ∈ Metric.closedBall xBar r, MapClusterPt y atTop x → y = xBar) →
        Tendsto x atTop (𝓝 xBar)) := by
  have hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    tendsto_norm_step_zero_of_summable_step_sq ht_nn hx_succ hsum ht_bdd
  refine ⟨stationary_point_of_linesearch hgrad_cont ht_nn hx_succ hga hd0 hsum,
    fun hbdd ↦ ostrowski_clusterSet_properties hstep hbdd,
    fun xBar hxBar hisol ↦ ostrowski_tendsto_of_isolated hstep hxBar hisol⟩

/-- Single-step descent estimate `\eqref{descent of dimi and constant}` (`main.tex:465–470`): under
the `L`-descent condition, sufficient descent `⟪∇ f x, d⟫ ≤ -κ * ‖d‖ ^ 2`, and stepsize
`0 ≤ t ≤ (2 * κ - δ) / L`, we have `(δ / 2) * t * ‖d‖ ^ 2 ≤ f x - f (x + t • d)`. -/
theorem f_sub_succ_ge_of_descentCondition {L κ δ t : ℝ} {f : E → ℝ} {x d : E}
    (hdesc : DescentCondition L f) (hsd : ⟪∇ f x, d⟫ ≤ -κ * ‖d‖ ^ 2)
    (ht_nn : 0 ≤ t) (ht_le : t ≤ (2 * κ - δ) / L) :
    (δ / 2) * t * ‖d‖ ^ 2 ≤ f x - f (x + t • d) := by
  rcases descentCondition_iff.1 hdesc with ⟨hL, _, hquad⟩
  have hq := hquad x (x + t • d)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_nn,
    mul_pow] at hq
  have htd : t * ⟪∇ f x, d⟫ ≤ t * (-κ * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hsd ht_nn
  have hLt : L * t ≤ 2 * κ - δ := by
    have := (le_div_iff₀ hL).1 ht_le
    linarith
  have hcoef : δ / 2 ≤ κ - L * t / 2 := by linarith
  have hmul : (δ / 2) * (t * ‖d‖ ^ 2) ≤ (κ - L * t / 2) * (t * ‖d‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg ht_nn (sq_nonneg _))
  linarith

/-- Corollary `\ref{convergence diminishing}` (`main.tex:438–482`): under the `L`-descent
condition, bounded-below objective values `f (x k)`, gradient-associated sufficient-descent
directions `d`, and non-summable stepsizes `t k ≥ 0` eventually bounded above by `(2 * κ - δ) / L`,
we obtain `MapClusterPt 0 atTop d`, stationarity of all accumulation points, Ostrowski properties
(i)–(ii), and `∇ f (x k) → 0` whenever `t` is bounded away from `0`. -/
theorem convergence_of_descent_linesearch [ProperSpace E]
    {L κ : ℝ} {f : E → ℝ} (hgrad_cont : Continuous (∇ f))
    {x d : ℕ → E} {t : ℕ → ℝ} (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (ht_nn : ∀ k, 0 ≤ t k) (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    (hdesc : DescentCondition L f) (hga : IsGradientAssociated f x d)
    (hsd : IsSufficientDescent f x d κ) (hnot_sum : ¬ Summable t)
    (hupper : ∃ δ > 0, ∃ N : ℕ, ∀ k ≥ N, t k ≤ (2 * κ - δ) / L) :
    MapClusterPt (0 : E) atTop d ∧
      (∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryPoint f xBar) ∧
      (Bornology.IsBounded (Set.range x) →
        (Optimization.clusterSet x).Nonempty ∧
          IsCompact (Optimization.clusterSet x) ∧
          IsConnected (Optimization.clusterSet x)) ∧
      (∀ xBar : E, MapClusterPt xBar atTop x →
        (∃ r > 0, ∀ y ∈ Metric.closedBall xBar r, MapClusterPt y atTop x → y = xBar) →
        Tendsto x atTop (𝓝 xBar)) ∧
      ((∃ tMin > 0, ∀ k, tMin ≤ t k) → Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0)) := by
  obtain ⟨δ, hδ, N, hN⟩ := hupper
  rcases isSufficientDescent_iff.1 hsd with ⟨_, hsd_k⟩
  have hstep : ∀ k ≥ N, (δ / 2) * (t k * ‖d k‖ ^ 2) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    have h := f_sub_succ_ge_of_descentCondition hdesc (hsd_k k) (ht_nn k) (hN k hk)
    rw [← hx_succ k] at h
    linarith
  have hsum_scaled : Summable (fun k ↦ (δ / 2) * (t k * ‖d k‖ ^ 2)) :=
    summable_of_nonneg_le_sub_succ
      (fun k ↦ mul_nonneg (half_pos hδ).le (mul_nonneg (ht_nn k) (sq_nonneg _)))
      (let ⟨m, hm⟩ := hbdd; ⟨m, fun k _ ↦ hm ⟨k, rfl⟩⟩) hstep
  have hsum : Summable (fun k ↦ t k * ‖d k‖ ^ 2) := by
    have hδ2 : (δ / 2) ≠ 0 := (half_pos hδ).ne'
    exact (hsum_scaled.mul_left (δ / 2)⁻¹).congr fun k ↦ by rw [inv_mul_cancel_left₀ hδ2]
  have hd0 : MapClusterPt (0 : E) atTop d := by
    by_contra hnot
    obtain ⟨u, hu, K, hK⟩ := exists_pos_eventually_le_norm_of_not_mapClusterPt_zero hnot
    have hsum_t_shift : Summable (fun k : ℕ ↦ t (k + K)) := by
      have hmul : Summable (fun k : ℕ ↦ u ^ 2 * t (k + K)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg u) (ht_nn (k + K)))
          (fun k ↦ ?_) ((summable_nat_add_iff K).2 hsum)
        have hsq : u ^ 2 ≤ ‖d (k + K)‖ ^ 2 :=
          pow_le_pow_left₀ hu.le (hK (k + K) (Nat.le_add_left K k)) 2
        calc u ^ 2 * t (k + K) = t (k + K) * u ^ 2 := mul_comm _ _
          _ ≤ t (k + K) * ‖d (k + K)‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (ht_nn (k + K))
      have hu2 : u ^ 2 ≠ 0 := (sq_pos_of_pos hu).ne'
      exact (hmul.mul_left (u ^ 2)⁻¹).congr fun k ↦ by rw [inv_mul_cancel_left₀ hu2]
    exact hnot_sum ((summable_nat_add_iff K).1 hsum_t_shift)
  have ht_bdd : ∃ τ : ℝ, ∀ k, t k ≤ τ := by
    let s : Finset ℕ := Finset.range (N + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    refine ⟨max ((2 * κ - δ) / L) (s.sup' hs t), fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · have hkmem : k ∈ s := Finset.mem_range.2 (by omega)
      exact (Finset.le_sup' t hkmem).trans (le_max_right _ _)
  obtain ⟨hstat, hconn, hisol⟩ :=
    stationary_point_theorem_bounded_stepsize hgrad_cont ht_nn hx_succ hga hd0 hsum ht_bdd
  refine ⟨hd0, hstat, hconn, hisol, ?_⟩
  rintro ⟨tMin, htMin, ht_low⟩
  have hsum_d2 : Summable (fun k ↦ ‖d k‖ ^ 2) := by
    have hmul : Summable (fun k ↦ tMin * ‖d k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg htMin.le (sq_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_right (ht_low k) (sq_nonneg _)) hsum
    exact (hmul.mul_left tMin⁻¹).congr fun k ↦ by rw [inv_mul_cancel_left₀ htMin.ne']
  have hd_norm_lim : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum_d2.tendsto_atTop_zero
    rw [Real.sqrt_zero] at h
    exact h.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hd_lim : Tendsto d atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 hd_norm_lim
  have hgrad := (isGradientAssociated_iff.1 hga) Set.univ Set.infinite_univ
    (by simpa [Filter.principal_univ] using hd_lim)
  simpa [Filter.principal_univ] using hgrad

/-- Remark 3.6 (`main.tex:508–515`): Bertsekas's direction condition `\eqref{1.28}`
(`c₁ ‖∇ f (x k)‖ ^ 2 ≤ -⟪∇ f (x k), d k⟫` and `‖d k‖ ^ 2 ≤ c₂ ‖∇ f (x k)‖ ^ 2` with
`c₁, c₂ > 0`) implies both `IsSufficientDescent f x d (c₁ / c₂)` and
`IsGradientAssociated f x d`. -/
theorem sufficientDescent_and_gradientAssociated_of_bertsekas_1_28
    {f : E → ℝ} {x d : ℕ → E} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ k, c₁ * ‖∇ f (x k)‖ ^ 2 ≤ -⟪∇ f (x k), d k⟫)
    (h2 : ∀ k, ‖d k‖ ^ 2 ≤ c₂ * ‖∇ f (x k)‖ ^ 2) :
    IsSufficientDescent f x d (c₁ / c₂) ∧ IsGradientAssociated f x d := by
  constructor
  · rw [isSufficientDescent_iff]
    refine ⟨div_pos hc₁ hc₂, fun k ↦ ?_⟩
    have hle : (c₁ / c₂) * ‖d k‖ ^ 2 ≤ c₁ * ‖∇ f (x k)‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (h2 k) (div_pos hc₁ hc₂).le
      have hsimp : (c₁ / c₂) * (c₂ * ‖∇ f (x k)‖ ^ 2) = c₁ * ‖∇ f (x k)‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    linarith [h1 k]
  · refine isGradientAssociated_of_norm_le_mul f x d (c := 1 / c₁) (Eventually.of_forall fun k ↦ ?_)
    have hcs : -⟪∇ f (x k), d k⟫ ≤ ‖∇ f (x k)‖ * ‖d k‖ := by
      have hneg : -⟪∇ f (x k), d k⟫ = ⟪∇ f (x k), -d k⟫ := by rw [inner_neg_right]
      rw [hneg]
      simpa [norm_neg] using real_inner_le_norm (∇ f (x k)) (-d k)
    have hsq : c₁ * ‖∇ f (x k)‖ ^ 2 ≤ ‖∇ f (x k)‖ * ‖d k‖ := (h1 k).trans hcs
    by_cases h0 : ‖∇ f (x k)‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖∇ f (x k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlin : c₁ * ‖∇ f (x k)‖ ≤ ‖d k‖ := by nlinarith
      rw [one_div_mul_eq_div, le_div_iff₀ hc₁]
      linarith

/-- Remark 3.6 / Bertsekas Proposition 1.2.2 (`main.tex:487–505`): under the `L`-descent
condition, gradient-related nonzero descent directions `d`, and stepsizes satisfying
`ε ≤ t k ≤ (2 - ε) * |⟪∇ f (x k), d k⟫| / (L * ‖d k‖ ^ 2)`, every accumulation point of `x` is
stationary for `f`. -/
theorem bertsekas_prop_1_2_2 {L ε : ℝ} {f : E → ℝ} {x d : ℕ → E} {t : ℕ → ℝ}
    (hdesc : DescentCondition L f) (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (hgr : IsGradientRelated f x d) (hd_ne : ∀ k, d k ≠ 0)
    (hneg : ∀ k, ⟪∇ f (x k), d k⟫ < 0) (hε : 0 < ε)
    (ht : ∀ k, ε ≤ t k ∧ t k ≤ (2 - ε) * |⟪∇ f (x k), d k⟫| / (L * ‖d k‖ ^ 2)) :
    ∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryPoint f xBar := by
  rcases descentCondition_iff.1 hdesc with ⟨hL, hf_diff, hquad⟩
  have hstep : ∀ k : ℕ, (ε ^ 2 / 2) * (-⟪∇ f (x k), d k⟫) ≤ f (x k) - f (x (k + 1)) := by
    intro k
    have ht_low : ε ≤ t k := (ht k).1
    have ht_pos : 0 < t k := hε.trans_le ht_low
    have hd_pos : 0 < L * ‖d k‖ ^ 2 := mul_pos hL (sq_pos_of_pos (norm_pos_iff.2 (hd_ne k)))
    have habs : |⟪∇ f (x k), d k⟫| = -⟪∇ f (x k), d k⟫ := abs_of_neg (hneg k)
    have ht_hi : t k * (L * ‖d k‖ ^ 2) ≤ (2 - ε) * (-⟪∇ f (x k), d k⟫) := by
      have h := (ht k).2
      rw [habs, le_div_iff₀ hd_pos] at h
      exact h
    have hq := hquad (x k) (x (k + 1))
    rw [hx_succ k, add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hq
    have hquad_bd : (L / 2) * (t k ^ 2 * ‖d k‖ ^ 2) ≤
        ((2 - ε) / 2) * t k * (-⟪∇ f (x k), d k⟫) := by
      have hmul := mul_le_mul_of_nonneg_left ht_hi (half_pos ht_pos).le
      calc (L / 2) * (t k ^ 2 * ‖d k‖ ^ 2)
          = (t k / 2) * (t k * (L * ‖d k‖ ^ 2)) := by ring
        _ ≤ (t k / 2) * ((2 - ε) * (-⟪∇ f (x k), d k⟫)) := hmul
        _ = ((2 - ε) / 2) * t k * (-⟪∇ f (x k), d k⟫) := by ring
    have hmid : f (x (k + 1)) ≤ f (x k) + (ε / 2) * t k * ⟪∇ f (x k), d k⟫ := by
      rw [← hx_succ k] at hq
      linarith
    have hlow : (ε / 2) * t k * ⟪∇ f (x k), d k⟫ ≤ (ε ^ 2 / 2) * ⟪∇ f (x k), d k⟫ := by
      have hneg_in : (ε / 2) * ⟪∇ f (x k), d k⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (half_pos hε).le (hneg k).le
      calc (ε / 2) * t k * ⟪∇ f (x k), d k⟫
          = t k * ((ε / 2) * ⟪∇ f (x k), d k⟫) := by ring
        _ ≤ ε * ((ε / 2) * ⟪∇ f (x k), d k⟫) := mul_le_mul_of_nonpos_right ht_low hneg_in
        _ = (ε ^ 2 / 2) * ⟪∇ f (x k), d k⟫ := by ring
    linarith
  have hanti : ∀ k : ℕ, f (x (k + 1)) ≤ f (x k) := fun k ↦ by
    have hnn : 0 ≤ (ε ^ 2 / 2) * (-⟪∇ f (x k), d k⟫) :=
      mul_nonneg (by positivity) (neg_nonneg.2 (hneg k).le)
    linarith [hstep k]
  intro xBar hxBar
  obtain ⟨J, hJ, hxJ⟩ := exists_infinite_tendsto_of_mapClusterPt hxBar
  have hf_cluster : MapClusterPt (f xBar) atTop (fun k ↦ f (x k)) :=
    hxBar.continuousAt_comp hf_diff.continuous.continuousAt
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (tendsto_of_antitone_tail_of_mapClusterPt (N := 0) (fun k _ ↦ hanti k) hf_cluster).2
  have hdiff_lim : Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
    have hsucc : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 (f xBar)) :=
      (tendsto_add_atTop_iff_nat 1).2 hf_lim
    simpa [sub_self] using hf_lim.sub hsucc
  have hinner_lim : Tendsto (fun k ↦ -⟪∇ f (x k), d k⟫) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ neg_nonneg.2 (hneg k).le) (fun k ↦ ?_)
      (by simpa using hdiff_lim.const_mul (2 / ε ^ 2))
    have hmul := mul_le_mul_of_nonneg_left (hstep k) (by positivity : (0 : ℝ) ≤ 2 / ε ^ 2)
    have hcancel : (2 / ε ^ 2) * ((ε ^ 2 / 2) * -⟪∇ f (x k), d k⟫) = -⟪∇ f (x k), d k⟫ := by
      field_simp [hε.ne']
    linarith
  rw [isStationaryPoint_iff]
  by_contra hne
  obtain ⟨_, c, hc_pos, hc_ev⟩ := (isGradientRelated_iff.1 hgr) J xBar hJ hxJ hne
  have hlimJ : Tendsto (fun k ↦ -⟪∇ f (x k), d k⟫) (atTop ⊓ 𝓟 J) (𝓝 0) :=
    hinner_lim.mono_left inf_le_left
  have hsmall : ∀ᶠ k in atTop ⊓ 𝓟 J, -⟪∇ f (x k), d k⟫ < c :=
    hlimJ.eventually (Iio_mem_nhds hc_pos)
  have : (atTop ⊓ 𝓟 J).NeBot := neBot_atTop_inf_principal hJ
  obtain ⟨k, hk_lt, hk_le⟩ := (hsmall.and hc_ev).exists
  linarith

/-- Remark 3.6 / Bertsekas Proposition 1.2.3 (`main.tex:522–528`): for a differentiable function
with `L`-Lipschitz gradient, directions satisfying `\eqref{1.28}`, and non-summable diminishing
stepsizes `t k ≥ 0`, `t k → 0`, either `f (x k) → -∞`, or `f (x k)` converges to a finite limit
with `∇ f (x k) → 0` and every accumulation point of `x` stationary. -/
theorem bertsekas_prop_1_2_3 {L c₁ c₂ : ℝ} {f : E → ℝ} {x d : ℕ → E} {t : ℕ → ℝ}
    (hL : 0 < L) (hf : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hx_succ : ∀ k, x (k + 1) = x k + t k • d k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ k, c₁ * ‖∇ f (x k)‖ ^ 2 ≤ -⟪∇ f (x k), d k⟫)
    (h2 : ∀ k, ‖d k‖ ^ 2 ≤ c₂ * ‖∇ f (x k)‖ ^ 2)
    (ht_nn : ∀ k, 0 ≤ t k) (ht_lim : Tendsto t atTop (𝓝 0)) (hnot_sum : ¬ Summable t) :
    Tendsto (f ∘ x) atTop atBot ∨
      ((∃ c : ℝ, Tendsto (f ∘ x) atTop (𝓝 c)) ∧
        Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0) ∧
        ∀ xBar : E, MapClusterPt xBar atTop x → IsStationaryPoint f xBar) := by
  have hdesc := descentCondition_of_lipschitz_gradient hL hf hlip
  rcases descentCondition_iff.1 hdesc with ⟨_, _, hquad⟩
  have ht_ev : ∀ᶠ k in atTop, t k ≤ c₁ / (L * c₂) :=
    ht_lim.eventually (Iic_mem_nhds (div_pos hc₁ (mul_pos hL hc₂)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht_ev
  have hstep : ∀ k ≥ N, (c₁ / 2) * (t k * ‖∇ f (x k)‖ ^ 2) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    have hq := hquad (x k) (x (k + 1))
    rw [hx_succ k, add_sub_cancel_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (ht_nn k), mul_pow, ← hx_succ k] at hq
    have h1' : t k * ⟪∇ f (x k), d k⟫ ≤ -t k * c₁ * ‖∇ f (x k)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (h1 k) (ht_nn k)
      linarith
    have h2' : (L / 2) * (t k ^ 2 * ‖d k‖ ^ 2) ≤
        (L / 2) * (t k ^ 2 * (c₂ * ‖∇ f (x k)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 k) (sq_nonneg (t k)))
        (half_pos hL).le
    have ht_bd : (L * c₂ / 2) * t k ≤ c₁ / 2 := by
      have h := (le_div_iff₀ (mul_pos hL hc₂)).1 (hN k hk)
      linarith
    have hcoef : (c₁ / 2) * (t k * ‖∇ f (x k)‖ ^ 2) ≤
        (c₁ - (L * c₂ / 2) * t k) * (t k * ‖∇ f (x k)‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (ht_nn k) (sq_nonneg _))
    have hcomb : f (x (k + 1)) ≤ f (x k) - (c₁ - (L * c₂ / 2) * t k) * (t k * ‖∇ f (x k)‖ ^ 2) := by
      calc f (x (k + 1))
          ≤ f (x k) + t k * ⟪∇ f (x k), d k⟫ + (L / 2) * (t k ^ 2 * ‖d k‖ ^ 2) := hq
        _ ≤ f (x k) - t k * c₁ * ‖∇ f (x k)‖ ^ 2 +
              (L / 2) * (t k ^ 2 * (c₂ * ‖∇ f (x k)‖ ^ 2)) := by linarith
        _ = f (x k) - (c₁ - (L * c₂ / 2) * t k) * (t k * ‖∇ f (x k)‖ ^ 2) := by ring
    linarith
  have hanti : ∀ k ≥ N, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have hnn : 0 ≤ (c₁ / 2) * (t k * ‖∇ f (x k)‖ ^ 2) :=
      mul_nonneg (half_pos hc₁).le (mul_nonneg (ht_nn k) (sq_nonneg _))
    linarith [hstep k hk]
  by_cases hbdd : BddBelow (Set.range (fun k ↦ f (x k)))
  · right
    have hconv_f : ∃ c : ℝ, Tendsto (f ∘ x) atTop (𝓝 c) := by
      let g : ℕ → ℝ := fun k ↦ f (x (k + N))
      have hg_anti : Antitone g := antitone_nat_of_succ_le fun k ↦ by
        dsimp [g]
        rw [show k + 1 + N = k + N + 1 by omega]
        exact hanti (k + N) (Nat.le_add_left N k)
      have hg_bdd : BddBelow (Set.range g) := by
        obtain ⟨m, hm⟩ := hbdd
        exact ⟨m, by rintro _ ⟨k, rfl⟩; exact hm ⟨k + N, rfl⟩⟩
      refine ⟨⨅ k, g k, ?_⟩
      exact (tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciInf hg_anti hg_bdd)
    have hsum_scaled : Summable (fun k ↦ (c₁ / 2) * (t k * ‖∇ f (x k)‖ ^ 2)) :=
      summable_of_nonneg_le_sub_succ
        (fun k ↦ mul_nonneg (half_pos hc₁).le (mul_nonneg (ht_nn k) (sq_nonneg _)))
        (let ⟨m, hm⟩ := hbdd; ⟨m, fun k _ ↦ hm ⟨k, rfl⟩⟩) hstep
    have hsum_grad : Summable (fun k ↦ t k * ‖∇ f (x k)‖ ^ 2) :=
      (hsum_scaled.mul_left (c₁ / 2)⁻¹).congr fun k ↦ inv_mul_cancel_left₀ (half_pos hc₁).ne' _
    have hgrad_lim : Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε₂, hε₂_pos, hε₂_freq⟩ := hnot
      let ε : ℝ := ε₂ / 2
      have hε_pos : 0 < ε := half_pos hε₂_pos
      have hsmall_freq : ∀ M : ℕ, ∃ k ≥ M, ‖∇ f (x k)‖ < ε := by
        intro M
        by_contra hge
        push Not at hge
        have hsum_t_shift : Summable (fun k : ℕ ↦ t (k + M)) := by
          have hmul : Summable (fun k : ℕ ↦ ε ^ 2 * t (k + M)) := by
            refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg ε) (ht_nn (k + M)))
              (fun k ↦ ?_) ((summable_nat_add_iff M).2 hsum_grad)
            have hsq : ε ^ 2 ≤ ‖∇ f (x (k + M))‖ ^ 2 :=
              pow_le_pow_left₀ hε_pos.le (hge (k + M) (Nat.le_add_left M k)) 2
            calc ε ^ 2 * t (k + M) = t (k + M) * ε ^ 2 := mul_comm _ _
              _ ≤ t (k + M) * ‖∇ f (x (k + M))‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (ht_nn (k + M))
          exact (hmul.mul_left (ε ^ 2)⁻¹).congr fun k ↦
            inv_mul_cancel_left₀ (sq_pos_of_pos hε_pos).ne' _
        exact hnot_sum ((summable_nat_add_iff M).1 hsum_t_shift)
      have hLsc : 0 < L * Real.sqrt c₂ := mul_pos hL (Real.sqrt_pos.2 hc₂)
      obtain ⟨M₀, hM₀⟩ := exists_tail_sum_Ico_lt
        (fun k ↦ mul_nonneg (ht_nn k) (sq_nonneg _)) hsum_grad
        (div_pos (sq_pos_of_pos hε_pos) hLsc)
      obtain ⟨m, hm_ge, hm_dist⟩ := hε₂_freq M₀
      rw [dist_zero_right] at hm_dist
      have hm_big : 2 * ε ≤ ‖∇ f (x m)‖ := by dsimp [ε]; linarith
      have hex_n : ∃ n : ℕ, m ≤ n ∧ ‖∇ f (x n)‖ < ε := hsmall_freq m
      let n : ℕ := Nat.find hex_n
      have hn_spec : m ≤ n ∧ ‖∇ f (x n)‖ < ε := Nat.find_spec hex_n
      have hd_sqrt : ∀ i : ℕ, ‖d i‖ ≤ Real.sqrt c₂ * ‖∇ f (x i)‖ := fun i ↦ by
        have h := Real.sqrt_le_sqrt (h2 i)
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc₂.le, Real.sqrt_sq (norm_nonneg _)] at h
      have hgrad_jump : ε < L * ‖x n - x m‖ := by
        have htri : ‖∇ f (x m)‖ - ‖∇ f (x n)‖ ≤ ‖∇ f (x m) - ∇ f (x n)‖ := by
          have := norm_add_le (∇ f (x m) - ∇ f (x n)) (∇ f (x n))
          rw [sub_add_cancel] at this
          linarith
        have hlip_mn := hlip (x m) (x n)
        rw [norm_sub_rev (x m) (x n)] at hlip_mn
        linarith [hn_spec.2]
      have hpath : ε * ‖x n - x m‖ ≤
          Real.sqrt c₂ * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ^ 2 := by
        have h1_path : ‖x n - x m‖ ≤ ∑ i ∈ Finset.Ico m n, t i * ‖d i‖ := by
          refine (norm_sub_le_sum_Ico x hn_spec.1).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hx_succ i, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_nn i)]
        have h2_path : ∑ i ∈ Finset.Ico m n, t i * ‖d i‖ ≤
            Real.sqrt c₂ * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmul := mul_le_mul_of_nonneg_left (hd_sqrt i) (ht_nn i)
          linarith
        have h3_path : ε * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ≤
            ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          have hi_ge : ε ≤ ‖∇ f (x i)‖ := by
            by_contra hlt
            push Not at hlt
            exact Nat.find_min hex_n hi.2 ⟨hi.1, hlt⟩
          have hmul := mul_le_mul_of_nonneg_right hi_ge (norm_nonneg (∇ f (x i)))
          have hmul2 := mul_le_mul_of_nonneg_left hmul (ht_nn i)
          rw [sq]
          linarith
        have hmul1 : ε * ‖x n - x m‖ ≤
            Real.sqrt c₂ * (ε * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖) := by
          have := mul_le_mul_of_nonneg_left (h1_path.trans h2_path) hε_pos.le
          linarith
        exact hmul1.trans (mul_le_mul_of_nonneg_left h3_path (Real.sqrt_nonneg c₂))
      have htail := hM₀ m n hm_ge hn_spec.1
      have hcontra1 : ε ^ 2 < (L * Real.sqrt c₂) *
          ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ^ 2 := by
        have hmul1 : ε * ε < ε * (L * ‖x n - x m‖) := mul_lt_mul_of_pos_left hgrad_jump hε_pos
        have hmul2 : L * (ε * ‖x n - x m‖) ≤
            L * (Real.sqrt c₂ * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpath hL.le
        rw [sq]
        linarith
      have hcontra2 : (L * Real.sqrt c₂) * ∑ i ∈ Finset.Ico m n, t i * ‖∇ f (x i)‖ ^ 2 < ε ^ 2 :=
        (lt_div_iff₀' hLsc).1 htail
      linarith
    have hgrad_cont : Continuous (∇ f) := by
      rw [Metric.continuous_iff]
      exact fun u ε hε ↦ ⟨ε / L, div_pos hε hL, fun v hv ↦ by
        rw [dist_eq_norm] at hv ⊢
        calc ‖∇ f v - ∇ f u‖ ≤ L * ‖v - u‖ := hlip v u
          _ < L * (ε / L) := mul_lt_mul_of_pos_left hv hL
          _ = ε := mul_div_cancel₀ ε hL.ne'⟩
    refine ⟨hconv_f, hgrad_lim, fun xBar hxBar ↦ ?_⟩
    rw [isStationaryPoint_iff]
    exact eq_of_nhds_neBot
      ((hxBar.continuousAt_comp hgrad_cont.continuousAt).neBot.mono (inf_le_inf_left _ hgrad_lim))
  · left
    rw [Filter.tendsto_atTop_atBot]
    intro M
    let s : Finset ℕ := Finset.range (N + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    let M₀ : ℝ := min M (s.inf' hs (fun k ↦ f (x k)))
    have hnot_lb : ¬ ∀ y ∈ Set.range (fun k ↦ f (x k)), M₀ ≤ y := fun h ↦ hbdd ⟨M₀, h⟩
    push Not at hnot_lb
    obtain ⟨_, ⟨k₀, rfl⟩, hk₀_lt⟩ := hnot_lb
    have hk₀_gt : N < k₀ := by
      by_contra hle
      push Not at hle
      have hge : M₀ ≤ f (x k₀) :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))
      linarith
    refine ⟨k₀, fun k hk ↦ ?_⟩
    exact (antitone_tail (a := fun i ↦ f (x i)) hanti hk₀_gt.le hk).trans
      (hk₀_lt.le.trans (min_le_left _ _))

end AbstractLinesearchConvergence

/-! ### Proposition 3.7: Global convergence under the KL property -/

section KLConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma absilKL_desingularizer_props {η : ℝ} {ψ : ℝ → ℝ} (hη : 0 < η)
    (hψ_pos : ∀ s ∈ Set.Ioo 0 η, 0 < ψ s) (hψ_mono : MonotoneOn ψ (Set.Ioo 0 η))
    (hψ_int : IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ioo 0 η) volume) :
    let Φ : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioo 0 t, (ψ s)⁻¹
    (∀ t, 0 < t → t ≤ η → 0 ≤ Φ t) ∧
      (∀ {a b : ℝ}, 0 < b → b ≤ a → a < η → (a - b) / ψ a ≤ Φ a - Φ b) ∧
      Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro Φ
  refine ⟨fun t _ htη ↦ setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      (inv_pos.2 (hψ_pos s ⟨hs.1, hs.2.trans_le htη⟩)).le, ?_, ?_⟩
  · intro a b hb hba haη
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) b) (Set.Ico b a) :=
      Set.disjoint_left.2 fun _ hs1 hs2 ↦ not_le_of_gt hs1.2 hs2.1
    have hsub1 : Set.Ioo (0 : ℝ) b ⊆ Set.Ioo 0 η :=
      fun s hs ↦ ⟨hs.1, hs.2.trans_le (hba.trans haη.le)⟩
    have hsub2 : Set.Ico b a ⊆ Set.Ioo 0 η := fun s hs ↦ ⟨hb.trans_le hs.1, hs.2.trans haη⟩
    have hint1 : IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ioo 0 b) volume := hψ_int.mono_set hsub1
    have hint2 : IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ico b a) volume := hψ_int.mono_set hsub2
    have hadd : Φ a = Φ b + ∫ s in Set.Ico b a, (ψ s)⁻¹ := by
      dsimp [Φ]
      rw [← Set.Ioo_union_Ico_eq_Ioo hb hba, setIntegral_union hdisj measurableSet_Ico hint1 hint2]
    have hmono_int : ∫ _s in Set.Ico b a, (ψ a)⁻¹ ≤ ∫ s in Set.Ico b a, (ψ s)⁻¹ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne)) hint2
        measurableSet_Ico fun s hs ↦ inv_anti₀ (hψ_pos s (hsub2 hs))
          (hψ_mono (hsub2 hs) ⟨hb.trans_le hba, haη⟩ hs.2.le)
    have hconst_int : ∫ _s in Set.Ico b a, (ψ a)⁻¹ = (a - b) / ψ a := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (sub_nonneg.2 hba), div_eq_mul_inv]
    linarith
  · let μ : Measure ℝ := volume.restrict (Set.Ioo 0 η)
    let F : ℝ → ℝ → ℝ := fun t ↦ Set.indicator (Set.Ioo 0 t) (fun s ↦ (ψ s)⁻¹)
    have h_dct : Tendsto (fun t ↦ ∫ s, F t s ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _s, (0 : ℝ) ∂μ)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s ↦ (ψ s)⁻¹)
        ?_ ?_ hψ_int ?_
      · filter_upwards [Ioo_mem_nhdsGT hη] with t _
        exact hψ_int.aestronglyMeasurable.indicator measurableSet_Ioo
      · filter_upwards [Ioo_mem_nhdsGT hη] with t _
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp [F]
        by_cases hst : s ∈ Set.Ioo 0 t
        · rw [Set.indicator_of_mem hst]
          exact le_of_eq (abs_of_nonneg (inv_pos.2 (hψ_pos s hs)).le)
        · rw [Set.indicator_of_notMem hst, abs_zero]
          exact (inv_pos.2 (hψ_pos s hs)).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
        dsimp [F]
        rw [Set.indicator_of_notMem
          (fun (hmem : s ∈ Set.Ioo 0 t) ↦ not_lt_of_ge hmem.2.le ht.2)]
    rw [integral_zero] at h_dct
    refine h_dct.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    dsimp [F, Φ, μ]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.Ioo_inter_Ioo, max_self, min_eq_left ht.2.le]

/-- Proposition `\ref{general convergence under KL}` (`main.tex:547–560`, Absil et al. 2005
Theorem 3.4): if `f` is continuous and satisfies the Absil-type KL property at an accumulation
point `xBar` of `x`, and `x` satisfies the primary descent condition (H1) and complementary
descent condition (H2) eventually, then `x k → xBar`. -/
theorem tendsto_of_absilKLAt_of_descent {f : E → ℝ} {x : ℕ → E} {xBar : E} {σ : ℝ}
    (hf : Continuous f) (hσ : 0 < σ)
    (hH1 : ∃ N₁ : ℕ, ∀ k ≥ N₁,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∃ N₂ : ℕ, ∀ k ≥ N₂, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hcluster : MapClusterPt xBar atTop x) (hkl : AbsilKLAt f xBar) :
    Tendsto x atTop (𝓝 xBar) := by
  obtain ⟨N₁, hN₁⟩ := hH1
  obtain ⟨N₂, hN₂⟩ := hH2
  let N : ℕ := max N₁ N₂
  have hanti : ∀ k ≥ N₁, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have hnn : 0 ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ :=
      mul_nonneg (mul_nonneg hσ.le (norm_nonneg _)) (norm_nonneg _)
    linarith [hN₁ k hk]
  have hf_cluster : MapClusterPt (f xBar) atTop (fun k ↦ f (x k)) :=
    hcluster.continuousAt_comp hf.continuousAt
  obtain ⟨hf_ge, hf_lim⟩ := tendsto_of_antitone_tail_of_mapClusterPt hanti hf_cluster
  by_cases hhit : ∃ k ≥ N, f (x k) = f xBar
  · obtain ⟨k₀, hk₀N, hk₀_eq⟩ := hhit
    have hconst : ∀ m : ℕ, x (m + k₀) = x k₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hkmN₁ : N₁ ≤ m + k₀ := (le_max_left N₁ N₂).trans (hk₀N.trans (Nat.le_add_left k₀ m))
        have hkmN₂ : N₂ ≤ m + k₀ := (le_max_right N₁ N₂).trans (hk₀N.trans (Nat.le_add_left k₀ m))
        have h1 : f (x (m + k₀)) = f xBar := le_antisymm
          ((antitone_tail (a := fun i ↦ f (x i)) hanti
            ((le_max_left N₁ N₂).trans hk₀N) (Nat.le_add_left k₀ m)).trans_eq hk₀_eq)
          (hf_ge (m + k₀) hkmN₁)
        have h2 : f (x (m + k₀ + 1)) = f xBar := by
          have hle := antitone_tail (a := fun i ↦ f (x i)) hanti
            ((le_max_left N₁ N₂).trans hk₀N) (Nat.le_add_left k₀ (m + 1))
          rw [show m + 1 + k₀ = m + k₀ + 1 by omega] at hle
          exact le_antisymm (hle.trans_eq hk₀_eq) (hf_ge (m + k₀ + 1) (hkmN₁.trans (Nat.le_succ _)))
        have hstep_eq : x (m + k₀ + 1) = x (m + k₀) := hN₂ (m + k₀) hkmN₂ (h2.trans h1.symm)
        rw [show m + 1 + k₀ = m + k₀ + 1 by omega, hstep_eq, ih]
    have hx_lim : Tendsto x atTop (𝓝 (x k₀)) :=
      (tendsto_add_atTop_iff_nat k₀).1 (tendsto_const_nhds.congr fun m ↦ (hconst m).symm)
    have heq : xBar = x k₀ := eq_of_nhds_neBot (hcluster.neBot.mono (inf_le_inf_left _ hx_lim))
    exact heq ▸ hx_lim
  · push Not at hhit
    have hf_gt : ∀ k ≥ N, f xBar < f (x k) := fun k hk ↦
      lt_of_le_of_ne (hf_ge k ((le_max_left N₁ N₂).trans hk)) (Ne.symm (hhit k hk))
    rcases absilKLAt_iff.1 hkl with ⟨η, U, ψ, hη, hU, hψ_pos, hψ_mono, hψ_int, hkl_ineq⟩
    let Φ : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioo 0 t, (ψ s)⁻¹
    obtain ⟨hΦ_nn, hΦ_sub, hΦ_lim⟩ := absilKL_desingularizer_props hη hψ_pos hψ_mono hψ_int
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
    have hΦ_small := hΦ_lim.eventually (Iio_mem_nhds (mul_pos hσ (half_pos hr_pos)))
    rw [eventually_nhdsWithin_iff] at hΦ_small
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.eventually_nhds_iff.1 hΦ_small
    let η' : ℝ := min η η₁
    have hη'_pos : 0 < η' := lt_min hη hη₁_pos
    have hΦ_lt : ∀ t ∈ Set.Ioo 0 η', σ⁻¹ * Φ t < r / 2 := fun t ht ↦ by
      have ht_dist : dist t 0 < η₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_right _ _)
      have := mul_lt_mul_of_pos_left (hη₁ ht_dist ht.1) (inv_pos.2 hσ)
      rwa [inv_mul_cancel_left₀ hσ.ne'] at this
    obtain ⟨N₃', hN₃'⟩ := eventually_atTop.1 (hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right
      (f xBar) hη'_pos)))
    let N₃ : ℕ := max N N₃'
    obtain ⟨k₀, hk₀_ge, hk₀_ball⟩ := Filter.frequently_atTop.1
      ((mapClusterPt_iff_frequently.1 hcluster) _ (Metric.ball_mem_nhds xBar (half_pos hr_pos))) N₃
    rw [Metric.mem_ball, dist_eq_norm] at hk₀_ball
    have hk₀_N : N ≤ k₀ := (le_max_left N N₃').trans hk₀_ge
    have hfk_mem : ∀ m : ℕ, f (x (m + k₀)) - f xBar ∈ Set.Ioo 0 η' := fun m ↦ by
      have hgeN : N ≤ m + k₀ := hk₀_N.trans (Nat.le_add_left k₀ m)
      have hgeN3' : N₃' ≤ m + k₀ :=
        ((le_max_right N N₃').trans hk₀_ge).trans (Nat.le_add_left k₀ m)
      exact ⟨sub_pos.2 (hf_gt (m + k₀) hgeN), sub_lt_iff_lt_add'.2 (hN₃' (m + k₀) hgeN3')⟩
    have hΦk₀_lt : σ⁻¹ * Φ (f (x k₀) - f xBar) < r / 2 :=
      hΦ_lt _ (by simpa using hfk_mem 0)
    have hind : ∀ m : ℕ,
        ‖x (m + k₀) - xBar‖ + σ⁻¹ * Φ (f (x (m + k₀)) - f xBar) ≤
          ‖x k₀ - xBar‖ + σ⁻¹ * Φ (f (x k₀) - f xBar) ∧
        ∑ j ∈ Finset.range m, ‖x (j + k₀ + 1) - x (j + k₀)‖ ≤
          σ⁻¹ * (Φ (f (x k₀) - f xBar) - Φ (f (x (m + k₀)) - f xBar)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have ha_mem : f (x (m + k₀)) - f xBar ∈ Set.Ioo 0 η' := hfk_mem m
        have hb_mem : f (x (m + k₀ + 1)) - f xBar ∈ Set.Ioo 0 η' := by
          simpa [Nat.add_assoc, Nat.add_comm] using hfk_mem (m + 1)
        have ha_lt_η : f (x (m + k₀)) - f xBar < η := ha_mem.2.trans_le (min_le_left _ _)
        have hΦm_nn : 0 ≤ Φ (f (x (m + k₀)) - f xBar) := hΦ_nn _ ha_mem.1 ha_lt_η.le
        have hxm_lt_r : ‖x (m + k₀) - xBar‖ < r := by
          have h1 : ‖x (m + k₀) - xBar‖ ≤
              ‖x (m + k₀) - xBar‖ + σ⁻¹ * Φ (f (x (m + k₀)) - f xBar) := by
            linarith [mul_nonneg (inv_pos.2 hσ).le hΦm_nn]
          linarith [ih.1]
        have hxm_U : x (m + k₀) ∈ U := hr_sub (by rwa [Metric.mem_ball, dist_eq_norm])
        have hkmN₁ : N₁ ≤ m + k₀ :=
          (le_max_left N₁ N₂).trans (hk₀_N.trans (Nat.le_add_left k₀ m))
        have hkl_m : ψ (f (x (m + k₀)) - f xBar) ≤ ‖∇ f (x (m + k₀))‖ :=
          hkl_ineq (x (m + k₀)) hxm_U (sub_pos.1 ha_mem.1) (sub_lt_iff_lt_add'.1 ha_lt_η)
        have hψm_pos : 0 < ψ (f (x (m + k₀)) - f xBar) := hψ_pos _ ⟨ha_mem.1, ha_lt_η⟩
        have hH1_m : σ * ψ (f (x (m + k₀)) - f xBar) * ‖x (m + k₀ + 1) - x (m + k₀)‖ ≤
            (f (x (m + k₀)) - f xBar) - (f (x (m + k₀ + 1)) - f xBar) := by
          have h1 := hN₁ (m + k₀) hkmN₁
          have h2 : σ * ψ (f (x (m + k₀)) - f xBar) * ‖x (m + k₀ + 1) - x (m + k₀)‖ ≤
              σ * ‖∇ f (x (m + k₀))‖ * ‖x (m + k₀ + 1) - x (m + k₀)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkl_m hσ.le) (norm_nonneg _)
          linarith
        have hstep_m : ‖x (m + k₀ + 1) - x (m + k₀)‖ ≤
            σ⁻¹ * (Φ (f (x (m + k₀)) - f xBar) - Φ (f (x (m + k₀ + 1)) - f xBar)) := by
          have hdiv : ‖x (m + k₀ + 1) - x (m + k₀)‖ ≤
              σ⁻¹ * (((f (x (m + k₀)) - f xBar) - (f (x (m + k₀ + 1)) - f xBar)) /
                ψ (f (x (m + k₀)) - f xBar)) := by
            have hle := (le_div_iff₀' (mul_pos hσ hψm_pos)).2 hH1_m
            have heq : ((f (x (m + k₀)) - f xBar) - (f (x (m + k₀ + 1)) - f xBar)) /
                (σ * ψ (f (x (m + k₀)) - f xBar)) =
                σ⁻¹ * (((f (x (m + k₀)) - f xBar) - (f (x (m + k₀ + 1)) - f xBar)) /
                  ψ (f (x (m + k₀)) - f xBar)) := by
              field_simp [hσ.ne', hψm_pos.ne']
            linarith
          have hba : f (x (m + k₀ + 1)) - f xBar ≤ f (x (m + k₀)) - f xBar := by
            linarith [hanti (m + k₀) hkmN₁]
          exact hdiv.trans (mul_le_mul_of_nonneg_left
            (hΦ_sub hb_mem.1 hba ha_lt_η) (inv_pos.2 hσ).le)
        constructor
        · have htri : ‖x (m + k₀ + 1) - xBar‖ ≤
              ‖x (m + k₀) - xBar‖ + ‖x (m + k₀ + 1) - x (m + k₀)‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (x (m + k₀) - xBar) (x (m + k₀ + 1) - x (m + k₀))
          rw [show m + 1 + k₀ = m + k₀ + 1 by omega]
          linarith [ih.1]
        · rw [Finset.sum_range_succ, show m + 1 + k₀ = m + k₀ + 1 by omega]
          linarith [ih.2]
    have hsum_shift : Summable (fun j : ℕ ↦ ‖x (j + k₀ + 1) - x (j + k₀)‖) := by
      refine summable_of_sum_range_le (c := σ⁻¹ * Φ (f (x k₀) - f xBar))
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hm_mem := hfk_mem m
      have hΦm_nn : 0 ≤ Φ (f (x (m + k₀)) - f xBar) :=
        hΦ_nn _ hm_mem.1 (hm_mem.2.trans_le (min_le_left _ _)).le
      have hsub : Φ (f (x k₀) - f xBar) - Φ (f (x (m + k₀)) - f xBar) ≤
          Φ (f (x k₀) - f xBar) := by linarith
      exact (hind m).2.trans (mul_le_mul_of_nonneg_left hsub (inv_pos.2 hσ).le)
    have hsum_step : Summable (fun k : ℕ ↦ ‖x (k + 1) - x k‖) :=
      (summable_nat_add_iff k₀).1 hsum_shift
    have hsum_dist : Summable (fun k : ℕ ↦ dist (x k) (x (k + 1))) :=
      hsum_step.congr fun k ↦ by rw [dist_comm, dist_eq_norm]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
    have heq : xBar = y := eq_of_nhds_neBot (hcluster.neBot.mono (inf_le_inf_left _ hy))
    exact heq ▸ hy

/-- Power-KL telescoping step estimate `\eqref{kl induction}` and finite-length bound
`\eqref{sum series cauchy}` (`main.tex:562–570`): under (H1), (H2), continuity of `f`, and
`AbsilPowerKLAt f xBar M q` at a cluster point `xBar` of `x`, we get `x k → xBar`,
`∑ ‖x (k + 1) - x k‖ < ∞`, and eventually
`‖x (k + 1) - x k‖ ≤ (1 / (σ * M * (1 - q))) *`
`((f (x k) - f xBar) ^ (1 - q) - (f (x (k + 1)) - f xBar) ^ (1 - q))`. -/
theorem powerKL_step_le_sub_rpow {f : E → ℝ} {x : ℕ → E} {xBar : E} {σ M q : ℝ}
    (hf : Continuous f) (hσ : 0 < σ)
    (hH1 : ∃ N₁ : ℕ, ∀ k ≥ N₁,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∃ N₂ : ℕ, ∀ k ≥ N₂, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hcluster : MapClusterPt xBar atTop x) (hkl : AbsilPowerKLAt f xBar M q) :
    Tendsto x atTop (𝓝 xBar) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ k₁ : ℕ, ∀ k ≥ k₁,
        ‖x (k + 1) - x k‖ ≤ (1 / (σ * M * (1 - q))) *
          ((f (x k) - f xBar) ^ (1 - q) - (f (x (k + 1)) - f xBar) ^ (1 - q)) := by
  have hx_lim : Tendsto x atTop (𝓝 xBar) :=
    tendsto_of_absilKLAt_of_descent hf hσ hH1 hH2 hcluster hkl.absilKLAt
  obtain ⟨N₁, hN₁⟩ := hH1
  obtain ⟨N₂, hN₂⟩ := hH2
  rcases absilPowerKLAt_iff.1 hkl with ⟨hM, hq0, hq1, η, U, hη, hU, hkl_ineq⟩
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hanti : ∀ k ≥ N₁, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    have hnn : 0 ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ :=
      mul_nonneg (mul_nonneg hσ.le (norm_nonneg _)) (norm_nonneg _)
    linarith [hN₁ k hk]
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf.continuousAt.tendsto).comp hx_lim
  have hf_ge : ∀ k ≥ N₁, f xBar ≤ f (x k) :=
    (tendsto_of_antitone_tail_of_mapClusterPt hanti (hcluster.continuousAt_comp hf.continuousAt)).1
  obtain ⟨NU, hNU⟩ := eventually_atTop.1 (hx_lim.eventually hU)
  obtain ⟨Nη, hNη⟩ := eventually_atTop.1
    (hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hη)))
  let k₁ : ℕ := max (max N₁ N₂) (max NU Nη)
  have hstep : ∀ k ≥ k₁, ‖x (k + 1) - x k‖ ≤ (1 / (σ * M * (1 - q))) *
      ((f (x k) - f xBar) ^ (1 - q) - (f (x (k + 1)) - f xBar) ^ (1 - q)) := by
    intro k hk
    have hkN₁ : N₁ ≤ k := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hk
    have hkN₂ : N₂ ≤ k := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hk
    have hkU : x k ∈ U := hNU k (((le_max_left NU Nη).trans (le_max_right _ _)).trans hk)
    have hkη : f (x k) < f xBar + η :=
      hNη k (((le_max_right NU Nη).trans (le_max_right _ _)).trans hk)
    let a : ℝ := f (x k) - f xBar
    let b : ℝ := f (x (k + 1)) - f xBar
    have ha_nn : 0 ≤ a := sub_nonneg.2 (hf_ge k hkN₁)
    have hb_nn : 0 ≤ b := sub_nonneg.2 (hf_ge (k + 1) (hkN₁.trans (Nat.le_succ k)))
    have hba : b ≤ a := sub_le_sub_right (hanti k hkN₁) (f xBar)
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hb0 : b = 0 := le_antisymm (by linarith) hb_nn
      have hfeq : f (x (k + 1)) = f (x k) := by dsimp [a, b] at ha0 hb0; linarith
      rw [show x (k + 1) - x k = 0 from sub_eq_zero.2 (hN₂ k hkN₂ hfeq), norm_zero]
      have ha_rpow : (f (x k) - f xBar) ^ (1 - q) = 0 := by
        change a ^ (1 - q) = 0
        rw [← ha0, Real.zero_rpow h1q.ne']
      have hb_rpow : (f (x (k + 1)) - f xBar) ^ (1 - q) = 0 := by
        change b ^ (1 - q) = 0
        rw [hb0, Real.zero_rpow h1q.ne']
      rw [ha_rpow, hb_rpow, sub_self, mul_zero]
    · have hkl_k : M * a ^ q ≤ ‖∇ f (x k)‖ :=
        hkl_ineq (x k) hkU (sub_pos.1 ha_pos) hkη
      have hH1_k : σ * (M * a ^ q) * ‖x (k + 1) - x k‖ ≤ a - b := by
        have h1 := hN₁ k hkN₁
        have h2 : σ * (M * a ^ q) * ‖x (k + 1) - x k‖ ≤
            σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkl_k hσ.le) (norm_nonneg _)
        dsimp [a, b]
        linarith
      have hrpow_mvt : (1 - q) * a ^ (-q) * (a - b) ≤ a ^ (1 - q) - b ^ (1 - q) := by
        rcases eq_or_lt_of_le hba with hEq | hlt
        · rw [hEq, sub_self, mul_zero, sub_self]
        · have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (1 - q)) (Set.Icc b a) :=
            (Real.continuous_rpow_const h1q.le).continuousOn
          have hderiv : ∀ s ∈ Set.Ioo b a,
              HasDerivAt (fun t : ℝ ↦ t ^ (1 - q)) ((1 - q) * s ^ (-q)) s := by
            intro s hs
            have hs_pos : 0 < s := hb_nn.trans_lt hs.1
            simpa [show (1 - q) - 1 = -q by ring] using
              Real.hasDerivAt_rpow_const (x := s) (p := 1 - q) (Or.inl hs_pos.ne')
          obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (1 - q))
            (fun s ↦ (1 - q) * s ^ (-q)) hlt hcont hderiv
          have hc_pos : 0 < c := hb_nn.trans_lt hc_mem.1
          have hab_pos : 0 < a - b := sub_pos.2 hlt
          have hslope : a ^ (1 - q) - b ^ (1 - q) = (1 - q) * c ^ (-q) * (a - b) := by
            rw [eq_div_iff hab_pos.ne'] at hc_eq
            linarith
          have hc_le : a ^ (-q) ≤ c ^ (-q) := by
            rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hc_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos q)
              (Real.rpow_le_rpow hc_pos.le hc_mem.2.le hq0.le)
          rw [hslope]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc_le h1q.le) hab_pos.le
      have hdenom : 0 < σ * M * (1 - q) := mul_pos (mul_pos hσ hM) h1q
      have h1 : σ * M * (1 - q) * ‖x (k + 1) - x k‖ ≤ (1 - q) * a ^ (-q) * (a - b) := by
        have hmul :=
          mul_le_mul_of_nonneg_left hH1_k (mul_pos h1q (Real.rpow_pos_of_pos ha_pos (-q))).le
        have hcancel : (1 - q) * a ^ (-q) * (σ * (M * a ^ q) * ‖x (k + 1) - x k‖) =
            σ * M * (1 - q) * ‖x (k + 1) - x k‖ := by
          have hinv : a ^ (-q) * a ^ q = 1 := by
            rw [← Real.rpow_add ha_pos, neg_add_cancel, Real.rpow_zero]
          calc (1 - q) * a ^ (-q) * (σ * (M * a ^ q) * ‖x (k + 1) - x k‖)
              = σ * M * (1 - q) * (a ^ (-q) * a ^ q) * ‖x (k + 1) - x k‖ := by ring
            _ = σ * M * (1 - q) * ‖x (k + 1) - x k‖ := by rw [hinv, mul_one]
        linarith
      have h2 : σ * M * (1 - q) * ‖x (k + 1) - x k‖ ≤ a ^ (1 - q) - b ^ (1 - q) :=
        h1.trans hrpow_mvt
      rw [one_div_mul_eq_div, le_div_iff₀ hdenom]
      linarith
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
    refine summable_of_nonneg_le_sub_succ (N := k₁)
      (g := fun k ↦ (1 / (σ * M * (1 - q))) * (f (x k) - f xBar) ^ (1 - q))
      (fun _ ↦ norm_nonneg _)
      ⟨0, fun k hk ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (sub_nonneg.2 (hf_ge k
          (((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hk))) _)⟩
      (fun k hk ↦ by linarith [hstep k hk])
  exact ⟨hx_lim, hsum, k₁, hstep⟩

end KLConvergence

/-! ### Lemma 3.8 (erratum counterexample + repaired versions) and Theorem 3.9 -/

section ConvergenceRates

/-- Counterexample to the printed sign/index typo in Lemma `\ref{lemma KL}` (`main.tex:578`):
(1) the geometric sequence `s k = (1 / 2) ^ k` is nonnegative and converges to `0`, yet fails
`s k ^ α ≤ β * (s k - s (k - 1))` for all `α > 0`, `β > 0`, and `k ≥ 1`;
(2) any nonnegative sequence converging to `0` that eventually satisfies
`s k ^ α ≤ β * (s k - s (k - 1))` for `α, β > 0` must be eventually identically `0`. -/
theorem lemma_KL_sign_typo_counterexample :
    (let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k;
      (∀ k, 0 ≤ s k) ∧ Tendsto s atTop (𝓝 0) ∧
        ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → ∀ k ≥ 1, ¬ (s k ^ α ≤ β * (s k - s (k - 1)))) ∧
      (∀ (s : ℕ → ℝ) (α β : ℝ), 0 < α → 0 < β → (∀ k, 0 ≤ s k) → Tendsto s atTop (𝓝 0) →
        (∀ᶠ k in atTop, s k ^ α ≤ β * (s k - s (k - 1))) → ∀ᶠ k in atTop, s k = 0) := by
  constructor
  · refine ⟨fun k ↦ by positivity,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      fun α _ β hβ k hk hle ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change ((1 / 2 : ℝ) ^ (m + 1)) ^ α ≤ β * ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ m) at hle
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hsub : (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ m < 0 := by
      rw [pow_succ]; linarith
    have hrhs_neg : β * ((1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ m) < 0 :=
      mul_neg_of_pos_of_neg hβ hsub
    have hlhs_pos : 0 < ((1 / 2 : ℝ) ^ (m + 1)) ^ α :=
      Real.rpow_pos_of_pos (pow_pos (by norm_num) (m + 1)) α
    linarith
  · intro s α β hα hβ hs_nn hs_lim hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let N₀ : ℕ := max N 1
    have hmono : ∀ k ≥ N₀ - 1, s k ≤ s (k + 1) := fun k hk ↦ by
      have h := hN (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h
      have hlhs_nn : 0 ≤ s (k + 1) ^ α := Real.rpow_nonneg (hs_nn (k + 1)) α
      have hdiff_nn : 0 ≤ s (k + 1) - s k := by nlinarith
      linarith
    have hmono_ge : ∀ {j k : ℕ}, N₀ - 1 ≤ j → j ≤ k → s j ≤ s k := by
      intro j k hj hjk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hstep := hmono (j + d) (hj.trans (Nat.le_add_right j d))
        rw [show j + (d + 1) = j + d + 1 by omega]
        exact (ih (Nat.le_add_right j d)).trans hstep
    refine eventually_atTop.2 ⟨N₀, fun k hk ↦ le_antisymm (ge_of_tendsto hs_lim
      (eventually_atTop.2 ⟨k, fun j hjk ↦ hmono_ge (by omega) hjk⟩)) (hs_nn k)⟩

/-- Repaired Lemma `\ref{lemma KL}`(i) (`main.tex:575–582`, linear case `α ∈ (0, 1]`): if `s` is
nonnegative, converges to `0`, and eventually satisfies `s k ^ α ≤ β * (s k - s (k + 1))` with
`0 < α ≤ 1` and `β > 0`, then `s (k + 1) ≤ (1 - 1 / β) * s k` eventually and `s` converges
R-linearly to `0`. -/
theorem lemma_KL_repaired_linear {s : ℕ → ℝ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hs_nn : ∀ k, 0 ≤ s k) (hs_lim : Tendsto s atTop (𝓝 0))
    (hrec : ∃ N : ℕ, ∀ k ≥ N, s k ^ α ≤ β * (s k - s (k + 1))) :
    (∀ᶠ k in atTop, s (k + 1) ≤ (1 - 1 / β) * s k) ∧ Optimization.ConvergesRLinearlyTo s 0 := by
  obtain ⟨N, hN⟩ := hrec
  have hanti : ∀ k ≥ N, s (k + 1) ≤ s k := fun k hk ↦ by
    have hnn : 0 ≤ s k ^ α := Real.rpow_nonneg (hs_nn k) α
    have h := hN k hk
    nlinarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hs_lim.eventually (Iic_mem_nhds zero_lt_one))
  refine ⟨eventually_atTop.2 ⟨max N N₁, fun k hk ↦ ?_⟩,
    Optimization.convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc ⟨hα0, hα1⟩ hβ
      (fun k _ ↦ hs_nn k) hanti hs_lim (fun k hk _ ↦ hN k hk)⟩
  have hkN : N ≤ k := (le_max_left N N₁).trans hk
  have hkN₁ : N₁ ≤ k := (le_max_right N N₁).trans hk
  rcases eq_or_lt_of_le (hs_nn k) with h0 | hpos
  · have h0' : s (k + 1) = 0 := le_antisymm (by linarith [hanti k hkN]) (hs_nn (k + 1))
    rw [← h0, h0', mul_zero]
  · have hrpow : s k ≤ s k ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos (hN₁ k hkN₁) hα1
    have hdiff : (1 / β) * s k ≤ s k - s (k + 1) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hβ, mul_comm]
      exact hrpow.trans (hN k hkN)
    linarith

/-- Repaired Lemma `\ref{lemma KL}`(ii) (`main.tex:575–587`, sublinear case `α > 1`): if `s` is
nonnegative and eventually satisfies `s k ^ α ≤ β * (s k - s (k + 1))` with `α > 1` and `β > 0`,
then there exists `ϱ > 0` such that `s k ≤ ϱ * (k : ℝ) ^ (-(1 / (α - 1)))` eventually (which in
particular implies `s k → 0`). -/
theorem lemma_KL_repaired_sublinear {s : ℕ → ℝ} {α β : ℝ} (hα : 1 < α) (hβ : 0 < β)
    (hs_nn : ∀ k, 0 ≤ s k)
    (hrec : ∃ N : ℕ, ∀ k ≥ N, s k ^ α ≤ β * (s k - s (k + 1))) :
    ∃ ϱ > 0, ∀ᶠ k : ℕ in atTop, s k ≤ ϱ * (k : ℝ) ^ (-(1 / (α - 1))) := by
  obtain ⟨N, hN⟩ := hrec
  have hanti : ∀ k ≥ N, s (k + 1) ≤ s k := fun k hk ↦ by
    have hnn : 0 ≤ s k ^ α := Real.rpow_nonneg (hs_nn k) α
    have h := hN k hk
    nlinarith
  have hϱ_pos : 0 < ((α - 1) / (2 * β)) ^ (-(1 / (α - 1))) :=
    Real.rpow_pos_of_pos (div_pos (sub_pos.2 hα) (mul_pos two_pos hβ)) _
  refine ⟨((α - 1) / (2 * β)) ^ (-(1 / (α - 1))), hϱ_pos, eventually_atTop.2 ⟨max (2 * N) 1, ?_⟩⟩
  exact Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one hα hβ
    (fun k _ ↦ hs_nn k) hanti (fun k hk _ ↦ hN k hk)

/-- Theorem `\ref{general rate}` (`main.tex:592–651`): for a continuous objective `f` satisfying
the power-type KL property `AbsilPowerKLAt f xBar M q` at an accumulation point `xBar` of a
sequence `x` with `x (k + 1) ≠ x k`, stepsizes bounded away from `0`, and eventual descent and
gradient-error estimates `\eqref{two conditions}`, `x` converges R-linearly to `xBar` when
`q ≤ 1 / 2`, and satisfies `‖x k - xBar‖ ≤ ϱ * k ^ (-((1 - q) / (2 * q - 1)))` eventually for
some `ϱ > 0` when `1 / 2 < q`. -/
theorem general_rate_of_powerKL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : ℕ → E} {t : ℕ → ℝ} {xBar : E} {β c M q : ℝ}
    (hf : Continuous f) (hβ : 0 < β) (hc : 0 < c)
    (ht_bdd : ∃ tBar > 0, ∀ k, tBar ≤ t k) (hx_ne : ∀ k, x (k + 1) ≠ x k)
    (h1 : ∃ N₁ : ℕ, ∀ k ≥ N₁, (β / t k) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (h2 : ∃ N₂ : ℕ, ∀ k ≥ N₂, ‖∇ f (x k)‖ ≤ (c / t k) * ‖x (k + 1) - x k‖)
    (hcluster : MapClusterPt xBar atTop x) (hkl : AbsilPowerKLAt f xBar M q) :
    (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo x xBar) ∧
      (1 / 2 < q → ∃ ϱ > 0, ∀ᶠ k : ℕ in atTop,
        ‖x k - xBar‖ ≤ ϱ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  obtain ⟨tBar, htBar, ht_ge⟩ := ht_bdd
  have ht_pos : ∀ k, 0 < t k := fun k ↦ htBar.trans_le (ht_ge k)
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  let σ : ℝ := β / c
  have hσ : 0 < σ := div_pos hβ hc
  have hH1 : ∃ N : ℕ, ∀ k ≥ N,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := by
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1k := hN₁ k ((le_max_left N₁ N₂).trans hk)
    have h2k := hN₂ k ((le_max_right N₁ N₂).trans hk)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2k hσ.le) (norm_nonneg (x (k + 1) - x k))
    have hsimp : σ * ((c / t k) * ‖x (k + 1) - x k‖) * ‖x (k + 1) - x k‖ =
        (β / t k) * ‖x (k + 1) - x k‖ ^ 2 := by
      dsimp [σ]
      field_simp [hc.ne', (ht_pos k).ne']
    linarith
  have hH2 : ∃ N : ℕ, ∀ k ≥ N, f (x (k + 1)) = f (x k) → x (k + 1) = x k := by
    refine ⟨N₁, fun k hk hfeq ↦ ?_⟩
    have h1k := hN₁ k hk
    rw [hfeq, sub_self] at h1k
    have hcoef_pos : 0 < β / t k := div_pos hβ (ht_pos k)
    have hsq0 : ‖x (k + 1) - x k‖ ^ 2 ≤ 0 := by nlinarith
    have heq0 : ‖x (k + 1) - x k‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 heq0))
  obtain ⟨hx_lim, hsum, k₁, hk₁⟩ :=
    powerKL_step_le_sub_rpow hf hσ hH1 hH2 hcluster hkl
  rcases absilPowerKLAt_iff.1 hkl with ⟨hM, hq0, hq1, η, U, hη, hU, hkl_ineq⟩
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hf_strict : ∀ k ≥ N₁, f (x (k + 1)) < f (x k) := fun k hk ↦ by
    have hpos : 0 < (β / t k) * ‖x (k + 1) - x k‖ ^ 2 :=
      mul_pos (div_pos hβ (ht_pos k)) (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (hx_ne k))))
    linarith [hN₁ k hk]
  have hf_ge : ∀ k ≥ N₁, f xBar ≤ f (x k) :=
    (tendsto_of_antitone_tail_of_mapClusterPt (fun k hk ↦ (hf_strict k hk).le)
      (hcluster.continuousAt_comp hf.continuousAt)).1
  have hf_gt : ∀ k ≥ N₁, f xBar < f (x k) := fun k hk ↦
    (hf_ge (k + 1) (hk.trans (Nat.le_succ k))).trans_lt (hf_strict k hk)
  let s : ℕ → ℝ := fun i ↦ ∑' k : ℕ, ‖x (k + i + 1) - x (k + i)‖
  have hs_nn : ∀ i : ℕ, 0 ≤ s i := fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  have hs_diff : ∀ i : ℕ, s i - s (i + 1) = ‖x (i + 1) - x i‖ := fun i ↦ by
    have hsi := (summable_nat_add_iff i).2 hsum
    have hsplit := hsi.tsum_eq_zero_add
    have hshift : (∑' k : ℕ, ‖x (k + 1 + i + 1) - x (k + 1 + i)‖) = s (i + 1) := by
      dsimp [s]; congr 1; ext k; rw [show k + 1 + i = k + (i + 1) by omega]
    dsimp [s] at hsplit ⊢; rw [Nat.zero_add, hshift] at hsplit; linarith
  have hx_le_s : ∀ i : ℕ, ‖x i - xBar‖ ≤ s i := fun i ↦ by
    have hsi := (summable_nat_add_iff i).2 hsum
    have hlim_dist : Tendsto (fun p : ℕ ↦ ‖x (p + i) - x i‖) atTop (𝓝 ‖xBar - x i‖) :=
      (((tendsto_add_atTop_iff_nat i).2 hx_lim).sub tendsto_const_nhds).norm
    have hle_p : ∀ p : ℕ, ‖x (p + i) - x i‖ ≤ s i := fun p ↦ by
      have hpath : ‖x (p + i) - x i‖ ≤ ∑ k ∈ Finset.range p, ‖x (k + i + 1) - x (k + i)‖ := by
        have h1 := norm_sub_le_sum_Ico x (Nat.le_add_left i p)
        have h2 : ∑ j ∈ Finset.Ico i (p + i), ‖x (j + 1) - x j‖ =
            ∑ k ∈ Finset.range p, ‖x (k + i + 1) - x (k + i)‖ := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm i k]
        linarith
      exact hpath.trans (hsi.sum_le_tsum (Finset.range p) fun k _ ↦ norm_nonneg _)
    rw [norm_sub_rev]
    exact le_of_tendsto hlim_dist (Eventually.of_forall hle_p)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ‖x (k + 1) - x k‖)).sub
      hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun i ↦ ?_
    have hsplit := hsum.sum_add_tsum_nat_add i
    dsimp [s]; linarith
  have hs_le_rpow : ∀ i ≥ max k₁ N₁,
      s i ≤ (1 / (σ * M * (1 - q))) * (f (x i) - f xBar) ^ (1 - q) := by
    intro i hi
    have hik₁ : k₁ ≤ i := (le_max_left k₁ N₁).trans hi
    have hiN₁ : N₁ ≤ i := (le_max_right k₁ N₁).trans hi
    have hsi := (summable_nat_add_iff i).2 hsum
    refine le_of_tendsto hsi.hasSum.tendsto_sum_nat (Eventually.of_forall fun p ↦ ?_)
    have htele : ∑ k ∈ Finset.range p, ‖x (k + i + 1) - x (k + i)‖ ≤
        (1 / (σ * M * (1 - q))) *
          ((f (x i) - f xBar) ^ (1 - q) - (f (x (p + i)) - f xBar) ^ (1 - q)) := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ]
        have hk := hk₁ (p + i) (hik₁.trans (Nat.le_add_left i p))
        rw [show p + 1 + i = p + i + 1 by omega]; linarith
    have hnn : 0 ≤ (f (x (p + i)) - f xBar) ^ (1 - q) :=
      Real.rpow_nonneg (sub_nonneg.2 (hf_ge (p + i) (hiN₁.trans (Nat.le_add_left i p)))) _
    have hcoef_nn : 0 ≤ 1 / (σ * M * (1 - q)) := by positivity
    nlinarith
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf.continuousAt.tendsto).comp hx_lim
  obtain ⟨NU, hNU⟩ := eventually_atTop.1 (hx_lim.eventually hU)
  obtain ⟨Nη, hNη⟩ := eventually_atTop.1
    (hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hη)))
  let k₂ : ℕ := max (max k₁ N₁) (max N₂ (max NU Nη))
  let α : ℝ := q / (1 - q)
  have hα_pos : 0 < α := div_pos hq0 h1q
  let B : ℝ := (1 / (σ * M * (1 - q))) ^ α * (c / (M * tBar))
  have hB_pos : 0 < B :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) α) (div_pos hc (mul_pos hM htBar))
  have hs_rec : ∀ i ≥ k₂, s i ^ α ≤ B * (s i - s (i + 1)) := by
    intro i hi
    have hik₁N₁ : max k₁ N₁ ≤ i := (le_max_left _ _).trans hi
    have hiN₁ : N₁ ≤ i := (le_max_right k₁ N₁).trans hik₁N₁
    have hiN₂ : N₂ ≤ i := ((le_max_left N₂ _).trans (le_max_right _ _)).trans hi
    have hiU : x i ∈ U :=
      hNU i (((le_max_left NU Nη).trans (le_max_right N₂ _)).trans (le_max_right _ _) |>.trans hi)
    have hiη : f (x i) < f xBar + η :=
      hNη i (((le_max_right NU Nη).trans (le_max_right N₂ _)).trans (le_max_right _ _) |>.trans hi)
    have hkl_i : M * (f (x i) - f xBar) ^ q ≤ ‖∇ f (x i)‖ :=
      hkl_ineq (x i) hiU (hf_gt i hiN₁) hiη
    have hgrad_i : ‖∇ f (x i)‖ ≤ (c / tBar) * ‖x (i + 1) - x i‖ :=
      (hN₂ i hiN₂).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hc.le htBar (ht_ge i)) (norm_nonneg _))
    have hfq : (f (x i) - f xBar) ^ q ≤ (c / (M * tBar)) * ‖x (i + 1) - x i‖ := by
      have hmul := mul_le_mul_of_nonneg_left (hkl_i.trans hgrad_i) (inv_pos.2 hM).le
      have hlhs : M⁻¹ * (M * (f (x i) - f xBar) ^ q) = (f (x i) - f xBar) ^ q :=
        inv_mul_cancel_left₀ hM.ne' _
      have hrhs : M⁻¹ * ((c / tBar) * ‖x (i + 1) - x i‖) =
          (c / (M * tBar)) * ‖x (i + 1) - x i‖ := by field_simp [hM.ne', htBar.ne']
      linarith
    have hpow := Real.rpow_le_rpow (hs_nn i) (hs_le_rpow i hik₁N₁) hα_pos.le
    have hfi_nn : 0 ≤ f (x i) - f xBar := (sub_pos.2 (hf_gt i hiN₁)).le
    have hmul_rpow :
        ((1 / (σ * M * (1 - q))) * (f (x i) - f xBar) ^ (1 - q)) ^ α =
          (1 / (σ * M * (1 - q))) ^ α * (f (x i) - f xBar) ^ q := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hfi_nn _),
        ← Real.rpow_mul hfi_nn, show (1 - q) * α = q by dsimp [α]; field_simp [h1q.ne']]
    rw [hmul_rpow] at hpow
    rw [hs_diff i]
    calc s i ^ α ≤ (1 / (σ * M * (1 - q))) ^ α * (f (x i) - f xBar) ^ q := hpow
      _ ≤ (1 / (σ * M * (1 - q))) ^ α * ((c / (M * tBar)) * ‖x (i + 1) - x i‖) :=
        mul_le_mul_of_nonneg_left hfq (Real.rpow_nonneg (by positivity) _)
      _ = B * ‖x (i + 1) - x i‖ := by dsimp [B]; ring
  constructor
  · intro hq_half
    have hα_le : α ≤ 1 := by dsimp [α]; rw [div_le_one h1q]; linarith
    have hs_lin := (lemma_KL_repaired_linear hα_pos hα_le hB_pos hs_nn hs_lim ⟨k₂, hs_rec⟩).2
    rw [Optimization.convergesRLinearlyTo_iff_exists_norm_le] at hs_lin ⊢
    obtain ⟨μ, hμ, C, hC, k₀, hk₀⟩ := hs_lin
    refine ⟨μ, hμ, C, hC, k₀, fun k hk ↦ ?_⟩
    have hs_bd := hk₀ k hk
    rw [sub_zero, Real.norm_of_nonneg (hs_nn k)] at hs_bd
    exact (hx_le_s k).trans hs_bd
  · intro hq_gt
    have hα_gt : 1 < α := by dsimp [α]; rw [one_lt_div h1q]; linarith
    obtain ⟨ϱ, hϱ, hev⟩ := lemma_KL_repaired_sublinear hα_gt hB_pos hs_nn ⟨k₂, hs_rec⟩
    have hexp : 1 / (α - 1) = (1 - q) / (2 * q - 1) := by
      dsimp [α]
      have h2q : 2 * q - 1 ≠ 0 := by linarith
      field_simp [h1q.ne', h2q]
      ring
    refine ⟨ϱ, hϱ, ?_⟩
    filter_upwards [hev] with k hk
    rw [hexp] at hk
    exact (hx_le_s k).trans hk

end ConvergenceRates

end Papers.arxiv_2204_01806
