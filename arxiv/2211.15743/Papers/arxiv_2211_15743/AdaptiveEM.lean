module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Li, Ruoming Jin, Zhenming Liu, Bin
   Ren, Jing Gao, Zhi Liu, "Towards Reliable Item Sampling for Recommendation Evaluation",
   arXiv:2211.15743 (v3), https://arxiv.org/abs/2211.15743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15743.RankSamplingDefs
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Adaptive Item Sampling and Heterogeneous-Sample-Size EM

Formalization of Section 4 (`sec:adaptive`, Algorithm 1 `alg:adp`, sampling efficiency
`eq:ave_cost`), Appendix G (`sec:app_em`, heterogeneous-sample-size EM), and Appendix H
(`sec:adp_sampling`) from Li et al., bridged with `PaperLib.Optimization.SimplexMixture.Basic`
for global concavity, existence, KKT fixed-point optimality, and uniqueness of the MLE.

## Main declarations

- `adaptiveStopStage`, `adaptiveSampleSize`, `adaptiveSampleRank`: Algorithm 1 trace.
- `stageSamplingCost`, `stageSamplingCost_terminal`, `total_sampled_items_eq_stage_cost`,
  `sum_mul_stageSamplingCost_eq_total_items`: stage sampling cost and Abel identity.
- `adaptiveCondProb`, `adaptiveMixProb`, `adaptiveLogLik`, `emPosterior`, `emQ`, `emMStep`:
  heterogeneous-sample-size mixture-of-binomials EM objective and E/M-steps.
- `em_elbo_ineq`, `emMStep_maximizes_emQ`, `emMStep_maximizes_emQ_eq_iff`, `em_monotone_logLik`,
  `isProbDist_emMStep`: ELBO bound, M-step optimality, monotonic ascent, and simplex invariance.
- `concaveOn_adaptiveLogLik`, `exists_adaptiveMLE_isMaxOn`, `exists_adaptiveMLE_of_three_le`,
  `emMStep_eq_self_of_isMixtureKKT`, `isMixtureKKT_of_emMStep_eq_self_of_pos`,
  `existsUnique_adaptiveMLE_of_injective`, `adaptive_em_nonvacuous`:
  concavity, MLE existence, KKT/EM fixed-point characterization, uniqueness, and non-vacuity.

## Source correspondence

- `arXiv:2211.15743v3`, Section 4 (`sec:adaptive`, `arxiv_text/adaptive.tex`, Algorithm 1
  `alg:adp`, `MLE`, `upperbound`, `(eq:ave_cost)`), Appendix G (`sec:app_em`), and Appendix H
  (`sec:adp_sampling`) in `arxiv_text/appendix.tex`.
-/

public section

namespace Papers.arxiv_2211_15743

open ProbabilityTheory PaperLib

noncomputable section

section AdaptiveSamplingAlgorithm

/-- Adaptive stopping stage `t ≤ T` for Algorithm 1: the smallest stage `t < T` at which
sampled rank satisfies `rAtStage t ≠ 1`, or `T` if `rAtStage s = 1` for all `s < T`. -/
def adaptiveStopStage (rAtStage : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 =>
    let prev := adaptiveStopStage rAtStage T
    if prev < T then prev else if rAtStage T = 1 then T + 1 else T

/-- Base-case unfolding lemma for `adaptiveStopStage`. -/
@[simp] theorem adaptiveStopStage_zero (rAtStage : ℕ → ℕ) :
    adaptiveStopStage rAtStage 0 = 0 := (rfl)

/-- Recursive unfolding lemma for `adaptiveStopStage`. -/
theorem adaptiveStopStage_succ (rAtStage : ℕ → ℕ) (T : ℕ) :
    adaptiveStopStage rAtStage (T + 1) =
      let prev := adaptiveStopStage rAtStage T
      if prev < T then prev else if rAtStage T = 1 then T + 1 else T := (rfl)

/-- Terminal user sample size $n_u = n_0 \cdot 2^{t}$ produced by Algorithm 1. -/
def adaptiveSampleSize (rAtStage : ℕ → ℕ) (n₀ T : ℕ) : ℕ :=
  n₀ * 2 ^ (adaptiveStopStage rAtStage T)

/-- Unfolding lemma for `adaptiveSampleSize`. -/
theorem adaptiveSampleSize_def (rAtStage : ℕ → ℕ) (n₀ T : ℕ) :
    adaptiveSampleSize rAtStage n₀ T = n₀ * 2 ^ (adaptiveStopStage rAtStage T) := (rfl)

/-- Terminal sampled rank $r_u$ recorded by Algorithm 1 at the stopping stage. -/
def adaptiveSampleRank (rAtStage : ℕ → ℕ) (T : ℕ) : ℕ :=
  rAtStage (adaptiveStopStage rAtStage T)

/-- Unfolding lemma for `adaptiveSampleRank`. -/
theorem adaptiveSampleRank_def (rAtStage : ℕ → ℕ) (T : ℕ) :
    adaptiveSampleRank rAtStage T = rAtStage (adaptiveStopStage rAtStage T) := (rfl)

private theorem adaptiveStopStage_spec (rAtStage : ℕ → ℕ) :
    ∀ T : ℕ, adaptiveStopStage rAtStage T ≤ T ∧
      (adaptiveStopStage rAtStage T < T → rAtStage (adaptiveStopStage rAtStage T) ≠ 1) ∧
      ∀ s < adaptiveStopStage rAtStage T, rAtStage s = 1
  | 0 => by rw [adaptiveStopStage_zero]; exact ⟨le_rfl, fun h ↦ by omega, fun _ h ↦ by omega⟩
  | T + 1 => by
    obtain ⟨hle, hlt, hmin⟩ := adaptiveStopStage_spec rAtStage T
    rw [adaptiveStopStage_succ]; dsimp only; split_ifs with h1 h2
    · exact ⟨by omega, fun _ ↦ hlt h1, hmin⟩
    · refine ⟨le_rfl, fun h ↦ by omega, fun s hs ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs' | rfl
      · exact hmin s (by omega)
      · exact h2
    · exact ⟨by omega, fun _ ↦ h2, fun s hs ↦ hmin s (by omega)⟩

/-- The stopping stage of Algorithm 1 never exceeds the cap `T`. -/
theorem adaptiveStopStage_le (rAtStage : ℕ → ℕ) (T : ℕ) :
    adaptiveStopStage rAtStage T ≤ T := (adaptiveStopStage_spec rAtStage T).1

/-- Whenever Algorithm 1 stops strictly before `T`, the sampled rank is not `1`. -/
theorem adaptiveStopStage_lt_imp_ne_one (rAtStage : ℕ → ℕ) (T : ℕ)
    (hlt : adaptiveStopStage rAtStage T < T) :
    rAtStage (adaptiveStopStage rAtStage T) ≠ 1 :=
  (adaptiveStopStage_spec rAtStage T).2.1 hlt

/-- Every stage strictly prior to the stopping stage had sampled rank `1`. -/
theorem adaptiveStopStage_minimal (rAtStage : ℕ → ℕ) (T : ℕ) :
    ∀ s < adaptiveStopStage rAtStage T, rAtStage s = 1 :=
  (adaptiveStopStage_spec rAtStage T).2.2

/-- Algorithm 1 reaches stage `T` if and only if every prior stage has sampled rank `1`. -/
theorem adaptiveStopStage_eq_self_iff (rAtStage : ℕ → ℕ) (T : ℕ) :
    adaptiveStopStage rAtStage T = T ↔ ∀ s < T, rAtStage s = 1 := by
  constructor
  · intro heq s hs; rw [← heq] at hs; exact adaptiveStopStage_minimal rAtStage T s hs
  · intro hall; by_contra hne
    have hlt := lt_of_le_of_ne (adaptiveStopStage_le rAtStage T) hne
    exact adaptiveStopStage_lt_imp_ne_one rAtStage T hlt (hall _ hlt)

/-- The terminal sample size satisfies $n_u \le n_0 \cdot 2^T = n_{\max}$. -/
theorem adaptiveSampleSize_le (rAtStage : ℕ → ℕ) (n₀ T : ℕ) :
    adaptiveSampleSize rAtStage n₀ T ≤ n₀ * 2 ^ T := by
  rw [adaptiveSampleSize_def]
  exact Nat.mul_le_mul_left n₀
    (Nat.pow_le_pow_right (by decide) (adaptiveStopStage_le rAtStage T))

/-- If the terminal sampled rank is still `1`, Algorithm 1 reached the cap $n_{\max}$. -/
theorem adaptiveSampleRank_eq_one_imp (rAtStage : ℕ → ℕ) (n₀ T : ℕ)
    (h1 : adaptiveSampleRank rAtStage T = 1) :
    adaptiveSampleSize rAtStage n₀ T = n₀ * 2 ^ T := by
  rw [adaptiveSampleRank_def] at h1
  have heq : adaptiveStopStage rAtStage T = T := by
    by_contra hne; exact adaptiveStopStage_lt_imp_ne_one rAtStage T
      (lt_of_le_of_ne (adaptiveStopStage_le rAtStage T) hne) h1
  rw [adaptiveSampleSize_def, heq]

/-- If `1 ≤ n₀` and the terminal sample size is strictly below $n_{\max}$, then $r_u \ne 1$. -/
theorem adaptiveSampleSize_lt_imp_rank_ne_one (rAtStage : ℕ → ℕ) {n₀ T : ℕ}
    (hn₀ : 1 ≤ n₀) (hlt : adaptiveSampleSize rAtStage n₀ T < n₀ * 2 ^ T) :
    adaptiveSampleRank rAtStage T ≠ 1 := by
  rw [adaptiveSampleSize_def] at hlt
  have hpow := (Nat.mul_lt_mul_left hn₀).mp hlt
  have hst : adaptiveStopStage rAtStage T < T := by
    by_contra hge
    exact absurd (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hge)) (Nat.not_le.2 hpow)
  rw [adaptiveSampleRank_def]; exact adaptiveStopStage_lt_imp_ne_one rAtStage T hst

/-- Whenever `n_max` is not of the form $n_0 \cdot 2^t$, no cap `T` yields
`adaptiveSampleSize rAtStage n₀ T = n_max`, explaining why Section 4.3 sets
$n_{\max} = n_0 \cdot 2^T$ so the loop guard `n_u ≠ n_max` terminates. -/
theorem adaptiveSampleSize_ne_nonPowTwo (rAtStage : ℕ → ℕ) {n₀ n_max : ℕ}
    (hnot : ¬ ∃ t : ℕ, n_max = n₀ * 2 ^ t) (T : ℕ) :
    adaptiveSampleSize rAtStage n₀ T ≠ n_max := by
  rw [adaptiveSampleSize_def]
  exact fun h ↦ hnot ⟨adaptiveStopStage rAtStage T, h.symm⟩

/-- When `1 ≤ n₀` and every stage satisfies `rAtStage s = 1`, `adaptiveSampleSize`
eventually exceeds any `n_max` instead of terminating at a non-power-of-two ceiling. -/
theorem adaptiveSampleSize_overshoots_nonPowTwo {rAtStage : ℕ → ℕ}
    (hall : ∀ s : ℕ, rAtStage s = 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n_max : ℕ) :
    ∃ T : ℕ, n_max < adaptiveSampleSize rAtStage n₀ T := by
  refine ⟨n_max + 1, ?_⟩
  rw [adaptiveSampleSize_def,
    (adaptiveStopStage_eq_self_iff rAtStage (n_max + 1)).2 fun s _ ↦ hall s]
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self n_max)
    (Nat.lt_pow_self (by decide))) (Nat.le_mul_of_pos_left _ hn₀)

end AdaptiveSamplingAlgorithm

section SamplingCost

/-- Average sampling cost $C_j$ per resolved user at stage $j$ (`eq:ave_cost`). -/
def stageSamplingCost {T : ℕ} (n m : Fin (T + 1) → ℝ) (M : ℝ) (j : Fin (T + 1)) : ℝ :=
  if j.val = 0 then (M * n j) / m j
  else (M - ∑ p : Fin (T + 1), if p.val < j.val then m p else 0) *
    (n j - n ⟨j.val - 1, by omega⟩) / m j

/-- Unfolding lemma for `stageSamplingCost`. -/
theorem stageSamplingCost_def {T : ℕ} (n m : Fin (T + 1) → ℝ) (M : ℝ) (j : Fin (T + 1)) :
    stageSamplingCost n m M j = if j.val = 0 then (M * n j) / m j
      else (M - ∑ p : Fin (T + 1), if p.val < j.val then m p else 0) *
        (n j - n ⟨j.val - 1, by omega⟩) / m j := (rfl)

private def stageDelta {T : ℕ} (n : Fin (T + 1) → ℝ) (j : Fin (T + 1)) : ℝ :=
  if j.val = 0 then n 0 else n j - n ⟨j.val - 1, by omega⟩

private theorem sum_ite_val_zero {T : ℕ} (f : Fin (T + 1) → ℝ) :
    (∑ j : Fin (T + 1), if j.val = 0 then f j else 0) = f 0 := by
  rw [Finset.sum_eq_single (0 : Fin (T + 1))]
  · simp
  · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem sum_stageDelta_le {T : ℕ} (n : Fin (T + 1) → ℝ) :
    ∀ k : ℕ, ∀ hk : k < T + 1,
      ∑ j : Fin (T + 1), (if j.val ≤ k then stageDelta n j else 0) = n ⟨k, hk⟩
  | 0, hk => by
    rw [Finset.sum_eq_single (0 : Fin (T + 1))]
    · simp [stageDelta]
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (Nat.le_zero.1 h)) hj
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | k + 1, hk => by
    have hsplit : (∑ j : Fin (T + 1), if j.val ≤ k + 1 then stageDelta n j else 0) =
        (∑ j : Fin (T + 1), if j.val ≤ k then stageDelta n j else 0) +
          ∑ j : Fin (T + 1), if j.val = k + 1 then stageDelta n j else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | omega | ring
    rw [hsplit, sum_stageDelta_le n k (by omega), Finset.sum_eq_single ⟨k + 1, hk⟩]
    · simp [stageDelta]
    · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Abel summation identity: summing stage-wise sampling work recovers $\sum_{j=0}^T m_j n_j$. -/
theorem total_sampled_items_eq_stage_cost {T : ℕ} (n m : Fin (T + 1) → ℝ) (M : ℝ)
    (hM : ∑ j : Fin (T + 1), m j = M) :
    M * n 0 + ∑ j : Fin (T + 1), (if 0 < j.val then
      (M - ∑ p : Fin (T + 1), if p.val < j.val then m p else 0) *
        (n j - n ⟨j.val - 1, by omega⟩) else 0) = ∑ j : Fin (T + 1), m j * n j := by
  let S : Fin (T + 1) → ℝ := fun j ↦ ∑ p : Fin (T + 1), if j.val ≤ p.val then m p else 0
  have htail : ∀ j : Fin (T + 1),
      M - ∑ p : Fin (T + 1), (if p.val < j.val then m p else 0) = S j := fun j ↦ by
    rw [← hM, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> first | omega | ring
  rw [show M * n 0 = ∑ j : Fin (T + 1), if j.val = 0 then S j * stageDelta n j else 0 by
      rw [sum_ite_val_zero]; simp [S, stageDelta, hM],
    ← Finset.sum_add_distrib]
  have hcomb : (∑ j : Fin (T + 1), ((if j.val = 0 then S j * stageDelta n j else 0) +
      if 0 < j.val then (M - ∑ p : Fin (T + 1), if p.val < j.val then m p else 0) *
        (n j - n ⟨j.val - 1, by omega⟩) else 0)) =
      ∑ j : Fin (T + 1), ∑ p : Fin (T + 1),
        if j.val ≤ p.val then m p * stageDelta n j else 0 := Finset.sum_congr rfl fun j _ ↦ by
    rw [← show S j * stageDelta n j = ∑ p : Fin (T + 1),
        if j.val ≤ p.val then m p * stageDelta n j else 0 by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring]
    by_cases hj : j.val = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, Nat.pos_of_ne_zero hj, zero_add, htail j, stageDelta]
  rw [hcomb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (∑ j : Fin (T + 1), if j.val ≤ p.val then m p * stageDelta n j else 0) =
      m p * ∑ j : Fin (T + 1), if j.val ≤ p.val then stageDelta n j else 0 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring,
    sum_stageDelta_le n p.val p.isLt]

/-- Weighted sum of stage sampling costs $\sum_j m_j C_j$ equals total sampled items
$\sum_j m_j n_j$ whenever each stage resolves `m j ≠ 0` users. -/
theorem sum_mul_stageSamplingCost_eq_total_items {T : ℕ} (n m : Fin (T + 1) → ℝ) (M : ℝ)
    (hM : ∑ j : Fin (T + 1), m j = M) (hm : ∀ j : Fin (T + 1), m j ≠ 0) :
    ∑ j : Fin (T + 1), m j * stageSamplingCost n m M j = ∑ j : Fin (T + 1), m j * n j := by
  have hterm : ∀ j : Fin (T + 1), m j * stageSamplingCost n m M j =
      (if j.val = 0 then M * n 0 else 0) + (if 0 < j.val then
        (M - ∑ p : Fin (T + 1), if p.val < j.val then m p else 0) *
          (n j - n ⟨j.val - 1, by omega⟩) else 0) := fun j ↦ by
    rw [stageSamplingCost_def]; by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0
      simp only [Fin.val_zero, ↓reduceIte, lt_self_iff_false, add_zero]
      exact mul_div_cancel₀ (M * n 0) (hm 0)
    · simp only [hj, ↓reduceIte, Nat.pos_of_ne_zero hj, zero_add]; exact mul_div_cancel₀ _ (hm j)
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_ite_val_zero (fun _ ↦ M * n 0)]; exact total_sampled_items_eq_stage_cost n m M hM

/-- At the terminal stage `j = T` (with `1 ≤ T`), whenever `∑ p, m p = M` and `m last ≠ 0`,
`stageSamplingCost` simplifies to the incremental batch size `n last - n ⟨T - 1, _⟩`
(`eq:ave_cost`). -/
theorem stageSamplingCost_terminal {T : ℕ} (hT : 1 ≤ T) (n m : Fin (T + 1) → ℝ) (M : ℝ)
    (hM : ∑ j : Fin (T + 1), m j = M) (hmT : m ⟨T, Nat.lt_succ_self T⟩ ≠ 0) :
    stageSamplingCost n m M ⟨T, Nat.lt_succ_self T⟩ =
      n ⟨T, Nat.lt_succ_self T⟩ - n ⟨T - 1, by omega⟩ := by
  rw [stageSamplingCost_def]
  have hT0 : T ≠ 0 := by omega
  simp only [hT0, ↓reduceIte]
  have hrem : M - ∑ p : Fin (T + 1), (if p.val < T then m p else 0) =
      m ⟨T, Nat.lt_succ_self T⟩ := by
    have hsplit : ∑ p : Fin (T + 1), m p =
        m ⟨T, Nat.lt_succ_self T⟩ + ∑ p : Fin (T + 1), if p.val < T then m p else 0 := by
      rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ ⟨T, Nat.lt_succ_self T⟩)]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.erase ⟨T, Nat.lt_succ_self T⟩ =
          Finset.univ.filter fun p : Fin (T + 1) ↦ p.val < T := by
        ext p
        have hp : p.val < T + 1 := p.isLt
        simp only [Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_univ, Finset.mem_filter,
          true_and, and_true]
        omega
      rw [hfilt]
    rw [← hM, hsplit, add_sub_cancel_right]
  rw [hrem, mul_div_cancel_left₀ _ hmT]

end SamplingCost

section AdaptiveEM

/-- Conditional binomial likelihood $P(r_u \mid R_u = k; n_u)$ with heterogeneous size `n u`. -/
def adaptiveCondProb {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (u : Fin M) (k : Fin N) : ℝ := condRankProb hN k ⟨r u, hr u⟩

/-- Unfolding lemma for `adaptiveCondProb`. -/
theorem adaptiveCondProb_def {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (u : Fin M) (k : Fin N) :
    adaptiveCondProb hN n r hr u k = condRankProb hN k ⟨r u, hr u⟩ := (rfl)

/-- `adaptiveCondProb` is always nonnegative. -/
@[simp] theorem adaptiveCondProb_nonneg {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (u : Fin M) (k : Fin N) : 0 ≤ adaptiveCondProb hN n r hr u k := by
  rw [adaptiveCondProb_def]; exact condRankProb_nonneg hN k ⟨r u, hr u⟩

/-- Marginal mixture likelihood $P(r_u \mid \boldsymbol{\pi}) =
\sum_k \pi_k P(r_u \mid R_u = k; n_u)$. -/
def adaptiveMixProb {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π : Fin N → ℝ) (u : Fin M) : ℝ := ∑ k : Fin N, π k * adaptiveCondProb hN n r hr u k

/-- Unfolding lemma for `adaptiveMixProb`. -/
theorem adaptiveMixProb_def {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π : Fin N → ℝ) (u : Fin M) :
    adaptiveMixProb hN n r hr π u = ∑ k : Fin N, π k * adaptiveCondProb hN n r hr u k := (rfl)

/-- `adaptiveMixProb` is nonnegative whenever `π` is entrywise nonnegative. -/
theorem adaptiveMixProb_nonneg {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    {π : Fin N → ℝ} (hπ : ∀ k, 0 ≤ π k) (u : Fin M) : 0 ≤ adaptiveMixProb hN n r hr π u := by
  rw [adaptiveMixProb_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hπ k) (adaptiveCondProb_nonneg hN n r hr u k)

/-- Observed-data log-likelihood $\log \mathcal{L}(\boldsymbol{\pi})$. -/
def adaptiveLogLik {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π : Fin N → ℝ) : ℝ := ∑ u : Fin M, Real.log (adaptiveMixProb hN n r hr π u)

/-- Unfolding lemma for `adaptiveLogLik`. -/
theorem adaptiveLogLik_def {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π : Fin N → ℝ) :
    adaptiveLogLik hN n r hr π = ∑ u : Fin M, Real.log (adaptiveMixProb hN n r hr π u) := (rfl)

/-- E-step posterior $\phi(R_{uk}) = P(R_u = k \mid r_u; \boldsymbol{\pi}^{\mathrm{old}})$. -/
def emPosterior {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π_old : Fin N → ℝ) (u : Fin M) (k : Fin N) : ℝ :=
  (π_old k * adaptiveCondProb hN n r hr u k) / adaptiveMixProb hN n r hr π_old u

/-- Unfolding lemma for `emPosterior`. -/
theorem emPosterior_def {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π_old : Fin N → ℝ) (u : Fin M) (k : Fin N) : emPosterior hN n r hr π_old u k =
      (π_old k * adaptiveCondProb hN n r hr u k) / adaptiveMixProb hN n r hr π_old u := (rfl)

/-- Every E-step posterior weight is nonnegative when `π_old` is entrywise nonnegative. -/
theorem emPosterior_nonneg {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    {π_old : Fin N → ℝ} (hπ : ∀ k, 0 ≤ π_old k) (u : Fin M) (k : Fin N) :
    0 ≤ emPosterior hN n r hr π_old u k := by
  rw [emPosterior_def]
  exact div_nonneg (mul_nonneg (hπ k) (adaptiveCondProb_nonneg hN n r hr u k))
    (adaptiveMixProb_nonneg hN n r hr hπ u)

/-- For each user `u` with nonzero mixture probability, the E-step posterior sums to `1`. -/
theorem sum_emPosterior_eq_one {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π_old : Fin N → ℝ) {u : Fin M} (hmix : adaptiveMixProb hN n r hr π_old u ≠ 0) :
    ∑ k : Fin N, emPosterior hN n r hr π_old u k = 1 := by
  simp only [emPosterior_def, ← Finset.sum_div, ← adaptiveMixProb_def]; exact div_self hmix

/-- EM surrogate $Q(\boldsymbol{\pi}, \boldsymbol{\pi}^{\mathrm{old}})$ (`sec:app_em`). -/
def emQ {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π π_old : Fin N → ℝ) : ℝ := ∑ u : Fin M, ∑ k : Fin N,
  emPosterior hN n r hr π_old u k * Real.log (π k * adaptiveCondProb hN n r hr u k)

/-- Unfolding lemma for `emQ`. -/
theorem emQ_def {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π π_old : Fin N → ℝ) : emQ hN n r hr π π_old = ∑ u : Fin M, ∑ k : Fin N,
      emPosterior hN n r hr π_old u k * Real.log (π k * adaptiveCondProb hN n r hr u k) := (rfl)

/-- M-step update $\pi_k^{\mathrm{new}} = \frac{1}{M}\sum_{u=1}^M \phi(R_{uk})$. -/
def emMStep (M : ℕ) {N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π_old : Fin N → ℝ) (k : Fin N) : ℝ :=
  (1 / (M : ℝ)) * ∑ u : Fin M, emPosterior hN n r hr π_old u k

/-- Unfolding lemma for `emMStep`. -/
theorem emMStep_def (M : ℕ) {N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (π_old : Fin N → ℝ) (k : Fin N) : emMStep M hN n r hr π_old k =
      (1 / (M : ℝ)) * ∑ u : Fin M, emPosterior hN n r hr π_old u k := (rfl)

private theorem exists_pos_of_sum_pos_univ {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h : 0 < ∑ i : ι, f i) : ∃ i : ι, 0 < f i := by
  by_contra hall; simp only [not_exists, not_lt] at hall
  have hle : ∑ i : ι, f i ≤ 0 := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i
  linarith

private theorem emMStep_pos_of_emPosterior_pos {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    (n r : Fin M → ℕ) (hr : ∀ u, r u < n u) {π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k)
    {u : Fin M} {k : Fin N} (hpos : 0 < emPosterior hN n r hr π_old u k) :
    0 < emMStep M hN n r hr π_old k := by
  have hsum : 0 < ∑ u' : Fin M, emPosterior hN n r hr π_old u' k :=
    lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun u' _ ↦ emPosterior_nonneg hN n r hr hπ_old u' k) (Finset.mem_univ u))
  rw [emMStep_def]; exact mul_pos (one_div_pos.2 (Nat.cast_pos.2 hM)) hsum

private theorem condProb_pos_of_emPosterior_pos {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π_old : Fin N → ℝ} {u : Fin M} {k : Fin N}
    (hmix : 0 < adaptiveMixProb hN n r hr π_old u)
    (hpos : 0 < emPosterior hN n r hr π_old u k) : 0 < adaptiveCondProb hN n r hr u k := by
  rw [emPosterior_def] at hpos
  have hnum := (div_pos_iff_of_pos_right hmix).1 hpos
  by_contra hL
  have hL0 : adaptiveCondProb hN n r hr u k = 0 :=
    le_antisymm (not_lt.1 hL) (adaptiveCondProb_nonneg hN n r hr u k)
  rw [hL0, mul_zero] at hnum; exact lt_irrefl 0 hnum

/-- ELBO / Gibbs inequality (`sec:app_em`): the improvement in `emQ` lower-bounds the
improvement in the observed log-likelihood `adaptiveLogLik`. -/
theorem em_elbo_ineq {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    {π π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k) (hπ : ∀ k, 0 ≤ π k)
    (hmix_old : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u)
    (hmix : ∀ u, 0 < adaptiveMixProb hN n r hr π u)
    (hsupp : ∀ u k, 0 < emPosterior hN n r hr π_old u k →
      0 < π k * adaptiveCondProb hN n r hr u k) :
    emQ hN n r hr π π_old - emQ hN n r hr π_old π_old ≤
      adaptiveLogLik hN n r hr π - adaptiveLogLik hN n r hr π_old := by
  rw [emQ_def, emQ_def, adaptiveLogLik_def, adaptiveLogLik_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  set mix_old := adaptiveMixProb hN n r hr π_old u
  set mix := adaptiveMixProb hN n r hr π u
  have hterm : ∀ k : Fin N,
      emPosterior hN n r hr π_old u k * Real.log (π k * adaptiveCondProb hN n r hr u k) -
          emPosterior hN n r hr π_old u k * Real.log (π_old k * adaptiveCondProb hN n r hr u k) ≤
        ((π k * adaptiveCondProb hN n r hr u k) / mix - emPosterior hN n r hr π_old u k) +
          emPosterior hN n r hr π_old u k * (Real.log mix - Real.log mix_old) := fun k ↦ by
    set φ := emPosterior hN n r hr π_old u k; set L := adaptiveCondProb hN n r hr u k
    have hφ_nn : 0 ≤ φ := emPosterior_nonneg hN n r hr hπ_old u k
    rcases eq_or_lt_of_le hφ_nn with h0 | hpos
    · simp only [← h0, zero_mul, sub_zero, add_zero]
      exact div_nonneg (mul_nonneg (hπ k) (adaptiveCondProb_nonneg hN n r hr u k)) (hmix u).le
    · have hnum : 0 < π k * L := hsupp u k hpos
      have hold : π_old k * L = φ * mix_old := by
        dsimp only [φ, mix_old]; rw [emPosterior_def]
        exact (div_mul_cancel₀ _ (hmix_old u).ne').symm
      have hlog_eq : Real.log (π k * L) - Real.log (π_old k * L) =
          Real.log (((π k * L) / mix) / φ) + (Real.log mix - Real.log mix_old) := by
        rw [hold, Real.log_mul hpos.ne' (hmix_old u).ne',
          Real.log_div (div_pos hnum (hmix u)).ne' hpos.ne',
          Real.log_div hnum.ne' (hmix u).ne']; ring
      have hle := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (div_pos hnum (hmix u)) hpos)) hφ_nn
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hle
      rw [← mul_sub, hlog_eq, mul_add]; exact add_le_add hle le_rfl
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul] at hsum
  rw [← adaptiveMixProb_def, div_self (hmix u).ne',
    sum_emPosterior_eq_one hN n r hr π_old (hmix_old u).ne', sub_self, zero_add, one_mul] at hsum
  exact hsum

/-- Every component of `emMStep` is nonnegative when `π_old` is entrywise nonnegative. -/
theorem emMStep_nonneg {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π_old : Fin N → ℝ} (hπ : ∀ k, 0 ≤ π_old k) (k : Fin N) :
    0 ≤ emMStep M hN n r hr π_old k := by
  rw [emMStep_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun u _ ↦ emPosterior_nonneg hN n r hr hπ u k)

/-- The M-step update `emMStep` forms a probability distribution summing to `1`. -/
theorem sum_emMStep_eq_one {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (π_old : Fin N → ℝ)
    (hmix : ∀ u, adaptiveMixProb hN n r hr π_old u ≠ 0) :
    ∑ k : Fin N, emMStep M hN n r hr π_old k = 1 := by
  simp only [emMStep_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : ∑ u : Fin M, ∑ k : Fin N, emPosterior hN n r hr π_old u k = (M : ℝ) := by
    rw [Finset.sum_congr rfl fun u _ ↦ sum_emPosterior_eq_one hN n r hr π_old (hmix u)]; simp
  rw [hsum]; exact one_div_mul_cancel (Nat.cast_ne_zero.2 (by omega))

private theorem emQ_sub_emQ_emMStep {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k)
    (hmix_old : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u)
    (hsupp : ∀ k, 0 < emMStep M hN n r hr π_old k → 0 < π k) :
    emQ hN n r hr π π_old - emQ hN n r hr (emMStep M hN n r hr π_old) π_old =
      (M : ℝ) * ∑ k : Fin N,
        emMStep M hN n r hr π_old k * Real.log (π k / emMStep M hN n r hr π_old k) := by
  set π_new := emMStep M hN n r hr π_old
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hterm : ∀ u : Fin M, ∀ k : Fin N,
      emPosterior hN n r hr π_old u k * Real.log (π k * adaptiveCondProb hN n r hr u k) -
          emPosterior hN n r hr π_old u k *
            Real.log (π_new k * adaptiveCondProb hN n r hr u k) =
        emPosterior hN n r hr π_old u k * Real.log (π k / π_new k) := fun u k ↦ by
    rcases eq_or_lt_of_le (emPosterior_nonneg hN n r hr hπ_old u k) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul, zero_mul, sub_zero]
    · have hnew_pos := emMStep_pos_of_emPosterior_pos hM hN n r hr hπ_old hpos
      have hπ_pos := hsupp k hnew_pos
      have hL_pos := condProb_pos_of_emPosterior_pos hN n r hr (hmix_old u) hpos
      rw [Real.log_mul hπ_pos.ne' hL_pos.ne', Real.log_mul hnew_pos.ne' hL_pos.ne',
        Real.log_div hπ_pos.ne' hnew_pos.ne']; ring
  rw [emQ_def, emQ_def, ← Finset.sum_sub_distrib]
  have hrew1 : (∑ u : Fin M, (∑ k : Fin N,
        emPosterior hN n r hr π_old u k * Real.log (π k * adaptiveCondProb hN n r hr u k) -
      ∑ k : Fin N,
        emPosterior hN n r hr π_old u k * Real.log (π_new k * adaptiveCondProb hN n r hr u k))) =
      ∑ u : Fin M, ∑ k : Fin N, emPosterior hN n r hr π_old u k * Real.log (π k / π_new k) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hterm u k
  rw [hrew1, Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [π_new]; rw [emMStep_def, ← mul_assoc, ← mul_assoc,
    mul_one_div_cancel hMpos.ne', one_mul]

private theorem emMStep_kl_term_le {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k)
    (hπ : ∀ k, 0 ≤ π k) (hsupp : ∀ k, 0 < emMStep M hN n r hr π_old k → 0 < π k) (k : Fin N) :
    emMStep M hN n r hr π_old k * Real.log (π k / emMStep M hN n r hr π_old k) ≤
      π k - emMStep M hN n r hr π_old k := by
  have hnew_nn : 0 ≤ emMStep M hN n r hr π_old k := emMStep_nonneg hN n r hr hπ_old k
  rcases eq_or_lt_of_le hnew_nn with h0 | hpos
  · rw [← h0, zero_mul, sub_zero]; exact hπ k
  · have hle := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hsupp k hpos) hpos)) hnew_nn
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hle

/-- M-step optimality (`sec:app_em`): `emMStep M hN n r hr π_old` maximizes `emQ · π_old`
among all probability distributions `π` whose support covers that of `emMStep`. -/
theorem emMStep_maximizes_emQ {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k)
    (hmix_old : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u)
    (hπ : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k : Fin N, π k = 1)
    (hsupp : ∀ k, 0 < emMStep M hN n r hr π_old k → 0 < π k) :
    emQ hN n r hr π π_old ≤ emQ hN n r hr (emMStep M hN n r hr π_old) π_old := by
  set π_new := emMStep M hN n r hr π_old
  rw [← sub_nonpos, emQ_sub_emQ_emMStep hM hN n r hr hπ_old hmix_old hsupp]
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_pos.2 hM).le ?_
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    emMStep_kl_term_le hN n r hr hπ_old hπ hsupp k
  rw [Finset.sum_sub_distrib, hπ_sum,
    sum_emMStep_eq_one hM hN n r hr π_old (fun u ↦ (hmix_old u).ne'), sub_self] at hsum
  exact hsum

/-- Equality characterization for M-step optimality: `emQ π π_old = emQ π_new π_old` iff
`π` agrees with `π_new` on the support of `π_new`. -/
theorem emMStep_maximizes_emQ_eq_iff {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π π_old : Fin N → ℝ} (hπ_old : ∀ k, 0 ≤ π_old k)
    (hmix_old : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u)
    (hπ : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k : Fin N, π k = 1)
    (hsupp : ∀ k, 0 < emMStep M hN n r hr π_old k → 0 < π k) :
    emQ hN n r hr π π_old = emQ hN n r hr (emMStep M hN n r hr π_old) π_old ↔
      ∀ k, 0 < emMStep M hN n r hr π_old k → π k = emMStep M hN n r hr π_old k := by
  set π_new := emMStep M hN n r hr π_old
  constructor
  · intro heq k hkpos
    have hsub0 : emQ hN n r hr π π_old - emQ hN n r hr π_new π_old = 0 := sub_eq_zero.2 heq
    rw [emQ_sub_emQ_emMStep hM hN n r hr hπ_old hmix_old hsupp] at hsub0
    have hkl0 : ∑ k' : Fin N, π_new k' * Real.log (π k' / π_new k') = 0 :=
      (mul_eq_zero.1 hsub0).resolve_left (Nat.cast_pos.2 hM).ne'
    have hnew_sum : ∑ k' : Fin N, π_new k' = 1 :=
      sum_emMStep_eq_one hM hN n r hr π_old (fun u ↦ (hmix_old u).ne')
    have hgap0 : ∑ k' : Fin N, (π k' - π_new k' - π_new k' * Real.log (π k' / π_new k')) = 0 := by
      simp only [Finset.sum_sub_distrib, hπ_sum, hnew_sum, hkl0, sub_self]
    have hk_eq := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sub_nonneg.2 (emMStep_kl_term_le hN n r hr hπ_old hπ hsupp k')).1 hgap0 k
      (Finset.mem_univ k)
    have hmul_eq : π_new k * Real.log (π k / π_new k) = π_new k * (π k / π_new k - 1) := by
      have h1 : π_new k * (π k / π_new k - 1) = π k - π_new k := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hkpos.ne']
      linarith
    have hdiv_eq := mul_left_cancel₀ hkpos.ne' hmul_eq
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hsupp k hkpos) hkpos)
      (fun h ↦ hne ((div_eq_one_iff_eq hkpos.ne').1 h))
    linarith
  · intro heq; rw [emQ_def, emQ_def]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_lt_of_le (emPosterior_nonneg hN n r hr hπ_old u k) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [heq k (emMStep_pos_of_emPosterior_pos hM hN n r hr hπ_old hpos)]

/-- Monotonic ascent of the heterogeneous-sample-size EM update (`sec:app_em`): for any
probability distribution `π_old` (`∀ k, 0 ≤ π_old k`, `∑ k, π_old k = 1`) giving positive
mixture likelihood on every user, one EM step never decreases `adaptiveLogLik`. -/
theorem em_monotone_logLik {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π_old : Fin N → ℝ}
    (hπ_old : ∀ k, 0 ≤ π_old k) (hπ_sum : ∑ k : Fin N, π_old k = 1)
    (hmix_old : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u) :
    adaptiveLogLik hN n r hr π_old ≤ adaptiveLogLik hN n r hr (emMStep M hN n r hr π_old) := by
  set π_new := emMStep M hN n r hr π_old
  have hnew_nn : ∀ k, 0 ≤ π_new k := emMStep_nonneg hN n r hr hπ_old
  have hsupp_old : ∀ k, 0 < π_new k → 0 < π_old k := fun k hk ↦ by
    dsimp only [π_new] at hk; rw [emMStep_def] at hk
    obtain ⟨u, hu_pos⟩ := exists_pos_of_sum_pos_univ (pos_of_mul_pos_right hk (by positivity))
    rw [emPosterior_def] at hu_pos
    have hnum_pos := (div_pos_iff_of_pos_right (hmix_old u)).1 hu_pos
    by_contra hle; rw [le_antisymm (not_lt.1 hle) (hπ_old k), zero_mul] at hnum_pos
    exact lt_irrefl 0 hnum_pos
  have hsupp_new : ∀ u k, 0 < emPosterior hN n r hr π_old u k →
      0 < π_new k * adaptiveCondProb hN n r hr u k := fun u k hpos ↦
    mul_pos (emMStep_pos_of_emPosterior_pos hM hN n r hr hπ_old hpos)
      (condProb_pos_of_emPosterior_pos hN n r hr (hmix_old u) hpos)
  have hmix_new : ∀ u, 0 < adaptiveMixProb hN n r hr π_new u := fun u ↦ by
    obtain ⟨k, hk_pos⟩ := exists_pos_of_sum_pos_univ
      (by rw [sum_emPosterior_eq_one hN n r hr π_old (hmix_old u).ne']; norm_num)
    rw [adaptiveMixProb_def]
    exact lt_of_lt_of_le (hsupp_new u k hk_pos) (Finset.single_le_sum
      (fun k' _ ↦ mul_nonneg (hnew_nn k') (adaptiveCondProb_nonneg hN n r hr u k'))
      (Finset.mem_univ k))
  linarith [emMStep_maximizes_emQ hM hN n r hr hπ_old hmix_old hπ_old hπ_sum hsupp_old,
    em_elbo_ineq hN n r hr hπ_old hnew_nn hmix_old hmix_new hsupp_new]

/-- The M-step update `emMStep` preserves membership in the probability simplex `IsProbDist`. -/
theorem isProbDist_emMStep {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π_old : Fin N → ℝ} (hπ_old : IsProbDist π_old)
    (hmix : ∀ u, adaptiveMixProb hN n r hr π_old u ≠ 0) :
    IsProbDist (emMStep M hN n r hr π_old) :=
  ⟨emMStep_nonneg hN n r hr hπ_old.nonneg, sum_emMStep_eq_one hM hN n r hr π_old hmix⟩

end AdaptiveEM

section SimplexMixtureBridge

/-- `adaptiveMixProb` coincides definitionally with `Optimization.SimplexMixture.linearResponse`
for kernel `adaptiveCondProb hN n r hr`. -/
theorem adaptiveMixProb_eq_linearResponse {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (π : Fin N → ℝ) (u : Fin M) :
    adaptiveMixProb hN n r hr π u =
      Optimization.SimplexMixture.linearResponse (adaptiveCondProb hN n r hr) π u :=
  (rfl)

/-- `adaptiveLogLik` coincides with `Optimization.SimplexMixture.mixtureLogLik` at unit weights. -/
theorem adaptiveLogLik_eq_mixtureLogLik {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (π : Fin N → ℝ) :
    adaptiveLogLik hN n r hr π =
      Optimization.SimplexMixture.mixtureLogLik (adaptiveCondProb hN n r hr) 1 π := by
  simp [adaptiveLogLik_def, Optimization.SimplexMixture.mixtureLogLik_def,
    adaptiveMixProb_eq_linearResponse]

/-- Multiplicative KKT coordinate form of the heterogeneous-sample-size M-step:
`emMStep M hN n r hr π k = π k * psiCoord (adaptiveCondProb hN n r hr) 1 π k`. -/
theorem emMStep_eq_mul_psiCoord {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) (π : Fin N → ℝ) (k : Fin N) :
    emMStep M hN n r hr π k =
      π k * Optimization.SimplexMixture.psiCoord (adaptiveCondProb hN n r hr) 1 π k := by
  rw [emMStep_def, Optimization.SimplexMixture.psiCoord_apply]
  have hsum1 : (∑ i : Fin M, (1 : Fin M → ℝ) i) = (M : ℝ) := by simp
  rw [hsum1, one_div]
  simp only [emPosterior_def, adaptiveMixProb_eq_linearResponse, Pi.one_apply, one_mul]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Global concavity of the heterogeneous-sample-size log-likelihood `adaptiveLogLik` on the
convex set of vectors inducing positive user mixture probabilities. -/
theorem concaveOn_adaptiveLogLik {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) :
    ConcaveOn ℝ {π : Fin N → ℝ | ∀ u, 0 < adaptiveMixProb hN n r hr π u}
      (adaptiveLogLik hN n r hr) := by
  have hconc := Optimization.SimplexMixture.concaveOn_mixtureLogLik
    (adaptiveCondProb hN n r hr) (w := (1 : Fin M → ℝ)) (fun _ ↦ zero_le_one)
  have hset : {π : Fin N → ℝ | ∀ u, (1 : Fin M → ℝ) u ≠ 0 →
      0 < Optimization.SimplexMixture.linearResponse (adaptiveCondProb hN n r hr) π u} =
      {π : Fin N → ℝ | ∀ u, 0 < adaptiveMixProb hN n r hr π u} := by
    ext π
    simp [adaptiveMixProb_eq_linearResponse]
  rw [hset] at hconc
  exact hconc.congr fun π _ ↦ (adaptiveLogLik_eq_mixtureLogLik hN n r hr π).symm

/-- Existence of a KKT global maximizer of `adaptiveLogLik` over all active-positive simplex
distributions, given any initial distribution `π₀` with strictly positive mixture likelihoods. -/
theorem exists_adaptiveMLE_isMaxOn {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π₀ : Fin N → ℝ} (hπ₀ : IsProbDist π₀)
    (hπ₀_pos : ∀ u, 0 < adaptiveMixProb hN n r hr π₀ u) :
    ∃ π : Fin N → ℝ,
      Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π ∧
        (∀ u, 0 < adaptiveMixProb hN n r hr π u) ∧
        adaptiveLogLik hN n r hr π₀ ≤ adaptiveLogLik hN n r hr π ∧
        ∀ q : Fin N → ℝ, IsProbDist q → (∀ u, 0 < adaptiveMixProb hN n r hr q u) →
          adaptiveLogLik hN n r hr q ≤ adaptiveLogLik hN n r hr π := by
  have hw_sum : (0 : ℝ) < ∑ _u : Fin M, (1 : ℝ) := by simp [Nat.cast_pos.2 hM]
  obtain ⟨π, hkkt, hpos, hge, hmax⟩ := Optimization.SimplexMixture.exists_isMixtureKKT_and_isMaxOn
    (adaptiveCondProb hN n r hr) (w := (1 : Fin M → ℝ)) (fun _ ↦ zero_le_one) hw_sum
    (fun u k ↦ adaptiveCondProb_nonneg hN n r hr u k) hπ₀ (fun u _ ↦ hπ₀_pos u)
  refine ⟨π, hkkt, fun u ↦ hpos u one_ne_zero, ?_, fun q hq hq_pos ↦ ?_⟩
  · simpa only [adaptiveLogLik_eq_mixtureLogLik] using hge
  · simpa only [adaptiveLogLik_eq_mixtureLogLik] using hmax q hq (fun u _ ↦ hq_pos u)

/-- When `3 ≤ N`, the uniform prior `fun _ ↦ 1 / N` yields strictly positive mixture
likelihoods for every user regardless of heterogeneous sample sizes `n u`. -/
theorem uniformPrior_adaptiveMixProb_pos {M N : ℕ} (hN : 2 ≤ N) (hN3 : 3 ≤ N)
    (n r : Fin M → ℕ) (hr : ∀ u, r u < n u) (u : Fin M) :
    0 < adaptiveMixProb hN n r hr (fun _ : Fin N ↦ (1 : ℝ) / (N : ℝ)) u := by
  rw [adaptiveMixProb_def]
  let k₁ : Fin N := ⟨1, by omega⟩
  have hk₁ : 0 < (1 / (N : ℝ)) * adaptiveCondProb hN n r hr u k₁ := by
    refine mul_pos (by positivity) ?_
    rw [adaptiveCondProb_def]
    exact condRankProb_pos_of_interior hN k₁ ⟨r u, hr u⟩ (by simp [k₁]) (by simp [k₁]; omega)
  exact lt_of_lt_of_le hk₁ (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (by positivity) (adaptiveCondProb_nonneg hN n r hr u k))
    (Finset.mem_univ k₁))

/-- When `1 ≤ M` and `3 ≤ N`, `adaptiveLogLik` unconditionally attains a global maximum over
active-positive simplex distributions at a KKT point. -/
theorem exists_adaptiveMLE_of_three_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) (hN3 : 3 ≤ N)
    (n r : Fin M → ℕ) (hr : ∀ u, r u < n u) :
    ∃ π : Fin N → ℝ,
      Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π ∧
        (∀ u, 0 < adaptiveMixProb hN n r hr π u) ∧
        ∀ q : Fin N → ℝ, IsProbDist q → (∀ u, 0 < adaptiveMixProb hN n r hr q u) →
          adaptiveLogLik hN n r hr q ≤ adaptiveLogLik hN n r hr π := by
  let π₀ : Fin N → ℝ := fun _ ↦ (1 : ℝ) / (N : ℝ)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hπ₀ : IsProbDist π₀ := ⟨fun _ ↦ by positivity, by simp [π₀, hN0]⟩
  obtain ⟨π, hkkt, hpos, _, hmax⟩ := exists_adaptiveMLE_isMaxOn hM hN n r hr hπ₀
    (uniformPrior_adaptiveMixProb_pos hN hN3 n r hr)
  exact ⟨π, hkkt, hpos, hmax⟩

/-- Every KKT probability distribution is a fixed point of the heterogeneous EM update. -/
theorem emMStep_eq_self_of_isMixtureKKT {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π : Fin N → ℝ}
    (hkkt : Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π) :
    emMStep M hN n r hr π = π := by
  ext k
  rw [emMStep_eq_mul_psiCoord]
  rcases eq_or_lt_of_le (hkkt.1.nonneg k) with h0 | hpos
  · rw [← h0, zero_mul]
  · rw [hkkt.2.2 k hpos, mul_one]

/-- Every strictly positive simplex fixed point of `emMStep` satisfies `IsMixtureKKT` (and
therefore globally maximizes `adaptiveLogLik` over active-positive simplex distributions). -/
theorem isMixtureKKT_of_emMStep_eq_self_of_pos {M N : ℕ} (hN : 2 ≤ N) (n r : Fin M → ℕ)
    (hr : ∀ u, r u < n u) {π : Fin N → ℝ} (hπ : IsProbDist π) (hpos : ∀ k, 0 < π k)
    (hfix : emMStep M hN n r hr π = π) :
    Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π := by
  have hpsi : ∀ k : Fin N,
      Optimization.SimplexMixture.psiCoord (adaptiveCondProb hN n r hr) 1 π k = 1 := by
    intro k
    have hk := congrFun hfix k
    rw [emMStep_eq_mul_psiCoord] at hk
    exact mul_left_cancel₀ (hpos k).ne' (by simpa only [mul_one] using hk)
  exact ⟨hπ, fun k ↦ (hpsi k).le, fun k _ ↦ hpsi k⟩

/-- Uniqueness of the heterogeneous-sample-size MLE when the binomial mixture kernel
`adaptiveCondProb` is injective on zero-sum simplex tangent vectors `{v | ∑ k, v k = 0}`. -/
theorem existsUnique_adaptiveMLE_of_injective {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    (n r : Fin M → ℕ) (hr : ∀ u, r u < n u)
    (hinj : ∀ v : Fin N → ℝ, ∑ k, v k = 0 →
      (∀ u, ∑ k, v k * adaptiveCondProb hN n r hr u k = 0) → v = 0)
    {π₀ : Fin N → ℝ} (hπ₀ : IsProbDist π₀)
    (hπ₀_pos : ∀ u, 0 < adaptiveMixProb hN n r hr π₀ u) :
    ∃! π : Fin N → ℝ,
      Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π ∧
        ∀ u, 0 < adaptiveMixProb hN n r hr π u := by
  have hw_sum : (0 : ℝ) < ∑ _u : Fin M, (1 : ℝ) := by simp [Nat.cast_pos.2 hM]
  have hinj' : ∀ v : Fin N → ℝ, ∑ k, v k = 0 →
      (∀ u : Fin M, (1 : Fin M → ℝ) u ≠ 0 →
        Optimization.SimplexMixture.linearResponse (adaptiveCondProb hN n r hr) v u = 0) →
      v = 0 := fun v hv hlin ↦ hinj v hv fun u ↦ hlin u one_ne_zero
  obtain ⟨π, ⟨hkkt, hpos⟩, huniq⟩ :=
    Optimization.SimplexMixture.existsUnique_isMixtureKKT_of_injective
      (adaptiveCondProb hN n r hr) (w := (1 : Fin M → ℝ)) (fun _ ↦ zero_le_one) hw_sum
      (fun u k ↦ adaptiveCondProb_nonneg hN n r hr u k) hinj' hπ₀ (fun u _ ↦ hπ₀_pos u)
  exact ⟨π, ⟨hkkt, fun u ↦ hpos u one_ne_zero⟩,
    fun q ⟨hqkkt, hqpos⟩ ↦ huniq q ⟨hqkkt, fun u _ ↦ hqpos u⟩⟩

end SimplexMixtureBridge

section NonVacuity

/-- Joint non-vacuity witness for heterogeneous-sample-size EM (`M = 2`, `N = 3`, `n = ![2, 3]`,
`r = ![0, 1]`, `π_old = ![1/3, 1/3, 1/3]`). -/
theorem adaptive_em_nonvacuous :
    let hN : 2 ≤ (3 : ℕ) := by decide
    let n : Fin 2 → ℕ := ![2, 3]
    let r : Fin 2 → ℕ := ![0, 1]
    let hr : ∀ u, r u < n u := fun u ↦ by fin_cases u <;> decide
    let π_old : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (∀ k, 0 ≤ π_old k) ∧ (∑ k : Fin 3, π_old k = 1) ∧
    (∀ u, 0 < adaptiveMixProb hN n r hr π_old u) ∧
    (∀ k, 0 ≤ emMStep 2 hN n r hr π_old k) ∧
    (∑ k : Fin 3, emMStep 2 hN n r hr π_old k = 1) ∧
    adaptiveLogLik hN n r hr π_old ≤ adaptiveLogLik hN n r hr (emMStep 2 hN n r hr π_old) := by
  intro hN n r hr π_old
  have hπ_nn : ∀ k, 0 ≤ π_old k := fun k ↦ by fin_cases k <;> dsimp [π_old] <;> norm_num
  have hπ_sum : ∑ k : Fin 3, π_old k = 1 := by rw [Fin.sum_univ_three]; dsimp [π_old]; norm_num
  have hcond : ∀ u k, adaptiveCondProb hN n r hr u k = ((n u - 1).choose (r u) : ℝ) *
      ((k.val : ℝ) / 2) ^ (r u) * (1 - (k.val : ℝ) / 2) ^ (n u - 1 - r u) := fun u k ↦ by
    rw [adaptiveCondProb_def, condRankProb_eq, rankParam_coe]; norm_num
  have hmix : ∀ u, 0 < adaptiveMixProb hN n r hr π_old u := fun u ↦ by
    rw [adaptiveMixProb_def, Fin.sum_univ_three]
    fin_cases u <;> simp only [hcond] <;> dsimp [n, r, π_old] <;> norm_num
  refine ⟨hπ_nn, hπ_sum, hmix, emMStep_nonneg hN n r hr hπ_nn,
    sum_emMStep_eq_one (by decide) hN n r hr π_old (fun u ↦ (hmix u).ne'),
    em_monotone_logLik (by decide) hN n r hr hπ_nn hπ_sum hmix⟩

/-- Non-vacuity witness for heterogeneous MLE uniqueness (`M = 3`, `N = 3`, strictly
heterogeneous sample sizes `n = ![2, 3, 4]`, `r = ![0, 1, 3]`): the likelihood kernel is
triangular and full-rank, yielding a unique KKT global maximizer. -/
theorem adaptive_mle_uniqueness_nonvacuous :
    let hN : 2 ≤ (3 : ℕ) := by decide
    let n : Fin 3 → ℕ := ![2, 3, 4]
    let r : Fin 3 → ℕ := ![0, 1, 3]
    let hr : ∀ u, r u < n u := fun u ↦ by fin_cases u <;> decide
    ∃! π : Fin 3 → ℝ,
      Optimization.SimplexMixture.IsMixtureKKT (adaptiveCondProb hN n r hr) 1 π ∧
        ∀ u, 0 < adaptiveMixProb hN n r hr π u := by
  intro hN n r hr
  let π₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hπ₀ : IsProbDist π₀ := ⟨fun _ ↦ by positivity, by simp [π₀]⟩
  have hcond : ∀ u k, adaptiveCondProb hN n r hr u k = ((n u - 1).choose (r u) : ℝ) *
      ((k.val : ℝ) / 2) ^ (r u) * (1 - (k.val : ℝ) / 2) ^ (n u - 1 - r u) := fun u k ↦ by
    rw [adaptiveCondProb_def, condRankProb_eq, rankParam_coe]; norm_num
  have hinj : ∀ v : Fin 3 → ℝ, ∑ k, v k = 0 →
      (∀ u, ∑ k, v k * adaptiveCondProb hN n r hr u k = 0) → v = 0 := by
    intro v _ hlin
    have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2
    simp only [Fin.sum_univ_three, hcond, n, r] at h0 h1 h2
    norm_num at h0 h1 h2
    ext k; fin_cases k <;> simp <;> linarith
  exact existsUnique_adaptiveMLE_of_injective (by decide) hN n r hr hinj hπ₀
    (uniformPrior_adaptiveMixProb_pos hN (by decide) n r hr)

end NonVacuity

end

end Papers.arxiv_2211_15743
