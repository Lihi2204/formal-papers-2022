module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.PerformanceDiff
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multiplicative Weights Policy Improvement, Convergence, and Spatial Decay

This module formalizes the log-ratio total-variation bound (`lem:log_tv`), the
entropy-regularized policy-improvement optimization objective and multiplicative weights update
(`eq:entropy_regu_Q`, `eq:policy_improvement_optimization`, `eq:mul_weights`), geometric convergence
and uniqueness of the stationary maximizer (`lem:mul_weights_convergence`), and spatial decay and
$\sigma'$-regularity of both finite iterates and the improved policy (`cor:q_policy_pi_p_decay`,
`lem:q-policy`).

## Main declarations

* `Papers.arxiv_2211_17116.exp_sub_one_le_two_mul`,
  `Papers.arxiv_2211_17116.pmfTvDist_le_of_abs_log_div_le`,
  `Papers.arxiv_2211_17116.pmfTvDist_le_of_isSigmaRegular_log_diff`: log-ratio total-variation
  inequality (`lem:log_tv`).
* `Papers.arxiv_2211_17116.policyImproveObj`, `Papers.arxiv_2211_17116.mwExpectedQ`,
  `Papers.arxiv_2211_17116.mwStep`, `Papers.arxiv_2211_17116.mwIter`,
  `Papers.arxiv_2211_17116.IsImproveStationary`,
  `Papers.arxiv_2211_17116.exists_max_policyImproveObj`,
  `Papers.arxiv_2211_17116.isImproveStationary_of_isMax_policyImproveObj`: policy-improvement
  variational objective, multiplicative weights dynamics, existence of global maximizers, and
  first-order Gibbs stationarity.
* `Papers.arxiv_2211_17116.isSigmaRegular_mwStep_one_div`,
  `Papers.arxiv_2211_17116.mwIter_one_div_dist_le`,
  `Papers.arxiv_2211_17116.tendsto_mwIter_one_div`,
  `Papers.arxiv_2211_17116.existsUnique_max_policyImproveObj`: contraction, unique global
  maximizer, and geometric convergence (`lem:mul_weights_convergence`).
* `Papers.arxiv_2211_17116.cor_q_policy_pi_p_decay`,
  `Papers.arxiv_2211_17116.lem_q_policy`: spatial decay and $\sigma'$-regularity of
  multiplicative weights iterates (`cor:q_policy_pi_p_decay`) and the limiting optimal policy
  (`lem:q-policy`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Appendix C.1 / C.2.
* Appendix C.3: proof of .
* Appendix C.4: proof of .

## Formalization Notes

*  yields decay constant $\max(4, 2^{\mu+1})\nu'$ for all
  $\mu > 0$ and $2^{\mu+1}\nu'$ when $\mu \ge 1$; both general and $\mu \ge 1$ specializations are
  provided.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset ProbabilityTheory InformationTheory Filter

namespace Papers.arxiv_2211_17116

section LogTVBound

/-- Elementary exponential bound $e^x - 1 \le 2x$ for $0 \le x \le 1/2$. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hneg := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at hneg
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1mx : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - x ≤ (Real.exp x)⁻¹) hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
  have hexp_le : Real.exp x ≤ 2 := by
    have : (1 / 2 : ℝ) * Real.exp x ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1mx hexp_pos.le).trans hprod
    linarith
  have hsub : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  exact hsub.trans (mul_le_mul_of_nonneg_left hexp_le hx0 |>.trans_eq (mul_comm x 2))

/-- Total-variation bound from log-probability-ratio bounds (`lem:log_tv`). -/
theorem pmfTvDist_le_of_abs_log_div_le {α : Type*} [Fintype α] {d d' : PMF α} {c ε : ℝ}
    (_hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hd_pos : ∀ a : α, 0 < (d a).toReal) (hd'_pos : ∀ a : α, 0 < (d' a).toReal)
    (_hd : ∀ a b : α, |Real.log (d a).toReal - Real.log (d b).toReal| ≤ c)
    (hd' : ∀ a b : α, |Real.log (d' a).toReal - Real.log (d' b).toReal| ≤ c)
    (hdiff : ∀ a b : α,
      |(Real.log (d a).toReal - Real.log (d b).toReal) -
        (Real.log (d' a).toReal - Real.log (d' b).toReal)| ≤ ε) :
    pmfTvDist d d' ≤ (1 / 2 : ℝ) * (Fintype.card α : ℝ) ^ 2 * Real.exp c * (Real.exp ε - 1) := by
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hratio_diff : ∀ a b : α,
      |(d b).toReal / (d a).toReal - (d' b).toReal / (d' a).toReal| ≤
        Real.exp c * (Real.exp ε - 1) := by
    intro a b
    set u := (d b).toReal / (d a).toReal
    set v := (d' b).toReal / (d' a).toReal
    have hu_pos : 0 < u := div_pos (hd_pos b) (hd_pos a)
    have hv_pos : 0 < v := div_pos (hd'_pos b) (hd'_pos a)
    have hlog_uv : Real.log (u / v) =
        (Real.log (d b).toReal - Real.log (d a).toReal) -
          (Real.log (d' b).toReal - Real.log (d' a).toReal) := by
      rw [Real.log_div hu_pos.ne' hv_pos.ne',
        Real.log_div (hd_pos b).ne' (hd_pos a).ne',
        Real.log_div (hd'_pos b).ne' (hd'_pos a).ne']
    have habs_log : |Real.log (u / v)| ≤ ε := hlog_uv ▸ hdiff b a
    have huv_le : u / v ≤ Real.exp ε := by
      have := Real.exp_le_exp.mpr (abs_le.mp habs_log).2
      rwa [Real.exp_log (div_pos hu_pos hv_pos)] at this
    have hle_uv : Real.exp (-ε) ≤ u / v := by
      have := Real.exp_le_exp.mpr (abs_le.mp habs_log).1
      rwa [Real.exp_log (div_pos hu_pos hv_pos)] at this
    have hneg_exp : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
      rw [Real.exp_neg]
      have h1 : 1 - (Real.exp ε)⁻¹ = (Real.exp ε - 1) / Real.exp ε := by
        field_simp [(Real.exp_pos ε).ne']
      rw [h1]
      exact div_le_self (sub_nonneg.mpr hexp_ge) hexp_ge
    have hr_abs : |u / v - 1| ≤ Real.exp ε - 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hv_le : v ≤ Real.exp c := by
      have hlog_v : Real.log v = Real.log (d' b).toReal - Real.log (d' a).toReal :=
        Real.log_div (hd'_pos b).ne' (hd'_pos a).ne'
      have hv_bd : Real.log v ≤ c := hlog_v ▸ (abs_le.mp (hd' b a)).2
      simpa [Real.exp_log hv_pos] using Real.exp_le_exp.mpr hv_bd
    have hfac : u - v = v * (u / v - 1) := by field_simp [hv_pos.ne']
    rw [hfac, abs_mul, abs_of_pos hv_pos]
    exact mul_le_mul hv_le hr_abs (abs_nonneg _) (Real.exp_pos c).le
  have hpoint : ∀ a : α,
      |(d a).toReal - (d' a).toReal| ≤
        (Fintype.card α : ℝ) * Real.exp c * (Real.exp ε - 1) := by
    intro a
    set S := ∑ b : α, (d b).toReal / (d a).toReal
    set S' := ∑ b : α, (d' b).toReal / (d' a).toReal
    have hS : S = ((d a).toReal)⁻¹ := by
      simp only [S, ← Finset.sum_div, d.sum_toReal_eq_one, one_div]
    have hS' : S' = ((d' a).toReal)⁻¹ := by
      simp only [S', ← Finset.sum_div, d'.sum_toReal_eq_one, one_div]
    have hS_ge : 1 ≤ S := by
      rw [hS]
      exact one_le_inv₀ (hd_pos a) |>.mpr (d.isProbDist_toProbDist.le_one a)
    have hS'_ge : 1 ≤ S' := by
      rw [hS']
      exact one_le_inv₀ (hd'_pos a) |>.mpr (d'.isProbDist_toProbDist.le_one a)
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge
    have hS'_pos : 0 < S' := lt_of_lt_of_le zero_lt_one hS'_ge
    have hinv : (d a).toReal - (d' a).toReal = (S' - S) / (S * S') := by
      rw [hS, hS']
      field_simp [(hd_pos a).ne', (hd'_pos a).ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hS_pos hS'_pos)]
    have hSS' : 1 ≤ S * S' := by nlinarith
    calc |S' - S| / (S * S') ≤ |S' - S| := div_le_self (abs_nonneg _) hSS'
      _ = |∑ b : α, ((d b).toReal / (d a).toReal - (d' b).toReal / (d' a).toReal)| := by
          rw [abs_sub_comm, ← Finset.sum_sub_distrib]
      _ ≤ ∑ b : α, |(d b).toReal / (d a).toReal - (d' b).toReal / (d' a).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : α, Real.exp c * (Real.exp ε - 1) :=
          Finset.sum_le_sum fun b _ ↦ hratio_diff a b
      _ = (Fintype.card α : ℝ) * Real.exp c * (Real.exp ε - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [pmfTvDist_def, tvDistVec_apply]
  calc (1 / 2 : ℝ) * ∑ a : α, |(d a).toReal - (d' a).toReal|
      ≤ (1 / 2 : ℝ) * ∑ _a : α, (Fintype.card α : ℝ) * Real.exp c * (Real.exp ε - 1) := by
        gcongr with a
        exact hpoint a
    _ = (1 / 2 : ℝ) * (Fintype.card α : ℝ) ^ 2 * Real.exp c * (Real.exp ε - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Corollary of `pmfTvDist_le_of_abs_log_div_le` for `IsSigmaRegular` distributions. -/
lemma pmfTvDist_le_of_isSigmaRegular_log_diff {α : Type*} [Fintype α] {d d' : PMF α} {c ε : ℝ}
    (hε : 0 ≤ ε) (hd : IsSigmaRegular c d) (hd' : IsSigmaRegular c d')
    (hdiff : ∀ a b : α,
      |(Real.log (d a).toReal - Real.log (d b).toReal) -
        (Real.log (d' a).toReal - Real.log (d' b).toReal)| ≤ ε) :
    pmfTvDist d d' ≤ (1 / 2 : ℝ) * (Fintype.card α : ℝ) ^ 2 * Real.exp c * (Real.exp ε - 1) :=
  pmfTvDist_le_of_abs_log_div_le hd.sigma_nonneg hε hd.pos hd'.pos
    hd.abs_log_sub_log_le hd'.abs_log_sub_log_le hdiff

end LogTVBound

section PolicyImprovementMW

/-- Entropy-regularized policy-improvement objective at state `s` (`eq:entropy_regu_Q`,
`eq:policy_improvement_optimization`). -/
noncomputable def policyImproveObj {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) : ℝ :=
  ∑ a : JointAction A, (prodPMF π a).toReal * Q s a +
    τ * ∑ i : V, pmfShannonEntropyReal (π i)

lemma policyImproveObj_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) :
    policyImproveObj τ Q s π =
      ∑ a : JointAction A, (prodPMF π a).toReal * Q s a +
        τ * ∑ i : V, pmfShannonEntropyReal (π i) :=
  rfl

/-- Linking `policyImproveObj` to `NetworkMDP.policyStepEval`. -/
lemma policyImproveObj_eq_policyStepEval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (τ : ℝ) (v : JointState S → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) :
    policyImproveObj τ
        (fun u a ↦ M.globalReward u a +
          M.γ * ∑ s' : JointState S, (M.globalTrans u a s').toReal * v s') s π =
      M.policyStepEval τ v s π := by
  simp only [policyImproveObj_def, NetworkMDP.policyStepEval_def]

/-- Linking `policyImproveObj` on `M.qFn τ ζ` to `NetworkMDP.policyStepEval`. -/
lemma policyImproveObj_qFn_eq_policyStepEval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) :
    policyImproveObj τ (M.qFn τ ζ) s π = M.policyStepEval τ (M.valueFn τ ζ) s π := by
  simp only [policyImproveObj_def, NetworkMDP.policyStepEval_def, NetworkMDP.qFn_def]

/-- Expected $Q$-score of agent $i$'s action `a_i` under the complementary policy profile
$\pi_{-i}$: $\mathbb{E}_{a_{-i} \sim \pi_{-i}}[Q(s, a_{-i}, a_i)]$. -/
noncomputable def mwExpectedQ {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) : ℝ :=
  ∑ ao : OtherTypes A i,
    otherTypeDist (fun j ↦ (π j).toProbDist) i ao * Q s (extendProfile i a_i ao)

lemma mwExpectedQ_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) :
    mwExpectedQ Q s π i a_i =
      ∑ ao : OtherTypes A i,
        otherTypeDist (fun j ↦ (π j).toProbDist) i ao * Q s (extendProfile i a_i ao) :=
  rfl

/-- Single-agent slice decomposition of `policyImproveObj` at coordinate `i`. -/
lemma policyImproveObj_decompose {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) :
    policyImproveObj τ Q s π =
      (∑ a_i : A i, (π i a_i).toReal * mwExpectedQ Q s π i a_i +
        τ * pmfShannonEntropyReal (π i)) +
      τ * ∑ j ∈ Finset.univ.erase i, pmfShannonEntropyReal (π j) := by
  rw [policyImproveObj_def]
  have hQ : ∑ a : JointAction A, (prodPMF π a).toReal * Q s a =
      ∑ a_i : A i, (π i a_i).toReal * mwExpectedQ Q s π i a_i := by
    rw [sum_typeProfile_eq_sum_otherTypes i]
    refine Finset.sum_congr rfl fun a_i _ ↦ ?_
    rw [mwExpectedQ_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ao _ ↦ ?_
    rw [toReal_prodPMF_apply]
    have hprod : ∏ j : V, (π j (extendProfile i a_i ao j)).toReal =
        prodTypeDist (fun j ↦ (π j).toProbDist) (extendProfile i a_i ao) := rfl
    rw [hprod, prodTypeDist_extendProfile, PMF.toProbDist_apply, mul_assoc]
  have hEnt : ∑ j : V, pmfShannonEntropyReal (π j) =
      pmfShannonEntropyReal (π i) +
        ∑ j ∈ Finset.univ.erase i, pmfShannonEntropyReal (π j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ pmfShannonEntropyReal (π j))
      (Finset.mem_univ i)).symm
  rw [hQ, hEnt, mul_add]
  ring

/-- Unnormalized multiplicative-weights action weight
$\pi_i(a_i)^{1 - \eta\tau} \exp(\eta \mathbb{E}_{a_{-i} \sim \pi_{-i}}[Q(s, a_i, a_{-i})])$. -/
noncomputable def mwWeight {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) : ℝ :=
  (π i a_i).toReal ^ (1 - η * τ) * Real.exp (η * mwExpectedQ Q s π i a_i)

lemma mwWeight_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) :
    mwWeight τ η Q s π i a_i =
      (π i a_i).toReal ^ (1 - η * τ) * Real.exp (η * mwExpectedQ Q s π i a_i) :=
  rfl

lemma mwWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) :
    0 ≤ mwWeight τ η Q s π i a_i :=
  mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.exp_pos _).le

lemma sum_mwWeight_pos {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) :
    0 < ∑ b : A i, mwWeight τ η Q s π i b := by
  obtain ⟨a₀, ha₀⟩ := PMF.support_nonempty (π i)
  have ha₀_pos : 0 < (π i a₀).toReal := ENNReal.toReal_pos ha₀ ((π i).apply_ne_top a₀)
  have hw_pos : 0 < mwWeight τ η Q s π i a₀ :=
    mul_pos (Real.rpow_pos_of_pos ha₀_pos _) (Real.exp_pos _)
  exact Finset.sum_pos' (fun b _ ↦ mwWeight_nonneg τ η Q s π i b)
    ⟨a₀, Finset.mem_univ a₀, hw_pos⟩

lemma isProbDist_mwStep {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) :
    IsProbDist (fun a_i : A i ↦
      mwWeight τ η Q s π i a_i / ∑ b : A i, mwWeight τ η Q s π i b) := by
  have hZ := sum_mwWeight_pos τ η Q s π i
  refine isProbDist_iff.mpr ⟨fun a_i ↦ div_nonneg (mwWeight_nonneg τ η Q s π i a_i) hZ.le, ?_⟩
  rw [← Finset.sum_div, div_self hZ.ne']

/-- Single multiplicative-weights update step (`eq:mul_weights`). -/
noncomputable def mwStep {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) : ∀ i : V, PMF (A i) :=
  fun i ↦ (isProbDist_mwStep τ η Q s π i).toPMF

lemma mwStep_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) :
    mwStep τ η Q s π i = (isProbDist_mwStep τ η Q s π i).toPMF :=
  rfl

lemma toReal_mwStep_apply {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) (i : V) (a_i : A i) :
    (mwStep τ η Q s π i a_i).toReal =
      ((π i a_i).toReal ^ (1 - η * τ) * Real.exp (η * mwExpectedQ Q s π i a_i)) /
        ∑ b : A i,
          (π i b).toReal ^ (1 - η * τ) * Real.exp (η * mwExpectedQ Q s π i b) := by
  rw [mwStep_def, IsProbDist.toReal_toPMF_apply]
  rfl

/-- At step size $\eta = 1 / \tau$ ($\tau \ne 0$), `mwStep` reduces to `gibbsPMF`. -/
lemma mwStep_one_div {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : τ ≠ 0)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) (π : ∀ i : V, PMF (A i))
    (i : V) :
    mwStep τ (1 / τ) Q s π i = gibbsPMF τ (mwExpectedQ Q s π i) := by
  ext a_i
  rw [← ENNReal.toReal_eq_toReal_iff' ((mwStep τ (1 / τ) Q s π i).apply_ne_top a_i)
    ((gibbsPMF τ (mwExpectedQ Q s π i)).apply_ne_top a_i)]
  rw [toReal_mwStep_apply, toReal_gibbsPMF_apply, gibbsWeight_def]
  have hzero : 1 - (1 / τ) * τ = 0 := by field_simp [hτ]; ring
  have hexp : ∀ b : A i, (1 / τ) * mwExpectedQ Q s π i b = mwExpectedQ Q s π i b / τ :=
    fun b ↦ by ring
  simp_rw [hzero, Real.rpow_zero, one_mul, hexp]

/-- Iterative trajectory of the multiplicative-weights algorithm starting from `π₀`. -/
noncomputable def mwIter {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π₀ : ∀ i : V, PMF (A i)) : ℕ → ∀ i : V, PMF (A i)
  | 0 => π₀
  | p + 1 => mwStep τ η Q s (mwIter τ η Q s π₀ p)

@[simp]
lemma mwIter_zero {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π₀ : ∀ i : V, PMF (A i)) :
    mwIter τ η Q s π₀ 0 = π₀ :=
  rfl

@[simp]
lemma mwIter_succ {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*} [∀ i, Fintype (A i)]
    (τ η : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π₀ : ∀ i : V, PMF (A i)) (p : ℕ) :
    mwIter τ η Q s π₀ (p + 1) = mwStep τ η Q s (mwIter τ η Q s π₀ p) :=
  rfl

lemma mwIter_one_div_succ {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : τ ≠ 0)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) (π₀ : ∀ i : V, PMF (A i))
    (p : ℕ) (i : V) :
    mwIter τ (1 / τ) Q s π₀ (p + 1) i =
      gibbsPMF τ (mwExpectedQ Q s (mwIter τ (1 / τ) Q s π₀ p) i) := by
  rw [mwIter_succ, mwStep_one_div hτ]

/-- First-order Gibbs stationarity for the policy-improvement problem at state `s`. -/
def IsImproveStationary {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ : ℝ)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) (π : ∀ i : V, PMF (A i)) : Prop :=
  ∀ i : V, π i = gibbsPMF τ (mwExpectedQ Q s π i)

lemma isImproveStationary_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (τ : ℝ)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) (π : ∀ i : V, PMF (A i)) :
    IsImproveStationary τ Q s π = ∀ i : V, π i = gibbsPMF τ (mwExpectedQ Q s π i) :=
  rfl

private noncomputable def simplexToPMFVec {V : Type*} {A : V → Type*} [∀ i, Fintype (A i)]
    (x : ∀ i : V, Convexity.StdSimplex ℝ (A i)) : ∀ i : V, PMF (A i) :=
  fun i ↦ (isProbDist_weights (x i)).toPMF

private lemma continuous_simplexPolicyImproveObj {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ i, Fintype (A i)] (τ : ℝ)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) :
    Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      policyImproveObj τ Q s (simplexToPMFVec x)) := by
  have hcoord : ∀ i : V, ∀ a_i : A i,
      Continuous (fun x : ∀ j : V, Convexity.StdSimplex ℝ (A j) ↦
        ((x i).weights a_i : ℝ)) := by
    intro i a_i
    exact ((continuous_apply a_i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).continuous).comp
      (continuous_apply i)
  have hterm1 : Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      ∑ a : JointAction A, (∏ i : V, ((x i).weights (a i) : ℝ)) * Q s a) :=
    continuous_finsetSum _ fun a _ ↦
      (continuous_finsetProd _ fun i _ ↦ hcoord i (a i)).mul continuous_const
  have hterm2 : Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      τ * ∑ i : V, ∑ a_i : A i, Real.negMulLog ((x i).weights a_i)) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun a_i _ ↦ Real.continuous_negMulLog.comp (hcoord i a_i))
  refine (hterm1.add hterm2).congr fun x ↦ ?_
  simp only [Pi.add_apply, policyImproveObj_def, simplexToPMFVec, toReal_prodPMF_apply,
    IsProbDist.toReal_toPMF_apply, pmfShannonEntropyReal_def]

/-- Existence of a global maximizer of `policyImproveObj τ Q s` over product policies. -/
theorem exists_max_policyImproveObj {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (τ : ℝ) (Q : JointState S → JointAction A → ℝ) (s : JointState S) :
    ∃ π₀ : ∀ i : V, PMF (A i), ∀ π : ∀ i : V, PMF (A i),
      policyImproveObj τ Q s π ≤ policyImproveObj τ Q s π₀ := by
  have : ∀ i : V, Nonempty (Convexity.StdSimplex ℝ (A i)) := fun i ↦
    let ⟨x, _⟩ :=
      isProbDist_iff_mem_stdSimplex.mp (PMF.pure (Classical.arbitrary (A i))).isProbDist_toProbDist
    ⟨x⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_simplexPolicyImproveObj τ Q s).continuousOn
  refine ⟨simplexToPMFVec x₀, fun π ↦ ?_⟩
  have hx : ∀ i : V, ∃ x_i : Convexity.StdSimplex ℝ (A i),
      ⇑x_i.weights = (π i).toProbDist := fun i ↦
    isProbDist_iff_mem_stdSimplex.mp (π i).isProbDist_toProbDist
  choose x hx using hx
  have hpi : simplexToPMFVec x = π := funext fun i ↦ PMF.ext fun a_i ↦ by
    change (isProbDist_weights (x i)).toPMF a_i = π i a_i
    rw [IsProbDist.toPMF_apply, hx i, PMF.toProbDist_apply,
      ENNReal.ofReal_toReal ((π i).apply_ne_top a_i)]
  rw [← hpi]
  exact hx₀ (Set.mem_univ x)

/-- For $\tau > 0$, any global maximizer of `policyImproveObj τ Q s` satisfies
`IsImproveStationary τ Q s`. -/
theorem isImproveStationary_of_isMax_policyImproveObj {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 0 < τ) (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    {π : ∀ i : V, PMF (A i)} (hmax : ∀ π', policyImproveObj τ Q s π' ≤ policyImproveObj τ Q s π) :
    IsImproveStationary τ Q s π := by
  intro i
  let q := mwExpectedQ Q s π i
  let π' : ∀ j : V, PMF (A j) := Function.update π i (gibbsPMF τ q)
  have hq' : mwExpectedQ Q s π' i = q := by
    ext a_i
    simp only [mwExpectedQ_def, otherTypeDist_apply, q]
    refine Finset.sum_congr rfl fun ao _ ↦ congrArg (· * Q s (extendProfile i a_i ao)) ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [π', j.2]
  have hent_eq : ∑ j ∈ Finset.univ.erase i, pmfShannonEntropyReal (π' j) =
      ∑ j ∈ Finset.univ.erase i, pmfShannonEntropyReal (π j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [π', hji]
  have hle := hmax π'
  rw [policyImproveObj_decompose τ Q s π' i, policyImproveObj_decompose τ Q s π i, hq', hent_eq]
    at hle
  have hpi'_i : π' i = gibbsPMF τ q := Function.update_self i (gibbsPMF τ q) π
  have hgap_zero :
      softMax τ q -
        (∑ a_i : A i, (gibbsPMF τ q a_i).toReal * q a_i +
          τ * ∑ a_i : A i, Real.negMulLog (gibbsPMF τ q a_i).toReal) = 0 :=
    (softMax_sub_expectation_add_entropy_eq_zero_iff hτ q (gibbsPMF τ q)).mpr rfl
  have hsoft_eq :
      ∑ a_i : A i, (π' i a_i).toReal * q a_i + τ * pmfShannonEntropyReal (π' i) =
        softMax τ q := by
    rw [hpi'_i, pmfShannonEntropyReal_def]
    linarith
  have hupper :
      ∑ a_i : A i, (π i a_i).toReal * q a_i + τ * pmfShannonEntropyReal (π i) ≤ softMax τ q := by
    rw [pmfShannonEntropyReal_def]
    exact expectation_add_entropy_le_softMax hτ q (π i)
  have hgap_pi :
      softMax τ q -
        (∑ a_i : A i, (π i a_i).toReal * q a_i +
          τ * ∑ a_i : A i, Real.negMulLog (π i a_i).toReal) = 0 := by
    rw [← pmfShannonEntropyReal_def]
    linarith
  exact (softMax_sub_expectation_add_entropy_eq_zero_iff hτ q (π i)).mp hgap_pi

end PolicyImprovementMW

section MWConvergence

private lemma pmfTvDist_eq_zero {α : Type*} [Fintype α] {p q : PMF α}
    (h : pmfTvDist p q ≤ 0) : p = q := by
  have h0 : pmfTvDist p q = 0 := le_antisymm h (pmfTvDist_nonneg p q)
  rw [pmfTvDist_def, tvDistVec_eq_zero_iff] at h0
  ext x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp (congr_fun h0 x)

private lemma log_sub_log_gibbsPMF {α : Type*} [Fintype α] [Nonempty α] (τ : ℝ) (q : α → ℝ)
    (a b : α) :
    Real.log (gibbsPMF τ q a).toReal - Real.log (gibbsPMF τ q b).toReal = (q a - q b) / τ := by
  rw [toReal_gibbsPMF_apply, toReal_gibbsPMF_apply]
  have ha := gibbsWeight_pos τ q a
  have hb := gibbsWeight_pos τ q b
  rw [← Real.log_div ha.ne' hb.ne', gibbsWeight_def, gibbsWeight_def]
  have hZ : 0 < ∑ c : α, Real.exp (q c / τ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hdiv : (Real.exp (q a / τ) / ∑ c : α, Real.exp (q c / τ)) /
      (Real.exp (q b / τ) / ∑ c : α, Real.exp (q c / τ)) = Real.exp ((q a - q b) / τ) := by
    rw [div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub, sub_div]
  rw [hdiv, Real.log_exp]

private lemma row_sum_le_of_isDecayMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    {nuH μ : ℝ} {H : Matrix V V ℝ} (hH : IsDecayMatrix G nuH μ H) (i : V) :
    ∑ ℓ : V, H i ℓ ≤ nuH := by
  calc ∑ ℓ : V, H i ℓ
      ≤ ∑ ℓ : V, H i ℓ * ((G.dist i ℓ : ℝ) + 1) ^ μ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ le_mul_of_one_le_right (hH.2.2.1 i ℓ) ?_
        exact Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist i ℓ from Nat.cast_nonneg _])
          hH.2.1.le
    _ ≤ nuH := hH.2.2.2.2.1 i

/-- Regularity of `gibbsPMF τ (mwExpectedQ Qglob s π i)` for `IsQDecay` local `Q`-functions:
$\sigma' = \frac{\nu'}{n\tau}$. -/
theorem isSigmaRegular_gibbs_mwExpectedQ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ} (hτ : 0 < τ)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (s : JointState S) (π : ∀ i : V, PMF (A i)) (i : V) :
    IsSigmaRegular (ν' / ((Fintype.card V : ℝ) * τ))
      (gibbsPMF τ (mwExpectedQ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π i)) := by
  have hnpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  have hcol : ∑ ℓ : V, qInterMat Q ℓ i ≤ ν' := by
    calc ∑ ℓ : V, qInterMat Q ℓ i
        ≤ ∑ ℓ : V, qInterMat Q ℓ i * ((G.dist ℓ i : ℝ) + 1) ^ μ := by
          refine Finset.sum_le_sum fun ℓ _ ↦ le_mul_of_one_le_right (hQ.2.2.1 ℓ i) ?_
          exact Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ G.dist ℓ i from Nat.cast_nonneg _])
            hQ.2.1.le
      _ ≤ ν' := hQ.2.2.2.2.2 i
  have hq_diff : ∀ a_i a_i' : A i,
      mwExpectedQ Qglob s π i a_i - mwExpectedQ Qglob s π i a_i' ≤
        ν' / (Fintype.card V : ℝ) := by
    intro a_i a_i'
    rw [mwExpectedQ_def, mwExpectedQ_def, ← Finset.sum_sub_distrib]
    calc ∑ ao : OtherTypes A i,
          (otherTypeDist (fun j ↦ (π j).toProbDist) i ao * Qglob s (extendProfile i a_i ao) -
            otherTypeDist (fun j ↦ (π j).toProbDist) i ao * Qglob s (extendProfile i a_i' ao))
        = ∑ ao : OtherTypes A i, otherTypeDist (fun j ↦ (π j).toProbDist) i ao *
            (Qglob s (extendProfile i a_i ao) - Qglob s (extendProfile i a_i' ao)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ ao : OtherTypes A i, otherTypeDist (fun j ↦ (π j).toProbDist) i ao *
            (ν' / (Fintype.card V : ℝ)) := by
          refine Finset.sum_le_sum fun ao _ ↦ mul_le_mul_of_nonneg_left ?_
            (otherTypeDist_nonneg (fun j ↦ (π j).toProbDist_nonneg) i ao)
          have hrew : Qglob s (extendProfile i a_i ao) - Qglob s (extendProfile i a_i' ao) =
              (∑ ℓ : V, (Q ℓ s (extendProfile i a_i ao) - Q ℓ s (extendProfile i a_i' ao))) /
                (Fintype.card V : ℝ) := by
            simp only [Qglob, ← sub_div, ← Finset.sum_sub_distrib]
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ hnpos.le
          calc ∑ ℓ : V, (Q ℓ s (extendProfile i a_i ao) - Q ℓ s (extendProfile i a_i' ao))
              ≤ ∑ ℓ : V, |Q ℓ s (extendProfile i a_i ao) - Q ℓ s (extendProfile i a_i' ao)| :=
                Finset.sum_le_sum fun ℓ _ ↦ le_abs_self _
            _ ≤ ∑ ℓ : V, qInterMat Q ℓ i :=
                Finset.sum_le_sum fun ℓ _ ↦ abs_sub_le_qInterMat Q ℓ i
                  fun k hk ↦ ⟨rfl, by simp [hk]⟩
            _ ≤ ν' := hcol
      _ = ν' / (Fintype.card V : ℝ) := by
          rw [← Finset.sum_mul, sum_otherTypeDist (fun j ↦ (π j).isProbDist_toProbDist) i, one_mul]
  intro a_i a_i'
  rw [toReal_gibbsPMF_apply, toReal_gibbsPMF_apply]
  have hexp_le : Real.exp ((mwExpectedQ Qglob s π i a_i - mwExpectedQ Qglob s π i a_i') / τ) ≤
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hq_diff a_i a_i') hτ.le
  have hfac : gibbsWeight τ (mwExpectedQ Qglob s π i) a_i =
      Real.exp ((mwExpectedQ Qglob s π i a_i - mwExpectedQ Qglob s π i a_i') / τ) *
        gibbsWeight τ (mwExpectedQ Qglob s π i) a_i' := by
    simp only [gibbsWeight_def]
    rw [sub_div, Real.exp_sub, div_mul_div_cancel₀ (Real.exp_pos _).ne']
  rw [hfac]
  exact mul_le_mul_of_nonneg_right hexp_le (gibbsWeight_nonneg _ _ _)

/-- Regularity of `mwStep τ (1 / τ)` for `IsQDecay` local `Q`-functions. -/
theorem isSigmaRegular_mwStep_one_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ} (hτ : 0 < τ)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (s : JointState S) (π : ∀ i : V, PMF (A i)) (i : V) :
    IsSigmaRegular (ν' / ((Fintype.card V : ℝ) * τ))
      (mwStep τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π i) := by
  rw [mwStep_one_div hτ.ne']
  exact isSigmaRegular_gibbs_mwExpectedQ hτ hQ s π i

private lemma abs_mwExpectedQ_diff_policy_le {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    (Q : JointState S → JointAction A → ℝ) (s : JointState S)
    (π π' : ∀ i : V, PMF (A i)) (i : V) (a_i a_i' : A i) :
    |(mwExpectedQ Q s π i a_i - mwExpectedQ Q s π i a_i') -
        (mwExpectedQ Q s π' i a_i - mwExpectedQ Q s π' i a_i')| ≤
      ∑ ℓ : V, pmfTvDist (π ℓ) (π' ℓ) * qSecondInterMat Q i ℓ := by
  let f : JointAction A → ℝ :=
    fun a ↦ Q s (Function.update a i a_i) - Q s (Function.update a i a_i')
  have hexpect : ∀ p : ∀ k : V, PMF (A k),
      ∑ a : JointAction A, (prodPMF p a).toReal * f a =
        mwExpectedQ Q s p i a_i - mwExpectedQ Q s p i a_i' := fun p ↦ by
    rw [sum_typeProfile_eq_sum_otherTypes i]
    have hpt : ∀ b_i : A i, ∀ ao : OtherTypes A i,
        (prodPMF p (extendProfile i b_i ao)).toReal * f (extendProfile i b_i ao) =
          (p i b_i).toReal * (otherTypeDist (fun j ↦ (p j).toProbDist) i ao *
            (Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao))) := by
      intro b_i ao
      rw [toReal_prodPMF_apply]
      have hprod : ∏ j : V, (p j (extendProfile i b_i ao j)).toReal =
          prodTypeDist (fun j ↦ (p j).toProbDist) (extendProfile i b_i ao) := rfl
      have hup1 : Function.update (extendProfile i b_i ao) i a_i = extendProfile i a_i ao := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · simp
        · simp [hki]
      have hup2 : Function.update (extendProfile i b_i ao) i a_i' = extendProfile i a_i' ao := by
        ext k
        rcases eq_or_ne k i with rfl | hki
        · simp
        · simp [hki]
      rw [hprod, prodTypeDist_extendProfile, PMF.toProbDist_apply]
      dsimp only [f]
      rw [hup1, hup2]
      ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
      mwExpectedQ_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ao _ ↦ by ring
  rw [← hexpect π, ← hexpect π']
  let δ : V → ℝ := fun ℓ ↦ if ℓ = i then 0 else qSecondInterMat Q i ℓ
  have hδ0 : ∀ ℓ : V, 0 ≤ δ ℓ := fun ℓ ↦ by
    dsimp only [δ]; split_ifs <;> [exact le_rfl; exact qSecondInterMat_nonneg Q i ℓ]
  have hf : ∀ ℓ : V, ∀ a a' : JointAction A,
      (∀ k, k ≠ ℓ → a k = a' k) → |f a - f a'| ≤ δ ℓ := by
    intro ℓ a a' haa'
    dsimp only [δ, f]
    by_cases hℓi : ℓ = i
    · subst hℓi
      have h1 : Function.update a ℓ a_i = Function.update a' ℓ a_i := by
        ext k
        rcases eq_or_ne k ℓ with rfl | hk
        · simp
        · simp [hk, haa' k hk]
      have h2 : Function.update a ℓ a_i' = Function.update a' ℓ a_i' := by
        ext k
        rcases eq_or_ne k ℓ with rfl | hk
        · simp
        · simp [hk, haa' k hk]
      simp [h1, h2]
    · simp only [hℓi, ↓reduceIte]
      refine abs_secondDiff_le_qSecondInterMat Q i ℓ
        (s₁ := s) (s₂ := s) (s₃ := s) (s₄ := s)
        (a₁ := Function.update a i a_i) (a₂ := Function.update a i a_i')
        (a₃ := Function.update a' i a_i) (a₄ := Function.update a' i a_i') ?_ ?_
      · intro k hk
        simp [hk]
      · intro k hk
        refine ⟨rfl, ?_, rfl, ?_⟩
        · rcases eq_or_ne k i with rfl | hki
          · simp
          · simp [hki, haa' k hk]
        · rcases eq_or_ne k i with rfl | hki
          · simp
          · simp [hki, haa' k hk]
  refine (pmfTvDist_prodPMF_expect_le π π' f hδ0 hf).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (pmfTvDist_nonneg (π ℓ) (π' ℓ))
  dsimp only [δ]
  split_ifs <;> [exact qSecondInterMat_nonneg Q i ℓ; exact le_rfl]

private lemma abs_mwExpectedQ_diff_state_le {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    (Q : JointState S → JointAction A → ℝ) {s s' : JointState S} {j : V}
    (hs : ∀ k, k ≠ j → s k = s' k) (π : ∀ i : V, PMF (A i)) (i : V) (a_i a_i' : A i) :
    |(mwExpectedQ Q s π i a_i - mwExpectedQ Q s π i a_i') -
        (mwExpectedQ Q s' π i a_i - mwExpectedQ Q s' π i a_i')| ≤
      qSecondInterMat Q i j := by
  simp only [mwExpectedQ_def, ← Finset.sum_sub_distrib]
  have hrew : ∑ ao : OtherTypes A i,
        ((otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s (extendProfile i a_i ao) -
          otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s (extendProfile i a_i' ao)) -
         (otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s' (extendProfile i a_i ao) -
          otherTypeDist (fun k ↦ (π k).toProbDist) i ao * Q s' (extendProfile i a_i' ao))) =
      ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
        ((Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao)) -
         (Q s' (extendProfile i a_i ao) - Q s' (extendProfile i a_i' ao))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  calc |∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
          ((Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao)) -
           (Q s' (extendProfile i a_i ao) - Q s' (extendProfile i a_i' ao)))|
      ≤ ∑ ao : OtherTypes A i, |otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
          ((Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao)) -
           (Q s' (extendProfile i a_i ao) - Q s' (extendProfile i a_i' ao)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
          |(Q s (extendProfile i a_i ao) - Q s (extendProfile i a_i' ao)) -
           (Q s' (extendProfile i a_i ao) - Q s' (extendProfile i a_i' ao))| := by
        refine Finset.sum_congr rfl fun ao _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (otherTypeDist_nonneg (fun k ↦ (π k).toProbDist_nonneg) i ao)]
    _ ≤ ∑ ao : OtherTypes A i, otherTypeDist (fun k ↦ (π k).toProbDist) i ao *
          qSecondInterMat Q i j := by
        refine Finset.sum_le_sum fun ao _ ↦ mul_le_mul_of_nonneg_left ?_
          (otherTypeDist_nonneg (fun k ↦ (π k).toProbDist_nonneg) i ao)
        exact abs_secondDiff_le_qSecondInterMat Q i j
          (fun k hk ↦ ⟨rfl, by simp [hk], rfl, by simp [hk]⟩)
          (fun k hk ↦ ⟨hs k hk, rfl, hs k hk, rfl⟩)
    _ = qSecondInterMat Q i j := by
        rw [← Finset.sum_mul, sum_otherTypeDist (fun k ↦ (π k).isProbDist_toProbDist) i, one_mul]

/-- Single-step total-variation contraction of `mwStep τ (1 / τ)`. -/
theorem pmfTvDist_mwStep_one_div_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h2 : 2 * nuH ≤ τ) (s : JointState S) (π π' : ∀ i : V, PMF (A i)) (i : V) :
    pmfTvDist
        (mwStep τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π i)
        (mwStep τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' i) ≤
      ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : V ↦ pmfTvDist (π j) (π' j)) := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let σ' : ℝ := ν' / ((Fintype.card V : ℝ) * τ)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : V ↦ pmfTvDist (π j) (π' j))
  have hM_nn : 0 ≤ M :=
    (pmfTvDist_nonneg (π (Classical.arbitrary V)) _).trans
      (Finset.le_sup' (fun j : V ↦ pmfTvDist (π j) (π' j))
        (Finset.mem_univ (Classical.arbitrary V)))
  have hM_le : M ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ pmfTvDist_le_one (π j) (π' j)
  let ε : ℝ := M * nuH / τ
  have hε_nn : 0 ≤ ε := div_nonneg (mul_nonneg hM_nn hH.1) hτ.le
  have hε_half : ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hτ]
    calc M * nuH ≤ 1 * nuH := mul_le_mul_of_nonneg_right hM_le hH.1
      _ = nuH := one_mul _
      _ ≤ (1 / 2 : ℝ) * τ := by linarith
  have hreg := isSigmaRegular_mwStep_one_div hτ hQ s π i
  have hreg' := isSigmaRegular_mwStep_one_div hτ hQ s π' i
  have hdiff : ∀ a b : A i,
      |(Real.log (mwStep τ (1 / τ) Qglob s π i a).toReal -
          Real.log (mwStep τ (1 / τ) Qglob s π i b).toReal) -
        (Real.log (mwStep τ (1 / τ) Qglob s π' i a).toReal -
          Real.log (mwStep τ (1 / τ) Qglob s π' i b).toReal)| ≤ ε := by
    intro a b
    simp_rw [mwStep_one_div hτ.ne', log_sub_log_gibbsPMF]
    rw [← sub_div, abs_div, abs_of_pos hτ]
    refine div_le_div_of_nonneg_right ?_ hτ.le
    calc |(mwExpectedQ Qglob s π i a - mwExpectedQ Qglob s π i b) -
            (mwExpectedQ Qglob s π' i a - mwExpectedQ Qglob s π' i b)|
        ≤ ∑ ℓ : V, pmfTvDist (π ℓ) (π' ℓ) * qSecondInterMat Qglob i ℓ :=
          abs_mwExpectedQ_diff_policy_le Qglob s π π' i a b
      _ ≤ ∑ ℓ : V, M * qSecondInterMat Qglob i ℓ :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun j : V ↦ pmfTvDist (π j) (π' j)) (Finset.mem_univ ℓ))
            (hH.2.2.1 i ℓ)
      _ = M * ∑ ℓ : V, qSecondInterMat Qglob i ℓ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * nuH := mul_le_mul_of_nonneg_left (row_sum_le_of_isDecayMatrix hH i) hM_nn
  have htv := pmfTvDist_le_of_isSigmaRegular_log_diff hε_nn hreg hreg' hdiff
  have hexp := exp_sub_one_le_two_mul hε_nn hε_half
  have hcard : (Fintype.card (A i) : ℝ) ^ 2 ≤ (actionMax A : ℝ) ^ 2 := by
    gcongr
    exact Nat.cast_le.mpr (card_le_actionMax A i)
  calc pmfTvDist (mwStep τ (1 / τ) Qglob s π i) (mwStep τ (1 / τ) Qglob s π' i)
      ≤ (1 / 2 : ℝ) * (Fintype.card (A i) : ℝ) ^ 2 * Real.exp σ' * (Real.exp ε - 1) := htv
    _ ≤ (1 / 2 : ℝ) * (actionMax A : ℝ) ^ 2 * Real.exp σ' * (2 * ε) := by
        gcongr
        exact sub_nonneg.mpr (Real.one_le_exp hε_nn)
    _ = ((actionMax A : ℝ) ^ 2 * Real.exp σ' * nuH / τ) * M := by
        dsimp only [ε]
        ring

/-- Geometric iteration contraction for two runs of `mwIter τ (1 / τ)`
(`lem:mul_weights_convergence`). -/
theorem mwIter_one_div_dist_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h2 : 2 * nuH ≤ τ) (s : JointState S)
    (π₀ π₁ : ∀ i : V, PMF (A i)) (p : ℕ) (i : V) :
    pmfTvDist
        (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
        (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₁ p i) ≤
      ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ) ^ p := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let r : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ
  have hr_nn : 0 ≤ r := by positivity [hH.1]
  have hsup : ∀ q : ℕ, ∀ j : V,
      pmfTvDist (mwIter τ (1 / τ) Qglob s π₀ q j) (mwIter τ (1 / τ) Qglob s π₁ q j) ≤ r ^ q := by
    intro q
    induction q with
    | zero =>
      intro j
      simpa using pmfTvDist_le_one (π₀ j) (π₁ j)
    | succ q ih =>
      intro j
      rw [mwIter_succ, mwIter_succ]
      have hstep := pmfTvDist_mwStep_one_div_le hQ hH hτ h2 s
        (mwIter τ (1 / τ) Qglob s π₀ q) (mwIter τ (1 / τ) Qglob s π₁ q) j
      refine hstep.trans ?_
      calc r * Finset.univ.sup' Finset.univ_nonempty (fun k : V ↦
            pmfTvDist (mwIter τ (1 / τ) Qglob s π₀ q k) (mwIter τ (1 / τ) Qglob s π₁ q k))
          ≤ r * r ^ q := by
            refine mul_le_mul_of_nonneg_left (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
              hr_nn
            exact ih k
        _ = r ^ (q + 1) := (pow_succ' r q).symm
  exact hsup p i

private lemma mwIter_one_div_stationary {V : Type*} [Fintype V] [DecidableEq V]
    {S A : V → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : τ ≠ 0)
    (Q : JointState S → JointAction A → ℝ) (s : JointState S) {ζ : ∀ i : V, PMF (A i)}
    (hζ : IsImproveStationary τ Q s ζ) (p : ℕ) :
    mwIter τ (1 / τ) Q s ζ p = ζ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    ext i
    rw [mwIter_succ, ih, mwStep_one_div hτ, ← hζ i]

/-- Uniqueness of the global maximizer of `policyImproveObj` under the multiplicative-weights
contraction condition (`lem:mul_weights_convergence`). -/
theorem existsUnique_max_policyImproveObj {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h2 : 2 * nuH ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ) (s : JointState S) :
    ∃! π : ∀ i : V, PMF (A i), ∀ π' : ∀ i : V, PMF (A i),
      policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let r : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ
  have hr_nn : 0 ≤ r := by positivity [hH.1]
  have hr_lt : r < 1 := (div_lt_one hτ).mpr hr
  obtain ⟨π₀, hπ₀⟩ := exists_max_policyImproveObj τ Qglob s
  refine ⟨π₀, hπ₀, fun π₁ hπ₁ ↦ ?_⟩
  have hs0 : IsImproveStationary τ Qglob s π₀ :=
    isImproveStationary_of_isMax_policyImproveObj hτ Qglob s hπ₀
  have hs1 : IsImproveStationary τ Qglob s π₁ :=
    isImproveStationary_of_isMax_policyImproveObj hτ Qglob s hπ₁
  ext i x
  have hle : ∀ p : ℕ, pmfTvDist (π₁ i) (π₀ i) ≤ r ^ p := fun p ↦ by
    have hd := mwIter_one_div_dist_le hQ hH hτ h2 s π₁ π₀ p i
    rwa [mwIter_one_div_stationary hτ.ne' Qglob s hs1 p,
      mwIter_one_div_stationary hτ.ne' Qglob s hs0 p] at hd
  have htend : Filter.Tendsto (fun p : ℕ ↦ r ^ p) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  rw [pmfTvDist_eq_zero (ge_of_tendsto htend (Filter.Eventually.of_forall hle))]

/-- Geometric convergence of `mwIter τ (1 / τ)` from any initializer `π₀` to any maximizer `ζ`
(`lem:mul_weights_convergence`). -/
theorem tendsto_mwIter_one_div {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h2 : 2 * nuH ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ)
    (s : JointState S) (π₀ : ∀ i : V, PMF (A i)) {ζ : ∀ i : V, PMF (A i)}
    (hζ : ∀ π' : ∀ i : V, PMF (A i),
      policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s ζ) :
    (∀ (p : ℕ) (i : V),
      pmfTvDist
          (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
          (ζ i) ≤
        ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ) ^ p) ∧
      ∀ i : V, Filter.Tendsto (fun p : ℕ ↦
        pmfTvDist
          (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
          (ζ i)) Filter.atTop (nhds 0) := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let r : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ
  have hr_nn : 0 ≤ r := by positivity [hH.1]
  have hr_lt : r < 1 := (div_lt_one hτ).mpr hr
  have hsζ : IsImproveStationary τ Qglob s ζ :=
    isImproveStationary_of_isMax_policyImproveObj hτ Qglob s hζ
  have hbound : ∀ (p : ℕ) (i : V),
      pmfTvDist (mwIter τ (1 / τ) Qglob s π₀ p i) (ζ i) ≤ r ^ p := fun p i ↦ by
    have hd := mwIter_one_div_dist_le hQ hH hτ h2 s π₀ ζ p i
    rwa [mwIter_one_div_stationary hτ.ne' Qglob s hsζ p] at hd
  refine ⟨hbound, fun i ↦ ?_⟩
  have htend : Filter.Tendsto (fun p : ℕ ↦ r ^ p) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  exact squeeze_zero (fun p ↦ pmfTvDist_nonneg _ _) (fun p ↦ hbound p i) htend

private lemma two_mul_le_of_two_mul_actionMax_lt {V : Type*} [Fintype V] [Nonempty V]
    (A : V → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {ν' nuH τ : ℝ} (hν' : 0 ≤ ν') (hnuH : 0 ≤ nuH) (hτ : 0 < τ)
    (hlt : 2 * nuH * (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) < τ) :
    2 * nuH ≤ τ ∧
      (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ := by
  have hA_ge : (1 : ℝ) ≤ (actionMax A : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ actionMax A := by exact_mod_cast actionMax_pos A
    nlinarith
  have hexp_ge : 1 ≤ Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) :=
    Real.one_le_exp (by positivity)
  have h2nuH : 2 * nuH ≤ 2 * nuH * (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by
    calc 2 * nuH ≤ (2 * nuH) * (actionMax A : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hA_ge
      _ ≤ (2 * nuH * (actionMax A : ℝ) ^ 2) *
          Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
  have hhalf : (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH ≤
      2 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by
    have hnn : 0 ≤ nuH * (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by
      positivity
    linarith
  exact ⟨h2nuH.trans hlt.le, hhalf.trans_lt hlt⟩

/-- Convergence of `mwIter τ (1 / τ)` under `2 * nuH * A_max^2 * exp(ν'/(nτ)) < τ`
(`lem:mul_weights_convergence`). -/
theorem tendsto_mwIter_one_div_of_two_mul_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ)
    (hlt : 2 * nuH * (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) < τ) (s : JointState S) :
    ∃! ζ : ∀ i : V, PMF (A i),
      (∀ π' : ∀ i : V, PMF (A i),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s ζ) ∧
      ∀ (π₀ : ∀ i : V, PMF (A i)) (p : ℕ) (i : V),
        pmfTvDist
            (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
            (ζ i) ≤
          ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH / τ) ^ p := by
  obtain ⟨h2, hr⟩ := two_mul_le_of_two_mul_actionMax_lt A hQ.1 hH.1 hτ hlt
  obtain ⟨ζ, hζmax, hζuniq⟩ := existsUnique_max_policyImproveObj hQ hH hτ h2 hr s
  refine ⟨ζ, ⟨hζmax, fun π₀ ↦ (tendsto_mwIter_one_div hQ hH hτ h2 hr s π₀ hζmax).1⟩,
    fun ζ' ⟨hζ'max, _⟩ ↦ hζuniq ζ' hζ'max⟩

/-- Specialization of `tendsto_mwIter_one_div_of_two_mul_lt` for all $\mu > 0$ using
$\nu_H = \max(4, 2^{\mu+1})\nu'$. -/
theorem tendsto_mwIter_one_div_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hlt : 2 * (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') * (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) < τ) (s : JointState S) :
    ∃! ζ : ∀ i : V, PMF (A i),
      (∀ π' : ∀ i : V, PMF (A i),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s ζ) ∧
      ∀ (π₀ : ∀ i : V, PMF (A i)) (p : ℕ) (i : V),
        pmfTvDist
            (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
            (ζ i) ≤
          ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') / τ) ^ p :=
  tendsto_mwIter_one_div_of_two_mul_lt hQ (isDecayMatrix_qSecondInterMat hQ) hτ hlt s

/-- Specialization of `tendsto_mwIter_one_div_of_two_mul_lt` for $1 \le \mu$ using
$\nu_H = 2^{\mu+1}\nu'$. -/
theorem tendsto_mwIter_one_div_of_one_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ} (hμ : 1 ≤ μ)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hlt : 2 * ((2 : ℝ) ^ (μ + 1) * ν') * (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) < τ) (s : JointState S) :
    ∃! ζ : ∀ i : V, PMF (A i),
      (∀ π' : ∀ i : V, PMF (A i),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s ζ) ∧
      ∀ (π₀ : ∀ i : V, PMF (A i)) (p : ℕ) (i : V),
        pmfTvDist
            (mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π₀ p i)
            (ζ i) ≤
          ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            ((2 : ℝ) ^ (μ + 1) * ν') / τ) ^ p :=
  tendsto_mwIter_one_div_of_two_mul_lt hQ (isDecayMatrix_qSecondInterMat_of_one_le hμ hQ) hτ hlt s

end MWConvergence

section PolicySpatialDecay

/-- Spatial decay and $\sigma'$-regularity for every finite iterate $\pi^p$ of multiplicative
weights (`cor:q_policy_pi_p_decay`). -/
theorem cor_q_policy_pi_p_decay {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h4 : 4 * nuH ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ) (p : ℕ) :
    DeltaDecayPolicy G
      (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH))
      μ (ν' / ((Fintype.card V : ℝ) * τ))
      (fun i s ↦ mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))
        s (fun k ↦ PMF.uniformFintype (A k)) p i) := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let σ' : ℝ := ν' / ((Fintype.card V : ℝ) * τ)
  let α : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp σ' * nuH
  let ν'' : ℝ := α / (τ - α)
  let c : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp σ' / τ
  let π₀ : ∀ k : V, PMF (A k) := fun k ↦ PMF.uniformFintype (A k)
  let πseq : ℕ → Policy V S A := fun q i s ↦ mwIter τ (1 / τ) Qglob s π₀ q i
  have hσ'_nn : 0 ≤ σ' := div_nonneg hQ.1 (mul_nonneg (Nat.cast_nonneg _) hτ.le)
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hH.1
  have hden_pos : 0 < τ - α := sub_pos.mpr hr
  have hν''_nn : 0 ≤ ν'' := div_nonneg hα_nn hden_pos.le
  have hc_nn : 0 ≤ c := by positivity
  have hreg : ∀ q : ℕ, IsPolicySigmaRegular σ' (πseq q) := fun q ↦ by
    cases q with
    | zero => exact fun i _ ↦ isSigmaRegular_uniformFintype hσ'_nn
    | succ q =>
      intro i s
      change IsSigmaRegular σ' (mwIter τ (1 / τ) Qglob s π₀ (q + 1) i)
      rw [mwIter_one_div_succ hτ.ne']
      exact isSigmaRegular_gibbs_mwExpectedQ hτ hQ s _ i
  have hdec : ∀ q : ℕ, IsPolicyDecay G ν'' μ (πseq q) := fun q ↦ by
    induction q with
    | zero =>
      refine IsDecayMatrix.le_of_entrywise (IsDecayMatrix.zero G hν''_nn hQ.2.1)
        (policyInterMat_nonneg _) fun i j ↦ ?_
      exact policyInterMat_le_of_forall _ i j le_rfl fun s s' _ ↦ by simp [πseq]
    | succ q ih =>
      let H := qSecondInterMat Qglob
      have hZ_step : ∀ i j : V,
          policyInterMat (πseq (q + 1)) i j ≤ (c • (H * policyInterMat (πseq q) + H)) i j := by
        intro i j
        have hbox_nn : 0 ≤ (c • (H * policyInterMat (πseq q) + H)) i j := by
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
          refine mul_nonneg hc_nn (add_nonneg ?_ (hH.2.2.1 i j))
          exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hH.2.2.1 i ℓ) (policyInterMat_nonneg _ ℓ j)
        refine policyInterMat_le_of_forall _ i j hbox_nn fun s s' heq ↦ ?_
        let d := πseq (q + 1) i s
        let d' := πseq (q + 1) i s'
        have hd_eq : d = gibbsPMF τ (mwExpectedQ Qglob s (fun k ↦ πseq q k s) i) :=
          mwIter_one_div_succ hτ.ne' Qglob s π₀ q i
        have hd'_eq : d' = gibbsPMF τ (mwExpectedQ Qglob s' (fun k ↦ πseq q k s') i) :=
          mwIter_one_div_succ hτ.ne' Qglob s' π₀ q i
        let ε : ℝ := (∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s') + H i j) / τ
        have hε_nn : 0 ≤ ε := div_nonneg (add_nonneg (Finset.sum_nonneg fun ℓ _ ↦
          mul_nonneg (hH.2.2.1 i ℓ) (pmfTvDist_nonneg _ _)) (hH.2.2.1 i j)) hτ.le
        have hε_half : ε ≤ 1 / 2 := by
          rw [div_le_iff₀ hτ]
          have hsum_le : ∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s') ≤ nuH := by
            calc ∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s')
                ≤ ∑ ℓ : V, H i ℓ * 1 := Finset.sum_le_sum fun ℓ _ ↦
                  mul_le_mul_of_nonneg_left (pmfTvDist_le_one _ _) (hH.2.2.1 i ℓ)
              _ = ∑ ℓ : V, H i ℓ := Finset.sum_congr rfl fun _ _ ↦ mul_one _
              _ ≤ nuH := row_sum_le_of_isDecayMatrix hH i
          have hij_le : H i j ≤ nuH :=
            (Finset.single_le_sum (fun ℓ _ ↦ hH.2.2.1 i ℓ) (Finset.mem_univ j)).trans
              (row_sum_le_of_isDecayMatrix hH i)
          linarith
        have hdiff : ∀ a b : A i,
            |(Real.log (d a).toReal - Real.log (d b).toReal) -
              (Real.log (d' a).toReal - Real.log (d' b).toReal)| ≤ ε := by
          intro a b
          rw [hd_eq, hd'_eq, log_sub_log_gibbsPMF, log_sub_log_gibbsPMF, ← sub_div, abs_div,
            abs_of_pos hτ]
          refine div_le_div_of_nonneg_right ?_ hτ.le
          have hI1 := abs_mwExpectedQ_diff_policy_le Qglob s
            (fun k ↦ πseq q k s) (fun k ↦ πseq q k s') i a b
          have hI2 := abs_mwExpectedQ_diff_state_le Qglob heq (fun k ↦ πseq q k s') i a b
          have htri := abs_sub_le
            (mwExpectedQ Qglob s (fun k ↦ πseq q k s) i a -
              mwExpectedQ Qglob s (fun k ↦ πseq q k s) i b)
            (mwExpectedQ Qglob s (fun k ↦ πseq q k s') i a -
              mwExpectedQ Qglob s (fun k ↦ πseq q k s') i b)
            (mwExpectedQ Qglob s' (fun k ↦ πseq q k s') i a -
              mwExpectedQ Qglob s' (fun k ↦ πseq q k s') i b)
          have hcomm : ∑ ℓ : V, pmfTvDist (πseq q ℓ s) (πseq q ℓ s') * H i ℓ =
              ∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s') :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          linarith
        have htv := pmfTvDist_le_of_isSigmaRegular_log_diff hε_nn
          (hreg (q + 1) i s) (hreg (q + 1) i s') hdiff
        have hexp := exp_sub_one_le_two_mul hε_nn hε_half
        have hcard : (Fintype.card (A i) : ℝ) ^ 2 ≤ (actionMax A : ℝ) ^ 2 := by
          gcongr
          exact Nat.cast_le.mpr (card_le_actionMax A i)
        have htv2 : pmfTvDist d d' ≤ c *
            (∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s') + H i j) := by
          calc pmfTvDist d d'
              ≤ (1 / 2 : ℝ) * (Fintype.card (A i) : ℝ) ^ 2 * Real.exp σ' * (Real.exp ε - 1) := htv
            _ ≤ (1 / 2 : ℝ) * (actionMax A : ℝ) ^ 2 * Real.exp σ' * (2 * ε) := by
                gcongr
                exact sub_nonneg.mpr (Real.one_le_exp hε_nn)
            _ = c * (∑ ℓ : V, H i ℓ * pmfTvDist (πseq q ℓ s) (πseq q ℓ s') + H i j) := by
                dsimp only [c, ε]
                ring
        refine htv2.trans ?_
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun ℓ _ ↦ ?_) le_rfl)
          hc_nn
        exact mul_le_mul_of_nonneg_left (pmfTvDist_le_policyInterMat (πseq q) ℓ j heq)
          (hH.2.2.1 i ℓ)
      have hmat_dec : IsDecayMatrix G ν'' μ (c • (H * policyInterMat (πseq q) + H)) := by
        have hmul := hH.mul ih
        have hadd := hmul.add_smul hc_nn hc_nn hH
        have hnu_eq : c * (nuH * ν'') + c * nuH = ν'' := by
          have hrew : c * (nuH * ν'') + c * nuH = (α / τ) * (α / (τ - α)) + (α / τ) := by
            dsimp only [ν'', α, c]
            ring
          rw [hrew, show ν'' = α / (τ - α) from rfl]
          field_simp [hτ.ne', hden_pos.ne']
          ring
        have hsmul_eq : c • (H * policyInterMat (πseq q)) + c • H =
            c • (H * policyInterMat (πseq q) + H) := (smul_add c _ _).symm
        rw [hsmul_eq, hnu_eq] at hadd
        exact hadd
      exact hmat_dec.le_of_entrywise (policyInterMat_nonneg _) hZ_step
  exact ⟨hdec p, hreg p⟩

/-- Spatial decay and $\sigma'$-regularity of any optimal policy-improvement solution $\zeta$
under the sharp multiplicative-weights assumptions (`lem:q-policy`). -/
theorem lem_q_policy_of_decay {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hτ : 0 < τ) (h4 : 4 * nuH ≤ τ)
    (hr : (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ)
    {ζ : Policy V S A}
    (hζ : ∀ (s : JointState S) (π' : ∀ i : V, PMF (A i)),
      policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s
          (fun i ↦ ζ i s)) :
    DeltaDecayPolicy G
      (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH))
      μ (ν' / ((Fintype.card V : ℝ) * τ)) ζ := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  let σ' : ℝ := ν' / ((Fintype.card V : ℝ) * τ)
  let α : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp σ' * nuH
  let ν'' : ℝ := α / (τ - α)
  let r : ℝ := α / τ
  let π₀ : ∀ k : V, PMF (A k) := fun k ↦ PMF.uniformFintype (A k)
  let πseq : ℕ → Policy V S A := fun p i s ↦ mwIter τ (1 / τ) Qglob s π₀ p i
  have h2 : 2 * nuH ≤ τ := by linarith [hH.1]
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hH.1
  have hν''_nn : 0 ≤ ν'' := div_nonneg hα_nn (sub_pos.mpr hr).le
  have hr_nn : 0 ≤ r := div_nonneg hα_nn hτ.le
  have hr_lt : r < 1 := (div_lt_one hτ).mpr hr
  have htend_r : Filter.Tendsto (fun p : ℕ ↦ r ^ p) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
  have hreg_ζ : IsPolicySigmaRegular σ' ζ := fun i s ↦ by
    have hstat := isImproveStationary_of_isMax_policyImproveObj hτ Qglob s (hζ s) i
    rw [hstat]
    exact isSigmaRegular_gibbs_mwExpectedQ hτ hQ s (fun k ↦ ζ k s) i
  have hconv : ∀ (p : ℕ) (i : V) (s : JointState S), pmfTvDist (πseq p i s) (ζ i s) ≤ r ^ p :=
    fun p i s ↦ (tendsto_mwIter_one_div hQ hH hτ h2 hr s π₀ (hζ s)).1 p i
  have hdec_p : ∀ p : ℕ, IsPolicyDecay G ν'' μ (πseq p) := fun p ↦
    (cor_q_policy_pi_p_decay hQ hH hτ h4 hr p).1
  have hZ_le : ∀ (p : ℕ) (i j : V),
      policyInterMat ζ i j ≤ policyInterMat (πseq p) i j + 2 * r ^ p := fun p i j ↦ by
    refine policyInterMat_le_of_forall ζ i j
      (add_nonneg (policyInterMat_nonneg _ i j) (by positivity)) fun s s' heq ↦ ?_
    calc pmfTvDist (ζ i s) (ζ i s')
        ≤ pmfTvDist (ζ i s) (πseq p i s) + pmfTvDist (πseq p i s) (ζ i s') :=
          pmfTvDist_triangle _ _ _
      _ ≤ pmfTvDist (ζ i s) (πseq p i s) +
            (pmfTvDist (πseq p i s) (πseq p i s') + pmfTvDist (πseq p i s') (ζ i s')) :=
          add_le_add le_rfl (pmfTvDist_triangle _ _ _)
      _ ≤ r ^ p + (policyInterMat (πseq p) i j + r ^ p) := by
          gcongr
          · rw [pmfTvDist_comm]; exact hconv p i s
          · exact pmfTvDist_le_policyInterMat (πseq p) i j heq
          · exact hconv p i s'
      _ = policyInterMat (πseq p) i j + 2 * r ^ p := by ring
  refine ⟨⟨hν''_nn, hQ.2.1, policyInterMat_nonneg ζ, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
      hreg_ζ⟩
  · have hle0 : ∀ p : ℕ, policyInterMat ζ i j ≤ 2 * r ^ p := fun p ↦ by
      have hp := hZ_le p i j
      rwa [(hdec_p p).2.2.2.1 i j hnr, zero_add] at hp
    have htend2 : Filter.Tendsto (fun p : ℕ ↦ 2 * r ^ p) Filter.atTop (nhds 0) := by
      simpa using htend_r.const_mul (2 : ℝ)
    exact le_antisymm (ge_of_tendsto htend2 (Filter.Eventually.of_forall hle0))
      (policyInterMat_nonneg ζ i j)
  · let W : ℝ := 2 * ∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ
    have hbd : ∀ p : ℕ,
        ∑ j : V, policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν'' + W * r ^ p := fun p ↦ by
      calc ∑ j : V, policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ ∑ j : V, (policyInterMat (πseq p) i j + 2 * r ^ p) * ((G.dist i j : ℝ) + 1) ^ μ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hZ_le p i j) (Real.rpow_nonneg (by positivity) _)
        _ = ∑ j : V, policyInterMat (πseq p) i j * ((G.dist i j : ℝ) + 1) ^ μ +
              W * r ^ p := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            simp_rw [mul_assoc, ← Finset.mul_sum]
            dsimp only [W]
            ring
        _ ≤ ν'' + W * r ^ p := add_le_add ((hdec_p p).2.2.2.2.1 i) le_rfl
    have htendW : Filter.Tendsto (fun p : ℕ ↦ ν'' + W * r ^ p) Filter.atTop (nhds ν'') := by
      simpa using (htend_r.const_mul W).const_add ν''
    exact ge_of_tendsto htendW (Filter.Eventually.of_forall hbd)
  · let W : ℝ := 2 * ∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ
    have hbd : ∀ p : ℕ,
        ∑ i : V, policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ ≤ ν'' + W * r ^ p := fun p ↦ by
      calc ∑ i : V, policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ ∑ i : V, (policyInterMat (πseq p) i j + 2 * r ^ p) * ((G.dist i j : ℝ) + 1) ^ μ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hZ_le p i j) (Real.rpow_nonneg (by positivity) _)
        _ = ∑ i : V, policyInterMat (πseq p) i j * ((G.dist i j : ℝ) + 1) ^ μ +
              W * r ^ p := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            simp_rw [mul_assoc, ← Finset.mul_sum]
            dsimp only [W]
            ring
        _ ≤ ν'' + W * r ^ p := add_le_add ((hdec_p p).2.2.2.2.2 j) le_rfl
    have htendW : Filter.Tendsto (fun p : ℕ ↦ ν'' + W * r ^ p) Filter.atTop (nhds ν'') := by
      simpa using (htend_r.const_mul W).const_add ν''
    exact ge_of_tendsto htendW (Filter.Eventually.of_forall hbd)

private lemma bounds_of_three_mul_exp_one_le {V : Type*} [Fintype V] [Nonempty V]
    (A : V → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {ν' nuH τ : ℝ} (hnuH_nn : 0 ≤ nuH) (hν'_le : 2 * ν' ≤ nuH) (hτ : 0 < τ)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) ≤ Real.exp 1 ∧
      4 * nuH ≤ τ ∧
      (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ := by
  have hA_ge : (1 : ℝ) ≤ (actionMax A : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ actionMax A := by exact_mod_cast actionMax_pos A
    nlinarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : 4 * nuH ≤ τ := by
    have h6 : 6 * nuH ≤ 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
      have h3 : (3 * nuH) * 1 * 2 ≤ (3 * nuH) * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
        gcongr
      linarith
    linarith
  have hσ_le : ν' / ((Fintype.card V : ℝ) * τ) ≤ 1 := by
    have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hden : τ ≤ (Fintype.card V : ℝ) * τ := le_mul_of_one_le_left hτ.le hV
    have hν'_τ : ν' ≤ τ := by linarith
    exact (div_le_one (mul_pos (by linarith) hτ)).mpr (hν'_τ.trans hden)
  have hexp_le : Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hσ_le
  have hr : (actionMax A : ℝ) ^ 2 *
      Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ := by
    have h1 : (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH ≤
        nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
      have hnn : 0 ≤ (actionMax A : ℝ) ^ 2 * nuH := by positivity
      calc (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH
          = ((actionMax A : ℝ) ^ 2 * nuH) * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by ring
        _ ≤ ((actionMax A : ℝ) ^ 2 * nuH) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le hnn
        _ = nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by ring
    have h3 : 3 * (nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1) ≤ τ := by linarith
    linarith [mul_nonneg hnuH_nn (by positivity : 0 ≤ (actionMax A : ℝ) ^ 2 * Real.exp 1)]
  exact ⟨hexp_le, h4, hr⟩

/-- Existence, uniqueness, $\sigma'$-regularity, and $(\nu'', \mu)$-decay of the optimal
policy-improvement solution $\zeta$ (`lem:q-policy`). -/
theorem lem_q_policy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ nuH τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q)
    (hH : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))))
    (hν'_le : 2 * ν' ≤ nuH) (hτ : 0 < τ)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    ∃! ζ : Policy V S A,
      (∀ (s : JointState S) (π' : ∀ i : V, PMF (A i)),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s
            (fun i ↦ ζ i s)) ∧
      DeltaDecayPolicy G
        (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) /
          (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH))
        μ (ν' / ((Fintype.card V : ℝ) * τ)) ζ := by
  let Qglob : JointState S → JointAction A → ℝ :=
    fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)
  obtain ⟨_, h4, hr⟩ := bounds_of_three_mul_exp_one_le A hH.1 hν'_le hτ hτ_ge
  have h2 : 2 * nuH ≤ τ := by linarith [hH.1]
  choose πs hπs_max hπs_uniq using
    fun s : JointState S ↦ existsUnique_max_policyImproveObj hQ hH hτ h2 hr s
  let ζ : Policy V S A := fun i s ↦ πs s i
  have hdec := lem_q_policy_of_decay hQ hH hτ h4 hr (ζ := ζ) hπs_max
  refine ⟨ζ, ⟨hπs_max, hdec⟩, fun ζ' ⟨hζ'max, _⟩ ↦ ?_⟩
  funext i s
  exact congrFun (hπs_uniq s (fun k ↦ ζ' k s) (hζ'max s)) i

/-- Uniform specialization of `lem_q_policy` for all $\mu > 0$ using
$\nu_H = \max(4, 2^{\mu+1})\nu'$. -/
theorem lem_q_policy_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hτ_ge : 3 * (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    ∃! ζ : Policy V S A,
      (∀ (s : JointState S) (π' : ∀ i : V, PMF (A i)),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s
            (fun i ↦ ζ i s)) ∧
      DeltaDecayPolicy G
        (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            (max 4 ((2 : ℝ) ^ (μ + 1)) * ν')) /
          (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            (max 4 ((2 : ℝ) ^ (μ + 1)) * ν')))
        μ (ν' / ((Fintype.card V : ℝ) * τ)) ζ := by
  have hν'_le : 2 * ν' ≤ max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := by
    have h4 : (2 : ℝ) ≤ max 4 ((2 : ℝ) ^ (μ + 1)) := le_trans (by norm_num) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right h4 hQ.1
  exact lem_q_policy hQ (isDecayMatrix_qSecondInterMat hQ) hν'_le hτ hτ_ge

/-- Specialization of `lem_q_policy` for $1 \le \mu$ using $\nu_H = 2^{\mu+1}\nu'$, matching
 verbatim. -/
theorem lem_q_policy_of_one_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ} (hμ : 1 ≤ μ)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * ν') * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    ∃! ζ : Policy V S A,
      (∀ (s : JointState S) (π' : ∀ i : V, PMF (A i)),
        policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s π' ≤
          policyImproveObj τ (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ)) s
            (fun i ↦ ζ i s)) ∧
      DeltaDecayPolicy G
        (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            ((2 : ℝ) ^ (μ + 1) * ν')) /
          (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
            ((2 : ℝ) ^ (μ + 1) * ν')))
        μ (ν' / ((Fintype.card V : ℝ) * τ)) ζ := by
  have hν'_le : 2 * ν' ≤ (2 : ℝ) ^ (μ + 1) * ν' := by
    have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) := by
      have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      simpa using this
    exact mul_le_mul_of_nonneg_right h4 hQ.1
  exact lem_q_policy hQ (isDecayMatrix_qSecondInterMat_of_one_le hμ hQ) hν'_le hτ hτ_ge

/-- Specialization of `cor_q_policy_pi_p_decay` for $1 \le \mu$ (`cor:q_policy_pi_p_decay`). -/
theorem cor_q_policy_pi_p_decay_of_one_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ} (hμ : 1 ≤ μ)
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * ν') * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) (p : ℕ) :
    DeltaDecayPolicy G
      (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
          ((2 : ℝ) ^ (μ + 1) * ν')) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
          ((2 : ℝ) ^ (μ + 1) * ν')))
      μ (ν' / ((Fintype.card V : ℝ) * τ))
      (fun i s ↦ mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))
        s (fun k ↦ PMF.uniformFintype (A k)) p i) := by
  have hH := isDecayMatrix_qSecondInterMat_of_one_le hμ hQ
  have hν'_le : 2 * ν' ≤ (2 : ℝ) ^ (μ + 1) * ν' := by
    have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) := by
      have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      simpa using this
    exact mul_le_mul_of_nonneg_right h4 hQ.1
  obtain ⟨_, h4, hr⟩ := bounds_of_three_mul_exp_one_le A hH.1 hν'_le hτ hτ_ge
  exact cor_q_policy_pi_p_decay hQ hH hτ h4 hr p

/-- Uniform specialization of `cor_q_policy_pi_p_decay` for all $\mu > 0$. -/
theorem cor_q_policy_pi_p_decay_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {ν' μ τ : ℝ}
    {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν' μ Q) (hτ : 0 < τ)
    (hτ_ge : 3 * (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (p : ℕ) :
    DeltaDecayPolicy G
      (((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
          (max 4 ((2 : ℝ) ^ (μ + 1)) * ν')) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) *
          (max 4 ((2 : ℝ) ^ (μ + 1)) * ν')))
      μ (ν' / ((Fintype.card V : ℝ) * τ))
      (fun i s ↦ mwIter τ (1 / τ) (fun u a ↦ (∑ ℓ : V, Q ℓ u a) / (Fintype.card V : ℝ))
        s (fun k ↦ PMF.uniformFintype (A k)) p i) := by
  have hH := isDecayMatrix_qSecondInterMat hQ
  have hν'_le : 2 * ν' ≤ max 4 ((2 : ℝ) ^ (μ + 1)) * ν' := by
    have h4 : (2 : ℝ) ≤ max 4 ((2 : ℝ) ^ (μ + 1)) := le_trans (by norm_num) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right h4 hQ.1
  obtain ⟨_, h4, hr⟩ := bounds_of_three_mul_exp_one_le A hH.1 hν'_le hτ hτ_ge
  exact cor_q_policy_pi_p_decay hQ hH hτ h4 hr p

end PolicySpatialDecay

end Papers.arxiv_2211_17116
