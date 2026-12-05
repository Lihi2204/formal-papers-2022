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

public import Papers.arxiv_2211_17116.MultiplicativeWeights
public import Papers.arxiv_2211_17116.PolicyToQDecay
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Prototype Exact Policy Iteration, Policy-Class Closure, and $\kappa$-Hop Near-Optimality

This module formalizes Algorithm `alg:prototype` (exact entropy-regularized policy iteration on
product policies), proves geometric contraction of values to $V^*$ and invariance of the spatial
decay policy class $\Delta_{1/2,\mu,\sigma}$ (`thm:convergence_prototype`), extracts an optimal
product policy $\zeta^* \in \Delta_{1/2,\mu,\sigma}$ via compactness of the product of standard
simplices, and proves the $O((\kappa+1)^{-\mu})$ suboptimality gap for $\kappa$-hop truncated
policies (`thm:subopt_dist_policy`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.NetworkMDP.prototypeStep`,
  `Papers.arxiv_2211_17116.NetworkMDP.prototypeIter`,
  `Papers.arxiv_2211_17116.NetworkMDP.policyStepEval_prototypeStep`,
  `Papers.arxiv_2211_17116.NetworkMDP.prototypeStep_eq_of_isMax`: exact policy improvement
  operator and prototype policy iteration (`alg:prototype`).
* `Papers.arxiv_2211_17116.NetworkMDP.valueFn_le_prototypeStep`,
  `Papers.arxiv_2211_17116.NetworkMDP.norm_valueFn_prototypeStep_sub_optValue_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.norm_valueFn_prototypeIter_sub_optValue_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.tendsto_valueFn_prototypeIter`: monotone policy
  improvement and $\gamma$-geometric convergence of $V^{\zeta^m}$ to $V^*$.
* `Papers.arxiv_2211_17116.uniformPolicy`,
  `Papers.arxiv_2211_17116.NetworkMDP.prototypeStep_mem_deltaDecayPolicy`,
  `Papers.arxiv_2211_17116.muProtoUniform`, `Papers.arxiv_2211_17116.muProto`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_prototype`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_prototype_of_one_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_prototype_logb`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_convergence_prototype_logb_of_one_le`: closure of
  $\Delta_{1/2,\mu,\sigma}$ and $Q$-decay under `alg:prototype` (`thm:convergence_prototype`).
* `Papers.arxiv_2211_17116.NetworkMDP.exists_optPolicy_mem_deltaDecayPolicy`: compactness
  extraction of an optimal policy $\zeta^* \in \Delta_{1/2,\mu,\sigma}$.
* `Papers.arxiv_2211_17116.truncatedPolicy`,
  `Papers.arxiv_2211_17116.pmfTvDist_truncatedPolicy_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.norm_valueFn_truncatedPolicy_sub_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.thm_subopt_dist_policy`: $\kappa$-hop policy truncation
  and polynomial suboptimality gap (`thm:subopt_dist_policy`).

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 3.1, proved in Section 6.2: `truncatedPolicy`,
  `pmfTvDist_truncatedPolicy_le`, `NetworkMDP.norm_valueFn_truncatedPolicy_sub_le`,
  `NetworkMDP.thm_subopt_dist_policy`.
* Section 6.1, proved in Appendix B:
  `NetworkMDP.prototypeStep`, `NetworkMDP.prototypeIter`, `NetworkMDP.thm_convergence_prototype`.

## Formalization Notes

*  yields $\nu'_{\mathrm{rep}} = \bar{r} \frac{4 - \gamma}{4 - 5\gamma}$
  (rather than $\bar{r} \frac{4 - 3\gamma}{4 - 5\gamma}$) due to the $\bar{r} I$ term in
  $Z^{\mathbf{V}^\zeta}$, and requires both row-sum and column-sum bounds on
  $C = M.\mathrm{transTVMat}$ for `IsDecayMatrix G (1/2) μ M.transTVMat`. This propagates into
  $\sigma$, the $\tau$ lower bound, `muProto`/`muProtoUniform`, and the constant
  $\frac{\bar{r}(4-\gamma)}{(1-\gamma)(4-5\gamma)}$ in `thm:subopt_dist_policy` (matching
  $\frac{\nu'_{\mathrm{rep}}}{(1-\gamma)(\kappa+1)^\mu}$).
*  yields decay constant $\max(4, 2^{\mu+1})\nu'$ for all
  $\mu > 0$ (giving factor $12$ in `muProtoUniform` and strict inequality
  $12 \nu'_{\mathrm{rep}} A_{\max}^2 e < \tau$ so $\mu > 0$), tightening to $2^{\mu+1}\nu'$ and the
  paper's factor $6$ in `muProto` when $1 \le \mu$.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Finset Filter ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

section PrototypeAlgorithm

private lemma three_mul_exp_one_le_bounds {V : Type*} [Fintype V] [Nonempty V]
    (A : V → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {ν' nuH τ : ℝ}
    (hν'_nn : 0 ≤ ν') (hν'_le : 2 * ν' ≤ nuH) (hτ : 0 < τ)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) ≤ Real.exp 1 ∧
      2 * nuH ≤ τ ∧
      (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH < τ ∧
      ((actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) /
        (τ - (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH) ≤
        1 / 2 := by
  have hnuH_nn : 0 ≤ nuH := by linarith
  have hA_ge : (1 : ℝ) ≤ (actionMax A : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ actionMax A := by exact_mod_cast actionMax_pos A
    nlinarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h6 : 6 * nuH ≤ τ := by
    have hmul : 6 * nuH ≤ 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
      have : (3 * nuH) * 1 * 2 ≤ (3 * nuH) * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by gcongr
      linarith
    linarith
  have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hσ_le : ν' / ((Fintype.card V : ℝ) * τ) ≤ 1 := by
    have hden : τ ≤ (Fintype.card V : ℝ) * τ := le_mul_of_one_le_left hτ.le hV
    exact (div_le_one (mul_pos (by linarith) hτ)).mpr (by linarith)
  have hexp_le : Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hσ_le
  set α : ℝ := (actionMax A : ℝ) ^ 2 * Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) * nuH
  have hα_nn : 0 ≤ α := by positivity
  have h3α : 3 * α ≤ τ := by
    have hα_le : α ≤ nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
      have hnn : 0 ≤ (actionMax A : ℝ) ^ 2 * nuH := by positivity
      calc α = ((actionMax A : ℝ) ^ 2 * nuH) *
            Real.exp (ν' / ((Fintype.card V : ℝ) * τ)) := by ring
        _ ≤ ((actionMax A : ℝ) ^ 2 * nuH) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le hnn
        _ = nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by ring
    linarith
  have hα_lt : α < τ := by linarith
  have hhalf : α / (τ - α) ≤ 1 / 2 := (div_le_iff₀ (sub_pos.mpr hα_lt)).mpr (by linarith)
  exact ⟨hexp_le, by linarith, hα_lt, hhalf⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Single exact policy-improvement step of Algorithm `alg:prototype`, selecting at each state
$s \in \mathcal{S}$ a product policy maximizing `policyImproveObj τ (M.qFn τ ζ) s`. -/
noncomputable def NetworkMDP.prototypeStep (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A) :
    Policy V S A :=
  fun i s ↦ (exists_max_policyImproveObj τ (M.qFn τ ζ) s).choose i

/-- Definitional unfolding of `NetworkMDP.prototypeStep`. -/
lemma NetworkMDP.prototypeStep_def (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A) :
    M.prototypeStep τ ζ =
      fun i s ↦ (exists_max_policyImproveObj τ (M.qFn τ ζ) s).choose i :=
  rfl

/-- Maximality of `M.prototypeStep τ ζ` for `policyImproveObj τ (M.qFn τ ζ) s` at every `s`. -/
lemma NetworkMDP.prototypeStep_isMax (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A)
    (s : JointState S) (π : ∀ i : V, PMF (A i)) :
    policyImproveObj τ (M.qFn τ ζ) s π ≤
      policyImproveObj τ (M.qFn τ ζ) s (fun i ↦ M.prototypeStep τ ζ i s) :=
  (exists_max_policyImproveObj τ (M.qFn τ ζ) s).choose_spec π

/-- Evaluating `M.policyStepEval τ (M.valueFn τ ζ)` at `M.prototypeStep τ ζ` attains
`M.softBellman τ (M.valueFn τ ζ)`. -/
lemma NetworkMDP.policyStepEval_prototypeStep (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ : Policy V S A) (s : JointState S) :
    M.policyStepEval τ (M.valueFn τ ζ) s (fun i ↦ M.prototypeStep τ ζ i s) =
      M.softBellman τ (M.valueFn τ ζ) s := by
  refine le_antisymm (M.policyStepEval_le_softBellman τ (M.valueFn τ ζ) s _) ?_
  obtain ⟨π₀, hπ₀⟩ := M.exists_policyStepEval_eq_softBellman τ (M.valueFn τ ζ) s
  rw [← hπ₀, ← policyImproveObj_qFn_eq_policyStepEval,
    ← policyImproveObj_qFn_eq_policyStepEval]
  exact M.prototypeStep_isMax τ ζ s π₀

/-- Under `lem_q_policy` conditions, `M.prototypeStep τ ζ` is the unique maximizer of
`policyImproveObj τ (M.qFn τ ζ) s` at every state `s`. -/
theorem NetworkMDP.prototypeStep_eq_of_isMax [Nonempty V] (M : NetworkMDP V G S A)
    {ν' μ nuH τ : ℝ} {ζ ζ' : Policy V S A}
    (hQ : IsQDecay G ν' μ (fun r u b ↦ M.localQFn r τ ζ u b))
    (hH : IsDecayMatrix G nuH μ (qSecondInterMat (M.qFn τ ζ)))
    (hν'_le : 2 * ν' ≤ nuH) (hτ : 0 < τ)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hζ' : ∀ (s : JointState S) (π' : ∀ i : V, PMF (A i)),
      policyImproveObj τ (M.qFn τ ζ) s π' ≤
        policyImproveObj τ (M.qFn τ ζ) s (fun i ↦ ζ' i s)) :
    M.prototypeStep τ ζ = ζ' := by
  have hqavg : (fun u a ↦ (∑ ℓ : V, M.localQFn ℓ τ ζ u a) / (Fintype.card V : ℝ)) =
      M.qFn τ ζ :=
    funext fun u ↦ funext fun a ↦ (M.qFn_eq_avg_localQFn τ ζ u a).symm
  rw [← hqavg] at hH
  obtain ⟨_, h2, hr, _⟩ := three_mul_exp_one_le_bounds A hQ.1 hν'_le hτ hτ_ge
  funext i s
  obtain ⟨π₀, -, huniq⟩ := existsUnique_max_policyImproveObj hQ hH hτ h2 hr s
  have h1 : (fun k ↦ M.prototypeStep τ ζ k s) = π₀ := huniq _ fun π' ↦ by
    rw [hqavg]; exact M.prototypeStep_isMax τ ζ s π'
  have h2' : (fun k ↦ ζ' k s) = π₀ := huniq _ fun π' ↦ by
    rw [hqavg]; exact hζ' s π'
  exact congrFun (h1.trans h2'.symm) i

/-- Trajectory of Algorithm `alg:prototype` (exact policy iteration) starting from `ζ₀`. -/
noncomputable def NetworkMDP.prototypeIter (M : NetworkMDP V G S A) (τ : ℝ) (ζ₀ : Policy V S A) :
    ℕ → Policy V S A
  | 0 => ζ₀
  | m + 1 => M.prototypeStep τ (M.prototypeIter τ ζ₀ m)

/-- Definitional unfolding of `NetworkMDP.prototypeIter` at `0`. -/
@[simp]
lemma NetworkMDP.prototypeIter_zero (M : NetworkMDP V G S A) (τ : ℝ) (ζ₀ : Policy V S A) :
    M.prototypeIter τ ζ₀ 0 = ζ₀ :=
  rfl

/-- Definitional unfolding of `NetworkMDP.prototypeIter` at `m + 1`. -/
@[simp]
lemma NetworkMDP.prototypeIter_succ (M : NetworkMDP V G S A) (τ : ℝ) (ζ₀ : Policy V S A) (m : ℕ) :
    M.prototypeIter τ ζ₀ (m + 1) = M.prototypeStep τ (M.prototypeIter τ ζ₀ m) :=
  rfl

end PrototypeAlgorithm

section PrototypeValueContraction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Policy improvement monotonicity: $V^\zeta \le V^{\mathcal{G}(\zeta)}$. -/
theorem NetworkMDP.valueFn_le_prototypeStep (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A) :
    M.valueFn τ ζ ≤ M.valueFn τ (M.prototypeStep τ ζ) := by
  have hle : M.valueFn τ ζ ≤
      policyValue (unitStepP (M.inducedTrans (M.prototypeStep τ ζ)))
        (unitStepR (M.globalRegReward τ (M.prototypeStep τ ζ)))
        M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) := by
    refine le_policyValue_of_le_policyBellmanOp
      (unitStepP (M.inducedTrans (M.prototypeStep τ ζ)))
      (unitStepR (M.globalRegReward τ (M.prototypeStep τ ζ)))
      M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) fun s ↦ ?_
    simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
    rw [← M.policyStepEval_policy τ (M.valueFn τ ζ) (M.prototypeStep τ ζ) s,
      ← policyImproveObj_qFn_eq_policyStepEval, M.valueFn_bellman τ ζ s,
      ← M.policyStepEval_policy τ (M.valueFn τ ζ) ζ s,
      ← policyImproveObj_qFn_eq_policyStepEval]
    exact M.prototypeStep_isMax τ ζ s (fun i ↦ ζ i s)
  simpa only [M.valueFn_def] using hle

/-- The Bellman optimal update $\mathcal{T} V^\zeta$ is dominated by $V^{\mathcal{G}(\zeta)}$. -/
lemma NetworkMDP.softBellman_le_valueFn_prototypeStep (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ : Policy V S A) :
    M.softBellman τ (M.valueFn τ ζ) ≤ M.valueFn τ (M.prototypeStep τ ζ) := by
  intro s
  rw [← M.policyStepEval_prototypeStep τ ζ s, M.policyStepEval_policy,
    M.valueFn_bellman τ (M.prototypeStep τ ζ) s]
  have hm := policyBellmanOp_mono (unitStepP (M.inducedTrans (M.prototypeStep τ ζ)))
    (unitStepR (M.globalRegReward τ (M.prototypeStep τ ζ))) M.γ_nonneg (fun _ ↦ ())
    (M.valueFn_le_prototypeStep τ ζ) s
  simpa only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def] using hm

/-- Every product policy satisfies $V^\zeta \le V^*$ pointwise. -/
lemma NetworkMDP.valueFn_le_optValue (M : NetworkMDP V G S A) (τ : ℝ) (ζ : Policy V S A) :
    M.valueFn τ ζ ≤ M.optValue τ := by
  obtain ⟨ζstar, hval, hfix, _⟩ := M.exists_optPolicy τ
  rw [← hval]
  exact M.valueFn_le_of_eq_softBellman τ hfix ζ

/-- Single-step prototype improvement stays below $V^*$. -/
lemma NetworkMDP.valueFn_prototypeStep_le_optValue (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ : Policy V S A) :
    M.valueFn τ (M.prototypeStep τ ζ) ≤ M.optValue τ :=
  M.valueFn_le_optValue τ (M.prototypeStep τ ζ)

/-- One-step $\gamma$-contraction of `M.prototypeStep`:
$\|V^{\mathcal{G}(\zeta)} - V^*\|_\infty \le \gamma \|V^\zeta - V^*\|_\infty$. -/
theorem NetworkMDP.norm_valueFn_prototypeStep_sub_optValue_le (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ : Policy V S A) :
    ‖M.valueFn τ (M.prototypeStep τ ζ) - M.optValue τ‖ ≤
      M.γ * ‖M.valueFn τ ζ - M.optValue τ‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))).mpr fun s ↦ ?_
  have h1 : M.softBellman τ (M.valueFn τ ζ) s ≤ M.valueFn τ (M.prototypeStep τ ζ) s :=
    M.softBellman_le_valueFn_prototypeStep τ ζ s
  have h2 : M.valueFn τ (M.prototypeStep τ ζ) s ≤ M.optValue τ s :=
    M.valueFn_prototypeStep_le_optValue τ ζ s
  have h3 : |M.softBellman τ (M.valueFn τ ζ) s - M.optValue τ s| ≤
      M.γ * ‖M.valueFn τ ζ - M.optValue τ‖ := by
    have hsb : M.softBellman τ (M.valueFn τ ζ) s - M.optValue τ s =
        (M.softBellman τ (M.valueFn τ ζ) - M.softBellman τ (M.optValue τ)) s := by
      simp [M.softBellman_optValue]
    rw [hsb, ← Real.norm_eq_abs]
    have hnorm := norm_le_pi_norm
      (M.softBellman τ (M.valueFn τ ζ) - M.softBellman τ (M.optValue τ)) s
    exact hnorm.trans (M.norm_softBellman_sub_le τ (M.valueFn τ ζ) (M.optValue τ))
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h2)]
  have hsb_le : M.softBellman τ (M.valueFn τ ζ) s ≤ M.optValue τ s := h1.trans h2
  rw [abs_of_nonpos (sub_nonpos.mpr hsb_le)] at h3
  linarith

/-- Geometric convergence bound (`thm:convergence_prototype` part (c)):
$\|V^{\zeta^m} - V^*\|_\infty \le \gamma^m \|V^{\zeta^0} - V^*\|_\infty$. -/
theorem NetworkMDP.norm_valueFn_prototypeIter_sub_optValue_le (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ₀ : Policy V S A) (m : ℕ) :
    ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
      M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prototypeIter_succ, pow_succ', mul_assoc]
    exact (M.norm_valueFn_prototypeStep_sub_optValue_le τ (M.prototypeIter τ ζ₀ m)).trans
      (mul_le_mul_of_nonneg_left ih M.γ_nonneg)

/-- Convergence $V^{\zeta^m} \to V^*$ in the supremum norm along `M.prototypeIter`. -/
theorem NetworkMDP.tendsto_valueFn_prototypeIter (M : NetworkMDP V G S A) (τ : ℝ)
    (ζ₀ : Policy V S A) :
    Tendsto (fun m : ℕ ↦ M.valueFn τ (M.prototypeIter τ ζ₀ m)) atTop (nhds (M.optValue τ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ M.norm_valueFn_prototypeIter_sub_optValue_le τ ζ₀ m) ?_
  have hgeom : Tendsto (fun m : ℕ ↦ M.γ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one M.γ_nonneg M.γ_lt_one
  simpa using hgeom.mul_const ‖M.valueFn τ ζ₀ - M.optValue τ‖

end PrototypeValueContraction

section PrototypeClosure

/-- Uniform joint product policy choosing each agent's action uniformly over $\mathcal{A}_i$,
independent of the global state. -/
noncomputable def uniformPolicy (V : Type*) (S A : V → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] : Policy V S A :=
  fun i _ ↦ PMF.uniformFintype (A i)

lemma uniformPolicy_def (V : Type*) (S A : V → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    uniformPolicy V S A = fun i _ ↦ PMF.uniformFintype (A i) :=
  rfl

@[simp]
lemma uniformPolicy_apply {V : Type*} (S A : V → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (i : V) (s : JointState S) :
    uniformPolicy V S A i s = PMF.uniformFintype (A i) :=
  rfl

/-- `uniformPolicy V S A` lies in `DeltaDecayPolicy G ν μ σ` for all `ν ≥ 0`, `μ > 0`, `σ ≥ 0`,
witnessing nonemptiness of `DeltaDecayPolicy G (1 / 2) μ σ`. -/
theorem uniformPolicy_mem_deltaDecayPolicy {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {ν μ σ : ℝ} (hν : 0 ≤ ν)
    (hμ : 0 < μ) (hσ : 0 ≤ σ) :
    DeltaDecayPolicy G ν μ σ (uniformPolicy V S A) := by
  refine ⟨IsDecayMatrix.le_of_entrywise (IsDecayMatrix.zero G hν hμ)
    (policyInterMat_nonneg _) fun i j ↦ ?_, fun i _ ↦ isSigmaRegular_uniformFintype hσ⟩
  exact policyInterMat_le_of_forall _ i j le_rfl fun s s' _ ↦ by simp

/-- Decay exponent $\mu$ using the uniform factor $12$ valid for all $\mu > 0$
(with repaired $\nu'_{\mathrm{rep}}$). -/
noncomputable def muProtoUniform (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) : ℝ :=
  min (Real.logb 2 (τ / (12 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
    (Real.logb 2 (1 / (2 * cBound)))

lemma muProtoUniform_def (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) :
    muProtoUniform rBar γ aMax τ cBound =
      min (Real.logb 2 (τ / (12 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
        (Real.logb 2 (1 / (2 * cBound))) :=
  rfl

/-- Decay exponent $\mu$ using the paper's factor $6$ from `thm:convergence_prototype` and
`thm:subopt_dist_policy` (valid when $1 \le \mu$, with repaired $\nu'_{\mathrm{rep}}$). -/
noncomputable def muProto (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) : ℝ :=
  min (Real.logb 2 (τ / (6 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
    (Real.logb 2 (1 / (2 * cBound)))

lemma muProto_def (rBar γ : ℝ) (aMax : ℕ) (τ cBound : ℝ) :
    muProto rBar γ aMax τ cBound =
      min (Real.logb 2 (τ / (6 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1)))
        (Real.logb 2 (1 / (2 * cBound))) :=
  rfl

private lemma max_four_mul_nuPrimeRep_ge_two {rBar γ μ : ℝ} (hr : 0 ≤ rBar) (hγ : γ < 4 / 5) :
    2 * nuPrimeRep rBar γ ≤ max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep rBar γ :=
  mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_left _ _)) (nuPrimeRep_nonneg hr hγ)

private lemma two_pow_add_one_mul_nuPrimeRep_ge_two {rBar γ μ : ℝ} (hr : 0 ≤ rBar)
    (hγ : γ < 4 / 5) (hμ : 0 ≤ μ) :
    2 * nuPrimeRep rBar γ ≤ (2 : ℝ) ^ (μ + 1) * nuPrimeRep rBar γ := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (μ + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    simpa using this
  exact mul_le_mul_of_nonneg_right h2 (nuPrimeRep_nonneg hr hγ)

private lemma isDecayMatrix_qSecondInterMat_qFn {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) {ν' μ τ : ℝ} (ζ : Policy V S A)
    (hQ : IsQDecay G ν' μ (fun r u b ↦ M.localQFn r τ ζ u b)) :
    IsDecayMatrix G (max 4 ((2 : ℝ) ^ (μ + 1)) * ν') μ (qSecondInterMat (M.qFn τ ζ)) := by
  have hqavg : (fun u a ↦ (∑ ℓ : V, M.localQFn ℓ τ ζ u a) / (Fintype.card V : ℝ)) =
      M.qFn τ ζ :=
    funext fun u ↦ funext fun a ↦ (M.qFn_eq_avg_localQFn τ ζ u a).symm
  simpa only [hqavg] using isDecayMatrix_qSecondInterMat hQ

private lemma isDecayMatrix_qSecondInterMat_qFn_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) {ν' μ τ : ℝ} (hμ : 1 ≤ μ) (ζ : Policy V S A)
    (hQ : IsQDecay G ν' μ (fun r u b ↦ M.localQFn r τ ζ u b)) :
    IsDecayMatrix G ((2 : ℝ) ^ (μ + 1) * ν') μ (qSecondInterMat (M.qFn τ ζ)) := by
  have hqavg : (fun u a ↦ (∑ ℓ : V, M.localQFn ℓ τ ζ u a) / (Fintype.card V : ℝ)) =
      M.qFn τ ζ :=
    funext fun u ↦ funext fun a ↦ (M.qFn_eq_avg_localQFn τ ζ u a).symm
  simpa only [hqavg] using isDecayMatrix_qSecondInterMat_of_one_le hμ hQ

private lemma isDecayMatrix_transTVMat_of_mu_le_logb {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) {μ cBound : ℝ} (hμ : 0 < μ)
    (hc0 : 0 < cBound) (hμ_le : μ ≤ Real.logb 2 (1 / (2 * cBound)))
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound) :
    IsDecayMatrix G (1 / 2) μ M.transTVMat := by
  have hpow : (2 : ℝ) ^ μ ≤ 1 / (2 * cBound) := by
    have hpos : 0 < 1 / (2 * cBound) := by positivity
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hμ_le).trans_eq
      (Real.rpow_logb two_pos (by norm_num) hpos)
  have h2c : (2 : ℝ) ^ μ * cBound ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hpow hc0.le
    have heq : 1 / (2 * cBound) * cBound = 1 / 2 := by field_simp [hc0.ne']
    linarith
  refine isDecayMatrix_transTVMat_of_sum_le M hμ (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hCrow i) (Real.rpow_nonneg zero_le_two _)).trans h2c
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hCcol j) (Real.rpow_nonneg zero_le_two _)).trans h2c

private lemma logb_bounds_muProtoUniform {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ) :
    0 < muProtoUniform M.rBar M.γ (actionMax A) τ cBound ∧
      0 < τ ∧
      IsDecayMatrix G (1 / 2) (muProtoUniform M.rBar M.γ (actionMax A) τ cBound) M.transTVMat ∧
      3 * max 4 ((2 : ℝ) ^ (muProtoUniform M.rBar M.γ (actionMax A) τ cBound + 1)) *
        nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
  have hnu'_pos : 0 < nuPrimeRep M.rBar M.γ := by
    rw [nuPrimeRep_def]
    have h1 : 0 < 4 - M.γ := by linarith
    have h2 : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  have hden_pos : 0 < 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
    positivity
  have hτ_pos : 0 < τ := hden_pos.trans hτ_lt
  have h1_lt_t : 1 < τ / (12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1) :=
    (one_lt_div hden_pos).mpr hτ_lt
  have h1_lt_c : 1 < 1 / (2 * cBound) := (one_lt_div (by positivity)).mpr (by linarith)
  have hlog1 : 0 < Real.logb 2
      (τ / (12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1)) :=
    Real.logb_pos one_lt_two h1_lt_t
  have hlog2 : 0 < Real.logb 2 (1 / (2 * cBound)) := Real.logb_pos one_lt_two h1_lt_c
  set μ := muProtoUniform M.rBar M.γ (actionMax A) τ cBound
  have hμ_pos : 0 < μ := lt_min hlog1 hlog2
  have hC := isDecayMatrix_transTVMat_of_mu_le_logb M hμ_pos hc0 (min_le_right _ _) hCrow hCcol
  have hpow : (2 : ℝ) ^ μ ≤
      τ / (12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_left _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (div_pos hτ_pos hden_pos))
  have h12 : 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 * (2 : ℝ) ^ μ ≤ τ :=
    (mul_le_mul_of_nonneg_left hpow hden_pos.le).trans_eq (mul_div_cancel₀ τ hden_pos.ne')
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ μ := Real.one_le_rpow one_le_two hμ_pos.le
  have hmax_le : max 4 ((2 : ℝ) ^ (μ + 1)) ≤ 4 * (2 : ℝ) ^ μ := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    exact max_le (by linarith) (by linarith)
  have hτ_ge : 3 * max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
    have hnn : 0 ≤ 3 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by positivity
    calc 3 * max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ *
          (actionMax A : ℝ) ^ 2 * Real.exp 1
        = max 4 ((2 : ℝ) ^ (μ + 1)) *
            (3 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1) := by ring
      _ ≤ (4 * (2 : ℝ) ^ μ) *
            (3 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1) :=
          mul_le_mul_of_nonneg_right hmax_le hnn
      _ = 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 * (2 : ℝ) ^ μ := by
          ring
      _ ≤ τ := h12
  exact ⟨hμ_pos, hτ_pos, hC, hτ_ge⟩

private lemma logb_bounds_muProto {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hτ : 0 < τ) (hc0 : 0 < cBound)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hμ : 1 ≤ muProto M.rBar M.γ (actionMax A) τ cBound) :
    0 < muProto M.rBar M.γ (actionMax A) τ cBound ∧
      IsDecayMatrix G (1 / 2) (muProto M.rBar M.γ (actionMax A) τ cBound) M.transTVMat ∧
      3 * ((2 : ℝ) ^ (muProto M.rBar M.γ (actionMax A) τ cBound + 1) * nuPrimeRep M.rBar M.γ) *
        (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
  have hnu'_pos : 0 < nuPrimeRep M.rBar M.γ := by
    rw [nuPrimeRep_def]
    have h1 : 0 < 4 - M.γ := by linarith
    have h2 : 0 < 4 - 5 * M.γ := by linarith
    positivity
  have hA_pos : (0 : ℝ) < (actionMax A : ℝ) ^ 2 := by
    have : (0 : ℝ) < actionMax A := by exact_mod_cast actionMax_pos A
    positivity
  have hden_pos : 0 < 6 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 := by
    positivity
  set μ := muProto M.rBar M.γ (actionMax A) τ cBound
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ
  have hC := isDecayMatrix_transTVMat_of_mu_le_logb M hμ_pos hc0 (min_le_right _ _) hCrow hCcol
  have hpow : (2 : ℝ) ^ μ ≤
      τ / (6 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_left _ _)).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (div_pos hτ hden_pos))
  have h6 : 6 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 * (2 : ℝ) ^ μ ≤ τ :=
    (mul_le_mul_of_nonneg_left hpow hden_pos.le).trans_eq (mul_div_cancel₀ τ hden_pos.ne')
  have hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    linarith
  exact ⟨hμ_pos, hC, hτ_ge⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Every policy in $\Delta_{1/2,\mu,\sigma}$ with $\sigma = \nu'_{\mathrm{rep}} / (n\tau)$ induces
$(\nu'_{\mathrm{rep}}, \mu)$-decay local $Q$-functions. -/
lemma NetworkMDP.isQDecay_localQFn_of_mem_deltaDecayPolicy [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat) {ζ : Policy V S A}
    (hζ : DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ) :
    IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ u b) := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnt : (Fintype.card V : ℝ) * τ *
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ≤ nuPrimeRep M.rBar M.γ := by
    have heq : (Fintype.card V : ℝ) * τ *
        (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) = nuPrimeRep M.rBar M.γ := by
      field_simp [hV, hτ.ne']
    exact heq.le
  exact M.isQDecay_localQFn_nuPrimeRep hγ hτ.le hζ.2 hζ.1 le_rfl hC hnt

/-- Closure of $\Delta_{1/2,\mu,\sigma}$ under one step of `M.prototypeStep τ`, parameterized by
`nuH` so both general $\mu > 0$ and $\mu \ge 1$ specializations apply directly. -/
theorem NetworkMDP.prototypeStep_mem_deltaDecayPolicy [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ nuH τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hν'_le : 2 * nuPrimeRep M.rBar M.γ ≤ nuH)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) {ζ : Policy V S A}
    (hζ : DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ)
    (hH : IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ u b) →
      IsDecayMatrix G nuH μ (qSecondInterMat (M.qFn τ ζ))) :
    DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
        (M.prototypeStep τ ζ) ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ u b) := by
  have hQ := M.isQDecay_localQFn_of_mem_deltaDecayPolicy hγ hτ hC hζ
  have hH_mat := hH hQ
  have hqavg : (fun u a ↦ (∑ ℓ : V, M.localQFn ℓ τ ζ u a) / (Fintype.card V : ℝ)) =
      M.qFn τ ζ :=
    funext fun u ↦ funext fun a ↦ (M.qFn_eq_avg_localQFn τ ζ u a).symm
  have hH_avg : IsDecayMatrix G nuH μ
      (qSecondInterMat (fun u a ↦ (∑ ℓ : V, M.localQFn ℓ τ ζ u a) / (Fintype.card V : ℝ))) := by
    rwa [hqavg]
  obtain ⟨ζ₀, ⟨hζ₀_max, hζ₀_dec⟩, -⟩ := lem_q_policy hQ hH_avg hν'_le hτ hτ_ge
  have heq : M.prototypeStep τ ζ = ζ₀ :=
    M.prototypeStep_eq_of_isMax hQ hH_mat hν'_le hτ hτ_ge fun s π' ↦ by
      rw [← hqavg]; exact hζ₀_max s π'
  obtain ⟨_, _, _, hhalf⟩ := three_mul_exp_one_le_bounds A hQ.1 hν'_le hτ hτ_ge
  refine ⟨⟨hζ₀_dec.1.mono_nu hhalf, hζ₀_dec.2⟩ |> fun h ↦ heq ▸ h, hQ⟩

private theorem prototypeIter_closure_aux [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ nuH τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hν'_le : 2 * nuPrimeRep M.rBar M.γ ≤ nuH)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hH : ∀ ζ' : Policy V S A,
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ' u b) →
      IsDecayMatrix G nuH μ (qSecondInterMat (M.qFn τ ζ')))
    {ζ₀ : Policy V S A}
    (hζ₀ : DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ₀) :
    (∀ m : ℕ, DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
        (M.prototypeIter τ ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay G (nuPrimeRep M.rBar M.γ) μ
        (fun r u b ↦ M.localQFn r τ (M.prototypeIter τ ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
        M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖) := by
  have hdec : ∀ m : ℕ, DeltaDecayPolicy G (1 / 2) μ
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) (M.prototypeIter τ ζ₀ m) := by
    intro m
    induction m with
    | zero => exact hζ₀
    | succ m ih =>
      rw [M.prototypeIter_succ]
      exact (M.prototypeStep_mem_deltaDecayPolicy hγ hτ hC hν'_le hτ_ge ih
        (hH (M.prototypeIter τ ζ₀ m))).1
  refine ⟨hdec, fun m ↦ M.isQDecay_localQFn_of_mem_deltaDecayPolicy hγ hτ hC (hdec m),
    fun m ↦ M.norm_valueFn_prototypeIter_sub_optValue_le τ ζ₀ m⟩

/-- **Theorem `thm:convergence_prototype`** (general $\mu > 0$): under `γ < 4 / 5`,
`(1/2, μ)`-decay of `M.transTVMat`, and the uniform threshold
`3 * max 4 (2 ^ (μ + 1)) * nuPrimeRep M.rBar M.γ * (actionMax A) ^ 2 * exp 1 ≤ τ`, the class
$\Delta_{1/2, \mu, \sigma}$ is invariant under `M.prototypeIter`, every iterate has
$(\nu'_{\mathrm{rep}}, \mu)$-decay local $Q$-functions, and $V^{\zeta^m}$ converges to $V^*$ at
geometric rate $\gamma^m$. -/
theorem NetworkMDP.thm_convergence_prototype [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    {ζ₀ : Policy V S A}
    (hζ₀ : DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ₀) :
    (∀ m : ℕ, DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
        (M.prototypeIter τ ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay G (nuPrimeRep M.rBar M.γ) μ
        (fun r u b ↦ M.localQFn r τ (M.prototypeIter τ ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
        M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖) := by
  have hτ' : 3 * (max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by linarith
  exact prototypeIter_closure_aux M hγ hτ hC
    (max_four_mul_nuPrimeRep_ge_two M.rBar_nonneg hγ) hτ'
    (fun ζ' hQ ↦ isDecayMatrix_qSecondInterMat_qFn M ζ' hQ) hζ₀

/-- **Theorem `thm:convergence_prototype`** specialized to `1 ≤ μ`, using the paper's decay
factor `2 ^ (μ + 1)`. -/
theorem NetworkMDP.thm_convergence_prototype_of_one_le [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hμ : 1 ≤ μ) (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    {ζ₀ : Policy V S A}
    (hζ₀ : DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ₀) :
    (∀ m : ℕ, DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ))
        (M.prototypeIter τ ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay G (nuPrimeRep M.rBar M.γ) μ
        (fun r u b ↦ M.localQFn r τ (M.prototypeIter τ ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
        M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖) :=
  prototypeIter_closure_aux M hγ hτ hC
    (two_pow_add_one_mul_nuPrimeRep_ge_two M.rBar_nonneg hγ (by linarith)) hτ_ge
    (fun ζ' hQ ↦ isDecayMatrix_qSecondInterMat_qFn_of_one_le M hμ ζ' hQ) hζ₀

/-- Explicit `Real.logb 2` formulation of `thm:convergence_prototype` with denominator `12` valid
for all `0 < μ = muProtoUniform M.rBar M.γ (actionMax A) τ cBound`. -/
theorem NetworkMDP.thm_convergence_prototype_logb [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ)
    {ζ₀ : Policy V S A}
    (hζ₀ : DeltaDecayPolicy G (1 / 2) (muProtoUniform M.rBar M.γ (actionMax A) τ cBound)
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ₀) :
    (∀ m : ℕ, DeltaDecayPolicy G (1 / 2) (muProtoUniform M.rBar M.γ (actionMax A) τ cBound)
        (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) (M.prototypeIter τ ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay G (nuPrimeRep M.rBar M.γ)
        (muProtoUniform M.rBar M.γ (actionMax A) τ cBound)
        (fun r u b ↦ M.localQFn r τ (M.prototypeIter τ ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
        M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖) := by
  obtain ⟨_, hτ, hC, hτ_ge⟩ := logb_bounds_muProtoUniform M hrBar hγ hc0 hc1 hCrow hCcol hτ_lt
  exact M.thm_convergence_prototype hγ hτ hC hτ_ge hζ₀

/-- Explicit `Real.logb 2` formulation of `thm:convergence_prototype` with the paper's factor `6`
when `1 ≤ muProto M.rBar M.γ (actionMax A) τ cBound`. -/
theorem NetworkMDP.thm_convergence_prototype_logb_of_one_le [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hτ : 0 < τ) (hc0 : 0 < cBound)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hμ : 1 ≤ muProto M.rBar M.γ (actionMax A) τ cBound)
    {ζ₀ : Policy V S A}
    (hζ₀ : DeltaDecayPolicy G (1 / 2) (muProto M.rBar M.γ (actionMax A) τ cBound)
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζ₀) :
    (∀ m : ℕ, DeltaDecayPolicy G (1 / 2) (muProto M.rBar M.γ (actionMax A) τ cBound)
        (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) (M.prototypeIter τ ζ₀ m)) ∧
      (∀ m : ℕ, IsQDecay G (nuPrimeRep M.rBar M.γ)
        (muProto M.rBar M.γ (actionMax A) τ cBound)
        (fun r u b ↦ M.localQFn r τ (M.prototypeIter τ ζ₀ m) u b)) ∧
      (∀ m : ℕ, ‖M.valueFn τ (M.prototypeIter τ ζ₀ m) - M.optValue τ‖ ≤
        M.γ ^ m * ‖M.valueFn τ ζ₀ - M.optValue τ‖) := by
  obtain ⟨_, hC, hτ_ge⟩ := logb_bounds_muProto M hrBar hγ hτ hc0 hCrow hCcol hμ
  exact M.thm_convergence_prototype_of_one_le hγ hμ hτ hC hτ_ge hζ₀

end PrototypeClosure

section CompactnessExtraction

private lemma tendsto_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds (a x))) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (nhds (∑ x ∈ s, a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma tendsto_finsetSum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hadd :=
      (hf x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))
    rwa [zero_add] at hadd

private lemma isPolicySigmaRegular_of_tendsto {V : Type*} {S A : V → Type*} {σ : ℝ}
    {ζseq : ℕ → Policy V S A} {ζstar : Policy V S A}
    (hreg : ∀ k : ℕ, IsPolicySigmaRegular σ (ζseq k))
    (htend : ∀ i : V, ∀ s : JointState S, ∀ a_i : A i,
      Tendsto (fun k : ℕ ↦ (ζseq k i s a_i).toReal) atTop (nhds (ζstar i s a_i).toReal)) :
    IsPolicySigmaRegular σ ζstar := fun i s a a' ↦
  le_of_tendsto_of_tendsto' (htend i s a) ((htend i s a').const_mul (Real.exp σ))
    fun k ↦ hreg k i s a a'

private lemma isPolicyDecay_of_tendsto {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (A i)] {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 < μ)
    {ζseq : ℕ → Policy V S A} {ζstar : Policy V S A} {ε : ℕ → ℝ}
    (hdec : ∀ k : ℕ, IsPolicyDecay G ν μ (ζseq k))
    (hε : Tendsto ε atTop (nhds 0)) (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hle : ∀ k : ℕ, ∀ i : V, ∀ s : JointState S, pmfTvDist (ζseq k i s) (ζstar i s) ≤ ε k) :
    IsPolicyDecay G ν μ ζstar := by
  have hZ_le : ∀ (k : ℕ) (i j : V) (s s' : JointState S),
      (∀ r, r ≠ j → s r = s' r) →
      pmfTvDist (ζstar i s) (ζstar i s') ≤ policyInterMat (ζseq k) i j + 2 * ε k := by
    intro k i j s s' heq
    have htri := pmfTvDist_triangle (ζstar i s) (ζseq k i s) (ζstar i s')
    have htri2 := pmfTvDist_triangle (ζseq k i s) (ζseq k i s') (ζstar i s')
    have hmat := pmfTvDist_le_policyInterMat (ζseq k) i j heq
    rw [pmfTvDist_comm (ζstar i s) (ζseq k i s)] at htri
    linarith [hle k i s, hle k i s']
  refine ⟨hν, hμ, policyInterMat_nonneg ζstar, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine le_antisymm (policyInterMat_le_of_forall ζstar i j le_rfl fun s s' heq ↦ ?_)
      (policyInterMat_nonneg ζstar i j)
    have hlim : Tendsto (fun k : ℕ ↦ 2 * ε k) atTop (nhds 0) := by
      simpa using hε.const_mul (2 : ℝ)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      have hk := hZ_le k i j s s' heq
      rwa [(hdec k).2.2.2.1 i j hnr, zero_add] at hk)
  · have hsum_bd : ∀ k : ℕ,
        ∑ j : V, policyInterMat ζstar i j * ((G.dist i j : ℝ) + 1) ^ μ ≤
          ν + (2 * ε k) * ∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ := fun k ↦ by
      have hZ_k : ∀ j : V, policyInterMat ζstar i j ≤ policyInterMat (ζseq k) i j + 2 * ε k :=
        fun j ↦ policyInterMat_le_of_forall ζstar i j
          (add_nonneg (policyInterMat_nonneg _ i j) (mul_nonneg zero_le_two (hε_nn k)))
          fun s s' heq ↦ hZ_le k i j s s' heq
      calc ∑ j : V, policyInterMat ζstar i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ ∑ j : V, (policyInterMat (ζseq k) i j + 2 * ε k) * ((G.dist i j : ℝ) + 1) ^ μ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hZ_k j) (Real.rpow_nonneg (by positivity) _)
        _ = ∑ j : V, policyInterMat (ζseq k) i j * ((G.dist i j : ℝ) + 1) ^ μ +
              (2 * ε k) * ∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ ν + (2 * ε k) * ∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ :=
            add_le_add ((hdec k).2.2.2.2.1 i) le_rfl
    have hlim : Tendsto (fun k : ℕ ↦
        ν + (2 * ε k) * ∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ) atTop (nhds ν) := by
      simpa using tendsto_const_nhds.add
        ((hε.const_mul (2 : ℝ)).mul_const (∑ j : V, ((G.dist i j : ℝ) + 1) ^ μ))
    exact ge_of_tendsto hlim (Eventually.of_forall hsum_bd)
  · have hsum_bd : ∀ k : ℕ,
        ∑ i : V, policyInterMat ζstar i j * ((G.dist i j : ℝ) + 1) ^ μ ≤
          ν + (2 * ε k) * ∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ := fun k ↦ by
      have hZ_k : ∀ i : V, policyInterMat ζstar i j ≤ policyInterMat (ζseq k) i j + 2 * ε k :=
        fun i ↦ policyInterMat_le_of_forall ζstar i j
          (add_nonneg (policyInterMat_nonneg _ i j) (mul_nonneg zero_le_two (hε_nn k)))
          fun s s' heq ↦ hZ_le k i j s s' heq
      calc ∑ i : V, policyInterMat ζstar i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ ∑ i : V, (policyInterMat (ζseq k) i j + 2 * ε k) * ((G.dist i j : ℝ) + 1) ^ μ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hZ_k i) (Real.rpow_nonneg (by positivity) _)
        _ = ∑ i : V, policyInterMat (ζseq k) i j * ((G.dist i j : ℝ) + 1) ^ μ +
              (2 * ε k) * ∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ ν + (2 * ε k) * ∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ :=
            add_le_add ((hdec k).2.2.2.2.2 j) le_rfl
    have hlim : Tendsto (fun k : ℕ ↦
        ν + (2 * ε k) * ∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ) atTop (nhds ν) := by
      simpa using tendsto_const_nhds.add
        ((hε.const_mul (2 : ℝ)).mul_const (∑ i : V, ((G.dist i j : ℝ) + 1) ^ μ))
    exact ge_of_tendsto hlim (Eventually.of_forall hsum_bd)

private lemma exists_subseq_tendsto_policy {V : Type*} [Finite V] {S A : V → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)] (ζseq : ℕ → Policy V S A) :
    ∃ (ζstar : Policy V S A) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (i : V) (s : JointState S) (a_i : A i),
        Tendsto (fun k : ℕ ↦ (ζseq (φ k) i s a_i).toReal) atTop
          (nhds (ζstar i s a_i).toReal) := by
  classical
  have hfinA : ∀ i : V, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  let ι := Σ i : V, JointState S × A i
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let xseq : ℕ → ι → ℝ := fun m ⟨i, s, a_i⟩ ↦ (ζseq m i s a_i).toReal
  have hxseq : ∀ m : ℕ, xseq m ∈ K := fun m ⟨i, s, a_i⟩ _ ↦
    (ζseq m i s).isProbDist_toProbDist.mem_Icc a_i
  obtain ⟨xstar, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hxseq
  have htend_x : ∀ (i : V) (s : JointState S) (a_i : A i),
      Tendsto (fun k : ℕ ↦ (ζseq (φ k) i s a_i).toReal) atTop (nhds (xstar ⟨i, s, a_i⟩)) := by
    intro i s a_i
    exact ((continuous_apply (⟨i, s, a_i⟩ : ι)).tendsto xstar).comp hlim
  have hprob : ∀ (i : V) (s : JointState S), IsProbDist (fun a_i : A i ↦ xstar ⟨i, s, a_i⟩) := by
    intro i s
    refine isProbDist_iff.mpr ⟨fun a_i ↦ ge_of_tendsto (htend_x i s a_i)
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), ?_⟩
    have hsum : Tendsto (fun k : ℕ ↦ ∑ a_i : A i, (ζseq (φ k) i s a_i).toReal) atTop
        (nhds (∑ a_i : A i, xstar ⟨i, s, a_i⟩)) :=
      tendsto_finsetSum Finset.univ fun a_i _ ↦ htend_x i s a_i
    have h1 : Tendsto (fun k : ℕ ↦ ∑ a_i : A i, (ζseq (φ k) i s a_i).toReal) atTop (nhds 1) := by
      simp only [PMF.sum_toReal_eq_one]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum h1
  refine ⟨fun i s ↦ (hprob i s).toPMF, φ, hφ, fun i s a_i ↦ ?_⟩
  dsimp only
  rw [IsProbDist.toReal_toPMF_apply]
  exact htend_x i s a_i

private lemma tendsto_pmfTvDist_of_tendsto_toReal {V : Type*} {S A : V → Type*}
    [∀ i, Fintype (A i)] {ζseq : ℕ → Policy V S A} {ζstar : Policy V S A}
    (htend_pt : ∀ (i : V) (s : JointState S) (a_i : A i),
      Tendsto (fun k : ℕ ↦ (ζseq k i s a_i).toReal) atTop (nhds (ζstar i s a_i).toReal))
    (i : V) (s : JointState S) :
    Tendsto (fun k : ℕ ↦ pmfTvDist (ζseq k i s) (ζstar i s)) atTop (nhds 0) := by
  simp only [pmfTvDist_def, tvDistVec_apply]
  have hterm : ∀ a_i : A i, Tendsto (fun k : ℕ ↦
      |(ζseq k i s a_i).toReal - (ζstar i s a_i).toReal|) atTop (nhds 0) := fun a_i ↦ by
    have hsub := ((htend_pt i s a_i).sub (tendsto_const_nhds (x := (ζstar i s a_i).toReal))).abs
    simpa only [sub_self, abs_zero] using hsub
  have hsum := tendsto_finsetSum_zero Finset.univ fun a_i _ ↦ hterm a_i
  have hmul := hsum.const_mul (1 / 2 : ℝ)
  rwa [mul_zero] at hmul

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

private lemma tendsto_valueFn_of_tendsto_tv [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ σ : ℝ} (hτ : 0 < τ)
    (ζseq : ℕ → Policy V S A) (ζstar : Policy V S A)
    (hreg_seq : ∀ k : ℕ, IsPolicySigmaRegular σ (ζseq k))
    (hreg_star : IsPolicySigmaRegular σ ζstar)
    (hQ_star : IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar u b))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (nhds 0))
    (hle : ∀ k : ℕ, ∀ i : V, ∀ s : JointState S, pmfTvDist (ζseq k i s) (ζstar i s) ≤ ε k) :
    Tendsto (fun k : ℕ ↦ M.valueFn τ (ζseq k)) atTop (nhds (M.valueFn τ ζstar)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := (1 / (1 - M.γ)) * (τ * σ + nuPrimeRep M.rBar M.γ / (Fintype.card V : ℝ))
  have hC_nn : 0 ≤ C := by
    have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
    have hnu : 0 ≤ nuPrimeRep M.rBar M.γ := nuPrimeRep_nonneg M.rBar_nonneg hγ
    have hsig : 0 ≤ σ :=
      (hreg_star (Classical.arbitrary V) fun i ↦ Classical.arbitrary (S i)).sigma_nonneg
    positivity
  have hbd : ∀ k : ℕ, ‖M.valueFn τ (ζseq k) - M.valueFn τ ζstar‖ ≤
      C * ((Fintype.card V : ℝ) * ε k) := fun k ↦ by
    have hdiff := M.norm_valueFn_sub_le_of_tv hτ.le (hreg_seq k) hreg_star hQ_star
    have hsum : ∑ i : V, Finset.univ.sup' Finset.univ_nonempty
        (fun s : JointState S ↦ pmfTvDist (ζseq k i s) (ζstar i s)) ≤
        (Fintype.card V : ℝ) * ε k := by
      calc ∑ i : V, Finset.univ.sup' Finset.univ_nonempty
            (fun s : JointState S ↦ pmfTvDist (ζseq k i s) (ζstar i s))
          ≤ ∑ _i : V, ε k := Finset.sum_le_sum fun i _ ↦
            Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ hle k i s
        _ = (Fintype.card V : ℝ) * ε k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hdiff.trans (mul_le_mul_of_nonneg_left hsum hC_nn)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  have hlim := ((hε.const_mul (Fintype.card V : ℝ)).const_mul C)
  rwa [mul_zero, mul_zero] at hlim

private lemma doubleSum_zero_le_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ι₁ → ι₂ → ℕ → ℝ) (hf_nn : ∀ i j n, 0 ≤ f i j n)
    (hf_tend : ∀ i j, Tendsto (f i j) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i : ι₁, ∑ j : ι₂, f i j n) atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ ∑ i : ι₁, ∑ j : ι₂, f i j n) ∧
      (∀ n : ℕ, ∀ i : ι₁, ∀ j : ι₂, f i j n ≤ ∑ i' : ι₁, ∑ j' : ι₂, f i' j' n) := by
  refine ⟨?_, fun n ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _ n,
    fun n i j ↦ ?_⟩
  · exact tendsto_finsetSum_zero Finset.univ fun i _ ↦
      tendsto_finsetSum_zero Finset.univ fun j _ ↦ hf_tend i j
  · have h1 : f i j n ≤ ∑ j' : ι₂, f i j' n :=
      Finset.single_le_sum (fun j' _ ↦ hf_nn i j' n) (Finset.mem_univ j)
    have h2 : (∑ j' : ι₂, f i j' n) ≤ ∑ i' : ι₁, ∑ j' : ι₂, f i' j' n :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hf_nn i' j' n)
        (Finset.mem_univ i)
    exact h1.trans h2

private theorem exists_optPolicy_of_convergent_seq [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (ζseq : ℕ → Policy V S A) (ζstar : Policy V S A)
    (hdec : ∀ k : ℕ,
      DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) (ζseq k))
    (htend_pt : ∀ (i : V) (s : JointState S) (a_i : A i),
      Tendsto (fun k : ℕ ↦ (ζseq k i s a_i).toReal) atTop (nhds (ζstar i s a_i).toReal))
    (htend_V_opt : Tendsto (fun k : ℕ ↦ M.valueFn τ (ζseq k)) atTop (nhds (M.optValue τ))) :
    ∃ ζstar' : Policy V S A,
      DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar' ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar' u b) ∧
      M.valueFn τ ζstar' = M.optValue τ ∧
      M.valueFn τ ζstar' = M.softBellman τ (M.valueFn τ ζstar') ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar' := by
  have htend_tv : ∀ (i : V) (s : JointState S),
      Tendsto (fun k : ℕ ↦ pmfTvDist (ζseq k i s) (ζstar i s)) atTop (nhds 0) :=
    fun i s ↦ tendsto_pmfTvDist_of_tendsto_toReal htend_pt i s
  obtain ⟨hε_tend, hε_nn, hε_le⟩ := doubleSum_zero_le_bounds
    (fun (i : V) (s : JointState S) (k : ℕ) ↦ pmfTvDist (ζseq k i s) (ζstar i s))
    (fun _ _ _ ↦ pmfTvDist_nonneg _ _) htend_tv
  have hstar_reg : IsPolicySigmaRegular
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar :=
    isPolicySigmaRegular_of_tendsto (fun k ↦ (hdec k).2) htend_pt
  have hstar_dec : IsPolicyDecay G (1 / 2) μ ζstar :=
    isPolicyDecay_of_tendsto (by norm_num) hC.2.1 (fun k ↦ (hdec k).1) hε_tend hε_nn hε_le
  have hstar_dd : DeltaDecayPolicy G (1 / 2) μ
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar :=
    ⟨hstar_dec, hstar_reg⟩
  have hstar_Q : IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar u b) :=
    M.isQDecay_localQFn_of_mem_deltaDecayPolicy hγ hτ hC hstar_dd
  have htend_V_sub : Tendsto (fun k : ℕ ↦ M.valueFn τ (ζseq k)) atTop
      (nhds (M.valueFn τ ζstar)) :=
    tendsto_valueFn_of_tendsto_tv M hγ hτ ζseq ζstar
      (fun k ↦ (hdec k).2) hstar_reg hstar_Q _ hε_tend hε_le
  have hval : M.valueFn τ ζstar = M.optValue τ := tendsto_nhds_unique htend_V_sub htend_V_opt
  have hfix : M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) := by
    rw [hval, M.softBellman_optValue]
  exact ⟨ζstar, hstar_dd, hstar_Q, hval, hfix,
    fun ρ ζ ↦ M.objective_le_of_eq_softBellman ρ τ hfix ζ⟩

private theorem exists_optPolicy_mem_deltaDecayPolicy_aux [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ nuH τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hν'_le : 2 * nuPrimeRep M.rBar M.γ ≤ nuH)
    (hτ_ge : 3 * nuH * (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ)
    (hH : ∀ ζ' : Policy V S A,
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζ' u b) →
      IsDecayMatrix G nuH μ (qSecondInterMat (M.qFn τ ζ'))) :
    ∃ ζstar : Policy V S A,
      DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar u b) ∧
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := by
  have hσ_nn : 0 ≤ nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ) :=
    div_nonneg (nuPrimeRep_nonneg M.rBar_nonneg hγ) (by positivity)
  have hunif : DeltaDecayPolicy G (1 / 2) μ
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) (uniformPolicy V S A) :=
    uniformPolicy_mem_deltaDecayPolicy (by norm_num) hC.2.1 hσ_nn
  obtain ⟨hdec_seq, -, -⟩ := prototypeIter_closure_aux M hγ hτ hC hν'_le hτ_ge hH hunif
  obtain ⟨ζstar, φ, hφ, htend_pt⟩ :=
    exists_subseq_tendsto_policy (M.prototypeIter τ (uniformPolicy V S A))
  exact exists_optPolicy_of_convergent_seq M hγ hτ hC
    (fun k ↦ M.prototypeIter τ (uniformPolicy V S A) (φ k)) ζstar
    (fun k ↦ hdec_seq (φ k)) htend_pt
    ((M.tendsto_valueFn_prototypeIter τ (uniformPolicy V S A)).comp hφ.tendsto_atTop)

/-- Existence of a globally optimal policy $\zeta^* \in \Delta_{1/2,\mu,\sigma}$ with
$(\nu'_{\mathrm{rep}}, \mu)$-decay local $Q$-functions (general $\mu > 0$). -/
theorem NetworkMDP.exists_optPolicy_mem_deltaDecayPolicy [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    ∃ ζstar : Policy V S A,
      DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar u b) ∧
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := by
  have hτ' : 3 * (max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ := by linarith
  exact exists_optPolicy_mem_deltaDecayPolicy_aux M hγ hτ hC
    (max_four_mul_nuPrimeRep_ge_two M.rBar_nonneg hγ) hτ'
    (fun ζ' hQ ↦ isDecayMatrix_qSecondInterMat_qFn M ζ' hQ)

/-- Existence of a globally optimal policy $\zeta^* \in \Delta_{1/2,\mu,\sigma}$ specialized to
`1 ≤ μ`. -/
theorem NetworkMDP.exists_optPolicy_mem_deltaDecayPolicy_of_one_le [Nonempty V]
    [∀ i, Nonempty (S i)] (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hμ : 1 ≤ μ)
    (hτ : 0 < τ) (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) :
    ∃ ζstar : Policy V S A,
      DeltaDecayPolicy G (1 / 2) μ (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) μ (fun r u b ↦ M.localQFn r τ ζstar u b) ∧
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar :=
  exists_optPolicy_mem_deltaDecayPolicy_aux M hγ hτ hC
    (two_pow_add_one_mul_nuPrimeRep_ge_two M.rBar_nonneg hγ (by linarith)) hτ_ge
    (fun ζ' hQ ↦ isDecayMatrix_qSecondInterMat_qFn_of_one_le M hμ ζ' hQ)

/-- Explicit `Real.logb 2` version of `exists_optPolicy_mem_deltaDecayPolicy` using
`muProtoUniform` (factor `12`). -/
theorem NetworkMDP.exists_optPolicy_mem_deltaDecayPolicy_logb [Nonempty V] [∀ i, Nonempty (S i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ) :
    ∃ ζstar : Policy V S A,
      DeltaDecayPolicy G (1 / 2) (muProtoUniform M.rBar M.γ (actionMax A) τ cBound)
        (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) (muProtoUniform M.rBar M.γ (actionMax A) τ cBound)
        (fun r u b ↦ M.localQFn r τ ζstar u b) ∧
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := by
  obtain ⟨_, hτ, hC, hτ_ge⟩ := logb_bounds_muProtoUniform M hrBar hγ hc0 hc1 hCrow hCcol hτ_lt
  exact M.exists_optPolicy_mem_deltaDecayPolicy hγ hτ hC hτ_ge

/-- Explicit `Real.logb 2` version of `exists_optPolicy_mem_deltaDecayPolicy` using `muProto`
(factor `6`) when `1 ≤ muProto`. -/
theorem NetworkMDP.exists_optPolicy_mem_deltaDecayPolicy_logb_of_one_le [Nonempty V]
    [∀ i, Nonempty (S i)] (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5)
    {cBound τ : ℝ} (hτ : 0 < τ) (hc0 : 0 < cBound)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hμ : 1 ≤ muProto M.rBar M.γ (actionMax A) τ cBound) :
    ∃ ζstar : Policy V S A,
      DeltaDecayPolicy G (1 / 2) (muProto M.rBar M.γ (actionMax A) τ cBound)
        (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar ∧
      IsQDecay G (nuPrimeRep M.rBar M.γ) (muProto M.rBar M.γ (actionMax A) τ cBound)
        (fun r u b ↦ M.localQFn r τ ζstar u b) ∧
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := by
  obtain ⟨_, hC, hτ_ge⟩ := logb_bounds_muProto M hrBar hγ hτ hc0 hCrow hCcol hμ
  exact M.exists_optPolicy_mem_deltaDecayPolicy_of_one_le hγ hμ hτ hC hτ_ge

end CompactnessExtraction

section TruncatedPolicySuboptimality

/-- $\kappa$-hop truncated policy obtained by fixing coordinates outside $\mathcal{N}_i^\kappa$
to a default global state $s_0$. -/
noncomputable def truncatedPolicy {V : Type*} (G : SimpleGraph V) {S A : V → Type*} (κ : ℕ)
    (s₀ : JointState S) (ζ : Policy V S A) : Policy V S A :=
  fun i s ↦ ζ i (extendSub (hopNhd G κ i) s₀ s)

lemma truncatedPolicy_def {V : Type*} (G : SimpleGraph V) {S A : V → Type*} (κ : ℕ)
    (s₀ : JointState S) (ζ : Policy V S A) :
    truncatedPolicy G κ s₀ ζ = fun i s ↦ ζ i (extendSub (hopNhd G κ i) s₀ s) :=
  rfl

@[simp, grind =]
lemma truncatedPolicy_apply {V : Type*} (G : SimpleGraph V) {S A : V → Type*} (κ : ℕ)
    (s₀ : JointState S) (ζ : Policy V S A) (i : V) (s : JointState S) :
    truncatedPolicy G κ s₀ ζ i s = ζ i (extendSub (hopNhd G κ i) s₀ s) :=
  rfl

/-- `truncatedPolicy G κ s₀ ζ` is always a $\kappa$-hop localized policy. -/
lemma isKappaHopPolicy_truncatedPolicy {V : Type*} (G : SimpleGraph V) {S A : V → Type*} (κ : ℕ)
    (s₀ : JointState S) (ζ : Policy V S A) :
    IsKappaHopPolicy G κ (truncatedPolicy G κ s₀ ζ) := by
  intro i s s' hagree
  rw [truncatedPolicy_apply, truncatedPolicy_apply, extendSub_congr s₀ hagree]

/-- Truncation preserves $\sigma$-regularity of any joint policy. -/
lemma IsPolicySigmaRegular.truncatedPolicy {V : Type*} {S A : V → Type*} {σ : ℝ}
    {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ) (G : SimpleGraph V) (κ : ℕ)
    (s₀ : JointState S) :
    IsPolicySigmaRegular σ (truncatedPolicy G κ s₀ ζ) := fun i s ↦
  hζ i (extendSub (hopNhd G κ i) s₀ s)

private lemma pmfTvDist_spliceConfig_le {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i : V) (Γ : Finset V) (s₀ s : JointState S) :
    pmfTvDist (ζ i (spliceConfig Γ s₀ s)) (ζ i s) ≤ ∑ j ∈ Γ, policyInterMat ζ i j := by
  induction Γ using Finset.cons_induction with
  | empty => simp
  | cons j Γ hj ih =>
    rw [spliceConfig_cons hj, Finset.sum_cons]
    refine (pmfTvDist_triangle _ (ζ i (spliceConfig Γ s₀ s)) _).trans (add_le_add ?_ ih)
    exact pmfTvDist_le_policyInterMat ζ i j fun k hk ↦ updateCoord_of_ne hk

/-- Total-variation telescoping bound between `truncatedPolicy G κ s₀ ζ` and `ζ` in terms of
tail entries of `policyInterMat ζ` outside `hopNhd G κ i`. -/
lemma pmfTvDist_truncatedPolicy_le_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S A : V → Type*} [∀ i, Fintype (A i)] (κ : ℕ) (s₀ s : JointState S) (ζ : Policy V S A)
    (i : V) [DecidablePred (fun j : V ↦ j ∉ hopNhd G κ i)] :
    pmfTvDist (truncatedPolicy G κ s₀ ζ i s) (ζ i s) ≤
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i), policyInterMat ζ i j := by
  let Γ : Finset V := Finset.univ.filter (fun j : V ↦ j ∉ hopNhd G κ i)
  have hsp : spliceConfig Γ s₀ s = extendSub (hopNhd G κ i) s₀ s := by
    ext k
    by_cases hk : k ∈ hopNhd G κ i
    · have hkΓ : k ∉ Γ := fun h ↦ (Finset.mem_filter.mp h).2 hk
      rw [spliceConfig_of_notMem hkΓ, extendSub_of_mem s₀ s hk]
    · have hkΓ : k ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [spliceConfig_of_mem hkΓ, extendSub_of_notMem s₀ s hk]
  rw [truncatedPolicy_apply, ← hsp]
  exact pmfTvDist_spliceConfig_le ζ i Γ s₀ s

/-- Spatial-decay bound between a $(\nu, \mu)$-decay policy and its $\kappa$-hop truncation:
$\mathrm{TV}(\hat{\zeta}_i(\cdot \mid s), \zeta_i(\cdot \mid s)) \le \nu / (\kappa + 1)^\mu$.
-/
theorem pmfTvDist_truncatedPolicy_le {V : Type*} [Fintype V] {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (A i)] {ν μ : ℝ} {ζ : Policy V S A} (hζ : IsPolicyDecay G ν μ ζ) (κ : ℕ)
    (s₀ s : JointState S) (i : V) :
    pmfTvDist (truncatedPolicy G κ s₀ ζ i s) (ζ i s) ≤ ν / ((κ : ℝ) + 1) ^ μ := by
  classical
  exact (pmfTvDist_truncatedPolicy_le_sum G κ s₀ s ζ i).trans (hζ.sum_notMem_hopNhd_le i κ)

/-- Value-function approximation bound for the $\kappa$-hop truncation of any
$\zeta^* \in \Delta_{1/2, \mu, \sigma}$ with $\sigma = \nu'_{\mathrm{rep}} / (n\tau)$. -/
theorem NetworkMDP.norm_valueFn_truncatedPolicy_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat) {ζstar : Policy V S A}
    (hζstar : DeltaDecayPolicy G (1 / 2) μ
      (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) ζstar)
    (κ : ℕ) (s₀ : JointState S) :
    ‖M.valueFn τ (truncatedPolicy G κ s₀ ζstar) - M.valueFn τ ζstar‖ ≤
      (M.rBar * (4 - M.γ) / ((1 - M.γ) * (4 - 5 * M.γ))) / ((κ : ℝ) + 1) ^ μ := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hQ := M.isQDecay_localQFn_of_mem_deltaDecayPolicy hγ hτ hC hζstar
  have hreg_hat := hζstar.2.truncatedPolicy G κ s₀
  have htv := M.norm_valueFn_sub_le_of_tv hτ.le hreg_hat hζstar.2 hQ
  have hsum_le : ∑ i : V, Finset.univ.sup' Finset.univ_nonempty
      (fun s : JointState S ↦ pmfTvDist (truncatedPolicy G κ s₀ ζstar i s) (ζstar i s)) ≤
      (Fintype.card V : ℝ) * ((1 / 2 : ℝ) / ((κ : ℝ) + 1) ^ μ) := by
    calc ∑ i : V, Finset.univ.sup' Finset.univ_nonempty
          (fun s : JointState S ↦ pmfTvDist (truncatedPolicy G κ s₀ ζstar i s) (ζstar i s))
        ≤ ∑ _i : V, (1 / 2 : ℝ) / ((κ : ℝ) + 1) ^ μ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦
            pmfTvDist_truncatedPolicy_le hζstar.1 κ s₀ s i
      _ = (Fintype.card V : ℝ) * ((1 / 2 : ℝ) / ((κ : ℝ) + 1) ^ μ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1g : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hnu'_nn : 0 ≤ nuPrimeRep M.rBar M.γ := nuPrimeRep_nonneg M.rBar_nonneg hγ
  have hcoeff_nn : 0 ≤ (1 / (1 - M.γ)) *
      (τ * (nuPrimeRep M.rBar M.γ / ((Fintype.card V : ℝ) * τ)) +
        nuPrimeRep M.rBar M.γ / (Fintype.card V : ℝ)) := by positivity
  refine htv.trans ((mul_le_mul_of_nonneg_left hsum_le hcoeff_nn).trans_eq ?_)
  rw [nuPrimeRep_def]
  field_simp [hV, hτ.ne', h1g.ne']
  ring

/-- Objective gap is bounded by the supremum-norm value difference. -/
lemma NetworkMDP.abs_objective_sub_le_norm_valueFn_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (ρ : PMF (JointState S)) (τ : ℝ) (ζ₁ ζ₂ : Policy V S A) :
    |M.objective ρ τ ζ₁ - M.objective ρ τ ζ₂| ≤ ‖M.valueFn τ ζ₁ - M.valueFn τ ζ₂‖ := by
  rw [M.objective_def, M.objective_def, ← Finset.sum_sub_distrib]
  calc |∑ s : JointState S, ((ρ s).toReal * M.valueFn τ ζ₁ s -
          (ρ s).toReal * M.valueFn τ ζ₂ s)|
      ≤ ∑ s : JointState S, |(ρ s).toReal * M.valueFn τ ζ₁ s -
          (ρ s).toReal * M.valueFn τ ζ₂ s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : JointState S, (ρ s).toReal * |M.valueFn τ ζ₁ s - M.valueFn τ ζ₂ s| :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ s : JointState S, (ρ s).toReal * ‖M.valueFn τ ζ₁ - M.valueFn τ ζ₂‖ := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (Real.norm_eq_abs _).symm.le.trans
          (norm_le_pi_norm (M.valueFn τ ζ₁ - M.valueFn τ ζ₂) s)
    _ = ‖M.valueFn τ ζ₁ - M.valueFn τ ζ₂‖ := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- **Theorem `thm:subopt_dist_policy`** (general $\mu > 0$): there exists a $\kappa$-hop
localized policy `ζhat` such that for every initial state distribution `ρ` and every centralized
product policy `ζ`, $J(\zeta) - J(\hat{\zeta}) \le \frac{\bar{r}(4-\gamma)}{(1-\gamma)(4-5\gamma)}
(\kappa + 1)^{-\mu}$. -/
theorem NetworkMDP.thm_subopt_dist_policy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * max 4 ((2 : ℝ) ^ (μ + 1)) * nuPrimeRep M.rBar M.γ *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) (κ : ℕ) :
    ∃ ζhat : Policy V S A, IsKappaHopPolicy G κ ζhat ∧
      ∀ (ρ : PMF (JointState S)) (ζ : Policy V S A),
        M.objective ρ τ ζ - M.objective ρ τ ζhat ≤
          (M.rBar * (4 - M.γ) / ((1 - M.γ) * (4 - 5 * M.γ))) / ((κ : ℝ) + 1) ^ μ := by
  obtain ⟨ζstar, hζstar, _, _, _, hopt⟩ := M.exists_optPolicy_mem_deltaDecayPolicy hγ hτ hC hτ_ge
  let s₀ : JointState S := fun i ↦ Classical.arbitrary (S i)
  refine ⟨truncatedPolicy G κ s₀ ζstar, isKappaHopPolicy_truncatedPolicy G κ s₀ ζstar, fun ρ ζ ↦ ?_⟩
  have h1 : M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := hopt ρ ζ
  have h2 : M.objective ρ τ ζstar - M.objective ρ τ (truncatedPolicy G κ s₀ ζstar) ≤
      ‖M.valueFn τ (truncatedPolicy G κ s₀ ζstar) - M.valueFn τ ζstar‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (M.abs_objective_sub_le_norm_valueFn_sub ρ τ ζstar _)
  linarith [M.norm_valueFn_truncatedPolicy_sub_le hγ hτ hC hζstar κ s₀]

/-- **Theorem `thm:subopt_dist_policy`** specialized to `1 ≤ μ`. -/
theorem NetworkMDP.thm_subopt_dist_policy_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hγ : M.γ < 4 / 5) {μ τ : ℝ} (hμ : 1 ≤ μ) (hτ : 0 < τ)
    (hC : IsDecayMatrix G (1 / 2) μ M.transTVMat)
    (hτ_ge : 3 * ((2 : ℝ) ^ (μ + 1) * nuPrimeRep M.rBar M.γ) *
      (actionMax A : ℝ) ^ 2 * Real.exp 1 ≤ τ) (κ : ℕ) :
    ∃ ζhat : Policy V S A, IsKappaHopPolicy G κ ζhat ∧
      ∀ (ρ : PMF (JointState S)) (ζ : Policy V S A),
        M.objective ρ τ ζ - M.objective ρ τ ζhat ≤
          (M.rBar * (4 - M.γ) / ((1 - M.γ) * (4 - 5 * M.γ))) / ((κ : ℝ) + 1) ^ μ := by
  obtain ⟨ζstar, hζstar, _, _, _, hopt⟩ :=
    M.exists_optPolicy_mem_deltaDecayPolicy_of_one_le hγ hμ hτ hC hτ_ge
  let s₀ : JointState S := fun i ↦ Classical.arbitrary (S i)
  refine ⟨truncatedPolicy G κ s₀ ζstar, isKappaHopPolicy_truncatedPolicy G κ s₀ ζstar, fun ρ ζ ↦ ?_⟩
  have h1 : M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := hopt ρ ζ
  have h2 : M.objective ρ τ ζstar - M.objective ρ τ (truncatedPolicy G κ s₀ ζstar) ≤
      ‖M.valueFn τ (truncatedPolicy G κ s₀ ζstar) - M.valueFn τ ζstar‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (M.abs_objective_sub_le_norm_valueFn_sub ρ τ ζstar _)
  linarith [M.norm_valueFn_truncatedPolicy_sub_le hγ hτ hC hζstar κ s₀]

/-- Explicit `Real.logb 2` formulation of `thm:subopt_dist_policy` using `muProtoUniform`
(factor `12`, valid for all `μ > 0`). -/
theorem NetworkMDP.thm_subopt_dist_policy_logb {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hτ_lt : 12 * nuPrimeRep M.rBar M.γ * (actionMax A : ℝ) ^ 2 * Real.exp 1 < τ) (κ : ℕ) :
    ∃ ζhat : Policy V S A, IsKappaHopPolicy G κ ζhat ∧
      ∀ (ρ : PMF (JointState S)) (ζ : Policy V S A),
        M.objective ρ τ ζ - M.objective ρ τ ζhat ≤
          (M.rBar * (4 - M.γ) / ((1 - M.γ) * (4 - 5 * M.γ))) /
            ((κ : ℝ) + 1) ^ muProtoUniform M.rBar M.γ (actionMax A) τ cBound := by
  obtain ⟨_, hτ, hC, hτ_ge⟩ := logb_bounds_muProtoUniform M hrBar hγ hc0 hc1 hCrow hCcol hτ_lt
  exact M.thm_subopt_dist_policy hγ hτ hC hτ_ge κ

/-- Explicit `Real.logb 2` formulation of `thm:subopt_dist_policy` using `muProto` (factor `6`)
when `1 ≤ muProto`. -/
theorem NetworkMDP.thm_subopt_dist_policy_logb_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (A i)]
    (M : NetworkMDP V G S A) (hrBar : 0 < M.rBar) (hγ : M.γ < 4 / 5) {cBound τ : ℝ}
    (hτ : 0 < τ) (hc0 : 0 < cBound)
    (hCrow : ∀ i : V, ∑ j : V, M.transTVMat i j ≤ cBound)
    (hCcol : ∀ j : V, ∑ i : V, M.transTVMat i j ≤ cBound)
    (hμ : 1 ≤ muProto M.rBar M.γ (actionMax A) τ cBound) (κ : ℕ) :
    ∃ ζhat : Policy V S A, IsKappaHopPolicy G κ ζhat ∧
      ∀ (ρ : PMF (JointState S)) (ζ : Policy V S A),
        M.objective ρ τ ζ - M.objective ρ τ ζhat ≤
          (M.rBar * (4 - M.γ) / ((1 - M.γ) * (4 - 5 * M.γ))) /
            ((κ : ℝ) + 1) ^ muProto M.rBar M.γ (actionMax A) τ cBound := by
  obtain ⟨_, hC, hτ_ge⟩ := logb_bounds_muProto M hrBar hγ hτ hc0 hCrow hCcol hμ
  exact M.thm_subopt_dist_policy_of_one_le hγ hμ hτ hC hτ_ge κ

end TruncatedPolicySuboptimality

end Papers.arxiv_2211_17116
