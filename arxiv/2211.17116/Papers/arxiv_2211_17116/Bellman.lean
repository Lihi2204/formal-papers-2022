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

public import Papers.arxiv_2211_17116.Model
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropy-Regularized Bellman Optimal Operator and Optimal Policy Existence

This module formalizes the entropy-regularized Bellman optimal operator $\mathcal{T}$ on product
policies, proves its $\gamma$-contraction in $\ell_\infty$, establishes attainment of the pointwise
product-policy maximum via compactness of the product of standard simplices, and shows existence
and global optimality of a fixed-point product policy $\zeta^*$.

## Main declarations

* `Papers.arxiv_2211_17116.NetworkMDP.policyStepEval`,
  `Papers.arxiv_2211_17116.NetworkMDP.softBellman`: single-state policy Bellman evaluation and
  entropy-regularized Bellman optimal operator $\mathcal{T}$.
* `Papers.arxiv_2211_17116.NetworkMDP.norm_softBellman_sub_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.contractingWith_softBellman`: $\gamma$-contraction of
  $\mathcal{T}$ in the $\ell_\infty$ norm.
* `Papers.arxiv_2211_17116.NetworkMDP.optValue`,
  `Papers.arxiv_2211_17116.NetworkMDP.valueFn_le_of_eq_softBellman`,
  `Papers.arxiv_2211_17116.NetworkMDP.objective_le_of_eq_softBellman`,
  `Papers.arxiv_2211_17116.NetworkMDP.exists_optPolicy`: unique fixed point $V^*$, verification
  and global optimality of Bellman fixed-point policies, and existence of an optimal product
  policy $\zeta^*$.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.2 (`\eqref{eq:bellman_operator}`) and Proposition
   (proved in Section 6.1
  ).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset ProbabilityTheory InformationTheory

namespace Papers.arxiv_2211_17116

namespace NetworkMDP

section SoftBellmanDefs
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (M : NetworkMDP V G S A)

/-- Single-state policy Bellman evaluation for a product action distribution `π : ∀ i, PMF (A i)`
and continuation value `v : JointState S → ℝ`. -/
noncomputable def policyStepEval (τ : ℝ) (v : JointState S → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) : ℝ :=
  ∑ a : JointAction A, (prodPMF π a).toReal *
    (M.globalReward s a + M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * v s') +
    τ * ∑ i : V, pmfShannonEntropyReal (π i)

/-- Definitional unfolding of `NetworkMDP.policyStepEval`. -/
lemma policyStepEval_def (τ : ℝ) (v : JointState S → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) :
    M.policyStepEval τ v s π =
      ∑ a : JointAction A, (prodPMF π a).toReal *
        (M.globalReward s a + M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * v s') +
        τ * ∑ i : V, pmfShannonEntropyReal (π i) :=
  rfl

/-- Evaluating `policyStepEval` at `fun i ↦ ζ i s` gives the Bellman RHS for policy `ζ`. -/
lemma policyStepEval_policy (τ : ℝ) (v : JointState S → ℝ) (ζ : Policy V S A) (s : JointState S) :
    M.policyStepEval τ v s (fun i ↦ ζ i s) =
      M.globalRegReward τ ζ s +
        M.γ * ∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * v s' := by
  rw [policyStepEval_def, globalRegReward_def, jointPolicyDist_def, pmfShannonEntropyReal_prodPMF]
  have hbind : (∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * v s') =
      ∑ a : JointAction A, (prodPMF (fun i ↦ ζ i s) a).toReal *
        ∑ s' : JointState S, (M.globalTrans s a s').toReal * v s' := by
    rw [inducedTrans_def, jointPolicyDist_def]
    simp_rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((prodPMF (fun i ↦ ζ i s)).apply_ne_top _)
        ((M.globalTrans s a).apply_ne_top _),
      ENNReal.toReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by ring
  rw [hbind]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ M.γ, ← Finset.mul_sum]
  ring

private noncomputable def simplexToPMF (x : ∀ i : V, Convexity.StdSimplex ℝ (A i)) :
    ∀ i : V, PMF (A i) :=
  fun i ↦ (isProbDist_weights (x i)).toPMF

private lemma continuous_simplexEval (τ : ℝ) (v : JointState S → ℝ) (s : JointState S) :
    Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      M.policyStepEval τ v s (simplexToPMF x)) := by
  have hcoord : ∀ i : V, ∀ a_i : A i,
      Continuous (fun x : ∀ j : V, Convexity.StdSimplex ℝ (A j) ↦ ((x i).weights a_i : ℝ)) := by
    intro i a_i
    exact ((continuous_apply a_i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).continuous).comp
      (continuous_apply i)
  have hterm1 : Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      ∑ a : JointAction A, (∏ i : V, ((x i).weights (a i) : ℝ)) *
        (M.globalReward s a +
          M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * v s')) :=
    continuous_finsetSum _ fun a _ ↦
      (continuous_finsetProd _ fun i _ ↦ hcoord i (a i)).mul continuous_const
  have hterm2 : Continuous (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
      τ * ∑ i : V, ∑ a_i : A i, Real.negMulLog ((x i).weights a_i)) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun a_i _ ↦ Real.continuous_negMulLog.comp (hcoord i a_i))
  refine (hterm1.add hterm2).congr fun x ↦ ?_
  simp only [Pi.add_apply, policyStepEval_def, simplexToPMF, toReal_prodPMF_apply,
    IsProbDist.toReal_toPMF_apply, pmfShannonEntropyReal_def]

private lemma range_policyStepEval_eq_simplex (τ : ℝ) (v : JointState S → ℝ) (s : JointState S) :
    Set.range (M.policyStepEval τ v s) =
      Set.range (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
        M.policyStepEval τ v s (simplexToPMF x)) := by
  ext y
  constructor
  · rintro ⟨π, rfl⟩
    have hx : ∀ i : V, ∃ x_i : Convexity.StdSimplex ℝ (A i),
        ⇑x_i.weights = (π i).toProbDist := fun i ↦
      isProbDist_iff_mem_stdSimplex.mp (π i).isProbDist_toProbDist
    choose x hx using hx
    refine ⟨x, congrArg (M.policyStepEval τ v s) (funext fun i ↦ PMF.ext fun a_i ↦ ?_)⟩
    change (isProbDist_weights (x i)).toPMF a_i = π i a_i
    rw [IsProbDist.toPMF_apply, hx i, PMF.toProbDist_apply,
      ENNReal.ofReal_toReal ((π i).apply_ne_top a_i)]
  · rintro ⟨x, rfl⟩
    exact ⟨simplexToPMF x, rfl⟩

/-- Compactness and attainment of the product-policy maximization in `softBellman`. -/
lemma exists_max_policyStepEval [∀ i, Nonempty (A i)] (τ : ℝ) (v : JointState S → ℝ)
    (s : JointState S) :
    ∃ π₀ : ∀ i : V, PMF (A i), ∀ π : ∀ i : V, PMF (A i),
      M.policyStepEval τ v s π ≤ M.policyStepEval τ v s π₀ := by
  have : ∀ i : V, Nonempty (Convexity.StdSimplex ℝ (A i)) := fun i ↦
    let ⟨x, _⟩ :=
      isProbDist_iff_mem_stdSimplex.mp (PMF.pure (Classical.arbitrary (A i))).isProbDist_toProbDist
    ⟨x⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (M.continuous_simplexEval τ v s).continuousOn
  refine ⟨simplexToPMF x₀, fun π ↦ ?_⟩
  have hmem : M.policyStepEval τ v s π ∈
      Set.range (fun x : ∀ i : V, Convexity.StdSimplex ℝ (A i) ↦
        M.policyStepEval τ v s (simplexToPMF x)) := by
    rw [← M.range_policyStepEval_eq_simplex τ v s]
    exact ⟨π, rfl⟩
  obtain ⟨x, hx⟩ := hmem
  rw [← hx]
  exact hx₀ (Set.mem_univ x)

/-- Entropy-regularized Bellman optimal operator $\mathcal{T}$ maximizing over product policies
$\Delta_{\mathrm{policy}}$ at each state $s \in \mathcal{S}$:
$[\mathcal{T} V](s) = \max_{\zeta \in \Delta_{\mathrm{policy}}}
\mathbb{E}_{a \sim \zeta(\cdot \mid s)} [r(s, a) - \tau \log \zeta(a \mid s) +
\gamma \mathbb{E}_{s' \sim P(\cdot \mid s, a)} V(s')]$.
-/
noncomputable def softBellman (τ : ℝ) (v : JointState S → ℝ) (s : JointState S) : ℝ :=
  sSup (Set.range (M.policyStepEval τ v s))

/-- Definitional unfolding of `NetworkMDP.softBellman`. -/
lemma softBellman_def (τ : ℝ) (v : JointState S → ℝ) :
    M.softBellman τ v = fun s ↦ sSup (Set.range (M.policyStepEval τ v s)) :=
  rfl

end SoftBellmanDefs

section SoftBellmanOperator
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  (M : NetworkMDP V G S A)

/-- Every product action distribution achieves at most `M.softBellman τ v s`. -/
lemma policyStepEval_le_softBellman (τ : ℝ) (v : JointState S → ℝ) (s : JointState S)
    (π : ∀ i : V, PMF (A i)) :
    M.policyStepEval τ v s π ≤ M.softBellman τ v s := by
  obtain ⟨π₀, hπ₀⟩ := M.exists_max_policyStepEval τ v s
  refine le_csSup ⟨M.policyStepEval τ v s π₀, ?_⟩ ⟨π, rfl⟩
  rintro _ ⟨π', rfl⟩
  exact hπ₀ π'

/-- Attainment of `M.softBellman τ v s` by some product action distribution at state `s`. -/
lemma exists_policyStepEval_eq_softBellman (τ : ℝ) (v : JointState S → ℝ) (s : JointState S) :
    ∃ π₀ : ∀ i : V, PMF (A i), M.policyStepEval τ v s π₀ = M.softBellman τ v s := by
  obtain ⟨π₀, hπ₀⟩ := M.exists_max_policyStepEval τ v s
  refine ⟨π₀, le_antisymm (M.policyStepEval_le_softBellman τ v s π₀) ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  exact hπ₀ π

/-- Pointwise dominance of every policy's Bellman update by `M.softBellman`. -/
lemma policy_bellman_le_softBellman (τ : ℝ) (v : JointState S → ℝ) (ζ : Policy V S A)
    (s : JointState S) :
    M.globalRegReward τ ζ s +
      M.γ * ∑ s' : JointState S, (M.inducedTrans ζ s s').toReal * v s' ≤
      M.softBellman τ v s := by
  rw [← M.policyStepEval_policy]
  exact M.policyStepEval_le_softBellman τ v s (fun i ↦ ζ i s)

/-- Monotonicity of `M.softBellman τ`. -/
lemma softBellman_mono (τ : ℝ) : Monotone (M.softBellman τ) := by
  intro v w hvw s
  obtain ⟨π₀, hπ₀⟩ := M.exists_policyStepEval_eq_softBellman τ v s
  rw [← hπ₀]
  refine le_trans ?_ (M.policyStepEval_le_softBellman τ w s π₀)
  simp only [policyStepEval_def]
  gcongr with a _ s' _
  · exact M.γ_nonneg
  · exact hvw s'

/-- $\ell_\infty$-contraction of `M.softBellman τ` with contraction factor `M.γ`. -/
theorem norm_softBellman_sub_le (τ : ℝ) (v w : JointState S → ℝ) :
    ‖M.softBellman τ v - M.softBellman τ w‖ ≤ M.γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hpair : ∀ (u₁ u₂ : JointState S → ℝ),
      M.softBellman τ u₁ s - M.softBellman τ u₂ s ≤ M.γ * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    obtain ⟨π₁, hπ₁⟩ := M.exists_policyStepEval_eq_softBellman τ u₁ s
    have hπ₂ := M.policyStepEval_le_softBellman τ u₂ s π₁
    rw [← hπ₁]
    have hdiff : M.policyStepEval τ u₁ s π₁ - M.policyStepEval τ u₂ s π₁ ≤ M.γ * ‖u₁ - u₂‖ := by
      simp only [policyStepEval_def]
      have hrewrite :
          (∑ a : JointAction A, (prodPMF π₁ a).toReal *
              (M.globalReward s a +
                M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * u₁ s') +
            τ * ∑ i : V, pmfShannonEntropyReal (π₁ i)) -
          (∑ a : JointAction A, (prodPMF π₁ a).toReal *
              (M.globalReward s a +
                M.γ * ∑ s' : JointState S, (M.globalTrans s a s').toReal * u₂ s') +
            τ * ∑ i : V, pmfShannonEntropyReal (π₁ i)) =
          M.γ * ∑ a : JointAction A, (prodPMF π₁ a).toReal *
            ∑ s' : JointState S, (M.globalTrans s a s').toReal * (u₁ s' - u₂ s') := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        ring
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
      calc ∑ a : JointAction A, (prodPMF π₁ a).toReal *
            ∑ s' : JointState S, (M.globalTrans s a s').toReal * (u₁ s' - u₂ s')
          ≤ ∑ a : JointAction A, (prodPMF π₁ a).toReal * ‖u₁ - u₂‖ := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc ∑ s' : JointState S, (M.globalTrans s a s').toReal * (u₁ s' - u₂ s')
                ≤ ∑ s' : JointState S, (M.globalTrans s a s').toReal * ‖u₁ - u₂‖ := by
                  refine Finset.sum_le_sum fun s' _ ↦
                    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  simpa [Real.norm_eq_abs] using
                    (le_abs_self (u₁ s' - u₂ s')).trans (norm_le_pi_norm (u₁ - u₂) s')
              _ = ‖u₁ - u₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ = ‖u₁ - u₂‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    linarith
  have hwv : M.softBellman τ w s - M.softBellman τ v s ≤ M.γ * ‖v - w‖ := by
    simpa only [norm_sub_rev] using hpair w v
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, hpair v w⟩

/-- `ContractingWith` witness for `M.softBellman τ` with Lipschitz constant `M.γ`. -/
theorem contractingWith_softBellman (τ : ℝ) :
    ContractingWith (⟨M.γ, M.γ_nonneg⟩ : ℝ≥0) (M.softBellman τ) := by
  refine ⟨Subtype.mk_lt_mk.mpr M.γ_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (M.softBellman τ v) (M.softBellman τ w) ≤ M.γ * dist v w
  simpa only [dist_eq_norm] using M.norm_softBellman_sub_le τ v w

/-- Unique fixed point $V^*$ of the entropy-regularized Bellman operator `M.softBellman τ`. -/
noncomputable def optValue (τ : ℝ) : JointState S → ℝ :=
  (M.contractingWith_softBellman τ).fixedPoint (M.softBellman τ)

/-- Definitional unfolding of `NetworkMDP.optValue`. -/
lemma optValue_def (τ : ℝ) :
    M.optValue τ = (M.contractingWith_softBellman τ).fixedPoint (M.softBellman τ) :=
  rfl

/-- Fixed-point equation $\mathcal{T} V^* = V^*$. -/
@[simp, grind =]
lemma softBellman_optValue (τ : ℝ) : M.softBellman τ (M.optValue τ) = M.optValue τ :=
  (M.contractingWith_softBellman τ).fixedPoint_isFixedPt

/-- Uniqueness of `M.optValue τ` among fixed points of `M.softBellman τ`. -/
theorem optValue_unique (τ : ℝ) {v : JointState S → ℝ} (hv : M.softBellman τ v = v) :
    v = M.optValue τ :=
  (M.contractingWith_softBellman τ).fixedPoint_unique hv

/-- Every policy $\zeta$ satisfies $V^\zeta \le V^{\zeta^*}$ pointwise when $\zeta^*$ satisfies
$V^{\zeta^*} = \mathcal{T}(V^{\zeta^*})$. -/
theorem valueFn_le_of_eq_softBellman (τ : ℝ) {ζstar : Policy V S A}
    (hstar : M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar)) (ζ : Policy V S A) :
    M.valueFn τ ζ ≤ M.valueFn τ ζstar := by
  exact policyValue_le_of_policyBellmanOp_le (unitStepP (M.inducedTrans ζ))
    (unitStepR (M.globalRegReward τ ζ)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ())
    (fun s' ↦ by
      have h1 := M.policy_bellman_le_softBellman τ (M.valueFn τ ζstar) ζ s'
      simpa only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def,
        ← hstar] using h1)

/-- Global optimality of any fixed-point policy $\zeta^*$ satisfying
$V^{\zeta^*} = \mathcal{T}(V^{\zeta^*})$: $J(\zeta) \le J(\zeta^*)$ for all $\zeta$. -/
theorem objective_le_of_eq_softBellman (ρ : PMF (JointState S)) (τ : ℝ) {ζstar : Policy V S A}
    (hstar : M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar)) (ζ : Policy V S A) :
    M.objective ρ τ ζ ≤ M.objective ρ τ ζstar :=
  M.objective_le_of_valueFn_le ρ τ (M.valueFn_le_of_eq_softBellman τ hstar ζ)

/-- Existence of an optimal product policy $\zeta^*$ attaining $V^{\zeta^*} = V^*$ and
maximizing $J(\zeta)$ over all product policies. -/
theorem exists_optPolicy (τ : ℝ) :
    ∃ ζstar : Policy V S A,
      M.valueFn τ ζstar = M.optValue τ ∧
      M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) ∧
      ∀ ρ : PMF (JointState S), ∀ ζ : Policy V S A, M.objective ρ τ ζ ≤ M.objective ρ τ ζstar := by
  choose πstar hπstar using fun s : JointState S ↦
    M.exists_policyStepEval_eq_softBellman τ (M.optValue τ) s
  let ζstar : Policy V S A := fun i s ↦ πstar s i
  have hval : M.valueFn τ ζstar = M.optValue τ := by
    rw [valueFn_def]
    symm
    refine policyValue_unique (unitStepP (M.inducedTrans ζstar))
      (unitStepR (M.globalRegReward τ ζstar)) M.γ_nonneg M.γ_lt_one (fun _ ↦ ()) ?_
    ext s
    simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
    rw [← M.policyStepEval_policy τ (M.optValue τ) ζstar s]
    change M.policyStepEval τ (M.optValue τ) s (πstar s) = M.optValue τ s
    rw [hπstar s, congr_fun (M.softBellman_optValue τ) s]
  have hfix : M.valueFn τ ζstar = M.softBellman τ (M.valueFn τ ζstar) := by
    rw [hval, M.softBellman_optValue]
  exact ⟨ζstar, hval, hfix, fun ρ ζ ↦ M.objective_le_of_eq_softBellman ρ τ hfix ζ⟩

end SoftBellmanOperator

end NetworkMDP

end Papers.arxiv_2211_17116
