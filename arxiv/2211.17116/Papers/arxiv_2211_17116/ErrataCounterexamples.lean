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

public import Papers.arxiv_2211_17116.PolicyImprovementError
public import Papers.arxiv_2211_17116.LocalizedTD
public import Papers.arxiv_2211_17116.Convergence

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies in `arXiv:2211.17116v1`

This module constructs genuine `NetworkMDP`, `SimpleGraph`, and `PMF` counterexamples satisfying
all standing and local assumptions of `0-main.tex`
(`arXiv:2211.17116v1`) for each mathematical discrepancy documented in
`README.md#formalization-notes`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.counterexample_lem_policy_q_omitted_rBar`: refutes both the matrix
  inequality and the scalar $(\nu', \mu)$-decay bound of  (`0-main.tex`
  lines 1030–1037) due to the omitted $\bar{r} I$ term in $Z^{\mathbf{V}^\zeta}$.
* `Papers.arxiv_2211_17116.counterexample_lem_policy_q_star_col_sum`: refutes the row-sum-only
  sufficiency claim in  (`0-main.tex` lines 1035 and 1191) on a 4-agent
  star graph.
* `Papers.arxiv_2211_17116.counterexample_tau_threshold_mu_eq_zero`: shows that equality in the
  non-strict $\tau \ge \dots$ hypothesis ( lines 498/504,
   lines 624/625,  lines 741/743)
  yields $\mu = 0$, violating $\mu > 0$ in .
* `Papers.arxiv_2211_17116.counterexample_lem_q_second_inter_rpow_ineq`: refutes the concave
  power inequality step in the proof of  (`0-main.tex`
  lines 1584 and 1592) for $0 < \mu < 1$.
* `Papers.arxiv_2211_17116.counterexample_lem_H_tilde_entrywise` and
  `Papers.arxiv_2211_17116.counterexample_lem_H_tilde_missing_factor_four`: refute the
  entrywise cancellation step (`0-main.tex` line 1888) and the unscaled $f(\kappa)(\kappa+1)^\mu
  \varepsilon$ bound (`0-main.tex` line 1834) in .
* For the localized TD(0) and sample-complexity counterexamples, see the sibling modules
  `Papers.arxiv_2211_17116.UneditedLocalizedTD`, `ErrataTDRewardIndex` (4a:
  `counterexample_alg_beta_hop_td_reward_index`), `ErrataTDLocality` (4b:
  `counterexample_thm_beta_hop_policy_eval_nonlocal`), and `ErrataSampleComplexity` (4c:
  `counterexample_eq_T_eval_missing_n`, and 5: `counterexample_cor_sample_complexity_lower_bound`).
-/

public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

section SharedHelpers

private noncomputable def bernPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (show IsProbDist (fun b : Bool ↦ if b then p else 1 - p) from
    ⟨fun b ↦ by cases b <;> simp <;> linarith, by simp⟩).toPMF

@[simp]
private lemma bernPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernPMF p hp0 hp1 b).toReal = if b then p else 1 - p :=
  IsProbDist.toReal_toPMF_apply _ b

private lemma pmfTvDist_bernPMF {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmfTvDist (bernPMF p hp0 hp1) (bernPMF q hq0 hq1) = |p - q| := by
  rw [pmfTvDist_def, tvDistVec_def]
  simp only [Fintype.sum_bool, bernPMF_toReal, ↓reduceIte, Bool.false_eq_true]
  have hsub : |(1 - p) - (1 - q)| = |p - q| := by
    rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
  linarith

private lemma pmfShannonEntropyReal_uniform_bool :
    pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
  have h := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
  simpa using h

private lemma toReal_uniformFintype_bool (b : Bool) :
    (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool]
  norm_num

private def fin2FunEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma connected_top_fin2 : (⊤ : SimpleGraph (Fin 2)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp)

private lemma policyInterMat_uniform_eq_zero {V : Type*} {S A : V → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    policyInterMat (uniformPolicy V S A) = 0 := by
  ext i j
  refine le_antisymm ?_ (policyInterMat_nonneg _ i j)
  exact policyInterMat_le_of_forall _ i j le_rfl fun _ _ _ ↦ by simp

end SharedHelpers

section Counterexample1a

private noncomputable def mdp1a :
    NetworkMDP (Fin 2) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) where
  trans i s _ :=
    if s i then bernPMF (29 / 40) (by norm_num) (by norm_num)
    else bernPMF (11 / 40) (by norm_num) (by norm_num)
  trans_local i s s' _ h := by
    rw [h i (self_mem_closedNhd _ i)]
  reward _ b _ := if b then 1 else 0
  rBar := 1
  reward_nonneg _ b _ := by cases b <;> norm_num
  reward_le _ b _ := by cases b <;> norm_num
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private lemma mdp1a_transTVMat (i j : Fin 2) :
    mdp1a.transTVMat i j = if j = i then 9 / 20 else 0 := by
  have hmem : j ∈ closedNhd (⊤ : SimpleGraph (Fin 2)) i := by
    rw [mem_closedNhd]
    fin_cases i <;> fin_cases j <;> simp
  rw [NetworkMDP.transTVMat_def, ite_eq_right (not_not.mpr hmem)]
  by_cases h2 : j = i
  · rw [ite_eq_left h2]
    subst h2
    simp only [↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ (by norm_num)
      rintro _ ⟨s, s', _, _, _, rfl⟩
      dsimp only [mdp1a]
      cases s j <;> cases s' j <;> simp [pmfTvDist_bernPMF] <;> norm_num
    · have hle := mdp1a.pmfTvDist_trans_le_transTVMat_local j j
        (s := fun _ ↦ true) (s' := fun k ↦ if k = j then false else true)
        (a := true) (a' := true) (fun k hk ↦ by simp [hk]) (fun _ ↦ rfl)
      rw [NetworkMDP.transTVMat_def, ite_eq_right (not_not.mpr (self_mem_closedNhd _ j)),
        ite_eq_left rfl] at hle
      have hval : pmfTvDist (mdp1a.trans j (fun _ ↦ true) true)
          (mdp1a.trans j (fun k ↦ if k = j then false else true) true) = 9 / 20 := by
        dsimp only [mdp1a]
        simp [pmfTvDist_bernPMF]
        norm_num
      exact hval ▸ hle
  · rw [ite_eq_right h2, ite_eq_right h2]
    refine le_antisymm (Real.sSup_le ?_ le_rfl)
      (Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_nonneg _ _)
    rintro _ ⟨s, s', a, heq, rfl⟩
    have hsi : s i = s' i := heq i (Ne.symm h2)
    dsimp only [mdp1a]
    rw [hsi, pmfTvDist_self]

private lemma two_rpow_tenth_mul_le :
    (2 : ℝ) ^ (1 / 10 : ℝ) * (9 / 20) ≤ 1 / 2 := by
  have hpos : 0 ≤ (2 : ℝ) ^ (1 / 10 : ℝ) := by positivity
  have hpow : ((2 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) ≤ (10 / 9 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hlt : ¬ (10 / 9 : ℝ) < (2 : ℝ) ^ (1 / 10 : ℝ) := by
    intro hgt
    have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 10 ≠ 0)
    linarith
  linarith [not_lt.mp hlt]

private lemma mdp1a_localValueFn_zero :
    mdp1a.localValueFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) =
      fun s ↦ (if s 0 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2 := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  let v : JointState (fun _ : Fin 2 ↦ Bool) → ℝ :=
    fun s ↦ (if s 0 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp1a.inducedTrans ζ))
    (unitStepR (mdp1a.localRegReward 0 1 ζ)) mdp1a.γ_nonneg mdp1a.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp1a.localRegReward 0 1 ζ s =
      (if s 0 then (1 : ℝ) else 0) + 2 * Real.log 2 := by
    rw [NetworkMDP.localRegReward_def]
    dsimp only [ζ]
    simp only [Fintype.sum_bool, uniformPolicy_apply, toReal_uniformFintype_bool,
      pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    dsimp only [mdp1a]
    cases s 0 <;> simp
    ring
  have hind : ∀ s' : JointState (fun _ : Fin 2 ↦ Bool),
      (mdp1a.inducedTrans ζ s s').toReal =
        (mdp1a.trans 0 s true (s' 0)).toReal * (mdp1a.trans 1 s true (s' 1)).toReal := by
    intro s'
    rw [mdp1a.inducedTrans_eq_prodPMF, toReal_prodPMF_apply, Fin.prod_univ_two]
    have hloc : ∀ i : Fin 2, (mdp1a.inducedLocalTrans ζ i s (s' i)).toReal =
        (mdp1a.trans i s true (s' i)).toReal := fun i ↦ by
      rw [mdp1a.inducedLocalTrans_apply]
      dsimp only [ζ]
      simp only [Fintype.sum_bool, uniformPolicy_apply, toReal_uniformFintype_bool]
      dsimp only [mdp1a]
      ring
    rw [hloc 0, hloc 1]
  have hexp : (∑ s' : JointState (fun _ : Fin 2 ↦ Bool),
        (mdp1a.inducedTrans ζ s s').toReal * v s') =
      (if s 0 then (40 / 31 : ℝ) else 22 / 31) + 4 * Real.log 2 := by
    simp_rw [hind]
    have hsum1 : ∑ b1 : Bool, (mdp1a.trans 1 s true b1).toReal = 1 :=
      PMF.sum_toReal_eq_one _
    have hsplit : (∑ s' : Fin 2 → Bool,
          (mdp1a.trans 0 s true (s' 0)).toReal * (mdp1a.trans 1 s true (s' 1)).toReal * v s') =
        ∑ b0 : Bool, (mdp1a.trans 0 s true b0).toReal *
          ((if b0 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2) *
            ∑ b1 : Bool, (mdp1a.trans 1 s true b1).toReal := by
      have heq : (∑ s' : Fin 2 → Bool,
            (mdp1a.trans 0 s true (s' 0)).toReal * (mdp1a.trans 1 s true (s' 1)).toReal * v s') =
          ∑ p : Bool × Bool,
            (mdp1a.trans 0 s true p.1).toReal * (mdp1a.trans 1 s true p.2).toReal *
              ((if p.1 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2) :=
        Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun s' ↦ by
          dsimp only [fin2FunEquiv, v]
          rfl
      rw [heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b0 _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b1 _ ↦ by ring
    rw [hsplit, hsum1]
    simp only [mul_one, Fintype.sum_bool]
    dsimp only [mdp1a]
    cases s 0 <;> simp [bernPMF_toReal] <;> ring
  rw [hreg, hexp]
  dsimp only [mdp1a, v]
  cases s 0 <;> simp <;> ring

private lemma mdp1a_localQFn_zero (s : Fin 2 → Bool) (a : Fin 2 → Bool) :
    mdp1a.localQFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a =
      (if s 0 then (51 / 31 : ℝ) else 11 / 31) + 2 * Real.log 2 := by
  rw [NetworkMDP.localQFn_def, mdp1a_localValueFn_zero]
  have hsum1 : ∑ b1 : Bool, (mdp1a.trans 1 s (a 1) b1).toReal = 1 :=
    PMF.sum_toReal_eq_one _
  have hexp : (∑ s' : Fin 2 → Bool, (mdp1a.globalTrans s a s').toReal *
        ((if s' 0 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2)) =
      (if s 0 then (40 / 31 : ℝ) else 22 / 31) + 4 * Real.log 2 := by
    simp_rw [mdp1a.toReal_globalTrans_apply, Fin.prod_univ_two]
    have heq : (∑ s' : Fin 2 → Bool,
          ((mdp1a.trans 0 s (a 0) (s' 0)).toReal * (mdp1a.trans 1 s (a 1) (s' 1)).toReal) *
            ((if s' 0 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2)) =
        ∑ p : Bool × Bool,
          ((mdp1a.trans 0 s (a 0) p.1).toReal * (mdp1a.trans 1 s (a 1) p.2).toReal) *
            ((if p.1 then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2) :=
      Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun s' ↦ by
        dsimp only [fin2FunEquiv]
        rfl
    rw [heq, Fintype.sum_prod_type]
    have h1 : (∑ x : Bool, ∑ y : Bool,
          ((mdp1a.trans 0 s (a 0) x).toReal * (mdp1a.trans 1 s (a 1) y).toReal) *
            ((if x then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2)) =
        ∑ x : Bool, (mdp1a.trans 0 s (a 0) x).toReal *
          ((if x then (51 / 31 : ℝ) else 11 / 31) + 4 * Real.log 2) *
          ∑ y : Bool, (mdp1a.trans 1 s (a 1) y).toReal := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [h1, hsum1]
    simp only [mul_one, Fintype.sum_bool]
    dsimp only [mdp1a]
    cases s 0 <;> simp [bernPMF_toReal] <;> ring
  rw [hexp]
  dsimp only [mdp1a]
  cases s 0 <;> simp <;> ring

/-- **Counterexample 1a** (, `0-main.tex` lines 1030–1037):
On a connected 2-agent `NetworkMDP` (`V = Fin 2`, `G = ⊤`) with $\bar{r} = 1$, $\gamma = 1/2 <
4/5$, $\tau = 1 > 0$, $\mu = 1/10 > 0$, $\sigma = 0$, and the uniform policy $\zeta \in
\Delta_{1/2, 1/10, 0}$ (which satisfies $Z^\zeta = 0$ and $\sum_j 2^\mu C_{ij} \le 1/2$), both
conclusions of  fail because $\bar{r} I$ was omitted in
$Z^{\mathbf{V}^\zeta}$:
1. The claimed matrix upper bound at $(0, 0)$ equals $1$, whereas $Z^{\mathbf{Q}^\zeta}_{0, 0}
   \ge 40 / 31 > 1$.
2. The claimed scalar decay bound $\nu' = \bar{r} + \frac{\gamma(\bar{r} + n\tau\sigma)}
   {4(1 - \gamma)} = 5 / 4$ fails `IsQDecay` since $40 / 31 > 5 / 4$. -/
theorem counterexample_lem_policy_q_omitted_rBar :
    ∃ (G : SimpleGraph (Fin 2)) (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
      (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)),
      G.Connected ∧ M.rBar = 1 ∧ M.γ < 4 / 5 ∧
      DeltaDecayPolicy G (1 / 2) (1 / 10) 0 ζ ∧
      (∀ i : Fin 2, ∑ j : Fin 2, (2 : ℝ) ^ (1 / 10 : ℝ) * M.transTVMat i j ≤ 1 / 2) ∧
      IsDecayMatrix G (1 / 2) (1 / 10) M.transTVMat ∧
      M.rBar + M.γ * (M.rBar + (Fintype.card (Fin 2) : ℝ) * 1 * 0) *
          (∑' t : ℕ, M.γ ^ t *
            (policyInterMat ζ * (M.transTVMat + policyInterMat ζ) ^ t * M.transTVMat) 0 0) <
        qInterMat (fun i s a ↦ M.localQFn i 1 ζ s a) 0 0 ∧
      ¬ IsQDecay G
        (M.rBar + M.γ * (M.rBar + (Fintype.card (Fin 2) : ℝ) * 1 * 0) / (4 * (1 - M.γ)))
        (1 / 10) (fun i s a ↦ M.localQFn i 1 ζ s a) := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, (2 : ℝ) ^ (1 / 10 : ℝ) * mdp1a.transTVMat i j ≤ 1 / 2 := by
    intro i
    simp_rw [mdp1a_transTVMat]
    rw [Fin.sum_univ_two]
    fin_cases i
    · have : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, this, mul_zero, add_zero]
      exact two_rpow_tenth_mul_le
    · have : (0 : Fin 2) ≠ 1 := by decide
      simp only [Fin.mk_one, ↓reduceIte, this, mul_zero, zero_add]
      exact two_rpow_tenth_mul_le
  have hcol : ∀ j : Fin 2, ∑ i : Fin 2, (2 : ℝ) ^ (1 / 10 : ℝ) * mdp1a.transTVMat i j ≤ 1 / 2 := by
    intro j
    simp_rw [mdp1a_transTVMat]
    rw [Fin.sum_univ_two]
    fin_cases j
    · have : (0 : Fin 2) ≠ 1 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, this, mul_zero, add_zero]
      exact two_rpow_tenth_mul_le
    · have : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.mk_one, ↓reduceIte, this, mul_zero, zero_add]
      exact two_rpow_tenth_mul_le
  have hq_ge : 40 / 31 ≤ qInterMat (fun i s a ↦ mdp1a.localQFn i 1 ζ s a) 0 0 := by
    have h := abs_sub_le_qInterMat (fun i s a ↦ mdp1a.localQFn i 1 ζ s a) 0 0
      (s := fun _ ↦ true) (s' := fun k ↦ if k = 0 then false else true)
      (a := fun _ ↦ true) (a' := fun _ ↦ true) (fun k hk ↦ by simp [hk])
    rw [mdp1a_localQFn_zero, mdp1a_localQFn_zero] at h
    norm_num at h
    exact h
  have hrBar : mdp1a.rBar = 1 := rfl
  have hγ : mdp1a.γ = 1 / 2 := rfl
  refine ⟨⊤, mdp1a, ζ, connected_top_fin2, rfl, by norm_num [hγ],
    uniformPolicy_mem_deltaDecayPolicy (by norm_num) (by norm_num) le_rfl, hrow,
    isDecayMatrix_transTVMat_of_sum_le mdp1a (by norm_num) hrow hcol, ?_, ?_⟩
  · rw [policyInterMat_uniform_eq_zero]
    simp only [Matrix.zero_mul, Matrix.zero_apply, mul_zero, tsum_zero, add_zero, hrBar]
    linarith
  · intro hdec
    have hentry := hdec.entry_le_div 0 0
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_add, Real.one_rpow, div_one, hrBar,
      hγ, Fintype.card_fin] at hentry
    norm_num at hentry
    linarith

end Counterexample1a

section Counterexample1b

private def starGraph4 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma starGraph4_connected : starGraph4.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)

private noncomputable def mdp1b :
    NetworkMDP (Fin 4) starGraph4 (fun _ ↦ Bool) (fun _ ↦ Bool) where
  trans i s _ :=
    if i = 0 then bernPMF (1 / 2) (by norm_num) (by norm_num)
    else if s 0 then bernPMF (5 / 8) (by norm_num) (by norm_num)
    else bernPMF (3 / 8) (by norm_num) (by norm_num)
  trans_local i s s' _ h := by
    by_cases hi : i = 0
    · simp [hi]
    · have h0 : 0 ∈ closedNhd starGraph4 i :=
        (mem_closedNhd starGraph4).mpr (Or.inl (Or.inr ⟨rfl, hi⟩))
      simp [hi, h 0 h0]
  reward _ _ _ := 0
  rBar := 1
  reward_nonneg _ _ _ := le_rfl
  reward_le _ _ _ := zero_le_one
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private lemma mdp1b_transTVMat (i j : Fin 4) :
    mdp1b.transTVMat i j = if i ≠ 0 ∧ j = 0 then 1 / 4 else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    refine le_antisymm ?_ (mdp1b.transTVMat_nonneg 0 j)
    rw [NetworkMDP.transTVMat_def]
    by_cases h1 : j ∉ closedNhd starGraph4 0
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : j = 0
      · rw [ite_eq_left h2]
        refine Real.sSup_le ?_ (le_rfl : (0 : ℝ) ≤ 0)
        rintro _ ⟨_, _, _, _, _, rfl⟩
        simp [mdp1b]
      · rw [ite_eq_right h2]
        refine Real.sSup_le ?_ (le_rfl : (0 : ℝ) ≤ 0)
        rintro _ ⟨_, _, _, _, rfl⟩
        simp [mdp1b]
  · by_cases hj : j = 0
    · subst hj
      simp only [ne_eq, hi, not_false_eq_true, and_self, ↓reduceIte]
      have hmem : (0 : Fin 4) ∈ closedNhd starGraph4 i :=
        (mem_closedNhd starGraph4).mpr (Or.inl (Or.inr ⟨rfl, hi⟩))
      have h0i : (0 : Fin 4) ≠ i := Ne.symm hi
      refine le_antisymm ?_ ?_
      · rw [NetworkMDP.transTVMat_def, ite_eq_right (not_not.mpr hmem), ite_eq_right h0i]
        refine Real.sSup_le ?_ (by norm_num)
        rintro _ ⟨s, s', _, _, rfl⟩
        dsimp only [mdp1b]
        simp only [hi, ↓reduceIte]
        cases s 0 <;> cases s' 0 <;> simp [pmfTvDist_bernPMF] <;> norm_num
      · have hle := mdp1b.pmfTvDist_trans_le_transTVMat_local i 0
          (s := fun _ ↦ true) (s' := fun k ↦ if k = 0 then false else true)
          (a := true) (a' := true) (fun k hk ↦ by simp [hk]) (fun _ ↦ rfl)
        have ht1 : mdp1b.trans i (fun _ ↦ true) true =
            bernPMF (5 / 8) (by norm_num) (by norm_num) := by simp [mdp1b, hi]
        have ht2 : mdp1b.trans i (fun k ↦ if k = 0 then false else true) true =
            bernPMF (3 / 8) (by norm_num) (by norm_num) := by simp [mdp1b, hi]
        rw [ht1, ht2, pmfTvDist_bernPMF] at hle
        norm_num at hle
        exact hle
    · simp only [ne_eq, hi, not_false_eq_true, hj, and_false, ↓reduceIte]
      refine le_antisymm ?_ (mdp1b.transTVMat_nonneg i j)
      rw [NetworkMDP.transTVMat_def]
      by_cases h1 : j ∉ closedNhd starGraph4 i
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : j = i
        · rw [ite_eq_left h2]
          refine Real.sSup_le ?_ (le_rfl : (0 : ℝ) ≤ 0)
          rintro _ ⟨s, s', _, _, heq, rfl⟩
          have hs0 : s 0 = s' 0 := heq 0 (Ne.symm (h2 ▸ hj))
          dsimp only [mdp1b]; simp [hi, hs0]
        · rw [ite_eq_right h2]
          refine Real.sSup_le ?_ (le_rfl : (0 : ℝ) ≤ 0)
          rintro _ ⟨s, s', _, heq, rfl⟩
          have hs0 : s 0 = s' 0 := heq 0 (Ne.symm hj)
          dsimp only [mdp1b]; simp [hi, hs0]

/-- **Counterexample 1b** (, `0-main.tex` lines 1035 and 1191):
On a connected 4-agent star-graph `NetworkMDP` (`V = Fin 4`, center `0`, leaves `1, 2, 3`),
taking $\mu = 1 > 0$ gives $\sum_j C_{ij} \le 1/4 < 1/2$ and $\sum_j 2^\mu C_{ij} \le 1/2$ for
every agent $i$, yet the center column sum satisfies
$\sum_i C_{i, 0} (\mathrm{dist}(i, 0) + 1)^\mu = 3 / 2 > 1 / 2$, refuting line 1191's assertion
that row-sum bounds alone imply $C$ is $(1/2, \mu)$-decay. -/
theorem counterexample_lem_policy_q_star_col_sum :
    ∃ (G : SimpleGraph (Fin 4)) (M : NetworkMDP (Fin 4) G (fun _ ↦ Bool) (fun _ ↦ Bool)),
      G.Connected ∧ 0 < M.rBar ∧ M.γ < 4 / 5 ∧
      (∀ i : Fin 4, ∑ j : Fin 4, M.transTVMat i j < 1 / 2) ∧
      (∀ i : Fin 4, ∑ j : Fin 4, (2 : ℝ) ^ (1 : ℝ) * M.transTVMat i j ≤ 1 / 2) ∧
      1 / 2 < ∑ i : Fin 4, M.transTVMat i 0 * ((G.dist i 0 : ℝ) + 1) ^ (1 : ℝ) ∧
      ¬ IsDecayMatrix G (1 / 2) 1 M.transTVMat := by
  have hd1 : starGraph4.dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, by decide⟩)
  have hd2 : starGraph4.dist 2 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, by decide⟩)
  have hd3 : starGraph4.dist 3 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, by decide⟩)
  have hcol : ∑ i : Fin 4, mdp1b.transTVMat i 0 * ((starGraph4.dist i 0 : ℝ) + 1) ^ (1 : ℝ) =
      3 / 2 := by
    rw [Fin.sum_univ_four]
    simp only [mdp1b_transTVMat, hd1, hd2, hd3, Real.rpow_one]
    norm_num
  refine ⟨starGraph4, mdp1b, starGraph4_connected, by norm_num [mdp1b], by norm_num [mdp1b],
    fun i ↦ ?_, fun i ↦ ?_, by linarith, fun hdec ↦ ?_⟩
  · rw [Fin.sum_univ_four]; fin_cases i <;> simp [mdp1b_transTVMat] <;> norm_num
  · rw [Fin.sum_univ_four]; fin_cases i <;> simp [mdp1b_transTVMat] <;> norm_num
  · linarith [hdec.2.2.2.2.2 0]

end Counterexample1b

section Counterexample1cAnd2

/-- **Counterexample 1c** ( lines 498/504,
 lines 624/625,  lines 741/743):
At the exact non-strict threshold $\tau = 6 \nu'_{\mathrm{rep}} \mathcal{A}_{\max}^2 e$ (and
likewise at the paper's unedited threshold $\tau = 6 \bar{r} \frac{4 - 3\gamma}{4 - 5\gamma}
\mathcal{A}_{\max}^2 e$), the defined exponent $\mu$ equals $0$, so no matrix can satisfy
`IsDecayMatrix G ν μ A` ( requires $\mu > 0$). -/
theorem counterexample_tau_threshold_mu_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {rBar γ cBound : ℝ} {aMax : ℕ} (hrBar : 0 < rBar) (hγ : γ < 4 / 5)
    (haMax : 1 ≤ aMax) (hc0 : 0 < cBound) (hc1 : cBound < 1 / 2)
    (ν : ℝ) (A : Matrix V V ℝ) :
    let τ_rep := 6 * nuPrimeRep rBar γ * (aMax : ℝ) ^ 2 * Real.exp 1
    let τ_paper := 6 * rBar * ((4 - 3 * γ) / (4 - 5 * γ)) * (aMax : ℝ) ^ 2 * Real.exp 1
    let μ_paper := min
      (Real.logb 2 (τ_paper * (4 - 5 * γ) / (6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ))))
      (Real.logb 2 (1 / (2 * cBound)))
    muProto rBar γ aMax τ_rep cBound = 0 ∧
      μ_paper = 0 ∧
      ¬ IsDecayMatrix G ν (muProto rBar γ aMax τ_rep cBound) A ∧
      ¬ IsDecayMatrix G ν μ_paper A := by
  intro τ_rep τ_paper μ_paper
  have hnu_pos : 0 < nuPrimeRep rBar γ := by
    rw [nuPrimeRep_def]
    have h1 : 0 < 4 - γ := by linarith
    have h2 : 0 < 4 - 5 * γ := by linarith
    positivity
  have ha_pos : (0 : ℝ) < (aMax : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ aMax := by exact_mod_cast haMax
    positivity
  have hlog_c : 0 < Real.logb 2 (1 / (2 * cBound)) :=
    Real.logb_pos one_lt_two ((one_lt_div (by positivity)).mpr (by linarith))
  have hmu_rep : muProto rBar γ aMax τ_rep cBound = 0 := by
    rw [muProto_def, div_self (by positivity : τ_rep ≠ 0), Real.logb_one]
    exact min_eq_left hlog_c.le
  have h45 : 4 - 5 * γ ≠ 0 := by linarith
  have hden : 6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ) ≠ 0 := by
    have : 0 < 4 - 3 * γ := by linarith
    positivity
  have hfrac : τ_paper * (4 - 5 * γ) /
      (6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ)) = 1 := by
    calc τ_paper * (4 - 5 * γ) /
          (6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ))
        = (6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ)) *
            ((4 - 5 * γ) / (4 - 5 * γ)) /
            (6 * rBar * (aMax : ℝ) ^ 2 * Real.exp 1 * (4 - 3 * γ)) := by
          dsimp only [τ_paper]; ring
      _ = 1 := by rw [div_self h45, mul_one, div_self hden]
  have hmu_paper : μ_paper = 0 := by
    dsimp only [μ_paper]
    rw [hfrac, Real.logb_one]
    exact min_eq_left hlog_c.le
  exact ⟨hmu_rep, hmu_paper, fun h ↦ by linarith [h.2.1], fun h ↦ by linarith [h.2.1]⟩

/-- **Counterexample 2** (proof of , `0-main.tex`
lines 1584 and 1592):
On the connected 2-vertex graph `G = ⊤` on `Fin 2` with $i = 0$, $\ell = 0$, $j = 1$, and
$\mu = 1 / 2 \in (0, 1)$, the inequality
$(\mathrm{dist}(i, \ell) + 1 + \mathrm{dist}(j, \ell) + 1)^\mu \le
2^{\mu - 1}[(\mathrm{dist}(i, \ell) + 1)^\mu + (\mathrm{dist}(j, \ell) + 1)^\mu]$
reverses strictly because $x \mapsto x^\mu$ is strictly concave on $(0, \infty)$. -/
theorem counterexample_lem_q_second_inter_rpow_ineq :
    let G := (⊤ : SimpleGraph (Fin 2))
    let μ : ℝ := 1 / 2
    G.Connected ∧ 0 < μ ∧ μ < 1 ∧
      (2 : ℝ) ^ (μ - 1) * (((G.dist 0 0 : ℝ) + 1) ^ μ + ((G.dist 1 0 : ℝ) + 1) ^ μ) <
        ((G.dist 0 0 : ℝ) + 1 + (G.dist 1 0 : ℝ) + 1) ^ μ := by
  dsimp only
  refine ⟨connected_top_fin2, by norm_num, by norm_num, ?_⟩
  have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
  rw [SimpleGraph.dist_self, hd10]
  norm_num
  set s2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  set s3 : ℝ := (3 : ℝ) ^ (1 / 2 : ℝ)
  have hs2_nn : 0 ≤ s2 := by positivity
  have hs3_nn : 0 ≤ s3 := by positivity
  have hs2_sq : s2 ^ (2 : ℕ) = 2 := by
    dsimp only [s2]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have hs3_sq : s3 ^ (2 : ℕ) = 3 := by
    dsimp only [s3]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2m1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = s2⁻¹ := Real.rpow_neg zero_le_two (1 / 2)
  rw [h2m1]
  have hs2_pos : 0 < s2 := by nlinarith
  have hs2_lt : 2 * s2 < 3 := by nlinarith [sq_nonneg (2 * s2 - 3)]
  have hsq_lt : (s2⁻¹ * (1 + s2)) ^ (2 : ℕ) < s3 ^ (2 : ℕ) := by
    have hexp : (s2⁻¹ * (1 + s2)) ^ (2 : ℕ) = (3 + 2 * s2) / 2 := by
      field_simp [hs2_pos.ne']
      nlinarith
    rw [hexp, hs3_sq]
    linarith
  by_contra hle
  have hpow := pow_le_pow_left₀ hs3_nn (not_lt.mp hle) 2
  linarith

end Counterexample1cAnd2

section Counterexample3

private def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private lemma pathGraph3_connected : pathGraph3.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Adj.reachable (by simp [pathGraph3])
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable (by simp [pathGraph3])

private lemma two_notMem_hopNhd_pathGraph3 : (2 : Fin 3) ∉ hopNhd pathGraph3 1 0 := by
  rw [mem_hopNhd, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  simp [pathGraph3]

private noncomputable def q3a : Fin 3 → JointState (fun _ : Fin 3 ↦ PUnit) →
    JointAction (fun _ : Fin 3 ↦ Bool) → ℝ
  | 0, _, a => if a 0 == a 1 then 1 / 2 else 0
  | 1, _, _ => 0
  | 2, _, a => if a 0 == a 1 then -(1 / 2) else 0

/-- **Counterexample 3a** (proof of , `0-main.tex` line 1888):
On the connected 3-vertex path graph $0 \text{---} 1 \text{---} 2$ (`V = Fin 3`) with $\kappa = 1$,
$\beta = 2$, and exact local $Q$-evaluators ($\varepsilon = 0$), $\mathbf{Q}$ satisfies
`IsQDecay G 4 1 Q` and its global average $Q = \frac{1}{3}(Q_0 + Q_1 + Q_2) \equiv 0$ satisfies
$H^Q_{0, 1} = 0$, whereas $\tilde{Q}^0$ drops $Q_2$ ($2 \notin \mathcal{N}_0^1$) and has
$H^{\tilde{Q}^0}_{0, 1} \ge 1 / 3 > 0 = H^Q_{0, 1} + 4 \frac{|\mathcal{N}_0^1|}{3} \cdot 0$. -/
theorem counterexample_lem_H_tilde_entrywise :
    ∃ (G : SimpleGraph (Fin 3))
      (Q : Fin 3 → JointState (fun _ : Fin 3 ↦ PUnit) → JointAction (fun _ : Fin 3 ↦ Bool) → ℝ)
      (Qhat : ∀ j : Fin 3,
        (BetaHopState G (fun _ ↦ PUnit) 2 j × BetaHopAction G (fun _ ↦ Bool) 2 j) → ℝ)
      (s₀ : JointState (fun _ : Fin 3 ↦ PUnit)) (a₀ : JointAction (fun _ : Fin 3 ↦ Bool)),
      G.Connected ∧ IsQDecay G 4 1 Q ∧
      (∀ j s a, |Q j s a - Qhat j (betaHopProj G (fun _ ↦ PUnit) (fun _ ↦ Bool) 2 j (s, a))| ≤
        0) ∧
      (0 : Fin 3) ∈ hopNhd G 1 0 ∧ (1 : Fin 3) ∈ hopNhd G 1 0 ∧
      qSecondInterMat (fun s a ↦ (∑ ℓ : Fin 3, Q ℓ s a) / 3) 0 1 +
          4 * ((@Finset.filter (Fin 3) (· ∈ hopNhd G 1 0) (Classical.decPred _)
            Finset.univ).card / 3 : ℝ) * 0 <
        locAggSecondMat G 2 1 s₀ a₀ Qhat 0 1 := by
  classical
  have hreach_all : ∀ u v : Fin 3, pathGraph3.Reachable u v := fun u v ↦
    pathGraph3_connected.preconnected u v
  have hd01 : pathGraph3.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [pathGraph3])
  have hd12 : pathGraph3.dist 1 2 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [pathGraph3])
  have hd10 : pathGraph3.dist 1 0 = 1 := by rwa [SimpleGraph.dist_comm]
  have hd21 : pathGraph3.dist 2 1 = 1 := by rwa [SimpleGraph.dist_comm]
  have hd02 : pathGraph3.dist 0 2 ≤ 2 :=
    (hreach_all 0 1).dist_triangle_left 2 |>.trans (by omega)
  have hd20 : pathGraph3.dist 2 0 ≤ 2 := by rwa [SimpleGraph.dist_comm]
  have hdist_le2 : ∀ u v : Fin 3, pathGraph3.dist u v ≤ 2 := fun u v ↦ by
    fin_cases u <;> fin_cases v
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, SimpleGraph.dist_self,
      hd01, hd12, hd10, hd21]
    all_goals omega
  have hall_nhd2 : ∀ j k : Fin 3, k ∈ hopNhd pathGraph3 2 j := fun j k ↦ by
    rw [mem_hopNhd, ← (hreach_all j k).coe_dist_eq_edist]
    exact_mod_cast hdist_le2 j k
  have h0_nhd1 : (0 : Fin 3) ∈ hopNhd pathGraph3 1 0 := self_mem_hopNhd pathGraph3 1 0
  have h1_nhd1 : (1 : Fin 3) ∈ hopNhd pathGraph3 1 0 := by
    rw [mem_hopNhd, ← (hreach_all 0 1).coe_dist_eq_edist, hd01]
  let Qhat : ∀ j : Fin 3,
      (BetaHopState pathGraph3 (fun _ ↦ PUnit) 2 j ×
        BetaHopAction pathGraph3 (fun _ ↦ Bool) 2 j) → ℝ :=
    fun j z ↦ q3a j (fun _ ↦ PUnit.unit) (fun k ↦ z.2 ⟨k, hall_nhd2 j k⟩)
  have hQ_le : ∀ i j : Fin 3,
      qInterMat q3a i j ≤ if i = 1 ∨ j = 2 then 0 else 1 / 2 := fun i j ↦ by
    by_cases hij : i = 1 ∨ j = 2
    · simp only [hij, ↓reduceIte]
      refine qInterMat_le_of_forall q3a i j le_rfl fun s s' a a' heq ↦ ?_
      rcases hij with rfl | rfl
      · simp [q3a]
      · have ha0 : a 0 = a' 0 := (heq 0 (by decide)).2
        have ha1 : a 1 = a' 1 := (heq 1 (by decide)).2
        fin_cases i <;> simp [q3a, ha0, ha1]
    · simp only [hij, ↓reduceIte]
      refine qInterMat_le_of_forall q3a i j (by norm_num) fun s s' a a' _ ↦ ?_
      fin_cases i
      · dsimp only [q3a]; split_ifs <;> norm_num
      · exact absurd (Or.inl rfl) hij
      · dsimp only [q3a]; split_ifs <;> norm_num
  have hQdec : IsQDecay pathGraph3 4 1 q3a := by
    refine ⟨by norm_num, zero_lt_one, qInterMat_nonneg q3a,
      fun i j hnr ↦ absurd (hreach_all i j) hnr, fun i ↦ ?_, fun j ↦ ?_⟩
    · calc ∑ j : Fin 3, qInterMat q3a i j * ((pathGraph3.dist i j : ℝ) + 1) ^ (1 : ℝ)
          ≤ ∑ j : Fin 3, (if i = 1 ∨ j = 2 then (0 : ℝ) else 1 / 2) * (2 + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_one]
            have hd : (pathGraph3.dist i j : ℝ) ≤ 2 := by exact_mod_cast hdist_le2 i j
            exact mul_le_mul (hQ_le i j) (by linarith) (by positivity) (by split_ifs <;> norm_num)
        _ ≤ 4 := by
            rw [Fin.sum_univ_three]
            fin_cases i <;> norm_num
    · calc ∑ i : Fin 3, qInterMat q3a i j * ((pathGraph3.dist i j : ℝ) + 1) ^ (1 : ℝ)
          ≤ ∑ i : Fin 3, (if i = 1 ∨ j = 2 then (0 : ℝ) else 1 / 2) * (2 + 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.rpow_one]
            have hd : (pathGraph3.dist i j : ℝ) ≤ 2 := by exact_mod_cast hdist_le2 i j
            exact mul_le_mul (hQ_le i j) (by linarith) (by positivity) (by split_ifs <;> norm_num)
        _ ≤ 4 := by
            rw [Fin.sum_univ_three]
            fin_cases j <;> norm_num
  let s₀ : JointState (fun _ : Fin 3 ↦ PUnit) := fun _ ↦ PUnit.unit
  let a₀ : JointAction (fun _ : Fin 3 ↦ Bool) := fun _ ↦ false
  have hQavg : (fun s a ↦ (∑ ℓ : Fin 3, q3a ℓ s a) / 3) =
      fun (_ : JointState (fun _ : Fin 3 ↦ PUnit)) (_ : JointAction (fun _ : Fin 3 ↦ Bool)) ↦
        (0 : ℝ) := by
    ext s a
    rw [Fin.sum_univ_three]
    dsimp only [q3a]
    split_ifs <;> ring
  have hHavg : qSecondInterMat (fun s a ↦ (∑ ℓ : Fin 3, q3a ℓ s a) / 3) 0 1 = 0 := by
    rw [hQavg]
    refine le_antisymm ?_ (qSecondInterMat_nonneg _ 0 1)
    rw [qSecondInterMat_def]
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    norm_num
  have hlocQ : ∀ a : JointAction (fun _ : Fin 3 ↦ Bool),
      locAggQ pathGraph3 2 1 s₀ a₀ Qhat 0 s₀ a = (if a 0 == a 1 then 1 / 2 else 0) / 3 := by
    intro a
    rw [locAggQ_def]
    have hfilt : Finset.univ.filter (fun j : Fin 3 ↦ j ∈ hopNhd pathGraph3 1 0) = {0, 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · exact iff_of_true h0_nhd1 (Or.inl rfl)
      · exact iff_of_true h1_nhd1 (Or.inr rfl)
      · exact iff_of_false two_notMem_hopNhd_pathGraph3 (by decide)
    rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    rw [betaHopProj_apply, betaHopProj_apply]
    dsimp only [Qhat, q3a]
    simp only [extendSub_of_mem a₀ a h0_nhd1, extendSub_of_mem a₀ a h1_nhd1, add_zero,
      Fintype.card_fin]
    norm_num
  have hloc_ge : 1 / 3 ≤ locAggSecondMat pathGraph3 2 1 s₀ a₀ Qhat 0 1 := by
    rw [locAggSecondMat_def]
    let a₁ : JointAction (fun _ : Fin 3 ↦ Bool) := fun _ ↦ true
    let a₂ : JointAction (fun _ : Fin 3 ↦ Bool) := fun k ↦ if k = 0 then false else true
    let a₃ : JointAction (fun _ : Fin 3 ↦ Bool) := fun k ↦ if k = 1 then false else true
    let a₄ : JointAction (fun _ : Fin 3 ↦ Bool) := fun k ↦ if k = 0 ∨ k = 1 then false else true
    have hle := abs_secondDiff_le_qSecondInterMat (locAggQ pathGraph3 2 1 s₀ a₀ Qhat 0) 0 1
      (s₁ := s₀) (s₂ := s₀) (s₃ := s₀) (s₄ := s₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂, a₃, a₄])
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂, a₃, a₄])
    simp only [hlocQ, a₁, a₂, a₃, a₄] at hle
    norm_num at hle
    exact hle
  refine ⟨pathGraph3, q3a, Qhat, s₀, a₀, pathGraph3_connected, hQdec, fun j s a ↦ ?_,
    h0_nhd1, h1_nhd1, ?_⟩
  · have hs : s = fun _ ↦ PUnit.unit := funext fun _ ↦ Subsingleton.elim _ _
    rw [betaHopProj_apply]
    dsimp only [Qhat]
    rw [hs, sub_self, abs_zero]
  · rw [hHavg]
    linarith

/-- **Counterexample 3b** (, `0-main.tex` line 1834):
On the complete 2-vertex graph `G = ⊤` on `Fin 2` with $\kappa = \beta = 1$, $\nu' = 1/10$,
$\mu = 1$, $\varepsilon = 1$, $Q \equiv 0$, and $\hat{Q}_j(z) = \pm 1$ according to whether
$a_0 = a_1$, we have `IsQDecay G (1/10) 1 Q` and $|Q_j - \hat{Q}_j| \le 1$, yet the second-order
matrix $\tilde{H}$ satisfies $\tilde{H}_{0,0} \ge 4$ and $\tilde{H}_{0,1} \ge 4$, so its weighted
row sum is at least $12 > 22 / 5 \ge 2^{\mu + 1}\nu' + f(\kappa)(\kappa + 1)^\mu \varepsilon$,
refuting the unscaled bound lacking the factor of $4$ on the $\varepsilon$ term. -/
theorem counterexample_lem_H_tilde_missing_factor_four :
    ∃ (G : SimpleGraph (Fin 2))
      (Q : Fin 2 → JointState (fun _ : Fin 2 ↦ PUnit) → JointAction (fun _ : Fin 2 ↦ Bool) → ℝ)
      (Qhat : ∀ j : Fin 2,
        (BetaHopState G (fun _ ↦ PUnit) 1 j × BetaHopAction G (fun _ ↦ Bool) 1 j) → ℝ)
      (s₀ : JointState (fun _ : Fin 2 ↦ PUnit)) (a₀ : JointAction (fun _ : Fin 2 ↦ Bool)),
      G.Connected ∧ 1 ≤ (1 : ℕ) ∧ (0 : ℝ) < 1 / 10 ∧ IsQDecay G (1 / 10) 1 Q ∧
      (∀ j s a, |Q j s a - Qhat j (betaHopProj G (fun _ ↦ PUnit) (fun _ ↦ Bool) 1 j (s, a))| ≤
        1) ∧
      (2 : ℝ) ^ ((1 : ℝ) + 1) * (1 / 10 : ℝ) +
          (maxNhdSize G 1 : ℝ) * (((1 : ℕ) : ℝ) + 1) ^ (1 : ℝ) * 1 <
        ∑ ℓ : Fin 2,
          locAggSecondMat G 1 1 s₀ a₀ Qhat 0 ℓ * ((G.dist 0 ℓ : ℝ) + 1) ^ (1 : ℝ) := by
  classical
  have hall : ∀ j k : Fin 2, k ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 1 j := fun j k ↦ by
    rw [mem_hopNhd, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases h : j = k
    · exact Or.inr h
    · exact Or.inl h
  let Q : Fin 2 → JointState (fun _ : Fin 2 ↦ PUnit) → JointAction (fun _ : Fin 2 ↦ Bool) → ℝ :=
    fun _ _ _ ↦ 0
  let Qhat : ∀ j : Fin 2,
      (BetaHopState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ PUnit) 1 j ×
        BetaHopAction (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 1 j) → ℝ :=
    fun j z ↦ if z.2 ⟨0, hall j 0⟩ == z.2 ⟨1, hall j 1⟩ then 1 else -1
  let s₀ : JointState (fun _ : Fin 2 ↦ PUnit) := fun _ ↦ PUnit.unit
  let a₀ : JointAction (fun _ : Fin 2 ↦ Bool) := fun _ ↦ false
  have hQ0 : ∀ i j : Fin 2, qInterMat Q i j = 0 := fun i j ↦
    le_antisymm (qInterMat_le_of_forall Q i j le_rfl fun _ _ _ _ _ ↦ by simp [Q])
      (qInterMat_nonneg Q i j)
  have hQdec : IsQDecay (⊤ : SimpleGraph (Fin 2)) (1 / 10) 1 Q := by
    refine ⟨by norm_num, zero_lt_one, qInterMat_nonneg Q,
      fun i j hnr ↦ absurd (connected_top_fin2.preconnected i j) hnr,
      fun i ↦ by simp [hQ0], fun j ↦ by simp [hQ0]⟩
  have hlocQ : ∀ a : JointAction (fun _ : Fin 2 ↦ Bool),
      locAggQ (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ Qhat 0 s₀ a =
        if a 0 == a 1 then 1 else -1 := by
    intro a
    rw [locAggQ_def]
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 1 0) =
        Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hall 0 j
    rw [hfilt, Fin.sum_univ_two, betaHopProj_apply, betaHopProj_apply]
    dsimp only [Qhat]
    simp only [extendSub_of_mem a₀ a (hall 0 0), extendSub_of_mem a₀ a (hall 0 1), Fintype.card_fin]
    split_ifs <;> norm_num
  have h00 : 4 ≤ locAggSecondMat (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ Qhat 0 0 := by
    rw [locAggSecondMat_def]
    let a₁ : JointAction (fun _ : Fin 2 ↦ Bool) := fun _ ↦ true
    let a₂ : JointAction (fun _ : Fin 2 ↦ Bool) := fun k ↦ if k = 0 then false else true
    have hle := abs_secondDiff_le_qSecondInterMat
      (locAggQ (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ Qhat 0) 0 0
      (s₁ := s₀) (s₂ := s₀) (s₃ := s₀) (s₄ := s₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₂) (a₄ := a₁)
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂])
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂])
    simp only [hlocQ, a₁, a₂] at hle
    norm_num at hle
    exact hle
  have h01 : 4 ≤ locAggSecondMat (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ Qhat 0 1 := by
    rw [locAggSecondMat_def]
    let a₁ : JointAction (fun _ : Fin 2 ↦ Bool) := fun _ ↦ true
    let a₂ : JointAction (fun _ : Fin 2 ↦ Bool) := fun k ↦ if k = 0 then false else true
    let a₃ : JointAction (fun _ : Fin 2 ↦ Bool) := fun k ↦ if k = 1 then false else true
    let a₄ : JointAction (fun _ : Fin 2 ↦ Bool) := fun _ ↦ false
    have hle := abs_secondDiff_le_qSecondInterMat
      (locAggQ (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ Qhat 0) 0 1
      (s₁ := s₀) (s₂ := s₀) (s₃ := s₀) (s₄ := s₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂, a₃, a₄])
      (fun k hk ↦ by fin_cases k <;> simp_all [a₁, a₂, a₃, a₄])
    simp only [hlocQ, a₁, a₂, a₃, a₄] at hle
    norm_num at hle
    exact hle
  have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
  have hmax : (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ≤ 2 := by
    have := maxNhdSize_le_card (⊤ : SimpleGraph (Fin 2)) 1
    simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
  refine ⟨⊤, Q, Qhat, s₀, a₀, connected_top_fin2, le_rfl, by norm_num, hQdec,
    fun j s a ↦ by rw [betaHopProj_apply]; dsimp only [Q, Qhat]; split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two, SimpleGraph.dist_self, hd01]
  norm_num
  linarith

end Counterexample3

end Papers.arxiv_2211_17116
