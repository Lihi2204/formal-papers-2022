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

public import Papers.arxiv_2211_17116.UneditedLocalizedTD

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples 4c and 5: `eq:T_eval` and Sample-Complexity Lower Bound

Constructs a genuine 2-agent Boolean `NetworkMDP` (`mdp5`) on `G = ⊤` satisfying every standing
and local assumption of `0-main.tex` (`arXiv:2211.17116v1`) for
two source discrepancies documented in `README.md#formalization-notes`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Counterexample 4c** (`counterexample_eq_T_eval_missing_n`): refutes the entropy-bound term
  $\bar{r} + \tau \log \mathcal{A}_{\max}$ in `\eqref{eq:T_eval}` (`0-main.tex` line 696), where
  the effective reward `tdEffReward` carries a factor $n = |\mathcal{N}|$ on the local entropy.
* **Counterexample 5** (`counterexample_cor_sample_complexity_lower_bound`): refutes the
  $\Omega(1/\varepsilon^2)$ lower-bound half of $\Theta(\cdot)$ in
   (`\eqref{eq:sample_complexity}`, `0-main.tex`
  lines 635–639) by exhibiting a genuine 2-agent MDP satisfying every hypothesis of
  `cor_convergence_with_localized_td_logb` that achieves $0$ optimality gap in $M = 1, T = 0$
  ($1$ sample) for every $\varepsilon > 0$.
-/

public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

section Counterexample4cAnd5

private abbrev State5 := JointState (fun _ : Fin 2 ↦ Bool)
private abbrev Action5 := JointAction (fun _ : Fin 2 ↦ Bool)
private abbrev BHLoc5 :=
  BetaHopState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 ×
    BetaHopAction (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0

private noncomputable def mdp5 :
    NetworkMDP (Fin 2) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) where
  trans _ _ _ := PMF.uniformFintype Bool
  trans_local _ _ _ _ _ := rfl
  reward _ _ _ := 1
  rBar := 1
  reward_nonneg _ _ _ := zero_le_one
  reward_le _ _ _ := le_rfl
  γ := 1 / 10
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def proj5 (z : State5 × Action5) : BHLoc5 :=
  betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 0 0 z

private lemma mdp5_actionMax : actionMax (fun _ : Fin 2 ↦ Bool) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [actionMax_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp
  · have h := card_le_actionMax (V := Fin 2) (fun _ ↦ Bool) 0
    rwa [Fintype.card_bool] at h

private lemma mdp5_tdEffRewardBound_one :
    mdp5.tdEffRewardBound 1 = 1 + 2 * Real.log 2 := by
  rw [mdp5.tdEffRewardBound_def, mdp5_actionMax]
  dsimp only [mdp5]
  simp

private lemma mdp5_xiMix_bounds {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) :
    0 < mdp5.xiMix σ β ∧ mdp5.xiMix σ β ≤ 1 / 4 := by
  let _ : DecidablePred (· ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) β 0) := Classical.decPred _
  have hMC : HasExplorativeBasePolicy mdp5 :=
    hasExplorativeBasePolicy_of_uniform_trans mdp5 fun _ _ _ ↦ rfl
  refine ⟨mdp5.xiMix_pos hMC hσ β, ?_⟩
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  have hζ : IsPolicySigmaRegular σ ζ := uniformPolicy_isPolicySigmaRegular _ _ hσ
  have hδ : 0 < (Real.exp ((Fintype.card (Fin 2) : ℝ) * σ) *
      ∏ i : Fin 2, (Fintype.card Bool : ℝ))⁻¹ :=
    inv_exp_card_mul_prod_card_pos (fun _ : Fin 2 ↦ Bool) σ
  have hpi : ζ ∈ PiDelta (fun _ : Fin 2 ↦ Bool) (fun _ ↦ Bool) _ :=
    mem_piDelta_of_isPolicySigmaRegular hζ
  let BHL := BetaHopState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) β 0 ×
    BetaHopAction (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) β 0
  have hcard_ge : 4 ≤ Fintype.card BHL := by
    have hinj : Function.Injective (fun p : Bool × Bool ↦
        (fun _ : {j : Fin 2 // j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) β 0} ↦ p.1,
         fun _ : {j : Fin 2 // j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) β 0} ↦ p.2) :
        Bool × Bool → BHL) := fun p₁ p₂ h ↦ by
      have h0 : (0 : Fin 2) ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) β 0 :=
        self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) β 0
      ext
      · exact congrFun (congrArg Prod.fst h) ⟨0, h0⟩
      · exact congrFun (congrArg Prod.snd h) ⟨0, h0⟩
    have h4 : 4 = Fintype.card (Bool × Bool) := by simp
    exact h4 ▸ Fintype.card_le_of_injective _ hinj
  have hsum : ∑ z : BHL, mdp5.betaHopMarginalDist ζ β 0 z = 1 :=
    (mdp5.betaHopMarginalDist_isProbDist hMC hδ hpi β 0).sum_eq_one
  have hex : ∃ z : BHL, mdp5.betaHopMarginalDist ζ β 0 z ≤ 1 / 4 := by
    by_contra hnot
    push Not at hnot
    have hcard_pos : (4 : ℝ) ≤ (Fintype.card BHL : ℝ) := by exact_mod_cast hcard_ge
    have hgt : 1 < ∑ z : BHL, mdp5.betaHopMarginalDist ζ β 0 z := by
      calc (1 : ℝ) ≤ (Fintype.card BHL : ℝ) * (1 / 4 : ℝ) := by linarith
        _ = ∑ _z : BHL, (1 / 4 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ z : BHL, mdp5.betaHopMarginalDist ζ β 0 z :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hnot z
    linarith
  obtain ⟨z, hz⟩ := hex
  exact (mdp5.xiMix_le_betaHopMarginalDist hζ β 0 z).trans hz

private lemma mdp5_localValueFn_of_uniform (i : Fin 2)
    (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
    (hζi : ∀ s : State5, ζ i s = PMF.uniformFintype Bool) (τ : ℝ) :
    mdp5.localValueFn i τ ζ = fun _ ↦ (10 / 9 : ℝ) + (20 / 9 : ℝ) * τ * Real.log 2 := by
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp5.inducedTrans ζ))
    (unitStepR (mdp5.localRegReward i τ ζ)) mdp5.γ_nonneg mdp5.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp5.localRegReward i τ ζ s = 1 + 2 * τ * Real.log 2 := by
    rw [NetworkMDP.localRegReward_def, hζi s, pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    have heq : ∀ a_i : Bool, mdp5.reward i (s i) a_i = 1 := fun _ ↦ rfl
    simp_rw [heq, mul_one, PMF.sum_toReal_eq_one]
    ring
  rw [hreg, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  dsimp only [mdp5]
  ring

private lemma mdp5_localQFn_of_uniform (i : Fin 2)
    (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
    (hζi : ∀ s : State5, ζ i s = PMF.uniformFintype Bool) (τ : ℝ) (s : State5) (a : Action5) :
    mdp5.localQFn i τ ζ s a = 10 / 9 + (2 / 9 : ℝ) * τ * Real.log 2 := by
  rw [NetworkMDP.localQFn_def, mdp5_localValueFn_of_uniform i ζ hζi τ, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]
  dsimp only [mdp5]
  ring

private lemma mdp5_isQDecay_uniform (τ : ℝ) {ν' μ : ℝ} (hν' : 0 < ν') (hμ : 0 < μ) :
    IsQDecay (⊤ : SimpleGraph (Fin 2)) ν' μ
      (fun r s a ↦ mdp5.localQFn r τ (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
        s a) := by
  have hQ0 : ∀ i j : Fin 2,
      qInterMat (fun r s a ↦ mdp5.localQFn r τ
        (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a) i j = 0 := fun i j ↦ by
    refine le_antisymm (qInterMat_le_of_forall _ i j le_rfl fun s s' a a' _ ↦ ?_)
      (qInterMat_nonneg _ i j)
    rw [mdp5_localQFn_of_uniform i _ (fun _ ↦ rfl) τ s a,
      mdp5_localQFn_of_uniform i _ (fun _ ↦ rfl) τ s' a', sub_self, abs_zero]
  refine ⟨hν'.le, hμ, qInterMat_nonneg _,
    fun i j hnr ↦ absurd (connected_top_fin2.preconnected i j) hnr,
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [hQ0, hν'.le]
  · simp [hQ0, hν'.le]

/-- **Counterexample 4c** (, `\eqref{eq:T_eval}`,
`0-main.tex` line 696): on `mdp5` (`G = ⊤` on `Fin 2`, $\bar{r} = 1$, $\tau = 1$,
$\zeta = \mathrm{uniformPolicy}$), all assumptions of
hold, yet the paper's unscaled term $\bar{r} + \tau \log \mathcal{A}_{\max} = 1 + \log 2$ is
strictly smaller than both the actual effective reward `tdEffReward` ($1 + 2 \log 2$) and its
tight uniform bound `tdEffRewardBound 1` ($\bar{r} + n \tau \log \mathcal{A}_{\max} =
1 + 2 \log 2$). -/
theorem counterexample_eq_T_eval_missing_n :
    ∃ (G : SimpleGraph (Fin 2))
      (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
      (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
      (β : ℕ) (i : Fin 2) (τ ν' μ σ : ℝ)
      (z_loc : BetaHopState G (fun _ ↦ Bool) β i × BetaHopAction G (fun _ ↦ Bool) β i),
      G.Connected ∧ 0 < τ ∧ 0 ≤ σ ∧ 0 < ν' ∧ 0 < μ ∧
      HasExplorativeBasePolicy M ∧ IsPolicySigmaRegular σ ζ ∧
      IsKappaHopPolicy G β ζ ∧
      IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) ∧
      M.rBar + τ * Real.log (actionMax (fun _ : Fin 2 ↦ Bool)) <
        M.tdEffReward β i τ ζ z_loc ∧
      (M.rBar + τ * Real.log (actionMax (fun _ : Fin 2 ↦ Bool))) ^ 2 <
        (M.tdEffRewardBound τ) ^ 2 := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  let z₀ : BHLoc5 := proj5 (fun _ ↦ false, fun _ ↦ false)
  have hMC : HasExplorativeBasePolicy mdp5 :=
    hasExplorativeBasePolicy_of_uniform_trans mdp5 fun _ _ _ ↦ rfl
  have hrew : mdp5.tdEffReward 0 0 1 ζ z₀ = 1 + 2 * Real.log 2 := by
    rw [mdp5.tdEffReward_def, betaHopLocPolicy_def]
    have hloc : ζ 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z₀.1) =
        PMF.uniformFintype Bool := rfl
    rw [hloc, pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    dsimp only [mdp5]
    ring
  have hpaper : mdp5.rBar + 1 * Real.log (actionMax (fun _ : Fin 2 ↦ Bool)) = 1 + Real.log 2 := by
    rw [mdp5_actionMax]
    dsimp only [mdp5]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt1 : 1 + Real.log 2 < 1 + 2 * Real.log 2 := by linarith
  have hlt2 : (1 + Real.log 2) ^ 2 < (1 + 2 * Real.log 2) ^ 2 := by
    have hpos : 0 ≤ 1 + Real.log 2 := by linarith
    nlinarith only [hlt1, hpos]
  refine ⟨⊤, mdp5, ζ, 0, 0, 1, 1 / 100, 1, 0, z₀, connected_top_fin2, zero_lt_one, le_rfl,
    by norm_num, zero_lt_one, hMC, uniformPolicy_isPolicySigmaRegular _ _ le_rfl,
    isKappaHopPolicy_uniformPolicy _ 0, mdp5_isQDecay_uniform 1 (by norm_num) zero_lt_one, ?_, ?_⟩
  · rw [hpaper, hrew]
    exact hlt1
  · rw [hpaper, mdp5_tdEffRewardBound_one]
    exact hlt2

private lemma mdp5_transTVMat_zero (i j : Fin 2) : mdp5.transTVMat i j = 0 := by
  refine le_antisymm ?_ (mdp5.transTVMat_nonneg i j)
  rw [NetworkMDP.transTVMat_def]
  split_ifs
  · refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨_, _, _, _, _, rfl⟩
    exact (pmfTvDist_self _).le
  · refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨_, _, _, _, rfl⟩
    exact (pmfTvDist_self _).le
  · exact le_rfl

private lemma gibbsPMF_const {A : Type*} [Fintype A] [Nonempty A] (τ c : ℝ) :
    gibbsPMF τ (fun _ : A ↦ c) = PMF.uniformFintype A := by
  ext a
  rw [← ENNReal.toReal_eq_toReal_iff' ((gibbsPMF τ _).apply_ne_top a)
    ((PMF.uniformFintype A).apply_ne_top a)]
  rw [toReal_gibbsPMF_apply, gibbsWeight_def, PMF.uniformFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp : Real.exp (c / τ) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

private lemma hopNhd_top_one (i j : Fin 2) : j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i := by
  rw [mem_hopNhd, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq]
  fin_cases i <;> fin_cases j <;> simp

private lemma mdp5_lpiPolicy_one_eq_uniform (K₂ σ τ : ℝ) (hτ : τ ≠ 0)
    (s₀ : State5) (a₀ : Action5) (tr : EpochTraces (fun _ ↦ Bool) (fun _ ↦ Bool) 0 1) :
    lpiPolicy (⊤ : SimpleGraph (Fin 2)) (mdp5.betaHopTDSubroutine K₂ σ τ) 1 1 s₀ a₀ τ (1 / τ) 0
      0 1 tr = uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) := by
  rcases tr with ⟨tr₀, w⟩
  rw [lpiPolicy_succ, lpiPolicy_zero, locMWIter_succ, locMWIter_zero]
  ext i s a_i
  rw [locMWStep_one_div (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀ hτ]
  have hQhat : ∀ j z_loc, mdp5.betaHopTDSubroutine K₂ σ τ 1 0
      (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) w j z_loc = -(2 * τ * Real.log 2) :=
    fun j z_loc ↦ by
      rw [mdp5.betaHopTDSubroutine_apply, mdp5.betaHopTD_def, mdp5.betaHopTDValueIter_zero,
        betaHopLocPolicy_def]
      change 0 - (Fintype.card (Fin 2) : ℝ) * τ *
        pmfShannonEntropyReal (PMF.uniformFintype Bool) = _
      rw [pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
      ring
  have hagg : locAggQ (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀
      (mdp5.betaHopTDSubroutine K₂ σ τ 1 0 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
        w) i = fun _ _ ↦ -(2 * τ * Real.log 2) := by
    let _ : DecidablePred (· ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i) := Classical.decPred _
    ext u b
    rw [locAggQ_def]
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i) =
        Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hopNhd_top_one i j
    rw [hfilt]
    simp_rw [hQhat]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmw : mwExpectedQ (locAggQ (⊤ : SimpleGraph (Fin 2)) 1 1 s₀ a₀
      (mdp5.betaHopTDSubroutine K₂ σ τ 1 0 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
        w) i) (extendSub (hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i) s₀ s)
      (fun k ↦ uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) k
        (extendSub (hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i) s₀ s)) i =
      fun _ ↦ -(2 * τ * Real.log 2) := by
    ext b
    rw [hagg, mwExpectedQ_def, ← Finset.sum_mul,
      sum_otherTypeDist (fun k ↦ (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) k
        (extendSub (hopNhd (⊤ : SimpleGraph (Fin 2)) 1 i) s₀ s)).isProbDist_toProbDist) i,
      one_mul]
  rw [hmw, gibbsPMF_const]
  rfl

private lemma mdp5_valueFn_uniform_eq_optValue {τ : ℝ} (hτ : 0 ≤ τ) :
    let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
    mdp5.valueFn τ ζ = mdp5.optValue τ ∧
      mdp5.valueFn τ ζ = mdp5.softBellman τ (mdp5.valueFn τ ζ) := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  let v : State5 → ℝ := fun _ ↦ (10 / 9 : ℝ) + (20 / 9 : ℝ) * τ * Real.log 2
  have hv_eq : mdp5.valueFn τ ζ = v := by
    ext s
    rw [mdp5.valueFn_eq_avg_localValueFn τ ζ s, Fin.sum_univ_two,
      mdp5_localValueFn_of_uniform 0 ζ (fun _ ↦ rfl) τ,
      mdp5_localValueFn_of_uniform 1 ζ (fun _ ↦ rfl) τ, Fintype.card_fin]
    dsimp only [v]
    ring
  have heval_le : ∀ (s : State5) (π : ∀ i : Fin 2, PMF Bool),
      mdp5.policyStepEval τ v s π ≤ v s := fun s π ↦ by
    rw [mdp5.policyStepEval_def]
    have hterm : ∀ a : Action5,
        mdp5.globalReward s a +
            mdp5.γ * ∑ s' : State5, (mdp5.globalTrans s a s').toReal * v s' =
          1 + (1 / 10 : ℝ) * ((10 / 9 : ℝ) + (20 / 9 : ℝ) * τ * Real.log 2) := fun a ↦ by
      have hgr : mdp5.globalReward s a = 1 := by
        rw [NetworkMDP.globalReward_def, Fin.sum_univ_two, Fintype.card_fin]
        dsimp only [mdp5]
        norm_num
      have htr : ∑ s' : State5, (mdp5.globalTrans s a s').toReal * v s' =
          10 / 9 + (20 / 9 : ℝ) * τ * Real.log 2 := by
        dsimp only [v]
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hgr, htr]
      dsimp only [mdp5]
    simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hent : ∑ i : Fin 2, pmfShannonEntropyReal (π i) ≤ 2 * Real.log 2 := by
      rw [Fin.sum_univ_two]
      have h0 : pmfShannonEntropyReal (π 0) ≤ Real.log 2 := by
        simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (π 0)
      have h1 : pmfShannonEntropyReal (π 1) ≤ Real.log 2 := by
        simpa [Fintype.card_bool] using pmfShannonEntropyReal_le_log_card (π 1)
      linarith
    have hm : τ * ∑ i : Fin 2, pmfShannonEntropyReal (π i) ≤ τ * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hent hτ
    dsimp only [v]
    linarith
  have heval_att : ∀ s : State5, mdp5.policyStepEval τ v s (fun i ↦ ζ i s) = v s := fun s ↦ by
    rw [mdp5.policyStepEval_policy, mdp5.globalRegReward_def]
    have hr : ∑ a : Action5, (jointPolicyDist ζ s a).toReal * mdp5.globalReward s a = 1 := by
      have hgr : ∀ a : Action5, mdp5.globalReward s a = 1 := fun a ↦ by
        rw [NetworkMDP.globalReward_def, Fin.sum_univ_two, Fintype.card_fin]
        dsimp only [mdp5]
        norm_num
      simp_rw [hgr, mul_one, PMF.sum_toReal_eq_one]
    have hent : pmfShannonEntropyReal (jointPolicyDist ζ s) = 2 * Real.log 2 := by
      rw [jointPolicyDist_def, pmfShannonEntropyReal_prodPMF, Fin.sum_univ_two]
      change pmfShannonEntropyReal (PMF.uniformFintype Bool) +
        pmfShannonEntropyReal (PMF.uniformFintype Bool) = _
      rw [pmfShannonEntropyReal_uniform_bool]
      ring
    have htr : ∑ s' : State5, (mdp5.inducedTrans ζ s s').toReal * v s' =
        10 / 9 + (20 / 9 : ℝ) * τ * Real.log 2 := by
      dsimp only [v]
      rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hr, hent, htr]
    dsimp only [mdp5, v]
    ring
  have hfix : mdp5.softBellman τ v = v := by
    ext s
    refine le_antisymm ?_ ?_
    · rw [mdp5.softBellman_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨π, rfl⟩
      exact heval_le s π
    · rw [← heval_att s]
      exact mdp5.policyStepEval_le_softBellman τ v s (fun i ↦ ζ i s)
  have hopt : v = mdp5.optValue τ := mdp5.optValue_unique τ hfix
  exact ⟨hv_eq.trans hopt, by rw [hv_eq, hfix]⟩

/-- **Counterexample 5** (,
`\eqref{eq:sample_complexity}`, `0-main.tex` lines 635–639 and 1020): on `mdp5` (`G = ⊤` on
`Fin 2`, $\bar{r} = 1$, $\gamma = 1 / 10$, `cBound = 1 / 4`, $\tau = 2000$, $\delta = 1 / 2$),
every assumption of `cor_convergence_with_localized_td_logb` holds, yet for every `K₂` and
every $\varepsilon > 0$, taking `κ = 1, β = 1, p_max = 0, M_epochs = 1, T = 0` uses total
sample budget $M(T + 1) = 1$ while achieving $0 \le \varepsilon$ optimality error with
probability $1 \ge 1 - \delta$. Consequently, no $\Omega(\cdot)$ lower bound of the form claimed
by $\Theta(\cdot)$ in `\eqref{eq:sample_complexity}` can hold as $\varepsilon \to 0^+$. -/
theorem counterexample_cor_sample_complexity_lower_bound :
    ∃ (G : SimpleGraph (Fin 2))
      (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
      (cBound τ δ : ℝ)
      (ρ : PMF (JointState (fun _ : Fin 2 ↦ Bool)))
      (s₀ : JointState (fun _ : Fin 2 ↦ Bool))
      (a₀ : JointAction (fun _ : Fin 2 ↦ Bool)),
      G.Connected ∧ HasExplorativeBasePolicy M ∧
      0 < M.rBar ∧ M.γ < 4 / 5 ∧ 0 < cBound ∧ cBound < 1 / 2 ∧
      (∀ i : Fin 2, ∑ j : Fin 2, M.transTVMat i j ≤ cBound) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, M.transTVMat i j ≤ cBound) ∧
      40 * nuPrimeRep M.rBar M.γ * (actionMax (fun _ : Fin 2 ↦ Bool) : ℝ) ^ 2 *
        Real.exp 1 < τ ∧
      0 < δ ∧ δ < 1 ∧
      let ν' := nuPrimeRep M.rBar M.γ
      let μ := muLPI M.rBar M.γ (actionMax (fun _ : Fin 2 ↦ Bool)) τ cBound
      let σ_tilde := 2 * ν' / ((Fintype.card (Fin 2) : ℝ) * τ)
      (∀ K₂ : ℝ, ∀ {ε : ℝ}, 0 < ε →
        ∃ κ β p_max M_epochs T : ℕ,
          1 ≤ κ ∧ κ ≤ β ∧ 1 ≤ M_epochs ∧
          (M_epochs : ℝ) * ((T : ℝ) + 1) = 1 ∧
          1 - δ ≤ (M.lpiTracePMF ρ (M.betaHopTDSubroutine K₂ σ_tilde τ)
              β κ s₀ a₀ τ (1 / τ) p_max T M_epochs).toMeasure.real
            {tr : EpochTraces (fun _ ↦ Bool) (fun _ ↦ Bool) T M_epochs |
              let ζ_M := lpiPolicy G (M.betaHopTDSubroutine K₂ σ_tilde τ)
                β κ s₀ a₀ τ (1 / τ) p_max T M_epochs tr
              IsKappaHopPolicy G κ ζ_M ∧
                IsPolicySigmaRegular σ_tilde ζ_M ∧
                IsQDecay G ν' μ (fun j u b ↦ M.localQFn j τ ζ_M u b) ∧
                ‖M.valueFn τ ζ_M - M.optValue τ‖ ≤ ε ∧
                ∀ ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool),
                  M.objective ρ τ ζ - M.objective ρ τ ζ_M ≤ ε}) ∧
      (∀ c_lo : ℝ, 0 < c_lo → ∀ ε₀ : ℝ, 0 < ε₀ →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ≤ ε₀ ∧
          (1 : ℝ) < c_lo *
            (((maxNhdSize G 1 : ℝ) ^ 2 * Real.log (1 / ε) *
              (Real.log ((maxNhdSize G 1 : ℝ) / (ε * M.xiMix σ_tilde 1))) ^ 2) /
              (ε ^ 2 * (M.xiMix σ_tilde 1) ^ 2)) ∧
          (1 : ℝ) < c_lo *
            (((maxNhdSize G 1 : ℝ) ^ 2 * Real.log (1 / ε) *
              Real.log ((maxNhdSize G 1 : ℝ) * Real.log (1 / ε))) /
              (ε ^ 2 * (M.xiMix σ_tilde 1) ^ 2))) := by
  have hMC : HasExplorativeBasePolicy mdp5 :=
    hasExplorativeBasePolicy_of_uniform_trans mdp5 fun _ _ _ ↦ rfl
  have hν'_eq : nuPrimeRep mdp5.rBar mdp5.γ = 39 / 35 := by
    rw [nuPrimeRep_def]
    dsimp only [mdp5]
    norm_num
  have hτ_lt : 40 * nuPrimeRep mdp5.rBar mdp5.γ *
      (actionMax (fun _ : Fin 2 ↦ Bool) : ℝ) ^ 2 * Real.exp 1 < 2000 := by
    rw [hν'_eq, mdp5_actionMax]
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have hcrow : ∀ i : Fin 2, ∑ j : Fin 2, mdp5.transTVMat i j ≤ (1 / 4 : ℝ) := fun i ↦ by
    simp only [mdp5_transTVMat_zero, Finset.sum_const_zero]
    norm_num
  have hccol : ∀ j : Fin 2, ∑ i : Fin 2, mdp5.transTVMat i j ≤ (1 / 4 : ℝ) := fun j ↦ by
    simp only [mdp5_transTVMat_zero, Finset.sum_const_zero]
    norm_num
  let ρ : PMF State5 := PMF.uniformFintype State5
  let s₀ : State5 := fun _ ↦ false
  let a₀ : Action5 := fun _ ↦ false
  refine ⟨⊤, mdp5, 1 / 4, 2000, 1 / 2, ρ, s₀, a₀, connected_top_fin2, hMC,
    by dsimp only [mdp5]; norm_num, by dsimp only [mdp5]; norm_num, by norm_num, by norm_num,
    hcrow, hccol, hτ_lt, by norm_num, by norm_num, ?_, ?_⟩
  · dsimp only
    set ν' : ℝ := nuPrimeRep mdp5.rBar mdp5.γ
    set μ : ℝ := muLPI mdp5.rBar mdp5.γ (actionMax (fun _ : Fin 2 ↦ Bool)) 2000 (1 / 4)
    set σ_tilde : ℝ := 2 * ν' / ((Fintype.card (Fin 2) : ℝ) * 2000)
    have hν'_pos : 0 < ν' := by rw [hν'_eq]; norm_num
    have hden_pos : 0 < 40 * ν' * (actionMax (fun _ : Fin 2 ↦ Bool) : ℝ) ^ 2 * Real.exp 1 := by
      have hact : (0 : ℝ) < (actionMax (fun _ : Fin 2 ↦ Bool) : ℝ) := by
        rw [mdp5_actionMax]
        norm_num
      positivity
    have hμ_pos : 0 < μ := by
      dsimp only [μ]
      rw [muLPI_def]
      exact lt_min (Real.logb_pos one_lt_two ((one_lt_div hden_pos).mpr hτ_lt))
        (Real.logb_pos one_lt_two (by norm_num))
    have hσ_nn : 0 ≤ σ_tilde := by positivity
    obtain ⟨hv_opt, hv_fix⟩ := mdp5_valueFn_uniform_eq_optValue (τ := 2000) (by norm_num)
    intro K₂ ε hε
    refine ⟨1, 1, 0, 1, 0, le_rfl, le_rfl, le_rfl, by norm_num, ?_⟩
    have huniv : {tr : EpochTraces (fun _ ↦ Bool) (fun _ ↦ Bool) 0 1 |
        let ζ_M := lpiPolicy (⊤ : SimpleGraph (Fin 2))
          (mdp5.betaHopTDSubroutine K₂ σ_tilde 2000) 1 1 s₀ a₀ 2000 (1 / 2000) 0 0 1 tr
        IsKappaHopPolicy (⊤ : SimpleGraph (Fin 2)) 1 ζ_M ∧
          IsPolicySigmaRegular σ_tilde ζ_M ∧
          IsQDecay (⊤ : SimpleGraph (Fin 2)) ν' μ (fun j u b ↦ mdp5.localQFn j 2000 ζ_M u b) ∧
          ‖mdp5.valueFn 2000 ζ_M - mdp5.optValue 2000‖ ≤ ε ∧
          ∀ ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool),
            mdp5.objective ρ 2000 ζ - mdp5.objective ρ 2000 ζ_M ≤ ε} = Set.univ := by
      ext tr
      refine iff_of_true ?_ trivial
      simp only [Set.mem_ofPred_eq]
      rw [mdp5_lpiPolicy_one_eq_uniform K₂ σ_tilde 2000 (by norm_num) s₀ a₀ tr]
      refine ⟨isKappaHopPolicy_uniformPolicy _ 1, uniformPolicy_isPolicySigmaRegular _ _ hσ_nn,
        mdp5_isQDecay_uniform 2000 hν'_pos hμ_pos, ?_, ?_⟩
      · rw [hv_opt, sub_self, norm_zero]
        exact hε.le
      · intro ζ
        have hobj := mdp5.objective_le_of_eq_softBellman ρ 2000 hv_fix ζ
        linarith only [hobj, hε]
    rw [huniv]
    have hmeas1 : (mdp5.lpiTracePMF ρ (mdp5.betaHopTDSubroutine K₂ σ_tilde 2000) 1 1 s₀ a₀ 2000
        (1 / 2000) 0 0 1).toMeasure.real Set.univ = 1 := by
      simp [measureReal_def]
    rw [hmeas1]
    norm_num
  · set ν' : ℝ := nuPrimeRep mdp5.rBar mdp5.γ
    set σ_tilde : ℝ := 2 * ν' / ((Fintype.card (Fin 2) : ℝ) * 2000)
    have hσ_nn : 0 ≤ σ_tilde := by positivity
    obtain ⟨hξ_pos, hξ_le4⟩ := mdp5_xiMix_bounds hσ_nn 1
    set ξ : ℝ := mdp5.xiMix σ_tilde 1
    have hξ_le1 : ξ ≤ 1 := hξ_le4.trans (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    intro c_lo hc_lo ε₀ hε₀
    set N : ℕ := max (max 8 (Nat.ceil (1 / ε₀) + 1)) (Nat.ceil (1 / (c_lo * (Real.log 2) ^ 3)) + 2)
    have hN8 : 8 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set ε : ℝ := 1 / (N : ℝ)
    have hε_pos : 0 < ε := one_div_pos.mpr hN_pos
    have hε_le_half : ε ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hN_pos two_pos]
      have hN8r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      linarith
    have hε_le_ε₀ : ε ≤ ε₀ := by
      have hc : 1 / ε₀ ≤ (Nat.ceil (1 / ε₀) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (1 / ε₀) ≤ N :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hinv : 1 / ε₀ ≤ (N : ℝ) := hc.trans (by exact_mod_cast hle)
      have hmul := mul_le_mul_of_nonneg_left hinv hε₀.le
      rw [mul_one_div_cancel hε₀.ne'] at hmul
      exact (div_le_iff₀ hN_pos).mpr hmul
    have hinvε_eq : 1 / ε = (N : ℝ) := one_div_one_div (N : ℝ)
    have hf_ge1 : (1 : ℝ) ≤ (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) :=
      Nat.one_le_cast.mpr (maxNhdSize_pos _ _)
    have hN8r : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    have hlog_invε_gt2 : 2 < Real.log (1 / ε) := by
      have h8eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have hle : Real.log (8 : ℝ) ≤ Real.log (1 / ε) :=
        Real.log_le_log (by norm_num) (by rw [hinvε_eq]; exact hN8r)
      linarith
    have hlog_invε_ge : Real.log 2 ≤ Real.log (1 / ε) := hlog2_lt1.le.trans (by linarith)
    have harg1 : 2 ≤ (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ) := by
      rw [le_div_iff₀ (mul_pos hε_pos hξ_pos)]
      have h1 : ε * ξ ≤ ε := mul_le_of_le_one_right hε_pos.le hξ_le1
      have h2 : 2 * ε ≤ 1 := by linarith only [hε_le_half]
      linarith only [h1, h2, hf_ge1]
    have hlog1_ge : Real.log 2 ≤
        Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ)) :=
      Real.log_le_log two_pos harg1
    have harg2 : 2 ≤ (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε) := by
      have h1 : 1 * (2 : ℝ) ≤ (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε) :=
        mul_le_mul hf_ge1 hlog_invε_gt2.le (by norm_num) (by positivity)
      linarith
    have hlog2_ge : Real.log 2 ≤
        Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε)) :=
      Real.log_le_log two_pos harg2
    have hinv_den : (N : ℝ) ≤ 1 / (ε ^ 2 * ξ ^ 2) := by
      have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN8r]
      have h1 : (N : ℝ) ^ 2 = 1 / ε ^ 2 := by
        dsimp only [ε]
        field_simp [hN_pos.ne']
      have hξ2_le : ε ^ 2 * ξ ^ 2 ≤ ε ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg ε) (pow_le_one₀ hξ_pos.le hξ_le1)
      have h2 : 1 / ε ^ 2 ≤ 1 / (ε ^ 2 * ξ ^ 2) :=
        one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hε_pos) (sq_pos_of_pos hξ_pos)) hξ2_le
      linarith only [hN_sq, h1, h2]
    have hcN : 1 < c_lo * (Real.log 2) ^ 3 * (N : ℝ) := by
      have hcl3 : 0 < c_lo * (Real.log 2) ^ 3 := by positivity
      have hc : 1 / (c_lo * (Real.log 2) ^ 3) ≤
          (Nat.ceil (1 / (c_lo * (Real.log 2) ^ 3)) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (1 / (c_lo * (Real.log 2) ^ 3)) : ℝ) < (N : ℝ) := by
        have hle : Nat.ceil (1 / (c_lo * (Real.log 2) ^ 3)) + 1 < N :=
          lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        exact_mod_cast lt_trans (Nat.lt_succ_self _) hle
      have h1 : 1 / (c_lo * (Real.log 2) ^ 3) < (N : ℝ) := hc.trans_lt hlt
      exact (div_lt_iff₀ hcl3).mp h1 |>.trans_eq (by ring)
    have hf2_ge1 : (1 : ℝ) ≤ (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 :=
      one_le_pow₀ hf_ge1
    refine ⟨ε, hε_pos, hε_le_half, hε_le_ε₀, ?_, ?_⟩
    · have hsq : (Real.log 2) ^ 2 ≤
          (Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ))) ^ 2 :=
        pow_le_pow_left₀ hlog2_pos.le hlog1_ge 2
      have hprod : 1 * Real.log 2 * (Real.log 2) ^ 2 * (N : ℝ) ≤
          (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            (Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ))) ^ 2 *
            (1 / (ε ^ 2 * ξ ^ 2)) := by
        gcongr
      have hrew : (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            (Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ))) ^ 2 /
            (ε ^ 2 * ξ ^ 2) =
          (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            (Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) / (ε * ξ))) ^ 2 *
            (1 / (ε ^ 2 * ξ ^ 2)) := div_eq_mul_one_div _ _
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hprod hc_lo.le
      linarith only [hcN, hmul]
    · have hlog3_le2 : (Real.log 2) ^ 3 ≤ (Real.log 2) ^ 2 := by
        nlinarith only [sq_nonneg (Real.log 2), hlog2_pos, hlog2_lt1]
      have hlog_invε_nn : 0 ≤ Real.log (1 / ε) := hlog2_pos.le.trans hlog_invε_ge
      have hlog2_ge_nn :
          0 ≤ Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε)) :=
        hlog2_pos.le.trans hlog2_ge
      have hprod : 1 * Real.log 2 * Real.log 2 * (N : ℝ) ≤
          (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε)) *
            (1 / (ε ^ 2 * ξ ^ 2)) := by
        gcongr
      have hrew : (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε)) /
            (ε ^ 2 * ξ ^ 2) =
          (maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) ^ 2 * Real.log (1 / ε) *
            Real.log ((maxNhdSize (⊤ : SimpleGraph (Fin 2)) 1 : ℝ) * Real.log (1 / ε)) *
            (1 / (ε ^ 2 * ξ ^ 2)) := div_eq_mul_one_div _ _
      rw [hrew]
      have hcN2 : c_lo * (Real.log 2) ^ 3 * (N : ℝ) ≤ c_lo * (Real.log 2) ^ 2 * (N : ℝ) := by
        have h1 : (Real.log 2) ^ 3 * (N : ℝ) ≤ (Real.log 2) ^ 2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hlog3_le2 hN_pos.le
        have h2 := mul_le_mul_of_nonneg_left h1 hc_lo.le
        linarith only [h2]
      have hmul := mul_le_mul_of_nonneg_left hprod hc_lo.le
      linarith only [hcN, hcN2, hmul]

end Counterexample4cAnd5

end Papers.arxiv_2211_17116
