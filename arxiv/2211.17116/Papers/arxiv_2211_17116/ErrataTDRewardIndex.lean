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

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexample 4a: Unedited Effective-Reward Index in `alg:beta-hop-TD-0`

Constructs a genuine 2-agent Boolean `NetworkMDP` (`mdp4a`) on `G = ⊤` satisfying every standing
assumption of  (`0-main.tex:693-699`), including
`HasExplorativeBasePolicy`, `IsPolicySigmaRegular`, `IsKappaHopPolicy`, and `IsQDecay`, and proves
that the unedited TD(0) update `uneditedBetaHopTD` from Line 4 of
(`0-main.tex:665`, indexing $\hat{r}_i(t)$ instead of $\hat{r}_i(t - 1)$) converges in $L^2$ to a
shifted value $u_* - 2\tau\log 2$ at bias $1/2 > 2/9 = \frac{2\nu'}{1-\gamma}(\beta + 1)^{-\mu}$
at the false-state action pair, refuting  for arbitrary
step-size horizon `K₂ ≥ 1` and threshold `T_eval : ℕ`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_17116.counterexample_alg_beta_hop_td_reward_index`: Counterexample 4a.
-/

public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

section Counterexample4a

private noncomputable def mdp4a :
    NetworkMDP (Fin 2) (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) where
  trans _ _ _ := PMF.uniformFintype Bool
  trans_local _ _ _ _ _ := rfl
  reward i b _ := if i = 0 ∧ b = true then 1 else 0
  rBar := 1
  reward_nonneg i b _ := by by_cases h : i = 0 ∧ b = true <;> simp [h]
  reward_le i b _ := by by_cases h : i = 0 ∧ b = true <;> simp [h]
  γ := 1 / 10
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def fin2FunEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private abbrev State4a := JointState (fun _ : Fin 2 ↦ Bool)
private abbrev Action4a := JointAction (fun _ : Fin 2 ↦ Bool)
private abbrev Z4a := State4a × Action4a
private abbrev BHLoc4a :=
  BetaHopState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 9 0 ×
    BetaHopAction (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 9 0

private lemma mem_hopNhd_top_fin2_nine (i j : Fin 2) :
    j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 9 i := by
  rw [mem_hopNhd]
  refine (SimpleGraph.edist_le_one_iff_adj_or_eq (G := (⊤ : SimpleGraph (Fin 2)))).mpr ?_
    |>.trans (by norm_num)
  by_cases hij : i = j
  · exact Or.inr hij
  · exact Or.inl hij

private def proj4a (z : Z4a) : BHLoc4a :=
  betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 9 0 z

private def lift4a (z : BHLoc4a) : Z4a :=
  (fun j ↦ z.1 ⟨j, mem_hopNhd_top_fin2_nine 0 j⟩,
    fun j ↦ z.2 ⟨j, mem_hopNhd_top_fin2_nine 0 j⟩)

private def projEquiv4a : Z4a ≃ BHLoc4a where
  toFun := proj4a
  invFun := lift4a
  left_inv z := by
    ext j
    · exact congrFun (congrArg Prod.fst (betaHopProj_apply (⊤ : SimpleGraph (Fin 2))
        (fun _ ↦ Bool) (fun _ ↦ Bool) 9 0 z.1 z.2)) ⟨j, mem_hopNhd_top_fin2_nine 0 j⟩
    · exact congrFun (congrArg Prod.snd (betaHopProj_apply (⊤ : SimpleGraph (Fin 2))
        (fun _ ↦ Bool) (fun _ ↦ Bool) 9 0 z.1 z.2)) ⟨j, mem_hopNhd_top_fin2_nine 0 j⟩
  right_inv z := by
    rw [proj4a, betaHopProj_apply]
    ext ⟨j, hj⟩ <;> rfl

private lemma natCard_BHLoc4a : Nat.card BHLoc4a = 16 := by
  rw [Nat.card_congr projEquiv4a.symm, Nat.card_eq_fintype_card]
  change Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16
  simp

private lemma mdp4a_localValueFn_zero :
    mdp4a.localValueFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) =
      fun s ↦ (if s 0 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2 := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  let v : State4a → ℝ := fun s ↦ (if s 0 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp4a.inducedTrans ζ))
    (unitStepR (mdp4a.localRegReward 0 1 ζ)) mdp4a.γ_nonneg mdp4a.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp4a.localRegReward 0 1 ζ s =
      (if s 0 then (1 : ℝ) else 0) + 2 * Real.log 2 := by
    rw [NetworkMDP.localRegReward_def]
    dsimp only [ζ]
    simp only [Fintype.sum_bool, uniformPolicy_apply, toReal_uniformFintype_bool,
      pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    dsimp only [mdp4a]
    cases s 0 <;> simp
    ring
  have hind : ∀ s' : State4a, (mdp4a.inducedTrans ζ s s').toReal = 1 / 4 := fun s' ↦ by
    rw [mdp4a.inducedTrans_eq_prodPMF, toReal_prodPMF_apply, Fin.prod_univ_two]
    have hloc : ∀ i : Fin 2, (mdp4a.inducedLocalTrans ζ i s (s' i)).toReal = 1 / 2 := fun i ↦ by
      rw [mdp4a.inducedLocalTrans_apply]
      dsimp only [ζ]
      simp only [Fintype.sum_bool, uniformPolicy_apply, toReal_uniformFintype_bool]
      dsimp only [mdp4a]
      simp only [toReal_uniformFintype_bool]
      ring
    rw [hloc 0, hloc 1]
    norm_num
  have hexp : (∑ s' : State4a, (mdp4a.inducedTrans ζ s s').toReal * v s') =
      1 / 2 + 1 / 18 + (20 / 9) * Real.log 2 := by
    simp_rw [hind]
    have heq : (∑ s' : State4a, (1 / 4 : ℝ) * v s') =
        ∑ p : Bool × Bool, (1 / 4 : ℝ) *
          ((if p.1 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2) :=
      Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun s' ↦ by
        dsimp only [fin2FunEquiv, v]
        rfl
    rw [heq, Fintype.sum_prod_type]
    simp
    ring
  rw [hreg, hexp]
  dsimp only [mdp4a, v]
  cases s 0 <;> simp <;> ring

private lemma mdp4a_localQFn_zero (s : State4a) (a : Action4a) :
    mdp4a.localQFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a =
      (if s 0 then (1 : ℝ) else 0) + 1 / 18 + (2 / 9) * Real.log 2 := by
  rw [NetworkMDP.localQFn_def, mdp4a_localValueFn_zero]
  have htr : ∀ s' : State4a, (mdp4a.globalTrans s a s').toReal = 1 / 4 := fun s' ↦ by
    rw [mdp4a.toReal_globalTrans_apply, Fin.prod_univ_two]
    dsimp only [mdp4a]
    simp
    norm_num
  have hexp : (∑ s' : State4a, (mdp4a.globalTrans s a s').toReal *
        ((if s' 0 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2)) =
      1 / 2 + 1 / 18 + (20 / 9) * Real.log 2 := by
    simp_rw [htr]
    have heq : (∑ s' : State4a, (1 / 4 : ℝ) *
          ((if s' 0 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2)) =
        ∑ p : Bool × Bool, (1 / 4 : ℝ) *
          ((if p.1 then (1 : ℝ) else 0) + 1 / 18 + (20 / 9) * Real.log 2) :=
      Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun s' ↦ by
        dsimp only [fin2FunEquiv]
        rfl
    rw [heq, Fintype.sum_prod_type]
    simp
    ring
  rw [hexp]
  dsimp only [mdp4a]
  cases s 0 <;> simp <;> ring

private lemma mdp4a_localValueFn_one :
    mdp4a.localValueFn 1 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) =
      fun _ ↦ (20 / 9) * Real.log 2 := by
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp4a.inducedTrans ζ))
    (unitStepR (mdp4a.localRegReward 1 1 ζ)) mdp4a.γ_nonneg mdp4a.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp4a.localRegReward 1 1 ζ s = 2 * Real.log 2 := by
    rw [NetworkMDP.localRegReward_def]
    dsimp only [ζ]
    simp only [Fintype.sum_bool, uniformPolicy_apply, toReal_uniformFintype_bool,
      pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    dsimp only [mdp4a]
    simp
  rw [hreg, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  dsimp only [mdp4a]
  ring

private lemma mdp4a_localQFn_one (s : State4a) (a : Action4a) :
    mdp4a.localQFn 1 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a =
      (2 / 9) * Real.log 2 := by
  rw [NetworkMDP.localQFn_def, mdp4a_localValueFn_one, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul]
  dsimp only [mdp4a]
  simp
  ring

private lemma mdp4a_isQDecay :
    IsQDecay (⊤ : SimpleGraph (Fin 2)) 1 1
      (fun r s a ↦
        mdp4a.localQFn r 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a) := by
  let Q := fun (r : Fin 2) (s : State4a) (a : Action4a) ↦
    mdp4a.localQFn r 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a
  have hle : ∀ i j : Fin 2, qInterMat Q i j ≤ if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    by_cases hij : i = 0 ∧ j = 0
    · simp only [hij, and_self, ↓reduceIte]
      rcases hij with ⟨rfl, rfl⟩
      refine qInterMat_le_of_forall Q 0 0 zero_le_one fun s s' a a' _ ↦ ?_
      dsimp only [Q]
      rw [mdp4a_localQFn_zero, mdp4a_localQFn_zero]
      cases s 0 <;> cases s' 0 <;> simp
    · simp only [hij, ↓reduceIte]
      refine qInterMat_le_of_forall Q i j le_rfl fun s s' a a' heq ↦ ?_
      dsimp only [Q]
      fin_cases i
      · have hj0 : j ≠ 0 := fun h ↦ hij ⟨rfl, h⟩
        have hs0 : s 0 = s' 0 := (heq 0 hj0.symm).1
        change |mdp4a.localQFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a -
            mdp4a.localQFn 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s' a'| ≤ 0
        rw [mdp4a_localQFn_zero, mdp4a_localQFn_zero, hs0, sub_self, abs_zero]
      · change |mdp4a.localQFn 1 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s a -
            mdp4a.localQFn 1 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) s' a'| ≤ 0
        rw [mdp4a_localQFn_one, mdp4a_localQFn_one, sub_self, abs_zero]
  have hterm : ∀ i j : Fin 2,
      qInterMat Q i j * (((⊤ : SimpleGraph (Fin 2)).dist i j : ℝ) + 1) ^ (1 : ℝ) ≤
        if i = 0 ∧ j = 0 then 1 else 0 := fun i j ↦ by
    rw [Real.rpow_one]
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      rw [SimpleGraph.dist_self]
      simpa using hle 0 0
    · have h0 : qInterMat Q i j = 0 :=
        le_antisymm (by simpa [hij] using hle i j) (qInterMat_nonneg Q i j)
      simp [hij, h0]
  refine ⟨zero_le_one, zero_lt_one, qInterMat_nonneg Q,
    fun i j hnr ↦ absurd (connected_top_fin2.preconnected i j) hnr, fun i ↦ ?_, fun j ↦ ?_⟩
  · calc ∑ j : Fin 2, qInterMat Q i j * (((⊤ : SimpleGraph (Fin 2)).dist i j : ℝ) + 1) ^ (1 : ℝ)
        ≤ ∑ j : Fin 2, (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ ↦ hterm i j
      _ ≤ 1 := by
          rw [Fin.sum_univ_two]
          fin_cases i <;> norm_num
  · calc ∑ i : Fin 2, qInterMat Q i j * (((⊤ : SimpleGraph (Fin 2)).dist i j : ℝ) + 1) ^ (1 : ℝ)
        ≤ ∑ i : Fin 2, (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ ↦ hterm i j
      _ ≤ 1 := by
          rw [Fin.sum_univ_two]
          fin_cases j <;> norm_num

private lemma mdp4a_tdEffReward (z_loc : BHLoc4a) :
    mdp4a.tdEffReward 9 0 1 (uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)) z_loc =
      (if z_loc.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 9 0⟩ then (1 : ℝ) else 0) +
        2 * Real.log 2 := by
  rw [mdp4a.tdEffReward_def, betaHopLocPolicy_def]
  have hloc : uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) 0
      (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 9 0 z_loc.1) =
      PMF.uniformFintype Bool := rfl
  rw [hloc, pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
  dsimp only [mdp4a]
  cases z_loc.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 9 0⟩ <;> simp

private lemma mdp4a_tdEffRewardBound_one :
    mdp4a.tdEffRewardBound 1 = 1 + 2 * Real.log 2 := by
  rw [mdp4a.tdEffRewardBound_def]
  have hact : actionMax (fun _ : Fin 2 ↦ Bool) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [actionMax_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp
    · have h := card_le_actionMax (V := Fin 2) (fun _ ↦ Bool) 0
      rwa [Fintype.card_bool] at h
  rw [hact]
  dsimp only [mdp4a]
  simp

private lemma mdp4a_xiMix_bounds : 0 < mdp4a.xiMix 1 9 ∧ mdp4a.xiMix 1 9 ≤ 1 / 16 := by
  classical
  have hMC : HasExplorativeBasePolicy mdp4a :=
    hasExplorativeBasePolicy_of_uniform_trans mdp4a fun _ _ _ ↦ rfl
  refine ⟨mdp4a.xiMix_pos hMC zero_le_one 9, ?_⟩
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  have hζ : IsPolicySigmaRegular 1 ζ := uniformPolicy_isPolicySigmaRegular _ _ zero_le_one
  have hδ : 0 < (Real.exp ((Fintype.card (Fin 2) : ℝ) * 1) *
      ∏ i : Fin 2, (Fintype.card Bool : ℝ))⁻¹ :=
    inv_exp_card_mul_prod_card_pos (fun _ : Fin 2 ↦ Bool) 1
  have hpi : ζ ∈ PiDelta (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 2 ↦ Bool) _ :=
    mem_piDelta_of_isPolicySigmaRegular hζ
  have hsum : ∑ z : BHLoc4a, mdp4a.betaHopMarginalDist ζ 9 0 z = 1 :=
    (mdp4a.betaHopMarginalDist_isProbDist hMC hδ hpi 9 0).sum_eq_one
  have hex : ∃ z : BHLoc4a, mdp4a.betaHopMarginalDist ζ 9 0 z ≤ 1 / 16 := by
    by_contra hnot
    push Not at hnot
    have hgt : 1 < ∑ z : BHLoc4a, mdp4a.betaHopMarginalDist ζ 9 0 z := by
      calc (1 : ℝ) = ∑ _z : BHLoc4a, (1 / 16 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, natCard_BHLoc4a]
            norm_num
        _ < ∑ z : BHLoc4a, mdp4a.betaHopMarginalDist ζ 9 0 z :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hnot z
    linarith
  obtain ⟨z, hz⟩ := hex
  exact (mdp4a.xiMix_le_betaHopMarginalDist hζ 9 0 z).trans hz

private lemma extendPrefixTraj_of_le {V : Type*} {S A : V → Type*} (T : ℕ)
    (w : Fin (T + 1) → JointState S × JointAction A) {t : ℕ} (ht : t ≤ T) :
    extendPrefixTraj T w t = w ⟨t, Nat.lt_succ_of_le ht⟩ := by
  rw [extendPrefixTraj_def]
  exact dite_eq_left (Nat.lt_succ_of_le ht)

/-- **Counterexample 4a** (, `0-main.tex` line 665, and
, lines 693–699):
On the connected 2-agent Boolean `NetworkMDP` `mdp4a` on `G = ⊤` with $\bar{r} = 1$,
$\gamma = 1 / 10$, $\tau = 1$, $\sigma = 1$, $\beta = 9$, $\nu' = 1$, $\mu = 1$, $\delta = 1/2$,
uniform policy $\zeta$, and uniform initial distribution $\nu$, every standing assumption of
 holds (`HasExplorativeBasePolicy`,
`IsPolicySigmaRegular`, `IsKappaHopPolicy`, `IsQDecay`), yet for every `K₂ ≥ 1` and every
threshold `T_eval : ℕ`, there exists `T ≥ T_eval` such that running the unedited update
`uneditedBetaHopTD` (with $\hat{r}_i(t)$ instead of $\hat{r}_i(t - 1)$) achieves error
at most $\frac{2\nu'}{1 - \gamma}(\beta + 1)^{-\mu} = 2 / 9$ with probability strictly less than
$1 / 2 = 1 - \delta$. -/
theorem counterexample_alg_beta_hop_td_reward_index :
    ∃ (G : SimpleGraph (Fin 2))
      (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
      (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
      (β : ℕ) (ν' μ σ τ δ : ℝ)
      (ν : Measure (JointState (fun _ : Fin 2 ↦ Bool) × JointAction (fun _ : Fin 2 ↦ Bool))),
      G.Connected ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 < ν' ∧ 0 < δ ∧ δ < 1 ∧
      IsProbabilityMeasure ν ∧ HasExplorativeBasePolicy M ∧
      IsPolicySigmaRegular σ ζ ∧ IsKappaHopPolicy G β ζ ∧
      IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) ∧
      ∀ K₂ : ℝ, 1 ≤ K₂ → ∀ T_eval : ℕ, ∃ T : ℕ, T_eval ≤ T ∧
        (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
          {x : ℕ → JointState (fun _ : Fin 2 ↦ Bool) × JointAction (fun _ : Fin 2 ↦ Bool) |
            ∀ (i : Fin 2) (s : JointState (fun _ ↦ Bool)) (a : JointAction (fun _ ↦ Bool)),
              |M.localQFn i τ ζ s a -
                M.uneditedBetaHopTD β i τ ζ
                  (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
                  x T (betaHopProj G (fun _ ↦ Bool) (fun _ ↦ Bool) β i (s, a))| ≤
                (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} < 1 - δ := by
  classical
  let ζ := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  let q : PMF Z4a := PMF.uniformFintype Z4a
  have hMC : HasExplorativeBasePolicy mdp4a :=
    hasExplorativeBasePolicy_of_uniform_trans mdp4a fun _ _ _ ↦ rfl
  have hprob_ν : IsProbabilityMeasure q.toMeasure := PMF.toMeasure.isProbabilityMeasure q
  have hcardZ_nat : Fintype.card Z4a = 16 := by
    change Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16
    simp
  have hcardZ : (Fintype.card Z4a : ℝ) = 16 := by exact_mod_cast hcardZ_nat
  have hcardBH : (Fintype.card BHLoc4a : ℝ) = 16 := by
    rw [Fintype.card_eq_nat_card, natCard_BHLoc4a]
    norm_num
  have hq_val : ∀ z : Z4a, (q z).toReal = 1 / 16 := fun z ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardZ]
    norm_num
  have hR_const : ∀ z z' : Z4a,
      (((mdp4a.stateActionRowStochastic ζ).val z z' : ℝ≥0) : ℝ) = (q z').toReal := fun z z' ↦ by
    change (mdp4a.globalTrans z.1 z.2 z'.1).toReal * (jointPolicyDist ζ z'.1 z'.2).toReal =
      (q z').toReal
    rw [mdp4a.toReal_globalTrans_apply, Fin.prod_univ_two, toReal_jointPolicyDist_apply,
      Fin.prod_univ_two]
    dsimp only [mdp4a, ζ]
    simp only [uniformPolicy_apply, toReal_uniformFintype_bool]
    rw [hq_val z']
    norm_num
  refine ⟨⊤, mdp4a, ζ, 9, 1, 1, 1, 1, 1 / 2, q.toMeasure, connected_top_fin2, zero_le_one,
    zero_le_one, zero_lt_one, by norm_num, by norm_num, hprob_ν, hMC,
    uniformPolicy_isPolicySigmaRegular _ _ zero_le_one, isKappaHopPolicy_uniformPolicy _ 9,
    mdp4a_isQDecay, fun K₂ hK₂ T_eval ↦ ?_⟩
  obtain ⟨hξ_pos, hξ_le⟩ := mdp4a_xiMix_bounds
  set ξ : ℝ := mdp4a.xiMix 1 9
  set H : ℝ := 2 / ((1 - mdp4a.γ) * ξ)
  have hγ_eq : mdp4a.γ = 1 / 10 := rfl
  have h1mg : 1 - mdp4a.γ = 9 / 10 := by rw [hγ_eq]; norm_num
  have hH_lb : 320 / 9 ≤ H := by
    dsimp only [H]
    rw [h1mg, le_div_iff₀ (mul_pos (by norm_num) hξ_pos)]
    linarith
  have hH_pos : 0 < H := by linarith
  set u_star : ℝ := 5 / 9 + (20 / 9) * Real.log 2
  set h_star : ℝ := 1 / 2 + 2 * Real.log 2
  set B₀ : ℝ := mdp4a.tdEffRewardBound 1 / (1 - mdp4a.γ)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hB₀_eq : B₀ = 10 / 9 + (20 / 9) * Real.log 2 := by
    rw [show B₀ = mdp4a.tdEffRewardBound 1 / (1 - mdp4a.γ) from rfl, mdp4a_tdEffRewardBound_one,
      h1mg]
    ring
  have hu_nn : 0 ≤ u_star := by positivity
  have hu_le : u_star ≤ B₀ := by rw [hB₀_eq]; dsimp only [u_star]; linarith
  have hB₀_nn : 0 ≤ B₀ := hu_nn.trans hu_le
  set K_err : ℝ := (33 / 40) * B₀ ^ 2 + (1 / 16) * ((1 / 10) * B₀ + 1 / 2) ^ 2
  have hK_err_nn : 0 ≤ K_err := by positivity
  set A_const : ℝ := (1 + 4 * H) * B₀ ^ 2 + K_err * H ^ 2 + 4 * K₂ * B₀ ^ 2
  have hA_nn : 0 ≤ A_const := by positivity
  set k : ℕ := max (max (Nat.ceil (1024 * A_const) + 1) 1) T_eval
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_T : T_eval ≤ k * k := (le_max_right _ _).trans (Nat.le_mul_self k)
  set T : ℕ := k * k
  have hT1 : 1 ≤ T := Nat.mul_le_mul hk1 hk1
  refine ⟨T, hk_T, ?_⟩
  set t₀ : ℝ := betaHopTDThreshold (T : ℝ) K₂ H
  set α : ℕ → ℝ := betaHopTDStepSizeSeq K₂ H T
  have ht₀_ge : 4 * H ≤ t₀ := four_mul_le_betaHopTDThreshold (T : ℝ) K₂ H
  have ht₀_ge4 : 4 ≤ t₀ := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀_le : t₀ ≤ 4 * H + 4 * K₂ * (k : ℝ) := by
    rw [show t₀ = betaHopTDThreshold (T : ℝ) K₂ H from rfl, betaHopTDThreshold_def]
    refine max_le (by linarith [mul_nonneg (by positivity : 0 ≤ 4 * K₂) (Nat.cast_nonneg k)]) ?_
    have hlog := real_log_sq_nat_le hk1
    have h1 : 2 * K₂ * Real.log (T : ℝ) ≤ 2 * K₂ * (2 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [show 0 ≤ 4 * H by positivity]
  have hα_bds : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1 / 4 := fun j ↦ by
    dsimp only [α]
    rw [betaHopTDStepSizeSeq_def]
    refine ⟨div_nonneg hH_pos.le (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hα_01 : ∀ j : ℕ, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦
    ⟨(hα_bds j).1, (hα_bds j).2.trans (by norm_num)⟩
  have hα_lag : ∀ t : ℕ, 1 ≤ t → α (t - 1) ≤ 2 * α t := fun t ht ↦ by
    dsimp only [α]
    rw [betaHopTDStepSizeSeq_def, betaHopTDStepSizeSeq_def, Nat.cast_sub ht, Nat.cast_one]
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith [show (1 : ℝ) ≤ t from by exact_mod_cast ht])
      (by positivity)]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith only [hH_pos, ht₀_ge4, ht1]
  let Δ : ℕ → (Fin (T + 1) → Z4a) → BHLoc4a → ℝ := fun t w z ↦
    mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α (extendPrefixTraj T w) t z - u_star
  let e : ℕ → ℝ := fun t ↦ (1 / 16 : ℝ) * ∑ z : BHLoc4a, iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
  have hΔ_bd : ∀ t w z, |Δ t w z| ≤ B₀ := fun t w z ↦ by
    have h0 := mdp4a.uneditedBetaHopTDValueIter_nonneg zero_le_one ζ hα_01
      (extendPrefixTraj T w) t z
    have h1 := mdp4a.uneditedBetaHopTDValueIter_le zero_le_one ζ hα_01
      (extendPrefixTraj T w) t z
    dsimp only [Δ]
    exact abs_le.mpr ⟨by linarith only [h0, hu_le], by linarith only [h1, hu_nn]⟩
  have hΔ_sq_bd : ∀ t w z, (Δ t w z) ^ 2 ≤ B₀ ^ 2 := fun t w z ↦
    (sq_abs (Δ t w z)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd t w z) 2)
  have he_bd : ∀ t : ℕ, 1 ≤ t → e t ≤ B₀ ^ 2 := fun t _ ↦ by
    dsimp only [e]
    calc (1 / 16 : ℝ) * ∑ z : BHLoc4a, iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
        ≤ (1 / 16 : ℝ) * ∑ _z : BHLoc4a, B₀ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) (by norm_num)
          exact (iidPrefixExpect_le q fun w ↦ hΔ_sq_bd t w z).trans_eq (iidPrefixExpect_const q T _)
      _ = B₀ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardBH]; ring
  have hΔ_indep : ∀ (t : ℕ) (ht : t ≤ T) (m : Fin (T + 1)) (hm : t < m.val)
      (z : BHLoc4a) (w₁ w₂ : Fin (T + 1) → Z4a),
      (∀ s : Fin (T + 1), s ≠ m → w₁ s = w₂ s) → Δ t w₁ z = Δ t w₂ z := by
    intro t ht m hm z w₁ w₂ hww
    dsimp only [Δ]
    have hcongr := mdp4a.uneditedBetaHopTDValueIter_congr_le (β := 9) (i := 0) (τ := 1) ζ α
      (x := extendPrefixTraj T w₁) (y := extendPrefixTraj T w₂) (t := t) fun s hs ↦ by
        have hsT : s ≤ T := hs.trans ht
        rw [extendPrefixTraj_def, extendPrefixTraj_def]
        dsimp only
        rw [dite_eq_left (Nat.lt_succ_of_le hsT), dite_eq_left (Nat.lt_succ_of_le hsT)]
        exact hww ⟨s, Nat.lt_succ_of_le hsT⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
    rw [hcongr]
  have hΔ_lag_step : ∀ (t : ℕ) (w : Fin (T + 1) → Z4a) (z : BHLoc4a),
      |Δ (t + 1) w z - Δ t w z| ≤ α t * B₀ := fun t w z ↦ by
    dsimp only [Δ]
    rw [sub_sub_sub_cancel_right, mdp4a.uneditedBetaHopTDValueIter_succ,
      mdp4a.uneditedBetaHopTDStep_def]
    split_ifs with hmatch
    · rw [← hmatch]
      set x := extendPrefixTraj T w
      have hB₀' : mdp4a.tdEffRewardBound 1 / (1 - mdp4a.γ) = B₀ := rfl
      have hrw : (1 - α t) * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t z +
            α t * (mdp4a.tdEffReward 9 0 1 ζ (proj4a (x (t + 1))) +
              mdp4a.γ * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t (proj4a (x (t + 1)))) -
            mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t z =
          α t * ((mdp4a.tdEffReward 9 0 1 ζ (proj4a (x (t + 1))) +
              mdp4a.γ * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t (proj4a (x (t + 1)))) -
              mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t z) := by ring
      change |(1 - α t) * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t z +
            α t * (mdp4a.tdEffReward 9 0 1 ζ (proj4a (x (t + 1))) +
              mdp4a.γ * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t (proj4a (x (t + 1)))) -
            mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t z| ≤ α t * B₀
      rw [hrw, abs_mul, abs_of_nonneg (hα_01 t).1]
      have hu0 := mdp4a.uneditedBetaHopTDValueIter_nonneg zero_le_one ζ hα_01 x t z
      have hu1 := mdp4a.uneditedBetaHopTDValueIter_le zero_le_one ζ hα_01 x t z
      have hv0 := add_nonneg (mdp4a.tdEffReward_nonneg zero_le_one ζ (proj4a (x (t + 1))))
        (mul_nonneg mdp4a.γ_nonneg
          (mdp4a.uneditedBetaHopTDValueIter_nonneg zero_le_one ζ hα_01 x t (proj4a (x (t + 1)))))
      have hv1 : mdp4a.tdEffReward 9 0 1 ζ (proj4a (x (t + 1))) +
          mdp4a.γ * mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x t (proj4a (x (t + 1))) ≤ B₀ :=
        (add_le_add (mdp4a.tdEffReward_le zero_le_one ζ _)
          (mul_le_mul_of_nonneg_left (mdp4a.uneditedBetaHopTDValueIter_le zero_le_one ζ hα_01 x t _)
            mdp4a.γ_nonneg)).trans_eq (by rw [← hB₀', h1mg, hγ_eq]; ring)
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (hα_01 t).1
    · rw [sub_self, abs_zero]
      exact mul_nonneg (hα_01 t).1 hB₀_nn
  let η : BHLoc4a → ℝ := fun z ↦ mdp4a.tdEffReward 9 0 1 ζ z - h_star
  have hη_abs : ∀ z : BHLoc4a, |η z| = 1 / 2 := fun z ↦ by
    dsimp only [η, h_star]
    rw [mdp4a_tdEffReward]
    cases z.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 9 0⟩ <;> simp
    norm_num
  have hη_sum : ∑ z : Z4a, (q z).toReal * η (proj4a z) = 0 := by
    have heq : (∑ z : Z4a, (q z).toReal * η (proj4a z)) =
        ∑ p : (Bool × Bool) × (Bool × Bool),
          (1 / 16 : ℝ) * ((if p.1.1 then (1 : ℝ) else 0) - 1 / 2) :=
      Fintype.sum_equiv
        (Equiv.prodCongr (fin2FunEquiv (α := Bool)) (fin2FunEquiv (α := Bool))) _ _ fun z ↦ by
          rw [hq_val z, Equiv.prodCongr_apply]
          dsimp only [fin2FunEquiv, η, h_star, proj4a]
          rw [mdp4a_tdEffReward, betaHopProj_def]
          dsimp only
          change (1 / 16 : ℝ) * ((if z.1 0 then (1 : ℝ) else 0) + 2 * Real.log 2 -
            (1 / 2 + 2 * Real.log 2)) = (1 / 16 : ℝ) * ((if z.1 0 then (1 : ℝ) else 0) - 1 / 2)
          ring
    rw [heq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp
    ring
  have hrec : ∀ t : ℕ, 1 ≤ t → t < T →
      e (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * e t + K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 := by
    intro t ht1 htT
    let it : Fin (T + 1) := ⟨t, Nat.lt_succ_of_lt htT⟩
    let it1 : Fin (T + 1) := ⟨t + 1, Nat.succ_lt_succ htT⟩
    let Z₀ : (Fin (T + 1) → Z4a) → BHLoc4a := fun w ↦ proj4a (w it)
    let Z₁ : (Fin (T + 1) → Z4a) → BHLoc4a := fun w ↦ proj4a (w it1)
    have hZ₀_indep : ∀ w₁ w₂ : Fin (T + 1) → Z4a,
        (∀ s : Fin (T + 1), s ≠ it1 → w₁ s = w₂ s) → Z₀ w₁ = Z₀ w₂ := fun w₁ w₂ hww ↦ by
      dsimp only [Z₀]
      rw [hww it (Fin.ne_of_val_ne (by dsimp only [it, it1]; omega))]
    have hsum_diff : ∀ w : Fin (T + 1) → Z4a,
        (∑ z : BHLoc4a, ((Δ (t + 1) w z) ^ 2 - (Δ t w z) ^ 2)) =
          (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2 := fun w ↦ by
      rw [Finset.sum_eq_single (Z₀ w)]
      · intro z _ hz
        have hstep : Δ (t + 1) w z = Δ t w z := by
          dsimp only [Δ]
          rw [mdp4a.uneditedBetaHopTDValueIter_succ, mdp4a.uneditedBetaHopTDStep_def]
          have hneq : z ≠ betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool)
              9 0 (extendPrefixTraj T w t) := by
            rwa [extendPrefixTraj_of_le T w htT.le]
          rw [ite_eq_right hneq]
        rw [hstep, sub_self]
      · exact fun hmem ↦ absurd (Finset.mem_univ (Z₀ w)) hmem
    have he_diff : e (t + 1) - e t = (1 / 16 : ℝ) *
        iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) := by
      dsimp only [e]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      simp_rw [← iidPrefixExpect_sub]
      rw [← iidPrefixExpect_sum]
      exact congrArg (iidPrefixExpect q) (funext hsum_diff)
    have hstep_Z₀ : ∀ w : Fin (T + 1) → Z4a,
        (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2 =
          (-2 * α t + (α t) ^ 2) * (Δ t w (Z₀ w)) ^ 2 +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) * (Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            2 * α t * (1 - α t) * (η (Z₁ w) * Δ t w (Z₀ w)) +
            (α t) ^ 2 * ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) ^ 2 := fun w ↦ by
      have hx_t : extendPrefixTraj T w t = w it := extendPrefixTraj_of_le T w htT.le
      have hx_t1 : extendPrefixTraj T w (t + 1) = w it1 := extendPrefixTraj_of_le T w htT
      have hupd : Δ (t + 1) w (Z₀ w) =
          (1 - α t) * Δ t w (Z₀ w) + α t * ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) := by
        have hu_fix : u_star = h_star + (1 / 10 : ℝ) * u_star := by
          dsimp only [u_star, h_star]
          ring
        set U₀ : ℝ := mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α (extendPrefixTraj T w) t (Z₀ w)
        set U₁ : ℝ := mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α (extendPrefixTraj T w) t (Z₁ w)
        set r₁ : ℝ := mdp4a.tdEffReward 9 0 1 ζ (Z₁ w)
        have hΔ0 : Δ t w (Z₀ w) = U₀ - u_star := rfl
        have hΔ1 : Δ t w (Z₁ w) = U₁ - u_star := rfl
        have hη1 : η (Z₁ w) = r₁ - h_star := rfl
        have hΔsucc : Δ (t + 1) w (Z₀ w) =
            (1 - α t) * U₀ + α t * (r₁ + (1 / 10 : ℝ) * U₁) - u_star := by
          dsimp only [Δ, Z₀, Z₁, proj4a]
          rw [mdp4a.uneditedBetaHopTDValueIter_succ, mdp4a.uneditedBetaHopTDStep_def, hx_t, hx_t1,
            ite_eq_left rfl, hγ_eq]
          rfl
        rw [hΔsucc, hΔ0, hΔ1, hη1]
        calc (1 - α t) * U₀ + α t * (r₁ + (1 / 10 : ℝ) * U₁) - u_star
            = (1 - α t) * (U₀ - u_star) +
                α t * ((1 / 10 : ℝ) * (U₁ - u_star) + (r₁ - h_star)) +
                α t * (h_star + (1 / 10 : ℝ) * u_star - u_star) := by ring
          _ = (1 - α t) * (U₀ - u_star) +
                α t * ((1 / 10 : ℝ) * (U₁ - u_star) + (r₁ - h_star)) := by
              rw [← hu_fix, sub_self, mul_zero, add_zero]
      rw [hupd]
      ring
    have hexp_noise : iidPrefixExpect q (fun w ↦ η (Z₁ w) * Δ t w (Z₀ w)) = 0 := by
      have hfac := iidPrefixExpect_mul_of_indep q it1 (fun z ↦ η (proj4a z))
        (fun w ↦ Δ t w (Z₀ w)) fun w₁ w₂ hww ↦ by
          have hz := hZ₀_indep w₁ w₂ hww
          rw [hz]
          exact hΔ_indep t htT.le it1 (by dsimp only [it1]; omega) (Z₀ w₂) w₁ w₂ hww
      rw [show (fun w ↦ η (Z₁ w) * Δ t w (Z₀ w)) =
        (fun w ↦ η (proj4a (w it1)) * Δ t w (Z₀ w)) from rfl, hfac, hη_sum, zero_mul]
    have hexp_cross : iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) ≤
        (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * e t := by
      have heval := iidPrefixExpect_eval_eq_sum q it1
        (fun z w ↦ Δ t w (Z₀ w) * Δ t w (proj4a z)) fun z w₁ w₂ hww ↦ by
          have hz := hZ₀_indep w₁ w₂ hww
          have hd1 := hΔ_indep t htT.le it1 (by dsimp only [it1]; omega) (Z₀ w₂) w₁ w₂ hww
          have hd2 := hΔ_indep t htT.le it1 (by dsimp only [it1]; omega) (proj4a z) w₁ w₂ hww
          rw [hz, hd1, hd2]
      have hterm : ∀ z : Z4a,
          iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4a z)) ≤
            (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
              (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (proj4a z)) ^ 2) := fun z ↦ by
        rw [← iidPrefixExpect_smul, ← iidPrefixExpect_smul, ← iidPrefixExpect_add]
        exact iidPrefixExpect_le q fun w ↦ by
          nlinarith only [sq_nonneg (Δ t w (Z₀ w) - Δ t w (proj4a z))]
      calc iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w))
          = ∑ z : Z4a, (1 / 16 : ℝ) *
              iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4a z)) := by
            rw [show (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) =
              (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4a (w it1))) from rfl, heval]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [hq_val z]
        _ ≤ ∑ z : Z4a, (1 / 16 : ℝ) *
              ((1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
                (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (proj4a z)) ^ 2)) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z) (by norm_num)
        _ = (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) *
              ((1 / 16 : ℝ) * ∑ z : Z4a, iidPrefixExpect q (fun w ↦ (Δ t w (proj4a z)) ^ 2)) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, hcardZ, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun z _ ↦ ?_
              ring
        _ = (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * e t := by
            congr 2
            dsimp only [e]
            congr 1
            exact Fintype.sum_equiv projEquiv4a _ _ fun _ ↦ rfl
    have hexp_sq : iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) ^ 2) ≤
        ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 := by
      refine (iidPrefixExpect_le q fun w ↦ ?_).trans_eq (iidPrefixExpect_const q T _)
      have habs : |(1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)| ≤ (1 / 10 : ℝ) * B₀ + 1 / 2 :=
        (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_of_nonneg (by norm_num)]
              exact mul_le_mul_of_nonneg_left (hΔ_bd _ _ _) (by norm_num))
          (hη_abs _).le)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hZ₀_lb : e t - 4 * B₀ ^ 2 * α (t - 1) ≤
        iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
      have hlag_pt : ∀ (w : Fin (T + 1) → Z4a) (z : BHLoc4a),
          (Δ (t - 1) w z) ^ 2 - 2 * B₀ ^ 2 * α (t - 1) ≤ (Δ t w z) ^ 2 ∧
            (Δ t w z) ^ 2 - 2 * B₀ ^ 2 * α (t - 1) ≤ (Δ (t - 1) w z) ^ 2 := fun w z ↦ by
        have hstep := hΔ_lag_step (t - 1) w z
        rw [Nat.sub_add_cancel ht1] at hstep
        have hsum_bd : |Δ t w z + Δ (t - 1) w z| ≤ 2 * B₀ :=
          (abs_add_le _ _).trans (by linarith only [hΔ_bd t w z, hΔ_bd (t - 1) w z])
        have hsq_diff : |(Δ t w z) ^ 2 - (Δ (t - 1) w z) ^ 2| ≤ 2 * B₀ ^ 2 * α (t - 1) := by
          rw [show (Δ t w z) ^ 2 - (Δ (t - 1) w z) ^ 2 = (Δ t w z - Δ (t - 1) w z) *
            (Δ t w z + Δ (t - 1) w z) by ring, abs_mul]
          exact (mul_le_mul hstep hsum_bd (abs_nonneg _) (mul_nonneg (hα_01 _).1 hB₀_nn)).trans_eq
            (by ring)
        exact ⟨by linarith only [(abs_le.mp hsq_diff).1], by linarith only [(abs_le.mp hsq_diff).2]⟩
      have he_lag : e t ≤ e (t - 1) + 2 * B₀ ^ 2 * α (t - 1) := by
        dsimp only [e]
        calc (1 / 16 : ℝ) * ∑ z : BHLoc4a, iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
            ≤ (1 / 16 : ℝ) * ∑ z : BHLoc4a,
                iidPrefixExpect q (fun w ↦ (Δ (t - 1) w z) ^ 2 + 2 * B₀ ^ 2 * α (t - 1)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦
                iidPrefixExpect_le q fun w ↦ by linarith only [(hlag_pt w z).2]) (by norm_num)
          _ = e (t - 1) + 2 * B₀ ^ 2 * α (t - 1) := by
              simp only [iidPrefixExpect_add, iidPrefixExpect_const, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, hcardBH, nsmul_eq_mul]
              ring
      have hlag_exp : iidPrefixExpect q (fun w ↦ (Δ (t - 1) w (Z₀ w)) ^ 2) = e (t - 1) := by
        have heval := iidPrefixExpect_eval_eq_sum q it
          (fun z w ↦ (Δ (t - 1) w (proj4a z)) ^ 2) fun z w₁ w₂ hww ↦ by
            have hd := hΔ_indep (t - 1) (by omega) it (by dsimp only [it]; omega)
              (proj4a z) w₁ w₂ hww
            rw [hd]
        rw [show (fun w ↦ (Δ (t - 1) w (Z₀ w)) ^ 2) =
          (fun w ↦ (Δ (t - 1) w (proj4a (w it))) ^ 2) from rfl, heval]
        simp_rw [hq_val]
        rw [← Finset.mul_sum]
        dsimp only [e]
        congr 1
        exact Fintype.sum_equiv projEquiv4a _ _ fun _ ↦ rfl
      have h1 : e (t - 1) - 2 * B₀ ^ 2 * α (t - 1) ≤
          iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
        rw [← hlag_exp, ← iidPrefixExpect_const q T (2 * B₀ ^ 2 * α (t - 1)), ← iidPrefixExpect_sub]
        exact iidPrefixExpect_le q fun w ↦ (hlag_pt w (Z₀ w)).1
      linarith only [he_lag, h1]
    have hαt0 : 0 ≤ α t := (hα_bds t).1
    have hαt4 : α t ≤ 1 / 4 := (hα_bds t).2
    have hexp_main : iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) ≤
        (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
          (1 / 10 : ℝ) * α t * e t + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 := by
      have hexpand : iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) =
          (-2 * α t + (α t) ^ 2) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) *
              iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            2 * α t * (1 - α t) * iidPrefixExpect q (fun w ↦ η (Z₁ w) * Δ t w (Z₀ w)) +
            (α t) ^ 2 *
              iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) ^ 2) := by
        rw [show (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) =
          fun w ↦ (-2 * α t + (α t) ^ 2) * (Δ t w (Z₀ w)) ^ 2 +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) * (Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            2 * α t * (1 - α t) * (η (Z₁ w) * Δ t w (Z₀ w)) +
            (α t) ^ 2 * ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) ^ 2 from funext hstep_Z₀]
        simp_rw [iidPrefixExpect_add, iidPrefixExpect_smul]
      rw [hexpand, hexp_noise, mul_zero, add_zero]
      have hc1 : 0 ≤ 2 * α t * (1 - α t) * (1 / 10 : ℝ) := by
        have h1mα : 0 ≤ 1 - α t := by linarith only [hαt4]
        positivity
      have hterm1 : 2 * α t * (1 - α t) * (1 / 10 : ℝ) *
            iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) ≤
          α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            (1 / 10 : ℝ) * α t * e t := by
        have hmul := mul_le_mul_of_nonneg_left hexp_cross hc1
        have hexp1 : 2 * α t * (1 - α t) * (1 / 10 : ℝ) *
              ((1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * e t) =
            α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
              2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * e t) := by ring
        have he_nn : 0 ≤ e t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦
          iidPrefixExpect_nonneg q fun w ↦ sq_nonneg _)
        have hcomp : 2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * e t) ≤
            (1 / 10 : ℝ) * α t * e t := by
          have h1mα_le : 1 - α t ≤ 1 := by linarith only [hαt0]
          calc 2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * e t)
              = (1 / 10 : ℝ) * (α t * e t) * (1 - α t) := by ring
            _ ≤ (1 / 10 : ℝ) * (α t * e t) * 1 :=
                mul_le_mul_of_nonneg_left h1mα_le (by positivity)
            _ = (1 / 10 : ℝ) * α t * e t := by ring
        linarith only [hmul, hexp1, hcomp]
      have hterm2 : (-2 * α t + (α t) ^ 2 + α t * (1 - α t) * (1 / 10 : ℝ)) *
            iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) ≤
          (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
        have hEZ0_nn : 0 ≤ iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) :=
          iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _
        refine mul_le_mul_of_nonneg_right ?_ hEZ0_nn
        nlinarith only [hαt0, hαt4]
      have hterm3 : (α t) ^ 2 *
            iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w) + η (Z₁ w)) ^ 2) ≤
          (α t) ^ 2 * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
      have hterm12_eq : (-2 * α t + (α t) ^ 2) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) =
          (-2 * α t + (α t) ^ 2 + α t * (1 - α t) * (1 / 10 : ℝ)) *
            iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by ring
      linarith only [hterm1, hterm2, hterm3, hterm12_eq]
    have hcoeff_bd : (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) ≤
        (-(33 / 20 : ℝ) * α t) * (e t - 4 * B₀ ^ 2 * α (t - 1)) :=
      mul_le_mul_of_nonpos_left hZ₀_lb (by linarith only [hαt0])
    have h31 : 2 / ((t : ℝ) + t₀) ≤ (31 / 320 : ℝ) * α t := by
      have hα_eq : α t = H / ((t : ℝ) + t₀) := rfl
      rw [hα_eq, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith only [hH_lb]) (by positivity)
    have he_nn : 0 ≤ e t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦
      iidPrefixExpect_nonneg q fun w ↦ sq_nonneg _)
    have hα_eq : α t = H / ((t : ℝ) + t₀) := rfl
    have hα_mul : α t * α (t - 1) ≤ 2 * (H / ((t : ℝ) + t₀)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hα_lag t ht1) hαt0
      rw [hα_eq] at hmul
      exact hmul.trans_eq (by ring)
    have hα_sq : (α t) ^ 2 = (H / ((t : ℝ) + t₀)) ^ 2 := rfl
    have hK_err_bd : (33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
          (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 * (α t) ^ 2 ≤
        K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 := by
      have hrew : K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 =
          ((33 / 40 : ℝ) * B₀ ^ 2 + (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2) *
            (H / ((t : ℝ) + t₀)) ^ 2 := by
        rw [mul_div_assoc, ← div_pow]
      have hterm_lag : (33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) ≤
          (33 / 40 : ℝ) * B₀ ^ 2 * (H / ((t : ℝ) + t₀)) ^ 2 :=
        (mul_le_mul_of_nonneg_left hα_mul (by positivity)).trans_eq (by ring)
      rw [hrew, hα_sq]
      linarith only [hterm_lag]
    have hcoeff_bd' : (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) ≤
        -(33 / 20 : ℝ) * (α t * e t) + (33 / 5 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) :=
      hcoeff_bd.trans_eq (by ring)
    have hexp_bound : e (t + 1) - e t ≤
        (-(31 / 320 : ℝ) * (α t * e t)) +
          ((33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
            (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 * (α t) ^ 2) := by
      have hscaled : (1 / 16 : ℝ) *
            iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) ≤
          (-(31 / 320 : ℝ) * (α t * e t)) +
            ((33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
              (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 * (α t) ^ 2) := by
        have hstepA : (1 / 16 : ℝ) *
              iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) ≤
            (1 / 16 : ℝ) * ((-(33 / 20 : ℝ) * α t) *
                iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
                (1 / 10 : ℝ) * α t * e t + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_main (by norm_num)
        have hstepB : (1 / 16 : ℝ) * ((-(33 / 20 : ℝ) * α t) *
                iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
                (1 / 10 : ℝ) * α t * e t + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2) ≤
            (-(31 / 320 : ℝ) * (α t * e t)) +
              ((33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
                (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 * (α t) ^ 2) := by
          have hsub_eq : (1 / 16 : ℝ) * ((-(33 / 20 : ℝ) * (α t * e t) +
                (33 / 5 : ℝ) * B₀ ^ 2 * (α t * α (t - 1))) +
                (1 / 10 : ℝ) * α t * e t + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2) =
              (-(31 / 320 : ℝ) * (α t * e t)) +
                ((33 / 80 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
                  (1 / 16 : ℝ) * ((1 / 10 : ℝ) * B₀ + 1 / 2) ^ 2 * (α t) ^ 2) := by ring
          linarith only [hcoeff_bd', hsub_eq]
        exact hstepA.trans hstepB
      linarith only [he_diff, hscaled]
    have hneg : -(31 / 320 : ℝ) * (α t * e t) ≤ -(2 / ((t : ℝ) + t₀)) * e t := by
      have hmul : 2 / ((t : ℝ) + t₀) * e t ≤ (31 / 320 : ℝ) * α t * e t :=
        mul_le_mul_of_nonneg_right h31 he_nn
      have hassoc : (31 / 320 : ℝ) * α t * e t = (31 / 320 : ℝ) * (α t * e t) := by ring
      linarith only [hmul, hassoc]
    have hrew2 : (1 - 2 / ((t : ℝ) + t₀)) * e t = e t - 2 / ((t : ℝ) + t₀) * e t := by ring
    linarith only [hexp_bound, hK_err_bd, hneg, hrew2]
  have he_all : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      e t ≤ max ((1 + t₀) * B₀ ^ 2) (K_err * H ^ 2) / ((t : ℝ) + t₀) := by
    let e' : ℕ → ℝ := fun t ↦ if t ≤ T then e t else 0
    have he'_bd : ∀ t : ℕ, 1 ≤ t → e' t ≤ B₀ ^ 2 := fun t ht ↦ by
      dsimp only [e']
      split_ifs with htT
      · exact he_bd t ht
      · exact sq_nonneg B₀
    have he'_rec : ∀ t : ℕ, 1 ≤ t →
        e' (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * e' t + K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 := by
      intro t ht
      by_cases htT : t < T
      · have h1 : t ≤ T := htT.le
        have h2 : t + 1 ≤ T := htT
        dsimp only [e']
        rw [ite_eq_left h2, ite_eq_left h1]
        exact hrec t ht htT
      · have hgt : ¬ t + 1 ≤ T := by omega
        dsimp only [e']
        rw [ite_eq_right hgt]
        by_cases ht_eq : t ≤ T
        · rw [ite_eq_left ht_eq]
          have he_nn : 0 ≤ e t := mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦
            iidPrefixExpect_nonneg q fun w ↦ sq_nonneg _)
          have hc_nn : 0 ≤ 1 - 2 / ((t : ℝ) + t₀) := by
            rw [sub_nonneg, div_le_one (by positivity)]
            linarith only [ht₀_ge4, show (1 : ℝ) ≤ t from by exact_mod_cast ht]
          exact add_nonneg (mul_nonneg hc_nn he_nn) (by positivity)
        · rw [ite_eq_right ht_eq, mul_zero, zero_add]
          exact div_nonneg (mul_nonneg hK_err_nn (sq_nonneg H)) (sq_nonneg _)
    intro t ht htT
    have hbd := td_seq_le_div_of_rec ht₀_ge4 (mul_nonneg hK_err_nn (sq_nonneg H)) he'_bd he'_rec ht
    dsimp only [e'] at hbd
    rwa [ite_eq_left htT] at hbd
  have heT_le : e T ≤ 1 / 1024 := by
    have hbd := he_all T hT1 le_rfl
    have hnum : max ((1 + t₀) * B₀ ^ 2) (K_err * H ^ 2) ≤ (T : ℝ) / 1024 := by
      have h1 : (1 + t₀) * B₀ ^ 2 ≤ A_const * (k : ℝ) := by
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hle_t0 : 1 + t₀ ≤ 1 + 4 * H + 4 * K₂ * (k : ℝ) := by linarith only [ht₀_le]
        have hmul : (1 + t₀) * B₀ ^ 2 ≤ (1 + 4 * H + 4 * K₂ * (k : ℝ)) * B₀ ^ 2 :=
          mul_le_mul_of_nonneg_right hle_t0 (sq_nonneg B₀)
        have hstepA : (1 + t₀) * B₀ ^ 2 ≤ (1 + 4 * H) * B₀ ^ 2 + 4 * K₂ * B₀ ^ 2 * (k : ℝ) := by
          linarith only [hmul, show (1 + 4 * H + 4 * K₂ * (k : ℝ)) * B₀ ^ 2 =
            (1 + 4 * H) * B₀ ^ 2 + 4 * K₂ * B₀ ^ 2 * (k : ℝ) by ring]
        have hfirst : (1 + 4 * H) * B₀ ^ 2 ≤ (1 + 4 * H) * B₀ ^ 2 * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hk_real
        have hlast : 0 ≤ K_err * H ^ 2 * (k : ℝ) := by positivity
        dsimp only [A_const]
        linarith only [hstepA, hfirst, hlast]
      have h2 : K_err * H ^ 2 ≤ A_const * (k : ℝ) := by
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hfirst : K_err * H ^ 2 ≤ K_err * H ^ 2 * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hk_real
        have hother : 0 ≤ ((1 + 4 * H) * B₀ ^ 2 + 4 * K₂ * B₀ ^ 2) * (k : ℝ) := by positivity
        dsimp only [A_const]
        linarith only [hfirst, hother]
      have hA_le : 1024 * A_const ≤ (k : ℝ) := by
        have hc : 1024 * A_const ≤ (Nat.ceil (1024 * A_const) : ℝ) := Nat.le_ceil _
        have hkn : Nat.ceil (1024 * A_const) ≤ k :=
          le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        exact hc.trans (by exact_mod_cast hkn)
      have hk_sq : (T : ℝ) = (k : ℝ) * (k : ℝ) := by dsimp only [T]; push_cast; ring
      have hAk : A_const * (k : ℝ) ≤ (T : ℝ) / 1024 := by
        rw [hk_sq, le_div_iff₀ (by norm_num)]
        nlinarith only [hA_le, Nat.cast_nonneg (α := ℝ) k]
      exact (max_le h1 h2).trans hAk
    calc e T ≤ max ((1 + t₀) * B₀ ^ 2) (K_err * H ^ 2) / ((T : ℝ) + t₀) := hbd
      _ ≤ ((T : ℝ) / 1024) / (T : ℝ) :=
          div_le_div₀ (by positivity) hnum (Nat.cast_pos.mpr hT1) (by linarith only [ht₀_pos])
      _ = 1 / 1024 := by
          have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT1).ne'
          field_simp [hT_ne]
  let s₀ : State4a := fun _ ↦ false
  let a₀ : Action4a := fun _ ↦ false
  let z₀ : BHLoc4a := proj4a (s₀, a₀)
  have hz₀_sq : iidPrefixExpect q (fun w ↦ (Δ T w z₀) ^ 2) ≤ 1 / 64 := by
    have hle : iidPrefixExpect q (fun w ↦ (Δ T w z₀) ^ 2) ≤
        ∑ z : BHLoc4a, iidPrefixExpect q (fun w ↦ (Δ T w z) ^ 2) :=
      Finset.single_le_sum (f := fun z : BHLoc4a ↦ iidPrefixExpect q (fun w ↦ (Δ T w z) ^ 2))
        (fun z _ ↦ iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _) (Finset.mem_univ z₀)
    have he_eq : ∑ z : BHLoc4a, iidPrefixExpect q (fun w ↦ (Δ T w z) ^ 2) = 16 * e T := by
      dsimp only [e]; ring
    linarith only [hle, he_eq, heT_le]
  have hbad_prob : (markovChainLaw q.toMeasure
        (Matrix.rowStochastic.toKernel (mdp4a.stateActionRowStochastic ζ))).real
      {x : ℕ → Z4a | 1 / 16 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} ≤ 1 / 4 := by
    have hmk := markovChainLaw_real_le_iidPrefixExpect_div q (mdp4a.stateActionRowStochastic ζ)
      hR_const T (fun w ↦ (Δ T w z₀) ^ 2) (fun _ ↦ sq_nonneg _) (c := 1 / 16) (by norm_num)
    linarith only [hmk, hz₀_sq]
  have hsub : {x : ℕ → Z4a | ∀ (i : Fin 2) (s : State4a) (a : Action4a),
      |mdp4a.localQFn i 1 ζ s a -
        mdp4a.uneditedBetaHopTD 9 i 1 ζ α x T
          (betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 9 i (s, a))| ≤
        (2 * (1 : ℝ) / (1 - mdp4a.γ)) / ((9 : ℕ) + 1 : ℝ) ^ (1 : ℝ)} ⊆
      {x : ℕ → Z4a | 1 / 16 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} := by
    intro x hx
    have hx0 := hx 0 s₀ a₀
    have hq_val0 : mdp4a.localQFn 0 1 ζ s₀ a₀ = 1 / 18 + (2 / 9) * Real.log 2 := by
      dsimp only [ζ]
      rw [mdp4a_localQFn_zero]
      simp [s₀]
    have htd_eq : mdp4a.uneditedBetaHopTD 9 0 1 ζ α x T z₀ =
        Δ T (fun t ↦ x t) z₀ + 5 / 9 + (2 / 9) * Real.log 2 := by
      rw [mdp4a.uneditedBetaHopTD_def]
      have hcongr : mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α x T =
          mdp4a.uneditedBetaHopTDValueIter 9 0 1 ζ α (extendPrefixTraj T (fun t ↦ x t)) T :=
        mdp4a.uneditedBetaHopTDValueIter_congr_le ζ α fun k hk ↦
          (extendPrefixTraj_of_le T (fun t ↦ x t) hk).symm
      rw [hcongr, betaHopLocPolicy_def]
      have hloc : ζ 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 9 0 z₀.1) =
          PMF.uniformFintype Bool := rfl
      rw [hloc, pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
      dsimp only [Δ, u_star]
      ring
    have hproj_eq : betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 9 0
        (s₀, a₀) = z₀ := rfl
    rw [hproj_eq, hq_val0, htd_eq, h1mg] at hx0
    have hbound : |Δ T (fun t ↦ x t) z₀ + 1 / 2| ≤ 2 / 9 := by
      have hrew : 1 / 18 + (2 / 9) * Real.log 2 -
            (Δ T (fun t ↦ x t) z₀ + 5 / 9 + (2 / 9) * Real.log 2) =
          -(Δ T (fun t ↦ x t) z₀ + 1 / 2) := by ring
      rw [hrew, abs_neg] at hx0
      norm_num at hx0
      exact hx0
    have hge_abs : 1 / 4 ≤ |Δ T (fun t ↦ x t) z₀| := by
      have h2 := (abs_le.mp hbound).2
      linarith only [h2, neg_le_abs (Δ T (fun t ↦ x t) z₀)]
    change 1 / 16 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2
    nlinarith only [hge_abs, sq_abs (Δ T (fun t ↦ x t) z₀)]
  calc (markovChainLaw q.toMeasure
          (Matrix.rowStochastic.toKernel (mdp4a.stateActionRowStochastic ζ))).real
        {x : ℕ → Z4a | ∀ (i : Fin 2) (s : State4a) (a : Action4a),
          |mdp4a.localQFn i 1 ζ s a -
            mdp4a.uneditedBetaHopTD 9 i 1 ζ α x T
              (betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 9 i (s, a))| ≤
            (2 * (1 : ℝ) / (1 - mdp4a.γ)) / ((9 : ℕ) + 1 : ℝ) ^ (1 : ℝ)}
      ≤ (markovChainLaw q.toMeasure
            (Matrix.rowStochastic.toKernel (mdp4a.stateActionRowStochastic ζ))).real
          {x : ℕ → Z4a | 1 / 16 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} := measureReal_mono hsub
    _ ≤ 1 / 4 := hbad_prob
    _ < 1 - 1 / 2 := by norm_num

end Counterexample4a

end Papers.arxiv_2211_17116
