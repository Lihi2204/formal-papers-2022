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
# Counterexample 4b: Omitted $\beta$-Hop Policy Localization in `thm:beta-hop-policy-evaluation`

Constructs a genuine 2-agent Boolean `NetworkMDP` (`mdp4b`) on `G = ⊤` satisfying every standing
and local assumption of  (`0-main.tex` lines 693–699)
except the omitted $\beta$-hop policy localization `IsKappaHopPolicy G β ζ` ($\kappa \le \beta$),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and shows that even the
repaired $\beta$-hop TD(0) update `mdp4b.betaHopTD` diverges from $Q_0^{\zeta}$ beyond the error
threshold with probability at least $3 / 4 > 1 / 2 = 1 - \delta$ for arbitrary `K₂ ≥ 1` and
arbitrarily large horizons `T`.

## Main declarations

* `Papers.arxiv_2211_17116.counterexample_thm_beta_hop_policy_eval_nonlocal`: Counterexample 4b.
-/

public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

section Counterexample4bAnd4c

private def fin2FunEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private abbrev State4b := JointState (fun _ : Fin 2 ↦ Bool)
private abbrev Action4b := JointAction (fun _ : Fin 2 ↦ Bool)
private abbrev Z4b := State4b × Action4b
private abbrev BHLoc4b :=
  BetaHopState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 ×
    BetaHopAction (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0

private noncomputable def mdp4b :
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

private noncomputable def pBern4b : PMF Bool :=
  bernBoolPMF (1 / 8) (by norm_num) (by norm_num)

private noncomputable def ζ4b : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  | 0, s => if s 1 then PMF.uniformFintype Bool else pBern4b
  | 1, _ => PMF.uniformFintype Bool

private lemma mem_hopNhd_top_fin2_zero (j : Fin 2) :
    j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0 ↔ j = 0 := by
  rw [mem_hopNhd, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact eq_comm

private lemma one_notMem_hopNhd_top_fin2_zero :
    (1 : Fin 2) ∉ hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0 := by
  rw [mem_hopNhd_top_fin2_zero]
  decide

private def proj4b (z : Z4b) : BHLoc4b :=
  betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 0 0 z

private def locEquiv4b : BHLoc4b ≃ Bool × Bool where
  toFun z :=
    (z.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩,
      z.2 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩)
  invFun p :=
    (fun j ↦ p.1, fun j ↦ p.2)
  left_inv z := by
    ext ⟨j, hj⟩
    · have hj0 : j = 0 := (mem_hopNhd_top_fin2_zero j).mp hj
      subst hj0
      rfl
    · have hj0 : j = 0 := (mem_hopNhd_top_fin2_zero j).mp hj
      subst hj0
      rfl
  right_inv p := rfl

private lemma natCard_BHLoc4b : Nat.card BHLoc4b = 4 := by
  rw [Nat.card_congr locEquiv4b, Nat.card_eq_fintype_card]
  simp

private lemma isSigmaRegular_pBern4b : IsSigmaRegular 2 pBern4b := by
  have hexp : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
    calc (7 : ℝ) ≤ (2.7 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  intro a a'
  dsimp only [pBern4b]
  cases a <;> cases a' <;> simp only [bernBoolPMF_toReal, ↓reduceIte, Bool.false_eq_true]
  all_goals nlinarith

private lemma ζ4b_isPolicySigmaRegular : IsPolicySigmaRegular 2 ζ4b := by
  intro i s
  fin_cases i
  · change IsSigmaRegular 2 (if s 1 then PMF.uniformFintype Bool else pBern4b)
    split_ifs
    · exact isSigmaRegular_uniformFintype (by norm_num)
    · exact isSigmaRegular_pBern4b
  · exact isSigmaRegular_uniformFintype (by norm_num)

private noncomputable def hBern4b : ℝ := pmfShannonEntropyReal pBern4b

private lemma hBern4b_nonneg : 0 ≤ hBern4b :=
  pmfShannonEntropyReal_nonneg pBern4b

private lemma log_two_sub_hBern4b_gt : 1 / 4 < Real.log 2 - hBern4b := by
  have hdef : hBern4b = -(1 / 8 : ℝ) * Real.log (1 / 8) - (7 / 8 : ℝ) * Real.log (7 / 8) := by
    dsimp only [hBern4b, pBern4b]
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp only [bernBoolPMF_toReal, ↓reduceIte, Bool.false_eq_true, Real.negMulLog_def]
    rw [show (1 - (1 / 8 : ℝ)) = 7 / 8 by norm_num]
    ring
  have h1 : -(1 / 8 : ℝ) * Real.log (1 / 8) = (3 / 8 : ℝ) * Real.log 2 := by
    have hinv : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
    rw [hinv, Real.log_inv, Real.log_pow]
    ring
  have h2 : -(7 / 8 : ℝ) * Real.log (7 / 8) ≤ 1 / 8 := by
    have hinv : -(7 / 8 : ℝ) * Real.log (7 / 8) = (7 / 8 : ℝ) * Real.log (8 / 7) := by
      have heq : (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ := by norm_num
      rw [heq, Real.log_inv]
      ring
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
    rw [hinv]
    linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  linarith

private lemma hBern4b_le_log_two : hBern4b ≤ Real.log 2 := by
  simpa [hBern4b, Fintype.card_bool] using pmfShannonEntropyReal_le_log_card pBern4b

private lemma mdp4b_inducedTrans_apply (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
    (s s' : State4b) : (mdp4b.inducedTrans ζ s s').toReal = 1 / 4 := by
  rw [mdp4b.inducedTrans_eq_prodPMF, toReal_prodPMF_apply, Fin.prod_univ_two]
  have hloc : ∀ i : Fin 2, (mdp4b.inducedLocalTrans ζ i s (s' i)).toReal = 1 / 2 := fun i ↦ by
    rw [mdp4b.inducedLocalTrans_apply]
    have heq : ∀ a_i : Bool, (mdp4b.trans i s a_i (s' i)).toReal = 1 / 2 := fun a_i ↦ by
      dsimp only [mdp4b]
      exact toReal_uniformFintype_bool (s' i)
    simp_rw [heq, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hloc 0, hloc 1]
  norm_num

private lemma mdp4b_localValueFn_zero :
    mdp4b.localValueFn 0 1 ζ4b = fun s ↦
      10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
        2 * (if s 1 then Real.log 2 else hBern4b) := by
  let v : State4b → ℝ := fun s ↦
    10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
      2 * (if s 1 then Real.log 2 else hBern4b)
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp4b.inducedTrans ζ4b))
    (unitStepR (mdp4b.localRegReward 0 1 ζ4b)) mdp4b.γ_nonneg mdp4b.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp4b.localRegReward 0 1 ζ4b s =
      1 + 2 * (if s 1 then Real.log 2 else hBern4b) := by
    rw [NetworkMDP.localRegReward_def]
    have hr : ∑ a_i : Bool, (ζ4b 0 s a_i).toReal * mdp4b.reward 0 (s 0) a_i = 1 := by
      have heq : ∀ a_i : Bool, mdp4b.reward 0 (s 0) a_i = 1 := fun _ ↦ rfl
      simp_rw [heq, mul_one, PMF.sum_toReal_eq_one]
    have hent : pmfShannonEntropyReal (ζ4b 0 s) = if s 1 then Real.log 2 else hBern4b := by
      change pmfShannonEntropyReal (if s 1 then PMF.uniformFintype Bool else pBern4b) = _
      split_ifs
      · exact pmfShannonEntropyReal_uniform_bool
      · rfl
    rw [hr, hent, Fintype.card_fin]
    ring
  have hexp : (∑ s' : State4b, (mdp4b.inducedTrans ζ4b s s').toReal * v s') =
      10 / 9 + (10 / 9 : ℝ) * Real.log 2 + (10 / 9 : ℝ) * hBern4b := by
    simp_rw [mdp4b_inducedTrans_apply]
    have heq : (∑ s' : State4b, (1 / 4 : ℝ) * v s') =
        ∑ p : Bool × Bool, (1 / 4 : ℝ) *
          (10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
            2 * (if p.2 then Real.log 2 else hBern4b)) :=
      Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun s' ↦ by
        dsimp only [fin2FunEquiv, v]
        rfl
    rw [heq, Fintype.sum_prod_type]
    simp
    ring
  rw [hreg, hexp]
  dsimp only [mdp4b, v]
  ring

private lemma mdp4b_localQFn_zero (s : State4b) (a : Action4b) :
    mdp4b.localQFn 0 1 ζ4b s a =
      10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b := by
  rw [NetworkMDP.localQFn_def, mdp4b_localValueFn_zero]
  have htr : ∀ s' : State4b, (mdp4b.globalTrans s a s').toReal = 1 / 4 := fun s' ↦ by
    rw [mdp4b.toReal_globalTrans_apply, Fin.prod_univ_two]
    dsimp only [mdp4b]
    rw [toReal_uniformFintype_bool, toReal_uniformFintype_bool]
    norm_num
  have hexp : (∑ s' : State4b, (mdp4b.globalTrans s a s').toReal *
        (10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
          2 * (if s' 1 then Real.log 2 else hBern4b))) =
      10 / 9 + (10 / 9 : ℝ) * Real.log 2 + (10 / 9 : ℝ) * hBern4b := by
    simp_rw [htr]
    have heq : (∑ s' : State4b, (1 / 4 : ℝ) *
          (10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
            2 * (if s' 1 then Real.log 2 else hBern4b))) =
        ∑ p : Bool × Bool, (1 / 4 : ℝ) *
          (10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b +
            2 * (if p.2 then Real.log 2 else hBern4b)) :=
      Fintype.sum_equiv (fin2FunEquiv (α := Bool)) _ _ fun _ ↦ rfl
    rw [heq, Fintype.sum_prod_type]
    simp
    ring
  rw [hexp]
  dsimp only [mdp4b]
  ring

private lemma mdp4b_localValueFn_one (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
    (hζ1 : ∀ s : State4b, ζ 1 s = PMF.uniformFintype Bool) (τ : ℝ) :
    mdp4b.localValueFn 1 τ ζ = fun _ ↦ (10 / 9 : ℝ) + (20 / 9 : ℝ) * τ * Real.log 2 := by
  rw [NetworkMDP.localValueFn_def]
  symm
  refine policyValue_unique (unitStepP (mdp4b.inducedTrans ζ))
    (unitStepR (mdp4b.localRegReward 1 τ ζ)) mdp4b.γ_nonneg mdp4b.γ_lt_one (fun _ ↦ ()) ?_
  ext s
  simp only [policyBellmanOp_apply, bellmanActionVal_def, unitStepP_def, unitStepR_def]
  have hreg : mdp4b.localRegReward 1 τ ζ s = 1 + 2 * τ * Real.log 2 := by
    rw [NetworkMDP.localRegReward_def, hζ1 s, pmfShannonEntropyReal_uniform_bool, Fintype.card_fin]
    have heq : ∀ a_i : Bool, mdp4b.reward 1 (s 1) a_i = 1 := fun _ ↦ rfl
    simp_rw [heq, mul_one, PMF.sum_toReal_eq_one]
    ring
  rw [hreg, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  dsimp only [mdp4b]
  ring

private lemma mdp4b_localQFn_one (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
    (hζ1 : ∀ s : State4b, ζ 1 s = PMF.uniformFintype Bool) (τ : ℝ) (s : State4b) (a : Action4b) :
    mdp4b.localQFn 1 τ ζ s a = 10 / 9 + (2 / 9 : ℝ) * τ * Real.log 2 := by
  rw [NetworkMDP.localQFn_def, mdp4b_localValueFn_one ζ hζ1 τ, ← Finset.sum_mul,
    PMF.sum_toReal_eq_one, one_mul]
  dsimp only [mdp4b]
  ring

private lemma mdp4b_isQDecay_ζ4b :
    IsQDecay (⊤ : SimpleGraph (Fin 2)) (1 / 1000) 1 (fun r s a ↦ mdp4b.localQFn r 1 ζ4b s a) := by
  have hQ0 : ∀ i j : Fin 2, qInterMat (fun r s a ↦ mdp4b.localQFn r 1 ζ4b s a) i j = 0 :=
    fun i j ↦ by
      refine le_antisymm (qInterMat_le_of_forall _ i j le_rfl fun s s' a a' _ ↦ ?_)
        (qInterMat_nonneg _ i j)
      fin_cases i
      · change |mdp4b.localQFn 0 1 ζ4b s a - mdp4b.localQFn 0 1 ζ4b s' a'| ≤ 0
        rw [mdp4b_localQFn_zero, mdp4b_localQFn_zero, sub_self, abs_zero]
      · change |mdp4b.localQFn 1 1 ζ4b s a - mdp4b.localQFn 1 1 ζ4b s' a'| ≤ 0
        rw [mdp4b_localQFn_one ζ4b (fun _ ↦ rfl), mdp4b_localQFn_one ζ4b (fun _ ↦ rfl), sub_self,
          abs_zero]
  refine ⟨by norm_num, zero_lt_one, qInterMat_nonneg _,
    fun i j hnr ↦ absurd (connected_top_fin2.preconnected i j) hnr,
    fun i ↦ by simp [hQ0], fun j ↦ by simp [hQ0]⟩

private noncomputable def hLift4b : ℝ :=
  if Classical.arbitrary Bool then Real.log 2 else hBern4b

private lemma mdp4b_tdEffReward_ζ4b (z_loc : BHLoc4b) :
    mdp4b.tdEffReward 0 0 1 ζ4b z_loc = 1 + 2 * hLift4b := by
  rw [mdp4b.tdEffReward_def, betaHopLocPolicy_def]
  have h1 : betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z_loc.1 1 =
      Classical.arbitrary Bool := by
    rw [betaHopLiftState_def]
    exact dite_eq_right one_notMem_hopNhd_top_fin2_zero
  have hloc : ζ4b 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z_loc.1) =
      if Classical.arbitrary Bool then PMF.uniformFintype Bool else pBern4b := by
    change (if betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z_loc.1 1
        then PMF.uniformFintype Bool else pBern4b) = _
    rw [h1]
  have hent : pmfShannonEntropyReal
      (ζ4b 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z_loc.1)) =
      hLift4b := by
    rw [hloc]
    dsimp only [hLift4b]
    cases Classical.arbitrary Bool <;> simp [pmfShannonEntropyReal_uniform_bool, hBern4b]
  rw [hent, Fintype.card_fin]
  dsimp only [mdp4b]
  ring

private lemma mdp4b_tdEffRewardBound_one :
    mdp4b.tdEffRewardBound 1 = 1 + 2 * Real.log 2 := by
  rw [mdp4b.tdEffRewardBound_def]
  have hact : actionMax (fun _ : Fin 2 ↦ Bool) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [actionMax_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp
    · have h := card_le_actionMax (V := Fin 2) (fun _ ↦ Bool) 0
      rwa [Fintype.card_bool] at h
  rw [hact]
  dsimp only [mdp4b]
  simp

private lemma mdp4b_xiMix_bounds {σ : ℝ} (hσ : 0 ≤ σ) (β : ℕ) [DecidableEq State4b] :
    0 < mdp4b.xiMix σ β ∧ mdp4b.xiMix σ β ≤ 1 / 4 := by
  classical
  have hMC : HasExplorativeBasePolicy mdp4b := by
    convert hasExplorativeBasePolicy_of_uniform_trans mdp4b fun _ _ _ ↦ rfl
  refine ⟨mdp4b.xiMix_pos hMC hσ β, ?_⟩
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
  have hsum : ∑ z : BHL, mdp4b.betaHopMarginalDist ζ β 0 z = 1 :=
    (mdp4b.betaHopMarginalDist_isProbDist hMC hδ hpi β 0).sum_eq_one
  have hex : ∃ z : BHL, mdp4b.betaHopMarginalDist ζ β 0 z ≤ 1 / 4 := by
    by_contra hnot
    push Not at hnot
    have hcard_pos : (4 : ℝ) ≤ (Fintype.card BHL : ℝ) := by exact_mod_cast hcard_ge
    have hgt : 1 < ∑ z : BHL, mdp4b.betaHopMarginalDist ζ β 0 z := by
      calc (1 : ℝ) ≤ (Fintype.card BHL : ℝ) * (1 / 4 : ℝ) := by linarith
        _ = ∑ _z : BHL, (1 / 4 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ z : BHL, mdp4b.betaHopMarginalDist ζ β 0 z :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hnot z
    linarith
  obtain ⟨z, hz⟩ := hex
  exact (mdp4b.xiMix_le_betaHopMarginalDist hζ β 0 z).trans hz

private lemma extendPrefixTraj_of_le_4b (T : ℕ) (w : Fin (T + 1) → Z4b) {t : ℕ} (ht : t ≤ T) :
    extendPrefixTraj T w t = w ⟨t, Nat.lt_succ_of_le ht⟩ := by
  rw [extendPrefixTraj_def]
  exact dite_eq_left (Nat.lt_succ_of_le ht)

/-- **Counterexample 4b** (, `0-main.tex` lines 693–699):
On the connected 2-agent Boolean `NetworkMDP` `mdp4b` on `G = ⊤` with $\bar{r} = 1$,
$\gamma = 1 / 10$, $\tau = 1$, $\sigma = 2$, $\beta = 0$, $\nu' = 1 / 1000$, $\mu = 1$,
$\delta = 1 / 2$, and non-local policy `ζ4b` (where agent 0 uses `PMF.uniformFintype Bool` when
$s_1 = \mathrm{true}$ and `Bernoulli(1/8)` when $s_1 = \mathrm{false}$), every stated assumption of
 holds (`HasExplorativeBasePolicy`, `IsPolicySigmaRegular`,
and `IsQDecay`, since `mdp4b.localQFn` is constant in `(s, a)`), yet `IsKappaHopPolicy G 0 ζ4b`
fails and the repaired $\beta$-hop TD(0) algorithm `mdp4b.betaHopTD` diverges from $Q_0^{\zeta}$ by
more than $\frac{7}{576} > \frac{1}{450} = \frac{2\nu'}{1-\gamma}(\beta + 1)^{-\mu}$ with
probability at least $3 / 4 > 1 / 2 = 1 - \delta$ for all `K₂ ≥ 1` and arbitrarily large `T`. -/
theorem counterexample_thm_beta_hop_policy_eval_nonlocal :
    ∃ (G : SimpleGraph (Fin 2))
      (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
      (ζ : Policy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool))
      (β : ℕ) (ν' μ σ τ δ : ℝ)
      (ν : Measure (JointState (fun _ : Fin 2 ↦ Bool) × JointAction (fun _ : Fin 2 ↦ Bool))),
      G.Connected ∧ 0 ≤ σ ∧ 0 ≤ τ ∧ 0 < ν' ∧ 0 < δ ∧ δ < 1 ∧
      IsProbabilityMeasure ν ∧ HasExplorativeBasePolicy M ∧
      IsPolicySigmaRegular σ ζ ∧ ¬ IsKappaHopPolicy G β ζ ∧
      IsQDecay G ν' μ (fun r s a ↦ M.localQFn r τ ζ s a) ∧
      ∀ K₂ : ℝ, 1 ≤ K₂ → ∀ T_eval : ℕ, ∃ T : ℕ, T_eval ≤ T ∧
        (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
          {x : ℕ → JointState (fun _ : Fin 2 ↦ Bool) × JointAction (fun _ : Fin 2 ↦ Bool) |
            ∀ (i : Fin 2) (s : JointState (fun _ : Fin 2 ↦ Bool))
              (a : JointAction (fun _ : Fin 2 ↦ Bool)),
              |M.localQFn i τ ζ s a -
                M.betaHopTD β i τ ζ
                  (betaHopTDStepSizeSeq K₂ (2 / ((1 - M.γ) * M.xiMix σ β)) T)
                  x T (betaHopProj G (fun _ ↦ Bool) (fun _ ↦ Bool) β i (s, a))| ≤
                (2 * ν' / (1 - M.γ)) / ((β : ℝ) + 1) ^ μ} < 1 - δ := by
  classical
  let q : PMF Z4b :=
    (PMF.uniformFintype State4b).bind fun s ↦ (jointPolicyDist ζ4b s).map fun a ↦ (s, a)
  have hMC : HasExplorativeBasePolicy mdp4b := by
    convert hasExplorativeBasePolicy_of_uniform_trans mdp4b fun _ _ _ ↦ rfl
  have hprob_ν : IsProbabilityMeasure q.toMeasure := PMF.toMeasure.isProbabilityMeasure q
  have hcardS : (Fintype.card State4b : ℝ) = 4 := by
    change (Fintype.card (Fin 2 → Bool) : ℝ) = 4
    simp
  have hq_apply : ∀ z : Z4b, (q z).toReal = (1 / 4 : ℝ) * (jointPolicyDist ζ4b z.1 z.2).toReal :=
    fun z ↦ by
      dsimp only [q]
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top
          ((PMF.uniformFintype State4b).apply_ne_top _) (PMF.apply_ne_top _ _),
        Finset.sum_eq_single z.1]
      · rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, hcardS, PMF.map_apply, tsum_fintype, Finset.sum_eq_single z.2]
        · simp
        · intro a _ ha
          split_ifs with h
          · exact absurd (congrArg Prod.snd h).symm ha
          · rfl
        · intro ha
          exact absurd (Finset.mem_univ z.2) ha
      · intro s _ hs
        have h0 : ((jointPolicyDist ζ4b s).map (fun a ↦ (s, a)) z) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          split_ifs with h
          · exact absurd (congrArg Prod.fst h).symm hs
          · rfl
        simp [h0]
      · intro hs
        exact absurd (Finset.mem_univ z.1) hs
  have hR_const : ∀ z z' : Z4b,
      (((mdp4b.stateActionRowStochastic ζ4b).val z z' : ℝ≥0) : ℝ) = (q z').toReal := fun z z' ↦ by
    change (mdp4b.globalTrans z.1 z.2 z'.1).toReal * (jointPolicyDist ζ4b z'.1 z'.2).toReal =
      (q z').toReal
    rw [mdp4b.toReal_globalTrans_apply, Fin.prod_univ_two]
    dsimp only [mdp4b]
    simp only [toReal_uniformFintype_bool]
    rw [hq_apply z']
    ring
  have hnot_loc : ¬ IsKappaHopPolicy (⊤ : SimpleGraph (Fin 2)) 0 ζ4b := by
    intro hloc
    let sT : State4b := fun _ ↦ true
    let sF : State4b := fun i ↦ if i = 0 then true else false
    have hagree : ∀ j ∈ hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0, sT j = sF j := fun j hj ↦ by
      have hj0 := (mem_hopNhd_top_fin2_zero j).mp hj
      subst hj0
      rfl
    have heq := congrArg (fun p : PMF Bool ↦ (p true).toReal) (hloc 0 sT sF hagree)
    have ht : (ζ4b 0 sT true).toReal = 1 / 2 := by
      change ((if sT 1 then PMF.uniformFintype Bool else pBern4b) true).toReal = 1 / 2
      simp [sT]
    have hf : (ζ4b 0 sF true).toReal = 1 / 8 := by
      change ((if sF 1 then PMF.uniformFintype Bool else pBern4b) true).toReal = 1 / 8
      simp [sF, pBern4b, bernBoolPMF_toReal]
    linarith
  refine ⟨⊤, mdp4b, ζ4b, 0, 1 / 1000, 1, 2, 1, 1 / 2, q.toMeasure, connected_top_fin2,
    by norm_num, zero_le_one, by norm_num, by norm_num, by norm_num, hprob_ν, hMC,
    ζ4b_isPolicySigmaRegular, hnot_loc, mdp4b_isQDecay_ζ4b, fun K₂ hK₂ T_eval ↦ ?_⟩
  obtain ⟨hξ_pos, hξ_le⟩ := mdp4b_xiMix_bounds (by norm_num : (0 : ℝ) ≤ 2) 0
  set ξ : ℝ := mdp4b.xiMix 2 0
  set H : ℝ := 2 / ((1 - mdp4b.γ) * ξ)
  have hγ_eq : mdp4b.γ = 1 / 10 := rfl
  have h1mg : 1 - mdp4b.γ = 9 / 10 := by rw [hγ_eq]; norm_num
  have hH_lb : 80 / 9 ≤ H := by
    dsimp only [H]
    rw [h1mg, le_div_iff₀ (mul_pos (by norm_num) hξ_pos)]
    linarith
  have hH_pos : 0 < H := by linarith
  set h_star : ℝ := 1 + 2 * hLift4b
  set u_star : ℝ := 10 / 9 + (20 / 9 : ℝ) * hLift4b
  set B₀ : ℝ := mdp4b.tdEffRewardBound 1 / (1 - mdp4b.γ)
  have hhLift_nn : 0 ≤ hLift4b := by
    dsimp only [hLift4b]
    split_ifs
    · exact Real.log_nonneg one_le_two
    · exact hBern4b_nonneg
  have hhLift_le : hLift4b ≤ Real.log 2 := by
    dsimp only [hLift4b]
    split_ifs
    · exact le_rfl
    · exact hBern4b_le_log_two
  have hB₀_eq : B₀ = 10 / 9 + (20 / 9 : ℝ) * Real.log 2 := by
    rw [show B₀ = mdp4b.tdEffRewardBound 1 / (1 - mdp4b.γ) from rfl, mdp4b_tdEffRewardBound_one,
      h1mg]
    ring
  have hu_nn : 0 ≤ u_star := by positivity
  have hu_le : u_star ≤ B₀ := by rw [hB₀_eq]; dsimp only [u_star]; linarith
  have hB₀_nn : 0 ≤ B₀ := hu_nn.trans hu_le
  let d4b : BHLoc4b → ℝ := fun z_loc ↦
    ∑ z ∈ Finset.univ.filter (fun z ↦ proj4b z = z_loc), (q z).toReal
  have hd4b_sum : ∑ z_loc : BHLoc4b, d4b z_loc = 1 := by
    dsimp only [d4b]
    rw [Finset.sum_fiberwise_of_maps_to (fun z _ ↦ Finset.mem_univ (proj4b z))]
    exact PMF.sum_toReal_eq_one q
  have hd4b_lb : ∀ z_loc : BHLoc4b, 5 / 32 ≤ d4b z_loc := fun z_loc ↦ by
    dsimp only [d4b]
    have hfilt : Finset.univ.filter (fun z : Z4b ↦ proj4b z = z_loc) =
        Finset.univ.filter (fun z : Z4b ↦
          z.1 0 = z_loc.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩ ∧
            z.2 0 = z_loc.2 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj4b,
        Prod.ext_iff, funext_iff, Subtype.forall, mem_hopNhd_top_fin2_zero]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0 rfl, h2 0 rfl⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ hj ▸ h1, fun j hj ↦ hj ▸ h2⟩⟩
    rw [hfilt]
    let b₀ : Bool := z_loc.1 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩
    let c₀ : Bool := z_loc.2 ⟨0, self_mem_hopNhd (⊤ : SimpleGraph (Fin 2)) 0 0⟩
    let sT : State4b := fun k ↦ if k = 0 then b₀ else true
    let sF : State4b := fun k ↦ if k = 0 then b₀ else false
    let aT : Action4b := fun k ↦ if k = 0 then c₀ else true
    let aF : Action4b := fun k ↦ if k = 0 then c₀ else false
    have hmemTT : (sT, aT) ∈ Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀) := by
      simp [sT, aT]
    have hmemTF : (sT, aF) ∈ Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀) := by
      simp [sT, aF]
    have hmemFT : (sF, aT) ∈ Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀) := by
      simp [sF, aT]
    have hmemFF : (sF, aF) ∈ Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀) := by
      simp [sF, aF]
    have hne_TF : (sT, aT) ≠ (sT, aF) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.2 1) h
      simp [aT, aF] at this
    have hne_FT : (sT, aT) ≠ (sF, aT) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.1 1) h
      simp [sT, sF] at this
    have hne_FF : (sT, aT) ≠ (sF, aF) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.1 1) h
      simp [sT, sF] at this
    have hne_TF_FT : (sT, aF) ≠ (sF, aT) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.1 1) h
      simp [sT, sF] at this
    have hne_TF_FF : (sT, aF) ≠ (sF, aF) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.1 1) h
      simp [sT, sF] at this
    have hne_FT_FF : (sF, aT) ≠ (sF, aF) := fun h ↦ by
      have := congrArg (fun z : Z4b ↦ z.2 1) h
      simp [aT, aF] at this
    have hpair4 : ({(sT, aT), (sT, aF), (sF, aT), (sF, aF)} : Finset Z4b) ⊆
        Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hqTT : (q (sT, aT)).toReal = 1 / 16 := by
      rw [hq_apply, toReal_jointPolicyDist_apply, Fin.prod_univ_two]
      change (1 / 4 : ℝ) * (((if sT 1 then PMF.uniformFintype Bool else pBern4b) (aT 0)).toReal *
        (PMF.uniformFintype Bool (aT 1)).toReal) = 1 / 16
      simp only [sT, toReal_uniformFintype_bool]
      norm_num
    have hqTF : (q (sT, aF)).toReal = 1 / 16 := by
      rw [hq_apply, toReal_jointPolicyDist_apply, Fin.prod_univ_two]
      change (1 / 4 : ℝ) * (((if sT 1 then PMF.uniformFintype Bool else pBern4b) (aF 0)).toReal *
        (PMF.uniformFintype Bool (aF 1)).toReal) = 1 / 16
      simp only [sT, toReal_uniformFintype_bool]
      norm_num
    have hqFT : 1 / 64 ≤ (q (sF, aT)).toReal := by
      rw [hq_apply, toReal_jointPolicyDist_apply, Fin.prod_univ_two]
      change 1 / 64 ≤ (1 / 4 : ℝ) *
        (((if sF 1 then PMF.uniformFintype Bool else pBern4b) (aT 0)).toReal *
          (PMF.uniformFintype Bool (aT 1)).toReal)
      simp only [sF, toReal_uniformFintype_bool, pBern4b]
      cases aT 0 <;> simp [bernBoolPMF_toReal] <;> norm_num
    have hqFF : 1 / 64 ≤ (q (sF, aF)).toReal := by
      rw [hq_apply, toReal_jointPolicyDist_apply, Fin.prod_univ_two]
      change 1 / 64 ≤ (1 / 4 : ℝ) *
        (((if sF 1 then PMF.uniformFintype Bool else pBern4b) (aF 0)).toReal *
          (PMF.uniformFintype Bool (aF 1)).toReal)
      simp only [sF, toReal_uniformFintype_bool, pBern4b]
      cases aF 0 <;> simp [bernBoolPMF_toReal] <;> norm_num
    have hsum4 : (q (sT, aT)).toReal + ((q (sT, aF)).toReal +
          ((q (sF, aT)).toReal + (q (sF, aF)).toReal)) ≤
        ∑ z ∈ Finset.univ.filter (fun z : Z4b ↦ z.1 0 = b₀ ∧ z.2 0 = c₀), (q z).toReal := by
      have hnot1 : (sT, aT) ∉ ({(sT, aF), (sF, aT), (sF, aF)} : Finset Z4b) := by
        simp [hne_TF, hne_FT, hne_FF]
      have hnot2 : (sT, aF) ∉ ({(sF, aT), (sF, aF)} : Finset Z4b) := by
        simp [hne_TF_FT, hne_TF_FF]
      have h4eq : ∑ z ∈ ({(sT, aT), (sT, aF), (sF, aT), (sF, aF)} : Finset Z4b), (q z).toReal =
          (q (sT, aT)).toReal + ((q (sT, aF)).toReal +
            ((q (sF, aT)).toReal + (q (sF, aF)).toReal)) := by
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair hne_FT_FF]
      rw [← h4eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpair4 fun _ _ _ ↦ ENNReal.toReal_nonneg
    linarith
  set K_err : ℝ := (66 / 5 : ℝ) * B₀ ^ 2 + (1 / 100 : ℝ) * B₀ ^ 2
  have hK_err_nn : 0 ≤ K_err := by positivity
  set A_const : ℝ := (1 + 4 * H) * B₀ ^ 2 + K_err * H ^ 2 + 4 * K₂ * B₀ ^ 2
  have hA_nn : 0 ≤ A_const := by positivity
  set k : ℕ := max (max (Nat.ceil (65536 * A_const) + 1) 1) T_eval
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
  let Δ : ℕ → (Fin (T + 1) → Z4b) → BHLoc4b → ℝ := fun t w z ↦
    mdp4b.betaHopTDValueIter 0 0 1 ζ4b α (extendPrefixTraj T w) t z - u_star
  let e : ℕ → ℝ := fun t ↦ ∑ z : BHLoc4b, iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
  have hΔ_bd : ∀ t w z, |Δ t w z| ≤ B₀ := fun t w z ↦ by
    have h0 := mdp4b.betaHopTDValueIter_nonneg zero_le_one ζ4b hα_01 (extendPrefixTraj T w) t z
    have h1 := mdp4b.betaHopTDValueIter_le zero_le_one ζ4b hα_01 (extendPrefixTraj T w) t z
    dsimp only [Δ]
    exact abs_le.mpr ⟨by linarith only [h0, hu_le], by linarith only [h1, hu_nn]⟩
  have hΔ_sq_bd : ∀ t w z, (Δ t w z) ^ 2 ≤ B₀ ^ 2 := fun t w z ↦
    (sq_abs (Δ t w z)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd t w z) 2)
  have he_bd : ∀ t : ℕ, 1 ≤ t → e t ≤ 4 * B₀ ^ 2 := fun t _ ↦ by
    dsimp only [e]
    calc ∑ z : BHLoc4b, iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
        ≤ ∑ _z : BHLoc4b, B₀ ^ 2 := Finset.sum_le_sum fun z _ ↦
            (iidPrefixExpect_le q fun w ↦ hΔ_sq_bd t w z).trans_eq (iidPrefixExpect_const q T _)
      _ = 4 * B₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, natCard_BHLoc4b,
            nsmul_eq_mul]
          ring
  have hΔ_indep : ∀ (t : ℕ) (ht : t ≤ T) (m : Fin (T + 1)) (hm : t < m.val)
      (z : BHLoc4b) (w₁ w₂ : Fin (T + 1) → Z4b),
      (∀ s : Fin (T + 1), s ≠ m → w₁ s = w₂ s) → Δ t w₁ z = Δ t w₂ z := by
    intro t ht m hm z w₁ w₂ hww
    dsimp only [Δ]
    have hcongr := mdp4b.betaHopTDValueIter_congr_le (β := 0) (i := 0) (τ := 1) ζ4b α
      (x := extendPrefixTraj T w₁) (y := extendPrefixTraj T w₂) (t := t) fun s hs ↦ by
        have hsT : s ≤ T := hs.trans ht
        rw [extendPrefixTraj_def, extendPrefixTraj_def]
        dsimp only
        rw [dite_eq_left (Nat.lt_succ_of_le hsT), dite_eq_left (Nat.lt_succ_of_le hsT)]
        exact hww ⟨s, Nat.lt_succ_of_le hsT⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
    rw [hcongr]
  have hΔ_lag_step : ∀ (t : ℕ) (w : Fin (T + 1) → Z4b) (z : BHLoc4b),
      |Δ (t + 1) w z - Δ t w z| ≤ α t * B₀ := fun t w z ↦ by
    dsimp only [Δ]
    rw [sub_sub_sub_cancel_right, mdp4b.betaHopTDValueIter_succ, mdp4b.betaHopTDStep_def]
    split_ifs with hmatch
    · rw [← hmatch]
      set x := extendPrefixTraj T w
      have hB₀' : mdp4b.tdEffRewardBound 1 / (1 - mdp4b.γ) = B₀ := rfl
      have hrw : (1 - α t) * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t z +
            α t * (mdp4b.tdEffReward 0 0 1 ζ4b z +
              mdp4b.γ * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t (proj4b (x (t + 1)))) -
            mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t z =
          α t * ((mdp4b.tdEffReward 0 0 1 ζ4b z +
              mdp4b.γ * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t (proj4b (x (t + 1)))) -
              mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t z) := by ring
      change |(1 - α t) * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t z +
            α t * (mdp4b.tdEffReward 0 0 1 ζ4b z +
              mdp4b.γ * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t (proj4b (x (t + 1)))) -
            mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t z| ≤ α t * B₀
      rw [hrw, abs_mul, abs_of_nonneg (hα_01 t).1]
      have hu0 := mdp4b.betaHopTDValueIter_nonneg zero_le_one ζ4b hα_01 x t z
      have hu1 := mdp4b.betaHopTDValueIter_le zero_le_one ζ4b hα_01 x t z
      have hv0 := add_nonneg (mdp4b.tdEffReward_nonneg zero_le_one ζ4b z)
        (mul_nonneg mdp4b.γ_nonneg
          (mdp4b.betaHopTDValueIter_nonneg zero_le_one ζ4b hα_01 x t (proj4b (x (t + 1)))))
      have hv1 : mdp4b.tdEffReward 0 0 1 ζ4b z +
          mdp4b.γ * mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x t (proj4b (x (t + 1))) ≤ B₀ :=
        (add_le_add (mdp4b.tdEffReward_le zero_le_one ζ4b _)
          (mul_le_mul_of_nonneg_left (mdp4b.betaHopTDValueIter_le zero_le_one ζ4b hα_01 x t _)
            mdp4b.γ_nonneg)).trans_eq (by rw [← hB₀', h1mg, hγ_eq]; ring)
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (hα_01 t).1
    · rw [sub_self, abs_zero]
      exact mul_nonneg (hα_01 t).1 hB₀_nn
  have hrec : ∀ t : ℕ, 1 ≤ t → t < T →
      e (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * e t + K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 := by
    intro t ht1 htT
    let it : Fin (T + 1) := ⟨t, Nat.lt_succ_of_lt htT⟩
    let it1 : Fin (T + 1) := ⟨t + 1, Nat.succ_lt_succ htT⟩
    let Z₀ : (Fin (T + 1) → Z4b) → BHLoc4b := fun w ↦ proj4b (w it)
    let Z₁ : (Fin (T + 1) → Z4b) → BHLoc4b := fun w ↦ proj4b (w it1)
    let w_e : ℝ := ∑ z : BHLoc4b, d4b z * iidPrefixExpect q (fun w ↦ (Δ t w z) ^ 2)
    have hZ₀_indep : ∀ w₁ w₂ : Fin (T + 1) → Z4b,
        (∀ s : Fin (T + 1), s ≠ it1 → w₁ s = w₂ s) → Z₀ w₁ = Z₀ w₂ := fun w₁ w₂ hww ↦ by
      dsimp only [Z₀]
      rw [hww it (Fin.ne_of_val_ne (by dsimp only [it, it1]; omega))]
    have hsum_diff : ∀ w : Fin (T + 1) → Z4b,
        (∑ z : BHLoc4b, ((Δ (t + 1) w z) ^ 2 - (Δ t w z) ^ 2)) =
          (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2 := fun w ↦ by
      rw [Finset.sum_eq_single (Z₀ w)]
      · intro z _ hz
        have hstep : Δ (t + 1) w z = Δ t w z := by
          dsimp only [Δ]
          rw [mdp4b.betaHopTDValueIter_succ, mdp4b.betaHopTDStep_def]
          have hneq : z ≠ betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool)
              0 0 (extendPrefixTraj T w t) := by
            rwa [extendPrefixTraj_of_le_4b T w htT.le]
          rw [ite_eq_right hneq]
        rw [hstep, sub_self]
      · exact fun hmem ↦ absurd (Finset.mem_univ (Z₀ w)) hmem
    have he_diff : e (t + 1) - e t =
        iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) := by
      dsimp only [e]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← iidPrefixExpect_sub]
      rw [← iidPrefixExpect_sum]
      exact congrArg (iidPrefixExpect q) (funext hsum_diff)
    have hstep_Z₀ : ∀ w : Fin (T + 1) → Z4b,
        (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2 =
          (-2 * α t + (α t) ^ 2) * (Δ t w (Z₀ w)) ^ 2 +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) * (Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            (α t) ^ 2 * ((1 / 10 : ℝ) * Δ t w (Z₁ w)) ^ 2 := fun w ↦ by
      have hx_t : extendPrefixTraj T w t = w it := extendPrefixTraj_of_le_4b T w htT.le
      have hx_t1 : extendPrefixTraj T w (t + 1) = w it1 := extendPrefixTraj_of_le_4b T w htT
      have hupd : Δ (t + 1) w (Z₀ w) =
          (1 - α t) * Δ t w (Z₀ w) + α t * ((1 / 10 : ℝ) * Δ t w (Z₁ w)) := by
        have hu_fix : u_star = h_star + (1 / 10 : ℝ) * u_star := by
          dsimp only [u_star, h_star]
          ring
        set U₀ : ℝ := mdp4b.betaHopTDValueIter 0 0 1 ζ4b α (extendPrefixTraj T w) t (Z₀ w)
        set U₁ : ℝ := mdp4b.betaHopTDValueIter 0 0 1 ζ4b α (extendPrefixTraj T w) t (Z₁ w)
        have hΔ0 : Δ t w (Z₀ w) = U₀ - u_star := rfl
        have hΔ1 : Δ t w (Z₁ w) = U₁ - u_star := rfl
        have hr0 : mdp4b.tdEffReward 0 0 1 ζ4b (Z₀ w) = h_star := mdp4b_tdEffReward_ζ4b (Z₀ w)
        have hΔsucc : Δ (t + 1) w (Z₀ w) =
            (1 - α t) * U₀ + α t * (h_star + (1 / 10 : ℝ) * U₁) - u_star := by
          dsimp only [Δ, Z₀, Z₁, proj4b]
          rw [mdp4b.betaHopTDValueIter_succ, mdp4b.betaHopTDStep_def, hx_t, hx_t1,
            ite_eq_left rfl, hγ_eq, ← hr0]
          rfl
        rw [hΔsucc, hΔ0, hΔ1]
        calc (1 - α t) * U₀ + α t * (h_star + (1 / 10 : ℝ) * U₁) - u_star
            = (1 - α t) * (U₀ - u_star) + α t * ((1 / 10 : ℝ) * (U₁ - u_star)) +
                α t * (h_star + (1 / 10 : ℝ) * u_star - u_star) := by ring
          _ = (1 - α t) * (U₀ - u_star) + α t * ((1 / 10 : ℝ) * (U₁ - u_star)) := by
              rw [← hu_fix, sub_self, mul_zero, add_zero]
      rw [hupd]
      ring
    have hexp_cross : iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) ≤
        (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * w_e := by
      have heval := iidPrefixExpect_eval_eq_sum q it1
        (fun z w ↦ Δ t w (Z₀ w) * Δ t w (proj4b z)) fun z w₁ w₂ hww ↦ by
          have hz := hZ₀_indep w₁ w₂ hww
          have hd1 := hΔ_indep t htT.le it1 (by dsimp only [it1]; omega) (Z₀ w₂) w₁ w₂ hww
          have hd2 := hΔ_indep t htT.le it1 (by dsimp only [it1]; omega) (proj4b z) w₁ w₂ hww
          rw [hz, hd1, hd2]
      have hterm : ∀ z : Z4b,
          iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4b z)) ≤
            (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
              (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (proj4b z)) ^ 2) := fun z ↦ by
        rw [← iidPrefixExpect_smul, ← iidPrefixExpect_smul, ← iidPrefixExpect_add]
        exact iidPrefixExpect_le q fun w ↦ by
          nlinarith only [sq_nonneg (Δ t w (Z₀ w) - Δ t w (proj4b z))]
      have hsum_w : ∑ z : Z4b, (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ t w (proj4b z)) ^ 2) =
          w_e := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Z4b ↦ proj4b z)
          (fun z _ ↦ Finset.mem_univ (proj4b z))]
        refine Finset.sum_congr rfl fun z_loc _ ↦ ?_
        have hcong : ∑ z ∈ Finset.univ.filter (fun z : Z4b ↦ proj4b z = z_loc),
              (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ t w (proj4b z)) ^ 2) =
            ∑ z ∈ Finset.univ.filter (fun z : Z4b ↦ proj4b z = z_loc),
              (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ t w z_loc) ^ 2) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
        rw [hcong, ← Finset.sum_mul]
      calc iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w))
          = ∑ z : Z4b, (q z).toReal *
              iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4b z)) := by
            rw [show (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) =
              (fun w ↦ Δ t w (Z₀ w) * Δ t w (proj4b (w it1))) from rfl, heval]
        _ ≤ ∑ z : Z4b, (q z).toReal *
              ((1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
                (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (proj4b z)) ^ 2)) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hterm z) ENNReal.toReal_nonneg
        _ = (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) *
              ∑ z : Z4b, (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ t w (proj4b z)) ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (1 / 2 : ℝ),
              ← Finset.mul_sum]
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        _ = (1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * w_e := by
            rw [hsum_w]
    have hexp_sq : iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w)) ^ 2) ≤
        ((1 / 10 : ℝ) * B₀) ^ 2 := by
      refine (iidPrefixExpect_le q fun w ↦ ?_).trans_eq (iidPrefixExpect_const q T _)
      have habs : |(1 / 10 : ℝ) * Δ t w (Z₁ w)| ≤ (1 / 10 : ℝ) * B₀ := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (hΔ_bd _ _ _) (by norm_num)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    have hZ₀_lb : w_e - 4 * B₀ ^ 2 * α (t - 1) ≤
        iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
      have hlag_pt : ∀ (w : Fin (T + 1) → Z4b) (z : BHLoc4b),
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
      let w_e_prev : ℝ :=
        ∑ z : BHLoc4b, d4b z * iidPrefixExpect q (fun w ↦ (Δ (t - 1) w z) ^ 2)
      have hw_lag : w_e ≤ w_e_prev + 2 * B₀ ^ 2 * α (t - 1) := by
        have hd4b_nn : ∀ z : BHLoc4b, 0 ≤ d4b z := fun z ↦ (by linarith only [hd4b_lb z])
        calc w_e ≤ ∑ z : BHLoc4b, d4b z *
                iidPrefixExpect q (fun w ↦ (Δ (t - 1) w z) ^ 2 + 2 * B₀ ^ 2 * α (t - 1)) :=
              Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                (iidPrefixExpect_le q fun w ↦ by linarith only [(hlag_pt w z).2]) (hd4b_nn z)
          _ = w_e_prev + (∑ z : BHLoc4b, d4b z) * (2 * B₀ ^ 2 * α (t - 1)) := by
              simp only [iidPrefixExpect_add, iidPrefixExpect_const, mul_add,
                Finset.sum_add_distrib, ← Finset.sum_mul]
              rfl
          _ = w_e_prev + 2 * B₀ ^ 2 * α (t - 1) := by rw [hd4b_sum, one_mul]
      have hlag_exp : iidPrefixExpect q (fun w ↦ (Δ (t - 1) w (Z₀ w)) ^ 2) = w_e_prev := by
        have heval := iidPrefixExpect_eval_eq_sum q it
          (fun z w ↦ (Δ (t - 1) w (proj4b z)) ^ 2) fun z w₁ w₂ hww ↦ by
            have hd := hΔ_indep (t - 1) (by omega) it (by dsimp only [it]; omega)
              (proj4b z) w₁ w₂ hww
            rw [hd]
        rw [show (fun w ↦ (Δ (t - 1) w (Z₀ w)) ^ 2) =
          (fun w ↦ (Δ (t - 1) w (proj4b (w it))) ^ 2) from rfl, heval]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Z4b ↦ proj4b z)
          (fun z _ ↦ Finset.mem_univ (proj4b z))]
        refine Finset.sum_congr rfl fun z_loc _ ↦ ?_
        have hcong : ∑ z ∈ Finset.univ.filter (fun z : Z4b ↦ proj4b z = z_loc),
              (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ (t - 1) w (proj4b z)) ^ 2) =
            ∑ z ∈ Finset.univ.filter (fun z : Z4b ↦ proj4b z = z_loc),
              (q z).toReal * iidPrefixExpect q (fun w ↦ (Δ (t - 1) w z_loc) ^ 2) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
        rw [hcong, ← Finset.sum_mul]
      have h1 : w_e_prev - 2 * B₀ ^ 2 * α (t - 1) ≤
          iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
        rw [← hlag_exp, ← iidPrefixExpect_const q T (2 * B₀ ^ 2 * α (t - 1)), ← iidPrefixExpect_sub]
        exact iidPrefixExpect_le q fun w ↦ (hlag_pt w (Z₀ w)).1
      linarith only [hw_lag, h1]
    have hαt0 : 0 ≤ α t := (hα_bds t).1
    have hαt4 : α t ≤ 1 / 4 := (hα_bds t).2
    have hexp_main : iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) ≤
        (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
          (1 / 10 : ℝ) * α t * w_e + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀) ^ 2 := by
      have hexpand : iidPrefixExpect q (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) =
          (-2 * α t + (α t) ^ 2) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) *
              iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            (α t) ^ 2 * iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w)) ^ 2) := by
        rw [show (fun w ↦ (Δ (t + 1) w (Z₀ w)) ^ 2 - (Δ t w (Z₀ w)) ^ 2) =
          fun w ↦ (-2 * α t + (α t) ^ 2) * (Δ t w (Z₀ w)) ^ 2 +
            2 * α t * (1 - α t) * (1 / 10 : ℝ) * (Δ t w (Z₀ w) * Δ t w (Z₁ w)) +
            (α t) ^ 2 * ((1 / 10 : ℝ) * Δ t w (Z₁ w)) ^ 2 from funext hstep_Z₀]
        simp_rw [iidPrefixExpect_add, iidPrefixExpect_smul]
      rw [hexpand]
      have hc1 : 0 ≤ 2 * α t * (1 - α t) * (1 / 10 : ℝ) := by
        have h1mα : 0 ≤ 1 - α t := by linarith only [hαt4]
        positivity
      have hw_nn : 0 ≤ w_e := Finset.sum_nonneg fun z _ ↦
        mul_nonneg (by linarith only [hd4b_lb z]) (iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _)
      have hterm1 : 2 * α t * (1 - α t) * (1 / 10 : ℝ) *
            iidPrefixExpect q (fun w ↦ Δ t w (Z₀ w) * Δ t w (Z₁ w)) ≤
          α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            (1 / 10 : ℝ) * α t * w_e := by
        have hmul := mul_le_mul_of_nonneg_left hexp_cross hc1
        have hexp1 : 2 * α t * (1 - α t) * (1 / 10 : ℝ) *
              ((1 / 2 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) + (1 / 2 : ℝ) * w_e) =
            α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
              2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * w_e) := by ring
        have hcomp : 2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * w_e) ≤
            (1 / 10 : ℝ) * α t * w_e := by
          have h1mα_le : 1 - α t ≤ 1 := by linarith only [hαt0]
          calc 2 * α t * (1 - α t) * (1 / 10 : ℝ) * ((1 / 2 : ℝ) * w_e)
              = (1 / 10 : ℝ) * (α t * w_e) * (1 - α t) := by ring
            _ ≤ (1 / 10 : ℝ) * (α t * w_e) * 1 :=
                mul_le_mul_of_nonneg_left h1mα_le (by positivity)
            _ = (1 / 10 : ℝ) * α t * w_e := by ring
        linarith only [hmul, hexp1, hcomp]
      have hterm2 : (-2 * α t + (α t) ^ 2 + α t * (1 - α t) * (1 / 10 : ℝ)) *
            iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) ≤
          (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by
        have hEZ0_nn : 0 ≤ iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) :=
          iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _
        refine mul_le_mul_of_nonneg_right ?_ hEZ0_nn
        nlinarith only [hαt0, hαt4]
      have hterm3 : (α t) ^ 2 * iidPrefixExpect q (fun w ↦ ((1 / 10 : ℝ) * Δ t w (Z₁ w)) ^ 2) ≤
          (α t) ^ 2 * ((1 / 10 : ℝ) * B₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
      have hterm12_eq : (-2 * α t + (α t) ^ 2) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) +
            α t * (1 - α t) * (1 / 10 : ℝ) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) =
          (-2 * α t + (α t) ^ 2 + α t * (1 - α t) * (1 / 10 : ℝ)) *
            iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) := by ring
      linarith only [hterm1, hterm2, hterm3, hterm12_eq]
    have hcoeff_bd : (-(33 / 20 : ℝ) * α t) * iidPrefixExpect q (fun w ↦ (Δ t w (Z₀ w)) ^ 2) ≤
        (-(33 / 20 : ℝ) * α t) * (w_e - 4 * B₀ ^ 2 * α (t - 1)) :=
      mul_le_mul_of_nonpos_left hZ₀_lb (by linarith only [hαt0])
    have hw_ge_e : (5 / 32 : ℝ) * e t ≤ w_e := by
      dsimp only [e, w_e]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_right (hd4b_lb z) (iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _)
    have h31 : 2 / ((t : ℝ) + t₀) ≤ (31 / 128 : ℝ) * α t := by
      have hα_eq : α t = H / ((t : ℝ) + t₀) := rfl
      rw [hα_eq, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith only [hH_lb]) (by positivity)
    have he_nn : 0 ≤ e t := Finset.sum_nonneg fun z _ ↦
      iidPrefixExpect_nonneg q fun w ↦ sq_nonneg _
    have hα_eq : α t = H / ((t : ℝ) + t₀) := rfl
    have hα_mul : α t * α (t - 1) ≤ 2 * (H / ((t : ℝ) + t₀)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hα_lag t ht1) hαt0
      rw [hα_eq] at hmul
      exact hmul.trans_eq (by ring)
    have hα_sq : (α t) ^ 2 = (H / ((t : ℝ) + t₀)) ^ 2 := rfl
    have hK_err_bd : (33 / 5 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) +
          ((1 / 10 : ℝ) * B₀) ^ 2 * (α t) ^ 2 ≤ K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 := by
      have hrew : K_err * H ^ 2 / ((t : ℝ) + t₀) ^ 2 =
          ((33 / 5 : ℝ) * B₀ ^ 2 * 2 + (1 / 100 : ℝ) * B₀ ^ 2) *
            (H / ((t : ℝ) + t₀)) ^ 2 := by
        rw [mul_div_assoc, ← div_pow]
        dsimp only [K_err]
        ring
      have hterm_lag : (33 / 5 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) ≤
          (33 / 5 : ℝ) * B₀ ^ 2 * (2 * (H / ((t : ℝ) + t₀)) ^ 2) :=
        mul_le_mul_of_nonneg_left hα_mul (by positivity)
      rw [hrew, hα_sq]
      linarith only [hterm_lag, show ((1 / 10 : ℝ) * B₀) ^ 2 * (H / ((t : ℝ) + t₀)) ^ 2 =
        (1 / 100 : ℝ) * B₀ ^ 2 * (H / ((t : ℝ) + t₀)) ^ 2 by ring]
    have hwe_term : -(31 / 20 : ℝ) * (α t * w_e) ≤ -(31 / 128 : ℝ) * (α t * e t) := by
      have h1 := mul_le_mul_of_nonneg_left hw_ge_e hαt0
      linarith only [h1]
    have hrew1 : (-(33 / 20 : ℝ) * α t) * (w_e - 4 * B₀ ^ 2 * α (t - 1)) +
          (1 / 10 : ℝ) * α t * w_e + (α t) ^ 2 * ((1 / 10 : ℝ) * B₀) ^ 2 =
        -(31 / 20 : ℝ) * (α t * w_e) +
          ((33 / 5 : ℝ) * B₀ ^ 2 * (α t * α (t - 1)) + ((1 / 10 : ℝ) * B₀) ^ 2 * (α t) ^ 2) := by
      ring
    have hneg : -(31 / 128 : ℝ) * (α t * e t) ≤ -(2 / ((t : ℝ) + t₀)) * e t := by
      have hmul := mul_le_mul_of_nonneg_right h31 he_nn
      have hassoc : (31 / 128 : ℝ) * α t * e t = (31 / 128 : ℝ) * (α t * e t) := by ring
      linarith only [hmul, hassoc]
    have hrew2 : (1 - 2 / ((t : ℝ) + t₀)) * e t = e t - 2 / ((t : ℝ) + t₀) * e t := by ring
    linarith only [he_diff, hexp_main, hcoeff_bd, hrew1, hwe_term, hK_err_bd, hneg, hrew2]
  have he_all : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      e t ≤ max ((1 + t₀) * (4 * B₀ ^ 2)) (K_err * H ^ 2) / ((t : ℝ) + t₀) := by
    let e' : ℕ → ℝ := fun t ↦ if t ≤ T then e t else 0
    have he'_bd : ∀ t : ℕ, 1 ≤ t → e' t ≤ 4 * B₀ ^ 2 := fun t ht ↦ by
      dsimp only [e']
      split_ifs with htT
      · exact he_bd t ht
      · positivity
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
          have he_nn : 0 ≤ e t := Finset.sum_nonneg fun z _ ↦
            iidPrefixExpect_nonneg q fun w ↦ sq_nonneg _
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
  have heT_le : e T ≤ 1 / 16384 := by
    have hbd := he_all T hT1 le_rfl
    have hnum : max ((1 + t₀) * (4 * B₀ ^ 2)) (K_err * H ^ 2) ≤ (T : ℝ) / 16384 := by
      have h1 : (1 + t₀) * (4 * B₀ ^ 2) ≤ 4 * A_const * (k : ℝ) := by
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
        have hA1 : (1 + t₀) * B₀ ^ 2 ≤ A_const * (k : ℝ) := by
          dsimp only [A_const]
          linarith only [hstepA, hfirst, hlast]
        linarith only [hA1]
      have h2 : K_err * H ^ 2 ≤ 4 * A_const * (k : ℝ) := by
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hfirst : K_err * H ^ 2 ≤ K_err * H ^ 2 * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hk_real
        have hother : 0 ≤ ((1 + 4 * H) * B₀ ^ 2 + 4 * K₂ * B₀ ^ 2) * (k : ℝ) := by positivity
        have hA2 : K_err * H ^ 2 ≤ A_const * (k : ℝ) := by
          dsimp only [A_const]
          linarith only [hfirst, hother]
        have hkA : 0 ≤ A_const * (k : ℝ) := by positivity
        linarith only [hA2, hkA]
      have hA_le : 65536 * A_const ≤ (k : ℝ) := by
        have hc : 65536 * A_const ≤ (Nat.ceil (65536 * A_const) : ℝ) := Nat.le_ceil _
        have hkn : Nat.ceil (65536 * A_const) ≤ k :=
          le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        exact hc.trans (by exact_mod_cast hkn)
      have hk_sq : (T : ℝ) = (k : ℝ) * (k : ℝ) := by dsimp only [T]; push_cast; ring
      have hAk : 4 * A_const * (k : ℝ) ≤ (T : ℝ) / 16384 := by
        rw [hk_sq, le_div_iff₀ (by norm_num)]
        nlinarith only [hA_le, Nat.cast_nonneg (α := ℝ) k]
      exact (max_le h1 h2).trans hAk
    calc e T ≤ max ((1 + t₀) * (4 * B₀ ^ 2)) (K_err * H ^ 2) / ((T : ℝ) + t₀) := hbd
      _ ≤ ((T : ℝ) / 16384) / (T : ℝ) :=
          div_le_div₀ (by positivity) hnum (Nat.cast_pos.mpr hT1) (by linarith only [ht₀_pos])
      _ = 1 / 16384 := by
          have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT1).ne'
          field_simp [hT_ne]
  let s₀ : State4b := fun _ ↦ false
  let a₀ : Action4b := fun _ ↦ false
  let z₀ : BHLoc4b := proj4b (s₀, a₀)
  have hz₀_sq : iidPrefixExpect q (fun w ↦ (Δ T w z₀) ^ 2) ≤ 1 / 16384 := by
    have hle : iidPrefixExpect q (fun w ↦ (Δ T w z₀) ^ 2) ≤ e T :=
      Finset.single_le_sum (f := fun z : BHLoc4b ↦ iidPrefixExpect q (fun w ↦ (Δ T w z) ^ 2))
        (fun z _ ↦ iidPrefixExpect_nonneg q fun _ ↦ sq_nonneg _) (Finset.mem_univ z₀)
    exact hle.trans heT_le
  have hbad_prob : (markovChainLaw q.toMeasure
        (Matrix.rowStochastic.toKernel (mdp4b.stateActionRowStochastic ζ4b))).real
      {x : ℕ → Z4b | 1 / 4096 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} ≤ 1 / 4 := by
    have hmk := markovChainLaw_real_le_iidPrefixExpect_div q (mdp4b.stateActionRowStochastic ζ4b)
      hR_const T (fun w ↦ (Δ T w z₀) ^ 2) (fun _ ↦ sq_nonneg _) (c := 1 / 4096) (by norm_num)
    linarith only [hmk, hz₀_sq]
  have hsub : {x : ℕ → Z4b | ∀ (i : Fin 2) (s : State4b) (a : Action4b),
      |mdp4b.localQFn i 1 ζ4b s a -
        mdp4b.betaHopTD 0 i 1 ζ4b α x T
          (betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 0 i (s, a))| ≤
        (2 * (1 / 1000 : ℝ) / (1 - mdp4b.γ)) / ((0 : ℕ) + 1 : ℝ) ^ (1 : ℝ)} ⊆
      {x : ℕ → Z4b | 1 / 4096 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} := by
    intro x hx
    have hx0 := hx 0 s₀ a₀
    have hq_val0 : mdp4b.localQFn 0 1 ζ4b s₀ a₀ =
        10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b :=
      mdp4b_localQFn_zero s₀ a₀
    have htd_eq : mdp4b.betaHopTD 0 0 1 ζ4b α x T z₀ =
        Δ T (fun t ↦ x t) z₀ + 10 / 9 + (2 / 9 : ℝ) * hLift4b := by
      rw [mdp4b.betaHopTD_def]
      have hcongr : mdp4b.betaHopTDValueIter 0 0 1 ζ4b α x T =
          mdp4b.betaHopTDValueIter 0 0 1 ζ4b α (extendPrefixTraj T (fun t ↦ x t)) T :=
        mdp4b.betaHopTDValueIter_congr_le 0 0 1 ζ4b α fun k hk ↦
          (extendPrefixTraj_of_le_4b T (fun t ↦ x t) hk).symm
      rw [hcongr, betaHopLocPolicy_def]
      have h1 : betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z₀.1 1 =
          Classical.arbitrary Bool := by
        rw [betaHopLiftState_def]
        exact dite_eq_right one_notMem_hopNhd_top_fin2_zero
      have hloc : ζ4b 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z₀.1) =
          if Classical.arbitrary Bool then PMF.uniformFintype Bool else pBern4b := by
        change (if betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z₀.1 1
            then PMF.uniformFintype Bool else pBern4b) = _
        rw [h1]
      have hent : pmfShannonEntropyReal
          (ζ4b 0 (betaHopLiftState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) 0 0 z₀.1)) =
          hLift4b := by
        rw [hloc]
        dsimp only [hLift4b]
        cases Classical.arbitrary Bool <;> simp [pmfShannonEntropyReal_uniform_bool, hBern4b]
      rw [hent, Fintype.card_fin]
      dsimp only [Δ, u_star]
      ring
    have hproj_eq : betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 0 0
        (s₀, a₀) = z₀ := rfl
    rw [hproj_eq, hq_val0, htd_eq, h1mg] at hx0
    have hthr : (2 * (1 / 1000 : ℝ) / (9 / 10)) / ((0 : ℕ) + 1 : ℝ) ^ (1 : ℝ) = 1 / 450 := by
      norm_num
    rw [hthr] at hx0
    set C : ℝ := (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b - (2 / 9 : ℝ) * hLift4b
    have hrew_hx0 : |C - Δ T (fun t ↦ x t) z₀| ≤ 1 / 450 := by
      have heq : (10 / 9 + (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b) -
            (Δ T (fun t ↦ x t) z₀ + 10 / 9 + (2 / 9 : ℝ) * hLift4b) =
          C - Δ T (fun t ↦ x t) z₀ := by
        dsimp only [C]
        ring
      rwa [heq] at hx0
    have h9 : |C| = (Real.log 2 - hBern4b) / 9 := by
      dsimp only [C, hLift4b]
      split_ifs
      · have heq : (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b -
            (2 / 9 : ℝ) * Real.log 2 = -((Real.log 2 - hBern4b) / 9) := by ring
        rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith [log_two_sub_hBern4b_gt])
          (by norm_num))]
      · have heq : (1 / 9 : ℝ) * Real.log 2 + (1 / 9 : ℝ) * hBern4b -
            (2 / 9 : ℝ) * hBern4b = (Real.log 2 - hBern4b) / 9 := by ring
        rw [heq, abs_of_nonneg (div_nonneg (by linarith [log_two_sub_hBern4b_gt])
          (by norm_num))]
    have hgap_lb : 1 / 36 < |C| := by linarith only [log_two_sub_hBern4b_gt, h9]
    have htri : |C| - |Δ T (fun t ↦ x t) z₀| ≤ |C - Δ T (fun t ↦ x t) z₀| :=
      abs_sub_abs_le_abs_sub C (Δ T (fun t ↦ x t) z₀)
    have hge_abs : 1 / 64 ≤ |Δ T (fun t ↦ x t) z₀| := by
      linarith only [hgap_lb, htri, hrew_hx0]
    change 1 / 4096 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2
    nlinarith only [hge_abs, sq_abs (Δ T (fun t ↦ x t) z₀)]
  calc (markovChainLaw q.toMeasure
          (Matrix.rowStochastic.toKernel (mdp4b.stateActionRowStochastic ζ4b))).real
        {x : ℕ → Z4b | ∀ (i : Fin 2) (s : State4b) (a : Action4b),
          |mdp4b.localQFn i 1 ζ4b s a -
            mdp4b.betaHopTD 0 i 1 ζ4b α x T
              (betaHopProj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ Bool) (fun _ ↦ Bool) 0 i (s, a))| ≤
            (2 * (1 / 1000 : ℝ) / (1 - mdp4b.γ)) / ((0 : ℕ) + 1 : ℝ) ^ (1 : ℝ)}
      ≤ (markovChainLaw q.toMeasure
            (Matrix.rowStochastic.toKernel (mdp4b.stateActionRowStochastic ζ4b))).real
          {x : ℕ → Z4b | 1 / 4096 ≤ (Δ T (fun t ↦ x t) z₀) ^ 2} := measureReal_mono hsub
    _ ≤ 1 / 4 := hbad_prob
    _ < 1 - 1 / 2 := by norm_num

end Counterexample4bAnd4c

end Papers.arxiv_2211_17116
