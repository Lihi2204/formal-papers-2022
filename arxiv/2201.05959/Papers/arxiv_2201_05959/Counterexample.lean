module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, Randall Berry, "Master
   Equation for Discrete-Time Stackelberg Mean Field Games with single leader", arXiv:2201.05959
   (v1), https://arxiv.org/abs/2201.05959. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05959.MasterEquation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Private-State Equilibrium Witness and Source Discrepancy Counterexamples

Concrete two-stage (`T = 2`) Stackelberg mean-field games and transition kernels on `Fin 2` for
Deepanshu Vasal and Randall Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games
with single leader"* (`arXiv:2201.05959v1`):

1. **Joint Non-Vacuity Witness (`witnessGame`, `witnessPolicy`)**: Section III-A (`Main2.tex`
   lines 341–363) and Section IV-A (`Main2.tex` lines 465–487). Discount `1 / 2`, uniform prior
   and mean-field `(1/2, 1/2)`, separating leader transitions and `beliefUpdate`, and
   state/action-dependent payoffs jointly inhabiting `IsBackwardEquilibriumGeneratingFn`,
   `IsFeedbackSMFE`, `IsSubgameCommitmentSMFE`, and `IsCommitmentSMFE`
   (`exists_nondegenerate_privateState_smfe`).
2. **Commitment vs. Feedback Counterexample (`counterexampleGame`)**: Appendix D (`Main2.tex`
   lines 1427–1480, inductive step lines 1462–1478) and `README.md` (`## Formalization Notes`).
   Discount `4 / 5` on `Fin 2` where every `IsBackwardEquilibriumGeneratingFn` solution yields
   stage-`0` leader payoff `0` (`IsFeedbackSMFE`), whereas two-stage commitment achieves `36 / 5`
   (`not_isCommitmentSMFE_of_isBackwardEquilibriumGeneratingFn_counterexampleGame`,
   `exists_counterexample_commitmentSMFE_backwardRecursion`).
3. **Leader-State-Dependent Follower Kernel Counterexample**: Section II eq. (1) (`Main2.tex`
   line 283) and Appendix A Claim 1 (`Main2.tex` lines 1055–1061). Shows on
   `GeneralFollowerKernel` (`Fin 2`) that when $Q^f$ depends nontrivially on $x_{t-1}^l$, the joint
   next-state law fails conditional independence
   (`not_condIndep_of_leaderStateDependent_followerKernel`).
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. Two-Point Distribution and Bellman Helpers on `Fin 2` -/

/-- Uniform probability mass function $(1/2, 1/2)$ on `Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformFin2 : PMF (Fin 2) :=
  mkPMF (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by rw [Fin.sum_univ_two]; norm_num)

@[simp]
theorem toReal_uniformFin2_apply (i : Fin 2) : (uniformFin2 i).toReal = 1 / 2 :=
  toReal_mkPMF_apply _ _ _ i

section Helpers

variable (G : StackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2))
  (θ : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2))
  (σl : MarkovLeaderStrategy 2 (Fin 2) (Fin 2) (Fin 2))
  (σf_pop σf : MarkovFollowerStrategy 2 (Fin 2) (Fin 2) (Fin 2))
  (π : LeaderBelief (Fin 2)) (z zNext : MeanFieldState (Fin 2))
  (γl : LeaderPrescription (Fin 2) (Fin 2)) (γf : FollowerPrescription (Fin 2) (Fin 2))

private lemma ext3 {α β γ δ : Type*} {f g : α → β → γ → δ} (h : ∀ a b c, f a b c = g a b c) :
    f = g := funext fun a ↦ funext fun b ↦ funext (h a b)

private lemma toReal_fin2_sum (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  have h := PMF.sum_toReal_eq_one p; rwa [Fin.sum_univ_two] at h

private lemma pmf_fin2_ext_zero {p q : PMF (Fin 2)} (h : (p 0).toReal = (q 0).toReal) : p = q := by
  apply pmf_ext_toReal; intro i; fin_cases i
  · exact h
  · dsimp; linarith [toReal_fin2_sum p, toReal_fin2_sum q]

private lemma pmf_fin2_eq_pure_zero {p : PMF (Fin 2)} (h : (p 1).toReal ≤ 0) : p = PMF.pure 0 := by
  have h1 : (p 1).toReal = 0 := le_antisymm h ENNReal.toReal_nonneg
  apply pmf_fin2_ext_zero; rw [toReal_pure_apply]; norm_num; linarith [toReal_fin2_sum p]

private lemma sum_belief_prescription_eq_one :
    (∑ xl : Fin 2, ∑ al : Fin 2, (π xl).toReal * (γl xl al).toReal) = 1 := by
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

private lemma sum_af_affine (df : PMF (Fin 2)) (c₀ c₁ b : ℝ) (f : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hf : ∀ xl al af, f xl al af = (if af = 0 then c₀ else c₁) + b) :
    (∑ xl : Fin 2, ∑ al : Fin 2, ∑ af : Fin 2,
      (π xl).toReal * (df af).toReal * (γl xl al).toReal * f xl al af) =
      c₀ * (df 0).toReal + c₁ * (df 1).toReal + b := by
  have hdf := toReal_fin2_sum df
  have h_af : ∀ xl al : Fin 2, (∑ af : Fin 2,
      (π xl).toReal * (df af).toReal * (γl xl al).toReal * f xl al af) =
      ((π xl).toReal * (γl xl al).toReal) * (c₀ * (df 0).toReal + c₁ * (df 1).toReal + b) := by
    intro xl al; simp_rw [hf]; rw [Fin.sum_univ_two]; norm_num
    calc _ = ((π xl).toReal * (γl xl al).toReal) *
          (c₀ * (df 0).toReal + c₁ * (df 1).toReal + ((df 0).toReal + (df 1).toReal) * b) := by ring
      _ = _ := by rw [hdf, one_mul]
  simp_rw [h_af, ← Finset.sum_mul, sum_belief_prescription_eq_one, one_mul]

private lemma meanFieldUpdate_pure_action (a₀ : Fin 2) :
    meanFieldUpdate (fun _ _ _ af ↦ PMF.pure af) π z γl (fun _ ↦ PMF.pure a₀) = PMF.pure a₀ := by
  apply pmf_fin2_ext_zero; rw [toReal_meanFieldUpdate_apply]
  have hz := toReal_fin2_sum z; have hπ := toReal_fin2_sum π
  have h0 := toReal_fin2_sum (γl 0); have h1 := toReal_fin2_sum (γl 1)
  simp only [Fin.sum_univ_two, toReal_pure_apply]; fin_cases a₀
  · norm_num
    calc _ = ((z 0).toReal + (z 1).toReal) * ((π 0).toReal * ((γl 0 0).toReal + (γl 0 1).toReal) +
          (π 1).toReal * ((γl 1 0).toReal + (γl 1 1).toReal)) := by ring
      _ = 1 := by rw [hz, h0, h1, mul_one, mul_one, hπ, mul_one]
  · norm_num

private lemma stageFollowerBellmanObj_pure_kernel_eq (t : Fin 2)
    (hK : G.followerKernel t = fun _ _ _ af ↦ PMF.pure af)
    (Vnext : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ)
    (df : PMF (Fin 2)) (xf : Fin 2) :
    stageFollowerBellmanObj G t Vnext π z zNext γl df xf =
      ∑ xl : Fin 2, ∑ al : Fin 2, ∑ af : Fin 2, (π xl).toReal * (df af).toReal *
        (γl xl al).toReal * (G.followerReward t z xl xf al af +
          G.discount * Vnext (beliefUpdate (G.leaderKernel t) π z γl al) zNext af) := by
  rw [stageFollowerBellmanObj_def, hK]; congr 1; ext xl; congr 1; ext al; congr 1; ext af
  rw [Fin.sum_univ_two, toReal_pure_apply, toReal_pure_apply]; fin_cases af <;> norm_num

private lemma stageLeaderBellmanObj_le_of_forall_le (t : Fin 2)
    (VnextL : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ) (xl : Fin 2) (B : ℝ)
    (hB : ∀ al xl', G.leaderReward t z xl al + G.discount *
      VnextL (beliefUpdate (G.leaderKernel t) π z γl al)
        (meanFieldUpdate (G.followerKernel t) π z γl γf) xl' ≤ B) :
    stageLeaderBellmanObj G t VnextL π z γl γf xl ≤ B := by
  rw [stageLeaderBellmanObj_def]
  calc
    _ ≤ ∑ al : Fin 2, ∑ xl' : Fin 2,
          (γl xl al).toReal * (G.leaderKernel t z xl al xl').toReal * B :=
      Finset.sum_le_sum fun al _ ↦ Finset.sum_le_sum fun xl' _ ↦ mul_le_mul_of_nonneg_left
        (hB al xl') (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (∑ al : Fin 2, (γl xl al).toReal * ∑ xl' : Fin 2, (G.leaderKernel t z xl al xl').toReal) *
          B := by rw [Finset.sum_mul]; congr 1; ext al; rw [Finset.mul_sum, Finset.sum_mul]
    _ = B := by simp_rw [PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one, one_mul]

private lemma stageLeaderBellmanObj_pure_eq (t : Fin 2)
    (VnextL : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ) (xl a₀ : Fin 2)
    (hγl : γl xl = PMF.pure a₀) (Vval : ℝ) (hV : ∀ xl', VnextL (beliefUpdate (G.leaderKernel t) π z
      γl a₀) (meanFieldUpdate (G.followerKernel t) π z γl γf) xl' = Vval) :
    stageLeaderBellmanObj G t VnextL π z γl γf xl =
      G.leaderReward t z xl a₀ + G.discount * Vval := by
  rw [stageLeaderBellmanObj_def, Fin.sum_univ_two]
  have hk := fun al ↦ toReal_fin2_sum (G.leaderKernel t z xl al)
  fin_cases a₀ <;> simp only [Fin.zero_eta, Fin.mk_one] at hγl hV ⊢ <;>
    · rw [Fin.sum_univ_two, Fin.sum_univ_two, hγl, toReal_pure_apply, toReal_pure_apply]
      norm_num; rw [hV 0, hV 1, ← add_mul, hk _, one_mul]

private lemma backwardFollowerValue_two_one (xf : Fin 2) :
    backwardFollowerValue G θ 1 π z xf =
      stageFollowerInstantReward G 1 π z (θ 1 π z).1 ((θ 1 π z).2 xf) xf := by
  change backwardFollowerValue G θ (1 : Fin 2).val π z xf = _; rw [backwardFollowerValue_step]
  dsimp only [Fin.val_one]
  rw [ext3 (backwardFollowerValue_terminal G θ), stageFollowerBellmanObj_zero_continuation]

private lemma backwardLeaderValue_two_one (xl : Fin 2) :
    backwardLeaderValue G θ 1 π z xl =
      stageLeaderBellmanObj G 1 (fun _ _ _ ↦ 0) π z (θ 1 π z).1 (θ 1 π z).2 xl := by
  change backwardLeaderValue G θ (1 : Fin 2).val π z xl = _; rw [backwardLeaderValue_step]
  dsimp only [Fin.val_one]; rw [ext3 (backwardLeaderValue_terminal G θ)]

private lemma followerRewardToGo_two_one (xf : Fin 2) :
    followerRewardToGo G σl σf_pop σf 1 π z xf =
      stageFollowerInstantReward G 1 π z (σl 1 π z) (σf 1 π z xf) xf := by
  change followerRewardToGo G σl σf_pop σf (1 : Fin 2).val π z xf = _; rw [followerRewardToGo_step]
  dsimp only [Fin.val_one]
  rw [ext3 (followerRewardToGo_terminal G σl σf_pop σf), stageFollowerBellmanObj_zero_continuation]

private lemma leaderRewardToGo_two_one (xl : Fin 2) :
    leaderRewardToGo G σl σf 1 π z xl =
      stageLeaderBellmanObj G 1 (fun _ _ _ ↦ 0) π z (σl 1 π z) (σf 1 π z) xl := by
  change leaderRewardToGo G σl σf (1 : Fin 2).val π z xl = _; rw [leaderRewardToGo_step]
  dsimp only [Fin.val_one]; rw [ext3 (leaderRewardToGo_terminal G σl σf)]

private lemma isFollowerBestResponse_two_of_stage
    (V₁ : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ)
    (h1_eq : ∀ π z xf, stageFollowerInstantReward G 1 π z (σl 1 π z) (σf 1 π z xf) xf = V₁ π z xf)
    (h1_le : ∀ π z xf df, stageFollowerInstantReward G 1 π z (σl 1 π z) df xf ≤ V₁ π z xf)
    (h0_le : ∀ π z xf df, stageFollowerBellmanObj G 0 V₁ π z
      (meanFieldUpdate (G.followerKernel 0) π z (σl 0 π z) (σf 0 π z)) (σl 0 π z) df xf ≤
      stageFollowerBellmanObj G 0 V₁ π z
        (meanFieldUpdate (G.followerKernel 0) π z (σl 0 π z) (σf 0 π z))
        (σl 0 π z) (σf 0 π z xf) xf) :
    IsFollowerBestResponse G σl σf σf := by
  rw [isFollowerBestResponse_iff]; intro t π z xf; rw [isFollowerBestResponseFrom_iff]; intro σf'
  have hV1 : followerRewardToGo G σl σf σf 1 = V₁ :=
    ext3 fun π' z' xf' ↦ (followerRewardToGo_two_one G σl σf σf π' z' xf').trans (h1_eq π' z' xf')
  have h1 : ∀ π' z' xf', followerRewardToGo G σl σf σf' 1 π' z' xf' ≤ V₁ π' z' xf' :=
    fun π' z' xf' ↦ (followerRewardToGo_two_one G σl σf σf' π' z' xf').trans_le (h1_le π' z' xf' _)
  match t with
  | 0 =>
    change followerRewardToGo G σl σf σf' (0 : Fin 2).val π z xf ≤
      followerRewardToGo G σl σf σf (0 : Fin 2).val π z xf
    rw [followerRewardToGo_step G σl σf σf' (0 : Fin 2),
      followerRewardToGo_step G σl σf σf (0 : Fin 2)]; dsimp only [Fin.val_zero]
    rw [hV1]; exact (stageFollowerBellmanObj_mono G 0 h1 π z _ _ _ xf).trans (h0_le π z xf _)
  | 1 => rw [hV1]; exact h1 π z xf
  | n + 2 =>
    rw [followerRewardToGo_of_ge G _ _ σf' (by omega), followerRewardToGo_of_ge G _ _ σf (by omega)]

private lemma isBackwardEquilibriumGeneratingFn_two_iff :
    IsBackwardEquilibriumGeneratingFn G θ ↔
      (∀ π z, IsStageStackelbergFixedPoint G 1 (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        π z (θ 1 π z).1 (θ 1 π z).2) ∧
      (∀ π z, IsStageStackelbergFixedPoint G 0
        (backwardFollowerValue G θ 1) (backwardLeaderValue G θ 1) π z (θ 0 π z).1 (θ 0 π z).2) := by
  have hVF2 := ext3 (backwardFollowerValue_terminal G θ)
  have hVL2 := ext3 (backwardLeaderValue_terminal G θ)
  rw [isBackwardEquilibriumGeneratingFn_iff]
  refine ⟨fun h ↦ ⟨fun π z ↦ ?_, fun π z ↦ ?_⟩, fun ⟨h1, h0⟩ t π z ↦ ?_⟩
  · simpa only [Fin.val_one, hVF2, hVL2] using h 1 π z
  · simpa only [Fin.val_zero] using h 0 π z
  · fin_cases t
    · simpa only [Fin.zero_eta, Fin.val_zero] using h0 π z
    · simpa only [Fin.mk_one, Fin.val_one, hVF2, hVL2] using h1 π z

end Helpers

/-! ### 2. Part 1: Joint Intended-Domain Non-Vacuity Witness on `Fin 2` -/

/-- Non-degenerate two-stage Stackelberg mean-field game on `Fin 2` with discount `1 / 2`, uniform
initial prior and mean-field, state/action-dependent transitions, and nontrivial payoffs. -/
@[nolint defsWithUnderscore]
noncomputable def witnessGame : StackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  initLeaderBelief := uniformFin2
  initMeanField := uniformFin2
  leaderKernel _ _ xl al := if xl = al then PMF.pure xl else uniformFin2
  followerKernel _ _ _ _ af := PMF.pure af
  leaderReward _ _ xl al := if al = xl then (2 : ℝ) else 0
  followerReward _ _ _ xf _ af := (if af = 0 then (2 : ℝ) else 0) + (if xf = 0 then (1 : ℝ) else 0)
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_le_one := by norm_num

/-- Markovian common-agent policy pairing the separating leader prescription `xl ↦ PMF.pure xl`
with the follower prescription `xf ↦ PMF.pure 0` at both stages. -/
@[nolint defsWithUnderscore]
noncomputable def witnessPolicy : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun _ _ _ ↦ (fun xl ↦ PMF.pure xl, fun _ ↦ PMF.pure 0)

/-- Observing leader action `al : Fin 2` at stage `0` under `witnessPolicy` updates the uniform
prior in `witnessGame` to `PMF.pure al`. -/
theorem beliefUpdate_witnessGame_eq_pure (al : Fin 2) :
    beliefUpdate (witnessGame.leaderKernel 0) witnessGame.initLeaderBelief witnessGame.initMeanField
      (witnessPolicy 0 witnessGame.initLeaderBelief witnessGame.initMeanField).1 al =
      PMF.pure al := by
  dsimp only [witnessPolicy]; apply pmf_fin2_ext_zero
  have hp : leaderActionProb witnessGame.initLeaderBelief (fun xl ↦ PMF.pure xl) al = 1 / 2 := by
    rw [leaderActionProb_def, Fin.sum_univ_two]; fin_cases al <;> simp [witnessGame]
  rw [toReal_beliefUpdate_apply_of_pos _ _ _ _ _ (by linarith), hp, beliefUpdateNumer_def,
    Fin.sum_univ_two, toReal_pure_apply]
  fin_cases al <;> simp [witnessGame]

/-- Under `witnessPolicy`, the stage-`0` Bayes posterior `beliefUpdate` distinguishes observed
leader actions `0` and `1`. -/
theorem beliefUpdate_witnessGame_ne :
    beliefUpdate (witnessGame.leaderKernel 0) witnessGame.initLeaderBelief witnessGame.initMeanField
      (witnessPolicy 0 witnessGame.initLeaderBelief witnessGame.initMeanField).1 0 ≠
    beliefUpdate (witnessGame.leaderKernel 0) witnessGame.initLeaderBelief witnessGame.initMeanField
      (witnessPolicy 0 witnessGame.initLeaderBelief witnessGame.initMeanField).1 1 := by
  rw [beliefUpdate_witnessGame_eq_pure 0, beliefUpdate_witnessGame_eq_pure 1]
  intro h; have h0 := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) h
  rw [toReal_pure_apply, toReal_pure_apply] at h0; norm_num at h0

section WitnessHelpers

variable (π : LeaderBelief (Fin 2)) (z zNext : MeanFieldState (Fin 2))
  (γl : LeaderPrescription (Fin 2) (Fin 2)) (γf : FollowerPrescription (Fin 2) (Fin 2))
  (df : PMF (Fin 2)) (xl xf : Fin 2)

private lemma stageFollowerInstantReward_witnessGame_eq (t : Fin 2) :
    stageFollowerInstantReward witnessGame t π z γl df xf =
      2 * (df 0).toReal + (if xf = 0 then 1 else 0) := by
  rw [stageFollowerInstantReward_def, sum_af_affine π γl df 2 0 (if xf = 0 then 1 else 0)
    (fun xl al af ↦ witnessGame.followerReward t z xl xf al af) fun _ _ _ ↦ rfl]
  ring

private lemma stageFollowerBellmanObj_witnessGame_zero_eq :
    stageFollowerBellmanObj witnessGame 0 (fun _ _ xf' ↦ 2 + (if xf' = 0 then 1 else 0))
      π z zNext γl df xf = (5 / 2 : ℝ) * (df 0).toReal + (if xf = 0 then 1 else 0) + 1 := by
  rw [stageFollowerBellmanObj_pure_kernel_eq witnessGame π z zNext γl 0 rfl,
    sum_af_affine π γl df (5 / 2) 0 ((if xf = 0 then 1 else 0) + 1) _ fun _ _ af ↦ by
      fin_cases af <;> simp [witnessGame]; ring]
  ring

private lemma stageLeaderBellmanObj_witnessPolicy_eq (t : Fin 2) (c : ℝ)
    {V : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ}
    (hV : ∀ π' z' xl', V π' z' xl' = c) :
    stageLeaderBellmanObj witnessGame t V π z (fun xl ↦ PMF.pure xl) γf xl = 2 + c / 2 := by
  rw [stageLeaderBellmanObj_pure_eq witnessGame π z _ _ t V xl xl rfl c fun xl' ↦ hV _ _ xl']
  simp [witnessGame]; ring

private lemma stageLeaderBellmanObj_witnessGame_le (t : Fin 2) (c : ℝ)
    {V : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ}
    (hV : ∀ π' z' xl', V π' z' xl' ≤ c) :
    stageLeaderBellmanObj witnessGame t V π z γl γf xl ≤ 2 + c / 2 :=
  stageLeaderBellmanObj_le_of_forall_le witnessGame π z γl γf t V xl (2 + c / 2) fun al xl' ↦ by
    have h1 := hV (beliefUpdate (witnessGame.leaderKernel t) π z γl al)
      (meanFieldUpdate (witnessGame.followerKernel t) π z γl γf) xl'
    dsimp only [witnessGame] at h1 ⊢; split_ifs <;> linarith

private lemma leaderRewardToGo_witnessGame_le (t : ℕ)
    (σl' : MarkovLeaderStrategy 2 (Fin 2) (Fin 2) (Fin 2))
    (σf' : MarkovFollowerStrategy 2 (Fin 2) (Fin 2) (Fin 2)) :
    leaderRewardToGo witnessGame σl' σf' t π z xl ≤
      leaderRewardToGo witnessGame (forwardLeaderStrategy witnessPolicy)
        (forwardFollowerStrategy witnessPolicy) t π z xl := by
  have h1_eq : ∀ π' z' xl', leaderRewardToGo witnessGame (forwardLeaderStrategy witnessPolicy)
      (forwardFollowerStrategy witnessPolicy) 1 π' z' xl' = 2 := fun π' z' xl' ↦ by
    rw [leaderRewardToGo_two_one]
    dsimp only [forwardLeaderStrategy_apply, forwardFollowerStrategy_apply, witnessPolicy]
    rw [stageLeaderBellmanObj_witnessPolicy_eq π' z' _ xl' 1 0 (fun _ _ _ ↦ rfl)]; norm_num
  have h1_le : ∀ π' z' xl', leaderRewardToGo witnessGame σl' σf' 1 π' z' xl' ≤ 2 := fun π' z' xl' ↦
    (leaderRewardToGo_two_one witnessGame _ _ π' z' xl').trans_le
      ((stageLeaderBellmanObj_witnessGame_le π' z' _ _ xl' 1 0 fun _ _ _ ↦ le_rfl).trans_eq
        (by norm_num))
  match t with
  | 0 =>
    change leaderRewardToGo witnessGame σl' σf' (0 : Fin 2).val π z xl ≤
      leaderRewardToGo witnessGame (forwardLeaderStrategy witnessPolicy)
        (forwardFollowerStrategy witnessPolicy) (0 : Fin 2).val π z xl
    rw [leaderRewardToGo_step witnessGame σl' σf' (0 : Fin 2),
      leaderRewardToGo_step witnessGame _ _ (0 : Fin 2)]
    dsimp only [Fin.val_zero, forwardLeaderStrategy_apply, witnessPolicy]
    rw [stageLeaderBellmanObj_witnessPolicy_eq π z _ xl 0 2 h1_eq]
    exact stageLeaderBellmanObj_witnessGame_le π z _ _ xl 0 2 h1_le
  | 1 => rw [h1_eq]; exact h1_le π z xl
  | n + 2 =>
    rw [leaderRewardToGo_of_ge witnessGame σl' σf' (by omega),
      leaderRewardToGo_of_ge witnessGame _ _ (by omega)]

end WitnessHelpers

/-- `witnessPolicy` solves `IsBackwardEquilibriumGeneratingFn` on `witnessGame`. -/
theorem isBackwardEquilibriumGeneratingFn_witnessPolicy :
    IsBackwardEquilibriumGeneratingFn witnessGame witnessPolicy := by
  rw [isBackwardEquilibriumGeneratingFn_two_iff]; refine ⟨fun π z ↦ ?_, fun π z ↦ ?_⟩
  · rw [isStageStackelbergFixedPoint_iff]; dsimp only [witnessPolicy]
    refine ⟨?_, fun xl γl' γf' _ ↦ ?_⟩
    · rw [isStageFollowerBR_iff]; intro xf df
      rw [stageFollowerBellmanObj_zero_continuation, stageFollowerBellmanObj_zero_continuation,
        stageFollowerInstantReward_witnessGame_eq, stageFollowerInstantReward_witnessGame_eq,
        toReal_pure_apply]
      norm_num; exact toReal_pmf_le_one df 0
    · rw [stageLeaderBellmanObj_witnessPolicy_eq π z _ xl 1 0 fun _ _ _ ↦ rfl]
      exact stageLeaderBellmanObj_witnessGame_le π z γl' γf' xl 1 0 fun _ _ _ ↦ le_rfl
  · rw [isStageStackelbergFixedPoint_iff]; dsimp only [witnessPolicy]
    have hVF : backwardFollowerValue witnessGame witnessPolicy 1 =
        fun _ _ xf' ↦ 2 + (if xf' = 0 then 1 else 0) := ext3 fun _ _ _ ↦ by
      rw [backwardFollowerValue_two_one]; dsimp only [witnessPolicy]
      rw [stageFollowerInstantReward_witnessGame_eq, toReal_pure_apply]; norm_num
    have hVL : ∀ π' z' xl', backwardLeaderValue witnessGame witnessPolicy 1 π' z' xl' = 2 :=
      fun π' z' xl' ↦ by
        rw [backwardLeaderValue_two_one]; dsimp only [witnessPolicy]
        rw [stageLeaderBellmanObj_witnessPolicy_eq π' z' _ xl' 1 0 fun _ _ _ ↦ rfl]; norm_num
    refine ⟨?_, fun xl γl' γf' _ ↦ ?_⟩
    · rw [isStageFollowerBR_iff, hVF]; intro xf df
      rw [stageFollowerBellmanObj_witnessGame_zero_eq, stageFollowerBellmanObj_witnessGame_zero_eq,
        toReal_pure_apply]
      norm_num; exact toReal_pmf_le_one df 0
    · rw [stageLeaderBellmanObj_witnessPolicy_eq π z _ xl 0 2 hVL]
      exact stageLeaderBellmanObj_witnessGame_le π z γl' γf' xl 0 2 fun a b c ↦ (hVL a b c).le

/-- Forward profile of `witnessPolicy` is a stagewise feedback SMFE of `witnessGame`. -/
theorem isFeedbackSMFE_witnessPolicy (alSeq : Fin 2 → Fin 2) :
    IsFeedbackSMFE witnessGame (forwardLeaderStrategy witnessPolicy)
      (forwardFollowerStrategy witnessPolicy) alSeq
      (forwardBeliefTraj witnessGame witnessPolicy alSeq)
      (forwardMeanFieldTraj witnessGame witnessPolicy alSeq) :=
  isFeedbackSMFE_of_backwardForwardRecursion witnessGame witnessPolicy
    isBackwardEquilibriumGeneratingFn_witnessPolicy alSeq

/-- Forward profile of `witnessPolicy` is a history-level stagewise feedback SMFE of
`witnessGame`. -/
theorem isHistoryFeedbackSMFE_witnessPolicy (alSeq : Fin 2 → Fin 2) :
    IsHistoryFeedbackSMFE witnessGame (forwardLeaderStrategy witnessPolicy)
      (forwardFollowerStrategy witnessPolicy) alSeq
      (forwardBeliefTraj witnessGame witnessPolicy alSeq)
      (forwardMeanFieldTraj witnessGame witnessPolicy alSeq) :=
  isHistoryFeedbackSMFE_of_backwardForwardRecursion witnessGame witnessPolicy
    isBackwardEquilibriumGeneratingFn_witnessPolicy alSeq

/-- Forward profile of `witnessPolicy` is a subgame-commitment SMFE of `witnessGame`. -/
theorem isSubgameCommitmentSMFE_witnessPolicy (alSeq : Fin 2 → Fin 2) :
    IsSubgameCommitmentSMFE witnessGame (forwardLeaderStrategy witnessPolicy)
      (forwardFollowerStrategy witnessPolicy) alSeq
      (forwardBeliefTraj witnessGame witnessPolicy alSeq)
      (forwardMeanFieldTraj witnessGame witnessPolicy alSeq) :=
  ⟨((isFeedbackSMFE_iff _ _ _ _ _ _).mp (isFeedbackSMFE_witnessPolicy alSeq)).1,
    isMeanFieldConsistent_forwardTraj witnessGame witnessPolicy alSeq,
    fun t π z xl σl' σf' _ ↦ leaderRewardToGo_witnessGame_le π z xl t σl' σf'⟩

/-- Forward profile of `witnessPolicy` is a full-commitment SMFE of `witnessGame`. -/
theorem isCommitmentSMFE_witnessPolicy (alSeq : Fin 2 → Fin 2) :
    IsCommitmentSMFE witnessGame (forwardLeaderStrategy witnessPolicy)
      (forwardFollowerStrategy witnessPolicy) alSeq
      (forwardBeliefTraj witnessGame witnessPolicy alSeq)
      (forwardMeanFieldTraj witnessGame witnessPolicy alSeq) :=
  isCommitmentSMFE_of_isSubgameCommitmentSMFE witnessGame (isSubgameCommitmentSMFE_witnessPolicy _)

/-- Joint non-vacuity witness on `Fin 2`: a two-stage Stackelberg mean-field game with interior
discount, non-Dirac initial leader prior, state-dependent leader transitions, informative
action-dependent Bayes updates, and nontrivial rewards simultaneously inhabiting
`IsBackwardEquilibriumGeneratingFn`, `IsFeedbackSMFE`, `IsSubgameCommitmentSMFE`, and
`IsCommitmentSMFE`. -/
theorem exists_nondegenerate_privateState_smfe :
    ∃ (G : StackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (θ : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2)) (alSeq : Fin 2 → Fin 2),
      (0 < G.discount ∧ G.discount < 1) ∧
      (0 < (G.initLeaderBelief 0).toReal ∧ (G.initLeaderBelief 0).toReal < 1) ∧
      G.leaderKernel 0 G.initMeanField 0 0 ≠ G.leaderKernel 0 G.initMeanField 1 0 ∧
      beliefUpdate (G.leaderKernel 0) G.initLeaderBelief G.initMeanField
        (θ 0 G.initLeaderBelief G.initMeanField).1 0 ≠
        beliefUpdate (G.leaderKernel 0) G.initLeaderBelief G.initMeanField
          (θ 0 G.initLeaderBelief G.initMeanField).1 1 ∧
      G.leaderReward 0 G.initMeanField 0 0 ≠ G.leaderReward 0 G.initMeanField 0 1 ∧
      G.followerReward 0 G.initMeanField 0 0 0 0 ≠ G.followerReward 0 G.initMeanField 0 0 0 1 ∧
      IsBackwardEquilibriumGeneratingFn G θ ∧
      IsFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
        (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) ∧
      IsSubgameCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
        (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) ∧
      IsCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
        (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) := by
  refine ⟨witnessGame, witnessPolicy, fun i ↦ i, ?_, ?_, ?_, beliefUpdate_witnessGame_ne, ?_, ?_,
    isBackwardEquilibriumGeneratingFn_witnessPolicy, isFeedbackSMFE_witnessPolicy (fun i ↦ i),
    isSubgameCommitmentSMFE_witnessPolicy (fun i ↦ i), isCommitmentSMFE_witnessPolicy (fun i ↦ i)⟩
  · simp [witnessGame]; norm_num
  · simp [witnessGame]; norm_num
  · intro h; have h0 := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) h; simp [witnessGame] at h0
  · simp [witnessGame]
  · simp [witnessGame]

/-! ### 3. Part 2: Multi-Stage Commitment vs. Stagewise Feedback Counterexample -/

/-- Two-stage Stackelberg mean-field game on `Fin 2` ($\delta = 4/5$) separating stagewise feedback
equilibrium from multi-period full-commitment Stackelberg equilibrium. -/
@[nolint defsWithUnderscore]
noncomputable def counterexampleGame : StackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  initLeaderBelief := PMF.pure 0
  initMeanField := PMF.pure 0
  leaderKernel _ _ _ _ := PMF.pure 0
  followerKernel _ _ _ _ af := PMF.pure af
  leaderReward t z _ al := if t = 0 then 0 else 10 * (z 1).toReal - (if al = 1 then 1 else 0)
  followerReward t _ _ xf al af :=
    if t = 0 then -(2 / 5 : ℝ) * (if af = 1 then 1 else 0)
    else (if xf = 1 then 1 else 0) * (if al = 1 then 1 else 0) -
      (1 / 10 : ℝ) * (if af = 1 then 1 else 0)
  discount := 4 / 5
  discount_nonneg := by norm_num
  discount_le_one := by norm_num

/-- Canonical stagewise backward-recursion common-agent policy playing `PMF.pure 0` at both
stages. -/
@[nolint defsWithUnderscore]
noncomputable def counterexamplePolicy :
    MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun _ _ _ ↦ (fun _ ↦ PMF.pure 0, fun _ ↦ PMF.pure 0)

/-- Committed Markov leader strategy playing `PMF.pure 0` at stage `0` and `PMF.pure 1` at stage
`1`. -/
@[nolint defsWithUnderscore]
noncomputable def committedLeaderStrategy : MarkovLeaderStrategy 2 (Fin 2) (Fin 2) (Fin 2) :=
  fun t _ _ _ ↦ if t = 0 then PMF.pure 0 else PMF.pure 1

/-- Follower best-response strategy to `committedLeaderStrategy`, playing `PMF.pure 1` at stage `0`
and `PMF.pure 0` at stage `1`. -/
@[nolint defsWithUnderscore]
noncomputable def committedFollowerStrategy : MarkovFollowerStrategy 2 (Fin 2) (Fin 2) (Fin 2) :=
  fun t _ _ _ ↦ if t = 0 then PMF.pure 1 else PMF.pure 0

section CounterexampleHelpers

variable (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2))
  (γl : LeaderPrescription (Fin 2) (Fin 2)) (γf : FollowerPrescription (Fin 2) (Fin 2))
  (df : PMF (Fin 2)) (xl xf : Fin 2)

private lemma stageFollowerInstantReward_counterexample_zero :
    stageFollowerInstantReward counterexampleGame 0 π z γl df xf =
      -(2 / 5 : ℝ) * (df 1).toReal := by
  rw [stageFollowerInstantReward_def,
    sum_af_affine π γl df 0 (-(2 / 5 : ℝ)) 0 _ fun _ _ af ↦ by
      fin_cases af <;> simp [counterexampleGame]]
  ring

private lemma stageFollowerInstantReward_counterexample_one :
    stageFollowerInstantReward counterexampleGame 1 π z γl df xf =
      (if xf = 1 then 1 else 0) * leaderActionProb π γl 1 - (1 / 10 : ℝ) * (df 1).toReal := by
  rw [stageFollowerInstantReward_def, leaderActionProb_def]
  have hπ := toReal_fin2_sum π; have hdf := toReal_fin2_sum df
  have h0 := toReal_fin2_sum (γl 0); have h1 := toReal_fin2_sum (γl 1)
  fin_cases xf <;> simp only [Fin.sum_univ_two, counterexampleGame] <;> norm_num
  · calc _ = -(1 / 10 : ℝ) * (df 1).toReal * ((π 0).toReal * ((γl 0 0).toReal + (γl 0 1).toReal) +
          (π 1).toReal * ((γl 1 0).toReal + (γl 1 1).toReal)) := by ring
      _ = _ := by rw [h0, h1, mul_one, mul_one, hπ, mul_one]; ring
  · calc _ = ((df 0).toReal + (df 1).toReal) * ((π 0).toReal * (γl 0 1).toReal +
          (π 1).toReal * (γl 1 1).toReal) - (1 / 10 : ℝ) * (df 1).toReal *
          ((π 0).toReal * ((γl 0 0).toReal + (γl 0 1).toReal) +
            (π 1).toReal * ((γl 1 0).toReal + (γl 1 1).toReal)) := by ring
      _ = _ := by rw [hdf, one_mul, h0, h1, mul_one, mul_one, hπ, mul_one]

private lemma stageFollowerInstantReward_counterexample_one_pure_zero :
    stageFollowerInstantReward counterexampleGame 1 π z (fun _ ↦ PMF.pure 0) df xf =
      -(1 / 10 : ℝ) * (df 1).toReal := by
  rw [stageFollowerInstantReward_counterexample_one, leaderActionProb_def, Fin.sum_univ_two,
    toReal_pure_apply]
  norm_num

private lemma stageLeaderBellmanObj_counterexample_one_zero :
    stageLeaderBellmanObj counterexampleGame 1 (fun _ _ _ ↦ 0) π z γl γf xl =
      10 * (z 1).toReal - (γl xl 1).toReal := by
  rw [stageLeaderBellmanObj_def]; have hγ := toReal_fin2_sum (γl xl)
  simp only [Fin.sum_univ_two, counterexampleGame, toReal_pure_apply]; norm_num
  calc _ = (((γl xl) 0).toReal + ((γl xl) 1).toReal) * (10 * (z 1).toReal) -
        ((γl xl) 1).toReal := by ring
    _ = _ := by rw [hγ, one_mul]

private lemma stageLeaderBellmanObj_counterexample_zero_eq
    {V : LeaderBelief (Fin 2) → MeanFieldState (Fin 2) → Fin 2 → ℝ}
    (hV : ∀ π' xl', V π' (PMF.pure 0) xl' = 0) :
    stageLeaderBellmanObj counterexampleGame 0 V π z γl (fun _ ↦ PMF.pure 0) xl = 0 := by
  have hz : meanFieldUpdate (counterexampleGame.followerKernel 0) π z γl (fun _ ↦ PMF.pure 0) =
      PMF.pure 0 := meanFieldUpdate_pure_action π z γl 0
  rw [stageLeaderBellmanObj_def, hz]; simp_rw [hV, mul_zero, add_zero]; simp [counterexampleGame]

private lemma isStageFollowerBR_counterexample_zero_cont (t : Fin 2) :
    IsStageFollowerBR counterexampleGame t (fun _ _ _ ↦ 0) π z γl (fun _ ↦ PMF.pure 0) := by
  rw [isStageFollowerBR_iff]; intro xf' df'
  rw [stageFollowerBellmanObj_zero_continuation, stageFollowerBellmanObj_zero_continuation]
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [stageFollowerInstantReward_counterexample_zero,
      stageFollowerInstantReward_counterexample_zero, toReal_pure_apply]; norm_num
  · rw [stageFollowerInstantReward_counterexample_one,
      stageFollowerInstantReward_counterexample_one, toReal_pure_apply]; norm_num

private lemma eq_pure_zero_of_isStageFollowerBR_counterexample {t : Fin 2}
    {π : LeaderBelief (Fin 2)} {z : MeanFieldState (Fin 2)}
    {γl : LeaderPrescription (Fin 2) (Fin 2)} {γf : FollowerPrescription (Fin 2) (Fin 2)}
    (hBR : IsStageFollowerBR counterexampleGame t (fun _ _ _ ↦ 0) π z γl γf) (xf : Fin 2) :
    γf xf = PMF.pure 0 := by
  have h := (isStageFollowerBR_iff _ _ _ _ _ _ _).mp hBR xf (PMF.pure 0)
  rw [stageFollowerBellmanObj_zero_continuation, stageFollowerBellmanObj_zero_continuation] at h
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one] at h
  · rw [stageFollowerInstantReward_counterexample_zero,
      stageFollowerInstantReward_counterexample_zero, toReal_pure_apply] at h
    norm_num at h; exact pmf_fin2_eq_pure_zero (by linarith)
  · rw [stageFollowerInstantReward_counterexample_one,
      stageFollowerInstantReward_counterexample_one, toReal_pure_apply] at h
    norm_num at h; exact pmf_fin2_eq_pure_zero (by linarith)

end CounterexampleHelpers

section CounterexampleTheorems

variable {θ : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2)}

/-- Every `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame` prescribes
follower action `PMF.pure 0` at stage `1`. -/
theorem eq_pure_zero_stage_one_follower_of_isBackwardEquilibriumGeneratingFn
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ)
    (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2)) (xf : Fin 2) :
    (θ 1 π z).2 xf = PMF.pure 0 :=
  eq_pure_zero_of_isStageFollowerBR_counterexample
    (((isStageStackelbergFixedPoint_iff _ _ _ _ _ _ _ _).mp
      (((isBackwardEquilibriumGeneratingFn_two_iff counterexampleGame θ).mp hθ).1 π z)).1) xf

/-- Every `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame` prescribes
leader action `PMF.pure 0` at stage `1`. -/
theorem eq_pure_zero_stage_one_leader_of_isBackwardEquilibriumGeneratingFn
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ)
    (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2)) (xl : Fin 2) :
    (θ 1 π z).1 xl = PMF.pure 0 := by
  have hIneq := ((isStageStackelbergFixedPoint_iff _ _ _ _ _ _ _ _).mp
    (((isBackwardEquilibriumGeneratingFn_two_iff counterexampleGame θ).mp hθ).1 π z)).2
    xl (fun _ ↦ PMF.pure 0) (fun _ ↦ PMF.pure 0)
    (isStageFollowerBR_counterexample_zero_cont π z _ 1)
  rw [stageLeaderBellmanObj_counterexample_one_zero,
    stageLeaderBellmanObj_counterexample_one_zero, toReal_pure_apply] at hIneq
  norm_num at hIneq; exact pmf_fin2_eq_pure_zero hIneq

/-- Every `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame` has vanishing
stage-`1` follower value function. -/
theorem backwardFollowerValue_one_eq_zero_of_isBackwardEquilibriumGeneratingFn
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ)
    (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2)) (xf : Fin 2) :
    backwardFollowerValue counterexampleGame θ 1 π z xf = 0 := by
  rw [backwardFollowerValue_two_one,
    funext (eq_pure_zero_stage_one_leader_of_isBackwardEquilibriumGeneratingFn hθ π z),
    eq_pure_zero_stage_one_follower_of_isBackwardEquilibriumGeneratingFn hθ π z xf,
    stageFollowerInstantReward_counterexample_one_pure_zero, toReal_pure_apply]
  norm_num

/-- Every `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame` prescribes
follower action `PMF.pure 0` at stage `0`. -/
theorem eq_pure_zero_stage_zero_follower_of_isBackwardEquilibriumGeneratingFn
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ)
    (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2)) (xf : Fin 2) :
    (θ 0 π z).2 xf = PMF.pure 0 := by
  have h0 := ((isStageStackelbergFixedPoint_iff _ _ _ _ _ _ _ _).mp
    (((isBackwardEquilibriumGeneratingFn_two_iff counterexampleGame θ).mp hθ).2 π z)).1
  rw [ext3 (backwardFollowerValue_one_eq_zero_of_isBackwardEquilibriumGeneratingFn hθ)] at h0
  exact eq_pure_zero_of_isStageFollowerBR_counterexample h0 xf

/-- Every `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame` induces stage-`0`
leader reward-to-go `0` at every `(π, z, xl)`. -/
theorem leaderRewardToGo_zero_eq_zero_of_isBackwardEquilibriumGeneratingFn
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ)
    (π : LeaderBelief (Fin 2)) (z : MeanFieldState (Fin 2)) (xl : Fin 2) :
    leaderRewardToGo counterexampleGame (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      0 π z xl = 0 := by
  change leaderRewardToGo counterexampleGame (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
    (0 : Fin 2).val π z xl = 0
  rw [leaderRewardToGo_step counterexampleGame _ _ (0 : Fin 2)]; dsimp only [Fin.val_zero]
  rw [forwardFollowerStrategy_apply,
    funext (eq_pure_zero_stage_zero_follower_of_isBackwardEquilibriumGeneratingFn hθ π z)]
  exact stageLeaderBellmanObj_counterexample_zero_eq π z _ xl fun π' xl' ↦ by
    rw [leaderRewardToGo_two_one, forwardLeaderStrategy_apply,
      stageLeaderBellmanObj_counterexample_one_zero,
      eq_pure_zero_stage_one_leader_of_isBackwardEquilibriumGeneratingFn hθ π' (PMF.pure 0) xl',
      toReal_pure_apply]
    norm_num

end CounterexampleTheorems

/-- `counterexamplePolicy` solves `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame`. -/
theorem isBackwardEquilibriumGeneratingFn_counterexamplePolicy :
    IsBackwardEquilibriumGeneratingFn counterexampleGame counterexamplePolicy := by
  rw [isBackwardEquilibriumGeneratingFn_two_iff]; refine ⟨fun π z ↦ ?_, fun π z ↦ ?_⟩
  · rw [isStageStackelbergFixedPoint_iff]; dsimp only [counterexamplePolicy]
    refine ⟨isStageFollowerBR_counterexample_zero_cont π z _ 1, fun xl γl' γf' _ ↦ ?_⟩
    rw [stageLeaderBellmanObj_counterexample_one_zero,
      stageLeaderBellmanObj_counterexample_one_zero, toReal_pure_apply]
    norm_num
  · rw [isStageStackelbergFixedPoint_iff]; dsimp only [counterexamplePolicy]
    have hVF1 : backwardFollowerValue counterexampleGame counterexamplePolicy 1 = fun _ _ _ ↦ 0 :=
      ext3 fun _ _ _ ↦ by
        rw [backwardFollowerValue_two_one]; dsimp only [counterexamplePolicy]
        rw [stageFollowerInstantReward_counterexample_one_pure_zero, toReal_pure_apply]; norm_num
    have hVL1 : ∀ π' xl',
        backwardLeaderValue counterexampleGame counterexamplePolicy 1 π' (PMF.pure 0) xl' = 0 :=
      fun _ _ ↦ by
        rw [backwardLeaderValue_two_one, stageLeaderBellmanObj_counterexample_one_zero]
        dsimp only [counterexamplePolicy]; rw [toReal_pure_apply]; norm_num
    refine ⟨?_, fun xl γl' γf' hBR ↦ ?_⟩
    · rw [hVF1]; exact isStageFollowerBR_counterexample_zero_cont π z _ 0
    · rw [hVF1] at hBR
      rw [funext (eq_pure_zero_of_isStageFollowerBR_counterexample hBR),
        stageLeaderBellmanObj_counterexample_zero_eq π z γl' xl hVL1,
        stageLeaderBellmanObj_counterexample_zero_eq π z _ xl hVL1]

/-- Forward profile of `counterexamplePolicy` is a stagewise feedback SMFE of
`counterexampleGame`. -/
theorem isFeedbackSMFE_counterexamplePolicy (alSeq : Fin 2 → Fin 2) :
    IsFeedbackSMFE counterexampleGame (forwardLeaderStrategy counterexamplePolicy)
      (forwardFollowerStrategy counterexamplePolicy) alSeq
      (forwardBeliefTraj counterexampleGame counterexamplePolicy alSeq)
      (forwardMeanFieldTraj counterexampleGame counterexamplePolicy alSeq) :=
  isFeedbackSMFE_of_backwardForwardRecursion counterexampleGame counterexamplePolicy
    isBackwardEquilibriumGeneratingFn_counterexamplePolicy alSeq

/-- Forward profile of `counterexamplePolicy` is a history-level stagewise feedback SMFE of
`counterexampleGame`. -/
theorem isHistoryFeedbackSMFE_counterexamplePolicy (alSeq : Fin 2 → Fin 2) :
    IsHistoryFeedbackSMFE counterexampleGame (forwardLeaderStrategy counterexamplePolicy)
      (forwardFollowerStrategy counterexamplePolicy) alSeq
      (forwardBeliefTraj counterexampleGame counterexamplePolicy alSeq)
      (forwardMeanFieldTraj counterexampleGame counterexamplePolicy alSeq) :=
  isHistoryFeedbackSMFE_of_backwardForwardRecursion counterexampleGame counterexamplePolicy
    isBackwardEquilibriumGeneratingFn_counterexamplePolicy alSeq

/-- `committedFollowerStrategy` is a global follower best response to `committedLeaderStrategy` in
`counterexampleGame`. -/
theorem isFollowerBestResponse_committedStrategy :
    IsFollowerBestResponse counterexampleGame committedLeaderStrategy
      committedFollowerStrategy committedFollowerStrategy := by
  have hprob1 : ∀ π z, leaderActionProb π (committedLeaderStrategy 1 π z) 1 = 1 := by
    intro π z; rw [leaderActionProb_def, Fin.sum_univ_two]
    dsimp only [committedLeaderStrategy]; norm_num
    simpa [toReal_pure_apply] using toReal_fin2_sum π
  have hBell0 : ∀ π z zNext γl df xf,
      stageFollowerBellmanObj counterexampleGame 0 (fun _ _ xf' ↦ if xf' = 1 then 1 else 0)
        π z zNext γl df xf = (2 / 5 : ℝ) * (df 1).toReal := fun π z zNext γl df xf ↦ by
    rw [stageFollowerBellmanObj_pure_kernel_eq counterexampleGame π z zNext γl 0 rfl,
      sum_af_affine π γl df 0 (2 / 5) 0 _ fun _ _ af ↦ by
        fin_cases af <;> simp [counterexampleGame]; norm_num]
    ring
  exact isFollowerBestResponse_two_of_stage counterexampleGame committedLeaderStrategy
    committedFollowerStrategy (fun _ _ xf ↦ if xf = 1 then 1 else 0)
    (fun π z xf ↦ by
      rw [stageFollowerInstantReward_counterexample_one, hprob1]
      dsimp only [committedFollowerStrategy]; norm_num)
    (fun π z xf df ↦ by
      rw [stageFollowerInstantReward_counterexample_one, hprob1, mul_one]
      have hnn : 0 ≤ (df 1).toReal := ENNReal.toReal_nonneg; linarith)
    (fun π z xf df ↦ by
      rw [hBell0, hBell0]; dsimp only [committedFollowerStrategy]; norm_num
      exact toReal_pmf_le_one df 1)

/-- Under `(committedLeaderStrategy, committedFollowerStrategy)`, the leader achieves stage-`0`
reward-to-go `36 / 5` at `(PMF.pure 0, PMF.pure 0, 0)`. -/
theorem leaderRewardToGo_committedStrategy_zero :
    leaderRewardToGo counterexampleGame committedLeaderStrategy committedFollowerStrategy
      0 (PMF.pure 0) (PMF.pure 0) 0 = 36 / 5 := by
  change leaderRewardToGo counterexampleGame committedLeaderStrategy committedFollowerStrategy
    (0 : Fin 2).val (PMF.pure 0) (PMF.pure 0) 0 = 36 / 5
  rw [leaderRewardToGo_step counterexampleGame _ _ (0 : Fin 2)]; dsimp only [Fin.val_zero]
  have hγf0 : committedFollowerStrategy 0 (PMF.pure 0) (PMF.pure 0) = fun _ ↦ PMF.pure 1 := rfl
  have hz1 : meanFieldUpdate (counterexampleGame.followerKernel 0) (PMF.pure 0) (PMF.pure 0)
      (committedLeaderStrategy 0 (PMF.pure 0) (PMF.pure 0))
      (committedFollowerStrategy 0 (PMF.pure 0) (PMF.pure 0)) = PMF.pure 1 := by
    rw [hγf0]; exact meanFieldUpdate_pure_action _ _ _ 1
  rw [stageLeaderBellmanObj_pure_eq counterexampleGame (PMF.pure 0) (PMF.pure 0) _ _ 0 _ 0 0
    (rfl : committedLeaderStrategy 0 (PMF.pure 0) (PMF.pure 0) 0 = PMF.pure 0) 9]
  · dsimp only [counterexampleGame]; norm_num
  · intro xl'
    rw [hz1, leaderRewardToGo_two_one, stageLeaderBellmanObj_counterexample_one_zero]
    simp [committedLeaderStrategy]; norm_num

/-- No common-agent policy `θ` solving `IsBackwardEquilibriumGeneratingFn` on `counterexampleGame`
generates a multi-period full-commitment SMFE (`IsCommitmentSMFE`). -/
theorem not_isCommitmentSMFE_of_isBackwardEquilibriumGeneratingFn_counterexampleGame
    {θ : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hθ : IsBackwardEquilibriumGeneratingFn counterexampleGame θ) (alSeq : Fin 2 → Fin 2) :
    ¬ IsCommitmentSMFE counterexampleGame (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      alSeq (forwardBeliefTraj counterexampleGame θ alSeq)
      (forwardMeanFieldTraj counterexampleGame θ alSeq) := by
  intro hCommit
  have hL := (isCommitmentSMFE_iff _ _ _ _ _ _).mp hCommit |>.2.2
    0 (PMF.pure 0) (PMF.pure 0) 0 committedLeaderStrategy committedFollowerStrategy
    isFollowerBestResponse_committedStrategy
  rw [leaderRewardToGo_committedStrategy_zero,
    leaderRewardToGo_zero_eq_zero_of_isBackwardEquilibriumGeneratingFn hθ] at hL
  linarith

/-- Existential separation between backward-recursive stagewise feedback SMFE and multi-period
full-commitment SMFE on `Fin 2`. -/
theorem exists_counterexample_commitmentSMFE_backwardRecursion :
    ∃ (G : StackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (θ : MarkovCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) (Fin 2)) (alSeq : Fin 2 → Fin 2),
      (0 < G.discount ∧ G.discount < 1) ∧
      IsBackwardEquilibriumGeneratingFn G θ ∧
      IsFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
        (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) ∧
      ¬ IsCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
        (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) := by
  refine ⟨counterexampleGame, counterexamplePolicy, fun _ ↦ 0, ?_,
    isBackwardEquilibriumGeneratingFn_counterexamplePolicy,
    isFeedbackSMFE_counterexamplePolicy (fun _ ↦ 0),
    not_isCommitmentSMFE_of_isBackwardEquilibriumGeneratingFn_counterexampleGame
      isBackwardEquilibriumGeneratingFn_counterexamplePolicy (fun _ ↦ 0)⟩
  simp [counterexampleGame]; norm_num

/-- When a `GeneralFollowerKernel` depends nontrivially on the leader's private state $x_{t-1}^l$,
the joint next-state distribution induced via `finitePopTransitionDist` from independent initial
priors under fixed common observations need not factor into its leader and follower marginals. -/
theorem not_condIndep_of_leaderStateDependent_followerKernel :
    ∃ (Ql : LeaderKernel (Fin 2) (Fin 2) (Fin 2))
      (Qf : GeneralFollowerKernel (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (z₀ : MeanFieldState (Fin 2)) (al₀ : Fin 2) (af₀ : Fin 1 → Fin 2),
      let jointNext : PMF (Fin 2 × (Fin 1 → Fin 2)) :=
        uniformFin2.bind fun xl₀ ↦ (iidProdDist 1 (PMF.pure 0)).bind fun xf₀ ↦
          finitePopTransitionDist Ql Qf z₀ al₀ af₀ xl₀ xf₀
      (jointNext (0, fun _ ↦ 1)).toReal ≠
        ((jointNext.map Prod.fst) 0).toReal * ((jointNext.map Prod.snd) (fun _ ↦ 1)).toReal := by
  refine ⟨fun _ xl _ ↦ PMF.pure xl, fun _ xl _ _ _ ↦ PMF.pure xl, PMF.pure 0, 0, fun _ ↦ 0, ?_⟩
  intro jointNext
  have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
    intro h; have := congrFun h 0; norm_num at this
  have hbij : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Fin.exists_fin_two.mp ⟨f 0, rfl⟩ with h0 | h1
    · left; funext i; rw [Subsingleton.elim i 0]; exact h0
    · right; funext i; rw [Subsingleton.elim i 0]; exact h1
  have hJoint : ∀ a b : Fin 2, (jointNext (a, fun _ ↦ b)).toReal =
      if a = b then 1 / 2 else 0 := fun a b ↦ by
    simp only [jointNext, toReal_bind_apply, hbij, Finset.sum_pair hne, toReal_iidProdDist_apply,
      Fin.prod_univ_one, toReal_finitePopTransitionDist_apply, Fin.sum_univ_two,
      toReal_uniformFin2_apply, toReal_pure_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have hFst : ((jointNext.map Prod.fst) 0).toReal = 1 / 2 := by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun j _ ↦ jointNext.apply_ne_top (0, j),
      hbij, Finset.sum_pair hne, hJoint 0 0, hJoint 0 1]
    norm_num
  have hSnd : ((jointNext.map Prod.snd) (fun _ ↦ 1)).toReal = 1 / 2 := by
    rw [PMF.map_snd_apply_fintype,
      ENNReal.toReal_sum fun i _ ↦ jointNext.apply_ne_top (i, fun _ ↦ 1),
      Fin.sum_univ_two, hJoint 0 1, hJoint 1 1]
    norm_num
  rw [hJoint 0 1, hFst, hSnd]; norm_num

end Papers.arxiv_2201_05959

end
