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

public import Papers.arxiv_2201_05959.Equilibrium
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Case: Stackelberg Mean-Field Game Without Leader Private State

This module formalizes the special case without a leader private state from Deepanshu Vasal and
Randall Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games with single
leader"* (`arXiv:2201.05959v1`), where $\theta_t[z_t] = (\tilde{\gamma}_t^l, \tilde{\gamma}_t^f)$
depends solely on $z_t \in \mathcal{P}(\mathcal{X}^f)$ with all distributions on `PMF`.

## Main declarations

- `StateFreeStagePrescription`, `StateFreeCommonAgentPolicy`, `StateFreeLeaderPolicy`,
  `StateFreeFollowerPolicy`, `stateFreeMeanFieldUpdate`,
  `meanFieldUpdate_unit_eq_stateFreeMeanFieldUpdate`, `StateFreeStackelbergMFG`,
  `StateFreeStackelbergMFG.toStackelbergMFG`, `socialWelfareLeaderStageReward`.
- `stateFreeFollowerActionValue`, `stateFreeFollowerBellmanObj`, `IsStateFreeStageFollowerBR`,
  `stateFreeLeaderBellmanObj`, `IsStateFreeStageFixedPoint`, `stageFollowerBellmanObj_unit_eq`,
  `stageLeaderBellmanObj_unit_eq`, `stateFreeBackwardFollowerValue`,
  `stateFreeBackwardLeaderValue`, `IsStateFreeEquilibriumGeneratingFn`.
- `IsStateFreeCommitmentSMFE`, `IsStateFreeSubgameCommitmentSMFE`, `IsStateFreeFeedbackSMFE`,
  `isStateFreeFeedbackSMFE_of_backwardForwardRecursion`,
  `isStateFreeCommitmentSMFE_of_backwardForwardRecursion_of_le_one`,
  `exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeFeedbackSMFE`,
  `exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeSubgameCommitmentSMFE`,
  `isStateFreeFeedbackSMFE_iff_isStateFreeEquilibriumGeneratingFn`.

## Source correspondence

- Section IV Remark (`Main2.tex` lines 499–502) and Section VI-A (lines 893–895):
  `socialWelfareLeaderStageReward`, `socialWelfareLeaderReward_stateFree_eq`.
- Section V (`Main2.tex` lines 504–560) and Section IV Theorems 1–2 / Lemmas 2, 3, 5, 6 (lines
  465–497): state-free prescriptions, mean-field updates, Bellman operators, backward-forward
  recursions, and SMFE characterization theorems.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full-commitment (`IsStateFreeCommitmentSMFE`) vs.
stagewise feedback (`IsStateFreeFeedbackSMFE`) leader deviations and the standard discount-factor
bounds `0 ≤ discount ≤ 1` (`Main2.tex` line 295); see `stateFreeLeaderBellmanObj_eq_sum_xf_af` for
marginalization of $(x_t^f, a_t^f)$ on line 535.
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. State-Free Prescriptions, Policies, and Mean-Field Update $\phi$ -/

/-- Joint stage prescription pair $(\gamma_t^l, \gamma_t^f)$ without leader private state. -/
@[nolint defsWithUnderscore]
abbrev StateFreeStagePrescription (Xf Al Af : Type*) := PMF Al × FollowerPrescription Xf Af
/-- State-free common-agent policy $\theta = (\theta_t)_{t \in [T]}$. -/
@[nolint defsWithUnderscore]
abbrev StateFreeCommonAgentPolicy (T : ℕ) (Xf Al Af : Type*) :=
  Fin T → MeanFieldState Xf → StateFreeStagePrescription Xf Al Af
/-- State-free Markovian leader policy $\sigma^l = (\sigma_t^l)_{t \in [T]}$. -/
@[nolint defsWithUnderscore]
abbrev StateFreeLeaderPolicy (T : ℕ) (Xf Al : Type*) := Fin T → MeanFieldState Xf → PMF Al
/-- State-free Markovian follower policy $\sigma^f = (\sigma_t^f)_{t \in [T]}$. -/
@[nolint defsWithUnderscore]
abbrev StateFreeFollowerPolicy (T : ℕ) (Xf Af : Type*) :=
  Fin T → MeanFieldState Xf → FollowerPrescription Xf Af

section ForwardStrategies
variable {T : ℕ} {Xf Al Af : Type*} (θ : StateFreeCommonAgentPolicy T Xf Al Af)
/-- Leader Markov policy induced by `θ`. -/
@[nolint defsWithUnderscore]
abbrev StateFreeCommonAgentPolicy.leader : StateFreeLeaderPolicy T Xf Al := fun t z ↦ (θ t z).1
/-- Follower Markov policy induced by `θ`. -/
@[nolint defsWithUnderscore]
abbrev StateFreeCommonAgentPolicy.follower : StateFreeFollowerPolicy T Xf Af := fun t z ↦ (θ t z).2
/-- Forward history-level follower behavioral strategy induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def stateFreeForwardFollowerStrategy (t : Fin T) (h : CommonHistory t.val Xf Al)
    (xHist : Fin (t.val + 1) → Xf) : PMF Af :=
  (θ t (h.1 (Fin.last t.val))).2 (xHist (Fin.last t.val))
@[simp] theorem stateFreeForwardFollowerStrategy_apply (t : Fin T) (h : CommonHistory t.val Xf Al)
    (xHist : Fin (t.val + 1) → Xf) : stateFreeForwardFollowerStrategy θ t h xHist =
      (θ t (h.1 (Fin.last t.val))).2 (xHist (Fin.last t.val)) := rfl
/-- Forward history-level leader behavioral strategy induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def stateFreeForwardLeaderStrategy (t : Fin T) (h : CommonHistory t.val Xf Al) : PMF Al :=
  (θ t (h.1 (Fin.last t.val))).1
@[simp] theorem stateFreeForwardLeaderStrategy_apply (t : Fin T) (h : CommonHistory t.val Xf Al) :
    stateFreeForwardLeaderStrategy θ t h = (θ t (h.1 (Fin.last t.val))).1 := rfl
end ForwardStrategies

section StateFreeMeanFieldUpdate
variable {Xf Al Af : Type*} [Fintype Xf] [Fintype Al] [Fintype Af] (Qf : FollowerKernel Xf Al Af)

/-- Pointwise probability mass of the next mean-field state $\phi(z_t, \gamma_t^l, \gamma_t^f)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeMeanFieldUpdateWeight (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) (x' : Xf) : ℝ := ∑ xf : Xf, ∑ af : Af, ∑ al : Al,
  (z xf).toReal * (Qf z xf al af x').toReal * (γf xf af).toReal * (γl al).toReal
private theorem meanFieldUpdateWeight_unit_eq (π : LeaderBelief Unit) (z : MeanFieldState Xf)
    (γl : PMF Al) (γf : FollowerPrescription Xf Af) (x' : Xf) :
    meanFieldUpdateWeight Qf π z (fun _ ↦ γl) γf x' =
      stateFreeMeanFieldUpdateWeight Qf z γl γf x' := by
  rw [meanFieldUpdateWeight_def]; simp [stateFreeMeanFieldUpdateWeight, toReal_pmf_unit]
theorem stateFreeMeanFieldUpdateWeight_nonneg (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) (x' : Xf) :
    0 ≤ stateFreeMeanFieldUpdateWeight Qf z γl γf x' := by
  rw [← meanFieldUpdateWeight_unit_eq Qf (PMF.pure ()) z γl γf x']
  exact meanFieldUpdateWeight_nonneg Qf (PMF.pure ()) z (fun _ ↦ γl) γf x'
/-- The state-free mean-field update weights sum to `1` over `x' : Xf`. -/
theorem sum_stateFreeMeanFieldUpdateWeight_eq_one (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) :
    (∑ x' : Xf, stateFreeMeanFieldUpdateWeight Qf z γl γf x') = 1 := by
  simp_rw [← meanFieldUpdateWeight_unit_eq Qf (PMF.pure ()) z γl γf]
  exact sum_meanFieldUpdateWeight_eq_one Qf (PMF.pure ()) z (fun _ ↦ γl) γf
/-- State-free mean-field population update $z_{t+1} = \phi(z_t, \gamma_t^l, \gamma_t^f)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeMeanFieldUpdate (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) : MeanFieldState Xf :=
  mkPMF (stateFreeMeanFieldUpdateWeight Qf z γl γf)
    (stateFreeMeanFieldUpdateWeight_nonneg Qf z γl γf)
    (sum_stateFreeMeanFieldUpdateWeight_eq_one Qf z γl γf)
@[simp] theorem toReal_stateFreeMeanFieldUpdate_apply (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) (x' : Xf) :
    ((stateFreeMeanFieldUpdate Qf z γl γf) x').toReal = ∑ xf : Xf, ∑ af : Af, ∑ al : Al,
      (z xf).toReal * (Qf z xf al af x').toReal * (γf xf af).toReal * (γl al).toReal :=
  toReal_mkPMF_apply _ _ _ x'
/-- Specialization bridge from `meanFieldUpdate` on `Xl = Unit` to `stateFreeMeanFieldUpdate`. -/
@[simp] theorem meanFieldUpdate_unit_eq_stateFreeMeanFieldUpdate (π : LeaderBelief Unit)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    meanFieldUpdate Qf π z (fun _ ↦ γl) γf = stateFreeMeanFieldUpdate Qf z γl γf :=
  pmf_ext_toReal fun x' ↦ by
    rw [meanFieldUpdate_def, meanFieldUpdateWeight_unit_eq, toReal_stateFreeMeanFieldUpdate_apply]
    rfl
end StateFreeMeanFieldUpdate

/-! ### 2. State-Free Stackelberg Mean-Field Game and Social-Welfare Stage Reward -/

/-- A finite-horizon discrete-time Stackelberg mean-field game without a leader private state. -/
structure StateFreeStackelbergMFG (T : ℕ) (Xf Al Af : Type*) where
  /-- Initial follower mean-field population distribution $z_1 \in \mathcal{P}(\mathcal{X}^f)$. -/
  initMeanField : MeanFieldState Xf
  /-- Stage-indexed follower controlled Markov transition kernels $Q_t^f$. -/
  followerKernel : Fin T → FollowerKernel Xf Al Af
  /-- Stage-indexed leader instantaneous reward $R_t^l(z_t, a_t^l)$. -/
  leaderReward : Fin T → MeanFieldState Xf → Al → ℝ
  /-- Stage-indexed follower instantaneous reward $R_t^f(z_t, x_t^f, a_t^l, a_t^f)$. -/
  followerReward : Fin T → MeanFieldState Xf → Xf → Al → Af → ℝ
  /-- Discount factor $\delta \in [0, 1]$. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor: $0 \le \delta$. -/
  discount_nonneg : 0 ≤ discount
  /-- Upper bound on the discount factor: $\delta \le 1$. -/
  discount_le_one : discount ≤ 1

attribute [nolint defsWithUnderscore] StateFreeStackelbergMFG.initMeanField
  StateFreeStackelbergMFG.followerKernel StateFreeStackelbergMFG.leaderReward
  StateFreeStackelbergMFG.followerReward StateFreeStackelbergMFG.discount

namespace StateFreeStackelbergMFG
variable {T : ℕ} {Xf Al Af : Type*}
/-- Constructs a time-homogeneous state-free Stackelberg mean-field game. -/
@[expose, nolint defsWithUnderscore]
def stationary (initMeanField : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : StateFreeStackelbergMFG T Xf Al Af :=
  ⟨initMeanField, fun _ ↦ Qf, fun _ ↦ Rl, fun _ ↦ Rf, δ, hδ0, hδ1⟩
@[simp] theorem stationary_initMeanField (z₀ : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (stationary (T := T) z₀ Qf Rl Rf δ hδ0 hδ1).initMeanField = z₀ := rfl
@[simp] theorem stationary_followerKernel (z₀ : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : Fin T) :
    (stationary z₀ Qf Rl Rf δ hδ0 hδ1).followerKernel t = Qf := rfl
@[simp] theorem stationary_leaderReward (z₀ : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : Fin T) :
    (stationary z₀ Qf Rl Rf δ hδ0 hδ1).leaderReward t = Rl := rfl
@[simp] theorem stationary_followerReward (z₀ : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : Fin T) :
    (stationary z₀ Qf Rl Rf δ hδ0 hδ1).followerReward t = Rf := rfl
@[simp] theorem stationary_discount (z₀ : MeanFieldState Xf) (Qf : FollowerKernel Xf Al Af)
    (Rl : MeanFieldState Xf → Al → ℝ) (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (stationary (T := T) z₀ Qf Rl Rf δ hδ0 hδ1).discount = δ := rfl
@[simp] theorem discount_pow_nonneg (G : StateFreeStackelbergMFG T Xf Al Af) (n : ℕ) :
    0 ≤ G.discount ^ n := pow_nonneg G.discount_nonneg n
/-- Canonical embedding into `StackelbergMFG T Unit Xf Al Af` with belief `PMF.pure ()`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toStackelbergMFG (G : StateFreeStackelbergMFG T Xf Al Af) :
    StackelbergMFG T Unit Xf Al Af :=
  ⟨PMF.pure (), G.initMeanField, fun _ _ _ _ ↦ PMF.pure (), G.followerKernel,
    fun t z _ al ↦ G.leaderReward t z al, fun t z _ xf al af ↦ G.followerReward t z xf al af,
    G.discount, G.discount_nonneg, G.discount_le_one⟩
@[simp] theorem toStackelbergMFG_followerKernel (G : StateFreeStackelbergMFG T Xf Al Af) :
    G.toStackelbergMFG.followerKernel = G.followerKernel := rfl
end StateFreeStackelbergMFG

section SocialWelfareStage
variable {Xf Al Af : Type*} [Fintype Xf] [Fintype Af]
variable (Rf : MeanFieldState Xf → Xf → Al → Af → ℝ) (z : MeanFieldState Xf)
/-- Social-welfare leader stage reward $R^l(z_t, a_t^l, \gamma_t^f)$ without leader state. -/
@[expose, nolint defsWithUnderscore]
noncomputable def socialWelfareLeaderStageReward (al : Al)
    (γf : FollowerPrescription Xf Af) : ℝ :=
  ∑ xf : Xf, ∑ af : Af, (z xf).toReal * (γf xf af).toReal * Rf z xf al af
theorem socialWelfareLeaderStageReward_def (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderStageReward Rf z al γf =
      ∑ xf : Xf, ∑ af : Af, (z xf).toReal * (γf xf af).toReal * Rf z xf al af := rfl
/-- `socialWelfareLeaderStageReward` equals nested `pmfExpect` over `xf ~ z` and `af ~ γf xf`. -/
theorem socialWelfareLeaderStageReward_eq_expect (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderStageReward Rf z al γf =
      pmfExpect z (fun xf ↦ pmfExpect (γf xf) (fun af ↦ Rf z xf al af)) := by
  dsimp only [socialWelfareLeaderStageReward]; simp_rw [pmfExpect_def]
  congr 1; ext xf; rw [Finset.mul_sum]; congr 1; ext af; ring
/-- Specialization bridge from `socialWelfareLeaderReward` to `socialWelfareLeaderStageReward`. -/
@[simp] theorem socialWelfareLeaderReward_stateFree_eq {Xl : Type*} (xl : Xl) (al : Al)
    (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward (fun z' _ xf' al' af' ↦ Rf z' xf' al' af') z xl al γf =
      socialWelfareLeaderStageReward Rf z al γf := by rw [socialWelfareLeaderReward_def]; rfl
end SocialWelfareStage

/-! ### 3. Stage Bellman Operators, Specialization Bridges, and Backward-Forward Recursion -/

section StateFreeFollowerAction
variable {T : ℕ} {Xf Al Af : Type*} [Fintype Xf] [Fintype Al]
/-- Pure-action stage Bellman payoff of a follower at state `xf` taking action `af`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeFollowerActionValue (G : StateFreeStackelbergMFG T Xf Al Af)
    (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ) (z zNext : MeanFieldState Xf)
    (γl : PMF Al) (xf : Xf) (af : Af) : ℝ :=
  ∑ al : Al, ∑ xf' : Xf, (γl al).toReal * (G.followerKernel t z xf al af xf').toReal *
    (G.followerReward t z xf al af + G.discount * VnextF zNext xf')
theorem stateFreeFollowerActionValue_def (G : StateFreeStackelbergMFG T Xf Al Af) (t : Fin T)
    (VnextF : MeanFieldState Xf → Xf → ℝ) (z zNext : MeanFieldState Xf)
    (γl : PMF Al) (xf : Xf) (af : Af) :
    stateFreeFollowerActionValue G t VnextF z zNext γl xf af =
      ∑ al : Al, ∑ xf' : Xf, (γl al).toReal * (G.followerKernel t z xf al af xf').toReal *
        (G.followerReward t z xf al af + G.discount * VnextF zNext xf') := rfl
end StateFreeFollowerAction

section StateFreeGame
variable {T : ℕ} {Xf Al Af : Type*} [Fintype Xf] [Fintype Al] [Fintype Af]
variable (G : StateFreeStackelbergMFG T Xf Al Af)
variable (θ : StateFreeCommonAgentPolicy T Xf Al Af)
variable (σl : StateFreeLeaderPolicy T Xf Al) (σfPop σf : StateFreeFollowerPolicy T Xf Af)
variable (zTraj : Fin (T + 1) → MeanFieldState Xf)

/-- Stage follower Bellman objective under follower mixed action `df : PMF Af`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeFollowerBellmanObj (t : Fin T)
    (VnextF : MeanFieldState Xf → Xf → ℝ) (z zNext : MeanFieldState Xf) (γl : PMF Al)
    (df : PMF Af) (xf : Xf) : ℝ :=
  ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
    (df af).toReal * (γl al).toReal * (G.followerKernel t z xf al af xf').toReal *
      (G.followerReward t z xf al af + G.discount * VnextF zNext xf')
theorem stateFreeFollowerBellmanObj_def (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (z zNext : MeanFieldState Xf) (γl : PMF Al) (df : PMF Af) (xf : Xf) :
    stateFreeFollowerBellmanObj G t VnextF z zNext γl df xf = ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
      (df af).toReal * (γl al).toReal * (G.followerKernel t z xf al af xf').toReal *
        (G.followerReward t z xf al af + G.discount * VnextF zNext xf') := rfl
/-- `stateFreeFollowerBellmanObj` equals `pmfExpect` of `stateFreeFollowerActionValue`. -/
theorem stateFreeFollowerBellmanObj_eq_expect (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (z zNext : MeanFieldState Xf) (γl : PMF Al) (df : PMF Af) (xf : Xf) :
    stateFreeFollowerBellmanObj G t VnextF z zNext γl df xf =
      pmfExpect df (stateFreeFollowerActionValue G t VnextF z zNext γl xf) := by
  rw [pmfExpect_def]; dsimp only [stateFreeFollowerBellmanObj, stateFreeFollowerActionValue]
  rw [Finset.sum_comm]
  congr 1; ext af; rw [Finset.mul_sum]; congr 1; ext al; rw [Finset.mul_sum]; congr 1; ext xf'; ring
/-- Monotonicity of `stateFreeFollowerBellmanObj` in `VnextF`. -/
theorem stateFreeFollowerBellmanObj_mono (t : Fin T) {VnextF₁ VnextF₂ : MeanFieldState Xf → Xf → ℝ}
    (z zNext : MeanFieldState Xf) (γl : PMF Al) (df : PMF Af) (xf : Xf)
    (hV : ∀ xf' : Xf, VnextF₁ zNext xf' ≤ VnextF₂ zNext xf') :
    stateFreeFollowerBellmanObj G t VnextF₁ z zNext γl df xf ≤
      stateFreeFollowerBellmanObj G t VnextF₂ z zNext γl df xf :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun xf' _ ↦
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left (hV xf') G.discount_nonneg])
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-- Stage follower best-response predicate $\gamma_t^f \in \bar{BR}_t^f(z_t, \gamma_t^l)$. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeStageFollowerBR (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) : Prop :=
  ∀ (xf : Xf) (df : PMF Af),
    stateFreeFollowerBellmanObj G t VnextF z
        (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) γl df xf ≤
      stateFreeFollowerBellmanObj G t VnextF z
        (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) γl (γf xf) xf
/-- Stage follower best-response correspondence set $\bar{BR}_t^f(z_t, \gamma_t^l)$. -/
@[expose, nolint defsWithUnderscore]
def stateFreeStageFollowerBRSet (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) : Set (FollowerPrescription Xf Af) :=
  {γf | IsStateFreeStageFollowerBR G t VnextF z γl γf}
@[simp] theorem mem_stateFreeStageFollowerBRSet_iff (t : Fin T)
    (VnextF : MeanFieldState Xf → Xf → ℝ) (z : MeanFieldState Xf)
    (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    γf ∈ stateFreeStageFollowerBRSet G t VnextF z γl ↔
      IsStateFreeStageFollowerBR G t VnextF z γl γf := Iff.rfl
/-- Pure-action characterization of `IsStateFreeStageFollowerBR` via `PMF.pure af`. -/
theorem isStateFreeStageFollowerBR_iff_forall_action (t : Fin T)
    (VnextF : MeanFieldState Xf → Xf → ℝ) (z : MeanFieldState Xf)
    (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    IsStateFreeStageFollowerBR G t VnextF z γl γf ↔ ∀ (xf : Xf) (af : Af),
      stateFreeFollowerActionValue G t VnextF z
          (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) γl xf af ≤
        stateFreeFollowerBellmanObj G t VnextF z
          (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) γl (γf xf) xf :=
  ⟨fun h xf af ↦ by
    have hdir := h xf (PMF.pure af)
    rwa [stateFreeFollowerBellmanObj_eq_expect, pmfExpect_pure] at hdir,
   fun h xf df ↦ by
    rw [stateFreeFollowerBellmanObj_eq_expect]; exact pmfExpect_le_of_forall_le (h xf)⟩

/-- Stage leader Bellman objective under prescriptions `(γl, γf)` and continuation `VnextL`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeLeaderBellmanObj (t : Fin T) (VnextL : MeanFieldState Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) : ℝ :=
  ∑ al : Al, (γl al).toReal * (G.leaderReward t z al +
    G.discount * VnextL (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf))
theorem stateFreeLeaderBellmanObj_def (t : Fin T) (VnextL : MeanFieldState Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    stateFreeLeaderBellmanObj G t VnextL z γl γf = ∑ al : Al, (γl al).toReal *
      (G.leaderReward t z al +
        G.discount * VnextL (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf)) := rfl
/-- Decomposition of `stateFreeLeaderBellmanObj` into immediate expectation plus continuation. -/
theorem stateFreeLeaderBellmanObj_eq_expect_add (t : Fin T) (VnextL : MeanFieldState Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    stateFreeLeaderBellmanObj G t VnextL z γl γf = pmfExpect γl (G.leaderReward t z) +
      G.discount * VnextL (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) := by
  rw [pmfExpect_def]; dsimp only [stateFreeLeaderBellmanObj]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
/-- Joint expectation over $(x_t^f, a_t^f, a_t^l)$ reduces to `stateFreeLeaderBellmanObj`. -/
theorem stateFreeLeaderBellmanObj_eq_sum_xf_af (t : Fin T) (VnextL : MeanFieldState Xf → ℝ)
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af) :
    (∑ xf : Xf, ∑ af : Af, ∑ al : Al, (z xf).toReal * (γf xf af).toReal * (γl al).toReal *
      (G.leaderReward t z al +
        G.discount * VnextL (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf))) =
      stateFreeLeaderBellmanObj G t VnextL z γl γf := by
  simp_rw [mul_assoc ((z _).toReal * (γf _ _).toReal), ← Finset.mul_sum,
    ← stateFreeLeaderBellmanObj_def, ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one,
    mul_one, PMF.sum_toReal_eq_one, one_mul]
/-- Monotonicity of `stateFreeLeaderBellmanObj` in `VnextL`. -/
theorem stateFreeLeaderBellmanObj_mono (t : Fin T) {VnextL₁ VnextL₂ : MeanFieldState Xf → ℝ}
    (z : MeanFieldState Xf) (γl : PMF Al) (γf : FollowerPrescription Xf Af)
    (hV : VnextL₁ (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf) ≤
      VnextL₂ (stateFreeMeanFieldUpdate (G.followerKernel t) z γl γf)) :
    stateFreeLeaderBellmanObj G t VnextL₁ z γl γf ≤
      stateFreeLeaderBellmanObj G t VnextL₂ z γl γf := by
  rw [stateFreeLeaderBellmanObj_eq_expect_add, stateFreeLeaderBellmanObj_eq_expect_add]
  linarith [mul_le_mul_of_nonneg_left hV G.discount_nonneg]

/-- Coupled state-free stage Stackelberg fixed-point condition. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeStageFixedPoint (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (VnextL : MeanFieldState Xf → ℝ) (z : MeanFieldState Xf)
    (γl : PMF Al) (γf : FollowerPrescription Xf Af) : Prop :=
  IsStateFreeStageFollowerBR G t VnextF z γl γf ∧
    ∀ (γl' : PMF Al) (γf' : FollowerPrescription Xf Af),
      IsStateFreeStageFollowerBR G t VnextF z γl' γf' →
        stateFreeLeaderBellmanObj G t VnextL z γl' γf' ≤
          stateFreeLeaderBellmanObj G t VnextL z γl γf
/-- Specialization bridge from `stageFollowerBellmanObj` on `G.toStackelbergMFG` (`Xl = Unit`). -/
@[simp] theorem stageFollowerBellmanObj_unit_eq (t : Fin T) (VnextF : MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Unit) (z zNext : MeanFieldState Xf) (γl : PMF Al) (df : PMF Af) (xf : Xf) :
    stageFollowerBellmanObj G.toStackelbergMFG t (fun _ ↦ VnextF) π z zNext (fun _ ↦ γl) df xf =
      stateFreeFollowerBellmanObj G t VnextF z zNext γl df xf := by
  rw [stageFollowerBellmanObj_def]
  simp [StateFreeStackelbergMFG.toStackelbergMFG, stateFreeFollowerBellmanObj, toReal_pmf_unit]
/-- Specialization bridge from `stageLeaderBellmanObj` on `G.toStackelbergMFG` (`Xl = Unit`). -/
@[simp] theorem stageLeaderBellmanObj_unit_eq (t : Fin T) (VnextL : MeanFieldState Xf → ℝ)
    (π : LeaderBelief Unit) (z : MeanFieldState Xf) (γl : PMF Al)
    (γf : FollowerPrescription Xf Af) (xl : Unit) :
    stageLeaderBellmanObj G.toStackelbergMFG t (fun _ z' _ ↦ VnextL z') π z (fun _ ↦ γl) γf xl =
      stateFreeLeaderBellmanObj G t VnextL z γl γf := by
  rw [stageLeaderBellmanObj_def]
  simp [StateFreeStackelbergMFG.toStackelbergMFG, stateFreeLeaderBellmanObj]

/-- Forward mean-field sequence $(z_t)_{t \ge 0}$ generated under policies `(σl, σf)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeMeanFieldSeq : ℕ → MeanFieldState Xf
  | 0 => G.initMeanField
  | t + 1 =>
    let zt := stateFreeMeanFieldSeq t
    if h : t < T then
      stateFreeMeanFieldUpdate (G.followerKernel ⟨t, h⟩) zt (σl ⟨t, h⟩ zt) (σf ⟨t, h⟩ zt)
    else zt
@[simp] theorem stateFreeMeanFieldSeq_zero : stateFreeMeanFieldSeq G σl σf 0 = G.initMeanField :=
  rfl
theorem stateFreeMeanFieldSeq_step (t : Fin T) : stateFreeMeanFieldSeq G σl σf (t.val + 1) =
    stateFreeMeanFieldUpdate (G.followerKernel t) (stateFreeMeanFieldSeq G σl σf t.val)
      (σl t (stateFreeMeanFieldSeq G σl σf t.val))
      (σf t (stateFreeMeanFieldSeq G σl σf t.val)) := by simp [stateFreeMeanFieldSeq, t.isLt]

/-- Backward-recursive follower value function $V_t^f(z_t, x_t^f)$ with terminal value `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeBackwardFollowerValue (t : ℕ) (z : MeanFieldState Xf)
    (xf : Xf) : ℝ :=
  if ht : t < T then
    stateFreeFollowerBellmanObj G ⟨t, ht⟩ (stateFreeBackwardFollowerValue (t + 1)) z
      (stateFreeMeanFieldUpdate (G.followerKernel ⟨t, ht⟩) z (θ ⟨t, ht⟩ z).1 (θ ⟨t, ht⟩ z).2)
      (θ ⟨t, ht⟩ z).1 ((θ ⟨t, ht⟩ z).2 xf) xf
  else 0
termination_by T - t
theorem stateFreeBackwardFollowerValue_of_ge {t : ℕ} (ht : T ≤ t) (z : MeanFieldState Xf)
    (xf : Xf) : stateFreeBackwardFollowerValue G θ t z xf = 0 := by
  rw [stateFreeBackwardFollowerValue]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))
@[simp] theorem stateFreeBackwardFollowerValue_terminal (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeBackwardFollowerValue G θ T z xf = 0 :=
  stateFreeBackwardFollowerValue_of_ge G θ le_rfl z xf
theorem stateFreeBackwardFollowerValue_step (t : Fin T) (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeBackwardFollowerValue G θ t.val z xf =
      stateFreeFollowerBellmanObj G t (stateFreeBackwardFollowerValue G θ (t.val + 1)) z
        (stateFreeMeanFieldUpdate (G.followerKernel t) z (θ t z).1 (θ t z).2)
        (θ t z).1 ((θ t z).2 xf) xf := by
  rw [stateFreeBackwardFollowerValue]; exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Backward-recursive leader value function $V_t^l(z_t)$ with terminal value `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeBackwardLeaderValue (t : ℕ) (z : MeanFieldState Xf) : ℝ :=
  if ht : t < T then
    stateFreeLeaderBellmanObj G ⟨t, ht⟩ (stateFreeBackwardLeaderValue (t + 1)) z
      (θ ⟨t, ht⟩ z).1 (θ ⟨t, ht⟩ z).2
  else 0
termination_by T - t
theorem stateFreeBackwardLeaderValue_of_ge {t : ℕ} (ht : T ≤ t) (z : MeanFieldState Xf) :
    stateFreeBackwardLeaderValue G θ t z = 0 := by
  rw [stateFreeBackwardLeaderValue]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))
@[simp] theorem stateFreeBackwardLeaderValue_terminal (z : MeanFieldState Xf) :
    stateFreeBackwardLeaderValue G θ T z = 0 := stateFreeBackwardLeaderValue_of_ge G θ le_rfl z
theorem stateFreeBackwardLeaderValue_step (t : Fin T) (z : MeanFieldState Xf) :
    stateFreeBackwardLeaderValue G θ t.val z = stateFreeLeaderBellmanObj G t
      (stateFreeBackwardLeaderValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2 := by
  rw [stateFreeBackwardLeaderValue]; exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Predicate asserting that `θ` solves `IsStateFreeStageFixedPoint` at every stage and `z`. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeEquilibriumGeneratingFn : Prop := ∀ (t : Fin T) (z : MeanFieldState Xf),
  IsStateFreeStageFixedPoint G t (stateFreeBackwardFollowerValue G θ (t.val + 1))
    (stateFreeBackwardLeaderValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2

/-- Forward mean-field trajectory $z : \mathrm{Fin}(T + 1) \to \mathcal{P}(\mathcal{X}^f)$ induced
by `θ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeForwardMeanFieldTraj (t : Fin (T + 1)) : MeanFieldState Xf :=
  stateFreeMeanFieldSeq G θ.leader θ.follower t.val
@[simp] theorem stateFreeForwardMeanFieldTraj_zero :
    stateFreeForwardMeanFieldTraj G θ 0 = G.initMeanField := rfl
@[simp] theorem stateFreeForwardMeanFieldTraj_succ (t : Fin T) :
    stateFreeForwardMeanFieldTraj G θ t.succ = stateFreeMeanFieldUpdate (G.followerKernel t)
      (stateFreeForwardMeanFieldTraj G θ t.castSucc)
      (θ t (stateFreeForwardMeanFieldTraj G θ t.castSucc)).1
      (θ t (stateFreeForwardMeanFieldTraj G θ t.castSucc)).2 :=
  stateFreeMeanFieldSeq_step G θ.leader θ.follower t

/-- Multi-step expected discounted follower reward-to-go from stage `t` to `T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeFollowerRewardToGo (t : ℕ) (z : MeanFieldState Xf)
    (xf : Xf) : ℝ :=
  if ht : t < T then
    stateFreeFollowerBellmanObj G ⟨t, ht⟩ (stateFreeFollowerRewardToGo (t + 1)) z
      (stateFreeMeanFieldUpdate (G.followerKernel ⟨t, ht⟩) z (σl ⟨t, ht⟩ z) (σfPop ⟨t, ht⟩ z))
      (σl ⟨t, ht⟩ z) (σf ⟨t, ht⟩ z xf) xf
  else 0
termination_by T - t
theorem stateFreeFollowerRewardToGo_of_ge {t : ℕ} (ht : T ≤ t) (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeFollowerRewardToGo G σl σfPop σf t z xf = 0 := by
  rw [stateFreeFollowerRewardToGo]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))
@[simp] theorem stateFreeFollowerRewardToGo_terminal (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeFollowerRewardToGo G σl σfPop σf T z xf = 0 :=
  stateFreeFollowerRewardToGo_of_ge G σl σfPop σf le_rfl z xf
theorem stateFreeFollowerRewardToGo_step (t : Fin T) (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeFollowerRewardToGo G σl σfPop σf t.val z xf =
      stateFreeFollowerBellmanObj G t (stateFreeFollowerRewardToGo G σl σfPop σf (t.val + 1)) z
        (stateFreeMeanFieldUpdate (G.followerKernel t) z (σl t z) (σfPop t z))
        (σl t z) (σf t z xf) xf := by
  rw [stateFreeFollowerRewardToGo]; exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Multi-step expected discounted leader reward-to-go from stage `t` to `T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stateFreeLeaderRewardToGo (t : ℕ) (z : MeanFieldState Xf) : ℝ :=
  if ht : t < T then
    stateFreeLeaderBellmanObj G ⟨t, ht⟩ (stateFreeLeaderRewardToGo (t + 1)) z
      (σl ⟨t, ht⟩ z) (σf ⟨t, ht⟩ z)
  else 0
termination_by T - t
theorem stateFreeLeaderRewardToGo_of_ge {t : ℕ} (ht : T ≤ t) (z : MeanFieldState Xf) :
    stateFreeLeaderRewardToGo G σl σf t z = 0 := by
  rw [stateFreeLeaderRewardToGo]; exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))
@[simp] theorem stateFreeLeaderRewardToGo_terminal (z : MeanFieldState Xf) :
    stateFreeLeaderRewardToGo G σl σf T z = 0 := stateFreeLeaderRewardToGo_of_ge G σl σf le_rfl z
theorem stateFreeLeaderRewardToGo_step (t : Fin T) (z : MeanFieldState Xf) :
    stateFreeLeaderRewardToGo G σl σf t.val z = stateFreeLeaderBellmanObj G t
      (stateFreeLeaderRewardToGo G σl σf (t.val + 1)) z (σl t z) (σf t z) := by
  rw [stateFreeLeaderRewardToGo]; exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-! ### 4. Intrinsic State-Free SMFE Predicates, Soundness, and Completeness -/

/-- Global follower best-response optimality $\sigma^f \in BR^f(z, \sigma^l)$. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeFollowerBestResponse : Prop :=
  ∀ (t : ℕ) (z : MeanFieldState Xf) (xf : Xf) (σf' : StateFreeFollowerPolicy T Xf Af),
    stateFreeFollowerRewardToGo G σl σf σf' t z xf ≤ stateFreeFollowerRewardToGo G σl σf σf t z xf
/-- Follower best-response optimality on the continuation subgame starting at stage `t`. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeFollowerBestResponseOnSubgame (t : ℕ) : Prop :=
  ∀ (k : ℕ), t ≤ k → ∀ (z : MeanFieldState Xf) (xf : Xf) (σf' : StateFreeFollowerPolicy T Xf Af),
    stateFreeFollowerRewardToGo G σl σf σf' k z xf ≤ stateFreeFollowerRewardToGo G σl σf σf k z xf
@[simp] theorem isStateFreeFollowerBestResponseOnSubgame_zero_iff :
    IsStateFreeFollowerBestResponseOnSubgame G σl σf 0 ↔
      IsStateFreeFollowerBestResponse G σl σf := by
  simp [IsStateFreeFollowerBestResponseOnSubgame, IsStateFreeFollowerBestResponse]

/-- Mean-field trajectory consistency $z = \Lambda(\sigma^l, \sigma^f)$ on `(G, σl, σf, zTraj)`. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeMeanFieldConsistent : Prop :=
  zTraj 0 = G.initMeanField ∧ ∀ t : Fin T, zTraj t.succ = stateFreeMeanFieldUpdate
    (G.followerKernel t) (zTraj t.castSucc) (σl t (zTraj t.castSucc)) (σf t (zTraj t.castSucc))
theorem isStateFreeMeanFieldConsistent_forwardTraj :
    IsStateFreeMeanFieldConsistent G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) :=
  ⟨rfl, fun t ↦ stateFreeForwardMeanFieldTraj_succ G θ t⟩
theorem eq_stateFreeForwardMeanFieldTraj_of_isStateFreeMeanFieldConsistent
    (hCons : IsStateFreeMeanFieldConsistent G σl σf zTraj) :
    zTraj = stateFreeForwardMeanFieldTraj G (fun t z ↦ (σl t z, σf t z)) := by
  funext i; refine Fin.induction hCons.1 (fun t ih ↦ ?_) i
  rw [hCons.2 t, stateFreeForwardMeanFieldTraj_succ, ih]

/-- Full-commitment leader best-response optimality against global follower best responses. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeCommitmentLeaderBestResponse : Prop :=
  ∀ (t : ℕ) (z : MeanFieldState Xf) (σl' : StateFreeLeaderPolicy T Xf Al)
    (σf' : StateFreeFollowerPolicy T Xf Af), IsStateFreeFollowerBestResponse G σl' σf' →
    stateFreeLeaderRewardToGo G σl' σf' t z ≤ stateFreeLeaderRewardToGo G σl σf t z
/-- Full-commitment state-free Stackelberg Mean-Field Equilibrium. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeCommitmentSMFE : Prop :=
  IsStateFreeFollowerBestResponse G σl σf ∧ IsStateFreeMeanFieldConsistent G σl σf zTraj ∧
    IsStateFreeCommitmentLeaderBestResponse G σl σf

/-- Subgame-commitment leader best-response optimality on each continuation subgame `[t, T)`. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeSubgameCommitmentLeaderBestResponse : Prop :=
  ∀ (t : ℕ) (z : MeanFieldState Xf) (σl' : StateFreeLeaderPolicy T Xf Al)
    (σf' : StateFreeFollowerPolicy T Xf Af), IsStateFreeFollowerBestResponseOnSubgame G σl' σf' t →
    stateFreeLeaderRewardToGo G σl' σf' t z ≤ stateFreeLeaderRewardToGo G σl σf t z
/-- Subgame-commitment state-free Stackelberg Mean-Field Equilibrium. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeSubgameCommitmentSMFE : Prop :=
  IsStateFreeFollowerBestResponse G σl σf ∧ IsStateFreeMeanFieldConsistent G σl σf zTraj ∧
    IsStateFreeSubgameCommitmentLeaderBestResponse G σl σf
theorem isStateFreeCommitmentSMFE_of_isStateFreeSubgameCommitmentSMFE
    (h : IsStateFreeSubgameCommitmentSMFE G σl σf zTraj) :
    IsStateFreeCommitmentSMFE G σl σf zTraj :=
  ⟨h.1, h.2.1, fun t z σl' σf' hF ↦ h.2.2 t z σl' σf' fun k _ z' xf' σf'' ↦ hF k z' xf' σf''⟩

/-- Stagewise feedback leader best-response optimality evaluated intrinsically against stagewise
follower best responses under `stateFreeFollowerRewardToGo G σl σf σf (s.val + 1)`. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeFeedbackLeaderBestResponse : Prop :=
  ∀ (t : ℕ) (z : MeanFieldState Xf) (σl' : StateFreeLeaderPolicy T Xf Al)
    (σf' : StateFreeFollowerPolicy T Xf Af),
    (∀ (s : Fin T) (z' : MeanFieldState Xf), IsStateFreeStageFollowerBR G s
      (stateFreeFollowerRewardToGo G σl σf σf (s.val + 1)) z' (σl' s z') (σf' s z')) →
    stateFreeLeaderRewardToGo G σl' σf' t z ≤ stateFreeLeaderRewardToGo G σl σf t z
/-- Stagewise feedback state-free Stackelberg Mean-Field Equilibrium. -/
@[expose, nolint defsWithUnderscore]
def IsStateFreeFeedbackSMFE : Prop :=
  IsStateFreeFollowerBestResponse G σl σf ∧ IsStateFreeMeanFieldConsistent G σl σf zTraj ∧
    IsStateFreeFeedbackLeaderBestResponse G σl σf

private theorem followerRTG_eq_backward (t : ℕ)
    (h : ∀ s : Fin T, t ≤ s.val → ∀ z, σl s z = (θ s z).1 ∧ σfPop s z = (θ s z).2 ∧
      σf s z = (θ s z).2) (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeFollowerRewardToGo G σl σfPop σf t z xf =
      stateFreeBackwardFollowerValue G θ t z xf := by
  if ht : t < T then
    obtain ⟨hl, hp, hf⟩ := h ⟨t, ht⟩ le_rfl z
    rw [stateFreeFollowerRewardToGo_step G _ _ _ ⟨t, ht⟩,
      stateFreeBackwardFollowerValue_step G θ ⟨t, ht⟩, hl, hp, hf]
    dsimp only [stateFreeFollowerBellmanObj]; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
    rw [followerRTG_eq_backward (t + 1) fun s hs ↦ h s (Nat.le_of_succ_le hs)]
  else rw [stateFreeFollowerRewardToGo_of_ge G _ _ _ (not_lt.mp ht),
    stateFreeBackwardFollowerValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

private theorem leaderRTG_eq_backward (t : ℕ)
    (h : ∀ s : Fin T, t ≤ s.val → ∀ z, σl s z = (θ s z).1 ∧ σf s z = (θ s z).2)
    (z : MeanFieldState Xf) :
    stateFreeLeaderRewardToGo G σl σf t z = stateFreeBackwardLeaderValue G θ t z := by
  if ht : t < T then
    obtain ⟨hl, hf⟩ := h ⟨t, ht⟩ le_rfl z
    rw [stateFreeLeaderRewardToGo_step G _ _ ⟨t, ht⟩,
      stateFreeBackwardLeaderValue_step G θ ⟨t, ht⟩, hl, hf]
    dsimp only [stateFreeLeaderBellmanObj]; congr 1; ext al
    rw [leaderRTG_eq_backward (t + 1) fun s hs ↦ h s (Nat.le_of_succ_le hs)]
  else rw [stateFreeLeaderRewardToGo_of_ge G _ _ (not_lt.mp ht),
    stateFreeBackwardLeaderValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- One-step state-free follower Bellman inequality for any stage follower best response. -/
theorem stateFree_follower_bellman_ineq (t : Fin T) (z : MeanFieldState Xf)
    (hBR : IsStateFreeStageFollowerBR G t
      (stateFreeBackwardFollowerValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2)
    (xf : Xf) (df : PMF Af) :
    stateFreeFollowerBellmanObj G t (stateFreeBackwardFollowerValue G θ (t.val + 1)) z
        (stateFreeMeanFieldUpdate (G.followerKernel t) z (θ t z).1 (θ t z).2)
        (θ t z).1 df xf ≤ stateFreeBackwardFollowerValue G θ t.val z xf := by
  rw [stateFreeBackwardFollowerValue_step]; exact hBR xf df
/-- `stateFreeBackwardFollowerValue` equals the follower reward-to-go under `θ`. -/
theorem stateFreeBackwardFollowerValue_eq_rewardToGo (t : ℕ) (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeBackwardFollowerValue G θ t z xf =
      stateFreeFollowerRewardToGo G θ.leader θ.follower θ.follower t z xf :=
  (followerRTG_eq_backward G θ _ _ _ t (fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) z xf).symm

/-- One-step state-free leader Bellman inequality against any stage follower best response. -/
theorem stateFree_leader_bellman_ineq (t : Fin T) (z : MeanFieldState Xf)
    (hFP : IsStateFreeStageFixedPoint G t (stateFreeBackwardFollowerValue G θ (t.val + 1))
      (stateFreeBackwardLeaderValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2)
    (γl : PMF Al) (γf : FollowerPrescription Xf Af)
    (hBR : IsStateFreeStageFollowerBR G t
      (stateFreeBackwardFollowerValue G θ (t.val + 1)) z γl γf) :
    stateFreeLeaderBellmanObj G t (stateFreeBackwardLeaderValue G θ (t.val + 1)) z γl γf ≤
      stateFreeBackwardLeaderValue G θ t.val z := by
  rw [stateFreeBackwardLeaderValue_step]; exact hFP.2 γl γf hBR
/-- `stateFreeBackwardLeaderValue` equals the leader reward-to-go under `θ`. -/
theorem stateFreeBackwardLeaderValue_eq_rewardToGo (t : ℕ) (z : MeanFieldState Xf) :
    stateFreeBackwardLeaderValue G θ t z = stateFreeLeaderRewardToGo G θ.leader θ.follower t z :=
  (leaderRTG_eq_backward G θ _ _ t (fun _ _ _ ↦ ⟨rfl, rfl⟩) z).symm

private theorem followerRTG_le_backward (t : ℕ)
    (hBR : ∀ s : Fin T, t ≤ s.val → ∀ z', IsStateFreeStageFollowerBR G s
      (stateFreeBackwardFollowerValue G θ (s.val + 1)) z' (θ s z').1 (θ s z').2)
    (z : MeanFieldState Xf) (xf : Xf) :
    stateFreeFollowerRewardToGo G θ.leader θ.follower σf t z xf ≤
      stateFreeBackwardFollowerValue G θ t z xf := by
  if ht : t < T then
    rw [stateFreeFollowerRewardToGo_step G _ _ σf ⟨t, ht⟩]
    exact le_trans (stateFreeFollowerBellmanObj_mono G ⟨t, ht⟩ z _ (θ ⟨t, ht⟩ z).1
      (σf ⟨t, ht⟩ z xf) xf fun xf' ↦ followerRTG_le_backward (t + 1)
        (fun s hs ↦ hBR s (Nat.le_of_succ_le hs)) _ xf')
      (stateFree_follower_bellman_ineq G θ ⟨t, ht⟩ z (hBR ⟨t, ht⟩ le_rfl z) xf (σf ⟨t, ht⟩ z xf))
  else rw [stateFreeFollowerRewardToGo_of_ge G _ _ _ (not_lt.mp ht),
    stateFreeBackwardFollowerValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

theorem isStateFreeFollowerBestResponseOnSubgame_of_stageFollowerBR (t : ℕ)
    (hBR : ∀ s : Fin T, t ≤ s.val → ∀ z, IsStateFreeStageFollowerBR G s
      (stateFreeBackwardFollowerValue G θ (s.val + 1)) z (θ s z).1 (θ s z).2) :
    IsStateFreeFollowerBestResponseOnSubgame G θ.leader θ.follower t :=
  fun k hk z xf σf' ↦ (stateFreeBackwardFollowerValue_eq_rewardToGo G θ k z xf) ▸
    followerRTG_le_backward G θ σf' k (fun s hs ↦ hBR s (le_trans hk hs)) z xf
/-- Stage follower best-response optimality everywhere implies global follower best response. -/
theorem isStateFreeFollowerBestResponse_of_stageFollowerBR
    (hBR : ∀ (t : Fin T) (z : MeanFieldState Xf), IsStateFreeStageFollowerBR G t
      (stateFreeBackwardFollowerValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2) :
    IsStateFreeFollowerBestResponse G θ.leader θ.follower :=
  (isStateFreeFollowerBestResponseOnSubgame_zero_iff G _ _).mp
    (isStateFreeFollowerBestResponseOnSubgame_of_stageFollowerBR G θ 0 fun s _ ↦ hBR s)

private theorem leaderRTG_le_backward (hθ : IsStateFreeEquilibriumGeneratingFn G θ)
    (hBR : ∀ (s : Fin T) (z' : MeanFieldState Xf), IsStateFreeStageFollowerBR G s
      (stateFreeBackwardFollowerValue G θ (s.val + 1)) z' (σl s z') (σf s z'))
    (t : ℕ) (z : MeanFieldState Xf) :
    stateFreeLeaderRewardToGo G σl σf t z ≤ stateFreeBackwardLeaderValue G θ t z := by
  if ht : t < T then
    rw [stateFreeLeaderRewardToGo_step G σl σf ⟨t, ht⟩]
    exact le_trans (stateFreeLeaderBellmanObj_mono G ⟨t, ht⟩ z (σl ⟨t, ht⟩ z) (σf ⟨t, ht⟩ z)
      (leaderRTG_le_backward hθ hBR (t + 1) _)) (stateFree_leader_bellman_ineq G θ ⟨t, ht⟩ z
        (hθ ⟨t, ht⟩ z) (σl ⟨t, ht⟩ z) (σf ⟨t, ht⟩ z) (hBR ⟨t, ht⟩ z))
  else rw [stateFreeLeaderRewardToGo_of_ge G _ _ (not_lt.mp ht),
    stateFreeBackwardLeaderValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- Soundness of backward-forward recursion for general horizon `T`: any equilibrium generating
function `θ` induces a stagewise feedback SMFE (`IsStateFreeFeedbackSMFE`). -/
theorem isStateFreeFeedbackSMFE_of_backwardForwardRecursion
    (hθ : IsStateFreeEquilibriumGeneratingFn G θ) :
    IsStateFreeFeedbackSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) := by
  refine ⟨isStateFreeFollowerBestResponse_of_stageFollowerBR G θ fun t z ↦ (hθ t z).1,
    isStateFreeMeanFieldConsistent_forwardTraj G θ, fun t z σl' σf' hBR ↦ ?_⟩
  rw [← stateFreeBackwardLeaderValue_eq_rewardToGo G θ t z]
  refine leaderRTG_le_backward G θ σl' σf' hθ (fun s z' ↦ ?_) t z
  have hV : stateFreeBackwardFollowerValue G θ (s.val + 1) =
      stateFreeFollowerRewardToGo G θ.leader θ.follower θ.follower (s.val + 1) := by
    ext w xf; exact stateFreeBackwardFollowerValue_eq_rewardToGo G θ (s.val + 1) w xf
  rw [hV]; exact hBR s z'

/-- Soundness of backward-forward recursion for `T ≤ 1`: any equilibrium generating function `θ`
induces a full-commitment SMFE (`IsStateFreeCommitmentSMFE`). -/
theorem isStateFreeCommitmentSMFE_of_backwardForwardRecursion_of_le_one (hT : T ≤ 1)
    (hθ : IsStateFreeEquilibriumGeneratingFn G θ) :
    IsStateFreeCommitmentSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) := by
  have hFB := isStateFreeFeedbackSMFE_of_backwardForwardRecursion G θ hθ
  refine ⟨hFB.1, hFB.2.1, fun t z σl' σf' hF' ↦ hFB.2.2 t z σl' σf' fun s z' xf df ↦ ?_⟩
  have hz : ∀ sl sp sf, stateFreeFollowerRewardToGo G sl sp sf (s.val + 1) = fun _ _ ↦ 0 :=
    fun _ _ _ ↦ by ext; exact stateFreeFollowerRewardToGo_of_ge G _ _ _ (by omega) _ _
  have hineq := hF' s.val z' xf (fun _ _ _ ↦ df)
  rw [stateFreeFollowerRewardToGo_step G σl' σf' _ s,
    stateFreeFollowerRewardToGo_step G σl' σf' _ s, hz, hz] at hineq
  rwa [hz]

private theorem isStateFreeFeedbackSMFE_of_isStateFreeCommitmentSMFE_of_le_one (hT : T ≤ 1)
    (hC : IsStateFreeCommitmentSMFE G σl σf zTraj) :
    IsStateFreeFeedbackSMFE G σl σf zTraj := by
  refine ⟨hC.1, hC.2.1, fun t z σl' σf' hStageBR' ↦ hC.2.2 t z σl' σf'
    (isStateFreeFollowerBestResponse_of_stageFollowerBR G (fun s z' ↦ (σl' s z', σf' s z'))
      fun s z' ↦ ?_)⟩
  have hZero : stateFreeFollowerRewardToGo G σl σf σf (s.val + 1) =
      stateFreeBackwardFollowerValue G (fun s z' ↦ (σl' s z', σf' s z')) (s.val + 1) := by
    ext; rw [stateFreeFollowerRewardToGo_of_ge G _ _ _ (by omega),
      stateFreeBackwardFollowerValue_of_ge G _ (by omega)]
  have hs := hStageBR' s z'; rwa [hZero] at hs

/-- When `T ≤ 1`, `IsStateFreeSubgameCommitmentSMFE` and `IsStateFreeFeedbackSMFE` coincide. -/
theorem isStateFreeSubgameCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one (hT : T ≤ 1) :
    IsStateFreeSubgameCommitmentSMFE G σl σf zTraj ↔
      IsStateFreeFeedbackSMFE G σl σf zTraj := by
  refine ⟨fun hSub ↦ isStateFreeFeedbackSMFE_of_isStateFreeCommitmentSMFE_of_le_one G σl σf zTraj hT
      (isStateFreeCommitmentSMFE_of_isStateFreeSubgameCommitmentSMFE G σl σf zTraj hSub),
    fun hFb ↦ ?_⟩
  refine ⟨hFb.1, hFb.2.1, fun t z σl' σf' hSubBR' ↦ ?_⟩
  if ht : t < T then
    obtain rfl : t = 0 := by omega
    refine hFb.2.2 0 z σl' σf' fun s z' xf df ↦ ?_
    have hz : ∀ sl sp sf, stateFreeFollowerRewardToGo G sl sp sf (s.val + 1) = fun _ _ ↦ 0 :=
      fun _ _ _ ↦ by ext; exact stateFreeFollowerRewardToGo_of_ge G _ _ _ (by omega) _ _
    have hineq := hSubBR' s.val (Nat.zero_le _) z' xf (fun _ _ _ ↦ df)
    rw [stateFreeFollowerRewardToGo_step G σl' σf' _ s,
      stateFreeFollowerRewardToGo_step G σl' σf' _ s, hz, hz] at hineq
    rwa [hz]
  else rw [stateFreeLeaderRewardToGo_of_ge G _ _ (not_lt.mp ht),
    stateFreeLeaderRewardToGo_of_ge G _ _ (not_lt.mp ht)]

/-- When `T ≤ 1`, `IsStateFreeCommitmentSMFE` and `IsStateFreeFeedbackSMFE` coincide. -/
theorem isStateFreeCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one (hT : T ≤ 1) :
    IsStateFreeCommitmentSMFE G σl σf zTraj ↔
      IsStateFreeFeedbackSMFE G σl σf zTraj :=
  ⟨isStateFreeFeedbackSMFE_of_isStateFreeCommitmentSMFE_of_le_one G σl σf zTraj hT, fun hFb ↦
    isStateFreeCommitmentSMFE_of_isStateFreeSubgameCommitmentSMFE G σl σf zTraj
      ((isStateFreeSubgameCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one
        G σl σf zTraj hT).mpr hFb)⟩

/-- When `T ≤ 1`, backward-forward recursion from `θ` yields an
`IsStateFreeSubgameCommitmentSMFE`. -/
theorem isStateFreeSubgameCommitmentSMFE_of_backwardForwardRecursion_of_le_one (hT : T ≤ 1)
    (hθ : IsStateFreeEquilibriumGeneratingFn G θ) :
    IsStateFreeSubgameCommitmentSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) :=
  (isStateFreeSubgameCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one G _ _ _ hT).mpr
    (isStateFreeFeedbackSMFE_of_backwardForwardRecursion G θ hθ)

/-- Global follower best response implies `IsStateFreeStageFollowerBR` at every `(t, z)`. -/
theorem isStateFreeStageFollowerBR_of_isStateFreeFollowerBestResponse
    (hF : IsStateFreeFollowerBestResponse G θ.leader θ.follower) (t : Fin T)
    (z : MeanFieldState Xf) : IsStateFreeStageFollowerBR G t
      (stateFreeBackwardFollowerValue G θ (t.val + 1)) z (θ t z).1 (θ t z).2 := by
  intro xf df
  let σf' : StateFreeFollowerPolicy T Xf Af := fun s z' xf' ↦ if s = t then df else (θ s z').2 xf'
  have hafter : stateFreeFollowerRewardToGo G θ.leader θ.follower σf' (t.val + 1) =
      stateFreeBackwardFollowerValue G θ (t.val + 1) := by
    ext w xf'; refine followerRTG_eq_backward G θ _ _ σf' (t.val + 1) (fun s hs _ ↦ ?_) w xf'
    exact ⟨rfl, rfl, by ext; simp [σf', show s ≠ t by rintro rfl; omega]⟩
  have hdev := hF t.val z xf σf'
  rw [stateFreeFollowerRewardToGo_step G _ _ σf' t, hafter,
    ← stateFreeBackwardFollowerValue_eq_rewardToGo G θ t.val z xf,
    stateFreeBackwardFollowerValue_step] at hdev
  simpa [σf'] using hdev

private theorem stageFixedPoint_of_oneStepDev
    (hF : IsStateFreeFollowerBestResponse G θ.leader θ.follower)
    (hDev : ∀ (t : Fin T) (z : MeanFieldState Xf) (θ' : StateFreeCommonAgentPolicy T Xf Al Af),
      (∀ (s : Fin T) (z' : MeanFieldState Xf), IsStateFreeStageFollowerBR G s
        (stateFreeFollowerRewardToGo G θ.leader θ.follower θ.follower (s.val + 1))
        z' (θ' s z').1 (θ' s z').2) →
      IsStateFreeFollowerBestResponseOnSubgame G θ'.leader θ'.follower t.val →
      stateFreeLeaderRewardToGo G θ'.leader θ'.follower t.val z ≤
        stateFreeLeaderRewardToGo G θ.leader θ.follower t.val z) :
    IsStateFreeEquilibriumGeneratingFn G θ := by
  classical
  have hStageF := isStateFreeStageFollowerBR_of_isStateFreeFollowerBestResponse G θ hF
  have hValF : ∀ k, stateFreeBackwardFollowerValue G θ k =
      stateFreeFollowerRewardToGo G θ.leader θ.follower θ.follower k := fun k ↦
    funext fun w ↦ funext fun xf ↦ stateFreeBackwardFollowerValue_eq_rewardToGo G θ k w xf
  intro t z; refine ⟨hStageF t z, fun γl' γf' hBR' ↦ ?_⟩
  let θ' : StateFreeCommonAgentPolicy T Xf Al Af :=
    fun s z' ↦ if s = t ∧ z' = z then (γl', γf') else θ s z'
  have hAgree : ∀ {k : ℕ}, t.val < k → ∀ s : Fin T, k ≤ s.val → ∀ z', θ' s z' = θ s z' :=
    fun hk s hs z' ↦ by simp [θ', show s ≠ t by rintro rfl; omega]
  have hStageAll : ∀ (s : Fin T) (z' : MeanFieldState Xf), IsStateFreeStageFollowerBR G s
      (stateFreeBackwardFollowerValue G θ (s.val + 1)) z' (θ' s z').1 (θ' s z').2 := fun s z' ↦ by
    by_cases hsz : s = t ∧ z' = z
    · rcases hsz with ⟨rfl, rfl⟩; simpa [θ'] using hBR'
    · simpa [θ', hsz] using hStageF s z'
  have hSubBR : IsStateFreeFollowerBestResponseOnSubgame G θ'.leader θ'.follower t.val := by
    refine isStateFreeFollowerBestResponseOnSubgame_of_stageFollowerBR G θ' t.val fun s hs z' ↦ ?_
    have hV : stateFreeBackwardFollowerValue G θ' (s.val + 1) =
        stateFreeBackwardFollowerValue G θ (s.val + 1) := by
      ext w xf
      rw [stateFreeBackwardFollowerValue_eq_rewardToGo G θ' (s.val + 1) w xf]
      refine followerRTG_eq_backward G θ _ _ _ (s.val + 1) (fun r hr u ↦ ?_) w xf
      have hEq := hAgree (show t.val < s.val + 1 by omega) r hr u
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq, congrArg Prod.snd hEq⟩
    rw [hV]; exact hStageAll s z'
  have hafterL : stateFreeLeaderRewardToGo G θ'.leader θ'.follower (t.val + 1) =
      stateFreeBackwardLeaderValue G θ (t.val + 1) := by
    ext w; refine leaderRTG_eq_backward G θ _ _ (t.val + 1) (fun r hr u ↦ ?_) w
    have hEq := hAgree (Nat.lt_succ_self t.val) r hr u
    exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  have hineq := hDev t z θ' (fun s z' ↦ by rw [← hValF (s.val + 1)]; exact hStageAll s z') hSubBR
  rw [stateFreeLeaderRewardToGo_step G _ _ t, hafterL,
    ← stateFreeBackwardLeaderValue_eq_rewardToGo G θ t.val z,
    stateFreeBackwardLeaderValue_step] at hineq
  simpa [θ', StateFreeCommonAgentPolicy.leader, StateFreeCommonAgentPolicy.follower] using hineq

/-- Equivalence between `IsStateFreeFeedbackSMFE` along the forward mean-field trajectory and
`IsStateFreeEquilibriumGeneratingFn`. -/
theorem isStateFreeFeedbackSMFE_iff_isStateFreeEquilibriumGeneratingFn :
    IsStateFreeFeedbackSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) ↔
      IsStateFreeEquilibriumGeneratingFn G θ :=
  ⟨fun h ↦ stageFixedPoint_of_oneStepDev G θ h.1 fun t z _ hStage _ ↦ h.2.2 t.val z _ _ hStage,
    isStateFreeFeedbackSMFE_of_backwardForwardRecursion G θ⟩
/-- Completeness of backward-forward recursion for stagewise feedback SMFE: any state-free feedback
SMFE `(σl, σf, zTraj)` arises via forward recursion from an equilibrium generating function `θ`. -/
theorem exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeFeedbackSMFE
    (hSMFE : IsStateFreeFeedbackSMFE G σl σf zTraj) :
    ∃ θ : StateFreeCommonAgentPolicy T Xf Al Af, IsStateFreeEquilibriumGeneratingFn G θ ∧
      θ.leader = σl ∧ θ.follower = σf ∧ stateFreeForwardMeanFieldTraj G θ = zTraj :=
  ⟨fun t z ↦ (σl t z, σf t z), stageFixedPoint_of_oneStepDev G (fun t z ↦ (σl t z, σf t z))
    hSMFE.1 (fun t z _ hStage _ ↦ hSMFE.2.2 t.val z _ _ hStage), rfl, rfl,
    (eq_stateFreeForwardMeanFieldTraj_of_isStateFreeMeanFieldConsistent G σl σf zTraj
      hSMFE.2.1).symm⟩
/-- Completeness of backward-forward recursion for subgame-commitment SMFE: any state-free
subgame-commitment SMFE `(σl, σf, zTraj)` arises via forward recursion from an equilibrium
generating function `θ`. -/
theorem exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeSubgameCommitmentSMFE
    (hSMFE : IsStateFreeSubgameCommitmentSMFE G σl σf zTraj) :
    ∃ θ : StateFreeCommonAgentPolicy T Xf Al Af, IsStateFreeEquilibriumGeneratingFn G θ ∧
      θ.leader = σl ∧ θ.follower = σf ∧ stateFreeForwardMeanFieldTraj G θ = zTraj :=
  ⟨fun t z ↦ (σl t z, σf t z), stageFixedPoint_of_oneStepDev G (fun t z ↦ (σl t z, σf t z))
    hSMFE.1 (fun t z _ _ hSub ↦ hSMFE.2.2 t.val z _ _ hSub), rfl, rfl,
    (eq_stateFreeForwardMeanFieldTraj_of_isStateFreeMeanFieldConsistent G σl σf zTraj
      hSMFE.2.1).symm⟩

/-- When `T ≤ 1`, every `IsStateFreeCommitmentSMFE` arises via forward recursion from an equilibrium
generating function `θ`. -/
theorem exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeCommitmentSMFE_of_le_one (hT : T ≤ 1)
    (hSMFE : IsStateFreeCommitmentSMFE G σl σf zTraj) :
    ∃ θ : StateFreeCommonAgentPolicy T Xf Al Af, IsStateFreeEquilibriumGeneratingFn G θ ∧
      θ.leader = σl ∧ θ.follower = σf ∧ stateFreeForwardMeanFieldTraj G θ = zTraj :=
  exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeFeedbackSMFE G σl σf zTraj
    ((isStateFreeCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one G σl σf zTraj hT).mp hSMFE)

end StateFreeGame

end Papers.arxiv_2201_05959

end
