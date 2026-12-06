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

public import Papers.arxiv_2201_05959.CommonAgent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage Bellman Operators, Backward Value Recursion, and Social-Welfare Leader Utility

This module formalizes the stage Bellman operators, coupled stage Stackelberg fixed-point equations,
backward value recursion $(V_t^f, V_t^l)$, common-agent equilibrium generating function predicate,
and the social-welfare-maximizing leader stage utility from Deepanshu Vasal and Randall Berry,
*"Master Equation for Discrete-Time Stackelberg Mean Field Games with single leader"*
(`arXiv:2201.05959v1`).

## Main declarations

- `Papers.arxiv_2201_05959.stageFollowerInstantReward`,
  `Papers.arxiv_2201_05959.stageFollowerBellmanObj`,
  `Papers.arxiv_2201_05959.IsStageFollowerBR`,
  `Papers.arxiv_2201_05959.stageFollowerBRSet`: stage follower expected reward, Bellman objective,
  and best-response correspondence $\bar{BR}_t^f(\pi_t, z_t, \gamma_t^l)$.
- `Papers.arxiv_2201_05959.stageLeaderBellmanObj`,
  `Papers.arxiv_2201_05959.stageLeaderBellmanObj_eq_sum_xf_af`,
  `Papers.arxiv_2201_05959.IsStageStackelbergFixedPoint`: stage leader Bellman objective and
  coupled stage Stackelberg fixed-point predicate.
- `Papers.arxiv_2201_05959.backwardFollowerValue`,
  `Papers.arxiv_2201_05959.backwardLeaderValue`,
  `Papers.arxiv_2201_05959.IsBackwardEquilibriumGeneratingFn`: backward value recursion
  $(V_t^f, V_t^l)$ and common-agent equilibrium generating function predicate.
- `Papers.arxiv_2201_05959.socialWelfareLeaderReward`: social-welfare-maximizing leader stage
  utility.

## Source correspondence

- Section IV-A (`Main2.tex` lines 404–447):
  `stageFollowerInstantReward`, `stageFollowerBellmanObj`, `IsStageFollowerBR`,
  `stageFollowerBRSet`, `stageLeaderBellmanObj`, `stageLeaderBellmanObj_eq_sum_xf_af`,
  `IsStageStackelbergFixedPoint`, `backwardFollowerValue`, `backwardLeaderValue`,
  `IsBackwardEquilibriumGeneratingFn`.
- Section IV Remark (`Main2.tex` lines 499–502): `socialWelfareLeaderReward`,
  `socialWelfareLeaderReward_eq_expect`,
  `expect_socialWelfareLeaderReward_eq_expect_stageFollowerInstantReward`.

## Formalization notes

On line 432, the leader's stage expectation includes the factor
$z_t(x_t^f) \hat{\gamma}_t^f(a_t^f \mid x_t^f)$, which sums to `1` over $(x_t^f, a_t^f)$
(`stageLeaderBellmanObj_eq_sum_xf_af`).
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. Stage Expected Rewards, Bellman Objectives, and Fixed-Point Equations -/

section StageFollowerInstant

variable {T : ℕ} {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Al] [Fintype Af]

/-- Stage follower instantaneous expected reward under common belief `π`, leader prescription `γl`,
and follower mixed action `df : PMF Af` at private state `xf`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageFollowerInstantReward (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) : ℝ :=
  ∑ xl : Xl, ∑ al : Al, ∑ af : Af,
    (π xl).toReal * (df af).toReal * (γl xl al).toReal * G.followerReward t z xl xf al af

theorem stageFollowerInstantReward_def (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) :
    stageFollowerInstantReward G t π z γl df xf =
      ∑ xl : Xl, ∑ al : Al, ∑ af : Af,
        (π xl).toReal * (df af).toReal * (γl xl al).toReal * G.followerReward t z xl xf al af :=
  rfl

end StageFollowerInstant

section StageOperators

variable {T : ℕ} {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] [Fintype Al] [Fintype Af]

/-- Stage follower Bellman objective (one-step expected reward plus discounted continuation value
`Vnext` evaluated at the Bayes-updated leader belief and next mean-field state `zNext`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageFollowerBellmanObj (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z zNext : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) : ℝ :=
  ∑ xl : Xl, ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
    (π xl).toReal * (df af).toReal * (γl xl al).toReal *
      (G.followerKernel t z xf al af xf').toReal *
      (G.followerReward t z xl xf al af +
        G.discount * Vnext (beliefUpdate (G.leaderKernel t) π z γl al) zNext xf')

theorem stageFollowerBellmanObj_def (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z zNext : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) :
    stageFollowerBellmanObj G t Vnext π z zNext γl df xf =
      ∑ xl : Xl, ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
        (π xl).toReal * (df af).toReal * (γl xl al).toReal *
          (G.followerKernel t z xf al af xf').toReal *
          (G.followerReward t z xl xf al af +
            G.discount * Vnext (beliefUpdate (G.leaderKernel t) π z γl al) zNext xf') :=
  rfl

/-- With zero continuation value `Vnext = 0`, `stageFollowerBellmanObj` reduces to
`stageFollowerInstantReward`. -/
@[simp]
theorem stageFollowerBellmanObj_zero_continuation (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z zNext : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) :
    stageFollowerBellmanObj G t (fun _ _ _ ↦ 0) π z zNext γl df xf =
      stageFollowerInstantReward G t π z γl df xf := by
  unfold stageFollowerBellmanObj stageFollowerInstantReward
  congr 1; ext xl; congr 1; ext al; congr 1; ext af
  simp only [mul_zero, add_zero]
  calc
    (∑ xf' : Xf,
        (π xl).toReal * (df af).toReal * (γl xl al).toReal *
          (G.followerKernel t z xf al af xf').toReal *
          G.followerReward t z xl xf al af) =
      ((π xl).toReal * (df af).toReal * (γl xl al).toReal *
          G.followerReward t z xl xf al af) *
        ∑ xf' : Xf, (G.followerKernel t z xf al af xf').toReal := by
      rw [Finset.mul_sum]; congr 1; ext xf'; ring
    _ = (π xl).toReal * (df af).toReal * (γl xl al).toReal * G.followerReward t z xl xf al af := by
      rw [PMF.sum_toReal_eq_one, mul_one]

/-- Monotonicity of `stageFollowerBellmanObj` with respect to the continuation value `Vnext`. -/
theorem stageFollowerBellmanObj_mono (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    {V₁ V₂ : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ}
    (hV : ∀ π' z' xf', V₁ π' z' xf' ≤ V₂ π' z' xf')
    (π : LeaderBelief Xl) (z zNext : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
    (df : PMF Af) (xf : Xf) :
    stageFollowerBellmanObj G t V₁ π z zNext γl df xf ≤
      stageFollowerBellmanObj G t V₂ π z zNext γl df xf := by
  unfold stageFollowerBellmanObj
  refine Finset.sum_le_sum fun xl _ ↦ Finset.sum_le_sum fun al _ ↦
    Finset.sum_le_sum fun af _ ↦ Finset.sum_le_sum fun xf' _ ↦ ?_
  have hw :
      0 ≤ (π xl).toReal * (df af).toReal * (γl xl al).toReal *
        (G.followerKernel t z xf al af xf').toReal :=
    mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  refine mul_le_mul_of_nonneg_left ?_ hw
  linarith [mul_le_mul_of_nonneg_left
    (hV (beliefUpdate (G.leaderKernel t) π z γl al) zNext xf') G.discount_nonneg]

/-- Stage follower mean-field best-response fixed-point predicate
$\gamma_t^f \in \bar{BR}_t^f(\pi_t, z_t, \gamma_t^l)$. -/
@[expose, nolint defsWithUnderscore]
def IsStageFollowerBR (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) : Prop :=
  ∀ (xf : Xf) (df : PMF Af),
    stageFollowerBellmanObj G t Vnext π z
        (meanFieldUpdate (G.followerKernel t) π z γl γf) γl df xf ≤
      stageFollowerBellmanObj G t Vnext π z
        (meanFieldUpdate (G.followerKernel t) π z γl γf) γl (γf xf) xf

theorem isStageFollowerBR_iff (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) :
    IsStageFollowerBR G t Vnext π z γl γf ↔
      ∀ (xf : Xf) (df : PMF Af),
        stageFollowerBellmanObj G t Vnext π z
            (meanFieldUpdate (G.followerKernel t) π z γl γf) γl df xf ≤
          stageFollowerBellmanObj G t Vnext π z
            (meanFieldUpdate (G.followerKernel t) π z γl γf) γl (γf xf) xf :=
  by rfl

/-- Stage follower best-response correspondence set $\bar{BR}_t^f(\pi_t, z_t, \gamma_t^l)$. -/
@[expose, nolint defsWithUnderscore]
def stageFollowerBRSet (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) : Set (FollowerPrescription Xf Af) :=
  { γf | IsStageFollowerBR G t Vnext π z γl γf }

theorem stageFollowerBRSet_def (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (γl : LeaderPrescription Xl Al) :
    stageFollowerBRSet G t Vnext π z γl = { γf | IsStageFollowerBR G t Vnext π z γl γf } :=
  rfl

@[simp]
theorem mem_stageFollowerBRSet_iff (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (Vnext : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) :
    γf ∈ stageFollowerBRSet G t Vnext π z γl ↔ IsStageFollowerBR G t Vnext π z γl γf :=
  by rfl

/-- Stage leader Bellman objective at private leader state `xl` under prescriptions `(γl, γf)` and
continuation value `VnextL`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageLeaderBellmanObj (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (VnextL : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (xl : Xl) : ℝ :=
  ∑ al : Al, ∑ xl' : Xl,
    (γl xl al).toReal * (G.leaderKernel t z xl al xl').toReal *
      (G.leaderReward t z xl al +
        G.discount * VnextL (beliefUpdate (G.leaderKernel t) π z γl al)
          (meanFieldUpdate (G.followerKernel t) π z γl γf) xl')

theorem stageLeaderBellmanObj_def (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (VnextL : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (xl : Xl) :
    stageLeaderBellmanObj G t VnextL π z γl γf xl =
      ∑ al : Al, ∑ xl' : Xl,
        (γl xl al).toReal * (G.leaderKernel t z xl al xl').toReal *
          (G.leaderReward t z xl al +
            G.discount * VnextL (beliefUpdate (G.leaderKernel t) π z γl al)
              (meanFieldUpdate (G.followerKernel t) π z γl γf) xl') :=
  rfl

/-- Weighting the leader's stage Bellman expectation by
$z_t(x_t^f) \hat{\gamma}_t^f(a_t^f \mid x_t^f)$ and summing over $(x_t^f, a_t^f)$ equals
`stageLeaderBellmanObj`. -/
theorem stageLeaderBellmanObj_eq_sum_xf_af (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (VnextL : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (xl : Xl) :
    (∑ xf : Xf, ∑ af : Af, ∑ al : Al, ∑ xl' : Xl,
      (z xf).toReal * (γf xf af).toReal * (γl xl al).toReal *
        (G.leaderKernel t z xl al xl').toReal *
        (G.leaderReward t z xl al +
          G.discount * VnextL (beliefUpdate (G.leaderKernel t) π z γl al)
            (meanFieldUpdate (G.followerKernel t) π z γl γf) xl')) =
      stageLeaderBellmanObj G t VnextL π z γl γf xl := by
  have h_inner :
      ∀ (xf : Xf) (af : Af),
        (∑ al : Al, ∑ xl' : Xl,
          (z xf).toReal * (γf xf af).toReal * (γl xl al).toReal *
            (G.leaderKernel t z xl al xl').toReal *
            (G.leaderReward t z xl al +
              G.discount * VnextL (beliefUpdate (G.leaderKernel t) π z γl al)
                (meanFieldUpdate (G.followerKernel t) π z γl γf) xl')) =
          ((z xf).toReal * (γf xf af).toReal) *
            stageLeaderBellmanObj G t VnextL π z γl γf xl := by
    intro xf af
    unfold stageLeaderBellmanObj
    rw [Finset.mul_sum]; congr 1; ext al; rw [Finset.mul_sum]; congr 1; ext xl'; ring
  simp_rw [h_inner, ← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
    PMF.sum_toReal_eq_one, one_mul]

/-- Monotonicity of `stageLeaderBellmanObj` with respect to the continuation value `VnextL`. -/
theorem stageLeaderBellmanObj_mono (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    {V₁ V₂ : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ}
    (hV : ∀ π' z' xl', V₁ π' z' xl' ≤ V₂ π' z' xl')
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (xl : Xl) :
    stageLeaderBellmanObj G t V₁ π z γl γf xl ≤
      stageLeaderBellmanObj G t V₂ π z γl γf xl := by
  unfold stageLeaderBellmanObj
  refine Finset.sum_le_sum fun al _ ↦ Finset.sum_le_sum fun xl' _ ↦ ?_
  have hw : 0 ≤ (γl xl al).toReal * (G.leaderKernel t z xl al xl').toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine mul_le_mul_of_nonneg_left ?_ hw
  linarith [mul_le_mul_of_nonneg_left
    (hV (beliefUpdate (G.leaderKernel t) π z γl al)
      (meanFieldUpdate (G.followerKernel t) π z γl γf) xl')
    G.discount_nonneg]

/-- Coupled stage Stackelberg fixed-point condition asserting that `γf` is a stage follower best
response to `γl` and `(γl, γf)` maximizes `stageLeaderBellmanObj` over all pairs `(γl', γf')` with
`γf' ∈ stageFollowerBRSet G t VnextF π z γl'`. -/
@[expose, nolint defsWithUnderscore]
def IsStageStackelbergFixedPoint (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (VnextF : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (VnextL : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) : Prop :=
  IsStageFollowerBR G t VnextF π z γl γf ∧
    ∀ (xl : Xl) (γl' : LeaderPrescription Xl Al) (γf' : FollowerPrescription Xf Af),
      IsStageFollowerBR G t VnextF π z γl' γf' →
        stageLeaderBellmanObj G t VnextL π z γl' γf' xl ≤
          stageLeaderBellmanObj G t VnextL π z γl γf xl

theorem isStageStackelbergFixedPoint_iff (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (VnextF : LeaderBelief Xl → MeanFieldState Xf → Xf → ℝ)
    (VnextL : LeaderBelief Xl → MeanFieldState Xf → Xl → ℝ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) :
    IsStageStackelbergFixedPoint G t VnextF VnextL π z γl γf ↔
      IsStageFollowerBR G t VnextF π z γl γf ∧
        ∀ (xl : Xl) (γl' : LeaderPrescription Xl Al) (γf' : FollowerPrescription Xf Af),
          IsStageFollowerBR G t VnextF π z γl' γf' →
            stageLeaderBellmanObj G t VnextL π z γl' γf' xl ≤
              stageLeaderBellmanObj G t VnextL π z γl γf xl :=
  by rfl

/-! ### 2. Backward Value Recursion -/

/-- Backward-recursive follower value function $V_t^f(\pi_t, z_t, x_t^f)$ generated by a
common-agent policy `θ` with terminal value `0` for `t ≥ T`. -/
@[nolint defsWithUnderscore]
noncomputable def backwardFollowerValue (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : ℕ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    stageFollowerBellmanObj G tFin (backwardFollowerValue G θ (t + 1)) π z
      (meanFieldUpdate (G.followerKernel tFin) π z (θ tFin π z).1 (θ tFin π z).2)
      (θ tFin π z).1 ((θ tFin π z).2 xf) xf
  else
    0
termination_by T - t

theorem backwardFollowerValue_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) {t : ℕ} (ht : T ≤ t)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    backwardFollowerValue G θ t π z xf = 0 := by
  show backwardFollowerValue G θ t π z xf = 0
  rw [backwardFollowerValue]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem backwardFollowerValue_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    backwardFollowerValue G θ T π z xf = 0 :=
  backwardFollowerValue_of_ge G θ le_rfl π z xf

theorem backwardFollowerValue_step (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    backwardFollowerValue G θ t.val π z xf =
      stageFollowerBellmanObj G t (backwardFollowerValue G θ (t.val + 1)) π z
        (meanFieldUpdate (G.followerKernel t) π z (θ t π z).1 (θ t π z).2)
        (θ t π z).1 ((θ t π z).2 xf) xf := by
  show backwardFollowerValue G θ t.val π z xf = _
  rw [backwardFollowerValue]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Backward-recursive leader value function $V_t^l(\pi_t, z_t, x_t^l)$ generated by a common-agent
policy `θ` with terminal value `0` for `t ≥ T`. -/
@[nolint defsWithUnderscore]
noncomputable def backwardLeaderValue (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : ℕ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    stageLeaderBellmanObj G tFin (backwardLeaderValue G θ (t + 1)) π z
      (θ tFin π z).1 (θ tFin π z).2 xl
  else
    0
termination_by T - t

theorem backwardLeaderValue_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) {t : ℕ} (ht : T ≤ t)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    backwardLeaderValue G θ t π z xl = 0 := by
  show backwardLeaderValue G θ t π z xl = 0
  rw [backwardLeaderValue]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem backwardLeaderValue_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    backwardLeaderValue G θ T π z xl = 0 :=
  backwardLeaderValue_of_ge G θ le_rfl π z xl

theorem backwardLeaderValue_step (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    backwardLeaderValue G θ t.val π z xl =
      stageLeaderBellmanObj G t (backwardLeaderValue G θ (t.val + 1)) π z
        (θ t π z).1 (θ t π z).2 xl := by
  show backwardLeaderValue G θ t.val π z xl = _
  rw [backwardLeaderValue]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- A common-agent policy `θ` is an equilibrium generating function in the backward recursion if
`θ t π z` solves `IsStageStackelbergFixedPoint` at every stage `t : Fin T`, belief `π`, and
mean-field state `z`. -/
@[expose, nolint defsWithUnderscore]
def IsBackwardEquilibriumGeneratingFn (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) : Prop :=
  ∀ (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf),
    IsStageStackelbergFixedPoint G t
      (backwardFollowerValue G θ (t.val + 1))
      (backwardLeaderValue G θ (t.val + 1))
      π z (θ t π z).1 (θ t π z).2

theorem isBackwardEquilibriumGeneratingFn_iff (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) :
    IsBackwardEquilibriumGeneratingFn G θ ↔
      ∀ (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf),
        IsStageStackelbergFixedPoint G t
          (backwardFollowerValue G θ (t.val + 1))
          (backwardLeaderValue G θ (t.val + 1))
          π z (θ t π z).1 (θ t π z).2 :=
  by rfl

end StageOperators

/-! ### 3. Social-Welfare-Maximizing Leader Stage Utility -/

section SocialWelfare

variable {Xl Xf Al Af : Type*} [Fintype Xf] [Fintype Af]

/-- Social-welfare-maximizing leader stage utility
$R^l(z_t, x_t^l, a_t^l, \gamma_t^f) = \sum_{x^f, a_t^f} z_t(x^f) \gamma_t^f(a_t^f \mid x^f)
R^f(z_t, x_t^l, x^f, a_t^l, a_t^f)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def socialWelfareLeaderReward
    (Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) : ℝ :=
  ∑ xf : Xf, ∑ af : Af, (z xf).toReal * (γf xf af).toReal * Rf z xl xf al af

theorem socialWelfareLeaderReward_def
    (Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward Rf z xl al γf =
      ∑ xf : Xf, ∑ af : Af, (z xf).toReal * (γf xf af).toReal * Rf z xl xf al af :=
  rfl

/-- `socialWelfareLeaderReward` equals the nested `pmfExpect` of `Rf` over `xf ~ z` and
`af ~ γf xf`. -/
theorem socialWelfareLeaderReward_eq_expect
    (Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward Rf z xl al γf =
      pmfExpect z (fun xf ↦ pmfExpect (γf xf) (fun af ↦ Rf z xl xf al af)) := by
  unfold socialWelfareLeaderReward
  simp_rw [pmfExpect_def]
  congr 1; ext xf; rw [Finset.mul_sum]; congr 1; ext af; ring

/-- Nonnegativity of `socialWelfareLeaderReward` when the follower reward `Rf` is nonnegative. -/
theorem socialWelfareLeaderReward_nonneg
    {Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ} {z : MeanFieldState Xf} {xl : Xl} {al : Al}
    (γf : FollowerPrescription Xf Af) (hRf : ∀ xf af, 0 ≤ Rf z xl xf al af) :
    0 ≤ socialWelfareLeaderReward Rf z xl al γf :=
  Finset.sum_nonneg fun xf _ ↦ Finset.sum_nonneg fun af _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hRf xf af)

/-- Additivity of `socialWelfareLeaderReward` with respect to the follower reward `Rf`. -/
theorem socialWelfareLeaderReward_add
    (Rf₁ Rf₂ : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward (fun z' xl' xf' al' af' ↦
        Rf₁ z' xl' xf' al' af' + Rf₂ z' xl' xf' al' af') z xl al γf =
      socialWelfareLeaderReward Rf₁ z xl al γf + socialWelfareLeaderReward Rf₂ z xl al γf := by
  unfold socialWelfareLeaderReward
  simp only [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `socialWelfareLeaderReward`. -/
theorem socialWelfareLeaderReward_smul
    (c : ℝ) (Rf : MeanFieldState Xf → Xl → Xf → Al → Af → ℝ)
    (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward (fun z' xl' xf' al' af' ↦ c * Rf z' xl' xf' al' af') z xl al γf =
      c * socialWelfareLeaderReward Rf z xl al γf := by
  unfold socialWelfareLeaderReward
  simp only [Finset.mul_sum]
  congr 1; ext xf; congr 1; ext af; ring

/-- Constant follower reward `c` gives social-welfare leader reward `c`. -/
@[simp]
theorem socialWelfareLeaderReward_const
    (c : ℝ) (z : MeanFieldState Xf) (xl : Xl) (al : Al) (γf : FollowerPrescription Xf Af) :
    socialWelfareLeaderReward (fun _ _ _ _ _ ↦ c) z xl al γf = c := by
  rw [socialWelfareLeaderReward_eq_expect]
  simp

/-- Averaging `socialWelfareLeaderReward (G.followerReward t)` over `(xl, al)` under `π` and `γl`
equals the population expectation of `stageFollowerInstantReward`. -/
theorem expect_socialWelfareLeaderReward_eq_expect_stageFollowerInstantReward
    {T : ℕ} [Fintype Xl] [Fintype Al]
    (G : StackelbergMFG T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) :
    (∑ xl : Xl, ∑ al : Al,
      (π xl).toReal * (γl xl al).toReal *
        socialWelfareLeaderReward (G.followerReward t) z xl al γf) =
      pmfExpect z (fun xf ↦ stageFollowerInstantReward G t π z γl (γf xf) xf) := by
  unfold socialWelfareLeaderReward
  rw [pmfExpect_def]
  simp_rw [stageFollowerInstantReward_def G, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext xl
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  congr 1; ext xf; congr 1; ext xl; congr 1; ext al; congr 1; ext af; ring

end SocialWelfare

end Papers.arxiv_2201_05959

end
