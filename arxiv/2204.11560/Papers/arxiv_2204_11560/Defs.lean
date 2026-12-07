module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Step-Stress One-Shot Device Exponential Inference

Core mathematical definitions and basic API lemmas for the multiple step-stress accelerated life
test (SSALT) cumulative exposure model with exponential lifetimes, minimum density power divergence
estimators (MDPDEs), lifetime characteristics under normal operating conditions, and Z-type test
statistics.

## Main declarations

- `Papers.arxiv_2204_11560.StepStressPlan`: Experimental design for a $k$-stage step-stress
  accelerated life test with $L$ inspection times containing all stress-change times.
- `Papers.arxiv_2204_11560.simpleStepStressPlan`,
  `Papers.arxiv_2204_11560.twoStepElevenPlan`: Concrete non-degenerate SSALT plans.
- `Papers.arxiv_2204_11560.rate`, `stageRate`, `stageExposure`, `cumHazard`, `shift`,
  `shiftDeriv`, `cumExpCdf`, `cumExpPdf`, `cellProb`, `cellSimplex`, `empProb`,
  `multinomialLikelihood`: Cumulative exposure exponential model and multinomial likelihood.
- `Papers.arxiv_2204_11560.dpdLoss`: Discrete density power divergence ($\beta > 0$) unified
  with `InformationTheory.discreteKLDiv` at $\beta = 0$.
- `Papers.arxiv_2204_11560.zVec`, `cellGrad`, `jacobianW`, `dpdEstimatingVec`, `infoJ`,
  `infoK`, `fisherInfo`, `asympCov`: Derivative matrices, estimating equations, and asymptotic
  variance-covariance matrices.
- `Papers.arxiv_2204_11560.reliability`, `lifetimeQuantile`, `meanLifetime`,
  `reliabilityGrad`, `quantileGrad`, `meanLifetimeGrad`: Normal-operating-condition lifetime
  functionals and their gradients.
- `Papers.arxiv_2204_11560.zTypeStat`, `genZTypeStat`: Scalar and multivariate Z-type test
  statistics for linear hypotheses.

## Source correspondence

Formalizes the definitions from `arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`):
- Section 2 (`sec:modelformulation`, eqs. `eq:distributionT`, `eq:ai`, `eq:densityT`,
  `eq:loglinear`, `eq:th.prob`, `eq:KL`);
- Section 3 (`sec:MDPDE`, eqs. `eq:DPDloss`, `eq:zj`, `aast`, `eq:JK`);
- Section 5 (`sec:interval`, eqs. `eq:survival`, `eq:quantiles`, `eq:loglinearmean`, and
  gradients in `thm:asymptoticreliability`, `thm:asymptoticquantiles`, `thm:asymptoticmean`);
- Section 6 (`sec:robusttest`, eq. `eq:Ztypest` and generalized statistic).

## Formalization Notes

See `README.md#formalization-notes`.
-/

open scoped Matrix RealInnerProductSpace NNReal
open Real

namespace Papers.arxiv_2204_11560

private lemma sum_fin_sub {M : Type*} [AddCommGroup M] :
    ∀ {n : ℕ} (f : Fin (n + 1) → M),
      ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub (fun i : Fin (n + 1) ↦ f i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
    rw [ih]
    change (f (Fin.last n).castSucc - f 0) + (f (Fin.last (n + 1)) - f (Fin.last n).castSucc) =
      f (Fin.last (n + 1)) - f 0
    abel

public section

/-! ### 1. Step-Stress Accelerated Life Test Plan -/

/-- A $k$-stage multiple step-stress accelerated life test (SSALT) experimental plan with $L$
inspection times $0 = t_0 < t_1 < \dots < t_L = \tau_k$ containing all stress-change times
$0 = \tau_0 < \tau_1 < \dots < \tau_k$ and strictly increasing stress levels
$x_1 < \dots < x_k$. -/
@[ext]
structure StepStressPlan (k L : ℕ) where
  /-- Ordered stress levels $x_1 < \dots < x_k$. -/
  stress : Fin k → ℝ
  /-- Stress levels are strictly increasing. -/
  stress_strictMono : StrictMono stress
  /-- Stress-change grid $0 = \tau_0 < \tau_1 < \dots < \tau_k$. -/
  stressChange : Fin (k + 1) → ℝ
  /-- The initial stress-change boundary is $\tau_0 = 0$. -/
  stressChange_zero : stressChange 0 = 0
  /-- Stress-change times are strictly increasing. -/
  stressChange_strictMono : StrictMono stressChange
  /-- Inspection grid $0 = t_0 < t_1 < \dots < t_L = \tau_k$. -/
  inspect : Fin (L + 1) → ℝ
  /-- The initial inspection boundary is $t_0 = 0$. -/
  inspect_zero : inspect 0 = 0
  /-- Inspection times are strictly increasing. -/
  inspect_strictMono : StrictMono inspect
  /-- The final inspection time coincides with experiment termination $\tau_k$. -/
  inspect_last : inspect (Fin.last L) = stressChange (Fin.last k)
  /-- Every positive stress-change time $\tau_i$ ($1 \le i \le k$) belongs to the inspection
  grid. -/
  stressChange_mem_inspect : ∀ i : Fin k, ∃ j : Fin L, inspect j.succ = stressChange i.succ

namespace StepStressPlan

variable {k L : ℕ} (plan : StepStressPlan k L)

/-- Every positive stress-change time $\tau_i$ ($1 \le i \le k$) is strictly positive. -/
lemma stressChange_succ_pos (i : Fin k) : 0 < plan.stressChange i.succ := by
  rw [← plan.stressChange_zero]
  exact plan.stressChange_strictMono (Fin.succ_pos i)

/-- Every stress-change grid point $\tau_i$ ($0 \le i \le k$) is nonnegative. -/
lemma stressChange_nonneg (i : Fin (k + 1)) : 0 ≤ plan.stressChange i := by
  rw [← plan.stressChange_zero]
  exact plan.stressChange_strictMono.monotone (Fin.zero_le i)

/-- Every positive inspection time $t_j$ ($1 \le j \le L$) is strictly positive. -/
lemma inspect_succ_pos (j : Fin L) : 0 < plan.inspect j.succ := by
  rw [← plan.inspect_zero]
  exact plan.inspect_strictMono (Fin.succ_pos j)

/-- Every inspection grid point $t_j$ ($0 \le j \le L$) is nonnegative. -/
lemma inspect_nonneg (j : Fin (L + 1)) : 0 ≤ plan.inspect j := by
  rw [← plan.inspect_zero]
  exact plan.inspect_strictMono.monotone (Fin.zero_le j)

/-- Every stress stage has strictly positive duration $\tau_{i+1} - \tau_i > 0$. -/
lemma stageDuration_pos (i : Fin k) :
    0 < plan.stressChange i.succ - plan.stressChange i.castSucc :=
  sub_pos.mpr (plan.stressChange_strictMono Fin.castSucc_lt_succ)

/-- Every inspection interval has strictly positive length $t_{j+1} - t_j > 0$. -/
lemma inspectDuration_pos (j : Fin L) :
    0 < plan.inspect j.succ - plan.inspect j.castSucc :=
  sub_pos.mpr (plan.inspect_strictMono Fin.castSucc_lt_succ)

/-- A plan with $k > 0$ stress stages has at least one inspection time ($L > 0$). -/
lemma pos_inspect_of_pos (plan : StepStressPlan k L) (hk : 0 < k) : 0 < L := by
  obtain ⟨j, _⟩ := plan.stressChange_mem_inspect ⟨0, hk⟩
  exact Fin.pos j

/-- The active stress stage index in `Fin k` at time $t$: the largest stage $i$ satisfying
$\tau_i \le t$ when $t \ge 0$, and stage $0$ when $t < 0$. -/
noncomputable def stageIndex (hk : 0 < k) (t : ℝ) : Fin k :=
  let _ := Classical.decPred (fun i : Fin k ↦ plan.stressChange i.castSucc ≤ t)
  let s := Finset.univ.filter (fun i : Fin k ↦ plan.stressChange i.castSucc ≤ t)
  if hs : s.Nonempty then s.max' hs else ⟨0, hk⟩

/-- On any non-terminal stage interval $[\tau_i, \tau_{i+1})$, the active stage index is $i$. -/
lemma stageIndex_eq_of_Ico (hk : 0 < k) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t) (hhi : t < plan.stressChange i.succ) :
    plan.stageIndex hk t = i := by
  unfold stageIndex
  dsimp only
  have hi : i ∈ @Finset.filter (Fin k) (fun r ↦ plan.stressChange r.castSucc ≤ t)
      (Classical.decPred _) Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
  have hs : (@Finset.filter (Fin k) (fun r ↦ plan.stressChange r.castSucc ≤ t)
      (Classical.decPred _) Finset.univ).Nonempty := ⟨i, hi⟩
  split_ifs
  apply le_antisymm
  · refine Finset.max'_le _ hs i fun r hr ↦ ?_
    have hr' : plan.stressChange r.castSucc ≤ t := (Finset.mem_filter.mp hr).2
    by_contra hlt
    push Not at hlt
    have hle : i.succ ≤ r.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have : plan.stressChange i.succ ≤ plan.stressChange r.castSucc :=
      plan.stressChange_strictMono.monotone hle
    linarith
  · exact Finset.le_max' _ i hi

/-- On the terminal stage $[\tau_{k-1}, \infty)$, the active stage index is the final stage. -/
lemma stageIndex_eq_last_of_ge (hk : 0 < k) {i : Fin k} (hi_last : i.val + 1 = k) {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t) :
    plan.stageIndex hk t = i := by
  unfold stageIndex
  dsimp only
  have hi : i ∈ @Finset.filter (Fin k) (fun r ↦ plan.stressChange r.castSucc ≤ t)
      (Classical.decPred _) Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩
  have hs : (@Finset.filter (Fin k) (fun r ↦ plan.stressChange r.castSucc ≤ t)
      (Classical.decPred _) Finset.univ).Nonempty := ⟨i, hi⟩
  split_ifs
  apply le_antisymm
  · refine Finset.max'_le _ hs i fun r _ ↦ ?_
    exact Fin.le_def.mpr (by omega)
  · exact Finset.le_max' _ i hi

/-- The stress stage index active over the $j$-th inspection interval $(t_j, t_{j+1}]$. -/
noncomputable def inspectStage (hk : 0 < k) (j : Fin L) : Fin k :=
  plan.stageIndex hk (plan.inspect j.castSucc)

/-- Every inspection interval $(t_j, t_{j+1}]$ lies entirely inside its active stress stage
$[\tau_i, \tau_{i+1}]$. -/
lemma inspect_mem_stage (hk : 0 < k) (j : Fin L) :
    plan.stressChange (plan.inspectStage hk j).castSucc ≤ plan.inspect j.castSucc ∧
      plan.inspect j.succ ≤ plan.stressChange (plan.inspectStage hk j).succ := by
  set t₀ := plan.inspect j.castSucc
  let s := @Finset.filter (Fin k) (fun r ↦ plan.stressChange r.castSucc ≤ t₀)
    (Classical.decPred _) Finset.univ
  have h0 : (⟨0, hk⟩ : Fin k) ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show (⟨0, hk⟩ : Fin k).castSucc = 0 by rfl, plan.stressChange_zero]
    exact plan.inspect_nonneg j.castSucc
  have hs : s.Nonempty := ⟨⟨0, hk⟩, h0⟩
  have his : plan.inspectStage hk j = s.max' hs := by
    unfold inspectStage stageIndex
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hs h
  set i := plan.inspectStage hk j
  have hi_mem : i ∈ s := his ▸ Finset.max'_mem s hs
  refine ⟨(Finset.mem_filter.mp hi_mem).2, ?_⟩
  by_cases hlast : i.val + 1 = k
  · have hsucc : i.succ = Fin.last k := Fin.ext hlast
    rw [hsucc, ← plan.inspect_last]
    exact plan.inspect_strictMono.monotone (Fin.le_last j.succ)
  · have hlt_k : i.val + 1 < k := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hlast
    set i' : Fin k := ⟨i.val + 1, hlt_k⟩
    have hi'_not : i' ∉ s := by
      intro hmem
      have hle : i' ≤ i := his ▸ Finset.le_max' s i' hmem
      have : i.val + 1 ≤ i.val := hle
      omega
    have ht₀_lt : t₀ < plan.stressChange i.succ := by
      have hcast : i'.castSucc = i.succ := Fin.ext rfl
      rw [← hcast]
      by_contra hle
      push Not at hle
      exact hi'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    obtain ⟨m, hm⟩ := plan.stressChange_mem_inspect i
    rw [← hm] at ht₀_lt ⊢
    have hj_lt : j.castSucc < m.succ := plan.inspect_strictMono.lt_iff_lt.mp ht₀_lt
    have hsucc_le : j.succ ≤ m.succ := Fin.le_def.mpr (Nat.succ_le_of_lt hj_lt)
    exact plan.inspect_strictMono.monotone hsucc_le

end StepStressPlan

/-- The simple step-stress plan ($k = 2$, $L = 2$) with stress levels $x = (1, 2)$, stress-change
times $\tau = (0, 1, 2)$, and inspection times $t = (0, 1, 2)$. -/
def simpleStepStressPlan : StepStressPlan 2 2 where
  stress := ![1, 2]
  stress_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  stressChange := ![0, 1, 2]
  stressChange_zero := rfl
  stressChange_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect := ![0, 1, 2]
  inspect_zero := rfl
  inspect_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect_last := rfl
  stressChange_mem_inspect := fun i ↦ ⟨i, by fin_cases i <;> rfl⟩

/-- The two-step, eleven-inspection SSALT plan ($k = 2$, $L = 11$) with stress levels
$x = (35, 45)$, stress-change times $\tau = (0, 25, 70)$, and inspection times
$t = (0, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70)$. -/
def twoStepElevenPlan : StepStressPlan 2 11 where
  stress := ![35, 45]
  stress_strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num
  stressChange := ![0, 25, 70]
  stressChange_zero := rfl
  stressChange_strictMono :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect := ![0, 10, 15, 20, 25, 30, 35, 40, 45, 50, 60, 70]
  inspect_zero := rfl
  inspect_strictMono :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  inspect_last := rfl
  stressChange_mem_inspect := by
    intro i
    fin_cases i
    · exact ⟨⟨3, by omega⟩, rfl⟩
    · exact ⟨⟨10, by omega⟩, rfl⟩

/-! ### 2. Log-Linear Rate, Cumulative Exposure Model, and Multinomial Probabilities -/

/-- Log-linear exponential failure rate
$\lambda(\boldsymbol{\theta}, x) = \theta_0 \exp(\theta_1 x)$ at stress level $x$ for parameter
vector $\boldsymbol{\theta} = (\theta_0, \theta_1)$. -/
noncomputable def rate (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ :=
  θ 0 * Real.exp (θ 1 * x)

lemma rate_def (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    rate θ x = θ 0 * Real.exp (θ 1 * x) := by rfl

lemma rate_pos {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (x : ℝ) :
    0 < rate θ x :=
  mul_pos hθ (Real.exp_pos _)

/-- Exponential failure rate $\lambda_i(\boldsymbol{\theta}) = \theta_0 \exp(\theta_1 x_i)$ at the
$i$-th stress stage of `plan`. -/
noncomputable def stageRate {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin k) : ℝ :=
  rate θ (plan.stress i)

lemma stageRate_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin k) :
    stageRate plan θ i = θ 0 * Real.exp (θ 1 * plan.stress i) := by rfl

lemma stageRate_pos {k L : ℕ} (plan : StepStressPlan k L) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (i : Fin k) :
    0 < stageRate plan θ i :=
  rate_pos hθ (plan.stress i)

/-- Time spent under stress stage $i$ up to mission time $t$ in `plan`. -/
noncomputable def stageExposure {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) (t : ℝ) : ℝ :=
  if i.val + 1 = k then
    max 0 (t - plan.stressChange i.castSucc)
  else
    max 0 (min t (plan.stressChange i.succ) - plan.stressChange i.castSucc)

lemma stageExposure_def {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) (t : ℝ) :
    stageExposure plan i t =
      if i.val + 1 = k then max 0 (t - plan.stressChange i.castSucc)
      else max 0 (min t (plan.stressChange i.succ) - plan.stressChange i.castSucc) := by rfl

lemma stageExposure_nonneg {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) (t : ℝ) :
    0 ≤ stageExposure plan i t := by
  rw [stageExposure_def plan]
  split_ifs <;> exact le_max_left _ _

lemma stageExposure_eq_zero_of_le {k L : ℕ} (plan : StepStressPlan k L) {i : Fin k} {t : ℝ}
    (ht : t ≤ plan.stressChange i.castSucc) :
    stageExposure plan i t = 0 := by
  rw [stageExposure_def plan]
  split_ifs
  · exact max_eq_left (sub_nonpos.mpr ht)
  · exact max_eq_left (sub_nonpos.mpr (le_trans (min_le_left _ _) ht))

@[simp]
lemma stageExposure_zero {k L : ℕ} (plan : StepStressPlan k L) (i : Fin k) :
    stageExposure plan i 0 = 0 :=
  stageExposure_eq_zero_of_le plan (plan.stressChange_nonneg i.castSucc)

lemma stageExposure_eq_duration_of_ge {k L : ℕ} (plan : StepStressPlan k L) {i : Fin k}
    (hi : i.val + 1 ≠ k) {t : ℝ} (ht : plan.stressChange i.succ ≤ t) :
    stageExposure plan i t = plan.stressChange i.succ - plan.stressChange i.castSucc := by
  unfold stageExposure
  split_ifs with h
  · exact absurd h hi
  · rw [min_eq_right ht, max_eq_right (plan.stageDuration_pos i).le]

lemma stageExposure_eq_sub_of_mem {k L : ℕ} (plan : StepStressPlan k L) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) :
    stageExposure plan i t = t - plan.stressChange i.castSucc := by
  unfold stageExposure
  split_ifs with h
  · exact max_eq_right (sub_nonneg.mpr hlo)
  · have hle : t ≤ plan.stressChange i.succ := hhi.resolve_left h
    rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hlo)]

/-- Cumulative hazard function $H_T(t; \boldsymbol{\theta})$ of the cumulative exposure step-stress
exponential model. -/
noncomputable def cumHazard {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∑ i : Fin k, stageExposure plan i t * stageRate plan θ i

lemma cumHazard_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cumHazard plan θ t = ∑ i : Fin k, stageExposure plan i t * stageRate plan θ i := by rfl

lemma cumHazard_nonneg {k L : ℕ} (plan : StepStressPlan k L) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (t : ℝ) :
    0 ≤ cumHazard plan θ t :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (stageExposure_nonneg plan i t) (stageRate_pos plan hθ i).le

@[simp]
lemma cumHazard_zero {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    cumHazard plan θ 0 = 0 := by
  simp [cumHazard_def plan]

/-- Equivalent cumulative exposure time shift $a_{i-1}(\boldsymbol{\theta})$ at stress stage $i$. -/
noncomputable def shift {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin k) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
    (plan.stressChange l.succ - plan.stressChange l.castSucc) * stageRate plan θ l) /
    stageRate plan θ i

lemma shift_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    shift plan θ i =
      (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        (plan.stressChange l.succ - plan.stressChange l.castSucc) * stageRate plan θ l) /
        stageRate plan θ i := by rfl

/-- Partial derivative $a_{i-1}^\ast(\boldsymbol{\theta}) = \partial a_{i-1} / \partial \theta_1$
of the cumulative exposure shift with respect to $\theta_1$. -/
noncomputable def shiftDeriv {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin k) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
    stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
      (-plan.stress i + plan.stress l)) /
    stageRate plan θ i

lemma shiftDeriv_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin k) :
    shiftDeriv plan θ i =
      (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        stageRate plan θ l * (plan.stressChange l.succ - plan.stressChange l.castSucc) *
          (-plan.stress i + plan.stress l)) /
        stageRate plan θ i := by rfl

/-- On stage $i$ (meaning $\tau_i \le t \le \tau_{i+1}$, or $\tau_{k-1} \le t$ when $i$ is the
final stage), the cumulative hazard equals
$\lambda_i(\boldsymbol{\theta})(t + a_{i-1} - \tau_i)$. -/
lemma cumHazard_eq_stageRate_mul_shifted {k L : ℕ} (plan : StepStressPlan k L)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) :
    cumHazard plan θ t =
      stageRate plan θ i * (t + shift plan θ i - plan.stressChange i.castSucc) := by
  have hlam : stageRate plan θ i ≠ 0 := (stageRate_pos plan hθ i).ne'
  rw [cumHazard_def, shift_def]
  have hsplit :
      ∑ l : Fin k, stageExposure plan l t * stageRate plan θ l =
        (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
          stageExposure plan l t * stageRate plan θ l) +
        stageExposure plan i t * stageRate plan θ i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin k ↦ l < i)]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro l hl hli
      have hge : i ≤ l := not_lt.mp (Finset.mem_filter.mp hl).2
      have hgt : i < l := lt_of_le_of_ne hge (Ne.symm hli)
      have ht_le : t ≤ plan.stressChange l.castSucc := by
        have hlt_k : i.val + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hgt) l.isLt
        have hne : i.val + 1 ≠ k := ne_of_lt hlt_k
        have hsucc_le : i.succ ≤ l.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        exact le_trans (hhi.resolve_left hne) (plan.stressChange_strictMono.monotone hsucc_le)
      rw [stageExposure_eq_zero_of_le plan ht_le, zero_mul]
    · intro hi_not
      exfalso
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl i⟩)
  rw [hsplit]
  have hlt_sum :
      ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        stageExposure plan l t * stageRate plan θ l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ l < i),
        (plan.stressChange l.succ - plan.stressChange l.castSucc) * stageRate plan θ l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hli : l < i := (Finset.mem_filter.mp hl).2
    have hlne : l.val + 1 ≠ k := ne_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hli) i.isLt)
    have hle : plan.stressChange l.succ ≤ t :=
      le_trans (plan.stressChange_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hli)) hlo
    rw [stageExposure_eq_duration_of_ge plan hlne hle]
  rw [hlt_sum, stageExposure_eq_sub_of_mem plan hlo hhi]
  field_simp [hlam]
  ring

/-- Cumulative distribution function
$G_T(t; \boldsymbol{\theta}) = 1 - \exp(-H_T(t; \boldsymbol{\theta}))$ of device lifetime under
the cumulative exposure step-stress exponential model. -/
noncomputable def cumExpCdf {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 - Real.exp (-cumHazard plan θ t)

lemma cumExpCdf_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cumExpCdf plan θ t = 1 - Real.exp (-cumHazard plan θ t) := by rfl

@[simp]
lemma cumExpCdf_zero {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    cumExpCdf plan θ 0 = 0 := by
  simp [cumExpCdf_def plan]

/-- Density function $g_T(t; \boldsymbol{\theta})$ of device lifetime under the cumulative exposure
step-stress exponential model. -/
noncomputable def cumExpPdf {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else stageRate plan θ (plan.stageIndex hk t) * Real.exp (-cumHazard plan θ t)

lemma cumExpPdf_def {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cumExpPdf plan hk θ t =
      if t ≤ 0 then 0
      else stageRate plan θ (plan.stageIndex hk t) * Real.exp (-cumHazard plan θ t) := by rfl

/-- Multinomial cell probability vector
$\boldsymbol{\pi}(\boldsymbol{\theta}) \in \mathbb{R}^{L+1}$: failure probabilities
$\pi_j(\boldsymbol{\theta}) = G_T(t_j) - G_T(t_{j-1})$ for $j = 1, \dots, L$ and final survival
probability $\pi_{L+1}(\boldsymbol{\theta}) = 1 - G_T(t_L)$. -/
noncomputable def cellProb {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    Fin (L + 1) → ℝ :=
  Fin.lastCases
    (1 - cumExpCdf plan θ (plan.inspect (Fin.last L)))
    (fun j ↦ cumExpCdf plan θ (plan.inspect j.succ) -
      cumExpCdf plan θ (plan.inspect j.castSucc))

@[simp]
lemma cellProb_castSucc {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin L) :
    cellProb plan θ j.castSucc =
      cumExpCdf plan θ (plan.inspect j.succ) - cumExpCdf plan θ (plan.inspect j.castSucc) := by
  rw [cellProb.eq_1 plan θ j.castSucc]
  exact Fin.lastCases_castSucc j

@[simp]
lemma cellProb_last {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    cellProb plan θ (Fin.last L) = 1 - cumExpCdf plan θ (plan.inspect (Fin.last L)) := by
  rw [cellProb.eq_1 plan θ (Fin.last L)]
  exact Fin.lastCases_last

/-- The cell probabilities sum to $1$. -/
lemma sum_cellProb {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin (L + 1), cellProb plan θ j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cellProb_castSucc, cellProb_last]
  have htel := sum_fin_sub (fun i : Fin (L + 1) ↦ cumExpCdf plan θ (plan.inspect i))
  rw [htel, plan.inspect_zero, cumExpCdf_zero]
  ring

/-- The cumulative hazard strictly increases across every inspection interval when $k > 0$ and
$\theta_0 > 0$. -/
lemma cumHazard_inspect_strictMono {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    StrictMono (fun j : Fin (L + 1) ↦ cumHazard plan θ (plan.inspect j)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  set i := plan.inspectStage hk j
  obtain ⟨hlo, hhi⟩ := plan.inspect_mem_stage hk j
  have hj_lt : plan.inspect j.castSucc < plan.inspect j.succ :=
    plan.inspect_strictMono Fin.castSucc_lt_succ
  have hlo' : plan.stressChange i.castSucc ≤ plan.inspect j.succ :=
    le_trans hlo hj_lt.le
  have h1 := cumHazard_eq_stageRate_mul_shifted plan hθ hlo (Or.inr (le_trans hj_lt.le hhi))
  have h2 := cumHazard_eq_stageRate_mul_shifted plan hθ hlo' (Or.inr hhi)
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (by linarith) (stageRate_pos plan hθ i)

/-- Every multinomial cell probability $\pi_j(\boldsymbol{\theta})$ is strictly positive when
$k > 0$ and $\theta_0 > 0$. -/
lemma cellProb_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (j : Fin (L + 1)) :
    0 < cellProb plan θ j := by
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · simp only [cellProb_last, cumExpCdf_def, sub_sub_cancel]
    exact Real.exp_pos _
  · simp only [cellProb_castSucc, cumExpCdf_def]
    have hlt : cumHazard plan θ (plan.inspect m.castSucc) <
        cumHazard plan θ (plan.inspect m.succ) :=
      cumHazard_inspect_strictMono plan hk hθ Fin.castSucc_lt_succ
    linarith [Real.exp_strictMono (neg_lt_neg hlt)]

/-- Canonical `Convexity.StdSimplex ℝ≥0 (Fin (L + 1))` probability vector associated with
$\boldsymbol{\pi}(\boldsymbol{\theta})$ for `TauCeti.Probability.multinomialMeasure`. -/
noncomputable def cellSimplex {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) : Convexity.StdSimplex ℝ≥0 (Fin (L + 1)) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun j ↦ (⟨cellProb plan θ j, (cellProb_pos plan hk hθ j).le⟩ : ℝ≥0))
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.eq
    push_cast
    exact sum_cellProb plan θ

@[simp]
lemma cellSimplex_weights_apply {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (j : Fin (L + 1)) :
    ((cellSimplex plan hk hθ).weights j : ℝ) = cellProb plan θ j := by
  rw [cellSimplex.eq_1 plan hk hθ]; rfl

/-- Empirical cell probability vector $\widehat{\boldsymbol{p}} = (n_1/N, \dots, n_{L+1}/N)$
from observed cell counts `n : Fin (L + 1) → ℕ` and sample size `N : ℕ`. -/
noncomputable def empProb {L : ℕ} (N : ℕ) (n : Fin (L + 1) → ℕ) (j : Fin (L + 1)) : ℝ :=
  (n j : ℝ) / (N : ℝ)

lemma empProb_def {L : ℕ} (N : ℕ) (n : Fin (L + 1) → ℕ) (j : Fin (L + 1)) :
    empProb N n j = (n j : ℝ) / (N : ℝ) := by rfl

lemma empProb_nonneg {L : ℕ} (N : ℕ) (n : Fin (L + 1) → ℕ) (j : Fin (L + 1)) :
    0 ≤ empProb N n j := by
  rw [empProb_def]
  positivity

lemma sum_empProb {L : ℕ} {N : ℕ} (hN : 0 < N) {n : Fin (L + 1) → ℕ}
    (hn : ∑ j : Fin (L + 1), n j = N) :
    ∑ j : Fin (L + 1), empProb N n j = 1 := by
  simp only [empProb_def, ← Finset.sum_div]
  have hcast : (∑ j : Fin (L + 1), (n j : ℝ)) = (N : ℝ) := by exact_mod_cast hn
  rw [hcast, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Multinomial likelihood function $\mathcal{L}(\boldsymbol{\theta}; n_1, \dots, n_{L+1})$
expressed directly via `TauCeti.Probability.multinomialWeightReal`. -/
noncomputable def multinomialLikelihood {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (n : Fin (L + 1) → ℕ) : ℝ :=
  TauCeti.Probability.multinomialWeightReal (cellSimplex plan hk hθ).weights n

lemma multinomialLikelihood_eq {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (n : Fin (L + 1) → ℕ) :
    multinomialLikelihood plan hk hθ n =
      (Nat.multinomial Finset.univ n : ℝ) * ∏ j : Fin (L + 1), cellProb plan θ j ^ n j := by
  simpa [multinomialLikelihood] using
    TauCeti.Probability.multinomialWeightReal_def (cellSimplex plan hk hθ).weights n

/-! ### 3. Density Power Divergence, Score Matrix, and Information Matrices -/

/-- Discrete density power divergence $d_\beta(p, q)$ for $\beta > 0$, unified at $\beta = 0$ with
the Kullback–Leibler divergence `InformationTheory.discreteKLDiv`. -/
noncomputable def dpdLoss {ι : Type*} [Fintype ι] (β : ℝ) (p q : ι → ℝ) : ℝ :=
  if β = 0 then
    InformationTheory.discreteKLDiv p q
  else
    ∑ j : ι, (q j ^ (1 + β) - (1 + 1 / β) * p j * q j ^ β + (1 / β) * p j ^ (1 + β))

lemma dpdLoss_zero {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    dpdLoss 0 p q = InformationTheory.discreteKLDiv p q := by
  simp [dpdLoss]

lemma dpdLoss_of_ne_zero {ι : Type*} [Fintype ι] {β : ℝ} (hβ : β ≠ 0) (p q : ι → ℝ) :
    dpdLoss β p q =
      ∑ j : ι, (q j ^ (1 + β) - (1 + 1 / β) * p j * q j ^ β + (1 / β) * p j ^ (1 + β)) := by
  simp [dpdLoss, hβ]

/-- Gradient vector $\boldsymbol{z}_j(\boldsymbol{\theta}) = \nabla_{\boldsymbol{\theta}} G_T(t_j)$
at inspection grid point $t_j$ ($0 \le j \le L$). -/
noncomputable def zVec {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.exp (-cumHazard plan θ (plan.inspect j)) *
        ∑ i : Fin k, stageExposure plan i (plan.inspect j) * Real.exp (θ 1 * plan.stress i),
      Real.exp (-cumHazard plan θ (plan.inspect j)) *
        ∑ i : Fin k, stageExposure plan i (plan.inspect j) *
          stageRate plan θ i * plan.stress i]

@[simp]
lemma zVec_apply_zero {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) :
    zVec plan θ j 0 =
      Real.exp (-cumHazard plan θ (plan.inspect j)) *
        ∑ i : Fin k, stageExposure plan i (plan.inspect j) * Real.exp (θ 1 * plan.stress i) := by
  rw [zVec.eq_1 plan θ j]; simp

@[simp]
lemma zVec_apply_one {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) :
    zVec plan θ j 1 =
      Real.exp (-cumHazard plan θ (plan.inspect j)) *
        ∑ i : Fin k, stageExposure plan i (plan.inspect j) *
          stageRate plan θ i * plan.stress i := by
  rw [zVec.eq_1 plan θ j]; simp

@[simp]
lemma zVec_zero {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    zVec plan θ 0 = 0 := by
  ext r
  fin_cases r <;> simp [plan.inspect_zero]

/-- Row vector $\boldsymbol{w}_j(\boldsymbol{\theta}) = \boldsymbol{z}_j - \boldsymbol{z}_{j-1}$
of the $(L + 1) \times 2$ Jacobian matrix $\boldsymbol{W}(\boldsymbol{\theta})$ (with
$\boldsymbol{z}_0 = \boldsymbol{z}_{L+1} = \boldsymbol{0}$). -/
noncomputable def cellGrad {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    Fin (L + 1) → EuclideanSpace ℝ (Fin 2) :=
  Fin.lastCases
    (-zVec plan θ (Fin.last L))
    (fun j ↦ zVec plan θ j.succ - zVec plan θ j.castSucc)

@[simp]
lemma cellGrad_castSucc {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin L) :
    cellGrad plan θ j.castSucc = zVec plan θ j.succ - zVec plan θ j.castSucc := by
  rw [cellGrad.eq_1 plan θ j.castSucc]
  exact Fin.lastCases_castSucc j

@[simp]
lemma cellGrad_last {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    cellGrad plan θ (Fin.last L) = -zVec plan θ (Fin.last L) := by
  rw [cellGrad.eq_1 plan θ (Fin.last L)]
  exact Fin.lastCases_last

/-- The rows of $\boldsymbol{W}(\boldsymbol{\theta})$ sum to zero. -/
lemma sum_cellGrad {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    ∑ j : Fin (L + 1), cellGrad plan θ j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cellGrad_castSucc, cellGrad_last]
  have htel := sum_fin_sub (fun i : Fin (L + 1) ↦ zVec plan θ i)
  rw [htel, zVec_zero, sub_zero, add_neg_cancel]

/-- The $(L + 1) \times 2$ Jacobian matrix $\boldsymbol{W}(\boldsymbol{\theta})$ whose $j$-th row
is $\boldsymbol{w}_j(\boldsymbol{\theta}) =
\nabla_{\boldsymbol{\theta}} \pi_j(\boldsymbol{\theta})$. -/
noncomputable def jacobianW {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin (L + 1)) (Fin 2) ℝ :=
  Matrix.of fun j r ↦ cellGrad plan θ j r

@[simp]
lemma jacobianW_apply {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2))
    (j : Fin (L + 1)) (r : Fin 2) :
    jacobianW plan θ j r = cellGrad plan θ j r := by rfl

/-- Diagonal matrix $\boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{\gamma}$ with diagonal
entries $\pi_j(\boldsymbol{\theta})^{\gamma}$. -/
noncomputable def diagProbPow {k L : ℕ} (plan : StepStressPlan k L) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.diagonal fun j ↦ cellProb plan θ j ^ γ

lemma diagProbPow_def {k L : ℕ} (plan : StepStressPlan k L) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    diagProbPow plan γ θ = Matrix.diagonal (fun j ↦ cellProb plan θ j ^ γ) := by rfl

/-- Left-hand side
$\boldsymbol{W}^T \boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{\beta - 1}
(\widehat{\boldsymbol{p}} - \boldsymbol{\pi}(\boldsymbol{\theta}))$
of the MDPDE estimating equations. -/
noncomputable def dpdEstimatingVec {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (p : Fin (L + 1) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 <|
    ((jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ).mulVec (fun j ↦ p j - cellProb plan θ j)

lemma dpdEstimatingVec_apply {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (p : Fin (L + 1) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    dpdEstimatingVec plan β p θ r =
      ∑ j : Fin (L + 1),
        cellGrad plan θ j r * cellProb plan θ j ^ (β - 1) * (p j - cellProb plan θ j) := by
  change (WithLp.toLp 2 (((jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ).mulVec _)) r = _
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply,
    diagProbPow_def, Matrix.diagonal_apply, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq']
  simp

/-- Information matrix $\boldsymbol{J}_\beta(\boldsymbol{\theta}) = \boldsymbol{W}^T
\boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{\beta - 1} \boldsymbol{W}$. -/
noncomputable def infoJ {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ * jacobianW plan θ

lemma infoJ_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    infoJ plan β θ =
      (jacobianW plan θ)ᵀ * diagProbPow plan (β - 1) θ * jacobianW plan θ := by rfl

/-- Variance matrix $\boldsymbol{K}_\beta(\boldsymbol{\theta}) = \boldsymbol{W}^T
(\boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{2\beta - 1} -
\boldsymbol{\pi}(\boldsymbol{\theta})^\beta \boldsymbol{\pi}(\boldsymbol{\theta})^{\beta T})
\boldsymbol{W}$. -/
noncomputable def infoK {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacobianW plan θ)ᵀ *
    (diagProbPow plan (2 * β - 1) θ -
      Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β)) *
    jacobianW plan θ

lemma infoK_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    infoK plan β θ =
      (jacobianW plan θ)ᵀ *
        (diagProbPow plan (2 * β - 1) θ -
          Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β)) *
        jacobianW plan θ := by rfl

/-- Fisher information matrix $\boldsymbol{I}_F(\boldsymbol{\theta}) = \boldsymbol{W}^T
\boldsymbol{D}_{\boldsymbol{\pi}(\boldsymbol{\theta})}^{-1} \boldsymbol{W}$ of the SSALT model. -/
noncomputable def fisherInfo {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  infoJ plan 0 θ

lemma fisherInfo_def {k L : ℕ} (plan : StepStressPlan k L) (θ : EuclideanSpace ℝ (Fin 2)) :
    fisherInfo plan θ = (jacobianW plan θ)ᵀ * diagProbPow plan (-1) θ * jacobianW plan θ := by
  simp [fisherInfo, infoJ_def plan]

/-- Asymptotic sandwich covariance matrix
$\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}) =
\boldsymbol{J}_\beta(\boldsymbol{\theta})^{-1} \boldsymbol{K}_\beta(\boldsymbol{\theta})
\boldsymbol{J}_\beta(\boldsymbol{\theta})^{-1}$ of the MDPDE. -/
noncomputable def asympCov {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (infoJ plan β θ)⁻¹ * infoK plan β θ * (infoJ plan β θ)⁻¹

lemma asympCov_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    asympCov plan β θ = (infoJ plan β θ)⁻¹ * infoK plan β θ * (infoJ plan β θ)⁻¹ := by rfl

/-! ### 4. Normal-Operating-Condition Lifetime Characteristics -/

/-- Reliability (survival probability) $R_0(t) = \exp(-\theta_0 \exp(\theta_1 x_0) t)$ at mission
time $t$ under normal operating stress $x_0$. -/
noncomputable def reliability (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(rate θ x₀ * t))

lemma reliability_def (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reliability x₀ t θ = Real.exp (-(rate θ x₀ * t)) := by rfl

lemma reliability_pos (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 < reliability x₀ t θ :=
  Real.exp_pos _

/-- $(1 - \alpha)$-survival quantile $Q_{1-\alpha} = -\log(1 - \alpha) / \lambda_0$ under normal
operating stress $x_0$. -/
noncomputable def lifetimeQuantile (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.log (1 - α) / rate θ x₀

lemma lifetimeQuantile_def (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    lifetimeQuantile x₀ α θ = -Real.log (1 - α) / rate θ x₀ := by rfl

/-- Mean lifetime $\mathrm{E}_T = 1 / \lambda_0 = \theta_0^{-1} \exp(-\theta_1 x_0)$ under normal
operating stress $x_0$. -/
noncomputable def meanLifetime (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (rate θ x₀)⁻¹

lemma meanLifetime_def (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    meanLifetime x₀ θ = (rate θ x₀)⁻¹ := by rfl

lemma meanLifetime_eq_inv_mul_exp (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    meanLifetime x₀ θ = (θ 0)⁻¹ * Real.exp (-(θ 1 * x₀)) := by
  rw [meanLifetime_def, rate_def, mul_inv, Real.exp_neg]

/-- Gradient $\nabla h(\boldsymbol{\theta})$ of the reliability functional
$\boldsymbol{\theta} \mapsto R_0(t; \boldsymbol{\theta})$. -/
noncomputable def reliabilityGrad (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-reliability x₀ t θ * (rate θ x₀ * t / θ 0),
      -reliability x₀ t θ * (rate θ x₀ * t * x₀)]

@[simp]
lemma reliabilityGrad_apply_zero (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reliabilityGrad x₀ t θ 0 = -reliability x₀ t θ * (rate θ x₀ * t / θ 0) := by
  simp [reliabilityGrad]

@[simp]
lemma reliabilityGrad_apply_one (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reliabilityGrad x₀ t θ 1 = -reliability x₀ t θ * (rate θ x₀ * t * x₀) := by
  simp [reliabilityGrad]

/-- Gradient $\nabla h_1(\boldsymbol{\theta})$ of the $(1 - \alpha)$-quantile functional
$\boldsymbol{\theta} \mapsto Q_{1-\alpha}(\boldsymbol{\theta})$. -/
noncomputable def quantileGrad (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.log (1 - α) / θ 0 ^ 2 * Real.exp (-(θ 1 * x₀)),
      Real.log (1 - α) * x₀ / θ 0 * Real.exp (-(θ 1 * x₀))]

@[simp]
lemma quantileGrad_apply_zero (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    quantileGrad x₀ α θ 0 = Real.log (1 - α) / θ 0 ^ 2 * Real.exp (-(θ 1 * x₀)) := by
  simp [quantileGrad]

@[simp]
lemma quantileGrad_apply_one (x₀ α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    quantileGrad x₀ α θ 1 = Real.log (1 - α) * x₀ / θ 0 * Real.exp (-(θ 1 * x₀)) := by
  simp [quantileGrad]

/-- Gradient $\nabla h_2(\boldsymbol{\theta})$ of the mean lifetime functional
$\boldsymbol{\theta} \mapsto \mathrm{E}_T(\boldsymbol{\theta})$. -/
noncomputable def meanLifetimeGrad (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-1 / θ 0 ^ 2 * Real.exp (-(θ 1 * x₀)),
      -x₀ / θ 0 * Real.exp (-(θ 1 * x₀))]

@[simp]
lemma meanLifetimeGrad_apply_zero (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    meanLifetimeGrad x₀ θ 0 = -1 / θ 0 ^ 2 * Real.exp (-(θ 1 * x₀)) := by
  simp [meanLifetimeGrad]

@[simp]
lemma meanLifetimeGrad_apply_one (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    meanLifetimeGrad x₀ θ 1 = -x₀ / θ 0 * Real.exp (-(θ 1 * x₀)) := by
  simp [meanLifetimeGrad]

/-! ### 5. Z-Type Test Statistics for Linear Hypotheses -/

/-- Asymptotic quadratic variance $\boldsymbol{v}^T \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta})
\boldsymbol{v}$ of a linear functional $\langle \boldsymbol{v}, \widehat{\boldsymbol{\theta}}^\beta
\rangle$. -/
noncomputable def quadVar {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  v.ofLp ⬝ᵥ (asympCov plan β θ).mulVec v.ofLp

lemma quadVar_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (θ v : EuclideanSpace ℝ (Fin 2)) :
    quadVar plan β θ v = v.ofLp ⬝ᵥ (asympCov plan β θ).mulVec v.ofLp := by rfl

/-- Scalar Z-type test statistic $Z_N(\widehat{\boldsymbol{\theta}}^\beta)$ for testing
$\mathrm{H}_0 : \boldsymbol{m}^T \boldsymbol{\theta} = d$, given by
$\sqrt{N}(\boldsymbol{m}^T \boldsymbol{\Sigma}_\beta(\widehat{\boldsymbol{\theta}}^\beta)
\boldsymbol{m})^{-1/2}(\boldsymbol{m}^T \widehat{\boldsymbol{\theta}}^\beta - d)$. -/
noncomputable def zTypeStat {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(N : ℝ) * (√(quadVar plan β θ_hat m))⁻¹ * (⟪m, θ_hat⟫ - d)

lemma zTypeStat_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (m : EuclideanSpace ℝ (Fin 2)) (d : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    zTypeStat plan β m d N θ_hat =
      √(N : ℝ) * (√(quadVar plan β θ_hat m))⁻¹ * (⟪m, θ_hat⟫ - d) := by rfl

/-- Generalized quadratic Z-type test statistic $Z_N^\ast(\widehat{\boldsymbol{\theta}}^\beta)$
for testing $\mathrm{H}_0 : \boldsymbol{M}^T \boldsymbol{\theta} = \boldsymbol{d}$, given by
$N (\boldsymbol{M}^T \widehat{\boldsymbol{\theta}}^\beta - \boldsymbol{d})^T
(\boldsymbol{M}^T \boldsymbol{\Sigma}_\beta(\widehat{\boldsymbol{\theta}}^\beta)
\boldsymbol{M})^{-1}
(\boldsymbol{M}^T \widehat{\boldsymbol{\theta}}^\beta - \boldsymbol{d})$. -/
noncomputable def genZTypeStat {k L r : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (M : Matrix (Fin 2) (Fin r) ℝ) (d : EuclideanSpace ℝ (Fin r)) (N : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (N : ℝ) * ProbabilityTheory.mahalanobisForm (Mᵀ * asympCov plan β θ_hat * M)
    (Mᵀ.toEuclideanLin θ_hat - d)

lemma genZTypeStat_def {k L r : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (M : Matrix (Fin 2) (Fin r) ℝ) (d : EuclideanSpace ℝ (Fin r)) (N : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    genZTypeStat plan β M d N θ_hat =
      (N : ℝ) * ProbabilityTheory.mahalanobisForm (Mᵀ * asympCov plan β θ_hat * M)
        (Mᵀ.toEuclideanLin θ_hat - d) := by rfl

end

end Papers.arxiv_2204_11560
