module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2207_02078.Foundations

import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder

/-!
# Subgradient Subroutines, RSG Loops, and Constant-Step Convergence

Algorithmic definitions and constant-step subgradient convergence (`lem::constStepSG`) for McMeel
and Parpas (`arXiv:2207.02078v1`, Sections 3 and 4.1):

1. **Algorithms**: projected subgradient step (`sgStep`), stochastic and deterministic
   trajectories (`sgTrajectory`, `detSgTrajectory`), 0-indexed and 1-indexed Cesàro averages
   (`sgAvg`, `sgAvgOneIdx`, `detSgAvg`), truncated constraint sets `truncConstraint`, RSG
   schedules (`rsgStageBound`, `rsgStepSize`, `rsgStages`), inner loops (`detRsgFixedLoop`,
   `detRsgSeqLoop`, `rsgFixedLoop`), and outer restarted loop (`outerRsgLoop`).
2. **Constant-step subgradient descent (`lem::constStepSG`)**: deterministic bound
   (`det_const_step_sg_le`), stage-start conditional and total expectation bounds
   (`stoch_const_step_sg_condExp_le`, `stoch_const_step_sg_integral_le`,
   `stoch_const_step_sg_oneIdx_integral_le`), and the `Lp E 2 π` specialization
   (`const_step_sg_expectedObj_le`).

## Main declarations

- `Papers.arxiv_2207_02078.sgStep`, `Papers.arxiv_2207_02078.sgTrajectory`,
  `Papers.arxiv_2207_02078.sgAvg`, `Papers.arxiv_2207_02078.sgAvgOneIdx`,
  `Papers.arxiv_2207_02078.detSgTrajectory`, `Papers.arxiv_2207_02078.detSgAvg`,
  `Papers.arxiv_2207_02078.truncConstraint`, `Papers.arxiv_2207_02078.rsgStageBound`,
  `Papers.arxiv_2207_02078.rsgStepSize`, `Papers.arxiv_2207_02078.rsgStages`,
  `Papers.arxiv_2207_02078.detRsgFixedLoop`, `Papers.arxiv_2207_02078.detRsgSeqLoop`,
  `Papers.arxiv_2207_02078.rsgFixedLoop`, `Papers.arxiv_2207_02078.outerRsgLoop`
- `Papers.arxiv_2207_02078.det_const_step_sg_le`,
  `Papers.arxiv_2207_02078.stoch_const_step_sg_condExp_le`,
  `Papers.arxiv_2207_02078.stoch_const_step_sg_integral_le`,
  `Papers.arxiv_2207_02078.stoch_const_step_sg_oneIdx_integral_le`,
  `Papers.arxiv_2207_02078.const_step_sg_expectedObj_le`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):

- `\label{alg::subroutine}` / `\label{algo_sub}` (Section 3, lines 244–259): `sgStep`,
  `sgTrajectory`, `sgAvg`, `sgAvgOneIdx`, `detSgTrajectory`, `detSgAvg`, `truncConstraint`.
- `\label{alg::subroutineRSG}` (Section 3, lines 261–275): `rsgStageBound`, `rsgStepSize`,
  `rsgStages`, `detRsgFixedLoop`, `detRsgSeqLoop`, `rsgFixedLoop`.
- `\label{alg::algo_full}` (Section 3, lines 278–292): `outerRsgLoop`.
- `\label{lem::constStepSG}` (Section 4.1, lines 354–360; Appendix A.1, lines 689–758):
  `det_const_step_sg_le`, `stoch_const_step_sg_condExp_le`, `stoch_const_step_sg_integral_le`,
  `stoch_const_step_sg_oneIdx_integral_le`, `const_step_sg_expectedObj_le`.

## Formalization Notes

- Section 3 (`\label{alg::subroutine}`, lines 250–256 vs Appendix A.1, line 755): the pseudocode
  averages `x^1, ..., x^T` (`sgAvgOneIdx`), while the statement of `lem::constStepSG` writes
  `‖x_1 - x*‖^2` for the initial iterate (`sgAvg` over `x_0, ..., x_{T-1}`). Both variants satisfy
  their corresponding constant-step inequalities (`stoch_const_step_sg_integral_le` and
  `stoch_const_step_sg_oneIdx_integral_le`), and Appendix A.1 (line 755) omits a factor of `T`
  multiplying `η^2 (G^2 + V^2)` inside the intermediate fraction (present in line 357).
- Section 3 (`\label{alg::algo_full}`, line 285): `ε_0` is described as a "lower bound on
  optimality", whereas Assumption 1 (line 304) and the convergence proof require `ε_0` to be an
  upper bound on `‖f(x, θ) - f(x*, θ)‖`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2207_02078

section Algorithms

variable {H ΩProb : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single projected subgradient step `Π_K(x - η • g)` onto a nonempty completeSpace convex set
`K`. -/
noncomputable def sgStep (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (g x : H) : H :=
  GameTheory.hilbertProjection K hne hcomp hconv (x - η • g)

theorem sgStep_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (g x : H) :
    sgStep K hne hcomp hconv η g x =
      GameTheory.hilbertProjection K hne hcomp hconv (x - η • g) := rfl

theorem sgStep_mem (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (g x : H) : sgStep K hne hcomp hconv η g x ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv (x - η • g)

/-- Non-expansiveness quadratic step bound for `sgStep` against any `y ∈ K`. -/
theorem norm_sgStep_sub_sq_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (g x : H) {y : H} (hy : y ∈ K) :
    ‖sgStep K hne hcomp hconv η g x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * η * ⟪g, x - y⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv
  have hdist : ‖sgStep K hne hcomp hconv η g x - y‖ ≤ ‖(x - y) - η • g‖ := by
    have h1 := hlip.norm_sub_le (x - η • g) y
    simp only [NNReal.coe_one, one_mul] at h1
    rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv hy] at h1
    simpa [sgStep_def, sub_right_comm] using h1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hrhs : ‖(x - y) - η • g‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * η * ⟪g, x - y⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (x - y) g]
    ring
  linarith

/-- Stochastic projected subgradient trajectory `t ↦ x_t(ω)` with step size `η` and oracle
`gEst : ℕ → H → ΩProb → H`. -/
noncomputable def sgTrajectory (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) :
    ℕ → ΩProb → H
  | 0, ω => x₀ ω
  | t + 1, ω =>
      let xt := sgTrajectory K hne hcomp hconv η gEst x₀ t ω
      sgStep K hne hcomp hconv η (gEst t xt ω) xt

@[simp]
theorem sgTrajectory_zero (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (ω : ΩProb) :
    sgTrajectory K hne hcomp hconv η gEst x₀ 0 ω = x₀ ω := rfl

@[simp]
theorem sgTrajectory_succ (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (t : ℕ)
    (ω : ΩProb) :
    sgTrajectory K hne hcomp hconv η gEst x₀ (t + 1) ω =
      sgStep K hne hcomp hconv η
        (gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω)
        (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) := rfl

theorem sgTrajectory_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) {x₀ : ΩProb → H}
    (hx₀ : ∀ ω, x₀ ω ∈ K) : ∀ t ω, sgTrajectory K hne hcomp hconv η gEst x₀ t ω ∈ K
  | 0, ω => hx₀ ω
  | _ + 1, _ => sgStep_mem K hne hcomp hconv _ _ _

/-- Strong `ℱ t`-measurability of `sgTrajectory` when `x₀` is `ℱ 0`-strongly measurable and each
`gEst t (x_t ·)` is `ℱ (t + 1)`-strongly measurable. -/
theorem stronglyMeasurable_sgTrajectory {mΩ : MeasurableSpace ΩProb} {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (η : ℝ)
    {gEst : ℕ → H → ΩProb → H} {x₀ : ΩProb → H}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω)) :
    ∀ t, StronglyMeasurable[ℱ t] (sgTrajectory K hne hcomp hconv η gEst x₀ t)
  | 0 => hx₀
  | t + 1 => by
      have ih := (stronglyMeasurable_sgTrajectory hne hcomp hconv η hx₀ hg t).mono
        (ℱ.mono (Nat.le_succ t))
      have hsub := ih.sub ((hg t).const_smul η)
      exact (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp_stronglyMeasurable
        hsub

/-- 0-indexed Cesàro average `(1 / T) ∑_{t < T} x_t(ω)` (returning `x₀ ω` when `T = 0`). -/
noncomputable def sgAvg (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H)
    (T : ℕ) (ω : ΩProb) : H :=
  if T = 0 then x₀ ω
  else (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, sgTrajectory K hne hcomp hconv η gEst x₀ t ω

theorem sgAvg_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (T : ℕ) (ω : ΩProb) :
    sgAvg K hne hcomp hconv η gEst x₀ T ω =
      if T = 0 then x₀ ω
      else (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, sgTrajectory K hne hcomp hconv η gEst x₀ t ω := rfl

@[simp]
theorem sgAvg_zero (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) (ω : ΩProb) :
    sgAvg K hne hcomp hconv η gEst x₀ 0 ω = x₀ ω := by simp [sgAvg_def]

theorem sgAvg_pos (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H) {T : ℕ} (hT : 0 < T) (ω : ΩProb) :
    sgAvg K hne hcomp hconv η gEst x₀ T ω =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, sgTrajectory K hne hcomp hconv η gEst x₀ t ω := by
  simp [sgAvg_def, hT.ne']

theorem sgAvg_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gEst : ℕ → H → ΩProb → H) {x₀ : ΩProb → H} (hx₀ : ∀ ω, x₀ ω ∈ K) (T : ℕ)
    (ω : ΩProb) : sgAvg K hne hcomp hconv η gEst x₀ T ω ∈ K := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using hx₀ ω
  · rw [sgAvg_pos K hne hcomp hconv η gEst x₀ hT ω, Finset.smul_sum]
    refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ fun t _ ↦
      sgTrajectory_mem hne hcomp hconv η gEst hx₀ t ω
    simp [hT.ne']

theorem stronglyMeasurable_sgAvg {mΩ : MeasurableSpace ΩProb} {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) (η : ℝ)
    {gEst : ℕ → H → ΩProb → H} {x₀ : ΩProb → H}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (hg : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω)) (T : ℕ) :
    StronglyMeasurable[ℱ T] (sgAvg K hne hcomp hconv η gEst x₀ T) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [show sgAvg K hne hcomp hconv η gEst x₀ 0 = x₀ from
      funext (sgAvg_zero K hne hcomp hconv η gEst x₀)]
    exact hx₀
  · have hsum : StronglyMeasurable[ℱ T]
        (fun ω ↦ ∑ t ∈ Finset.range T, sgTrajectory K hne hcomp hconv η gEst x₀ t ω) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range T) fun t ht ↦
        (stronglyMeasurable_sgTrajectory hne hcomp hconv η hx₀ hg t).mono
          (ℱ.mono (Finset.mem_range.mp ht).le)
    rw [show sgAvg K hne hcomp hconv η gEst x₀ T =
        (T : ℝ)⁻¹ • fun ω ↦ ∑ t ∈ Finset.range T, sgTrajectory K hne hcomp hconv η gEst x₀ t ω from
      funext fun ω ↦ sgAvg_pos K hne hcomp hconv η gEst x₀ hT ω]
    exact hsum.const_smul (T : ℝ)⁻¹

/-- 1-indexed Cesàro average `(1 / T) ∑_{t=1}^T x_t(ω)` matching Algorithm 1 (`alg::subroutine`). -/
noncomputable def sgAvgOneIdx (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H)
    (T : ℕ) (ω : ΩProb) : H :=
  if T = 0 then x₀ ω
  else (T : ℝ)⁻¹ • ∑ t ∈ Finset.Ico 1 (T + 1),
    sgTrajectory K hne hcomp hconv η gEst x₀ t ω

theorem sgAvgOneIdx_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H)
    (T : ℕ) (ω : ΩProb) :
    sgAvgOneIdx K hne hcomp hconv η gEst x₀ T ω =
      if T = 0 then x₀ ω
      else (T : ℝ)⁻¹ • ∑ t ∈ Finset.Ico 1 (T + 1),
        sgTrajectory K hne hcomp hconv η gEst x₀ t ω := rfl

theorem sgAvgOneIdx_pos (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) (x₀ : ΩProb → H)
    {T : ℕ} (hT : 0 < T) (ω : ΩProb) :
    sgAvgOneIdx K hne hcomp hconv η gEst x₀ T ω =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.Ico 1 (T + 1),
        sgTrajectory K hne hcomp hconv η gEst x₀ t ω := by
  simp [sgAvgOneIdx_def, hT.ne']

theorem sgAvgOneIdx_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gEst : ℕ → H → ΩProb → H) {x₀ : ΩProb → H}
    (hx₀ : ∀ ω, x₀ ω ∈ K) (T : ℕ) (ω : ΩProb) :
    sgAvgOneIdx K hne hcomp hconv η gEst x₀ T ω ∈ K := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa [sgAvgOneIdx_def] using hx₀ ω
  · rw [sgAvgOneIdx_pos K hne hcomp hconv η gEst x₀ hT ω, Finset.smul_sum]
    refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ fun t _ ↦
      sgTrajectory_mem hne hcomp hconv η gEst hx₀ t ω
    simp [hT.ne']

/-- Deterministic projected subgradient trajectory with selector `gSel : H → H`. -/
noncomputable def detSgTrajectory (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gSel : H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 => sgStep K hne hcomp hconv η (gSel (detSgTrajectory K hne hcomp hconv η gSel x₀ t))
      (detSgTrajectory K hne hcomp hconv η gSel x₀ t)

theorem detSgTrajectory_eq_sgTrajectory (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gSel : H → H) (x₀ : H) (t : ℕ) :
    detSgTrajectory K hne hcomp hconv η gSel x₀ t =
      sgTrajectory K hne hcomp hconv η (fun _ x (_ : Unit) ↦ gSel x) (fun _ ↦ x₀) t () := by
  induction t with
  | zero => rfl
  | succ t ih => simp [detSgTrajectory, sgTrajectory_succ, ih]

theorem detSgTrajectory_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gSel : H → H) {x₀ : H} (hx₀ : x₀ ∈ K) (t : ℕ) :
    detSgTrajectory K hne hcomp hconv η gSel x₀ t ∈ K := by
  rw [detSgTrajectory_eq_sgTrajectory]
  exact sgTrajectory_mem hne hcomp hconv η _ (fun _ ↦ hx₀) t ()

/-- Deterministic Cesàro average `(1 / T) ∑_{t < T} x_t` (`detSgAvg`). -/
noncomputable def detSgAvg (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (η : ℝ) (gSel : H → H) (x₀ : H) (T : ℕ) : H :=
  sgAvg K hne hcomp hconv η (fun _ x (_ : Unit) ↦ gSel x) (fun _ ↦ x₀) T ()

theorem detSgAvg_def (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gSel : H → H) (x₀ : H) (T : ℕ) :
    detSgAvg K hne hcomp hconv η gSel x₀ T =
      if T = 0 then x₀
      else (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, detSgTrajectory K hne hcomp hconv η gSel x₀ t := by
  simp only [detSgAvg, sgAvg_def]
  split_ifs <;> simp [detSgTrajectory_eq_sgTrajectory]

theorem detSgAvg_mem {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    (η : ℝ) (gSel : H → H) {x₀ : H} (hx₀ : x₀ ∈ K) (T : ℕ) :
    detSgAvg K hne hcomp hconv η gSel x₀ T ∈ K :=
  sgAvg_mem hne hcomp hconv η _ (fun _ ↦ hx₀) T ()

/-- Truncated feasible set `Ω ∩ V` on a subspace `V : Submodule ℝ H`. -/
def truncConstraint (Ω : Set H) (V : Submodule ℝ H) : Set H := Ω ∩ (V : Set H)

theorem truncConstraint_def (Ω : Set H) (V : Submodule ℝ H) :
    truncConstraint Ω V = Ω ∩ (V : Set H) := rfl

@[simp, grind =]
theorem mem_truncConstraint_iff {Ω : Set H} {V : Submodule ℝ H} {x : H} :
    x ∈ truncConstraint Ω V ↔ x ∈ Ω ∧ x ∈ V := Iff.rfl

theorem isClosed_truncConstraint {Ω : Set H} {V : Submodule ℝ H}
    (hclosed : IsClosed Ω) [CompleteSpace V] : IsClosed (truncConstraint Ω V) :=
  hclosed.inter (IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp inferInstance))

theorem isComplete_truncConstraint [CompleteSpace H] {Ω : Set H} {V : Submodule ℝ H}
    (hclosed : IsClosed Ω) [CompleteSpace V] : IsComplete (truncConstraint Ω V) :=
  (isClosed_truncConstraint hclosed).isComplete

theorem convex_truncConstraint {Ω : Set H} {V : Submodule ℝ H} (hconv : Convex ℝ Ω) :
    Convex ℝ (truncConstraint Ω V) :=
  hconv.inter V.convex

/-- Stage optimality tolerance `ε_k = ε₀ / α ^ k` in RSG (`alg::subroutineRSG`). -/
noncomputable def rsgStageBound (ε₀ α : ℝ) (k : ℕ) : ℝ := ε₀ / α ^ k

theorem rsgStageBound_def (ε₀ α : ℝ) (k : ℕ) : rsgStageBound ε₀ α k = ε₀ / α ^ k := rfl

@[simp]
theorem rsgStageBound_zero (ε₀ α : ℝ) : rsgStageBound ε₀ α 0 = ε₀ := by simp [rsgStageBound_def]

theorem rsgStageBound_succ (ε₀ α : ℝ) (k : ℕ) :
    rsgStageBound ε₀ α (k + 1) = rsgStageBound ε₀ α k / α := by
  simp only [rsgStageBound_def, pow_succ, div_div]

theorem rsgStageBound_pos {ε₀ α : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α) (k : ℕ) :
    0 < rsgStageBound ε₀ α k := div_pos hε₀ (pow_pos hα k)

/-- Geometric step size `η_{k+1} = ε₀ / (α ^ (k + 1) * (G ^ 2 + V ^ 2))` for 0-indexed stage `k`. -/
noncomputable def rsgStepSize (ε₀ α G V : ℝ) (k : ℕ) : ℝ :=
  rsgStageBound ε₀ α (k + 1) / (G ^ 2 + V ^ 2)

theorem rsgStepSize_def (ε₀ α G V : ℝ) (k : ℕ) :
    rsgStepSize ε₀ α G V k = rsgStageBound ε₀ α (k + 1) / (G ^ 2 + V ^ 2) := rfl

theorem rsgStepSize_pos {ε₀ α G V : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α) (hGV : 0 < G ^ 2 + V ^ 2)
    (k : ℕ) : 0 < rsgStepSize ε₀ α G V k :=
  div_pos (rsgStageBound_pos hε₀ hα (k + 1)) hGV

/-- Number of RSG inner stages `K = ⌈log_α(ε₀ / ε)⌉` (`theorem::subgradientfixed`). -/
noncomputable def rsgStages (ε₀ α ε : ℝ) : ℕ := Nat.ceil (Real.logb α (ε₀ / ε))

theorem rsgStages_def (ε₀ α ε : ℝ) : rsgStages ε₀ α ε = Nat.ceil (Real.logb α (ε₀ / ε)) := rfl

theorem rsgStageBound_rsgStages_le {ε₀ α ε : ℝ} (hε₀ : 0 < ε₀) (hα : 1 < α) (hε : 0 < ε) :
    rsgStageBound ε₀ α (rsgStages ε₀ α ε) ≤ ε := by
  rw [rsgStageBound_def, div_le_iff₀ (pow_pos (by linarith) _), mul_comm]
  have hle : Real.logb α (ε₀ / ε) ≤ (rsgStages ε₀ α ε : ℝ) := by
    rw [rsgStages_def]; exact Nat.le_ceil _
  rw [Real.logb_le_iff_le_rpow hα (div_pos hε₀ hε), Real.rpow_natCast] at hle
  exact (div_le_iff₀ hε).mp hle

theorem lt_rsgStageBound_of_lt_rsgStages {ε₀ α ε : ℝ} (hε₀ : 0 < ε₀) (hα : 1 < α) (hε : 0 < ε)
    {k : ℕ} (hk : k < rsgStages ε₀ α ε) : ε < rsgStageBound ε₀ α k := by
  rw [rsgStageBound_def, lt_div_iff₀ (pow_pos (by linarith) k), mul_comm]
  have hk_lt : (k : ℝ) < Real.logb α (ε₀ / ε) := by
    by_contra hle; push Not at hle
    rw [rsgStages_def] at hk
    exact (Nat.not_lt_of_ge (Nat.ceil_le.mpr hle)) hk
  rw [Real.lt_logb_iff_rpow_lt hα (div_pos hε₀ hε), Real.rpow_natCast] at hk_lt
  exact (lt_div_iff₀ hε).mp hk_lt

/-- Deterministic fixed-level RSG inner loop (`K` stages of `t` steps on `K_dom`). -/
noncomputable def detRsgFixedLoop (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G : ℝ) (gSel : H → H) (x₀ : H) (t : ℕ) : ℕ → H
  | 0 => x₀
  | k + 1 =>
      detSgAvg K_dom hne hcomp hconv (rsgStepSize ε₀ α G 0 k) gSel
        (detRsgFixedLoop K_dom hne hcomp hconv α ε₀ G gSel x₀ t k) t

@[simp]
theorem detRsgFixedLoop_zero (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G : ℝ) (gSel : H → H) (x₀ : H) (t : ℕ) :
    detRsgFixedLoop K_dom hne hcomp hconv α ε₀ G gSel x₀ t 0 = x₀ := rfl

@[simp]
theorem detRsgFixedLoop_succ (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G : ℝ) (gSel : H → H) (x₀ : H) (t k : ℕ) :
    detRsgFixedLoop K_dom hne hcomp hconv α ε₀ G gSel x₀ t (k + 1) =
      detSgAvg K_dom hne hcomp hconv (rsgStepSize ε₀ α G 0 k) gSel
        (detRsgFixedLoop K_dom hne hcomp hconv α ε₀ G gSel x₀ t k) t := rfl

theorem detRsgFixedLoop_mem {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G : ℝ) (gSel : H → H) {x₀ : H} (hx₀ : x₀ ∈ K_dom) (t : ℕ) :
    ∀ k, detRsgFixedLoop K_dom hne hcomp hconv α ε₀ G gSel x₀ t k ∈ K_dom
  | 0 => hx₀
  | k + 1 => detSgAvg_mem hne hcomp hconv _ gSel
      (detRsgFixedLoop_mem hne hcomp hconv α ε₀ G gSel hx₀ t k) t

/-- Deterministic RSG inner loop over a sequence of feasible domains `K_seq k` and step
selectors `gSel k`. -/
noncomputable def detRsgSeqLoop (K_seq : ℕ → Set H) (hne : ∀ k, (K_seq k).Nonempty)
    (hcomp : ∀ k, IsComplete (K_seq k)) (hconv : ∀ k, Convex ℝ (K_seq k))
    (α ε₀ G : ℝ) (gSel : ℕ → H → H) (x₀ : H) (t : ℕ) : ℕ → H
  | 0 => x₀
  | k + 1 =>
      detSgAvg (K_seq k) (hne k) (hcomp k) (hconv k) (rsgStepSize ε₀ α G 0 k) (gSel k)
        (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k) t

@[simp]
theorem detRsgSeqLoop_zero (K_seq : ℕ → Set H) (hne : ∀ k, (K_seq k).Nonempty)
    (hcomp : ∀ k, IsComplete (K_seq k)) (hconv : ∀ k, Convex ℝ (K_seq k))
    (α ε₀ G : ℝ) (gSel : ℕ → H → H) (x₀ : H) (t : ℕ) :
    detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t 0 = x₀ := rfl

@[simp]
theorem detRsgSeqLoop_succ (K_seq : ℕ → Set H) (hne : ∀ k, (K_seq k).Nonempty)
    (hcomp : ∀ k, IsComplete (K_seq k)) (hconv : ∀ k, Convex ℝ (K_seq k))
    (α ε₀ G : ℝ) (gSel : ℕ → H → H) (x₀ : H) (t k : ℕ) :
    detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t (k + 1) =
      detSgAvg (K_seq k) (hne k) (hcomp k) (hconv k) (rsgStepSize ε₀ α G 0 k) (gSel k)
        (detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k) t := rfl

theorem detRsgSeqLoop_mem {K_seq : ℕ → Set H} (hne : ∀ k, (K_seq k).Nonempty)
    (hcomp : ∀ k, IsComplete (K_seq k)) (hconv : ∀ k, Convex ℝ (K_seq k))
    (hmono : ∀ k, K_seq k ⊆ K_seq (k + 1)) (α ε₀ G : ℝ) (gSel : ℕ → H → H)
    {x₀ : H} (hx₀ : x₀ ∈ K_seq 0) (t : ℕ) :
    ∀ k, detRsgSeqLoop K_seq hne hcomp hconv α ε₀ G gSel x₀ t k ∈ K_seq k
  | 0 => hx₀
  | k + 1 => hmono k (detSgAvg_mem (hne k) (hcomp k) (hconv k) _ (gSel k)
      (detRsgSeqLoop_mem hne hcomp hconv hmono α ε₀ G gSel hx₀ t k) t)

/-- Stochastic fixed-level RSG inner loop (`K` stages of `t` steps, indexed by stage `k`). -/
noncomputable def rsgFixedLoop (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t : ℕ) : ℕ → ΩProb → H
  | 0, ω => x₀ ω
  | k + 1, ω =>
      sgAvg K_dom hne hcomp hconv (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k) t ω

@[simp]
theorem rsgFixedLoop_zero (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t : ℕ) (ω : ΩProb) :
    rsgFixedLoop K_dom hne hcomp hconv α ε₀ G V gEst x₀ t 0 ω = x₀ ω := rfl

@[simp]
theorem rsgFixedLoop_succ (K_dom : Set H) (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    (x₀ : ΩProb → H) (t k : ℕ) (ω : ΩProb) :
    rsgFixedLoop K_dom hne hcomp hconv α ε₀ G V gEst x₀ t (k + 1) ω =
      sgAvg K_dom hne hcomp hconv (rsgStepSize ε₀ α G V k) (gEst k)
        (rsgFixedLoop K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k) t ω := rfl

theorem rsgFixedLoop_mem {K_dom : Set H} (hne : K_dom.Nonempty) (hcomp : IsComplete K_dom)
    (hconv : Convex ℝ K_dom) (α ε₀ G V : ℝ) (gEst : ℕ → ℕ → H → ΩProb → H)
    {x₀ : ΩProb → H} (hx₀ : ∀ ω, x₀ ω ∈ K_dom) (t : ℕ) :
    ∀ k ω, rsgFixedLoop K_dom hne hcomp hconv α ε₀ G V gEst x₀ t k ω ∈ K_dom
  | 0, ω => hx₀ ω
  | k + 1, ω => sgAvg_mem hne hcomp hconv _ (gEst k)
      (rsgFixedLoop_mem hne hcomp hconv α ε₀ G V gEst hx₀ t k) t ω

/-- Outer restarted subgradient loop (`alg::algo_full`): each outer loop `i` applies an inner loop
operator `innerLoop i xPrev`. -/
def outerRsgLoop {State : Type*} (innerLoop : ℕ → State → State) (x₀ : State) : ℕ → State
  | 0 => x₀
  | i + 1 => innerLoop i (outerRsgLoop innerLoop x₀ i)

@[simp]
theorem outerRsgLoop_zero {State : Type*} (innerLoop : ℕ → State → State) (x₀ : State) :
    outerRsgLoop innerLoop x₀ 0 = x₀ := rfl

@[simp]
theorem outerRsgLoop_succ {State : Type*} (innerLoop : ℕ → State → State) (x₀ : State) (i : ℕ) :
    outerRsgLoop innerLoop x₀ (i + 1) = innerLoop i (outerRsgLoop innerLoop x₀ i) := rfl

end Algorithms

section ConstStepSG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic constant-step subgradient bound (`V = 0` specialization of `lem::constStepSG`). -/
theorem det_const_step_sg_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : H → ℝ} (hF_conv : ConvexOn ℝ K F) {η G : ℝ} (hη : 0 < η)
    {T : ℕ} (hT : 0 < T) {gSel : H → H} {x₀ xStar : H} (hx₀ : x₀ ∈ K) (hxStar : xStar ∈ K)
    (hg_sub : ∀ t < T, gSel (detSgTrajectory K hne hcomp hconv η gSel x₀ t) ∈
      subdiffOn F K (detSgTrajectory K hne hcomp hconv η gSel x₀ t))
    (hg_norm : ∀ t < T, ‖gSel (detSgTrajectory K hne hcomp hconv η gSel x₀ t)‖ ≤ G) :
    F (detSgAvg K hne hcomp hconv η gSel x₀ T) - F xStar ≤
      G ^ 2 * η / 2 + ‖x₀ - xStar‖ ^ 2 / (2 * η * T) := by
  let x := detSgTrajectory K hne hcomp hconv η gSel x₀
  have hstep : ∀ t < T, 2 * η * (F (x t) - F xStar) ≤
      ‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2 + η ^ 2 * G ^ 2 := by
    intro t ht
    have hproj := norm_sgStep_sub_sq_le hne hcomp hconv η (gSel (x t)) (x t) hxStar
    have hx_step : sgStep K hne hcomp hconv η (gSel (x t)) (x t) = x (t + 1) := rfl
    rw [hx_step] at hproj
    have hsub := (mem_subdiffOn_iff.mp (hg_sub t ht)).2 xStar hxStar
    have hgn : ‖gSel (x t)‖ ^ 2 ≤ G ^ 2 := by
      have hG : 0 ≤ G := (norm_nonneg _).trans (hg_norm t ht)
      exact sq_le_sq₀ (norm_nonneg _) hG |>.mpr (hg_norm t ht)
    rw [show xStar - x t = -(x t - xStar) by abel, inner_neg_right] at hsub
    nlinarith [sq_nonneg η]
  have hsum_le : 2 * η * (∑ t ∈ Finset.range T, (F (x t) - F xStar)) ≤
      ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (η ^ 2 * G ^ 2) := by
    have htele : ∑ t ∈ Finset.range T, (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2) =
        ‖x₀ - xStar‖ ^ 2 - ‖x T - xStar‖ ^ 2 := by
      simpa [x, detSgTrajectory] using Finset.sum_range_sub' (fun t ↦ ‖x t - xStar‖ ^ 2) T
    calc 2 * η * ∑ t ∈ Finset.range T, (F (x t) - F xStar)
        = ∑ t ∈ Finset.range T, 2 * η * (F (x t) - F xStar) := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T,
            (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2 + η ^ 2 * G ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = (∑ t ∈ Finset.range T, (‖x t - xStar‖ ^ 2 - ‖x (t + 1) - xStar‖ ^ 2)) +
            ∑ _ ∈ Finset.range T, η ^ 2 * G ^ 2 := Finset.sum_add_distrib
      _ = ‖x₀ - xStar‖ ^ 2 - ‖x T - xStar‖ ^ 2 + (T : ℝ) * (η ^ 2 * G ^ 2) := by
          rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (η ^ 2 * G ^ 2) := by linarith [sq_nonneg ‖x T - xStar‖]
  have hjensen : F (detSgAvg K hne hcomp hconv η gSel x₀ T) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (x t) := by
    rw [detSgAvg_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hT.ne'), Finset.smul_sum,
      Finset.mul_sum]
    simpa only [smul_eq_mul] using hF_conv.map_sum_le (fun _ _ ↦ by positivity)
      (by simp [hT.ne']) fun t _ ↦ detSgTrajectory_mem hne hcomp hconv η gSel hx₀ t
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_sum : F (detSgAvg K hne hcomp hconv η gSel x₀ T) - F xStar ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t) - F xStar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    linarith
  have hden : (0 : ℝ) < 2 * η * T := by positivity
  refine le_of_mul_le_mul_right ?_ hden
  calc (F (detSgAvg K hne hcomp hconv η gSel x₀ T) - F xStar) * (2 * η * T)
      = 2 * η * T * (F (detSgAvg K hne hcomp hconv η gSel x₀ T) - F xStar) := by ring
    _ ≤ 2 * η * T * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t) - F xStar)) :=
        mul_le_mul_of_nonneg_left havg_sum hden.le
    _ = 2 * η * ∑ t ∈ Finset.range T, (F (x t) - F xStar) := by field_simp [hT_pos.ne']
    _ ≤ ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * (η ^ 2 * G ^ 2) := hsum_le
    _ = (G ^ 2 * η / 2 + ‖x₀ - xStar‖ ^ 2 / (2 * η * T)) * (2 * η * T) := by
        field_simp [hden.ne']; ring

section StochasticSG

variable [CompleteSpace H]

omit [CompleteSpace H] in
private lemma memLp_sgTrajectory_sub {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {η : ℝ} (hη : 0 ≤ η) {gEst : ℕ → H → ΩProb → H} {x₀ xStar : ΩProb → H}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxStar_meas : StronglyMeasurable[ℱ 0] xStar)
    (hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P)
    (hg_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω))
    (hg_L2 : ∀ t, MemLp (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω) 2 P)
    (hxStar_mem : ∀ ω, xStar ω ∈ K) :
    ∀ t, MemLp (fun ω ↦ sgTrajectory K hne hcomp hconv η gEst x₀ t ω - xStar ω) 2 P
  | 0 => hx₀_L2
  | t + 1 => by
      have ih := memLp_sgTrajectory_sub hne hcomp hconv hη hx₀_meas hxStar_meas hx₀_L2 hg_meas hg_L2
        hxStar_mem t
      have hmeas : AEStronglyMeasurable
          (fun ω ↦ sgTrajectory K hne hcomp hconv η gEst x₀ (t + 1) ω - xStar ω) P :=
        ((stronglyMeasurable_sgTrajectory hne hcomp hconv η hx₀_meas hg_meas (t + 1)).mono
          (ℱ.le (t + 1)) |>.sub (hxStar_meas.mono (ℱ.le 0))).aestronglyMeasurable
      refine MemLp.mono' (ih.norm.add ((hg_L2 t).norm.const_smul η)) hmeas
        (Eventually.of_forall fun ω ↦ ?_)
      have hlip := GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv
      have h1 := hlip.norm_sub_le
        (sgTrajectory K hne hcomp hconv η gEst x₀ t ω - η •
          gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω) (xStar ω)
      simp only [NNReal.coe_one, one_mul] at h1
      rw [GameTheory.hilbertProjection_eq_self hne hcomp hconv (hxStar_mem ω)] at h1
      have h2 : ‖sgTrajectory K hne hcomp hconv η gEst x₀ (t + 1) ω - xStar ω‖ ≤
          ‖sgTrajectory K hne hcomp hconv η gEst x₀ t ω - xStar ω‖ +
            η * ‖gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω‖ := by
        calc ‖sgTrajectory K hne hcomp hconv η gEst x₀ (t + 1) ω - xStar ω‖
            ≤ ‖(sgTrajectory K hne hcomp hconv η gEst x₀ t ω - xStar ω) -
                η • gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω‖ := by
              simpa only [sgTrajectory_succ, sgStep_def, sub_right_comm] using h1
          _ ≤ ‖sgTrajectory K hne hcomp hconv η gEst x₀ t ω - xStar ω‖ +
                ‖η • gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω‖ :=
              norm_sub_le _ _
          _ = ‖sgTrajectory K hne hcomp hconv η gEst x₀ t ω - xStar ω‖ +
                η * ‖gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω‖ := by
              rw [norm_smul, Real.norm_of_nonneg hη]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2

/-- **Constant-step stochastic subgradient descent, stage-start conditional form**
(`lem::constStepSG`): with filtration `ℱ`, unbiased conditional subgradient oracle, and
conditional second moment `≤ G ^ 2 + V ^ 2`,
`P[F(x̃_T) - F(x*) | ℱ 0] ≤ᵐ[P] (G ^ 2 + V ^ 2) * η / 2 + ‖x₀ - x*‖ ^ 2 / (2 * η * T)`. -/
theorem stoch_const_step_sg_condExp_le {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {F : H → ℝ} (hF_conv : ConvexOn ℝ K F) {η G V : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    {gEst : ℕ → H → ΩProb → H} {x₀ xStar : ΩProb → H}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K) (hxStar_mem : ∀ ω, xStar ω ∈ K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxStar_meas : StronglyMeasurable[ℱ 0] xStar)
    (hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω))
    (hg_L2 : ∀ t < T, MemLp
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω) 2 P)
    (hg_sub : ∀ t < T, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω' | ℱ t] ω ∈
        subdiffOn F K (sgTrajectory K hne hcomp hconv η gEst x₀ t ω))
    (hg_mom : ∀ t < T,
      P[fun ω' ↦ ‖gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω'‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2)
    (hF_int : ∀ t < T,
      Integrable (fun ω ↦ F (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) - F (xStar ω)) P)
    (hFavg_int : Integrable (fun ω ↦ F (sgAvg K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω)) P) :
    P[fun ω ↦ F (sgAvg K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω) | ℱ 0] ≤ᵐ[P]
      fun ω ↦ (G ^ 2 + V ^ 2) * η / 2 + ‖x₀ ω - xStar ω‖ ^ 2 / (2 * η * T) := by
  let gTrunc : ℕ → H → ΩProb → H := fun t x ω ↦ if t < T then gEst t x ω else 0
  have htraj_eq : ∀ t ≤ T,
      sgTrajectory K hne hcomp hconv η gTrunc x₀ t =
        sgTrajectory K hne hcomp hconv η gEst x₀ t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ s ih =>
        ext ω
        have ih' := congrFun (ih (Nat.le_of_succ_le ht)) ω
        have hlt : s < T := Nat.lt_of_succ_le ht
        simp only [sgTrajectory_succ, ih', gTrunc, hlt, ↓reduceIte]
  have havg_eq :
      sgAvg K hne hcomp hconv η gTrunc x₀ T = sgAvg K hne hcomp hconv η gEst x₀ T := by
    ext ω
    simp only [sgAvg_pos K hne hcomp hconv η _ x₀ hT ω]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact congrFun (htraj_eq t (Finset.mem_range.mp ht).le) ω
  have hgTrunc_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) := fun t ↦ by
    by_cases ht : t < T
    · simpa only [gTrunc, ht, ↓reduceIte, htraj_eq t ht.le] using hg_meas t ht
    · have hc : (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) =
          fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, ht]
      rw [hc]
      exact stronglyMeasurable_const
  have hgTrunc_L2 : ∀ t,
      MemLp (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) 2 P := fun t ↦ by
    by_cases ht : t < T
    · simpa only [gTrunc, ht, ↓reduceIte, htraj_eq t ht.le] using hg_L2 t ht
    · have hc : (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) =
          fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, ht]
      rw [hc]
      exact MemLp.zero
  have hdiff_L2 := memLp_sgTrajectory_sub hne hcomp hconv hη.le hx₀_meas hxStar_meas hx₀_L2
    hgTrunc_meas hgTrunc_L2 hxStar_mem
  let x := sgTrajectory K hne hcomp hconv η gTrunc x₀
  have hstep_ae : ∀ t < T,
      P[fun ω ↦ ‖x (t + 1) ω - xStar ω‖ ^ 2 | ℱ 0] ≤ᵐ[P]
        fun ω ↦ P[fun ω' ↦ ‖x t ω' - xStar ω'‖ ^ 2 | ℱ 0] ω -
          2 * η * P[fun ω' ↦ F (x t ω') - F (xStar ω') | ℱ 0] ω +
          η ^ 2 * (G ^ 2 + V ^ 2) := by
    intro t ht
    let g := fun ω ↦ gEst t (x t ω) ω
    have hg_L2' : MemLp g 2 P := by simpa [g, x, htraj_eq t ht.le] using hg_L2 t ht
    have hg_int : Integrable g P := hg_L2'.integrable one_le_two
    have hx_diff_meas : StronglyMeasurable[ℱ t] (fun ω ↦ x t ω - xStar ω) :=
      (stronglyMeasurable_sgTrajectory hne hcomp hconv η hx₀_meas hgTrunc_meas t).sub
        (hxStar_meas.mono (ℱ.mono (Nat.zero_le t)))
    have hinner_int : Integrable (fun ω ↦ ⟪g ω, x t ω - xStar ω⟫_ℝ) P :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hg_L2' (hdiff_L2 t))
    have hinner_cond : P[fun ω ↦ ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] =ᵐ[P]
        fun ω ↦ ⟪P[g | ℱ t] ω, x t ω - xStar ω⟫_ℝ := by
      have hinner_int' : Integrable (fun ω ↦ ⟪x t ω - xStar ω, g ω⟫_ℝ) P := by
        simpa only [real_inner_comm] using hinner_int
      have hc : P[fun ω ↦ ⟪x t ω - xStar ω, g ω⟫_ℝ | ℱ t] =ᵐ[P]
          fun ω ↦ ⟪x t ω - xStar ω, P[g | ℱ t] ω⟫_ℝ :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hx_diff_meas hinner_int' hg_int
      filter_upwards [hc] with ω hω
      simpa only [real_inner_comm] using hω
    have hF_le_inner : ∀ᵐ ω ∂P,
        F (x t ω) - F (xStar ω) ≤ ⟪P[g | ℱ t] ω, x t ω - xStar ω⟫_ℝ := by
      have hg_sub' : ∀ᵐ ω ∂P, P[g | ℱ t] ω ∈ subdiffOn F K (x t ω) := by
        simpa [g, x, htraj_eq t ht.le] using hg_sub t ht
      filter_upwards [hg_sub'] with ω hsub
      have h1 := (mem_subdiffOn_iff.mp hsub).2 (xStar ω) (hxStar_mem ω)
      rw [show xStar ω - x t ω = -(x t ω - xStar ω) by abel, inner_neg_right] at h1
      linarith
    have hx1_sq_int : Integrable (fun ω ↦ ‖x (t + 1) ω - xStar ω‖ ^ 2) P :=
      (hdiff_L2 (t + 1)).integrable_norm_pow (by norm_num)
    have hx_sq_int : Integrable (fun ω ↦ ‖x t ω - xStar ω‖ ^ 2) P :=
      (hdiff_L2 t).integrable_norm_pow (by norm_num)
    have hgnorm_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
      hg_L2'.integrable_norm_pow (by norm_num)
    have hpt : ∀ ω, ‖x (t + 1) ω - xStar ω‖ ^ 2 ≤
        ‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ + η ^ 2 * ‖g ω‖ ^ 2 :=
      fun ω ↦ by
        have hstep := norm_sgStep_sub_sq_le hne hcomp hconv η (g ω) (x t ω) (hxStar_mem ω)
        have hxeq : x (t + 1) ω = sgStep K hne hcomp hconv η (g ω) (x t ω) := by
          simp [x, sgTrajectory_succ, gTrunc, ht, g]
        rwa [hxeq]
    have hrhs_int : Integrable
        (fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ + η ^ 2 * ‖g ω‖ ^ 2)
        P := (hx_sq_int.sub (hinner_int.const_mul (2 * η))).add (hgnorm_sq_int.const_mul (η ^ 2))
    have hcond_t := condExp_mono hx1_sq_int hrhs_int (Eventually.of_forall hpt) (m := ℱ t)
    have hrhs_cond :
        P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ +
          η ^ 2 * ‖g ω‖ ^ 2 | ℱ t] =ᵐ[P]
        fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * P[fun ω' ↦ ⟪g ω', x t ω' - xStar ω'⟫_ℝ | ℱ t] ω +
          η ^ 2 * P[fun ω' ↦ ‖g ω'‖ ^ 2 | ℱ t] ω := by
      have h1 : P[fun ω ↦ (‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ) +
            η ^ 2 * ‖g ω‖ ^ 2 | ℱ t] =ᵐ[P]
          P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] +
            P[fun ω ↦ η ^ 2 * ‖g ω‖ ^ 2 | ℱ t] :=
        condExp_add (hx_sq_int.sub (hinner_int.const_mul (2 * η)))
          (hgnorm_sq_int.const_mul (η ^ 2)) (ℱ t)
      have h2 : P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] =ᵐ[P]
          P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 | ℱ t] -
            P[fun ω ↦ 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] :=
        condExp_sub hx_sq_int (hinner_int.const_mul (2 * η)) (ℱ t)
      have h3 : P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 | ℱ t] = fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le t) (hx_diff_meas.norm.pow 2) hx_sq_int
      have h4 : P[fun ω ↦ 2 * η * ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] =ᵐ[P]
          (2 * η) • P[fun ω ↦ ⟪g ω, x t ω - xStar ω⟫_ℝ | ℱ t] :=
        condExp_smul (μ := P) (2 * η) (fun ω ↦ ⟪g ω, x t ω - xStar ω⟫_ℝ) (ℱ t)
      have h5 : P[fun ω ↦ η ^ 2 * ‖g ω‖ ^ 2 | ℱ t] =ᵐ[P]
          (η ^ 2) • P[fun ω ↦ ‖g ω‖ ^ 2 | ℱ t] :=
        condExp_smul (μ := P) (η ^ 2) (fun ω ↦ ‖g ω‖ ^ 2) (ℱ t)
      filter_upwards [h1, h2, h4, h5] with ω ha hs hsm1 hsm2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm1 hsm2
      rw [ha, hs, h3, hsm1, hsm2]
    have hgmom' : P[fun ω ↦ ‖g ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ G ^ 2 + V ^ 2 := by
      simpa [g, x, htraj_eq t ht.le] using hg_mom t ht
    have hcond_le_t : P[fun ω ↦ ‖x (t + 1) ω - xStar ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * (F (x t ω) - F (xStar ω)) +
          η ^ 2 * (G ^ 2 + V ^ 2) := by
      filter_upwards [hcond_t, hrhs_cond, hinner_cond, hF_le_inner, hgmom']
        with ω hct hrc hic hfl hgm
      have hmul1 : 2 * η * (F (x t ω) - F (xStar ω)) ≤
          2 * η * P[fun ω' ↦ ⟪g ω', x t ω' - xStar ω'⟫_ℝ | ℱ t] ω := by
        rw [hic]; exact mul_le_mul_of_nonneg_left hfl (by positivity)
      have hmul2 : η ^ 2 * P[fun ω' ↦ ‖g ω'‖ ^ 2 | ℱ t] ω ≤ η ^ 2 * (G ^ 2 + V ^ 2) :=
        mul_le_mul_of_nonneg_left hgm (sq_nonneg η)
      linarith
    have hF_int' : Integrable (fun ω ↦ F (x t ω) - F (xStar ω)) P := by
      simpa [x, htraj_eq t ht.le] using hF_int t ht
    have hbound_int : Integrable
        (fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * (F (x t ω) - F (xStar ω)) +
          η ^ 2 * (G ^ 2 + V ^ 2)) P :=
      (hx_sq_int.sub (hF_int'.const_mul (2 * η))).add (integrable_const _)
    have htower := ℱ.condExp_condExp (μ := P) (fun ω ↦ ‖x (t + 1) ω - xStar ω‖ ^ 2)
      (Nat.zero_le t)
    have hmono0 := condExp_mono (m := ℱ 0) (integrable_condExp (m := ℱ t) (μ := P))
      hbound_int hcond_le_t
    have hadd0 : P[fun ω ↦ (‖x t ω - xStar ω‖ ^ 2 - 2 * η * (F (x t ω) - F (xStar ω))) +
          η ^ 2 * (G ^ 2 + V ^ 2) | ℱ 0] =ᵐ[P]
        P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * (F (x t ω) - F (xStar ω)) | ℱ 0] +
          P[fun _ ↦ η ^ 2 * (G ^ 2 + V ^ 2) | ℱ 0] :=
      condExp_add (hx_sq_int.sub (hF_int'.const_mul (2 * η)))
        (integrable_const (η ^ 2 * (G ^ 2 + V ^ 2))) (ℱ 0)
    have hsub0 : P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 - 2 * η * (F (x t ω) - F (xStar ω)) | ℱ 0] =ᵐ[P]
        P[fun ω ↦ ‖x t ω - xStar ω‖ ^ 2 | ℱ 0] -
          P[fun ω ↦ 2 * η * (F (x t ω) - F (xStar ω)) | ℱ 0] :=
      condExp_sub hx_sq_int (hF_int'.const_mul (2 * η)) (ℱ 0)
    have hsm0 : P[fun ω ↦ 2 * η * (F (x t ω) - F (xStar ω)) | ℱ 0] =ᵐ[P]
        (2 * η) • P[fun ω ↦ F (x t ω) - F (xStar ω) | ℱ 0] :=
      condExp_smul (μ := P) (2 * η) (fun ω ↦ F (x t ω) - F (xStar ω)) (ℱ 0)
    have hc0 := condExp_const (μ := P) (ℱ.le 0) (η ^ 2 * (G ^ 2 + V ^ 2))
    filter_upwards [htower, hmono0, hadd0, hsub0, hsm0] with ω htw hm ha hs hsm
    have hm' := htw.symm.trans_le hm
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm
    rw [ha, hs, hc0, hsm] at hm'
    simpa [x, htraj_eq t ht.le] using hm'
  have htele_ae :
      (2 * η) • (∑ t ∈ Finset.range T, P[fun ω ↦ F (x t ω) - F (xStar ω) | ℱ 0]) ≤ᵐ[P]
        fun ω ↦ ‖x₀ ω - xStar ω‖ ^ 2 + (T : ℝ) * (η ^ 2 * (G ^ 2 + V ^ 2)) := by
    have hall := ae_all_iff.mpr fun t : Fin T ↦ hstep_ae t.1 t.2
    have h0_sq_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ ‖x₀ ω - xStar ω‖ ^ 2) :=
      (hx₀_meas.sub hxStar_meas).norm.pow 2
    have hx0_sq_int : Integrable (fun ω ↦ ‖x₀ ω - xStar ω‖ ^ 2) P :=
      hx₀_L2.integrable_norm_pow (by norm_num)
    have h0_cond := condExp_of_stronglyMeasurable (ℱ.le 0) h0_sq_meas hx0_sq_int
    have hT_nonneg : ∀ᵐ ω ∂P, 0 ≤ P[fun ω' ↦ ‖x T ω' - xStar ω'‖ ^ 2 | ℱ 0] ω :=
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    filter_upwards [hall, hT_nonneg] with ω hsteps hTnn
    have hsum_steps :
        ∑ t ∈ Finset.range T, (2 * η * P[fun ω' ↦ F (x t ω') - F (xStar ω') | ℱ 0] ω) ≤
          ∑ t ∈ Finset.range T,
            (P[fun ω' ↦ ‖x t ω' - xStar ω'‖ ^ 2 | ℱ 0] ω -
              P[fun ω' ↦ ‖x (t + 1) ω' - xStar ω'‖ ^ 2 | ℱ 0] ω + η ^ 2 * (G ^ 2 + V ^ 2)) :=
      Finset.sum_le_sum fun t ht ↦ by linarith [hsteps ⟨t, Finset.mem_range.mp ht⟩]
    have htele_pt : ∑ t ∈ Finset.range T,
          (P[fun ω' ↦ ‖x t ω' - xStar ω'‖ ^ 2 | ℱ 0] ω -
            P[fun ω' ↦ ‖x (t + 1) ω' - xStar ω'‖ ^ 2 | ℱ 0] ω) =
        P[fun ω' ↦ ‖x 0 ω' - xStar ω'‖ ^ 2 | ℱ 0] ω -
          P[fun ω' ↦ ‖x T ω' - xStar ω'‖ ^ 2 | ℱ 0] ω :=
      Finset.sum_range_sub' (fun t ↦ P[fun ω' ↦ ‖x t ω' - xStar ω'‖ ^ 2 | ℱ 0] ω) T
    rw [Finset.sum_add_distrib, htele_pt, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_steps
    have hx0_pt : P[fun ω' ↦ ‖x 0 ω' - xStar ω'‖ ^ 2 | ℱ 0] ω = ‖x₀ ω - xStar ω‖ ^ 2 := by
      have h0eq : (fun ω' ↦ ‖x 0 ω' - xStar ω'‖ ^ 2) = fun ω' ↦ ‖x₀ ω' - xStar ω'‖ ^ 2 := by
        ext ω'; simp [x]
      rw [h0eq, h0_cond]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hjensen_pt : ∀ ω, F (sgAvg K hne hcomp hconv η gTrunc x₀ T ω) - F (xStar ω) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω)) := fun ω ↦ by
    have hj := hF_conv.map_sum_le (w := fun _ ↦ (T : ℝ)⁻¹) (t := Finset.range T)
      (fun _ _ ↦ by positivity) (by simp [hT.ne'])
      fun t _ ↦ sgTrajectory_mem hne hcomp hconv η gTrunc hx₀_mem t ω
    rw [sgAvg_pos K hne hcomp hconv η gTrunc x₀ hT ω, Finset.smul_sum]
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum] at hj
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
    linarith
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω))) P :=
    integrable_finsetSum (Finset.range T) fun t ht ↦ by
      simpa [x, htraj_eq t (Finset.mem_range.mp ht).le] using hF_int t (Finset.mem_range.mp ht)
  have havg_int' : Integrable
      (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω))) P :=
    hsum_int.const_mul _
  have hFavg_int' : Integrable (fun ω ↦ F (sgAvg K hne hcomp hconv η gTrunc x₀ T ω) - F (xStar ω))
      P := havg_eq ▸ hFavg_int
  have hcond_jensen :=
    condExp_mono hFavg_int' havg_int' (Eventually.of_forall hjensen_pt) (m := ℱ 0)
  have hcond_smul : P[fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω)) | ℱ 0]
      =ᵐ[P] (T : ℝ)⁻¹ • P[fun ω ↦ ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω)) | ℱ 0] :=
    condExp_smul (μ := P) (T : ℝ)⁻¹
      (fun ω ↦ ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω))) (ℱ 0)
  have hcond_sum : P[fun ω ↦ ∑ t ∈ Finset.range T, (F (x t ω) - F (xStar ω)) | ℱ 0] =ᵐ[P]
      ∑ t ∈ Finset.range T, P[fun ω ↦ F (x t ω) - F (xStar ω) | ℱ 0] := by
    have hcs := condExp_finsetSum (s := Finset.range T)
      (f := fun t ω ↦ F (x t ω) - F (xStar ω)) (fun t ht ↦ by
        simpa [x, htraj_eq t (Finset.mem_range.mp ht).le] using hF_int t (Finset.mem_range.mp ht))
      (ℱ 0)
    rwa [show (∑ i ∈ Finset.range T, fun ω ↦ F (x i ω) - F (xStar ω)) =
        fun ω ↦ ∑ i ∈ Finset.range T, (F (x i ω) - F (xStar ω)) from
      funext fun ω ↦ Finset.sum_apply ω (Finset.range T) _] at hcs
  have hden : (0 : ℝ) < 2 * η * T := by positivity
  filter_upwards [hcond_jensen, hcond_smul, hcond_sum, htele_ae] with ω hj hs1 hs2 ht_le
  rw [havg_eq] at hj
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hs1 hs2 ht_le
  have hj' := hj.trans_eq (by rw [hs1, hs2])
  refine le_of_mul_le_mul_right ?_ hden
  calc P[fun ω' ↦ F (sgAvg K hne hcomp hconv η gEst x₀ T ω') - F (xStar ω') | ℱ 0] ω *
        (2 * η * T)
      ≤ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P[fun ω' ↦ F (x t ω') - F (xStar ω') | ℱ 0] ω) *
          (2 * η * T) := mul_le_mul_of_nonneg_right hj' hden.le
    _ = 2 * η * ∑ t ∈ Finset.range T, P[fun ω' ↦ F (x t ω') - F (xStar ω') | ℱ 0] ω := by
        field_simp [hT_pos.ne']
    _ ≤ ‖x₀ ω - xStar ω‖ ^ 2 + (T : ℝ) * (η ^ 2 * (G ^ 2 + V ^ 2)) := ht_le
    _ = ((G ^ 2 + V ^ 2) * η / 2 + ‖x₀ ω - xStar ω‖ ^ 2 / (2 * η * T)) * (2 * η * T) := by
        field_simp [hden.ne']; ring

/-- Total expectation version of `lem::constStepSG`. -/
theorem stoch_const_step_sg_integral_le {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {F : H → ℝ} (hF_conv : ConvexOn ℝ K F) {η G V : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    {gEst : ℕ → H → ΩProb → H} {x₀ xStar : ΩProb → H}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K) (hxStar_mem : ∀ ω, xStar ω ∈ K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxStar_meas : StronglyMeasurable[ℱ 0] xStar)
    (hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω))
    (hg_L2 : ∀ t < T, MemLp
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω) 2 P)
    (hg_sub : ∀ t < T, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω' | ℱ t] ω ∈
        subdiffOn F K (sgTrajectory K hne hcomp hconv η gEst x₀ t ω))
    (hg_mom : ∀ t < T,
      P[fun ω' ↦ ‖gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω'‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2)
    (hF_int : ∀ t < T,
      Integrable (fun ω ↦ F (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) - F (xStar ω)) P)
    (hFavg_int : Integrable (fun ω ↦ F (sgAvg K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω)) P) :
    ∫ ω, (F (sgAvg K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω)) ∂P ≤
      (G ^ 2 + V ^ 2) * η / 2 + (∫ ω, ‖x₀ ω - xStar ω‖ ^ 2 ∂P) / (2 * η * T) := by
  have hcond := stoch_const_step_sg_condExp_le hne hcomp hconv hF_conv hη hT hx₀_mem hxStar_mem
    hx₀_meas hxStar_meas hx₀_L2 hg_meas hg_L2 hg_sub hg_mom hF_int hFavg_int
  have hx0_sq_int : Integrable (fun ω ↦ ‖x₀ ω - xStar ω‖ ^ 2) P :=
    hx₀_L2.integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable
      (fun ω ↦ (G ^ 2 + V ^ 2) * η / 2 + ‖x₀ ω - xStar ω‖ ^ 2 / (2 * η * T)) P :=
    (integrable_const _).add (hx0_sq_int.div_const _)
  have hint_le := integral_mono_ae integrable_condExp hrhs_int hcond
  rw [integral_condExp (ℱ.le 0), integral_add (integrable_const _) (hx0_sq_int.div_const _),
    integral_const, probReal_univ, one_smul, integral_div] at hint_le
  exact hint_le

/-- 1-indexed Cesàro variant (`sgAvgOneIdx` over `t = 1..T`) of `lem::constStepSG`, matching the
indexing in Algorithm 1 (`alg::subroutine`, line 256) with initial distance `‖x_1 - x*‖^2`. -/
theorem stoch_const_step_sg_oneIdx_integral_le {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {P : Measure ΩProb} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {F : H → ℝ} (hF_conv : ConvexOn ℝ K F) {η G V : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    {gEst : ℕ → H → ΩProb → H} {x₀ xStar : ΩProb → H}
    (hx₀_mem : ∀ ω, x₀ ω ∈ K) (hxStar_mem : ∀ ω, xStar ω ∈ K)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxStar_meas : StronglyMeasurable[ℱ 0] xStar)
    (hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P)
    (hg_meas : ∀ t < T + 1, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω))
    (hg_L2 : ∀ t < T + 1, MemLp
      (fun ω ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) ω) 2 P)
    (hg_sub : ∀ t ∈ Finset.Ico 1 (T + 1), ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω' | ℱ t] ω ∈
        subdiffOn F K (sgTrajectory K hne hcomp hconv η gEst x₀ t ω))
    (hg_mom : ∀ t ∈ Finset.Ico 1 (T + 1),
      P[fun ω' ↦ ‖gEst t (sgTrajectory K hne hcomp hconv η gEst x₀ t ω') ω'‖ ^ 2 | ℱ t] ≤ᵐ[P]
        fun _ ↦ G ^ 2 + V ^ 2)
    (hF_int : ∀ t ∈ Finset.Ico 1 (T + 1),
      Integrable (fun ω ↦ F (sgTrajectory K hne hcomp hconv η gEst x₀ t ω) - F (xStar ω)) P)
    (hFavg_int : Integrable (fun ω ↦ F (sgAvgOneIdx K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω))
      P) :
    ∫ ω, (F (sgAvgOneIdx K hne hcomp hconv η gEst x₀ T ω) - F (xStar ω)) ∂P ≤
      (G ^ 2 + V ^ 2) * η / 2 +
        (∫ ω, ‖sgTrajectory K hne hcomp hconv η gEst x₀ 1 ω - xStar ω‖ ^ 2 ∂P) / (2 * η * T) := by
  let gTrunc : ℕ → H → ΩProb → H := fun t x ω ↦ if t ≤ T then gEst t x ω else 0
  have htraj_eq : ∀ t ≤ T + 1,
      sgTrajectory K hne hcomp hconv η gTrunc x₀ t =
        sgTrajectory K hne hcomp hconv η gEst x₀ t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ s ih =>
        ext ω
        have ih' := congrFun (ih (Nat.le_of_succ_le ht)) ω
        have hle : s ≤ T := Nat.lt_succ_iff.mp (Nat.lt_of_succ_le ht)
        simp only [sgTrajectory_succ, ih', gTrunc, hle, ↓reduceIte]
  have hgTrunc_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) := fun t ↦ by
    by_cases ht : t ≤ T
    · have hlt : t < T + 1 := Nat.lt_succ_iff.mpr ht
      simpa only [gTrunc, ht, ↓reduceIte, htraj_eq t hlt.le] using hg_meas t hlt
    · have hc : (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) =
          fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, ht]
      rw [hc]
      exact stronglyMeasurable_const
  have hgTrunc_L2 : ∀ t,
      MemLp (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) 2 P := fun t ↦ by
    by_cases ht : t ≤ T
    · have hlt : t < T + 1 := Nat.lt_succ_iff.mpr ht
      simpa only [gTrunc, ht, ↓reduceIte, htraj_eq t hlt.le] using hg_L2 t hlt
    · have hc : (fun ω ↦ gTrunc t (sgTrajectory K hne hcomp hconv η gTrunc x₀ t ω) ω) =
          fun _ ↦ (0 : H) := by ext ω; simp [gTrunc, ht]
      rw [hc]
      exact MemLp.zero
  have hx₁_L2 :
      MemLp (fun ω ↦ sgTrajectory K hne hcomp hconv η gEst x₀ 1 ω - xStar ω) 2 P := by
    have h1 := memLp_sgTrajectory_sub hne hcomp hconv hη.le hx₀_meas hxStar_meas hx₀_L2
      hgTrunc_meas hgTrunc_L2 hxStar_mem 1
    rwa [htraj_eq 1 (by omega)] at h1
  let gShift : ℕ → H → ΩProb → H := fun t x ω ↦ gEst (t + 1) x ω
  let x₁ : ΩProb → H := fun ω ↦ sgTrajectory K hne hcomp hconv η gEst x₀ 1 ω
  let ℱShift : Filtration ℕ mΩ :=
    { seq := fun t ↦ ℱ (t + 1)
      mono' := fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1)
      le' := fun t ↦ ℱ.le (t + 1) }
  have hshift : ∀ t ω, sgTrajectory K hne hcomp hconv η gShift x₁ t ω =
      sgTrajectory K hne hcomp hconv η gEst x₀ (t + 1) ω := fun t ω ↦ by
    induction t with
    | zero => rfl
    | succ t ih => simp [sgTrajectory_succ, gShift, ih]
  have havg_shift : sgAvg K hne hcomp hconv η gShift x₁ T =
      sgAvgOneIdx K hne hcomp hconv η gEst x₀ T := by
    ext ω
    rw [sgAvg_pos K hne hcomp hconv η gShift x₁ hT ω,
      sgAvgOneIdx_pos K hne hcomp hconv η gEst x₀ hT ω]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.add_comm 1 t, hshift t ω]
  have hx₁_meas : StronglyMeasurable[ℱShift 0] x₁ := by
    change StronglyMeasurable[ℱ (0 + 1)] (sgTrajectory K hne hcomp hconv η gEst x₀ 1)
    rw [← htraj_eq 1 (by omega)]
    exact stronglyMeasurable_sgTrajectory hne hcomp hconv η hx₀_meas hgTrunc_meas 1
  have hmain := stoch_const_step_sg_integral_le (ℱ := ℱShift) (gEst := gShift) (x₀ := x₁)
    hne hcomp hconv hF_conv hη hT
    (fun ω ↦ sgTrajectory_mem hne hcomp hconv η gEst hx₀_mem 1 ω) hxStar_mem hx₁_meas
    (hxStar_meas.mono (ℱ.mono (Nat.zero_le 1))) hx₁_L2
    (fun t ht ↦ by simpa [gShift, hshift t] using hg_meas (t + 1) (by omega))
    (fun t ht ↦ by simpa [gShift, hshift t] using hg_L2 (t + 1) (by omega))
    (fun t ht ↦ by
      have hico : t + 1 ∈ Finset.Ico 1 (T + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simpa [ℱShift, gShift, hshift t] using hg_sub (t + 1) hico)
    (fun t ht ↦ by
      have hico : t + 1 ∈ Finset.Ico 1 (T + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simpa [ℱShift, gShift, hshift t] using hg_mom (t + 1) hico)
    (fun t ht ↦ by
      have hico : t + 1 ∈ Finset.Ico 1 (T + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      simpa [hshift t] using hF_int (t + 1) hico)
    (by simpa [havg_shift] using hFavg_int)
  rw [havg_shift] at hmain
  exact hmain

/-- Specialization of `lem::constStepSG` to `expectedObj π f` on `Lp E 2 π` restricted to
`truncConstraint Ω V`. -/
theorem const_step_sg_expectedObj_le {Θ E ΩProb : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {π : Measure Θ} {f : E → Θ → ℝ}
    {mΩ : MeasurableSpace ΩProb} {P : Measure ΩProb} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Ω : Set (Lp E 2 π)} (V : Submodule ℝ (Lp E 2 π)) [CompleteSpace V]
    (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω) (hne : (truncConstraint Ω V).Nonempty)
    (hconv : ∀ᵐ θ ∂π, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 π, Integrable (fun θ ↦ f (x θ) θ) π)
    {η G Vnoise : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    {gEst : ℕ → Lp E 2 π → ΩProb → Lp E 2 π} {x₀ xStar : ΩProb → Lp E 2 π}
    (hx₀_mem : ∀ ω, x₀ ω ∈ truncConstraint Ω V)
    (hxStar_mem : ∀ ω, xStar ω ∈ truncConstraint Ω V)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hxStar_meas : StronglyMeasurable[ℱ 0] xStar)
    (hx₀_L2 : MemLp (fun ω ↦ x₀ ω - xStar ω) 2 P)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      gEst t (sgTrajectory (truncConstraint Ω V) hne (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) η gEst x₀ t ω) ω))
    (hg_L2 : ∀ t < T, MemLp (fun ω ↦
      gEst t (sgTrajectory (truncConstraint Ω V) hne (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) η gEst x₀ t ω) ω) 2 P)
    (hg_sub : ∀ t < T, ∀ᵐ ω ∂P,
      P[fun ω' ↦ gEst t (sgTrajectory (truncConstraint Ω V) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) η gEst x₀ t ω') ω' |
        ℱ t] ω ∈ subdiffOn (expectedObj π f) (truncConstraint Ω V)
          (sgTrajectory (truncConstraint Ω V) hne (isComplete_truncConstraint hclosed)
            (convex_truncConstraint hconvΩ) η gEst x₀ t ω))
    (hg_mom : ∀ t < T, P[fun ω' ↦ ‖gEst t (sgTrajectory (truncConstraint Ω V) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) η gEst x₀ t ω') ω'‖ ^ 2
      | ℱ t] ≤ᵐ[P] fun _ ↦ G ^ 2 + Vnoise ^ 2)
    (hF_int : ∀ t < T, Integrable (fun ω ↦ expectedObj π f (sgTrajectory (truncConstraint Ω V) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) η gEst x₀ t ω) -
      expectedObj π f (xStar ω)) P)
    (hFavg_int : Integrable (fun ω ↦ expectedObj π f (sgAvg (truncConstraint Ω V) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) η gEst x₀ T ω) -
      expectedObj π f (xStar ω)) P) :
    ∫ ω, (expectedObj π f (sgAvg (truncConstraint Ω V) hne (isComplete_truncConstraint hclosed)
        (convex_truncConstraint hconvΩ) η gEst x₀ T ω) - expectedObj π f (xStar ω)) ∂P ≤
      (G ^ 2 + Vnoise ^ 2) * η / 2 + (∫ ω, ‖x₀ ω - xStar ω‖ ^ 2 ∂P) / (2 * η * T) :=
  stoch_const_step_sg_integral_le hne (isComplete_truncConstraint hclosed)
    (convex_truncConstraint hconvΩ)
    ((convexOn_univ_expectedObj hconv hint).subset (subset_univ _) (convex_truncConstraint hconvΩ))
    hη hT hx₀_mem hxStar_mem hx₀_meas hxStar_meas hx₀_L2 hg_meas hg_L2 hg_sub hg_mom hF_int
    hFavg_int

end StochasticSG

end ConstStepSG

end Papers.arxiv_2207_02078
