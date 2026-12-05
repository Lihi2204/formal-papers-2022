module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03701.MainResults

/-!
# Concrete Markov Game Benchmark and Source Discrepancy Counterexamples

This module provides:
1. A concrete non-degenerate two-state, continuous-control Markov game on `[0, 1]` with compact
   control spaces `U = V = [0, 1]` satisfying all standing assumptions `(H1)`–`(H4)`
   (`IsMarkovGameData`), demonstrating non-vacuity of `existsUnique_solvesZachrisson`,
   `verification_theorem`, and `exists_gameValue`.
2. Compiling counterexamples on two-state Markov games on `[0, 1]` establishing two source-text
   discrepancies documented in `README.md#formalization-notes`:
   - The naive indicator stopping rule `ϑ̂_φ(t, i) = 1_{φ(t, i) = g(t, i)}` (Section 4) fails
     right-continuity and need not belong to `𝒯_fb` (`IsStoppingRule`), even when `φ` is the
     unique Zachrisson solution of a valid Markov game.
   - Proposition 4.1 (`prop:u_stable`) fails if condition `(Z2)` (`φ ≤ g`) is omitted: a smooth
     trajectory `φ` satisfying `(Z1)` and `(Z3)` (vacuously) on a valid Markov game can have
     expected payoff `2 > 1 = φ(0, 0)` at the contact stopping time `τ̂_{φ, 0}`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

public section

namespace Papers.arxiv_2208_03701

/-! ### 1. Non-Degenerate Two-State Continuous-Control Benchmark Game -/

section BenchmarkGame

/-- Two-state space `𝒮 = {0, 1}` for concrete benchmark and counterexample games. -/
abbrev BenchmarkState := Fin 2

/-- Compact control interval `U = V = [0, 1]` for concrete benchmark and counterexample games. -/
abbrev BenchmarkControl := Set.Icc (0 : ℝ) 1

/-- Transition rate matrix `Q(t, u, v)` on `Fin 2` with jump rate `1 + u` from `0` to `1` and
`1 + v` from `1` to `0`. -/
def benchmarkQ (_t : ℝ) (u v : BenchmarkControl) :
    Matrix BenchmarkState BenchmarkState ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then -(1 + u.1) else 1 + u.1
    else
      if j.1 = 0 then 1 + v.1 else -(1 + v.1)

/-- Stopping payoff `g(t, 0) = 1 - t`, `g(t, 1) = 2 - t` on `[0, 1]`. -/
def benchmarkG (t : ℝ) (i : BenchmarkState) : ℝ :=
  if i.1 = 0 then 1 - t else 2 - t

/-- Running payoff `h(t, 0, u, v) = u`, `h(t, 1, u, v) = -v`. -/
def benchmarkH (_t : ℝ) (i : BenchmarkState) (u v : BenchmarkControl) : ℝ :=
  if i.1 = 0 then u.1 else -v.1

private lemma benchmarkQ_isMarkovGenerator (t : ℝ) (u v : BenchmarkControl) :
    (benchmarkQ t u v).IsMarkovGenerator := by
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · simp only [benchmarkQ, Matrix.of_apply, ↓reduceIte, Nat.one_ne_zero]
      linarith [u.2.1]
    · simp only [benchmarkQ, Matrix.of_apply, Nat.one_ne_zero, ↓reduceIte]
      linarith [v.2.1]
  · fin_cases i <;> simp [benchmarkQ, Fin.sum_univ_two]

private lemma benchmark_isaacsCondition : IsaacsCondition benchmarkQ benchmarkH 1 := by
  intro t _ i w
  fin_cases i
  · have hrow (u v : BenchmarkControl) :
        (∑ j : BenchmarkState, benchmarkQ t u v ⟨0, Nat.zero_lt_two⟩ j * w j +
          benchmarkH t ⟨0, Nat.zero_lt_two⟩ u v) =
          -(1 + u.1) * w 0 + (1 + u.1) * w 1 + u.1 := by
      rw [Fin.sum_univ_two]
      dsimp [benchmarkQ, benchmarkH]
    simp_rw [hrow, ciSup_const]
  · have hrow (u v : BenchmarkControl) :
        (∑ j : BenchmarkState, benchmarkQ t u v ⟨1, Nat.one_lt_two⟩ j * w j +
          benchmarkH t ⟨1, Nat.one_lt_two⟩ u v) =
          (1 + v.1) * w 0 - (1 + v.1) * w 1 - v.1 := by
      rw [Fin.sum_univ_two]
      dsimp [benchmarkQ, benchmarkH]
      ring
    simp_rw [hrow, ciInf_const]

/-- The two-state continuous-control benchmark `(benchmarkQ, benchmarkG, benchmarkH)` on `[0, 1]`
satisfies all standing assumptions `(H1)`–`(H4)` (`IsMarkovGameData`). -/
theorem benchmark_isMarkovGameData : IsMarkovGameData benchmarkQ benchmarkG benchmarkH 1 := by
  refine ⟨fun t _ u v ↦ benchmarkQ_isMarkovGenerator t u v, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    ⟨1, fun i ↦ ?_⟩, benchmark_isaacsCondition⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [benchmarkQ, Matrix.of_apply, ↓reduceIte, Nat.one_ne_zero]
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · fin_cases i <;> simp only [benchmarkG, ↓reduceIte, Nat.one_ne_zero]
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · fin_cases i <;> simp only [benchmarkH, ↓reduceIte, Nat.one_ne_zero]
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · refine LipschitzOnWith.of_dist_le_mul fun s _ r _ ↦ ?_
    fin_cases i <;>
      simp only [benchmarkG, ↓reduceIte, Nat.one_ne_zero, Real.dist_eq, NNReal.coe_one, one_mul]
    · have hsub : 1 - s - (1 - r) = -(s - r) := by ring
      rw [hsub, abs_neg]
    · have hsub : 2 - s - (2 - r) = -(s - r) := by ring
      rw [hsub, abs_neg]

/-- Existence and uniqueness of the Zachrisson trajectory for the concrete two-state benchmark. -/
theorem benchmark_existsUnique_zachrisson :
    ∃! φ : ℝ → BenchmarkState → ℝ, SolvesZachrisson benchmarkQ benchmarkG benchmarkH 1 φ :=
  existsUnique_solvesZachrisson zero_le_one benchmark_isMarkovGameData

/-- Existence of the coinciding upper and lower game values at every `(t₀, i₀) ∈ [0, 1] × Fin 2`
for the concrete two-state benchmark. -/
theorem benchmark_exists_gameValue {t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ 1)
    (i₀ : BenchmarkState) :
    ∃ val : ℝ,
      upperGameValue benchmarkQ benchmarkG benchmarkH 1 t₀ ht₀₀ ht₀₁ i₀ = val ∧
      lowerGameValue benchmarkQ benchmarkG benchmarkH 1 t₀ ht₀₀ ht₀₁ i₀ = val :=
  exists_gameValue ht₀₀ ht₀₁ benchmark_isMarkovGameData i₀

end BenchmarkGame

/-! ### 2. Counterexample 1: Naive Indicator Stopping Rule Is Not Càdlàg -/

section CounterexampleIndicatorStoppingRule

/-- Zero transition rate matrix on `Fin 2`. -/
def zeroGameQ (_t : ℝ) (_u _v : BenchmarkControl) :
    Matrix BenchmarkState BenchmarkState ℝ := 0

/-- Quadratic barrier `g(t, i) = t * (1 - t)` on `[0, 1]`, vanishing at `t = 0` and `t = 1` and
strictly positive on `(0, 1)`. -/
def contactBarrierG (t : ℝ) (_i : BenchmarkState) : ℝ := t * (1 - t)

/-- Zero running payoff on `Fin 2`. -/
def zeroGameH (_t : ℝ) (_i : BenchmarkState) (_u _v : BenchmarkControl) : ℝ := 0

/-- Identically zero trajectory `φ(t, i) = 0`. -/
def zeroTrajectory (_t : ℝ) (_i : BenchmarkState) : ℝ := 0

/-- The naive indicator stopping rule `ϑ̂_φ(t, i) = 1_{φ(t, i) = g(t, i)}` from Section 4
(`th39_markov_stopping_e.tex`, line 165). -/
noncomputable def naiveIndicatorStoppingRule (φ g : ℝ → BenchmarkState → ℝ) (T : ℝ)
    (t : Set.Icc (0 : ℝ) T) (i : BenchmarkState) : Bool :=
  by classical exact decide (φ t.1 i = g t.1 i)

private lemma zeroGame_contactBarrier_isMarkovGameData :
    IsMarkovGameData zeroGameQ contactBarrierG zeroGameH 1 := by
  refine ⟨fun _ _ _ _ ↦ Matrix.isMarkovGenerator_zero, fun _ _ ↦ continuousOn_const,
    fun _ ↦ Continuous.continuousOn (by unfold contactBarrierG; fun_prop),
    fun _ ↦ continuousOn_const, ⟨1, fun _ ↦ LipschitzOnWith.of_dist_le_mul fun s hs r hr ↦ ?_⟩,
    fun _ _ _ _ ↦ by simp [zeroGameQ, zeroGameH]⟩
  simp only [contactBarrierG, Real.dist_eq, NNReal.coe_one, one_mul]
  have hfactor : s * (1 - s) - r * (1 - r) = (s - r) * (1 - (s + r)) := by ring
  rw [hfactor, abs_mul]
  have hbnd : |1 - (s + r)| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2, hr.2], by linarith [hs.1, hr.1]⟩
  nlinarith [abs_nonneg (s - r)]

/-- `zeroTrajectory` is the exact solution to the Zachrisson equation with unilateral constraints
for `(zeroGameQ, contactBarrierG, zeroGameH)` on `[0, 1]`. -/
theorem zeroTrajectory_solvesZachrisson :
    SolvesZachrisson zeroGameQ contactBarrierG zeroGameH 1 zeroTrajectory := by
  refine ⟨fun _ ↦ (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by
      simp [zeroTrajectory]).absolutelyContinuousOnInterval,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun _ ↦ by norm_num [zeroTrajectory, contactBarrierG],
    fun t ht _ ↦ by
      simp only [zeroTrajectory, contactBarrierG]
      exact mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
    fun t _ _ _ _ ↦ by
      simp only [zeroTrajectory, zachrissonHamiltonian_def, zeroGameQ, zeroGameH, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, ciSup_const, ciInf_const, neg_zero,
        deriv_const, le_rfl],
    fun t _ _ _ ↦ by
      simp only [zeroTrajectory, zachrissonHamiltonian_def, zeroGameQ, zeroGameH, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, ciSup_const, ciInf_const, neg_zero,
        deriv_const, le_rfl]⟩

/-- **Counterexample 1 (`README.md#formalization-notes` §1)**: Even when `(Q, g, h)` satisfies
`(H1)`–`(H4)` and `φ`
solves the Zachrisson equation (`SolvesZachrisson`), the naive indicator stopping rule
`ϑ̂_φ(t, i) = 1_{φ(t, i) = g(t, i)}` fails right-continuity at `t = 0` and hence does not belong
to `𝒯_fb` (`IsStoppingRule`). -/
theorem not_isStoppingRule_naiveIndicator :
    ¬ IsStoppingRule BenchmarkState 1
      (naiveIndicatorStoppingRule zeroTrajectory contactBarrierG 1) := by
  intro hrule
  obtain ⟨hrc, _⟩ := hrule 0
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have ht₀_val : naiveIndicatorStoppingRule zeroTrajectory contactBarrierG 1 t₀ 0 = true := by
    simp [naiveIndicatorStoppingRule, zeroTrajectory, contactBarrierG, t₀]
  have hmem := hrc t₀ ((isOpen_discrete ({true} : Set Bool)).mem_nhds ht₀_val)
  rw [mem_map, mem_nhdsWithin] at hmem
  obtain ⟨U, hU_open, ht₀_U, hU_sub⟩ := hmem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀_U
  let s_real : ℝ := min (1 / 2) (δ / 2)
  have hs_pos : 0 < s_real := lt_min (by norm_num) (half_pos hδ_pos)
  have hs_lt_one : s_real < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let s : Set.Icc (0 : ℝ) 1 := ⟨s_real, ⟨hs_pos.le, hs_lt_one.le⟩⟩
  have hs_in_U : s ∈ U := hball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |s_real - 0| < δ
    rw [sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hs_gt : t₀ < s := Subtype.mk_lt_mk.mpr hs_pos
  have hs_true : naiveIndicatorStoppingRule zeroTrajectory contactBarrierG 1 s 0 = true :=
    hU_sub ⟨hs_in_U, hs_gt⟩
  have hneq : zeroTrajectory s.1 0 ≠ contactBarrierG s.1 0 := by
    simp only [zeroTrajectory, contactBarrierG, s]
    exact ne_of_lt (mul_pos hs_pos (sub_pos.mpr hs_lt_one))
  simp [naiveIndicatorStoppingRule, hneq] at hs_true

end CounterexampleIndicatorStoppingRule

/-! ### 3. Counterexample 2: Proposition 4.1 Fails Without `(Z2)` -/

section CounterexampleProp41WithoutZ2

/-- Linear terminal payoff `g(t, i) = 2 * t` on `[0, 1]`. -/
def linearUpperG (t : ℝ) (_i : BenchmarkState) : ℝ := 2 * t

/-- Smooth trajectory `φ(t, i) = 1 + clamp_{[0, 1]}(t)` exceeding `g(t, i) = 2 * t` on `[0, 1)`
and matching `g(1, i) = 2` at `t = 1`. -/
def violatingTrajectory (t : ℝ) (_i : BenchmarkState) : ℝ := 1 + max 0 (min t 1)

/-- The game `(zeroGameQ, linearUpperG, zeroGameH)` on `[0, 1]` satisfies `(H1)`–`(H4)`. -/
theorem linearUpperGame_isMarkovGameData :
    IsMarkovGameData zeroGameQ linearUpperG zeroGameH 1 := by
  refine ⟨fun _ _ _ _ ↦ Matrix.isMarkovGenerator_zero, fun _ _ ↦ continuousOn_const,
    fun _ ↦ Continuous.continuousOn (by unfold linearUpperG; fun_prop),
    fun _ ↦ continuousOn_const, ⟨2, fun _ ↦ LipschitzOnWith.of_dist_le_mul fun s _ r _ ↦ ?_⟩,
    fun _ _ _ _ ↦ by simp [zeroGameQ, zeroGameH]⟩
  simp only [linearUpperG, Real.dist_eq, NNReal.coe_ofNat]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `violatingTrajectory` is absolutely continuous on `[0, 1]` and constant outside `[0, 1]`. -/
theorem violatingTrajectory_ac_and_const :
    IsACOnHorizon 1 violatingTrajectory ∧ IsConstantOutsideHorizon 1 violatingTrajectory := by
  refine ⟨fun _ ↦ (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs r hr ↦ ?_
      ).absolutelyContinuousOnInterval,
    ⟨fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩⟩
  · rw [Set.uIcc_of_le zero_le_one] at hs hr
    simp only [violatingTrajectory, Real.dist_eq, NNReal.coe_one, one_mul,
      min_eq_left hs.2, max_eq_right hs.1, min_eq_left hr.2, max_eq_right hr.1]
    have hsub : 1 + s - (1 + r) = s - r := by ring
    rw [hsub]
  · simp [violatingTrajectory, min_eq_left (ht.trans zero_le_one), max_eq_left ht]
  · simp [violatingTrajectory, min_eq_right ht]

/-- `violatingTrajectory` satisfies both `(Z1)` (`φ(1, i) = g(1, i)`) and `(Z3)` (vacuously, since
`φ(t, i) > g(t, i)` everywhere on `[0, 1)`), while violating `(Z2)`. -/
theorem violatingTrajectory_satisfies_Z1_Z3 :
    (∀ i, violatingTrajectory 1 i = linearUpperG 1 i) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i,
      DifferentiableAt ℝ (fun s ↦ violatingTrajectory s i) t →
      violatingTrajectory t i < linearUpperG t i →
      deriv (fun s ↦ violatingTrajectory s i) t ≤
        -zachrissonHamiltonian zeroGameQ zeroGameH 1 t i (violatingTrajectory t)) := by
  refine ⟨fun _ ↦ by norm_num [violatingTrajectory, linearUpperG], fun t ht _ _ hlt ↦ ?_⟩
  exfalso
  simp only [violatingTrajectory, linearUpperG, min_eq_left ht.2.le, max_eq_right ht.1.le] at hlt
  linarith [ht.2]

/-- **Counterexample 2 (`README.md#formalization-notes` §2)**: Without condition `(Z2)` (`φ ≤ g`),
Proposition 4.1
(`prop:u_stable`) fails: for `(zeroGameQ, linearUpperG, zeroGameH)` and `violatingTrajectory`
(which satisfies `(Z1)` and `(Z3)`), the contact stopping time `τ̂_{φ, 0}` equals `1` identically,
giving expected payoff `2 > 1 = φ(0, 0)`. -/
theorem proposition_u_stable_fails_without_Z2 :
    let u_hat := firstSuboptimalStrategy zeroGameQ zeroGameH 1 violatingTrajectory
    let v_zero : Set.Icc (0 : ℝ) 1 → BenchmarkState → BenchmarkControl :=
      fun _ _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let P := generatedProb zeroGameQ linearUpperG zeroGameH (1 : ℝ) (0 : ℝ) le_rfl zero_le_one
      linearUpperGame_isMarkovGameData u_hat v_zero 0
    IsGeneratedProbability zeroGameQ 1 0 zero_le_one
      (memoryOfFeedback u_hat le_rfl) (memoryOfFeedback v_zero le_rfl) 0 P ∧
    violatingTrajectory 0 0 <
      ∫ ω, gamePayoffProcess linearUpperG zeroGameH
        (memoryOfFeedback u_hat le_rfl) (memoryOfFeedback v_zero le_rfl) zero_le_one
        (contactStoppingTime violatingTrajectory linearUpperG zero_le_one ω) ω ∂P := by
  intro u_hat v_zero P
  have hu_cont : ∀ i, ContinuousOn (fun t ↦ violatingTrajectory t i) (Set.Icc 0 1) :=
    fun i ↦ by simpa [Set.uIcc_of_le zero_le_one] using
      (violatingTrajectory_ac_and_const.1 i).continuousOn
  have hu_fb : IsFeedbackStrategy BenchmarkState BenchmarkControl 1 u_hat :=
    isFeedbackStrategy_firstSuboptimalStrategy linearUpperGame_isMarkovGameData hu_cont
  have hv_fb : IsFeedbackStrategy BenchmarkState BenchmarkControl 1 v_zero :=
    fun _ ↦ measurable_const
  have hP : IsGeneratedProbability zeroGameQ 1 0 zero_le_one
      (memoryOfFeedback u_hat le_rfl) (memoryOfFeedback v_zero le_rfl) 0 P :=
    isGeneratedProbability_generatedProb (T := 1) (t₀ := 0) le_rfl zero_le_one
      linearUpperGame_isMarkovGameData hu_fb hv_fb 0
  refine ⟨hP, ?_⟩
  have hτ_eq (ω : CadlagPath BenchmarkState 1 0) :
      (contactStoppingTime violatingTrajectory linearUpperG zero_le_one ω).1 = 1 := by
    have hatt := contactStoppingTime_attained (T := 1) (t₀ := 0) le_rfl zero_le_one
      violatingTrajectory_satisfies_Z1_Z3.1 hu_cont
      linearUpperGame_isMarkovGameData.continuousOn_g ω
    set τ := contactStoppingTime violatingTrajectory linearUpperG zero_le_one ω
    simp only [violatingTrajectory, linearUpperG, min_eq_left τ.2.2, max_eq_right τ.2.1] at hatt
    linarith
  have hpay (ω : CadlagPath BenchmarkState 1 0) :
      gamePayoffProcess linearUpperG zeroGameH
        (memoryOfFeedback u_hat le_rfl) (memoryOfFeedback v_zero le_rfl) zero_le_one
        (contactStoppingTime violatingTrajectory linearUpperG zero_le_one ω) ω = 2 := by
    rw [gamePayoffProcess_apply, hτ_eq ω]
    simp [linearUpperG, zeroGameH]
  let _ : IsProbabilityMeasure P := hP.1
  simp_rw [hpay]
  rw [integral_const, probReal_univ, one_smul]
  norm_num [violatingTrajectory]

end CounterexampleProp41WithoutZ2

end Papers.arxiv_2208_03701
