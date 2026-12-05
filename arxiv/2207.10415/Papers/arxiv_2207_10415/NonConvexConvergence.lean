module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.KeepingDistance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Non-Convex Convergence Analysis of Log-Barrier SGD

This module formalizes Section 4.2 (`\label{stopping}`, `\label{thm:non-convex}`,
`\label{eq:0.0}`, `\label{eq:T_k}`, `\label{eq:sigma_bounds1}`) of `arXiv:2207.10415`
(`ExtendedLogBarriers.tex`):
the argmin iterate selector `minNormGradIdx`, one-step non-convex log-barrier descent without
dividing by `‖g‖`, deterministic `O(η⁻³)` iteration complexity and `η`-KKT guarantees, the
repaired `3m + 2` variance/bias bounds yielding `O(η⁻⁴)` mini-batch size and `O(η⁻⁷)` total
oracle call complexity, high-probability convergence bounds, and a concrete `Fin 2` non-convex
witness.

## Main declarations

- `minNormGradIdx`, `minNormGradIdx_lt`, `norm_minNormGradIdx_le`: argmin iterate index selector
  on `Finset.range T`.
- `logBarrier_step_descent_nonconvex_le`, `logBarrier_step_descent_const_le`: one-step non-convex
  descent inequality (`eq:0.0`) valid even when `g = 0`, and `(3 / 32) * C * η ^ 3` progress
  bound.
- `nonconvex_convergence_of_good`, `nonconvex_minNormGradIdx_epsKKT_of_good`: deterministic
  non-convex convergence and `η`-KKT output guarantee (`thm:non-convex`).
- `delta_norm_le_quarter_eta_of_bounds`, `batchSizeNonConvex`, `batchSizeNonConvex_def`,
  `batchSizeNonConvex_apply`, `batchSizeNonConvex_pos`, `batchSizeNonConvex_radVal_le`,
  `batchSizeNonConvex_radGrad₀_le`, `batchSizeNonConvex_radGrad_le`,
  `batchSizeNonConvex_radBounds`, `batchSizeNonConvex_le`, `nonconvex_sample_complexity_le`:
  repaired `3m + 2` noise tolerances (`eq:sigma_bounds1`), `O(η⁻⁴)` batch size, and `O(η⁻⁷)` total
  sample complexity.
- `probReal_oracle_goodStep_of_batchSizeNonConvex`, `probReal_nonConvex_convergence_ge`:
  high-probability single-step and trajectory non-convex convergence guarantees.
- `exists_nonconvex_convergence_fin2_witness`: concrete `Fin 2` non-convex adaptive trajectory
  witness under standard Lean axioms.

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{stopping}`, L526–528): `minNormGradIdx`, `minNormGradIdx_lt`,
  `norm_minNormGradIdx_le`.
- `ExtendedLogBarriers.tex` (`\label{thm:non-convex}`, `\label{eq:0.0}`, `\label{eq:T_k}`,
  L557–655): `logBarrier_step_descent_nonconvex_le`, `nonconvex_convergence_of_good`,
  `probReal_nonConvex_convergence_ge`.
- `ExtendedLogBarriers.tex` (`\label{eq:sigma_bounds1}`, L626–632):
  `delta_norm_le_quarter_eta_of_bounds`, `batchSizeNonConvex`, `nonconvex_sample_complexity_le`.

## Formalization notes

- In `ExtendedLogBarriers.tex` (`eq:0.0`, L589), dividing by `‖g_t‖` is ill-defined when
  `g_t = 0`; `logBarrier_step_descent_nonconvex_le` avoids division by `‖g‖` while preserving the
  full progress inequality.
- In `ExtendedLogBarriers.tex` (`eq:sigma_bounds1`, L626–632), the `2m + 1` union-bound factor,
  dimension factor `d` in the Euclidean gradient radius, and `Lmax + K / 4` slack gradient term
  inherited from repaired Lemma 1 are incorporated in `batchSizeNonConvex` and
  `probReal_oracle_goodStep_of_batchSizeNonConvex`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

/-! ### 1. Argmin Iterate Selector (`stopping`) -/

section ArgminHelper

/-- Index `t < T` minimizing `‖g t‖` (`0` when `T = 0`), representing
`\hat t = \arg\min_{t < T} ‖g_t‖`. -/
noncomputable def minNormGradIdx {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℕ :=
  if hT : 0 < T then
    Classical.choose ((Finset.range T).exists_min_image (fun t ↦ ‖g t‖)
      (Finset.nonempty_range_iff.mpr hT.ne'))
  else 0

/-- Definitional unfolding of `minNormGradIdx`. -/
theorem minNormGradIdx_def {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    minNormGradIdx g T =
      if hT : 0 < T then
        Classical.choose ((Finset.range T).exists_min_image (fun t ↦ ‖g t‖)
          (Finset.nonempty_range_iff.mpr hT.ne'))
      else 0 := rfl

@[simp, grind =]
theorem minNormGradIdx_zero {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    minNormGradIdx g 0 = 0 := by
  simp [minNormGradIdx_def]

/-- Range bound `minNormGradIdx g T < T` whenever `0 < T`. -/
theorem minNormGradIdx_lt {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 0 < T) :
    minNormGradIdx g T < T := by
  rw [minNormGradIdx_def]; split_ifs
  exact Finset.mem_range.mp (Classical.choose_spec
    ((Finset.range T).exists_min_image (fun t ↦ ‖g t‖)
      (Finset.nonempty_range_iff.mpr hT.ne'))).1

/-- Optimality of `minNormGradIdx`: `‖g (minNormGradIdx g T)‖ ≤ ‖g t‖` for all `t < T`. -/
theorem norm_minNormGradIdx_le {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d)) {T t : ℕ}
    (ht : t < T) : ‖g (minNormGradIdx g T)‖ ≤ ‖g t‖ := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t) ht
  rw [minNormGradIdx_def]; split_ifs
  exact (Classical.choose_spec
    ((Finset.range T).exists_min_image (fun s ↦ ‖g s‖)
      (Finset.nonempty_range_iff.mpr hT.ne'))).2 t (Finset.mem_range.mpr ht)

end ArgminHelper

/-! ### 2. One-Step Non-Convex Descent (`eq:0.0`) -/

section NonConvexOneStep

/-- **One-step non-convex log-barrier descent (`eq:0.0`)**, proved without dividing by `‖g‖` so it
remains valid even when `g = 0`. -/
theorem logBarrier_step_descent_nonconvex_le {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η γ : ℝ} {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 < η) (hγ : 0 ≤ γ)
    (hγ_m2 : γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
      (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    γ * ‖g‖ * (‖g‖ / 2 - ‖g - P.logBarrierGrad η x‖) ≤
      P.logBarrier η x - P.logBarrier η (x - γ • g) := by
  set m2 := localSmoothConst η M₀ M (fun i ↦ -P.con i x) (fun i ↦ dirProj (∇ (P.con i) x) g)
  have hdesc := logBarrier_descent_le hx hcon_cont hls hη.le hγ hstep
  have hm2_pos : 0 < m2 :=
    localSmoothConst_pos hls.2.1 hη.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hx i))
  have hm2_γ : m2 * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ_m2 hm2_pos.le).trans_eq (mul_inv_cancel₀ hm2_pos.ne')
  have hquad_le : (m2 / 2) * γ ^ 2 * ‖g‖ ^ 2 ≤ (γ / 2) * ‖g‖ ^ 2 := by
    calc (m2 / 2) * γ ^ 2 * ‖g‖ ^ 2 = (m2 * γ) * ((γ / 2) * ‖g‖ ^ 2) := by ring
      _ ≤ 1 * ((γ / 2) * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_right hm2_γ (by positivity)
      _ = (γ / 2) * ‖g‖ ^ 2 := one_mul _
  have hinner_split :
      ⟪P.logBarrierGrad η x, g⟫_ℝ = ‖g‖ ^ 2 - ⟪g - P.logBarrierGrad η x, g⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]; congr 1; abel
  have hcs : ⟪g - P.logBarrierGrad η x, g⟫_ℝ ≤ ‖g - P.logBarrierGrad η x‖ * ‖g‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hmul_inner := mul_le_mul_of_nonneg_left (show ‖g‖ ^ 2 - ‖g - P.logBarrierGrad η x‖ * ‖g‖ ≤
    ⟪P.logBarrierGrad η x, g⟫_ℝ by linarith) hγ
  have hid : γ * ‖g‖ * (‖g‖ / 2 - ‖g - P.logBarrierGrad η x‖) =
      γ * (‖g‖ ^ 2 - ‖g - P.logBarrierGrad η x‖ * ‖g‖) - (γ / 2) * ‖g‖ ^ 2 := by ring
  linarith

/-- Constant-step non-convex log-barrier descent: when `0 ≤ C`, `C * η ≤ γ`,
`‖g - P.logBarrierGrad η x‖ ≤ η / 4`, and `3 * η / 4 ≤ ‖g‖`, the barrier decreases by at least
`(3 / 32) * C * η ^ 3`. -/
theorem logBarrier_step_descent_const_le {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η C γ : ℝ} {L M : Fin m → ℝ} {x g : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hη : 0 < η) (hC : 0 ≤ C)
    (hγ_low : C * η ≤ γ)
    (hγ_m2 : γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
      (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i))
    (hdelta : ‖g - P.logBarrierGrad η x‖ ≤ η / 4) (hg : 3 * η / 4 ≤ ‖g‖) :
    (3 / 32 : ℝ) * C * η ^ 3 ≤ P.logBarrier η x - P.logBarrier η (x - γ • g) := by
  have hγ : 0 ≤ γ := le_trans (mul_nonneg hC hη.le) hγ_low
  have hstep_desc := logBarrier_step_descent_nonconvex_le hx hcon_cont hls hη hγ hγ_m2 hstep
  have hmul1 : (3 * η / 4) * (η / 8) ≤ ‖g‖ * (‖g‖ / 2 - ‖g - P.logBarrierGrad η x‖) :=
    mul_le_mul hg (by linarith) (by positivity) (norm_nonneg g)
  have hmul2 : (C * η) * ((3 * η / 4) * (η / 8)) ≤
      γ * (‖g‖ * (‖g‖ / 2 - ‖g - P.logBarrierGrad η x‖)) :=
    mul_le_mul hγ_low hmul1 (by positivity) hγ
  have heq : (3 / 32 : ℝ) * C * η ^ 3 = (C * η) * ((3 * η / 4) * (η / 8)) := by ring
  linarith [hmul2, hstep_desc, heq]

end NonConvexOneStep

/-! ### 3. Deterministic Non-Convex Convergence (`thm:non-convex`) -/

section DeterministicNonConvex

/-- **Deterministic non-convex convergence (`thm:non-convex`)**: under `C * η ≤ γ t`,
`‖g t - ∇ B_η(x t)‖ ≤ η / 4`, lower bound `BStar ≤ P.logBarrier η (x t)`, and horizon
`11 * (P.logBarrier η (x 0) - BStar) / (C * η ^ 3) ≤ T` (`0 < T`), the stopping criterion
`‖g tStop‖ ≤ 3 * η / 4` is triggered at some `tStop < T`, and every argmin iterate `tHat < T`
yields an `η`-KKT point with `‖∇ B_η(x tHat)‖ ≤ η`. -/
theorem nonconvex_convergence_of_good {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η C BStar : ℝ} {L M : Fin m → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ} {T : ℕ}
    (hT_pos : 0 < T) (hη : 0 < η) (hC : 0 < C)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet)
    (hx_step : ∀ t < T, x (t + 1) = x t - γ t • g t)
    (hγ_low : ∀ t < T, C * η ≤ γ t)
    (hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹)
    (hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i))
    (hdelta : ∀ t < T, ‖g t - P.logBarrierGrad η (x t)‖ ≤ η / 4)
    (hB_low : ∀ t ≤ T, BStar ≤ P.logBarrier η (x t))
    (hT : 11 * (P.logBarrier η (x 0) - BStar) / (C * η ^ 3) ≤ (T : ℝ)) :
    (∃ tStop < T, ‖g tStop‖ ≤ 3 * η / 4) ∧
      ∀ tHat < T, (∀ t < T, ‖g tHat‖ ≤ ‖g t‖) →
        ‖P.logBarrierGrad η (x tHat)‖ ≤ η ∧
          P.IsEpsKKTPoint η (x tHat) (fun i ↦ η / (-P.con i (x tHat))) := by
  have hex_stop : ∃ tStop < T, ‖g tStop‖ ≤ 3 * η / 4 := by
    by_contra hno
    push Not at hno
    have hdesc_term : ∀ t ∈ Finset.range T,
        (3 / 32 : ℝ) * C * η ^ 3 ≤ P.logBarrier η (x t) - P.logBarrier η (x (t + 1)) := by
      intro t ht; have ht_lt := Finset.mem_range.mp ht; rw [hx_step t ht_lt]
      exact logBarrier_step_descent_const_le (hx t ht_lt.le) hcon_cont hls hη hC.le
        (hγ_low t ht_lt) (hγ_m2 t ht_lt) (hstep t ht_lt) (hdelta t ht_lt) (hno t ht_lt).le
    have hsum_le : (T : ℝ) * ((3 / 32 : ℝ) * C * η ^ 3) ≤ P.logBarrier η (x 0) - BStar := by
      calc (T : ℝ) * ((3 / 32 : ℝ) * C * η ^ 3)
          = ∑ _t ∈ Finset.range T, ((3 / 32 : ℝ) * C * η ^ 3) := by simp
        _ ≤ ∑ t ∈ Finset.range T, (P.logBarrier η (x t) - P.logBarrier η (x (t + 1))) :=
            Finset.sum_le_sum hdesc_term
        _ = P.logBarrier η (x 0) - P.logBarrier η (x T) :=
            Finset.sum_range_sub' (fun t ↦ P.logBarrier η (x t)) T
        _ ≤ P.logBarrier η (x 0) - BStar := by linarith [hB_low T le_rfl]
    have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hpos : 0 < (T : ℝ) * ((3 / 32 : ℝ) * C * η ^ 3) := by positivity
    have hΔB : 0 < P.logBarrier η (x 0) - BStar := lt_of_lt_of_le hpos hsum_le
    have hmul_T : 11 * (P.logBarrier η (x 0) - BStar) ≤ (T : ℝ) * (C * η ^ 3) :=
      (div_le_iff₀ (by positivity : 0 < C * η ^ 3)).mp hT
    linarith
  refine ⟨hex_stop, fun tHat htHat_lt htHat_min ↦ ?_⟩
  obtain ⟨tStop, htStop_lt, htStop_norm⟩ := hex_stop
  have hgrad_le : ‖P.logBarrierGrad η (x tHat)‖ ≤ η := by
    have htri : ‖P.logBarrierGrad η (x tHat)‖ ≤
        ‖g tHat‖ + ‖g tHat - P.logBarrierGrad η (x tHat)‖ := by
      calc ‖P.logBarrierGrad η (x tHat)‖
          = ‖g tHat - (g tHat - P.logBarrierGrad η (x tHat))‖ := by congr 1; abel
        _ ≤ ‖g tHat‖ + ‖g tHat - P.logBarrierGrad η (x tHat)‖ := norm_sub_le _ _
    linarith [htHat_min tStop htStop_lt, htStop_norm, hdelta tHat htHat_lt]
  exact ⟨hgrad_le,
    P.isEpsKKTPoint_of_norm_logBarrierGrad_le hη (hx tHat htHat_lt.le) hgrad_le⟩

/-- Specialization of `nonconvex_convergence_of_good` to `tHat = minNormGradIdx g T`. -/
theorem nonconvex_minNormGradIdx_epsKKT_of_good {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η C BStar : ℝ} {L M : Fin m → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ} {T : ℕ}
    (hT_pos : 0 < T) (hη : 0 < η) (hC : 0 < C)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet)
    (hx_step : ∀ t < T, x (t + 1) = x t - γ t • g t)
    (hγ_low : ∀ t < T, C * η ≤ γ t)
    (hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹)
    (hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i))
    (hdelta : ∀ t < T, ‖g t - P.logBarrierGrad η (x t)‖ ≤ η / 4)
    (hB_low : ∀ t ≤ T, BStar ≤ P.logBarrier η (x t))
    (hT : 11 * (P.logBarrier η (x 0) - BStar) / (C * η ^ 3) ≤ (T : ℝ)) :
    minNormGradIdx g T < T ∧
      ‖P.logBarrierGrad η (x (minNormGradIdx g T))‖ ≤ η ∧
      P.IsEpsKKTPoint η (x (minNormGradIdx g T))
        (fun i ↦ η / (-P.con i (x (minNormGradIdx g T)))) := by
  have hlt := minNormGradIdx_lt g hT_pos
  have hconv := (nonconvex_convergence_of_good hT_pos hη hC hcon_cont hls hx hx_step hγ_low hγ_m2
    hstep hdelta hB_low hT).2 (minNormGradIdx g T) hlt (fun _ ht ↦ norm_minNormGradIdx_le g ht)
  exact ⟨hlt, hconv.1, hconv.2⟩

end DeterministicNonConvex

/-! ### 4. `3m + 2` Noise Bounds (`eq:sigma_bounds1`) and `O(η⁻⁷)` Sample Complexity -/

section NonConvexComplexity

/-- Repaired `3m + 2` algebraic noise bound (`eq:sigma_bounds1`): achieves
`‖g - ∇ B_η(x)‖ ≤ η / 4`. -/
theorem delta_norm_le_quarter_eta_of_bounds {d m : ℕ} {P : BarrierProgram d m}
    {η cLo b₀ radGrad₀ : ℝ} {L barAlpha bCon radGrad radVal : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hcLo : 0 < cLo)
    (hcon_ge : ∀ i, 2 * cLo ≤ -P.con i x) (hbar_ge : ∀ i, cLo ≤ barAlpha i)
    (hL_pos : ∀ i, 0 < L i)
    (hb₀ : b₀ ≤ η / (4 * (3 * (m : ℝ) + 2)))
    (hrad₀ : radGrad₀ ≤ η / (4 * (3 * (m : ℝ) + 2)))
    (hbCon : ∀ i, bCon i ≤ cLo / (4 * (3 * (m : ℝ) + 2)))
    (hradCon : ∀ i, radGrad i ≤ cLo / (4 * (3 * (m : ℝ) + 2)))
    (hradVal : ∀ i, radVal i ≤ 2 * cLo ^ 2 / (4 * (3 * (m : ℝ) + 2) * L i)) :
    (b₀ + radGrad₀) + ∑ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) +
        ∑ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤
      η / 4 := by
  let u : ℝ := η / (4 * (3 * (m : ℝ) + 2))
  have hu_pos : 0 < u := by positivity
  have h1 : b₀ + radGrad₀ ≤ 2 * u := by linarith
  have h2_term : ∀ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) ≤ 2 * u := fun i ↦ by
    have hbar_pos : 0 < barAlpha i := lt_of_lt_of_le hcLo (hbar_ge i)
    have hsum_le : bCon i + radGrad i ≤ 2 * (cLo / (4 * (3 * (m : ℝ) + 2))) := by
      linarith [hbCon i, hradCon i]
    have hinv : η / barAlpha i ≤ η / cLo := div_le_div_of_nonneg_left hη.le hcLo (hbar_ge i)
    calc (η / barAlpha i) * (bCon i + radGrad i)
        ≤ (η / barAlpha i) * (2 * (cLo / (4 * (3 * (m : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hη.le hbar_pos.le)
      _ ≤ (η / cLo) * (2 * (cLo / (4 * (3 * (m : ℝ) + 2)))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = 2 * u := by dsimp [u]; field_simp [hcLo.ne']
  have h3_term : ∀ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤ u :=
    fun i ↦ by
      have hα_pos : 0 < -P.con i x := lt_of_lt_of_le (by positivity) (hcon_ge i)
      have hbar_pos : 0 < barAlpha i := lt_of_lt_of_le hcLo (hbar_ge i)
      have hden_ge : 2 * cLo ^ 2 ≤ (-P.con i x) * barAlpha i := by
        have h := mul_le_mul (hcon_ge i) (hbar_ge i) hcLo.le (by positivity); linarith [sq cLo]
      have hnum_le :
          η * L i * radVal i ≤ η * L i * (2 * cLo ^ 2 / (4 * (3 * (m : ℝ) + 2) * L i)) :=
        mul_le_mul_of_nonneg_left (hradVal i) (mul_nonneg hη.le (hL_pos i).le)
      have hnum_eq : η * L i * (2 * cLo ^ 2 / (4 * (3 * (m : ℝ) + 2) * L i)) =
          (2 * η * cLo ^ 2) / (4 * (3 * (m : ℝ) + 2)) := by field_simp [(hL_pos i).ne']
      calc η * L i * radVal i / ((-P.con i x) * barAlpha i)
          ≤ ((2 * η * cLo ^ 2) / (4 * (3 * (m : ℝ) + 2))) / ((-P.con i x) * barAlpha i) :=
            div_le_div_of_nonneg_right (hnum_le.trans_eq hnum_eq) (mul_pos hα_pos hbar_pos).le
        _ ≤ ((2 * η * cLo ^ 2) / (4 * (3 * (m : ℝ) + 2))) / (2 * cLo ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = u := by dsimp [u]; field_simp [hcLo.ne']
  have h2 : ∑ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) ≤ (m : ℝ) * (2 * u) :=
    (Finset.sum_le_sum fun i _ ↦ h2_term i).trans_eq (by simp)
  have h3 : ∑ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤ (m : ℝ) * u :=
    (Finset.sum_le_sum fun i _ ↦ h3_term i).trans_eq (by simp)
  have htot : 2 * u + (m : ℝ) * (2 * u) + (m : ℝ) * u = (3 * (m : ℝ) + 2) * u := by ring
  have hcalc : (3 * (m : ℝ) + 2) * u = η / 4 := by
    dsimp [u]; field_simp [show (3 * (m : ℝ) + 2) ≠ 0 by positivity]
  linarith

/-- Per-iteration mini-batch sample size `n = O(η⁻⁴)` required by `thm:non-convex` and
`lemma:keeping_distance`. -/
noncomputable def batchSizeNonConvex (m d : ℕ) (c η Lmax K σValMax σGradMax δ : ℝ) : ℕ :=
  let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
  let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
  let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
  let nGrad := 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
  Nat.ceil (max 1 (max nVal nGrad))

/-- Definitional unfolding of `batchSizeNonConvex`. -/
theorem batchSizeNonConvex_def (m d : ℕ) (c η Lmax K σValMax σGradMax : ℝ) :
    batchSizeNonConvex m d c η Lmax K σValMax σGradMax = fun δ ↦
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
      let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
      let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
      let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
      let nGrad :=
        8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- Pointwise evaluation of `batchSizeNonConvex`. -/
@[simp, grind =]
theorem batchSizeNonConvex_apply (m d : ℕ) (c η Lmax K σValMax σGradMax δ : ℝ) :
    batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ =
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
      let epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
      let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
      let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
      let nGrad :=
        8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- `batchSizeNonConvex` is always strictly positive (`≥ 1`). -/
theorem batchSizeNonConvex_pos (m d : ℕ) (c η Lmax K σValMax σGradMax δ : ℝ) :
    0 < batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ := by
  rw [batchSizeNonConvex_apply, Nat.ceil_pos]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Value concentration radius bound implied by `batchSizeNonConvex ≤ n`. -/
theorem batchSizeNonConvex_radVal_le {m d n : ℕ}
    (c η Lmax K σValMax σGradMax δ cVal : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hcVal : cVal ≤ σValMax ^ 2)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ ≤ n) :
    √(2 * (cVal / n) * Real.log (2 / δ)) ≤
      min (min ((c * η) / 2) (2 * c ^ 2 * η))
        (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4))) := by
  set epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
  set epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  set epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
  set nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
  set nGrad := 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
  have hn_pos : 0 < n :=
    lt_of_lt_of_le (batchSizeNonConvex_pos m d c η Lmax K σValMax σGradMax δ) hn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have heV_pos : 0 < epsVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hnVal_le : nVal ≤ (n : ℝ) := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn)))
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  rw [← Real.sqrt_sq heV_pos.le]
  refine Real.sqrt_le_sqrt ?_
  calc 2 * (cVal / n) * Real.log (2 / δ)
      ≤ 2 * (σValMax ^ 2 / n) * Real.log (2 / δ) := by gcongr
    _ = (2 * σValMax ^ 2 * Real.log (2 / δ)) / n := by ring
    _ ≤ epsVal ^ 2 := by
        rw [div_le_iff₀ hn_r]
        have h1 := (div_le_iff₀ (sq_pos_of_pos heV_pos)).mp hnVal_le
        linarith

private theorem batchSizeNonConvex_radGrad_min_le {m d n : ℕ}
    (c η Lmax K σValMax σGradMax δ cGrad : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcGrad : cGrad ≤ σGradMax ^ 2)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ ≤ n) :
    √(8 * (cGrad / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
      min (min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4))
        (min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))) := by
  set epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
  set epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  set epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
  set nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
  set nGrad := 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
  have hn_pos : 0 < n :=
    lt_of_lt_of_le (batchSizeNonConvex_pos m d c η Lmax K σValMax σGradMax δ) hn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have heG₀_pos : 0 < epsGrad₀ := lt_min (by positivity) (by positivity)
  have heG_pos : 0 < epsGrad := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heG_min_pos : 0 < min epsGrad₀ epsGrad := lt_min heG₀_pos heG_pos
  have hnGrad_le : nGrad ≤ (n : ℝ) := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn)))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  rw [← Real.sqrt_sq heG_min_pos.le]
  refine Real.sqrt_le_sqrt ?_
  calc 8 * (cGrad / n) * (d * Real.log 5 + Real.log (1 / δ))
      ≤ 8 * (σGradMax ^ 2 / n) * (d * Real.log 5 + Real.log (1 / δ)) := by gcongr
    _ = (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ))) / n := by ring
    _ ≤ (min epsGrad₀ epsGrad) ^ 2 := by
        rw [div_le_iff₀ hn_r]
        have h1 := (div_le_iff₀ (sq_pos_of_pos heG_min_pos)).mp hnGrad_le
        linarith

/-- Objective gradient concentration radius bound implied by `batchSizeNonConvex ≤ n`. -/
theorem batchSizeNonConvex_radGrad₀_le {m d n : ℕ}
    (c η Lmax K σValMax σGradMax δ cGrad₀ : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcGrad₀ : cGrad₀ ≤ σGradMax ^ 2)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ ≤ n) :
    √(8 * (cGrad₀ / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
      min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4) :=
  (batchSizeNonConvex_radGrad_min_le c η Lmax K σValMax σGradMax δ cGrad₀ hc hη hK hδ0 hδ1
    hcGrad₀ hn).trans (min_le_left _ _)

/-- Constraint gradient concentration radius bound implied by `batchSizeNonConvex ≤ n`. -/
theorem batchSizeNonConvex_radGrad_le {m d n : ℕ}
    (c η Lmax K σValMax σGradMax δ cGrad : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcGrad : cGrad ≤ σGradMax ^ 2)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ ≤ n) :
    √(8 * (cGrad / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
      min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)) :=
  (batchSizeNonConvex_radGrad_min_le c η Lmax K σValMax σGradMax δ cGrad hc hη hK hδ0 hδ1
    hcGrad hn).trans (min_le_right _ _)

/-- Bundled concentration radius bounds implied by `batchSizeNonConvex ≤ n`. -/
theorem batchSizeNonConvex_radBounds {m d n : ℕ}
    (c η Lmax K σValMax σGradMax δ cVal cGrad₀ cGrad : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcVal : cVal ≤ σValMax ^ 2) (hcGrad₀ : cGrad₀ ≤ σGradMax ^ 2) (hcGrad : cGrad ≤ σGradMax ^ 2)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ ≤ n) :
    √(2 * (cVal / n) * Real.log (2 / δ)) ≤
        min (min ((c * η) / 2) (2 * c ^ 2 * η))
          (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4))) ∧
      √(8 * (cGrad₀ / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
        min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4) ∧
      √(8 * (cGrad / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
        min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)) :=
  ⟨batchSizeNonConvex_radVal_le c η Lmax K σValMax σGradMax δ cVal hc hη hLmax hK hδ0 hδ1
      hcVal hn,
    batchSizeNonConvex_radGrad₀_le c η Lmax K σValMax σGradMax δ cGrad₀ hc hη hK hδ0 hδ1
      hcGrad₀ hn,
    batchSizeNonConvex_radGrad_le c η Lmax K σValMax σGradMax δ cGrad hc hη hK hδ0 hδ1
      hcGrad hn⟩

/-- `O(η⁻⁴)` upper bound on `batchSizeNonConvex` for `η ∈ (0, η₀]`. -/
theorem batchSizeNonConvex_le (m d : ℕ) (c η η₀ Lmax K σValMax σGradMax δ : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch := 2 * max (η₀ ^ 4)
      (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2))
    (batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ : ℝ) ≤ Cbatch / η ^ 4 := by
  intro kVal kGrad Cbatch
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hkV_pos : 0 < kVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hkG_pos : 0 < kGrad :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
  set epsGrad₀ := min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4)
  set epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
  have heV_ge : kVal * η ^ 2 ≤ epsVal := by
    refine le_min (le_min ?_ ?_) ?_
    · calc kVal * η ^ 2 ≤ (c / (2 * η₀)) * η ^ 2 :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (sq_nonneg _)
        _ ≤ (c / (2 * η₀)) * (η * η₀) := by gcongr; nlinarith
        _ = (c * η) / 2 := by field_simp [hη₀_pos.ne']
    · calc kVal * η ^ 2 ≤ (2 * c ^ 2 / η₀) * η ^ 2 :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (sq_nonneg _)
        _ ≤ (2 * c ^ 2 / η₀) * (η * η₀) := by gcongr; nlinarith
        _ = 2 * c ^ 2 * η := by field_simp [hη₀_pos.ne']
    · calc kVal * η ^ 2
          ≤ (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4))) * η ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = 2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)) := by ring
  have heG_ge : kGrad * η ≤ min epsGrad₀ epsGrad := by
    refine le_min (le_min ?_ ?_) (le_min ?_ (le_min ?_ ?_))
    · exact (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _)) hη.le).trans_eq (by ring)
    · calc kGrad * η ≤ (K / (4 * η₀)) * η :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hη.le
        _ ≤ (K / (4 * η₀)) * η₀ := by gcongr
        _ = K / 4 := by field_simp [hη₀_pos.ne']
    · exact (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) hη.le).trans_eq (by ring)
    · calc kGrad * η ≤ (c * K / η₀) * η := mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hη.le
        _ ≤ (c * K / η₀) * η₀ := by gcongr
        _ = c * K := by field_simp [hη₀_pos.ne']
    · calc kGrad * η ≤ (K / (8 * η₀)) * η := mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hη.le
        _ ≤ (K / (8 * η₀)) * η₀ := by gcongr
        _ = K / 8 := by field_simp [hη₀_pos.ne']
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hnVal_le : 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2 ≤
      (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2) / η ^ 4 := by
    have hinv : (epsVal ^ 2)⁻¹ ≤ (kVal ^ 2 * η ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) ((show kVal ^ 2 * η ^ 4 = (kVal * η ^ 2) ^ 2 by ring).symm ▸
        pow_le_pow_left₀ (by positivity) heV_ge 2)
    calc 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
        = (2 * σValMax ^ 2 * Real.log (2 / δ)) * (epsVal ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * σValMax ^ 2 * Real.log (2 / δ)) * (kVal ^ 2 * η ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2) / η ^ 4 := by ring
  have hnGrad_le : 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) /
        (min epsGrad₀ epsGrad) ^ 2 ≤
      (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2) / η ^ 4 := by
    have hinv : ((min epsGrad₀ epsGrad) ^ 2)⁻¹ ≤ (kGrad ^ 2 * η ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) ((show kGrad ^ 2 * η ^ 2 = (kGrad * η) ^ 2 by ring).symm ▸
        pow_le_pow_left₀ (by positivity) heG_ge 2)
    have hη_sq : η ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hη.le hη₀ 2
    calc 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
        = (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ))) *
            ((min epsGrad₀ epsGrad) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ))) * (kGrad ^ 2 * η ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η ^ 2 / kGrad ^ 2) /
            η ^ 4 := by field_simp [hη.ne']
      _ ≤ (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2) /
            η ^ 4 := by gcongr
  have h1_le : (1 : ℝ) ≤ η₀ ^ 4 / η ^ 4 :=
    (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hη.le hη₀ 4)
  set A := max (1 : ℝ) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2)
    (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2))
  have hA_ge : 1 ≤ A := le_max_left _ _
  have hA_le : A ≤ Cbatch / (2 * η ^ 4) := by
    have hcb : Cbatch / (2 * η ^ 4) =
        max (η₀ ^ 4) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
          (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2)) /
          η ^ 4 := by
      dsimp only [Cbatch]; ring
    rw [hcb]
    refine max_le (h1_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      (max_le (hnVal_le.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
        (hnGrad_le.trans (div_le_div_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))))
  have hceil_lt : (batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ : ℝ) < A + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hdouble : 2 * (Cbatch / (2 * η ^ 4)) = Cbatch / η ^ 4 := by ring
  linarith

/-- Total `O(η⁻⁷)` first-order oracle sample complexity `T * n ≤ O(η⁻⁷)` for `η ∈ (0, η₀]`
when `T ≤ 1 + 11 * ΔB / (gammaLowerConst m c K Mmax η * η ^ 3)` and `0 ≤ ΔB`. -/
theorem nonconvex_sample_complexity_le (m d T : ℕ)
    (c η η₀ ΔB Lmax K Mmax σValMax σGradMax δ : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hΔB : 0 ≤ ΔB)
    (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + 11 * ΔB / (gammaLowerConst m c K Mmax η * η ^ 3)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch := 2 * max (η₀ ^ 4)
      (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2))
    (T : ℝ) * (batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ : ℝ) ≤
      ((η₀ ^ 3 + 11 * ΔB / C₀) * Cbatch) / η ^ 7 := by
  intro C₀ kVal kGrad Cbatch
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < C₀ := gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hC_ge : C₀ ≤ gammaLowerConst m c K Mmax η := by
    dsimp only [C₀]; rw [gammaLowerConst_apply, gammaLowerConst_apply]
    refine div_le_div_of_nonneg_left (by positivity)
      (lt_max_of_lt_left (by positivity)) (max_le_max (by gcongr) (by gcongr))
  have hT_le : (T : ℝ) ≤ (η₀ ^ 3 + 11 * ΔB / C₀) / η ^ 3 := by
    calc (T : ℝ) ≤ 1 + 11 * ΔB / (gammaLowerConst m c K Mmax η * η ^ 3) := hT
      _ ≤ η₀ ^ 3 / η ^ 3 + 11 * ΔB / (C₀ * η ^ 3) := by
          gcongr
          exact (one_le_div (pow_pos hη 3)).mpr (pow_le_pow_left₀ hη.le hη₀ 3)
      _ = (η₀ ^ 3 + 11 * ΔB / C₀) / η ^ 3 := by field_simp [hC₀_pos.ne', hη.ne']
  have hn_le := batchSizeNonConvex_le m d c η η₀ Lmax K σValMax σGradMax δ hc hη hη₀ hLmax hK
    hδ0 hδ1
  calc (T : ℝ) * (batchSizeNonConvex m d c η Lmax K σValMax σGradMax δ : ℝ)
      ≤ ((η₀ ^ 3 + 11 * ΔB / C₀) / η ^ 3) * (Cbatch / η ^ 4) :=
        mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)
    _ = ((η₀ ^ 3 + 11 * ΔB / C₀) * Cbatch) / η ^ 7 := by ring

end NonConvexComplexity

/-! ### 5. High-Probability Non-Convex Convergence (`thm:non-convex`) -/

section HighProbNonConvex

private lemma probReal_compl_biUnion_range_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ) (δStep : ℝ)
    (bad : ℕ → Set Ω) (good : Set Ω) (hsub : goodᶜ ⊆ ⋃ t ∈ Finset.range T, bad t)
    (hbad : ∀ t < T, μ.real (bad t) ≤ δStep) : 1 - (T : ℝ) * δStep ≤ μ.real good := by
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (good ∪ goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real good + μ.real goodᶜ := measureReal_union_le good goodᶜ
  have hbad_le : μ.real goodᶜ ≤ (T : ℝ) * δStep :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun t ht ↦ hbad t (Finset.mem_range.mp ht)).trans_eq
          (by simp [nsmul_eq_mul])))
  linarith

/-- Single-step stochastic oracle guarantee from `batchSizeNonConvex`: under mini-batch sampling
`batchMeasure μ n`, all 6 keeping-distance conditions plus `|thetaHat i| ≤ K` and
`‖g - P.logBarrierGrad η x‖ ≤ η / 4` hold simultaneously with probability
`≥ 1 - (m * δVal + (m + 1) * δGrad)`. -/
theorem probReal_oracle_goodStep_of_batchSizeNonConvex {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)}
    {c η L₀ M₀ Lmax K σValMax σGradMax b₀ δVal δGrad : ℝ}
    {L M : Fin m → ℝ} {bCon : Fin m → ℝ}
    {cVal : Fin m → ℝ≥0} {cGrad₀ : ℝ≥0} {cGrad : Fin m → ℝ≥0} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ K)
    (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x)
    (hval : ∀ i, ProbabilityTheory.HasSubgaussianMGF
      (fun ξ ↦ O.valCon i x ξ - P.con i x) (cVal i) μ)
    (hgrad₀ : ProbabilityTheory.IsSubgaussianVec
      (fun ξ ↦ O.gradObj x ξ - ∫ ξ', O.gradObj x ξ' ∂μ) cGrad₀ μ)
    (hgrad : ∀ i, ProbabilityTheory.IsSubgaussianVec
      (fun ξ ↦ O.gradCon i x ξ - ∫ ξ', O.gradCon i x ξ' ∂μ) (cGrad i) μ)
    (hcVal : ∀ i, (cVal i : ℝ) ≤ σValMax ^ 2) (hcGrad₀ : (cGrad₀ : ℝ) ≤ σGradMax ^ 2)
    (hcGrad : ∀ i, (cGrad i : ℝ) ≤ σGradMax ^ 2)
    (hb₀ : b₀ ≤ min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4))
    (hbCon : ∀ i, bCon i ≤ min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)))
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i)
    (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1) (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax σGradMax (min δVal δGrad) ≤ n) :
    let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal))
    let radGrad : Fin m → ℝ := fun i ↦
      √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
    1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (batchMeasure μ n).real {ω |
        let g₀ := batchAvgVec (O.gradObj x) n ω
        let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n ω
        let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n ω
        let g := oracleLBGradEst O η x n ω
        let alphaLow := fun i ↦ barAlpha i - radVal i
        let thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
        (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
        (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧
        ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
        (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
        (∀ i, |barAlpha i - (-P.con i x)| ≤
          min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
        (∀ i, |thetaHat i| ≤ K) ∧
        ‖g - P.logBarrierGrad η x‖ ≤ η / 4} := by
  intro radVal radGrad
  have hK : 0 < K := by linarith
  have hcη_pos : 0 < c * η := mul_pos hc hη
  have hn_pos : 0 < n :=
    lt_of_lt_of_le (batchSizeNonConvex_pos m d c η Lmax K σValMax σGradMax (min δVal δGrad)) hn
  let μn := batchMeasure μ n
  let radGrad₀ : ℝ := √(8 * ((cGrad₀ : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
  have hδm0 : 0 < min δVal δGrad := lt_min hδVal0 hδGrad0
  have hδm1 : min δVal δGrad ≤ 1 := (min_le_left _ _).trans hδVal1
  have hlog_val : Real.log (2 / δVal) ≤ Real.log (2 / min δVal δGrad) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_two hδm0 (min_le_left _ _))
  have hlog_grad : Real.log (1 / δGrad) ≤ Real.log (1 / min δVal δGrad) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_one hδm0 (min_le_right _ _))
  have hradV_le : ∀ i, radVal i ≤ min (min ((c * η) / 2) (2 * c ^ 2 * η))
      (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4))) := fun i ↦
    le_trans (Real.sqrt_le_sqrt (by gcongr)) (batchSizeNonConvex_radVal_le c η Lmax K σValMax
      σGradMax (min δVal δGrad) (cVal i : ℝ) hc hη hLmax hK hδm0 hδm1 (hcVal i) hn)
  have hradG₀_le : radGrad₀ ≤ min (η / (4 * (3 * (m : ℝ) + 2))) (K / 4) :=
    le_trans (Real.sqrt_le_sqrt (by gcongr)) (batchSizeNonConvex_radGrad₀_le c η Lmax K σValMax
      σGradMax (min δVal δGrad) (cGrad₀ : ℝ) hc hη hK hδm0 hδm1 hcGrad₀ hn)
  have hradG_le : ∀ i, radGrad i ≤
      min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8)) := fun i ↦
    le_trans (Real.sqrt_le_sqrt (by gcongr)) (batchSizeNonConvex_radGrad_le c η Lmax K σValMax
      σGradMax (min δVal δGrad) (cGrad i : ℝ) hc hη hK hδm0 hδm1 (hcGrad i) hn)
  have hsubVal : ∀ i : Fin m,
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ batchAvgScalar (O.valCon i x) n ω - P.con i x)
        (cVal i / (n : ℝ≥0)) μn := fun i ↦ hasSubgaussianMGF_batchAvgScalar_sub (hval i) hn_pos
  have hsubGrad₀ : ProbabilityTheory.IsSubgaussianVec
      (fun ω ↦ batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ)
      (cGrad₀ / (n : ℝ≥0)) μn := isSubgaussianVec_batchAvgVec_sub hgrad₀ hn_pos
  have hsubGrad : ∀ i : Fin m, ProbabilityTheory.IsSubgaussianVec
      (fun ω ↦ batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ)
      (cGrad i / (n : ℝ≥0)) μn := fun i ↦ isSubgaussianVec_batchAvgVec_sub (hgrad i) hn_pos
  let Bval : Fin m → Set (Fin n → Ω) := fun i ↦
    {ω | radVal i < |batchAvgScalar (O.valCon i x) n ω - P.con i x|}
  let Bgrad₀ : Set (Fin n → Ω) :=
    {ω | radGrad₀ < ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖}
  let Bgrad : Fin m → Set (Fin n → Ω) := fun i ↦
    {ω | radGrad i < ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖}
  let B : Set (Fin n → Ω) := (⋃ i, Bval i) ∪ (Bgrad₀ ∪ ⋃ i, Bgrad i)
  have hB_nm : NullMeasurableSet B μn :=
    (NullMeasurableSet.iUnion fun i ↦
      (hsubVal i).aemeasurable.norm.nullMeasurable measurableSet_Ioi).union
      ((hsubGrad₀.integrable_norm_euclideanSpace.aemeasurable.nullMeasurable
        measurableSet_Ioi).union
        (NullMeasurableSet.iUnion fun i ↦
          (hsubGrad i).integrable_norm_euclideanSpace.aemeasurable.nullMeasurable
            measurableSet_Ioi))
  have hBval_le : ∀ i : Fin m, μn.real (Bval i) ≤ δVal := fun i ↦ by
    have hprob := probReal_abs_sub_le_sqrt_ge (hsubVal i) hδVal0 hδVal1
    have hnm : NullMeasurableSet
        {ω | |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ radVal i} μn :=
      (hsubVal i).aemeasurable.norm.nullMeasurable measurableSet_Iic
    have hcompl : Bval i =
        {ω | |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ radVal i}ᶜ := by
      ext ω; simp [Bval]
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
    simp only [radVal, NNReal.coe_div, NNReal.coe_natCast] at hprob ⊢; linarith
  have hBgrad₀_le : μn.real Bgrad₀ ≤ δGrad := by
    have hprob := probReal_norm_sub_le_sqrt_ge hsubGrad₀ hδGrad0 hδGrad1
    have hnm : NullMeasurableSet
        {ω | ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖ ≤ radGrad₀} μn :=
      hsubGrad₀.integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Iic
    have hcompl : Bgrad₀ =
        {ω | ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖ ≤ radGrad₀}ᶜ := by
      ext ω; simp [Bgrad₀]
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
    simp only [radGrad₀, NNReal.coe_div, NNReal.coe_natCast] at hprob ⊢; linarith
  have hBgrad_le : ∀ i : Fin m, μn.real (Bgrad i) ≤ δGrad := fun i ↦ by
    have hprob := probReal_norm_sub_le_sqrt_ge (hsubGrad i) hδGrad0 hδGrad1
    have hnm : NullMeasurableSet
        {ω | ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖ ≤ radGrad i} μn :=
      (hsubGrad i).integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Iic
    have hcompl : Bgrad i =
        {ω | ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖ ≤ radGrad i}ᶜ := by
      ext ω; simp [Bgrad]
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
    simp only [radGrad, NNReal.coe_div, NNReal.coe_natCast] at hprob ⊢; linarith
  have hB_le : μn.real B ≤ (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by
    have hUval : μn.real (⋃ i : Fin m, Bval i) ≤ (m : ℝ) * δVal :=
      (measureReal_iUnion_fintype_le Bval).trans
        ((Finset.sum_le_sum fun i _ ↦ hBval_le i).trans_eq (by simp))
    have hUgrad : μn.real (⋃ i : Fin m, Bgrad i) ≤ (m : ℝ) * δGrad :=
      (measureReal_iUnion_fintype_le Bgrad).trans
        ((Finset.sum_le_sum fun i _ ↦ hBgrad_le i).trans_eq (by simp))
    calc μn.real B
        ≤ μn.real (⋃ i, Bval i) + μn.real (Bgrad₀ ∪ ⋃ i, Bgrad i) := measureReal_union_le _ _
      _ ≤ μn.real (⋃ i, Bval i) + (μn.real Bgrad₀ + μn.real (⋃ i, Bgrad i)) := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ (m : ℝ) * δVal + (δGrad + (m : ℝ) * δGrad) := by gcongr
      _ = (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by ring
  have hsub_good : Bᶜ ⊆ {ω |
      let g₀ := batchAvgVec (O.gradObj x) n ω
      let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n ω
      let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n ω
      let g := oracleLBGradEst O η x n ω
      let alphaLow := fun i ↦ barAlpha i - radVal i
      let thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
      (∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x) ∧
      (∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i) ∧
      ‖g₀‖ ≤ K ∧ (∀ i, ‖gCon i‖ ≤ K) ∧
      (∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η) ∧
      (∀ i, |barAlpha i - (-P.con i x)| ≤
        min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat i| ≤ K) ∧
      ‖g - P.logBarrierGrad η x‖ ≤ η / 4} := by
    intro ω hω; dsimp only
    set g₀ := batchAvgVec (O.gradObj x) n ω
    set gCon := fun i ↦ batchAvgVec (O.gradCon i x) n ω
    set barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n ω
    set g := oracleLBGradEst O η x n ω
    set alphaLow := fun i ↦ barAlpha i - radVal i
    set thetaHat := fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i
    have hval_ok : ∀ i, |barAlpha i - (-P.con i x)| ≤ radVal i := fun i ↦ by
      have hnot : ω ∉ Bval i := fun hm ↦ hω (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hm⟩))
      have hle : |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ radVal i := not_lt.mp hnot
      rwa [show barAlpha i - (-P.con i x) = -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by
        dsimp [barAlpha]; ring, abs_neg]
    have hgrad₀_ok : ‖g₀ - ∇ P.obj x‖ ≤ b₀ + radGrad₀ := by
      have hnot : ω ∉ Bgrad₀ := fun hm ↦ hω (Set.mem_union_right _ (Set.mem_union_left _ hm))
      have hle : ‖g₀ - ∫ ξ, O.gradObj x ξ ∂μ‖ ≤ radGrad₀ := not_lt.mp hnot
      calc ‖g₀ - ∇ P.obj x‖
          = ‖(g₀ - ∫ ξ, O.gradObj x ξ ∂μ) + ((∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x)‖ := by
            congr 1; abel
        _ ≤ ‖g₀ - ∫ ξ, O.gradObj x ξ ∂μ‖ + ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ :=
            norm_add_le _ _
        _ ≤ radGrad₀ + b₀ := add_le_add hle hbias₀
        _ = b₀ + radGrad₀ := add_comm _ _
    have hgrad_ok : ∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ bCon i + radGrad i := fun i ↦ by
      have hnot : ω ∉ Bgrad i := fun hm ↦
        hω (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hm⟩)))
      have hle : ‖gCon i - ∫ ξ, O.gradCon i x ξ ∂μ‖ ≤ radGrad i := not_lt.mp hnot
      calc ‖gCon i - ∇ (P.con i) x‖
          = ‖(gCon i - ∫ ξ, O.gradCon i x ξ ∂μ) +
              ((∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x)‖ := by congr 1; abel
        _ ≤ ‖gCon i - ∫ ξ, O.gradCon i x ξ ∂μ‖ +
              ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ := norm_add_le _ _
        _ ≤ radGrad i + bCon i := add_le_add hle (hbiasCon i)
        _ = bCon i + radGrad i := add_comm _ _
    have hrad_cη : ∀ i, radVal i ≤ (c * η) / 2 := fun i ↦
      (hradV_le i).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hrad_c2η : ∀ i, radVal i ≤ 2 * c ^ 2 * η := fun i ↦
      (hradV_le i).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hrad_var : ∀ i, radVal i ≤
        2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)) := fun i ↦
      (hradV_le i).trans (min_le_right _ _)
    have halphaLow : ∀ i, (-P.con i x) / 2 ≤ alphaLow i ∧ alphaLow i ≤ -P.con i x := fun i ↦ by
      have h1 := (abs_le.mp (hval_ok i)).1; have h2 := (abs_le.mp (hval_ok i)).2
      exact ⟨by dsimp [alphaLow]; linarith [hrad_cη i, hc_con i],
        by dsimp [alphaLow]
           linarith [Real.sqrt_nonneg (2 * ((cVal i : ℝ) / n) * Real.log (2 / δVal))]⟩
    have hbar_ge : ∀ i, c * η ≤ barAlpha i := fun i ↦ by
      linarith [(abs_le.mp (hval_ok i)).1, hc_con i, hrad_cη i]
    have hbar_pos : ∀ i, 0 < barAlpha i := fun i ↦ lt_of_lt_of_le hcη_pos (hbar_ge i)
    have htheta_ge : ∀ i, |dirProj (∇ (P.con i) x) g| ≤ thetaHat i := fun i ↦ by
      by_cases hg : g = 0
      · simp only [thetaHat, hg, dirProj_zero_right, abs_zero, zero_add]
        exact add_nonneg ((norm_nonneg _).trans (hbiasCon i)) (Real.sqrt_nonneg _)
      · have hdiff : |dirProj (∇ (P.con i) x) g| - |dirProj (gCon i) g| ≤
            ‖∇ (P.con i) x - gCon i‖ := by
          calc |dirProj (∇ (P.con i) x) g| - |dirProj (gCon i) g|
              ≤ |dirProj (∇ (P.con i) x) g - dirProj (gCon i) g| := abs_sub_abs_le_abs_sub _ _
            _ = |dirProj (∇ (P.con i) x - gCon i) g| := by
                rw [dirProj_of_ne_zero hg, dirProj_of_ne_zero hg, dirProj_of_ne_zero hg,
                  inner_sub_left]
            _ ≤ ‖∇ (P.con i) x - gCon i‖ := abs_dirProj_le_norm _ _
        rw [norm_sub_rev] at hdiff; linarith [hgrad_ok i]
    have hobj_grad := P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls hx
    have hcon_grad : ∀ i, ‖∇ (P.con i) x‖ ≤ L i := fun i ↦
      P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hx i
    have hg₀_norm : ‖g₀‖ ≤ K := by
      have htri : ‖g₀‖ ≤ ‖∇ P.obj x‖ + ‖g₀ - ∇ P.obj x‖ := by
        calc ‖g₀‖ = ‖∇ P.obj x + (g₀ - ∇ P.obj x)‖ := by congr 1; abel
          _ ≤ ‖∇ P.obj x‖ + ‖g₀ - ∇ P.obj x‖ := norm_add_le _ _
      linarith [hobj_grad, hL₀, hLK, hgrad₀_ok, hb₀.trans (min_le_right _ _),
        hradG₀_le.trans (min_le_right _ _)]
    have hgCon_norm : ∀ i, ‖gCon i‖ ≤ K := fun i ↦ by
      have htri : ‖gCon i‖ ≤ ‖∇ (P.con i) x‖ + ‖gCon i - ∇ (P.con i) x‖ := by
        calc ‖gCon i‖ = ‖∇ (P.con i) x + (gCon i - ∇ (P.con i) x)‖ := by congr 1; abel
          _ ≤ ‖∇ (P.con i) x‖ + ‖gCon i - ∇ (P.con i) x‖ := norm_add_le _ _
      linarith [hcon_grad i, hL i, hLK, hgrad_ok i,
        (hbCon i).trans ((min_le_right _ _).trans (min_le_right _ _)),
        (hradG_le i).trans ((min_le_right _ _).trans (min_le_right _ _))]
    have hgCon_err : ∀ i, ‖gCon i - ∇ (P.con i) x‖ ≤ (-P.con i x) * K / η := fun i ↦ by
      have h2cK : 2 * c * K ≤ (-P.con i x) * K / η := by
        rw [le_div_iff₀ hη]; nlinarith [hc_con i, hK]
      linarith [hgrad_ok i, (hbCon i).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (hradG_le i).trans ((min_le_right _ _).trans (min_le_left _ _))]
    have hbar_err : ∀ i, |barAlpha i - (-P.con i x)| ≤
        min ((-P.con i x) / 2) ((-P.con i x) ^ 2 / (2 * η)) := fun i ↦ by
      refine (hval_ok i).trans (le_min ?_ ?_)
      · linarith [hrad_cη i, hc_con i]
      · have hsq_le : (2 * (c * η)) ^ 2 ≤ (-P.con i x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hc_con i) 2
        have hsq : 2 * c ^ 2 * η ≤ (-P.con i x) ^ 2 / (2 * η) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * η)]
          linarith [show 2 * c ^ 2 * η * (2 * η) = (2 * (c * η)) ^ 2 by ring]
        exact (hrad_c2η i).trans hsq
    have htheta_norm : ∀ i, |thetaHat i| ≤ K := fun i ↦ by
      have hb_nn : 0 ≤ bCon i := (norm_nonneg _).trans (hbiasCon i)
      have hth_nn : 0 ≤ thetaHat i := by dsimp [thetaHat]; positivity
      rw [abs_of_nonneg hth_nn]
      have h1 : |dirProj (gCon i) g| ≤ ‖gCon i‖ := abs_dirProj_le_norm _ _
      have h2 : ‖gCon i‖ ≤ ‖∇ (P.con i) x‖ + ‖gCon i - ∇ (P.con i) x‖ := by
        calc ‖gCon i‖ = ‖∇ (P.con i) x + (gCon i - ∇ (P.con i) x)‖ := by congr 1; abel
          _ ≤ ‖∇ (P.con i) x‖ + ‖gCon i - ∇ (P.con i) x‖ := norm_add_le _ _
      linarith [hcon_grad i, hL i, hLK, hgrad_ok i,
        (hbCon i).trans ((min_le_right _ _).trans (min_le_right _ _)),
        (hradG_le i).trans ((min_le_right _ _).trans (min_le_right _ _))]
    have hg_err : ‖g - P.logBarrierGrad η x‖ ≤ η / 4 := by
      have hbase := norm_lbGradEst_sub_logBarrierGrad_le hx hη hbar_pos hgrad₀_ok hgrad_ok hval_ok
      change ‖lbGradEst η g₀ gCon barAlpha - P.logBarrierGrad η x‖ ≤ η / 4
      have hterm_le : ∀ i,
          η * (‖∇ (P.con i) x‖ + (bCon i + radGrad i)) * radVal i / (-P.con i x * barAlpha i) ≤
            η * (Lmax + K / 4) * radVal i / (-P.con i x * barAlpha i) := fun i ↦ by
        have hα_pos : 0 < -P.con i x := neg_pos.mpr (hx i)
        have hsum_le : ‖∇ (P.con i) x‖ + (bCon i + radGrad i) ≤ Lmax + K / 4 := by
          linarith [hcon_grad i, hL i,
            (hbCon i).trans ((min_le_right _ _).trans (min_le_right _ _)),
            (hradG_le i).trans ((min_le_right _ _).trans (min_le_right _ _))]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le hη.le) (Real.sqrt_nonneg _))
          (mul_pos hα_pos (hbar_pos i)).le
      have hdelta := delta_norm_le_quarter_eta_of_bounds (P := P) (x := x)
        (η := η) (cLo := c * η) (b₀ := b₀) (radGrad₀ := radGrad₀)
        (L := fun _ ↦ Lmax + K / 4) (barAlpha := barAlpha) (bCon := bCon)
        (radGrad := radGrad) (radVal := radVal)
        hη hcη_pos hc_con hbar_ge (fun _ ↦ by positivity)
        (hb₀.trans (min_le_left _ _)) (hradG₀_le.trans (min_le_left _ _))
        (fun i ↦ (hbCon i).trans (min_le_left _ _))
        (fun i ↦ (hradG_le i).trans (min_le_left _ _)) hrad_var
      exact hbase.trans
        ((add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hterm_le i)).trans hdelta)
    exact ⟨halphaLow, htheta_ge, hg₀_norm, hgCon_norm, hgCon_err, hbar_err, htheta_norm, hg_err⟩
  calc 1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad)
      ≤ 1 - μn.real B := by linarith
    _ = μn.real Bᶜ := (probReal_compl_eq_one_sub₀ hB_nm).symm
    _ ≤ μn.real _ := measureReal_mono hsub_good (measure_ne_top μn _)

/-- **High-probability non-convex convergence (`thm:non-convex`)**: combines keeping distance,
step-size lower bound, and `nonconvex_minNormGradIdx_epsKKT_of_good` over `T` steps. -/
theorem probReal_nonConvex_convergence_ge {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {L₀ M₀ η β ρ l K Mmax BStar : ℝ} {L M : Fin m → ℝ}
    (x g g₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → Ω → Fin m → ℝ) (T : ℕ) (δStep : ℝ)
    (hT_pos : 0 < T) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL : ∀ i, L i ≤ K)
    (hx0 : ∀ ω i, (boundaryBarC l K m / 2) * η ≤ -P.con i (x 0 ω))
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hg_eq : ∀ t < T, ∀ ω, g t ω = lbGradEst η (g₀ t ω) (gCon t ω) (barAlpha t ω))
    (hB_low : ∀ ω, ∀ t ≤ T, x t ω ∈ P.strictFeasibleSet → BStar ≤ P.logBarrier η (x t ω))
    (hT : ∀ ω, 11 * (P.logBarrier η (x 0 ω) - BStar) /
      (gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ^ 3) ≤ (T : ℝ))
    (hbad : ∀ t < T, μ.real {ω | ¬ (
        (∀ i, (-P.con i (x t ω)) / 2 ≤ alphaLow t ω i ∧ alphaLow t ω i ≤ -P.con i (x t ω)) ∧
        (∀ i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
        ‖g₀ t ω‖ ≤ K ∧ (∀ i, ‖gCon t ω i‖ ≤ K) ∧
        (∀ i ∈ P.approxActiveSet ρ (x t ω),
          ‖gCon t ω i - ∇ (P.con i) (x t ω)‖ ≤ (-P.con i (x t ω)) * K / η) ∧
        (∀ i, |barAlpha t ω i - (-P.con i (x t ω))| ≤
          min ((-P.con i (x t ω)) / 2) ((-P.con i (x t ω)) ^ 2 / (2 * η))) ∧
        (∀ i, |thetaHat t ω i| ≤ K) ∧
        ‖g t ω - P.logBarrierGrad η (x t ω)‖ ≤ η / 4)} ≤ δStep) :
    1 - (T : ℝ) * δStep ≤
      μ.real {ω |
        (∀ t ≤ T, x t ω ∈ P.strictFeasibleSet ∧
          ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x t ω)) ∧
        ‖P.logBarrierGrad η (x (minNormGradIdx (fun t ↦ g t ω) T) ω)‖ ≤ η ∧
        P.IsEpsKKTPoint η (x (minNormGradIdx (fun t ↦ g t ω) T) ω)
          (fun i ↦ η / (-P.con i (x (minNormGradIdx (fun t ↦ g t ω) T) ω)))} := by
  refine probReal_compl_biUnion_range_ge μ T δStep _ _ (fun ω hω ↦ ?_) hbad
  by_contra hnot
  have hgood : ∀ t < T,
      (∀ i, (-P.con i (x t ω)) / 2 ≤ alphaLow t ω i ∧ alphaLow t ω i ≤ -P.con i (x t ω)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
      ‖g₀ t ω‖ ≤ K ∧ (∀ i, ‖gCon t ω i‖ ≤ K) ∧
      (∀ i ∈ P.approxActiveSet ρ (x t ω),
        ‖gCon t ω i - ∇ (P.con i) (x t ω)‖ ≤ (-P.con i (x t ω)) * K / η) ∧
      (∀ i, |barAlpha t ω i - (-P.con i (x t ω))| ≤
        min ((-P.con i (x t ω)) / 2) ((-P.con i (x t ω)) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat t ω i| ≤ K) ∧
      ‖g t ω - P.logBarrierGrad η (x t ω)‖ ≤ η / 4 := fun t ht ↦ by
    have hn : ω ∉ _ := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr ht) hm)
    simpa only [Set.mem_ofPred_eq, not_not] using hn
  have hkd := forall_alphaLow_ge_of_good (fun t ↦ x t ω) (fun t ↦ g t ω) (fun t ↦ g₀ t ω)
    (fun t ↦ gCon t ω) (fun t ↦ barAlpha t ω) (fun t ↦ alphaLow t ω) (fun t ↦ thetaHat t ω) T
    (hx0 ω) hcon_cont hls hmfcq hη hηρ hK hlK hL (fun t ht ↦ hstep_eq t ht ω)
    (fun t ht ↦ hg_eq t ht ω) (fun t ht ↦ (hgood t ht).1) (fun t ht ↦ (hgood t ht).2.1)
    (fun t ht ↦ (hgood t ht).2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.1)
    (fun t ht ↦ (hgood t ht).2.2.2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.2.2.1)
  set c := boundaryConstC l K m
  set C := gammaLowerConst m c K Mmax η
  have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hK m
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos hK (hls.2.1.le.trans hM₀_le) hη.le
  let γ : ℕ → ℝ := fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω)
  have hγ_low : ∀ t < T, C * η ≤ γ t := fun t ht ↦ by
    have hbar_c : ∀ i, c * η ≤ barAlpha t ω i := fun i ↦ by
      have hdiff := (abs_le.mp (((hgood t ht).2.2.2.2.2.1 i).trans (min_le_left _ _))).1
      linarith [hkd.2.1 t ht.le i]
    have hg_norm : ‖g t ω‖ ≤ K * (1 + (m : ℝ) / c) := by
      rw [hg_eq t ht ω]
      exact norm_lbGradEst_le hη hc_pos (hgood t ht).2.2.1 (hgood t ht).2.2.2.1 hbar_c
    exact adaptiveGamma_ge_gammaLowerConst_mul hη hc_pos hK hls.2.1 hM₀_le hls.2.2.2.1 hM_le
      (hkd.2.2 t ht) (hgood t ht).2.2.2.2.2.2.1 hg_norm
  have hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t ω))
      (fun i ↦ dirProj (∇ (P.con i) (x t ω)) (g t ω)))⁻¹ := fun t ht ↦ by
    have hα_pos : ∀ i, 0 < alphaLow t ω i := fun i ↦
      lt_of_lt_of_le (mul_pos hc_pos hη) (hkd.2.2 t ht i)
    have hm2_mono := localSmoothConst_le_of_le (M₀ := M₀) hη.le (fun i ↦ (hls.2.2.2.1 i).le)
      hα_pos (fun i ↦ ((hgood t ht).1 i).2)
      (fun i ↦ ((hgood t ht).2.1 i).trans (le_abs_self _))
    have hm2_pos := localSmoothConst_pos (theta := fun i ↦ dirProj (∇ (P.con i) (x t ω)) (g t ω))
      hls.2.1 hη.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hkd.1 t ht.le i))
    exact (adaptiveGamma_le_inv_localSmoothConst hα_pos (g t ω)).trans
      (inv_anti₀ hm2_pos hm2_mono)
  have hstep_bd : ∀ t < T, ∀ i, γ t * ‖g t ω‖ ≤
      stepSafetyBound (-P.con i (x t ω)) (dirProj (∇ (P.con i) (x t ω)) (g t ω)) (M i) :=
    fun t ht i ↦ by
      have hα_pos : ∀ j, 0 < alphaLow t ω j := fun j ↦
        lt_of_lt_of_le (mul_pos hc_pos hη) (hkd.2.2 t ht j)
      exact (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos (g t ω) i).trans
        (stepSafetyBound_mono (hα_pos i) ((hgood t ht).1 i).2
          (((hgood t ht).2.1 i).trans (le_abs_self _)) (hls.2.2.2.1 i))
  have hdet := nonconvex_minNormGradIdx_epsKKT_of_good hT_pos hη hC_pos hcon_cont hls hkd.1
    (fun t ht ↦ hstep_eq t ht ω) hγ_low hγ_m2 hstep_bd (fun t ht ↦ (hgood t ht).2.2.2.2.2.2.2)
    (fun t ht ↦ hB_low ω t ht (hkd.1 t ht)) (hT ω)
  exact hω ⟨fun t ht ↦ ⟨hkd.1 t ht, hkd.2.1 t ht⟩, hdet.2.1, hdet.2.2⟩

end HighProbNonConvex

/-! ### 6. Concrete `Fin 2` Non-Convex Intended-Domain Witness -/

section Witness

private lemma hasGradientAt_norm_sq_euclid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) ((2 : ℝ) • x) x := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫_ℝ :=
    funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v; simp [real_inner_comm, two_mul]

/-- Concrete `Fin 2` non-convex intended-domain witness: minimizes `-(‖x‖ ^ 2) / 2` over the
unit disk `‖x‖ ^ 2 - 1 ≤ 0`, verifies non-convexity (`¬ P.IsConvex`), all standing assumptions,
barrier lower bound `BStar = -1 / 2`, strict feasibility and `η`-KKT convergence along the exact
adaptive gradient trajectory starting from the non-stationary point `![1 / 2, 0]`. -/
theorem exists_nonconvex_convergence_fin2_witness :
    ∃ (P : BarrierProgram 2 1) (L₀ M₀ β ρ l K η BStar : ℝ) (L M : Fin 1 → ℝ)
      (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℝ) (T : ℕ),
      ¬ P.IsConvex ∧ P.HasBoundedDiameter 2 ∧ P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M ∧
      P.HasSafeStart 0 β ∧ P.HasExtendedMFCQ β ρ l ∧
      0 < η ∧ η ≤ ρ ∧ l ≤ K ∧ 0 < T ∧ 3 * η / 4 < ‖g 0‖ ∧
      (∀ t, g t = P.logBarrierGrad η (x t)) ∧
      (∀ t < T, x (t + 1) = x t - γ t • g t ∧ 0 < γ t) ∧
      (∀ t ≤ T, x t ∈ P.strictFeasibleSet) ∧
      (∀ t ≤ T, BStar ≤ P.logBarrier η (x t)) ∧
      (∃ tStop < T, ‖g tStop‖ ≤ 3 * η / 4) ∧
      ‖P.logBarrierGrad η (x (minNormGradIdx g T))‖ ≤ η ∧
      P.IsEpsKKTPoint η (x (minNormGradIdx g T))
        (fun i ↦ η / (-P.con i (x (minNormGradIdx g T)))) := by
  let P : BarrierProgram 2 1 := ⟨fun z ↦ -(‖z‖ ^ 2) / 2, fun _ z ↦ ‖z‖ ^ 2 - 1⟩
  let L₀ : ℝ := 1; let M₀ : ℝ := 1; let β : ℝ := 1; let ρ : ℝ := 1 / 2
  let l : ℝ := 1 / 2; let K : ℝ := 2; let η : ℝ := 1 / 8; let BStar : ℝ := -1 / 2
  let L : Fin 1 → ℝ := fun _ ↦ 2; let M : Fin 1 → ℝ := fun _ ↦ 2
  let xStart : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hnonconv : ¬ P.IsConvex := by
    intro hconv
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by
      ext j; fin_cases j <;> simp [u, v]
    have hu_sq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u]
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]
    have hineq := hconv.1.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hineq
    simp only [P, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, hu_sq, hv_sq] at hineq
    linarith
  have hcon_cont : ∀ i : Fin 1, Continuous (P.con i) := fun _ ↦
    (continuous_norm.pow 2).sub continuous_const
  have hfeas_norm : ∀ z ∈ P.feasibleSet, ‖z‖ ≤ 1 := fun z hz ↦ by
    have hz0 : ‖z‖ ^ 2 - 1 ≤ 0 := hz 0
    nlinarith [norm_nonneg z]
  have hdiam : P.HasBoundedDiameter 2 := ⟨zero_lt_two, fun x hx y hy ↦ by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (hfeas_norm x hx) (hfeas_norm y hy)
      _ = 2 := by norm_num⟩
  have hobj_hasGrad : ∀ z, HasGradientAt P.obj (-z) z := fun z ↦ by
    have heq : P.obj = fun y ↦ (-1 / 2 : ℝ) * ‖y‖ ^ 2 := funext fun y ↦ by dsimp [P]; ring
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_norm_sq_euclid z).hasFDerivAt.const_mul (-1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_neg_left]
    ring
  have hcon_hasGrad : ∀ i z, HasGradientAt (P.con i) ((2 : ℝ) • z) z := fun _ z ↦
    (hasGradientAt_norm_sq_euclid z).sub_const 1
  have hobj_grad : ∀ z, ∇ P.obj z = -z := fun z ↦ (hobj_hasGrad z).gradient
  have hcon_grad : ∀ i z, ∇ (P.con i) z = (2 : ℝ) • z := fun i z ↦ (hcon_hasGrad i z).gradient
  have hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M := by
    refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_two, fun _ ↦ zero_lt_two,
      fun z _ ↦ (hobj_hasGrad z).differentiableAt,
      fun i z _ ↦ (hcon_hasGrad i z).differentiableAt, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      have h1 := hfeas_norm x hx; have h2 := hfeas_norm y hy
      have hdiff : P.obj x - P.obj y = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) / 2 := by dsimp [P]; ring
      have htwo : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [hdiff, abs_div, htwo, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x))]
      have hlip : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
      have hmul := mul_le_mul hlip (show ‖y‖ + ‖x‖ ≤ 2 by linarith)
        (add_nonneg (norm_nonneg y) (norm_nonneg x)) (norm_nonneg _)
      dsimp [L₀]; linarith
    · intro i x hx y hy
      have h1 := hfeas_norm x hx; have h2 := hfeas_norm y hy
      have hdiff : P.con 0 x - P.con 0 y = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by dsimp [P]; ring
      rw [Subsingleton.elim i 0, hdiff, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
      exact (mul_le_mul (abs_norm_sub_norm_le x y) (show ‖x‖ + ‖y‖ ≤ 2 by linarith)
        (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg _)).trans_eq
        (by dsimp [L]; ring)
    · intro x _ y _
      rw [hobj_grad x, hobj_grad y, neg_sub_neg, norm_sub_rev]; dsimp [M₀]; rw [one_mul]
    · intro i x _ y _
      rw [hcon_grad i x, hcon_grad i y, ← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
  have hmfcq : P.HasExtendedMFCQ β ρ l := by
    refine ⟨by norm_num [ρ], by norm_num [ρ, β], by norm_num [l], fun z hz ↦ ?_⟩
    by_cases hact : (0 : Fin 1) ∈ P.approxActiveSet ρ z
    · rw [BarrierProgram.mem_approxActiveSet_iff] at hact
      have hz_sq : (1 / 2 : ℝ) ≤ ‖z‖ ^ 2 := by dsimp [P, ρ] at hact; linarith
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_sq; linarith
      have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      refine ⟨‖z‖⁻¹ • z, ?_, fun i hi ↦ ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_norm_pos.ne']
      · rw [Subsingleton.elim i 0, hcon_grad 0 z, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, show ‖z‖⁻¹ * (2 * ‖z‖ ^ 2) = 2 * ‖z‖ by
            field_simp [hz_norm_pos.ne']]
        have hlt_half : 1 / 2 < ‖z‖ := by nlinarith [norm_nonneg z]
        dsimp [l]; linarith
    · refine ⟨EuclideanSpace.single 0 (1 : ℝ), by simp, fun i hi ↦ ?_⟩
      rw [Subsingleton.elim i 0] at hi; exact absurd hi hact
  have hsafe : P.HasSafeStart 0 β := ⟨zero_lt_one, fun _ ↦ by dsimp [P, β]; norm_num⟩
  have hxStart_sq : ‖xStart‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [xStart]; norm_num
  have hxStart_strict : xStart ∈ P.strictFeasibleSet := fun _ ↦ by dsimp [P]; linarith
  have hbar_low : ∀ z ∈ P.strictFeasibleSet, BStar ≤ P.logBarrier η z := fun z hz ↦ by
    have hz_lt : ‖z‖ ^ 2 - 1 < 0 := hz 0
    have hlog_nn : 0 ≤ -Real.log (-P.con 0 z) := by
      rw [neg_nonneg]
      exact Real.log_nonpos (neg_pos.mpr (hz 0)).le (by dsimp [P]; linarith [sq_nonneg ‖z‖])
    have hobj_ge : BStar ≤ P.obj z := by dsimp [P, BStar]; linarith
    have hterm_nn : 0 ≤ η * ∑ i : Fin 1, -Real.log (-P.con i z) := by
      rw [Fin.sum_univ_one]; exact mul_nonneg (by norm_num [η]) hlog_nn
    rw [BarrierProgram.logBarrier_apply]; linarith
  let nextPt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    let gZ := P.logBarrierGrad η z
    z - adaptiveGamma η M₀ M (fun i ↦ -P.con i z) (fun i ↦ |dirProj (∇ (P.con i) z) gZ|) gZ • gZ
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Nat.rec xStart (fun _ z ↦ nextPt z) t
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ P.logBarrierGrad η (x t)
  let g₀ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∇ P.obj (x t)
  let gCon : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ ∇ (P.con i) (x t)
  let barAlpha : ℕ → Fin 1 → ℝ := fun t i ↦ -P.con i (x t)
  let alphaLow : ℕ → Fin 1 → ℝ := fun t i ↦ -P.con i (x t)
  let thetaHat : ℕ → Fin 1 → ℝ := fun t i ↦ |dirProj (∇ (P.con i) (x t)) (g t)|
  let γ : ℕ → ℝ := fun t ↦ adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t)
  have hstep_eq : ∀ t, x (t + 1) = x t - γ t • g t := fun _ ↦ rfl
  have hstrict_all : ∀ t, x t ∈ P.strictFeasibleSet := fun t ↦ by
    induction t with
    | zero => exact hxStart_strict
    | succ t ih =>
      rw [hstep_eq t]
      exact step_strictFeasible_of_conf ih hcon_cont hls (by norm_num [η])
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  set c := boundaryConstC l K 1
  set C := gammaLowerConst 1 c K 2 η
  have hc_pos : 0 < c := boundaryConstC_pos (by norm_num [l]) (by norm_num [K]) 1
  have hC_pos : 0 < C :=
    gammaLowerConst_pos hc_pos (by norm_num [K]) (by norm_num) (by norm_num [η])
  let T : ℕ := Nat.ceil (11 * (P.logBarrier η (x 0) - BStar) / (C * η ^ 3)) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hT_le : 11 * (P.logBarrier η (x 0) - BStar) / (C * η ^ 3) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hx0_low : ∀ i : Fin 1, (boundaryBarC l K 1 / 2) * η ≤ -P.con i (x 0) := fun _ ↦ by
    have hx0_val : -P.con 0 (x 0) = 3 / 4 := by change -(‖xStart‖ ^ 2 - 1) = 3 / 4; linarith
    have hbar_eq : boundaryBarC l K 1 = 1 / 12 := by rw [boundaryBarC_apply]; norm_num [l, K]
    rw [hx0_val, hbar_eq]; norm_num [η]
  have hg_eq : ∀ t < T, g t = lbGradEst η (g₀ t) (gCon t) (barAlpha t) := fun t _ ↦ by
    dsimp only [g, g₀, gCon, barAlpha]; rw [lbGradEst_apply, BarrierProgram.logBarrierGrad_apply]
  have hg₀_good : ∀ t < T, ‖g₀ t‖ ≤ K := fun t _ ↦
    (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls (hstrict_all t)).trans
      (by norm_num [L₀, K])
  have hgCon_good : ∀ t < T, ∀ i, ‖gCon t i‖ ≤ K := fun t _ i ↦
    P.norm_gradient_con_le_of_strictFeasible hcon_cont hls (hstrict_all t) i
  have hkd := forall_alphaLow_ge_of_good x g g₀ gCon barAlpha alphaLow thetaHat T hx0_low
    hcon_cont hls hmfcq (by norm_num [η]) (by norm_num [η, ρ]) (by norm_num [K])
    (by norm_num [l, K]) (fun _ ↦ le_rfl) (fun t _ ↦ hstep_eq t) hg_eq
    (fun t _ i ↦ ⟨by have := neg_pos.mpr (hstrict_all t i); dsimp [alphaLow]; linarith, le_rfl⟩)
    (fun _ _ _ ↦ le_rfl) hg₀_good hgCon_good
    (fun t _ i _ ↦ by
      dsimp only [gCon]; rw [sub_self, norm_zero]
      exact div_nonneg (mul_nonneg (neg_pos.mpr (hstrict_all t i)).le (by norm_num [K]))
        (by norm_num [η]))
    (fun t _ i ↦ by
      dsimp only [barAlpha]; rw [sub_self, abs_zero]
      exact le_min (by have := neg_pos.mpr (hstrict_all t i); positivity) (by positivity))
  have hγ_low : ∀ t < T, C * η ≤ γ t := fun t ht ↦ by
    have hbar_c : ∀ i, c * η ≤ barAlpha t i := fun i ↦ by
      change c * η ≤ -P.con i (x t); have hcη : 0 ≤ c * η := by positivity
      linarith [hkd.2.1 t ht.le i]
    have hg_norm : ‖g t‖ ≤ K * (1 + ((1 : ℕ) : ℝ) / c) := by
      rw [hg_eq t ht]
      exact norm_lbGradEst_le (by norm_num [η]) hc_pos (hg₀_good t ht) (hgCon_good t ht) hbar_c
    have hθ_K : ∀ i, |thetaHat t i| ≤ K := fun i ↦ by
      rw [abs_abs]; exact (abs_dirProj_le_norm _ _).trans (hgCon_good t ht i)
    exact adaptiveGamma_ge_gammaLowerConst_mul (by norm_num [η]) hc_pos (by norm_num [K])
      zero_lt_one (by norm_num [M₀]) (fun _ ↦ zero_lt_two) (fun _ ↦ le_rfl)
      (hkd.2.2 t ht) hθ_K hg_norm
  have hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹ := fun t ht ↦ by
    have hα_pos : ∀ i, 0 < alphaLow t i := fun i ↦
      lt_of_lt_of_le (mul_pos hc_pos (by norm_num [η])) (hkd.2.2 t ht i)
    have hm2_mono := localSmoothConst_le_of_le (η := η) (M₀ := M₀)
      (theta₁ := fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)) (theta₂ := thetaHat t)
      (by norm_num [η]) (fun _ ↦ zero_le_two) hα_pos (fun _ ↦ le_rfl) (fun _ ↦ le_abs_self _)
    have hm2_pos := localSmoothConst_pos (η := η) (M₀ := M₀)
      (theta := fun i ↦ dirProj (∇ (P.con i) (x t)) (g t))
      (by norm_num [M₀]) (by norm_num [η]) (fun _ ↦ zero_le_two)
      (fun i ↦ neg_pos.mpr (hstrict_all t i))
    exact (adaptiveGamma_le_inv_localSmoothConst hα_pos (g t)).trans (inv_anti₀ hm2_pos hm2_mono)
  have hstep_bd : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i) :=
    fun t ht i ↦ by
      have hα_pos : ∀ j, 0 < alphaLow t j := fun j ↦
        lt_of_lt_of_le (mul_pos hc_pos (by norm_num [η])) (hkd.2.2 t ht j)
      exact (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos (g t) i).trans
        (stepSafetyBound_mono (hα_pos i) le_rfl (le_abs_self _) zero_lt_two)
  have hconv := nonconvex_convergence_of_good hT_pos (by norm_num [η]) hC_pos hcon_cont hls
    (fun t _ ↦ hstrict_all t) (fun t _ ↦ hstep_eq t) hγ_low hγ_m2 hstep_bd
    (fun t _ ↦ by dsimp only [g]; rw [sub_self, norm_zero]; norm_num [η])
    (fun t _ ↦ hbar_low (x t) (hstrict_all t)) hT_le
  have hg0_gt : 3 * η / 4 < ‖g 0‖ := by
    have hnorm_x0 : ‖xStart‖ = 1 / 2 := by nlinarith [norm_nonneg xStart]
    have hx0_con : -P.con 0 (x 0) = 3 / 4 := by change -(‖xStart‖ ^ 2 - 1) = 3 / 4; linarith
    have hg0_eq : g 0 = (-(2 / 3 : ℝ)) • xStart := by
      dsimp only [g]
      rw [BarrierProgram.logBarrierGrad_apply, Fin.sum_univ_one, hobj_grad, hcon_grad, hx0_con]
      change -xStart + (1 / 8 : ℝ) • ((3 / 4 : ℝ)⁻¹ • (2 : ℝ) • xStart) = (-(2 / 3 : ℝ)) • xStart
      rw [smul_smul, smul_smul, ← neg_one_smul ℝ xStart, ← add_smul]; congr 1; norm_num
    rw [hg0_eq, norm_smul, Real.norm_of_nonpos (by norm_num), hnorm_x0]; norm_num [η]
  have hkkt := hconv.2 (minNormGradIdx g T) (minNormGradIdx_lt g hT_pos)
    (fun _ ht ↦ norm_minNormGradIdx_le g ht)
  exact ⟨P, L₀, M₀, β, ρ, l, K, η, BStar, L, M, x, g, γ, T,
    hnonconv, hdiam, hls, hsafe, hmfcq, by norm_num [η], by norm_num [η, ρ], by norm_num [l, K],
    hT_pos, hg0_gt, fun _ ↦ rfl,
    fun t ht ↦ ⟨hstep_eq t, lt_of_lt_of_le (mul_pos hC_pos (by norm_num [η])) (hγ_low t ht)⟩,
    fun t _ ↦ hstrict_all t, fun t _ ↦ hbar_low (x t) (hstrict_all t),
    hconv.1, hkkt.1, hkkt.2⟩

end Witness

end Papers.arxiv_2207_10415
