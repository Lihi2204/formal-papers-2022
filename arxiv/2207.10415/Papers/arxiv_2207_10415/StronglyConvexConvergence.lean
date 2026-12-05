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

public import Papers.arxiv_2207_10415.ConvexConvergence
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Convex Convergence Analysis of Log-Barrier SGD

This module formalizes Section 4.4 (`alg:lb_sgd_str_conv`, `thm:str-convex`, `eq:2`, `eq:3`,
`eq:4`) of `arXiv:2207.10415` (`ExtendedLogBarriers.tex`): strong convexity preservation across
barrier parameters, quadratic growth from strong convexity, the repaired cross-round barrier
shift bound, geometric barrier schedules `etaSchedule` and `totalRounds`, deterministic and
high-probability multi-round inductive convergence with primal suboptimality, total
`O(log_{ω⁻¹}(η₀/η) / (μ η))` iteration and `Õ(1 / (μ η⁵))` sample complexities, and a
concrete two-round `Fin 2` strongly-convex witness under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.10415».strongConvexOn_logBarrier_of_le`,
  `Papers.«arxiv-2207.10415».strongConvexOn_logBarrier_of_strongConvexOn_obj`
- `Papers.«arxiv-2207.10415».etaSchedule`, `Papers.«arxiv-2207.10415».totalRounds`,
  `Papers.«arxiv-2207.10415».strConvexRoundSlackBound`
- `Papers.«arxiv-2207.10415».strConvex_rounds_convergence_of_good`,
  `Papers.«arxiv-2207.10415».strConvex_obj_sub_min_le_of_good`
- `Papers.«arxiv-2207.10415».strConvex_total_iters_le`,
  `Papers.«arxiv-2207.10415».strConvex_total_iters_totalRounds_le`,
  `Papers.«arxiv-2207.10415».strConvex_total_samples_le`
- `Papers.«arxiv-2207.10415».probReal_strConvex_round_convergence_ge`,
  `Papers.«arxiv-2207.10415».probReal_strConvex_multiRound_ge`
- `Papers.«arxiv-2207.10415».exists_strConvex_convergence_fin2_witness`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{alg:lb_sgd_str_conv}`, `\label{thm:str-convex}`,
  `\label{eq:2}`, `\label{eq:3}`, `\label{eq:4}`, L847–948) of `arXiv:2207.10415v1`.

## Formalization notes

- In `ExtendedLogBarriers.tex` (`eq:2`), the factor `2` in quadratic growth
  `‖x̂_{k-1} - x*_{η_k}‖² ≤ 2 * (B_{η_k}(x̂_{k-1}) - B_{η_k}(x*_{η_k})) / μ` is omitted; all
  round-length bounds here restore this factor `2`.
- In `ExtendedLogBarriers.tex` (`eq:3`), the claim `-fⁱ ≤ 1 ⇒ B_{η_k} ≥ B_{η_{k-1}}` has the
  reversed inequality sign (since `-log(-fⁱ) ≥ 0` implies `B_{η_k} ≤ B_{η_{k-1}}` for
  `η_k ≤ η_{k-1}`), and `(η_k - η_{k-1}) * (-log(-fⁱ(x̂_{k-1})))` is evaluated with the wrong
  sign. Using `B_{η_{k-1}}(x*_{η_{k-1}}) ≤ B_{η_{k-1}}(x*_{η_k})` directly gives the valid bound
  `B_{η_k}(x̂_{k-1}) - B_{η_k}(x*_{η_k}) ≤ B_{η_{k-1}}(x̂_{k-1}) - B_{η_{k-1}}(x*_{η_{k-1}}) +
  m * (η_{k-1} - η_k) * log(2 * m * Lmax * R * βHat / (η_k * β))` via `logBarrier_min_slack_ge`.
- In `ExtendedLogBarriers.tex` (Section 4.4), the base round length `T_0 ≥ R² / (C η_0)` omits the
  square on `η_0`; the repaired bound uses `‖x_0 - x*_{η_0}‖² / (C η_0²)`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

/-! ### 1. Strong Convexity Monotonicity and Quadratic Growth (`eq:2`) -/

section StrongLogBarrier

/-- Increasing the barrier parameter `η ≤ η'` preserves `μ`-strong convexity of `P.logBarrier`
when `P.IsConvex` holds. -/
theorem strongConvexOn_logBarrier_of_le {d m : ℕ} {P : BarrierProgram d m} {μ η η' : ℝ}
    (hconv : P.IsConvex) (hle : η ≤ η')
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier η)) :
    StrongConvexOn P.strictFeasibleSet μ (P.logBarrier η') := by
  let Q : BarrierProgram d m := ⟨fun _ ↦ 0, P.con⟩
  have hQ_bar : ConvexOn ℝ P.strictFeasibleSet (Q.logBarrier (η' - η)) :=
    convexOn_logBarrier (P := Q) ⟨convexOn_const 0 convex_univ, hconv.2⟩ (sub_nonneg.mpr hle)
  have hadd := hstrong.add hQ_bar.uniformConvexOn_zero
  have hfn : P.logBarrier η + Q.logBarrier (η' - η) = P.logBarrier η' := by
    funext x; simp only [Pi.add_apply, BarrierProgram.logBarrier_apply, Q]; ring
  have hmod : (fun r : ℝ ↦ μ / 2 * r ^ 2) + (0 : ℝ → ℝ) = fun r ↦ μ / 2 * r ^ 2 := by
    funext r; simp
  rwa [hfn, hmod] at hadd

/-- If `P.obj` is `μ`-strongly convex on `Set.univ` and `P.IsConvex` holds, then `P.logBarrier η`
is `μ`-strongly convex on `P.strictFeasibleSet` for every `η ≥ 0`. -/
theorem strongConvexOn_logBarrier_of_strongConvexOn_obj {d m : ℕ} {P : BarrierProgram d m}
    {μ η : ℝ} (hconv : P.IsConvex) (hη : 0 ≤ η) (hobj : StrongConvexOn Set.univ μ P.obj) :
    StrongConvexOn P.strictFeasibleSet μ (P.logBarrier η) := by
  have hobj_sub : StrongConvexOn P.strictFeasibleSet μ P.obj :=
    ⟨convex_strictFeasibleSet hconv, fun x _ y _ a b ha hb hab ↦
      hobj.2 (mem_univ x) (mem_univ y) ha hb hab⟩
  let Q : BarrierProgram d m := ⟨fun _ ↦ 0, P.con⟩
  have hQ_bar : ConvexOn ℝ P.strictFeasibleSet (Q.logBarrier η) :=
    convexOn_logBarrier (P := Q) ⟨convexOn_const 0 convex_univ, hconv.2⟩ hη
  have hadd := hobj_sub.add hQ_bar.uniformConvexOn_zero
  have hfn : P.obj + Q.logBarrier η = P.logBarrier η := by
    funext x; simp only [Pi.add_apply, BarrierProgram.logBarrier_apply, Q]; ring
  have hmod : (fun r : ℝ ↦ μ / 2 * r ^ 2) + (0 : ℝ → ℝ) = fun r ↦ μ / 2 * r ^ 2 := by
    funext r; simp
  rwa [hfn, hmod] at hadd

/-- Quadratic lower bound `(μ / 2) * ‖x - xMin‖² ≤ f x - f xMin` for a `μ`-strongly convex
function `f` at a minimizer `xMin ∈ S`. -/
theorem half_mul_norm_sub_sq_le_of_isMinOn_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {μ : ℝ} {f : E → ℝ} {xMin x : E}
    (hstrong : StrongConvexOn S μ f) (hxMin_mem : xMin ∈ S) (hx_mem : x ∈ S)
    (hxMin : IsMinOn f S xMin) : (μ / 2) * ‖x - xMin‖ ^ 2 ≤ f x - f xMin := by
  have hbound : ∀ n : ℕ,
      (1 - (1 : ℝ) / ((n : ℝ) + 1)) * ((μ / 2) * ‖x - xMin‖ ^ 2) ≤ f x - f xMin := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
    have hmem := hstrong.1 hxMin_mem hx_mem (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hmin_le : f xMin ≤ f ((1 - t) • xMin + t • x) := hxMin hmem
    have hsc := hstrong.2 hxMin_mem hx_mem (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev xMin x] at hsc
    exact le_of_mul_le_mul_left (by linarith :
      t * ((1 - t) * (μ / 2 * ‖x - xMin‖ ^ 2)) ≤ t * (f x - f xMin)) ht_pos
  have htend : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 1)) * ((μ / 2) * ‖x - xMin‖ ^ 2))
      atTop (𝓝 ((μ / 2) * ‖x - xMin‖ ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero, one_mul] using h1.mul_const ((μ / 2) * ‖x - xMin‖ ^ 2)
  exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- Repaired quadratic growth (`eq:2` with factor `2`): if `f` is `μ`-strongly convex on `S`
with `0 < μ` and `xMin ∈ S` minimizes `f` on `S`, then
`‖x - xMin‖² ≤ 2 * (f x - f xMin) / μ` for every `x ∈ S`. -/
theorem norm_sub_sq_le_of_isMinOn_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {μ : ℝ} {f : E → ℝ} {xMin x : E} (hstrong : StrongConvexOn S μ f)
    (hμ : 0 < μ) (hxMin_mem : xMin ∈ S) (hx_mem : x ∈ S) (hxMin : IsMinOn f S xMin) :
    ‖x - xMin‖ ^ 2 ≤ 2 * (f x - f xMin) / μ := by
  have hhalf := half_mul_norm_sub_sq_le_of_isMinOn_strongConvexOn hstrong hxMin_mem hx_mem hxMin
  rw [le_div_iff₀ hμ]; linarith

end StrongLogBarrier

/-! ### 2. Repaired Cross-Round Barrier Shift (`eq:3`), Averaging, and Schedule -/

section BarrierShiftAndSchedule

/-- Repaired cross-round barrier shift (`eq:3`): relates suboptimality at `η₁ ≤ η₀` to
suboptimality at `η₀` using `IsMinOn (P.logBarrier η₀)` and slack bounds `-P.con i xHat ≤ βHat`
and `slackLow ≤ -P.con i xEta₁`. -/
theorem logBarrier_shift_sub_le {d m : ℕ} {P : BarrierProgram d m}
    {η₀ η₁ βHat slackLow : ℝ} {xHat xEta₀ xEta₁ : EuclideanSpace ℝ (Fin d)}
    (hη : η₁ ≤ η₀) (hslack_pos : 0 < slackLow)
    (hxHat : xHat ∈ P.strictFeasibleSet) (hxEta₁ : xEta₁ ∈ P.strictFeasibleSet)
    (hxEta₀_min : IsMinOn (P.logBarrier η₀) P.strictFeasibleSet xEta₀)
    (hβHat : ∀ i, -P.con i xHat ≤ βHat) (hslack : ∀ i, slackLow ≤ -P.con i xEta₁) :
    P.logBarrier η₁ xHat - P.logBarrier η₁ xEta₁ ≤
      (P.logBarrier η₀ xHat - P.logBarrier η₀ xEta₀) +
        (m : ℝ) * (η₀ - η₁) * Real.log (βHat / slackLow) := by
  have hmin0 : P.logBarrier η₀ xEta₀ ≤ P.logBarrier η₀ xEta₁ := hxEta₀_min hxEta₁
  have hsplit :
      (P.logBarrier η₁ xHat - P.logBarrier η₁ xEta₁) -
        (P.logBarrier η₀ xHat - P.logBarrier η₀ xEta₀) ≤
      (P.logBarrier η₁ xHat - P.logBarrier η₀ xHat) +
        (P.logBarrier η₀ xEta₁ - P.logBarrier η₁ xEta₁) := by linarith
  have hid :
      (P.logBarrier η₁ xHat - P.logBarrier η₀ xHat) +
        (P.logBarrier η₀ xEta₁ - P.logBarrier η₁ xEta₁) =
      (η₀ - η₁) * ∑ i : Fin m, (Real.log (-P.con i xHat) - Real.log (-P.con i xEta₁)) := by
    simp only [BarrierProgram.logBarrier_apply, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  have hlog_le : ∀ i : Fin m,
      Real.log (-P.con i xHat) - Real.log (-P.con i xEta₁) ≤ Real.log (βHat / slackLow) := by
    intro i
    have hxH_pos : 0 < -P.con i xHat := neg_pos.mpr (hxHat i)
    have hxE_pos : 0 < -P.con i xEta₁ := neg_pos.mpr (hxEta₁ i)
    rw [← Real.log_div hxH_pos.ne' hxE_pos.ne']
    exact Real.log_le_log (div_pos hxH_pos hxE_pos)
      (div_le_div₀ (hxH_pos.le.trans (hβHat i)) (hβHat i) hslack_pos (hslack i))
  have hsum_le :
      ∑ i : Fin m, (Real.log (-P.con i xHat) - Real.log (-P.con i xEta₁)) ≤
        (m : ℝ) * Real.log (βHat / slackLow) :=
    (Finset.sum_le_sum fun i _ ↦ hlog_le i).trans_eq (by simp)
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hη)
  linarith

/-- Under `P.IsConvex`, a uniform interior slack lower bound `sLo ≤ -P.con i (y t)` is
preserved by `weightedAvgIterate γ y T`. -/
theorem neg_con_weightedAvgIterate_ge {d m : ℕ} {P : BarrierProgram d m}
    {γ : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} {sLo : ℝ}
    (hconv : P.IsConvex) (hγ_nn : ∀ t < T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t) (hy : ∀ i, ∀ t < T, sLo ≤ -P.con i (y t)) :
    ∀ i, sLo ≤ -P.con i (weightedAvgIterate γ y T) := by
  intro i
  set S : ℝ := ∑ t ∈ Finset.range T, γ t
  have hjensen := (hconv.2 i).map_sum_le (t := Finset.range T) (w := fun t ↦ γ t / S) (p := y)
    (fun t ht ↦ div_nonneg (hγ_nn t (Finset.mem_range.mp ht)) hγ_sum.le)
    (by rw [← Finset.sum_div, div_self hγ_sum.ne']) (fun _ _ ↦ mem_univ _)
  have hpt : ∑ t ∈ Finset.range T, (γ t / S) • y t = weightedAvgIterate γ y T := by
    rw [weightedAvgIterate_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, div_eq_inv_mul]
  have hbound : ∑ t ∈ Finset.range T, (γ t / S) • P.con i (y t) ≤ -sLo := by
    calc ∑ t ∈ Finset.range T, (γ t / S) • P.con i (y t)
        ≤ ∑ t ∈ Finset.range T, (γ t / S) * (-sLo) := Finset.sum_le_sum fun t ht ↦ by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (by linarith [hy i t (Finset.mem_range.mp ht)])
            (div_nonneg (hγ_nn t (Finset.mem_range.mp ht)) hγ_sum.le)
      _ = (∑ t ∈ Finset.range T, γ t / S) * (-sLo) := by rw [← Finset.sum_mul]
      _ = -sLo := by rw [← Finset.sum_div, div_self hγ_sum.ne', one_mul]
  rw [hpt] at hjensen; linarith

/-- Geometric barrier schedule `η_k = ω ^ k * η₀`. -/
noncomputable def etaSchedule (η₀ ω : ℝ) (k : ℕ) : ℝ := ω ^ k * η₀

/-- Definitional unfolding of `etaSchedule`. -/
theorem etaSchedule_def (η₀ ω : ℝ) : etaSchedule η₀ ω = fun k ↦ ω ^ k * η₀ := rfl

@[simp, grind =]
theorem etaSchedule_apply (η₀ ω : ℝ) (k : ℕ) : etaSchedule η₀ ω k = ω ^ k * η₀ := rfl

/-- Initial value `etaSchedule η₀ ω 0 = η₀`. -/
theorem etaSchedule_zero (η₀ ω : ℝ) : etaSchedule η₀ ω 0 = η₀ := by simp [etaSchedule_apply]

/-- Recurrence `etaSchedule η₀ ω (k + 1) = ω * etaSchedule η₀ ω k`. -/
theorem etaSchedule_succ (η₀ ω : ℝ) (k : ℕ) :
    etaSchedule η₀ ω (k + 1) = ω * etaSchedule η₀ ω k := by
  simp only [etaSchedule_apply, pow_succ']; ring

/-- Positivity of `etaSchedule` for `0 < η₀` and `0 < ω`. -/
theorem etaSchedule_pos {η₀ ω : ℝ} (hη₀ : 0 < η₀) (hω : 0 < ω) (k : ℕ) :
    0 < etaSchedule η₀ ω k := by rw [etaSchedule_apply]; positivity

/-- Antitonicity of `etaSchedule` when `0 ≤ η₀` and `0 ≤ ω ≤ 1`. -/
theorem etaSchedule_antitone {η₀ ω : ℝ} (hη₀ : 0 ≤ η₀) (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1) :
    Antitone (etaSchedule η₀ ω) := fun _ _ hab ↦
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hω₀ hω₁ hab) hη₀

/-- Number of restart rounds `K = ⌈log_{ω⁻¹}(η₀ / η)⌉` (`alg:lb_sgd_str_conv`). -/
noncomputable def totalRounds (ω η₀ η : ℝ) : ℕ :=
  Nat.ceil (Real.log (η₀ / η) / Real.log (ω⁻¹))

/-- Definitional unfolding of `totalRounds`. -/
theorem totalRounds_def (ω : ℝ) :
    totalRounds ω = fun η₀ η ↦ Nat.ceil (Real.log (η₀ / η) / Real.log (ω⁻¹)) := rfl

@[simp, grind =]
theorem totalRounds_apply (ω η₀ η : ℝ) :
    totalRounds ω η₀ η = Nat.ceil (Real.log (η₀ / η) / Real.log (ω⁻¹)) := rfl

/-- At `K = totalRounds ω η₀ η`, the barrier parameter satisfies `etaSchedule η₀ ω K ≤ η`. -/
theorem etaSchedule_totalRounds_le {η₀ ω η : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hω0 : 0 < ω) (hω1 : ω < 1) : etaSchedule η₀ ω (totalRounds ω η₀ η) ≤ η := by
  set K := totalRounds ω η₀ η
  have hlogω : 0 < Real.log (ω⁻¹) := Real.log_pos ((one_lt_inv₀ hω0).mpr hω1)
  have hlog_le : Real.log (η₀ / η) ≤ Real.log ((ω⁻¹) ^ K) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlogω).mp (Nat.le_ceil _)
  have hdiv_le : η₀ / η ≤ (ω ^ K)⁻¹ := by
    simpa only [inv_pow] using (Real.log_le_log_iff (div_pos hη₀ hη) (by positivity)).mp hlog_le
  rw [inv_eq_one_div, div_le_div_iff₀ hη (pow_pos hω0 K), one_mul] at hdiv_le
  rw [etaSchedule_apply]; linarith

/-- Lower bound `ω * η ≤ etaSchedule η₀ ω (totalRounds ω η₀ η)` showing the schedule overshoots
`η` by at most a factor of `ω`. -/
theorem mul_le_etaSchedule_totalRounds {η₀ ω η : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hη_le : η ≤ η₀) (hω0 : 0 < ω) (hω1 : ω < 1) :
    ω * η ≤ etaSchedule η₀ ω (totalRounds ω η₀ η) := by
  set K := totalRounds ω η₀ η
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0, etaSchedule_zero]; exact (mul_le_of_le_one_left hη.le hω1.le).trans hη_le
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
    have hlt_real : (k : ℝ) < Real.log (η₀ / η) / Real.log (ω⁻¹) := by
      by_contra! hle; have hceil : K ≤ k := Nat.ceil_le.mpr hle; omega
    have hlogω : 0 < Real.log (ω⁻¹) := Real.log_pos ((one_lt_inv₀ hω0).mpr hω1)
    have hlog_lt : Real.log ((ω⁻¹) ^ k) < Real.log (η₀ / η) := by
      rw [Real.log_pow]; exact (lt_div_iff₀ hlogω).mp hlt_real
    have hpow_lt : (ω ^ k)⁻¹ < η₀ / η := by
      simpa only [inv_pow] using (Real.log_lt_log_iff (by positivity) (div_pos hη₀ hη)).mp hlog_lt
    rw [inv_eq_one_div, div_lt_div_iff₀ (pow_pos hω0 k) hη, one_mul, mul_comm] at hpow_lt
    rw [hk, etaSchedule_succ, etaSchedule_apply]
    exact mul_le_mul_of_nonneg_left hpow_lt.le hω0.le

/-- Upper bound `(totalRounds ω η₀ η : ℝ) ≤ Real.log (η₀ / η) / Real.log (ω⁻¹) + 1` when
`η ≤ η₀` and `0 < ω < 1`. -/
theorem totalRounds_le {η₀ ω η : ℝ} (hη : 0 < η) (hη_le : η ≤ η₀) (hω0 : 0 < ω) (hω1 : ω < 1) :
    (totalRounds ω η₀ η : ℝ) ≤ Real.log (η₀ / η) / Real.log (ω⁻¹) + 1 := by
  have hlogω : 0 < Real.log (ω⁻¹) := Real.log_pos ((one_lt_inv₀ hω0).mpr hω1)
  have hlog_nn : 0 ≤ Real.log (η₀ / η) := Real.log_nonneg ((one_le_div hη).mpr hη_le)
  exact (Nat.ceil_lt_add_one (div_nonneg hlog_nn hlogω.le)).le

end BarrierShiftAndSchedule

/-! ### 3. Multi-Round Inductive Convergence (`alg:lb_sgd_str_conv`, `thm:str-convex`) -/

section MultiRoundConvergence

/-- Antitonicity of `gammaLowerConst` in `η`: shrinking `η` increases `gammaLowerConst`. -/
theorem gammaLowerConst_le_of_le {m : ℕ} {c K M η₁ η₂ : ℝ} (hc : 0 ≤ c) (hK : 0 < K)
    (hM : 0 ≤ M) (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₂) :
    gammaLowerConst m c K M η₂ ≤ gammaLowerConst m c K M η₁ := by
  rw [gammaLowerConst_apply, gammaLowerConst_apply]
  exact div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_left (by positivity))
    (max_le_max (by gcongr) (by gcongr))

/-- Upper bound `4 * boundaryConstC l K m / boundaryBarC l K m` on `ω` ensuring the round-end
concavity slack bound `2 * c * η_k` satisfies the restart keeping-distance invariant
`(boundaryBarC l K m / 2) * η_{k+1}`. -/
noncomputable def strConvexRoundSlackBound (l K : ℝ) (m : ℕ) : ℝ :=
  4 * boundaryConstC l K m / boundaryBarC l K m

/-- Definitional unfolding of `strConvexRoundSlackBound`. -/
theorem strConvexRoundSlackBound_def (l K : ℝ) :
    strConvexRoundSlackBound l K = fun m ↦ 4 * boundaryConstC l K m / boundaryBarC l K m := rfl

@[simp, grind =]
theorem strConvexRoundSlackBound_apply (l K : ℝ) (m : ℕ) :
    strConvexRoundSlackBound l K m = 4 * boundaryConstC l K m / boundaryBarC l K m := rfl

/-- Positivity of `strConvexRoundSlackBound` when `0 < l` and `0 < K`. -/
theorem strConvexRoundSlackBound_pos {l K : ℝ} (hl : 0 < l) (hK : 0 < K) (m : ℕ) :
    0 < strConvexRoundSlackBound l K m := by
  rw [strConvexRoundSlackBound_apply]
  have hc := boundaryConstC_pos hl hK m
  have hbar := boundaryBarC_pos hl hK m
  positivity

/-- For `m ≥ 1`, `0 < l ≤ K`, and `0 < K`, `strConvexRoundSlackBound l K m ≤ 1 / 2 < 1`. -/
theorem strConvexRoundSlackBound_le_half {l K : ℝ} (hl : 0 < l) (hK : 0 < K) (hlK : l ≤ K)
    {m : ℕ} (hm : 0 < m) : strConvexRoundSlackBound l K m ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set barC := boundaryBarC l K (k + 1)
  have hbar_pos : 0 < barC := boundaryBarC_pos hl hK (k + 1)
  have hbar_le : barC ≤ 1 := boundaryBarC_le_one hK.le hlK (k + 1)
  rw [strConvexRoundSlackBound_apply, boundaryConstC_apply, pow_succ']
  have hpow : (barC / 4) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  calc 4 * ((1 / 2 : ℝ) * ((barC / 4) * (barC / 4) ^ k)) / barC
      = ((barC / 4) ^ k) / 2 := by field_simp [hbar_pos.ne']
    _ ≤ 1 / 2 := div_le_div_of_nonneg_right hpow zero_le_two

/-- Slack handoff inequality: when `0 < ω ≤ strConvexRoundSlackBound l K m`,
`(boundaryBarC l K m / 2) * (ω * η) ≤ 2 * boundaryConstC l K m * η`. -/
theorem two_mul_boundaryConstC_ge_of_le_strConvexRoundSlackBound {l K η ω : ℝ} {m : ℕ}
    (hl : 0 < l) (hK : 0 < K) (hη : 0 ≤ η) (hω : ω ≤ strConvexRoundSlackBound l K m) :
    (boundaryBarC l K m / 2) * (ω * η) ≤ 2 * boundaryConstC l K m * η := by
  have hbar_pos : 0 < boundaryBarC l K m := boundaryBarC_pos hl hK m
  rw [strConvexRoundSlackBound_apply] at hω
  have hmul := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ (boundaryBarC l K m / 2) * η)
  have hcalc : (boundaryBarC l K m / 2) * η * (4 * boundaryConstC l K m / boundaryBarC l K m) =
      2 * boundaryConstC l K m * η := by field_simp [hbar_pos.ne']; ring
  linarith

private lemma single_round_good_of_good {d m : ℕ} [NeZero m] {P : BarrierProgram d m}
    {R β ρ l Kgrad L₀ M₀ Mmax η C : ℝ} {L M : Fin m → ℝ}
    {xEta : EuclideanSpace ℝ (Fin d)} (x g g₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Fin m → EuclideanSpace ℝ (Fin d)) (barAlpha alphaLow thetaHat : ℕ → Fin m → ℝ)
    (T : ℕ) (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hconv : P.IsConvex) (hMmax₀ : M₀ ≤ Mmax) (hMmax : ∀ i, M i ≤ Mmax)
    (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad) (hL_K : ∀ i, L i ≤ Kgrad)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hC_pos : 0 < C)
    (hC_le : C ≤ gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η)
    (hT_pos : 0 < T) (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hx_init : ∀ i, (boundaryBarC l Kgrad m / 2) * η ≤ -P.con i (x 0))
    (hstep_eq : ∀ t < T,
      x (t + 1) = x t - adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t) • g t)
    (hg_eq : ∀ t < T, g t = lbGradEst η (g₀ t) (gCon t) (barAlpha t))
    (hgood : ∀ t < T,
      (∀ i, (-P.con i (x t)) / 2 ≤ alphaLow t i ∧ alphaLow t i ≤ -P.con i (x t)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x t)) (g t)| ≤ thetaHat t i) ∧
      ‖g₀ t‖ ≤ Kgrad ∧ (∀ i, ‖gCon t i‖ ≤ Kgrad) ∧
      (∀ i ∈ P.approxActiveSet ρ (x t),
        ‖gCon t i - ∇ (P.con i) (x t)‖ ≤ (-P.con i (x t)) * Kgrad / η) ∧
      (∀ i, |barAlpha t i - (-P.con i (x t))| ≤
        min ((-P.con i (x t)) / 2) ((-P.con i (x t)) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat t i| ≤ Kgrad) ∧ ‖g t - P.logBarrierGrad η (x t)‖ ≤ η / (2 * R))
    (hT_bd : ‖x 0 - xEta‖ ^ 2 / (C * η ^ 2) ≤ (T : ℝ)) :
    let γ := fun t ↦ adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t)
    let xHat := weightedAvgIterate γ (fun t ↦ x (t + 1)) T
    (∀ t ≤ T, x t ∈ P.strictFeasibleSet) ∧
      (∀ t ≤ T, ∀ i, 2 * boundaryConstC l Kgrad m * η ≤ -P.con i (x t)) ∧
      xHat ∈ P.strictFeasibleSet ∧
      (∀ i, 2 * boundaryConstC l Kgrad m * η ≤ -P.con i xHat) ∧
      P.logBarrier η xHat - P.logBarrier η xEta ≤ η := by
  set c := boundaryConstC l Kgrad m
  have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  have hkd := forall_alphaLow_ge_of_good x g g₀ gCon barAlpha alphaLow thetaHat T hx_init
    hcon_cont hls hmfcq hη hηρ hKgrad hlK hL_K hstep_eq hg_eq (fun t ht ↦ (hgood t ht).1)
    (fun t ht ↦ (hgood t ht).2.1) (fun t ht ↦ (hgood t ht).2.2.1)
    (fun t ht ↦ (hgood t ht).2.2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.2.1)
    (fun t ht ↦ (hgood t ht).2.2.2.2.2.1)
  let γ : ℕ → ℝ := fun t ↦ adaptiveGamma η M₀ M (alphaLow t) (thetaHat t) (g t)
  have hγ_low : ∀ t < T, C * η ≤ γ t := fun t ht ↦ by
    have hbar_ge : ∀ i, c * η ≤ barAlpha t i := fun i ↦ by
      linarith [hkd.2.1 t ht.le i,
        (abs_le.mp (((hgood t ht).2.2.2.2.2.1 i).trans (min_le_left _ _))).1]
    have hg_norm : ‖g t‖ ≤ Kgrad * (1 + (m : ℝ) / c) := by
      rw [hg_eq t ht]
      exact norm_lbGradEst_le hη hc_pos (hgood t ht).2.2.1 (hgood t ht).2.2.2.1 hbar_ge
    exact (mul_le_mul_of_nonneg_right hC_le hη.le).trans
      (adaptiveGamma_ge_gammaLowerConst_mul hη hc_pos hKgrad hls.2.1 hMmax₀ hls.2.2.2.1 hMmax
        (hkd.2.2 t ht) (hgood t ht).2.2.2.2.2.2.1 hg_norm)
  have hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹ := fun t ht ↦ by
    have hα_pos : ∀ i, 0 < alphaLow t i := fun i ↦
      lt_of_lt_of_le (mul_pos hc_pos hη) (hkd.2.2 t ht i)
    have hm2_mono := localSmoothConst_le_of_le (M₀ := M₀) hη.le
      (fun i ↦ (hls.2.2.2.1 i).le) hα_pos (fun i ↦ ((hgood t ht).1 i).2)
      (fun i ↦ ((hgood t ht).2.1 i).trans (le_abs_self _))
    have hm2_pos := localSmoothConst_pos (theta := fun i ↦ dirProj (∇ (P.con i) (x t)) (g t))
      hls.2.1 hη.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hkd.1 t ht.le i))
    exact (adaptiveGamma_le_inv_localSmoothConst hα_pos (g t)).trans (inv_anti₀ hm2_pos hm2_mono)
  have hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i) :=
    fun t ht i ↦ by
      have hα_pos : ∀ j, 0 < alphaLow t j := fun j ↦
        lt_of_lt_of_le (mul_pos hc_pos hη) (hkd.2.2 t ht j)
      exact (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos (g t) i).trans
        (stepSafetyBound_mono (hα_pos i) ((hgood t ht).1 i).2
          (((hgood t ht).2.1 i).trans (le_abs_self _)) (hls.2.2.2.1 i))
  have hR : ∀ t < T, ‖x (t + 1) - xEta‖ ≤ R := fun t ht ↦
    hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet (hkd.1 (t + 1) ht)) _
      (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
  have hround := convex_round_convergence_of_good hconv hη hC_pos hdiam.1 hT_pos hcon_cont hls
    hkd.1 hxEta_mem hstep_eq hγ_low hγ_m2 hstep hR (fun t ht ↦ (hgood t ht).2.2.2.2.2.2.2) hT_bd
  have hγ_nn : ∀ t < T, 0 ≤ γ t := fun t ht ↦ le_trans (by positivity) (hγ_low t ht)
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hsum_ge : (T : ℝ) * (C * η) ≤ ∑ t ∈ Finset.range T, γ t :=
    (Finset.sum_le_sum fun t ht ↦ hγ_low t (Finset.mem_range.mp ht)).trans_eq' (by simp)
  have hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t := lt_of_lt_of_le (by positivity) hsum_ge
  have hslack_avg := neg_con_weightedAvgIterate_ge hconv hγ_nn hγ_sum
    (fun i t ht ↦ hkd.2.1 (t + 1) ht i) (y := fun t ↦ x (t + 1))
  exact ⟨hkd.1, hkd.2.1, hround.1, hslack_avg, hround.2⟩

/-- **Deterministic multi-round strongly-convex convergence (`alg:lb_sgd_str_conv`,
`thm:str-convex` Steps 1–2)**: under `0 < η₀ ≤ ρ`, `η₀ ≤ β / 2`, `∀ i, L i ≤ Kgrad`,
`0 < ω ≤ strConvexRoundSlackBound`, strong convexity at the final parameter `etaSchedule η₀ ω K`,
good-step keeping-distance and accuracy conditions across rounds `0..K`, and the repaired
round-length bounds, every round `k ≤ K` preserves strict feasibility, the `2 * c * η_k` slack
invariant, and achieves `P.logBarrier η_k (xHat k) - P.logBarrier η_k (xEta k) ≤ η_k`. -/
theorem strConvex_rounds_convergence_of_good {d m : ℕ} [NeZero d] [NeZero m]
    {P : BarrierProgram d m} {R β ρ l Kgrad L₀ M₀ Lmax Mmax βHat η₀ ω μ : ℝ}
    {L M : Fin m → ℝ} {xSafe : EuclideanSpace ℝ (Fin d)}
    (xEta : ℕ → EuclideanSpace ℝ (Fin d)) (x g g₀ : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → ℕ → Fin m → ℝ) (T : ℕ → ℕ) (K : ℕ)
    (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax) (hMmax₀ : M₀ ≤ Mmax)
    (hMmax : ∀ i, M i ≤ Mmax) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad) (hL_K : ∀ i, L i ≤ Kgrad)
    (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2)
    (hω_pos : 0 < ω) (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hT_pos : ∀ k ≤ K, 0 < T k)
    (hx0_low : ∀ i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i (x 0 0))
    (hrestart : ∀ k < K,
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t)
      x (k + 1) 0 = weightedAvgIterate γk (fun t ↦ x k (t + 1)) (T k))
    (hstep_eq : ∀ k ≤ K, ∀ t < T k,
      let ηk := etaSchedule η₀ ω k
      x k (t + 1) =
        x k t - adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t) • g k t)
    (hg_eq : ∀ k ≤ K, ∀ t < T k,
      g k t = lbGradEst (etaSchedule η₀ ω k) (g₀ k t) (gCon k t) (barAlpha k t))
    (hgood : ∀ k ≤ K, ∀ t < T k,
      let ηk := etaSchedule η₀ ω k
      (∀ i, (-P.con i (x k t)) / 2 ≤ alphaLow k t i ∧ alphaLow k t i ≤ -P.con i (x k t)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x k t)) (g k t)| ≤ thetaHat k t i) ∧
      ‖g₀ k t‖ ≤ Kgrad ∧ (∀ i, ‖gCon k t i‖ ≤ Kgrad) ∧
      (∀ i ∈ P.approxActiveSet ρ (x k t),
        ‖gCon k t i - ∇ (P.con i) (x k t)‖ ≤ (-P.con i (x k t)) * Kgrad / ηk) ∧
      (∀ i, |barAlpha k t i - (-P.con i (x k t))| ≤
        min ((-P.con i (x k t)) / 2) ((-P.con i (x k t)) ^ 2 / (2 * ηk))) ∧
      (∀ i, |thetaHat k t i| ≤ Kgrad) ∧ ‖g k t - P.logBarrierGrad ηk (x k t)‖ ≤ ηk / (2 * R))
    (hT0 : ‖x 0 0 - xEta 0‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k
      let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ)) :
    ∀ k ≤ K,
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t)
      let xHat := weightedAvgIterate γk (fun t ↦ x k (t + 1)) (T k)
      xHat ∈ P.strictFeasibleSet ∧
        (∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i xHat) ∧
        P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk := by
  set c := boundaryConstC l Kgrad m
  set C := gammaLowerConst m c Kgrad Mmax η₀
  have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos hKgrad (hls.2.1.le.trans hMmax₀) hη₀_pos.le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hω_lt1 : ω < 1 :=
    lt_of_le_of_lt (hω_le.trans (strConvexRoundSlackBound_le_half hmfcq.2.2.1 hKgrad hlK hm_pos))
      (by norm_num)
  have hη_pos : ∀ k, 0 < etaSchedule η₀ ω k := fun k ↦ etaSchedule_pos hη₀_pos hω_pos k
  have hη_le0 : ∀ k, etaSchedule η₀ ω k ≤ η₀ := fun k ↦ by
    simpa only [etaSchedule_zero] using
      etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le (Nat.zero_le k)
  have hsingle : ∀ k ≤ K,
      (∀ i, (boundaryBarC l Kgrad m / 2) * etaSchedule η₀ ω k ≤ -P.con i (x k 0)) →
      (‖x k 0 - xEta k‖ ^ 2 / (C * (etaSchedule η₀ ω k) ^ 2) ≤ (T k : ℝ)) →
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t)
      let xHat := weightedAvgIterate γk (fun t ↦ x k (t + 1)) (T k)
      xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * c * ηk ≤ -P.con i xHat) ∧
        P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk := fun k hk hx_init hTk_bd ↦ by
    have hr := single_round_good_of_good (x k) (g k) (g₀ k) (gCon k) (barAlpha k) (alphaLow k)
      (thetaHat k) (T k) hdiam hcon_cont hls hmfcq hconv hMmax₀ hMmax hKgrad hlK hL_K
      (hη_pos k) ((hη_le0 k).trans hη₀ρ) hC_pos
      (gammaLowerConst_le_of_le hc_pos.le hKgrad (hls.2.1.le.trans hMmax₀) (hη_pos k).le
        (hη_le0 k))
      (hT_pos k hk) (hxEta_mem k hk) hx_init (hstep_eq k hk) (hg_eq k hk) (hgood k hk) hTk_bd
    exact ⟨hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  intro k; induction k with
  | zero =>
    intro hk
    simpa only [etaSchedule_zero] using hsingle 0 hk
      (by simpa only [etaSchedule_zero] using hx0_low)
      (by simpa only [etaSchedule_zero] using hT0)
  | succ k ih =>
    intro hk
    have hk_le : k ≤ K := Nat.le_of_succ_le hk
    have hprev := ih hk_le; dsimp only at hprev
    set ηk := etaSchedule η₀ ω k; set ηnext := etaSchedule η₀ ω (k + 1)
    set γk : ℕ → ℝ := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t)
    set xHat_k := weightedAvgIterate γk (fun t ↦ x k (t + 1)) (T k)
    have hinit : ∀ i, (boundaryBarC l Kgrad m / 2) * ηnext ≤ -P.con i (x (k + 1) 0) := fun i ↦ by
      rw [hrestart k hk, show ηnext = ω * ηk from etaSchedule_succ η₀ ω k]
      exact (two_mul_boundaryConstC_ge_of_le_strConvexRoundSlackBound hmfcq.2.2.1 hKgrad
        (hη_pos k).le hω_le).trans (hprev.2.1 i)
    have hηnext_pos : 0 < ηnext := hη_pos (k + 1)
    have hxEta_slack := P.logBarrier_min_slack_ge hdiam hls hsafe hconv hcon_cont hLmax₀ hLmax
      hηnext_pos ((hη_le0 (k + 1)).trans hη₀_le) (hxEta_mem (k + 1) hk) (hxEta_min (k + 1) hk)
    have hLmax_pos : 0 < Lmax := hls.1.trans_le hLmax₀
    have hslack_pos : 0 < ηnext * β / (2 * (m : ℝ) * Lmax * R) := by
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hR := hdiam.1; have hβ := hsafe.1; positivity
    have hshift := logBarrier_shift_sub_le (η₀ := ηk) (η₁ := ηnext) (βHat := βHat)
      (slackLow := ηnext * β / (2 * (m : ℝ) * Lmax * R))
      (etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le (Nat.le_succ k)) hslack_pos hprev.1
      (hxEta_mem (k + 1) hk) (hxEta_min k hk_le)
      (fun i ↦ hβHat i xHat_k (P.strictFeasibleSet_subset_feasibleSet hprev.1)) hxEta_slack
    have hratio : βHat / (ηnext * β / (2 * (m : ℝ) * Lmax * R)) =
        2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β) := by
      have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hηnext_pos.ne', hsafe.1.ne', hm_r, hLmax_pos.ne', hdiam.1.ne']
    have hsub_next : P.logBarrier ηnext xHat_k - P.logBarrier ηnext (xEta (k + 1)) ≤
        ηk * (1 + (m : ℝ) * (1 - ω) *
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) := by
      rw [hratio, show ηk - ηnext = ηk * (1 - ω) by
        rw [show ηnext = ω * ηk from etaSchedule_succ η₀ ω k]; ring] at hshift
      linarith [hprev.2.2]
    have hstrong_next := strongConvexOn_logBarrier_of_le hconv
      (etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le hk) hstrong
    have hsq_le := norm_sub_sq_le_of_isMinOn_strongConvexOn hstrong_next hμ (hxEta_mem (k + 1) hk)
      hprev.1 (hxEta_min (k + 1) hk)
    have hT_next : ‖x (k + 1) 0 - xEta (k + 1)‖ ^ 2 / (C * ηnext ^ 2) ≤ (T (k + 1) : ℝ) := by
      rw [hrestart k hk]
      have h1 : ‖xHat_k - xEta (k + 1)‖ ^ 2 ≤ (2 * ηk / μ) * (1 + (m : ℝ) * (1 - ω) *
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) :=
        hsq_le.trans ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsub_next zero_le_two) hμ.le).trans_eq (by ring))
      exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by ring)).trans (hTk k hk)
    exact hsingle (k + 1) hk hinit hT_next

/-- Primal objective suboptimality corollary of `strConvex_rounds_convergence_of_good`
(`thm:str-convex` + `lemma:connection`). -/
theorem strConvex_obj_sub_min_le_of_good {d m : ℕ} [NeZero d] [NeZero m]
    {P : BarrierProgram d m} {R β ρ l Kgrad L₀ M₀ Lmax Mmax βHat η₀ ω μ : ℝ}
    {L M : Fin m → ℝ} {xSafe xStar : EuclideanSpace ℝ (Fin d)}
    (xEta : ℕ → EuclideanSpace ℝ (Fin d)) (x g g₀ : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → ℕ → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → ℕ → Fin m → ℝ) (T : ℕ → ℕ) (K : ℕ)
    (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax) (hMmax₀ : M₀ ≤ Mmax)
    (hMmax : ∀ i, M i ≤ Mmax) (hβHat_pos : 0 < βHat)
    (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad) (hL_K : ∀ i, L i ≤ Kgrad)
    (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2) (hω_pos : 0 < ω)
    (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hT_pos : ∀ k ≤ K, 0 < T k)
    (hx0_low : ∀ i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i (x 0 0))
    (hrestart : ∀ k < K,
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t)
      x (k + 1) 0 = weightedAvgIterate γk (fun t ↦ x k (t + 1)) (T k))
    (hstep_eq : ∀ k ≤ K, ∀ t < T k,
      let ηk := etaSchedule η₀ ω k
      x k (t + 1) =
        x k t - adaptiveGamma ηk M₀ M (alphaLow k t) (thetaHat k t) (g k t) • g k t)
    (hg_eq : ∀ k ≤ K, ∀ t < T k,
      g k t = lbGradEst (etaSchedule η₀ ω k) (g₀ k t) (gCon k t) (barAlpha k t))
    (hgood : ∀ k ≤ K, ∀ t < T k,
      let ηk := etaSchedule η₀ ω k
      (∀ i, (-P.con i (x k t)) / 2 ≤ alphaLow k t i ∧ alphaLow k t i ≤ -P.con i (x k t)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x k t)) (g k t)| ≤ thetaHat k t i) ∧
      ‖g₀ k t‖ ≤ Kgrad ∧ (∀ i, ‖gCon k t i‖ ≤ Kgrad) ∧
      (∀ i ∈ P.approxActiveSet ρ (x k t),
        ‖gCon k t i - ∇ (P.con i) (x k t)‖ ≤ (-P.con i (x k t)) * Kgrad / ηk) ∧
      (∀ i, |barAlpha k t i - (-P.con i (x k t))| ≤
        min ((-P.con i (x k t)) / 2) ((-P.con i (x k t)) ^ 2 / (2 * ηk))) ∧
      (∀ i, |thetaHat k t i| ≤ Kgrad) ∧ ‖g k t - P.logBarrierGrad ηk (x k t)‖ ≤ ηk / (2 * R))
    (hT0 : ‖x 0 0 - xEta 0‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k
      let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ)) :
    let ηK := etaSchedule η₀ ω K
    let γK := fun t ↦ adaptiveGamma ηK M₀ M (alphaLow K t) (thetaHat K t) (g K t)
    let xHatK := weightedAvgIterate γK (fun t ↦ x K (t + 1)) (T K)
    P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
      ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hω_lt1 : ω < 1 :=
    lt_of_le_of_lt (hω_le.trans (strConvexRoundSlackBound_le_half hmfcq.2.2.1 hKgrad hlK hm_pos))
      (by norm_num)
  have hrounds := strConvex_rounds_convergence_of_good xEta x g g₀ gCon barAlpha alphaLow thetaHat
    T K hdiam hcon_cont hls hsafe hmfcq hconv hLmax₀ hLmax hMmax₀ hMmax hβHat hKgrad hlK hL_K
    hη₀_pos hη₀ρ hη₀_le hω_pos hω_le hμ hstrong hxEta_mem hxEta_min hT_pos hx0_low hrestart
    hstep_eq hg_eq hgood hT0 hTk K le_rfl
  have hηK_le : etaSchedule η₀ ω K ≤ β / 2 :=
    ((etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le (Nat.zero_le K)).trans_eq
      (etaSchedule_zero η₀ ω)).trans hη₀_le
  exact P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont hLmax₀ hLmax
    hβHat_pos hβHat (etaSchedule_pos hη₀_pos hω_pos K) hηK_le (hxEta_mem K le_rfl)
    (hxEta_min K le_rfl) hxStar_mem hrounds.1 hrounds.2.2

end MultiRoundConvergence

/-! ### 4. Total Complexity and High-Probability Convergence -/

section ComplexityAndProb

private lemma strConvex_round_iters_le (m K : ℕ) (T : ℕ → ℕ)
    {η₀ ω η μ C Lmax R βHat β : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hη_le : η ≤ etaSchedule η₀ ω K) (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hLmax : 0 < Lmax) (hR : 0 < R) (hβHat : 0 < βHat) (hβ : 0 < β)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hTk : ∀ k ∈ Finset.Icc 1 K,
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1) :
    ∀ k ∈ Finset.Icc 1 K,
      0 ≤ Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) ∧
      (T k : ℝ) ≤ (2 * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C * η)) + 1 := by
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
  have hηk_pos : 0 < etaSchedule η₀ ω k := etaSchedule_pos hη₀ hω0 k
  have hη_le_k : η ≤ etaSchedule η₀ ω k :=
    hη_le.trans (etaSchedule_antitone hη₀.le hω0.le hω1.le hkK)
  have hηk_le1 : etaSchedule η₀ ω k ≤ etaSchedule η₀ ω 1 :=
    etaSchedule_antitone hη₀.le hω0.le hω1.le hk1
  have hprev_eq : etaSchedule η₀ ω k = ω * etaSchedule η₀ ω (k - 1) := by
    have h := etaSchedule_succ η₀ ω (k - 1); rwa [Nat.sub_add_cancel hk1] at h
  have hcoeff_le : 2 * etaSchedule η₀ ω (k - 1) / (μ * C * (etaSchedule η₀ ω k) ^ 2) ≤
      2 / (ω * μ * C * η) := by
    rw [show 2 * etaSchedule η₀ ω (k - 1) / (μ * C * (etaSchedule η₀ ω k) ^ 2) =
      2 / (ω * μ * C * etaSchedule η₀ ω k) by
        rw [hprev_eq]
        field_simp [hω0.ne', hμ.ne', hC.ne', (etaSchedule_pos hη₀ hω0 (k - 1)).ne']]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left hη_le_k (by positivity))
  have harg_k : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω k * β) :=
    harg_ge.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hηk_pos hβ)
      (mul_le_mul_of_nonneg_right hηk_le1 hβ.le))
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω k * β)) :=
    Real.log_nonneg harg_k
  have hlog_le : Real.log (2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω k * β)) ≤
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one harg_k)
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hη hβ)
        (mul_le_mul_of_nonneg_right hη_le_k hβ.le))
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω1.le
  have hfac_nn : 0 ≤ 1 + (m : ℝ) * (1 - ω) *
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω k * β)) := by positivity
  have hfac_le : 1 + (m : ℝ) * (1 - ω) *
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω k * β)) ≤
      1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by gcongr
  refine ⟨hlog_nn.trans hlog_le, ?_⟩
  exact (hTk k hk).trans ((add_le_add (mul_le_mul hcoeff_le hfac_le hfac_nn (by positivity))
    le_rfl).trans_eq (by ring))

/-- Total iteration complexity bound across rounds `0..K`:
`T 0 + ∑ k ∈ Finset.Icc 1 K, T k ≤ O(K / (μ * η))` whenever `η ≤ etaSchedule η₀ ω K`. -/
theorem strConvex_total_iters_le (m K : ℕ) (T : ℕ → ℕ)
    {η₀ ω η μ C initSq Lmax R βHat β : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hη_le : η ≤ etaSchedule η₀ ω K) (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hLmax : 0 < Lmax) (hR : 0 < R) (hβHat : 0 < βHat) (hβ : 0 < β)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hT0 : (T 0 : ℝ) ≤ initSq / (C * η₀ ^ 2) + 1)
    (hTk : ∀ k ∈ Finset.Icc 1 K,
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1) :
    (T 0 : ℝ) + ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) ≤ (initSq / (C * η₀ ^ 2) + 1) +
      (K : ℝ) * ((2 * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C * η)) + 1) := by
  have hterm := strConvex_round_iters_le m K T hη₀ hη hη_le hω0 hω1 hμ hC hLmax hR hβHat hβ
    harg_ge hTk
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) ≤ (K : ℝ) * ((2 * (1 + (m : ℝ) * (1 - ω) *
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C * η)) + 1) := by
    calc ∑ k ∈ Finset.Icc 1 K, (T k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 K, ((2 * (1 + (m : ℝ) * (1 - ω) *
            Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C * η)) + 1) :=
          Finset.sum_le_sum fun k hk ↦ (hterm k hk).2
      _ = (K : ℝ) * ((2 * (1 + (m : ℝ) * (1 - ω) *
            Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C * η)) + 1) := by
          simp [Nat.card_Icc]; ring
  linarith

/-- Explicit `O(log_{ω⁻¹}(η₀ / η) / (μ * η))` iteration bound at `K = totalRounds ω η₀ η`. -/
theorem strConvex_total_iters_totalRounds_le (m : ℕ) (T : ℕ → ℕ)
    {η₀ ω η μ C initSq Lmax R βHat β : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η) (hη_le : η ≤ η₀)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hLmax : 0 < Lmax) (hR : 0 < R) (hβHat : 0 < βHat) (hβ : 0 < β)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hT0 : (T 0 : ℝ) ≤ initSq / (C * η₀ ^ 2) + 1)
    (hTk : ∀ k ∈ Finset.Icc 1 (totalRounds ω η₀ η),
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1) :
    (T 0 : ℝ) + ∑ k ∈ Finset.Icc 1 (totalRounds ω η₀ η), (T k : ℝ) ≤
      (initSq / (C * η₀ ^ 2) + 1) + (Real.log (η₀ / η) / Real.log (ω⁻¹) + 1) *
        ((2 * (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat /
          (ω * η * β))) / (ω ^ 2 * μ * C * η)) + 1) := by
  have hωη_pos : 0 < ω * η := mul_pos hω0 hη
  have h1 := strConvex_total_iters_le m (totalRounds ω η₀ η) T (η := ω * η) hη₀ hωη_pos
    (mul_le_etaSchedule_totalRounds hη₀ hη hη_le hω0 hω1) hω0 hω1 hμ hC hLmax hR hβHat hβ
    harg_ge hT0 hTk
  have hK_le := totalRounds_le hη hη_le hω0 hω1
  have hη1_ge : ω * η ≤ etaSchedule η₀ ω 1 := by
    rcases Nat.eq_zero_or_pos (totalRounds ω η₀ η) with h0 | hpos
    · rw [etaSchedule_succ, etaSchedule_zero]; exact mul_le_mul_of_nonneg_left hη_le hω0.le
    · exact (mul_le_etaSchedule_totalRounds hη₀ hη hη_le hω0 hω1).trans
        (etaSchedule_antitone hη₀.le hω0.le hω1.le hpos)
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ω * η * β)) :=
    Real.log_nonneg (harg_ge.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hωη_pos hβ)
      (mul_le_mul_of_nonneg_right hη1_ge hβ.le)))
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω1.le
  have hfac_nn : 0 ≤ (2 * (1 + (m : ℝ) * (1 - ω) *
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ω * η * β))) / (ω ^ 2 * μ * C * η)) + 1 := by
    positivity
  rw [show (2 * (1 + (m : ℝ) * (1 - ω) *
      Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ω * η * β))) / (ω * μ * C * (ω * η))) + 1 =
      (2 * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ω * η * β))) / (ω ^ 2 * μ * C * η)) + 1 by
    ring] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_le hfac_nn))

/-- Total `Õ(K / (μ * η⁵))` first-order oracle sample complexity across rounds `0..K` when
`n k ≤ Cbatch / (η_k)⁴` (`thm:str-convex`). -/
theorem strConvex_total_samples_le (m K : ℕ) (T n : ℕ → ℕ)
    {η₀ ω η μ C Cbatch initSq Lmax R βHat β : ℝ} (hη₀ : 0 < η₀) (hη : 0 < η)
    (hη_le : η ≤ etaSchedule η₀ ω K) (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hC : 0 < C)
    (hCbatch : 0 ≤ Cbatch) (hLmax : 0 < Lmax) (hR : 0 < R) (hβHat : 0 < βHat) (hβ : 0 < β)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hT0 : (T 0 : ℝ) ≤ initSq / (C * η₀ ^ 2) + 1)
    (hTk : ∀ k ∈ Finset.Icc 1 K,
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1)
    (hn : ∀ k ≤ K, (n k : ℝ) ≤ Cbatch / (etaSchedule η₀ ω k) ^ 4) :
    (T 0 : ℝ) * (n 0 : ℝ) + ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) * (n k : ℝ) ≤
      (initSq / (C * η₀ ^ 2) + 1) * (Cbatch / η₀ ^ 4) +
        (K : ℝ) * (((2 * (1 + (m : ℝ) * (1 - ω) *
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C) + η) *
            Cbatch) / η ^ 5) := by
  have hT0_n0 : (T 0 : ℝ) * (n 0 : ℝ) ≤ (initSq / (C * η₀ ^ 2) + 1) * (Cbatch / η₀ ^ 4) :=
    mul_le_mul hT0 (by simpa only [etaSchedule_zero] using hn 0 (Nat.zero_le K))
      (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hT0)
  have hiter := strConvex_round_iters_le m K T hη₀ hη hη_le hω0 hω1 hμ hC hLmax hR hβHat hβ
    harg_ge hTk
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω1.le
  have hterm : ∀ k ∈ Finset.Icc 1 K, (T k : ℝ) * (n k : ℝ) ≤
      ((2 * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C) + η) *
          Cbatch) / η ^ 5 := fun k hk ↦ by
    have hlog_η_nn := (hiter k hk).1
    have hnk_le : (n k : ℝ) ≤ Cbatch / η ^ 4 :=
      (hn k (Finset.mem_Icc.mp hk).2).trans (div_le_div_of_nonneg_left hCbatch (pow_pos hη 4)
        (pow_le_pow_left₀ hη.le
          (hη_le.trans (etaSchedule_antitone hη₀.le hω0.le hω1.le (Finset.mem_Icc.mp hk).2)) 4))
    refine (mul_le_mul (hiter k hk).2 hnk_le (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    field_simp [hω0.ne', hμ.ne', hC.ne', hη.ne']
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) * (n k : ℝ) ≤
      (K : ℝ) * (((2 * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C) + η) *
          Cbatch) / η ^ 5) :=
    (Finset.sum_le_sum hterm).trans_eq (by simp [Nat.card_Icc])
  linarith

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

/-- Single-round high-probability lifting (`thm:str-convex`): given a previous round iterate
`xHatPrev` satisfying the keeping-distance slack invariant `2 * c * ηPrev ≤ -P.con i xHatPrev`
and barrier suboptimality `P.logBarrier ηPrev xHatPrev - P.logBarrier ηPrev xEtaPrev ≤ ηPrev`,
running one round of `LB-SGD` at `η = ω * ηPrev` succeeds with probability
`≥ 1 - T * δStep`. -/
theorem probReal_strConvex_round_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    {P : BarrierProgram d m} {R β ρ l Kgrad L₀ M₀ Lmax Mmax βHat ηPrev ω μ : ℝ}
    {L M : Fin m → ℝ} {xSafe xHatPrev xEtaPrev xEta xStar : EuclideanSpace ℝ (Fin d)}
    (x g g₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → Ω → Fin m → ℝ) (T : ℕ) (δStep : ℝ)
    (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax) (hMmax₀ : M₀ ≤ Mmax)
    (hMmax : ∀ i, M i ≤ Mmax) (hβHat_pos : 0 < βHat)
    (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat) (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad)
    (hL_K : ∀ i, L i ≤ Kgrad) (hηPrev_pos : 0 < ηPrev) (hηρ : ω * ηPrev ≤ ρ) (hω_pos : 0 < ω)
    (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m)
    (hη_le : ω * ηPrev ≤ β / 2) (hμ : 0 < μ) (hT_pos : 0 < T)
    (hxHatPrev_mem : xHatPrev ∈ P.strictFeasibleSet)
    (hxHatPrev_slack : ∀ i, 2 * boundaryConstC l Kgrad m * ηPrev ≤ -P.con i xHatPrev)
    (hxHatPrev_sub : P.logBarrier ηPrev xHatPrev - P.logBarrier ηPrev xEtaPrev ≤ ηPrev)
    (hxEtaPrev_min : IsMinOn (P.logBarrier ηPrev) P.strictFeasibleSet xEtaPrev)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier (ω * ηPrev)) P.strictFeasibleSet xEta)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (ω * ηPrev)))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hx0 : ∀ ω', x 0 ω' = xHatPrev)
    (hT_bound :
      let η := ω * ηPrev
      let C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η
      (2 * ηPrev / (μ * C * η ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) ≤ (T : ℝ))
    (hstep_eq : ∀ t < T, ∀ ω',
      x (t + 1) ω' = x t ω' -
        adaptiveGamma (ω * ηPrev) M₀ M (alphaLow t ω') (thetaHat t ω') (g t ω') • g t ω')
    (hg_eq : ∀ t < T, ∀ ω',
      g t ω' = lbGradEst (ω * ηPrev) (g₀ t ω') (gCon t ω') (barAlpha t ω'))
    (hbad : ∀ t < T, μProb.real {ω' | ¬ (
        (∀ i, (-P.con i (x t ω')) / 2 ≤ alphaLow t ω' i ∧
          alphaLow t ω' i ≤ -P.con i (x t ω')) ∧
        (∀ i, |dirProj (∇ (P.con i) (x t ω')) (g t ω')| ≤ thetaHat t ω' i) ∧
        ‖g₀ t ω'‖ ≤ Kgrad ∧ (∀ i, ‖gCon t ω' i‖ ≤ Kgrad) ∧
        (∀ i ∈ P.approxActiveSet ρ (x t ω'),
          ‖gCon t ω' i - ∇ (P.con i) (x t ω')‖ ≤ (-P.con i (x t ω')) * Kgrad / (ω * ηPrev)) ∧
        (∀ i, |barAlpha t ω' i - (-P.con i (x t ω'))| ≤
          min ((-P.con i (x t ω')) / 2) ((-P.con i (x t ω')) ^ 2 / (2 * (ω * ηPrev)))) ∧
        (∀ i, |thetaHat t ω' i| ≤ Kgrad) ∧
        ‖g t ω' - P.logBarrierGrad (ω * ηPrev) (x t ω')‖ ≤ (ω * ηPrev) / (2 * R))} ≤ δStep) :
    let η := ω * ηPrev
    1 - (T : ℝ) * δStep ≤ μProb.real {ω' |
      let xHat := weightedAvgIterate
        (fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω') (thetaHat t ω') (g t ω'))
        (fun t ↦ x (t + 1) ω') T
      (∀ t ≤ T, x t ω' ∈ P.strictFeasibleSet) ∧
      (∀ t ≤ T, ∀ i, 2 * boundaryConstC l Kgrad m * η ≤ -P.con i (x t ω')) ∧
      xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * boundaryConstC l Kgrad m * η ≤ -P.con i xHat) ∧
      P.logBarrier η xHat - P.logBarrier η xEta ≤ η ∧ P.obj xHat - P.obj xStar ≤
        η * ((m : ℝ) + 1) +
          η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))} := by
  set η := ω * ηPrev
  set C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η
  have hc_pos : 0 < boundaryConstC l Kgrad m := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  have hη_pos : 0 < η := mul_pos hω_pos hηPrev_pos
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos hKgrad (hls.2.1.le.trans hMmax₀) hη_pos.le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hω_lt1 : ω < 1 :=
    lt_of_le_of_lt (hω_le.trans (strConvexRoundSlackBound_le_half hmfcq.2.2.1 hKgrad hlK hm_pos))
      (by norm_num)
  have hx0_low : ∀ ω' i, (boundaryBarC l Kgrad m / 2) * η ≤ -P.con i (x 0 ω') := fun ω' i ↦ by
    rw [hx0 ω']
    exact (two_mul_boundaryConstC_ge_of_le_strConvexRoundSlackBound hmfcq.2.2.1 hKgrad
      hηPrev_pos.le hω_le).trans (hxHatPrev_slack i)
  have hxEta_slack := P.logBarrier_min_slack_ge hdiam hls hsafe hconv hcon_cont hLmax₀ hLmax
    hη_pos hη_le hxEta_mem hxEta_min
  have hLmax_pos : 0 < Lmax := hls.1.trans_le hLmax₀
  have hslack_pos : 0 < η * β / (2 * (m : ℝ) * Lmax * R) := by
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hR := hdiam.1; have hβ := hsafe.1; positivity
  have hshift := logBarrier_shift_sub_le (η₀ := ηPrev) (η₁ := η) (βHat := βHat)
    (slackLow := η * β / (2 * (m : ℝ) * Lmax * R))
    (mul_le_of_le_one_left hηPrev_pos.le hω_lt1.le) hslack_pos hxHatPrev_mem hxEta_mem
    hxEtaPrev_min (fun i ↦ hβHat i xHatPrev
      (P.strictFeasibleSet_subset_feasibleSet hxHatPrev_mem)) hxEta_slack
  have hratio : βHat / (η * β / (2 * (m : ℝ) * Lmax * R)) =
      2 * (m : ℝ) * Lmax * R * βHat / (η * β) := by
    have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hη_pos.ne', hsafe.1.ne', hm_r, hLmax_pos.ne', hdiam.1.ne']
  have hsub_cur : P.logBarrier η xHatPrev - P.logBarrier η xEta ≤
      ηPrev * (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) := by
    rw [hratio, show ηPrev - η = ηPrev * (1 - ω) by dsimp [η]; ring] at hshift; linarith
  have hsq_le := norm_sub_sq_le_of_isMinOn_strongConvexOn hstrong hμ hxEta_mem hxHatPrev_mem
    hxEta_min
  have hT_bd : ∀ ω', ‖x 0 ω' - xEta‖ ^ 2 / (C * η ^ 2) ≤ (T : ℝ) := fun ω' ↦ by
    rw [hx0 ω']
    have h1 : ‖xHatPrev - xEta‖ ^ 2 ≤ (2 * ηPrev / μ) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) :=
      hsq_le.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_cur zero_le_two)
        hμ.le).trans_eq (by ring))
    exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by ring)).trans hT_bound
  refine probReal_compl_biUnion_range_ge μProb T δStep _ _ (fun ω' hω' ↦ ?_) hbad
  by_contra hnot
  have hgood : ∀ t < T,
      (∀ i, (-P.con i (x t ω')) / 2 ≤ alphaLow t ω' i ∧ alphaLow t ω' i ≤ -P.con i (x t ω')) ∧
      (∀ i, |dirProj (∇ (P.con i) (x t ω')) (g t ω')| ≤ thetaHat t ω' i) ∧
      ‖g₀ t ω'‖ ≤ Kgrad ∧ (∀ i, ‖gCon t ω' i‖ ≤ Kgrad) ∧
      (∀ i ∈ P.approxActiveSet ρ (x t ω'),
        ‖gCon t ω' i - ∇ (P.con i) (x t ω')‖ ≤ (-P.con i (x t ω')) * Kgrad / η) ∧
      (∀ i, |barAlpha t ω' i - (-P.con i (x t ω'))| ≤
        min ((-P.con i (x t ω')) / 2) ((-P.con i (x t ω')) ^ 2 / (2 * η))) ∧
      (∀ i, |thetaHat t ω' i| ≤ Kgrad) ∧ ‖g t ω' - P.logBarrierGrad η (x t ω')‖ ≤ η / (2 * R) :=
    fun t ht ↦ by
      have hn : ω' ∉ _ := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr ht) hm)
      simpa only [Set.mem_ofPred_eq, not_not] using hn
  have hr := single_round_good_of_good (fun t ↦ x t ω') (fun t ↦ g t ω') (fun t ↦ g₀ t ω')
    (fun t ↦ gCon t ω') (fun t ↦ barAlpha t ω') (fun t ↦ alphaLow t ω') (fun t ↦ thetaHat t ω')
    T hdiam hcon_cont hls hmfcq hconv hMmax₀ hMmax hKgrad hlK hL_K hη_pos hηρ hC_pos le_rfl hT_pos
    hxEta_mem (hx0_low ω') (fun t ht ↦ hstep_eq t ht ω') (fun t ht ↦ hg_eq t ht ω') hgood
    (hT_bd ω')
  have hobj_sub := P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont
    hLmax₀ hLmax hβHat_pos hβHat hη_pos hη_le hxEta_mem hxEta_min hxStar_mem hr.2.2.1 hr.2.2.2.2
  exact hω' ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, hobj_sub⟩

/-- **High-probability multi-round strongly-convex convergence (`thm:str-convex`)**: union bound
over all rounds `k ≤ K` and iterations `t < T k` of the per-step good events, yielding
multi-round barrier convergence and final primal suboptimality with probability
`≥ 1 - (∑ k ≤ K, T k) * δStep`. -/
theorem probReal_strConvex_multiRound_ge {d m : ℕ} [NeZero d] [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    {P : BarrierProgram d m} {R β ρ l Kgrad L₀ M₀ Lmax Mmax βHat η₀ ω μ : ℝ}
    {L M : Fin m → ℝ} {xSafe xStar : EuclideanSpace ℝ (Fin d)}
    (xEta : ℕ → EuclideanSpace ℝ (Fin d))
    (x g g₀ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → ℕ → Ω → Fin m → ℝ) (T : ℕ → ℕ) (K : ℕ) (δStep : ℝ)
    (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax) (hMmax₀ : M₀ ≤ Mmax)
    (hMmax : ∀ i, M i ≤ Mmax) (hβHat_pos : 0 < βHat)
    (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat) (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad)
    (hL_K : ∀ i, L i ≤ Kgrad) (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2)
    (hω_pos : 0 < ω) (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hT_pos : ∀ k ≤ K, 0 < T k)
    (hx0_low : ∀ ω' i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i (x 0 0 ω'))
    (hrestart : ∀ ω', ∀ k < K,
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t ω') (thetaHat k t ω') (g k t ω')
      x (k + 1) 0 ω' = weightedAvgIterate γk (fun t ↦ x k (t + 1) ω') (T k))
    (hstep_eq : ∀ ω', ∀ k ≤ K, ∀ t < T k,
      let ηk := etaSchedule η₀ ω k
      x k (t + 1) ω' = x k t ω' -
        adaptiveGamma ηk M₀ M (alphaLow k t ω') (thetaHat k t ω') (g k t ω') • g k t ω')
    (hg_eq : ∀ ω', ∀ k ≤ K, ∀ t < T k,
      g k t ω' = lbGradEst (etaSchedule η₀ ω k) (g₀ k t ω') (gCon k t ω') (barAlpha k t ω'))
    (hT0 : ∀ ω', ‖x 0 0 ω' - xEta 0‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k
      let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ))
    (hbad : ∀ k ≤ K, ∀ t < T k, μProb.real {ω' | ¬ (
        let ηk := etaSchedule η₀ ω k
        (∀ i, (-P.con i (x k t ω')) / 2 ≤ alphaLow k t ω' i ∧
          alphaLow k t ω' i ≤ -P.con i (x k t ω')) ∧
        (∀ i, |dirProj (∇ (P.con i) (x k t ω')) (g k t ω')| ≤ thetaHat k t ω' i) ∧
        ‖g₀ k t ω'‖ ≤ Kgrad ∧ (∀ i, ‖gCon k t ω' i‖ ≤ Kgrad) ∧
        (∀ i ∈ P.approxActiveSet ρ (x k t ω'),
          ‖gCon k t ω' i - ∇ (P.con i) (x k t ω')‖ ≤ (-P.con i (x k t ω')) * Kgrad / ηk) ∧
        (∀ i, |barAlpha k t ω' i - (-P.con i (x k t ω'))| ≤
          min ((-P.con i (x k t ω')) / 2) ((-P.con i (x k t ω')) ^ 2 / (2 * ηk))) ∧
        (∀ i, |thetaHat k t ω' i| ≤ Kgrad) ∧
        ‖g k t ω' - P.logBarrierGrad ηk (x k t ω')‖ ≤ ηk / (2 * R))} ≤ δStep) :
    1 - (∑ k ∈ Finset.Iic K, (T k : ℝ)) * δStep ≤ μProb.real {ω' |
      (∀ k ≤ K,
        let ηk := etaSchedule η₀ ω k
        let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t ω') (thetaHat k t ω') (g k t ω')
        let xHat := weightedAvgIterate γk (fun t ↦ x k (t + 1) ω') (T k)
        xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i xHat) ∧
          P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
      (let ηK := etaSchedule η₀ ω K
       let γK := fun t ↦ adaptiveGamma ηK M₀ M (alphaLow K t ω') (thetaHat K t ω') (g K t ω')
       let xHatK := weightedAvgIterate γK (fun t ↦ x K (t + 1) ω') (T K)
       P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
         ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))} := by
  let bad : ℕ → ℕ → Set Ω := fun k t ↦ {ω' | ¬ (
    let ηk := etaSchedule η₀ ω k
    (∀ i, (-P.con i (x k t ω')) / 2 ≤ alphaLow k t ω' i ∧
      alphaLow k t ω' i ≤ -P.con i (x k t ω')) ∧
    (∀ i, |dirProj (∇ (P.con i) (x k t ω')) (g k t ω')| ≤ thetaHat k t ω' i) ∧
    ‖g₀ k t ω'‖ ≤ Kgrad ∧ (∀ i, ‖gCon k t ω' i‖ ≤ Kgrad) ∧
    (∀ i ∈ P.approxActiveSet ρ (x k t ω'),
      ‖gCon k t ω' i - ∇ (P.con i) (x k t ω')‖ ≤ (-P.con i (x k t ω')) * Kgrad / ηk) ∧
    (∀ i, |barAlpha k t ω' i - (-P.con i (x k t ω'))| ≤
      min ((-P.con i (x k t ω')) / 2) ((-P.con i (x k t ω')) ^ 2 / (2 * ηk))) ∧
    (∀ i, |thetaHat k t ω' i| ≤ Kgrad) ∧
      ‖g k t ω' - P.logBarrierGrad ηk (x k t ω')‖ ≤ ηk / (2 * R))}
  let good : Set Ω := {ω' |
    (∀ k ≤ K,
      let ηk := etaSchedule η₀ ω k
      let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow k t ω') (thetaHat k t ω') (g k t ω')
      let xHat := weightedAvgIterate γk (fun t ↦ x k (t + 1) ω') (T k)
      xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i xHat) ∧
        P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
    (let ηK := etaSchedule η₀ ω K
     let γK := fun t ↦ adaptiveGamma ηK M₀ M (alphaLow K t ω') (thetaHat K t ω') (g K t ω')
     let xHatK := weightedAvgIterate γK (fun t ↦ x K (t + 1) ω') (T K)
     P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
       ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))}
  have hsub : goodᶜ ⊆ ⋃ k ∈ Finset.Iic K, ⋃ t ∈ Finset.range (T k), bad k t := by
    intro ω' hω'; by_contra hnot
    have hgood : ∀ k ≤ K, ∀ t < T k,
        let ηk := etaSchedule η₀ ω k
        (∀ i, (-P.con i (x k t ω')) / 2 ≤ alphaLow k t ω' i ∧
          alphaLow k t ω' i ≤ -P.con i (x k t ω')) ∧
        (∀ i, |dirProj (∇ (P.con i) (x k t ω')) (g k t ω')| ≤ thetaHat k t ω' i) ∧
        ‖g₀ k t ω'‖ ≤ Kgrad ∧ (∀ i, ‖gCon k t ω' i‖ ≤ Kgrad) ∧
        (∀ i ∈ P.approxActiveSet ρ (x k t ω'),
          ‖gCon k t ω' i - ∇ (P.con i) (x k t ω')‖ ≤ (-P.con i (x k t ω')) * Kgrad / ηk) ∧
        (∀ i, |barAlpha k t ω' i - (-P.con i (x k t ω'))| ≤
          min ((-P.con i (x k t ω')) / 2) ((-P.con i (x k t ω')) ^ 2 / (2 * ηk))) ∧
        (∀ i, |thetaHat k t ω' i| ≤ Kgrad) ∧
        ‖g k t ω' - P.logBarrierGrad ηk (x k t ω')‖ ≤ ηk / (2 * R) := fun k hk t ht ↦ by
      have hn : ω' ∉ bad k t := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_Iic.mpr hk)
        (Set.mem_biUnion (Finset.mem_range.mpr ht) hm))
      simpa only [bad, Set.mem_ofPred_eq, not_not] using hn
    have hr := strConvex_rounds_convergence_of_good xEta (fun k t ↦ x k t ω')
      (fun k t ↦ g k t ω') (fun k t ↦ g₀ k t ω') (fun k t ↦ gCon k t ω')
      (fun k t ↦ barAlpha k t ω') (fun k t ↦ alphaLow k t ω') (fun k t ↦ thetaHat k t ω')
      T K hdiam hcon_cont hls hsafe hmfcq hconv hLmax₀ hLmax hMmax₀ hMmax hβHat hKgrad hlK hL_K
      hη₀_pos hη₀ρ hη₀_le hω_pos hω_le hμ hstrong hxEta_mem hxEta_min hT_pos (hx0_low ω')
      (hrestart ω') (hstep_eq ω') (hg_eq ω') hgood (hT0 ω') hTk
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hω_lt1 : ω < 1 := lt_of_le_of_lt
      (hω_le.trans (strConvexRoundSlackBound_le_half hmfcq.2.2.1 hKgrad hlK hm_pos)) (by norm_num)
    have hηK_le : etaSchedule η₀ ω K ≤ β / 2 :=
      ((etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le (Nat.zero_le K)).trans_eq
        (etaSchedule_zero η₀ ω)).trans hη₀_le
    exact hω' ⟨hr, P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont hLmax₀
      hLmax hβHat_pos hβHat (etaSchedule_pos hη₀_pos hω_pos K) hηK_le (hxEta_mem K le_rfl)
      (hxEta_min K le_rfl) hxStar_mem (hr K le_rfl).1 (hr K le_rfl).2.2⟩
  have huniv : (1 : ℝ) ≤ μProb.real good + μProb.real goodᶜ := by
    calc (1 : ℝ) = μProb.real Set.univ := probReal_univ.symm
      _ = μProb.real (good ∪ goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μProb.real good + μProb.real goodᶜ := measureReal_union_le good goodᶜ
  have hbad_le : μProb.real goodᶜ ≤ (∑ k ∈ Finset.Iic K, (T k : ℝ)) * δStep := by
    calc μProb.real goodᶜ
        ≤ μProb.real (⋃ k ∈ Finset.Iic K, ⋃ t ∈ Finset.range (T k), bad k t) :=
          measureReal_mono hsub (measure_ne_top μProb _)
      _ ≤ ∑ k ∈ Finset.Iic K, μProb.real (⋃ t ∈ Finset.range (T k), bad k t) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Iic K, ∑ t ∈ Finset.range (T k), μProb.real (bad k t) :=
          Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Iic K, ∑ _t ∈ Finset.range (T k), δStep :=
          Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun t ht ↦
            hbad k (Finset.mem_Iic.mp hk) t (Finset.mem_range.mp ht)
      _ = (∑ k ∈ Finset.Iic K, (T k : ℝ)) * δStep := by simp [nsmul_eq_mul, Finset.sum_mul]
  linarith

end ComplexityAndProb

/-! ### 5. Concrete `Fin 2` Strongly-Convex Intended-Domain Witness -/

section Witness

private lemma adaptiveGamma_pos {d m : ℕ} [NeZero m] {η M₀ : ℝ}
    {M alphaLow thetaHat : Fin m → ℝ} (hη : 0 ≤ η) (hM₀ : 0 < M₀) (hM : ∀ i, 0 < M i)
    (hα : ∀ i, 0 < alphaLow i) (g : EuclideanSpace ℝ (Fin d)) :
    0 < adaptiveGamma η M₀ M alphaLow thetaHat g := by
  have hm2_pos := localSmoothConst_pos (theta := thetaHat) hM₀ hη (fun i ↦ (hM i).le) hα
  by_cases hg : g = 0
  · rw [hg, adaptiveGamma_eq_inv_of_zero hα]; exact inv_pos.mpr hm2_pos
  · rw [adaptiveGamma_eq_min hα hg]
    refine lt_min (div_pos ?_ (norm_pos_iff.mpr hg)) (inv_pos.mpr hm2_pos)
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      stepSafetyBound_pos (hα i) (hM i) _

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: minimizing `‖x‖² / 2` over
the unit disk `‖x‖² - 1 ≤ 0` jointly satisfies `StrongConvexOn P.strictFeasibleSet 1`,
bounded diameter, Slater start, Lipschitz smoothness, and extended MFCQ; running two rounds
(`K = 1`, `η₀ = 1 / 2`, `ω = 1 / 2`, `η₁ = 1 / 4`) from `![1 / 2, 0]` produces a genuinely moving
trajectory (`x 0 1 ≠ x 0 0`) satisfying strict feasibility, slack preservation at restart,
both rounds' barrier suboptimality `B_{η_k}(x̂_k) - B_{η_k}(x*_{η_k}) ≤ η_k`, and final primal
suboptimality. -/
theorem exists_strConvex_convergence_fin2_witness :
    ∃ (P : BarrierProgram 2 1) (x g : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℕ → ℝ)
      (xEta : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)) (T : ℕ → ℕ),
      (∀ k ≤ 1, 0 < T k) ∧ x 0 0 = WithLp.toLp 2 ![1 / 2, 0] ∧ x 0 1 ≠ x 0 0 ∧
      x 1 0 = weightedAvgIterate (γ 0) (fun t ↦ x 0 (t + 1)) (T 0) ∧
      (∀ k ≤ 1, ∀ t < T k, x k (t + 1) = x k t - γ k t • g k t ∧
        g k t = P.logBarrierGrad (etaSchedule (1 / 2) (1 / 2) k) (x k t)) ∧
      P.IsConvex ∧ P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧
      StrongConvexOn P.strictFeasibleSet 1 (P.logBarrier (etaSchedule (1 / 2) (1 / 2) 1)) ∧
      (∀ k ≤ 1, xEta k ∈ P.strictFeasibleSet ∧
        IsMinOn (P.logBarrier (etaSchedule (1 / 2) (1 / 2) k)) P.strictFeasibleSet (xEta k)) ∧
      xStar ∈ P.feasibleSet ∧ IsMinOn P.obj P.feasibleSet xStar ∧
      (∀ k ≤ 1,
        let ηk := etaSchedule (1 / 2) (1 / 2) k
        let xHat := weightedAvgIterate (γ k) (fun t ↦ x k (t + 1)) (T k)
        xHat ∈ P.strictFeasibleSet ∧
          (∀ i, 2 * boundaryConstC (1 / 8) 4 1 * ηk ≤ -P.con i xHat) ∧
          P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
      P.obj (weightedAvgIterate (γ 1) (fun t ↦ x 1 (t + 1)) (T 1)) - P.obj xStar ≤
        (1 / 4 : ℝ) * ((1 : ℝ) + 1) +
          (1 / 4 : ℝ) * (1 : ℝ) * Real.log (2 * (1 : ℝ) * 2 * 2 * 1 / ((1 / 4 : ℝ) * 1)) := by
  let P : BarrierProgram 2 1 := ⟨fun x ↦ ‖x‖ ^ 2 / 2, fun _ x ↦ ‖x‖ ^ 2 - 1⟩
  have hfeas_norm : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ P.feasibleSet ↔ ‖x‖ ≤ 1 := fun x ↦ by
    simp only [BarrierProgram.mem_feasibleSet_iff, P]
    exact ⟨fun h ↦ by nlinarith [h 0, norm_nonneg x], fun h _ ↦ by nlinarith [norm_nonneg x]⟩
  have hdiam : P.HasBoundedDiameter 2 := ⟨by norm_num, fun x hx y hy ↦ by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add ((hfeas_norm x).mp hx) ((hfeas_norm y).mp hy)
      _ = 2 := by norm_num⟩
  have hsafe : P.HasSafeStart (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨one_pos, fun _ ↦ by simp [P]⟩
  have hstrong_obj : StrongConvexOn Set.univ 1 P.obj := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ P.obj x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 :=
      funext fun x ↦ by simp [P]; ring
    rw [strongConvexOn_iff_convex, heq]; exact convexOn_const 0 convex_univ
  have hstrong_con : StrongConvexOn Set.univ 2 (P.con 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ P.con 0 x - 2 / 2 * ‖x‖ ^ 2) = fun _ ↦ -1 :=
      funext fun x ↦ by simp [P]
    rw [strongConvexOn_iff_convex, heq]; exact convexOn_const (-1) convex_univ
  have hconv : P.IsConvex :=
    ⟨hstrong_obj.convexOn (fun _ ↦ by positivity),
      fun i ↦ by fin_cases i; exact hstrong_con.convexOn (fun _ ↦ by positivity)⟩
  have hstrong_K :
      StrongConvexOn P.strictFeasibleSet 1 (P.logBarrier (etaSchedule (1 / 2) (1 / 2) 1)) :=
    strongConvexOn_logBarrier_of_strongConvexOn_obj hconv
      (etaSchedule_pos (by norm_num) (by norm_num) 1).le hstrong_obj
  have hdiff_obj : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt P.obj x x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
    exact (hfd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [P]; ring)).congr_fderiv (by ext v; simp)
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • x) x :=
    fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact ((hasFDerivAt_id x).norm_sq.sub_const 1).congr_fderiv (by ext v; simp)
  have hls : P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) := by
    refine ⟨one_pos, one_pos, fun _ ↦ two_pos, fun _ ↦ two_pos,
      fun x _ ↦ (hdiff_obj x).differentiableAt, fun _ x _ ↦ (hgrad_sq x).differentiableAt,
      fun x hx y hy ↦ ?_, fun _ x hx y hy ↦ ?_,
      fun x _ y _ ↦ by rw [(hdiff_obj x).gradient, (hdiff_obj y).gradient, one_mul],
      fun _ x _ y _ ↦ by
        rw [(hgrad_sq x).gradient, (hgrad_sq y).gradient, ← smul_sub, norm_smul,
          Real.norm_of_nonneg zero_le_two]⟩
    · have hx1 := (hfeas_norm x).mp hx; have hy1 := (hfeas_norm y).mp hy
      have hdiff_sq : |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| = ((‖x‖ + ‖y‖) / 2) * |‖x‖ - ‖y‖| := by
        rw [show ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 = ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
      calc |P.obj x - P.obj y| = ((‖x‖ + ‖y‖) / 2) * |‖x‖ - ‖y‖| := by simpa [P] using hdiff_sq
        _ ≤ 1 * ‖x - y‖ := by
            nlinarith [mul_le_mul (by linarith : (‖x‖ + ‖y‖) / 2 ≤ 1)
              (abs_norm_sub_norm_le x y) (abs_nonneg _) zero_le_one]
    · have hx1 := (hfeas_norm x).mp hx; have hy1 := (hfeas_norm y).mp hy
      calc |P.con 0 x - P.con 0 y| = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by simp [P]
        _ = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
            rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
              abs_of_nonneg (by positivity)]
        _ ≤ 2 * ‖x - y‖ := by
            nlinarith [mul_le_mul (add_le_add hx1 hy1) (abs_norm_sub_norm_le x y)
              (abs_nonneg _) (by positivity)]
  have hobj_cont : Continuous P.obj := (continuous_norm.pow 2).div_const 2
  have hcon_cont : ∀ i : Fin 1, Continuous (P.con i) := fun _ ↦
    (continuous_norm.pow 2).sub continuous_const
  have hmfcq : P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) := by
    convert P.hasExtendedMFCQ_of_convex hdiam hsafe hconv
      (fun _ x _ ↦ (hgrad_sq x).differentiableAt) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) using 1
    norm_num
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := P.exists_isMinOn_feasibleSet hdiam hsafe hobj_cont
    hcon_cont
  obtain ⟨xEta₀, hxEta₀_mem, hxEta₀_min⟩ := P.exists_isMinOn_logBarrier hdiam hsafe
    (by norm_num : (0 : ℝ) < etaSchedule (1 / 2) (1 / 2) 0) hobj_cont hcon_cont
  obtain ⟨xEta₁, hxEta₁_mem, hxEta₁_min⟩ := P.exists_isMinOn_logBarrier hdiam hsafe
    (by norm_num : (0 : ℝ) < etaSchedule (1 / 2) (1 / 2) 1) hobj_cont hcon_cont
  let xEta : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then xEta₀ else xEta₁
  let c : ℝ := boundaryConstC (1 / 8) 4 1; let C : ℝ := gammaLowerConst 1 c 4 2 (1 / 2)
  have hc_pos : 0 < c := boundaryConstC_pos (by norm_num) (by norm_num) 1
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos (by norm_num) (by norm_num) (by norm_num)
  let T : ℕ → ℕ := fun k ↦
    if k = 0 then max 1 (Nat.ceil (4 / (C * (1 / 2 : ℝ) ^ 2)))
    else max 1 (Nat.ceil ((2 * etaSchedule (1 / 2) (1 / 2) (k - 1) /
      (1 * C * (etaSchedule (1 / 2) (1 / 2) k) ^ 2)) * (1 + (1 : ℝ) * (1 - 1 / 2) *
        Real.log (2 * (1 : ℝ) * 2 * 2 * 1 / (etaSchedule (1 / 2) (1 / 2) k * 1)))))
  have hT_pos : ∀ k, 0 < T k := fun k ↦ by
    dsimp only [T]; split_ifs <;> exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let stepFn : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun η z ↦
    let gz := P.logBarrierGrad η z
    z - adaptiveGamma η 1 (fun _ ↦ 2) (fun i ↦ -P.con i z)
      (fun i ↦ |dirProj (∇ (P.con i) z) gz|) gz • gz
  let gammaFn : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun η z ↦
    adaptiveGamma η 1 (fun _ ↦ 2) (fun i ↦ -P.con i z)
      (fun i ↦ |dirProj (∇ (P.con i) z) (P.logBarrierGrad η z)|) (P.logBarrierGrad η z)
  let xStart : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let start : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec xStart fun k z₀ ↦
    let ηk := etaSchedule (1 / 2) (1 / 2) k
    weightedAvgIterate (fun t ↦ gammaFn ηk (Nat.rec z₀ (fun _ z ↦ stepFn ηk z) t))
      (fun t ↦ Nat.rec z₀ (fun _ z ↦ stepFn ηk z) (t + 1)) (T k)
  let x : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k t ↦
    Nat.rec (start k) (fun _ z ↦ stepFn (etaSchedule (1 / 2) (1 / 2) k) z) t
  let g : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun k t ↦
    P.logBarrierGrad (etaSchedule (1 / 2) (1 / 2) k) (x k t)
  let γ : ℕ → ℕ → ℝ := fun k t ↦ gammaFn (etaSchedule (1 / 2) (1 / 2) k) (x k t)
  have hxStart_norm : ‖xStart‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [xStart]; norm_num
  have hxStart_strict : xStart ∈ P.strictFeasibleSet := fun _ ↦ by
    change ‖xStart‖ ^ 2 - 1 < 0; linarith
  have hstep_strict : ∀ η z, 0 ≤ η → z ∈ P.strictFeasibleSet → stepFn η z ∈ P.strictFeasibleSet :=
    fun η z hη hz ↦ step_strictFeasible_of_conf hz hcon_cont hls hη (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl)
  have hx_strict : ∀ k t, x k t ∈ P.strictFeasibleSet := by
    intro k
    have hstart_strict : start k ∈ P.strictFeasibleSet := by
      induction k with
      | zero => exact hxStart_strict
      | succ k ih =>
        have hηk_nn : 0 ≤ etaSchedule (1 / 2) (1 / 2) k :=
          (etaSchedule_pos (by norm_num) (by norm_num) k).le
        have hrow : ∀ t, Nat.rec (start k)
            (fun _ z ↦ stepFn (etaSchedule (1 / 2) (1 / 2) k) z) t ∈ P.strictFeasibleSet := by
          intro t; induction t with
          | zero => exact ih
          | succ t iht => exact hstep_strict _ _ hηk_nn iht
        have hγ_pos : ∀ t < T k, 0 < γ k t := fun t _ ↦
          adaptiveGamma_pos hηk_nn one_pos (fun _ ↦ two_pos) (fun i ↦ neg_pos.mpr (hrow t i)) _
        have hγ_sum : 0 < ∑ t ∈ Finset.range (T k), γ k t :=
          Finset.sum_pos (fun t ht ↦ hγ_pos t (Finset.mem_range.mp ht))
            ⟨0, Finset.mem_range.mpr (hT_pos k)⟩
        exact weightedAvgIterate_mem_strictFeasibleSet hconv (fun t ht ↦ (hγ_pos t ht).le)
          hγ_sum fun t _ ↦ hrow (t + 1)
    intro t; induction t with
    | zero => exact hstart_strict
    | succ t iht => exact hstep_strict _ _ (etaSchedule_pos (by norm_num) (by norm_num) k).le iht
  have hω_le : (1 / 2 : ℝ) ≤ strConvexRoundSlackBound (1 / 8) 4 1 := by
    rw [strConvexRoundSlackBound_apply, boundaryConstC_apply, pow_one]
    have hbar_pos := boundaryBarC_pos (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (0 : ℝ) < 4 by norm_num) 1
    field_simp [hbar_pos.ne']; norm_num
  have hx0_low : ∀ i, (boundaryBarC (1 / 8) 4 1 / 2) * (1 / 2 : ℝ) ≤ -P.con i (x 0 0) :=
    fun i ↦ by
      have hbar_le := boundaryBarC_le_one (show (0 : ℝ) ≤ 4 by norm_num)
        (show (1 / 8 : ℝ) ≤ 4 by norm_num) 1
      have h0 : -P.con i (x 0 0) = 3 / 4 := by change -(‖xStart‖ ^ 2 - 1) = 3 / 4; linarith
      nlinarith
  have hβHat : ∀ (i : Fin 1) z, z ∈ P.feasibleSet → -P.con i z ≤ (1 : ℝ) := fun _ z hz ↦ by
    have hz1 := (hfeas_norm z).mp hz; change -(‖z‖ ^ 2 - 1) ≤ 1; nlinarith [sq_nonneg ‖z‖]
  have hxEta_spec : ∀ k ≤ 1, xEta k ∈ P.strictFeasibleSet ∧
      IsMinOn (P.logBarrier (etaSchedule (1 / 2) (1 / 2) k)) P.strictFeasibleSet (xEta k) :=
    fun k hk ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · dsimp only [xEta]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact ⟨hxEta₀_mem, hxEta₀_min⟩
      · dsimp only [xEta]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero]
        exact ⟨hxEta₁_mem, hxEta₁_min⟩
  have hT0 : ‖x 0 0 - xEta 0‖ ^ 2 / (C * (1 / 2 : ℝ) ^ 2) ≤ (T 0 : ℝ) := by
    have hnorm_le := hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet (hx_strict 0 0)) _
      (P.strictFeasibleSet_subset_feasibleSet (hxEta_spec 0 (Nat.zero_le 1)).1)
    have hsq : ‖x 0 0 - xEta 0‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x 0 0 - xEta 0)]
    refine (div_le_div_of_nonneg_right hsq (by positivity)).trans ((Nat.le_ceil _).trans ?_)
    dsimp only [T]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact_mod_cast le_max_right 1 _
  have hTk : ∀ k, k + 1 ≤ 1 →
      (2 * etaSchedule (1 / 2) (1 / 2) k /
        ((1 : ℝ) * C * (etaSchedule (1 / 2) (1 / 2) (k + 1)) ^ 2)) * (1 + (1 : ℝ) * (1 - 1 / 2) *
          Real.log (2 * (1 : ℝ) * 2 * 2 * 1 / (etaSchedule (1 / 2) (1 / 2) (k + 1) * 1))) ≤
        (T (k + 1) : ℝ) := fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    refine (Nat.le_ceil _).trans ?_
    dsimp only [T]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero]
    exact_mod_cast le_max_right 1 _
  have hgood : ∀ k ≤ 1, ∀ t < T k,
      let ηk := etaSchedule (1 / 2) (1 / 2) k
      (∀ i, (-P.con i (x k t)) / 2 ≤ -P.con i (x k t) ∧ -P.con i (x k t) ≤ -P.con i (x k t)) ∧
      (∀ i, |dirProj (∇ (P.con i) (x k t)) (g k t)| ≤
        |dirProj (∇ (P.con i) (x k t)) (g k t)|) ∧
      ‖∇ P.obj (x k t)‖ ≤ 4 ∧ (∀ i, ‖∇ (P.con i) (x k t)‖ ≤ 4) ∧
      (∀ i ∈ P.approxActiveSet (1 / 2) (x k t),
        ‖∇ (P.con i) (x k t) - ∇ (P.con i) (x k t)‖ ≤ (-P.con i (x k t)) * 4 / ηk) ∧
      (∀ i, |-P.con i (x k t) - (-P.con i (x k t))| ≤
        min ((-P.con i (x k t)) / 2) ((-P.con i (x k t)) ^ 2 / (2 * ηk))) ∧
      (∀ i, |abs (dirProj (∇ (P.con i) (x k t)) (g k t))| ≤ 4) ∧
      ‖g k t - P.logBarrierGrad ηk (x k t)‖ ≤ ηk / (2 * 2) := fun k _ t _ ↦ by
    have hηk_pos : 0 < etaSchedule (1 / 2) (1 / 2) k :=
      etaSchedule_pos (by norm_num) (by norm_num) k
    have hxt := hx_strict k t
    dsimp only
    refine ⟨fun i ↦ ⟨by linarith [neg_pos.mpr (hxt i)], le_rfl⟩, fun _ ↦ le_rfl,
      (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls hxt).trans (by norm_num),
      fun i ↦ (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hxt i).trans (by norm_num),
      fun i _ ↦ by rw [sub_self, norm_zero]; have := neg_pos.mpr (hxt i); positivity,
      fun i ↦ ?_, fun i ↦ ?_, by dsimp only [g]; rw [sub_self, norm_zero]; positivity⟩
    · rw [sub_self, abs_zero]; have := neg_pos.mpr (hxt i); exact le_min
        (by positivity) (by positivity)
    · rw [abs_abs]
      exact (abs_dirProj_le_norm _ _).trans
        ((P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hxt i).trans (by norm_num))
  have hrounds := strConvex_rounds_convergence_of_good (P := P) (R := 2) (β := 1) (ρ := 1 / 2)
    (l := 1 / 8) (Kgrad := 4) (L₀ := 1) (M₀ := 1) (Lmax := 2) (Mmax := 2) (βHat := 1)
    (η₀ := 1 / 2) (ω := 1 / 2) (μ := 1) xEta x g (fun k t ↦ ∇ P.obj (x k t))
    (fun k t i ↦ ∇ (P.con i) (x k t)) (fun k t i ↦ -P.con i (x k t))
    (fun k t i ↦ -P.con i (x k t)) (fun k t i ↦ |dirProj (∇ (P.con i) (x k t)) (g k t)|)
    T 1 hdiam hcon_cont hls hsafe hmfcq hconv (by norm_num) (fun _ ↦ le_rfl)
    (by norm_num) (fun _ ↦ le_rfl) hβHat (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) hω_le one_pos hstrong_K
    (fun k hk ↦ (hxEta_spec k hk).1) (fun k hk ↦ (hxEta_spec k hk).2) (fun k _ ↦ hT_pos k)
    hx0_low (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun k _ t _ ↦ by simp [g, lbGradEst_apply, BarrierProgram.logBarrierGrad_apply])
    hgood hT0 (fun k hk ↦ by simpa only [Nat.cast_one] using hTk k hk)
  have hobj := P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont
    (by norm_num : (1 : ℝ) ≤ 2) (fun _ ↦ le_rfl) one_pos hβHat
    (etaSchedule_pos (by norm_num) (by norm_num) 1) (by simp [etaSchedule_apply]; norm_num)
    (hxEta_spec 1 le_rfl).1 (hxEta_spec 1 le_rfl).2 hxStar_mem (hrounds 1 le_rfl).1
    (hrounds 1 le_rfl).2.2
  have hx01_ne : x 0 1 ≠ x 0 0 := by
    have hg0 : g 0 0 = (7 / 3 : ℝ) • xStart := by
      rw [show g 0 0 = P.logBarrierGrad (1 / 2) xStart by simp [g, x, start],
        BarrierProgram.logBarrierGrad_apply]
      have hgrad_con : ∇ (P.con 0) xStart = (2 : ℝ) • xStart := by
        simpa [P] using (hgrad_sq xStart).gradient
      have hneg0 : -P.con 0 xStart = 3 / 4 := by change -(‖xStart‖ ^ 2 - 1) = 3 / 4; linarith
      have hsum : ∑ i : Fin 1, (-P.con i xStart)⁻¹ • ∇ (P.con i) xStart =
          ((3 / 4 : ℝ)⁻¹ • ((2 : ℝ) • xStart)) := by
        rw [Fin.sum_univ_one, hgrad_con, hneg0]
      rw [(hdiff_obj xStart).gradient, hsum, smul_smul, smul_smul]
      nth_rw 1 [← one_smul ℝ xStart]
      rw [← add_smul]; norm_num
    have hγ0_pos : 0 < γ 0 0 := adaptiveGamma_pos (by norm_num) one_pos (fun _ ↦ two_pos)
      (fun i ↦ neg_pos.mpr (hx_strict 0 0 i)) _
    intro heq
    have h1 : x 0 0 - γ 0 0 • g 0 0 = x 0 0 := heq
    rcases smul_eq_zero.mp (sub_eq_self.mp h1) with hγ0 | hg0'
    · exact hγ0_pos.ne' hγ0
    · rw [hg0] at hg0'
      have hev := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg0'
      simp [xStart] at hev
  have hη1_eq : etaSchedule (1 / 2) (1 / 2) 1 = (1 / 4 : ℝ) := by
    simp [etaSchedule_apply]; norm_num
  refine ⟨P, x, g, γ, xEta, xStar, T, fun k _ ↦ hT_pos k, rfl, hx01_ne, rfl,
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hconv, hdiam, hsafe, hstrong_K, hxEta_spec, hxStar_mem, hxStar_min,
    hrounds, ?_⟩
  exact hobj.trans_eq (by rw [hη1_eq, Nat.cast_one])

end Witness

end Papers.arxiv_2207_10415
