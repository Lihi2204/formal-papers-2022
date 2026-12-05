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

public import Papers.arxiv_2207_10415.ConvexConnection
public import Papers.arxiv_2207_10415.KeepingDistance

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Convergence Analysis of Log-Barrier SGD

This module formalizes Section 4.3 (`sec:convex`, `thm:convex`, `eq:var_bounds`) of
`arXiv:2207.10415` (`ExtendedLogBarriers.tex`): convexity and the subgradient inequality for the
log-barrier objective, the step-size-weighted average iterate `weightedAvgIterate`, Jensen's
inequality, the three-point descent identity and telescoping analysis, the repaired `3m + 2`
variance/bias scaling with `O(η⁻⁴)` batch size and `O(η⁻⁶)` total sample complexity,
high-probability convergence on general probability spaces, and a concrete `Fin 2` unit-disk
witness under standard Lean axioms.

## Main declarations

- `convex_strictFeasibleSet`, `convexOn_logBarrier`,
  `sub_le_inner_gradient_logBarrier_of_convex`: convexity of the strict feasible set and of
  `P.logBarrier η`, plus the first-order subgradient inequality.
- `weightedAvgIterate`, `weightedAvgIterate_mem_strictFeasibleSet`,
  `logBarrier_weightedAvgIterate_le`: weighted iterate averaging and Jensen's inequality.
- `two_mul_step_inner_eq`, `convex_step_logBarrier_le`, `convex_logBarrier_sub_le_of_good`,
  `convex_round_convergence_of_good`, `convex_obj_sub_min_le_of_good`: three-point identity,
  weighted telescoping, round convergence, and primal objective suboptimality.
- `delta_norm_le_eta_div_two_R_of_bounds`, `batchSizeConvex`, `batchSizeConvex_radBounds`,
  `batchSizeConvex_le`, `convex_sample_complexity_le`,
  `probReal_oracle_goodStep_of_batchSizeConvex`, `probReal_convex_convergence_ge`:
  repaired `3m + 2` noise bounds, `O(η⁻⁶)` complexity, and high-probability convergence.
- `exists_convex_convergence_fin2_witness`: concrete `Fin 2` unit-disk gradient-descent witness.

## Source correspondence

- `ExtendedLogBarriers.tex` (`sec:convex`, L658–662; `thm:convex`, L720–840; `eq:var_bounds`,
  L817–823).

## Formalization notes

- In `ExtendedLogBarriers.tex` (`thm:convex`, L785, L796, L828–830), the factor `2` in
  `2 * γ_t * ⟨Δ_t, x_{t+1} - x*_η⟩` is omitted when dividing by `2 ∑ γ_t`, leading to
  `‖Δ_t‖ ≤ η / R` and `T ≥ ‖x_0 - x*_η‖² / (2 C η²)` (while L722 states `‖x_0 - x*_η‖² / (C η²)`).
  Using the repaired tolerance `‖Δ_t‖ ≤ η / (2 * R)` (with `2 * (3m + 2) * R` in
  `eq:var_bounds`) and `T ≥ ‖x_0 - x*_η‖² / (C η²)` yields `B_η(bar x_T) - B_η(x*_η) ≤ η/2 + η/2
  = η`.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

/-! ### 1. Convexity and Subgradient Inequality for `logBarrier` -/

section ConvexLogBarrier

/-- Under `P.IsConvex`, the strict feasible set `P.strictFeasibleSet` is convex. -/
theorem convex_strictFeasibleSet {d m : ℕ} {P : BarrierProgram d m} (hconv : P.IsConvex) :
    Convex ℝ P.strictFeasibleSet := by
  intro x hx y hy a b ha hb hab i
  have hle := (hconv.2 i).2 (mem_univ x) (mem_univ y) ha hb hab
  rw [smul_eq_mul, smul_eq_mul] at hle
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; nlinarith [hy i]
  · exact lt_of_le_of_lt hle (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg ha_pos (hx i)) (mul_nonpos_of_nonneg_of_nonpos hb (hy i).le))

/-- Under `P.IsConvex` and `0 ≤ η`, `P.logBarrier η` is convex on `P.strictFeasibleSet`. -/
theorem convexOn_logBarrier {d m : ℕ} {P : BarrierProgram d m} {η : ℝ}
    (hconv : P.IsConvex) (hη : 0 ≤ η) :
    ConvexOn ℝ P.strictFeasibleSet (P.logBarrier η) := by
  refine ⟨convex_strictFeasibleSet hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hobj_le : P.obj (a • x + b • y) ≤ a * P.obj x + b * P.obj y := by
    simpa only [smul_eq_mul] using hconv.1.2 (mem_univ x) (mem_univ y) ha hb hab
  have hlog_le : ∀ i : Fin m, -Real.log (-P.con i (a • x + b • y)) ≤
      a * (-Real.log (-P.con i x)) + b * (-Real.log (-P.con i y)) := fun i ↦ by
    have hcon_le : P.con i (a • x + b • y) ≤ a * P.con i x + b * P.con i y := by
      simpa only [smul_eq_mul] using (hconv.2 i).2 (mem_univ x) (mem_univ y) ha hb hab
    have hx_pos : 0 < -P.con i x := neg_pos.mpr (hx i)
    have hy_pos : 0 < -P.con i y := neg_pos.mpr (hy i)
    have hcomb_pos : 0 < a * (-P.con i x) + b * (-P.con i y) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_pos) (mul_nonneg hb hy_pos.le)
    have hlog_mono := Real.log_le_log hcomb_pos (by linarith : a * (-P.con i x) +
      b * (-P.con i y) ≤ -P.con i (a • x + b • y))
    have hlog_conc : a * Real.log (-P.con i x) + b * Real.log (-P.con i y) ≤
        Real.log (a * (-P.con i x) + b * (-P.con i y)) := by
      simpa only [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 hx_pos hy_pos ha hb hab
    linarith
  have hsum_le : ∑ i : Fin m, -Real.log (-P.con i (a • x + b • y)) ≤
      a * (∑ i : Fin m, -Real.log (-P.con i x)) +
        b * (∑ i : Fin m, -Real.log (-P.con i y)) :=
    (Finset.sum_le_sum fun i _ ↦ hlog_le i).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  simp only [BarrierProgram.logBarrier_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hsum_le hη]

private lemma sub_le_inner_gradient_of_convexOn_set {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g x y : EuclideanSpace ℝ (Fin d)} (hf : ConvexOn ℝ s f)
    (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientAt f g y) :
    f y - f x ≤ ⟪g, y - x⟫_ℝ := by
  have hdiff' : HasDerivAt (fun t : ℝ ↦ f (y + t • (x - y))) ⟪g, x - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g)
        (y + (0 : ℝ) • (x - y)) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hg
    have hcomp := hfd.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ f (y + t • (x - y)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g) (x - y)) 0 at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hslope : Tendsto (fun t : ℝ ↦ (f (y + t • (x - y)) - f y) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, x - y⟫_ℝ) := by
    have hs' := (hasDerivAt_iff_tendsto_slope.mp hdiff').mono_left
      (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
    exact hs'.congr' (Eventually.of_forall fun t ↦ by simp [slope_def_field])
  have hsecant : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (f (y + t • (x - y)) - f y) / t ≤ f x - f y := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hconv := hf.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • y + t • x = y + t • (x - y) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]; linarith
  have hle : ⟪g, x - y⟫_ℝ ≤ f x - f y := le_of_tendsto hslope hsecant
  rw [show ⟪g, y - x⟫_ℝ = -⟪g, x - y⟫_ℝ by rw [← inner_neg_right, neg_sub]]
  linarith

/-- First-order subgradient inequality for `P.logBarrier η` under `P.IsConvex`. -/
theorem sub_le_inner_gradient_logBarrier_of_convex {d m : ℕ} {P : BarrierProgram d m} {η : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hconv : P.IsConvex) (hη : 0 ≤ η)
    (hx : x ∈ P.strictFeasibleSet) (hy : y ∈ P.strictFeasibleSet)
    (hobj : DifferentiableAt ℝ P.obj y) (hcon : ∀ i, DifferentiableAt ℝ (P.con i) y) :
    P.logBarrier η y - P.logBarrier η x ≤ ⟪P.logBarrierGrad η y, y - x⟫_ℝ :=
  sub_le_inner_gradient_of_convexOn_set (convexOn_logBarrier hconv hη) hx hy
    (P.hasGradientAt_logBarrier hy hobj hcon)

end ConvexLogBarrier

/-! ### 2. Weighted Average Iterate and Jensen's Inequality -/

section WeightedAverage

/-- Step-size-weighted average iterate `bar x_T := (∑ t < T, γ t)⁻¹ • ∑ t < T, γ t • y t`. -/
noncomputable def weightedAvgIterate {d : ℕ} (γ : ℕ → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (∑ t ∈ Finset.range T, γ t)⁻¹ • ∑ t ∈ Finset.range T, γ t • y t

/-- Definitional unfolding of `weightedAvgIterate`. -/
theorem weightedAvgIterate_def {d : ℕ} (γ : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)) :
    weightedAvgIterate γ y =
      fun T ↦ (∑ t ∈ Finset.range T, γ t)⁻¹ • ∑ t ∈ Finset.range T, γ t • y t := rfl

@[simp, grind =]
theorem weightedAvgIterate_apply {d : ℕ} (γ : ℕ → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    weightedAvgIterate γ y T =
      (∑ t ∈ Finset.range T, γ t)⁻¹ • ∑ t ∈ Finset.range T, γ t • y t := rfl

private lemma weightedAvgIterate_eq_sum {d : ℕ} (γ : ℕ → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T, (γ t / ∑ s ∈ Finset.range T, γ s) • y t =
      weightedAvgIterate γ y T := by
  rw [weightedAvgIterate_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, div_eq_inv_mul]

/-- Under convexity, any positively weighted average of strictly feasible iterates remains
strictly feasible. -/
theorem weightedAvgIterate_mem_strictFeasibleSet {d m : ℕ} {P : BarrierProgram d m}
    {γ : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hconv : P.IsConvex) (hγ_nn : ∀ t < T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t) (hy : ∀ t < T, y t ∈ P.strictFeasibleSet) :
    weightedAvgIterate γ y T ∈ P.strictFeasibleSet := by
  have hmem := (convex_strictFeasibleSet hconv).sum_mem (t := Finset.range T)
    (w := fun t ↦ γ t / ∑ s ∈ Finset.range T, γ s)
    (fun t ht ↦ div_nonneg (hγ_nn t (Finset.mem_range.mp ht)) hγ_sum.le)
    (by rw [← Finset.sum_div, div_self hγ_sum.ne'])
    (fun t ht ↦ hy t (Finset.mem_range.mp ht))
  rwa [weightedAvgIterate_eq_sum] at hmem

/-- Jensen's inequality for `P.logBarrier η` on `weightedAvgIterate`. -/
theorem logBarrier_weightedAvgIterate_le {d m : ℕ} {P : BarrierProgram d m} {η : ℝ}
    {γ : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hconv : P.IsConvex) (hη : 0 ≤ η) (hγ_nn : ∀ t < T, 0 ≤ γ t)
    (hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t) (hy : ∀ t < T, y t ∈ P.strictFeasibleSet) :
    P.logBarrier η (weightedAvgIterate γ y T) ≤
      (∑ t ∈ Finset.range T, γ t)⁻¹ * ∑ t ∈ Finset.range T, γ t * P.logBarrier η (y t) := by
  set S : ℝ := ∑ t ∈ Finset.range T, γ t
  have hjensen := (convexOn_logBarrier hconv hη).map_sum_le (t := Finset.range T)
    (w := fun t ↦ γ t / S)
    (fun t ht ↦ div_nonneg (hγ_nn t (Finset.mem_range.mp ht)) hγ_sum.le)
    (by rw [← Finset.sum_div, div_self hγ_sum.ne'])
    (fun t ht ↦ hy t (Finset.mem_range.mp ht))
  have hrhs : ∑ t ∈ Finset.range T, (γ t / S) • P.logBarrier η (y t) =
      S⁻¹ * ∑ t ∈ Finset.range T, γ t * P.logBarrier η (y t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_eq_mul, div_eq_inv_mul]; ring
  rwa [weightedAvgIterate_eq_sum, hrhs] at hjensen

end WeightedAverage

/-! ### 3. Three-Point Identity and Deterministic Convex Convergence (`thm:convex`) -/

section ConvexDescent

/-- Three-point identity for a gradient step `xNext = x - γ • g`:
`2 * γ * ⟪g, xNext - u⟫_ℝ = ‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 - ‖xNext - x‖ ^ 2`. -/
theorem two_mul_step_inner_eq {d : ℕ} {xNext x g u : EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hx : xNext = x - γ • g) :
    2 * γ * ⟪g, xNext - u⟫_ℝ = ‖x - u‖ ^ 2 - ‖xNext - u‖ ^ 2 - ‖xNext - x‖ ^ 2 := by
  have hdiff : x - u = (x - xNext) + (xNext - u) := by abel
  have hstep : x - xNext = γ • g := by rw [hx]; abel
  have hsq : ‖x - u‖ ^ 2 = ‖x - xNext‖ ^ 2 + 2 * ⟪x - xNext, xNext - u⟫_ℝ + ‖xNext - u‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real]
  rw [norm_sub_rev x xNext, hstep, real_inner_smul_left] at hsq
  linarith

/-- One-step convex log-barrier descent bound (`eq1` in `thm:convex`). -/
theorem convex_step_logBarrier_le {d m : ℕ} {P : BarrierProgram d m} {L₀ M₀ η γ : ℝ}
    {L M : Fin m → ℝ} {x xEta g : EuclideanSpace ℝ (Fin d)}
    (hconv : P.IsConvex) (hη : 0 ≤ η) (hx : x ∈ P.strictFeasibleSet)
    (hxEta : xEta ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hγ : 0 ≤ γ)
    (hγ_m2 : γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x)
      (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹)
    (hstep : ∀ i, γ * ‖g‖ ≤
      stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i)) :
    2 * γ * (P.logBarrier η (x - γ • g) - P.logBarrier η xEta) ≤
      ‖x - xEta‖ ^ 2 - ‖(x - γ • g) - xEta‖ ^ 2 -
        2 * γ * ⟪g - P.logBarrierGrad η x, (x - γ • g) - xEta⟫_ℝ := by
  set m2 := localSmoothConst η M₀ M (fun i ↦ -P.con i x) (fun i ↦ dirProj (∇ (P.con i) x) g)
  have hfeas := P.strictFeasibleSet_subset_feasibleSet hx
  have hdesc := logBarrier_descent_le (P := P) (η := η) hx hcon_cont hls hη hγ hstep
  have hsub := sub_le_inner_gradient_logBarrier_of_convex hconv hη hxEta hx
    (hls.2.2.2.2.1 x hfeas) (fun i ↦ hls.2.2.2.2.2.1 i x hfeas)
  have hm2_pos : 0 < m2 :=
    localSmoothConst_pos hls.2.1 hη (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hx i))
  have hm2_γ : m2 * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hγ_m2 hm2_pos.le).trans_eq (mul_inv_cancel₀ hm2_pos.ne')
  have hinner_split :
      -γ * ⟪P.logBarrierGrad η x, g⟫_ℝ + ⟪P.logBarrierGrad η x, x - xEta⟫_ℝ =
        ⟪g, (x - γ • g) - xEta⟫_ℝ - ⟪g - P.logBarrierGrad η x, (x - γ • g) - xEta⟫_ℝ := by
    have h1 : -γ * ⟪P.logBarrierGrad η x, g⟫_ℝ = ⟪P.logBarrierGrad η x, (x - γ • g) - x⟫_ℝ := by
      rw [show (x - γ • g) - x = -(γ • g) by abel, inner_neg_right, real_inner_smul_right]
      ring
    rw [h1, ← inner_add_right, show ((x - γ • g) - x) + (x - xEta) = (x - γ • g) - xEta by abel,
      inner_sub_left]; ring
  have hcomb : P.logBarrier η (x - γ • g) - P.logBarrier η xEta ≤
      ⟪g, (x - γ • g) - xEta⟫_ℝ - ⟪g - P.logBarrierGrad η x, (x - γ • g) - xEta⟫_ℝ +
        (m2 / 2) * γ ^ 2 * ‖g‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 2 * γ)
  have h3pt := two_mul_step_inner_eq (xNext := x - γ • g) (x := x) (g := g) (u := xEta) rfl
  have hnorm_step : ‖(x - γ • g) - x‖ ^ 2 = γ ^ 2 * ‖g‖ ^ 2 := by
    rw [show (x - γ • g) - x = -(γ • g) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ, mul_pow]
  have hquad_le : 2 * γ * ((m2 / 2) * γ ^ 2 * ‖g‖ ^ 2) ≤ ‖(x - γ • g) - x‖ ^ 2 := by
    rw [hnorm_step, show 2 * γ * ((m2 / 2) * γ ^ 2 * ‖g‖ ^ 2) =
      (m2 * γ) * (γ ^ 2 * ‖g‖ ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_right hm2_γ (by positivity)).trans_eq (one_mul _)
  linarith

/-- Weighted telescoping convergence bound for convex log-barrier SGD with the repaired
`δBar * R` error term (`thm:convex`, L778–796). -/
theorem convex_logBarrier_sub_le_of_good {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η R δBar : ℝ} {L M : Fin m → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ} {xEta : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hconv : P.IsConvex) (hη : 0 ≤ η) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet) (hxEta : xEta ∈ P.strictFeasibleSet)
    (hx_step : ∀ t < T, x (t + 1) = x t - γ t • g t)
    (hγ_nn : ∀ t < T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t)
    (hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹)
    (hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i))
    (hR : ∀ t < T, ‖x (t + 1) - xEta‖ ≤ R)
    (hδ : ∀ t < T, ‖g t - P.logBarrierGrad η (x t)‖ ≤ δBar) :
    P.logBarrier η (weightedAvgIterate γ (fun t ↦ x (t + 1)) T) - P.logBarrier η xEta ≤
      ‖x 0 - xEta‖ ^ 2 / (2 * ∑ t ∈ Finset.range T, γ t) + δBar * R := by
  have hterm : ∀ t ∈ Finset.range T,
      2 * γ t * (P.logBarrier η (x (t + 1)) - P.logBarrier η xEta) ≤
        (‖x t - xEta‖ ^ 2 - ‖x (t + 1) - xEta‖ ^ 2) + 2 * γ t * (δBar * R) := fun t ht ↦ by
    have ht_lt := Finset.mem_range.mp ht
    have hst := convex_step_logBarrier_le hconv hη (hx t ht_lt.le) hxEta hcon_cont hls
      (hγ_nn t ht_lt) (hγ_m2 t ht_lt) (hstep t ht_lt)
    rw [← hx_step t ht_lt] at hst
    have herr : -⟪g t - P.logBarrierGrad η (x t), x (t + 1) - xEta⟫_ℝ ≤ δBar * R :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hδ t ht_lt) (hR t ht_lt) (norm_nonneg _)
          ((norm_nonneg _).trans (hδ t ht_lt))))
    linarith [mul_le_mul_of_nonneg_left herr (by linarith [hγ_nn t ht_lt] : 0 ≤ 2 * γ t)]
  set S : ℝ := ∑ t ∈ Finset.range T, γ t
  have hsum_le :
      ∑ t ∈ Finset.range T, 2 * γ t * (P.logBarrier η (x (t + 1)) - P.logBarrier η xEta) ≤
        ‖x 0 - xEta‖ ^ 2 + (2 * S) * (δBar * R) := by
    calc ∑ t ∈ Finset.range T, 2 * γ t * (P.logBarrier η (x (t + 1)) - P.logBarrier η xEta)
        ≤ ∑ t ∈ Finset.range T,
            ((‖x t - xEta‖ ^ 2 - ‖x (t + 1) - xEta‖ ^ 2) + 2 * γ t * (δBar * R)) :=
          Finset.sum_le_sum hterm
      _ = (‖x 0 - xEta‖ ^ 2 - ‖x T - xEta‖ ^ 2) + (2 * S) * (δBar * R) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t ↦ ‖x t - xEta‖ ^ 2) T,
            ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ‖x 0 - xEta‖ ^ 2 + (2 * S) * (δBar * R) := by linarith [sq_nonneg ‖x T - xEta‖]
  have hjensen := logBarrier_weightedAvgIterate_le hconv hη hγ_nn hγ_sum
    (fun t ht ↦ hx (t + 1) ht) (y := fun t ↦ x (t + 1))
  have hsum_eq :
      ∑ t ∈ Finset.range T, 2 * γ t * (P.logBarrier η (x (t + 1)) - P.logBarrier η xEta) =
        2 * ((∑ t ∈ Finset.range T, γ t * P.logBarrier η (x (t + 1))) -
          S * P.logBarrier η xEta) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have havg_sub :
      (S⁻¹ * ∑ t ∈ Finset.range T, γ t * P.logBarrier η (x (t + 1))) - P.logBarrier η xEta =
        (2 * S)⁻¹ *
          ∑ t ∈ Finset.range T, 2 * γ t * (P.logBarrier η (x (t + 1)) - P.logBarrier η xEta) := by
    rw [hsum_eq]; field_simp [hγ_sum.ne']
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (2 * S)⁻¹)
  have hrhs_eq : (2 * S)⁻¹ * (‖x 0 - xEta‖ ^ 2 + (2 * S) * (δBar * R)) =
      ‖x 0 - xEta‖ ^ 2 / (2 * S) + δBar * R := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, inv_mul_eq_div]
  linarith

/-- Repaired deterministic convex round convergence (`thm:convex`, L722–726, L827–830): accepts
arbitrary `x 0 ∈ P.strictFeasibleSet` and `‖x 0 - xEta‖ ^ 2 / (C * η ^ 2) ≤ T` with
`‖g t - P.logBarrierGrad η (x t)‖ ≤ η / (2 * R)` so restart rounds compose directly. -/
theorem convex_round_convergence_of_good {d m : ℕ} {P : BarrierProgram d m}
    {L₀ M₀ η C R : ℝ} {L M : Fin m → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ} {xEta : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hconv : P.IsConvex) (hη : 0 < η) (hC : 0 < C) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet) (hxEta : xEta ∈ P.strictFeasibleSet)
    (hx_step : ∀ t < T, x (t + 1) = x t - γ t • g t)
    (hγ_low : ∀ t < T, C * η ≤ γ t)
    (hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹)
    (hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i))
    (hR : ∀ t < T, ‖x (t + 1) - xEta‖ ≤ R)
    (hδ : ∀ t < T, ‖g t - P.logBarrierGrad η (x t)‖ ≤ η / (2 * R))
    (hT_bound : ‖x 0 - xEta‖ ^ 2 / (C * η ^ 2) ≤ (T : ℝ)) :
    weightedAvgIterate γ (fun t ↦ x (t + 1)) T ∈ P.strictFeasibleSet ∧
      P.logBarrier η (weightedAvgIterate γ (fun t ↦ x (t + 1)) T) - P.logBarrier η xEta ≤ η := by
  have hγ_nn : ∀ t < T, 0 ≤ γ t := fun t ht ↦ le_trans (by positivity) (hγ_low t ht)
  have hsum_ge : (T : ℝ) * (C * η) ≤ ∑ t ∈ Finset.range T, γ t :=
    (Finset.sum_le_sum fun t ht ↦ hγ_low t (Finset.mem_range.mp ht)).trans_eq' (by simp)
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hγ_sum : 0 < ∑ t ∈ Finset.range T, γ t := lt_of_lt_of_le (by positivity) hsum_ge
  refine ⟨weightedAvgIterate_mem_strictFeasibleSet hconv hγ_nn hγ_sum
    (fun t ht ↦ hx (t + 1) ht), ?_⟩
  have hsub := convex_logBarrier_sub_le_of_good hconv hη.le hcon_cont hls hx hxEta hx_step
    hγ_nn hγ_sum hγ_m2 hstep hR hδ
  have hsq_le : ‖x 0 - xEta‖ ^ 2 ≤ (∑ t ∈ Finset.range T, γ t) * η := by
    have h1 : ‖x 0 - xEta‖ ^ 2 ≤ (T : ℝ) * (C * η ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hT_bound
    have h2 : (T : ℝ) * (C * η ^ 2) = (T : ℝ) * (C * η) * η := by ring
    linarith [mul_le_mul_of_nonneg_right hsum_ge hη.le]
  have hfirst_le : ‖x 0 - xEta‖ ^ 2 / (2 * ∑ t ∈ Finset.range T, γ t) ≤ η / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hsecond_eq : (η / (2 * R)) * R = η / 2 := by field_simp [hR_pos.ne']
  linarith

/-- Primal objective suboptimality corollary (`thm:convex` + `lemma:connection`). -/
theorem convex_obj_sub_min_le_of_good {d m : ℕ} [NeZero d] [NeZero m] {P : BarrierProgram d m}
    {R β η L₀ M₀ Lmax βHat C : ℝ} {L M : Fin m → ℝ}
    {x g : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℕ → ℝ}
    {xStart xEta xStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hdiam : P.HasBoundedDiameter R) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xStart β) (hconv : P.IsConvex)
    (hcon_cont : ∀ i, Continuous (P.con i))
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hη_pos : 0 < η) (hη_le : η ≤ β / 2) (hC : 0 < C) (hT_pos : 0 < T)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet) (hx : ∀ t ≤ T, x t ∈ P.strictFeasibleSet)
    (hx_step : ∀ t < T, x (t + 1) = x t - γ t • g t) (hγ_low : ∀ t < T, C * η ≤ γ t)
    (hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
      (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹)
    (hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i))
    (hδ : ∀ t < T, ‖g t - P.logBarrierGrad η (x t)‖ ≤ η / (2 * R))
    (hT_bound : ‖x 0 - xEta‖ ^ 2 / (C * η ^ 2) ≤ (T : ℝ)) :
    P.obj (weightedAvgIterate γ (fun t ↦ x (t + 1)) T) - P.obj xStar ≤
      η * ((m : ℝ) + 1) +
        η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β)) := by
  have hR : ∀ t < T, ‖x (t + 1) - xEta‖ ≤ R := fun t ht ↦
    hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet (hx (t + 1) ht)) _
      (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
  obtain ⟨hxBar_mem, hxBar_sub⟩ := convex_round_convergence_of_good hconv hη_pos hC hdiam.1 hT_pos
    hcon_cont hls hx hxEta_mem hx_step hγ_low hγ_m2 hstep hR hδ hT_bound
  exact P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont hLmax₀ hLmax
    hβHat_pos hβHat hη_pos hη_le hxEta_mem hxEta_min hxStar_mem hxBar_mem hxBar_sub

end ConvexDescent

/-! ### 4. `3m + 2` Noise Bounds, `O(η⁻⁶)` Complexity, and High-Probability Convergence -/

section ComplexityAndProb

/-- Repaired `3m + 2` algebraic noise bound (`eq:var_bounds` with factor `2`): achieves error
`≤ η / (2 * R)` for `convex_round_convergence_of_good`. -/
theorem delta_norm_le_eta_div_two_R_of_bounds {d m : ℕ} {P : BarrierProgram d m}
    {η R cLo b₀ radGrad₀ : ℝ} {L barAlpha bCon radGrad radVal : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hR : 0 < R) (hcLo : 0 < cLo)
    (hcon_ge : ∀ i, 2 * cLo ≤ -P.con i x) (hbar_ge : ∀ i, cLo ≤ barAlpha i)
    (hL_pos : ∀ i, 0 < L i)
    (hb₀ : b₀ ≤ η / (2 * (3 * (m : ℝ) + 2) * R))
    (hrad₀ : radGrad₀ ≤ η / (2 * (3 * (m : ℝ) + 2) * R))
    (hbCon : ∀ i, bCon i ≤ cLo / (2 * (3 * (m : ℝ) + 2) * R))
    (hradCon : ∀ i, radGrad i ≤ cLo / (2 * (3 * (m : ℝ) + 2) * R))
    (hradVal : ∀ i, radVal i ≤ cLo ^ 2 / ((3 * (m : ℝ) + 2) * L i * R)) :
    (b₀ + radGrad₀) + ∑ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) +
        ∑ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤
      η / (2 * R) := by
  let u : ℝ := η / (2 * (3 * (m : ℝ) + 2) * R)
  have hu_pos : 0 < u := by positivity
  have h1 : b₀ + radGrad₀ ≤ 2 * u := by linarith
  have h2_term : ∀ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) ≤ 2 * u := fun i ↦ by
    have hbar_pos : 0 < barAlpha i := lt_of_lt_of_le hcLo (hbar_ge i)
    have hsum_le : bCon i + radGrad i ≤ 2 * (cLo / (2 * (3 * (m : ℝ) + 2) * R)) := by
      linarith [hbCon i, hradCon i]
    have hinv : η / barAlpha i ≤ η / cLo := div_le_div_of_nonneg_left hη.le hcLo (hbar_ge i)
    calc (η / barAlpha i) * (bCon i + radGrad i)
        ≤ (η / barAlpha i) * (2 * (cLo / (2 * (3 * (m : ℝ) + 2) * R))) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hη.le hbar_pos.le)
      _ ≤ (η / cLo) * (2 * (cLo / (2 * (3 * (m : ℝ) + 2) * R))) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = 2 * u := by dsimp [u]; field_simp [hcLo.ne', hR.ne']
  have h3_term : ∀ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤ u :=
    fun i ↦ by
      have hα_pos : 0 < -P.con i x := lt_of_lt_of_le (by positivity) (hcon_ge i)
      have hbar_pos : 0 < barAlpha i := lt_of_lt_of_le hcLo (hbar_ge i)
      have hden_ge : 2 * cLo ^ 2 ≤ (-P.con i x) * barAlpha i := by
        have h := mul_le_mul (hcon_ge i) (hbar_ge i) hcLo.le (by positivity)
        linarith [sq cLo]
      have hnum_le : η * L i * radVal i ≤ η * L i * (cLo ^ 2 / ((3 * (m : ℝ) + 2) * L i * R)) :=
        mul_le_mul_of_nonneg_left (hradVal i) (mul_nonneg hη.le (hL_pos i).le)
      have hnum_eq : η * L i * (cLo ^ 2 / ((3 * (m : ℝ) + 2) * L i * R)) =
          (η * cLo ^ 2) / ((3 * (m : ℝ) + 2) * R) := by field_simp [(hL_pos i).ne']
      calc η * L i * radVal i / ((-P.con i x) * barAlpha i)
          ≤ ((η * cLo ^ 2) / ((3 * (m : ℝ) + 2) * R)) / ((-P.con i x) * barAlpha i) :=
            div_le_div_of_nonneg_right (hnum_le.trans_eq hnum_eq) (mul_pos hα_pos hbar_pos).le
        _ ≤ ((η * cLo ^ 2) / ((3 * (m : ℝ) + 2) * R)) / (2 * cLo ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = u := by dsimp [u]; field_simp [hcLo.ne']
  have h2 : ∑ i : Fin m, (η / barAlpha i) * (bCon i + radGrad i) ≤ (m : ℝ) * (2 * u) :=
    (Finset.sum_le_sum fun i _ ↦ h2_term i).trans_eq (by simp)
  have h3 : ∑ i : Fin m, η * L i * radVal i / ((-P.con i x) * barAlpha i) ≤ (m : ℝ) * u :=
    (Finset.sum_le_sum fun i _ ↦ h3_term i).trans_eq (by simp)
  have hcalc : 2 * u + (m : ℝ) * (2 * u) + (m : ℝ) * u = η / (2 * R) := by
    dsimp [u]; field_simp [show (3 * (m : ℝ) + 2) ≠ 0 by positivity]; ring
  linarith

/-- Per-iteration mini-batch sample size `n = O(η⁻⁴)` required by `thm:convex` and
`lemma:keeping_distance`. -/
noncomputable def batchSizeConvex (m d : ℕ) (c η R Lmax K σValMax σGradMax δ : ℝ) : ℕ :=
  let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
  let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
  let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
  let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
  let nGrad := 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
  Nat.ceil (max 1 (max nVal nGrad))

/-- Definitional unfolding of `batchSizeConvex`. -/
theorem batchSizeConvex_def (m d : ℕ) (c η R Lmax K σValMax σGradMax : ℝ) :
    batchSizeConvex m d c η R Lmax K σValMax σGradMax = fun δ ↦
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
      let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
      let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
      let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
      let nGrad :=
        8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

@[simp, grind =]
theorem batchSizeConvex_apply (m d : ℕ) (c η R Lmax K σValMax σGradMax δ : ℝ) :
    batchSizeConvex m d c η R Lmax K σValMax σGradMax δ =
      let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
        ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
      let epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
      let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
      let nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
      let nGrad :=
        8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
      Nat.ceil (max 1 (max nVal nGrad)) := rfl

/-- `batchSizeConvex` is always strictly positive (`≥ 1`). -/
theorem batchSizeConvex_pos (m d : ℕ) (c η R Lmax K σValMax σGradMax δ : ℝ) :
    0 < batchSizeConvex m d c η R Lmax K σValMax σGradMax δ := by
  rw [batchSizeConvex_apply, Nat.ceil_pos]
  exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Concentration radius bounds implied by `batchSizeConvex ≤ n`. -/
theorem batchSizeConvex_radBounds {m d n : ℕ}
    {c η R Lmax K σValMax σGradMax δ cVal cGrad₀ cGrad : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hcVal : cVal ≤ σValMax ^ 2) (hcGrad₀ : cGrad₀ ≤ σGradMax ^ 2) (hcGrad : cGrad ≤ σGradMax ^ 2)
    (hn : batchSizeConvex m d c η R Lmax K σValMax σGradMax δ ≤ n) :
    √(2 * (cVal / n) * Real.log (2 / δ)) ≤
        min (min ((c * η) / 2) (2 * c ^ 2 * η))
          ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R)) ∧
      √(8 * (cGrad₀ / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
        min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4) ∧
      √(8 * (cGrad / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤
        min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8)) := by
  set epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
  set epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
  set epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
  set nVal := 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2
  set nGrad := 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
  have hn_pos : 0 < n :=
    lt_of_lt_of_le (batchSizeConvex_pos m d c η R Lmax K σValMax σGradMax δ) hn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have heV_pos : 0 < epsVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have heG₀_pos : 0 < epsGrad₀ := lt_min (by positivity) (by positivity)
  have heG_pos : 0 < epsGrad := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heG_min_pos : 0 < min epsGrad₀ epsGrad := lt_min heG₀_pos heG_pos
  have hceil : max 1 (max nVal nGrad) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hnVal_le : nVal ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hceil)
  have hnGrad_le : nGrad ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hceil)
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hradV : √(2 * (cVal / n) * Real.log (2 / δ)) ≤ epsVal := by
    rw [← Real.sqrt_sq heV_pos.le]; refine Real.sqrt_le_sqrt ?_
    calc 2 * (cVal / n) * Real.log (2 / δ)
        = (2 * cVal * Real.log (2 / δ)) / n := by ring
      _ ≤ (2 * σValMax ^ 2 * Real.log (2 / δ)) / n := by gcongr
      _ ≤ epsVal ^ 2 := by
          rw [div_le_iff₀ hn_r]; linarith [(div_le_iff₀ (sq_pos_of_pos heV_pos)).mp hnVal_le]
  have hradG : ∀ cG, cG ≤ σGradMax ^ 2 →
      √(8 * (cG / n) * (d * Real.log 5 + Real.log (1 / δ))) ≤ min epsGrad₀ epsGrad :=
    fun cG hcG ↦ by
      rw [← Real.sqrt_sq heG_min_pos.le]; refine Real.sqrt_le_sqrt ?_
      calc 8 * (cG / n) * (d * Real.log 5 + Real.log (1 / δ))
          = (8 * cG * (d * Real.log 5 + Real.log (1 / δ))) / n := by ring
        _ ≤ (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ))) / n := by gcongr
        _ ≤ (min epsGrad₀ epsGrad) ^ 2 := by
            rw [div_le_iff₀ hn_r]
            linarith [(div_le_iff₀ (sq_pos_of_pos heG_min_pos)).mp hnGrad_le]
  exact ⟨hradV, (hradG cGrad₀ hcGrad₀).trans (min_le_left _ _),
    (hradG cGrad hcGrad).trans (min_le_right _ _)⟩

/-- `O(η⁻⁴)` upper bound on `batchSizeConvex` for `η ∈ (0, η₀]`. -/
theorem batchSizeConvex_le (m d : ℕ) {c η η₀ R Lmax K σValMax σGradMax δ : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch := 2 * max (η₀ ^ 4)
      (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2))
    (batchSizeConvex m d c η R Lmax K σValMax σGradMax δ : ℝ) ≤ Cbatch / η ^ 4 := by
  intro kVal kGrad Cbatch
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hkV_pos : 0 < kVal := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hkG_pos : 0 < kGrad := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
    ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
  set epsGrad₀ := min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4)
  set epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
  have heV_ge : kVal * η ^ 2 ≤ epsVal := by
    refine le_min (le_min ?_ ?_) ?_
    · calc kVal * η ^ 2 ≤ (c / (2 * η₀)) * (η * η₀) :=
            mul_le_mul (min_le_of_left_le (min_le_left _ _)) (by nlinarith) (sq_nonneg _)
              (by positivity)
        _ = (c * η) / 2 := by field_simp [hη₀_pos.ne']
    · calc kVal * η ^ 2 ≤ (2 * c ^ 2 / η₀) * (η * η₀) :=
            mul_le_mul (min_le_of_left_le (min_le_right _ _)) (by nlinarith) (sq_nonneg _)
              (by positivity)
        _ = 2 * c ^ 2 * η := by field_simp [hη₀_pos.ne']
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq (by ring)
  have heG_ge : kGrad * η ≤ min epsGrad₀ epsGrad := by
    refine le_min (le_min ?_ ?_) (le_min ?_ (le_min ?_ ?_))
    · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_left _ _)) hη.le).trans_eq
        (by ring)
    · calc kGrad * η ≤ (K / (4 * η₀)) * η₀ :=
            mul_le_mul (min_le_of_right_le (min_le_left _ _)) hη₀ hη.le (by positivity)
        _ = K / 4 := by field_simp [hη₀_pos.ne']
    · exact (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_right _ _)) hη.le).trans_eq
        (by ring)
    · calc kGrad * η ≤ (c * K / η₀) * η₀ :=
            mul_le_mul (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))) hη₀ hη.le
              (by positivity)
        _ = c * K := by field_simp [hη₀_pos.ne']
    · calc kGrad * η ≤ (K / (8 * η₀)) * η₀ :=
            mul_le_mul (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) hη₀ hη.le
              (by positivity)
        _ = K / 8 := by field_simp [hη₀_pos.ne']
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hnVal_le : 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2 ≤
      (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2) / η ^ 4 := by
    have hinv : (epsVal ^ 2)⁻¹ ≤ (kVal ^ 2 * η ^ 4)⁻¹ := inv_anti₀ (by positivity)
      (calc kVal ^ 2 * η ^ 4 = (kVal * η ^ 2) ^ 2 := by ring
        _ ≤ epsVal ^ 2 := pow_le_pow_left₀ (by positivity) heV_ge 2)
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by ring)
  have hnGrad_le : 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) /
        (min epsGrad₀ epsGrad) ^ 2 ≤
      (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2) / η ^ 4 := by
    have hinv : ((min epsGrad₀ epsGrad) ^ 2)⁻¹ ≤ (kGrad ^ 2 * η ^ 2)⁻¹ :=
      inv_anti₀ (by positivity)
        (calc kGrad ^ 2 * η ^ 2 = (kGrad * η) ^ 2 := by ring
          _ ≤ (min epsGrad₀ epsGrad) ^ 2 := pow_le_pow_left₀ (by positivity) heG_ge 2)
    have hη_sq : η ^ 2 ≤ η₀ ^ 2 := pow_le_pow_left₀ hη.le hη₀ 2
    calc 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2
        ≤ 8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * (kGrad ^ 2 * η ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η ^ 2 / kGrad ^ 2) /
          η ^ 4 := by field_simp [hη.ne']
      _ ≤ (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2) /
          η ^ 4 := by gcongr
  set A := max (1 : ℝ) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2)
    (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) / (min epsGrad₀ epsGrad) ^ 2))
  have hA_le : A ≤ Cbatch / (2 * η ^ 4) := by
    have h1_le : (1 : ℝ) ≤ η₀ ^ 4 / η ^ 4 :=
      (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hη.le hη₀ 4)
    have hC_eq : Cbatch / (2 * η ^ 4) = max (η₀ ^ 4) (max (2 * σValMax ^ 2 * Real.log (2 / δ) /
        kVal ^ 2) (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 /
          kGrad ^ 2)) / η ^ 4 := by dsimp [Cbatch]; field_simp [hη.ne']
    rw [hC_eq]
    refine max_le (h1_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      (max_le (hnVal_le.trans (div_le_div_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) (by positivity)))
        (hnGrad_le.trans (div_le_div_of_nonneg_right
          (le_max_of_le_right (le_max_right _ _)) (by positivity))))
  have hceil_lt : (batchSizeConvex m d c η R Lmax K σValMax σGradMax δ : ℝ) < A + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hA_ge : 1 ≤ A := le_max_left _ _
  have h2A : A + 1 ≤ Cbatch / η ^ 4 := by
    have hhalf : Cbatch / (2 * η ^ 4) = (Cbatch / η ^ 4) / 2 := by ring
    linarith
  exact (hceil_lt.trans_le h2A).le

/-- Total `O(η⁻⁶)` first-order oracle sample complexity `T * n ≤ O(η⁻⁶)` when
`T ≤ 1 + R ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2)` and `0 < η ≤ η₀`. -/
theorem convex_sample_complexity_le (m d T : ℕ)
    {c η η₀ R Lmax K Mmax σValMax σGradMax δ : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K)
    (hMmax : 0 ≤ Mmax) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + R ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch := 2 * max (η₀ ^ 4)
      (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * σGradMax ^ 2 * (d * Real.log 5 + Real.log (1 / δ)) * η₀ ^ 2 / kGrad ^ 2))
    (T : ℝ) * (batchSizeConvex m d c η R Lmax K σValMax σGradMax δ : ℝ) ≤
      ((η₀ ^ 2 + R ^ 2 / C₀) * Cbatch) / η ^ 6 := by
  intro C₀ kVal kGrad Cbatch
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < C₀ := gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hC_ge : C₀ ≤ gammaLowerConst m c K Mmax η := by
    dsimp only [C₀]; rw [gammaLowerConst_apply, gammaLowerConst_apply]
    refine div_le_div_of_nonneg_left (by positivity)
      (lt_max_of_lt_left (by positivity)) (max_le_max (by gcongr) (by gcongr))
  have hT_le : (T : ℝ) ≤ (η₀ ^ 2 + R ^ 2 / C₀) / η ^ 2 := by
    calc (T : ℝ) ≤ 1 + R ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2) := hT
      _ ≤ η₀ ^ 2 / η ^ 2 + R ^ 2 / (C₀ * η ^ 2) := by
          gcongr
          exact (one_le_div (sq_pos_of_pos hη)).mpr (pow_le_pow_left₀ hη.le hη₀ 2)
      _ = (η₀ ^ 2 + R ^ 2 / C₀) / η ^ 2 := by field_simp [hC₀_pos.ne', hη.ne']
  have hn_le := batchSizeConvex_le m d (σValMax := σValMax) (σGradMax := σGradMax)
    hc hη hη₀ hR hLmax hK hδ0 hδ1
  calc (T : ℝ) * (batchSizeConvex m d c η R Lmax K σValMax σGradMax δ : ℝ)
      ≤ ((η₀ ^ 2 + R ^ 2 / C₀) / η ^ 2) * (Cbatch / η ^ 4) :=
        mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)
    _ = ((η₀ ^ 2 + R ^ 2 / C₀) * Cbatch) / η ^ 6 := by ring

private lemma measureReal_gt_le_of_compl_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {r δ : ℝ}
    (hf : NullMeasurableSet {ω | r < f ω} μ)
    (hle : 1 - δ ≤ μ.real {ω | f ω ≤ r}) : μ.real {ω | r < f ω} ≤ δ := by
  have hprob := probReal_compl_eq_one_sub₀ hf
  rw [show {ω | r < f ω}ᶜ = {ω | f ω ≤ r} by ext ω; simp [not_lt]] at hprob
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

/-- Single-step stochastic oracle guarantee from `batchSizeConvex`: under mini-batch sampling
`batchMeasure μ n`, all 6 keeping-distance conditions plus `|thetaHat i| ≤ K` and
`‖g - P.logBarrierGrad η x‖ ≤ η / (2 * R)` hold simultaneously with probability
`≥ 1 - (m * δVal + (m + 1) * δGrad)`. -/
theorem probReal_oracle_goodStep_of_batchSizeConvex {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : BarrierProgram d m}
    (O : StochasticOracle d m Ω) {x : EuclideanSpace ℝ (Fin d)}
    {c η R L₀ M₀ Lmax K σValMax σGradMax b₀ δVal δGrad : ℝ}
    {L M : Fin m → ℝ} {bCon : Fin m → ℝ}
    {cVal : Fin m → ℝ≥0} {cGrad₀ : ℝ≥0} {cGrad : Fin m → ℝ≥0} {n : ℕ}
    (hx : x ∈ P.strictFeasibleSet) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hc : 0 < c) (hη : 0 < η) (hR : 0 < R) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax)
    (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ K)
    (hc_con : ∀ i, 2 * (c * η) ≤ -P.con i x)
    (hval : ∀ i, HasSubgaussianMGF (fun ξ ↦ O.valCon i x ξ - P.con i x) (cVal i) μ)
    (hgrad₀ : IsSubgaussianVec (fun ξ ↦ O.gradObj x ξ - ∫ ξ', O.gradObj x ξ' ∂μ) cGrad₀ μ)
    (hgrad : ∀ i, IsSubgaussianVec (fun ξ ↦ O.gradCon i x ξ - ∫ ξ', O.gradCon i x ξ' ∂μ)
      (cGrad i) μ)
    (hcVal : ∀ i, (cVal i : ℝ) ≤ σValMax ^ 2) (hcGrad₀ : (cGrad₀ : ℝ) ≤ σGradMax ^ 2)
    (hcGrad : ∀ i, (cGrad i : ℝ) ≤ σGradMax ^ 2)
    (hb₀ : b₀ ≤ min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4))
    (hbCon : ∀ i, bCon i ≤ min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8)))
    (hbias₀ : ‖(∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x‖ ≤ b₀)
    (hbiasCon : ∀ i, ‖(∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x‖ ≤ bCon i)
    (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1) (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeConvex m d c η R Lmax K σValMax σGradMax (min δVal δGrad) ≤ n) :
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
        ‖g - P.logBarrierGrad η x‖ ≤ η / (2 * R)} := by
  intro radVal radGrad
  have hK : 0 < K := by linarith
  have hcη : 0 < c * η := mul_pos hc hη
  have hn_pos : 0 < n :=
    lt_of_lt_of_le (batchSizeConvex_pos m d c η R Lmax K σValMax σGradMax (min δVal δGrad)) hn
  let μn := batchMeasure μ n
  let radGrad₀ : ℝ := √(8 * ((cGrad₀ : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
  have hδm0 : 0 < min δVal δGrad := lt_min hδVal0 hδGrad0
  have hδm1 : min δVal δGrad ≤ 1 := (min_le_left _ _).trans hδVal1
  have hlog2 : Real.log (2 / δVal) ≤ Real.log (2 / min δVal δGrad) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_two hδm0 (min_le_left _ _))
  have hlog1 : Real.log (1 / δGrad) ≤ Real.log (1 / min δVal δGrad) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_one hδm0 (min_le_right _ _))
  have hradV_le : ∀ i, radVal i ≤ min (min ((c * η) / 2) (2 * c ^ 2 * η))
      ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R)) := fun i ↦
    le_trans (Real.sqrt_le_sqrt (by gcongr))
      (batchSizeConvex_radBounds hc hη hR hLmax hK hδm0 hδm1 (hcVal i) hcGrad₀ (hcGrad i) hn).1
  have hradG₀_le : radGrad₀ ≤ min (η / (2 * (3 * (m : ℝ) + 2) * R)) (K / 4) :=
    le_trans (Real.sqrt_le_sqrt (by gcongr)) (batchSizeConvex_radBounds (cVal := 0) (cGrad := 0)
      hc hη hR hLmax hK hδm0 hδm1 (sq_nonneg _) hcGrad₀ (sq_nonneg _) hn).2.1
  have hradG_le : ∀ i, radGrad i ≤ min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R))
      (min (c * K) (K / 8)) := fun i ↦
    le_trans (Real.sqrt_le_sqrt (by gcongr)) (batchSizeConvex_radBounds (cVal := 0) (cGrad₀ := 0)
      hc hη hR hLmax hK hδm0 hδm1 (sq_nonneg _) (sq_nonneg _) (hcGrad i) hn).2.2
  have hsubVal : ∀ i : Fin m,
      HasSubgaussianMGF (fun ω ↦ batchAvgScalar (O.valCon i x) n ω - P.con i x)
        (cVal i / (n : ℝ≥0)) μn := fun i ↦ hasSubgaussianMGF_batchAvgScalar_sub (hval i) hn_pos
  have hsubGrad₀ : IsSubgaussianVec (fun ω ↦ batchAvgVec (O.gradObj x) n ω -
      ∫ ξ, O.gradObj x ξ ∂μ) (cGrad₀ / (n : ℝ≥0)) μn :=
    isSubgaussianVec_batchAvgVec_sub hgrad₀ hn_pos
  have hsubGrad : ∀ i : Fin m, IsSubgaussianVec (fun ω ↦ batchAvgVec (O.gradCon i x) n ω -
      ∫ ξ, O.gradCon i x ξ ∂μ) (cGrad i / (n : ℝ≥0)) μn :=
    fun i ↦ isSubgaussianVec_batchAvgVec_sub (hgrad i) hn_pos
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
        measurableSet_Ioi).union (NullMeasurableSet.iUnion fun i ↦
        (hsubGrad i).integrable_norm_euclideanSpace.aemeasurable.nullMeasurable
          measurableSet_Ioi))
  have hVal_le : ∀ i : Fin m, μn.real (Bval i) ≤ δVal := fun i ↦
    measureReal_gt_le_of_compl_ge ((hsubVal i).aemeasurable.norm.nullMeasurable measurableSet_Ioi)
      (by simpa [radVal, NNReal.coe_div, NNReal.coe_natCast] using
        probReal_abs_sub_le_sqrt_ge (hsubVal i) hδVal0 hδVal1)
  have hGrad₀_le : μn.real Bgrad₀ ≤ δGrad := measureReal_gt_le_of_compl_ge
    (hsubGrad₀.integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Ioi)
    (by simpa [radGrad₀, NNReal.coe_div, NNReal.coe_natCast] using
      probReal_norm_sub_le_sqrt_ge hsubGrad₀ hδGrad0 hδGrad1)
  have hGrad_le : ∀ i : Fin m, μn.real (Bgrad i) ≤ δGrad := fun i ↦ measureReal_gt_le_of_compl_ge
    ((hsubGrad i).integrable_norm_euclideanSpace.aemeasurable.nullMeasurable measurableSet_Ioi)
    (by simpa [radGrad, NNReal.coe_div, NNReal.coe_natCast] using
      probReal_norm_sub_le_sqrt_ge (hsubGrad i) hδGrad0 hδGrad1)
  have hB_le : μn.real B ≤ (m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad := by
    have hUval : μn.real (⋃ i : Fin m, Bval i) ≤ (m : ℝ) * δVal := by
      rw [show (⋃ i : Fin m, Bval i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Bval i by
        ext; simp]
      exact (measureReal_biUnion_finset_le Finset.univ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hVal_le i).trans_eq (by simp))
    have hUgrad : μn.real (⋃ i : Fin m, Bgrad i) ≤ (m : ℝ) * δGrad := by
      rw [show (⋃ i : Fin m, Bgrad i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Bgrad i by
        ext; simp]
      exact (measureReal_biUnion_finset_le Finset.univ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hGrad_le i).trans_eq (by simp))
    have hexp : ((m : ℝ) + 1) * δGrad = (m : ℝ) * δGrad + δGrad := by ring
    exact (measureReal_union_le _ _).trans (by
      linarith [measureReal_union_le (μ := μn) Bgrad₀ (⋃ i, Bgrad i)])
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
      ‖g - P.logBarrierGrad η x‖ ≤ η / (2 * R)} := by
    intro ω hω; dsimp only
    have hval_ok : ∀ i, |(-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x)| ≤ radVal i :=
      fun i ↦ by
        have hle : |batchAvgScalar (O.valCon i x) n ω - P.con i x| ≤ radVal i :=
          not_lt.mp fun hm ↦ hω (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hm⟩))
        rwa [show (-batchAvgScalar (O.valCon i x) n ω) - (-P.con i x) =
          -(batchAvgScalar (O.valCon i x) n ω - P.con i x) by ring, abs_neg]
    have hgrad₀_ok : ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖ ≤ b₀ + radGrad₀ := by
      have hle : ‖batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ‖ ≤ radGrad₀ :=
        not_lt.mp fun hm ↦ hω (Set.mem_union_right _ (Set.mem_union_left _ hm))
      calc ‖batchAvgVec (O.gradObj x) n ω - ∇ P.obj x‖
          = ‖(batchAvgVec (O.gradObj x) n ω - ∫ ξ, O.gradObj x ξ ∂μ) +
              ((∫ ξ, O.gradObj x ξ ∂μ) - ∇ P.obj x)‖ := by congr 1; abel
        _ ≤ radGrad₀ + b₀ := (norm_add_le _ _).trans (add_le_add hle hbias₀)
        _ = b₀ + radGrad₀ := add_comm _ _
    have hgrad_ok : ∀ i, ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ ≤
        bCon i + radGrad i := fun i ↦ by
      have hle : ‖batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ‖ ≤ radGrad i :=
        not_lt.mp fun hm ↦
          hω (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hm⟩)))
      calc ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖
          = ‖(batchAvgVec (O.gradCon i x) n ω - ∫ ξ, O.gradCon i x ξ ∂μ) +
              ((∫ ξ, O.gradCon i x ξ ∂μ) - ∇ (P.con i) x)‖ := by congr 1; abel
        _ ≤ radGrad i + bCon i := (norm_add_le _ _).trans (add_le_add hle (hbiasCon i))
        _ = bCon i + radGrad i := add_comm _ _
    have hgn_obj := (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls hx).trans hL₀
    have hgn_con : ∀ i, ‖∇ (P.con i) x‖ ≤ Lmax := fun i ↦
      (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls hx i).trans (hL i)
    have hrv_half : ∀ i, radVal i ≤ (c * η) / 2 := fun i ↦
      (hradV_le i).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hrv_quad : ∀ i, radVal i ≤ 2 * c ^ 2 * η := fun i ↦
      (hradV_le i).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hbar_ge : ∀ i, c * η ≤ -batchAvgScalar (O.valCon i x) n ω := fun i ↦ by
      linarith [(abs_le.mp (hval_ok i)).1, hc_con i, hrv_half i, hcη]
    have hbar_pos : ∀ i, 0 < -batchAvgScalar (O.valCon i x) n ω := fun i ↦
      lt_of_lt_of_le hcη (hbar_ge i)
    have hb₀_K : b₀ ≤ K / 4 := hb₀.trans (min_le_right _ _)
    have hrg₀_K : radGrad₀ ≤ K / 4 := hradG₀_le.trans (min_le_right _ _)
    have hbC_K : ∀ i, bCon i ≤ K / 8 := fun i ↦
      (hbCon i).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hrgC_K : ∀ i, radGrad i ≤ K / 8 := fun i ↦
      (hradG_le i).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbC_cK : ∀ i, bCon i ≤ c * K := fun i ↦
      (hbCon i).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrgC_cK : ∀ i, radGrad i ≤ c * K := fun i ↦
      (hradG_le i).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcon_bd : ∀ i, ‖batchAvgVec (O.gradCon i x) n ω‖ ≤ Lmax + K / 4 := fun i ↦
      calc ‖batchAvgVec (O.gradCon i x) n ω‖
          = ‖(batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x) + ∇ (P.con i) x‖ := by
              congr 1; abel
        _ ≤ (bCon i + radGrad i) + Lmax :=
            (norm_add_le _ _).trans (add_le_add (hgrad_ok i) (hgn_con i))
        _ ≤ Lmax + K / 4 := by linarith [hbC_K i, hrgC_K i]
    refine ⟨fun i ↦ ⟨by linarith [(abs_le.mp (hval_ok i)).1, hc_con i, hrv_half i, hcη],
      by linarith [(abs_le.mp (hval_ok i)).2]⟩, fun i ↦ ?_, ?_, fun i ↦ by linarith [hcon_bd i],
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · set g := oracleLBGradEst O η x n ω
      by_cases hg0 : g = 0
      · simp only [hg0, dirProj_zero_right, abs_zero]
        linarith [(norm_nonneg _).trans (hbiasCon i), Real.sqrt_nonneg (8 * ((cGrad i : ℝ) / n) *
          (d * Real.log 5 + Real.log (1 / δGrad)))]
      · have hnorm_u : ‖‖g‖⁻¹ • g‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
        have hdiff : |dirProj (∇ (P.con i) x) g| -
            |dirProj (batchAvgVec (O.gradCon i x) n ω) g| ≤
            ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ := by
          rw [dirProj_of_ne_zero hg0, dirProj_of_ne_zero hg0]
          calc |⟪∇ (P.con i) x, ‖g‖⁻¹ • g⟫_ℝ| -
                  |⟪batchAvgVec (O.gradCon i x) n ω, ‖g‖⁻¹ • g⟫_ℝ|
              ≤ |⟪∇ (P.con i) x, ‖g‖⁻¹ • g⟫_ℝ -
                  ⟪batchAvgVec (O.gradCon i x) n ω, ‖g‖⁻¹ • g⟫_ℝ| := abs_sub_abs_le_abs_sub _ _
            _ = |⟪batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x, ‖g‖⁻¹ • g⟫_ℝ| := by
                rw [← inner_sub_left, ← neg_sub (batchAvgVec _ _ _), inner_neg_left, abs_neg]
            _ ≤ ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ * ‖‖g‖⁻¹ • g‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖ := by rw [hnorm_u, mul_one]
        linarith [hgrad_ok i]
    · calc ‖batchAvgVec (O.gradObj x) n ω‖
          = ‖(batchAvgVec (O.gradObj x) n ω - ∇ P.obj x) + ∇ P.obj x‖ := by congr 1; abel
        _ ≤ (b₀ + radGrad₀) + Lmax := (norm_add_le _ _).trans (add_le_add hgrad₀_ok hgn_obj)
        _ ≤ K := by linarith
    · have hdiv_c : 2 * c ≤ (-P.con i x) / η := (le_div_iff₀ hη).mpr (by linarith [hc_con i])
      calc ‖batchAvgVec (O.gradCon i x) n ω - ∇ (P.con i) x‖
          ≤ bCon i + radGrad i := hgrad_ok i
        _ ≤ 2 * c * K := by linarith [hbC_cK i, hrgC_cK i]
        _ ≤ ((-P.con i x) / η) * K := mul_le_mul_of_nonneg_right hdiv_c hK.le
        _ = (-P.con i x) * K / η := by ring
    · refine (hval_ok i).trans (le_min (by linarith [hrv_half i, hc_con i, hcη]) ?_)
      have hsq : (2 * (c * η)) ^ 2 ≤ (-P.con i x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hc_con i) 2
      refine (hrv_quad i).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      linarith [show 2 * c ^ 2 * η * (2 * η) = (2 * (c * η)) ^ 2 by ring]
    · have hb_nn : 0 ≤ bCon i := (norm_nonneg _).trans (hbiasCon i)
      have hr_nn : 0 ≤ radGrad i := Real.sqrt_nonneg _
      rw [abs_of_nonneg (by positivity)]
      calc |dirProj (batchAvgVec (O.gradCon i x) n ω) (oracleLBGradEst O η x n ω)| +
              bCon i + radGrad i
          ≤ ‖batchAvgVec (O.gradCon i x) n ω‖ + bCon i + radGrad i := by
              gcongr; exact abs_dirProj_le_norm _ _
        _ ≤ K := by linarith [hcon_bd i, hbC_K i, hrgC_K i]
    · rw [oracleLBGradEst_apply]
      have hdecomp :=
        norm_lbGradEst_sub_logBarrierGrad_le hx hη hbar_pos hgrad₀_ok hgrad_ok hval_ok
      have hmono :
          (b₀ + radGrad₀) +
              ∑ i : Fin m, (η / (-batchAvgScalar (O.valCon i x) n ω)) * (bCon i + radGrad i) +
              ∑ i : Fin m, η * (‖∇ (P.con i) x‖ + (bCon i + radGrad i)) * radVal i /
                ((-P.con i x) * (-batchAvgScalar (O.valCon i x) n ω)) ≤
            (b₀ + radGrad₀) +
              ∑ i : Fin m, (η / (-batchAvgScalar (O.valCon i x) n ω)) * (bCon i + radGrad i) +
              ∑ i : Fin m, η * (Lmax + K / 4) * radVal i /
                ((-P.con i x) * (-batchAvgScalar (O.valCon i x) n ω)) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith [hgn_con i, hbC_K i, hrgC_K i]) hη.le) (Real.sqrt_nonneg _))
          (mul_nonneg (neg_pos.mpr (hx i)).le (hbar_pos i).le))
      exact (hdecomp.trans hmono).trans (delta_norm_le_eta_div_two_R_of_bounds (P := P) (x := x)
        (cLo := c * η) (L := fun _ ↦ Lmax + K / 4)
        (barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n ω)
        (bCon := bCon) (radGrad := radGrad) (radVal := radVal) hη hR hcη hc_con hbar_ge
        (fun _ ↦ by positivity) (hb₀.trans (min_le_left _ _)) (hradG₀_le.trans (min_le_left _ _))
        (fun i ↦ (hbCon i).trans (min_le_left _ _)) (fun i ↦ (hradG_le i).trans (min_le_left _ _))
        (fun i ↦ (hradV_le i).trans (min_le_right _ _)))
  calc 1 - ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad)
      ≤ 1 - μn.real B := by linarith
    _ = μn.real Bᶜ := (probReal_compl_eq_one_sub₀ hB_nm).symm
    _ ≤ μn.real _ := measureReal_mono hsub_good (measure_ne_top μn _)

/-- **High-probability convex convergence (`thm:convex`)**: combines `KeepingDistance`,
`adaptiveGamma_ge_gammaLowerConst_mul`, `convex_round_convergence_of_good`, and
`obj_sub_min_le_of_logBarrier_sub_le` on any probability space `(Ω, μ)`. -/
theorem probReal_convex_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : BarrierProgram d m} {R β ρ l K L₀ M₀ Lmax Mmax βHat η : ℝ} {L M : Fin m → ℝ}
    {x₀ xEta xStar : EuclideanSpace ℝ (Fin d)}
    (x g g₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (gCon : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin d))
    (barAlpha alphaLow thetaHat : ℕ → Ω → Fin m → ℝ) (T : ℕ) (δStep : ℝ)
    (hdiam : P.HasBoundedDiameter R) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart x₀ β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hLmax₀ : L₀ ≤ Lmax) (hLmax : ∀ i, L i ≤ Lmax)
    (hMmax₀ : M₀ ≤ Mmax) (hMmax : ∀ i, M i ≤ Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hK : 0 < K) (hlK : l ≤ K) (hL_K : ∀ i, L i ≤ K)
    (hη_pos : 0 < η) (hηρ : η ≤ ρ) (hη_le : η ≤ β / 2) (hT_pos : 0 < T)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet)
    (hx0 : ∀ ω i, (boundaryBarC l K m / 2) * η ≤ -P.con i (x 0 ω))
    (hT_bound : ∀ ω, ‖x 0 ω - xEta‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ^ 2) ≤ (T : ℝ))
    (hstep_eq : ∀ t < T, ∀ ω,
      x (t + 1) ω =
        x t ω - adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω) • g t ω)
    (hg_eq : ∀ t < T, ∀ ω, g t ω = lbGradEst η (g₀ t ω) (gCon t ω) (barAlpha t ω))
    (hbad : ∀ t < T, μ.real {ω | ¬ (
        (∀ i, (-P.con i (x t ω)) / 2 ≤ alphaLow t ω i ∧ alphaLow t ω i ≤ -P.con i (x t ω)) ∧
        (∀ i, |dirProj (∇ (P.con i) (x t ω)) (g t ω)| ≤ thetaHat t ω i) ∧
        ‖g₀ t ω‖ ≤ K ∧ (∀ i, ‖gCon t ω i‖ ≤ K) ∧
        (∀ i ∈ P.approxActiveSet ρ (x t ω),
          ‖gCon t ω i - ∇ (P.con i) (x t ω)‖ ≤ (-P.con i (x t ω)) * K / η) ∧
        (∀ i, |barAlpha t ω i - (-P.con i (x t ω))| ≤
          min ((-P.con i (x t ω)) / 2) ((-P.con i (x t ω)) ^ 2 / (2 * η))) ∧
        (∀ i, |thetaHat t ω i| ≤ K) ∧
        ‖g t ω - P.logBarrierGrad η (x t ω)‖ ≤ η / (2 * R))} ≤ δStep) :
    1 - (T : ℝ) * δStep ≤
      μ.real {ω |
        (∀ t ≤ T, x t ω ∈ P.strictFeasibleSet) ∧
        (∀ t ≤ T, ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x t ω)) ∧
        weightedAvgIterate
          (fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω))
          (fun t ↦ x (t + 1) ω) T ∈ P.strictFeasibleSet ∧
        P.logBarrier η
          (weightedAvgIterate
            (fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω))
            (fun t ↦ x (t + 1) ω) T) - P.logBarrier η xEta ≤ η ∧
        P.obj
          (weightedAvgIterate
            (fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω))
            (fun t ↦ x (t + 1) ω) T) - P.obj xStar ≤
          η * ((m : ℝ) + 1) +
            η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))} := by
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
      ‖g t ω - P.logBarrierGrad η (x t ω)‖ ≤ η / (2 * R) := fun t ht ↦ by
    have hn : ω ∉ _ := fun hm ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr ht) hm)
    simpa only [Set.mem_ofPred_eq, not_not] using hn
  have hkd := forall_alphaLow_ge_of_good (fun t ↦ x t ω) (fun t ↦ g t ω) (fun t ↦ g₀ t ω)
    (fun t ↦ gCon t ω) (fun t ↦ barAlpha t ω) (fun t ↦ alphaLow t ω) (fun t ↦ thetaHat t ω) T
    (hx0 ω) hcon_cont hls hmfcq hη_pos hηρ hK hlK hL_K (fun t ht ↦ hstep_eq t ht ω)
    (fun t ht ↦ hg_eq t ht ω) (fun t ht ↦ (hgood t ht).1) (fun t ht ↦ (hgood t ht).2.1)
    (fun t ht ↦ (hgood t ht).2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.1)
    (fun t ht ↦ (hgood t ht).2.2.2.2.1) (fun t ht ↦ (hgood t ht).2.2.2.2.2.1)
  set c := boundaryConstC l K m
  set C := gammaLowerConst m c K Mmax η
  have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hK m
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos hK (hls.2.1.le.trans hMmax₀) hη_pos.le
  let γ : ℕ → ℝ := fun t ↦ adaptiveGamma η M₀ M (alphaLow t ω) (thetaHat t ω) (g t ω)
  have hγ_low : ∀ t < T, C * η ≤ γ t := fun t ht ↦ by
    have hbar_ge : ∀ i, c * η ≤ barAlpha t ω i := fun i ↦ by
      linarith [hkd.2.1 t ht.le i,
        (abs_le.mp (((hgood t ht).2.2.2.2.2.1 i).trans (min_le_left _ _))).1]
    have hg_norm : ‖g t ω‖ ≤ K * (1 + (m : ℝ) / c) := by
      rw [hg_eq t ht ω]
      exact norm_lbGradEst_le hη_pos hc_pos (hgood t ht).2.2.1 (hgood t ht).2.2.2.1 hbar_ge
    exact adaptiveGamma_ge_gammaLowerConst_mul hη_pos hc_pos hK hls.2.1 hMmax₀ hls.2.2.2.1
      hMmax (hkd.2.2 t ht) (hgood t ht).2.2.2.2.2.2.1 hg_norm
  have hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t ω))
      (fun i ↦ dirProj (∇ (P.con i) (x t ω)) (g t ω)))⁻¹ := fun t ht ↦ by
    have hα_pos : ∀ i, 0 < alphaLow t ω i := fun i ↦
      lt_of_lt_of_le (mul_pos hc_pos hη_pos) (hkd.2.2 t ht i)
    have hm2_mono := localSmoothConst_le_of_le (M₀ := M₀) hη_pos.le
      (fun i ↦ (hls.2.2.2.1 i).le) hα_pos (fun i ↦ ((hgood t ht).1 i).2)
      (fun i ↦ ((hgood t ht).2.1 i).trans (le_abs_self _))
    have hm2_pos := localSmoothConst_pos
      (theta := fun i ↦ dirProj (∇ (P.con i) (x t ω)) (g t ω))
      hls.2.1 hη_pos.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hkd.1 t ht.le i))
    exact (adaptiveGamma_le_inv_localSmoothConst hα_pos (g t ω)).trans
      (inv_anti₀ hm2_pos hm2_mono)
  have hstep : ∀ t < T, ∀ i, γ t * ‖g t ω‖ ≤
      stepSafetyBound (-P.con i (x t ω)) (dirProj (∇ (P.con i) (x t ω)) (g t ω)) (M i) :=
    fun t ht i ↦ by
      have hα_pos : ∀ j, 0 < alphaLow t ω j := fun j ↦
        lt_of_lt_of_le (mul_pos hc_pos hη_pos) (hkd.2.2 t ht j)
      exact (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos (g t ω) i).trans
        (stepSafetyBound_mono (hα_pos i) ((hgood t ht).1 i).2
          (((hgood t ht).2.1 i).trans (le_abs_self _)) (hls.2.2.2.1 i))
  have hR : ∀ t < T, ‖x (t + 1) ω - xEta‖ ≤ R := fun t ht ↦
    hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet (hkd.1 (t + 1) ht)) _
      (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
  have hconv_round := convex_round_convergence_of_good hconv hη_pos hC_pos hdiam.1 hT_pos
    hcon_cont hls hkd.1 hxEta_mem (fun t ht ↦ hstep_eq t ht ω) hγ_low hγ_m2 hstep hR
    (fun t ht ↦ (hgood t ht).2.2.2.2.2.2.2) (hT_bound ω)
  have hobj_sub := P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont
    hLmax₀ hLmax hβHat_pos hβHat hη_pos hη_le hxEta_mem hxEta_min hxStar_mem
    hconv_round.1 hconv_round.2
  exact hω ⟨hkd.1, hkd.2.1, hconv_round.1, hconv_round.2, hobj_sub⟩

end ComplexityAndProb

/-! ### 5. Concrete `Fin 2` Convex Intended-Domain Witness -/

section Witness

/-- Concrete intended-domain witness on the `Fin 2` unit disk `BarrierProgram 2 1`: verifies that
every hypothesis of `convex_round_convergence_of_good` and `convex_obj_sub_min_le_of_good` is
jointly satisfiable on a genuinely moving adaptive log-barrier trajectory (`x 1 ≠ x 0`) starting
at `0`. -/
theorem exists_convex_convergence_fin2_witness :
    ∃ (P : BarrierProgram 2 1) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (γ : ℕ → ℝ)
      (xEta xStar : EuclideanSpace ℝ (Fin 2)) (T : ℕ),
      0 < T ∧ x 1 ≠ x 0 ∧
      (∀ t < T, x (t + 1) = x t - γ t • g t ∧ g t = P.logBarrierGrad (1 / 2) (x t)) ∧
      P.IsConvex ∧ P.HasBoundedDiameter 2 ∧ P.HasSafeStart 0 1 ∧
      xEta ∈ P.strictFeasibleSet ∧ IsMinOn (P.logBarrier (1 / 2)) P.strictFeasibleSet xEta ∧
      xStar ∈ P.feasibleSet ∧ IsMinOn P.obj P.feasibleSet xStar ∧
      weightedAvgIterate γ (fun t ↦ x (t + 1)) T ∈ P.strictFeasibleSet ∧
      P.logBarrier (1 / 2) (weightedAvgIterate γ (fun t ↦ x (t + 1)) T) -
        P.logBarrier (1 / 2) xEta ≤ 1 / 2 ∧
      P.obj (weightedAvgIterate γ (fun t ↦ x (t + 1)) T) - P.obj xStar ≤
        (1 / 2 : ℝ) * ((1 : ℝ) + 1) +
          (1 / 2 : ℝ) * (1 : ℝ) * Real.log (2 * (1 : ℝ) * 2 * 2 * 1 / ((1 / 2 : ℝ) * 1)) := by
  let P : BarrierProgram 2 1 := ⟨fun x ↦ x 0, fun _ x ↦ ‖x‖ ^ 2 - 1⟩
  have hfeas_norm : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ P.feasibleSet ↔ ‖x‖ ≤ 1 := fun x ↦ by
    simp only [BarrierProgram.mem_feasibleSet_iff, P]
    exact ⟨fun h ↦ by nlinarith [h 0, norm_nonneg x], fun h _ ↦ by nlinarith [norm_nonneg x]⟩
  have hdiam : P.HasBoundedDiameter 2 := ⟨by norm_num, fun x hx y hy ↦ by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add ((hfeas_norm x).mp hx) ((hfeas_norm y).mp hy)
      _ = 2 := by norm_num⟩
  have hsafe : P.HasSafeStart (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨one_pos, fun _ ↦ by simp [P]⟩
  have hconv_con : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 - 1) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by subst hb'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    have hnn : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
    change ‖a • x + b • y‖ ^ 2 - 1 ≤ a * (‖x‖ ^ 2 - 1) + b * (‖y‖ ^ 2 - 1)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  have hconv : P.IsConvex := ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).convexOn convex_univ, fun _ ↦ hconv_con⟩
  have hdiff_obj : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt P.obj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
    ext v; simp [EuclideanSpace.inner_single_left]
  have hgrad_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 - 1) ((2 : ℝ) • x) x :=
    fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasFDerivAt_id x).norm_sq.sub_const 1).congr_fderiv (by ext v; simp)
  have hls : P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) := by
    refine ⟨one_pos, one_pos, fun _ ↦ two_pos, fun _ ↦ two_pos,
      fun x _ ↦ (hdiff_obj x).differentiableAt, fun _ x _ ↦ (hgrad_sq x).differentiableAt,
      fun x _ y _ ↦ by simpa [P, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0,
      fun _ x hx y hy ↦ ?_,
      fun x _ y _ ↦ by
        rw [(hdiff_obj x).gradient, (hdiff_obj y).gradient, sub_self, norm_zero]; positivity,
      fun _ x _ y _ ↦ by
        rw [(hgrad_sq x).gradient, (hgrad_sq y).gradient, ← smul_sub, norm_smul,
          Real.norm_of_nonneg zero_le_two]⟩
    have hx1 := (hfeas_norm x).mp hx; have hy1 := (hfeas_norm y).mp hy
    calc |P.con 0 x - P.con 0 y| = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by simp [P]
      _ = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
          rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
      _ ≤ 2 * ‖x - y‖ := by
          nlinarith [mul_le_mul (add_le_add hx1 hy1) (abs_norm_sub_norm_le x y)
            (abs_nonneg _) (by positivity)]
  have hobj_cont : Continuous P.obj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcon_cont : ∀ i : Fin 1, Continuous (P.con i) := fun _ ↦
    (continuous_norm.pow 2).sub continuous_const
  have hmfcq : P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) := by
    convert P.hasExtendedMFCQ_of_convex hdiam hsafe hconv
      (fun _ x _ ↦ (hgrad_sq x).differentiableAt)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) using 1
    norm_num
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := P.exists_isMinOn_feasibleSet hdiam hsafe hobj_cont
    hcon_cont
  obtain ⟨xEta, hxEta_mem, hxEta_min⟩ := P.exists_isMinOn_logBarrier hdiam hsafe
    (by norm_num : (0 : ℝ) < 1 / 2) hobj_cont hcon_cont
  let stepFn : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦
    let gz := P.logBarrierGrad (1 / 2) z
    z - adaptiveGamma (1 / 2) 1 (fun _ ↦ 2) (fun i ↦ -P.con i z)
      (fun i ↦ |dirProj (∇ (P.con i) z) gz|) gz • gz
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Nat.rec 0 (fun _ z ↦ stepFn z) t
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ P.logBarrierGrad (1 / 2) (x t)
  let g₀ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∇ P.obj (x t)
  let gCon : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ ∇ (P.con i) (x t)
  let barAlpha : ℕ → Fin 1 → ℝ := fun t i ↦ -P.con i (x t)
  let alphaLow : ℕ → Fin 1 → ℝ := fun t i ↦ -P.con i (x t)
  let thetaHat : ℕ → Fin 1 → ℝ := fun t i ↦ |dirProj (∇ (P.con i) (x t)) (g t)|
  let γ : ℕ → ℝ := fun t ↦ adaptiveGamma (1 / 2) 1 (fun _ ↦ 2) (alphaLow t) (thetaHat t) (g t)
  let c : ℝ := boundaryConstC (1 / 8) 4 1
  let C : ℝ := gammaLowerConst 1 c 4 2 (1 / 2)
  have hc_pos : 0 < c := boundaryConstC_pos (by norm_num) (by norm_num) 1
  have hC_pos : 0 < C := gammaLowerConst_pos hc_pos (by norm_num) (by norm_num) (by norm_num)
  let T : ℕ := max 1 (Nat.ceil (4 / (C * (1 / 2 : ℝ) ^ 2)))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_strict_all : ∀ t, x t ∈ P.strictFeasibleSet := by
    intro t; induction t with
    | zero => exact hsafe.mem_strictFeasibleSet
    | succ t ih =>
      change stepFn (x t) ∈ P.strictFeasibleSet
      exact step_strictFeasible_of_conf ih hcon_cont hls (by norm_num) (fun _ ↦ le_rfl)
        (fun _ ↦ le_rfl)
  have hx_strict : ∀ t ≤ T, x t ∈ P.strictFeasibleSet := fun t _ ↦ hx_strict_all t
  have hkd := forall_alphaLow_ge_of_good (l := 1 / 8) (K := 4)
    x g g₀ gCon barAlpha alphaLow thetaHat T
    (fun i ↦ by
      have hle := boundaryBarC_le_one (l := 1 / 8) (K := 4) (by norm_num) (by norm_num) 1
      have h0 : -P.con i (x 0) = 1 := by simp [x, P]
      nlinarith)
    hcon_cont hls hmfcq (by norm_num) le_rfl (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ _ ↦ rfl)
    (fun t _ ↦ by simp [g, g₀, gCon, barAlpha, lbGradEst_apply,
      BarrierProgram.logBarrierGrad_apply])
    (fun t ht i ↦ ⟨by linarith [neg_pos.mpr (hx_strict t ht.le i)], le_rfl⟩)
    (fun _ _ _ ↦ le_rfl)
    (fun t ht ↦ (P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls
      (hx_strict t ht.le)).trans (by norm_num))
    (fun t ht i ↦ (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls
      (hx_strict t ht.le) i).trans (by norm_num))
    (fun t ht i _ ↦ by
      have hp := neg_pos.mpr (hx_strict t ht.le i)
      simp only [gCon, sub_self, norm_zero]; positivity)
    (fun t ht i ↦ by
      have hp := neg_pos.mpr (hx_strict t ht.le i)
      simp only [barAlpha, sub_self, abs_zero]
      exact le_min (by positivity) (by positivity))
  have hγ_low : ∀ t < T, C * (1 / 2) ≤ γ t := fun t ht ↦ by
    have hθ_le : ∀ i, |thetaHat t i| ≤ 4 := fun i ↦ by
      rw [abs_of_nonneg (abs_nonneg _)]
      exact (abs_dirProj_le_norm _ _).trans
        ((P.norm_gradient_con_le_of_strictFeasible hcon_cont hls (hx_strict t ht.le) i).trans
          (by norm_num))
    have hg_norm : ‖g t‖ ≤ 4 * (1 + ((1 : ℕ) : ℝ) / c) := by
      rw [show g t = lbGradEst (1 / 2) (g₀ t) (gCon t) (barAlpha t) by
        simp [g, g₀, gCon, barAlpha, lbGradEst_apply, BarrierProgram.logBarrierGrad_apply]]
      exact norm_lbGradEst_le (K := 4) (by norm_num) hc_pos
        ((P.norm_gradient_obj_le_of_strictFeasible hcon_cont hls (hx_strict t ht.le)).trans
          (by norm_num))
        (fun i ↦ (P.norm_gradient_con_le_of_strictFeasible hcon_cont hls
          (hx_strict t ht.le) i).trans (by norm_num))
        (hkd.2.2 t ht)
    exact adaptiveGamma_ge_gammaLowerConst_mul (by norm_num) hc_pos (by norm_num) one_pos
      (by norm_num) (fun _ ↦ two_pos) (fun _ ↦ le_rfl) (hkd.2.2 t ht) hθ_le hg_norm
  have hγ_m2 : ∀ t < T, γ t ≤ (localSmoothConst (1 / 2) 1 (fun _ ↦ 2)
      (fun i ↦ -P.con i (x t)) (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹ := fun t ht ↦ by
    have heq : localSmoothConst (1 / 2) 1 (fun _ ↦ 2) (alphaLow t) (thetaHat t) =
        localSmoothConst (1 / 2) 1 (fun _ ↦ 2) (fun i ↦ -P.con i (x t))
          (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)) := by
      simp [alphaLow, thetaHat, localSmoothConst_apply, sq_abs]
    rw [← heq]
    exact adaptiveGamma_le_inv_localSmoothConst (fun i ↦ neg_pos.mpr (hx_strict t ht.le i)) (g t)
  have hstep : ∀ t < T, ∀ i, γ t * ‖g t‖ ≤
      stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) 2 := fun t ht i ↦ by
    refine (adaptiveGamma_mul_norm_le_stepSafetyBound
      (fun j ↦ neg_pos.mpr (hx_strict t ht.le j)) (g t) i).trans_eq ?_
    simp only [thetaHat, stepSafetyBound_apply, abs_abs]
  have hT_bound : ‖x 0 - xEta‖ ^ 2 / (C * (1 / 2 : ℝ) ^ 2) ≤ (T : ℝ) := by
    have hnorm_le := hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet
      (hx_strict 0 (Nat.zero_le T))) _ (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
    have hsq : ‖x 0 - xEta‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x 0 - xEta)]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))
  have hR_traj : ∀ t < T, ‖x (t + 1) - xEta‖ ≤ 2 := fun t ht ↦
    hdiam.2 _ (P.strictFeasibleSet_subset_feasibleSet (hx_strict (t + 1) ht)) _
      (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
  have hδ : ∀ t < T, ‖g t - P.logBarrierGrad (1 / 2) (x t)‖ ≤ (1 / 2 : ℝ) / (2 * 2) :=
    fun t _ ↦ by dsimp only [g]; rw [sub_self, norm_zero]; norm_num
  have hround := convex_round_convergence_of_good hconv (by norm_num) hC_pos (by norm_num) hT_pos
    hcon_cont hls hx_strict hxEta_mem (fun _ _ ↦ rfl) hγ_low hγ_m2 hstep hR_traj hδ hT_bound
  have hobj := convex_obj_sub_min_le_of_good hdiam hls hsafe hconv hcon_cont (by norm_num)
    (fun _ ↦ le_rfl) one_pos (fun _ z hz ↦ by
      have hz1 := (hfeas_norm z).mp hz
      change -(‖z‖ ^ 2 - 1) ≤ 1; nlinarith [sq_nonneg ‖z‖])
    (by norm_num) (by norm_num) hC_pos hT_pos hxEta_mem hxEta_min hxStar_mem hx_strict
    (fun _ _ ↦ rfl) hγ_low hγ_m2 hstep hδ hT_bound
  have hx1_ne : x 1 ≠ x 0 := by
    have hg0 : g 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [show g 0 = P.logBarrierGrad (1 / 2) 0 from rfl, BarrierProgram.logBarrierGrad_apply]
      have hgrad0 : ∇ (P.con 0) 0 = 0 := by simpa [P] using (hgrad_sq 0).gradient
      have hsum0 : ∑ i : Fin 1, (-P.con i 0)⁻¹ • ∇ (P.con i) 0 = 0 := by
        have h : ∀ i : Fin 1, ∇ (P.con i) 0 = 0 := fun i ↦ by fin_cases i; exact hgrad0
        simp [h]
      rw [hsum0, smul_zero, add_zero, (hdiff_obj 0).gradient]
    have hγ0_pos : 0 < γ 0 := lt_of_lt_of_le (by positivity) (hγ_low 0 hT_pos)
    intro heq
    have h1 : x 0 = x 0 - γ 0 • g 0 := heq.symm
    have hsub0 : γ 0 • g 0 = 0 := sub_eq_self.mp h1.symm
    rcases smul_eq_zero.mp hsub0 with hγ0 | hg0'
    · exact hγ0_pos.ne' hγ0
    · rw [hg0] at hg0'
      have hev := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg0'
      simp at hev
  exact ⟨P, x, g, γ, xEta, xStar, T, hT_pos, hx1_ne, fun _ _ ↦ ⟨rfl, rfl⟩,
    hconv, hdiam, hsafe, hxEta_mem, hxEta_min, hxStar_mem, hxStar_min,
    hround.1, hround.2, by simpa only [Nat.cast_one] using hobj⟩

end Witness

end Papers.arxiv_2207_10415
