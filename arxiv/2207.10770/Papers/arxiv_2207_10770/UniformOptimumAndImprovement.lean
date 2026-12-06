module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10770.DistributionsAndImprovement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arbitrary-Horizon Uniform Repeated-Grover Bound and Non-Uniform Improvement

Formalizes the multi-step (`K ≥ 1`) and arbitrary-horizon uniform repeated-Grover optimum of
Ref. [11] (`E / √N ≈ 0.690`, `main.tex:100,285,304`) and proves that every non-uniform prior
distribution `p` on `N ≥ 2` elements admits a finite-step feasible generic-search configuration
strictly outperforming both every `(K + 1)`-step uniform optimum and the infinite-horizon uniform
limit (`main.tex:81,304-306,362`).

## Main results

* `Papers.arxiv_2207_10770.uniformLimitAngle` and
  `Papers.arxiv_2207_10770.uniformLimitFactor`: the exact transcendental fixed point
  `tan α* = 2 α*` (`α* ∈ (1.1655, 1.1656)`) and limiting uniform factor
  `E* = α* / (2 sin² α*) ∈ (0.690, 0.6901)` matching Table I (`0.690`, `main.tex:285`).
* `Papers.arxiv_2207_10770.uniformOptFactor`,
  `Papers.arxiv_2207_10770.uniformOptFactor_strictAnti`, and
  `Papers.arxiv_2207_10770.tendsto_uniformOptFactor`: the exact `(K + 1)`-step uniform-initial-state
  optimal factor converging monotonically downward from `π/4` (`K = 0`) and `uniformTwoStepFactor`
  (`K = 1`) to `uniformLimitFactor`.
* `Papers.arxiv_2207_10770.uniform_kStep_uniformInit_min` and
  `Papers.arxiv_2207_10770.uniform_infHorizon_uniformInit_min`: exact global lower bounds for all
  finite-horizon and terminating infinite-horizon uniform-initial-state Grover strategies.
* `Papers.arxiv_2207_10770.exists_feasible_lt_uniformOptFactor_of_nonuniform` and
  `Papers.arxiv_2207_10770.exists_feasible_lt_uniformLimit_of_nonuniform`: for every `N ≥ 2` and
  every non-uniform prior `p`, finite-step generic search strictly improves on both every
  `(K + 1)`-step uniform optimum and the infinite-horizon Ref. [11] bound `uniformLimitFactor * √N`.
-/

public section

namespace Papers.arxiv_2207_10770

open Filter Finset Real Set
open scoped Topology

noncomputable section

/-! ### Elementary Trigonometric Taylor Bounds on `[0, 2]` -/

private lemma nonneg_on_Icc_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 2, 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 2) :=
    fun x _ ↦ (hf x).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) hcont
      (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hf x).deriv]
    exact hpos x ⟨hx.1.le, hx.2.le⟩
  intro x hx
  have h := hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  rwa [h0] at h

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.sin x ≤ x := by
  have h := nonneg_on_Icc_of_deriv (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
    (by simp) (fun t ↦ (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t)) x hx
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_on_Icc_of_deriv (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t ↦ t - Real.sin t) (by simp) (fun t ↦ by
      have h1 := (Real.hasDerivAt_cos t).fun_sub
        ((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2))
      simpa using h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_self_of_nonneg ht)) x hx
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_on_Icc_of_deriv (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by simp) (fun t ↦ by
      have h1 := (Real.hasDerivAt_sin t).fun_sub
        ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6))
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (one_sub_sq_div_two_le_cos ht)) x hx
  linarith

private lemma cos_le_four {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_on_Icc_of_deriv (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by simp) (fun t ↦ by
      have h1 := (((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sub_cube_div_six_le_sin ht)) x hx
  linarith

private lemma sin_le_five {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_on_Icc_of_deriv (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (by simp) (fun t ↦ by
      have h1 := (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t)
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_four ht)) x hx
  linarith

private lemma six_le_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_on_Icc_of_deriv
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (by simp) (fun t ↦ by
      have h1 := (Real.hasDerivAt_cos t).fun_sub
        ((((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720))
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_five ht)) x hx
  linarith

private lemma seven_le_sin {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_on_Icc_of_deriv
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by simp) (fun t ↦ by
      have h1 := (Real.hasDerivAt_sin t).fun_sub
        ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
          ((hasDerivAt_pow 5 t).div_const 120)).fun_sub ((hasDerivAt_pow 7 t).div_const 5040))
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (six_le_cos ht)) x hx
  linarith

private lemma cos_le_eight {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_on_Icc_of_deriv
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by simp)
    (fun t ↦ by
      have h1 := (((((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)).fun_add
        ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub (Real.hasDerivAt_cos t)
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (seven_le_sin ht)) x hx
  linarith

private lemma sin_le_nine {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_on_Icc_of_deriv
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (by simp) (fun t ↦ by
      have h1 := (((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
        ((hasDerivAt_pow 7 t).div_const 5040)).fun_add
        ((hasDerivAt_pow 9 t).div_const 362880)).fun_sub (Real.hasDerivAt_sin t)
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_eight ht)) x hx
  linarith

private lemma ten_le_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x := by
  have h := nonneg_on_Icc_of_deriv
    (f := fun t ↦
      Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (by simp) (fun t ↦ by
      have h1 := (Real.hasDerivAt_cos t).fun_sub
        ((((((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
          ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
          ((hasDerivAt_pow 6 t).div_const 720)).fun_add
          ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub
          ((hasDerivAt_pow 10 t).div_const 3628800))
      exact h1.congr_deriv (by ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_nine ht)) x hx
  linarith

/-! ### Transcendental Fixed Point of Uniform Repeated Grover (Ref. [11]) -/

private def limitEqFn (α : ℝ) : ℝ :=
  Real.sin α - 2 * α * Real.cos α

private lemma hasDerivAt_limitEqFn (α : ℝ) :
    HasDerivAt limitEqFn (2 * α * Real.sin α - Real.cos α) α := by
  have h := (Real.hasDerivAt_sin α).fun_sub
    (((hasDerivAt_id' α).const_mul 2).fun_mul (Real.hasDerivAt_cos α))
  exact h.congr_deriv (by ring)

private lemma strictMonoOn_limitEqFn :
    StrictMonoOn limitEqFn (Set.Icc 1 (Real.pi / 2)) := by
  have hcont : ContinuousOn limitEqFn (Set.Icc 1 (Real.pi / 2)) := by
    unfold limitEqFn
    fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.pi / 2)) hcont ?_
  rw [interior_Icc]
  intro α hα
  rw [(hasDerivAt_limitEqFn α).deriv]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsin1 : (5 / 6 : ℝ) ≤ Real.sin 1 := by
    have h := sub_cube_div_six_le_sin (x := 1) ⟨by norm_num, by norm_num⟩
    linarith
  have hcos1 : Real.cos 1 ≤ 13 / 24 := by
    have h := cos_le_four (x := 1) ⟨by norm_num, by norm_num⟩
    linarith
  have hsin_α : (5 / 6 : ℝ) ≤ Real.sin α := le_trans hsin1
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hα.2.le hα.1.le)
  have hcos_α : Real.cos α ≤ 13 / 24 := le_trans
    (Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith⟩
      ⟨by linarith [hα.1], by linarith [hα.2]⟩ hα.1.le) hcos1
  nlinarith [hα.1]

private lemma limitEqFn_a_neg : limitEqFn (11655 / 10000) < 0 := by
  let a : ℝ := 11655 / 10000
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num [a], by norm_num [a]⟩
  have hsin := sin_le_nine ha_mem
  have hcos := ten_le_cos ha_mem
  have h1 : 2 * a * (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320 -
      a ^ 10 / 3628800) ≤ 2 * a * Real.cos a := by nlinarith
  have h2 : (a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 + a ^ 9 / 362880) -
      2 * a * (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320 -
        a ^ 10 / 3628800) < 0 := by norm_num [a]
  calc
    limitEqFn a = Real.sin a - 2 * a * Real.cos a := rfl
    _ ≤ (a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 + a ^ 9 / 362880) -
        2 * a * (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320 -
          a ^ 10 / 3628800) := sub_le_sub hsin h1
    _ < 0 := h2

private lemma limitEqFn_b_pos : 0 < limitEqFn (11656 / 10000) := by
  let b : ℝ := 11656 / 10000
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num [b], by norm_num [b]⟩
  have hsin := seven_le_sin hb_mem
  have hcos := cos_le_eight hb_mem
  have h1 : 2 * b * Real.cos b ≤ 2 * b * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 +
      b ^ 8 / 40320) := by nlinarith
  have h2 : 0 < (b - b ^ 3 / 6 + b ^ 5 / 120 - b ^ 7 / 5040) -
      2 * b * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 + b ^ 8 / 40320) := by norm_num [b]
  calc
    0 < (b - b ^ 3 / 6 + b ^ 5 / 120 - b ^ 7 / 5040) -
        2 * b * (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 + b ^ 8 / 40320) := h2
    _ ≤ Real.sin b - 2 * b * Real.cos b := sub_le_sub hsin h1
    _ = limitEqFn b := rfl

private lemma existsUnique_uniformLimitAngle :
    ∃! α : ℝ, α ∈ Set.Ioo (1 : ℝ) (Real.pi / 2) ∧ limitEqFn α = 0 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  let a : ℝ := 11655 / 10000
  let b : ℝ := 11656 / 10000
  have hcont : ContinuousOn limitEqFn (Set.Icc a b) := by
    unfold limitEqFn
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (limitEqFn a) (limitEqFn b) := ⟨limitEqFn_a_neg, limitEqFn_b_pos⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Ioo (by norm_num [a, b] : a ≤ b) hcont hmem
  have ha1 : (1 : ℝ) < a := by norm_num [a]
  have hbpi2 : b < Real.pi / 2 := by dsimp [b]; linarith
  have hα_ioo : α ∈ Set.Ioo (1 : ℝ) (Real.pi / 2) :=
    ⟨lt_trans ha1 hα_mem.1, lt_trans hα_mem.2 hbpi2⟩
  refine ⟨α, ⟨hα_ioo, hα_eq⟩, ?_⟩
  rintro α' ⟨hα'_mem, hα'_eq⟩
  exact strictMonoOn_limitEqFn.injOn ⟨hα'_mem.1.le, hα'_mem.2.le⟩
    ⟨hα_ioo.1.le, hα_ioo.2.le⟩ (hα'_eq.trans hα_eq.symm)

/-- Optimal per-step angle `α* ∈ (1.1655, 1.1656)` of Boyer–Brassard–Høyer–Tapp uniform repeated
Grover search (Ref. [11], `main.tex:100,285`), satisfying `tan α* = 2 α*`. -/
def uniformLimitAngle : ℝ :=
  Classical.choose existsUnique_uniformLimitAngle.exists

/-- Defining equation `sin α* = 2 α* cos α*` of `uniformLimitAngle`. -/
theorem sin_uniformLimitAngle_eq :
    Real.sin uniformLimitAngle = 2 * uniformLimitAngle * Real.cos uniformLimitAngle := by
  have h := (Classical.choose_spec existsUnique_uniformLimitAngle.exists).2
  change limitEqFn uniformLimitAngle = 0 at h
  dsimp [limitEqFn] at h
  linarith

/-- Strict bounds `1.1655 < uniformLimitAngle < 1.1656`, `1 < uniformLimitAngle`, and
`uniformLimitAngle < π / 2`. -/
theorem uniformLimitAngle_bounds :
    (11655 / 10000 : ℝ) < uniformLimitAngle ∧ uniformLimitAngle < 11656 / 10000 ∧
      1 < uniformLimitAngle ∧ uniformLimitAngle < Real.pi / 2 := by
  have hmem : uniformLimitAngle ∈ Set.Ioo (1 : ℝ) (Real.pi / 2) :=
    (Classical.choose_spec existsUnique_uniformLimitAngle.exists).1
  have heq : limitEqFn uniformLimitAngle = 0 :=
    (Classical.choose_spec existsUnique_uniformLimitAngle.exists).2
  have hpi : 3 < Real.pi := Real.pi_gt_three
  let a : ℝ := 11655 / 10000
  let b : ℝ := 11656 / 10000
  have ha_icc : a ∈ Set.Icc (1 : ℝ) (Real.pi / 2) :=
    ⟨by norm_num [a], by dsimp [a]; linarith⟩
  have hb_icc : b ∈ Set.Icc (1 : ℝ) (Real.pi / 2) :=
    ⟨by norm_num [b], by dsimp [b]; linarith⟩
  have hα_icc : uniformLimitAngle ∈ Set.Icc (1 : ℝ) (Real.pi / 2) := ⟨hmem.1.le, hmem.2.le⟩
  have hlt_a : a < uniformLimitAngle := by
    by_contra hle
    have hle' := strictMonoOn_limitEqFn.monotoneOn hα_icc ha_icc (not_lt.mp hle)
    dsimp [a] at hle'
    linarith [limitEqFn_a_neg, heq]
  have hlt_b : uniformLimitAngle < b := by
    by_contra hle
    have hle' := strictMonoOn_limitEqFn.monotoneOn hb_icc hα_icc (not_lt.mp hle)
    dsimp [b] at hle'
    linarith [limitEqFn_b_pos, heq]
  exact ⟨hlt_a, hlt_b, hmem.1, hmem.2⟩

/-- Limiting normalized expected-iteration constant `E* = α* / (2 sin² α*) ≈ 0.690025` of
infinite-horizon uniform repeated Grover search (Ref. [11], Table I `0.690`, `main.tex:100,285`).
-/
def uniformLimitFactor : ℝ :=
  uniformLimitAngle / (2 * Real.sin uniformLimitAngle ^ 2)

/-- Defining formula `E* = α* / (2 sin² α*)` of `uniformLimitFactor`. -/
theorem uniformLimitFactor_eq :
    uniformLimitFactor = uniformLimitAngle / (2 * Real.sin uniformLimitAngle ^ 2) := by
  rfl

/-- Algebraic identity `E* = 1 / (8 α*) + α* / 2`. -/
theorem uniformLimitFactor_eq_alg :
    uniformLimitFactor = 1 / (8 * uniformLimitAngle) + uniformLimitAngle / 2 := by
  have ⟨_, _, h1, _⟩ := uniformLimitAngle_bounds
  have hα0 : 0 < uniformLimitAngle := by linarith
  have hsin_eq := sin_uniformLimitAngle_eq
  have htrig : Real.sin uniformLimitAngle ^ 2 + Real.cos uniformLimitAngle ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq uniformLimitAngle
  have h14 : 1 + 4 * uniformLimitAngle ^ 2 ≠ 0 := by positivity
  have hcos_sq : Real.cos uniformLimitAngle ^ 2 = 1 / (1 + 4 * uniformLimitAngle ^ 2) := by
    rw [hsin_eq] at htrig
    field_simp [h14]
    linarith
  have hsin_sq : Real.sin uniformLimitAngle ^ 2 =
      4 * uniformLimitAngle ^ 2 / (1 + 4 * uniformLimitAngle ^ 2) := by
    have h1mc : Real.sin uniformLimitAngle ^ 2 = 1 - Real.cos uniformLimitAngle ^ 2 := by linarith
    rw [h1mc, hcos_sq]
    field_simp [h14]
    ring
  rw [uniformLimitFactor, hsin_sq]
  field_simp [hα0.ne', h14]
  ring

/-- Tight rational bounds `0.690 < uniformLimitFactor < 0.6901` matching `0.690` in Table I
(`main.tex:285`). -/
theorem uniformLimitFactor_bounds :
    (690 / 1000 : ℝ) < uniformLimitFactor ∧ uniformLimitFactor < 6901 / 10000 := by
  have ⟨ha, hb, _, _⟩ := uniformLimitAngle_bounds
  rw [uniformLimitFactor_eq_alg]
  let a : ℝ := 11655 / 10000
  let b : ℝ := 11656 / 10000
  have ha0 : 0 < a := by norm_num [a]
  have hb0 : 0 < b := by norm_num [b]
  have hα0 : 0 < uniformLimitAngle := by linarith
  have hlo_diff :
      (1 / (8 * uniformLimitAngle) + uniformLimitAngle / 2) - (1 / (8 * a) + a / 2) =
        (uniformLimitAngle - a) * (4 * a * uniformLimitAngle - 1) /
          (8 * a * uniformLimitAngle) := by
    field_simp [ha0.ne', hα0.ne']
    ring
  have hhi_diff :
      (1 / (8 * b) + b / 2) - (1 / (8 * uniformLimitAngle) + uniformLimitAngle / 2) =
        (b - uniformLimitAngle) * (4 * b * uniformLimitAngle - 1) /
          (8 * b * uniformLimitAngle) := by
    field_simp [hb0.ne', hα0.ne']
    ring
  have hlo_pos : 0 < (uniformLimitAngle - a) * (4 * a * uniformLimitAngle - 1) /
      (8 * a * uniformLimitAngle) := by
    have h1 : 0 < uniformLimitAngle - a := sub_pos.mpr ha
    have h2 : 0 < 4 * a * uniformLimitAngle - 1 := by
      have : 4 * a * a > 1 := by norm_num [a]
      nlinarith
    positivity
  have hhi_pos : 0 < (b - uniformLimitAngle) * (4 * b * uniformLimitAngle - 1) /
      (8 * b * uniformLimitAngle) := by
    have h1 : 0 < b - uniformLimitAngle := sub_pos.mpr hb
    have h2 : 0 < 4 * b * uniformLimitAngle - 1 := by
      have : 4 * b * a > 1 := by norm_num [a, b]
      nlinarith
    positivity
  have ha_num : (690 / 1000 : ℝ) < 1 / (8 * a) + a / 2 := by norm_num [a]
  have hb_num : 1 / (8 * b) + b / 2 < (6901 / 10000 : ℝ) := by norm_num [b]
  exact ⟨by linarith, by linarith⟩

/-- `sin(2 α*) = 1 / (2 E*)`. -/
theorem sin_two_mul_uniformLimitAngle :
    Real.sin (2 * uniformLimitAngle) = 1 / (2 * uniformLimitFactor) := by
  have ⟨_, _, h1, _⟩ := uniformLimitAngle_bounds
  have hα0 : 0 < uniformLimitAngle := by linarith
  have hsin_eq := sin_uniformLimitAngle_eq
  have htrig : Real.sin uniformLimitAngle ^ 2 + Real.cos uniformLimitAngle ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq uniformLimitAngle
  have h14 : 1 + 4 * uniformLimitAngle ^ 2 ≠ 0 := by positivity
  have hcos_sq : Real.cos uniformLimitAngle ^ 2 = 1 / (1 + 4 * uniformLimitAngle ^ 2) := by
    rw [hsin_eq] at htrig
    field_simp [h14]
    linarith
  rw [Real.sin_two_mul, hsin_eq, uniformLimitFactor_eq_alg]
  calc
    2 * (2 * uniformLimitAngle * Real.cos uniformLimitAngle) * Real.cos uniformLimitAngle =
        4 * uniformLimitAngle * Real.cos uniformLimitAngle ^ 2 := by ring
    _ = 4 * uniformLimitAngle * (1 / (1 + 4 * uniformLimitAngle ^ 2)) := by rw [hcos_sq]
    _ = 1 / (2 * (1 / (8 * uniformLimitAngle) + uniformLimitAngle / 2)) := by
        field_simp [hα0.ne', h14]
        ring

/-- `cos α* * sin α* = 1 / (4 E*)`. -/
theorem cos_mul_sin_uniformLimitAngle :
    Real.cos uniformLimitAngle * Real.sin uniformLimitAngle = 1 / (4 * uniformLimitFactor) := by
  have h := sin_two_mul_uniformLimitAngle
  rw [Real.sin_two_mul] at h
  calc
    Real.cos uniformLimitAngle * Real.sin uniformLimitAngle =
        (2 * Real.sin uniformLimitAngle * Real.cos uniformLimitAngle) / 2 := by ring
    _ = (1 / (2 * uniformLimitFactor)) / 2 := by rw [h]
    _ = 1 / (4 * uniformLimitFactor) := by ring

/-- Fixed-point equation `E* = α* / 2 + E* cos² α*`. -/
theorem uniformLimitFactor_fixedPoint :
    uniformLimitFactor =
      uniformLimitAngle / 2 + uniformLimitFactor * Real.cos uniformLimitAngle ^ 2 := by
  have hsin_sq : 1 - Real.cos uniformLimitAngle ^ 2 = Real.sin uniformLimitAngle ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq uniformLimitAngle]
  have hsin_pos : 0 < Real.sin uniformLimitAngle := by
    have ⟨_, _, h1, _⟩ := uniformLimitAngle_bounds
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hdef : uniformLimitFactor * (2 * Real.sin uniformLimitAngle ^ 2) = uniformLimitAngle := by
    rw [uniformLimitFactor]
    field_simp [hsin_pos.ne']
  have h2 : uniformLimitFactor * (2 * (1 - Real.cos uniformLimitAngle ^ 2)) =
      uniformLimitAngle := by
    rwa [hsin_sq]
  linarith

/-! ### Recursive `(K + 1)`-Step Uniform Optimum and Infinite-Horizon Limit -/

/-- Optimal step angle `α(E) = π / 2 - (1 / 2) arcsin(1 / (2 E))` given remaining normalized
cost `E > 1 / 2`. -/
def uniformOptAngleOf (E : ℝ) : ℝ :=
  Real.pi / 2 - Real.arcsin (1 / (2 * E)) / 2

/-- Unfolding formula for `uniformOptAngleOf`. -/
theorem uniformOptAngleOf_eq (E : ℝ) :
    uniformOptAngleOf E = Real.pi / 2 - Real.arcsin (1 / (2 * E)) / 2 := by
  rfl

/-- Optimal single-step Bellman update `F(E) = α(E) / 2 + E cos²(α(E))`. -/
def uniformOptStep (E : ℝ) : ℝ :=
  uniformOptAngleOf E / 2 + E * Real.cos (uniformOptAngleOf E) ^ 2

/-- Unfolding formula for `uniformOptStep`. -/
theorem uniformOptStep_eq (E : ℝ) :
    uniformOptStep E = uniformOptAngleOf E / 2 + E * Real.cos (uniformOptAngleOf E) ^ 2 := by
  rfl

/-- Recursive `(K + 1)`-step uniform-initial-state optimal factor:
`uniformOptFactor 0 = π / 4`, `uniformOptFactor 1 = uniformTwoStepFactor`, and
`uniformOptFactor (k + 1) = uniformOptStep (uniformOptFactor k)`. -/
def uniformOptFactor : ℕ → ℝ
  | 0 => Real.pi / 4
  | k + 1 => uniformOptStep (uniformOptFactor k)

@[simp]
theorem uniformOptFactor_zero : uniformOptFactor 0 = Real.pi / 4 := by
  rfl

/-- Recursive step equation `uniformOptFactor (k + 1) = uniformOptStep (uniformOptFactor k)`. -/
theorem uniformOptFactor_succ (k : ℕ) :
    uniformOptFactor (k + 1) = uniformOptStep (uniformOptFactor k) := by
  rfl

@[simp]
theorem uniformOptFactor_one : uniformOptFactor 1 = uniformTwoStepFactor := by
  rw [uniformOptFactor, uniformOptFactor_zero, uniformOptStep, uniformOptAngleOf,
    uniformTwoStepFactor_eq, uniformOptAngle_eq]
  have h2pi : 1 / (2 * (Real.pi / 4)) = 2 / Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [h2pi]

/-- Bounds and trigonometric identity for `uniformOptAngleOf E` when `uniformLimitFactor ≤ E`. -/
theorem uniformOptAngleOf_spec {E : ℝ} (hE : uniformLimitFactor ≤ E) :
    uniformLimitAngle ≤ uniformOptAngleOf E ∧
      uniformOptAngleOf E < Real.pi / 2 ∧
      Real.pi / 4 < uniformOptAngleOf E ∧
      Real.sin (2 * uniformOptAngleOf E) = 1 / (2 * E) ∧
      Real.cos (uniformOptAngleOf E) * Real.sin (uniformOptAngleOf E) = 1 / (4 * E) := by
  have hE_lo : (1 / 2 : ℝ) < E := by linarith [uniformLimitFactor_bounds.1]
  have h2E_pos : 0 < 1 / (2 * E) := by positivity
  have h2E_lt1 : 1 / (2 * E) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hβ₀_pos : 0 < Real.arcsin (1 / (2 * E)) / 2 := by
    have := Real.arcsin_pos.mpr h2E_pos
    linarith
  have hβ₀_lt : Real.arcsin (1 / (2 * E)) / 2 < Real.pi / 4 := by
    have hlt := Real.arcsin_lt_arcsin (x := 1 / (2 * E)) (y := 1) (by linarith) h2E_lt1 le_rfl
    rw [Real.arcsin_one] at hlt
    linarith
  have hsin2 : Real.sin (2 * uniformOptAngleOf E) = 1 / (2 * E) := by
    have h2 : 2 * uniformOptAngleOf E = Real.pi - Real.arcsin (1 / (2 * E)) := by
      dsimp [uniformOptAngleOf]
      ring
    rw [h2, Real.sin_pi_sub, Real.sin_arcsin (by linarith) h2E_lt1.le]
  have hcs : Real.cos (uniformOptAngleOf E) * Real.sin (uniformOptAngleOf E) = 1 / (4 * E) := by
    have h := hsin2
    rw [Real.sin_two_mul] at h
    calc
      Real.cos (uniformOptAngleOf E) * Real.sin (uniformOptAngleOf E) =
          (2 * Real.sin (uniformOptAngleOf E) * Real.cos (uniformOptAngleOf E)) / 2 := by ring
      _ = (1 / (2 * E)) / 2 := by rw [h]
      _ = 1 / (4 * E) := by ring
  have ⟨ha, _, _, hlim_lt_pi2⟩ := uniformLimitAngle_bounds
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hlim_arcsin : Real.arcsin (1 / (2 * uniformLimitFactor)) =
      Real.pi - 2 * uniformLimitAngle := by
    rw [← sin_two_mul_uniformLimitAngle, ← Real.sin_pi_sub (2 * uniformLimitAngle)]
    apply Real.arcsin_sin
    · linarith
    · linarith
  have hfrac_le : 1 / (2 * E) ≤ 1 / (2 * uniformLimitFactor) :=
    one_div_le_one_div_of_le (by linarith [uniformLimitFactor_bounds.1]) (by linarith)
  have harcsin_le := Real.arcsin_le_arcsin hfrac_le
  rw [hlim_arcsin] at harcsin_le
  have hlim_le : uniformLimitAngle ≤ uniformOptAngleOf E := by
    dsimp [uniformOptAngleOf]
    linarith
  refine ⟨hlim_le, ?_, ?_, hsin2, hcs⟩
  · dsimp [uniformOptAngleOf]; linarith
  · dsimp [uniformOptAngleOf]; linarith

/-- Key Bellman lower bound: for every `E ∈ [uniformLimitFactor, π / 4]` and every `t ≥ 0`,
`uniformOptStep E ≤ t / 2 + E * cos² t`. -/
theorem uniformOptStep_le_eval {E : ℝ} (hE_lo : uniformLimitFactor ≤ E)
    (hE_hi : E ≤ Real.pi / 4) {t : ℝ} (ht0 : 0 ≤ t) :
    uniformOptStep E ≤ t / 2 + E * Real.cos t ^ 2 := by
  have ⟨hlim_le, hα_pi2, hα_pi4, hsin2, _⟩ := uniformOptAngleOf_spec hE_lo
  set α : ℝ := uniformOptAngleOf E
  set β₀ : ℝ := Real.arcsin (1 / (2 * E)) / 2
  have hE_pos : 0 < E := by linarith [uniformLimitFactor_bounds.1]
  have h2E_pos : 0 < 1 / (2 * E) := by positivity
  have h2E_lt1 : 1 / (2 * E) < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [uniformLimitFactor_bounds.1])
  have hβ₀_pos : 0 < β₀ := by
    have := Real.arcsin_pos.mpr h2E_pos
    dsimp [β₀]
    linarith
  have hβ₀_lt_pi4 : β₀ < Real.pi / 4 := by
    have hlt := Real.arcsin_lt_arcsin (x := 1 / (2 * E)) (y := 1) (by linarith) h2E_lt1 le_rfl
    rw [Real.arcsin_one] at hlt
    dsimp [β₀]
    linarith
  have hα_eq : α = Real.pi / 2 - β₀ := rfl
  have hsin_val : Real.sin (2 * β₀) = 1 / (2 * E) := by
    have h2 : 2 * β₀ = Real.arcsin (1 / (2 * E)) := by dsimp [β₀]; ring
    rw [h2, Real.sin_arcsin (by linarith) h2E_lt1.le]
  have hstep_le_E : uniformOptStep E ≤ E := by
    have hα_ge1 : 1 ≤ α := by linarith [uniformLimitAngle_bounds.2.2.1]
    have hlim_eq0 : limitEqFn uniformLimitAngle = 0 := by
      dsimp [limitEqFn]
      linarith [sin_uniformLimitAngle_eq]
    have hmono := strictMonoOn_limitEqFn.monotoneOn
      ⟨uniformLimitAngle_bounds.2.2.1.le, uniformLimitAngle_bounds.2.2.2.le⟩
      ⟨hα_ge1, hα_pi2.le⟩ hlim_le
    have hlim_nonneg : 0 ≤ limitEqFn α := by linarith
    dsimp [limitEqFn] at hlim_nonneg
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_pi2⟩
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hE_eq : E = 1 / (4 * Real.cos α * Real.sin α) := by
      have h := hsin2
      rw [Real.sin_two_mul] at h
      field_simp [hE_pos.ne', hcos_pos.ne', hsin_pos.ne'] at h ⊢
      linarith
    have hsin_sq : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    have hdiff : E - uniformOptStep E = E * Real.sin α ^ 2 - α / 2 := by
      rw [uniformOptStep]
      change E - (α / 2 + E * Real.cos α ^ 2) = E * Real.sin α ^ 2 - α / 2
      rw [← hsin_sq]
      ring
    rw [← sub_nonneg, hdiff, hE_eq]
    have h1 : 1 / (4 * Real.cos α * Real.sin α) * Real.sin α ^ 2 - α / 2 =
        (Real.sin α - 2 * α * Real.cos α) / (4 * Real.cos α) := by
      field_simp [hcos_pos.ne', hsin_pos.ne']
      ring
    rw [h1]
    exact div_nonneg hlim_nonneg (by linarith)
  by_cases ht_pi2 : Real.pi / 2 < t
  · have hcos_sq_nonneg : 0 ≤ E * Real.cos t ^ 2 := mul_nonneg hE_pos.le (sq_nonneg _)
    linarith
  · have ht1 : t ≤ Real.pi / 2 := not_lt.mp ht_pi2
    let φ : ℝ → ℝ := fun s ↦ s / 2 + E * Real.cos s ^ 2
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (1 / 2 - E * Real.sin (2 * s)) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const 2
      have h2 : HasDerivAt (fun r : ℝ ↦ E * Real.cos r ^ 2)
          (-(E * (2 * Real.cos s * Real.sin s))) s := by
        have hc := ((Real.hasDerivAt_cos s).fun_pow 2).const_mul E
        exact hc.congr_deriv (by ring)
      convert h1.fun_add h2 using 1
      rw [Real.sin_two_mul]
      ring
    have hcont : Continuous φ := by fun_prop
    by_cases ht_lo : t ≤ β₀
    · have hmono : MonotoneOn φ (Set.Icc 0 β₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
          (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro s hs
        rw [(hφ_deriv s).deriv]
        have hsin_le : Real.sin (2 * s) ≤ 1 / (2 * E) := by
          rw [← hsin_val]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1])
            (by linarith [hβ₀_lt_pi4]) (by linarith [hs.2])
        have hmul : E * Real.sin (2 * s) ≤ E * (1 / (2 * E)) :=
          mul_le_mul_of_nonneg_left hsin_le hE_pos.le
        have hsimp : E * (1 / (2 * E)) = 1 / 2 := by field_simp [hE_pos.ne']
        linarith
      have h0le := hmono ⟨le_rfl, hβ₀_pos.le⟩ ⟨ht0, ht_lo⟩ ht0
      simp only [φ, Real.cos_zero, one_pow, mul_one, zero_div, zero_add] at h0le
      exact le_trans hstep_le_E h0le
    · push Not at ht_lo
      by_cases ht_mid : t ≤ α
      · have hanti : AntitoneOn φ (Set.Icc β₀ α) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
            (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
          rw [interior_Icc]
          intro s hs
          rw [(hφ_deriv s).deriv]
          have hsin_ge : 1 / (2 * E) ≤ Real.sin (2 * s) := by
            by_cases hs_half : 2 * s ≤ Real.pi / 2
            · rw [← hsin_val]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ₀_pos]) hs_half
                (by linarith [hs.1])
            · push Not at hs_half
              rw [← Real.sin_pi_sub (2 * s), ← hsin_val]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hβ₀_pos])
                (by linarith [hs_half]) (by linarith [hs.2, hα_eq])
          have hmul : E * (1 / (2 * E)) ≤ E * Real.sin (2 * s) :=
            mul_le_mul_of_nonneg_left hsin_ge hE_pos.le
          have hsimp : E * (1 / (2 * E)) = 1 / 2 := by field_simp [hE_pos.ne']
          linarith
        exact hanti ⟨ht_lo.le, ht_mid⟩ ⟨by linarith, le_rfl⟩ ht_mid
      · push Not at ht_mid
        have hmono : MonotoneOn φ (Set.Icc α (Real.pi / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
            (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt) ?_
          rw [interior_Icc]
          intro s hs
          rw [(hφ_deriv s).deriv]
          have hsin_le : Real.sin (2 * s) ≤ 1 / (2 * E) := by
            rw [← hsin2, ← Real.sin_pi_sub (2 * s), ← Real.sin_pi_sub (2 * α)]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) (by linarith)
              (by linarith [hs.1])
          have hmul : E * Real.sin (2 * s) ≤ E * (1 / (2 * E)) :=
            mul_le_mul_of_nonneg_left hsin_le hE_pos.le
          have hsimp : E * (1 / (2 * E)) = 1 / 2 := by field_simp [hE_pos.ne']
          linarith
        exact hmono ⟨le_rfl, hα_pi2.le⟩ ⟨ht_mid.le, ht1⟩ ht_mid.le

/-- Specializing `uniformOptStep_le_eval` to the fixed point `uniformLimitFactor`:
for every `t ≥ 0`, `E* ≤ t / 2 + E* cos² t`. -/
theorem uniformLimitFactor_le_eval {t : ℝ} (ht0 : 0 ≤ t) :
    uniformLimitFactor ≤ t / 2 + uniformLimitFactor * Real.cos t ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hhi : uniformLimitFactor ≤ Real.pi / 4 := by linarith [uniformLimitFactor_bounds.2]
  have h := uniformOptStep_le_eval (E := uniformLimitFactor) le_rfl hhi ht0
  have hlim_arcsin : Real.arcsin (1 / (2 * uniformLimitFactor)) =
      Real.pi - 2 * uniformLimitAngle := by
    rw [← sin_two_mul_uniformLimitAngle, ← Real.sin_pi_sub (2 * uniformLimitAngle)]
    apply Real.arcsin_sin
    · linarith [uniformLimitAngle_bounds.2.2.1, uniformLimitAngle_bounds.2.2.2]
    · linarith [uniformLimitAngle_bounds.1, Real.pi_lt_four]
  have hα_eq : uniformOptAngleOf uniformLimitFactor = uniformLimitAngle := by
    dsimp [uniformOptAngleOf]
    rw [hlim_arcsin]
    ring
  have hopt_eq : uniformOptStep uniformLimitFactor = uniformLimitFactor := by
    rw [uniformOptStep, hα_eq, ← uniformLimitFactor_fixedPoint]
  linarith

/-- For every `k : ℕ`, `uniformLimitFactor < uniformOptFactor k ≤ π / 4`. -/
theorem uniformOptFactor_gt_limit (k : ℕ) :
    uniformLimitFactor < uniformOptFactor k ∧ uniformOptFactor k ≤ Real.pi / 4 := by
  induction k with
  | zero =>
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [uniformOptFactor_zero]
    exact ⟨by linarith [uniformLimitFactor_bounds.2], le_rfl⟩
  | succ k ih =>
    have ⟨hlo, hhi⟩ := ih
    set E := uniformOptFactor k
    have ⟨_, hα_pi2, hα_pi4, _, _⟩ := uniformOptAngleOf_spec hlo.le
    set α := uniformOptAngleOf E
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_pi2⟩
    have hlim_le : uniformLimitFactor ≤ α / 2 + uniformLimitFactor * Real.cos α ^ 2 :=
      uniformLimitFactor_le_eval (by linarith)
    have hlt : uniformLimitFactor < uniformOptStep E := by
      have hsq_pos : 0 < Real.cos α ^ 2 := sq_pos_of_pos hcos_pos
      have := mul_lt_mul_of_pos_right hlo hsq_pos
      rw [uniformOptStep]
      linarith
    have hstep_le : uniformOptStep E ≤ E := by
      have h := uniformOptStep_le_eval hlo.le hhi (by linarith : (0 : ℝ) ≤ 0)
      simpa using h
    rw [uniformOptFactor]
    exact ⟨hlt, le_trans hstep_le hhi⟩

/-- Strict monotone decrease `uniformOptFactor (k + 1) < uniformOptFactor k`. -/
theorem uniformOptFactor_strictAnti : StrictAnti uniformOptFactor := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have ⟨hlo, hhi⟩ := uniformOptFactor_gt_limit k
  set E := uniformOptFactor k
  have ⟨_, hα_pi2, _, hsin2, _⟩ := uniformOptAngleOf_spec hlo.le
  set α := uniformOptAngleOf E
  have h1 : uniformOptAngleOf E ≠ uniformLimitAngle := by
    intro heq
    have hsin1 : Real.sin (2 * uniformOptAngleOf E) = 1 / (2 * E) := hsin2
    rw [heq, sin_two_mul_uniformLimitAngle] at hsin1
    have hE_pos : 0 < E := by linarith [uniformLimitFactor_bounds.1]
    have hlim_pos : 0 < uniformLimitFactor := by linarith [uniformLimitFactor_bounds.1]
    have hE_eq : E = uniformLimitFactor := by
      have h2 : 2 * E = 2 * uniformLimitFactor := by
        field_simp [hE_pos.ne', hlim_pos.ne'] at hsin1
        linarith
      linarith
    linarith
  have hlim_lt_α : uniformLimitAngle < α :=
    lt_of_le_of_ne (uniformOptAngleOf_spec hlo.le).1 h1.symm
  have hmono := strictMonoOn_limitEqFn
    ⟨uniformLimitAngle_bounds.2.2.1.le, uniformLimitAngle_bounds.2.2.2.le⟩
    ⟨by linarith [uniformLimitAngle_bounds.2.2.1], hα_pi2.le⟩ hlim_lt_α
  have hlim_eq0 : limitEqFn uniformLimitAngle = 0 := by
    dsimp [limitEqFn]
    linarith [sin_uniformLimitAngle_eq]
  have hlim_pos : 0 < limitEqFn α := by linarith
  dsimp [limitEqFn] at hlim_pos
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_pi2⟩
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hE_pos : 0 < E := by linarith [uniformLimitFactor_bounds.1]
  have hE_eq : E = 1 / (4 * Real.cos α * Real.sin α) := by
    rw [Real.sin_two_mul] at hsin2
    field_simp [hE_pos.ne', hcos_pos.ne', hsin_pos.ne'] at hsin2 ⊢
    linarith
  have hsin_sq : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hdiff : E - uniformOptStep E = E * Real.sin α ^ 2 - α / 2 := by
    rw [uniformOptStep]
    change E - (α / 2 + E * Real.cos α ^ 2) = E * Real.sin α ^ 2 - α / 2
    rw [← hsin_sq]
    ring
  have hpos : 0 < E - uniformOptStep E := by
    rw [hdiff, hE_eq]
    have h2 : 1 / (4 * Real.cos α * Real.sin α) * Real.sin α ^ 2 - α / 2 =
        (Real.sin α - 2 * α * Real.cos α) / (4 * Real.cos α) := by
      field_simp [hcos_pos.ne', hsin_pos.ne']
      ring
    rw [h2]
    exact div_pos hlim_pos (by linarith)
  rw [uniformOptFactor]
  linarith

/-- Geometric convergence `uniformOptFactor k → uniformLimitFactor` as `k → ∞`. -/
theorem tendsto_uniformOptFactor :
    Tendsto uniformOptFactor atTop (𝓝 uniformLimitFactor) := by
  set r : ℝ := Real.cos uniformLimitAngle ^ 2
  have ⟨_, _, h1, hpi2⟩ := uniformLimitAngle_bounds
  have hsin_pos : 0 < Real.sin uniformLimitAngle :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt1 : r < 1 := by
    have hsq : Real.cos uniformLimitAngle ^ 2 + Real.sin uniformLimitAngle ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq uniformLimitAngle]
    have hs : 0 < Real.sin uniformLimitAngle ^ 2 := sq_pos_of_pos hsin_pos
    dsimp [r]
    linarith
  have hstep_bound : ∀ k : ℕ,
      uniformOptFactor (k + 1) - uniformLimitFactor ≤
        r * (uniformOptFactor k - uniformLimitFactor) := by
    intro k
    have ⟨hlo, hhi⟩ := uniformOptFactor_gt_limit k
    have hle := uniformOptStep_le_eval hlo.le hhi (by linarith : 0 ≤ uniformLimitAngle)
    have hfp := uniformLimitFactor_fixedPoint
    rw [uniformOptFactor]
    dsimp [r]
    linarith
  have hgeom : ∀ k : ℕ,
      0 ≤ uniformOptFactor k - uniformLimitFactor ∧
        uniformOptFactor k - uniformLimitFactor ≤
          r ^ k * (uniformOptFactor 0 - uniformLimitFactor) := by
    intro k
    induction k with
    | zero =>
      exact ⟨sub_nonneg.mpr (uniformOptFactor_gt_limit 0).1.le, by simp⟩
    | succ k ih =>
      refine ⟨sub_nonneg.mpr (uniformOptFactor_gt_limit (k + 1)).1.le, ?_⟩
      calc
        uniformOptFactor (k + 1) - uniformLimitFactor
            ≤ r * (uniformOptFactor k - uniformLimitFactor) := hstep_bound k
        _ ≤ r * (r ^ k * (uniformOptFactor 0 - uniformLimitFactor)) :=
          mul_le_mul_of_nonneg_left ih.2 hr_nonneg
        _ = r ^ (k + 1) * (uniformOptFactor 0 - uniformLimitFactor) := by
          rw [pow_succ']
          ring
  have htend_rhs :
      Tendsto (fun k : ℕ ↦ r ^ k * (uniformOptFactor 0 - uniformLimitFactor)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1).mul_const
      (uniformOptFactor 0 - uniformLimitFactor)
  have htend_diff : Tendsto (fun k : ℕ ↦ uniformOptFactor k - uniformLimitFactor) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun k ↦ (hgeom k).1) (fun k ↦ (hgeom k).2)
  simpa using htend_diff.add_const uniformLimitFactor

/-! ### Global Optimality for Finite- and Infinite-Horizon Uniform Repeated Grover -/

private lemma modFailPrefixProb_cons {N K : ℕ} (θ0 : Fin N → ℝ) (θ' : Fin K → Fin N → ℝ)
    (i : Fin N) (j : Fin (K + 1)) :
    modFailPrefixProb (Fin.cons θ0 θ') i j.succ =
      Real.cos (θ0 i) ^ 2 * modFailPrefixProb θ' i j := by
  rw [modFailPrefixProb_eq_prod, modFailPrefixProb_eq_prod]
  have hpart :
      Finset.univ.filter (fun k : Fin (K + 1) ↦ (k : ℕ) < (j.succ : ℕ)) =
        insert 0 (Finset.image Fin.succ
          (Finset.univ.filter (fun r : Fin K ↦ (r : ℕ) < (j : ℕ)))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Fin.val_succ]
    constructor
    · refine Fin.cases ?_ (fun r ↦ ?_) k <;> intro hk
      · exact Or.inl rfl
      · exact Or.inr ⟨r, Nat.lt_of_succ_lt_succ hk, rfl⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ hr
  have hnot : (0 : Fin (K + 1)) ∉ Finset.image Fin.succ
      (Finset.univ.filter (fun r : Fin K ↦ (r : ℕ) < (j : ℕ))) := by
    simp
  rw [hpart, Finset.prod_insert hnot, Finset.prod_image]
  · simp
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab

private lemma modExpectedItersAt_cons {N K : ℕ} (m0 : ℝ) (m' : Fin K → ℝ) (mLast : ℝ)
    (θ0 : Fin N → ℝ) (θ' : Fin K → Fin N → ℝ) (i : Fin N) :
    modExpectedItersAt (Fin.cons m0 m') mLast (Fin.cons θ0 θ') i =
      m0 + Real.cos (θ0 i) ^ 2 * modExpectedItersAt m' mLast θ' i := by
  rw [modExpectedItersAt_eq_sum, Fin.sum_univ_succ, modExpectedItersAt_eq_sum]
  have h0 : modStepCount (Fin.cons m0 m') mLast 0 *
      modFailPrefixProb (Fin.cons θ0 θ') i 0 = m0 := by
    have hm0 : modStepCount (Fin.cons m0 m') mLast 0 = m0 := by
      change modStepCount (Fin.cons m0 m') mLast (0 : Fin (K + 1)).castSucc = m0
      rw [modStepCount_castSucc]
      rfl
    rw [hm0, modFailPrefixProb_zero, mul_one]
  have htail :
      (∑ j : Fin (K + 1), modStepCount (Fin.cons m0 m') mLast j.succ *
          modFailPrefixProb (Fin.cons θ0 θ') i j.succ) =
        Real.cos (θ0 i) ^ 2 *
          ∑ j : Fin (K + 1), modStepCount m' mLast j * modFailPrefixProb θ' i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm_succ : modStepCount (Fin.cons m0 m') mLast j.succ = modStepCount m' mLast j := by
      refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [Fin.succ_last, modStepCount_last, modStepCount_last]
      · rw [Fin.succ_castSucc, modStepCount_castSucc, modStepCount_castSucc]
        rfl
    rw [hm_succ, modFailPrefixProb_cons]
    ring
  rw [h0, htail]

private lemma modExpectedIters_cons_uniform {N K : ℕ} (hN : 0 < N)
    (t0 : ℝ) (t : Fin K → ℝ) :
    let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    let m : Fin (K + 1) → ℝ := Fin.cons ((t0 / 2) * Real.sqrt N)
      (fun r ↦ (t r / 2) * Real.sqrt N)
    let θ : Fin (K + 1) → Fin N → ℝ := Fin.cons (fun _ ↦ t0) (fun r _ ↦ t r)
    let m' : Fin K → ℝ := fun r ↦ (t r / 2) * Real.sqrt N
    let θ' : Fin K → Fin N → ℝ := fun r _ ↦ t r
    modExpectedIters p m (groverFinalIters N) θ =
      (t0 / 2) * Real.sqrt N +
        Real.cos t0 ^ 2 * modExpectedIters p m' (groverFinalIters N) θ' := by
  intro p m θ m' θ'
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_p : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
  rw [modExpectedIters_eq_sum]
  simp only [m, θ, modExpectedItersAt_cons, mul_add, Finset.sum_add_distrib]
  have hlhs : ∑ i : Fin N, p i * ((t0 / 2) * Real.sqrt N) = (t0 / 2) * Real.sqrt N := by
    rw [← Finset.sum_mul, hsum_p, one_mul]
  rw [hlhs, modExpectedIters_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isFeasibleConfig_uniform {N K : ℕ} (hN : 0 < N) (t : Fin K → ℝ) :
    IsFeasibleConfig (fun j : Fin K ↦ (t j / 2) * Real.sqrt N)
      (fun (j : Fin K) (_ : Fin N) ↦ t j) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  rw [isFeasibleConfig_iff]
  intro j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : 4 * (t j / 2 * Real.sqrt N) ^ 2 = t j ^ 2 * Real.sqrt N ^ 2 := by ring
  rw [h4, hsqN, mul_comm]

/-- **Exact `(K + 1)`-Step Uniform-Initial-State Global Minimum**: for every `N ≥ 1`, `K : ℕ`,
and every nonnegative uniform-initial-state angle schedule `t : Fin K → ℝ`
(`m j = (t j / 2) √N`, `θ j i = t j`), the configuration is feasible and its expected number of
iterations is at least `uniformOptFactor K * √N`. -/
theorem uniform_kStep_uniformInit_min {N : ℕ} (hN : 0 < N) (K : ℕ)
    (t : Fin K → ℝ) (ht : ∀ j : Fin K, 0 ≤ t j) :
    let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    let m : Fin K → ℝ := fun j ↦ (t j / 2) * Real.sqrt N
    let θ : Fin K → Fin N → ℝ := fun j _ ↦ t j
    IsFeasibleConfig m θ ∧
      uniformOptFactor K * Real.sqrt N ≤ modExpectedIters p m (groverFinalIters N) θ := by
  refine ⟨isFeasibleConfig_uniform hN t, ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  induction K with
  | zero =>
    have hsum_p : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
    have h0 : modExpectedIters (fun _ : Fin N ↦ (N : ℝ)⁻¹)
        (fun j : Fin 0 ↦ (t j / 2) * Real.sqrt N) (groverFinalIters N)
        (fun (j : Fin 0) (_ : Fin N) ↦ t j) = (Real.pi / 4) * Real.sqrt N := by
      rw [modExpectedIters_eq_sum]
      have hAt0 : ∀ i : Fin N, modExpectedItersAt (fun j : Fin 0 ↦ (t j / 2) * Real.sqrt N)
          (groverFinalIters N) (fun (j : Fin 0) (_ : Fin N) ↦ t j) i =
          (Real.pi / 4) * Real.sqrt N := by
        intro i
        rw [modExpectedItersAt_eq_sum, Fin.sum_univ_one]
        change modStepCount _ (groverFinalIters N) (Fin.last 0) *
          modFailPrefixProb _ i (Fin.last 0) = _
        rw [modStepCount_last, modFailPrefixProb_last, Fin.prod_univ_zero, mul_one,
          groverFinalIters_eq]
      simp_rw [hAt0]
      rw [← Finset.sum_mul, hsum_p, one_mul]
    rw [h0, uniformOptFactor_zero]
  | succ K ih =>
    let t0 := t 0
    let t' : Fin K → ℝ := Fin.tail t
    have hm_eq : (fun j : Fin (K + 1) ↦ (t j / 2) * Real.sqrt N) =
        Fin.cons ((t0 / 2) * Real.sqrt N) (fun r ↦ (t' r / 2) * Real.sqrt N) := by
      funext j
      refine Fin.cases rfl (fun r ↦ ?_) j
      rfl
    have hθ_eq : (fun (j : Fin (K + 1)) (_ : Fin N) ↦ t j) =
        Fin.cons (fun _ ↦ t0) (fun r _ ↦ t' r) := by
      funext j i
      refine Fin.cases rfl (fun r ↦ ?_) j
      rfl
    rw [hm_eq, hθ_eq, modExpectedIters_cons_uniform hN t0 t']
    have ih' := ih t' (fun r ↦ ht r.succ)
    have hcos_nonneg : 0 ≤ Real.cos t0 ^ 2 := sq_nonneg _
    have hscaled :
        (t0 / 2 + uniformOptFactor K * Real.cos t0 ^ 2) * Real.sqrt N ≤
          (t0 / 2) * Real.sqrt N + Real.cos t0 ^ 2 *
            modExpectedIters (fun _ : Fin N ↦ (N : ℝ)⁻¹) (fun r ↦ (t' r / 2) * Real.sqrt N)
              (groverFinalIters N) (fun (r : Fin K) (_ : Fin N) ↦ t' r) := by
      have hmul := mul_le_mul_of_nonneg_left ih' hcos_nonneg
      linarith
    have ⟨hlo, hhi⟩ := uniformOptFactor_gt_limit K
    have hbell := uniformOptStep_le_eval hlo.le hhi (ht 0)
    have hbell_scaled := mul_le_mul_of_nonneg_right hbell hsN
    rw [← uniformOptFactor] at hbell_scaled
    exact le_trans hbell_scaled hscaled

/-- Achievability of `uniformOptFactor K * √N` by a concrete uniform-initial-state schedule
with `t j ∈ (0, π / 2)`. -/
theorem uniform_kStep_uniformInit_achievable {N : ℕ} (hN : 0 < N) (K : ℕ) :
    ∃ t : Fin K → ℝ,
      (∀ j : Fin K, 0 < t j ∧ t j < Real.pi / 2) ∧
      let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
      let m : Fin K → ℝ := fun j ↦ (t j / 2) * Real.sqrt N
      let θ : Fin K → Fin N → ℝ := fun j _ ↦ t j
      IsFeasibleConfig m θ ∧
        modExpectedIters p m (groverFinalIters N) θ = uniformOptFactor K * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  induction K with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, isFeasibleConfig_uniform hN Fin.elim0, ?_⟩
    have hsum_p : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
    rw [modExpectedIters_eq_sum]
    have hAt0 : ∀ i : Fin N, modExpectedItersAt (fun j : Fin 0 ↦ (j.elim0 / 2) * Real.sqrt N)
        (groverFinalIters N) (fun (j : Fin 0) (_ : Fin N) ↦ j.elim0) i =
        (Real.pi / 4) * Real.sqrt N := by
      intro i
      rw [modExpectedItersAt_eq_sum, Fin.sum_univ_one]
      change modStepCount _ (groverFinalIters N) (Fin.last 0) *
        modFailPrefixProb _ i (Fin.last 0) = _
      rw [modStepCount_last, modFailPrefixProb_last, Fin.prod_univ_zero, mul_one,
        groverFinalIters_eq]
    simp_rw [hAt0]
    rw [← Finset.sum_mul, hsum_p, one_mul, uniformOptFactor_zero]
  | succ K ih =>
    obtain ⟨t', ht'_bounds, _, ht'_eq⟩ := ih
    let α := uniformOptAngleOf (uniformOptFactor K)
    have ⟨_, hα_pi2, _, _, _⟩ := uniformOptAngleOf_spec (uniformOptFactor_gt_limit K).1.le
    have hα_pos : 0 < α := by linarith [Real.pi_pos]
    let t : Fin (K + 1) → ℝ := Fin.cons α t'
    refine ⟨t, ?_, isFeasibleConfig_uniform hN t, ?_⟩
    · intro j
      refine Fin.cases ⟨hα_pos, hα_pi2⟩ (fun r ↦ ht'_bounds r) j
    · have hm_eq : (fun j : Fin (K + 1) ↦ (t j / 2) * Real.sqrt N) =
          Fin.cons ((α / 2) * Real.sqrt N) (fun r ↦ (t' r / 2) * Real.sqrt N) := by
        funext j
        refine Fin.cases rfl (fun _ ↦ rfl) j
      have hθ_eq : (fun (j : Fin (K + 1)) (_ : Fin N) ↦ t j) =
          Fin.cons (fun _ ↦ α) (fun r _ ↦ t' r) := by
        funext j i
        refine Fin.cases rfl (fun _ ↦ rfl) j
      rw [hm_eq, hθ_eq, modExpectedIters_cons_uniform hN α t', ht'_eq, uniformOptFactor,
        uniformOptStep]
      change (α / 2) * Real.sqrt N + Real.cos α ^ 2 * (uniformOptFactor K * Real.sqrt N) =
        (α / 2 + uniformOptFactor K * Real.cos α ^ 2) * Real.sqrt N
      ring

/-- **Exact Arbitrary-Horizon Uniform Repeated-Grover Global Lower Bound (Ref. [11])**:
for every `N ≥ 1` and every terminating infinite-horizon uniform-initial-state schedule
`m j = (t j / 2) √N`, `θ j i = t j` (`t j ≥ 0`), the expected number of Grover iterations is at
least `uniformLimitFactor * √N` (`≈ 0.690025 √N`, Table I `0.690`, `main.tex:100,285`). -/
theorem uniform_infHorizon_uniformInit_min {N : ℕ} (hN : 0 < N)
    (t : ℕ → ℝ) (ht : ∀ j : ℕ, 0 ≤ t j)
    (hsum : Summable (fun j : ℕ ↦ ((t j / 2) * Real.sqrt N) *
      failPrefixProb (fun k (_ : Fin N) ↦ t k) ⟨0, hN⟩ j))
    (hterm : Tendsto (failPrefixProb (fun k (_ : Fin N) ↦ t k) ⟨0, hN⟩) atTop (𝓝 0)) :
    let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    let m : ℕ → ℝ := fun j ↦ (t j / 2) * Real.sqrt N
    let θ : ℕ → Fin N → ℝ := fun j _ ↦ t j
    uniformLimitFactor * Real.sqrt N ≤ expectedIters p m θ := by
  intro p m θ
  let i0 : Fin N := ⟨0, hN⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hpartial : ∀ n : ℕ,
      uniformLimitFactor * Real.sqrt N * (1 - failPrefixProb θ i0 n) ≤
        ∑ j ∈ Finset.range n, m j * failPrefixProb θ i0 j := by
    intro n
    have hstep : ∀ j : ℕ,
        uniformLimitFactor * (failPrefixProb θ i0 j - failPrefixProb θ i0 (j + 1)) ≤
          (t j / 2) * failPrefixProb θ i0 j := by
      intro j
      have h1 := mul_le_mul_of_nonneg_right (uniformLimitFactor_le_eval (ht j))
        (failPrefixProb_nonneg θ i0 j)
      rw [failPrefixProb_succ]
      simp only [θ] at h1 ⊢
      linarith
    have htele :
        ∑ j ∈ Finset.range n,
            uniformLimitFactor * (failPrefixProb θ i0 j - failPrefixProb θ i0 (j + 1)) =
          uniformLimitFactor * (1 - failPrefixProb θ i0 n) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j ↦ failPrefixProb θ i0 j) n,
        failPrefixProb_zero]
    have hsum_le :
        uniformLimitFactor * (1 - failPrefixProb θ i0 n) ≤
          ∑ j ∈ Finset.range n, (t j / 2) * failPrefixProb θ i0 j := by
      rw [← htele]
      exact Finset.sum_le_sum fun j _ ↦ hstep j
    have hscaled := mul_le_mul_of_nonneg_right hsum_le hsN
    have hrhs :
        (∑ j ∈ Finset.range n, (t j / 2) * failPrefixProb θ i0 j) * Real.sqrt N =
          ∑ j ∈ Finset.range n, m j * failPrefixProb θ i0 j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [m]
      ring
    linarith
  have htend_lhs :
      Tendsto (fun n : ℕ ↦ uniformLimitFactor * Real.sqrt N * (1 - failPrefixProb θ i0 n))
        atTop (𝓝 (uniformLimitFactor * Real.sqrt N)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hterm
    simpa using (tendsto_const_nhds (x := uniformLimitFactor * Real.sqrt N)).mul h1
  have hle_at0 : uniformLimitFactor * Real.sqrt N ≤ expectedItersAt m θ i0 := by
    rw [expectedItersAt_eq_tsum]
    exact le_of_tendsto_of_tendsto htend_lhs hsum.hasSum.tendsto_sum_nat
      (Eventually.of_forall hpartial)
  have hAt_eq : ∀ i : Fin N, expectedItersAt m θ i = expectedItersAt m θ i0 := by
    intro i
    simp [expectedItersAt_eq_tsum, failPrefixProb_eq_prod, θ]
  have hsum_p : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
  rw [expectedIters_eq_sum]
  simp only [p, hAt_eq, ← Finset.sum_mul, hsum_p, one_mul]
  exact hle_at0

/-- Achievability of `uniformLimitFactor * √N` in infinite-horizon uniform repeated Grover search
(Ref. [11]) by the constant angle schedule `t_j = uniformLimitAngle`, `m_j = (α* / 2) √N`. -/
theorem uniform_infHorizon_uniformInit_achievable {N : ℕ} (hN : 0 < N) :
    let p : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    let m : ℕ → ℝ := fun _ ↦ (uniformLimitAngle / 2) * Real.sqrt N
    let θ : ℕ → Fin N → ℝ := fun _ _ ↦ uniformLimitAngle
    (∀ j, 0 ≤ m j) ∧
      (∀ j, ∑ i : Fin N, θ j i ^ 2 = 4 * m j ^ 2) ∧
      (∀ i, Summable (fun j ↦ m j * failPrefixProb θ i j)) ∧
      (∀ i, Tendsto (failPrefixProb θ i) atTop (𝓝 0)) ∧
      expectedIters p m θ = uniformLimitFactor * Real.sqrt N := by
  intro p m θ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have ⟨_, _, h1, _⟩ := uniformLimitAngle_bounds
  have hα_pos : 0 < uniformLimitAngle := by linarith
  have hcos_nonneg : 0 ≤ Real.cos uniformLimitAngle ^ 2 := sq_nonneg _
  have hsin_pos : 0 < Real.sin uniformLimitAngle :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcos_lt1 : Real.cos uniformLimitAngle ^ 2 < 1 := by
    have hsq : Real.cos uniformLimitAngle ^ 2 + Real.sin uniformLimitAngle ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq uniformLimitAngle]
    have hs : 0 < Real.sin uniformLimitAngle ^ 2 := sq_pos_of_pos hsin_pos
    linarith
  have hfail : ∀ i j, failPrefixProb θ i j = (Real.cos uniformLimitAngle ^ 2) ^ j := by
    intro i j
    rw [failPrefixProb_eq_prod]
    simp [θ]
  have hgeom : Summable (fun j : ℕ ↦ (Real.cos uniformLimitAngle ^ 2) ^ j) :=
    summable_geometric_of_lt_one hcos_nonneg hcos_lt1
  have hsum : ∀ i, Summable (fun j ↦ m j * failPrefixProb θ i j) := by
    intro i
    simpa [hfail i, m] using hgeom.mul_left ((uniformLimitAngle / 2) * Real.sqrt N)
  have hterm : ∀ i, Tendsto (failPrefixProb θ i) atTop (𝓝 0) := by
    intro i
    have hfun : failPrefixProb θ i = fun j ↦ (Real.cos uniformLimitAngle ^ 2) ^ j :=
      funext (hfail i)
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hcos_nonneg hcos_lt1
  have hm_nonneg : ∀ j, 0 ≤ m j := fun _ ↦ by positivity
  have hconst : ∀ j, ∑ i : Fin N, θ j i ^ 2 = 4 * m j ^ 2 := by
    intro j
    simp only [θ, m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : 4 * (uniformLimitAngle / 2 * Real.sqrt N) ^ 2 =
        uniformLimitAngle ^ 2 * Real.sqrt N ^ 2 := by ring
    rw [h4, hsqN, mul_comm]
  have hE : expectedIters p m θ = uniformLimitFactor * Real.sqrt N := by
    have hAt : ∀ i : Fin N, expectedItersAt m θ i = uniformLimitFactor * Real.sqrt N := by
      intro i
      rw [expectedItersAt_eq_tsum]
      simp_rw [hfail i]
      change ∑' j : ℕ, ((uniformLimitAngle / 2) * Real.sqrt N) *
          (Real.cos uniformLimitAngle ^ 2) ^ j = uniformLimitFactor * Real.sqrt N
      rw [tsum_mul_left, tsum_geometric_of_lt_one hcos_nonneg hcos_lt1]
      have h1mc : 1 - Real.cos uniformLimitAngle ^ 2 = Real.sin uniformLimitAngle ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq uniformLimitAngle]
      rw [h1mc, uniformLimitFactor]
      ring
    have hsum_p : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
    rw [expectedIters_eq_sum]
    simp only [p, hAt, ← Finset.sum_mul, hsum_p, one_mul]
  exact ⟨hm_nonneg, hconst, hsum, hterm, hE⟩

/-! ### Strict Non-Uniform Improvement Over Arbitrary-`K` and Infinite-Horizon Uniform Optima -/

private lemma exists_perturbed_firstStep_lt {N : ℕ} (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) (hp_nonunif : ∃ i : Fin N, p i ≠ (N : ℝ)⁻¹)
    {α E : ℝ} (hα_pos : 0 < α) (hα_pi2 : α < Real.pi / 2)
    (hcs : Real.cos α * Real.sin α = 1 / (4 * E)) (hE_pos : 0 < E) :
    ∃ θ0 : Fin N → ℝ,
      (∀ i : Fin N, 0 < θ0 i ∧ θ0 i < Real.pi / 2) ∧
      (∑ i : Fin N, θ0 i ^ 2 = 4 * ((α / 2) * Real.sqrt N) ^ 2) ∧
      (α / 2 + E * ∑ i : Fin N, p i * Real.cos (θ0 i) ^ 2) <
        α / 2 + E * Real.cos α ^ 2 := by
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  let v : Fin N → ℝ := fun i ↦ p i - (N : ℝ)⁻¹
  have hv_sum : ∑ i : Fin N, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, hp_sum, mul_inv_cancel₀ hN0.ne']
  set S : ℝ := ∑ i : Fin N, v i ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨i₀, hi₀⟩ := hp_nonunif
    have hvi₀ : v i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hvi₀) hle
  have hpv_eq : ∑ i : Fin N, p i * v i = S := by
    have hrew : ∑ i : Fin N, v i ^ 2 =
        (∑ i : Fin N, p i * v i) - (N : ℝ)⁻¹ * ∑ i : Fin N, v i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v]
      ring
    rw [hv_sum, mul_zero, sub_zero] at hrew
    exact hrew.symm
  set R : ℝ := Real.sqrt N * α
  have hR_pos : 0 < R := mul_pos hsN hα_pos
  have hR_sq : R ^ 2 = (N : ℝ) * α ^ 2 := by rw [mul_pow, hsqN]
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt ((N : ℝ) * α ^ 2 + t ^ 2 * S)
  let θPath : ℝ → Fin N → ℝ := fun t i ↦ (R / ρ t) * (α + t * v i)
  have hsum_path : ∀ t : ℝ, ∑ i : Fin N, (α + t * v i) ^ 2 = (N : ℝ) * α ^ 2 + t ^ 2 * S := by
    intro t
    have hexp : ∑ i : Fin N, (α + t * v i) ^ 2 =
        (∑ _i : Fin N, α ^ 2) + (2 * α * t) * (∑ i : Fin N, v i) +
          t ^ 2 * (∑ i : Fin N, v i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, hv_sum, mul_zero, add_zero]
    simp [S]
  have hρ_zero : ρ 0 = R := by
    simp only [ρ, zero_pow two_ne_zero, zero_mul, add_zero, ← hR_sq, Real.sqrt_sq hR_pos.le]
  have hnorm_path : ∀ t : ℝ, ∑ i : Fin N, θPath t i ^ 2 = 4 * ((α / 2) * Real.sqrt N) ^ 2 := by
    intro t
    have hpos : 0 < (N : ℝ) * α ^ 2 + t ^ 2 * S := by positivity
    have hsum : ∑ i : Fin N, θPath t i ^ 2 =
        (R / ρ t) ^ 2 * ∑ i : Fin N, (α + t * v i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [θPath]
      ring
    rw [hsum, hsum_path t, div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne', hR_sq]
    have h4 : 4 * (α / 2 * Real.sqrt N) ^ 2 = α ^ 2 * Real.sqrt N ^ 2 := by ring
    rw [h4, hsqN, mul_comm]
  have hρ_deriv : HasDerivAt ρ 0 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * α ^ 2 + t ^ 2 * S) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using (hasDerivAt_const (0 : ℝ) ((N : ℝ) * α ^ 2)).fun_add (hsq.mul_const S)
    have hsq_ne : (N : ℝ) * α ^ 2 + (0 : ℝ) ^ 2 * S ≠ 0 := by positivity
    have hcomp := (Real.hasDerivAt_sqrt hsq_ne).comp 0 hinner
    exact hcomp.congr_deriv (by ring)
  have hratio_deriv : HasDerivAt (fun t : ℝ ↦ R / ρ t) 0 0 := by
    have hinv := hρ_deriv.inv (by rw [hρ_zero]; exact hR_pos.ne')
    simpa [div_eq_mul_inv] using hinv.const_mul R
  have hθ_deriv : ∀ i : Fin N, HasDerivAt (fun t : ℝ ↦ θPath t i) (v i) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ ↦ α + t * v i) (v i) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v i))
    have hmul := hratio_deriv.fun_mul hlin
    simpa [θPath, hρ_zero, div_self hR_pos.ne'] using hmul
  let g : ℝ → ℝ := fun t ↦ α / 2 + E * ∑ i : Fin N, p i * Real.cos (θPath t i) ^ 2
  have hg_zero : g 0 = α / 2 + E * Real.cos α ^ 2 := by
    have hθ0 : ∀ i : Fin N, θPath 0 i = α := fun i ↦ by
      simp [θPath, hρ_zero, div_self hR_pos.ne']
    simp only [g, hθ0, ← Finset.sum_mul, hp_sum, one_mul]
  have hg_deriv : HasDerivAt g (-(S / 2)) 0 := by
    have hsum_d :
        HasDerivAt (fun t : ℝ ↦ ∑ i : Fin N, p i * Real.cos (θPath t i) ^ 2)
          (-(1 / (2 * E)) * S) 0 := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun t : ℝ ↦ p i * Real.cos (θPath t i) ^ 2)
            (-(1 / (2 * E)) * (p i * v i)) 0 := by
        intro i _
        have hθ0 : θPath 0 i = α := by simp [θPath, hρ_zero, div_self hR_pos.ne']
        have hsq := ((hθ_deriv i).cos.fun_pow 2).const_mul (p i)
        convert hsq using 1
        rw [hθ0]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        calc
          -(1 / (2 * E)) * (p i * v i) = p i * (-(2 * (Real.cos α * Real.sin α)) * v i) := by
            rw [hcs]
            field_simp [hE_pos.ne']
            ring
          _ = p i * (2 * Real.cos α * (-Real.sin α * v i)) := by ring
      simpa [← Finset.mul_sum, hpv_eq] using HasDerivAt.fun_sum hterm
    have hscaled := (hasDerivAt_const (0 : ℝ) (α / 2)).fun_add (hsum_d.const_mul E)
    convert hscaled using 1
    field_simp [hE_pos.ne']
    ring
  have hneg : -(S / 2) < 0 := by linarith
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), g t < g 0 := by
    have hlt_zero : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    have hgt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    have hsub := Filter.Eventually.filter_mono
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht ↦ ne_of_gt ht))
      hlt_zero
    filter_upwards [hgt, hsub] with t ht hst
    simp only [smul_eq_mul, zero_add] at hst
    have hmul := mul_neg_of_pos_of_neg ht hst
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
    linarith
  have hev_bounds :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin N, 0 < θPath t i ∧ θPath t i < Real.pi / 2 := by
    have hall : ∀ i : Fin N, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < θPath t i ∧ θPath t i < Real.pi / 2 := by
      intro i
      have hθ0 : θPath 0 i = α := by simp [θPath, hρ_zero, div_self hR_pos.ne']
      have hmem : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝 (θPath 0 i) :=
        Ioo_mem_nhds (by rw [hθ0]; exact hα_pos) (by rw [hθ0]; exact hα_pi2)
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hθ_deriv i).continuousAt.eventually hmem)
    exact Filter.eventually_all.mpr hall
  have hnonempty : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨t, ht_lt, ht_bounds⟩ := (hev_neg.and hev_bounds).exists
  refine ⟨θPath t, ht_bounds, hnorm_path t, ?_⟩
  rwa [hg_zero] at ht_lt

private lemma modExpectedIters_firstStep_tailUniform {N k : ℕ} (hN : 0 < N)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1)
    (m0 : ℝ) (θ0 : Fin N → ℝ) (t' : Fin k → ℝ)
    (ht'_eq : modExpectedIters (fun _ : Fin N ↦ (N : ℝ)⁻¹)
      (fun r ↦ (t' r / 2) * Real.sqrt N) (groverFinalIters N)
      (fun (r : Fin k) (_ : Fin N) ↦ t' r) = uniformOptFactor k * Real.sqrt N) :
    let m : Fin (k + 1) → ℝ := Fin.cons m0 (fun r ↦ (t' r / 2) * Real.sqrt N)
    let θ : Fin (k + 1) → Fin N → ℝ := Fin.cons θ0 (fun r _ ↦ t' r)
    modExpectedIters p m (groverFinalIters N) θ =
      m0 + uniformOptFactor k * Real.sqrt N * ∑ i : Fin N, p i * Real.cos (θ0 i) ^ 2 := by
  intro m θ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let m' : Fin k → ℝ := fun r ↦ (t' r / 2) * Real.sqrt N
  let θ' : Fin k → Fin N → ℝ := fun r _ ↦ t' r
  have htail_i : ∀ i : Fin N,
      modExpectedItersAt m' (groverFinalIters N) θ' i = uniformOptFactor k * Real.sqrt N := by
    intro i
    have hconst : ∀ j : Fin N,
        modExpectedItersAt m' (groverFinalIters N) θ' j =
          modExpectedItersAt m' (groverFinalIters N) θ' i := by
      intro j
      simp [modExpectedItersAt_eq_sum, modFailPrefixProb_eq_prod, θ']
    have hsum_p : ∑ _j : Fin N, (N : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hN0.ne']
    have hsum_eq : modExpectedItersAt m' (groverFinalIters N) θ' i =
        ∑ j : Fin N, (N : ℝ)⁻¹ * modExpectedItersAt m' (groverFinalIters N) θ' j := by
      simp only [hconst, ← Finset.sum_mul, hsum_p, one_mul]
    rw [hsum_eq, ← modExpectedIters_eq_sum]
    exact ht'_eq
  rw [modExpectedIters_eq_sum]
  have hAt : ∀ i : Fin N,
      modExpectedItersAt m (groverFinalIters N) θ i =
        m0 + Real.cos (θ0 i) ^ 2 * (uniformOptFactor k * Real.sqrt N) := by
    intro i
    rw [modExpectedItersAt_cons, htail_i i]
  simp only [hAt, mul_add, Finset.sum_add_distrib]
  have hp_left : ∑ i : Fin N, p i * m0 = m0 := by
    rw [← Finset.sum_mul, hp_sum, one_mul]
  rw [hp_left, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Strict improvement for every non-uniform prior over every `(K + 1)`-step uniform optimum**
(`main.tex:81,304-306,362`): for every `N ≥ 2`, every `K ≥ 1`, and every non-uniform distribution
`p` (`∑_i p_i = 1`, `∃ i, p_i ≠ 1/N`), there exists a feasible `(K + 1)`-step configuration
`(m, θ)` with `m_j > 0`, `θ_i^{(j)} ∈ (0, π/2)`, and `modExpectedIters < uniformOptFactor K * √N`.
-/
theorem exists_feasible_lt_uniformOptFactor_of_nonuniform {N K : ℕ} (hN : 2 ≤ N) (hK : 0 < K)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) (hp_nonunif : ∃ i : Fin N, p i ≠ (N : ℝ)⁻¹) :
    ∃ (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ),
      (∀ j : Fin K, 0 < m j) ∧
      (∀ (j : Fin K) (i : Fin N), 0 < θ j i ∧ θ j i < Real.pi / 2) ∧
      IsFeasibleConfig m θ ∧
      modExpectedIters p m (groverFinalIters N) θ < uniformOptFactor K * Real.sqrt N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hNpos : 0 < N := by omega
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  obtain ⟨t', ht'_bounds, _, ht'_eq⟩ := uniform_kStep_uniformInit_achievable hNpos k
  have hE_gt := (uniformOptFactor_gt_limit k).1
  have hE_pos : 0 < uniformOptFactor k := by linarith [uniformLimitFactor_bounds.1]
  have ⟨_, hα_pi2, _, _, hcs⟩ := uniformOptAngleOf_spec hE_gt.le
  set α := uniformOptAngleOf (uniformOptFactor k)
  have hα_pos : 0 < α := by linarith [Real.pi_pos]
  obtain ⟨θ0, hθ0_bounds, hθ0_norm, hg_lt⟩ := exists_perturbed_firstStep_lt hN hp_sum hp_nonunif
    hα_pos hα_pi2 hcs hE_pos
  let m : Fin (k + 1) → ℝ := Fin.cons ((α / 2) * Real.sqrt N)
    (fun r ↦ (t' r / 2) * Real.sqrt N)
  let θ : Fin (k + 1) → Fin N → ℝ := Fin.cons θ0 (fun r _ ↦ t' r)
  have hm_pos : ∀ j : Fin (k + 1), 0 < m j := by
    intro j
    refine Fin.cases (mul_pos (div_pos hα_pos two_pos) hsN) (fun r ↦ ?_) j
    exact mul_pos (div_pos (ht'_bounds r).1 two_pos) hsN
  have hθ_bounds : ∀ (j : Fin (k + 1)) (i : Fin N), 0 < θ j i ∧ θ j i < Real.pi / 2 :=
    fun j i ↦ Fin.cases (hθ0_bounds i) (fun r ↦ ht'_bounds r) j
  have hfeas : IsFeasibleConfig m θ := by
    rw [isFeasibleConfig_iff]
    intro j
    refine Fin.cases hθ0_norm (fun r ↦ ?_) j
    exact (isFeasibleConfig_iff _ _).mp (isFeasibleConfig_uniform hNpos t') r
  have hE_eval := modExpectedIters_firstStep_tailUniform hNpos hp_sum ((α / 2) * Real.sqrt N)
    θ0 t' ht'_eq
  have hscaled := mul_lt_mul_of_pos_right hg_lt hsN
  have hlt : modExpectedIters p m (groverFinalIters N) θ <
      uniformOptFactor (k + 1) * Real.sqrt N := by
    rw [hE_eval]
    have hlhs : (α / 2) * Real.sqrt N +
        uniformOptFactor k * Real.sqrt N * ∑ i : Fin N, p i * Real.cos (θ0 i) ^ 2 =
        (α / 2 + uniformOptFactor k * ∑ i : Fin N, p i * Real.cos (θ0 i) ^ 2) *
          Real.sqrt N := by ring
    have hrhs : (α / 2 + uniformOptFactor k * Real.cos α ^ 2) * Real.sqrt N =
        uniformOptFactor (k + 1) * Real.sqrt N := by
      rw [uniformOptFactor, uniformOptStep]
    rw [hlhs, ← hrhs]
    exact hscaled
  exact ⟨m, θ, hm_pos, hθ_bounds, hfeas, hlt⟩

/-- **Strict improvement for every non-uniform prior over the infinite-horizon uniform optimum
(Ref. [11], `main.tex:81,100,285,304-306,362`)**: for every `N ≥ 2` and every non-uniform
distribution `p` (`∑_i p_i = 1`, `∃ i, p_i ≠ 1/N`), there exists `K ≥ 1` and a feasible
`(K + 1)`-step generic-search configuration `(m, θ)` (`m_j > 0`, `θ_i^{(j)} ∈ (0, π/2)`) whose
expected number of iterations is strictly smaller than the infinite-horizon uniform repeated-Grover
lower bound `uniformLimitFactor * √N` (`≈ 0.690025 √N`). -/
theorem exists_feasible_lt_uniformLimit_of_nonuniform {N : ℕ} (hN : 2 ≤ N)
    {p : Fin N → ℝ} (hp_sum : ∑ i : Fin N, p i = 1) (hp_nonunif : ∃ i : Fin N, p i ≠ (N : ℝ)⁻¹) :
    ∃ (K : ℕ) (m : Fin K → ℝ) (θ : Fin K → Fin N → ℝ),
      0 < K ∧
      (∀ j : Fin K, 0 < m j) ∧
      (∀ (j : Fin K) (i : Fin N), 0 < θ j i ∧ θ j i < Real.pi / 2) ∧
      IsFeasibleConfig m θ ∧
      modExpectedIters p m (groverFinalIters N) θ < uniformLimitFactor * Real.sqrt N := by
  have hNpos : 0 < N := by omega
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  have ⟨_, _, h1, hpi2⟩ := uniformLimitAngle_bounds
  have hα_pos : 0 < uniformLimitAngle := by linarith
  have hE_pos : 0 < uniformLimitFactor := by linarith [uniformLimitFactor_bounds.1]
  obtain ⟨θ0, hθ0_bounds, hθ0_norm, hg_lt⟩ := exists_perturbed_firstStep_lt hN hp_sum hp_nonunif
    hα_pos hpi2 cos_mul_sin_uniformLimitAngle hE_pos
  set S0 : ℝ := ∑ i : Fin N, p i * Real.cos (θ0 i) ^ 2
  have hgap : 0 < uniformLimitFactor - (uniformLimitAngle / 2 + uniformLimitFactor * S0) := by
    linarith [uniformLimitFactor_fixedPoint]
  set δ : ℝ := uniformLimitFactor - (uniformLimitAngle / 2 + uniformLimitFactor * S0)
  set C : ℝ := |S0| + 1
  have hC_pos : 0 < C := by positivity
  have hlim := tendsto_uniformOptFactor
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨k, hk⟩ := hlim (δ / C) (div_pos hgap hC_pos)
  have hk_bound := hk k le_rfl
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (uniformOptFactor_gt_limit k).1.le)] at hk_bound
  have hdiff_lt : (uniformOptFactor k - uniformLimitFactor) * S0 < δ := by
    have hle1 : (uniformOptFactor k - uniformLimitFactor) * S0 ≤
        (uniformOptFactor k - uniformLimitFactor) * |S0| :=
      mul_le_mul_of_nonneg_left (le_abs_self S0)
        (sub_nonneg.mpr (uniformOptFactor_gt_limit k).1.le)
    have hle2 : (uniformOptFactor k - uniformLimitFactor) * |S0| < (δ / C) * C := by
      have h1' : (uniformOptFactor k - uniformLimitFactor) * |S0| ≤
          (uniformOptFactor k - uniformLimitFactor) * C :=
        mul_le_mul_of_nonneg_left (by linarith)
          (sub_nonneg.mpr (uniformOptFactor_gt_limit k).1.le)
      have h2' := mul_lt_mul_of_pos_right hk_bound hC_pos
      linarith
    have hCC : (δ / C) * C = δ := div_mul_cancel₀ δ hC_pos.ne'
    linarith
  obtain ⟨t', ht'_bounds, _, ht'_eq⟩ := uniform_kStep_uniformInit_achievable hNpos k
  let m : Fin (k + 1) → ℝ := Fin.cons ((uniformLimitAngle / 2) * Real.sqrt N)
    (fun r ↦ (t' r / 2) * Real.sqrt N)
  let θ : Fin (k + 1) → Fin N → ℝ := Fin.cons θ0 (fun r _ ↦ t' r)
  have hm_pos : ∀ j : Fin (k + 1), 0 < m j := by
    intro j
    refine Fin.cases (mul_pos (div_pos hα_pos two_pos) hsN) (fun r ↦ ?_) j
    exact mul_pos (div_pos (ht'_bounds r).1 two_pos) hsN
  have hθ_bounds : ∀ (j : Fin (k + 1)) (i : Fin N), 0 < θ j i ∧ θ j i < Real.pi / 2 :=
    fun j i ↦ Fin.cases (hθ0_bounds i) (fun r ↦ ht'_bounds r) j
  have hfeas : IsFeasibleConfig m θ := by
    rw [isFeasibleConfig_iff]
    intro j
    refine Fin.cases hθ0_norm (fun r ↦ ?_) j
    exact (isFeasibleConfig_iff _ _).mp (isFeasibleConfig_uniform hNpos t') r
  have hE_eval := modExpectedIters_firstStep_tailUniform hNpos hp_sum
    ((uniformLimitAngle / 2) * Real.sqrt N) θ0 t' ht'_eq
  have hfactor_lt : uniformLimitAngle / 2 + uniformOptFactor k * S0 < uniformLimitFactor := by
    have hsplit : uniformLimitAngle / 2 + uniformOptFactor k * S0 =
        (uniformLimitAngle / 2 + uniformLimitFactor * S0) +
          (uniformOptFactor k - uniformLimitFactor) * S0 := by ring
    dsimp [δ] at hdiff_lt
    linarith
  have hlt : modExpectedIters p m (groverFinalIters N) θ < uniformLimitFactor * Real.sqrt N := by
    rw [hE_eval]
    have hlhs : (uniformLimitAngle / 2) * Real.sqrt N +
        uniformOptFactor k * Real.sqrt N * S0 =
        (uniformLimitAngle / 2 + uniformOptFactor k * S0) * Real.sqrt N := by ring
    rw [hlhs]
    exact mul_lt_mul_of_pos_right hfactor_lt hsN
  exact ⟨k + 1, m, θ, Nat.zero_lt_succ k, hm_pos, hθ_bounds, hfeas, hlt⟩

end

end Papers.arxiv_2207_10770
