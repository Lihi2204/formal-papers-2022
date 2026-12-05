module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # Compiled-Source Discrepancy Analysis for Detection Achievability

This module formalizes a statement discrepancy in the compiled version of Theorem 1
(`thm:detectionachievable`, `3-Results.tex`, lines 17–21) of Zeynep K and Bobak Nazer,
"Detecting Correlated Gaussian Databases" (`arXiv:2206.12011v1`).

In the compiled display, the upper bound on the minimax risk `R(φ_T)` is written with a minimum
`\min_{\gamma \in (0, 4\rho^2)}` over the open interval `(0, 4 \rho^2)`:
`exp(-(d / 2) * g_FA(γ)) + exp(-(d / 2) * g_MD(γ))`.
However, on the concrete parameter choice `n = 1`, `d = 2`, `ρ = 1 / 2` — which satisfies every
standing assumption of the paper (`1 ≤ n`, `1 ≤ d`, `0 < |ρ| < 1`) — the open interval is
`(0, 1)`, the right-hand limit as `γ → 0⁺` equals `7 / 4`, and the objective is strictly
greater than `7 / 4` throughout `(0, 1)`. Consequently, the infimum over `(0, 1)` is `7 / 4`
and is not attained on `(0, 1)`, so `\min_{\gamma \in (0, 4\rho^2)}` should be read as
`\inf_{\gamma \in (0, 4\rho^2)}`.

## Main declarations

- `gFA`, `gMD`, `thm1Objective`: the false-alarm exponent, missed-detection exponent, and sum of
  Chernoff bounds from `3-Results.tex`, lines 17–20.
- `exp_neg_gFA_gt_for_counterexample`, `exp_neg_gMD_gt_for_counterexample`,
  `thm1Objective_gt_seven_fourths`: strict lower bound `7 / 4 < thm1Objective 2 (1 / 2) γ` for
  every `γ ∈ Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)`.
- `tendsto_thm1Objective_nhdsWithin_zero`: right-hand limit at `0⁺` for any `d : ℕ` and
  `|ρ| < 1`.
- `sInf_thm1Objective_counterexample`, `thm1Objective_no_min_on_open_interval`,
  `thm1Objective_not_attains_sInf_on_open_interval`: proof that the infimum over `(0, 1)` is
  `7 / 4` and no minimum exists on `(0, 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2206_12011

/-- False-alarm Chernoff exponent `g_FA(γ)` from K and Nazer (`arXiv:2206.12011v1`). -/
noncomputable def gFA (γ : ℝ) : ℝ :=
  Real.sqrt (1 + γ) - 1 - Real.log ((1 + Real.sqrt (1 + γ)) / 2)

/-- Unfolding equality for `gFA`. -/
@[simp, grind =]
theorem gFA_def :
    gFA = fun γ => Real.sqrt (1 + γ) - 1 - Real.log ((1 + Real.sqrt (1 + γ)) / 2) :=
  rfl

/-- Pointwise evaluation of `gFA`. -/
@[simp, grind =]
theorem gFA_apply (γ : ℝ) :
    gFA γ = Real.sqrt (1 + γ) - 1 - Real.log ((1 + Real.sqrt (1 + γ)) / 2) :=
  rfl

/-- Missed-detection Chernoff exponent `g_MD(γ)` from K and Nazer (`arXiv:2206.12011v1`). -/
noncomputable def gMD (ρ γ : ℝ) : ℝ :=
  (Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ) - Real.sqrt (ρ ^ 2 * γ)) / (1 - ρ ^ 2) - 1 -
    Real.log ((1 - ρ ^ 2 + Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)) / 2)

/-- Unfolding equality for `gMD`. -/
@[simp, grind =]
theorem gMD_def :
    gMD = fun ρ γ =>
      (Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ) - Real.sqrt (ρ ^ 2 * γ)) / (1 - ρ ^ 2) - 1 -
        Real.log ((1 - ρ ^ 2 + Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)) / 2) :=
  rfl

/-- Pointwise evaluation of `gMD`. -/
@[simp, grind =]
theorem gMD_apply (ρ γ : ℝ) :
    gMD ρ γ =
      (Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ) - Real.sqrt (ρ ^ 2 * γ)) / (1 - ρ ^ 2) - 1 -
        Real.log ((1 - ρ ^ 2 + Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)) / 2) :=
  rfl

/-- Objective function minimized over `γ ∈ (0, 4 ρ ^ 2)` in K and Nazer
(`arXiv:2206.12011v1`). -/
noncomputable def thm1Objective (d : ℕ) (ρ γ : ℝ) : ℝ :=
  Real.exp (-(d : ℝ) / 2 * gFA γ) + Real.exp (-(d : ℝ) / 2 * gMD ρ γ)

/-- Unfolding equality for `thm1Objective`. -/
@[simp, grind =]
theorem thm1Objective_def :
    thm1Objective = fun (d : ℕ) (ρ γ : ℝ) =>
      Real.exp (-(d : ℝ) / 2 * gFA γ) + Real.exp (-(d : ℝ) / 2 * gMD ρ γ) :=
  rfl

/-- Pointwise evaluation of `thm1Objective`. -/
@[simp, grind =]
theorem thm1Objective_apply (d : ℕ) (ρ γ : ℝ) :
    thm1Objective d ρ γ =
      Real.exp (-(d : ℝ) / 2 * gFA γ) + Real.exp (-(d : ℝ) / 2 * gMD ρ γ) :=
  rfl

/-- Strict algebraic lower bound on `Real.exp (-gFA γ)` over `γ ∈ (0, 1)`. -/
theorem exp_neg_gFA_gt_for_counterexample {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - γ / 4 < Real.exp (-gFA γ) := by
  rcases hγ with ⟨hγ0, hγ1⟩
  let t : ℝ := Real.sqrt (1 + γ) - 1
  have hsq : Real.sqrt (1 + γ) ^ 2 = 1 + γ := Real.sq_sqrt (by linarith)
  have hgt1 : 1 < Real.sqrt (1 + γ) := by
    have h1 : Real.sqrt (1 : ℝ) < Real.sqrt (1 + γ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rwa [Real.sqrt_one] at h1
  have hlt32 : Real.sqrt (1 + γ) < 3 / 2 := by
    have h94 : Real.sqrt (1 + γ) < Real.sqrt (9 / 4) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hsqrt94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht12 : t < 1 / 2 := by dsimp [t]; linarith
  have ht_sq : t ^ 2 + 2 * t = γ := by dsimp [t]; linarith
  have hlog_pos : 0 < 1 + t / 2 := by linarith
  have hexp_eq : Real.exp (-gFA γ) = Real.exp (-t / 2) ^ 2 * (1 + t / 2) := by
    rw [gFA_apply]
    have h1 : -(Real.sqrt (1 + γ) - 1 - Real.log ((1 + Real.sqrt (1 + γ)) / 2)) =
        (-t / 2 + -t / 2) + Real.log (1 + t / 2) := by
      dsimp [t]
      ring_nf
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log hlog_pos, sq]
  have hexp_ge : (1 - t / 2) ^ 2 * (1 + t / 2) ≤ Real.exp (-gFA γ) := by
    rw [hexp_eq]
    have hlin : 1 - t / 2 ≤ Real.exp (-t / 2) := by
      linarith [Real.add_one_le_exp (-t / 2)]
    have hnonneg : 0 ≤ 1 - t / 2 := by linarith
    gcongr
  have hpoly : 1 - γ / 4 < (1 - t / 2) ^ 2 * (1 + t / 2) := by
    have hdiff : (1 - t / 2) ^ 2 * (1 + t / 2) - (1 - γ / 4) = t ^ 3 / 8 := by
      rw [← ht_sq]
      ring
    have ht3 : 0 < t ^ 3 / 8 := by positivity
    linarith
  linarith

private lemma exp_neg_gMD_ge_sharp {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (6 + 2 * Real.sqrt γ - Real.sqrt (9 + 16 * γ)) *
      (3 + Real.sqrt (9 + 16 * γ)) / 24 ≤ Real.exp (-gMD (1 / 2) γ) := by
  rcases hγ with ⟨hγ0, _⟩
  let s : ℝ := Real.sqrt γ
  let q : ℝ := Real.sqrt (9 + 16 * γ)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hsqrt1 : Real.sqrt ((1 - (1 / 2 : ℝ) ^ 2) ^ 2 + γ) = q / 4 := by
    have hdiv : ((1 - (1 / 2 : ℝ) ^ 2) ^ 2 + γ) = (9 + 16 * γ) / 16 := by ring
    rw [hdiv, Real.sqrt_div (by linarith), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt2 : Real.sqrt ((1 / 2 : ℝ) ^ 2 * γ) = s / 2 := by
    have hdiv : ((1 / 2 : ℝ) ^ 2 * γ) = γ / 4 := by ring
    rw [hdiv, Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have harg_pos : 0 < (3 + q) / 8 := by linarith
  have hexp_eq : Real.exp (-gMD (1 / 2) γ) = Real.exp ((3 + 2 * s - q) / 3) * ((3 + q) / 8) := by
    rw [gMD_apply, hsqrt1, hsqrt2]
    have hlog_arg : (1 - (1 / 2 : ℝ) ^ 2 + q / 4) / 2 = (3 + q) / 8 := by ring
    rw [hlog_arg]
    have h1 : -((q / 4 - s / 2) / (1 - (1 / 2 : ℝ) ^ 2) - 1 - Real.log ((3 + q) / 8)) =
        (3 + 2 * s - q) / 3 + Real.log ((3 + q) / 8) := by
      ring
    rw [h1, Real.exp_add, Real.exp_log harg_pos]
  rw [hexp_eq]
  have hlin : 1 + (3 + 2 * s - q) / 3 ≤ Real.exp ((3 + 2 * s - q) / 3) := by
    linarith [Real.add_one_le_exp ((3 + 2 * s - q) / 3)]
  have hmul : (1 + (3 + 2 * s - q) / 3) * ((3 + q) / 8) ≤
      Real.exp ((3 + 2 * s - q) / 3) * ((3 + q) / 8) := by
    gcongr
  have halg : (1 + (3 + 2 * s - q) / 3) * ((3 + q) / 8) =
      (6 + 2 * s - q) * (3 + q) / 24 := by
    ring
  linarith

/-- Algebraic lower bound on `Real.exp (-gMD (1 / 2) γ)` over `γ ∈ (0, 1)`. -/
theorem exp_neg_gMD_gt_for_counterexample {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    3 / 4 + (3 + 2 * Real.sqrt γ - Real.sqrt (9 + 16 * γ)) *
      (3 + Real.sqrt (9 + 16 * γ)) / 24 ≤ Real.exp (-gMD (1 / 2) γ) := by
  have hsharp := exp_neg_gMD_ge_sharp hγ
  rcases hγ with ⟨hγ0, _⟩
  let s : ℝ := Real.sqrt γ
  let q : ℝ := Real.sqrt (9 + 16 * γ)
  have hq_gt3 : 3 < q := by
    have h9 : Real.sqrt 9 < Real.sqrt (9 + 16 * γ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hdiff : (6 + 2 * s - q) * (3 + q) / 24 -
      (3 / 4 + (3 + 2 * s - q) * (3 + q) / 24) = (q - 3) / 8 := by
    ring
  change 3 / 4 + (3 + 2 * s - q) * (3 + q) / 24 ≤ Real.exp (-gMD (1 / 2) γ)
  change (6 + 2 * s - q) * (3 + q) / 24 ≤ Real.exp (-gMD (1 / 2) γ) at hsharp
  linarith

/-- For `d = 2` and `ρ = 1 / 2`, `thm1Objective 2 (1 / 2) γ` is strictly greater than `7 / 4` on
the entire open interval `(0, 4 * (1 / 2) ^ 2) = (0, 1)`. -/
theorem thm1Objective_gt_seven_fourths
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)) :
    7 / 4 < thm1Objective 2 (1 / 2) γ := by
  have h4 : (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 := by norm_num
  rw [h4] at hγ
  rcases hγ with ⟨hγ0, hγ1⟩
  have hFA := exp_neg_gFA_gt_for_counterexample ⟨hγ0, hγ1⟩
  have hMD := exp_neg_gMD_ge_sharp ⟨hγ0, hγ1⟩
  let s : ℝ := Real.sqrt γ
  let q : ℝ := Real.sqrt (9 + 16 * γ)
  have hs_sq : s ^ 2 = γ := Real.sq_sqrt (by linarith)
  have hq_sq : q ^ 2 = 9 + 16 * γ := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hγ0
  have hs1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by linarith) hγ1
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have hobj_eq : thm1Objective 2 (1 / 2) γ = Real.exp (-gFA γ) + Real.exp (-gMD (1 / 2) γ) := by
    have h2 : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
    rw [thm1Objective_apply, h2, neg_one_mul, neg_one_mul]
  have hMD' : (6 + 2 * s - q) * (3 + q) / 24 ≤ Real.exp (-gMD (1 / 2) γ) := hMD
  have hcalc : (6 + 2 * s - q) * (3 + q) =
      9 + 3 * q + 6 * s + 2 * s * q - 16 * s ^ 2 := by
    have hq_sub : q ^ 2 = 9 + 16 * s ^ 2 := by linarith
    linear_combination -hq_sub
  have hlower : 24 * (thm1Objective 2 (1 / 2) γ - 7 / 4) >
      3 * q + 2 * s * q + 6 * s - 9 - 22 * s ^ 2 := by
    linarith
  have hsq_diff : (q * (3 + 2 * s)) ^ 2 - (9 - 6 * s + 22 * s ^ 2) ^ 2 =
      12 * s * (1 - s) * (18 * (1 - s) ^ 2 + 33 * s * (1 - s) + 50 * s ^ 2) := by
    have hq_sub : q ^ 2 = 9 + 16 * s ^ 2 := by linarith
    calc
      (q * (3 + 2 * s)) ^ 2 - (9 - 6 * s + 22 * s ^ 2) ^ 2
          = q ^ 2 * (3 + 2 * s) ^ 2 - (9 - 6 * s + 22 * s ^ 2) ^ 2 := by ring
      _ = (9 + 16 * s ^ 2) * (3 + 2 * s) ^ 2 - (9 - 6 * s + 22 * s ^ 2) ^ 2 := by rw [hq_sub]
      _ = 12 * s * (1 - s) * (18 * (1 - s) ^ 2 + 33 * s * (1 - s) + 50 * s ^ 2) := by ring
  have hpos_rhs : 0 < 12 * s * (1 - s) *
      (18 * (1 - s) ^ 2 + 33 * s * (1 - s) + 50 * s ^ 2) := by
    have h1ms : 0 < 1 - s := by linarith
    positivity
  have hsq_lt : (9 - 6 * s + 22 * s ^ 2) ^ 2 < (q * (3 + 2 * s)) ^ 2 := by linarith
  have hlin_lt : 9 - 6 * s + 22 * s ^ 2 < q * (3 + 2 * s) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hpoly_pos : 0 < 3 * q + 2 * s * q + 6 * s - 9 - 22 * s ^ 2 := by linarith
  linarith

private lemma thm1Objective_zero (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    thm1Objective d ρ 0 = 1 + (1 - ρ ^ 2) ^ ((d : ℝ) / 2) := by
  rcases abs_lt.mp hρ with ⟨hρ1, hρ2⟩
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - ρ ^ 2 := by linarith
  have hne : 1 - ρ ^ 2 ≠ 0 := by linarith
  have hgFA0 : gFA 0 = 0 := by
    rw [gFA_apply]
    norm_num
  have hgMD0 : gMD ρ 0 = -Real.log (1 - ρ ^ 2) := by
    rw [gMD_apply]
    have hs1 : Real.sqrt ((1 - ρ ^ 2) ^ 2 + 0) = 1 - ρ ^ 2 := by
      rw [add_zero, Real.sqrt_sq (by linarith)]
    have hs2 : Real.sqrt (ρ ^ 2 * 0) = 0 := by
      rw [mul_zero, Real.sqrt_zero]
    have hdiv : (1 - ρ ^ 2 - 0) / (1 - ρ ^ 2) = 1 := by
      rw [sub_zero, div_self hne]
    have hhalf : (1 - ρ ^ 2 + (1 - ρ ^ 2)) / 2 = 1 - ρ ^ 2 := by ring
    rw [hs1, hs2, hdiv, hhalf]
    ring
  rw [thm1Objective_apply, hgFA0, hgMD0, mul_zero, Real.exp_zero]
  have hrpow : (1 - ρ ^ 2) ^ ((d : ℝ) / 2) = Real.exp (-(d : ℝ) / 2 * -Real.log (1 - ρ ^ 2)) := by
    rw [Real.rpow_def_of_pos hpos]
    ring_nf
  rw [hrpow]

/-- Right-hand limit of `thm1Objective d ρ` as `γ → 0⁺` for any `d : ℕ` and `|ρ| < 1`. -/
theorem tendsto_thm1Objective_nhdsWithin_zero (d : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    Filter.Tendsto (fun γ => thm1Objective d ρ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + (1 - ρ ^ 2) ^ ((d : ℝ) / 2))) := by
  rcases abs_lt.mp hρ with ⟨hρ1, hρ2⟩
  have hρ_sq : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - ρ ^ 2 := by linarith
  have hlog1 : ContinuousAt (fun γ : ℝ => Real.log ((1 + Real.sqrt (1 + γ)) / 2)) 0 := by
    refine ContinuousAt.log (by fun_prop) ?_
    norm_num
  have hlog2 : ContinuousAt
      (fun γ : ℝ => Real.log ((1 - ρ ^ 2 + Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)) / 2)) 0 := by
    refine ContinuousAt.log (by fun_prop) ?_
    rw [add_zero, Real.sqrt_sq (by linarith)]
    have hhalf : (1 - ρ ^ 2 + (1 - ρ ^ 2)) / 2 = 1 - ρ ^ 2 := by ring
    rw [hhalf]
    linarith
  have hgFA_cont : ContinuousAt gFA 0 := by
    rw [gFA_def]
    fun_prop (disch := exact hlog1)
  have hgMD_cont : ContinuousAt (gMD ρ) 0 := by
    have hfn : gMD ρ = fun γ =>
        (Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ) - Real.sqrt (ρ ^ 2 * γ)) / (1 - ρ ^ 2) - 1 -
          Real.log ((1 - ρ ^ 2 + Real.sqrt ((1 - ρ ^ 2) ^ 2 + γ)) / 2) := by
      ext γ
      exact gMD_apply ρ γ
    rw [hfn]
    fun_prop (disch := exact hlog2)
  have hobj_cont : ContinuousAt (thm1Objective d ρ) 0 := by
    have hfn : thm1Objective d ρ = fun γ =>
        Real.exp (-(d : ℝ) / 2 * gFA γ) + Real.exp (-(d : ℝ) / 2 * gMD ρ γ) := by
      ext γ
      exact thm1Objective_apply d ρ γ
    rw [hfn]
    fun_prop (disch := first | exact hgFA_cont | exact hgMD_cont)
  rw [← thm1Objective_zero d hρ]
  exact hobj_cont.continuousWithinAt

/-- For `d = 2` and `ρ = 1 / 2`, the infimum of `thm1Objective 2 (1 / 2)` over the open
interval `(0, 4 * (1 / 2) ^ 2)` equals `7 / 4`. -/
theorem sInf_thm1Objective_counterexample :
    sInf ((thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)) = 7 / 4 := by
  set S : Set ℝ := (thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)
  have hnonempty : S.Nonempty :=
    ⟨thm1Objective 2 (1 / 2) (1 / 2), 1 / 2, by norm_num, rfl⟩
  have hlb : ∀ y ∈ S, 7 / 4 ≤ y := by
    rintro y ⟨γ, hγ, rfl⟩
    exact le_of_lt (thm1Objective_gt_seven_fourths hγ)
  have hle : 7 / 4 ≤ sInf S := le_csInf hnonempty hlb
  have hge : sInf S ≤ 7 / 4 := by
    have htend : Filter.Tendsto (fun γ => thm1Objective 2 (1 / 2) γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (7 / 4)) := by
      have hval : (1 : ℝ) + (1 - (1 / 2 : ℝ) ^ 2) ^ (((2 : ℕ) : ℝ) / 2) = 7 / 4 := by norm_num
      rw [← hval]
      exact tendsto_thm1Objective_nhdsWithin_zero 2 (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hmem : Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 by norm_num, ← Set.Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds (by norm_num))
    have hev : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), sInf S ≤ thm1Objective 2 (1 / 2) γ := by
      filter_upwards [hmem] with γ hγ
      exact csInf_le ⟨7 / 4, hlb⟩ ⟨γ, hγ, rfl⟩
    exact ge_of_tendsto htend hev
  linarith

/-- For `d = 2` and `ρ = 1 / 2`, `thm1Objective 2 (1 / 2)` attains no minimum on the open
interval `(0, 4 * (1 / 2) ^ 2)`. -/
theorem thm1Objective_no_min_on_open_interval :
    ¬ ∃ γ ∈ Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2),
      ∀ γ' ∈ Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2),
        thm1Objective 2 (1 / 2) γ ≤ thm1Objective 2 (1 / 2) γ' := by
  rintro ⟨γ, hγ, hmin⟩
  have hnonempty :
      ((thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)).Nonempty :=
    ⟨thm1Objective 2 (1 / 2) γ, γ, hγ, rfl⟩
  have hle_sInf : thm1Objective 2 (1 / 2) γ ≤
      sInf ((thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)) := by
    refine le_csInf hnonempty ?_
    rintro y ⟨γ', hγ', rfl⟩
    exact hmin γ' hγ'
  rw [sInf_thm1Objective_counterexample] at hle_sInf
  have hgt : 7 / 4 < thm1Objective 2 (1 / 2) γ := thm1Objective_gt_seven_fourths hγ
  linarith

/-- For `d = 2` and `ρ = 1 / 2`, no point in `(0, 4 * (1 / 2) ^ 2)` attains the infimum
`sInf ((thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2))`. -/
theorem thm1Objective_not_attains_sInf_on_open_interval :
    ¬ ∃ γ ∈ Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2),
      thm1Objective 2 (1 / 2) γ =
        sInf ((thm1Objective 2 (1 / 2)) '' Set.Ioo (0 : ℝ) (4 * (1 / 2 : ℝ) ^ 2)) := by
  rintro ⟨γ, hγ, heq⟩
  rw [sInf_thm1Objective_counterexample] at heq
  have hgt : 7 / 4 < thm1Objective 2 (1 / 2) γ := thm1Objective_gt_seven_fourths hγ
  linarith

/-- Repaired infimum bound: for any `d : ℕ` and `ρ ≠ 0`, the infimum over `(0, 4 ρ ^ 2)` is
well-defined and bounded above by the objective evaluated at `γ = ρ ^ 2`. -/
theorem sInf_thm1Objective_le_at_sq (d : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    sInf ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) ≤ thm1Objective d ρ (ρ ^ 2) := by
  have hbdd : BddBelow ((thm1Objective d ρ) '' Set.Ioo (0 : ℝ) (4 * ρ ^ 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨γ, _, rfl⟩
    rw [thm1Objective_apply]
    positivity
  have hsq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
  exact csInf_le hbdd ⟨ρ ^ 2, ⟨hsq_pos, by linarith⟩, rfl⟩

end Papers.arxiv_2206_12011

end
