module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuijiang Tang, "Several improved adaptive
   mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law",
   arXiv:2209.13087, https://arxiv.org/abs/2209.13087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# WENO-JS Scheme: Fluxes, Weights, and Smoothness Indicator Expansions

Formalization of Section 2.1 ("WENO-JS scheme") of Shuijiang Tang, *Several improved adaptive
mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law*
(`arXiv:2209.13087`), built on `PaperLib.NumericalAnalysis.FiniteDifference.Weno5`. Weight
asymptotics and critical-point loss are proved in `WenoJSAsymptotics` and `WenoJSCritical`.

## Main declarations

* `Papers.arxiv_2209_13087.wenoJSSubFlux0`, `wenoJSSubFlux1`, `wenoJSSubFlux2`,
  `wenoJSSubFlux`, `wenoJSSubFlux_eq_weno5FluxCand`: equivalence between the paper's candidate
  interface fluxes and `NumericalAnalysis.weno5FluxCand`.
* `Papers.arxiv_2209_13087.wenoJSWeight`, `wenoJSWeight_def`, `wenoJSWeight_pos`,
  `sum_wenoJSWeight_eq_one`, `wenoJSWeight_lt_one`, `wenoJSWeight_const`,
  `wenoJSWeight_affine`: WENO-JS nonlinear weights as `weno5PowerWeight ε 2`.
* `Papers.arxiv_2209_13087.weno5JSBeta_taylor_zero_isBigO`,
  `weno5JSBeta_taylor_one_isBigO`, `weno5JSBeta_taylor_two_isBigO`,
  `weno5JSBeta_noncrit_isBigO`, `weno5JSBeta_noncrit_ratio_isBigO`,
  `weno5JSBeta_crit_isBigO`, `weno5JSBeta_crit_one_isBigO`: `O(h^6)` Taylor expansions and
  leading-order asymptotics of `weno5JSBeta` at regular and critical points.

## Source correspondence

`template.tex`, Section 2.1 (`114–167`):
* Candidate fluxes and optimal weights: `wenoJSSubFlux0`, `wenoJSSubFlux1`, `wenoJSSubFlux2`,
  `wenoJSSubFlux`, `wenoJSSubFlux_eq_weno5FluxCand`.
* Nonlinear WENO-JS weights and smoothness indicators: `wenoJSWeight` (via
  `NumericalAnalysis.weno5PowerWeight` and `NumericalAnalysis.weno5JSBeta`).
* Smoothness indicator Taylor expansions and leading orders: `weno5JSBeta_taylor_zero_isBigO`,
  `weno5JSBeta_taylor_one_isBigO`, `weno5JSBeta_taylor_two_isBigO`,
  `weno5JSBeta_noncrit_isBigO`, `weno5JSBeta_noncrit_ratio_isBigO`,
  `weno5JSBeta_crit_isBigO`, `weno5JSBeta_crit_one_isBigO`.

## Formalization Notes

See `README.md#formalization-notes` for minor notation slips in the paper's smoothness
indicator leading-order formula (e.g., missing `(Δx)^2` and `f''^2` square in the displayed
branch summary).
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Candidate Interface Fluxes and WENO-JS Nonlinear Weights -/

section WenoJSDef

/-- Candidate third-order interface flux on stencil `S_0 = {j - 2, j - 1, j}` for
`v = ![f_{j-2}, f_{j-1}, f_j, f_{j+1}, f_{j+2}]`. -/
noncomputable def wenoJSSubFlux0 (v : Fin 5 → ℝ) : ℝ :=
  (2 * v 0 - 7 * v 1 + 11 * v 2) / 6

/-- Candidate third-order interface flux on stencil `S_1 = {j - 1, j, j + 1}`. -/
noncomputable def wenoJSSubFlux1 (v : Fin 5 → ℝ) : ℝ :=
  (-v 1 + 5 * v 2 + 2 * v 3) / 6

/-- Candidate third-order interface flux on stencil `S_2 = {j, j + 1, j + 2}`. -/
noncomputable def wenoJSSubFlux2 (v : Fin 5 → ℝ) : ℝ :=
  (2 * v 2 + 5 * v 3 - v 4) / 6

/-- Candidate third-order interface flux `q_k` on stencil `S_k` (`k : Fin 3`). -/
noncomputable def wenoJSSubFlux (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  match k with
  | 0 => wenoJSSubFlux0 v
  | 1 => wenoJSSubFlux1 v
  | 2 => wenoJSSubFlux2 v

theorem wenoJSSubFlux0_def (v : Fin 5 → ℝ) :
    wenoJSSubFlux0 v = (2 * v 0 - 7 * v 1 + 11 * v 2) / 6 := by rfl

theorem wenoJSSubFlux1_def (v : Fin 5 → ℝ) :
    wenoJSSubFlux1 v = (-v 1 + 5 * v 2 + 2 * v 3) / 6 := by rfl

theorem wenoJSSubFlux2_def (v : Fin 5 → ℝ) :
    wenoJSSubFlux2 v = (2 * v 2 + 5 * v 3 - v 4) / 6 := by rfl

theorem wenoJSSubFlux_def (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSSubFlux v k = match k with
      | 0 => wenoJSSubFlux0 v
      | 1 => wenoJSSubFlux1 v
      | 2 => wenoJSSubFlux2 v := by
  fin_cases k <;> rfl

theorem wenoJSSubFlux_zero (v : Fin 5 → ℝ) :
    wenoJSSubFlux v 0 = wenoJSSubFlux0 v := by rfl

theorem wenoJSSubFlux_one (v : Fin 5 → ℝ) :
    wenoJSSubFlux v 1 = wenoJSSubFlux1 v := by rfl

theorem wenoJSSubFlux_two (v : Fin 5 → ℝ) :
    wenoJSSubFlux v 2 = wenoJSSubFlux2 v := by rfl

/-- Exact equivalence between `wenoJSSubFlux` and `NumericalAnalysis.weno5FluxCand`. -/
@[simp] theorem wenoJSSubFlux_eq_weno5FluxCand (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSSubFlux v k = NumericalAnalysis.weno5FluxCand k v := by
  fin_cases k <;> simp [wenoJSSubFlux, wenoJSSubFlux0_def, wenoJSSubFlux1_def,
    wenoJSSubFlux2_def]

/-- Nonlinear WENO-JS weights `ω_k^{JS} = α_k / (α_0 + α_1 + α_2)` with
`α_k = d_k / (ε + β_k)^2`, realized via `NumericalAnalysis.weno5PowerWeight`. -/
noncomputable def wenoJSWeight (ε : ℝ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  NumericalAnalysis.weno5PowerWeight ε 2 (fun j ↦ NumericalAnalysis.weno5JSBeta j v) k

theorem wenoJSWeight_def (ε : ℝ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSWeight ε v k =
      NumericalAnalysis.weno5PowerWeight ε 2 (fun j ↦ NumericalAnalysis.weno5JSBeta j v) k := by
  rfl

/-- Strict positivity of WENO-JS weights for any regularization parameter `ε > 0`. -/
theorem wenoJSWeight_pos {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoJSWeight ε v k :=
  NumericalAnalysis.weno5PowerWeight_pos hε (fun j ↦ NumericalAnalysis.weno5JSBeta_nonneg j v) k

/-- Partition of unity for WENO-JS weights when `ε > 0`. -/
theorem sum_wenoJSWeight_eq_one {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoJSWeight ε v k = 1 :=
  NumericalAnalysis.sum_weno5PowerWeight_eq_one hε
    (fun j ↦ NumericalAnalysis.weno5JSBeta_nonneg j v)

/-- Strict upper bound `wenoJSWeight ε v k < 1` when `ε > 0`. -/
theorem wenoJSWeight_lt_one {ε : ℝ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoJSWeight ε v k < 1 :=
  NumericalAnalysis.weno5PowerWeight_lt_one hε
    (fun j ↦ NumericalAnalysis.weno5JSBeta_nonneg j v) k

/-- On any constant stencil, WENO-JS weights with `ε > 0` recover the ideal linear weights. -/
@[simp] theorem wenoJSWeight_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (k : Fin 3) :
    wenoJSWeight ε (fun _ ↦ c) k = NumericalAnalysis.weno5LinearWeight k :=
  NumericalAnalysis.weno5PowerWeight_of_eq_beta hε le_rfl
    (fun j ↦ NumericalAnalysis.weno5JSBeta_const j c) k

/-- On any affine stencil `j ↦ a + b * j`, all three Jiang–Shu indicators equal `b^2` and
WENO-JS weights recover the ideal linear weights `weno5LinearWeight`. -/
theorem wenoJSWeight_affine {ε : ℝ} (hε : 0 < ε) (a b : ℝ) (k : Fin 3) :
    wenoJSWeight ε (fun j : Fin 5 ↦ a + b * (j : ℝ)) k =
      NumericalAnalysis.weno5LinearWeight k := by
  refine NumericalAnalysis.weno5PowerWeight_of_eq_beta hε (sq_nonneg b) (fun j ↦ ?_) k
  fin_cases j
  · change NumericalAnalysis.weno5JSBeta 0 _ = _
    rw [NumericalAnalysis.weno5JSBeta_zero]; norm_num; ring
  · change NumericalAnalysis.weno5JSBeta 1 _ = _
    rw [NumericalAnalysis.weno5JSBeta_one]; norm_num; ring
  · change NumericalAnalysis.weno5JSBeta 2 _ = _
    rw [NumericalAnalysis.weno5JSBeta_two]; norm_num; ring

end WenoJSDef

/-! ### 2. Smoothness Indicator Taylor Expansions (`ContDiffAt ℝ 6 f x`) -/

section BetaTaylor

private theorem pow_isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg h) hlt.le hmn

private theorem isBigO_sq_of_approx {a p : ℝ → ℝ} {m : ℕ} (hm : m ≤ 6)
    (hp : p =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m))
    (hd : (fun h : ℝ ↦ a h - p h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6)) :
    (fun h : ℝ ↦ a h ^ 2 - p h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ (6 + m)) := by
  have ha : a =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) :=
    ((hd.trans (pow_isBigO_pow_of_le hm)).add hp).congr_left fun h ↦ by ring
  have hsum : (fun h : ℝ ↦ a h + p h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ m) := ha.add hp
  have hprod : (fun h : ℝ ↦ (a h - p h) * (a h + p h)) =O[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (6 + m)) := by
    refine (hd.mul hsum).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)
    simp only [Real.norm_eq_abs, pow_add]
    exact le_rfl
  exact hprod.congr_left fun h ↦ by ring

private noncomputable def taylorPoly1 (f : ℝ → ℝ) (x : ℝ) (c : ℝ) (h : ℝ) : ℝ :=
  f x + c * deriv f x * h + c ^ 2 * (iteratedDeriv 2 f x / 2) * h ^ 2 +
    c ^ 3 * (iteratedDeriv 3 f x / 6) * h ^ 3 +
    c ^ 4 * (iteratedDeriv 4 f x / 24) * h ^ 4 +
    c ^ 5 * (iteratedDeriv 5 f x / 120) * h ^ 5

private theorem shift_sub_taylorPoly1_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) - taylorPoly1 f x c h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  refine (NumericalAnalysis.taylor_shift_isBigO hf c).congr_left fun h ↦ ?_
  simp only [taylorPoly1, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_mul, Nat.cast_one]
  ring

private theorem stencil_d2_zero_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d2 := fun h : ℝ ↦ f (x - 2 * h) - 2 * f (x - h) + f x
    let p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 -
      iteratedDeriv 3 f x * h ^ 3 + (7 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4 -
      (1 / 4 : ℝ) * iteratedDeriv 5 f x * h ^ 5
    (fun h : ℝ ↦ d2 h - p2 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hm2 := shift_sub_taylorPoly1_isBigO hf (-2)
  have hm1 := shift_sub_taylorPoly1_isBigO hf (-1)
  have h0 := shift_sub_taylorPoly1_isBigO hf 0
  refine ((hm2.add (hm1.const_mul_left (-2 : ℝ))).add h0).congr_left fun h ↦ ?_
  simp only [taylorPoly1, show x + (-2 : ℝ) * h = x - 2 * h by ring,
    show x + (-1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring]
  ring

private theorem stencil_d1_zero_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d1 := fun h : ℝ ↦ f (x - 2 * h) - 4 * f (x - h) + 3 * f x
    let p1 := fun h : ℝ ↦ 2 * deriv f x * h - (2 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
      (1 / 2 : ℝ) * iteratedDeriv 4 f x * h ^ 4 - (7 / 30 : ℝ) * iteratedDeriv 5 f x * h ^ 5
    (fun h : ℝ ↦ d1 h - p1 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hm2 := shift_sub_taylorPoly1_isBigO hf (-2)
  have hm1 := shift_sub_taylorPoly1_isBigO hf (-1)
  have h0 := shift_sub_taylorPoly1_isBigO hf 0
  refine ((hm2.add (hm1.const_mul_left (-4 : ℝ))).add (h0.const_mul_left 3)).congr_left
    fun h ↦ ?_
  simp only [taylorPoly1, show x + (-2 : ℝ) * h = x - 2 * h by ring,
    show x + (-1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring]
  ring

private theorem stencil_d2_one_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d2 := fun h : ℝ ↦ f (x - h) - 2 * f x + f (x + h)
    let p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 +
      (1 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4
    (fun h : ℝ ↦ d2 h - p2 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hm1 := shift_sub_taylorPoly1_isBigO hf (-1)
  have h0 := shift_sub_taylorPoly1_isBigO hf 0
  have hp1 := shift_sub_taylorPoly1_isBigO hf 1
  refine ((hm1.add (h0.const_mul_left (-2 : ℝ))).add hp1).congr_left fun h ↦ ?_
  simp only [taylorPoly1, show x + (-1 : ℝ) * h = x - h by ring,
    show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring]
  ring

private theorem stencil_d1_one_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d1 := fun h : ℝ ↦ f (x + h) - f (x - h)
    let p1 := fun h : ℝ ↦ 2 * deriv f x * h + (1 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
      (1 / 60 : ℝ) * iteratedDeriv 5 f x * h ^ 5
    (fun h : ℝ ↦ d1 h - p1 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hp1 := shift_sub_taylorPoly1_isBigO hf 1
  have hm1 := shift_sub_taylorPoly1_isBigO hf (-1)
  refine (hp1.sub hm1).congr_left fun h ↦ ?_
  simp only [taylorPoly1, show x + (1 : ℝ) * h = x + h by ring,
    show x + (-1 : ℝ) * h = x - h by ring]
  ring

private theorem stencil_d2_two_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d2 := fun h : ℝ ↦ f x - 2 * f (x + h) + f (x + 2 * h)
    let p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 +
      iteratedDeriv 3 f x * h ^ 3 + (7 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4 +
      (1 / 4 : ℝ) * iteratedDeriv 5 f x * h ^ 5
    (fun h : ℝ ↦ d2 h - p2 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h0 := shift_sub_taylorPoly1_isBigO hf 0
  have hp1 := shift_sub_taylorPoly1_isBigO hf 1
  have hp2 := shift_sub_taylorPoly1_isBigO hf 2
  refine ((h0.add (hp1.const_mul_left (-2 : ℝ))).add hp2).congr_left fun h ↦ ?_
  simp only [taylorPoly1, show x + (0 : ℝ) * h = x by ring,
    show x + (1 : ℝ) * h = x + h by ring]
  ring

private theorem stencil_d1_two_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    let d1 := fun h : ℝ ↦ 3 * f x - 4 * f (x + h) + f (x + 2 * h)
    let p1 := fun h : ℝ ↦ -2 * deriv f x * h + (2 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
      (1 / 2 : ℝ) * iteratedDeriv 4 f x * h ^ 4 + (7 / 30 : ℝ) * iteratedDeriv 5 f x * h ^ 5
    (fun h : ℝ ↦ d1 h - p1 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h0 := shift_sub_taylorPoly1_isBigO hf 0
  have hp1 := shift_sub_taylorPoly1_isBigO hf 1
  have hp2 := shift_sub_taylorPoly1_isBigO hf 2
  refine (((h0.const_mul_left 3).add (hp1.const_mul_left (-4 : ℝ))).add hp2).congr_left
    fun h ↦ ?_
  simp only [taylorPoly1, show x + (0 : ℝ) * h = x by ring,
    show x + (1 : ℝ) * h = x + h by ring]
  ring

private theorem poly_pow_two_isBigO (c₂ c₃ c₄ c₅ : ℝ) :
    (fun h : ℝ ↦ c₂ * h ^ 2 + c₃ * h ^ 3 + c₄ * h ^ 4 + c₅ * h ^ 5) =O[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  have h2 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left c₂
  have h3 := (pow_isBigO_pow_of_le (m := 2) (n := 3) (by decide)).const_mul_left c₃
  have h4 := (pow_isBigO_pow_of_le (m := 2) (n := 4) (by decide)).const_mul_left c₄
  have h5 := (pow_isBigO_pow_of_le (m := 2) (n := 5) (by decide)).const_mul_left c₅
  exact (((h2.add h3).add h4).add h5).congr_left fun h ↦ by ring

private theorem poly_pow_one_isBigO (c₁ c₃ c₄ c₅ : ℝ) :
    (fun h : ℝ ↦ c₁ * h + c₃ * h ^ 3 + c₄ * h ^ 4 + c₅ * h ^ 5) =O[𝓝 (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 1) := by
  have h1 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 1) (𝓝 0)).const_mul_left c₁
  have h3 := (pow_isBigO_pow_of_le (m := 1) (n := 3) (by decide)).const_mul_left c₃
  have h4 := (pow_isBigO_pow_of_le (m := 1) (n := 4) (by decide)).const_mul_left c₄
  have h5 := (pow_isBigO_pow_of_le (m := 1) (n := 5) (by decide)).const_mul_left c₅
  exact (((h1.add h3).add h4).add h5).congr_left fun h ↦ by simp only [pow_one]

private theorem poly_tail6_isBigO (c₆ c₇ c₈ c₉ c₁₀ : ℝ) :
    (fun h : ℝ ↦ c₆ * h ^ 6 + c₇ * h ^ 7 + c₈ * h ^ 8 + c₉ * h ^ 9 + c₁₀ * h ^ 10)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have h6 := (pow_isBigO_pow_of_le (m := 6) (n := 6) le_rfl).const_mul_left c₆
  have h7 := (pow_isBigO_pow_of_le (m := 6) (n := 7) (by decide)).const_mul_left c₇
  have h8 := (pow_isBigO_pow_of_le (m := 6) (n := 8) (by decide)).const_mul_left c₈
  have h9 := (pow_isBigO_pow_of_le (m := 6) (n := 9) (by decide)).const_mul_left c₉
  have h10 := (pow_isBigO_pow_of_le (m := 6) (n := 10) (by decide)).const_mul_left c₁₀
  exact ((((h6.add h7).add h8).add h9).add h10).congr_left fun h ↦ by ring

private theorem jsBeta_approx6_of_stencil {d2 p2 d1 p1 lead : ℝ → ℝ}
    (hp2 : p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2))
    (hp1 : p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1))
    (hd2 : (fun h : ℝ ↦ d2 h - p2 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6))
    (hd1 : (fun h : ℝ ↦ d1 h - p1 h) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6))
    (htail : (fun h : ℝ ↦ ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) - lead h)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6)) :
    (fun h : ℝ ↦ ((13 / 12 : ℝ) * d2 h ^ 2 + (1 / 4 : ℝ) * d1 h ^ 2) - lead h)
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  have hsq2 : (fun h : ℝ ↦ d2 h ^ 2 - p2 h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) :=
    (isBigO_sq_of_approx (by decide) hp2 hd2).trans (pow_isBigO_pow_of_le (by decide))
  have hsq1 : (fun h : ℝ ↦ d1 h ^ 2 - p1 h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) :=
    (isBigO_sq_of_approx (by decide) hp1 hd1).trans (pow_isBigO_pow_of_le (by decide))
  have hcomb : (fun h : ℝ ↦ ((13 / 12 : ℝ) * d2 h ^ 2 + (1 / 4 : ℝ) * d1 h ^ 2) -
      ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2)) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) :=
    ((hsq2.const_mul_left (13 / 12 : ℝ)).add (hsq1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun h ↦ by ring
  exact (hcomb.add htail).congr_left fun h ↦ by ring

/-- Sixth-order Taylor expansion of the first smoothness indicator `β₀` around `x` for
`ContDiffAt ℝ 6 f x`. -/
theorem weno5JSBeta_taylor_zero_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta 0 (NumericalAnalysis.weno5Stencil f x h) -
          (deriv f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
              (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4 +
            (-(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
              (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  set p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 -
    iteratedDeriv 3 f x * h ^ 3 + (7 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4 -
    (1 / 4 : ℝ) * iteratedDeriv 5 f x * h ^ 5
  set p1 := fun h : ℝ ↦ 2 * deriv f x * h - (2 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
    (1 / 2 : ℝ) * iteratedDeriv 4 f x * h ^ 4 - (7 / 30 : ℝ) * iteratedDeriv 5 f x * h ^ 5
  have hp2 : p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    (poly_pow_two_isBigO (iteratedDeriv 2 f x) (-iteratedDeriv 3 f x)
      ((7 / 12 : ℝ) * iteratedDeriv 4 f x) (-(1 / 4 : ℝ) * iteratedDeriv 5 f x)).congr_left
      fun h ↦ by dsimp only [p2]; ring
  have hp1 : p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) :=
    (poly_pow_one_isBigO (2 * deriv f x) (-(2 / 3 : ℝ) * iteratedDeriv 3 f x)
      ((1 / 2 : ℝ) * iteratedDeriv 4 f x) (-(7 / 30 : ℝ) * iteratedDeriv 5 f x)).congr_left
      fun h ↦ by dsimp only [p1]; ring
  set c6 : ℝ := (13 / 12 : ℝ) * (iteratedDeriv 3 f x ^ 2 +
      (7 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 4 f x) +
    (1 / 4 : ℝ) * (-(14 / 15 : ℝ) * deriv f x * iteratedDeriv 5 f x +
      (4 / 9 : ℝ) * iteratedDeriv 3 f x ^ 2)
  set c7 : ℝ := (13 / 12 : ℝ) * (-(1 / 2 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 5 f x -
      (7 / 6 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x) +
    (1 / 4 : ℝ) * (-(2 / 3 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x)
  set c8 : ℝ := (13 / 12 : ℝ) * ((1 / 2 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 5 f x +
      (49 / 144 : ℝ) * iteratedDeriv 4 f x ^ 2) +
    (1 / 4 : ℝ) * ((14 / 45 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 5 f x +
      (1 / 4 : ℝ) * iteratedDeriv 4 f x ^ 2)
  set c9 : ℝ := (13 / 12 : ℝ) * (-(7 / 24 : ℝ) * iteratedDeriv 4 f x * iteratedDeriv 5 f x) +
    (1 / 4 : ℝ) * (-(7 / 30 : ℝ) * iteratedDeriv 4 f x * iteratedDeriv 5 f x)
  set c10 : ℝ := (13 / 12 : ℝ) * ((1 / 16 : ℝ) * iteratedDeriv 5 f x ^ 2) +
    (1 / 4 : ℝ) * ((49 / 900 : ℝ) * iteratedDeriv 5 f x ^ 2)
  have htail : (fun h : ℝ ↦
      ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
      (deriv f x ^ 2 * h ^ 2 +
        ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
          (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4 +
        (-(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
          (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    refine (poly_tail6_isBigO c6 c7 c8 c9 c10).congr_left fun h ↦ ?_
    simp only [p2, p1, c6, c7, c8, c9, c10]; ring
  refine (jsBeta_approx6_of_stencil hp2 hp1 (stencil_d2_zero_isBigO hf)
    (stencil_d1_zero_isBigO hf) htail).congr_left fun h ↦ ?_
  simp only [NumericalAnalysis.weno5JSBeta_zero, NumericalAnalysis.weno5Stencil_zero,
    NumericalAnalysis.weno5Stencil_one, NumericalAnalysis.weno5Stencil_two]

/-- Sixth-order Taylor expansion of the central smoothness indicator `β₁` around `x` for
`ContDiffAt ℝ 6 f x` (its `h^5` term vanishes). -/
theorem weno5JSBeta_taylor_one_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta 1 (NumericalAnalysis.weno5Stencil f x h) -
          (deriv f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
              (1 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  set p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 +
    (1 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4
  set p1 := fun h : ℝ ↦ 2 * deriv f x * h + (1 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
    (1 / 60 : ℝ) * iteratedDeriv 5 f x * h ^ 5
  have hp2 : p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    (poly_pow_two_isBigO (iteratedDeriv 2 f x) 0 ((1 / 12 : ℝ) * iteratedDeriv 4 f x) 0).congr_left
      fun h ↦ by simp only [p2]; ring
  have hp1 : p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) :=
    (poly_pow_one_isBigO (2 * deriv f x) ((1 / 3 : ℝ) * iteratedDeriv 3 f x) 0
      ((1 / 60 : ℝ) * iteratedDeriv 5 f x)).congr_left fun h ↦ by simp only [p1]; ring
  set c6 : ℝ := (13 / 12 : ℝ) * ((1 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 4 f x) +
    (1 / 4 : ℝ) * ((1 / 15 : ℝ) * deriv f x * iteratedDeriv 5 f x +
      (1 / 9 : ℝ) * iteratedDeriv 3 f x ^ 2)
  set c8 : ℝ := (13 / 12 : ℝ) * ((1 / 144 : ℝ) * iteratedDeriv 4 f x ^ 2) +
    (1 / 4 : ℝ) * ((1 / 90 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 5 f x)
  set c10 : ℝ := (1 / 4 : ℝ) * ((1 / 3600 : ℝ) * iteratedDeriv 5 f x ^ 2)
  have htail : (fun h : ℝ ↦
      ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
      (deriv f x ^ 2 * h ^ 2 +
        ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
          (1 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    refine (poly_tail6_isBigO c6 0 c8 0 c10).congr_left fun h ↦ ?_
    simp only [p2, p1, c6, c8, c10]; ring
  refine (jsBeta_approx6_of_stencil hp2 hp1 (stencil_d2_one_isBigO hf)
    (stencil_d1_one_isBigO hf) htail).congr_left fun h ↦ ?_
  simp only [NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
    NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three]

/-- Sixth-order Taylor expansion of the rightmost smoothness indicator `β₂` around `x` for
`ContDiffAt ℝ 6 f x`. -/
theorem weno5JSBeta_taylor_two_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta 2 (NumericalAnalysis.weno5Stencil f x h) -
          (deriv f x ^ 2 * h ^ 2 +
            ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
              (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4 +
            ((13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
              (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  set p2 := fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2 +
    iteratedDeriv 3 f x * h ^ 3 + (7 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4 +
    (1 / 4 : ℝ) * iteratedDeriv 5 f x * h ^ 5
  set p1 := fun h : ℝ ↦ -2 * deriv f x * h + (2 / 3 : ℝ) * iteratedDeriv 3 f x * h ^ 3 +
    (1 / 2 : ℝ) * iteratedDeriv 4 f x * h ^ 4 + (7 / 30 : ℝ) * iteratedDeriv 5 f x * h ^ 5
  have hp2 : p2 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
    (poly_pow_two_isBigO (iteratedDeriv 2 f x) (iteratedDeriv 3 f x)
      ((7 / 12 : ℝ) * iteratedDeriv 4 f x) ((1 / 4 : ℝ) * iteratedDeriv 5 f x)).congr_left
      fun h ↦ by dsimp only [p2]
  have hp1 : p1 =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 1) :=
    (poly_pow_one_isBigO (-2 * deriv f x) ((2 / 3 : ℝ) * iteratedDeriv 3 f x)
      ((1 / 2 : ℝ) * iteratedDeriv 4 f x) ((7 / 30 : ℝ) * iteratedDeriv 5 f x)).congr_left
      fun h ↦ by dsimp only [p1]
  set c6 : ℝ := (13 / 12 : ℝ) * (iteratedDeriv 3 f x ^ 2 +
      (7 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 4 f x) +
    (1 / 4 : ℝ) * (-(14 / 15 : ℝ) * deriv f x * iteratedDeriv 5 f x +
      (4 / 9 : ℝ) * iteratedDeriv 3 f x ^ 2)
  set c7 : ℝ := (13 / 12 : ℝ) * ((1 / 2 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 5 f x +
      (7 / 6 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x) +
    (1 / 4 : ℝ) * ((2 / 3 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 4 f x)
  set c8 : ℝ := (13 / 12 : ℝ) * ((1 / 2 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 5 f x +
      (49 / 144 : ℝ) * iteratedDeriv 4 f x ^ 2) +
    (1 / 4 : ℝ) * ((14 / 45 : ℝ) * iteratedDeriv 3 f x * iteratedDeriv 5 f x +
      (1 / 4 : ℝ) * iteratedDeriv 4 f x ^ 2)
  set c9 : ℝ := (13 / 12 : ℝ) * ((7 / 24 : ℝ) * iteratedDeriv 4 f x * iteratedDeriv 5 f x) +
    (1 / 4 : ℝ) * ((7 / 30 : ℝ) * iteratedDeriv 4 f x * iteratedDeriv 5 f x)
  set c10 : ℝ := (13 / 12 : ℝ) * ((1 / 16 : ℝ) * iteratedDeriv 5 f x ^ 2) +
    (1 / 4 : ℝ) * ((49 / 900 : ℝ) * iteratedDeriv 5 f x ^ 2)
  have htail : (fun h : ℝ ↦
      ((13 / 12 : ℝ) * p2 h ^ 2 + (1 / 4 : ℝ) * p1 h ^ 2) -
      (deriv f x ^ 2 * h ^ 2 +
        ((13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
          (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x) * h ^ 4 +
        ((13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
          (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x) * h ^ 5))
      =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
    refine (poly_tail6_isBigO c6 c7 c8 c9 c10).congr_left fun h ↦ ?_
    simp only [p2, p1, c6, c7, c8, c9, c10]; ring
  refine (jsBeta_approx6_of_stencil hp2 hp1 (stencil_d2_two_isBigO hf)
    (stencil_d1_two_isBigO hf) htail).congr_left fun h ↦ ?_
  simp only [NumericalAnalysis.weno5JSBeta_two, NumericalAnalysis.weno5Stencil_two,
    NumericalAnalysis.weno5Stencil_three, NumericalAnalysis.weno5Stencil_four]

/-- Away from critical points, every Jiang–Shu smoothness indicator satisfies
`β_k = f'(x)^2 * h^2 + O(h^4)`. -/
theorem weno5JSBeta_noncrit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (k : Fin 3) :
    (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) -
        deriv f x ^ 2 * h ^ 2) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 4) := by
  have h4 := pow_isBigO_pow_of_le (m := 4) (n := 4) le_rfl
  have h5 := pow_isBigO_pow_of_le (m := 4) (n := 5) (by decide)
  have h6 := pow_isBigO_pow_of_le (m := 4) (n := 6) (by decide)
  fin_cases k
  · set c4 := (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
      (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x
    set c5 := -(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x +
      (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x
    refine (((weno5JSBeta_taylor_zero_isBigO hf).trans h6).add
      ((h4.const_mul_left c4).add (h5.const_mul_left c5))).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, c4, c5]; ring
  · set c4 := (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 +
      (1 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x
    refine (((weno5JSBeta_taylor_one_isBigO hf).trans h6).add
      (h4.const_mul_left c4)).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, c4]; ring
  · set c4 := (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 -
      (2 / 3 : ℝ) * deriv f x * iteratedDeriv 3 f x
    set c5 := (13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x -
      (1 / 2 : ℝ) * deriv f x * iteratedDeriv 4 f x
    refine (((weno5JSBeta_taylor_two_isBigO hf).trans h6).add
      ((h4.const_mul_left c4).add (h5.const_mul_left c5))).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, c4, c5]; ring

/-- Relative leading-order asymptotic away from critical points: when `f'(x) ≠ 0`,
`β_k / (f'(x)^2 * h^2) - 1 = O(h^2)` as `h → 0` (`h ≠ 0`), repairing the missing `(Δx)^2` factor
in the paper's displayed summary. -/
theorem weno5JSBeta_noncrit_ratio_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hf' : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦
        NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) /
          (deriv f x ^ 2 * h ^ 2) - 1) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hbeta := (weno5JSBeta_noncrit_isBigO hf k).mono
    (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
  rw [Asymptotics.isBigO_iff] at hbeta ⊢
  obtain ⟨C, hC⟩ := hbeta
  refine ⟨C / deriv f x ^ 2, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne
  have hden_pos : 0 < deriv f x ^ 2 * h ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hf') (sq_pos_of_ne_zero hne')
  have heq : NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) /
        (deriv f x ^ 2 * h ^ 2) - 1 =
      (NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) -
        deriv f x ^ 2 * h ^ 2) / (deriv f x ^ 2 * h ^ 2) := by
    field_simp [hf', hne']
  rw [heq, Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_of_pos hden_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hh
  have h4 : |h| ^ 4 = |h| ^ 2 * |h| ^ 2 := by ring
  rw [abs_pow]
  calc |NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) -
          deriv f x ^ 2 * h ^ 2| / (deriv f x ^ 2 * h ^ 2)
      ≤ (C * |h| ^ 4) / (deriv f x ^ 2 * h ^ 2) :=
        div_le_div_of_nonneg_right hh hden_pos.le
    _ = (C / deriv f x ^ 2) * |h| ^ 2 := by
        rw [h4, ← sq_abs h]; field_simp [hf', hne']

/-- At a critical point `f'(x) = 0`, every Jiang–Shu smoothness indicator satisfies
`β_k = (13/12) * f''(x)^2 * h^4 + O(h^5)`. -/
theorem weno5JSBeta_crit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hcrit : deriv f x = 0) (k : Fin 3) :
    (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta k (NumericalAnalysis.weno5Stencil f x h) -
        (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 * h ^ 4) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 5) := by
  have h5 := pow_isBigO_pow_of_le (m := 5) (n := 5) le_rfl
  have h6 := pow_isBigO_pow_of_le (m := 5) (n := 6) (by decide)
  fin_cases k
  · set c5 := -(13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x
    refine (((weno5JSBeta_taylor_zero_isBigO hf).trans h6).add
      (h5.const_mul_left c5)).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, hcrit, zero_pow (by decide : 2 ≠ 0), zero_mul, c5]; ring
  · refine ((weno5JSBeta_taylor_one_isBigO hf).trans h6).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, hcrit, zero_pow (by decide : 2 ≠ 0), zero_mul]; ring
  · set c5 := (13 / 6 : ℝ) * iteratedDeriv 2 f x * iteratedDeriv 3 f x
    refine (((weno5JSBeta_taylor_two_isBigO hf).trans h6).add
      (h5.const_mul_left c5)).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, hcrit, zero_pow (by decide : 2 ≠ 0), zero_mul, c5]; ring

/-- At a critical point `f'(x) = 0`, the central indicator `β₁` has sharper error `O(h^6)`. -/
theorem weno5JSBeta_crit_one_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hcrit : deriv f x = 0) :
    (fun h : ℝ ↦ NumericalAnalysis.weno5JSBeta 1 (NumericalAnalysis.weno5Stencil f x h) -
        (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 * h ^ 4) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h ^ 6) := by
  refine (weno5JSBeta_taylor_one_isBigO hf).congr_left fun h ↦ ?_
  rw [hcrit]; ring

end BetaTaylor

end Papers.arxiv_2209_13087
