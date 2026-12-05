module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiko Nakata, "Period two solution for a
   class of distributed delay differential equations", arXiv:2207.13615v3 (2025-02-26),
   https://arxiv.org/abs/2207.13615v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13615.Defs
public import Papers.arxiv_2207_13615.JacobiIdentities
public import Papers.arxiv_2207_13615.HamiltonianODE
public import Papers.arxiv_2207_13615.PeriodicDDE
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Pendulum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pendulum Example (`f(x) = r sin x`)

Explicit Special Symmetric Periodic Solutions (SSPS) for the distributed delay differential
equation `x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` (`r > 0`) via the nonlinear pendulum Hamiltonian
system `x' = -y`, `y' = 2 r sin x`, together with the equivalent delay-averaged formulation
`v'(t) = -r sin(∫_{0}^{1} v(t - s) ds)`.

## Main declarations

* Explicit SSPS profile: `Papers.arxiv_2207_13615.pendulumSSPS`,
  `Papers.arxiv_2207_13615.pendulumSSPS_def`, `Papers.arxiv_2207_13615.pendulumSSPS_zero`.
* Pendulum Hamiltonian orbit, explicit Jacobi formula, and uniqueness (Appendix C.1):
  `Papers.arxiv_2207_13615.pendulumAngle_mem_Ioo_pi`,
  `Papers.arxiv_2207_13615.isHamSol_pendulumAngle`,
  `Papers.arxiv_2207_13615.eq_pendulumAngle_of_isHamSol`,
  `Papers.arxiv_2207_13615.appendixC1_pendulum_sol_formula`.
* Existence, range bound, and time-shift classification (Section 5.1):
  `Papers.arxiv_2207_13615.pendulumSSPS_eq_pendulumAngle_shift`,
  `Papers.arxiv_2207_13615.isSSPS_pendulumSSPS`,
  `Papers.arxiv_2207_13615.isSSPS_pendulumSSPS_univ`,
  `Papers.arxiv_2207_13615.isSSPS_sin_mul_mem_Ioo_pi`,
  `Papers.arxiv_2207_13615.eq_shift_pendulumSSPS_of_isSSPS`,
  `Papers.arxiv_2207_13615.eq_shift_pendulumSSPS_of_isSSPS_univ`,
  `Papers.arxiv_2207_13615.exists_isSSPS_sin_mul_iff`,
  `Papers.arxiv_2207_13615.exists_isSSPS_sin_mul_univ_iff`,
  `Papers.arxiv_2207_13615.thm_Ex1`, `Papers.arxiv_2207_13615.thm_Ex1_univ`,
  `Papers.arxiv_2207_13615.thm_Ex1_ddessps`,
  `Papers.arxiv_2207_13615.isDelayAvgSol_sin_mul_symm_iff`,
  `Papers.arxiv_2207_13615.thm_Ex1_delayAvg`,
  `Papers.arxiv_2207_13615.thm_Ex1_nonvacuity`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26):
  - Appendix C.1 (`\label{eq:IC1}`, `main.tex:871-917`):
    `Papers.arxiv_2207_13615.pendulumAngle_mem_Ioo_pi`,
    `Papers.arxiv_2207_13615.isHamSol_pendulumAngle`,
    `Papers.arxiv_2207_13615.eq_pendulumAngle_of_isHamSol`,
    `Papers.arxiv_2207_13615.appendixC1_pendulum_sol_formula`.
  - Section 5.1 (`\label{thm:Ex1}`,
    `main.tex:588-629`):
    `Papers.arxiv_2207_13615.pendulumSSPS`,
    `Papers.arxiv_2207_13615.pendulumSSPS_eq_pendulumAngle_shift`,
    `Papers.arxiv_2207_13615.isSSPS_pendulumSSPS`,
    `Papers.arxiv_2207_13615.isSSPS_pendulumSSPS_univ`,
    `Papers.arxiv_2207_13615.isSSPS_sin_mul_mem_Ioo_pi`,
    `Papers.arxiv_2207_13615.eq_shift_pendulumSSPS_of_isSSPS`,
    `Papers.arxiv_2207_13615.eq_shift_pendulumSSPS_of_isSSPS_univ`,
    `Papers.arxiv_2207_13615.exists_isSSPS_sin_mul_iff`,
    `Papers.arxiv_2207_13615.exists_isSSPS_sin_mul_univ_iff`,
    `Papers.arxiv_2207_13615.thm_Ex1`, `Papers.arxiv_2207_13615.thm_Ex1_univ`,
    `Papers.arxiv_2207_13615.thm_Ex1_ddessps`,
    `Papers.arxiv_2207_13615.isDelayAvgSol_sin_mul_symm_iff`,
    `Papers.arxiv_2207_13615.thm_Ex1_delayAvg`,
    `Papers.arxiv_2207_13615.thm_Ex1_nonvacuity`.

## Formalization notes

* `arXiv:2207.13615v3` (`2025-02-26`) uses the elliptic modulus `k = \sin(x_0 / 2) \in (0, 1)`
  uniformly in `\label{eq:SSPS_sin}`, and `\label{lem:pend}`, and derives
  the pendulum equation from `\ref{eq:Hameq1}` in Appendix C.1. The `(-π, π)` domain for
  condition `(H)` in Section 5.1 (`\label{thm:Ex1}`, complemented on `ℝ` via
  `isSSPS_sin_mul_mem_Ioo_pi` and `thm_Ex1_univ`) and uniqueness up to time translation are
  explicitly formalized.
-/

@[expose] public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Definition and Basic API -/

/-- Explicit SSPS waveform `x(t) = 2 arcsin(k sn(√(2r) t, k))` for the pendulum distributed DDE
with nonlinearity `f(z) = r sin z`. -/
noncomputable def pendulumSSPS (r k t : ℝ) : ℝ :=
  2 * Real.arcsin (k * TauCeti.Real.jacobiSn k (Real.sqrt (2 * r) * t))

/-- Explicit defining formula for `Papers.arxiv_2207_13615.pendulumSSPS`. -/
theorem pendulumSSPS_def (r k t : ℝ) :
    pendulumSSPS r k t =
      2 * Real.arcsin (k * TauCeti.Real.jacobiSn k (Real.sqrt (2 * r) * t)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2207_13615.pendulumSSPS` at `t = 0`:
`pendulumSSPS r k 0 = 0`. -/
@[simp]
theorem pendulumSSPS_zero (r k : ℝ) : pendulumSSPS r k 0 = 0 := by
  simp only [pendulumSSPS_def, mul_zero, TauCeti.Real.jacobiSn_zero, Real.arcsin_zero]

/-! ### 2. Pendulum Hamiltonian Orbit and Uniqueness (Appendix C.1) -/

/-- For an initial amplitude `a ∈ (0, π)`, the nonlinear pendulum angle
`Real.pendulumAngle ω a t` stays strictly inside `(-π, π)` for every `t : ℝ`. -/
theorem pendulumAngle_mem_Ioo_pi (ω : ℝ) {a : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi) :
    ∀ t : ℝ, Real.pendulumAngle ω a t ∈ Set.Ioo (-Real.pi) Real.pi := by
  intro t
  have ha2_pos : 0 < a / 2 := half_pos ha.1
  have ha2_lt : a / 2 < Real.pi / 2 := div_lt_div_of_pos_right ha.2 two_pos
  have hsin_lt : Real.sin (a / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) le_rfl ha2_lt
  have hsin_pos : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_pos_of_lt_pi ha2_pos (by linarith [Real.pi_pos])
  let u : ℝ := Real.sin (a / 2) *
    TauCeti.Real.jacobiSn (Real.sin (a / 2)) (ω * t + TauCeti.Real.legendreK (Real.sin (a / 2)))
  have hsn_abs : |TauCeti.Real.jacobiSn (Real.sin (a / 2))
      (ω * t + TauCeti.Real.legendreK (Real.sin (a / 2)))| ≤ 1 := by
    rw [TauCeti.Real.jacobiSn_def]
    exact Real.abs_sin_le_one _
  have hu_abs : |u| ≤ Real.sin (a / 2) := by
    dsimp only [u]
    rw [abs_mul, abs_of_pos hsin_pos]
    exact mul_le_of_le_one_right hsin_pos.le hsn_abs
  have hu_lt : u < 1 := (abs_le.mp hu_abs).2.trans_lt hsin_lt
  have hu_gt : -1 < u := by linarith [(abs_le.mp hu_abs).1, hsin_lt]
  have h_arcsin_lt : Real.arcsin u < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin hu_gt.le hu_lt le_rfl
  have h_arcsin_gt : -Real.pi / 2 < Real.arcsin u := by
    have hneg : Real.arcsin (-1) = -Real.pi / 2 := by
      rw [Real.arcsin_neg, Real.arcsin_one, neg_div]
    rw [← hneg]
    exact Real.arcsin_lt_arcsin le_rfl hu_gt hu_lt.le
  rw [Real.pendulumAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- For `r > 0` and `a ∈ (0, π)`, the nonlinear pendulum trajectory
`(Real.pendulumAngle √(2r) a, -deriv (Real.pendulumAngle √(2r) a))` solves the Hamiltonian ODE
system for `f(z) = r sin z` on `(-π, π)` with initial value `(a, 0)` and minimal positive period
`4 K(sin(a / 2)) / √(2r)`. -/
theorem isHamSol_pendulumAngle {r a : ℝ} (hr : 0 < r) (ha : a ∈ Set.Ioo 0 Real.pi) :
    let ω : ℝ := Real.sqrt (2 * r)
    let x : ℝ → ℝ := Real.pendulumAngle ω a
    let y : ℝ → ℝ := fun t ↦ -deriv (Real.pendulumAngle ω a) t
    IsHamSol (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x y ∧
      (x 0 = a ∧ y 0 = 0) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p}
        (4 * TauCeti.Real.legendreK (Real.sin (a / 2)) / Real.sqrt (2 * r)) := by
  dsimp only
  set ω : ℝ := Real.sqrt (2 * r)
  set x : ℝ → ℝ := Real.pendulumAngle ω a
  set y : ℝ → ℝ := fun t ↦ -deriv (Real.pendulumAngle ω a) t
  have ha_abs : |a| < Real.pi := abs_lt.mpr ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  have hHam : IsHamSol (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x y := by
    intro t
    refine ⟨pendulumAngle_mem_Ioo_pi ω ha t, ?_, ?_⟩
    · have hd := (Real.hasDerivAt_pendulumAngle ha_abs ω t).differentiableAt.hasDerivAt
      simpa only [y, neg_neg] using hd
    · have hd2 := (Real.hasDerivAt_deriv_pendulumAngle ha_abs ω t).fun_neg
      have hrhs : -(-ω ^ 2 * Real.sin (x t)) = 2 * (r * Real.sin (x t)) := by
        rw [hω_sq]
        ring
      simpa only [x, y, hrhs] using hd2
  have hx₀ : x 0 = a := Real.pendulumAngle_zero ha_abs ω
  have hy₀ : y 0 = 0 := by
    simp only [y, Real.deriv_pendulumAngle_zero ha_abs ω, neg_zero]
  have hx_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic x p}
      (4 * TauCeti.Real.legendreK (Real.sin (a / 2)) / ω) := by
    simpa only [Real.pendulumPeriod_def] using
      Real.isLeast_pendulumPeriod hω_pos ha_abs ha.1.ne'
  have hpair_min : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p}
      (4 * TauCeti.Real.legendreK (Real.sin (a / 2)) / ω) :=
    (isLeast_periodic_pair_iff_fst_of_isHamSol hHam _).mpr hx_min
  exact ⟨hHam, ⟨hx₀, hy₀⟩, hpair_min⟩

/-- Uniqueness of the pendulum Hamiltonian trajectory: for `r > 0` and `a ∈ (0, π)`, any global
solution `(x, y)` of the Hamiltonian ODE system for `f(z) = r sin z` on any domain `D` satisfying
`(x(0), y(0)) = (a, 0)` coincides with `(Real.pendulumAngle √(2r) a, -deriv (...))`. -/
theorem eq_pendulumAngle_of_isHamSol {r a : ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hr : 0 < r) (ha : a ∈ Set.Ioo 0 Real.pi)
    (h : IsHamSol (fun z ↦ r * Real.sin z) D x y) (hx₀ : x 0 = a) (hy₀ : y 0 = 0) :
    x = Real.pendulumAngle (Real.sqrt (2 * r)) a ∧
      y = fun t ↦ -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) a) t := by
  have h_univ : IsHamSol (fun z ↦ r * Real.sin z) Set.univ x y :=
    fun t ↦ ⟨Set.mem_univ _, (h t).2⟩
  obtain ⟨hHam_p, ⟨hx_p, hy_p⟩, -⟩ := isHamSol_pendulumAngle hr ha
  have hHam_p_univ : IsHamSol (fun z ↦ r * Real.sin z) Set.univ
      (Real.pendulumAngle (Real.sqrt (2 * r)) a)
      (fun t ↦ -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) a) t) :=
    fun t ↦ ⟨Set.mem_univ _, (hHam_p t).2⟩
  exact IsHamSol.eq_of_eq_at (locallyLipschitzOn_sin_mul r Set.univ) h_univ hHam_p_univ
    (by rw [hx₀, hx_p]) (by rw [hy₀]; exact hy_p.symm)

/-- Explicit Jacobi elliptic solution formulas, minimal
positive period, and strict `(-π, π)` range bound for any global solution
of the pendulum Hamiltonian ODE system `x' = -y`, `y' = 2 r sin x` (`r > 0`) on any domain `D` with
initial condition `(x(0), y(0)) = (a, 0)` for `a ∈ (0, π)`. -/
theorem appendixC1_pendulum_sol_formula {r a : ℝ} {D : Set ℝ} {x y : ℝ → ℝ}
    (hr : 0 < r) (ha : a ∈ Set.Ioo 0 Real.pi)
    (h : IsHamSol (fun z ↦ r * Real.sin z) D x y)
    (hx₀ : x 0 = a) (hy₀ : y 0 = 0) :
    let k : ℝ := Real.sin (a / 2)
    (∀ t : ℝ,
      x t = 2 * Real.arcsin (k * TauCeti.Real.jacobiSn k
        (Real.sqrt (2 * r) * t + TauCeti.Real.legendreK k))) ∧
      (∀ t : ℝ,
        y t = -2 * Real.sqrt (2 * r) * k * TauCeti.Real.jacobiCn k
          (Real.sqrt (2 * r) * t + TauCeti.Real.legendreK k)) ∧
      IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦ (x t, y t)) p}
        (4 * TauCeti.Real.legendreK k / Real.sqrt (2 * r)) ∧
      (∀ t : ℝ, x t ∈ Set.Ioo (-Real.pi) Real.pi) := by
  dsimp only
  have ha_abs : |a| < Real.pi := abs_lt.mpr ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  obtain ⟨hx_eq, hy_eq⟩ := eq_pendulumAngle_of_isHamSol hr ha h hx₀ hy₀
  obtain ⟨-, -, hper⟩ := isHamSol_pendulumAngle hr ha
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · rw [congrFun hx_eq t, Real.pendulumAngle_def]
  · rw [congrFun hy_eq t, Real.deriv_pendulumAngle ha_abs (Real.sqrt (2 * r))]
    dsimp only
    ring
  · rw [hx_eq, hy_eq]
    exact hper
  · rw [congrFun hx_eq t]
    exact pendulumAngle_mem_Ioo_pi (Real.sqrt (2 * r)) ha t

/-! ### 3. Section 5.1 Classification (`thm:Ex1`) and Delay-Averaged Link (`eq:Ex1`) -/

/-- Relating `Papers.arxiv_2207_13615.pendulumSSPS` to a quarter-period shift of
`Real.pendulumAngle`: for `r > 0` and `k ∈ (0, 1)`, letting `θ₀ := 2 arcsin k`, we have
`θ₀ ∈ (0, π)`, `sin(θ₀ / 2) = k`, and
`pendulumSSPS r k t = Real.pendulumAngle √(2r) θ₀ (t - K(k) / √(2r))`. -/
theorem pendulumSSPS_eq_pendulumAngle_shift {r k : ℝ} (hr : 0 < r) (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let θ₀ : ℝ := 2 * Real.arcsin k
    θ₀ ∈ Set.Ioo 0 Real.pi ∧
      Real.sin (θ₀ / 2) = k ∧
      ∀ t : ℝ, pendulumSSPS r k t =
        Real.pendulumAngle (Real.sqrt (2 * r)) θ₀
          (t - TauCeti.Real.legendreK k / Real.sqrt (2 * r)) := by
  dsimp only
  set θ₀ : ℝ := 2 * Real.arcsin k
  have harc_pos : 0 < Real.arcsin k := by
    rw [← Real.arcsin_zero]
    exact Real.arcsin_lt_arcsin (by norm_num) hk.1 hk.2.le
  have harc_lt : Real.arcsin k < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [hk.1]) hk.2 le_rfl
  have hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsin : Real.sin (θ₀ / 2) = k := by
    dsimp only [θ₀]
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.sin_arcsin (by linarith [hk.1]) hk.2.le
  have hω_ne : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨hθ₀, hsin, fun t ↦ ?_⟩
  rw [pendulumSSPS_def, Real.pendulumAngle_def, hsin]
  have harg : Real.sqrt (2 * r) * (t - TauCeti.Real.legendreK k / Real.sqrt (2 * r)) +
      TauCeti.Real.legendreK k = Real.sqrt (2 * r) * t := by
    rw [mul_sub, mul_div_cancel₀ _ hω_ne, sub_add_cancel]
  rw [harg]

/-- For `r > 0` and `k ∈ (0, 1)` solving `2 K(k) / √(2r) = 1`,
`Papers.arxiv_2207_13615.pendulumSSPS r k` is a Special Symmetric Periodic Solution (SSPS) of
`x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` on `(-π, π)`. -/
theorem isSSPS_pendulumSSPS {r k : ℝ} (hr : 0 < r) (hk : k ∈ Set.Ioo (0 : ℝ) 1)
    (hper : 2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) :
    IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) (pendulumSSPS r k) := by
  obtain ⟨hθ₀, hsin, hshift⟩ := pendulumSSPS_eq_pendulumAngle_shift hr hk
  set θ₀ : ℝ := 2 * Real.arcsin k
  set τ : ℝ := TauCeti.Real.legendreK k / Real.sqrt (2 * r)
  obtain ⟨hHam₀, -, hT₀⟩ := isHamSol_pendulumAngle hr hθ₀
  have hT₂ : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦
      (Real.pendulumAngle (Real.sqrt (2 * r)) θ₀ t,
       -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) θ₀) t)) p} 2 := by
    have hval : 4 * TauCeti.Real.legendreK (Real.sin (θ₀ / 2)) / Real.sqrt (2 * r) = 2 := by
      rw [hsin]
      calc
        4 * TauCeti.Real.legendreK k / Real.sqrt (2 * r)
            = 2 * (2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r)) := by ring
        _ = 2 * 1 := by rw [hper]
        _ = 2 := mul_one 2
    simpa only [hval] using hT₀
  have hHam : IsHamSol (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi)
      (pendulumSSPS r k)
      (fun t ↦ -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) θ₀) (t - τ)) := by
    have hs := hHam₀.shift (-τ)
    simp_rw [← sub_eq_add_neg, ← hshift] at hs
    exact hs
  have hT : IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (fun t ↦
      (pendulumSSPS r k t, -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) θ₀) (t - τ))) p} 2 := by
    have hs := isLeast_periodic_shift hT₂ (-τ)
    simp_rw [← sub_eq_add_neg, ← hshift] at hs
    exact hs
  exact isSSPS_of_isHamSol (oddSignCond_sin_mul_Ioo hr)
    (continuous_const.mul Real.continuous_sin).continuousOn hHam hT

/-- For `r > 0` and `k ∈ (0, 1)` solving `2 K(k) / √(2r) = 1`,
`Papers.arxiv_2207_13615.pendulumSSPS r k` is an SSPS of
`x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` on `ℝ` (`Set.univ`). -/
theorem isSSPS_pendulumSSPS_univ {r k : ℝ} (hr : 0 < r) (hk : k ∈ Set.Ioo (0 : ℝ) 1)
    (hper : 2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) :
    IsSSPS (fun z ↦ r * Real.sin z) Set.univ (pendulumSSPS r k) := by
  have h := isSSPS_pendulumSSPS hr hk hper
  exact ⟨fun t ↦ ⟨Set.mem_univ _, h.isSol.hasDerivAt t⟩, h.isLeast_periodic,
    h.add_sub_one_eq_zero⟩

/-- Range confinement for the pendulum distributed DDE: if `r > 0` and `x` is any global SSPS of
`x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` on `Set.univ`, then `x t ∈ (-π, π)` for all `t : ℝ`. -/
theorem isSSPS_sin_mul_mem_Ioo_pi {r : ℝ} {x : ℝ → ℝ} (hr : 0 < r)
    (hx : IsSSPS (fun z ↦ r * Real.sin z) Set.univ x) :
    ∀ t : ℝ, x t ∈ Set.Ioo (-Real.pi) Real.pi := by
  let y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, r * Real.sin (x (t - s))
  have hg : Continuous (fun s ↦ r * Real.sin (x s)) :=
    continuous_const.mul (Real.continuous_sin.comp hx.continuous)
  have hHam : IsHamSol (fun z ↦ r * Real.sin z) Set.univ x y := by
    intro t
    refine ⟨Set.mem_univ _, hx.isSol.hasDerivAt t, ?_⟩
    have hd1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, r * Real.sin (x s))
        (r * Real.sin (x t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hd2 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..(u - 1), r * Real.sin (x s))
        (r * Real.sin (x (t - 1))) t := by
      have hbase : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, r * Real.sin (x s))
          (r * Real.sin (x (t - 1))) (t - 1) :=
        intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
          (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
      simpa only [Function.comp_def, mul_one] using hbase.comp t ((hasDerivAt_id' t).sub_const 1)
    have hfun : (fun u ↦ (∫ s in (0 : ℝ)..u, r * Real.sin (x s)) -
        ∫ s in (0 : ℝ)..(u - 1), r * Real.sin (x s)) = y := by
      ext u
      rw [intervalIntegral.integral_interval_sub_left
        (hg.intervalIntegrable 0 u) (hg.intervalIntegrable 0 (u - 1))]
      simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left (fun s ↦ r * Real.sin (x s)) u
          (a := (0 : ℝ)) (b := 1)).symm
    have hsub := hd1.fun_sub hd2
    rw [hfun] at hsub
    have hodd : r * Real.sin (x t) - r * Real.sin (x (t - 1)) = 2 * (r * Real.sin (x t)) := by
      rw [hx.sub_one_eq_neg t, Real.sin_neg]
      ring
    simpa only [hodd] using hsub
  have hpot : ∀ u : ℝ, hamPotential (fun z ↦ r * Real.sin z) u =
      2 * r * Real.sin (u / 2) ^ 2 := by
    intro u
    rw [hamPotential_def]
    have hderiv : ∀ ξ ∈ [[(0 : ℝ), u]],
        HasDerivAt (fun z ↦ -r * Real.cos z) (r * Real.sin ξ) ξ := fun ξ _ ↦ by
      have hd := (Real.hasDerivAt_cos ξ).const_mul (-r)
      convert hd using 1
      ring
    have hint : IntervalIntegrable (fun ξ ↦ r * Real.sin ξ) volume 0 u :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.cos_zero]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have harg : 2 * (u / 2) = u := by ring
      have h2 := Real.cos_two_mul' (u / 2)
      rw [harg] at h2
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    rw [hcos]
    ring
  have hE_eq : ∀ t : ℝ, y t ^ 2 + 8 * r * Real.sin (x t / 2) ^ 2 =
      y 0 ^ 2 + 8 * r * Real.sin (x 0 / 2) ^ 2 := by
    intro t
    have hf_cont : ContinuousOn (fun z ↦ r * Real.sin z) Set.univ :=
      (continuous_const.mul Real.continuous_sin).continuousOn
    have hc := hamEnergy_eq_const (f := fun z ↦ r * Real.sin z)
      isOpen_univ convex_univ (Set.mem_univ 0) hf_cont hHam t
    rw [hamEnergy_def, hamEnergy_def, hpot (x t), hpot (x 0)] at hc
    linarith
  have hx2 : x 0 = x 2 := by simpa only [zero_add] using (hx.periodic_two 0).symm
  obtain ⟨t₀, -, ht₀_deriv⟩ := exists_deriv_eq_zero zero_lt_two
    hx.continuous.continuousOn hx2
  have hy₀ : y t₀ = 0 := by
    have hd : deriv x t₀ = -y t₀ := (hHam.hasDerivAt_fst t₀).deriv
    linarith
  set E : ℝ := y 0 ^ 2 + 8 * r * Real.sin (x 0 / 2) ^ 2
  have hEt₀ : E = 8 * r * Real.sin (x t₀ / 2) ^ 2 := by
    have h := hE_eq t₀
    rw [hy₀] at h
    linarith
  have hE_le : E ≤ 8 * r := by
    rw [hEt₀]
    nlinarith [Real.sin_sq_le_one (x t₀ / 2)]
  have hE_lt : E < 8 * r := by
    refine lt_of_le_of_ne hE_le ?_
    intro hEq
    have hsin_sq : Real.sin (x t₀ / 2) ^ 2 = 1 := by
      have : 8 * r * Real.sin (x t₀ / 2) ^ 2 = 8 * r := by linarith
      exact (mul_eq_left₀ (by linarith : 8 * r ≠ 0)).mp this
    have hcos_sq : Real.cos (x t₀ / 2) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (x t₀ / 2)]
    have hcos0 : Real.cos (x t₀ / 2) = 0 := sq_eq_zero_iff.mp hcos_sq
    have hsin0 : Real.sin (x t₀) = 0 := by
      have h2 := Real.sin_two_mul (x t₀ / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h2
      rw [h2, hcos0, mul_zero]
    have hHam_const : IsHamSol (fun z ↦ r * Real.sin z) Set.univ
        (fun _ ↦ x t₀) (fun _ ↦ 0) := by
      intro t
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · simpa only [neg_zero] using hasDerivAt_const t (x t₀)
      · have hzero : 2 * (r * Real.sin (x t₀)) = 0 := by rw [hsin0, mul_zero, mul_zero]
        simpa only [hzero] using hasDerivAt_const t (0 : ℝ)
    obtain ⟨hx_const, -⟩ := IsHamSol.eq_of_eq_at (locallyLipschitzOn_sin_mul r Set.univ)
      hHam hHam_const (t₀ := t₀) rfl hy₀
    rw [hx_const] at hx
    exact not_isLeast_periodic_const (x t₀) 2 zero_lt_two hx.isLeast_periodic
  have hsin_lt_one : ∀ t : ℝ, Real.sin (x t / 2) ^ 2 < 1 := by
    intro t
    have h := hE_eq t
    nlinarith [sq_nonneg (y t)]
  have hne_pi : ∀ t : ℝ, x t ≠ Real.pi ∧ x t ≠ -Real.pi := by
    intro t
    have hlt := hsin_lt_one t
    refine ⟨?_, ?_⟩
    · intro hpi
      rw [hpi, Real.sin_pi_div_two, one_pow] at hlt
      exact lt_irrefl 1 hlt
    · intro hnpi
      rw [hnpi, neg_div, Real.sin_neg, Real.sin_pi_div_two, neg_sq, one_pow] at hlt
      exact lt_irrefl 1 hlt
  have hx1 : x 1 = -x 0 := by
    have h := hx.sub_one_eq_neg 1
    rw [sub_self] at h
    linarith
  obtain ⟨t₁, -, ht₁⟩ : ∃ t₁ ∈ Set.Icc (0 : ℝ) 1, x t₁ = 0 := by
    rcases le_total (x 0) 0 with h0 | h0
    · exact intermediate_value_Icc zero_le_one hx.continuous.continuousOn ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' zero_le_one hx.continuous.continuousOn ⟨by linarith, h0⟩
  intro t
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hmem : -Real.pi ∈ Set.Icc (x t) (x t₁) := by
      rw [ht₁]
      exact ⟨hle, by linarith [Real.pi_pos]⟩
    obtain ⟨s, -, hs⟩ :=
      intermediate_value_uIcc hx.continuous.continuousOn (Icc_subset_uIcc hmem)
    exact (hne_pi s).2 hs
  · by_contra hle
    push Not at hle
    have hmem : Real.pi ∈ Set.Icc (x t₁) (x t) := by
      rw [ht₁]
      exact ⟨Real.pi_pos.le, hle⟩
    obtain ⟨s, -, hs⟩ :=
      intermediate_value_uIcc hx.continuous.continuousOn (Icc_subset_uIcc hmem)
    exact (hne_pi s).1 hs

/-- Necessary parameter threshold and time-shift uniqueness for SSPS of
`x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` on `(-π, π)`: if `r > 0` and `x` is an SSPS on `(-π, π)`,
then `r > π² / 2` and for any `k ∈ (0, 1)` solving `2 K(k) / √(2r) = 1`, `x` is a time shift of
`Papers.arxiv_2207_13615.pendulumSSPS r k`. -/
theorem eq_shift_pendulumSSPS_of_isSSPS {r : ℝ} {x : ℝ → ℝ} (hr : 0 < r)
    (hx : IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x) :
    Real.pi ^ 2 / 2 < r ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 →
        ∃ τ : ℝ, ∀ t : ℝ, x t = pendulumSSPS r k (t + τ) := by
  have hf : OddSignCond (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) :=
    oddSignCond_sin_mul_Ioo hr
  have hf_cont : ContinuousOn (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  obtain ⟨hHam, hT⟩ := isHamSol_of_isSSPS hf hf_cont hx
  set y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, r * Real.sin (x (t - s))
  obtain ⟨t_max, -, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_two⟩ hx.continuous.continuousOn
  have ht_max_global : IsMaxOn x Set.univ t_max := by
    intro t _
    let k : ℤ := ⌊t / 2⌋
    let s : ℝ := t - k * 2
    have hdiv : 0 ≤ t / 2 - k ∧ t / 2 - k < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hxs : x t = x s := (hx.periodic_two.sub_int_mul_eq k).symm
    change x t ≤ x t_max
    rw [hxs]
    exact ht_max hs_mem
  have hy_max : y t_max = 0 := by
    have hderiv0 : deriv x t_max = 0 := (ht_max_global.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hderiv : deriv x t_max = -y t_max := (hHam.hasDerivAt_fst t_max).deriv
    linarith
  set θ_max : ℝ := x t_max
  have hθ_pos : 0 < θ_max := by
    have hle : x (t_max - 1) ≤ x t_max := ht_max_global (Set.mem_univ _)
    rw [hx.sub_one_eq_neg t_max] at hle
    have hnonneg : 0 ≤ θ_max := by linarith
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    have hx_zero : x = fun _ ↦ 0 := funext fun t ↦ by
      have h1 : x t ≤ 0 := h0 ▸ ht_max_global (Set.mem_univ t)
      have h2 : -x t ≤ 0 := by
        rw [← hx.sub_one_eq_neg t]
        exact h0 ▸ ht_max_global (Set.mem_univ (t - 1))
      linarith
    rw [hx_zero] at hx
    exact not_isSSPS_zero (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) hx
  have hθ_mem : θ_max ∈ Set.Ioo 0 Real.pi := ⟨hθ_pos, (hx.mem_domain t_max).2⟩
  have hHam_s : IsHamSol (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi)
      (fun t ↦ x (t + t_max)) (fun t ↦ y (t + t_max)) := hHam.shift t_max
  obtain ⟨hx_pend, hy_pend⟩ := eq_pendulumAngle_of_isHamSol hr hθ_mem hHam_s
    (by simp only [zero_add, θ_max]) (by simpa only [zero_add] using hy_max)
  obtain ⟨-, -, hT_pend⟩ := isHamSol_pendulumAngle hr hθ_mem
  have hT_s : IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t ↦ (x (t + t_max), y (t + t_max))) p} 2 :=
    isLeast_periodic_shift hT t_max
  have hT_s_pend : IsLeast {p : ℝ | 0 < p ∧
      Function.Periodic (fun t ↦
        (Real.pendulumAngle (Real.sqrt (2 * r)) θ_max t,
         -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) θ_max) t)) p} 2 := by
    have hpair : (fun t ↦ (x (t + t_max), y (t + t_max))) = fun t ↦
        (Real.pendulumAngle (Real.sqrt (2 * r)) θ_max t,
         -deriv (Real.pendulumAngle (Real.sqrt (2 * r)) θ_max) t) :=
      funext fun t ↦ Prod.ext (congrFun hx_pend t) (congrFun hy_pend t)
    rwa [← hpair]
  have hT_eq : 4 * TauCeti.Real.legendreK (Real.sin (θ_max / 2)) / Real.sqrt (2 * r) = 2 :=
    hT_pend.unique hT_s_pend
  have hK_eq : 2 * TauCeti.Real.legendreK (Real.sin (θ_max / 2)) / Real.sqrt (2 * r) = 1 := by
    calc
      2 * TauCeti.Real.legendreK (Real.sin (θ_max / 2)) / Real.sqrt (2 * r)
          = (4 * TauCeti.Real.legendreK (Real.sin (θ_max / 2)) / Real.sqrt (2 * r)) / 2 := by ring
      _ = 2 / 2 := by rw [hT_eq]
      _ = 1 := by norm_num
  set k_max : ℝ := Real.sin (θ_max / 2)
  have hsin_pos : 0 < k_max :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_mem.1) (by linarith [hθ_mem.2, Real.pi_pos])
  have hsin_lt : k_max < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hθ_mem.1, Real.pi_pos]) le_rfl (div_lt_div_of_pos_right hθ_mem.2 two_pos)
  have hk_max_mem : k_max ∈ Set.Ioo (0 : ℝ) 1 := ⟨hsin_pos, hsin_lt⟩
  have hK_kmax : 2 * TauCeti.Real.legendreK k_max / Real.sqrt (2 * r) = 1 := hK_eq
  have hrpi : Real.pi ^ 2 / 2 < r :=
    (exists_legendreK_eq_iff hr).mp ⟨k_max, hk_max_mem, hK_kmax⟩
  refine ⟨hrpi, fun k hk heq ↦ ?_⟩
  obtain ⟨k₀, -, hk₀_uniq⟩ := existsUnique_legendreK_eq hrpi
  have hk_eq : k = k_max :=
    (hk₀_uniq k ⟨hk, heq⟩).trans (hk₀_uniq k_max ⟨hk_max_mem, hK_kmax⟩).symm
  obtain ⟨-, -, hshift⟩ := pendulumSSPS_eq_pendulumAngle_shift hr hk
  have hθ₀_eq : 2 * Real.arcsin k = θ_max := by
    rw [hk_eq]
    dsimp only [k_max]
    rw [Real.arcsin_sin (by linarith [hθ_mem.1, Real.pi_pos]) (by linarith [hθ_mem.2])]
    ring
  refine ⟨TauCeti.Real.legendreK k / Real.sqrt (2 * r) - t_max, fun t ↦ ?_⟩
  have hxt : x t = Real.pendulumAngle (Real.sqrt (2 * r)) θ_max (t - t_max) := by
    have ht := congrFun hx_pend (t - t_max)
    simpa only [sub_add_cancel] using ht
  rw [hxt, hshift (t + (TauCeti.Real.legendreK k / Real.sqrt (2 * r) - t_max)), hθ₀_eq]
  have harg : t + (TauCeti.Real.legendreK k / Real.sqrt (2 * r) - t_max) -
      TauCeti.Real.legendreK k / Real.sqrt (2 * r) = t - t_max := by
    ring
  rw [harg]

/-- Global `Set.univ` counterpart of
`Papers.arxiv_2207_13615.eq_shift_pendulumSSPS_of_isSSPS`. -/
theorem eq_shift_pendulumSSPS_of_isSSPS_univ {r : ℝ} {x : ℝ → ℝ} (hr : 0 < r)
    (hx : IsSSPS (fun z ↦ r * Real.sin z) Set.univ x) :
    Real.pi ^ 2 / 2 < r ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 →
        ∃ τ : ℝ, ∀ t : ℝ, x t = pendulumSSPS r k (t + τ) := by
  have hx_Ioo : IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x :=
    ⟨fun t ↦ ⟨isSSPS_sin_mul_mem_Ioo_pi hr hx t, hx.isSol.hasDerivAt t⟩,
      hx.isLeast_periodic, hx.add_sub_one_eq_zero⟩
  exact eq_shift_pendulumSSPS_of_isSSPS hr hx_Ioo

/-- For `r > 0`, the pendulum distributed DDE admits an SSPS on `(-π, π)` if and only if
`r > π² / 2`. -/
theorem exists_isSSPS_sin_mul_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x) ↔
      Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨x, hx⟩
    exact (eq_shift_pendulumSSPS_of_isSSPS hr hx).1
  · intro hrpi
    obtain ⟨k, hk, -⟩ := existsUnique_legendreK_eq hrpi
    exact ⟨pendulumSSPS r k, isSSPS_pendulumSSPS hr hk.1 hk.2⟩

/-- For `r > 0`, the pendulum distributed DDE admits an SSPS on `Set.univ` if and only if
`r > π² / 2`. -/
theorem exists_isSSPS_sin_mul_univ_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) Set.univ x) ↔ Real.pi ^ 2 / 2 < r := by
  constructor
  · rintro ⟨x, hx⟩
    exact (eq_shift_pendulumSSPS_of_isSSPS_univ hr hx).1
  · intro hrpi
    obtain ⟨k, hk, -⟩ := existsUnique_legendreK_eq hrpi
    exact ⟨pendulumSSPS r k, isSSPS_pendulumSSPS_univ hr hk.1 hk.2⟩

/-- Full classification of SSPS for `x'(t) = -∫_{0}^{1} r sin(x(t - s)) ds` (`r > 0`) on
`(-π, π)`: an SSPS exists iff `r > π² / 2`, in which case there is a unique parameter `k ∈ (0, 1)`
solving `2 K(k) / √(2r) = 1`, `Papers.arxiv_2207_13615.pendulumSSPS r k` is an SSPS, and every
SSPS is a time translation of `Papers.arxiv_2207_13615.pendulumSSPS r k`. -/
theorem thm_Ex1 {r : ℝ} (hr : 0 < r) :
    ((∃ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x) ↔
      Real.pi ^ 2 / 2 < r) ∧
      (Real.pi ^ 2 / 2 < r →
        ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧
          2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) ∧
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 →
        IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) (pendulumSSPS r k) ∧
          ∀ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) (Set.Ioo (-Real.pi) Real.pi) x →
            ∃ τ : ℝ, ∀ t : ℝ, x t = pendulumSSPS r k (t + τ)) := by
  refine ⟨exists_isSSPS_sin_mul_iff hr, fun hrpi ↦ existsUnique_legendreK_eq hrpi,
    fun k hk heq ↦ ⟨isSSPS_pendulumSSPS hr hk heq, fun x hx ↦ ?_⟩⟩
  exact (eq_shift_pendulumSSPS_of_isSSPS hr hx).2 k hk heq

/-- Global `Set.univ` counterpart of `Papers.arxiv_2207_13615.thm_Ex1`. -/
theorem thm_Ex1_univ {r : ℝ} (hr : 0 < r) :
    ((∃ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) Set.univ x) ↔ Real.pi ^ 2 / 2 < r) ∧
      (Real.pi ^ 2 / 2 < r →
        ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧
          2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) ∧
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 →
        IsSSPS (fun z ↦ r * Real.sin z) Set.univ (pendulumSSPS r k) ∧
          ∀ x : ℝ → ℝ, IsSSPS (fun z ↦ r * Real.sin z) Set.univ x →
            ∃ τ : ℝ, ∀ t : ℝ, x t = pendulumSSPS r k (t + τ)) := by
  refine ⟨exists_isSSPS_sin_mul_univ_iff hr, fun hrpi ↦ existsUnique_legendreK_eq hrpi,
    fun k hk heq ↦ ⟨isSSPS_pendulumSSPS_univ hr hk heq, fun x hx ↦ ?_⟩⟩
  exact (eq_shift_pendulumSSPS_of_isSSPS_univ hr hx).2 k hk heq

/-- General `(f, g)` SSPS formulation of `Papers.arxiv_2207_13615.thm_Ex1_univ` with
`f(z) = r sin z` and `g = id` via `Papers.arxiv_2207_13615.IsDDESSPS`. -/
theorem thm_Ex1_ddessps {r : ℝ} (hr : 0 < r) :
    ((∃ x : ℝ → ℝ, IsDDESSPS (fun z ↦ r * Real.sin z) id Set.univ x) ↔ Real.pi ^ 2 / 2 < r) ∧
      (Real.pi ^ 2 / 2 < r →
        ∃! k : ℝ, k ∈ Set.Ioo (0 : ℝ) 1 ∧
          2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1) ∧
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * r) = 1 →
        IsDDESSPS (fun z ↦ r * Real.sin z) id Set.univ (pendulumSSPS r k) ∧
          ∀ x : ℝ → ℝ, IsDDESSPS (fun z ↦ r * Real.sin z) id Set.univ x →
            ∃ τ : ℝ, ∀ t : ℝ, x t = pendulumSSPS r k (t + τ)) := by
  simpa only [isDDESSPS_id_iff] using thm_Ex1_univ hr

private lemma hasDerivAt_unit_delay_cont {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s)) (g t - g (t - 1)) t := by
  have hd1 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hd2 : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..(u - 1), g s) (g (t - 1)) t := by
    have hbase : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g (t - 1)) (t - 1) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    simpa only [Function.comp_def, mul_one] using hbase.comp t ((hasDerivAt_id' t).sub_const 1)
  have hfun : (fun u ↦ (∫ s in (0 : ℝ)..u, g s) - ∫ s in (0 : ℝ)..(u - 1), g s) =
      fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s) := by
    ext u
    rw [intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable 0 u) (hg.intervalIntegrable 0 (u - 1))]
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left g u (a := (0 : ℝ)) (b := 1)).symm
  simpa only [hfun] using hd1.fun_sub hd2

/-- Equivalence between `v` solving the delay-averaged equation `(\ref{eq:Ex1})` (`f(z) = r sin z`)
having minimal positive period `2` and `v(t) + v(t - 1) = 0`, and its unit delay average
`x(t) = ∫_{0}^{1} v(t - s) ds` being an SSPS of `(\ref{eq:DDDE})`. -/
theorem isDelayAvgSol_sin_mul_symm_iff {r : ℝ} {v : ℝ → ℝ}
    (hv : IsDelayAvgSol (fun z ↦ r * Real.sin z) Set.univ v) :
    (IsLeast {p : ℝ | 0 < p ∧ Function.Periodic v p} 2 ∧ ∀ t : ℝ, v t + v (t - 1) = 0) ↔
      IsSSPS (fun z ↦ r * Real.sin z) Set.univ (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)) := by
  let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)
  have hper_imp : ∀ p : ℝ, Function.Periodic v p → Function.Periodic x p := by
    intro p hp t
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have harg : t + p - s = (t - s) + p := by ring
    rw [harg, hp (t - s)]
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (v t - v (t - 1)) t :=
    hasDerivAt_unit_delay_cont hv.continuous
  have hper_rev : (∀ t : ℝ, v t + v (t - 1) = 0) →
      ∀ p : ℝ, Function.Periodic x p → Function.Periodic v p := by
    intro hsym p hp t
    have hfun : (fun u ↦ x (u + p)) = x := funext hp
    have hd1 : HasDerivAt x (v (t + p) - v (t + p - 1)) t := by
      simpa only [hfun] using (hx_deriv (t + p)).comp_add_const t p
    have hsub : v (t + p) - v (t + p - 1) = v t - v (t - 1) := hd1.unique (hx_deriv t)
    linarith [hsym (t + p), hsym t]
  constructor
  · rintro ⟨hT, hsym⟩
    refine ⟨isSol_of_isDelayAvgSol (continuous_const.mul Real.continuous_sin).continuousOn hv,
      ⟨⟨zero_lt_two, hper_imp 2 hT.1.2⟩, fun p ⟨hp_pos, hp_per⟩ ↦
        hT.2 ⟨hp_pos, hper_rev hsym p hp_per⟩⟩, fun t ↦ ?_⟩
    have hi1 : IntervalIntegrable (fun s ↦ v (t - s)) volume 0 1 :=
      (hv.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun s ↦ v (t - 1 - s)) volume 0 1 :=
      (hv.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    dsimp only [x]
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hzero : (∫ s in (0 : ℝ)..1, v (t - s) + v (t - 1 - s)) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have harg : t - 1 - s = t - s - 1 := by ring
      rw [harg, hsym (t - s)]
    simpa only [intervalIntegral.integral_zero] using hzero
  · intro hx
    have hsym : ∀ t : ℝ, v t + v (t - 1) = 0 := by
      have hadd_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ v u + v (u - 1)) 0 t := by
        intro t
        have h1 : HasDerivAt v (-(r * Real.sin (x t))) t := hv.hasDerivAt t
        have h2 : HasDerivAt (fun u ↦ v (u - 1)) (-(r * Real.sin (x (t - 1)))) t := by
          simpa only [Function.comp_def, mul_one] using
            (hv.hasDerivAt (t - 1)).comp t ((hasDerivAt_id' t).sub_const 1)
        have hxt : x (t - 1) = -x t := hx.sub_one_eq_neg t
        have hzero : -(r * Real.sin (x t)) + -(r * Real.sin (x (t - 1))) = 0 := by
          rw [hxt, Real.sin_neg]
          ring
        simpa only [hzero] using h1.fun_add h2
      have hconst : ∀ t : ℝ, v t + v (t - 1) = v 0 + v (0 - 1) := fun t ↦
        is_const_of_deriv_eq_zero (fun u ↦ (hadd_deriv u).differentiableAt)
          (fun u ↦ (hadd_deriv u).deriv) t 0
      have hc0 : v 0 + v (0 - 1) = 0 := by
        have hi1 : IntervalIntegrable (fun s ↦ v (0 - s)) volume 0 1 :=
          (hv.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun s ↦ v (0 - 1 - s)) volume 0 1 :=
          (hv.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1
        have hint_eq : (∫ s in (0 : ℝ)..1, v (0 - s) + v (0 - 1 - s)) =
            ∫ _ in (0 : ℝ)..1, (v 0 + v (0 - 1)) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have harg : 0 - 1 - s = (0 - s) - 1 := by ring
          rw [harg, hconst (0 - s)]
        rw [intervalIntegral.integral_add hi1 hi2] at hint_eq
        have hsum0 : (∫ s in (0 : ℝ)..1, v (0 - s)) + ∫ s in (0 : ℝ)..1, v (0 - 1 - s) = 0 :=
          hx.add_sub_one_eq_zero 0
        rw [hsum0, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_eq
        exact hint_eq.symm
      intro t
      rw [hconst t, hc0]
    refine ⟨⟨⟨zero_lt_two, periodic_two_of_add_shift_eq_const hsym⟩,
      fun p ⟨hp_pos, hp_per⟩ ↦ hx.isLeast_periodic.2 ⟨hp_pos, hper_imp p hp_per⟩⟩, hsym⟩

/-- Delay-averaged equivalence (`\label{eq:Ex1}`, Section 5.1 and Appendix B): for `r > 0`, there
exists a global solution `v` of `v'(t) = -r sin(∫_{0}^{1} v(t - s) ds)` whose unit delay average
`x(t) = ∫_{0}^{1} v(t - s) ds` is an SSPS of `(\ref{eq:DDDE})` if and only if `r > π² / 2`. -/
theorem thm_Ex1_delayAvg {r : ℝ} (hr : 0 < r) :
    (∃ v : ℝ → ℝ,
      IsDelayAvgSol (fun z ↦ r * Real.sin z) Set.univ v ∧
        IsSSPS (fun z ↦ r * Real.sin z) Set.univ (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s))) ↔
      Real.pi ^ 2 / 2 < r := by
  have hf_cont : ContinuousOn (fun z ↦ r * Real.sin z) Set.univ :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  constructor
  · rintro ⟨v, hv, hx⟩
    have hx_sol : IsSol (fun z ↦ r * Real.sin z) Set.univ
        (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)) :=
      isSol_of_isDelayAvgSol hf_cont hv
    exact (thm_Ex1_univ hr).1.mp ⟨_, ⟨hx_sol, hx.isLeast_periodic, hx.add_sub_one_eq_zero⟩⟩
  · intro hrpi
    obtain ⟨x, hx⟩ := (thm_Ex1_univ hr).1.mpr hrpi
    obtain ⟨v, hv, -, -, hxv⟩ := exists_isDelayAvgSol_of_isSol hf_cont hx.isSol
    have hfun : (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)) = x := funext fun t ↦ (hxv t).symm
    exact ⟨v, hv, hfun ▸ hx⟩

/-- Joint non-vacuity witness for Section 5.1 at
`r = 10 > π² / 2`: there exist `k ∈ (0, 1)` solving `2 K(k) / √20 = 1` and a global solution `v`
of `v'(t) = -10 sin(∫_{0}^{1} v(t - s) ds)` such that `x := pendulumSSPS 10 k` is an SSPS on
`(-π, π)` and `ℝ`, `v` has minimal positive period `2` with `v(t) + v(t - 1) = 0`, and
`x(t) = ∫_{0}^{1} v(t - s) ds`. -/
theorem thm_Ex1_nonvacuity :
    Real.pi ^ 2 / 2 < (10 : ℝ) ∧
      ∃ k ∈ Set.Ioo (0 : ℝ) 1,
        2 * TauCeti.Real.legendreK k / Real.sqrt (2 * 10) = 1 ∧
          IsSSPS (fun z ↦ (10 : ℝ) * Real.sin z) (Set.Ioo (-Real.pi) Real.pi)
            (pendulumSSPS 10 k) ∧
          IsSSPS (fun z ↦ (10 : ℝ) * Real.sin z) Set.univ (pendulumSSPS 10 k) ∧
          ∃ v : ℝ → ℝ, IsDelayAvgSol (fun z ↦ (10 : ℝ) * Real.sin z) Set.univ v ∧
            IsLeast {p : ℝ | 0 < p ∧ Function.Periodic v p} 2 ∧
            (∀ t : ℝ, v t + v (t - 1) = 0) ∧
            ∀ t : ℝ, pendulumSSPS 10 k t = ∫ s in (0 : ℝ)..1, v (t - s) := by
  have hpi : Real.pi ^ 2 / 2 < (10 : ℝ) := by nlinarith [Real.pi_pos, Real.pi_le_four]
  obtain ⟨k, ⟨hk_mem, hk_eq⟩, -⟩ := (thm_Ex1 (by norm_num : (0 : ℝ) < 10)).2.1 hpi
  have hx_Ioo := ((thm_Ex1 (by norm_num : (0 : ℝ) < 10)).2.2 k hk_mem hk_eq).1
  have hx_univ := ((thm_Ex1_univ (by norm_num : (0 : ℝ) < 10)).2.2 k hk_mem hk_eq).1
  obtain ⟨v, hv, -, -, hxv⟩ := exists_isDelayAvgSol_of_isSol
    (continuous_const.mul Real.continuous_sin).continuousOn hx_univ.isSol
  have hfun : (fun t ↦ ∫ s in (0 : ℝ)..1, v (t - s)) = pendulumSSPS 10 k :=
    funext fun t ↦ (hxv t).symm
  obtain ⟨hv_per, hv_sym⟩ := (isDelayAvgSol_sin_mul_symm_iff hv).mpr (hfun ▸ hx_univ)
  exact ⟨hpi, k, hk_mem, hk_eq, hx_Ioo, hx_univ, v, hv, hv_per, hv_sym, hxv⟩

end Papers.arxiv_2207_13615

end
