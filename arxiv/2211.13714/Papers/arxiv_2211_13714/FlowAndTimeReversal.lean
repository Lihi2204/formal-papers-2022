module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Mendy, Babacar M. Ndiaye,
   Diaraf Seck, and Idrissa Ly, "The Wade Formula and the oil price fluctuation: An Optimal
   Control Theory approach", arXiv:2211.13714 (2022-11-24), https://arxiv.org/abs/2211.13714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2211_13714.Model

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Reserves Flow, Two-Parameter Propagator, Affine Parameterization, and Time Reversal

Formalizes Sections 3.1 and 3.2 of Pierre Mendy, Babacar M. Ndiaye, Diaraf Seck, and Idrissa Ly,
*The Wade Formula and the oil price fluctuation: An Optimal Control Theory approach*
(`arXiv:2211.13714`, `2022-11-24`):

- The two-parameter non-autonomous reserves propagator `Papers.arxiv_2211_13714.reservesEvolution`
  (via `reservesExplicitSol`), its identity, global groupoid cocycle law for continuous
  coefficients, and exponential initial-condition distance scaling and Lipschitz continuity,
  together with the autonomous constant-rate `Flow ℝ ℝ` (`Papers.arxiv_2211_13714.reservesFlow`)
  and its ODE and Lipschitz flow scaling (Section 3.1).
- The repaired affine initial/terminal condition parameterization
  `Papers.arxiv_2211_13714.affineCondition` on `[t₀, t₀ + h]`, endpoint evaluations, interval
  containment, and affine equivariance under `reservesEvolution` (Sections 3.1–3.2).
- Time reversal `Papers.arxiv_2211_13714.timeReverse` over horizon `T`, invariance of the running
  integral and `m`-th power Wade cost integral, exact equivalence between forward and
  time-reversed reserves ODE solutions and initial/terminal value problems on `[0, T]`,
  explicit time-reversed solution representation, transformation of the constant-rate optimal
  demand formula, reversed-time adjoint dynamics, and global quadratic optimality for `m = 2`
  (Section 3.2).

## Main declarations

- `Papers.arxiv_2211_13714.reservesEvolution`, `Papers.arxiv_2211_13714.reservesEvolution_def`,
  `Papers.arxiv_2211_13714.reservesEvolution_apply`,
  `Papers.arxiv_2211_13714.reservesEvolution_self`,
  `Papers.arxiv_2211_13714.reservesEvolution_cocycle`,
  `Papers.arxiv_2211_13714.reservesEvolution_sub_eq`,
  `Papers.arxiv_2211_13714.reservesEvolution_dist_eq`,
  `Papers.arxiv_2211_13714.lipschitzWith_reservesEvolution`,
  `Papers.arxiv_2211_13714.hasDerivAt_reservesEvolution`.
- `Papers.arxiv_2211_13714.reservesFlow`, `Papers.arxiv_2211_13714.reservesFlow_def`,
  `Papers.arxiv_2211_13714.reservesFlow_apply`,
  `Papers.arxiv_2211_13714.hasDerivAt_reservesFlow`,
  `Papers.arxiv_2211_13714.reservesFlow_dist_eq`,
  `Papers.arxiv_2211_13714.lipschitzWith_reservesFlow`.
- `Papers.arxiv_2211_13714.affineCondition`, `Papers.arxiv_2211_13714.affineCondition_def`,
  `Papers.arxiv_2211_13714.affineCondition_apply`,
  `Papers.arxiv_2211_13714.affineCondition_left`,
  `Papers.arxiv_2211_13714.affineCondition_right`,
  `Papers.arxiv_2211_13714.affineCondition_mem_Icc`,
  `Papers.arxiv_2211_13714.reservesEvolution_affineCondition`,
  `Papers.arxiv_2211_13714.reservesEvolution_affineCondition_mem_Icc`.
- `Papers.arxiv_2211_13714.timeReverse`, `Papers.arxiv_2211_13714.timeReverse_def`,
  `Papers.arxiv_2211_13714.timeReverse_apply`,
  `Papers.arxiv_2211_13714.timeReverse_timeReverse`,
  `Papers.arxiv_2211_13714.reservesFlow_reverse_apply`,
  `Papers.arxiv_2211_13714.integral_timeReverse`,
  `Papers.arxiv_2211_13714.integral_timeReverse_wadeCost`,
  `Papers.arxiv_2211_13714.isReservesSolutionOn_timeReverse_iff`,
  `Papers.arxiv_2211_13714.isReservesSolutionOn_timeReverse_ivp_iff`,
  `Papers.arxiv_2211_13714.isReservesIVPOn_timeReverse_iff`,
  `Papers.arxiv_2211_13714.timeReverse_eq_reservesExplicitSol_Icc`,
  `Papers.arxiv_2211_13714.timeReverse_const_rate_optimal_demand`,
  `Papers.arxiv_2211_13714.hasDerivAt_timeReverse_const_rate_multiplier`,
  `Papers.arxiv_2211_13714.timeReverse_const_rate_wadeCost_le`,
  `Papers.arxiv_2211_13714.exists_timeReverse_const_rate_wadeCost_witness`.

## Source correspondence

- `The_Wade_Formula_and_the_oil_price_fluctuation.tex`:
  - Section 3.1 (lines 141–165): reserves phase-space flow and initial-condition variation.
  - Section 3.2 (lines 167–193): terminal-condition variation via time reversal `t = T - s`.

## Formalization Notes

Two statement discrepancies in Sections 3.1–3.2 are repaired directly here:
1. The source writes `Q_k = Q₀ + (k / (t₀ + h)) * (Q* - Q₀)` (and similarly for `R_T(k)`), which
   misses the left endpoint `Q₀` at `k = t₀` when `t₀ ≠ 0` and `Q* ≠ Q₀`; `affineCondition` uses
   the shifted fraction `(k - t₀) / h`.
2. In Section 3.2, the time-reversed state ODE omits the `-1` chain-rule sign from `t = T - s`,
   writing `dY/ds = -v(T - s) + α Y(s)` instead of `dY/ds = v(T - s) - α(T - s) Y(s)`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2211_13714

/-! ### 1. Reserves Flow and Two-Parameter Propagator (Section 3.1) -/

section ReservesFlow

/-- Two-parameter evolution propagator `(t, t₀, Q) ↦ reservesExplicitSol α v t₀ Q t` for the
world oil reserves ODE `R'(t) = -v(t) + α(t) R(t)` with initial stock `R(t₀) = Q`. -/
noncomputable def reservesEvolution (α v : ℝ → ℝ) (t t₀ Q : ℝ) : ℝ :=
  reservesExplicitSol α v t₀ Q t

/-- Function-level unfolding of `reservesEvolution`. -/
theorem reservesEvolution_def (α v : ℝ → ℝ) :
    reservesEvolution α v = fun t t₀ Q ↦ reservesExplicitSol α v t₀ Q t :=
  rfl

/-- Pointwise evaluation of `reservesEvolution`. -/
@[simp, grind =]
theorem reservesEvolution_apply (α v : ℝ → ℝ) (t t₀ Q : ℝ) :
    reservesEvolution α v t t₀ Q = reservesExplicitSol α v t₀ Q t :=
  rfl

/-- At the initial time `t₀`, `reservesEvolution` returns the initial stock `Q`. -/
theorem reservesEvolution_self (α v : ℝ → ℝ) (t₀ Q : ℝ) :
    reservesEvolution α v t₀ t₀ Q = Q :=
  reservesExplicitSol_self α v t₀ Q

/-- Groupoid cocycle identity for the two-parameter reserves propagator: for globally continuous
`α` and `v`, `reservesEvolution α v t₂ t₁ (reservesEvolution α v t₁ t₀ Q) =
reservesEvolution α v t₂ t₀ Q` for all `t₂, t₁, t₀, Q : ℝ`. -/
theorem reservesEvolution_cocycle {α v : ℝ → ℝ} (hα : Continuous α) (hv : Continuous v)
    (t₂ t₁ t₀ Q : ℝ) :
    reservesEvolution α v t₂ t₁ (reservesEvolution α v t₁ t₀ Q) =
      reservesEvolution α v t₂ t₀ Q := by
  let A : ℝ → ℝ → ℝ := fun a b ↦ ∫ u in a..b, α u
  have hA_int (a b : ℝ) : IntervalIntegrable α volume a b := hα.intervalIntegrable a b
  have hA_add (a b c : ℝ) : A a b + A b c = A a c :=
    intervalIntegral.integral_add_adjacent_intervals (hA_int a b) (hA_int b c)
  have hA_cont (a : ℝ) : Continuous (fun s ↦ A a s) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hα.integral_hasStrictDerivAt a s).hasDerivAt.continuousAt
  have hg_int (a b c : ℝ) :
      IntervalIntegrable (fun s ↦ Real.exp (-A a s) * v s) volume b c :=
    ((Real.continuous_exp.comp (hA_cont a).neg).mul hv).intervalIntegrable b c
  have hexp_split (s : ℝ) :
      Real.exp (-A t₁ s) * v s = Real.exp (A t₀ t₁) * (Real.exp (-A t₀ s) * v s) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    linarith [hA_add t₀ t₁ s]
  have hint_shift :
      ∫ s in t₁..t₂, Real.exp (-A t₁ s) * v s =
        Real.exp (A t₀ t₁) * ∫ s in t₁..t₂, Real.exp (-A t₀ s) * v s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ hexp_split s
  have hint_add :
      (∫ s in t₀..t₁, Real.exp (-A t₀ s) * v s) +
          (∫ s in t₁..t₂, Real.exp (-A t₀ s) * v s) =
        ∫ s in t₀..t₂, Real.exp (-A t₀ s) * v s :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int t₀ t₀ t₁) (hg_int t₀ t₁ t₂)
  have hexp_mul : Real.exp (A t₁ t₂) * Real.exp (A t₀ t₁) = Real.exp (A t₀ t₂) := by
    rw [← Real.exp_add, add_comm, hA_add t₀ t₁ t₂]
  simp only [reservesEvolution_apply, reservesExplicitSol_apply]
  change Real.exp (A t₁ t₂) *
      (Real.exp (A t₀ t₁) * (Q - ∫ s in t₀..t₁, Real.exp (-A t₀ s) * v s) -
        ∫ s in t₁..t₂, Real.exp (-A t₁ s) * v s) =
    Real.exp (A t₀ t₂) * (Q - ∫ s in t₀..t₂, Real.exp (-A t₀ s) * v s)
  rw [hint_shift, ← mul_sub, ← mul_assoc, hexp_mul, ← sub_add_eq_sub_sub, hint_add]

/-- Affine difference formula for `reservesEvolution`: evolving two initial stocks `Q₁` and `Q₂`
from `t₀` to `t` scales their signed difference by `Real.exp (∫ u in t₀..t, α u)`. -/
theorem reservesEvolution_sub_eq (α v : ℝ → ℝ) (t t₀ Q₁ Q₂ : ℝ) :
    reservesEvolution α v t t₀ Q₁ - reservesEvolution α v t t₀ Q₂ =
      Real.exp (∫ u in t₀..t, α u) * (Q₁ - Q₂) := by
  simp only [reservesEvolution_apply, reservesExplicitSol_apply]
  ring

/-- Exact exponential distance scaling for `reservesEvolution`:
`|reservesEvolution α v t t₀ Q₁ - reservesEvolution α v t t₀ Q₂| =
Real.exp (∫ u in t₀..t, α u) * |Q₁ - Q₂|`. -/
theorem reservesEvolution_dist_eq (α v : ℝ → ℝ) (t t₀ Q₁ Q₂ : ℝ) :
    |reservesEvolution α v t t₀ Q₁ - reservesEvolution α v t t₀ Q₂| =
      Real.exp (∫ u in t₀..t, α u) * |Q₁ - Q₂| := by
  rw [reservesEvolution_sub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Lipschitz continuity of the phase-space evolution map `Q ↦ reservesEvolution α v t t₀ Q`
with Lipschitz constant `Real.exp (∫ u in t₀..t, α u)` (Section 3.1). -/
theorem lipschitzWith_reservesEvolution (α v : ℝ → ℝ) (t t₀ : ℝ) :
    LipschitzWith ⟨Real.exp (∫ u in t₀..t, α u), (Real.exp_pos _).le⟩
      (reservesEvolution α v t t₀) :=
  LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, reservesEvolution_dist_eq]
    exact le_rfl

/-- For globally continuous `α` and `v`, `t ↦ reservesEvolution α v t t₀ Q` solves the reserves
ODE `R'(t) = -v(t) + α(t) R(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_reservesEvolution {α v : ℝ → ℝ} (hα : Continuous α) (hv : Continuous v)
    (t₀ Q t : ℝ) :
    HasDerivAt (fun s ↦ reservesEvolution α v s t₀ Q)
      (reservesRHS α v t (reservesEvolution α v t t₀ Q)) t := by
  let A : ℝ → ℝ := fun x ↦ ∫ u in t₀..x, α u
  have hA_deriv (x : ℝ) : HasDerivAt A (α x) x := (hα.integral_hasStrictDerivAt t₀ x).hasDerivAt
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun x ↦ (hA_deriv x).continuousAt
  let g : ℝ → ℝ := fun s ↦ Real.exp (-A s) * v s
  have hg_cont : Continuous g := (Real.continuous_exp.comp hA_cont.neg).mul hv
  have hB_deriv : HasDerivAt (fun x ↦ ∫ s in t₀..x, g s) (g t) t :=
    (hg_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (A x)) (Real.exp (A t) * α t) t := by
    simpa only [mul_comm] using (hA_deriv t).exp
  have hmul := hexp_deriv.mul ((hasDerivAt_const t Q).sub hB_deriv)
  refine hmul.congr_deriv ?_
  have hcancel : Real.exp (A t) * Real.exp (-A t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [reservesRHS_apply, reservesEvolution_apply, reservesExplicitSol_apply, Pi.sub_apply,
    A, g]
  linear_combination -v t * hcancel

private lemma reservesExplicitSol_const_shift (α₀ v₀ t₀ t₁ Q : ℝ) :
    reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) t₀ Q (t₀ + t₁) =
      reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t₁ := by
  rw [reservesExplicitSol_const_rate, reservesExplicitSol_const_rate, add_sub_cancel_left,
    sub_zero]
  have hint :
      ∫ s in t₀..t₀ + t₁, Real.exp (α₀ * (t₀ + t₁ - s)) * v₀ =
        ∫ s in (0 : ℝ)..t₁, Real.exp (α₀ * (t₁ - s)) * v₀ := by
    calc
      ∫ s in t₀..t₀ + t₁, Real.exp (α₀ * (t₀ + t₁ - s)) * v₀
          = ∫ s in 0 + t₀..t₁ + t₀, Real.exp (α₀ * (t₀ + t₁ - s)) * v₀ := by
            simp only [zero_add, add_comm t₀ t₁]
      _ = ∫ s in (0 : ℝ)..t₁, Real.exp (α₀ * (t₀ + t₁ - (s + t₀))) * v₀ :=
            (intervalIntegral.integral_comp_add_right
              (fun s ↦ Real.exp (α₀ * (t₀ + t₁ - s)) * v₀) t₀).symm
      _ = ∫ s in (0 : ℝ)..t₁, Real.exp (α₀ * (t₁ - s)) * v₀ :=
            intervalIntegral.integral_congr fun s _ ↦ by congr 2; ring
  rw [hint]

/-- Autonomous constant-rate reserves flow `Flow ℝ ℝ` induced by `R'(t) = -v₀ + α₀ R(t)`,
mapping `(t, Q)` to `reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t`. -/
noncomputable def reservesFlow (α₀ v₀ : ℝ) : Flow ℝ ℝ where
  toFun t Q := reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t
  cont' := by
    have hcont0 : Continuous (fun t ↦ reservesEvolution (fun _ ↦ α₀) (fun _ ↦ v₀) t 0 0) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_reservesEvolution continuous_const continuous_const 0 0 t).continuousAt
    have heq : Function.uncurry
        (fun t Q ↦ reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t) =
        fun p : ℝ × ℝ ↦ reservesEvolution (fun _ ↦ α₀) (fun _ ↦ v₀) p.1 0 0 +
          Real.exp (α₀ * p.1) * p.2 := by
      ext p
      have hsub := reservesEvolution_sub_eq (fun _ ↦ α₀) (fun _ ↦ v₀) p.1 0 p.2 0
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm _ α₀] at hsub
      change reservesEvolution (fun _ ↦ α₀) (fun _ ↦ v₀) p.1 0 p.2 = _
      linarith
    rw [heq]
    exact (hcont0.comp continuous_fst).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul continuous_snd)
  map_add' t₁ t₂ Q := by
    rw [add_comm t₁ t₂]
    have hcoc := reservesEvolution_cocycle (α := fun _ ↦ α₀) (v := fun _ ↦ v₀)
      continuous_const continuous_const (t₂ + t₁) t₂ 0 Q
    simp only [reservesEvolution_apply] at hcoc
    exact hcoc.symm.trans (reservesExplicitSol_const_shift α₀ v₀ t₂ t₁ _)
  map_zero' Q := reservesExplicitSol_self (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q

/-- Function-level unfolding of `reservesFlow`. -/
theorem reservesFlow_def (α₀ v₀ : ℝ) :
    (reservesFlow α₀ v₀).toFun =
      fun t Q ↦ reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t :=
  rfl

/-- Pointwise evaluation of `reservesFlow`. -/
@[simp, grind =]
theorem reservesFlow_apply (α₀ v₀ t Q : ℝ) :
    reservesFlow α₀ v₀ t Q = reservesExplicitSol (fun _ ↦ α₀) (fun _ ↦ v₀) 0 Q t :=
  rfl

/-- Along every initial stock `Q`, `t ↦ reservesFlow α₀ v₀ t Q` solves the constant-rate reserves
ODE `R'(t) = -v₀ + α₀ R(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_reservesFlow (α₀ v₀ t Q : ℝ) :
    HasDerivAt (fun s ↦ reservesFlow α₀ v₀ s Q) (-v₀ + α₀ * reservesFlow α₀ v₀ t Q) t := by
  simpa only [reservesFlow_apply, ← reservesEvolution_apply, reservesRHS_apply] using
    hasDerivAt_reservesEvolution continuous_const continuous_const 0 Q t

/-- Exact exponential Lipschitz distance scaling for `reservesFlow`:
`|reservesFlow α₀ v₀ t Q₁ - reservesFlow α₀ v₀ t Q₂| = Real.exp (α₀ * t) * |Q₁ - Q₂|`. -/
theorem reservesFlow_dist_eq (α₀ v₀ t Q₁ Q₂ : ℝ) :
    |reservesFlow α₀ v₀ t Q₁ - reservesFlow α₀ v₀ t Q₂| = Real.exp (α₀ * t) * |Q₁ - Q₂| := by
  simpa only [reservesFlow_apply, ← reservesEvolution_apply, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm _ α₀] using
    reservesEvolution_dist_eq (fun _ ↦ α₀) (fun _ ↦ v₀) t 0 Q₁ Q₂

/-- Lipschitz continuity of the autonomous reserves phase-space flow `Q ↦ reservesFlow α₀ v₀ t Q`
with Lipschitz constant `Real.exp (α₀ * t)` (Section 3.1). -/
theorem lipschitzWith_reservesFlow (α₀ v₀ t : ℝ) :
    LipschitzWith ⟨Real.exp (α₀ * t), (Real.exp_pos _).le⟩
      (reservesFlow α₀ v₀ t) :=
  LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, reservesFlow_dist_eq]
    exact le_rfl

end ReservesFlow

/-! ### 2. Repaired Initial/Terminal Affine Parameterization (Sections 3.1 & 3.2) -/

section AffineCondition

/-- Repaired affine condition parameterization on `[t₀, t₀ + h]` interpolating from `Q₀` at
`k = t₀` to `Q_star` at `k = t₀ + h`: `Q₀ + ((k - t₀) / h) * (Q_star - Q₀)`. -/
noncomputable def affineCondition (t₀ h Q₀ Q_star k : ℝ) : ℝ :=
  Q₀ + ((k - t₀) / h) * (Q_star - Q₀)

/-- Function-level unfolding of `affineCondition`. -/
theorem affineCondition_def (t₀ h Q₀ Q_star : ℝ) :
    affineCondition t₀ h Q₀ Q_star = fun k ↦ Q₀ + ((k - t₀) / h) * (Q_star - Q₀) :=
  rfl

/-- Pointwise evaluation of `affineCondition`. -/
@[simp, grind =]
theorem affineCondition_apply (t₀ h Q₀ Q_star k : ℝ) :
    affineCondition t₀ h Q₀ Q_star k = Q₀ + ((k - t₀) / h) * (Q_star - Q₀) :=
  rfl

/-- At the left endpoint `k = t₀`, `affineCondition` evaluates to `Q₀`. -/
theorem affineCondition_left (t₀ h Q₀ Q_star : ℝ) :
    affineCondition t₀ h Q₀ Q_star t₀ = Q₀ := by
  simp only [affineCondition_apply, sub_self, zero_div, zero_mul, add_zero]

/-- For nonzero horizon `h ≠ 0`, at the right endpoint `k = t₀ + h`, `affineCondition` evaluates
to `Q_star`. -/
theorem affineCondition_right {t₀ h : ℝ} (hh : h ≠ 0) (Q₀ Q_star : ℝ) :
    affineCondition t₀ h Q₀ Q_star (t₀ + h) = Q_star := by
  simp only [affineCondition_apply, add_sub_cancel_left, div_self hh, one_mul, add_sub_cancel]

/-- For `0 < h` and `Q₀ ≤ Q_star`, `affineCondition` maps every `k ∈ [t₀, t₀ + h]` into
`[Q₀, Q_star]`. -/
theorem affineCondition_mem_Icc {t₀ h Q₀ Q_star k : ℝ} (hh : 0 < h) (hQ : Q₀ ≤ Q_star)
    (hk : k ∈ Icc t₀ (t₀ + h)) :
    affineCondition t₀ h Q₀ Q_star k ∈ Icc Q₀ Q_star := by
  have h₀ : 0 ≤ (k - t₀) / h := div_nonneg (sub_nonneg.mpr hk.1) hh.le
  have h₁ : (k - t₀) / h ≤ 1 := (div_le_one hh).mpr (by linarith [hk.2])
  have hQ' : 0 ≤ Q_star - Q₀ := sub_nonneg.mpr hQ
  simp only [affineCondition_apply, mem_Icc]
  exact ⟨by linarith [mul_nonneg h₀ hQ'], by nlinarith⟩

/-- Affine equivariance of `reservesEvolution` under `affineCondition`: evolving an affinely
parameterized initial condition equals the affine interpolation of the evolved endpoint states. -/
theorem reservesEvolution_affineCondition (α v : ℝ → ℝ) (t t₀ h Q₀ Q_star k : ℝ) :
    reservesEvolution α v t t₀ (affineCondition t₀ h Q₀ Q_star k) =
      affineCondition t₀ h (reservesEvolution α v t t₀ Q₀)
        (reservesEvolution α v t t₀ Q_star) k := by
  simp only [reservesEvolution_apply, reservesExplicitSol_apply, affineCondition_apply]
  ring

/-- For `0 < h` and `Q₀ ≤ Q_star`, `reservesEvolution` maps `affineCondition t₀ h Q₀ Q_star k`
(`k ∈ [t₀, t₀ + h]`) into the closed interval between the evolved endpoint states. -/
theorem reservesEvolution_affineCondition_mem_Icc (α v : ℝ → ℝ) {t t₀ h Q₀ Q_star k : ℝ}
    (hh : 0 < h) (hQ : Q₀ ≤ Q_star) (hk : k ∈ Icc t₀ (t₀ + h)) :
    reservesEvolution α v t t₀ (affineCondition t₀ h Q₀ Q_star k) ∈
      Icc (reservesEvolution α v t t₀ Q₀) (reservesEvolution α v t t₀ Q_star) := by
  rw [reservesEvolution_affineCondition]
  refine affineCondition_mem_Icc hh ?_ hk
  have hsub := reservesEvolution_sub_eq α v t t₀ Q_star Q₀
  have hpos : 0 ≤ Real.exp (∫ u in t₀..t, α u) * (Q_star - Q₀) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hQ)
  linarith

end AffineCondition

/-! ### 3. Time Reversal of Reserves ODE and Optimal Control Cost (Section 3.2) -/

section TimeReversal

/-- Time reversal of `f : ℝ → ℝ` over horizon `T`: `(timeReverse T f) s = f (T - s)`. -/
def timeReverse (T : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  f (T - s)

/-- Function-level unfolding of `timeReverse`. -/
theorem timeReverse_def (T : ℝ) (f : ℝ → ℝ) :
    timeReverse T f = fun s ↦ f (T - s) :=
  rfl

/-- Pointwise evaluation of `timeReverse`. -/
@[simp, grind =]
theorem timeReverse_apply (T : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    timeReverse T f s = f (T - s) :=
  rfl

/-- Time reversal over horizon `T` is an involution on functions `ℝ → ℝ`. -/
@[simp]
theorem timeReverse_timeReverse (T : ℝ) (f : ℝ → ℝ) :
    timeReverse T (timeReverse T f) = f := by
  ext s
  simp only [timeReverse_apply, sub_sub_cancel]

/-- Link between Mathlib's `Flow.reverse` and `timeReverse` for the autonomous constant-rate
reserves flow: `(reservesFlow α₀ v₀).reverse s (reservesFlow α₀ v₀ T Q) =
timeReverse T (fun t ↦ reservesFlow α₀ v₀ t Q) s`. -/
theorem reservesFlow_reverse_apply (α₀ v₀ T Q s : ℝ) :
    (reservesFlow α₀ v₀).reverse s (reservesFlow α₀ v₀ T Q) =
      timeReverse T (fun t ↦ reservesFlow α₀ v₀ t Q) s := by
  rw [Flow.reverse_apply, ← Flow.map_add, neg_add_eq_sub, timeReverse_apply]

/-- Interval integral invariance under time reversal on `0..T`. -/
theorem integral_timeReverse (T : ℝ) (f : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..T, timeReverse T f s = ∫ t in (0 : ℝ)..T, f t := by
  simp only [timeReverse_apply, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- Invariance of the `m`-th power Wade super-profit/super-cost integral under time reversal on
`0..T`. -/
theorem integral_timeReverse_wadeCost (T : ℝ) (P₀ p a : ℝ → ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..T,
        (wadeSuperProfit (timeReverse T P₀) (timeReverse T p) (timeReverse T a) s) ^ m =
      ∫ t in (0 : ℝ)..T, (wadeSuperProfit P₀ p a t) ^ m := by
  simpa only [timeReverse_apply, wadeSuperProfit_apply] using
    integral_timeReverse T (fun t ↦ (wadeSuperProfit P₀ p a t) ^ m)

private lemma hasDerivWithinAt_timeReverse_Icc {f f' : ℝ → ℝ} {T s : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (timeReverse T f) (-f' (T - s)) (Icc 0 T) s := by
  have hmaps : MapsTo (fun x : ℝ ↦ T - x) (Icc 0 T) (Icc 0 T) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self T hx.1⟩
  have hsub : HasDerivWithinAt (fun x : ℝ ↦ T - x) (-1) (Icc 0 T) s :=
    ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt
  have hcomp := (hf (T - s) (hmaps hs)).comp s hsub hmaps
  exact hcomp.congr_deriv (by ring)

/-- Equivalence between the forward reserves ODE on `[0, T]` and its time-reversed ODE for
`Y := timeReverse T R` (`dY/ds = v(T - s) - α(T - s) Y(s)`). -/
theorem isReservesSolutionOn_timeReverse_iff {α v R : ℝ → ℝ} {T : ℝ} :
    IsReservesSolutionOn α v R (Icc 0 T) ↔
      ∀ s ∈ Icc 0 T, HasDerivWithinAt (timeReverse T R)
        (timeReverse T v s - timeReverse T α s * timeReverse T R s) (Icc 0 T) s := by
  constructor
  · intro hR s hs
    have hR' : ∀ t ∈ Icc 0 T, HasDerivWithinAt R (-v t + α t * R t) (Icc 0 T) t :=
      fun t ht ↦ by simpa only [reservesRHS_apply] using (isReservesSolutionOn_iff.mp hR) t ht
    refine (hasDerivWithinAt_timeReverse_Icc hR' hs).congr_deriv ?_
    simp only [timeReverse_apply]
    ring
  · intro hY
    rw [isReservesSolutionOn_iff]
    intro t ht
    have hcomp := hasDerivWithinAt_timeReverse_Icc hY ht
    rw [timeReverse_timeReverse] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [reservesRHS_apply, timeReverse_apply, sub_sub_cancel]
    ring

/-- Initial/terminal value problem equivalence under time reversal on `[0, T]`, linking the
terminal condition `R T = R_T` with the initial condition `timeReverse T R 0 = R_T`. -/
theorem isReservesSolutionOn_timeReverse_ivp_iff {α v R : ℝ → ℝ} {T R_T : ℝ} :
    (IsReservesSolutionOn α v R (Icc 0 T) ∧ R T = R_T) ↔
      (∀ s ∈ Icc 0 T, HasDerivWithinAt (timeReverse T R)
        (timeReverse T v s - timeReverse T α s * timeReverse T R s) (Icc 0 T) s) ∧
        timeReverse T R 0 = R_T := by
  simp only [isReservesSolutionOn_timeReverse_iff, timeReverse_apply, sub_zero]

/-- Reformulation of the time-reversed reserves IVP (`R` solving `IsReservesSolutionOn α v R`
on `[0, T]` with `R T = R_T`) as a standard reserves IVP for `timeReverse T R` with negated
reversed coefficients `(-timeReverse T α, -timeReverse T v)` and initial condition `R_T`. -/
theorem isReservesIVPOn_timeReverse_iff {α v R : ℝ → ℝ} {T R_T : ℝ} :
    (IsReservesSolutionOn α v R (Icc 0 T) ∧ R T = R_T) ↔
      IsReservesIVPOn (-timeReverse T α) (-timeReverse T v) (timeReverse T R) (Icc 0 T) 0 R_T := by
  rw [isReservesSolutionOn_timeReverse_ivp_iff, isReservesIVPOn_iff, isReservesSolutionOn_iff]
  refine and_congr ?_ Iff.rfl
  refine forall₂_congr fun s _ ↦ ?_
  simp only [reservesRHS_apply, Pi.neg_apply, neg_neg]
  rw [show -timeReverse T α s * timeReverse T R s = -(timeReverse T α s * timeReverse T R s) by
    ring, sub_eq_add_neg]

/-- Explicit integrating-factor formula on `[0, T]` (`0 ≤ T`) for the time-reversed trajectory
`timeReverse T R` when `α` and `v` are continuous on `[0, T]` and `R T = R_T`. -/
theorem timeReverse_eq_reservesExplicitSol_Icc {α v R : ℝ → ℝ} {T R_T : ℝ} (hT : 0 ≤ T)
    (hα : ContinuousOn α (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hR : IsReservesSolutionOn α v R (Icc 0 T)) (hRT : R T = R_T) :
    ∀ s ∈ Icc 0 T,
      timeReverse T R s =
        reservesExplicitSol (-timeReverse T α) (-timeReverse T v) 0 R_T s := by
  have hmaps : MapsTo (fun x : ℝ ↦ T - x) (Icc 0 T) (Icc 0 T) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self T hx.1⟩
  have hsub_cont : ContinuousOn (fun x : ℝ ↦ T - x) (Icc 0 T) :=
    (continuous_const.sub continuous_id).continuousOn
  have hα_rev : ContinuousOn (-timeReverse T α) (Icc 0 T) :=
    (hα.comp hsub_cont hmaps).neg
  have hv_rev : ContinuousOn (-timeReverse T v) (Icc 0 T) :=
    (hv.comp hsub_cont hmaps).neg
  have hivp := isReservesIVPOn_timeReverse_iff.mp ⟨hR, hRT⟩
  exact reserves_eq_reservesExplicitSol_Icc hT hα_rev hv_rev hivp

/-- Under time reversal `t = T - s` on horizon `T`, the constant-rate Section 3 optimal demand
`a*(t) = c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2)` transforms into
`(c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) /
(2 * (timeReverse T p s - wadeWinWinPrice) ^ 2)`. -/
theorem timeReverse_const_rate_optimal_demand (α₀ c₀ T : ℝ) (p : ℝ → ℝ) (s : ℝ) :
    timeReverse T (fun t ↦ c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2)) s =
      (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) /
        (2 * (timeReverse T p s - wadeWinWinPrice) ^ 2) := by
  simp only [timeReverse_apply]
  rw [show -α₀ * (T - s) = -α₀ * T + α₀ * s by ring, Real.exp_add]
  ring

/-- The reversed-time Pontryagin multiplier
`μ(s) = -(c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s)` satisfies the reversed-time adjoint
ODE `μ'(s) = α₀ * μ(s)` everywhere on `ℝ`. -/
theorem hasDerivAt_timeReverse_const_rate_multiplier (α₀ c₀ T s : ℝ) :
    HasDerivAt (fun x ↦ -(c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * x))
      (α₀ * (-(c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s))) s := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (α₀ * x)) (Real.exp (α₀ * s) * α₀) s := by
    simpa only [id_eq, mul_comm, mul_one] using ((hasDerivAt_id s).const_mul α₀).exp
  exact (hexp.const_mul (-(c₀ * Real.exp (-α₀ * T)))).congr_deriv (by ring)

/-- Global quadratic optimality in reversed time (`m = 2`) on `[0, T]` (`0 ≤ T`): for constant
rate `α₀` and price trajectory `p` avoiding `wadeWinWinPrice = 29` on `[0, T]`, the reversed
Section 3 optimal demand `a_star s = timeReverse T a* s` minimizes the reversed Wade cost integral
`∫ s in 0..T, (wadeSuperProfit (fun _ ↦ wadeWinWinPrice) (timeReverse T p) a s) ^ 2` among all
continuous demands `a` steering `Y(0) = R_T` to `Y(T) = Q` along the reversed reserves ODE. -/
theorem timeReverse_const_rate_wadeCost_le {α₀ c₀ T Q R_T : ℝ} (hT : 0 ≤ T)
    {p w Y_star a Y : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 T))
    (hp_ne : ∀ s ∈ Icc 0 T, timeReverse T p s ≠ wadeWinWinPrice)
    (hY_star : ∀ s ∈ Icc 0 T, HasDerivWithinAt Y_star
      (timeReverse T (fun t ↦ c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2)) s +
        timeReverse T w s - α₀ * Y_star s) (Icc 0 T) s)
    (hY_star0 : Y_star 0 = R_T) (hY_starT : Y_star T = Q)
    (ha : ContinuousOn a (Icc 0 T))
    (hY : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt Y (a s + timeReverse T w s - α₀ * Y s) (Icc 0 T) s)
    (hY0 : Y 0 = R_T) (hYT : Y T = Q) :
    ∫ s in (0 : ℝ)..T,
        (wadeSuperProfit (fun _ ↦ wadeWinWinPrice) (timeReverse T p)
          (timeReverse T (fun t ↦ c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2)))
          s) ^ 2 ≤
      ∫ s in (0 : ℝ)..T,
        (wadeSuperProfit (fun _ ↦ wadeWinWinPrice) (timeReverse T p) a s) ^ 2 := by
  let a_star : ℝ → ℝ :=
    timeReverse T (fun t ↦ c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2))
  have hmaps : MapsTo (fun x : ℝ ↦ T - x) (Icc 0 T) (Icc 0 T) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self T hx.1⟩
  have hp_rev : ContinuousOn (timeReverse T p) (Icc 0 T) :=
    hp.comp (continuous_const.sub continuous_id).continuousOn hmaps
  have ha_star_eq (s : ℝ) :
      a_star s = (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) /
        (2 * (timeReverse T p s - wadeWinWinPrice) ^ 2) :=
    timeReverse_const_rate_optimal_demand α₀ c₀ T p s
  have ha_star_cont : ContinuousOn a_star (Icc 0 T) := by
    refine ContinuousOn.congr ?_ (fun s _ ↦ ha_star_eq s)
    have hnum : ContinuousOn (fun s ↦ (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s)) (Icc 0 T) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn
    have hden : ContinuousOn (fun s ↦ 2 * (timeReverse T p s - wadeWinWinPrice) ^ 2) (Icc 0 T) :=
      continuousOn_const.mul ((hp_rev.sub continuousOn_const).pow 2)
    refine hnum.div hden fun s hs ↦ ?_
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hp_ne s hs)))
  let D : ℝ → ℝ := fun s ↦ Y s - Y_star s
  have hD_ivp :
      IsReservesIVPOn (fun _ ↦ -α₀) ((fun s ↦ -(a s - a_star s)) + fun _ ↦ 0)
        D (Icc 0 T) 0 0 := by
    refine ⟨fun s hs ↦ ?_, by simp only [D, hY0, hY_star0, sub_self]⟩
    refine ((hY s hs).sub (hY_star s hs)).congr_deriv ?_
    simp only [reservesRHS_apply, Pi.add_apply, add_zero, D, a_star]
    ring
  have hDT : D T = 0 := by simp only [D, hYT, hY_starT, sub_self]
  have hint_zero : ∫ s in (0 : ℝ)..T, Real.exp (α₀ * s) * -(a s - a_star s) = 0 := by
    have heq := (reserves_endpoint_eq_iff_integral_const (α₀ := -α₀)
      (a := fun s ↦ -(a s - a_star s)) (w := fun _ ↦ 0) hT
      (ha.sub ha_star_cont).neg continuousOn_const hD_ivp).mp hDT
    simpa only [neg_neg, mul_zero, intervalIntegral.integral_zero, sub_zero] using heq
  have hint_mult :
      ∫ s in (0 : ℝ)..T,
          (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) * (a s - a_star s) = 0 := by
    have hcongr :
        (∫ s in (0 : ℝ)..T, (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) * (a s - a_star s)) =
          -(c₀ * Real.exp (-α₀ * T)) *
            ∫ s in (0 : ℝ)..T, Real.exp (α₀ * s) * -(a s - a_star s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, hint_zero, mul_zero]
  let S : ℝ → ℝ := fun s ↦ (wadeSuperProfit (fun _ ↦ wadeWinWinPrice) (timeReverse T p) a s) ^ 2
  let S_star : ℝ → ℝ :=
    fun s ↦ (wadeSuperProfit (fun _ ↦ wadeWinWinPrice) (timeReverse T p) a_star s) ^ 2
  let Q_diff : ℝ → ℝ := fun s ↦ ((timeReverse T p s - wadeWinWinPrice) * (a s - a_star s)) ^ 2
  have hS_cont : ContinuousOn S (Icc 0 T) :=
    ((hp_rev.sub continuousOn_const).mul ha).pow 2
  have hS_star_cont : ContinuousOn S_star (Icc 0 T) :=
    ((hp_rev.sub continuousOn_const).mul ha_star_cont).pow 2
  have hQ_cont : ContinuousOn Q_diff (Icc 0 T) :=
    ((hp_rev.sub continuousOn_const).mul (ha.sub ha_star_cont)).pow 2
  have hM_cont : ContinuousOn
      (fun s ↦ (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) * (a s - a_star s)) (Icc 0 T) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).mul (ha.sub ha_star_cont)
  have hsplit : ∀ s ∈ uIcc 0 T,
      S s - S_star s =
        Q_diff s + (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) * (a s - a_star s) := by
    intro s hs
    rw [uIcc_of_le hT] at hs
    have hp_s : timeReverse T p s - wadeWinWinPrice ≠ 0 := sub_ne_zero.mpr (hp_ne s hs)
    have hmul_cancel :
        2 * (timeReverse T p s - wadeWinWinPrice) ^ 2 * a_star s =
          (c₀ * Real.exp (-α₀ * T)) * Real.exp (α₀ * s) := by
      rw [ha_star_eq s, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_s))]
    simp only [S, S_star, Q_diff, wadeSuperProfit_apply]
    linear_combination (a s - a_star s) * hmul_cancel
  have hint_diff :
      (∫ s in (0 : ℝ)..T, S s) - ∫ s in (0 : ℝ)..T, S_star s = ∫ s in (0 : ℝ)..T, Q_diff s := by
    rw [← intervalIntegral.integral_sub (hS_cont.intervalIntegrable_of_Icc hT)
      (hS_star_cont.intervalIntegrable_of_Icc hT), intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_add (hQ_cont.intervalIntegrable_of_Icc hT)
        (hM_cont.intervalIntegrable_of_Icc hT), hint_mult, add_zero]
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, Q_diff s :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ sq_nonneg _
  change ∫ s in (0 : ℝ)..T, S_star s ≤ ∫ s in (0 : ℝ)..T, S s
  linarith

/-- Non-vacuity witness showing that all hypotheses of `timeReverse_const_rate_wadeCost_le` are
jointly consistent and inhabited on `[0, 1]` with `α₀ = 1 / 2 ∈ [0, 1)`, price `p ≡ 30 ≠ 29`,
and non-constant optimal trajectory `Y_star s = Real.exp (s / 2)`. -/
theorem exists_timeReverse_const_rate_wadeCost_witness :
    ∃ (α₀ c₀ T Q R_T : ℝ) (p w Y_star : ℝ → ℝ),
      α₀ ∈ Ico (0 : ℝ) 1 ∧ 0 < T ∧
      ContinuousOn p (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, timeReverse T p s ≠ wadeWinWinPrice) ∧
      (∀ s ∈ Icc 0 T, HasDerivWithinAt Y_star
        (timeReverse T (fun t ↦ c₀ * Real.exp (-α₀ * t) / (2 * (p t - wadeWinWinPrice) ^ 2)) s +
          timeReverse T w s - α₀ * Y_star s) (Icc 0 T) s) ∧
      Y_star 0 = R_T ∧ Y_star T = Q := by
  let α₀ : ℝ := 1 / 2
  let c₀ : ℝ := 2 * Real.exp (1 / 2)
  let T : ℝ := 1
  let Q : ℝ := Real.exp (1 / 2)
  let R_T : ℝ := 1
  let p : ℝ → ℝ := fun _ ↦ 30
  let w : ℝ → ℝ := fun _ ↦ 0
  let Y_star : ℝ → ℝ := fun s ↦ Real.exp (s / 2)
  refine ⟨α₀, c₀, T, Q, R_T, p, w, Y_star, ⟨by norm_num, by norm_num⟩, by norm_num,
    continuousOn_const, fun s _ ↦ ?_, fun s _ ↦ ?_, ?_, ?_⟩
  · simp only [timeReverse_apply, p, wadeWinWinPrice_def]
    norm_num
  · have hd : HasDerivAt Y_star ((1 / 2 : ℝ) * Real.exp (s / 2)) s := by
      have harg : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) s := by
        simpa only [id_eq, one_div] using (hasDerivAt_id s).div_const (2 : ℝ)
      exact harg.exp.congr_deriv (by ring)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    rw [timeReverse_const_rate_optimal_demand]
    simp only [timeReverse_apply, α₀, c₀, T, p, w, Y_star, wadeWinWinPrice_def]
    rw [show (1 / 2 : ℝ) * s = s / 2 by ring,
      show -(1 / 2 : ℝ) * (1 : ℝ) = -(1 / 2 : ℝ) by ring,
      show (2 * Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ))) = 2 by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]]
    norm_num
    ring
  · simp only [Y_star, zero_div, Real.exp_zero, R_T]
  · simp only [Y_star, T, Q]

end TimeReversal

end Papers.arxiv_2211_13714
