module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linearization and Non-Homogeneous Delay Estimates

This module formalizes the linearization section of Niko Sauer,
*"Epidemics: towards understanding undulation and decay"*, `arXiv:2206.03133v1`,
under standard Lean axioms.

## Main declarations

* `shifted_logisticRecovery_hasDerivAt`: shifting the dimensionless logistic-recovery equation
  around its positive equilibrium `1` yields the split equation `\eqref{split}` separating linear
  and quadratic delay terms.
* `IsNonHomLinearDelaySol`: solution predicate for the non-homogeneous linear delay equation
  `\eqref{non-hom}` with history on `[-1, 0]` and continuous forcing on `[0, ∞)`.
* `linearDelaySol`, `isNonHomLinearDelaySol_linearDelaySol`: explicit step-by-step global solution
  constructed inductively across unit intervals `[n, n + 1]`.
* `linearDelayInitNorm`, `linearDelayForcingNorm`, `nonHomLinearDelay_bound`,
  `homLinearDelay_bound`, `isNonHomLinearDelaySol_unique`,
  `nonHomLinearDelay_continuous_dependence`: the repaired Grönwall-Bellman estimate for
  `\label{est_non-hom}`, its homogeneous specialization for `\eqref{linzd}`, uniqueness, and
  continuous dependence on initial history and forcing.
* `paperInitNorm`, `erratum_est_non_hom_counterexample`: constructive counterexample showing that
  the unadjusted initial functional in `\label{est_non-hom}` fails for `b > 0`.

## Source correspondence

* Shifted nonlinear equation `\eqref{split}`: `shifted_logisticRecovery_hasDerivAt`.
* Linear homogeneous equation `\eqref{linzd}` and non-homogeneous problem `\eqref{non-hom}`:
  `IsNonHomLinearDelaySol`, `linearDelaySol`, `isNonHomLinearDelaySol_linearDelaySol`.
* Exponential growth estimate `\label{est_non-hom}` (repaired), uniqueness, and continuous
  dependence: `nonHomLinearDelay_bound`, `homLinearDelay_bound`, `isNonHomLinearDelaySol_unique`,
  `nonHomLinearDelay_continuous_dependence`.

## Formalization Notes

In `\label{est_non-hom}` (`undulation.tex`, lines 573–583 and proof lines 594–599), when
substituting `u = s - 1` into `∫₀ᵗ exp(b * s) * f(s - 1) ds = exp(b) * ∫_{-1}^{t - 1} ...`,
the factor `exp(b)` was omitted from the history term on `[-1, 0]` in the definition of `F₀`
(written as `|f 0| + c * ∫_{-1}^0 exp(b * s) * |φ s| ds` rather than
`|f 0| + c * exp(b) * ∫_{-1}^0 exp(b * s) * |φ s| ds`). When `b > 0`, `exp(b) > 1`, so the
literal inequality fails; `erratum_est_non_hom_counterexample` exhibits an explicit counterexample
satisfying all standing hypotheses, and `nonHomLinearDelay_bound` proves the repaired bound.
-/

public section

namespace Papers.arxiv_2206_03133

open MeasureTheory Set

private theorem icc_subset_ici {a c d : ℝ} (hac : a ≤ c) : Set.Icc c d ⊆ Set.Ici a :=
  Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hac)

/-! ### Shifted nonlinear logistic-recovery equation -/

/-- Shifting a solution `f` of the dimensionless logistic-recovery equation around the equilibrium
`1` (`w t = f t - 1`) yields the split form `\eqref{split}` whenever `βstar + γstar = 1`. -/
theorem shifted_logisticRecovery_hasDerivAt
    {βtilde βstar γstar t : ℝ} {f : ℝ → ℝ}
    (hsum : βstar + γstar = 1)
    (hf : HasDerivAt f
      (βtilde * f t * ((1 - βstar * f t) - γstar * f (t - 1))) t) :
    HasDerivAt (fun s ↦ f s - 1)
      (-βtilde * (βstar * (f t - 1) + γstar * (f (t - 1) - 1)) -
        βtilde * (f t - 1) * (βstar * (f t - 1) + γstar * (f (t - 1) - 1))) t := by
  convert hf.sub_const 1 using 1
  linear_combination βtilde * f t * hsum

/-! ### Non-homogeneous linear delay equation and step-by-step solution -/

/-- Predicate asserting that `f` solves the non-homogeneous linear delay differential equation
`f'(t) + b * f(t) + c * f(t - 1) = v(t)` for `t > 0` with initial history `f(t) = φ(t)` on
`[-1, 0]` and `f` continuous on `[-1, ∞)`. -/
@[expose]
def IsNonHomLinearDelaySol (b c : ℝ) (φ v f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici (-1)) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 0, f t = φ t) ∧
    (∀ t > 0, HasDerivAt f (v t - b * f t - c * f (t - 1)) t)

/-- Unfolding characterization of `IsNonHomLinearDelaySol`. -/
@[simp]
theorem isNonHomLinearDelaySol_iff (b c : ℝ) (φ v f : ℝ → ℝ) :
    IsNonHomLinearDelaySol b c φ v f ↔
      ContinuousOn f (Set.Ici (-1)) ∧
        (∀ t ∈ Set.Icc (-1 : ℝ) 0, f t = φ t) ∧
        (∀ t > 0, HasDerivAt f (v t - b * f t - c * f (t - 1)) t) :=
  Iff.rfl

/-- Definitional equality for `IsNonHomLinearDelaySol`. -/
theorem isNonHomLinearDelaySol_def (b c : ℝ) (φ v f : ℝ → ℝ) :
    IsNonHomLinearDelaySol b c φ v f =
      (ContinuousOn f (Set.Ici (-1)) ∧
        (∀ t ∈ Set.Icc (-1 : ℝ) 0, f t = φ t) ∧
        (∀ t > 0, HasDerivAt f (v t - b * f t - c * f (t - 1)) t)) :=
  rfl

/-- Continuity on `[-1, ∞)` extracted from `IsNonHomLinearDelaySol`. -/
theorem IsNonHomLinearDelaySol.continuousOn {b c : ℝ} {φ v f : ℝ → ℝ}
    (hf : IsNonHomLinearDelaySol b c φ v f) :
    ContinuousOn f (Set.Ici (-1)) :=
  hf.1

/-- Initial history agreement on `[-1, 0]` extracted from `IsNonHomLinearDelaySol`. -/
theorem IsNonHomLinearDelaySol.init_eq {b c : ℝ} {φ v f : ℝ → ℝ}
    (hf : IsNonHomLinearDelaySol b c φ v f) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    f t = φ t :=
  hf.2.1 t ht

/-- Pointwise derivative on `(0, ∞)` extracted from `IsNonHomLinearDelaySol`. -/
theorem IsNonHomLinearDelaySol.hasDerivAt {b c : ℝ} {φ v f : ℝ → ℝ}
    (hf : IsNonHomLinearDelaySol b c φ v f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (v t - b * f t - c * f (t - 1)) t :=
  hf.2.2 t ht

/-- Recursive step sequence on unit intervals `[n, n + 1]` used to construct `linearDelaySol`. -/
private noncomputable def stepSol (b c : ℝ) (φ v : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => φ t
  | n + 1, t =>
    Real.exp (-b * t) *
      (Real.exp (b * n) * stepSol b c φ v n n +
        ∫ s in (n : ℝ)..t, Real.exp (b * s) * (v s - c * stepSol b c φ v n (s - 1)))

private theorem stepSol_succ_self (b c : ℝ) (φ v : ℝ → ℝ) (n : ℕ) :
    stepSol b c φ v (n + 1) n = stepSol b c φ v n n := by
  rw [stepSol, intervalIntegral.integral_same, add_zero, ← mul_assoc, ← Real.exp_add]
  simp

/-- Explicit global solution to the non-homogeneous linear delay differential equation
`f'(t) + b * f(t) + c * f(t - 1) = v(t)` with initial history `φ` on `[-1, 0]`, constructed
inductively over unit intervals `[n, n + 1]`. -/
noncomputable def linearDelaySol (b c : ℝ) (φ v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then φ t else stepSol b c φ v (Nat.floor t + 1) t

/-- Evaluation of `linearDelaySol` for `t ≤ 0`. -/
@[simp, grind =]
theorem linearDelaySol_of_nonpos (b c : ℝ) (φ v : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    linearDelaySol b c φ v t = φ t := by
  rw [linearDelaySol]
  split_ifs
  rfl

/-- Evaluation of `linearDelaySol` on the initial interval `[-1, 0]`. -/
theorem linearDelaySol_of_mem_Icc (b c : ℝ) (φ v : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    linearDelaySol b c φ v t = φ t :=
  linearDelaySol_of_nonpos b c φ v ht.2

private theorem linearDelaySol_eq_stepSol_succ (b c : ℝ) (φ v : ℝ → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (n : ℝ) (n + 1)) :
    linearDelaySol b c φ v t = stepSol b c φ v (n + 1) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hnt
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp [stepSol]
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [linearDelaySol, ite_eq_right (not_le.mpr hpos), Nat.floor_natCast]
  · have hpos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg n) hnt
    rw [linearDelaySol, ite_eq_right (not_le.mpr hpos)]
    rcases eq_or_lt_of_le ht.2 with rfl | htn1
    · have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast]
      exact stepSol_succ_self b c φ v (n + 1)
    · have hfl : Nat.floor t = n := by
        rw [Nat.floor_eq_iff (le_of_lt hpos)]
        exact ⟨le_of_lt hnt, htn1⟩
      rw [hfl]

private theorem linearDelaySol_eq_stepSol_at_nat (b c : ℝ) (φ v : ℝ → ℝ) (n : ℕ) :
    linearDelaySol b c φ v n = stepSol b c φ v n n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [stepSol]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact linearDelaySol_eq_stepSol_succ b c φ v m
      ⟨by push_cast; linarith, by push_cast; exact le_rfl⟩

/-- Step-by-step integral recurrence satisfied by `linearDelaySol` on each unit interval
`[n, n + 1]`. -/
theorem linearDelaySol_step (b c : ℝ) (φ v : ℝ → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (n : ℝ) (n + 1)) :
    Real.exp (b * t) * linearDelaySol b c φ v t =
      Real.exp (b * n) * linearDelaySol b c φ v n +
        ∫ s in (n : ℝ)..t,
          Real.exp (b * s) * (v s - c * linearDelaySol b c φ v (s - 1)) := by
  rw [linearDelaySol_eq_stepSol_succ b c φ v n ht, stepSol,
    ← linearDelaySol_eq_stepSol_at_nat b c φ v n]
  have hint :
      ∫ s in (n : ℝ)..t, Real.exp (b * s) * (v s - c * stepSol b c φ v n (s - 1)) =
        ∫ s in (n : ℝ)..t,
          Real.exp (b * s) * (v s - c * linearDelaySol b c φ v (s - 1)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsIcc : s ∈ Set.Icc (n : ℝ) (n + 1) := ⟨hs.1, hs.2.trans ht.2⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_add] at hsIcc
      rw [stepSol, linearDelaySol_of_nonpos b c φ v (by linarith [hsIcc.2])]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hs_sub : s - 1 ∈ Set.Icc (m : ℝ) (m + 1) := by
        constructor <;> push_cast at hsIcc ⊢ <;> linarith [hsIcc.1, hsIcc.2]
      rw [linearDelaySol_eq_stepSol_succ b c φ v m hs_sub]
  rw [hint, ← mul_assoc, ← Real.exp_add]
  simp

private theorem continuousOn_Icc_neg_one_nat (b c : ℝ) {φ v : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hv : ContinuousOn v (Set.Ici 0)) :
    ∀ n : ℕ, ContinuousOn (linearDelaySol b c φ v) (Set.Icc (-1 : ℝ) n)
  | 0 => by
    rw [Nat.cast_zero]
    exact hφ.congr fun t ht ↦ linearDelaySol_of_mem_Icc b c φ v ht
  | n + 1 => by
    have ih := continuousOn_Icc_neg_one_nat b c hφ hv n
    set f := linearDelaySol b c φ v
    have hstep : ContinuousOn f (Set.Icc (n : ℝ) (n + 1)) := by
      have hg : ContinuousOn
          (fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1)))
          (Set.Icc (n : ℝ) (n + 1)) := by
        refine (Continuous.continuousOn (by fun_prop)).mul ?_
        refine (hv.mono (icc_subset_ici (Nat.cast_nonneg n))).sub ?_
        refine continuousOn_const.mul (ih.comp (continuous_id.sub continuous_const).continuousOn
          fun s hs ↦ ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [hs.1],
            by linarith [hs.2]⟩)
      have hint_on : IntegrableOn
          (fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1)))
          (Set.Icc (n : ℝ) (n + 1)) :=
        hg.integrableOn_Icc
      have hprim : ContinuousOn
          (fun t ↦ ∫ s in (n : ℝ)..t, Real.exp (b * s) * (v s - c * f (s - 1)))
          (Set.Icc (n : ℝ) (n + 1)) := by
        have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rwa [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)])
        rwa [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n + 1)] at h
      have hformula : ContinuousOn
          (fun t ↦ Real.exp (-b * t) * (Real.exp (b * n) * f n +
            ∫ s in (n : ℝ)..t, Real.exp (b * s) * (v s - c * f (s - 1))))
          (Set.Icc (n : ℝ) (n + 1)) :=
        (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add hprim)
      refine hformula.congr fun t ht ↦ ?_
      have hs := linearDelaySol_step b c φ v n ht
      calc f t = Real.exp (-b * t) * (Real.exp (b * t) * f t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ = Real.exp (-b * t) * (Real.exp (b * n) * f n +
              ∫ s in (n : ℝ)..t, Real.exp (b * s) * (v s - c * f (s - 1))) := by
            rw [hs]
    have hunion : Set.Icc (-1 : ℝ) ((n + 1 : ℕ) : ℝ) =
        Set.Icc (-1 : ℝ) n ∪ Set.Icc (n : ℝ) (n + 1) := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      push_cast
      constructor
      · rintro ⟨ht1, ht2⟩
        rcases le_total t n with htn | hnt
        · exact Or.inl ⟨ht1, htn⟩
        · exact Or.inr ⟨hnt, ht2⟩
      · rintro (⟨ht1, htn⟩ | ⟨hnt, ht2⟩)
        · exact ⟨ht1, by linarith⟩
        · have : (-1 : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact ⟨by linarith, ht2⟩
    rw [hunion]
    exact ih.union_of_isClosed hstep isClosed_Icc isClosed_Icc

private theorem linearDelaySol_global_integral (b c : ℝ) {φ v : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hv : ContinuousOn v (Set.Ici 0)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) n →
      Real.exp (b * t) * linearDelaySol b c φ v t =
        φ 0 + ∫ s in (0 : ℝ)..t,
          Real.exp (b * s) * (v s - c * linearDelaySol b c φ v (s - 1))
  | 0, t, ht => by
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst ht0
    simp
  | n + 1, t, ht => by
    set f := linearDelaySol b c φ v
    have hcont := continuousOn_Icc_neg_one_nat b c hφ hv (n + 1)
    have hg : ContinuousOn
        (fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1)))
        (Set.Icc (0 : ℝ) (n + 1)) := by
      refine (Continuous.continuousOn (by fun_prop)).mul ?_
      refine (hv.mono Set.Icc_subset_Ici_self).sub ?_
      refine continuousOn_const.mul (hcont.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩)
    rcases le_total t n with htn | hnt
    · exact linearDelaySol_global_integral b c hφ hv n ⟨ht.1, htn⟩
    · have hnIcc : (n : ℝ) ∈ Set.Icc (0 : ℝ) n := ⟨Nat.cast_nonneg n, le_rfl⟩
      have ihn := linearDelaySol_global_integral b c hφ hv n hnIcc
      have ht_step : t ∈ Set.Icc (n : ℝ) (n + 1) := ⟨hnt, by push_cast at ht; exact ht.2⟩
      have hstep := linearDelaySol_step b c φ v n ht_step
      have h0n : IntervalIntegrable
          (fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1))) volume 0 n :=
        (hg.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
          (Nat.cast_nonneg n)
      have hnt_int : IntervalIntegrable
          (fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1))) volume n t :=
        (hg.mono (Set.Icc_subset_Icc (Nat.cast_nonneg n)
          (by have h := ht.2; push_cast at h; exact h))).intervalIntegrable_of_Icc hnt
      have hadj := intervalIntegral.integral_add_adjacent_intervals h0n hnt_int
      linarith

/-- Whenever `φ` is continuous on `[-1, 0]` and `v` is continuous on `[0, ∞)`,
`linearDelaySol b c φ v` is a global solution of `\eqref{non-hom}` on `[-1, ∞)`. -/
theorem isNonHomLinearDelaySol_linearDelaySol {b c : ℝ} {φ v : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hv : ContinuousOn v (Set.Ici 0)) :
    IsNonHomLinearDelaySol b c φ v (linearDelaySol b c φ v) := by
  set f := linearDelaySol b c φ v
  have hcont : ContinuousOn f (Set.Ici (-1)) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t 0)
    have htn : t < n := lt_of_le_of_lt (le_max_left t 0) hn
    have hnhds : Set.Icc (-1 : ℝ) n ∈ nhdsWithin t (Set.Ici (-1)) := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio n, isOpen_Iio, htn, fun s hs ↦ ?_⟩
      exact ⟨hs.2, le_of_lt hs.1⟩
    exact ((continuousOn_Icc_neg_one_nat b c hφ hv n t ⟨ht, le_of_lt htn⟩).mono_of_mem_nhdsWithin
      hnhds)
  refine ⟨hcont, fun t ht ↦ linearDelaySol_of_mem_Icc b c φ v ht, fun t ht ↦ ?_⟩
  set g : ℝ → ℝ := fun s ↦ Real.exp (b * s) * (v s - c * f (s - 1))
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine hv.sub (continuousOn_const.mul ?_)
    exact hcont.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by change -1 ≤ s - 1; linarith [show (0 : ℝ) ≤ s from hs]
  have hg_at : ContinuousAt g t :=
    hg_cont.continuousAt (Ici_mem_nhds ht)
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)
  have hg_meas : StronglyMeasurableAtFilter g (nhds t) volume :=
    (hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hprim : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at
  have hexp : HasDerivAt (fun s ↦ Real.exp (-b * s)) (Real.exp (-b * t) * -b) t := by
    simpa [neg_mul] using ((hasDerivAt_id t).const_mul (-b)).exp
  have hprod : HasDerivAt
      (fun s ↦ Real.exp (-b * s) * (φ 0 + ∫ u in (0 : ℝ)..s, g u))
      ((Real.exp (-b * t) * -b) * (φ 0 + ∫ u in (0 : ℝ)..t, g u) +
        Real.exp (-b * t) * g t) t :=
    hexp.mul (hprim.const_add (φ 0))
  have hev : (fun s ↦ Real.exp (-b * s) * (φ 0 + ∫ u in (0 : ℝ)..s, g u)) =ᶠ[nhds t] f := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge s
    have hglob := linearDelaySol_global_integral b c hφ hv n ⟨le_of_lt hs, hn⟩
    calc Real.exp (-b * s) * (φ 0 + ∫ u in (0 : ℝ)..s, g u)
        = Real.exp (-b * s) * (Real.exp (b * s) * f s) := by rw [hglob]
      _ = f s := by rw [← mul_assoc, ← Real.exp_add]; simp
  have hf_eq : f t = Real.exp (-b * t) * (φ 0 + ∫ u in (0 : ℝ)..t, g u) :=
    (hev.eq_of_nhds).symm
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  calc (Real.exp (-b * t) * -b) * (φ 0 + ∫ u in (0 : ℝ)..t, g u) +
        Real.exp (-b * t) * g t
      = -b * (Real.exp (-b * t) * (φ 0 + ∫ u in (0 : ℝ)..t, g u)) +
          Real.exp (-b * t) * (Real.exp (b * t) * (v t - c * f (t - 1))) := by
        simp only [g]; ring
    _ = -b * f t + (v t - c * f (t - 1)) := by
        rw [← hf_eq, ← mul_assoc, ← Real.exp_add]; simp
    _ = v t - b * f t - c * f (t - 1) := by ring

/-! ### Repaired Grönwall-Bellman estimate, uniqueness, and continuous dependence -/

/-- Repaired initial history norm for `\label{est_non-hom}`:
`linearDelayInitNorm b c φ = |φ 0| + c * exp b * ∫ s in -1..0, exp (b * s) * |φ s|`. -/
@[expose]
noncomputable def linearDelayInitNorm (b c : ℝ) (φ : ℝ → ℝ) : ℝ :=
  |φ 0| + c * Real.exp b * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|

/-- Definitional equality for `linearDelayInitNorm`. -/
theorem linearDelayInitNorm_def (b c : ℝ) (φ : ℝ → ℝ) :
    linearDelayInitNorm b c φ =
      |φ 0| + c * Real.exp b * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s| :=
  rfl

/-- Weighted forcing norm on `[0, t]` for `\label{est_non-hom}`:
`linearDelayForcingNorm b v t = ∫ s in 0..t, exp (b * s) * |v s|`. -/
@[expose]
noncomputable def linearDelayForcingNorm (b : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (b * s) * |v s|

/-- Definitional equality for `linearDelayForcingNorm`. -/
theorem linearDelayForcingNorm_def (b : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    linearDelayForcingNorm b v t = ∫ s in (0 : ℝ)..t, Real.exp (b * s) * |v s| :=
  rfl

private theorem variation_of_constants_identity {b c : ℝ} {φ v f : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Ici 0))
    (hf : IsNonHomLinearDelaySol b c φ v f)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (b * t) * f t =
      φ 0 + (∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) -
        c * Real.exp b * ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * f u := by
  have hcont_prod : ContinuousOn (fun x ↦ Real.exp (b * x) * f x) (Set.Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (hf.continuousOn.mono (icc_subset_ici (by linarith)))
  have hderiv_prod : ∀ x ∈ Set.Ioo 0 t,
      HasDerivAt (fun x ↦ Real.exp (b * x) * f x)
        (Real.exp (b * x) * v x - c * (Real.exp (b * x) * f (x - 1))) x := by
    intro x hx
    have hexp : HasDerivAt (fun s ↦ Real.exp (b * s)) (Real.exp (b * x) * b) x := by
      simpa using ((hasDerivAt_id x).const_mul b).exp
    refine (hexp.mul (hf.hasDerivAt hx.1)).congr_deriv ?_
    ring
  have hint_v : IntervalIntegrable (fun x ↦ Real.exp (b * x) * v x) volume 0 t :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hv.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hint_f : IntervalIntegrable (fun x ↦ Real.exp (b * x) * f (x - 1)) volume 0 t := by
    refine ((Continuous.continuousOn (by fun_prop)).mul ?_).intervalIntegrable_of_Icc ht
    exact hf.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      fun x hx ↦ by change -1 ≤ x - 1; linarith [hx.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont_prod hderiv_prod
    (hint_v.sub (hint_f.const_mul c))
  rw [intervalIntegral.integral_sub hint_v (hint_f.const_mul c),
    intervalIntegral.integral_const_mul] at hftc
  have hf0 : f 0 = φ 0 := hf.init_eq ⟨by linarith, le_rfl⟩
  have hshift :
      ∫ x in (0 : ℝ)..t, Real.exp (b * x) * f (x - 1) =
        Real.exp b * ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * f u := by
    have heq : (fun x : ℝ ↦ Real.exp (b * x) * f (x - 1)) =
        (fun x : ℝ ↦ Real.exp b * (Real.exp (b * (x - 1)) * f (x - 1))) := by
      ext x
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (b * u) * f u) 1]
    norm_num
  rw [hshift] at hftc
  simp only [mul_zero, Real.exp_zero, one_mul, hf0] at hftc
  linarith

private theorem history_tail_integral_bound (b : ℝ) {φ f : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hf_cont : ContinuousOn f (Set.Ici (-1)))
    (hf_init : ∀ s ∈ Set.Icc (-1 : ℝ) 0, f s = φ s)
    {t : ℝ} (ht : 0 ≤ t) :
    |∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * f u| ≤
      (∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|) +
        ∫ s in (0 : ℝ)..t, Real.exp (b * s) * |f s| := by
  have hle_neg1 : (-1 : ℝ) ≤ t - 1 := by linarith
  have habs_int :
      |∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * f u| ≤
        ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * |f u| := by
    calc |∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * f u|
        ≤ ∫ u in (-1 : ℝ)..(t - 1), |Real.exp (b * u) * f u| :=
          intervalIntegral.abs_integral_le_integral_abs hle_neg1
      _ = ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * |f u| := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcont_abs : ContinuousOn (fun u ↦ Real.exp (b * u) * |f u|) (Set.Ici (-1)) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuous_abs.comp_continuousOn hf_cont)
  have hφ_int : IntervalIntegrable (fun s ↦ Real.exp (b * s) * |φ s|) volume (-1) 0 :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuous_abs.comp_continuousOn hφ)).intervalIntegrable_of_Icc (by linarith)
  have hsplit :
      ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * |f u| ≤
        (∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|) +
          ∫ s in (0 : ℝ)..t, Real.exp (b * s) * |f s| := by
    rcases le_total t 1 with ht1 | ht1
    · have hcongr :
          ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * |f u| =
            ∫ u in (-1 : ℝ)..(t - 1), Real.exp (b * u) * |φ u| := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hle_neg1] at hu
        rw [hf_init u ⟨hu.1, by linarith [hu.2]⟩]
      have h1 : IntervalIntegrable (fun s ↦ Real.exp (b * s) * |φ s|) volume (-1) (t - 1) := by
        refine hφ_int.mono_set ?_
        rw [Set.uIcc_of_le hle_neg1, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_right (by linarith)
      have h2 : IntervalIntegrable (fun s ↦ Real.exp (b * s) * |φ s|) volume (t - 1) 0 := by
        refine hφ_int.mono_set ?_
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc_left hle_neg1
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn1 : 0 ≤ ∫ s in (t - 1)..0, Real.exp (b * s) * |φ s| :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      have hnn2 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (b * s) * |f s| :=
        intervalIntegral.integral_nonneg ht fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      linarith
    · have h_init_eq :
          ∫ u in (-1 : ℝ)..0, Real.exp (b * u) * |f u| =
            ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s| := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hs
        rw [hf_init s hs]
      have h1 : IntervalIntegrable (fun u ↦ Real.exp (b * u) * |f u|) volume (-1) 0 :=
        (hcont_abs.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
      have h2 : IntervalIntegrable (fun u ↦ Real.exp (b * u) * |f u|) volume 0 (t - 1) :=
        (hcont_abs.mono (icc_subset_ici (by linarith))).intervalIntegrable_of_Icc (by linarith)
      have h3 : IntervalIntegrable (fun u ↦ Real.exp (b * u) * |f u|) volume (t - 1) t :=
        (hcont_abs.mono (icc_subset_ici (by linarith))).intervalIntegrable_of_Icc (by linarith)
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals h2 h3
      have hnn : 0 ≤ ∫ s in (t - 1)..t, Real.exp (b * s) * |f s| :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      linarith
  linarith

/-- **Repaired Grönwall-Bellman estimate:**
For `c ≥ 0`, `φ` continuous on `[-1, 0]`, `v` continuous on `[0, ∞)`, and any solution `f` of
`f'(t) + b * f(t) + c * f(t - 1) = v(t)` (`t > 0`) with `f = φ` on `[-1, 0]`, for all `t ≥ 0`:
`|f t| ≤ (linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) * exp ((c * exp b - b) * t)`.
-/
theorem nonHomLinearDelay_bound
    {b c : ℝ} (hc : 0 ≤ c) {φ v f : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hv : ContinuousOn v (Set.Ici 0))
    (hf : IsNonHomLinearDelaySol b c φ v f)
    {t : ℝ} (ht : 0 ≤ t) :
    |f t| ≤
      (linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) *
        Real.exp ((c * Real.exp b - b) * t) := by
  set F : ℝ → ℝ := fun s ↦ Real.exp (b * s) * |f s|
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((continuous_abs.comp_continuousOn hf.continuousOn).mono (icc_subset_ici (by linarith)))
  have hF_ineq : ∀ s ∈ Set.Icc 0 t,
      F s ≤ (linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) +
        (c * Real.exp b) * ∫ u in (0 : ℝ)..s, F u := by
    intro s hs
    have hvoc := variation_of_constants_identity hv hf hs.1
    have htail := history_tail_integral_bound b hφ hf.continuousOn hf.2.1 hs.1
    have hv_abs : |∫ u in (0 : ℝ)..s, Real.exp (b * u) * v u| ≤
        linearDelayForcingNorm b v s := by
      calc |∫ u in (0 : ℝ)..s, Real.exp (b * u) * v u|
          ≤ ∫ u in (0 : ℝ)..s, |Real.exp (b * u) * v u| :=
            intervalIntegral.abs_integral_le_integral_abs hs.1
        _ = ∫ u in (0 : ℝ)..s, Real.exp (b * u) * |v u| := by
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hv_mono : linearDelayForcingNorm b v s ≤ linearDelayForcingNorm b v t := by
      have hv_cont_abs : ContinuousOn (fun u ↦ Real.exp (b * u) * |v u|) (Set.Ici 0) :=
        (Continuous.continuousOn (by fun_prop)).mul (continuous_abs.comp_continuousOn hv)
      have h1 : IntervalIntegrable (fun u ↦ Real.exp (b * u) * |v u|) volume 0 s :=
        (hv_cont_abs.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1
      have h2 : IntervalIntegrable (fun u ↦ Real.exp (b * u) * |v u|) volume s t :=
        (hv_cont_abs.mono (icc_subset_ici hs.1)).intervalIntegrable_of_Icc hs.2
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn : 0 ≤ ∫ u in s..t, Real.exp (b * u) * |v u| :=
        intervalIntegral.integral_nonneg hs.2 fun u _ ↦
          mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
      rw [linearDelayForcingNorm_def, linearDelayForcingNorm_def]
      linarith
    have hc_exp : 0 ≤ c * Real.exp b := mul_nonneg hc (Real.exp_pos b).le
    have hFs_abs : F s = |Real.exp (b * s) * f s| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc F s = |φ 0 + (∫ u in (0 : ℝ)..s, Real.exp (b * u) * v u) -
            c * Real.exp b * ∫ u in (-1 : ℝ)..(s - 1), Real.exp (b * u) * f u| := by
          rw [hFs_abs, hvoc]
      _ ≤ |φ 0 + ∫ u in (0 : ℝ)..s, Real.exp (b * u) * v u| +
            |c * Real.exp b * ∫ u in (-1 : ℝ)..(s - 1), Real.exp (b * u) * f u| :=
          abs_sub _ _
      _ ≤ (|φ 0| + |∫ u in (0 : ℝ)..s, Real.exp (b * u) * v u|) +
            c * Real.exp b * |∫ u in (-1 : ℝ)..(s - 1), Real.exp (b * u) * f u| := by
          rw [abs_mul, abs_of_nonneg hc_exp]
          gcongr
          exact abs_add_le _ _
      _ ≤ (|φ 0| + linearDelayForcingNorm b v t) +
            c * Real.exp b * ((∫ u in (-1 : ℝ)..0, Real.exp (b * u) * |φ u|) +
              ∫ u in (0 : ℝ)..s, F u) := by
          gcongr
          exact hv_abs.trans hv_mono
      _ = (linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) +
            (c * Real.exp b) * ∫ u in (0 : ℝ)..s, F u := by
          rw [linearDelayInitNorm_def]
          ring
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hF_cont
    (mul_nonneg hc (Real.exp_pos b).le) hF_ineq t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  calc |f t| = Real.exp (-b * t) * F t := by
        simp only [F, ← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-b * t) *
          ((linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) *
            Real.exp (c * Real.exp b * t)) := by
        gcongr
    _ = (linearDelayInitNorm b c φ + linearDelayForcingNorm b v t) *
          Real.exp ((c * Real.exp b - b) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- Specialization of `nonHomLinearDelay_bound` to the linear homogeneous equation `\eqref{linzd}`
(`v ≡ 0`). -/
theorem homLinearDelay_bound
    {b c : ℝ} (hc : 0 ≤ c) {φ f : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hf : IsNonHomLinearDelaySol b c φ (fun _ ↦ 0) f)
    {t : ℝ} (ht : 0 ≤ t) :
    |f t| ≤ linearDelayInitNorm b c φ * Real.exp ((c * Real.exp b - b) * t) := by
  have h := nonHomLinearDelay_bound hc hφ continuousOn_const hf ht
  simpa [linearDelayForcingNorm_def] using h

/-- Uniqueness of solutions to the non-homogeneous linear delay equation `\eqref{non-hom}` on
`[-1, ∞)`. -/
theorem isNonHomLinearDelaySol_unique
    {b c : ℝ} {φ v f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsNonHomLinearDelaySol b c φ v f₁)
    (hf₂ : IsNonHomLinearDelaySol b c φ v f₂)
    {t : ℝ} (ht : -1 ≤ t) :
    f₁ t = f₂ t := by
  set f : ℝ → ℝ := fun s ↦ f₁ s - f₂ s
  have hf : IsNonHomLinearDelaySol b c (fun _ ↦ 0) (fun _ ↦ 0) f := by
    refine ⟨hf₁.continuousOn.sub hf₂.continuousOn, ?_, ?_⟩
    · intro s hs
      exact sub_eq_zero.mpr ((hf₁.init_eq hs).trans (hf₂.init_eq hs).symm)
    · intro s hs
      convert (hf₁.hasDerivAt hs).sub (hf₂.hasDerivAt hs) using 1
      ring
  have hzero : ∀ n : ℕ, ∀ s ∈ Set.Icc (-1 : ℝ) n, f s = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      exact hf.init_eq (by simpa using hs)
    | succ n ih =>
      intro s hs
      rcases le_total s n with hsn | hns
      · exact ih s ⟨hs.1, hsn⟩
      · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hcont : ContinuousOn (fun x ↦ Real.exp (b * x) * f x) (Set.Icc (n : ℝ) s) :=
          (Continuous.continuousOn (by fun_prop)).mul
            (hf.continuousOn.mono (icc_subset_ici (by linarith)))
        have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) s,
            HasDerivAt (fun x ↦ Real.exp (b * x) * f x) 0 x := by
          intro x hx
          have hx_pos : 0 < x := lt_of_le_of_lt hn0 hx.1
          have hx_sub : x - 1 ∈ Set.Icc (-1 : ℝ) n :=
            ⟨by linarith [hx.1], by push_cast at hs; linarith [hx.2, hs.2]⟩
          have hfx1 : f (x - 1) = 0 := ih (x - 1) hx_sub
          have hexp : HasDerivAt (fun u ↦ Real.exp (b * u)) (Real.exp (b * x) * b) x := by
            simpa using ((hasDerivAt_id x).const_mul b).exp
          refine (hexp.mul (hf.hasDerivAt hx_pos)).congr_deriv ?_
          rw [hfx1]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          hns hcont hderiv intervalIntegrable_const
        have hfn : f n = 0 := ih n ⟨by linarith, le_rfl⟩
        simp only [intervalIntegral.integral_zero, hfn, mul_zero, sub_zero] at hftc
        have hexp_ne : Real.exp (b * s) ≠ 0 := (Real.exp_pos _).ne'
        exact (mul_eq_zero.mp hftc.symm).resolve_left hexp_ne
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact sub_eq_zero.mp (hzero n t ⟨ht, hn⟩)

/-- Continuous dependence of solutions to `\eqref{non-hom}` on the initial history `φ` and
forcing function `v`. -/
theorem nonHomLinearDelay_continuous_dependence
    {b c : ℝ} (hc : 0 ≤ c) {φ₁ φ₂ v₁ v₂ f₁ f₂ : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Set.Icc (-1) 0))
    (hφ₂ : ContinuousOn φ₂ (Set.Icc (-1) 0))
    (hv₁ : ContinuousOn v₁ (Set.Ici 0))
    (hv₂ : ContinuousOn v₂ (Set.Ici 0))
    (hf₁ : IsNonHomLinearDelaySol b c φ₁ v₁ f₁)
    (hf₂ : IsNonHomLinearDelaySol b c φ₂ v₂ f₂)
    {t : ℝ} (ht : 0 ≤ t) :
    |f₁ t - f₂ t| ≤
      (linearDelayInitNorm b c (fun s ↦ φ₁ s - φ₂ s) +
        linearDelayForcingNorm b (fun s ↦ v₁ s - v₂ s) t) *
        Real.exp ((c * Real.exp b - b) * t) := by
  have hdiff : IsNonHomLinearDelaySol b c (fun s ↦ φ₁ s - φ₂ s) (fun s ↦ v₁ s - v₂ s)
      (fun s ↦ f₁ s - f₂ s) := by
    refine ⟨hf₁.continuousOn.sub hf₂.continuousOn, ?_, ?_⟩
    · intro s hs
      exact congrArg₂ (· - ·) (hf₁.init_eq hs) (hf₂.init_eq hs)
    · intro s hs
      convert (hf₁.hasDerivAt hs).sub (hf₂.hasDerivAt hs) using 1
      ring
  exact nonHomLinearDelay_bound hc (hφ₁.sub hφ₂) (hv₁.sub hv₂) hdiff ht

/-! ### Constructive counterexample to the literal inequality in `\label{est_non-hom}` -/

/-- The unadjusted initial functional written in `\label{est_non-hom}`, which omits the factor
`exp b` in front of the history integral. -/
@[expose]
noncomputable def paperInitNorm (b c : ℝ) (φ : ℝ → ℝ) : ℝ :=
  |φ 0| + c * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s|

/-- Definitional equality for `paperInitNorm`. -/
theorem paperInitNorm_def (b c : ℝ) (φ : ℝ → ℝ) :
    paperInitNorm b c φ = |φ 0| + c * ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s| :=
  rfl

/-- Constructive counterexample showing that the literal bound in `\label{est_non-hom}` with
`paperInitNorm` is false when `b > 0`, even under all standing model hypotheses (`β, γ, τ > 0`,
continuous strictly positive initial history `φ` on `[-1, 0]`, and continuous forcing `v` on
`[0, ∞)`). -/
theorem erratum_est_non_hom_counterexample :
    ∃ (β γ τ : ℝ) (φ v f : ℝ → ℝ),
      0 < β ∧ 0 < γ ∧ 0 < τ ∧
      ContinuousOn φ (Set.Icc (-1) 0) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 0, 0 < φ s) ∧
      ContinuousOn v (Set.Ici 0) ∧
      let βtilde := β * τ
      let βstar := β / (β + γ)
      let γstar := γ / (β + γ)
      let b := βtilde * βstar
      let c := βtilde * γstar
      IsNonHomLinearDelaySol b c φ v f ∧
        (paperInitNorm b c φ + linearDelayForcingNorm b v 1) *
          Real.exp ((c * Real.exp b - b) * 1) < |f 1| := by
  let φ : ℝ → ℝ := fun s ↦ 1 / 10000 + s ^ 2
  let v : ℝ → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := linearDelaySol 3 (1 / 10) φ v
  have hφ_cont : ContinuousOn φ (Set.Icc (-1) 0) := by fun_prop
  have hφ_pos : ∀ s ∈ Set.Icc (-1 : ℝ) 0, 0 < φ s := fun s _ ↦ by dsimp [φ]; positivity
  have hv_cont : ContinuousOn v (Set.Ici 0) := continuousOn_const
  have hb_eq : (30 : ℝ) * (31 / 300) * (30 / (30 + 1)) = 3 := by norm_num
  have hc_eq : (30 : ℝ) * (31 / 300) * (1 / (30 + 1)) = 1 / 10 := by norm_num
  refine ⟨30, 1, 31 / 300, φ, v, f, by norm_num, by norm_num, by norm_num,
    hφ_cont, hφ_pos, hv_cont, ?_⟩
  dsimp only
  rw [hb_eq, hc_eq]
  refine ⟨isNonHomLinearDelaySol_linearDelaySol hφ_cont hv_cont, ?_⟩
  set I : ℝ := ∫ u in (-1 : ℝ)..0, Real.exp (3 * u) * φ u
  have hI_abs : ∫ s in (-1 : ℝ)..0, Real.exp (3 * s) * |φ s| = I := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    rw [abs_of_pos (hφ_pos s hs)]
  have hf1_eq : f 1 = Real.exp (-3) / 10000 - I / 10 := by
    have hstep := linearDelaySol_step 3 (1 / 10) φ v 0 (t := 1) ⟨by norm_num, by norm_num⟩
    have hf0 : f 0 = 1 / 10000 := by
      simp [f, linearDelaySol_of_nonpos, φ]
    have hint_eq :
        ∫ s in (0 : ℝ)..1, Real.exp (3 * s) * (v s - (1 / 10) * f (s - 1)) =
          -(1 / 10) * Real.exp 3 * I := by
      have hcongr :
          ∫ s in (0 : ℝ)..1, Real.exp (3 * s) * (v s - (1 / 10) * f (s - 1)) =
            ∫ s in (0 : ℝ)..1, -(1 / 10) * Real.exp 3 * (Real.exp (3 * (s - 1)) * φ (s - 1)) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hfs : f (s - 1) = φ (s - 1) :=
          linearDelaySol_of_nonpos 3 (1 / 10) φ v (by linarith [hs.2])
        simp only [v, zero_sub, hfs]
        have hexp : Real.exp (3 * s) = Real.exp 3 * Real.exp (3 * (s - 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (3 * u) * φ u) 1]
      norm_num [I]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, mul_one] at hstep
    change Real.exp 3 * f 1 =
      f 0 + ∫ s in (0 : ℝ)..1, Real.exp (3 * s) * (v s - (1 / 10) * f (s - 1)) at hstep
    rw [hf0, hint_eq] at hstep
    calc f 1 = Real.exp (-3) * (Real.exp 3 * f 1) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (-3) * (1 / 10000 + -(1 / 10) * Real.exp 3 * I) := by rw [hstep]
      _ = Real.exp (-3) / 10000 - (Real.exp (-3) * Real.exp 3) * (I / 10) := by ring
      _ = Real.exp (-3) / 10000 - I / 10 := by
          rw [← Real.exp_add]; simp
  have hI_lower : Real.exp (-3) / 3 ≤ I := by
    have hcont1 : Continuous (fun u : ℝ ↦ Real.exp (-3) * u ^ 2) := by fun_prop
    have hcont2 : Continuous (fun u : ℝ ↦ Real.exp (3 * u) * φ u) := by fun_prop
    have hmono :
        ∫ u in (-1 : ℝ)..0, Real.exp (-3) * u ^ 2 ≤
          ∫ u in (-1 : ℝ)..0, Real.exp (3 * u) * φ u := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun u hu ↦ ?_
      have hexp : Real.exp (-3) ≤ Real.exp (3 * u) :=
        Real.exp_le_exp.mpr (by linarith [hu.1])
      have hphi : u ^ 2 ≤ φ u := by dsimp [φ]; linarith
      exact mul_le_mul hexp hphi (sq_nonneg u) (Real.exp_pos _).le
    have hpow : ∫ u in (-1 : ℝ)..0, Real.exp (-3) * u ^ 2 = Real.exp (-3) / 3 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      ring
    linarith
  have hI_pos : 0 < I := lt_of_lt_of_le (by positivity) hI_lower
  have hexp3_lt : Real.exp 3 < 25 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h3]
    nlinarith
  have hexp_rate_lt : Real.exp (((1 / 10 : ℝ) * Real.exp 3 - 3) * 1) < 2 / 3 := by
    have h_arg : ((1 / 10 : ℝ) * Real.exp 3 - 3) * 1 < -(1 / 2 : ℝ) := by linarith
    have h_lt1 : Real.exp (((1 / 10 : ℝ) * Real.exp 3 - 3) * 1) < Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_lt_exp.mpr h_arg
    have h_half : (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
      linarith
    have h_lt2 : Real.exp (-(1 / 2 : ℝ)) < 2 / 3 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith
  have h_paper_norm : paperInitNorm 3 (1 / 10) φ = 1 / 10000 + I / 10 := by
    rw [paperInitNorm_def, hI_abs]
    have h0 : |φ 0| = 1 / 10000 := by norm_num [φ]
    rw [h0]
    ring
  have h_forcing : linearDelayForcingNorm 3 v 1 = 0 := by
    simp [linearDelayForcingNorm_def, v]
  have h_one_lt : 1 < 75 * I := by
    have hmul : 1 ≤ 3 * Real.exp 3 * I := by
      calc (1 : ℝ) = Real.exp 3 * Real.exp (-3) := by
            rw [← Real.exp_add]; simp
        _ ≤ Real.exp 3 * (3 * I) := by
            gcongr
            linarith
        _ = 3 * Real.exp 3 * I := by ring
    nlinarith
  have h_lhs_lt :
      (paperInitNorm 3 (1 / 10) φ + linearDelayForcingNorm 3 v 1) *
        Real.exp (((1 / 10 : ℝ) * Real.exp 3 - 3) * 1) < (43 / 600) * I := by
    rw [h_paper_norm, h_forcing, add_zero]
    have hnorm_lt : 1 / 10000 + I / 10 < (43 / 400) * I := by linarith
    calc (1 / 10000 + I / 10) * Real.exp (((1 / 10 : ℝ) * Real.exp 3 - 3) * 1)
        < (43 / 400) * I * (2 / 3) :=
          mul_lt_mul' hnorm_lt.le hexp_rate_lt (Real.exp_pos _).le (by positivity)
      _ = (43 / 600) * I := by ring
  have h_rhs_ge : (997 / 10000) * I ≤ |f 1| := by
    have hf1_neg : f 1 ≤ -(997 / 10000) * I := by linarith
    have habs : -(f 1) ≤ |f 1| := neg_le_abs (f 1)
    linarith
  linarith

end Papers.arxiv_2206_03133
