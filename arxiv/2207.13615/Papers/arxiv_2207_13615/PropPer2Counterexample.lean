module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yukihiko Nakata, "Period two solution for a class of distributed delay differential equations",
arXiv:2207.13615v3 (2025-02-26), https://arxiv.org/abs/2207.13615v3. Original paper copyright
(c) 2022
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2207_13615.Defs
public import Papers.arxiv_2207_13615.SeparableDefs
import Papers.arxiv_2207_13615.HamiltonianODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.OrderClosed

/-!
# Counterexample to `prop:per2` Without Local Lipschitz Regularity and Non-Vacuity Witness

Constructs an explicit counterexample (`prop_per2_continuous_counterexample`) showing that the
implication `(2) → (1)` in Section 2 of `arXiv:2207.13615v3` fails when `f`
is only continuous (even with `g = id`): there exist continuous odd `f : ℝ → ℝ` and a `2`-periodic
global solution `x : ℝ → ℝ` of `IsDDESol f id Set.univ x` satisfying `x t + x (t - 1) = 0` for
all `t : ℝ`, yet `x` is not even about any `t₀ : ℝ`. Also provides a non-trivial non-vacuity
witness (`prop_per2_dde_nonvacuity`) for `prop_per2_dde_iff`.

## Main declarations

* `Papers.arxiv_2207_13615.prop_per2_continuous_counterexample`: `C^2` asymmetric `2`-periodic
  antiperiodic solution to `x'(t) = -∫_{0}^{1} f(x(t - s)) ds` with continuous odd `f`.
* `Papers.arxiv_2207_13615.prop_per2_dde_nonvacuity`: non-vacuity witness for the hypotheses
  and conclusions of `prop_per2_dde_iff` using `x(t) = cos(π t)`.

## Source correspondence

* `main.tex` (`arXiv:2207.13615v3`, 2025-02-26), Section 2,
  `\label{prop:per2}` (`main.tex:211-256`).
-/

public section

namespace Papers.arxiv_2207_13615

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

/-! ### 1. Calculus and Conditional Helpers -/

private lemma if_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

private lemma if_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-- Derivative of `u ↦ ∫ s in 0..1, g (u - s)` for a globally continuous `g : ℝ → ℝ`. -/
private lemma hasDerivAt_unit_delay {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s)) (g t - g (t - 1)) t := by
  have hd_t : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hd_t1 : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..(u - 1), g r) (g (t - 1)) t := by
    have hd_base : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g (t - 1)) (t - 1) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    simpa only [Function.comp_def, mul_one] using
      hd_base.comp t ((hasDerivAt_id' t).sub_const 1)
  have hfun : (fun u ↦ (∫ r in (0 : ℝ)..u, g r) - ∫ r in (0 : ℝ)..(u - 1), g r) =
      fun u ↦ ∫ s in (0 : ℝ)..1, g (u - s) := by
    ext u
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left g u (a := (0 : ℝ)) (b := 1)).symm
  rw [← hfun]
  exact hd_t.fun_sub hd_t1

/-- Gluing left and right derivatives at a point `a`. -/
private lemma hasDerivAt_if_le {g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (hg₁ : HasDerivAt g₁ d a) (hg₂ : HasDerivAt g₂ d a) (heq : g₁ a = g₂ a) :
    HasDerivAt (fun t ↦ if t ≤ a then g₁ t else g₂ t) d a := by
  have hleft : HasDerivWithinAt (fun t ↦ if t ≤ a then g₁ t else g₂ t) d (Set.Iic a) a :=
    hg₁.hasDerivWithinAt.congr (fun y hy ↦ if_true_of hy) (if_true_of le_rfl)
  have hright : HasDerivWithinAt (fun t ↦ if t ≤ a then g₁ t else g₂ t) d (Set.Ici a) a := by
    refine hg₂.hasDerivWithinAt.congr (fun y (hy : a ≤ y) ↦ ?_)
      (by rw [if_true_of le_rfl, heq])
    by_cases hya : y ≤ a
    · rw [if_true_of hya, le_antisymm hya hy, heq]
    · rw [if_false_of hya]
  simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright

/-- Global differentiability of a piecewise-defined function glued across `a` with matching value
and derivative. -/
private lemma hasDerivAt_piecewise_if_le {f₁ f₁' f₂ f₂' : ℝ → ℝ} {a : ℝ}
    (h₁ : ∀ t : ℝ, HasDerivAt f₁ (f₁' t) t) (h₂ : ∀ t : ℝ, HasDerivAt f₂ (f₂' t) t)
    (hval : f₁ a = f₂ a) (hderiv : f₁' a = f₂' a) (t : ℝ) :
    HasDerivAt (fun u ↦ if u ≤ a then f₁ u else f₂ u)
      (if t ≤ a then f₁' t else f₂' t) t := by
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · rw [if_true_of hlt.le]
    refine (h₁ t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u (hu : u < a)
    exact if_true_of hu.le
  · rw [if_true_of le_rfl]
    exact hasDerivAt_if_le (h₁ t) ((h₂ t).congr_deriv hderiv.symm) hval
  · rw [if_false_of hgt.not_ge]
    refine (h₂ t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u (hu : a < u)
    exact if_false_of hu.not_ge

/-! ### 2. Quintic Hermite Polynomial and Its Inverse on `[0, 1]` -/

private def hermitePoly (s : ℝ) : ℝ :=
  10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

private def hermitePolyDeriv (s : ℝ) : ℝ :=
  30 * s ^ 2 * (1 - s) ^ 2

private def hermitePolyDeriv2 (s : ℝ) : ℝ :=
  60 * s * (1 - s) * (1 - 2 * s)

private lemma continuous_hermitePoly : Continuous hermitePoly := by
  unfold hermitePoly
  fun_prop

private lemma hasDerivAt_hermitePoly (s : ℝ) :
    HasDerivAt hermitePoly (hermitePolyDeriv s) s := by
  have h := (((hasDerivAt_pow 3 s).const_mul 10).sub ((hasDerivAt_pow 4 s).const_mul 15)).add
    ((hasDerivAt_pow 5 s).const_mul 6)
  refine h.congr_deriv ?_
  dsimp only [hermitePolyDeriv]
  ring

private lemma hasDerivAt_hermitePolyDeriv (s : ℝ) :
    HasDerivAt hermitePolyDeriv (hermitePolyDeriv2 s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 30 * u ^ 2) (60 * s) s :=
    ((hasDerivAt_pow 2 s).const_mul 30).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - s) * (-1)) s := by
    have hb : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
      simpa only [zero_sub] using (hasDerivAt_id' s).const_sub 1
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hb.fun_pow 2
  have hmul : HasDerivAt hermitePolyDeriv
      (60 * s * (1 - s) ^ 2 + 30 * s ^ 2 * (2 * (1 - s) * (-1))) s := h1.mul h2
  refine hmul.congr_deriv ?_
  dsimp only [hermitePolyDeriv2]
  ring

private lemma strictMonoOn_hermitePoly : StrictMonoOn hermitePoly (Set.Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_hermitePoly.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_hermitePoly s).deriv]
  have h1 : 0 < s := hs.1
  have h2 : 0 < 1 - s := sub_pos.mpr hs.2
  dsimp only [hermitePolyDeriv]
  positivity

private lemma hermitePoly_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hermitePoly s ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono := strictMonoOn_hermitePoly.monotoneOn
  have h0 : hermitePoly 0 = 0 := by norm_num [hermitePoly]
  have h1 : hermitePoly 1 = 1 := by norm_num [hermitePoly]
  exact ⟨h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hs hs.1, h1 ▸ hmono hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

private noncomputable def hermitePolyHomeo : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 :=
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun s ↦ ⟨hermitePoly s.1, hermitePoly_mem_Icc s.2⟩
  have hφ_cont : Continuous φ :=
    (continuous_hermitePoly.comp continuous_subtype_val).subtype_mk _
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    exact Subtype.ext (strictMonoOn_hermitePoly.injOn s₁.2 s₂.2 (congrArg Subtype.val h))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    have h0 : hermitePoly 0 = 0 := by norm_num [hermitePoly]
    have h1 : hermitePoly 1 = 1 := by norm_num [hermitePoly]
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      continuous_hermitePoly.continuousOn ⟨h0.symm ▸ hu.1, h1.symm ▸ hu.2⟩
    exact ⟨⟨s, hs⟩, Subtype.ext hsu⟩
  hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

private noncomputable def hermitePolyInv (u : ℝ) : ℝ :=
  (hermitePolyHomeo.symm (Set.projIcc 0 1 zero_le_one u) : ℝ)

private lemma continuous_hermitePolyInv : Continuous hermitePolyInv :=
  continuous_subtype_val.comp
    (hermitePolyHomeo.symm.continuous.comp (LipschitzWith.projIcc zero_le_one).continuous)

private lemma hermitePolyInv_comp {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hermitePolyInv (hermitePoly s) = s := by
  have hmem : hermitePoly s ∈ Set.Icc (0 : ℝ) 1 := hermitePoly_mem_Icc hs
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (hermitePoly s) =
      hermitePolyHomeo ⟨s, hs⟩ := by
    rw [Set.projIcc_of_mem zero_le_one hmem]
    rfl
  dsimp only [hermitePolyInv]
  rw [hproj, hermitePolyHomeo.symm_apply_apply]

/-! ### 3. Continuous Odd Nonlinearity `fEx` and Asymmetric `C^2` Solution `xEx` -/

private noncomputable def fPos (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then
    -(25 / 4 : ℝ) * hermitePolyDeriv2 (hermitePolyInv (2 * v))
  else if v ≤ 1 then
    -(25 * Real.pi ^ 2 / 4) * (12 * Real.sqrt (2 * v - 1) - 16 * (2 * v - 1))
  else
    25 * Real.pi ^ 2

private noncomputable def fEx (v : ℝ) : ℝ :=
  if 0 ≤ v then fPos v else -fPos (-v)

private lemma continuous_fPos : Continuous fPos := by
  have hc1 : Continuous (fun v : ℝ ↦
      -(25 / 4 : ℝ) * hermitePolyDeriv2 (hermitePolyInv (2 * v))) := by
    have hcd : Continuous hermitePolyDeriv2 := by
      unfold hermitePolyDeriv2
      fun_prop
    exact continuous_const.mul
      (hcd.comp (continuous_hermitePolyInv.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun v : ℝ ↦
      -(25 * Real.pi ^ 2 / 4) * (12 * Real.sqrt (2 * v - 1) - 16 * (2 * v - 1))) := by
    fun_prop
  have hc23 : Continuous (fun v : ℝ ↦ if v ≤ 1 then
      -(25 * Real.pi ^ 2 / 4) * (12 * Real.sqrt (2 * v - 1) - 16 * (2 * v - 1))
      else 25 * Real.pi ^ 2) := by
    refine Continuous.if_le hc2 continuous_const continuous_id continuous_const ?_
    intro v (hv : v = 1)
    rw [hv]
    norm_num
  refine Continuous.if_le hc1 hc23 continuous_id continuous_const ?_
  intro v (hv : v = 1 / 2)
  rw [hv, if_true_of (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hinv1 : hermitePolyInv (2 * (1 / 2 : ℝ)) = 1 := by
    have h2 : (2 * (1 / 2 : ℝ)) = hermitePoly 1 := by norm_num [hermitePoly]
    rw [h2]
    exact hermitePolyInv_comp ⟨zero_le_one, le_rfl⟩
  rw [hinv1]
  norm_num [hermitePolyDeriv2]

private lemma fPos_zero : fPos 0 = 0 := by
  rw [fPos, if_true_of (by norm_num)]
  have hinv0 : hermitePolyInv (2 * (0 : ℝ)) = 0 := by
    have h0 : (2 * (0 : ℝ)) = hermitePoly 0 := by norm_num [hermitePoly]
    rw [h0]
    exact hermitePolyInv_comp ⟨le_rfl, zero_le_one⟩
  rw [hinv0]
  norm_num [hermitePolyDeriv2]

private lemma fPos_half : fPos (1 / 2) = 0 := by
  rw [fPos, if_true_of le_rfl]
  have hinv1 : hermitePolyInv (2 * (1 / 2 : ℝ)) = 1 := by
    have h2 : (2 * (1 / 2 : ℝ)) = hermitePoly 1 := by norm_num [hermitePoly]
    rw [h2]
    exact hermitePolyInv_comp ⟨zero_le_one, le_rfl⟩
  rw [hinv1]
  norm_num [hermitePolyDeriv2]

private lemma continuous_fEx : Continuous fEx := by
  refine Continuous.if_le continuous_fPos (continuous_fPos.comp continuous_neg).neg
    continuous_const continuous_id ?_
  intro v (hv : (0 : ℝ) = v)
  rw [← hv, neg_zero, fPos_zero, neg_zero]

private lemma fEx_odd (v : ℝ) : fEx (-v) = -fEx v := by
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · have h1 : 0 ≤ -v := by linarith
    have h2 : ¬ (0 ≤ v) := by linarith
    simp only [fEx, h1, h2, ite_true, ite_false, neg_neg]
  · simp only [neg_zero, fEx, le_rfl, ite_true, fPos_zero]
  · have h1 : ¬ (0 ≤ -v) := by linarith
    have h2 : 0 ≤ v := by linarith
    simp only [fEx, h1, h2, ite_true, ite_false, neg_neg]

private noncomputable def x₀ (t : ℝ) : ℝ :=
  if t ≤ 1 / 5 then (1 / 2 : ℝ) * hermitePoly (5 * t)
  else if t ≤ 3 / 5 then 1 / 2
  else if t ≤ 4 / 5 then 1 / 2 + (1 / 2) * (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 4
  else (1 / 2) * hermitePoly (5 * (1 - t))

private noncomputable def x₀' (t : ℝ) : ℝ :=
  if t ≤ 1 / 5 then (5 / 2 : ℝ) * hermitePolyDeriv (5 * t)
  else if t ≤ 3 / 5 then 0
  else if t ≤ 4 / 5 then
    10 * Real.pi * (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 3 *
      Real.cos (5 * Real.pi * (t - 3 / 5))
  else -(5 / 2 : ℝ) * hermitePolyDeriv (5 * (1 - t))

private noncomputable def x₀'' (t : ℝ) : ℝ :=
  if t ≤ 1 / 5 then (25 / 2 : ℝ) * hermitePolyDeriv2 (5 * t)
  else if t ≤ 3 / 5 then 0
  else if t ≤ 4 / 5 then
    (25 * Real.pi ^ 2 / 2) *
      (12 * (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 2 -
        16 * (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 4)
  else (25 / 2 : ℝ) * hermitePolyDeriv2 (5 * (1 - t))

private lemma hasDerivAt_x₀ (t : ℝ) : HasDerivAt x₀ (x₀' t) t := by
  have hg₁ : ∀ u : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * hermitePoly (5 * s))
      ((5 / 2 : ℝ) * hermitePolyDeriv (5 * u)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul 5
    exact (((hasDerivAt_hermitePoly (5 * u)).comp u hlin).const_mul (1 / 2)).congr_deriv
      (by ring)
  have hg₃ : ∀ u : ℝ, HasDerivAt
      (fun s ↦ 1 / 2 + (1 / 2 : ℝ) * (Real.sin (5 * Real.pi * (s - 3 / 5))) ^ 4)
      (10 * Real.pi * (Real.sin (5 * Real.pi * (u - 3 / 5))) ^ 3 *
        Real.cos (5 * Real.pi * (u - 3 / 5))) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * Real.pi * (s - 3 / 5)) (5 * Real.pi) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (3 / 5)).const_mul (5 * Real.pi)
    have hsin : HasDerivAt (fun s ↦ Real.sin (5 * Real.pi * (s - 3 / 5)))
        (Real.cos (5 * Real.pi * (u - 3 / 5)) * (5 * Real.pi)) u :=
      (Real.hasDerivAt_sin _).comp u hlin
    have hpow := (hsin.pow 4).const_mul (1 / 2 : ℝ) |>.const_add (1 / 2 : ℝ)
    refine hpow.congr_deriv ?_
    norm_num
    ring
  have hg₄ : ∀ u : ℝ, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * hermitePoly (5 * (1 - s)))
      (-(5 / 2 : ℝ) * hermitePolyDeriv (5 * (1 - u))) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * (1 - s)) (-5) u := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
        simpa only [zero_sub] using (hasDerivAt_id' u).const_sub 1
      simpa only [mul_neg_one] using hb.const_mul 5
    exact (((hasDerivAt_hermitePoly (5 * (1 - u))).comp u hlin).const_mul (1 / 2)).congr_deriv
      (by ring)
  have h34 := hasDerivAt_piecewise_if_le hg₃ hg₄
    (by
      have harg : 5 * Real.pi * (4 / 5 - 3 / 5 : ℝ) = Real.pi := by ring
      have h5 : 5 * (1 - 4 / 5 : ℝ) = 1 := by ring
      rw [harg, Real.sin_pi, h5]
      norm_num [hermitePoly])
    (by
      have harg : 5 * Real.pi * (4 / 5 - 3 / 5 : ℝ) = Real.pi := by ring
      have h5 : 5 * (1 - 4 / 5 : ℝ) = 1 := by ring
      rw [harg, Real.sin_pi, h5]
      norm_num [hermitePolyDeriv])
  have h234 := hasDerivAt_piecewise_if_le (fun u ↦ hasDerivAt_const u (1 / 2 : ℝ)) h34
    (by
      rw [if_true_of (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)]
      have harg : 5 * Real.pi * (3 / 5 - 3 / 5 : ℝ) = 0 := by ring
      rw [harg, Real.sin_zero]
      norm_num)
    (by
      rw [if_true_of (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)]
      have harg : 5 * Real.pi * (3 / 5 - 3 / 5 : ℝ) = 0 := by ring
      rw [harg, Real.sin_zero]
      norm_num)
  exact hasDerivAt_piecewise_if_le hg₁ h234
    (by
      rw [if_true_of (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)]
      have h5 : 5 * (1 / 5 : ℝ) = 1 := by ring
      rw [h5]
      norm_num [hermitePoly])
    (by
      rw [if_true_of (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)]
      have h5 : 5 * (1 / 5 : ℝ) = 1 := by ring
      rw [h5]
      norm_num [hermitePolyDeriv]) t

private lemma hasDerivAt_x₀' (t : ℝ) : HasDerivAt x₀' (x₀'' t) t := by
  have hg₁ : ∀ u : ℝ, HasDerivAt (fun s ↦ (5 / 2 : ℝ) * hermitePolyDeriv (5 * s))
      ((25 / 2 : ℝ) * hermitePolyDeriv2 (5 * u)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul 5
    exact (((hasDerivAt_hermitePolyDeriv (5 * u)).comp u hlin).const_mul (5 / 2)).congr_deriv
      (by ring)
  have hg₃ : ∀ u : ℝ, HasDerivAt
      (fun s ↦ 10 * Real.pi * (Real.sin (5 * Real.pi * (s - 3 / 5))) ^ 3 *
        Real.cos (5 * Real.pi * (s - 3 / 5)))
      ((25 * Real.pi ^ 2 / 2) *
        (12 * (Real.sin (5 * Real.pi * (u - 3 / 5))) ^ 2 -
          16 * (Real.sin (5 * Real.pi * (u - 3 / 5))) ^ 4)) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * Real.pi * (s - 3 / 5)) (5 * Real.pi) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (3 / 5)).const_mul (5 * Real.pi)
    have hsin : HasDerivAt (fun s ↦ Real.sin (5 * Real.pi * (s - 3 / 5)))
        (Real.cos (5 * Real.pi * (u - 3 / 5)) * (5 * Real.pi)) u :=
      (Real.hasDerivAt_sin _).comp u hlin
    have hcos : HasDerivAt (fun s ↦ Real.cos (5 * Real.pi * (s - 3 / 5)))
        (-Real.sin (5 * Real.pi * (u - 3 / 5)) * (5 * Real.pi)) u :=
      (Real.hasDerivAt_cos _).comp u hlin
    have hprod := ((hsin.pow 3).const_mul (10 * Real.pi)).mul hcos
    refine hprod.congr_deriv ?_
    have hsq : Real.cos (5 * Real.pi * (u - 3 / 5)) ^ 2 =
        1 - Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 2 := Real.cos_sq' _
    calc
      10 * Real.pi * (↑(3 : ℕ) * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ (3 - 1) *
            (Real.cos (5 * Real.pi * (u - 3 / 5)) * (5 * Real.pi))) *
          Real.cos (5 * Real.pi * (u - 3 / 5)) +
        10 * Real.pi * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 3 *
          (-Real.sin (5 * Real.pi * (u - 3 / 5)) * (5 * Real.pi))
          = 50 * Real.pi ^ 2 * (3 * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 2 *
              Real.cos (5 * Real.pi * (u - 3 / 5)) ^ 2 -
              Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 4) := by
            norm_num
            ring
      _ = 50 * Real.pi ^ 2 * (3 * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 2 *
              (1 - Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 2) -
              Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 4) := by rw [hsq]
      _ = (25 * Real.pi ^ 2 / 2) * (12 * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 2 -
              16 * Real.sin (5 * Real.pi * (u - 3 / 5)) ^ 4) := by ring
  have hg₄ : ∀ u : ℝ, HasDerivAt (fun s ↦ -(5 / 2 : ℝ) * hermitePolyDeriv (5 * (1 - s)))
      ((25 / 2 : ℝ) * hermitePolyDeriv2 (5 * (1 - u))) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 5 * (1 - s)) (-5) u := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) u := by
        simpa only [zero_sub] using (hasDerivAt_id' u).const_sub 1
      simpa only [mul_neg_one] using hb.const_mul 5
    exact (((hasDerivAt_hermitePolyDeriv (5 * (1 - u))).comp u hlin).const_mul
      (-(5 / 2))).congr_deriv (by ring)
  have h34 := hasDerivAt_piecewise_if_le hg₃ hg₄
    (by
      have harg : 5 * Real.pi * (4 / 5 - 3 / 5 : ℝ) = Real.pi := by ring
      have h5 : 5 * (1 - 4 / 5 : ℝ) = 1 := by ring
      rw [harg, Real.sin_pi, h5]
      norm_num [hermitePolyDeriv])
    (by
      have harg : 5 * Real.pi * (4 / 5 - 3 / 5 : ℝ) = Real.pi := by ring
      have h5 : 5 * (1 - 4 / 5 : ℝ) = 1 := by ring
      rw [harg, Real.sin_pi, h5]
      norm_num [hermitePolyDeriv2])
  have h234 := hasDerivAt_piecewise_if_le (fun u ↦ hasDerivAt_const u (0 : ℝ)) h34
    (by
      rw [if_true_of (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)]
      have harg : 5 * Real.pi * (3 / 5 - 3 / 5 : ℝ) = 0 := by ring
      rw [harg, Real.sin_zero]
      norm_num)
    (by
      rw [if_true_of (by norm_num : (3 / 5 : ℝ) ≤ 4 / 5)]
      have harg : 5 * Real.pi * (3 / 5 - 3 / 5 : ℝ) = 0 := by ring
      rw [harg, Real.sin_zero]
      norm_num)
  exact hasDerivAt_piecewise_if_le hg₁ h234
    (by
      rw [if_true_of (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)]
      have h5 : 5 * (1 / 5 : ℝ) = 1 := by ring
      rw [h5]
      norm_num [hermitePolyDeriv])
    (by
      rw [if_true_of (by norm_num : (1 / 5 : ℝ) ≤ 3 / 5)]
      have h5 : 5 * (1 / 5 : ℝ) = 1 := by ring
      rw [h5]
      norm_num [hermitePolyDeriv2]) t

private lemma x₀_zero : x₀ 0 = 0 := by
  rw [x₀, if_true_of (by norm_num), mul_zero]
  norm_num [hermitePoly]

private lemma x₀_one : x₀ 1 = 0 := by
  rw [x₀, if_false_of (by norm_num), if_false_of (by norm_num), if_false_of (by norm_num)]
  have h0 : 5 * (1 - 1 : ℝ) = 0 := by ring
  rw [h0]
  norm_num [hermitePoly]

private lemma x₀'_zero : x₀' 0 = 0 := by
  rw [x₀', if_true_of (by norm_num), mul_zero]
  norm_num [hermitePolyDeriv]

private lemma x₀'_one : x₀' 1 = 0 := by
  rw [x₀', if_false_of (by norm_num), if_false_of (by norm_num), if_false_of (by norm_num)]
  have h0 : 5 * (1 - 1 : ℝ) = 0 := by ring
  rw [h0]
  norm_num [hermitePolyDeriv]

private lemma x₀''_zero : x₀'' 0 = 0 := by
  rw [x₀'', if_true_of (by norm_num), mul_zero]
  norm_num [hermitePolyDeriv2]

private lemma x₀''_one : x₀'' 1 = 0 := by
  rw [x₀'', if_false_of (by norm_num), if_false_of (by norm_num), if_false_of (by norm_num)]
  have h0 : 5 * (1 - 1 : ℝ) = 0 := by ring
  rw [h0]
  norm_num [hermitePolyDeriv2]

private lemma x₀_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x₀ t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h1 : t ≤ 1 / 5
  · rw [x₀, if_true_of h1]
    have h5t : 5 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hp := hermitePoly_mem_Icc h5t
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · by_cases h2 : t ≤ 3 / 5
    · rw [x₀, if_false_of h1, if_true_of h2]
      norm_num
    · by_cases h3 : t ≤ 4 / 5
      · rw [x₀, if_false_of h1, if_false_of h2, if_true_of h3]
        have hs0 : (0 : ℝ) ≤ (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 4 := by positivity
        have habs : |Real.sin (5 * Real.pi * (t - 3 / 5))| ≤ 1 := Real.abs_sin_le_one _
        have hsq : (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 2 ≤ 1 := by
          nlinarith [abs_le.mp habs]
        have hs1 : (Real.sin (5 * Real.pi * (t - 3 / 5))) ^ 4 ≤ 1 := by
          nlinarith [sq_nonneg (Real.sin (5 * Real.pi * (t - 3 / 5)))]
        exact ⟨by linarith, by linarith⟩
      · rw [x₀, if_false_of h1, if_false_of h2, if_false_of h3]
        have h5t : 5 * (1 - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
        have hp := hermitePoly_mem_Icc h5t
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

private lemma x₀''_eq_neg_two_mul_fEx {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x₀'' t = -2 * fEx (x₀ t) := by
  by_cases h1 : t ≤ 1 / 5
  · have h5t : 5 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hp := hermitePoly_mem_Icc h5t
    have hx : x₀ t = (1 / 2 : ℝ) * hermitePoly (5 * t) := by rw [x₀, if_true_of h1]
    have hx_bounds : 0 ≤ x₀ t ∧ x₀ t ≤ 1 / 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hf : fEx (x₀ t) = -(25 / 4 : ℝ) * hermitePolyDeriv2 (5 * t) := by
      rw [fEx, if_true_of hx_bounds.1, fPos, if_true_of hx_bounds.2, hx]
      have h2x : 2 * ((1 / 2 : ℝ) * hermitePoly (5 * t)) = hermitePoly (5 * t) := by ring
      rw [h2x, hermitePolyInv_comp h5t]
    rw [x₀'', if_true_of h1, hf]
    ring
  · by_cases h2 : t ≤ 3 / 5
    · have hx : x₀ t = 1 / 2 := by rw [x₀, if_false_of h1, if_true_of h2]
      have hf : fEx (1 / 2 : ℝ) = 0 := by rw [fEx, if_true_of (by norm_num), fPos_half]
      rw [x₀'', if_false_of h1, if_true_of h2, hx, hf]
      ring
    · by_cases h3 : t ≤ 4 / 5
      · set θ : ℝ := 5 * Real.pi * (t - 3 / 5)
        have hx : x₀ t = 1 / 2 + (1 / 2) * (Real.sin θ) ^ 4 := by
          rw [x₀, if_false_of h1, if_false_of h2, if_true_of h3]
        have hx_le_one : x₀ t ≤ 1 := (x₀_mem_Icc ht).2
        have hx_ge_half : 1 / 2 ≤ x₀ t := by
          rw [hx]
          have : 0 ≤ (Real.sin θ) ^ 4 := by positivity
          linarith
        have hsqrt : Real.sqrt (2 * x₀ t - 1) = (Real.sin θ) ^ 2 := by
          have h2x : 2 * x₀ t - 1 = ((Real.sin θ) ^ 2) ^ 2 := by rw [hx]; ring
          rw [h2x, Real.sqrt_sq (sq_nonneg _)]
        have h2x_eq : 2 * x₀ t - 1 = (Real.sin θ) ^ 4 := by rw [hx]; ring
        have hf : fEx (x₀ t) = -(25 * Real.pi ^ 2 / 4) *
            (12 * (Real.sin θ) ^ 2 - 16 * (Real.sin θ) ^ 4) := by
          rw [fEx, if_true_of (by linarith)]
          by_cases hhalf : x₀ t ≤ 1 / 2
          · have hsin0 : Real.sin θ = 0 := by
              have hp4 : (Real.sin θ) ^ 4 = 0 := by linarith
              have hsq2 : (Real.sin θ) ^ 2 = 0 := by nlinarith
              exact sq_eq_zero_iff.mp hsq2
            have hx_half : x₀ t = 1 / 2 := le_antisymm hhalf hx_ge_half
            rw [hx_half, fPos_half, hsin0]
            ring
          · rw [fPos, if_false_of hhalf, if_true_of hx_le_one, hsqrt, h2x_eq]
        rw [x₀'', if_false_of h1, if_false_of h2, if_true_of h3, hf]
        ring
      · have h5t : 5 * (1 - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
        have hp := hermitePoly_mem_Icc h5t
        have hx : x₀ t = (1 / 2 : ℝ) * hermitePoly (5 * (1 - t)) := by
          rw [x₀, if_false_of h1, if_false_of h2, if_false_of h3]
        have hx_bounds : 0 ≤ x₀ t ∧ x₀ t ≤ 1 / 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
        have hf : fEx (x₀ t) = -(25 / 4 : ℝ) * hermitePolyDeriv2 (5 * (1 - t)) := by
          rw [fEx, if_true_of hx_bounds.1, fPos, if_true_of hx_bounds.2, hx]
          have h2x : 2 * ((1 / 2 : ℝ) * hermitePoly (5 * (1 - t))) =
              hermitePoly (5 * (1 - t)) := by ring
          rw [h2x, hermitePolyInv_comp h5t]
        rw [x₀'', if_false_of h1, if_false_of h2, if_false_of h3, hf]
        ring

private noncomputable def xEx (t : ℝ) : ℝ :=
  if Even ⌊t⌋ then x₀ (t - ⌊t⌋) else -x₀ (t - ⌊t⌋)

private lemma xEx_sub_one (t : ℝ) : xEx (t - 1) = -xEx t := by
  have harg : t - 1 - ((⌊t⌋ : ℝ) - 1) = t - ⌊t⌋ := by ring
  by_cases he : Even ⌊t⌋
  · have hne : ¬ Even (⌊t⌋ - 1) := by rwa [Int.even_sub_one, not_not]
    simp only [xEx, Int.floor_sub_one, Int.cast_sub, Int.cast_one, he, hne, harg,
      ite_true, ite_false]
  · have he1 : Even (⌊t⌋ - 1) := by rwa [Int.even_sub_one]
    simp only [xEx, Int.floor_sub_one, Int.cast_sub, Int.cast_one, he, he1, harg,
      ite_true, ite_false, neg_neg]

private lemma xEx_add_one (t : ℝ) : xEx (t + 1) = -xEx t := by
  have h := xEx_sub_one (t + 1)
  rw [add_sub_cancel_right] at h
  linarith

private lemma xEx_add_int (m : ℤ) (t : ℝ) :
    xEx (t + m) = (if Even m then (1 : ℝ) else -1) * xEx t := by
  have harg : t + m - ((⌊t⌋ : ℝ) + m) = t - ⌊t⌋ := by ring
  by_cases hm : Even m <;> by_cases hf : Even ⌊t⌋
  · have hsum : Even (⌊t⌋ + m) := (Int.even_add).mpr (iff_of_true hf hm)
    simp only [xEx, Int.floor_add_intCast, Int.cast_add, hm, hf, hsum, harg, ite_true, one_mul]
  · have hsum : ¬ Even (⌊t⌋ + m) := by rw [Int.even_add]; exact fun h ↦ hf (h.mpr hm)
    simp only [xEx, Int.floor_add_intCast, Int.cast_add, hm, hf, hsum, harg, ite_true, ite_false,
      one_mul]
  · have hsum : ¬ Even (⌊t⌋ + m) := by rw [Int.even_add]; exact fun h ↦ hm (h.mp hf)
    simp only [xEx, Int.floor_add_intCast, Int.cast_add, hm, hf, hsum, harg, ite_true, ite_false]
    ring
  · have hsum : Even (⌊t⌋ + m) := (Int.even_add).mpr (iff_of_false hf hm)
    simp only [xEx, Int.floor_add_intCast, Int.cast_add, hm, hf, hsum, harg, ite_true, ite_false]
    ring

private lemma xEx_eq_x₀_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    xEx t = x₀ t := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1, hlt⟩
    dsimp only [xEx]
    rw [hfl, Int.cast_zero, sub_zero, if_true_of Even.zero]
  · have hfl : ⌊(1 : ℝ)⌋ = 1 := Int.floor_one
    dsimp only [xEx]
    rw [hfl, Int.cast_one, sub_self, if_false_of Int.not_even_one, x₀_zero, neg_zero, x₀_one]

private lemma deriv_xEx_eq_of_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    DifferentiableAt ℝ xEx t ∧ HasDerivAt (deriv xEx) (-2 * fEx (xEx t)) t := by
  have hIoo_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt xEx (x₀' s) s := by
    intro s hs
    refine (hasDerivAt_x₀ s).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact xEx_eq_x₀_of_mem_Icc (Ioo_subset_Icc_self hu)
  have h0_deriv : HasDerivAt xEx 0 (0 : ℝ) := by
    have hright : HasDerivWithinAt xEx 0 (Set.Ici 0) (0 : ℝ) := by
      have h0 : HasDerivWithinAt x₀ 0 (Set.Ici 0) (0 : ℝ) :=
        (x₀'_zero ▸ hasDerivAt_x₀ 0).hasDerivWithinAt
      refine h0.congr_of_eventuallyEq ?_ (xEx_eq_x₀_of_mem_Icc ⟨le_rfl, zero_le_one⟩)
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one)] with u hu
      exact xEx_eq_x₀_of_mem_Icc ⟨hu.1, hu.2.le⟩
    have hleft : HasDerivWithinAt xEx 0 (Set.Iic 0) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -x₀ (s + 1)) 0 (0 : ℝ) := by
        have hb : HasDerivAt (fun s : ℝ ↦ x₀ (s + 1)) (x₀' ((0 : ℝ) + 1)) (0 : ℝ) :=
          (hasDerivAt_x₀ ((0 : ℝ) + 1)).comp_add_const (0 : ℝ) 1
        simpa only [zero_add, x₀'_one, neg_zero] using hb.fun_neg
      refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Set.Iic 0)
            (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
          with u ⟨(hu1 : u ≤ 0), (hu2 : -1 < u)⟩
        have hx : xEx u = -xEx (u + 1) := by linarith [xEx_add_one u]
        rw [hx, xEx_eq_x₀_of_mem_Icc ⟨by linarith, by linarith⟩]
      · rw [zero_add, x₀_one, neg_zero, xEx_eq_x₀_of_mem_Icc ⟨le_rfl, zero_le_one⟩, x₀_zero]
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · refine ⟨h0_deriv.differentiableAt, ?_⟩
    have hright2 : HasDerivWithinAt (deriv xEx) 0 (Set.Ici 0) (0 : ℝ) := by
      have h0 : HasDerivWithinAt x₀' 0 (Set.Ici 0) (0 : ℝ) :=
        (x₀''_zero ▸ hasDerivAt_x₀' 0).hasDerivWithinAt
      refine h0.congr_of_eventuallyEq ?_ (by rw [h0_deriv.deriv, x₀'_zero])
      filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one)] with u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · rw [h0_deriv.deriv, x₀'_zero]
      · exact (hIoo_diff u ⟨hu_pos, hu.2⟩).deriv
    have hleft2 : HasDerivWithinAt (deriv xEx) 0 (Set.Iic 0) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -x₀' (s + 1)) 0 (0 : ℝ) := by
        have hb : HasDerivAt (fun s : ℝ ↦ x₀' (s + 1)) (x₀'' ((0 : ℝ) + 1)) (0 : ℝ) :=
          (hasDerivAt_x₀' ((0 : ℝ) + 1)).comp_add_const (0 : ℝ) 1
        simpa only [zero_add, x₀''_one, neg_zero] using hb.fun_neg
      refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin (Set.Iic 0)
            (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))]
          with u ⟨(hu1 : u ≤ 0), (hu2 : -1 < u)⟩
        rcases eq_or_lt_of_le hu1 with rfl | hu_neg
        · rw [h0_deriv.deriv, zero_add, x₀'_one, neg_zero]
        · have hdu : HasDerivAt xEx (-x₀' (u + 1)) u := by
            have hd1 := ((hIoo_diff (u + 1) ⟨by linarith, by linarith⟩).comp_add_const u
              1).congr_of_eventuallyEq
              (Eventually.of_forall fun s ↦ (xEx_add_one s).symm)
            simpa only [neg_neg] using hd1.fun_neg
          exact hdu.deriv
      · rw [h0_deriv.deriv, zero_add, x₀'_one, neg_zero]
    have h2 : HasDerivAt (deriv xEx) 0 (0 : ℝ) := by
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft2.union hright2
    have hfx0 : -2 * fEx (xEx 0) = 0 := by
      rw [xEx_eq_x₀_of_mem_Icc ⟨le_rfl, zero_le_one⟩, x₀_zero, fEx, if_true_of le_rfl, fPos_zero]
      ring
    exact h2.congr_deriv hfx0.symm
  · have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, ht.2⟩
    refine ⟨(hIoo_diff t ht_Ioo).differentiableAt, ?_⟩
    have h2 : HasDerivAt (deriv xEx) (x₀'' t) t := by
      refine (hasDerivAt_x₀' t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with u hu
      exact (hIoo_diff u hu).deriv
    rw [x₀''_eq_neg_two_mul_fEx (Ioo_subset_Icc_self ht_Ioo),
      ← xEx_eq_x₀_of_mem_Icc (Ioo_subset_Icc_self ht_Ioo)] at h2
    exact h2

private lemma deriv_xEx_everywhere (t : ℝ) :
    DifferentiableAt ℝ xEx t ∧ HasDerivAt (deriv xEx) (-2 * fEx (xEx t)) t := by
  let m : ℤ := ⌊t⌋
  let u : ℝ := t - m
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  obtain ⟨hu_diff, hu_d2⟩ := deriv_xEx_eq_of_Ico hu_mem
  let ε : ℝ := if Even m then 1 else -1
  have hcongr_x : ∀ s : ℝ, ε * xEx (s - m) = xEx s := fun s ↦ by
    have hs := xEx_add_int m (s - m)
    simpa only [sub_add_cancel, ε] using hs.symm
  have hdx : HasDerivAt xEx (ε * deriv xEx u) t := by
    have hb := ((hu_diff.hasDerivAt.comp t
      ((hasDerivAt_id' t).sub_const (m : ℝ))).const_mul ε).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hcongr_x s).symm)
    exact hb.congr_deriv (by ring)
  have hderiv_fun : ∀ s : ℝ, ε * deriv xEx (s - m) = deriv xEx s := by
    intro s
    let m' : ℤ := ⌊s - m⌋
    have hu'_mem : (s - m) - m' ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    let ε' : ℝ := if Even m' then 1 else -1
    have hcongr_x' : ∀ r : ℝ, ε' * xEx (r - m') = xEx r := fun r ↦ by
      simpa only [sub_add_cancel, ε'] using (xEx_add_int m' (r - m')).symm
    have hs_diff : DifferentiableAt ℝ xEx (s - m) := by
      have hcomp' := ((deriv_xEx_eq_of_Ico hu'_mem).1.hasDerivAt.comp (s - m)
        ((hasDerivAt_id' (s - m)).sub_const (m' : ℝ))).const_mul ε'
      exact (hcomp'.congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (hcongr_x' r).symm)).differentiableAt
    have hcomp : HasDerivAt xEx (ε * deriv xEx (s - m)) s := by
      have hb := ((hs_diff.hasDerivAt.comp s
        ((hasDerivAt_id' s).sub_const (m : ℝ))).const_mul ε).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (hcongr_x r).symm)
      exact hb.congr_deriv (by ring)
    exact hcomp.deriv.symm
  have hd2 : HasDerivAt (deriv xEx) (ε * (-2 * fEx (xEx u))) t := by
    have hb := ((hu_d2.comp t ((hasDerivAt_id' t).sub_const (m : ℝ))).const_mul
      ε).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hderiv_fun s).symm)
    exact hb.congr_deriv (by ring)
  have hxt : xEx t = ε * xEx u := by
    have h := xEx_add_int m u
    simpa only [u, sub_add_cancel, ε] using h
  have hε_eq : ε * (-2 * fEx (xEx u)) = -2 * fEx (xEx t) := by
    rw [hxt]
    by_cases hm : Even m
    · simp only [ε, hm, ite_true, one_mul]
    · simp only [ε, hm, ite_false, neg_one_mul]
      rw [fEx_odd]
      ring
  exact ⟨hdx.differentiableAt, hd2.congr_deriv hε_eq⟩

private lemma isDDESol_fEx_id_xEx : IsDDESol fEx id Set.univ xEx := by
  have hx_diff : Differentiable ℝ xEx := fun t ↦ (deriv_xEx_everywhere t).1
  have hx_cont : Continuous xEx := hx_diff.continuous
  have hfx_cont : Continuous (fun t ↦ fEx (xEx t)) := continuous_fEx.comp hx_cont
  let G : ℝ → ℝ := fun t ↦ deriv xEx t + ∫ s in (0 : ℝ)..1, fEx (xEx (t - s))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have h1 := (deriv_xEx_everywhere t).2
    have h2 := hasDerivAt_unit_delay hfx_cont t
    have hodd : fEx (xEx t) - fEx (xEx (t - 1)) = 2 * fEx (xEx t) := by
      rw [xEx_sub_one t, fEx_odd]
      ring
    rw [hodd] at h2
    have hsum := h1.fun_add h2
    have hzero : -2 * fEx (xEx t) + 2 * fEx (xEx t) = 0 := by ring
    simpa only [hzero] using hsum
  have hG_const : ∀ t : ℝ, G t = G 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun u ↦ (hG_deriv u).differentiableAt)
      (fun u ↦ (hG_deriv u).deriv) t 0
  have hG_one : G 1 = -G 0 := by
    have hd1 : deriv xEx 1 = -deriv xEx 0 := by
      have hcomp := ((hx_diff ((0 : ℝ) + 1)).hasDerivAt.comp_add_const (0 : ℝ)
        1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (xEx_add_one s).symm)
      have hneg := (hx_diff 0).hasDerivAt.fun_neg
      have h0 : -deriv xEx 0 = deriv xEx ((0 : ℝ) + 1) := hneg.unique hcomp
      rw [zero_add] at h0
      linarith
    have hint1 : (∫ s in (0 : ℝ)..1, fEx (xEx (1 - s))) =
        -∫ s in (0 : ℝ)..1, fEx (xEx (0 - s)) := by
      have hcongr : (∫ s in (0 : ℝ)..1, fEx (xEx (1 - s))) =
          ∫ s in (0 : ℝ)..1, (-fEx (xEx (0 - s))) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have harg : (1 : ℝ) - s = (0 - s) + 1 := by ring
        rw [harg, xEx_add_one, fEx_odd]
      rw [hcongr, intervalIntegral.integral_neg]
    dsimp only [G]
    rw [hd1, hint1]
    ring
  have hG0 : G 0 = 0 := by
    have h10 := hG_const 1
    rw [hG_one] at h10
    linarith
  intro t
  refine ⟨Set.mem_univ _, ?_⟩
  have hGt : G t = 0 := (hG_const t).trans hG0
  have hd_eq : deriv xEx t = -id (∫ s in (0 : ℝ)..1, fEx (xEx (t - s))) := by
    dsimp only [G] at hGt
    rw [id_eq]
    linarith
  exact hd_eq ▸ (hx_diff t).hasDerivAt

private lemma x₀_eq_one_iff {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    x₀ u = 1 ↔ u = 7 / 10 := by
  by_cases h1 : u ≤ 1 / 5
  · rw [x₀, if_true_of h1]
    have h5u : 5 * u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
    have hp := hermitePoly_mem_Icc h5u
    constructor
    · intro heq; linarith [hp.2]
    · intro heq; linarith
  · by_cases h2 : u ≤ 3 / 5
    · rw [x₀, if_false_of h1, if_true_of h2]
      constructor
      · intro heq; norm_num at heq
      · intro heq; linarith
    · by_cases h3 : u ≤ 4 / 5
      · rw [x₀, if_false_of h1, if_false_of h2, if_true_of h3]
        set θ : ℝ := 5 * Real.pi * (u - 3 / 5)
        have hθ_pos : 0 < θ := mul_pos (by positivity) (by linarith)
        have hθ_le : θ ≤ Real.pi := by dsimp only [θ]; nlinarith [Real.pi_pos]
        have hsin_nonneg : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ_le
        constructor
        · intro heq
          have hpow : (Real.sin θ) ^ 4 = 1 := by linarith
          have hsq1 : (Real.sin θ) ^ 2 = 1 := by
            have hsq_nonneg : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
            nlinarith
          have hsin1 : Real.sin θ = 1 := by nlinarith
          obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.mp hsin1
          have hk_lt : (k : ℝ) < 1 / 2 := by
            have hpi : Real.pi / 2 + k * (2 * Real.pi) ≤ Real.pi := hk ▸ hθ_le
            nlinarith [Real.pi_pos]
          have hk_gt : (-1 / 4 : ℝ) < k := by
            have hpi : 0 < Real.pi / 2 + k * (2 * Real.pi) := hk ▸ hθ_pos
            nlinarith [Real.pi_pos]
          have hk0 : k = 0 := by
            have hk1 : (k : ℝ) < 1 := by linarith
            have hk2 : (-1 : ℝ) < k := by linarith
            have hlt1 : k < 1 := by exact_mod_cast hk1
            have hgt1 : -1 < k := by exact_mod_cast hk2
            omega
          rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
          have hsub : 5 * (u - 3 / 5) = 1 / 2 := by
            have hmul : Real.pi * (5 * (u - 3 / 5)) = Real.pi * (1 / 2) := by
              dsimp only [θ] at hk
              linarith
            exact mul_left_cancel₀ Real.pi_ne_zero hmul
          linarith
        · intro heq
          subst heq
          have harg : 5 * Real.pi * (7 / 10 - 3 / 5 : ℝ) = Real.pi / 2 := by ring
          dsimp only [θ]
          rw [harg, Real.sin_pi_div_two]
          norm_num
      · rw [x₀, if_false_of h1, if_false_of h2, if_false_of h3]
        have h5u : 5 * (1 - u) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith⟩
        have hp := hermitePoly_mem_Icc h5u
        constructor
        · intro heq; linarith [hp.2]
        · intro heq; linarith

private lemma xEx_eq_one_iff (t : ℝ) : xEx t = 1 ↔ Even ⌊t⌋ ∧ t - ⌊t⌋ = 7 / 10 := by
  have hu : t - ⌊t⌋ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
  dsimp only [xEx]
  by_cases he : Even ⌊t⌋
  · simp only [he, ite_true, true_and]
    exact x₀_eq_one_iff hu
  · simp only [he, ite_false, false_and, iff_false]
    have hx0 := (x₀_mem_Icc (Ico_subset_Icc_self hu)).1
    linarith

private lemma xEx_intCast (m : ℤ) : xEx m = 0 := by
  dsimp only [xEx]
  rw [Int.floor_intCast, sub_self, x₀_zero, neg_zero]
  split_ifs <;> rfl

private lemma xEx_not_even : ¬ ∃ t₀ : ℝ, ∀ t : ℝ, xEx (t₀ + t) = xEx (t₀ - t) := by
  rintro ⟨t₀, ht₀⟩
  have hx710 : xEx (7 / 10 : ℝ) = 1 := by
    rw [xEx_eq_one_iff]
    have hfl : ⌊(7 / 10 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]
    exact ⟨Even.zero, by norm_num⟩
  have hsym1 := ht₀ (7 / 10 - t₀)
  have ha1 : t₀ + (7 / 10 - t₀) = 7 / 10 := by ring
  have ha2 : t₀ - (7 / 10 - t₀) = 2 * t₀ - 7 / 10 := by ring
  rw [ha1, ha2, hx710] at hsym1
  obtain ⟨_, hfrac⟩ := (xEx_eq_one_iff (2 * t₀ - 7 / 10)).mp hsym1.symm
  let k : ℤ := ⌊2 * t₀ - 7 / 10⌋
  have hk_eq : 2 * t₀ - 2 / 5 = ((k + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hsym2 := ht₀ (2 / 5 - t₀)
  have hb1 : t₀ + (2 / 5 - t₀) = 2 / 5 := by ring
  have hb2 : t₀ - (2 / 5 - t₀) = 2 * t₀ - 2 / 5 := by ring
  rw [hb1, hb2, hk_eq, xEx_intCast] at hsym2
  have hx25 : xEx (2 / 5 : ℝ) = 1 / 2 := by
    rw [xEx_eq_x₀_of_mem_Icc ⟨by norm_num, by norm_num⟩, x₀,
      if_false_of (by norm_num), if_true_of (by norm_num)]
  linarith

/-! ### 4. Public Counterexample and Non-Vacuity Theorems -/

/-- Counterexample showing that `(2) → (1)` in `\label{prop:per2}` (Section 2 of
`arXiv:2207.13615v3`) fails when `f` is merely continuous rather than locally Lipschitz, even for
`g = id`: there exist a continuous odd function `f : ℝ → ℝ` and a `2`-periodic solution
`x : ℝ → ℝ` to `x'(t) = -∫_{0}^{1} f(x(t - s)) ds` satisfying `x t + x (t - 1) = 0` for all
`t : ℝ`, yet `x` is not even about any `t₀ : ℝ`. -/
theorem prop_per2_continuous_counterexample :
    ∃ f x : ℝ → ℝ,
      Continuous f ∧ (∀ z : ℝ, f (-z) = -f z) ∧ OddSignCond id Set.univ ∧
        Continuous (id : ℝ → ℝ) ∧ IsDDESol f id Set.univ x ∧
        (∀ t : ℝ, x t + x (t - 1) = 0) ∧ Function.Periodic x 2 ∧
        ¬ (∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t)) := by
  have hadd : ∀ t : ℝ, xEx t + xEx (t - 1) = 0 := fun t ↦ by linarith [xEx_sub_one t]
  exact ⟨fEx, xEx, continuous_fEx, fEx_odd, oddSignCond_id, continuous_id, isDDESol_fEx_id_xEx,
    hadd, periodic_two_of_add_shift_eq_const hadd, xEx_not_even⟩

/-- Non-trivial non-vacuity witness for the hypotheses and conclusions of `prop_per2_dde_iff`
using `f(u) = (π² / 2) u`, `g = id`, `D = ℝ`, and `x(t) = cos(π t)`. -/
theorem prop_per2_dde_nonvacuity :
    let f : ℝ → ℝ := fun u ↦ (Real.pi ^ 2 / 2) * u
    let g : ℝ → ℝ := id
    let D : Set ℝ := Set.univ
    let x : ℝ → ℝ := fun t ↦ Real.cos (Real.pi * t)
    LocallyLipschitzOn D f ∧
      OddSignCond g Set.univ ∧
      LocallyLipschitzOn Set.univ g ∧
      IsDDESol f g D x ∧
      IsDDESSPS f g D x ∧
      (∃ t₀ : ℝ, ∀ t : ℝ, x (t₀ + t) = x (t₀ - t)) ∧
      (∃ c : ℝ, ∀ t : ℝ, x t + x (t - 1) = c) ∧
      Function.Periodic x 2 := by
  dsimp only
  have hf_lip : LocallyLipschitzOn Set.univ (fun u : ℝ ↦ (Real.pi ^ 2 / 2) * u) := by
    let K : ℝ≥0 := Real.toNNReal (Real.pi ^ 2 / 2)
    have hL : LipschitzWith K (fun u : ℝ ↦ (Real.pi ^ 2 / 2) * u) := by
      refine LipschitzWith.of_dist_le' (α := ℝ) (β := ℝ) fun u v ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact locallyLipschitzOn_of_lipschitzOnWith hL.lipschitzOnWith
  have hg_lip : LocallyLipschitzOn Set.univ (id : ℝ → ℝ) :=
    locallyLipschitzOn_of_lipschitzOnWith LipschitzWith.id.lipschitzOnWith
  refine ⟨hf_lip, oddSignCond_id, hg_lip, isDDESol_cos_pi_witness, isDDESSPS_cos_pi_witness,
    ⟨0, fun t ↦ ?_⟩, ⟨0, isDDESSPS_cos_pi_witness.add_sub_one_eq_zero⟩,
    isDDESSPS_cos_pi_witness.periodic_two⟩
  simp only [zero_add, zero_sub, mul_neg, Real.cos_neg]

end Papers.arxiv_2207_13615

end
