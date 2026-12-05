module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Setup, Rescaling, Method of Steps, and Function Spaces for State-Dependent Delay Maps

This module formalizes the foundational definitions, equations, and complete metric function spaces
from Sections 2 and 3 of Mireles James, Motta, and Naudot (*State dependent delay maps: numerical
algorithms and dynamics of projections*, `arXiv:2211.09914`):
1. The constant-delay equation $y'(t) = F(y(t - \tau))$, the inductive method-of-steps solution on
   $[-\tau, \infty)$, and the Cubic Ikeda and Mackey--Glass illustrative nonlinearities.
2. Time rescaling $x(t) = y(\tau t)$ linking
   $y'(s) = -a y(s) + F(y(s - \tau(1 - \varepsilon y(s))))$
   to $\dot x(t) = -a\tau x(t) + \tau F(x(t - 1 + \varepsilon x(t)))$.
3. The compact-interval derivative-bounded Lipschitz class $\mathbf{C}^{0,\ell}(I)$, uniform
   supremum bounds $K_0, K_1$, the derivative supremum norm $|\cdot|_1$, and the complete metric
   space $\mathbf{C}^{0,\ell}_0([0, 1/2])$ under
   $\mathbf{d}(f, g) = \sup_{t \in (0, 1/2)} |f'(t) - g'(t)|$.

## Main declarations

* `Papers.arxiv_2211_09914.IsGlobalConstDelaySol`, `Papers.arxiv_2211_09914.methodOfStepsPiece`,
  `Papers.arxiv_2211_09914.methodOfStepsSol`,
  `Papers.arxiv_2211_09914.isGlobalConstDelaySol_methodOfStepsSol`: method of steps for constant
  delay maps.
* `Papers.arxiv_2211_09914.cubicIkedaF`, `Papers.arxiv_2211_09914.mackeyGlassF`,
  `Papers.arxiv_2211_09914.rescaleSol`,
  `Papers.arxiv_2211_09914.hasDerivAt_rescale_delay_iff`: model families and time-rescaling
  equivalence.
* `Papers.arxiv_2211_09914.C0LSet`, `Papers.arxiv_2211_09914.lipschitz_of_mem_C0LSet`,
  `Papers.arxiv_2211_09914.supAbsOn`, `Papers.arxiv_2211_09914.derivSupNorm`,
  `Papers.arxiv_2211_09914.C0LZeroSet`, `Papers.arxiv_2211_09914.C0LZeroFun`:
  function spaces and complete metric structure for $\mathbf{C}^{0,\ell}_0([0, 1/2])$.

## Source correspondence

`vn_fm_jmj_arch.tex`:
* Section `\label{sec:setup}` (Eq. `\eqref{1b}`, method of steps, Cubic Ikeda, Mackey--Glass):
  `IsGlobalConstDelaySol`, `methodOfStepsPiece`, `methodOfStepsSol`,
  `isGlobalConstDelaySol_methodOfStepsSol`, `cubicIkedaF`, `mackeyGlassF`.
* Section `\label{sec:stateDependentCase}` (Eqs. `\eqref{2}`, `\eqref{1}`, `\eqref{1bis}`,
  `\eqref{aboutMM}`, `\eqref{bnd3}`, `\eqref{k22}`, `\eqref{distt}`):
  `rescaleSol`, `hasDerivAt_rescale_delay_iff`, `C0LSet`, `supAbsOn`, `derivSupNorm`,
  `C0LZeroFun`, `instMetricSpaceC0LZeroFun`, `instCompleteSpaceC0LZeroFun`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2211_09914

/-! ### Constant-delay Cauchy problem, method of steps, and rescaling -/

/-- A function `y : ℝ → ℝ` is a global solution of the constant-delay Cauchy problem
`y'(t) = F(y(t - τ))` on `(0, ∞)` with history `y₀` on `[-τ, 0]` if `y` is continuous on
`[-τ, ∞)`, agrees with `y₀` on `[-τ, 0]`, has right derivative `F (y₀ (-τ))` at `0`, and
satisfies `HasDerivAt y (F (y (t - τ))) t` for all `t > 0`. -/
def IsGlobalConstDelaySol (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Set.Ici (-τ)) ∧ Set.EqOn y y₀ (Set.Icc (-τ) 0) ∧
    HasDerivWithinAt y (F (y₀ (-τ))) (Set.Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt y (F (y (t - τ))) t

/-- Unfolding of `IsGlobalConstDelaySol`. -/
theorem isGlobalConstDelaySol_def (F : ℝ → ℝ) (τ : ℝ) (y₀ y : ℝ → ℝ) :
    IsGlobalConstDelaySol F τ y₀ y ↔
      ContinuousOn y (Set.Ici (-τ)) ∧ Set.EqOn y y₀ (Set.Icc (-τ) 0) ∧
        HasDerivWithinAt y (F (y₀ (-τ))) (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 < t → HasDerivAt y (F (y (t - τ))) t :=
  Iff.rfl

/-- Inductive step function `y_n` of the method of steps for `y'(t) = F(y(t - τ))`:
`y_0 = y₀`, and `y_{n+1}(t) = y_n(nτ) + ∫_{nτ}^t F(y_n(s - τ)) ds`. -/
noncomputable def methodOfStepsPiece (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y₀
  | n + 1 => fun t ↦
      methodOfStepsPiece F τ y₀ n (n * τ) +
        ∫ s in (n * τ)..t, F (methodOfStepsPiece F τ y₀ n (s - τ))

/-- Unfolding of `methodOfStepsPiece` at `0`. -/
@[simp, grind =]
theorem methodOfStepsPiece_zero (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) :
    methodOfStepsPiece F τ y₀ 0 = y₀ := by
  rfl

/-- Unfolding of `methodOfStepsPiece` at `n + 1`. -/
@[simp, grind =]
theorem methodOfStepsPiece_succ (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    methodOfStepsPiece F τ y₀ (n + 1) t =
      methodOfStepsPiece F τ y₀ n (n * τ) +
        ∫ s in (n * τ)..t, F (methodOfStepsPiece F τ y₀ n (s - τ)) := by
  rfl

/-- Global piecewise method-of-steps function on `[-τ, ∞)`: uses `y_0` on `t < 0` and
`y_{n+1}` on `[nτ, (n+1)τ)` where `n = Nat.floor (t / τ)`. -/
noncomputable def methodOfStepsSol (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then y₀ t else methodOfStepsPiece F τ y₀ (Nat.floor (t / τ) + 1) t

/-- Unfolding of `methodOfStepsSol`. -/
theorem methodOfStepsSol_def (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) (t : ℝ) :
    methodOfStepsSol F τ y₀ t =
      if t < 0 then y₀ t else methodOfStepsPiece F τ y₀ (Nat.floor (t / τ) + 1) t := by
  rfl

@[simp, grind =]
theorem methodOfStepsSol_of_neg (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    methodOfStepsSol F τ y₀ t = y₀ t := by
  simp [methodOfStepsSol, ht]

@[simp, grind =]
theorem methodOfStepsSol_zero (F : ℝ → ℝ) (τ : ℝ) (y₀ : ℝ → ℝ) :
    methodOfStepsSol F τ y₀ 0 = y₀ 0 := by
  simp [methodOfStepsSol]

private lemma methodOfStepsPiece_continuousOn (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ)
    (hF : Continuous F) (hy₀ : ContinuousOn y₀ (Set.Icc (-τ) 0)) :
    ∀ n : ℕ, ContinuousOn (methodOfStepsPiece F τ y₀ n) (Set.Icc (((n : ℝ) - 1) * τ) (n * τ))
  | 0 => by simpa [sub_mul] using hy₀
  | n + 1 => by
      have ih := methodOfStepsPiece_continuousOn F hτ y₀ hF hy₀ n
      have hsub : ContinuousOn (fun s ↦ F (methodOfStepsPiece F τ y₀ n (s - τ)))
          (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := by
        refine hF.comp_continuousOn (ih.comp (continuousOn_id.sub continuousOn_const) ?_)
        intro s hs
        rw [Set.mem_Icc] at hs ⊢
        have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
        rw [hstep] at hs
        exact ⟨by linarith, by linarith⟩
      have hle : (n : ℝ) * τ ≤ ((n + 1 : ℕ) : ℝ) * τ := by
        have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
        linarith
      have hI : IntervalIntegrable (fun s ↦ F (methodOfStepsPiece F τ y₀ n (s - τ)))
          MeasureTheory.volume (n * τ) (((n + 1 : ℕ) : ℝ) * τ) :=
        hsub.intervalIntegrable_of_Icc hle
      have hcont_int : ContinuousOn
          (fun t ↦ methodOfStepsPiece F τ y₀ n (n * τ) +
            ∫ s in (n * τ)..t, F (methodOfStepsPiece F τ y₀ n (s - τ)))
          (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := by
        refine continuousOn_const.add ?_
        have hcontAt := intervalIntegral.continuousOn_primitive_interval' hI
          (a := n * τ) (by
            rw [Set.uIcc_of_le hle]
            exact ⟨le_rfl, hle⟩)
        rw [Set.uIcc_of_le hle] at hcontAt
        exact hcontAt
      have heq_sub : (((n + 1 : ℕ) : ℝ) - 1) * τ = (n : ℝ) * τ := by push_cast; ring
      have heq_fn : methodOfStepsPiece F τ y₀ (n + 1) = fun t ↦
          methodOfStepsPiece F τ y₀ n (n * τ) +
            ∫ s in (n * τ)..t, F (methodOfStepsPiece F τ y₀ n (s - τ)) := by
        ext t; exact methodOfStepsPiece_succ F τ y₀ n t
      rw [heq_sub, heq_fn]
      exact hcont_int

private lemma methodOfStepsPiece_hasDerivAt_extension (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (y₀ : ℝ → ℝ) (hF : Continuous F) (hy₀ : ContinuousOn y₀ (Set.Icc (-τ) 0)) (n : ℕ) :
    let a : ℝ := ((n : ℝ) - 1) * τ
    let b : ℝ := (n : ℝ) * τ
    have hab : a ≤ b := by dsimp [a, b]; linarith
    let g : ℝ → ℝ := fun s ↦ F (methodOfStepsPiece F τ y₀ n (Set.projIcc a b hab (s - τ)))
    Continuous g ∧ ∀ t ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ),
      HasDerivWithinAt (methodOfStepsPiece F τ y₀ (n + 1))
        (F (methodOfStepsPiece F τ y₀ n (t - τ)))
        (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) t := by
  intro a b hab g
  have ih := methodOfStepsPiece_continuousOn F hτ y₀ hF hy₀ n
  have hg_cont : Continuous g := by
    refine hF.comp (ih.comp_continuous ?_ fun s ↦ (Set.projIcc a b hab (s - τ)).2)
    exact (continuous_subtype_val.comp (continuous_projIcc (a := a) (b := b) (h := hab))).comp
      (continuous_id.sub continuous_const)
  refine ⟨hg_cont, fun t ht ↦ ?_⟩
  have hhas : HasDerivAt
      (fun u ↦ methodOfStepsPiece F τ y₀ n (n * τ) + ∫ s in (n * τ)..u, g s) (g t) t := by
    simpa using (hg_cont.integral_hasStrictDerivAt (n * τ) t).hasDerivAt.const_add
      (methodOfStepsPiece F τ y₀ n (n * τ))
  have hgt : g t = F (methodOfStepsPiece F τ y₀ n (t - τ)) := by
    dsimp [g, a, b]
    rw [Set.mem_Icc] at ht
    have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
    rw [hstep] at ht
    have hmem : t - τ ∈ Set.Icc (((n : ℝ) - 1) * τ) ((n : ℝ) * τ) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Set.projIcc_of_mem hab hmem]
  have heq : Set.EqOn (methodOfStepsPiece F τ y₀ (n + 1))
      (fun u ↦ methodOfStepsPiece F τ y₀ n (n * τ) + ∫ s in (n * τ)..u, g s)
      (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := by
    intro u hu
    rw [methodOfStepsPiece_succ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hs
    have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
    have hsm : s - τ ∈ Set.Icc (((n : ℝ) - 1) * τ) ((n : ℝ) * τ) := by
      have hu2 : u ≤ (n : ℝ) * τ + τ := hstep ▸ hu.2
      exact ⟨by linarith [hs.1], by linarith [hs.2, hu2]⟩
    dsimp [g, a, b]
    rw [Set.projIcc_of_mem hab hsm]
  exact (hgt ▸ hhas.hasDerivWithinAt).congr heq (heq ht)

private lemma methodOfStepsSol_eq_piece (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ) (n : ℕ)
    {t : ℝ} (ht1 : (n : ℝ) * τ ≤ t) (ht2 : t < ((n + 1 : ℕ) : ℝ) * τ) :
    methodOfStepsSol F τ y₀ t = methodOfStepsPiece F τ y₀ (n + 1) t := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht1
  have hnot : ¬ t < 0 := not_lt.mpr ht0
  have hfl : Nat.floor (t / τ) = n := by
    rw [Nat.floor_eq_iff (div_nonneg ht0 hτ.le)]
    refine ⟨(le_div_iff₀ hτ).mpr ht1, (div_lt_iff₀ hτ).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using ht2
  simp [methodOfStepsSol, hnot, hfl]

private lemma methodOfStepsSol_eq_piece_right (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ)
    (n : ℕ) :
    methodOfStepsSol F τ y₀ (((n + 1 : ℕ) : ℝ) * τ) =
      methodOfStepsPiece F τ y₀ (n + 1) (((n + 1 : ℕ) : ℝ) * τ) := by
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) * τ := by positivity
  have hnot : ¬ ((n + 1 : ℕ) : ℝ) * τ < 0 := not_lt.mpr hpos.le
  have hfl : Nat.floor (((n + 1 : ℕ) : ℝ) * τ / τ) = n + 1 := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Nat.floor_natCast]
  rw [methodOfStepsSol_def]
  split_ifs
  rw [hfl, methodOfStepsPiece_succ]
  simp only [Nat.cast_add, Nat.cast_one]
  have hzero : ∫ s in ((n : ℝ) + 1) * τ..((n : ℝ) + 1) * τ,
      F (methodOfStepsPiece F τ y₀ (n + 1) (s - τ)) = 0 := intervalIntegral.integral_same
  rw [hzero, add_zero]

private lemma methodOfStepsSol_eqOn_piece (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ) (n : ℕ) :
    Set.EqOn (methodOfStepsSol F τ y₀) (methodOfStepsPiece F τ y₀ (n + 1))
      (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact methodOfStepsSol_eq_piece_right F hτ y₀ n
  · exact methodOfStepsSol_eq_piece F hτ y₀ n ht.1 hlt

private lemma methodOfStepsSol_eqOn_step (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ) :
    ∀ n : ℕ, Set.EqOn (methodOfStepsSol F τ y₀) (methodOfStepsPiece F τ y₀ n)
      (Set.Icc (((n : ℝ) - 1) * τ) ((n : ℝ) * τ))
  | 0 => by
      intro t ht
      rw [Set.mem_Icc] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp
      · exact methodOfStepsSol_of_neg F τ y₀ (by simpa using hlt)
  | n + 1 => by
      have heq_sub : (((n + 1 : ℕ) : ℝ) - 1) * τ = (n : ℝ) * τ := by push_cast; ring
      rw [heq_sub]
      exact methodOfStepsSol_eqOn_piece F hτ y₀ n

/-- **Method of steps**: for continuous `F : ℝ → ℝ`, `τ > 0`, and initial history `y₀` continuous
on `[-τ, 0]`, `methodOfStepsSol F τ y₀` defines a global solution of `y'(t) = F(y(t - τ))` on
`[-τ, ∞)`. -/
theorem isGlobalConstDelaySol_methodOfStepsSol (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (y₀ : ℝ → ℝ)
    (hF : Continuous F) (hy₀ : ContinuousOn y₀ (Set.Icc (-τ) 0)) :
    IsGlobalConstDelaySol F τ y₀ (methodOfStepsSol F τ y₀) := by
  have hpiece_eq : ∀ n : ℕ, ∀ t ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ),
      methodOfStepsSol F τ y₀ t = methodOfStepsPiece F τ y₀ (n + 1) t :=
    fun n t ht ↦ methodOfStepsSol_eqOn_piece F hτ y₀ n ht
  have hcont_seg : ∀ n : ℕ, ContinuousOn (methodOfStepsSol F τ y₀)
      (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) := fun n ↦ by
    have hc := methodOfStepsPiece_continuousOn F hτ y₀ hF hy₀ (n + 1)
    rw [show (((n + 1 : ℕ) : ℝ) - 1) * τ = (n : ℝ) * τ by push_cast; ring] at hc
    exact hc.congr (fun t ht ↦ hpiece_eq n t ht)
  have hcont_nonneg : ContinuousOn (methodOfStepsSol F τ y₀) (Set.Ici 0) := by
    intro t ht
    rw [Set.mem_Ici] at ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.floor (t / τ) := ⟨_, rfl⟩
    have ht1 : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (hn ▸ Nat.floor_le (div_nonneg ht hτ.le))
    have ht2 : t < ((n + 1 : ℕ) : ℝ) * τ := by
      rw [← div_lt_iff₀ hτ, hn]
      push_cast
      exact Nat.lt_floor_add_one (t / τ)
    rcases eq_or_lt_of_le ht1 with heq | hgt
    · rw [← heq]
      rcases n with _ | m
      · rw [Nat.cast_zero, zero_mul]
        have hpos1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * τ := by positivity
        exact (hcont_seg 0 0 ⟨by simp, by positivity⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨by simp, hpos1⟩)
      · have hpos_r : (((m + 1 : ℕ) : ℝ)) * τ < (((m + 1 + 1 : ℕ) : ℝ)) * τ := by
          push_cast; linarith
        have hpos_l : (m : ℝ) * τ < (((m + 1 : ℕ) : ℝ)) * τ := by push_cast; linarith
        have hleft := (hcont_seg m (((m + 1 : ℕ) : ℝ) * τ)
          ⟨hpos_l.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨hpos_l, le_rfl⟩)
        have hright := (hcont_seg (m + 1) (((m + 1 : ℕ) : ℝ) * τ)
          ⟨le_rfl, hpos_r.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hpos_r⟩)
        have hwithin : ContinuousWithinAt (methodOfStepsSol F τ y₀)
            (Set.Iic (((m + 1 : ℕ) : ℝ) * τ) ∪ Set.Ici (((m + 1 : ℕ) : ℝ) * τ))
            (((m + 1 : ℕ) : ℝ) * τ) := hleft.union hright
        rw [Set.Iic_union_Ici] at hwithin
        exact (hwithin.continuousAt Filter.univ_mem).continuousWithinAt
    · have hmem : Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ∈ 𝓝 t :=
        Icc_mem_nhds hgt ht2
      exact ((hcont_seg n t ⟨hgt.le, ht2.le⟩).continuousAt hmem).continuousWithinAt
  have hcont_neg : ContinuousOn (methodOfStepsSol F τ y₀) (Set.Icc (-τ) 0) :=
    hy₀.congr (fun t ht ↦ methodOfStepsSol_eqOn_step F hτ y₀ 0 (by simpa using ht))
  have hcont_all : ContinuousOn (methodOfStepsSol F τ y₀) (Set.Ici (-τ)) := by
    have hunion : Set.Icc (-τ) 0 ∪ Set.Ici 0 = Set.Ici (-τ) := by
      ext t; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]; constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
      · intro ht; by_cases h0 : t ≤ 0 <;> [exact Or.inl ⟨ht, h0⟩; exact Or.inr (le_of_not_ge h0)]
    rw [← hunion]
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hnhd : Set.Icc (-τ) 0 ∈ 𝓝[Set.Icc (-τ) 0 ∪ Set.Ici 0] t :=
        mem_nhdsWithin.mpr ⟨Set.Iio 0, isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦
          hs2.elim id (fun hs2' ↦ absurd hs1 (not_lt.mpr hs2'))⟩
      refine (hcont_neg t ⟨?_, hlt.le⟩).mono_of_mem_nhdsWithin hnhd
      rcases ht with ⟨h1, _⟩ | h2
      · exact h1
      · exact absurd (h2 : (0 : ℝ) ≤ t) (not_le_of_gt hlt)
    · exact ((hcont_neg 0 ⟨by linarith, le_rfl⟩).union (hcont_nonneg 0 le_rfl))
    · have hnhd : Set.Ici 0 ∈ 𝓝[Set.Icc (-τ) 0 ∪ Set.Ici 0] t :=
        mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ ↦
          hs2.elim (fun hs2' ↦ absurd hs1 (not_lt.mpr hs2'.2)) id⟩
      exact (hcont_nonneg t hgt.le).mono_of_mem_nhdsWithin hnhd
  have hderiv_seg : ∀ n : ℕ, ∀ t ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ),
      HasDerivWithinAt (methodOfStepsSol F τ y₀)
        (F (methodOfStepsSol F τ y₀ (t - τ)))
        (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) t := fun n t ht ↦ by
    have hd := (methodOfStepsPiece_hasDerivAt_extension F hτ y₀ hF hy₀ n).2 t ht
    have hval : methodOfStepsPiece F τ y₀ n (t - τ) = methodOfStepsSol F τ y₀ (t - τ) := by
      refine (methodOfStepsSol_eqOn_step F hτ y₀ n ?_).symm
      rw [Set.mem_Icc] at ht ⊢
      have hstep : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
      have ht2' : t ≤ (n : ℝ) * τ + τ := hstep ▸ ht.2
      exact ⟨by linarith [ht.1], by linarith [ht2']⟩
    rw [hval] at hd
    exact hd.congr (methodOfStepsSol_eqOn_piece F hτ y₀ n)
      (methodOfStepsSol_eqOn_piece F hτ y₀ n ht)
  refine ⟨hcont_all, fun t ht ↦ methodOfStepsSol_eqOn_step F hτ y₀ 0 (by simpa using ht), ?_, ?_⟩
  · have hpos1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * τ := by positivity
    have hd0 := hderiv_seg 0 0 ⟨by simp, hpos1.le⟩
    have heq : methodOfStepsSol F τ y₀ (0 - τ) = y₀ (-τ) := by
      rw [zero_sub]
      exact methodOfStepsSol_of_neg F τ y₀ (by linarith)
    rw [heq] at hd0
    exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨by simp, hpos1⟩)
  · intro t ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.floor (t / τ) := ⟨_, rfl⟩
    have ht1 : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (hn ▸ Nat.floor_le (div_nonneg ht.le hτ.le))
    have ht2 : t < ((n + 1 : ℕ) : ℝ) * τ := by
      rw [← div_lt_iff₀ hτ, hn]
      push_cast
      exact Nat.lt_floor_add_one (t / τ)
    rcases eq_or_lt_of_le ht1 with heq | hgt
    · rw [← heq] at ht ⊢
      rcases n with _ | m
      · simp at ht
      · have hpos_l : (m : ℝ) * τ < (((m + 1 : ℕ) : ℝ)) * τ := by push_cast; linarith
        have hpos_r : (((m + 1 : ℕ) : ℝ)) * τ < (((m + 1 + 1 : ℕ) : ℝ)) * τ := by
          push_cast; linarith
        have hleft := (hderiv_seg m (((m + 1 : ℕ) : ℝ) * τ)
          ⟨hpos_l.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨hpos_l, le_rfl⟩)
        have hright := (hderiv_seg (m + 1) (((m + 1 : ℕ) : ℝ) * τ)
          ⟨le_rfl, hpos_r.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hpos_r⟩)
        simpa [Set.Iic_union_Ici] using hleft.union hright
    · exact (hderiv_seg n t ⟨hgt.le, ht2.le⟩).hasDerivAt (Icc_mem_nhds hgt ht2)

/-- The Cubic Ikeda nonlinearity $F(u) = u - u^3$ (Section 2). -/
def cubicIkedaF (u : ℝ) : ℝ := u - u ^ 3

/-- Unfolding of `cubicIkedaF`. -/
@[simp, grind =]
theorem cubicIkedaF_apply (u : ℝ) : cubicIkedaF u = u - u ^ 3 := by
  rfl

/-- The Mackey--Glass nonlinearity $F(u) = \beta \frac{u}{1 + u^r}$ (Section 2). -/
noncomputable def mackeyGlassF (β r u : ℝ) : ℝ := β * u / (1 + u ^ r)

/-- Unfolding of `mackeyGlassF`. -/
@[simp, grind =]
theorem mackeyGlassF_apply (β r u : ℝ) : mackeyGlassF β r u = β * u / (1 + u ^ r) := by
  rfl

/-- Time-rescaling transformation $x(t) = y(\tau t)$ (Section 3, Eq. `\eqref{2}`). -/
def rescaleSol (τ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ := y (τ * t)

/-- Unfolding of `rescaleSol`. -/
@[simp, grind =]
theorem rescaleSol_apply (τ : ℝ) (y : ℝ → ℝ) (t : ℝ) : rescaleSol τ y t = y (τ * t) := by
  rfl

/-- **Time-rescaling equivalence** (Eqs. `\eqref{2}`, `\eqref{1}`, `\eqref{withfriction}`):
for `τ > 0` and linear delay $\delta(u) = \tau(1 - \varepsilon u)$, `y` satisfies
`y'(τ t) = -a y(τ t) + F(y(τ t - δ(y(τ t))))` at `τ t` if and only if `x(t) = y(τ t)`
satisfies `x'(t) = -a τ x(t) + τ F(x(t - 1 + ε x(t)))` at `t`. -/
theorem hasDerivAt_rescale_delay_iff (F : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (a ε : ℝ)
    (y : ℝ → ℝ) (t : ℝ) :
    HasDerivAt y (-a * y (τ * t) + F (y (τ * t - τ * (1 - ε * y (τ * t))))) (τ * t) ↔
      HasDerivAt (rescaleSol τ y)
        (-a * τ * rescaleSol τ y t +
          τ * F (rescaleSol τ y (t - 1 + ε * rescaleSol τ y t))) t := by
  have harg : τ * t - τ * (1 - ε * y (τ * t)) = τ * (t - 1 + ε * y (τ * t)) := by ring
  have hrhs : (-a * y (τ * t) + F (y (τ * t - τ * (1 - ε * y (τ * t))))) * τ =
      -a * τ * rescaleSol τ y t + τ * F (rescaleSol τ y (t - 1 + ε * rescaleSol τ y t)) := by
    simp only [rescaleSol_apply, harg]; ring
  have hlhs : (-a * τ * rescaleSol τ y t +
      τ * F (rescaleSol τ y (t - 1 + ε * rescaleSol τ y t))) * τ⁻¹ =
      -a * y (τ * t) + F (y (τ * t - τ * (1 - ε * y (τ * t)))) := by
    simp only [rescaleSol_apply, harg]
    field_simp [hτ.ne']
  constructor
  · intro hy
    have hcomp := (hy.comp t (((hasDerivAt_id t).const_mul τ).congr_deriv (mul_one τ))).congr_deriv
      hrhs
    have hfn : (y ∘ fun u ↦ τ * u) = rescaleSol τ y := by
      ext u; simp [rescaleSol_apply]
    rwa [hfn] at hcomp
  · intro hx
    have hpt : τ⁻¹ * (τ * t) = t := inv_mul_cancel_left₀ hτ.ne' t
    have hx' : HasDerivAt (rescaleSol τ y)
        (-a * τ * rescaleSol τ y t +
          τ * F (rescaleSol τ y (t - 1 + ε * rescaleSol τ y t))) (τ⁻¹ * (τ * t)) := by
      rwa [hpt]
    have hcomp := (hx'.comp (τ * t)
      (((hasDerivAt_id (τ * t)).const_mul τ⁻¹).congr_deriv (mul_one τ⁻¹))).congr_deriv hlhs
    have hfn : (rescaleSol τ y ∘ fun s ↦ τ⁻¹ * s) = y := by
      ext s; simp [rescaleSol_apply, mul_inv_cancel_left₀ hτ.ne']
    rwa [hfn] at hcomp

/-! ### Function spaces `C^{0,ℓ}(I)`, norms, and `C^{0,ℓ}_0([0, 1/2])` -/

/-- The class $\mathbf{C}^{0,\ell}([a, b])$ of continuous functions `f : C(Set.Icc a b, ℝ)`
that are differentiable on `(a, b)` with `|f'(t)| ≤ ℓ` for all `t ∈ (a, b)`. -/
def C0LSet (a b : ℝ) (hab : a ≤ b) (ℓ : ℝ) : Set C(Set.Icc a b, ℝ) :=
  { f | ∀ t ∈ Set.Ioo a b,
    DifferentiableAt ℝ (fun s ↦ f (Set.projIcc a b hab s)) t ∧
      |deriv (fun s ↦ f (Set.projIcc a b hab s)) t| ≤ ℓ }

/-- Membership unfolding for `C0LSet`. -/
@[simp, grind =]
theorem mem_C0LSet_iff {a b : ℝ} {hab : a ≤ b} {ℓ : ℝ} {f : C(Set.Icc a b, ℝ)} :
    f ∈ C0LSet a b hab ℓ ↔
      ∀ t ∈ Set.Ioo a b,
        DifferentiableAt ℝ (fun s ↦ f (Set.projIcc a b hab s)) t ∧
          |deriv (fun s ↦ f (Set.projIcc a b hab s)) t| ≤ ℓ :=
  Iff.rfl

/-- Constant functions belong to `C0LSet a b hab ℓ` whenever `0 ≤ ℓ`. -/
theorem const_mem_C0LSet {a b : ℝ} (hab : a ≤ b) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c : ℝ) :
    ContinuousMap.const (Set.Icc a b) c ∈ C0LSet a b hab ℓ := by
  intro t _
  refine ⟨differentiableAt_const c, ?_⟩
  simpa using hℓ

/-- Any `f ∈ C0LSet a b hab ℓ` is `ℓ`-Lipschitz on `Set.Icc a b`. -/
theorem lipschitz_of_mem_C0LSet {a b : ℝ} {hab : a ≤ b} {ℓ : ℝ} {f : C(Set.Icc a b, ℝ)}
    (hf : f ∈ C0LSet a b hab ℓ) (x y : Set.Icc a b) :
    |f x - f y| ≤ ℓ * |x.1 - y.1| := by
  let g : ℝ → ℝ := fun s ↦ f (Set.projIcc a b hab s)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (hf t ht).1.differentiableWithinAt
  have hg_pos : ∀ t ∈ interior (Set.Icc a b), deriv g t ≤ ℓ := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (abs_le.mp (hf t ht).2).2
  have hg_neg : ∀ t ∈ interior (Set.Icc a b), deriv (-g) t ≤ ℓ := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hdn : deriv (-g) t = -deriv g t := deriv.neg
    rw [hdn]
    linarith [(abs_le.mp (hf t ht).2).1]
  have h1 : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → |g v - g u| ≤ ℓ * (v - u) :=
    fun u v hu hv huv ↦ abs_le.mpr ⟨by
      have hmn := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_cont.neg
        hg_diff.neg hg_neg u hu v hv huv
      simp only [Pi.neg_apply] at hmn
      linarith,
      (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_cont hg_diff hg_pos u hu v hv huv⟩
  have hgx : g x.1 = f x := by
    dsimp [g]; rw [Set.projIcc_of_mem hab x.2]
  have hgy : g y.1 = f y := by
    dsimp [g]; rw [Set.projIcc_of_mem hab y.2]
  rcases le_total x.1 y.1 with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x.1 y.1, ← hgx, ← hgy, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1 x.1 y.1 x.2 y.2 hxy
  · rw [← hgx, ← hgy, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1 y.1 x.1 y.2 x.2 hyx

/-- Uniform supremum norm $\sup_{|\xi| \le M} |g(\xi)|$ used for $K_0, K_1$ in Eq. `\eqref{bnd3}`.
-/
noncomputable def supAbsOn (M : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun ξ ↦ |g ξ|) '' Set.Icc (-M) M)

/-- Unfolding of `supAbsOn`. -/
theorem supAbsOn_def (M : ℝ) (g : ℝ → ℝ) :
    supAbsOn M g = sSup ((fun ξ ↦ |g ξ|) '' Set.Icc (-M) M) := by
  rfl

/-- `supAbsOn M g` is nonnegative whenever `0 ≤ M`. -/
theorem supAbsOn_nonneg {M : ℝ} (hM : 0 ≤ M) (g : ℝ → ℝ) : 0 ≤ supAbsOn M g := by
  by_cases hbdd : BddAbove ((fun ξ ↦ |g ξ|) '' Set.Icc (-M) M)
  · refine le_trans (abs_nonneg (g 0)) (le_csSup hbdd ?_)
    exact ⟨0, ⟨by linarith, hM⟩, rfl⟩
  · simp [supAbsOn, Real.sSup_of_not_bddAbove hbdd]

/-- For continuous `g`, `|g ξ| ≤ supAbsOn M g` for all `|ξ| ≤ M`. -/
theorem abs_le_supAbsOn {M : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {ξ : ℝ} (hξ : |ξ| ≤ M) : |g ξ| ≤ supAbsOn M g := by
  have hbdd : BddAbove ((fun u ↦ |g u|) '' Set.Icc (-M) M) :=
    (isCompact_Icc.image hg.abs).bddAbove
  exact le_csSup hbdd ⟨ξ, abs_le.mp hξ, rfl⟩

/-- The derivative supremum seminorm $|g|_1 = \sup_{a < t < b} |g'(t)|$ on `C(Set.Icc a b, ℝ)`. -/
noncomputable def derivSupNorm (a b : ℝ) (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) : ℝ :=
  sSup (Set.range fun t : Set.Ioo a b ↦ |deriv (fun s ↦ g (Set.projIcc a b hab s)) t.1|)

/-- Unfolding of `derivSupNorm`. -/
theorem derivSupNorm_def (a b : ℝ) (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    derivSupNorm a b hab g =
      sSup (Set.range fun t : Set.Ioo a b ↦ |deriv (fun s ↦ g (Set.projIcc a b hab s)) t.1|) := by
  rfl

/-- `derivSupNorm a b hab g` is nonnegative when `a < b`. -/
theorem derivSupNorm_nonneg {a b : ℝ} (hab : a < b) (g : C(Set.Icc a b, ℝ)) :
    0 ≤ derivSupNorm a b hab.le g := by
  by_cases hbdd : BddAbove (Set.range fun t : Set.Ioo a b ↦
      |deriv (fun s ↦ g (Set.projIcc a b hab.le s)) t.1|)
  · refine le_trans
      (abs_nonneg (deriv (fun s ↦ g (Set.projIcc a b hab.le s)) ((a + b) / 2)))
      (le_csSup hbdd ?_)
    exact ⟨⟨(a + b) / 2, by linarith, by linarith⟩, rfl⟩
  · simp [derivSupNorm, Real.sSup_of_not_bddAbove hbdd]

/-- If `|g'(t)| ≤ C` for all `t ∈ (a, b)` and `a < b`, then `derivSupNorm ≤ C`. -/
theorem derivSupNorm_le {a b : ℝ} (hab : a < b) {g : C(Set.Icc a b, ℝ)} {C : ℝ}
    (hle : ∀ t ∈ Set.Ioo a b, |deriv (fun s ↦ g (Set.projIcc a b hab.le s)) t| ≤ C) :
    derivSupNorm a b hab.le g ≤ C := by
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨⟨(a + b) / 2, by linarith, by linarith⟩, rfl⟩⟩
  · rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact hle t ht

/-- Pointwise bound `|g'(t)| ≤ derivSupNorm a b hab g` whenever the derivative is bounded on
`(a, b)`. -/
theorem le_derivSupNorm {a b : ℝ} (hab : a ≤ b) {g : C(Set.Icc a b, ℝ)}
    (hbdd : BddAbove (Set.range fun t : Set.Ioo a b ↦
      |deriv (fun s ↦ g (Set.projIcc a b hab s)) t.1|))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    |deriv (fun s ↦ g (Set.projIcc a b hab s)) t| ≤ derivSupNorm a b hab g :=
  le_csSup hbdd ⟨⟨t, ht⟩, rfl⟩

/-- Uniform norm identity `‖g‖ = sup_{t ∈ [a, b]} |g t|` for `g : C(Set.Icc a b, ℝ)`. -/
theorem norm_eq_sSup_abs {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    ‖g‖ = sSup (Set.range fun t : Set.Icc a b ↦ |g t|) := by
  let a0 : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hne : (Set.range fun t : Set.Icc a b ↦ |g t|).Nonempty := ⟨|g a0|, ⟨a0, rfl⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc a b ↦ |g t|) :=
    ⟨‖g‖, by rintro _ ⟨t, rfl⟩; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g t⟩
  refine le_antisymm ?_ (csSup_le hne (by
    rintro _ ⟨t, rfl⟩; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g t))
  have hnonneg : 0 ≤ sSup (Set.range fun t : Set.Icc a b ↦ |g t|) :=
    le_trans (abs_nonneg (g a0)) (le_csSup hbdd ⟨a0, rfl⟩)
  rw [ContinuousMap.norm_le g hnonneg]
  intro t
  simpa [Real.norm_eq_abs] using le_csSup hbdd ⟨t, rfl⟩

/-- The subset $\mathbf{C}^{0,\ell}_0([0, 1/2])$ from Eq. `\eqref{k22}`: functions in
$\mathbf{C}^{0,\ell}([0, 1/2])$ satisfying `f(0) = z₀` and `sup_{[0, 1/2]} |f| ≤ K₂`. -/
def C0LZeroSet (z₀ K₂ ℓ : ℝ) : Set C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  { f ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ |
    f ⟨0, by norm_num⟩ = z₀ ∧ ∀ t : Set.Icc (0 : ℝ) (1 / 2), |f t| ≤ K₂ }

/-- Unfolding of `C0LZeroSet`. -/
@[simp, grind =]
theorem mem_C0LZeroSet_iff {z₀ K₂ ℓ : ℝ} {f : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)} :
    f ∈ C0LZeroSet z₀ K₂ ℓ ↔
      f ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ ∧ f ⟨0, by norm_num⟩ = z₀ ∧
        ∀ t : Set.Icc (0 : ℝ) (1 / 2), |f t| ≤ K₂ :=
  Iff.rfl

/-- Elements of the function space $\mathbf{C}^{0,\ell}_0([0, 1/2])$ equipped with the derivative
supremum metric $\mathbf{d}(f, g) = \sup_{t \in (0, 1/2)} |f'(t) - g'(t)|$ (Eqs. `\eqref{k22}`,
`\eqref{distt}`). -/
@[ext]
structure C0LZeroFun (z₀ K₂ ℓ : ℝ) where
  /-- Underlying continuous function on `[0, 1/2]`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)
  /-- Membership in $\mathbf{C}^{0,\ell}([0, 1/2])$. -/
  mem_C0L : toContinuousMap ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ
  /-- Prescribed initial value at `0`. -/
  map_zero' : toContinuousMap ⟨0, by norm_num⟩ = z₀
  /-- Uniform bound `|f(t)| ≤ K₂` on `[0, 1/2]`. -/
  abs_le' : ∀ t : Set.Icc (0 : ℝ) (1 / 2), |toContinuousMap t| ≤ K₂

instance instCoeFunC0LZeroFun (z₀ K₂ ℓ : ℝ) :
    CoeFun (C0LZeroFun z₀ K₂ ℓ) (fun _ ↦ Set.Icc (0 : ℝ) (1 / 2) → ℝ) where
  coe f := f.toContinuousMap

@[simp, grind =]
theorem C0LZeroFun.coe_apply {z₀ K₂ ℓ : ℝ} (f : C0LZeroFun z₀ K₂ ℓ) (t : Set.Icc (0 : ℝ) (1 / 2)) :
    (f : Set.Icc (0 : ℝ) (1 / 2) → ℝ) t = f.toContinuousMap t := by
  rfl

@[simp, grind =]
theorem C0LZeroFun.map_zero {z₀ K₂ ℓ : ℝ} (f : C0LZeroFun z₀ K₂ ℓ) :
    f ⟨0, by norm_num⟩ = z₀ :=
  f.map_zero'

theorem C0LZeroFun.abs_le {z₀ K₂ ℓ : ℝ} (f : C0LZeroFun z₀ K₂ ℓ) (t : Set.Icc (0 : ℝ) (1 / 2)) :
    |f t| ≤ K₂ :=
  f.abs_le' t

theorem C0LZeroFun.mem_C0LZeroSet {z₀ K₂ ℓ : ℝ} (f : C0LZeroFun z₀ K₂ ℓ) :
    f.toContinuousMap ∈ C0LZeroSet z₀ K₂ ℓ :=
  ⟨f.mem_C0L, f.map_zero', f.abs_le'⟩

private lemma sub_mem_C0LSet_two {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) :
    f.toContinuousMap - g.toContinuousMap ∈ C0LSet 0 (1 / 2) (by norm_num) (2 * ℓ) := by
  intro t ht
  have hf := f.mem_C0L t ht
  have hg := g.mem_C0L t ht
  have hfun : (fun s ↦ (f.toContinuousMap - g.toContinuousMap) (Set.projIcc 0 (1 / 2)
      (by norm_num) s)) =
      (fun s ↦ f.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) -
      (fun s ↦ g.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) := rfl
  rw [hfun]
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [deriv_sub hf.1 hg.1]
  exact (abs_sub _ _).trans (by linarith [hf.2, hg.2])

private lemma sub_deriv_bddAbove {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) :
    BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      |deriv (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) :=
  ⟨2 * ℓ, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact (sub_mem_C0LSet_two f g t ht).2⟩

private lemma C0LZeroFun.ell_nonneg {z₀ K₂ ℓ : ℝ} (f : C0LZeroFun z₀ K₂ ℓ) : 0 ≤ ℓ :=
  le_trans (abs_nonneg _) (f.mem_C0L (1 / 4) (by norm_num)).2

private lemma abs_deriv_sub_comm {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) (t : ℝ) :
    |deriv (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
      (Set.projIcc 0 (1 / 2) (by norm_num) s)) t| =
      |deriv (fun s ↦ (g.toContinuousMap - f.toContinuousMap)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) t| := by
  have hfun : (fun s ↦ (f.toContinuousMap - g.toContinuousMap) (Set.projIcc 0 (1 / 2)
      (by norm_num) s)) =
      -(fun s ↦ (g.toContinuousMap - f.toContinuousMap) (Set.projIcc 0 (1 / 2)
        (by norm_num) s)) := by
    ext s; simp
  rw [hfun, deriv.neg, abs_neg]

/-- Canonical metric structure on `C0LZeroFun z₀ K₂ ℓ` given by
`dist f g = sup_{t ∈ (0, 1/2)} |f'(t) - g'(t)|` (Eq. `\eqref{distt}`). -/
noncomputable instance instMetricSpaceC0LZeroFun (z₀ K₂ ℓ : ℝ) :
    MetricSpace (C0LZeroFun z₀ K₂ ℓ) where
  dist f g := derivSupNorm 0 (1 / 2) (by norm_num) (f.toContinuousMap - g.toContinuousMap)
  dist_self f := by
    refine le_antisymm (derivSupNorm_le (by norm_num) fun t ht ↦ ?_)
      (derivSupNorm_nonneg (by norm_num) _)
    simp [sub_self]
  dist_comm f g := by
    simp only [derivSupNorm]
    refine congrArg sSup (congrArg Set.range ?_)
    ext ⟨t, ht⟩
    exact abs_deriv_sub_comm f g t
  dist_triangle f g h := by
    refine derivSupNorm_le (by norm_num) fun t ht ↦ ?_
    have hf := f.mem_C0L t ht
    have hg := g.mem_C0L t ht
    have hh := h.mem_C0L t ht
    have hdiff_fg : DifferentiableAt ℝ
        (fun s ↦ (f.toContinuousMap - g.toContinuousMap) (Set.projIcc 0 (1 / 2) (by norm_num) s))
        t := hf.1.sub hg.1
    have hdiff_gh : DifferentiableAt ℝ
        (fun s ↦ (g.toContinuousMap - h.toContinuousMap) (Set.projIcc 0 (1 / 2) (by norm_num) s))
        t := hg.1.sub hh.1
    have hsplit : deriv (fun s ↦ (f.toContinuousMap - h.toContinuousMap)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) t =
        deriv (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s)) t +
        deriv (fun s ↦ (g.toContinuousMap - h.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s)) t := by
      have hfun : (fun s ↦ (f.toContinuousMap - h.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s)) =
          (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
            (Set.projIcc 0 (1 / 2) (by norm_num) s)) +
          (fun s ↦ (g.toContinuousMap - h.toContinuousMap)
            (Set.projIcc 0 (1 / 2) (by norm_num) s)) := by
        ext s; simp
      rw [hfun, deriv_add hdiff_fg hdiff_gh]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (le_derivSupNorm (by norm_num) (sub_deriv_bddAbove f g) ht)
      (le_derivSupNorm (by norm_num) (sub_deriv_bddAbove g h) ht))
  eq_of_dist_eq_zero {f g} hdist := by
    have hle : f.toContinuousMap - g.toContinuousMap ∈ C0LSet 0 (1 / 2) (by norm_num) 0 := by
      intro t ht
      refine ⟨(f.mem_C0L t ht).1.sub (g.mem_C0L t ht).1, ?_⟩
      simpa [hdist] using le_derivSupNorm (by norm_num) (sub_deriv_bddAbove f g) ht
    ext t
    have hlip := lipschitz_of_mem_C0LSet hle t ⟨0, by norm_num⟩
    simp only [ContinuousMap.sub_apply, zero_mul, f.map_zero', g.map_zero', sub_self,
      sub_zero, abs_le, neg_zero] at hlip
    linarith [hlip.1, hlip.2]

/-- Explicit distance formula on `C0LZeroFun z₀ K₂ ℓ` (Eq. `\eqref{distt}`). -/
theorem C0LZeroFun.dist_def {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) :
    dist f g = derivSupNorm 0 (1 / 2) (by norm_num) (f.toContinuousMap - g.toContinuousMap) := by
  rfl

/-- Characterization of `dist f g ≤ C` for `f, g : C0LZeroFun z₀ K₂ ℓ`. -/
theorem C0LZeroFun.dist_le_iff {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) {C : ℝ} :
    dist f g ≤ C ↔ ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      |deriv (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) t| ≤ C := by
  rw [C0LZeroFun.dist_def]
  constructor
  · intro h t ht
    exact (le_derivSupNorm (by norm_num) (sub_deriv_bddAbove f g) ht).trans h
  · intro h
    exact derivSupNorm_le (by norm_num) h

/-- Mean-value domination `|f(t) - g(t)| ≤ (1/2) * d(f, g)` (and `‖f - g‖ ≤ (1/2) * d(f, g)`)
on `C0LZeroFun z₀ K₂ ℓ` (used in Proposition 1, Lemma 2, and Section 4.3). -/
theorem C0LZeroFun.abs_sub_le_half_dist {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    |f t - g t| ≤ (1 / 2 : ℝ) * dist f g := by
  have hmem :
      f.toContinuousMap - g.toContinuousMap ∈ C0LSet 0 (1 / 2) (by norm_num) (dist f g) := by
    intro s hs
    refine ⟨(f.mem_C0L s hs).1.sub (g.mem_C0L s hs).1, ?_⟩
    rw [C0LZeroFun.dist_def]
    exact le_derivSupNorm (by norm_num) (sub_deriv_bddAbove f g) hs
  have hlip := lipschitz_of_mem_C0LSet hmem t ⟨0, by norm_num⟩
  simp only [ContinuousMap.sub_apply, f.map_zero', g.map_zero', sub_self, sub_zero] at hlip
  have hts : |t.1| ≤ (1 / 2 : ℝ) := _root_.abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩
  exact hlip.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hts dist_nonneg)

/-- Uniform norm domination `‖f.toContinuousMap - g.toContinuousMap‖ ≤ (1/2) * dist f g`. -/
theorem C0LZeroFun.norm_sub_le_half_dist {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) :
    ‖f.toContinuousMap - g.toContinuousMap‖ ≤ (1 / 2 : ℝ) * dist f g := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) dist_nonneg)).mpr fun t ↦ ?_
  simpa [Real.norm_eq_abs] using C0LZeroFun.abs_sub_le_half_dist f g t

/-- Pointwise difference of derivatives equals `deriv (f - g)`. -/
theorem C0LZeroFun.deriv_sub {z₀ K₂ ℓ : ℝ} (f g : C0LZeroFun z₀ K₂ ℓ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    deriv (fun s ↦ (f.toContinuousMap - g.toContinuousMap)
      (Set.projIcc 0 (1 / 2) (by norm_num) s)) t =
      deriv (fun s ↦ f.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) t -
      deriv (fun s ↦ g.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) t :=
  _root_.deriv_sub (f.mem_C0L t ht).1 (g.mem_C0L t ht).1

/-- Completeness of `(C0LZeroFun z₀ K₂ ℓ, d)` (Section 3.1, line 747). -/
noncomputable instance instCompleteSpaceC0LZeroFun (z₀ K₂ ℓ : ℝ) :
    CompleteSpace (C0LZeroFun z₀ K₂ ℓ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let extU : ℕ → ℝ → ℝ := fun n s ↦
    (u n).toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)
  let extDU : ℕ → ℝ → ℝ := fun n s ↦ deriv (extU n) s
  have hU_cauchy : CauchySeq (fun n ↦ (u n).toContinuousMap) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (2 * ε) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (C0LZeroFun.norm_sub_le_half_dist (u m) (u n)).trans_lt (by
      have := hN m hm n hn
      linarith)
  obtain ⟨f, hf_tendsto⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hDU_cauchy : UniformCauchySeqOn extDU atTop (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hdt := (C0LZeroFun.dist_le_iff (u m) (u n)).mp le_rfl t ht
    rw [C0LZeroFun.deriv_sub (u m) (u n) ht] at hdt
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdt (hN m hm n hn)
  have hDU_pt : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), CauchySeq (fun n ↦ extDU n t) := fun t ht ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hDU_cauchy ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn t ht⟩
  let φ : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2) then
    Classical.choose (cauchySeq_tendsto_of_complete (hDU_pt t ht)) else 0
  have hDU_lim : TendstoUniformlyOn extDU φ atTop (Set.Ioo (0 : ℝ) (1 / 2)) := by
    refine hDU_cauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
    dsimp only [φ]
    split_ifs
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hDU_pt t ht))
  have hf_unif : TendstoUniformly (fun n x ↦ (u n).toContinuousMap x) (⇑f) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hf_tendsto
  have hU_pt : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun n ↦ extU n t) atTop (𝓝 (f (Set.projIcc 0 (1 / 2) (by norm_num) t))) :=
    fun t _ ↦ hf_unif.tendsto_at _
  have hU_hasDeriv : ∀ n : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (extU n) (extDU n t) t := fun n t ht ↦ ((u n).mem_C0L t ht).1.hasDerivAt
  have hf_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ f (Set.projIcc 0 (1 / 2) (by norm_num) s)) (φ t) t :=
    fun t ht ↦ hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hDU_lim
      (Eventually.of_forall hU_hasDeriv) hU_pt ht
  have hf_C0L : f ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ := by
    intro t ht
    refine ⟨(hf_hasDeriv t ht).differentiableAt, ?_⟩
    rw [(hf_hasDeriv t ht).deriv]
    have hspec : Tendsto (fun n ↦ extDU n t) atTop (𝓝 (φ t)) := by
      dsimp only [φ]; split_ifs
      exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hDU_pt t ht))
    have hlim : Tendsto (fun n ↦ |extDU n t|) atTop (𝓝 |φ t|) :=
      (continuous_abs.continuousAt.tendsto).comp hspec
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ ((u n).mem_C0L t ht).2)
  have hf_zero : f ⟨0, by norm_num⟩ = z₀ := by
    have h0 : Tendsto (fun n ↦ (u n).toContinuousMap ⟨0, by norm_num⟩) atTop
        (𝓝 (f ⟨0, by norm_num⟩)) := hf_unif.tendsto_at ⟨0, by norm_num⟩
    have hc : (fun n ↦ (u n).toContinuousMap ⟨0, by norm_num⟩) = fun _ ↦ z₀ := by
      ext n; exact (u n).map_zero'
    rw [hc] at h0
    exact (tendsto_const_nhds_iff.mp h0).symm
  have hf_abs : ∀ t : Set.Icc (0 : ℝ) (1 / 2), |f t| ≤ K₂ := fun t ↦ by
    have ht : Tendsto (fun n ↦ |(u n).toContinuousMap t|) atTop (𝓝 |f t|) :=
      continuous_abs.continuousAt.tendsto.comp (hf_unif.tendsto_at t)
    exact le_of_tendsto ht (Eventually.of_forall fun n ↦ (u n).abs_le' t)
  let fFun : C0LZeroFun z₀ K₂ ℓ := ⟨f, hf_C0L, hf_zero, hf_abs⟩
  refine ⟨fFun, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_ev := Metric.tendstoUniformlyOn_iff.mp hDU_lim (ε / 2) (by positivity)
  rw [eventually_atTop] at hlim_ev
  obtain ⟨N, hN⟩ := hlim_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd : dist (u n) fFun ≤ ε / 2 := by
    refine (C0LZeroFun.dist_le_iff (u n) fFun).mpr fun t ht ↦ ?_
    rw [C0LZeroFun.deriv_sub (u n) fFun ht, (hf_hasDeriv t ht).deriv]
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (hN n hn t ht).le
  linarith

end Papers.arxiv_2211_09914

end
