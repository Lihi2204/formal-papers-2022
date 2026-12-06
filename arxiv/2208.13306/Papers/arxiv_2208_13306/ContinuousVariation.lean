module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2208_13306.Model

import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous One-Dimensional Parameter Variation and Periodic Trapping

Continuous periodic parameter variation in the one-dimensional replicator equation, including the
quotient-clearing identity for `(x(t) - a^*(t)) \dot{a}^*(t) \ge 0`, the impossibility theorem and
concrete sinusoidal counterexample showing that pointwise phase-alignment cannot hold globally for
non-constant differentiable periodic `a^*(t)`, and the unconditional existence of a global
`T`-periodic solution strictly trapped inside `(p₀, p₁)` via the Poincaré period map, proved under
standard Lean axioms.

## Main declarations

* `continuousAlignCond`, `continuousAlignCond_div_iff`
* `not_continuousAlign_on_Ici_of_periodic_nonconst`, `not_continuousAlign_of_periodic_nonconst`,
  `not_continuousAlignCond_of_periodic_nonconst`, `sinusoidal_continuousAlignCond_counterexample`
* `exists_periodic_trapped_oneDimReplicator`, `exists_periodic_trapped_sinusoidal`

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  Section 3.4 (`main.tex:537-555`).

## Formalization Notes

* Section 3.4 (`main.tex:541-554`): the inequality
  `(x(t) - a^*(t)) \dot{a}^*(t) \ge 0` cannot hold along any forward-time `[t₀, ∞)` or global
  solution of `\dot{x} = x(1 - x)(a(t) x - b(t))` when `a^*(t) = b(t) / a(t)` is differentiable,
  `T`-periodic (`T > 0`), and non-constant (`not_continuousAlign_on_Ici_of_periodic_nonconst`,
  `not_continuousAlign_of_periodic_nonconst`, concrete witness
  `sinusoidal_continuousAlignCond_counterexample`). The intended trapping nevertheless holds
  unconditionally: for any continuous `T`-periodic `a, b` with `0 < b(t) < a(t)` whose
  threshold `b(t) / a(t) ∈ [p₀, p₁] ⊂ (0, 1)` is strictly above `p₀` and strictly below `p₁` at
  some times, there exists a global `T`-periodic solution strictly inside `(p₀, p₁)`
  (`exists_periodic_trapped_oneDimReplicator`).
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Metric Set Topology
open scoped NNReal

/-- Phase-alignment and trapping condition `(x t - aStar t) * deriv aStar t ≥ 0` and
`p₀ < x t < p₁` for all `t : ℝ`. -/
def continuousAlignCond (aStar x : ℝ → ℝ) (p₀ p₁ : ℝ) : Prop :=
  ∀ t, 0 ≤ (x t - aStar t) * deriv aStar t ∧ p₀ < x t ∧ x t < p₁

theorem continuousAlignCond_def (aStar x : ℝ → ℝ) (p₀ p₁ : ℝ) :
    continuousAlignCond aStar x p₀ p₁ =
      (∀ t, 0 ≤ (x t - aStar t) * deriv aStar t ∧ p₀ < x t ∧ x t < p₁) := by rfl

@[simp, grind =]
theorem continuousAlignCond_iff {aStar x : ℝ → ℝ} {p₀ p₁ : ℝ} :
    continuousAlignCond aStar x p₀ p₁ ↔
      ∀ t, 0 ≤ (x t - aStar t) * deriv aStar t ∧ p₀ < x t ∧ x t < p₁ := by rfl

/-- Substituting `aStar t = b t / a t` with `a t > 0` clears the positive denominator `a t ^ 3`
in `continuousAlignCond`. -/
theorem continuousAlignCond_div_iff {a b a' b' x : ℝ → ℝ} {p₀ p₁ : ℝ}
    (ha : ∀ t, 0 < a t) (hda : ∀ t, HasDerivAt a (a' t) t) (hdb : ∀ t, HasDerivAt b (b' t) t) :
    continuousAlignCond (fun t ↦ b t / a t) x p₀ p₁ ↔
      ∀ t, 0 ≤ (a t * x t - b t) * (b' t * a t - a' t * b t) ∧ p₀ < x t ∧ x t < p₁ := by
  simp only [continuousAlignCond_iff]; refine forall_congr' fun t ↦ and_congr_left fun _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ b s / a s) ((b' t * a t - b t * a' t) / a t ^ 2) t :=
    (hdb t).div (hda t) (ha t).ne'
  have hden : 0 < a t ^ 3 := pow_pos (ha t) 3
  rw [show (x t - b t / a t) * deriv (fun s ↦ b s / a s) t =
      ((a t * x t - b t) * (b' t * a t - a' t * b t)) / a t ^ 3 by
    rw [hd.deriv]; have := (ha t).ne'; field_simp]
  exact ⟨fun h ↦ by simpa [div_mul_cancel₀ _ hden.ne'] using mul_nonneg h hden.le,
    fun h ↦ div_nonneg h hden.le⟩

private lemma isConstantOn_of_hasDerivAt_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (hd : ∀ t ∈ interior I, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  have hm := monotoneOn_of_deriv_nonneg hI hf
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ le_of_eq (hd r hr).deriv.symm)
  have hmn := monotoneOn_of_deriv_nonneg hI hf.neg
    (fun r hr ↦ (hd r hr).neg.differentiableAt.differentiableWithinAt)
    (fun r hr ↦ le_of_eq (by simpa using (hd r hr).neg.deriv.symm))
  rcases le_total s t with h | h
  · exact le_antisymm (hm hs ht h) (neg_le_neg_iff.mp (hmn hs ht h))
  · exact le_antisymm (neg_le_neg_iff.mp (hmn ht hs h)) (hm ht hs h)

private lemma periodic_mod_Icc {T : ℝ} (hT : 0 < T) (t₀ t : ℝ) :
    let r : ℝ := t - ⌊(t - t₀) / T⌋ * T
    r ∈ Icc t₀ (t₀ + T) ∧ ∀ (f : ℝ → ℝ), Function.Periodic f T → f r = f t := by
  intro r
  exact ⟨⟨by have := (le_div_iff₀ hT).mp (Int.floor_le ((t - t₀) / T)); linarith,
    by have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((t - t₀) / T)); linarith⟩,
    fun f hf ↦ (show t + ((-⌊(t - t₀) / T⌋ : ℤ) : ℝ) * T = r by push_cast; ring) ▸
      hf.int_mul (-⌊(t - t₀) / T⌋) t⟩

private lemma periodic_const_of_monotoneOn {f : ℝ → ℝ} {T t₀ : ℝ} (hT : 0 < T)
    (hf : Function.Periodic f T) (hmono : MonotoneOn f (Ici t₀)) (t₁ t₂ : ℝ) : f t₁ = f t₂ := by
  have h1 := periodic_mod_Icc hT t₀ t₁; have h2 := periodic_mod_Icc hT t₀ t₂
  rw [← h1.2 f hf, ← h2.2 f hf]
  suffices ∀ x₀ x₁, t₀ ≤ x₀ → x₀ ≤ x₁ → f x₀ = f x₁ by
    rcases le_total (t₁ - ⌊(t₁ - t₀) / T⌋ * T) (t₂ - ⌊(t₂ - t₀) / T⌋ * T) with h | h
    · exact this _ _ h1.1.1 h
    · exact (this _ _ h2.1.1 h).symm
  intro x₀ x₁ hx₀ hle; obtain ⟨k, hk⟩ := exists_nat_gt ((x₁ - x₀) / T)
  have hbound : x₁ ≤ x₀ + (k : ℝ) * T := by
    have hk' : x₁ - x₀ < (k : ℝ) * T := (div_lt_iff₀ hT).mp hk
    linarith
  have hx₀k : t₀ ≤ x₀ + (k : ℝ) * T := by linarith [mul_nonneg (Nat.cast_nonneg k) hT.le]
  exact le_antisymm (hmono hx₀ (hx₀.trans hle) hle)
    ((hmono (hx₀.trans hle) hx₀k hbound).trans_eq (hf.nat_mul k x₀))

/-- No forward-time solution `x` on `[t₀, ∞)` of the continuously varying one-dimensional
replicator equation can satisfy `0 ≤ (x t - b t / a t) * deriv (b / a) t` for all `t ≥ t₀` when
`b / a` is differentiable, `T`-periodic (`T > 0`), and non-constant. -/
theorem not_continuousAlign_on_Ici_of_periodic_nonconst {a b x : ℝ → ℝ} {T t₀ : ℝ}
    (hT : 0 < T) (ha_diff : Differentiable ℝ a) (hb_diff : Differentiable ℝ b)
    (hab : ∀ t, 0 < b t ∧ b t < a t) (hper : Function.Periodic (fun t ↦ b t / a t) T)
    (hnc : ∃ t₁ t₂, b t₁ / a t₁ ≠ b t₂ / a t₂)
    (hx_ode : ∀ t ≥ t₀, HasDerivAt x (oneDimReplicatorVec (a t) (b t) (x t)) t) :
    ¬ ∀ t ≥ t₀, 0 ≤ (x t - b t / a t) * deriv (fun s ↦ b s / a s) t := by
  intro halign; let aStar : ℝ → ℝ := fun t ↦ b t / a t
  have ha_pos : ∀ t, 0 < a t := fun t ↦ lt_trans (hab t).1 (hab t).2
  have haStar_diff : Differentiable ℝ aStar := hb_diff.div ha_diff fun t ↦ (ha_pos t).ne'
  have hx_contOn : ContinuousOn x (Ici t₀) := fun t ht ↦
    (hx_ode t ht).continuousAt.continuousWithinAt
  have hmax_cont : Continuous fun s : ℝ ↦ x (max t₀ s) :=
    hx_contOn.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left t₀ s
  let u : ℝ → ℝ := fun t ↦ x t - aStar t
  let g : ℝ → ℝ := fun t ↦ x (max t₀ t) * (1 - x (max t₀ t)) * a (max t₀ t)
  have hg_cont : Continuous g :=
    (hmax_cont.mul (continuous_const.sub hmax_cont)).mul
      (ha_diff.continuous.comp (continuous_const.max continuous_id))
  let E : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in t₀..t, g s)
  have hE : ∀ t, HasDerivAt E (-g t * E t) t := fun t ↦ by
    simpa [E, mul_comm] using (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable t₀ t) (hg_cont.stronglyMeasurableAtFilter _ _)
      hg_cont.continuousAt).neg.exp
  have hx_eq : ∀ t ≥ t₀, oneDimReplicatorVec (a t) (b t) (x t) = g t * u t := fun t ht ↦ by
    have := (ha_pos t).ne'
    simp only [oneDimReplicatorVec_apply, g, u, aStar, max_eq_right ht]; field_simp
  have hW : ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (E s * u s) ^ 2) (-2 * E t ^ 2 * (u t * deriv aStar t)) t :=
    fun t ht ↦ by
      have hx' := hx_ode t ht; rw [hx_eq t ht] at hx'
      have hmul : HasDerivAt (fun s ↦ E s * u s)
          ((-g t * E t) * u t + E t * (g t * u t - deriv aStar t)) t :=
        (hE t).mul (hx'.sub (haStar_diff t).hasDerivAt)
      have hEu : HasDerivAt (fun s ↦ E s * u s) (-E t * deriv aStar t) t :=
        hmul.congr_deriv (by ring)
      exact (hEu.pow 2).congr_deriv (by ring)
  have hW_anti : AntitoneOn (fun s ↦ (E s * u s) ^ 2) (Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hW t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; exact (hW t ht.le).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hW t ht.le).deriv]
        nlinarith [sq_nonneg (E t), halign t ht.le]
  obtain ⟨t₁, t₂, hne⟩ := hnc
  by_cases hzero : ∃ t ≥ t₀, u t = 0
  · obtain ⟨t_z, htz, ht₀⟩ := hzero
    have hu0 : ∀ t ≥ t_z, u t = 0 := fun t ht ↦ by
      have hle := hW_anti htz (htz.trans ht) ht
      dsimp only at hle; rw [ht₀, mul_zero, zero_pow two_ne_zero] at hle
      exact (show E t = 0 ∨ u t = 0 by simpa using hle).resolve_left (Real.exp_pos _).ne'
    have hderiv0 : ∀ t ∈ interior (Ici t_z), HasDerivAt aStar 0 t := by
      rw [interior_Ici]; intro t ht
      have hx' := hx_ode t (htz.trans ht.le)
      rw [hx_eq t (htz.trans ht.le), hu0 t ht.le, mul_zero] at hx'
      exact hx'.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        have h0 := hu0 s hs.le; dsimp only [u] at h0; linarith)
    have h1 := periodic_mod_Icc hT t_z t₁; have h2 := periodic_mod_Icc hT t_z t₂
    change aStar t₁ ≠ aStar t₂ at hne
    rw [← h1.2 aStar hper, ← h2.2 aStar hper] at hne
    exact hne (isConstantOn_of_hasDerivAt_zero (convex_Ici t_z)
      haStar_diff.continuous.continuousOn hderiv0 h1.1.1 h2.1.1)
  · push Not at hzero
    have hu_cont : ContinuousOn u (Ici t₀) := hx_contOn.sub haStar_diff.continuous.continuousOn
    have hsign : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici t₀) → (∀ t ≥ t₀, f t ≠ 0) →
        0 < f t₀ → ∀ t ≥ t₀, 0 < f t := fun hf hnz hf0 t ht ↦ by
      by_contra hle; push Not at hle
      obtain ⟨c, hc_mem, hc⟩ :=
        intermediate_value_Icc' ht (hf.mono Icc_subset_Ici_self) ⟨hle, hf0.le⟩
      exact hnz c hc_mem.1 hc
    rcases lt_or_gt_of_ne (hzero t₀ le_rfl) with h0 | h0
    · have hanti : AntitoneOn aStar (Ici t₀) := antitoneOn_of_deriv_nonpos (convex_Ici t₀)
        haStar_diff.continuous.continuousOn
        (fun t _ ↦ haStar_diff.differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Ici] at ht
          by_contra hp; push Not at hp
          have hu_neg : 0 < -u t := hsign hu_cont.neg (fun s hs ↦ neg_ne_zero.mpr (hzero s hs))
            (neg_pos.mpr h0) t ht.le
          linarith [mul_neg_of_neg_of_pos (neg_pos.mp hu_neg) hp, halign t ht.le]
      have hneg_per : Function.Periodic (fun t ↦ -aStar t) T := fun t ↦ by
        simpa [aStar] using congrArg Neg.neg (hper t)
      exact hne (neg_inj.mp (periodic_const_of_monotoneOn hT hneg_per hanti.neg t₁ t₂))
    · have hmono : MonotoneOn aStar (Ici t₀) := monotoneOn_of_deriv_nonneg (convex_Ici t₀)
        haStar_diff.continuous.continuousOn
        (fun t _ ↦ haStar_diff.differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Ici] at ht
          by_contra hn; push Not at hn
          linarith [mul_neg_of_pos_of_neg (hsign hu_cont hzero h0 t ht.le) hn, halign t ht.le]
      exact hne (periodic_const_of_monotoneOn hT hper hmono t₁ t₂)

/-- No global solution `x` of the continuously varying one-dimensional replicator equation can
satisfy `0 ≤ (x t - b t / a t) * deriv (b / a) t` everywhere when `b / a` is differentiable,
`T`-periodic (`T > 0`), and non-constant. -/
theorem not_continuousAlign_of_periodic_nonconst {a b x : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ha_diff : Differentiable ℝ a) (hb_diff : Differentiable ℝ b)
    (hab : ∀ t, 0 < b t ∧ b t < a t) (hper : Function.Periodic (fun t ↦ b t / a t) T)
    (hnc : ∃ t₁ t₂, b t₁ / a t₁ ≠ b t₂ / a t₂)
    (hx_ode : ∀ t, HasDerivAt x (oneDimReplicatorVec (a t) (b t) (x t)) t) :
    ¬ ∀ t, 0 ≤ (x t - b t / a t) * deriv (fun s ↦ b s / a s) t := fun h ↦
  not_continuousAlign_on_Ici_of_periodic_nonconst (t₀ := 0) hT ha_diff hb_diff hab hper hnc
    (fun t _ ↦ hx_ode t) (fun t _ ↦ h t)

/-- Immediate corollary: `continuousAlignCond` fails for every global solution `x` whenever
`b / a` is differentiable, `T`-periodic (`T > 0`), and non-constant. -/
theorem not_continuousAlignCond_of_periodic_nonconst {a b x : ℝ → ℝ} {T p₀ p₁ : ℝ}
    (hT : 0 < T) (ha_diff : Differentiable ℝ a) (hb_diff : Differentiable ℝ b)
    (hab : ∀ t, 0 < b t ∧ b t < a t) (hper : Function.Periodic (fun t ↦ b t / a t) T)
    (hnc : ∃ t₁ t₂, b t₁ / a t₁ ≠ b t₂ / a t₂)
    (hx_ode : ∀ t, HasDerivAt x (oneDimReplicatorVec (a t) (b t) (x t)) t) :
    ¬ continuousAlignCond (fun t ↦ b t / a t) x p₀ p₁ := fun h ↦
  not_continuousAlign_of_periodic_nonconst hT ha_diff hb_diff hab hper hnc hx_ode fun t ↦ (h t).1

/-- Concrete sinusoidal counterexample (`a(t) = 3`, `b(t) = 3/2 + (1/6) sin t`, `T = 2π`,
`p₀ = 4/9`, `p₁ = 5/9`): all positivity, `2π`-periodicity, and `[p₀, p₁]` range/attainment
conditions hold, yet no global solution satisfies `continuousAlignCond`. -/
theorem sinusoidal_continuousAlignCond_counterexample :
    let a : ℝ → ℝ := fun _ ↦ 3
    let b : ℝ → ℝ := fun t ↦ 3 / 2 + (1 / 6) * Real.sin t
    let aStar : ℝ → ℝ := fun t ↦ b t / a t
    (∀ t, 0 < b t ∧ b t < a t) ∧ Function.Periodic aStar (2 * Real.pi) ∧
    (∀ t, (4 / 9 : ℝ) ≤ aStar t ∧ aStar t ≤ 5 / 9) ∧
    aStar (-(Real.pi / 2)) = 4 / 9 ∧ aStar (Real.pi / 2) = 5 / 9 ∧
    ∀ x : ℝ → ℝ, (∀ t, HasDerivAt x (oneDimReplicatorVec (a t) (b t) (x t)) t) →
      ¬ continuousAlignCond aStar x (4 / 9) (5 / 9) := by
  intro a b aStar
  have hab : ∀ t, 0 < b t ∧ b t < a t := fun t ↦ by
    constructor <;> dsimp only [a, b] <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]
  have hper : Function.Periodic aStar (2 * Real.pi) := fun t ↦ by
    dsimp only [aStar, a, b]; rw [Real.sin_periodic t]
  have hlo : aStar (-(Real.pi / 2)) = 4 / 9 := by
    dsimp only [aStar, a, b]; rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num
  have hhi : aStar (Real.pi / 2) = 5 / 9 := by
    dsimp only [aStar, a, b]; rw [Real.sin_pi_div_two]; norm_num
  refine ⟨hab, hper, fun t ↦ by constructor <;> dsimp only [aStar, a, b] <;>
      linarith [Real.neg_one_le_sin t, Real.sin_le_one t], hlo, hhi, fun x hx_ode ↦
    not_continuousAlignCond_of_periodic_nonconst (by positivity) (differentiable_const 3)
      ((differentiable_const _).add ((differentiable_const _).mul Real.differentiable_sin))
      hab hper ⟨-(Real.pi / 2), Real.pi / 2, by change aStar _ ≠ aStar _; rw [hlo, hhi]; norm_num⟩
      hx_ode⟩

private lemma trap_and_strict_pos {v : ℝ → ℝ → ℝ} {L : ℝ≥0} {p T t₀ : ℝ}
    (hT : 0 < T) (hv_cont : Continuous fun s ↦ v s p)
    (hv_per : Function.Periodic (fun s ↦ v s p) T)
    (hlip : ∀ s, LipschitzWith L (v s)) (hv_lo : ∀ s z, z ≤ p → 0 ≤ v s z)
    (hpos : ∃ r, 0 < v r p) {y : ℝ → ℝ} (hy : ∀ s, HasDerivAt y (v s (y s)) s)
    (hy0 : p ≤ y t₀) : (∀ s ≥ t₀, p ≤ y s) ∧ p < y (t₀ + T) := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  have hge : ∀ s ≥ t₀, p ≤ y s := fun s hs ↦ by
    by_contra hlt; push Not at hlt
    let S : Set ℝ := Icc t₀ s ∩ y ⁻¹' Ici p; have hS_bdd : BddAbove S := ⟨s, fun u hu ↦ hu.1.2⟩
    let sStar : ℝ := sSup S
    have hsStar : sStar ∈ S := (isClosed_Icc.inter (isClosed_Ici.preimage hy_cont)).csSup_mem
      ⟨t₀, ⟨le_rfl, hs⟩, hy0⟩ hS_bdd
    have hgeStar : p ≤ y sStar := hsStar.2
    have hsStar_lt : sStar < s :=
      lt_of_le_of_ne hsStar.1.2 fun heq ↦ by rw [heq] at hgeStar; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (fun u ↦ v u (y u)) hsStar_lt
      hy_cont.continuousOn (fun u _ ↦ hy u)
    have hyc : y c < p := by
      by_contra hge'; push Not at hge'
      linarith [le_csSup hS_bdd ⟨⟨hsStar.1.1.trans hc.1.le, hc.2.le⟩, hge'⟩, hc.1]
    linarith [hv_lo c (y c) hyc.le,
      div_neg_of_neg_of_pos (by linarith : y s - y sStar < 0) (sub_pos.mpr hsStar_lt)]
  refine ⟨hge, lt_of_le_of_ne (hge (t₀ + T) (by linarith)) fun heq ↦ ?_⟩
  let h : ℝ → ℝ := fun u ↦ Real.exp ((L : ℝ) * u) * (y u - p)
  have hh_deriv : ∀ u, HasDerivAt h
      (Real.exp ((L : ℝ) * u) * ((L : ℝ) * (y u - p) + v u (y u))) u := fun u ↦ by
    have he : HasDerivAt (fun r ↦ Real.exp ((L : ℝ) * r))
        (Real.exp ((L : ℝ) * u) * ((L : ℝ) * 1)) u := ((hasDerivAt_id u).const_mul (L : ℝ)).exp
    exact (he.mul ((hy u).sub_const p)).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Icc t₀ (t₀ + T)) := monotoneOn_of_deriv_nonneg
    (convex_Icc t₀ (t₀ + T))
    (continuous_iff_continuousAt.mpr fun u ↦ (hh_deriv u).continuousAt).continuousOn
    (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hh_deriv u).deriv]
      have h1 : |v u (y u) - v u p| ≤ (L : ℝ) * |y u - p| := by
        simpa [Real.dist_eq] using (hlip u).dist_le_mul (y u) p
      rw [abs_of_nonneg (sub_nonneg.mpr (hge u hu.1.le))] at h1
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp h1).1, hv_lo u p le_rfl])
  have hy_eq : ∀ u ∈ Icc t₀ (t₀ + T), y u = p := fun u hu ↦ by
    have hmul := le_antisymm (by simpa [h, heq.symm] using hh_mono hu ⟨by linarith, le_rfl⟩ hu.2)
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hge u hu.1)))
    linarith [(mul_eq_zero.mp hmul).resolve_left (Real.exp_pos _).ne']
  have hvp : ∀ u ∈ Ioo t₀ (t₀ + T), v u p = 0 := fun u hu ↦ by
    have hd := hy u; rw [hy_eq u ⟨hu.1.le, hu.2.le⟩] at hd
    exact hd.unique ((hasDerivAt_const u p).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun w hw ↦ hy_eq w ⟨hw.1.le, hw.2.le⟩))
  obtain ⟨r, hr⟩ := hpos; have hm := periodic_mod_Icc hT t₀ r
  have h0 : v (r - ⌊(r - t₀) / T⌋ * T) p = 0 :=
    (isClosed_eq hv_cont continuous_const).closure_subset_iff.mpr hvp
      (by rw [closure_Ioo (by linarith : t₀ ≠ t₀ + T)]; exact hm.1)
  linarith [hm.2 (fun s ↦ v s p) hv_per]

/-- For any continuous `T`-periodic (`0 < T`) parameters `a, b : ℝ → ℝ` with `0 < b t < a t`
whose threshold `b t / a t` stays in `[p₀, p₁] ⊂ (0, 1)` and is strictly above `p₀` and strictly
below `p₁` at some times, there exists a global `T`-periodic solution `x : ℝ → ℝ` of the
one-dimensional replicator equation trapped strictly inside `(p₀, p₁)` for all `t : ℝ`. -/
theorem exists_periodic_trapped_oneDimReplicator {a b : ℝ → ℝ} {T p₀ p₁ : ℝ}
    (hT : 0 < T) (ha : Continuous a) (hb : Continuous b)
    (ha_per : Function.Periodic a T) (hb_per : Function.Periodic b T)
    (hab : ∀ t, 0 < b t ∧ b t < a t) (hp₀ : 0 < p₀) (hp₁ : p₁ < 1) (hp : p₀ < p₁)
    (hrange : ∀ t, p₀ ≤ b t / a t ∧ b t / a t ≤ p₁)
    (hgt : ∃ t₁, p₀ < b t₁ / a t₁) (hlt : ∃ t₂, b t₂ / a t₂ < p₁) :
    ∃ x : ℝ → ℝ, (∀ t, HasDerivAt x (oneDimReplicatorVec (a t) (b t) (x t)) t) ∧
      Function.Periodic x T ∧ (∀ t, p₀ < x t ∧ x t < p₁) := by
  have ha_pos : ∀ t, 0 < a t := fun t ↦ lt_trans (hab t).1 (hab t).2
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) ha.continuousOn
  let M : ℝ := max (a t_max) 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ t, a t ≤ M := fun t ↦ by
    have hm := periodic_mod_Icc hT 0 t; simp only [zero_add] at hm
    exact (hm.2 a ha_per) ▸ (hmax hm.1).trans (le_max_left _ _)
  let cl : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  have hcl_mem : ∀ z, cl z ∈ Icc (0 : ℝ) 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_lip : ∀ z₁ z₂, |cl z₁ - cl z₂| ≤ |z₁ - z₂| := fun z₁ z₂ ↦ by
    rcases le_total z₁ 0 with h1 | h1 <;> rcases le_total 1 z₁ with h2 | h2 <;>
      rcases le_total z₂ 0 with h3 | h3 <;> rcases le_total 1 z₂ with h4 | h4 <;>
      simp only [cl, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4,
        zero_le_one, abs_le] <;>
      constructor <;> linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]
  let v : ℝ → ℝ → ℝ := fun s y ↦ -oneDimReplicatorVec (a (-s)) (b (-s)) (cl y)
  have hv_cont : Continuous (Function.uncurry v) := by
    have hc : Continuous fun p : ℝ × ℝ ↦ cl p.2 :=
      continuous_const.max (continuous_const.min continuous_snd)
    exact ((((hc.mul ((continuous_const (y := (1 : ℝ))).sub hc)).mul
      (((ha.comp continuous_fst.neg).mul hc).sub (hb.comp continuous_fst.neg))).neg)).congr
      fun ⟨s, y⟩ ↦ by simp [Function.uncurry, v]
  let L : ℝ≥0 := ⟨6 * M, by positivity⟩
  have hv_lip : ∀ s, LipschitzWith L (v s) := fun s ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    have hz₁ := hcl_mem y₁; have hz₂ := hcl_mem y₂
    have hfact : v s y₁ - v s y₂ = (cl y₁ - cl y₂) * (a (-s) *
        (cl y₁ ^ 2 + cl y₁ * cl y₂ + cl y₂ ^ 2 - (cl y₁ + cl y₂)) +
          b (-s) * (1 - (cl y₁ + cl y₂))) := by simp only [v, oneDimReplicatorVec_apply]; ring
    have hA : |cl y₁ ^ 2 + cl y₁ * cl y₂ + cl y₂ ^ 2 - (cl y₁ + cl y₂)| ≤ 5 := by
      rw [abs_le]; constructor <;> nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2, mul_nonneg hz₁.1 hz₂.1]
    have hB : |1 - (cl y₁ + cl y₂)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
    have ha_le : |a (-s)| ≤ M := (abs_of_pos (ha_pos (-s))).trans_le (hM (-s))
    have hb_le : |b (-s)| ≤ M :=
      (abs_of_pos (hab (-s)).1).trans_le ((hab (-s)).2.le.trans (hM (-s)))
    have hcoeff : |a (-s) * (cl y₁ ^ 2 + cl y₁ * cl y₂ + cl y₂ ^ 2 - (cl y₁ + cl y₂)) +
        b (-s) * (1 - (cl y₁ + cl y₂))| ≤ 6 * M :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; calc _ ≤ M * 5 + M * 1 := by gcongr
        _ = 6 * M := by ring)
    calc dist (v s y₁) (v s y₂)
        = |cl y₁ - cl y₂| * |a (-s) * (cl y₁ ^ 2 + cl y₁ * cl y₂ + cl y₂ ^ 2 - (cl y₁ + cl y₂)) +
            b (-s) * (1 - (cl y₁ + cl y₂))| := by rw [Real.dist_eq, hfact, abs_mul]
      _ ≤ |cl y₁ - cl y₂| * (6 * M) := by gcongr
      _ ≤ |y₁ - y₂| * (6 * M) := mul_le_mul_of_nonneg_right (hcl_lip y₁ y₂) (by positivity)
      _ = (L : ℝ) * dist y₁ y₂ := by rw [Real.dist_eq, mul_comm]; rfl
  have hv_bound : ∃ B, ∀ s, ‖v s 0‖ ≤ B := ⟨0, fun s ↦ by simp [v, cl]⟩
  set Φ := ODE.nonautonomousFlow v hv_cont hv_lip hv_bound
  have hv_per : ∀ s y, v (s + T) y = v s y := fun s y ↦ by
    have ha' := (ha_per (-(s + T))).symm; have hb' := (hb_per (-(s + T))).symm
    rw [show -(s + T) + T = -s by ring] at ha' hb'; simp only [v, ha', hb']
  have hv_lo : ∀ s z, z ≤ p₀ → 0 ≤ v s z := fun s z hz ↦ by
    have hw := hcl_mem z; have hw_le : cl z ≤ p₀ := max_le hp₀.le ((min_le_right 1 z).trans hz)
    have hba := (le_div_iff₀ (ha_pos (-s))).mp (hrange (-s)).1
    rw [show v s z = cl z * (1 - cl z) * (b (-s) - a (-s) * cl z) by
      simp only [v, oneDimReplicatorVec_apply]; ring]
    exact mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (by nlinarith [ha_pos (-s)])
  have hv_hi : ∀ s z, p₁ ≤ z → v s z ≤ 0 := fun s z hz ↦ by
    have hw := hcl_mem z; have hw_ge : p₁ ≤ cl z := (le_min hp₁.le hz).trans (le_max_right 0 _)
    have hba := (div_le_iff₀ (ha_pos (-s))).mp (hrange (-s)).2
    simp only [v, oneDimReplicatorVec_apply, neg_nonpos]
    exact mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (by nlinarith [ha_pos (-s)])
  let vn : ℝ → ℝ → ℝ := fun s z ↦ -v s (-z)
  have hvn_eq : ∀ s z, vn s (-z) = -v s z := fun s z ↦ by simp only [vn, neg_neg]
  have hvn_lip : ∀ s, LipschitzWith L (vn s) := fun s ↦
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      simpa [vn, Real.dist_eq, show -v s (-z₁) - -v s (-z₂) = -(v s (-z₁) - v s (-z₂)) by ring,
        show -z₁ - -z₂ = -(z₁ - z₂) by ring, abs_neg] using (hv_lip s).dist_le_mul (-z₁) (-z₂)
  have hvn_lo : ∀ s z, z ≤ -p₁ → 0 ≤ vn s z := fun s z hz ↦
    neg_nonneg.mpr (hv_hi s (-z) (by linarith))
  have hv_cont_q : ∀ q, Continuous fun s ↦ v s q := fun q ↦
    hv_cont.comp (continuous_id.prodMk continuous_const)
  have hvn_cont : Continuous fun s ↦ vn s (-p₁) :=
    (hv_cont_q p₁).neg.congr fun s ↦ (hvn_eq s p₁).symm
  have hvn_per : Function.Periodic (fun s ↦ vn s (-p₁)) T := fun s ↦ by
    change vn (s + T) (-p₁) = vn s (-p₁); rw [hvn_eq, hvn_eq, hv_per]
  obtain ⟨t₁, ht₁⟩ := hgt; obtain ⟨t₂, ht₂⟩ := hlt
  have hcl_self : ∀ {z}, z ∈ Icc (0 : ℝ) 1 → cl z = z := fun hz ↦ by
    simp only [cl, min_eq_right hz.2, max_eq_right hz.1]
  have hv_p₀_pos : 0 < v (-t₁) p₀ := by
    have hcl := hcl_self ⟨hp₀.le, hp.le.trans hp₁.le⟩
    rw [show v (-t₁) p₀ = p₀ * (1 - p₀) * (b t₁ - p₀ * a t₁) by
      simp only [v, neg_neg, hcl, oneDimReplicatorVec_apply]; ring]
    exact mul_pos (mul_pos hp₀ (sub_pos.mpr (hp.trans hp₁)))
      (sub_pos.mpr ((lt_div_iff₀ (ha_pos t₁)).mp ht₁))
  have hvn_pos : 0 < vn (-t₂) (-p₁) := by
    have hcl := hcl_self ⟨hp₀.le.trans hp.le, hp₁.le⟩
    rw [hvn_eq, show -v (-t₂) p₁ = p₁ * (1 - p₁) * (p₁ * a t₂ - b t₂) by
      simp only [v, neg_neg, hcl, oneDimReplicatorVec_apply]; ring]
    exact mul_pos (mul_pos (hp₀.trans hp) (sub_pos.mpr hp₁))
      (sub_pos.mpr ((div_lt_iff₀ (ha_pos t₂)).mp ht₂))
  have hΦ_deriv : ∀ s y₀, HasDerivAt (fun u ↦ Φ 0 u y₀) (v s (Φ 0 s y₀)) s := fun s y₀ ↦
    ODE.hasDerivAt_nonautonomousFlow v hv_cont hv_lip hv_bound 0 s y₀
  have hΦ_neg_deriv : ∀ s y₀, HasDerivAt (fun u ↦ -Φ 0 u y₀) (vn s (-Φ 0 s y₀)) s := fun s y₀ ↦
    ((hΦ_deriv s y₀).neg : HasDerivAt (fun u ↦ -Φ 0 u y₀) (-v s (Φ 0 s y₀)) s).congr_deriv
      (hvn_eq s (Φ 0 s y₀)).symm
  have hlow : ∀ {y₀}, p₀ ≤ y₀ → (∀ s ≥ 0, p₀ ≤ Φ 0 s y₀) ∧ p₀ < Φ 0 T y₀ := fun hy₀ ↦ by
    simpa [zero_add] using trap_and_strict_pos (t₀ := 0) hT (hv_cont_q p₀) (fun s ↦ hv_per s p₀)
      hv_lip hv_lo ⟨-t₁, hv_p₀_pos⟩ (fun s ↦ hΦ_deriv s _) (by simpa [Φ] using hy₀)
  have hhigh : ∀ {y₀}, y₀ ≤ p₁ → (∀ s ≥ 0, -p₁ ≤ -Φ 0 s y₀) ∧ -p₁ < -Φ 0 T y₀ := fun hy₀ ↦ by
    simpa [zero_add] using trap_and_strict_pos (t₀ := 0) hT hvn_cont hvn_per hvn_lip hvn_lo
      ⟨-t₂, hvn_pos⟩ (fun s ↦ hΦ_neg_deriv s _) (by simpa [Φ] using neg_le_neg hy₀)
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' hp.le
    ((ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound 0 T).continuous.sub
      continuous_id).continuousOn
    (⟨by linarith [neg_lt_neg_iff.mp (hhigh le_rfl).2], by linarith [(hlow le_rfl).2]⟩ :
      (0 : ℝ) ∈ Icc (Φ 0 T p₁ - p₁) (Φ 0 T p₀ - p₀))
  have hfix : Φ 0 T y₀ = y₀ := sub_eq_zero.mp hy₀_eq
  let y : ℝ → ℝ := fun s ↦ Φ 0 s y₀
  have hy_deriv : ∀ s, HasDerivAt y (v s (y s)) s := fun s ↦ hΦ_deriv s y₀
  have hy_per : Function.Periodic y T := fun s ↦ by
    have hshift : ∀ u, HasDerivAt (fun r ↦ y (r + T)) (v u (y (u + T))) u := fun u ↦ by
      have hd := (hy_deriv (u + T)).comp u ((hasDerivAt_id u).add_const T)
      rw [mul_one, hv_per u] at hd; exact hd
    have heq := ODE.eq_nonautonomousFlow v hv_cont hv_lip hv_bound hshift 0 s
    dsimp only [y, Φ] at heq hfix ⊢; rwa [zero_add, hfix] at heq
  have hy_Icc : ∀ s, y s ∈ Icc p₀ p₁ := fun s ↦ by
    have hm := periodic_mod_Icc hT 0 s; rw [← hm.2 y hy_per]
    exact ⟨(hlow hy₀_mem.1).1 _ hm.1.1, neg_le_neg_iff.mp ((hhigh hy₀_mem.2).1 _ hm.1.1)⟩
  have hy_Ioo : ∀ s, p₀ < y s ∧ y s < p₁ := fun s ↦ by
    have hlo_s := (trap_and_strict_pos (t₀ := s) hT (hv_cont_q p₀) (fun u ↦ hv_per u p₀) hv_lip
      hv_lo ⟨-t₁, hv_p₀_pos⟩ hy_deriv (hy_Icc s).1).2
    have hhi_s : -p₁ < -y (s + T) := (trap_and_strict_pos (t₀ := s) hT hvn_cont hvn_per hvn_lip
      hvn_lo ⟨-t₂, hvn_pos⟩ (fun u ↦ hΦ_neg_deriv u y₀) (neg_le_neg (hy_Icc s).2)).2
    exact ⟨by rwa [hy_per s] at hlo_s, neg_lt_neg_iff.mp (by rwa [hy_per s] at hhi_s)⟩
  refine ⟨fun t ↦ y (-t), fun t ↦ ((hy_deriv (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by
    have hmem : y (-t) ∈ Icc (0 : ℝ) 1 :=
      ⟨(hp₀.trans (hy_Ioo (-t)).1).le, ((hy_Ioo (-t)).2.trans hp₁).le⟩
    simp only [v, neg_neg, hcl_self hmem, oneDimReplicatorVec_apply]; ring),
    fun t ↦ by simpa [show -(t + T) + T = -t by ring] using (hy_per (-(t + T))).symm,
    fun t ↦ hy_Ioo (-t)⟩

/-- Concrete periodic trapping witness for `a(t) = 3`, `b(t) = 3/2 + (1/6) sin t`: there exists a
global `2π`-periodic solution strictly trapped inside `(4/9, 5/9)`. -/
theorem exists_periodic_trapped_sinusoidal :
    ∃ x : ℝ → ℝ,
      (∀ t, HasDerivAt x (oneDimReplicatorVec 3 (3 / 2 + (1 / 6) * Real.sin t) (x t)) t) ∧
      Function.Periodic x (2 * Real.pi) ∧ (∀ t, (4 / 9 : ℝ) < x t ∧ x t < 5 / 9) :=
  exists_periodic_trapped_oneDimReplicator (T := 2 * Real.pi) (p₀ := 4 / 9) (p₁ := 5 / 9)
    (by positivity) continuous_const
    (continuous_const.add (continuous_const.mul Real.continuous_sin))
    (fun _ ↦ rfl) (fun t ↦ by simp [Real.sin_periodic t])
    (fun t ↦ by constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t])
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ by constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t])
    ⟨Real.pi / 2, by rw [Real.sin_pi_div_two]; norm_num⟩
    ⟨-(Real.pi / 2), by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num⟩


end Papers.arxiv_2208_13306
