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
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.PositivityAndBounds
public import Papers.arxiv_2206_03133.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Fundamental Delay Kernel, Variation of Constants, and Numerical Scheme

This module formalizes the fundamental delay kernel `\eqref{def_kernel}`, the
variation-of-constants convolution representation `\eqref{f0_plus-fv}`, and the nonlinear forcing
bound `\eqref{bound_F}` from Section 9, together with the trapezoidal
numerical integration scheme from Section 11 of Niko Sauer, *"Epidemics:
towards understanding undulation and decay"*, `arXiv:2206.03133v1`, under standard Lean axioms.

## Main declarations

* `delayKernel`, `delayKernel_def`, `delayKernel_of_neg`, `delayKernel_zero`,
  `delayKernel_of_mem_Icc`, `delayKernel_shift_eq_linearDelaySol`, `delayKernel_continuousOn`,
  `delayKernel_hasDerivAt_Ioo`, `delayKernel_hasDerivAt_gt_one`: the fundamental delay kernel
  `\mathfrak{K}` of `\eqref{def_kernel}`, its continuity on `[0, ∞)`, and its differential
  equation away from `t = 0` and `t = 1`.
* `delayConv`, `delayConv_eq_rev`, `delayConvSol`, `isNonHomLinearDelaySol_delayConvSol`,
  `nonHomLinearDelay_eq_add_conv`: convolution with `\mathfrak{K}`, verification that `w_v`
  solves the zero-history non-homogeneous linear delay equation, and `\eqref{f0_plus-fv}`.
* `nonlinearForcing`, `nonlinearForcing_bound`: the quadratic forcing term
  `F(u, v) = -u(bu + cv)` and its bound `\eqref{bound_F}`.
* `integratingFactorIncrement`, `integratingFactorIncrement_eq`, `bernoulli_step_identity`,
  `trapezoidDeltaI`, `trapezoidStep`, `trapezoidDeltaI_exact_of_const`,
  `bernoulli_step_steady_state`, `trapezoidStep_steady_state`,
  `trapezoidStep_steady_state_error_bound`, `trapezoidStep_steady_state_iff`: exact step
  identity, trapezoidal step approximation, constant-state exactness, and steady-state truncation
  analysis for `\label{Numeric}`.

## Source correspondence

* Fundamental kernel `\eqref{def_kernel}`: `delayKernel` and
  `delayKernel_*`.
* Convolution representation `\eqref{f0_plus-fv}`: `delayConv`,
  `delayConvSol`, `isNonHomLinearDelaySol_delayConvSol`, `nonHomLinearDelay_eq_add_conv`.
* Nonlinear forcing bound `\eqref{bound_F}`: `nonlinearForcing`,
  `nonlinearForcing_bound`.
* Numerical trapezoidal algorithm: `integratingFactorIncrement`,
  `bernoulli_step_identity`, `trapezoidDeltaI`, `trapezoidStep`, `trapezoidDeltaI_exact_of_const`,
  `trapezoidStep_steady_state`, `trapezoidStep_steady_state_error_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Private Calculus Helpers -/

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc a b) := by
  have hint : IntegrableOn g (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hg.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
  rwa [uIcc_of_le hab] at hprim

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici a)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Ici a) := by
  intro t ht
  have ha : a ≤ t := ht
  have hcc := continuousOn_primitive_Icc (by linarith : a ≤ t + 1)
    (hg.mono Icc_subset_Ici_self)
  have hmem : Ici a ∩ Iio (t + 1) ∈ 𝓝[Ici a] t :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one t))
  have hsub : Ici a ∩ Iio (t + 1) ⊆ Icc a (t + 1) := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (hcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hmem hsub)

private lemma hasDerivAt_primitive_Ici {g : ℝ → ℝ} {a t : ℝ}
    (hg : ContinuousOn g (Ici a)) (ht : a < t) :
    HasDerivAt (fun u ↦ ∫ s in a..u, g s) (g t) t := by
  have hint : IntervalIntegrable g volume a t := by
    refine (hg.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact Icc_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hcont : ContinuousAt g t := hg.continuousAt (Ici_mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

private lemma hasDerivWithinAt_primitive_Ici_self {g : ℝ → ℝ} {a : ℝ}
    (hg : ContinuousOn g (Ici a)) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g a) (Ici a) a := by
  have hmeas : StronglyMeasurableAtFilter g (𝓝[>] a) volume :=
    (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi a
  have hcont : ContinuousWithinAt g (Ioi a) a :=
    (hg.continuousWithinAt le_rfl).mono_left (nhdsWithin_mono a Ioi_subset_Ici_self)
  exact intervalIntegral.integral_hasDerivWithinAt_right (by simp) hmeas hcont

private lemma exp_neg_mul_primitive_hasDerivAt {b t : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) (ht : 0 < t) :
    HasDerivAt (fun x ↦ Real.exp (-b * x) * ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s)
      (v t - b * (Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s)) t := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have hJ : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s)
      (Real.exp (b * t) * v t) t :=
    hasDerivAt_primitive_Ici hg ht
  have hexp : HasDerivAt (fun x ↦ Real.exp (-b * x)) (Real.exp (-b * t) * -b) t := by
    simpa using ((hasDerivAt_id t).const_mul (-b)).exp
  refine (hexp.mul hJ).congr_deriv ?_
  have h1 : Real.exp (-b * t) * Real.exp (b * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp (-b * t) * -b * (∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) +
      Real.exp (-b * t) * (Real.exp (b * t) * v t)
      = (Real.exp (-b * t) * Real.exp (b * t)) * v t -
          b * (Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) := by ring
    _ = v t - b * (Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) := by
        rw [h1, one_mul]

/-! ### Fundamental Delay Kernel -/

/-- Fundamental kernel `\mathfrak{K}(t)` of the linear delay equation `\eqref{def_kernel}`:
`\mathfrak{K}(t) = 0` for `t < 0`, `\mathfrak{K}(0) = 1`, and
`\mathfrak{K}'(t) + b \mathfrak{K}(t) + c \mathfrak{K}(t - 1) = 0` for `t > 0`. -/
@[expose] noncomputable def delayKernel (b c : ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 0
  else linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) (t - 1)

/-- Definitional equality for `delayKernel`. -/
theorem delayKernel_def (b c t : ℝ) :
    delayKernel b c t =
      if t < 0 then 0
      else linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) (t - 1) :=
  rfl

/-- `delayKernel` vanishes identically for `t < 0`. -/
@[simp, grind =]
theorem delayKernel_of_neg (b c : ℝ) {t : ℝ} (ht : t < 0) :
    delayKernel b c t = 0 := by
  rw [delayKernel_def, ite_eq_left_iff]
  intro h
  exact False.elim (h ht)

/-- Evaluation of `delayKernel` for `t ≥ 0` in terms of `linearDelaySol`. -/
theorem delayKernel_of_nonneg (b c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    delayKernel b c t =
      linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) (t - 1) := by
  rw [delayKernel_def, ite_eq_right_iff]
  intro h
  exact False.elim ((not_lt.mpr ht) h)

/-- Initial jump value `delayKernel b c 0 = 1`. -/
@[simp]
theorem delayKernel_zero (b c : ℝ) :
    delayKernel b c 0 = 1 := by
  rw [delayKernel_of_nonneg b c le_rfl, linearDelaySol_of_nonpos b c _ _ (by norm_num)]
  norm_num

/-- Explicit exponential formula `delayKernel b c t = exp (-b * t)` on `[0, 1]`. -/
theorem delayKernel_of_mem_Icc (b c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    delayKernel b c t = Real.exp (-b * t) := by
  rw [delayKernel_of_nonneg b c ht.1, linearDelaySol_of_nonpos b c _ _ (by linarith [ht.2])]
  ring_nf

/-- Shifted identity relating `delayKernel b c (t + 1)` to `linearDelaySol` for `t ≥ -1`. -/
theorem delayKernel_shift_eq_linearDelaySol (b c : ℝ) {t : ℝ} (ht : -1 ≤ t) :
    delayKernel b c (t + 1) =
      linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) t := by
  rw [delayKernel_of_nonneg b c (by linarith)]
  ring_nf

/-- Continuity of `delayKernel b c` on `[0, ∞)`. -/
theorem delayKernel_continuousOn (b c : ℝ) :
    ContinuousOn (delayKernel b c) (Set.Ici 0) := by
  let φ₀ : ℝ → ℝ := fun s ↦ Real.exp (-b * (s + 1))
  have hφ₀ : ContinuousOn φ₀ (Set.Icc (-1) 0) := by fun_prop
  have hsol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφ₀
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0))
  have hcomp : ContinuousOn (fun t ↦ linearDelaySol b c φ₀ (fun _ ↦ 0) (t - 1)) (Set.Ici 0) :=
    hsol.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ by change -1 ≤ t - 1; linarith [show (0 : ℝ) ≤ t from ht]
  exact hcomp.congr fun t ht ↦ delayKernel_of_nonneg b c ht

/-- On `(0, 1)`, `delayKernel b c` satisfies `\mathfrak{K}'(t) = -b \mathfrak{K}(t)` (and hence
`\mathfrak{K}'(t) = -b \mathfrak{K}(t) - c \mathfrak{K}(t - 1)` since `\mathfrak{K}(t - 1) = 0`).
-/
theorem delayKernel_hasDerivAt_Ioo (b c : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (delayKernel b c) (-b * delayKernel b c t - c * delayKernel b c (t - 1)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s)) (Real.exp (-b * t) * -b) t := by
    simpa using ((hasDerivAt_id t).const_mul (-b)).exp
  have hev : delayKernel b c =ᶠ[𝓝 t] (fun s : ℝ ↦ Real.exp (-b * s)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    exact delayKernel_of_mem_Icc b c ⟨hs.1.le, hs.2.le⟩
  have ht_val : delayKernel b c t = Real.exp (-b * t) :=
    delayKernel_of_mem_Icc b c ⟨ht.1.le, ht.2.le⟩
  have ht1_val : delayKernel b c (t - 1) = 0 :=
    delayKernel_of_neg b c (by linarith [ht.2])
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ht_val, ht1_val]
  ring

/-- For `t > 1`, `delayKernel b c` satisfies
`\mathfrak{K}'(t) = -b \mathfrak{K}(t) - c \mathfrak{K}(t - 1)`. -/
theorem delayKernel_hasDerivAt_gt_one (b c : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (delayKernel b c) (-b * delayKernel b c t - c * delayKernel b c (t - 1)) t := by
  let φ₀ : ℝ → ℝ := fun s ↦ Real.exp (-b * (s + 1))
  let g := linearDelaySol b c φ₀ (fun _ ↦ 0)
  have hφ₀ : ContinuousOn φ₀ (Set.Icc (-1) 0) := by fun_prop
  have hsol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφ₀
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0))
  have hg_deriv : HasDerivAt g (0 - b * g (t - 1) - c * g ((t - 1) - 1)) (t - 1) :=
    hsol.hasDerivAt (by linarith)
  have hcomp : HasDerivAt (fun s ↦ g (s - 1))
      ((0 - b * g (t - 1) - c * g ((t - 1) - 1)) * 1) t :=
    hg_deriv.comp t ((hasDerivAt_id t).sub_const 1)
  have hev : delayKernel b c =ᶠ[𝓝 t] (fun s ↦ g (s - 1)) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 1 < s) ↦ ?_
    exact delayKernel_of_nonneg b c (by linarith)
  have ht_val : delayKernel b c t = g (t - 1) := delayKernel_of_nonneg b c (by linarith)
  have ht1_val : delayKernel b c (t - 1) = g ((t - 1) - 1) :=
    delayKernel_of_nonneg b c (by linarith)
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [ht_val, ht1_val]
  ring

/-! ### Variation-of-Constants Convolution Representation -/

/-- Convolution of the fundamental delay kernel `delayKernel b c` with forcing `v`:
`delayConv b c v t = \int_0^t \mathfrak{K}(t - s) v(s)\,ds`. -/
@[expose] noncomputable def delayConv (b c : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, delayKernel b c (t - s) * v s

/-- Definitional equality for `delayConv`. -/
theorem delayConv_def (b c : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayConv b c v t = ∫ s in (0 : ℝ)..t, delayKernel b c (t - s) * v s :=
  rfl

@[simp]
theorem delayConv_zero (b c : ℝ) (v : ℝ → ℝ) :
    delayConv b c v 0 = 0 := by
  simp [delayConv]

/-- Symmetry of the delay convolution integral:
`\int_0^t \mathfrak{K}(t - s) v(s)\,ds = \int_0^t \mathfrak{K}(t') v(t - t')\,dt'`. -/
theorem delayConv_eq_rev (b c : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayConv b c v t = ∫ t' in (0 : ℝ)..t, delayKernel b c t' * v (t - t') := by
  rw [delayConv]
  have h := intervalIntegral.integral_comp_sub_left
    (fun t' ↦ delayKernel b c t' * v (t - t')) t (a := 0) (b := t)
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h

/-- Zero-history solution `w_v(t)` to the non-homogeneous linear delay equation `\eqref{non-hom}`
with forcing `v`, equal to `0` for `t ≤ 0` and `delayConv b c v t` for `t > 0`. -/
@[expose] noncomputable def delayConvSol (b c : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else delayConv b c v t

/-- Definitional equality for `delayConvSol`. -/
theorem delayConvSol_def (b c : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    delayConvSol b c v t = if t ≤ 0 then 0 else delayConv b c v t :=
  rfl

@[simp, grind =]
theorem delayConvSol_of_nonpos (b c : ℝ) (v : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    delayConvSol b c v t = 0 := by
  rw [delayConvSol_def, ite_eq_left_iff]
  intro h
  exact False.elim (h ht)

/-- For `t ≥ 0`, `delayConvSol b c v t` agrees with `delayConv b c v t`. -/
theorem delayConvSol_eq_delayConv (b c : ℝ) (v : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    delayConvSol b c v t = delayConv b c v t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [delayConvSol_def, ite_eq_right_iff]
    intro h
    exact False.elim ((not_le.mpr ht_pos) h)

private noncomputable def convHead (b c : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..(x - 1), delayKernel b c (x - s) * v s

private noncomputable def convTail (b c : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (x - 1)..x, delayKernel b c (x - s) * v s

private lemma delayConv_eq_on_Icc_zero_one (b c : ℝ) {v : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    delayConv b c v t = Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s := by
  rw [delayConv, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hts : t - s ∈ Icc 0 1 := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  rw [delayKernel_of_mem_Icc b c hts]
  have hexp : Real.exp (-b * (t - s)) = Real.exp (-b * t) * Real.exp (b * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_assoc]

private lemma delayConv_continuousOn_Icc_zero_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (delayConv b c v) (Icc 0 1) := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have hprim :
      ContinuousOn (fun t ↦ Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s)
        (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_primitive_Ici hg)
  exact (hprim.mono Icc_subset_Ici_self).congr fun t ht ↦ delayConv_eq_on_Icc_zero_one b c ht

private lemma delayConv_eq_convHead_add_convTail (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) {x : ℝ} (hx : 1 ≤ x) :
    delayConv b c v x = convHead b c v x + convTail b c v x := by
  have hint : ContinuousOn (fun s ↦ delayKernel b c (x - s) * v s) (Icc 0 x) := by
    refine ((delayKernel_continuousOn b c).comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ ?_).mul (hv.mono Icc_subset_Ici_self)
    change 0 ≤ x - s
    linarith [hs.2]
  have h1 : IntervalIntegrable (fun s ↦ delayKernel b c (x - s) * v s) volume 0 (x - 1) :=
    (hint.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have h2 : IntervalIntegrable (fun s ↦ delayKernel b c (x - s) * v s) volume (x - 1) x :=
    (hint.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma convTail_eq (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) {x : ℝ} (hx : 1 ≤ x) :
    convTail b c v x =
      Real.exp (-b * x) *
        ((∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s) -
          ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s) := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (b * s) * v s) volume 0 (x - 1) :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (b * s) * v s) volume (x - 1) x := by
    refine (hg.mono (Icc_subset_Ici_self.trans ?_)).intervalIntegrable_of_Icc (by linarith)
    exact Ici_subset_Ici.mpr (by linarith)
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hcongr :
      convTail b c v x = Real.exp (-b * x) * ∫ s in (x - 1)..x, Real.exp (b * s) * v s := by
    rw [convTail, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    have hxs : x - s ∈ Icc 0 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [delayKernel_of_mem_Icc b c hxs]
    have hexp : Real.exp (-b * (x - s)) = Real.exp (-b * x) * Real.exp (b * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_assoc]
  rw [hcongr, ← hadj, add_sub_cancel_left]

private lemma convTail_continuousOn_Ici_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (convTail b c v) (Ici 1) := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have hprim := continuousOn_primitive_Ici hg
  have hsub : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s) (Ici 1) :=
    hprim.comp (continuous_id.sub continuous_const).continuousOn
      fun x hx ↦ by change 0 ≤ x - 1; linarith [show (1 : ℝ) ≤ x from hx]
  have hformula :
      ContinuousOn
        (fun x ↦ Real.exp (-b * x) *
          ((∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s) -
            ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s))
        (Ici 1) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((hprim.mono (Ici_subset_Ici.mpr zero_le_one)).sub hsub)
  exact hformula.congr fun x hx ↦ convTail_eq b c hv hx

private lemma convTail_hasDerivAt_gt_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (convTail b c v) (v t - Real.exp (-b) * v (t - 1) - b * convTail b c v t) t := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have hJ1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s)
      (Real.exp (b * t) * v t) t :=
    hasDerivAt_primitive_Ici hg (by linarith)
  have hJ2 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s)
      ((Real.exp (b * (t - 1)) * v (t - 1)) * 1) t :=
    (hasDerivAt_primitive_Ici hg (by linarith)).comp t ((hasDerivAt_id t).sub_const 1)
  have hexp : HasDerivAt (fun x ↦ Real.exp (-b * x)) (Real.exp (-b * t) * -b) t := by
    simpa using ((hasDerivAt_id t).const_mul (-b)).exp
  have hprod := hexp.mul (hJ1.sub hJ2)
  have hev :
      convTail b c v =ᶠ[𝓝 t]
        (fun x ↦ Real.exp (-b * x) *
          ((∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s) -
            ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s)) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 1 < x) ↦ ?_
    exact convTail_eq b c hv hx.le
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [convTail_eq b c hv ht.le]
  have h1 : Real.exp (-b * t) * Real.exp (b * t) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-b * t) * Real.exp (b * (t - 1)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-b * t) * -b *
        ((∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) -
          ∫ s in (0 : ℝ)..(t - 1), Real.exp (b * s) * v s) +
      Real.exp (-b * t) * (Real.exp (b * t) * v t - Real.exp (b * (t - 1)) * v (t - 1) * 1)
      = (Real.exp (-b * t) * Real.exp (b * t)) * v t -
          (Real.exp (-b * t) * Real.exp (b * (t - 1))) * v (t - 1) -
          b * (Real.exp (-b * t) *
            ((∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) -
              ∫ s in (0 : ℝ)..(t - 1), Real.exp (b * s) * v s)) := by ring
    _ = v t - Real.exp (-b) * v (t - 1) -
          b * (Real.exp (-b * t) *
            ((∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s) -
              ∫ s in (0 : ℝ)..(t - 1), Real.exp (b * s) * v s)) := by rw [h1, h2, one_mul]

private lemma convTail_hasDerivWithinAt_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    HasDerivWithinAt (convTail b c v)
      (v 1 - Real.exp (-b) * v 0 - b * convTail b c v 1) (Ici 1) 1 := by
  have hg : ContinuousOn (fun s ↦ Real.exp (b * s) * v s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hv
  have hJ1 : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s)
      (Real.exp (b * 1) * v 1) (Ici 1) 1 :=
    (hasDerivAt_primitive_Ici hg zero_lt_one).hasDerivWithinAt
  have hJ2_0 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (b * s) * v s)
      (Real.exp (b * 0) * v 0) (Ici 0) 0 :=
    hasDerivWithinAt_primitive_Ici_self hg
  have hsub_map : MapsTo (fun x : ℝ ↦ x - 1) (Ici 1) (Ici 0) :=
    fun x hx ↦ by change 0 ≤ x - 1; linarith [show (1 : ℝ) ≤ x from hx]
  have hsub_deriv : HasDerivWithinAt (fun x : ℝ ↦ x - 1) 1 (Ici 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt
  have hJ2 : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..(x - 1), Real.exp (b * s) * v s)
      ((Real.exp (b * 0) * v 0) * 1) (Ici 1) 1 :=
    hJ2_0.comp_of_eq 1 hsub_deriv hsub_map (by norm_num)
  have hexp_at : HasDerivAt (fun x ↦ Real.exp (-b * x)) (Real.exp (-b * 1) * -b) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (-b)).exp
  have hprod := hexp_at.hasDerivWithinAt.mul (hJ1.sub hJ2)
  refine (hprod.congr (fun x hx ↦ convTail_eq b c hv hx)
    (convTail_eq b c hv le_rfl)).congr_deriv ?_
  rw [convTail_eq b c hv le_rfl]
  have h0 : ∫ s in (0 : ℝ)..(1 - 1), Real.exp (b * s) * v s = 0 := by norm_num
  have h1 : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add]; simp
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  rw [h0]
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, sub_zero]
  linear_combination (v 1) * h1

private lemma convHead_continuousOn_Ici_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (convHead b c v) (Ici 1) := by
  intro x₀ hx₀
  set N : ℝ := x₀ + 1
  have hN1 : (1 : ℝ) ≤ N := by linarith [show (1 : ℝ) ≤ x₀ from hx₀]
  have hK_cont : ContinuousOn (delayKernel b c) (Icc 0 N) :=
    (delayKernel_continuousOn b c).mono Icc_subset_Ici_self
  have hK_unif : UniformContinuousOn (delayKernel b c) (Icc 0 N) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hK_cont
  have hv_cont : ContinuousOn v (Icc 0 N) := hv.mono Icc_subset_Ici_self
  obtain ⟨M_K, hM_K⟩ := (isCompact_Icc.image_of_continuousOn hK_cont.norm).bddAbove
  obtain ⟨M_v, hM_v⟩ := (isCompact_Icc.image_of_continuousOn hv_cont.norm).bddAbove
  set C : ℝ := max M_K 0 + 1
  set D : ℝ := max M_v 0 + 1
  have hC_pos : 0 < C := by positivity
  have hD_pos : 0 < D := by positivity
  have hK_bd : ∀ u ∈ Icc 0 N, |delayKernel b c u| ≤ C := fun u hu ↦
    (hM_K ⟨u, hu, rfl⟩).trans ((le_max_left _ _).trans (by linarith))
  have hv_bd : ∀ s ∈ Icc 0 N, |v s| ≤ D := fun s hs ↦
    (hM_v ⟨s, hs, rfl⟩).trans ((le_max_left _ _).trans (by linarith))
  have hIcc_cont : ContinuousOn (convHead b c v) (Icc 1 N) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.uniformContinuousOn_iff.1 hK_unif (ε / (2 * D * N)) (by positivity)
    set δ : ℝ := min (min δ₁ 1) (ε / (2 * C * D))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun y hy hyx ↦ ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_eps : δ ≤ ε / (2 * C * D) := min_le_right _ _
    have hxy_abs : x - y ≤ |y - x| := by rw [← neg_sub y x]; exact neg_le_abs _
    have hy_cont : ContinuousOn (fun s ↦ delayKernel b c (y - s) * v s) (Icc 0 (max x y - 1)) := by
      refine ((delayKernel_continuousOn b c).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ?_).mul (hv.mono Icc_subset_Ici_self)
      change 0 ≤ y - s
      have hmax : max x y - y ≤ |y - x| := by
        rcases le_total x y with hxy | hyx'
        · rw [max_eq_right hxy, sub_self]; exact abs_nonneg _
        · rw [max_eq_left hyx']; exact hxy_abs
      linarith [hs.2]
    have h_int1 :
        IntervalIntegrable (fun s ↦ delayKernel b c (y - s) * v s) volume 0 (x - 1) := by
      refine (hy_cont.mono (Icc_subset_Icc_right ?_)).intervalIntegrable_of_Icc (by linarith [hx.1])
      linarith [le_max_left x y]
    have h_int2 :
        IntervalIntegrable (fun s ↦ delayKernel b c (y - s) * v s) volume (x - 1) (y - 1) := by
      rcases le_total x y with hxy | hyx'
      · refine (hy_cont.mono (Icc_subset_Icc (by linarith [hx.1])
          (by linarith [le_max_right x y]))).intervalIntegrable_of_Icc (by linarith)
      · exact ((hy_cont.mono (Icc_subset_Icc (by linarith [hy.1])
          (by linarith [le_max_left x y]))).intervalIntegrable_of_Icc (by linarith)).symm
    have hadj := intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2
    have hx_int :
        IntervalIntegrable (fun s ↦ delayKernel b c (x - s) * v s) volume 0 (x - 1) := by
      refine (((delayKernel_continuousOn b c).comp
        (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ by change 0 ≤ x - s; linarith [hs.2]).mul
        (hv.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (by linarith [hx.1])
    have hsub := intervalIntegral.integral_sub h_int1 hx_int
    have hdecomp :
        convHead b c v y - convHead b c v x =
          (∫ s in (0 : ℝ)..(x - 1), (delayKernel b c (y - s) - delayKernel b c (x - s)) * v s) +
            ∫ s in (x - 1)..(y - 1), delayKernel b c (y - s) * v s := by
      rw [convHead, convHead, ← hadj, add_sub_right_comm, ← hsub]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring
    have hterm1_lt :
        |∫ s in (0 : ℝ)..(x - 1), (delayKernel b c (y - s) - delayKernel b c (x - s)) * v s| ≤
          ε / 2 := by
      have hbd : ∀ s ∈ uIoc (0 : ℝ) (x - 1),
          ‖(delayKernel b c (y - s) - delayKernel b c (x - s)) * v s‖ ≤
            (ε / (2 * D * N)) * D := by
        intro s hs
        rw [uIoc_of_le (by linarith [hx.1]), mem_Ioc] at hs
        have hxs : x - s ∈ Icc 0 N := ⟨by linarith [hs.2], by linarith [hs.1, hx.2]⟩
        have hys : y - s ∈ Icc 0 N := ⟨by linarith [hs.2], by linarith [hs.1, hy.2]⟩
        have hsN : s ∈ Icc 0 N := ⟨hs.1.le, by linarith [hs.2, hx.2]⟩
        have hdist : dist (y - s) (x - s) < δ₁ := by
          rw [Real.dist_eq, show (y - s) - (x - s) = y - x by ring]
          exact hyx.trans_le hδ_le_δ₁
        have hkdiff := hδ₁ (y - s) hys (x - s) hxs hdist
        rw [Real.dist_eq, ← Real.norm_eq_abs] at hkdiff
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul hkdiff.le (hv_bd s hsN) (abs_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simp_rw [Real.norm_eq_abs] at hnorm
      rw [sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ x - 1 by linarith [hx.1])] at hnorm
      have hmul : (ε / (2 * D * N)) * D * (x - 1) ≤ (ε / (2 * D * N)) * D * N := by
        gcongr
        linarith [hx.2]
      have heq : (ε / (2 * D * N)) * D * N = ε / 2 := by field_simp
      linarith
    have hterm2_lt :
        |∫ s in (x - 1)..(y - 1), delayKernel b c (y - s) * v s| < ε / 2 := by
      have hbd : ∀ s ∈ uIoc (x - 1) (y - 1), ‖delayKernel b c (y - s) * v s‖ ≤ C * D := by
        intro s hs
        rcases mem_uIcc.1 (uIoc_subset_uIcc hs) with hs' | hs'
        · have hsN : s ∈ Icc 0 N := ⟨by linarith [hx.1, hs'.1], by linarith [hs'.2, hy.2]⟩
          have hys : y - s ∈ Icc 0 N := ⟨by linarith [hs'.2], by linarith [hx.1, hs'.1, hy.2]⟩
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hK_bd (y - s) hys) (hv_bd s hsN) (abs_nonneg _) hC_pos.le
        · have hsN : s ∈ Icc 0 N := ⟨by linarith [hy.1, hs'.1], by linarith [hs'.2, hx.2]⟩
          have hys : y - s ∈ Icc 0 N := ⟨by linarith [hs'.2], by linarith [hy.1, hs'.1, hy.2]⟩
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hK_bd (y - s) hys) (hv_bd s hsN) (abs_nonneg _) hC_pos.le
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, show (y - 1) - (x - 1) = y - x by ring] at hnorm
      have hlt : C * D * |y - x| < C * D * (ε / (2 * C * D)) := by
        gcongr
        exact hyx.trans_le hδ_le_eps
      have heq : C * D * (ε / (2 * C * D)) = ε / 2 := by field_simp
      linarith
    calc
      |convHead b c v y - convHead b c v x|
          ≤ |∫ s in (0 : ℝ)..(x - 1), (delayKernel b c (y - s) - delayKernel b c (x - s)) * v s| +
              |∫ s in (x - 1)..(y - 1), delayKernel b c (y - s) * v s| := by
            rw [hdecomp]; exact abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1_lt hterm2_lt
      _ = ε := add_halves ε
  have hmem : Ici 1 ∩ Iio N ∈ 𝓝[Ici 1] x₀ :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x₀))
  have hsub : Ici 1 ∩ Iio N ⊆ Icc 1 N := fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (hIcc_cont x₀ ⟨hx₀, (lt_add_one x₀).le⟩).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset hmem hsub)

private lemma delayConv_continuousOn_Ici (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    ContinuousOn (delayConv b c v) (Ici 0) := by
  have h1 : ContinuousOn (delayConv b c v) (Icc 0 1) :=
    delayConv_continuousOn_Icc_zero_one b c hv
  have h2 : ContinuousOn (delayConv b c v) (Ici 1) :=
    ((convHead_continuousOn_Ici_one b c hv).add
      (convTail_continuousOn_Ici_one b c hv)).congr fun x hx ↦
      delayConv_eq_convHead_add_convTail b c hv hx
  have hunion : Ici (0 : ℝ) = Icc 0 1 ∪ Ici 1 := by
    ext x
    simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro hx; rcases le_total x 1 with hx1 | hx1 <;> [exact Or.inl ⟨hx, hx1⟩; exact Or.inr hx1]
    · rintro (⟨hx, _⟩ | hx1) <;> linarith
  rw [hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici

private lemma delayKernel_eq_integral_of_ge_one (b c : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delayKernel b c u =
      Real.exp (-b) +
        ∫ r in (1 : ℝ)..u, (-b * delayKernel b c r - c * delayKernel b c (r - 1)) := by
  have hK_cont : ContinuousOn (delayKernel b c) (Icc 1 u) :=
    (delayKernel_continuousOn b c).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))
  have hK_deriv : ∀ r ∈ Ioo 1 u,
      HasDerivAt (delayKernel b c) (-b * delayKernel b c r - c * delayKernel b c (r - 1)) r :=
    fun r hr ↦ delayKernel_hasDerivAt_gt_one b c hr.1
  have hg_cont :
      ContinuousOn (fun r ↦ -b * delayKernel b c r - c * delayKernel b c (r - 1)) (Icc 1 u) := by
    refine (continuousOn_const.mul hK_cont).sub (continuousOn_const.mul ?_)
    exact (delayKernel_continuousOn b c).comp (continuous_id.sub continuous_const).continuousOn
      fun r hr ↦ by change 0 ≤ r - 1; linarith [hr.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hK_cont hK_deriv
    (hg_cont.intervalIntegrable_of_Icc hu)
  have hK1 : delayKernel b c 1 = Real.exp (-b) := by
    rw [delayKernel_of_mem_Icc b c ⟨zero_le_one, le_rfl⟩, mul_one]
  linarith

private lemma convHead_eq_integral (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) {x : ℝ} (hx : 1 ≤ x) :
    convHead b c v x =
      Real.exp (-b) * (∫ s in (0 : ℝ)..(x - 1), v s) +
        ∫ y in (1 : ℝ)..x, (-b * convHead b c v y - c * delayConv b c v (y - 1)) := by
  let Φ : ℝ → ℝ → ℝ :=
    fun s y ↦ (-b * delayKernel b c (y - s) - c * delayKernel b c (y - 1 - s)) * v s
  have hinner : ∀ s ∈ Icc (0 : ℝ) (x - 1),
      delayKernel b c (x - s) * v s =
        Real.exp (-b) * v s + ∫ y in (s + 1)..x, Φ s y := by
    intro s hs
    have hxs : 1 ≤ x - s := by linarith [hs.2]
    rw [delayKernel_eq_integral_of_ge_one b c hxs]
    have hmul :
        (∫ r in (1 : ℝ)..(x - s), (-b * delayKernel b c r - c * delayKernel b c (r - 1))) * v s =
          ∫ y in (s + 1)..x, Φ s y := by
      rw [← intervalIntegral.integral_mul_const]
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun r ↦ (-b * delayKernel b c r - c * delayKernel b c (r - 1)) * v s) s
        (a := s + 1) (b := x)
      simp only [add_sub_cancel_left] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [Φ]
      ring_nf
    rw [add_mul, hmul]
  have h_int_v : IntervalIntegrable (fun s ↦ Real.exp (-b) * v s) volume 0 (x - 1) :=
    ((continuousOn_const.mul (hv.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc
      (by linarith))
  have h_int_tot :
      IntervalIntegrable (fun s ↦ delayKernel b c (x - s) * v s) volume 0 (x - 1) := by
    refine (((delayKernel_continuousOn b c).comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ by change 0 ≤ x - s; linarith [hs.2]).mul
      (hv.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc (by linarith)
  have h_int_dbl :
      IntervalIntegrable (fun s ↦ ∫ y in (s + 1)..x, Φ s y) volume 0 (x - 1) := by
    refine (h_int_tot.sub h_int_v).congr fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs
    linarith [hinner s ⟨hs.1.le, hs.2⟩]
  have hsplit :
      convHead b c v x =
        Real.exp (-b) * (∫ s in (0 : ℝ)..(x - 1), v s) +
          ∫ s in (0 : ℝ)..(x - 1), ∫ y in (s + 1)..x, Φ s y := by
    rw [convHead, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h_int_v h_int_dbl]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith)] at hs
    exact hinner s hs
  let T : Set (ℝ × ℝ) := {p | p.1 + 1 ≤ p.2}
  have hT_closed : IsClosed T :=
    isClosed_le (continuous_fst.add continuous_const) continuous_snd
  let Kbox : Set (ℝ × ℝ) := Icc 0 (x - 1) ×ˢ Icc 1 x
  have hKT_compact : IsCompact (Kbox ∩ T) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right hT_closed
  have hΦ_cont : ContinuousOn Φ.uncurry (Kbox ∩ T) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ delayKernel b c (p.2 - p.1)) (Kbox ∩ T) :=
      (delayKernel_continuousOn b c).comp (continuous_snd.sub continuous_fst).continuousOn
        fun p hp ↦ by
          have hpT : p.1 + 1 ≤ p.2 := hp.2
          change 0 ≤ p.2 - p.1
          linarith
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ delayKernel b c (p.2 - 1 - p.1)) (Kbox ∩ T) :=
      (delayKernel_continuousOn b c).comp
        ((continuous_snd.sub continuous_const).sub continuous_fst).continuousOn
        fun p hp ↦ by
          have hpT : p.1 + 1 ≤ p.2 := hp.2
          change 0 ≤ p.2 - 1 - p.1
          linarith
    have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1) (Kbox ∩ T) :=
      hv.comp continuous_fst.continuousOn fun p hp ↦ hp.1.1.1
    exact ((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).mul h3
  let F : ℝ → ℝ → ℝ := fun s y ↦ T.indicator Φ.uncurry (s, y)
  have hint_prod :
      IntegrableOn F.uncurry (uIoc 0 (x - 1) ×ˢ uIoc 1 x) volume := by
    change IntegrableOn (T.indicator Φ.uncurry) (uIoc 0 (x - 1) ×ˢ uIoc 1 x) volume
    rw [integrableOn_indicator_iff hT_closed.measurableSet.nullMeasurableSet]
    refine (hΦ_cont.integrableOn_compact hKT_compact).mono_set ?_
    rw [inter_comm Kbox T, uIoc_of_le (by linarith), uIoc_of_le hx]
    exact inter_subset_inter_right T (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap hint_prod
  have hleft :
      (∫ s in (0 : ℝ)..(x - 1), ∫ y in (s + 1)..x, Φ s y) =
        ∫ s in (0 : ℝ)..(x - 1), ∫ y in (1 : ℝ)..x, T.indicator Φ.uncurry (s, y) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs1 : s + 1 ≤ x := by linarith [hs.2]
    have hlt : 1 < s + 1 := by linarith [hs.1]
    rw [intervalIntegral.integral_of_le hs1, intervalIntegral.integral_of_le hx]
    have hind : (fun y ↦ T.indicator Φ.uncurry (s, y)) = (Ici (s + 1)).indicator (Φ s) := by
      ext y
      simp only [indicator, mem_ofPred_eq, mem_Ici, T, Function.uncurry_apply_pair]
    rw [hind, setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc 1 x ∩ Ici (s + 1) = Icc (s + 1) x := by
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨_, hyx⟩, hsy⟩ ↦ ⟨hsy, hyx⟩,
        fun ⟨hsy, hyx⟩ ↦ ⟨⟨lt_of_lt_of_le hlt hsy, hyx⟩, hsy⟩⟩
    rw [hinter, integral_Icc_eq_integral_Ioc]
  have hright :
      (∫ y in (1 : ℝ)..x, ∫ s in (0 : ℝ)..(x - 1), T.indicator Φ.uncurry (s, y)) =
        ∫ y in (1 : ℝ)..x, (-b * convHead b c v y - c * delayConv b c v (y - 1)) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 ≤ y - 1 := by linarith [hy.1]
    have hyx : y - 1 ≤ x - 1 := by linarith [hy.2]
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hind : (fun s ↦ T.indicator Φ.uncurry (s, y)) =
        (Iic (y - 1)).indicator (fun s ↦ Φ s y) := by
      ext s
      simp only [indicator, mem_ofPred_eq, mem_Iic, T, Function.uncurry_apply_pair]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 (by linarith))
      · exact False.elim (h1 (by linarith))
      · rfl
    rw [hind, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioc 0 (x - 1) ∩ Iic (y - 1) = Ioc 0 (y - 1) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨hs0, _⟩, hsy⟩ ↦ ⟨hs0, hsy⟩, fun ⟨hs0, hsy⟩ ↦ ⟨⟨hs0, hsy.trans hyx⟩, hsy⟩⟩
    rw [hinter, ← intervalIntegral.integral_of_le hy0]
    have hi1 :
        IntervalIntegrable (fun s ↦ -b * (delayKernel b c (y - s) * v s)) volume 0 (y - 1) := by
      refine (continuousOn_const.mul (((delayKernel_continuousOn b c).comp
        (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ by change 0 ≤ y - s; linarith [hs.2]).mul
        (hv.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hy0
    have hi2 : IntervalIntegrable
        (fun s ↦ c * (delayKernel b c ((y - 1) - s) * v s)) volume 0 (y - 1) := by
      refine (continuousOn_const.mul (((delayKernel_continuousOn b c).comp
        (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ by change 0 ≤ (y - 1) - s; linarith [hs.2]).mul
        (hv.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hy0
    have heq_sub :
        (fun s ↦ Φ s y) =
          (fun s ↦ -b * (delayKernel b c (y - s) * v s) -
            c * (delayKernel b c ((y - 1) - s) * v s)) := by
      ext s
      simp only [Φ]
      ring
    rw [heq_sub, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [hsplit, hleft, hswap, hright]

private lemma convHead_hasDerivAt_gt_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (convHead b c v)
      (Real.exp (-b) * v (t - 1) - b * convHead b c v t - c * delayConv b c v (t - 1)) t := by
  have hv_prim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..(x - 1), v s) (v (t - 1) * 1) t :=
    (hasDerivAt_primitive_Ici hv (by linarith)).comp t ((hasDerivAt_id t).sub_const 1)
  have hG_cont :
      ContinuousOn (fun y ↦ -b * convHead b c v y - c * delayConv b c v (y - 1)) (Ici 1) := by
    refine (continuousOn_const.mul (convHead_continuousOn_Ici_one b c hv)).sub
      (continuousOn_const.mul ?_)
    exact (delayConv_continuousOn_Ici b c hv).comp (continuous_id.sub continuous_const).continuousOn
      fun y hy ↦ by change 0 ≤ y - 1; linarith [show (1 : ℝ) ≤ y from hy]
  have hG_prim :
      HasDerivAt
        (fun x ↦ ∫ y in (1 : ℝ)..x, (-b * convHead b c v y - c * delayConv b c v (y - 1)))
        (-b * convHead b c v t - c * delayConv b c v (t - 1)) t :=
    hasDerivAt_primitive_Ici hG_cont ht
  have hsum := (hv_prim.const_mul (Real.exp (-b))).add hG_prim
  have hev :
      convHead b c v =ᶠ[𝓝 t]
        (fun x ↦ Real.exp (-b) * (∫ s in (0 : ℝ)..(x - 1), v s) +
          ∫ y in (1 : ℝ)..x, (-b * convHead b c v y - c * delayConv b c v (y - 1))) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x (hx : 1 < x) ↦ ?_
    exact convHead_eq_integral b c hv hx.le
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

private lemma convHead_hasDerivWithinAt_one (b c : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Ici 0)) :
    HasDerivWithinAt (convHead b c v)
      (Real.exp (-b) * v 0 - b * convHead b c v 1 - c * delayConv b c v 0) (Ici 1) 1 := by
  have hv_0 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, v s) (v 0) (Ici 0) 0 :=
    hasDerivWithinAt_primitive_Ici_self hv
  have hsub_map : MapsTo (fun x : ℝ ↦ x - 1) (Ici 1) (Ici 0) :=
    fun x hx ↦ by change 0 ≤ x - 1; linarith [show (1 : ℝ) ≤ x from hx]
  have hsub_deriv : HasDerivWithinAt (fun x : ℝ ↦ x - 1) 1 (Ici 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt
  have hv_prim : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..(x - 1), v s) (v 0 * 1) (Ici 1) 1 :=
    hv_0.comp_of_eq 1 hsub_deriv hsub_map (by norm_num)
  have hG_cont :
      ContinuousOn (fun y ↦ -b * convHead b c v y - c * delayConv b c v (y - 1)) (Ici 1) := by
    refine (continuousOn_const.mul (convHead_continuousOn_Ici_one b c hv)).sub
      (continuousOn_const.mul ?_)
    exact (delayConv_continuousOn_Ici b c hv).comp (continuous_id.sub continuous_const).continuousOn
      fun y hy ↦ by change 0 ≤ y - 1; linarith [show (1 : ℝ) ≤ y from hy]
  have hG_prim :
      HasDerivWithinAt
        (fun x ↦ ∫ y in (1 : ℝ)..x, (-b * convHead b c v y - c * delayConv b c v (y - 1)))
        (-b * convHead b c v 1 - c * delayConv b c v 0) (Ici 1) 1 := by
    simpa using hasDerivWithinAt_primitive_Ici_self hG_cont
  have hsum := (hv_prim.const_mul (Real.exp (-b))).add hG_prim
  refine (hsum.congr (fun x hx ↦ convHead_eq_integral b c hv hx)
    (convHead_eq_integral b c hv le_rfl)).congr_deriv ?_
  ring

/-- Whenever `v` is continuous on `[0, ∞)`, `delayConvSol b c v` solves the zero-history
non-homogeneous linear delay equation `\eqref{non-hom}` on `[-1, ∞)`. -/
theorem isNonHomLinearDelaySol_delayConvSol {b c : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Ici 0)) :
    IsNonHomLinearDelaySol b c (fun _ ↦ 0) v (delayConvSol b c v) := by
  have hw_cont : ContinuousOn (delayConvSol b c v) (Ici (-1 : ℝ)) := by
    have h1 : ContinuousOn (delayConvSol b c v) (Icc (-1 : ℝ) 0) :=
      continuousOn_const.congr fun t ht ↦ delayConvSol_of_nonpos b c v ht.2
    have h2 : ContinuousOn (delayConvSol b c v) (Ici 0) :=
      (delayConv_continuousOn_Ici b c hv).congr fun t ht ↦ delayConvSol_eq_delayConv b c v ht
    have hunion : Ici (-1 : ℝ) = Icc (-1 : ℝ) 0 ∪ Ici 0 := by
      ext t
      simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro ht; rcases le_total t 0 with ht0 | ht0 <;> [exact Or.inl ⟨ht, ht0⟩; exact Or.inr ht0]
      · rintro (⟨ht, _⟩ | ht0) <;> linarith
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  refine ⟨hw_cont, fun t ht ↦ delayConvSol_of_nonpos b c v ht.2, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hprod := exp_neg_mul_primitive_hasDerivAt (b := b) hv ht
    have hev :
        delayConvSol b c v =ᶠ[𝓝 t]
          (fun x ↦ Real.exp (-b * x) * ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds ht ht1) fun x hx ↦ ?_
      rw [delayConvSol_eq_delayConv b c v hx.1.le,
        delayConv_eq_on_Icc_zero_one b c ⟨hx.1.le, hx.2.le⟩]
    have hwt :
        delayConvSol b c v t = Real.exp (-b * t) * ∫ s in (0 : ℝ)..t, Real.exp (b * s) * v s := by
      rw [delayConvSol_eq_delayConv b c v ht.le, delayConv_eq_on_Icc_zero_one b c ⟨ht.le, ht1.le⟩]
    have hwt1 : delayConvSol b c v (t - 1) = 0 := delayConvSol_of_nonpos b c v (by linarith)
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hwt, hwt1]
    ring
  · have hprod := (exp_neg_mul_primitive_hasDerivAt (b := b) hv zero_lt_one).hasDerivWithinAt
      (s := Iic 1)
    have hev_le :
        delayConvSol b c v =ᶠ[𝓝[≤] 1]
          (fun x ↦ Real.exp (-b * x) * ∫ s in (0 : ℝ)..x, Real.exp (b * s) * v s) := by
      refine Filter.eventually_of_mem (Icc_mem_nhdsLE zero_lt_one) fun x hx ↦ ?_
      rw [delayConvSol_eq_delayConv b c v hx.1, delayConv_eq_on_Icc_zero_one b c hx]
    have hw1 :
        delayConvSol b c v 1 = Real.exp (-b * 1) * ∫ s in (0 : ℝ)..1, Real.exp (b * s) * v s := by
      rw [delayConvSol_eq_delayConv b c v zero_le_one,
        delayConv_eq_on_Icc_zero_one b c ⟨zero_le_one, le_rfl⟩]
    have hleft :
        HasDerivWithinAt (delayConvSol b c v) (v 1 - b * delayConvSol b c v 1) (Iic 1) 1 := by
      refine (hprod.congr_of_eventuallyEq hev_le hw1).congr_deriv ?_
      rw [hw1]
    have hright_conv :
        HasDerivWithinAt (delayConv b c v) (v 1 - b * delayConv b c v 1) (Ici 1) 1 := by
      have hsum := (convHead_hasDerivWithinAt_one b c hv).add (convTail_hasDerivWithinAt_one b c hv)
      refine (hsum.congr (fun x hx ↦ delayConv_eq_convHead_add_convTail b c hv hx)
        (delayConv_eq_convHead_add_convTail b c hv le_rfl)).congr_deriv ?_
      rw [delayConv_eq_convHead_add_convTail b c hv le_rfl]
      simp only [delayConv_zero, mul_zero, sub_zero]
      ring
    have hright :
        HasDerivWithinAt (delayConvSol b c v) (v 1 - b * delayConvSol b c v 1) (Ici 1) 1 := by
      refine (hright_conv.congr
        (fun x hx ↦ delayConvSol_eq_delayConv b c v (zero_le_one.trans hx))
        (delayConvSol_eq_delayConv b c v zero_le_one)).congr_deriv ?_
      rw [delayConvSol_eq_delayConv b c v zero_le_one]
    have huniv : HasDerivWithinAt (delayConvSol b c v) (v 1 - b * delayConvSol b c v 1) univ 1 := by
      rw [← Iic_union_Ici]
      exact hleft.union hright
    have hw0 : delayConvSol b c v 0 = 0 := delayConvSol_of_nonpos b c v le_rfl
    refine (hasDerivWithinAt_univ.1 huniv).congr_deriv ?_
    rw [sub_self, hw0, mul_zero, sub_zero]
  · have hsum := (convHead_hasDerivAt_gt_one b c hv ht1).add (convTail_hasDerivAt_gt_one b c hv ht1)
    have hev_conv : delayConv b c v =ᶠ[𝓝 t] (fun x ↦ convHead b c v x + convTail b c v x) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun x (hx : 1 < x) ↦ ?_
      exact delayConv_eq_convHead_add_convTail b c hv hx.le
    have hconv_deriv :
        HasDerivAt (delayConv b c v)
          (v t - b * delayConv b c v t - c * delayConv b c v (t - 1)) t := by
      refine (hsum.congr_of_eventuallyEq hev_conv).congr_deriv ?_
      rw [delayConv_eq_convHead_add_convTail b c hv ht1.le]
      ring
    have hev_w : delayConvSol b c v =ᶠ[𝓝 t] delayConv b c v := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun x (hx : 1 < x) ↦ ?_
      exact delayConvSol_eq_delayConv b c v (by linarith)
    refine (hconv_deriv.congr_of_eventuallyEq hev_w).congr_deriv ?_
    rw [delayConvSol_eq_delayConv b c v (by linarith),
      delayConvSol_eq_delayConv b c v (by linarith)]

/-- **Variation-of-constants convolution representation (`\eqref{f0_plus-fv}`):**
For any `b, c : ℝ`, initial history `φ` continuous on `[-1, 0]`, forcing `v` continuous on `[0, ∞)`,
and solution `f` of `IsNonHomLinearDelaySol b c φ v f`, for every `t ≥ 0`:
`f(t) = f_{[0]}(t) + \int_0^t \mathfrak{K}(t') v(t - t')\,dt'`,
where `f_{[0]} = linearDelaySol b c φ (fun _ ↦ 0)`. -/
theorem nonHomLinearDelay_eq_add_conv
    {b c : ℝ} {φ v f : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0))
    (hv : ContinuousOn v (Set.Ici 0))
    (hf : IsNonHomLinearDelaySol b c φ v f)
    {t : ℝ} (ht : 0 ≤ t) :
    f t = linearDelaySol b c φ (fun _ ↦ 0) t +
      ∫ t' in (0 : ℝ)..t, delayKernel b c t' * v (t - t') := by
  have hf₀ := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφ
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0))
  have hw := isNonHomLinearDelaySol_delayConvSol (b := b) (c := c) hv
  have hsum :
      IsNonHomLinearDelaySol b c φ v
        (fun s ↦ linearDelaySol b c φ (fun _ ↦ 0) s + delayConvSol b c v s) := by
    refine ⟨hf₀.continuousOn.add hw.continuousOn, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · dsimp only
      rw [hf₀.init_eq hs, hw.init_eq hs, add_zero]
    · convert (hf₀.hasDerivAt hs).add (hw.hasDerivAt hs) using 1
      ring
  have huniq := isNonHomLinearDelaySol_unique hf hsum (by linarith : -1 ≤ t)
  rw [huniq, delayConvSol_eq_delayConv b c v ht, delayConv_eq_rev]

/-! ### Nonlinear Forcing Quadratic Bound -/

/-- Nonlinear forcing function `F(u, v) = -u(bu + cv)` from the split equation `\eqref{split}`. -/
@[expose] def nonlinearForcing (b c u v : ℝ) : ℝ :=
  -u * (b * u + c * v)

/-- Definitional equality for `nonlinearForcing`. -/
theorem nonlinearForcing_def (b c u v : ℝ) :
    nonlinearForcing b c u v = -u * (b * u + c * v) :=
  rfl

/-- Unfolding simp lemma for `nonlinearForcing`. -/
@[simp]
theorem nonlinearForcing_apply (b c u v : ℝ) :
    nonlinearForcing b c u v = -u * (b * u + c * v) :=
  rfl

/-- **Nonlinear forcing quadratic bound (`\eqref{bound_F}`):**
If `0 ≤ b`, `0 ≤ c`, `b + c = \tilde{\beta}`, `|w(t)| ≤ M`, and `|w(t - 1)| ≤ M`, then
`|F(w(t), w(t - 1))| ≤ \tilde{\beta} M |w(t)|` and `|F(w(t), w(t - 1))| ≤ \tilde{\beta} M^2`. -/
theorem nonlinearForcing_bound
    {b c βtilde M t : ℝ} {w : ℝ → ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : b + c = βtilde)
    (hw1 : |w t| ≤ M) (hw2 : |w (t - 1)| ≤ M) :
    |nonlinearForcing b c (w t) (w (t - 1))| ≤ βtilde * M * |w t| ∧
      |nonlinearForcing b c (w t) (w (t - 1))| ≤ βtilde * M ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg (w t)).trans hw1
  have hβ : 0 ≤ βtilde := hsum ▸ add_nonneg hb hc
  have h1 : |nonlinearForcing b c (w t) (w (t - 1))| ≤ βtilde * M * |w t| := by
    calc
      |nonlinearForcing b c (w t) (w (t - 1))|
          = |w t| * |b * w t + c * w (t - 1)| := by
            rw [nonlinearForcing_apply, abs_mul, abs_neg]
      _ ≤ |w t| * (|b * w t| + |c * w (t - 1)|) := by
            gcongr
            exact abs_add_le _ _
      _ = |w t| * (b * |w t| + c * |w (t - 1)|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
      _ ≤ |w t| * (b * M + c * M) := by gcongr
      _ = βtilde * M * |w t| := by
            rw [← add_mul, hsum]
            ring
  have h2 : |nonlinearForcing b c (w t) (w (t - 1))| ≤ βtilde * M ^ 2 := by
    calc
      |nonlinearForcing b c (w t) (w (t - 1))|
          ≤ βtilde * M * |w t| := h1
      _ ≤ βtilde * M * M := by gcongr
      _ = βtilde * M ^ 2 := by ring
  exact ⟨h1, h2⟩

/-! ### Section 11 Numerical Trapezoidal Algorithm -/

/-- Integrating-factor increment
`\delta i(t) = \tilde{\beta}[\eta - \gamma^* \int_t^{t+\eta} f(s-1)\,ds]`
over a step `[t, t + \eta]`. -/
@[expose] noncomputable def integratingFactorIncrement
    (βtilde γstar : ℝ) (f : ℝ → ℝ) (t η : ℝ) : ℝ :=
  βtilde * (η - γstar * ∫ s in t..(t + η), f (s - 1))

/-- Definitional equality for `integratingFactorIncrement`. -/
theorem integratingFactorIncrement_def (βtilde γstar : ℝ) (f : ℝ → ℝ) (t η : ℝ) :
    integratingFactorIncrement βtilde γstar f t η =
      βtilde * (η - γstar * ∫ s in t..(t + η), f (s - 1)) :=
  rfl

@[simp]
theorem integratingFactorIncrement_zero (βtilde γstar : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    integratingFactorIncrement βtilde γstar f t 0 = 0 := by
  simp [integratingFactorIncrement]

/-- Difference identity `\delta i(t) = i(t + \eta) - i(t)` for `0 ≤ t` and `0 ≤ \eta` when `f` is
continuous on `[-1, ∞)`. -/
theorem integratingFactorIncrement_eq
    (βtilde γstar : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici (-1 : ℝ)))
    {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) :
    integratingFactorIncrement βtilde γstar f t η =
      integratingFactor βtilde γstar f (t + η) - integratingFactor βtilde γstar f t := by
  have hf_shift : ContinuousOn (fun s ↦ f (s - 1)) (Ici 0) :=
    hf.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by change -1 ≤ s - 1; linarith [show (0 : ℝ) ≤ s from hs]
  have h1 : IntervalIntegrable (fun s ↦ f (s - 1)) volume 0 t :=
    (hf_shift.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have h2 : IntervalIntegrable (fun s ↦ f (s - 1)) volume t (t + η) :=
    (hf_shift.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).intervalIntegrable_of_Icc
      (by linarith)
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [integratingFactorIncrement_def, integratingFactor_def, integratingFactor_def,
    delayHistoryIntegral_def, delayHistoryIntegral_def, ← hadj]
  ring

/-- Exact step identity over `[t, t + \eta]` for `g = bernoulliInvSol` and
`f = logisticRecoverySol` (`0 ≤ t`, `0 ≤ \eta`) in `\label{Numeric}`. -/
theorem bernoulli_step_identity
    {βtilde βstar γstar : ℝ} {φ : ℝ → ℝ}
    (hβt : 0 < βtilde) (hβs : 0 < βstar)
    (hφ1 : ContinuousOn φ (Set.Icc (-1 : ℝ) 0))
    (hφ2 : ∀ t ∈ Set.Icc (-1 : ℝ) 0, 0 < φ t)
    {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) :
    let g := bernoulliInvSol βtilde βstar γstar φ
    let f := logisticRecoverySol βtilde βstar γstar φ
    g (t + η) =
      Real.exp (-integratingFactorIncrement βtilde γstar f t η) * g t +
        βstar * (1 - Real.exp (-integratingFactorIncrement βtilde γstar f t η)) +
        βtilde * βstar * γstar * Real.exp (-integratingFactor βtilde γstar f (t + η)) *
          ∫ s in t..(t + η), Real.exp (integratingFactor βtilde γstar f s) * f (s - 1) := by
  intro g f
  have hf_cont : ContinuousOn f (Ici (-1 : ℝ)) :=
    logisticRecoverySol_continuousOn hβt hβs hφ1 hφ2
  have hi_cont : ContinuousOn (integratingFactor βtilde γstar f) (Ici 0) :=
    continuousOn_integratingFactor βtilde γstar hf_cont
  have hf_shift : ContinuousOn (fun s ↦ f (s - 1)) (Ici 0) :=
    hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ by change -1 ≤ s - 1; linarith [show (0 : ℝ) ≤ s from hs]
  have hprod_cont :
      ContinuousOn (fun s ↦ Real.exp (integratingFactor βtilde γstar f s) * f (s - 1)) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn hi_cont).mul hf_shift
  have h1 :
      IntervalIntegrable (fun s ↦ Real.exp (integratingFactor βtilde γstar f s) * f (s - 1))
        volume 0 t :=
    (hprod_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have h2 :
      IntervalIntegrable (fun s ↦ Real.exp (integratingFactor βtilde γstar f s) * f (s - 1))
        volume t (t + η) :=
    (hprod_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).intervalIntegrable_of_Icc
      (by linarith)
  have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hrep1 := bernoulliInvSol_rep (γstar := γstar) hβt hβs hφ1 hφ2 (by linarith : 0 ≤ t + η)
  have hrep2 := bernoulliInvSol_rep (γstar := γstar) hβt hβs hφ1 hφ2 ht
  change Real.exp (integratingFactor βtilde γstar f (t + η)) * g (t + η) = _ at hrep1
  change Real.exp (integratingFactor βtilde γstar f t) * g t = _ at hrep2
  have hdiff :
      Real.exp (integratingFactor βtilde γstar f (t + η)) * g (t + η) -
        Real.exp (integratingFactor βtilde γstar f t) * g t =
      βstar * (Real.exp (integratingFactor βtilde γstar f (t + η)) -
        Real.exp (integratingFactor βtilde γstar f t)) +
      βtilde * βstar * γstar *
        ∫ s in t..(t + η), Real.exp (integratingFactor βtilde γstar f s) * f (s - 1) := by
    rw [hrep1, hrep2, ← hadj]
    ring
  have hincr := integratingFactorIncrement_eq βtilde γstar hf_cont ht hη
  have ha :
      Real.exp (-integratingFactor βtilde γstar f (t + η)) *
        Real.exp (integratingFactor βtilde γstar f (t + η)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hb :
      Real.exp (-integratingFactor βtilde γstar f (t + η)) *
        Real.exp (integratingFactor βtilde γstar f t) =
      Real.exp (-integratingFactorIncrement βtilde γstar f t η) := by
    rw [← Real.exp_add, hincr]
    congr 1
    ring
  have hmul :=
    congrArg (fun z ↦ Real.exp (-integratingFactor βtilde γstar f (t + η)) * z) hdiff
  have hL :
      Real.exp (-integratingFactor βtilde γstar f (t + η)) *
        (Real.exp (integratingFactor βtilde γstar f (t + η)) * g (t + η) -
          Real.exp (integratingFactor βtilde γstar f t) * g t) =
      g (t + η) - Real.exp (-integratingFactorIncrement βtilde γstar f t η) * g t := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ha, hb, one_mul]
  have hR :
      Real.exp (-integratingFactor βtilde γstar f (t + η)) *
        (βstar * (Real.exp (integratingFactor βtilde γstar f (t + η)) -
          Real.exp (integratingFactor βtilde γstar f t)) +
        βtilde * βstar * γstar *
          ∫ s in t..(t + η), Real.exp (integratingFactor βtilde γstar f s) * f (s - 1)) =
      βstar * (1 - Real.exp (-integratingFactorIncrement βtilde γstar f t η)) +
        βtilde * βstar * γstar * Real.exp (-integratingFactor βtilde γstar f (t + η)) *
          ∫ s in t..(t + η), Real.exp (integratingFactor βtilde γstar f s) * f (s - 1) := by
    rw [mul_add, mul_left_comm _ βstar, mul_sub, ha, hb]
    ring
  rw [hL, hR] at hmul
  linarith

/-- Trapezoidal rule approximation to the integrating-factor increment `\delta i(t)`:
`\tilde{\beta}\eta\{1 - \tfrac{1}{2}\gamma^*[f(t + \eta - 1) + f(t - 1)]\}`. -/
@[expose] noncomputable def trapezoidDeltaI (βtilde γstar : ℝ) (f : ℝ → ℝ) (t η : ℝ) : ℝ :=
  βtilde * η * (1 - (1 / 2 : ℝ) * γstar * (f (t + η - 1) + f (t - 1)))

/-- Definitional equality for `trapezoidDeltaI`. -/
theorem trapezoidDeltaI_def (βtilde γstar : ℝ) (f : ℝ → ℝ) (t η : ℝ) :
    trapezoidDeltaI βtilde γstar f t η =
      βtilde * η * (1 - (1 / 2 : ℝ) * γstar * (f (t + η - 1) + f (t - 1))) :=
  rfl

@[simp]
theorem trapezoidDeltaI_zero (βtilde γstar : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    trapezoidDeltaI βtilde γstar f t 0 = 0 := by
  simp [trapezoidDeltaI]

/-- One-step trapezoidal numerical update for `g(t + \eta)` from `\label{Numeric}`. -/
@[expose] noncomputable def trapezoidStep
    (βtilde βstar γstar : ℝ) (f : ℝ → ℝ) (g_t t η : ℝ) : ℝ :=
  g_t * Real.exp (-trapezoidDeltaI βtilde γstar f t η) +
    βstar * (1 - Real.exp (-trapezoidDeltaI βtilde γstar f t η)) +
    (1 / 2 : ℝ) * η * βtilde * βstar * γstar *
      (f (t + η - 1) + Real.exp (-trapezoidDeltaI βtilde γstar f t η) * f (t - 1))

/-- Definitional equality for `trapezoidStep`. -/
theorem trapezoidStep_def (βtilde βstar γstar : ℝ) (f : ℝ → ℝ) (g_t t η : ℝ) :
    trapezoidStep βtilde βstar γstar f g_t t η =
      g_t * Real.exp (-trapezoidDeltaI βtilde γstar f t η) +
        βstar * (1 - Real.exp (-trapezoidDeltaI βtilde γstar f t η)) +
        (1 / 2 : ℝ) * η * βtilde * βstar * γstar *
          (f (t + η - 1) + Real.exp (-trapezoidDeltaI βtilde γstar f t η) * f (t - 1)) :=
  rfl

@[simp]
theorem trapezoidStep_zero (βtilde βstar γstar : ℝ) (f : ℝ → ℝ) (g_t t : ℝ) :
    trapezoidStep βtilde βstar γstar f g_t t 0 = g_t := by
  simp [trapezoidStep]

/-- Exactness of the trapezoidal integrating-factor increment when `f` is constant on
`[t - 1, t + \eta - 1]`. -/
theorem trapezoidDeltaI_exact_of_const
    {βtilde γstar t η c₀ : ℝ} {f : ℝ → ℝ}
    (hη : 0 ≤ η)
    (hconst : ∀ s ∈ Set.Icc (t - 1) (t + η - 1), f s = c₀) :
    trapezoidDeltaI βtilde γstar f t η =
      integratingFactorIncrement βtilde γstar f t η := by
  have h1 : f (t - 1) = c₀ := hconst (t - 1) ⟨le_rfl, by linarith⟩
  have h2 : f (t + η - 1) = c₀ := hconst (t + η - 1) ⟨by linarith, le_rfl⟩
  have hint : ∫ s in t..(t + η), f (s - 1) = η * c₀ := by
    have hcongr : ∫ s in t..(t + η), f (s - 1) = ∫ _ in t..(t + η), c₀ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      exact hconst (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [trapezoidDeltaI_def, integratingFactorIncrement_def, h1, h2, hint]
  ring

/-- The exact Bernoulli step identity preserves the steady state `f ≡ 1`, `g(t) = 1` whenever
`\beta^* + \gamma^* = 1`. -/
theorem bernoulli_step_steady_state
    (βtilde βstar γstar t η : ℝ) (hsum : βstar + γstar = 1) :
    let f : ℝ → ℝ := fun _ ↦ 1
    Real.exp (-integratingFactorIncrement βtilde γstar f t η) * 1 +
      βstar * (1 - Real.exp (-integratingFactorIncrement βtilde γstar f t η)) +
      βtilde * βstar * γstar * Real.exp (-integratingFactor βtilde γstar f (t + η)) *
        ∫ s in t..(t + η), Real.exp (integratingFactor βtilde γstar f s) * f (s - 1) = 1 := by
  intro f
  have hi : ∀ u : ℝ, integratingFactor βtilde γstar f u = (βtilde * βstar) * u := by
    intro u
    rw [integratingFactor_def, delayHistoryIntegral_def, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one]
    have h1 : 1 - γstar = βstar := by linarith
    calc
      βtilde * (u - γstar * u) = βtilde * (1 - γstar) * u := by ring
      _ = (βtilde * βstar) * u := by rw [h1]
  have hincr : integratingFactorIncrement βtilde γstar f t η = (βtilde * βstar) * η := by
    rw [integratingFactorIncrement_def, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have h1 : 1 - γstar = βstar := by linarith
    calc
      βtilde * (η - γstar * (t + η - t)) = βtilde * (1 - γstar) * η := by ring
      _ = (βtilde * βstar) * η := by rw [h1]
  simp_rw [hi, hincr]
  rcases eq_or_ne (βtilde * βstar) 0 with hzero | hne
  · rw [hzero]
    simp
  · have hderiv : ∀ s ∈ uIcc t (t + η),
        HasDerivAt (fun u ↦ Real.exp ((βtilde * βstar) * u) / (βtilde * βstar))
          (Real.exp ((βtilde * βstar) * s)) s := by
      intro s _
      have hd := ((hasDerivAt_id s).const_mul (βtilde * βstar)).exp.div_const (βtilde * βstar)
      simp only [id_eq, mul_one] at hd
      refine hd.congr_deriv ?_
      rw [mul_div_assoc, div_self hne, mul_one]
    have hcont : Continuous (fun u : ℝ ↦ Real.exp ((βtilde * βstar) * u)) := by fun_prop
    have hint_raw := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable t (t + η))
    have hint :
        ∫ s in t..(t + η), Real.exp ((βtilde * βstar) * s) * (1 : ℝ) =
          (Real.exp ((βtilde * βstar) * (t + η)) - Real.exp ((βtilde * βstar) * t)) /
            (βtilde * βstar) := by
      simp_rw [mul_one]
      rw [hint_raw]
      ring
    rw [hint]
    have hexp1 :
        Real.exp (-((βtilde * βstar) * (t + η))) * Real.exp ((βtilde * βstar) * (t + η)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hexp2 :
        Real.exp (-((βtilde * βstar) * (t + η))) * Real.exp ((βtilde * βstar) * t) =
          Real.exp (-((βtilde * βstar) * η)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod :
        βtilde * βstar * γstar * Real.exp (-((βtilde * βstar) * (t + η))) *
          ((Real.exp ((βtilde * βstar) * (t + η)) - Real.exp ((βtilde * βstar) * t)) /
            (βtilde * βstar)) =
          γstar * (1 - Real.exp (-((βtilde * βstar) * η))) := by
      calc
        βtilde * βstar * γstar * Real.exp (-((βtilde * βstar) * (t + η))) *
            ((Real.exp ((βtilde * βstar) * (t + η)) - Real.exp ((βtilde * βstar) * t)) /
              (βtilde * βstar))
            = ((βtilde * βstar) / (βtilde * βstar)) * γstar *
                (Real.exp (-((βtilde * βstar) * (t + η))) * Real.exp ((βtilde * βstar) * (t + η)) -
                  Real.exp (-((βtilde * βstar) * (t + η))) * Real.exp ((βtilde * βstar) * t)) := by
              ring
        _ = 1 * γstar * (1 - Real.exp (-((βtilde * βstar) * η))) := by
            rw [div_self hne, hexp1, hexp2]
        _ = γstar * (1 - Real.exp (-((βtilde * βstar) * η))) := by ring
    rw [hprod]
    calc
      Real.exp (-((βtilde * βstar) * η)) * 1 +
          βstar * (1 - Real.exp (-((βtilde * βstar) * η))) +
          γstar * (1 - Real.exp (-((βtilde * βstar) * η)))
          = Real.exp (-((βtilde * βstar) * η)) +
              (βstar + γstar) * (1 - Real.exp (-((βtilde * βstar) * η))) := by ring
      _ = 1 := by rw [hsum]; ring

/-- Closed-form evaluation of `trapezoidStep` at the steady state `f ≡ 1`, `g_t = 1` when
`\beta^* + \gamma^* = 1`. Because the trapezoidal rule approximates
`\int_t^{t+\eta} \exp(i(s))\,ds` with third-order local truncation error, the steady-state
residual is `\gamma^* [ \frac{1}{2} x (1 + e^{-x}) - (1 - e^{-x}) ]` where
`x = \tilde{\beta}\beta^*\eta`. -/
theorem trapezoidStep_steady_state
    (βtilde βstar γstar t η : ℝ) (hsum : βstar + γstar = 1) :
    let x := βtilde * βstar * η
    trapezoidStep βtilde βstar γstar (fun _ ↦ 1) 1 t η =
      1 + γstar * ((1 / 2 : ℝ) * x * (1 + Real.exp (-x)) - (1 - Real.exp (-x))) := by
  intro x
  have h1 : 1 - γstar = βstar := by linarith
  have hdelta : trapezoidDeltaI βtilde γstar (fun _ ↦ 1) t η = x := by
    rw [trapezoidDeltaI_def]
    calc
      βtilde * η * (1 - (1 / 2 : ℝ) * γstar * (1 + 1)) = βtilde * (1 - γstar) * η := by ring
      _ = βtilde * βstar * η := by rw [h1]
  rw [trapezoidStep_def, hdelta]
  calc
    1 * Real.exp (-x) + βstar * (1 - Real.exp (-x)) +
        (1 / 2 : ℝ) * η * βtilde * βstar * γstar * (1 + Real.exp (-x) * 1)
        = Real.exp (-x) + (1 - γstar) * (1 - Real.exp (-x)) +
            γstar * ((1 / 2 : ℝ) * (βtilde * βstar * η) * (1 + Real.exp (-x))) := by
          rw [h1]
          ring
    _ = 1 + γstar * ((1 / 2 : ℝ) * x * (1 + Real.exp (-x)) - (1 - Real.exp (-x))) := by
          ring

private lemma trap_quad_residual_hasDerivAt (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (1 + Real.exp (-s)) - (1 - Real.exp (-s)))
      ((1 / 2 : ℝ) * (1 - (1 + u) * Real.exp (-u))) u := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-u) * -1) u := by
    simpa using (hasDerivAt_id u).neg.exp
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (1 + Real.exp (-s)))
      (((1 / 2 : ℝ) * 1) * (1 + Real.exp (-u)) +
        ((1 / 2 : ℝ) * u) * (0 + Real.exp (-u) * -1)) u :=
    ((hasDerivAt_id u).const_mul (1 / 2 : ℝ)).mul ((hasDerivAt_const u 1).add hexp)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (0 - Real.exp (-u) * -1) u :=
    (hasDerivAt_const u 1).sub hexp
  refine (h1.sub h2).congr_deriv ?_
  ring

private lemma trap_quad_residual_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 / 2 : ℝ) * x * (1 + Real.exp (-x)) - (1 - Real.exp (-x)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  let φ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u * (1 + Real.exp (-u)) - (1 - Real.exp (-u))
  let φ' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 - (1 + u) * Real.exp (-u))
  obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hx_pos
    (by fun_prop : ContinuousOn φ (Icc 0 x)) (fun u _ ↦ trap_quad_residual_hasDerivAt u)
  have hφ0 : φ 0 = 0 := by norm_num [φ]
  rw [hφ0, sub_zero, sub_zero] at hc_eq
  have hfc_nonneg : 0 ≤ φ' c := by
    have hexp_le : (1 + c) * Real.exp (-c) ≤ 1 := by
      calc
        (1 + c) * Real.exp (-c) = (c + 1) * Real.exp (-c) := by ring
        _ ≤ Real.exp c * Real.exp (-c) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    simp only [φ']
    linarith
  have hdiv : 0 ≤ φ x / x := hc_eq ▸ hfc_nonneg
  exact (div_nonneg_iff.1 hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)

private lemma trap_quad_residual_le {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * x * (1 + Real.exp (-x)) - (1 - Real.exp (-x)) ≤ x ^ 3 / 12 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  let χ : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (1 - (1 + u) * Real.exp (-u))
  let χ' : ℝ → ℝ := fun u ↦ u * (1 - Real.exp (-u))
  have hχ_deriv : ∀ u : ℝ, HasDerivAt χ (χ' u) u := by
    intro u
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-u) * -1) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.exp (-s))
        ((0 + 1) * Real.exp (-u) + (1 + u) * (Real.exp (-u) * -1)) u :=
      ((hasDerivAt_const u 1).add (hasDerivAt_id u)).mul hexp
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * u ^ (2 - 1)) / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    refine (hpow.sub ((hasDerivAt_const u 1).sub hmul)).congr_deriv ?_
    simp only [χ']
    ring
  have hχ_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ χ u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · norm_num [χ]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope χ χ' hu_pos
      (by fun_prop : ContinuousOn χ (Icc 0 u)) (fun s _ ↦ hχ_deriv s)
    have hχ0 : χ 0 = 0 := by norm_num [χ]
    rw [hχ0, sub_zero, sub_zero] at hc_eq
    have hχc : 0 ≤ χ' c := by
      have hexp_le : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hc_mem.1])
      simp only [χ']
      exact mul_nonneg hc_mem.1.le (sub_nonneg.2 hexp_le)
    have hdiv : 0 ≤ χ u / u := hc_eq ▸ hχc
    exact (div_nonneg_iff.1 hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  let ψ : ℝ → ℝ :=
    fun u ↦ u ^ 3 / 12 - ((1 / 2 : ℝ) * u * (1 + Real.exp (-u)) - (1 - Real.exp (-u)))
  let ψ' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * χ u
  have hψ_deriv : ∀ u ∈ Ioo 0 x, HasDerivAt ψ (ψ' u) u := by
    intro u _
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 12) ((3 * u ^ (3 - 1)) / 12) u :=
      (hasDerivAt_pow 3 u).div_const 12
    refine (hpow.sub (trap_quad_residual_hasDerivAt u)).congr_deriv ?_
    simp only [ψ', χ]
    ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hx_pos
    (by fun_prop : ContinuousOn ψ (Icc 0 x)) hψ_deriv
  have hψ0 : ψ 0 = 0 := by norm_num [ψ]
  rw [hψ0, sub_zero, sub_zero] at hc_eq
  have hψc : 0 ≤ ψ' c := mul_nonneg (by norm_num) (hχ_nonneg c hc_mem.1.le)
  have hdiv : 0 ≤ ψ x / x := hc_eq ▸ hψc
  have hψx : 0 ≤ ψ x := (div_nonneg_iff.1 hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  simp only [ψ] at hψx
  linarith

/-- Third-order local truncation error bound at steady state (`f ≡ 1`, `g_t = 1`,
`\beta^* + \gamma^* = 1`): for non-negative parameters and step size `\eta ≥ 0`,
`0 ≤ trapezoidStep \tilde{\beta} \beta^* \gamma^* (fun _ ↦ 1) 1 t \eta - 1 ≤
(1 / 12) \gamma^* (\tilde{\beta}\beta^*\eta)^3`. -/
theorem trapezoidStep_steady_state_error_bound
    {βtilde βstar γstar : ℝ} (t : ℝ) {η : ℝ}
    (hβt : 0 ≤ βtilde) (hβs : 0 ≤ βstar) (hγs : 0 ≤ γstar) (hsum : βstar + γstar = 1)
    (hη : 0 ≤ η) :
    0 ≤ trapezoidStep βtilde βstar γstar (fun _ ↦ 1) 1 t η - 1 ∧
      trapezoidStep βtilde βstar γstar (fun _ ↦ 1) 1 t η - 1 ≤
        (1 / 12 : ℝ) * γstar * (βtilde * βstar * η) ^ 3 := by
  rw [trapezoidStep_steady_state βtilde βstar γstar t η hsum]
  set x := βtilde * βstar * η
  have hx : 0 ≤ x := by positivity
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact mul_nonneg hγs (trap_quad_residual_nonneg hx)
  · rw [add_sub_cancel_left]
    calc
      γstar * ((1 / 2 : ℝ) * x * (1 + Real.exp (-x)) - (1 - Real.exp (-x)))
          ≤ γstar * (x ^ 3 / 12) := mul_le_mul_of_nonneg_left (trap_quad_residual_le hx) hγs
      _ = (1 / 12 : ℝ) * γstar * x ^ 3 := by ring

/-- Exact steady-state invariance characterization for `trapezoidStep`: under
`\beta^* + \gamma^* = 1`, `trapezoidStep \tilde{\beta} \beta^* \gamma^* (fun _ ↦ 1) 1 t \eta = 1`
holds if and only if `\gamma^* = 0 ∨ \tilde{\beta} = 0 ∨ \beta^* = 0 ∨ \eta = 0`. -/
theorem trapezoidStep_steady_state_iff
    (βtilde βstar γstar t η : ℝ) (hsum : βstar + γstar = 1) :
    trapezoidStep βtilde βstar γstar (fun _ ↦ 1) 1 t η = 1 ↔
      γstar = 0 ∨ βtilde = 0 ∨ βstar = 0 ∨ η = 0 := by
  rw [trapezoidStep_steady_state βtilde βstar γstar t η hsum]
  set x := βtilde * βstar * η
  let φ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u * (1 + Real.exp (-u)) - (1 - Real.exp (-u))
  let φ' : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 - (1 + u) * Real.exp (-u))
  have hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := trap_quad_residual_hasDerivAt
  have hφ_pos : ∀ u : ℝ, u ≠ 0 → 0 < φ' u := by
    intro u hu
    have hexp_lt : (1 + u) * Real.exp (-u) < 1 := by
      calc
        (1 + u) * Real.exp (-u) = (u + 1) * Real.exp (-u) := by ring
        _ < Real.exp u * Real.exp (-u) :=
            mul_lt_mul_of_pos_right (Real.add_one_lt_exp hu) (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
    simp only [φ']
    linarith
  have hφ_zero : φ x = 0 ↔ x = 0 := by
    have hφ0 : φ 0 = 0 := by norm_num [φ]
    constructor
    · intro hx0
      by_contra hx
      rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hx_neg
          (by fun_prop : ContinuousOn φ (Icc x 0)) (fun u _ ↦ hderiv u)
        have hfc : 0 < φ' c := hφ_pos c hc_mem.2.ne
        rw [hφ0, hx0, sub_zero, zero_sub, zero_div] at hc_eq
        linarith
      · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hx_pos
          (by fun_prop : ContinuousOn φ (Icc 0 x)) (fun u _ ↦ hderiv u)
        have hfc : 0 < φ' c := hφ_pos c hc_mem.1.ne'
        rw [hφ0, hx0, sub_zero, sub_zero, zero_div] at hc_eq
        linarith
    · intro hx0
      rw [hx0]
      exact hφ0
  have heq : (1 + γstar * φ x = 1) ↔ γstar * φ x = 0 := by
    constructor <;> intro h <;> linarith
  change (1 + γstar * φ x = 1) ↔ _
  rw [heq, mul_eq_zero, hφ_zero]
  simp only [x, mul_eq_zero]
  tauto

end Papers.arxiv_2206_03133
