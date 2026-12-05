module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.FellerBoundary
public import Papers.arxiv_2204_09354.ExampleA.Resolvent
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Example A Exit Laws, Regular Boundary, and Four Parameter Regimes

Formalizes the lifetime exit law `\eqref{exa1:1}`, generator kernel triviality, regular Feller
boundary (`κ = 1`), and the four parameter regimes of Section 6.1 (`\ref{exa1}`,
`konkusarchiv.tex`, ll. 859–883):

1. Conservative sticky/slowly reflecting Brownian motion (`c = 0`).
2. Elementary exit (`b = 0`, `a > 0`, `c ≥ 0`) with exponential exit measure at `0`.
3. Elastic Brownian motion (`a = 0`, `b > 0`, `c ≥ 0`).
4. Minimal Brownian motion (`a = b = 0 ≠ c`) on `halfLineC0Submodule := {f | f(0) = 0}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped NNReal OnePoint Polynomial Topology

namespace Papers.arxiv_2204_09354

/-! ### 5. Non-conservativity, lifetime exit law `\eqref{exa1:1}`, kernel, and boundary -/

section ExitLawsAndRegularBoundary

private lemma hasDerivAt_exp_mul' (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp

private lemma exaAResolventD_denom_pos' {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) : 0 < 2 * a * lam + b * √(2 * lam) + c := by
  have hsqrt : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by linarith)
  rcases ha.lt_or_eq with ha_pos | rfl
  · have := mul_pos (by positivity : 0 < 2 * a) hlam; have := mul_nonneg hb hsqrt.le; linarith
  · have := mul_pos (by linarith : 0 < b) hsqrt; linarith

private lemma integral_Ioi_exp_neg_mul' {μ : ℝ} (hμ : 0 < μ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) = μ⁻¹ := by
  have hlim : Tendsto (fun y : ℝ ↦ -μ⁻¹ * Real.exp (-μ * y)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))).const_mul (-μ⁻¹)
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -μ⁻¹ * Real.exp (-μ * t)) (Real.exp (-μ * y)) y := fun y _ ↦
    ((hasDerivAt_exp_mul' (-μ) y).const_mul (-μ⁻¹)).congr_deriv (by field_simp [hμ.ne'])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (exp_neg_integrableOn_Ioi 0 hμ) hlim]; simp

theorem exaAResolventC_one {lam : ℝ} (hlam : 0 < lam) :
    exaAResolventC lam 1 = (2 * lam)⁻¹ := by
  set μ := √(2 * lam); have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  rw [exaAResolventC_def]
  simp only [halfLineExtend_one, mul_one]
  rw [integral_Ioi_exp_neg_mul' hμ, one_div, ← mul_inv, ← sq, Real.sq_sqrt (by linarith)]

theorem exaAResolventD_one {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) :
    exaAResolventD a b c lam 1 =
      (2 * a * lam + b * √(2 * lam) - c) / (2 * lam * (2 * a * lam + b * √(2 * lam) + c)) := by
  rw [exaAResolventD_def, exaAResolventC_one hlam, ContinuousMap.one_apply]
  have hden := (exaAResolventD_denom_pos' ha hb hc hab hlam).ne'
  field_simp [hlam.ne', hden]; ring

private lemma integral_Ioi_exp_neg_mul_abs_one {μ x : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * |x - y|) = μ⁻¹ * (2 - Real.exp (-μ * x)) := by
  have h1 := integral_Ioi_exp_neg_mul_abs_eq hμ 1 hx
  simp only [halfLineExtend_one, mul_one] at h1
  have hint_pos : ∫ y in (0 : ℝ)..x, Real.exp (μ * y) = μ⁻¹ * (Real.exp (μ * x) - 1) := by
    have hd : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ ↦ μ⁻¹ * Real.exp (μ * t))
        (Real.exp (μ * y)) y := fun y _ ↦
      ((hasDerivAt_exp_mul' μ y).const_mul μ⁻¹).congr_deriv (by field_simp [hμ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y ↦ Real.exp (μ * y)).intervalIntegrable 0 x)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hint_neg : ∫ y in (0 : ℝ)..x, Real.exp (-μ * y) = μ⁻¹ * (1 - Real.exp (-μ * x)) := by
    have hd : ∀ y ∈ Set.uIcc 0 x, HasDerivAt (fun t : ℝ ↦ -μ⁻¹ * Real.exp (-μ * t))
        (Real.exp (-μ * y)) y := fun y _ ↦
      ((hasDerivAt_exp_mul' (-μ) y).const_mul (-μ⁻¹)).congr_deriv (by field_simp [hμ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y ↦ Real.exp (-μ * y)).intervalIntegrable 0 x)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hexp : Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [h1, hint_pos, hint_neg, integral_Ioi_exp_neg_mul' hμ]
  linear_combination (2 * μ⁻¹) * hexp

theorem exaAResolventOp_one_coe {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hlam : 0 < lam) (x : ℝ≥0) :
    exaAResolventOp a b c lam ha hb hc hab hlam 1 (x : HalfLineComp) =
      lam⁻¹ - (c / (lam * (2 * a * lam + b * √(2 * lam) + c))) *
        Real.exp (-√(2 * lam) * (x : ℝ)) := by
  set μ := √(2 * lam); have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  have hsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  rw [exaAResolventOp_apply_coe]
  simp only [halfLineExtend_one, mul_one]
  rw [integral_Ioi_exp_neg_mul_abs_one hμ x.coe_nonneg, exaAResolventD_one ha hb hc hab hlam]
  have hden := (exaAResolventD_denom_pos' ha hb hc hab hlam).ne'
  rw [show (1 / μ) * (μ⁻¹ * (2 - Real.exp (-μ * (x : ℝ)))) =
      (2 * lam)⁻¹ * (2 - Real.exp (-μ * (x : ℝ))) by
    rw [← hsq]; field_simp [hμ.ne']]
  rw [show √(2 * lam) = μ from rfl] at hden ⊢
  have hden2 : μ * b + lam * a * 2 + c ≠ 0 := by
    linarith [exaAResolventD_denom_pos' ha hb hc hab hlam]
  simp only [neg_mul]; field_simp [hlam.ne', hden, hden2]
  linear_combination Real.exp (-(μ * (x : ℝ))) * mul_inv_cancel₀ hden2

/-- Explicit lifetime exit law `\eqref{exa1:1}` at `x : ℝ≥0`. -/
theorem lifetimeExitLaw_exaASemigroup_coe {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) (x : ℝ≥0) :
    lifetimeExitLaw (exaASemigroup a b c ha hb hc hab).resolventFun lam (x : HalfLineComp) =
      (c / (2 * a * lam + b * √(2 * lam) + c)) * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  rw [lifetimeExitLaw_apply, resolventFun_exaASemigroup ha hb hc hab hlam,
    exaAResolventOp_one_coe ha hb hc hab hlam x]
  field_simp [hlam.ne', (exaAResolventD_denom_pos' ha hb hc hab hlam).ne']; ring

theorem lifetimeExitLaw_exaASemigroup_infty {a b c lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) (hlam : 0 < lam) :
    lifetimeExitLaw (exaASemigroup a b c ha hb hc hab).resolventFun lam (∞ : HalfLineComp) = 0 := by
  rw [lifetimeExitLaw_apply, resolventFun_exaASemigroup ha hb hc hab hlam,
    exaAResolventOp_apply_infty, ContinuousMap.one_apply]
  field_simp [hlam.ne']; ring

/-- For `c > 0`, `exaAGenerator a b c` has trivial kernel `⊥`. -/
theorem ker_exaAGenerator_eq_bot {a b c : ℝ} (hc : 0 < c) :
    (exaAGenerator a b c).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']; rintro f hAf
  obtain ⟨f', f'', hc', hd, hbc⟩ := f.2
  have hf''0 : f'' = 0 := by
    have h := exaAGenerator_apply_eq_of_hasDerivWithinAt f hd
    rw [hAf] at h; ext z
    have hz : (0 : ℝ) = (1 / 2 : ℝ) * f'' z := congrArg (fun g : C(HalfLineComp, ℝ) ↦ g z) h
    change f'' z = 0; linarith
  have hf'_const : ∀ y : ℝ, 0 ≤ y → f' y = f' 0 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f' (fun _ ↦ 0) hy_pos
        (hc'.mono (Icc_subset_Ici_self)) fun t ht ↦ by
          have hd_t := (hd t ht.1.le).2; rw [hf''0, ContinuousMap.zero_apply] at hd_t
          exact hd_t.hasDerivAt (Ici_mem_nhds ht.1)
      rw [eq_comm, div_eq_zero_iff] at hξ
      exact sub_eq_zero.mp (hξ.resolve_right (sub_ne_zero.mpr hy_pos.ne'))
  have hf_lin : ∀ y : ℝ, 0 ≤ y →
      halfLineExtend (f : C(HalfLineComp, ℝ)) y - halfLineExtend (f : C(HalfLineComp, ℝ)) 0 =
        f' 0 * y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope
        (halfLineExtend (f : C(HalfLineComp, ℝ))) f' hy_pos
        ((continuous_halfLineExtend _).continuousOn.mono Icc_subset_Ici_self)
        fun t ht ↦ ((hd t ht.1.le).1).hasDerivAt (Ici_mem_nhds ht.1)
      rw [hf'_const ξ hξmem.1.le, eq_div_iff (sub_ne_zero.mpr hy_pos.ne')] at hξ
      linarith
  have hf'0 : f' 0 = 0 := by
    by_contra hne
    let y : ℝ := (2 * ‖(f : C(HalfLineComp, ℝ))‖ + 1) / |f' 0|
    have hy : 0 < y := div_pos (by positivity) (abs_pos.mpr hne)
    have hbd : |f' 0 * y| ≤ 2 * ‖(f : C(HalfLineComp, ℝ))‖ := by
      rw [← hf_lin y hy.le]
      have hb1 := abs_halfLineExtend_le (f : C(HalfLineComp, ℝ)) y
      have hb2 := abs_halfLineExtend_le (f : C(HalfLineComp, ℝ)) 0
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos hy, show |f' 0| * y = 2 * ‖(f : C(HalfLineComp, ℝ))‖ + 1 by
      dsimp only [y]; field_simp [(abs_pos.mpr hne).ne']] at hbd
    linarith
  have hf0 : (f : C(HalfLineComp, ℝ)) (0 : ℝ≥0) = 0 := by
    have hf''00 : f'' (0 : ℝ≥0) = 0 := by simp [hf''0]
    rw [hf''00, hf'0, mul_zero, mul_zero, sub_self, zero_add] at hbc
    exact (mul_eq_zero.mp hbc).resolve_left hc.ne'
  have hf_coe : ∀ x : ℝ≥0, (f : C(HalfLineComp, ℝ)) (x : HalfLineComp) = 0 := fun x ↦ by
    have hlin := hf_lin (x : ℝ) x.coe_nonneg
    rw [hf'0, zero_mul, halfLineExtend_coe, halfLineExtend_def, Real.toNNReal_zero, hf0,
      sub_zero] at hlin
    exact hlin
  ext z; induction z using OnePoint.rec with
  | infty =>
    have h0 : Tendsto (halfLineExtend (f : C(HalfLineComp, ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun y hy ↦ by
        rw [halfLineExtend_of_nonneg _ hy]; exact (hf_coe ⟨y, hy⟩).symm⟩)
    exact tendsto_nhds_unique (tendsto_halfLineExtend_atTop _) h0
  | coe x => exact hf_coe x

theorem isExcessive_exaASemigroup_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) :
    IsExcessive (exaASemigroup a b c ha hb hc hab).resolventFun 1 :=
  (IsFellerResolvent.isExcessive_one (isFellerResolvent_exaASemigroup ha hb hc hab))

theorem isExitLaw_lifetimeExitLaw_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hab : 0 < a + b) :
    IsExitLaw (exaASemigroup a b c ha hb hc.le hab).resolventFun
      (lifetimeExitLaw (exaASemigroup a b c ha hb hc.le hab).resolventFun) := by
  refine IsFellerResolvent.isExitLaw_lifetimeExitLaw
    (isFellerResolvent_exaASemigroup ha hb hc.le hab) fun hcons ↦ ?_
  have h1 := hcons 1 one_pos
  have hval := congrArg (fun g : C(HalfLineComp, ℝ) ↦ g (0 : ℝ≥0)) h1
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply] at hval
  have hlife := lifetimeExitLaw_exaASemigroup_coe ha hb hc.le hab one_pos 0
  rw [lifetimeExitLaw_apply, hval, sub_self, NNReal.coe_zero, mul_zero,
    Real.exp_zero, mul_one] at hlife
  have hpos : 0 < c / (2 * a * 1 + b * √(2 * 1) + c) :=
    div_pos hc (exaAResolventD_denom_pos' ha hb hc.le hab one_pos)
  linarith

/-- For `c > 0`, `exaASemigroup a b c` has a regular Feller boundary with `κ = 1` exit point. -/
theorem hasRegularFellerBoundary_exaASemigroup {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hab : 0 < a + b) :
    HasRegularFellerBoundary (exaASemigroup a b c ha hb hc.le hab).resolventFun 1 := by
  have hker : ∀ f : C(HalfLineComp, ℝ), (∃ lam : ℝ, 0 < lam ∧
      lam • (exaASemigroup a b c ha hb hc.le hab).resolventFun lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (fun _ _ ↦ rfl)).mpr (by
      rw [generator_exaASemigroup ha hb hc.le hab]; exact ker_exaAGenerator_eq_bot hc)
  have hnt : (1 : ℝ) • (exaASemigroup a b c ha hb hc.le hab).resolventFun 1 1 ≠
      (1 : C(HalfLineComp, ℝ)) := fun heq ↦ by
    have hval := congrArg (fun g : C(HalfLineComp, ℝ) ↦ g (0 : ℝ≥0)) heq
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply] at hval
    have hlife := lifetimeExitLaw_exaASemigroup_coe ha hb hc.le hab one_pos 0
    rw [lifetimeExitLaw_apply, hval, sub_self, NNReal.coe_zero, mul_zero,
      Real.exp_zero, mul_one] at hlife
    linarith [div_pos hc (exaAResolventD_denom_pos' ha hb hc.le hab one_pos)]
  exact ⟨fun _ ↦ 1, hker, fun _ ↦ isExcessive_exaASemigroup_one ha hb hc.le hab,
    fun _ ↦ ⟨1, one_pos, hnt⟩, by simp⟩

end ExitLawsAndRegularBoundary

/-! ### 6. Four special parameter regimes (`konkusarchiv.tex` ll. 870–881) -/

section SpecialCases

/-! #### 6.1 Conservative sticky/slowly reflecting Brownian motion (`c = 0`) -/

theorem one_mem_exaADomain_zero (a b : ℝ) : (1 : C(HalfLineComp, ℝ)) ∈ exaADomain a b 0 :=
  ⟨0, 0, continuousOn_const, fun x _ ↦
    ⟨hasDerivWithinAt_const x (Set.Ici 0) (1 : ℝ),
      hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)⟩, by simp⟩

theorem exaAGenerator_zero_one (a b : ℝ) :
    exaAGenerator a b 0 ⟨1, one_mem_exaADomain_zero a b⟩ = 0 := by
  rw [exaAGenerator_apply_eq_of_hasDerivWithinAt ⟨1, one_mem_exaADomain_zero a b⟩ (f' := 0)
    (f'' := 0) fun x _ ↦ ⟨hasDerivWithinAt_const x (Set.Ici 0) (1 : ℝ),
      hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)⟩]
  simp

theorem isConservative_resolvent_exaASemigroup_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hab : 0 < a + b) :
    IsFellerResolvent.isConservative (exaASemigroup a b c ha hb hc hab).resolventFun ↔ c = 0 := by
  constructor
  · intro hcons
    have hlife := lifetimeExitLaw_exaASemigroup_coe ha hb hc hab one_pos 0
    have hval := congrArg (fun g : C(HalfLineComp, ℝ) ↦ g (0 : ℝ≥0)) (hcons 1 one_pos)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply] at hval
    rw [lifetimeExitLaw_apply, hval, sub_self, NNReal.coe_zero, mul_zero,
      Real.exp_zero, mul_one] at hlife
    have hden := exaAResolventD_denom_pos' ha hb hc hab one_pos
    exact (div_eq_zero_iff.mp hlife.symm).resolve_right hden.ne'
  · rintro rfl
    exact (isConservative_iff_isConservative_resolventFun (exaASemigroup a b 0 ha hb le_rfl hab)).mp
      ((isConservative_iff_mem_domain_generator_eq_zero _).mpr (by
        rw [generator_exaASemigroup ha hb le_rfl hab]
        exact ⟨one_mem_exaADomain_zero a b, exaAGenerator_zero_one a b⟩))

theorem isConservative_exaASemigroup_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) :
    IsFellerSemigroupC.isConservative (exaASemigroup a b c ha hb hc hab) ↔ c = 0 := by
  rw [isConservative_iff_isConservative_resolventFun]
  exact isConservative_resolvent_exaASemigroup_iff ha hb hc hab

theorem lifetimeExitLaw_exaASemigroup_of_c_eq_zero {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hlam : 0 < lam) :
    lifetimeExitLaw (exaASemigroup a b 0 ha hb le_rfl hab).resolventFun lam = 0 := by
  ext z; induction z using OnePoint.rec with
  | infty => exact lifetimeExitLaw_exaASemigroup_infty ha hb le_rfl hab hlam
  | coe x => simp [lifetimeExitLaw_exaASemigroup_coe ha hb le_rfl hab hlam x]

/-! #### 6.2 Elementary exit (`b = 0`, `a > 0, c ≥ 0`) -/

theorem exaADomain_b_eq_zero_iff {a c : ℝ} (ha : a ≠ 0) {f : C(HalfLineComp, ℝ)} :
    f ∈ exaADomain a 0 c ↔
      ∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)),
        ContinuousOn f' (Set.Ici 0) ∧
          (∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
            HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) ∧
          f'' (0 : ℝ≥0) = -(c / a) * f (0 : ℝ≥0) := by
  simp only [mem_exaADomain_iff, zero_mul, sub_zero]
  refine exists₂_congr fun f' f'' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h; field_simp [ha]; linarith
  · intro h; rw [h]; field_simp [ha]; ring

theorem lifetimeExitLaw_exaASemigroup_b_eq_zero_coe {a c lam : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hlam : 0 < lam) (x : ℝ≥0) :
    lifetimeExitLaw (exaASemigroup a 0 c ha.le le_rfl hc (by linarith)).resolventFun lam
        (x : HalfLineComp) =
      (c / (2 * a * lam + c)) * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  simpa using lifetimeExitLaw_exaASemigroup_coe ha.le le_rfl hc (by linarith) hlam x

theorem elementaryExit_factor_eq_laplaceTransform_expMeasure {a c lam : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hlam : 0 < lam) :
    c / (2 * a * lam + c) =
      TauCeti.laplaceTransform (TauCeti.Probability.nnrealExpMeasure (c / (2 * a))) lam := by
  have hα : 0 < c / (2 * a) := div_pos hc (by linarith)
  rw [TauCeti.laplaceTransform_apply, TauCeti.Probability.nnrealExpMeasure_def,
    MeasureTheory.integral_map continuous_real_toNNReal.aemeasurable
      (by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(lam * (t : ℝ))))).aestronglyMeasurable]
  have hae : (fun y : ℝ ↦ Real.exp (-(lam * (y.toNNReal : ℝ)))) =ᵐ[expMeasure (c / (2 * a))]
      fun y : ℝ ↦ Real.exp ((-lam) * y) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (c / (2 * a))] with y (hy : 0 < y)
    rw [Real.coe_toNNReal y hy.le]; congr 1; ring
  rw [integral_congr_ae hae]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hα (by linarith : -lam < c / (2 * a))
  simp only [mgf, id_eq] at hmgf; rw [hmgf, sub_neg_eq_add]; field_simp [ha.ne']; ring

theorem exitMeasure_exaASemigroup_b_eq_zero_at_zero {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    exitMeasure (lifetimeExitLaw
        (exaASemigroup a 0 c ha.le le_rfl hc.le (by linarith)).resolventFun)
        ((0 : ℝ≥0) : HalfLineComp) =
      TauCeti.Probability.nnrealExpMeasure (c / (2 * a)) := by
  have hExit := isExitLaw_lifetimeExitLaw_exaASemigroup ha.le le_rfl hc (by linarith)
  have hR := isFellerResolvent_exaASemigroup ha.le le_rfl hc.le (by linarith)
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure
    (div_pos hc (by linarith : 0 < 2 * a))
  refine (hExit.eq_exitMeasure hR ((0 : ℝ≥0) : HalfLineComp) fun lam hlam ↦ ?_).symm
  rw [lifetimeExitLaw_exaASemigroup_b_eq_zero_coe ha hc.le hlam 0, NNReal.coe_zero, mul_zero,
    Real.exp_zero, mul_one]
  exact elementaryExit_factor_eq_laplaceTransform_expMeasure ha hc hlam

/-! #### 6.3 Elastic Brownian motion (`a = 0`, `b > 0, c ≥ 0`) -/

theorem exaADomain_a_eq_zero_iff {b c : ℝ} (hb : b ≠ 0) {f : C(HalfLineComp, ℝ)} :
    f ∈ exaADomain 0 b c ↔
      ∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)),
        ContinuousOn f' (Set.Ici 0) ∧
          (∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
            HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x) ∧
          f' 0 = (c / b) * f (0 : ℝ≥0) := by
  simp only [mem_exaADomain_iff, zero_mul, zero_sub]
  refine exists₂_congr fun f' f'' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h; field_simp [hb]; linarith
  · intro h; rw [h]; field_simp [hb]; ring

theorem lifetimeExitLaw_exaASemigroup_a_eq_zero_coe {b c lam : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hlam : 0 < lam) (x : ℝ≥0) :
    lifetimeExitLaw (exaASemigroup 0 b c le_rfl hb.le hc (by linarith)).resolventFun lam
        (x : HalfLineComp) =
      (c / (b * √(2 * lam) + c)) * Real.exp (-√(2 * lam) * (x : ℝ)) := by
  simpa using lifetimeExitLaw_exaASemigroup_coe le_rfl hb.le hc (by linarith) hlam x

theorem lifetimeExitLaw_exaASemigroup_a_eq_zero_at_zero {b c lam : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hlam : 0 < lam) :
    lifetimeExitLaw (exaASemigroup 0 b c le_rfl hb.le hc (by linarith)).resolventFun lam
        ((0 : ℝ≥0) : HalfLineComp) = c / (b * √(2 * lam) + c) := by
  simp [lifetimeExitLaw_exaASemigroup_a_eq_zero_coe hb hc hlam 0]

/-! #### 6.4 Minimal Brownian motion (`a = b = 0 ≠ c`) on `C₀ = {f | f(0) = 0}` -/

/-- Closed subspace `C₀ := {f ∈ C(HalfLineComp, ℝ) | f(0) = 0}` where minimal BM lives. -/
def halfLineC0Submodule : Submodule ℝ C(HalfLineComp, ℝ) where
  carrier := { f : C(HalfLineComp, ℝ) | f (0 : ℝ≥0) = 0 }
  add_mem' {f g} hf hg := by change f (0 : ℝ≥0) + g (0 : ℝ≥0) = 0; rw [hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' r {f} hf := by change r * f (0 : ℝ≥0) = 0; rw [hf, mul_zero]

@[simp, grind =] theorem mem_halfLineC0Submodule_iff {f : C(HalfLineComp, ℝ)} :
    f ∈ halfLineC0Submodule ↔ f (0 : ℝ≥0) = 0 := Iff.rfl

theorem isClosed_halfLineC0Submodule :
    IsClosed (halfLineC0Submodule : Set C(HalfLineComp, ℝ)) :=
  isClosed_singleton.preimage (continuous_eval_const ((0 : ℝ≥0) : HalfLineComp))

instance : CompleteSpace halfLineC0Submodule :=
  isClosed_halfLineC0Submodule.completeSpace_coe

theorem exaADomain_zero_zero_eq {c : ℝ} (hc : c ≠ 0) (f : C(HalfLineComp, ℝ)) :
    f ∈ exaADomain 0 0 c ↔
      (∃ (f' : ℝ → ℝ) (f'' : C(HalfLineComp, ℝ)), ContinuousOn f' (Set.Ici 0) ∧
        (∀ x : ℝ, 0 ≤ x → HasDerivWithinAt (halfLineExtend f) (f' x) (Set.Ici 0) x ∧
          HasDerivWithinAt f' (f'' (x.toNNReal : HalfLineComp)) (Set.Ici 0) x)) ∧
        f (0 : ℝ≥0) = 0 := by
  simp only [mem_exaADomain_iff, zero_mul, sub_zero, zero_add]
  constructor
  · rintro ⟨f', f'', hc', hd, hbc⟩; exact ⟨⟨f', f'', hc', hd⟩, (mul_eq_zero.mp hbc).resolve_left hc⟩
  · rintro ⟨⟨f', f'', hc', hd⟩, hf0⟩; exact ⟨f', f'', hc', hd, by simp [hf0]⟩

/-- Domain of the minimal Brownian motion generator on `halfLineC0Submodule`. -/
@[expose] def minimalBMDomain : Submodule ℝ halfLineC0Submodule where
  carrier := { f : halfLineC0Submodule | ∃ (f' : ℝ → ℝ) (f'' : halfLineC0Submodule),
    ContinuousOn f' (Set.Ici 0) ∧ ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend f.1) (f' x) (Set.Ici 0) x ∧
        HasDerivWithinAt f' (f''.1 (x.toNNReal : HalfLineComp)) (Set.Ici 0) x }
  add_mem' := by
    rintro f₁ f₂ ⟨f'₁, f''₁, hc₁, hd₁⟩ ⟨f'₂, f''₂, hc₂, hd₂⟩
    exact ⟨f'₁ + f'₂, f''₁ + f''₂, hc₁.add hc₂,
      fun x hx ↦ ⟨(hd₁ x hx).1.add (hd₂ x hx).1, (hd₁ x hx).2.add (hd₂ x hx).2⟩⟩
  zero_mem' := ⟨0, 0, continuousOn_const, fun x _ ↦
    ⟨hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ),
      hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)⟩⟩
  smul_mem' := by
    rintro r f ⟨f', f'', hc, hd⟩
    exact ⟨r • f', r • f'', hc.const_smul r,
      fun x hx ↦ ⟨(hd x hx).1.const_smul r, (hd x hx).2.const_smul r⟩⟩

/-- Minimal Brownian motion generator `f ↦ (1 / 2) • f''` on `halfLineC0Submodule`. -/
@[expose] def minimalBMGenerator : halfLineC0Submodule →ₗ.[ℝ] halfLineC0Submodule where
  domain := minimalBMDomain
  toFun :=
    { toFun := fun f ↦ ⟨(1 / 2 : ℝ) • ⟨halfLineDeriv2 f.1.1, by
        obtain ⟨_, f'', _, hd⟩ := f.2
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt hd]; exact f''.1.continuous⟩, by
        obtain ⟨_, f'', _, hd⟩ := f.2
        change ((1 / 2 : ℝ) * halfLineDeriv2 f.1.1 (0 : ℝ≥0)) = 0
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt hd, f''.2, mul_zero]⟩
      map_add' := fun f₁ f₂ ↦ by
        have hd₁ := f₁.2.choose_spec.choose_spec.2
        have hd₂ := f₂.2.choose_spec.choose_spec.2
        refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
        change (1 / 2 : ℝ) * halfLineDeriv2 (f₁.1.1 + f₂.1.1) z =
          (1 / 2 : ℝ) * halfLineDeriv2 f₁.1.1 z + (1 / 2 : ℝ) * halfLineDeriv2 f₂.1.1 z
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt (f := f₁.1.1 + f₂.1.1)
            (f' := f₁.2.choose + f₂.2.choose)
            (f'' := f₁.2.choose_spec.choose.1 + f₂.2.choose_spec.choose.1)
            fun x hx ↦ ⟨(hd₁ x hx).1.add (hd₂ x hx).1, (hd₁ x hx).2.add (hd₂ x hx).2⟩,
          halfLineDeriv2_eq_of_hasDerivWithinAt hd₁, halfLineDeriv2_eq_of_hasDerivWithinAt hd₂]
        simp only [ContinuousMap.add_apply]; ring
      map_smul' := fun r f ↦ by
        have hd := f.2.choose_spec.choose_spec.2
        refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
        change (1 / 2 : ℝ) * halfLineDeriv2 (r • f.1.1) z =
          r * ((1 / 2 : ℝ) * halfLineDeriv2 f.1.1 z)
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt (f := r • f.1.1)
            (f' := r • f.2.choose) (f'' := r • f.2.choose_spec.choose.1)
            fun x hx ↦ ⟨(hd x hx).1.const_smul r, (hd x hx).2.const_smul r⟩,
          halfLineDeriv2_eq_of_hasDerivWithinAt hd]
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring }

private def xCollarFun (δ y : ℝ) : ℝ := y * collarFun δ y
private def xCollarDerivFun (δ y : ℝ) : ℝ := collarFun δ y + y * collarDerivFun δ y
private def xCollarDeriv2Fun (δ y : ℝ) : ℝ := 2 * collarDerivFun δ y + y * collarDeriv2Fun δ y

private def xCollarBump (δ : ℝ) (hδ : 0 < δ) : C(HalfLineComp, ℝ) :=
  halfLineCMapMk (xCollarFun δ) 0 (by unfold xCollarFun; fun_prop)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨δ, fun y hy ↦ by
      simp [xCollarFun, max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hy))]⟩))

private def xCollarBumpDeriv2 (δ : ℝ) (hδ : 0 < δ) : C(HalfLineComp, ℝ) :=
  halfLineCMapMk (xCollarDeriv2Fun δ) 0 (by unfold xCollarDeriv2Fun; fun_prop)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨δ, fun y hy ↦ by
      simp [xCollarDeriv2Fun, max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hy))]⟩))

private lemma norm_xCollarBump_le (δ : ℝ) (hδ : 0 < δ) : ‖xCollarBump δ hδ‖ ≤ δ := by
  rw [ContinuousMap.norm_le _ hδ.le]; intro z; induction z using OnePoint.rec with
  | infty => rw [xCollarBump, halfLineCMapMk_infty, norm_zero]; exact hδ.le
  | coe x =>
    rw [xCollarBump, halfLineCMapMk_coe, Real.norm_eq_abs, xCollarFun, collarFun_apply]
    by_cases hx : (x : ℝ) ≤ δ
    · have h0 : 0 ≤ max (0 : ℝ) (1 - (x : ℝ) / δ) := le_max_left 0 _
      have hle1 : max (0 : ℝ) (1 - (x : ℝ) / δ) ^ 3 ≤ 1 :=
        pow_le_one₀ h0 (max_le zero_le_one (sub_le_self 1 (div_nonneg x.coe_nonneg hδ.le)))
      rw [abs_of_nonneg (mul_nonneg x.coe_nonneg (pow_nonneg h0 3))]
      calc (x : ℝ) * max 0 (1 - (x : ℝ) / δ) ^ 3 ≤ δ * 1 :=
            mul_le_mul hx hle1 (pow_nonneg h0 3) hδ.le
        _ = δ := mul_one δ
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr (not_le.mp hx).le)),
        zero_pow (by norm_num), mul_zero, abs_zero]; exact hδ.le

private lemma xCollarBump_hasDerivWithinAt (δ : ℝ) (hδ : 0 < δ) :
    ∀ x : ℝ, 0 ≤ x →
      HasDerivWithinAt (halfLineExtend (xCollarBump δ hδ)) (xCollarDerivFun δ x) (Set.Ici 0) x ∧
        HasDerivWithinAt (xCollarDerivFun δ)
          ((xCollarBumpDeriv2 δ hδ) (x.toNNReal : HalfLineComp)) (Set.Ici 0) x := by
  intro x hx
  have heqOn : Set.EqOn (xCollarFun δ) (halfLineExtend (xCollarBump δ hδ)) (Set.Ici 0) :=
    fun y hy ↦ by rw [halfLineExtend_of_nonneg _ hy, xCollarBump, halfLineCMapMk_coe]; rfl
  have hd1 : HasDerivAt (xCollarFun δ) (xCollarDerivFun δ x) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_collarFun δ x)).congr_deriv
      (by dsimp only [xCollarDerivFun]; ring)
  have hd2 : HasDerivAt (xCollarDerivFun δ) (xCollarDeriv2Fun δ x) x := by
    refine ((hasDerivAt_collarFun δ x).add
      ((hasDerivAt_id' x).mul (hasDerivAt_collarDerivFun δ x))).congr_deriv ?_
    dsimp only [xCollarDeriv2Fun]; ring
  rw [xCollarBumpDeriv2, halfLineCMapMk_coe, Real.coe_toNNReal x hx]
  exact ⟨hd1.hasDerivWithinAt.congr heqOn.symm (heqOn hx).symm, hd2.hasDerivWithinAt⟩

/-- `minimalBMDomain` is dense in `halfLineC0Submodule`. -/
theorem dense_minimalBMDomain : Dense (minimalBMDomain : Set halfLineC0Submodule) := by
  rw [Metric.dense_iff]; intro f ε hε
  let f₀ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    f.1.comp ⟨halfLineEquivUnitI.symm, halfLineEquivUnitI.symm.continuous⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f₀ (ε / 4) (by positivity)
  let q₀ : C(HalfLineComp, ℝ) := polyLift p - (p.eval 1) • 1
  have hqpf : ‖polyLift p - f.1‖ < ε / 4 := by
    have hnorm : ‖polyLift p - f.1‖ ≤ ‖p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - f₀‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro z
      have hval : (polyLift p - f.1) z = (p.toContinuousMapOn (Set.Icc (0 : ℝ) 1) - f₀)
          (halfLineEquivUnitI z) := by simp [f₀]
      rw [hval]; exact ContinuousMap.norm_coe_le_norm _ _
    exact hnorm.trans_lt hp
  have hp1_lt : |p.eval 1| < ε / 4 := by
    have hev : |p.eval 1| = |(polyLift p - f.1) (0 : ℝ≥0)| := by
      rw [ContinuousMap.sub_apply, polyLift_coe, NNReal.coe_zero, add_zero, inv_one, f.2, sub_zero]
    rw [hev]; exact (ContinuousMap.norm_coe_le_norm (polyLift p - f.1) (0 : ℝ≥0)).trans_lt hqpf
  have hq0f : ‖q₀ - f.1‖ < ε / 2 := by
    calc ‖q₀ - f.1‖ = ‖(polyLift p - f.1) - (p.eval 1) • (1 : C(HalfLineComp, ℝ))‖ := by
          congr 1; ext z; simp [q₀]; ring
      _ ≤ ‖polyLift p - f.1‖ + ‖(p.eval 1) • (1 : C(HalfLineComp, ℝ))‖ := norm_sub_le _ _
      _ ≤ ‖polyLift p - f.1‖ + |p.eval 1| := by
          rw [norm_smul, Real.norm_eq_abs]
          linarith [mul_le_of_le_one_right (abs_nonneg (p.eval 1))
            (ContinuousMap.norm_one_le (S := HalfLineComp))]
      _ < ε / 4 + ε / 4 := add_lt_add hqpf hp1_lt
      _ = ε / 2 := by ring
  let R₀ : ℝ := polyLiftDeriv2 p (0 : ℝ≥0)
  let δ : ℝ := min 1 (ε * 2 / (|R₀| + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hε zero_lt_two) (by positivity))
  let s : ℝ := R₀ * δ / 6
  let χ := xCollarBump δ hδ_pos; let χ'' := xCollarBumpDeriv2 δ hδ_pos
  have hg0 : (q₀ + s • χ) (0 : ℝ≥0) = 0 := by
    simp [q₀, χ, xCollarBump, xCollarFun]
  have hg''0 : (polyLiftDeriv2 p + s • χ'') (0 : ℝ≥0) = 0 := by
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, χ'',
      xCollarBumpDeriv2, halfLineCMapMk_coe, xCollarDeriv2Fun, collarDerivFun_apply,
      collarDeriv2Fun_apply, NNReal.coe_zero, zero_div, sub_zero, max_eq_right zero_le_one,
      one_pow, mul_one, zero_mul, add_zero]
    dsimp only [R₀, s]; field_simp [hδ_pos.ne']; ring
  let g : halfLineC0Submodule := ⟨q₀ + s • χ, hg0⟩
  have hg_mem : g ∈ minimalBMDomain := by
    refine ⟨polyLiftDeriv p + s • xCollarDerivFun δ, ⟨polyLiftDeriv2 p + s • χ'', hg''0⟩,
      (continuousOn_polyLiftDeriv p).add
        (show Continuous fun y : ℝ ↦ s * xCollarDerivFun δ y by
          unfold xCollarDerivFun; fun_prop).continuousOn,
      fun x hx ↦ ?_⟩
    have hd_q₀ : HasDerivWithinAt (halfLineExtend q₀) (polyLiftDeriv p x) (Set.Ici 0) x := by
      have heq : Set.EqOn (fun y ↦ halfLineExtend (polyLift p) y - p.eval 1) (halfLineExtend q₀)
          (Set.Ici 0) := fun y _ ↦ by simp [q₀, halfLineExtend_def]
      exact (((polyLift_hasDerivWithinAt p x hx).1.sub
        (hasDerivWithinAt_const x (Set.Ici 0) (p.eval 1))).congr_deriv
        (sub_zero _)).congr heq.symm (heq hx).symm
    exact ⟨hd_q₀.add ((xCollarBump_hasDerivWithinAt δ hδ_pos x hx).1.const_smul s),
      (polyLift_hasDerivWithinAt p x hx).2.add
        ((xCollarBump_hasDerivWithinAt δ hδ_pos x hx).2.const_smul s)⟩
  have hsχ_lt : ‖s • χ‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε * 2 / (|R₀| + 1) := min_le_right _ _
    have hs_le : |s| * δ ≤ (|R₀| / (|R₀| + 1)) * (ε / 3) := by
      rw [show s = R₀ * δ / 6 from rfl, abs_div, abs_mul, abs_of_pos hδ_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc |R₀| * δ / 6 * δ ≤ |R₀| * 1 / 6 * (ε * 2 / (|R₀| + 1)) := by gcongr
        _ = (|R₀| / (|R₀| + 1)) * (ε / 3) := by
            field_simp [(by positivity : |R₀| + 1 ≠ 0)]; ring
    calc |s| * ‖χ‖ ≤ |s| * δ :=
          mul_le_mul_of_nonneg_left (norm_xCollarBump_le δ hδ_pos) (abs_nonneg _)
      _ ≤ (|R₀| / (|R₀| + 1)) * (ε / 3) := hs_le
      _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith))
          (by positivity)
      _ < ε / 2 := by linarith
  refine ⟨g, ?_, hg_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖g.1 - f.1‖ < ε
  calc ‖g.1 - f.1‖ = ‖(q₀ - f.1) + s • χ‖ := by
        congr 1; ext z; simp only [g, ContinuousMap.sub_apply, ContinuousMap.add_apply]; ring
    _ ≤ ‖q₀ - f.1‖ + ‖s • χ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hq0f hsχ_lt
    _ = ε := add_halves ε

/-- `closure (exaADomain 0 0 c) = halfLineC0Submodule` for every `c ≠ 0`. -/
theorem closure_exaADomain_zero_zero {c : ℝ} (hc : c ≠ 0) :
    closure (exaADomain 0 0 c : Set C(HalfLineComp, ℝ)) = halfLineC0Submodule := by
  refine subset_antisymm ?_ fun f hf0 ↦ ?_
  · exact isClosed_halfLineC0Submodule.closure_subset_iff.mpr fun f hf ↦
      ((exaADomain_zero_zero_eq hc f).mp hf).2
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨g, hgf, hg_mem⟩ := Metric.dense_iff.mp dense_minimalBMDomain ⟨f, hf0⟩ ε hε
    obtain ⟨g', g'', hc', hd⟩ := hg_mem
    refine ⟨g.1, ((exaADomain_zero_zero_eq hc g.1).mpr ⟨⟨g', g''.1, hc', hd⟩, g.2⟩), ?_⟩
    rw [dist_comm, dist_eq_norm]
    simpa [Metric.mem_ball, dist_eq_norm, ← AddSubgroupClass.coe_norm, Submodule.coe_sub] using hgf

theorem isDissipative_minimalBMGenerator : IsDissipative minimalBMGenerator := by
  intro lam hlam f
  change lam * ‖f.1.1‖ ≤ ‖lam • f.1.1 - (minimalBMGenerator f).1‖
  by_cases hfn : ‖f.1.1‖ = 0
  · rw [hfn, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖f.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfn)
    obtain ⟨z₀, _, hz₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp f.1.1.continuous).continuousOn
    have hnorm_eq : ‖f.1.1‖ = |f.1.1 z₀| := le_antisymm
      ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun z ↦ hz₀_max (mem_univ z))
      (f.1.1.norm_coe_le_norm z₀)
    let s : ℝ := if 0 ≤ f.1.1 z₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hsu : s * f.1.1 z₀ = ‖f.1.1‖ := by
      rw [hnorm_eq]; dsimp [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]; ring
    obtain ⟨f', f'', _, hd⟩ := f.2
    have hAf_eq : (minimalBMGenerator f).1 = (1 / 2 : ℝ) • f''.1 := by
      ext z; change (1 / 2 : ℝ) * halfLineDeriv2 f.1.1 z = (1 / 2 : ℝ) * f''.1 z
      rw [halfLineDeriv2_eq_of_hasDerivWithinAt hd]
    have hsf'' : s * f''.1 z₀ ≤ 0 := by
      induction z₀ using OnePoint.rec with
      | infty => rw [exaADomain_infty_deriv2_eq_zero hd, mul_zero]
      | coe x =>
        have hx_pos : 0 < (x : ℝ) := by
          refine lt_of_le_of_ne x.coe_nonneg fun hx0 ↦ ?_
          have hx0' : x = 0 := NNReal.eq hx0.symm
          rw [hx0', f.1.2, mul_zero] at hsu; linarith
        have hloc : IsLocalMax (halfLineExtend (s • f.1.1)) (x : ℝ) :=
          Filter.Eventually.of_forall fun y ↦ by
            rw [halfLineExtend_def, halfLineExtend_coe, ContinuousMap.smul_apply,
              ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
            calc s * f.1.1 (y.toNNReal : HalfLineComp)
                ≤ |s * f.1.1 (y.toNNReal : HalfLineComp)| := le_abs_self _
              _ = |f.1.1 (y.toNNReal : HalfLineComp)| := by rw [abs_mul, hs_abs, one_mul]
              _ ≤ |f.1.1 (x : HalfLineComp)| := hz₀_max (mem_univ _)
              _ = s * f.1.1 (x : HalfLineComp) := by rw [← hnorm_eq, hsu]
        have hf'0 : f' (x : ℝ) = 0 := by
          have hdz := hloc.hasDerivAt_eq_zero
            (((hd (x : ℝ) x.coe_nonneg).1.const_smul s).hasDerivAt (Ici_mem_nhds hx_pos))
          simp only [smul_eq_mul] at hdz
          refine (mul_eq_zero.mp hdz).resolve_left ?_
          intro hs0; rw [hs0, abs_zero] at hs_abs; norm_num at hs_abs
        have hmax_s : ∀ z : HalfLineComp,
            (s • f.1.1) z ≤ (s • f.1.1) (x : HalfLineComp) := fun z ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          calc s * f.1.1 z ≤ |s * f.1.1 z| := le_abs_self _
            _ = |f.1.1 z| := by rw [abs_mul, hs_abs, one_mul]
            _ ≤ |f.1.1 (x : HalfLineComp)| := hz₀_max (mem_univ _)
            _ = s * f.1.1 (x : HalfLineComp) := by rw [← hnorm_eq, hsu]
        have hsec := second_deriv_nonpos_of_isMaxOn_Ici (f := s • f.1.1) (f' := s • f')
          (f'' := s • f''.1)
          (fun t ht ↦ ⟨(hd t ht).1.const_smul s, (hd t ht).2.const_smul s⟩)
          hmax_s (by simp [hf'0])
        simpa using hsec
    have hline : lam * ‖f.1.1‖ ≤ s * (lam • f.1.1 - (minimalBMGenerator f).1) z₀ := by
      rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hAf_eq,
        ContinuousMap.smul_apply, smul_eq_mul]
      nlinarith [hsu, hsf'']
    calc lam * ‖f.1.1‖ ≤ |s * (lam • f.1.1 - (minimalBMGenerator f).1) z₀| :=
          hline.trans (le_abs_self _)
      _ = |(lam • f.1.1 - (minimalBMGenerator f).1) z₀| := by rw [abs_mul, hs_abs, one_mul]
      _ ≤ ‖lam • f.1.1 - (minimalBMGenerator f).1‖ :=
          (Real.norm_eq_abs _) ▸ ContinuousMap.norm_coe_le_norm _ z₀

/-- Minimal BM ambient resolvent on `C(HalfLineComp, ℝ)` (`D = -C(λ, g)`). -/
@[expose] def minimalBMAmbientResolventFun (lam : ℝ) (hlam : 0 < lam) (g : C(HalfLineComp, ℝ)) :
    C(HalfLineComp, ℝ) :=
  halfLineResolventCore lam (-exaAResolventC lam g) hlam g

/-- Continuous linear resolvent `(λ I - minimalBMGenerator)⁻¹` on `halfLineC0Submodule`. -/
@[expose] def minimalBMResolventOp (lam : ℝ) (hlam : 0 < lam) :
    halfLineC0Submodule →L[ℝ] halfLineC0Submodule :=
  let toFun : halfLineC0Submodule → halfLineC0Submodule := fun g ↦
    ⟨minimalBMAmbientResolventFun lam hlam g.1, by
      have hd := halfLineResolventCore_hasDerivWithinAt lam (-exaAResolventC lam g.1) hlam g.1
      change halfLineResolventCore lam (-exaAResolventC lam g.1) hlam g.1 (0 : ℝ≥0) = 0
      rw [hd.2.2.1]; ring⟩
  let lin : halfLineC0Submodule →ₗ[ℝ] halfLineC0Submodule :=
    { toFun := toFun
      map_add' := fun g₁ g₂ ↦ by
        ext z; induction z using OnePoint.rec with
        | infty => simp [toFun, minimalBMAmbientResolventFun]; ring
        | coe x =>
          have hμ : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by linarith)
          simp only [toFun, minimalBMAmbientResolventFun, Submodule.coe_add,
            ContinuousMap.add_apply, halfLineResolventCore_coe, halfLineExtend_add,
            exaAResolventC_add lam g₁.1 g₂.1 hlam]
          rw [halfLineResolventCore_add_integral (√(2 * lam)) (x : ℝ) hμ g₁.1 g₂.1]; ring
      map_smul' := fun r g ↦ by
        ext z; induction z using OnePoint.rec with
        | infty => simp [toFun, minimalBMAmbientResolventFun]; ring
        | coe x =>
          simp only [toFun, minimalBMAmbientResolventFun, Submodule.coe_smul,
            ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, halfLineResolventCore_coe,
            halfLineExtend_smul, exaAResolventC_smul]
          rw [halfLineResolventCore_smul_integral (√(2 * lam)) (x : ℝ) r g.1]; ring }
  lin.mkContinuous lam⁻¹ fun g ↦ by
    have hd := halfLineResolventCore_hasDerivWithinAt lam (-exaAResolventC lam g.1) hlam g.1
    have hmem : lin g ∈ minimalBMDomain := by
      refine ⟨halfLineResolventDeriv lam (-exaAResolventC lam g.1) g.1,
        ⟨(2 : ℝ) • (lam • (lin g).1 - g.1), by
          change ((2 : ℝ) • (lam • halfLineResolventCore lam (-exaAResolventC lam g.1) hlam g.1 -
            g.1)) (0 : ℝ≥0) = 0
          rw [hd.2.2.2.2, g.2]; ring⟩,
        hd.1, hd.2.1⟩
    have hdis := isDissipative_minimalBMGenerator lam hlam ⟨lin g, hmem⟩
    have hsub : lam • lin g - minimalBMGenerator ⟨lin g, hmem⟩ = g := by
      ext z
      have heq : (minimalBMGenerator ⟨lin g, hmem⟩).1 =
          (1 / 2 : ℝ) • ((2 : ℝ) • (lam • (lin g).1 - g.1)) := by
        ext w
        change (1 / 2 : ℝ) *
            halfLineDeriv2 (halfLineResolventCore lam (-exaAResolventC lam g.1) hlam g.1) w = _
        rw [halfLineDeriv2_eq_of_hasDerivWithinAt hd.2.1]; rfl
      simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, smul_eq_mul, heq]; ring
    rw [hsub] at hdis
    change ‖lin g‖ ≤ lam⁻¹ * ‖g‖; rwa [inv_mul_eq_div, le_div_iff₀' hlam]

private lemma minimalBMResolventOp_coe (lam : ℝ) (hlam : 0 < lam) (g : halfLineC0Submodule) :
    (minimalBMResolventOp lam hlam g : C(HalfLineComp, ℝ)) =
      minimalBMAmbientResolventFun lam hlam g.1 := rfl

private lemma minimalBMResolventOp_mem_domain {lam : ℝ} (hlam : 0 < lam)
    (g : halfLineC0Submodule) : minimalBMResolventOp lam hlam g ∈ minimalBMDomain := by
  have hd := halfLineResolventCore_hasDerivWithinAt lam (-exaAResolventC lam g.1) hlam g.1
  refine ⟨halfLineResolventDeriv lam (-exaAResolventC lam g.1) g.1,
    ⟨(2 : ℝ) • (lam • (minimalBMResolventOp lam hlam g).1 - g.1), by
      change ((2 : ℝ) • (lam • halfLineResolventCore lam (-exaAResolventC lam g.1) hlam g.1 -
        g.1)) (0 : ℝ≥0) = 0
      rw [hd.2.2.2.2, g.2]; ring⟩,
    hd.1, hd.2.1⟩

private lemma smul_sub_minimalBMGenerator_resolventOp {lam : ℝ} (hlam : 0 < lam)
    (g : halfLineC0Submodule) :
    lam • minimalBMResolventOp lam hlam g -
        minimalBMGenerator ⟨minimalBMResolventOp lam hlam g,
          minimalBMResolventOp_mem_domain hlam g⟩ = g := by
  have hd := halfLineResolventCore_hasDerivWithinAt lam (-exaAResolventC lam g.1) hlam g.1
  ext z
  have heq : (minimalBMGenerator ⟨minimalBMResolventOp lam hlam g,
        minimalBMResolventOp_mem_domain hlam g⟩).1 =
      (1 / 2 : ℝ) • ((2 : ℝ) • (lam • (minimalBMResolventOp lam hlam g).1 - g.1)) := by
    ext w
    change (1 / 2 : ℝ) *
        halfLineDeriv2 (halfLineResolventCore lam (-exaAResolventC lam g.1) hlam g.1) w = _
    rw [halfLineDeriv2_eq_of_hasDerivWithinAt hd.2.1]; rfl
  simp only [Submodule.coe_sub, Submodule.coe_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, heq]; ring

theorem isResolventAt_minimalBMGenerator {lam : ℝ} (hlam : 0 < lam) :
    LinearPMap.IsResolventAt minimalBMGenerator lam (minimalBMResolventOp lam hlam) where
  mem_domain g := minimalBMResolventOp_mem_domain hlam g
  smul_sub_apply g := smul_sub_minimalBMGenerator_resolventOp hlam g
  apply_smul_sub f := by
    let g := lam • (f : halfLineC0Submodule) - minimalBMGenerator f
    let h : minimalBMGenerator.domain :=
      ⟨minimalBMResolventOp lam hlam g, minimalBMResolventOp_mem_domain hlam g⟩
    have h1 : lam • (h : halfLineC0Submodule) - minimalBMGenerator h = g :=
      smul_sub_minimalBMGenerator_resolventOp hlam g
    have hdiff : lam • ((h - f : minimalBMGenerator.domain) : halfLineC0Submodule) -
        minimalBMGenerator (h - f) = 0 := by
      calc lam • ((h - f : minimalBMGenerator.domain) : halfLineC0Submodule) -
            minimalBMGenerator (h - f)
          = (lam • (h : halfLineC0Submodule) - minimalBMGenerator h) -
              (lam • (f : halfLineC0Submodule) - minimalBMGenerator f) := by
            rw [Submodule.coe_sub, LinearPMap.map_sub, smul_sub]; abel
        _ = g - g := by rw [h1]
        _ = 0 := sub_self g
    have hdis := isDissipative_minimalBMGenerator lam hlam (h - f)
    rw [hdiff, norm_zero] at hdis
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hdis hlam))

theorem isMDissipative_minimalBMGenerator : IsMDissipative minimalBMGenerator :=
  isDissipative_minimalBMGenerator.isMDissipative one_pos
    (isResolventAt_minimalBMGenerator one_pos).smul_sub_surjective

/-- The minimal Brownian motion contraction semigroup on `halfLineC0Submodule`. -/
def minimalBMSemigroup : ContractionSemigroup halfLineC0Submodule :=
  isMDissipative_minimalBMGenerator.yosidaLimitSemigroup dense_minimalBMDomain

theorem generator_minimalBMSemigroup :
    minimalBMSemigroup.toStronglyContinuousSemigroup.generator = minimalBMGenerator :=
  isMDissipative_minimalBMGenerator.yosidaLimitSemigroup_generator dense_minimalBMDomain

theorem resolventFun_minimalBMSemigroup {lam : ℝ} (hlam : 0 < lam) :
    minimalBMSemigroup.resolventFun lam = minimalBMResolventOp lam hlam := by
  rw [minimalBMSemigroup.resolventFun_of_pos hlam, ← minimalBMSemigroup.generator_resolvent_eq hlam,
    generator_minimalBMSemigroup]
  exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_minimalBMGenerator hlam)

/-- Closed convex cone of nonnegative functions in `halfLineC0Submodule`. -/
def halfLineC0NonnegCone : ConvexCone ℝ halfLineC0Submodule where
  carrier := { f : halfLineC0Submodule | ∀ z : HalfLineComp, 0 ≤ f.1 z }
  smul_mem' _ hc _ hf z := mul_nonneg hc.le (hf z)
  add_mem' _ hf _ hg z := add_nonneg (hf z) (hg z)

theorem nonneg_minimalBMSemigroup (t : ℝ≥0) (f : halfLineC0Submodule)
    (hf : ∀ z : HalfLineComp, 0 ≤ f.1 z) (z : HalfLineComp) :
    0 ≤ (minimalBMSemigroup t f).1 z := by
  have hclosed : IsClosed (halfLineC0NonnegCone : Set halfLineC0Submodule) := by
    rw [show (halfLineC0NonnegCone : Set halfLineC0Submodule) =
        ⋂ z : HalfLineComp, { f : halfLineC0Submodule | 0 ≤ f.1 z } by
      ext h; simp [halfLineC0NonnegCone]]
    exact isClosed_iInter fun z ↦ (isClosed_Ici (a := (0 : ℝ))).preimage
      ((continuous_eval_const z).comp continuous_subtype_val)
  have hmaps : ∀ lam : ℝ, 0 < lam →
      MapsTo (LinearPMap.resolvent minimalBMSemigroup.toStronglyContinuousSemigroup.generator lam)
        halfLineC0NonnegCone halfLineC0NonnegCone := by
    intro lam hlam g hg w
    have heq :
        LinearPMap.resolvent minimalBMSemigroup.toStronglyContinuousSemigroup.generator lam g =
          minimalBMResolventOp lam hlam g := by
      rw [minimalBMSemigroup.generator_resolvent_eq hlam,
        ← minimalBMSemigroup.resolventFun_of_pos hlam, resolventFun_minimalBMSemigroup hlam]
    rw [heq]; induction w using OnePoint.rec with
    | infty =>
      rw [minimalBMResolventOp_coe, minimalBMAmbientResolventFun, halfLineResolventCore_infty]
      exact div_nonneg (hg ∞) hlam.le
    | coe x =>
      set μ := √(2 * lam); have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
      have hint1 := integrableOn_exp_neg_mul_abs_halfLineExtend hμ (x : ℝ) g.1
      have hint2 : IntegrableOn (fun y : ℝ ↦
          Real.exp (-μ * ((x : ℝ) + y)) * halfLineExtend g.1 y) (Set.Ioi 0) :=
        IntegrableOn.congr_fun
          ((integrableOn_exp_neg_mul_halfLineExtend hμ g.1).const_mul (Real.exp (-μ * (x : ℝ))))
          (fun y _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
      have hval : (minimalBMResolventOp lam hlam g).1 (x : HalfLineComp) = (1 / μ) *
          ∫ y in Set.Ioi (0 : ℝ),
            (Real.exp (-μ * |(x : ℝ) - y|) - Real.exp (-μ * ((x : ℝ) + y))) *
              halfLineExtend g.1 y := by
        have h2_eq : ∫ y in Set.Ioi (0 : ℝ),
            Real.exp (-μ * ((x : ℝ) + y)) * halfLineExtend g.1 y =
            Real.exp (-μ * (x : ℝ)) *
              ∫ y in Set.Ioi (0 : ℝ), Real.exp (-μ * y) * halfLineExtend g.1 y := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [minimalBMResolventOp_coe, minimalBMAmbientResolventFun, halfLineResolventCore_coe,
          exaAResolventC_def, show √(2 * lam) = μ from rfl]
        simp_rw [sub_mul]
        rw [integral_sub hint1 hint2, h2_eq]; ring
      rw [hval]
      refine mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_)
      have habs : |(x : ℝ) - y| ≤ (x : ℝ) + y :=
        abs_le.mpr ⟨by linarith [x.coe_nonneg], by linarith [x.coe_nonneg]⟩
      have hexp : 0 ≤ Real.exp (-μ * |(x : ℝ) - y|) - Real.exp (-μ * ((x : ℝ) + y)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      exact mul_nonneg hexp (hg (y.toNNReal : HalfLineComp))
  exact (minimalBMSemigroup.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_mapsTo_resolvent
    minimalBMSemigroup.hasGrowthBound hclosed).mpr (fun lam hlam ↦ hmaps lam (by simpa using hlam))
    t hf z

theorem minimalBMAmbientResolventFun_one_coe {lam : ℝ} (hlam : 0 < lam) (x : ℝ≥0) :
    minimalBMAmbientResolventFun lam hlam 1 (x : HalfLineComp) =
      lam⁻¹ * (1 - Real.exp (-√(2 * lam) * (x : ℝ))) := by
  set μ := √(2 * lam); have hμ : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  have hsq : μ ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  rw [minimalBMAmbientResolventFun, halfLineResolventCore_coe]
  simp only [halfLineExtend_one, mul_one]
  rw [integral_Ioi_exp_neg_mul_abs_one hμ x.coe_nonneg, exaAResolventC_one hlam]
  rw [show (1 / μ) * (μ⁻¹ * (2 - Real.exp (-μ * (x : ℝ)))) =
      (2 * lam)⁻¹ * (2 - Real.exp (-μ * (x : ℝ))) by rw [← hsq]; field_simp [hμ.ne']]
  ring

theorem minimalBM_exitLaplaceTransform_one {lam : ℝ} (hlam : 0 < lam) (x : ℝ≥0) :
    1 - lam * minimalBMAmbientResolventFun lam hlam 1 (x : HalfLineComp) =
      Real.exp (-√(2 * lam) * (x : ℝ)) := by
  rw [minimalBMAmbientResolventFun_one_coe hlam x]; field_simp [hlam.ne']; ring

end SpecialCases

end Papers.arxiv_2204_09354
end
