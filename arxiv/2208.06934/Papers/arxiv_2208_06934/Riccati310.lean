module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.ODEComparison

/-!
# Section 3 Riccati Comparison, Global Existence, and Blow-Up (Lemma 3.7)

This module formalizes the Riccati differential inequality comparison, global existence/uniqueness
for `c ≤ 1 / 6.1`, and sharp finite-time blow-up above `2 / (6.1 + √(6.1^2 - 1.6^2))`
from Lemma 3.7 of *Families of Homomorphic Mappings in the Polydisk* (Martin Chuaqui and
Rodrigo Hernández, `arXiv:2208.06934`), proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.IsRiccati310SolOn`: predicate for solutions of the Riccati ODE (3.10)
  `h'(x) = 1.6 c / (1 - x^2) * h(x) + 4.5 c / (1 - x^2)^2 + h(x)^2`.
* `Papers.arxiv_2208_06934.riccati310_comparison_integral`,
  `Papers.arxiv_2208_06934.riccati310_comparison_hasDerivWithinAt`: integral and
  differentiable comparison principles on `[0, T]` (`0 ≤ T < 1`).
* `Papers.arxiv_2208_06934.riccati310_existsUnique_and_bound`: global existence, uniqueness, and
  upper barrier bound `0 ≤ h(x) ≤ x / (1 - x^2)` on `[0, 1)` for `0 ≤ c ≤ 1 / 6.1`.
* `Papers.arxiv_2208_06934.riccatiCriticalC`,
  `Papers.arxiv_2208_06934.riccati310_not_exists_of_gt`: sharp nonexistence/blow-up on
  `[0, 1)` for `c > 2 / (6.1 + √(6.1^2 - 1.6^2))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06934

open Filter MeasureTheory Metric Set
open scoped NNReal Topology intervalIntegral

/-- Predicate asserting that `h : ℝ → ℝ` solves the Riccati ODE (3.10)
`h' x = 1.6 * c / (1 - x^2) * h x + 4.5 * c / (1 - x^2)^2 + (h x)^2` on `S ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
def IsRiccati310SolOn (c : ℝ) (h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivWithinAt h
    (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + (h x) ^ 2) S x

/-- Explicit unfolding of `IsRiccati310SolOn`. -/
theorem isRiccati310SolOn_def (c : ℝ) (h : ℝ → ℝ) (S : Set ℝ) :
    IsRiccati310SolOn c h S ↔
      ∀ x ∈ S, HasDerivWithinAt h
        (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + (h x) ^ 2) S x := Iff.rfl

/-- Characterization of `IsRiccati310SolOn`. -/
@[grind =]
theorem isRiccati310SolOn_iff {c : ℝ} {h : ℝ → ℝ} {S : Set ℝ} :
    IsRiccati310SolOn c h S ↔
      ∀ x ∈ S, HasDerivWithinAt h
        (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + (h x) ^ 2) S x := Iff.rfl

/-- Monotonicity of `IsRiccati310SolOn` under subsets. -/
theorem IsRiccati310SolOn.mono {c : ℝ} {h : ℝ → ℝ} {S T : Set ℝ}
    (hh : IsRiccati310SolOn c h T) (hST : S ⊆ T) : IsRiccati310SolOn c h S :=
  fun x hx ↦ (hh x (hST hx)).mono hST

/-- **Riccati differential inequality comparison on `[0, T]`** (underlying Lemma 3.7):
if `h` and `y` are continuous on `[0, T]` (`0 ≤ T < 1`) with `h 0 ≤ y 0`,
`h` satisfies the integral subsolution inequality and `y` satisfies the integral supersolution
inequality, then `h t ≤ y t` for all `t ∈ [0, T]`. -/
theorem riccati310_comparison_integral {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    {h y : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hinit : h 0 ≤ y 0)
    (hh_sub : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      h t₂ - h t₁ ≤
        ∫ x in t₁..t₂, (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + (h x) ^ 2))
    (hy_sup : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      ∫ x in t₁..t₂, (1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + (y x) ^ 2) ≤
        y t₂ - y t₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    h t ≤ y t := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT0
  obtain ⟨xh, _, hxh⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩
    (continuous_abs.comp_continuousOn hh_cont)
  obtain ⟨xy, _, hxy⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩
    (continuous_abs.comp_continuousOn hy_cont)
  have h1T : 0 < 1 - T ^ 2 := by nlinarith
  set M₀ : ℝ := |1.6 * c| / (1 - T ^ 2) + |h xh| + |y xy| + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hA_bound : ∀ x ∈ Icc 0 T, |1.6 * c / (1 - x ^ 2) + y x + h x| ≤ M₀ - 1 := by
    intro x hx
    have h1x : 1 - T ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1x_pos : 0 < 1 - x ^ 2 := lt_of_lt_of_le h1T h1x
    have hterm1 : |1.6 * c / (1 - x ^ 2)| ≤ |1.6 * c| / (1 - T ^ 2) := by
      rw [abs_div, abs_of_pos h1x_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) h1T h1x
    have hterm2 : |y x| ≤ |y xy| := hxy hx
    have hterm3 : |h x| ≤ |h xh| := hxh hx
    calc |1.6 * c / (1 - x ^ 2) + y x + h x|
        ≤ |1.6 * c / (1 - x ^ 2) + y x| + |h x| := abs_add_le _ _
      _ ≤ |1.6 * c / (1 - x ^ 2)| + |y x| + |h x| := by
          linarith [abs_add_le (1.6 * c / (1 - x ^ 2)) (y x)]
      _ ≤ |1.6 * c| / (1 - T ^ 2) + |y xy| + |h xh| := by linarith
      _ = M₀ - 1 := by dsimp only [M₀]; ring
  set η' : ℝ := η / Real.exp (2 * M₀ * T)
  have hη'_pos : 0 < η' := div_pos hη (Real.exp_pos _)
  let z : ℝ → ℝ := fun x ↦ Real.exp (2 * M₀ * x)
  let w : ℝ → ℝ := fun x ↦ y x + η' * z x - h x
  have hz_cont : Continuous z := by fun_prop
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (hy_cont.add (continuousOn_const.mul hz_cont.continuousOn)).sub hh_cont
  have hz0 : z 0 = 1 := by simp [z]
  have hw0 : η' ≤ w 0 := by dsimp [w]; rw [hz0]; linarith
  by_contra! hlt
  have hη'_z_le : η' * z t ≤ η := by
    have h1 : 2 * M₀ * t ≤ 2 * M₀ * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h2 : z t ≤ Real.exp (2 * M₀ * T) := Real.exp_le_exp.mpr h1
    dsimp only [η']
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left h2 hη.le
  have hwt : w t < 0 := by dsimp [w]; linarith
  let S : Set ℝ := Icc 0 T ∩ {x : ℝ | w x ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, ht, hwt.le⟩
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tStar := sInf S
  have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1.1⟩
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_pos : 0 < tStar := by
    rcases lt_or_eq_of_le htStar_mem.1.1 with hpos | h0
    · exact hpos
    · have : w 0 ≤ 0 := h0 ▸ htStar_mem.2
      linarith
  have hw_nn : ∀ x ∈ Icc 0 tStar, 0 ≤ w x := by
    have htStar_ge : 0 ≤ w tStar := by
      have hlt_sub : ∀ u ∈ Ico 0 tStar, 0 ≤ w u := fun u hu ↦ by
        by_contra! hu_neg
        have hu_S : u ∈ S := ⟨⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩, hu_neg.le⟩
        exact (not_le_of_gt hu.2) (csInf_le hS_bdd hu_S)
      have hsub_icc : Ico 0 tStar ⊆ Icc 0 T := fun u hu ↦ ⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩
      have hne : (𝓝[Ico 0 tStar] tStar).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico htStar_pos.ne]; exact right_mem_Icc.mpr htStar_pos.le)
      have h_cont_w : ContinuousWithinAt w (Ico 0 tStar) tStar :=
        (hw_cont tStar htStar_mem.1).mono hsub_icc
      exact ge_of_tendsto h_cont_w (eventually_nhdsWithin_of_forall hlt_sub)
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · exact htStar_ge
    · by_contra! hx_neg
      have hx_S : x ∈ S := ⟨⟨hx.1, hx_lt.le.trans htStar_mem.1.2⟩, hx_neg.le⟩
      exact (not_le_of_gt hx_lt) (csInf_le hS_bdd hx_S)
  have htStar_eq : w tStar = 0 := le_antisymm htStar_mem.2 (hw_nn tStar ⟨htStar_pos.le, le_rfl⟩)
  have hsub_T : Icc 0 tStar ⊆ Icc 0 T := Icc_subset_Icc_right htStar_mem.1.2
  have hw_cont_S : ContinuousOn w (Icc 0 tStar) := hw_cont.mono hsub_T
  let IR : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..τ, M₀ * w x
  have hMw_cont : ContinuousOn (fun x ↦ M₀ * w x) (Icc 0 tStar) :=
    continuousOn_const.mul hw_cont_S
  have hIR_deriv : ∀ τ ∈ Icc 0 tStar, HasDerivWithinAt IR (M₀ * w τ) (Icc 0 tStar) τ := by
    intro τ hτ
    have hint : IntervalIntegrable (fun x ↦ M₀ * w x) volume 0 τ :=
      (hMw_cont.mono (by
        rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
    have hfact : Fact (τ ∈ Icc 0 tStar) := ⟨hτ⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hMw_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hMw_cont τ hτ)
  let F : ℝ → ℝ := fun τ ↦ -w τ - IR τ
  have hF_anti : AntitoneOn F (Icc 0 tStar) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsub12 : uIcc t₁ t₂ ⊆ Icc 0 T := by
      rw [uIcc_of_le h12]
      exact Icc_subset_Icc ht₁.1 (ht₂.2.trans htStar_mem.1.2)
    have h1_sub_pos : ∀ x ∈ Icc 0 T, 0 < 1 - x ^ 2 := fun x hx ↦ by
      have : 1 - T ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    have hcont_h_rhs : ContinuousOn
        (fun x ↦ 1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + h x ^ 2)
        (Icc 0 T) := by
      refine (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
        fun x hx ↦ (h1_sub_pos x hx).ne').mul hh_cont).add
          (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add (hh_cont.pow 2)
    have hcont_y_rhs : ContinuousOn
        (fun x ↦ 1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + y x ^ 2)
        (Icc 0 T) := by
      refine (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
        fun x hx ↦ (h1_sub_pos x hx).ne').mul hy_cont).add
          (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add (hy_cont.pow 2)
    have hz_d : ∀ x : ℝ, HasDerivAt z (2 * M₀ * z x) x := fun x ↦ by
      have h1 := (Real.hasDerivAt_exp (2 * M₀ * x)).comp x ((hasDerivAt_id x).const_mul (2 * M₀))
      refine h1.congr_deriv ?_
      simp [z]
      ring
    have hz_ftc : z t₂ - z t₁ = ∫ x in t₁..t₂, 2 * M₀ * z x := by
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hz_d x)
        ((continuousOn_const.mul hz_cont.continuousOn).mono (subset_univ _)).intervalIntegrable
    have hsub12' : uIcc t₁ t₂ ⊆ Icc 0 tStar := by
      rw [uIcc_of_le h12]; exact Icc_subset_Icc ht₁.1 ht₂.2
    have hi_h : IntervalIntegrable
        (fun x ↦ 1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + h x ^ 2)
        volume t₁ t₂ := (hcont_h_rhs.mono hsub12).intervalIntegrable
    have hi_y : IntervalIntegrable
        (fun x ↦ 1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + y x ^ 2)
        volume t₁ t₂ := (hcont_y_rhs.mono hsub12).intervalIntegrable
    have hi_z : IntervalIntegrable (fun x ↦ η' * (2 * M₀ * z x)) volume t₁ t₂ :=
      ((continuousOn_const.mul (continuousOn_const.mul hz_cont.continuousOn)).mono
        hsub12).intervalIntegrable
    have hi_Mw : IntervalIntegrable (fun x ↦ M₀ * w x) volume t₁ t₂ :=
      (hMw_cont.mono hsub12').intervalIntegrable
    have hi_neg_Mw : IntervalIntegrable (fun x ↦ -M₀ * w x) volume t₁ t₂ :=
      (continuousOn_const.mul (hw_cont_S.mono hsub12')).intervalIntegrable
    have h12_IR : IR t₂ - IR t₁ = ∫ x in t₁..t₂, M₀ * w x := by
      have hi1 : IntervalIntegrable (fun x ↦ M₀ * w x) volume 0 t₁ :=
        (hMw_cont.mono (by
          rw [uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right ht₁.2)).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi_Mw]
    have hh_ineq := hh_sub ht₁.1 h12 (ht₂.2.trans htStar_mem.1.2)
    have hy_ineq := hy_sup ht₁.1 h12 (ht₂.2.trans htStar_mem.1.2)
    have hdiff_int :
        ∫ x in t₁..t₂, (-M₀ * w x) ≤
          (∫ x in t₁..t₂, (1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + y x ^ 2)) -
            (∫ x in t₁..t₂, (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + h x ^ 2)) +
            η' * (z t₂ - z t₁) := by
      rw [hz_ftc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_y hi_h,
        ← intervalIntegral.integral_add (hi_y.sub hi_h) hi_z]
      refine intervalIntegral.integral_mono_on h12 hi_neg_Mw ((hi_y.sub hi_h).add hi_z) ?_
      intro x hx
      have hx_S : x ∈ Icc 0 tStar := ⟨ht₁.1.trans hx.1, hx.2.trans ht₂.2⟩
      have hx_T : x ∈ Icc 0 T := hsub_T hx_S
      have hwx_nn : 0 ≤ w x := hw_nn x hx_S
      have hAb := abs_le.mp (hA_bound x hx_T)
      have hcoeff : -M₀ ≤ 1.6 * c / (1 - x ^ 2) + y x + h x := by linarith
      have hz_coeff : 0 ≤ 2 * M₀ - (1.6 * c / (1 - x ^ 2) + y x + h x) := by linarith
      have hid :
          (1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + y x ^ 2) -
              (1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + h x ^ 2) +
              η' * (2 * M₀ * z x) =
            (1.6 * c / (1 - x ^ 2) + y x + h x) * w x +
              η' * (2 * M₀ - (1.6 * c / (1 - x ^ 2) + y x + h x)) * z x := by
        dsimp only [w]
        ring
      rw [hid]
      have hterm1 : -M₀ * w x ≤ (1.6 * c / (1 - x ^ 2) + y x + h x) * w x :=
        mul_le_mul_of_nonneg_right hcoeff hwx_nn
      have hterm2 : 0 ≤ η' * (2 * M₀ - (1.6 * c / (1 - x ^ 2) + y x + h x)) * z x :=
        mul_nonneg (mul_nonneg hη'_pos.le hz_coeff) (Real.exp_pos _).le
      linarith
    have h_neg_int : ∫ x in t₁..t₂, (-M₀ * w x) = -(IR t₂ - IR t₁) := by
      have : (fun x ↦ -M₀ * w x) = fun x ↦ -(M₀ * w x) := by ext x; ring
      rw [this, intervalIntegral.integral_neg, h12_IR]
    dsimp only [F, w] at *
    linarith
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (M₀ * τ)
  let ψ' : ℝ → ℝ := fun τ ↦ M₀ * Real.exp (M₀ * τ)
  have hψ_d : ∀ τ : ℝ, HasDerivAt ψ (ψ' τ) τ := fun τ ↦ by
    have h1 := (Real.hasDerivAt_exp (M₀ * τ)).comp τ ((hasDerivAt_id τ).const_mul M₀)
    refine h1.congr_deriv ?_
    simp [ψ']
    ring
  have hF_cont : ContinuousOn F (Icc 0 tStar) :=
    hw_cont_S.neg.sub fun τ hτ ↦ (hIR_deriv τ hτ).continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc 0 tStar) := fun τ _ ↦ (hψ_d τ).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Icc 0 tStar) := continuousOn_const.mul hψ_cont
  have hIBP := antitoneOn_mul_hasDerivWithinAt_le htStar_pos.le hF_cont hF_anti hψ_cont
    (fun _ _ ↦ (Real.exp_pos _).le) (fun τ _ ↦ (hψ_d τ).hasDerivWithinAt) hψ'_cont
  let G : ℝ → ℝ := fun τ ↦ ψ τ * IR τ
  let G' : ℝ → ℝ := fun τ ↦ ψ' τ * IR τ + ψ τ * (M₀ * w τ)
  have hG_deriv : ∀ τ ∈ Icc 0 tStar, HasDerivWithinAt G (G' τ) (Icc 0 tStar) τ := fun τ hτ ↦
    (hψ_d τ).hasDerivWithinAt.fun_mul (hIR_deriv τ hτ)
  have hG_cont : ContinuousOn G (Icc 0 tStar) := fun τ hτ ↦ (hG_deriv τ hτ).continuousWithinAt
  have hG'_cont : ContinuousOn G' (Icc 0 tStar) :=
    (hψ'_cont.mul fun τ hτ ↦ (hIR_deriv τ hτ).continuousWithinAt).add (hψ_cont.mul hMw_cont)
  have hG_ftc : G tStar - G 0 = ∫ τ in (0 : ℝ)..tStar, G' τ := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htStar_pos.le hG_cont
      (fun τ hτ ↦ ?_) ((hG'_cont.mono (by rw [uIcc_of_le htStar_pos.le])).intervalIntegrable)
    exact (hG_deriv τ (Ioo_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2))
  have hsum_int : (∫ τ in (0 : ℝ)..tStar, ψ' τ * F τ) + (∫ τ in (0 : ℝ)..tStar, G' τ) =
      ∫ τ in (0 : ℝ)..tStar, (ψ' τ * F τ + G' τ) := by
    have hi1 : IntervalIntegrable (fun τ ↦ ψ' τ * F τ) volume 0 tStar :=
      ((hψ'_cont.mul hF_cont).mono (by rw [uIcc_of_le htStar_pos.le])).intervalIntegrable
    have hi2 : IntervalIntegrable G' volume 0 tStar :=
      (hG'_cont.mono (by rw [uIcc_of_le htStar_pos.le])).intervalIntegrable
    exact (intervalIntegral.integral_add hi1 hi2).symm
  have hint_zero : ∫ τ in (0 : ℝ)..tStar, (ψ' τ * F τ + G' τ) = 0 := by
    have hfun : (fun τ ↦ ψ' τ * F τ + G' τ) = fun _ ↦ (0 : ℝ) := by
      ext τ
      dsimp only [F, G', ψ, ψ']
      ring
    rw [hfun, intervalIntegral.integral_zero]
  have h0_eq : ψ 0 * F 0 + G 0 = -w 0 := by simp [ψ, F, G, IR]
  have htStar_eq' : ψ tStar * F tStar + G tStar = -(ψ tStar * w tStar) := by
    dsimp only [F, G]
    ring
  have hψ0_val : ψ 0 = 1 := by simp [ψ]
  have hIBP' : ψ tStar * F tStar - ψ 0 * F 0 ≤ ∫ τ in (0 : ℝ)..tStar, ψ' τ * F τ := by
    simpa [ψ'] using hIBP
  have hwtStar_0 : ψ tStar * w tStar = 0 := by rw [htStar_eq, mul_zero]
  linarith [hIBP', hG_ftc, hsum_int, hint_zero, h0_eq, htStar_eq', hwtStar_0, hw0, hη'_pos]

/-- **Classical differentiable Riccati comparison on `[0, T]`** (`HasDerivWithinAt` form). -/
theorem riccati310_comparison_hasDerivWithinAt {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    {h y h' y' : ℝ → ℝ}
    (hdh : ∀ x ∈ Icc 0 T, HasDerivWithinAt h (h' x) (Icc 0 T) x)
    (hdy : ∀ x ∈ Icc 0 T, HasDerivWithinAt y (y' x) (Icc 0 T) x)
    (hh'_cont : ContinuousOn h' (Icc 0 T)) (hy'_cont : ContinuousOn y' (Icc 0 T))
    (hinit : h 0 ≤ y 0)
    (hh_sub : ∀ x ∈ Icc 0 T,
      h' x ≤ 1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + (h x) ^ 2)
    (hy_sup : ∀ x ∈ Icc 0 T,
      1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + (y x) ^ 2 ≤ y' x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    h t ≤ y t := by
  have hh_cont : ContinuousOn h (Icc 0 T) := fun x hx ↦ (hdh x hx).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 T) := fun x hx ↦ (hdy x hx).continuousWithinAt
  have h1_sub_pos : ∀ x ∈ Icc 0 T, 0 < 1 - x ^ 2 := fun x hx ↦ by
    nlinarith [hx.1, hx.2.trans_lt hT1]
  have hcont_h_rhs : ContinuousOn
      (fun x ↦ 1.6 * c / (1 - x ^ 2) * h x + 4.5 * c / (1 - x ^ 2) ^ 2 + h x ^ 2)
      (Icc 0 T) :=
    (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun x hx ↦ (h1_sub_pos x hx).ne').mul hh_cont).add
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add (hh_cont.pow 2)
  have hcont_y_rhs : ContinuousOn
      (fun x ↦ 1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + y x ^ 2)
      (Icc 0 T) :=
    (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun x hx ↦ (h1_sub_pos x hx).ne').mul hy_cont).add
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add (hy_cont.pow 2)
  refine riccati310_comparison_integral (c := c) hT0 hT1 hh_cont hy_cont hinit ?_ ?_ ht
  · intro t₁ t₂ ht₁ h12 ht₂
    have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
    have hftc : h t₂ - h t₁ = ∫ x in t₁..t₂, h' x := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h12 (hh_cont.mono hsub)
        (fun x hx ↦ ?_) ((hh'_cont.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      exact ((hdh x (hsub (Ioo_subset_Icc_self hx))).mono hsub).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2))
    rw [hftc]
    refine intervalIntegral.integral_mono_on h12
      ((hh'_cont.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      ((hcont_h_rhs.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      fun x hx ↦ hh_sub x (hsub hx)
  · intro t₁ t₂ ht₁ h12 ht₂
    have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
    have hftc : y t₂ - y t₁ = ∫ x in t₁..t₂, y' x := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h12 (hy_cont.mono hsub)
        (fun x hx ↦ ?_) ((hy'_cont.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      exact ((hdy x (hsub (Ioo_subset_Icc_self hx))).mono hsub).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2))
    rw [hftc]
    refine intervalIntegral.integral_mono_on h12
      ((hcont_y_rhs.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      ((hy'_cont.mono (by rw [uIcc_of_le h12]; exact hsub)).intervalIntegrable)
      fun x hx ↦ hy_sup x (hsub hx)

/-- **Upper barrier `y(x) = x / (1 - x ^ 2)` for Lemma 3.7** (`c ≤ 1 / 6.1`). -/
theorem upperBarrier310_hasDerivAt_and_sup {c x : ℝ} (hc : c ≤ 1 / 6.1) (hx : x ∈ Ico (0 : ℝ) 1) :
    let y : ℝ → ℝ := fun t ↦ t / (1 - t ^ 2)
    HasDerivAt y ((1 + x ^ 2) / (1 - x ^ 2) ^ 2) x ∧
      1.6 * c / (1 - x ^ 2) * y x + 4.5 * c / (1 - x ^ 2) ^ 2 + (y x) ^ 2 ≤
        (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hd : HasDerivAt (fun t : ℝ ↦ t / (1 - t ^ 2)) ((1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).pow 2)
    refine ((hasDerivAt_id x).fun_div hden h1x.ne').congr_deriv ?_
    simp only [id_eq]
    ring
  refine ⟨hd, ?_⟩
  have h61 : 6.1 * c ≤ 1 := by linarith
  have hx1 : x ≤ 1 := hx.2.le
  have hnum_le : 1.6 * c * x + 4.5 * c + x ^ 2 ≤ 1 + x ^ 2 := by
    by_cases hc0 : 0 ≤ c
    · nlinarith [hx.1]
    · have h16 : 1.6 * c * x + 4.5 * c ≤ 0 := by nlinarith [hx.1, hx.2]
      linarith
  calc 1.6 * c / (1 - x ^ 2) * (x / (1 - x ^ 2)) + 4.5 * c / (1 - x ^ 2) ^ 2 +
        (x / (1 - x ^ 2)) ^ 2
      = (1.6 * c * x + 4.5 * c + x ^ 2) / (1 - x ^ 2) ^ 2 := by
          field_simp [h1x.ne']
    _ ≤ (1 + x ^ 2) / (1 - x ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)

/-- **A priori bound for `IsRiccati310SolOn` when `c ≤ 1 / 6.1`**. -/
theorem isRiccati310SolOn_le_upperBarrier {c T : ℝ} (hc : c ≤ 1 / 6.1) (hT0 : 0 ≤ T) (hT1 : T < 1)
    {h : ℝ → ℝ} (hh : IsRiccati310SolOn c h (Icc 0 T)) (hh0 : h 0 = 0) :
    ∀ x ∈ Icc 0 T, h x ≤ x / (1 - x ^ 2) := by
  intro x hx
  have hsub : Icc 0 T ⊆ Ico 0 1 := Icc_subset_Ico_right hT1
  have hh_cont : ContinuousOn h (Icc 0 T) := fun t ht ↦ (hh t ht).continuousWithinAt
  have h1_sub_pos : ∀ t ∈ Icc 0 T, 0 < 1 - t ^ 2 := fun t ht ↦ by
    nlinarith [ht.1, ht.2.trans_lt hT1]
  have hh'_cont : ContinuousOn
      (fun t ↦ 1.6 * c / (1 - t ^ 2) * h t + 4.5 * c / (1 - t ^ 2) ^ 2 + h t ^ 2) (Icc 0 T) :=
    (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun t ht ↦ (h1_sub_pos t ht).ne').mul hh_cont).add
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne')).add (hh_cont.pow 2)
  have hy'_cont : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2) / (1 - t ^ 2) ^ 2) (Icc 0 T) :=
    (continuousOn_const.add (continuousOn_id.pow 2)).div
      ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne'
  refine riccati310_comparison_hasDerivWithinAt hT0 hT1 hh
    (fun t ht ↦ (upperBarrier310_hasDerivAt_and_sup hc (hsub ht)).1.hasDerivWithinAt)
    hh'_cont hy'_cont (by simp [hh0]) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (upperBarrier310_hasDerivAt_and_sup hc (hsub ht)).2) hx

/-- **Uniqueness on `[0, T]` (`0 ≤ T < 1`) for `IsRiccati310SolOn`**. -/
theorem isRiccati310SolOn_eqOn {c T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) {h₁ h₂ : ℝ → ℝ}
    (h1 : IsRiccati310SolOn c h₁ (Icc 0 T)) (h2 : IsRiccati310SolOn c h₂ (Icc 0 T))
    (hinit : h₁ 0 = h₂ 0) :
    EqOn h₁ h₂ (Icc 0 T) := by
  have h1c : ContinuousOn h₁ (Icc 0 T) := fun t ht ↦ (h1 t ht).continuousWithinAt
  have h2c : ContinuousOn h₂ (Icc 0 T) := fun t ht ↦ (h2 t ht).continuousWithinAt
  have h1_sub_pos : ∀ t ∈ Icc 0 T, 0 < 1 - t ^ 2 := fun t ht ↦ by
    nlinarith [ht.1, ht.2.trans_lt hT1]
  have hr1 : ContinuousOn
      (fun t ↦ 1.6 * c / (1 - t ^ 2) * h₁ t + 4.5 * c / (1 - t ^ 2) ^ 2 + h₁ t ^ 2) (Icc 0 T) :=
    (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun t ht ↦ (h1_sub_pos t ht).ne').mul h1c).add
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne')).add (h1c.pow 2)
  have hr2 : ContinuousOn
      (fun t ↦ 1.6 * c / (1 - t ^ 2) * h₂ t + 4.5 * c / (1 - t ^ 2) ^ 2 + h₂ t ^ 2) (Icc 0 T) :=
    (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun t ht ↦ (h1_sub_pos t ht).ne').mul h2c).add
        (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne')).add (h2c.pow 2)
  intro t ht
  exact le_antisymm
    (riccati310_comparison_hasDerivWithinAt hT0 hT1 h1 h2 hr1 hr2 hinit.le
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ht)
    (riccati310_comparison_hasDerivWithinAt hT0 hT1 h2 h1 hr2 hr1 hinit.symm.le
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ht)

/-- **Global existence, uniqueness, and barrier bound for Lemma 3.7 (`0 ≤ c ≤ 1 / 6.1`)**:
there exists a unique global solution `h : ℝ → ℝ` of (3.10) on `[0, 1)` with `h 0 = 0`, and
it satisfies `0 ≤ h x ≤ x / (1 - x ^ 2)` for all `x ∈ [0, 1)`. -/
theorem riccati310_existsUnique_and_bound {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 6.1) :
    ∃ h : ℝ → ℝ,
      IsRiccati310SolOn c h (Ico 0 1) ∧ h 0 = 0 ∧
        (∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ x / (1 - x ^ 2)) ∧
        (∀ h₁ : ℝ → ℝ, IsRiccati310SolOn c h₁ (Ico 0 1) → h₁ 0 = 0 →
          EqOn h₁ h (Ico 0 1)) := by
  have hzero_sol : ∀ c' : ℝ, HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) c' {(0 : ℝ)} 0 := fun c' ↦ by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_tendsto,
      nhdsWithin_singleton, Filter.tendsto_pure_left]
    intro s hs
    have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
    simpa using h0
  have hex_Icc : ∀ {T : ℝ}, 0 ≤ T → T < 1 →
      ∃ hT : ℝ → ℝ, IsRiccati310SolOn c hT (Icc 0 T) ∧ hT 0 = 0 ∧
        (∀ x ∈ Icc 0 T, 0 ≤ hT x ∧ hT x ≤ x / (1 - x ^ 2)) := by
    intro T hT0 hT1
    rcases eq_or_lt_of_le hT0 with rfl | hT_pos
    · refine ⟨fun _ ↦ 0, ?_, rfl, fun x hx ↦ by
        obtain rfl : x = 0 := le_antisymm hx.2 hx.1
        simp⟩
      intro x hx
      obtain rfl : x = 0 := le_antisymm hx.2 hx.1
      rw [Icc_self]
      exact hzero_sol _
    set B : ℝ := T / (1 - T ^ 2)
    have h1T : 0 < 1 - T ^ 2 := by nlinarith
    have hB_nn : 0 ≤ B := div_nonneg hT0 h1T.le
    set aNN : ℝ≥0 := ⟨B + 1, by linarith⟩
    set rNN : ℝ≥0 := ⟨B, hB_nn⟩
    set L_real : ℝ := 1.6 * c / (1 - T ^ 2) * (B + 1) + 4.5 * c / (1 - T ^ 2) ^ 2 + (B + 1) ^ 2
    have hL_nn : 0 ≤ L_real := by positivity
    set LNN : ℝ≥0 := ⟨L_real, hL_nn⟩
    set K_real : ℝ := 1.6 * c / (1 - T ^ 2) + 2 * (B + 1)
    have hK_nn : 0 ≤ K_real := by positivity
    set KNN : ℝ≥0 := ⟨K_real, hK_nn⟩
    let f : ℝ → ℝ → ℝ := fun x y ↦
      1.6 * c / (1 - x ^ 2) * y + 4.5 * c / (1 - x ^ 2) ^ 2 + y ^ 2
    have hstep_picard : ∀ {t₀ u : ℝ}, t₀ ∈ Icc 0 T → 0 ≤ u → u ≤ B →
        ∀ {t₁ : ℝ}, t₀ ≤ t₁ → t₁ ≤ T → (L_real : ℝ) * (t₁ - t₀) ≤ 1 →
          ∃ α : ℝ → ℝ, α t₀ = u ∧ IsRiccati310SolOn c α (Icc t₀ t₁) := by
      intro t₀ u ht₀ hu0 huB t₁ ht01 ht1T hL_dt
      have hpl : IsPicardLindelof f (tmin := t₀) (tmax := t₁)
          ⟨t₀, left_mem_Icc.mpr ht01⟩ (0 : ℝ) aNN rNN LNN KNN := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          have hxT : x ∈ Icc 0 T := ⟨ht₀.1.trans hx.1, hx.2.trans ht1T⟩
          have h1x : 1 - T ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hxT.1, hxT.2]
          have h1x_pos : 0 < 1 - x ^ 2 := lt_of_lt_of_le h1T h1x
          refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy₁ hy₂
          have ha_val : (aNN : ℝ) = B + 1 := rfl
          have hy12 : |y₁ + y₂| ≤ 2 * (B + 1) := by
            calc |y₁ + y₂| ≤ |y₁| + |y₂| := abs_add_le _ _
              _ ≤ (B + 1) + (B + 1) := add_le_add hy₁ hy₂
              _ = 2 * (B + 1) := by ring
          have hA_le : |1.6 * c / (1 - x ^ 2)| ≤ 1.6 * c / (1 - T ^ 2) := by
            rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 1.6 * c), abs_of_pos h1x_pos]
            exact div_le_div_of_nonneg_left (by positivity) h1T h1x
          rw [Real.dist_eq, Real.dist_eq]
          have hdiff : f x y₁ - f x y₂ = (1.6 * c / (1 - x ^ 2) + (y₁ + y₂)) * (y₁ - y₂) := by
            dsimp only [f]; ring
          rw [hdiff, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |1.6 * c / (1 - x ^ 2) + (y₁ + y₂)|
              ≤ |1.6 * c / (1 - x ^ 2)| + |y₁ + y₂| := abs_add_le _ _
            _ ≤ 1.6 * c / (1 - T ^ 2) + 2 * (B + 1) := add_le_add hA_le hy12
            _ = (KNN : ℝ) := rfl
        · intro y _
          have h1_sub_pos : ∀ x ∈ Icc t₀ t₁, 0 < 1 - x ^ 2 := fun x hx ↦ by
            have hxT : x ∈ Icc 0 T := ⟨ht₀.1.trans hx.1, hx.2.trans ht1T⟩
            nlinarith [hxT.1, hxT.2.trans_lt hT1]
          exact (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
            fun x hx ↦ (h1_sub_pos x hx).ne').mul continuousOn_const).add
              (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
                fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add continuousOn_const
        · intro x hx y hy
          have hxT : x ∈ Icc 0 T := ⟨ht₀.1.trans hx.1, hx.2.trans ht1T⟩
          have h1x : 1 - T ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hxT.1, hxT.2]
          have h1x_pos : 0 < 1 - x ^ 2 := lt_of_lt_of_le h1T h1x
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
          have ha_val : (aNN : ℝ) = B + 1 := rfl
          rw [Real.norm_eq_abs]
          have h_c1 : 0 ≤ 1.6 * c / (1 - x ^ 2) :=
            div_nonneg (mul_nonneg (by norm_num) hc0) h1x_pos.le
          have h_c2 : 0 ≤ 4.5 * c / (1 - x ^ 2) ^ 2 :=
            div_nonneg (mul_nonneg (by norm_num) hc0) (sq_nonneg _)
          calc |1.6 * c / (1 - x ^ 2) * y + 4.5 * c / (1 - x ^ 2) ^ 2 + y ^ 2|
              ≤ |1.6 * c / (1 - x ^ 2) * y + 4.5 * c / (1 - x ^ 2) ^ 2| + |y ^ 2| := abs_add_le _ _
            _ ≤ |1.6 * c / (1 - x ^ 2) * y| + |4.5 * c / (1 - x ^ 2) ^ 2| + |y| ^ 2 := by
                rw [abs_pow]
                linarith [abs_add_le (1.6 * c / (1 - x ^ 2) * y) (4.5 * c / (1 - x ^ 2) ^ 2)]
            _ = (1.6 * c / (1 - x ^ 2)) * |y| + 4.5 * c / (1 - x ^ 2) ^ 2 + |y| ^ 2 := by
                rw [abs_mul, abs_of_nonneg h_c1, abs_of_nonneg h_c2]
            _ ≤ (1.6 * c / (1 - T ^ 2)) * (B + 1) + 4.5 * c / (1 - T ^ 2) ^ 2 + (B + 1) ^ 2 := by
                have hy_le : |y| ≤ B + 1 := hy
                have hy_sq : |y| ^ 2 ≤ (B + 1) ^ 2 := sq_le_sq' (by linarith [abs_nonneg y]) hy_le
                have hA_le : 1.6 * c / (1 - x ^ 2) ≤ 1.6 * c / (1 - T ^ 2) :=
                  div_le_div_of_nonneg_left (by positivity) h1T h1x
                have hB_le : 4.5 * c / (1 - x ^ 2) ^ 2 ≤ 4.5 * c / (1 - T ^ 2) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1T)
                    (sq_le_sq' (by linarith) h1x)
                have hAB : 1.6 * c / (1 - x ^ 2) * |y| ≤ 1.6 * c / (1 - T ^ 2) * (B + 1) :=
                  mul_le_mul hA_le hy_le (abs_nonneg y) (by positivity)
                linarith
            _ = (LNN : ℝ) := rfl
        · change (LNN : ℝ) * max (t₁ - t₀) (t₀ - t₀) ≤ (aNN : ℝ) - (rNN : ℝ)
          have hsub_val : (aNN : ℝ) - (rNN : ℝ) = 1 := by change (B + 1) - B = 1; ring
          have hL_val : (LNN : ℝ) = L_real := rfl
          rw [hsub_val, hL_val, sub_self, max_eq_left (sub_nonneg.mpr ht01)]
          exact hL_dt
      have hu_mem : u ∈ closedBall (0 : ℝ) rNN := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hu0]
        exact huB
      obtain ⟨α, hα0, hα_d⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hu_mem
      exact ⟨α, hα0, hα_d⟩
    set δ : ℝ := 1 / (L_real + 1)
    have hδ_pos : 0 < δ := by positivity
    have hLδ : L_real * δ ≤ 1 := by
      dsimp only [δ]
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have hstep_preserve : ∀ {b : ℝ}, 0 ≤ b → b ≤ T →
        (∃ h : ℝ → ℝ, IsRiccati310SolOn c h (Icc 0 b) ∧ h 0 = 0 ∧
          (∀ x ∈ Icc 0 b, 0 ≤ h x ∧ h x ≤ x / (1 - x ^ 2))) →
        ∃ h : ℝ → ℝ, IsRiccati310SolOn c h (Icc 0 (min T (b + δ))) ∧ h 0 = 0 ∧
          (∀ x ∈ Icc 0 (min T (b + δ)), 0 ≤ h x ∧ h x ≤ x / (1 - x ^ 2)) := by
      intro b hb0 hbT ⟨hb, hhb_sol, hhb0, hhb_bd⟩
      set b' : ℝ := min T (b + δ)
      have hb_le_b' : b ≤ b' := le_min hbT (by linarith)
      have hb'_le_T : b' ≤ T := min_le_left T (b + δ)
      have hL_dt : L_real * (b' - b) ≤ 1 := by
        calc L_real * (b' - b) ≤ L_real * δ := by
              gcongr; linarith [min_le_right T (b + δ)]
          _ ≤ 1 := hLδ
      have hbb_bd := hhb_bd b (right_mem_Icc.mpr hb0)
      have h1b : 1 - T ^ 2 ≤ 1 - b ^ 2 := by nlinarith
      have hbb_B : hb b ≤ B := by
        calc hb b ≤ b / (1 - b ^ 2) := hbb_bd.2
          _ ≤ T / (1 - T ^ 2) := div_le_div₀ hT0 hbT h1T h1b
      obtain ⟨α, hαb, hα_sol⟩ := hstep_picard ⟨hb0, hbT⟩ hbb_bd.1 hbb_B hb_le_b' hb'_le_T hL_dt
      let hnew : ℝ → ℝ := fun x ↦ if x ≤ b then hb x else α x
      have hnew_deriv : ∀ x ∈ Icc 0 b', HasDerivWithinAt hnew
          (1.6 * c / (1 - x ^ 2) * hnew x + 4.5 * c / (1 - x ^ 2) ^ 2 + hnew x ^ 2)
          (Icc 0 b') x := by
        intro x hx
        rcases lt_trichotomy x b with hlt | rfl | hgt
        · have hev : hnew =ᶠ[𝓝[Icc 0 b'] x] hb := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with u hu
            simp [hnew, hu.le]
          have h_left : Icc 0 b ∈ 𝓝[Icc 0 b'] x :=
            mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
          have h_val : hnew x = hb x := by simp [hnew, hlt.le]
          rw [h_val]
          exact ((hhb_sol x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin h_left).congr_of_eventuallyEq
            hev h_val
        · have heq_left : EqOn hnew hb (Icc 0 x) := fun u hu ↦ by simp [hnew, hu.2]
          have heq_right : EqOn hnew α (Icc x b') := fun u hu ↦ by
            by_cases hub : u ≤ x
            · obtain rfl : u = x := le_antisymm hub hu.1
              simp [hnew, hαb]
            · simp [hnew, hub]
          have hnew_b : hnew x = hb x := by simp [hnew]
          have hnew_b' : hnew x = α x := hnew_b.trans hαb.symm
          have hd_left : HasDerivWithinAt hnew
              (1.6 * c / (1 - x ^ 2) * hb x + 4.5 * c / (1 - x ^ 2) ^ 2 + hb x ^ 2)
              (Icc 0 x) x :=
            (hhb_sol x (right_mem_Icc.mpr hb0)).congr heq_left hnew_b
          have hd_right : HasDerivWithinAt hnew
              (1.6 * c / (1 - x ^ 2) * hb x + 4.5 * c / (1 - x ^ 2) ^ 2 + hb x ^ 2)
              (Icc x b') x := by
            have hd_α := hα_sol x (left_mem_Icc.mpr hb_le_b')
            rw [hαb] at hd_α
            exact hd_α.congr heq_right hnew_b'
          have hunion : Icc 0 x ∪ Icc x b' = Icc 0 b' := Icc_union_Icc_eq_Icc hb0 hb_le_b'
          rw [← hunion, hnew_b]
          exact hd_left.union hd_right
        · have hev : hnew =ᶠ[𝓝[Icc 0 b'] x] α := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)] with u hu
            simp [hnew, not_le_of_gt hu]
          have h_right : Icc b b' ∈ 𝓝[Icc 0 b'] x :=
            mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt, fun u hu ↦ ⟨hu.1.le, hu.2.2⟩⟩
          have h_val : hnew x = α x := by simp [hnew, not_le_of_gt hgt]
          rw [h_val]
          exact ((hα_sol x ⟨hgt.le, hx.2⟩).mono_of_mem_nhdsWithin h_right).congr_of_eventuallyEq
            hev h_val
      have hnew_0 : hnew 0 = 0 := by simp [hnew, hb0, hhb0]
      have hnew_bd : ∀ x ∈ Icc 0 b', 0 ≤ hnew x ∧ hnew x ≤ x / (1 - x ^ 2) := by
        intro x hx
        have hb'_lt1 : b' < 1 := hb'_le_T.trans_lt hT1
        have h1_sub_pos : ∀ t ∈ Icc 0 b', 0 < 1 - t ^ 2 := fun t ht ↦ by
          nlinarith [ht.1, ht.2.trans_lt hb'_lt1]
        have hnew_cont : ContinuousOn hnew (Icc 0 b') := fun t ht ↦
          (hnew_deriv t ht).continuousWithinAt
        have hnew'_cont : ContinuousOn
            (fun t ↦ 1.6 * c / (1 - t ^ 2) * hnew t + 4.5 * c / (1 - t ^ 2) ^ 2 + hnew t ^ 2)
            (Icc 0 b') :=
          (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
            fun t ht ↦ (h1_sub_pos t ht).ne').mul hnew_cont).add
              (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
                fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne')).add (hnew_cont.pow 2)
        have hb'_nn : 0 ≤ b' := hb0.trans hb_le_b'
        have h_nn : 0 ≤ hnew x :=
          riccati310_comparison_hasDerivWithinAt (c := c) hb'_nn hb'_lt1
            (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt) hnew_deriv
            continuousOn_const hnew'_cont (by simp [hnew_0])
            (fun t ht ↦ by
              have h0 : (0 : ℝ) ^ 2 = 0 := zero_pow two_ne_zero
              rw [mul_zero, zero_add, h0, add_zero]
              exact div_nonneg (mul_nonneg (by norm_num) hc0) (sq_nonneg _))
            (fun _ _ ↦ le_rfl) hx
        have h_ub : hnew x ≤ x / (1 - x ^ 2) :=
          isRiccati310SolOn_le_upperBarrier hc hb'_nn hb'_lt1 hnew_deriv hnew_0 x hx
        exact ⟨h_nn, h_ub⟩
      exact ⟨hnew, hnew_deriv, hnew_0, hnew_bd⟩
    have hind : ∀ n : ℕ, ∃ h : ℝ → ℝ,
        IsRiccati310SolOn c h (Icc 0 (min T (n * δ))) ∧ h 0 = 0 ∧
          (∀ x ∈ Icc 0 (min T (n * δ)), 0 ≤ h x ∧ h x ≤ x / (1 - x ^ 2)) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ ↦ 0, ?_, rfl, fun x hx ↦ ?_⟩
        · simp only [Nat.cast_zero, zero_mul, min_eq_right hT0]
          intro x hx
          obtain rfl : x = 0 := le_antisymm hx.2 hx.1
          rw [Icc_self]
          exact hzero_sol _
        · simp only [Nat.cast_zero, zero_mul, min_eq_right hT0] at hx
          obtain rfl : x = 0 := le_antisymm hx.2 hx.1
          simp
      | succ n ih =>
        obtain ⟨h, hh⟩ := ih
        have hmin_nn : 0 ≤ min T (n * δ) := le_min hT0 (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le)
        have hstep := hstep_preserve hmin_nn (min_le_left _ _) ⟨h, hh⟩
        rcases hstep with ⟨h', hh'⟩
        have hmin_eq : min T (min T (n * δ) + δ) = min T ((n + 1 : ℕ) * δ) := by
          push_cast
          rcases le_or_gt T (n * δ) with hTn | hnT
          · have h1 : min T (n * δ) = T := min_eq_left hTn
            have h2 : min T (T + δ) = T := min_eq_left (by linarith)
            have h3 : min T ((n + 1 : ℝ) * δ) = T := min_eq_left (by linarith)
            rw [h1, h2, h3]
          · have h1 : min T (n * δ) = n * δ := min_eq_right hnT.le
            rw [h1, show (n + 1 : ℝ) * δ = n * δ + δ by ring]
        rw [hmin_eq] at hh'
        exact ⟨h', hh'⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (T / δ)
    have hTN : T ≤ N * δ := (div_le_iff₀ hδ_pos).mp hN
    obtain ⟨hT, hhT⟩ := hind N
    rw [min_eq_left hTN] at hhT
    exact ⟨hT, hhT⟩
  let Tn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hTn_pos : ∀ n, 0 ≤ Tn n := fun n ↦ by
    dsimp only [Tn]
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hTn_lt1 : ∀ n, Tn n < 1 := fun n ↦ by
    dsimp only [Tn]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hsol_all : ∀ n : ℕ, ∃ hT : ℝ → ℝ, IsRiccati310SolOn c hT (Icc 0 (Tn n)) ∧ hT 0 = 0 ∧
      (∀ x ∈ Icc 0 (Tn n), 0 ≤ hT x ∧ hT x ≤ x / (1 - x ^ 2)) :=
    fun n ↦ hex_Icc (hTn_pos n) (hTn_lt1 n)
  choose sol hsol using hsol_all
  let nOf : ℝ → ℕ := fun x ↦ Nat.ceil (1 / (1 - x))
  have hx_lt_TnOf : ∀ {x : ℝ}, x ∈ Ico (0 : ℝ) 1 → x < Tn (nOf x) := by
    intro x hx
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
    have hceil : 1 / (1 - x) ≤ (nOf x : ℝ) := Nat.le_ceil _
    have h_gt : 1 / (1 - x) < (nOf x : ℝ) + 2 := by linarith
    have hdiv : 1 / ((nOf x : ℝ) + 2) < 1 - x := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < ((nOf x : ℝ) + 2) * (1 - x) := by
        calc 1 = (1 / (1 - x)) * (1 - x) := by field_simp [h1mx_pos.ne']
          _ < ((nOf x : ℝ) + 2) * (1 - x) := mul_lt_mul_of_pos_right h_gt h1mx_pos
      linarith
    dsimp only [Tn]
    linarith
  let h : ℝ → ℝ := fun x ↦ sol (nOf x) x
  have hsol_agree : ∀ n m : ℕ, ∀ x : ℝ, x ∈ Icc 0 (Tn n) → x ∈ Icc 0 (Tn m) →
      sol n x = sol m x := by
    intro n m x hxn hxm
    wlog hnm : n ≤ m generalizing n m
    · exact (this m n hxm hxn (le_of_not_ge hnm)).symm
    have hTnm : Tn n ≤ Tn m := by
      dsimp only [Tn]
      have h1 : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hnm 2
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) h1
      linarith
    have heq := isRiccati310SolOn_eqOn (hTn_pos n) (hTn_lt1 n)
      (hsol n).1 ((hsol m).1.mono (Icc_subset_Icc_right hTnm))
      ((hsol n).2.1.trans (hsol m).2.1.symm)
    exact heq hxn
  have hh_sol : IsRiccati310SolOn c h (Ico 0 1) := by
    intro x hx
    set N : ℕ := nOf x + 1
    have hx_lt_TN : x < Tn N := by
      have h1 := hx_lt_TnOf hx
      have h2 : Tn (nOf x) ≤ Tn N := by
        dsimp only [Tn, N]
        have : (nOf x : ℝ) + 2 ≤ ((nOf x + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (nOf x : ℝ) + 2) this]
      exact h1.trans_le h2
    have h_mem_nhds : Icc 0 (Tn N) ∈ 𝓝[Ico 0 1] x := by
      refine mem_nhdsWithin.mpr ⟨Iio (Tn N), isOpen_Iio, hx_lt_TN, fun u hu ↦ ⟨hu.2.1, hu.1.le⟩⟩
    have heq_on : EqOn h (sol N) (Icc 0 (Tn N)) := fun u hu ↦ by
      have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_lt (hTn_lt1 N)⟩
      exact hsol_agree (nOf u) N u ⟨hu.1, (hx_lt_TnOf hu_ico).le⟩ hu
    have hev : h =ᶠ[𝓝[Ico 0 1] x] sol N := Filter.eventuallyEq_of_mem h_mem_nhds heq_on
    have hd_N' := ((hsol N).1 x ⟨hx.1, hx_lt_TN.le⟩).mono_of_mem_nhdsWithin h_mem_nhds
    exact (hd_N'.congr_of_eventuallyEq hev (heq_on ⟨hx.1, hx_lt_TN.le⟩)).congr_deriv (by
      rw [heq_on ⟨hx.1, hx_lt_TN.le⟩])
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    exact (hsol (nOf 0)).2.1
  have hh_bd : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ x / (1 - x ^ 2) := fun x hx ↦ by
    have hmem : x ∈ Icc 0 (Tn (nOf x)) := ⟨hx.1, (hx_lt_TnOf hx).le⟩
    exact (hsol (nOf x)).2.2 x hmem
  refine ⟨h, hh_sol, hh0, hh_bd, fun h₁ hh₁ hh₁0 x hx ↦ ?_⟩
  have hmem : x ∈ Icc 0 (Tn (nOf x)) := ⟨hx.1, (hx_lt_TnOf hx).le⟩
  have hsub : Icc 0 (Tn (nOf x)) ⊆ Ico 0 1 := Icc_subset_Ico_right (hTn_lt1 (nOf x))
  exact isRiccati310SolOn_eqOn (hTn_pos (nOf x)) (hTn_lt1 (nOf x))
    (hh₁.mono hsub) (hh_sol.mono hsub) (hh₁0.trans hh0.symm) hmem

/-- Sharp critical constant `2 / (6.1 + √(6.1^2 - 1.6^2))` from Lemma 3.7. -/
@[expose, nolint defsWithUnderscore]
def riccatiCriticalC : ℝ := 2 / (6.1 + Real.sqrt (6.1 ^ 2 - 1.6 ^ 2))

/-- Explicit defining formula for `riccatiCriticalC`. -/
theorem riccatiCriticalC_def :
    riccatiCriticalC = 2 / (6.1 + Real.sqrt (6.1 ^ 2 - 1.6 ^ 2)) := rfl

lemma riccatiCriticalC_quadratic_pos {c : ℝ} (hc1 : riccatiCriticalC < c) (hc2 : c ≤ 1) :
    0 < 4.5 * c / 4 - (1 - 0.8 * c) ^ 2 / 4 := by
  have hdisc_pos : (0 : ℝ) < 6.1 ^ 2 - 1.6 ^ 2 := by norm_num
  set s := Real.sqrt (6.1 ^ 2 - 1.6 ^ 2)
  have hs_sq : s ^ 2 = 6.1 ^ 2 - 1.6 ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have h_root_eq : 4.5 * c / 4 - (1 - 0.8 * c) ^ 2 / 4 =
      (-(0.64 * c ^ 2 - 6.1 * c + 1)) / 4 := by ring
  rw [h_root_eq]
  have hfact : -(0.64 * c ^ 2 - 6.1 * c + 1) =
      (1 / 4) * ((6.1 + s) * c - 2) * (2 - (6.1 - s) * c) := by
    linear_combination -((c ^ 2 / 4) * hs_sq)
  have h1 : 0 < (6.1 + s) * c - 2 := by
    have := (div_lt_iff₀ (by positivity : 0 < 6.1 + s)).mp hc1
    linarith [mul_comm c (6.1 + s)]
  have hs_lt : s < 6.1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : 0 < 2 - (6.1 - s) * c := by
    have hs_gt : 5 < s := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hprod : 0 < (1 / 4) * ((6.1 + s) * c - 2) * (2 - (6.1 - s) * c) := by positivity
  rw [hfact]
  exact div_pos hprod (by norm_num)

private lemma riccati_rhs_lower_quad {c c₀ x y : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 0.5)
    (hc₀_le_c : c₀ ≤ c) (hx : x ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ y)
    (hd_pos : 0 < 4.5 * c₀ / 4 - (1 - 0.8 * c₀) ^ 2 / 4) :
    let d := 4.5 * c₀ / 4 - (1 - 0.8 * c₀) ^ 2 / 4
    d ≤ -(1 - 1.6 * c / (1 + x)) * y + 4.5 * c / (1 + x) ^ 2 + y ^ 2 ∧
      (1 ≤ y → (y - 1 / 2) ^ 2 ≤
        -(1 - 1.6 * c / (1 + x)) * y + 4.5 * c / (1 + x) ^ 2 + y ^ 2) := by
  intro d
  have h1px_pos : 0 < 1 + x := by linarith [hx.1]
  have h1px_ge1 : 1 ≤ 1 + x := by linarith [hx.1]
  have h1px_le2 : 1 + x ≤ 2 := by linarith [hx.2]
  set β : ℝ := (1 - 1.6 * c₀ / (1 + x)) / 2
  have h_cmp_c : -(1 - 1.6 * c₀ / (1 + x)) * y + 4.5 * c₀ / (1 + x) ^ 2 + y ^ 2 ≤
      -(1 - 1.6 * c / (1 + x)) * y + 4.5 * c / (1 + x) ^ 2 + y ^ 2 := by
    have h1 : 1.6 * c₀ / (1 + x) * y ≤ 1.6 * c / (1 + x) * y := by gcongr
    have h2 : 4.5 * c₀ / (1 + x) ^ 2 ≤ 4.5 * c / (1 + x) ^ 2 := by gcongr
    linarith
  have hsq_id : -(1 - 1.6 * c₀ / (1 + x)) * y + 4.5 * c₀ / (1 + x) ^ 2 + y ^ 2 =
      (y - β) ^ 2 + (4.5 * c₀ / (1 + x) ^ 2 - β ^ 2) := by
    dsimp only [β]; ring
  have hβ_lt : β ≤ 1 / 2 := by
    have : 0 ≤ 1.6 * c₀ / (1 + x) := by positivity
    dsimp only [β]; linarith
  have hβ_ge : β ≤ (1 - 0.8 * c₀) / 2 ∧ 0 ≤ β := by
    have h16_le : 1.6 * c₀ / (1 + x) ≤ 1.6 * c₀ := div_le_self (by positivity) h1px_ge1
    have h16_ge : 0.8 * c₀ ≤ 1.6 * c₀ / (1 + x) := by
      rw [le_div_iff₀ h1px_pos]; nlinarith [h1px_le2, hc₀_pos]
    dsimp only [β]; exact ⟨by linarith, by linarith⟩
  have hβ_sq_le : β ^ 2 ≤ ((1 - 0.8 * c₀) / 2) ^ 2 := by nlinarith [hβ_ge.1, hβ_ge.2]
  have h45_ge : 4.5 * c₀ / 4 ≤ 4.5 * c₀ / (1 + x) ^ 2 := by
    refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1px_pos) ?_
    nlinarith [h1px_pos, h1px_le2]
  have hd_le_γ : d ≤ 4.5 * c₀ / (1 + x) ^ 2 - β ^ 2 := by
    dsimp only [d]
    linarith [show ((1 - 0.8 * c₀) / 2) ^ 2 = (1 - 0.8 * c₀) ^ 2 / 4 by ring]
  refine ⟨by nlinarith [sq_nonneg (y - β)], fun hy1 ↦ ?_⟩
  have h_sq_cmp : (y - 1 / 2) ^ 2 ≤ (y - β) ^ 2 := by nlinarith
  linarith

/-- **Blow-up sharpness of Lemma 3.7 (`riccatiCriticalC < c`)**:
for any `c > riccatiCriticalC`, no solution `h` of (3.10) with `h 0 = 0` can exist on `[0, 1)`. -/
theorem riccati310_not_exists_of_gt {c : ℝ} (hc : riccatiCriticalC < c) :
    ¬ ∃ h : ℝ → ℝ, IsRiccati310SolOn c h (Ico 0 1) ∧ h 0 = 0 := by
  rintro ⟨h, hh, hh0⟩
  have hcrit_pos : 0 < riccatiCriticalC := by
    dsimp only [riccatiCriticalC]
    positivity
  have hcrit_lt : riccatiCriticalC < 0.5 := by
    have hs5 : 5 < Real.sqrt (6.1 ^ 2 - 1.6 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [riccatiCriticalC]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set c₀ : ℝ := min c 0.5
  have hc₀_gt : riccatiCriticalC < c₀ := lt_min hc hcrit_lt
  have hc₀_le : c₀ ≤ 0.5 := min_le_right c 0.5
  have hc₀_le1 : c₀ ≤ 1 := hc₀_le.trans (by norm_num)
  have hc₀_le_c : c₀ ≤ c := min_le_left c 0.5
  have hc₀_pos : 0 < c₀ := hcrit_pos.trans hc₀_gt
  have hc_pos : 0 < c := hcrit_pos.trans hc
  have h_nonneg : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ h x := by
    intro x hx
    have hsub : Icc 0 x ⊆ Ico 0 1 := Icc_subset_Ico_right hx.2
    have h_cont : ContinuousOn h (Icc 0 x) := fun t ht ↦
      ((hh t (hsub ht)).continuousWithinAt).mono hsub
    have h1_sub_pos : ∀ t ∈ Icc 0 x, 0 < 1 - t ^ 2 := fun t ht ↦ by
      nlinarith [ht.1, ht.2.trans_lt hx.2]
    have hh'_cont : ContinuousOn
        (fun t ↦ 1.6 * c / (1 - t ^ 2) * h t + 4.5 * c / (1 - t ^ 2) ^ 2 + h t ^ 2) (Icc 0 x) :=
      (((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
        fun t ht ↦ (h1_sub_pos t ht).ne').mul h_cont).add
          (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne')).add (h_cont.pow 2)
    have h0_cont : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 x) := continuousOn_const
    exact riccati310_comparison_hasDerivWithinAt (c := c) hx.1 hx.2
      (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt) (hh.mono hsub)
      h0_cont hh'_cont (by simp [hh0])
      (fun t ht ↦ by
        have h0 : (0 : ℝ) ^ 2 = 0 := zero_pow two_ne_zero
        rw [mul_zero, zero_add, h0, add_zero]
        exact div_nonneg (mul_nonneg (by norm_num) hc_pos.le) (sq_nonneg _))
      (fun _ _ ↦ le_rfl) (right_mem_Icc.mpr hx.1)
  let φ : ℝ → ℝ := fun x ↦ (1 - x) * h x
  set d : ℝ := 4.5 * c₀ / 4 - (1 - 0.8 * c₀) ^ 2 / 4
  have hd_pos : 0 < d := riccatiCriticalC_quadratic_pos hc₀_gt hc₀_le1
  have hφ_nonneg : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ φ x := fun x hx ↦
    mul_nonneg (by linarith [hx.2]) (h_nonneg x hx)
  have hφ_deriv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt φ
        ((-(1 - 1.6 * c / (1 + x)) * φ x + 4.5 * c / (1 + x) ^ 2 + φ x ^ 2) / (1 - x))
        (Ico 0 1) x := by
    intro x hx
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_lin : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Ico 0 1) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).hasDerivWithinAt
    refine (hd_lin.fun_mul (hh x hx)).congr_deriv ?_
    dsimp only [φ]
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    field_simp [h1mx, h1px, h1sq]
    ring
  have hφ_ge_d : ∀ x ∈ Ico (0 : ℝ) 1, d / (1 - x) ≤
      (-(1 - 1.6 * c / (1 + x)) * φ x + 4.5 * c / (1 + x) ^ 2 + φ x ^ 2) / (1 - x) := by
    intro x hx
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
    exact div_le_div_of_nonneg_right
      (riccati_rhs_lower_quad hc₀_pos hc₀_le hc₀_le_c hx (hφ_nonneg x hx) hd_pos).1 h1mx_pos.le
  have hφ_log_lower : ∀ x ∈ Ico (0 : ℝ) 1, -d * Real.log (1 - x) ≤ φ x := by
    intro x hx
    have hsub : Icc 0 x ⊆ Ico 0 1 := Icc_subset_Ico_right hx.2
    have hφ_cont : ContinuousOn φ (Icc 0 x) := fun t ht ↦
      ((hφ_deriv t (hsub ht)).continuousWithinAt).mono hsub
    have hlog_d : ∀ t ∈ Icc 0 x,
        HasDerivWithinAt (fun s ↦ -d * Real.log (1 - s)) (d / (1 - t)) (Icc 0 x) t := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2.trans_lt hx.2]
      have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hd_log := ((hd_sub.log h1mt.ne').const_mul (-d)).hasDerivWithinAt (s := Icc 0 x)
      refine hd_log.congr_deriv ?_
      field_simp [h1mt.ne']
    have hdiff_mono : MonotoneOn (fun t ↦ φ t - (-d * Real.log (1 - t))) (Icc 0 x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (hφ_cont.sub fun t ht ↦ (hlog_d t ht).continuousWithinAt)
      · intro t ht
        exact (((hφ_deriv t (hsub (interior_subset ht))).mono hsub).fun_sub
          (hlog_d t (interior_subset ht))).mono interior_subset
      · intro t ht
        have ht_ico := hsub (interior_subset ht)
        have h1 := hφ_ge_d t ht_ico
        linarith
    have h0_val : φ 0 - (-d * Real.log (1 - 0)) = 0 := by simp [φ, hh0]
    have hstep := hdiff_mono (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
    linarith
  set x₀ : ℝ := 1 - Real.exp (-(1 / d))
  have hx₀_mem : x₀ ∈ Ico (0 : ℝ) 1 := by
    have hexp_pos : 0 < Real.exp (-(1 / d)) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-(1 / d)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact neg_neg_of_pos (div_pos one_pos hd_pos)
    exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hφ_x₀ : 1 ≤ φ x₀ := by
    have hlog_eq : Real.log (1 - x₀) = -(1 / d) := by
      dsimp [x₀]
      rw [show 1 - (1 - Real.exp (-(1 / d))) = Real.exp (-(1 / d)) by ring, Real.log_exp]
    have h1 := hφ_log_lower x₀ hx₀_mem
    rw [hlog_eq] at h1
    have hmul : -d * -(1 / d) = 1 := by field_simp [hd_pos.ne']
    linarith
  have hφ_mono_ge : ∀ x ∈ Ico x₀ 1, 1 ≤ φ x := by
    intro x hx
    have hsub : Icc x₀ x ⊆ Ico 0 1 := fun t ht ↦ ⟨hx₀_mem.1.trans ht.1, ht.2.trans_lt hx.2⟩
    have hφ_cont : ContinuousOn φ (Icc x₀ x) := fun t ht ↦
      ((hφ_deriv t (hsub ht)).continuousWithinAt).mono hsub
    have hmono : MonotoneOn φ (Icc x₀ x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₀ x) hφ_cont
      · intro t ht
        exact (hφ_deriv t (hsub (interior_subset ht))).mono (interior_subset.trans hsub)
      · intro t ht
        have ht_ico := hsub (interior_subset ht)
        have h1mt : 0 < 1 - t := by linarith [ht_ico.2]
        exact (div_nonneg hd_pos.le h1mt.le).trans (hφ_ge_d t ht_ico)
    exact hφ_x₀.trans (hmono (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1)
  have h_inv_ineq : ∀ x ∈ Ico x₀ 1,
      -Real.log (1 - x) + Real.log (1 - x₀) ≤ 1 / (φ x₀ - 1 / 2) := by
    intro x hx
    have hsub : Icc x₀ x ⊆ Ico 0 1 := fun t ht ↦ ⟨hx₀_mem.1.trans ht.1, ht.2.trans_lt hx.2⟩
    have hφ_ge_half : ∀ t ∈ Icc x₀ x, 1 / 2 ≤ φ t - 1 / 2 := fun t ht ↦ by
      have := hφ_mono_ge t ⟨ht.1, ht.2.trans_lt hx.2⟩
      linarith
    have h_deriv_inv : ∀ t ∈ Icc x₀ x,
        HasDerivWithinAt (fun s ↦ -(1 / (φ s - 1 / 2)) + Real.log (1 - s))
          (((-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) / (1 - t)) /
              (φ t - 1 / 2) ^ 2 - 1 / (1 - t)) (Icc x₀ x) t := by
      intro t ht
      have hne : φ t - 1 / 2 ≠ 0 := by linarith [hφ_ge_half t ht]
      have h1mt : 0 < 1 - t := by linarith [ht.2.trans_lt hx.2]
      have hφ_d := (hφ_deriv t (hsub ht)).mono hsub
      have hsub_c : HasDerivWithinAt (fun s ↦ φ s - 1 / 2)
          ((-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) / (1 - t))
          (Icc x₀ x) t := hφ_d.sub_const (1 / 2)
      have hinv := (hsub_c.inv hne).neg
      have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hlog := (hd_lin.log h1mt.ne').hasDerivWithinAt (s := Icc x₀ x)
      refine (hinv.fun_add hlog).congr (fun s _ ↦ by simp [one_div])
        (by simp [one_div]) |>.congr_deriv ?_
      field_simp [hne, h1mt.ne']
      ring
    have h_deriv_nonneg : ∀ t ∈ Icc x₀ x,
        0 ≤ ((-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) / (1 - t)) /
            (φ t - 1 / 2) ^ 2 - 1 / (1 - t) := by
      intro t ht
      have ht_ico := hsub ht
      have h1mt : 0 < 1 - t := by linarith [ht_ico.2]
      have hφ_ge1 : 1 ≤ φ t := hφ_mono_ge t ⟨ht.1, ht.2.trans_lt hx.2⟩
      have h_rhs_ge : (φ t - 1 / 2) ^ 2 ≤
          -(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2 :=
        (riccati_rhs_lower_quad hc₀_pos hc₀_le hc₀_le_c ht_ico
          (hφ_nonneg t ht_ico) hd_pos).2 hφ_ge1
      have hhalf_pos : 0 < φ t - 1 / 2 := by linarith
      have h_div_ge : 1 ≤
          (-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) /
            (φ t - 1 / 2) ^ 2 :=
        (one_le_div (sq_pos_of_pos hhalf_pos)).mpr h_rhs_ge
      have h_div_div :
          ((-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) / (1 - t)) /
              (φ t - 1 / 2) ^ 2 =
            ((-(1 - 1.6 * c / (1 + t)) * φ t + 4.5 * c / (1 + t) ^ 2 + φ t ^ 2) /
              (φ t - 1 / 2) ^ 2) / (1 - t) := by
        ring
      rw [h_div_div, sub_nonneg]
      exact div_le_div_of_nonneg_right h_div_ge h1mt.le
    have hmono : MonotoneOn (fun s ↦ -(1 / (φ s - 1 / 2)) + Real.log (1 - s)) (Icc x₀ x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₀ x)
        (fun t ht ↦ (h_deriv_inv t ht).continuousWithinAt)
      · intro t ht; exact (h_deriv_inv t (interior_subset ht)).mono interior_subset
      · intro t ht; exact h_deriv_nonneg t (interior_subset ht)
    have hstep := hmono (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
    have hφx_pos : 0 < 1 / (φ x - 1 / 2) := by
      have : 0 < φ x - 1 / 2 := by linarith [hφ_mono_ge x hx]
      positivity
    linarith
  set B : ℝ := 1 / (φ x₀ - 1 / 2) - Real.log (1 - x₀)
  have h1mx₀_lt1 : 1 - x₀ ≤ 1 := by linarith [hx₀_mem.1]
  have hlog_x₀_nonpos : Real.log (1 - x₀) ≤ 0 :=
    Real.log_nonpos (by linarith [hx₀_mem.2]) h1mx₀_lt1
  have hB_pos : 0 < B := by
    have hpos_half : 0 < φ x₀ - 1 / 2 := by linarith
    have hpos_inv : 0 < 1 / (φ x₀ - 1 / 2) := div_pos one_pos hpos_half
    dsimp only [B]; linarith
  set x₁ : ℝ := 1 - Real.exp (-(B + 1 - Real.log (1 - x₀)))
  have hx₁_mem : x₁ ∈ Ico x₀ 1 := by
    have hexp_pos : 0 < Real.exp (-(B + 1 - Real.log (1 - x₀))) := Real.exp_pos _
    have hexp_le : Real.exp (-(B + 1 - Real.log (1 - x₀))) ≤ 1 - x₀ := by
      have h_ineq : -(B + 1 - Real.log (1 - x₀)) ≤ Real.log (1 - x₀) := by
        have hpos_half : 0 < φ x₀ - 1 / 2 := by linarith
        have hpos_inv : 0 < 1 / (φ x₀ - 1 / 2) := div_pos one_pos hpos_half
        dsimp only [B]
        linarith
      calc Real.exp (-(B + 1 - Real.log (1 - x₀)))
          ≤ Real.exp (Real.log (1 - x₀)) := Real.exp_le_exp.mpr h_ineq
        _ = 1 - x₀ := Real.exp_log (by linarith [hx₀_mem.2])
    exact ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hcontra := h_inv_ineq x₁ hx₁_mem
  have hlog_x1 : Real.log (1 - x₁) = -(B + 1 - Real.log (1 - x₀)) := by
    dsimp [x₁]
    rw [show 1 - (1 - Real.exp (-(B + 1 - Real.log (1 - x₀)))) =
        Real.exp (-(B + 1 - Real.log (1 - x₀))) by ring, Real.log_exp]
  rw [hlog_x1] at hcontra
  dsimp only [B] at hcontra
  linarith

end Papers.arxiv_2208_06934

end
