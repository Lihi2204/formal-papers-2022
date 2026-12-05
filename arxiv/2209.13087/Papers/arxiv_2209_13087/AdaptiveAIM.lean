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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2209_13087.MappedFramework

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized WENO-AIMφ, Symmetric `WENO-AIMS`, and Asymmetric `WENO-AIMA` Schemes

Formalizes Section 3.1 of Shuijiang Tang, "Several improved adaptive mapped weighted essentially
non-oscillatory scheme for hyperbolic conservation law" (`arXiv:2209.13087`), covering the width
operator framework, generalized `WENO-AIMφ` mapping properties and fifth-order convergence, the
center symmetric local operator `φ_S` (`WENO-AIMS`), the asymmetric local operator `φ_A`
(`WENO-AIMA`), and the additional operator families in Remarks 1–2.

## Main declarations

* `Papers.arxiv_2209_13087.widthOpBase`, `IsWidthOperator`, `widthOpBase_isWidthOperator`,
  `IsGenWidthOperator`, `IsWidthOperator.isGenWidthOperator`, `SatisfiesAIMDiffCond`.
* `Papers.arxiv_2209_13087.gAIMPhi`, `hasDerivAt_gAIMPhi`, `gAIMPhi_denom_pos`, `gAIMPhi_zero`,
  `gAIMPhi_target`, `gAIMPhi_one`, `hasDerivAt_gAIMPhi_zero`, `hasDerivAt_gAIMPhi_one`,
  `gAIMPhi_strictMonoOn`, `iteratedDeriv_gAIMPhi_target`, `gAIMPhi_sub_isBigO`,
  `wenoAIMPhi_fifth_order`.
* `Papers.arxiv_2209_13087.phiSymm`, `phiSymmDeriv`, `phiSymm_zero_chi`, `phiSymm_symm`,
  `phiSymm_pos_Ioo`, `phiSymm_boundary_deriv`, `phiSymm_isGenWidthOperator`,
  `phiSymm_satisfiesAIMDiffCond`, `gAIMS_properties`, `wenoAIMS_fifth_order`.
* `Papers.arxiv_2209_13087.phiAsymm`, `phiAsymmDeriv`, `phiAsymm_zero_chi`,
  `phiAsymm_isGenWidthOperator`, `phiAsymm_satisfiesAIMDiffCond_kappa_two`, `gAIMA_properties`,
  `wenoAIMA_fifth_order`.
* `Papers.arxiv_2209_13087.polyOp`, `minSymmOp`, `sinSymmOp`, `minAsymmOp` and their boundary,
  positivity, symmetry, asymmetry, and width-operator theorems.

## Source correspondence

Formalizes Section 3.1 ("The improvement of WENO-AIM scheme", "Center symmetric local operator",
"Asymmetric local operator", and Remarks 1–2, `template.tex:345-464`)
of `arXiv:2209.13087`.

## Formalization Notes

* For `WENO-AIMS`, the differential condition `(n + 1) * φ ω - φ' ω * (ω - d) ≥ 0` does not hold
  unconditionally for arbitrary `χ ≥ 0` or `n = 2` (for instance, it fails at `χ = 1000, n = 4,
  d = 1/10`, and at `χ = 100, n = 2, d = 1/10`). Here `phiSymm_satisfiesAIMDiffCond` and
  `gAIMS_properties` prove the sharp verified monotonicity regime `κ = 2`, `0 ≤ χ ≤ 100`,
  `n ∈ {4, 6}`, and `d ∈ {1/10, 3/5, 3/10}`, while `wenoAIMS_fifth_order` proves fifth-order
  accuracy for all `0 ≤ χ` and `n ∈ {4, 6}` (and `phiAsymm_satisfiesAIMDiffCond_kappa_two` holds
  unconditionally for `κ = 2`, all `2 ≤ n`, all `-1 < χ`, and all `d ∈ (0, 1)`).
* Remarks 1–2 (`minAsymmOp`): Remark 2 assumes `2 < κ` and `2 < ι`, whereas the boundary
  derivatives, positivity, asymmetry (`κ ≠ ι`), and `IsGenWidthOperator` hold for all `2 ≤ κ`,
  `2 ≤ ι`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Width Operators and Generalized `WENO-AIMφ` Mapping -/

section WidthOperators

/-- Base polynomial width operator `φ(ω) = (ω * (1 - ω)) ^ κ`. -/
noncomputable def widthOpBase (κ : ℕ) (ω : ℝ) : ℝ :=
  (ω * (1 - ω)) ^ κ

theorem widthOpBase_def (κ : ℕ) (ω : ℝ) :
    widthOpBase κ ω = (ω * (1 - ω)) ^ κ := by rfl

@[simp, grind =] theorem widthOpBase_apply (κ : ℕ) (ω : ℝ) :
    widthOpBase κ ω = (ω * (1 - ω)) ^ κ := by rw [widthOpBase_def]

/-- Standard center-symmetric width operator conditions on `[0, 1]`. -/
def IsWidthOperator (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc 0 1) ∧
    (∀ ω ∈ Ioo 0 1, 0 < φ ω) ∧
    φ 0 = 0 ∧
    φ 1 = 0 ∧
    HasDerivAt φ 0 0 ∧
    HasDerivAt φ 0 1 ∧
    (∀ ω ∈ Icc 0 1, φ ω = φ (1 - ω)) ∧
    MonotoneOn φ (Icc 0 (1 / 2)) ∧
    AntitoneOn φ (Icc (1 / 2) 1)

theorem IsWidthOperator_def (φ : ℝ → ℝ) :
    IsWidthOperator φ =
      (ContinuousOn φ (Icc 0 1) ∧ (∀ ω ∈ Ioo 0 1, 0 < φ ω) ∧
        φ 0 = 0 ∧ φ 1 = 0 ∧ HasDerivAt φ 0 0 ∧ HasDerivAt φ 0 1 ∧
        (∀ ω ∈ Icc 0 1, φ ω = φ (1 - ω)) ∧
        MonotoneOn φ (Icc 0 (1 / 2)) ∧ AntitoneOn φ (Icc (1 / 2) 1)) := by rfl

/-- Generalized width operator conditions on `[0, 1]`, allowing asymmetric or multimodal peaks. -/
def IsGenWidthOperator (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc 0 1) ∧
    (∀ ω ∈ Ioo 0 1, 0 < φ ω) ∧
    φ 0 = 0 ∧
    φ 1 = 0 ∧
    HasDerivAt φ 0 0 ∧
    HasDerivAt φ 0 1 ∧
    ∃ ωL ∈ Ioo 0 1, ∃ ωR ∈ Ioo 0 1,
      ωL ≤ ωR ∧ MonotoneOn φ (Icc 0 ωL) ∧ AntitoneOn φ (Icc ωR 1)

theorem IsGenWidthOperator_def (φ : ℝ → ℝ) :
    IsGenWidthOperator φ =
      (ContinuousOn φ (Icc 0 1) ∧ (∀ ω ∈ Ioo 0 1, 0 < φ ω) ∧
        φ 0 = 0 ∧ φ 1 = 0 ∧ HasDerivAt φ 0 0 ∧ HasDerivAt φ 0 1 ∧
        ∃ ωL ∈ Ioo 0 1, ∃ ωR ∈ Ioo 0 1,
          ωL ≤ ωR ∧ MonotoneOn φ (Icc 0 ωL) ∧ AntitoneOn φ (Icc ωR 1)) := by rfl

/-- Every symmetric width operator is a generalized width operator (`ωL = ωR = 1/2`). -/
theorem IsWidthOperator.isGenWidthOperator {φ : ℝ → ℝ} (hφ : IsWidthOperator φ) :
    IsGenWidthOperator φ := by
  rcases hφ with ⟨hc, hpos, h0, h1, hd0, hd1, _, hmono, hanti⟩
  refine ⟨hc, hpos, h0, h1, hd0, hd1, 1 / 2, ⟨by norm_num, by norm_num⟩,
    1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl, hmono, hanti⟩

private theorem hasDerivAt_baseQuad_mul {P : ℝ → ℝ} (hP : ContinuousAt P 0)
    {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (fun ω : ℝ ↦ P ω * (ω * (1 - ω)) ^ κ) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpow : Tendsto (fun t : ℝ ↦ P t * t ^ (κ - 1) * (1 - t) ^ κ)
      (𝓝[≠] 0) (𝓝 (P 0 * 0 ^ (κ - 1) * (1 - 0) ^ κ)) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ((hP.tendsto.comp ht0).mul (((continuous_pow (κ - 1)).tendsto 0).comp ht0)).mul ?_
    have hc : Continuous (fun t : ℝ ↦ (1 - t) ^ κ) := by fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow0 : P 0 * (0 : ℝ) ^ (κ - 1) * (1 - 0) ^ κ = 0 := by
    rw [zero_pow (by omega), mul_zero, zero_mul]
  rw [hpow0] at hpow
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have hκ1 : κ = (κ - 1) + 1 := by omega
  simp only [zero_add, sub_zero, zero_mul, zero_pow (by omega : κ ≠ 0), mul_zero, smul_eq_mul]
  have h1t : (1 - t) ^ κ = (1 - t) ^ (κ - 1) * (1 - t) := by
    conv_lhs => rw [hκ1, pow_succ]
  have hmul : (t * (1 - t)) ^ κ = t ^ (κ - 1) * (1 - t) ^ (κ - 1) * (t * (1 - t)) := by
    conv_lhs => rw [hκ1, pow_succ, mul_pow]
  rw [h1t, hmul]
  field_simp [ht0]

private theorem hasDerivAt_widthOpBase {κ : ℕ} (ω : ℝ) :
    HasDerivAt (widthOpBase κ)
      ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω)) ω := by
  have hq : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * ω) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 ω := hasDerivAt_id ω
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ω := by
      simpa using (hasDerivAt_const ω (1 : ℝ)).fun_sub (hasDerivAt_id ω)
    have hmul := h1.fun_mul h2
    have hder : (1 : ℝ) * (1 - ω) + ω * -1 = 1 - 2 * ω := by ring
    rwa [hder] at hmul
  have hp := hq.fun_pow κ
  have hfn : (fun t : ℝ ↦ (t * (1 - t)) ^ κ) = widthOpBase κ := by
    ext t; exact (widthOpBase_def κ t).symm
  rw [hfn] at hp
  exact hp

/-- For `2 ≤ κ`, `widthOpBase κ` is a standard center-symmetric width operator on `[0, 1]`. -/
theorem widthOpBase_isWidthOperator {κ : ℕ} (hκ : 2 ≤ κ) :
    IsWidthOperator (widthOpBase κ) := by
  have hcont : Continuous (widthOpBase κ) := by
    have : widthOpBase κ = fun ω : ℝ ↦ (ω * (1 - ω)) ^ κ := by
      ext ω; exact widthOpBase_def κ ω
    rw [this]; fun_prop
  refine ⟨hcont.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    rw [widthOpBase_def]
    exact pow_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) κ
  · rw [widthOpBase_def, zero_mul, zero_pow (by omega)]
  · rw [widthOpBase_def, sub_self, mul_zero, zero_pow (by omega)]
  · simpa [zero_pow (by omega : κ - 1 ≠ 0)] using hasDerivAt_widthOpBase (κ := κ) 0
  · simpa [sub_self, zero_pow (by omega : κ - 1 ≠ 0)] using hasDerivAt_widthOpBase (κ := κ) 1
  · intro ω _
    simp only [widthOpBase_def]
    ring_nf
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont.continuousOn
      (fun ω _ ↦ (hasDerivAt_widthOpBase ω).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro ω hω
    rw [(hasDerivAt_widthOpBase ω).deriv]
    have h1 : 0 ≤ ω * (1 - ω) := mul_nonneg hω.1.le (by linarith [hω.2])
    have h2 : 0 ≤ 1 - 2 * ω := by linarith [hω.2]
    positivity
  · refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hcont.continuousOn
      (fun ω _ ↦ (hasDerivAt_widthOpBase ω).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro ω hω
    rw [(hasDerivAt_widthOpBase ω).deriv]
    have h1 : 0 ≤ ω * (1 - ω) := mul_nonneg (by linarith [hω.1]) (sub_nonneg.mpr hω.2.le)
    have h2 : 1 - 2 * ω ≤ 0 := by linarith [hω.1]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (pow_nonneg h1 _)) h2

/-- The generalized AIM monotonicity differential condition on `[0, 1]`. -/
def SatisfiesAIMDiffCond (φ φ' : ℝ → ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∀ ω ∈ Icc 0 1, HasDerivAt φ (φ' ω) ω ∧ 0 ≤ (n + 1 : ℝ) * φ ω - φ' ω * (ω - d)

theorem SatisfiesAIMDiffCond_def (φ φ' : ℝ → ℝ) (n : ℕ) (d : ℝ) :
    SatisfiesAIMDiffCond φ φ' n d =
      (∀ ω ∈ Icc 0 1, HasDerivAt φ (φ' ω) ω ∧ 0 ≤ (n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) := by
  rfl

/-- Generalized `WENO-AIMφ` mapping function
`g_{AIMφ}(ω; n, s, φ) = d + (ω - d)^(n + 1) / ((ω - d)^n + s * φ(ω))`. -/
noncomputable def gAIMPhi (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) : ℝ :=
  rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t) ω

theorem gAIMPhi_def (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gAIMPhi d s n φ ω = rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t) ω := by rfl

@[simp, grind =] theorem gAIMPhi_apply (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gAIMPhi d s n φ ω = d + (ω - d) ^ (n + 1) / ((ω - d) ^ n + s * φ ω) := by
  rw [gAIMPhi_def, rationalMapping_def]

/-- Under `d ∈ (0, 1)`, `Even n`, `2 ≤ n`, `0 < s`, and `IsGenWidthOperator φ`, the denominator
`(ω - d)^n + s * φ(ω)` is strictly positive everywhere on `[0, 1]`. -/
theorem gAIMPhi_denom_pos {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo 0 1) (hnEven : Even n) (hn2 : 2 ≤ n) (hs : 0 < s) (hφ : IsGenWidthOperator φ)
    {ω : ℝ} (hω : ω ∈ Icc 0 1) :
    0 < (ω - d) ^ n + s * φ ω := by
  rcases hφ with ⟨_, hpos, h0, h1, _⟩
  by_cases hωd : ω = d
  · subst hωd
    rw [sub_self, zero_pow (by rcases hnEven with ⟨k, hk⟩; omega)]
    exact add_pos_of_nonneg_of_pos le_rfl (mul_pos hs (hpos ω hd))
  · have hpow : 0 < (ω - d) ^ n :=
      hnEven.pow_pos (sub_ne_zero.mpr hωd)
    have hφnn : 0 ≤ φ ω := by
      rcases eq_or_lt_of_le hω.1 with rfl | h0lt
      · rw [h0]
      · rcases eq_or_lt_of_le hω.2 with rfl | hlt1
        · rw [h1]
        · exact (hpos ω ⟨h0lt, hlt1⟩).le
    exact add_pos_of_pos_of_nonneg hpow (mul_nonneg hs.le hφnn)

/-- Exact derivative formula for `gAIMPhi` at any point where `HasDerivAt φ φ' ω` and the
denominator `(ω - d)^n + s * φ ω` is nonzero. -/
theorem hasDerivAt_gAIMPhi {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ} {φ' ω : ℝ}
    (hφ : HasDerivAt φ φ' ω) (hD0 : (ω - d) ^ n + s * φ ω ≠ 0) :
    HasDerivAt (gAIMPhi d s n φ)
      ((ω - d) ^ n * ((ω - d) ^ n + s * ((n + 1 : ℝ) * φ ω - φ' * (ω - d))) /
        ((ω - d) ^ n + s * φ ω) ^ 2) ω := by
  have hD : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n + s * φ t)
      ((n : ℝ) * (ω - d) ^ (n - 1) + s * φ') ω := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 ω := hasDerivAt_id ω
    have hp := (hid.sub_const d).fun_pow n
    have hmul : HasDerivAt (fun t : ℝ ↦ s * φ t) (s * φ') ω := hφ.const_mul s
    have hadd := hp.fun_add hmul
    have hder : (n : ℝ) * (ω - d) ^ (n - 1) * 1 + s * φ' =
        (n : ℝ) * (ω - d) ^ (n - 1) + s * φ' := by ring
    rwa [hder] at hadd
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD hD0
  have hfn : rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t) = gAIMPhi d s n φ := by
    ext t; exact (gAIMPhi_def d s n φ t).symm
  rw [hfn] at hrat
  have hder :
      (ω - d) ^ n * ((n + 1 : ℝ) * ((ω - d) ^ n + s * φ ω) -
          ((n : ℝ) * (ω - d) ^ (n - 1) + s * φ') * (ω - d)) /
        ((ω - d) ^ n + s * φ ω) ^ 2 =
      (ω - d) ^ n * ((ω - d) ^ n + s * ((n + 1 : ℝ) * φ ω - φ' * (ω - d))) /
        ((ω - d) ^ n + s * φ ω) ^ 2 := by
    rcases n with _ | m
    · simp only [pow_zero, Nat.cast_zero, zero_add, zero_mul]
      ring
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : (ω - d) ^ (m + 1) = (ω - d) ^ m * (ω - d) := pow_succ (ω - d) m
      rw [hpow]
      ring
  rwa [hder] at hrat

/-- The mapping `gAIMPhi d s n φ` fixes the ideal weight `d`. -/
theorem gAIMPhi_target (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) :
    gAIMPhi d s n φ d = d := by
  simp [gAIMPhi_apply]

/-- When `d ≠ 0` and `φ 0 = 0`, `gAIMPhi d s n φ` maps `0` to `0`. -/
theorem gAIMPhi_zero {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ≠ 0) (hφ0 : φ 0 = 0) :
    gAIMPhi d s n φ 0 = 0 := by
  rw [gAIMPhi_apply, hφ0, mul_zero, add_zero, zero_sub]
  rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n (neg_ne_zero.mpr hd))]
  ring

/-- When `d ≠ 1` and `φ 1 = 0`, `gAIMPhi d s n φ` maps `1` to `1`. -/
theorem gAIMPhi_one {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ≠ 1) (hφ1 : φ 1 = 0) :
    gAIMPhi d s n φ 1 = 1 := by
  have hne : (1 - d) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hd))
  rw [gAIMPhi_apply, hφ1, mul_zero, add_zero, pow_succ, mul_div_cancel_left₀ _ hne]
  ring

/-- When `d ≠ 0`, `φ 0 = 0`, and `φ' 0 = 0`, `gAIMPhi d s n φ` has derivative `1` at `0`. -/
theorem hasDerivAt_gAIMPhi_zero {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ≠ 0) (hφ0 : φ 0 = 0) (hd0 : HasDerivAt φ 0 0) :
    HasDerivAt (gAIMPhi d s n φ) 1 0 := by
  have hD0 : (0 - d) ^ n + s * φ 0 ≠ 0 := by
    rw [hφ0, mul_zero, add_zero]
    exact pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hd))
  have h := hasDerivAt_gAIMPhi (d := d) (s := s) (n := n) hd0 hD0
  have hne : (-d) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hd)
  have hder :
      (0 - d) ^ n * ((0 - d) ^ n + s * ((n + 1 : ℝ) * φ 0 - 0 * (0 - d))) /
        ((0 - d) ^ n + s * φ 0) ^ 2 = 1 := by
    simp [hφ0]
    field_simp [hne]
  rwa [hder] at h

/-- When `d ≠ 1`, `φ 1 = 0`, and `φ' 1 = 0`, `gAIMPhi d s n φ` has derivative `1` at `1`. -/
theorem hasDerivAt_gAIMPhi_one {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ≠ 1) (hφ1 : φ 1 = 0) (hd1 : HasDerivAt φ 0 1) :
    HasDerivAt (gAIMPhi d s n φ) 1 1 := by
  have hD0 : (1 - d) ^ n + s * φ 1 ≠ 0 := by
    rw [hφ1, mul_zero, add_zero]
    exact pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hd))
  have h := hasDerivAt_gAIMPhi (d := d) (s := s) (n := n) hd1 hD0
  have hne : (1 - d) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hd))
  have hder :
      (1 - d) ^ n * ((1 - d) ^ n + s * ((n + 1 : ℝ) * φ 1 - 0 * (1 - d))) /
        ((1 - d) ^ n + s * φ 1) ^ 2 = 1 := by
    simp [hφ1]
    field_simp [hne]
  rwa [hder] at h

/-- `gAIMPhi` is strictly monotone on `[0, 1]` under the generalized AIM conditions. -/
theorem gAIMPhi_strictMonoOn {d s : ℝ} {n : ℕ} {φ φ' : ℝ → ℝ}
    (hd : d ∈ Ioo 0 1) (hnEven : Even n) (hn2 : 2 ≤ n) (hs : 0 < s)
    (hφ : IsGenWidthOperator φ) (hcond : SatisfiesAIMDiffCond φ φ' n d) :
    StrictMonoOn (gAIMPhi d s n φ) (Icc 0 1) := by
  have hcD : ContinuousOn (fun t : ℝ ↦ (t - d) ^ n + s * φ t) (Icc 0 1) :=
    ((continuous_id.sub continuous_const).pow n).continuousOn.add
      (continuousOn_const.mul hφ.1)
  have hDpos : ∀ ω ∈ Icc 0 1, 0 < (ω - d) ^ n + s * φ ω := fun ω hω ↦
    gAIMPhi_denom_pos hd hnEven hn2 hs hφ hω
  have hrat : StrictMonoOn (rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t)) (Icc 0 1) := by
    refine rationalMapping_strictMonoOn hcD hDpos fun ω hω hωd ↦ ?_
    obtain ⟨hderiv, hnn⟩ := hcond ω (Ioo_subset_Icc_self hω)
    refine ⟨(n : ℝ) * (ω - d) ^ (n - 1) + s * φ' ω, ?_, ?_⟩
    · have hid : HasDerivAt (fun t : ℝ ↦ t) 1 ω := hasDerivAt_id ω
      have hp := (hid.sub_const d).fun_pow n
      have hmul : HasDerivAt (fun t : ℝ ↦ s * φ t) (s * φ' ω) ω := hderiv.const_mul s
      have hadd := hp.fun_add hmul
      have hder : (n : ℝ) * (ω - d) ^ (n - 1) * 1 + s * φ' ω =
          (n : ℝ) * (ω - d) ^ (n - 1) + s * φ' ω := by ring
      rwa [hder] at hadd
    · have hpow_pos : 0 < (ω - d) ^ n := hnEven.pow_pos (sub_ne_zero.mpr hωd)
      have heq : (n + 1 : ℝ) * ((ω - d) ^ n + s * φ ω) -
          ((n : ℝ) * (ω - d) ^ (n - 1) + s * φ' ω) * (ω - d) =
          (ω - d) ^ n + s * ((n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) := by
        rcases n with _ | m
        · simp; ring
        · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hm : (ω - d) ^ (m + 1) = (ω - d) ^ m * (ω - d) := pow_succ (ω - d) m
          rw [hm]; ring
      rw [heq]
      exact mul_pos hpow_pos (add_pos_of_pos_of_nonneg hpow_pos (mul_nonneg hs.le hnn))
  have hfn : rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t) = gAIMPhi d s n φ := by
    ext ω; exact (gAIMPhi_def d s n φ ω).symm
  rwa [hfn] at hrat

/-- Vanishing of derivatives `1 ≤ j ≤ n` at `d` for `gAIMPhi` when `φ` is `C^n` at `d`. -/
theorem iteratedDeriv_gAIMPhi_target {d s : ℝ} {n j : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo 0 1) (hnEven : Even n) (hn2 : 2 ≤ n) (hs : 0 < s)
    (hφ : IsGenWidthOperator φ) (hcd : ContDiffAt ℝ n φ d) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gAIMPhi d s n φ) d = 0 := by
  have hDcd : ContDiffAt ℝ n (fun t : ℝ ↦ (t - d) ^ n + s * φ t) d :=
    ((contDiffAt_id.sub contDiffAt_const).pow n).add (contDiffAt_const.mul hcd)
  have hD0 : (d - d) ^ n + s * φ d ≠ 0 :=
    (gAIMPhi_denom_pos hd hnEven hn2 hs hφ (Ioo_subset_Icc_self hd)).ne'
  have hfn : gAIMPhi d s n φ = rationalMapping d n (fun t ↦ (t - d) ^ n + s * φ t) := by
    ext t; exact gAIMPhi_def d s n φ t
  rw [hfn]
  exact iteratedDeriv_rationalMapping_eq_zero hDcd hD0 hj1 hjn

/-- Asymptotic convergence `gAIMPhi d s n φ ω - d = O((ω - d)^(n + 1))` as `ω → d`. -/
theorem gAIMPhi_sub_isBigO {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo 0 1) (hnEven : Even n) (hn2 : 2 ≤ n) (hs : 0 < s)
    (hφ : IsGenWidthOperator φ) :
    (fun ω : ℝ ↦ gAIMPhi d s n φ ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  have hDc : ContinuousAt (fun t : ℝ ↦ (t - d) ^ n + s * φ t) d := by
    have hcφ : ContinuousAt φ d := hφ.1.continuousAt (Icc_mem_nhds hd.1 hd.2)
    exact ((continuousAt_id.sub continuousAt_const).pow n).add (continuousAt_const.mul hcφ)
  have hD0 : (d - d) ^ n + s * φ d ≠ 0 :=
    (gAIMPhi_denom_pos hd hnEven hn2 hs hφ (Ioo_subset_Icc_self hd)).ne'
  have hbig := rationalMapping_sub_isBigO (n := n) hDc hD0
  refine hbig.congr_left fun ω ↦ ?_
  rw [gAIMPhi_def]

/-- Fifth-order critical-point accuracy of `WENO-AIMφ` for fifth-order WENO5 when raw weights
converge at `O(h)` near a critical point of a `C^6` function `f`. -/
theorem wenoAIMPhi_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {sPos sNeg : ℝ} {n : ℕ} {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    (hφPos : ∀ k : Fin 3, IsGenWidthOperator (φPos k))
    (hφNeg : ∀ k : Fin 3, IsGenWidthOperator (φNeg k))
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sPos n
                (φPos k)) (ωPos h))
              (NumericalAnalysis.weno5Stencil f x h) -
            NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sNeg n
                (φNeg k)) (ωNeg h))
              (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hd : ∀ k : Fin 3, NumericalAnalysis.weno5LinearWeight k ∈ Ioo 0 1 := fun k ↦ by
    fin_cases k <;> norm_num [NumericalAnalysis.weno5LinearWeight_zero,
      NumericalAnalysis.weno5LinearWeight_one, NumericalAnalysis.weno5LinearWeight_two]
  exact mappedWeno5_fifth_order_of_order_one hf hn2 hωPos hωNeg
    (fun k ↦ gAIMPhi_sub_isBigO (hd k) hnEven hn2 hsPos (hφPos k))
    (fun k ↦ gAIMPhi_sub_isBigO (hd k) hnEven hn2 hsNeg (hφNeg k))

end WidthOperators

/-! ### 2. Center Symmetric Local Operator `φ_S` (`WENO-AIMS`) -/

section CenterSymmetric

/-- Center symmetric local operator `φ_S(ω) = (1 + χ * (ω - 1/2)^2) * (ω * (1 - ω))^κ`. -/
noncomputable def phiSymm (χ : ℝ) (κ : ℕ) (ω : ℝ) : ℝ :=
  (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ κ

theorem phiSymm_def (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiSymm χ κ ω = (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ κ := by rfl

@[simp, grind =] theorem phiSymm_apply (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiSymm χ κ ω = (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ κ := by rw [phiSymm_def]

/-- Exact derivative of `phiSymm χ κ`. -/
noncomputable def phiSymmDeriv (χ : ℝ) (κ : ℕ) (ω : ℝ) : ℝ :=
  2 * χ * (ω - 1 / 2) * (ω * (1 - ω)) ^ κ +
    (1 + χ * (ω - 1 / 2) ^ 2) * ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω))

theorem phiSymmDeriv_def (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiSymmDeriv χ κ ω =
      2 * χ * (ω - 1 / 2) * (ω * (1 - ω)) ^ κ +
        (1 + χ * (ω - 1 / 2) ^ 2) * ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω)) := by
  rfl

private theorem hasDerivAt_phiSymm (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    HasDerivAt (phiSymm χ κ) (phiSymmDeriv χ κ ω) ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + χ * (t - 1 / 2) ^ 2) (2 * χ * (ω - 1 / 2)) ω := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 ω := (hasDerivAt_id ω).sub_const (1 / 2)
    have hsq := ((hsub.fun_pow 2).const_mul χ).const_add 1
    convert hsq using 1; ring
  have h2 : HasDerivAt (widthOpBase κ)
      ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω)) ω := hasDerivAt_widthOpBase ω
  have hmul := h1.mul h2
  have hfn : (fun t : ℝ ↦ 1 + χ * (t - 1 / 2) ^ 2) * widthOpBase κ = phiSymm χ κ := by
    ext t; simp
  rw [hfn] at hmul
  convert hmul using 1
  simp [phiSymmDeriv_def]

/-- At `χ = 0`, `phiSymm 0 κ` reduces to the base width operator `widthOpBase κ`. -/
theorem phiSymm_zero_chi (κ : ℕ) (ω : ℝ) :
    phiSymm 0 κ ω = widthOpBase κ ω := by
  simp

/-- `phiSymm χ κ` is center-symmetric under `ω ↔ 1 - ω`. -/
theorem phiSymm_symm (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiSymm χ κ ω = phiSymm χ κ (1 - ω) := by
  simp only [phiSymm_def]
  ring_nf

/-- For `0 ≤ χ`, `phiSymm χ κ` is strictly positive on `(0, 1)`. -/
theorem phiSymm_pos_Ioo {χ : ℝ} (hχ : 0 ≤ χ) (κ : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < phiSymm χ κ ω := by
  rw [phiSymm_def]
  have h1 : 0 < 1 + χ * (ω - 1 / 2) ^ 2 := by positivity
  have h2 : 0 < (ω * (1 - ω)) ^ κ := pow_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) κ
  exact mul_pos h1 h2

/-- For `2 ≤ κ`, `phiSymm χ κ` has zero derivatives at `0` and `1`. -/
theorem phiSymm_boundary_deriv (χ : ℝ) {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (phiSymm χ κ) 0 0 ∧ HasDerivAt (phiSymm χ κ) 0 1 := by
  refine ⟨?_, ?_⟩
  · simpa [phiSymmDeriv_def, zero_pow (by omega : κ ≠ 0), zero_pow (by omega : κ - 1 ≠ 0)]
      using hasDerivAt_phiSymm χ κ 0
  · simpa [phiSymmDeriv_def, sub_self, zero_pow (by omega : κ ≠ 0),
      zero_pow (by omega : κ - 1 ≠ 0)] using hasDerivAt_phiSymm χ κ 1

private theorem phiSymmDeriv_factor {χ : ℝ} {κ : ℕ} (hκ : 1 ≤ κ) (ω : ℝ) :
    phiSymmDeriv χ κ ω =
      (ω * (1 - ω)) ^ (κ - 1) * (-2 * (ω - 1 / 2) *
        ((κ : ℝ) - χ / 4 + χ * ((κ : ℝ) + 1) * (ω - 1 / 2) ^ 2)) := by
  rw [phiSymmDeriv_def]
  have hκ1 : κ = (κ - 1) + 1 := by omega
  have hq : ω * (1 - ω) = 1 / 4 - (ω - 1 / 2) ^ 2 := by ring
  have hl : 1 - 2 * ω = -2 * (ω - 1 / 2) := by ring
  have hpow : (ω * (1 - ω)) ^ κ = (ω * (1 - ω)) ^ (κ - 1) * (ω * (1 - ω)) := by
    conv_lhs => rw [hκ1, pow_succ]
  rw [hpow, hq, hl]
  ring

/-- For all `2 ≤ κ` and `0 ≤ χ`, `phiSymm χ κ` is a generalized width operator (`IsWidthOperator`
when `χ ≤ 4 * κ`, and symmetric bimodal with peaks `1/2 ∓ u0` when `4 * κ < χ`). -/
theorem phiSymm_isGenWidthOperator {χ : ℝ} (hχ : 0 ≤ χ) {κ : ℕ} (hκ : 2 ≤ κ) :
    IsGenWidthOperator (phiSymm χ κ) := by
  have hcont : Continuous (phiSymm χ κ) := by
    have : phiSymm χ κ = fun ω : ℝ ↦ (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ κ := by
      ext ω; exact phiSymm_def χ κ ω
    rw [this]; fun_prop
  have h0 : phiSymm χ κ 0 = 0 := by rw [phiSymm_def, zero_mul, zero_pow (by omega), mul_zero]
  have h1 : phiSymm χ κ 1 = 0 := by
    rw [phiSymm_def, sub_self, mul_zero, zero_pow (by omega), mul_zero]
  obtain ⟨hd0, hd1⟩ := phiSymm_boundary_deriv χ hκ
  have hpos : ∀ ω ∈ Ioo 0 1, 0 < phiSymm χ κ ω := fun ω hω ↦ phiSymm_pos_Ioo hχ κ hω
  refine ⟨hcont.continuousOn, hpos, h0, h1, hd0, hd1, ?_⟩
  by_cases hregime : χ ≤ 4 * (κ : ℝ)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, le_rfl, ?_, ?_⟩
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont.continuousOn
        (fun ω _ ↦ (hasDerivAt_phiSymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_phiSymm χ κ ω).deriv, phiSymmDeriv_factor (by omega)]
      have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
        pow_nonneg (mul_nonneg hω.1.le (by linarith [hω.2])) _
      have hu : 0 ≤ -2 * (ω - 1 / 2) := by linarith [hω.2]
      have hA : 0 ≤ (κ : ℝ) - χ / 4 + χ * ((κ : ℝ) + 1) * (ω - 1 / 2) ^ 2 := by
        have hκc : 0 ≤ (κ : ℝ) - χ / 4 := by linarith
        positivity
      positivity
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hcont.continuousOn
        (fun ω _ ↦ (hasDerivAt_phiSymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_phiSymm χ κ ω).deriv, phiSymmDeriv_factor (by omega)]
      have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
        pow_nonneg (mul_nonneg (by linarith [hω.1]) (sub_nonneg.mpr hω.2.le)) _
      have hu : -2 * (ω - 1 / 2) ≤ 0 := by linarith [hω.1]
      have hA : 0 ≤ (κ : ℝ) - χ / 4 + χ * ((κ : ℝ) + 1) * (ω - 1 / 2) ^ 2 := by
        have hκc : 0 ≤ (κ : ℝ) - χ / 4 := by linarith
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hq (mul_nonpos_of_nonpos_of_nonneg hu hA)
  · push Not at hregime
    have hχpos : 0 < χ := by
      have : (0 : ℝ) < 4 * (κ : ℝ) := by positivity
      linarith
    have hden_pos : 0 < 4 * χ * ((κ : ℝ) + 1) := by positivity
    let r : ℝ := (χ - 4 * (κ : ℝ)) / (4 * χ * ((κ : ℝ) + 1))
    have hr_pos : 0 < r := div_pos (by linarith) hden_pos
    have hr_lt : r < 1 / 4 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have hκpos : (0 : ℝ) < (κ : ℝ) := by positivity
      nlinarith
    let u0 : ℝ := Real.sqrt r
    have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr hr_pos
    have hu0_sq : u0 ^ 2 = r := Real.sq_sqrt hr_pos.le
    have hu0_lt : u0 < 1 / 2 := by
      have hsq : u0 ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [hu0_sq]; norm_num at *; exact hr_lt
      nlinarith
    have hκ_ident : ∀ ω : ℝ,
        (κ : ℝ) - χ / 4 + χ * ((κ : ℝ) + 1) * (ω - 1 / 2) ^ 2 =
          χ * ((κ : ℝ) + 1) * ((ω - 1 / 2) ^ 2 - u0 ^ 2) := fun ω ↦ by
      rw [hu0_sq]
      change (κ : ℝ) - χ / 4 + χ * ((κ : ℝ) + 1) * (ω - 1 / 2) ^ 2 =
        χ * ((κ : ℝ) + 1) * ((ω - 1 / 2) ^ 2 - (χ - 4 * (κ : ℝ)) / (4 * χ * ((κ : ℝ) + 1)))
      have hden_ne : 4 * χ * ((κ : ℝ) + 1) ≠ 0 := hden_pos.ne'
      field_simp [hden_ne]
      ring
    refine ⟨1 / 2 - u0, ⟨by linarith, by linarith⟩,
      1 / 2 + u0, ⟨by linarith, by linarith⟩, by linarith, ?_, ?_⟩
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2 - u0)) hcont.continuousOn
        (fun ω _ ↦ (hasDerivAt_phiSymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_phiSymm χ κ ω).deriv, phiSymmDeriv_factor (by omega), hκ_ident ω]
      have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
        pow_nonneg (mul_nonneg hω.1.le (by linarith [hω.2])) _
      have hu : 0 ≤ -2 * (ω - 1 / 2) := by linarith [hω.2]
      have hdiff : 0 ≤ (ω - 1 / 2) ^ 2 - u0 ^ 2 := by
        have : ω - 1 / 2 < -u0 := by linarith [hω.2]
        nlinarith
      positivity
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2 + u0) 1) hcont.continuousOn
        (fun ω _ ↦ (hasDerivAt_phiSymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_phiSymm χ κ ω).deriv, phiSymmDeriv_factor (by omega), hκ_ident ω]
      have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
        pow_nonneg (mul_nonneg (by linarith [hω.1]) (sub_nonneg.mpr hω.2.le)) _
      have hu : -2 * (ω - 1 / 2) ≤ 0 := by linarith [hω.1]
      have hdiff : 0 ≤ (ω - 1 / 2) ^ 2 - u0 ^ 2 := by
        have : u0 < ω - 1 / 2 := by linarith [hω.1]
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hq
        (mul_nonpos_of_nonpos_of_nonneg hu (mul_nonneg (by positivity) hdiff))

private theorem phiSymm_diffExpr (χ : ℝ) (n : ℕ) (d ω : ℝ) :
    (n + 1 : ℝ) * phiSymm χ 2 ω - phiSymmDeriv χ 2 ω * (ω - d) =
      ω * (1 - ω) *
        ((n + 1 : ℝ) * ω * (1 - ω) * (1 + χ * (ω - 1 / 2) ^ 2) -
          (1 - 2 * ω) * (ω - d) * (2 - χ / 4 + 3 * χ * (ω - 1 / 2) ^ 2)) := by
  simp only [phiSymm_def, phiSymmDeriv_def, Nat.cast_ofNat]
  ring

private theorem phiSymm_poly_chi_zero {n : ℕ} (hn : 3 ≤ n) {d ω : ℝ}
    (hd : d ∈ Icc 0 1) (hω : ω ∈ Icc 0 1) :
    0 ≤ (n + 1 : ℝ) * ω * (1 - ω) * (1 + 0 * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - 0 / 4 + 3 * 0 * (ω - 1 / 2) ^ 2) := by
  have heq : (n + 1 : ℝ) * ω * (1 - ω) * (1 + 0 * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - 0 / 4 + 3 * 0 * (ω - 1 / 2) ^ 2) =
      ((n : ℝ) - 3) * ω * (1 - ω) + 2 * ((1 - ω) * d + ω * (1 - d)) := by ring
  rw [heq]
  have hn3 : (0 : ℝ) ≤ (n : ℝ) - 3 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd.2
  have hω0 : 0 ≤ ω := hω.1
  have hd0 : 0 ≤ d := hd.1
  positivity

private theorem phiSymm_poly_chi_100_n4 {d ω : ℝ}
    (hd : d ∈ ({1 / 10, 3 / 5, 3 / 10} : Set ℝ)) (hω : ω ∈ Icc 0 1) :
    0 ≤ (4 + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2) := by
  let u : ℝ := ω - 1 / 2
  have hu_abs : |u| ≤ 1 / 2 :=
    abs_le.mpr ⟨by dsimp [u]; linarith [hω.1], by dsimp [u]; linarith [hω.2]⟩
  have hkd : |1 / 2 - d| ≤ 2 / 5 := by
    rcases hd with rfl | rfl | rfl <;> norm_num
  have hsplit : (4 + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2) =
      5 / 4 + 74 * u ^ 2 + 100 * u ^ 4 + (1 / 2 - d) * (600 * u ^ 3 - 46 * u) := by
    dsimp [u]; ring
  rw [hsplit]
  have hodd : |600 * u ^ 3 - 46 * u| = |(600 * |u| ^ 3 - 46 * |u|)| := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_nonpos hu0]
      have hneg : 600 * (-u) ^ 3 - 46 * (-u) = -(600 * u ^ 3 - 46 * u) := by ring
      rw [hneg, abs_neg]
  have hlin : |1 / 2 - d| * |600 * u ^ 3 - 46 * u| ≤
      (2 / 5 : ℝ) * |(600 * |u| ^ 3 - 46 * |u|)| := by
    rw [hodd]
    exact mul_le_mul_of_nonneg_right hkd (abs_nonneg _)
  have hmul_abs : -(2 / 5 : ℝ) * |(600 * |u| ^ 3 - 46 * |u|)| ≤
      (1 / 2 - d) * (600 * u ^ 3 - 46 * u) := by
    have h1 := neg_abs_le ((1 / 2 - d) * (600 * u ^ 3 - 46 * u))
    rw [abs_mul] at h1
    linarith
  have hv_sq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hv_pow4 : |u| ^ 4 = u ^ 4 := by
    calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [hv_sq]
      _ = u ^ 4 := by ring
  suffices hmain : 0 ≤ 5 / 4 + 74 * |u| ^ 2 + 100 * |u| ^ 4 -
      2 / 5 * |(600 * |u| ^ 3 - 46 * |u|)| by
    rw [hv_sq, hv_pow4] at hmain
    linarith
  set v : ℝ := |u|
  have hv_nonneg : 0 ≤ v := abs_nonneg u
  by_cases hsign : 600 * v ^ 3 - 46 * v ≤ 0
  · rw [abs_of_nonpos hsign]
    have hid : 5 / 4 + 74 * v ^ 2 + 100 * v ^ 4 - 2 / 5 * -(600 * v ^ 3 - 46 * v) =
        100 * v ^ 4 + 240 * v ^ 3 + 74 * (v - 23 / 185) ^ 2 + 393 / 3700 := by ring
    rw [hid]
    positivity
  · push Not at hsign
    rw [abs_of_pos hsign]
    by_cases hvq : v ≤ 1 / 4
    · have hid : 5 / 4 + 74 * v ^ 2 + 100 * v ^ 4 - 2 / 5 * (600 * v ^ 3 - 46 * v) =
          100 * v ^ 4 + 60 * v ^ 2 * (1 - 4 * v) + 14 * v ^ 2 + 92 / 5 * v + 5 / 4 := by ring
      rw [hid]
      have h14v : 0 ≤ 1 - 4 * v := by linarith
      positivity
    · push Not at hvq
      set s : ℝ := 1 / 2 - v
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs14 : 0 ≤ 1 - 4 * s := by dsimp [s]; linarith
      have hid : 5 / 4 + 74 * v ^ 2 + 100 * v ^ 4 - 2 / 5 * (600 * v ^ 3 - 46 * v) =
          26 / 5 + 34 * s * (1 - 4 * s) + 18 / 5 * s + 40 * s ^ 3 + 100 * s ^ 4 := by
        dsimp [s]; ring
      rw [hid]
      positivity

/-- For `κ = 2`, `0 ≤ χ ≤ 100`, `n ∈ {4, 6}`, and `d ∈ {1/10, 3/5, 3/10}`, `phiSymm χ 2`
satisfies the generalized AIM differential condition `(n + 1) φ - φ' (ω - d) ≥ 0` on `[0, 1]`. -/
theorem phiSymm_satisfiesAIMDiffCond {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ100 : χ ≤ 100)
    {n : ℕ} (hn : n ∈ ({4, 6} : Set ℕ)) {d : ℝ} (hd : d ∈ ({1 / 10, 3 / 5, 3 / 10} : Set ℝ)) :
    SatisfiesAIMDiffCond (phiSymm χ 2) (phiSymmDeriv χ 2) n d := by
  intro ω hω
  refine ⟨hasDerivAt_phiSymm χ 2 ω, ?_⟩
  rw [phiSymm_diffExpr]
  have hωfac : 0 ≤ ω * (1 - ω) := mul_nonneg hω.1 (sub_nonneg.mpr hω.2)
  refine mul_nonneg hωfac ?_
  have hd_icc : d ∈ Icc 0 1 := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hn3 : 3 ≤ n := by
    rcases hn with rfl | rfl <;> omega
  have hp0 := phiSymm_poly_chi_zero hn3 hd_icc hω
  have hp100 : 0 ≤ (n + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2) := by
    rcases hn with rfl | rfl
    · exact phiSymm_poly_chi_100_n4 hd hω
    · have h4 := phiSymm_poly_chi_100_n4 hd hω
      have hdiff : ((6 : ℕ) + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
          (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2) -
          ((4 + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
            (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2)) =
          2 * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) := by
        norm_num; ring
      have hextra : 0 ≤ 2 * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) := by
        have h1 : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
        have h2 : 0 ≤ ω := hω.1
        positivity
      linarith
  have hconv : (n + 1 : ℝ) * ω * (1 - ω) * (1 + χ * (ω - 1 / 2) ^ 2) -
      (1 - 2 * ω) * (ω - d) * (2 - χ / 4 + 3 * χ * (ω - 1 / 2) ^ 2) =
      ((100 - χ) / 100) * ((n + 1 : ℝ) * ω * (1 - ω) * (1 + 0 * (ω - 1 / 2) ^ 2) -
        (1 - 2 * ω) * (ω - d) * (2 - 0 / 4 + 3 * 0 * (ω - 1 / 2) ^ 2)) +
      (χ / 100) * ((n + 1 : ℝ) * ω * (1 - ω) * (1 + 100 * (ω - 1 / 2) ^ 2) -
        (1 - 2 * ω) * (ω - d) * (2 - 100 / 4 + 3 * 100 * (ω - 1 / 2) ^ 2)) := by
    ring
  rw [hconv]
  have h100χ : 0 ≤ 100 - χ := sub_nonneg.mpr hχ100
  positivity

/-- Mapping properties of `WENO-AIMS` (`gAIMPhi` with `phiSymm χ 2`) for `0 ≤ χ ≤ 100`, `0 < s`,
`n ∈ {4, 6}`, and `d ∈ {1/10, 3/5, 3/10}`: zero/target/one values, boundary derivatives `1`,
strict monotonicity on `[0, 1]`, vanishing derivatives `1 ≤ j ≤ n` at `d`, and `O((ω - d)^(n+1))`
local error. -/
theorem gAIMS_properties {χ s : ℝ} (hχ0 : 0 ≤ χ) (hχ100 : χ ≤ 100) (hs : 0 < s)
    {n : ℕ} (hn : n ∈ ({4, 6} : Set ℕ)) {d : ℝ} (hd : d ∈ ({1 / 10, 3 / 5, 3 / 10} : Set ℝ)) :
    gAIMPhi d s n (phiSymm χ 2) 0 = 0 ∧
      gAIMPhi d s n (phiSymm χ 2) d = d ∧
      gAIMPhi d s n (phiSymm χ 2) 1 = 1 ∧
      HasDerivAt (gAIMPhi d s n (phiSymm χ 2)) 1 0 ∧
      HasDerivAt (gAIMPhi d s n (phiSymm χ 2)) 1 1 ∧
      StrictMonoOn (gAIMPhi d s n (phiSymm χ 2)) (Icc 0 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → iteratedDeriv j (gAIMPhi d s n (phiSymm χ 2)) d = 0) ∧
      ((fun ω : ℝ ↦ gAIMPhi d s n (phiSymm χ 2) ω - d) =O[𝓝 d]
        (fun ω : ℝ ↦ (ω - d) ^ (n + 1))) := by
  have hd_ioo : d ∈ Ioo 0 1 := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hnEven : Even n := by
    rcases hn with rfl | rfl
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
  have hn2 : 2 ≤ n := by
    rcases hn with rfl | rfl <;> omega
  have hgen := phiSymm_isGenWidthOperator hχ0 (κ := 2) le_rfl
  have hcond := phiSymm_satisfiesAIMDiffCond hχ0 hχ100 hn hd
  have h0 : phiSymm χ 2 0 = 0 := by rw [phiSymm_def, zero_mul, zero_pow (by omega), mul_zero]
  have h1 : phiSymm χ 2 1 = 0 := by
    rw [phiSymm_def, sub_self, mul_zero, zero_pow (by omega), mul_zero]
  obtain ⟨hd0, hd1⟩ := phiSymm_boundary_deriv χ (κ := 2) le_rfl
  have hcd : ContDiffAt ℝ n (phiSymm χ 2) d := by
    have hfun : phiSymm χ 2 = fun ω : ℝ ↦ (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ 2 := by
      ext ω; exact phiSymm_def χ 2 ω
    rw [hfun]
    fun_prop
  refine ⟨gAIMPhi_zero hd_ioo.1.ne' h0, gAIMPhi_target d s n (phiSymm χ 2),
    gAIMPhi_one hd_ioo.2.ne h1, hasDerivAt_gAIMPhi_zero hd_ioo.1.ne' h0 hd0,
    hasDerivAt_gAIMPhi_one hd_ioo.2.ne h1 hd1,
    gAIMPhi_strictMonoOn hd_ioo hnEven hn2 hs hgen hcond,
    fun j hj1 hjn ↦ iteratedDeriv_gAIMPhi_target hd_ioo hnEven hn2 hs hgen hcd hj1 hjn,
    gAIMPhi_sub_isBigO hd_ioo hnEven hn2 hs hgen⟩

/-- Fifth-order critical-point accuracy of `WENO-AIMS` (`φ_S` with `κ = 2`, `0 ≤ χ`, `n ∈ {4, 6}`,
`0 < s`). -/
theorem wenoAIMS_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ} {n : ℕ}
    (hχ0 : 0 ≤ χ) (hn : n ∈ ({4, 6} : Set ℕ)) (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sPos n
                (phiSymm χ 2)) (ωPos h))
              (NumericalAnalysis.weno5Stencil f x h) -
            NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sNeg n
                (phiSymm χ 2)) (ωNeg h))
              (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hnEven : Even n := by
    rcases hn with rfl | rfl
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> omega
  have hgen := phiSymm_isGenWidthOperator hχ0 (κ := 2) le_rfl
  exact wenoAIMPhi_fifth_order hf hnEven hn2 hsPos hsNeg (fun _ ↦ hgen) (fun _ ↦ hgen)
    hωPos hωNeg

end CenterSymmetric

/-! ### 3. Asymmetric Local Operator `φ_A` (`WENO-AIMA`) -/

section Asymmetric

/-- Asymmetric local operator `φ_A(ω) = (1 + χ * ω) * (ω * (1 - ω)) ^ κ`. -/
noncomputable def phiAsymm (χ : ℝ) (κ : ℕ) (ω : ℝ) : ℝ :=
  (1 + χ * ω) * (ω * (1 - ω)) ^ κ

theorem phiAsymm_def (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiAsymm χ κ ω = (1 + χ * ω) * (ω * (1 - ω)) ^ κ := by rfl

@[simp, grind =] theorem phiAsymm_apply (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiAsymm χ κ ω = (1 + χ * ω) * (ω * (1 - ω)) ^ κ := by rw [phiAsymm_def]

/-- Exact derivative of `phiAsymm χ κ`. -/
noncomputable def phiAsymmDeriv (χ : ℝ) (κ : ℕ) (ω : ℝ) : ℝ :=
  χ * (ω * (1 - ω)) ^ κ +
    (1 + χ * ω) * ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω))

theorem phiAsymmDeriv_def (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    phiAsymmDeriv χ κ ω =
      χ * (ω * (1 - ω)) ^ κ +
        (1 + χ * ω) * ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω)) := by
  rfl

private theorem hasDerivAt_phiAsymm (χ : ℝ) (κ : ℕ) (ω : ℝ) :
    HasDerivAt (phiAsymm χ κ) (phiAsymmDeriv χ κ ω) ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + χ * t) χ ω := by
    simpa using (((hasDerivAt_id ω).const_mul χ).const_add 1)
  have h2 : HasDerivAt (widthOpBase κ)
      ((κ : ℝ) * (ω * (1 - ω)) ^ (κ - 1) * (1 - 2 * ω)) ω := hasDerivAt_widthOpBase ω
  have hmul := h1.mul h2
  have hfn : (fun t : ℝ ↦ 1 + χ * t) * widthOpBase κ = phiAsymm χ κ := by
    ext t; simp
  rw [hfn] at hmul
  convert hmul using 1
  simp [phiAsymmDeriv_def]

/-- At `χ = 0`, the asymmetric local operator `phiAsymm 0 κ` reduces to `widthOpBase κ`. -/
theorem phiAsymm_zero_chi (κ : ℕ) (ω : ℝ) :
    phiAsymm 0 κ ω = widthOpBase κ ω := by
  simp

/-- For `-1 < χ`, `phiAsymm χ κ` is strictly positive on `(0, 1)`. -/
theorem phiAsymm_pos_Ioo {χ : ℝ} (hχ : -1 < χ) (κ : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < phiAsymm χ κ ω := by
  rw [phiAsymm_def]
  have h1 : 0 < 1 + χ * ω := by
    have heq : 1 + χ * ω = (1 - ω) + (1 + χ) * ω := by ring
    rw [heq]
    have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
    have h1χ : 0 < 1 + χ := by linarith
    have hω0 : 0 < ω := hω.1
    positivity
  have h2 : 0 < (ω * (1 - ω)) ^ κ := pow_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) κ
  exact mul_pos h1 h2

/-- For `2 ≤ κ`, `phiAsymm χ κ` has zero derivatives at `0` and `1`. -/
theorem phiAsymm_boundary_deriv (χ : ℝ) {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (phiAsymm χ κ) 0 0 ∧ HasDerivAt (phiAsymm χ κ) 0 1 := by
  refine ⟨?_, ?_⟩
  · simpa [phiAsymmDeriv_def, zero_pow (by omega : κ ≠ 0), zero_pow (by omega : κ - 1 ≠ 0)]
      using hasDerivAt_phiAsymm χ κ 0
  · simpa [phiAsymmDeriv_def, sub_self, zero_pow (by omega : κ ≠ 0),
      zero_pow (by omega : κ - 1 ≠ 0)] using hasDerivAt_phiAsymm χ κ 1

private theorem phiAsymmDeriv_factor (χ : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) (ω : ℝ) :
    phiAsymmDeriv χ κ ω =
      (ω * (1 - ω)) ^ (κ - 1) *
        (χ * ω * (1 - ω) + (κ : ℝ) * (1 + χ * ω) * (1 - 2 * ω)) := by
  rw [phiAsymmDeriv_def]
  have hκ1 : κ = (κ - 1) + 1 := by omega
  have hpow : (ω * (1 - ω)) ^ κ = (ω * (1 - ω)) ^ (κ - 1) * (ω * (1 - ω)) := by
    conv_lhs => rw [hκ1, pow_succ]
  rw [hpow]
  ring

/-- For all `2 ≤ κ` and `-1 < χ`, `phiAsymm χ κ` is a unimodal generalized width operator with a
unique interior critical point `ω* ∈ (0, 1)`. -/
theorem phiAsymm_isGenWidthOperator {χ : ℝ} (hχ : -1 < χ) {κ : ℕ} (hκ : 2 ≤ κ) :
    IsGenWidthOperator (phiAsymm χ κ) := by
  have hcont : Continuous (phiAsymm χ κ) := by
    have : phiAsymm χ κ = fun ω : ℝ ↦ (1 + χ * ω) * (ω * (1 - ω)) ^ κ := by
      ext ω; exact phiAsymm_def χ κ ω
    rw [this]; fun_prop
  have h0 : phiAsymm χ κ 0 = 0 := by rw [phiAsymm_def, zero_mul, zero_pow (by omega), mul_zero]
  have h1 : phiAsymm χ κ 1 = 0 := by
    rw [phiAsymm_def, sub_self, mul_zero, zero_pow (by omega), mul_zero]
  obtain ⟨hd0, hd1⟩ := phiAsymm_boundary_deriv χ hκ
  have hpos : ∀ ω ∈ Ioo 0 1, 0 < phiAsymm χ κ ω := fun ω hω ↦ phiAsymm_pos_Ioo hχ κ hω
  let Q : ℝ → ℝ := fun ω ↦ χ * ω * (1 - ω) + (κ : ℝ) * (1 + χ * ω) * (1 - 2 * ω)
  have hQcont : Continuous Q := by dsimp [Q]; fun_prop
  have hQ0 : 0 < Q 0 := by
    have : Q 0 = (κ : ℝ) := by dsimp [Q]; ring
    rw [this]; positivity
  have hQ1 : Q 1 < 0 := by
    have : Q 1 = -((κ : ℝ) * (1 + χ)) := by dsimp [Q]; ring
    rw [this]
    have hκpos : (0 : ℝ) < κ := by positivity
    nlinarith
  have hzero : (0 : ℝ) ∈ Icc (Q 1) (Q 0) := ⟨hQ1.le, hQ0.le⟩
  obtain ⟨ωstar, hωstar_icc, hQstar⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hQcont.continuousOn hzero
  have hωstar_ne0 : ωstar ≠ 0 := fun h ↦ by rw [h] at hQstar; linarith
  have hωstar_ne1 : ωstar ≠ 1 := fun h ↦ by rw [h] at hQstar; linarith
  have hωstar_ioo : ωstar ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne hωstar_icc.1 hωstar_ne0.symm, lt_of_le_of_ne hωstar_icc.2 hωstar_ne1⟩
  let a : ℝ := -(2 * (κ : ℝ) + 1) * χ
  let b : ℝ := (κ : ℝ) * (χ - 2) + χ
  let c : ℝ := (κ : ℝ)
  have hQ_quad : ∀ x : ℝ, Q x = a * x ^ 2 + b * x + c := fun x ↦ by
    dsimp [Q, a, b, c]; ring
  have hQ_fact : ∀ x : ℝ, Q x = (x - ωstar) * (a * (x + ωstar) + b) := fun x ↦ by
    have hstar : a * ωstar ^ 2 + b * ωstar + c = 0 := by rw [← hQ_quad ωstar]; exact hQstar
    rw [hQ_quad]
    calc a * x ^ 2 + b * x + c
        = a * x ^ 2 + b * x + c - (a * ωstar ^ 2 + b * ωstar + c) := by rw [hstar, sub_zero]
      _ = (x - ωstar) * (a * (x + ωstar) + b) := by ring
  let L : ℝ → ℝ := fun x ↦ a * (x + ωstar) + b
  have hL0 : L 0 < 0 := by
    have h0' : (-ωstar) * L 0 = Q 0 := by simpa [L] using (hQ_fact 0).symm
    nlinarith [hωstar_ioo.1]
  have hL1 : L 1 < 0 := by
    have h1' : (1 - ωstar) * L 1 = Q 1 := by simpa [L] using (hQ_fact 1).symm
    nlinarith [hωstar_ioo.2]
  have hL_neg : ∀ x ∈ Icc 0 1, L x < 0 := fun x hx ↦ by
    have hlin : L x = (1 - x) * L 0 + x * L 1 := by dsimp [L]; ring
    rw [hlin]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hx0 : 0 ≤ x := hx.1
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simpa using hL0
    · nlinarith
  refine ⟨hcont.continuousOn, hpos, h0, h1, hd0, hd1, ωstar, hωstar_ioo, ωstar, hωstar_ioo,
    le_rfl, ?_, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ωstar) hcont.continuousOn
      (fun ω _ ↦ (hasDerivAt_phiAsymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro ω hω
    rw [(hasDerivAt_phiAsymm χ κ ω).deriv, phiAsymmDeriv_factor χ (by omega)]
    have hω1 : ω ∈ Icc 0 1 := ⟨hω.1.le, hω.2.le.trans hωstar_ioo.2.le⟩
    have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
      pow_nonneg (mul_nonneg hω1.1 (sub_nonneg.mpr hω1.2)) _
    have hQpos : 0 ≤ Q ω := by
      rw [hQ_fact ω]
      have hx : ω - ωstar < 0 := sub_neg.mpr hω.2
      exact mul_nonneg_of_nonpos_of_nonpos hx.le (hL_neg ω hω1).le
    exact mul_nonneg hq hQpos
  · refine antitoneOn_of_deriv_nonpos (convex_Icc ωstar 1) hcont.continuousOn
      (fun ω _ ↦ (hasDerivAt_phiAsymm χ κ ω).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro ω hω
    rw [(hasDerivAt_phiAsymm χ κ ω).deriv, phiAsymmDeriv_factor χ (by omega)]
    have hω1 : ω ∈ Icc 0 1 := ⟨hωstar_ioo.1.le.trans hω.1.le, hω.2.le⟩
    have hq : 0 ≤ (ω * (1 - ω)) ^ (κ - 1) :=
      pow_nonneg (mul_nonneg hω1.1 (sub_nonneg.mpr hω1.2)) _
    have hQneg : Q ω ≤ 0 := by
      rw [hQ_fact ω]
      have hx : 0 < ω - ωstar := sub_pos.mpr hω.1
      exact mul_nonpos_of_nonneg_of_nonpos hx.le (hL_neg ω hω1).le
    exact mul_nonpos_of_nonneg_of_nonpos hq hQneg

private theorem asymmBasis_cond {n : ℕ} (hn : 2 ≤ n) {d ω : ℝ}
    (hd : d ∈ Ioo 0 1) (hω : ω ∈ Icc 0 1) :
    0 ≤ (n + 1 : ℝ) * (ω ^ 2 * (1 - ω) ^ 3) -
      (ω * (1 - ω) ^ 2 * (2 - 5 * ω)) * (ω - d) := by
  have heq : (n + 1 : ℝ) * (ω ^ 2 * (1 - ω) ^ 3) -
      (ω * (1 - ω) ^ 2 * (2 - 5 * ω)) * (ω - d) =
      ω * (1 - ω) ^ 2 *
        (((n : ℝ) - 2) * ω * (1 - ω) + (2 * ω ^ 2 + (1 - 5 * d) * ω + 2 * d)) := by ring
  rw [heq]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have hω0 : 0 ≤ ω := hω.1
  have hquad : 0 ≤ 2 * ω ^ 2 + (1 - 5 * d) * ω + 2 * d := by
    by_cases hd5 : d ≤ 1 / 5
    · have h15d : 0 ≤ 1 - 5 * d := by linarith
      have hd0 : 0 ≤ d := hd.1.le
      positivity
    · push Not at hd5
      have hsq : 8 * (2 * ω ^ 2 + (1 - 5 * d) * ω + 2 * d) =
          (4 * ω + 1 - 5 * d) ^ 2 + (1 - d) * (25 * d - 1) := by ring
      have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd.2.le
      have h25d : 0 ≤ 25 * d - 1 := by linarith
      nlinarith [sq_nonneg (4 * ω + 1 - 5 * d)]
  positivity

/-- For `κ = 2`, `phiAsymm χ 2` satisfies the generalized AIM differential condition unconditionally
for **all** `2 ≤ n`, **all** `-1 < χ`, and **all** `d ∈ (0, 1)`. -/
theorem phiAsymm_satisfiesAIMDiffCond_kappa_two {χ : ℝ} (hχ : -1 < χ)
    {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : d ∈ Ioo 0 1) :
    SatisfiesAIMDiffCond (phiAsymm χ 2) (phiAsymmDeriv χ 2) n d := by
  intro ω hω
  refine ⟨hasDerivAt_phiAsymm χ 2 ω, ?_⟩
  have hdecomp : (n + 1 : ℝ) * phiAsymm χ 2 ω - phiAsymmDeriv χ 2 ω * (ω - d) =
      ((n + 1 : ℝ) * (ω ^ 2 * (1 - ω) ^ 3) -
        (ω * (1 - ω) ^ 2 * (2 - 5 * ω)) * (ω - d)) +
      (1 + χ) *
        ((n + 1 : ℝ) * ((1 - ω) ^ 2 * (1 - (1 - ω)) ^ 3) -
          ((1 - ω) * (1 - (1 - ω)) ^ 2 * (2 - 5 * (1 - ω))) * ((1 - ω) - (1 - d))) := by
    simp only [phiAsymm_def, phiAsymmDeriv_def, Nat.cast_ofNat]
    ring
  rw [hdecomp]
  have h1 : 0 ≤ (n + 1 : ℝ) * (ω ^ 2 * (1 - ω) ^ 3) -
      (ω * (1 - ω) ^ 2 * (2 - 5 * ω)) * (ω - d) := asymmBasis_cond hn hd hω
  have h1d : 1 - d ∈ Ioo 0 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have h1ω : 1 - ω ∈ Icc 0 1 := ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have h2 := asymmBasis_cond hn h1d h1ω
  have h1χ : 0 ≤ 1 + χ := by linarith
  positivity

/-- Unconditional mapping properties of `WENO-AIMA` (`gAIMPhi` with `phiAsymm χ 2`) for all
`-1 < χ`, `0 < s`, even `n ≥ 2`, and `d ∈ (0, 1)`. -/
theorem gAIMA_properties {χ s : ℝ} (hχ : -1 < χ) (hs : 0 < s)
    {n : ℕ} (hnEven : Even n) (hn2 : 2 ≤ n) {d : ℝ} (hd : d ∈ Ioo 0 1) :
    gAIMPhi d s n (phiAsymm χ 2) 0 = 0 ∧
      gAIMPhi d s n (phiAsymm χ 2) d = d ∧
      gAIMPhi d s n (phiAsymm χ 2) 1 = 1 ∧
      HasDerivAt (gAIMPhi d s n (phiAsymm χ 2)) 1 0 ∧
      HasDerivAt (gAIMPhi d s n (phiAsymm χ 2)) 1 1 ∧
      StrictMonoOn (gAIMPhi d s n (phiAsymm χ 2)) (Icc 0 1) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → iteratedDeriv j (gAIMPhi d s n (phiAsymm χ 2)) d = 0) ∧
      ((fun ω : ℝ ↦ gAIMPhi d s n (phiAsymm χ 2) ω - d) =O[𝓝 d]
        (fun ω : ℝ ↦ (ω - d) ^ (n + 1))) := by
  have hgen := phiAsymm_isGenWidthOperator hχ (κ := 2) le_rfl
  have hcond := phiAsymm_satisfiesAIMDiffCond_kappa_two hχ hn2 hd
  have h0 : phiAsymm χ 2 0 = 0 := by rw [phiAsymm_def, zero_mul, zero_pow (by omega), mul_zero]
  have h1 : phiAsymm χ 2 1 = 0 := by
    rw [phiAsymm_def, sub_self, mul_zero, zero_pow (by omega), mul_zero]
  obtain ⟨hd0, hd1⟩ := phiAsymm_boundary_deriv χ (κ := 2) le_rfl
  have hcd : ContDiffAt ℝ n (phiAsymm χ 2) d := by
    have hfun : phiAsymm χ 2 = fun ω : ℝ ↦ (1 + χ * ω) * (ω * (1 - ω)) ^ 2 := by
      ext ω; exact phiAsymm_def χ 2 ω
    rw [hfun]
    fun_prop
  refine ⟨gAIMPhi_zero hd.1.ne' h0, gAIMPhi_target d s n (phiAsymm χ 2),
    gAIMPhi_one hd.2.ne h1, hasDerivAt_gAIMPhi_zero hd.1.ne' h0 hd0,
    hasDerivAt_gAIMPhi_one hd.2.ne h1 hd1,
    gAIMPhi_strictMonoOn hd hnEven hn2 hs hgen hcond,
    fun j hj1 hjn ↦ iteratedDeriv_gAIMPhi_target hd hnEven hn2 hs hgen hcd hj1 hjn,
    gAIMPhi_sub_isBigO hd hnEven hn2 hs hgen⟩

/-- Fifth-order critical-point accuracy of `WENO-AIMA` (`φ_A` with `-1 < χ`, `2 ≤ κ`, even
`2 ≤ n`, `0 < s`). -/
theorem wenoAIMA_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ} {κ n : ℕ}
    (hχ : -1 < χ) (hκ : 2 ≤ κ) (hnEven : Even n) (hn2 : 2 ≤ n)
    (hsPos : 0 < sPos) (hsNeg : 0 < sNeg)
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sPos n
                (phiAsymm χ κ)) (ωPos h))
              (NumericalAnalysis.weno5Stencil f x h) -
            NumericalAnalysis.weno5Recon
              (mappedWeights (fun k ↦ gAIMPhi (NumericalAnalysis.weno5LinearWeight k) sNeg n
                (phiAsymm χ κ)) (ωNeg h))
              (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hgen := phiAsymm_isGenWidthOperator hχ hκ
  exact wenoAIMPhi_fifth_order hf hnEven hn2 hsPos hsNeg (fun _ ↦ hgen) (fun _ ↦ hgen)
    hωPos hωNeg

end Asymmetric

/-! ### 4. Remarks 1 and 2: Alternative Symmetric and Asymmetric Local Operators -/

section Remarks

/-- Polynomial-modulated width operator `P(ω) * (ω * (1 - ω)) ^ κ`. -/
noncomputable def polyOp (P : ℝ → ℝ) (κ : ℕ) (ω : ℝ) : ℝ :=
  P ω * (ω * (1 - ω)) ^ κ

theorem polyOp_def (P : ℝ → ℝ) (κ : ℕ) (ω : ℝ) :
    polyOp P κ ω = P ω * (ω * (1 - ω)) ^ κ := by rfl

@[simp, grind =] theorem polyOp_apply (P : ℝ → ℝ) (κ : ℕ) (ω : ℝ) :
    polyOp P κ ω = P ω * (ω * (1 - ω)) ^ κ := by rw [polyOp_def]

/-- For `1 ≤ κ`, `polyOp P κ` vanishes at both endpoints `0` and `1`. -/
theorem polyOp_boundary_values (P : ℝ → ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    polyOp P κ 0 = 0 ∧ polyOp P κ 1 = 0 := by
  rw [polyOp_def, polyOp_def]
  simp [zero_pow (by omega : κ ≠ 0)]

/-- When `P > 0` on `(0, 1)`, `polyOp P κ` is strictly positive on `(0, 1)`. -/
theorem polyOp_pos_Ioo {P : ℝ → ℝ} (hP : ∀ ω ∈ Ioo 0 1, 0 < P ω)
    (κ : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < polyOp P κ ω := by
  rw [polyOp_def]
  exact mul_pos (hP ω hω) (pow_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) κ)

/-- When `P` is symmetric under `ω ↔ 1 - ω` on `[0, 1]`, so is `polyOp P κ`. -/
theorem polyOp_symm {P : ℝ → ℝ} (hP : ∀ ω ∈ Icc 0 1, P ω = P (1 - ω))
    (κ : ℕ) {ω : ℝ} (hω : ω ∈ Icc 0 1) :
    polyOp P κ ω = polyOp P κ (1 - ω) := by
  simp only [polyOp_def, hP ω hω]
  ring_nf

/-- When `P` breaks symmetry on `(0, 1)`, so does `polyOp P κ`. -/
theorem polyOp_asymm {P : ℝ → ℝ} (hP : ∃ ω ∈ Ioo 0 1, P ω ≠ P (1 - ω)) (κ : ℕ) :
    ∃ ω ∈ Ioo 0 1, polyOp P κ ω ≠ polyOp P κ (1 - ω) := by
  obtain ⟨ω, hω, hne⟩ := hP
  refine ⟨ω, hω, ?_⟩
  simp only [polyOp_def]
  have hfac_eq : ((1 - ω) * (1 - (1 - ω))) ^ κ = (ω * (1 - ω)) ^ κ := by ring_nf
  have hfac_pos : (ω * (1 - ω)) ^ κ ≠ 0 :=
    (pow_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) κ).ne'
  rw [hfac_eq]
  exact fun h ↦ hne (mul_right_cancel₀ hfac_pos h)

/-- For `2 ≤ κ` and `P` continuous at `0` and `1`, `polyOp P κ` has zero derivatives at `0, 1`. -/
theorem polyOp_boundary_deriv {P : ℝ → ℝ} (hP0 : ContinuousAt P 0) (hP1 : ContinuousAt P 1)
    {κ : ℕ} (hκ : 2 ≤ κ) :
    HasDerivAt (polyOp P κ) 0 0 ∧ HasDerivAt (polyOp P κ) 0 1 := by
  have hd0 : HasDerivAt (polyOp P κ) 0 0 := by
    have hfn : (fun ω : ℝ ↦ P ω * (ω * (1 - ω)) ^ κ) = polyOp P κ := by
      ext ω; exact (polyOp_def P κ ω).symm
    rw [← hfn]
    exact hasDerivAt_baseQuad_mul hP0 hκ
  refine ⟨hd0, ?_⟩
  have hP1' : ContinuousAt (fun t : ℝ ↦ P (1 - t)) 0 := by
    have hsub : ContinuousAt (fun t : ℝ ↦ (1 : ℝ) - t) 0 := continuousAt_const.sub continuousAt_id
    exact ContinuousAt.comp (by simpa using hP1) hsub
  have h0' := hasDerivAt_baseQuad_mul hP1' hκ
  have hsub1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
  have hcomp := h0'.comp_of_eq 1 hsub1 (by norm_num)
  have hfn : (fun ω ↦ P (1 - ω) * (ω * (1 - ω)) ^ κ) ∘ (fun x : ℝ ↦ 1 - x) = polyOp P κ := by
    ext x; simp only [Function.comp_apply, polyOp_def]; ring_nf
  rw [hfn, zero_mul] at hcomp
  exact hcomp

/-- Minimum symmetric local operator `min (ω ^ κ) ((1 - ω) ^ κ)`. -/
noncomputable def minSymmOp (κ : ℕ) (ω : ℝ) : ℝ :=
  min (ω ^ κ) ((1 - ω) ^ κ)

theorem minSymmOp_def (κ : ℕ) (ω : ℝ) :
    minSymmOp κ ω = min (ω ^ κ) ((1 - ω) ^ κ) := by rfl

@[simp, grind =] theorem minSymmOp_apply (κ : ℕ) (ω : ℝ) :
    minSymmOp κ ω = min (ω ^ κ) ((1 - ω) ^ κ) := by rw [minSymmOp_def]

/-- `minSymmOp κ` is symmetric under `ω ↔ 1 - ω`. -/
theorem minSymmOp_symm (κ : ℕ) (ω : ℝ) :
    minSymmOp κ ω = minSymmOp κ (1 - ω) := by
  simp only [minSymmOp_def, sub_sub_cancel, min_comm]

/-- `minSymmOp κ` is strictly positive on `(0, 1)`. -/
theorem minSymmOp_pos_Ioo (κ : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < minSymmOp κ ω := by
  rw [minSymmOp_def]
  exact lt_min (pow_pos hω.1 κ) (pow_pos (sub_pos.mpr hω.2) κ)

/-- For `2 ≤ κ`, `minSymmOp κ` is a standard center-symmetric width operator on `[0, 1]`. -/
theorem minSymmOp_isWidthOperator {κ : ℕ} (hκ : 2 ≤ κ) :
    IsWidthOperator (minSymmOp κ) := by
  have hcont : Continuous (minSymmOp κ) := by
    have : minSymmOp κ = fun ω : ℝ ↦ min (ω ^ κ) ((1 - ω) ^ κ) := by
      ext ω; exact minSymmOp_def κ ω
    rw [this]; fun_prop
  have h0 : minSymmOp κ 0 = 0 := by
    rw [minSymmOp_def, zero_pow (by omega), sub_zero, one_pow, min_eq_left zero_le_one]
  have h1 : minSymmOp κ 1 = 0 := by
    have hsym := minSymmOp_symm κ 1
    rw [sub_self, h0] at hsym
    exact hsym
  have heq_zero : minSymmOp κ =ᶠ[𝓝 0] (fun ω : ℝ ↦ ω ^ κ) := by
    have hball : Metric.ball (0 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    filter_upwards [hball] with ω hω
    have habs : |ω| < 1 / 4 := by simpa [Real.dist_eq] using hω
    have hle : ω ^ κ ≤ (1 - ω) ^ κ := by
      have h1' : ω ^ κ ≤ |ω| ^ κ := by
        rw [← abs_pow]
        exact le_abs_self _
      have h2' : |ω| ^ κ ≤ (1 - ω) ^ κ := by
        refine pow_le_pow_left₀ (abs_nonneg ω) ?_ κ
        linarith [le_abs_self ω]
      exact h1'.trans h2'
    rw [minSymmOp_def, min_eq_left hle]
  have hd0 : HasDerivAt (minSymmOp κ) 0 0 := by
    have hpow : HasDerivAt (fun ω : ℝ ↦ ω ^ κ) 0 0 := by
      simpa [zero_pow (by omega : κ - 1 ≠ 0)] using (hasDerivAt_id (0 : ℝ)).fun_pow κ
    exact hpow.congr_of_eventuallyEq heq_zero
  have hd1 : HasDerivAt (minSymmOp κ) 0 1 := by
    have hsub1 : HasDerivAt (fun ω : ℝ ↦ (1 : ℝ) - ω) (-1) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
    have hcomp := hd0.comp_of_eq 1 hsub1 (by norm_num)
    have hfn : minSymmOp κ ∘ (fun ω : ℝ ↦ 1 - ω) = minSymmOp κ := by
      ext ω; exact (minSymmOp_symm κ ω).symm
    rw [hfn, zero_mul] at hcomp
    exact hcomp
  have hmono : MonotoneOn (minSymmOp κ) (Icc 0 (1 / 2)) := by
    intro x hx y hy hxy
    have hx_le : x ^ κ ≤ (1 - x) ^ κ :=
      pow_le_pow_left₀ hx.1 (by linarith [hx.2]) κ
    have hy_le : y ^ κ ≤ (1 - y) ^ κ :=
      pow_le_pow_left₀ hy.1 (by linarith [hy.2]) κ
    simp only [minSymmOp_def, min_eq_left hx_le, min_eq_left hy_le]
    exact pow_le_pow_left₀ hx.1 hxy κ
  have hanti : AntitoneOn (minSymmOp κ) (Icc (1 / 2) 1) := by
    intro x hx y hy hxy
    rw [minSymmOp_symm κ x, minSymmOp_symm κ y]
    exact hmono ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
      ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩ (by linarith)
  exact ⟨hcont.continuousOn, fun ω hω ↦ minSymmOp_pos_Ioo κ hω, h0, h1, hd0, hd1,
    fun ω _ ↦ minSymmOp_symm κ ω, hmono, hanti⟩

/-- For `2 ≤ κ`, `minSymmOp κ` is a generalized width operator. -/
theorem minSymmOp_isGenWidthOperator {κ : ℕ} (hκ : 2 ≤ κ) :
    IsGenWidthOperator (minSymmOp κ) :=
  (minSymmOp_isWidthOperator hκ).isGenWidthOperator

/-- Sinusoidal symmetric local operator `(Real.sin (Real.pi * ω)) ^ κ`. -/
noncomputable def sinSymmOp (κ : ℕ) (ω : ℝ) : ℝ :=
  (Real.sin (Real.pi * ω)) ^ κ

theorem sinSymmOp_def (κ : ℕ) (ω : ℝ) :
    sinSymmOp κ ω = (Real.sin (Real.pi * ω)) ^ κ := by rfl

@[simp, grind =] theorem sinSymmOp_apply (κ : ℕ) (ω : ℝ) :
    sinSymmOp κ ω = (Real.sin (Real.pi * ω)) ^ κ := by rw [sinSymmOp_def]

/-- `sinSymmOp κ` is symmetric under `ω ↔ 1 - ω`. -/
theorem sinSymmOp_symm (κ : ℕ) (ω : ℝ) :
    sinSymmOp κ ω = sinSymmOp κ (1 - ω) := by
  simp only [sinSymmOp_def, mul_sub, mul_one, Real.sin_pi_sub]

/-- `sinSymmOp κ` is strictly positive on `(0, 1)`. -/
theorem sinSymmOp_pos_Ioo (κ : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < sinSymmOp κ ω := by
  rw [sinSymmOp_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (Real.pi * ω) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hω.1) (by nlinarith [hω.2])
  exact pow_pos hsin κ

/-- For `2 ≤ κ`, `sinSymmOp κ` is a standard center-symmetric width operator on `[0, 1]`. -/
theorem sinSymmOp_isWidthOperator {κ : ℕ} (hκ : 2 ≤ κ) :
    IsWidthOperator (sinSymmOp κ) := by
  have hcont : Continuous (sinSymmOp κ) := by
    have : sinSymmOp κ = fun ω : ℝ ↦ (Real.sin (Real.pi * ω)) ^ κ := by
      ext ω; exact sinSymmOp_def κ ω
    rw [this]; fun_prop
  have h0 : sinSymmOp κ 0 = 0 := by
    rw [sinSymmOp_def, mul_zero, Real.sin_zero, zero_pow (by omega)]
  have h1 : sinSymmOp κ 1 = 0 := by
    rw [sinSymmOp_def, mul_one, Real.sin_pi, zero_pow (by omega)]
  have hasd : ∀ ω : ℝ, HasDerivAt (sinSymmOp κ)
      ((κ : ℝ) * (Real.sin (Real.pi * ω)) ^ (κ - 1) * (Real.cos (Real.pi * ω) * Real.pi)) ω :=
    fun ω ↦ by
      have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi ω := by
        simpa using (hasDerivAt_id ω).const_mul Real.pi
      have hp := (harg.sin).fun_pow κ
      have hfn : (fun t : ℝ ↦ (Real.sin (Real.pi * t)) ^ κ) = sinSymmOp κ := by
        ext t; exact (sinSymmOp_def κ t).symm
      rw [hfn] at hp
      exact hp
  have hd0 : HasDerivAt (sinSymmOp κ) 0 0 := by
    simpa [Real.sin_zero, zero_pow (by omega : κ - 1 ≠ 0)] using hasd 0
  have hd1 : HasDerivAt (sinSymmOp κ) 0 1 := by
    simpa [Real.sin_pi, zero_pow (by omega : κ - 1 ≠ 0)] using hasd 1
  have hmono : MonotoneOn (sinSymmOp κ) (Icc 0 (1 / 2)) := by
    intro x hx y hy hxy
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx_nonneg : 0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have hsin_le : Real.sin (Real.pi * x) ≤ Real.sin (Real.pi * y) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hx.1]) (by nlinarith [hy.2])
        (by nlinarith)
    simp only [sinSymmOp_def]
    exact pow_le_pow_left₀ hx_nonneg hsin_le κ
  have hanti : AntitoneOn (sinSymmOp κ) (Icc (1 / 2) 1) := by
    intro x hx y hy hxy
    rw [sinSymmOp_symm κ x, sinSymmOp_symm κ y]
    exact hmono ⟨sub_nonneg.mpr hy.2, by linarith [hy.1]⟩
      ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩ (by linarith)
  exact ⟨hcont.continuousOn, fun ω hω ↦ sinSymmOp_pos_Ioo κ hω, h0, h1, hd0, hd1,
    fun ω _ ↦ sinSymmOp_symm κ ω, hmono, hanti⟩

/-- For `2 ≤ κ`, `sinSymmOp κ` is a generalized width operator. -/
theorem sinSymmOp_isGenWidthOperator {κ : ℕ} (hκ : 2 ≤ κ) :
    IsGenWidthOperator (sinSymmOp κ) :=
  (sinSymmOp_isWidthOperator hκ).isGenWidthOperator

/-- Minimum asymmetric local operator `min (ω ^ κ) ((1 - ω) ^ ι)`. -/
noncomputable def minAsymmOp (κ ι : ℕ) (ω : ℝ) : ℝ :=
  min (ω ^ κ) ((1 - ω) ^ ι)

theorem minAsymmOp_def (κ ι : ℕ) (ω : ℝ) :
    minAsymmOp κ ι ω = min (ω ^ κ) ((1 - ω) ^ ι) := by rfl

@[simp, grind =] theorem minAsymmOp_apply (κ ι : ℕ) (ω : ℝ) :
    minAsymmOp κ ι ω = min (ω ^ κ) ((1 - ω) ^ ι) := by rw [minAsymmOp_def]

/-- `minAsymmOp κ ι` is strictly positive on `(0, 1)`. -/
theorem minAsymmOp_pos_Ioo (κ ι : ℕ) {ω : ℝ} (hω : ω ∈ Ioo 0 1) :
    0 < minAsymmOp κ ι ω := by
  rw [minAsymmOp_def]
  exact lt_min (pow_pos hω.1 κ) (pow_pos (sub_pos.mpr hω.2) ι)

/-- When `1 ≤ κ`, `1 ≤ ι`, and `κ ≠ ι`, `minAsymmOp κ ι` fails center symmetry on `(0, 1)`. -/
theorem minAsymmOp_asymm {κ ι : ℕ} (hκ : 1 ≤ κ) (hι : 1 ≤ ι) (hne : κ ≠ ι) :
    ∃ ω ∈ Ioo 0 1, minAsymmOp κ ι ω ≠ minAsymmOp κ ι (1 - ω) := by
  have ht1 : Tendsto (fun ω : ℝ ↦ ω ^ κ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun ω : ℝ ↦ ω ^ κ) (𝓝 0) (𝓝 ((0 : ℝ) ^ κ)) :=
      (continuous_pow κ).tendsto 0
    rw [zero_pow (by omega)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun ω : ℝ ↦ ω ^ ι) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun ω : ℝ ↦ ω ^ ι) (𝓝 0) (𝓝 ((0 : ℝ) ^ ι)) :=
      (continuous_pow ι).tendsto 0
    rw [zero_pow (by omega)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hr1 : Tendsto (fun ω : ℝ ↦ (1 - ω) ^ ι) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ω : ℝ ↦ (1 - ω) ^ ι) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr2 : Tendsto (fun ω : ℝ ↦ (1 - ω) ^ κ) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ω : ℝ ↦ (1 - ω) ^ κ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      ω ∈ Ioo 0 1 ∧ ω ^ κ < (1 - ω) ^ ι ∧ ω ^ ι < (1 - ω) ^ κ := by
    have h01 : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds zero_lt_one)
    have hpos : ∀ᶠ ω in 𝓝[>] (0 : ℝ), (0 : ℝ) < ω := self_mem_nhdsWithin
    have hlt1_a : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ^ κ < 1 / 2 :=
      ht1 (Iio_mem_nhds (by norm_num))
    have hlt1_b : ∀ᶠ ω in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < (1 - ω) ^ ι :=
      hr1 (Ioi_mem_nhds (by norm_num))
    have hlt2_a : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ω ^ ι < 1 / 2 :=
      ht2 (Iio_mem_nhds (by norm_num))
    have hlt2_b : ∀ᶠ ω in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < (1 - ω) ^ κ :=
      hr2 (Ioi_mem_nhds (by norm_num))
    filter_upwards [hpos, h01, hlt1_a, hlt1_b, hlt2_a, hlt2_b] with
      ω hω0 hω1 ha1 hb1 ha2 hb2
    exact ⟨⟨hω0, hω1⟩, ha1.trans hb1, ha2.trans hb2⟩
  obtain ⟨ω, hω, h1, h2⟩ := hev.exists
  refine ⟨ω, hω, ?_⟩
  simp only [minAsymmOp_def, sub_sub_cancel]
  rw [min_eq_left h1.le, min_eq_right h2.le]
  exact (pow_right_strictAnti₀ hω.1 hω.2).injective.ne hne

/-- For all `2 ≤ κ` and `2 ≤ ι`, `minAsymmOp κ ι` is a unimodal generalized width operator on
`[0, 1]`. -/
theorem minAsymmOp_isGenWidthOperator {κ ι : ℕ} (hκ : 2 ≤ κ) (hι : 2 ≤ ι) :
    IsGenWidthOperator (minAsymmOp κ ι) := by
  have hcont : Continuous (minAsymmOp κ ι) := by
    have : minAsymmOp κ ι = fun ω : ℝ ↦ min (ω ^ κ) ((1 - ω) ^ ι) := by
      ext ω; exact minAsymmOp_def κ ι ω
    rw [this]; fun_prop
  have h0 : minAsymmOp κ ι 0 = 0 := by
    rw [minAsymmOp_def, zero_pow (by omega), sub_zero, one_pow, min_eq_left zero_le_one]
  have h1 : minAsymmOp κ ι 1 = 0 := by
    rw [minAsymmOp_def, one_pow, sub_self, zero_pow (by omega), min_eq_right zero_le_one]
  have heq0 : minAsymmOp κ ι =ᶠ[𝓝 0] (fun ω : ℝ ↦ ω ^ κ) := by
    have ht1 : Tendsto (fun ω : ℝ ↦ ω ^ κ) (𝓝 0) (𝓝 0) := by
      have hc := (continuous_pow κ).tendsto (0 : ℝ)
      rwa [zero_pow (by omega)] at hc
    have ht2 : Tendsto (fun ω : ℝ ↦ (1 - ω) ^ ι) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun ω : ℝ ↦ (1 - ω) ^ ι) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    filter_upwards [ht1 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht2 (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with ω hω1 hω2
    rw [minAsymmOp_def, min_eq_left (hω1.trans hω2).le]
  have hd0 : HasDerivAt (minAsymmOp κ ι) 0 0 := by
    have hpow : HasDerivAt (fun ω : ℝ ↦ ω ^ κ) 0 0 := by
      simpa [zero_pow (by omega : κ - 1 ≠ 0)] using (hasDerivAt_id (0 : ℝ)).fun_pow κ
    exact hpow.congr_of_eventuallyEq heq0
  have heq1 : minAsymmOp κ ι =ᶠ[𝓝 1] (fun ω : ℝ ↦ (1 - ω) ^ ι) := by
    have ht1 : Tendsto (fun ω : ℝ ↦ (1 - ω) ^ ι) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun ω : ℝ ↦ (1 - ω) ^ ι) := by fun_prop
      simpa [sub_self, zero_pow (by omega : ι ≠ 0)] using hc.tendsto (1 : ℝ)
    have ht2 : Tendsto (fun ω : ℝ ↦ ω ^ κ) (𝓝 1) (𝓝 1) := by
      have hc := (continuous_pow κ).tendsto (1 : ℝ)
      rwa [one_pow] at hc
    filter_upwards [ht1 (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht2 (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with ω hω1 hω2
    rw [minAsymmOp_def, min_eq_right (hω1.trans hω2).le]
  have hd1 : HasDerivAt (minAsymmOp κ ι) 0 1 := by
    have hpow : HasDerivAt (fun ω : ℝ ↦ (1 - ω) ^ ι) 0 1 := by
      have hsub : HasDerivAt (fun ω : ℝ ↦ 1 - ω) (-1) 1 := by
        simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
      have hp := hsub.fun_pow ι
      have hfn : (fun ω : ℝ ↦ (1 - ω) ^ ι) = fun ω ↦ (1 - ω) ^ ι := rfl
      simpa [sub_self, zero_pow (by omega : ι - 1 ≠ 0)] using hp
    exact hpow.congr_of_eventuallyEq heq1
  let hdiff : ℝ → ℝ := fun ω ↦ ω ^ κ - (1 - ω) ^ ι
  have hdiff_cont : Continuous hdiff := by dsimp [hdiff]; fun_prop
  have hdiff0 : hdiff 0 = -1 := by
    dsimp [hdiff]; rw [zero_pow (by omega), sub_zero, one_pow]; norm_num
  have hdiff1 : hdiff 1 = 1 := by
    dsimp [hdiff]; rw [one_pow, sub_self, zero_pow (by omega)]; norm_num
  have hzero_mem : (0 : ℝ) ∈ Icc (hdiff 0) (hdiff 1) := by rw [hdiff0, hdiff1]; norm_num
  obtain ⟨ωstar, hωstar_icc, hdiff_star⟩ :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hdiff_cont.continuousOn hzero_mem
  have hωstar_ne0 : ωstar ≠ 0 := fun h ↦ by rw [h, hdiff0] at hdiff_star; norm_num at hdiff_star
  have hωstar_ne1 : ωstar ≠ 1 := fun h ↦ by rw [h, hdiff1] at hdiff_star; norm_num at hdiff_star
  have hωstar_ioo : ωstar ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne hωstar_icc.1 hωstar_ne0.symm, lt_of_le_of_ne hωstar_icc.2 hωstar_ne1⟩
  have hpow_eq : ωstar ^ κ = (1 - ωstar) ^ ι := sub_eq_zero.mp hdiff_star
  have hleft : ∀ ω ∈ Icc 0 ωstar, minAsymmOp κ ι ω = ω ^ κ := fun ω hω ↦ by
    have h1' : ω ^ κ ≤ ωstar ^ κ := pow_le_pow_left₀ hω.1 hω.2 κ
    have h2' : (1 - ωstar) ^ ι ≤ (1 - ω) ^ ι :=
      pow_le_pow_left₀ (sub_nonneg.mpr hωstar_ioo.2.le) (by linarith [hω.2]) ι
    rw [minAsymmOp_def, min_eq_left (h1'.trans (hpow_eq ▸ h2'))]
  have hright : ∀ ω ∈ Icc ωstar 1, minAsymmOp κ ι ω = (1 - ω) ^ ι := fun ω hω ↦ by
    have h1' : (1 - ω) ^ ι ≤ (1 - ωstar) ^ ι :=
      pow_le_pow_left₀ (sub_nonneg.mpr hω.2) (by linarith [hω.1]) ι
    have h2' : ωstar ^ κ ≤ ω ^ κ := pow_le_pow_left₀ hωstar_ioo.1.le hω.1 κ
    rw [minAsymmOp_def, min_eq_right (h1'.trans (hpow_eq ▸ h2'))]
  refine ⟨hcont.continuousOn, fun ω hω ↦ minAsymmOp_pos_Ioo κ ι hω, h0, h1, hd0, hd1,
    ωstar, hωstar_ioo, ωstar, hωstar_ioo, le_rfl, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hleft x hx, hleft y hy]
    exact pow_le_pow_left₀ hx.1 hxy κ
  · intro x hx y hy hxy
    rw [hright x hx, hright y hy]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (by linarith) ι

end Remarks

end Papers.arxiv_2209_13087
