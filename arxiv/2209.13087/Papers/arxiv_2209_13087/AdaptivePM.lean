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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2209_13087.AdaptiveAIM
public import Papers.arxiv_2209_13087.ClassicalMapped
public import Papers.arxiv_2209_13087.MappedFramework

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive WENO-PM Schemes (`WENO-APM`, `WENO-APMS`, and `WENO-APMA`)

Formalizes Section 3.2 of Shuijiang Tang, "Several improved adaptive mapped weighted essentially
non-oscillatory scheme for hyperbolic conservation law" (`arXiv:2209.13087`), covering the
adaptive smoothness parameter `s` together with its smooth and discontinuity limits, the
generalized adaptive piecewise-polynomial rational mapping `gAPM`, and the symmetric
(`WENO-APMS`) and asymmetric (`WENO-APMA`) schemes with fifth-order critical-point convergence.

## Main declarations

* `Papers.arxiv_2209_13087.sAPMRM`, `sAPMRM_eq_mul_aimLambda`, `sAPMRM_nonneg`, `sAPMRM_le`,
  `sAPMRM_pos`, `sAPMRM_eq_zero_of_min_zero`, `sAPMRM_tendsto_of_expansion`.
* `Papers.arxiv_2209_13087.pmDenom`, `gAPM`, `gAPM_zero_s`, `gAPM_denom_pos`, `gAPM_zero`,
  `gAPM_target`, `gAPM_one`, `gAPM_continuousOn`, `hasDerivAt_gAPM_zero`, `hasDerivAt_gAPM_one`,
  `gAPM_strictMonoOn`, `gAPM_sub_isBigO`, `iteratedDeriv_gAPM_target`,
  `gAPM_tendsto_target_of_s_tendsto`.
* `Papers.arxiv_2209_13087.gAPMS`, `gAPMA`, `gAPMS_strictMonoOn`, `gAPMA_strictMonoOn`,
  `wenoAPM_fifth_order`, `wenoAPMS_fifth_order`, `wenoAPMA_fifth_order`.

## Source correspondence

Formalizes Section 3.2 ("The adaptive WENO-PM scheme",
`template.tex:465-505`) of `arXiv:2209.13087`.

## Formalization Notes

See `README.md#formalization-notes` for paper-level errata (the monotonicity regime
`0 ≤ χ ≤ 100`, `n ∈ {4, 6}` inherited from `phiSymm` for `WENO-APMS`, whereas `WENO-APMA` is
unconditionally strictly monotone on `[0, 1]` for all `-1 < χ` and even `2 ≤ n`).
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Adaptive Smoothness-Scaling Parameter `s` -/

section AdaptiveParameter

/-- Adaptive smoothness-scaling parameter
`s = c * d * min_k β_k / (max_k β_k + ε_m)` for `WENO-APM` and `WENO-ARM`. -/
noncomputable def sAPMRM (c d : ℝ) (β : Fin 3 → ℝ) (εm : ℝ) : ℝ :=
  c * d * min (β 0) (min (β 1) (β 2)) / (max (β 0) (max (β 1) (β 2)) + εm)

theorem sAPMRM_def (c d : ℝ) (β : Fin 3 → ℝ) (εm : ℝ) :
    sAPMRM c d β εm =
      c * d * min (β 0) (min (β 1) (β 2)) / (max (β 0) (max (β 1) (β 2)) + εm) := by
  rfl

/-- `sAPMRM` equals `c * d` times the WENO-AIM smoothness ratio `aimLambda`. -/
theorem sAPMRM_eq_mul_aimLambda (c d : ℝ) (β : Fin 3 → ℝ) (εm : ℝ) :
    sAPMRM c d β εm = c * d * aimLambda β εm := by
  rw [sAPMRM_def, aimLambda_def, mul_div_assoc]

/-- Nonnegativity of `sAPMRM` when `0 ≤ c`, `0 ≤ d`, `∀ k, 0 ≤ β k`, and `0 ≤ εm`. -/
theorem sAPMRM_nonneg {c d : ℝ} {β : Fin 3 → ℝ} {εm : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hβ : ∀ k : Fin 3, 0 ≤ β k) (hε : 0 ≤ εm) :
    0 ≤ sAPMRM c d β εm := by
  rw [sAPMRM_def]
  have hmin : 0 ≤ min (β 0) (min (β 1) (β 2)) := le_min (hβ 0) (le_min (hβ 1) (hβ 2))
  have hmax : 0 ≤ max (β 0) (max (β 1) (β 2)) := le_max_of_le_left (hβ 0)
  exact div_nonneg (mul_nonneg (mul_nonneg hc hd) hmin) (by linarith)

/-- Upper bound `sAPMRM c d β εm ≤ c * d` when `0 ≤ c`, `0 ≤ d`, `∀ k, 0 ≤ β k`,
and `0 ≤ εm`. -/
theorem sAPMRM_le {c d : ℝ} {β : Fin 3 → ℝ} {εm : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hβ : ∀ k : Fin 3, 0 ≤ β k) (hε : 0 ≤ εm) :
    sAPMRM c d β εm ≤ c * d := by
  rw [sAPMRM_eq_mul_aimLambda, aimLambda_def]
  have hmin : 0 ≤ min (β 0) (min (β 1) (β 2)) := le_min (hβ 0) (le_min (hβ 1) (hβ 2))
  have hmax : 0 ≤ max (β 0) (max (β 1) (β 2)) := le_max_of_le_left (hβ 0)
  have hmin_le : min (β 0) (min (β 1) (β 2)) ≤ max (β 0) (max (β 1) (β 2)) :=
    (min_le_left _ _).trans (le_max_left _ _)
  exact mul_le_of_le_one_right (mul_nonneg hc hd) (div_le_one_of_le₀ (by linarith) (by linarith))

/-- Strict positivity of `sAPMRM` when `0 < c`, `0 < d`, `∀ k, 0 < β k`, and `0 ≤ εm`. -/
theorem sAPMRM_pos {c d : ℝ} {β : Fin 3 → ℝ} {εm : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hβ : ∀ k : Fin 3, 0 < β k) (hε : 0 ≤ εm) :
    0 < sAPMRM c d β εm := by
  rw [sAPMRM_def]
  have hmin : 0 < min (β 0) (min (β 1) (β 2)) := lt_min (hβ 0) (lt_min (hβ 1) (hβ 2))
  have hmax : 0 < max (β 0) (max (β 1) (β 2)) := lt_max_of_lt_left (hβ 0)
  exact div_pos (mul_pos (mul_pos hc hd) hmin) (by linarith)

/-- Discontinuity limit: `sAPMRM` vanishes whenever all smoothness indicators are nonnegative
and at least one substencil indicator vanishes. -/
theorem sAPMRM_eq_zero_of_min_zero (c d : ℝ) {β : Fin 3 → ℝ} (εm : ℝ)
    (hβ : ∀ j : Fin 3, 0 ≤ β j) (hz : ∃ k : Fin 3, β k = 0) :
    sAPMRM c d β εm = 0 := by
  rw [sAPMRM_def]
  have hmin_nn : 0 ≤ min (β 0) (min (β 1) (β 2)) := le_min (hβ 0) (le_min (hβ 1) (hβ 2))
  obtain ⟨k, hk⟩ := hz
  have hmin_le : min (β 0) (min (β 1) (β 2)) ≤ 0 := by
    fin_cases k
    · exact (min_le_left _ _).trans hk.le
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans hk.le)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans hk.le)
  rw [le_antisymm hmin_le hmin_nn, mul_zero, zero_div]

private lemma abs_min3_sub_le (a b c t : ℝ) :
    |min a (min b c) - t| ≤ max |a - t| (max |b - t| |c - t|) := by
  rcases le_total a (min b c) with h1 | h1
  · rw [min_eq_left h1]; exact le_max_left _ _
  · rw [min_eq_right h1]; rcases le_total b c with h2 | h2 <;> simp [h2]

private lemma abs_max3_sub_le (a b c t : ℝ) :
    |max a (max b c) - t| ≤ max |a - t| (max |b - t| |c - t|) := by
  rcases le_total a (max b c) with h1 | h1
  · rw [max_eq_right h1]; rcases le_total b c with h2 | h2 <;> simp [h2]
  · rw [max_eq_left h1]; exact le_max_left _ _

private lemma tendsto_div_pow_zero_of_isBigO {g : ℝ → ℝ} {m : ℕ}
    (hg : g =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m + 1))) :
    Tendsto (fun h : ℝ ↦ g h / h ^ m) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hg
  have hC0 : 0 ≤ C := by
    obtain ⟨h, hh⟩ := (hC.and self_mem_nhdsWithin).exists
    have hpow : 0 < |h ^ (m + 1)| := abs_pos.mpr (pow_ne_zero (m + 1) hh.2)
    nlinarith [norm_nonneg (g h), show ‖h ^ (m + 1)‖ = |h ^ (m + 1)| from Real.norm_eq_abs _]
  have hbound : Tendsto (fun h : ℝ ↦ C * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ ↦ C * |h|) := continuous_const.mul continuous_abs
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
  have hm0 : |h ^ m| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero m hne)
  simp only [Real.norm_eq_abs, abs_div] at hh ⊢
  rw [pow_succ, abs_mul] at hh
  calc |g h| / |h ^ m| ≤ (C * (|h ^ m| * |h|)) / |h ^ m| :=
        div_le_div_of_nonneg_right hh (abs_nonneg _)
    _ = C * |h| := by field_simp [hm0]

/-- Smooth-region limit: if every smoothness indicator satisfies
`β k h = c0 * h ^ m + O(h ^ (m + 1))` with `0 < c0` and `εm h = O(h ^ (m + 1))`, then
`sAPMRM c d (fun k ↦ β k h) (εm h) → c * d` as `h → 0`, `h ≠ 0`. -/
theorem sAPMRM_tendsto_of_expansion {β : Fin 3 → ℝ → ℝ} {εm : ℝ → ℝ} {c0 c d : ℝ} {m : ℕ}
    (hc0 : 0 < c0)
    (hβ : ∀ k : Fin 3, (fun h : ℝ ↦ β k h - c0 * h ^ m) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m + 1)))
    (hε : εm =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m + 1))) :
    Tendsto (fun h : ℝ ↦ sAPMRM c d (fun k ↦ β k h) (εm h)) (𝓝[≠] 0) (𝓝 (c * d)) := by
  have hB : ∀ k : Fin 3, ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] 0, |β k h - c0 * h ^ m| ≤ C * |h ^ (m + 1)| :=
    fun k ↦ by simpa only [Real.norm_eq_abs] using Asymptotics.isBigO_iff.mp (hβ k)
  obtain ⟨C0, hC0⟩ := hB 0; obtain ⟨C1, hC1⟩ := hB 1; obtain ⟨C2, hC2⟩ := hB 2
  have hdiv : ∀ {g : ℝ → ℝ},
      (∀ h, |g h - c0 * h ^ m| ≤
        max |β 0 h - c0 * h ^ m| (max |β 1 h - c0 * h ^ m| |β 2 h - c0 * h ^ m|)) →
      Tendsto (fun h : ℝ ↦ g h / h ^ m) (𝓝[≠] 0) (𝓝 c0) := fun {g} hg ↦ by
    have hgO : (fun h : ℝ ↦ g h - c0 * h ^ m) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (m + 1)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨max C0 (max C1 C2), ?_⟩
      filter_upwards [hC0, hC1, hC2] with h h0 h1 h2
      simp only [Real.norm_eq_abs]
      exact (hg h).trans (max_le (h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (abs_nonneg _))) (max_le (h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))) (h2.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (abs_nonneg _)))))
    have ht := (tendsto_div_pow_zero_of_isBigO hgO).add_const c0
    rw [zero_add] at ht
    refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h hne ↦ ?_)
    have hm0 : h ^ m ≠ 0 := pow_ne_zero m hne
    field_simp [hm0]; ring
  have hmin_div := hdiv fun h ↦ abs_min3_sub_le (β 0 h) (β 1 h) (β 2 h) (c0 * h ^ m)
  have hmax_div := hdiv fun h ↦ abs_max3_sub_le (β 0 h) (β 1 h) (β 2 h) (c0 * h ^ m)
  have hden : Tendsto (fun h : ℝ ↦ max (β 0 h) (max (β 1 h) (β 2 h)) / h ^ m + εm h / h ^ m)
      (𝓝[≠] 0) (𝓝 c0) := by
    simpa [add_zero] using hmax_div.add (tendsto_div_pow_zero_of_isBigO hε)
  have hquot : Tendsto (fun h : ℝ ↦
      c * d * ((min (β 0 h) (min (β 1 h) (β 2 h)) / h ^ m) /
        (max (β 0 h) (max (β 1 h) (β 2 h)) / h ^ m + εm h / h ^ m)))
      (𝓝[≠] 0) (𝓝 (c * d)) := by
    simpa [div_self hc0.ne'] using (hmin_div.div hden hc0.ne').const_mul (c * d)
  refine hquot.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun h hne ↦ ?_)
  have hm0 : h ^ m ≠ 0 := pow_ne_zero m hne
  dsimp only; rw [sAPMRM_def]; field_simp [hm0]

end AdaptiveParameter

/-! ### 2. Generalized Adaptive `WENO-APM` Mapping Function -/

section AdaptivePMMapping

/-- Piecewise WENO-PM denominator factor `(c_1 * (ω + c_2))⁻¹`. -/
noncomputable def pmDenom (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  (pmC1 d n ω * (ω + pmC2 d n ω))⁻¹

theorem pmDenom_def (d : ℝ) (n : ℕ) (ω : ℝ) :
    pmDenom d n ω = (pmC1 d n ω * (ω + pmC2 d n ω))⁻¹ := by rfl

/-- Generalized adaptive WENO-PM mapping function
`g_APM(ω; n, s, φ) = d + (ω - d)^(n + 1) / (pmDenom d n ω + s * φ ω)`. -/
noncomputable def gAPM (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) : ℝ :=
  rationalMapping d n (fun t ↦ pmDenom d n t + s * φ t) ω

theorem gAPM_def (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gAPM d s n φ ω = rationalMapping d n (fun t ↦ pmDenom d n t + s * φ t) ω := by rfl

@[simp, grind =] theorem gAPM_apply (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gAPM d s n φ ω = d + (ω - d) ^ (n + 1) / (pmDenom d n ω + s * φ ω) := by
  rw [gAPM_def, rationalMapping_def]

/-- Degeneration to classical `gPM` at `s = 0` identically on `ℝ`. -/
theorem gAPM_zero_s (d : ℝ) (n : ℕ) (φ : ℝ → ℝ) (ω : ℝ) :
    gAPM d 0 n φ ω = gPM d n ω := by
  rw [gAPM_apply, pmDenom_def, gPM_def, zero_mul, add_zero, div_inv_eq_mul]; ring

private noncomputable def pmDenomL (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  d ^ (n + 1) / ((n + 1 : ℝ) * ω + d)

private noncomputable def pmDenomR (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  (1 - d) ^ (n + 1) / ((n + 1 : ℝ) * (1 - ω) + (1 - d))

private lemma pmDenom_eq_left {d : ℝ} {n : ℕ} {ω : ℝ} (hn : Even n) (hω : ω ≤ d) :
    pmDenom d n ω = pmDenomL d n ω := by
  rw [pmDenom_def, pmC1_def, pmC2_def, pmDenomL]
  simp only [hω, ↓reduceIte, hn.neg_one_pow, one_mul]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmul : (n + 1 : ℝ) / d ^ (n + 1) * (ω + d / (n + 1 : ℝ)) =
      ((n + 1 : ℝ) * ω + d) / d ^ (n + 1) := by field_simp [hn1]
  rw [hmul, inv_div]

private lemma pmDenom_eq_right {d : ℝ} {n : ℕ} {ω : ℝ} (hω : d < ω) :
    pmDenom d n ω = pmDenomR d n ω := by
  rw [pmDenom_def, pmC1_def, pmC2_def, pmDenomR]
  simp only [not_le.mpr hω, ↓reduceIte]
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmul : -((n + 1 : ℝ) / (1 - d) ^ (n + 1)) * (ω + (d - (n + 2 : ℝ)) / (n + 1 : ℝ)) =
      ((n + 1 : ℝ) * (1 - ω) + (1 - d)) / (1 - d) ^ (n + 1) := by
    field_simp [hn1]; ring
  rw [hmul, inv_div]

private lemma pmDenomL_pos {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 < pmDenomL d n ω :=
  div_pos (pow_pos hd.1 _) (by positivity [hd.1])

private lemma pmDenomR_pos {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : ω ≤ 1) :
    0 < pmDenomR d n ω := by
  have hd1 : 0 < 1 - d := sub_pos.mpr hd.2
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω
  exact div_pos (pow_pos hd1 _) (by positivity)

private lemma pmDenomL_continuousOn {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ContinuousOn (pmDenomL d n) (Icc 0 d) := by
  refine continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
    fun t ht ↦ ?_
  have : 0 ≤ (n + 1 : ℝ) * t := mul_nonneg (by positivity) ht.1
  linarith [hd.1]

private lemma pmDenomR_continuousOn {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ContinuousOn (pmDenomR d n) (Icc d 1) := by
  refine continuousOn_const.div
    ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add continuousOn_const)
    fun t ht ↦ ?_
  have : 0 ≤ (n + 1 : ℝ) * (1 - t) := mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
  linarith [hd.2]

private lemma gAPM_eq_left {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ} {ω : ℝ} (hn : Even n) (hω : ω ≤ d) :
    gAPM d s n φ ω = rationalMapping d n (fun t ↦ pmDenomL d n t + s * φ t) ω := by
  rw [gAPM_def, rationalMapping_def, rationalMapping_def, pmDenom_eq_left hn hω]

private lemma gAPM_eq_right {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ} {ω : ℝ} (hω : d ≤ ω) :
    gAPM d s n φ ω = rationalMapping d n (fun t ↦ pmDenomR d n t + s * φ t) ω := by
  rcases lt_or_eq_of_le hω with hlt | rfl
  · rw [gAPM_def, rationalMapping_def, rationalMapping_def, pmDenom_eq_right hlt]
  · rw [gAPM_def, rationalMapping_at_target, rationalMapping_at_target]

/-- Strict positivity of the `gAPM` denominator on `[0, 1]` when `d ∈ (0, 1)`, `Even n`,
`0 ≤ s`, and `0 ≤ φ ω`. -/
theorem gAPM_denom_pos {d s ω : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hs : 0 ≤ s) (hφ : 0 ≤ φ ω)
    (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 < pmDenom d n ω + s * φ ω := by
  have hpm : 0 < pmDenom d n ω := by
    by_cases hle : ω ≤ d
    · rw [pmDenom_eq_left hn hle]; exact pmDenomL_pos hd n hω.1
    · rw [pmDenom_eq_right (not_le.mp hle)]; exact pmDenomR_pos hd n hω.2
  exact add_pos_of_pos_of_nonneg hpm (mul_nonneg hs hφ)

/-- `gAPM` maps `0` to `0` when `d ∈ (0, 1)`, `Even n`, and `φ 0 = 0`. -/
theorem gAPM_zero {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hφ0 : φ 0 = 0) :
    gAPM d s n φ 0 = 0 := by
  rw [gAPM_eq_left hn hd.1.le, rationalMapping_def, pmDenomL, hφ0]
  simp only [zero_sub, mul_zero, add_zero, zero_add]
  have hd0 : d ≠ 0 := hd.1.ne'
  have hdpow : d ^ n ≠ 0 := pow_ne_zero n hd0
  rw [show (-d) ^ (n + 1) = (-d) ^ n * (-d) from pow_succ (-d) n, hn.neg_pow, pow_succ]
  field_simp [hd0, hdpow]; ring

/-- `gAPM` fixes the target ideal weight `d`. -/
theorem gAPM_target (d s : ℝ) (n : ℕ) (φ : ℝ → ℝ) : gAPM d s n φ d = d := by
  rw [gAPM_def, rationalMapping_at_target]

/-- `gAPM` maps `1` to `1` when `d ∈ (0, 1)` and `φ 1 = 0`. -/
theorem gAPM_one {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hφ1 : φ 1 = 0) :
    gAPM d s n φ 1 = 1 := by
  rw [gAPM_eq_right hd.2.le, rationalMapping_def, pmDenomR, hφ1]
  simp only [sub_self, mul_zero, add_zero, zero_add]
  have hd1 : 1 - d ≠ 0 := (sub_pos.mpr hd.2).ne'
  have hdpow : (1 - d) ^ n ≠ 0 := pow_ne_zero n hd1
  rw [pow_succ]; field_simp [hd1, hdpow]; ring

private lemma pmDenomL_add_continuousOn {d s : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {φ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (fun t : ℝ ↦ pmDenomL d n t + s * φ t) (Icc 0 d) :=
  (pmDenomL_continuousOn hd n).add
    ((continuousOn_const (c := s)).mul (hφc.mono (Icc_subset_Icc_right hd.2.le)))

private lemma pmDenomR_add_continuousOn {d s : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {φ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (fun t : ℝ ↦ pmDenomR d n t + s * φ t) (Icc d 1) :=
  (pmDenomR_continuousOn hd n).add
    ((continuousOn_const (c := s)).mul (hφc.mono (Icc_subset_Icc_left hd.1.le)))

/-- Continuity of `gAPM d s n φ` on `[0, 1]` when `d ∈ (0, 1)`, `Even n`, `0 ≤ s`, and `φ` is
continuous and nonnegative on `[0, 1]`. -/
theorem gAPM_continuousOn {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hs : 0 ≤ s)
    (hφc : ContinuousOn φ (Icc 0 1)) (hφnn : ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φ ω) :
    ContinuousOn (gAPM d s n φ) (Icc 0 1) := by
  have hcL : ContinuousOn (gAPM d s n φ) (Icc 0 d) :=
    (rationalMapping_continuousOn (pmDenomL_add_continuousOn hd n hφc) fun t ht ↦
      (add_pos_of_pos_of_nonneg (pmDenomL_pos hd n ht.1)
        (mul_nonneg hs (hφnn t ⟨ht.1, ht.2.trans hd.2.le⟩))).ne').congr
      fun t ht ↦ gAPM_eq_left hn ht.2
  have hcR : ContinuousOn (gAPM d s n φ) (Icc d 1) :=
    (rationalMapping_continuousOn (pmDenomR_add_continuousOn hd n hφc) fun t ht ↦
      (add_pos_of_pos_of_nonneg (pmDenomR_pos hd n ht.2)
        (mul_nonneg hs (hφnn t ⟨hd.1.le.trans ht.1, ht.2⟩))).ne').congr
      fun t ht ↦ gAPM_eq_right ht.1
  rw [← Set.Icc_union_Icc_eq_Icc hd.1.le hd.2.le]
  exact hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc

private lemma hasDerivAt_pmDenomL {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivAt (pmDenomL d n)
      (-((n + 1 : ℝ) * d ^ (n + 1)) / ((n + 1 : ℝ) * ω + d) ^ 2) ω := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (n + 1 : ℝ) * t + d) (n + 1 : ℝ) ω := by
    simpa using ((hasDerivAt_id ω).const_mul (n + 1 : ℝ)).add_const d
  have hne : (n + 1 : ℝ) * ω + d ≠ 0 := by
    have : 0 ≤ (n + 1 : ℝ) * ω := by positivity
    linarith [hd.1]
  have hmul := (hlin.fun_inv hne).const_mul (d ^ (n + 1))
  convert hmul using 1
  · ext t; simp only [pmDenomL, div_eq_mul_inv]
  · ring

private lemma hasDerivAt_pmDenomR {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : ω ≤ 1) :
    HasDerivAt (pmDenomR d n)
      ((n + 1 : ℝ) * (1 - d) ^ (n + 1) / ((n + 1 : ℝ) * (1 - ω) + (1 - d)) ^ 2) ω := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (n + 1 : ℝ) * (1 - t) + (1 - d)) (-(n + 1 : ℝ)) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) ω := by
      simpa using (hasDerivAt_const ω (1 : ℝ)).fun_sub (hasDerivAt_id ω)
    convert (h1.const_mul (n + 1 : ℝ)).add_const (1 - d) using 1; ring
  have hne : (n + 1 : ℝ) * (1 - ω) + (1 - d) ≠ 0 := by
    have : 0 ≤ (n + 1 : ℝ) * (1 - ω) := mul_nonneg (by positivity) (sub_nonneg.mpr hω)
    linarith [hd.2]
  have hmul := (hlin.fun_inv hne).const_mul ((1 - d) ^ (n + 1))
  convert hmul using 1
  · ext t; simp only [pmDenomR, div_eq_mul_inv]
  · ring

private lemma pmDenomL_deriv_cond {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    (n + 1 : ℝ) * pmDenomL d n ω -
        (-((n + 1 : ℝ) * d ^ (n + 1)) / ((n + 1 : ℝ) * ω + d) ^ 2) * (ω - d) =
      (n + 1 : ℝ) * (n + 2 : ℝ) * d ^ (n + 1) * ω / ((n + 1 : ℝ) * ω + d) ^ 2 := by
  have : 0 ≤ (n + 1 : ℝ) * ω := by positivity
  have hne : (n + 1 : ℝ) * ω + d ≠ 0 := by linarith [hd.1]
  rw [pmDenomL]; field_simp [hne]; ring

private lemma pmDenomR_deriv_cond {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) {ω : ℝ} (hω : ω ≤ 1) :
    (n + 1 : ℝ) * pmDenomR d n ω -
        ((n + 1 : ℝ) * (1 - d) ^ (n + 1) / ((n + 1 : ℝ) * (1 - ω) + (1 - d)) ^ 2) * (ω - d) =
      (n + 1 : ℝ) * (n + 2 : ℝ) * (1 - d) ^ (n + 1) * (1 - ω) /
        ((n + 1 : ℝ) * (1 - ω) + (1 - d)) ^ 2 := by
  have : 0 ≤ (n + 1 : ℝ) * (1 - ω) := mul_nonneg (by positivity) (sub_nonneg.mpr hω)
  have hne : (n + 1 : ℝ) * (1 - ω) + (1 - d) ≠ 0 := by linarith [hd.2]
  rw [pmDenomR]; field_simp [hne]; ring

/-- The derivative of `gAPM d s n φ` at `0` vanishes when `d ∈ (0, 1)`, `Even n`, `φ 0 = 0`,
and `HasDerivAt φ 0 0`. -/
theorem hasDerivAt_gAPM_zero {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hφ0 : φ 0 = 0) (hd0 : HasDerivAt φ 0 0) :
    HasDerivAt (gAPM d s n φ) 0 0 := by
  have hD : HasDerivAt (fun t : ℝ ↦ pmDenomL d n t + s * φ t)
      (-((n + 1 : ℝ) * d ^ (n + 1)) / d ^ 2 + s * 0) 0 := by
    simpa using (hasDerivAt_pmDenomL hd n le_rfl).fun_add (hd0.const_mul s)
  have hD0 : pmDenomL d n 0 + s * φ 0 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pmDenomL_pos hd n le_rfl) (by simp [hφ0])).ne'
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD hD0
  have hcond := pmDenomL_deriv_cond hd n (ω := 0) le_rfl
  simp only [mul_zero, zero_add, zero_div] at hcond
  rw [show (0 - d) ^ n * ((n + 1 : ℝ) * (pmDenomL d n 0 + s * φ 0) -
      (-((n + 1 : ℝ) * d ^ (n + 1)) / d ^ 2 + s * 0) * (0 - d)) /
      (pmDenomL d n 0 + s * φ 0) ^ 2 = 0 by
    simp only [hφ0, mul_zero, add_zero]; rw [hcond, mul_zero, zero_div]] at hrat
  exact hrat.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hd.1) fun ω hω ↦ gAPM_eq_left hn hω.le)

/-- The derivative of `gAPM d s n φ` at `1` vanishes when `d ∈ (0, 1)`, `φ 1 = 0`, and
`HasDerivAt φ 0 1`. -/
theorem hasDerivAt_gAPM_one {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hφ1 : φ 1 = 0) (hd1 : HasDerivAt φ 0 1) :
    HasDerivAt (gAPM d s n φ) 0 1 := by
  have hD : HasDerivAt (fun t : ℝ ↦ pmDenomR d n t + s * φ t)
      ((n + 1 : ℝ) * (1 - d) ^ (n + 1) / (1 - d) ^ 2 + s * 0) 1 := by
    simpa using (hasDerivAt_pmDenomR hd n le_rfl).fun_add (hd1.const_mul s)
  have hD0 : pmDenomR d n 1 + s * φ 1 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pmDenomR_pos hd n le_rfl) (by simp [hφ1])).ne'
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD hD0
  have hcond := pmDenomR_deriv_cond hd n (ω := 1) le_rfl
  simp only [sub_self, mul_zero, zero_add, zero_div] at hcond
  rw [show (1 - d) ^ n * ((n + 1 : ℝ) * (pmDenomR d n 1 + s * φ 1) -
      ((n + 1 : ℝ) * (1 - d) ^ (n + 1) / (1 - d) ^ 2 + s * 0) * (1 - d)) /
      (pmDenomR d n 1 + s * φ 1) ^ 2 = 0 by
    simp only [hφ1, mul_zero, add_zero]; rw [hcond, mul_zero, zero_div]] at hrat
  exact hrat.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hd.2) fun ω hω ↦ gAPM_eq_right hω.le)

/-- Strict monotonicity of `gAPM d s n φ` on `[0, 1]` under `d ∈ (0, 1)`, `Even n`, `0 ≤ s`,
continuous nonnegative `φ` on `[0, 1]`, and the AIM differential condition. -/
theorem gAPM_strictMonoOn {d s : ℝ} {n : ℕ} {φ φ' : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hs : 0 ≤ s)
    (hφc : ContinuousOn φ (Icc 0 1)) (hφnn : ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φ ω)
    (hcond : SatisfiesAIMDiffCond φ φ' n d) :
    StrictMonoOn (gAPM d s n φ) (Icc 0 1) := by
  rw [SatisfiesAIMDiffCond_def] at hcond
  have hmL : StrictMonoOn (gAPM d s n φ) (Icc 0 d) := by
    refine (rationalMapping_strictMonoOn (pmDenomL_add_continuousOn hd n hφc)
      (fun ω hω ↦ add_pos_of_pos_of_nonneg (pmDenomL_pos hd n hω.1)
        (mul_nonneg hs (hφnn ω ⟨hω.1, hω.2.trans hd.2.le⟩))) fun ω hω _ ↦ ?_).congr
      fun ω hω ↦ (gAPM_eq_left hn hω.2).symm
    obtain ⟨hφd, hφcnd⟩ := hcond ω ⟨hω.1.le, hω.2.le.trans hd.2.le⟩
    let P' : ℝ := -((n + 1 : ℝ) * d ^ (n + 1)) / ((n + 1 : ℝ) * ω + d) ^ 2
    refine ⟨P' + s * φ' ω, (hasDerivAt_pmDenomL hd n hω.1.le).fun_add (hφd.const_mul s), ?_⟩
    rw [show (n + 1 : ℝ) * (pmDenomL d n ω + s * φ ω) - (P' + s * φ' ω) * (ω - d) =
        ((n + 1 : ℝ) * pmDenomL d n ω - P' * (ω - d)) +
          s * ((n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) by ring,
      pmDenomL_deriv_cond hd n hω.1.le]
    have hden : 0 < (n + 1 : ℝ) * ω + d := by positivity [hd.1, hω.1]
    exact mul_pos (hn.pow_pos (sub_ne_zero.mpr hω.2.ne)) (add_pos_of_pos_of_nonneg
      (div_pos (mul_pos (by positivity [hd.1]) hω.1) (sq_pos_of_pos hden)) (mul_nonneg hs hφcnd))
  have hmR : StrictMonoOn (gAPM d s n φ) (Icc d 1) := by
    refine (rationalMapping_strictMonoOn (pmDenomR_add_continuousOn hd n hφc)
      (fun ω hω ↦ add_pos_of_pos_of_nonneg (pmDenomR_pos hd n hω.2)
        (mul_nonneg hs (hφnn ω ⟨hd.1.le.trans hω.1, hω.2⟩))) fun ω hω _ ↦ ?_).congr
      fun ω hω ↦ (gAPM_eq_right hω.1).symm
    obtain ⟨hφd, hφcnd⟩ := hcond ω ⟨hd.1.le.trans hω.1.le, hω.2.le⟩
    let P' : ℝ := (n + 1 : ℝ) * (1 - d) ^ (n + 1) / ((n + 1 : ℝ) * (1 - ω) + (1 - d)) ^ 2
    refine ⟨P' + s * φ' ω, (hasDerivAt_pmDenomR hd n hω.2.le).fun_add (hφd.const_mul s), ?_⟩
    rw [show (n + 1 : ℝ) * (pmDenomR d n ω + s * φ ω) - (P' + s * φ' ω) * (ω - d) =
        ((n + 1 : ℝ) * pmDenomR d n ω - P' * (ω - d)) +
          s * ((n + 1 : ℝ) * φ ω - φ' ω * (ω - d)) by ring,
      pmDenomR_deriv_cond hd n hω.2.le]
    have hd1 : 0 < 1 - d := sub_pos.mpr hd.2
    have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
    exact mul_pos (hn.pow_pos (sub_ne_zero.mpr hω.1.ne')) (add_pos_of_pos_of_nonneg
      (div_pos (mul_pos (by positivity) h1ω) (by positivity)) (mul_nonneg hs hφcnd))
  rw [← Set.Icc_union_Icc_eq_Icc hd.1.le hd.2.le]
  exact hmL.union hmR (isGreatest_Icc hd.1.le) (isLeast_Icc hd.2.le)

/-- Local `(ω - d)^(n + 1)` asymptotic convergence of `gAPM d s n φ` around `d` when
`d ∈ (0, 1)`, `Even n`, `0 ≤ s`, and `0 ≤ φ` on `[0, 1]`. -/
theorem gAPM_sub_isBigO {d s : ℝ} {n : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hs : 0 ≤ s)
    (hφnn : ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φ ω) :
    (fun ω : ℝ ↦ gAPM d s n φ ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  let m : ℝ := min (d ^ n / (n + 2 : ℝ)) ((1 - d) ^ n / (n + 2 : ℝ))
  have hm_pos : 0 < m := lt_min (div_pos (pow_pos hd.1 n) (by positivity))
    (div_pos (pow_pos (sub_pos.mpr hd.2) n) (by positivity))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds hd.1 hd.2)
  simp_rw [gAPM_def]
  refine rationalMapping_sub_isBigO_of_lower_bound ⟨δ, hδ_pos, m, hm_pos, fun ω hω ↦ ?_⟩
  have hω_icc : ω ∈ Icc (0 : ℝ) 1 := hδ_sub (by simpa [Real.dist_eq] using hω)
  have hm_le_pm : m ≤ pmDenom d n ω := by
    by_cases hle : ω ≤ d
    · rw [pmDenom_eq_left hn hle, pmDenomL]
      have hden_pos : 0 < (n + 1 : ℝ) * ω + d := by positivity [hd.1, hω_icc.1]
      have hden_le : (n + 1 : ℝ) * ω + d ≤ (n + 2 : ℝ) * d := by nlinarith
      refine (min_le_left _ _).trans ?_
      rw [show d ^ n / (n + 2 : ℝ) = d ^ (n + 1) / ((n + 2 : ℝ) * d) by
        rw [pow_succ]; field_simp [hd.1.ne']]
      exact div_le_div_of_nonneg_left (by positivity [hd.1]) hden_pos hden_le
    · rw [pmDenom_eq_right (not_le.mp hle), pmDenomR]
      have hd1 : 0 < 1 - d := sub_pos.mpr hd.2
      have : 0 ≤ (n + 1 : ℝ) * (1 - ω) := mul_nonneg (by positivity) (sub_nonneg.mpr hω_icc.2)
      have hden_pos : 0 < (n + 1 : ℝ) * (1 - ω) + (1 - d) := by linarith
      have hden_le : (n + 1 : ℝ) * (1 - ω) + (1 - d) ≤ (n + 2 : ℝ) * (1 - d) := by nlinarith
      refine (min_le_right _ _).trans ?_
      rw [show (1 - d) ^ n / (n + 2 : ℝ) = (1 - d) ^ (n + 1) / ((n + 2 : ℝ) * (1 - d)) by
        rw [pow_succ]; field_simp [hd1.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hden_le : m ≤ pmDenom d n ω + s * φ ω := by linarith [mul_nonneg hs (hφnn ω hω_icc)]
  rwa [abs_of_pos (lt_of_lt_of_le hm_pos hden_le)]

private lemma contDiffAt_differentiableAt_iteratedDeriv {f : ℝ → ℝ} {d : ℝ} {k n : ℕ}
    (hcd : ContDiffAt ℝ n f d) (hk : k < n) :
    DifferentiableAt ℝ (iteratedDeriv k f) d := by
  obtain ⟨u, hu_nhds, hcd_on⟩ := hcd.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hdiff_on :
      DifferentiableOn ℝ (iteratedDerivWithin k f (Metric.ball d r)) (Metric.ball d r) :=
    (hcd_on.mono hr_sub).differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk)
      Metric.isOpen_ball.uniqueDiffOn
  have hd_mem : d ∈ Metric.ball d r := Metric.mem_ball_self hr_pos
  exact ((hdiff_on d hd_mem).differentiableAt
    (Metric.isOpen_ball.mem_nhds hd_mem)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hd_mem) fun x hx ↦
      (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx).symm)

private lemma iteratedDeriv_piecewise_at_nhds {f fL fR : ℝ → ℝ} {d : ℝ} {n : ℕ}
    (hL : ∀ x ≤ d, f x = fL x) (hR : ∀ x ≥ d, f x = fR x)
    (hcdL : ContDiffAt ℝ n fL d) (hcdR : ContDiffAt ℝ n fR d)
    (hmatch : ∀ k ≤ n, iteratedDeriv k fL d = iteratedDeriv k fR d) :
    ∀ k ≤ n, iteratedDeriv k f d = iteratedDeriv k fL d := by
  intro k hk
  induction k with
  | zero => simp [hL d le_rfl]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hdk : iteratedDeriv k f d = iteratedDeriv k fL d := ih hk_le
    have hEqL : Set.EqOn (iteratedDeriv k f) (iteratedDeriv k fL) (Iic d) := fun x hx ↦ by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact Filter.EventuallyEq.iteratedDeriv_eq k
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ hL t ht.le)
      · exact hdk
    have hEqR : Set.EqOn (iteratedDeriv k f) (iteratedDeriv k fR) (Ici d) := fun x hx ↦ by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact Filter.EventuallyEq.iteratedDeriv_eq k
          (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun t ht ↦ hR t ht.le)
      · exact hdk.trans (hmatch k hk_le)
    have hdL : HasDerivAt (iteratedDeriv k fL) (iteratedDeriv (k + 1) fL d) d := by
      rw [iteratedDeriv_succ]
      exact (contDiffAt_differentiableAt_iteratedDeriv hcdL hk).hasDerivAt
    have hdR : HasDerivAt (iteratedDeriv k fR) (iteratedDeriv (k + 1) fL d) d := by
      rw [hmatch (k + 1) hk, iteratedDeriv_succ]
      exact (contDiffAt_differentiableAt_iteratedDeriv hcdR hk).hasDerivAt
    have huni : HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k + 1) fL d) univ d := by
      rw [← Iic_union_Ici (a := d)]
      exact (hdL.hasDerivWithinAt.congr hEqL hdk).union
        (hdR.hasDerivWithinAt.congr hEqR (hdk.trans (hmatch k hk_le)))
    rw [hasDerivWithinAt_univ] at huni; rw [iteratedDeriv_succ, huni.deriv]

/-- Vanishing of higher derivatives `1 ≤ j ≤ n` of `gAPM d s n φ` at the target weight `d`
when `d ∈ (0, 1)`, `Even n`, `0 ≤ s`, `0 ≤ φ d`, and `φ` is `C^n` at `d`. -/
theorem iteratedDeriv_gAPM_target {d s : ℝ} {n j : ℕ} {φ : ℝ → ℝ}
    (hd : d ∈ Ioo (0 : ℝ) 1) (hn : Even n) (hs : 0 ≤ s) (hφnn : 0 ≤ φ d)
    (hcd : ContDiffAt ℝ n φ d) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gAPM d s n φ) d = 0 := by
  let DL : ℝ → ℝ := fun t ↦ pmDenomL d n t + s * φ t
  let DR : ℝ → ℝ := fun t ↦ pmDenomR d n t + s * φ t
  have hDL_cd : ContDiffAt ℝ n DL d :=
    (contDiffAt_const.div ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
      (by positivity [hd.1])).add (contDiffAt_const.mul hcd)
  have hDR_cd : ContDiffAt ℝ n DR d :=
    (contDiffAt_const.div ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).add
      contDiffAt_const) (by have := sub_pos.mpr hd.2; positivity)).add
      (contDiffAt_const.mul hcd)
  have hgcd : ∀ {D : ℝ → ℝ}, ContDiffAt ℝ n D d → 0 < D d →
      ContDiffAt ℝ n (rationalMapping d n D) d ∧
        (∀ k ≤ n, 1 ≤ k → iteratedDeriv k (rationalMapping d n D) d = 0) := by
    intro D hDc hDp
    have hg : rationalMapping d n D = fun t ↦ d + (t - d) ^ (n + 1) / D t :=
      funext (rationalMapping_def d n D)
    exact ⟨hg ▸ contDiffAt_const.add
      (((contDiffAt_id.sub contDiffAt_const).pow (n + 1)).div hDc hDp.ne'),
      fun k hk1 hk2 ↦ iteratedDeriv_rationalMapping_eq_zero hDc hDp.ne' hk2 hk1⟩
  obtain ⟨hgL_cd, hL_deriv⟩ := hgcd hDL_cd
    (add_pos_of_pos_of_nonneg (pmDenomL_pos hd n hd.1.le) (mul_nonneg hs hφnn))
  obtain ⟨hgR_cd, hR_deriv⟩ := hgcd hDR_cd
    (add_pos_of_pos_of_nonneg (pmDenomR_pos hd n hd.2.le) (mul_nonneg hs hφnn))
  have hmatch : ∀ k ≤ n, iteratedDeriv k (rationalMapping d n DL) d =
      iteratedDeriv k (rationalMapping d n DR) d := fun k hk ↦ by
    cases k with
    | zero => simp
    | succ k => rw [hL_deriv (k + 1) hk (Nat.succ_pos k), hR_deriv (k + 1) hk (Nat.succ_pos k)]
  rw [iteratedDeriv_piecewise_at_nhds (fun x hx ↦ gAPM_eq_left hn hx)
    (fun x hx ↦ gAPM_eq_right hx) hgL_cd hgR_cd hmatch j hjn, hL_deriv j hjn hj1]

/-- Asymptotic target convergence as `s → ∞`: whenever `0 < φ ω`, `gAPM d s n φ ω → d` as
`s → ∞`. -/
theorem gAPM_tendsto_target_of_s_tendsto {d : ℝ} {n : ℕ} {φ : ℝ → ℝ} {ω : ℝ} (hφ : 0 < φ ω) :
    Tendsto (fun s : ℝ ↦ gAPM d s n φ ω) atTop (𝓝 d) := by
  have hden : Tendsto (fun s : ℝ ↦ pmDenom d n ω + s * φ ω) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hφ)
  have hlim :
      Tendsto (fun s : ℝ ↦ d + (ω - d) ^ (n + 1) * (pmDenom d n ω + s * φ ω)⁻¹)
        atTop (𝓝 (d + (ω - d) ^ (n + 1) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden))
  simp only [mul_zero, add_zero, ← div_eq_mul_inv] at hlim
  exact hlim.congr (fun s ↦ (gAPM_apply d s n φ ω).symm)

end AdaptivePMMapping

/-! ### 3. `WENO-APMS`, `WENO-APMA`, and Fifth-Order Convergence -/

section APMSSpecializations

open NumericalAnalysis

/-- Symmetric adaptive WENO-PM mapping function `g_APMS` using `phiSymm χ 2`. -/
noncomputable def gAPMS (d s : ℝ) (n : ℕ) (χ : ℝ) (ω : ℝ) : ℝ :=
  gAPM d s n (phiSymm χ 2) ω

theorem gAPMS_def (d s : ℝ) (n : ℕ) (χ : ℝ) (ω : ℝ) :
    gAPMS d s n χ ω = gAPM d s n (phiSymm χ 2) ω := by rfl

/-- Asymmetric adaptive WENO-PM mapping function `g_APMA` using `phiAsymm χ 2`. -/
noncomputable def gAPMA (d s : ℝ) (n : ℕ) (χ : ℝ) (ω : ℝ) : ℝ :=
  gAPM d s n (phiAsymm χ 2) ω

theorem gAPMA_def (d s : ℝ) (n : ℕ) (χ : ℝ) (ω : ℝ) :
    gAPMA d s n χ ω = gAPM d s n (phiAsymm χ 2) ω := by rfl

private lemma phiSymm_nonneg_Icc {χ : ℝ} (hχ0 : 0 ≤ χ) :
    ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ phiSymm χ 2 ω := fun ω _ ↦ by rw [phiSymm_def]; positivity

private lemma phiAsymm_nonneg_Icc {χ : ℝ} (hχ : -1 < χ) :
    ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ phiAsymm χ 2 ω := fun ω hω ↦ by
  rw [phiAsymm_def]
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  have h1χ : 0 ≤ 1 + χ := by linarith
  have hω0 : 0 ≤ ω := hω.1
  have h1 : 0 ≤ 1 + χ * ω := by rw [show 1 + χ * ω = (1 - ω) + (1 + χ) * ω by ring]; positivity
  exact mul_nonneg h1 (sq_nonneg _)

/-- Strict monotonicity of `gAPMS` on `[0, 1]` for `0 ≤ χ ≤ 100`, `n ∈ {4, 6}`,
`d ∈ {1/10, 3/5, 3/10}`, and `0 ≤ s`. -/
theorem gAPMS_strictMonoOn {χ s : ℝ} (hχ0 : 0 ≤ χ) (hχ100 : χ ≤ 100)
    {n : ℕ} (hn : n ∈ ({4, 6} : Set ℕ)) {d : ℝ} (hd : d ∈ ({1 / 10, 3 / 5, 3 / 10} : Set ℝ))
    (hs : 0 ≤ s) : StrictMonoOn (gAPMS d s n χ) (Icc 0 1) := by
  have hd_ioo : d ∈ Ioo (0 : ℝ) 1 := by
    rcases hd with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hnEven : Even n := by rcases hn with rfl | rfl <;> [exact ⟨2, by ring⟩; exact ⟨3, by ring⟩]
  have hcont : ContinuousOn (phiSymm χ 2) (Icc 0 1) := by
    rw [show phiSymm χ 2 = fun ω ↦ (1 + χ * (ω - 1 / 2) ^ 2) * (ω * (1 - ω)) ^ 2 from
      funext (phiSymm_def χ 2)]; fun_prop
  rw [show gAPMS d s n χ = gAPM d s n (phiSymm χ 2) from funext (gAPMS_def d s n χ)]
  exact gAPM_strictMonoOn hd_ioo hnEven hs hcont (phiSymm_nonneg_Icc hχ0)
    (phiSymm_satisfiesAIMDiffCond hχ0 hχ100 hn hd)

/-- Strict monotonicity of `gAPMA` on `[0, 1]` for all `-1 < χ`, even `2 ≤ n`, `d ∈ (0, 1)`,
and `0 ≤ s`. -/
theorem gAPMA_strictMonoOn {χ s : ℝ} (hχ : -1 < χ) {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s) : StrictMonoOn (gAPMA d s n χ) (Icc 0 1) := by
  have hcont : ContinuousOn (phiAsymm χ 2) (Icc 0 1) := by
    rw [show phiAsymm χ 2 = fun ω ↦ (1 + χ * ω) * (ω * (1 - ω)) ^ 2 from
      funext (phiAsymm_def χ 2)]; fun_prop
  rw [show gAPMA d s n χ = gAPM d s n (phiAsymm χ 2) from funext (gAPMA_def d s n χ)]
  exact gAPM_strictMonoOn hd hn hs hcont (phiAsymm_nonneg_Icc hχ)
    (phiAsymm_satisfiesAIMDiffCond_kappa_two hχ hn2 hd)

/-- Fifth-order critical-point accuracy of generalized `WENO-APM` for nonnegative local operators
`φPos, φNeg` on `[0, 1]`, even `2 ≤ n`, and `0 ≤ sPos, sNeg`. -/
theorem wenoAPM_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {sPos sNeg : ℝ} {n : ℕ} {φPos φNeg : Fin 3 → ℝ → ℝ}
    (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    (hφPos : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φPos k ω)
    (hφNeg : ∀ k : Fin 3, ∀ ω ∈ Icc (0 : ℝ) 1, 0 ≤ φNeg k ω)
    (hωPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPM (weno5LinearWeight k) sPos n (φPos k)) (ωPos h))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPM (weno5LinearWeight k) sNeg n (φNeg k)) (ωNeg h))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hd : ∀ k : Fin 3, weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    fin_cases k <;> norm_num
  exact mappedWeno5_fifth_order_of_order_one hf hn2 hωPos hωNeg
    (fun k ↦ gAPM_sub_isBigO (hd k) hnEven hsPos (hφPos k))
    (fun k ↦ gAPM_sub_isBigO (hd k) hnEven hsNeg (hφNeg k))

/-- Fifth-order critical-point accuracy of `WENO-APMS` for `0 ≤ χ`, even `2 ≤ n` (in particular
`n = 4` or `n = 6`), and `0 ≤ sPos, sNeg`. -/
theorem wenoAPMS_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ} {n : ℕ}
    (hχ0 : 0 ≤ χ) (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    (hωPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k) sPos n χ) (ωPos h))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMS (weno5LinearWeight k) sNeg n χ) (ωNeg h))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  wenoAPM_fifth_order hf hnEven hn2 hsPos hsNeg
    (fun _ ↦ phiSymm_nonneg_Icc hχ0) (fun _ ↦ phiSymm_nonneg_Icc hχ0) hωPos hωNeg

/-- Fifth-order critical-point accuracy of `WENO-APMA` for `-1 < χ`, even `2 ≤ n`, and
`0 ≤ sPos, sNeg`. -/
theorem wenoAPMA_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {χ sPos sNeg : ℝ} {n : ℕ}
    (hχ : -1 < χ) (hnEven : Even n) (hn2 : 2 ≤ n) (hsPos : 0 ≤ sPos) (hsNeg : 0 ≤ sNeg)
    (hωPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k) sPos n χ) (ωPos h))
            (weno5Stencil f x h) -
          weno5Recon (mappedWeights (fun k ↦ gAPMA (weno5LinearWeight k) sNeg n χ) (ωNeg h))
            (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  wenoAPM_fifth_order hf hnEven hn2 hsPos hsNeg
    (fun _ ↦ phiAsymm_nonneg_Icc hχ) (fun _ ↦ phiAsymm_nonneg_Icc hχ) hωPos hωNeg

end APMSSpecializations

end Papers.arxiv_2209_13087
