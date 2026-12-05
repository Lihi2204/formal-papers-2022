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

public import Papers.arxiv_2209_13087.MappedFramework

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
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
# Classical Mapped WENO Schemes (WENO-M, WENO-PM, WENO-IM, WENO-RM, WENO-AIM)

Formalization of the five classical mapped WENO weight-mapping functions from Sections 2.2–2.6 of
`template.tex` (`arXiv:2209.13087`), establishing positivity,
fixed points, monotonicity, endpoint and target-weight derivatives, local asymptotic order near
the ideal linear weights, and fifth-order critical-point accuracy via
`mappedWeno5_fifth_order_of_order_one`.

## Main declarations

* **WENO-M**: `Papers.arxiv_2209_13087.gM`, `gM_denom_pos`, `gM_eq_rational`, `gM_zero`,
  `gM_target`, `gM_one`, `gM_strictMonoOn`, `gM_pos_on_Ioc`, `iteratedDeriv_gM_target_one`,
  `iteratedDeriv_gM_target_two`, `gM_sub_isBigO`, `wenoM_fifth_order`.
* **WENO-PM**: `Papers.arxiv_2209_13087.pmC1`, `pmC2`, `gPM`, `gPM_continuousOn`,
  `gPM_strictMonoOn`, `gPM_zero`, `gPM_target`, `gPM_one`, `hasDerivAt_gPM_zero`,
  `hasDerivAt_gPM_one`, `gPM_sub_isBigO`, `iteratedDeriv_gPM_target`, `wenoPM_fifth_order`.
* **WENO-IM**: `Papers.arxiv_2209_13087.gIMRaw`, `gIM`, `gIM_denom_pos`, `gIM_eq_rational`,
  `gIM_zero`, `gIM_target`, `gIM_one`, `gIM_strictMonoOn`, `iteratedDeriv_gIM_target`,
  `hasDerivAt_gIM_zero`, `hasDerivAt_gIM_one`, `gIM_sub_isBigO`, `wenoIM_fifth_order`.
* **WENO-RM**: `Papers.arxiv_2209_13087.rmCoeff`, `rmDenomPoly`, `gRM`, `gRM_zero`,
  `gRM_target`, `gRM_one`, `gRM_monotoneOn`, `iteratedDeriv_gRM_zero`,
  `iteratedDeriv_gRM_target`, `iteratedDeriv_gRM_one`, `gRM_sub_isBigO`, `wenoRM_fifth_order`,
  together with explicit positivity, derivative monotonicity condition, and fifth-order accuracy
  for `WENO-RM260` (`m = 2`, `n = 6`, `τ = 0`) at the ideal WENO5 linear weights.
* **WENO-AIM**: `Papers.arxiv_2209_13087.aimLambda`, `sAIM`, `gAIM`, `gAIM_denom_pos`,
  `gAIM_zero`, `gAIM_target`, `gAIM_one`, `gAIM_strictMonoOn`, `hasDerivAt_gAIM_zero`,
  `hasDerivAt_gAIM_one`, `iteratedDeriv_gAIM_target`, `gAIM_sub_isBigO`, `wenoAIM_fifth_order`.

## Source correspondence

Formalizes Sections 2.2–2.6 of `template.tex` (`arXiv:2209.13087`).

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in the source equations (`m` vs. `n` in
WENO-IM, endpoint derivative mismatch for WENO-IM, monotonicity and parameter conditions in
WENO-RM, and target vs. zero typo in WENO-AIM).
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### Shared Private Helpers -/

private lemma weno5LinearWeight_mem_Ioo (k : Fin 3) :
    NumericalAnalysis.weno5LinearWeight k ∈ Ioo (0 : ℝ) 1 := by
  fin_cases k <;> norm_num

private lemma rational_eq_of_eventuallyEq_zero_deriv {g r : ℝ → ℝ} {d : ℝ} {j : ℕ}
    (hEq : g =ᶠ[𝓝 d] r) (hr : iteratedDeriv j r d = 0) : iteratedDeriv j g d = 0 :=
  (Filter.EventuallyEq.iteratedDeriv_eq j hEq).trans hr

private lemma iteratedDeriv_poly_zero_term (c : ℕ → ℝ) (N k : ℕ) :
    iteratedDeriv k (fun ω : ℝ ↦ ∑ i ∈ Finset.range N, c i * ω ^ i) 0 =
      if k < N then (k.factorial : ℝ) * c k else 0 := by
  rw [iteratedDeriv_fun_sum fun i _ ↦ (contDiff_const.mul (contDiff_id.pow i)).contDiffAt]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  by_cases hk : k < N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single k]
    · simp [Nat.descFactorial_self]; ring
    · intro i hi hik
      obtain hlt | hgt := lt_or_gt_of_ne hik
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · have hne : i - k ≠ 0 := Nat.sub_ne_zero_of_lt hgt
        simp [zero_pow hne]
    · intro hkn; exact absurd (Finset.mem_range.mpr hk) hkn
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hik : i < k := lt_of_lt_of_le hiN (not_lt.mp hk)
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hik]

private lemma iteratedDeriv_sub_pow_at (d ω : ℝ) (j m : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (t - d) ^ m) ω =
      (m.descFactorial j : ℝ) * (ω - d) ^ (m - j) := by
  have hcomp := congrFun (iteratedDeriv_comp_sub_const j (fun t : ℝ ↦ t ^ m) d) ω
  simpa [iteratedDeriv_pow] using hcomp

private lemma iteratedDeriv_piecewise_at {f fL fR : ℝ → ℝ} {d : ℝ} {n : ℕ}
    (hL : ∀ x ≤ d, f x = fL x) (hR : ∀ x ≥ d, f x = fR x)
    (hcdL : ContDiff ℝ n fL) (hcdR : ContDiff ℝ n fR)
    (hmatch : ∀ k ≤ n, iteratedDeriv k fL d = iteratedDeriv k fR d) :
    ∀ k ≤ n, iteratedDeriv k f d = iteratedDeriv k fL d := by
  intro k hk
  induction k with
  | zero => simp [hL d le_rfl]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hdk : iteratedDeriv k f d = iteratedDeriv k fL d := ih hk_le
    have hEqL : Set.EqOn (iteratedDeriv k f) (iteratedDeriv k fL) (Iic d) := by
      intro x hx
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact (Filter.EventuallyEq.iteratedDeriv_eq k
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ hL t ht.le))
      · exact hdk
    have hEqR : Set.EqOn (iteratedDeriv k f) (iteratedDeriv k fR) (Ici d) := by
      intro x hx
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact (Filter.EventuallyEq.iteratedDeriv_eq k
          (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun t ht ↦ hR t ht.le))
      · exact hdk.trans (hmatch k hk_le)
    have hdL : HasDerivAt (iteratedDeriv k fL) (iteratedDeriv (k + 1) fL d) d := by
      rw [iteratedDeriv_succ]
      exact (hcdL.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt.hasDerivAt
    have hdR : HasDerivAt (iteratedDeriv k fR) (iteratedDeriv (k + 1) fL d) d := by
      rw [hmatch (k + 1) hk, iteratedDeriv_succ]
      exact (hcdR.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt.hasDerivAt
    have hwL : HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k + 1) fL d) (Iic d) d :=
      hdL.hasDerivWithinAt.congr hEqL hdk
    have hwR : HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k + 1) fL d) (Ici d) d :=
      hdR.hasDerivWithinAt.congr hEqR (hdk.trans (hmatch k hk_le))
    have huni : HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k + 1) fL d) univ d := by
      rw [← Iic_union_Ici (a := d)]
      exact hwL.union hwR
    rw [hasDerivWithinAt_univ] at huni
    rw [iteratedDeriv_succ, huni.deriv]

/-! ### 1. WENO-M Mapping Function -/

section WenoM

/-- Henrick–Aslam–Powers WENO-M mapping function
`g_M(ω) = ω (d + d^2 - 3 d ω + ω^2) / (d^2 + ω (1 - 2 d))`. -/
noncomputable def gM (d ω : ℝ) : ℝ :=
  ω * (d + d ^ 2 - 3 * d * ω + ω ^ 2) / (d ^ 2 + ω * (1 - 2 * d))

theorem gM_def (d ω : ℝ) :
    gM d ω = ω * (d + d ^ 2 - 3 * d * ω + ω ^ 2) / (d ^ 2 + ω * (1 - 2 * d)) := by rfl

/-- Positivity of the WENO-M denominator on `[0, 1]` when `d ∈ (0, 1)`. -/
theorem gM_denom_pos {d ω : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 < d ^ 2 + ω * (1 - 2 * d) := by
  have hid : d ^ 2 + ω * (1 - 2 * d) = d ^ 2 * (1 - ω) + ω * (1 - d) ^ 2 := by ring
  rw [hid]
  have h1 : 0 ≤ d ^ 2 * (1 - ω) := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hω.2)
  have h2 : 0 ≤ ω * (1 - d) ^ 2 := mul_nonneg hω.1 (sq_nonneg _)
  rcases eq_or_lt_of_le hω.1 with rfl | hω0
  · positivity [hd.1]
  · have hpos : 0 < ω * (1 - d) ^ 2 := mul_pos hω0 (sq_pos_of_pos (sub_pos.mpr hd.2))
    linarith

/-- Equivalence between `gM d ω` and `rationalMapping d 2 (fun t ↦ d ^ 2 + t * (1 - 2 * d)) ω`
whenever the denominator is nonzero. -/
theorem gM_eq_rational {d ω : ℝ} (hden : d ^ 2 + ω * (1 - 2 * d) ≠ 0) :
    gM d ω = rationalMapping d 2 (fun t : ℝ ↦ d ^ 2 + t * (1 - 2 * d)) ω := by
  rw [gM_def, rationalMapping_def]
  symm
  rw [add_div' _ _ _ hden, div_eq_div_iff hden hden]
  ring

/-- `gM` vanishes at `0`. -/
@[simp] theorem gM_zero (d : ℝ) : gM d 0 = 0 := by simp [gM_def]

/-- `gM` fixes the ideal weight `d ∈ (0, 1)`. -/
theorem gM_target {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) : gM d d = d := by
  have hden := (gM_denom_pos hd ⟨hd.1.le, hd.2.le⟩).ne'
  rw [gM_eq_rational hden, rationalMapping_at_target]

/-- `gM` fixes `1` when `d ∈ (0, 1)`. -/
theorem gM_one {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) : gM d 1 = 1 := by
  have hden := (gM_denom_pos hd (right_mem_Icc.mpr zero_le_one)).ne'
  rw [gM_def, div_eq_iff hden]; ring

/-- Strict monotonicity of `gM d` on `[0, 1]` for `d ∈ (0, 1)`. -/
theorem gM_strictMonoOn {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) : StrictMonoOn (gM d) (Icc 0 1) := by
  let D : ℝ → ℝ := fun t ↦ d ^ 2 + t * (1 - 2 * d)
  have hrat : StrictMonoOn (rationalMapping d 2 D) (Icc 0 1) := by
    refine rationalMapping_strictMonoOn (by fun_prop) (fun ω hω ↦ gM_denom_pos hd hω) ?_
    intro ω hω hne
    refine ⟨1 - 2 * d, ?_, ?_⟩
    · have h1 : HasDerivAt D (1 - 2 * d) ω := by
        simpa [D] using ((hasDerivAt_id ω).mul_const (1 - 2 * d)).const_add (d ^ 2)
      exact h1
    · have hid : ((2 : ℕ) + 1 : ℝ) * D ω - (1 - 2 * d) * (ω - d) =
          (1 - ω) * (d * (1 + d)) + ω * ((1 - d) * (2 - d)) := by
        simp only [D]; norm_num; ring
      have hlin : 0 < (1 - ω) * (d * (1 + d)) + ω * ((1 - d) * (2 - d)) := by
        have h1 : 0 < (1 - ω) * (d * (1 + d)) :=
          mul_pos (sub_pos.mpr hω.2) (mul_pos hd.1 (by linarith [hd.1]))
        have h2 : 0 ≤ ω * ((1 - d) * (2 - d)) :=
          mul_nonneg hω.1.le (mul_nonneg (sub_pos.mpr hd.2).le (by linarith [hd.2]))
        linarith
      rw [hid]
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hlin
  intro u hu v hv huv
  rw [gM_eq_rational (gM_denom_pos hd hu).ne', gM_eq_rational (gM_denom_pos hd hv).ne']
  exact hrat hu hv huv

/-- Positivity of `gM d` on `(0, 1]` when `d ∈ (0, 1)`. -/
theorem gM_pos_on_Ioc {d ω : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hω : ω ∈ Ioc (0 : ℝ) 1) :
    0 < gM d ω := by
  rw [← gM_zero d]
  exact gM_strictMonoOn hd (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hω) hω.1

private lemma gM_eventuallyEq_rational {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    gM d =ᶠ[𝓝 d] rationalMapping d 2 (fun t : ℝ ↦ d ^ 2 + t * (1 - 2 * d)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ d ^ 2 + t * (1 - 2 * d)) d := by fun_prop
  have hne : d ^ 2 + d * (1 - 2 * d) ≠ 0 := (gM_denom_pos hd ⟨hd.1.le, hd.2.le⟩).ne'
  filter_upwards [hcont.eventually_ne hne] with ω hω
  exact gM_eq_rational hω

/-- First derivative of `gM d` vanishes at `d ∈ (0, 1)`. -/
theorem iteratedDeriv_gM_target_one {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 1 (gM d) d = 0 := by
  refine rational_eq_of_eventuallyEq_zero_deriv (gM_eventuallyEq_rational hd) ?_
  exact iteratedDeriv_rationalMapping_eq_zero (by fun_prop)
    (gM_denom_pos hd ⟨hd.1.le, hd.2.le⟩).ne' le_rfl (by omega)

/-- Second derivative of `gM d` vanishes at `d ∈ (0, 1)`. -/
theorem iteratedDeriv_gM_target_two {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (gM d) d = 0 := by
  refine rational_eq_of_eventuallyEq_zero_deriv (gM_eventuallyEq_rational hd) ?_
  exact iteratedDeriv_rationalMapping_eq_zero (by fun_prop)
    (gM_denom_pos hd ⟨hd.1.le, hd.2.le⟩).ne' (by omega) le_rfl

/-- Cubic local asymptotic bound `gM d ω - d = O((ω - d)^3)` as `ω → d`. -/
theorem gM_sub_isBigO {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) :
    (fun ω : ℝ ↦ gM d ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ 3) := by
  have hrat := rationalMapping_sub_isBigO (d := d) (n := 2)
    (D := fun t : ℝ ↦ d ^ 2 + t * (1 - 2 * d)) (by fun_prop)
    (gM_denom_pos hd ⟨hd.1.le, hd.2.le⟩).ne'
  refine hrat.congr' ?_ EventuallyEq.rfl
  filter_upwards [gM_eventuallyEq_rational hd] with ω hω
  rw [hω]

/-- Fifth-order accuracy of WENO-M at critical points from `O(h)` raw-weight convergence. -/
theorem wenoM_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gM (NumericalAnalysis.weno5LinearWeight k)) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gM (NumericalAnalysis.weno5LinearWeight k)) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf (n := 2) le_rfl hωPos hωNeg
    (fun k ↦ gM_sub_isBigO (weno5LinearWeight_mem_Ioo k))
    (fun k ↦ gM_sub_isBigO (weno5LinearWeight_mem_Ioo k))

end WenoM

/-! ### 2. WENO-PM Mapping Function -/

section WenoPM

/-- Piecewise leading coefficient `c_1` of the WENO-PM mapping function. -/
noncomputable def pmC1 (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  if ω ≤ d then (-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)
  else -((n + 1 : ℝ) / (1 - d) ^ (n + 1))

theorem pmC1_def (d : ℝ) (n : ℕ) (ω : ℝ) :
    pmC1 d n ω =
      if ω ≤ d then (-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)
      else -((n + 1 : ℝ) / (1 - d) ^ (n + 1)) := by rfl

/-- Piecewise shift coefficient `c_2` of the WENO-PM mapping function. -/
noncomputable def pmC2 (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  if ω ≤ d then d / (n + 1 : ℝ) else (d - (n + 2 : ℝ)) / (n + 1 : ℝ)

theorem pmC2_def (d : ℝ) (n : ℕ) (ω : ℝ) :
    pmC2 d n ω = if ω ≤ d then d / (n + 1 : ℝ) else (d - (n + 2 : ℝ)) / (n + 1 : ℝ) := by rfl

/-- Feng–Hu–Wang WENO-PM piecewise polynomial mapping function
`g_PM(ω; n) = c_1 (ω - d)^(n + 1) (ω + c_2) + d`. -/
noncomputable def gPM (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  pmC1 d n ω * (ω - d) ^ (n + 1) * (ω + pmC2 d n ω) + d

theorem gPM_def (d : ℝ) (n : ℕ) (ω : ℝ) :
    gPM d n ω = pmC1 d n ω * (ω - d) ^ (n + 1) * (ω + pmC2 d n ω) + d := by rfl

private noncomputable def gPMLeft (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)) * (ω - d) ^ (n + 1) * (ω + d / (n + 1 : ℝ)) + d

private noncomputable def gPMRight (d : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  -((n + 1 : ℝ) / (1 - d) ^ (n + 1)) * (ω - d) ^ (n + 1) *
    (ω + (d - (n + 2 : ℝ)) / (n + 1 : ℝ)) + d

private lemma gPM_eq_left {d : ℝ} {n : ℕ} {ω : ℝ} (hω : ω ≤ d) :
    gPM d n ω = gPMLeft d n ω := by
  simp [gPM_def, pmC1_def, pmC2_def, gPMLeft, hω]

private lemma gPM_eq_right {d : ℝ} {n : ℕ} {ω : ℝ} (hω : d ≤ ω) :
    gPM d n ω = gPMRight d n ω := by
  rcases lt_or_eq_of_le hω with hlt | rfl
  · have hnot : ¬ω ≤ d := not_le.mpr hlt
    simp [gPM_def, pmC1_def, pmC2_def, gPMRight, hnot]
  · simp [gPM_def, gPMRight]

private lemma hasDerivAt_gPMLeft (d : ℝ) (n : ℕ) (ω : ℝ) :
    HasDerivAt (gPMLeft d n)
      (((n + 1 : ℝ) * (n + 2 : ℝ) / d ^ (n + 1)) * (d - ω) ^ n * ω) ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - d) ^ (n + 1))
      ((n + 1 : ℝ) * (ω - d) ^ n) ω := by
    simpa [mul_one] using ((hasDerivAt_id ω).sub_const d).fun_pow (n + 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ t + d / (n + 1 : ℝ)) 1 ω :=
    (hasDerivAt_id ω).add_const (d / (n + 1 : ℝ))
  have hprod := ((h1.mul h2).const_mul ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1))).add_const d
  have hfn : (fun t : ℝ ↦ ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)) *
      ((fun s : ℝ ↦ (s - d) ^ (n + 1)) * (fun s : ℝ ↦ s + d / (n + 1 : ℝ))) t + d) =
      gPMLeft d n := by
    ext t; simp only [Pi.mul_apply, gPMLeft]; ring
  rw [hfn] at hprod
  convert hprod using 1
  have hn1 : ((n + 1 : ℝ) ≠ 0) := by positivity
  have hpow : (-1 : ℝ) ^ n * (ω - d) ^ n = (d - ω) ^ n := by
    rw [← mul_pow]; congr 1; ring
  calc ((n + 1 : ℝ) * (n + 2 : ℝ) / d ^ (n + 1)) * (d - ω) ^ n * ω
      = ((n + 1 : ℝ) * (n + 2 : ℝ) / d ^ (n + 1)) * ((-1 : ℝ) ^ n * (ω - d) ^ n) * ω := by
        rw [hpow]
    _ = ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)) *
          ((n + 1 : ℝ) * (ω - d) ^ n * (ω + d / (n + 1 : ℝ)) + (ω - d) ^ (n + 1) * 1) := by
        rw [pow_succ]; field_simp [hn1]; ring

private lemma hasDerivAt_gPMRight (d : ℝ) (n : ℕ) (ω : ℝ) :
    HasDerivAt (gPMRight d n)
      (((n + 1 : ℝ) * (n + 2 : ℝ) / (1 - d) ^ (n + 1)) * (ω - d) ^ n * (1 - ω)) ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - d) ^ (n + 1))
      ((n + 1 : ℝ) * (ω - d) ^ n) ω := by
    simpa [mul_one] using ((hasDerivAt_id ω).sub_const d).fun_pow (n + 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ t + (d - (n + 2 : ℝ)) / (n + 1 : ℝ)) 1 ω :=
    (hasDerivAt_id ω).add_const ((d - (n + 2 : ℝ)) / (n + 1 : ℝ))
  have hprod := ((h1.mul h2).const_mul (-((n + 1 : ℝ) / (1 - d) ^ (n + 1)))).add_const d
  have hfn : (fun t : ℝ ↦ (-((n + 1 : ℝ) / (1 - d) ^ (n + 1))) *
      ((fun s : ℝ ↦ (s - d) ^ (n + 1)) *
        (fun s : ℝ ↦ s + (d - (n + 2 : ℝ)) / (n + 1 : ℝ))) t + d) = gPMRight d n := by
    ext t; simp only [Pi.mul_apply, gPMRight]; ring
  rw [hfn] at hprod
  convert hprod using 1
  have hn1 : ((n + 1 : ℝ) ≠ 0) := by positivity
  rw [pow_succ]; field_simp [hn1]; ring

/-- Continuity of `gPM d n` on `[0, 1]` for `d ∈ (0, 1)`. -/
theorem gPM_continuousOn {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ContinuousOn (gPM d n) (Icc 0 1) := by
  have hcL : ContinuousOn (gPM d n) (Icc 0 d) := by
    have hcont : Continuous (gPMLeft d n) := by unfold gPMLeft; fun_prop
    exact hcont.continuousOn.congr fun ω hω ↦ gPM_eq_left hω.2
  have hcR : ContinuousOn (gPM d n) (Icc d 1) := by
    have hcont : Continuous (gPMRight d n) := by unfold gPMRight; fun_prop
    exact hcont.continuousOn.congr fun ω hω ↦ gPM_eq_right hω.1
  rw [← Set.Icc_union_Icc_eq_Icc hd.1.le hd.2.le]
  exact hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc

/-- Strict monotonicity of `gPM d n` on `[0, 1]` for `d ∈ (0, 1)` and any `n : ℕ`. -/
theorem gPM_strictMonoOn {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    StrictMonoOn (gPM d n) (Icc 0 1) := by
  have hmL : StrictMonoOn (gPM d n) (Icc 0 d) := by
    have hcL : ContinuousOn (gPMLeft d n) (Icc 0 d) :=
      (by unfold gPMLeft; fun_prop : Continuous (gPMLeft d n)).continuousOn
    have hsm : StrictMonoOn (gPMLeft d n) (Icc 0 d) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 d) hcL ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_gPMLeft d n ω).deriv]
      exact mul_pos (mul_pos (div_pos (by positivity) (pow_pos hd.1 _))
        (pow_pos (sub_pos.mpr hω.2) n)) hω.1
    exact hsm.congr fun ω hω ↦ (gPM_eq_left hω.2).symm
  have hmR : StrictMonoOn (gPM d n) (Icc d 1) := by
    have hcR : ContinuousOn (gPMRight d n) (Icc d 1) :=
      (by unfold gPMRight; fun_prop : Continuous (gPMRight d n)).continuousOn
    have hsm : StrictMonoOn (gPMRight d n) (Icc d 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc d 1) hcR ?_
      rw [interior_Icc]
      intro ω hω
      rw [(hasDerivAt_gPMRight d n ω).deriv]
      exact mul_pos (mul_pos (div_pos (by positivity) (pow_pos (sub_pos.mpr hd.2) _))
        (pow_pos (sub_pos.mpr hω.1) n)) (sub_pos.mpr hω.2)
    exact hsm.congr fun ω hω ↦ (gPM_eq_right hω.1).symm
  rw [← Set.Icc_union_Icc_eq_Icc hd.1.le hd.2.le]
  exact hmL.union hmR (isGreatest_Icc hd.1.le) (isLeast_Icc hd.2.le)

/-- `gPM` vanishes at `0` for `d ∈ (0, 1)`. -/
theorem gPM_zero {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) : gPM d n 0 = 0 := by
  rw [gPM_eq_left hd.1.le, gPMLeft]
  have hd0 : d ≠ 0 := hd.1.ne'
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hneg : (-1 : ℝ) ^ n * (0 - d) ^ (n + 1) = -(d ^ (n + 1)) := by
    have h1 : ((-1 : ℝ) * (-1 : ℝ)) ^ n = 1 := by norm_num
    calc (-1 : ℝ) ^ n * (0 - d) ^ (n + 1)
        = (-1 : ℝ) ^ n * ((-1 : ℝ) * d) ^ (n + 1) := by ring_nf
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n + 1) * d ^ (n + 1)) := by rw [mul_pow]
      _ = ((-1 : ℝ) * (-1 : ℝ)) ^ n * (-1 : ℝ) * d ^ (n + 1) := by
          rw [pow_succ, mul_pow]; ring
      _ = -(d ^ (n + 1)) := by rw [h1]; ring
  calc ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)) * (0 - d) ^ (n + 1) *
          (0 + d / (n + 1 : ℝ)) + d
      = ((n + 1 : ℝ) / d ^ (n + 1)) * ((-1 : ℝ) ^ n * (0 - d) ^ (n + 1)) *
          (d / (n + 1 : ℝ)) + d := by ring
    _ = ((n + 1 : ℝ) / d ^ (n + 1)) * (-(d ^ (n + 1))) * (d / (n + 1 : ℝ)) + d := by rw [hneg]
    _ = 0 := by field_simp [hd0, hn1]; ring

/-- `gPM` fixes the target ideal weight `d`. -/
@[simp] theorem gPM_target (d : ℝ) (n : ℕ) : gPM d n d = d := by simp [gPM_def]

/-- `gPM` fixes `1` for `d ∈ (0, 1)`. -/
theorem gPM_one {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) : gPM d n 1 = 1 := by
  rw [gPM_eq_right hd.2.le, gPMRight]
  have hd1 : 1 - d ≠ 0 := (sub_pos.mpr hd.2).ne'
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hd1, hn1]; ring

/-- The derivative of `gPM d n` at `0` vanishes for `d ∈ (0, 1)`. -/
theorem hasDerivAt_gPM_zero {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    HasDerivAt (gPM d n) 0 0 := by
  have hL := hasDerivAt_gPMLeft d n 0
  rw [mul_zero] at hL
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hd.1] with ω hω
  exact gPM_eq_left hω.le

/-- The derivative of `gPM d n` at `1` vanishes for `d ∈ (0, 1)`. -/
theorem hasDerivAt_gPM_one {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    HasDerivAt (gPM d n) 0 1 := by
  have hR := hasDerivAt_gPMRight d n 1
  rw [sub_self, mul_zero] at hR
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd.2] with ω hω
  exact gPM_eq_right hω.le

/-- Local `(ω - d)^(n + 1)` asymptotic bound for `gPM d n` around `d`. -/
theorem gPM_sub_isBigO (d : ℝ) (n : ℕ) :
    (fun ω : ℝ ↦ gPM d n ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  let c1L : ℝ := (-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)
  let c2L : ℝ := d / (n + 1 : ℝ)
  let c1R : ℝ := -((n + 1 : ℝ) / (1 - d) ^ (n + 1))
  let c2R : ℝ := (d - (n + 2 : ℝ)) / (n + 1 : ℝ)
  let C : ℝ := max (|c1L| * (|d + c2L| + 1)) (|c1R| * (|d + c2R| + 1))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with ω hω
  have hlt : |ω - d| < 1 := by simpa [Real.dist_eq] using hω
  have hbd : ∀ c : ℝ, |ω + c| ≤ |d + c| + 1 := fun c ↦ by
    calc |ω + c| = |(ω - d) + (d + c)| := by ring_nf
      _ ≤ |ω - d| + |d + c| := abs_add_le _ _
      _ ≤ |d + c| + 1 := by linarith
  simp only [Real.norm_eq_abs, gPM_def, add_sub_cancel_right, abs_mul]
  by_cases hle : ω ≤ d
  · have hc1 : pmC1 d n ω = c1L := by simp [pmC1_def, c1L, hle]
    have hc2 : pmC2 d n ω = c2L := by simp [pmC2_def, c2L, hle]
    rw [hc1, hc2, mul_assoc, mul_comm (|(ω - d) ^ (n + 1)|) _, ← mul_assoc]
    calc |c1L| * |ω + c2L| * |(ω - d) ^ (n + 1)|
        ≤ |c1L| * (|d + c2L| + 1) * |(ω - d) ^ (n + 1)| := by
          gcongr; exact hbd c2L
      _ ≤ C * |(ω - d) ^ (n + 1)| := by
          gcongr; exact le_max_left _ _
  · have hc1 : pmC1 d n ω = c1R := by simp [pmC1_def, c1R, hle]
    have hc2 : pmC2 d n ω = c2R := by simp [pmC2_def, c2R, hle]
    rw [hc1, hc2, mul_assoc, mul_comm (|(ω - d) ^ (n + 1)|) _, ← mul_assoc]
    calc |c1R| * |ω + c2R| * |(ω - d) ^ (n + 1)|
        ≤ |c1R| * (|d + c2R| + 1) * |(ω - d) ^ (n + 1)| := by
          gcongr; exact hbd c2R
      _ ≤ C * |(ω - d) ^ (n + 1)| := by
          gcongr; exact le_max_right _ _

private lemma iteratedDeriv_pmBranch_at_target (c1 c2 d : ℝ) (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (fun ω : ℝ ↦ c1 * (ω - d) ^ (n + 1) * (ω + c2) + d) d =
      if k = 0 then d else 0 := by
  have hfn : (fun ω : ℝ ↦ c1 * (ω - d) ^ (n + 1) * (ω + c2) + d) =
      fun ω ↦ d + (fun t : ℝ ↦ (t - d) ^ (n + 1)) ω * (fun t : ℝ ↦ c1 * (t + c2)) ω := by
    ext ω; ring
  rw [hfn]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [iteratedDeriv_const_add (Nat.succ_pos k)]
    have hcd1 : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ (t - d) ^ (n + 1)) d := by fun_prop
    have hcd2 : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ c1 * (t + c2)) d := by fun_prop
    rw [show (fun ω : ℝ ↦ (ω - d) ^ (n + 1) * (c1 * (ω + c2))) =
        (fun t : ℝ ↦ (t - d) ^ (n + 1)) * (fun t : ℝ ↦ c1 * (t + c2)) from rfl]
    rw [show k.succ = k + 1 from rfl, iteratedDeriv_mul hcd1 hcd2]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlt : i < n + 1 := lt_of_le_of_lt hi_le (Nat.lt_succ_of_le hk)
    rw [iteratedDeriv_sub_pow_at, sub_self, zero_pow (by omega), mul_zero, mul_zero, zero_mul]

/-- Higher derivatives of `gPM d n` at `d` vanish for `1 ≤ j ≤ n`. -/
theorem iteratedDeriv_gPM_target (d : ℝ) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gPM d n) d = 0 := by
  have hL_eq : gPMLeft d n =
      fun ω ↦ ((-1 : ℝ) ^ n * (n + 1 : ℝ) / d ^ (n + 1)) *
        (ω - d) ^ (n + 1) * (ω + d / (n + 1 : ℝ)) + d := by
    ext ω; simp [gPMLeft]
  have hR_eq : gPMRight d n =
      fun ω ↦ -((n + 1 : ℝ) / (1 - d) ^ (n + 1)) *
        (ω - d) ^ (n + 1) * (ω + (d - (n + 2 : ℝ)) / (n + 1 : ℝ)) + d := by
    ext ω; simp [gPMRight]
  have hmatch : ∀ k ≤ n, iteratedDeriv k (gPMLeft d n) d = iteratedDeriv k (gPMRight d n) d :=
    fun k hk ↦ by
      rw [hL_eq, hR_eq, iteratedDeriv_pmBranch_at_target _ _ d n k hk,
        iteratedDeriv_pmBranch_at_target _ _ d n k hk]
  have hcdL : ContDiff ℝ n (gPMLeft d n) := by unfold gPMLeft; fun_prop
  have hcdR : ContDiff ℝ n (gPMRight d n) := by unfold gPMRight; fun_prop
  rw [iteratedDeriv_piecewise_at (fun x hx ↦ gPM_eq_left hx) (fun x hx ↦ gPM_eq_right hx)
    hcdL hcdR hmatch j hjn, hL_eq, iteratedDeriv_pmBranch_at_target _ _ d n j hjn,
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Fifth-order accuracy of WENO-PM at critical points for `2 ≤ n`. -/
theorem wenoPM_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {n : ℕ} (hn : 2 ≤ n) {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gPM (NumericalAnalysis.weno5LinearWeight k) n) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gPM (NumericalAnalysis.weno5LinearWeight k) n) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf hn hωPos hωNeg
    (fun k ↦ gPM_sub_isBigO (NumericalAnalysis.weno5LinearWeight k) n)
    (fun k ↦ gPM_sub_isBigO (NumericalAnalysis.weno5LinearWeight k) n)

end WenoPM

/-! ### 3. WENO-IM Mapping Function -/

section WenoIM

/-- Literal two-exponent WENO-IM mapping expression
`d + (ω - d)^(n + 1) A / ((ω - d)^m A + ω (1 - ω))`. -/
noncomputable def gIMRaw (d A : ℝ) (n m : ℕ) (ω : ℝ) : ℝ :=
  d + (ω - d) ^ (n + 1) * A / ((ω - d) ^ m * A + ω * (1 - ω))

theorem gIMRaw_def (d A : ℝ) (n m : ℕ) (ω : ℝ) :
    gIMRaw d A n m ω = d + (ω - d) ^ (n + 1) * A / ((ω - d) ^ m * A + ω * (1 - ω)) := by rfl

/-- Feng–Huang–Wang WENO-IM mapping function `g_IM(ω; n, A) = gIMRaw d A n n ω`. -/
noncomputable def gIM (d A : ℝ) (n : ℕ) (ω : ℝ) : ℝ := gIMRaw d A n n ω

theorem gIM_def (d A : ℝ) (n : ℕ) (ω : ℝ) :
    gIM d A n ω = d + (ω - d) ^ (n + 1) * A / ((ω - d) ^ n * A + ω * (1 - ω)) := by rfl

/-- Positivity of the WENO-IM denominator on `[0, 1]` for `d ∈ (0, 1)`, `0 < A`, and even `n`. -/
theorem gIM_denom_pos {d A ω : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn : Even n) (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 < (ω - d) ^ n * A + ω * (1 - ω) := by
  have h1 : 0 ≤ (ω - d) ^ n * A := mul_nonneg (hn.pow_nonneg _) hA.le
  have h2 : 0 ≤ ω * (1 - ω) := mul_nonneg hω.1 (sub_nonneg.mpr hω.2)
  rcases eq_or_ne ω d with rfl | hne
  · have hpos : 0 < ω * (1 - ω) := mul_pos hd.1 (sub_pos.mpr hd.2)
    linarith
  · have hpos : 0 < (ω - d) ^ n * A := mul_pos (hn.pow_pos (sub_ne_zero.mpr hne)) hA
    linarith

/-- Equivalence between `gIM d A n` and `rationalMapping d n (fun t ↦ (t - d)^n + t(1 - t)/A)`
when `A ≠ 0`. -/
theorem gIM_eq_rational {d A : ℝ} (hA : A ≠ 0) (n : ℕ) (ω : ℝ) :
    gIM d A n ω = rationalMapping d n (fun t : ℝ ↦ (t - d) ^ n + t * (1 - t) / A) ω := by
  rw [gIM_def, rationalMapping_def]
  congr 1
  have hfac : (ω - d) ^ n * A + ω * (1 - ω) = A * ((ω - d) ^ n + ω * (1 - ω) / A) := by
    field_simp [hA]
  rw [hfac, mul_comm ((ω - d) ^ (n + 1)) A, mul_div_mul_left _ _ hA]

/-- `gIM` vanishes at `0` for `d ∈ (0, 1)`, `0 < A`, even `n`. -/
theorem gIM_zero {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn : Even n) : gIM d A n 0 = 0 := by
  have hden := (gIM_denom_pos hd hA hn (left_mem_Icc.mpr zero_le_one)).ne'
  rw [gIM_def]
  have hden' : (-d) ^ n * A ≠ 0 := by
    simpa [zero_sub, zero_mul, add_zero] using hden
  simp only [zero_sub, zero_mul, add_zero]
  rw [pow_succ]
  have hdiv : (-d) ^ n * -d * A / ((-d) ^ n * A) = -d := by
    rw [show (-d) ^ n * -d * A = -d * ((-d) ^ n * A) by ring, mul_div_cancel_right₀ _ hden']
  rw [hdiv, add_neg_cancel]

/-- `gIM` fixes the target ideal weight `d`. -/
@[simp] theorem gIM_target (d A : ℝ) (n : ℕ) : gIM d A n d = d := by simp [gIM_def]

/-- `gIM` fixes `1` for `d ∈ (0, 1)`, `0 < A`, even `n`. -/
theorem gIM_one {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn : Even n) : gIM d A n 1 = 1 := by
  have hden := (gIM_denom_pos hd hA hn (right_mem_Icc.mpr zero_le_one)).ne'
  rw [gIM_def]
  have hden' : (1 - d) ^ n * A ≠ 0 := by simpa [sub_self, mul_zero, add_zero] using hden
  simp only [sub_self, mul_zero, add_zero]
  rw [pow_succ, add_div' _ _ _ hden', div_eq_iff hden']
  ring

private lemma im_quad_identity (d ω : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * (ω * (1 - ω)) - (1 - 2 * ω) * (ω - d) =
      (n : ℝ) * (ω * (1 - ω)) + ((ω - d) ^ 2 + d * (1 - d)) := by ring

/-- Strict monotonicity of `gIM d A n` on `[0, 1]` for `d ∈ (0, 1)`, `0 < A`, even `n`, `2 ≤ n`. -/
theorem gIM_strictMonoOn {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn : Even n) (hn2 : 2 ≤ n) : StrictMonoOn (gIM d A n) (Icc 0 1) := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + t * (1 - t) / A
  have hD_pos : ∀ ω ∈ Icc (0 : ℝ) 1, 0 < D ω := fun ω hω ↦ by
    have hpos := gIM_denom_pos hd hA hn hω
    have heq : D ω = ((ω - d) ^ n * A + ω * (1 - ω)) / A := by simp only [D]; field_simp [hA.ne']
    rw [heq]; exact div_pos hpos hA
  have hrat : StrictMonoOn (rationalMapping d n D) (Icc 0 1) := by
    refine rationalMapping_strictMonoOn (by fun_prop) hD_pos ?_
    intro ω hω hne
    let D' : ℝ := (n : ℝ) * (ω - d) ^ (n - 1) + (1 - 2 * ω) / A
    refine ⟨D', ?_, ?_⟩
    · have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (ω - d) ^ (n - 1)) ω := by
        simpa [mul_one] using ((hasDerivAt_id ω).sub_const d).fun_pow n
      have hq : HasDerivAt (fun t : ℝ ↦ t * (1 - t) / A) ((1 - 2 * ω) / A) ω := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - ω) + ω * (-1)) ω :=
          (hasDerivAt_id ω).mul ((hasDerivAt_id ω).const_sub 1)
        convert h1.div_const A using 1; ring
      exact hp.add hq
    · have hn_pow : (ω - d) ^ (n - 1) * (ω - d) = (ω - d) ^ n := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        rw [hk, Nat.add_sub_cancel, pow_succ]
      have hnum : (n + 1 : ℝ) * D ω - D' * (ω - d) =
          (ω - d) ^ n + ((n : ℝ) * (ω * (1 - ω)) + ((ω - d) ^ 2 + d * (1 - d))) / A := by
        simp only [D, D']
        calc (n + 1 : ℝ) * ((ω - d) ^ n + ω * (1 - ω) / A) -
              ((n : ℝ) * (ω - d) ^ (n - 1) + (1 - 2 * ω) / A) * (ω - d)
            = (n + 1 : ℝ) * (ω - d) ^ n - (n : ℝ) * ((ω - d) ^ (n - 1) * (ω - d)) +
                ((n + 1 : ℝ) * (ω * (1 - ω)) - (1 - 2 * ω) * (ω - d)) / A := by ring
          _ = (ω - d) ^ n + ((n : ℝ) * (ω * (1 - ω)) + ((ω - d) ^ 2 + d * (1 - d))) / A := by
              rw [hn_pow, im_quad_identity]; ring
      have hpos1 : 0 < (ω - d) ^ n := hn.pow_pos (sub_ne_zero.mpr hne)
      have hpos2 : 0 < (ω - d) ^ 2 + d * (1 - d) := by
        have h1 : 0 ≤ (ω - d) ^ 2 := sq_nonneg _
        have h2 : 0 < d * (1 - d) := mul_pos hd.1 (sub_pos.mpr hd.2)
        linarith
      have hpos3 : 0 ≤ (n : ℝ) * (ω * (1 - ω)) :=
        mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hω.1.le (sub_pos.mpr hω.2).le)
      have hpos_num : 0 < (n + 1 : ℝ) * D ω - D' * (ω - d) := by
        rw [hnum]; exact add_pos hpos1 (div_pos (by linarith) hA)
      exact mul_pos hpos1 hpos_num
  intro u hu v hv huv
  rw [gIM_eq_rational hA.ne' n u, gIM_eq_rational hA.ne' n v]
  exact hrat hu hv huv

/-- Higher derivatives of `gIM d A n` at `d` vanish for `1 ≤ j ≤ n`. -/
theorem iteratedDeriv_gIM_target {d A : ℝ} {n j : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : iteratedDeriv j (gIM d A n) d = 0 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + t * (1 - t) / A
  have hEq : gIM d A n = rationalMapping d n D := funext (gIM_eq_rational hA.ne' n)
  rw [hEq]
  have hDd : D d ≠ 0 := by
    simp only [D, sub_self]
    have h0 : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
    rw [h0, zero_add]
    exact (div_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) hA).ne'
  exact iteratedDeriv_rationalMapping_eq_zero (by fun_prop) hDd hj1 hjn

/-- Derivative of `gIM d A n` at `0` equals `1 + 1 / (A * d^(n - 1))`. -/
theorem hasDerivAt_gIM_zero {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn : Even n) (hn2 : 2 ≤ n) :
    HasDerivAt (gIM d A n) (1 + 1 / (A * d ^ (n - 1))) 0 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + t * (1 - t) / A
  have hEq : gIM d A n = rationalMapping d n D := funext (gIM_eq_rational hA.ne' n)
  rw [hEq]
  have hD0 : D 0 = d ^ n := by simp [D, hn.neg_pow]
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact (pow_pos hd.1 n).ne'
  have hD' : HasDerivAt D ((n : ℝ) * (-d) ^ (n - 1) + 1 / A) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (-d) ^ (n - 1)) 0 := by
      simpa [zero_sub, mul_one] using ((hasDerivAt_id (0 : ℝ)).sub_const d).fun_pow n
    have hq : HasDerivAt (fun t : ℝ ↦ t * (1 - t) / A) (1 / A) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - 0) + 0 * (-1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).const_sub 1)
      simpa using h1.div_const A
    exact hp.add hq
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD' hD0_ne
  convert hrat using 1
  have hodd : (-d) ^ (n - 1) = -(d ^ (n - 1)) := by
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
    ring
  have hdn : d ^ n = d * d ^ (n - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hk, Nat.add_sub_cancel, pow_succ']
  rw [zero_sub, hn.neg_pow, hD0, hodd, hdn]
  have hd0 : d ≠ 0 := hd.1.ne'
  have hdpow : d ^ (n - 1) ≠ 0 := (pow_pos hd.1 _).ne'
  field_simp [hA.ne', hd0, hdpow]; ring

/-- Derivative of `gIM d A n` at `1` equals `1 + 1 / (A * (1 - d)^(n - 1))`. -/
theorem hasDerivAt_gIM_one {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A)
    (hn2 : 2 ≤ n) : HasDerivAt (gIM d A n) (1 + 1 / (A * (1 - d) ^ (n - 1))) 1 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + t * (1 - t) / A
  have hEq : gIM d A n = rationalMapping d n D := funext (gIM_eq_rational hA.ne' n)
  rw [hEq]
  have hD1 : D 1 = (1 - d) ^ n := by simp [D]
  have hD1_ne : D 1 ≠ 0 := by rw [hD1]; exact (pow_pos (sub_pos.mpr hd.2) n).ne'
  have hD' : HasDerivAt D ((n : ℝ) * (1 - d) ^ (n - 1) - 1 / A) 1 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (1 - d) ^ (n - 1)) 1 := by
      simpa [mul_one] using ((hasDerivAt_id (1 : ℝ)).sub_const d).fun_pow n
    have hq : HasDerivAt (fun t : ℝ ↦ t * (1 - t) / A) (-(1 / A)) 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - 1) + 1 * (-1)) 1 :=
        (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_id (1 : ℝ)).const_sub 1)
      convert h1.div_const A using 1; ring
    rw [sub_eq_add_neg]
    exact hp.add hq
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD' hD1_ne
  convert hrat using 1
  have hdn : (1 - d) ^ n = (1 - d) * (1 - d) ^ (n - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hk, Nat.add_sub_cancel, pow_succ']
  rw [hD1, hdn]
  have hd1 : 1 - d ≠ 0 := (sub_pos.mpr hd.2).ne'
  have hdpow : (1 - d) ^ (n - 1) ≠ 0 := (pow_pos (sub_pos.mpr hd.2) _).ne'
  field_simp [hA.ne', hd1, hdpow]; ring

/-- Local `(ω - d)^(n + 1)` asymptotic bound for `gIM d A n` around `d`. -/
theorem gIM_sub_isBigO {d A : ℝ} {n : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hn2 : 2 ≤ n) :
    (fun ω : ℝ ↦ gIM d A n ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + t * (1 - t) / A
  have hEq : gIM d A n = rationalMapping d n D := funext (gIM_eq_rational hA.ne' n)
  rw [hEq]
  have hDd : D d ≠ 0 := by
    simp only [D, sub_self, zero_pow (by omega : n ≠ 0), zero_add]
    exact (div_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) hA).ne'
  exact rationalMapping_sub_isBigO (by fun_prop) hDd

/-- Fifth-order accuracy of WENO-IM at critical points for `0 < A` and `2 ≤ n`. -/
theorem wenoIM_fifth_order {f : ℝ → ℝ} {x A : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hA : 0 < A) {n : ℕ} (hn2 : 2 ≤ n) {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gIM (NumericalAnalysis.weno5LinearWeight k) A n) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gIM (NumericalAnalysis.weno5LinearWeight k) A n) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf hn2 hωPos hωNeg
    (fun k ↦ gIM_sub_isBigO (weno5LinearWeight_mem_Ioo k) hA hn2)
    (fun k ↦ gIM_sub_isBigO (weno5LinearWeight_mem_Ioo k) hA hn2)

end WenoIM

/-! ### 4. WENO-RM Mapping Function and WENO-RM260 Verification -/

section WenoRM

/-- Denominator polynomial coefficients `a_i` for the WENO-RM mapping function with `τ ∈ {0, 1}`. -/
noncomputable def rmCoeff (d : ℝ) (m n τ i : ℕ) : ℝ :=
  if i ≤ m then (Nat.choose (n + 1) i : ℝ) * (-d) ^ (n - i)
  else
    let s0 : ℝ := ∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)
    let s1 : ℝ := ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)
    match τ, i - m with
    | 0, 1 => (1 - d) ^ n - s0
    | 1, 1 => (m + 2 : ℝ) * ((1 - d) ^ n - s0) + s1 - (n + 1 : ℝ) * (1 - d) ^ (n - 1)
    | 1, 2 => (n + 1 : ℝ) * (1 - d) ^ (n - 1) - s1 - (m + 1 : ℝ) * ((1 - d) ^ n - s0)
    | _, _ => 0

theorem rmCoeff_def (d : ℝ) (m n τ i : ℕ) :
    rmCoeff d m n τ i =
      if i ≤ m then (Nat.choose (n + 1) i : ℝ) * (-d) ^ (n - i)
      else
        let s0 : ℝ := ∑ k ∈ Finset.range (m + 1), (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)
        let s1 : ℝ :=
          ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)
        match τ, i - m with
        | 0, 1 => (1 - d) ^ n - s0
        | 1, 1 => (m + 2 : ℝ) * ((1 - d) ^ n - s0) + s1 - (n + 1 : ℝ) * (1 - d) ^ (n - 1)
        | 1, 2 => (n + 1 : ℝ) * (1 - d) ^ (n - 1) - s1 - (m + 1 : ℝ) * ((1 - d) ^ n - s0)
        | _, _ => 0 := by rfl

/-- Denominator polynomial `∑_{i=0}^{m+τ+1} a_i ω^i` of the WENO-RM mapping function. -/
noncomputable def rmDenomPoly (d : ℝ) (m n τ : ℕ) (ω : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ω ^ i

theorem rmDenomPoly_def (d : ℝ) (m n τ : ℕ) (ω : ℝ) :
    rmDenomPoly d m n τ ω = ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ω ^ i := by
  rfl

/-- Wang–Feng–Huang WENO-RM rational polynomial mapping function. -/
noncomputable def gRM (d : ℝ) (m n τ : ℕ) (ω : ℝ) : ℝ :=
  rationalMapping d n (rmDenomPoly d m n τ) ω

theorem gRM_def (d : ℝ) (m n τ : ℕ) (ω : ℝ) :
    gRM d m n τ ω = d + (ω - d) ^ (n + 1) / rmDenomPoly d m n τ ω := by
  rw [gRM, rationalMapping_def]

private lemma rmDenomPoly_zero (d : ℝ) (m n τ : ℕ) :
    rmDenomPoly d m n τ 0 = (-d) ^ n := by
  rw [rmDenomPoly_def, Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range (m + τ + 1), rmCoeff d m n τ (i + 1) * (0 : ℝ) ^ (i + 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hsum, zero_add, pow_zero, mul_one, rmCoeff_def, ite_eq_left_iff.mpr (by omega)]
  simp

private lemma rmDenomPoly_one {d : ℝ} {m n τ : ℕ} (hτ : τ ≤ 1) :
    rmDenomPoly d m n τ 1 = (1 - d) ^ n := by
  have hle : τ = 0 ∨ τ = 1 := by omega
  rcases hle with rfl | rfl
  · rw [rmDenomPoly_def, Nat.add_zero, show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 0 k * (1 : ℝ) ^ k =
        (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]
    rw [Finset.sum_congr rfl hlow, rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]
    simp
  · rw [rmDenomPoly_def, show m + 1 + 2 = (m + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 1 k * (1 : ℝ) ^ k =
        (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]
    rw [Finset.sum_congr rfl hlow]
    have hm1 : rmCoeff d m n 1 (m + 1) * (1 : ℝ) ^ (m + 1) =
        (m + 2 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) +
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (n + 1 : ℝ) * (1 - d) ^ (n - 1) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]; simp
    have hm2 : rmCoeff d m n 1 (m + 2) * (1 : ℝ) ^ (m + 2) =
        (n + 1 : ℝ) * (1 - d) ^ (n - 1) -
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (m + 1 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one]
      have hs : m + 2 - m = 2 := by omega
      simp [hs]
    rw [hm1, hm2]; ring

/-- `gRM` vanishes at `0` when `d ∈ (0, 1)`. -/
theorem gRM_zero {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (m n τ : ℕ) : gRM d m n τ 0 = 0 := by
  rw [gRM_def, rmDenomPoly_zero, zero_sub, pow_succ]
  have hd0 : (-d) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  field_simp [hd0]; ring

/-- `gRM` fixes the target ideal weight `d`. -/
@[simp] theorem gRM_target (d : ℝ) (m n τ : ℕ) : gRM d m n τ d = d := by
  rw [gRM, rationalMapping_at_target]

/-- `gRM` fixes `1` when `d ∈ (0, 1)` and `τ ≤ 1`. -/
theorem gRM_one {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (m n : ℕ) {τ : ℕ} (hτ : τ ≤ 1) :
    gRM d m n τ 1 = 1 := by
  rw [gRM_def, rmDenomPoly_one hτ, pow_succ]
  have hd1 : (1 - d) ^ n ≠ 0 := (pow_pos (sub_pos.mpr hd.2) n).ne'
  field_simp [hd1]; ring

private lemma hasDerivAt_rmDenomPoly (d : ℝ) (m n τ : ℕ) (ω : ℝ) :
    HasDerivAt (rmDenomPoly d m n τ)
      (∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ((i : ℝ) * ω ^ (i - 1))) ω := by
  have hfn : rmDenomPoly d m n τ =
      fun t ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * t ^ i :=
    funext (rmDenomPoly_def d m n τ)
  rw [hfn]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i ω).const_mul _

/-- Monotonicity of `gRM d m n τ` on `[0, 1]` for even `n` under positivity of `rmDenomPoly`
and nonnegativity of `(n + 1) P(ω) - P'(ω)(ω - d)`. -/
theorem gRM_monotoneOn {d : ℝ} {m n τ : ℕ} (hn : Even n)
    (hPpos : ∀ ω ∈ Icc (0 : ℝ) 1, 0 < rmDenomPoly d m n τ ω)
    (hPcond : ∀ ω ∈ Icc (0 : ℝ) 1,
      0 ≤ (n + 1 : ℝ) * rmDenomPoly d m n τ ω -
        deriv (rmDenomPoly d m n τ) ω * (ω - d)) :
    MonotoneOn (gRM d m n τ) (Icc 0 1) := by
  have hc : ContinuousOn (rmDenomPoly d m n τ) (Icc 0 1) :=
    (by have h : rmDenomPoly d m n τ = _ := funext (rmDenomPoly_def d m n τ); rw [h]; fun_prop)
  refine rationalMapping_monotoneOn hc hPpos ?_
  intro ω hω
  refine ⟨deriv (rmDenomPoly d m n τ) ω, ?_, ?_⟩
  · have hd := hasDerivAt_rmDenomPoly d m n τ ω
    rw [← hd.deriv] at hd
    exact hd
  · exact mul_nonneg (hn.pow_nonneg _) (hPcond ω (Ioo_subset_Icc_self hω))

/-- Derivatives of order `0 ≤ j ≤ m` of `gRM d m n τ` vanish at `0` when `m ≤ n` and
`d ∈ (0, 1)`. -/
theorem iteratedDeriv_gRM_zero {d : ℝ} {m n τ j : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hmn : m ≤ n)
    (hjm : j ≤ m) : iteratedDeriv j (gRM d m n τ) 0 = 0 := by
  let P : ℝ → ℝ := rmDenomPoly d m n τ
  let N : ℝ → ℝ := fun ω ↦ d * P ω + (ω - d) ^ (n + 1)
  have hP_eq : P = fun ω ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ω ^ i :=
    funext (rmDenomPoly_def d m n τ)
  have hP0 : P 0 ≠ 0 := by
    simp only [P, rmDenomPoly_zero]
    exact pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  have hEq : gRM d m n τ =ᶠ[𝓝 0] fun ω ↦ N ω * (P ω)⁻¹ := by
    have hcont : ContinuousAt P 0 := by rw [hP_eq]; fun_prop
    filter_upwards [hcont.eventually_ne hP0] with ω hω
    have hω' : rmDenomPoly d m n τ ω ≠ 0 := hω
    dsimp only [N, P]
    rw [gRM_def]
    field_simp [hω']
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hEq]
  have hcdN : ContDiffAt ℝ j N 0 := by
    have : N = fun ω ↦ d * P ω + (ω - d) ^ (n + 1) := rfl
    rw [this, hP_eq]; fun_prop
  have hcdP : ContDiffAt ℝ j (fun ω ↦ (P ω)⁻¹) 0 :=
    (by rw [hP_eq]; fun_prop : ContDiffAt ℝ j P 0).inv hP0
  rw [show (fun ω ↦ N ω * (P ω)⁻¹) = N * (fun ω ↦ (P ω)⁻¹) from rfl]
  rw [iteratedDeriv_mul hcdN hcdP]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkm : k ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hjm
  have hN0 : iteratedDeriv k N 0 = 0 := by
    have hcd1 : ContDiffAt ℝ k (fun ω ↦ d * P ω) 0 := by rw [hP_eq]; fun_prop
    have hcd2 : ContDiffAt ℝ k (fun ω ↦ (ω - d) ^ (n + 1)) 0 := by fun_prop
    rw [show N = (fun ω ↦ d * P ω) + (fun ω ↦ (ω - d) ^ (n + 1)) from rfl,
      iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field]
    have hk_lt : k < m + τ + 2 := by omega
    have hP_k : iteratedDeriv k P 0 = (k.factorial : ℝ) * rmCoeff d m n τ k := by
      rw [hP_eq, iteratedDeriv_poly_zero_term, ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
    rw [hP_k, rmCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hkm h),
      iteratedDeriv_sub_pow_at, zero_sub]
    have hdesc : ((n + 1).descFactorial k : ℝ) =
        (k.factorial : ℝ) * (Nat.choose (n + 1) k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (n + 1) k
    rw [hdesc, show n + 1 - k = (n - k) + 1 by omega, pow_succ]
    ring
  rw [hN0, mul_zero, zero_mul]

/-- Higher derivatives of `gRM d m n τ` at `d` vanish for `1 ≤ j ≤ n`. -/
theorem iteratedDeriv_gRM_target {d : ℝ} {m n τ j : ℕ}
    (hP : rmDenomPoly d m n τ d ≠ 0) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gRM d m n τ) d = 0 := by
  have hP_eq : rmDenomPoly d m n τ =
      fun ω ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ω ^ i :=
    funext (rmDenomPoly_def d m n τ)
  exact iteratedDeriv_rationalMapping_eq_zero (by rw [hP_eq]; fun_prop) hP hj1 hjn

/-- Endpoint derivatives of order `1 ≤ j ≤ τ` of `gRM d m n τ` vanish at `1` for `τ ≤ 1`,
`1 ≤ n`, and `d ∈ (0, 1)`. -/
theorem iteratedDeriv_gRM_one {d : ℝ} {m n τ j : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hτ : τ ≤ 1) (hj1 : 1 ≤ j) (hjτ : j ≤ τ) : iteratedDeriv j (gRM d m n τ) 1 = 0 := by
  have hj_one : j = 1 := by omega
  have hτ_one : τ = 1 := by omega
  subst hj_one hτ_one
  have hP1 : rmDenomPoly d m n 1 1 = (1 - d) ^ n := rmDenomPoly_one (le_refl 1)
  have hP1_ne : rmDenomPoly d m n 1 1 ≠ 0 := by
    rw [hP1]; exact (pow_pos (sub_pos.mpr hd.2) n).ne'
  have hP' : HasDerivAt (rmDenomPoly d m n 1) ((n + 1 : ℝ) * (1 - d) ^ (n - 1)) 1 := by
    have hraw := hasDerivAt_rmDenomPoly d m n 1 1
    convert hraw using 1
    rw [show m + 1 + 2 = (m + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∀ k ∈ Finset.range (m + 1), rmCoeff d m n 1 k * ((k : ℝ) * (1 : ℝ) ^ (k - 1)) =
        (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k) := fun k hk ↦ by
      rw [rmCoeff_def, ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega),
        one_pow, mul_one]
      ring
    rw [Finset.sum_congr rfl hlow]
    have hm1 : rmCoeff d m n 1 (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 : ℝ) ^ ((m + 1) - 1)) =
        ((m + 1 : ℝ)) * ((m + 2 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) +
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (n + 1 : ℝ) * (1 - d) ^ (n - 1)) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one, Nat.add_sub_cancel_left]
      push_cast; ring
    have hm2 : rmCoeff d m n 1 (m + 2) * (((m + 2 : ℕ) : ℝ) * (1 : ℝ) ^ ((m + 2) - 1)) =
        ((m + 2 : ℝ)) * ((n + 1 : ℝ) * (1 - d) ^ (n - 1) -
          (∑ k ∈ Finset.range (m + 1), (k : ℝ) * (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k)) -
          (m + 1 : ℝ) * ((1 - d) ^ n - ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (n + 1) k : ℝ) * (-d) ^ (n - k))) := by
      rw [rmCoeff_def, ite_eq_right_iff.mpr (by omega), one_pow, mul_one,
        show m + 2 - m = 2 by omega]
      push_cast; ring
    rw [hm1, hm2]; ring
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hP' hP1_ne
  have hg_eq : gRM d m n 1 = rationalMapping d n (rmDenomPoly d m n 1) := by
    ext ω; rw [gRM_def, rationalMapping_def]
  rw [hg_eq, iteratedDeriv_one, hrat.deriv, hP1]
  have hn_pow : (1 - d) ^ (n - 1) * (1 - d) = (1 - d) ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
    rw [hk, Nat.add_sub_cancel, pow_succ]
  have hnum : (n + 1 : ℝ) * (1 - d) ^ n - (n + 1 : ℝ) * (1 - d) ^ (n - 1) * (1 - d) = 0 := by
    rw [mul_assoc, hn_pow, sub_self]
  rw [hnum, mul_zero, zero_div]

/-- Local `(ω - d)^(n + 1)` asymptotic bound for `gRM d m n τ` around `d`. -/
theorem gRM_sub_isBigO {d : ℝ} {m n τ : ℕ} (hP : rmDenomPoly d m n τ d ≠ 0) :
    (fun ω : ℝ ↦ gRM d m n τ ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  have hP_eq : rmDenomPoly d m n τ =
      fun ω ↦ ∑ i ∈ Finset.range (m + τ + 2), rmCoeff d m n τ i * ω ^ i :=
    funext (rmDenomPoly_def d m n τ)
  have hg_eq : gRM d m n τ = rationalMapping d n (rmDenomPoly d m n τ) := by
    ext ω; rw [gRM_def, rationalMapping_def]
  rw [hg_eq]
  exact rationalMapping_sub_isBigO (by rw [hP_eq]; fun_prop) hP

/-- Fifth-order accuracy of WENO-RM at critical points for `2 ≤ n`. -/
theorem wenoRM_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {m n τ : ℕ} (hn : 2 ≤ n)
    (hP : ∀ k : Fin 3, rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) m n τ
      (NumericalAnalysis.weno5LinearWeight k) ≠ 0)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gRM (NumericalAnalysis.weno5LinearWeight k) m n τ) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gRM (NumericalAnalysis.weno5LinearWeight k) m n τ) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf hn hωPos hωNeg
    (fun k ↦ gRM_sub_isBigO (hP k)) (fun k ↦ gRM_sub_isBigO (hP k))

/-! #### Explicit WENO-RM260 (`m = 2, n = 6, τ = 0`) Verification at WENO5 Linear Weights -/

private lemma rm260_poly_expand (d ω : ℝ) :
    rmDenomPoly d 2 6 0 ω =
      d ^ 6 - 7 * d ^ 5 * ω + 21 * d ^ 4 * ω ^ 2 +
        ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω ^ 3 := by
  rw [rmDenomPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [rmCoeff_def, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub,
    Nat.le_refl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  ring

private lemma rm260_deriv_poly_expand (d ω : ℝ) :
    (6 + 1 : ℝ) * rmDenomPoly d 2 6 0 ω - deriv (rmDenomPoly d 2 6 0) ω * (ω - d) =
      ω ^ 2 * ((105 * d ^ 4 + 3 * d * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4))) +
        4 * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω) := by
  have hfn : rmDenomPoly d 2 6 0 = fun t : ℝ ↦
      d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2 +
        ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3 := funext (rm260_poly_expand d)
  have hd : HasDerivAt (rmDenomPoly d 2 6 0)
      (-7 * d ^ 5 + 42 * d ^ 4 * ω +
        3 * ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * ω ^ 2) ω := by
    have h1 : HasDerivAt (fun t : ℝ ↦ d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2)
        (-(7 * d ^ 5 * 1) + 21 * d ^ 4 * (2 * ω)) ω := by
      have ha : HasDerivAt (fun t : ℝ ↦ d ^ 6 - 7 * d ^ 5 * t) (-(7 * d ^ 5 * 1)) ω :=
        ((hasDerivAt_id ω).const_mul (7 * d ^ 5)).const_sub (d ^ 6)
      have hb : HasDerivAt (fun t : ℝ ↦ 21 * d ^ 4 * t ^ 2) (21 * d ^ 4 * (2 * ω)) ω := by
        simpa using (hasDerivAt_pow 2 ω).const_mul (21 * d ^ 4)
      exact ha.add hb
    have h2 : HasDerivAt (fun t : ℝ ↦ ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3)
        (((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * (3 * ω ^ 2)) ω := by
      simpa using (hasDerivAt_pow 3 ω).const_mul ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4))
    have hid_fn : (fun t : ℝ ↦ d ^ 6 - 7 * d ^ 5 * t + 21 * d ^ 4 * t ^ 2) +
        (fun t : ℝ ↦ ((1 - d) ^ 6 - (d ^ 6 - 7 * d ^ 5 + 21 * d ^ 4)) * t ^ 3) =
        rmDenomPoly d 2 6 0 := by
      ext t; rw [hfn]; simp [Pi.add_apply]
    have hsum := hid_fn ▸ h1.add h2
    convert hsum using 1; ring
  rw [hd.deriv, rm260_poly_expand]; ring

/-- Strict positivity of the `WENO-RM260` (`m = 2`, `n = 6`, `τ = 0`) denominator on `[0, 1]`
for each ideal WENO5 linear weight `d ∈ {1/10, 3/5, 3/10}`. -/
theorem rm260_denom_pos (k : Fin 3) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 < rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) 2 6 0 ω := by
  rcases k with ⟨_ | _ | _ | _, hk⟩
  · change 0 < rmDenomPoly (NumericalAnalysis.weno5LinearWeight 0) 2 6 0 ω
    rw [NumericalAnalysis.weno5LinearWeight_zero, rm260_poly_expand]
    have hid : (1 / 10 : ℝ) ^ 6 - 7 * (1 / 10) ^ 5 * ω + 21 * (1 / 10) ^ 4 * ω ^ 2 +
          ((1 - 1 / 10) ^ 6 - ((1 / 10) ^ 6 - 7 * (1 / 10) ^ 5 + 21 * (1 / 10) ^ 4)) * ω ^ 3 =
        (21 / 10000) * (ω - 1 / 60) ^ 2 + 1 / 2400000 + (52941 / 100000) * ω ^ 3 := by ring
    rw [hid]
    have h1 : 0 ≤ (21 / 10000 : ℝ) * (ω - 1 / 60) ^ 2 := by positivity
    have h2 : 0 ≤ (52941 / 100000 : ℝ) * ω ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hω.1 3)
    linarith
  · change 0 < rmDenomPoly (NumericalAnalysis.weno5LinearWeight 1) 2 6 0 ω
    rw [NumericalAnalysis.weno5LinearWeight_one, rm260_poly_expand]
    have hid : (3 / 5 : ℝ) ^ 6 - 7 * (3 / 5) ^ 5 * ω + 21 * (3 / 5) ^ 4 * ω ^ 2 +
          ((1 - 3 / 5) ^ 6 - ((3 / 5) ^ 6 - 7 * (3 / 5) ^ 5 + 21 * (3 / 5) ^ 4)) * ω ^ 3 =
        64 / 15625 + (1 - ω) * ((6937 / 3125) * ((1 - ω) - 879 / 991) ^ 2 + 8799 / 619375) := by
      ring
    rw [hid]
    have h1 : 0 ≤ (1 - ω) * ((6937 / 3125 : ℝ) * ((1 - ω) - 879 / 991) ^ 2 + 8799 / 619375) :=
      mul_nonneg (sub_nonneg.mpr hω.2) (by positivity)
    linarith
  · change 0 < rmDenomPoly (NumericalAnalysis.weno5LinearWeight 2) 2 6 0 ω
    rw [NumericalAnalysis.weno5LinearWeight_two, rm260_poly_expand]
    have hid : (3 / 10 : ℝ) ^ 6 - 7 * (3 / 10) ^ 5 * ω + 21 * (3 / 10) ^ 4 * ω ^ 2 +
          ((1 - 3 / 10) ^ 6 - ((3 / 10) ^ 6 - 7 * (3 / 10) ^ 5 + 21 * (3 / 10) ^ 4)) * ω ^ 3 =
        (13393 / 100000) * (ω - 1701 / 26786) ^ 2 + 5059989 / 26786000000 +
          (3617 / 100000) * ω ^ 2 * (1 - ω) := by ring
    rw [hid]
    have h1 : 0 ≤ (13393 / 100000 : ℝ) * (ω - 1701 / 26786) ^ 2 := by positivity
    have h2 : 0 ≤ (3617 / 100000 : ℝ) * ω ^ 2 * (1 - ω) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hω.2)
    linarith
  · omega

/-- Nonnegativity of the `WENO-RM260` monotonicity derivative expression on `[0, 1]`
for each ideal WENO5 linear weight `d ∈ {1/10, 3/5, 3/10}`. -/
theorem rm260_deriv_cond_nonneg (k : Fin 3) {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 ≤ (6 + 1 : ℝ) * rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) 2 6 0 ω -
      deriv (rmDenomPoly (NumericalAnalysis.weno5LinearWeight k) 2 6 0) ω *
        (ω - NumericalAnalysis.weno5LinearWeight k) := by
  rw [rm260_deriv_poly_expand]
  refine mul_nonneg (sq_nonneg ω) ?_
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
  rcases hk with rfl | rfl | rfl
  · rw [NumericalAnalysis.weno5LinearWeight_zero]; norm_num; linarith [hω.1, hω.2]
  · rw [NumericalAnalysis.weno5LinearWeight_one]; norm_num; linarith [hω.1, hω.2]
  · rw [NumericalAnalysis.weno5LinearWeight_two]; norm_num; linarith [hω.1, hω.2]

/-- Monotonicity of `WENO-RM260` on `[0, 1]` for all three ideal WENO5 linear weights. -/
theorem rm260_monotoneOn (k : Fin 3) :
    MonotoneOn (gRM (NumericalAnalysis.weno5LinearWeight k) 2 6 0) (Icc 0 1) :=
  gRM_monotoneOn (by decide) (fun _ hω ↦ rm260_denom_pos k hω)
    (fun _ hω ↦ rm260_deriv_cond_nonneg k hω)

/-- Fifth-order critical-point accuracy of `WENO-RM260`. -/
theorem wenoRM260_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gRM (NumericalAnalysis.weno5LinearWeight k) 2 6 0) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gRM (NumericalAnalysis.weno5LinearWeight k) 2 6 0) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  wenoRM_fifth_order hf (m := 2) (n := 6) (τ := 0) (by omega)
    (fun k ↦ (rm260_denom_pos k ⟨(weno5LinearWeight_mem_Ioo k).1.le,
      (weno5LinearWeight_mem_Ioo k).2.le⟩).ne')
    hωPos hωNeg

end WenoRM

/-! ### 5. WENO-AIM Mapping Function -/

section WenoAIM

/-- Adaptive smoothness-ratio indicator `λ = min_k β_k / (max_k β_k + ε_m)` of WENO-AIM. -/
noncomputable def aimLambda (β : Fin 3 → ℝ) (εm : ℝ) : ℝ :=
  min (β 0) (min (β 1) (β 2)) / (max (β 0) (max (β 1) (β 2)) + εm)

theorem aimLambda_def (β : Fin 3 → ℝ) (εm : ℝ) :
    aimLambda β εm = min (β 0) (min (β 1) (β 2)) / (max (β 0) (max (β 1) (β 2)) + εm) := by rfl

/-- Adaptive scaling parameter `s = c d⁻¹ λ` of WENO-AIM. -/
noncomputable def sAIM (c d : ℝ) (β : Fin 3 → ℝ) (εm : ℝ) : ℝ :=
  c * d⁻¹ * aimLambda β εm

theorem sAIM_def (c d : ℝ) (β : Fin 3 → ℝ) (εm : ℝ) :
    sAIM c d β εm = c * d⁻¹ * aimLambda β εm := by rfl

/-- Nonnegativity of `aimLambda` when `∀ k, 0 ≤ β k` and `0 < εm`. -/
theorem aimLambda_nonneg {β : Fin 3 → ℝ} {εm : ℝ} (hβ : ∀ k, 0 ≤ β k) (hε : 0 < εm) :
    0 ≤ aimLambda β εm := by
  rw [aimLambda_def]
  have hmin : 0 ≤ min (β 0) (min (β 1) (β 2)) := le_min (hβ 0) (le_min (hβ 1) (hβ 2))
  have hmax : 0 ≤ max (β 0) (max (β 1) (β 2)) := le_max_of_le_left (hβ 0)
  exact div_nonneg hmin (by linarith)

/-- Upper bound `aimLambda β εm ≤ 1` when `∀ k, 0 ≤ β k` and `0 < εm`. -/
theorem aimLambda_le_one {β : Fin 3 → ℝ} {εm : ℝ} (hβ : ∀ k, 0 ≤ β k) (hε : 0 < εm) :
    aimLambda β εm ≤ 1 := by
  rw [aimLambda_def]
  have hmin_le : min (β 0) (min (β 1) (β 2)) ≤ max (β 0) (max (β 1) (β 2)) :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hmax : 0 ≤ max (β 0) (max (β 1) (β 2)) := le_max_of_le_left (hβ 0)
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Strict positivity of `sAIM` when `0 < c`, `d ∈ (0, 1)`, `∀ k, 0 < β k`, and `0 ≤ εm`. -/
theorem sAIM_pos {c d : ℝ} {β : Fin 3 → ℝ} {εm : ℝ} (hc : 0 < c) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hβ : ∀ k, 0 < β k) (hε : 0 ≤ εm) : 0 < sAIM c d β εm := by
  rw [sAIM_def, aimLambda_def]
  have hmin : 0 < min (β 0) (min (β 1) (β 2)) := lt_min (hβ 0) (lt_min (hβ 1) (hβ 2))
  have hmax : 0 < max (β 0) (max (β 1) (β 2)) := lt_max_of_lt_left (hβ 0)
  exact mul_pos (mul_pos hc (inv_pos.mpr hd.1)) (div_pos hmin (by linarith))

/-- Vevek–Zang–New WENO-AIM adaptive rational mapping function
`g_AIM(ω; n, m, s) = d + (ω - d)^(n + 1) / ((ω - d)^n + s (ω (1 - ω))^m)`. -/
noncomputable def gAIM (d s : ℝ) (n m : ℕ) (ω : ℝ) : ℝ :=
  rationalMapping d n (fun t : ℝ ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m) ω

theorem gAIM_def (d s : ℝ) (n m : ℕ) (ω : ℝ) :
    gAIM d s n m ω = d + (ω - d) ^ (n + 1) / ((ω - d) ^ n + s * (ω * (1 - ω)) ^ m) := by
  rw [gAIM, rationalMapping_def]

/-- Positivity of the WENO-AIM denominator on `[0, 1]` under `d ∈ (0, 1)`, `0 < s`, and even `n`. -/
theorem gAIM_denom_pos {d s ω : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hn : Even n) (hω : ω ∈ Icc (0 : ℝ) 1) :
    0 < (ω - d) ^ n + s * (ω * (1 - ω)) ^ m := by
  have h1 : 0 ≤ (ω - d) ^ n := hn.pow_nonneg _
  have h2 : 0 ≤ s * (ω * (1 - ω)) ^ m :=
    mul_nonneg hs.le (pow_nonneg (mul_nonneg hω.1 (sub_nonneg.mpr hω.2)) m)
  rcases eq_or_ne ω d with rfl | hne
  · have hpos : 0 < s * (ω * (1 - ω)) ^ m :=
      mul_pos hs (pow_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) m)
    linarith
  · have hpos : 0 < (ω - d) ^ n := hn.pow_pos (sub_ne_zero.mpr hne)
    linarith

/-- `gAIM` vanishes at `0` for `d ∈ (0, 1)` and `1 ≤ m`. -/
theorem gAIM_zero {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hm : 1 ≤ m) :
    gAIM d s n m 0 = 0 := by
  rw [gAIM_def, zero_sub, zero_mul, zero_pow (by omega), mul_zero, add_zero, pow_succ]
  have hdn : (-d) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  field_simp [hdn]; ring

/-- `gAIM` fixes the target ideal weight `d`. -/
@[simp] theorem gAIM_target (d s : ℝ) (n m : ℕ) : gAIM d s n m d = d := by
  rw [gAIM, rationalMapping_at_target]

/-- `gAIM` fixes `1` for `d ∈ (0, 1)`, `1 ≤ m`. -/
theorem gAIM_one {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hm : 1 ≤ m) :
    gAIM d s n m 1 = 1 := by
  rw [gAIM_def, sub_self, mul_zero, zero_pow (by omega), mul_zero, add_zero, pow_succ]
  have hdn : (1 - d) ^ n ≠ 0 := (pow_pos (sub_pos.mpr hd.2) n).ne'
  field_simp [hdn]; ring

private lemma aim_quad_identity (d ω : ℝ) (n m : ℕ) :
    (n + 1 : ℝ) * (ω * (1 - ω)) - (m : ℝ) * (1 - 2 * ω) * (ω - d) =
      ((n + 1 : ℝ) - (m : ℝ)) * (ω * (1 - ω)) + (m : ℝ) * ((ω - d) ^ 2 + d * (1 - d)) := by ring

/-- Strict monotonicity of `gAIM d s n m` on `[0, 1]` for `d ∈ (0, 1)`, `0 < s`, even `n`,
`2 ≤ n`, `1 ≤ m ≤ n + 1`. -/
theorem gAIM_strictMonoOn {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hn : Even n) (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    StrictMonoOn (gAIM d s n m) (Icc 0 1) := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m
  have hg_eq : gAIM d s n m = rationalMapping d n D := by
    ext ω; rw [gAIM_def, rationalMapping_def]
  rw [hg_eq]
  refine rationalMapping_strictMonoOn (by fun_prop)
    (fun ω hω ↦ gAIM_denom_pos hd hs hn hω) ?_
  intro ω hω hne
  let D' : ℝ :=
    (n : ℝ) * (ω - d) ^ (n - 1) + s * ((m : ℝ) * (ω * (1 - ω)) ^ (m - 1) * (1 - 2 * ω))
  refine ⟨D', ?_, ?_⟩
  · have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (ω - d) ^ (n - 1)) ω := by
      simpa [mul_one] using ((hasDerivAt_id ω).sub_const d).fun_pow n
    have hq : HasDerivAt (fun t : ℝ ↦ s * (t * (1 - t)) ^ m)
        (s * ((m : ℝ) * (ω * (1 - ω)) ^ (m - 1) * (1 - 2 * ω))) ω := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * ω) ω := by
        rw [show 1 - 2 * ω = 1 * (1 - ω) + ω * (-1) by ring]
        exact (hasDerivAt_id ω).mul ((hasDerivAt_id ω).const_sub 1)
      exact (h1.fun_pow m).const_mul s
    exact hp.add hq
  · have hn_pow : (ω - d) ^ (n - 1) * (ω - d) = (ω - d) ^ n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [hk, Nat.add_sub_cancel, pow_succ]
    have hm_pow : (ω * (1 - ω)) ^ m = (ω * (1 - ω)) ^ (m - 1) * (ω * (1 - ω)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1
      rw [hk, Nat.add_sub_cancel, pow_succ]
    have hnum : (n + 1 : ℝ) * D ω - D' * (ω - d) =
        (ω - d) ^ n + s * (ω * (1 - ω)) ^ (m - 1) *
          (((n + 1 : ℝ) - (m : ℝ)) * (ω * (1 - ω)) +
            (m : ℝ) * ((ω - d) ^ 2 + d * (1 - d))) := by
      simp only [D, D']
      rw [hm_pow, ← aim_quad_identity]
      calc (n + 1 : ℝ) * ((ω - d) ^ n + s * ((ω * (1 - ω)) ^ (m - 1) * (ω * (1 - ω)))) -
            ((n : ℝ) * (ω - d) ^ (n - 1) +
              s * ((m : ℝ) * (ω * (1 - ω)) ^ (m - 1) * (1 - 2 * ω))) * (ω - d)
          = (n + 1 : ℝ) * (ω - d) ^ n - (n : ℝ) * ((ω - d) ^ (n - 1) * (ω - d)) +
              s * (ω * (1 - ω)) ^ (m - 1) *
                ((n + 1 : ℝ) * (ω * (1 - ω)) - (m : ℝ) * (1 - 2 * ω) * (ω - d)) := by ring
        _ = (ω - d) ^ n + s * (ω * (1 - ω)) ^ (m - 1) *
              ((n + 1 : ℝ) * (ω * (1 - ω)) - (m : ℝ) * (1 - 2 * ω) * (ω - d)) := by
            rw [hn_pow]; ring
    have hpos1 : 0 < (ω - d) ^ n := hn.pow_pos (sub_ne_zero.mpr hne)
    have hsub_nn : 0 ≤ (n + 1 : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hmn
      linarith
    have hquad : 0 ≤ ((n + 1 : ℝ) - (m : ℝ)) * (ω * (1 - ω)) +
        (m : ℝ) * ((ω - d) ^ 2 + d * (1 - d)) := by
      have h1 : 0 ≤ ((n + 1 : ℝ) - (m : ℝ)) * (ω * (1 - ω)) :=
        mul_nonneg hsub_nn (mul_nonneg hω.1.le (sub_pos.mpr hω.2).le)
      have h2 : 0 ≤ (m : ℝ) * ((ω - d) ^ 2 + d * (1 - d)) := by
        refine mul_nonneg (Nat.cast_nonneg m) ?_
        have hsq : 0 ≤ (ω - d) ^ 2 := sq_nonneg _
        have hdd : 0 < d * (1 - d) := mul_pos hd.1 (sub_pos.mpr hd.2)
        linarith
      exact add_nonneg h1 h2
    have hsec : 0 ≤ s * (ω * (1 - ω)) ^ (m - 1) *
        (((n + 1 : ℝ) - (m : ℝ)) * (ω * (1 - ω)) +
          (m : ℝ) * ((ω - d) ^ 2 + d * (1 - d))) :=
      mul_nonneg (mul_nonneg hs.le (pow_nonneg (mul_nonneg hω.1.le (sub_pos.mpr hω.2).le) _))
        hquad
    have hpos_num : 0 < (n + 1 : ℝ) * D ω - D' * (ω - d) := by rw [hnum]; linarith
    exact mul_pos hpos1 hpos_num

/-- Derivative of `gAIM d s n m` at `0` equals `1` when `2 ≤ m`. -/
theorem hasDerivAt_gAIM_zero {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) : HasDerivAt (gAIM d s n m) 1 0 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m
  have hg_eq : gAIM d s n m = rationalMapping d n D := by
    ext ω; rw [gAIM_def, rationalMapping_def]
  have hD0 : D 0 = (-d) ^ n := by simp [D, zero_pow (by omega : m ≠ 0)]
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  have hD' : HasDerivAt D ((n : ℝ) * (-d) ^ (n - 1)) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (-d) ^ (n - 1)) 0 := by
      simpa [zero_sub, mul_one] using ((hasDerivAt_id (0 : ℝ)).sub_const d).fun_pow n
    have hq : HasDerivAt (fun t : ℝ ↦ s * (t * (1 - t)) ^ m) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - 0) + 0 * (-1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).const_sub 1)
      convert (h1.fun_pow m).const_mul s using 1
      simp [zero_pow (by omega : m - 1 ≠ 0)]
    rw [← add_zero ((n : ℝ) * (-d) ^ (n - 1))]
    exact hp.add hq
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD' hD0_ne
  rw [hg_eq]
  convert hrat using 1
  have hpow : (-d) ^ (n - 1) * (-d) = (-d) ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hk, Nat.add_sub_cancel, pow_succ]
  have hnum : (n + 1 : ℝ) * (-d) ^ n - (n : ℝ) * (-d) ^ (n - 1) * (0 - d) = (-d) ^ n := by
    calc (n + 1 : ℝ) * (-d) ^ n - (n : ℝ) * (-d) ^ (n - 1) * (0 - d)
        = (n + 1 : ℝ) * (-d) ^ n - (n : ℝ) * ((-d) ^ (n - 1) * (-d)) := by ring
      _ = (-d) ^ n := by rw [hpow]; ring
  rw [hD0, zero_sub]
  have hnum' : (n + 1 : ℝ) * (-d) ^ n - (n : ℝ) * (-d) ^ (n - 1) * (-d) = (-d) ^ n := by
    simpa [zero_sub] using hnum
  rw [hnum']
  have hdn : (-d) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hd.1.ne')
  field_simp [hdn]

/-- Derivative of `gAIM d s n m` at `1` equals `1` when `2 ≤ m`. -/
theorem hasDerivAt_gAIM_one {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) : HasDerivAt (gAIM d s n m) 1 1 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m
  have hg_eq : gAIM d s n m = rationalMapping d n D := by
    ext ω; rw [gAIM_def, rationalMapping_def]
  have hD1 : D 1 = (1 - d) ^ n := by simp [D, zero_pow (by omega : m ≠ 0)]
  have hD1_ne : D 1 ≠ 0 := by rw [hD1]; exact (pow_pos (sub_pos.mpr hd.2) n).ne'
  have hD' : HasDerivAt D ((n : ℝ) * (1 - d) ^ (n - 1)) 1 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - d) ^ n) ((n : ℝ) * (1 - d) ^ (n - 1)) 1 := by
      simpa [mul_one] using ((hasDerivAt_id (1 : ℝ)).sub_const d).fun_pow n
    have hq : HasDerivAt (fun t : ℝ ↦ s * (t * (1 - t)) ^ m) 0 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - 1) + 1 * (-1)) 1 :=
        (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_id (1 : ℝ)).const_sub 1)
      rw [show (0 : ℝ) = s * ((m : ℝ) * (1 * (1 - 1)) ^ (m - 1) *
          (1 * (1 - 1) + 1 * (-1))) by simp [zero_pow (by omega : m - 1 ≠ 0)]]
      exact (h1.fun_pow m).const_mul s
    rw [← add_zero ((n : ℝ) * (1 - d) ^ (n - 1))]
    exact hp.add hq
  have hrat := hasDerivAt_rationalMapping (d := d) (n := n) hD' hD1_ne
  rw [hg_eq]
  convert hrat using 1
  rw [hD1]
  have hpow' : (1 - d) ^ (n - 1) * (1 - d) = (1 - d) ^ n := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hk, Nat.add_sub_cancel, pow_succ]
  have hnum : (n + 1 : ℝ) * (1 - d) ^ n - (n : ℝ) * (1 - d) ^ (n - 1) * (1 - d) = (1 - d) ^ n := by
    rw [mul_assoc, hpow']; ring
  rw [hnum]
  have hdn : (1 - d) ^ n ≠ 0 := (pow_pos (sub_pos.mpr hd.2) n).ne'
  field_simp [hdn]

/-- Higher derivatives of `gAIM d s n m` at `d` vanish for `1 ≤ j ≤ n`. -/
theorem iteratedDeriv_gAIM_target {d s : ℝ} {n m j : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hn : Even n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (gAIM d s n m) d = 0 := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m
  have hg_eq : gAIM d s n m = rationalMapping d n D := by
    ext ω; rw [gAIM_def, rationalMapping_def]
  have hDd : D d ≠ 0 := (gAIM_denom_pos hd hs hn ⟨hd.1.le, hd.2.le⟩).ne'
  rw [hg_eq]
  exact iteratedDeriv_rationalMapping_eq_zero (by fun_prop) hDd hj1 hjn

/-- Local `(ω - d)^(n + 1)` asymptotic bound for `gAIM d s n m` around `d`. -/
theorem gAIM_sub_isBigO {d s : ℝ} {n m : ℕ} (hd : d ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hn : Even n) :
    (fun ω : ℝ ↦ gAIM d s n m ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  let D : ℝ → ℝ := fun t ↦ (t - d) ^ n + s * (t * (1 - t)) ^ m
  have hg_eq : gAIM d s n m = rationalMapping d n D := by
    ext ω; rw [gAIM_def, rationalMapping_def]
  have hDd : D d ≠ 0 := (gAIM_denom_pos hd hs hn ⟨hd.1.le, hd.2.le⟩).ne'
  rw [hg_eq]
  exact rationalMapping_sub_isBigO (by fun_prop) hDd

/-- Fifth-order accuracy of WENO-AIM at critical points for `0 < s`, even `n`, `2 ≤ n`. -/
theorem wenoAIM_fifth_order {f : ℝ → ℝ} {x s : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hs : 0 < s) {n m : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gAIM (NumericalAnalysis.weno5LinearWeight k) s n m) (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon
            (mappedWeights (fun k ↦ gAIM (NumericalAnalysis.weno5LinearWeight k) s n m) (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order_of_order_one hf hn2 hωPos hωNeg
    (fun k ↦ gAIM_sub_isBigO (weno5LinearWeight_mem_Ioo k) hs hn)
    (fun k ↦ gAIM_sub_isBigO (weno5LinearWeight_mem_Ioo k) hs hn)

end WenoAIM

end Papers.arxiv_2209_13087
