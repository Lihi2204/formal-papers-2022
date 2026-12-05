module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Phase Thresholds, Rate Inequalities, and Scaling Witnesses

This module establishes the analytic threshold structure governing the first- and second-moment
phase transitions for multiway perfect partitions of random integers (`arXiv:2210.00656`) under
standard Lean axioms.

## Main declarations

* `thresholdRateFn` and `criticalEta`: the rate function `exp((ν - 1) η) / (ν e η)`, strict
  antitonicity on `(0, (ν - 1)⁻¹]` and strict monotonicity on `[(ν - 1)⁻¹, ∞)`, unique roots in
  `(0, (ν - 1)⁻¹)` and `((ν - 1)⁻¹, 2 log ν / (ν - 1))`, and reciprocal threshold bounds.
* `nine_div_exp_two_le_nine_mul_exp`, `three_div_exp_one_lt_nine_mul_exp`, and
  `one_lt_sub_one_div_two_log`: middle-regime and remainder rate comparison inequalities.
* `secondMomentThreshold`: the second-moment threshold `2 (ν - 1) / log ((1 - 2 ν⁻²)⁻¹)` and
  strict comparisons with `2 (ν - 1)`, `2 / log 3`, and `2 / criticalEta ν`.
* `firstMomentMainScale`, `exists_exp_le_firstMomentMainScale_of_lt`,
  `exists_exp_le_firstMomentMainScale`, and `exists_exp_le_firstMomentMainScale_of_atTop`:
  exponential growth of `(ν^n / M^(ν - 1)) / n^((ν - 1) / 2)` in supercritical regimes.
* `expScaleSeq`: explicit integer scaling sequences `⌊exp(α n)⌋₊ + 1` and concrete joint
  non-vacuity witnesses across all subcritical and supercritical regimes.

## Source correspondence

Corresponds to the threshold definitions, root uniqueness arguments, and rate-comparison
inequalities in `main.tex` (`arXiv:2210.00656`), Sections 1, 3, 4.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2210_00656

/-! ### Critical root function and `criticalEta` -/

/-- The critical rate function `f_ν(η) = exp((ν - 1) η) / (ν e η)` for `ν`-way partitions. -/
noncomputable def thresholdRateFn (ν : ℕ) (η : ℝ) : ℝ :=
  Real.exp (((ν : ℝ) - 1) * η) / ((ν : ℝ) * Real.exp 1 * η)

/-- Unfolding lemma for `thresholdRateFn`. -/
lemma thresholdRateFn_def (ν : ℕ) (η : ℝ) :
    thresholdRateFn ν η = Real.exp (((ν : ℝ) - 1) * η) / ((ν : ℝ) * Real.exp 1 * η) := rfl

private lemma exp_one_mul_log_le {x : ℝ} (hx : 0 < x) : Real.exp 1 * Real.log x ≤ x := by
  have hle := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at hle
  exact (le_div_iff₀' (Real.exp_pos 1)).mp (by linarith)

private lemma one_lt_two_mul_log {ν : ℕ} (hν : 2 ≤ ν) : 1 < 2 * Real.log (ν : ℝ) := by
  have hν2 : (2 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlog := Real.log_lt_log (Real.exp_pos 1)
    (by nlinarith [Real.exp_one_lt_d9] : Real.exp 1 < (ν : ℝ) ^ 2)
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog; linarith

private lemma one_lt_log_three : 1 < Real.log 3 := by
  simpa [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)

private lemma continuousOn_thresholdRateFn {ν : ℕ} (hν : 1 ≤ ν) {s : Set ℝ}
    (hs : ∀ η ∈ s, 0 < η) : ContinuousOn (thresholdRateFn ν) s :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun η hη ↦
    mul_ne_zero (mul_ne_zero (Nat.cast_pos.mpr hν).ne' (Real.exp_pos 1).ne') (hs η hη).ne'

/-- At `η = ((ν : ℝ) - 1)⁻¹` (`2 ≤ ν`), `thresholdRateFn ν` equals `1 - (ν : ℝ)⁻¹`. -/
theorem thresholdRateFn_at_inv_sub_one {ν : ℕ} (hν : 2 ≤ ν) :
    thresholdRateFn ν (((ν : ℝ) - 1)⁻¹) = 1 - (ν : ℝ)⁻¹ := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (ν : ℝ) - 1 ≠ 0 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [thresholdRateFn_def, mul_inv_cancel₀ hsub]; field_simp

/-- At `η = ((ν : ℝ) - 1)⁻¹` (`2 ≤ ν`), `thresholdRateFn ν` is strictly less than `1`. -/
theorem thresholdRateFn_at_inv_sub_one_lt_one {ν : ℕ} (hν : 2 ≤ ν) :
    thresholdRateFn ν (((ν : ℝ) - 1)⁻¹) < 1 := by
  rw [thresholdRateFn_at_inv_sub_one hν]
  linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (by omega : 0 < ν))]

/-- Closed form of `thresholdRateFn ν` at `2 log ν / (ν - 1)` for `2 ≤ ν`. -/
theorem thresholdRateFn_two_log_div {ν : ℕ} (hν : 2 ≤ ν) :
    thresholdRateFn ν (2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1)) =
      (ν : ℝ) * ((ν : ℝ) - 1) / (2 * Real.exp 1 * Real.log (ν : ℝ)) := by
  have hν2 : (2 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hsub : (ν : ℝ) - 1 ≠ 0 := by linarith
  have hlog : Real.log (ν : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [thresholdRateFn_def, mul_div_cancel₀ _ hsub]
  have hexp : Real.exp (2 * Real.log (ν : ℝ)) = (ν : ℝ) ^ 2 := by
    rw [show 2 * Real.log (ν : ℝ) = Real.log ((ν : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.exp_log (by positivity)
  rw [hexp]; field_simp

/-- For `4 ≤ ν`, `thresholdRateFn ν (2 log ν / (ν - 1))` is strictly greater than `1`. -/
theorem one_lt_thresholdRateFn_two_log_div {ν : ℕ} (hν : 4 ≤ ν) :
    1 < thresholdRateFn ν (2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1)) := by
  rw [thresholdRateFn_two_log_div (by omega)]
  have hν4 : (4 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlog_pos : 0 < Real.log (ν : ℝ) := Real.log_pos (by linarith)
  rw [one_lt_div (by positivity)]
  nlinarith [exp_one_mul_log_le (by linarith : (0 : ℝ) < (ν : ℝ))]

private lemma inv_sub_one_lt_two_log_div {ν : ℕ} (hν : 2 ≤ ν) :
    ((ν : ℝ) - 1)⁻¹ < 2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1) := by
  rw [← one_div]
  exact div_lt_div_of_pos_right (one_lt_two_mul_log hν)
    (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν])

private lemma hasDerivAt_thresholdRateFn (ν : ℕ) {η : ℝ} (hη : η ≠ 0) :
    HasDerivAt (thresholdRateFn ν)
      (Real.exp (((ν : ℝ) - 1) * η) * (((ν : ℝ) - 1) * η - 1) /
        ((ν : ℝ) * Real.exp 1 * η ^ 2)) η := by
  have hfn : thresholdRateFn ν = fun x : ℝ ↦
      ((ν : ℝ) * Real.exp 1)⁻¹ * (Real.exp (((ν : ℝ) - 1) * x) * x⁻¹) := by
    ext x; simp only [thresholdRateFn_def]; ring
  rw [hfn]
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (((ν : ℝ) - 1) * x))
      (Real.exp (((ν : ℝ) - 1) * η) * ((ν : ℝ) - 1)) η := by
    simpa using (((hasDerivAt_id η).const_mul ((ν : ℝ) - 1)).exp)
  refine ((hd_exp.mul (hasDerivAt_inv hη)).const_mul (((ν : ℝ) * Real.exp 1)⁻¹)).congr_deriv ?_
  have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  · have hνR : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hν0; field_simp; ring

/-- For `2 ≤ ν`, `thresholdRateFn ν` is strictly increasing on `[(ν - 1)⁻¹, ∞)`. -/
theorem strictMonoOn_thresholdRateFn {ν : ℕ} (hν : 2 ≤ ν) :
    StrictMonoOn (thresholdRateFn ν) (Set.Ici (((ν : ℝ) - 1)⁻¹)) := by
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hinv_pos : 0 < ((ν : ℝ) - 1)⁻¹ := inv_pos.mpr hsub_pos
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_thresholdRateFn (by omega) fun _ hη ↦ lt_of_lt_of_le hinv_pos hη) ?_
  rw [interior_Ici]; intro η hη
  have hη_pos : 0 < η := lt_trans hinv_pos hη
  rw [(hasDerivAt_thresholdRateFn ν hη_pos.ne').deriv]
  have hmul : 1 < ((ν : ℝ) - 1) * η := (inv_lt_iff_one_lt_mul₀' hsub_pos).mp hη
  exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by positivity)

/-- For `2 ≤ ν`, `thresholdRateFn ν` is strictly decreasing on `(0, (ν - 1)⁻¹]`. -/
theorem strictAntiOn_thresholdRateFn {ν : ℕ} (hν : 2 ≤ ν) :
    StrictAntiOn (thresholdRateFn ν) (Set.Ioc 0 (((ν : ℝ) - 1)⁻¹)) := by
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (continuousOn_thresholdRateFn (by omega) fun _ hη ↦ hη.1) ?_
  rw [interior_Ioc]; intro η hη
  have hη_pos : 0 < η := hη.1
  rw [(hasDerivAt_thresholdRateFn ν hη_pos.ne').deriv]
  have hmul : ((ν : ℝ) - 1) * η < 1 := by
    simpa [mul_inv_cancel₀ hsub_pos.ne'] using mul_lt_mul_of_pos_left hη.2 hsub_pos
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith))
    (by positivity)

/-- For `2 ≤ ν`, `thresholdRateFn ν η = 1` has a unique solution in `(0, (ν - 1)⁻¹)`. -/
theorem existsUnique_thresholdRateFn_eq_one_Ioo_zero {ν : ℕ} (hν : 2 ≤ ν) :
    ∃! η : ℝ, η ∈ Set.Ioo 0 (((ν : ℝ) - 1)⁻¹) ∧ thresholdRateFn ν η = 1 := by
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  set η₀ : ℝ := ((ν : ℝ) * Real.exp 1)⁻¹
  set η₁ : ℝ := ((ν : ℝ) - 1)⁻¹
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_lt : η₀ < η₁ := inv_strictAnti₀ hsub_pos
    (by nlinarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hf₀ : 1 < thresholdRateFn ν η₀ := by
    rw [thresholdRateFn_def, mul_inv_cancel₀ (by positivity), div_one]
    exact Real.one_lt_exp_iff.mpr (mul_pos hsub_pos hη₀_pos)
  have hf₁ : thresholdRateFn ν η₁ < 1 := thresholdRateFn_at_inv_sub_one_lt_one hν
  obtain ⟨η, hη_mem, hfη⟩ := intermediate_value_Icc' hη₀_lt.le
    (continuousOn_thresholdRateFn (by omega) fun _ h ↦ lt_of_lt_of_le hη₀_pos h.1)
    ⟨hf₁.le, hf₀.le⟩
  have hIoo : η ∈ Set.Ioo 0 η₁ :=
    ⟨lt_of_lt_of_le hη₀_pos hη_mem.1, lt_of_le_of_ne hη_mem.2 fun h ↦ by subst h; linarith⟩
  exact ⟨η, ⟨hIoo, hfη⟩, fun η' ⟨hη'Ioo, hfη'⟩ ↦
    (strictAntiOn_thresholdRateFn hν).injOn ⟨hη'Ioo.1, hη'Ioo.2.le⟩ ⟨hIoo.1, hIoo.2.le⟩
      (hfη'.trans hfη.symm)⟩

/-- For `4 ≤ ν`, `thresholdRateFn ν η = 1` has a unique solution in
`((ν - 1)⁻¹, 2 log ν / (ν - 1))`. -/
theorem existsUnique_thresholdRateFn_eq_one {ν : ℕ} (hν : 4 ≤ ν) :
    ∃! η : ℝ,
      η ∈ Set.Ioo (((ν : ℝ) - 1)⁻¹) (2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1)) ∧
        thresholdRateFn ν η = 1 := by
  have hν2 : 2 ≤ ν := by omega
  set a : ℝ := ((ν : ℝ) - 1)⁻¹
  set b : ℝ := 2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1)
  have ha_pos : 0 < a := inv_pos.mpr (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν2])
  have hfa : thresholdRateFn ν a < 1 := thresholdRateFn_at_inv_sub_one_lt_one hν2
  have hfb : 1 < thresholdRateFn ν b := one_lt_thresholdRateFn_two_log_div hν
  obtain ⟨η, hη_mem, hfη⟩ := intermediate_value_Icc (inv_sub_one_lt_two_log_div hν2).le
    (continuousOn_thresholdRateFn (by omega) fun _ h ↦ lt_of_lt_of_le ha_pos h.1)
    ⟨hfa.le, hfb.le⟩
  have hIoo : η ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hη_mem.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hη_mem.2 fun h ↦ by subst h; linarith⟩
  exact ⟨η, ⟨hIoo, hfη⟩, fun η' ⟨hη'Ioo, hfη'⟩ ↦
    (strictMonoOn_thresholdRateFn hν2).injOn hη'Ioo.1.le hIoo.1.le (hfη'.trans hfη.symm)⟩

/-- The critical root `η(ν)` for `4 ≤ ν`: the unique solution of `thresholdRateFn ν η = 1` in
`((ν - 1)⁻¹, 2 log ν / (ν - 1))` (and `0` for `ν < 4`). -/
noncomputable def criticalEta (ν : ℕ) : ℝ :=
  if hν : 4 ≤ ν then (existsUnique_thresholdRateFn_eq_one hν).choose else 0

/-- Unfolding lemma for `criticalEta`. -/
lemma criticalEta_def (ν : ℕ) :
    criticalEta ν = if hν : 4 ≤ ν then (existsUnique_thresholdRateFn_eq_one hν).choose else 0 := rfl

/-- For `ν < 4`, `criticalEta ν` defaults to `0`. -/
theorem criticalEta_of_lt {ν : ℕ} (hν : ν < 4) : criticalEta ν = 0 := by
  rw [criticalEta_def]; split_ifs with h; · omega
  rfl

/-- For `4 ≤ ν`, `criticalEta ν` lies in `((ν - 1)⁻¹, 2 log ν / (ν - 1))`. -/
theorem criticalEta_mem_Ioo {ν : ℕ} (hν : 4 ≤ ν) :
    criticalEta ν ∈ Set.Ioo (((ν : ℝ) - 1)⁻¹) (2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1)) := by
  rw [criticalEta_def]; split_ifs
  exact (existsUnique_thresholdRateFn_eq_one hν).choose_spec.1.1

/-- Lower bound `(ν - 1)⁻¹ < criticalEta ν` for `4 ≤ ν`. -/
theorem inv_sub_one_lt_criticalEta {ν : ℕ} (hν : 4 ≤ ν) : ((ν : ℝ) - 1)⁻¹ < criticalEta ν :=
  (criticalEta_mem_Ioo hν).1

/-- Strict positivity of `criticalEta ν` for `4 ≤ ν`. -/
theorem criticalEta_pos {ν : ℕ} (hν : 4 ≤ ν) : 0 < criticalEta ν :=
  lt_trans (inv_pos.mpr (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]))
    (inv_sub_one_lt_criticalEta hν)

/-- Upper bound `criticalEta ν < 2 log ν / (ν - 1)` for `4 ≤ ν`. -/
theorem criticalEta_lt_two_log_div {ν : ℕ} (hν : 4 ≤ ν) :
    criticalEta ν < 2 * Real.log (ν : ℝ) / ((ν : ℝ) - 1) :=
  (criticalEta_mem_Ioo hν).2

/-- Defining root equation `thresholdRateFn ν (criticalEta ν) = 1` for `4 ≤ ν`. -/
theorem thresholdRateFn_criticalEta {ν : ℕ} (hν : 4 ≤ ν) :
    thresholdRateFn ν (criticalEta ν) = 1 := by
  rw [criticalEta_def]; split_ifs
  exact (existsUnique_thresholdRateFn_eq_one hν).choose_spec.1.2

/-- On `[(ν - 1)⁻¹, criticalEta ν)`, `thresholdRateFn ν` is strictly less than `1`. -/
theorem thresholdRateFn_lt_one_of_lt_criticalEta {ν : ℕ} (hν : 4 ≤ ν) {η : ℝ}
    (hlo : ((ν : ℝ) - 1)⁻¹ ≤ η) (hhi : η < criticalEta ν) : thresholdRateFn ν η < 1 := by
  rw [← thresholdRateFn_criticalEta hν]
  exact strictMonoOn_thresholdRateFn (by omega) hlo (inv_sub_one_lt_criticalEta hν).le hhi

/-- Above `criticalEta ν`, `thresholdRateFn ν` is strictly greater than `1`. -/
theorem one_lt_thresholdRateFn_of_criticalEta_lt {ν : ℕ} (hν : 4 ≤ ν) {η : ℝ}
    (h : criticalEta ν < η) : 1 < thresholdRateFn ν η := by
  rw [← thresholdRateFn_criticalEta hν]
  have hlo := (inv_sub_one_lt_criticalEta hν).le
  exact strictMonoOn_thresholdRateFn (by omega) hlo (hlo.trans h.le) h

/-- For `4 ≤ ν`, `(ν - 1) / log ν < 2 / criticalEta ν`. -/
theorem sub_one_div_log_lt_two_div_criticalEta {ν : ℕ} (hν : 4 ≤ ν) :
    ((ν : ℝ) - 1) / Real.log (ν : ℝ) < 2 / criticalEta ν := by
  have hν4 : (4 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith
  rw [div_lt_div_iff₀ (Real.log_pos (by linarith)) (criticalEta_pos hν)]
  linarith [(lt_div_iff₀ hsub_pos).mp (criticalEta_lt_two_log_div hν)]

/-- For `4 ≤ ν`, `2 / log ν < 2 / criticalEta ν`. -/
theorem two_div_log_lt_two_div_criticalEta {ν : ℕ} (hν : 4 ≤ ν) :
    2 / Real.log (ν : ℝ) < 2 / criticalEta ν := by
  have hν4 : (4 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  exact lt_trans (div_lt_div_of_pos_right (by linarith) (Real.log_pos (by linarith)))
    (sub_one_div_log_lt_two_div_criticalEta hν)

/-- For `4 ≤ ν`, `2 / criticalEta ν < 2 (ν - 1)`. -/
theorem two_div_criticalEta_lt_two_mul_sub_one {ν : ℕ} (hν : 4 ≤ ν) :
    2 / criticalEta ν < 2 * ((ν : ℝ) - 1) := by
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]
  rw [div_lt_iff₀ (criticalEta_pos hν)]
  linarith [(inv_lt_iff_one_lt_mul₀' hsub_pos).mp (inv_sub_one_lt_criticalEta hν)]

/-! ### Remainder and second-moment rate comparison inequalities -/

/-- On `[1 / 2, 1]`, `9 τ exp(-2 τ)` attains its minimum `9 / exp 2` at `τ = 1`. -/
theorem nine_div_exp_two_le_nine_mul_exp {τ : ℝ} (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    9 / Real.exp 2 ≤ 9 * τ * Real.exp (-2 * τ) := by
  have hanti : StrictAntiOn (fun t : ℝ ↦ 9 * t * Real.exp (-2 * t)) (Set.Ici (1 / 2 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) ?_
    rw [interior_Ici]; intro t ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ 9 * x) 9 t := by
      simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)
    have hd : HasDerivAt (fun x : ℝ ↦ 9 * x * Real.exp (-2 * x))
        (9 * Real.exp (-2 * t) + 9 * t * (Real.exp (-2 * t) * (-2))) t := hd1.mul hd2
    rw [hd.deriv]; nlinarith [Set.mem_Ioi.mp ht, Real.exp_pos (-2 * t)]
  have hle : 9 * (1 : ℝ) * Real.exp (-2 * (1 : ℝ)) ≤ 9 * τ * Real.exp (-2 * τ) := by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact le_rfl
    · exact (hanti hτ.1 (by norm_num : (1 / 2 : ℝ) ≤ 1) hlt).le
  have hval : 9 * (1 : ℝ) * Real.exp (-2 * (1 : ℝ)) = 9 / Real.exp 2 := by
    rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.exp_neg]; ring
  rwa [hval] at hle

/-- For every `τ ∈ [1 / 2, 1]`, `3 / e < 9 τ exp(-2 τ)`. -/
theorem three_div_exp_one_lt_nine_mul_exp {τ : ℝ} (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    3 / Real.exp 1 < 9 * τ * Real.exp (-2 * τ) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
  have hstrict : 3 / Real.exp 1 < 9 / Real.exp 2 := by
    rw [hexp2, div_lt_div_iff₀ he_pos (mul_pos he_pos he_pos)]; nlinarith [Real.exp_one_lt_d9]
  exact lt_of_lt_of_le hstrict (nine_div_exp_two_le_nine_mul_exp hτ)

/-- For `2 ≤ ν`, `(ν - 1) / (2 log ν) < ν - 1`. -/
theorem sub_one_div_two_log_lt_sub_one {ν : ℕ} (hν : 2 ≤ ν) :
    ((ν : ℝ) - 1) / (2 * Real.log (ν : ℝ)) < (ν : ℝ) - 1 :=
  div_lt_self (by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν]) (one_lt_two_mul_log hν)

/-- For `ν = 3`, `(3 - 1) / (2 log 3) < 1`. -/
theorem sub_one_div_two_log_three_lt_one : ((3 : ℝ) - 1) / (2 * Real.log 3) < 1 := by
  have h1 := one_lt_log_three
  rw [div_lt_one (by linarith)]; linarith

/-- For `4 ≤ ν`, `1 < (ν - 1) / (2 log ν)`. -/
theorem one_lt_sub_one_div_two_log {ν : ℕ} (hν : 4 ≤ ν) :
    1 < ((ν : ℝ) - 1) / (2 * Real.log (ν : ℝ)) := by
  have hν4 : (4 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hlog_pos : 0 < Real.log (ν : ℝ) := Real.log_pos (by linarith)
  rw [one_lt_div (by positivity)]
  rcases eq_or_lt_of_le hν with rfl | hν5
  · have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    push_cast; rw [hlog4]; linarith [Real.log_two_lt_d9]
  · have hν5R : (5 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr (by omega : 5 ≤ ν)
    nlinarith [exp_one_mul_log_le (by linarith : (0 : ℝ) < (ν : ℝ)), Real.exp_one_gt_d9]

/-- The second-moment phase threshold `2 (ν - 1) / log ((1 - 2 ν⁻²)⁻¹)`. -/
noncomputable def secondMomentThreshold (ν : ℕ) : ℝ :=
  2 * ((ν : ℝ) - 1) / Real.log ((1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹)

/-- Unfolding lemma for `secondMomentThreshold`. -/
lemma secondMomentThreshold_def (ν : ℕ) :
    secondMomentThreshold ν = 2 * ((ν : ℝ) - 1) / Real.log ((1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹) := rfl

private lemma inv_sq_le_ninth {ν : ℕ} (hν : 3 ≤ ν) : ((ν : ℝ) ^ 2)⁻¹ ≤ (9 : ℝ)⁻¹ :=
  inv_anti₀ (by norm_num) (by nlinarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hν])

/-- For `3 ≤ ν`, `0 < log ((1 - 2 ν⁻²)⁻¹)`. -/
theorem log_inv_one_sub_two_inv_sq_pos {ν : ℕ} (hν : 3 ≤ ν) :
    0 < Real.log ((1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < 2 * ((ν : ℝ) ^ 2)⁻¹ := by positivity
  have hinv_le := inv_sq_le_ninth hν
  exact Real.log_pos ((one_lt_inv₀ (by linarith)).mpr (by linarith))

/-- For `3 ≤ ν`, `log ((1 - 2 ν⁻²)⁻¹) < 1`. -/
theorem log_inv_one_sub_two_inv_sq_lt_one {ν : ℕ} (hν : 3 ≤ ν) :
    Real.log ((1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹) < 1 := by
  have hsub_ge : (7 / 9 : ℝ) ≤ 1 - 2 * ((ν : ℝ) ^ 2)⁻¹ := by linarith [inv_sq_le_ninth hν]
  have hinv_le : (1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹ ≤ 9 / 7 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 9) hsub_ge; norm_num at h; exact h
  have he2 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlt : (1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹ < Real.exp 1 := by linarith
  simpa [Real.log_exp] using Real.log_lt_log (inv_pos.mpr (by linarith)) hlt

/-- For `3 ≤ ν`, `2 (ν - 1) < secondMomentThreshold ν`. -/
theorem two_mul_sub_one_lt_secondMomentThreshold {ν : ℕ} (hν : 3 ≤ ν) :
    2 * ((ν : ℝ) - 1) < secondMomentThreshold ν := by
  rw [secondMomentThreshold_def, lt_div_iff₀ (log_inv_one_sub_two_inv_sq_pos hν)]
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  nlinarith [log_inv_one_sub_two_inv_sq_lt_one hν]

/-- Explicit polynomial upper bound `secondMomentThreshold ν ≤ (ν - 1) ν²` for `3 ≤ ν`. -/
theorem secondMomentThreshold_le_sub_one_mul_sq {ν : ℕ} (hν : 3 ≤ ν) :
    secondMomentThreshold ν ≤ ((ν : ℝ) - 1) * (ν : ℝ) ^ 2 := by
  rw [secondMomentThreshold_def, div_le_iff₀ (log_inv_one_sub_two_inv_sq_pos hν)]
  have hν3 : (3 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hsub_pos : 0 < 1 - 2 * ((ν : ℝ) ^ 2)⁻¹ := by linarith [inv_sq_le_ninth hν]
  have hlog_ge : 2 * ((ν : ℝ) ^ 2)⁻¹ ≤ Real.log ((1 - 2 * ((ν : ℝ) ^ 2)⁻¹)⁻¹) := by
    rw [Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hsub_pos]
  have hmul : 2 * ((ν : ℝ) - 1) = (((ν : ℝ) - 1) * (ν : ℝ) ^ 2) * (2 * ((ν : ℝ) ^ 2)⁻¹) := by
    have hν0 : (ν : ℝ) ^ 2 ≠ 0 := by nlinarith
    field_simp
  rw [hmul]; exact mul_le_mul_of_nonneg_left hlog_ge (by nlinarith)

/-- For `3 ≤ ν`, `secondMomentThreshold ν ≠ 2 (ν - 1)`. -/
theorem secondMomentThreshold_ne_two_mul_sub_one {ν : ℕ} (hν : 3 ≤ ν) :
    secondMomentThreshold ν ≠ 2 * ((ν : ℝ) - 1) :=
  (two_mul_sub_one_lt_secondMomentThreshold hν).ne'

/-- For `ν = 3`, `4 < secondMomentThreshold 3`. -/
theorem four_lt_secondMomentThreshold_three : 4 < secondMomentThreshold 3 := by
  have h := two_mul_sub_one_lt_secondMomentThreshold (by decide : 3 ≤ 3); norm_num at h; exact h

/-- For `ν = 3`, `2 / log 3 < secondMomentThreshold 3`. -/
theorem two_div_log_three_lt_secondMomentThreshold :
    2 / Real.log 3 < secondMomentThreshold 3 := by
  have h1 := one_lt_log_three
  have hlt2 : 2 / Real.log (3 : ℝ) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith [four_lt_secondMomentThreshold_three]

/-- `secondMomentThreshold 3` is distinct from the excluded value `2`. -/
theorem secondMomentThreshold_three_ne_two : secondMomentThreshold 3 ≠ 2 := by
  linarith [four_lt_secondMomentThreshold_three]

/-- `secondMomentThreshold 3` is distinct from the excluded value `4`. -/
theorem secondMomentThreshold_three_ne_four : secondMomentThreshold 3 ≠ 4 :=
  four_lt_secondMomentThreshold_three.ne'

/-- For `4 ≤ ν`, `2 / criticalEta ν < secondMomentThreshold ν`. -/
theorem two_div_criticalEta_lt_secondMomentThreshold {ν : ℕ} (hν : 4 ≤ ν) :
    2 / criticalEta ν < secondMomentThreshold ν :=
  lt_trans (two_div_criticalEta_lt_two_mul_sub_one hν)
    (two_mul_sub_one_lt_secondMomentThreshold (by omega))

/-! ### Exponential growth of the main first-moment scale -/

/-- The leading scale `(ν^n / M^(ν - 1)) / n^((ν - 1) / 2)` of the expected perfect partition
count. -/
noncomputable def firstMomentMainScale (ν n M : ℕ) : ℝ :=
  ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2)

/-- Unfolding lemma for `firstMomentMainScale`. -/
lemma firstMomentMainScale_def (ν n M : ℕ) :
    firstMomentMainScale ν n M =
      ((ν : ℝ) ^ n / (M : ℝ) ^ (ν - 1)) / (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := rfl

private lemma eventually_rpow_le_exp_mul {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ p ≤ Real.exp (c * (n : ℝ)) := by
  set β : ℝ := c / (2 * p)
  have hβ_pos : 0 < β := div_pos hc (mul_pos zero_lt_two hp)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((-p * (1 + Real.log β)) / (c / 2))] with n hn1 hnB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.rpow_def_of_pos hn_pos, Real.exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hβ_pos hn_pos)
  rw [Real.log_mul hβ_pos.ne' hn_pos.ne'] at hlog
  have hp_mul : p * Real.log (n : ℝ) ≤ p * β * (n : ℝ) - p * (1 + Real.log β) := by nlinarith
  have hpβ : p * β = c / 2 := by simp only [β]; field_simp
  rw [hpβ] at hp_mul
  linarith [(div_le_iff₀ (half_pos hc)).mp hnB]

private lemma exists_exp_le_firstMomentMainScale_of_eventually_lt {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ' : ℝ}
    (hκ' : ((ν : ℝ) - 1) / Real.log (ν : ℝ) < κ')
    (hev : ∀ᶠ n : ℕ in atTop, κ' < (n : ℝ) / Real.log (M n : ℝ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
  have hν2 : (2 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by linarith
  have hsub_pos : 0 < (ν : ℝ) - 1 := by linarith
  have hlogν_pos : 0 < Real.log (ν : ℝ) := Real.log_pos (by linarith)
  have hκ'_pos : 0 < κ' := lt_trans (div_pos hsub_pos hlogν_pos) hκ'
  set δ : ℝ := Real.log (ν : ℝ) - ((ν : ℝ) - 1) / κ'
  have hδ_pos : 0 < δ := by
    have hlt : ((ν : ℝ) - 1) / κ' < Real.log (ν : ℝ) := by
      rw [div_lt_iff₀ hκ'_pos]; linarith [(div_lt_iff₀ hlogν_pos).mp hκ']
    linarith
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 2, hev,
    eventually_rpow_le_exp_mul (half_pos hsub_pos) (half_pos hδ_pos)] with n hn1 hMn2 hκn hrpow
  have hMn_gt1 : (1 : ℝ) < (M n : ℝ) := by linarith [Nat.ofNat_le_cast (α := ℝ) |>.mpr hMn2]
  have hMn_pos : (0 : ℝ) < (M n : ℝ) := by linarith
  have hlogM_lt : Real.log (M n : ℝ) < (n : ℝ) / κ' := by
    rw [lt_div_iff₀ hκ'_pos]; linarith [(lt_div_iff₀ (Real.log_pos hMn_gt1)).mp hκn]
  have hexp_main : Real.exp (δ * (n : ℝ)) ≤ (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) := by
    have hpowν : (ν : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (ν : ℝ)) := by
      rw [← Real.exp_log hν_pos, ← Real.exp_nat_mul]; simp [Real.exp_log hν_pos]
    have hpowM : (M n : ℝ) ^ (ν - 1) = Real.exp (((ν - 1 : ℕ) : ℝ) * Real.log (M n : ℝ)) := by
      rw [← Real.exp_log hMn_pos, ← Real.exp_nat_mul]; simp [Real.exp_log hMn_pos]
    rw [hpowν, hpowM, ← Real.exp_sub, Real.exp_le_exp, Nat.cast_sub (by omega : 1 ≤ ν)]
    have hmul := mul_le_mul_of_nonneg_left hlogM_lt.le hsub_pos.le
    simp only [δ]
    linarith [show ((ν : ℝ) - 1) * ((n : ℝ) / κ') = (((ν : ℝ) - 1) / κ') * (n : ℝ) by ring]
  rw [firstMomentMainScale_def,
    le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)]
  calc
    Real.exp (δ / 2 * (n : ℝ)) * (n : ℝ) ^ (((ν : ℝ) - 1) / 2)
        ≤ Real.exp (δ / 2 * (n : ℝ)) * Real.exp (δ / 2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
    _ = Real.exp (δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ (ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1) := hexp_main

/-- Whenever `(ν - 1) / log ν < κ` (`2 ≤ ν`), `M n → ∞`, and `n / log (M n) → κ`, the leading
first-moment scale grows exponentially fast in `n`. -/
theorem exists_exp_le_firstMomentMainScale_of_lt {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : ((ν : ℝ) - 1) / Real.log (ν : ℝ) < κ)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) :=
  exists_exp_le_firstMomentMainScale_of_eventually_lt hν hM
    (κ' := (((ν : ℝ) - 1) / Real.log (ν : ℝ) + κ) / 2) (by linarith)
    (hlim.eventually (eventually_gt_nhds (by linarith)))

/-- Exponential growth of `firstMomentMainScale` across both supercritical finite-limit regimes:
`ν = 3` with `2 / log 3 < κ` and `4 ≤ ν` with `2 / criticalEta ν < κ`. -/
theorem exists_exp_le_firstMomentMainScale {ν : ℕ} {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {κ : ℝ} (hreg : (ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
  rcases hreg with ⟨rfl, hκ⟩ | ⟨hν4, hκ⟩
  · exact exists_exp_le_firstMomentMainScale_of_lt (by decide) hM (by norm_num; exact hκ) hlim
  · exact exists_exp_le_firstMomentMainScale_of_lt (by omega) hM
      (lt_trans (sub_one_div_log_lt_two_div_criticalEta hν4) hκ) hlim

/-- When `2 ≤ ν`, `M n → ∞`, and `n / log (M n) → ∞`, `firstMomentMainScale` grows exponentially
fast in `n`. -/
theorem exists_exp_le_firstMomentMainScale_of_atTop {ν : ℕ} (hν : 2 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
  have hν2 : (2 : ℝ) ≤ (ν : ℝ) := Nat.ofNat_le_cast.mpr hν
  have hpos : 0 < ((ν : ℝ) - 1) / Real.log (ν : ℝ) :=
    div_pos (by linarith) (Real.log_pos (by linarith))
  exact exists_exp_le_firstMomentMainScale_of_eventually_lt hν hM
    (κ' := 2 * (((ν : ℝ) - 1) / Real.log (ν : ℝ))) (by linarith) (hlim.eventually_gt_atTop _)

/-! ### Concrete intended-domain sequence witnesses -/

/-- Canonical integer scaling sequence `M(n) = ⌊exp(α n)⌋₊ + 1` with `lim (n / log M(n)) = α⁻¹`. -/
noncomputable def expScaleSeq (α : ℝ) (n : ℕ) : ℕ := ⌊Real.exp (α * (n : ℝ))⌋₊ + 1

/-- Unfolding lemma for `expScaleSeq`. -/
lemma expScaleSeq_def (α : ℝ) (n : ℕ) : expScaleSeq α n = ⌊Real.exp (α * (n : ℝ))⌋₊ + 1 := rfl

/-- Every term of `expScaleSeq α` is at least `1`. -/
theorem one_le_expScaleSeq (α : ℝ) (n : ℕ) : 1 ≤ expScaleSeq α n := by simp [expScaleSeq_def]

private lemma exp_lt_expScaleSeq (α : ℝ) (n : ℕ) :
    Real.exp (α * (n : ℝ)) < (expScaleSeq α n : ℝ) := by
  simpa [expScaleSeq_def] using Nat.lt_floor_add_one (Real.exp (α * (n : ℝ)))

private lemma expScaleSeq_le_exp_add_one (α : ℝ) (n : ℕ) :
    (expScaleSeq α n : ℝ) ≤ Real.exp (α * (n : ℝ)) + 1 := by
  rw [expScaleSeq_def]; push_cast; linarith [Nat.floor_le (Real.exp_pos (α * (n : ℝ))).le]

/-- For `α > 0`, `expScaleSeq α n → ∞` as `n → ∞`. -/
theorem tendsto_expScaleSeq_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (expScaleSeq α) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  exact tendsto_atTop_mono (fun n ↦ (exp_lt_expScaleSeq α n).le)
    (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop))

/-- For `α > 0`, `expScaleSeq α` satisfies the exponential upper bound `M(n) = exp(O(n))`. -/
theorem exists_exp_bound_expScaleSeq {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, (expScaleSeq α n : ℝ) ≤ Real.exp (C * (n : ℝ)) := by
  refine ⟨α + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have h1 : (1 : ℝ) ≤ Real.exp (α * (n : ℝ)) := Real.one_le_exp (by positivity)
  have h2 : (2 : ℝ) ≤ Real.exp (n : ℝ) :=
    le_trans (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1)
      (Real.exp_le_exp.mpr (Nat.one_le_cast.mpr hn1))
  calc
    (expScaleSeq α n : ℝ) ≤ Real.exp (α * (n : ℝ)) * 2 :=
      (expScaleSeq_le_exp_add_one α n).trans (by linarith)
    _ ≤ Real.exp (α * (n : ℝ)) * Real.exp (n : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp ((α + 1) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- For `α > 0`, `n / log (expScaleSeq α n) → α⁻¹` as `n → ∞`. -/
theorem tendsto_div_log_expScaleSeq {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq α n : ℝ)) atTop (𝓝 α⁻¹) := by
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (expScaleSeq α n : ℝ) / (n : ℝ)) atTop (𝓝 α) := by
    have hupper : Tendsto (fun n : ℕ ↦ α + Real.log 2 / (n : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hlt : α * (n : ℝ) < Real.log (expScaleSeq α n : ℝ) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (exp_lt_expScaleSeq α n)
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mpr hlt.le
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h1 : (1 : ℝ) ≤ Real.exp (α * (n : ℝ)) := Real.one_le_exp (by positivity)
      have hle2 : (expScaleSeq α n : ℝ) ≤ Real.exp (α * (n : ℝ)) * 2 :=
        (expScaleSeq_le_exp_add_one α n).trans (by linarith)
      have hlog_le : Real.log (expScaleSeq α n : ℝ) ≤ α * (n : ℝ) + Real.log 2 := by
        have h := Real.log_le_log (lt_trans (Real.exp_pos _) (exp_lt_expScaleSeq α n)) hle2
        rwa [Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h
      rw [div_le_iff₀ hn_pos]
      have hcalc : (α + Real.log 2 / (n : ℝ)) * (n : ℝ) = α * (n : ℝ) + Real.log 2 := by
        field_simp
      linarith
  simpa only [inv_div] using hlog_ratio.inv₀ hα.ne'

/-- Concrete intended-domain witness for the subcritical regime (`ν = 3`): `M = expScaleSeq 1`
satisfies `M(n) → ∞`, `M(n) = exp(O(n))`, and `n / log M(n) → 1 < 2 / log 3`. -/
theorem exists_subcritical_witness_three :
    ∃ (M : ℕ → ℕ) (κ : ℝ), (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ) ∧ κ < 2 / Real.log 3 := by
  refine ⟨expScaleSeq 1, 1, one_le_expScaleSeq 1, tendsto_expScaleSeq_atTop one_pos,
    exists_exp_bound_expScaleSeq one_pos, by simpa using tendsto_div_log_expScaleSeq one_pos, ?_⟩
  have he2 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have h3_lt : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]; nlinarith
  have hlog3_lt : Real.log 3 < 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h3_lt
  exact (one_lt_div (Real.log_pos (by norm_num))).mpr hlog3_lt

/-- Concrete intended-domain witness for the supercritical `ν = 3` regime: `M = expScaleSeq (1/3)`
satisfies `M(n) → ∞`, `M(n) = exp(O(n))`, and `n / log M(n) → 3 ∈ (2 / log 3, ∞) \ {2, 4}`. -/
theorem exists_supercritical_witness_three :
    ∃ (M : ℕ → ℕ) (κ : ℝ), (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ) ∧
      2 / Real.log 3 < κ ∧ κ ≠ 2 ∧ κ ≠ 4 := by
  have hα : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨expScaleSeq (1 / 3), 3, one_le_expScaleSeq _, tendsto_expScaleSeq_atTop hα,
    exists_exp_bound_expScaleSeq hα, by simpa using tendsto_div_log_expScaleSeq hα, ?_,
    by norm_num, by norm_num⟩
  have h1 := one_lt_log_three
  have hlt2 : 2 / Real.log (3 : ℝ) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

/-- Concrete intended-domain witness for the supercritical `ν = 4` regime: `M = expScaleSeq (1/8)`
satisfies `M(n) → ∞`, `M(n) = exp(O(n))`, and
`n / log M(n) → 8 ∈ (2 / criticalEta 4, ∞) \ {2 (4 - 1)}`. -/
theorem exists_supercritical_witness_four :
    ∃ (M : ℕ → ℕ) (κ : ℝ), (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ) ∧
      2 / criticalEta 4 < κ ∧ κ ≠ 2 * ((4 : ℝ) - 1) := by
  have hα : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨expScaleSeq (1 / 8), 8, one_le_expScaleSeq _, tendsto_expScaleSeq_atTop hα,
    exists_exp_bound_expScaleSeq hα, by simpa using tendsto_div_log_expScaleSeq hα, ?_,
    by norm_num⟩
  have hlt6 := two_div_criticalEta_lt_two_mul_sub_one (by decide : 4 ≤ 4)
  push_cast at hlt6; linarith

/-- Concrete intended-domain witness for the second-moment supercritical regime (`ν = 3`):
`M = expScaleSeq (1/20)` satisfies `M(n) → ∞`, `M(n) = exp(O(n))`, and
`n / log M(n) → 20 > secondMomentThreshold 3`. -/
theorem exists_secondMoment_witness_three :
    ∃ (M : ℕ → ℕ) (κ : ℝ), (∀ n, 1 ≤ M n) ∧ Tendsto M atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (M n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ) ∧
      secondMomentThreshold 3 < κ := by
  have hα : (0 : ℝ) < 1 / 20 := by norm_num
  refine ⟨expScaleSeq (1 / 20), 20, one_le_expScaleSeq _, tendsto_expScaleSeq_atTop hα,
    exists_exp_bound_expScaleSeq hα, by simpa using tendsto_div_log_expScaleSeq hα, ?_⟩
  have hle18 := secondMomentThreshold_le_sub_one_mul_sq (by decide : 3 ≤ 3)
  push_cast at hle18; linarith

end Papers.arxiv_2210_00656
