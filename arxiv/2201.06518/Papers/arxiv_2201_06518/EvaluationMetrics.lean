module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Papers.arxiv_2201_06518.StructuredInterpolation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# MORscore, Band-Limited Error Metrics, and Petrov–Galerkin Projection Variants

Normalized order-and-error coordinates and trapezoidal `MORscore` aggregation, band-limited
continuous and presampled discrete relative `𝓛_∞` transfer-function errors in the Euclidean `L²`
spectral norm, greedy interpolation vanishing at maximal-error frequencies, analytical derivative
cutoffs for quadratic dynamic stiffness and acoustic forcing factors, the six complex/real two-
and one-sided Petrov–Galerkin projection variants with conjugate-pair Hermite interpolation at
`± i ω` and collocated collapse, and a concrete `Fin 2` witness under standard Lean axioms.

## Main declarations

* `morOrderNorm`, `morErrorNorm`, `morScoreGrid`, `morScoreUniform`,
  `morScoreUniform_eq_trapezoidal_integral`, `morScoreGrid_nonneg`, `morScoreGrid_le_one`,
  `morScoreGrid_le_of_err_le`.
* `bandLinfNorm`, `bandRelLinfError`, `sampledBandMax`, `sampledBandRelError`,
  `exists_mem_Icc_eq_bandLinfNorm`, `norm_le_bandLinfNorm`, `bandLinfNorm_add_le`,
  `bandLinfNorm_sub_triangle`, `sampledBandMax_le_bandLinfNorm`, `exists_mem_eq_sampledBandMax`,
  `norm_sub_imag_eq_zero_of_eq`, `greedy_shift_strict_decrease`.
* `iteratedDeriv_quadPoly_eq_zero_of_ge_three`, `iteratedDeriv_caseADynStiff_eq_zero_of_ge_three`,
  `iteratedDeriv_caseBDynStiff_eq_zero_of_ge_three`,
  `iteratedDeriv_quadForcing_eq_zero_of_ge_three`.
* `projTSImag`, `projTSReal`, `projOSImagInput`, `projOSRealInput`, `projOSImagOutput`,
  `projOSRealOutput`, `realifyCols_col_card`, `even_realifyCols_col_card`,
  `projTSReal_real_eq_sotfTransfer`, `projOSRealInput_real_eq_sotfTransfer`,
  `projOSRealOutput_real_eq_sotfTransfer`, `projTSReal_iteratedDeriv_eq_conjPair`,
  `projTSImag_self_eq_osImag`, `projTSReal_self_eq_osReal`, `evaluation_metrics_witness_fin_two`.

## Source correspondence

Formalizes Section 4.1 (`sections/numerics.tex`, lines 42–203) and analytical claims in Sections
4.2–4.5 (including lines 451–467 and `sections/vibro.tex`, line 69) of Q. Aumann and S. W. R.
Werner, *Structured model order reduction for vibro-acoustic problems using interpolation and
balancing methods* (`arXiv:2201.06518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06518

open Matrix

/-! ### 1. MORscore Normalizations and Trapezoidal Area Aggregation -/

section MORscore

/-- Normalized reduced-order coordinate `r / r_max`. -/
noncomputable def morOrderNorm (r_max r : ℕ) : ℝ := (r : ℝ) / (r_max : ℝ)
/-- Definitional expansion of `morOrderNorm`. -/
theorem morOrderNorm_def (r_max r : ℕ) : morOrderNorm r_max r = (r : ℝ) / (r_max : ℝ) := by rfl
/-- Zero reduced order maps to `0` under `morOrderNorm`. -/
@[simp, grind =] theorem morOrderNorm_zero (r_max : ℕ) : morOrderNorm r_max 0 = 0 := by
  simp [morOrderNorm_def]
/-- For positive `r_max`, `morOrderNorm r_max r_max = 1`. -/
theorem morOrderNorm_self {r_max : ℕ} (hpos : 0 < r_max) : morOrderNorm r_max r_max = 1 := by
  rw [morOrderNorm_def, div_self (Nat.cast_ne_zero.mpr hpos.ne')]
/-- For `0 < r_max` and `r ≤ r_max`, `morOrderNorm r_max r` lies in `[0, 1]`. -/
theorem morOrderNorm_mem_Icc {r_max r : ℕ} (hpos : 0 < r_max) (hle : r ≤ r_max) :
    morOrderNorm r_max r ∈ Set.Icc (0 : ℝ) 1 := by
  have hrmax : (0 : ℝ) < r_max := Nat.cast_pos.mpr hpos; rw [morOrderNorm_def, Set.mem_Icc]
  exact ⟨div_nonneg (Nat.cast_nonneg r) hrmax.le, (div_le_one hrmax).mpr (Nat.cast_le.mpr hle)⟩
/-- Monotonicity of `morOrderNorm r_max` with respect to reduced order `r`. -/
theorem morOrderNorm_mono (r_max : ℕ) : Monotone (morOrderNorm r_max) := fun _ _ hle ↦ by
  rw [morOrderNorm_def, morOrderNorm_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg r_max)
/-- Strict monotonicity of `morOrderNorm r_max` when `0 < r_max`. -/
theorem morOrderNorm_strictMono {r_max : ℕ} (hpos : 0 < r_max) :
    StrictMono (morOrderNorm r_max) := fun _ _ hlt ↦ by
  rw [morOrderNorm_def, morOrderNorm_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr hpos)

/-- Logarithmic relative-error normalization `log₁₀(err) / ⌊log₁₀(tol)⌋` used in `MORscore`. -/
noncomputable def morErrorNorm (tol err : ℝ) : ℝ := Real.logb 10 err / (⌊Real.logb 10 tol⌋ : ℝ)
/-- Definitional expansion of `morErrorNorm`. -/
theorem morErrorNorm_def (tol err : ℝ) :
    morErrorNorm tol err = Real.logb 10 err / (⌊Real.logb 10 tol⌋ : ℝ) := by rfl
/-- Unit relative error `err = 1` normalizes to `0`. -/
@[simp, grind =] theorem morErrorNorm_one (tol : ℝ) : morErrorNorm tol 1 = 0 := by
  simp [morErrorNorm_def]
/-- For tolerance `tol ∈ (0, 1)`, the integer floor `⌊log₁₀(tol)⌋` is strictly negative. -/
theorem floor_logb_ten_neg {tol : ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1) :
    (⌊Real.logb 10 tol⌋ : ℝ) < 0 :=
  (Int.floor_le (Real.logb 10 tol)).trans_lt (Real.logb_neg (by norm_num) htol₀ htol₁)

/-- Nonnegativity of `morErrorNorm tol err` for `tol ∈ (0, 1)` and `err ∈ (0, 1]`. -/
theorem morErrorNorm_nonneg {tol err : ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1)
    (herr₀ : 0 < err) (herr₁ : err ≤ 1) : 0 ≤ morErrorNorm tol err := by
  rw [morErrorNorm_def]; refine div_nonneg_of_nonpos ?_ (floor_logb_ten_neg htol₀ htol₁).le
  rcases herr₁.lt_or_eq with hlt | rfl
  · exact (Real.logb_neg (by norm_num) herr₀ hlt).le
  · simp

/-- Upper bound `morErrorNorm tol err ≤ 1` when `tol ∈ (0, 1)` and `10 ^ ⌊log₁₀(tol)⌋ ≤ err`. -/
theorem morErrorNorm_le_one {tol err : ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1)
    (herr_low : (10 : ℝ) ^ (⌊Real.logb 10 tol⌋ : ℤ) ≤ err) : morErrorNorm tol err ≤ 1 := by
  set m : ℤ := ⌊Real.logb 10 tol⌋
  have hz : (0 : ℝ) < (10 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hge : (m : ℝ) ≤ Real.logb 10 err := by
    rw [← Real.logb_rpow (b := 10) (x := m) (by norm_num) (by norm_num), Real.rpow_intCast]
    rcases herr_low.lt_or_eq with hlt | rfl
    · exact (Real.strictMonoOn_logb (by norm_num) hz (hz.trans_le herr_low) hlt).le
    · exact le_rfl
  rwa [morErrorNorm_def, div_le_iff_of_neg (floor_logb_ten_neg htol₀ htol₁), one_mul]

/-- Strict antitonicity of `morErrorNorm tol` on `(0, ∞)` when `tol ∈ (0, 1)`. -/
theorem morErrorNorm_strictAntiOn {tol : ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1) :
    StrictAntiOn (morErrorNorm tol) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [morErrorNorm_def, morErrorNorm_def, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (Real.strictMonoOn_logb (by norm_num) hx hy hxy)
    (inv_lt_zero.mpr (floor_logb_ten_neg htol₀ htol₁))

/-- Composite trapezoidal `MORscore` over a reduced-order grid `r_grid : Fin (N + 1) → ℕ`. -/
noncomputable def morScoreGrid {N : ℕ} (r_max : ℕ) (tol : ℝ) (r_grid : Fin (N + 1) → ℕ)
    (err : Fin (N + 1) → ℝ) : ℝ := ∑ k : Fin N,
  ((morOrderNorm r_max (r_grid k.succ) - morOrderNorm r_max (r_grid k.castSucc)) / 2) *
    (morErrorNorm tol (err k.castSucc) + morErrorNorm tol (err k.succ))
/-- Definitional expansion of `morScoreGrid`. -/
theorem morScoreGrid_def {N : ℕ} (r_max : ℕ) (tol : ℝ) (r_grid : Fin (N + 1) → ℕ)
    (err : Fin (N + 1) → ℝ) : morScoreGrid r_max tol r_grid err = ∑ k : Fin N,
      ((morOrderNorm r_max (r_grid k.succ) - morOrderNorm r_max (r_grid k.castSucc)) / 2) *
        (morErrorNorm tol (err k.castSucc) + morErrorNorm tol (err k.succ)) := by rfl

/-- Uniform unit-step `MORscore` across all reduced orders `0, 1, …, r_max`. -/
noncomputable def morScoreUniform (r_max : ℕ) (tol : ℝ) (err : ℕ → ℝ) : ℝ :=
  morScoreGrid r_max tol (fun k : Fin (r_max + 1) ↦ k.1) (fun k ↦ err k.1)
/-- Definitional expansion of `morScoreUniform`. -/
theorem morScoreUniform_def (r_max : ℕ) (tol : ℝ) (err : ℕ → ℝ) : morScoreUniform r_max tol err =
    morScoreGrid r_max tol (fun k : Fin (r_max + 1) ↦ k.1) (fun k ↦ err k.1) := by rfl

/-- Equivalence between `morScoreUniform` and Mathlib's composite `trapezoidal_integral` on
`[0, 1]` with `r_max` subintervals applied to `x ↦ morErrorNorm tol (err ⌊x * r_max⌋₊)`. -/
theorem morScoreUniform_eq_trapezoidal_integral (r_max : ℕ) (tol : ℝ) (err : ℕ → ℝ) :
    morScoreUniform r_max tol err =
      trapezoidal_integral (fun x : ℝ ↦ morErrorNorm tol (err ⌊x * r_max⌋₊)) r_max 0 1 := by
  rcases Nat.eq_zero_or_pos r_max with rfl | hpos
  · simp [morScoreUniform_def, morScoreGrid_def, trapezoidal_integral]
  · set f : ℝ → ℝ := fun x ↦ morErrorNorm tol (err ⌊x * r_max⌋₊)
    have hne : (r_max : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have h1 : (0 : ℝ) + (r_max : ℝ) * (1 / (r_max : ℝ)) = 1 := by
      rw [zero_add, mul_one_div_cancel hne]
    rw [← h1, ← sum_trapezoidal_integral_adjacent_intervals hpos,
      morScoreUniform_def, morScoreGrid_def]; simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ ((morOrderNorm r_max (m + 1) -
      morOrderNorm r_max m) / 2) * (morErrorNorm tol (err m) + morErrorNorm tol (err (m + 1))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnode (m : ℕ) :
        f ((0 : ℝ) + (m : ℝ) * (1 / (r_max : ℝ))) = morErrorNorm tol (err m) := by
      simp only [f, zero_add]
      rw [show (m : ℝ) * (1 / (r_max : ℝ)) * (r_max : ℝ) = (m : ℝ) by field_simp [hne],
        Nat.floor_natCast]
    have hstep : (0 : ℝ) + ((i : ℝ) + 1) * (1 / (r_max : ℝ)) - ((0 : ℝ) + (i : ℝ) *
        (1 / (r_max : ℝ))) = morOrderNorm r_max (i + 1) - morOrderNorm r_max i := by
      rw [morOrderNorm_def, morOrderNorm_def, Nat.cast_add, Nat.cast_one]; ring
    rw [trapezoidal_integral_one, hstep, show (0 : ℝ) + ((i : ℝ) + 1) * (1 / (r_max : ℝ)) =
      (0 : ℝ) + ((i + 1 : ℕ) : ℝ) * (1 / (r_max : ℝ)) by rw [Nat.cast_add, Nat.cast_one],
      hnode i, hnode (i + 1)]

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (g : Fin (N + 1) → ℝ) :
    (∑ k : Fin N, (g k.succ - g k.castSucc)) = g (Fin.last N) - g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.succ_last]
    rw [ih (fun j ↦ g j.castSucc), Fin.castSucc_zero]; ring

/-- Nonnegativity of `morScoreGrid` when `tol ∈ (0, 1)`, `r_grid` is monotone, and
`err k ∈ (0, 1]`. -/
theorem morScoreGrid_nonneg {N r_max : ℕ} {tol : ℝ} {r_grid : Fin (N + 1) → ℕ}
    {err : Fin (N + 1) → ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1) (hmono : Monotone r_grid)
    (herr : ∀ k, 0 < err k ∧ err k ≤ 1) : 0 ≤ morScoreGrid r_max tol r_grid err := by
  rw [morScoreGrid_def]; refine Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (div_nonneg (sub_nonneg.mpr (morOrderNorm_mono r_max (hmono (Fin.castSucc_le_succ k))))
      (by norm_num))
    (add_nonneg (morErrorNorm_nonneg htol₀ htol₁ (herr k.castSucc).1 (herr k.castSucc).2)
      (morErrorNorm_nonneg htol₀ htol₁ (herr k.succ).1 (herr k.succ).2))

/-- Unit upper bound `morScoreGrid r_max tol r_grid err ≤ 1` when `0 < r_max`, `tol ∈ (0, 1)`,
`r_grid` spans `0` to `r_max` monotonically, and `10 ^ ⌊log₁₀(tol)⌋ ≤ err k` for all `k`. -/
theorem morScoreGrid_le_one {N r_max : ℕ} {tol : ℝ} {r_grid : Fin (N + 1) → ℕ}
    {err : Fin (N + 1) → ℝ} (hrmax : 0 < r_max) (htol₀ : 0 < tol) (htol₁ : tol < 1)
    (hgrid₀ : r_grid 0 = 0) (hgrid_last : r_grid (Fin.last N) = r_max) (hmono : Monotone r_grid)
    (herr_low : ∀ k, (10 : ℝ) ^ (⌊Real.logb 10 tol⌋ : ℤ) ≤ err k) :
    morScoreGrid r_max tol r_grid err ≤ 1 := by
  rw [morScoreGrid_def]
  refine (Finset.sum_le_sum (g := fun k : Fin N ↦ morOrderNorm r_max (r_grid k.succ) -
      morOrderNorm r_max (r_grid k.castSucc)) fun k _ ↦ ?_).trans ?_
  · have hΔ : 0 ≤ morOrderNorm r_max (r_grid k.succ) - morOrderNorm r_max (r_grid k.castSucc) :=
      sub_nonneg.mpr (morOrderNorm_mono r_max (hmono (Fin.castSucc_le_succ k)))
    have hsum : morErrorNorm tol (err k.castSucc) + morErrorNorm tol (err k.succ) ≤ 2 := by
      linarith [morErrorNorm_le_one htol₀ htol₁ (herr_low k.castSucc),
        morErrorNorm_le_one htol₀ htol₁ (herr_low k.succ)]
    linarith [mul_le_mul_of_nonneg_left hsum (div_nonneg hΔ (by norm_num : (0 : ℝ) ≤ 2))]
  · rw [sum_fin_succ_sub_castSucc (fun j ↦ morOrderNorm r_max (r_grid j)),
      hgrid_last, hgrid₀, morOrderNorm_self hrmax, morOrderNorm_zero, sub_zero]

/-- **Error-improvement monotonicity of `morScoreGrid`**: uniformly smaller positive relative
errors `err₁ k ≤ err₂ k` yield a larger or equal `MORscore`. -/
theorem morScoreGrid_le_of_err_le {N r_max : ℕ} {tol : ℝ} {r_grid : Fin (N + 1) → ℕ}
    {err₁ err₂ : Fin (N + 1) → ℝ} (htol₀ : 0 < tol) (htol₁ : tol < 1) (hmono : Monotone r_grid)
    (herr : ∀ k, 0 < err₁ k ∧ err₁ k ≤ err₂ k) :
    morScoreGrid r_max tol r_grid err₂ ≤ morScoreGrid r_max tol r_grid err₁ := by
  rw [morScoreGrid_def, morScoreGrid_def]
  have hanti := (morErrorNorm_strictAntiOn htol₀ htol₁).antitoneOn
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (add_le_add
    (hanti (herr k.castSucc).1 ((herr k.castSucc).1.trans_le (herr k.castSucc).2)
      (herr k.castSucc).2)
    (hanti (herr k.succ).1 ((herr k.succ).1.trans_le (herr k.succ).2) (herr k.succ).2))
    (div_nonneg (sub_nonneg.mpr (morOrderNorm_mono r_max (hmono (Fin.castSucc_le_succ k))))
      (by norm_num))

end MORscore

/-! ### 2. Band-Limited Continuous vs Sampled Relative `𝓛_∞` Error and Greedy Interpolation -/

section BandLinf
open scoped Matrix.Norms.L2Operator

/-- Band-limited continuous `𝓛_∞` norm `sup_{ω ∈ [ω_min, ω_max]} ‖H(ω i)‖₂` in the `L²` norm. -/
noncomputable def bandLinfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H : ℂ → Matrix p m ℂ) (ω_min ω_max : ℝ) : ℝ :=
  sSup ((fun ω : ℝ ↦ ‖H ((ω : ℂ) * Complex.I)‖) '' Set.Icc ω_min ω_max)
/-- Definitional expansion of `bandLinfNorm`. -/
theorem bandLinfNorm_def {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H : ℂ → Matrix p m ℂ) (ω_min ω_max : ℝ) : bandLinfNorm H ω_min ω_max =
      sSup ((fun ω : ℝ ↦ ‖H ((ω : ℂ) * Complex.I)‖) '' Set.Icc ω_min ω_max) := by rfl
/-- Band-limited continuous relative `𝓛_∞` approximation error on `[ω_min, ω_max]`. -/
noncomputable def bandRelLinfError {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H H_r : ℂ → Matrix p m ℂ) (ω_min ω_max : ℝ) : ℝ :=
  bandLinfNorm (H - H_r) ω_min ω_max / bandLinfNorm H ω_min ω_max
/-- Definitional expansion of `bandRelLinfError`. -/
theorem bandRelLinfError_def {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H H_r : ℂ → Matrix p m ℂ) (ω_min ω_max : ℝ) : bandRelLinfError H H_r ω_min ω_max =
      bandLinfNorm (H - H_r) ω_min ω_max / bandLinfNorm H ω_min ω_max := by rfl
/-- Zero self-error simplification for `bandRelLinfError`. -/
@[simp, grind =] theorem bandRelLinfError_self {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (H : ℂ → Matrix p m ℂ) (ω_min ω_max : ℝ) :
    bandRelLinfError H H ω_min ω_max = 0 := by
  rw [bandRelLinfError_def, sub_self, bandLinfNorm_def]
  rcases (Set.Icc ω_min ω_max).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp [Set.Nonempty.image_const hne]
/-- Discrete presampled band maximum `max_{ω ∈ S} ‖H(ω i)‖₂` on a nonempty finite grid `S`. -/
noncomputable def sampledBandMax {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  S.sup' hS (fun ω ↦ ‖H ((ω : ℂ) * Complex.I)‖)
/-- Definitional expansion of `sampledBandMax`. -/
theorem sampledBandMax_def {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) :
    sampledBandMax H S hS = S.sup' hS (fun ω ↦ ‖H ((ω : ℂ) * Complex.I)‖) := by rfl
/-- Discrete presampled relative `𝓛_∞` error on a nonempty finite frequency grid `S`. -/
noncomputable def sampledBandRelError {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H H_r : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  sampledBandMax (H - H_r) S hS / sampledBandMax H S hS
/-- Definitional expansion of `sampledBandRelError`. -/
theorem sampledBandRelError_def {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H H_r : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) : sampledBandRelError H H_r S hS =
      sampledBandMax (H - H_r) S hS / sampledBandMax H S hS := by rfl
/-- Zero self-error simplification for `sampledBandRelError`. -/
@[simp, grind =] theorem sampledBandRelError_self {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (H : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) :
    sampledBandRelError H H S hS = 0 := by simp [sampledBandRelError_def, sampledBandMax_def]

/-- Pointwise upper bound `‖H(ω i)‖₂ ≤ bandLinfNorm H ω_min ω_max` on `[ω_min, ω_max]`. -/
theorem norm_le_bandLinfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H : ℂ → Matrix p m ℂ} {ω_min ω_max ω : ℝ}
    (hcont : ContinuousOn (fun t : ℝ ↦ H ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max))
    (hω_mem : ω ∈ Set.Icc ω_min ω_max) :
    ‖H ((ω : ℂ) * Complex.I)‖ ≤ bandLinfNorm H ω_min ω_max :=
  have hc := continuous_norm.comp_continuousOn hcont
  le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove (Set.mem_image_of_mem _ hω_mem)

/-- Attainment of `bandLinfNorm H ω_min ω_max` on `[ω_min, ω_max]` when `ω_min ≤ ω_max`. -/
theorem exists_mem_Icc_eq_bandLinfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H : ℂ → Matrix p m ℂ} {ω_min ω_max : ℝ} (hω : ω_min ≤ ω_max)
    (hcont : ContinuousOn (fun t : ℝ ↦ H ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max)) :
    ∃ ω_star ∈ Set.Icc ω_min ω_max,
      ‖H ((ω_star : ℂ) * Complex.I)‖ = bandLinfNorm H ω_min ω_max := by
  obtain ⟨ω_star, hmem, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hω)
    (continuous_norm.comp_continuousOn hcont)
  refine ⟨ω_star, hmem, le_antisymm (norm_le_bandLinfNorm hcont hmem) ?_⟩
  rw [bandLinfNorm_def]; refine csSup_le ((Set.nonempty_Icc.mpr hω).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; exact isMaxOn_iff.mp hmax t ht

/-- Subadditivity of `bandLinfNorm` on `[ω_min, ω_max]` for continuous frequency responses. -/
theorem bandLinfNorm_add_le {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H₁ H₂ : ℂ → Matrix p m ℂ} {ω_min ω_max : ℝ} (hω : ω_min ≤ ω_max)
    (hcont₁ : ContinuousOn (fun t : ℝ ↦ H₁ ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max))
    (hcont₂ : ContinuousOn (fun t : ℝ ↦ H₂ ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max)) :
    bandLinfNorm (H₁ + H₂) ω_min ω_max ≤
      bandLinfNorm H₁ ω_min ω_max + bandLinfNorm H₂ ω_min ω_max := by
  rw [bandLinfNorm_def]; refine csSup_le ((Set.nonempty_Icc.mpr hω).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; exact (norm_add_le _ _).trans
    (add_le_add (norm_le_bandLinfNorm hcont₁ ht) (norm_le_bandLinfNorm hcont₂ ht))

/-- Triangle inequality for `bandLinfNorm` differences on `[ω_min, ω_max]`. -/
theorem bandLinfNorm_sub_triangle {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H₁ H₂ H₃ : ℂ → Matrix p m ℂ) {ω_min ω_max : ℝ} (hω : ω_min ≤ ω_max)
    (hcont₁₂ : ContinuousOn (fun t : ℝ ↦ (H₁ - H₂) ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max))
    (hcont₂₃ : ContinuousOn (fun t : ℝ ↦ (H₂ - H₃) ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max)) :
    bandLinfNorm (H₁ - H₃) ω_min ω_max ≤
      bandLinfNorm (H₁ - H₂) ω_min ω_max + bandLinfNorm (H₂ - H₃) ω_min ω_max := by
  rw [show H₁ - H₃ = (H₁ - H₂) + (H₂ - H₃) by abel]; exact bandLinfNorm_add_le hω hcont₁₂ hcont₂₃

/-- **Discrete-vs-continuous lower bound**: for `S ⊆ [ω_min, ω_max]`,
`sampledBandMax H S hS ≤ bandLinfNorm H ω_min ω_max`. -/
theorem sampledBandMax_le_bandLinfNorm {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H : ℂ → Matrix p m ℂ} {ω_min ω_max : ℝ} {S : Finset ℝ} (hS : S.Nonempty)
    (hsub : (S : Set ℝ) ⊆ Set.Icc ω_min ω_max)
    (hcont : ContinuousOn (fun t : ℝ ↦ H ((t : ℂ) * Complex.I)) (Set.Icc ω_min ω_max)) :
    sampledBandMax H S hS ≤ bandLinfNorm H ω_min ω_max := by
  rw [sampledBandMax_def, Finset.sup'_le_iff]
  exact fun _ hωS ↦ norm_le_bandLinfNorm hcont (hsub hωS)

/-- Existence of a discrete maximizer `ω_* ∈ S` attaining `sampledBandMax H S hS`. -/
theorem exists_mem_eq_sampledBandMax {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (H : ℂ → Matrix p m ℂ) (S : Finset ℝ) (hS : S.Nonempty) :
    ∃ ω_star ∈ S, ‖H ((ω_star : ℂ) * Complex.I)‖ = sampledBandMax H S hS := by
  rw [sampledBandMax_def]
  obtain ⟨ω_star, hmem, heq⟩ := Finset.exists_mem_eq_sup' hS (fun ω ↦ ‖H ((ω : ℂ) * Complex.I)‖)
  exact ⟨ω_star, hmem, heq.symm⟩

/-- Order-`0` interpolation at `σ_* = ω_* i` forces `‖(H - H_next)(ω_* i)‖₂ = 0`. -/
theorem norm_sub_imag_eq_zero_of_eq {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H H_next : ℂ → Matrix p m ℂ} {ω_star : ℝ}
    (hinterp : H ((ω_star : ℂ) * Complex.I) = H_next ((ω_star : ℂ) * Complex.I)) :
    ‖(H - H_next) ((ω_star : ℂ) * Complex.I)‖ = 0 := by simp [Pi.sub_apply, hinterp]

/-- **Greedy `L_∞` shift vanishing and strict local error reduction** at maximizer `ω_*`. -/
theorem greedy_shift_strict_decrease {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    {H H_r H_next : ℂ → Matrix p m ℂ} {S : Finset ℝ} {hS : S.Nonempty} {ω_star : ℝ}
    (hpos : 0 < sampledBandMax (H - H_r) S hS)
    (hmax : ‖(H - H_r) ((ω_star : ℂ) * Complex.I)‖ = sampledBandMax (H - H_r) S hS)
    (hinterp : H ((ω_star : ℂ) * Complex.I) = H_next ((ω_star : ℂ) * Complex.I)) :
    ‖(H - H_next) ((ω_star : ℂ) * Complex.I)‖ = 0 ∧
      ‖(H - H_next) ((ω_star : ℂ) * Complex.I)‖ < ‖(H - H_r) ((ω_star : ℂ) * Complex.I)‖ :=
  have hzero := norm_sub_imag_eq_zero_of_eq hinterp; ⟨hzero, by linarith⟩

end BandLinf

/-! ### 3. Presampling Analytical Derivative Cutoff (`sp`) -/

section PresamplingCutoff
open scoped Matrix Matrix.Norms.Operator

private lemma iteratedDeriv_scalar_quad_eq_zero_of_ge_three (a₂ a₁ a₀ σ : ℂ) {m : ℕ}
    (hm : 3 ≤ m) : iteratedDeriv m (fun s : ℂ ↦ s ^ 2 * a₂ + s * a₁ + a₀) σ = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hd1 : deriv (fun s : ℂ ↦ s ^ 2 * a₂ + s * a₁ + a₀) = fun s : ℂ ↦ 2 * s * a₂ + a₁ :=
    funext fun s ↦ by
      have h : HasDerivAt (fun w : ℂ ↦ w ^ 2 * a₂ + w * a₁ + a₀)
          ((2 * s ^ 1) * a₂ + 1 * a₁ + 0) s :=
        (((hasDerivAt_pow 2 s).mul_const a₂).add ((hasDerivAt_id s).mul_const a₁)).add
          (hasDerivAt_const s a₀)
      rw [h.deriv]; ring
  have hd2 : deriv (fun s : ℂ ↦ 2 * s * a₂ + a₁) = fun _ : ℂ ↦ 2 * a₂ := funext fun s ↦ by
    have h : HasDerivAt (fun w : ℂ ↦ 2 * w * a₂ + a₁) (((2 * 1) * a₂) + 0) s :=
      (((hasDerivAt_id s).const_mul 2).mul_const a₂).add (hasDerivAt_const s a₁)
    rw [h.deriv]; ring
  rw [show d + 3 = d + 1 + 1 + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2,
    iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (2 * a₂ : ℂ)) = fun _ : ℂ ↦ 0 from
      funext fun s ↦ deriv_const s (2 * a₂)]
  rcases d with _ | d <;> simp

/-- Every complex derivative of order `m ≥ 3` of `s ↦ (s ^ 2) • A₂ + s • A₁ + A₀` vanishes. -/
theorem iteratedDeriv_quadPoly_eq_zero_of_ge_three {p q : Type*} [Fintype p] [Fintype q]
    (A₂ A₁ A₀ : Matrix p q ℂ) (σ : ℂ) {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv m (fun s : ℂ ↦ (s ^ 2) • A₂ + s • A₁ + A₀) σ = 0 := by
  have hP_an : AnalyticAt ℂ (fun s : ℂ ↦ (s ^ 2) • A₂ + s • A₁ + A₀) σ := by
    rw [analyticAt_iff_apply]; intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  ext i j; rw [iteratedDeriv_apply hP_an.contDiffAt i j]
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using
    iteratedDeriv_scalar_quad_eq_zero_of_ge_three (A₂ i j) (A₁ i j) (A₀ i j) σ hm

/-- **Case A dynamic stiffness derivative cutoff** for `m ≥ 3`. -/
theorem iteratedDeriv_caseADynStiff_eq_zero_of_ge_three {n : Type*} [Fintype n]
    (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (σ : ℂ) {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv m (caseADynStiff d₁ d₂ M K) σ = 0 := by
  rw [show caseADynStiff d₁ d₂ M K = fun s ↦ (s ^ 2) • M + s • rayleighDamping d₁ d₂ M K + K from
    funext fun s ↦ by rw [caseADynStiff_def, vibroDynStiff_def]]
  exact iteratedDeriv_quadPoly_eq_zero_of_ge_three M (rayleighDamping d₁ d₂ M K) K σ hm

/-- **Case B dynamic stiffness derivative cutoff** for `m ≥ 3`. -/
theorem iteratedDeriv_caseBDynStiff_eq_zero_of_ge_three {n : Type*} [Fintype n]
    (c : ℂ) (M C K : Matrix n n ℂ) (σ : ℂ) {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv m (caseBDynStiff c M C K) σ = 0 := by
  rw [show caseBDynStiff c M C K = fun s ↦ (s ^ 2) • ((c ^ 2)⁻¹ • M) + s • C + K from
    funext fun s ↦ by rw [caseBDynStiff_def, vibroDynStiff_def]]
  exact iteratedDeriv_quadPoly_eq_zero_of_ge_three ((c ^ 2)⁻¹ • M) C K σ hm

/-- **Quadratic/linear acoustic forcing derivative cutoff** for `F(s) = s^2 • F₂ + s • F₁ + F₀`
and `m ≥ 3`. -/
theorem iteratedDeriv_quadForcing_eq_zero_of_ge_three {n k : Type*} [Fintype n] [Fintype k]
    (F₂ F₁ F₀ : Matrix n k ℂ) (σ : ℂ) {m : ℕ} (hm : 3 ≤ m) :
    iteratedDeriv m (fun s : ℂ ↦ (s ^ 2) • F₂ + s • F₁ + F₀) σ = 0 :=
  iteratedDeriv_quadPoly_eq_zero_of_ge_three F₂ F₁ F₀ σ hm

end PresamplingCutoff

/-! ### 4. Six Petrov–Galerkin Projection Variants and Conjugate-Pair Realification -/

section ProjectionVariants
open scoped Matrix Matrix.Norms.Operator ComplexConjugate

/-- Two-sided Petrov–Galerkin reduced transfer function with complex bases (`tsimag`). -/
noncomputable def projTSImag {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ := vibroRedTransfer M C K F G V W s
/-- Definitional expansion of `projTSImag`. -/
theorem projTSImag_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : projTSImag M C K F G V W s = vibroRedTransfer M C K F G V W s := by rfl
/-- Two-sided Petrov–Galerkin reduced transfer function with realified bases (`tsreal`). -/
noncomputable def projTSReal {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ :=
  vibroRedTransfer M C K F G (V.realifyCols.map Complex.ofReal)
    (W.realifyCols.map Complex.ofReal) s
/-- Definitional expansion of `projTSReal`. -/
theorem projTSReal_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V W : Matrix n r ℂ)
    (s : ℂ) : projTSReal M C K F G V W s = vibroRedTransfer M C K F G
      (V.realifyCols.map Complex.ofReal) (W.realifyCols.map Complex.ofReal) s := by rfl
/-- Single-sided input Galerkin transfer function with complex basis `V` (`osimaginput`). -/
noncomputable def projOSImagInput {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ := vibroRedTransfer M C K F G V V s
/-- Definitional expansion of `projOSImagInput`. -/
theorem projOSImagInput_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ)
    (s : ℂ) : projOSImagInput M C K F G V s = vibroRedTransfer M C K F G V V s := by rfl
/-- Single-sided input Galerkin transfer function with realified basis (`osrealinput`). -/
noncomputable def projOSRealInput {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ :=
  vibroRedTransfer M C K F G (V.realifyCols.map Complex.ofReal)
    (V.realifyCols.map Complex.ofReal) s
/-- Definitional expansion of `projOSRealInput`. -/
theorem projOSRealInput_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ)
    (s : ℂ) : projOSRealInput M C K F G V s = vibroRedTransfer M C K F G
      (V.realifyCols.map Complex.ofReal) (V.realifyCols.map Complex.ofReal) s := by rfl
/-- Single-sided output Galerkin transfer function with complex basis `W` (`osimagoutput`). -/
noncomputable def projOSImagOutput {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ := vibroRedTransfer M C K F G W W s
/-- Definitional expansion of `projOSImagOutput`. -/
theorem projOSImagOutput_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : projOSImagOutput M C K F G W s = vibroRedTransfer M C K F G W W s := by rfl
/-- Single-sided output Galerkin transfer function with realified basis (`osrealoutput`). -/
noncomputable def projOSRealOutput {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : Matrix p m ℂ :=
  vibroRedTransfer M C K F G (W.realifyCols.map Complex.ofReal)
    (W.realifyCols.map Complex.ofReal) s
/-- Definitional expansion of `projOSRealOutput`. -/
theorem projOSRealOutput_def {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (W : Matrix n r ℂ)
    (s : ℂ) : projOSRealOutput M C K F G W s = vibroRedTransfer M C K F G
      (W.realifyCols.map Complex.ofReal) (W.realifyCols.map Complex.ofReal) s := by rfl

/-- Column cardinality `2 * Fintype.card r` of a realified projection basis indexed by `r ⊕ r`. -/
theorem realifyCols_col_card (r : Type*) [Fintype r] :
    Fintype.card (r ⊕ r) = 2 * Fintype.card r := by rw [Fintype.card_sum, two_mul]
/-- Every realified projection basis `V.realifyCols` has even reduced column dimension. -/
theorem even_realifyCols_col_card (r : Type*) [Fintype r] : Even (Fintype.card (r ⊕ r)) := by
  rw [realifyCols_col_card]; exact even_two_mul (Fintype.card r)

/-- **Realness preservation of `projTSReal`** on a real-valued second-order system. -/
theorem projTSReal_real_eq_sotfTransfer {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M_r C_r K_r : Matrix n n ℝ) (F_r : Matrix n m ℝ) (G_r : Matrix p n ℝ)
    (V W : Matrix n r ℂ) (s : ℂ) :
    projTSReal (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) (fun _ ↦ F_r.map Complex.ofReal)
        (G_r.map Complex.ofReal) V W s =
      sotfTransfer ((W.realifyColsᵀ * M_r * V.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * C_r * V.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * K_r * V.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * F_r).map Complex.ofReal)
        ((G_r * V.realifyCols).map Complex.ofReal) s := by
  rw [projTSReal_def, vibroRedTransfer_const_eq_sotfTransfer,
    realifyCols_conjTranspose_mul_map_ofReal_mul, realifyCols_conjTranspose_mul_map_ofReal_mul,
    realifyCols_conjTranspose_mul_map_ofReal_mul, realifyCols_conjTranspose_mul_map_ofReal,
    map_ofReal_mul_realifyCols]

/-- **Realness preservation of `projOSRealInput`** on a real-valued second-order system. -/
theorem projOSRealInput_real_eq_sotfTransfer {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (M_r C_r K_r : Matrix n n ℝ) (F_r : Matrix n m ℝ)
    (G_r : Matrix p n ℝ) (V : Matrix n r ℂ) (s : ℂ) :
    projOSRealInput (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) (fun _ ↦ F_r.map Complex.ofReal)
        (G_r.map Complex.ofReal) V s =
      sotfTransfer ((V.realifyColsᵀ * M_r * V.realifyCols).map Complex.ofReal)
        ((V.realifyColsᵀ * C_r * V.realifyCols).map Complex.ofReal)
        ((V.realifyColsᵀ * K_r * V.realifyCols).map Complex.ofReal)
        ((V.realifyColsᵀ * F_r).map Complex.ofReal)
        ((G_r * V.realifyCols).map Complex.ofReal) s := by
  rw [projOSRealInput_def, ← projTSReal_def, projTSReal_real_eq_sotfTransfer]

/-- **Realness preservation of `projOSRealOutput`** on a real-valued second-order system. -/
theorem projOSRealOutput_real_eq_sotfTransfer {n m p r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (M_r C_r K_r : Matrix n n ℝ) (F_r : Matrix n m ℝ)
    (G_r : Matrix p n ℝ) (W : Matrix n r ℂ) (s : ℂ) :
    projOSRealOutput (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) (fun _ ↦ F_r.map Complex.ofReal)
        (G_r.map Complex.ofReal) W s =
      sotfTransfer ((W.realifyColsᵀ * M_r * W.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * C_r * W.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * K_r * W.realifyCols).map Complex.ofReal)
        ((W.realifyColsᵀ * F_r).map Complex.ofReal)
        ((G_r * W.realifyCols).map Complex.ofReal) s := by
  rw [projOSRealOutput_def, ← projTSReal_def, projTSReal_real_eq_sotfTransfer]

private lemma vibroDynStiff_real_conjSymm {n : Type*} (M_r C_r K_r : Matrix n n ℝ) (s : ℂ) :
    vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) (star s) =
      (vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) s).map star := by ext i j; simp [vibroDynStiff_def]

/-- **Conjugate-pair Hermite interpolation at `± i ω` for `projTSReal`**: on a real-coefficient
vibro-acoustic system, right (`k`) and left (`θ`) subspace conditions at `σ = ω i` yield matching
complex derivatives up to order `k + θ + 1` at both `+ω i` and `-ω i`. -/
theorem projTSReal_iteratedDeriv_eq_conjPair {n m p r : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [Fintype r] [DecidableEq r]
    {M_r C_r K_r : Matrix n n ℝ} {F_r : Matrix n m ℝ} {G_r : Matrix p n ℝ}
    {V W : Matrix n r ℂ} {ω : ℝ} {k θ : ℕ}
    (hK_unit : IsUnit (vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal)
      (fun _ ↦ C_r.map Complex.ofReal) (fun _ ↦ K_r.map Complex.ofReal) ((ω : ℂ) * Complex.I)))
    (hred_unit : IsUnit ((W.realifyCols.map Complex.ofReal)ᴴ *
      vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) ((ω : ℂ) * Complex.I) *
      (V.realifyCols.map Complex.ofReal)))
    (hR : ∀ j ≤ k, ∀ c : m, (fun idx ↦ iteratedDeriv j
      (fun s ↦ (vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal) (fun _ ↦ C_r.map Complex.ofReal)
        (fun _ ↦ K_r.map Complex.ofReal) s)⁻¹ * F_r.map Complex.ofReal)
      ((ω : ℂ) * Complex.I) idx c) ∈ LinearMap.range V.mulVecLin)
    (hL : ∀ i ≤ θ, ∀ c : p, (fun idx ↦ ((iteratedDeriv i
      (fun s ↦ G_r.map Complex.ofReal * (vibroDynStiff (fun _ ↦ M_r.map Complex.ofReal)
        (fun _ ↦ C_r.map Complex.ofReal) (fun _ ↦ K_r.map Complex.ofReal) s)⁻¹)
      ((ω : ℂ) * Complex.I))ᴴ) idx c) ∈ LinearMap.range W.mulVecLin)
    {d : ℕ} (hd : d ≤ k + θ + 1) :
    let M := fun _ : ℂ ↦ M_r.map Complex.ofReal; let C := fun _ : ℂ ↦ C_r.map Complex.ofReal
    let K := fun _ : ℂ ↦ K_r.map Complex.ofReal; let F := fun _ : ℂ ↦ F_r.map Complex.ofReal
    let G := G_r.map Complex.ofReal
    iteratedDeriv d (vibroTransfer M C K F G) ((ω : ℂ) * Complex.I) =
        iteratedDeriv d (projTSReal M C K F G V W) ((ω : ℂ) * Complex.I) ∧
      iteratedDeriv d (vibroTransfer M C K F G) (-((ω : ℂ) * Complex.I)) =
        iteratedDeriv d (projTSReal M C K F G V W) (-((ω : ℂ) * Complex.I)) := by
  intro M C K F G
  have hH_eq := funext (vibroTransfer_def M C K F G)
  have hHr_eq : projTSReal M C K F G V W = structuredRedTransfer (fun _ ↦ G)
      (vibroDynStiff M C K) F (V.realifyCols.map Complex.ofReal)
      (W.realifyCols.map Complex.ofReal) :=
    funext fun s ↦ by rw [projTSReal_def, vibroRedTransfer_eq_structuredRedTransfer]
  have hK_an := analyticAt_vibroDynStiff (M := M) (C := C) (K := K) (σ := (ω : ℂ) * Complex.I)
    analyticAt_const analyticAt_const analyticAt_const
  have hpair := structuredTransfer_realifyCols_iteratedDeriv_eq_conjPair
    (G := fun _ ↦ G) (K := vibroDynStiff M C K) (F := F) (V := V) (W := W)
    (σ := (ω : ℂ) * Complex.I) (fun _ ↦ by ext i j; simp [G])
    (vibroDynStiff_real_conjSymm M_r C_r K_r) (fun _ ↦ by ext i j; simp [F])
    analyticAt_const hK_an analyticAt_const hK_unit (by rwa [structuredRedStiff_def]) hR hL hd
  rw [show star ((ω : ℂ) * Complex.I) = -((ω : ℂ) * Complex.I) by simp] at hpair
  rwa [hH_eq, hHr_eq]

/-- **Collocated single-output collapse (complex bases)**: when `V = W`, `projTSImag`,
`projOSImagInput`, and `projOSImagOutput` coincide. -/
theorem projTSImag_self_eq_osImag {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ) :
    projTSImag M C K F G V V = projOSImagInput M C K F G V ∧
      projOSImagInput M C K F G V = projOSImagOutput M C K F G V :=
  ⟨funext fun s ↦ by rw [projTSImag_def, projOSImagInput_def],
    funext fun s ↦ by rw [projOSImagInput_def, projOSImagOutput_def]⟩

/-- **Collocated single-output collapse (realified bases)**: when `V = W`, `projTSReal`,
`projOSRealInput`, and `projOSRealOutput` coincide. -/
theorem projTSReal_self_eq_osReal {n m p r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (V : Matrix n r ℂ) :
    projTSReal M C K F G V V = projOSRealInput M C K F G V ∧
      projOSRealInput M C K F G V = projOSRealOutput M C K F G V :=
  ⟨funext fun s ↦ by rw [projTSReal_def, projOSRealInput_def],
    funext fun s ↦ by rw [projOSRealInput_def, projOSRealOutput_def]⟩

private lemma l2_opNorm_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) = ‖A 0 0‖ := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖A‖ = ‖Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0)‖ := by
        congr 1; ext i j; fin_cases i; fin_cases j; rfl
    _ = ‖A 0 0‖ := by rw [Matrix.l2_opNorm_diagonal, pi_norm_const]

/-- **Concrete `Fin 2` evaluation-metrics and realified conjugate-pair witness**: on the regular
real Rayleigh-damped system `M_r = 1`, `K_r = diagonal ![1, 9]`, `C_r = 1`, `F_r = ![1, 1]`,
`G_r = ![1, 1]`, `projOSImagInput` onto `V₁ = ![1, 0]` has `sampledBandRelError = 1 / 10` on
`{0}`, `projTSReal` at `σ = Complex.I` achieves order-`1` Hermite interpolation at `±Complex.I`,
and the uniform `MORscore` across orders `0, 1, 2` at `tol = 1 / 100` is `1 / 2 ∈ (0, 1)`. -/
theorem evaluation_metrics_witness_fin_two :
    let M_r : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K_r : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 9]
    let F_r : Matrix (Fin 2) (Fin 1) ℝ := replicateCol (Fin 1) ![1, 1]
    let G_r : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) ![1, 1]
    let M := fun _ : ℂ ↦ M_r.map Complex.ofReal; let K := fun _ : ℂ ↦ K_r.map Complex.ofReal
    let F := fun _ : ℂ ↦ F_r.map Complex.ofReal; let G := G_r.map Complex.ofReal
    let V₁ : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) ![1, 0]
    let V : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) ![-Complex.I, (8 - Complex.I) / 65]
    let W : Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) ![Complex.I, (8 + Complex.I) / 65]
    let hS : ({(0 : ℝ)} : Finset ℝ).Nonempty := Finset.singleton_nonempty 0
    let err_curve : ℕ → ℝ := fun r ↦ if r = 0 then 1 else if r = 1 then
        sampledBandRelError (vibroTransfer M M K F G) (projOSImagInput M M K F G V₁) {0} hS
      else 1 / 100
    IsRegularVibroSystem M M K ∧ Even (Fintype.card (Fin 1 ⊕ Fin 1)) ∧
      sampledBandRelError (vibroTransfer M M K F G) (projOSImagInput M M K F G V₁) {0} hS =
        1 / 10 ∧
      SatisfiesHermiteInterp (vibroTransfer M M K F G) (projTSReal M M K F G V W)
        (fun b : Bool ↦ if b then Complex.I else -Complex.I) (fun _ ↦ 1) ∧
      morScoreUniform 2 (1 / 100) err_curve = 1 / 2 ∧
      morScoreUniform 2 (1 / 100) err_curve ∈ Set.Ioo (0 : ℝ) 1 := by
  intro M_r K_r F_r G_r M K F G V₁ V W hS err_curve
  have hstiff_eq (s : ℂ) : vibroDynStiff M M K s = diagonal ![s ^ 2 + s + 1, s ^ 2 + s + 9] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [vibroDynStiff_def, M, K, M_r, K_r]
  have hstiff0 : vibroDynStiff M M K 0 = diagonal ![(1 : ℂ), 9] := by rw [hstiff_eq 0]; norm_num
  have hunit0 : IsUnit (vibroDynStiff M M K 0) := by
    rw [hstiff0, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hinv0 : (vibroDynStiff M M K 0)⁻¹ = diagonal ![(1 : ℂ), 9⁻¹] := by
    rw [hstiff0]; refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH0 : vibroTransfer M M K F G 0 = Matrix.of fun _ _ ↦ (10 / 9 : ℂ) := by
    rw [vibroTransfer_eq_mul_inv_mul, hinv0]; ext i j; fin_cases i; fin_cases j
    simp [G, F, G_r, F_r, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hHr1_0 : projOSImagInput M M K F G V₁ 0 = Matrix.of fun _ _ ↦ (1 : ℂ) := by
    rw [projOSImagInput_def, vibroRedTransfer_eq_structuredRedTransfer, structuredRedTransfer_def]
    have hred0 : structuredRedStiff (vibroDynStiff M M K) V₁ V₁ 0 = Matrix.of fun _ _ ↦ 1 := by
      rw [structuredRedStiff_def, hstiff0]; ext i j; fin_cases i; fin_cases j
      simp [V₁, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    have hred0_inv : (structuredRedStiff (vibroDynStiff M M K) V₁ V₁ 0)⁻¹ =
        Matrix.of fun _ _ ↦ (1 : ℂ) := by
      rw [hred0]; refine inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    rw [hred0_inv]; ext i j; fin_cases i; fin_cases j
    simp [G, F, G_r, F_r, V₁, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hrel_err : sampledBandRelError (vibroTransfer M M K F G)
      (projOSImagInput M M K F G V₁) {0} hS = 1 / 10 := by
    rw [sampledBandRelError_def, sampledBandMax_def, sampledBandMax_def, Finset.sup'_singleton,
      Finset.sup'_singleton]; simp only [Complex.ofReal_zero, zero_mul, Pi.sub_apply]
    rw [l2_opNorm_fin_one, l2_opNorm_fin_one, Matrix.sub_apply, hH0, hHr1_0]
    simp only [Matrix.of_apply]
    rw [show (10 / 9 : ℂ) - 1 = ((1 / 9 : ℝ) : ℂ) by push_cast; ring,
      show (10 / 9 : ℂ) = ((10 / 9 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real]; norm_num
  have hstiffI : vibroDynStiff M M K Complex.I = diagonal ![Complex.I, 8 + Complex.I] := by
    rw [hstiff_eq Complex.I]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have h8I_ne : (8 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hunitI : IsUnit (vibroDynStiff M M K ((1 : ℝ) * Complex.I)) := by
    rw [Complex.ofReal_one, one_mul, hstiffI, isUnit_iff_isUnit_det, det_diagonal,
      Fin.prod_univ_two]; exact (mul_ne_zero Complex.I_ne_zero h8I_ne).isUnit
  have hinvI : (vibroDynStiff M M K Complex.I)⁻¹ =
      diagonal ![-Complex.I, (8 - Complex.I) / 65] := by
    rw [hstiffI]; refine inv_eq_right_inv ?_; rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i
    · change Complex.I * (-Complex.I) = 1; rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
    · change (8 + Complex.I) * ((8 - Complex.I) / 65) = 1
      rw [show (8 + Complex.I) * ((8 - Complex.I) / 65) = (64 - Complex.I ^ 2) / 65 by ring,
        Complex.I_sq]; norm_num
  have hredI_unit : IsUnit ((W.realifyCols.map Complex.ofReal)ᴴ *
      vibroDynStiff M M K ((1 : ℝ) * Complex.I) * (V.realifyCols.map Complex.ofReal)) := by
    rw [Complex.ofReal_one, one_mul, hstiffI, isUnit_iff_isUnit_det]
    set A := (W.realifyCols.map Complex.ofReal)ᴴ *
      diagonal ![Complex.I, 8 + Complex.I] * (V.realifyCols.map Complex.ofReal)
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    rw [← Matrix.det_reindex_self e A, Matrix.det_fin_two]
    have hVi (i : Fin 2) : V.realifyCols i (Sum.inl 0) = if i = 0 then 0 else 8 / 65 := by
      fin_cases i <;> simp [V]
    have hVr (i : Fin 2) : V.realifyCols i (Sum.inr 0) = if i = 0 then -1 else -1 / 65 := by
      fin_cases i <;> simp [V]
    have hWi (i : Fin 2) : W.realifyCols i (Sum.inl 0) = if i = 0 then 0 else 8 / 65 := by
      fin_cases i <;> simp [W]
    have hWr (i : Fin 2) : W.realifyCols i (Sum.inr 0) = if i = 0 then 1 else 1 / 65 := by
      fin_cases i <;> simp [W]
    have he0 : e.symm 0 = Sum.inl 0 := rfl; have he1 : e.symm 1 = Sum.inr 0 := rfl
    refine Ne.isUnit ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1, A,
      conjTranspose_map_ofReal_realifyCols, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.transpose_apply, hVi, hVr, hWi, hWr, Fin.isValue, ↓reduceIte, one_ne_zero,
      diagonal_apply_eq, diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    intro hzero; have hre := congrArg Complex.re hzero; simp at hre; norm_num at hre
  have hR (j : ℕ) (hj : j ≤ 0) (c : Fin 1) : (fun idx ↦ iteratedDeriv j
      (fun s ↦ (vibroDynStiff M M K s)⁻¹ * F s) ((1 : ℝ) * Complex.I) idx c) ∈
      LinearMap.range V.mulVecLin := by
    obtain rfl := Nat.eq_zero_of_le_zero hj; fin_cases c; refine ⟨![1], ?_⟩
    ext idx; fin_cases idx <;> simp [iteratedDeriv_zero, hinvI, F, F_r, V, mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hL (i : ℕ) (hi : i ≤ 0) (c : Fin 1) : (fun idx ↦ ((iteratedDeriv i
      (fun s ↦ G * (vibroDynStiff M M K s)⁻¹) ((1 : ℝ) * Complex.I))ᴴ) idx c) ∈
      LinearMap.range W.mulVecLin := by
    obtain rfl := Nat.eq_zero_of_le_zero hi; fin_cases c; refine ⟨![1], ?_⟩
    ext idx; fin_cases idx <;> simp [iteratedDeriv_zero, hinvI, G, G_r, W, mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hinterp : SatisfiesHermiteInterp (vibroTransfer M M K F G) (projTSReal M M K F G V W)
      (fun b : Bool ↦ if b then Complex.I else -Complex.I) (fun _ ↦ 1) := by
    rw [satisfiesHermiteInterp_iff]; intro b d hd
    have hp := projTSReal_iteratedDeriv_eq_conjPair (k := 0) (θ := 0) hunitI hredI_unit hR hL hd
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simpa only [Complex.ofReal_one, one_mul] using hp.2
    · simpa only [Complex.ofReal_one, one_mul] using hp.1
  have hlog_hund : Real.logb 10 (1 / 100 : ℝ) = -2 := by
    rw [show (1 / 100 : ℝ) = (10 : ℝ) ^ (-2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_ten : Real.logb 10 (1 / 10 : ℝ) = -1 := by
    rw [show (1 / 10 : ℝ) = (10 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hmor : morScoreUniform 2 (1 / 100) err_curve = 1 / 2 := by
    rw [morScoreUniform_def, morScoreGrid_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, Fin.val_two, err_curve, ↓reduceIte,
      one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hrel_err,
      morOrderNorm_def, morErrorNorm_def, hlog_ten, hlog_hund]; norm_num
  exact ⟨(isRegularVibroSystem_iff M M K).mpr ⟨0, hunit0⟩, even_realifyCols_col_card (Fin 1),
    hrel_err, hinterp, hmor, by rw [hmor]; constructor <;> norm_num⟩

end ProjectionVariants

end Papers.arxiv_2201_06518
