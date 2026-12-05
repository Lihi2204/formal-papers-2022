module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Treanungkur Mal, "On Some Applications to
   the Newton--Raphson Method", arXiv:2211.07433 (v2), https://arxiv.org/abs/2211.07433.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07433.ConvergenceAndError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2211.07433v2`)

Provides unconditional concrete non-degenerate non-vacuity witnesses for all main results of
Treanungkur Mal, *On Some Applications to the Newton--Raphson Method* (`arXiv:2211.07433v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using the strictly
convex cubic polynomial

$$f(x) = x^3 + 10x^2 + 40x \quad \text{on } [0, 1]$$

with non-constant second derivative $f''(x) = 6x + 20 \in [20, 26]$, minimum derivative
$c = f'(0) = 40$, initial decrement $h_0 = 51 / 63 = 17 / 21$, and relative initial decrement
$\rho = 17 / 21$.

## Main definitions and results

- `Papers.«arxiv-2211.07433».cubicWitnessFun`,
  `Papers.«arxiv-2211.07433».cubicWitnessFun_def`,
  `Papers.«arxiv-2211.07433».cubicWitnessFun_apply`: the cubic witness function
  `x ↦ x ^ 3 + 10 * x ^ 2 + 40 * x`.
- `Papers.«arxiv-2211.07433».cubicWitnessFun_zero`,
  `Papers.«arxiv-2211.07433».cubicWitnessFun_one`,
  `Papers.«arxiv-2211.07433».derivWithin_cubicWitnessFun`,
  `Papers.«arxiv-2211.07433».iteratedDerivWithin_two_cubicWitnessFun`,
  `Papers.«arxiv-2211.07433».integral_cubicWitnessFun`: boundary values, within-interval
  derivatives, and exact integral on `[0, 1]`.
- `Papers.«arxiv-2211.07433».cubicWitnessFun_in_C2NewtonClass`:
  `C2NewtonClass cubicWitnessFun 0 1 20 26`.
- `Papers.«arxiv-2211.07433».minDeriv_cubicWitnessFun`,
  `Papers.«arxiv-2211.07433».isLeast_minDeriv_cubicWitnessFun`,
  `Papers.«arxiv-2211.07433».newtonDecrement_cubicWitnessFun_zero`,
  `Papers.«arxiv-2211.07433».initDecrementRatio_cubicWitnessFun`: exact values `c = 40`,
  `h₀ = 17 / 21`, and `ρ = 17 / 21`.
- `Papers.«arxiv-2211.07433».cubicWitnessFun_small_init_condition`,
  `Papers.«arxiv-2211.07433».cubicWitnessFun_comparison_condition`: verification of the
  smallness and comparison hypotheses of Theorem 5.1 and Corollary 5.2.
- `Papers.«arxiv-2211.07433».witness_all_main_theorems`: joint unconditional non-vacuity witness
  instantiating Lemma 2.1, Proposition 2.2, Proposition 3.1, Proposition 3.2, Corollary 3.3,
  Theorem 4.1, Corollary 4.2, Proposition 4.3, Theorem 5.1, and Corollary 5.2.

## References

- Treanungkur Mal, *On Some Applications to the Newton--Raphson Method*, `arXiv:2211.07433v2`,
  Sections 2–5 (`newton.tex`).
-/

public section

namespace Papers.arxiv_2211_07433

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### 1. Cubic Witness Function and Derivatives -/

section CubicWitness

/-- Concrete strictly convex witness function `f(x) = x ^ 3 + 10 * x ^ 2 + 40 * x` on `[0, 1]`
with non-constant second derivative `f''(x) = 6 * x + 20 ∈ [20, 26]`. -/
def cubicWitnessFun (x : ℝ) : ℝ :=
  x ^ 3 + 10 * x ^ 2 + 40 * x

/-- Unapplied definitional unfolding of `cubicWitnessFun`. -/
theorem cubicWitnessFun_def :
    cubicWitnessFun = fun x : ℝ ↦ x ^ 3 + 10 * x ^ 2 + 40 * x := by
  funext x
  rw [cubicWitnessFun]

/-- Applied evaluation rule for `cubicWitnessFun`. -/
@[simp]
theorem cubicWitnessFun_apply (x : ℝ) :
    cubicWitnessFun x = x ^ 3 + 10 * x ^ 2 + 40 * x := by
  rw [cubicWitnessFun_def]

/-- Left-endpoint root value `cubicWitnessFun 0 = 0`. -/
theorem cubicWitnessFun_zero :
    cubicWitnessFun 0 = 0 := by
  simp

/-- Right-endpoint value `cubicWitnessFun 1 = 51`. -/
theorem cubicWitnessFun_one :
    cubicWitnessFun 1 = 51 := by
  simp
  norm_num

private lemma hasDerivAt_cubicWitnessFun (x : ℝ) :
    HasDerivAt cubicWitnessFun (3 * x ^ 2 + 20 * x + 40) x := by
  rw [cubicWitnessFun_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    convert hasDerivAt_pow 3 x using 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 10 * t ^ 2) (20 * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (10 : ℝ) using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ 40 * t) 40 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (40 : ℝ)
  exact (h1.add h2).add h3

/-- First derivative within `[0, 1]`:
`derivWithin cubicWitnessFun (Icc 0 1) x = 3 * x ^ 2 + 20 * x + 40`. -/
theorem derivWithin_cubicWitnessFun {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin cubicWitnessFun (Icc 0 1) x = 3 * x ^ 2 + 20 * x + 40 :=
  (hasDerivAt_cubicWitnessFun x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)

/-- Second derivative within `[0, 1]`:
`iteratedDerivWithin 2 cubicWitnessFun (Icc 0 1) x = 6 * x + 20`. -/
theorem iteratedDerivWithin_two_cubicWitnessFun {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin 2 cubicWitnessFun (Icc 0 1) x = 6 * x + 20 := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 + 20 * t + 40) (6 * x + 20) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ 20 * t) 20 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (20 : ℝ)
    exact (h1.add h2).add_const (40 : ℝ)
  have hdw :
      HasDerivWithinAt (derivWithin cubicWitnessFun (Icc 0 1)) (6 * x + 20) (Icc 0 1) x :=
    hd1.hasDerivWithinAt.congr (fun y hy ↦ derivWithin_cubicWitnessFun hy)
      (derivWithin_cubicWitnessFun hx)
  exact hdw.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)

/-- Exact integral `∫ x in (0 : ℝ)..1, cubicWitnessFun x = 283 / 12`. -/
theorem integral_cubicWitnessFun :
    (∫ x in (0 : ℝ)..1, cubicWitnessFun x) = 283 / 12 := by
  have hderiv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4 + (10 / 3 : ℝ) * t ^ 3 + 20 * t ^ 2)
        (cubicWitnessFun x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4) (x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (1 / 4 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (10 / 3 : ℝ) * t ^ 3) (10 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (10 / 3 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ 20 * t ^ 2) (40 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (20 : ℝ) using 1
      ring
    rw [cubicWitnessFun_apply]
    exact (h1.add h2).add h3
  have hcont : ContinuousOn cubicWitnessFun [[(0 : ℝ), 1]] :=
    fun x _ ↦ (hasDerivAt_cubicWitnessFun x).continuousAt.continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

end CubicWitness

/-! ### 2. `C2NewtonClass` Membership and Section 5 Constants -/

section Parameters

/-- `cubicWitnessFun` belongs to `C2NewtonClass cubicWitnessFun 0 1 20 26`. -/
theorem cubicWitnessFun_in_C2NewtonClass :
    C2NewtonClass cubicWitnessFun 0 1 20 26 := by
  refine ⟨by norm_num, by norm_num, ?_, cubicWitnessFun_zero, ?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact fun x _ ↦ (hasDerivAt_cubicWitnessFun x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_cubicWitnessFun x).deriv]
      have hx0 : 0 < x := hx.1
      positivity
  · rw [cubicWitnessFun_def]
    exact (((contDiff_id.pow 3).add (contDiff_const.mul (contDiff_id.pow 2))).add
      (contDiff_const.mul contDiff_id)).contDiffOn
  · rw [derivWithin_cubicWitnessFun (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))]
    norm_num
  · intro x hx
    rw [iteratedDerivWithin_two_cubicWitnessFun hx]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The minimum of `derivWithin cubicWitnessFun (Icc 0 1)` on `[0, 1]` equals `40`. -/
theorem minDeriv_cubicWitnessFun :
    minDeriv cubicWitnessFun 0 1 = 40 := by
  rw [minDeriv_eq_derivWithin_left cubicWitnessFun_in_C2NewtonClass,
    derivWithin_cubicWitnessFun (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))]
  norm_num

/-- `40` is the attained least value of `derivWithin cubicWitnessFun (Icc 0 1)` on `[0, 1]`. -/
theorem isLeast_minDeriv_cubicWitnessFun :
    IsLeast (derivWithin cubicWitnessFun (Icc 0 1) '' Icc 0 1) 40 := by
  simpa only [minDeriv_cubicWitnessFun] using isLeast_minDeriv cubicWitnessFun_in_C2NewtonClass

/-- Exact initial Newton decrement `h₀ = 17 / 21` for `cubicWitnessFun` on `[0, 1]`. -/
theorem newtonDecrement_cubicWitnessFun_zero :
    newtonDecrement cubicWitnessFun 0 1 0 = 17 / 21 := by
  rw [newtonDecrement_eq_div, newtonIter_zero, cubicWitnessFun_one,
    derivWithin_cubicWitnessFun (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))]
  norm_num

/-- Exact relative initial decrement `ρ = 17 / 21` for `cubicWitnessFun` on `[0, 1]`. -/
theorem initDecrementRatio_cubicWitnessFun :
    initDecrementRatio cubicWitnessFun 0 1 = 17 / 21 := by
  rw [initDecrementRatio_def, newtonDecrement_cubicWitnessFun_zero]
  norm_num

/-- The small initial decrement condition `M * h₀ / (2 * c) < 1` holds for `cubicWitnessFun`
on `[0, 1]` (`221 / 840 < 1`). -/
theorem cubicWitnessFun_small_init_condition :
    26 * newtonDecrement cubicWitnessFun 0 1 0 / (2 * 40) < 1 := by
  rw [newtonDecrement_cubicWitnessFun_zero]
  norm_num

/-- The comparison hypothesis `(M / m) * (ρ ^ 3 / (1 - (M * (b - a) * ρ / (2 * c)) ^ 3)) < 1`
of Corollary 5.2 holds for `cubicWitnessFun` on `[0, 1]`. -/
theorem cubicWitnessFun_comparison_condition :
    (26 / 20 : ℝ) * (initDecrementRatio cubicWitnessFun 0 1 ^ 3 /
      (1 - (26 * (1 - 0) * initDecrementRatio cubicWitnessFun 0 1 / (2 * 40)) ^ 3)) < 1 := by
  rw [initDecrementRatio_cubicWitnessFun]
  norm_num

end Parameters

/-! ### 3. Joint Unconditional Non-Vacuity Witness -/

section JointWitness

/-- Unconditional joint non-vacuity witness instantiating Lemma 2.1, Proposition 2.2,
Proposition 3.1, Proposition 3.2, Corollary 3.3, Theorem 4.1, Corollary 4.2, Proposition 4.3,
Theorem 5.1, and Corollary 5.2 on `cubicWitnessFun` over `[0, 1]` (`m = 20`, `M = 26`, `c = 40`). -/
theorem witness_all_main_theorems :
    (∀ n : ℕ, newtonIter cubicWitnessFun 0 1 n ∈ Ioc 0 1) ∧
      StrictAnti (newtonIter cubicWitnessFun 0 1) ∧
      (∀ n : ℕ, 0 < newtonError cubicWitnessFun 0 1 n) ∧
      (∀ n : ℕ, 0 < newtonDecrement cubicWitnessFun 0 1 n) ∧
      Tendsto (newtonIter cubicWitnessFun 0 1) atTop (𝓝 0) ∧
      Icc (0 : ℝ) 1 = {0} ∪
        ⋃ n : ℕ, Ioc (newtonIter cubicWitnessFun 0 1 (n + 1)) (newtonIter cubicWitnessFun 0 1 n) ∧
      Pairwise (Function.onFun Disjoint fun n ↦
        Ioc (newtonIter cubicWitnessFun 0 1 (n + 1)) (newtonIter cubicWitnessFun 0 1 n)) ∧
      ((0 : ℝ) ∉ ⋃ n : ℕ,
        Ioc (newtonIter cubicWitnessFun 0 1 (n + 1)) (newtonIter cubicWitnessFun 0 1 n)) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, ∃! n : ℕ,
        x ∈ Ioc (newtonIter cubicWitnessFun 0 1 (n + 1)) (newtonIter cubicWitnessFun 0 1 n)) ∧
      (∀ n : ℕ, ∃ ξ ∈ Ioo 0 (newtonIter cubicWitnessFun 0 1 n),
        newtonError cubicWitnessFun 0 1 (n + 1) =
          (iteratedDerivWithin 2 cubicWitnessFun (Icc 0 1) ξ /
            (2 * derivWithin cubicWitnessFun (Icc 0 1) (newtonIter cubicWitnessFun 0 1 n))) *
            newtonError cubicWitnessFun 0 1 n ^ 2) ∧
      (∀ n : ℕ, newtonError cubicWitnessFun 0 1 (n + 1) ≤
        (26 / (2 * 40)) * newtonError cubicWitnessFun 0 1 n ^ 2) ∧
      (∀ n : ℕ, newtonDecrement cubicWitnessFun 0 1 (n + 1) ≤
        (26 / (2 * 40)) * newtonDecrement cubicWitnessFun 0 1 n ^ 2) ∧
      (∀ N : ℕ, ∫ x in (0 : ℝ)..1, cubicWitnessFun x =
        newtonQuadrature cubicWitnessFun 0 1 N -
          ∑ n ∈ Finset.range N, newtonLocalError cubicWitnessFun 0 1 n +
          newtonRemainder cubicWitnessFun 0 1 N) ∧
      (∀ n : ℕ, newtonLocalError cubicWitnessFun 0 1 n =
        (1 / 2) * ∫ x in newtonIter cubicWitnessFun 0 1 (n + 1)..newtonIter cubicWitnessFun 0 1 n,
          (x - newtonIter cubicWitnessFun 0 1 (n + 1)) * (newtonIter cubicWitnessFun 0 1 n - x) *
            iteratedDerivWithin 2 cubicWitnessFun (Icc 0 1) x) ∧
      (∀ n : ℕ, (20 / 12) * newtonDecrement cubicWitnessFun 0 1 n ^ 3 ≤
          newtonLocalError cubicWitnessFun 0 1 n ∧
        newtonLocalError cubicWitnessFun 0 1 n ≤
          (26 / 12) * newtonDecrement cubicWitnessFun 0 1 n ^ 3) ∧
      (∀ n : ℕ,
        (∫ x in newtonIter cubicWitnessFun 0 1 (n + 1)..newtonIter cubicWitnessFun 0 1 n,
          cubicWitnessFun x) < newtonTrapezoid cubicWitnessFun 0 1 n) ∧
      Summable (fun n ↦ newtonDecrement cubicWitnessFun 0 1 n ^ 3) ∧
      Summable (newtonLocalError cubicWitnessFun 0 1) ∧
      Tendsto (newtonRemainder cubicWitnessFun 0 1) atTop (𝓝 0) ∧
      Tendsto (newtonQuadrature cubicWitnessFun 0 1) atTop
        (𝓝 ((∫ x in (0 : ℝ)..1, cubicWitnessFun x) + newtonLimitingError cubicWitnessFun 0 1)) ∧
      Tendsto (fun N ↦ newtonQuadrature cubicWitnessFun 0 1 N -
        ∫ x in (0 : ℝ)..1, cubicWitnessFun x)
        atTop (𝓝 (newtonLimitingError cubicWitnessFun 0 1)) ∧
      0 < newtonLimitingError cubicWitnessFun 0 1 ∧
      (∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        |newtonQuadrature cubicWitnessFun 0 1 N -
            ((∫ x in (0 : ℝ)..1, cubicWitnessFun x) + newtonLimitingError cubicWitnessFun 0 1)| ≤
          C * newtonError cubicWitnessFun 0 1 N ^ 2) ∧
      ((20 / 12 : ℝ) * (cubicWitnessFun 1 / derivWithin cubicWitnessFun (Icc 0 1) 1) ^ 3 ≤
          newtonLocalError cubicWitnessFun 0 1 0 ∧
        0 < (20 / 12 : ℝ) * (cubicWitnessFun 1 / derivWithin cubicWitnessFun (Icc 0 1) 1) ^ 3) ∧
      (newtonLimitingError cubicWitnessFun 0 1 ≤
        26 * newtonDecrement cubicWitnessFun 0 1 0 ^ 3 /
          (12 * (1 - (26 * newtonDecrement cubicWitnessFun 0 1 0 / (2 * 40)) ^ 3)) ∧
        newtonLimitingError cubicWitnessFun 0 1 ≤
          26 * (1 - 0) ^ 3 * initDecrementRatio cubicWitnessFun 0 1 ^ 3 /
            (12 * (1 - (26 * (1 - 0) * initDecrementRatio cubicWitnessFun 0 1 / (2 * 40)) ^ 3))) ∧
      ((20 / 12 : ℝ) * (1 - 0) ^ 3 ≤ uniformTrapezoidalError cubicWitnessFun 0 1 ∧
        newtonLimitingError cubicWitnessFun 0 1 < uniformTrapezoidalError cubicWitnessFun 0 1) := by
  have hf := cubicWitnessFun_in_C2NewtonClass
  have hc := isLeast_minDeriv_cubicWitnessFun
  obtain ⟨hsum_cube, hsumm_E, htend_Q, hrate⟩ := tendsto_newtonQuadrature_and_rate hf
  obtain ⟨-, -, htend_diff, hpos_lim⟩ := tendsto_newtonQuadrature_of_summable_cube hf hsum_cube
  obtain ⟨-, hbound_h0, hbound_rho⟩ :=
    newtonLimitingError_le_of_isLeast hf hc cubicWitnessFun_small_init_condition
  refine ⟨newtonIter_mem_Ioc hf, newtonIter_strictAnti hf, newtonError_pos hf,
    newtonDecrement_pos hf, tendsto_newtonIter hf,
    Icc_eq_singleton_union_iUnion_newtonIter hf, pairwise_disjoint_newtonIter_Ioc hf,
    left_notMem_iUnion_newtonIter_Ioc hf, fun x hx ↦ existsUnique_newtonIter_Ioc_of_mem_Ioc hf hx,
    newtonError_succ_eq hf, newtonError_succ_le_of_isLeast hf hc,
    newtonDecrement_succ_le_of_isLeast hf hc, exact_quadrature_decomposition hf,
    newtonLocalError_eq_peano hf, newtonLocalError_bounds hf, integral_lt_newtonTrapezoid hf,
    hsum_cube, hsumm_E, tendsto_newtonRemainder hf, htend_Q, htend_diff, hpos_lim, hrate,
    newtonLocalError_zero_ge hf, ⟨hbound_h0, hbound_rho⟩, uniformTrapezoidalError_ge hf,
    newtonLimitingError_lt_uniformTrapezoidalError_of_isLeast hf hc
      cubicWitnessFun_small_init_condition cubicWitnessFun_comparison_condition⟩

end JointWitness

end Papers.arxiv_2211_07433
