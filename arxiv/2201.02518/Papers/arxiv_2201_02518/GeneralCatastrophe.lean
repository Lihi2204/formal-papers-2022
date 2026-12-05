module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths with catastrophes", arXiv:2201.02518 (v1),
https://arxiv.org/abs/2201.02518. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2201_02518.SkewSeries

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# General Catastrophe Level Sets and Section 4 Specializations

This module formalizes Section 4 ("Conclusion") of Helmut Prodinger, *Skew Dyck paths with
catastrophes* (`arXiv:2201.02518v1`), showing that replacing `{i | 2 ≤ i}` by an arbitrary
catastrophe level set `C : Set ℕ` leaves the level formulas `f_j`, `g_j`, `h_j` in terms of `f_0`
and `r_1, r_2` unchanged, modifying only the linear equation determining `f_0`.

We then specialize the general analysis to `C = {y : ℕ | 2 ≤ y}` (recovering the Section 3 model)
and `C = ∅` (catastrophe-free skew Dyck paths, yielding `(1 - z^2 - √(1 - 6z^2 + 5z^4)) / (2z^2)`).
The explicit positive even-level specialization `{i : ℕ | 2 ≤ i ∧ Even i}` is carried out in
`EvenCatastrophe`.

## Main declarations

- `Papers.arxiv_2201_02518.skewGenFSeries`, `Papers.arxiv_2201_02518.skewGenGSeries`,
  `Papers.arxiv_2201_02518.skewGenHSeries`, `Papers.arxiv_2201_02518.skewGenExcursionSeries`,
  `Papers.arxiv_2201_02518.skewGenOpenSeries`: generating series for arbitrary `C : Set ℕ`.
- `Papers.arxiv_2201_02518.skewGenFSeries_eq`,
  `Papers.arxiv_2201_02518.skewGenGSeries_eq_closed`,
  `Papers.arxiv_2201_02518.skewGenHSeries_eq_closed`,
  `Papers.arxiv_2201_02518.coe_skewGenFSeries_eq`,
  `Papers.arxiv_2201_02518.coe_skewGenGSeries_eq`,
  `Papers.arxiv_2201_02518.coe_skewGenHSeries_eq`: invariance of all level formulas across
  arbitrary `C : Set ℕ`.
- `Papers.arxiv_2201_02518.skewGenFSeries_zero_linear_eq`,
  `Papers.arxiv_2201_02518.skewGenFSeries_zero_eq_inv_linear`: general linear equation for
  `f_0^C` and its unique unit-inverse solution.
- `Papers.arxiv_2201_02518.skewGenExcursionSeries_empty_closedForm`,
  `Papers.arxiv_2201_02518.coe_skewGenExcursionSeries_empty_closedForm`: closed-form generating
  function for catastrophe-free skew Dyck paths (`C = ∅`).

## Source correspondence

Source file: `main.tex` (`arXiv:2201.02518v1`):

- Section 4 (lines 644–647): general catastrophe level-set reduction (`skewGenFSeries_eq`,
  `skewGenGSeries_eq_closed`, `skewGenHSeries_eq_closed`, `skewGenFSeries_zero_linear_eq`) and
  the `{2 ≤ y}` and `∅` specializations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02518

noncomputable section

open Finset
open PowerSeries (X coeff constantCoeff)
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Generalized Generating Series and Level Recursions for Arbitrary `C : Set ℕ` -/

/-- Generalized top-layer generating series `f_j^C(z)` for catastrophe level set `C : Set ℕ`. -/
def skewGenFSeries (C : Set ℕ) (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGenFCount C n j : ℚ)

/-- Unfolding identity for `skewGenFSeries`. -/
theorem skewGenFSeries_def (C : Set ℕ) (j : ℕ) :
    skewGenFSeries C j = PowerSeries.mk fun n ↦ (skewGenFCount C n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGenFSeries (C : Set ℕ) (n j : ℕ) :
    coeff n (skewGenFSeries C j) = (skewGenFCount C n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGenFSeries (C : Set ℕ) (j : ℕ) :
    constantCoeff (skewGenFSeries C j) = if j = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGenFSeries, skewGenFCount_zero]
  split_ifs <;> simp

/-- Generalized middle-layer generating series `g_j^C(z)` for catastrophe level set `C : Set ℕ`. -/
def skewGenGSeries (C : Set ℕ) (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGenGCount C n j : ℚ)

/-- Unfolding identity for `skewGenGSeries`. -/
theorem skewGenGSeries_def (C : Set ℕ) (j : ℕ) :
    skewGenGSeries C j = PowerSeries.mk fun n ↦ (skewGenGCount C n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGenGSeries (C : Set ℕ) (n j : ℕ) :
    coeff n (skewGenGSeries C j) = (skewGenGCount C n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGenGSeries (C : Set ℕ) (j : ℕ) :
    constantCoeff (skewGenGSeries C j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGenGSeries, skewGenGCount_zero,
    Nat.cast_zero]

/-- Generalized bottom-layer generating series `h_j^C(z)` for catastrophe level set `C : Set ℕ`. -/
def skewGenHSeries (C : Set ℕ) (j : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGenHCount C n j : ℚ)

/-- Unfolding identity for `skewGenHSeries`. -/
theorem skewGenHSeries_def (C : Set ℕ) (j : ℕ) :
    skewGenHSeries C j = PowerSeries.mk fun n ↦ (skewGenHCount C n j : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGenHSeries (C : Set ℕ) (n j : ℕ) :
    coeff n (skewGenHSeries C j) = (skewGenHCount C n j : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGenHSeries (C : Set ℕ) (j : ℕ) :
    constantCoeff (skewGenHSeries C j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGenHSeries, skewGenHCount_zero,
    Nat.cast_zero]

/-- Generalized excursion generating series for catastrophe level set `C : Set ℕ`. -/
def skewGenExcursionSeries (C : Set ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGenExcursionCount C n : ℚ)

/-- Unfolding identity for `skewGenExcursionSeries`. -/
theorem skewGenExcursionSeries_def (C : Set ℕ) :
    skewGenExcursionSeries C = PowerSeries.mk fun n ↦ (skewGenExcursionCount C n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGenExcursionSeries (C : Set ℕ) (n : ℕ) :
    coeff n (skewGenExcursionSeries C) = (skewGenExcursionCount C n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGenExcursionSeries (C : Set ℕ) :
    constantCoeff (skewGenExcursionSeries C) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGenExcursionSeries,
    skewGenExcursionCount_eq]
  simp

/-- Partition of generalized excursions into the three layers at height `0`:
`f_0^C + g_0^C + h_0^C`. -/
theorem skewGenExcursionSeries_eq (C : Set ℕ) :
    skewGenExcursionSeries C =
      skewGenFSeries C 0 + skewGenGSeries C 0 + skewGenHSeries C 0 := by
  ext n; simp [skewGenExcursionCount_eq]

/-- Generalized open-ended generating series for catastrophe level set `C : Set ℕ`. -/
def skewGenOpenSeries (C : Set ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (skewGenOpenCount C n : ℚ)

/-- Unfolding identity for `skewGenOpenSeries`. -/
theorem skewGenOpenSeries_def (C : Set ℕ) :
    skewGenOpenSeries C = PowerSeries.mk fun n ↦ (skewGenOpenCount C n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_skewGenOpenSeries (C : Set ℕ) (n : ℕ) :
    coeff n (skewGenOpenSeries C) = (skewGenOpenCount C n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_skewGenOpenSeries (C : Set ℕ) :
    constantCoeff (skewGenOpenSeries C) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewGenOpenSeries,
    skewGenOpenCount_eq_sum]
  simp

section GenSummability

private theorem summable_gen_mk_of_eq_zero_of_lt (c : ℕ → ℕ → ℕ)
    (hc : ∀ n j : ℕ, n < j → c n j = 0) :
    Summable (fun j : ℕ ↦ PowerSeries.mk fun n ↦ (c n j : ℚ)) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [hc n j (Nat.lt_of_succ_le hj)]

private theorem coeff_tsum_gen_mk_of_eq_zero_of_lt (c : ℕ → ℕ → ℕ)
    (hc : ∀ n j : ℕ, n < j → c n j = 0) (n : ℕ) :
    coeff n (∑' j : ℕ, PowerSeries.mk fun m ↦ (c m j : ℚ)) =
      ∑ j ∈ Finset.range (n + 1), (c n j : ℚ) := by
  have hsum := (summable_gen_mk_of_eq_zero_of_lt c hc).hasSum
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  have hn : HasSum (fun j : ℕ ↦ coeff n (PowerSeries.mk fun m ↦ (c m j : ℚ)))
      (∑ j ∈ Finset.range (n + 1), (c n j : ℚ)) := by
    have hsum_fin : HasSum (fun j : ℕ ↦ (c n j : ℚ))
        (∑ j ∈ Finset.range (n + 1), (c n j : ℚ)) := by
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [hc n j (Nat.lt_of_succ_le hj), Nat.cast_zero]
    simpa only [PowerSeries.coeff_mk] using hsum_fin
  exact (hsum n).unique hn

private theorem summable_indicator_of_coeff_zero (C : Set ℕ) (g : ℕ → ℚ⟦X⟧)
    (hg : ∀ n j : ℕ, n < j → coeff n (g j) = 0) :
    Summable (fun j : ℕ ↦ C.indicator g j) := by
  classical
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  by_cases hjC : j ∈ C
  · rw [Set.indicator_of_mem hjC, hg n j (Nat.lt_of_succ_le hj)]
  · rw [Set.indicator_of_notMem hjC, map_zero]

/-- Coefficient extraction for indicator sums `∑' j, C.indicator g j` when `coeff n (g j) = 0` for
`n < j`. -/
theorem skewGen_coeff_tsum_indicator (C : Set ℕ) (g : ℕ → ℚ⟦X⟧)
    (hg : ∀ n j : ℕ, n < j → coeff n (g j) = 0) (n : ℕ) :
    coeff n (∑' j : ℕ, C.indicator g j) =
      ∑ j ∈ Finset.range (n + 1), coeff n (C.indicator g j) := by
  classical
  have hsum := (summable_indicator_of_coeff_zero C g hg).hasSum
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hsum
  have hn : HasSum (fun j : ℕ ↦ coeff n (C.indicator g j))
      (∑ j ∈ Finset.range (n + 1), coeff n (C.indicator g j)) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    by_cases hjC : j ∈ C
    · rw [Set.indicator_of_mem hjC, hg n j (Nat.lt_of_succ_le hj)]
    · rw [Set.indicator_of_notMem hjC, map_zero]
  exact (hsum n).unique hn

/-- Cancellation of a formal power-series factor with nonzero constant coefficient in `ℚ⟦X⟧`. -/
theorem skewPowerSeries_eq_of_mul_unit_eq {a b u : ℚ⟦X⟧} (hu : constantCoeff u ≠ 0)
    (h : a * u = b * u) : a = b := by
  have hm := congrArg (· * u⁻¹) h
  simpa only [mul_assoc, PowerSeries.mul_inv_cancel u hu, mul_one] using hm

end GenSummability

/-- Summability of `j ↦ skewGenFSeries C j` in `ℚ⟦X⟧`. -/
theorem summable_skewGenFSeries (C : Set ℕ) : Summable (skewGenFSeries C) :=
  summable_gen_mk_of_eq_zero_of_lt (skewGenFCount C) fun _ _ h ↦ skewGenFCount_eq_zero_of_lt h

/-- Summability of `j ↦ skewGenGSeries C j` in `ℚ⟦X⟧`. -/
theorem summable_skewGenGSeries (C : Set ℕ) : Summable (skewGenGSeries C) :=
  summable_gen_mk_of_eq_zero_of_lt (skewGenGCount C) fun _ _ h ↦ skewGenGCount_eq_zero_of_lt h

/-- Summability of `j ↦ skewGenHSeries C j` in `ℚ⟦X⟧`. -/
theorem summable_skewGenHSeries (C : Set ℕ) : Summable (skewGenHSeries C) :=
  summable_gen_mk_of_eq_zero_of_lt (skewGenHCount C) fun _ _ h ↦ skewGenHCount_eq_zero_of_lt h

/-- Open-ended series for arbitrary `C` as `∑_{j ≥ 0} (f_j^C + g_j^C + h_j^C)`. -/
theorem skewGenOpenSeries_eq_tsum (C : Set ℕ) :
    skewGenOpenSeries C =
      (∑' j : ℕ, skewGenFSeries C j) + (∑' j : ℕ, skewGenGSeries C j) +
        (∑' j : ℕ, skewGenHSeries C j) := by
  ext n
  simp only [map_add, coeff_skewGenOpenSeries, skewGenOpenCount_eq_sum, skewGenFSeries_def,
    skewGenGSeries_def, skewGenHSeries_def]
  rw [coeff_tsum_gen_mk_of_eq_zero_of_lt (skewGenFCount C)
    (fun _ _ h ↦ skewGenFCount_eq_zero_of_lt h) n]
  rw [coeff_tsum_gen_mk_of_eq_zero_of_lt (skewGenGCount C)
    (fun _ _ h ↦ skewGenGCount_eq_zero_of_lt h) n]
  rw [coeff_tsum_gen_mk_of_eq_zero_of_lt (skewGenHCount C)
    (fun _ _ h ↦ skewGenHCount_eq_zero_of_lt h) n]
  simp only [Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]

/-- Generalized generating-function recursion at level `0` for arbitrary `C : Set ℕ`:
only catastrophe heights `i ∈ C` contribute to the jump term back to `(.upLayer, 0)`. -/
theorem skewGenFSeries_zero_eq (C : Set ℕ) :
    skewGenFSeries C 0 =
      1 + X * ∑' i : ℕ,
        C.indicator (fun i ↦ skewGenFSeries C i + skewGenGSeries C i + skewGenHSeries C i) i := by
  classical
  let g : ℕ → ℚ⟦X⟧ := fun i ↦ skewGenFSeries C i + skewGenGSeries C i + skewGenHSeries C i
  have hg : ∀ n i : ℕ, n < i → coeff n (g i) = 0 := fun n i h ↦ by
    simp [g, skewGenFCount_eq_zero_of_lt h, skewGenGCount_eq_zero_of_lt h,
      skewGenHCount_eq_zero_of_lt h]
  ext (_ | n)
  · simp
  · simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_skewGenFSeries, skewGenFCount_succ_zero]
    rw [skewGen_coeff_tsum_indicator C g hg n, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ C
    · simp [g, Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]

/-- Generalized recursion at `(.upLayer, i + 1)`: `f_{i + 1}^C = z f_i^C + z g_i^C`. -/
theorem skewGenFSeries_succ_eq (C : Set ℕ) (i : ℕ) :
    skewGenFSeries C (i + 1) = X * skewGenFSeries C i + X * skewGenGSeries C i := by
  ext (_ | n); · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewGenFCount_succ_succ]

/-- Generalized recursion at `(.downBlackLayer, i)`:
`g_i^C = z f_{i + 1}^C + z g_{i + 1}^C + z h_{i + 1}^C`. -/
theorem skewGenGSeries_eq (C : Set ℕ) (i : ℕ) :
    skewGenGSeries C i =
      X * skewGenFSeries C (i + 1) + X * skewGenGSeries C (i + 1) +
        X * skewGenHSeries C (i + 1) := by
  ext (_ | n); · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewGenGCount_succ]

/-- Generalized recursion at `(.downRedLayer, i)`: `h_i^C = z h_{i + 1}^C + z g_{i + 1}^C`. -/
theorem skewGenHSeries_eq (C : Set ℕ) (i : ℕ) :
    skewGenHSeries C i = X * skewGenHSeries C (i + 1) + X * skewGenGSeries C (i + 1) := by
  ext (_ | n); · simp
  · simp [PowerSeries.coeff_succ_X_mul, skewGenHCount_succ]

/-! ### 2. Bivariate Kernel Cancellation and Invariance of `f_j`, `g_j`, `h_j` -/

private def genBivariateF (C : Set ℕ) : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewGenFSeries C (i + 1)

private def genBivariateG (C : Set ℕ) : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewGenGSeries C i

private def genBivariateH (C : Set ℕ) : (ℚ⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun i ↦ skewGenHSeries C i

private theorem genBivariateF_eq (C : Set ℕ) :
    genBivariateF C =
      PowerSeries.C (X * skewGenFSeries C 0) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * genBivariateF C +
        PowerSeries.C (X : ℚ⟦X⟧) * genBivariateG C := by
  refine PowerSeries.ext fun i ↦ ?_
  cases i with
  | zero =>
    simp only [genBivariateF, genBivariateG, map_add, PowerSeries.coeff_C, ↓reduceIte,
      PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, mul_zero, add_zero, PowerSeries.coeff_mk]
    exact skewGenFSeries_succ_eq C 0
  | succ i =>
    simp only [genBivariateF, genBivariateG, map_add, PowerSeries.coeff_C, Nat.succ_ne_zero,
      ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk]
    exact skewGenFSeries_succ_eq C (i + 1)

private theorem genBivariateG_eq (C : Set ℕ) :
    PowerSeries.X * genBivariateG C =
      PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * genBivariateF C +
        PowerSeries.C (X : ℚ⟦X⟧) * (genBivariateG C - PowerSeries.C (skewGenGSeries C 0)) +
        PowerSeries.C (X : ℚ⟦X⟧) * (genBivariateH C - PowerSeries.C (skewGenHSeries C 0)) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    simp only [map_add, map_sub, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_mul, mul_zero, zero_add]
    simp [genBivariateG, genBivariateH]
  | succ i =>
    simp only [genBivariateF, genBivariateG, genBivariateH, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk, map_add, map_sub, PowerSeries.coeff_C_mul, mul_assoc,
      PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    exact skewGenGSeries_eq C i

private theorem genBivariateH_eq (C : Set ℕ) :
    PowerSeries.X * genBivariateH C =
      PowerSeries.C (X : ℚ⟦X⟧) * (genBivariateG C - PowerSeries.C (skewGenGSeries C 0)) +
        PowerSeries.C (X : ℚ⟦X⟧) * (genBivariateH C - PowerSeries.C (skewGenHSeries C 0)) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero =>
    simp only [map_add, map_sub, map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_mul]
    simp [genBivariateG, genBivariateH]
  | succ i =>
    simp only [genBivariateG, genBivariateH, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      sub_zero]
    rw [skewGenHSeries_eq C i, add_comm]

private theorem genBivariateH_eq_sub (C : Set ℕ) :
    genBivariateH C = genBivariateG C - PowerSeries.C (X : ℚ⟦X⟧) * genBivariateF C := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ⟦X⟧))
  linear_combination genBivariateH_eq C - genBivariateG_eq C

private theorem genBivariateF_kernel_eq (C : Set ℕ) :
    (-PowerSeries.C (X ^ 2 : ℚ⟦X⟧) * PowerSeries.X + PowerSeries.C (2 * X - X ^ 3) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X ^ 2 - PowerSeries.X) * genBivariateF C =
      PowerSeries.C (2 * X ^ 2 * skewGenFSeries C 0 + 2 * X ^ 2 * skewGenGSeries C 0 -
        X ^ 3 * skewGenFSeries C 1) - PowerSeries.C (X * skewGenFSeries C 0) * PowerSeries.X := by
  have hCG : PowerSeries.C (X : ℚ⟦X⟧) * genBivariateG C =
      -(PowerSeries.C (X * skewGenFSeries C 0) +
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X * genBivariateF C - genBivariateF C) := by
    linear_combination -(genBivariateF_eq C)
  have hG := congrArg (PowerSeries.C (X : ℚ⟦X⟧) * ·) (genBivariateG_eq C)
  have hH := genBivariateH_eq_sub C
  have hh0_sub : skewGenHSeries C 0 = skewGenGSeries C 0 - X * skewGenFSeries C 1 := by
    have hc := congrArg (PowerSeries.coeff 0) hH
    simpa only [genBivariateF, genBivariateG, genBivariateH, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk] using hc
  have hh0 : (PowerSeries.C (skewGenHSeries C 0) : (ℚ⟦X⟧)⟦X⟧) =
      PowerSeries.C (skewGenGSeries C 0) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.C (skewGenFSeries C 1) := by
    rw [hh0_sub, map_sub, map_mul]
  have hC2 : (PowerSeries.C (X ^ 2 : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) = PowerSeries.C (X : ℚ⟦X⟧) ^ 2 :=
    map_pow _ _ _
  have hC3 : (PowerSeries.C (X ^ 3 : ℚ⟦X⟧) : (ℚ⟦X⟧)⟦X⟧) = PowerSeries.C (X : ℚ⟦X⟧) ^ 3 :=
    map_pow _ _ _
  have hC2f0 : PowerSeries.C (X ^ 2 * skewGenFSeries C 0) =
      PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.C (X * skewGenFSeries C 0) := by
    rw [← map_mul]; congr 1; ring
  have hC2g0 : PowerSeries.C (X ^ 2 * skewGenGSeries C 0) =
      PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * PowerSeries.C (skewGenGSeries C 0) := by
    rw [← map_pow, ← map_mul]
  have hC3f1 : PowerSeries.C (X ^ 3 * skewGenFSeries C 1) =
      PowerSeries.C (X : ℚ⟦X⟧) ^ 3 * PowerSeries.C (skewGenFSeries C 1) := by
    rw [← map_pow, ← map_mul]
  have hClin : PowerSeries.C (2 * X - X ^ 3) =
      2 * PowerSeries.C (X : ℚ⟦X⟧) - PowerSeries.C (X ^ 3 : ℚ⟦X⟧) := by
    rw [map_sub, map_mul, map_ofNat]
  have hCrhs : PowerSeries.C (2 * X ^ 2 * skewGenFSeries C 0 + 2 * X ^ 2 * skewGenGSeries C 0 -
        X ^ 3 * skewGenFSeries C 1) =
      2 * PowerSeries.C (X ^ 2 * skewGenFSeries C 0) +
        2 * PowerSeries.C (X ^ 2 * skewGenGSeries C 0) -
        PowerSeries.C (X ^ 3 * skewGenFSeries C 1) := by
    simp only [map_sub, map_add, map_mul, map_ofNat]; ring
  rw [hClin, hCrhs, hC2, hC3, hC2f0, hC2g0, hC3f1]
  linear_combination
    PowerSeries.X * hCG - hG - 2 * PowerSeries.C (X : ℚ⟦X⟧) * hCG -
      PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * hH + PowerSeries.C (X : ℚ⟦X⟧) ^ 2 * hh0

private theorem eq_C_of_C_sub_X_mul_eq {r a b : ℚ⟦X⟧} (hr : constantCoeff r = 0)
    {H : (ℚ⟦X⟧)⟦X⟧}
    (hH : (PowerSeries.C r - PowerSeries.X) * H =
      PowerSeries.C a - PowerSeries.C b * PowerSeries.X) :
    H = PowerSeries.C b ∧ a = r * b := by
  have hrec (k : ℕ) : PowerSeries.coeff (k + 1) H = r * PowerSeries.coeff (k + 2) H := by
    have hk := congrArg (PowerSeries.coeff (k + 2)) hH
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero, sub_self, sub_eq_zero] at hk
    exact hk.symm
  have hpow (k m : ℕ) :
      PowerSeries.coeff (k + 1) H = r ^ m * PowerSeries.coeff (k + 1 + m) H := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [hrec k, ih (k + 1), pow_succ', mul_assoc]
      exact congrArg (fun d ↦ r * (r ^ m * PowerSeries.coeff d H)) (by omega)
  have hzero (k : ℕ) : PowerSeries.coeff (k + 1) H = 0 := by
    ext n
    have hdvd : X ^ (n + 1) ∣ PowerSeries.coeff (k + 1) H := by
      rw [hpow k (n + 1)]
      exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hr) (n + 1)).mul_right _
    simpa using PowerSeries.X_pow_dvd_iff.mp hdvd n (Nat.lt_succ_self n)
  have hH_eq : H = PowerSeries.C (PowerSeries.coeff 0 H) := by
    ext (_ | k); · simp
    · simp [hzero k]
  have hc1 := congrArg (PowerSeries.coeff 1) hH
  rw [hH_eq] at hc1
  simp only [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_C, one_ne_zero, ↓reduceIte, mul_zero, zero_sub, PowerSeries.coeff_X,
    mul_one, neg_inj] at hc1
  have hc0 := congrArg PowerSeries.constantCoeff hH
  rw [hH_eq, hc1] at hc0
  simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    mul_zero, sub_zero] at hc0
  exact ⟨hH_eq.trans (congrArg PowerSeries.C hc1), hc0.symm⟩

private theorem genBivariateF_eq_mul_inv (C : Set ℕ) :
    (1 - PowerSeries.C skewInvRoot1Series * PowerSeries.X) * genBivariateF C =
      PowerSeries.C (skewGenFSeries C 0 * skewInvRoot1Series) := by
  have hker := genBivariateF_kernel_eq C
  rw [bivariate_skewKernel_factor] at hker
  have hassoc : (PowerSeries.C skewRoot2Series - PowerSeries.X) *
      ((PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) -
        PowerSeries.C (X : ℚ⟦X⟧) * PowerSeries.X) * genBivariateF C) =
      PowerSeries.C (2 * X ^ 2 * skewGenFSeries C 0 + 2 * X ^ 2 * skewGenGSeries C 0 -
        X ^ 3 * skewGenFSeries C 1) - PowerSeries.C (X * skewGenFSeries C 0) * PowerSeries.X := by
    linear_combination hker
  have hred := (eq_C_of_C_sub_X_mul_eq constantCoeff_skewRoot2Series hassoc).1
  have h := congrArg (PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * ·) hred
  have h1 : (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * (1 + X ^ 2 - X * skewRoot2Series) = 1 :=
    PowerSeries.inv_mul_cancel _ constantCoeff_one_add_X_sq_sub_X_mul_skewRoot2Series_ne_zero
  have h2 : (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * X = skewInvRoot1Series := by
    rw [mul_comm, X_mul_inv_one_add_X_sq_sub_X_mul_skewRoot2Series]
  have hC1 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ *
      PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series) = (1 : (ℚ⟦X⟧)⟦X⟧) := by
    rw [← map_mul, h1, map_one]
  have hC2 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ * PowerSeries.C (X : ℚ⟦X⟧) =
      PowerSeries.C skewInvRoot1Series := by
    rw [← map_mul, h2]
  have hC3 : PowerSeries.C (1 + X ^ 2 - X * skewRoot2Series)⁻¹ *
      PowerSeries.C (X * skewGenFSeries C 0) =
      PowerSeries.C (skewGenFSeries C 0 * skewInvRoot1Series) := by
    rw [← map_mul]; congr 1; linear_combination skewGenFSeries C 0 * h2
  rw [← mul_assoc, mul_sub, hC1, ← mul_assoc, hC2, hC3] at h
  exact h

/-- Section 4 invariance (`main.tex`, L646): for every catastrophe level set `C : Set ℕ` and every
height `j ≥ 0`, `f_j^C = f_0^C r_1^{-j}` in `ℚ⟦X⟧`. -/
theorem skewGenFSeries_eq (C : Set ℕ) (j : ℕ) :
    skewGenFSeries C j = skewGenFSeries C 0 * skewInvRoot1Series ^ j := by
  cases j with
  | zero => simp
  | succ k =>
    have hgeom := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one skewInvRoot1Series
    have hsol : genBivariateF C =
        PowerSeries.mk (fun m ↦ skewInvRoot1Series ^ m) *
          PowerSeries.C (skewGenFSeries C 0 * skewInvRoot1Series) := by
      rw [← genBivariateF_eq_mul_inv C, ← mul_assoc, hgeom, one_mul]
    have hk := congrArg (PowerSeries.coeff k) hsol
    rw [genBivariateF, PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk] at hk
    rw [hk, pow_succ', mul_assoc]

/-- Section 4 invariance (`main.tex`, L646): for every catastrophe level set `C : Set ℕ` and every
height `j ≥ 0`, `g_j^C = (r_2 - z) f_0^C r_1^{-(j + 1)}` in `ℚ⟦X⟧`. -/
theorem skewGenGSeries_eq_closed (C : Set ℕ) (j : ℕ) :
    skewGenGSeries C j =
      (skewRoot2Series - X) * skewGenFSeries C 0 * skewInvRoot1Series ^ (j + 1) := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ))
  have hrec := skewGenFSeries_succ_eq C j
  rw [skewGenFSeries_eq C j, skewGenFSeries_eq C (j + 1)] at hrec
  have hsub : X * skewGenGSeries C j =
      skewGenFSeries C 0 * skewInvRoot1Series ^ j * (skewInvRoot1Series - X) := by
    rw [pow_succ] at hrec; linear_combination -hrec
  rw [hsub, skewInvRoot1Series_sub_X, pow_succ]; ring

/-- Section 4 invariance (`main.tex`, L646): for every catastrophe level set `C : Set ℕ` and every
height `j ≥ 0`, `h_j^C = (r_2 - 2z) f_0^C r_1^{-(j + 1)}` in `ℚ⟦X⟧`. -/
theorem skewGenHSeries_eq_closed (C : Set ℕ) (j : ℕ) :
    skewGenHSeries C j =
      (skewRoot2Series - 2 * X) * skewGenFSeries C 0 * skewInvRoot1Series ^ (j + 1) := by
  have hcoeff := congrArg (PowerSeries.coeff j) (genBivariateH_eq_sub C)
  simp only [genBivariateF, genBivariateG, genBivariateH, PowerSeries.coeff_mk, map_sub,
    PowerSeries.coeff_C_mul, skewGenGSeries_eq_closed C j, skewGenFSeries_eq C (j + 1)] at hcoeff
  rw [hcoeff]; ring

/-- Laurent-field top-layer formula for arbitrary `C : Set ℕ`: `f_j^C = f_0^C / r_1^j`. -/
theorem coe_skewGenFSeries_eq (C : Set ℕ) (j : ℕ) :
    (skewGenFSeries C j : ℚ⸨X⸩) = (skewGenFSeries C 0 : ℚ⸨X⸩) / skewRoot1 ^ j := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewGenFSeries_eq C j)
  simp only [map_mul, map_pow, coe_skewInvRoot1Series, inv_pow, div_eq_mul_inv] at h ⊢
  exact h

/-- Laurent-field middle-layer formula for arbitrary `C`:
`g_j^C = (r_2 - z) f_0^C / r_1^{j + 1}`. -/
theorem coe_skewGenGSeries_eq (C : Set ℕ) (j : ℕ) :
    (skewGenGSeries C j : ℚ⸨X⸩) =
      (skewRoot2 - laurentZ) * ((skewGenFSeries C 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewGenGSeries_eq_closed C j)
  simp only [map_mul, map_sub, map_pow, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, inv_pow] at h
  rw [h, div_eq_mul_inv]; ring

/-- Laurent-field bottom-layer formula for arbitrary `C`:
`h_j^C = (r_2 - 2z) f_0^C / r_1^{j + 1}`. -/
theorem coe_skewGenHSeries_eq (C : Set ℕ) (j : ℕ) :
    (skewGenHSeries C j : ℚ⸨X⸩) =
      (skewRoot2 - 2 * laurentZ) * ((skewGenFSeries C 0 : ℚ⸨X⸩) / skewRoot1 ^ (j + 1)) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (skewGenHSeries_eq_closed C j)
  simp only [map_mul, map_sub, map_pow, map_ofNat, coe_skewRoot2Series, ← laurentZ_def,
    coe_skewInvRoot1Series, inv_pow] at h
  rw [h, div_eq_mul_inv]; ring

/-- Unified expression for the excursion series of `C` in terms of `f_0^C`:
`f_0^C + g_0^C + h_0^C = f_0^C * (1 + (2 r_2 - 3 z) r_1⁻¹)`. -/
theorem skewGenExcursionSeries_eq_mul_f0 (C : Set ℕ) :
    skewGenExcursionSeries C =
      skewGenFSeries C 0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) := by
  rw [skewGenExcursionSeries_eq, skewGenFSeries_eq C 0, skewGenGSeries_eq_closed C 0,
    skewGenHSeries_eq_closed C 0, pow_zero, mul_one, pow_one]
  ring

/-- Open-ended series for arbitrary `C : Set ℕ` in terms of its excursion series:
`∑_{j ≥ 0} (f_j^C + g_j^C + h_j^C) = (f_0^C + g_0^C + h_0^C) (1 - r_1⁻¹)⁻¹`. -/
theorem skewGenOpenSeries_eq_excursion_mul_inv (C : Set ℕ) :
    skewGenOpenSeries C = skewGenExcursionSeries C * (1 - skewInvRoot1Series)⁻¹ := by
  have hF : (∑' j : ℕ, skewGenFSeries C j) = skewGenFSeries C 0 * (1 - skewInvRoot1Series)⁻¹ := by
    have heq : (fun j : ℕ ↦ skewGenFSeries C j) =
        fun j : ℕ ↦ skewGenFSeries C 0 * skewInvRoot1Series ^ j := by
      funext j; exact skewGenFSeries_eq C j
    rw [heq, (summable_pow_skewInvRoot1Series.hasSum.mul_left (skewGenFSeries C 0)).tsum_eq,
      tsum_pow_skewInvRoot1Series]
  have hG : (∑' j : ℕ, skewGenGSeries C j) =
      (skewRoot2Series - X) * skewGenFSeries C 0 * skewInvRoot1Series *
        (1 - skewInvRoot1Series)⁻¹ := by
    have heq : (fun j : ℕ ↦ skewGenGSeries C j) =
        fun j : ℕ ↦
          ((skewRoot2Series - X) * skewGenFSeries C 0) * skewInvRoot1Series ^ (j + 1) := by
      funext j; exact skewGenGSeries_eq_closed C j
    rw [heq, ((summable_pow_add_skewInvRoot1Series 1).hasSum.mul_left _).tsum_eq,
      tsum_pow_add_skewInvRoot1Series 1, pow_one]
    ring
  have hH : (∑' j : ℕ, skewGenHSeries C j) =
      (skewRoot2Series - 2 * X) * skewGenFSeries C 0 * skewInvRoot1Series *
        (1 - skewInvRoot1Series)⁻¹ := by
    have heq : (fun j : ℕ ↦ skewGenHSeries C j) =
        fun j : ℕ ↦ ((skewRoot2Series - 2 * X) * skewGenFSeries C 0) *
          skewInvRoot1Series ^ (j + 1) := by
      funext j; exact skewGenHSeries_eq_closed C j
    rw [heq, ((summable_pow_add_skewInvRoot1Series 1).hasSum.mul_left _).tsum_eq,
      tsum_pow_add_skewInvRoot1Series 1, pow_one]
    ring
  rw [skewGenOpenSeries_eq_tsum, hF, hG, hH, skewGenExcursionSeries_eq_mul_f0]
  ring

/-- Vanishing of low-degree coefficients of `skewInvRoot1Series ^ i` for `n < i`. -/
theorem coeff_lt_pow_skewInvRoot1Series {n i : ℕ} (h : n < i) :
    coeff n (skewInvRoot1Series ^ i) = 0 := by
  have hdvd : X ^ i ∣ skewInvRoot1Series ^ i :=
    pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr constantCoeff_skewInvRoot1Series) i
  exact PowerSeries.X_pow_dvd_iff.mp hdvd n h

/-- General linear catastrophe equation determining `f_0^C` for any `C : Set ℕ`:
`f_0^C = 1 + z f_0^C (1 + (2 r_2 - 3 z) r_1⁻¹) ∑_{i ∈ C} r_1^{-i}`. -/
theorem skewGenFSeries_zero_linear_eq (C : Set ℕ) :
    skewGenFSeries C 0 =
      1 + X * skewGenFSeries C 0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
        ∑' i : ℕ, C.indicator (fun i ↦ skewInvRoot1Series ^ i) i := by
  classical
  let K : ℚ⟦X⟧ := skewGenFSeries C 0 * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series)
  have hind : (fun i : ℕ ↦
      C.indicator (fun i ↦ skewGenFSeries C i + skewGenGSeries C i + skewGenHSeries C i) i) =
      fun i : ℕ ↦ K * C.indicator (fun i ↦ skewInvRoot1Series ^ i) i := by
    funext i
    by_cases hi : i ∈ C
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, skewGenFSeries_eq C i,
        skewGenGSeries_eq_closed C i, skewGenHSeries_eq_closed C i, pow_succ]
      simp only [K]; ring
    · simp [Set.indicator_of_notMem hi]
  have hs : Summable (fun i : ℕ ↦ C.indicator (fun i ↦ skewInvRoot1Series ^ i) i) :=
    summable_indicator_of_coeff_zero C (fun i ↦ skewInvRoot1Series ^ i)
      fun _ _ h ↦ coeff_lt_pow_skewInvRoot1Series h
  have h0 := skewGenFSeries_zero_eq C
  rw [hind, (hs.hasSum.mul_left K).tsum_eq] at h0
  dsimp only [K] at h0
  linear_combination h0

/-- Closed-form inverse solution for `f_0^C` for an arbitrary catastrophe level set `C : Set ℕ`. -/
theorem skewGenFSeries_zero_eq_inv_linear (C : Set ℕ) :
    skewGenFSeries C 0 =
      (1 - X * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
        ∑' i : ℕ, C.indicator (fun i ↦ skewInvRoot1Series ^ i) i)⁻¹ := by
  have hne : constantCoeff (1 - X * (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
      ∑' i : ℕ, C.indicator (fun i ↦ skewInvRoot1Series ^ i) i) ≠ 0 := by simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hne]
  linear_combination skewGenFSeries_zero_linear_eq C

/-! ### 3. Specializations: `{y | 2 ≤ y}`, `∅`, and Positive Even Levels -/

/-- Specialization `C = {y : ℕ | 2 ≤ y}` recovers the Section 3 layer, excursion, and open series.
-/
@[simp, grind =] theorem skewGenFSeries_atLeastTwo (j : ℕ) :
    skewGenFSeries {y : ℕ | 2 ≤ y} j = skewFSeries j := by ext n; simp
@[simp, grind =] theorem skewGenGSeries_atLeastTwo (j : ℕ) :
    skewGenGSeries {y : ℕ | 2 ≤ y} j = skewGSeries j := by ext n; simp
@[simp, grind =] theorem skewGenHSeries_atLeastTwo (j : ℕ) :
    skewGenHSeries {y : ℕ | 2 ≤ y} j = skewHSeries j := by ext n; simp
@[simp, grind =] theorem skewGenExcursionSeries_atLeastTwo :
    skewGenExcursionSeries {y : ℕ | 2 ≤ y} = skewExcursionSeries := by ext n; simp
@[simp, grind =] theorem skewGenOpenSeries_atLeastTwo :
    skewGenOpenSeries {y : ℕ | 2 ≤ y} = skewOpenSeries := by ext n; simp

/-- Specialization `C = ∅` (no catastrophes): `f_0^∅ = 1`. -/
@[simp, grind =]
theorem skewGenFSeries_empty_zero : skewGenFSeries ∅ 0 = 1 := by
  have h0 := skewGenFSeries_zero_linear_eq ∅
  simp only [Set.indicator_empty, tsum_zero, mul_zero, add_zero] at h0
  exact h0

/-- Catastrophe-free layer formulas (`C = ∅`): `f_j^∅ = r_1^{-j}`,
`g_j^∅ = (r_2 - z) r_1^{-(j + 1)}`, `h_j^∅ = (r_2 - 2z) r_1^{-(j + 1)}`. -/
theorem skewGenFSeries_empty (j : ℕ) : skewGenFSeries ∅ j = skewInvRoot1Series ^ j := by
  rw [skewGenFSeries_eq ∅ j, skewGenFSeries_empty_zero, one_mul]
theorem skewGenGSeries_empty (j : ℕ) :
    skewGenGSeries ∅ j = (skewRoot2Series - X) * skewInvRoot1Series ^ (j + 1) := by
  rw [skewGenGSeries_eq_closed ∅ j, skewGenFSeries_empty_zero, mul_one]
theorem skewGenHSeries_empty (j : ℕ) :
    skewGenHSeries ∅ j = (skewRoot2Series - 2 * X) * skewInvRoot1Series ^ (j + 1) := by
  rw [skewGenHSeries_eq_closed ∅ j, skewGenFSeries_empty_zero, mul_one]

/-- Polynomial-radical closed form for catastrophe-free skew Dyck excursions (`C = ∅`) in `ℚ⟦X⟧`:
`2 z^2 (f_0^∅ + g_0^∅ + h_0^∅) = 1 - z^2 - √(1 - 6z^2 + 5z^4)`. -/
theorem skewGenExcursionSeries_empty_closedForm :
    2 * X ^ 2 * skewGenExcursionSeries ∅ = 1 - X ^ 2 - skewRadical := by
  refine skewPowerSeries_eq_of_mul_unit_eq constantCoeff_one_add_X_sq_add_skewRadical_ne_zero ?_
  have hr2r1 : (skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical) =
      1 + X ^ 2 - skewRadical := by
    calc (skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)
        = skewRoot2Series * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by ring
      _ = skewRoot2Series * (2 * X) := by rw [skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 2 * X * skewRoot2Series := by ring
      _ = 1 + X ^ 2 - skewRadical := two_mul_X_mul_skewRoot2Series
  have hfac : (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) *
      (1 + X ^ 2 + skewRadical) = 3 - 3 * X ^ 2 - skewRadical := by
    calc (1 + (2 * skewRoot2Series - 3 * X) * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)
        = (1 + X ^ 2 + skewRadical) +
            2 * ((skewRoot2Series * skewInvRoot1Series) * (1 + X ^ 2 + skewRadical)) -
            3 * X * (skewInvRoot1Series * (1 + X ^ 2 + skewRadical)) := by ring
      _ = (1 + X ^ 2 + skewRadical) + 2 * (1 + X ^ 2 - skewRadical) - 3 * X * (2 * X) := by
          rw [hr2r1, skewInvRoot1Series_mul_one_add_X_sq_add_skewRadical]
      _ = 3 - 3 * X ^ 2 - skewRadical := by ring
  rw [skewGenExcursionSeries_eq_mul_f0, skewGenFSeries_empty_zero, one_mul, mul_assoc, hfac]
  linear_combination skewRadical_sq

/-- Laurent-field closed form for catastrophe-free skew Dyck excursions (`C = ∅`) in `ℚ⸨X⸩`:
`(skewGenExcursionSeries ∅ : ℚ⸨X⸩) = (1 - z^2 - √(1 - 6z^2 + 5z^4)) / (2z^2)`. -/
theorem coe_skewGenExcursionSeries_empty_closedForm :
    (skewGenExcursionSeries ∅ : ℚ⸨X⸩) =
      (1 - laurentZ ^ 2 - (skewRadical : ℚ⸨X⸩)) / (2 * laurentZ ^ 2) := by
  have h2ne : (2 * laurentZ ^ 2 : ℚ⸨X⸩) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero 2 laurentZ_ne_zero)
    intro h2
    have hps : (2 : ℚ⟦X⟧) = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa only [map_ofNat, map_zero] using h2)
    have hc := congrArg constantCoeff hps
    simp [map_ofNat] at hc
  have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewGenExcursionSeries_empty_closedForm
  simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, ← laurentZ_def] at hm
  exact eq_div_of_mul_eq h2ne (by linear_combination hm)

/-- With `C = ∅`, the coefficient of `X^6` in `skewGenExcursionSeries ∅` equals `10`
(Figure 3). -/
theorem coeff_six_skewGenExcursionSeries_empty :
    coeff 6 (skewGenExcursionSeries ∅) = 10 := by
  rw [coeff_skewGenExcursionSeries, skewGenExcursionCount_empty_six]
  norm_num

end

end Papers.arxiv_2201_02518

end
