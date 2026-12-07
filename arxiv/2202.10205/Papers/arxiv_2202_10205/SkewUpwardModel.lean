module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
   "Partial Dyck paths with Air Pockets", arXiv:2202.10205 (v2),
   https://arxiv.org/abs/2202.10205. Original paper copyright (c) 2022
   Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Papers.arxiv_2202_10205.QuadraticKernel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Upward-Shifted Three-Layer Algebraic Model for Skew Dyck Paths with Air Pockets

Complete formal verification of the upward-shifted three-layer algebraic system of Section 4 of
Helmut Prodinger, *Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`), corresponding to
the bivariate equation $C(u) = z u B(u) + z u C(u)$ (equivalently $c_0 = 0$,
$c_{k+1} = z b_k + z c_k$, paired with $a_0 = 1$, $a_{k+1} = z a_k + z b_k$, and
$b_k = z \sum_{j > k} (a_j + c_j)$):

1. **Level recurrence, power series, and closed forms**: recursive count table
   `upwardSkewLayerCounts`, formal power series `upwardSkewA`, `upwardSkewB`, `upwardSkewC` in
   `R⟦X⟧`, closed forms in terms of `paperSkewRootSub R`, exact identification
   `upwardSkewA R k + upwardSkewB R k + upwardSkewC R k = paperSkewFormulaSeries R k`, and the
   complete degree-`12` truncation at level `k = 0`.
2. **Bivariate generating functions and rational identities**: `u = 1` sums `upwardSkewSumA`,
   `upwardSkewSumC`, bivariate formal power series `upwardBivarA`, `upwardBivarB`, `upwardBivarC`
   in `(R⟦X⟧)⟦X⟧`, and their embeddings into `LaurentSeries (K⸨X⸩)` with all non-vanishing
   denominator guards and every displayed rational identity of the Section 4 derivation.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `upwardSkewLayerCounts`, `upwardSkewLayerCounts_eq_zero_of_lt`, `upwardSkewA`, `upwardSkewB`,
  `upwardSkewC`, `upwardSkewA_zero`, `upwardSkewA_succ`, `coeff_zero_upwardSkewB`,
  `coeff_succ_upwardSkewB`, `upwardSkewC_zero`, `upwardSkewC_succ`.
* `upwardSkewA_eq`, `upwardSkewB_eq`, `upwardSkewC_eq`, `upwardSkew_sum_eq_paperSkewFormulaSeries`,
  `trunc_twelve_paperSkewFormulaSeries_zero`, `trunc_twelve_upwardSkew_sum_zero`.
* `upwardSkewSumA`, `upwardSkewSumC`, `upwardBivarA`, `upwardBivarB`, `upwardBivarC`,
  `upwardBivarA_eq`, `one_sub_X_mul_upwardBivarB`, `upwardBivarC_eq`,
  `one_sub_X_mul_u_mul_upwardBivarA_sub_C`.
* `upwardLaurentU`, `upwardLaurentZ`, `upwardOfBivarPowerSeries`, `upwardLaurentBivarA`,
  `upwardLaurentBivarB`, `upwardLaurentBivarC`, `upwardLaurentBivarA_eq_rational`,
  `upwardLaurentBivarB_eq_rational`, `upwardLaurentBivarC_eq_rational`,
  `upwardLaurentBivarA_sub_C_eq_inv`, `coe_upwardSkewSumA_eq_div`, `coe_upwardSkewSumA_eq`,
  `coe_upwardSkewSumC_eq`, `upwardLaurentBivar_sum_eq`,
  `coeff_natCast_upwardLaurentBivar_sum_eq`.

## Source correspondence

* `main.tex`, Section 4 (lines 576–578): `upwardBivarA_eq`,
  `one_sub_X_mul_upwardBivarB`, `upwardBivarC_eq`, `upwardLaurentBivarB_eq_div`.
* `main.tex`, Section 4 (lines 582–589):
  `upwardLaurentBivarA_eq_rational`, `upwardLaurentBivarB_eq_rational`,
  `upwardLaurentBivarC_eq_rational`.
* `main.tex`, Section 4 (lines 596–607):
  `one_sub_X_mul_u_mul_upwardBivarA_sub_C`, `upwardLaurentBivarA_sub_C_eq_inv`,
  `coe_upwardSkewSumA_sub_C`, `coe_upwardSkewSumA_eq_div`, `coe_upwardSkewSumA_eq`,
  `coe_upwardSkewSumC_eq`, `upwardLaurentBivar_sum_eq`.
* `main.tex`, Section 4 (lines 611–616):
  `upwardSkew_sum_eq_paperSkewFormulaSeries`, `coeff_natCast_upwardLaurentBivar_sum_eq`,
  `coeff_seven_paperSkewFormulaSeries_zero` through `coeff_eleven_paperSkewFormulaSeries_zero`,
  `trunc_twelve_paperSkewFormulaSeries_zero`, `trunc_twelve_upwardSkew_sum_zero`.

## Formalization Notes

In Section 4 (`main.tex` lines 572 and 578), summing $c_k = z b_{k+1} + z c_{k+1}$ yields
$C(u) = \frac{z}{u}(B(u) - b_0 + C(u) - c_0)$ rather than $C(u) = z u B(u) + z u C(u)$. This
module formally verifies that lines 582–616 follow verbatim from the upward-shifted system
determined by line 578; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries Polynomial LaurentSeries

/-! ### 1. Upward-Shifted Level Recurrence, Power Series, and Closed Forms -/

section UpwardRecurrence

/-- Recursive three-layer count table `(a_{n,k}, b_{n,k}, c_{n,k})` for the upward-shifted
three-layer recurrence with `a_0 = 1`, `a_{k+1} = z a_k + z b_k`, `b_k = z ∑_{j > k} (a_j + c_j)`,
`c_0 = 0`, and `c_{k+1} = z b_k + z c_k`. -/
def upwardSkewLayerCounts : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, 0 => (1, 0, 0)
  | 0, _ + 1 => (0, 0, 0)
  | n + 1, k =>
    (match k with
      | 0 => 0
      | k' + 1 => (upwardSkewLayerCounts n k').1 + (upwardSkewLayerCounts n k').2.1,
     ∑ j ∈ Finset.Icc (k + 1) n,
       ((upwardSkewLayerCounts n j).1 + (upwardSkewLayerCounts n j).2.2),
     match k with
      | 0 => 0
      | k' + 1 => (upwardSkewLayerCounts n k').2.1 + (upwardSkewLayerCounts n k').2.2)

/-- Base case `(0, 0)` of `upwardSkewLayerCounts`. -/
@[simp] theorem upwardSkewLayerCounts_zero_zero : upwardSkewLayerCounts 0 0 = (1, 0, 0) := by rfl

/-- Base case `(0, k + 1)` of `upwardSkewLayerCounts`. -/
@[simp] theorem upwardSkewLayerCounts_zero_succ (k : ℕ) :
    upwardSkewLayerCounts 0 (k + 1) = (0, 0, 0) := by rfl

/-- Step equation of `upwardSkewLayerCounts`. -/
theorem upwardSkewLayerCounts_succ (n k : ℕ) :
    upwardSkewLayerCounts (n + 1) k =
      (match k with
        | 0 => 0
        | k' + 1 => (upwardSkewLayerCounts n k').1 + (upwardSkewLayerCounts n k').2.1,
       ∑ j ∈ Finset.Icc (k + 1) n,
         ((upwardSkewLayerCounts n j).1 + (upwardSkewLayerCounts n j).2.2),
       match k with
        | 0 => 0
        | k' + 1 => (upwardSkewLayerCounts n k').2.1 + (upwardSkewLayerCounts n k').2.2) := by rfl

/-- All three upward-shifted layer counts vanish whenever `n < k`. -/
theorem upwardSkewLayerCounts_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    upwardSkewLayerCounts n k = (0, 0, 0) := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k' => exact upwardSkewLayerCounts_zero_succ k'
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [upwardSkewLayerCounts_succ]
      have hih : upwardSkewLayerCounts n k' = (0, 0, 0) := ih (by omega)
      have hemp : Finset.Icc (k' + 1 + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hih, hemp]

end UpwardRecurrence

section UpwardLevelSeries

variable (R : Type*) [Semiring R]

/-- Top-layer formal power series $a_k(z) \in R[\![X]\!]$ of the upward-shifted system. -/
noncomputable def upwardSkewA (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).1 : R)
/-- Definitional expansion of `upwardSkewA`. -/
theorem upwardSkewA_def (k : ℕ) :
    upwardSkewA R k = PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).1 : R) := by rfl
/-- Degree-`n` coefficient of `upwardSkewA R k`. -/
@[simp, grind =] theorem coeff_upwardSkewA (n k : ℕ) :
    PowerSeries.coeff n (upwardSkewA R k) = ((upwardSkewLayerCounts n k).1 : R) :=
  PowerSeries.coeff_mk n _

/-- Middle-layer formal power series $b_k(z) \in R[\![X]\!]$ of the upward-shifted system. -/
noncomputable def upwardSkewB (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).2.1 : R)
/-- Definitional expansion of `upwardSkewB`. -/
theorem upwardSkewB_def (k : ℕ) :
    upwardSkewB R k = PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).2.1 : R) := by rfl
/-- Degree-`n` coefficient of `upwardSkewB R k`. -/
@[simp, grind =] theorem coeff_upwardSkewB (n k : ℕ) :
    PowerSeries.coeff n (upwardSkewB R k) = ((upwardSkewLayerCounts n k).2.1 : R) :=
  PowerSeries.coeff_mk n _

/-- Bottom-layer formal power series $c_k(z) \in R[\![X]\!]$ of the upward-shifted system. -/
noncomputable def upwardSkewC (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).2.2 : R)
/-- Definitional expansion of `upwardSkewC`. -/
theorem upwardSkewC_def (k : ℕ) :
    upwardSkewC R k = PowerSeries.mk fun n ↦ ((upwardSkewLayerCounts n k).2.2 : R) := by rfl
/-- Degree-`n` coefficient of `upwardSkewC R k`. -/
@[simp, grind =] theorem coeff_upwardSkewC (n k : ℕ) :
    PowerSeries.coeff n (upwardSkewC R k) = ((upwardSkewLayerCounts n k).2.2 : R) :=
  PowerSeries.coeff_mk n _

private lemma coeff_upwardSkewA_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (upwardSkewA R k) = 0 := by simp [upwardSkewLayerCounts_eq_zero_of_lt h]

private lemma coeff_upwardSkewC_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (upwardSkewC R k) = 0 := by simp [upwardSkewLayerCounts_eq_zero_of_lt h]

/-- Base level identity `upwardSkewA R 0 = 1`. -/
theorem upwardSkewA_zero : upwardSkewA R 0 = 1 := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [coeff_upwardSkewA, upwardSkewLayerCounts_succ, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega)]; simp

/-- Top-layer recursion `upwardSkewA R (k + 1) = X * upwardSkewA R k + X * upwardSkewB R k`. -/
theorem upwardSkewA_succ (k : ℕ) :
    upwardSkewA R (k + 1) = PowerSeries.X * upwardSkewA R k + PowerSeries.X * upwardSkewB R k := by
  ext n; cases n with
  | zero =>
    rw [coeff_upwardSkewA, upwardSkewLayerCounts_zero_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_upwardSkewA, upwardSkewLayerCounts_succ, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_upwardSkewA, coeff_upwardSkewB]; simp

/-- Constant coefficient of `upwardSkewB R k` vanishes for every level `k`. -/
theorem coeff_zero_upwardSkewB (k : ℕ) : PowerSeries.coeff 0 (upwardSkewB R k) = 0 := by
  cases k <;> simp

/-- Middle-layer tail-sum recursion for `upwardSkewB R k`. -/
theorem coeff_succ_upwardSkewB (n k : ℕ) :
    PowerSeries.coeff (n + 1) (upwardSkewB R k) =
      ∑ j ∈ Finset.Icc (k + 1) n,
        (PowerSeries.coeff n (upwardSkewA R j) + PowerSeries.coeff n (upwardSkewC R j)) := by
  rw [coeff_upwardSkewB, upwardSkewLayerCounts_succ]
  simp only [Nat.cast_sum, Nat.cast_add, coeff_upwardSkewA, coeff_upwardSkewC]

/-- Base level identity `upwardSkewC R 0 = 0`. -/
theorem upwardSkewC_zero : upwardSkewC R 0 = 0 := by
  ext n; cases n with
  | zero => simp
  | succ n => rw [coeff_upwardSkewC, upwardSkewLayerCounts_succ]; simp

/-- Bottom-layer recursion `upwardSkewC R (k + 1) = X * upwardSkewB R k + X * upwardSkewC R k`. -/
theorem upwardSkewC_succ (k : ℕ) :
    upwardSkewC R (k + 1) = PowerSeries.X * upwardSkewB R k + PowerSeries.X * upwardSkewC R k := by
  ext n; cases n with
  | zero =>
    rw [coeff_upwardSkewC, upwardSkewLayerCounts_zero_succ]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_upwardSkewC, upwardSkewLayerCounts_succ, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_upwardSkewB, coeff_upwardSkewC]; simp

end UpwardLevelSeries

section UpwardTelescoping

/-- Telescoping step identity `b_k - b_{k+1} = X * (a_{k+1} + c_{k+1})` in `R⟦X⟧`. -/
theorem upwardSkewB_sub_succ (R : Type*) [Ring R] (k : ℕ) :
    upwardSkewB R k - upwardSkewB R (k + 1) =
      PowerSeries.X * (upwardSkewA R (k + 1) + upwardSkewC R (k + 1)) := by
  ext n; cases n with
  | zero =>
    rw [map_sub, coeff_zero_upwardSkewB, coeff_zero_upwardSkewB, sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [map_sub, coeff_succ_upwardSkewB, coeff_succ_upwardSkewB, PowerSeries.coeff_succ_X_mul,
      map_add]
    by_cases hkn : k + 1 ≤ n
    · have hins : Finset.Icc (k + 1) n = insert (k + 1) (Finset.Icc (k + 2) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), add_sub_cancel_right]
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        sub_self, coeff_upwardSkewA_eq_zero_of_lt R (by omega),
        coeff_upwardSkewC_eq_zero_of_lt R (by omega), add_zero]

/-- Exact difference `a_k - c_k = X ^ k` in `R⟦X⟧`. -/
theorem upwardSkewA_sub_upwardSkewC (R : Type*) [Ring R] (k : ℕ) :
    upwardSkewA R k - upwardSkewC R k = PowerSeries.X ^ k := by
  induction k with
  | zero => simp [upwardSkewA_zero, upwardSkewC_zero]
  | succ k ih =>
    rw [upwardSkewA_succ, upwardSkewC_succ, pow_succ', ← ih, mul_sub, sub_add_eq_sub_sub,
      add_sub_cancel_right]

end UpwardTelescoping

section UpwardClosedForms

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

private lemma half_C_mul_two : PowerSeries.C (⅟(2 : R)) * (2 : R⟦X⟧) = 1 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul, invOf_mul_self (2 : R), map_one]

private lemma upwardB_closed_mul_one_sub_X_mul (m : ℕ) :
    PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m *
        ((paperSkewRootSub R) ^ (m + 1) - (paperSkewRootSub R) ^ m) *
        (1 - PowerSeries.X * paperSkewRootSub R) =
      PowerSeries.X ^ (m + 2) * (paperSkewRootSub R) ^ (m + 1) := by
  let h := PowerSeries.C (⅟(2 : R)); let s := paperSkewRootSub R
  calc h * PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) * (1 - PowerSeries.X * s)
      = h * PowerSeries.X ^ m * s ^ m * ((s - 1) * (1 - PowerSeries.X * s)) := by ring
    _ = h * PowerSeries.X ^ m * s ^ m * (2 * PowerSeries.X ^ 2 * s) := by
          rw [paperSkewRootSub_sub_one_mul_one_sub_X_mul]
    _ = (h * 2) * PowerSeries.X ^ (m + 2) * s ^ (m + 1) := by ring
    _ = PowerSeries.X ^ (m + 2) * s ^ (m + 1) := by rw [half_C_mul_two R, one_mul]

private lemma coeff_lt_add_two_upwardB_closed {d m : ℕ} (hd : d < m + 2) :
    PowerSeries.coeff d
      (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m *
        ((paperSkewRootSub R) ^ (m + 1) - (paperSkewRootSub R) ^ m)) = 0 := by
  let s := paperSkewRootSub R; have hU := isUnit_one_sub_X_mul_paperSkewRootSub R
  have heq :
      PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) =
        PowerSeries.X ^ (m + 2) * (s ^ (m + 1) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by
    calc PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m)
        = PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) *
            ((1 - PowerSeries.X * s) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [IsUnit.mul_val_inv, mul_one]
      _ = (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ m * (s ^ (m + 1) - s ^ m) *
            (1 - PowerSeries.X * s)) * (↑(hU.unit⁻¹) : R⟦X⟧) := by ring
      _ = PowerSeries.X ^ (m + 2) * (s ^ (m + 1) * (↑(hU.unit⁻¹) : R⟦X⟧)) := by
            rw [upwardB_closed_mul_one_sub_X_mul, mul_assoc]
  rw [heq, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]

private lemma coeff_succ_upwardB_closed_eq_sum_Icc (n k : ℕ) :
    PowerSeries.coeff (n + 1)
        (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k *
          ((paperSkewRootSub R) ^ (k + 1) - (paperSkewRootSub R) ^ k)) =
      ∑ j ∈ Finset.Icc (k + 1) n,
        PowerSeries.coeff n (PowerSeries.X ^ j * (paperSkewRootSub R) ^ j) := by
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
    induction d generalizing k with
    | zero =>
      rw [Nat.add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact coeff_lt_add_two_upwardB_closed R (by omega)
    | succ d ih =>
      have hstep :
          PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k *
              ((paperSkewRootSub R) ^ (k + 1) - (paperSkewRootSub R) ^ k) -
            PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ (k + 1) *
              ((paperSkewRootSub R) ^ (k + 2) - (paperSkewRootSub R) ^ (k + 1)) =
            PowerSeries.X * (PowerSeries.X ^ (k + 1) * (paperSkewRootSub R) ^ (k + 1)) := by
        linear_combination upwardB_closed_mul_one_sub_X_mul R k
      have hc := congrArg (PowerSeries.coeff (k + (d + 1) + 1)) hstep
      rw [map_sub, PowerSeries.coeff_succ_X_mul] at hc
      have hsum : Finset.Icc (k + 1) (k + (d + 1)) =
          insert (k + 1) (Finset.Icc (k + 2) (k + (d + 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsum, Finset.sum_insert (by simp), sub_eq_iff_eq_add.mp hc]
      congr 1; simpa only [show k + (d + 1) = (k + 1) + d by omega] using ih (k + 1)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact coeff_lt_add_two_upwardB_closed R (by omega)

private lemma coeff_upwardSkew_eq_closed (n : ℕ) :
    ∀ k : ℕ,
      PowerSeries.coeff n (upwardSkewA R k) =
        PowerSeries.coeff n
          (PowerSeries.C (⅟(2 : R)) *
            (PowerSeries.X ^ k + PowerSeries.X ^ k * (paperSkewRootSub R) ^ k)) ∧
      PowerSeries.coeff n (upwardSkewB R k) =
        PowerSeries.coeff n
          (PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k *
            ((paperSkewRootSub R) ^ (k + 1) - (paperSkewRootSub R) ^ k)) ∧
      PowerSeries.coeff n (upwardSkewC R k) =
        PowerSeries.coeff n
          (PowerSeries.C (⅟(2 : R)) *
            (PowerSeries.X ^ k * (paperSkewRootSub R) ^ k - PowerSeries.X ^ k)) := by
  have hc2 := half_C_mul_two R
  induction n with
  | zero =>
    intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => rw [upwardSkewA_zero]; simp [show (1 + 1 : R⟦X⟧) = 2 by ring, hc2]
      | succ k =>
        rw [coeff_upwardSkewA_eq_zero_of_lt R k.succ_pos, PowerSeries.coeff_C_mul, map_add,
          PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
          PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), add_zero, mul_zero]
    · rw [coeff_zero_upwardSkewB, coeff_lt_add_two_upwardB_closed R (by omega)]
    · cases k with
      | zero => simp [upwardSkewC_zero]
      | succ k =>
        rw [coeff_upwardSkewC_eq_zero_of_lt R k.succ_pos, PowerSeries.coeff_C_mul, map_sub,
          PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
          PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), sub_self, mul_zero]
  | succ n ih =>
    intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => rw [upwardSkewA_zero]; simp [show (1 + 1 : R⟦X⟧) = 2 by ring, hc2]
      | succ k =>
        let h := PowerSeries.C (⅟(2 : R)); let s := paperSkewRootSub R
        have hstep : h * (PowerSeries.X ^ (k + 1) + PowerSeries.X ^ (k + 1) * s ^ (k + 1)) =
            PowerSeries.X * (h * (PowerSeries.X ^ k + PowerSeries.X ^ k * s ^ k)) +
              PowerSeries.X * (h * PowerSeries.X ^ k * (s ^ (k + 1) - s ^ k)) := by ring
        rw [upwardSkewA_succ, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          (ih k).1, (ih k).2.1, hstep, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul]
    · rw [coeff_succ_upwardSkewB, coeff_succ_upwardB_closed_eq_sum_Icc]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(ih j).1, (ih j).2.2, ← map_add]
      let h := PowerSeries.C (⅟(2 : R)); let s := paperSkewRootSub R
      have hsum : h * (PowerSeries.X ^ j + PowerSeries.X ^ j * s ^ j) +
          h * (PowerSeries.X ^ j * s ^ j - PowerSeries.X ^ j) = PowerSeries.X ^ j * s ^ j := by
        calc h * (PowerSeries.X ^ j + PowerSeries.X ^ j * s ^ j) +
              h * (PowerSeries.X ^ j * s ^ j - PowerSeries.X ^ j)
            = (h * 2) * (PowerSeries.X ^ j * s ^ j) := by ring
          _ = PowerSeries.X ^ j * s ^ j := by rw [hc2, one_mul]
      rw [hsum]
    · cases k with
      | zero => simp [upwardSkewC_zero]
      | succ k =>
        let h := PowerSeries.C (⅟(2 : R)); let s := paperSkewRootSub R
        have hstep : h * (PowerSeries.X ^ (k + 1) * s ^ (k + 1) - PowerSeries.X ^ (k + 1)) =
            PowerSeries.X * (h * PowerSeries.X ^ k * (s ^ (k + 1) - s ^ k)) +
              PowerSeries.X * (h * (PowerSeries.X ^ k * s ^ k - PowerSeries.X ^ k)) := by ring
        rw [upwardSkewC_succ, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          (ih k).2.1, (ih k).2.2, hstep, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul]

/-- Closed form $a_k(z) = \frac{1}{2}(z^k + z^k s_2(z)^k)$ in `R⟦X⟧`. -/
theorem upwardSkewA_eq (k : ℕ) :
    upwardSkewA R k =
      PowerSeries.C (⅟(2 : R)) *
        (PowerSeries.X ^ k + PowerSeries.X ^ k * (paperSkewRootSub R) ^ k) := by
  ext n; exact (coeff_upwardSkew_eq_closed R n k).1

/-- Closed form $b_k(z) = \frac{1}{2} z^k (s_2(z)^{k+1} - s_2(z)^k)$ in `R⟦X⟧`. -/
theorem upwardSkewB_eq (k : ℕ) :
    upwardSkewB R k =
      PowerSeries.C (⅟(2 : R)) * PowerSeries.X ^ k *
        ((paperSkewRootSub R) ^ (k + 1) - (paperSkewRootSub R) ^ k) := by
  ext n; exact (coeff_upwardSkew_eq_closed R n k).2.1

/-- Closed form $c_k(z) = \frac{1}{2}(z^k s_2(z)^k - z^k)$ in `R⟦X⟧`. -/
theorem upwardSkewC_eq (k : ℕ) :
    upwardSkewC R k =
      PowerSeries.C (⅟(2 : R)) *
        (PowerSeries.X ^ k * (paperSkewRootSub R) ^ k - PowerSeries.X ^ k) := by
  ext n; exact (coeff_upwardSkew_eq_closed R n k).2.2

/-- Exact sum `a_k + c_k = X ^ k * s₂ ^ k` in `R⟦X⟧`. -/
theorem upwardSkewA_add_upwardSkewC (k : ℕ) :
    upwardSkewA R k + upwardSkewC R k = PowerSeries.X ^ k * (paperSkewRootSub R) ^ k := by
  rw [upwardSkewA_eq, upwardSkewC_eq]
  let h := PowerSeries.C (⅟(2 : R)); let s := paperSkewRootSub R
  calc h * (PowerSeries.X ^ k + PowerSeries.X ^ k * s ^ k) +
        h * (PowerSeries.X ^ k * s ^ k - PowerSeries.X ^ k)
      = (h * 2) * (PowerSeries.X ^ k * s ^ k) := by ring
    _ = PowerSeries.X ^ k * s ^ k := by rw [half_C_mul_two R, one_mul]

/-- The three-layer sum `a_k + b_k + c_k` of the upward-shifted model equals
`paperSkewFormulaSeries R k` for every level `k`. -/
theorem upwardSkew_sum_eq_paperSkewFormulaSeries (k : ℕ) :
    upwardSkewA R k + upwardSkewB R k + upwardSkewC R k = paperSkewFormulaSeries R k := by
  rw [upwardSkewA_eq, upwardSkewB_eq, upwardSkewC_eq, paperSkewFormulaSeries_eq]; ring

end UpwardClosedForms

section TruncationTwelve

private noncomputable def skewRootTrunc12 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + 2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 +
    14 * PowerSeries.X ^ 5 + 34 * PowerSeries.X ^ 6 + 90 * PowerSeries.X ^ 7 +
    238 * PowerSeries.X ^ 8 + 646 * PowerSeries.X ^ 9 + 1786 * PowerSeries.X ^ 10 +
    4994 * PowerSeries.X ^ 11

private noncomputable def skewFormulaTrunc12 (R : Type*) [CommRing R] : R⟦X⟧ :=
  1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 3 * PowerSeries.X ^ 4 + 7 * PowerSeries.X ^ 5 +
    17 * PowerSeries.X ^ 6 + 45 * PowerSeries.X ^ 7 + 119 * PowerSeries.X ^ 8 +
    323 * PowerSeries.X ^ 9 + 893 * PowerSeries.X ^ 10 + 2497 * PowerSeries.X ^ 11

private lemma coeff_eq_of_X_pow_twelve_dvd {R : Type*} [CommRing R] {A B U W : R⟦X⟧}
    (hU : IsUnit U) (h : (A - B) * U = PowerSeries.X ^ 12 * W) {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n A = PowerSeries.coeff n B := by
  have hdiff : A - B = PowerSeries.X ^ 12 * (W * (↑(hU.unit⁻¹) : R⟦X⟧)) := by
    calc A - B = (A - B) * (U * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [IsUnit.mul_val_inv, mul_one]
      _ = ((A - B) * U) * (↑(hU.unit⁻¹) : R⟦X⟧) := by ring
      _ = PowerSeries.X ^ 12 * (W * (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [h, mul_assoc]
  have hc : PowerSeries.coeff n (A - B) = 0 := by
    rw [hdiff, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
  exact sub_eq_zero.mp (by simpa [map_sub] using hc)

private lemma coeff_paperSkewRootSub_lt_twelve (R : Type*) [CommRing R] [Invertible (2 : R)]
    {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n (paperSkewRootSub R) = PowerSeries.coeff n (skewRootTrunc12 R) := by
  let p := paperSkewRootSub R; let P := skewRootTrunc12 R
  let U : R⟦X⟧ := PowerSeries.X * (p + P) + (2 * PowerSeries.X ^ 2 - PowerSeries.X - 1)
  have hU : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U, P, skewRootTrunc12])
  let W : R⟦X⟧ :=
    -(14134 : R⟦X⟧) - 26248 * PowerSeries.X - 47656 * PowerSeries.X ^ 2 -
      83780 * PowerSeries.X ^ 3 - 196704 * PowerSeries.X ^ 4 - 434204 * PowerSeries.X ^ 5 -
      968568 * PowerSeries.X ^ 6 - 2166372 * PowerSeries.X ^ 7 - 4684656 * PowerSeries.X ^ 8 -
      9642044 * PowerSeries.X ^ 9 - 17838568 * PowerSeries.X ^ 10 -
      24940036 * PowerSeries.X ^ 11
  have hdiv : (p - P) * U = PowerSeries.X ^ 12 * W := by
    have hp := paperSkewRootSub_quadratic R
    dsimp only [p, U, P, W, skewRootTrunc12] at hp ⊢; linear_combination hp
  exact coeff_eq_of_X_pow_twelve_dvd hU hdiv hn

private lemma coeff_paperSkewFormulaSeries_zero_lt_twelve
    (R : Type*) [CommRing R] [Invertible (2 : R)] {n : ℕ} (hn : n < 12) :
    PowerSeries.coeff n (paperSkewFormulaSeries R 0) =
      PowerSeries.coeff n (skewFormulaTrunc12 R) := by
  have hPQ : (1 : R⟦X⟧) + skewRootTrunc12 R = PowerSeries.C (2 : R) * skewFormulaTrunc12 R := by
    rw [map_ofNat]; dsimp only [skewRootTrunc12, skewFormulaTrunc12]; ring
  rw [paperSkewFormulaSeries_zero, PowerSeries.coeff_C_mul, map_add,
    coeff_paperSkewRootSub_lt_twelve R hn, ← map_add, hPQ, PowerSeries.coeff_C_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

private lemma coeff_paperSkewFormulaSeries_zero_eval {n : ℕ} {v : ℚ} (hn : n < 12)
    (hv : PowerSeries.coeff n (skewFormulaTrunc12 ℚ) = v) :
    PowerSeries.coeff n (paperSkewFormulaSeries ℚ 0) = v :=
  (coeff_paperSkewFormulaSeries_zero_lt_twelve ℚ hn).trans hv

/-- Degree-`7` coefficient of `paperSkewFormulaSeries ℚ 0`. -/
theorem coeff_seven_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 7 (paperSkewFormulaSeries ℚ 0) = 45 :=
  coeff_paperSkewFormulaSeries_zero_eval (by omega)
    (by simp [skewFormulaTrunc12, PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

/-- Degree-`8` coefficient of `paperSkewFormulaSeries ℚ 0`. -/
theorem coeff_eight_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 8 (paperSkewFormulaSeries ℚ 0) = 119 :=
  coeff_paperSkewFormulaSeries_zero_eval (by omega)
    (by simp [skewFormulaTrunc12, PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

/-- Degree-`9` coefficient of `paperSkewFormulaSeries ℚ 0`. -/
theorem coeff_nine_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 9 (paperSkewFormulaSeries ℚ 0) = 323 :=
  coeff_paperSkewFormulaSeries_zero_eval (by omega)
    (by simp [skewFormulaTrunc12, PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

/-- Degree-`10` coefficient of `paperSkewFormulaSeries ℚ 0`. -/
theorem coeff_ten_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 10 (paperSkewFormulaSeries ℚ 0) = 893 :=
  coeff_paperSkewFormulaSeries_zero_eval (by omega)
    (by simp [skewFormulaTrunc12, PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

/-- Degree-`11` coefficient of `paperSkewFormulaSeries ℚ 0`. -/
theorem coeff_eleven_paperSkewFormulaSeries_zero :
    PowerSeries.coeff 11 (paperSkewFormulaSeries ℚ 0) = 2497 :=
  coeff_paperSkewFormulaSeries_zero_eval (by omega)
    (by simp [skewFormulaTrunc12, PowerSeries.coeff_X_pow, PowerSeries.coeff_one])

/-- Degree-`12` polynomial truncation of `paperSkewFormulaSeries R 0`. -/
theorem trunc_twelve_paperSkewFormulaSeries_zero (R : Type*) [CommRing R] [Invertible (2 : R)] :
    PowerSeries.trunc 12 (paperSkewFormulaSeries R 0) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 +
        17 * Polynomial.X ^ 6 + 45 * Polynomial.X ^ 7 + 119 * Polynomial.X ^ 8 +
        323 * Polynomial.X ^ 9 + 893 * Polynomial.X ^ 10 + 2497 * Polynomial.X ^ 11 := by
  let Qpoly : R[X] := 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 +
    7 * Polynomial.X ^ 5 + 17 * Polynomial.X ^ 6 + 45 * Polynomial.X ^ 7 +
    119 * Polynomial.X ^ 8 + 323 * Polynomial.X ^ 9 + 893 * Polynomial.X ^ 10 +
    2497 * Polynomial.X ^ 11
  change PowerSeries.trunc 12 (paperSkewFormulaSeries R 0) = Qpoly
  ext n; rw [PowerSeries.coeff_trunc]
  split_ifs with hn
  · rw [coeff_paperSkewFormulaSeries_zero_lt_twelve R hn]
    simp only [Qpoly, skewFormulaTrunc12, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_ofNat_mul]
  · simp only [Qpoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      Polynomial.coeff_ofNat_mul]
    repeat (rw [ite_eq_right_iff.mpr (by omega)])
    ring

/-- Degree-`12` polynomial truncation of `upwardSkewA R 0 + upwardSkewB R 0 + upwardSkewC R 0`. -/
theorem trunc_twelve_upwardSkew_sum_zero (R : Type*) [CommRing R] [Invertible (2 : R)] :
    PowerSeries.trunc 12 (upwardSkewA R 0 + upwardSkewB R 0 + upwardSkewC R 0) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 5 +
        17 * Polynomial.X ^ 6 + 45 * Polynomial.X ^ 7 + 119 * Polynomial.X ^ 8 +
        323 * Polynomial.X ^ 9 + 893 * Polynomial.X ^ 10 + 2497 * Polynomial.X ^ 11 := by
  rw [upwardSkew_sum_eq_paperSkewFormulaSeries, trunc_twelve_paperSkewFormulaSeries_zero]

end TruncationTwelve

/-! ### 2. Bivariate Generating Functions and Rational Identities -/

section BivariatePowerSeries

variable (R : Type*) [Semiring R]

/-- Specialization $A(1) = \sum_{k \ge 0} a_k(z) \in R[\![X]\!]$ of the upward-shifted system. -/
noncomputable def upwardSkewSumA : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewA R k)
/-- Definitional expansion of `upwardSkewSumA`. -/
theorem upwardSkewSumA_def : upwardSkewSumA R = PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewA R k) := by rfl
/-- Degree-`n` coefficient of `upwardSkewSumA R`. -/
@[simp, grind =] theorem coeff_upwardSkewSumA (n : ℕ) : PowerSeries.coeff n (upwardSkewSumA R) =
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewA R k) := PowerSeries.coeff_mk n _

/-- Specialization $C(1) = \sum_{k \ge 0} c_k(z) \in R[\![X]\!]$ of the upward-shifted system. -/
noncomputable def upwardSkewSumC : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewC R k)
/-- Definitional expansion of `upwardSkewSumC`. -/
theorem upwardSkewSumC_def : upwardSkewSumC R = PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewC R k) := by rfl
/-- Degree-`n` coefficient of `upwardSkewSumC R`. -/
@[simp, grind =] theorem coeff_upwardSkewSumC (n : ℕ) : PowerSeries.coeff n (upwardSkewSumC R) =
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (upwardSkewC R k) := PowerSeries.coeff_mk n _

/-- Bivariate top-layer series $A(u) = \sum_{k \ge 0} u^k a_k(z) \in (R[\![X]\!])[\![X]\!]$. -/
noncomputable def upwardBivarA : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (upwardSkewA R)
/-- Definitional expansion of `upwardBivarA`. -/
theorem upwardBivarA_def : upwardBivarA R = PowerSeries.mk (upwardSkewA R) := by rfl
/-- Level-`k` coefficient of `upwardBivarA R`. -/
@[simp, grind =] theorem coeff_upwardBivarA (k : ℕ) :
    PowerSeries.coeff k (upwardBivarA R) = upwardSkewA R k := PowerSeries.coeff_mk k _

/-- Bivariate middle-layer series $B(u) = \sum_{k \ge 0} u^k b_k(z) \in (R[\![X]\!])[\![X]\!]$. -/
noncomputable def upwardBivarB : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (upwardSkewB R)
/-- Definitional expansion of `upwardBivarB`. -/
theorem upwardBivarB_def : upwardBivarB R = PowerSeries.mk (upwardSkewB R) := by rfl
/-- Level-`k` coefficient of `upwardBivarB R`. -/
@[simp, grind =] theorem coeff_upwardBivarB (k : ℕ) :
    PowerSeries.coeff k (upwardBivarB R) = upwardSkewB R k := PowerSeries.coeff_mk k _

/-- Bivariate bottom-layer series $C(u) = \sum_{k \ge 0} u^k c_k(z) \in (R[\![X]\!])[\![X]\!]$. -/
noncomputable def upwardBivarC : (R⟦X⟧)⟦X⟧ := PowerSeries.mk (upwardSkewC R)
/-- Definitional expansion of `upwardBivarC`. -/
theorem upwardBivarC_def : upwardBivarC R = PowerSeries.mk (upwardSkewC R) := by rfl
/-- Level-`k` coefficient of `upwardBivarC R`. -/
@[simp, grind =] theorem coeff_upwardBivarC (k : ℕ) :
    PowerSeries.coeff k (upwardBivarC R) = upwardSkewC R k := PowerSeries.coeff_mk k _

end BivariatePowerSeries

section BivariateFunctionalEquations

private lemma one_sub_X_mul_sum_geom {R : Type*} [CommRing R] (g S : R⟦X⟧)
    (hS : ∀ n : ℕ, PowerSeries.coeff n S =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n ((PowerSeries.X * g) ^ k)) :
    (1 - PowerSeries.X * g) * S = 1 := by
  let w : R⟦X⟧ := PowerSeries.X * g
  have hgeom : ∀ m : ℕ, (1 - w) * (∑ k ∈ Finset.range (m + 1), w ^ k) = 1 - w ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  ext n; let T : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1), w ^ k
  have hdiff : ∀ i ≤ n, PowerSeries.coeff i (S - T) = 0 := by
    intro i hi; rw [map_sub, hS i, map_sum]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hi)
    have hvan : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (i + 1) →
        PowerSeries.coeff i (w ^ k) = 0 := by
      intro k _ hk; have hik : i < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      have hwk : w ^ k = PowerSeries.X ^ k * g ^ k := by dsimp [w]; ring
      rw [hwk, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [← Finset.sum_subset hsub hvan, sub_self]
  have hmul0 : PowerSeries.coeff n ((1 - w) * (S - T)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hdiff (n - i) (Nat.sub_le n i), mul_zero]
  have hsplit : (1 - w) * S = (1 - w) * T + (1 - w) * (S - T) := by ring
  have hwn : w ^ (n + 1) = PowerSeries.X ^ (n + 1) * g ^ (n + 1) := by dsimp [w]; ring
  change PowerSeries.coeff n ((1 - w) * S) = PowerSeries.coeff n 1
  rw [hsplit, map_add, hmul0, add_zero, hgeom n, map_sub, hwn,
    PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), sub_zero]

/-- Formal power series identity `(1 - X) * (A(1) - C(1)) = 1` in `R⟦X⟧`. -/
theorem one_sub_X_mul_upwardSkewSumA_sub_C (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * (upwardSkewSumA R - upwardSkewSumC R) = 1 := by
  have h := one_sub_X_mul_sum_geom (1 : R⟦X⟧) (upwardSkewSumA R - upwardSkewSumC R) fun n ↦ by
    rw [map_sub, coeff_upwardSkewSumA, coeff_upwardSkewSumC, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← map_sub, upwardSkewA_sub_upwardSkewC, mul_one]
  simpa only [mul_one] using h

/-- Formal power series identity `(1 - X * s₂) * (A(1) + C(1)) = 1` in `R⟦X⟧`. -/
theorem one_sub_X_mul_paperSkewRootSub_mul_upwardSkewSumA_add_C
    (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (1 - PowerSeries.X * paperSkewRootSub R) * (upwardSkewSumA R + upwardSkewSumC R) = 1 := by
  refine one_sub_X_mul_sum_geom (paperSkewRootSub R) (upwardSkewSumA R + upwardSkewSumC R)
    fun n ↦ ?_
  rw [map_add, coeff_upwardSkewSumA, coeff_upwardSkewSumC, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← map_add, upwardSkewA_add_upwardSkewC, mul_pow]

private lemma upwardSkewB_zero_eq (R : Type*) [Ring R] :
    upwardSkewB R 0 =
      PowerSeries.X * (upwardSkewSumA R - 1) + PowerSeries.X * upwardSkewSumC R := by
  ext n; cases n with
  | zero =>
    rw [coeff_zero_upwardSkewB, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, zero_mul, add_zero]
  | succ n =>
    rw [coeff_succ_upwardSkewB, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      map_sub, coeff_upwardSkewSumA, coeff_upwardSkewSumC]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Nat.zero_add, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      upwardSkewA_zero, upwardSkewC_zero, map_zero, zero_add, add_sub_cancel_left,
      Finset.sum_add_distrib]

variable (R : Type*) [CommRing R]

private lemma comm_C_X_mul (F : (R⟦X⟧)⟦X⟧) :
    PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * F =
      PowerSeries.X * (PowerSeries.C PowerSeries.X * F) := by ring

/-- Bivariate functional equation $A(u) = 1 + z u A(u) + z u B(u)$ in `(R⟦X⟧)⟦X⟧`. -/
theorem upwardBivarA_eq :
    upwardBivarA R = 1 + PowerSeries.C PowerSeries.X * PowerSeries.X * upwardBivarA R +
      PowerSeries.C PowerSeries.X * PowerSeries.X * upwardBivarB R := by
  rw [comm_C_X_mul, comm_C_X_mul]; refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [coeff_upwardBivarA, upwardSkewA_zero]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_upwardBivarA, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_upwardBivarA, coeff_upwardBivarB, upwardSkewA_succ]

/-- Bivariate geometric-sum equation $(1 - u) B(u) = z (A(1) - A(u)) + z (C(1) - C(u))$ in
`(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_upwardBivarB :
    (1 - PowerSeries.X) * upwardBivarB R =
      PowerSeries.C PowerSeries.X * (PowerSeries.C (upwardSkewSumA R) - upwardBivarA R) +
        PowerSeries.C PowerSeries.X * (PowerSeries.C (upwardSkewSumC R) - upwardBivarC R) := by
  rw [show (1 - PowerSeries.X) * upwardBivarB R = upwardBivarB R - PowerSeries.X * upwardBivarB R
    by ring]
  refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [map_sub, coeff_upwardBivarB, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sub,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_upwardBivarA, coeff_upwardBivarC,
      upwardSkewA_zero, upwardSkewC_zero, sub_zero, upwardSkewB_zero_eq]
  | succ k =>
    have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [map_sub, coeff_upwardBivarB, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C, hk0, ↓reduceIte, zero_sub,
      coeff_upwardBivarA, coeff_upwardBivarC]
    linear_combination -upwardSkewB_sub_succ R k

/-- Bivariate functional equation $C(u) = z u B(u) + z u C(u)$ in `(R⟦X⟧)⟦X⟧`. -/
theorem upwardBivarC_eq :
    upwardBivarC R = PowerSeries.C PowerSeries.X * PowerSeries.X * upwardBivarB R +
      PowerSeries.C PowerSeries.X * PowerSeries.X * upwardBivarC R := by
  rw [comm_C_X_mul, comm_C_X_mul]; refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [coeff_upwardBivarC, upwardSkewC_zero]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_upwardBivarC, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_upwardBivarB, coeff_upwardBivarC,
      upwardSkewC_succ]

/-- Difference identity `(1 - z u) * (A(u) - C(u)) = 1` in `(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_u_mul_upwardBivarA_sub_C :
    (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * (upwardBivarA R - upwardBivarC R) = 1 := by
  linear_combination upwardBivarA_eq R - upwardBivarC_eq R

end BivariateFunctionalEquations

section BivariateLaurentDefs

variable (K : Type*) [Semiring K]

/-- Outer indeterminate $u = \mathrm{single}\;1\;1 \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$. -/
noncomputable def upwardLaurentU : LaurentSeries (K⸨X⸩) := HahnSeries.single 1 1
/-- Definitional expansion of `upwardLaurentU`. -/
theorem upwardLaurentU_def : upwardLaurentU K = HahnSeries.single 1 1 := by rfl

/-- Inner indeterminate $z = C(\mathrm{laurentZ}\;K) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$. -/
noncomputable def upwardLaurentZ : LaurentSeries (K⸨X⸩) := HahnSeries.C (laurentZ K)
/-- Definitional expansion of `upwardLaurentZ`. -/
theorem upwardLaurentZ_def : upwardLaurentZ K = HahnSeries.C (laurentZ K) := by rfl

/-- Canonical ring homomorphism `(K⟦X⟧)⟦X⟧ →+* LaurentSeries (K⸨X⸩)` for the upward-shifted
bivariate model. -/
noncomputable def upwardOfBivarPowerSeries : (K⟦X⟧)⟦X⟧ →+* LaurentSeries (K⸨X⸩) :=
  (HahnSeries.ofPowerSeries ℤ (K⸨X⸩)).comp (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
/-- Definitional expansion of `upwardOfBivarPowerSeries`. -/
theorem upwardOfBivarPowerSeries_def : upwardOfBivarPowerSeries K =
    (HahnSeries.ofPowerSeries ℤ (K⸨X⸩)).comp
      (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)) := by rfl
/-- `upwardOfBivarPowerSeries K` maps the outer indeterminate `X` to `upwardLaurentU K`. -/
@[simp, grind =] theorem upwardOfBivarPowerSeries_X :
    upwardOfBivarPowerSeries K PowerSeries.X = upwardLaurentU K := by
  simp [upwardOfBivarPowerSeries_def, upwardLaurentU_def]

/-- Bivariate Laurent generating series $A(u) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$. -/
noncomputable def upwardLaurentBivarA : LaurentSeries (K⸨X⸩) :=
  upwardOfBivarPowerSeries K (upwardBivarA K)
/-- Definitional expansion of `upwardLaurentBivarA`. -/
theorem upwardLaurentBivarA_def :
    upwardLaurentBivarA K = upwardOfBivarPowerSeries K (upwardBivarA K) := by rfl
/-- Non-negative `u`-coefficient of `upwardLaurentBivarA K`. -/
@[simp, grind =] theorem coeff_natCast_upwardLaurentBivarA (k : ℕ) :
    (upwardLaurentBivarA K).coeff (k : ℤ) = ((upwardSkewA K k : K⟦X⟧) : K⸨X⸩) := by
  rw [upwardLaurentBivarA_def, upwardOfBivarPowerSeries_def, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, coeff_upwardBivarA]

/-- Bivariate Laurent generating series $B(u) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$. -/
noncomputable def upwardLaurentBivarB : LaurentSeries (K⸨X⸩) :=
  upwardOfBivarPowerSeries K (upwardBivarB K)
/-- Definitional expansion of `upwardLaurentBivarB`. -/
theorem upwardLaurentBivarB_def :
    upwardLaurentBivarB K = upwardOfBivarPowerSeries K (upwardBivarB K) := by rfl
/-- Non-negative `u`-coefficient of `upwardLaurentBivarB K`. -/
@[simp, grind =] theorem coeff_natCast_upwardLaurentBivarB (k : ℕ) :
    (upwardLaurentBivarB K).coeff (k : ℤ) = ((upwardSkewB K k : K⟦X⟧) : K⸨X⸩) := by
  rw [upwardLaurentBivarB_def, upwardOfBivarPowerSeries_def, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, coeff_upwardBivarB]

/-- Bivariate Laurent generating series $C(u) \in \mathrm{LaurentSeries}\;(K(\!(X)\!))$. -/
noncomputable def upwardLaurentBivarC : LaurentSeries (K⸨X⸩) :=
  upwardOfBivarPowerSeries K (upwardBivarC K)
/-- Definitional expansion of `upwardLaurentBivarC`. -/
theorem upwardLaurentBivarC_def :
    upwardLaurentBivarC K = upwardOfBivarPowerSeries K (upwardBivarC K) := by rfl
/-- Non-negative `u`-coefficient of `upwardLaurentBivarC K`. -/
@[simp, grind =] theorem coeff_natCast_upwardLaurentBivarC (k : ℕ) :
    (upwardLaurentBivarC K).coeff (k : ℤ) = ((upwardSkewC K k : K⟦X⟧) : K⸨X⸩) := by
  rw [upwardLaurentBivarC_def, upwardOfBivarPowerSeries_def, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, coeff_upwardBivarC]

end BivariateLaurentDefs

/-- `upwardOfBivarPowerSeries K` maps scalar power series via `HahnSeries.C`. -/
@[simp, grind =]
theorem upwardOfBivarPowerSeries_C {K : Type*} [CommSemiring K] (f : K⟦X⟧) :
    upwardOfBivarPowerSeries K (PowerSeries.C f) = HahnSeries.C ((f : K⟦X⟧) : K⸨X⸩) := by
  simp [upwardOfBivarPowerSeries_def]

section BivariateLaurentField

variable (K : Type*) [Field K]

private lemma one_sub_C_mul_upwardLaurentU_ne_zero (c : K⸨X⸩) :
    1 - HahnSeries.C c * upwardLaurentU K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  have h1 : (1 : LaurentSeries (K⸨X⸩)).coeff 0 = 1 := by rw [← HahnSeries.C_one]; simp
  have hcu : (HahnSeries.C c * upwardLaurentU K).coeff 0 = 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, upwardLaurentU_def,
      HahnSeries.coeff_single_of_ne zero_ne_one, smul_zero]
  rw [HahnSeries.coeff_sub', Pi.sub_apply, h1, hcu, sub_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

private lemma upwardLaurentU_sub_C_ne_zero (c : K⸨X⸩) :
    upwardLaurentU K - HahnSeries.C c ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 1) h; simp [upwardLaurentU_def] at hc

/-- Non-vanishing of `1 - laurentZ K` in `K⸨X⸩`. -/
theorem one_sub_laurentZ_ne_zero : 1 - laurentZ K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : K⸨X⸩ ↦ x.coeff 0) h
  have h1 : (1 : K⸨X⸩).coeff 0 = 1 := by rw [← HahnSeries.C_one]; simp
  have hz : (laurentZ K).coeff 0 = 0 := by
    rw [laurentZ_eq_single, HahnSeries.coeff_single_of_ne zero_ne_one]
  rw [HahnSeries.coeff_sub', Pi.sub_apply, h1, hz, sub_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- Non-vanishing of `upwardLaurentZ K` in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentZ_ne_zero : upwardLaurentZ K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  simp only [upwardLaurentZ_def, HahnSeries.C_apply, HahnSeries.coeff_single_same,
    HahnSeries.coeff_zero] at hc
  exact laurentZ_ne_zero K hc

/-- Non-vanishing of `upwardLaurentU K` in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentU_ne_zero : upwardLaurentU K ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 1) h; simp [upwardLaurentU_def] at hc

/-- Non-vanishing of `1 - upwardLaurentU K` in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_upwardLaurentU_ne_zero : 1 - upwardLaurentU K ≠ 0 := by
  simpa only [map_one, one_mul] using one_sub_C_mul_upwardLaurentU_ne_zero K 1

/-- Non-vanishing of `1 - upwardLaurentZ K * upwardLaurentU K` in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_upwardLaurentZ_mul_upwardLaurentU_ne_zero :
    1 - upwardLaurentZ K * upwardLaurentU K ≠ 0 := by
  rw [upwardLaurentZ_def]; exact one_sub_C_mul_upwardLaurentU_ne_zero K (laurentZ K)

/-- Non-vanishing of `-1 + upwardLaurentZ K * upwardLaurentU K` in `LaurentSeries (K⸨X⸩)`. -/
theorem neg_one_add_upwardLaurentZ_mul_upwardLaurentU_ne_zero :
    -1 + upwardLaurentZ K * upwardLaurentU K ≠ 0 := by
  rw [show -1 + upwardLaurentZ K * upwardLaurentU K = -(1 - upwardLaurentZ K * upwardLaurentU K)
    by ring]
  exact neg_ne_zero.mpr (one_sub_upwardLaurentZ_mul_upwardLaurentU_ne_zero K)

private lemma upwardLaurentBivarA_eq_aux :
    upwardLaurentBivarA K =
      1 + upwardLaurentZ K * upwardLaurentU K * upwardLaurentBivarA K +
        upwardLaurentZ K * upwardLaurentU K * upwardLaurentBivarB K := by
  simpa only [map_add, map_mul, map_one, upwardOfBivarPowerSeries_X, upwardOfBivarPowerSeries_C,
    ← laurentZ_def, ← upwardLaurentZ_def, ← upwardLaurentBivarA_def, ← upwardLaurentBivarB_def]
    using congrArg (upwardOfBivarPowerSeries K) (upwardBivarA_eq K)

private lemma one_sub_upwardLaurentU_mul_B_aux :
    (1 - upwardLaurentU K) * upwardLaurentBivarB K =
      upwardLaurentZ K *
          (HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) - upwardLaurentBivarA K) +
        upwardLaurentZ K *
          (HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) - upwardLaurentBivarC K) := by
  simpa only [map_add, map_sub, map_mul, map_one, upwardOfBivarPowerSeries_X,
    upwardOfBivarPowerSeries_C, ← laurentZ_def, ← upwardLaurentZ_def, ← upwardLaurentBivarA_def,
    ← upwardLaurentBivarB_def, ← upwardLaurentBivarC_def]
    using congrArg (upwardOfBivarPowerSeries K) (one_sub_X_mul_upwardBivarB K)

private lemma upwardLaurentBivarC_eq_aux :
    upwardLaurentBivarC K =
      upwardLaurentZ K * upwardLaurentU K * upwardLaurentBivarB K +
        upwardLaurentZ K * upwardLaurentU K * upwardLaurentBivarC K := by
  simpa only [map_add, map_mul, upwardOfBivarPowerSeries_X, upwardOfBivarPowerSeries_C,
    ← laurentZ_def, ← upwardLaurentZ_def, ← upwardLaurentBivarB_def, ← upwardLaurentBivarC_def]
    using congrArg (upwardOfBivarPowerSeries K) (upwardBivarC_eq K)

/-- Rational bivariate middle-layer equation
$B(u) = \frac{z}{1 - u}(A(1) - A(u)) + \frac{z}{1 - u}(C(1) - C(u))$ in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivarB_eq_div :
    upwardLaurentBivarB K =
      (upwardLaurentZ K / (1 - upwardLaurentU K)) *
          (HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) - upwardLaurentBivarA K) +
        (upwardLaurentZ K / (1 - upwardLaurentU K)) *
          (HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) - upwardLaurentBivarC K) := by
  have hu := one_sub_upwardLaurentU_ne_zero K
  apply mul_left_cancel₀ hu; field_simp [hu]; linear_combination one_sub_upwardLaurentU_mul_B_aux K

/-- Bivariate difference identity $A(u) - C(u) = \frac{1}{1 - z u}$ in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivarA_sub_C_eq_inv :
    upwardLaurentBivarA K - upwardLaurentBivarC K =
      1 / (1 - upwardLaurentZ K * upwardLaurentU K) := by
  rw [eq_div_iff (one_sub_upwardLaurentZ_mul_upwardLaurentU_ne_zero K)]
  have h := congrArg (upwardOfBivarPowerSeries K) (one_sub_X_mul_u_mul_upwardBivarA_sub_C K)
  simp only [map_mul, map_sub, map_one, upwardOfBivarPowerSeries_X, upwardOfBivarPowerSeries_C,
    ← laurentZ_def, ← upwardLaurentZ_def, ← upwardLaurentBivarA_def,
    ← upwardLaurentBivarC_def] at h
  linear_combination h

/-- Boundary difference identity $A(1) - C(1) = \frac{1}{1 - z}$ in `K⸨X⸩`. -/
theorem coe_upwardSkewSumA_sub_C :
    ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) - ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) =
      1 / (1 - laurentZ K) := by
  rw [eq_div_iff (one_sub_laurentZ_ne_zero K)]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (one_sub_X_mul_upwardSkewSumA_sub_C K)
  simp only [map_mul, map_sub, map_one, ← laurentZ_def] at h; linear_combination h

end BivariateLaurentField

section BivariateLaurentIdentities

variable (K : Type*) [Field K] [CharZero K]

private lemma two_laurent_ne_zero : (2 : K⸨X⸩) ≠ 0 :=
  left_ne_zero_of_mul (two_mul_laurentZ_ne_zero K)

/-- Non-vanishing of the quadratic kernel `z u^2 + 2 z^2 u - z u - u + 1` in
`LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurent_kernel_ne_zero :
    upwardLaurentZ K * (upwardLaurentU K) ^ 2 + 2 * (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
      upwardLaurentZ K * upwardLaurentU K - upwardLaurentU K + 1 ≠ 0 := by
  rw [upwardLaurentZ_def, paperSkewLaurent_bivariate_kernel_factorization (upwardLaurentU K),
    ← upwardLaurentZ_def]
  exact mul_ne_zero (mul_ne_zero (upwardLaurentZ_ne_zero K) (upwardLaurentU_sub_C_ne_zero K _))
    (upwardLaurentU_sub_C_ne_zero K _)

/-- Non-vanishing of `1 - z s₂` in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_upwardLaurentZ_mul_paperSkewLaurentRootSub_ne_zero :
    1 - upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun x : LaurentSeries (K⸨X⸩) ↦ x.coeff 0) h
  have hrew : 1 - upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K) =
      HahnSeries.C (1 - laurentZ K * paperSkewLaurentRootSub K) := by simp [upwardLaurentZ_def]
  rw [hrew, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
  exact one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K hc

/-- Non-vanishing of `1 - u z s₂` in `LaurentSeries (K⸨X⸩)`. -/
theorem one_sub_upwardLaurentU_mul_Z_mul_paperSkewLaurentRootSub_ne_zero :
    1 - upwardLaurentU K * upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K) ≠ 0 := by
  have hrew : 1 - upwardLaurentU K * upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K) =
      1 - HahnSeries.C (laurentZ K * paperSkewLaurentRootSub K) * upwardLaurentU K := by
    rw [map_mul, ← upwardLaurentZ_def]; ring
  rw [hrew]; exact one_sub_C_mul_upwardLaurentU_ne_zero K _

/-- Rational expression for $A(u)$ in terms of $A(1)$ and $C(1)$ in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivarA_eq_rational :
    upwardLaurentBivarA K =
      ((upwardLaurentZ K) ^ 3 * (upwardLaurentU K) ^ 2 *
          HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
        (upwardLaurentZ K) ^ 3 * (upwardLaurentU K) ^ 2 *
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) -
        upwardLaurentZ K * (upwardLaurentU K) ^ 2 -
        (upwardLaurentZ K) ^ 2 * upwardLaurentU K *
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) -
        (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
        (upwardLaurentZ K) ^ 2 * upwardLaurentU K *
          HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
        upwardLaurentZ K * upwardLaurentU K + upwardLaurentU K - 1) /
      ((-1 + upwardLaurentZ K * upwardLaurentU K) *
        (upwardLaurentZ K * (upwardLaurentU K) ^ 2 +
          2 * (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
          upwardLaurentZ K * upwardLaurentU K - upwardLaurentU K + 1)) := by
  rw [eq_div_iff (mul_ne_zero (neg_one_add_upwardLaurentZ_mul_upwardLaurentU_ne_zero K)
    (upwardLaurent_kernel_ne_zero K))]
  let z := upwardLaurentZ K; let u := upwardLaurentU K
  linear_combination (-u ^ 2 * z - u * z ^ 2 + u * z + u - 1) * upwardLaurentBivarA_eq_aux K +
    (u * z * (u * z - 1)) * one_sub_upwardLaurentU_mul_B_aux K +
    (u * z ^ 2) * upwardLaurentBivarC_eq_aux K

/-- Rational expression for $B(u)$ in terms of $A(1)$ and $C(1)$ in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivarB_eq_rational :
    upwardLaurentBivarB K =
      -((-HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) -
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) +
          upwardLaurentZ K * upwardLaurentU K *
            HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
          upwardLaurentZ K * upwardLaurentU K *
            HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) + 1) *
        upwardLaurentZ K) /
      (upwardLaurentZ K * (upwardLaurentU K) ^ 2 +
        2 * (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
        upwardLaurentZ K * upwardLaurentU K - upwardLaurentU K + 1) := by
  rw [eq_div_iff (upwardLaurent_kernel_ne_zero K)]
  let z := upwardLaurentZ K; let u := upwardLaurentU K
  linear_combination (-z) * upwardLaurentBivarA_eq_aux K +
    (1 - u * z) * one_sub_upwardLaurentU_mul_B_aux K + (-z) * upwardLaurentBivarC_eq_aux K

/-- Rational expression for $C(u)$ in terms of $A(1)$ and $C(1)$ in `LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivarC_eq_rational :
    upwardLaurentBivarC K =
      ((upwardLaurentZ K) ^ 2 * upwardLaurentU K *
        (-HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) -
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) +
          upwardLaurentZ K * upwardLaurentU K *
            HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
          upwardLaurentZ K * upwardLaurentU K *
            HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) + 1)) /
      ((-1 + upwardLaurentZ K * upwardLaurentU K) *
        (upwardLaurentZ K * (upwardLaurentU K) ^ 2 +
          2 * (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
          upwardLaurentZ K * upwardLaurentU K - upwardLaurentU K + 1)) := by
  rw [eq_div_iff (mul_ne_zero (neg_one_add_upwardLaurentZ_mul_upwardLaurentU_ne_zero K)
    (upwardLaurent_kernel_ne_zero K))]
  let z := upwardLaurentZ K; let u := upwardLaurentU K
  linear_combination (u * z ^ 2) * upwardLaurentBivarA_eq_aux K +
    (u * z * (u * z - 1)) * one_sub_upwardLaurentU_mul_B_aux K +
    (-u ^ 2 * z - u * z ^ 2 + u * z + u - 1) * upwardLaurentBivarC_eq_aux K

private lemma coe_upwardSkewSumA_add_C :
    ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) + ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) =
      1 / (1 - laurentZ K * paperSkewLaurentRootSub K) := by
  rw [eq_div_iff (one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K)]
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (one_sub_X_mul_paperSkewRootSub_mul_upwardSkewSumA_add_C K)
  simp only [map_mul, map_add, map_sub, map_one, ← laurentZ_def, coe_paperSkewRootSub] at h
  linear_combination h

/-- Partial-fraction closed form $A(1) = \frac{1}{2(1 - z)} + \frac{1}{2(1 - z s_2)}$ in
`K⸨X⸩`. -/
theorem coe_upwardSkewSumA_eq :
    ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) =
      1 / (2 * (1 - laurentZ K)) + 1 / (2 * (1 - laurentZ K * paperSkewLaurentRootSub K)) := by
  have h2 := two_laurent_ne_zero K; have h1z := one_sub_laurentZ_ne_zero K
  have h1s := one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K
  apply mul_left_cancel₀ h2
  have hcomb : 2 * ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) =
      1 / (1 - laurentZ K) + 1 / (1 - laurentZ K * paperSkewLaurentRootSub K) := by
    linear_combination coe_upwardSkewSumA_sub_C K + coe_upwardSkewSumA_add_C K
  rw [hcomb]; field_simp [h2, h1z, h1s]

/-- Combined rational closed form $A(1) = \frac{-s_2 z + 2 - z}{2(1 - s_2 z)(1 - z)}$ in
`K⸨X⸩`. -/
theorem coe_upwardSkewSumA_eq_div :
    ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) =
      (-paperSkewLaurentRootSub K * laurentZ K + 2 - laurentZ K) /
        (2 * (1 - paperSkewLaurentRootSub K * laurentZ K) * (1 - laurentZ K)) := by
  rw [coe_upwardSkewSumA_eq]
  have h2 := two_laurent_ne_zero K; have h1z := one_sub_laurentZ_ne_zero K
  have h1s := one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K
  have h1s' : 1 - paperSkewLaurentRootSub K * laurentZ K ≠ 0 := by rwa [mul_comm]
  field_simp [h2, h1z, h1s, h1s']; ring

/-- Partial-fraction closed form $C(1) = -\frac{1}{2(1 - z)} + \frac{1}{2(1 - z s_2)}$ in
`K⸨X⸩`. -/
theorem coe_upwardSkewSumC_eq :
    ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) =
      -(1 / (2 * (1 - laurentZ K))) + 1 / (2 * (1 - laurentZ K * paperSkewLaurentRootSub K)) := by
  have h2 := two_laurent_ne_zero K; have h1z := one_sub_laurentZ_ne_zero K
  have h1s := one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K
  apply mul_left_cancel₀ h2
  have hcomb : 2 * ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩) =
      -(1 / (1 - laurentZ K)) + 1 / (1 - laurentZ K * paperSkewLaurentRootSub K) := by
    linear_combination coe_upwardSkewSumA_add_C K - coe_upwardSkewSumA_sub_C K
  rw [hcomb]; field_simp [h2, h1z, h1s]

private lemma upwardLaurentBivar_sum_eq_div :
    upwardLaurentBivarA K + upwardLaurentBivarB K + upwardLaurentBivarC K =
      ((HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩)) *
        upwardLaurentU K * (upwardLaurentZ K) ^ 2 +
        (HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
          HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩)) *
        upwardLaurentZ K - upwardLaurentU K - upwardLaurentZ K + 1) /
      (upwardLaurentZ K * (upwardLaurentU K) ^ 2 +
        2 * (upwardLaurentZ K) ^ 2 * upwardLaurentU K -
        upwardLaurentZ K * upwardLaurentU K - upwardLaurentU K + 1) := by
  rw [eq_div_iff (upwardLaurent_kernel_ne_zero K)]
  let z := upwardLaurentZ K; let u := upwardLaurentU K
  linear_combination (1 - u - z) * upwardLaurentBivarA_eq_aux K +
    (1 + u * z) * one_sub_upwardLaurentU_mul_B_aux K +
    (1 - u - z) * upwardLaurentBivarC_eq_aux K

/-- Closed rational form for the total bivariate series
$A(u) + B(u) + C(u) = \frac{s_2(1 - z^2 - z s_2)}{(1 - z s_2)(1 - u z s_2)}$ in
`LaurentSeries (K⸨X⸩)`. -/
theorem upwardLaurentBivar_sum_eq :
    upwardLaurentBivarA K + upwardLaurentBivarB K + upwardLaurentBivarC K =
      HahnSeries.C (paperSkewLaurentRootSub K) *
          (1 - (upwardLaurentZ K) ^ 2 -
            upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K)) /
        ((1 - upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K)) *
          (1 - upwardLaurentU K * upwardLaurentZ K *
            HahnSeries.C (paperSkewLaurentRootSub K))) := by
  rw [upwardLaurentBivar_sum_eq_div,
    div_eq_div_iff (upwardLaurent_kernel_ne_zero K)
      (mul_ne_zero (one_sub_upwardLaurentZ_mul_paperSkewLaurentRootSub_ne_zero K)
        (one_sub_upwardLaurentU_mul_Z_mul_paperSkewLaurentRootSub_ne_zero K))]
  have hAC :
      (1 - upwardLaurentZ K * HahnSeries.C (paperSkewLaurentRootSub K)) *
          (HahnSeries.C ((upwardSkewSumA K : K⟦X⟧) : K⸨X⸩) +
            HahnSeries.C ((upwardSkewSumC K : K⟦X⟧) : K⸨X⸩)) = 1 := by
    have h0 := congrArg (HahnSeries.ofPowerSeries ℤ K)
      (one_sub_X_mul_paperSkewRootSub_mul_upwardSkewSumA_add_C K)
    simpa only [map_mul, map_add, map_sub, map_one, ← laurentZ_def, ← upwardLaurentZ_def,
      coe_paperSkewRootSub] using congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) h0
  have hQ :
      upwardLaurentZ K * (HahnSeries.C (paperSkewLaurentRootSub K)) ^ 2 +
        (2 * (upwardLaurentZ K) ^ 2 - upwardLaurentZ K - 1) *
          HahnSeries.C (paperSkewLaurentRootSub K) + 1 = 0 := by
    have h0 := congrArg (HahnSeries.ofPowerSeries ℤ K) (paperSkewRootSub_quadratic K)
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, ← laurentZ_def,
      ← upwardLaurentZ_def, coe_paperSkewRootSub] using
      congrArg (HahnSeries.C (Γ := ℤ) (R := K⸨X⸩)) h0
  let z := upwardLaurentZ K; let u := upwardLaurentU K
  let s₂ := HahnSeries.C (Γ := ℤ) (paperSkewLaurentRootSub K)
  linear_combination (u * z ^ 2 + z) * (1 - u * z * s₂) * hAC + (u * z ^ 2 - u + 1) * hQ

/-- Level-`k` coefficient extraction of `upwardLaurentBivarA K + upwardLaurentBivarB K +
upwardLaurentBivarC K` in `K⸨X⸩`. -/
theorem coeff_natCast_upwardLaurentBivar_sum_eq (k : ℕ) :
    (upwardLaurentBivarA K + upwardLaurentBivarB K + upwardLaurentBivarC K).coeff (k : ℤ) =
      (laurentZ K) ^ k * (paperSkewLaurentRootSub K) ^ (k + 1) *
          (1 - (laurentZ K) ^ 2 - laurentZ K * paperSkewLaurentRootSub K) /
        (1 - laurentZ K * paperSkewLaurentRootSub K) := by
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_natCast_upwardLaurentBivarA,
    coeff_natCast_upwardLaurentBivarB, coeff_natCast_upwardLaurentBivarC, ← map_add, ← map_add,
    upwardSkew_sum_eq_paperSkewFormulaSeries,
    eq_div_iff (one_sub_laurentZ_mul_paperSkewLaurentRootSub_ne_zero K)]
  have hU := isUnit_one_sub_X_mul_paperSkewRootSub K
  have hmul : paperSkewFormulaSeries K k * (1 - PowerSeries.X * paperSkewRootSub K) =
      PowerSeries.X ^ k * (paperSkewRootSub K) ^ (k + 1) *
        (1 - PowerSeries.X ^ 2 - PowerSeries.X * paperSkewRootSub K) := by
    rw [paperSkewFormulaSeries_def, mul_assoc, mul_comm (↑(hU.unit⁻¹) : K⟦X⟧),
      IsUnit.mul_val_inv, mul_one]
  simpa only [map_mul, map_sub, map_pow, map_one, ← laurentZ_def, coe_paperSkewRootSub] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) hmul

end BivariateLaurentIdentities

end Papers.arxiv_2202_10205
