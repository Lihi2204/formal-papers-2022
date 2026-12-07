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

public import Papers.arxiv_2202_10205.SkewDefs
public import Papers.arxiv_2202_10205.QuadraticKernel

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Skew Dyck Paths with Air Pockets: Generating Functions, Cubic Kernel, and Errata

Complete formalization of Section 4 (*Skew Dyck paths with air pockets*) of Helmut Prodinger,
*Partial Dyck paths with Air Pockets* (`arXiv:2202.10205v2`), proved under standard Lean axioms:

1. **Closed-form level generating functions**: exact closed forms for $a_k(z)$, $b_k(z)$, $c_k(z)$,
   and $a_k(z) + b_k(z) + c_k(z)$ in `R⟦X⟧` via `skewKernelRoot R`, Laurent-series forms in `K⸨X⸩`
   with non-vanishing denominator guard, exact level-`0` counts for `n = 7..11`, and the degree-`12`
   polynomial truncation of `skewAirPocketSeries R 0`.
2. **Repaired bivariate generating functions and cubic kernel method**: `u = 1` layer sums
   `skewSumA`, `skewSumB`, `skewSumC`, bivariate series `skewBivarA`, `skewBivarB`, `skewBivarC` in
   `(R⟦X⟧)⟦X⟧`, repaired bivariate equations, cubic kernel equation and factorization, and closed
   forms.
3. **Genuine-carrier counterexamples**: explicit four-step witness `skewBotWitnessFourZero` proving
   `skewBotCount 4 0 = 1`, disproving $C(u) = z u B(u) + z u C(u)$, $A(u) - C(u) = (1 - z u)^{-1}$,
   the printed level-`0` series and `[z^5] = 7`, and the monic kernel factorization.

## Main declarations

* `skewBotFactor`, `skewBotFactor_mul_one_sub_X_sq`, `skewTopSeries_eq_pow`,
  `skewMidSeries_eq_pow_mul_sub`, `skewBotSeries_eq_pow_mul_factor`,
  `skewBotSeries_mul_one_sub_X_sq`, `skewAirPocketSeries_mul_one_sub_X_sq`,
  `skewAirPocketSeries_eq_closed`, `one_sub_laurentZ_sq_mul_skewKernelRoot_ne_zero`,
  `coe_skewTopSeries_eq`, `coe_skewMidSeries_eq`, `coe_skewBotSeries_eq_div`,
  `coe_skewAirPocketSeries_eq_div`, `skewAirPocketCount_seven_zero` through
  `skewAirPocketCount_eleven_zero`, `trunc_twelve_skewAirPocketSeries_zero`.
* `skewSumA`, `skewSumB`, `skewSumC`, `one_sub_X_mul_skewKernelRoot_mul_skewSumA`,
  `one_sub_X_mul_skewKernelRoot_mul_skewSumB`, `one_sub_X_mul_skewKernelRoot_mul_skewSumC`,
  `skewBivarA`, `skewBivarB`, `skewBivarC`, `skewBivarA_eq`, `one_sub_X_mul_skewBivarB`,
  `X_mul_skewBivarC`, `skewBivarB_cubic_kernel_eq`, `skewBivar_cubic_kernel_factorization`,
  `one_sub_X_mul_w_mul_u_mul_skewBivarA`, `one_sub_X_mul_w_mul_u_mul_skewBivarB`,
  `one_sub_X_mul_w_mul_u_mul_skewBivarC`, `skewBivar_total_eq`.
* `skewBotWitnessFourZero`, `skewBotCount_four_zero`, `skewBotCount_four_zero_pos`,
  `skewBivarC_ne_paper_eq`, `skewBivarA_sub_skewBivarC_ne_inv`,
  `coeff_five_skewAirPocketSeries_zero_ne_seven`,
  `skewAirPocketSeries_zero_ne_paperSkewFormulaSeries_zero`, `paperSkew_monic_factor_ne_kernel`.

## Source correspondence & errata

* `main.tex`, Section 4 (lines 568–617): repaired bivariate system,
  cubic kernel closed forms, exact level-`0` expansion, and counterexamples to lines 578, 591,
  596, 611, and 616 (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2202_10205

open scoped PowerSeries Polynomial LaurentSeries

/-! ### 1. Exact closed-form level generating series -/

section LevelVanishing
variable (R : Type*) [Semiring R]

private lemma coeff_skewTopSeries_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (skewTopSeries R k) = 0 := by
  have : IsEmpty (SkewAirPocketDyckPath n k) := isEmpty_skewAirPocketDyckPath_of_gt h
  simp [show skewTopCount n k = 0 from by rw [skewTopCount_def]; exact Fintype.card_eq_zero]

private lemma coeff_skewBotSeries_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (skewBotSeries R k) = 0 := by
  have : IsEmpty (SkewAirPocketDyckPath n k) := isEmpty_skewAirPocketDyckPath_of_gt h
  simp [show skewBotCount n k = 0 from by rw [skewBotCount_def]; exact Fintype.card_eq_zero]

private lemma coeff_zero_skewBotSeries (k : ℕ) :
    PowerSeries.coeff 0 (skewBotSeries R k) = 0 := by
  rw [skewBotSeries_eq, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, zero_mul, add_zero]
end LevelVanishing

section ClosedFormPowerSeries
variable (R : Type*) [CommRing R]

/-- Bottom-layer multiplier $z^2 w(z)(w(z) - 1) / (1 - z^2 w(z))$ in `R⟦X⟧`. -/
noncomputable def skewBotFactor : R⟦X⟧ :=
  PowerSeries.X ^ 2 * skewKernelRoot R * (skewKernelRoot R - 1) *
    (↑((isUnit_one_sub_X_sq_mul_skewKernelRoot R).unit⁻¹) : R⟦X⟧)
/-- Definitional expansion of `skewBotFactor`. -/
theorem skewBotFactor_def : skewBotFactor R =
    PowerSeries.X ^ 2 * skewKernelRoot R * (skewKernelRoot R - 1) *
      (↑((isUnit_one_sub_X_sq_mul_skewKernelRoot R).unit⁻¹) : R⟦X⟧) := by rfl

/-- Clearing the denominator `1 - X ^ 2 * skewKernelRoot R` from `skewBotFactor R`. -/
theorem skewBotFactor_mul_one_sub_X_sq :
    skewBotFactor R * (1 - PowerSeries.X ^ 2 * skewKernelRoot R) =
      PowerSeries.X ^ 2 * skewKernelRoot R * (skewKernelRoot R - 1) := by
  let hU := isUnit_one_sub_X_sq_mul_skewKernelRoot R
  rw [skewBotFactor_def, mul_assoc, show (↑(hU.unit⁻¹) : R⟦X⟧) *
    (1 - PowerSeries.X ^ 2 * skewKernelRoot R) = 1 from IsUnit.val_inv_mul hU, mul_one]

/-- The constant term of `skewBotFactor R` is `0`. -/
@[simp, grind =] theorem constantCoeff_skewBotFactor :
    PowerSeries.constantCoeff (skewBotFactor R) = 0 := by rw [skewBotFactor_def]; simp
/-- The degree-`0` coefficient of `skewBotFactor R` is `0`. -/
@[simp] theorem coeff_zero_skewBotFactor : PowerSeries.coeff 0 (skewBotFactor R) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma eq_of_mul_one_sub_X_sq {P Q : R⟦X⟧}
    (h : P * (1 - PowerSeries.X ^ 2 * skewKernelRoot R) =
      Q * (1 - PowerSeries.X ^ 2 * skewKernelRoot R)) : P = Q := by
  let hU := isUnit_one_sub_X_sq_mul_skewKernelRoot R
  calc P = P * (1 - PowerSeries.X ^ 2 * skewKernelRoot R) * (↑(hU.unit⁻¹) : R⟦X⟧) := by
            rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    _ = Q := by rw [h, mul_assoc, IsUnit.mul_val_inv, mul_one]

private lemma skewBotFactor_step_eq (k : ℕ) :
    PowerSeries.X ^ k * (skewKernelRoot R) ^ k * skewBotFactor R =
      PowerSeries.X * (PowerSeries.X ^ (k + 1) * (skewKernelRoot R) ^ (k + 1) *
          (skewKernelRoot R - 1)) +
        PowerSeries.X * (PowerSeries.X ^ (k + 1) * (skewKernelRoot R) ^ (k + 1) *
          skewBotFactor R) :=
  eq_of_mul_one_sub_X_sq R <| by
    linear_combination (PowerSeries.X ^ k * (skewKernelRoot R) ^ k -
      PowerSeries.X ^ (k + 2) * (skewKernelRoot R) ^ (k + 1)) * skewBotFactor_mul_one_sub_X_sq R

private lemma skewMid_telescoping_step_eq (j : ℕ) :
    PowerSeries.X ^ j * (skewKernelRoot R) ^ j * (skewKernelRoot R - 1) -
        PowerSeries.X ^ (j + 1) * (skewKernelRoot R) ^ (j + 1) * (skewKernelRoot R - 1) =
      PowerSeries.X * (PowerSeries.X ^ (j + 1) * (skewKernelRoot R) ^ (j + 1) +
        PowerSeries.X ^ (j + 1) * (skewKernelRoot R) ^ (j + 1) * skewBotFactor R) :=
  eq_of_mul_one_sub_X_sq R <| by
    linear_combination PowerSeries.X ^ j * (skewKernelRoot R) ^ j * skewKernelRoot_factored_eq R -
      PowerSeries.X ^ (j + 2) * (skewKernelRoot R) ^ (j + 1) * skewBotFactor_mul_one_sub_X_sq R

private lemma coeff_lt_add_two_skewMid_closed_eq_zero {d m : ℕ} (hd : d < m + 2) :
    PowerSeries.coeff d
      (PowerSeries.X ^ m * (skewKernelRoot R) ^ m * (skewKernelRoot R - 1)) = 0 := by
  let w := skewKernelRoot R
  let hU : IsUnit ((1 - PowerSeries.X * w) * (1 - PowerSeries.X ^ 2 * w)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [w])
  have hmul : PowerSeries.X ^ m * w ^ m * (w - 1) *
        ((1 - PowerSeries.X * w) * (1 - PowerSeries.X ^ 2 * w)) =
      PowerSeries.X ^ (m + 2) *
        (w ^ (m + 1) * (1 - 2 * PowerSeries.X ^ 2 * w + PowerSeries.X ^ 2 * w ^ 2)) := by
    dsimp only [w]; linear_combination PowerSeries.X ^ m * (skewKernelRoot R) ^ m *
      skewKernelRoot_factored_eq R
  have heq : PowerSeries.X ^ m * w ^ m * (w - 1) = PowerSeries.X ^ (m + 2) *
      (w ^ (m + 1) * (1 - 2 * PowerSeries.X ^ 2 * w + PowerSeries.X ^ 2 * w ^ 2) *
        (↑(hU.unit⁻¹) : R⟦X⟧)) := by
    calc PowerSeries.X ^ m * w ^ m * (w - 1)
        = PowerSeries.X ^ m * w ^ m * (w - 1) *
            ((1 - PowerSeries.X * w) * (1 - PowerSeries.X ^ 2 * w)) *
            (↑(hU.unit⁻¹) : R⟦X⟧) := by rw [mul_assoc (_ * _ * _), IsUnit.mul_val_inv, mul_one]
      _ = PowerSeries.X ^ (m + 2) *
            (w ^ (m + 1) * (1 - 2 * PowerSeries.X ^ 2 * w + PowerSeries.X ^ 2 * w ^ 2) *
              (↑(hU.unit⁻¹) : R⟦X⟧)) := by rw [hmul, mul_assoc]
  rw [heq, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]

private lemma coeff_succ_skewMid_closed_eq_sum_Icc (n k : ℕ) :
    PowerSeries.coeff (n + 1)
        (PowerSeries.X ^ k * (skewKernelRoot R) ^ k * (skewKernelRoot R - 1)) =
      ∑ j ∈ Finset.Icc (k + 1) n,
        (PowerSeries.coeff n (PowerSeries.X ^ j * (skewKernelRoot R) ^ j) +
          PowerSeries.coeff n (PowerSeries.X ^ j * (skewKernelRoot R) ^ j * skewBotFactor R)) := by
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
    induction d generalizing k with
    | zero =>
      rw [Nat.add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact coeff_lt_add_two_skewMid_closed_eq_zero R (by omega)
    | succ d ih =>
      have hstep := congrArg (PowerSeries.coeff (k + (d + 1) + 1)) (skewMid_telescoping_step_eq R k)
      rw [map_sub, PowerSeries.coeff_succ_X_mul, map_add] at hstep
      have hsum : Finset.Icc (k + 1) (k + (d + 1)) =
          insert (k + 1) (Finset.Icc (k + 2) (k + (d + 1))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsum, Finset.sum_insert (by simp), sub_eq_iff_eq_add.mp hstep]
      congr 1; simpa only [show k + (d + 1) = (k + 1) + d by omega] using ih (k + 1)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact coeff_lt_add_two_skewMid_closed_eq_zero R (by omega)

private lemma coeff_skew_layers_eq_closed (n : ℕ) :
    ∀ k : ℕ,
      PowerSeries.coeff n (skewTopSeries R k) =
        PowerSeries.coeff n (PowerSeries.X ^ k * (skewKernelRoot R) ^ k) ∧
      PowerSeries.coeff n (skewMidSeries R k) =
        PowerSeries.coeff n
          (PowerSeries.X ^ k * (skewKernelRoot R) ^ k * (skewKernelRoot R - 1)) ∧
      PowerSeries.coeff n (skewBotSeries R k) =
        PowerSeries.coeff n (PowerSeries.X ^ k * (skewKernelRoot R) ^ k * skewBotFactor R) := by
  induction n with
  | zero =>
    intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => simp [skewTopSeries_zero]
      | succ k =>
        rw [coeff_skewTopSeries_eq_zero_of_lt R k.succ_pos,
          PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    · rw [coeff_zero_skewMidSeries, coeff_lt_add_two_skewMid_closed_eq_zero R (by omega)]
    · rw [coeff_zero_skewBotSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_skewBotFactor, mul_zero]
  | succ n ih =>
    intro k; refine ⟨?_, ?_, ?_⟩
    · cases k with
      | zero => simp [skewTopSeries_zero]
      | succ k =>
        rw [skewTopSeries_succ, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          (ih k).1, (ih k).2.1, show PowerSeries.X ^ (k + 1) * (skewKernelRoot R) ^ (k + 1) =
            PowerSeries.X * (PowerSeries.X ^ k * (skewKernelRoot R) ^ k) +
              PowerSeries.X * (PowerSeries.X ^ k * (skewKernelRoot R) ^ k *
                (skewKernelRoot R - 1)) by ring, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul]
    · rw [coeff_succ_skewMidSeries, coeff_succ_skewMid_closed_eq_sum_Icc]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [(ih j).1, (ih j).2.2]
    · rw [skewBotSeries_eq, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        (ih (k + 1)).2.1, (ih (k + 1)).2.2, skewBotFactor_step_eq R k, map_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

/-- Closed-form top-layer level generating series $a_k(z) = z^k w(z)^k$ in `R⟦X⟧`. -/
theorem skewTopSeries_eq_pow (k : ℕ) :
    skewTopSeries R k = PowerSeries.X ^ k * (skewKernelRoot R) ^ k :=
  PowerSeries.ext fun n ↦ (coeff_skew_layers_eq_closed R n k).1

/-- Closed-form middle-layer level generating series $b_k(z) = z^k w(z)^k (w(z) - 1)$ in `R⟦X⟧`. -/
theorem skewMidSeries_eq_pow_mul_sub (k : ℕ) :
    skewMidSeries R k = PowerSeries.X ^ k * (skewKernelRoot R) ^ k * (skewKernelRoot R - 1) :=
  PowerSeries.ext fun n ↦ (coeff_skew_layers_eq_closed R n k).2.1

/-- Closed-form bottom-layer level generating series
$c_k(z) = z^k w(z)^k \cdot \mathrm{skewBotFactor}$ in `R⟦X⟧`. -/
theorem skewBotSeries_eq_pow_mul_factor (k : ℕ) :
    skewBotSeries R k = PowerSeries.X ^ k * (skewKernelRoot R) ^ k * skewBotFactor R :=
  PowerSeries.ext fun n ↦ (coeff_skew_layers_eq_closed R n k).2.2

/-- Cleared-denominator identity $c_k(z)(1 - z^2 w(z)) = z^{k+2} w(z)^{k+1}(w(z) - 1)$ in `R⟦X⟧`. -/
theorem skewBotSeries_mul_one_sub_X_sq (k : ℕ) :
    skewBotSeries R k * (1 - PowerSeries.X ^ 2 * skewKernelRoot R) =
      PowerSeries.X ^ (k + 2) * (skewKernelRoot R) ^ (k + 1) * (skewKernelRoot R - 1) := by
  rw [skewBotSeries_eq_pow_mul_factor, mul_assoc, skewBotFactor_mul_one_sub_X_sq]; ring

/-- Cleared-denominator total level generating series identity
$(a_k + b_k + c_k)(1 - z^2 w(z)) = z^k w(z)^{k+1}(1 - z^2)$ in `R⟦X⟧`. -/
theorem skewAirPocketSeries_mul_one_sub_X_sq (k : ℕ) :
    skewAirPocketSeries R k * (1 - PowerSeries.X ^ 2 * skewKernelRoot R) =
      PowerSeries.X ^ k * (skewKernelRoot R) ^ (k + 1) * (1 - PowerSeries.X ^ 2) := by
  rw [← skewTopSeries_add_mid_add_bot, add_mul, add_mul, skewBotSeries_mul_one_sub_X_sq,
    skewTopSeries_eq_pow, skewMidSeries_eq_pow_mul_sub]; ring

/-- Closed-form total level generating series
$a_k(z) + b_k(z) + c_k(z) = z^k w(z)^{k+1}(1 - z^2)(1 - z^2 w(z))^{-1}$ in `R⟦X⟧`. -/
theorem skewAirPocketSeries_eq_closed (k : ℕ) :
    skewAirPocketSeries R k =
      PowerSeries.X ^ k * (skewKernelRoot R) ^ (k + 1) * (1 - PowerSeries.X ^ 2) *
        (↑((isUnit_one_sub_X_sq_mul_skewKernelRoot R).unit⁻¹) : R⟦X⟧) := by
  rw [← skewAirPocketSeries_mul_one_sub_X_sq R k, mul_assoc, IsUnit.mul_val_inv, mul_one]
end ClosedFormPowerSeries

section ClosedFormLaurent
variable (K : Type*) [Field K]

/-- Non-vanishing of the denominator `1 - z ^ 2 * w(z)` in `K⸨X⸩` over any field `K`. -/
theorem one_sub_laurentZ_sq_mul_skewKernelRoot_ne_zero :
    1 - (laurentZ K) ^ 2 * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  rw [laurentZ_def, ← PowerSeries.coe_pow, ← PowerSeries.coe_mul, ← PowerSeries.coe_one,
    ← PowerSeries.coe_sub]
  exact fun h ↦ (isUnit_one_sub_X_sq_mul_skewKernelRoot K).ne_zero
    ((coe_powerSeries_injective K) (by simpa only [PowerSeries.coe_zero] using h))

/-- Laurent-series closed form $a_k(z) = z^k w(z)^k$ in `K⸨X⸩`. -/
theorem coe_skewTopSeries_eq (k : ℕ) :
    ((skewTopSeries K k : K⟦X⟧) : K⸨X⸩) =
      (laurentZ K) ^ k * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) ^ k := by
  simpa only [map_mul, map_pow, ← laurentZ_def] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) (skewTopSeries_eq_pow K k)

/-- Laurent-series closed form $b_k(z) = z^k w(z)^k (w(z) - 1)$ in `K⸨X⸩`. -/
theorem coe_skewMidSeries_eq (k : ℕ) :
    ((skewMidSeries K k : K⟦X⟧) : K⸨X⸩) =
      (laurentZ K) ^ k * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) ^ k *
        (((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) - 1) := by
  simpa only [map_mul, map_sub, map_pow, map_one, ← laurentZ_def] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) (skewMidSeries_eq_pow_mul_sub K k)

/-- Laurent-series closed form $c_k(z) = \frac{z^{k+2} w(z)^{k+1}(w(z) - 1)}{1 - z^2 w(z)}$
in `K⸨X⸩`. -/
theorem coe_skewBotSeries_eq_div (k : ℕ) :
    ((skewBotSeries K k : K⟦X⟧) : K⸨X⸩) =
      ((laurentZ K) ^ (k + 2) * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) ^ (k + 1) *
          (((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) - 1)) /
        (1 - (laurentZ K) ^ 2 * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩)) := by
  rw [eq_div_iff (one_sub_laurentZ_sq_mul_skewKernelRoot_ne_zero K)]
  simpa only [map_mul, map_sub, map_pow, map_one, ← laurentZ_def] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) (skewBotSeries_mul_one_sub_X_sq K k)

/-- Laurent-series closed form
$a_k(z) + b_k(z) + c_k(z) = \frac{z^k w(z)^{k+1}(1 - z^2)}{1 - z^2 w(z)}$ in `K⸨X⸩`. -/
theorem coe_skewAirPocketSeries_eq_div (k : ℕ) :
    ((skewAirPocketSeries K k : K⟦X⟧) : K⸨X⸩) =
      ((laurentZ K) ^ k * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩) ^ (k + 1) *
          (1 - (laurentZ K) ^ 2)) /
        (1 - (laurentZ K) ^ 2 * ((skewKernelRoot K : K⟦X⟧) : K⸨X⸩)) := by
  rw [eq_div_iff (one_sub_laurentZ_sq_mul_skewKernelRoot_ne_zero K)]
  simpa only [map_mul, map_sub, map_pow, map_one, ← laurentZ_def] using
    congrArg (HahnSeries.ofPowerSeries ℤ K) (skewAirPocketSeries_mul_one_sub_X_sq K k)
end ClosedFormLaurent

section ExactLevelZeroCounts

private lemma skewZeroCountEq {n m : ℕ}
    (h : PowerSeries.coeff (n + 2) (skewKernelRoot ℤ) - PowerSeries.coeff n (skewKernelRoot ℤ) +
      ∑ i ∈ Finset.range (n + 1),
        (skewAirPocketCount i 0 : ℤ) * PowerSeries.coeff (n - i) (skewKernelRoot ℤ) = (m : ℤ)) :
    skewAirPocketCount (n + 2) 0 = m := by
  apply Nat.cast_injective (R := ℤ)
  have h0 := skewAirPocketSeries_mul_one_sub_X_sq ℤ 0
  simp only [pow_zero, zero_add, pow_one, one_mul] at h0
  have hc := congrArg (PowerSeries.coeff (n + 2))
    (show skewAirPocketSeries ℤ 0 = skewKernelRoot ℤ - PowerSeries.X ^ 2 * skewKernelRoot ℤ +
      PowerSeries.X ^ 2 * (skewAirPocketSeries ℤ 0 * skewKernelRoot ℤ) by linear_combination h0)
  rw [coeff_skewAirPocketSeries, map_add, map_sub, PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  exact (hc.trans (congrArg _ (Finset.sum_congr rfl fun _ _ ↦
    by rw [coeff_skewAirPocketSeries]))).trans h

private lemma coeff_skewKernelRoot_low :
    PowerSeries.coeff 1 (skewKernelRoot ℤ) = 0 ∧ PowerSeries.coeff 2 (skewKernelRoot ℤ) = 1 ∧
      PowerSeries.coeff 3 (skewKernelRoot ℤ) = 1 ∧ PowerSeries.coeff 4 (skewKernelRoot ℤ) = 2 ∧
      PowerSeries.coeff 5 (skewKernelRoot ℤ) = 4 ∧ PowerSeries.coeff 6 (skewKernelRoot ℤ) = 9 ∧
      PowerSeries.coeff 7 (skewKernelRoot ℤ) = 19 ∧ PowerSeries.coeff 8 (skewKernelRoot ℤ) = 45 ∧
      PowerSeries.coeff 9 (skewKernelRoot ℤ) = 103 ∧ PowerSeries.coeff 10 (skewKernelRoot ℤ) = 246 ∧
      PowerSeries.coeff 11 (skewKernelRoot ℤ) = 586 :=
  ⟨coeff_one_skewKernelRoot ℤ, coeff_two_skewKernelRoot ℤ, coeff_three_skewKernelRoot ℤ,
    coeff_four_skewKernelRoot ℤ, coeff_five_skewKernelRoot ℤ, coeff_six_skewKernelRoot ℤ,
    coeff_seven_skewKernelRoot ℤ, coeff_eight_skewKernelRoot ℤ, coeff_nine_skewKernelRoot ℤ,
    coeff_ten_skewKernelRoot ℤ, coeff_eleven_skewKernelRoot ℤ⟩

private lemma skewCount_low :
    skewAirPocketCount 0 0 = 1 ∧ skewAirPocketCount 1 0 = 0 ∧ skewAirPocketCount 2 0 = 1 ∧
      skewAirPocketCount 3 0 = 1 ∧ skewAirPocketCount 4 0 = 3 ∧ skewAirPocketCount 5 0 = 5 ∧
      skewAirPocketCount 6 0 = 13 :=
  ⟨skewAirPocketCount_zero_zero, skewAirPocketCount_one_zero, skewAirPocketCount_two_zero,
    skewAirPocketCount_three_zero, skewAirPocketCount_four_zero, skewAirPocketCount_five_zero,
    skewAirPocketCount_six_zero⟩

/-- Exact level-`0` count `skewAirPocketCount 7 0 = 26`. -/
theorem skewAirPocketCount_seven_zero : skewAirPocketCount 7 0 = 26 := skewZeroCountEq <| by
  simp [Finset.sum_range_succ, skewCount_low, coeff_skewKernelRoot_low]
/-- Exact level-`0` count `skewAirPocketCount 8 0 = 64`. -/
theorem skewAirPocketCount_eight_zero : skewAirPocketCount 8 0 = 64 := skewZeroCountEq <| by
  simp [Finset.sum_range_succ, skewCount_low, coeff_skewKernelRoot_low]
/-- Exact level-`0` count `skewAirPocketCount 9 0 = 143`. -/
theorem skewAirPocketCount_nine_zero : skewAirPocketCount 9 0 = 143 := skewZeroCountEq <| by
  simp [Finset.sum_range_succ, skewCount_low, skewAirPocketCount_seven_zero,
    coeff_skewKernelRoot_low]
/-- Exact level-`0` count `skewAirPocketCount 10 0 = 347`. -/
theorem skewAirPocketCount_ten_zero : skewAirPocketCount 10 0 = 347 := skewZeroCountEq <| by
  simp [Finset.sum_range_succ, skewCount_low, skewAirPocketCount_seven_zero,
    skewAirPocketCount_eight_zero, coeff_skewKernelRoot_low]
/-- Exact level-`0` count `skewAirPocketCount 11 0 = 818`. -/
theorem skewAirPocketCount_eleven_zero : skewAirPocketCount 11 0 = 818 := skewZeroCountEq <| by
  simp [Finset.sum_range_succ, skewCount_low, skewAirPocketCount_seven_zero,
    skewAirPocketCount_eight_zero, skewAirPocketCount_nine_zero, coeff_skewKernelRoot_low]

/-- Degree-`12` polynomial truncation of `skewAirPocketSeries R 0` over any semiring `R`. -/
theorem trunc_twelve_skewAirPocketSeries_zero (R : Type*) [Semiring R] :
    PowerSeries.trunc 12 (skewAirPocketSeries R 0) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 +
        13 * Polynomial.X ^ 6 + 26 * Polynomial.X ^ 7 + 64 * Polynomial.X ^ 8 +
        143 * Polynomial.X ^ 9 + 347 * Polynomial.X ^ 10 + 818 * Polynomial.X ^ 11 := by
  have hmono : ∀ (k n : ℕ), Polynomial.monomial k (n : R) = (n : R[X]) * Polynomial.X ^ k :=
    fun k n ↦ by rw [← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]
  iterate 12 rw [PowerSeries.trunc_succ]
  rw [PowerSeries.trunc_zero', zero_add]
  simp only [coeff_skewAirPocketSeries, skewCount_low, skewAirPocketCount_seven_zero,
    skewAirPocketCount_eight_zero, skewAirPocketCount_nine_zero, skewAirPocketCount_ten_zero,
    skewAirPocketCount_eleven_zero, hmono]
  simp [add_assoc]
end ExactLevelZeroCounts

/-! ### 2. Repaired bivariate generating functions and cubic kernel method -/

section SumSpecializations

/-- Specialization $A(1, z) = \sum_{k \ge 0} a_k(z)$ in `R⟦X⟧`. -/
noncomputable def skewSumA (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewTopSeries R k)
/-- Definitional expansion of `skewSumA`. -/
theorem skewSumA_def (R : Type*) [Semiring R] : skewSumA R =
    PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewTopSeries R k) := by
  rfl
/-- Coefficient extraction for `skewSumA`. -/
@[simp, grind =] theorem coeff_skewSumA (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (skewSumA R) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewTopSeries R k) := by
  rw [skewSumA_def, PowerSeries.coeff_mk]

/-- Specialization $B(1, z) = \sum_{k \ge 0} b_k(z)$ in `R⟦X⟧`. -/
noncomputable def skewSumB (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewMidSeries R k)
/-- Definitional expansion of `skewSumB`. -/
theorem skewSumB_def (R : Type*) [Semiring R] : skewSumB R =
    PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewMidSeries R k) := by
  rfl
/-- Coefficient extraction for `skewSumB`. -/
@[simp, grind =] theorem coeff_skewSumB (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (skewSumB R) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewMidSeries R k) := by
  rw [skewSumB_def, PowerSeries.coeff_mk]

/-- Specialization $C(1, z) = \sum_{k \ge 0} c_k(z)$ in `R⟦X⟧`. -/
noncomputable def skewSumC (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewBotSeries R k)
/-- Definitional expansion of `skewSumC`. -/
theorem skewSumC_def (R : Type*) [Semiring R] : skewSumC R =
    PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewBotSeries R k) := by
  rfl
/-- Coefficient extraction for `skewSumC`. -/
@[simp, grind =] theorem coeff_skewSumC (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (skewSumC R) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (skewBotSeries R k) := by
  rw [skewSumC_def, PowerSeries.coeff_mk]

private lemma one_sub_X_mul_skewKernelRoot_mul_geom_sum {R : Type*} [CommRing R]
    (F : ℕ → R⟦X⟧) (c : R⟦X⟧)
    (hF : ∀ k, F k = PowerSeries.X ^ k * (skewKernelRoot R) ^ k * c) :
    (1 - PowerSeries.X * skewKernelRoot R) *
        (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (F k)) = c := by
  let q : R⟦X⟧ := PowerSeries.X * skewKernelRoot R
  let S : R⟦X⟧ := PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (F k)
  have hgeom : ∀ m : ℕ, (1 - q) * (∑ k ∈ Finset.range (m + 1), q ^ k) = 1 - q ^ (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  ext n; let P : R⟦X⟧ := (∑ k ∈ Finset.range (n + 1), q ^ k) * c
  have hdiff : ∀ i ≤ n, PowerSeries.coeff i (S - P) = 0 := fun i hi ↦ by
    rw [map_sub, PowerSeries.coeff_mk, show P = ∑ k ∈ Finset.range (n + 1), q ^ k * c by
      dsimp [P]; rw [Finset.sum_mul], map_sum]
    have hvan : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (i + 1) →
        PowerSeries.coeff i (q ^ k * c) = 0 := fun k _ hk ↦ by
      have hik : i < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      rw [show q ^ k * c = PowerSeries.X ^ k * ((skewKernelRoot R) ^ k * c) by dsimp [q]; ring,
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) hvan, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hF k]; dsimp [q]; ring_nf
  have hmul0 : PowerSeries.coeff n ((1 - q) * (S - P)) = 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hdiff (n - i) (Nat.sub_le n i), mul_zero]
  change PowerSeries.coeff n ((1 - q) * S) = PowerSeries.coeff n c
  rw [show (1 - q) * S = (1 - q) * P + (1 - q) * (S - P) by ring, map_add, hmul0, add_zero,
    show (1 - q) * P = c - PowerSeries.X ^ (n + 1) * ((skewKernelRoot R) ^ (n + 1) * c) by
      dsimp [P]; rw [← mul_assoc, hgeom n]; dsimp [q]; ring,
    map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), sub_zero]

/-- Closed-form specialization `(1 - X * w(z)) * A(1, z) = 1` in `R⟦X⟧`. -/
theorem one_sub_X_mul_skewKernelRoot_mul_skewSumA (R : Type*) [CommRing R] :
    (1 - PowerSeries.X * skewKernelRoot R) * skewSumA R = 1 := by
  rw [skewSumA_def]; exact one_sub_X_mul_skewKernelRoot_mul_geom_sum (skewTopSeries R) 1 fun k ↦
    by rw [skewTopSeries_eq_pow, mul_one]
/-- Closed-form specialization `(1 - X * w(z)) * B(1, z) = w(z) - 1` in `R⟦X⟧`. -/
theorem one_sub_X_mul_skewKernelRoot_mul_skewSumB (R : Type*) [CommRing R] :
    (1 - PowerSeries.X * skewKernelRoot R) * skewSumB R = skewKernelRoot R - 1 := by
  rw [skewSumB_def]; exact one_sub_X_mul_skewKernelRoot_mul_geom_sum (skewMidSeries R)
    (skewKernelRoot R - 1) (skewMidSeries_eq_pow_mul_sub R)
/-- Closed-form specialization `(1 - X * w(z)) * C(1, z) = skewBotFactor R` in `R⟦X⟧`. -/
theorem one_sub_X_mul_skewKernelRoot_mul_skewSumC (R : Type*) [CommRing R] :
    (1 - PowerSeries.X * skewKernelRoot R) * skewSumC R = skewBotFactor R := by
  rw [skewSumC_def]; exact one_sub_X_mul_skewKernelRoot_mul_geom_sum (skewBotSeries R)
    (skewBotFactor R) (skewBotSeries_eq_pow_mul_factor R)
end SumSpecializations

section BivariateGeneratingFunctions

/-- Bivariate top-layer generating series $A(u, z) = \sum_{k \ge 0} u^k a_k(z)$ in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def skewBivarA (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewTopSeries R)
/-- Definitional expansion of `skewBivarA`. -/
theorem skewBivarA_def (R : Type*) [Semiring R] :
    skewBivarA R = PowerSeries.mk (skewTopSeries R) := by rfl
/-- Coefficient extraction for `skewBivarA`. -/
@[simp, grind =] theorem coeff_skewBivarA (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (skewBivarA R) = skewTopSeries R k := by
  rw [skewBivarA_def, PowerSeries.coeff_mk]

/-- Bivariate middle-layer series $B(u, z) = \sum_{k \ge 0} u^k b_k(z)$ in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def skewBivarB (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewMidSeries R)
/-- Definitional expansion of `skewBivarB`. -/
theorem skewBivarB_def (R : Type*) [Semiring R] :
    skewBivarB R = PowerSeries.mk (skewMidSeries R) := by rfl
/-- Coefficient extraction for `skewBivarB`. -/
@[simp, grind =] theorem coeff_skewBivarB (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (skewBivarB R) = skewMidSeries R k := by
  rw [skewBivarB_def, PowerSeries.coeff_mk]

/-- Bivariate bottom-layer series $C(u, z) = \sum_{k \ge 0} u^k c_k(z)$ in `(R⟦X⟧)⟦X⟧`. -/
noncomputable def skewBivarC (R : Type*) [Semiring R] : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk (skewBotSeries R)
/-- Definitional expansion of `skewBivarC`. -/
theorem skewBivarC_def (R : Type*) [Semiring R] :
    skewBivarC R = PowerSeries.mk (skewBotSeries R) := by rfl
/-- Coefficient extraction for `skewBivarC`. -/
@[simp, grind =] theorem coeff_skewBivarC (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.coeff k (skewBivarC R) = skewBotSeries R k := by
  rw [skewBivarC_def, PowerSeries.coeff_mk]

variable (R : Type*) [CommRing R]

private lemma skewMidSeries_zero_eq : skewMidSeries R 0 =
    PowerSeries.X * (skewSumA R - skewTopSeries R 0) +
      PowerSeries.X * (skewSumC R - skewBotSeries R 0) := by
  ext (_ | n)
  · rw [coeff_zero_skewMidSeries]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_succ_skewMidSeries, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, map_sub, map_sub, coeff_skewSumA, coeff_skewSumC, Nat.zero_add,
      show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_sub_cancel_left,
      add_sub_cancel_left, Finset.sum_add_distrib]

private lemma skewMidSeries_sub_succ (k : ℕ) : skewMidSeries R k - skewMidSeries R (k + 1) =
    PowerSeries.X * skewTopSeries R (k + 1) + PowerSeries.X * skewBotSeries R (k + 1) := by
  ext (_ | n)
  · rw [map_sub, coeff_zero_skewMidSeries, coeff_zero_skewMidSeries]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [map_sub, coeff_succ_skewMidSeries, coeff_succ_skewMidSeries, map_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    by_cases hkn : k + 1 ≤ n
    · rw [show Finset.Icc (k + 1) n = insert (k + 1) (Finset.Icc (k + 2) n) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_sub_cancel_right]
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        sub_self, coeff_skewTopSeries_eq_zero_of_lt R (by omega),
        coeff_skewBotSeries_eq_zero_of_lt R (by omega), add_zero]

/-- Bivariate functional equation $A(u) = 1 + z u A(u) + z u B(u)$ in `(R⟦X⟧)⟦X⟧`. -/
theorem skewBivarA_eq :
    skewBivarA R = 1 + PowerSeries.C PowerSeries.X * PowerSeries.X * skewBivarA R +
      PowerSeries.C PowerSeries.X * PowerSeries.X * skewBivarB R := by
  rw [show PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * skewBivarA R =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * skewBivarA R) by ring,
      show PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * skewBivarB R =
        PowerSeries.X * (PowerSeries.C PowerSeries.X * skewBivarB R) by ring]
  refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [coeff_skewBivarA, skewTopSeries_zero]; simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_skewBivarA, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      coeff_skewBivarA, coeff_skewBivarB, skewTopSeries_succ]

/-- Bivariate geometric-sum equation $(1 - u) B(u) = z (A(1) - A(u)) + z (C(1) - C(u))$ in
`(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_skewBivarB :
    (1 - PowerSeries.X) * skewBivarB R =
      PowerSeries.C PowerSeries.X * (PowerSeries.C (skewSumA R) - skewBivarA R) +
        PowerSeries.C PowerSeries.X * (PowerSeries.C (skewSumC R) - skewBivarC R) := by
  rw [show (1 - PowerSeries.X) * skewBivarB R = skewBivarB R - PowerSeries.X * skewBivarB R from
    (sub_mul 1 PowerSeries.X (skewBivarB R)).trans (by simp)]
  refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [map_sub, coeff_skewBivarB, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, map_sub, map_sub, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C,
      coeff_skewBivarA, coeff_skewBivarC, skewMidSeries_zero_eq]
  | succ k =>
    rw [map_sub, coeff_skewBivarB, PowerSeries.coeff_succ_X_mul, coeff_skewBivarB, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub, PowerSeries.coeff_C,
      PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      zero_sub, zero_sub, coeff_skewBivarA, coeff_skewBivarC, mul_neg, mul_neg]
    linear_combination -skewMidSeries_sub_succ R k

/-- Repaired bivariate bottom-layer equation $u C(u) = z(B(u) - b_0) + z(C(u) - c_0)$ in
`(R⟦X⟧)⟦X⟧`. -/
theorem X_mul_skewBivarC :
    PowerSeries.X * skewBivarC R =
      PowerSeries.C PowerSeries.X * (skewBivarB R - PowerSeries.C (skewMidSeries R 0)) +
        PowerSeries.C PowerSeries.X * (skewBivarC R - PowerSeries.C (skewBotSeries R 0)) := by
  refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_sub,
      PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, coeff_skewBivarB, coeff_skewBivarC,
      sub_self, sub_self, mul_zero, add_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_skewBivarC, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, map_sub, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero, sub_zero,
      coeff_skewBivarB, coeff_skewBivarC, skewBotSeries_eq]

/-- Eliminated cubic bivariate kernel equation for `skewBivarB R` in `(R⟦X⟧)⟦X⟧`. -/
theorem skewBivarB_cubic_kernel_eq :
    (PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 -
        PowerSeries.C (1 + PowerSeries.X) * PowerSeries.X ^ 2 +
        PowerSeries.C (1 + PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
          PowerSeries.X -
        PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X))) * skewBivarB R =
      PowerSeries.C (PowerSeries.X * (skewSumA R + skewSumC R)) *
          (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) *
          (PowerSeries.X - PowerSeries.C PowerSeries.X) -
        PowerSeries.C PowerSeries.X * (PowerSeries.X - PowerSeries.C PowerSeries.X) +
        PowerSeries.C (PowerSeries.X ^ 2 * (skewMidSeries R 0 + skewBotSeries R 0)) *
          (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) := by
  have hA := skewBivarA_eq R; have hB := one_sub_X_mul_skewBivarB R; have hC := X_mul_skewBivarC R
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  let z : (R⟦X⟧)⟦X⟧ := PowerSeries.C PowerSeries.X; let u : (R⟦X⟧)⟦X⟧ := PowerSeries.X
  linear_combination (1 - z * u) * (u - z) * hB - z * (u - z) * hA - z * (1 - z * u) * hC

/-- Algebraic factorization of the cubic bivariate kernel by `(z w u - 1)` in `(R⟦X⟧)⟦X⟧`. -/
theorem skewBivar_cubic_kernel_factorization :
    PowerSeries.C (PowerSeries.X * (skewKernelRoot R) ^ 2) *
        (PowerSeries.C PowerSeries.X * PowerSeries.X ^ 3 -
          PowerSeries.C (1 + PowerSeries.X) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 + PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
            PowerSeries.X -
          PowerSeries.C (PowerSeries.X * (1 - PowerSeries.X))) =
      (PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X - 1) *
        (PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - (1 + PowerSeries.X) * skewKernelRoot R) * PowerSeries.X +
          PowerSeries.C (PowerSeries.X ^ 2 * (1 - PowerSeries.X) * (skewKernelRoot R) ^ 2)) := by
  have hc := congrArg (PowerSeries.C (R := R⟦X⟧)) (skewKernelRoot_cubic R)
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hc ⊢
  linear_combination (PowerSeries.X : (R⟦X⟧)⟦X⟧) * hc

private lemma one_sub_X_mul_w_mul_u_mul_bivar (S : (R⟦X⟧)⟦X⟧) (c : R⟦X⟧)
    (hS : ∀ k, PowerSeries.coeff k S = PowerSeries.X ^ k * (skewKernelRoot R) ^ k * c) :
    (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) * S =
      PowerSeries.C c := by
  rw [show (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) * S =
    S - PowerSeries.X * (PowerSeries.C (PowerSeries.X * skewKernelRoot R) * S) by ring]
  refine PowerSeries.ext fun k ↦ ?_; cases k with
  | zero =>
    rw [map_sub, hS 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, PowerSeries.coeff_zero_C, pow_zero,
      pow_zero, one_mul, one_mul]
  | succ k =>
    rw [map_sub, hS (k + 1), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hS k,
      PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega)]; ring

/-- Closed-form bivariate top-layer identity `(1 - z w u) * A(u, z) = 1` in `(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_w_mul_u_mul_skewBivarA :
    (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) * skewBivarA R = 1 := by
  simpa only [map_one] using one_sub_X_mul_w_mul_u_mul_bivar R (skewBivarA R) 1 fun k ↦ by
    rw [coeff_skewBivarA, skewTopSeries_eq_pow, mul_one]
/-- Closed-form bivariate middle-layer identity `(1 - z w u) * B(u, z) = w - 1` in `(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_w_mul_u_mul_skewBivarB :
    (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) * skewBivarB R =
      PowerSeries.C (skewKernelRoot R - 1) :=
  one_sub_X_mul_w_mul_u_mul_bivar R (skewBivarB R) (skewKernelRoot R - 1) fun k ↦ by
    rw [coeff_skewBivarB, skewMidSeries_eq_pow_mul_sub]
/-- Closed-form bivariate bottom-layer identity `(1 - z w u) * C(u, z) = skewBotFactor R` in
`(R⟦X⟧)⟦X⟧`. -/
theorem one_sub_X_mul_w_mul_u_mul_skewBivarC :
    (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) * skewBivarC R =
      PowerSeries.C (skewBotFactor R) :=
  one_sub_X_mul_w_mul_u_mul_bivar R (skewBivarC R) (skewBotFactor R) fun k ↦ by
    rw [coeff_skewBivarC, skewBotSeries_eq_pow_mul_factor]

/-- Closed-form total bivariate generating series identity
`(1 - z^2 w)(1 - z w u)(A(u, z) + B(u, z) + C(u, z)) = w(1 - z^2)` in `(R⟦X⟧)⟦X⟧`. -/
theorem skewBivar_total_eq :
    (1 - PowerSeries.C (PowerSeries.X ^ 2 * skewKernelRoot R)) *
        (1 - PowerSeries.C (PowerSeries.X * skewKernelRoot R) * PowerSeries.X) *
        (skewBivarA R + skewBivarB R + skewBivarC R) =
      PowerSeries.C (skewKernelRoot R * (1 - PowerSeries.X ^ 2)) := by
  rw [mul_assoc]
  conv_lhs => rhs; rw [mul_add, mul_add, one_sub_X_mul_w_mul_u_mul_skewBivarA,
    one_sub_X_mul_w_mul_u_mul_skewBivarB, one_sub_X_mul_w_mul_u_mul_skewBivarC]
  rw [← map_one PowerSeries.C, ← map_add, ← map_add, ← map_sub, ← map_mul]
  congr 1; linear_combination skewBotFactor_mul_one_sub_X_sq R
end BivariateGeneratingFunctions

/-! ### 3. Compiling genuine-carrier counterexamples -/

section Counterexamples

/-- Explicit four-step bottom-layer skew Dyck path with air pockets ending at height `0`, given by
`[.up, .up, .downBlack 1, .downRed]`. -/
def skewBotWitnessFourZero : {p : SkewAirPocketDyckPath 4 0 // p.InSkewBotLayer} :=
  ⟨⟨[.up, .up, .downBlack 1, .downRed], rfl, by decide, by decide⟩, by decide⟩
/-- Definitional expansion of `skewBotWitnessFourZero`. -/
theorem skewBotWitnessFourZero_def : skewBotWitnessFourZero =
    ⟨⟨[.up, .up, .downBlack 1, .downRed], rfl, by decide, by decide⟩, by decide⟩ := by rfl
/-- Underlying step list of `skewBotWitnessFourZero`. -/
@[simp, grind =] theorem skewBotWitnessFourZero_steps :
    skewBotWitnessFourZero.1.steps = [.up, .up, .downBlack 1, .downRed] := by rfl

/-- Exact bottom-layer count `skewBotCount 4 0 = 1`. -/
theorem skewBotCount_four_zero : skewBotCount 4 0 = 1 := by
  apply Nat.cast_injective (R := ℤ)
  have hrel : skewBotSeries ℤ 0 = PowerSeries.X ^ 2 * (skewKernelRoot ℤ * (skewKernelRoot ℤ - 1) +
      skewBotSeries ℤ 0 * skewKernelRoot ℤ) := by
    have h0 := skewBotSeries_mul_one_sub_X_sq ℤ 0; simp only [zero_add, pow_one] at h0
    linear_combination h0
  have hc0 : PowerSeries.coeff 0 (skewBotSeries ℤ 0) = 0 := coeff_zero_skewBotSeries ℤ 0
  have hc2 : PowerSeries.coeff 2 (skewBotSeries ℤ 0) = 0 := by
    have h2 := congrArg (PowerSeries.coeff 2) hrel
    rwa [show (2 : ℕ) = 0 + 2 from rfl, PowerSeries.coeff_X_pow_mul, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, map_sub, constantCoeff_skewKernelRoot, map_one, sub_self, mul_zero,
      zero_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, zero_mul] at h2
  have hc4 := congrArg (PowerSeries.coeff 4) hrel
  rw [coeff_skewBotSeries, show (4 : ℕ) = 2 + 2 from rfl, PowerSeries.coeff_X_pow_mul, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hc4
  dsimp only at hc4
  rw [map_sub, map_sub, map_sub, coeff_zero_skewKernelRoot, coeff_one_skewKernelRoot,
    coeff_two_skewKernelRoot, PowerSeries.coeff_zero_one,
    show PowerSeries.coeff 1 (1 : ℤ⟦X⟧) = 0 by simp [PowerSeries.coeff_one],
    show PowerSeries.coeff 2 (1 : ℤ⟦X⟧) = 0 by simp [PowerSeries.coeff_one],
    hc0, hc2, mul_zero, add_zero] at hc4
  exact hc4.trans (by norm_num)

/-- Positivity `0 < skewBotCount 4 0`, witnessed directly by `skewBotWitnessFourZero`. -/
theorem skewBotCount_four_zero_pos : 0 < skewBotCount 4 0 := by
  rw [skewBotCount_def]; exact Fintype.card_pos_iff.mpr ⟨skewBotWitnessFourZero⟩

/-- Over any nontrivial semiring `R`, `skewBivarC R` refutes `C(u) = z u B(u) + z u C(u)`. -/
theorem skewBivarC_ne_paper_eq (R : Type*) [Semiring R] [Nontrivial R] :
    skewBivarC R ≠ PowerSeries.C PowerSeries.X * PowerSeries.X * skewBivarB R +
      PowerSeries.C PowerSeries.X * PowerSeries.X * skewBivarC R := fun h ↦ by
  have hc := congrArg (fun F : (R⟦X⟧)⟦X⟧ ↦ PowerSeries.coeff 4 (PowerSeries.coeff 0 F)) h
  rw [coeff_skewBivarC, coeff_skewBotSeries, skewBotCount_four_zero, Nat.cast_one,
    show PowerSeries.coeff 0 (PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * skewBivarB R +
      PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X * skewBivarC R) = 0 by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply], map_zero] at hc
  exact one_ne_zero hc

/-- Over any nontrivial commutative ring `R`, `(1 - z u)(A(u) - C(u)) ≠ 1`. -/
theorem skewBivarA_sub_skewBivarC_ne_inv (R : Type*) [CommRing R] [Nontrivial R] :
    (1 - PowerSeries.C PowerSeries.X * PowerSeries.X) * (skewBivarA R - skewBivarC R) ≠ 1 :=
  fun h ↦ by
    have hc := congrArg (fun F : (R⟦X⟧)⟦X⟧ ↦ PowerSeries.coeff 4 (PowerSeries.coeff 0 F)) h
    have hlhs : PowerSeries.coeff 0 ((1 - PowerSeries.C (PowerSeries.X : R⟦X⟧) * PowerSeries.X) *
        (skewBivarA R - skewBivarC R)) = 1 - skewBotSeries R 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one, map_mul,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul, map_sub,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewBivarA, coeff_skewBivarC,
        skewTopSeries_zero]
    rw [hlhs, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
      coeff_skewBotSeries, skewBotCount_four_zero, Nat.cast_one, PowerSeries.coeff_zero_one,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)] at hc
    exact one_ne_zero (neg_eq_zero.mp hc)

/-- The coefficient of $z^5$ in `skewAirPocketSeries ℚ 0` is `5`, not `7`. -/
theorem coeff_five_skewAirPocketSeries_zero_ne_seven :
    PowerSeries.coeff 5 (skewAirPocketSeries ℚ 0) ≠ 7 := by
  rw [coeff_five_skewAirPocketSeries_zero]; norm_num

/-- `skewAirPocketSeries ℚ 0` differs from `paperSkewFormulaSeries ℚ 0` at degree `5`. -/
theorem skewAirPocketSeries_zero_ne_paperSkewFormulaSeries_zero :
    skewAirPocketSeries ℚ 0 ≠ paperSkewFormulaSeries ℚ 0 := fun h ↦ by
  have hc := congrArg (PowerSeries.coeff 5) h
  rw [coeff_five_skewAirPocketSeries_zero, coeff_five_paperSkewFormulaSeries_zero] at hc
  norm_num at hc

/-- Over any characteristic-zero field `K`, the monic product `(u - s₁)(u - s₂)` does not equal
the bivariate kernel `z u^2 + 2 z^2 u - z u - u + 1` (which carries leading factor `z`). -/
theorem paperSkew_monic_factor_ne_kernel (K : Type*) [Field K] [CharZero K] :
    let u : LaurentSeries (K⸨X⸩) := HahnSeries.single 1 1
    (u - HahnSeries.C (paperSkewLaurentRootAdd K)) *
        (u - HahnSeries.C (paperSkewLaurentRootSub K)) ≠
      HahnSeries.C (laurentZ K) * u ^ 2 + 2 * (HahnSeries.C (laurentZ K)) ^ 2 * u -
        HahnSeries.C (laurentZ K) * u - u + 1 := by
  intro u h; rw [paperSkewLaurent_bivariate_kernel_factorization u, mul_assoc] at h
  have hsub_ne : ∀ c : K⸨X⸩, u - HahnSeries.C c ≠ 0 := fun c hc ↦ by
    have h1 := congrArg (fun f : LaurentSeries (K⸨X⸩) ↦ f.coeff 1) hc; simp [u] at h1
  have h1 : (1 : LaurentSeries (K⸨X⸩)) = HahnSeries.C (laurentZ K) :=
    mul_right_cancel₀ (mul_ne_zero (hsub_ne _) (hsub_ne _)) (by rw [one_mul]; exact h)
  have hz : (1 : K⸨X⸩) = laurentZ K := by
    have h0 := congrArg (fun f : LaurentSeries (K⸨X⸩) ↦ f.coeff 0) h1
    rwa [← HahnSeries.C_one, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, HahnSeries.coeff_single_same] at h0
  have h00 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hz
  rw [show (1 : K⸨X⸩).coeff 0 = 1 by rw [← HahnSeries.C_one]; simp,
    laurentZ_eq_single, HahnSeries.coeff_single_of_ne zero_ne_one] at h00
  exact one_ne_zero h00
end Counterexamples

end Papers.arxiv_2202_10205
