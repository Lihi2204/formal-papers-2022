module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10355.NielsenSplit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Defect Bounds for Case 2B of Nielsen's Inequality

This module collects the pure polynomial and ceiling-division bounds on the prefix defect
$D_r = (a + 1) U_r - a V_r$ needed for Case 2B of Lemma 2.2 (`\label{Eq3}`--`\label{Eq4}`) in
Elchin Hasanalizade, *On a conjecture of Deaconescu* (`arXiv:2206.10355`).

## Main declarations

- `r2_D1_bound`, `r2_Dge2_bound`: prefix bounds for $r = 2$ with $a + 4 \le x_0$.
- `r2_x0_add_three_bound`: prefix bound for $r = 2$ with $x_0 = a + 3$ and $a \ge 2$.
- `rge3_x0_add_three_Dge4_bound`, `rge3_x0_add_three_D2_bound`: prefix bounds for $r \ge 3$ and
  $x_0 = a + 3$.
- `rge3_x0_ge_add_four_D1_bound`, `rge3_x0_ge_add_four_Dge2_bound`: prefix bounds for $r \ge 3$
  and $x_0 \ge a + 4$.
- `pow_two_pow_partB_finish`: final power-raising step from `(D * (m + 1)^2)^(2^t)` to
  `partBFactor a s * (a + 1)^(2^(s + 1))`.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Section 2, Lemma 2.2):
  Case 2B defect estimates supporting `nielsen_product_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10355

namespace NielsenInternal

/-- Elementary bound `(A + 2 D)^2 / D ≤ A^2 / D_min + 4 A + 4 D_max` on `[D_min, D_max]`. -/
private lemma div_add_two_mul_sq_le {A D D_min D_max : ℝ}
    (hD_min : 0 < D_min) (hD_lo : D_min ≤ D) (hD_hi : D ≤ D_max) :
    (A + 2 * D) ^ 2 / D ≤ A ^ 2 / D_min + 4 * A + 4 * D_max := by
  have hD : 0 < D := lt_of_lt_of_le hD_min hD_lo
  have h1 : (A + 2 * D) ^ 2 / D = A ^ 2 / D + 4 * A + 4 * D := by
    field_simp
    ring
  have h2 : A ^ 2 / D ≤ A ^ 2 / D_min :=
    div_le_div_of_nonneg_left (sq_nonneg A) hD_min hD_lo
  linarith

/-- Ceiling quotient bound `D * (m + 1)^2 ≤ (A + 2 D)^2 / D` in `ℝ`. -/
private lemma ceil_div_mul_sq_le {A D m : ℕ} (hD : 0 < D)
    (hm : m = (A + D - 1) / D) :
    (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ ((A : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) := by
  have hm_le_nat : D * m ≤ A + D - 1 := by
    rw [hm]
    exact Nat.mul_div_le (A + D - 1) D
  have hmul : D * (m + 1) = D * m + D := by ring
  have hDm1_nat : D * (m + 1) ≤ A + 2 * D := by omega
  have hDm1_r : (D : ℝ) * ((m : ℝ) + 1) ≤ (A : ℝ) + 2 * (D : ℝ) := by
    calc (D : ℝ) * ((m : ℝ) + 1) = ((D * (m + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((A + 2 * D : ℕ) : ℝ) := Nat.cast_le.mpr hDm1_nat
      _ = (A : ℝ) + 2 * (D : ℝ) := by push_cast; ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsq : ((D : ℝ) * ((m : ℝ) + 1)) ^ 2 ≤ ((A : ℝ) + 2 * (D : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hDm1_r 2
  rw [le_div_iff₀ hD_pos]
  calc (D : ℝ) * ((m : ℝ) + 1) ^ 2 * (D : ℝ)
      = ((D : ℝ) * ((m : ℝ) + 1)) ^ 2 := by ring
    _ ≤ ((A : ℝ) + 2 * (D : ℝ)) ^ 2 := hsq

/-- Shared bounds on `u = x₀ - (a + 1)` in the `r = 2, x₀ ≥ a + 4` branch. -/
private lemma r2_u_bounds {a x₀ x₁ : ℕ} (hx0 : a + 4 ≤ x₀) (hx01 : x₀ < x₁)
    (hP' : (a + 1) * (x₀ - 2) * (x₁ - 1) ≤ a * (x₀ - 1) * x₁) :
    let u := x₀ - (a + 1)
    3 ≤ u ∧ (u - 1) * x₁ ≤ (a + 1) * (x₀ - 2) ∧ u ≤ a := by
  intro u
  have hu3 : 3 ≤ u := by omega
  have h1 : x₀ - 1 = a + u := by omega
  have h2 : x₀ - 2 = a + u - 1 := by omega
  have hu_mul_x1 : (u - 1) * x₁ ≤ (a + 1) * (x₀ - 2) := by
    rw [h1, h2] at hP'
    rw [h2]
    zify [show 1 ≤ x₁ by omega, show 1 ≤ u by omega, show 1 ≤ a + u by omega] at hP' ⊢
    nlinarith
  have hu_le_a : u ≤ a := by
    have hx1_ge : a + u + 2 ≤ x₁ := by omega
    have h1_z : ((u : ℤ) - 1) * ((a : ℤ) + (u : ℤ) + 2) ≤
        ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) := by
      have h_nat : (u - 1) * (a + u + 2) ≤ (a + 1) * (a + u - 1) := by
        calc (u - 1) * (a + u + 2) ≤ (u - 1) * x₁ := Nat.mul_le_mul_left _ hx1_ge
          _ ≤ (a + 1) * (x₀ - 2) := hu_mul_x1
          _ = (a + 1) * (a + u - 1) := by rw [h2]
      zify [show 1 ≤ u by omega, show 1 ≤ a + u by omega] at h_nat
      exact h_nat
    have hsq : (u : ℤ) ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith
    have hu_lt : (u : ℤ) < (a : ℤ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    omega
  exact ⟨hu3, hu_mul_x1, hu_le_a⟩

/-- Bound `a * V_2 + 1 ≤ ((a + 1) / (a + 2)) * (a + 1)^4` for `r = 2, D_2 = 1, a ≥ 3`. -/
theorem r2_D1_bound {a x₀ x₁ : ℕ} (ha3 : 3 ≤ a) (hx0 : a + 4 ≤ x₀)
    (hx01 : x₀ < x₁) (hP' : (a + 1) * (x₀ - 2) * (x₁ - 1) ≤ a * (x₀ - 1) * x₁)
    (hD : (a + 1) * (x₀ - 1) * (x₁ - 1) - a * x₀ * x₁ = 1)
    (hle : a * x₀ * x₁ < (a + 1) * (x₀ - 1) * (x₁ - 1)) :
    ((a * (x₀ * x₁) : ℕ) : ℝ) + 1 ≤ (((a : ℝ) + 1) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ 4 := by
  let u : ℕ := x₀ - (a + 1)
  obtain ⟨hu3, _hu_mul_x1, hu_le_a⟩ := r2_u_bounds hx0 hx01 hP'
  have hx0_eq : x₀ = a + 1 + u := by omega
  have hux1_eq : u * x₁ = (a + 1) * (a + u) + 1 := by
    have hDz : ((a : ℤ) + 1) * ((x₀ : ℤ) - 1) * ((x₁ : ℤ) - 1) -
        (a : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) = 1 := by
      have hle' : a * x₀ * x₁ ≤ (a + 1) * (x₀ - 1) * (x₁ - 1) := le_of_lt hle
      zify [hle', show 1 ≤ x₀ by omega, show 1 ≤ x₁ by omega] at hD
      exact hD
    have hx0_z : (x₀ : ℤ) = (a : ℤ) + 1 + (u : ℤ) := by exact_mod_cast hx0_eq
    rw [hx0_z] at hDz
    have hid : ((a : ℤ) + 1) * ((a : ℤ) + 1 + (u : ℤ) - 1) * ((x₁ : ℤ) - 1) -
        (a : ℤ) * ((a : ℤ) + 1 + (u : ℤ)) * (x₁ : ℤ) =
        (u : ℤ) * (x₁ : ℤ) - ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ)) := by ring
    have hu_eq_z : (u : ℤ) * (x₁ : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ)) + 1 := by
      linarith
    exact_mod_cast hu_eq_z
  have h3V : 3 * (x₀ * x₁) ≤
      3 * (a + 1) * a + 3 * (2 * a ^ 2 + 3 * a + 2) + (a + 1) * (a ^ 2 + a + 1) := by
    have h3uV : 3 * (u * (x₀ * x₁)) =
        3 * (a + 1) * u ^ 2 + 3 * (2 * a ^ 2 + 3 * a + 2) * u +
          3 * (a + 1) * (a ^ 2 + a + 1) := by
      calc 3 * (u * (x₀ * x₁)) = 3 * x₀ * (u * x₁) := by ring
        _ = 3 * (a + 1 + u) * ((a + 1) * (a + u) + 1) := by rw [hx0_eq, hux1_eq]
        _ = 3 * (a + 1) * u ^ 2 + 3 * (2 * a ^ 2 + 3 * a + 2) * u +
              3 * (a + 1) * (a ^ 2 + a + 1) := by ring
    have h1 : 3 * (a + 1) * u ^ 2 ≤ 3 * (a + 1) * a * u := by
      have : u ^ 2 ≤ a * u := by nlinarith
      nlinarith
    have h2 : 3 * (a + 1) * (a ^ 2 + a + 1) ≤ (a + 1) * (a ^ 2 + a + 1) * u := by
      rw [mul_assoc 3, mul_comm 3]
      exact Nat.mul_le_mul_left _ hu3
    have h3u : (3 * (x₀ * x₁)) * u ≤
        (3 * (a + 1) * a + 3 * (2 * a ^ 2 + 3 * a + 2) + (a + 1) * (a ^ 2 + a + 1)) * u := by
      calc (3 * (x₀ * x₁)) * u = 3 * (u * (x₀ * x₁)) := by ring
        _ = 3 * (a + 1) * u ^ 2 + 3 * (2 * a ^ 2 + 3 * a + 2) * u +
              3 * (a + 1) * (a ^ 2 + a + 1) := h3uV
        _ ≤ 3 * (a + 1) * a * u + 3 * (2 * a ^ 2 + 3 * a + 2) * u +
              (a + 1) * (a ^ 2 + a + 1) * u := by omega
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h3u (by omega)
  have hpoly : (a + 2) * (a * (3 * (a + 1) * a + 3 * (2 * a ^ 2 + 3 * a + 2) +
      (a + 1) * (a ^ 2 + a + 1)) + 3) ≤ 3 * (a + 1) ^ 5 := by
    zify
    set t : ℤ := (a : ℤ) - 3
    have ht : 0 ≤ t := by dsimp [t]; omega
    have hdiff : 3 * ((a : ℤ) + 1) ^ 5 - ((a : ℤ) + 2) * ((a : ℤ) * (3 * ((a : ℤ) + 1) *
        (a : ℤ) + 3 * (2 * (a : ℤ) ^ 2 + 3 * (a : ℤ) + 2) +
        ((a : ℤ) + 1) * ((a : ℤ) ^ 2 + (a : ℤ) + 1)) + 3) =
        2 * t ^ 5 + 32 * t ^ 4 + 198 * t ^ 3 + 589 * t ^ 2 + 832 * t + 432 := by
      dsimp [t]; ring
    have hp : 0 ≤ 2 * t ^ 5 + 32 * t ^ 4 + 198 * t ^ 3 + 589 * t ^ 2 + 832 * t + 432 := by
      positivity
    linarith
  have hnat_main : (a + 2) * (3 * (a * (x₀ * x₁) + 1)) ≤ 3 * (a + 1) ^ 5 := by
    have h1 : 3 * (a * (x₀ * x₁) + 1) = a * (3 * (x₀ * x₁)) + 3 := by ring
    have h2 : a * (3 * (x₀ * x₁)) + 3 ≤ a * (3 * (a + 1) * a +
        3 * (2 * a ^ 2 + 3 * a + 2) + (a + 1) * (a ^ 2 + a + 1)) + 3 := by
      nlinarith [h3V]
    exact (Nat.mul_le_mul_left (a + 2) (h1 ▸ h2)).trans hpoly
  have hreal_main : ((a : ℝ) + 2) * (((a * (x₀ * x₁) : ℕ) : ℝ) + 1) ≤ ((a : ℝ) + 1) ^ 5 := by
    have h1 : (((a + 2) * (3 * (a * (x₀ * x₁) + 1)) : ℕ) : ℝ) ≤
        (((3 * (a + 1) ^ 5 : ℕ) : ℝ)) := Nat.cast_le.mpr hnat_main
    have hl : (((a + 2) * (3 * (a * (x₀ * x₁) + 1)) : ℕ) : ℝ) =
        3 * (((a : ℝ) + 2) * (((a * (x₀ * x₁) : ℕ) : ℝ) + 1)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add]
      norm_num
      ring
    have hr : (((3 * (a + 1) ^ 5 : ℕ) : ℝ)) = 3 * ((a : ℝ) + 1) ^ 5 := by
      push_cast; ring
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < (a : ℝ) + 2)]
  calc ((a : ℝ) + 2) * (((a * (x₀ * x₁) : ℕ) : ℝ) + 1)
      ≤ ((a : ℝ) + 1) ^ 5 := hreal_main
    _ = ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ 4 := by ring

/-- Bound `D_2 * (m + 1)^2 ≤ ((a + 1) / (a + 2))^2 * (a + 1)^8` for
`r = 2, D_2 ≥ 2, x₀ ≥ a + 4`. -/
theorem r2_Dge2_bound {a x₀ x₁ D m : ℕ} (ha3 : 3 ≤ a) (hx0 : a + 4 ≤ x₀)
    (hx01 : x₀ < x₁) (hP' : (a + 1) * (x₀ - 2) * (x₁ - 1) ≤ a * (x₀ - 1) * x₁)
    (hD2 : 2 ≤ D) (hDx : x₀ * (x₀ - 2) * D ≤ a * (x₀ * x₁))
    (hm : m = (a * (x₀ * x₁) + D - 1) / D) :
    (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
      (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
  let u : ℕ := x₀ - (a + 1)
  obtain ⟨hu3, hu_mul_x1, hu_le_a⟩ := r2_u_bounds hx0 hx01 hP'
  have hx0_eq : x₀ = a + 1 + u := by omega
  have h2V_nat : 2 * (x₀ * x₁) ≤ (a + 1) * (a + 2) * (a + 4) := by
    have h2 : x₀ - 2 = a + u - 1 := by omega
    have hx1_le : ((u : ℤ) - 1) * (x₁ : ℤ) ≤ ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) := by
      have hu' := hu_mul_x1
      rw [h2] at hu'
      zify [show 1 ≤ x₀ - (a + 1) by omega, show 1 ≤ a + u by omega] at hu'
      exact hu'
    have h1z : (2 : ℤ) * ((u : ℤ) - 1) * ((x₀ : ℤ) * (x₁ : ℤ)) ≤
        ((u : ℤ) - 1) * ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((a : ℤ) + 4) := by
      have hx0_z : (x₀ : ℤ) = (a : ℤ) + 1 + (u : ℤ) := by exact_mod_cast hx0_eq
      have hpoly : ((u : ℤ) - 1) * ((a : ℤ) + 4) * ((a : ℤ) + 2) -
          2 * ((a : ℤ) + (u : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) =
          ((u : ℤ) - 3) * ((a : ℤ) ^ 2 + 2 * (a : ℤ) + 2 - 2 * (u : ℤ)) := by ring
      have hnonneg : 0 ≤ ((u : ℤ) - 3) * ((a : ℤ) ^ 2 + 2 * (a : ℤ) + 2 - 2 * (u : ℤ)) := by
        have h1 : (0 : ℤ) ≤ (u : ℤ) - 3 := by omega
        have h2' : (0 : ℤ) ≤ (a : ℤ) ^ 2 + 2 * (a : ℤ) + 2 - 2 * (u : ℤ) := by
          have : (u : ℤ) ≤ (a : ℤ) := by exact_mod_cast hu_le_a
          nlinarith
        exact mul_nonneg h1 h2'
      have hmid : 2 * ((u : ℤ) - 1) * ((x₀ : ℤ) * (x₁ : ℤ)) ≤
          2 * ((a : ℤ) + (u : ℤ) + 1) * ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) := by
        calc 2 * ((u : ℤ) - 1) * ((x₀ : ℤ) * (x₁ : ℤ))
            = 2 * (x₀ : ℤ) * (((u : ℤ) - 1) * (x₁ : ℤ)) := by ring
          _ ≤ 2 * (x₀ : ℤ) * (((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1)) := by
              have : (0 : ℤ) ≤ 2 * (x₀ : ℤ) := by positivity
              exact mul_le_mul_of_nonneg_left hx1_le this
          _ = 2 * ((a : ℤ) + (u : ℤ) + 1) * ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) := by
              rw [hx0_z]; ring
      have hmain : 2 * ((a : ℤ) + (u : ℤ) + 1) * ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) ≤
          ((u : ℤ) - 1) * ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((a : ℤ) + 4) := by
        have ha1_pos : (0 : ℤ) ≤ (a : ℤ) + 1 := by positivity
        have hdiff_mul := mul_le_mul_of_nonneg_left (show 2 * ((a : ℤ) + (u : ℤ) + 1) *
            ((a : ℤ) + (u : ℤ) - 1) ≤ ((u : ℤ) - 1) * ((a : ℤ) + 4) * ((a : ℤ) + 2) by
          linarith) ha1_pos
        linarith
      exact hmid.trans hmain
    have h1nat : (u - 1) * (2 * (x₀ * x₁)) ≤ (u - 1) * ((a + 1) * (a + 2) * (a + 4)) := by
      zify [show 1 ≤ u by omega]
      linarith
    exact Nat.le_of_mul_le_mul_left h1nat (by omega)
  let A_ub : ℝ := ((a : ℝ) * ((a : ℝ) + 1) * ((a : ℝ) + 2) * ((a : ℝ) + 4)) / 2
  have hA_le : ((a * (x₀ * x₁) : ℕ) : ℝ) ≤ A_ub := by
    have h_nat : 2 * (a * (x₀ * x₁)) ≤ a * ((a + 1) * (a + 2) * (a + 4)) := by
      calc 2 * (a * (x₀ * x₁)) = a * (2 * (x₀ * x₁)) := by ring
        _ ≤ a * ((a + 1) * (a + 2) * (a + 4)) := Nat.mul_le_mul_left a h2V_nat
    have h1 : (((2 * (a * (x₀ * x₁)) : ℕ) : ℝ)) ≤
        (((a * ((a + 1) * (a + 2) * (a + 4)) : ℕ) : ℝ)) := Nat.cast_le.mpr h_nat
    rw [Nat.cast_mul (2 : ℕ), Nat.cast_ofNat] at h1
    have hr : (((a * ((a + 1) * (a + 2) * (a + 4)) : ℕ) : ℝ)) = 2 * A_ub := by
      dsimp [A_ub]; push_cast; ring
    linarith
  have hx0_35 : 35 ≤ x₀ * (x₀ - 2) :=
    Nat.mul_le_mul (by omega : 7 ≤ x₀) (by omega : 5 ≤ x₀ - 2)
  have hD_le_aub : (D : ℝ) ≤ A_ub / 35 := by
    have h35D : 35 * D ≤ a * (x₀ * x₁) := le_trans (Nat.mul_le_mul_right D hx0_35) hDx
    have h1 : (((35 * D : ℕ) : ℝ)) ≤ ((a * (x₀ * x₁) : ℕ) : ℝ) := Nat.cast_le.mpr h35D
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  have hD_pos : 0 < D := by omega
  have hstep1 : (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
      (((a * (x₀ * x₁) : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) :=
    ceil_div_mul_sq_le hD_pos hm
  have hstep2 : (((a * (x₀ * x₁) : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) ≤
      A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 35) := by
    have hdiv := div_add_two_mul_sq_le (A := ((a * (x₀ * x₁) : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hD2) hD_le_aub
    have hsq_le : ((a * (x₀ * x₁) : ℕ) : ℝ) ^ 2 / 2 ≤ A_ub ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2) (by norm_num)
    linarith
  have ha_r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
  have hpoly : A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 35) ≤
      (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
    set x : ℝ := (a : ℝ)
    have hA_expr : A_ub = x * (x + 1) * (x + 2) * (x + 4) / 2 := rfl
    have hx2_le : (x + 2) ^ 2 ≤ (25 / 16 : ℝ) * (x + 1) ^ 2 := by
      have : (25 / 16 : ℝ) * (x + 1) ^ 2 - (x + 2) ^ 2 =
          (9 * x ^ 2 - 14 * x - 39) / 16 := by ring
      have hpos : 0 ≤ 9 * x ^ 2 - 14 * x - 39 := by nlinarith
      linarith
    have hx2_1 : x + 2 ≤ (5 / 4 : ℝ) * (x + 1) := by linarith
    have hAx2_1 : A_ub * (x + 2) ≤ (625 / 512 : ℝ) * (x + 1) ^ 5 := by
      rw [hA_expr]
      have h1 : x * (x + 4) ≤ (x + 2) ^ 2 := by nlinarith
      have h2 : A_ub * (x + 2) ≤ (1 / 2 : ℝ) * (x + 1) * (x + 2) ^ 4 := by
        calc x * (x + 1) * (x + 2) * (x + 4) / 2 * (x + 2)
            = (x * (x + 4)) * ((1 / 2 : ℝ) * (x + 1) * (x + 2) ^ 2) := by ring
          _ ≤ (x + 2) ^ 2 * ((1 / 2 : ℝ) * (x + 1) * (x + 2) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / 2 : ℝ) * (x + 1) * (x + 2) ^ 4 := by ring
      have h3 : (x + 2) ^ 4 ≤ (625 / 256 : ℝ) * (x + 1) ^ 4 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ (x + 1) by linarith]
    have h_sq_part : (A_ub * (x + 2)) ^ 2 ≤ (390625 / 262144 : ℝ) * (x + 1) ^ 10 := by
      have := pow_le_pow_left₀ (by positivity) hAx2_1 2
      calc (A_ub * (x + 2)) ^ 2 ≤ ((625 / 512 : ℝ) * (x + 1) ^ 5) ^ 2 := this
        _ = (390625 / 262144 : ℝ) * (x + 1) ^ 10 := by ring
    have h_term2 : (144 / 35 : ℝ) * A_ub * (x + 2) ^ 2 ≤
        (144 / 35 : ℝ) * (625 / 512 : ℝ) * (5 / 4 : ℝ) * (x + 1) ^ 6 := by
      have h1 : A_ub * (x + 2) * (x + 2) ≤
          (625 / 512 : ℝ) * (x + 1) ^ 5 * ((5 / 4 : ℝ) * (x + 1)) :=
        mul_le_mul hAx2_1 hx2_1 (by positivity) (by positivity)
      calc (144 / 35 : ℝ) * A_ub * (x + 2) ^ 2
          = (144 / 35 : ℝ) * (A_ub * (x + 2) * (x + 2)) := by ring
        _ ≤ (144 / 35 : ℝ) * ((625 / 512 : ℝ) * (x + 1) ^ 5 * ((5 / 4 : ℝ) * (x + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (144 / 35 : ℝ) * (625 / 512 : ℝ) * (5 / 4 : ℝ) * (x + 1) ^ 6 := by ring
    have h_x1_4 : (256 : ℝ) ≤ (x + 1) ^ 4 := by
      have : (4 : ℝ) ≤ x + 1 := by linarith
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 4
      norm_num at this
      exact this
    have h_x6_10 : (256 : ℝ) * (x + 1) ^ 6 ≤ (x + 1) ^ 10 := by
      rw [show (x + 1) ^ 10 = (x + 1) ^ 6 * (x + 1) ^ 4 by ring, mul_comm (256 : ℝ)]
      exact mul_le_mul_of_nonneg_left h_x1_4 (by positivity)
    have h_lin_bound : (144 / 35 : ℝ) * A_ub * (x + 2) ^ 2 ≤ (1 / 4 : ℝ) * (x + 1) ^ 10 := by
      have h_c : (144 / 35 : ℝ) * (625 / 512 : ℝ) * (5 / 4 : ℝ) ≤ (1 / 4 : ℝ) * 256 := by
        norm_num
      calc (144 / 35 : ℝ) * A_ub * (x + 2) ^ 2
          ≤ (144 / 35 : ℝ) * (625 / 512 : ℝ) * (5 / 4 : ℝ) * (x + 1) ^ 6 := h_term2
        _ ≤ ((1 / 4 : ℝ) * 256) * (x + 1) ^ 6 :=
            mul_le_mul_of_nonneg_right h_c (by positivity)
        _ = (1 / 4 : ℝ) * (256 * (x + 1) ^ 6) := by ring
        _ ≤ (1 / 4 : ℝ) * (x + 1) ^ 10 := mul_le_mul_of_nonneg_left h_x6_10 (by norm_num)
    have h_direct : (A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 35)) * (x + 2) ^ 2 ≤
        (x + 1) ^ 10 := by
      calc (A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 35)) * (x + 2) ^ 2
          = (A_ub * (x + 2)) ^ 2 / 2 + (144 / 35 : ℝ) * A_ub * (x + 2) ^ 2 := by ring
        _ ≤ (390625 / 262144 : ℝ) * (x + 1) ^ 10 / 2 + (1 / 4 : ℝ) * (x + 1) ^ 10 :=
            add_le_add (div_le_div_of_nonneg_right h_sq_part (by norm_num)) h_lin_bound
        _ = (521697 / 524288 : ℝ) * (x + 1) ^ 10 := by ring
        _ ≤ 1 * (x + 1) ^ 10 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (x + 1) ^ 10 := one_mul _
    rw [div_pow (x + 1), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (x + 2) ^ 2)]
    simpa [show (x + 1) ^ 2 * (x + 1) ^ 8 = (x + 1) ^ 10 by ring] using h_direct
  exact hstep1.trans (hstep2.trans hpoly)

/-- Bound `D_2 * (m + 1)^2 ≤ ((a + 1) / (a + 2))^2 * (a + 1)^8` for
`r = 2, x₀ = a + 3, a ≥ 2`. -/
theorem r2_x0_add_three_bound {a x₀ x₁ D m : ℕ} (ha2 : 2 ≤ a) (hx0 : x₀ = a + 3)
    (hP' : (a + 1) * (x₀ - 2) * (x₁ - 1) ≤ a * (x₀ - 1) * x₁)
    (hD_eq : D = (a + 1) * (x₀ - 1) * (x₁ - 1) - a * x₀ * x₁)
    (hD_pos : 0 < D) (hm : m = (a * (x₀ * x₁) + D - 1) / D) :
    (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
      (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
  have hx1_pos : 1 ≤ x₁ := by
    by_contra hx1_0
    have hx1z : x₁ = 0 := by omega
    rw [hx1z] at hD_eq
    simp at hD_eq
    omega
  have hx1_le : x₁ ≤ (a + 1) ^ 2 := by
    have h1 : x₀ - 1 = a + 2 := by omega
    have h2 : x₀ - 2 = a + 1 := by omega
    rw [h1, h2] at hP'
    zify [hx1_pos] at hP'
    have hx1z : (x₁ : ℤ) ≤ ((a : ℤ) + 1) ^ 2 := by nlinarith
    exact_mod_cast hx1z
  have hD_formula : D + (a + 1) * (a + 2) = 2 * x₁ := by
    have hlt : a * x₀ * x₁ < (a + 1) * (x₀ - 1) * (x₁ - 1) :=
      Nat.lt_of_sub_pos (hD_eq ▸ hD_pos)
    have hDz : (D : ℤ) = 2 * (x₁ : ℤ) - ((a : ℤ) + 1) * ((a : ℤ) + 2) := by
      zify [hlt.le, show 1 ≤ x₀ by omega, hx1_pos] at hD_eq
      have hx0_z : (x₀ : ℤ) = (a : ℤ) + 3 := by exact_mod_cast hx0
      rw [hx0_z] at hD_eq
      linarith [show ((a : ℤ) + 1) * ((a : ℤ) + 3 - 1) * ((x₁ : ℤ) - 1) -
          (a : ℤ) * ((a : ℤ) + 3) * (x₁ : ℤ) =
          2 * (x₁ : ℤ) - ((a : ℤ) + 1) * ((a : ℤ) + 2) by ring]
    zify
    linarith [hDz]
  have hD_even : 2 ∣ D := by
    have h2 : 2 ∣ (a + 1) * (a + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (a + 1))
    omega
  have hD_ge2 : 2 ≤ D := by
    rcases hD_even with ⟨k, rfl⟩
    omega
  rcases eq_or_lt_of_le hD_ge2 with rfl | hD_gt2
  · have h2x1 : 2 * x₁ = a ^ 2 + 3 * a + 4 := by linarith [hD_formula]
    have h4m1 : 4 * (m + 1) ≤ a * (a + 3) * (a ^ 2 + 3 * a + 4) + 6 := by
      have hm_le : 2 * m ≤ a * (x₀ * x₁) + 1 := by
        rw [hm]
        have := Nat.mul_div_le (a * (x₀ * x₁) + 2 - 1) 2
        omega
      calc 4 * (m + 1) = 2 * (2 * m) + 4 := by ring
        _ ≤ 2 * (a * (x₀ * x₁) + 1) + 4 := by omega
        _ = a * (a + 3) * (2 * x₁) + 6 := by rw [hx0]; ring
        _ = a * (a + 3) * (a ^ 2 + 3 * a + 4) + 6 := by rw [h2x1]
    have hpoly2 : 2 * (a + 2) * (a * (a + 3) * (a ^ 2 + 3 * a + 4) + 6) ≤ 5 * (a + 1) ^ 5 := by
      zify
      set t : ℤ := (a : ℤ) - 2
      have ht : 0 ≤ t := by dsimp [t]; omega
      have h_id : 5 * ((a : ℤ) + 1) ^ 5 -
          2 * ((a : ℤ) + 2) * ((a : ℤ) * ((a : ℤ) + 3) * ((a : ℤ) ^ 2 + 3 * (a : ℤ) + 4) + 6) =
          3 * t ^ 5 + 39 * t ^ 4 + 192 * t ^ 3 + 430 * t ^ 2 + 389 * t + 47 := by
        dsimp [t]; ring
      have hp : 0 ≤ 3 * t ^ 5 + 39 * t ^ 4 + 192 * t ^ 3 + 430 * t ^ 2 + 389 * t + 47 := by
        positivity
      linarith
    have h4m1_r : (8 : ℝ) * ((a : ℝ) + 2) * ((m : ℝ) + 1) ≤ 5 * ((a : ℝ) + 1) ^ 5 := by
      have h_nat : 2 * (a + 2) * (4 * (m + 1)) ≤ 5 * (a + 1) ^ 5 :=
        (Nat.mul_le_mul_left (2 * (a + 2)) h4m1).trans hpoly2
      have h1 : (((2 * (a + 2) * (4 * (m + 1)) : ℕ) : ℝ)) ≤
          (((5 * (a + 1) ^ 5 : ℕ) : ℝ)) := Nat.cast_le.mpr h_nat
      push_cast at h1
      linarith
    have hsq_r : (64 : ℝ) * ((a : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ 25 * ((a : ℝ) + 1) ^ 10 := by
      have h1 := pow_le_pow_left₀ (by positivity) h4m1_r 2
      linarith
    rw [div_pow ((a : ℝ) + 1), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < ((a : ℝ) + 2) ^ 2)]
    norm_num only [Nat.cast_ofNat]
    have h10 : 0 ≤ ((a : ℝ) + 1) ^ 10 := by positivity
    have hid : ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 1) ^ 8 = ((a : ℝ) + 1) ^ 10 := by ring
    linarith
  · have hD_ge4 : 4 ≤ D := by
      rcases hD_even with ⟨k, rfl⟩
      omega
    have hD_le : D ≤ a * (a + 1) := by
      have : 2 * x₁ ≤ 2 * (a + 1) ^ 2 := by nlinarith
      nlinarith [hD_formula]
    have hA_le : a * (x₀ * x₁) ≤ a * (a + 3) * (a + 1) ^ 2 := by
      calc a * (x₀ * x₁) = a * (a + 3) * x₁ := by rw [hx0]; ring
        _ ≤ a * (a + 3) * (a + 1) ^ 2 := Nat.mul_le_mul_left _ hx1_le
    set A_ub : ℝ := (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) ^ 2
    have hA_r : ((a * (x₀ * x₁) : ℕ) : ℝ) ≤ A_ub := by
      calc ((a * (x₀ * x₁) : ℕ) : ℝ)
          ≤ ((a * (a + 3) * (a + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hA_le
        _ = A_ub := by dsimp [A_ub]; push_cast; ring
    have hD_max_r : (D : ℝ) ≤ (a : ℝ) * ((a : ℝ) + 1) := by exact_mod_cast hD_le
    have hstep1 : (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
        (((a * (x₀ * x₁) : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) :=
      ceil_div_mul_sq_le hD_pos hm
    have hstep2 : (((a * (x₀ * x₁) : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) ≤
        A_ub ^ 2 / 4 + 4 * A_ub + 4 * ((a : ℝ) * ((a : ℝ) + 1)) := by
      have hdiv := div_add_two_mul_sq_le (A := ((a * (x₀ * x₁) : ℕ) : ℝ))
        (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hD_ge4) hD_max_r
      have hsq : ((a * (x₀ * x₁) : ℕ) : ℝ) ^ 2 / 4 ≤ A_ub ^ 2 / 4 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_r 2) (by norm_num)
      linarith
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hpoly : A_ub ^ 2 / 4 + 4 * A_ub + 4 * ((a : ℝ) * ((a : ℝ) + 1)) ≤
        (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
      rw [div_pow ((a : ℝ) + 1), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < ((a : ℝ) + 2) ^ 2)]
      set t : ℝ := (a : ℝ) - 2
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hdiff : ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 1) ^ 8 -
          (A_ub ^ 2 / 4 + 4 * A_ub + 4 * ((a : ℝ) * ((a : ℝ) + 1))) * ((a : ℝ) + 2) ^ 2 =
          (3 * t ^ 10 + 86 * t ^ 9 + 1105 * t ^ 8 + 8384 * t ^ 7 + 41613 * t ^ 6 +
            141158 * t ^ 5 + 330987 * t ^ 4 + 527900 * t ^ 3 + 544224 * t ^ 2 +
            323224 * t + 82020) / 4 := by
        dsimp [A_ub, t]; ring
      have hpos : 0 ≤ (3 * t ^ 10 + 86 * t ^ 9 + 1105 * t ^ 8 + 8384 * t ^ 7 + 41613 * t ^ 6 +
          141158 * t ^ 5 + 330987 * t ^ 4 + 527900 * t ^ 3 + 544224 * t ^ 2 +
          323224 * t + 82020) / 4 := by positivity
      linarith
    exact hstep1.trans (hstep2.trans hpoly)

/-- Bound `D_r * (m + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2` for
`r ≥ 3, D_r ≥ 4, x₀ = a + 3`. -/
theorem rge3_x0_add_three_Dge4_bound {a r s V D m : ℕ} (ha : 1 ≤ a) (hr : 3 ≤ r)
    (hs : 2 ≤ s) (hD4 : 4 ≤ D)
    (hDx : (a + 1) * (a + 3) * D ≤ a * V)
    (hAV : ((a * V : ℕ) : ℝ) ≤ (((a : ℝ) + 3) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ r))
    (hm : m = (a * V + D - 1) / D) :
    (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by
  set X : ℝ := ((a : ℝ) + 1) ^ (2 ^ r)
  set A_ub : ℝ := (((a : ℝ) + 3) / ((a : ℝ) + 2)) * X
  have hD_le : (D : ℝ) ≤ A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3)) := by
    have h1 : (((a + 1) * (a + 3) * D : ℕ) : ℝ) ≤ ((a * V : ℕ) : ℝ) := Nat.cast_le.mpr hDx
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a : ℝ) + 1) * ((a : ℝ) + 3))]
    calc (D : ℝ) * (((a : ℝ) + 1) * ((a : ℝ) + 3))
        = (((a + 1) * (a + 3) * D : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((a * V : ℕ) : ℝ) := h1
      _ ≤ A_ub := hAV
  have hD_pos : 0 < D := by omega
  have hstep1 : (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
      (((a * V : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) :=
    ceil_div_mul_sq_le hD_pos hm
  have hstep2 : (((a * V : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) ≤
      A_ub ^ 2 / 4 + 4 * A_ub + 4 * (A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3))) := by
    have hdiv := div_add_two_mul_sq_le (A := ((a * V : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hD4) hD_le
    have hsq : ((a * V : ℕ) : ℝ) ^ 2 / 4 ≤ A_ub ^ 2 / 4 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAV 2) (by norm_num)
    linarith
  have h8 : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · rw [partBFactor_one s]
    have hX256 : (256 : ℝ) ≤ X := by
      have : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) h8
      norm_num at this
      simpa [X, one_add_one_eq_two] using this
    norm_num only [Nat.cast_one, one_add_one_eq_two] at hstep2 ⊢
    have hAub_eq : A_ub = (4 / 3 : ℝ) * X := by dsimp [A_ub]; norm_num
    rw [hAub_eq] at hstep2
    have hcalc : ((4 / 3 : ℝ) * X) ^ 2 / 4 + 4 * ((4 / 3 : ℝ) * X) +
        4 * ((4 / 3 : ℝ) * X / (((1 : ℝ) + 1) * ((1 : ℝ) + 3))) =
        (4 / 9 : ℝ) * X ^ 2 + (6 : ℝ) * X := by ring
    have hle_half : (4 / 9 : ℝ) * X ^ 2 + (6 : ℝ) * X ≤ (1 / 2 : ℝ) * X ^ 2 := by nlinarith
    linarith
  · have ha2 : 2 ≤ a := by omega
    rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega : s ≠ 1)]
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hX_ge : (6561 : ℝ) ≤ X := by
      have h1 : (3 : ℝ) ≤ (a : ℝ) + 1 := by linarith
      have h2 : (3 : ℝ) ^ 8 ≤ ((a : ℝ) + 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      have h3 : ((a : ℝ) + 1) ^ 8 ≤ X := pow_le_pow_right₀ (by linarith) h8
      norm_num at h2
      exact h2.trans h3
    have h4A : 4 * A_ub + 4 * (A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3))) ≤ (5 / 6 : ℝ) * X * 8 := by
      have h1 : ((a : ℝ) + 3) / ((a : ℝ) + 2) ≤ 5 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : A_ub ≤ (5 / 4 : ℝ) * X := by
        dsimp [A_ub]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (12 : ℝ) ≤ ((a : ℝ) + 1) * ((a : ℝ) + 3) := by nlinarith
      have h4 : A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3)) ≤ A_ub / 12 :=
        div_le_div_of_nonneg_left (by dsimp [A_ub]; positivity) (by norm_num) h3
      linarith
    have hlin : (4 : ℝ) * A_ub + 4 * (A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3))) ≤
        (1 / 100 : ℝ) * X ^ 2 := by nlinarith
    have hquad : A_ub ^ 2 / 4 = (((a : ℝ) + 3) / ((a : ℝ) + 2)) ^ 2 / 4 * X ^ 2 := by
      dsimp [A_ub]; ring
    have hcoef : (((a : ℝ) + 3) / ((a : ℝ) + 2)) ^ 2 / 4 + 1 / 100 ≤
        (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 := by
      rw [div_pow ((a : ℝ) + 3), div_pow ((a : ℝ) + 1), div_div,
        div_add_div _ _ (by positivity) (by norm_num),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h_id : ((a : ℝ) + 1) ^ 2 * (((a : ℝ) + 2) ^ 2 * 4 * 100) -
          (((a : ℝ) + 3) ^ 2 * 100 + ((a : ℝ) + 2) ^ 2 * 4) * ((a : ℝ) + 2) ^ 2 =
          ((a : ℝ) + 2) ^ 2 * (296 * (a : ℝ) ^ 2 + 184 * (a : ℝ) - 516) := by ring
      have h_p : 0 ≤ 296 * (a : ℝ) ^ 2 + 184 * (a : ℝ) - 516 := by nlinarith
      have h_mul : 0 ≤ ((a : ℝ) + 2) ^ 2 * (296 * (a : ℝ) ^ 2 + 184 * (a : ℝ) - 516) :=
        mul_nonneg (by positivity) h_p
      linarith
    calc (D : ℝ) * ((m : ℝ) + 1) ^ 2
        ≤ A_ub ^ 2 / 4 + (4 * A_ub + 4 * (A_ub / (((a : ℝ) + 1) * ((a : ℝ) + 3)))) := by
          linarith [hstep1, hstep2]
      _ ≤ (((a : ℝ) + 3) / ((a : ℝ) + 2)) ^ 2 / 4 * X ^ 2 + (1 / 100 : ℝ) * X ^ 2 := by
          linarith [hquad, hlin]
      _ = ((((a : ℝ) + 3) / ((a : ℝ) + 2)) ^ 2 / 4 + 1 / 100) * X ^ 2 := by ring
      _ ≤ (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * X ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Bound `D_r * (m + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2` for
`r ≥ 3, D_r = 2, x₀ = a + 3`. -/
theorem rge3_x0_add_three_D2_bound {a r s : ℕ} {x : Fin r → ℕ}
    (ha : 1 ≤ a) (hr : 3 ≤ r) (hs : 2 ≤ s) (hmono : StrictMono x)
    (hx0 : x ⟨0, by omega⟩ = a + 3) (hx_last : x ⟨r - 1, by omega⟩ ≤ (a + 2) ^ 2 - 1) :
    let V := ∏ j : Fin r, x j
    let m := (a * V + 2 - 1) / 2
    (2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by
  intro V m
  have hm_le : 2 * m ≤ a * V + 1 := by
    dsimp [m]
    exact Nat.mul_div_le (a * V + 2 - 1) 2
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · rw [partBFactor_one s]
    have hx_le8 : ∀ j : Fin r, x j ≤ 8 := fun j ↦ by
      rcases eq_or_lt_of_le (show j.1 ≤ r - 1 by omega) with hj_eq | hj_lt
      · have : x j = x ⟨r - 1, by omega⟩ := by congr 1; exact Fin.ext hj_eq
        omega
      · have hlt : x j < x ⟨r - 1, by omega⟩ := hmono hj_lt
        omega
    have hr_le5 : r ≤ 5 := by
      have h0_4 : 4 + (r - 1) ≤ x ⟨r - 1, by omega⟩ := by
        have hstep : ∀ k (hk : k < r), x ⟨0, by omega⟩ + k ≤ x ⟨k, hk⟩ := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            have hk' : k < r := by omega
            have h1 := ihk hk'
            have h2 := hmono (show (⟨k, hk'⟩ : Fin r) < ⟨k + 1, hk⟩ by
              exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
            omega
        have := hstep (r - 1) (by omega)
        rw [hx0] at this
        exact this
      omega
    rcases (by omega : r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl
    · have hx2_le8 : x 2 ≤ 8 := hx_le8 2
      have hx1_le7 : x 1 ≤ 7 := by
        have := hmono (show (1 : Fin 3) < 2 by decide)
        omega
      have hV_le : 1 * V ≤ 224 := by
        dsimp [V]
        rw [Fin.prod_univ_three]
        have hx0' : x 0 = 4 := hx0
        rw [hx0']
        calc 1 * (4 * x 1 * x 2) ≤ 1 * (4 * 7 * 8) := by nlinarith
          _ = 224 := by norm_num
      have hm1 : 2 * (m + 1) ≤ 227 := by omega
      have h_nat : 4 * (m + 1) ^ 2 ≤ 227 ^ 2 := by
        calc 4 * (m + 1) ^ 2 = (2 * (m + 1)) ^ 2 := by ring
          _ ≤ 227 ^ 2 := Nat.pow_le_pow_left hm1 2
      have h_r : (2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (227 ^ 2 : ℝ) / 2 := by
        have : (((4 * (m + 1) ^ 2 : ℕ) : ℝ)) ≤ (((227 ^ 2 : ℕ) : ℝ)) := Nat.cast_le.mpr h_nat
        push_cast at this
        linarith
      norm_num only [Nat.cast_one, one_add_one_eq_two]
      have h_num : (227 ^ 2 : ℝ) / 2 ≤ 32768 := by norm_num
      exact h_r.trans h_num
    · have hx3_le8 : x 3 ≤ 8 := hx_le8 3
      have hx2_le7 : x 2 ≤ 7 := by have := hmono (show (2 : Fin 4) < 3 by decide); omega
      have hx1_le6 : x 1 ≤ 6 := by have := hmono (show (1 : Fin 4) < 2 by decide); omega
      have hV_le : 1 * V ≤ 1344 := by
        dsimp [V]
        rw [Fin.prod_univ_four]
        have hx0' : x 0 = 4 := hx0
        rw [hx0']
        have h12 : x 1 * x 2 ≤ 42 := Nat.mul_le_mul hx1_le6 hx2_le7
        have h123 : x 1 * x 2 * x 3 ≤ 42 * 8 := Nat.mul_le_mul h12 hx3_le8
        calc 1 * (4 * x 1 * x 2 * x 3) = 4 * (x 1 * x 2 * x 3) := by ring
          _ ≤ 4 * (42 * 8) := Nat.mul_le_mul_left 4 h123
          _ = 1344 := by norm_num
      have hm1 : 2 * (m + 1) ≤ 1347 := by omega
      have h_nat : 4 * (m + 1) ^ 2 ≤ 1347 ^ 2 := by
        calc 4 * (m + 1) ^ 2 = (2 * (m + 1)) ^ 2 := by ring
          _ ≤ 1347 ^ 2 := Nat.pow_le_pow_left hm1 2
      have h_r : (2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (1347 ^ 2 : ℝ) / 2 := by
        have : (((4 * (m + 1) ^ 2 : ℕ) : ℝ)) ≤ (((1347 ^ 2 : ℕ) : ℝ)) := Nat.cast_le.mpr h_nat
        push_cast at this
        linarith
      norm_num only [Nat.cast_one, one_add_one_eq_two]
      have h_num : (1347 ^ 2 : ℝ) / 2 ≤ 2147483648 := by norm_num
      exact h_r.trans h_num
    · have hx4_le8 : x 4 ≤ 8 := hx_le8 4
      have hx3_le7 : x 3 ≤ 7 := by have := hmono (show (3 : Fin 5) < 4 by decide); omega
      have hx2_le6 : x 2 ≤ 6 := by have := hmono (show (2 : Fin 5) < 3 by decide); omega
      have hx1_le5 : x 1 ≤ 5 := by have := hmono (show (1 : Fin 5) < 2 by decide); omega
      have hV_le : 1 * V ≤ 6720 := by
        dsimp [V]
        rw [Fin.prod_univ_five]
        have hx0' : x 0 = 4 := hx0
        rw [hx0']
        have h12 : x 1 * x 2 ≤ 30 := Nat.mul_le_mul hx1_le5 hx2_le6
        have h34 : x 3 * x 4 ≤ 56 := Nat.mul_le_mul hx3_le7 hx4_le8
        have h1234 : x 1 * x 2 * (x 3 * x 4) ≤ 30 * 56 := Nat.mul_le_mul h12 h34
        calc 1 * (4 * x 1 * x 2 * x 3 * x 4) = 4 * (x 1 * x 2 * (x 3 * x 4)) := by ring
          _ ≤ 4 * (30 * 56) := Nat.mul_le_mul_left 4 h1234
          _ = 6720 := by norm_num
      have hm1 : 2 * (m + 1) ≤ 6723 := by omega
      have h_nat : 4 * (m + 1) ^ 2 ≤ 6723 ^ 2 := by
        calc 4 * (m + 1) ^ 2 = (2 * (m + 1)) ^ 2 := by ring
          _ ≤ 6723 ^ 2 := Nat.pow_le_pow_left hm1 2
      have h_r : (2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (6723 ^ 2 : ℝ) / 2 := by
        have : (((4 * (m + 1) ^ 2 : ℕ) : ℝ)) ≤ (((6723 ^ 2 : ℕ) : ℝ)) := Nat.cast_le.mpr h_nat
        push_cast at this
        linarith
      norm_num only [Nat.cast_one, one_add_one_eq_two]
      have h_num : (6723 ^ 2 : ℝ) / 2 ≤ 9223372036854775808 := by norm_num
      exact h_r.trans h_num
  · have ha2 : 2 ≤ a := by omega
    rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega : s ≠ 1)]
    have hx_le : ∀ j : Fin r, x j ≤ (a + 2) ^ 2 := fun j ↦ by
      rcases eq_or_lt_of_le (show j.1 ≤ r - 1 by omega) with hj_eq | hj_lt
      · have : x j = x ⟨r - 1, by omega⟩ := by congr 1; exact Fin.ext hj_eq
        omega
      · have hlt : x j < x ⟨r - 1, by omega⟩ := hmono hj_lt
        omega
    have hV_le : a * V ≤ (a + 2) ^ (2 * r) - 3 := by
      have hprod_tail : ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩ ≤ ((a + 2) ^ 2) ^ (r - 1) := by
        calc ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩
            ≤ ∏ _j : Fin (r - 1), (a + 2) ^ 2 := Finset.prod_le_prod fun j _ ↦ hx_le _
          _ = ((a + 2) ^ 2) ^ (r - 1) := by simp
      have hV_split : V = (a + 3) * ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩ := by
        dsimp [V]
        have hr_eq : r = (r - 1) + 1 := by omega
        calc ∏ j : Fin r, x j
            = ∏ j : Fin ((r - 1) + 1), x ⟨j.1, by omega⟩ :=
              Finset.prod_equiv (Fin.castOrderIso hr_eq).toEquiv (by simp) (fun _ _ ↦ rfl)
          _ = x ⟨0, by omega⟩ * ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩ := by
              rw [Fin.prod_univ_succ]; rfl
          _ = (a + 3) * ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩ := by rw [hx0]
      have h_pow_ge3 : 3 ≤ ((a + 2) ^ 2) ^ (r - 1) := by
        have h16 : 16 ≤ (a + 2) ^ 2 := by nlinarith
        have h2 : (a + 2) ^ 2 ≤ ((a + 2) ^ 2) ^ (r - 1) :=
          Nat.le_self_pow (by omega : r - 1 ≠ 0) _
        omega
      have ha_prod : a * (a + 3) ≤ (a + 2) ^ 2 - 1 := by
        zify [show 1 ≤ (a + 2) ^ 2 by nlinarith]
        nlinarith
      have h_full : a * V ≤ ((a + 2) ^ 2 - 1) * ((a + 2) ^ 2) ^ (r - 1) := by
        rw [hV_split, ← mul_assoc]
        exact Nat.mul_le_mul ha_prod hprod_tail
      have h_diff : ((a + 2) ^ 2 - 1) * ((a + 2) ^ 2) ^ (r - 1) ≤ (a + 2) ^ (2 * r) - 3 := by
        have h_pow_r : (a + 2) ^ 2 * ((a + 2) ^ 2) ^ (r - 1) = (a + 2) ^ (2 * r) := by
          rw [← pow_succ', ← pow_mul]
          congr 1
          omega
        have h_eq1 : ((a + 2) ^ 2 - 1) * ((a + 2) ^ 2) ^ (r - 1) =
            (a + 2) ^ (2 * r) - ((a + 2) ^ 2) ^ (r - 1) := by
          rw [Nat.mul_sub_right_distrib, one_mul, h_pow_r]
        omega
      exact h_full.trans h_diff
    have hpow3 : 3 ≤ (a + 2) ^ (2 * r) :=
      le_trans (by nlinarith : 3 ≤ a + 2) (Nat.le_self_pow (by omega) (a + 2))
    have hm1 : 2 * (m + 1) ≤ (a + 2) ^ (2 * r) := by omega
    have ha2_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have h_base : ((a : ℝ) + 2) ^ 6 ≤ (64 / 81 : ℝ) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
      have h3 : (81 : ℝ) * ((a : ℝ) + 2) ^ 3 ≤ (64 : ℝ) * ((a : ℝ) + 1) ^ 4 := by
        set t : ℝ := (a : ℝ) - 2
        have ht : 0 ≤ t := by dsimp [t]; linarith
        have hid : 64 * ((a : ℝ) + 1) ^ 4 - 81 * ((a : ℝ) + 2) ^ 3 =
            64 * t ^ 4 + 687 * t ^ 3 + 2484 * t ^ 2 + 3024 * t := by
          dsimp [t]; ring
        have hp : 0 ≤ 64 * t ^ 4 + 687 * t ^ 3 + 2484 * t ^ 2 + 3024 * t := by positivity
        linarith
      have h3' : ((a : ℝ) + 2) ^ 3 ≤ (64 / 81 : ℝ) * ((a : ℝ) + 1) ^ 4 := by linarith
      have := pow_le_pow_left₀ (by positivity) h3' 2
      linarith
    have h_ind : ∀ k, 3 ≤ k →
        ((a : ℝ) + 2) ^ (2 * k) ≤ (64 / 81 : ℝ) ^ 2 * ((a : ℝ) + 1) ^ (2 ^ k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [show 2 * 3 = 6 by norm_num, show 2 ^ 3 = 8 by norm_num]
        exact h_base
      | succ k hk ih =>
        have hk8 : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ (2 ^ k) := by
          have h2k : 8 ≤ 2 ^ k := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          have h8_le : ((a : ℝ) + 1) ^ 8 ≤ ((a : ℝ) + 1) ^ (2 ^ k) :=
            pow_le_pow_right₀ (by linarith) h2k
          have h2_8 : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ 8 := by
            have : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ 4 := by
              have : ((a : ℝ) + 1) ^ 4 - ((a : ℝ) + 2) ^ 2 =
                  ((a : ℝ) - 1) ^ 4 + 8 * ((a : ℝ) - 1) ^ 3 + 23 * ((a : ℝ) - 1) ^ 2 +
                    26 * ((a : ℝ) - 1) + 7 := by ring
              have : 0 ≤ (a : ℝ) - 1 := by linarith
              nlinarith
            have : (1 : ℝ) ≤ ((a : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
            nlinarith
          exact h2_8.trans h8_le
        calc ((a : ℝ) + 2) ^ (2 * (k + 1))
            = ((a : ℝ) + 2) ^ (2 * k) * ((a : ℝ) + 2) ^ 2 := by rw [mul_add, mul_one, pow_add]
          _ ≤ ((64 / 81 : ℝ) ^ 2 * ((a : ℝ) + 1) ^ (2 ^ k)) * ((a : ℝ) + 1) ^ (2 ^ k) :=
              mul_le_mul ih hk8 (by positivity) (by positivity)
          _ = (64 / 81 : ℝ) ^ 2 * ((a : ℝ) + 1) ^ (2 ^ (k + 1)) := by
              rw [mul_assoc, ← pow_add, ← mul_two, ← pow_succ]
    have h_step := h_ind r hr
    have hm1_r : (2 : ℝ) * ((m : ℝ) + 1) ≤ ((a : ℝ) + 2) ^ (2 * r) := by
      have : (((2 * (m + 1) : ℕ) : ℝ)) ≤ ((((a + 2) ^ (2 * r) : ℕ) : ℝ)) := Nat.cast_le.mpr hm1
      push_cast at this
      exact this
    have h_coef : (64 / 81 : ℝ) ^ 2 ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
      have h1 : (3 / 4 : ℝ) ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : (64 / 81 : ℝ) ^ 2 ≤ 3 / 4 := by norm_num
      exact h2.trans h1
    have h_2m : (2 : ℝ) * ((m : ℝ) + 1) ≤
        (((a : ℝ) + 1) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ r) :=
      hm1_r.trans (h_step.trans (mul_le_mul_of_nonneg_right h_coef (by positivity)))
    have h_sq := pow_le_pow_left₀ (by positivity) h_2m 2
    calc (2 : ℝ) * ((m : ℝ) + 1) ^ 2
        ≤ (4 : ℝ) * ((m : ℝ) + 1) ^ 2 := by
          have hm_nn : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
          nlinarith
      _ = ((2 : ℝ) * ((m : ℝ) + 1)) ^ 2 := by ring
      _ ≤ ((((a : ℝ) + 1) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := h_sq
      _ = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by ring

/-- Bound `(a * V + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2` for `r ≥ 3, D_r = 1, x₀ ≥ a + 4`. -/
theorem rge3_x0_ge_add_four_D1_bound {a r s x₀ V : ℕ} (ha : 1 ≤ a) (hr : 3 ≤ r)
    (hs : 2 ≤ s) (hx0 : a + 4 ≤ x₀)
    (hAV : ((a * V : ℕ) : ℝ) ≤
      ((x₀ : ℝ) / ((x₀ : ℝ) - 1)) * partBFactor a (r - 1) * ((a : ℝ) + 1) ^ (2 ^ r)) :
    ((1 : ℕ) : ℝ) * (((a * V : ℕ) : ℝ) + 1) ^ 2 ≤
      partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by
  set X : ℝ := ((a : ℝ) + 1) ^ (2 ^ r)
  have h8 : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hx0_mono : (x₀ : ℝ) / ((x₀ : ℝ) - 1) ≤ ((a : ℝ) + 4) / ((a : ℝ) + 3) := by
    have h4 : (a : ℝ) + 4 ≤ (x₀ : ℝ) := by exact_mod_cast hx0
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · rw [partBFactor_one s]
    rw [partBFactor_one (r - 1)] at hAV
    norm_num only [Nat.cast_one, one_add_one_eq_two] at hx0_mono hAV ⊢
    have hAV' : ((1 * V : ℕ) : ℝ) ≤ (5 / 8 : ℝ) * X := by
      have : ((x₀ : ℝ) / ((x₀ : ℝ) - 1)) * (1 / 2 : ℝ) * X ≤ (5 / 8 : ℝ) * X := by
        have : (x₀ : ℝ) / ((x₀ : ℝ) - 1) ≤ 5 / 4 := by linarith
        nlinarith [show (0 : ℝ) ≤ X by positivity]
      exact hAV.trans this
    have hX256 : (256 : ℝ) ≤ X := by
      have : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) h8
      norm_num at this
      simpa [X, one_add_one_eq_two] using this
    have h1 : ((1 * V : ℕ) : ℝ) + 1 ≤ (5 / 8 : ℝ) * X + 1 := by linarith
    have h2 : ((5 / 8 : ℝ) * X + 1) ^ 2 ≤ (1 / 2 : ℝ) * X ^ 2 := by nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    calc 1 * (((1 * V : ℕ) : ℝ) + 1) ^ 2
        = (((1 * V : ℕ) : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((5 / 8 : ℝ) * X + 1) ^ 2 := hsq
      _ ≤ (1 / 2 : ℝ) * X ^ 2 := h2
  · have ha2 : 2 ≤ a := by omega
    have hr1_ne1 : r - 1 ≠ 1 := by omega
    rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega : s ≠ 1)]
    rw [partBFactor_of_ne_one_ne_one ha_ne1 hr1_ne1] at hAV
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    set c1 : ℝ := ((a : ℝ) + 1) / ((a : ℝ) + 2)
    have hc1_pos : 0 ≤ c1 := by positivity
    have hX_nn : 0 ≤ X := by positivity
    have hgap : (1 - (((a : ℝ) + 4) / ((a : ℝ) + 3)) * c1) * (c1 * X) ≥ 1 := by
      have hid : 1 - (((a : ℝ) + 4) / ((a : ℝ) + 3)) * c1 =
          2 / (((a : ℝ) + 2) * ((a : ℝ) + 3)) := by
        dsimp [c1]; field_simp; ring
      rw [hid]
      have h34 : (3 / 4 : ℝ) ≤ c1 := by
        dsimp [c1]; rw [le_div_iff₀ (by positivity)]; linarith
      have hcube : ((a : ℝ) + 2) * ((a : ℝ) + 3) ≤ ((a : ℝ) + 1) ^ 3 := by
        have : ((a : ℝ) + 1) ^ 3 - ((a : ℝ) + 2) * ((a : ℝ) + 3) =
            (a : ℝ) ^ 3 + 2 * (a : ℝ) ^ 2 - 2 * (a : ℝ) - 5 := by ring
        nlinarith
      have hX8 : ((a : ℝ) + 1) ^ 8 ≤ X := pow_le_pow_right₀ (by linarith) h8
      have h_5_8 : ((a : ℝ) + 1) ^ 3 * (3 / 2 : ℝ) ≤ (3 / 4 : ℝ) * ((a : ℝ) + 1) ^ 8 := by
        have h1 : (27 : ℝ) ≤ ((a : ℝ) + 1) ^ 3 := by
          have : (3 : ℝ) ≤ (a : ℝ) + 1 := by linarith
          have := pow_le_pow_left₀ (by norm_num) this 3
          norm_num at this; exact this
        have h2 : (243 : ℝ) ≤ ((a : ℝ) + 1) ^ 5 := by
          have : (3 : ℝ) ≤ (a : ℝ) + 1 := by linarith
          have := pow_le_pow_left₀ (by norm_num) this 5
          norm_num at this; exact this
        rw [show ((a : ℝ) + 1) ^ 8 = ((a : ℝ) + 1) ^ 3 * ((a : ℝ) + 1) ^ 5 by ring]
        nlinarith
      have h_div : ((a : ℝ) + 2) * ((a : ℝ) + 3) * (3 / 2 : ℝ) ≤ c1 * X :=
        calc ((a : ℝ) + 2) * ((a : ℝ) + 3) * (3 / 2 : ℝ)
            ≤ ((a : ℝ) + 1) ^ 3 * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hcube (by norm_num)
          _ ≤ (3 / 4 : ℝ) * ((a : ℝ) + 1) ^ 8 := h_5_8
          _ ≤ c1 * X := mul_le_mul h34 hX8 (by positivity) hc1_pos
      have h_2cX : ((a : ℝ) + 2) * ((a : ℝ) + 3) ≤ 2 * (c1 * X) := by
        have hpos_ab : 0 ≤ ((a : ℝ) + 2) * ((a : ℝ) + 3) := by positivity
        linarith [h_div]
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
      linarith [h_2cX]
    have h_lin : ((a * V : ℕ) : ℝ) + 1 ≤ c1 * X := by
      have h_eq : (((a : ℝ) + 4) / ((a : ℝ) + 3)) * c1 ^ 2 * X =
          ((((a : ℝ) + 4) / ((a : ℝ) + 3)) * c1) * (c1 * X) := by ring
      have h1 : ((a * V : ℕ) : ℝ) ≤ ((((a : ℝ) + 4) / ((a : ℝ) + 3)) * c1) * (c1 * X) := by
        refine hAV.trans ?_
        rw [← h_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hx0_mono (by positivity)) (by positivity)
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) h_lin 2
    calc ((1 : ℕ) : ℝ) * (((a * V : ℕ) : ℝ) + 1) ^ 2
        = (((a * V : ℕ) : ℝ) + 1) ^ 2 := by norm_num
      _ ≤ (c1 * X) ^ 2 := hsq
      _ = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * X ^ 2 := by dsimp [c1]; ring

/-- Bound `D_r * (m + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2` for
`r ≥ 3, D_r ≥ 2, x₀ ≥ a + 4`. -/
theorem rge3_x0_ge_add_four_Dge2_bound {a r s x₀ V D m : ℕ} (ha : 1 ≤ a) (hr : 3 ≤ r)
    (hs : 2 ≤ s) (hx0 : a + 4 ≤ x₀) (hD2 : 2 ≤ D)
    (hDx : x₀ * (x₀ - 2) * D ≤ a * V)
    (hAV : ((a * V : ℕ) : ℝ) ≤
      ((x₀ : ℝ) / ((x₀ : ℝ) - 1)) * partBFactor a (r - 1) * ((a : ℝ) + 1) ^ (2 ^ r))
    (hm : m = (a * V + D - 1) / D) :
    (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by
  set X : ℝ := ((a : ℝ) + 1) ^ (2 ^ r)
  have hr1 : r - 1 ≠ 1 := by omega
  have h8 : 8 ≤ 2 ^ r := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hx0_mono : (x₀ : ℝ) / ((x₀ : ℝ) - 1) ≤ ((a : ℝ) + 4) / ((a : ℝ) + 3) := by
    have h4 : (a : ℝ) + 4 ≤ (x₀ : ℝ) := by exact_mod_cast hx0
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have hx0_15 : 15 ≤ x₀ * (x₀ - 2) :=
    Nat.mul_le_mul (by omega : 5 ≤ x₀) (by omega : 3 ≤ x₀ - 2)
  have hD_pos : 0 < D := by omega
  have hstep1 : (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤
      (((a * V : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) :=
    ceil_div_mul_sq_le hD_pos hm
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · rw [partBFactor_one s]
    rw [partBFactor_one (r - 1)] at hAV
    norm_num only [Nat.cast_one, one_add_one_eq_two] at hx0_mono hAV ⊢
    have hAV' : ((1 * V : ℕ) : ℝ) ≤ (5 / 8 : ℝ) * X := by
      have : ((x₀ : ℝ) / ((x₀ : ℝ) - 1)) * (1 / 2 : ℝ) * X ≤ (5 / 8 : ℝ) * X := by
        have : (x₀ : ℝ) / ((x₀ : ℝ) - 1) ≤ 5 / 4 := by linarith
        nlinarith [show (0 : ℝ) ≤ X by positivity]
      exact hAV.trans this
    have hD_le : (D : ℝ) ≤ (1 / 24 : ℝ) * X := by
      have h1 : (((15 * D : ℕ) : ℝ)) ≤ (((1 * V : ℕ) : ℝ)) :=
        Nat.cast_le.mpr (le_trans (Nat.mul_le_mul_right D hx0_15) hDx)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      linarith
    have hstep2 : (((1 * V : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) ≤
        ((5 / 8 : ℝ) * X) ^ 2 / 2 + 4 * ((5 / 8 : ℝ) * X) + 4 * ((1 / 24 : ℝ) * X) := by
      have hdiv := div_add_two_mul_sq_le (A := ((1 * V : ℕ) : ℝ))
        (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hD2) hD_le
      have hsq : ((1 * V : ℕ) : ℝ) ^ 2 / 2 ≤ ((5 / 8 : ℝ) * X) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAV' 2) (by norm_num)
      linarith
    have hX256 : (256 : ℝ) ≤ X := by
      have : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) h8
      norm_num at this
      simpa [X, one_add_one_eq_two] using this
    have hpoly : ((5 / 8 : ℝ) * X) ^ 2 / 2 + 4 * ((5 / 8 : ℝ) * X) + 4 * ((1 / 24 : ℝ) * X) ≤
        (1 / 2 : ℝ) * X ^ 2 := by nlinarith
    exact hstep1.trans (hstep2.trans hpoly)
  · have ha2 : 2 ≤ a := by omega
    rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega : s ≠ 1)]
    rw [partBFactor_of_ne_one_ne_one ha_ne1 hr1] at hAV
    set c : ℝ := (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2
    set A_ub : ℝ := (((a : ℝ) + 4) / ((a : ℝ) + 3)) * c * X
    have hc_nn : 0 ≤ c := by positivity
    have hAV' : ((a * V : ℕ) : ℝ) ≤ A_ub := by
      refine hAV.trans ?_
      dsimp [A_ub, c]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx0_mono (by positivity))
        (by positivity)
    have hD_le : (D : ℝ) ≤ A_ub / 15 := by
      have h1 : (((15 * D : ℕ) : ℝ)) ≤ (((a * V : ℕ) : ℝ)) :=
        Nat.cast_le.mpr (le_trans (Nat.mul_le_mul_right D hx0_15) hDx)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      linarith
    have hstep2 : (((a * V : ℕ) : ℝ) + 2 * (D : ℝ)) ^ 2 / (D : ℝ) ≤
        A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 15) := by
      have hdiv := div_add_two_mul_sq_le (A := ((a * V : ℕ) : ℝ))
        (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hD2) hD_le
      have hsq : ((a * V : ℕ) : ℝ) ^ 2 / 2 ≤ A_ub ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAV' 2) (by norm_num)
      linarith
    have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have hx43 : ((a : ℝ) + 4) / ((a : ℝ) + 3) ≤ 6 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hc_le : c ≤ 1 := by
      have : ((a : ℝ) + 1) / ((a : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) := by positivity
      dsimp [c]; nlinarith
    have hAub_le : A_ub ≤ (6 / 5 : ℝ) * X := by
      have h1 : (((a : ℝ) + 4) / ((a : ℝ) + 3)) * c ≤ 6 / 5 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hX_ge : (6561 : ℝ) ≤ X := by
      have h1 : (3 : ℝ) ≤ (a : ℝ) + 1 := by linarith
      have h2 : (3 : ℝ) ^ 8 ≤ ((a : ℝ) + 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      have h3 : ((a : ℝ) + 1) ^ 8 ≤ X := pow_le_pow_right₀ (by linarith) h8
      norm_num at h2
      exact h2.trans h3
    have hc_ge : (9 / 16 : ℝ) ≤ c := by
      have : (3 / 4 : ℝ) ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      dsimp [c]; nlinarith
    have hsq_coef : (((a : ℝ) + 4) / ((a : ℝ) + 3)) ^ 2 * c / 2 ≤ 18 / 25 := by
      have h1 : (((a : ℝ) + 4) / ((a : ℝ) + 3)) ^ 2 ≤ 36 / 25 := by
        have : 0 ≤ ((a : ℝ) + 4) / ((a : ℝ) + 3) := by positivity
        nlinarith
      nlinarith
    have h_quad : A_ub ^ 2 / 2 ≤ (18 / 25 : ℝ) * (c * X ^ 2) := by
      have h1 : A_ub ^ 2 / 2 = ((((a : ℝ) + 4) / ((a : ℝ) + 3)) ^ 2 * c / 2) * (c * X ^ 2) := by
        dsimp [A_ub]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hsq_coef (by positivity)
    have h_lin : 4 * A_ub + 4 * (A_ub / 15) ≤ (1 / 10 : ℝ) * (c * X ^ 2) := by
      have h1 : 4 * A_ub + 4 * (A_ub / 15) ≤ (6 : ℝ) * X := by linarith [hAub_le]
      have h2 : (6 : ℝ) * X ≤ (1 / 10 : ℝ) * ((9 / 16 : ℝ) * X ^ 2) := by nlinarith
      have h3 : (1 / 10 : ℝ) * ((9 / 16 : ℝ) * X ^ 2) ≤ (1 / 10 : ℝ) * (c * X ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_ge (sq_nonneg X)) (by norm_num)
      exact h1.trans (h2.trans h3)
    have h_tot : A_ub ^ 2 / 2 + 4 * A_ub + 4 * (A_ub / 15) ≤ c * X ^ 2 := by
      have hsum : (18 / 25 : ℝ) * (c * X ^ 2) + (1 / 10 : ℝ) * (c * X ^ 2) =
          (41 / 50 : ℝ) * (c * X ^ 2) := by ring
      have hcx : 0 ≤ c * X ^ 2 := by positivity
      linarith [h_quad, h_lin]
    exact hstep1.trans (hstep2.trans h_tot)

/-- Power-raising step from `(D * (m + 1)^2)^(2^t)` to
`partBFactor a s * (a + 1)^(2^(s + 1))`. -/
theorem pow_two_pow_partB_finish {a r t s D m : ℕ} (hr : r + t = s)
    (hD_base : (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) :
    ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t) ≤ partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
  have h1 : ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t) ≤
      (partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) ^ (2 ^ t) :=
    pow_le_pow_left₀ (by positivity) hD_base (2 ^ t)
  have h_pow_c : (partBFactor a s) ^ (2 ^ t) ≤ partBFactor a s :=
    pow_le_of_le_one (partBFactor_pos a s).le (partBFactor_le_one a s) (by positivity)
  have h_exp : ((((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) ^ (2 ^ t) = ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
    rw [← pow_mul, ← pow_mul, mul_comm 2 (2 ^ t), ← mul_assoc, ← pow_add, ← pow_succ, hr]
  calc ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t)
      ≤ (partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) ^ (2 ^ t) := h1
    _ = (partBFactor a s) ^ (2 ^ t) * ((((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) ^ (2 ^ t) := mul_pow _ _ _
    _ ≤ partBFactor a s * ((((a : ℝ) + 1) ^ (2 ^ r)) ^ 2) ^ (2 ^ t) :=
        mul_le_mul_of_nonneg_right h_pow_c (by positivity)
    _ = partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by rw [h_exp]

end NielsenInternal

end Papers.arxiv_2206_10355

end
