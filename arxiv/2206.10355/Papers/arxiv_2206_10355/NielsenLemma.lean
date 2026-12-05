module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2206_10355.NielsenSplit
import Papers.arxiv_2206_10355.NielsenCase2B

/-!
# Nielsen's Product Inequality for Egyptian-Type Truncations

This module formalizes Lemma 2.2 (`\eqref{Eq3}`--`\eqref{Eq4}`) of Elchin Hasanalizade,
*On a conjecture of Deaconescu* (`arXiv:2206.10355`), originally due to Pace P. Nielsen
(*Odd perfect numbers, Diophantine equations, and upper bounds*, Math. Comp. 84 (2015),
2549--2567):

For any natural numbers $r, a, b \in \mathbb{N}$ and strictly increasing integers
$1 < x_1 < x_2 < \dots < x_r$ satisfying
$$\prod_{j=1}^r \left(1 - \frac{1}{x_j}\right) \le \frac{a}{b}
  < \prod_{j=1}^{r-1} \left(1 - \frac{1}{x_j}\right),$$
the product of $x_1, \dots, x_r$ obeys the doubly exponential bound
$$a \prod_{j=1}^r x_j \le (a + 1)^{2^r} - (a + 1)^{2^{r-1}}.$$

## Main declarations

- `nielsen_product_bound_real`: real-valued inductive version of Nielsen's product bound.
- `nielsen_product_bound`: Nielsen's doubly exponential bound
  $a \prod_{j=1}^r x_j \le (a + 1)^{2^r} - (a + 1)^{2^{r-1}}$ under `\eqref{Eq3}`.
- `nielsen_product_bound_sharpness_witness`: concrete sharpness witness at $r = 2, a = 1, b = 2$,
  $x = (3, 4)$ achieving exact equality $1 \cdot 3 \cdot 4 = 12 = 2^{2^2} - 2^{2^1}$.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Section 2):
  - Lemma 2.2 (`\label{Eq3}`--`\label{Eq4}`): `nielsen_product_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10355

section NielsenBound

open NielsenInternal

/-- When `x 0 = a + 3` and `a / (a + 1) < P_s(x')`, we automatically have `y < (a + 2)^2`. -/
private lemma y_lt_add_two_sq_of_add_three {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hx : ∀ j : Fin s, 1 < x j) (hy1 : 1 < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s) (hx0 : x ⟨0, hs⟩ = a + 3)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (hPs'_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) <
      ∏ j : Fin s, (1 - 1 / ((if j.1 = 0 then x ⟨0, hs⟩ - 1 else x j : ℕ) : ℝ))) :
    y < ((a : ℝ) + 2) ^ 2 := by
  have hb_ge : a + 1 ≤ b := nielsen_b_ge_add_one hx hb hs hhi
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  let Ptail : ℝ := ∏ j : Fin m, (1 - 1 / (x j.succ : ℝ))
  have hPtail_pos : 0 < Ptail := Finset.prod_pos fun j _ ↦ factor_pos (hx j.succ)
  have hPx_eq : prefixProd x (m + 1) le_rfl =
      (((a : ℝ) + 2) / ((a : ℝ) + 3)) * Ptail := by
    rw [prefixProd_cons, prefixProd_def]
    have hx0' : x 0 = a + 3 := by simpa using hx0
    have hfac : 1 - 1 / (x 0 : ℝ) = ((a : ℝ) + 2) / ((a : ℝ) + 3) := by
      rw [hx0']
      push_cast
      field_simp
      ring
    rw [hfac]
  have hPx'_eq : (∏ j : Fin (m + 1),
      (1 - 1 / ((if j.1 = 0 then x ⟨0, hs⟩ - 1 else x j : ℕ) : ℝ))) =
      (((a : ℝ) + 1) / ((a : ℝ) + 2)) * Ptail := by
    rw [Fin.prod_univ_succ]
    have h0 : (if (0 : Fin (m + 1)).1 = 0 then x ⟨0, hs⟩ - 1 else x 0) = a + 2 := by
      simp only [Fin.val_zero, ↓reduceIte, hx0]
      omega
    have hfac : 1 - 1 / (((if (0 : Fin (m + 1)).1 = 0 then x ⟨0, hs⟩ - 1
        else x 0 : ℕ) : ℝ)) = ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
      rw [h0]
      push_cast
      field_simp
      ring
    rw [hfac]
    congr 1
  have hPtail_gt : ((a : ℝ) * ((a : ℝ) + 2)) / ((a : ℝ) + 1) ^ 2 < Ptail := by
    rw [hPx'_eq] at hPs'_gt
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have ha2_pos : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ (sq_pos_of_pos ha1_pos)]
    have h1 : (a : ℝ) / ((a : ℝ) + 1) < (((a : ℝ) + 1) / ((a : ℝ) + 2)) * Ptail := by
      simpa using hPs'_gt
    have h2 : (a : ℝ) * ((a : ℝ) + 2) < Ptail * ((a : ℝ) + 1) ^ 2 := by
      rw [div_lt_iff₀ ha1_pos] at h1
      have h3 : (a : ℝ) < (((a : ℝ) + 1) / ((a : ℝ) + 2)) * Ptail * ((a : ℝ) + 1) := h1
      have h4 : (((a : ℝ) + 1) / ((a : ℝ) + 2)) * Ptail * ((a : ℝ) + 1) =
          (Ptail * ((a : ℝ) + 1) ^ 2) / ((a : ℝ) + 2) := by ring
      rw [h4, lt_div_iff₀ ha2_pos] at h3
      exact h3
    exact h2
  have hPx_gt : ((a : ℝ) * ((a : ℝ) + 2) ^ 2) / (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3)) <
      prefixProd x (m + 1) le_rfl := by
    rw [hPx_eq]
    have h1 : (((a : ℝ) + 2) / ((a : ℝ) + 3)) *
        (((a : ℝ) * ((a : ℝ) + 2)) / ((a : ℝ) + 1) ^ 2) <
        (((a : ℝ) + 2) / ((a : ℝ) + 3)) * Ptail :=
      mul_lt_mul_of_pos_left hPtail_gt (by positivity)
    have hid : (((a : ℝ) + 2) / ((a : ℝ) + 3)) *
        (((a : ℝ) * ((a : ℝ) + 2)) / ((a : ℝ) + 1) ^ 2) =
        ((a : ℝ) * ((a : ℝ) + 2) ^ 2) / (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3)) := by
      field_simp
    exact hid ▸ h1
  have h1my_pos : 0 < 1 - 1 / y := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hy1
  have h_prod_lt :
      (((a : ℝ) * ((a : ℝ) + 2) ^ 2) / (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3))) * (1 - 1 / y) <
        (a : ℝ) / ((a : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_right hPx_gt h1my_pos
    have h2 : (a : ℝ) / (b : ℝ) ≤ (a : ℝ) / ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity) (by exact_mod_cast hb_ge)
    exact h1.trans_le (hlo.trans h2)
  have h_rew :
      (((a : ℝ) * ((a : ℝ) + 2) ^ 2) / (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3))) * (1 - 1 / y) =
        ((a : ℝ) * ((a : ℝ) + 2) ^ 2 * (y - 1)) /
          (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3) * y) := by
    have hy0 : y ≠ 0 := by linarith
    field_simp
  rw [h_rew, div_lt_div_iff₀ (by positivity) (by positivity)] at h_prod_lt
  have h_diff :
      (a : ℝ) * ((a : ℝ) + 1) * (((a : ℝ) + 2) ^ 2 - y) =
        (a : ℝ) * (((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 3) * y) -
          (a : ℝ) * ((a : ℝ) + 2) ^ 2 * (y - 1) * ((a : ℝ) + 1) := by
    ring
  have h_pos : 0 < (a : ℝ) * ((a : ℝ) + 1) * (((a : ℝ) + 2) ^ 2 - y) := by linarith
  have ha1_pos : (0 : ℝ) < (a : ℝ) * ((a : ℝ) + 1) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    positivity
  have h_sub_pos : 0 < ((a : ℝ) + 2) ^ 2 - y :=
    pos_of_mul_pos_right h_pos ha1_pos.le
  linarith

/-- Case 2A base when `x 0 = a + 3` and `a / (a + 1) < P_s(x')`. -/
private lemma nielsen_case2a_x0_eq_add_three {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s) (hx0 : x ⟨0, hs⟩ = a + 3)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (hPs'_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) <
      ∏ j : Fin s, (1 - 1 / ((if j.1 = 0 then x ⟨0, hs⟩ - 1 else x j : ℕ) : ℝ))) :
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
  have hb_ge : a + 1 ≤ b := nielsen_b_ge_add_one hx hb hs hhi
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rcases eq_or_ne a 1 with rfl | ha_ne1
    · exfalso
      exact nielsen_s_one_a_one_vacuous hx hy_gt hb (by simpa using hx0.ge)
        (by simpa using hlo) (by simpa using hhi)
    · have ha2 : 2 ≤ a := by omega
      rw [partBFactor_of_ne_one_one ha_ne1]
      have hPx1 : prefixProd x 1 le_rfl = ((a : ℝ) + 2) / ((a : ℝ) + 3) := by
        rw [prefixProd_succ x 0 le_rfl, prefixProd_zero, one_mul]
        have hx0' : x ⟨0, Nat.zero_lt_one⟩ = a + 3 := hx0
        rw [hx0']
        push_cast
        field_simp
        ring
      have h_ineq : (((a : ℝ) + 2) / ((a : ℝ) + 3)) * (1 - 1 / y) ≤
          (a : ℝ) / ((a : ℝ) + 1) := by
        have h2 : (a : ℝ) / (b : ℝ) ≤ (a : ℝ) / ((a : ℝ) + 1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity) (by exact_mod_cast hb_ge)
        exact (hPx1 ▸ hlo).trans h2
      have h_rew : (((a : ℝ) + 2) / ((a : ℝ) + 3)) * (1 - 1 / y) =
          (((a : ℝ) + 2) * (y - 1)) / (((a : ℝ) + 3) * y) := by
        have hy0 : y ≠ 0 := by linarith
        field_simp
      rw [h_rew, div_le_div_iff₀ (by positivity) (by positivity)] at h_ineq
      have hy_ub : 2 * y ≤ ((a : ℝ) + 1) * ((a : ℝ) + 2) := by linarith
      have h_prod : ∏ j : Fin 1, (x j : ℝ) = (a : ℝ) + 3 := by
        rw [Fin.prod_univ_one]
        have hx0' : x 0 = a + 3 := hx0
        rw [hx0']
        push_cast
        ring
      rw [h_prod, show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]
      have h_scale : 2 * ((a : ℝ) + 2) * ((a : ℝ) * ((a : ℝ) + 3) * y) ≤
          (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ^ 2 := by
        have h_nn : 0 ≤ (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) := by positivity
        calc 2 * ((a : ℝ) + 2) * ((a : ℝ) * ((a : ℝ) + 3) * y)
            = ((a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2)) * (2 * y) := by ring
          _ ≤ ((a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2)) * (((a : ℝ) + 1) * ((a : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left hy_ub h_nn
          _ = (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ^ 2 := by ring
      have h_poly :
          (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ^ 2 ≤
            2 * ((a : ℝ) + 1) ^ 5 := by
        set t : ℝ := (a : ℝ) - 2
        have ht : 0 ≤ t := by
          dsimp [t]
          have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
          linarith
        have hid : 2 * ((a : ℝ) + 1) ^ 4 - (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 2 =
            t ^ 4 + 9 * t ^ 3 + 26 * t ^ 2 + 24 * t + 2 := by
          dsimp [t]
          ring
        have h_pos : 0 ≤ t ^ 4 + 9 * t ^ 3 + 26 * t ^ 2 + 24 * t + 2 := by positivity
        have h_diff :
            2 * ((a : ℝ) + 1) ^ 5 -
              (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ^ 2 =
              ((a : ℝ) + 1) *
                (2 * ((a : ℝ) + 1) ^ 4 - (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 2) := by
          ring
        have h_mul : 0 ≤ ((a : ℝ) + 1) *
            (2 * ((a : ℝ) + 1) ^ 4 - (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 2) :=
          mul_nonneg (by positivity) (hid ▸ h_pos)
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < (a : ℝ) + 2)]
      have h_fin : 2 * (((a : ℝ) + 2) * ((a : ℝ) * ((a : ℝ) + 3) * y)) ≤
          2 * (((a : ℝ) + 1) * ((a : ℝ) + 1) ^ 4) := by
        calc 2 * (((a : ℝ) + 2) * ((a : ℝ) * ((a : ℝ) + 3) * y))
            = 2 * ((a : ℝ) + 2) * ((a : ℝ) * ((a : ℝ) + 3) * y) := by ring
          _ ≤ (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 1) * ((a : ℝ) + 2) ^ 2 := h_scale
          _ ≤ 2 * ((a : ℝ) + 1) ^ 5 := h_poly
          _ = 2 * (((a : ℝ) + 1) * ((a : ℝ) + 1) ^ 4) := by ring
      linarith
  · have hy_lt : y < ((a : ℝ) + 2) ^ 2 :=
      y_lt_add_two_sq_of_add_three hx hy1 ha hb hs hx0 hlo hhi hPs'_gt
    rcases eq_or_lt_of_le (show 2 ≤ s by omega) with rfl | hs3
    · have hx1_ge : (a + 1) ^ 2 + 1 ≤ x ⟨1, by omega⟩ := by
        have h_p := hPs'_gt
        have h_p0 : (if (0 : Fin 2).1 = 0 then x ⟨0, hs⟩ - 1 else x 0) = a + 2 := by
          simp only [Fin.val_zero, ↓reduceIte, hx0]
          omega
        have h_p1 : (if (1 : Fin 2).1 = 0 then x ⟨0, hs⟩ - 1 else x 1) = x 1 := rfl
        rw [Fin.prod_univ_two, h_p0, h_p1] at h_p
        have h_lhs : (1 - 1 / ((a + 2 : ℕ) : ℝ)) * (1 - 1 / (x 1 : ℝ)) =
            (((a : ℝ) + 1) * ((x 1 : ℝ) - 1)) / (((a : ℝ) + 2) * (x 1 : ℝ)) := by
          have hx1_pos : (x 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hx 1; omega)
          push_cast
          field_simp
          ring
        have h_p' : (a : ℝ) / ((a : ℝ) + 1) <
            (((a : ℝ) + 1) * ((x 1 : ℝ) - 1)) / (((a : ℝ) + 2) * (x 1 : ℝ)) := by
          rw [h_lhs] at h_p
          push_cast at h_p
          exact h_p
        have hx1_pos : (0 : ℝ) < (x 1 : ℝ) := Nat.cast_pos.mpr (by have := hx 1; omega)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h_p'
        have h_r : ((a : ℝ) + 1) ^ 2 < (x 1 : ℝ) := by nlinarith
        have h_nat : (a + 1) ^ 2 < x ⟨1, by omega⟩ := by
          exact_mod_cast h_r
        omega
      rcases eq_or_ne a 1 with rfl | ha_ne1
      · rw [partBFactor_one]
        have hx0' : x 0 = 4 := hx0
        have hx1_ge5 : 5 ≤ x 1 := by simpa using hx1_ge
        have h_p2 : ((3 : ℝ) / 4) * (1 - 1 / (x 1 : ℝ)) * (1 - 1 / y) ≤ 1 / 2 := by
          have h1 : (1 - 1 / (x 0 : ℝ)) * (1 - 1 / (x 1 : ℝ)) * (1 - 1 / y) ≤
              (1 : ℝ) / (b : ℝ) := by
            simpa [prefixProd_def, Fin.prod_univ_two] using hlo
          rw [hx0'] at h1
          have h34 : (1 - 1 / ((4 : ℕ) : ℝ)) = 3 / 4 := by norm_num
          rw [h34] at h1
          have h2 : (1 : ℝ) / (b : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb_ge)
          exact h1.trans h2
        have hx1_eq5 : x 1 = 5 := by
          by_contra hx1_ne5
          have hx1_6 : (6 : ℝ) ≤ (x 1 : ℝ) := by exact_mod_cast (by omega : 6 ≤ x 1)
          have h_xy : (x 1 : ℝ) < y := hy_gt 1
          have h_cross : ((x 1 : ℝ) - 3) * y ≤ 3 * ((x 1 : ℝ) - 1) := by
            have hx1_pos : (0 : ℝ) < (x 1 : ℝ) := by linarith
            have hy_pos : (0 : ℝ) < y := by linarith
            have h_rew :
                ((3 : ℝ) / 4) * (1 - 1 / (x 1 : ℝ)) * (1 - 1 / y) =
                  (3 * ((x 1 : ℝ) - 1) * (y - 1)) / (4 * (x 1 : ℝ) * y) := by
              field_simp
            rw [h_rew, div_le_div_iff₀ (by positivity) (by positivity)] at h_p2
            linarith
          have h_lb : ((x 1 : ℝ) - 3) * (x 1 : ℝ) < ((x 1 : ℝ) - 3) * y :=
            mul_lt_mul_of_pos_left h_xy (by linarith)
          have h_quad : 3 * ((x 1 : ℝ) - 1) < ((x 1 : ℝ) - 3) * (x 1 : ℝ) := by
            have hid : ((x 1 : ℝ) - 3) * (x 1 : ℝ) - 3 * ((x 1 : ℝ) - 1) =
                ((x 1 : ℝ) - 6) ^ 2 + 6 * ((x 1 : ℝ) - 6) + 3 := by ring
            have h_p : 0 < ((x 1 : ℝ) - 6) ^ 2 + 6 * ((x 1 : ℝ) - 6) + 3 := by nlinarith
            linarith
          linarith
        have hy_le6 : y ≤ 6 := by
          rw [hx1_eq5] at h_p2
          have hy_pos : (0 : ℝ) < y := by linarith
          have h_rew : ((3 : ℝ) / 4) * (1 - 1 / ((5 : ℕ) : ℝ)) * (1 - 1 / y) =
              (3 * (y - 1)) / (5 * y) := by
            push_cast
            field_simp
            ring
          rw [h_rew, div_le_div_iff₀ (by positivity) (by positivity)] at h_p2
          linarith
        have hprod2 : ∏ j : Fin 2, (x j : ℝ) = 20 := by
          rw [Fin.prod_univ_two, hx0', hx1_eq5]
          norm_num
        rw [hprod2]
        norm_num only [Nat.cast_one, one_add_one_eq_two]
        linarith
      · have ha2 : 2 ≤ a := by omega
        rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega), show 2 ^ (2 + 1) = 8 by norm_num]
        have hx0' : x 0 = a + 3 := hx0
        have hx1_lt : (x 1 : ℝ) < ((a : ℝ) + 2) ^ 2 := (hy_gt 1).trans hy_lt
        have h_prod : ∏ j : Fin 2, (x j : ℝ) = ((a : ℝ) + 3) * (x 1 : ℝ) := by
          rw [Fin.prod_univ_two, hx0']
          push_cast
          ring
        have h_lhs :
            (a : ℝ) * (∏ j : Fin 2, (x j : ℝ)) * y ≤
              (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 4 := by
          rw [h_prod]
          have hxy : (x 1 : ℝ) * y ≤ ((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2) ^ 2 :=
            mul_le_mul hx1_lt.le hy_lt.le (by linarith) (by positivity)
          have h1 : (a : ℝ) * (((a : ℝ) + 3) * (x 1 : ℝ)) * y =
              ((a : ℝ) * ((a : ℝ) + 3)) * ((x 1 : ℝ) * y) := by ring
          rw [h1]
          calc ((a : ℝ) * ((a : ℝ) + 3)) * ((x 1 : ℝ) * y)
              ≤ ((a : ℝ) * ((a : ℝ) + 3)) * (((a : ℝ) + 2) ^ 2 * ((a : ℝ) + 2) ^ 2) :=
                mul_le_mul_of_nonneg_left hxy (by positivity)
            _ = (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 4 := by ring
        have h_poly :
            (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 6 ≤ ((a : ℝ) + 1) ^ 10 := by
          set t : ℝ := (a : ℝ) - 2
          have ht : 0 ≤ t := by
            dsimp [t]
            have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
            linarith
          have hid : ((a : ℝ) + 1) ^ 10 - (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 6 =
              t ^ 10 + 30 * t ^ 9 + 404 * t ^ 8 + 3209 * t ^ 7 + 16592 * t ^ 6 +
                58036 * t ^ 5 + 137890 * t ^ 4 + 216616 * t ^ 3 + 209741 * t ^ 2 +
                  106718 * t + 18089 := by
            dsimp [t]
            ring
          have h_pos :
              0 ≤ t ^ 10 + 30 * t ^ 9 + 404 * t ^ 8 + 3209 * t ^ 7 + 16592 * t ^ 6 +
                58036 * t ^ 5 + 137890 * t ^ 4 + 216616 * t ^ 3 + 209741 * t ^ 2 +
                  106718 * t + 18089 := by positivity
          linarith
        have h_rhs :
            (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 4 ≤
              (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := by
          rw [div_pow, div_mul_eq_mul_div,
            le_div_iff₀' (by positivity : (0 : ℝ) < ((a : ℝ) + 2) ^ 2)]
          have h_l : ((a : ℝ) + 2) ^ 2 * ((a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 4) =
              (a : ℝ) * ((a : ℝ) + 3) * ((a : ℝ) + 2) ^ 6 := by ring
          have h_r : ((a : ℝ) + 1) ^ 2 * ((a : ℝ) + 1) ^ 8 = ((a : ℝ) + 1) ^ 10 := by ring
          linarith
        exact h_lhs.trans h_rhs
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
      have hx_last_r : (x ⟨k + 2, by omega⟩ : ℝ) < ((a : ℝ) + 2) ^ 2 :=
        (hy_gt ⟨k + 2, by omega⟩).trans hy_lt
      have hx_last_nat : x ⟨k + 2, by omega⟩ < (a + 2) ^ 2 := by
        exact_mod_cast hx_last_r
      have hx_prev_nat : x ⟨k + 1, by omega⟩ < x ⟨k + 2, by omega⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      set M : ℕ := (a + 2) ^ 2 - 1
      have hM_ge8 : 8 ≤ M := by
        have h9 : 9 ≤ (a + 2) ^ 2 := by nlinarith
        omega
      have hx_last_le : x ⟨k + 2, by omega⟩ ≤ M := by omega
      have hx_prev_le : x ⟨k + 1, by omega⟩ ≤ M - 1 := by omega
      have hx0_0 : x 0 = a + 3 := hx0
      have hx0_ge4 : 4 ≤ x 0 := by omega
      have h_ge4_sub : 4 ≤ x ⟨0, hs⟩ := by rw [hx0]; omega
      let g : Fin (k + 3) → ℝ := fun j ↦
        1 - 1 / ((if j.1 = 0 then x ⟨0, hs⟩ - 1 else x j : ℕ) : ℝ)
      have hg_pos : ∀ j : Fin (k + 3), 0 < g j := by
        intro j
        dsimp [g]
        split_ifs with h0
        · exact factor_pos (by have := hx0_ge4; have := h_ge4_sub; omega)
        · exact factor_pos (hx j)
      have hg_le1 : ∀ j : Fin (k + 3), g j ≤ 1 := by
        intro j
        dsimp [g]
        split_ifs with h0
        · exact (factor_lt_one (by have := hx0_ge4; have := h_ge4_sub; omega)).le
        · exact (factor_lt_one (hx j)).le
      have h_split :
          (∏ j : Fin (k + 3), g j) =
            g 0 * (∏ j : Fin k, g j.succ.castSucc.castSucc) *
              g ⟨k + 1, by omega⟩ * g ⟨k + 2, by omega⟩ := by
        rw [Fin.prod_univ_succ]
        have h_tail : (∏ j : Fin (k + 2), g j.succ) =
            (∏ j : Fin k, g j.succ.castSucc.castSucc) *
              g ⟨k + 1, by omega⟩ * g ⟨k + 2, by omega⟩ := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          rfl
        rw [h_tail]
        ring
      have h_mid_le1 : ∏ j : Fin k, g j.succ.castSucc.castSucc ≤ 1 := by
        have h_gen : ∀ m (f : Fin m → ℝ), (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
            ∏ i : Fin m, f i ≤ 1 := by
          intro m f hf0 hf1
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Fin.prod_univ_succ]
            calc f 0 * ∏ i : Fin m, f i.succ
                ≤ 1 * ∏ i : Fin m, f i.succ :=
                  mul_le_mul_of_nonneg_right (hf1 0) (Finset.prod_nonneg fun i _ ↦ hf0 i.succ)
              _ = ∏ i : Fin m, f i.succ := one_mul _
              _ ≤ 1 := ihm (fun i ↦ f i.succ) (fun i ↦ hf0 i.succ) (fun i ↦ hf1 i.succ)
        exact h_gen k (fun j ↦ g j.succ.castSucc.castSucc)
          (fun j ↦ (hg_pos _).le) (fun j ↦ hg_le1 _)
      have hg0_eq : g 0 = ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
        dsimp [g]
        have hx0' : x 0 = a + 3 := hx0
        rw [hx0']
        push_cast
        field_simp
        ring
      have h_prev_le : g ⟨k + 1, by omega⟩ ≤ ((M : ℝ) - 2) / ((M : ℝ) - 1) := by
        have hg_eq : g ⟨k + 1, by omega⟩ = 1 - 1 / (x ⟨k + 1, by omega⟩ : ℝ) := by
          simp [g]
        rw [hg_eq]
        have hx1_pos : (0 : ℝ) < (x ⟨k + 1, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr (by have := hx ⟨k + 1, by omega⟩; omega)
        have h_le : (x ⟨k + 1, by omega⟩ : ℝ) ≤ (M : ℝ) - 1 := by
          have : (((M - 1 : ℕ) : ℝ)) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          linarith [Nat.cast_le (α := ℝ).mpr hx_prev_le]
        have h_div : 1 / ((M : ℝ) - 1) ≤ 1 / (x ⟨k + 1, by omega⟩ : ℝ) :=
          one_div_le_one_div_of_le hx1_pos h_le
        have h_sub : ((M : ℝ) - 2) / ((M : ℝ) - 1) = 1 - 1 / ((M : ℝ) - 1) := by
          have : (M : ℝ) - 1 ≠ 0 := by
            have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge8
            linarith
          field_simp
          ring
        linarith
      have h_last_le : g ⟨k + 2, by omega⟩ ≤ ((M : ℝ) - 1) / (M : ℝ) := by
        have hg_eq : g ⟨k + 2, by omega⟩ = 1 - 1 / (x ⟨k + 2, by omega⟩ : ℝ) := by
          simp [g]
        rw [hg_eq]
        have hx2_pos : (0 : ℝ) < (x ⟨k + 2, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr (by have := hx ⟨k + 2, by omega⟩; omega)
        have h_le : (x ⟨k + 2, by omega⟩ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hx_last_le
        have h_div : 1 / (M : ℝ) ≤ 1 / (x ⟨k + 2, by omega⟩ : ℝ) :=
          one_div_le_one_div_of_le hx2_pos h_le
        have h_sub : ((M : ℝ) - 1) / (M : ℝ) = 1 - 1 / (M : ℝ) := by
          have : (M : ℝ) ≠ 0 := by
            have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge8
            linarith
          field_simp
        linarith
      have h_ub1 : ∏ j : Fin (k + 3), g j ≤
          (((a : ℝ) + 1) / ((a : ℝ) + 2)) *
            ((((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ))) := by
        have h0_nn : 0 ≤ g 0 := (hg_pos 0).le
        have hM_r_ge8 : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge8
        have h_frac_nn : 0 ≤ ((M : ℝ) - 2) / ((M : ℝ) - 1) :=
          div_nonneg (by linarith) (by linarith)
        have h_step1 : g 0 * (∏ j : Fin k, g j.succ.castSucc.castSucc) ≤ g 0 := by
          simpa using mul_le_mul_of_nonneg_left h_mid_le1 h0_nn
        have h_step2 :
            g 0 * (∏ j : Fin k, g j.succ.castSucc.castSucc) * g ⟨k + 1, by omega⟩ ≤
              g 0 * (((M : ℝ) - 2) / ((M : ℝ) - 1)) :=
          mul_le_mul h_step1 h_prev_le (hg_pos _).le h0_nn
        have h_step3 :
            g 0 * (∏ j : Fin k, g j.succ.castSucc.castSucc) * g ⟨k + 1, by omega⟩ *
                g ⟨k + 2, by omega⟩ ≤
              g 0 * (((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ)) :=
          mul_le_mul h_step2 h_last_le (hg_pos _).le (mul_nonneg h0_nn h_frac_nn)
        calc ∏ j : Fin (k + 3), g j
            = g 0 * (∏ j : Fin k, g j.succ.castSucc.castSucc) * g ⟨k + 1, by omega⟩ *
                g ⟨k + 2, by omega⟩ := h_split
          _ ≤ g 0 * (((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ)) := h_step3
          _ = (((a : ℝ) + 1) / ((a : ℝ) + 2)) *
                ((((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ))) := by
              rw [hg0_eq]; ring
      have hM_r : (M : ℝ) = ((a : ℝ) + 2) ^ 2 - 1 := by
        dsimp [M]
        rw [Nat.cast_sub (by nlinarith : 1 ≤ (a + 2) ^ 2), Nat.cast_one]
        push_cast
        ring
      have h_ub2 :
          (((a : ℝ) + 1) / ((a : ℝ) + 2)) *
              ((((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ))) ≤
            (a : ℝ) / ((a : ℝ) + 1) := by
        have hM1 : (M : ℝ) - 1 ≠ 0 := by
          have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge8
          linarith
        have hM0 : (M : ℝ) ≠ 0 := by
          have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge8
          linarith
        have h_simp :
            (((a : ℝ) + 1) / ((a : ℝ) + 2)) *
                ((((M : ℝ) - 2) / ((M : ℝ) - 1)) * (((M : ℝ) - 1) / (M : ℝ))) =
              (((a : ℝ) + 1) * ((M : ℝ) - 2)) / (((a : ℝ) + 2) * (M : ℝ)) := by
          field_simp
        rw [h_simp, div_le_div_iff₀ (by positivity) (by positivity), hM_r]
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        have h_diff :
            (a : ℝ) * (((a : ℝ) + 2) * (((a : ℝ) + 2) ^ 2 - 1)) -
              ((a : ℝ) + 1) * (((a : ℝ) + 2) ^ 2 - 1 - 2) * ((a : ℝ) + 1) =
              (a : ℝ) ^ 2 - 1 := by
          ring
        have h_nn : 0 ≤ (a : ℝ) ^ 2 - 1 := by nlinarith
        linarith
      have hPs'_lt : (a : ℝ) / ((a : ℝ) + 1) < ∏ j : Fin (k + 3), g j := by
        simpa [g] using hPs'_gt
      linarith

/-- Case 2A inductive step for `a + 3 ≤ x 0` and `a / (a + 1) < P_s(x)`, recursing on `x 0`. -/
private lemma nielsen_case2a {s : ℕ}
    (ihA : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
      s' < s → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
      1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
      (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
        (((a' + 1) ^ (2 ^ (s' + 1)) - (a' + 1) ^ (2 ^ s') : ℕ) : ℝ))
    (ihB : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
      s' < s → (hs' : 1 ≤ s') → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
      1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      a' + 3 ≤ x' ⟨0, hs'⟩ →
      prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
      (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
        partBFactor a' s' * ((a' : ℝ) + 1) ^ (2 ^ (s' + 1))) :
    ∀ (n : ℕ) {a b : ℕ} {x : Fin s → ℕ} {y : ℝ} (hs : 1 ≤ s),
      x ⟨0, hs⟩ = n →
      StrictMono x → (∀ j : Fin s, 1 < x j) →
      1 < y → (∀ j : Fin s, (x j : ℝ) < y) → 1 ≤ a → 1 ≤ b →
      a + 3 ≤ x ⟨0, hs⟩ →
      prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) →
      (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl →
      (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x s le_rfl →
      (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
        partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b x y hs hxn hmono hx hy1 hy_gt ha hb hx0 hlo hhi hPs_gt
    let x' : Fin s → ℕ := fun j ↦ if j.1 = 0 then x ⟨0, hs⟩ - 1 else x j
    by_cases hP' : (∏ j : Fin s, (1 - 1 / (x' j : ℝ))) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ)
    · rcases eq_or_lt_of_le hs with rfl | hs2
      · exfalso
        have hx0' : a + 3 ≤ x 0 := hx0
        have hx'0 : a + 2 ≤ x' 0 := by simp [x']; omega
        have h_p' : (∏ j : Fin 1, (1 - 1 / (x' j : ℝ))) = 1 - 1 / (x' 0 : ℝ) := by
          rw [Fin.prod_univ_one]
        have h1 : ((a : ℝ) + 1) < (x' 0 : ℝ) := by exact_mod_cast (by omega : a + 1 < x' 0)
        have h2 : 1 / (x' 0 : ℝ) < 1 / ((a : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) h1
        have h3 : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a : ℝ) + 1) := by
          push_cast; field_simp; ring
        linarith
      · exact nielsen_case2b hmono hx hy1 hy_gt ha hb hs2 hx0 hlo hhi hPs_gt
          (by simpa [x'] using hP') ihA ihB
    · push Not at hP'
      rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_4
      · exact nielsen_case2a_x0_eq_add_three hmono hx hy1 hy_gt ha hb hs hx0_eq.symm
          hlo hhi (by simpa [x'] using hP')
      · set X0 := x ⟨0, hs⟩
        have hX0_ge5 : 5 ≤ X0 := by omega
        have hmono' : StrictMono x' := fun i j hij ↦ by
          dsimp [x']
          split_ifs with hi hj
          · omega
          · have : x ⟨0, hs⟩ < x j := hmono (Fin.mk_lt_mk.mpr (by omega))
            omega
          · omega
          · exact hmono hij
        have hx' : ∀ j : Fin s, 1 < x' j := fun j ↦ by
          dsimp [x']; split_ifs <;> [omega; exact hx j]
        have h_prod_rel :
            prefixProd x' s le_rfl =
              (1 - 1 / ((X0 : ℝ) - 1) ^ 2) * prefixProd x s le_rfl := by
          obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
          rw [prefixProd_cons, prefixProd_cons]
          have h_tail :
              prefixProd (fun j : Fin m ↦ x' j.succ) m le_rfl =
                prefixProd (fun j : Fin m ↦ x j.succ) m le_rfl := by
            rw [prefixProd_def, prefixProd_def]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [x']
          have hx'0_eq : (x' 0 : ℝ) = (X0 : ℝ) - 1 := by
            have : x' 0 = X0 - 1 := by simp [x', X0]
            rw [this, Nat.cast_sub (by omega : 1 ≤ X0), Nat.cast_one]
          have hx0_eq : (x 0 : ℝ) = (X0 : ℝ) := rfl
          rw [h_tail, hx'0_eq, hx0_eq]
          have hX0_r : (5 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX0_ge5
          have h1 : (1 - 1 / ((X0 : ℝ) - 1)) =
              (1 - 1 / ((X0 : ℝ) - 1) ^ 2) * (1 - 1 / (X0 : ℝ)) := by
            field_simp [show (X0 : ℝ) ≠ 0 by linarith, show (X0 : ℝ) - 1 ≠ 0 by linarith]
            ring
          rw [h1, mul_assoc]
        have hy_lt : y < ((X0 : ℝ) - 1) ^ 2 := by
          have hPs_pos : 0 < prefixProd x s le_rfl := prefixProd_pos hx s le_rfl
          have h_ineq :
              prefixProd x s le_rfl * (1 - 1 / y) <
                (1 - 1 / ((X0 : ℝ) - 1) ^ 2) * prefixProd x s le_rfl := by
            have h1 : (a : ℝ) / (b : ℝ) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity)
                (by exact_mod_cast nielsen_b_ge_add_one hx hb hs hhi)
            have hP'_eq : prefixProd x' s le_rfl = ∏ j : Fin s, (1 - 1 / (x' j : ℝ)) :=
              prefixProd_def x' s le_rfl
            linarith [hlo, h1, hP', hP'_eq, h_prod_rel]
          have h_sub : 1 - 1 / y < 1 - 1 / ((X0 : ℝ) - 1) ^ 2 := by nlinarith
          have h_inv : 1 / ((X0 : ℝ) - 1) ^ 2 < 1 / y := by linarith
          have hX0_r : (5 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX0_ge5
          exact (one_div_lt_one_div (by nlinarith [hX0_r]) (by linarith [hy1])).mp h_inv
        have hX0_r : (5 : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hX0_ge5
        have hden_pos : 0 < ((X0 : ℝ) - 1) ^ 2 - y := by linarith
        let y' : ℝ := ((X0 : ℝ) * ((X0 : ℝ) - 2) * y) / (((X0 : ℝ) - 1) ^ 2 - y)
        have hy_lt_y' : y < y' := by
          dsimp [y']
          rw [lt_div_iff₀ hden_pos]
          have h_yx : (X0 : ℝ) < y := hy_gt ⟨0, hs⟩
          have h_diff : (X0 : ℝ) * ((X0 : ℝ) - 2) - (((X0 : ℝ) - 1) ^ 2 - y) =
              y - (X0 : ℝ) + ((X0 : ℝ) - 1) := by ring
          have h_gt : ((X0 : ℝ) - 1) ^ 2 - y < (X0 : ℝ) * ((X0 : ℝ) - 2) := by linarith
          calc y * (((X0 : ℝ) - 1) ^ 2 - y)
              < y * ((X0 : ℝ) * ((X0 : ℝ) - 2)) :=
                mul_lt_mul_of_pos_left h_gt (by linarith [hy1])
            _ = (X0 : ℝ) * ((X0 : ℝ) - 2) * y := by ring
        have hy'1 : 1 < y' := hy1.trans hy_lt_y'
        have hy'_gt : ∀ j : Fin s, (x' j : ℝ) < y' := fun j ↦ by
          have hj : (x' j : ℝ) ≤ (x j : ℝ) := by
            dsimp [x']
            split_ifs with hj0
            · exact_mod_cast Nat.le_trans (Nat.sub_le _ 1)
                (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
            · rfl
          exact lt_of_le_of_lt hj ((hy_gt j).trans hy_lt_y')
        have hlo' : prefixProd x' s le_rfl * (1 - 1 / y') ≤ (a : ℝ) / (b : ℝ) := by
          have h_rel_y : (1 - 1 / ((X0 : ℝ) - 1) ^ 2) * (1 - 1 / y') = 1 - 1 / y := by
            dsimp [y']
            field_simp [show (X0 : ℝ) ≠ 0 by linarith, show (X0 : ℝ) - 1 ≠ 0 by linarith,
              show (X0 : ℝ) - 2 ≠ 0 by linarith, show y ≠ 0 by linarith,
              show ((X0 : ℝ) - 1) ^ 2 - y ≠ 0 by linarith]
            ring
          have h_eq : prefixProd x' s le_rfl * (1 - 1 / y') =
              prefixProd x s le_rfl * (1 - 1 / y) := by
            calc prefixProd x' s le_rfl * (1 - 1 / y')
                = ((1 - 1 / ((X0 : ℝ) - 1) ^ 2) * prefixProd x s le_rfl) * (1 - 1 / y') := by
                  rw [h_prod_rel]
              _ = prefixProd x s le_rfl * ((1 - 1 / ((X0 : ℝ) - 1) ^ 2) * (1 - 1 / y')) := by
                  ring
              _ = prefixProd x s le_rfl * (1 - 1 / y) := by rw [h_rel_y]
          exact h_eq ▸ hlo
        have hPs'_gt' : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x' s le_rfl := by
          rw [prefixProd_def]; exact hP'
        have hhi' : (a : ℝ) / (b : ℝ) < prefixProd x' s le_rfl := by
          have h1 : (a : ℝ) / (b : ℝ) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg a) (by positivity)
              (by exact_mod_cast nielsen_b_ge_add_one hx hb hs hhi)
          exact h1.trans_lt hPs'_gt'
        have hx'0_eq : x' ⟨0, hs⟩ = X0 - 1 := by simp [x', X0]
        have h_ih := ih (X0 - 1) (by omega) hs rfl hmono' hx' hy'1 hy'_gt ha hb
          (by omega : a + 3 ≤ x' ⟨0, hs⟩) hlo' hhi' hPs'_gt'
        have h_prod_le :
            (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
              (a : ℝ) * (∏ j : Fin s, (x' j : ℝ)) * y' := by
          obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
          have h_tail :
              (∏ j : Fin m, (x j.succ : ℝ)) = ∏ j : Fin m, (x' j.succ : ℝ) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [x']
          have h_xy : (X0 : ℝ) * y ≤ ((X0 : ℝ) - 1) * y' := by
            dsimp [y']
            rw [mul_div_assoc', le_div_iff₀ hden_pos]
            have h_yx : (X0 : ℝ) < y := hy_gt ⟨0, hs⟩
            have h_diff : ((X0 : ℝ) - 1) * ((X0 : ℝ) - 2) - (((X0 : ℝ) - 1) ^ 2 - y) =
                y - (X0 : ℝ) + 1 := by ring
            have h_gt : ((X0 : ℝ) - 1) ^ 2 - y ≤ ((X0 : ℝ) - 1) * ((X0 : ℝ) - 2) := by linarith
            calc (X0 : ℝ) * y * (((X0 : ℝ) - 1) ^ 2 - y)
                ≤ (X0 : ℝ) * y * (((X0 : ℝ) - 1) * ((X0 : ℝ) - 2)) :=
                  mul_le_mul_of_nonneg_left h_gt (by positivity)
              _ = ((X0 : ℝ) - 1) * ((X0 : ℝ) * ((X0 : ℝ) - 2) * y) := by ring
          have hx0_r : (x 0 : ℝ) = (X0 : ℝ) := rfl
          have hx'0_r : (x' 0 : ℝ) = (X0 : ℝ) - 1 := by
            have : x' 0 = X0 - 1 := by simp [x', X0]
            rw [this, Nat.cast_sub (by omega : 1 ≤ X0), Nat.cast_one]
          have h_nn : 0 ≤ (a : ℝ) * ∏ j : Fin m, (x' j.succ : ℝ) := by positivity
          calc (a : ℝ) * ((x 0 : ℝ) * ∏ j : Fin m, (x j.succ : ℝ)) * y
              = ((a : ℝ) * ∏ j : Fin m, (x' j.succ : ℝ)) * ((X0 : ℝ) * y) := by
                rw [h_tail, hx0_r]; ring
            _ ≤ ((a : ℝ) * ∏ j : Fin m, (x' j.succ : ℝ)) * (((X0 : ℝ) - 1) * y') :=
                mul_le_mul_of_nonneg_left h_xy h_nn
            _ = (a : ℝ) * ((x' 0 : ℝ) * ∏ j : Fin m, (x' j.succ : ℝ)) * y' := by
                rw [hx'0_r]; ring
        exact h_prod_le.trans h_ih

/-- Joint strong induction on `s` proving both Part A and the tightened Part B. -/
private lemma nielsen_bound_both :
    ∀ s : ℕ,
      (∀ {a b : ℕ} {x : Fin s → ℕ} {y : ℝ},
        StrictMono x → (∀ j : Fin s, 1 < x j) →
        1 < y → (∀ j : Fin s, (x j : ℝ) < y) → 1 ≤ a → 1 ≤ b →
        prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) →
        (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl →
        (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
          (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ)) ∧
      (∀ {a b : ℕ} {x : Fin s → ℕ} {y : ℝ} (hs : 1 ≤ s),
        StrictMono x → (∀ j : Fin s, 1 < x j) →
        1 < y → (∀ j : Fin s, (x j : ℝ) < y) → 1 ≤ a → 1 ≤ b →
        a + 3 ≤ x ⟨0, hs⟩ →
        prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) →
        (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl →
        (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
          partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1))) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have ihA : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
        s' < s → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
        1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
        prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
        (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
        (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
          (((a' + 1) ^ (2 ^ (s' + 1)) - (a' + 1) ^ (2 ^ s') : ℕ) : ℝ) :=
      fun hlt ↦ (ih _ hlt).1
    have ihB : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
        s' < s → (hs' : 1 ≤ s') → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
        1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
        a' + 3 ≤ x' ⟨0, hs'⟩ →
        prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
        (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
        (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
          partBFactor a' s' * ((a' : ℝ) + 1) ^ (2 ^ (s' + 1)) :=
      fun hlt hs' ↦ (ih _ hlt).2 hs'
    have hPartB : ∀ {a b : ℕ} {x : Fin s → ℕ} {y : ℝ} (hs : 1 ≤ s),
        StrictMono x → (∀ j : Fin s, 1 < x j) →
        1 < y → (∀ j : Fin s, (x j : ℝ) < y) → 1 ≤ a → 1 ≤ b →
        a + 3 ≤ x ⟨0, hs⟩ →
        prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) →
        (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl →
        (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
          partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
      intro a b x y hs hmono hx hy1 hy_gt ha hb hx0 hlo hhi
      by_cases hPs : prefixProd x s le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ)
      · exact nielsen_split_partB hmono hx hy1 hy_gt ha hb hs hx0 hlo hhi hPs ihA ihB
      · push Not at hPs
        exact nielsen_case2a ihA ihB (x ⟨0, hs⟩) hs rfl hmono hx hy1 hy_gt ha hb hx0 hlo hhi hPs
    refine ⟨?_, hPartB⟩
    intro a b x y hmono hx hy1 hy_gt ha hb hlo hhi
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs
    · exact nielsen_base_zero hy1 ha hb hlo hhi
    · by_cases hPs : prefixProd x s le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ)
      · exact nielsen_split_real hmono hx hy1 hy_gt ha hb hs hlo hhi hPs ihA
      · push Not at hPs
        have hx0_2 : a + 2 ≤ x ⟨0, hs⟩ := x0_gt_add_one_of_P_gt hx hs hPs
        rcases eq_or_lt_of_le hx0_2 with hx0_eq | hx0_3
        · exact nielsen_peel_add_two hmono hx hy1 hy_gt ha hb hs hx0_eq.symm hlo hhi
            (fun hmono' hx' hy1' hy_gt' ha' hb' hlo' hhi' ↦
              ihA (Nat.sub_lt hs Nat.zero_lt_one) hmono' hx' hy1' hy_gt' ha' hb' hlo' hhi')
        · exact (hPartB hs hmono hx hy1 hy_gt ha hb (by omega) hlo hhi).trans
            (partBFactor_mul_pow_le_sub ha hs)

/-- Real-valued inductive form of Nielsen's product inequality (`\eqref{Eq4}`):
for $s \in \mathbb{N}$, $a, b \ge 1$, strictly increasing integers $1 < x_0 < \dots < x_{s-1}$ and
real $y > \max_j x_j$ satisfying
$\prod_{j < s} (1 - 1/x_j) (1 - 1/y) \le a / b < \prod_{j < s} (1 - 1/x_j)$,
we have $a (\prod_{j < s} x_j) y \le (a + 1)^{2^{s+1}} - (a + 1)^{2^s}$. -/
theorem nielsen_product_bound_real {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlo : (∏ j : Fin s, (1 - 1 / (x j : ℝ))) * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < ∏ j : Fin s, (1 - 1 / (x j : ℝ))) :
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ) := by
  have hlo' : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) := by
    rwa [prefixProd_def]
  have hhi' : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl := by
    rwa [prefixProd_def]
  exact (nielsen_bound_both s).1 hmono hx hy1 hy_gt ha hb hlo' hhi'

/-- Nielsen's product inequality (Lemma 2.2, `\eqref{Eq3}`--`\eqref{Eq4}`):
if $1 < x_0 < \dots < x_{r-1}$ are integers and $a, b \ge 1$ satisfy
$$\prod_{j=0}^{r-1} \left(1 - \frac{1}{x_j}\right) \le \frac{a}{b}
  < \prod_{j=0}^{r-2} \left(1 - \frac{1}{x_j}\right),$$
then $a \prod_{j=0}^{r-1} x_j \le (a + 1)^{2^r} - (a + 1)^{2^{r-1}}$. -/
theorem nielsen_product_bound {r a b : ℕ} {x : Fin r → ℕ}
    (hmono : StrictMono x) (hx : ∀ j : Fin r, 1 < x j) (hb : 1 ≤ b)
    (hlo : (∏ j : Fin r, (1 - 1 / (x j : ℝ))) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < ∏ j : Fin (r - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))) :
    a * ∏ j : Fin r, x j ≤ (a + 1) ^ (2 ^ r) - (a + 1) ^ (2 ^ (r - 1)) := by
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha
  · exfalso
    have hpos : 0 < ∏ j : Fin r, (1 - 1 / (x j : ℝ)) :=
      Finset.prod_pos fun j _ ↦ factor_pos (hx j)
    simp only [Nat.cast_zero, zero_div] at hlo
    linarith
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr
  · exfalso
    change (a : ℝ) / (b : ℝ) < ∏ j : Fin 0, (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ)) at hhi
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at hlo hhi
    linarith
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    let x' : Fin s → ℕ := fun j ↦ x j.castSucc
    let y : ℝ := (x ⟨s, Nat.lt_succ_self s⟩ : ℝ)
    have hmono' : StrictMono x' := fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hx' : ∀ j : Fin s, 1 < x' j := fun j ↦ hx j.castSucc
    have hy1 : 1 < y := Nat.one_lt_cast.mpr (hx ⟨s, Nat.lt_succ_self s⟩)
    have hy_gt : ∀ j : Fin s, (x' j : ℝ) < y := fun j ↦
      Nat.cast_lt.mpr (hmono (Fin.mk_lt_mk.mpr j.isLt))
    have hlo' : (∏ j : Fin s, (1 - 1 / (x' j : ℝ))) * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ) := by
      have h_split :
          (∏ j : Fin (s + 1), (1 - 1 / (x j : ℝ))) =
            (∏ j : Fin s, (1 - 1 / (x' j : ℝ))) * (1 - 1 / y) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      exact h_split ▸ hlo
    have hhi' : (a : ℝ) / (b : ℝ) < ∏ j : Fin s, (1 - 1 / (x' j : ℝ)) := by
      have h_eq :
          (∏ j : Fin (s + 1 - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))) =
            ∏ j : Fin s, (1 - 1 / (x' j : ℝ)) := by
        refine Finset.prod_equiv (Fin.castOrderIso (Nat.add_sub_cancel s 1)).toEquiv
          (by simp) fun j _ ↦ rfl
      exact h_eq ▸ hhi
    have h_real := nielsen_product_bound_real hmono' hx' hy1 hy_gt ha hb hlo' hhi'
    have h_lhs :
        ((a * ∏ j : Fin (s + 1), x j : ℕ) : ℝ) =
          (a : ℝ) * (∏ j : Fin s, (x' j : ℝ)) * y := by
      rw [Nat.cast_mul, Nat.cast_prod, Fin.prod_univ_castSucc]
      dsimp [x', y]
      have hlast : x (Fin.last s) = x ⟨s, Nat.lt_succ_self s⟩ := rfl
      rw [hlast]
      ring
    rw [← h_lhs] at h_real
    rw [Nat.add_sub_cancel]
    exact Nat.cast_le.mp h_real

/-- Sharpness witness for Lemma 2.2: at $r = 2$, $a = 1$, $b = 2$, and $x = (3, 4)$,
all hypotheses of `nielsen_product_bound` hold and equality holds:
$1 \cdot 3 \cdot 4 = 12 = 2^{2^2} - 2^{2^1}$. -/
theorem nielsen_product_bound_sharpness_witness :
    let x : Fin 2 → ℕ := ![3, 4]
    StrictMono x ∧
      (∀ j : Fin 2, 1 < x j) ∧
      (∏ j : Fin 2, (1 - 1 / (x j : ℝ))) ≤ (1 : ℝ) / (2 : ℕ) ∧
      (1 : ℝ) / (2 : ℕ) < ∏ j : Fin (2 - 1), (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ)) ∧
      1 * ∏ j : Fin 2, x j = (1 + 1) ^ (2 ^ 2) - (1 + 1) ^ (2 ^ (2 - 1)) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  · intro j
    fin_cases j <;> simp [x]
  · rw [Fin.prod_univ_two]
    norm_num [x]
  · rw [Fin.prod_univ_one]
    norm_num [x]
  · rw [Fin.prod_univ_two]
    norm_num [x]

end NielsenBound

end Papers.arxiv_2206_10355

end
