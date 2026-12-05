module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10355.NielsenDefectBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 2B Decrement and Prefix-Defect Analysis for Nielsen's Bound

This module establishes the Case 2B step for the proof of Lemma 2.2 (`\label{Eq3}`--`\label{Eq4}`)
in Elchin Hasanalizade, *On a conjecture of Deaconescu* (`arXiv:2206.10355`), where decreasing
`x 0` by `1` reduces the prefix product to or below `a / b`.

## Main declarations

- `nielsen_case2b_D_bound`: combines prefix denominator bounds with the defect
  `D_r = (a + 1) U_r - a V_r` to show `D_r (m + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2` for
  `m = ⌈a V_r / D_r⌉`.
- `nielsen_case2b`: proves the tightened inductive bound `partBFactor a s * (a + 1)^(2^(s + 1))`
  whenever `2 ≤ s`, `a + 3 ≤ x 0`, `a / (a + 1) < P_s(x)`, and `P_s(x') ≤ a / b`.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Section 2, Lemma 2.2):
  Case 2B analysis for `nielsen_product_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10355

namespace NielsenInternal

private lemma prod_fin_split_head {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ℕ) :
    (∏ j : Fin r, f j) = f ⟨0, hr⟩ * ∏ j : Fin (r - 1), f ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  rfl

private lemma prod_fin_split_last {n : ℕ} (f : Fin (n + 1) → ℕ) :
    (∏ j : Fin (n + 1), f j) =
      (∏ j : Fin n, f ⟨j.1, by omega⟩) * f ⟨n, Nat.lt_succ_self n⟩ := by
  rw [Fin.prod_univ_castSucc]
  rfl

private lemma r2_nat_ineq_of_real {a x₀ x₁ : ℕ} (hx0 : 2 ≤ x₀) (hx1 : 1 < x₁)
    (h1 : (1 - 1 / ((x₀ - 1 : ℕ) : ℝ)) * (1 - 1 / (x₁ : ℝ)) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ)) :
    (a + 1) * (x₀ - 2) * (x₁ - 1) ≤ a * (x₀ - 1) * x₁ := by
  have hpos0 : (0 : ℝ) < ((x₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos1 : (0 : ℝ) < (x₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub0 : 1 - 1 / ((x₀ - 1 : ℕ) : ℝ) =
      ((x₀ - 2 : ℕ) : ℝ) / ((x₀ - 1 : ℕ) : ℝ) := by
    have hpos0' : (x₀ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx0
      linarith
    rw [Nat.cast_sub (by omega : 1 ≤ x₀), Nat.cast_sub hx0]
    field_simp [hpos0']; ring
  have hsub1 : 1 - 1 / (x₁ : ℝ) = ((x₁ - 1 : ℕ) : ℝ) / (x₁ : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ x₁)]
    field_simp; ring
  rw [hsub0, hsub1, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hpos0 hpos1) (Nat.cast_pos.mpr (by omega))] at h1
  have h_nat_r : (((((a + 1) * (x₀ - 2) * (x₁ - 1)) : ℕ) : ℝ)) ≤
      ((((a * (x₀ - 1) * x₁) : ℕ) : ℝ)) := by
    calc (((((a + 1) * (x₀ - 2) * (x₁ - 1)) : ℕ) : ℝ))
        = ((x₀ - 2 : ℕ) : ℝ) * ((x₁ - 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ (a : ℝ) * (((x₀ - 1 : ℕ) : ℝ) * (x₁ : ℝ)) := h1
      _ = ((((a * (x₀ - 1) * x₁) : ℕ) : ℝ)) := by push_cast; ring
  exact Nat.cast_le.mp h_nat_r

private lemma prod_div_eq_div {r : ℕ} {f : Fin r → ℕ} (hf : ∀ j : Fin r, 1 < f j) :
    (∏ j : Fin r, (1 - 1 / (f j : ℝ))) =
      ((∏ j : Fin r, (f j - 1) : ℕ) : ℝ) / ((∏ j : Fin r, f j : ℕ) : ℝ) := by
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := hf j
  have hpos : (0 : ℝ) < (f j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ f j), Nat.cast_one, sub_div, div_self hpos.ne']

private lemma rge3_x0_add_three_D_lt4_xlast {a x_last Vz2 Uz2 D : ℕ}
    (hx_last_pos : 1 ≤ x_last)
    (hDz : (D : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) * (Uz2 : ℤ) * ((x_last : ℤ) - 1) -
      (a : ℤ) * ((a : ℤ) + 3) * (Vz2 : ℤ) * (x_last : ℤ))
    (hPr1_nat : a * (a + 2) * Vz2 + 1 ≤ (a + 1) ^ 2 * Uz2)
    (hD_lt4 : D < 4) :
    x_last ≤ (a + 2) ^ 2 - 1 := by
  by_contra hnot
  have hge : (a + 2) ^ 2 ≤ x_last := by omega
  have hPr1_z : (a : ℤ) * ((a : ℤ) + 2) * (Vz2 : ℤ) + 1 ≤ ((a : ℤ) + 1) ^ 2 * (Uz2 : ℤ) := by
    exact_mod_cast hPr1_nat
  have hx_last_ge : (0 : ℤ) ≤ (x_last : ℤ) - ((a : ℤ) + 2) ^ 2 := by
    have : ((a : ℤ) + 2) ^ 2 ≤ (x_last : ℤ) := by exact_mod_cast hge
    omega
  have hx_sub1 : (0 : ℤ) ≤ (x_last : ℤ) - 1 := by omega
  have hVz2_nn : (0 : ℤ) ≤ (Vz2 : ℤ) := Nat.cast_nonneg _
  have hmul : ((a : ℤ) * ((a : ℤ) + 2) * (Vz2 : ℤ) + 1) *
      ((a : ℤ) + 2) * ((x_last : ℤ) - 1) ≤
      ((a : ℤ) + 1) ^ 2 * (Uz2 : ℤ) * ((a : ℤ) + 2) * ((x_last : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPr1_z (by positivity)) hx_sub1
  have hid : ((a : ℤ) * ((a : ℤ) + 2) * (Vz2 : ℤ) + 1) * ((a : ℤ) + 2) * ((x_last : ℤ) - 1) -
      (a : ℤ) * ((a : ℤ) + 1) * ((a : ℤ) + 3) * (Vz2 : ℤ) * (x_last : ℤ) =
      (a : ℤ) * (Vz2 : ℤ) * ((x_last : ℤ) - ((a : ℤ) + 2) ^ 2) +
        ((a : ℤ) + 2) * ((x_last : ℤ) - 1) := by ring
  have hid2 : ((a : ℤ) + 1) * (((a : ℤ) + 1) * ((a : ℤ) + 2) * (Uz2 : ℤ) * ((x_last : ℤ) - 1) -
      (a : ℤ) * ((a : ℤ) + 3) * (Vz2 : ℤ) * (x_last : ℤ)) =
      ((a : ℤ) + 1) ^ 2 * (Uz2 : ℤ) * ((a : ℤ) + 2) * ((x_last : ℤ) - 1) -
        (a : ℤ) * ((a : ℤ) + 1) * ((a : ℤ) + 3) * (Vz2 : ℤ) * (x_last : ℤ) := by ring
  have hterm_nn : 0 ≤ (a : ℤ) * (Vz2 : ℤ) * ((x_last : ℤ) - ((a : ℤ) + 2) ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) hVz2_nn) hx_last_ge
  have hD_ineq_z : ((a : ℤ) + 2) * ((x_last : ℤ) - 1) ≤ ((a : ℤ) + 1) * (D : ℤ) := by
    rw [hDz, hid2]
    linarith only [hmul, hid, hterm_nn]
  have hD_ineq : (a + 2) * (x_last - 1) ≤ (a + 1) * D := by
    zify [hx_last_pos]
    exact hD_ineq_z
  have h_fact : (a + 2) ^ 2 - 1 = (a + 1) * (a + 3) := by
    have h1_sq : 1 ≤ (a + 2) ^ 2 := Nat.one_le_pow 2 (a + 2) (by omega)
    zify [h1_sq]; ring
  have h_lb : (a + 1) * ((a + 2) * (a + 3)) ≤ (a + 2) * (x_last - 1) := by
    calc (a + 1) * ((a + 2) * (a + 3))
        = (a + 2) * ((a + 1) * (a + 3)) := by ring
      _ = (a + 2) * ((a + 2) ^ 2 - 1) := by rw [h_fact]
      _ ≤ (a + 2) * (x_last - 1) := Nat.mul_le_mul_left _ (by omega)
  have h1 : (a + 1) * ((a + 2) * (a + 3)) ≤ (a + 1) * D := h_lb.trans hD_ineq
  have h2 : (a + 2) * (a + 3) ≤ D := Nat.le_of_mul_le_mul_left h1 (by omega)
  have h6 : 6 ≤ (a + 2) * (a + 3) :=
    show 2 * 3 ≤ (a + 2) * (a + 3) from Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Prefix-defect master bound for Case 2B:
`D_r * (m + 1)^2 ≤ partBFactor a s * ((a + 1)^(2^r))^2`. -/
theorem nielsen_case2b_D_bound {s r a : ℕ} {x : Fin s → ℕ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hr2 : 2 ≤ r) (hrs : r ≤ s)
    (hx0 : a + 3 ≤ x ⟨0, by omega⟩)
    (hPr_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x r hrs)
    (hPr1'_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) <
      ∏ j : Fin (r - 1), (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
        else x ⟨j.1, by omega⟩ : ℕ) : ℝ)))
    (hPr'_le : ∏ j : Fin r, (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
      else x ⟨j.1, by omega⟩ : ℕ) : ℝ)) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ))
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
    let V := denProd x r hrs
    let U := numProd x r hrs
    let D := (a + 1) * U - a * V
    let m := (a * V + D - 1) / D
    0 < D ∧ (D : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ r)) ^ 2 := by
  intro V U D m
  let x' : Fin r → ℕ := fun j ↦ if j.1 = 0 then x ⟨0, by omega⟩ - 1 else x ⟨j.1, by omega⟩
  have hmono' : StrictMono x' := by
    intro i j hij
    dsimp [x']
    rcases eq_or_ne i.1 0 with hi0 | hi0 <;> rcases eq_or_ne j.1 0 with hj0 | hj0
    · omega
    · have := hmono (Fin.mk_lt_mk.mpr hij : ⟨i.1, by omega⟩ < ⟨j.1, by omega⟩)
      have hi_eq : (⟨i.1, by omega⟩ : Fin s) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq] at this
      have hx0_pos := hx ⟨0, by omega⟩
      simp only [hi0, hj0, ↓reduceIte]
      omega
    · omega
    · simp only [hi0, hj0, ↓reduceIte]
      exact hmono (Fin.mk_lt_mk.mpr hij : (⟨i.1, by omega⟩ : Fin s) < ⟨j.1, by omega⟩)
  have hx' : ∀ j : Fin r, 1 < x' j := by
    intro j
    dsimp [x']
    split_ifs
    · omega
    · exact hx ⟨j.1, by omega⟩
  have h_num_lt : a * V < (a + 1) * U := by
    have hq := hPr_gt
    rw [prefixProd_eq_div hx r hrs] at hq
    have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (denProd_pos hx r hrs)
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) hV_pos] at hq
    have h1 : (((a * V : ℕ) : ℝ)) < ((((a + 1) * U : ℕ) : ℝ)) := by
      calc (((a * V : ℕ) : ℝ)) = (a : ℝ) * (V : ℝ) := by push_cast; ring
        _ < (U : ℝ) * ((a + 1 : ℕ) : ℝ) := hq
        _ = ((((a + 1) * U : ℕ) : ℝ)) := by push_cast; ring
    exact Nat.cast_lt.mp h1
  have hD_pos : 0 < D := by dsimp [D]; omega
  refine ⟨hD_pos, ?_⟩
  let x'' : Fin (r - 1) → ℕ := fun j ↦ x' ⟨j.1, by omega⟩
  have hr1_lt : r - 1 < s := by omega
  have hr1_ge1 : 1 ≤ r - 1 := by omega
  have hmono'' : StrictMono x'' := fun i j hij ↦ hmono' (Fin.mk_lt_mk.mpr hij)
  have hx'' : ∀ j : Fin (r - 1), 1 < x'' j := fun j ↦ hx' ⟨j.1, by omega⟩
  let y'' : ℝ := (x ⟨r - 1, by omega⟩ : ℝ)
  have hy''_1 : 1 < y'' := Nat.one_lt_cast.mpr (hx ⟨r - 1, by omega⟩)
  have hx'_last : x' ⟨r - 1, by omega⟩ = x ⟨r - 1, by omega⟩ := by
    have hr1_ne0 : r - 1 ≠ 0 := by omega
    simp [x', hr1_ne0]
  have hy''_gt : ∀ j : Fin (r - 1), (x'' j : ℝ) < y'' := fun j ↦ by
    have h1 := hmono' (Fin.mk_lt_mk.mpr (by omega : j.1 < r - 1) :
      ⟨j.1, by omega⟩ < ⟨r - 1, by omega⟩)
    rw [hx'_last] at h1
    exact Nat.cast_lt.mpr h1
  have hP''_eq : prefixProd x'' (r - 1) le_rfl =
      ∏ j : Fin (r - 1), (1 - 1 / (x' ⟨j.1, by omega⟩ : ℝ)) :=
    prefixProd_def x'' (r - 1) le_rfl
  have hP''_prod : prefixProd x'' (r - 1) le_rfl * (1 - 1 / y'') =
      ∏ j : Fin r, (1 - 1 / (x' j : ℝ)) := by
    have hr_eq : (r - 1) + 1 = r := by omega
    calc prefixProd x'' (r - 1) le_rfl * (1 - 1 / y'')
        = (∏ j : Fin (r - 1), (1 - 1 / (x' ⟨j.1, by omega⟩ : ℝ))) *
            (1 - 1 / (x' ⟨r - 1, by omega⟩ : ℝ)) := by
          dsimp [y'']; rw [hP''_eq, ← hx'_last]
      _ = ∏ j : Fin (r - 1 + 1), (1 - 1 / (x' ⟨j.1, by omega⟩ : ℝ)) := by
          rw [Fin.prod_univ_castSucc]; rfl
      _ = ∏ j : Fin r, (1 - 1 / (x' j : ℝ)) :=
          Finset.prod_equiv (Fin.castOrderIso hr_eq).toEquiv (by simp) fun _ _ ↦ rfl
  have hlo'' : prefixProd x'' (r - 1) le_rfl * (1 - 1 / y'') ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rw [hP''_prod]
    exact hPr'_le
  have hhi'' : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x'' (r - 1) le_rfl := by
    rw [prefixProd_def]
    exact hPr1'_gt
  have h_ihA'' := ihA hr1_lt hmono'' hx'' hy''_1 hy''_gt ha (by omega : 1 ≤ a + 1) hlo'' hhi''
  have hV'_eq : (∏ j : Fin (r - 1), (x'' j : ℝ)) * y'' =
      ((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ : ℝ) := by
    have hr_eq : (r - 1) + 1 = r := by omega
    have h1 : (∏ j : Fin (r - 1), (x'' j : ℝ)) * y'' = ∏ j : Fin r, (x' j : ℝ) := by
      dsimp [y'']; rw [← hx'_last]
      calc (∏ j : Fin (r - 1), (x' ⟨j.1, by omega⟩ : ℝ)) * (x' ⟨r - 1, by omega⟩ : ℝ)
          = ∏ j : Fin (r - 1 + 1), (x' ⟨j.1, by omega⟩ : ℝ) := by
              rw [Fin.prod_univ_castSucc]; rfl
        _ = ∏ j : Fin r, (x' j : ℝ) :=
            Finset.prod_equiv (Fin.castOrderIso hr_eq).toEquiv (by simp) fun _ _ ↦ rfl
    rw [h1]
    have h_nat : (∏ j : Fin r, x' j) =
        (x ⟨0, by omega⟩ - 1) * ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩ := by
      rw [prod_fin_split_head (by omega : 1 ≤ r) x']
      have hx'0 : x' ⟨0, by omega⟩ = x ⟨0, by omega⟩ - 1 := by simp [x']
      rw [hx'0]
      congr 1
    have h_r := congrArg (Nat.cast : ℕ → ℝ) h_nat
    simpa [Nat.cast_prod, Nat.cast_mul] using h_r
  let Vz := ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩
  let Uz := ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ - 1)
  have hV_split : V = x ⟨0, by omega⟩ * Vz := by
    dsimp [V, Vz]; rw [denProd_def]
    exact prod_fin_split_head (by omega : 1 ≤ r) fun j ↦ x ⟨j.1, by omega⟩
  have hU_split : U = (x ⟨0, by omega⟩ - 1) * Uz := by
    dsimp [U, Uz]; rw [numProd_def]
    exact prod_fin_split_head (by omega : 1 ≤ r) fun j ↦ x ⟨j.1, by omega⟩ - 1
  have hD_le_aVz : (x ⟨0, by omega⟩ - 2) * D ≤ a * Vz := by
    have hP'_nat : (a + 1) * ((x ⟨0, by omega⟩ - 2) * Uz) ≤ a * ((x ⟨0, by omega⟩ - 1) * Vz) := by
      have h1 : ∏ j : Fin r, (1 - 1 / (x' j : ℝ)) =
          ((∏ j : Fin r, (x' j - 1) : ℕ) : ℝ) / ((∏ j : Fin r, x' j : ℕ) : ℝ) :=
        prod_div_eq_div hx'
      have hP'r := hPr'_le
      rw [h1] at hP'r
      have hden_pos : (0 : ℝ) < ((∏ j : Fin r, x' j : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ by have := hx' j; omega)
      rw [div_le_div_iff₀ hden_pos (Nat.cast_pos.mpr (by omega))] at hP'r
      have hU' : ∏ j : Fin r, (x' j - 1) = (x ⟨0, by omega⟩ - 2) * Uz := by
        rw [prod_fin_split_head (by omega : 1 ≤ r) fun j ↦ x' j - 1]
        have hx'0 : x' ⟨0, by omega⟩ - 1 = x ⟨0, by omega⟩ - 2 := by simp [x']; omega
        rw [hx'0]
        congr 1
      have hV' : ∏ j : Fin r, x' j = (x ⟨0, by omega⟩ - 1) * Vz := by
        rw [prod_fin_split_head (by omega : 1 ≤ r) x']
        have hx'0 : x' ⟨0, by omega⟩ = x ⟨0, by omega⟩ - 1 := by simp [x']
        rw [hx'0]
        congr 1
      rw [hU', hV'] at hP'r
      have h2 : (((((a + 1) * ((x ⟨0, by omega⟩ - 2) * Uz)) : ℕ) : ℝ)) ≤
          ((((a * ((x ⟨0, by omega⟩ - 1) * Vz)) : ℕ) : ℝ)) := by
        calc (((((a + 1) * ((x ⟨0, by omega⟩ - 2) * Uz)) : ℕ) : ℝ))
            = (((x ⟨0, by omega⟩ - 2) * Uz : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
              push_cast; ring
          _ ≤ (a : ℝ) * (((x ⟨0, by omega⟩ - 1) * Vz : ℕ) : ℝ) := hP'r
          _ = ((((a * ((x ⟨0, by omega⟩ - 1) * Vz)) : ℕ) : ℝ)) := by push_cast; ring
      exact Nat.cast_le.mp h2
    have hx0_2 : 2 ≤ x ⟨0, by omega⟩ := by omega
    have hx0_1 : 1 ≤ x ⟨0, by omega⟩ := by omega
    have hDz : (D : ℤ) = ((a : ℤ) + 1) * (U : ℤ) - (a : ℤ) * (V : ℤ) := by
      dsimp [D]
      rw [Int.ofNat_sub h_num_lt.le]
      push_cast; rfl
    have hV_z : (V : ℤ) = (x ⟨0, by omega⟩ : ℤ) * (Vz : ℤ) := by
      rw [hV_split, Nat.cast_mul]
    have hU_z : (U : ℤ) = ((x ⟨0, by omega⟩ : ℤ) - 1) * (Uz : ℤ) := by
      rw [hU_split, Nat.cast_mul, Nat.cast_sub hx0_1, Nat.cast_one]
    have hP'_z : ((a : ℤ) + 1) * (((x ⟨0, by omega⟩ : ℤ) - 2) * (Uz : ℤ)) ≤
        (a : ℤ) * (((x ⟨0, by omega⟩ : ℤ) - 1) * (Vz : ℤ)) := by
      have hc := Int.ofNat_le.mpr hP'_nat
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hx0_2, Nat.cast_sub hx0_1] using hc
    have hx0_1z : (0 : ℤ) ≤ (x ⟨0, by omega⟩ : ℤ) - 1 := by omega
    zify [hx0_2]
    rw [hDz, hV_z, hU_z]
    nlinarith only [hP'_z, hx0_1z]
  have hDx : x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ - 2) * D ≤ a * V := by
    rw [hV_split]
    calc x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ - 2) * D
        = x ⟨0, by omega⟩ * ((x ⟨0, by omega⟩ - 2) * D) := by ring
      _ ≤ x ⟨0, by omega⟩ * (a * Vz) := Nat.mul_le_mul_left _ hD_le_aVz
      _ = a * (x ⟨0, by omega⟩ * Vz) := by ring
  rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_gt
  · have hx0_eq' : x ⟨0, by omega⟩ = a + 3 := hx0_eq.symm
    have hD_even : 2 ∣ D := by
      have h1 : 2 ∣ (a + 1) * (x ⟨0, by omega⟩ - 1) := by
        rw [hx0_eq']
        exact even_iff_two_dvd.mp (Nat.even_mul_succ_self (a + 1))
      have h2 : 2 ∣ a * x ⟨0, by omega⟩ := by
        rw [hx0_eq']
        have hsum : a * (a + 3) = a * (a + 1) + 2 * a := by ring
        rw [hsum]
        exact dvd_add (even_iff_two_dvd.mp (Nat.even_mul_succ_self a)) (dvd_mul_right 2 a)
      dsimp [D]
      rw [hU_split, hV_split]
      have hd1 : 2 ∣ (a + 1) * ((x ⟨0, by omega⟩ - 1) * Uz) := by
        rw [← mul_assoc]; exact dvd_mul_of_dvd_left h1 Uz
      have hd2 : 2 ∣ a * (x ⟨0, by omega⟩ * Vz) := by
        rw [← mul_assoc]; exact dvd_mul_of_dvd_left h2 Vz
      exact Nat.dvd_sub hd1 hd2
    have hD2 : 2 ≤ D := by
      rcases hD_even with ⟨k, hk⟩
      omega
    rcases eq_or_lt_of_le hr2 with rfl | hr3
    · rcases eq_or_ne a 1 with rfl | ha_ne1
      · exfalso
        have hx1_gt : 4 < x ⟨1, by omega⟩ := by
          have := hmono
            (Fin.mk_lt_mk.mpr (by omega : 0 < 1) : (⟨0, by omega⟩ : Fin s) < ⟨1, by omega⟩)
          omega
        have h4 : (2 / 3 : ℝ) * (1 - 1 / (x ⟨1, by omega⟩ : ℝ)) ≤ 1 / 2 := by
          have this := hPr'_le
          rw [Fin.prod_univ_two] at this
          simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, hx0_eq'] at this
          norm_num at this ⊢
          exact this
        have h5 : (4 / 5 : ℝ) ≤ 1 - 1 / (x ⟨1, by omega⟩ : ℝ) := by
          have : (5 : ℝ) ≤ (x ⟨1, by omega⟩ : ℝ) := by exact_mod_cast hx1_gt
          have : 1 / (x ⟨1, by omega⟩ : ℝ) ≤ 1 / 5 :=
            one_div_le_one_div_of_le (by norm_num) this
          linarith
        linarith
      · have ha2 : 2 ≤ a := by omega
        have hP2'_nat : (a + 1) * (x ⟨0, by omega⟩ - 2) * (x ⟨1, by omega⟩ - 1) ≤
            a * (x ⟨0, by omega⟩ - 1) * x ⟨1, by omega⟩ := by
          have h1 := hPr'_le
          rw [Fin.prod_univ_two] at h1
          simp only [Fin.val_zero, Fin.val_one, ↓reduceIte] at h1
          exact r2_nat_ineq_of_real (by omega) (hx ⟨1, by omega⟩) h1
        have hV_eq : V = x ⟨0, by omega⟩ * x ⟨1, by omega⟩ := by
          dsimp [V]; rw [denProd_def, Fin.prod_univ_two]; rfl
        have hU_eq : U = (x ⟨0, by omega⟩ - 1) * (x ⟨1, by omega⟩ - 1) := by
          dsimp [U]; rw [numProd_def, Fin.prod_univ_two]; rfl
        have hD_eq : D = (a + 1) * (x ⟨0, by omega⟩ - 1) * (x ⟨1, by omega⟩ - 1) -
            a * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ := by
          dsimp [D]; rw [hU_eq, hV_eq]; ring_nf
        have hres := r2_x0_add_three_bound (m := m) ha2 hx0_eq' hP2'_nat hD_eq hD_pos
          (by dsimp [m]; rw [hV_eq])
        rw [partBFactor_of_ne_one_ne_one ha_ne1 (by omega : s ≠ 1),
          show (2 : ℕ) ^ 2 = 4 by norm_num]
        calc (D : ℝ) * ((m : ℝ) + 1) ^ 2
            ≤ (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ 8 := hres
          _ = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * (((a : ℝ) + 1) ^ 4) ^ 2 := by ring
    · have haV'_le : ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) ≤
          (((a + 1) ^ (2 ^ r) - (a + 1) ^ (2 ^ (r - 1)) : ℕ) : ℝ) := by
        have h1 : (a : ℝ) * (((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ) *
            ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ : ℝ)) =
            (a : ℝ) * (∏ j : Fin (r - 1), (x'' j : ℝ)) * y'' := by
          rw [mul_assoc, hV'_eq]
        have h2 : (((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ)) =
            (a : ℝ) * (((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ) *
              ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ : ℝ)) := by
          dsimp [Vz]; push_cast; ring
        rw [h2, h1]
        rwa [show (r - 1) + 1 = r by omega] at h_ihA''
      have haV'_pow : ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) ≤
          ((a : ℝ) + 1) ^ (2 ^ r) := by
        refine haV'_le.trans ?_
        rw [real_cast_pow_sub_pow_eq (a + 1) (2 ^ r) (2 ^ (r - 1)) (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega))]
        push_cast
        linarith only [show (0 : ℝ) ≤ ((a : ℝ) + 1) ^ (2 ^ (r - 1)) by positivity]
      have haV_bound : ((a * V : ℕ) : ℝ) ≤
          (((a : ℝ) + 3) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ r) := by
        have h_nat : (a + 2) * (a * V) = (a + 3) * (a * ((x ⟨0, by omega⟩ - 1) * Vz)) := by
          rw [hV_split, hx0_eq', show a + 3 - 1 = a + 2 by omega]
          ring
        have h_r : ((a : ℝ) + 2) * ((a * V : ℕ) : ℝ) =
            ((a : ℝ) + 3) * ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) := by
          calc ((a : ℝ) + 2) * ((a * V : ℕ) : ℝ)
              = (((a + 2) * (a * V) : ℕ) : ℝ) := by push_cast; ring
            _ = (((a + 3) * (a * ((x ⟨0, by omega⟩ - 1) * Vz)) : ℕ) : ℝ) := by rw [h_nat]
            _ = ((a : ℝ) + 3) * ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) := by
              push_cast; ring
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < (a : ℝ) + 2), h_r]
        exact mul_le_mul_of_nonneg_left haV'_pow (by positivity)
      rcases lt_or_ge D 4 with hD_lt4 | hD_ge4
      · have hD2_eq : D = 2 := by
          rcases hD_even with ⟨k, hk⟩; omega
        let Vz2 := ∏ j : Fin (r - 2), x ⟨j.1 + 1, by omega⟩
        let Uz2 := ∏ j : Fin (r - 2), (x ⟨j.1 + 1, by omega⟩ - 1)
        have hVz_split : Vz = Vz2 * x ⟨r - 1, by omega⟩ := by
          dsimp [Vz, Vz2]
          have hr12 : r - 1 = (r - 2) + 1 := by omega
          calc ∏ j : Fin (r - 1), x ⟨j.1 + 1, by omega⟩
              = ∏ j : Fin (r - 2 + 1), x ⟨j.1 + 1, by omega⟩ :=
                Finset.prod_equiv (Fin.castOrderIso hr12).toEquiv (by simp) fun _ _ ↦ rfl
            _ = Vz2 * x ⟨r - 1, by omega⟩ := by
                rw [prod_fin_split_last fun j ↦ x ⟨j.1 + 1, by omega⟩]
                congr 1; exact congrArg x (Fin.ext (by simp; omega))
        have hUz_split : Uz = Uz2 * (x ⟨r - 1, by omega⟩ - 1) := by
          dsimp [Uz, Uz2]
          have hr12 : r - 1 = (r - 2) + 1 := by omega
          calc ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ - 1)
              = ∏ j : Fin (r - 2 + 1), (x ⟨j.1 + 1, by omega⟩ - 1) :=
                Finset.prod_equiv (Fin.castOrderIso hr12).toEquiv (by simp) fun _ _ ↦ rfl
            _ = Uz2 * (x ⟨r - 1, by omega⟩ - 1) := by
                rw [prod_fin_split_last fun j ↦ x ⟨j.1 + 1, by omega⟩ - 1]
                congr 2; exact congrArg x (Fin.ext (by simp; omega))
        have hPr1_nat : a * (a + 2) * Vz2 + 1 ≤ (a + 1) ^ 2 * Uz2 := by
          have h_prod_eq : ∏ j : Fin (r - 1), (1 - 1 / (x' ⟨j.1, by omega⟩ : ℝ)) =
              (((a + 1) * Uz2 : ℕ) : ℝ) / (((a + 2) * Vz2 : ℕ) : ℝ) := by
            have h_num : ∏ j : Fin (r - 1), (x' ⟨j.1, by omega⟩ - 1) = (a + 1) * Uz2 := by
              rw [prod_fin_split_head (by omega : 1 ≤ r - 1) fun j ↦ x' ⟨j.1, by omega⟩ - 1]
              have h0 : x' ⟨0, by omega⟩ - 1 = a + 1 := by simp [x', hx0_eq']
              rw [h0]
              congr 1
            have h_den : ∏ j : Fin (r - 1), x' ⟨j.1, by omega⟩ = (a + 2) * Vz2 := by
              rw [prod_fin_split_head (by omega : 1 ≤ r - 1) fun j ↦ x' ⟨j.1, by omega⟩]
              have h0 : x' ⟨0, by omega⟩ = a + 2 := by simp [x', hx0_eq']
              rw [h0]
              congr 1
            rw [← h_num, ← h_den]
            exact prod_div_eq_div fun j ↦ hx' ⟨j.1, by omega⟩
          have hPr1'_gt' : (a : ℝ) / ((a + 1 : ℕ) : ℝ) <
              ∏ j : Fin (r - 1), (1 - 1 / (x' ⟨j.1, by omega⟩ : ℝ)) := hPr1'_gt
          rw [h_prod_eq] at hPr1'_gt'
          have hden_pos : (0 : ℝ) < (((a + 2) * Vz2 : ℕ) : ℝ) := by
            dsimp [Vz2]
            have hVz2_pos : 0 < ∏ j : Fin (r - 2), x ⟨j.1 + 1, by omega⟩ :=
              Finset.prod_pos fun j _ ↦ by have := hx ⟨j.1 + 1, by omega⟩; omega
            exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) hVz2_pos)
          rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) hden_pos] at hPr1'_gt'
          have h2 : (((a * (a + 2) * Vz2 : ℕ) : ℝ)) < (((((a + 1) ^ 2 * Uz2) : ℕ) : ℝ)) := by
            calc (((a * (a + 2) * Vz2 : ℕ) : ℝ))
                = (a : ℝ) * (((a + 2) * Vz2 : ℕ) : ℝ) := by push_cast; ring
              _ < (((a + 1) * Uz2 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) := hPr1'_gt'
              _ = (((((a + 1) ^ 2 * Uz2) : ℕ) : ℝ)) := by push_cast; ring
          have h3 := Nat.cast_lt.mp h2
          omega
        have hx_last_pos : 1 ≤ x ⟨r - 1, by omega⟩ := by
          have := hx ⟨r - 1, by omega⟩; omega
        have hDz : (D : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) * (Uz2 : ℤ) *
            ((x ⟨r - 1, by omega⟩ : ℤ) - 1) -
            (a : ℤ) * ((a : ℤ) + 3) * (Vz2 : ℤ) * (x ⟨r - 1, by omega⟩ : ℤ) := by
          have hD_z : (D : ℤ) = ((a : ℤ) + 1) * (U : ℤ) - (a : ℤ) * (V : ℤ) := by
            dsimp [D]; rw [Int.ofNat_sub h_num_lt.le]; push_cast; rfl
          have hU_z : (U : ℤ) =
              ((a : ℤ) + 2) * (Uz2 : ℤ) * ((x ⟨r - 1, by omega⟩ : ℤ) - 1) := by
            rw [hU_split, hx0_eq', show a + 3 - 1 = a + 2 by omega, hUz_split]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx_last_pos, Nat.cast_one]
            push_cast; ring
          have hV_z : (V : ℤ) =
              ((a : ℤ) + 3) * (Vz2 : ℤ) * (x ⟨r - 1, by omega⟩ : ℤ) := by
            rw [hV_split, hx0_eq', hVz_split]
            push_cast; ring
          rw [hD_z, hU_z, hV_z]
          ring
        have hx_last : x ⟨r - 1, by omega⟩ ≤ (a + 2) ^ 2 - 1 :=
          rge3_x0_add_three_D_lt4_xlast hx_last_pos hDz hPr1_nat hD_lt4
        let xr : Fin r → ℕ := fun j ↦ x ⟨j.1, by omega⟩
        have hmono_xr : StrictMono xr := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr hij)
        have hxr0 : xr ⟨0, by omega⟩ = a + 3 := by dsimp [xr]; exact hx0_eq'
        have hxr_last : xr ⟨r - 1, by omega⟩ ≤ (a + 2) ^ 2 - 1 := by
          dsimp [xr]; exact hx_last
        have hV_eq_xr : V = ∏ j : Fin r, xr j := by dsimp [V, xr]; exact denProd_def x r hrs
        have hres := rge3_x0_add_three_D2_bound (x := xr) ha hr3 hs hmono_xr hxr0 hxr_last
        have hm_eq_xr : m = (a * (∏ j : Fin r, xr j) + 2 - 1) / 2 := by
          dsimp [m]; rw [hD2_eq, hV_eq_xr]; congr 1
        rw [hD2_eq, hm_eq_xr]
        exact hres
      · have hDx' : (a + 1) * (a + 3) * D ≤ a * V := by
          have h1 := hDx
          rw [hx0_eq', show a + 3 - 2 = a + 1 by omega, mul_comm (a + 3) (a + 1)] at h1
          exact h1
        exact rge3_x0_add_three_Dge4_bound (m := m) ha hr3 hs hD_ge4 hDx' haV_bound rfl
  · have hx0_4 : a + 4 ≤ x ⟨0, by omega⟩ := hx0_gt
    rcases eq_or_lt_of_le hr2 with rfl | hr3
    · have hP2'_nat : (a + 1) * (x ⟨0, by omega⟩ - 2) * (x ⟨1, by omega⟩ - 1) ≤
          a * (x ⟨0, by omega⟩ - 1) * x ⟨1, by omega⟩ := by
        have h1 := hPr'_le
        rw [Fin.prod_univ_two] at h1
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte] at h1
        exact r2_nat_ineq_of_real (by omega) (hx ⟨1, by omega⟩) h1
      have hx01 : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ :=
        hmono (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin s) < ⟨1, by omega⟩)
      have ha3 : 3 ≤ a := by
        let u : ℕ := x ⟨0, by omega⟩ - (a + 1)
        have hx0_eq : x ⟨0, by omega⟩ = a + 1 + u := by omega
        have h1_eq : x ⟨0, by omega⟩ - 1 = a + u := by omega
        have h2_eq : x ⟨0, by omega⟩ - 2 = a + u - 1 := by omega
        have hu_mul : (u - 1) * x ⟨1, by omega⟩ ≤ (a + 1) * (x ⟨0, by omega⟩ - 2) := by
          have hP := hP2'_nat
          rw [h1_eq, h2_eq] at hP
          rw [h2_eq]
          zify [show 1 ≤ x ⟨1, by omega⟩ by have := hx ⟨1, by omega⟩; omega,
            show 1 ≤ u by omega, show 1 ≤ a + u by omega] at hP ⊢
          nlinarith
        have hx1_ge : a + u + 2 ≤ x ⟨1, by omega⟩ := by omega
        have h1_z : ((u : ℤ) - 1) * ((a : ℤ) + (u : ℤ) + 2) ≤
            ((a : ℤ) + 1) * ((a : ℤ) + (u : ℤ) - 1) := by
          have h_nat : (u - 1) * (a + u + 2) ≤ (a + 1) * (a + u - 1) := by
            calc (u - 1) * (a + u + 2) ≤ (u - 1) * x ⟨1, by omega⟩ :=
                  Nat.mul_le_mul_left _ hx1_ge
              _ ≤ (a + 1) * (x ⟨0, by omega⟩ - 2) := hu_mul
              _ = (a + 1) * (a + u - 1) := by rw [h2_eq]
          zify [show 1 ≤ u by omega, show 1 ≤ a + u by omega] at h_nat
          exact h_nat
        have ha1_sq : (u : ℤ) ^ 2 < ((a : ℤ) + 1) ^ 2 := by nlinarith
        have hu_lt : (u : ℤ) < (a : ℤ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by positivity) ha1_sq
        omega
      have hbf_s : partBFactor a s = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 :=
        partBFactor_of_ne_one_ne_one (by omega) (by omega)
      have hV_eq : V = x ⟨0, by omega⟩ * x ⟨1, by omega⟩ := by
        dsimp [V]; rw [denProd_def, Fin.prod_univ_two]; rfl
      have hU_eq : U = (x ⟨0, by omega⟩ - 1) * (x ⟨1, by omega⟩ - 1) := by
        dsimp [U]; rw [numProd_def, Fin.prod_univ_two]; rfl
      have hD_eq : D = (a + 1) * (x ⟨0, by omega⟩ - 1) * (x ⟨1, by omega⟩ - 1) -
          a * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ := by
        dsimp [D]; rw [hU_eq, hV_eq]; ring_nf
      rw [hbf_s, show (2 : ℕ) ^ 2 = 4 by norm_num]
      rcases eq_or_lt_of_le (show 1 ≤ D by omega) with hD1 | hD2
      · have hm_eq : m = a * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) := by
          dsimp [m]; rw [← hD1, hV_eq]; simp
        rw [← hD1, hm_eq]
        have h_base := r2_D1_bound ha3 hx0_4 hx01 hP2'_nat (hD_eq.symm.trans hD1.symm)
          (by simpa only [hV_eq, hU_eq, mul_assoc] using h_num_lt)
        have h_sq := pow_le_pow_left₀ (by positivity) h_base 2
        calc ((1 : ℕ) : ℝ) * (((a * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) : ℕ) : ℝ) + 1) ^ 2
            = (((a * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) : ℕ) : ℝ) + 1) ^ 2 := by norm_num
          _ ≤ ((((a : ℝ) + 1) / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ 4) ^ 2 := h_sq
          _ = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * (((a : ℝ) + 1) ^ 4) ^ 2 := by ring
      · have hDx2 : x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ - 2) * D ≤
            a * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩) := by rwa [← hV_eq]
        rw [← pow_mul, show (4 : ℕ) * 2 = 8 by norm_num]
        exact r2_Dge2_bound (m := m) ha3 hx0_4 hx01 hP2'_nat hD2 hDx2 (by dsimp [m]; rw [hV_eq])
    · have hx''0 : a + 3 ≤ x'' ⟨0, hr1_ge1⟩ := by
        have hx'0 : x'' ⟨0, hr1_ge1⟩ = x ⟨0, by omega⟩ - 1 := by simp [x'', x']
        omega
      have h_ihB'' := ihB hr1_lt hr1_ge1 hmono'' hx'' hy''_1 hy''_gt ha (by omega : 1 ≤ a + 1)
        hx''0 hlo'' hhi''
      have haV'_le : ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) ≤
          partBFactor a (r - 1) * ((a : ℝ) + 1) ^ (2 ^ r) := by
        have h1 : (a : ℝ) * (((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ) *
            ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ : ℝ)) =
            (a : ℝ) * (∏ j : Fin (r - 1), (x'' j : ℝ)) * y'' := by
          rw [mul_assoc, hV'_eq]
        have h2 : (((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ)) =
            (a : ℝ) * (((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ) *
              ∏ j : Fin (r - 1), (x ⟨j.1 + 1, by omega⟩ : ℝ)) := by
          dsimp [Vz]; push_cast; ring
        rw [h2, h1]
        rwa [show (r - 1) + 1 = r by omega] at h_ihB''
      have haV_bound : ((a * V : ℕ) : ℝ) ≤
          ((x ⟨0, by omega⟩ : ℝ) / ((x ⟨0, by omega⟩ : ℝ) - 1)) *
            partBFactor a (r - 1) * ((a : ℝ) + 1) ^ (2 ^ r) := by
        have h_nat : (x ⟨0, by omega⟩ - 1) * (a * V) =
            x ⟨0, by omega⟩ * (a * ((x ⟨0, by omega⟩ - 1) * Vz)) := by
          rw [hV_split]; ring
        have h_r : ((x ⟨0, by omega⟩ : ℝ) - 1) * ((a * V : ℕ) : ℝ) =
            (x ⟨0, by omega⟩ : ℝ) * ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) := by
          calc ((x ⟨0, by omega⟩ : ℝ) - 1) * ((a * V : ℕ) : ℝ)
              = (((x ⟨0, by omega⟩ - 1 : ℕ) : ℝ)) * ((a * V : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ x ⟨0, by omega⟩), Nat.cast_one]
            _ = (((x ⟨0, by omega⟩ - 1) * (a * V) : ℕ) : ℝ) := (Nat.cast_mul _ _).symm
            _ = ((x ⟨0, by omega⟩ * (a * ((x ⟨0, by omega⟩ - 1) * Vz)) : ℕ) : ℝ) := by
                rw [h_nat]
            _ = (x ⟨0, by omega⟩ : ℝ) * ((a * ((x ⟨0, by omega⟩ - 1) * Vz) : ℕ) : ℝ) :=
                Nat.cast_mul _ _
        have hx01_pos : (0 : ℝ) < (x ⟨0, by omega⟩ : ℝ) - 1 := by
          have : (5 : ℝ) ≤ (x ⟨0, by omega⟩ : ℝ) := by
            exact_mod_cast (by omega : 5 ≤ x ⟨0, by omega⟩)
          linarith
        rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀' hx01_pos, h_r]
        exact mul_le_mul_of_nonneg_left haV'_le (by positivity)
      rcases eq_or_lt_of_le (show 1 ≤ D from hD_pos) with hD1 | hD2
      · have hm_eq : m = a * V := by dsimp [m]; rw [← hD1]; simp
        rw [← hD1, hm_eq]
        exact rge3_x0_ge_add_four_D1_bound ha hr3 hs hx0_4 haV_bound
      · exact rge3_x0_ge_add_four_Dge2_bound (m := m) ha hr3 hs hx0_4 hD2 hDx haV_bound rfl

/-- Case 2B main step: when `2 ≤ s`, `a + 3 ≤ x 0`, `a / (a + 1) < P_s(x)`, and
`P_s(x') ≤ a / (a + 1)`, proves `partBFactor a s * (a + 1)^(2^(s + 1))`. -/
theorem nielsen_case2b {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 2 ≤ s)
    (hx0 : a + 3 ≤ x ⟨0, by omega⟩)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (hPs_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x s le_rfl)
    (hPs'_le : ∏ j : Fin s, (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
      else x j : ℕ) : ℝ)) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ))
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
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
  have hb_ge : a + 1 ≤ b := nielsen_b_ge_add_one hx hb (by omega) hhi
  let x' : Fin s → ℕ := fun j ↦ if j.1 = 0 then x ⟨0, by omega⟩ - 1 else x j
  have hPs'_a1 : prefixProd x' s le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rw [prefixProd_def]
    exact hPs'_le
  let S := (Finset.range s).filter fun k ↦
    if hk : k ≤ s then (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x' k hk else False
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, (by omega : 1 ≤ s), ↓reduceDIte]
    refine ⟨by omega, ?_⟩
    rw [prefixProd_succ x' 0 (by omega), prefixProd_zero, one_mul]
    have hx'0 : a + 2 ≤ x' ⟨0, by omega⟩ := by simp [x']; omega
    have h1 : ((a + 1 : ℕ) : ℝ) < (x' ⟨0, by omega⟩ : ℝ) :=
      by exact_mod_cast (by omega : a + 1 < x' ⟨0, by omega⟩)
    have h2 : 1 / (x' ⟨0, by omega⟩ : ℝ) < 1 / ((a + 1 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) h1
    have h3 : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  let k := S.max' hS_ne
  have hk_ge1 : 1 ≤ k := Finset.le_max' S 1 h1_mem
  have hk_lt : k < s := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1
  let r := k + 1
  have hr2 : 2 ≤ r := by omega
  have hrs : r ≤ s := by omega
  have hk_hi : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x' k (by omega) := by
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    simpa [k, (by omega : k ≤ s)] using hmem
  have hr_lo : prefixProd x' r hrs ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hrs with hr_eq | hr_lt
    · have hpeq : prefixProd x' r hrs = prefixProd x' s le_rfl := by congr 1
      exact hpeq ▸ hPs'_a1
    · by_contra hnot
      push Not at hnot
      have hr_mem : r ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, hrs, ↓reduceDIte]
        exact ⟨hr_lt, hnot⟩
      have hle := Finset.le_max' S r hr_mem
      omega
  have hPr_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x r hrs :=
    lt_of_lt_of_le hPs_gt (prefixProd_anti hx hrs le_rfl)
  have hPr1'_gt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) <
      ∏ j : Fin (r - 1), (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
        else x ⟨j.1, by omega⟩ : ℕ) : ℝ)) := by
    have hr1_k : k = r - 1 := by omega
    have heq : prefixProd x' k (by omega) =
        ∏ j : Fin (r - 1), (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
          else x ⟨j.1, by omega⟩ : ℕ) : ℝ)) := by
      rw [prefixProd_def]
      exact Finset.prod_equiv (Fin.castOrderIso hr1_k).toEquiv (by simp) fun j _ ↦ rfl
    exact heq ▸ hk_hi
  have hPr'_le : ∏ j : Fin r, (1 - 1 / ((if j.1 = 0 then x ⟨0, by omega⟩ - 1
      else x ⟨j.1, by omega⟩ : ℕ) : ℝ)) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rwa [prefixProd_def] at hr_lo
  obtain ⟨hD_pos, hD_bound⟩ := nielsen_case2b_D_bound hmono hx ha hs hr2 hrs hx0
    hPr_gt hPr1'_gt hPr'_le ihA ihB
  set V := denProd x r hrs
  set U := numProd x r hrs
  set D := (a + 1) * U - a * V
  set m := (a * V + D - 1) / D
  have hV_pos : 1 ≤ V := denProd_pos hx r hrs
  have hU_pos : 1 ≤ U := numProd_pos hx r hrs
  have haV_lt : a * V < (a + 1) * U := by
    have hq := hPr_gt
    rw [prefixProd_eq_div hx r hrs] at hq
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hV_pos)] at hq
    have h1 : (((a * V : ℕ) : ℝ)) < ((((a + 1) * U : ℕ) : ℝ)) := by
      calc (((a * V : ℕ) : ℝ)) = (a : ℝ) * (V : ℝ) := by push_cast; ring
        _ < (U : ℝ) * ((a + 1 : ℕ) : ℝ) := hq
        _ = ((((a + 1) * U : ℕ) : ℝ)) := by push_cast; ring
    exact Nat.cast_lt.mp h1
  have hm_ge1 : 1 ≤ m := by
    have h1 : D ≤ a * V + D - 1 := by
      have : 1 ≤ a * V := Nat.mul_pos ha hV_pos
      omega
    exact Nat.div_pos h1 hD_pos
  have haV_le_Dm : a * V ≤ D * m := by
    have hdiv : m * D + (a * V + D - 1) % D = a * V + D - 1 := by
      dsimp [m]
      exact Nat.div_add_mod' (a * V + D - 1) D
    have hmod : (a * V + D - 1) % D ≤ D - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hD_pos)
    rw [mul_comm m D] at hdiv
    omega
  let t := s - r
  have ht_lt : t < s := by omega
  let x₂ : Fin t → ℕ := fun j ↦ x ⟨r + j.1, by omega⟩
  have hmono₂ : StrictMono x₂ := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr (by omega))
  have hx₂ : ∀ j : Fin t, 1 < x₂ j := fun j ↦ hx ⟨r + j.1, by omega⟩
  have hy₂_gt : ∀ j : Fin t, (x₂ j : ℝ) < y := fun j ↦ hy_gt ⟨r + j.1, by omega⟩
  let a' := a * V
  let b' := b * U
  have ha' : 1 ≤ a' := Nat.mul_pos ha hV_pos
  have hb' : 1 ≤ b' := Nat.mul_pos hb hU_pos
  have hPr_pos : 0 < prefixProd x r hrs := prefixProd_pos hx r hrs
  have hsplit_s : prefixProd x s le_rfl = prefixProd x r hrs * prefixProd x₂ t le_rfl := by
    have hrt : r + t = s := by omega
    have h1 := prefixProd_add x r t (by omega)
    have h2 : prefixProd x (r + t) (by omega) = prefixProd x s le_rfl := by congr 1
    have h3 : prefixProd x₂ t le_rfl =
        ∏ j : Fin t, (1 - 1 / (x ⟨r + j.1, by omega⟩ : ℝ)) :=
      prefixProd_def x₂ t le_rfl
    rw [h3, ← h2]
    exact h1
  have ha'b'_eq : (a' : ℝ) / (b' : ℝ) = ((a : ℝ) / (b : ℝ)) / prefixProd x r hrs := by
    rw [prefixProd_eq_div hx r hrs]
    dsimp [a', b']
    push_cast
    rw [div_div_eq_mul_div]
    ring
  have hlo₂ : prefixProd x₂ t le_rfl * (1 - 1 / y) ≤ (a' : ℝ) / (b' : ℝ) := by
    rw [ha'b'_eq, le_div_iff₀ hPr_pos, mul_comm, ← mul_assoc, ← hsplit_s]
    exact hlo
  have hhi₂ : (a' : ℝ) / (b' : ℝ) < prefixProd x₂ t le_rfl := by
    rw [ha'b'_eq, div_lt_iff₀ hPr_pos, mul_comm, ← hsplit_s]
    exact hhi
  have hlo_m : prefixProd x₂ t le_rfl * (1 - 1 / y) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have h1 : (a' : ℝ) / (b' : ℝ) ≤ (a' : ℝ) / ((a' + D : ℕ) : ℝ) := by
      have haU_eq : a' + D = (a + 1) * U := by dsimp [a', D]; omega
      have hb_le : a' + D ≤ b' := by
        rw [haU_eq]; dsimp [b']; exact Nat.mul_le_mul_right U hb_ge
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg a') (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast hb_le)
    have h2 : (a' : ℝ) / ((a' + D : ℕ) : ℝ) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
      have h_nat : a' * (m + 1) ≤ m * (a' + D) := by
        calc a' * (m + 1) = a' * m + a' := by ring
          _ ≤ a' * m + D * m := Nat.add_le_add_left haV_le_Dm _
          _ = m * (a' + D) := by ring
      have h_r := Nat.cast_le (α := ℝ).mpr h_nat
      push_cast at h_r ⊢
      linarith
    exact hlo₂.trans (h1.trans h2)
  have h_tail : (a' : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y ≤
      ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t) := by
    by_cases hm_lt : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < prefixProd x₂ t le_rfl
    · have hih := ihA ht_lt hmono₂ hx₂ hy1 hy₂_gt hm_ge1 (by omega : 1 ≤ m + 1) hlo_m hm_lt
      have hm_le_pow : (m : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y ≤
          ((m : ℝ) + 1) ^ (2 ^ (t + 1)) := by
        refine hih.trans ?_
        rw [real_cast_pow_sub_pow_eq (m + 1) (2 ^ (t + 1)) (2 ^ t) (by omega)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))]
        push_cast
        linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1) ^ (2 ^ t) by positivity]
      have hD_le_pow : (D : ℝ) ≤ (D : ℝ) ^ (2 ^ t) :=
        le_self_pow₀ (by exact_mod_cast hD_pos) (Nat.ne_of_gt (Nat.one_le_two_pow))
      calc (a' : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y
          ≤ ((D * m : ℕ) : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := by
            have ha_r : (a' : ℝ) ≤ ((D * m : ℕ) : ℝ) := Nat.cast_le.mpr haV_le_Dm
            have hp : 0 ≤ (∏ j : Fin t, (x₂ j : ℝ)) * y := by positivity
            calc (a' : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y
                = (a' : ℝ) * ((∏ j : Fin t, (x₂ j : ℝ)) * y) := by ring
              _ ≤ ((D * m : ℕ) : ℝ) * ((∏ j : Fin t, (x₂ j : ℝ)) * y) :=
                  mul_le_mul_of_nonneg_right ha_r hp
              _ = ((D * m : ℕ) : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := by ring
        _ = (D : ℝ) * ((m : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y) := by push_cast; ring
        _ ≤ (D : ℝ) * ((m : ℝ) + 1) ^ (2 ^ (t + 1)) :=
            mul_le_mul_of_nonneg_left hm_le_pow (by positivity)
        _ ≤ (D : ℝ) ^ (2 ^ t) * ((m : ℝ) + 1) ^ (2 ^ (t + 1)) :=
            mul_le_mul_of_nonneg_right hD_le_pow (by positivity)
        _ = ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t) := by
            rw [mul_pow, ← pow_mul, mul_comm 2 (2 ^ t), ← pow_succ]
    · push Not at hm_lt
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have ht_eq : t = 0 := by omega
        have hP0 : prefixProd x₂ t le_rfl = 1 := by
          have h1 : prefixProd x₂ t le_rfl = prefixProd x₂ 0 (Nat.zero_le t) := by congr 1
          rw [h1, prefixProd_zero]
        rw [hP0] at hm_lt
        have : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast Nat.lt_succ_self m
        linarith only [hm_lt, this]
      let S₂ := (Finset.range t).filter fun j ↦
        if hj : j ≤ t then (m : ℝ) / ((m + 1 : ℕ) : ℝ) < prefixProd x₂ j hj else False
      have h0_mem : 0 ∈ S₂ := by
        simp only [S₂, Finset.mem_filter, Finset.mem_range, Nat.zero_le, ↓reduceDIte,
          prefixProd_zero]
        refine ⟨ht_pos, ?_⟩
        rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast Nat.lt_succ_self m
      have hS2_ne : S₂.Nonempty := ⟨0, h0_mem⟩
      let j := S₂.max' hS2_ne
      have hj_lt : j < t :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S₂ hS2_ne)).1
      have hj1_le : j + 1 ≤ t := by omega
      have hj_hi : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < prefixProd x₂ j (by omega) := by
        have hmem := (Finset.mem_filter.mp (Finset.max'_mem S₂ hS2_ne)).2
        simpa [j, (by omega : j ≤ t)] using hmem
      have hj_lo : prefixProd x₂ (j + 1) hj1_le ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le hj1_le with hj1_eq | hj1_lt
        · have hpeq : prefixProd x₂ (j + 1) hj1_le = prefixProd x₂ t le_rfl := by congr 1
          exact hpeq ▸ hm_lt
        · by_contra hnot
          push Not at hnot
          have hj1_mem : j + 1 ∈ S₂ := by
            simp only [S₂, Finset.mem_filter, Finset.mem_range, hj1_le, ↓reduceDIte]
            exact ⟨hj1_lt, hnot⟩
          have hle := Finset.le_max' S₂ (j + 1) hj1_mem
          omega
      let x₁ : Fin j → ℕ := fun i ↦ x₂ ⟨i.1, by omega⟩
      have hmono₁ : StrictMono x₁ := fun p q hpq ↦ hmono₂ (Fin.mk_lt_mk.mpr hpq)
      have hx₁ : ∀ i : Fin j, 1 < x₁ i := fun i ↦ hx₂ ⟨i.1, by omega⟩
      let y₁ : ℝ := (x₂ ⟨j, hj_lt⟩ : ℝ)
      have hy₁1 : 1 < y₁ := Nat.one_lt_cast.mpr (hx₂ ⟨j, hj_lt⟩)
      have hy₁_gt : ∀ i : Fin j, (x₁ i : ℝ) < y₁ := fun i ↦
        Nat.cast_lt.mpr (hmono₂ (Fin.mk_lt_mk.mpr i.isLt))
      have h_eq : prefixProd x₁ j le_rfl = prefixProd x₂ j (by omega) := by
        rw [prefixProd_def, prefixProd_def]
      have hlo₁ : prefixProd x₁ j le_rfl * (1 - 1 / y₁) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [h_eq]
        change prefixProd x₂ j (by omega) * (1 - 1 / (x₂ ⟨j, hj_lt⟩ : ℝ)) ≤ _
        rw [← prefixProd_succ x₂ j hj1_le]
        exact hj_lo
      have hj_hi₁ : (m : ℝ) / ((m + 1 : ℕ) : ℝ) < prefixProd x₁ j le_rfl := h_eq.symm ▸ hj_hi
      have hih₁ := ihA (hj_lt.trans ht_lt) hmono₁ hx₁ hy₁1 hy₁_gt hm_ge1 (by omega : 1 ≤ m + 1)
        hlo₁ hj_hi₁
      have hm_den_nat : m * denProd x₂ (j + 1) hj1_le ≤
          (m + 1) ^ (2 ^ (j + 1)) - (m + 1) ^ (2 ^ j) := by
        have hcast : ((m * denProd x₂ (j + 1) hj1_le : ℕ) : ℝ) =
            (m : ℝ) * (∏ i : Fin j, (x₁ i : ℝ)) * y₁ := by
          dsimp [y₁]
          rw [denProd_succ x₂ j hj1_le, denProd_def]
          simp only [x₁, Nat.cast_mul, Nat.cast_prod]
          ring
        rw [← hcast] at hih₁
        exact Nat.cast_le.mp hih₁
      let a₂ := a' * denProd x₂ (j + 1) hj1_le
      let b₂ := b' * numProd x₂ (j + 1) hj1_le
      have ha₂ : 1 ≤ a₂ := Nat.mul_pos ha' (denProd_pos hx₂ (j + 1) hj1_le)
      have hb₂ : 1 ≤ b₂ := Nat.mul_pos hb' (numProd_pos hx₂ (j + 1) hj1_le)
      have ha₂_add_le : a₂ + 1 ≤ (D * (m + 1) ^ 2) ^ (2 ^ j) := by
        have ha2_le_D : a₂ ≤ D * ((m + 1) ^ (2 ^ (j + 1)) - (m + 1) ^ (2 ^ j)) := by
          calc a₂ = a' * denProd x₂ (j + 1) hj1_le := rfl
            _ ≤ (D * m) * denProd x₂ (j + 1) hj1_le := Nat.mul_le_mul_right _ haV_le_Dm
            _ = D * (m * denProd x₂ (j + 1) hj1_le) := by ring
            _ ≤ D * ((m + 1) ^ (2 ^ (j + 1)) - (m + 1) ^ (2 ^ j)) :=
                Nat.mul_le_mul_left D hm_den_nat
        rcases eq_or_ne j 0 with hj0 | hj0
        · rw [hj0] at ha2_le_D ⊢
          have h_sub_le : (m + 1) ^ (2 ^ (0 + 1)) - (m + 1) ^ (2 ^ 0) = m * (m + 1) := by
            norm_num; zify [show m + 1 ≤ (m + 1) ^ 2 by nlinarith]; ring
          rw [h_sub_le] at ha2_le_D
          have hDm1 : 1 ≤ D * (m + 1) := Nat.mul_pos hD_pos (by omega)
          have h_target : D * (m * (m + 1)) + 1 ≤ D * (m + 1) ^ 2 := by
            have h1 : D * (m * (m + 1)) + D * (m + 1) = D * (m + 1) ^ 2 := by ring
            omega
          simpa using Nat.succ_le_of_lt
            (ha2_le_D.trans_lt (by omega : D * (m * (m + 1)) < D * (m + 1) ^ 2))
        · have hj1 : 1 ≤ j := by omega
          have h2j : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
          have hD_le_pow : D ≤ D ^ (2 ^ j) :=
            Nat.le_self_pow (Nat.ne_of_gt (Nat.one_le_two_pow)) D
          have h_pow_le : (m + 1) ^ (2 ^ j) ≤ (m + 1) ^ (2 ^ (j + 1)) :=
            Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))
          have h_1_le_term : 1 ≤ D * (m + 1) ^ (2 ^ j) :=
            Nat.mul_pos hD_pos (Nat.one_le_pow _ _ (by omega))
          have h1 : D * ((m + 1) ^ (2 ^ (j + 1)) - (m + 1) ^ (2 ^ j)) + 1 ≤
              D * (m + 1) ^ (2 ^ (j + 1)) := by
            rw [Nat.mul_sub_left_distrib]
            have h_le2 : D * (m + 1) ^ (2 ^ j) ≤ D * (m + 1) ^ (2 ^ (j + 1)) :=
              Nat.mul_le_mul_left D h_pow_le
            omega
          have h2 : D * (m + 1) ^ (2 ^ (j + 1)) ≤ (D * (m + 1) ^ 2) ^ (2 ^ j) := by
            calc D * (m + 1) ^ (2 ^ (j + 1))
                ≤ D ^ (2 ^ j) * (m + 1) ^ (2 ^ (j + 1)) := Nat.mul_le_mul_right _ hD_le_pow
              _ = D ^ (2 ^ j) * ((m + 1) ^ 2) ^ (2 ^ j) := by
                  rw [← pow_mul, mul_comm 2 (2 ^ j), ← pow_succ]
              _ = (D * (m + 1) ^ 2) ^ (2 ^ j) := (Nat.mul_pow _ _ _).symm
          omega
      let t₂ := t - (j + 1)
      have ht2_lt : t₂ < s := by omega
      let x₃ : Fin t₂ → ℕ := fun i ↦ x₂ ⟨(j + 1) + i.1, by omega⟩
      have hmono₃ : StrictMono x₃ := fun p q hpq ↦ hmono₂ (Fin.mk_lt_mk.mpr (by omega))
      have hx₃ : ∀ i : Fin t₂, 1 < x₃ i := fun i ↦ hx₂ ⟨(j + 1) + i.1, by omega⟩
      have hy₃_gt : ∀ i : Fin t₂, (x₃ i : ℝ) < y := fun i ↦ hy₂_gt ⟨(j + 1) + i.1, by omega⟩
      have hP2_pos : 0 < prefixProd x₂ (j + 1) hj1_le := prefixProd_pos hx₂ (j + 1) hj1_le
      have ha₂b₂_eq : (a₂ : ℝ) / (b₂ : ℝ) =
          ((a' : ℝ) / (b' : ℝ)) / prefixProd x₂ (j + 1) hj1_le := by
        rw [prefixProd_eq_div hx₂ (j + 1) hj1_le]
        dsimp [a₂, b₂]
        push_cast
        rw [div_div_eq_mul_div]
        ring
      have hsplit_t : prefixProd x₂ t le_rfl =
          prefixProd x₂ (j + 1) hj1_le * prefixProd x₃ t₂ le_rfl := by
        have hjt : (j + 1) + t₂ = t := by omega
        have h1 := prefixProd_add x₂ (j + 1) t₂ (by omega)
        have h2 : prefixProd x₂ ((j + 1) + t₂) (by omega) = prefixProd x₂ t le_rfl := by congr 1
        have h3 : prefixProd x₃ t₂ le_rfl =
            ∏ i : Fin t₂, (1 - 1 / (x₂ ⟨(j + 1) + i.1, by omega⟩ : ℝ)) :=
          prefixProd_def x₃ t₂ le_rfl
        rw [h3, ← h2]
        exact h1
      have hlo₃ : prefixProd x₃ t₂ le_rfl * (1 - 1 / y) ≤ (a₂ : ℝ) / (b₂ : ℝ) := by
        rw [ha₂b₂_eq, le_div_iff₀ hP2_pos, mul_comm, ← mul_assoc, ← hsplit_t]
        exact hlo₂
      have hhi₃ : (a₂ : ℝ) / (b₂ : ℝ) < prefixProd x₃ t₂ le_rfl := by
        rw [ha₂b₂_eq, div_lt_iff₀ hP2_pos, mul_comm, ← hsplit_t]
        exact hhi₂
      have hih₂ := ihA ht2_lt hmono₃ hx₃ hy1 hy₃_gt ha₂ hb₂ hlo₃ hhi₃
      have hden_split2 : (a' : ℝ) * (∏ i : Fin t, (x₂ i : ℝ)) * y =
          (a₂ : ℝ) * (∏ i : Fin t₂, (x₃ i : ℝ)) * y := by
        have h1 := denProd_add x₂ (j + 1) t₂ (by omega)
        have h2 : denProd x₂ ((j + 1) + t₂) (by omega) = ∏ i : Fin t, x₂ i := by
          have hjt : (j + 1) + t₂ = t := by omega
          rw [denProd_def]
          exact Finset.prod_equiv (Fin.castOrderIso hjt).toEquiv (by simp) fun _ _ ↦ rfl
        rw [h2] at h1
        have h1r := congrArg (Nat.cast : ℕ → ℝ) h1
        simp only [Nat.cast_mul, Nat.cast_prod] at h1r
        have ha2_cast : (a₂ : ℝ) = (a' : ℝ) * (denProd x₂ (j + 1) hj1_le : ℝ) := by
          dsimp [a₂]; rw [Nat.cast_mul]
        rw [h1r, ha2_cast]
        dsimp [x₃]
        ring
      have ha2_pow_le : (((a₂ + 1) ^ (2 ^ (t₂ + 1)) - (a₂ + 1) ^ (2 ^ t₂) : ℕ) : ℝ) ≤
          ((D : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (2 ^ t) := by
        have h_sub_le : (a₂ + 1) ^ (2 ^ (t₂ + 1)) - (a₂ + 1) ^ (2 ^ t₂) ≤
            (a₂ + 1) ^ (2 ^ (t₂ + 1)) := Nat.sub_le _ _
        have h_pow_mono : (a₂ + 1) ^ (2 ^ (t₂ + 1)) ≤
            ((D * (m + 1) ^ 2) ^ (2 ^ j)) ^ (2 ^ (t₂ + 1)) :=
          Nat.pow_le_pow_left ha₂_add_le _
        have h_exp : ((D * (m + 1) ^ 2) ^ (2 ^ j)) ^ (2 ^ (t₂ + 1)) =
            (D * (m + 1) ^ 2) ^ (2 ^ t) := by
          rw [← pow_mul, ← pow_add]
          congr 2
          omega
        have h_nat : (a₂ + 1) ^ (2 ^ (t₂ + 1)) - (a₂ + 1) ^ (2 ^ t₂) ≤
            (D * (m + 1) ^ 2) ^ (2 ^ t) := h_sub_le.trans (h_pow_mono.trans_eq h_exp)
        have h_r := Nat.cast_le (α := ℝ).mpr h_nat
        push_cast at h_r
        exact h_r
      exact hden_split2.symm ▸ (hih₂.trans ha2_pow_le)
  have hden_split_main : (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y =
      (a' : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := by
    have h1 := denProd_add x r t (by omega)
    have h2 : denProd x (r + t) (by omega) = ∏ j : Fin s, x j := by
      have hrt : r + t = s := by omega
      rw [denProd_def]
      exact Finset.prod_equiv (Fin.castOrderIso hrt).toEquiv (by simp) fun _ _ ↦ rfl
    rw [h2] at h1
    have h1r := congrArg (Nat.cast : ℕ → ℝ) h1
    simp only [Nat.cast_mul, Nat.cast_prod] at h1r
    dsimp [a', x₂]
    rw [h1r, Nat.cast_mul]
    ring
  rw [hden_split_main]
  exact h_tail.trans (pow_two_pow_partB_finish (by omega : r + t = s) hD_bound)

end NielsenInternal

end Papers.arxiv_2206_10355

end
