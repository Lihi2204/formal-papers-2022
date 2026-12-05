/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. S. Bhargav, Sagnik Dutta, Nitin Saxena,
   "Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits",
   lipics-mfcs-2022-18, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.18. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_18.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Diophantine Sequences and Subset Imbalance Bounds

Number-theoretic bounds for the depth-dependent base/coefficient sequences `(b_m, c_m, p, q)`,
greedy base-`(b_0, ..., b_{Δ-2})` representations, Claims 8–10, and the Diophantine subset
imbalance bounds used in Lemma 7 of Bhargav–Dutta–Saxena (MFCS 2022).

## Main definitions

- `Papers.«lipics-mfcs-2022-18».greedyBaseDigits`: top-down greedy digits in base
  `(b_0, ..., b_M)`.

## Main results

- `Papers.«lipics-mfcs-2022-18».lbBaseB_le`, `lbBaseB_ge_half`, `lbCoeffAbs_le`,
  `lbCoeffAbs_ge_half`: Equation (1) bounds on `b_m` and `|c_m|`.
- `Papers.«lipics-mfcs-2022-18».lbParamP_mul_lbBaseB_modEq`, `lbParamQ_bounds`:
  Equation (2) congruence `p b_m ≡ c_m [ZMOD q]` and bounds on `q`.
- `Papers.«lipics-mfcs-2022-18».claim8_abs_sum_lt`, `claim9_abs_sum_ge`,
  `claim10_min_ge`: Claims 8, 9, and 10.
- `Papers.«lipics-mfcs-2022-18».diophantine_dist_bound`, `lbWord_subset_imbalance`,
  `lbWord_subset_imbalance_two`: Equation (3) and final subset imbalance bounds for Lemma 7.
-/

public section

namespace Papers.lipics_mfcs_2022_18

/-! ### Auxiliary Fibonacci and Radix Inequalities -/

section AuxFib

private theorem id_le_fibGap : ∀ n : ℕ, n ≤ fibGap n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [fibGap_add_two]; have := id_le_fibGap n; have := id_le_fibGap (n + 1); omega

private theorem succ_le_fibOffset : ∀ n : ℕ, n + 1 ≤ fibOffset n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [fibOffset_add_two]; have := succ_le_fibOffset n; have := succ_le_fibOffset (n + 1); omega

private theorem lbRadix_eq_pow_sub_one (lam m : ℕ) :
    lbRadix lam m = lam ^ (fibGap (m + 1) - fibGap m) - 1 := rfl

private theorem one_le_lbRadix {lam : ℕ} (hlam : 3 ≤ lam) (m : ℕ) : 1 ≤ lbRadix lam m := by
  rw [lbRadix_eq_pow_sub_one]
  have hpow : 3 ≤ lam ^ (fibGap (m + 1) - fibGap m) :=
    hlam.trans (by simpa using Nat.pow_le_pow_right (by omega) (fibGap_sub_pos m))
  omega

private theorem lbCoeffC_eq (Δ lam m : ℕ) :
    lbCoeffC Δ lam m = (-1 : ℤ) ^ m * (lbCoeffAbs Δ lam m : ℤ) := rfl

private theorem lbParamQ_eq (Δ lam : ℕ) :
    lbParamQ Δ lam = lbParamP Δ lam * lam + lbCoeffAbs Δ lam 1 := rfl

private theorem distToInt_eq (x : ℝ) :
    distToInt x = |x - (round x : ℝ)| := rfl

end AuxFib

/-! ### Part 1: Equation (1) — Bounds on `b_m` and `|c_m|` -/

section Eq1

theorem lbBaseB_le {lam : ℕ} (hlam : 3 ≤ lam) (m : ℕ) :
    lbBaseB lam m ≤ lam ^ fibGap m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [lbBaseB_add_two, lbRadix_eq_pow_sub_one]
      have hk0' : lbBaseB lam k ≤ lam ^ fibGap (k + 1) :=
        (ih k (by omega)).trans (Nat.pow_le_pow_right (by omega) (fibGap_mono (Nat.le_succ k)))
      have hk1 : lbBaseB lam (k + 1) ≤ lam ^ fibGap (k + 1) := ih (k + 1) (by omega)
      have hpow1 : 1 ≤ lam ^ (fibGap (k + 2) - fibGap (k + 1)) := Nat.one_le_pow _ _ (by omega)
      calc
        lbBaseB lam k + (lam ^ (fibGap (k + 2) - fibGap (k + 1)) - 1) * lbBaseB lam (k + 1)
          ≤ lam ^ fibGap (k + 1) +
              (lam ^ (fibGap (k + 2) - fibGap (k + 1)) - 1) * lam ^ fibGap (k + 1) := by gcongr
        _ = lam ^ (fibGap (k + 2) - fibGap (k + 1)) * lam ^ fibGap (k + 1) := by
            cases h : lam ^ (fibGap (k + 2) - fibGap (k + 1)) with
            | zero => omega
            | succ t => simp [Nat.succ_mul]; ring
        _ = lam ^ fibGap (k + 2) := by
            rw [← pow_add, Nat.sub_add_cancel (fibGap_mono (Nat.le_succ _))]

private theorem two_mul_lbBaseB_ge_strong {lam : ℕ} (hlam : 3 ≤ lam) :
    ∀ m : ℕ, 1 ≤ m →
      lam ^ fibGap m + lam ^ (fibGap m - (m - 1)) ≤ 2 * lbBaseB lam m
  | 0, hm => by omega
  | 1, _ => by simp [lbBaseB_one]; omega
  | 2, _ => by
    rw [lbBaseB_add_two, lbBaseB_zero, lbBaseB_one, lbRadix_one, fibGap_two]
    zify [show 1 ≤ lam by omega, show lam ≤ lam ^ 2 by nlinarith]; norm_num; nlinarith
  | k + 3, _ => by
    have hk1 := two_mul_lbBaseB_ge_strong hlam (k + 2) (by omega)
    rw [show k + 3 = (k + 1) + 2 from rfl, lbBaseB_add_two, lbRadix_eq_pow_sub_one]
    set d := fibGap (k + 3) - fibGap (k + 2)
    have hsub : fibGap (k + 2) ≤ fibGap (k + 3) := fibGap_mono (Nat.le_succ _)
    have hd_ge : k + 2 ≤ d := by
      have h1 : d = fibOffset (k + 1) := fibGap_sub_succ (k + 1)
      have h2 := succ_le_fibOffset (k + 1); omega
    have hgap_k2 : k + 1 ≤ fibGap (k + 2) := (id_le_fibGap (k + 2)).trans' (by omega)
    have hgap_k3 : k + 2 ≤ fibGap (k + 3) := (id_le_fibGap (k + 3)).trans' (by omega)
    have hpow_d : 1 ≤ lam ^ d := Nat.one_le_pow _ _ (by omega)
    have hstep := Nat.mul_le_mul_left (lam ^ d - 1) hk1
    have h1 : (lam ^ d - 1) * (lam ^ fibGap (k + 2) + lam ^ (fibGap (k + 2) - (k + 1))) +
        (lam ^ fibGap (k + 2) + lam ^ (fibGap (k + 2) - (k + 1))) =
        lam ^ fibGap (k + 3) + lam ^ (fibGap (k + 3) - (k + 1)) := by
      calc _ = lam ^ d * (lam ^ fibGap (k + 2) + lam ^ (fibGap (k + 2) - (k + 1))) := by
              cases h : lam ^ d with | zero => omega | succ t => simp [Nat.succ_mul]
        _ = lam ^ d * lam ^ fibGap (k + 2) + lam ^ d * lam ^ (fibGap (k + 2) - (k + 1)) := by ring
        _ = _ := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsub,
            show d + (fibGap (k + 2) - (k + 1)) = fibGap (k + 3) - (k + 1) from by omega]
    have h2 : lam ^ (fibGap (k + 3) - (k + 2)) * 3 ≤ lam ^ (fibGap (k + 3) - (k + 1)) := by
      rw [show fibGap (k + 3) - (k + 1) = fibGap (k + 3) - (k + 2) + 1 from by omega, pow_succ]
      exact Nat.mul_le_mul_left _ hlam
    have h4 : lam ^ fibGap (k + 2) ≤ lam ^ (fibGap (k + 3) - (k + 2)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : lam ^ (fibGap (k + 2) - (k + 1)) ≤ lam ^ (fibGap (k + 3) - (k + 2)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : lam ^ fibGap (k + 3) + lam ^ (fibGap (k + 3) - (k + 2)) ≤
        (lam ^ d - 1) * (lam ^ fibGap (k + 2) + lam ^ (fibGap (k + 2) - (k + 1))) := by
      linarith [h1, h2, h4, h5]
    have h7 : lam ^ fibGap (k + 3) + lam ^ (fibGap (k + 3) - (k + 3 - 1)) ≤
        (lam ^ d - 1) * (2 * lbBaseB lam (k + 2)) := by
      simpa [show k + 3 - 1 = k + 2 from rfl] using h6.trans hstep
    change _ ≤ 2 * (lbBaseB lam (k + 1) + (lam ^ d - 1) * lbBaseB lam (k + 2))
    linarith

theorem lbBaseB_ge_half {lam : ℕ} (hlam : 3 ≤ lam) (m : ℕ) :
    (lam : ℝ) ^ fibGap m / 2 ≤ (lbBaseB lam m : ℝ) := by
  have hnat : lam ^ fibGap m ≤ 2 * lbBaseB lam m := by
    cases m with
    | zero => simp
    | succ k => have := two_mul_lbBaseB_ge_strong hlam (k + 1) (by omega); omega
  have hreal : ((lam ^ fibGap m : ℕ) : ℝ) ≤ ((2 * lbBaseB lam m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal; linarith

theorem lbBaseB_pos {lam : ℕ} (hlam : 3 ≤ lam) (m : ℕ) : 0 < lbBaseB lam m := by
  have h := lbBaseB_ge_half hlam m
  have hpow : (0 : ℝ) < (lam : ℝ) ^ fibGap m := by positivity
  by_contra hle
  have h0 : lbBaseB lam m = 0 := by omega
  rw [h0] at h; simp only [CharP.cast_eq_zero] at h; linarith

private theorem lbCoeffAbs_rev_le {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    ∀ t : ℕ, t ≤ Δ - 2 →
      lbCoeffAbs Δ lam (Δ - 2 - t) ≤ lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - t + 1)) := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      rw [Nat.sub_zero, lbCoeffAbs_top, show Δ - 2 + 1 = Δ - 1 from by omega, Nat.sub_self,
        pow_zero]
    | 1 =>
      rw [show Δ - 2 - 1 = Δ - 3 from by omega, lbCoeffAbs_sub_three Δ lam hΔ,
        show Δ - 3 + 1 = Δ - 2 from by omega]
    | s + 2 =>
      have hrec := lbCoeffAbs_rec Δ lam (Δ - 2 - (s + 2)) (by omega)
      rw [show Δ - 2 - (s + 2) + 1 = Δ - 2 - (s + 1) from by omega,
          show Δ - 2 - (s + 2) + 2 = Δ - 2 - s from by omega] at hrec
      rw [hrec]
      have ih0 := ih s (by omega) (by omega)
      have ih1 := ih (s + 1) (by omega) (by omega)
      have hgap_12 : fibGap (Δ - 2 - (s + 2) + 1) ≤ fibGap (Δ - 2 - (s + 1) + 1) :=
        fibGap_mono (by omega)
      have hgap_23 : fibGap (Δ - 2 - (s + 1) + 1) ≤ fibGap (Δ - 2 - s + 1) :=
        fibGap_mono (by omega)
      have hgap_top : fibGap (Δ - 2 - (s + 1) + 1) ≤ fibGap (Δ - 1) := fibGap_mono (by omega)
      have ih0' : lbCoeffAbs Δ lam (Δ - 2 - s) ≤
          lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - (s + 1) + 1)) :=
        ih0.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hgap_23 _))
      have hd : lbRadix lam (Δ - 2 - (s + 1)) =
          lam ^ (fibGap (Δ - 2 - (s + 1) + 1) - fibGap (Δ - 2 - (s + 2) + 1)) - 1 := by
        rw [lbRadix_eq_pow_sub_one, show Δ - 2 - (s + 1) = Δ - 2 - (s + 2) + 1 from by omega]
      rw [hd]
      calc
        lbCoeffAbs Δ lam (Δ - 2 - s) +
            (lam ^ (fibGap (Δ - 2 - (s + 1) + 1) - fibGap (Δ - 2 - (s + 2) + 1)) - 1) *
              lbCoeffAbs Δ lam (Δ - 2 - (s + 1))
          ≤ lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - (s + 1) + 1)) +
              (lam ^ (fibGap (Δ - 2 - (s + 1) + 1) - fibGap (Δ - 2 - (s + 2) + 1)) - 1) *
                lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - (s + 1) + 1)) := by gcongr
        _ = lam ^ (fibGap (Δ - 2 - (s + 1) + 1) - fibGap (Δ - 2 - (s + 2) + 1)) *
              lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - (s + 1) + 1)) := by
            cases h : lam ^ (fibGap (Δ - 2 - (s + 1) + 1) - fibGap (Δ - 2 - (s + 2) + 1)) with
            | zero =>
              have := Nat.one_le_pow (fibGap (Δ - 2 - (s + 1) + 1) -
                fibGap (Δ - 2 - (s + 2) + 1)) lam (by omega); omega
            | succ u => simp [Nat.succ_mul]; ring
        _ = lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2 - (s + 2) + 1)) := by
            rw [← pow_add]; congr 1; omega

theorem lbCoeffAbs_le {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ} (hm : m ≤ Δ - 2) :
    lbCoeffAbs Δ lam m ≤ lam ^ (fibGap (Δ - 1) - fibGap (m + 1)) := by
  have h := lbCoeffAbs_rev_le hΔ hlam (Δ - 2 - m) (by omega)
  rwa [show Δ - 2 - (Δ - 2 - m) = m from by omega] at h

private theorem two_mul_lam_pow_mul_lbCoeffAbs_ge {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    ∀ t : ℕ, t ≤ Δ - 3 →
      (2 * lam ^ (Δ - 2 - t) - 1) * lam ^ (fibGap (Δ - 1) - fibGap (Δ - 1 - t)) ≤
        2 * lam ^ (Δ - 2 - t) * lbCoeffAbs Δ lam (Δ - 2 - t)
  | 0, _ => by
    rw [Nat.sub_zero, lbCoeffAbs_top, show Δ - 1 - 0 = Δ - 1 from rfl, Nat.sub_self, pow_zero,
      mul_one, mul_one]
    omega
  | 1, ht => by
    rw [show Δ - 2 - 1 = Δ - 3 from by omega, lbCoeffAbs_sub_three Δ lam hΔ,
      show Δ - 1 - 1 = Δ - 2 from by omega]
    exact Nat.mul_le_mul_right _ (by omega)
  | s + 2, ht => by
    have ih1 := two_mul_lam_pow_mul_lbCoeffAbs_ge hΔ hlam (s + 1) (by omega)
    set m := Δ - 2 - (s + 2)
    have hm_pos : 1 ≤ m := by omega
    rw [show Δ - 2 - (s + 1) = m + 1 from by omega,
        show Δ - 1 - (s + 1) = m + 2 from by omega] at ih1
    rw [show Δ - 1 - (s + 2) = m + 1 from by omega]
    have hrec := lbCoeffAbs_rec Δ lam m (by omega)
    have hc_ge : lbRadix lam (m + 1) * lbCoeffAbs Δ lam (m + 1) ≤ lbCoeffAbs Δ lam m := by omega
    set E := fibGap (Δ - 1) - fibGap (m + 2)
    set d := fibGap (m + 2) - fibGap (m + 1)
    have hd_eq : fibGap (Δ - 1) - fibGap (m + 1) = d + E := by
      have h1 : fibGap (m + 2) ≤ fibGap (Δ - 1) := fibGap_mono (by omega)
      have h2 : fibGap (m + 1) ≤ fibGap (m + 2) := fibGap_mono (Nat.le_succ _)
      omega
    have hd_ge : m + 1 ≤ d := by
      change m + 1 ≤ fibGap (m + 2) - fibGap (m + 1)
      rw [fibGap_sub_succ m]
      exact succ_le_fibOffset m
    have hpow_d : lam ^ (m + 1) ≤ lam ^ d := Nat.pow_le_pow_right (by omega) hd_ge
    have hpow_d1 : 1 ≤ lam ^ d := Nat.one_le_pow _ _ (by omega)
    have hpow_m1 : 1 ≤ 2 * lam ^ (m + 1) := by
      have := Nat.one_le_pow (m + 1) lam (by omega); omega
    have hpow_2m : 1 ≤ 2 * lam ^ m := by
      have := Nat.one_le_pow m lam (by omega); omega
    have hmul_step : lam * ((2 * lam ^ m - 1) * lam ^ (d + E)) ≤
        (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) * lam ^ E := by
      have h1 : (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) + 2 * lam ^ (m + 1) + lam ^ d =
          2 * lam ^ (d + (m + 1)) + 1 := by
        zify [hpow_d1, hpow_m1]; rw [pow_add]; ring
      have h2 : lam * (2 * lam ^ m - 1) * lam ^ d + lam ^ (d + 1) =
          2 * lam ^ (d + (m + 1)) := by
        zify [hpow_2m]; rw [pow_add, pow_add, pow_one]; ring
      have h3 : 2 * lam ^ (m + 1) + lam ^ d ≤ lam ^ (d + 1) := by
        have hlam1 : 2 * lam ^ d + lam ^ d ≤ lam ^ (d + 1) := by rw [pow_succ]; nlinarith
        omega
      have h4 : lam * (2 * lam ^ m - 1) * lam ^ d ≤ (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) := by
        omega
      calc
        lam * ((2 * lam ^ m - 1) * lam ^ (d + E))
          = (lam * (2 * lam ^ m - 1) * lam ^ d) * lam ^ E := by rw [pow_add]; ring
        _ ≤ (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) * lam ^ E := Nat.mul_le_mul_right _ h4
    have hmul_rhs : (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) * lam ^ E ≤
        lam * (2 * lam ^ m * lbCoeffAbs Δ lam m) := by
      calc
        (lam ^ d - 1) * (2 * lam ^ (m + 1) - 1) * lam ^ E
          = (lam ^ d - 1) * ((2 * lam ^ (m + 1) - 1) * lam ^ E) := by ring
        _ ≤ (lam ^ d - 1) * (2 * lam ^ (m + 1) * lbCoeffAbs Δ lam (m + 1)) :=
            Nat.mul_le_mul_left _ ih1
        _ = 2 * lam ^ (m + 1) * (lbRadix lam (m + 1) * lbCoeffAbs Δ lam (m + 1)) := by
            rw [lbRadix_eq_pow_sub_one]; ring
        _ ≤ 2 * lam ^ (m + 1) * lbCoeffAbs Δ lam m := Nat.mul_le_mul_left _ hc_ge
        _ = lam * (2 * lam ^ m * lbCoeffAbs Δ lam m) := by rw [pow_succ]; ring
    rw [hd_eq]
    exact Nat.le_of_mul_le_mul_left (hmul_step.trans hmul_rhs) (by omega)

theorem lbCoeffAbs_ge_half {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ} (hm : m ≤ Δ - 2) :
    (lam : ℝ) ^ (fibGap (Δ - 1) - fibGap (m + 1)) / 2 ≤ (lbCoeffAbs Δ lam m : ℝ) := by
  have hnat : lam ^ (fibGap (Δ - 1) - fibGap (m + 1)) ≤ 2 * lbCoeffAbs Δ lam m := by
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hΔ3 : Δ = 3
      · subst hΔ3
        have hc0 := lbCoeffAbs_sub_three 3 lam le_rfl
        rw [show (3 : ℕ) - 3 = 0 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
          show (3 : ℕ) - 2 = 1 from rfl, fibGap_two, fibGap_one, pow_one] at hc0
        rw [show (3 : ℕ) - 1 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl,
          fibGap_two, fibGap_one, pow_one, hc0]
        omega
      · have hrec := lbCoeffAbs_rec Δ lam 0 (by omega)
        have hc_ge : (lam - 1) * lbCoeffAbs Δ lam 1 ≤ lbCoeffAbs Δ lam 0 := by
          rw [hrec, lbRadix_one]; exact Nat.le_add_left _ _
        have ht1 := two_mul_lam_pow_mul_lbCoeffAbs_ge hΔ hlam (Δ - 3) (by omega)
        rw [show Δ - 2 - (Δ - 3) = 1 from by omega, show Δ - 1 - (Δ - 3) = 2 from by omega,
          pow_one] at ht1
        have hquad : lam ^ 2 ≤ (lam - 1) * (2 * lam - 1) := by
          zify [show 1 ≤ lam by omega, show 1 ≤ 2 * lam by omega]; nlinarith
        have hgap_sub : fibGap (Δ - 1) - fibGap 1 = 1 + (fibGap (Δ - 1) - fibGap 2) := by
          have h12 : fibGap 2 - fibGap 1 = 1 := by simp
          have h2_le : fibGap 2 ≤ fibGap (Δ - 1) := fibGap_mono (by omega)
          omega
        have hmul_le : lam * lam ^ (fibGap (Δ - 1) - fibGap 1) ≤
            lam * (2 * lbCoeffAbs Δ lam 0) := by
          calc
            lam * lam ^ (fibGap (Δ - 1) - fibGap 1)
              = lam ^ 2 * lam ^ (fibGap (Δ - 1) - fibGap 2) := by
                rw [hgap_sub, pow_add, pow_one]; ring
            _ ≤ (lam - 1) * (2 * lam - 1) * lam ^ (fibGap (Δ - 1) - fibGap 2) :=
                Nat.mul_le_mul_right _ hquad
            _ = (lam - 1) * ((2 * lam - 1) * lam ^ (fibGap (Δ - 1) - fibGap 2)) := by ring
            _ ≤ (lam - 1) * (2 * lam * lbCoeffAbs Δ lam 1) := Nat.mul_le_mul_left _ ht1
            _ = lam * (2 * ((lam - 1) * lbCoeffAbs Δ lam 1)) := by ring
            _ ≤ lam * (2 * lbCoeffAbs Δ lam 0) := by gcongr
        exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
    · set t := Δ - 2 - m
      have hge := two_mul_lam_pow_mul_lbCoeffAbs_ge hΔ hlam t (by omega)
      rw [show Δ - 2 - t = m from by omega, show Δ - 1 - t = m + 1 from by omega] at hge
      have hpow_m : 1 ≤ lam ^ m := Nat.one_le_pow _ _ (by omega)
      have hmul_le : lam ^ m * lam ^ (fibGap (Δ - 1) - fibGap (m + 1)) ≤
          lam ^ m * (2 * lbCoeffAbs Δ lam m) := by
        calc
          lam ^ m * lam ^ (fibGap (Δ - 1) - fibGap (m + 1))
            ≤ (2 * lam ^ m - 1) * lam ^ (fibGap (Δ - 1) - fibGap (m + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 * lam ^ m * lbCoeffAbs Δ lam m := hge
          _ = lam ^ m * (2 * lbCoeffAbs Δ lam m) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_le hpow_m
  have hreal : ((lam ^ (fibGap (Δ - 1) - fibGap (m + 1)) : ℕ) : ℝ) ≤
      ((2 * lbCoeffAbs Δ lam m : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal; linarith

theorem lbCoeffAbs_pos {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ} (hm : m ≤ Δ - 2) :
    0 < lbCoeffAbs Δ lam m := by
  have h := lbCoeffAbs_ge_half hΔ hlam hm
  have hpow : (0 : ℝ) < (lam : ℝ) ^ (fibGap (Δ - 1) - fibGap (m + 1)) := by positivity
  by_contra hle
  have h0 : lbCoeffAbs Δ lam m = 0 := by omega
  rw [h0] at h; simp only [CharP.cast_eq_zero] at h; linarith

private theorem lbCoeffAbs_succ_le {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ}
    (hm : m + 1 ≤ Δ - 2) : lbCoeffAbs Δ lam (m + 1) ≤ lbCoeffAbs Δ lam m := by
  by_cases htop : m + 1 = Δ - 2
  · rw [htop, show m = Δ - 3 from by omega, lbCoeffAbs_top, lbCoeffAbs_sub_three Δ lam hΔ]
    exact Nat.one_le_pow _ _ (by omega)
  · rw [lbCoeffAbs_rec Δ lam m (by omega)]
    calc
      lbCoeffAbs Δ lam (m + 1) = 1 * lbCoeffAbs Δ lam (m + 1) := (one_mul _).symm
      _ ≤ lbRadix lam (m + 1) * lbCoeffAbs Δ lam (m + 1) :=
          Nat.mul_le_mul_right _ (one_le_lbRadix hlam (m + 1))
      _ ≤ _ := Nat.le_add_left _ _

theorem lbCoeffAbs_anti {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂)
    (h2 : m₂ ≤ Δ - 2) : lbCoeffAbs Δ lam m₂ ≤ lbCoeffAbs Δ lam m₁ := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (lbCoeffAbs_succ_le hΔ hlam h2).trans (ih (by omega) (by omega))

theorem lbRadix_mul_lbCoeffAbs_lt_prev {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Δ - 2) :
    lbRadix lam m * lbCoeffAbs Δ lam m < lbCoeffAbs Δ lam (m - 1) := by
  by_cases htop : m = Δ - 2
  · subst htop
    rw [show Δ - 2 - 1 = Δ - 3 from by omega, lbCoeffAbs_top, lbCoeffAbs_sub_three Δ lam hΔ,
      mul_one, lbRadix_eq_pow_sub_one, show Δ - 2 + 1 = Δ - 1 from by omega]
    have hpow : 1 ≤ lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2)) :=
      Nat.one_le_pow _ _ (by omega)
    omega
  · have hrec := lbCoeffAbs_rec Δ lam (m - 1) (by omega)
    rw [show m - 1 + 1 = m from by omega, show m - 1 + 2 = m + 1 from by omega] at hrec
    have hpos : 0 < lbCoeffAbs Δ lam (m + 1) := lbCoeffAbs_pos hΔ hlam (by omega)
    omega

theorem lbRadix_mul_lbCoeffAbs_le_prev {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Δ - 2) :
    lbRadix lam m * lbCoeffAbs Δ lam m ≤ lbCoeffAbs Δ lam (m - 1) :=
  (lbRadix_mul_lbCoeffAbs_lt_prev hΔ hlam hm1 hm2).le

end Eq1

/-! ### Part 2: Recurrence & Equation (2) — Congruence `p b_m ≡ c_m [ZMOD q]` -/

section Eq2

theorem lbCoeffC_rec {Δ lam : ℕ} (_hΔ : 3 ≤ Δ) {m : ℕ} (hm : m + 4 ≤ Δ) :
    lbCoeffC Δ lam (m + 2) =
      lbCoeffC Δ lam m + (lbRadix lam (m + 1) : ℤ) * lbCoeffC Δ lam (m + 1) := by
  have hrec := lbCoeffAbs_rec Δ lam m hm
  simp only [lbCoeffC_eq]
  have h1 : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by rw [pow_add]; norm_num
  have h2 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
  have hrecz : (lbCoeffAbs Δ lam m : ℤ) = (lbCoeffAbs Δ lam (m + 2) : ℤ) +
      (lbRadix lam (m + 1) : ℤ) * (lbCoeffAbs Δ lam (m + 1) : ℤ) := by exact_mod_cast hrec
  rw [h1, h2, hrecz]; ring

theorem lbParamP_mul_lbBaseB_modEq {Δ : ℕ} (hΔ : 3 ≤ Δ) (lam : ℕ) {m : ℕ} (hm : m ≤ Δ - 2) :
    ((lbParamP Δ lam : ℤ) * (lbBaseB lam m : ℤ)) ≡
      lbCoeffC Δ lam m [ZMOD (lbParamQ Δ lam : ℤ)] := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rw [lbBaseB_zero, lbCoeffC_zero]; simp
    | 1 => rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; rw [lbParamQ_cast]; ring
    | k + 2 =>
      have ih0 := ih k (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      rw [lbBaseB_add_two, lbCoeffC_rec hΔ (by omega)]; push_cast
      have hmul : (lbParamP Δ lam : ℤ) * ((lbBaseB lam k : ℤ) +
          (lbRadix lam (k + 1) : ℤ) * (lbBaseB lam (k + 1) : ℤ)) =
          (lbParamP Δ lam : ℤ) * (lbBaseB lam k : ℤ) +
            (lbRadix lam (k + 1) : ℤ) * ((lbParamP Δ lam : ℤ) * (lbBaseB lam (k + 1) : ℤ)) := by
        ring
      rw [hmul]; exact ih0.add (Int.ModEq.mul_left _ ih1)

theorem lbParamQ_bounds {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    lbParamP Δ lam * lam < lbParamQ Δ lam ∧
      lbParamQ Δ lam ≤ 2 * lbParamP Δ lam * lam ∧
      lbParamQ Δ lam ≤ 2 * lam ^ fibGap (Δ - 1) := by
  have hc1_pos : 0 < lbCoeffAbs Δ lam 1 := lbCoeffAbs_pos hΔ hlam (by omega)
  have hc1_le_c0 : lbCoeffAbs Δ lam 1 ≤ lbParamP Δ lam :=
    lbCoeffAbs_anti hΔ hlam (by omega) (by omega)
  have hc0_le : lbParamP Δ lam ≤ lam ^ (fibGap (Δ - 1) - fibGap 1) :=
    lbCoeffAbs_le hΔ hlam (by omega)
  have hc1_le : lbCoeffAbs Δ lam 1 ≤ lam ^ (fibGap (Δ - 1) - fibGap 2) := by
    by_cases hΔ3 : Δ = 3
    · subst hΔ3
      have hc1 : lbCoeffAbs 3 lam 1 = 1 := by simpa using lbCoeffAbs_top 3 lam
      rw [hc1]; exact Nat.one_le_pow _ _ (by omega)
    · exact lbCoeffAbs_le hΔ hlam (by omega)
  have hc1_le_pow : lbCoeffAbs Δ lam 1 ≤ lam ^ fibGap (Δ - 1) :=
    hc1_le.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hp_mul_le : lbParamP Δ lam * lam ≤ lam ^ fibGap (Δ - 1) := by
    calc lbParamP Δ lam * lam ≤ lam ^ (fibGap (Δ - 1) - 1) * lam := by
          rw [← fibGap_one]; exact Nat.mul_le_mul_right _ hc0_le
      _ = lam ^ fibGap (Δ - 1) := by rw [← pow_succ, Nat.sub_add_cancel (fibGap_pos (by omega))]
  refine ⟨?_, ?_, ?_⟩
  · rw [lbParamQ_eq]; omega
  · have hc1_le_mul : lbCoeffAbs Δ lam 1 ≤ lbParamP Δ lam * lam :=
      hc1_le_c0.trans (Nat.le_mul_of_pos_right _ (by omega))
    calc lbParamQ Δ lam = lbParamP Δ lam * lam + lbCoeffAbs Δ lam 1 := lbParamQ_eq Δ lam
      _ ≤ lbParamP Δ lam * lam + lbParamP Δ lam * lam := Nat.add_le_add_left hc1_le_mul _
      _ = 2 * lbParamP Δ lam * lam := by ring
  · rw [lbParamQ_eq]; omega

theorem lbParamQ_le_pow {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    lbParamQ Δ lam ≤ lam ^ fibGap Δ := by
  have hq := (lbParamQ_bounds hΔ hlam).2.2
  have hsub : fibGap Δ - fibGap (Δ - 1) = fibOffset (Δ - 2) := by
    conv_lhs => rw [show Δ = (Δ - 2) + 2 from by omega]
    rw [show (Δ - 2) + 2 - 1 = (Δ - 2) + 1 from by omega, fibGap_sub_succ]
  have hge2 : 2 ≤ fibGap Δ - fibGap (Δ - 1) := by
    rw [hsub]
    have h1 := fibOffset_mono (show 1 ≤ Δ - 2 by omega)
    rwa [fibOffset_one] at h1
  have hgap_le : fibGap (Δ - 1) ≤ fibGap Δ := fibGap_mono (by omega)
  have hpow2 : 2 ≤ lam ^ (fibGap Δ - fibGap (Δ - 1)) := by
    calc
      2 ≤ 3 ^ 2 := by decide
      _ ≤ lam ^ 2 := Nat.pow_le_pow_left hlam 2
      _ ≤ lam ^ (fibGap Δ - fibGap (Δ - 1)) := Nat.pow_le_pow_right (by omega) hge2
  calc
    lbParamQ Δ lam ≤ 2 * lam ^ fibGap (Δ - 1) := hq
    _ ≤ lam ^ (fibGap Δ - fibGap (Δ - 1)) * lam ^ fibGap (Δ - 1) :=
      Nat.mul_le_mul_right _ hpow2
    _ = lam ^ fibGap Δ := by rw [← pow_add, Nat.sub_add_cancel hgap_le]

theorem lbParamP_le_lbParamQ {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) :
    2 * lbParamP Δ lam ≤ lbParamQ Δ lam := by
  have hq := (lbParamQ_bounds hΔ hlam).1
  have : 2 * lbParamP Δ lam ≤ lbParamP Δ lam * lam := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  omega

end Eq2

/-! ### Part 3: Greedy Base-`(b_0, ..., b_{Δ-2})` Representation -/

section GreedyBase

private def greedyRemStep (lam M a : ℕ) : ℕ → ℕ
  | 0 => a
  | d + 1 => greedyRemStep lam M a d % lbBaseB lam (M - d)

/-- Top-down greedy digit at index `m` in base `(b_0, ..., b_M)` (`0` for `m > M`). -/
def greedyBaseDigits (lam M a m : ℕ) : ℕ :=
  if m ≤ M then greedyRemStep lam M a (M - m) / lbBaseB lam m else 0

private theorem greedyRemStep_le (lam M a d : ℕ) :
    greedyRemStep lam M a d ≤ a := by
  induction d with
  | zero => simp [greedyRemStep]
  | succ k ih => rw [greedyRemStep]; exact (Nat.mod_le _ _).trans ih

private theorem greedyRemStep_succ_lt {lam : ℕ} (hlam : 3 ≤ lam) (M a d : ℕ) :
    greedyRemStep lam M a (d + 1) < lbBaseB lam (M - d) := by
  rw [greedyRemStep]
  exact Nat.mod_lt _ (lbBaseB_pos hlam (M - d))

private theorem sum_greedy_prefix (lam M a : ℕ) :
    ∀ k ≤ M,
      ∑ m ∈ Finset.range (k + 1), lbBaseB lam m * greedyBaseDigits lam M a m =
        greedyRemStep lam M a (M - k)
  | 0, _ => by simp [greedyBaseDigits]
  | k + 1, hk => by
    rw [Finset.sum_range_succ]
    have ih := sum_greedy_prefix lam M a k (by omega)
    have hrem : greedyRemStep lam M a (M - k) =
        greedyRemStep lam M a (M - (k + 1)) % lbBaseB lam (k + 1) := by
      rw [show M - k = (M - (k + 1)) + 1 from by omega, greedyRemStep,
        show M - (M - (k + 1)) = k + 1 from by omega]
    have hdig : greedyBaseDigits lam M a (k + 1) =
        greedyRemStep lam M a (M - (k + 1)) / lbBaseB lam (k + 1) := by
      simp [greedyBaseDigits, hk]
    rw [ih, hrem, hdig, Nat.add_comm, Nat.div_add_mod]

theorem sum_lbBaseB_mul_greedyBaseDigits {lam : ℕ} (_hlam : 3 ≤ lam) (M a : ℕ) :
    ∑ m ∈ Finset.range (M + 1), lbBaseB lam m * greedyBaseDigits lam M a m = a := by
  rw [sum_greedy_prefix lam M a M le_rfl, Nat.sub_self, greedyRemStep]

private theorem lt_lbBaseB_of_lt_pow {lam a δ m : ℕ} (hlam : 3 ≤ lam)
    (hm : δ - 1 ≤ m) (ha : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    a < lbBaseB lam m := by
  have hpow_le : (lam : ℝ) ^ fibGap (δ - 1) ≤ (lam : ℝ) ^ fibGap m := by
    gcongr
    · exact_mod_cast (show 1 ≤ lam by omega)
    · exact fibGap_mono hm
  have hbm := lbBaseB_ge_half hlam m
  have hpos : (0 : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) := by positivity
  have hreal : (a : ℝ) < (lbBaseB lam m : ℝ) := by linarith
  exact_mod_cast hreal

theorem greedyBaseDigits_eq_zero_of_lt {lam : ℕ} (hlam : 3 ≤ lam) {M a δ : ℕ} (_hδ : 2 ≤ δ)
    (_hδM : δ - 2 ≤ M) (ha : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    ∀ m, δ - 1 ≤ m → greedyBaseDigits lam M a m = 0 := by
  intro m hm
  unfold greedyBaseDigits
  split_ifs with hmM
  · exact Nat.div_eq_of_lt ((greedyRemStep_le lam M a (M - m)).trans_lt
      (lt_lbBaseB_of_lt_pow hlam hm ha))
  · rfl

private theorem greedyRemStep_eq_of_lt {lam : ℕ} (hlam : 3 ≤ lam) {M a δ : ℕ} (hδ : 2 ≤ δ)
    (hδM : δ - 2 ≤ M) (ha : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    ∀ d : ℕ, d ≤ M - (δ - 2) → greedyRemStep lam M a d = a
  | 0, _ => rfl
  | d + 1, hd => by
    rw [greedyRemStep, greedyRemStep_eq_of_lt hlam hδ hδM ha d (by omega)]
    exact Nat.mod_eq_of_lt (lt_lbBaseB_of_lt_pow hlam (by omega) ha)

theorem greedyBaseDigits_top {lam : ℕ} (hlam : 3 ≤ lam) {M a δ : ℕ} (hδ : 2 ≤ δ)
    (hδM : δ - 2 ≤ M) (ha : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    greedyBaseDigits lam M a (δ - 2) = a / lbBaseB lam (δ - 2) ∧
      2 * greedyBaseDigits lam M a (δ - 2) ≤ lbRadix lam (δ - 2) := by
  have hrem := greedyRemStep_eq_of_lt hlam hδ hδM ha (M - (δ - 2)) le_rfl
  have hdig : greedyBaseDigits lam M a (δ - 2) = a / lbBaseB lam (δ - 2) := by
    simp [greedyBaseDigits, hδM, hrem]
  refine ⟨hdig, ?_⟩
  rw [hdig]
  have ha8 : 8 * a < lam ^ fibGap (δ - 1) := by
    have : ((8 * a : ℕ) : ℝ) < ((lam ^ fibGap (δ - 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hbm := lbBaseB_ge_half hlam (δ - 2)
  have hbm_nat : lam ^ fibGap (δ - 2) ≤ 2 * lbBaseB lam (δ - 2) := by
    have : ((lam ^ fibGap (δ - 2) : ℕ) : ℝ) ≤ ((2 * lbBaseB lam (δ - 2) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hexp : fibGap (δ - 1) = (fibGap (δ - 1) - fibGap (δ - 2)) + fibGap (δ - 2) :=
    (Nat.sub_add_cancel (fibGap_mono (by omega))).symm
  set q := a / lbBaseB lam (δ - 2)
  have hlt : 2 * (4 * q * lbBaseB lam (δ - 2)) <
      2 * (lam ^ (fibGap (δ - 1) - fibGap (δ - 2)) * lbBaseB lam (δ - 2)) := by
    calc 2 * (4 * q * lbBaseB lam (δ - 2)) = 8 * (q * lbBaseB lam (δ - 2)) := by ring
      _ ≤ 8 * a := Nat.mul_le_mul_left 8 (Nat.div_mul_le_self _ _)
      _ < lam ^ fibGap (δ - 1) := ha8
      _ = lam ^ (fibGap (δ - 1) - fibGap (δ - 2)) * lam ^ fibGap (δ - 2) := by
          conv_lhs => rw [hexp, pow_add]
      _ ≤ lam ^ (fibGap (δ - 1) - fibGap (δ - 2)) * (2 * lbBaseB lam (δ - 2)) :=
          Nat.mul_le_mul_left _ hbm_nat
      _ = 2 * (lam ^ (fibGap (δ - 1) - fibGap (δ - 2)) * lbBaseB lam (δ - 2)) := by ring
  have hq4 : 4 * q < lam ^ (fibGap (δ - 1) - fibGap (δ - 2)) :=
    (Nat.mul_lt_mul_right (lbBaseB_pos hlam (δ - 2))).mp (Nat.lt_of_mul_lt_mul_left hlt)
  rw [lbRadix_eq_pow_sub_one, show δ - 2 + 1 = δ - 1 from by omega]; omega

private theorem lbBaseB_mono_succ {lam : ℕ} (hlam : 3 ≤ lam) :
    ∀ m : ℕ, lbBaseB lam m ≤ lbBaseB lam (m + 1)
  | 0 => by rw [lbBaseB_zero, lbBaseB_one]; omega
  | k + 1 => by
    rw [lbBaseB_add_two]
    exact ((one_mul _).symm.le.trans (Nat.mul_le_mul_right _
      (one_le_lbRadix hlam (k + 1)))).trans (Nat.le_add_left _ _)

theorem greedyBaseDigits_le_lbRadix {lam : ℕ} (hlam : 3 ≤ lam) {M a m : ℕ} (hm : m < M) :
    greedyBaseDigits lam M a m ≤ lbRadix lam m := by
  have hdig : greedyBaseDigits lam M a m = greedyRemStep lam M a (M - m) / lbBaseB lam m := by
    unfold greedyBaseDigits
    exact ite_eq_left_iff.mpr fun h => absurd hm.le h
  rw [hdig]
  have hlt_rem : greedyRemStep lam M a (M - m) < lbBaseB lam (m + 1) := by
    rw [show M - m = (M - (m + 1)) + 1 from by omega]
    simpa [show M - (M - (m + 1)) = m + 1 from by omega] using
      greedyRemStep_succ_lt hlam M a (M - (m + 1))
  have hlt_mul : lbBaseB lam (m + 1) ≤ (lbRadix lam m + 1) * lbBaseB lam m := by
    cases m with
    | zero => rw [lbBaseB_zero, lbBaseB_one, lbRadix_zero, mul_one]; omega
    | succ k => rw [lbBaseB_add_two]; have := lbBaseB_mono_succ hlam k; linarith
  have hdiv : greedyRemStep lam M a (M - m) / lbBaseB lam m < lbRadix lam m + 1 :=
    (Nat.div_lt_iff_lt_mul (lbBaseB_pos hlam m)).mpr (hlt_rem.trans_le hlt_mul)
  omega

end GreedyBase

/-! ### Part 4: Claims 8, 9, and 10 -/

section Claims8910

private theorem lbRadix_mul_lbCoeffAbs_eq {Δ lam m : ℕ} (hΔ : 3 ≤ Δ) (_hlam : 3 ≤ lam)
    (_hm1 : 1 ≤ m) (hm2 : m ≤ Δ - 2) :
    (lbRadix lam m : ℤ) * (lbCoeffAbs Δ lam m : ℤ) =
      (lbCoeffAbs Δ lam (m - 1) : ℤ) -
        (if m = Δ - 2 then 1 else (lbCoeffAbs Δ lam (m + 1) : ℤ)) := by
  by_cases htop : m = Δ - 2
  · simp only [htop, ↓reduceIte, lbCoeffAbs_top, show Δ - 2 - 1 = Δ - 3 from by omega,
      lbCoeffAbs_sub_three Δ lam hΔ, lbRadix_eq_pow_sub_one,
      show Δ - 2 + 1 = Δ - 1 from by omega]
    have hpow : 1 ≤ lam ^ (fibGap (Δ - 1) - fibGap (Δ - 2)) :=
      Nat.one_le_pow _ _ (by omega)
    zify [hpow]; ring
  · simp only [htop, ↓reduceIte]
    have hrec := lbCoeffAbs_rec Δ lam (m - 1) (by omega)
    rw [show m - 1 + 1 = m from by omega, show m - 1 + 2 = m + 1 from by omega] at hrec
    have hrecz : (lbCoeffAbs Δ lam (m - 1) : ℤ) =
        (lbCoeffAbs Δ lam (m + 1) : ℤ) + (lbRadix lam m : ℤ) * (lbCoeffAbs Δ lam m : ℤ) := by
      exact_mod_cast hrec
    linarith

private theorem altSum_Icc_le_even {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (y : ℕ → ℕ)
    {a : ℕ} (ha : 1 ≤ a) :
    ∀ k : ℕ, a + 2 * k ≤ Δ - 2 →
      (∀ m ∈ Finset.Icc a (a + 2 * k), y m ≤ lbRadix lam m) →
        ∑ m ∈ Finset.Icc a (a + 2 * k),
          (-1 : ℤ) ^ (m - a) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) ≤
          (lbCoeffAbs Δ lam (a - 1) : ℤ) -
            (if a + 2 * k = Δ - 2 then 1 else (lbCoeffAbs Δ lam (a + 2 * k + 1) : ℤ))
  | 0, hle, hy => by
    simp only [mul_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul]
    have hya : (y a : ℤ) ≤ (lbRadix lam a : ℤ) :=
      Int.ofNat_le.mpr (hy a (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
    calc (lbCoeffAbs Δ lam a : ℤ) * (y a : ℤ)
        ≤ (lbCoeffAbs Δ lam a : ℤ) * (lbRadix lam a : ℤ) := by gcongr
      _ = (lbRadix lam a : ℤ) * (lbCoeffAbs Δ lam a : ℤ) := mul_comm _ _
      _ = _ := lbRadix_mul_lbCoeffAbs_eq hΔ hlam ha hle
  | k + 1, hle, hy => by
    have ih := altSum_Icc_le_even hΔ hlam y ha k (by omega) fun m hm => by
      rw [Finset.mem_Icc] at hm; exact hy m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
    have hne_mid : a + 2 * k ≠ Δ - 2 := by omega
    simp only [hne_mid, ↓reduceIte] at ih
    have hs1 : Finset.Icc a (a + 2 * (k + 1)) =
        insert (a + 2 * k + 2) (Finset.Icc a (a + 2 * k + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs2 : Finset.Icc a (a + 2 * k + 1) =
        insert (a + 2 * k + 1) (Finset.Icc a (a + 2 * k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs1, Finset.sum_insert (by simp [Finset.mem_Icc]),
      hs2, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have hp1 : (-1 : ℤ) ^ (a + 2 * k + 1 - a) = -1 := by
      rw [show a + 2 * k + 1 - a = 2 * k + 1 from by omega, pow_add, pow_mul]; norm_num
    have hp2 : (-1 : ℤ) ^ (a + 2 * k + 2 - a) = 1 := by
      rw [show a + 2 * k + 2 - a = 2 * (k + 1) from by omega, pow_mul]; norm_num
    rw [hp1, hp2, one_mul]
    have hy_last : (y (a + 2 * k + 2) : ℤ) ≤ (lbRadix lam (a + 2 * k + 2) : ℤ) :=
      Int.ofNat_le.mpr (hy _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hrec_last :=
      lbRadix_mul_lbCoeffAbs_eq hΔ hlam (m := a + 2 * k + 2) (by omega) (by omega)
    rw [show a + 2 * k + 2 - 1 = a + 2 * k + 1 from by omega,
        show a + 2 * k + 2 + 1 = a + 2 * (k + 1) + 1 from by omega,
        show a + 2 * k + 2 = a + 2 * (k + 1) from by omega] at hrec_last
    have hterm_last : (lbCoeffAbs Δ lam (a + 2 * k + 2) : ℤ) * (y (a + 2 * k + 2) : ℤ) ≤
        (lbCoeffAbs Δ lam (a + 2 * k + 1) : ℤ) -
          (if a + 2 * (k + 1) = Δ - 2 then 1
           else (lbCoeffAbs Δ lam (a + 2 * (k + 1) + 1) : ℤ)) := by
      calc (lbCoeffAbs Δ lam (a + 2 * k + 2) : ℤ) * (y (a + 2 * k + 2) : ℤ)
          ≤ (lbCoeffAbs Δ lam (a + 2 * k + 2) : ℤ) * (lbRadix lam (a + 2 * k + 2) : ℤ) := by
            gcongr
        _ = (lbRadix lam (a + 2 * k + 2) : ℤ) * (lbCoeffAbs Δ lam (a + 2 * k + 2) : ℤ) :=
            mul_comm _ _
        _ = _ := hrec_last
    have hmid_nn : 0 ≤ (lbCoeffAbs Δ lam (a + 2 * k + 1) : ℤ) *
        (y (a + 2 * k + 1) : ℤ) := by positivity
    linarith

private theorem altSum_Icc_le_oddLen {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (y : ℕ → ℕ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ Δ - 2)
    (hy : ∀ m ∈ Finset.Icc a b, y m ≤ lbRadix lam m) :
    (b - a) % 2 = 1 →
      ∑ m ∈ Finset.Icc a b, (-1 : ℤ) ^ (m - a) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) ≤
        (lbCoeffAbs Δ lam (a - 1) : ℤ) - (lbCoeffAbs Δ lam b : ℤ) := by
  intro hpar
  rcases Nat.lt_or_ge b a with hba | hab'
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, show b = a - 1 from by omega, sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k + 1 := ⟨(b - a - 1) / 2, by omega⟩
    have hs : Finset.Icc a (a + 2 * k + 1) = insert (a + 2 * k + 1) (Finset.Icc a (a + 2 * k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have hp : (-1 : ℤ) ^ (a + 2 * k + 1 - a) = -1 := by
      rw [show a + 2 * k + 1 - a = 2 * k + 1 from by omega, pow_add, pow_mul]; norm_num
    rw [hp]
    have hle := altSum_Icc_le_even hΔ hlam y ha k (by omega) fun m hm => by
      rw [Finset.mem_Icc] at hm; exact hy m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
    rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)] at hle
    have hlast_nn : 0 ≤ (lbCoeffAbs Δ lam (a + 2 * k + 1) : ℤ) *
        (y (a + 2 * k + 1) : ℤ) := by positivity
    linarith

private theorem altSum_Icc_le_sub_one {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (y : ℕ → ℕ)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b ≤ Δ - 2)
    (hy : ∀ m ∈ Finset.Icc a b, y m ≤ lbRadix lam m) :
    ∑ m ∈ Finset.Icc a b, (-1 : ℤ) ^ (m - a) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) ≤
      (lbCoeffAbs Δ lam (a - 1) : ℤ) - 1 := by
  rcases Nat.lt_or_ge b a with hba | hab'
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have := lbCoeffAbs_pos hΔ hlam (show a - 1 ≤ Δ - 2 by omega); omega
  · rcases Nat.even_or_odd (b - a) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hbk : b = a + 2 * k := by omega
      subst hbk
      have hle := altSum_Icc_le_even hΔ hlam y ha k hb hy
      by_cases htop : a + 2 * k = Δ - 2
      · rw [ite_eq_left_iff.mpr fun h => absurd htop h] at hle; exact hle
      · rw [ite_eq_right_iff.mpr fun h => absurd h htop] at hle
        have := lbCoeffAbs_pos hΔ hlam (show a + 2 * k + 1 ≤ Δ - 2 by omega); omega
    · have hle := altSum_Icc_le_oddLen hΔ hlam y ha hab hb hy (by omega)
      have := lbCoeffAbs_pos hΔ hlam hb; omega

theorem claim8_abs_sum_lt {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (y : ℕ → ℕ)
    (hy : ∀ m ≤ Δ - 2, y m ≤ lbRadix lam m) :
    |∑ m ∈ Finset.range (Δ - 1), lbCoeffC Δ lam m * (y m : ℤ)| <
      (lbParamQ Δ lam : ℤ) - (lbParamP Δ lam : ℤ) := by
  have hrange : Finset.range (Δ - 1) = insert 0 (Finset.Icc 1 (Δ - 2)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : lbCoeffC Δ lam 0 * (y 0 : ℤ) = (lbParamP Δ lam : ℤ) * (y 0 : ℤ) := by
    rw [lbCoeffC_zero]
  have htail_eq : ∑ m ∈ Finset.Icc 1 (Δ - 2), lbCoeffC Δ lam m * (y m : ℤ) =
      - ∑ m ∈ Finset.Icc 1 (Δ - 2),
          (-1 : ℤ) ^ (m - 1) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm; rw [lbCoeffC_eq]
    have hpow : (-1 : ℤ) ^ m = -((-1 : ℤ) ^ (m - 1)) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]; rw [pow_succ']
      ring
    rw [hpow]; ring
  rw [h0, htail_eq]
  have hy_tail : ∀ m ∈ Finset.Icc 1 (Δ - 2), y m ≤ lbRadix lam m := fun m hm =>
    hy m (Finset.mem_Icc.mp hm).2
  have htail_ub := altSum_Icc_le_sub_one hΔ hlam y (a := 1) (b := Δ - 2) le_rfl (by omega)
    le_rfl hy_tail
  have h0_eq : lbCoeffAbs Δ lam (1 - 1) = lbParamP Δ lam := rfl
  rw [h0_eq] at htail_ub
  have htail_lb : -((lbCoeffAbs Δ lam 1 : ℤ) - 1) ≤
      ∑ m ∈ Finset.Icc 1 (Δ - 2),
        (-1 : ℤ) ^ (m - 1) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) := by
    by_cases hΔ3 : Δ = 3
    · subst hΔ3
      simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton, pow_zero, one_mul]
      have hy1 : (y 1 : ℤ) ≤ (lbRadix lam 1 : ℤ) := Int.ofNat_le.mpr (hy 1 (by omega))
      have hc1 : lbCoeffAbs 3 lam 1 = 1 := by simpa using lbCoeffAbs_top 3 lam
      rw [hc1]; omega
    · have hsplit : Finset.Icc 1 (Δ - 2) = insert 1 (Finset.Icc 2 (Δ - 2)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hterm1 : (0 : ℤ) ≤ (-1 : ℤ) ^ (1 - 1) * (lbCoeffAbs Δ lam 1 : ℤ) * (y 1 : ℤ) := by
        positivity
      have htail2 : ∑ m ∈ Finset.Icc 2 (Δ - 2),
          (-1 : ℤ) ^ (m - 1) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) =
          - ∑ m ∈ Finset.Icc 2 (Δ - 2),
            (-1 : ℤ) ^ (m - 2) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hpow : (-1 : ℤ) ^ (m - 1) = -((-1 : ℤ) ^ (m - 2)) := by
          rw [show m - 1 = (m - 2) + 1 from by omega, pow_succ']; ring
        rw [hpow]; ring
      have h2_ub := altSum_Icc_le_sub_one hΔ hlam y (a := 2) (b := Δ - 2) (by omega)
        (by omega) le_rfl (fun m hm => hy m (Finset.mem_Icc.mp hm).2)
      rw [htail2]; linarith
  have hy0_ub : (y 0 : ℤ) ≤ (lbRadix lam 0 : ℤ) := Int.ofNat_le.mpr (hy 0 (by omega))
  have hr0 : (lbRadix lam 0 : ℤ) = (lam : ℤ) - 1 := by
    rw [lbRadix_zero]; zify [show 1 ≤ lam by omega]
  have hpq : (lbParamQ Δ lam : ℤ) =
      (lbParamP Δ lam : ℤ) * (lam : ℤ) + (lbCoeffAbs Δ lam 1 : ℤ) := by
    rw [lbParamQ_eq]; push_cast; ring
  have hp_le_q : 2 * (lbParamP Δ lam : ℤ) ≤ (lbParamQ Δ lam : ℤ) := by
    exact_mod_cast lbParamP_le_lbParamQ hΔ hlam
  have hpy0 : (lbParamP Δ lam : ℤ) * (y 0 : ℤ) ≤
      (lbParamP Δ lam : ℤ) * (lam : ℤ) - (lbParamP Δ lam : ℤ) := by
    have hmul_sub : (lbParamP Δ lam : ℤ) * ((lam : ℤ) - 1) =
        (lbParamP Δ lam : ℤ) * (lam : ℤ) - (lbParamP Δ lam : ℤ) := by ring
    rw [← hmul_sub]; gcongr; rw [← hr0]; exact hy0_ub
  have hp0_nonneg : (0 : ℤ) ≤ (lbParamP Δ lam : ℤ) * (y 0 : ℤ) := by positivity
  rw [abs_lt]; omega

theorem claim9_abs_sum_ge {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) (y : ℕ → ℕ) {e f : ℕ}
    (hef : e ≤ f) (hf : f ≤ Δ - 2) (hye : 1 ≤ y e)
    (hy : ∀ m, e < m → m < f → y m ≤ lbRadix lam m) :
    (if _h : f = 0 then (lbCoeffAbs Δ lam 0 * y 0 : ℤ)
     else min ((lbCoeffAbs Δ lam f * y f : ℤ))
       ((lbCoeffAbs Δ lam (f - 1) : ℤ) - (lbCoeffAbs Δ lam f * y f : ℤ))) ≤
      |∑ m ∈ Finset.Icc e f, lbCoeffC Δ lam m * (y m : ℤ)| := by
  rcases Nat.eq_or_lt_of_le hef with heq | hlt
  · subst heq
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have habs : |lbCoeffC Δ lam e * (y e : ℤ)| = (lbCoeffAbs Δ lam e : ℤ) * (y e : ℤ) := by
      rw [abs_mul, Int.abs_natCast]
      have : |lbCoeffC Δ lam e| = (lbCoeffAbs Δ lam e : ℤ) := by
        rw [lbCoeffC_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.abs_natCast]
      rw [this]
    rw [habs]; split_ifs with he0
    · subst he0; simp
    · exact min_le_left _ _
  · have hf_ne : f ≠ 0 := by omega
    simp only [hf_ne, ↓reduceDIte]
    set T : ℤ := ∑ m ∈ Finset.Icc e f,
      (-1 : ℤ) ^ (m - e) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ)
    have hsum_abs : |∑ m ∈ Finset.Icc e f, lbCoeffC Δ lam m * (y m : ℤ)| = |T| := by
      have hmul : ∑ m ∈ Finset.Icc e f, lbCoeffC Δ lam m * (y m : ℤ) = (-1 : ℤ) ^ e * T := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm; rw [lbCoeffC_eq]
        calc (-1 : ℤ) ^ m * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ)
            = (-1 : ℤ) ^ (e + (m - e)) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) := by
              rw [Nat.add_sub_of_le hm.1]
          _ = (-1 : ℤ) ^ e * ((-1 : ℤ) ^ (m - e) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ)) := by
              rw [pow_add]; ring
      rw [hmul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hsum_abs]
    have hse : Finset.Icc e f = insert e (Finset.Icc (e + 1) f) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsf : Finset.Icc (e + 1) f = insert f (Finset.Icc (e + 1) (f - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hT_eq : T = (lbCoeffAbs Δ lam e : ℤ) * (y e : ℤ) -
        ∑ m ∈ Finset.Icc (e + 1) (f - 1),
          (-1 : ℤ) ^ (m - (e + 1)) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) +
        (-1 : ℤ) ^ (f - e) * (lbCoeffAbs Δ lam f : ℤ) * (y f : ℤ) := by
      dsimp only [T]
      rw [hse, Finset.sum_insert (by simp [Finset.mem_Icc]),
        hsf, Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]
      have hmid : ∑ m ∈ Finset.Icc (e + 1) (f - 1),
          (-1 : ℤ) ^ (m - e) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) =
          - ∑ m ∈ Finset.Icc (e + 1) (f - 1),
            (-1 : ℤ) ^ (m - (e + 1)) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hpow : (-1 : ℤ) ^ (m - e) = -((-1 : ℤ) ^ (m - (e + 1))) := by
          rw [show m - e = (m - (e + 1)) + 1 from by omega, pow_succ']; ring
        rw [hpow]; ring
      rw [Nat.sub_self, pow_zero, one_mul, hmid]; ring
    have hy_mid : ∀ m ∈ Finset.Icc (e + 1) (f - 1), y m ≤ lbRadix lam m := fun m hm => by
      rw [Finset.mem_Icc] at hm; exact hy m (by omega) (by omega)
    have hce_le : (lbCoeffAbs Δ lam e : ℤ) ≤ (lbCoeffAbs Δ lam e : ℤ) * (y e : ℤ) :=
      calc (lbCoeffAbs Δ lam e : ℤ) = (lbCoeffAbs Δ lam e : ℤ) * 1 := (mul_one _).symm
        _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_left _ hye)
    rcases Nat.even_or_odd (f - e) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hfe_eq : f - 1 = (e + 1) + 2 * (k - 1) := by omega
      have hmid_ub : ∑ m ∈ Finset.Icc (e + 1) (f - 1),
          (-1 : ℤ) ^ (m - (e + 1)) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) ≤
          (lbCoeffAbs Δ lam e : ℤ) - (lbCoeffAbs Δ lam f : ℤ) := by
        rw [hfe_eq]
        have h := altSum_Icc_le_even hΔ hlam y (a := e + 1) (by omega) (k - 1) (by omega) (by
          simpa [← hfe_eq] using hy_mid)
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 (by omega)] at h
        rwa [show e + 1 - 1 = e from by omega,
          show e + 1 + 2 * (k - 1) + 1 = f from by omega] at h
      have hp_f : (-1 : ℤ) ^ (f - e) = 1 := by
        rw [show f - e = 2 * k from by omega, pow_mul]; norm_num
      have hT_lb : (lbCoeffAbs Δ lam f : ℤ) * (y f : ℤ) ≤ T := by
        rw [hT_eq, hp_f, one_mul]
        have : (0 : ℤ) ≤ (lbCoeffAbs Δ lam f : ℤ) := by positivity
        linarith
      exact (min_le_left _ _).trans (hT_lb.trans (le_abs_self T))
    · have hmid_ub : ∑ m ∈ Finset.Icc (e + 1) (f - 1),
          (-1 : ℤ) ^ (m - (e + 1)) * (lbCoeffAbs Δ lam m : ℤ) * (y m : ℤ) ≤
          (lbCoeffAbs Δ lam e : ℤ) - (lbCoeffAbs Δ lam (f - 1) : ℤ) := by
        rcases Nat.eq_or_lt_of_le (show e + 1 ≤ f by omega) with he1 | he1
        · subst he1; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; simp
        · have h := altSum_Icc_le_oddLen hΔ hlam y (a := e + 1) (b := f - 1) (by omega)
            (by omega) (by omega) hy_mid (by omega)
          rwa [show e + 1 - 1 = e from by omega] at h
      have hp_f : (-1 : ℤ) ^ (f - e) = -1 := by
        rw [show f - e = 2 * k + 1 from by omega, pow_add, pow_mul]; norm_num
      have hT_lb : (lbCoeffAbs Δ lam (f - 1) : ℤ) - (lbCoeffAbs Δ lam f : ℤ) * (y f : ℤ) ≤ T := by
        rw [hT_eq, hp_f]; linarith
      exact (min_le_right _ _).trans (hT_lb.trans (le_abs_self T))

theorem claim10_min_ge {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {δ a f : ℕ} (hδ : 2 ≤ δ)
    (hδΔ : δ ≤ Δ) (y : ℕ → ℕ)
    (_ha_eq : a = ∑ m ∈ Finset.range (δ - 1), lbBaseB lam m * y m)
    (hy_top : y (δ - 2) = a / lbBaseB lam (δ - 2))
    (hy_half : 2 * y (δ - 2) ≤ lbRadix lam (δ - 2))
    (hy_le : ∀ m ≤ δ - 2, y m ≤ lbRadix lam m)
    (hf_le : f ≤ δ - 2) (hyf : 1 ≤ y f) (hf_max : ∀ m, f < m → m ≤ δ - 2 → y m = 0) :
    ((lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ))) ≤
      (if _h : f = 0 then ((lbCoeffAbs Δ lam 0 * y 0 : ℕ) : ℝ)
       else min ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ)
         ((lbCoeffAbs Δ lam (f - 1) : ℝ) - ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ))) := by
  have hb_pos : (0 : ℝ) < (lbBaseB lam (δ - 2) : ℝ) := by
    exact_mod_cast lbBaseB_pos hlam (δ - 2)
  rcases Nat.eq_or_lt_of_le hf_le with rfl | hf_lt
  · by_cases hf0 : δ - 2 = 0
    · have hδ2 : δ = 2 := by omega
      subst hδ2
      simp only [Nat.sub_self, ↓reduceDIte, lbBaseB_zero, Nat.div_one] at hy_top ⊢
      rw [← hy_top]; push_cast
      have hnn : (0 : ℝ) ≤ (lbCoeffAbs Δ lam 0 : ℝ) * (y 0 : ℝ) := by positivity
      linarith
    · have hf_pos : 1 ≤ δ - 2 := by omega
      simp only [hf0, ↓reduceDIte]
      have ha_lt : a < (y (δ - 2) + 1) * lbBaseB lam (δ - 2) := by
        rw [hy_top, mul_comm]; exact Nat.lt_mul_div_succ a (lbBaseB_pos hlam (δ - 2))
      have ha_div : (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤ (y (δ - 2) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hreal : (a : ℝ) ≤ (2 * (y (δ - 2) : ℝ) * (lbBaseB lam (δ - 2) : ℝ)) := by
          exact_mod_cast ha_lt.le.trans (Nat.mul_le_mul_right _ (by omega))
        linarith
      have hleft : (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤
          ((lbCoeffAbs Δ lam (δ - 2) * y (δ - 2) : ℕ) : ℝ) := by
        rw [mul_div_assoc]; push_cast
        exact mul_le_mul_of_nonneg_left ha_div (by positivity)
      have h2_le : 2 * (lbCoeffAbs Δ lam (δ - 2) * y (δ - 2)) ≤ lbCoeffAbs Δ lam (δ - 2 - 1) := by
        calc 2 * (lbCoeffAbs Δ lam (δ - 2) * y (δ - 2))
            = lbCoeffAbs Δ lam (δ - 2) * (2 * y (δ - 2)) := by ring
          _ ≤ lbRadix lam (δ - 2) * lbCoeffAbs Δ lam (δ - 2) := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ hy_half
          _ ≤ _ := lbRadix_mul_lbCoeffAbs_le_prev hΔ hlam hf_pos (by omega)
      have hright : ((lbCoeffAbs Δ lam (δ - 2) * y (δ - 2) : ℕ) : ℝ) ≤
          (lbCoeffAbs Δ lam (δ - 2 - 1) : ℝ) - ((lbCoeffAbs Δ lam (δ - 2) * y (δ -
            2) : ℕ) : ℝ) := by
        have hreal : ((2 * (lbCoeffAbs Δ lam (δ - 2) * y (δ - 2)) : ℕ) : ℝ) ≤
            (lbCoeffAbs Δ lam (δ - 2 - 1) : ℝ) := by exact_mod_cast h2_le
        push_cast at hreal ⊢; linarith
      exact le_min hleft (hleft.trans hright)
  · have hy_top0 : y (δ - 2) = 0 := hf_max (δ - 2) hf_lt le_rfl
    have ha_real : (a : ℝ) < (lbBaseB lam (δ - 2) : ℝ) := by
      exact_mod_cast (Nat.div_eq_zero_iff_lt (lbBaseB_pos hlam (δ -
        2))).mp (by rw [← hy_top, hy_top0])
    have hlhs : (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤
        (lbCoeffAbs Δ lam (δ - 2) : ℝ) / 2 := by
      have : (0 : ℝ) ≤ (lbCoeffAbs Δ lam (δ - 2) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hanti : (lbCoeffAbs Δ lam (δ - 2) : ℝ) ≤ (lbCoeffAbs Δ lam f : ℝ) :=
      by exact_mod_cast lbCoeffAbs_anti hΔ hlam hf_le (by omega)
    have hbranch1 : (lbCoeffAbs Δ lam (δ - 2) : ℝ) / 2 ≤ ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ) := by
      push_cast
      have h1 : (lbCoeffAbs Δ lam (δ - 2) : ℝ) / 2 ≤ (lbCoeffAbs Δ lam f : ℝ) := by
        have : (0 : ℝ) ≤ (lbCoeffAbs Δ lam (δ - 2) : ℝ) := by positivity
        linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hyf))
    split_ifs with hf0
    · subst hf0; exact hlhs.trans hbranch1
    · have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf0
      have hrec := lbCoeffAbs_rec Δ lam (f - 1) (by omega)
      rw [show f - 1 + 1 = f from by omega, show f - 1 + 2 = f + 1 from by omega] at hrec
      have hmul : lbCoeffAbs Δ lam f * y f ≤ lbRadix lam f * lbCoeffAbs Δ lam f := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (hy_le f hf_le)
      have hanti2 := lbCoeffAbs_anti hΔ hlam (show f + 1 ≤ δ - 2 by omega) (by omega)
      have hnat : lbCoeffAbs Δ lam (δ - 2) + lbCoeffAbs Δ lam f * y f ≤
          lbCoeffAbs Δ lam (f - 1) := (Nat.add_le_add hanti2 hmul).trans_eq hrec.symm
      have hbranch2 : (lbCoeffAbs Δ lam (δ - 2) : ℝ) / 2 ≤
          (lbCoeffAbs Δ lam (f - 1) : ℝ) - ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ) := by
        have hreal : (lbCoeffAbs Δ lam (δ - 2) : ℝ) + ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ) ≤
            (lbCoeffAbs Δ lam (f - 1) : ℝ) := by exact_mod_cast hnat
        linarith
      exact hlhs.trans (le_min hbranch1 hbranch2)

end Claims8910

/-! ### Part 5: Equation (3) and Subset Imbalance Bounds for Lemma 7 -/

section Imbalance

private theorem distToInt_le_abs_sub (x : ℝ) (n : ℤ) :
    distToInt x ≤ |x - (n : ℝ)| := by
  rw [distToInt_eq]
  by_cases hn : n = round x
  · subst hn; exact le_rfl
  · have h1 : (1 : ℝ) ≤ |(n : ℝ) - (round x : ℝ)| := by
      have hne : n - round x ≠ 0 := sub_ne_zero.mpr hn
      have hnat : 1 ≤ (n - round x).natAbs := Int.natAbs_pos.mpr hne
      have hreal : (1 : ℝ) ≤ ((n - round x).natAbs : ℝ) := by exact_mod_cast hnat
      rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub] at hreal
    have htri : |(n : ℝ) - (round x : ℝ)| ≤ |x - (n : ℝ)| + |x - (round x : ℝ)| := by
      rw [show (n : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (n : ℝ)) from by ring]
      calc
        |(x - (round x : ℝ)) - (x - (n : ℝ))|
          ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := abs_sub _ _
        _ = |x - (n : ℝ)| + |x - (round x : ℝ)| := add_comm _ _
    have hround := abs_sub_round x
    linarith

private theorem min_modEq_le_abs_sub {S q a_p n : ℤ} (_hq : 0 < q) (_hS : |S| < q)
    (hmod : a_p ≡ S [ZMOD q]) :
    min |S| (q - |S|) ≤ |a_p - n * q| := by
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨t, ht⟩
  have heq : a_p - n * q = S - (t + n) * q := by linarith
  rw [heq]
  set k := t + n
  rcases lt_trichotomy k 0 with hk_neg | hk0 | hk_pos
  · have hk1 : 1 ≤ -k := by omega
    have h1 : q ≤ (-k) * q := by nlinarith
    have h2 : q - |S| ≤ S - k * q := by have hS_le : -|S| ≤ S := neg_abs_le S; linarith
    exact (min_le_right _ _).trans (h2.trans (le_abs_self _))
  · rw [hk0, zero_mul, sub_zero]; exact min_le_left _ _
  · have hk1 : 1 ≤ k := by omega
    have h1 : q ≤ k * q := by nlinarith
    have h2 : q - |S| ≤ -(S - k * q) := by have hS_le : S ≤ |S| := le_abs_self S; linarith
    exact (min_le_right _ _).trans (h2.trans (neg_le_abs _))

private theorem modEq_sum_range {n : ℕ} {q : ℤ} (f g : ℕ → ℤ)
    (h : ∀ m ∈ Finset.range n, f m ≡ g m [ZMOD q]) :
    ∑ m ∈ Finset.range n, f m ≡ ∑ m ∈ Finset.range n, g m [ZMOD q] := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih (fun m hm => h m (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hm))))).add (h k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

theorem diophantine_dist_bound {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {δ a : ℕ}
    (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ) (ha_pos : 1 ≤ a)
    (ha : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    (a : ℝ) / (8 * (lam : ℝ) ^ (fibGap δ - 1)) ≤
      distToInt ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) := by
  set M := Δ - 2
  set y := greedyBaseDigits lam M a
  have hδM : δ - 2 ≤ M := by omega
  have hy_sum_full : ∑ m ∈ Finset.range (M + 1), lbBaseB lam m * y m = a :=
    sum_lbBaseB_mul_greedyBaseDigits hlam M a
  have hy_zero : ∀ m, δ - 1 ≤ m → y m = 0 :=
    greedyBaseDigits_eq_zero_of_lt hlam hδ hδM ha
  have hy_top : y (δ - 2) = a / lbBaseB lam (δ - 2) ∧ 2 * y (δ - 2) ≤ lbRadix lam (δ - 2) :=
    greedyBaseDigits_top hlam hδ hδM ha
  have hy_le_M : ∀ m ≤ M, y m ≤ lbRadix lam m := by
    intro m hm
    rcases Nat.lt_or_ge m M with hlt | hge
    · exact greedyBaseDigits_le_lbRadix hlam hlt
    · have hm_eq : m = M := by omega
      subst hm_eq
      by_cases hδΔ_eq : δ = Δ
      · subst hδΔ_eq
        have htop_le : y (δ - 2) ≤ lbRadix lam (δ - 2) := by omega
        simpa [M] using htop_le
      · rw [hy_zero M (by omega)]
        exact Nat.zero_le _
  have hy_le_δ : ∀ m ≤ δ - 2, y m ≤ lbRadix lam m := fun m hm => hy_le_M m (by omega)
  have hsum_δ : a = ∑ m ∈ Finset.range (δ - 1), lbBaseB lam m * y m := by
    rw [← hy_sum_full]
    have heq := Finset.sum_range_add (fun m => lbBaseB lam m * y m) (δ - 1) (M + 1 - (δ - 1))
    rw [Nat.add_sub_cancel' (by omega)] at heq
    have hzero : ∑ x ∈ Finset.range (M + 1 - (δ - 1)),
        lbBaseB lam (δ - 1 + x) * y (δ - 1 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hy_zero (δ - 1 + x) (Nat.le_add_right _ _), mul_zero]
    rw [heq, hzero, add_zero]
  set posIdx := (Finset.range (δ - 1)).filter (fun m => 1 ≤ y m)
  have hpos_ne : posIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ m ∈ Finset.range (δ - 1), y m = 0 := fun m hm => by
      by_contra hne
      have hmem : m ∈ posIdx := Finset.mem_filter.mpr ⟨hm, by omega⟩
      rw [hemp] at hmem; simp at hmem
    have ha0 : a = 0 := by
      rw [hsum_δ]; exact Finset.sum_eq_zero fun m hm => by rw [hall0 m hm, mul_zero]
    omega
  set e := posIdx.min' hpos_ne
  set f := posIdx.max' hpos_ne
  have he_mem : e ∈ posIdx := Finset.min'_mem posIdx hpos_ne
  have hf_mem : f ∈ posIdx := Finset.max'_mem posIdx hpos_ne
  rw [Finset.mem_filter, Finset.mem_range] at he_mem hf_mem
  have hef : e ≤ f := Finset.min'_le posIdx f (Finset.max'_mem posIdx hpos_ne)
  have hf_max : ∀ m, f < m → m ≤ δ - 2 → y m = 0 := fun m hm1 hm2 => by
    by_contra hne
    exact absurd (Finset.le_max' posIdx m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩)) (by omega)
  have he_min : ∀ m, m < e → y m = 0 := fun m hm => by
    by_contra hne
    exact absurd (Finset.min'_le posIdx m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩)) (by omega)
  set S : ℤ := ∑ m ∈ Finset.range (Δ - 1), lbCoeffC Δ lam m * (y m : ℤ)
  have hS_Icc : S = ∑ m ∈ Finset.Icc e f, lbCoeffC Δ lam m * (y m : ℤ) := by
    dsimp only [S]
    have hsub : Finset.Icc e f ⊆ Finset.range (Δ - 1) := fun m hm => by
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    intro m hm hnot
    rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
    rcases lt_or_ge m e with h1 | h1
    · simp [he_min m h1]
    · rcases le_or_gt m (δ - 2) with h2 | h2
      · simp [hf_max m (by omega) h2]
      · simp [hy_zero m (by omega)]
  have hS_lt : |S| < (lbParamQ Δ lam : ℤ) - (lbParamP Δ lam : ℤ) :=
    claim8_abs_sum_lt hΔ hlam y hy_le_M
  have hq_pos_nat : 0 < lbParamQ Δ lam := by
    have := (lbParamQ_bounds hΔ hlam).1
    have := lbCoeffAbs_pos hΔ hlam (show 0 ≤ Δ - 2 by omega); nlinarith
  have hq_pos : (0 : ℝ) < (lbParamQ Δ lam : ℝ) := by exact_mod_cast hq_pos_nat
  have hS_lt_q : |S| < (lbParamQ Δ lam : ℤ) := by omega
  have hmod : (a : ℤ) * (lbParamP Δ lam : ℤ) ≡ S [ZMOD (lbParamQ Δ lam : ℤ)] := by
    have ha_eq : (a : ℤ) * (lbParamP Δ lam : ℤ) =
        ∑ m ∈ Finset.range (Δ - 1),
          ((lbParamP Δ lam : ℤ) * (lbBaseB lam m : ℤ)) * (y m : ℤ) := by
      have hy_full : a = ∑ m ∈ Finset.range (Δ - 1), lbBaseB lam m * y m := by
        rw [show Δ - 1 = M + 1 from by omega]; exact hy_sum_full.symm
      conv_lhs => rw [hy_full]
      push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [ha_eq]
    exact modEq_sum_range _ _ fun m hm =>
      (lbParamP_mul_lbBaseB_modEq hΔ lam (by have := Finset.mem_range.mp hm; omega)).mul_right _
  have hmin_le := min_modEq_le_abs_sub (n := round ((a : ℝ) * (lbParamP Δ lam : ℝ) /
    (lbParamQ Δ lam : ℝ))) (by exact_mod_cast hq_pos_nat) hS_lt_q hmod
  have hdist_eq : distToInt ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) =
      (|(((a : ℤ) * (lbParamP Δ lam : ℤ) -
        round ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) *
          (lbParamQ Δ lam : ℤ) : ℤ))| : ℝ) / (lbParamQ Δ lam : ℝ) := by
    rw [distToInt_eq]
    have heq : (a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ) -
        (round ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) : ℝ) =
        (((a : ℤ) * (lbParamP Δ lam : ℤ) -
          round ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) *
            (lbParamQ Δ lam : ℤ) : ℤ) : ℝ) / (lbParamQ Δ lam : ℝ) := by
      push_cast; field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos]
  have hmin_real : min (|S| : ℝ) ((lbParamQ Δ lam : ℝ) - (|S| : ℝ)) / (lbParamQ Δ lam : ℝ) ≤
      distToInt ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) := by
    rw [hdist_eq]; gcongr
    have hreal : ((min |S| ((lbParamQ Δ lam : ℤ) - |S|) : ℤ) : ℝ) ≤
        ((|(a : ℤ) * (lbParamP Δ lam : ℤ) -
          round ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) *
            (lbParamQ Δ lam : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hmin_le
    simpa only [Int.cast_min, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hreal
  have h9 := claim9_abs_sum_ge hΔ hlam y hef (by omega) he_mem.2
    (fun m hm1 hm2 => hy_le_M m (by omega))
  have h10 := claim10_min_ge hΔ hlam hδ hδΔ y hsum_δ hy_top.1 hy_top.2 hy_le_δ
    (by omega) hf_mem.2 hf_max
  have hS_lb : (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤
      (|S| : ℝ) := by
    rw [← hS_Icc] at h9
    have h9_real : (if _h : f = 0 then ((lbCoeffAbs Δ lam 0 * y 0 : ℕ) : ℝ)
        else min ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ)
          ((lbCoeffAbs Δ lam (f - 1) : ℝ) - ((lbCoeffAbs Δ lam f * y f : ℕ) : ℝ))) ≤
        (|S| : ℝ) := by
      split_ifs at h9 ⊢ with hf0
      · exact_mod_cast h9
      · have h9' : ((min ((lbCoeffAbs Δ lam f * y f : ℤ))
            ((lbCoeffAbs Δ lam (f - 1) : ℤ) - (lbCoeffAbs Δ lam f * y f : ℤ)) : ℤ) : ℝ) ≤
            ((|S| : ℤ) : ℝ) := by exact_mod_cast h9
        simpa only [Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
          Int.cast_abs] using h9'
    exact h10.trans h9_real
  have hqS_lb : (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤
      (lbParamQ Δ lam : ℝ) - (|S| : ℝ) := by
    by_cases hδ2 : δ = 2
    · subst hδ2
      have hf0 : f = 0 := by omega
      have he0 : e = 0 := by omega
      have hS_val : |S| = (lbParamP Δ lam : ℤ) * (y 0 : ℤ) := by
        rw [hS_Icc, he0, hf0, Finset.Icc_self, Finset.sum_singleton, lbCoeffC_zero,
          abs_of_nonneg (by positivity)]
      have hq_gt : (lbParamP Δ lam : ℤ) * ((lam : ℤ) - 1) < (lbParamQ Δ lam : ℤ) := by
        have h1 : (lbParamP Δ lam : ℤ) * (lam : ℤ) < (lbParamQ Δ lam : ℤ) :=
          by exact_mod_cast (lbParamQ_bounds hΔ hlam).1
        have hp_pos : (0 : ℤ) < (lbParamP Δ lam : ℤ) :=
          by exact_mod_cast lbCoeffAbs_pos hΔ hlam (by omega)
        nlinarith
      have hy0_2 : 2 * (y 0 : ℤ) ≤ (lam : ℤ) - 1 := by
        have h2 : 2 * y 0 ≤ lbRadix lam 0 := by simpa using hy_top.2
        rw [lbRadix_zero] at h2
        have h2z : (2 * (y 0 : ℤ)) ≤ ((lam - 1 : ℕ) : ℤ) := by exact_mod_cast h2
        zify [show 1 ≤ lam by omega] at h2z; exact h2z
      have hle_diff : ((|S| : ℤ) : ℝ) ≤ (((lbParamQ Δ lam : ℤ) - |S| : ℤ) : ℝ) := by
        exact_mod_cast (show |S| ≤ (lbParamQ Δ lam : ℤ) - |S| by rw [hS_val]; nlinarith)
      push_cast at hle_diff; exact hS_lb.trans hle_diff
    · have hδ3 : 3 ≤ δ := by omega
      have ha_div_le : (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ)) ≤ (lbRadix lam (δ - 2) : ℝ) := by
        have hb_pos : (0 : ℝ) < (lbBaseB lam (δ - 2) : ℝ) := by
          exact_mod_cast lbBaseB_pos hlam (δ - 2)
        by_cases hy0 : y (δ - 2) = 0
        · have ha_lt_b : (a : ℝ) < (lbBaseB lam (δ - 2) : ℝ) := by
            exact_mod_cast (Nat.div_eq_zero_iff_lt (lbBaseB_pos hlam (δ - 2))).mp
              (by rw [← hy_top.1, hy0])
          have hr_ge : (1 : ℝ) ≤ (lbRadix lam (δ - 2) : ℝ) := by
            exact_mod_cast one_le_lbRadix hlam (δ - 2)
          rw [div_le_iff₀ (by positivity)]; nlinarith
        · have ha_lt_mul : a < (y (δ - 2) + 1) * lbBaseB lam (δ - 2) := by
            rw [hy_top.1, mul_comm]; exact Nat.lt_mul_div_succ a (lbBaseB_pos hlam (δ - 2))
          have hreal : (a : ℝ) ≤ (lbRadix lam (δ - 2) : ℝ) * (lbBaseB lam (δ - 2) : ℝ) := by
            exact_mod_cast ha_lt_mul.le.trans (Nat.mul_le_mul_right _ (by omega))
          rw [div_le_iff₀ (by positivity)]
          have hr_nn : (0 : ℝ) ≤ (lbRadix lam (δ - 2) : ℝ) := by positivity
          nlinarith
      have hrad_le_p : lbRadix lam (δ - 2) * lbCoeffAbs Δ lam (δ - 2) ≤ lbParamP Δ lam :=
        (lbRadix_mul_lbCoeffAbs_le_prev hΔ hlam (by omega) (by omega)).trans
          (lbCoeffAbs_anti hΔ hlam (Nat.zero_le _) (by omega))
      have hrad_le_p_real :
          (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (lbRadix lam (δ - 2) : ℝ) ≤ (lbParamP Δ lam : ℝ) := by
        have : ((lbRadix lam (δ - 2) * lbCoeffAbs Δ lam (δ - 2) : ℕ) : ℝ) ≤
            (lbParamP Δ lam : ℝ) := by exact_mod_cast hrad_le_p
        push_cast at this; linarith
      have hc_nn : (0 : ℝ) ≤ (lbCoeffAbs Δ lam (δ - 2) : ℝ) := by positivity
      have hp_lt_diff : (lbParamP Δ lam : ℝ) ≤ (lbParamQ Δ lam : ℝ) - (|S| : ℝ) := by
        have hlt : ((|S| : ℤ) : ℝ) < (((lbParamQ Δ lam : ℤ) - (lbParamP Δ lam : ℤ) : ℤ) : ℝ) :=
          by exact_mod_cast hS_lt
        push_cast at hlt; linarith
      calc
        (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ))
          = (lbCoeffAbs Δ lam (δ - 2) : ℝ) * ((a : ℝ) / (2 * (lbBaseB lam (δ - 2) : ℝ))) := by ring
        _ ≤ (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (lbRadix lam (δ - 2) : ℝ) :=
            mul_le_mul_of_nonneg_left ha_div_le hc_nn
        _ ≤ (lbParamP Δ lam : ℝ) := hrad_le_p_real
        _ ≤ (lbParamQ Δ lam : ℝ) - (|S| : ℝ) := hp_lt_diff
  have hmin_ge : (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) /
      (2 * (lbBaseB lam (δ - 2) : ℝ) * (lbParamQ Δ lam : ℝ)) ≤
      min (|S| : ℝ) ((lbParamQ Δ lam : ℝ) - (|S| : ℝ)) / (lbParamQ Δ lam : ℝ) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right (le_min hS_lb hqS_lb) hq_pos.le
  have hc_lb := lbCoeffAbs_ge_half hΔ hlam (m := δ - 2) (by omega)
  rw [show δ - 2 + 1 = δ - 1 from by omega] at hc_lb
  have hb_ub : (lbBaseB lam (δ - 2) : ℝ) ≤ (lam : ℝ) ^ fibGap (δ - 2) := by
    exact_mod_cast lbBaseB_le hlam (δ - 2)
  have hq_ub : (lbParamQ Δ lam : ℝ) ≤ 2 * (lam : ℝ) ^ fibGap (Δ - 1) := by
    exact_mod_cast (lbParamQ_bounds hΔ hlam).2.2
  have hgap_add : fibGap δ - 1 = fibGap (δ - 1) + fibGap (δ - 2) := by
    conv_lhs => rw [show δ = (δ - 2) + 2 from by omega, fibGap_add_two]
    rw [show (δ - 2) + 1 = δ - 1 from by omega]; omega
  have hgap_le : fibGap (δ - 1) ≤ fibGap (Δ - 1) := fibGap_mono (by omega)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
  have hdenom_pos : (0 : ℝ) < 2 * (lbBaseB lam (δ - 2) : ℝ) * (lbParamQ Δ lam : ℝ) := by
    have : (0 : ℝ) < (lbBaseB lam (δ - 2) : ℝ) := by exact_mod_cast lbBaseB_pos hlam (δ - 2)
    positivity
  have hpow_split : (lam : ℝ) ^ fibGap (Δ - 1) =
      (lam : ℝ) ^ (fibGap (Δ - 1) - fibGap (δ - 1)) * (lam : ℝ) ^ fibGap (δ - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hgap_le]
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by positivity
  have hprod : 2 * (lbBaseB lam (δ - 2) : ℝ) * (lbParamQ Δ lam : ℝ) ≤
      4 * (lam : ℝ) ^ fibGap (δ - 2) * (lam : ℝ) ^ fibGap (Δ - 1) := by
    have hb_nn : (0 : ℝ) ≤ (lbBaseB lam (δ - 2) : ℝ) := by positivity
    calc
      2 * (lbBaseB lam (δ - 2) : ℝ) * (lbParamQ Δ lam : ℝ)
        ≤ 2 * (lam : ℝ) ^ fibGap (δ - 2) * (2 * (lam : ℝ) ^ fibGap (Δ - 1)) := by gcongr
      _ = 4 * (lam : ℝ) ^ fibGap (δ - 2) * (lam : ℝ) ^ fibGap (Δ - 1) := by ring
  have hstep1 : (a : ℝ) / (8 * (lam : ℝ) ^ (fibGap δ - 1)) =
      ((lam : ℝ) ^ (fibGap (Δ - 1) - fibGap (δ - 1)) / 2) * (a : ℝ) /
        (4 * (lam : ℝ) ^ fibGap (δ - 2) * (lam : ℝ) ^ fibGap (Δ - 1)) := by
    rw [hgap_add, pow_add, hpow_split]
    have h1 : (lam : ℝ) ^ (fibGap (Δ - 1) - fibGap (δ - 1)) ≠ 0 := by positivity
    have h2 : (lam : ℝ) ^ fibGap (δ - 1) ≠ 0 := by positivity
    have h3 : (lam : ℝ) ^ fibGap (δ - 2) ≠ 0 := by positivity
    field_simp [h1, h2, h3]; ring
  have hfinal_denom :
      (a : ℝ) / (8 * (lam : ℝ) ^ (fibGap δ - 1)) ≤
        (lbCoeffAbs Δ lam (δ - 2) : ℝ) * (a : ℝ) /
          (2 * (lbBaseB lam (δ - 2) : ℝ) * (lbParamQ Δ lam : ℝ)) := by
    rw [hstep1]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_lb ha_nn) hdenom_pos hprod
  exact hfinal_denom.trans (hmin_ge.trans hmin_real)

private theorem natAbs_sum_two_values {d : ℕ} {w : Fin d → ℤ} {S : Finset (Fin d)}
    {k q p : ℕ} (hq_pos : (0 : ℝ) < (q : ℝ)) (hk_div : q * (k / q) = k)
    (hp_le_q : p ≤ q)
    (hw : ∀ i, w i = (k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ) ∨ w i = -(k : ℤ))
    (hk0 : k ≠ 0) :
    let a := (S.filter (fun i => 0 ≤ w i)).card
    a ≤ S.card ∧
      ((∑ i ∈ S, w i).natAbs : ℝ) =
        (k : ℝ) * |(a : ℝ) * (p : ℝ) / (q : ℝ) - ((2 * (a : ℤ) - (S.card : ℤ) : ℤ) : ℝ)| := by
  have hk_divz : (q : ℤ) * ((k / q : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hk_div
  have hpos_val : 0 ≤ (k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ) := by
    have : (p : ℤ) ≤ (q : ℤ) := by exact_mod_cast hp_le_q
    nlinarith
  set Spos := S.filter (fun i => 0 ≤ w i)
  set a := Spos.card
  set s := S.card
  have ha_le : a ≤ s := Finset.card_filter_le S _
  have hsum_eq : ∑ i ∈ S, w i =
      (a : ℤ) * ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)) + ((s - a : ℕ) : ℤ) * (-(k : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 ≤ w i)]
    have h1 : ∑ i ∈ Spos, w i = ∑ _i ∈ Spos, ((k : ℤ) - (p : ℤ) * ((k / q : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun i hi => by
        rcases hw i with hwi | hwi
        · exact hwi
        · exact absurd (hwi ▸ (Finset.mem_filter.mp hi).2) (by omega)
    have h2 : ∑ i ∈ S.filter (fun i => ¬ 0 ≤ w i), w i =
        ∑ _i ∈ S.filter (fun i => ¬ 0 ≤ w i), (-(k : ℤ)) :=
      Finset.sum_congr rfl fun i hi => by
        rcases hw i with hwi | hwi
        · exact absurd (hwi ▸ hpos_val) (Finset.mem_filter.mp hi).2
        · exact hwi
    have hcard_not : (S.filter (fun i => ¬ 0 ≤ w i)).card = s - a := by
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun i => 0 ≤ w i)
      dsimp only [a, s, Spos] at *; omega
    rw [h1, h2, Finset.sum_const, Finset.sum_const, hcard_not]; simp [a]
  have hdiv_real : ((k / q : ℕ) : ℝ) = (k : ℝ) / (q : ℝ) := by
    have : (q : ℝ) * ((k / q : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_div
    field_simp [hq_pos.ne']; linarith
  refine ⟨ha_le, ?_⟩
  have hcast : ((∑ i ∈ S, w i).natAbs : ℝ) = |((∑ i ∈ S, w i : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hcast, hsum_eq]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
    Nat.cast_sub ha_le]
  rw [hdiv_real]
  have heq : (a : ℝ) * ((k : ℝ) - (p : ℝ) * ((k : ℝ) / (q : ℝ))) + ((s : ℝ) - (a : ℝ)) * -(k : ℝ) =
      -(k : ℝ) * ((a : ℝ) * (p : ℝ) / (q : ℝ) - (2 * (a : ℝ) - (s : ℝ))) := by ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl

theorem lbWord_subset_imbalance {Δ lam : ℕ} (hΔ : 3 ≤ Δ) (hlam : 3 ≤ lam) {k δ d : ℕ}
    (hk : lbParamQ Δ lam ∣ k) (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ) {w : Fin d → ℤ}
    (hw : ∀ i, w i = (k : ℤ) - (lbParamP Δ lam : ℤ) * ((k / lbParamQ Δ lam : ℕ) : ℤ) ∨
      w i = -(k : ℤ))
    {S : Finset (Fin d)} (hS : (S.card : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8) :
    (S.card : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ - 1)) ≤
      ((∑ i ∈ S, w i).natAbs : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hS0 : S.card = 0
  · simp [hS0]
  have hq_pos_nat : 0 < lbParamQ Δ lam := by
    have := (lbParamQ_bounds hΔ hlam).1
    have := lbCoeffAbs_pos hΔ hlam (show 0 ≤ Δ - 2 by omega); nlinarith
  have hq_pos : (0 : ℝ) < (lbParamQ Δ lam : ℝ) := by exact_mod_cast hq_pos_nat
  have hp_le_q : lbParamP Δ lam ≤ lbParamQ Δ lam := by
    have := lbParamP_le_lbParamQ hΔ hlam; omega
  obtain ⟨ha_le, habs_eq⟩ := natAbs_sum_two_values hq_pos (Nat.mul_div_cancel' hk) hp_le_q hw hk0
  set a := (S.filter (fun i => 0 ≤ w i)).card
  set s := S.card
  rw [habs_eq]
  rcases le_or_gt (2 * a) s with hsmall | hlarge
  · have hpos_diff : 0 ≤ (s : ℝ) - 2 * (a : ℝ) := by
      have : ((2 * a : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsmall
      push_cast at this; linarith
    have hpq_le : (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ) ≤ 1 / 2 := by
      have : ((2 * lbParamP Δ lam : ℕ) : ℝ) ≤ (lbParamQ Δ lam : ℝ) :=
        by exact_mod_cast lbParamP_le_lbParamQ hΔ hlam
      push_cast at this; rw [div_le_div_iff₀ hq_pos (by positivity)]; linarith
    have hpq_ge : 1 / (2 * (lam : ℝ)) ≤ (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ) := by
      have hq2r : (lbParamQ Δ lam : ℝ) ≤ 2 * (lbParamP Δ lam : ℝ) * (lam : ℝ) :=
        by exact_mod_cast (lbParamQ_bounds hΔ hlam).2.1
      have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
      rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
    have hinner : (s : ℝ) / (4 * (lam : ℝ)) ≤
        |(a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ) -
          ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ)| := by
      have hval : (a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ) -
          ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ) =
          ((s : ℝ) - 2 * (a : ℝ)) +
            (a : ℝ) * ((lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) := by push_cast; ring
      rw [hval, abs_of_nonneg (by positivity)]
      have hlin : (s : ℝ) * ((lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) / 2 ≤
          ((s : ℝ) - 2 * (a : ℝ)) +
            (a : ℝ) * ((lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) := by nlinarith
      calc
        (s : ℝ) / (4 * (lam : ℝ)) = (s : ℝ) * (1 / (2 * (lam : ℝ))) / 2 := by ring
        _ ≤ (s : ℝ) * ((lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) / 2 := by gcongr
        _ ≤ _ := hlin
    have hgap1 : 1 ≤ fibGap δ - 1 := by
      have := fibGap_mono hδ; rw [fibGap_two] at this; omega
    have hlam_pow : (lam : ℝ) ≤ (lam : ℝ) ^ (fibGap δ - 1) := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ lam by omega)) hgap1
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
    have hs_div : (s : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ - 1)) ≤ (s : ℝ) / (4 * (lam : ℝ)) := by
      gcongr; nlinarith
    calc
      (s : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ - 1))
        = (k : ℝ) * ((s : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ - 1))) := by ring
      _ ≤ (k : ℝ) * ((s : ℝ) / (4 * (lam : ℝ))) := mul_le_mul_of_nonneg_left hs_div (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
  · have ha_pos : 1 ≤ a := by omega
    have ha_lt : (a : ℝ) < (lam : ℝ) ^ fibGap (δ - 1) / 8 :=
      (by exact_mod_cast ha_le : (a : ℝ) ≤ (s : ℝ)).trans_lt hS
    have hdioph := diophantine_dist_bound hΔ hlam hδ hδΔ ha_pos ha_lt
    have hdist_le := distToInt_le_abs_sub
      ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) (2 * (a : ℤ) - (s : ℤ))
    have hs_lt_2a : (s : ℝ) / 2 ≤ (a : ℝ) := by
      have : (s : ℝ) < 2 * (a : ℝ) := by exact_mod_cast hlarge
      linarith
    calc
      (s : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap δ - 1))
        = (k : ℝ) * (((s : ℝ) / 2) / (8 * (lam : ℝ) ^ (fibGap δ - 1))) := by ring
      _ ≤ (k : ℝ) * ((a : ℝ) / (8 * (lam : ℝ) ^ (fibGap δ - 1))) := by gcongr
      _ ≤ (k : ℝ) * distToInt ((a : ℝ) * (lbParamP Δ lam : ℝ) / (lbParamQ Δ lam : ℝ)) :=
        mul_le_mul_of_nonneg_left hdioph (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdist_le (by positivity)

theorem lbWord_subset_imbalance_two {lam : ℕ} (hlam : 3 ≤ lam) {k d : ℕ} (hk : lam ∣ k)
    {w : Fin d → ℤ} (hw : ∀ i, w i = (k : ℤ) - ((k / lam : ℕ) : ℤ) ∨ w i = -(k : ℤ))
    {S : Finset (Fin d)} (hS : (S.card : ℝ) < (lam : ℝ) / 8) :
    (S.card : ℝ) * (k : ℝ) / (16 * (lam : ℝ) ^ (fibGap 2 - 1)) ≤
      ((∑ i ∈ S, w i).natAbs : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hS0 : S.card = 0
  · simp [hS0]
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (show 0 < lam by omega)
  have hw' : ∀ i, w i = (k : ℤ) - (1 : ℕ) * ((k / lam : ℕ) : ℤ) ∨ w i = -(k : ℤ) := by
    simpa only [Nat.cast_one, one_mul] using hw
  obtain ⟨ha_le, habs_eq⟩ := natAbs_sum_two_values hlam_pos (Nat.mul_div_cancel' hk)
    (by omega) hw' hk0
  set a := (S.filter (fun i => 0 ≤ w i)).card
  set s := S.card
  rw [habs_eq, fibGap_two, show 2 - 1 = 1 from rfl, pow_one]
  simp only [Nat.cast_one, mul_one]
  rcases le_or_gt (2 * a) s with hsmall | hlarge
  · have hpos_diff : 0 ≤ (s : ℝ) - 2 * (a : ℝ) := by
      have : ((2 * a : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsmall
      push_cast at this; linarith
    have hlam_ge : (3 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hval : (a : ℝ) / (lam : ℝ) - ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ) =
        ((s : ℝ) - 2 * (a : ℝ)) + (a : ℝ) / (lam : ℝ) := by push_cast; ring
    have hinner : (s : ℝ) / (16 * (lam : ℝ)) ≤
        |(a : ℝ) / (lam : ℝ) - ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ)| := by
      rw [hval, abs_of_nonneg (by positivity)]
      have hdiv_le : ((s : ℝ) - 2 * (a : ℝ)) / (2 * (lam : ℝ)) ≤ (s : ℝ) - 2 * (a : ℝ) :=
        div_le_self hpos_diff (by linarith)
      have hsplit : (s : ℝ) / (2 * (lam : ℝ)) =
          ((s : ℝ) - 2 * (a : ℝ)) / (2 * (lam : ℝ)) + (a : ℝ) / (lam : ℝ) := by ring
      have h1 : (s : ℝ) / (2 * (lam : ℝ)) ≤ ((s : ℝ) - 2 * (a : ℝ)) + (a : ℝ) / (lam : ℝ) := by
        linarith
      exact (by gcongr; norm_num : (s : ℝ) / (16 * (lam : ℝ)) ≤ (s : ℝ) / (2 * (lam : ℝ))).trans h1
    calc
      (s : ℝ) * (k : ℝ) / (16 * (lam : ℝ)) = (k : ℝ) * ((s : ℝ) / (16 * (lam : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
  · have h2a_real : (1 : ℝ) ≤ ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ 2 * (a : ℤ) - (s : ℤ) by omega)
    have ha_lt : (a : ℝ) < (lam : ℝ) / 8 :=
      (by exact_mod_cast ha_le : (a : ℝ) ≤ (s : ℝ)).trans_lt hS
    have hal_lt : (a : ℝ) / (lam : ℝ) < 1 / 8 := by rw [div_lt_iff₀ hlam_pos]; linarith
    have hinner_ge : 7 / 8 ≤ |(a : ℝ) / (lam : ℝ) - ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ)| := by
      have hneg : (a : ℝ) / (lam : ℝ) - ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ) ≤ -(7 / 8) := by
        linarith
      exact (by linarith : 7 / 8 ≤ -((a : ℝ) / (lam : ℝ) -
        ((2 * (a : ℤ) - (s : ℤ) : ℤ) : ℝ))).trans (neg_le_abs _)
    have hs_bound : (s : ℝ) / (16 * (lam : ℝ)) ≤ 7 / 8 := by
      have : (s : ℝ) < (lam : ℝ) / 8 := hS
      rw [div_le_iff₀ (by positivity)]; linarith
    calc
      (s : ℝ) * (k : ℝ) / (16 * (lam : ℝ)) = (k : ℝ) * ((s : ℝ) / (16 * (lam : ℝ))) := by ring
      _ ≤ (k : ℝ) * (7 / 8) := mul_le_mul_of_nonneg_left hs_bound (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner_ge (by positivity)

end Imbalance

end Papers.lipics_mfcs_2022_18
