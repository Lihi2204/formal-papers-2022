module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.IndefiniteThetaDecomp

import Papers.arxiv_2210_02280.IndefiniteModularHolo
import Papers.arxiv_2210_02280.ThetaCuspFourier

/-!
# Modular Transformations of $G^{(i)}$ and $g_k^{(i)}$ (Section 9.3, Lemma 9.1 and Prop. 9.3)

This module formalizes the first half of Section 9.3 of Minoru Wakimoto, *Mock theta functions and
indefinite modular forms II* (`arXiv:2210.02280v1`):

- **Lemma 9.1** (`\label{m1:lemma:2022-924a}`, Eqs. `\label{m1:eqn:2022-924a1}`):
  `lemma_9_1_part1_i1`, `lemma_9_1_part1_i2`,
  `lemma_9_1_part2_i1`, `lemma_9_1_part2_i2`.
- **Proposition 9.3** (`\label{m1:prop:2022-924a}`, with repaired $p'$ index on $g_0$ in
  `1(i)`): `prop_9_3_part1_i`, `prop_9_3_part1_ii`, `prop_9_3_part1_iii`, `prop_9_3_part2_i`,
  `prop_9_3_part2_ii`, `prop_9_3_part2_iii`.

## Formalization Notes

Proposition 9.3(1)(i) (`main.tex` line 4819) prints $g_0^{(1)[m,p]\,\ast}(\tau)$ instead of
$g_0^{(1)[m,p']\,\ast}(\tau)$ inside the sum over $p'$; see `Papers/arxiv_2210_02280/Errata2.lean`.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sqrt_two_div_eq_two_div_sqrt_two_mul {m : ℕ} (hm : 0 < m) :
    2 / (Real.sqrt (2 * m) : ℂ) = (Real.sqrt (2 / m) : ℂ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR : 2 / Real.sqrt (2 * m) = Real.sqrt (2 / m) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hm0.ne']
  exact_mod_cast hR

private lemma thetaMinus_zero_half_add_one_tau (τ z : ℂ) :
    thetaMinus 0 (1 / 2) (τ + 1) z = thetaPlus 0 (1 / 2) τ z := by
  rw [thetaMinus_def, thetaPlus_def]
  refine tsum_congr fun n ↦ ?_
  have hexp : (-1 : ℂ) ^ n = cexp (2 * π * I * n * (1 / 2 : ℂ)) := by
    rw [show (2 : ℂ) * π * I * n * (1 / 2 : ℂ) = n * (π * I) by ring, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
  rw [thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def, mul_comm ((-1 : ℂ) ^ n), hexp,
    ← Complex.exp_add]
  refine cexp_eq_cexp_of_add_int ((n ^ 2 + n) / 2) ?_
  have heven : (n ^ 2 + n : ℤ) = 2 * ((n ^ 2 + n) / 2) := by
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
    rw [show n ^ 2 + n = n * (n + 1) by ring, hk]
    omega
  have hC : ((n : ℂ) ^ 2 + n) = 2 * (((((n ^ 2 + n) / 2) : ℤ) : ℂ)) := by
    exact_mod_cast heven
  push_cast
  linear_combination π * I * hC

/-- **Lemma 9.1, part 1 (`i = 1`)** (`\label{m1:lemma:2022-924a}`, Eq. `\label{m1:eqn:2022-924a1}`):
$S$-transformation of $G^{(1)[m,p]\,\ast}$ expanded in the theta basis. -/
theorem lemma_9_1_part1_i1 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    G1 m p (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z)) +
          g1_k m p 0 (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + thetaPlus m m τ z) +
          g1_k m p m (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z)) := by
  have hzS : thetaPlus 0 (1 / 2) (-1 / τ) (z / τ) ≠ 0 := by
    rw [thetaPlus_zero_half_S_transform hτ z]
    exact mul_ne_zero (mul_ne_zero (cpow_neg_I_mul_half_ne_zero hτ) (Complex.exp_ne_zero _)) hz
  rw [G1_eq_sum_thetaPlus_split hm p (inv_neg_im_pos hτ) hzS]
  have hsqrt := sqrt_two_div_eq_two_div_sqrt_two_mul hm
  have hk_sum :
      (∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ) *
          (thetaPlus k m (-1 / τ) (z / τ) + thetaPlus (-k : ℝ) m (-1 / τ) (z / τ))) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hS := thetaPlus_nat_symm_S_transform hm (k : ℤ) hτ z
    push_cast at hS ⊢
    rw [hS, zpow_natCast]
    ring
  have h0 :
      2 * g1_k m p 0 (-1 / τ) * thetaPlus 0 m (-1 / τ) (z / τ) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          (g1_k m p 0 (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + thetaPlus m m τ z)) := by
    rw [thetaPlus_nat_zero_S_transform hm hτ z, ← hsqrt]
    ring
  have hm_term :
      2 * g1_k m p m (-1 / τ) * thetaPlus m m (-1 / τ) (z / τ) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          (g1_k m p m (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z)) := by
    rw [thetaPlus_nat_self_S_transform hm hτ z, ← hsqrt]
    ring
  rw [hk_sum, h0, hm_term]
  ring

/-- **Lemma 9.1, part 1 (`i = 2`)** (`\label{m1:lemma:2022-924a}`, Eq. `\label{m1:eqn:2022-924a1}`):
$S$-transformation of $G^{(2)[m,p]\,\ast}$ expanded in the theta basis. -/
theorem lemma_9_1_part1_i2 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) (-1 / τ) (z / τ) ≠ 0) :
    G2 m p (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ k ∈ Finset.Ioo 0 m, g2_k m p k (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z)) +
          g2_k m p 0 (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + thetaPlus m m τ z) +
          g2_k m p m (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z)) := by
  rw [G2_eq_sum_thetaPlus_split hm p (inv_neg_im_pos hτ) hz]
  have hsqrt := sqrt_two_div_eq_two_div_sqrt_two_mul hm
  have hk_sum :
      (∑ k ∈ Finset.Ioo 0 m, g2_k m p k (-1 / τ) *
          (thetaPlus k m (-1 / τ) (z / τ) + thetaPlus (-k : ℝ) m (-1 / τ) (z / τ))) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ∑ k ∈ Finset.Ioo 0 m, g2_k m p k (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hS := thetaPlus_nat_symm_S_transform hm (k : ℤ) hτ z
    push_cast at hS ⊢
    rw [hS, zpow_natCast]
    ring
  have h0 :
      2 * g2_k m p 0 (-1 / τ) * thetaPlus 0 m (-1 / τ) (z / τ) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          (g2_k m p 0 (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + thetaPlus m m τ z)) := by
    rw [thetaPlus_nat_zero_S_transform hm hτ z, ← hsqrt]
    ring
  have hm_term :
      2 * g2_k m p m (-1 / τ) * thetaPlus m m (-1 / τ) (z / τ) =
        (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          (g2_k m p m (-1 / τ) *
            ((∑ j ∈ Finset.Ioo 0 m,
                (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z)) := by
    rw [thetaPlus_nat_self_S_transform hm hτ z, ← hsqrt]
    ring
  rw [hk_sum, h0, hm_term]
  ring

/-- **Lemma 9.1, part 2 (`i = 1`)** (`\label{m1:lemma:2022-924a}`, Eq. `\label{m1:eqn:2022-924a2}`):
$T$-transformation of $G^{(1)[m,p]\,\ast}$ expanded in the theta basis. -/
theorem lemma_9_1_part2_i1 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaMinus 0 (1 / 2) τ z ≠ 0) :
    G1 m p (τ + 1) z =
      (∑ k ∈ Finset.Ioo 0 m, cexp (π * I / (2 * m) * k ^ 2) *
          g1_k m p k (τ + 1) * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) +
        2 * g1_k m p 0 (τ + 1) * thetaPlus 0 m τ z +
        2 * cexp (π * I * m / 2) * g1_k m p m (τ + 1) * thetaPlus m m τ z := by
  have hzT : thetaPlus 0 (1 / 2) (τ + 1) z ≠ 0 := by rwa [thetaPlus_zero_half_add_one_tau]
  rw [G1_eq_sum_thetaPlus_split hm p (by simpa using hτ) hzT,
    thetaPlus_nat_zero_add_one_tau hm τ z, thetaPlus_nat_self_add_one_tau hm τ z]
  have hk_sum :
      (∑ k ∈ Finset.Ioo 0 m, g1_k m p k (τ + 1) *
          (thetaPlus k m (τ + 1) z + thetaPlus (-k : ℝ) m (τ + 1) z)) =
        ∑ k ∈ Finset.Ioo 0 m, cexp (π * I / (2 * m) * k ^ 2) *
          g1_k m p k (τ + 1) * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT := thetaPlus_nat_symm_add_one_tau hm (k : ℤ) τ z
    push_cast at hT ⊢
    rw [hT]
    ring
  rw [hk_sum]
  ring

/-- **Lemma 9.1, part 2 (`i = 2`)** (`\label{m1:lemma:2022-924a}`, Eq. `\label{m1:eqn:2022-924a2}`):
$T$-transformation of $G^{(2)[m,p]\,\ast}$ expanded in the theta basis. -/
theorem lemma_9_1_part2_i2 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    G2 m p (τ + 1) z =
      (∑ k ∈ Finset.Ioo 0 m, cexp (π * I / (2 * m) * k ^ 2) *
          g2_k m p k (τ + 1) * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z)) +
        2 * g2_k m p 0 (τ + 1) * thetaPlus 0 m τ z +
        2 * cexp (π * I * m / 2) * g2_k m p m (τ + 1) * thetaPlus m m τ z := by
  have hzT : thetaMinus 0 (1 / 2) (τ + 1) z ≠ 0 := by rwa [thetaMinus_zero_half_add_one_tau]
  rw [G2_eq_sum_thetaPlus_split hm p (by simpa using hτ) hzT,
    thetaPlus_nat_zero_add_one_tau hm τ z, thetaPlus_nat_self_add_one_tau hm τ z]
  have hk_sum :
      (∑ k ∈ Finset.Ioo 0 m, g2_k m p k (τ + 1) *
          (thetaPlus k m (τ + 1) z + thetaPlus (-k : ℝ) m (τ + 1) z)) =
        ∑ k ∈ Finset.Ioo 0 m, cexp (π * I / (2 * m) * k ^ 2) *
          g2_k m p k (τ + 1) * (thetaPlus k m τ z + thetaPlus (-k : ℝ) m τ z) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT := thetaPlus_nat_symm_add_one_tau hm (k : ℤ) τ z
    push_cast at hT ⊢
    rw [hT]
    ring
  rw [hk_sum]
  ring

private lemma sqrt_div_half_eq_sqrt_two_div {m : ℕ} (hm : 0 < m) :
    (Real.sqrt (2 * m + 1) : ℂ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) = (Real.sqrt (2 / m) : ℂ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR : Real.sqrt (2 * m + 1) / Real.sqrt (m * (m + 1 / 2)) = Real.sqrt (2 / m) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hm0.ne']
  exact_mod_cast hR

private lemma lemma_9_1_sum_swap (m : ℕ) (w : ℕ → ℂ) (a : ℕ → ℕ → ℂ) (θ : ℕ → ℂ)
    (θ0 θm : ℂ) :
    (∑ p ∈ Finset.range (2 * m + 1), w p *
        ((∑ k ∈ Finset.Ioo 0 m, a p k *
            ((∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * θ j) +
              θ0 + (-1 : ℂ) ^ k * θm)) +
          a p 0 * ((∑ j ∈ Finset.Ioo 0 m, θ j) + θ0 + θm) +
          a p m * ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * θ j) + θ0 + (-1 : ℂ) ^ m * θm))) =
      (∑ j ∈ Finset.Ioo 0 m, (∑ p ∈ Finset.range (2 * m + 1), w p *
          ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
            a p 0 + (-1 : ℂ) ^ j * a p m)) * θ j) +
        (∑ p ∈ Finset.range (2 * m + 1), w p *
            ((∑ k ∈ Finset.Ioo 0 m, a p k) + a p 0 + a p m)) * θ0 +
        (∑ p ∈ Finset.range (2 * m + 1), w p *
            ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) +
              a p 0 + (-1 : ℂ) ^ m * a p m)) * θm := by
  have hinner (p : ℕ) :
      (∑ k ∈ Finset.Ioo 0 m, a p k *
          ((∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * θ j) +
            θ0 + (-1 : ℂ) ^ k * θm)) +
        a p 0 * ((∑ j ∈ Finset.Ioo 0 m, θ j) + θ0 + θm) +
        a p m * ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * θ j) + θ0 + (-1 : ℂ) ^ m * θm) =
        (∑ j ∈ Finset.Ioo 0 m,
          ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
            a p 0 + (-1 : ℂ) ^ j * a p m) * θ j) +
          ((∑ k ∈ Finset.Ioo 0 m, a p k) + a p 0 + a p m) * θ0 +
          ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) + a p 0 + (-1 : ℂ) ^ m * a p m) * θm := by
    have hs1 :
        (∑ k ∈ Finset.Ioo 0 m, a p k *
            (∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * θ j)) =
          ∑ j ∈ Finset.Ioo 0 m,
            (∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) * θ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hs0 : (∑ k ∈ Finset.Ioo 0 m, a p k * θ0) = (∑ k ∈ Finset.Ioo 0 m, a p k) * θ0 := by
      rw [← Finset.sum_mul]
    have hsm : (∑ k ∈ Finset.Ioo 0 m, a p k * ((-1 : ℂ) ^ k * θm)) =
        (∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) * θm := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hmid_exp :
        (∑ k ∈ Finset.Ioo 0 m, a p k *
            ((∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * θ j) +
              θ0 + (-1 : ℂ) ^ k * θm)) =
          (∑ k ∈ Finset.Ioo 0 m, a p k *
              (∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * θ j)) +
            (∑ k ∈ Finset.Ioo 0 m, a p k * θ0) +
            (∑ k ∈ Finset.Ioo 0 m, a p k * ((-1 : ℂ) ^ k * θm)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hj_exp :
        (∑ j ∈ Finset.Ioo 0 m, ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
            a p 0 + (-1 : ℂ) ^ j * a p m) * θ j) =
          (∑ j ∈ Finset.Ioo 0 m,
              (∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) * θ j) +
            a p 0 * (∑ j ∈ Finset.Ioo 0 m, θ j) +
            a p m * (∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * θ j) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmid_exp, hs1, hs0, hsm, hj_exp]
    ring
  have hmid :
      (∑ p ∈ Finset.range (2 * m + 1), w p * ∑ j ∈ Finset.Ioo 0 m,
          ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
            a p 0 + (-1 : ℂ) ^ j * a p m) * θ j) =
        ∑ j ∈ Finset.Ioo 0 m, (∑ p ∈ Finset.range (2 * m + 1), w p *
            ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
              a p 0 + (-1 : ℂ) ^ j * a p m)) * θ j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have h0 :
      (∑ p ∈ Finset.range (2 * m + 1),
          w p * (((∑ k ∈ Finset.Ioo 0 m, a p k) + a p 0 + a p m) * θ0)) =
        (∑ p ∈ Finset.range (2 * m + 1),
            w p * ((∑ k ∈ Finset.Ioo 0 m, a p k) + a p 0 + a p m)) * θ0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hm_eq :
      (∑ p ∈ Finset.range (2 * m + 1),
          w p * (((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) +
            a p 0 + (-1 : ℂ) ^ m * a p m) * θm)) =
        (∑ p ∈ Finset.range (2 * m + 1),
            w p * ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) +
              a p 0 + (-1 : ℂ) ^ m * a p m)) * θm := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  trans ∑ p ∈ Finset.range (2 * m + 1),
      (w p * (∑ j ∈ Finset.Ioo 0 m,
          ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * a p k) +
            a p 0 + (-1 : ℂ) ^ j * a p m) * θ j) +
        w p * (((∑ k ∈ Finset.Ioo 0 m, a p k) + a p 0 + a p m) * θ0) +
        w p * (((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * a p k) +
          a p 0 + (-1 : ℂ) ^ m * a p m) * θm))
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [hinner p]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmid, h0, hm_eq]

private lemma sum_fin_succ_split {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ) (θ : ℕ → ℂ) :
    (∑ j : Fin (m + 1), f j.1 * θ j.1) =
      f 0 * θ 0 + f m * θ m + ∑ j ∈ Finset.Ioo 0 m, f j * θ j := by
  have hfin : (Finset.univ : Finset (Fin (m + 1))) =
      insert ⟨0, Nat.zero_lt_succ m⟩
        (insert ⟨m, Nat.lt_succ_self m⟩
          (Finset.filter (fun j : Fin (m + 1) ↦ j.1 ≠ 0 ∧ j.1 ≠ m) Finset.univ)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff, true_and]
    tauto
  have hd0 : ⟨0, Nat.zero_lt_succ m⟩ ∉ insert (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))
      (Finset.filter (fun j : Fin (m + 1) ↦ j.1 ≠ 0 ∧ j.1 ≠ m) Finset.univ) := by
    simp [hm.ne']
  have hdm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉
      Finset.filter (fun j : Fin (m + 1) ↦ j.1 ≠ 0 ∧ j.1 ≠ m) Finset.univ := by simp
  rw [hfin, Finset.sum_insert hd0, Finset.sum_insert hdm, ← add_assoc]
  congr 1
  refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hj.1, Nat.lt_of_le_of_ne (by omega) hj.2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro j hj; rw [Finset.mem_Ioo] at hj
    exact ⟨⟨j, by omega⟩, by simp [hj.1.ne', hj.2.ne], rfl⟩

private lemma prop_9_3_part1_inv_form {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : l ≤ 2 * m) {τ : ℂ}
    (hτ : 0 < τ.im) :
    (∀ j : ℕ, 0 < j → j < m →
      g1_k m l j τ =
        (-I * τ)⁻¹ / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
          (∑ p ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * l / (2 * m + 1)) *
              ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * g1_k m p k (-1 / τ)) +
                g1_k m p 0 (-1 / τ) + (-1 : ℂ) ^ j * g1_k m p m (-1 / τ)))) ∧
    (2 * g1_k m l 0 τ =
      (-I * τ)⁻¹ / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p ∈ Finset.range (2 * m + 1),
          cexp (2 * π * I * p * l / (2 * m + 1)) *
            ((∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ)) +
              g1_k m p 0 (-1 / τ) + g1_k m p m (-1 / τ)))) ∧
    (2 * g1_k m l m τ =
      (-I * τ)⁻¹ / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p ∈ Finset.range (2 * m + 1),
          cexp (2 * π * I * p * l / (2 * m + 1)) *
            ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * g1_k m p k (-1 / τ)) +
              g1_k m p 0 (-1 / τ) + (-1 : ℂ) ^ m * g1_k m p m (-1 / τ)))) := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hm_R : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m1_pos : (0 : ℝ) < 2 * m + 1 := by positivity
  have hsqrt2m1 : (Real.sqrt (2 * m + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2m1_pos).ne'
  have hnegIτ : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0
  let scale : ℂ := (-I * τ)⁻¹ / (Real.sqrt (m * (m + 1 / 2)) : ℂ)
  let cMid : ℕ → ℂ := fun j ↦
    scale * ∑ p ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p * l / (2 * m + 1)) *
      ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * g1_k m p k (-1 / τ)) +
        g1_k m p 0 (-1 / τ) + (-1 : ℂ) ^ j * g1_k m p m (-1 / τ))
  let c0 : ℂ :=
    scale * ∑ p ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p * l / (2 * m + 1)) *
      ((∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ)) +
        g1_k m p 0 (-1 / τ) + g1_k m p m (-1 / τ))
  let cM : ℂ :=
    scale * ∑ p ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p * l / (2 * m + 1)) *
      ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * g1_k m p k (-1 / τ)) +
        g1_k m p 0 (-1 / τ) + (-1 : ℂ) ^ m * g1_k m p m (-1 / τ))
  let coeffN : ℕ → ℂ := fun j ↦
    if j = 0 then (c0 - 2 * g1_k m l 0 τ) / 2
    else if j = m then (cM - 2 * g1_k m l m τ) / 2
    else cMid j - g1_k m l j τ
  let coeff : Fin (m + 1) → ℂ := fun j ↦ coeffN j.1
  have hvanish : ∀ z ∈ {w : ℂ | thetaPlus 0 (1 / 2) τ w ≠ 0},
      ∑ j : Fin (m + 1), coeff j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z) = 0 := by
    intro z hz
    change thetaPlus 0 (1 / 2) τ z ≠ 0 at hz
    have hrel := prop_9_2 hm hl hτ hz
    simp_rw [lemma_9_1_part1_i1 hm _ hτ hz] at hrel
    rw [G1_eq_sum_thetaPlus_split hm l hτ hz] at hrel
    have hswap := lemma_9_1_sum_swap m
      (fun p ↦ cexp (2 * π * I * p * l / (2 * m + 1)))
      (fun p k ↦ g1_k m p k (-1 / τ))
      (fun j ↦ thetaPlus j m τ z + thetaPlus (-j) m τ z)
      (thetaPlus 0 m τ z) (thetaPlus m m τ z)
    have hpre :
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
            ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ))) * scale =
          (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
            cexp (π * I * m * z ^ 2 / (2 * τ)) := by
      have hfac : ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ)) * scale = (Real.sqrt (2 / m) : ℂ) := by
        dsimp [scale]
        calc
          ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ)) *
              ((-I * τ)⁻¹ / (Real.sqrt (m * (m + 1 / 2)) : ℂ))
            = ((-I * τ) * (-I * τ)⁻¹) *
                ((Real.sqrt (2 * m + 1) : ℂ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ)) := by ring
          _ = 1 * (Real.sqrt (2 / m) : ℂ) := by
              rw [mul_inv_cancel₀ hnegIτ, sqrt_div_half_eq_sqrt_two_div hm]
          _ = (Real.sqrt (2 / m) : ℂ) := one_mul _
      rw [mul_assoc, hfac]
      ring
    let innerSum : ℕ → ℂ := fun p ↦
      (∑ k ∈ Finset.Ioo 0 m, g1_k m p k (-1 / τ) *
          ((∑ j ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) *
              (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z)) +
        g1_k m p 0 (-1 / τ) *
          ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + thetaPlus m m τ z) +
        g1_k m p m (-1 / τ) *
          ((∑ j ∈ Finset.Ioo 0 m,
              (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z)
    have hlhs_fac :
        (∑ p ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p * l / (2 * m + 1)) *
            ((-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
              cexp (π * I * m * z ^ 2 / (2 * τ)) * innerSum p)) =
          (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
            ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ)) *
            ((∑ j ∈ Finset.Ioo 0 m, cMid j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
              c0 * thetaPlus 0 m τ z + cM * thetaPlus m m τ z) := by
      have hpull :
          (∑ p ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p * l / (2 * m + 1)) *
              ((-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
                cexp (π * I * m * z ^ 2 / (2 * τ)) * innerSum p)) =
            (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
              cexp (π * I * m * z ^ 2 / (2 * τ)) *
              ∑ p ∈ Finset.range (2 * m + 1),
                cexp (2 * π * I * p * l / (2 * m + 1)) * innerSum p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      rw [hpull, hswap, ← hpre, mul_assoc]
      congr 1
      dsimp only [cMid, c0, cM]
      rw [mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        · exact (mul_assoc _ _ _).symm
      · exact (mul_assoc _ _ _).symm
    rw [hlhs_fac] at hrel
    have hpre_ne : (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (cpow_neg_I_mul_half_ne_zero hτ) (Complex.exp_ne_zero _))
        (mul_ne_zero hnegIτ hsqrt2m1)
    have hrhs_rew :
        (-I * τ) ^ (3 / 2 : ℂ) * (Real.sqrt (2 * m + 1) : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) =
          (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
            ((-I * τ) * (Real.sqrt (2 * m + 1) : ℂ)) := by
      rw [← neg_I_mul_cpow_half_eq_cpow_three_halves hτ]; ring
    rw [hrhs_rew, mul_assoc, ← mul_assoc] at hrel
    have heq := mul_left_cancel₀ hpre_ne hrel
    rw [show (∑ j : Fin (m + 1),
        coeff j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)) =
        ∑ j : Fin (m + 1), coeffN j.1 *
          (thetaPlus (j.1 : ℝ) m τ z + thetaPlus (-(j.1 : ℝ)) m τ z) from
      Finset.sum_congr rfl fun j _ ↦ by dsimp [coeff]]
    rw [sum_fin_succ_split hm coeffN (fun j ↦ thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)]
    have hcoeff0 : coeffN 0 * (thetaPlus ((0 : ℕ) : ℝ) m τ z + thetaPlus (-((0 : ℕ) : ℝ)) m τ z) =
        (c0 - 2 * g1_k m l 0 τ) * thetaPlus 0 m τ z := by
      dsimp only [coeffN]; simp; ring
    have hth_m : thetaPlus (-(m : ℝ)) m τ z = thetaPlus m m τ z := by
      rw [show -(m : ℝ) = m + 2 * ((-1 : ℤ) : ℝ) * m by push_cast; ring]
      exact thetaPlus_shift_index m hm_R.ne' (-1) τ z
    have hcoeffm : coeffN m * (thetaPlus (m : ℝ) m τ z + thetaPlus (-m : ℝ) m τ z) =
        (cM - 2 * g1_k m l m τ) * thetaPlus m m τ z := by
      dsimp only [coeffN]
      simp only [hm.ne', ↓reduceIte, hth_m]
      ring
    have hmid_diff :
        (∑ j ∈ Finset.Ioo 0 m,
            coeffN j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)) =
          (∑ j ∈ Finset.Ioo 0 m, cMid j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) -
            ∑ j ∈ Finset.Ioo 0 m, g1_k m l j τ * (thetaPlus j m τ z + thetaPlus (-j) m τ z) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ioo] at hj
      dsimp only [coeffN]
      simp only [hj.1.ne', hj.2.ne, ↓reduceIte]; ring
    rw [hcoeff0, hcoeffm, hmid_diff]
    linear_combination heq
  have hzero := eq_zero_of_sum_thetaPlus_symm_eq_on_dense hm hτ
    (dense_thetaPlus_zero_half_ne_zero hτ) coeff hvanish
  refine ⟨fun j hj0 hjm ↦ ?_, ?_, ?_⟩
  · have := hzero ⟨j, by omega⟩
    dsimp only [coeff, coeffN] at this
    simp only [hj0.ne', hjm.ne, ↓reduceIte] at this
    exact (sub_eq_zero.mp this).symm
  · have := hzero ⟨0, Nat.zero_lt_succ m⟩
    dsimp only [coeff, coeffN] at this
    simp only [↓reduceIte, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at this
    exact (sub_eq_zero.mp this).symm
  · have := hzero ⟨m, Nat.lt_succ_self m⟩
    dsimp only [coeff, coeffN] at this
    simp only [hm.ne', ↓reduceIte, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at this
    exact (sub_eq_zero.mp this).symm

/-- **Proposition 9.3, part 1(i)** (`\label{m1:prop:2022-924a}`, repaired `p'` on $g_0$):
for $m \in \mathbb{N}_+$, $p \le 2m$, $0 < j < m$, and $\mathrm{Im}\,\tau > 0$,
$$g_j^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{m(m+\frac12)}}
\sum_{p'=0}^{2m} \sum_{0<k<m} e^{\frac{2\pi i}{2m+1} p p'} \cos\frac{\pi j k}{m}
g_k^{(1)[m,p']\,\ast}(\tau) + \frac{-i\tau}{\sqrt{m(m+\frac12)}}
\sum_{p'=0}^{2m} e^{\frac{2\pi i}{2m+1} p p'}
\Big\{ g_0^{(1)[m,p']\,\ast}(\tau) + (-1)^j g_m^{(1)[m,p']\,\ast}(\tau) \Big\}.$$ -/
theorem prop_9_3_part1_i {m : ℕ} (hm : 0 < m) {p j : ℕ} (hp : p ≤ 2 * m) (hj0 : 0 < j)
    (hjm : j < m) {τ : ℂ} (hτ : 0 < τ.im) :
    g1_k m p j (-1 / τ) =
      (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * Complex.cos (π * j * k / m) *
            g1_k m p' k τ) +
        (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g1_k m p' 0 τ + (-1 : ℂ) ^ j * g1_k m p' m τ)) := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have h := (prop_9_3_part1_inv_form hm hp (inv_neg_im_pos hτ)).1 j hj0 hjm
  have hS_inv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hnegI_inv : (-I * (-1 / τ))⁻¹ = -I * τ := by field_simp [hτ0]; rw [I_sq]; ring
  rw [hS_inv, hnegI_inv] at h
  rw [h, ← mul_add]
  congr 1
  have hre :
      (∑ p' ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p' * p / (2 * m + 1)) *
          ((∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * g1_k m p' k τ) +
            g1_k m p' 0 τ + (-1 : ℂ) ^ j * g1_k m p' m τ)) =
        (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              ∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * g1_k m p' k τ) +
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g1_k m p' 0 τ + (-1 : ℂ) ^ j * g1_k m p' m τ)) := by
    trans ∑ p' ∈ Finset.range (2 * m + 1),
        (cexp (2 * π * I * p * p' / (2 * m + 1)) *
            (∑ k ∈ Finset.Ioo 0 m, Complex.cos (π * j * k / m) * g1_k m p' k τ) +
          cexp (2 * π * I * p * p' / (2 * m + 1)) *
            (g1_k m p' 0 τ + (-1 : ℂ) ^ j * g1_k m p' m τ))
    · refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [show (2 : ℂ) * π * I * p' * p / (2 * m + 1) = 2 * π * I * p * p' / (2 * m + 1) by ring]
      ring
    · rw [Finset.sum_add_distrib]
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Proposition 9.3, part 1(ii)**: for $m \in \mathbb{N}_+$,
$p \le 2m$, and $\mathrm{Im}\,\tau > 0$, $S$-transformation of $g_0^{(1)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_3_part1_ii {m : ℕ} (hm : 0 < m) {p : ℕ} (hp : p ≤ 2 * m) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g1_k m p 0 (-1 / τ) =
      (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * g1_k m p' k τ) +
        (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) * (g1_k m p' 0 τ + g1_k m p' m τ)) := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have h := (prop_9_3_part1_inv_form hm hp (inv_neg_im_pos hτ)).2.1
  have hS_inv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hnegI_inv : (-I * (-1 / τ))⁻¹ = -I * τ := by field_simp [hτ0]; rw [I_sq]; ring
  rw [hS_inv, hnegI_inv] at h
  have hg : g1_k m p 0 (-1 / τ) = (2 * g1_k m p 0 (-1 / τ)) / 2 := by ring
  rw [hg, h, div_eq_mul_one_div ((-I * τ) / _ * _), mul_right_comm,
    show (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) * (1 / 2 : ℂ) =
      (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) by ring, ← mul_add]
  congr 1
  have hre :
      (∑ p' ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p' * p / (2 * m + 1)) *
          ((∑ k ∈ Finset.Ioo 0 m, g1_k m p' k τ) + g1_k m p' 0 τ + g1_k m p' m τ)) =
        (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) * ∑ k ∈ Finset.Ioo 0 m, g1_k m p' k τ) +
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) * (g1_k m p' 0 τ + g1_k m p' m τ)) := by
    trans ∑ p' ∈ Finset.range (2 * m + 1),
        (cexp (2 * π * I * p * p' / (2 * m + 1)) * (∑ k ∈ Finset.Ioo 0 m, g1_k m p' k τ) +
          cexp (2 * π * I * p * p' / (2 * m + 1)) * (g1_k m p' 0 τ + g1_k m p' m τ))
    · refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [show (2 : ℂ) * π * I * p' * p / (2 * m + 1) = 2 * π * I * p * p' / (2 * m + 1) by ring]
      ring
    · rw [Finset.sum_add_distrib]
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Proposition 9.3, part 1(iii)**: for $m \in \mathbb{N}_+$,
$p \le 2m$, and $\mathrm{Im}\,\tau > 0$, $S$-transformation of $g_m^{(1)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_3_part1_iii {m : ℕ} (hm : 0 < m) {p : ℕ} (hp : p ≤ 2 * m) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g1_k m p m (-1 / τ) =
      (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          (-1 : ℂ) ^ k * cexp (2 * π * I * p * p' / (2 * m + 1)) * g1_k m p' k τ) +
        (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g1_k m p' 0 τ + (-1 : ℂ) ^ m * g1_k m p' m τ)) := by
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have h := (prop_9_3_part1_inv_form hm hp (inv_neg_im_pos hτ)).2.2
  have hS_inv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hnegI_inv : (-I * (-1 / τ))⁻¹ = -I * τ := by field_simp [hτ0]; rw [I_sq]; ring
  rw [hS_inv, hnegI_inv] at h
  have hg : g1_k m p m (-1 / τ) = (2 * g1_k m p m (-1 / τ)) / 2 := by ring
  rw [hg, h, div_eq_mul_one_div ((-I * τ) / _ * _), mul_right_comm,
    show (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) * (1 / 2 : ℂ) =
      (-I * τ) / (2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ)) by ring, ← mul_add]
  congr 1
  have hre :
      (∑ p' ∈ Finset.range (2 * m + 1), cexp (2 * π * I * p' * p / (2 * m + 1)) *
          ((∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * g1_k m p' k τ) +
            g1_k m p' 0 τ + (-1 : ℂ) ^ m * g1_k m p' m τ)) =
        (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              ∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * g1_k m p' k τ) +
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g1_k m p' 0 τ + (-1 : ℂ) ^ m * g1_k m p' m τ)) := by
    trans ∑ p' ∈ Finset.range (2 * m + 1),
        (cexp (2 * π * I * p * p' / (2 * m + 1)) *
            (∑ k ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ k * g1_k m p' k τ) +
          cexp (2 * π * I * p * p' / (2 * m + 1)) *
            (g1_k m p' 0 τ + (-1 : ℂ) ^ m * g1_k m p' m τ))
    · refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [show (2 : ℂ) * π * I * p' * p / (2 * m + 1) = 2 * π * I * p * p' / (2 * m + 1) by ring]
      ring
    · rw [Finset.sum_add_distrib]
  rw [hre]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma prop_9_3_part2_all {m : ℕ} (hm : 0 < m) (p : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    (∀ j : ℕ, 0 < j → j < m →
      cexp (π * I / (2 * m) * j ^ 2) * g1_k m p j (τ + 1) =
        cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * g2_k m p j τ) ∧
    (g1_k m p 0 (τ + 1) = cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * g2_k m p 0 τ) ∧
    (cexp (π * I * m / 2) * g1_k m p m (τ + 1) =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * g2_k m p m τ) := by
  have hm_R : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let α : ℂ := cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4)
  let coeffN : ℕ → ℂ := fun j ↦
    if j = 0 then g1_k m p 0 (τ + 1) - α * g2_k m p 0 τ
    else if j = m then cexp (π * I * m / 2) * g1_k m p m (τ + 1) - α * g2_k m p m τ
    else cexp (π * I / (2 * m) * (j : ℂ) ^ 2) * g1_k m p j (τ + 1) - α * g2_k m p j τ
  let coeff : Fin (m + 1) → ℂ := fun j ↦ coeffN j.1
  have hvanish : ∀ z ∈ {w : ℂ | thetaMinus 0 (1 / 2) τ w ≠ 0},
      ∑ j : Fin (m + 1), coeff j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z) = 0 := by
    intro z hz
    change thetaMinus 0 (1 / 2) τ z ≠ 0 at hz
    have hrel := prop_9_1_part2 hm p τ z
    rw [lemma_9_1_part2_i1 hm p hτ hz, G2_eq_sum_thetaPlus_split hm p hτ hz] at hrel
    rw [show (∑ j : Fin (m + 1),
        coeff j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)) =
        ∑ j : Fin (m + 1), coeffN j.1 *
          (thetaPlus (j.1 : ℝ) m τ z + thetaPlus (-(j.1 : ℝ)) m τ z) from
      Finset.sum_congr rfl fun j _ ↦ by dsimp [coeff]]
    rw [sum_fin_succ_split hm coeffN (fun j ↦ thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)]
    have hcoeff0 : coeffN 0 * (thetaPlus ((0 : ℕ) : ℝ) m τ z + thetaPlus (-((0 : ℕ) : ℝ)) m τ z) =
        2 * (g1_k m p 0 (τ + 1) - α * g2_k m p 0 τ) * thetaPlus 0 m τ z := by
      dsimp only [coeffN]; simp; ring
    have hth_m : thetaPlus (-(m : ℝ)) m τ z = thetaPlus m m τ z := by
      rw [show -(m : ℝ) = m + 2 * ((-1 : ℤ) : ℝ) * m by push_cast; ring]
      exact thetaPlus_shift_index m hm_R.ne' (-1) τ z
    have hcoeffm : coeffN m * (thetaPlus (m : ℝ) m τ z + thetaPlus (-m : ℝ) m τ z) =
        2 * (cexp (π * I * m / 2) * g1_k m p m (τ + 1) - α * g2_k m p m τ) *
          thetaPlus m m τ z := by
      dsimp only [coeffN]
      simp only [hm.ne', ↓reduceIte, hth_m]
      ring
    have hsub_sum :
        (∑ j ∈ Finset.Ioo 0 m,
            coeffN j * (thetaPlus (j : ℝ) m τ z + thetaPlus (-j : ℝ) m τ z)) =
          (∑ j ∈ Finset.Ioo 0 m, cexp (π * I / (2 * m) * (j : ℂ) ^ 2) * g1_k m p j (τ + 1) *
              (thetaPlus j m τ z + thetaPlus (-j) m τ z)) -
            α * ∑ j ∈ Finset.Ioo 0 m,
              g2_k m p j τ * (thetaPlus j m τ z + thetaPlus (-j) m τ z) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ioo] at hj; dsimp only [coeffN]
      simp only [hj.1.ne', hj.2.ne, ↓reduceIte]; ring
    rw [hcoeff0, hcoeffm, hsub_sum]
    dsimp only [α] at hrel ⊢
    linear_combination hrel
  have hzero := eq_zero_of_sum_thetaPlus_symm_eq_on_dense hm hτ
    (dense_thetaMinus_zero_half_ne_zero hτ) coeff hvanish
  refine ⟨fun j hj0 hjm ↦ ?_, ?_, ?_⟩
  · have := hzero ⟨j, by omega⟩
    dsimp only [coeff, coeffN] at this
    simp only [hj0.ne', hjm.ne, ↓reduceIte] at this
    exact sub_eq_zero.mp this
  · have := hzero ⟨0, Nat.zero_lt_succ m⟩
    dsimp only [coeff, coeffN] at this
    simp only [↓reduceIte] at this
    exact sub_eq_zero.mp this
  · have := hzero ⟨m, Nat.lt_succ_self m⟩
    dsimp only [coeff, coeffN] at this
    simp only [hm.ne', ↓reduceIte] at this
    exact sub_eq_zero.mp this

/-- **Proposition 9.3, part 2(i)**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, $0 < j < m$, and $\mathrm{Im}\,\tau > 0$,
$$g_j^{(1)[m,p]\,\ast}(\tau + 1) =
e^{\frac{\pi i}{2m+1} p^2 + \frac{\pi i}{4} - \frac{\pi i}{2m} j^2} g_j^{(2)[m,p]\,\ast}(\tau).$$ -/
theorem prop_9_3_part2_i {m : ℕ} (hm : 0 < m) (p : ℕ) {j : ℕ} (hj0 : 0 < j)
    (hjm : j < m) {τ : ℂ} (hτ : 0 < τ.im) :
    g1_k m p j (τ + 1) =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4 - π * I / (2 * m) * j ^ 2) *
        g2_k m p j τ := by
  have h := (prop_9_3_part2_all hm p hτ).1 j hj0 hjm
  have hmul := congrArg (cexp (-(π * I / (2 * m) * j ^ 2)) * ·) h
  simpa only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
    show -(π * I / (2 * m) * (j : ℂ) ^ 2) + (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) =
      π * I / (2 * m + 1) * p ^ 2 + π * I / 4 - π * I / (2 * m) * j ^ 2 by ring] using hmul

/-- **Proposition 9.3, part 2(ii)**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, and $\mathrm{Im}\,\tau > 0$,
$g_0^{(1)[m,p]\,\ast}(\tau + 1) = e^{\frac{\pi i}{2m+1} p^2 + \frac{\pi i}{4}}
g_0^{(2)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_3_part2_ii {m : ℕ} (hm : 0 < m) (p : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g1_k m p 0 (τ + 1) =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * g2_k m p 0 τ :=
  (prop_9_3_part2_all hm p hτ).2.1

/-- **Proposition 9.3, part 2(iii)**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, and $\mathrm{Im}\,\tau > 0$,
$g_m^{(1)[m,p]\,\ast}(\tau + 1) = e^{\frac{\pi i}{2m+1} p^2 + \frac{\pi i}{4} - \frac{\pi i m}{2}}
g_m^{(2)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_3_part2_iii {m : ℕ} (hm : 0 < m) (p : ℕ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g1_k m p m (τ + 1) =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4 - π * I * m / 2) * g2_k m p m τ := by
  have h := (prop_9_3_part2_all hm p hτ).2.2
  have hmul := congrArg (cexp (-(π * I * m / 2)) * ·) h
  simpa only [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
    show -(π * I * m / 2) + (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) =
      π * I / (2 * m + 1) * p ^ 2 + π * I / 4 - π * I * m / 2 by ring] using hmul

end Papers.arxiv_2210_02280
