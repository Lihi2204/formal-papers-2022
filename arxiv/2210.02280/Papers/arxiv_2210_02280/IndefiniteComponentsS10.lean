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

public import Papers.arxiv_2210_02280.IndefiniteModular

/-!
# Explicit Components $g_k^{(i)}$ and Indefinite Modular Forms $g_j^{[m,p]\,\ast}$ (§§9.3--10)

This module formalizes the explicit component formulas of Proposition 9.4 (Section 9.3) and all
of Section 10 of Minoru Wakimoto, *Mock theta functions and indefinite modular forms II*
(`arXiv:2210.02280v2`):

- **Proposition 9.4** (`\label{m1:prop:2022-924b}`, repaired `-p < r < p` trailing sum in
  `1(iii)` and `2(iii)`): `prop_9_4_part1_i`, `prop_9_4_part1_ii`, `prop_9_4_part1_iii`,
  `prop_9_4_part2_i`, `prop_9_4_part2_ii`, `prop_9_4_part2_iii`.
- **Section 10**:
  - `eq_10_1`: $g_j^{(2)[m,p]\,\ast}(\tau) = (-1)^{j+p}
    g_j^{(1)[m,p]\,\ast}(\tau)$.
  - `g_j`, `g_j_def`: $g_j^{[m,p]\,\ast}(\tau) :=
    g_j^{(1)[m,p]\,\ast}(\tau)$.
  - **Proposition 10.1** (`\label{m1:prop:2022-924c}`, repaired $p'$ index on $g_0$ in `1(i)`):
    `prop_10_1_part1_i`, `prop_10_1_part1_ii`, `prop_10_1_part1_iii`, `prop_10_1_part2`.

## Formalization Notes

- Propositions 9.4(1)(iii) and 9.4(2)(iii) (`main.tex` lines 5345 and 5424) print
  $-p \le r \le p$ instead of $-p < r < p$.
- Proposition 10.1(1)(i) (`main.tex` line 5483) prints $g_0^{[m,p]\,\ast}(\tau)$ instead of
  $g_0^{[m,p']\,\ast}(\tau)$ inside the sum over $p'$.
See `Papers/arxiv_2210_02280/Errata2.lean` for compiling counterexamples on genuine carriers.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Explicit component formulas (Proposition 9.4) -/

private lemma indBlock1Coeff_zero_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℕ) (τ : ℂ) (j r : ℤ) :
    indBlock1Coeff eps m p τ j r 0 =
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
          (m : ℂ) * ((r : ℂ) + 1 / 2 + p) ^ 2)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [indBlock1Coeff_def, zpow_zero, one_mul, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hmC]
  ring

private lemma indBlock1Coeff_self_eq {m : ℕ} (hm : 0 < m) (eps : ℂ) (p : ℕ) (τ : ℂ) (j r : ℤ) :
    indBlock1Coeff eps m p τ j r m =
      eps ^ m * (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
          (m : ℂ) * ((r : ℂ) + p) ^ 2)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [indBlock1Coeff_def, zpow_natCast, mul_assoc (eps ^ m * (-1 : ℂ) ^ j), ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hmC]
  ring

/-- **Proposition 9.4, part 1(i)**: explicit formula for
$g_k^{(1)[m,p]\,\ast}(\tau)$ ($0 < k < m$). -/
theorem prop_9_4_part1_i {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (p : ℕ) (τ : ℂ) :
    g1_k m p k τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) m p τ j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) m p τ j r k)) -
        (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r k)) -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
            (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) :=
  g1_k_pos_lt hk0 hkm p τ

/-- **Proposition 9.4, part 1(ii)**: explicit formula for
$2 g_0^{(1)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_4_part1_ii {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    2 * g1_k m p 0 τ =
      -2 * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + 1 / 2 + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + 1 / 2 + p) ^ 2)))) -
        2 * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
  rw [g1_k_zero]
  simp_rw [indBlock1Coeff_zero_eq hm (-1) p τ]
  ring

/-- **Proposition 9.4, part 1(iii)** (`\label{m1:prop:2022-924b}`, repaired `-p < r < p` range):
explicit formula for $2 g_m^{(1)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_4_part1_iii {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    2 * g1_k m p m τ =
      -2 * (-1 : ℂ) ^ m * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2)))) -
        (-1 : ℂ) ^ m * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  rw [g1_k_self hm]
  simp_rw [indBlock1Coeff_self_eq hm (-1) p τ]
  have hpull :
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ m * (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ m * (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2)))) =
        (-1 : ℂ) ^ m * ∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp_rw [mul_assoc ((-1 : ℂ) ^ m), ← Finset.mul_sum, ← mul_sub]
  rw [hpull]
  ring

/-- **Proposition 9.4, part 2(i)**: explicit formula for
$g_k^{(2)[m,p]\,\ast}(\tau)$ ($0 < k < m$). -/
theorem prop_9_4_part2_i {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (p : ℕ) (τ : ℂ) :
    g2_k m p k τ =
      -(-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff 1 m p τ j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff 1 m p τ j r k)) -
        (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r k)) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) :=
  g2_k_pos_lt hk0 hkm p τ

/-- **Proposition 9.4, part 2(ii)**: explicit formula for
$2 g_0^{(2)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_4_part2_ii {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    2 * g2_k m p 0 τ =
      -2 * (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + 1 / 2 + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + 1 / 2 + p) ^ 2)))) -
        2 * (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
  rw [g2_k_zero]
  simp_rw [indBlock1Coeff_zero_eq hm 1 p τ]
  ring

/-- **Proposition 9.4, part 2(iii)** (`\label{m1:prop:2022-924b}`, repaired `-p < r < p` range):
explicit formula for $2 g_m^{(2)[m,p]\,\ast}(\tau)$. -/
theorem prop_9_4_part2_iii {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    2 * g2_k m p m τ =
      -2 * (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2 -
                (m : ℂ) * ((r : ℂ) + p) ^ 2)))) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  rw [g2_k_self hm]
  simp_rw [indBlock1Coeff_self_eq hm 1 p τ, one_pow, one_mul]
  ring

/-! ### Section 10: Indefinite modular forms $g_j^{[m,p]\,\ast}(\tau)$ -/

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_pi_I_mul_nat (n : ℕ) : cexp (π * I * (n : ℂ)) = (-1 : ℂ) ^ n := by
  rw [mul_comm (π * I), Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- **Equation `(10.1)`**:
$g_j^{(2)[m,p]\,\ast}(\tau) = (-1)^{j+p} g_j^{(1)[m,p]\,\ast}(\tau)$. -/
theorem eq_10_1 (m p j : ℕ) (hjm : j ≤ m) (τ : ℂ) :
    g2_k m p j τ = (-1 : ℂ) ^ (j + p) * g1_k m p j τ := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [g2_k_zero, g1_k_zero, zero_add]
    have hcoeff : ∀ (j r : ℤ), indBlock1Coeff 1 m p τ j r 0 = indBlock1Coeff (-1) m p τ j r 0 :=
      fun _ _ ↦ by simp [indBlock1Coeff_def]
    simp_rw [hcoeff]
    ring
  · have hj2 : (-1 : ℂ) ^ (j + p) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ p := by
      rw [pow_add, mul_right_comm, ← pow_add, show j + j = 2 * j by ring, pow_mul]; norm_num
    by_cases hlt : j < m
    · rw [g2_k_pos_lt (Nat.pos_of_ne_zero hj0) hlt, g1_k_pos_lt (Nat.pos_of_ne_zero hj0) hlt]
      have hb2 : ∀ (j' r : ℤ),
          (-1 : ℂ) ^ (j + p) * indBlock2Coeff (-1) m p τ j' r j =
            (-1 : ℂ) ^ p * indBlock2Coeff 1 m p τ j' r j := fun j' r ↦ by
        simp only [indBlock2Coeff_def, zpow_natCast, one_pow, one_mul, ← mul_assoc, hj2]
      have hb1 : ∀ (j' r : ℤ),
          (-1 : ℂ) ^ (j + p) * indBlock1Coeff (-1) m p τ j' r j =
            (-1 : ℂ) ^ p * indBlock1Coeff 1 m p τ j' r j := fun j' r ↦ by
        simp only [indBlock1Coeff_def, zpow_natCast, one_pow, one_mul, ← mul_assoc, hj2]
      have hts2 :
          (-1 : ℂ) ^ (j + p) * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Ico (0 : ℤ) j', indBlock2Coeff (-1) m p τ j' r j) -
                ∑ r ∈ Finset.Ico j' (0 : ℤ), indBlock2Coeff (-1) m p τ j' r j) =
            (-1 : ℂ) ^ p * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Ico (0 : ℤ) j', indBlock2Coeff 1 m p τ j' r j) -
                ∑ r ∈ Finset.Ico j' (0 : ℤ), indBlock2Coeff 1 m p τ j' r j) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j' ↦ ?_
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· - ·)
          (Finset.sum_congr rfl fun r _ ↦ hb2 j' r) (Finset.sum_congr rfl fun r _ ↦ hb2 j' r)
      have hts1 :
          (-1 : ℂ) ^ (j + p) * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Icc (0 : ℤ) j', indBlock1Coeff (-1) m p τ j' r j) -
                ∑ r ∈ Finset.Ioo j' (0 : ℤ), indBlock1Coeff (-1) m p τ j' r j) =
            (-1 : ℂ) ^ p * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Icc (0 : ℤ) j', indBlock1Coeff 1 m p τ j' r j) -
                ∑ r ∈ Finset.Ioo j' (0 : ℤ), indBlock1Coeff 1 m p τ j' r j) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j' ↦ ?_
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· - ·)
          (Finset.sum_congr rfl fun r _ ↦ hb1 j' r) (Finset.sum_congr rfl fun r _ ↦ hb1 j' r)
      have htail :
          (-1 : ℂ) ^ (j + p) * (thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioc (-(p : ℤ)) p, (-1 : ℂ) ^ j *
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + j) ^ 2))) =
            (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
                cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + j) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        linear_combination
          (thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + j) ^ 2))) * hj2
      rw [mul_sub, mul_sub, mul_neg, hts2, hts1, htail]
      ring
    · have hj_eq : j = m := Nat.le_antisymm hjm (Nat.not_lt.mp hlt)
      subst hj_eq
      have hm0 : 0 < j := Nat.pos_of_ne_zero hj0
      rw [g2_k_self hm0, g1_k_self hm0]
      have hb1 : ∀ (j' r : ℤ),
          (-1 : ℂ) ^ (j + p) * indBlock1Coeff (-1) j p τ j' r j =
            (-1 : ℂ) ^ p * indBlock1Coeff 1 j p τ j' r j := fun j' r ↦ by
        simp only [indBlock1Coeff_def, zpow_natCast, one_pow, one_mul, ← mul_assoc, hj2]
      have hts1 :
          (-1 : ℂ) ^ (j + p) * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Icc (0 : ℤ) j', indBlock1Coeff (-1) j p τ j' r j) -
                ∑ r ∈ Finset.Ioo j' (0 : ℤ), indBlock1Coeff (-1) j p τ j' r j) =
            (-1 : ℂ) ^ p * ∑' j' : ℤ,
              ((∑ r ∈ Finset.Icc (0 : ℤ) j', indBlock1Coeff 1 j p τ j' r j) -
                ∑ r ∈ Finset.Ioo j' (0 : ℤ), indBlock1Coeff 1 j p τ j' r j) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j' ↦ ?_
        rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact congrArg₂ (· - ·)
          (Finset.sum_congr rfl fun r _ ↦ hb1 j' r) (Finset.sum_congr rfl fun r _ ↦ hb1 j' r)
      have htail :
          (-1 : ℂ) ^ (j + p) * ((1 / 2 : ℂ) * (-1 : ℂ) ^ j *
              thetaMinus (2 * j * p + (j + 1 / 2) : ℝ) ((j : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(j : ℂ) * r ^ 2))) =
            (1 / 2 : ℂ) * (-1 : ℂ) ^ p *
              thetaMinus (2 * j * p + (j + 1 / 2) : ℝ) ((j : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(j : ℂ) * r ^ 2)) := by
        rw [show (-1 : ℂ) ^ (j + p) * ((1 / 2 : ℂ) * (-1 : ℂ) ^ j *
              thetaMinus (2 * j * p + (j + 1 / 2) : ℝ) ((j : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(j : ℂ) * r ^ 2))) =
            ((-1 : ℂ) ^ (j + p) * (-1 : ℂ) ^ j) * ((1 / 2 : ℂ) *
              thetaMinus (2 * j * p + (j + 1 / 2) : ℝ) ((j : ℝ) + 1 / 2) τ 0 *
              ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(j : ℂ) * r ^ 2))) by ring,
          hj2]
        ring
      rw [mul_sub, mul_neg, hts1, htail]
      ring

/-- **Equation `(10.2)`**:
$g_j^{[m,p]\,\ast}(\tau) := g_j^{(1)[m,p]\,\ast}(\tau)$. -/
noncomputable def g_j (m p j : ℕ) (τ : ℂ) : ℂ := g1_k m p j τ

theorem g_j_def (m p j : ℕ) (τ : ℂ) : g_j m p j τ = g1_k m p j τ := by rfl

/-- **Proposition 10.1, part 1(i)** (`\label{m1:prop:2022-924c}`, repaired `p'` on $g_0$):
$S$-transformation of $g_j^{[m,p]\,\ast}(\tau)$ ($0 < j < m$). -/
theorem prop_10_1_part1_i {m : ℕ} (hm : 0 < m) {p j : ℕ} (hp : p ≤ 2 * m) (hj0 : 0 < j)
    (hjm : j < m) {τ : ℂ} (hτ : 0 < τ.im) :
    g_j m p j (-1 / τ) =
      (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * Complex.cos (π * j * k / m) *
            g_j m p' k τ) +
        (-I * τ) / (Real.sqrt (m * (m + 1 / 2)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g_j m p' 0 τ + (-1 : ℂ) ^ j * g_j m p' m τ)) :=
  prop_9_3_part1_i hm hp hj0 hjm hτ

private lemma two_mul_sqrt_half_eq_sqrt_two_mul (m : ℕ) :
    2 * (Real.sqrt (m * (m + 1 / 2)) : ℂ) = (Real.sqrt (2 * m * (2 * m + 1)) : ℂ) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR : 2 * Real.sqrt (m * (m + 1 / 2)) = Real.sqrt (2 * m * (2 * m + 1)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  exact_mod_cast hR

/-- **Proposition 10.1, part 1(ii)**:
$S$-transformation of $g_0^{[m,p]\,\ast}(\tau)$. -/
theorem prop_10_1_part1_ii {m : ℕ} (hm : 0 < m) {p : ℕ} (hp : p ≤ 2 * m) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g_j m p 0 (-1 / τ) =
      (-I * τ) / (Real.sqrt (2 * m * (2 * m + 1)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * p * p' / (2 * m + 1)) * g_j m p' k τ) +
        (-I * τ) / (Real.sqrt (2 * m * (2 * m + 1)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) * (g_j m p' 0 τ + g_j m p' m τ)) := by
  simpa only [g_j_def, two_mul_sqrt_half_eq_sqrt_two_mul m] using prop_9_3_part1_ii hm hp hτ

/-- **Proposition 10.1, part 1(iii)**:
$S$-transformation of $g_m^{[m,p]\,\ast}(\tau)$. -/
theorem prop_10_1_part1_iii {m : ℕ} (hm : 0 < m) {p : ℕ} (hp : p ≤ 2 * m) {τ : ℂ}
    (hτ : 0 < τ.im) :
    g_j m p m (-1 / τ) =
      (-I * τ) / (Real.sqrt (2 * m * (2 * m + 1)) : ℂ) *
        (∑ p' ∈ Finset.range (2 * m + 1), ∑ k ∈ Finset.Ioo 0 m,
          (-1 : ℂ) ^ k * cexp (2 * π * I * p * p' / (2 * m + 1)) * g_j m p' k τ) +
        (-I * τ) / (Real.sqrt (2 * m * (2 * m + 1)) : ℂ) *
          (∑ p' ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * p' / (2 * m + 1)) *
              (g_j m p' 0 τ + (-1 : ℂ) ^ m * g_j m p' m τ)) := by
  simpa only [g_j_def, two_mul_sqrt_half_eq_sqrt_two_mul m] using prop_9_3_part1_iii hm hp hτ

/-- **Proposition 10.1, part 2**: for $m \in \mathbb{N}_+$,
$p \in \mathbb{N}$, $j \le m$, and $\mathrm{Im}\,\tau > 0$,
$$g_j^{[m,p]\,\ast}(\tau + 1) =
e^{\frac{\pi i}{2m+1}(p + \frac{2m+1}{2})^2 - \frac{\pi i}{2m}(j + m)^2}
g_j^{[m,p]\,\ast}(\tau).$$ -/
theorem prop_10_1_part2 {m : ℕ} (hm : 0 < m) (p : ℕ) {j : ℕ} (hjm : j ≤ m)
    {τ : ℂ} (hτ : 0 < τ.im) :
    g_j m p j (τ + 1) =
      cexp (π * I / (2 * m + 1) * ((p : ℂ) + (2 * m + 1) / 2) ^ 2 -
          π * I / (2 * m) * ((j : ℂ) + m) ^ 2) *
        g_j m p j τ := by
  have hm_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m1_C : (2 * (m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * m + 1).ne'
  rw [g_j_def, g_j_def]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hT := prop_9_3_part2_ii hm p hτ
    rw [eq_10_1 m p 0 (Nat.zero_le m) τ] at hT
    rw [hT, ← mul_assoc]
    have heq :
        cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * (-1 : ℂ) ^ (0 + p) =
          cexp (π * I / (2 * m + 1) * ((p : ℂ) + (2 * m + 1) / 2) ^ 2 -
            π * I / (2 * m) * ((0 : ℂ) + m) ^ 2) := by
      rw [← exp_pi_I_mul_nat (0 + p), ← Complex.exp_add]
      refine cexp_eq_cexp_of_add_int (0 : ℤ) ?_
      push_cast
      field_simp [hm_C, h2m1_C]
      ring
    rw [Nat.cast_zero, heq]
  · rcases lt_or_eq_of_le hjm with hj_lt | rfl
    · have hT := prop_9_3_part2_i hm p hj0 hj_lt hτ
      rw [eq_10_1 m p j hjm τ] at hT
      rw [hT, ← mul_assoc]
      have heq :
          cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4 - π * I / (2 * m) * j ^ 2) *
              (-1 : ℂ) ^ (j + p) =
            cexp (π * I / (2 * m + 1) * ((p : ℂ) + (2 * m + 1) / 2) ^ 2 -
              π * I / (2 * m) * ((j : ℂ) + m) ^ 2) := by
        rw [← exp_pi_I_mul_nat (j + p), ← Complex.exp_add]
        refine cexp_eq_cexp_of_add_int j ?_
        push_cast
        field_simp [hm_C, h2m1_C]
        ring
      rw [heq]
    · have hT := prop_9_3_part2_iii hm p hτ
      rw [eq_10_1 j p j le_rfl τ] at hT
      rw [hT, ← mul_assoc]
      have heq :
          cexp (π * I / (2 * j + 1) * p ^ 2 + π * I / 4 - π * I * j / 2) * (-1 : ℂ) ^ (j + p) =
            cexp (π * I / (2 * j + 1) * ((p : ℂ) + (2 * j + 1) / 2) ^ 2 -
              π * I / (2 * j) * ((j : ℂ) + j) ^ 2) := by
        rw [← exp_pi_I_mul_nat (j + p), ← Complex.exp_add]
        refine cexp_eq_cexp_of_add_int (j : ℤ) ?_
        push_cast
        field_simp [hm_C, h2m1_C]
        ring
      rw [heq]

end Papers.arxiv_2210_02280
