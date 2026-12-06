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

public import Papers.arxiv_2210_02280.IndefiniteComponents

import Papers.arxiv_2210_02280.MockThetaProp71

/-!
# Indefinite Components $G^{(i)}$ and Coefficients $g_k^{(i)}$ (Sections 9.1--9.2)

This module defines the functions $G^{(i)[m,p]\,\ast}(\tau, z)$ and their indefinite theta-series
coefficients $g_k^{(i)[m,p]\,\ast}(\tau)$, proves summability of the block coefficients, and
establishes the $S$- and $T$-transformations of $G^{(i)[m,p]\,\ast}(\tau, z)$ in
Minoru Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v1`).

## Main declarations

- `G1`, `G2`: $G^{(i)[m,p]\,\ast} = \Xi^{(i)[m,p]\,\ast} - \Upsilon^{(i)[m,p]\,\ast}$.
- `indBlock2Coeff`, `indBlock1Coeff`, `summable_indBlock2Coeff`, `summable_indBlock1Coeff`:
  scalar $(j, r, k)$-coefficients and absolute $j$-summability on $\mathbb{H}$.
- `g1_k`, `g2_k`: explicit indefinite components $g_k^{(i)[m,p]\,\ast}(\tau)$ for $0 \le k \le m$
  (using the repaired trailing range $-p < r < p$ at $k = m$ matching Proposition 7.1).
- `prop_9_1_part1`, `prop_9_1_part2`, `prop_9_2`: Propositions 9.1 and 9.2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`), Sections
9.1--9.2, lines 4397--4547, together with the explicit coefficient formulas in Section 9.3
(Proposition 9.4).

## Formalization Notes

None in this module (`g1_k` and `g2_k` incorporate the repaired `-p < r < p` trailing range
matching Proposition 7.1; see `IndefiniteComponentsS10` and `Errata`).
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-- $G^{(1)[m,p]\,\ast}(\tau, z) := \Xi^{(1)[m,p]\,\ast}(\tau, z) -
\Upsilon^{(1)[m,p]\,\ast}(\tau, z)$. -/
noncomputable def G1 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  Xi1 m p τ z - Upsilon1 m p τ z

theorem G1_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    G1 m p τ z = Xi1 m p τ z - Upsilon1 m p τ z := by
  rfl

/-- $G^{(2)[m,p]\,\ast}(\tau, z) := \Xi^{(2)[m,p]\,\ast}(\tau, z) -
\Upsilon^{(2)[m,p]\,\ast}(\tau, z)$. -/
noncomputable def G2 (m : ℕ) (p : ℤ) (τ z : ℂ) : ℂ :=
  Xi2 m p τ z - Upsilon2 m p τ z

theorem G2_def (m : ℕ) (p : ℤ) (τ z : ℂ) :
    G2 m p τ z = Xi2 m p τ z - Upsilon2 m p τ z := by
  rfl

/-- Scalar $(j, r, k)$-coefficient of $[\theta_{k,m} + \theta_{-k,m}](\tau, z)$ from the
strict specialization block ($0 < k < m$, $0 \le r < j$ vs. $j \le r < 0$). -/
noncomputable def indBlock2Coeff (eps : ℂ) (m : ℕ) (p : ℤ) (τ : ℂ) (j r k : ℤ) : ℂ :=
  eps ^ k * (-1 : ℂ) ^ j *
    cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
      (4 * m)))

theorem indBlock2Coeff_def (eps : ℂ) (m : ℕ) (p : ℤ) (τ : ℂ) (j r k : ℤ) :
    indBlock2Coeff eps m p τ j r k =
      eps ^ k * (-1 : ℂ) ^ j *
        cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
          ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) /
          (4 * m))) := by
  rfl

/-- Scalar $(j, r, k)$-coefficient of $[\theta_{k,m} + \theta_{-k,m}](\tau, z)$ from the
inclusive specialization block ($0 \le k \le m$, $0 \le r \le j$ vs. $j < r < 0$). -/
noncomputable def indBlock1Coeff (eps : ℂ) (m : ℕ) (p : ℤ) (τ : ℂ) (j r k : ℤ) : ℂ :=
  eps ^ k * (-1 : ℂ) ^ j *
    cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
      ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
    cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * p) ^ 2) /
      (4 * m)))

theorem indBlock1Coeff_def (eps : ℂ) (m : ℕ) (p : ℤ) (τ : ℂ) (j r k : ℤ) :
    indBlock1Coeff eps m p τ j r k =
      eps ^ k * (-1 : ℂ) ^ j *
        cexp (2 * π * I * τ * (((m : ℂ) + 1 / 2) *
          ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2)) *
        cexp (2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * p) ^ 2) /
          (4 * m))) := by
  rfl

private lemma summable_exp_neg_quad_abs_coeff {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable fun j : ℤ ↦
      ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  let c : ℝ := a / 2
  have hc : 0 < c := half_pos ha
  have hbase : Summable fun j : ℤ ↦ (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) :=
    (summable_exp_neg_quad_abs hc B).mul_left (1 / c + 2)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
    rw [hjabs]; nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
  have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
    have := Real.add_one_le_exp (c * (j : ℝ) ^ 2); rw [le_div_iff₀ hc]; linarith
  have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
  have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
    calc
      ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
      _ ≤ (j : ℝ) ^ 2 + 2 := h1
      _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
      _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
  calc
    ((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|)
      ≤ ((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
          Real.exp (-a * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by gcongr
    _ = (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring

private lemma norm_cexp_two_pi_I_mul_real (τ : ℂ) (x : ℝ) :
    ‖cexp (2 * π * I * τ * (x : ℂ))‖ = Real.exp (-2 * π * τ.im * x) := by
  rw [Complex.norm_exp, show 2 * π * I * τ * (x : ℂ) = (((2 * π * x : ℝ) : ℂ) * τ) * I by
    push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
  ring_nf

private lemma indBlockCoeff_norm_le {eps : ℂ} (heps : eps = 1 ∨ eps = -1)
    {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) (hk0 : 0 ≤ k)
    (hkm : k ≤ m) :
    ∃ D B : ℝ, ∀ j r : ℤ, |r| ≤ |j| →
      ‖indBlock2Coeff eps m p τ j r k‖ ≤
          D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) ∧
        ‖indBlock1Coeff eps m p τ j r k‖ ≤
          D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := 1 / 2 + 2 * (p : ℝ) * m / (2 * m + 1)
  let M : ℝ := |(p : ℝ)| + 1
  let B : ℝ := 2 * π * τ.im * (2 * (m + 1 / 2) * |c| + 2 * m * M)
  let D : ℝ := Real.exp (2 * π * τ.im * (m * M ^ 2))
  refine ⟨D, B, fun j r hr ↦ ?_⟩
  have heps_n : ‖eps ^ k‖ = 1 := by rw [norm_zpow]; rcases heps with rfl | rfl <;> simp
  have hneg1 : ‖(-1 : ℂ) ^ j‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have bound_aux (s : ℝ) (hs : |s| ≤ m) :
      Real.exp (-2 * π * τ.im * ((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
          (2 * m * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m))) ≤
        D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
    have hr_abs : |(r : ℝ)| ≤ |(j : ℝ)| := by exact_mod_cast hr
    have hquad_tri :
        |2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p| ≤ 2 * m * (|(j : ℝ)| + M) := by
      have h1 : |2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p| ≤
          |2 * (m : ℝ) * (r : ℝ)| + |m + s + 2 * (m : ℝ) * p| := by
        rw [show 2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p =
          2 * m * r + (m + s + 2 * m * p) by ring]
        exact abs_add_le _ _
      have h2 : |2 * (m : ℝ) * (r : ℝ)| ≤ 2 * m * |(j : ℝ)| := by
        rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hm0)]; gcongr
      have h3 : |m + s + 2 * (m : ℝ) * p| ≤ 2 * m * M := by
        have hms : |m + s| ≤ 2 * m := by
          have := abs_add_le (m : ℝ) s; rw [abs_of_pos hm0] at this; linarith
        have hmp : |2 * (m : ℝ) * p| = 2 * m * |(p : ℝ)| := by
          rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hm0)]
        have htri := abs_add_le (m + s) (2 * (m : ℝ) * p)
        dsimp [M]; linarith
      linarith
    have hsq_bound :
        (2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m) ≤
          m * (|(j : ℝ)| + M) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hquad_tri 2
      rw [sq_abs] at hsq
      calc
        (2 * (m : ℝ) * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m)
          ≤ (2 * m * (|(j : ℝ)| + M)) ^ 2 / (4 * m) := by gcongr
        _ = m * (|(j : ℝ)| + M) ^ 2 := by field_simp [hm0.ne']; ring
    have hjc : (j : ℝ) ^ 2 - 2 * |c| * |(j : ℝ)| ≤ ((j : ℝ) + c) ^ 2 := by
      have htri0 : -(|c| * |(j : ℝ)|) ≤ c * (j : ℝ) := by
        rw [← abs_mul]; exact (abs_le.mp le_rfl).1
      have hsqc : (0 : ℝ) ≤ c ^ 2 := sq_nonneg c
      have hexp : ((j : ℝ) + c) ^ 2 = (j : ℝ) ^ 2 + 2 * (c * (j : ℝ)) + c ^ 2 := by ring
      linarith
    have hA_ge :
        (1 / 2 : ℝ) * (j : ℝ) ^ 2 - (2 * (m + 1 / 2) * |c| + 2 * m * M) * |(j : ℝ)| - m * M ^ 2 ≤
          (m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
            (2 * m * ((r : ℝ) + 1 / 2) + s + 2 * m * p) ^ 2 / (4 * m) := by
      have h1 := mul_le_mul_of_nonneg_left hjc (by positivity : (0 : ℝ) ≤ m + 1 / 2)
      have h2 : m * (|(j : ℝ)| + M) ^ 2 =
          m * (j : ℝ) ^ 2 + 2 * m * M * |(j : ℝ)| + m * M ^ 2 := by
        rw [add_sq, sq_abs]; ring
      linarith
    rw [← Real.exp_add, Real.exp_le_exp]
    have hm1 := mul_le_mul_of_nonneg_left hA_ge (by positivity : 0 ≤ 2 * π * τ.im)
    dsimp [B]; linarith
  have hn2 : ‖indBlock2Coeff eps m p τ j r k‖ =
      Real.exp (-2 * π * τ.im * ((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
        (2 * m * ((r : ℝ) + 1 / 2) + k + 2 * m * p) ^ 2 / (4 * m))) := by
    rw [indBlock2Coeff_def, norm_mul, norm_mul, norm_mul, heps_n, hneg1, one_mul, one_mul,
      ← Complex.norm_mul, ← Complex.exp_add]
    have hexp :
        2 * π * I * τ * (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2) +
          2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) + k + 2 * m * p) ^ 2) / (4 * m)) =
        2 * π * I * τ * ((((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
          (2 * m * ((r : ℝ) + 1 / 2) + k + 2 * m * p) ^ 2 / (4 * m) : ℝ) : ℂ)) := by
      dsimp [c]; push_cast; ring
    rw [hexp, norm_cexp_two_pi_I_mul_real]
  have hn1 : ‖indBlock1Coeff eps m p τ j r k‖ =
      Real.exp (-2 * π * τ.im * ((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
        (2 * m * ((r : ℝ) + 1 / 2) + (-k : ℤ) + 2 * m * p) ^ 2 / (4 * m))) := by
    rw [indBlock1Coeff_def, norm_mul, norm_mul, norm_mul, heps_n, hneg1, one_mul, one_mul,
      ← Complex.norm_mul, ← Complex.exp_add]
    have hexp :
        2 * π * I * τ * (((m : ℂ) + 1 / 2) * ((j : ℂ) + 1 / 2 + 2 * p * m / (2 * m + 1)) ^ 2) +
          2 * π * I * τ * (-((2 * (m : ℂ) * ((r : ℂ) + 1 / 2) - k + 2 * m * p) ^ 2) / (4 * m)) =
        2 * π * I * τ * ((((m + 1 / 2) * ((j : ℝ) + c) ^ 2 -
          (2 * m * ((r : ℝ) + 1 / 2) + ((-k : ℤ) : ℝ) + 2 * m * p) ^ 2 / (4 * m) : ℝ) : ℂ)) := by
      dsimp [c]; push_cast; ring
    rw [hexp, norm_cexp_two_pi_I_mul_real]
  have hks : |(k : ℝ)| ≤ m := by rw [abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hkm
  have hnks : |((-k : ℤ) : ℝ)| ≤ m := by
    push_cast; rw [abs_neg, abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hkm
  exact ⟨hn2 ▸ bound_aux (k : ℝ) hks, hn1 ▸ bound_aux ((-k : ℤ) : ℝ) hnks⟩

private lemma summable_indBlock_of_bound {τ : ℂ} (hτ : 0 < τ.im) (D B : ℝ)
    (Rpos Rneg : ℤ → Finset ℤ) (coeff : ℤ → ℤ → ℂ)
    (hcard_pos : ∀ j : ℤ, 0 ≤ j → (Rpos j).card ≤ j.natAbs + 1 ∧ Rneg j = ∅)
    (hcard_neg : ∀ j : ℤ, j < 0 → (Rneg j).card ≤ j.natAbs + 1 ∧ Rpos j = ∅)
    (hb : ∀ j r : ℤ, (r ∈ Rpos j ∨ r ∈ Rneg j) →
      ‖coeff j r‖ ≤ max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :
    Summable fun j : ℤ ↦ (∑ r ∈ Rpos j, coeff j r) - ∑ r ∈ Rneg j, coeff j r := by
  have hbase := (summable_exp_neg_quad_abs_coeff (a := π * τ.im) (by positivity) B).mul_left
    (max D 0)
  refine Summable.of_norm (hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  have hsum_le (R : Finset ℤ) (hR : ∀ r ∈ R,
      ‖coeff j r‖ ≤ max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :
      ‖∑ r ∈ R, coeff j r‖ ≤
        (R.card : ℝ) * (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ R, ‖coeff j r‖
        ≤ ∑ _r ∈ R, (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :=
          Finset.sum_le_sum hR
      _ = _ := by simp [nsmul_eq_mul]
  by_cases hj : 0 ≤ j
  · obtain ⟨hc, he⟩ := hcard_pos j hj
    rw [he, Finset.sum_empty, sub_zero]
    have hc' : ((Rpos j).card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    calc
      ‖∑ r ∈ Rpos j, coeff j r‖
        ≤ ((Rpos j).card : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :=
          hsum_le (Rpos j) fun r hr ↦ hb j r (Or.inl hr)
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = max D 0 * (((j.natAbs + 1 : ℕ) : ℝ) *
            Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by ring
  · obtain ⟨hc, he⟩ := hcard_neg j (not_le.mp hj)
    rw [he, Finset.sum_empty, zero_sub, norm_neg]
    have hc' : ((Rneg j).card : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    calc
      ‖∑ r ∈ Rneg j, coeff j r‖
        ≤ ((Rneg j).card : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) :=
          hsum_le (Rneg j) fun r hr ↦ hb j r (Or.inr hr)
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (max D 0 * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = max D 0 * (((j.natAbs + 1 : ℕ) : ℝ) *
            Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by ring

/-- Single-$k$ outer $j$-summability of `indBlock2Coeff` for $0 \le k \le m$. -/
theorem summable_indBlock2Coeff {eps : ℂ} (heps : eps = 1 ∨ eps = -1)
    {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) (hk0 : 0 ≤ k)
    (hkm : k ≤ m) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff eps m p τ j r k) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff eps m p τ j r k := by
  obtain ⟨D, B, hDB⟩ := indBlockCoeff_norm_le heps hm p hτ k hk0 hkm
  refine summable_indBlock_of_bound hτ D B
    (fun j ↦ Finset.Ico 0 j) (fun j ↦ Finset.Ico j 0) (fun j r ↦ indBlock2Coeff eps m p τ j r k)
    (fun j hj ↦ ⟨by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega),
      Finset.Ico_eq_empty (by omega)⟩)
    (fun j hj ↦ ⟨by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega),
      Finset.Ico_eq_empty (by omega)⟩) ?_
  intro j r hr
  simp only [Finset.mem_Ico] at hr
  have hrj : |r| ≤ |j| := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (by omega)]; exact h2.le
    · rw [abs_of_neg h2, abs_of_neg (by omega)]; omega
  exact (hDB j r hrj).1.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.exp_pos _).le)

/-- Single-$k$ outer $j$-summability of `indBlock1Coeff` for $0 \le k \le m$. -/
theorem summable_indBlock1Coeff {eps : ℂ} (heps : eps = 1 ∨ eps = -1)
    {m : ℕ} (hm : 0 < m) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) (hk0 : 0 ≤ k)
    (hkm : k ≤ m) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff eps m p τ j r k) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff eps m p τ j r k := by
  obtain ⟨D, B, hDB⟩ := indBlockCoeff_norm_le heps hm p hτ k hk0 hkm
  refine summable_indBlock_of_bound hτ D B
    (fun j ↦ Finset.Icc 0 j) (fun j ↦ Finset.Ioo j 0) (fun j r ↦ indBlock1Coeff eps m p τ j r k)
    (fun j hj ↦ ⟨by rw [Int.card_Icc]; exact Int.toNat_le.mpr (by omega),
      Finset.Ioo_eq_empty (by omega)⟩)
    (fun j hj ↦ ⟨by rw [Int.card_Ioo]; exact Int.toNat_le.mpr (by omega),
      Finset.Icc_eq_empty (by omega)⟩) ?_
  intro j r hr
  simp only [Finset.mem_Icc, Finset.mem_Ioo] at hr
  have hrj : |r| ≤ |j| := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (by omega)]; exact h2
    · rw [abs_of_neg h2, abs_of_neg (by omega)]; omega
  exact (hDB j r hrj).2.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (Real.exp_pos _).le)

/-- The indefinite modular form component $g_k^{(1)[m,p]\,\ast}(\tau)$ for $0 \le k \le m$. -/
noncomputable def g1_k (m p k : ℕ) (τ : ℂ) : ℂ :=
  if k = 0 then
    -(∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r 0) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r 0)) -
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))
  else if k < m then
    -(∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff (-1) m p τ j r k) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff (-1) m p τ j r k)) -
      (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r k)) -
      thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
          (-1 : ℂ) ^ k * cexp (2 * π * I * τ *
            (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))
  else if k = m then
    -(∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r m) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r m)) -
      (1 / 2 : ℂ) * (-1 : ℂ) ^ m *
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))
  else 0

theorem g1_k_zero (m p : ℕ) (τ : ℂ) :
    g1_k m p 0 τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r 0) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r 0)) -
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
  simp [g1_k]

theorem g1_k_pos_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (p : ℕ) (τ : ℂ) :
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
              (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) := by
  simp [g1_k, hk0.ne', hkm]

theorem g1_k_self {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    g1_k m p m τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff (-1) m p τ j r m) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff (-1) m p τ j r m)) -
        (1 / 2 : ℂ) * (-1 : ℂ) ^ m *
          thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  simp [g1_k, hm.ne']

/-- The indefinite modular form component $g_k^{(2)[m,p]\,\ast}(\tau)$ for $0 \le k \le m$. -/
noncomputable def g2_k (m p k : ℕ) (τ : ℂ) : ℂ :=
  if k = 0 then
    -(-1 : ℂ) ^ p * (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r 0) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r 0)) -
      (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2))
  else if k < m then
    -(-1 : ℂ) ^ p * (∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff 1 m p τ j r k) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff 1 m p τ j r k)) -
      (-1 : ℂ) ^ p * (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r k) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r k)) -
      (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
          cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2))
  else if k = m then
    -(-1 : ℂ) ^ p * (∑' j : ℤ,
        ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r m) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r m)) -
      (1 / 2 : ℂ) * (-1 : ℂ) ^ p *
        thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
        ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2))
  else 0

theorem g2_k_zero (m p : ℕ) (τ : ℂ) :
    g2_k m p 0 τ =
      -(-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r 0) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r 0)) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-(m : ℂ) * (r + 1 / 2) ^ 2)) := by
  simp [g2_k]

theorem g2_k_pos_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) (p : ℕ) (τ : ℂ) :
    g2_k m p k τ =
      -(-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j, indBlock2Coeff 1 m p τ j r k) -
            ∑ r ∈ Finset.Ico j (0 : ℤ), indBlock2Coeff 1 m p τ j r k)) -
        (-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r k) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r k)) -
        (-1 : ℂ) ^ p * thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioc (-(p : ℤ)) p,
            cexp (2 * π * I * τ * (-(1 : ℂ) / (4 * m) * (m * (2 * r - 1) + k) ^ 2)) := by
  simp [g2_k, hk0.ne', hkm]

theorem g2_k_self {m : ℕ} (hm : 0 < m) (p : ℕ) (τ : ℂ) :
    g2_k m p m τ =
      -(-1 : ℂ) ^ p * (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, indBlock1Coeff 1 m p τ j r m) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), indBlock1Coeff 1 m p τ j r m)) -
        (1 / 2 : ℂ) * (-1 : ℂ) ^ p *
          thetaMinus (2 * m * p + (m + 1 / 2) : ℝ) ((m : ℝ) + 1 / 2) τ 0 *
          ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-(m : ℂ) * r ^ 2)) := by
  simp [g2_k, hm.ne']

/-- **Proposition 9.1, part 1** (`\label{m1:prop:2022-923a}`, Eq. `\label{m1:eqn:2022-923b1}`):
for $m \in \mathbb{N}_+$, $p \in \mathbb{N}$, $\mathrm{Im}\,\tau > 0$, and
$\theta_{0,\frac12}(\tau, z) \neq 0$,
$$G^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
\frac{(-i\tau)^{3/2}}{\sqrt{2m+1}} e^{\frac{\pi i m}{2\tau} z^2}
\sum_{p'=0}^{2m} e^{-\frac{2\pi i}{2m+1} p p'} G^{(1)[m,p']\,\ast}(\tau, z).$$ -/
theorem prop_9_1_part1 {m : ℕ} (hm : 0 < m) (p : ℕ) {τ z : ℂ}
    (hτ : 0 < τ.im) (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    G1 m p (-1 / τ) (z / τ) =
      (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          cexp (-2 * π * I * p * p' / (2 * m + 1)) * G1 m p' τ z := by
  rw [G1_def, lemma_8_2_part1 hm p hτ hz, lemma_8_3_part1 m p hτ hz, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [G1_def]
  push_cast
  ring

/-- **Proposition 9.1, part 2** (`\label{m1:prop:2022-923a}`, Eq. `\label{m1:eqn:2022-1004a}`):
for $m \in \mathbb{N}_+$ and $p \in \mathbb{N}$,
$$G^{(1)[m,p]\,\ast}(\tau + 1, z) = e^{\frac{\pi i}{2m+1} p^2 + \frac{\pi i}{4}}
G^{(2)[m,p]\,\ast}(\tau, z).$$ -/
theorem prop_9_1_part2 {m : ℕ} (hm : 0 < m) (p : ℕ) (τ z : ℂ) :
    G1 m p (τ + 1) z =
      cexp (π * I / (2 * m + 1) * p ^ 2 + π * I / 4) * G2 m p τ z := by
  rw [G1_def, lemma_8_2_part2 hm p τ z, lemma_8_3_part2 m p τ z, G2_def]
  push_cast
  ring

/-- **Proposition 9.2** (`\label{m1:prop:2022-923b}`, Eq. `\label{m1:eqn:2022-923b2}`): for
$m \in \mathbb{N}_+$, $\ell \in \mathbb{N}$ with $\ell \le 2m$, $\mathrm{Im}\,\tau > 0$, and
$\theta_{0,\frac12}(\tau, z) \neq 0$,
$$\sum_{p=0}^{2m} e^{\frac{2\pi i}{2m+1} p \ell}
G^{(1)[m,p]\,\ast}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
(-i\tau)^{3/2} \sqrt{2m+1} \, e^{\frac{\pi i m}{2\tau} z^2} G^{(1)[m,\ell]\,\ast}(\tau, z).$$ -/
theorem prop_9_2 {m : ℕ} (hm : 0 < m) {l : ℕ} (hl : l ≤ 2 * m) {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : thetaPlus 0 (1 / 2) τ z ≠ 0) :
    (∑ p ∈ Finset.range (2 * m + 1),
        cexp (2 * π * I * p * l / (2 * m + 1)) * G1 m p (-1 / τ) (z / τ)) =
      (-I * τ) ^ (3 / 2 : ℂ) * (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) * G1 m l τ z := by
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hsqrt_ne : (Real.sqrt (2 * m + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2m1_pos).ne'
  have hsub :
      (∑ p ∈ Finset.range (2 * m + 1),
          cexp (2 * π * I * p * l / (2 * m + 1)) * G1 m p (-1 / τ) (z / τ)) =
        (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ∑ p' ∈ Finset.range (2 * m + 1),
            (∑ p ∈ Finset.range (2 * m + 1),
              cexp (2 * π * I * p * ((l : ℤ) - (p' : ℤ)) / (2 * m + 1))) * G1 m p' τ z := by
    have h1 :
        (∑ p ∈ Finset.range (2 * m + 1),
            cexp (2 * π * I * p * l / (2 * m + 1)) * G1 m p (-1 / τ) (z / τ)) =
          ∑ p ∈ Finset.range (2 * m + 1),
            ((-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
              cexp (π * I * m * z ^ 2 / (2 * τ))) *
              ∑ p' ∈ Finset.range (2 * m + 1),
                cexp (2 * π * I * p * ((l : ℤ) - (p' : ℤ)) / (2 * m + 1)) * G1 m p' τ z := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [prop_9_1_part1 hm p hτ hz,
        mul_left_comm (cexp (2 * π * I * p * l / (2 * m + 1)))]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      have hexp :
          cexp (2 * π * I * p * l / (2 * m + 1)) * cexp (-2 * π * I * p * p' / (2 * m + 1)) =
            cexp (2 * π * I * p * ((l : ℤ) - (p' : ℤ)) / (2 * m + 1)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_assoc (cexp _), hexp]
    rw [h1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [← Finset.sum_mul]
  rw [hsub]
  have horth : ∀ p' ∈ Finset.range (2 * m + 1),
      (∑ p ∈ Finset.range (2 * m + 1),
        cexp (2 * π * I * p * ((l : ℤ) - (p' : ℤ)) / (2 * m + 1))) =
        if p' = l then (2 * (m : ℂ) + 1) else 0 := by
    intro p' hp'
    rw [Finset.mem_range] at hp'
    have h := sum_range_cexp_orthog (M := 2 * m + 1) (by omega) ((l : ℤ) - (p' : ℤ))
    have hmod : (((l : ℤ) - (p' : ℤ)) % ((2 * m + 1 : ℕ) : ℤ) = 0) ↔ p' = l := by
      constructor
      · intro hm0
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hm0
        have hq0 : q = 0 := by
          rcases lt_trichotomy q 0 with hqn | rfl | hqp
          · have : ((2 * m + 1 : ℕ) : ℤ) * q ≤ -((2 * m + 1 : ℕ) : ℤ) := by nlinarith
            omega
          · rfl
          · have : ((2 * m + 1 : ℕ) : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) * q := by nlinarith
            omega
        rw [hq0, mul_zero] at hq
        omega
      · rintro rfl; simp
    have h2m1_cast : ((2 * m + 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 := by push_cast; ring
    have hcast : (((l : ℤ) - (p' : ℤ) : ℤ) : ℂ) = ((l : ℤ) : ℂ) - ((p' : ℤ) : ℂ) := by
      push_cast; ring
    rw [hcast, h2m1_cast] at h
    rw [h]
    simp only [hmod]
  rw [Finset.sum_congr rfl fun p' hp' ↦ by rw [horth p' hp']]
  rw [Finset.sum_eq_single l (fun p' _ hne ↦ by simp [hne])
    (fun hl_not ↦ absurd (Finset.mem_range.mpr (by omega)) hl_not)]
  simp only [↓reduceIte]
  have hsq : (Real.sqrt (2 * m + 1) : ℂ) ^ 2 = 2 * (m : ℂ) + 1 := by
    exact_mod_cast Real.sq_sqrt h2m1_pos.le
  calc
    (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) * ((2 * (m : ℂ) + 1) * G1 m l τ z)
      = (-I * τ) ^ (3 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ((Real.sqrt (2 * m + 1) : ℂ) ^ 2 * G1 m l τ z) := by rw [hsq]
    _ = (-I * τ) ^ (3 / 2 : ℂ) * (Real.sqrt (2 * m + 1) : ℂ) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) * G1 m l τ z := by
        field_simp [hsqrt_ne]

end Papers.arxiv_2210_02280
