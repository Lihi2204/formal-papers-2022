module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.PrelimIdentities

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double Delayed Arithmetic Mean and Kernel Integral Identities

This module establishes the algebraic, trigonometric, and integral representations for double
Cesàro, second-type delayed, and even-type delayed arithmetic means in `arXiv:2203.01989`:

1. **Sequence Delayed-Mean Identities (eqs. (1)–(3) & Section 5)**: specialization of the
   general double delayed arithmetic mean `seqDelayedMean U m k n l` to `(k, l) = (1, 1)`,
   `(m, n) = (0, 0)`, first-type `(m, n)`, second-type `(2m, 2n)`, and general even-type
   `(rm, qn)`.
2. **Kernel Trigonometric Identities (eqs. (4), (6) & Section 5)**: half-angle sine form of
   `doubleFejerKernel`, linear combination expansion of `evenDelayedKernel` and
   `secondDelayedKernel` in terms of `doubleFejerKernel`.
3. **Integral Representations and Kernel Normalization (eqs. (5), (11), (12) & Section 5)**:
   representation of `doubleFourierCesaroMean`, `doubleFourierDelayedMean`, `evenApproxErr`, and
   `approxErr` via `hSymm` and `phiDiff` against `doubleFejerKernel`, `evenDelayedKernel`, and
   `secondDelayedKernel`, together with exact kernel mass formulas.

## Main declarations

* `seqDelayedMean_one_one`, `seqDelayedMean_zero_zero`, `seqDelayedMean_first_type`,
  `seqDelayedMean_second_type`, `seqDelayedMean_even_type`: sequence identities (1)–(3) and
  Section 5.
* `doubleFejerKernel_eq_sin_sq`, `evenDelayedKernel_eq_linComb`,
  `secondDelayedKernel_eq_evenDelayedKernel`, `secondDelayedKernel_eq_linComb`: kernel
  trigonometric identities (4) and (6).
* `doubleFourierCesaroMean_eq_integral`, `doubleFourierDelayedMean_even_eq_integral`,
  `doubleFourierDelayedMean_second_eq_integral`: integral representations (5) and Section 5.
* `integral_doubleFejerKernel_eq_pi_sq_div_four`,
  `integral_evenDelayedKernel_eq_mn_pi_sq_div_four`,
  `integral_secondDelayedKernel_eq_pi_sq_div_four`, `evenApproxErr_eq_integral`,
  `approxErr_eq_integral`, `shiftDiff2D_evenApproxErr_eq_integral`: kernel mass (11) and
  approximation error integral representation (12).

## Source correspondence

Corresponds to Section 2 (eqs. (1)–(6), lines 237–362), equation (11) (lines 641–645), equation
(12) (lines 647–655), and Section 5 (lines 1915–1935) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Sequence Delayed-Mean Identities (eqs. (1)–(3) & Section 5) -/

private lemma sum_Iic_succ_sub (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), f k) - (∑ k ∈ Finset.range m, f k) = f m := by
  rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- For `k = l = 1`, `seqDelayedMean U m 1 n 1 = U m n` (recovering the partial sum). -/
theorem seqDelayedMean_one_one (U : ℕ → ℕ → ℝ) (m n : ℕ) :
    seqDelayedMean U m 1 n 1 = U m n := by
  rw [seqDelayedMean_def]
  simp only [Nat.cast_one, div_one]
  have hm0 : (0 : ℤ) ≤ (m : ℤ) + 1 - 1 := by omega
  have hn0 : (0 : ℤ) ≤ (n : ℤ) + 1 - 1 := by omega
  have htoNat_m : ((m : ℤ) + 1 - 1).toNat = m := by omega
  have htoNat_n : ((n : ℤ) + 1 - 1).toNat = n := by omega
  have h1 : (1 + (m : ℝ)) * (1 + (n : ℝ)) *
      seqCesaroMean U ((m : ℤ) + 1 - 1) ((n : ℤ) + 1 - 1) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), U k l := by
    rw [seqCesaroMean_def]; split_ifs; swap; · exact False.elim (by tauto)
    rw [htoNat_m, htoNat_n]
    have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne1, hne2]; ring
  have h2 : (1 + (m : ℝ)) * (n : ℝ) *
      seqCesaroMean U ((m : ℤ) + 1 - 1) ((n : ℤ) - 1) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range n, U k l := by
    rcases n with _ | n'
    · simp
    · have hn'0 : (0 : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) - 1 := by omega
      have htoNat_n' : (((n' + 1 : ℕ) : ℤ) - 1).toNat = n' := by omega
      rw [seqCesaroMean_def]; split_ifs; swap; · exact False.elim (by tauto)
      rw [htoNat_m, htoNat_n']
      have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
  have h3 : (m : ℝ) * (1 + (n : ℝ)) *
      seqCesaroMean U ((m : ℤ) - 1) ((n : ℤ) + 1 - 1) =
      ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range (n + 1), U k l := by
    rcases m with _ | m'
    · simp
    · have hm'0 : (0 : ℤ) ≤ ((m' + 1 : ℕ) : ℤ) - 1 := by omega
      have htoNat_m' : (((m' + 1 : ℕ) : ℤ) - 1).toNat = m' := by omega
      rw [seqCesaroMean_def]; split_ifs; swap; · exact False.elim (by tauto)
      rw [htoNat_m', htoNat_n]
      have hne1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hne1, hne2]; ring
  have h4 : (((m : ℝ) * (n : ℝ)) / (1 * 1)) *
      seqCesaroMean U ((m : ℤ) - 1) ((n : ℤ) - 1) =
      ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range n, U k l := by
    simp only [mul_one, div_one]
    rcases m with _ | m'
    · simp
    · rcases n with _ | n'
      · simp
      · have hm'0 : (0 : ℤ) ≤ ((m' + 1 : ℕ) : ℤ) - 1 := by omega
        have hn'0 : (0 : ℤ) ≤ ((n' + 1 : ℕ) : ℤ) - 1 := by omega
        have htoNat_m' : (((m' + 1 : ℕ) : ℤ) - 1).toNat = m' := by omega
        have htoNat_n' : (((n' + 1 : ℕ) : ℤ) - 1).toNat = n' := by omega
        rw [seqCesaroMean_def]; split_ifs; swap; · exact False.elim (by tauto)
        rw [htoNat_m', htoNat_n']
        have hne1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((n' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne1, hne2]
  have h12 : (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), U k l) -
      (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range n, U k l) =
      ∑ k ∈ Finset.range (m + 1), U k n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ sum_Iic_succ_sub (U k) n
  have h34 : (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range (n + 1), U k l) -
      (∑ k ∈ Finset.range m, ∑ l ∈ Finset.range n, U k l) =
      ∑ k ∈ Finset.range m, U k n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ sum_Iic_succ_sub (U k) n
  have htop := sum_Iic_succ_sub (fun k ↦ U k n) m
  linarith

/-- For `m = n = 0`, `seqDelayedMean U 0 k 0 l = seqCesaroMean U (k - 1) (l - 1)`. -/
theorem seqDelayedMean_zero_zero (U : ℕ → ℕ → ℝ) (k l : ℕ) :
    seqDelayedMean U 0 k 0 l = seqCesaroMean U ((k : ℤ) - 1) ((l : ℤ) - 1) := by
  rw [seqDelayedMean_def]
  simp

/-- Equation (2): first-type double delayed arithmetic mean (`k = m, l = n`, `m, n ≥ 1`). -/
theorem seqDelayedMean_first_type (U : ℕ → ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    seqDelayedMean U m m n n =
      4 * seqCesaroMean U ((2 * m : ℕ) - 1) ((2 * n : ℕ) - 1) -
      2 * seqCesaroMean U ((2 * m : ℕ) - 1) ((n : ℤ) - 1) -
      2 * seqCesaroMean U ((m : ℤ) - 1) ((2 * n : ℕ) - 1) +
      seqCesaroMean U ((m : ℤ) - 1) ((n : ℤ) - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [seqDelayedMean_def]
  have h2m : ((m : ℤ) + (m : ℤ) - 1) = ((2 * m : ℕ) - 1) := by push_cast; ring
  have h2n : ((n : ℤ) + (n : ℤ) - 1) = ((2 * n : ℕ) - 1) := by push_cast; ring
  rw [h2m, h2n, div_self hm0, div_self hn0, mul_div_mul_comm, div_self hm0, div_self hn0]
  ring

/-- Equation (3): second-type double delayed arithmetic mean (`k = 2m, l = 2n`, `m, n ≥ 1`). -/
theorem seqDelayedMean_second_type (U : ℕ → ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    seqDelayedMean U m (2 * m) n (2 * n) =
      (1 / 4 : ℝ) * (
        9 * seqCesaroMean U ((3 * m : ℕ) - 1) ((3 * n : ℕ) - 1) -
        3 * seqCesaroMean U ((3 * m : ℕ) - 1) ((n : ℤ) - 1) -
        3 * seqCesaroMean U ((m : ℤ) - 1) ((3 * n : ℕ) - 1) +
        seqCesaroMean U ((m : ℤ) - 1) ((n : ℤ) - 1)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [seqDelayedMean_def]
  have h3m : ((m : ℤ) + ((2 * m : ℕ) : ℤ) - 1) = ((3 * m : ℕ) - 1) := by push_cast; ring
  have h3n : ((n : ℤ) + ((2 * n : ℕ) : ℤ) - 1) = ((3 * n : ℕ) - 1) := by push_cast; ring
  rw [h3m, h3n]
  push_cast
  field_simp [hm0, hn0]
  ring

/-- Section 5 (`main.tex:1917`): general even-type double delayed arithmetic mean
`σ_{m, rm; n, qn}` for `m, n, r, q ≥ 1`. -/
theorem seqDelayedMean_even_type (U : ℕ → ℕ → ℝ) {m n r q : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) :
    seqDelayedMean U m (r * m) n (q * n) =
      (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        seqCesaroMean U ((m * (r + 1) : ℕ) - 1) ((n * (q + 1) : ℕ) - 1) -
      (1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
        seqCesaroMean U ((m * (r + 1) : ℕ) - 1) ((n : ℤ) - 1) -
      (1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        seqCesaroMean U ((m : ℤ) - 1) ((n * (q + 1) : ℕ) - 1) +
      (1 / ((r : ℝ) * q)) *
        seqCesaroMean U ((m : ℤ) - 1) ((n : ℤ) - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [seqDelayedMean_def]
  have hmr : ((m : ℤ) + ((r * m : ℕ) : ℤ) - 1) = ((m * (r + 1) : ℕ) - 1) := by push_cast; ring
  have hnq : ((n : ℤ) + ((q * n : ℕ) : ℤ) - 1) = ((n * (q + 1) : ℕ) - 1) := by push_cast; ring
  rw [hmr, hnq]
  push_cast
  field_simp [hm0, hn0, hr0, hq0]

/-! ### 2. Kernel Trigonometric Identities (eqs. (4), (6) & Section 5) -/

private lemma one_sub_cos_eq_two_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2, Real.cos_sq'] at h
  linarith

private lemma cos_sub_cos_eq_two_sin_mul_sin (a b : ℝ) :
    Real.cos a - Real.cos b = 2 * Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
  have h1 := Real.cos_sub ((b + a) / 2) ((b - a) / 2)
  have h2 := Real.cos_add ((b + a) / 2) ((b - a) / 2)
  have ha : (b + a) / 2 - (b - a) / 2 = a := by ring
  have hb : (b + a) / 2 + (b - a) / 2 = b := by ring
  rw [ha] at h1
  rw [hb] at h2
  linarith

/-- Equation (4): half-angle sine form of the double Fejér kernel `F_{m, n}(t₁, t₂)`. -/
theorem doubleFejerKernel_eq_sin_sq (m n : ℕ) (t₁ t₂ : ℝ) :
    doubleFejerKernel m n t₁ t₂ =
      (4 / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        ((Real.sin (((m + 1 : ℕ) : ℝ) * t₁ / 2) * Real.sin (((n + 1 : ℕ) : ℝ) * t₂ / 2)) /
          (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2))) ^ 2 := by
  rw [doubleFejerKernel_def, one_sub_cos_eq_two_sin_sq_half (((m + 1 : ℕ) : ℝ) * t₁),
    one_sub_cos_eq_two_sin_sq_half (((n + 1 : ℕ) : ℝ) * t₂)]
  ring

/-- Linear combination identity expressing `(m * n)⁻¹ * evenDelayedKernel m r n q t₁ t₂` in
terms of `doubleFejerKernel` (Section 5, `main.tex:1917–1934`). -/
theorem evenDelayedKernel_eq_linComb {m n r q : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) (t₁ t₂ : ℝ) :
    (1 / ((m : ℝ) * n)) * evenDelayedKernel m r n q t₁ t₂ =
      (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        doubleFejerKernel (m * (r + 1) - 1) (n * (q + 1) - 1) t₁ t₂ -
      (1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
        doubleFejerKernel (m * (r + 1) - 1) (n - 1) t₁ t₂ -
      (1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        doubleFejerKernel (m - 1) (n * (q + 1) - 1) t₁ t₂ +
      (1 / ((r : ℝ) * q)) *
        doubleFejerKernel (m - 1) (n - 1) t₁ t₂ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hm_sub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by rw [Nat.sub_add_cancel hm]
  have hn_sub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.sub_add_cancel hn]
  have hmr_pos : 0 < m * (r + 1) := Nat.mul_pos hm (Nat.succ_pos r)
  have hnq_pos : 0 < n * (q + 1) := Nat.mul_pos hn (Nat.succ_pos q)
  have hmr_sub : ((m * (r + 1) - 1 + 1 : ℕ) : ℝ) = (m : ℝ) * ((r : ℝ) + 1) := by
    rw [Nat.sub_add_cancel hmr_pos]; push_cast; ring
  have hnq_sub : ((n * (q + 1) - 1 + 1 : ℕ) : ℝ) = (n : ℝ) * ((q : ℝ) + 1) := by
    rw [Nat.sub_add_cancel hnq_pos]; push_cast; ring
  rw [evenDelayedKernel_def, doubleFejerKernel_def, doubleFejerKernel_def,
    doubleFejerKernel_def, doubleFejerKernel_def,
    hm_sub, hn_sub, hmr_sub, hnq_sub]
  have hcos1 : Real.cos ((m : ℝ) * t₁) - Real.cos ((m : ℝ) * ((r : ℝ) + 1) * t₁) =
      2 * Real.sin (((r + 2 : ℕ) : ℝ) * m * t₁ / 2) * Real.sin ((r : ℝ) * m * t₁ / 2) := by
    rw [cos_sub_cos_eq_two_sin_mul_sin]
    congr 2
    · congr 1; push_cast; ring
    · congr 1; ring
  have hcos2 : Real.cos ((n : ℝ) * t₂) - Real.cos ((n : ℝ) * ((q : ℝ) + 1) * t₂) =
      2 * Real.sin (((q + 2 : ℕ) : ℝ) * n * t₂ / 2) * Real.sin ((q : ℝ) * n * t₂ / 2) := by
    rw [cos_sub_cos_eq_two_sin_mul_sin]
    congr 2
    · congr 1; push_cast; ring
    · congr 1; ring
  set D := (4 * Real.sin (t₁ / 2) * Real.sin (t₂ / 2)) ^ 2
  have hcoeff1 : (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
      (1 / (((m : ℝ) * ((r : ℝ) + 1)) * ((n : ℝ) * ((q : ℝ) + 1)))) =
      1 / ((r : ℝ) * q * m * n) := by
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm0, hn0, hr0, hq0, hr1, hq1]
  have hcoeff2 : (1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
      (1 / (((m : ℝ) * ((r : ℝ) + 1)) * (n : ℝ))) = 1 / ((r : ℝ) * q * m * n) := by
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm0, hn0, hr0, hq0, hr1]
  have hcoeff3 : (1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
      (1 / ((m : ℝ) * ((n : ℝ) * ((q : ℝ) + 1)))) = 1 / ((r : ℝ) * q * m * n) := by
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm0, hn0, hr0, hq0, hq1]
  have hcoeff4 : (1 / ((r : ℝ) * q)) * (1 / ((m : ℝ) * n)) = 1 / ((r : ℝ) * q * m * n) := by
    field_simp [hm0, hn0, hr0, hq0]
  set A₁ := 1 - Real.cos ((m : ℝ) * ((r : ℝ) + 1) * t₁)
  set B₁ := 1 - Real.cos ((m : ℝ) * t₁)
  set A₂ := 1 - Real.cos ((n : ℝ) * ((q : ℝ) + 1) * t₂)
  set B₂ := 1 - Real.cos ((n : ℝ) * t₂)
  have hfact : (A₁ * A₂ - A₁ * B₂ - B₁ * A₂ + B₁ * B₂) =
      (Real.cos ((m : ℝ) * t₁) - Real.cos ((m : ℝ) * ((r : ℝ) + 1) * t₁)) *
      (Real.cos ((n : ℝ) * t₂) - Real.cos ((n : ℝ) * ((q : ℝ) + 1) * t₂)) := by
    dsimp only [A₁, B₁, A₂, B₂]; ring
  have hrhs : (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        ((1 / (((m : ℝ) * ((r : ℝ) + 1)) * ((n : ℝ) * ((q : ℝ) + 1)))) * (A₁ * A₂) / D) -
      (1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
        ((1 / (((m : ℝ) * ((r : ℝ) + 1)) * (n : ℝ))) * (A₁ * B₂) / D) -
      (1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
        ((1 / ((m : ℝ) * ((n : ℝ) * ((q : ℝ) + 1)))) * (B₁ * A₂) / D) +
      (1 / ((r : ℝ) * q)) * ((1 / ((m : ℝ) * n)) * (B₁ * B₂) / D) =
      (1 / ((r : ℝ) * q * m * n)) * (A₁ * A₂ - A₁ * B₂ - B₁ * A₂ + B₁ * B₂) / D := by
    have hsplit : (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
          ((1 / (((m : ℝ) * ((r : ℝ) + 1)) * ((n : ℝ) * ((q : ℝ) + 1)))) * (A₁ * A₂) / D) -
        (1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
          ((1 / (((m : ℝ) * ((r : ℝ) + 1)) * (n : ℝ))) * (A₁ * B₂) / D) -
        (1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
          ((1 / ((m : ℝ) * ((n : ℝ) * ((q : ℝ) + 1)))) * (B₁ * A₂) / D) +
        (1 / ((r : ℝ) * q)) * ((1 / ((m : ℝ) * n)) * (B₁ * B₂) / D) =
        ((1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
          (1 / (((m : ℝ) * ((r : ℝ) + 1)) * ((n : ℝ) * ((q : ℝ) + 1))))) * (A₁ * A₂) / D -
        ((1 + 1 / (r : ℝ)) * (1 / (q : ℝ)) *
          (1 / (((m : ℝ) * ((r : ℝ) + 1)) * (n : ℝ)))) * (A₁ * B₂) / D -
        ((1 / (r : ℝ)) * (1 + 1 / (q : ℝ)) *
          (1 / ((m : ℝ) * ((n : ℝ) * ((q : ℝ) + 1))))) * (B₁ * A₂) / D +
        ((1 / ((r : ℝ) * q)) * (1 / ((m : ℝ) * n))) * (B₁ * B₂) / D := by ring
    rw [hsplit, hcoeff1, hcoeff2, hcoeff3, hcoeff4]; ring
  rw [hrhs, hfact, hcos1, hcos2]
  ring

/-- Relation between `secondDelayedKernel` and `evenDelayedKernel` at `r = 2, q = 2`. -/
theorem secondDelayedKernel_eq_evenDelayedKernel (m n : ℕ) (t₁ t₂ : ℝ) :
    secondDelayedKernel m n t₁ t₂ = (1 / ((m : ℝ) * n)) * evenDelayedKernel m 2 n 2 t₁ t₂ := by
  rw [secondDelayedKernel_def, sinProdS_def, evenDelayedKernel_def]
  have h1 : (((2 + 2 : ℕ) : ℝ) * (m : ℝ) * t₁ / 2) = 2 * (m : ℝ) * t₁ := by norm_num; ring
  have h2 : (((2 : ℕ) : ℝ) * (m : ℝ) * t₁ / 2) = (m : ℝ) * t₁ := by norm_num; ring
  have h3 : (((2 + 2 : ℕ) : ℝ) * (n : ℝ) * t₂ / 2) = 2 * (n : ℝ) * t₂ := by norm_num; ring
  have h4 : (((2 : ℕ) : ℝ) * (n : ℝ) * t₂ / 2) = (n : ℝ) * t₂ := by norm_num; ring
  rw [h1, h2, h3, h4]
  norm_num; ring

/-- Equation (6): linear combination identity for `secondDelayedKernel m n`. -/
theorem secondDelayedKernel_eq_linComb {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t₁ t₂ : ℝ) :
    secondDelayedKernel m n t₁ t₂ =
      (1 / 4 : ℝ) * (
        9 * doubleFejerKernel (3 * m - 1) (3 * n - 1) t₁ t₂ -
        3 * doubleFejerKernel (3 * m - 1) (n - 1) t₁ t₂ -
        3 * doubleFejerKernel (m - 1) (3 * n - 1) t₁ t₂ +
        doubleFejerKernel (m - 1) (n - 1) t₁ t₂) := by
  rw [secondDelayedKernel_eq_evenDelayedKernel, evenDelayedKernel_eq_linComb hm hn two_pos two_pos]
  have h3m : m * (2 + 1) - 1 = 3 * m - 1 := by ring_nf
  have h3n : n * (2 + 1) - 1 = 3 * n - 1 := by ring_nf
  rw [h3m, h3n]
  push_cast
  ring

/-! ### 3. 1D Fejér Sum and Integral Representations (eq. (5) & Section 5) -/

private def dirichletTerm (k : ℕ) (θ : ℝ) : ℝ :=
  if k = 0 then 1 / 2 else Real.cos ((k : ℝ) * θ)

private def dirichletKernel (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), dirichletTerm k θ

private lemma two_mul_dirichletTerm_mul_sin (k : ℕ) (θ : ℝ) :
    2 * dirichletTerm k θ * Real.sin (θ / 2) =
      Real.sin (((k : ℝ) + 1 / 2) * θ) -
        (if k = 0 then 0 else Real.sin (((k : ℝ) - 1 / 2) * θ)) := by
  rcases k with _ | k'
  · simp only [dirichletTerm, Nat.cast_zero, zero_add, ↓reduceIte, sub_zero]
    ring_nf
  · simp only [dirichletTerm, Nat.succ_ne_zero, ↓reduceIte]
    have h1 := Real.sin_add ((k' + 1 : ℕ) * θ) (θ / 2)
    have h2 := Real.sin_sub ((k' + 1 : ℕ) * θ) (θ / 2)
    have ha : ((k' + 1 : ℕ) : ℝ) * θ + θ / 2 = (((k' + 1 : ℕ) : ℝ) + 1 / 2) * θ := by ring
    have hb : ((k' + 1 : ℕ) : ℝ) * θ - θ / 2 = (((k' + 1 : ℕ) : ℝ) - 1 / 2) * θ := by ring
    rw [ha] at h1
    rw [hb] at h2
    linarith

private lemma two_mul_dirichletKernel_mul_sin (n : ℕ) (θ : ℝ) :
    2 * dirichletKernel n θ * Real.sin (θ / 2) = Real.sin (((n : ℝ) + 1 / 2) * θ) := by
  induction n with
  | zero =>
    simp only [dirichletKernel, Finset.range_one, Finset.sum_singleton, dirichletTerm,
      Nat.cast_zero, zero_add, ↓reduceIte]
    ring_nf
  | succ n ih =>
    rw [dirichletKernel, Finset.sum_range_succ, ← dirichletKernel]
    have hstep := two_mul_dirichletTerm_mul_sin (n + 1) θ
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hstep
    have hcast : (((n + 1 : ℕ) : ℝ) - 1 / 2) * θ = ((n : ℝ) + 1 / 2) * θ := by
      push_cast; ring
    rw [hcast] at hstep
    calc
      2 * (dirichletKernel n θ + dirichletTerm (n + 1) θ) * Real.sin (θ / 2)
        = (2 * dirichletKernel n θ * Real.sin (θ / 2)) +
            (2 * dirichletTerm (n + 1) θ * Real.sin (θ / 2)) := by ring
      _ = Real.sin (((n : ℝ) + 1 / 2) * θ) +
            (Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((n : ℝ) + 1 / 2) * θ)) := by
          rw [ih, hstep]
      _ = Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by ring

private lemma two_mul_sin_half_shift_mul_sin (k : ℕ) (θ : ℝ) :
    2 * Real.sin (((k : ℝ) + 1 / 2) * θ) * Real.sin (θ / 2) =
      Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  have h1 := Real.cos_sub (((k : ℝ) + 1 / 2) * θ) (θ / 2)
  have h2 := Real.cos_add (((k : ℝ) + 1 / 2) * θ) (θ / 2)
  have ha : ((k : ℝ) + 1 / 2) * θ - θ / 2 = (k : ℝ) * θ := by ring
  have hb : ((k : ℝ) + 1 / 2) * θ + θ / 2 = ((k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
  rw [ha] at h1
  rw [hb] at h2
  linarith

private lemma fejer_sum_eq (m : ℕ) {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    (1 / ((m + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.range (m + 1), dirichletKernel k θ) =
      (1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ)) /
        (4 * ((m + 1 : ℕ) : ℝ) * Real.sin (θ / 2) ^ 2) := by
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have htel : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1),
        (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 1 : ℕ) : ℝ) * θ))) =
        1 - Real.cos (((M + 1 : ℕ) : ℝ) * θ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum : (∑ k ∈ Finset.range (m + 1), dirichletKernel k θ) * (4 * Real.sin (θ / 2) ^ 2) =
      1 - Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
    have h1 : (∑ k ∈ Finset.range (m + 1), dirichletKernel k θ) * (4 * Real.sin (θ / 2) ^ 2) =
        ∑ k ∈ Finset.range (m + 1),
          (2 * (2 * dirichletKernel k θ * Real.sin (θ / 2)) * Real.sin (θ / 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h1]
    simp_rw [two_mul_dirichletKernel_mul_sin, two_mul_sin_half_shift_mul_sin]
    exact htel m
  field_simp [hm0, hsin]
  linear_combination hsum

private lemma fourierTerm_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    (k l : ℕ) (x y : ℝ) :
    fourierLambda k l * (
      fourierCoeffA f k l * Real.cos (k * x) * Real.cos (l * y) +
      fourierCoeffB f k l * Real.sin (k * x) * Real.cos (l * y) +
      fourierCoeffC f k l * Real.cos (k * x) * Real.sin (l * y) +
      fourierCoeffD f k l * Real.sin (k * x) * Real.sin (l * y)) =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) * dirichletTerm k (u - x) * dirichletTerm l (v - y) := by
  have htrig : ∀ u v : ℝ,
      fourierLambda k l * (
        Real.cos (k * u) * Real.cos (l * v) * Real.cos (k * x) * Real.cos (l * y) +
        Real.sin (k * u) * Real.cos (l * v) * Real.sin (k * x) * Real.cos (l * y) +
        Real.cos (k * u) * Real.sin (l * v) * Real.cos (k * x) * Real.sin (l * y) +
        Real.sin (k * u) * Real.sin (l * v) * Real.sin (k * x) * Real.sin (l * y)) =
        dirichletTerm k (u - x) * dirichletTerm l (v - y) := by
    intro u v
    have hcx : Real.cos ((k : ℝ) * (u - x)) =
        Real.cos (k * u) * Real.cos (k * x) + Real.sin (k * u) * Real.sin (k * x) := by
      rw [mul_sub, Real.cos_sub]
    have hcy : Real.cos ((l : ℝ) * (v - y)) =
        Real.cos (l * v) * Real.cos (l * y) + Real.sin (l * v) * Real.sin (l * y) := by
      rw [mul_sub, Real.cos_sub]
    rcases eq_or_ne k 0 with rfl | hk <;> rcases eq_or_ne l 0 with rfl | hl
    · simp [fourierLambda_def, dirichletTerm]; ring
    · simp [fourierLambda_def, dirichletTerm, hl, hcy]
    · simp [fourierLambda_def, dirichletTerm, hk, hcx]; ring
    · simp [fourierLambda_def, dirichletTerm, hk, hl, hcx, hcy]; ring
  rw [fourierCoeffA_def, fourierCoeffB_def, fourierCoeffC_def, fourierCoeffD_def]
  set I_A := ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.cos (k * u) * Real.cos (l * v)
  set I_B := ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.sin (k * u) * Real.cos (l * v)
  set I_C := ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.cos (k * u) * Real.sin (l * v)
  set I_D := ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
    f (mkT2 u v) * Real.sin (k * u) * Real.sin (l * v)
  have hfOn := integrable_haarT2_iff.mp hf
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  let μ := (volume.restrict (Ioc (-Real.pi) Real.pi)).prod
    (volume.restrict (Ioc (-Real.pi) Real.pi))
  have hIntProd : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2)) μ := by
    rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hfOn; exact hfOn
  have hInt_trig : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) →
      Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) * g p.1 p.2) μ := by
    intro g hg
    have hcomp : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
    have hae : ∀ᵐ p ∂μ, ‖f (mkT2 p.1 p.2) * g p.1 p.2‖ ≤ M * ‖f (mkT2 p.1 p.2)‖ := by
      have hmem : ∀ᵐ p ∂μ, p ∈ Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi := by
        dsimp only [μ]
        rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
        exact Eventually.of_forall fun p hp ↦ hp
      filter_upwards [hmem] with p hp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hM p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩) (norm_nonneg _)
    exact (hIntProd.norm.const_mul M).mono'
      (hIntProd.aestronglyMeasurable.mul hg.aestronglyMeasurable) hae
  have hto_prod : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) →
      (∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, f (mkT2 u v) * g u v) =
        ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) * g p.1 p.2 ∂μ := by
    intro g hg
    rw [intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle]
    exact (integral_prod _ (hInt_trig g hg)).symm
  have hA_eq :
      I_A = ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) * (Real.cos (k * p.1) * Real.cos (l * p.2)) ∂μ := by
    dsimp only [I_A]; simp_rw [mul_assoc]; exact hto_prod _ (by fun_prop)
  have hB_eq :
      I_B = ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) * (Real.sin (k * p.1) * Real.cos (l * p.2)) ∂μ := by
    dsimp only [I_B]; simp_rw [mul_assoc]; exact hto_prod _ (by fun_prop)
  have hC_eq :
      I_C = ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) * (Real.cos (k * p.1) * Real.sin (l * p.2)) ∂μ := by
    dsimp only [I_C]; simp_rw [mul_assoc]; exact hto_prod _ (by fun_prop)
  have hD_eq :
      I_D = ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) * (Real.sin (k * p.1) * Real.sin (l * p.2)) ∂μ := by
    dsimp only [I_D]; simp_rw [mul_assoc]; exact hto_prod _ (by fun_prop)
  have hR_eq : (∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * dirichletTerm k (u - x) * dirichletTerm l (v - y)) =
      ∫ p : ℝ × ℝ,
        f (mkT2 p.1 p.2) * (dirichletTerm k (p.1 - x) * dirichletTerm l (p.2 - y)) ∂μ := by
    simp_rw [mul_assoc]
    refine hto_prod _ ?_
    dsimp only [dirichletTerm]
    split_ifs <;> fun_prop
  set cA := fourierLambda k l * Real.cos (k * x) * Real.cos (l * y)
  set cB := fourierLambda k l * Real.sin (k * x) * Real.cos (l * y)
  set cC := fourierLambda k l * Real.cos (k * x) * Real.sin (l * y)
  set cD := fourierLambda k l * Real.sin (k * x) * Real.sin (l * y)
  have hIntA :=
    (hInt_trig (fun u v ↦ Real.cos (k * u) * Real.cos (l * v)) (by fun_prop)).const_mul cA
  have hIntB :=
    (hInt_trig (fun u v ↦ Real.sin (k * u) * Real.cos (l * v)) (by fun_prop)).const_mul cB
  have hIntC :=
    (hInt_trig (fun u v ↦ Real.cos (k * u) * Real.sin (l * v)) (by fun_prop)).const_mul cC
  have hIntD :=
    (hInt_trig (fun u v ↦ Real.sin (k * u) * Real.sin (l * v)) (by fun_prop)).const_mul cD
  have hIntAB : Integrable (fun a : ℝ × ℝ ↦
      cA * (f (mkT2 a.1 a.2) * (Real.cos (k * a.1) * Real.cos (l * a.2))) +
      cB * (f (mkT2 a.1 a.2) * (Real.sin (k * a.1) * Real.cos (l * a.2)))) μ := hIntA.add hIntB
  have hIntABC : Integrable (fun a : ℝ × ℝ ↦
      cA * (f (mkT2 a.1 a.2) * (Real.cos (k * a.1) * Real.cos (l * a.2))) +
      cB * (f (mkT2 a.1 a.2) * (Real.sin (k * a.1) * Real.cos (l * a.2))) +
      cC * (f (mkT2 a.1 a.2) * (Real.cos (k * a.1) * Real.sin (l * a.2)))) μ := hIntAB.add hIntC
  have hlin : fourierLambda k l * (
      (1 / Real.pi ^ 2) * I_A * Real.cos (k * x) * Real.cos (l * y) +
      (1 / Real.pi ^ 2) * I_B * Real.sin (k * x) * Real.cos (l * y) +
      (1 / Real.pi ^ 2) * I_C * Real.cos (k * x) * Real.sin (l * y) +
      (1 / Real.pi ^ 2) * I_D * Real.sin (k * x) * Real.sin (l * y)) =
      (1 / Real.pi ^ 2) * (cA * I_A + cB * I_B + cC * I_C + cD * I_D) := by
    dsimp only [cA, cB, cC, cD]; ring
  rw [hlin, hR_eq]
  congr 1
  rw [hA_eq, hB_eq, hC_eq, hD_eq,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hIntA hIntB, ← integral_add hIntAB hIntC, ← integral_add hIntABC hIntD]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [cA, cB, cC, cD]
  have ht := htrig p.1 p.2
  linear_combination f (mkT2 p.1 p.2) * ht

private lemma periodic_intervalIntegral_eq_half {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi) (x : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, g u = ∫ t in (0)..Real.pi, (g (x + t) + g (x - t)) := by
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hxpi : (x - Real.pi) + 2 * Real.pi = x + Real.pi := by ring
  have hg_int' : IntervalIntegrable g volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by rwa [hpi]
  have hall : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    hg_per.intervalIntegrable Real.two_pi_pos.ne' hg_int'
  have hshift : ∫ u in (-Real.pi)..Real.pi, g u = ∫ u in (x - Real.pi)..(x + Real.pi), g u := by
    calc ∫ u in (-Real.pi)..Real.pi, g u
        = ∫ u in (-Real.pi)..(-Real.pi + 2 * Real.pi), g u := by rw [hpi]
      _ = ∫ u in (x - Real.pi)..((x - Real.pi) + 2 * Real.pi), g u :=
          hg_per.intervalIntegral_add_eq (-Real.pi) (x - Real.pi)
      _ = ∫ u in (x - Real.pi)..(x + Real.pi), g u := by rw [hxpi]
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hall (x - Real.pi) x) (hall x (x + Real.pi))]
  have h1 : (∫ u in (x - Real.pi)..x, g u) = ∫ t in (0)..Real.pi, g (x - t) := by
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left g x (a := 0) (b := Real.pi)).symm
  have h2 : (∫ u in x..(x + Real.pi), g u) = ∫ t in (0)..Real.pi, g (x + t) := by
    simpa only [add_zero] using
      (intervalIntegral.integral_comp_add_left g x (a := 0) (b := Real.pi)).symm
  have hint_sub : IntervalIntegrable (fun t ↦ g (x - t)) volume 0 Real.pi := by
    simpa only [sub_self, sub_sub_cancel] using ((hall (x - Real.pi) x).comp_sub_left x).symm
  have hint_add : IntervalIntegrable (fun t ↦ g (x + t)) volume 0 Real.pi := by
    simpa only [sub_self, add_sub_cancel_left] using (hall x (x + Real.pi)).comp_add_left x
  rw [h1, h2, ← intervalIntegral.integral_add hint_sub hint_add]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ add_comm _ _)

private lemma dirichletTerm_periodic (k : ℕ) :
    Function.Periodic (dirichletTerm k) (2 * Real.pi) := by
  intro θ
  rcases eq_or_ne k 0 with rfl | hk
  · simp [dirichletTerm]
  · simp [dirichletTerm, hk, mul_add, Real.cos_add_nat_mul_two_pi]

private lemma dirichletKernel_periodic (n : ℕ) :
    Function.Periodic (dirichletKernel n) (2 * Real.pi) := by
  intro θ
  dsimp only [dirichletKernel]
  refine Finset.sum_congr rfl fun k _ ↦ dirichletTerm_periodic k θ

private lemma dirichletKernel_neg (n : ℕ) (θ : ℝ) :
    dirichletKernel n (-θ) = dirichletKernel n θ := by
  dsimp only [dirichletKernel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [dirichletTerm]
  · simp [dirichletTerm, hk, Real.cos_neg]

private lemma continuous_sum_range (m : ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (fun θ ↦ ∑ k ∈ Finset.range m, f k θ) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : ℕ) {f : ℕ → α → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    Integrable (fun a ↦ ∑ k ∈ Finset.range m, f k a) μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (m : ℕ) {f : ℕ → α → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    (∑ k ∈ Finset.range m, ∫ a, f k a ∂μ) = ∫ a, (∑ k ∈ Finset.range m, f k a) ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [ih, ← integral_add (integrable_sum_range m hf) (hf m)]

private lemma dirichletKernel_continuous (n : ℕ) : Continuous (dirichletKernel n) := by
  refine continuous_sum_range (n + 1) fun k ↦ ?_
  change Continuous (fun θ ↦ if k = 0 then 1 / 2 else Real.cos ((k : ℝ) * θ))
  split_ifs <;> fun_prop

private lemma measurePreserving_neg_Ioc :
    MeasurePreserving Neg.neg (volume.restrict (Ioc 0 Real.pi))
      (volume.restrict (Ioc (-Real.pi) 0)) := by
  have hneg_vol : Measure.map Neg.neg (volume : Measure ℝ) = volume := by
    refine (Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_).symm
    have hpre : Neg.neg ⁻¹' Ioc a b = Ico (-b) (-a) := by
      ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioc, hpre, Real.volume_Ico, Real.volume_Ioc]
    congr 1; ring
  refine ⟨measurable_neg, ?_⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have hset : (Neg.neg ⁻¹' s) ∩ Ico 0 Real.pi = Neg.neg ⁻¹' (s ∩ Ioc (-Real.pi) 0) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ioc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [hset, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Ioc), hneg_vol]

private lemma integrable_hSymm_mul_doubleFejerKernel {f : T2 → ℝ} (hf : Integrable f haarT2)
    (m n : ℕ) (z : T2) :
    Integrable (fun p : ℝ × ℝ ↦ hSymm f z p.1 p.2 * doubleFejerKernel m n p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hle0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  let μ₀ := (volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))
  let K₁ : ℝ → ℝ := fun θ ↦
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k θ
  let K₂ : ℝ → ℝ := fun θ ↦
    (1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l θ
  have hK₁_cont : Continuous K₁ :=
    continuous_const.mul (continuous_sum_range (m + 1) dirichletKernel_continuous)
  have hK₂_cont : Continuous K₂ :=
    continuous_const.mul (continuous_sum_range (n + 1) dirichletKernel_continuous)
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ K₁ p.1 * K₂ p.2) :=
    (hK₁_cont.comp continuous_fst).mul (hK₂_cont.comp continuous_snd)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -Real.pi) (b := Real.pi)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn
    hK_cont.continuousOn
  have hneg_pi_le0 : -Real.pi ≤ 0 := by linarith [Real.pi_pos]
  have hshift_int : ∀ s₁ s₂ : ℝ, s₁ = 1 ∨ s₁ = -1 → s₂ = 1 ∨ s₂ = -1 →
      Integrable (fun p : ℝ × ℝ ↦ f (z + mkT2 (s₁ * p.1) (s₂ * p.2))) μ₀ := by
    intro s₁ s₂ hs₁ hs₂
    have hf1 : Integrable (fun w : T2 ↦ f (w + z)) haarT2 :=
      ((measurePreserving_add_right haarT2 z).integrable_comp_emb
        (MeasurableEquiv.addRight z).measurableEmbedding).mpr hf
    have hf1On := integrable_haarT2_iff.mp hf1
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · have hf1Sub := hf1On.mono_set
        (prod_mono (Ioc_subset_Ioc_left hneg_pi_le0) (Ioc_subset_Ioc_left hneg_pi_le0))
      rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hf1Sub
      exact hf1Sub.congr (Eventually.of_forall fun p ↦ by simp only [one_mul, add_comm z])
    · have hf1Sub : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2 + z))
          ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc (-Real.pi) 0))) := by
        have hm := hf1On.mono_set
          (prod_mono (Ioc_subset_Ioc_left hneg_pi_le0) (Ioc_subset_Ioc_right hle0))
        rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hm; exact hm
      have hmp2 := (MeasurePreserving.id (volume.restrict (Ioc 0 Real.pi))).prod
        measurePreserving_neg_Ioc
      have hemb2 := ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
      convert (hmp2.integrable_comp_emb hemb2).mpr hf1Sub using 3; simp [add_comm z]
    · have hf1Sub : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2 + z))
          ((volume.restrict (Ioc (-Real.pi) 0)).prod (volume.restrict (Ioc 0 Real.pi))) := by
        have hm := hf1On.mono_set
          (prod_mono (Ioc_subset_Ioc_right hle0) (Ioc_subset_Ioc_left hneg_pi_le0))
        rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hm; exact hm
      have hmp3 := measurePreserving_neg_Ioc.prod
        (MeasurePreserving.id (volume.restrict (Ioc 0 Real.pi)))
      have hemb3 := ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
      convert (hmp3.integrable_comp_emb hemb3).mpr hf1Sub using 3; simp [add_comm z]
    · have hf1Sub : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2 + z))
          ((volume.restrict (Ioc (-Real.pi) 0)).prod (volume.restrict (Ioc (-Real.pi) 0))) := by
        have hm := hf1On.mono_set
          (prod_mono (Ioc_subset_Ioc_right hle0) (Ioc_subset_Ioc_right hle0))
        rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hm; exact hm
      have hmp4 := measurePreserving_neg_Ioc.prod measurePreserving_neg_Ioc
      have hemb4 := ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
      convert (hmp4.integrable_comp_emb hemb4).mpr hf1Sub using 3; simp [add_comm z]
  have hh_int : Integrable (fun p : ℝ × ℝ ↦ hSymm f z p.1 p.2) μ₀ := by
    have h1 := hshift_int 1 1 (Or.inl rfl) (Or.inl rfl)
    have h2 := hshift_int (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have h3 := hshift_int 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have h4 := hshift_int (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    exact (((h1.add h2).add h3).add h4).congr (Eventually.of_forall fun p ↦ by simp [hSymm_def])
  have hIoo : ∀ᵐ p ∂μ₀, p.1 ∈ Ioo 0 Real.pi ∧ p.2 ∈ Ioo 0 Real.pi := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioc 0 Real.pi), t ∈ Ioo 0 Real.pi := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ ht
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))).mpr ?_
    filter_upwards [h1] with t₁ ht₁; filter_upwards [h1] with t₂ ht₂; exact ⟨ht₁, ht₂⟩
  have hker_ae : (fun p : ℝ × ℝ ↦ doubleFejerKernel m n p.1 p.2) =ᵐ[μ₀]
      fun p : ℝ × ℝ ↦ K₁ p.1 * K₂ p.2 := by
    filter_upwards [hIoo] with p ⟨hp1, hp2⟩
    have hsin1 : Real.sin (p.1 / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp1.1])
        (by linarith [hp1.2, Real.pi_pos])).ne'
    have hsin2 : Real.sin (p.2 / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp2.1])
        (by linarith [hp2.2, Real.pi_pos])).ne'
    dsimp only [K₁, K₂]
    rw [fejer_sum_eq m hsin1, fejer_sum_eq n hsin2, doubleFejerKernel_eq_sin_sq,
      one_sub_cos_eq_two_sin_sq_half, one_sub_cos_eq_two_sin_sq_half]
    have hm0 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hn0 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hm0, hn0, hsin1, hsin2]; ring
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ hSymm f z p.1 p.2 * (K₁ p.1 * K₂ p.2)) μ₀ := by
    refine (hh_int.norm.const_mul M).mono'
      (hh_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable) ?_
    have hmem : ∀ᵐ p ∂μ₀, p ∈ Ioc 0 Real.pi ×ˢ Ioc 0 Real.pi := by
      dsimp only [μ₀]
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact Eventually.of_forall fun p hp ↦ hp
    filter_upwards [hmem] with p hp
    rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (hM p ⟨?_, ?_⟩) (norm_nonneg _)
    · exact ⟨by linarith [hp.1.1, Real.pi_pos], hp.1.2⟩
    · exact ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
  refine hprod_int.congr ?_
  filter_upwards [hker_ae] with p hp
  rw [hp]

/-- Equation (5): integral representation of the double Cesàro mean `σ_{m, n}(f; z)` for
`f ∈ L¹(T2)`. -/
theorem doubleFourierCesaroMean_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    (m n : ℕ) (z : T2) :
    doubleFourierCesaroMean f m n z =
      (1 / Real.pi ^ 2) * ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        hSymm f z t₁ t₂ * doubleFejerKernel m n t₁ t₂ := by
  rcases QuotientAddGroup.mk_surjective z.1 with ⟨x, hx⟩
  rcases QuotientAddGroup.mk_surjective z.2 with ⟨y, hy⟩
  have hz_eq : z = mkT2 x y := by
    rw [mkT2_def]; exact Prod.ext hx.symm hy.symm
  subst hz_eq
  have hfOn := integrable_haarT2_iff.mp hf
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hle0 : 0 ≤ Real.pi := Real.pi_pos.le
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  let μ := (volume.restrict (Ioc (-Real.pi) Real.pi)).prod
    (volume.restrict (Ioc (-Real.pi) Real.pi))
  have hIntProd : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2)) μ := by
    rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hfOn; exact hfOn
  have hmem_μ : ∀ᵐ p ∂μ, p ∈ Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi := by
    dsimp only [μ]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    exact Eventually.of_forall fun p hp ↦ hp
  have hbox := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi))
  have hInt_dir : ∀ (k l : ℕ),
      Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) *
        (dirichletTerm k (p.1 - x) * dirichletTerm l (p.2 - y))) μ := by
    intro k l
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        dirichletTerm k (p.1 - x) * dirichletTerm l (p.2 - y)) := by
      dsimp only [dirichletTerm]; split_ifs <;> fun_prop
    obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hcont.continuousOn
    refine (hIntProd.norm.const_mul M).mono'
      (hIntProd.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [hmem_μ] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩) (norm_nonneg _)
  have hInt_kl : ∀ (k l : ℕ),
      Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) *
        (dirichletKernel k (p.1 - x) * dirichletKernel l (p.2 - y))) μ := by
    intro k l
    have heq : (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) *
        (dirichletKernel k (p.1 - x) * dirichletKernel l (p.2 - y))) =
        fun p : ℝ × ℝ ↦ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (l + 1),
          f (mkT2 p.1 p.2) * (dirichletTerm i (p.1 - x) * dirichletTerm j (p.2 - y)) := by
      ext p; dsimp only [dirichletKernel]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [heq]
    exact integrable_sum_range (k + 1) fun i ↦ integrable_sum_range (l + 1) fun j ↦ hInt_dir i j
  have hCes : doubleFourierCesaroMean f m n (mkT2 x y) =
      (1 / Real.pi ^ 2) * ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
        f (mkT2 u v) *
          ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (u - x)) *
          ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (v - y)) := by
    rw [doubleFourierCesaroMean_def, seqCesaroMean_def]
    simp only [Nat.cast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast]
    have hsum_terms : (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        doubleFourierPartialSum f k l (mkT2 x y)) =
        (1 / Real.pi ^ 2) * ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
          ((∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
           (∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y))) ∂μ := by
      have hterm : ∀ k l : ℕ,
          doubleFourierPartialSum f k l (mkT2 x y) =
            (1 / Real.pi ^ 2) * ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
              (dirichletKernel k (p.1 - x) * dirichletKernel l (p.2 - y)) ∂μ := by
        intro k l
        rw [doubleFourierPartialSum_mkT2]
        simp_rw [fourierTerm_eq_integral hf _ _ x y, mul_assoc, ← Finset.mul_sum]
        congr 1
        have h1 : ∀ i : ℕ,
            (∑ j ∈ Finset.range (l + 1),
              ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
                f (mkT2 u v) * (dirichletTerm i (u - x) * dirichletTerm j (v - y))) =
            ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
              (dirichletTerm i (p.1 - x) * dirichletKernel l (p.2 - y)) ∂μ := by
          intro i
          have hprod_j : ∀ j : ℕ,
              (∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
                f (mkT2 u v) * (dirichletTerm i (u - x) * dirichletTerm j (v - y))) =
              ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
                (dirichletTerm i (p.1 - x) * dirichletTerm j (p.2 - y)) ∂μ := by
            intro j
            rw [intervalIntegral.integral_of_le hle]
            simp_rw [intervalIntegral.integral_of_le hle]
            exact (integral_prod _ (hInt_dir i j)).symm
          simp_rw [hprod_j]
          rw [integral_sum_range (l + 1) (fun j ↦ hInt_dir i j)]
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only [dirichletKernel]
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [h1]
        have hInt_row : ∀ i : ℕ,
            Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) *
              (dirichletTerm i (p.1 - x) * dirichletKernel l (p.2 - y))) μ := by
          intro i
          refine (integrable_sum_range (l + 1) fun j ↦ hInt_dir i j).congr
            (Eventually.of_forall fun p ↦ ?_)
          dsimp only [dirichletKernel]; rw [Finset.mul_sum, Finset.mul_sum]
        rw [integral_sum_range (k + 1) hInt_row]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only [dirichletKernel]; rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hsum_kl : ∀ k : ℕ,
          (∑ l ∈ Finset.range (n + 1), ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
            (dirichletKernel k (p.1 - x) * dirichletKernel l (p.2 - y)) ∂μ) =
          ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
            (dirichletKernel k (p.1 - x) *
              (∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y))) ∂μ := by
        intro k
        rw [integral_sum_range (n + 1) (fun l ↦ hInt_kl k l)]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only; rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hsum_kl]
      rw [integral_sum_range (m + 1) (fun k ↦
        (integrable_sum_range (n + 1) (fun l ↦ hInt_kl k l)).congr
          (Eventually.of_forall fun p ↦ by dsimp only; rw [Finset.mul_sum, Finset.mul_sum]))]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only; rw [Finset.sum_mul, Finset.mul_sum]
    rw [hsum_terms]
    have hcontF : Continuous (fun p : ℝ × ℝ ↦
        ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y))) :=
      (continuous_const.mul ((continuous_sum_range (m + 1) dirichletKernel_continuous).comp
        (continuous_fst.sub continuous_const))).mul
        (continuous_const.mul ((continuous_sum_range (n + 1) dirichletKernel_continuous).comp
          (continuous_snd.sub continuous_const)))
    obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hcontF.continuousOn
    have hIntF : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2) *
        (((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
         ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y))))
        μ := by
      refine (hIntProd.norm.const_mul M).mono'
        (hIntProd.aestronglyMeasurable.mul hcontF.aestronglyMeasurable) ?_
      filter_upwards [hmem_μ] with p hp
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hM p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩) (norm_nonneg _)
    have hscal : ∀ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
        (((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
         ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y))) =
        (1 / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * (f (mkT2 p.1 p.2) *
          ((∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
           (∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y)))) := fun _ ↦ by ring
    rw [intervalIntegral.integral_of_le hle]
    simp_rw [intervalIntegral.integral_of_le hle]
    have hprod_eq : (∫ u in Ioc (-Real.pi) Real.pi, ∫ v in Ioc (-Real.pi) Real.pi,
        f (mkT2 u v) *
          ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (u - x)) *
          ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (v - y))) =
        ∫ p : ℝ × ℝ, f (mkT2 p.1 p.2) *
          (((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (p.1 - x)) *
           ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (p.2 - y)))
          ∂μ := by
      have h1 := (integral_prod _ hIntF).symm
      dsimp only at h1
      have h2 : (∫ u in Ioc (-Real.pi) Real.pi, ∫ v in Ioc (-Real.pi) Real.pi,
          f (mkT2 u v) *
            ((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (u - x)) *
            ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l (v - y))) =
          ∫ u in Ioc (-Real.pi) Real.pi, ∫ v in Ioc (-Real.pi) Real.pi,
          f (mkT2 u v) *
            (((1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k (u - x)) *
             ((1 / ((n + 1 : ℕ) : ℝ)) *
               ∑ l ∈ Finset.range (n + 1), dirichletKernel l (v - y))) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        ring
      exact h2.trans h1
    rw [hprod_eq]
    simp_rw [hscal]
    rw [integral_const_mul]
    ring
  rw [hCes]
  congr 1
  let K₁ : ℝ → ℝ := fun θ ↦
    (1 / ((m + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m + 1), dirichletKernel k θ
  let K₂ : ℝ → ℝ := fun θ ↦
    (1 / ((n + 1 : ℕ) : ℝ)) * ∑ l ∈ Finset.range (n + 1), dirichletKernel l θ
  have hK₁_per : Function.Periodic K₁ (2 * Real.pi) := fun θ ↦ by
    dsimp only [K₁]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ dirichletKernel_periodic k θ
  have hK₂_per : Function.Periodic K₂ (2 * Real.pi) := fun θ ↦ by
    dsimp only [K₂]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ dirichletKernel_periodic l θ
  have hK₁_neg : ∀ θ, K₁ (-θ) = K₁ θ := fun θ ↦ by
    dsimp only [K₁]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ dirichletKernel_neg k θ
  have hK₂_neg : ∀ θ, K₂ (-θ) = K₂ θ := fun θ ↦ by
    dsimp only [K₂]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ dirichletKernel_neg l θ
  have hK₁_cont : Continuous K₁ :=
    continuous_const.mul (continuous_sum_range (m + 1) dirichletKernel_continuous)
  have hK₂_cont : Continuous K₂ :=
    continuous_const.mul (continuous_sum_range (n + 1) dirichletKernel_continuous)
  have hv_fold : ∀ᵐ u ∂volume.restrict (Ioc (-Real.pi) Real.pi),
      (∫ v in (-Real.pi)..Real.pi, f (mkT2 u v) * K₁ (u - x) * K₂ (v - y)) =
        ∫ t₂ in (0)..Real.pi,
          (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂ := by
    filter_upwards [hIntProd.prod_right_ae] with u hu
    have hg_per : Function.Periodic (fun v ↦ f (mkT2 u v) * K₁ (u - x) * K₂ (v - y))
        (2 * Real.pi) := fun v ↦ by
      have hmk : mkT2 u (v + 2 * Real.pi) = mkT2 u v := by
        simp only [mkT2_def, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      have hK2 : K₂ (v + 2 * Real.pi - y) = K₂ (v - y) := by
        have : v + 2 * Real.pi - y = (v - y) + 2 * Real.pi := by ring
        rw [this, hK₂_per]
      dsimp only; rw [hmk, hK2]
    have hg_int : IntervalIntegrable (fun v ↦ f (mkT2 u v) * K₁ (u - x) * K₂ (v - y))
        volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hcont_v : Continuous (fun v ↦ K₁ (u - x) * K₂ (v - y)) :=
        continuous_const.mul (hK₂_cont.comp (continuous_id.sub continuous_const))
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
        hcont_v.continuousOn
      refine (hu.norm.const_mul M).mono'
        (by
          have : (fun v ↦ f (mkT2 u v) * K₁ (u - x) * K₂ (v - y)) =
              fun v ↦ f (mkT2 u v) * (K₁ (u - x) * K₂ (v - y)) := by ext v; ring
          rw [this]; exact hu.aestronglyMeasurable.mul hcont_v.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have : f (mkT2 u v) * K₁ (u - x) * K₂ (v - y) =
          f (mkT2 u v) * (K₁ (u - x) * K₂ (v - y)) := by ring
      rw [this, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM v (Ioc_subset_Icc_self hv)) (norm_nonneg _)
    rw [periodic_intervalIntegral_eq_half hg_per hg_int y]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t₂ _ ↦ ?_)
    have h1 : y + t₂ - y = t₂ := by ring
    have h2 : y - t₂ - y = -t₂ := by ring
    rw [h1, h2, hK₂_neg]; ring
  have houter_v : (∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi,
      f (mkT2 u v) * K₁ (u - x) * K₂ (v - y)) =
      ∫ u in (-Real.pi)..Real.pi, ∫ t₂ in (0)..Real.pi,
        (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂ := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact integral_congr_ae hv_fold
  rw [houter_v]
  let ν := (volume.restrict (Ioc (-Real.pi) Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))
  have hInt_ut₂ : Integrable (fun p : ℝ × ℝ ↦
      (f (mkT2 p.1 (y + p.2)) + f (mkT2 p.1 (y - p.2))) * K₁ (p.1 - x) * K₂ p.2) ν := by
    have hcontK : Continuous (fun p : ℝ × ℝ ↦ K₁ (p.1 - x) * K₂ p.2) :=
      (hK₁_cont.comp (continuous_fst.sub continuous_const)).mul (hK₂_cont.comp continuous_snd)
    obtain ⟨M, hM⟩ := hbox.exists_bound_of_continuousOn hcontK.continuousOn
    have hf_y : Integrable (fun w : T2 ↦ f (w + mkT2 0 y)) haarT2 :=
      ((measurePreserving_add_right haarT2 (mkT2 0 y)).integrable_comp_emb
        (MeasurableEquiv.addRight (mkT2 0 y)).measurableEmbedding).mpr hf
    have hf_yOn := integrable_haarT2_iff.mp hf_y
    have hneg_pi_le0 : -Real.pi ≤ 0 := by linarith [Real.pi_pos]
    have hInt_f1 : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 (y + p.2))) ν := by
      have h1On' := hf_yOn.mono_set (prod_mono Subset.rfl (Ioc_subset_Ioc_left hneg_pi_le0))
      rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at h1On'
      refine h1On'.congr (Eventually.of_forall fun p ↦ ?_)
      simp [mkT2_def, add_comm y]
    have hInt_f2 : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 (y - p.2))) ν := by
      have h2On' : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2 + mkT2 0 y))
          ((volume.restrict (Ioc (-Real.pi) Real.pi)).prod
            (volume.restrict (Ioc (-Real.pi) 0))) := by
        have hm := hf_yOn.mono_set (prod_mono Subset.rfl (Ioc_subset_Ioc_right hle0))
        rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hm
        exact hm
      have hmp := (MeasurePreserving.id (volume.restrict (Ioc (-Real.pi) Real.pi))).prod
        measurePreserving_neg_Ioc
      have hemb := ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
      convert (hmp.integrable_comp_emb hemb).mpr h2On' using 3
      simp [mkT2_def, sub_eq_add_neg, add_comm y]
    have hsum_f := hInt_f1.add hInt_f2
    refine (hsum_f.norm.const_mul M).mono'
      (by
        have : (fun p : ℝ × ℝ ↦
            (f (mkT2 p.1 (y + p.2)) + f (mkT2 p.1 (y - p.2))) * K₁ (p.1 - x) * K₂ p.2) =
            fun p : ℝ × ℝ ↦
              (f (mkT2 p.1 (y + p.2)) + f (mkT2 p.1 (y - p.2))) * (K₁ (p.1 - x) * K₂ p.2) := by
          ext p; ring
        rw [this]; exact hsum_f.aestronglyMeasurable.mul hcontK.aestronglyMeasurable) ?_
    have hmem : ∀ᵐ p ∂ν, p ∈ Ioc (-Real.pi) Real.pi ×ˢ Ioc 0 Real.pi := by
      dsimp only [ν]
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      exact Eventually.of_forall fun p hp ↦ hp
    filter_upwards [hmem] with p hp
    have : (f (mkT2 p.1 (y + p.2)) + f (mkT2 p.1 (y - p.2))) * K₁ (p.1 - x) * K₂ p.2 =
        (f (mkT2 p.1 (y + p.2)) + f (mkT2 p.1 (y - p.2))) * (K₁ (p.1 - x) * K₂ p.2) := by ring
    rw [this, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hM p ⟨Ioc_subset_Icc_self hp.1, ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩⟩)
      (norm_nonneg _)
  have hswap_ut₂ : (∫ u in (-Real.pi)..Real.pi, ∫ t₂ in (0)..Real.pi,
      (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂) =
      ∫ t₂ in (0)..Real.pi, ∫ u in (-Real.pi)..Real.pi,
        (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂ := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle0]
    simp_rw [intervalIntegral.integral_of_le hle0, intervalIntegral.integral_of_le hle]
    exact integral_integral_swap hInt_ut₂
  rw [hswap_ut₂, intervalIntegral.integral_of_le hle0, intervalIntegral.integral_of_le hle0]
  have hIoo : ∀ᵐ t ∂volume.restrict (Ioc 0 Real.pi), t ∈ Ioo 0 Real.pi := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ ht
  have hu_fold : ∀ᵐ t₂ ∂volume.restrict (Ioc 0 Real.pi),
      (∫ u in (-Real.pi)..Real.pi,
        (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂) =
        ∫ t₁ in (0)..Real.pi,
          hSymm f (mkT2 x y) t₁ t₂ * doubleFejerKernel m n t₁ t₂ := by
    filter_upwards [hInt_ut₂.prod_left_ae, hIoo] with t₂ ht₂_int ht₂
    have hg_per : Function.Periodic (fun u ↦
        (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂) (2 * Real.pi) := by
      intro u
      have hmk1 : mkT2 (u + 2 * Real.pi) (y + t₂) = mkT2 u (y + t₂) := by
        simp only [mkT2_def, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      have hmk2 : mkT2 (u + 2 * Real.pi) (y - t₂) = mkT2 u (y - t₂) := by
        simp only [mkT2_def, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      have hK1 : K₁ (u + 2 * Real.pi - x) = K₁ (u - x) := by
        have : u + 2 * Real.pi - x = (u - x) + 2 * Real.pi := by ring
        rw [this, hK₁_per]
      dsimp only; rw [hmk1, hmk2, hK1]
    have hg_int : IntervalIntegrable (fun u ↦
        (f (mkT2 u (y + t₂)) + f (mkT2 u (y - t₂))) * K₁ (u - x) * K₂ t₂)
        volume (-Real.pi) Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr ht₂_int
    rw [periodic_intervalIntegral_eq_half hg_per hg_int x,
      intervalIntegral.integral_of_le hle0, intervalIntegral.integral_of_le hle0]
    refine integral_congr_ae ?_
    filter_upwards [hIoo] with t₁ ht₁
    have h1 : x + t₁ - x = t₁ := by ring
    have h2 : x - t₁ - x = -t₁ := by ring
    rw [h1, h2, hK₁_neg]
    have hsym : (f (mkT2 (x + t₁) (y + t₂)) + f (mkT2 (x + t₁) (y - t₂))) +
        (f (mkT2 (x - t₁) (y + t₂)) + f (mkT2 (x - t₁) (y - t₂))) =
        hSymm f (mkT2 x y) t₁ t₂ := by
      simp only [hSymm_def, mkT2_def, Prod.mk_add_mk, sub_eq_add_neg, QuotientAddGroup.mk_add]
      ring
    have hsin1 : Real.sin (t₁ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1])
        (by linarith [ht₁.2, Real.pi_pos])).ne'
    have hsin2 : Real.sin (t₂ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₂.1])
        (by linarith [ht₂.2, Real.pi_pos])).ne'
    have hker : K₁ t₁ * K₂ t₂ = doubleFejerKernel m n t₁ t₂ := by
      dsimp only [K₁, K₂]
      rw [fejer_sum_eq m hsin1, fejer_sum_eq n hsin2, doubleFejerKernel_eq_sin_sq,
        one_sub_cos_eq_two_sin_sq_half, one_sub_cos_eq_two_sin_sq_half]
      have hm0 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hn0 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp [hm0, hn0, hsin1, hsin2]; ring
    calc
      ((f (mkT2 (x + t₁) (y + t₂)) + f (mkT2 (x + t₁) (y - t₂))) * K₁ t₁ * K₂ t₂) +
        ((f (mkT2 (x - t₁) (y + t₂)) + f (mkT2 (x - t₁) (y - t₂))) * K₁ t₁ * K₂ t₂)
        = ((f (mkT2 (x + t₁) (y + t₂)) + f (mkT2 (x + t₁) (y - t₂))) +
           (f (mkT2 (x - t₁) (y + t₂)) + f (mkT2 (x - t₁) (y - t₂)))) * (K₁ t₁ * K₂ t₂) := by
          ring
      _ = hSymm f (mkT2 x y) t₁ t₂ * doubleFejerKernel m n t₁ t₂ := by rw [hsym, hker]
  rw [integral_congr_ae hu_fold]
  simp_rw [intervalIntegral.integral_of_le hle0]
  have hbase_int := integrable_hSymm_mul_doubleFejerKernel hf m n (mkT2 x y)
  exact integral_integral_swap ((Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hbase_int)

private lemma integral_hSymm_mul_kernel_linComb {f : T2 → ℝ} (hf : Integrable f haarT2)
    (a b c d : ℝ) (m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ : ℕ) (z : T2) :
    a * (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          hSymm f z t₁ t₂ * doubleFejerKernel m₁ n₁ t₁ t₂) +
      b * (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          hSymm f z t₁ t₂ * doubleFejerKernel m₂ n₂ t₁ t₂) +
      c * (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          hSymm f z t₁ t₂ * doubleFejerKernel m₃ n₃ t₁ t₂) +
      d * (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          hSymm f z t₁ t₂ * doubleFejerKernel m₄ n₄ t₁ t₂) =
      ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        hSymm f z t₁ t₂ * (
          a * doubleFejerKernel m₁ n₁ t₁ t₂ +
          b * doubleFejerKernel m₂ n₂ t₁ t₂ +
          c * doubleFejerKernel m₃ n₃ t₁ t₂ +
          d * doubleFejerKernel m₄ n₄ t₁ t₂) := by
  have hle0 : 0 ≤ Real.pi := Real.pi_pos.le
  let μ₀ := (volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))
  have hI1 := (integrable_hSymm_mul_doubleFejerKernel hf m₁ n₁ z).const_mul a
  have hI2 := (integrable_hSymm_mul_doubleFejerKernel hf m₂ n₂ z).const_mul b
  have hI3 := (integrable_hSymm_mul_doubleFejerKernel hf m₃ n₃ z).const_mul c
  have hI4 := (integrable_hSymm_mul_doubleFejerKernel hf m₄ n₄ z).const_mul d
  have hI12 : Integrable (fun x : ℝ × ℝ ↦
      a * (hSymm f z x.1 x.2 * doubleFejerKernel m₁ n₁ x.1 x.2) +
      b * (hSymm f z x.1 x.2 * doubleFejerKernel m₂ n₂ x.1 x.2)) μ₀ := hI1.add hI2
  have hI123 : Integrable (fun x : ℝ × ℝ ↦
      a * (hSymm f z x.1 x.2 * doubleFejerKernel m₁ n₁ x.1 x.2) +
      b * (hSymm f z x.1 x.2 * doubleFejerKernel m₂ n₂ x.1 x.2) +
      c * (hSymm f z x.1 x.2 * doubleFejerKernel m₃ n₃ x.1 x.2)) μ₀ := hI12.add hI3
  have hto_prod : ∀ (k l : ℕ),
      (∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        hSymm f z t₁ t₂ * doubleFejerKernel k l t₁ t₂) =
        ∫ p : ℝ × ℝ, hSymm f z p.1 p.2 * doubleFejerKernel k l p.1 p.2 ∂μ₀ := by
    intro k l
    rw [intervalIntegral.integral_of_le hle0]
    simp_rw [intervalIntegral.integral_of_le hle0]
    exact (integral_prod (fun p : ℝ × ℝ ↦ hSymm f z p.1 p.2 * doubleFejerKernel k l p.1 p.2)
      (integrable_hSymm_mul_doubleFejerKernel hf k l z)).symm
  rw [hto_prod m₁ n₁, hto_prod m₂ n₂, hto_prod m₃ n₃, hto_prod m₄ n₄,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hI1 hI2, ← integral_add hI12 hI3, ← integral_add hI123 hI4]
  rw [intervalIntegral.integral_of_le hle0]
  simp_rw [intervalIntegral.integral_of_le hle0]
  rw [← integral_prod (fun p : ℝ × ℝ ↦ hSymm f z p.1 p.2 * (
      a * doubleFejerKernel m₁ n₁ p.1 p.2 + b * doubleFejerKernel m₂ n₂ p.1 p.2 +
      c * doubleFejerKernel m₃ n₃ p.1 p.2 + d * doubleFejerKernel m₄ n₄ p.1 p.2))
    ((hI123.add hI4).congr (Eventually.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring))]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  ring

/-- Section 5 (`main.tex:1929`): integral representation of the even-type double delayed
arithmetic mean `σ_{m, rm; n, qn}(f; z)` for `f ∈ L¹(T2)` and `m, n, r, q ≥ 1`. -/
theorem doubleFourierDelayedMean_even_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n r q : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) (z : T2) :
    doubleFourierDelayedMean f m (r * m) n (q * n) z =
      (1 / ((m : ℝ) * n * Real.pi ^ 2)) *
        ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          hSymm f z t₁ t₂ * evenDelayedKernel m r n q t₁ t₂ := by
  rw [doubleFourierDelayedMean_def, seqDelayedMean_even_type _ hm hn hr hq]
  have hmr_pos : 0 < m * (r + 1) := Nat.mul_pos hm (Nat.succ_pos r)
  have hnq_pos : 0 < n * (q + 1) := Nat.mul_pos hn (Nat.succ_pos q)
  have h1 : ((m * (r + 1) : ℕ) : ℤ) - 1 = ((m * (r + 1) - 1 : ℕ) : ℤ) := by omega
  have h2 : ((n * (q + 1) : ℕ) : ℤ) - 1 = ((n * (q + 1) - 1 : ℕ) : ℤ) := by omega
  have h3 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have h4 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, h4]
  simp_rw [← doubleFourierCesaroMean_def]
  rw [doubleFourierCesaroMean_eq_integral hf, doubleFourierCesaroMean_eq_integral hf,
    doubleFourierCesaroMean_eq_integral hf, doubleFourierCesaroMean_eq_integral hf]
  set c₁ := (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ))
  set c₂ := -((1 + 1 / (r : ℝ)) * (1 / (q : ℝ)))
  set c₃ := -((1 / (r : ℝ)) * (1 + 1 / (q : ℝ)))
  set c₄ := 1 / ((r : ℝ) * q)
  have hlin : ∀ I₁ I₂ I₃ I₄ : ℝ,
      c₁ * ((1 / Real.pi ^ 2) * I₁) - ((1 + 1 / (r : ℝ)) * (1 / (q : ℝ))) *
        ((1 / Real.pi ^ 2) * I₂) - ((1 / (r : ℝ)) * (1 + 1 / (q : ℝ))) *
        ((1 / Real.pi ^ 2) * I₃) + c₄ * ((1 / Real.pi ^ 2) * I₄) =
      (1 / Real.pi ^ 2) * (c₁ * I₁ + c₂ * I₂ + c₃ * I₃ + c₄ * I₄) := fun _ _ _ _ ↦ by
    dsimp only [c₂, c₃]; ring
  rw [hlin, integral_hSymm_mul_kernel_linComb hf]
  have hker : ∀ t₁ t₂ : ℝ,
      hSymm f z t₁ t₂ * (
        c₁ * doubleFejerKernel (m * (r + 1) - 1) (n * (q + 1) - 1) t₁ t₂ +
        c₂ * doubleFejerKernel (m * (r + 1) - 1) (n - 1) t₁ t₂ +
        c₃ * doubleFejerKernel (m - 1) (n * (q + 1) - 1) t₁ t₂ +
        c₄ * doubleFejerKernel (m - 1) (n - 1) t₁ t₂) =
      (1 / ((m : ℝ) * n)) * (hSymm f z t₁ t₂ * evenDelayedKernel m r n q t₁ t₂) := by
    intro t₁ t₂
    have he := evenDelayedKernel_eq_linComb hm hn hr hq t₁ t₂
    have hsub : c₁ * doubleFejerKernel (m * (r + 1) - 1) (n * (q + 1) - 1) t₁ t₂ +
        c₂ * doubleFejerKernel (m * (r + 1) - 1) (n - 1) t₁ t₂ +
        c₃ * doubleFejerKernel (m - 1) (n * (q + 1) - 1) t₁ t₂ +
        c₄ * doubleFejerKernel (m - 1) (n - 1) t₁ t₂ =
        (1 / ((m : ℝ) * n)) * evenDelayedKernel m r n q t₁ t₂ := by
      rw [he]; dsimp only [c₁, c₂, c₃, c₄]; ring
    rw [hsub]; ring
  simp_rw [hker, intervalIntegral.integral_const_mul]; ring

/-- Integral representation (`main.tex:346`) of the second-type double delayed arithmetic mean
`σ_{m, 2m; n, 2n}(f; z)` for `f ∈ L¹(T2)` and `m, n ≥ 1`. -/
theorem doubleFourierDelayedMean_second_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : T2) :
    doubleFourierDelayedMean f m (2 * m) n (2 * n) z =
      (1 / Real.pi ^ 2) * ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        hSymm f z t₁ t₂ * secondDelayedKernel m n t₁ t₂ := by
  rw [doubleFourierDelayedMean_even_eq_integral hf hm hn two_pos two_pos z]
  simp_rw [secondDelayedKernel_eq_evenDelayedKernel]
  have hscal (t₁ t₂ : ℝ) :
      hSymm f z t₁ t₂ * ((1 / ((m : ℝ) * n)) * evenDelayedKernel m 2 n 2 t₁ t₂) =
        (1 / ((m : ℝ) * n)) * (hSymm f z t₁ t₂ * evenDelayedKernel m 2 n 2 t₁ t₂) := by ring
  simp_rw [hscal, intervalIntegral.integral_const_mul]; ring

/-! ### 4. Kernel Normalization Integrals and Approximation Error Identities (eqs. (11)–(12)) -/

private lemma integral_cos_nat_mul_eq_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * u) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hderiv : ∀ u ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * u) * (k : ℝ)) u := by
      simpa [Function.comp_def, mul_one] using
        (Real.hasDerivAt_sin ((k : ℝ) * u)).comp u ((hasDerivAt_id u).const_mul (k : ℝ))
    convert h1.div_const (k : ℝ) using 1
    field_simp [hk0]
  have hint : IntervalIntegrable (fun u ↦ Real.cos ((k : ℝ) * u)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_neg, Real.sin_nat_mul_pi]

private lemma doubleFourierPartialSum_one_zero (k l : ℕ) :
    doubleFourierPartialSum (fun _ : T2 ↦ (1 : ℝ)) k l 0 = 1 := by
  have h0 : (0 : T2) = mkT2 0 0 := by rw [mkT2_def]; rfl
  rw [h0, doubleFourierPartialSum_mkT2]
  have hA00 : fourierCoeffA (fun _ : T2 ↦ (1 : ℝ)) 0 0 = 4 := by
    rw [fourierCoeffA_def]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one,
      intervalIntegral.integral_const, sub_neg_eq_add]
    rw [show Real.pi + Real.pi = 2 * Real.pi by ring, smul_eq_mul, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  have hA_ne : ∀ i j : ℕ, ¬(i = 0 ∧ j = 0) →
      fourierCoeffA (fun _ : T2 ↦ (1 : ℝ)) i j = 0 := by
    intro i j hij
    rw [fourierCoeffA_def]
    rcases eq_or_ne i 0 with rfl | hi
    · have hj : j ≠ 0 := fun h ↦ hij ⟨rfl, h⟩
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, one_mul,
        integral_cos_nat_mul_eq_zero hj, intervalIntegral.integral_zero, mul_zero]
    · simp only [one_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, integral_cos_nat_mul_eq_zero hi]
      ring
  have hterm : ∀ i j : ℕ,
      fourierLambda i j * (
        fourierCoeffA (fun _ : T2 ↦ (1 : ℝ)) i j * Real.cos (i * 0) * Real.cos (j * 0) +
        fourierCoeffB (fun _ : T2 ↦ (1 : ℝ)) i j * Real.sin (i * 0) * Real.cos (j * 0) +
        fourierCoeffC (fun _ : T2 ↦ (1 : ℝ)) i j * Real.cos (i * 0) * Real.sin (j * 0) +
        fourierCoeffD (fun _ : T2 ↦ (1 : ℝ)) i j * Real.sin (i * 0) * Real.sin (j * 0)) =
      if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero]
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      simp [fourierLambda_def, hA00]
    · simp [fourierLambda_def, hij, hA_ne i j hij]
  simp_rw [hterm]
  have hinner : ∀ i : ℕ, (∑ j ∈ Finset.range (l + 1), if i = 0 ∧ j = 0 then (1 : ℝ) else 0) =
      if i = 0 then 1 else 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  simp_rw [hinner]
  simp

private lemma seqCesaroMean_one_zero (k l : ℕ) :
    seqCesaroMean (fun i j ↦ doubleFourierPartialSum (fun _ : T2 ↦ (1 : ℝ)) i j 0) k l = 1 := by
  rw [seqCesaroMean_def]
  simp only [Nat.cast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
    doubleFourierPartialSum_one_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hne : (((k + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hne]

/-- The integral of `doubleFejerKernel m n` over `(0, π) × (0, π)` equals `π² / 4`. -/
theorem integral_doubleFejerKernel_eq_pi_sq_div_four (m n : ℕ) :
    ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi, doubleFejerKernel m n t₁ t₂ =
      Real.pi ^ 2 / 4 := by
  have hces := doubleFourierCesaroMean_eq_integral (integrable_const (1 : ℝ)) m n 0
  have hLHS : doubleFourierCesaroMean (fun _ : T2 ↦ (1 : ℝ)) m n 0 = 1 := by
    rw [doubleFourierCesaroMean_def]; exact seqCesaroMean_one_zero m n
  have hsym4 : ∀ t₁ t₂ : ℝ, hSymm (fun _ : T2 ↦ (1 : ℝ)) 0 t₁ t₂ = 4 := fun _ _ ↦ by
    simp [hSymm_def]; norm_num
  rw [hLHS] at hces
  simp_rw [hsym4, intervalIntegral.integral_const_mul] at hces
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hces ⊢; linarith

/-- The integral of `evenDelayedKernel m r n q` over `(0, π) × (0, π)` equals `m * n * π² / 4`. -/
theorem integral_evenDelayedKernel_eq_mn_pi_sq_div_four {m n r q : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) :
    ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi, evenDelayedKernel m r n q t₁ t₂ =
      (m : ℝ) * n * Real.pi ^ 2 / 4 := by
  have hdel := doubleFourierDelayedMean_even_eq_integral
    (integrable_const (1 : ℝ)) hm hn hr hq 0
  have hLHS : doubleFourierDelayedMean (fun _ : T2 ↦ (1 : ℝ)) m (r * m) n (q * n) 0 = 1 := by
    rw [doubleFourierDelayedMean_def, seqDelayedMean_even_type _ hm hn hr hq]
    have hmr_pos : 0 < m * (r + 1) := Nat.mul_pos hm (Nat.succ_pos r)
    have hnq_pos : 0 < n * (q + 1) := Nat.mul_pos hn (Nat.succ_pos q)
    have h1 : ((m * (r + 1) : ℕ) : ℤ) - 1 = ((m * (r + 1) - 1 : ℕ) : ℤ) := by omega
    have h2 : ((n * (q + 1) : ℕ) : ℤ) - 1 = ((n * (q + 1) - 1 : ℕ) : ℤ) := by omega
    have h3 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
    have h4 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, h4, seqCesaroMean_one_zero, seqCesaroMean_one_zero,
      seqCesaroMean_one_zero, seqCesaroMean_one_zero]; ring
  have hsym4 : ∀ t₁ t₂ : ℝ, hSymm (fun _ : T2 ↦ (1 : ℝ)) 0 t₁ t₂ = 4 := fun _ _ ↦ by
    simp [hSymm_def]; norm_num
  rw [hLHS] at hdel
  simp_rw [hsym4, intervalIntegral.integral_const_mul] at hdel
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hm0, hn0, hpi] at hdel ⊢; linarith

/-- Equation (11): `∫₀^π ∫₀^π F_{m, 2m; n, 2n}(t₁, t₂) dt₁ dt₂ = π² / 4` for `m, n ≥ 1`. -/
theorem integral_secondDelayedKernel_eq_pi_sq_div_four {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi, secondDelayedKernel m n t₁ t₂ =
      Real.pi ^ 2 / 4 := by
  simp_rw [secondDelayedKernel_eq_evenDelayedKernel, intervalIntegral.integral_const_mul]
  rw [integral_evenDelayedKernel_eq_mn_pi_sq_div_four hm hn two_pos two_pos]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hm0, hn0]

private lemma integrable_hSymm_mul_evenDelayedKernel {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n r q : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) (w : T2) :
    Integrable (fun p : ℝ × ℝ ↦ hSymm f w p.1 p.2 * evenDelayedKernel m r n q p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let c₁ := (1 + 1 / (r : ℝ)) * (1 + 1 / (q : ℝ))
  let c₂ := (1 + 1 / (r : ℝ)) * (1 / (q : ℝ))
  let c₃ := (1 / (r : ℝ)) * (1 + 1 / (q : ℝ))
  let c₄ := 1 / ((r : ℝ) * q)
  have hI1 := (integrable_hSymm_mul_doubleFejerKernel hf
    (m * (r + 1) - 1) (n * (q + 1) - 1) w).const_mul c₁
  have hI2 := (integrable_hSymm_mul_doubleFejerKernel hf
    (m * (r + 1) - 1) (n - 1) w).const_mul c₂
  have hI3 := (integrable_hSymm_mul_doubleFejerKernel hf
    (m - 1) (n * (q + 1) - 1) w).const_mul c₃
  have hI4 := (integrable_hSymm_mul_doubleFejerKernel hf
    (m - 1) (n - 1) w).const_mul c₄
  refine ((((hI1.sub hI2).sub hI3).add hI4).const_mul ((m : ℝ) * n)).congr
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply, c₁, c₂, c₃, c₄]
  have he := evenDelayedKernel_eq_linComb hm hn hr hq p.1 p.2
  have hmul : evenDelayedKernel m r n q p.1 p.2 =
      ((m : ℝ) * n) * ((1 / ((m : ℝ) * n)) * evenDelayedKernel m r n q p.1 p.2) := by
    field_simp [hm0, hn0]
  rw [hmul, he]; field_simp [hm0, hn0, hr0, hq0]

private lemma integrable_phiDiff_mul_evenDelayedKernel {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n r q : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) (w : T2) :
    Integrable (fun p : ℝ × ℝ ↦ phiDiff f w p.1 p.2 * evenDelayedKernel m r n q p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))) := by
  have hA := integrable_hSymm_mul_evenDelayedKernel hf hm hn hr hq w
  have hB := (integrable_hSymm_mul_evenDelayedKernel (integrable_const 1) hm hn hr hq 0).const_mul
    (f w)
  have hsym4 : ∀ a b : ℝ, hSymm (fun _ : T2 ↦ (1 : ℝ)) 0 a b = 4 :=
    fun _ _ ↦ by simp [hSymm_def]; norm_num
  exact ((hA.sub hB).const_mul (1 / 4 : ℝ)).congr (Eventually.of_forall fun p ↦ by
    dsimp only [Pi.sub_apply]; rw [phiDiff_def, hsym4]; ring)

/-- Integral representation of the even-type approximation error `D_{m, rm; n, qn}(z)`
for `f ∈ L¹(T2)` and `m, n, r, q ≥ 1`. -/
theorem evenApproxErr_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n r q : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q) (z : T2) :
    evenApproxErr f m r n q z =
      (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          phiDiff f z t₁ t₂ * evenDelayedKernel m r n q t₁ t₂ := by
  have hle0 : 0 ≤ Real.pi := Real.pi_pos.le
  rw [evenApproxErr_def, doubleFourierDelayedMean_even_eq_integral hf hm hn hr hq z]
  have hf_eq : f z = (1 / ((m : ℝ) * n * Real.pi ^ 2)) *
      ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        (4 * f z) * evenDelayedKernel m r n q t₁ t₂ := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [integral_evenDelayedKernel_eq_mn_pi_sq_div_four hm hn hr hq]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hm0, hn0, hpi]
  rw [hf_eq, ← mul_sub]
  have hI_phi := integrable_phiDiff_mul_evenDelayedKernel hf hm hn hr hq z
  have hI_h := integrable_hSymm_mul_evenDelayedKernel hf hm hn hr hq z
  have hI_c : Integrable (fun p : ℝ × ℝ ↦ (4 * f z) * evenDelayedKernel m r n q p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))) := by
    have h1 := (integrable_hSymm_mul_evenDelayedKernel (integrable_const 1) hm hn hr hq 0).const_mul
      (f z)
    have hsym4 : ∀ a b : ℝ, hSymm (fun _ : T2 ↦ (1 : ℝ)) 0 a b = 4 :=
      fun _ _ ↦ by simp [hSymm_def]; norm_num
    exact h1.congr (Eventually.of_forall fun p ↦ by simp only [hsym4]; ring)
  rw [intervalIntegral.integral_of_le hle0]; simp_rw [intervalIntegral.integral_of_le hle0]
  rw [← integral_prod _ hI_h, ← integral_prod _ hI_c, ← integral_prod _ hI_phi,
    ← integral_sub hI_h hI_c,
    show (1 / ((m : ℝ) * n * Real.pi ^ 2)) =
      (4 / ((m : ℝ) * n * Real.pi ^ 2)) * (1 / 4 : ℝ) by ring,
    mul_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only [Pi.sub_apply]; rw [phiDiff_def]; ring)

/-- Equation (12): integral representation of the second-type approximation error
`D_{m, n}(z) = σ_{m, 2m; n, 2n}(f; z) - f(z)` for `f ∈ L¹(T2)` and `m, n ≥ 1`. -/
theorem approxErr_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : T2) :
    approxErr f m n z =
      (4 / Real.pi ^ 2) * ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
        phiDiff f z t₁ t₂ * secondDelayedKernel m n t₁ t₂ := by
  rw [approxErr_def, show doubleFourierDelayedMean f m (2 * m) n (2 * n) z - f z =
    evenApproxErr f m 2 n 2 z by rw [evenApproxErr_def],
    evenApproxErr_eq_integral hf hm hn two_pos two_pos z]
  simp_rw [secondDelayedKernel_eq_evenDelayedKernel]
  have hscal : ∀ t₁ t₂ : ℝ,
      phiDiff f z t₁ t₂ * ((1 / ((m : ℝ) * n)) * evenDelayedKernel m 2 n 2 t₁ t₂) =
      (1 / ((m : ℝ) * n)) * (phiDiff f z t₁ t₂ * evenDelayedKernel m 2 n 2 t₁ t₂) := fun _ _ ↦ by
    ring
  simp_rw [hscal, intervalIntegral.integral_const_mul]; ring

/-- Shifted difference representation of `evenApproxErr`:
`D_{m, rm; n, qn}(z + (z₁, z₂)) - D_{m, rm; n, qn}(z)` expressed via `HShiftDiff`. -/
theorem shiftDiff2D_evenApproxErr_eq_integral {f : T2 → ℝ} (hf : Integrable f haarT2)
    {m n r q : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q)
    (z₁ z₂ : ℝ) (z : T2) :
    shiftDiff2D z₁ z₂ (evenApproxErr f m r n q) z =
      (4 / ((m : ℝ) * n * Real.pi ^ 2)) *
        ∫ t₁ in (0)..Real.pi, ∫ t₂ in (0)..Real.pi,
          HShiftDiff f z z₁ z₂ t₁ t₂ * evenDelayedKernel m r n q t₁ t₂ := by
  have hle0 : 0 ≤ Real.pi := Real.pi_pos.le
  rw [shiftDiff2D_apply, evenApproxErr_eq_integral hf hm hn hr hq (z + mkT2 z₁ z₂),
    evenApproxErr_eq_integral hf hm hn hr hq z, ← mul_sub]
  congr 1
  have hI_shift := integrable_phiDiff_mul_evenDelayedKernel hf hm hn hr hq (z + mkT2 z₁ z₂)
  have hI_base := integrable_phiDiff_mul_evenDelayedKernel hf hm hn hr hq z
  have hI_diff : Integrable (fun p : ℝ × ℝ ↦
      HShiftDiff f z z₁ z₂ p.1 p.2 * evenDelayedKernel m r n q p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 Real.pi))) :=
    (hI_shift.sub hI_base).congr (Eventually.of_forall fun p ↦ by
      dsimp only [Pi.sub_apply]; rw [HShiftDiff_def]; ring)
  rw [intervalIntegral.integral_of_le hle0]
  simp_rw [intervalIntegral.integral_of_le hle0]
  rw [← integral_prod _ hI_shift, ← integral_prod _ hI_base, ← integral_prod _ hI_diff,
    ← integral_sub hI_shift hI_base]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    dsimp only [Pi.sub_apply]; rw [HShiftDiff_def]; ring)

end Papers.arxiv_2203_01989
