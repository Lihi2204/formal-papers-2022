module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Defs

import PaperLib.Analysis.SpecialFunctions.StirlingAppell
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lambert $W$ Root Inversion and Leading Logarithmic Asymptotics

Pure real-variable Lambert $W$ inversion and leading-order asymptotic deductions for the
formalization of R. B. Paris, *On the $\nu$-zeros of the Bessel functions of purely imaginary
order* (`arXiv:2204.09306v1`):

1. **Lambert $W$ root inversion**: `exists_abs_sub_zeroAsympApprox3_le` and
   `exists_abs_sub_zeroAsympApprox3_le_log_pow_div`, inverting
   $\Phi(\nu, x) = m + \pi/4 - (A_0/\nu + A_1/\nu^3 + A_2/\nu^5) + O(\nu^{-7})$ to the
   three-term approximation `zeroAsympApprox3` with sharp $O((\xi^7 (1 + \log(\lambda\xi)))^{-1})$
   and $O((\log(\lambda m))^6 / m^7)$ error bounds.
2. **Leading logarithmic asymptotic**: `tendsto_div_asympBaseXi_div_log_of_asymp`,
   `tendsto_div_pi_mul_div_log_of_asymp`, and bounded-remainder corollaries establishing
   $\nu_n \sim m_\pm / \log(\lambda m_\pm) \sim \pi n / \log n$.

## Main declarations

* `Papers.arxiv_2204_09306.exists_abs_sub_zeroAsympApprox3_le`,
  `Papers.arxiv_2204_09306.exists_abs_sub_zeroAsympApprox3_le_log_pow_div`,
  `Papers.arxiv_2204_09306.inv_asympBaseXi_pow_seven_mul_le`: Lambert $W$ root inversion
  estimates.
* `Papers.arxiv_2204_09306.tendsto_zeroAsympApprox3_sub_asympBaseXi`,
  `Papers.arxiv_2204_09306.tendsto_sub_zeroAsympApprox3_of_xi_bound`,
  `Papers.arxiv_2204_09306.tendsto_div_asympBaseXi_div_log_of_asymp`,
  `Papers.arxiv_2204_09306.tendsto_div_asympBaseXi_div_log_of_le`,
  `Papers.arxiv_2204_09306.tendsto_div_pi_mul_div_log_of_asymp`,
  `Papers.arxiv_2204_09306.tendsto_div_pi_mul_div_log_of_le`: leading logarithmic asymptotics.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2.1: `exists_abs_sub_zeroAsympApprox3_le`,
    `exists_abs_sub_zeroAsympApprox3_le_log_pow_div`, `tendsto_div_asympBaseXi_div_log_of_asymp`,
    `tendsto_div_pi_mul_div_log_of_asymp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Lambert $W$ root inversion -/

private lemma abs_asympSubCoeff_le (A0 A1 A2 : ℝ) {x m : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hL : 1 ≤ 1 + Real.log (phaseParam x * asympBaseXi x m)) :
    |asympSubCoeffB0 A0 x m| ≤ |A0| ∧
      |asympSubCoeffB1 A0 A1 x m| ≤ |A0| ^ 2 + |A1| + |A0| ^ 2 / 2 ∧
      |asympSubCoeffB2 A0 A1 A2 x m| ≤
        3 * |A1| * |A0| +
          |A0| * (|A0| ^ 2 + (|A0| ^ 2 + |A1| + |A0| ^ 2 / 2)) + |A2| +
          |A0| * (|A0| ^ 2 + |A1| + |A0| ^ 2 / 2) + |A0| ^ 3 / 6 := by
  have hL_pos : 0 < 1 + Real.log (phaseParam x * asympBaseXi x m) :=
    one_add_log_phaseParam_mul_asympBaseXi_pos hx hm
  have hb0 : |asympSubCoeffB0 A0 x m| ≤ |A0| := by
    rw [asympSubCoeffB0_def, abs_div, abs_neg, abs_of_pos hL_pos]
    exact div_le_self (abs_nonneg _) hL
  let B1 := |A0| ^ 2 + |A1| + |A0| ^ 2 / 2
  have hb1 : |asympSubCoeffB1 A0 A1 x m| ≤ B1 := by
    rw [asympSubCoeffB1_def, abs_div, abs_of_pos hL_pos]
    refine (div_le_self (abs_nonneg _) hL).trans ?_
    have h0sq : |A0| * |asympSubCoeffB0 A0 x m| ≤ |A0| ^ 2 := by rw [sq]; gcongr
    calc |A0 * asympSubCoeffB0 A0 x m - A1 - asympSubCoeffB0 A0 x m ^ 2 / 2|
        ≤ |A0| * |asympSubCoeffB0 A0 x m| + |A1| + |asympSubCoeffB0 A0 x m| ^ 2 / 2 := by
          grw [abs_sub, abs_sub]; simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat]; rfl
      _ ≤ B1 := by dsimp only [B1]; gcongr
  have hb2 : |asympSubCoeffB2 A0 A1 A2 x m| ≤
      3 * |A1| * |A0| + |A0| * (|A0| ^ 2 + B1) + |A2| + |A0| * B1 + |A0| ^ 3 / 6 := by
    rw [asympSubCoeffB2_def, abs_div, abs_of_pos hL_pos]
    refine (div_le_self (abs_nonneg _) hL).trans ?_
    let b0 := asympSubCoeffB0 A0 x m; let b1 := asympSubCoeffB1 A0 A1 x m
    calc |3 * A1 * b0 - A0 * (b0 ^ 2 - b1) - A2 - b0 * b1 + b0 ^ 3 / 6|
        ≤ 3 * |A1| * |b0| + |A0| * (|b0| ^ 2 + |b1|) + |A2| + |b0| * |b1| + |b0| ^ 3 / 6 := by
          grw [abs_add_le, abs_sub, abs_sub, abs_sub]
          simp only [abs_mul, abs_div, abs_pow, Nat.abs_ofNat]
          grw [abs_sub (b0 ^ 2) b1]; simp only [abs_pow]; rfl
      _ ≤ 3 * |A1| * |A0| + |A0| * (|A0| ^ 2 + B1) + |A2| + |A0| * B1 + |A0| ^ 3 / 6 := by gcongr
  exact ⟨hb0, hb1, hb2⟩

private lemma log_one_add_mul_sub_cubic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)| ≤ (13 / 12 : ℝ) * |u| ^ 4 := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_le : 1 + u ≤ 3 / 2 := by linarith [(abs_le.mp hu).2]
  have hbd : |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| ≤ |u| ^ 4 / 2 := by
    have h1 := Real.abs_log_one_add_sub_logTaylorPoly_le 3 hu
    have htp : Real.logTaylorPoly 3 u = u - u ^ 2 / 2 + u ^ 3 / 3 := by
      simp only [Real.logTaylorPoly_succ, Real.logTaylorPoly_zero]; norm_num; ring
    rw [htp] at h1; refine h1.trans_eq ?_; norm_num; ring
  rw [show (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) =
      (1 + u) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) + u ^ 4 / 3 by ring]
  calc |(_ : ℝ)|
      ≤ (1 + u) * |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| + |u| ^ 4 / 3 := by
        grw [abs_add_le, abs_mul]
        rw [abs_of_pos h1u_pos, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (3 / 2) * (|u| ^ 4 / 2) + |u| ^ 4 / 3 := by gcongr
    _ = (13 / 12 : ℝ) * |u| ^ 4 := by ring

private lemma inv_one_add_rem_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |u ^ 3 / (1 + u)| ≤ 2 * |u| ^ 3 ∧
      |(6 * u ^ 2 + 8 * u ^ 3 + 3 * u ^ 4) / (1 + u) ^ 3| ≤ 136 * |u| ^ 2 ∧
      |(-5 * u - 10 * u ^ 2 - 10 * u ^ 3 - 5 * u ^ 4 - u ^ 5) / (1 + u) ^ 5| ≤ 992 * |u| := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hpow {k m : ℕ} (hmk : m ≤ k) : |u| ^ k ≤ |u| ^ m :=
    pow_le_pow_of_le_one (abs_nonneg u) (hu.trans (by norm_num)) hmk
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_pow, abs_of_pos h1u_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1u_ge).trans_eq (by ring)
  · have h3 := hpow (by norm_num : 2 ≤ 3); have h4 := hpow (by norm_num : 2 ≤ 4)
    have hnum : |6 * u ^ 2 + 8 * u ^ 3 + 3 * u ^ 4| ≤ 17 * |u| ^ 2 := by
      grw [abs_add_le, abs_add_le]; simp only [abs_mul, abs_pow, Nat.abs_ofNat]; linarith
    have hden : (1 / 8 : ℝ) ≤ (1 + u) ^ 3 :=
      (by norm_num : (1 / 8 : ℝ) = (1 / 2) ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) h1u_ge 3)
    rw [abs_div, abs_pow, abs_of_pos h1u_pos]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)
  · have h2 := hpow (by norm_num : 1 ≤ 2); have h3 := hpow (by norm_num : 1 ≤ 3)
    have h4 := hpow (by norm_num : 1 ≤ 4); have h5 := hpow (by norm_num : 1 ≤ 5)
    simp only [pow_one] at h2 h3 h4 h5
    have hnum : |-5 * u - 10 * u ^ 2 - 10 * u ^ 3 - 5 * u ^ 4 - u ^ 5| ≤ 31 * |u| := by
      grw [abs_sub, abs_sub, abs_sub, abs_sub]
      simp only [abs_mul, abs_neg, abs_pow, Nat.abs_ofNat]; linarith
    have hden : (1 / 32 : ℝ) ≤ (1 + u) ^ 5 :=
      (by norm_num : (1 / 32 : ℝ) = (1 / 2) ^ 5).trans_le (pow_le_pow_left₀ (by norm_num) h1u_ge 5)
    rw [abs_div, abs_pow, abs_of_pos h1u_pos]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)

private lemma lambertW_poly_cancel (A0 A1 A2 b0 b1 b2 L t : ℝ)
    (hb0L : b0 * L = -A0) (hb1L : b1 * L = A0 * b0 - A1 - b0 ^ 2 / 2)
    (hb2L : b2 * L = 3 * A1 * b0 - A0 * (b0 ^ 2 - b1) - A2 - b0 * b1 + b0 ^ 3 / 6) :
    (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) * L +
        (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) ^ 2 * t / 2 -
        (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) ^ 3 * t ^ 2 / 6 +
        A0 * t * (1 - t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) +
          (t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5)) ^ 2) +
        A1 * t ^ 3 * (1 - 3 * (t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5))) + A2 * t ^ 5 =
      t ^ 7 *
        ((b0 * b2 + b1 ^ 2 / 2 + b1 * b2 * t ^ 2 + b2 ^ 2 * t ^ 4 / 2) -
          (3 * b0 ^ 2 * (b1 + b2 * t ^ 2) + 3 * b0 * t ^ 2 * (b1 + b2 * t ^ 2) ^ 2 +
            t ^ 4 * (b1 + b2 * t ^ 2) ^ 3) / 6 +
          A0 * (-b2 + 2 * b0 * (b1 + b2 * t ^ 2) + t ^ 2 * (b1 + b2 * t ^ 2) ^ 2) -
          3 * A1 * (b1 + b2 * t ^ 2)) := by
  set w := b1 + b2 * t ^ 2; set δ := b0 * t + b1 * t ^ 3 + b2 * t ^ 5; set u := t * δ
  have hδ : δ = b0 * t + t ^ 3 * w := by dsimp only [δ, w]; ring
  have h1 : δ * L = (b0 * L) * t + (b1 * L) * t ^ 3 + (b2 * L) * t ^ 5 := by dsimp only [δ]; ring
  have h2 : δ ^ 2 * t / 2 = b0 ^ 2 / 2 * t ^ 3 + b0 * b1 * t ^ 5 +
      t ^ 7 * (b0 * b2 + b1 ^ 2 / 2 + b1 * b2 * t ^ 2 + b2 ^ 2 * t ^ 4 / 2) := by
    dsimp only [δ]; ring
  have h3 : δ ^ 3 * t ^ 2 / 6 = b0 ^ 3 / 6 * t ^ 5 +
      t ^ 7 * ((3 * b0 ^ 2 * w + 3 * b0 * t ^ 2 * w ^ 2 + t ^ 4 * w ^ 3) / 6) := by
    rw [hδ]; ring
  have h4 : A0 * t * (1 - u + u ^ 2) = A0 * t - A0 * b0 * t ^ 3 + A0 * (b0 ^ 2 - b1) * t ^ 5 +
      t ^ 7 * (A0 * (-b2 + 2 * b0 * w + t ^ 2 * w ^ 2)) := by
    have hu : u = b0 * t ^ 2 + b1 * t ^ 4 + b2 * t ^ 6 := by dsimp only [u, δ]; ring
    have hu2 : u ^ 2 = b0 ^ 2 * t ^ 4 + 2 * b0 * t ^ 6 * w + t ^ 8 * w ^ 2 := by
      dsimp only [u]; rw [hδ]; ring
    rw [hu2, hu]; ring
  have h5 : A1 * t ^ 3 * (1 - 3 * u) = A1 * t ^ 3 - 3 * A1 * b0 * t ^ 5 - t ^ 7 * (3 * A1 * w) := by
    have hu : u = b0 * t ^ 2 + t ^ 4 * w := by dsimp only [u]; rw [hδ]; ring
    rw [hu]; ring
  rw [h1, hb0L, hb1L, hb2L, h2, h3, h4, h5]; ring

private lemma phaseResidual_poly_bound (A0 A1 A2 b0 b1 b2 L t B0 B1 B2 K_poly : ℝ)
    (ht_pos : 0 < t) (ht_le : t ≤ 1) (hb0 : |b0| ≤ B0) (hb1 : |b1| ≤ B1) (hb2 : |b2| ≤ B2)
    (hb0L : b0 * L = -A0) (hb1L : b1 * L = A0 * b0 - A1 - b0 ^ 2 / 2)
    (hb2L : b2 * L = 3 * A1 * b0 - A0 * (b0 ^ 2 - b1) - A2 - b0 * b1 + b0 ^ 3 / 6)
    (hK : K_poly = B0 * B2 + B1 ^ 2 / 2 + B1 * B2 + B2 ^ 2 / 2 +
      (3 * B0 ^ 2 * (B1 + B2) + 3 * B0 * (B1 + B2) ^ 2 + (B1 + B2) ^ 3) / 6 +
      |A0| * (B2 + 2 * B0 * (B1 + B2) + (B1 + B2) ^ 2) + 3 * |A1| * (B1 + B2)) :
    |(b0 * t + b1 * t ^ 3 + b2 * t ^ 5) * L + (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) ^ 2 * t / 2 -
        (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) ^ 3 * t ^ 2 / 6 +
        A0 * t * (1 - t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5) +
          (t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5)) ^ 2) +
        A1 * t ^ 3 * (1 - 3 * (t * (b0 * t + b1 * t ^ 3 + b2 * t ^ 5))) + A2 * t ^ 5| ≤
      K_poly * t ^ 7 := by
  let w : ℝ := b1 + b2 * t ^ 2; let W_bd : ℝ := B1 + B2
  have hB0 : 0 ≤ B0 := (abs_nonneg _).trans hb0; have hB1 : 0 ≤ B1 := (abs_nonneg _).trans hb1
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans hb2; have hW_nn : 0 ≤ W_bd := add_nonneg hB1 hB2
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht_pos.le ht_le
  have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht_pos.le ht_le
  have hw_le : |w| ≤ W_bd := by
    have h1 : |b1 + b2 * t ^ 2| ≤ |b1| + |b2| * t ^ 2 := by
      grw [abs_add_le]; rw [abs_mul, abs_pow, abs_of_pos ht_pos]
    exact h1.trans ((by gcongr : |b1| + |b2| * t ^ 2 ≤ B1 + B2 * 1).trans_eq
      (by dsimp only [W_bd]; ring))
  rw [lambertW_poly_cancel A0 A1 A2 b0 b1 b2 L t hb0L hb1L hb2L,
    abs_mul, abs_pow, abs_of_pos ht_pos, mul_comm (t ^ 7)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have p1 : |b0 * b2 + b1 ^ 2 / 2 + b1 * b2 * t ^ 2 + b2 ^ 2 * t ^ 4 / 2| ≤
      |b0| * |b2| + |b1| ^ 2 / 2 + |b1| * |b2| * t ^ 2 + |b2| ^ 2 * t ^ 4 / 2 := by
    grw [abs_add_le, abs_add_le, abs_add_le]
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos ht_pos, Nat.abs_ofNat]; rfl
  have p2 : |(3 * b0 ^ 2 * w + 3 * b0 * t ^ 2 * w ^ 2 + t ^ 4 * w ^ 3) / 6| ≤
      (3 * |b0| ^ 2 * |w| + 3 * |b0| * t ^ 2 * |w| ^ 2 + t ^ 4 * |w| ^ 3) / 6 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr; grw [abs_add_le, abs_add_le]
    simp only [abs_mul, abs_pow, abs_of_pos ht_pos, Nat.abs_ofNat]; rfl
  have p3 : |A0 * (-b2 + 2 * b0 * w + t ^ 2 * w ^ 2)| ≤
      |A0| * (|b2| + 2 * |b0| * |w| + t ^ 2 * |w| ^ 2) := by
    rw [abs_mul]; gcongr; grw [abs_add_le, abs_add_le]
    simp only [abs_neg, abs_mul, abs_pow, abs_of_pos ht_pos, Nat.abs_ofNat]; rfl
  calc |(_ : ℝ)|
      ≤ |b0 * b2 + b1 ^ 2 / 2 + b1 * b2 * t ^ 2 + b2 ^ 2 * t ^ 4 / 2| +
          |(3 * b0 ^ 2 * w + 3 * b0 * t ^ 2 * w ^ 2 + t ^ 4 * w ^ 3) / 6| +
          |A0 * (-b2 + 2 * b0 * w + t ^ 2 * w ^ 2)| + 3 * |A1| * |w| := by
        grw [abs_sub, abs_add_le, abs_sub]
        simp only [abs_mul, Nat.abs_ofNat]; rfl
    _ ≤ (|b0| * |b2| + |b1| ^ 2 / 2 + |b1| * |b2| * t ^ 2 + |b2| ^ 2 * t ^ 4 / 2) +
          (3 * |b0| ^ 2 * |w| + 3 * |b0| * t ^ 2 * |w| ^ 2 + t ^ 4 * |w| ^ 3) / 6 +
          |A0| * (|b2| + 2 * |b0| * |w| + t ^ 2 * |w| ^ 2) + 3 * |A1| * |w| :=
        add_le_add (add_le_add (add_le_add p1 p2) p3) le_rfl
    _ ≤ (B0 * B2 + B1 ^ 2 / 2 + B1 * B2 * 1 + B2 ^ 2 * 1 / 2) +
          (3 * B0 ^ 2 * W_bd + 3 * B0 * 1 * W_bd ^ 2 + 1 * W_bd ^ 3) / 6 +
          |A0| * (B2 + 2 * B0 * W_bd + 1 * W_bd ^ 2) + 3 * |A1| * W_bd := by gcongr
    _ = K_poly := by rw [hK]; dsimp only [W_bd]; ring

private lemma phaseResidual_bound_of_coeffs
    (A0 A1 A2 lam m ξ L b0 b1 b2 B0 B1 B2 B_sum K_poly νa C₂ : ℝ)
    (hξ_pos : 0 < ξ) (hξ2 : 2 ≤ ξ) (hξ_B : 2 * B_sum + 2 ≤ ξ) (hlam_pos : 0 < lam)
    (hb0 : |b0| ≤ B0) (hb1 : |b1| ≤ B1) (hb2 : |b2| ≤ B2)
    (hb0L : b0 * L = -A0) (hb1L : b1 * L = A0 * b0 - A1 - b0 ^ 2 / 2)
    (hb2L : b2 * L = 3 * A1 * b0 - A0 * (b0 ^ 2 - b1) - A2 - b0 * b1 + b0 ^ 3 / 6)
    (hL_log : L - 1 = Real.log (lam * ξ)) (hxm : ξ * (L - 1) = m)
    (hB_sum : B_sum = B0 + B1 + B2)
    (hK : K_poly = B0 * B2 + B1 ^ 2 / 2 + B1 * B2 + B2 ^ 2 / 2 +
      (3 * B0 ^ 2 * (B1 + B2) + 3 * B0 * (B1 + B2) ^ 2 + (B1 + B2) ^ 3) / 6 +
      |A0| * (B2 + 2 * B0 * (B1 + B2) + (B1 + B2) ^ 2) + 3 * |A1| * (B1 + B2))
    (hνa : νa = ξ + b0 / ξ + b1 / ξ ^ 3 + b2 / ξ ^ 5)
    (hC₂ : C₂ = (13 / 12 : ℝ) * B_sum ^ 4 + 2 * |A0| * B_sum ^ 3 +
      136 * |A1| * B_sum ^ 2 + 992 * |A2| * B_sum + K_poly) :
    ξ / 2 < νa ∧ νa < 2 * ξ ∧
      |νa * Real.log (lam * νa) - m + A0 / νa + A1 / νa ^ 3 + A2 / νa ^ 5| ≤ C₂ / ξ ^ 7 := by
  let t : ℝ := ξ⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hξ_pos
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let δ : ℝ := b0 * t + b1 * t ^ 3 + b2 * t ^ 5; let u : ℝ := t * δ
  have hνa_eq : νa = ξ + δ := by
    rw [hνa]; dsimp only [δ, t]; simp only [div_eq_mul_inv, inv_pow]; ring
  have hu_le : |u| ≤ B_sum * t ^ 2 := by
    have ht4 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht_pos.le ht_le (by norm_num)
    have ht6 : t ^ 6 ≤ t ^ 2 := pow_le_pow_of_le_one ht_pos.le ht_le (by norm_num)
    calc |u| = |b0 * t ^ 2 + b1 * t ^ 4 + b2 * t ^ 6| := by dsimp only [u, δ]; ring_nf
      _ ≤ |b0| * t ^ 2 + |b1| * t ^ 4 + |b2| * t ^ 6 := by
          grw [abs_add_le, abs_add_le]; simp only [abs_mul, abs_pow, abs_of_pos ht_pos]; rfl
      _ ≤ B0 * t ^ 2 + B1 * t ^ 2 + B2 * t ^ 2 := by
          gcongr
          · exact (abs_nonneg _).trans hb1
          · exact (abs_nonneg _).trans hb2
      _ = B_sum * t ^ 2 := by rw [hB_sum]; ring
  have hu_lt : |u| < 1 / 2 := by
    have ht_sq : t ^ 2 ≤ t := by nlinarith
    have hB_nn : 0 ≤ B_sum := by
      rw [hB_sum]
      linarith [(abs_nonneg _).trans hb0, (abs_nonneg _).trans hb1, (abs_nonneg _).trans hb2]
    calc |u| ≤ B_sum * t := hu_le.trans (mul_le_mul_of_nonneg_left ht_sq hB_nn)
      _ < (ξ / 2) * t := mul_lt_mul_of_pos_right (by linarith) ht_pos
      _ = 1 / 2 := by dsimp only [t]; field_simp [hξ_pos.ne']
  have h1u_pos : 0 < 1 + u := by linarith [(abs_lt.mp hu_lt).1]
  have hδ_u : ξ * u = δ := by dsimp only [u, t]; field_simp [hξ_pos.ne']
  have hξu : ξ + δ = ξ * (1 + u) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hνa_eq, hξu]; exact mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hu_lt).1]) hξ_pos
  · rw [hνa_eq, hξu]
    exact (mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hu_lt).2]) hξ_pos).trans_eq
      (mul_comm _ _)
  · have hlog_eq : νa * Real.log (lam * νa) - m =
        δ * L + δ ^ 2 * t / 2 - δ ^ 3 * t ^ 2 / 6 +
          ξ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)) := by
      rw [show lam * νa = (lam * ξ) * (1 + u) by rw [hνa_eq, hξu]; ring,
        Real.log_mul (mul_pos hlam_pos hξ_pos).ne' h1u_pos.ne', hνa_eq]
      have hu2 : ξ * u ^ 2 / 2 = δ ^ 2 * t / 2 := by dsimp only [u, t]; field_simp [hξ_pos.ne']
      have hu3 : ξ * u ^ 3 / 6 = δ ^ 3 * t ^ 2 / 6 := by dsimp only [u, t]; field_simp [hξ_pos.ne']
      calc (ξ + δ) * (Real.log (lam * ξ) + Real.log (1 + u)) - m
          = (ξ * (L - 1) - m) + δ * (L - 1) + ξ * (1 + u) * Real.log (1 + u) := by
            rw [← hL_log, hξu, ← hδ_u]; ring
        _ = δ * (L - 1) + (ξ * u + ξ * u ^ 2 / 2 - ξ * u ^ 3 / 6) +
              ξ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)) := by
            rw [hxm, sub_self, zero_add]; ring
        _ = _ := by rw [hδ_u, hu2, hu3]; ring
    have hpow_u (k : ℕ) : |u| ^ k ≤ (B_sum * t ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) hu_le k
    have hlog_rem : |ξ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6))| ≤
        (13 / 12 : ℝ) * B_sum ^ 4 * t ^ 7 := by
      rw [abs_mul, abs_of_pos hξ_pos]
      have h1 := (log_one_add_mul_sub_cubic_le hu_lt.le).trans
        (mul_le_mul_of_nonneg_left (hpow_u 4) (by norm_num))
      exact (mul_le_mul_of_nonneg_left h1 hξ_pos.le).trans_eq
        (by rw [show ξ * ((13 / 12 : ℝ) * (B_sum * t ^ 2) ^ 4) =
          (13 / 12 : ℝ) * B_sum ^ 4 * (ξ * t) * t ^ 7 by ring,
          show ξ * t = 1 from mul_inv_cancel₀ hξ_pos.ne', mul_one])
    have hinv1 : A0 / νa = A0 * t * (1 - u + u ^ 2) - A0 * t * (u ^ 3 / (1 + u)) := by
      rw [hνa_eq, hξu]; dsimp only [t]; field_simp [hξ_pos.ne', h1u_pos.ne']; ring
    have hinv3 : A1 / νa ^ 3 = A1 * t ^ 3 * (1 - 3 * u) +
        A1 * t ^ 3 * ((6 * u ^ 2 + 8 * u ^ 3 + 3 * u ^ 4) / (1 + u) ^ 3) := by
      rw [hνa_eq, hξu]; dsimp only [t]; field_simp [hξ_pos.ne', h1u_pos.ne']; ring
    have hinv5 : A2 / νa ^ 5 = A2 * t ^ 5 +
        A2 * t ^ 5 * ((-5 * u - 10 * u ^ 2 - 10 * u ^ 3 - 5 * u ^ 4 - u ^ 5) / (1 + u) ^ 5) := by
      rw [hνa_eq, hξu]; dsimp only [t]; field_simp [hξ_pos.ne', h1u_pos.ne']; ring
    obtain ⟨hr1, hr3, hr5⟩ := inv_one_add_rem_bounds hu_lt.le
    have hinv1_rem : |A0 * t * (u ^ 3 / (1 + u))| ≤ 2 * |A0| * B_sum ^ 3 * t ^ 7 := by
      rw [abs_mul, abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left
        (hr1.trans (mul_le_mul_of_nonneg_left (hpow_u 3) zero_le_two)) (by positivity)).trans_eq
        (by ring)
    have hinv3_rem : |A1 * t ^ 3 * ((6 * u ^ 2 + 8 * u ^ 3 + 3 * u ^ 4) / (1 + u) ^ 3)| ≤
        136 * |A1| * B_sum ^ 2 * t ^ 7 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left
        (hr3.trans (mul_le_mul_of_nonneg_left (hpow_u 2) (by norm_num))) (by positivity)).trans_eq
        (by ring)
    have hinv5_rem : |A2 * t ^ 5 *
        ((-5 * u - 10 * u ^ 2 - 10 * u ^ 3 - 5 * u ^ 4 - u ^ 5) / (1 + u) ^ 5)| ≤
        992 * |A2| * B_sum * t ^ 7 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left
        (hr5.trans (mul_le_mul_of_nonneg_left hu_le (by norm_num))) (by positivity)).trans_eq
        (by ring)
    have hpoly_bd := phaseResidual_poly_bound A0 A1 A2 b0 b1 b2 L t B0 B1 B2 K_poly
      ht_pos ht_le hb0 hb1 hb2 hb0L hb1L hb2L hK
    rw [show νa * Real.log (lam * νa) - m + A0 / νa + A1 / νa ^ 3 + A2 / νa ^ 5 =
        (δ * L + δ ^ 2 * t / 2 - δ ^ 3 * t ^ 2 / 6 + A0 * t * (1 - u + u ^ 2) +
          A1 * t ^ 3 * (1 - 3 * u) + A2 * t ^ 5) +
          ξ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)) -
          A0 * t * (u ^ 3 / (1 + u)) +
          A1 * t ^ 3 * ((6 * u ^ 2 + 8 * u ^ 3 + 3 * u ^ 4) / (1 + u) ^ 3) +
          A2 * t ^ 5 * ((-5 * u - 10 * u ^ 2 - 10 * u ^ 3 - 5 * u ^ 4 - u ^ 5) /
            (1 + u) ^ 5) by rw [hlog_eq, hinv1, hinv3, hinv5]; ring]
    grw [abs_add_le, abs_add_le, abs_sub, abs_add_le,
      hpoly_bd, hlog_rem, hinv1_rem, hinv3_rem, hinv5_rem]
    exact le_of_eq (by rw [hC₂]; dsimp only [t]; rw [inv_pow, div_eq_mul_inv]; ring)

private lemma exists_abs_phaseResidual_zeroAsympApprox3_le (A0 A1 A2 : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ M₁ > (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ m : ℝ, M₁ ≤ m →
      let ξ := asympBaseXi x m
      ξ / 2 < zeroAsympApprox3 A0 A1 A2 x m ∧ zeroAsympApprox3 A0 A1 A2 x m < 2 * ξ ∧
      2 ≤ ξ ∧ x + 1 ≤ ξ ∧ 4 ≤ 1 + Real.log (phaseParam x * ξ) ∧
      |A0| + 3 * |A1| + 5 * |A2| + 1 ≤ ξ / 2 ∧
      |zeroAsympApprox3 A0 A1 A2 x m *
          Real.log (phaseParam x * zeroAsympApprox3 A0 A1 A2 x m) - m +
          A0 / zeroAsympApprox3 A0 A1 A2 x m + A1 / zeroAsympApprox3 A0 A1 A2 x m ^ 3 +
          A2 / zeroAsympApprox3 A0 A1 A2 x m ^ 5| ≤ C₂ / ξ ^ 7 := by
  let B0 := |A0|; let B1 := |A0| ^ 2 + |A1| + |A0| ^ 2 / 2
  let B2 := 3 * |A1| * B0 + |A0| * (B0 ^ 2 + B1) + |A2| + B0 * B1 + B0 ^ 3 / 6
  let B_sum := B0 + B1 + B2
  let R_xi := max (max 2 (x + 1)) (max (2 * (|A0| + 3 * |A1| + 5 * |A2| + 1)) (2 * B_sum + 2))
  have hxi_ev := (tendsto_asympBaseXi_atTop hx).eventually_ge_atTop R_xi
  have hW_ev := (Real.tendsto_lambertW_atTop.comp
    (tendsto_id.const_mul_atTop (phaseParam_pos hx))).eventually_ge_atTop 3
  obtain ⟨M_raw, hM_raw⟩ :=
    ((hxi_ev.and hW_ev).and (eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
  let K_poly := B0 * B2 + B1 ^ 2 / 2 + B1 * B2 + B2 ^ 2 / 2 +
    (3 * B0 ^ 2 * (B1 + B2) + 3 * B0 * (B1 + B2) ^ 2 + (B1 + B2) ^ 3) / 6 +
    |A0| * (B2 + 2 * B0 * (B1 + B2) + (B1 + B2) ^ 2) + 3 * |A1| * (B1 + B2)
  let C₂ := (13 / 12 : ℝ) * B_sum ^ 4 + 2 * |A0| * B_sum ^ 3 + 136 * |A1| * B_sum ^ 2 +
    992 * |A2| * B_sum + K_poly
  refine ⟨max M_raw 1, by positivity, C₂, by positivity, fun m hm ↦ ?_⟩
  obtain ⟨⟨hxi_ge, hW_ge⟩, hm_pos⟩ := hM_raw m ((le_max_left _ _).trans hm)
  have hW_ge' : 3 ≤ Real.lambertW (phaseParam x * m) := hW_ge
  let ξ := asympBaseXi x m; let L := 1 + Real.log (phaseParam x * ξ)
  have hξ_pos : 0 < ξ := asympBaseXi_pos hx hm_pos
  have hξ2 : 2 ≤ ξ := (le_max_left _ _).trans ((le_max_left _ _).trans hxi_ge)
  have hξx : x + 1 ≤ ξ := (le_max_right _ _).trans ((le_max_left _ _).trans hxi_ge)
  have hξ_deriv : |A0| + 3 * |A1| + 5 * |A2| + 1 ≤ ξ / 2 := by
    linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hxi_ge)]
  have hξ_B : 2 * B_sum + 2 ≤ ξ := (le_max_right _ _).trans ((le_max_right _ _).trans hxi_ge)
  have hL4 : 4 ≤ L := by
    dsimp only [L]; rw [one_add_log_phaseParam_mul_asympBaseXi hx hm_pos]; linarith
  have hL_ne : L ≠ 0 := by linarith
  obtain ⟨hb0, hb1, hb2⟩ := abs_asympSubCoeff_le A0 A1 A2 hx hm_pos (by linarith)
  have hres := phaseResidual_bound_of_coeffs A0 A1 A2 (phaseParam x) m ξ L
    (asympSubCoeffB0 A0 x m) (asympSubCoeffB1 A0 A1 x m) (asympSubCoeffB2 A0 A1 A2 x m)
    B0 B1 B2 B_sum K_poly (zeroAsympApprox3 A0 A1 A2 x m) C₂ hξ_pos hξ2 hξ_B
    (phaseParam_pos hx) hb0 hb1 hb2
    (by dsimp only [L, ξ]; rw [asympSubCoeffB0_def]; exact div_mul_cancel₀ _ hL_ne)
    (by dsimp only [L, ξ]; rw [asympSubCoeffB1_def]; exact div_mul_cancel₀ _ hL_ne)
    (by dsimp only [L, ξ]; rw [asympSubCoeffB2_def]; exact div_mul_cancel₀ _ hL_ne)
    (by dsimp only [L]; ring)
    (by rw [show L - 1 = Real.log (phaseParam x * ξ) by dsimp only [L]; ring]
        exact asympBaseXi_mul_log hx hm_pos)
    rfl rfl (zeroAsympApprox3_eq_asympBaseXi_sub A0 A1 A2 hx hm_pos) rfl
  exact ⟨hres.1, hres.2.1, hξ2, hξx, hL4, hξ_deriv, hres.2.2⟩

private lemma mem_Ioo_asympBaseXi_window {x m ν : ℝ} (hx : 0 < x) (hm : 0 < m)
    (hξx : x + 1 ≤ asympBaseXi x m) (hν : x / 2 < ν)
    (hlow : m / 2 ≤ ν * Real.log (phaseParam x * ν))
    (hhigh : ν * Real.log (phaseParam x * ν) ≤ 3 * m / 2) :
    asympBaseXi x m / 2 < ν ∧ ν < 2 * asympBaseXi x m := by
  let ξ := asympBaseXi x m
  have hξ_pos : 0 < ξ := asympBaseXi_pos hx hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlam_pos : 0 < phaseParam x := phaseParam_pos hx
  have hmul := asympBaseXi_mul_log hx hm
  have hphase_half : phaseFn (ξ / 2) x < phaseFn ν x := by
    rw [phaseFn_def, phaseFn_def, show phaseParam x * (ξ / 2) = (phaseParam x * ξ) / 2 by ring,
      Real.log_div (mul_pos hlam_pos hξ_pos).ne' two_ne_zero, mul_sub,
      show (ξ / 2) * Real.log (phaseParam x * ξ) = (ξ * Real.log (phaseParam x * ξ)) / 2 by ring,
      hmul]
    linarith [mul_pos (half_pos hξ_pos) hlog2_pos]
  have hphase_dbl : phaseFn ν x < phaseFn (2 * ξ) x := by
    rw [phaseFn_def, phaseFn_def, show phaseParam x * (2 * ξ) = (phaseParam x * ξ) * 2 by ring,
      Real.log_mul (mul_pos hlam_pos hξ_pos).ne' two_ne_zero, mul_add,
      show (2 * ξ) * Real.log (phaseParam x * ξ) = 2 * (ξ * Real.log (phaseParam x * ξ)) by ring,
      hmul]
    linarith [mul_pos (mul_pos zero_lt_two hξ_pos) hlog2_pos]
  have hmono := strictMonoOn_phaseFn hx
  exact ⟨lt_of_not_ge fun hle ↦ not_le_of_gt hphase_half
      (hmono.monotoneOn hν (by rw [mem_Ioi]; linarith) hle),
    lt_of_not_ge fun hle ↦ not_le_of_gt hphase_dbl
      (hmono.monotoneOn (by rw [mem_Ioi]; linarith) hν hle)⟩

private lemma hasDerivAt_const_div_pow (c : ℝ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / s ^ k) (-(k : ℝ) * c / t ^ (k + 1)) t := by
  have hd := ((hasDerivAt_pow k t).inv (pow_ne_zero k ht)).const_mul c
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ div_eq_mul_inv c (s ^ k))).congr_deriv ?_
  have hp : t ^ (k - 1) * t ^ (k + 1) = (t ^ k) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero k ht)) (pow_ne_zero (k + 1) ht)]
  linear_combination -(k : ℝ) * c * hp

/-- **Lambert $W$ root inversion**: if `m ≥ M₀`, `x / 2 < ν`, and
`|phaseFn ν x - (m + π/4 - (A_0/ν + A_1/ν^3 + A_2/ν^5))| ≤ C₁ / ν^7`, then
`|ν - zeroAsympApprox3 A_0 A_1 A_2 x m| ≤ C / (ξ^7 * (1 + log (λ ξ)))`. -/
theorem exists_abs_sub_zeroAsympApprox3_le (A0 A1 A2 : ℝ) {x C₁ : ℝ}
    (hx : 0 < x) (hC₁ : 0 ≤ C₁) :
    ∃ M₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ m ν : ℝ, M₀ ≤ m → x / 2 < ν →
      |phaseFn ν x - (m + Real.pi / 4 - (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5))| ≤ C₁ / ν ^ 7 →
      |ν - zeroAsympApprox3 A0 A1 A2 x m| ≤
        C / (asympBaseXi x m ^ 7 * (1 + Real.log (phaseParam x * asympBaseXi x m))) := by
  obtain ⟨M₁, hM₁, C₂, hC₂, hres_approx⟩ := exists_abs_phaseResidual_zeroAsympApprox3_le A0 A1 A2 hx
  let K_small := |A0| * (2 / x) + |A1| * (2 / x) ^ 3 + |A2| * (2 / x) ^ 5
  let K_err := C₁ * (2 / x) ^ 7
  let M₀ := max M₁ (4 * (K_small + K_err) + 2); let C := 2 * (128 * C₁ + C₂)
  refine ⟨M₀, lt_of_lt_of_le hM₁ (le_max_left _ _), C, by positivity, fun m ν hm hν hphase ↦ ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm_pos : 0 < m := lt_of_lt_of_le hM₁ hm₁
  have hm_bd : 4 * (K_small + K_err) + 2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hνa_low, hνa_high, hξ2, hξx, hL4, hξ_deriv, happrox_bd⟩ := hres_approx m hm₁
  let ξ := asympBaseXi x m; let L := 1 + Real.log (phaseParam x * ξ)
  have hξ_pos : 0 < ξ := asympBaseXi_pos hx hm_pos
  have hν_pos : 0 < ν := lt_trans (half_pos hx) hν
  have hinv_lt : ν⁻¹ < 2 / x := by rw [inv_eq_one_div, div_lt_div_iff₀ hν_pos hx]; linarith
  have hinv_nn : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν_pos.le
  have hsmall_le : |A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5| ≤ K_small := by
    grw [abs_add_le, abs_add_le]
    simp only [div_eq_mul_inv, abs_mul, abs_pow, abs_inv, abs_of_pos hν_pos, ← inv_pow]
    dsimp only [K_small]; gcongr
  have herr_le : C₁ / ν ^ 7 ≤ K_err := by
    rw [div_eq_mul_inv, ← inv_pow]; exact mul_le_mul_of_nonneg_left (by gcongr) hC₁
  rw [show phaseFn ν x - (m + Real.pi / 4 - (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5)) =
      (ν * Real.log (phaseParam x * ν) - m) + (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5) by
    rw [phaseFn_def]; ring] at hphase
  have hmul_sub_m : |ν * Real.log (phaseParam x * ν) - m| ≤ K_small + K_err := by
    grw [show ν * Real.log (phaseParam x * ν) - m =
      ((ν * Real.log (phaseParam x * ν) - m) + (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5)) -
        (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5) by ring, abs_sub]; linarith
  obtain ⟨hν_low, hν_high⟩ := mem_Ioo_asympBaseXi_window hx hm_pos hξx hν
    (by linarith [(abs_le.mp hmul_sub_m).1]) (by linarith [(abs_le.mp hmul_sub_m).2])
  let g : ℝ → ℝ := fun t ↦ t * Real.log (phaseParam x * t) - m + A0 / t + A1 / t ^ 3 + A2 / t ^ 5
  let g' : ℝ → ℝ := fun t ↦
    1 + Real.log (phaseParam x * t) - A0 / t ^ 2 - 3 * A1 / t ^ 4 - 5 * A2 / t ^ 6
  have hg_deriv : ∀ t ∈ Icc (ξ / 2) (2 * ξ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hξ_pos) ht.1
    have h1 : HasDerivAt (fun s ↦ s * Real.log (phaseParam x * s) - m)
        (1 + Real.log (phaseParam x * t)) t :=
      ((hasDerivAt_phaseFn hx ht_pos).sub_const (Real.pi / 4 + m)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [phaseFn_def]; ring)
    convert ((h1.add (hasDerivAt_const_div_pow A0 (by norm_num : 1 ≤ 1) ht_pos.ne')).add
      (hasDerivAt_const_div_pow A1 (by norm_num : 1 ≤ 3) ht_pos.ne')).add
      (hasDerivAt_const_div_pow A2 (by norm_num : 1 ≤ 5) ht_pos.ne') using 1
    · ext s; dsimp only [g]; simp only [Pi.add_apply, pow_one]
    · dsimp only [g']; norm_num; ring
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlam_pos : 0 < phaseParam x := phaseParam_pos hx
  have hg'_ge : ∀ t ∈ interior (Icc (ξ / 2) (2 * ξ)), L / 2 ≤ deriv g t := fun t ht ↦ by
    have htIcc := interior_subset ht; rw [(hg_deriv t htIcc).deriv]
    have ht_ge : ξ / 2 ≤ t := htIcc.1; have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hξ_pos) ht_ge
    have ht1 : 1 ≤ t := (by linarith : (1 : ℝ) ≤ ξ / 2).trans ht_ge
    have hlog_ge : L - 1 ≤ 1 + Real.log (phaseParam x * t) := by
      have hlog_mono := Real.log_le_log (mul_pos hlam_pos (half_pos hξ_pos))
        (mul_le_mul_of_nonneg_left ht_ge hlam_pos.le)
      rw [show phaseParam x * (ξ / 2) = (phaseParam x * ξ) / 2 by ring,
        Real.log_div (mul_pos hlam_pos hξ_pos).ne' two_ne_zero] at hlog_mono
      linarith
    have hpow_ge {k : ℕ} (hk : 2 ≤ k) : ξ / 2 ≤ t ^ k :=
      ((by nlinarith : ξ / 2 ≤ (ξ / 2) ^ 2).trans (pow_le_pow_left₀ (by linarith) ht_ge 2)).trans
        (pow_le_pow_right₀ ht1 hk)
    have htail : |A0 / t ^ 2 + 3 * A1 / t ^ 4 + 5 * A2 / t ^ 6| ≤ 1 := by
      grw [abs_add_le, abs_add_le]
      simp only [abs_div, abs_mul, abs_pow, abs_of_pos ht_pos, Nat.abs_ofNat]
      calc |A0| / t ^ 2 + 3 * |A1| / t ^ 4 + 5 * |A2| / t ^ 6
          ≤ (|A0| + 3 * |A1| + 5 * |A2|) / (ξ / 2) := by
            rw [add_div, add_div]; gcongr <;> exact hpow_ge (by norm_num)
        _ ≤ 1 := by rw [div_le_one (half_pos hξ_pos)]; linarith
    dsimp only [g']; linarith [(le_abs_self _).trans htail]
  have hdiff_le : (L / 2) * |ν - zeroAsympApprox3 A0 A1 A2 x m| ≤
      |g ν - g (zeroAsympApprox3 A0 A1 A2 x m)| := by
    have hcont : ContinuousOn g (Icc (ξ / 2) (2 * ξ)) := fun t ht ↦
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (interior (Icc (ξ / 2) (2 * ξ))) := fun t ht ↦
      (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    rcases le_total ν (zeroAsympApprox3 A0 A1 A2 x m) with hle | hle
    · have hmv := (convex_Icc (ξ / 2) (2 * ξ)).mul_sub_le_image_sub_of_le_deriv
        hcont hdiff hg'_ge ν ⟨hν_low.le, hν_high.le⟩ _ ⟨hνa_low.le, hνa_high.le⟩ hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm (g ν)]
      exact hmv.trans (le_abs_self _)
    · have hmv := (convex_Icc (ξ / 2) (2 * ξ)).mul_sub_le_image_sub_of_le_deriv
        hcont hdiff hg'_ge _ ⟨hνa_low.le, hνa_high.le⟩ ν ⟨hν_low.le, hν_high.le⟩ hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hmv.trans (le_abs_self _)
  have hgν_le : |g ν| ≤ 128 * C₁ / ξ ^ 7 := by
    have hpow : (ξ / 2) ^ 7 ≤ ν ^ 7 := pow_le_pow_left₀ (half_pos hξ_pos).le hν_low.le 7
    refine ((by dsimp only [g]; ring_nf :
      |g ν| = |(ν * Real.log (phaseParam x * ν) - m) + (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5)|) ▸
      hphase.trans (div_le_div_of_nonneg_left hC₁ (by positivity) hpow)).trans_eq
        (by rw [div_pow]; norm_num; ring)
  have hg_sum_le : |g ν - g (zeroAsympApprox3 A0 A1 A2 x m)| ≤ (128 * C₁ + C₂) / ξ ^ 7 :=
    (abs_sub _ _).trans ((add_le_add hgν_le happrox_bd).trans_eq (by ring))
  have hL_pos : 0 < L := by linarith
  rw [show 1 + Real.log (phaseParam x * asympBaseXi x m) = L from rfl]
  exact ((le_div_iff₀' (half_pos hL_pos)).mpr (hdiff_le.trans hg_sum_le)).trans_eq
    (by dsimp only [C, ξ]; field_simp [hξ_pos.ne', hL_pos.ne'])

/-- Sharp denominator comparison converting `(ξ^7 * (1 + log (λ ξ)))⁻¹` to
`(log (λ m))^6 / m^7` for `λ m ≥ exp 1`. -/
theorem inv_asympBaseXi_pow_seven_mul_le {x m : ℝ} (hx : 0 < x)
    (hm : Real.exp 1 / phaseParam x ≤ m) :
    1 / (asympBaseXi x m ^ 7 * (1 + Real.log (phaseParam x * asympBaseXi x m))) ≤
      (Real.log (phaseParam x * m)) ^ 6 / m ^ 7 := by
  have hlam : 0 < phaseParam x := phaseParam_pos hx
  have hexp : Real.exp 1 ≤ phaseParam x * m := by rwa [div_le_iff₀' hlam] at hm
  have hm_pos : 0 < m := lt_of_lt_of_le (div_pos (Real.exp_pos 1) hlam) hm
  have hW_pos : 0 < Real.lambertW (phaseParam x * m) := Real.lambertW_pos (mul_pos hlam hm_pos)
  have hW_le : Real.lambertW (phaseParam x * m) ≤ Real.log (phaseParam x * m) :=
    Real.lambertW_le_log hexp
  have hlog_pos : 0 < Real.log (phaseParam x * m) := hW_pos.trans_le hW_le
  rw [one_add_log_phaseParam_mul_asympBaseXi hx hm_pos, asympBaseXi_def,
    show 1 / ((m / Real.lambertW (phaseParam x * m)) ^ 7 *
        (1 + Real.lambertW (phaseParam x * m))) =
      (Real.lambertW (phaseParam x * m) / (1 + Real.lambertW (phaseParam x * m))) *
        (Real.lambertW (phaseParam x * m) ^ 6 / m ^ 7) by field_simp [hm_pos.ne', hW_pos.ne']]
  calc _ ≤ 1 * (Real.lambertW (phaseParam x * m) ^ 6 / m ^ 7) := by
        gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
    _ ≤ (Real.log (phaseParam x * m)) ^ 6 / m ^ 7 := by rw [one_mul]; gcongr

/-- **Lambert $W$ root inversion** in `(log (λ m))^6 / m^7` form. -/
theorem exists_abs_sub_zeroAsympApprox3_le_log_pow_div (A0 A1 A2 : ℝ) {x C₁ : ℝ}
    (hx : 0 < x) (hC₁ : 0 ≤ C₁) :
    ∃ M₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ m ν : ℝ, M₀ ≤ m → x / 2 < ν →
      |phaseFn ν x - (m + Real.pi / 4 - (A0 / ν + A1 / ν ^ 3 + A2 / ν ^ 5))| ≤ C₁ / ν ^ 7 →
      |ν - zeroAsympApprox3 A0 A1 A2 x m| ≤ C * (Real.log (phaseParam x * m)) ^ 6 / m ^ 7 := by
  obtain ⟨M₁, hM₁, C, hC, hbd⟩ := exists_abs_sub_zeroAsympApprox3_le A0 A1 A2 hx hC₁
  refine ⟨max M₁ (Real.exp 1 / phaseParam x), lt_of_lt_of_le hM₁ (le_max_left _ _), C, hC,
    fun m ν hm hν hphase ↦ ?_⟩
  have h1 := hbd m ν ((le_max_left _ _).trans hm) hν hphase
  have h2 := inv_asympBaseXi_pow_seven_mul_le hx ((le_max_right _ _).trans hm)
  exact h1.trans (by rw [div_eq_mul_one_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hC)

/-! ### Leading logarithmic asymptotic -/

/-- The sub-leading correction terms in `zeroAsympApprox3` vanish as `m → +∞`:
`zeroAsympApprox3 A_0 A_1 A_2 x m - asympBaseXi x m → 0`. -/
theorem tendsto_zeroAsympApprox3_sub_asympBaseXi (A0 A1 A2 : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℝ ↦ zeroAsympApprox3 A0 A1 A2 x m - asympBaseXi x m) atTop (𝓝 0) := by
  let B0 := |A0|; let B1 := |A0| ^ 2 + |A1| + |A0| ^ 2 / 2
  let B2 := 3 * |A1| * B0 + |A0| * (B0 ^ 2 + B1) + |A2| + B0 * B1 + B0 ^ 3 / 6
  let K := B0 + B1 + B2
  have hxi_atTop := tendsto_asympBaseXi_atTop hx
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := K)).div_atTop hxi_atTop)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hxi_atTop.eventually_ge_atTop 1] with m hm hξ1
  have hξ_pos : 0 < asympBaseXi x m := asympBaseXi_pos hx hm
  have hL1 : 1 ≤ 1 + Real.log (phaseParam x * asympBaseXi x m) := by
    rw [one_add_log_phaseParam_mul_asympBaseXi hx hm]
    linarith [Real.lambertW_pos (mul_pos (phaseParam_pos hx) hm)]
  obtain ⟨hb0, hb1, hb2⟩ := abs_asympSubCoeff_le A0 A1 A2 hx hm hL1
  rw [zeroAsympApprox3_eq_asympBaseXi_sub A0 A1 A2 hx hm, Real.norm_eq_abs,
    show asympBaseXi x m + asympSubCoeffB0 A0 x m / asympBaseXi x m +
        asympSubCoeffB1 A0 A1 x m / asympBaseXi x m ^ 3 +
        asympSubCoeffB2 A0 A1 A2 x m / asympBaseXi x m ^ 5 - asympBaseXi x m =
      asympSubCoeffB0 A0 x m / asympBaseXi x m +
        asympSubCoeffB1 A0 A1 x m / asympBaseXi x m ^ 3 +
        asympSubCoeffB2 A0 A1 A2 x m / asympBaseXi x m ^ 5 by ring]
  grw [abs_add_le, abs_add_le]; simp only [abs_div, abs_pow, abs_of_pos hξ_pos]
  calc |asympSubCoeffB0 A0 x m| / asympBaseXi x m +
        |asympSubCoeffB1 A0 A1 x m| / asympBaseXi x m ^ 3 +
        |asympSubCoeffB2 A0 A1 A2 x m| / asympBaseXi x m ^ 5
      ≤ B0 / asympBaseXi x m + B1 / asympBaseXi x m + B2 / asympBaseXi x m := by
        gcongr <;> exact le_self_pow₀ hξ1 (by norm_num)
    _ = K / asympBaseXi x m := by dsimp only [K]; ring

/-- Any sequence within `O((ξ^7 (1 + log(λ ξ)))^{-1})` of `zeroAsympApprox3` has
`ν n - zeroAsympApprox3 ... → 0`. -/
theorem tendsto_sub_zeroAsympApprox3_of_xi_bound {A0 A1 A2 x C : ℝ} (hx : 0 < x)
    {m ν : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hν : ∀ᶠ n : ℕ in atTop,
      |ν n - zeroAsympApprox3 A0 A1 A2 x (m n)| ≤
        C / (asympBaseXi x (m n) ^ 7 * (1 + Real.log (phaseParam x * asympBaseXi x (m n))))) :
    Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3 A0 A1 A2 x (m n)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ asympBaseXi x (m n) ^ 7) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 7 ≠ 0)).comp ((tendsto_asympBaseXi_atTop hx).comp hm)
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |C|)).div_atTop hpow)
  filter_upwards [hν, hm.eventually_gt_atTop 0] with n hn hmn
  have hL1 : 1 ≤ 1 + Real.log (phaseParam x * asympBaseXi x (m n)) := by
    rw [one_add_log_phaseParam_mul_asympBaseXi hx hmn]
    linarith [Real.lambertW_pos (mul_pos (phaseParam_pos hx) hmn)]
  have hξ_pos : 0 < asympBaseXi x (m n) := asympBaseXi_pos hx hmn
  rw [Real.norm_eq_abs]
  exact hn.trans ((div_le_div_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (div_le_div_of_nonneg_left (abs_nonneg C) (by positivity)
      (le_mul_of_one_le_right (by positivity) hL1)))

/-- **Leading logarithmic asymptotic**: if `m n → +∞` and
`ν n - zeroAsympApprox3 A_0 A_1 A_2 x (m n) → 0`, then
`ν n / (m n / log (phaseParam x * m n)) → 1`. -/
theorem tendsto_div_asympBaseXi_div_log_of_asymp {A0 A1 A2 x : ℝ} (hx : 0 < x)
    {m ν : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hν : Tendsto (fun n : ℕ ↦ ν n - zeroAsympApprox3 A0 A1 A2 x (m n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ν n / (m n / Real.log (phaseParam x * m n))) atTop (𝓝 1) := by
  have hsub_xi : Tendsto (fun n ↦ ν n - asympBaseXi x (m n)) atTop (𝓝 0) := by
    simpa [sub_add_sub_cancel] using
      hν.add ((tendsto_zeroAsympApprox3_sub_asympBaseXi A0 A1 A2 hx).comp hm)
  have hxi_atTop := (tendsto_asympBaseXi_atTop hx).comp hm
  have hratio_xi : Tendsto (fun n ↦ ν n / asympBaseXi x (m n)) atTop (𝓝 1) := by
    have h10 : Tendsto (fun n ↦ 1 + (ν n - asympBaseXi x (m n)) / asympBaseXi x (m n))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hsub_xi.div_atTop hxi_atTop)
    refine h10.congr' ?_
    filter_upwards [hxi_atTop.eventually_gt_atTop 0] with n hξ
    dsimp only [Function.comp_apply] at hξ; field_simp [hξ.ne']; ring
  have hprod : Tendsto (fun n ↦ (ν n / asympBaseXi x (m n)) *
      (asympBaseXi x (m n) / (m n / Real.log (phaseParam x * m n)))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_one] using
      hratio_xi.mul ((tendsto_asympBaseXi_div_log_atTop hx).comp hm)
  refine hprod.congr' ?_
  filter_upwards [hxi_atTop.eventually_gt_atTop 0] with n hξ
  dsimp only [Function.comp_apply] at hξ; exact div_mul_div_cancel₀ hξ.ne'

private lemma tendsto_zero_of_abs_le_div_pow6 {f g : ℕ → ℝ} {C : ℝ}
    (hg : Tendsto g atTop atTop) (hfg : ∀ᶠ n in atTop, |f n| ≤ C / g n ^ 6) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' (hfg.mono fun _ hn ↦
    hn.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)))
    ((tendsto_const_nhds (x := |C|)).div_atTop
      ((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hg))

/-- Bounded-remainder form of `tendsto_div_asympBaseXi_div_log_of_asymp` from
`|ν n - zeroAsympApprox3 A_0 A_1 A_2 x (m n)| ≤ C / m n ^ 6`. -/
theorem tendsto_div_asympBaseXi_div_log_of_le {A0 A1 A2 x C : ℝ} (hx : 0 < x)
    {m ν : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hν : ∀ᶠ n : ℕ in atTop, |ν n - zeroAsympApprox3 A0 A1 A2 x (m n)| ≤ C / m n ^ 6) :
    Tendsto (fun n : ℕ ↦ ν n / (m n / Real.log (phaseParam x * m n))) atTop (𝓝 1) :=
  tendsto_div_asympBaseXi_div_log_of_asymp hx hm (tendsto_zero_of_abs_le_div_pow6 hm hν)

private lemma tendsto_shift_mul_pi_atTop (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + s) * Real.pi) atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos

/-- **Leading $\pi n / \log n$ asymptotic**: if `m n = (n + s) * π` and
`ν n - zeroAsympApprox3 A_0 A_1 A_2 x (m n) → 0`, then `ν n / (n * π / log n) → 1`. -/
theorem tendsto_div_pi_mul_div_log_of_asymp {A0 A1 A2 x : ℝ} (s : ℝ) (hx : 0 < x)
    {ν : ℕ → ℝ}
    (hν : Tendsto (fun n : ℕ ↦
      ν n - zeroAsympApprox3 A0 A1 A2 x (((n : ℝ) + s) * Real.pi)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + s) * Real.pi
  have hm : Tendsto m atTop atTop := tendsto_shift_mul_pi_atTop s
  have h1 := tendsto_div_asympBaseXi_div_log_of_asymp hx hm hν
  have hs_div : Tendsto (fun n : ℕ ↦ 1 + s / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := s)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  let c0 : ℝ := phaseParam x * Real.pi
  have hc0_pos : 0 < c0 := mul_pos (phaseParam_pos hx) Real.pi_pos
  have hlog_c :
      Tendsto (fun n : ℕ ↦ Real.log (c0 * (1 + s / (n : ℝ)))) atTop (𝓝 (Real.log c0)) :=
    (Real.continuousAt_log hc0_pos.ne').tendsto.comp (by simpa using tendsto_const_nhds.mul hs_div)
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (phaseParam x * m n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 + Real.log (c0 * (1 + s / (n : ℝ))) / Real.log (n : ℝ))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (hlog_c.div_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    refine h2.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
      hs_div.eventually (Ioi_mem_nhds zero_lt_one)] with n hn1 h1s
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
    have hprod_eq : phaseParam x * m n = (n : ℝ) * (c0 * (1 + s / (n : ℝ))) := by
      dsimp only [m, c0]; field_simp [hn_pos.ne']
    rw [hprod_eq, Real.log_mul hn_pos.ne' (mul_pos hc0_pos h1s).ne']
    field_simp [(Real.log_pos hn1).ne']
  have hscale : Tendsto (fun n : ℕ ↦ (m n / Real.log (phaseParam x * m n)) /
      ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 + s / (n : ℝ)) *
        (Real.log (phaseParam x * m n) / Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one, mul_one] using hs_div.mul (hlog_ratio.inv₀ one_ne_zero)
    refine hdiv.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
      ((tendsto_id.const_mul_atTop (phaseParam_pos hx)).comp hm).eventually_gt_atTop 1]
      with n hn1 harg
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
    dsimp only [m]
    field_simp [hn_pos.ne', Real.pi_pos.ne', (Real.log_pos hn1).ne', (Real.log_pos harg).ne']
  have hprod : Tendsto (fun n : ℕ ↦ (ν n / (m n / Real.log (phaseParam x * m n))) *
      ((m n / Real.log (phaseParam x * m n)) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))))
      atTop (𝓝 1) := by simpa only [mul_one] using h1.mul hscale
  refine hprod.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0,
    ((tendsto_id.const_mul_atTop (phaseParam_pos hx)).comp hm).eventually_gt_atTop 1]
    with n hmn harg
  exact div_mul_div_cancel₀ (div_ne_zero hmn.ne' (Real.log_pos harg).ne')

/-- Bounded-remainder form of `tendsto_div_pi_mul_div_log_of_asymp` from
`|ν n - zeroAsympApprox3 A_0 A_1 A_2 x (((n : ℝ) + s) * π)| ≤ C / (((n : ℝ) + s) * π) ^ 6`. -/
theorem tendsto_div_pi_mul_div_log_of_le {A0 A1 A2 x C : ℝ} (s : ℝ) (hx : 0 < x)
    {ν : ℕ → ℝ}
    (hν : ∀ᶠ n : ℕ in atTop,
      |ν n - zeroAsympApprox3 A0 A1 A2 x (((n : ℝ) + s) * Real.pi)| ≤
        C / (((n : ℝ) + s) * Real.pi) ^ 6) :
    Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) :=
  tendsto_div_pi_mul_div_log_of_asymp s hx
    (tendsto_zero_of_abs_le_div_pow6 (tendsto_shift_mul_pi_atTop s) hν)

end Papers.arxiv_2204_09306

end
