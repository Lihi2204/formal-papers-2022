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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Truncated Asymptotic Series Polynomials and Tangent Inversion

Pure real-variable tangent-inversion machinery for the formalization of R. B. Paris,
*On the $\nu$-zeros of the Bessel functions of purely imaginary order* (`arXiv:2204.09306v1`):

1. **Truncated asymptotic series and tangent-inversion approximant**: `evenSeriesPoly`,
   `oddSeriesPoly`, `epsApprox3`, and their basic tail bounds for `ν ≥ 1`.
2. **Tangent inversion**: `exists_abs_sub_epsApprox3_le`, inverting
   $\sin \varepsilon \, E(\nu) - \cos \varepsilon \, O(\nu) = O(\nu^{-7})$ to
   $\varepsilon = A_0 / \nu + A_1 / \nu^3 + A_2 / \nu^5 + O(\nu^{-7})$ via the mean value
   theorem on $\tan$ and complex exponential Taylor bounds on $\sin$ and $\cos$.

## Main declarations

* `Papers.arxiv_2204_09306.evenSeriesPoly`, `Papers.arxiv_2204_09306.evenSeriesPoly_def`,
  `Papers.arxiv_2204_09306.oddSeriesPoly`, `Papers.arxiv_2204_09306.oddSeriesPoly_def`,
  `Papers.arxiv_2204_09306.epsApprox3`, `Papers.arxiv_2204_09306.epsApprox3_def`: truncated
  series polynomials and three-term tangent-inversion approximant.
* `Papers.arxiv_2204_09306.abs_evenSeriesPoly_sub_one_le`,
  `Papers.arxiv_2204_09306.abs_oddSeriesPoly_le`,
  `Papers.arxiv_2204_09306.abs_epsApprox3_le`: large-order bounds on `evenSeriesPoly - 1`,
  `oddSeriesPoly`, and `epsApprox3` for `1 ≤ ν`.
* `Papers.arxiv_2204_09306.exists_abs_sub_epsApprox3_le`: rigorous $O(\nu^{-7})$
  tangent-inversion estimate.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2:
    `evenSeriesPoly`, `oddSeriesPoly`, `epsApprox3`, `exists_abs_sub_epsApprox3_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Truncated asymptotic series and tangent-inversion approximant -/

/-- Even-power truncated asymptotic series `1 - a_2 / ν^2 + a_4 / ν^4 - a_6 / ν^6`. -/
def evenSeriesPoly (a : ℕ → ℝ) (ν : ℝ) : ℝ :=
  1 - a 2 / ν ^ 2 + a 4 / ν ^ 4 - a 6 / ν ^ 6

/-- Definitional unfolding of `evenSeriesPoly`. -/
theorem evenSeriesPoly_def (a : ℕ → ℝ) (ν : ℝ) :
    evenSeriesPoly a ν = 1 - a 2 / ν ^ 2 + a 4 / ν ^ 4 - a 6 / ν ^ 6 := by
  rfl

/-- Odd-power truncated asymptotic series `a_1 / ν - a_3 / ν^3 + a_5 / ν^5`. -/
def oddSeriesPoly (a : ℕ → ℝ) (ν : ℝ) : ℝ :=
  a 1 / ν - a 3 / ν ^ 3 + a 5 / ν ^ 5

/-- Definitional unfolding of `oddSeriesPoly`. -/
theorem oddSeriesPoly_def (a : ℕ → ℝ) (ν : ℝ) :
    oddSeriesPoly a ν = a 1 / ν - a 3 / ν ^ 3 + a 5 / ν ^ 5 := by
  rfl

/-- Three-term tangent-inversion approximant `A_0 / ν + A_1 / ν^3 + A_2 / ν^5`. -/
def epsApprox3 (a : ℕ → ℝ) (ν : ℝ) : ℝ :=
  tanInvCoeffA0 a / ν + tanInvCoeffA1 a / ν ^ 3 + tanInvCoeffA2 a / ν ^ 5

/-- Definitional unfolding of `epsApprox3`. -/
theorem epsApprox3_def (a : ℕ → ℝ) (ν : ℝ) :
    epsApprox3 a ν =
      tanInvCoeffA0 a / ν + tanInvCoeffA1 a / ν ^ 3 + tanInvCoeffA2 a / ν ^ 5 := by
  rfl

/-! ### Tangent inversion -/

/-- Large-order deviation bound `|evenSeriesPoly a ν - 1| ≤ (|a 2| + |a 4| + |a 6|) / ν^2` for
`1 ≤ ν`. -/
theorem abs_evenSeriesPoly_sub_one_le (a : ℕ → ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    |evenSeriesPoly a ν - 1| ≤ (|a 2| + |a 4| + |a 6|) / ν ^ 2 := by
  rw [evenSeriesPoly_def]
  have hνpos : 0 < ν := by linarith
  have h4 : ν ^ 2 ≤ ν ^ 4 := pow_le_pow_right₀ hν (by norm_num)
  have h6 : ν ^ 2 ≤ ν ^ 6 := pow_le_pow_right₀ hν (by norm_num)
  calc |1 - a 2 / ν ^ 2 + a 4 / ν ^ 4 - a 6 / ν ^ 6 - 1|
      = |-(a 2 / ν ^ 2) + a 4 / ν ^ 4 - a 6 / ν ^ 6| := by ring_nf
    _ ≤ |a 2| / ν ^ 2 + |a 4| / ν ^ 4 + |a 6| / ν ^ 6 := by
        grw [abs_sub, abs_add_le, abs_neg]; simp only [abs_div, abs_pow, abs_of_pos hνpos]; rfl
    _ ≤ (|a 2| + |a 4| + |a 6|) / ν ^ 2 := by rw [add_div, add_div]; gcongr

private lemma abs_oddThree_le (c1 c3 c5 : ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    |c1 / ν + c3 / ν ^ 3 + c5 / ν ^ 5| ≤ (|c1| + |c3| + |c5|) / ν := by
  have hνpos : 0 < ν := by linarith
  have h3 : ν ≤ ν ^ 3 := le_self_pow₀ hν (by norm_num)
  have h5 : ν ≤ ν ^ 5 := le_self_pow₀ hν (by norm_num)
  calc |c1 / ν + c3 / ν ^ 3 + c5 / ν ^ 5|
      ≤ |c1| / ν + |c3| / ν ^ 3 + |c5| / ν ^ 5 := by
        grw [abs_add_le, abs_add_le]; simp only [abs_div, abs_pow, abs_of_pos hνpos]; rfl
    _ ≤ (|c1| + |c3| + |c5|) / ν := by rw [add_div, add_div]; gcongr

/-- Large-order magnitude bound `|oddSeriesPoly a ν| ≤ (|a 1| + |a 3| + |a 5|) / ν` for
`1 ≤ ν`. -/
theorem abs_oddSeriesPoly_le (a : ℕ → ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    |oddSeriesPoly a ν| ≤ (|a 1| + |a 3| + |a 5|) / ν := by
  rw [oddSeriesPoly_def, sub_eq_add_neg, ← neg_div]
  simpa [abs_neg] using abs_oddThree_le (a 1) (-a 3) (a 5) hν

/-- Large-order magnitude bound
`|epsApprox3 a ν| ≤ (|A_0| + |A_1| + |A_2|) / ν` for `1 ≤ ν`. -/
theorem abs_epsApprox3_le (a : ℕ → ℝ) {ν : ℝ} (hν : 1 ≤ ν) :
    |epsApprox3 a ν| ≤
      (|tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|) / ν := by
  rw [epsApprox3_def]; exact abs_oddThree_le _ _ _ hν

private lemma sum_range_six_ofReal_mul_I (y : ℝ) :
    ∑ m ∈ Finset.range 6, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      (((1 - y ^ 2 / 2 + y ^ 4 / 24 : ℝ) : ℂ) +
        ((y - y ^ 3 / 6 + y ^ 5 / 120 : ℝ) : ℂ) * Complex.I) := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  have h4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, h2]; ring
  have h5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, h4, one_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    mul_pow, h2, h3, h4, h5, Nat.factorial]
  push_cast; ring

private lemma abs_sin_sub_poly5_le {y : ℝ} (hy : |y| ≤ 1) :
    |Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)| ≤ |y| ^ 7 := by
  have hnorm : ‖(y : ℂ) * Complex.I‖ = |y| := by simp [Complex.norm_real]
  have hbd := Complex.exp_bound (hnorm.symm ▸ hy) (n := 7) (by positivity)
  have h6 : ((y : ℂ) * Complex.I) ^ 6 = -((y : ℂ) ^ 6) := by
    rw [mul_pow, show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]; ring
  have hsplit :
      ∑ m ∈ Finset.range 7, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
        (((1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 : ℝ) : ℂ) +
          ((y - y ^ 3 / 6 + y ^ 5 / 120 : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.sum_range_succ, sum_range_six_ofReal_mul_I, h6]; norm_num [Nat.factorial]; ring
  have him_eq : (∑ m ∈ Finset.range 7, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      y - y ^ 3 / 6 + y ^ 5 / 120 := by
    rw [hsplit, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : |Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)| ≤
      ‖Complex.exp ((y : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 7, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ := by
    rw [← Complex.exp_ofReal_mul_I_im y, ← him_eq, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  calc |Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120)|
      ≤ ‖(y : ℂ) * Complex.I‖ ^ 7 * (((7 : ℕ).succ : ℝ) * ((Nat.factorial 7 : ℝ) * 7)⁻¹) :=
        him.trans hbd
    _ ≤ |y| ^ 7 * 1 := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
    _ = |y| ^ 7 := mul_one _

private lemma abs_cos_sub_poly4_le {y : ℝ} (hy : |y| ≤ 1) :
    |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤ |y| ^ 6 := by
  have hnorm : ‖(y : ℂ) * Complex.I‖ = |y| := by simp [Complex.norm_real]
  have hbd := Complex.exp_bound (hnorm.symm ▸ hy) (n := 6) (by positivity)
  have hre_eq : (∑ m ∈ Finset.range 6, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    rw [sum_range_six_ofReal_mul_I, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hre : |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤
      ‖Complex.exp ((y : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 6, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ := by
    rw [← Complex.exp_ofReal_mul_I_re y, ← hre_eq, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  calc |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)|
      ≤ ‖(y : ℂ) * Complex.I‖ ^ 6 * (((6 : ℕ).succ : ℝ) * ((Nat.factorial 6 : ℝ) * 6)⁻¹) :=
        hre.trans hbd
    _ ≤ |y| ^ 6 * 1 := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity)
    _ = |y| ^ 6 := mul_one _

private lemma tan_inversion_poly_cancel (a1 a2 a3 a4 a5 a6 A0 A1 A2 t : ℝ)
    (hA0 : A0 = a1) (hA1 : A1 = a1 * a2 - a3 - a1 ^ 3 / 3)
    (hA2 : A2 = a1 * a2 ^ 2 + a1 ^ 2 * a3 - a1 ^ 3 * a2 - a2 * a3 - a1 * a4 + a5 + a1 ^ 5 / 5) :
    let v := A1 + A2 * t ^ 2; let y := A0 * t + t ^ 3 * v; let r2 := 2 * A0 * A2 + v ^ 2
    let r3 := 3 * A0 ^ 2 * A2 + 3 * A0 * v ^ 2 + t ^ 2 * v ^ 3
    let r4 := 4 * A0 ^ 3 * v + 6 * A0 ^ 2 * t ^ 2 * v ^ 2 + 4 * A0 * t ^ 4 * v ^ 3 + t ^ 6 * v ^ 4
    let r5 := 5 * A0 ^ 4 * v + 10 * A0 ^ 3 * t ^ 2 * v ^ 2 + 10 * A0 ^ 2 * t ^ 4 * v ^ 3 +
      5 * A0 * t ^ 6 * v ^ 4 + t ^ 8 * v ^ 5
    let S0 := A0; let S1 := A1 - A0 ^ 3 / 6; let S2 := A2 - A0 ^ 2 * A1 / 2 + A0 ^ 5 / 120
    let C1 := -(A0 ^ 2 / 2); let C2 := -(A0 * A1) + A0 ^ 4 / 24
    let Q0 := -a6 * S0 + a4 * S1 - a2 * S2 - a5 * C1 + a3 * C2
    let Q1 := -a6 * S1 + a4 * S2 - a5 * C2; let Q2 := -a6 * S2
    let eTrunc := 1 - a2 * t ^ 2 + a4 * t ^ 4 - a6 * t ^ 6
    let oCore := a1 - a3 * t ^ 2 + a5 * t ^ 4
    (y - y ^ 3 / 6 + y ^ 5 / 120) * eTrunc - (1 - y ^ 2 / 2 + y ^ 4 / 24) * (t * oCore) =
      t ^ 7 * (Q0 + Q1 * t ^ 2 + Q2 * t ^ 4 + (-r3 / 6 + r5 / 120) * eTrunc -
        (-r2 / 2 + r4 / 24) * oCore) := by
  intro v y r2 r3 r4 r5 S0 S1 S2 C1 C2 Q0 Q1 Q2 eTrunc oCore
  have hS : y - y ^ 3 / 6 + y ^ 5 / 120 =
      (S0 * t + S1 * t ^ 3 + S2 * t ^ 5) + t ^ 7 * (-r3 / 6 + r5 / 120) := by
    dsimp only [y, v, r3, r5, S0, S1, S2]; ring
  have hC : 1 - y ^ 2 / 2 + y ^ 4 / 24 =
      (1 + C1 * t ^ 2 + C2 * t ^ 4) + t ^ 6 * (-r2 / 2 + r4 / 24) := by
    dsimp only [y, v, r2, r4, C1, C2]; ring
  have hc1 : S0 - a1 = 0 := by dsimp only [S0]; rw [hA0]; ring
  have hc3 : S1 - a2 * S0 + a3 - a1 * C1 = 0 := by dsimp only [S1, S0, C1]; rw [hA0, hA1]; ring
  have hc5 : S2 - a2 * S1 + a4 * S0 - (a5 - a3 * C1 + a1 * C2) = 0 := by
    dsimp only [S2, S1, S0, C1, C2]; rw [hA0, hA1, hA2]; ring
  have hmain : (S0 * t + S1 * t ^ 3 + S2 * t ^ 5) * eTrunc -
      (1 + C1 * t ^ 2 + C2 * t ^ 4) * (t * oCore) = t ^ 7 * (Q0 + Q1 * t ^ 2 + Q2 * t ^ 4) := by
    have hid : (S0 * t + S1 * t ^ 3 + S2 * t ^ 5) * eTrunc -
        (1 + C1 * t ^ 2 + C2 * t ^ 4) * (t * oCore) =
        (S0 - a1) * t + (S1 - a2 * S0 + a3 - a1 * C1) * t ^ 3 +
          (S2 - a2 * S1 + a4 * S0 - (a5 - a3 * C1 + a1 * C2)) * t ^ 5 +
          t ^ 7 * (Q0 + Q1 * t ^ 2 + Q2 * t ^ 4) := by
      dsimp only [eTrunc, oCore, Q0, Q1, Q2]; ring
    rw [hid, hc1, hc3, hc5]; ring
  rw [hS, hC, show ((S0 * t + S1 * t ^ 3 + S2 * t ^ 5) + t ^ 7 * (-r3 / 6 + r5 / 120)) * eTrunc -
        ((1 + C1 * t ^ 2 + C2 * t ^ 4) + t ^ 6 * (-r2 / 2 + r4 / 24)) * (t * oCore) =
      ((S0 * t + S1 * t ^ 3 + S2 * t ^ 5) * eTrunc -
          (1 + C1 * t ^ 2 + C2 * t ^ 4) * (t * oCore)) +
        t ^ 7 * ((-r3 / 6 + r5 / 120) * eTrunc - (-r2 / 2 + r4 / 24) * oCore) by ring, hmain]
  ring

private lemma abs_sin_poly5_mul_even_sub_cos_poly4_mul_odd_le (a : ℕ → ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ ν : ℝ, 1 ≤ ν →
      |(epsApprox3 a ν - epsApprox3 a ν ^ 3 / 6 + epsApprox3 a ν ^ 5 / 120) *
          evenSeriesPoly a ν -
        (1 - epsApprox3 a ν ^ 2 / 2 + epsApprox3 a ν ^ 4 / 24) * oddSeriesPoly a ν| ≤
        K / ν ^ 7 := by
  let A0 := tanInvCoeffA0 a; let A1 := tanInvCoeffA1 a; let A2 := tanInvCoeffA2 a
  let V := |A1| + |A2|; let R2 := 2 * |A0| * |A2| + V ^ 2
  let R3 := 3 * |A0| ^ 2 * |A2| + 3 * |A0| * V ^ 2 + V ^ 3
  let R4 := 4 * |A0| ^ 3 * V + 6 * |A0| ^ 2 * V ^ 2 + 4 * |A0| * V ^ 3 + V ^ 4
  let R5 := 5 * |A0| ^ 4 * V + 10 * |A0| ^ 3 * V ^ 2 + 10 * |A0| ^ 2 * V ^ 3 +
    5 * |A0| * V ^ 4 + V ^ 5
  let S0 := A0; let S1 := A1 - A0 ^ 3 / 6; let S2 := A2 - A0 ^ 2 * A1 / 2 + A0 ^ 5 / 120
  let C1 := -(A0 ^ 2 / 2); let C2 := -(A0 * A1) + A0 ^ 4 / 24
  let Q0 := -a 6 * S0 + a 4 * S1 - a 2 * S2 - a 5 * C1 + a 3 * C2
  let Q1 := -a 6 * S1 + a 4 * S2 - a 5 * C2; let Q2 := -a 6 * S2
  let K_E := 1 + |a 2| + |a 4| + |a 6|; let K_O := |a 1| + |a 3| + |a 5|
  let K := |Q0| + |Q1| + |Q2| + (R3 / 6 + R5 / 120) * K_E + (R2 / 2 + R4 / 24) * K_O
  refine ⟨K, by positivity, fun ν hν ↦ ?_⟩
  have hνpos : 0 < ν := by linarith
  let t : ℝ := ν⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hνpos
  have ht_pow (k : ℕ) : |t| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg t) (by rw [abs_of_pos ht_pos]; exact inv_le_one_of_one_le₀ hν)
  have ht2 := ht_pow 2; have ht4 := ht_pow 4; have ht6 := ht_pow 6; have ht8 := ht_pow 8
  let v := A1 + A2 * t ^ 2; let y := epsApprox3 a ν
  have hy_eq : y = A0 * t + t ^ 3 * v := by
    simp only [y, epsApprox3_def, A0, A1, A2, v, t, div_eq_mul_inv, inv_pow]; ring
  let r2 := 2 * A0 * A2 + v ^ 2; let r3 := 3 * A0 ^ 2 * A2 + 3 * A0 * v ^ 2 + t ^ 2 * v ^ 3
  let r4 := 4 * A0 ^ 3 * v + 6 * A0 ^ 2 * t ^ 2 * v ^ 2 + 4 * A0 * t ^ 4 * v ^ 3 + t ^ 6 * v ^ 4
  let r5 := 5 * A0 ^ 4 * v + 10 * A0 ^ 3 * t ^ 2 * v ^ 2 + 10 * A0 ^ 2 * t ^ 4 * v ^ 3 +
    5 * A0 * t ^ 6 * v ^ 4 + t ^ 8 * v ^ 5
  let rs := -r3 / 6 + r5 / 120; let rc := -r2 / 2 + r4 / 24
  let eTrunc := 1 - a 2 * t ^ 2 + a 4 * t ^ 4 - a 6 * t ^ 6
  let oCore := a 1 - a 3 * t ^ 2 + a 5 * t ^ 4
  have he_eq : evenSeriesPoly a ν = eTrunc := by
    simp only [evenSeriesPoly_def, eTrunc, t, div_eq_mul_inv, inv_pow]
  have ho_eq : oddSeriesPoly a ν = t * oCore := by
    simp only [oddSeriesPoly_def, oCore, t, div_eq_mul_inv, inv_pow]; ring
  have hpoly_id : (y - y ^ 3 / 6 + y ^ 5 / 120) * eTrunc -
      (1 - y ^ 2 / 2 + y ^ 4 / 24) * (t * oCore) =
      t ^ 7 * (Q0 + Q1 * t ^ 2 + Q2 * t ^ 4 + rs * eTrunc - rc * oCore) := by
    rw [hy_eq]; exact tan_inversion_poly_cancel (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) A0 A1 A2 t
      (tanInvCoeffA0_def a) (tanInvCoeffA1_def a) (tanInvCoeffA2_def a)
  have hv_le : |v| ≤ V := by
    dsimp only [v]; grw [abs_add_le]; simp only [abs_mul, abs_pow]; grw [ht2]
    dsimp only [V]; linarith
  have hr2_le : |r2| ≤ R2 := by
    grw [abs_add_le]; simp only [abs_mul, abs_pow, Nat.abs_ofNat]; dsimp only [R2]; gcongr
  have hr3_le : |r3| ≤ R3 := by
    grw [abs_add_le, abs_add_le]; simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    grw [ht2, hv_le]; simp only [one_mul]; rfl
  have hr4_le : |r4| ≤ R4 := by
    grw [abs_add_le, abs_add_le, abs_add_le]; simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    grw [ht2, ht4, ht6, hv_le]; simp only [mul_one, one_mul]; rfl
  have hr5_le : |r5| ≤ R5 := by
    grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
    simp only [abs_mul, abs_pow, Nat.abs_ofNat]
    grw [ht2, ht4, ht6, ht8, hv_le]; simp only [mul_one, one_mul]; rfl
  have he_le : |eTrunc| ≤ K_E := by
    grw [abs_sub, abs_add_le, abs_sub]; simp only [abs_one, abs_mul, abs_pow]
    grw [ht2, ht4, ht6]; dsimp only [K_E]; linarith
  have ho_le : |oCore| ≤ K_O := by
    grw [abs_add_le, abs_sub]; simp only [abs_mul, abs_pow]; grw [ht2, ht4]
    dsimp only [K_O]; linarith
  have hrs_le : |rs| ≤ R3 / 6 + R5 / 120 :=
    (abs_add_le _ _).trans (by simp only [abs_div, abs_neg, Nat.abs_ofNat]; gcongr)
  have hrc_le : |rc| ≤ R2 / 2 + R4 / 24 :=
    (abs_add_le _ _).trans (by simp only [abs_div, abs_neg, Nat.abs_ofNat]; gcongr)
  have hmain_le : |Q0 + Q1 * t ^ 2 + Q2 * t ^ 4 + rs * eTrunc - rc * oCore| ≤ K := by
    grw [abs_sub, abs_add_le, abs_add_le, abs_add_le]; simp only [abs_mul, abs_pow]
    grw [ht2, ht4, hrs_le, hrc_le, he_le, ho_le]; simp only [mul_one]; rfl
  rw [he_eq, ho_eq, hpoly_id, abs_mul, abs_pow, abs_of_pos ht_pos]
  exact (mul_le_mul_of_nonneg_left hmain_le (by positivity)).trans_eq
    (by dsimp only [t]; rw [inv_pow, div_eq_mul_inv, mul_comm])

private lemma abs_sin_epsApprox3_mul_even_sub_cos_odd_le (a : ℕ → ℝ) :
    ∃ R₁ ≥ (1 : ℝ), ∃ K₁ ≥ (0 : ℝ), ∀ ν : ℝ, R₁ ≤ ν →
      |epsApprox3 a ν| ≤ 1 ∧
      |Real.sin (epsApprox3 a ν) * evenSeriesPoly a ν -
          Real.cos (epsApprox3 a ν) * oddSeriesPoly a ν| ≤
        K₁ / ν ^ 7 := by
  obtain ⟨K_poly, hKpoly_nn, hpoly⟩ := abs_sin_poly5_mul_even_sub_cos_poly4_mul_odd_le a
  let K_y := |tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|
  let K_E := 1 + |a 2| + |a 4| + |a 6|; let K_O := |a 1| + |a 3| + |a 5|
  let R₁ := max 1 K_y; let K₁ := K_poly + K_y ^ 7 * K_E + K_y ^ 6 * K_O
  refine ⟨R₁, le_max_left _ _, K₁, by positivity, fun ν hν ↦ ?_⟩
  have hν1 : 1 ≤ ν := (le_max_left _ _).trans hν
  have hνpos : 0 < ν := by linarith
  have hy_bd : |epsApprox3 a ν| ≤ K_y / ν := abs_epsApprox3_le a hν1
  have hy1 : |epsApprox3 a ν| ≤ 1 :=
    hy_bd.trans ((div_le_one hνpos).mpr ((le_max_right _ _).trans hν))
  refine ⟨hy1, ?_⟩
  let y := epsApprox3 a ν
  let S5 := y - y ^ 3 / 6 + y ^ 5 / 120; let C4 := 1 - y ^ 2 / 2 + y ^ 4 / 24
  have hE_le : |evenSeriesPoly a ν| ≤ K_E := by
    have h1 := (abs_evenSeriesPoly_sub_one_le a hν1).trans
      (div_le_self (by positivity) (one_le_pow₀ hν1))
    dsimp only [K_E]; rw [abs_le] at h1 ⊢; constructor <;> linarith
  have hO_le : |oddSeriesPoly a ν| ≤ K_O / ν := abs_oddSeriesPoly_le a hν1
  have hsin_le : |Real.sin y - S5| ≤ K_y ^ 7 / ν ^ 7 := by
    rw [← div_pow]; exact (abs_sin_sub_poly5_le hy1).trans (pow_le_pow_left₀ (abs_nonneg _) hy_bd 7)
  have hcos_le : |Real.cos y - C4| ≤ K_y ^ 6 / ν ^ 6 := by
    rw [← div_pow]; exact (abs_cos_sub_poly4_le hy1).trans (pow_le_pow_left₀ (abs_nonneg _) hy_bd 6)
  rw [show Real.sin y * evenSeriesPoly a ν - Real.cos y * oddSeriesPoly a ν =
      (S5 * evenSeriesPoly a ν - C4 * oddSeriesPoly a ν) +
        (Real.sin y - S5) * evenSeriesPoly a ν - (Real.cos y - C4) * oddSeriesPoly a ν by ring]
  calc |(_ : ℝ)|
      ≤ |S5 * evenSeriesPoly a ν - C4 * oddSeriesPoly a ν| +
          |Real.sin y - S5| * |evenSeriesPoly a ν| + |Real.cos y - C4| * |oddSeriesPoly a ν| := by
        grw [abs_sub, abs_add_le]; simp only [abs_mul]; rfl
    _ ≤ K_poly / ν ^ 7 + (K_y ^ 7 / ν ^ 7) * K_E + (K_y ^ 6 / ν ^ 6) * (K_O / ν) := by
        gcongr; exact hpoly ν hν1
    _ = K₁ / ν ^ 7 := by dsimp only [K₁]; field_simp [hνpos.ne']

private lemma half_lt_cos_of_abs_le_pi_div_four {t : ℝ} (ht : |t| ≤ Real.pi / 4) :
    (1 / 2 : ℝ) < Real.cos t := by
  have ht1 : |t| < 1 := ht.trans_lt (by linarith [Real.pi_lt_four])
  have ht2 : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ ht1 (abs_nonneg t) two_ne_zero
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private lemma abs_sub_le_abs_tan_sub {ε y : ℝ}
    (hε : |ε| ≤ Real.pi / 4) (hy : |y| ≤ Real.pi / 4) :
    |ε - y| ≤ |Real.tan ε - Real.tan y| := by
  let D : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hpi4 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hεD : ε ∈ D := abs_lt.mp (hε.trans_lt hpi4)
  have hyD : y ∈ D := abs_lt.mp (hy.trans_lt hpi4)
  have hcont : ContinuousOn Real.tan D := fun t ht ↦
    (Real.hasDerivAt_tan_of_mem_Ioo ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ Real.tan (interior D) := fun t ht ↦ by
    rw [isOpen_Ioo.interior_eq] at ht
    exact (Real.hasDerivAt_tan_of_mem_Ioo ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior D, (1 : ℝ) ≤ deriv Real.tan t := fun t ht ↦ by
    rw [isOpen_Ioo.interior_eq] at ht; rw [(Real.hasDerivAt_tan_of_mem_Ioo ht).deriv]
    exact one_le_div (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ht)) |>.mpr (Real.cos_sq_le_one t)
  rcases le_total y ε with hyε | hεy
  · have hmv := (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv y hyD ε hεD hyε
    rw [one_mul] at hmv; rw [abs_of_nonneg (sub_nonneg.mpr hyε)]; exact hmv.trans (le_abs_self _)
  · have hmv := (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv ε hεD y hyD hεy
    rw [one_mul] at hmv; rw [abs_sub_comm, abs_sub_comm (Real.tan ε),
      abs_of_nonneg (sub_nonneg.mpr hεy)]; exact hmv.trans (le_abs_self _)

/-- **Tangent inversion**: if `ν ≥ R₀`,
`|ε| ≤ π / 2`, and `|sin ε * evenSeriesPoly a ν - cos ε * oddSeriesPoly a ν| ≤ C₀ / ν^7`,
then `|ε - epsApprox3 a ν| ≤ C / ν^7`. -/
theorem exists_abs_sub_epsApprox3_le (a : ℕ → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ R₀ ≥ (1 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν ε : ℝ, R₀ ≤ ν → |ε| ≤ Real.pi / 2 →
      |Real.sin ε * evenSeriesPoly a ν - Real.cos ε * oddSeriesPoly a ν| ≤ C₀ / ν ^ 7 →
      |ε - epsApprox3 a ν| ≤ C / ν ^ 7 := by
  obtain ⟨R₁, hR₁, K₁, hK₁_nn, hy_bd⟩ := abs_sin_epsApprox3_mul_even_sub_cos_odd_le a
  let K_E := |a 2| + |a 4| + |a 6|; let K_O := |a 1| + |a 3| + |a 5|
  let K_y := |tanInvCoeffA0 a| + |tanInvCoeffA1 a| + |tanInvCoeffA2 a|
  let R₀ := max R₁ (max (2 * K_E + 1) (max (4 * (C₀ + K_O) + 1) (2 * K_y + 1)))
  let C := 8 * (C₀ + K₁)
  refine ⟨R₀, hR₁.trans (le_max_left _ _), C, by positivity, fun ν ε hν hε hres ↦ ?_⟩
  have hνR₁ : R₁ ≤ ν := (le_max_left _ _).trans hν
  have hν1 : 1 ≤ ν := hR₁.trans hνR₁; have hνpos : 0 < ν := by linarith
  have h2KE : 2 * K_E + 1 ≤ ν := (le_max_of_le_right (le_max_left _ _)).trans hν
  have h4CO : 4 * (C₀ + K_O) + 1 ≤ ν :=
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hν
  have h2Ky : 2 * K_y + 1 ≤ ν :=
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hν
  have hE_ge : (1 / 2 : ℝ) ≤ evenSeriesPoly a ν := by
    have hsq : 2 * K_E ≤ ν ^ 2 := (by linarith : 2 * K_E ≤ ν).trans (by nlinarith)
    have hE_sub : |evenSeriesPoly a ν - 1| ≤ 1 / 2 := (abs_evenSeriesPoly_sub_one_le a hν1).trans
      (by rw [div_le_div_iff₀ (sq_pos_of_pos hνpos) zero_lt_two]; linarith)
    linarith [(abs_le.mp hE_sub).1]
  have hsin_le : |Real.sin ε| ≤ 2 * ((C₀ + K_O) / ν) := by
    have hC0_le : C₀ / ν ^ 7 ≤ C₀ / ν := by gcongr; exact le_self_pow₀ hν1 (by norm_num)
    have h1 : |Real.sin ε| * (1 / 2 : ℝ) ≤ |Real.sin ε * evenSeriesPoly a ν| := by
      rw [abs_mul]; gcongr; exact hE_ge.trans (le_abs_self _)
    have h2 : |Real.sin ε * evenSeriesPoly a ν| ≤
        |Real.sin ε * evenSeriesPoly a ν - Real.cos ε * oddSeriesPoly a ν| +
          |Real.cos ε| * |oddSeriesPoly a ν| := by
      simpa only [sub_add_cancel, abs_mul] using
        abs_add_le (Real.sin ε * evenSeriesPoly a ν - Real.cos ε * oddSeriesPoly a ν)
          (Real.cos ε * oddSeriesPoly a ν)
    have h3 : |Real.cos ε| * |oddSeriesPoly a ν| ≤ 1 * (K_O / ν) :=
      mul_le_mul (Real.abs_cos_le_one ε) (abs_oddSeriesPoly_le a hν1) (abs_nonneg _) zero_le_one
    linarith [show C₀ / ν + K_O / ν = (C₀ + K_O) / ν by ring]
  have hε_pi4 : |ε| ≤ Real.pi / 4 := by
    have hdiv : (C₀ + K_O) / ν ≤ 1 / 4 := by rw [div_le_div_iff₀ hνpos (by norm_num)]; linarith
    have h2 := mul_le_mul_of_nonneg_left ((Real.mul_abs_le_abs_sin hε).trans hsin_le)
      (div_nonneg Real.pi_pos.le zero_le_two)
    have hl : Real.pi / 2 * (2 / Real.pi * |ε|) = |ε| := by field_simp [Real.pi_pos.ne']
    have hpi : Real.pi * ((C₀ + K_O) / ν) ≤ Real.pi * (1 / 4) := by gcongr
    linarith
  obtain ⟨_, hy_res⟩ := hy_bd ν hνR₁
  let y := epsApprox3 a ν; let E := evenSeriesPoly a ν; let O := oddSeriesPoly a ν
  have hy_pi4 : |y| ≤ Real.pi / 4 := by
    have hy_half : |y| ≤ 1 / 2 := (abs_epsApprox3_le a hν1).trans
      (by rw [div_le_div_iff₀ hνpos zero_lt_two]; linarith)
    linarith [Real.pi_gt_three]
  have hcos_ε : (1 / 2 : ℝ) < Real.cos ε := half_lt_cos_of_abs_le_pi_div_four hε_pi4
  have hcos_y : (1 / 2 : ℝ) < Real.cos y := half_lt_cos_of_abs_le_pi_div_four hy_pi4
  have hcos_ε_pos : 0 < Real.cos ε := by linarith
  have hcos_y_pos : 0 < Real.cos y := by linarith
  have hE_ne : E ≠ 0 := by dsimp only [E]; linarith
  have htan_eq : Real.tan ε - Real.tan y =
      (Real.cos y * (Real.sin ε * E - Real.cos ε * O) -
        Real.cos ε * (Real.sin y * E - Real.cos y * O)) / (E * Real.cos ε * Real.cos y) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      div_sub_div _ _ hcos_ε_pos.ne' hcos_y_pos.ne',
      div_eq_div_iff (mul_ne_zero hcos_ε_pos.ne' hcos_y_pos.ne')
        (mul_ne_zero (mul_ne_zero hE_ne hcos_ε_pos.ne') hcos_y_pos.ne')]
    ring
  have hden : (1 / 8 : ℝ) ≤ |E * Real.cos ε * Real.cos y| := by
    rw [abs_of_pos (by positivity)]
    exact (by norm_num : (1 / 8 : ℝ) = (1 / 2) * (1 / 2) * (1 / 2)).trans_le (by gcongr)
  have hnum : |Real.cos y * (Real.sin ε * E - Real.cos ε * O) -
      Real.cos ε * (Real.sin y * E - Real.cos y * O)| ≤ (C₀ + K₁) / ν ^ 7 := by
    grw [abs_sub, abs_mul, abs_mul, Real.abs_cos_le_one, Real.abs_cos_le_one]
    rw [one_mul, one_mul]; exact (add_le_add hres hy_res).trans_eq (by ring)
  calc |ε - y| ≤ |Real.tan ε - Real.tan y| := abs_sub_le_abs_tan_sub hε_pi4 hy_pi4
    _ = |Real.cos y * (Real.sin ε * E - Real.cos ε * O) -
            Real.cos ε * (Real.sin y * E - Real.cos y * O)| /
          |E * Real.cos ε * Real.cos y| := by rw [htan_eq, abs_div]
    _ ≤ ((C₀ + K₁) / ν ^ 7) / (1 / 8) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = C / ν ^ 7 := by dsimp only [C]; ring

end Papers.arxiv_2204_09306

end
