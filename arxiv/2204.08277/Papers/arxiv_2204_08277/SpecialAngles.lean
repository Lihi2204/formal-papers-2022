module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ce Xu and Jianqiang Zhao, "A Note on Sun's Conjectures on Apéry-like Sums Involving Lucas
Sequences and Harmonic Numbers", arXiv:2204.08277 (v1), https://arxiv.org/abs/2204.08277. Original
paper copyright (c) 2022 Ce Xu and Jianqiang Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (with an erratum repair in Theorem 1.1); no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.InverseBinomialSeries
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Trigonometric Specializations, Clausen Recalls, and Inverse Binomial Series

This module proves the eight trigonometric evaluations at rational multiples of $\pi$, recalls the
Section 2 Clausen function and Davydychev--Kalmykov inverse central binomial identities, and proves
the two-angle summation formula from Section 2 of Xu--Zhao (`arXiv:2204.08277v1`), building on
`PaperLib.Analysis.SpecialFunctions.ClausenIdentities` and
`PaperLib.Analysis.SpecialFunctions.InverseBinomialSeries`.

## Main declarations

- `Papers.arxiv_2204_08277.sin_pi_div_ten`,
  `Papers.arxiv_2204_08277.sin_three_pi_div_ten`,
  `Papers.arxiv_2204_08277.four_sin_sq_pi_div_five`,
  `Papers.arxiv_2204_08277.four_sin_sq_three_pi_div_five`: golden-ratio angle evaluations at
  $\theta = \pi / 5, 3\pi / 5$.
- `Papers.arxiv_2204_08277.sin_pi_div_five`,
  `Papers.arxiv_2204_08277.sin_two_pi_div_five`,
  `Papers.arxiv_2204_08277.four_sin_sq_two_pi_div_five`,
  `Papers.arxiv_2204_08277.four_sin_sq_four_pi_div_five`: fifth-root evaluations at
  $\theta = 2\pi / 5, 4\pi / 5$.
- `Papers.arxiv_2204_08277.sin_pi_div_twelve`,
  `Papers.arxiv_2204_08277.sin_five_pi_div_twelve`,
  `Papers.arxiv_2204_08277.four_sin_sq_pi_div_six`,
  `Papers.arxiv_2204_08277.four_sin_sq_five_pi_div_six`: twelfth-circle evaluations at
  $\theta = \pi / 6, 5\pi / 6$.
- `Papers.arxiv_2204_08277.sin_pi_div_eight`,
  `Papers.arxiv_2204_08277.sin_three_pi_div_eight`,
  `Papers.arxiv_2204_08277.four_sin_sq_pi_div_four`,
  `Papers.arxiv_2204_08277.four_sin_sq_three_pi_div_four`: eighth-circle evaluations at
  $\theta = \pi / 4, 3\pi / 4$.
- `Papers.arxiv_2204_08277.summable_pnat_pow_harmonic_sub`,
  `Papers.arxiv_2204_08277.tsum_pnat_pow_harmonic_sub_eq`,
  `Papers.arxiv_2204_08277.summable_pnat_add_pow_harmonic_sub`,
  `Papers.arxiv_2204_08277.tsum_pnat_add_pow_harmonic_sub_eq`: $\mathbb{N}^+$-indexed
  single- and two-angle harmonic inverse central binomial series summability on $\mathbb{R}$ and
  evaluations on $[0, \pi]$.
- `Papers.arxiv_2204_08277.clausen_odd_eq_tsum_pnat`,
  `Papers.arxiv_2204_08277.clausen_even_eq_tsum_pnat`,
  `Papers.arxiv_2204_08277.clausen_odd_zero`,
  `Papers.arxiv_2204_08277.clausen_odd_pi`,
  `Papers.arxiv_2204_08277.clausen_odd_pi_div_two`,
  `Papers.arxiv_2204_08277.sum_clausen_three_odd_pi_div`,
  `Papers.arxiv_2204_08277.sum_clausen_three_even_pi_div`,
  `Papers.arxiv_2204_08277.clausen_three_pi_div_four_add`,
  `Papers.arxiv_2204_08277.clausen_three_pi_div_five_add`,
  `Papers.arxiv_2204_08277.clausen_three_pi_div_six_add`,
  `Papers.arxiv_2204_08277.clausen_three_two_pi_div_five_add`: $\mathbb{N}^+$-indexed Clausen
  series, special values at $0, \pi, \pi/2$, multiplication formulas, and angle-pair evaluations.
- `Papers.arxiv_2204_08277.tsum_pnat_pow_div_cube_mul_centralBinom_eq`,
  `Papers.arxiv_2204_08277.tsum_pnat_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq`,
  `Papers.arxiv_2204_08277.tsum_pnat_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq`:
  $\mathbb{N}^+$-indexed recalls of the three Davydychev--Kalmykov inverse central binomial series
  identities on $[0, \pi]$.

## Source correspondence

- `main.tex` (Section 2, Proof of Theorem 1.1):
  - Clausen series definitions: `clausen_odd_eq_tsum_pnat`,
    `clausen_even_eq_tsum_pnat`
  - Eq. (2.1): `clausen_odd_zero`, `clausen_odd_pi`, `clausen_odd_pi_div_two`
  - Eqs. (2.2) and (2.3): `sum_clausen_three_odd_pi_div`,
    `sum_clausen_three_even_pi_div`
  - Eqs. (2.4) and (2.5): `clausen_three_pi_div_four_add`,
    `clausen_three_pi_div_five_add`, `clausen_three_pi_div_six_add`,
    `clausen_three_two_pi_div_five_add`
  - Davydychev--Kalmykov identities:
    `tsum_pnat_pow_div_cube_mul_centralBinom_eq`,
    `tsum_pnat_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq`,
    `tsum_pnat_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq`
  - Eq. (2.6) and two-angle combination: `tsum_pnat_pow_harmonic_sub_eq`,
    `tsum_pnat_add_pow_harmonic_sub_eq`
  - Rational-angle values of $\sin(\theta / 2)$ and $u = 4 \sin^2(\theta / 2)$
-/

public section

namespace Papers.arxiv_2204_08277

/-! ### Trigonometric Special Values at Rational Multiples of $\pi$ -/

section TrigValues

/-- Exact sine evaluation $\sin(\pi / 10) = (\sqrt{5} - 1) / 4$. -/
theorem sin_pi_div_ten : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have harg : Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) := by ring
  rw [harg, Real.sin_pi_div_two_sub, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact sine evaluation $\sin(3\pi / 10) = (\sqrt{5} + 1) / 4$. -/
theorem sin_three_pi_div_ten : Real.sin (3 * Real.pi / 10) = (Real.sqrt 5 + 1) / 4 := by
  have harg : 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 := by ring
  rw [harg, Real.sin_pi_div_two_sub, Real.cos_pi_div_five]
  ring

/-- Quadratic relation $4 \sin^2((\pi / 5) / 2) = \phi^{-2}$. -/
theorem four_sin_sq_pi_div_five :
    4 * Real.sin ((Real.pi / 5) / 2) ^ 2 = Real.goldenRatio⁻¹ ^ 2 := by
  rw [show (Real.pi / 5) / 2 = Real.pi / 10 by ring, sin_pi_div_ten, Real.inv_goldenRatio,
    Real.goldenConj]
  ring

/-- Quadratic relation $4 \sin^2((3\pi / 5) / 2) = \phi^2$. -/
theorem four_sin_sq_three_pi_div_five :
    4 * Real.sin ((3 * Real.pi / 5) / 2) ^ 2 = Real.goldenRatio ^ 2 := by
  rw [show (3 * Real.pi / 5) / 2 = 3 * Real.pi / 10 by ring, sin_three_pi_div_ten,
    Real.goldenRatio]
  ring

/-- Exact sine evaluation $\sin(\pi / 5) = \sqrt{(5 - \sqrt{5}) / 8}$. -/
theorem sin_pi_div_five : Real.sin (Real.pi / 5) = Real.sqrt ((5 - Real.sqrt 5) / 8) := by
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 5)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [Real.cos_pi_div_five] at hsc
    nlinarith
  rw [← Real.sqrt_sq hpos.le, hsq]

/-- Exact sine evaluation $\sin(2\pi / 5) = \sqrt{(5 + \sqrt{5}) / 8}$. -/
theorem sin_two_pi_div_five : Real.sin (2 * Real.pi / 5) = Real.sqrt ((5 + Real.sqrt 5) / 8) := by
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hcos] at hsc
    nlinarith
  rw [← Real.sqrt_sq hpos.le, hsq]

/-- Quadratic relation $4 \sin^2((2\pi / 5) / 2) = \sqrt{5} \phi^{-1}$. -/
theorem four_sin_sq_two_pi_div_five :
    4 * Real.sin ((2 * Real.pi / 5) / 2) ^ 2 = Real.sqrt 5 * Real.goldenRatio⁻¹ := by
  have h5le : Real.sqrt 5 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show (2 * Real.pi / 5) / 2 = Real.pi / 5 by ring, sin_pi_div_five,
    Real.sq_sqrt (by linarith), Real.inv_goldenRatio, Real.goldenConj]
  nlinarith

/-- Quadratic relation $4 \sin^2((4\pi / 5) / 2) = \sqrt{5} \phi$. -/
theorem four_sin_sq_four_pi_div_five :
    4 * Real.sin ((4 * Real.pi / 5) / 2) ^ 2 = Real.sqrt 5 * Real.goldenRatio := by
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show (4 * Real.pi / 5) / 2 = 2 * Real.pi / 5 by ring, sin_two_pi_div_five,
    Real.sq_sqrt (by linarith), Real.goldenRatio]
  nlinarith

/-- Quadratic relation $4 \sin^2((\pi / 6) / 2) = 2 - \sqrt{3}$. -/
theorem four_sin_sq_pi_div_six :
    4 * Real.sin ((Real.pi / 6) / 2) ^ 2 = 2 - Real.sqrt 3 := by
  have hcos := Real.cos_two_mul (Real.pi / 12)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at hcos
  rw [show (Real.pi / 6) / 2 = Real.pi / 12 by ring]
  linarith

/-- Exact sine evaluation $\sin(\pi / 12) = \sqrt{2 - \sqrt{3}} / 2$. -/
theorem sin_pi_div_twelve : Real.sin (Real.pi / 12) = Real.sqrt (2 - Real.sqrt 3) / 2 := by
  have hpos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
    have h4 := four_sin_sq_pi_div_six
    rw [show (Real.pi / 6) / 2 = Real.pi / 12 by ring] at h4
    linarith
  have hnn : 0 ≤ (2 - Real.sqrt 3) / 4 := by linarith [sq_nonneg (Real.sin (Real.pi / 12))]
  rw [← Real.sqrt_sq hpos.le, hsq, Real.sqrt_div (by linarith),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Quadratic relation $4 \sin^2((5\pi / 6) / 2) = 2 + \sqrt{3}$. -/
theorem four_sin_sq_five_pi_div_six :
    4 * Real.sin ((5 * Real.pi / 6) / 2) ^ 2 = 2 + Real.sqrt 3 := by
  have hcos := Real.cos_two_mul (5 * Real.pi / 12)
  have hsc := Real.sin_sq_add_cos_sq (5 * Real.pi / 12)
  rw [show 2 * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_six] at hcos
  rw [show (5 * Real.pi / 6) / 2 = 5 * Real.pi / 12 by ring]
  linarith

/-- Exact sine evaluation $\sin(5\pi / 12) = \sqrt{2 + \sqrt{3}} / 2$. -/
theorem sin_five_pi_div_twelve :
    Real.sin (5 * Real.pi / 12) = Real.sqrt (2 + Real.sqrt 3) / 2 := by
  have hpos : 0 < Real.sin (5 * Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (5 * Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
    have h4 := four_sin_sq_five_pi_div_six
    rw [show (5 * Real.pi / 6) / 2 = 5 * Real.pi / 12 by ring] at h4
    linarith
  have hnn : 0 ≤ 2 + Real.sqrt 3 := by positivity
  rw [← Real.sqrt_sq hpos.le, hsq, Real.sqrt_div hnn,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exact sine evaluation $\sin(\pi / 8) = \sqrt{2 - \sqrt{2}} / 2$. -/
theorem sin_pi_div_eight : Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 :=
  Real.sin_pi_div_eight

/-- Exact sine evaluation $\sin(3\pi / 8) = \sqrt{2 + \sqrt{2}} / 2$. -/
theorem sin_three_pi_div_eight :
    Real.sin (3 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_eight]

/-- Quadratic relation $4 \sin^2((\pi / 4) / 2) = 2 - \sqrt{2}$. -/
theorem four_sin_sq_pi_div_four :
    4 * Real.sin ((Real.pi / 4) / 2) ^ 2 = 2 - Real.sqrt 2 := by
  have hle : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring, sin_pi_div_eight, div_pow,
    Real.sq_sqrt (by linarith)]
  ring

/-- Quadratic relation $4 \sin^2((3\pi / 4) / 2) = 2 + \sqrt{2}$. -/
theorem four_sin_sq_three_pi_div_four :
    4 * Real.sin ((3 * Real.pi / 4) / 2) ^ 2 = 2 + Real.sqrt 2 := by
  rw [show (3 * Real.pi / 4) / 2 = 3 * Real.pi / 8 by ring, sin_three_pi_div_eight, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

end TrigValues

/-! ### $\mathbb{N}^+$-Indexed Single- and Two-Angle Summation Identities -/

section SummationBridge

/-- Absolute summability on $\mathbb{N}^+$ for a single angle $\theta \in \mathbb{R}$. -/
theorem summable_pnat_pow_harmonic_sub (θ : ℝ) :
    Summable (fun n : ℕ+ ↦
      (4 * Real.sin (θ / 2) ^ 2) ^ (n : ℕ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) := by
  have hu : |4 * Real.sin (θ / 2) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_le_one (θ / 2)]
  have hs := Real.summable_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom hu
  rw [← Equiv.summable_iff Equiv.pnatEquivNat.symm]
  refine hs.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval, Nat.add_sub_cancel]
  push_cast
  ring

/-- $\mathbb{N}^+$-indexed evaluation of the combined Davydychev--Kalmykov sum on $[0, \pi]$. -/
theorem tsum_pnat_pow_harmonic_sub_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑' n : ℕ+,
      (4 * Real.sin (θ / 2) ^ 2) ^ (n : ℕ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (riemannZeta 3).re - Real.multipleClausen [3] θ +
        θ ^ 2 / 2 * Real.log (2 * Real.sin (θ / 2)) := by
  have hdk := Real.tsum_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom_eq hθ
  rw [← hdk, ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval, Nat.add_sub_cancel]
  push_cast
  ring

/-- Absolute summability on $\mathbb{N}^+$ for the sum of two root powers for
$\theta_1, \theta_2 \in \mathbb{R}$. -/
theorem summable_pnat_add_pow_harmonic_sub (θ₁ θ₂ : ℝ) :
    Summable (fun n : ℕ+ ↦
      ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) := by
  have hrew : (fun n : ℕ+ ↦
      ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      fun n : ℕ+ ↦
        ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) +
        ((4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) := by
    ext n; ring
  rw [hrew]
  exact (summable_pnat_pow_harmonic_sub θ₁).add (summable_pnat_pow_harmonic_sub θ₂)

/-- Two-angle evaluation of the harmonic inverse central binomial sum on $[0, \pi]$. -/
theorem tsum_pnat_add_pow_harmonic_sub_eq {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑' n : ℕ+,
      ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      2 * (riemannZeta 3).re - (Real.multipleClausen [3] θ₁ + Real.multipleClausen [3] θ₂) +
        θ₁ ^ 2 / 2 * Real.log (2 * Real.sin (θ₁ / 2)) +
        θ₂ ^ 2 / 2 * Real.log (2 * Real.sin (θ₂ / 2)) := by
  have h1 := summable_pnat_pow_harmonic_sub θ₁
  have h2 := summable_pnat_pow_harmonic_sub θ₂
  have hsplit : (∑' n : ℕ+,
      ((4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) + (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ)) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
        ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) =
      (∑' n : ℕ+,
        (4 * Real.sin (θ₁ / 2) ^ 2) ^ (n : ℕ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) +
      (∑' n : ℕ+,
        (4 * Real.sin (θ₂ / 2) ^ 2) ^ (n : ℕ) /
          (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ)) *
          ((harmonic (2 * (n : ℕ)) : ℝ) - (harmonic ((n : ℕ) - 1) : ℝ))) := by
    rw [← h1.tsum_add h2]
    refine tsum_congr fun n ↦ by ring
  rw [hsplit, tsum_pnat_pow_harmonic_sub_eq hθ₁, tsum_pnat_pow_harmonic_sub_eq hθ₂]
  ring

end SummationBridge

/-! ### Clausen Function and Davydychev--Kalmykov Series Recalls -/

section ClausenAndDavydychevKalmykov

/-- Odd-order Clausen cosine series representation
$\mathrm{Cl}_{2m-1}(\theta) = \sum_{n=1}^{\infty} \cos(n\theta) / n^{2m-1}$ for $m \ge 2$. -/
theorem clausen_odd_eq_tsum_pnat {m : ℕ} (hm : 2 ≤ m) (θ : ℝ) :
    Real.multipleClausen [2 * m - 1] θ =
      ∑' n : ℕ+, Real.cos ((n : ℝ) * θ) / (n : ℝ) ^ (2 * m - 1) := by
  have h2 : 2 ≤ 2 * m - 1 := by omega
  have hnot_even : ¬ Even (2 * m - 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨m - 1, by omega⟩
  rw [Real.multipleClausen_singleton h2 θ, ite_eq_right_iff.mpr (fun h ↦ (hnot_even h).elim),
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval]
  push_cast
  rfl

/-- Even-order Clausen sine series representation
$\mathrm{Cl}_{2m}(\theta) = \sum_{n=1}^{\infty} \sin(n\theta) / n^{2m}$ for $m \ge 1$. -/
theorem clausen_even_eq_tsum_pnat {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    Real.multipleClausen [2 * m] θ =
      ∑' n : ℕ+, Real.sin ((n : ℝ) * θ) / (n : ℝ) ^ (2 * m) := by
  have h2 : 2 ≤ 2 * m := by omega
  have heven : Even (2 * m) := even_two_mul m
  rw [Real.multipleClausen_singleton h2 θ, ite_eq_left_iff.mpr (fun h ↦ (h heven).elim),
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval]
  push_cast
  rfl

/-- Special value $\mathrm{Cl}_{2m-1}(0) = \mathrm{Re}\,\zeta(2m-1)$ for $m \ge 2$. -/
theorem clausen_odd_zero {m : ℕ} (hm : 2 ≤ m) :
    Real.multipleClausen [2 * m - 1] 0 = (riemannZeta (2 * m - 1 : ℕ)).re := by
  have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [hm1]
  exact Real.multipleClausen_odd_zero (by omega)

/-- Special value $\mathrm{Cl}_{2m-1}(\pi) = (2^{2-2m} - 1)\,\mathrm{Re}\,\zeta(2m-1)$ for
$m \ge 2$. -/
theorem clausen_odd_pi {m : ℕ} (hm : 2 ≤ m) :
    Real.multipleClausen [2 * m - 1] Real.pi =
      ((2 : ℝ) ^ (2 - 2 * (m : ℤ)) - 1) * (riemannZeta (2 * m - 1 : ℕ)).re := by
  have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  have hexp : (2 : ℤ) - 2 * (m : ℤ) = -(2 * (m - 1 : ℕ) : ℤ) := by omega
  rw [hm1, hexp]
  exact Real.multipleClausen_odd_pi (by omega)

/-- Special value $\mathrm{Cl}_{2m-1}(\pi / 2) = \mathrm{Cl}_{2m-1}(\pi) / 2^{2m-1}$ for
$m \ge 2$. -/
theorem clausen_odd_pi_div_two {m : ℕ} (hm : 2 ≤ m) :
    Real.multipleClausen [2 * m - 1] (Real.pi / 2) =
      Real.multipleClausen [2 * m - 1] Real.pi / (2 : ℝ) ^ (2 * m - 1) := by
  have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [hm1]
  exact Real.multipleClausen_odd_pi_div_two (by omega)

/-- Odd-multiple multiplication formula for $\mathrm{Cl}_3$:
$\sum_{k=0}^{r-1} \mathrm{Cl}_3((2k+1)\pi / r) = -\frac{3}{4 r^2}\,\mathrm{Re}\,\zeta(3)$
for $r \ge 1$. -/
theorem sum_clausen_three_odd_pi_div {r : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range r, Real.multipleClausen [3] ((2 * (k : ℝ) + 1) * Real.pi / (r : ℝ))) =
      -(3 : ℝ) / (4 * (r : ℝ) ^ 2) * (riemannZeta 3).re :=
  Real.sum_multipleClausen_three_odd_pi_div hr

/-- Even-multiple multiplication formula for $\mathrm{Cl}_3$:
$\sum_{k=1}^{r-1} \mathrm{Cl}_3(2k\pi / r) = -(1 - 1 / r^2)\,\mathrm{Re}\,\zeta(3)$
for $r \ge 1$. -/
theorem sum_clausen_three_even_pi_div {r : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.Ico 1 r, Real.multipleClausen [3] (2 * (k : ℝ) * Real.pi / (r : ℝ))) =
      -(1 - 1 / (r : ℝ) ^ 2) * (riemannZeta 3).re :=
  Real.sum_multipleClausen_three_even_pi_div hr

/-- Clausen angle-pair evaluation
$\mathrm{Cl}_3(\pi/4) + \mathrm{Cl}_3(3\pi/4) = -\frac{3}{128}\,\mathrm{Re}\,\zeta(3)$. -/
theorem clausen_three_pi_div_four_add :
    Real.multipleClausen [3] (Real.pi / 4) + Real.multipleClausen [3] (3 * Real.pi / 4) =
      -(3 / 128 : ℝ) * (riemannZeta 3).re :=
  Real.multipleClausen_three_pi_div_four_add

/-- Clausen angle-pair evaluation
$\mathrm{Cl}_3(\pi/5) + \mathrm{Cl}_3(3\pi/5) = \frac{9}{25}\,\mathrm{Re}\,\zeta(3)$. -/
theorem clausen_three_pi_div_five_add :
    Real.multipleClausen [3] (Real.pi / 5) + Real.multipleClausen [3] (3 * Real.pi / 5) =
      (9 / 25 : ℝ) * (riemannZeta 3).re :=
  Real.multipleClausen_three_pi_div_five_add

/-- Clausen angle-pair evaluation
$\mathrm{Cl}_3(\pi/6) + \mathrm{Cl}_3(5\pi/6) = \frac{1}{12}\,\mathrm{Re}\,\zeta(3)$. -/
theorem clausen_three_pi_div_six_add :
    Real.multipleClausen [3] (Real.pi / 6) + Real.multipleClausen [3] (5 * Real.pi / 6) =
      (1 / 12 : ℝ) * (riemannZeta 3).re :=
  Real.multipleClausen_three_pi_div_six_add

/-- Clausen angle-pair evaluation
$\mathrm{Cl}_3(2\pi/5) + \mathrm{Cl}_3(4\pi/5) = -\frac{12}{25}\,\mathrm{Re}\,\zeta(3)$. -/
theorem clausen_three_two_pi_div_five_add :
    Real.multipleClausen [3] (2 * Real.pi / 5) + Real.multipleClausen [3] (4 * Real.pi / 5) =
      -(12 / 25 : ℝ) * (riemannZeta 3).re :=
  Real.multipleClausen_three_two_pi_div_five_add

/-- $\mathbb{N}^+$-indexed cubic inverse central binomial series evaluation on $[0, \pi]$:
$$\sum_{n=1}^{\infty} \frac{u^n}{n^3 \binom{2n}{n}}
  = 2\mathrm{Cl}_3(\theta) + 2\theta\,\mathrm{Cl}_2(\theta) - 2\,\mathrm{Re}\,\zeta(3)
    + \theta^2 \log\bigl(2\sin(\theta/2)\bigr)$$
where $u = 4\sin^2(\theta / 2)$. -/
theorem tsum_pnat_pow_div_cube_mul_centralBinom_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑' n : ℕ+, (4 * Real.sin (θ / 2) ^ 2) ^ (n : ℕ) /
        (((n : ℝ) ^ 3) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ))) =
      2 * Real.multipleClausen [3] θ + 2 * θ * Real.multipleClausen [2] θ -
        2 * (riemannZeta 3).re + θ ^ 2 * Real.log (2 * Real.sin (θ / 2)) := by
  rw [← Real.tsum_pow_div_cube_mul_centralBinom_eq hθ, ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval]
  push_cast
  rfl

/-- $\mathbb{N}^+$-indexed inverse central binomial series weighted by $H_{n-1}$ on $[0, \pi]$:
$$\sum_{n=1}^{\infty} \frac{H_{n-1} u^n}{n^2 \binom{2n}{n}}
  = 4\mathrm{Cl}_3(\pi - \theta) - 2\theta\,\mathrm{Cl}_2(\pi - \theta)
    + 3\,\mathrm{Re}\,\zeta(3)$$
where $u = 4\sin^2(\theta / 2)$. -/
theorem tsum_pnat_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑' n : ℕ+, (harmonic ((n : ℕ) - 1) : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n : ℕ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ))) =
      4 * Real.multipleClausen [3] (Real.pi - θ) - 2 * θ * Real.multipleClausen [2] (Real.pi - θ) +
        3 * (riemannZeta 3).re := by
  rw [← Real.tsum_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq hθ,
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval, Nat.add_sub_cancel]
  push_cast
  rfl

/-- $\mathbb{N}^+$-indexed inverse central binomial series weighted by $H_{2n-1}$ on $[0, \pi]$:
$$\sum_{n=1}^{\infty} \frac{H_{2n-1} u^n}{n^2 \binom{2n}{n}}
  = -2\mathrm{Cl}_3(\theta) + 4\mathrm{Cl}_3(\pi - \theta)
    - 2\theta\,\mathrm{Cl}_2(\pi - \theta) - \theta\,\mathrm{Cl}_2(\theta)
    + 5\,\mathrm{Re}\,\zeta(3)$$
where $u = 4\sin^2(\theta / 2)$. -/
theorem tsum_pnat_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (∑' n : ℕ+, (harmonic (2 * (n : ℕ) - 1) : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n : ℕ) /
        (((n : ℝ) ^ 2) * ((2 * (n : ℕ)).choose (n : ℕ) : ℝ))) =
      -2 * Real.multipleClausen [3] θ + 4 * Real.multipleClausen [3] (Real.pi - θ) -
        2 * θ * Real.multipleClausen [2] (Real.pi - θ) - θ * Real.multipleClausen [2] θ +
        5 * (riemannZeta 3).re := by
  rw [← Real.tsum_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq hθ,
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun k ↦ ?_
  have hval : ((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) = k + 1 := rfl
  rw [hval, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  push_cast
  rfl

end ClausenAndDavydychevKalmykov

end Papers.arxiv_2204_08277
