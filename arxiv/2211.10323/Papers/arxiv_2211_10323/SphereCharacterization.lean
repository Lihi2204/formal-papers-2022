module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.SphereParabolic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterization of Empty Parabolic Set for Inverted Spheres (`\ref{teo:inv_cp}`)

This module proves Theorem `\ref{teo:inv_cp}` of Marco Antônio do Couto Fernandes, "Möbius inversion
of surfaces in the Minkowski 3-space" (`arXiv:2211.10323`), with the repaired standing hypothesis
`p₀ ≠ 0` (whose necessity when `p₀ = 0` is witnessed by `parabolicSet_invertedSphere_zero_empty`):

- `parabolicSet_invertedSphere_empty_iff`: for `p₀ ≠ 0` and `r > 0`,
  `parabolicSet (invertedSphere p₀ r) = ∅` if and only if
  `2 * r + √(p₀ 2 ^ 2 + r ^ 2) < √(p₀ 0 ^ 2 + p₀ 1 ^ 2)` or
  `2 * r + √(p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|`.

## Main declarations

- `Papers.arxiv_2211_10323.parabolicSet_invertedSphere_empty_iff`

## Source correspondence

- `arXiv:2211.10323v1`, Section 4:
  `parabolicSet_invertedSphere_empty_iff`.

## Formalization notes

- In `arXiv:2211.10323v1`, Section 4 (`M_bius_Inversion.tex:490-492`), Theorem `\ref{teo:inv_cp}`
  omits the hypothesis `p₀ ≠ 0`. The origin case `p₀ = 0` fails the inequality condition while
  having empty parabolic set (`parabolicSet_invertedSphere_zero_empty` in `SphereParabolic.lean`).
  Adding `p₀ ≠ 0` yields the exact characterization `parabolicSet_invertedSphere_empty_iff`.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Forward Inequalities for `sphereF` and `sphereG` -/

section ForwardBounds

private lemma sphereF_lt_zero_of_rad_gt {p₀ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ = 1) (h : 2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)) :
    sphereF p₀ r w < 0 := by
  set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set c := |p₀ 2|
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hw2_le : w 2 ^ 2 ≤ 1 := by
    have h1 := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw2_abs : |w 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact hw2_le
  have hrad : Real.sqrt (p₀ 2 ^ 2 + r ^ 2) ^ 2 = c ^ 2 + r ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs]
  have hs0_lt : 2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < s₀ := h
  have hsq_s0 : (2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2)) ^ 2 < s₀ ^ 2 :=
    pow_lt_pow_left₀ hs0_lt (by positivity) two_ne_zero
  have hc_le : c ≤ Real.sqrt (p₀ 2 ^ 2 + r ^ 2) := by
    rw [← sq_abs (p₀ 2)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have hp2w2 : p₀ 2 * w 2 ≤ c := by
    calc p₀ 2 * w 2 ≤ |p₀ 2 * w 2| := le_abs_self _
      _ = c * |w 2| := abs_mul (p₀ 2) (w 2)
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hw2_abs (abs_nonneg _)
      _ = c := mul_one _
  have hstep : 4 * p₀ 2 * r * w 2 ≤ 4 * c * r := by
    nlinarith [hr, hp2w2]
  have hF_le : sphereF p₀ r w ≤ -s₀ ^ 2 + c ^ 2 + 4 * c * r + 3 * r ^ 2 := by
    have hxy : p₀ 0 ^ 2 + p₀ 1 ^ 2 = s₀ ^ 2 := hs0_sq.symm
    have hz : p₀ 2 ^ 2 = c ^ 2 := (sq_abs (p₀ 2)).symm
    rw [sphereF_def]
    nlinarith [hxy, hz, hw2_le, hstep, sq_nonneg r]
  nlinarith [hsq_s0, hrad, hc_le, hr]

private lemma sphereG_lt_zero_of_rad_gt {p₀ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ = 1) (h : 2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)) :
    sphereG p₀ r w < 0 := by
  set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set c := |p₀ 2|
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h1 := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith
  have hw2_le : w 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw2_abs : |w 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hw2_le
  have hcube : |w 2| ^ 3 ≤ w 2 ^ 2 := by
    calc |w 2| ^ 3 = |w 2| ^ 2 * |w 2| := by ring
      _ ≤ |w 2| ^ 2 * 1 := mul_le_mul_of_nonneg_left hw2_abs (sq_nonneg _)
      _ = w 2 ^ 2 := by rw [mul_one, sq_abs]
  have hp2_cube : p₀ 2 * w 2 ^ 3 ≤ c * w 2 ^ 2 := by
    have h1 : p₀ 2 * w 2 ^ 3 ≤ |p₀ 2 * w 2 ^ 3| := le_abs_self _
    have h2 : |p₀ 2 * w 2 ^ 3| = c * |w 2| ^ 3 := by rw [abs_mul, abs_pow]
    nlinarith [h1, h2, hcube, abs_nonneg (p₀ 2)]
  have hcs_xy : -(s₀ * Real.sqrt (1 - w 2 ^ 2)) ≤ p₀ 0 * w 0 + p₀ 1 * w 1 := by
    have h0 : (p₀ 0 * w 0 + p₀ 1 * w 1) ^ 2 ≤
        (p₀ 0 ^ 2 + p₀ 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      nlinarith [sq_nonneg (p₀ 0 * w 1 - p₀ 1 * w 0)]
    have hwxy : w 0 ^ 2 + w 1 ^ 2 = 1 - w 2 ^ 2 := by linarith
    have hs1 : Real.sqrt (1 - w 2 ^ 2) ^ 2 = 1 - w 2 ^ 2 := Real.sq_sqrt (by linarith)
    rw [hwxy, ← hs0_sq, ← hs1, ← mul_pow] at h0
    exact (abs_le_of_sq_le_sq' h0 (by positivity)).1
  have hsqrt_le : Real.sqrt (1 - w 2 ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg (w 2)]⟩
  have hlin_xy : -(s₀ * (1 - w 2 ^ 2)) ≤ (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) := by
    have h1 : -(s₀ * Real.sqrt (1 - w 2 ^ 2)) * (1 - w 2 ^ 2) ≤
        (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) :=
      mul_le_mul_of_nonneg_right hcs_xy (by linarith)
    have h2 : s₀ * Real.sqrt (1 - w 2 ^ 2) ≤ s₀ * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    have h3 : s₀ * Real.sqrt (1 - w 2 ^ 2) * (1 - w 2 ^ 2) ≤ s₀ * (1 - w 2 ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hw2_le)
    linarith
  have hG_ub : sphereG p₀ r w ≤
      -(s₀ ^ 2) + c ^ 2 + 4 * c * r * w 2 ^ 2 + 3 * r ^ 2 * (2 * w 2 ^ 2 - 1) +
        4 * r * s₀ * (1 - w 2 ^ 2) := by
    have hxy : p₀ 0 ^ 2 + p₀ 1 ^ 2 = s₀ ^ 2 := hs0_sq.symm
    have hz : p₀ 2 ^ 2 = c ^ 2 := (sq_abs (p₀ 2)).symm
    rw [sphereG_def]
    nlinarith [hxy, hz, hp2_cube, hlin_xy, hr]
  have h0_lt : -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀ < 0 := by
    have hA_nonneg : 0 ≤ Real.sqrt (p₀ 2 ^ 2 + r ^ 2) := Real.sqrt_nonneg _
    have hA_sq : Real.sqrt (p₀ 2 ^ 2 + r ^ 2) ^ 2 = c ^ 2 + r ^ 2 := by
      rw [Real.sq_sqrt (by positivity), sq_abs]
    have hdiff : Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < s₀ - 2 * r := by linarith
    have hsq : Real.sqrt (p₀ 2 ^ 2 + r ^ 2) ^ 2 < (s₀ - 2 * r) ^ 2 :=
      pow_lt_pow_left₀ hdiff hA_nonneg two_ne_zero
    linarith
  have h1_lt : -(s₀ ^ 2) + c ^ 2 + 4 * c * r + 3 * r ^ 2 < 0 := by
    have hA_sq : Real.sqrt (p₀ 2 ^ 2 + r ^ 2) ^ 2 = c ^ 2 + r ^ 2 := by
      rw [Real.sq_sqrt (by positivity), sq_abs]
    have hsq : (2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2)) ^ 2 < s₀ ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) two_ne_zero
    have hc_le : c ≤ Real.sqrt (p₀ 2 ^ 2 + r ^ 2) := by
      rw [← sq_abs (p₀ 2)]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
    nlinarith [hr]
  have hcomb :
      -(s₀ ^ 2) + c ^ 2 + 4 * c * r * w 2 ^ 2 + 3 * r ^ 2 * (2 * w 2 ^ 2 - 1) +
          4 * r * s₀ * (1 - w 2 ^ 2) =
        (1 - w 2 ^ 2) * (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀) +
          w 2 ^ 2 * (-(s₀ ^ 2) + c ^ 2 + 4 * c * r + 3 * r ^ 2) := by ring
  have haff : (1 - w 2 ^ 2) * (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀) +
      w 2 ^ 2 * (-(s₀ ^ 2) + c ^ 2 + 4 * c * r + 3 * r ^ 2) < 0 := by
    by_cases hw0 : w 2 ^ 2 = 0
    · rw [hw0]; linarith
    · have hnonpos :
          (1 - w 2 ^ 2) * (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw2_le) h0_lt.le
      have hwpos : 0 < w 2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
      have hneg2 : w 2 ^ 2 * (-(s₀ ^ 2) + c ^ 2 + 4 * c * r + 3 * r ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hwpos h1_lt
      linarith
  linarith [hG_ub, hcomb, haff]

private lemma sphereF_pos_of_abs_c_gt {p₀ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ = 1) (h : 2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|) :
    0 < sphereF p₀ r w := by
  set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set c := |p₀ 2|
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hw2_le : w 2 ^ 2 ≤ 1 := by
    have h1 := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw2_abs : |w 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hw2_le
  have hB_sq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) ^ 2 = s₀ ^ 2 + r ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hs0_sq]
  have hsq : (2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2)) ^ 2 < c ^ 2 :=
    pow_lt_pow_left₀ h (by positivity) two_ne_zero
  have hs0_le : s₀ ≤ Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) := by
    rw [← hs0_sq]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have hc_gt2r : 2 * r < c := by linarith [Real.sqrt_nonneg (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2)]
  have hquad_lb : 2 * r ^ 2 - 4 * c * r ≤ 4 * p₀ 2 * r * w 2 + 2 * r ^ 2 * w 2 ^ 2 := by
    have hp2w2 : -(c * |w 2|) ≤ p₀ 2 * w 2 := by
      have h1 : |p₀ 2 * w 2| = c * |w 2| := abs_mul (p₀ 2) (w 2)
      have h2 := neg_le_of_abs_le (le_refl |p₀ 2 * w 2|)
      linarith
    have hrem : 0 ≤ 2 * r * (1 - |w 2|) * (2 * c - r * (1 + |w 2|)) := by
      have h1 : 0 ≤ 1 - |w 2| := sub_nonneg.mpr hw2_abs
      have h2 : 0 ≤ 2 * c - r * (1 + |w 2|) := by nlinarith [hc_gt2r, hr, hw2_abs]
      exact mul_nonneg (mul_nonneg (by positivity) h1) h2
    have hsqw : w 2 ^ 2 = |w 2| ^ 2 := (sq_abs (w 2)).symm
    nlinarith [hp2w2, hrem, hsqw, hr]
  have hF_lb : -(s₀ ^ 2) + c ^ 2 + 3 * r ^ 2 - 4 * c * r ≤ sphereF p₀ r w := by
    rw [sphereF_def, ← sq_abs (p₀ 2)]
    linarith [hs0_sq, hquad_lb]
  have hdiff_lt : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < c - 2 * r := by linarith
  have hsq2 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) ^ 2 < (c - 2 * r) ^ 2 :=
    pow_lt_pow_left₀ hdiff_lt (Real.sqrt_nonneg _) two_ne_zero
  linarith [hB_sq, hsq2, hF_lb]

private lemma sphereG_pos_of_abs_c_gt {p₀ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ = 1) (h : 2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|) :
    0 < sphereG p₀ r w := by
  set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  set c := |p₀ 2|
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h1 := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith
  have hw2_le : w 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw2_abs : |w 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hw2_le
  have hcube : |w 2| ^ 3 ≤ w 2 ^ 2 := by
    calc |w 2| ^ 3 = |w 2| ^ 2 * |w 2| := by ring
      _ ≤ |w 2| ^ 2 * 1 := mul_le_mul_of_nonneg_left hw2_abs (sq_nonneg _)
      _ = w 2 ^ 2 := by rw [mul_one, sq_abs]
  have hp2_cube : -(c * w 2 ^ 2) ≤ p₀ 2 * w 2 ^ 3 := by
    have h1 : |p₀ 2 * w 2 ^ 3| = c * |w 2| ^ 3 := by rw [abs_mul, abs_pow]
    nlinarith [neg_le_of_abs_le (le_refl |p₀ 2 * w 2 ^ 3|), h1, hcube, abs_nonneg (p₀ 2)]
  have hcs_xy : p₀ 0 * w 0 + p₀ 1 * w 1 ≤ s₀ * Real.sqrt (1 - w 2 ^ 2) := by
    have h0 : (p₀ 0 * w 0 + p₀ 1 * w 1) ^ 2 ≤
        (p₀ 0 ^ 2 + p₀ 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      nlinarith [sq_nonneg (p₀ 0 * w 1 - p₀ 1 * w 0)]
    have hwxy : w 0 ^ 2 + w 1 ^ 2 = 1 - w 2 ^ 2 := by linarith
    have hs1 : Real.sqrt (1 - w 2 ^ 2) ^ 2 = 1 - w 2 ^ 2 := Real.sq_sqrt (by linarith)
    rw [hwxy, ← hs0_sq, ← hs1, ← mul_pow] at h0
    exact (abs_le_of_sq_le_sq' h0 (by positivity)).2
  have hsqrt_le : Real.sqrt (1 - w 2 ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg (w 2)]⟩
  have hlin_xy : (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) ≤ s₀ * (1 - w 2 ^ 2) := by
    have h1 : (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) ≤
        s₀ * Real.sqrt (1 - w 2 ^ 2) * (1 - w 2 ^ 2) :=
      mul_le_mul_of_nonneg_right hcs_xy (by linarith)
    have h2 : s₀ * Real.sqrt (1 - w 2 ^ 2) ≤ s₀ * 1 :=
      mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
    have h3 : s₀ * Real.sqrt (1 - w 2 ^ 2) * (1 - w 2 ^ 2) ≤ s₀ * (1 - w 2 ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hw2_le)
    exact h1.trans h3
  have hG_lb :
      -(s₀ ^ 2) + c ^ 2 - 4 * c * r * w 2 ^ 2 + 3 * r ^ 2 * (2 * w 2 ^ 2 - 1) -
          4 * r * s₀ * (1 - w 2 ^ 2) ≤
        sphereG p₀ r w := by
    rw [sphereG_def, ← sq_abs (p₀ 2)]
    have hmul1 : -(4 * r * c * w 2 ^ 2) ≤ 4 * r * (p₀ 2 * w 2 ^ 3) := by
      nlinarith [hp2_cube, hr]
    have hmul2 : -(4 * r * (s₀ * (1 - w 2 ^ 2))) ≤
        -(4 * r * ((p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2))) := by
      nlinarith [hlin_xy, hr]
    linarith [hs0_sq]
  have hB_sq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) ^ 2 = s₀ ^ 2 + r ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hs0_sq]
  have hs0_le : s₀ ≤ Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) := by
    rw [← hs0_sq]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg r])
  have h0_pos : 0 < -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 - 4 * r * s₀ := by
    have hc_gt : 2 * r + s₀ < c := lt_of_le_of_lt (by linarith) h
    have hsq : (2 * r + s₀) ^ 2 < c ^ 2 := pow_lt_pow_left₀ hc_gt (by positivity) two_ne_zero
    nlinarith [hr]
  have h1_pos : 0 < -(s₀ ^ 2) + c ^ 2 - 4 * c * r + 3 * r ^ 2 := by
    have hc_diff : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < c - 2 * r := by linarith
    have hsq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) ^ 2 < (c - 2 * r) ^ 2 :=
      pow_lt_pow_left₀ hc_diff (Real.sqrt_nonneg _) two_ne_zero
    linarith
  have hcomb :
      -(s₀ ^ 2) + c ^ 2 - 4 * c * r * w 2 ^ 2 + 3 * r ^ 2 * (2 * w 2 ^ 2 - 1) -
          4 * r * s₀ * (1 - w 2 ^ 2) =
        (1 - w 2 ^ 2) * (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 - 4 * r * s₀) +
          w 2 ^ 2 * (-(s₀ ^ 2) + c ^ 2 - 4 * c * r + 3 * r ^ 2) := by ring
  have haff : 0 < (1 - w 2 ^ 2) * (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 - 4 * r * s₀) +
      w 2 ^ 2 * (-(s₀ ^ 2) + c ^ 2 - 4 * c * r + 3 * r ^ 2) := by
    by_cases hw0 : w 2 ^ 2 = 0
    · rw [hw0]; linarith
    · have hwpos : 0 < w 2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
      nlinarith [mul_pos hwpos h1_pos,
        mul_nonneg (sub_nonneg.mpr hw2_le) (le_of_lt h0_pos)]
  linarith [hG_lb, hcomb, haff]

end ForwardBounds

/-! ### 2. Converse Case Analysis via Explicit Orthonormal Frame and IVT -/

section ConverseAnalysis

private noncomputable def frameVec (p₀ : ℝ³) (lam z : ℝ) : ℝ³ :=
  let s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  let sgn := if 0 ≤ p₀ 2 then (1 : ℝ) else -1
  let ux := if s₀ = 0 then (1 : ℝ) else p₀ 0 / s₀
  let uy := if s₀ = 0 then (0 : ℝ) else p₀ 1 / s₀
  let s_z := Real.sqrt (1 - z ^ 2)
  let s_l := Real.sqrt (1 - lam ^ 2)
  !₂[s_z * (lam * ux - s_l * uy), s_z * (lam * uy + s_l * ux), sgn * z]

private lemma frameVec_norm {p₀ : ℝ³} {lam z : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    ‖frameVec p₀ lam z‖ = 1 := by
  have hz_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hz)))
  have hl_sq : Real.sqrt (1 - lam ^ 2) ^ 2 = 1 - lam ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hlam)))
  set s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  have hu : (if s₀ = 0 then (1 : ℝ) else p₀ 0 / s₀) ^ 2 +
      (if s₀ = 0 then (0 : ℝ) else p₀ 1 / s₀) ^ 2 = 1 := by
    by_cases hs : s₀ = 0
    · simp [hs]
    · simp only [hs, ↓reduceIte]
      have hs2 : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hs]
      nlinarith [hs2]
  have hsgn : (if 0 ≤ p₀ 2 then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hn : ‖frameVec p₀ lam z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, frameVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    set sgn := if 0 ≤ p₀ 2 then (1 : ℝ) else -1
    set ux := if s₀ = 0 then (1 : ℝ) else p₀ 0 / s₀
    set uy := if s₀ = 0 then (0 : ℝ) else p₀ 1 / s₀
    set s_z := Real.sqrt (1 - z ^ 2)
    set s_l := Real.sqrt (1 - lam ^ 2)
    have h01 : (s_z * (lam * ux - s_l * uy)) ^ 2 + (s_z * (lam * uy + s_l * ux)) ^ 2 =
        s_z ^ 2 * ((lam ^ 2 + s_l ^ 2) * (ux ^ 2 + uy ^ 2)) := by ring
    rw [show s_z * (lam * ux - s_l * uy) * (s_z * (lam * ux - s_l * uy)) +
        s_z * (lam * uy + s_l * ux) * (s_z * (lam * uy + s_l * ux)) +
        sgn * z * (sgn * z) =
        (s_z * (lam * ux - s_l * uy)) ^ 2 + (s_z * (lam * uy + s_l * ux)) ^ 2 +
          sgn ^ 2 * z ^ 2 by ring,
      h01, hl_sq, hu, hsgn, hz_sq]
    ring
  nlinarith [norm_nonneg (frameVec p₀ lam z), hn]

private lemma sphereG_eq_of_norm_eq_one {p₀ w : ℝ³} {r : ℝ} (hw : ‖w‖ = 1) :
    let q := minkowskiInner (p₀ + r • w) (p₀ + r • w)
    sphereG p₀ r w = 2 * q * (w 2 ^ 2 - 1) + (2 * w 2 ^ 2 - 1) * sphereF p₀ r w := by
  intro q
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  have hq : q = p₀ 0 ^ 2 + p₀ 1 ^ 2 - p₀ 2 ^ 2 +
      2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 - p₀ 2 * w 2) + r ^ 2 * (1 - 2 * w 2 ^ 2) := by
    dsimp only [q]
    rw [minkowskiInner_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination r ^ 2 * hw_sq
  rw [hq, sphereG_def, sphereF_def]
  ring

private lemma sphereF_add_minkowskiInner_of_norm_eq_one {p₀ w : ℝ³} {r : ℝ} (hw : ‖w‖ = 1) :
    sphereF p₀ r w + minkowskiInner (p₀ + r • w) (p₀ + r • w) =
      2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r) := by
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  rw [sphereF_def, minkowskiInner_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination r ^ 2 * hw_sq

private lemma frameVec_eval {p₀ : ℝ³} {r lam z : ℝ}
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    let s₀ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
    let c := |p₀ 2|
    let w := frameVec p₀ lam z
    p₀ 2 * w 2 = c * z ∧
    p₀ 2 * w 2 ^ 3 = c * z ^ 3 ∧
    w 2 ^ 2 = z ^ 2 ∧
    p₀ 0 * w 0 + p₀ 1 * w 1 = lam * s₀ * Real.sqrt (1 - z ^ 2) ∧
    minkowskiInner (p₀ + r • w) (p₀ + r • w) =
      s₀ ^ 2 - c ^ 2 + 2 * r * (lam * s₀ * Real.sqrt (1 - z ^ 2) - c * z) +
        r ^ 2 * (1 - 2 * z ^ 2) ∧
    sphereF p₀ r w = -(s₀ ^ 2) + c ^ 2 + r ^ 2 + 4 * c * r * z + 2 * r ^ 2 * z ^ 2 ∧
    sphereG p₀ r w = -(s₀ ^ 2) + c ^ 2 + 4 * c * r * z ^ 3 + 3 * r ^ 2 * (2 * z ^ 2 - 1) -
      4 * r * lam * s₀ * Real.sqrt (1 - z ^ 2) * (1 - z ^ 2) := by
  intro s₀ c w
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hp2 : p₀ 2 * (if 0 ≤ p₀ 2 then (1 : ℝ) else -1) = c := by
    by_cases h : 0 ≤ p₀ 2 <;> simp [h, c, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hsgn2 : (if 0 ≤ p₀ 2 then (1 : ℝ) else -1 : ℝ) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hsgn3 : (if 0 ≤ p₀ 2 then (1 : ℝ) else -1 : ℝ) ^ 3 =
      if 0 ≤ p₀ 2 then (1 : ℝ) else -1 := by
    split_ifs <;> norm_num
  have hxy : p₀ 0 * w 0 + p₀ 1 * w 1 = lam * s₀ * Real.sqrt (1 - z ^ 2) := by
    have hspec : w 0 = Real.sqrt (1 - z ^ 2) *
          (lam * (if s₀ = 0 then (1 : ℝ) else p₀ 0 / s₀) -
            Real.sqrt (1 - lam ^ 2) * (if s₀ = 0 then (0 : ℝ) else p₀ 1 / s₀)) ∧
        w 1 = Real.sqrt (1 - z ^ 2) *
          (lam * (if s₀ = 0 then (0 : ℝ) else p₀ 1 / s₀) +
            Real.sqrt (1 - lam ^ 2) * (if s₀ = 0 then (1 : ℝ) else p₀ 0 / s₀)) := by
      constructor <;> rfl
    rw [hspec.1, hspec.2]
    by_cases hs : s₀ = 0
    · have h0 : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 := by rw [← hs0_sq, hs]; norm_num
      have hx0 : p₀ 0 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
      have hy0 : p₀ 1 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
      simp [hs, hx0, hy0]
    · simp only [hs, ↓reduceIte]
      have hid : p₀ 0 * (Real.sqrt (1 - z ^ 2) * (lam * (p₀ 0 / s₀) -
            Real.sqrt (1 - lam ^ 2) * (p₀ 1 / s₀))) +
          p₀ 1 * (Real.sqrt (1 - z ^ 2) * (lam * (p₀ 1 / s₀) +
            Real.sqrt (1 - lam ^ 2) * (p₀ 0 / s₀))) =
          lam * ((p₀ 0 ^ 2 + p₀ 1 ^ 2) / s₀) * Real.sqrt (1 - z ^ 2) := by
        field_simp [hs]
        ring
      rw [hid, ← hs0_sq, sq, mul_div_cancel_right₀ _ hs]
  have hf2 : w 2 = (if 0 ≤ p₀ 2 then (1 : ℝ) else -1) * z := by
    simp [w, frameVec]
  have hp2w2 : p₀ 2 * w 2 = c * z := by rw [hf2, ← mul_assoc, hp2]
  have hp2w2_3 : p₀ 2 * w 2 ^ 3 = c * z ^ 3 := by
    rw [hf2, mul_pow, hsgn3]
    calc p₀ 2 * ((if 0 ≤ p₀ 2 then (1 : ℝ) else -1) * z ^ 3)
        = (p₀ 2 * if 0 ≤ p₀ 2 then (1 : ℝ) else -1) * z ^ 3 := by ring
      _ = c * z ^ 3 := by rw [hp2]
  have hw2_2 : w 2 ^ 2 = z ^ 2 := by rw [hf2, mul_pow, hsgn2, one_mul]
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rw [frameVec_norm hlam hz, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  have h1 : p₀ 0 ^ 2 + p₀ 1 ^ 2 = s₀ ^ 2 := hs0_sq.symm
  have h2 : p₀ 2 ^ 2 = c ^ 2 := (sq_abs (p₀ 2)).symm
  have hmink : minkowskiInner (p₀ + r • w) (p₀ + r • w) =
      s₀ ^ 2 - c ^ 2 + 2 * r * (lam * s₀ * Real.sqrt (1 - z ^ 2) - c * z) +
        r ^ 2 * (1 - 2 * z ^ 2) := by
    rw [minkowskiInner_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination h1 - h2 + 2 * r * hxy - 2 * r * hp2w2 + r ^ 2 * (hw_sq - 2 * hw2_2)
  have hF : sphereF p₀ r w = -(s₀ ^ 2) + c ^ 2 + r ^ 2 + 4 * c * r * z + 2 * r ^ 2 * z ^ 2 := by
    rw [sphereF_def]
    linear_combination -h1 + h2 + 4 * r * hp2w2 + 2 * r ^ 2 * hw2_2
  have hG : sphereG p₀ r w = -(s₀ ^ 2) + c ^ 2 + 4 * c * r * z ^ 3 +
      3 * r ^ 2 * (2 * z ^ 2 - 1) - 4 * r * lam * s₀ * Real.sqrt (1 - z ^ 2) * (1 - z ^ 2) := by
    rw [sphereG_def]
    linear_combination -h1 + h2 + 4 * r * hp2w2_3 + 6 * r ^ 2 * hw2_2 -
      4 * r * (1 - z ^ 2) * hxy + 4 * r * (p₀ 0 * w 0 + p₀ 1 * w 1) * hw2_2
  exact ⟨hp2w2, hp2w2_3, hw2_2, hxy, hmink, hF, hG⟩

private noncomputable def framePolyF (s₀ c r z : ℝ) : ℝ :=
  -(s₀ ^ 2) + c ^ 2 + r ^ 2 + 4 * c * r * z + 2 * r ^ 2 * z ^ 2

private noncomputable def framePolyG (s₀ c r lam z : ℝ) : ℝ :=
  -(s₀ ^ 2) + c ^ 2 + 4 * c * r * z ^ 3 + 3 * r ^ 2 * (2 * z ^ 2 - 1) -
    4 * r * lam * s₀ * Real.sqrt (1 - z ^ 2) * (1 - z ^ 2)

private lemma continuous_framePolyG (s₀ c r lam : ℝ) :
    Continuous (fun z : ℝ ↦ framePolyG s₀ c r lam z) := by
  unfold framePolyG
  fun_prop

private lemma exists_mem_parabolicSet_of_frame {p₀ : ℝ³} {r lam z : ℝ} (hr : 0 < r)
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (hq : minkowskiInner (p₀ + r • frameVec p₀ lam z) (p₀ + r • frameVec p₀ lam z) ≠ 0)
    (hfg : sphereF p₀ r (frameVec p₀ lam z) = 0 ∨ sphereG p₀ r (frameVec p₀ lam z) = 0) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty :=
  ⟨mobiusInv (p₀ + r • frameVec p₀ lam z),
    (mem_parabolicSet_invertedSphere_iff hr (frameVec_norm hlam hz) hq).mpr hfg⟩

private lemma exists_parabolic_of_origin_xy_ge {p₀ : ℝ³} {c r : ℝ} (hr : 0 < r)
    (hc_pos : 0 < c) (hp00 : p₀ 0 = 0) (hp01 : p₀ 1 = 0)
    (hs0 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = 0) (hc_eq : |p₀ 2| = c)
    (hsqrt3 : Real.sqrt 3 * r ≤ c) (hc_lt3 : c < 3 * r) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hlam0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3r2 : 3 * r ^ 2 ≤ c ^ 2 := by
    have h1 : (Real.sqrt 3 * r) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hsqrt3 2
    have h2' : (Real.sqrt 3 * r) ^ 2 = 3 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hgm1 : framePolyG 0 c r 0 (-1) < 0 := by
    have hval : framePolyG 0 c r 0 (-1) = (c - r) * (c - 3 * r) := by unfold framePolyG; ring
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hcr : r < c := by nlinarith [mul_lt_mul_of_pos_right hs3 hr]
    rw [hval]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hg0 : 0 ≤ framePolyG 0 c r 0 0 := by
    have hval : framePolyG 0 c r 0 0 = c ^ 2 - 3 * r ^ 2 := by unfold framePolyG; ring
    linarith
  have hivt : (0 : ℝ) ∈ Set.Icc (framePolyG 0 c r 0 (-1)) (framePolyG 0 c r 0 0) :=
    ⟨hgm1.le, hg0⟩
  obtain ⟨z, hz, hzG⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    (continuous_framePolyG 0 c r 0).continuousOn hivt
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
  obtain ⟨hp2w2, _, hw2_2, _, hq, hF, hG⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam0 hzIcc
  have hGz : sphereG p₀ r (frameVec p₀ 0 z) = 0 := by
    rw [hG, hs0, hc_eq]
    simpa [framePolyG] using hzG
  refine exists_mem_parabolicSet_of_frame hr hlam0 hzIcc ?_ (Or.inr hGz)
  intro hq0
  have hid :=
    sphereG_eq_of_norm_eq_one (frameVec_norm (p₀ := p₀) hlam0 hzIcc) (p₀ := p₀) (r := r)
  dsimp only at hid
  rw [hGz, hq0, hw2_2] at hid
  simp only [mul_zero, zero_mul, zero_add] at hid
  rcases mul_eq_zero.mp hid.symm with h2z | hFz
  · have hz_sq : z ^ 2 = 1 / 2 := by linarith
    have hq_val : -(c ^ 2) - 2 * r * c * z = 0 := by
      rw [hq, hs0, hc_eq] at hq0
      linear_combination hq0 + 2 * r ^ 2 * hz_sq
    have hcz : c * z = -(c ^ 2 / (2 * r)) := by
      have hmul : (c * z) * (2 * r) = -(c ^ 2) := by linear_combination -hq_val
      have hdiv : c * z = -(c ^ 2) / (2 * r) :=
        eq_div_of_mul_eq (mul_ne_zero two_ne_zero hr.ne') hmul
      rwa [neg_div] at hdiv
    have h1 : (c * z) ^ 2 = c ^ 2 * z ^ 2 := by ring
    rw [hcz, hz_sq] at h1
    have h2' : c ^ 2 = 2 * r ^ 2 := by
      field_simp [hr.ne'] at h1
      exact h1
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    linarith
  · have hFz_val : framePolyF 0 c r z = 0 := by
      rw [hF, hs0, hc_eq] at hFz
      simpa [framePolyF] using hFz
    have hadd := sphereF_add_minkowskiInner_of_norm_eq_one
      (frameVec_norm (p₀ := p₀) hlam0 hzIcc) (p₀ := p₀) (r := r)
    rw [hFz, hq0, zero_add] at hadd
    rw [hp00, hp01, zero_mul, zero_mul, zero_add, zero_add, hp2w2, hc_eq] at hadd
    have hcz : c * z + r = 0 :=
      (mul_eq_zero.mp hadd.symm).resolve_left (mul_ne_zero two_ne_zero hr.ne')
    have hcz_eq : c * z = -r := by linarith
    have hF_eval : c ^ 2 * framePolyF 0 c r z = (c ^ 2 - r ^ 2) * (c ^ 2 - 2 * r ^ 2) := by
      unfold framePolyF
      calc c ^ 2 * (-0 ^ 2 + c ^ 2 + r ^ 2 + 4 * c * r * z + 2 * r ^ 2 * z ^ 2)
          = c ^ 4 + c ^ 2 * r ^ 2 + 4 * c ^ 2 * r * (c * z) + 2 * r ^ 2 * (c * z) ^ 2 := by ring
        _ = c ^ 4 + c ^ 2 * r ^ 2 + 4 * c ^ 2 * r * (-r) + 2 * r ^ 2 * (-r) ^ 2 := by rw [hcz_eq]
        _ = (c ^ 2 - r ^ 2) * (c ^ 2 - 2 * r ^ 2) := by ring
    have h1 : (c ^ 2 - r ^ 2) * (c ^ 2 - 2 * r ^ 2) = 0 := by
      rw [← hF_eval, hFz_val, mul_zero]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    exact absurd h1 (mul_ne_zero (by linarith) (by linarith))

private lemma exists_parabolic_of_origin_xy_lt {p₀ : ℝ³} {c r : ℝ} (hr : 0 < r)
    (hc_pos : 0 < c) (hs0 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = 0) (hc_eq : |p₀ 2| = c)
    (hc_lt_s3 : c < Real.sqrt 3 * r) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hlam0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc2_lt : c ^ 2 < 3 * r ^ 2 := by
    have h1 : c ^ 2 < (Real.sqrt 3 * r) ^ 2 := pow_lt_pow_left₀ hc_lt_s3 (by positivity) two_ne_zero
    have h2' : (Real.sqrt 3 * r) ^ 2 = 3 * r ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hg0 : framePolyG 0 c r 0 0 < 0 := by
    have hval : framePolyG 0 c r 0 0 = c ^ 2 - 3 * r ^ 2 := by unfold framePolyG; ring
    linarith
  have hg1 : 0 < framePolyG 0 c r 0 1 := by
    have hval : framePolyG 0 c r 0 1 = c ^ 2 + 4 * c * r + 3 * r ^ 2 := by unfold framePolyG; ring
    nlinarith [hc_pos, hr]
  have hivt : (0 : ℝ) ∈ Set.Icc (framePolyG 0 c r 0 0) (framePolyG 0 c r 0 1) :=
    ⟨hg0.le, hg1.le⟩
  obtain ⟨z, hz, hzG⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_framePolyG 0 c r 0).continuousOn hivt
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hz.1, hz.2⟩
  obtain ⟨_, _, hw2_2, _, hq, hF, hG⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam0 hzIcc
  have hGz : sphereG p₀ r (frameVec p₀ 0 z) = 0 := by
    rw [hG, hs0, hc_eq]
    simpa [framePolyG] using hzG
  refine exists_mem_parabolicSet_of_frame hr hlam0 hzIcc ?_ (Or.inr hGz)
  intro hq0
  have hid :=
    sphereG_eq_of_norm_eq_one (frameVec_norm (p₀ := p₀) hlam0 hzIcc) (p₀ := p₀) (r := r)
  dsimp only at hid
  rw [hGz, hq0, hw2_2] at hid
  simp only [mul_zero, zero_mul, zero_add] at hid
  rcases mul_eq_zero.mp hid.symm with h2z | hFz
  · have hz_sq : z ^ 2 = 1 / 2 := by linarith
    have hq_val : -(c ^ 2) - 2 * r * c * z = 0 := by
      rw [hq, hs0, hc_eq] at hq0
      linear_combination hq0 + 2 * r ^ 2 * hz_sq
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
    have hrcz : 0 ≤ 2 * r * c * z := mul_nonneg (mul_nonneg (by positivity) hc_pos.le) hz.1
    linarith
  · have hFz_val : framePolyF 0 c r z = 0 := by
      rw [hF, hs0, hc_eq] at hFz
      simpa [framePolyF] using hFz
    have hF_unfold : framePolyF 0 c r z = c ^ 2 + r ^ 2 + 4 * c * r * z + 2 * r ^ 2 * z ^ 2 := by
      unfold framePolyF; ring
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_pos.ne'
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
    have h4crz : 0 ≤ 4 * c * r * z := mul_nonneg (mul_nonneg (by positivity) hr.le) hz.1
    have h2r2z2 : 0 ≤ 2 * r ^ 2 * z ^ 2 := by positivity
    linarith

private lemma exists_parabolic_of_origin_xy {p₀ : ℝ³} {r : ℝ} (hr : 0 < r)
    (hs0 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = 0) (hc_pos : 0 < |p₀ 2|)
    (h2 : |p₀ 2| ≤ 2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2)) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  let c : ℝ := |p₀ 2|
  have hs0_sq : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 := by
    have hsq := Real.sq_sqrt (show 0 ≤ p₀ 0 ^ 2 + p₀ 1 ^ 2 by positivity)
    rw [hs0, zero_pow two_ne_zero] at hsq
    exact hsq.symm
  have hp00 : p₀ 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p₀ 1)]) (sq_nonneg _))
  have hp01 : p₀ 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p₀ 0)]) (sq_nonneg _))
  have hc_le : c ≤ 3 * r := by
    have hsq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) = r := by
      rw [hs0_sq, zero_add, Real.sqrt_sq hr.le]
    change |p₀ 2| ≤ 3 * r
    linarith
  have hlam0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  by_cases hc3 : c = 3 * r
  · have hzm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    obtain ⟨_, _, _, _, hq, _, hG⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam0 hzm1
    refine exists_mem_parabolicSet_of_frame hr hlam0 hzm1 ?_ (Or.inr ?_)
    · rw [hq, hs0]
      change 0 ^ 2 - c ^ 2 + 2 * r * (0 * 0 * Real.sqrt (1 - (-1) ^ 2) - c * -1) +
          r ^ 2 * (1 - 2 * (-1) ^ 2) ≠ 0
      rw [hc3]
      have hval : 0 ^ 2 - (3 * r) ^ 2 + 2 * r * (0 * 0 * Real.sqrt (1 - (-1) ^ 2) - 3 * r * -1) +
          r ^ 2 * (1 - 2 * (-1) ^ 2) = -(4 * r ^ 2) := by ring
      rw [hval]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr.ne'
      linarith
    · rw [hG, hs0]
      change -(0 ^ 2) + c ^ 2 + 4 * c * r * (-1) ^ 3 + 3 * r ^ 2 * (2 * (-1) ^ 2 - 1) -
          4 * r * 0 * 0 * Real.sqrt (1 - (-1) ^ 2) * (1 - (-1) ^ 2) = 0
      rw [hc3]
      ring
  · have hc_lt3 : c < 3 * r := lt_of_le_of_ne hc_le hc3
    by_cases hsqrt3 : Real.sqrt 3 * r ≤ c
    · exact exists_parabolic_of_origin_xy_ge hr hc_pos hp00 hp01 hs0 rfl hsqrt3 hc_lt3
    · exact exists_parabolic_of_origin_xy_lt hr hc_pos hs0 rfl (lt_of_not_ge hsqrt3)

private lemma exists_parabolic_of_pos_xy_f0 {p₀ : ℝ³} {s₀ c r : ℝ} (hr : 0 < r)
    (hs0_pos : 0 < s₀) (hs0_eq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = s₀) (hc_eq : |p₀ 2| = c)
    (hf0 : framePolyF s₀ c r 0 = 0) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hlam1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hlamm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hz0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, hq1, hF1, _⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam1 hz0
  obtain ⟨_, _, _, _, hqm1, hFm1, _⟩ := frameVec_eval (p₀ := p₀) (r := r) hlamm1 hz0
  have hF1_zero : sphereF p₀ r (frameVec p₀ 1 0) = 0 := by
    rw [hF1, hs0_eq, hc_eq]
    simpa [framePolyF] using hf0
  have hFm1_zero : sphereF p₀ r (frameVec p₀ (-1) 0) = 0 := by
    rw [hFm1, hs0_eq, hc_eq]
    simpa [framePolyF] using hf0
  by_cases hq1_0 : minkowskiInner (p₀ + r • frameVec p₀ 1 0)
      (p₀ + r • frameVec p₀ 1 0) = 0
  · refine exists_mem_parabolicSet_of_frame hr hlamm1 hz0 ?_ (Or.inl hFm1_zero)
    rw [hqm1, hs0_eq, hc_eq]
    rw [hq1, hs0_eq, hc_eq] at hq1_0
    have hsone : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsone] at hq1_0 ⊢
    nlinarith [mul_pos hr hs0_pos]
  · exact exists_mem_parabolicSet_of_frame hr hlam1 hz0 hq1_0 (Or.inl hF1_zero)

private lemma exists_parabolic_of_pos_xy_mid {p₀ : ℝ³} {s₀ c r : ℝ} (hr : 0 < r)
    (hs0_pos : 0 < s₀) (hs0_eq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = s₀) (hc_eq : |p₀ 2| = c)
    (hf0 : framePolyF s₀ c r 0 ≠ 0)
    (hlo : framePolyG s₀ c r 1 0 ≤ 0) (hhi : 0 ≤ framePolyG s₀ c r (-1) 0) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hz0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let lam : ℝ := (-(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2) / (4 * r * s₀)
  have hden : 0 < 4 * r * s₀ := by positivity
  have hval_lo : framePolyG s₀ c r 1 0 = -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 - 4 * r * s₀ := by
    unfold framePolyG; norm_num; ring
  have hval_hi : framePolyG s₀ c r (-1) 0 = -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀ := by
    unfold framePolyG; norm_num; ring
  have hlam_lo : -1 ≤ lam := by
    rw [le_div_iff₀ hden]
    linarith [hhi, hval_hi]
  have hlam_hi : lam ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [hlo, hval_lo]
  have hlamIcc : lam ∈ Set.Icc (-1 : ℝ) 1 := ⟨hlam_lo, hlam_hi⟩
  obtain ⟨_, _, hw2_2, _, _, hF, hG⟩ := frameVec_eval (p₀ := p₀) (r := r) hlamIcc hz0
  have hGz : sphereG p₀ r (frameVec p₀ lam 0) = 0 := by
    rw [hG, hs0_eq, hc_eq]
    have hs1 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hs1]
    dsimp [lam]
    field_simp [hden.ne']
    ring
  refine exists_mem_parabolicSet_of_frame hr hlamIcc hz0 ?_ (Or.inr hGz)
  intro hq0
  have hid :=
    sphereG_eq_of_norm_eq_one (frameVec_norm (p₀ := p₀) hlamIcc hz0) (p₀ := p₀) (r := r)
  dsimp only at hid
  rw [hGz, hq0, hw2_2] at hid
  have hFval : sphereF p₀ r (frameVec p₀ lam 0) = framePolyF s₀ c r 0 := by
    rw [hF, hs0_eq, hc_eq]
    unfold framePolyF
    ring
  rw [hFval] at hid
  apply hf0
  linarith

private lemma exists_parabolic_of_pos_xy_gt {p₀ : ℝ³} {s₀ c r : ℝ} (hr : 0 < r)
    (hs0_pos : 0 < s₀) (hc_nonneg : 0 ≤ c)
    (hs0_eq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = s₀) (hc_eq : |p₀ 2| = c)
    (h2s : c ≤ 2 * r + Real.sqrt (s₀ ^ 2 + r ^ 2))
    (hgl_pos : 0 < framePolyG s₀ c r 1 0) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hlam1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hlamm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hglo_eq : framePolyG s₀ c r 1 0 = c ^ 2 + r ^ 2 - (s₀ + 2 * r) ^ 2 := by
    unfold framePolyG; norm_num; ring
  have hc2_lb : s₀ ^ 2 + 4 * r * s₀ + 3 * r ^ 2 < c ^ 2 := by linarith
  have hcr : r < c := by
    have : r ^ 2 < c ^ 2 := by nlinarith [sq_pos_of_ne_zero hr.ne', mul_pos hr hs0_pos]
    nlinarith [hc_nonneg, hr]
  have hcsqrt2 : s₀ + Real.sqrt 2 * r < c := by
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hlt : 2 * Real.sqrt 2 < 4 := by
      have hsq : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hsq_lt : (s₀ + Real.sqrt 2 * r) ^ 2 < c ^ 2 := by
      have hmid : (s₀ + Real.sqrt 2 * r) ^ 2 =
          s₀ ^ 2 + 2 * Real.sqrt 2 * r * s₀ + 2 * r ^ 2 := by
        linear_combination r ^ 2 * h2sq
      nlinarith [mul_pos hr hs0_pos, sq_pos_of_ne_zero hr.ne']
    nlinarith [hc_nonneg, Real.sqrt_nonneg 2]
  have hgm1_eq : framePolyG s₀ c r 1 (-1) = (c - 2 * r) ^ 2 - (s₀ ^ 2 + r ^ 2) := by
    unfold framePolyG; norm_num; ring
  have hgm1_le : framePolyG s₀ c r 1 (-1) ≤ 0 := by
    rw [hgm1_eq]
    by_cases hc2r : 2 * r ≤ c
    · have hsq : (c - 2 * r) ^ 2 ≤ Real.sqrt (s₀ ^ 2 + r ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hc2r) (by linarith) 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    · have hc_lt : c < 2 * r := lt_of_not_ge hc2r
      have hdiff_neg : (c - 2 * r) ^ 2 - r ^ 2 < 0 := by
        nlinarith [show (c - 2 * r) ^ 2 - r ^ 2 = (c - 3 * r) * (c - r) by ring,
          mul_neg_of_neg_of_pos (by linarith : c - 3 * r < 0) (by linarith : 0 < c - r)]
      nlinarith [sq_pos_of_ne_zero hs0_pos.ne']
  by_cases hgm1_zero : framePolyG s₀ c r 1 (-1) = 0
  · have hzm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    obtain ⟨_, _, _, _, hq, _, hG⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam1 hzm1
    refine exists_mem_parabolicSet_of_frame hr hlam1 hzm1 ?_
      (Or.inr (by rw [hG, hs0_eq, hc_eq]; exact hgm1_zero))
    have hc2r : 2 * r ≤ c := by
      by_contra hc_lt
      push Not at hc_lt
      have hdiff_neg : (c - 2 * r) ^ 2 - r ^ 2 < 0 := by
        nlinarith [show (c - 2 * r) ^ 2 - r ^ 2 = (c - 3 * r) * (c - r) by ring,
          mul_neg_of_neg_of_pos (by linarith : c - 3 * r < 0) (by linarith : 0 < c - r)]
      rw [hgm1_eq] at hgm1_zero
      nlinarith [sq_pos_of_ne_zero hs0_pos.ne']
    have hsq_eq : (c - 2 * r) ^ 2 = s₀ ^ 2 + r ^ 2 := by
      rw [hgm1_eq] at hgm1_zero
      linarith
    have hcmr_gt : s₀ ^ 2 < (c - r) ^ 2 := by
      have h1 : (c - r) ^ 2 = (c - 2 * r) ^ 2 + 2 * r * (c - 2 * r) + r ^ 2 := by ring
      nlinarith [sq_pos_of_ne_zero hr.ne', mul_nonneg hr.le (sub_nonneg.mpr hc2r)]
    rw [hq, hs0_eq, hc_eq]
    have hq_val : s₀ ^ 2 - c ^ 2 + 2 * r * (1 * s₀ * Real.sqrt (1 - (-1) ^ 2) - c * -1) +
        r ^ 2 * (1 - 2 * (-1) ^ 2) = s₀ ^ 2 - (c - r) ^ 2 := by
      have h0 : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
      rw [h0]; ring
    rw [hq_val]
    linarith
  · have hgm1_lt : framePolyG s₀ c r 1 (-1) < 0 := lt_of_le_of_ne hgm1_le hgm1_zero
    have hivt : (0 : ℝ) ∈ Set.Icc (framePolyG s₀ c r 1 (-1)) (framePolyG s₀ c r 1 0) :=
      ⟨hgm1_lt.le, hgl_pos.le⟩
    obtain ⟨z, hz, hzG⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
      (continuous_framePolyG s₀ c r 1).continuousOn hivt
    have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
    have hzne1 : z ≠ -1 := fun heq ↦ by rw [heq] at hzG; exact hgm1_zero hzG
    have hzne0 : z ≠ 0 := fun heq ↦ by rw [heq] at hzG; exact hgl_pos.ne' hzG
    have hz_open : 0 < 1 - z ^ 2 := by
      have hzlt1 : -1 < z := lt_of_le_of_ne hz.1 hzne1.symm
      have hzlt0 : z < 0 := lt_of_le_of_ne hz.2 hzne0
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr hz_open
    obtain ⟨_, _, hw2_2, _, hq1, hF1, hG1⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam1 hzIcc
    have hG1z : sphereG p₀ r (frameVec p₀ 1 z) = 0 := by
      rw [hG1, hs0_eq, hc_eq]; exact hzG
    by_cases hq1_0 : minkowskiInner (p₀ + r • frameVec p₀ 1 z)
        (p₀ + r • frameVec p₀ 1 z) = 0
    · have hid :=
        sphereG_eq_of_norm_eq_one (frameVec_norm (p₀ := p₀) hlam1 hzIcc) (p₀ := p₀) (r := r)
      dsimp only at hid
      rw [hG1z, hq1_0, hw2_2] at hid
      simp only [mul_zero, zero_mul, zero_add] at hid
      rcases mul_eq_zero.mp hid.symm with h2z | hFz
      · have hz_sq : z ^ 2 = 1 / 2 := by linarith
        have hz_val : z = -(Real.sqrt (1 / 2)) := by
          have h1' : (-z) ^ 2 = (Real.sqrt (1 / 2)) ^ 2 := by
            rw [neg_sq, hz_sq, Real.sq_sqrt (by norm_num)]
          have hneg : -z = Real.sqrt (1 / 2) :=
            (sq_eq_sq₀ (by linarith [hz.2]) (Real.sqrt_nonneg _)).mp h1'
          linarith
        have hsz : Real.sqrt (1 - z ^ 2) = -z := by
          rw [hz_sq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hz_val, neg_neg]
        rw [hq1, hs0_eq, hc_eq, hsz] at hq1_0
        have hq_simp : s₀ ^ 2 - c ^ 2 + 2 * r * (1 * s₀ * -z - c * z) +
            r ^ 2 * (1 - 2 * z ^ 2) =
            -(s₀ + c) * (c - s₀ - Real.sqrt 2 * r) := by
          have h1' : 2 * r * (1 * s₀ * -z - c * z) = r * (s₀ + c) * (-2 * z) := by ring
          have h2' : -2 * z = Real.sqrt 2 := by
            have hsq : (-2 * z) ^ 2 = (Real.sqrt 2) ^ 2 := by
              rw [Real.sq_sqrt (by norm_num)]
              linear_combination 4 * hz_sq
            exact (sq_eq_sq₀ (by linarith [hz.2]) (Real.sqrt_nonneg 2)).mp hsq
          rw [h1', h2', hz_sq]
          ring
        rw [hq_simp] at hq1_0
        exact absurd hq1_0 (mul_ne_zero (by linarith) (by linarith))
      · obtain ⟨_, _, _, _, hqm1, hFm1, _⟩ :=
          frameVec_eval (p₀ := p₀) (r := r) hlamm1 hzIcc
        have hFm1z : sphereF p₀ r (frameVec p₀ (-1) z) = 0 := by
          rw [hFm1, ← hF1]; exact hFz
        refine exists_mem_parabolicSet_of_frame hr hlamm1 hzIcc ?_ (Or.inl hFm1z)
        rw [hqm1, hs0_eq]
        rw [hq1, hs0_eq] at hq1_0
        have hdiff : 0 < 4 * r * s₀ * Real.sqrt (1 - z ^ 2) := by positivity
        linarith
    · exact exists_mem_parabolicSet_of_frame hr hlam1 hzIcc hq1_0 (Or.inr hG1z)

private lemma exists_parabolic_of_pos_xy_lt {p₀ : ℝ³} {s₀ c r : ℝ} (hr : 0 < r)
    (hs0_pos : 0 < s₀) (hc_nonneg : 0 ≤ c)
    (hs0_eq : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = s₀) (hc_eq : |p₀ 2| = c)
    (h1c : s₀ ≤ 2 * r + Real.sqrt (c ^ 2 + r ^ 2))
    (hgh_neg : framePolyG s₀ c r (-1) 0 < 0) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  have hlam1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hlamm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hghi_eq : framePolyG s₀ c r (-1) 0 = c ^ 2 + r ^ 2 - (s₀ - 2 * r) ^ 2 := by
    unfold framePolyG; norm_num; ring
  have hlt_sq : c ^ 2 + r ^ 2 < (s₀ - 2 * r) ^ 2 := by linarith
  have hs0_lt2r : s₀ < 2 * r := by
    by_contra hs0_ge
    push Not at hs0_ge
    have hsq : Real.sqrt (c ^ 2 + r ^ 2) ^ 2 < (s₀ - 2 * r) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact hlt_sq
    have h1' : Real.sqrt (c ^ 2 + r ^ 2) < s₀ - 2 * r := by
      nlinarith [Real.sqrt_nonneg (c ^ 2 + r ^ 2)]
    linarith
  have hs0_lt_r : s₀ < r := by
    have hsq : Real.sqrt (c ^ 2 + r ^ 2) ^ 2 < (2 * r - s₀) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    have h1' : r ≤ Real.sqrt (c ^ 2 + r ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hr.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    have h2' : Real.sqrt (c ^ 2 + r ^ 2) < 2 * r - s₀ := by
      nlinarith [Real.sqrt_nonneg (c ^ 2 + r ^ 2)]
    linarith
  have hg1_pos : 0 < framePolyG s₀ c r (-1) 1 := by
    have hval : framePolyG s₀ c r (-1) 1 = (c + 2 * r) ^ 2 - (s₀ ^ 2 + r ^ 2) := by
      unfold framePolyG; norm_num; ring
    rw [hval]
    nlinarith [sq_pos_of_ne_zero hr.ne', hc_nonneg, hs0_pos, hs0_lt_r]
  have hivt : (0 : ℝ) ∈ Set.Icc (framePolyG s₀ c r (-1) 0) (framePolyG s₀ c r (-1) 1) :=
    ⟨hgh_neg.le, hg1_pos.le⟩
  obtain ⟨z, hz, hzG⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuous_framePolyG s₀ c r (-1)).continuousOn hivt
  have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hz.1, hz.2⟩
  have hzne0 : z ≠ 0 := fun heq ↦ by rw [heq] at hzG; exact hgh_neg.ne hzG
  have hzne1 : z ≠ 1 := fun heq ↦ by rw [heq] at hzG; exact hg1_pos.ne' hzG
  have hz_open : 0 < 1 - z ^ 2 := by
    have hzgt0 : 0 < z := lt_of_le_of_ne hz.1 hzne0.symm
    have hzlt1 : z < 1 := lt_of_le_of_ne hz.2 hzne1
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr hz_open
  obtain ⟨_, _, hw2_2, _, hqm1, hFm1, hGm1⟩ :=
    frameVec_eval (p₀ := p₀) (r := r) hlamm1 hzIcc
  have hGm1z : sphereG p₀ r (frameVec p₀ (-1) z) = 0 := by
    rw [hGm1, hs0_eq, hc_eq]; exact hzG
  by_cases hqm1_0 : minkowskiInner (p₀ + r • frameVec p₀ (-1) z)
      (p₀ + r • frameVec p₀ (-1) z) = 0
  · have hid :=
      sphereG_eq_of_norm_eq_one (frameVec_norm (p₀ := p₀) hlamm1 hzIcc) (p₀ := p₀) (r := r)
    dsimp only at hid
    rw [hGm1z, hqm1_0, hw2_2] at hid
    simp only [mul_zero, zero_mul, zero_add] at hid
    rcases mul_eq_zero.mp hid.symm with h2z | hFz
    · have hz_sq : z ^ 2 = 1 / 2 := by linarith
      have hsz : Real.sqrt (1 - z ^ 2) = z := by
        rw [show 1 - z ^ 2 = z ^ 2 by linarith, Real.sqrt_sq hz.1]
      have h2z_eq : 2 * z = Real.sqrt 2 := by
        have hsq : (2 * z) ^ 2 = (Real.sqrt 2) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]
          linear_combination 4 * hz_sq
        exact (sq_eq_sq₀ (by linarith [hz.1]) (Real.sqrt_nonneg 2)).mp hsq
      rw [hqm1, hs0_eq, hc_eq, hsz] at hqm1_0
      have hq_simp : s₀ ^ 2 - c ^ 2 + 2 * r * (-1 * s₀ * z - c * z) +
          r ^ 2 * (1 - 2 * z ^ 2) =
          -(s₀ + c) * (c + Real.sqrt 2 * r - s₀) := by
        have h1' : 2 * r * (-1 * s₀ * z - c * z) = -r * (s₀ + c) * (2 * z) := by ring
        rw [h1', h2z_eq, hz_sq]
        ring
      rw [hq_simp] at hqm1_0
      have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hr_lt : r < Real.sqrt 2 * r := by
        simpa [one_mul] using mul_lt_mul_of_pos_right hsqrt2_gt1 hr
      exact absurd hqm1_0 (mul_ne_zero (by linarith) (by linarith))
    · obtain ⟨_, _, _, _, hq1, hF1, _⟩ := frameVec_eval (p₀ := p₀) (r := r) hlam1 hzIcc
      have hF1z : sphereF p₀ r (frameVec p₀ 1 z) = 0 := by rw [hF1, ← hFm1]; exact hFz
      refine exists_mem_parabolicSet_of_frame hr hlam1 hzIcc ?_ (Or.inl hF1z)
      rw [hq1, hs0_eq]
      rw [hqm1, hs0_eq] at hqm1_0
      have hdiff : 0 < 4 * r * s₀ * Real.sqrt (1 - z ^ 2) := by positivity
      linarith
  · exact exists_mem_parabolicSet_of_frame hr hlamm1 hzIcc hqm1_0 (Or.inr hGm1z)

private lemma exists_parabolic_of_pos_xy {p₀ : ℝ³} {r : ℝ} (hr : 0 < r)
    (hs0_pos : 0 < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2))
    (h1 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) ≤ 2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2))
    (h2 : |p₀ 2| ≤ 2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2)) :
    (parabolicSet (invertedSphere p₀ r)).Nonempty := by
  let s₀ : ℝ := Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2)
  let c : ℝ := |p₀ 2|
  have hs0_sq : s₀ ^ 2 = p₀ 0 ^ 2 + p₀ 1 ^ 2 := Real.sq_sqrt (by positivity)
  have h1c : s₀ ≤ 2 * r + Real.sqrt (c ^ 2 + r ^ 2) := by rwa [sq_abs]
  have h2s : c ≤ 2 * r + Real.sqrt (s₀ ^ 2 + r ^ 2) := by rwa [← hs0_sq] at h2
  by_cases hf0 : framePolyF s₀ c r 0 = 0
  · exact exists_parabolic_of_pos_xy_f0 hr hs0_pos rfl rfl hf0
  · by_cases hmid : framePolyG s₀ c r 1 0 ≤ 0 ∧ 0 ≤ framePolyG s₀ c r (-1) 0
    · exact exists_parabolic_of_pos_xy_mid hr hs0_pos rfl rfl hf0 hmid.1 hmid.2
    · have hgap : framePolyG s₀ c r 1 0 < framePolyG s₀ c r (-1) 0 := by
        have h1' : framePolyG s₀ c r 1 0 = -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 - 4 * r * s₀ := by
          unfold framePolyG; norm_num; ring
        have h2' : framePolyG s₀ c r (-1) 0 = -(s₀ ^ 2) + c ^ 2 - 3 * r ^ 2 + 4 * r * s₀ := by
          unfold framePolyG; norm_num; ring
        linarith [mul_pos hr hs0_pos]
      have hcases : 0 < framePolyG s₀ c r 1 0 ∨ framePolyG s₀ c r (-1) 0 < 0 := by
        by_contra hnot
        push Not at hnot
        exact hmid ⟨hnot.1, hnot.2⟩
      rcases hcases with hgl_pos | hgh_neg
      · exact exists_parabolic_of_pos_xy_gt hr hs0_pos (abs_nonneg _) rfl rfl h2s hgl_pos
      · exact exists_parabolic_of_pos_xy_lt hr hs0_pos (abs_nonneg _) rfl rfl h1c hgh_neg

end ConverseAnalysis

/-- **Theorem `\ref{teo:inv_cp}` (repaired with `p₀ ≠ 0`)**: For any center `p₀ ≠ 0` and radius
`r > 0`, the parabolic set of the inverted sphere `invertedSphere p₀ r` is empty if and only if
`2 * r + √(p₀ 2 ^ 2 + r ^ 2) < √(p₀ 0 ^ 2 + p₀ 1 ^ 2)` or
`2 * r + √(p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|`. -/
theorem parabolicSet_invertedSphere_empty_iff {p₀ : ℝ³} (hp₀ : p₀ ≠ 0) {r : ℝ} (hr : 0 < r) :
    parabolicSet (invertedSphere p₀ r) = ∅ ↔
      2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) ∨
      2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2| := by
  constructor
  · intro hemp
    by_contra hnot
    push Not at hnot
    have hne : (parabolicSet (invertedSphere p₀ r)).Nonempty := by
      by_cases hs0 : Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) = 0
      · have hs0_sq : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 := by
          have := Real.sq_sqrt (show 0 ≤ p₀ 0 ^ 2 + p₀ 1 ^ 2 by positivity)
          rw [hs0, zero_pow two_ne_zero] at this
          exact this.symm
        have hp00 : p₀ 0 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
        have hp01 : p₀ 1 = 0 := by nlinarith [sq_nonneg (p₀ 0), sq_nonneg (p₀ 1)]
        have hp02 : p₀ 2 ≠ 0 := fun h2 ↦ hp₀ (by ext i; fin_cases i <;> simp [hp00, hp01, h2])
        exact exists_parabolic_of_origin_xy hr hs0 (abs_pos.mpr hp02) hnot.2
      · have hs0_pos : 0 < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        exact exists_parabolic_of_pos_xy hr hs0_pos hnot.1 hnot.2
    rw [hemp] at hne
    exact Set.not_nonempty_empty hne
  · intro hcond
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨hqLC, hpS⟩ := mem_invertedSphere_iff.mp hq.1
    set p := mobiusInv q
    have hpLC : p ∉ lightCone := mobiusInv_mem_compl_lightCone hqLC
    have hqp : mobiusInv p = q := mobiusInv_mobiusInv hqLC
    let w : ℝ³ := r⁻¹ • (p - p₀)
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm,
        mem_euclidSphere_iff.mp hpS, inv_mul_cancel₀ hr.ne']
    have hp_eq : p₀ + r • w = p := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hpar := (mem_parabolicSet_invertedSphere_iff hr hw (hp_eq.symm ▸ hpLC)).mp
      (by rwa [hp_eq, hqp])
    rcases hcond with hrad | hc
    · rcases hpar with hf | hg
      · exact (sphereF_lt_zero_of_rad_gt hr hw hrad).ne hf
      · exact (sphereG_lt_zero_of_rad_gt hr hw hrad).ne hg
    · rcases hpar with hf | hg
      · exact (sphereF_pos_of_abs_c_gt hr hw hc).ne' hf
      · exact (sphereG_pos_of_abs_c_gt hr hw hc).ne' hg

end Papers.arxiv_2211_10323

