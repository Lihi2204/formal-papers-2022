module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky
public import PaperLib.Analysis.Prestarlike.Basic
public import Papers.arxiv_2212_06771.Defs
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.UnivalentFunctions.SchlichtCoefficients
import Papers.arxiv_2212_06771.ClassSLebedev

/-!
# Second Hankel Determinant Bounds for the General Class $\mathcal{S}$

This module formalizes Theorem 3 (parts (a) and (b)) of Section 3 of `arXiv:2212.06771v1` on the
second-order Hankel determinant $H_2(3)(f) = a_3 a_5 - a_4^2$ for normalized univalent functions
$f \in \mathcal{S}$ (`Complex.IsSchlicht`):

* `Papers.arxiv_2212_06771.thm_3a_norm_secondHankelDet_three_le`,
  `Papers.arxiv_2212_06771.thm3aBound_bounds`, and
  `Papers.arxiv_2212_06771.thm_3a_norm_secondHankelDet_three_le_approx`: Theorem 3(a), proving
  $\|H_2(3)(f)\| \le 4 / \sqrt{21} + 2 / \sqrt{3} \in (2.02757, 2.02758)$ when $a_2 = 0$,
  strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le_corrected`,
  `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le`, and
  `Papers.arxiv_2212_06771.thm_3b_norm_secondHankelDet_three_le_approx`: Theorem 3(b), proving
  $\|H_2(3)(f)\| \le 4.81$ and hence $\|H_2(3)(f)\| \le 4.8986977 \le 4.8986978$ for every
  $f \in \mathcal{S}$, using `Complex.IsSchlicht.norm_taylorCoeffZero_three_le` (from de Branges'
  theorem) for $\|a_3\| \le 3$.
* `Papers.arxiv_2212_06771.oddKoebeFun_isSchlicht_a2_zero`: standing-hypothesis joint
  non-vacuity witness showing that `oddKoebeFun` belongs to $\mathcal{S}$ and satisfies
  $a_2 = 0$, strictly under standard Lean axioms.

## Source correspondence

Compiled source `main.tex` (`arXiv:2212.06771v1`):

* Section 3, Theorem 3(a):
  `thm_3a_norm_secondHankelDet_three_le`, `thm3aBound_bounds`,
  `thm_3a_norm_secondHankelDet_three_le_approx`, `oddKoebeFun_isSchlicht_a2_zero`.
* Section 3, Theorem 3(b):
  `thm_3b_norm_secondHankelDet_three_le_corrected`, `thm_3b_norm_secondHankelDet_three_le`,
  `thm_3b_norm_secondHankelDet_three_le_approx`.

## Formalization notes

* At `main.tex:437`, the proof of Theorem 3(b) discusses the case $a_2 \ne 0$, though the estimate
  holds unconditionally for all $f \in \mathcal{S}$ (including $a_2 = 0$), and writes
  $|c_1 + a_2^2| = |a_3| \le 3$ (reusing the class $\mathcal{U}$ notation $c_1 + a_2^2$ in place
  of $2\omega_{13} + 3\omega_{11}^2 = a_3$).
* At `main.tex:473, 475`, the intermediate termwise inequalities print
  $3 x^2 y^2 \le \frac{3}{15}(1 - x^2)^2$ and $4 z^2 \le \frac{4}{5}(1 - x^2)^2$, whereas the
  sharp bounds from $3 y^2 + 5 z^2 \le 1 - x^2$ are $3 x^2 y^2 \le x^2(1 - x^2)$ and
  $4 z^2 \le \frac{4}{5}(1 - x^2)$, and at `main.tex:478` the numerical maximum of $h_*$ on
  $[0, 1]$ is quoted as $4.8986977\ldots$ (formalized counterexamples for these intermediate
  inequalities are proved separately in this package). Applying AM-GM to $12 x y z$ via
  $2\sqrt{15}\,yz \le 3y^2 + 5z^2 \le 1 - x^2$ together with the sharp termwise bounds yields
  $\|H_2(3)(f)\| \le 93/20 = 4.65 \le 4.81 \le 4.8986977 \le 4.8986978$ unconditionally across
  all $f \in \mathcal{S}$.
-/

public section

namespace Papers.arxiv_2212_06771

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  have habs : |a| ≤ |b| := sq_le_sq.mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at habs

private lemma div_sqrt_lt_of_sq_lt {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (h : a ^ 2 < b * q ^ 2) : a / Real.sqrt b < q := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [div_lt_iff₀ hsb]
  have hsq : a ^ 2 < (q * Real.sqrt b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
    linarith
  have habs : |a| < |q * Real.sqrt b| := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hq.le hsb.le)] at habs

private lemma lt_div_sqrt_of_sq_lt {a b q : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (ha : 0 ≤ a)
    (h : b * q ^ 2 < a ^ 2) : q < a / Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [lt_div_iff₀ hsb]
  have hsq : (q * Real.sqrt b) ^ 2 < a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
    linarith
  have habs : |q * Real.sqrt b| < |a| := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg (mul_nonneg hq hsb.le), abs_of_nonneg ha] at habs

private lemma le_div_sqrt_of_sq_le {a b q : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (ha : 0 ≤ a)
    (h : b * q ^ 2 ≤ a ^ 2) : q ≤ a / Real.sqrt b := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [le_div_iff₀ hsb]
  have hsq : (q * Real.sqrt b) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le]
    linarith
  exact le_of_sq_le_sq_nonneg (mul_nonneg hq hsb.le) ha hsq

/-! ### Theorem 3(a): upper bound on $\|H_2(3)(f)\|$ for $f \in \mathcal{S}$ with $a_2 = 0$ -/

/-- **Theorem 3(a)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$\|H_2(3)(f)\| \le 4 / \sqrt{21} + 2 / \sqrt{3}$. Proved under standard Lean axioms. -/
theorem thm_3a_norm_secondHankelDet_three_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) :
    ‖secondHankelDet f 3‖ ≤ 4 / Real.sqrt 21 + 2 / Real.sqrt 3 := by
  let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
  have hω11 : ω 1 1 = 0 := by
    have ha := lebedev_a2_eq hf
    rw [ha2] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (by norm_num)
  have hdet : secondHankelDet f 3 = 4 * ω 1 3 * ω 1 7 + 6 * ω 1 3 ^ 3 - 4 * ω 1 5 ^ 2 := by
    have h := secondHankelDet_three_eq_of_isSchlicht hf
    dsimp only at h
    change secondHankelDet f 3 =
      2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6 - 4 * ω 1 5 ^ 2 at h
    rw [h, hω11]
    ring
  set y : ℝ := ‖ω 1 3‖
  set z : ℝ := ‖ω 1 5‖
  set w : ℝ := ‖ω 1 7‖
  have hy0 : 0 ≤ y := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  have hsum : 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 ≤ 1 := by
    have h := odd_grunsky_sum_four_le_one hf
    change ‖ω 1 1‖ ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 ≤ 1 at h
    rw [hω11, norm_zero, zero_pow two_ne_zero, zero_add] at h
    exact h
  have hy_le : y ≤ 1 / Real.sqrt 3 :=
    le_div_sqrt_of_sq_le hy0 (by norm_num) (by norm_num)
      (by nlinarith [sq_nonneg z, sq_nonneg w])
  have hw_le : w ≤ 1 / Real.sqrt 7 :=
    le_div_sqrt_of_sq_le hw0 (by norm_num) (by norm_num)
      (by nlinarith [sq_nonneg y, sq_nonneg z])
  have hz_sq : 4 * z ^ 2 ≤ (4 / 5 : ℝ) * (1 - 3 * y ^ 2) := by
    nlinarith [sq_nonneg w]
  have htri : ‖secondHankelDet f 3‖ ≤ 4 * y * w + 6 * y ^ 3 + 4 * z ^ 2 := by
    rw [hdet]
    have h1 : ‖4 * ω 1 3 * ω 1 7 + 6 * ω 1 3 ^ 3 - 4 * ω 1 5 ^ 2‖ ≤
        ‖4 * ω 1 3 * ω 1 7 + 6 * ω 1 3 ^ 3‖ + ‖4 * ω 1 5 ^ 2‖ := norm_sub_le _ _
    have h2 : ‖4 * ω 1 3 * ω 1 7 + 6 * ω 1 3 ^ 3‖ ≤
        ‖4 * ω 1 3 * ω 1 7‖ + ‖6 * ω 1 3 ^ 3‖ := norm_add_le _ _
    have hn1 : ‖4 * ω 1 3 * ω 1 7‖ = 4 * y * w := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hn2 : ‖6 * ω 1 3 ^ 3‖ = 6 * y ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have hn3 : ‖4 * ω 1 5 ^ 2‖ = 4 * z ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    linarith
  have hpoly_y : ‖secondHankelDet f 3‖ ≤
      4 / 5 + (4 / Real.sqrt 7) * y - (12 / 5) * y ^ 2 + 6 * y ^ 3 := by
    have h4yw : 4 * y * w ≤ (4 / Real.sqrt 7) * y := by
      have hm : 4 * y * w ≤ 4 * y * (1 / Real.sqrt 7) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)
      linarith [show 4 * y * (1 / Real.sqrt 7) = (4 / Real.sqrt 7) * y by ring]
    linarith
  let y₁ : ℝ := 1 / Real.sqrt 3
  have hsqrt7_gt : (3 / 2 : ℝ) < 4 / Real.sqrt 7 :=
    lt_div_sqrt_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hquad_pos : 0 ≤ 4 / Real.sqrt 7 - (12 / 5) * (y₁ + y) +
      6 * (y₁ ^ 2 + y₁ * y + y ^ 2) := by
    have hid : 4 / Real.sqrt 7 - (12 / 5) * (y₁ + y) + 6 * (y₁ ^ 2 + y₁ * y + y ^ 2) =
        (9 / 2) * (y₁ + y - 4 / 15) ^ 2 + (3 / 2) * (y₁ - y) ^ 2 +
          (4 / Real.sqrt 7 - 8 / 25) := by ring
    rw [hid]
    have hsq1 : 0 ≤ (9 / 2 : ℝ) * (y₁ + y - 4 / 15) ^ 2 := by positivity
    have hsq2 : 0 ≤ (3 / 2 : ℝ) * (y₁ - y) ^ 2 := by positivity
    linarith
  have hmono : 4 / 5 + (4 / Real.sqrt 7) * y - (12 / 5) * y ^ 2 + 6 * y ^ 3 ≤
      4 / 5 + (4 / Real.sqrt 7) * y₁ - (12 / 5) * y₁ ^ 2 + 6 * y₁ ^ 3 := by
    have hid : (4 / 5 + (4 / Real.sqrt 7) * y₁ - (12 / 5) * y₁ ^ 2 + 6 * y₁ ^ 3) -
        (4 / 5 + (4 / Real.sqrt 7) * y - (12 / 5) * y ^ 2 + 6 * y ^ 3) =
        (y₁ - y) * (4 / Real.sqrt 7 - (12 / 5) * (y₁ + y) +
          6 * (y₁ ^ 2 + y₁ * y + y ^ 2)) := by ring
    have hprod : 0 ≤ (y₁ - y) * (4 / Real.sqrt 7 - (12 / 5) * (y₁ + y) +
        6 * (y₁ ^ 2 + y₁ * y + y ^ 2)) := mul_nonneg (sub_nonneg.mpr hy_le) hquad_pos
    linarith
  have hy1_sq : y₁ ^ 2 = 1 / 3 := by
    dsimp [y₁]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hy1_cube : y₁ ^ 3 = (1 / 3 : ℝ) * (1 / Real.sqrt 3) := by
    calc
      y₁ ^ 3 = y₁ ^ 2 * y₁ := by ring
      _ = (1 / 3 : ℝ) * (1 / Real.sqrt 3) := by rw [hy1_sq]
  have hmul_sqrt : (4 / Real.sqrt 7) * y₁ = 4 / Real.sqrt 21 := by
    dsimp [y₁]
    rw [div_mul_div_comm, mul_one, ← Real.sqrt_mul (by norm_num) 3]
    norm_num
  have heval : 4 / 5 + (4 / Real.sqrt 7) * y₁ - (12 / 5) * y₁ ^ 2 + 6 * y₁ ^ 3 =
      4 / Real.sqrt 21 + 2 / Real.sqrt 3 := by
    rw [hmul_sqrt, hy1_cube, hy1_sq]
    ring
  linarith

/-- Numerical enclosure $2.02757 < 4 / \sqrt{21} + 2 / \sqrt{3} < 2.02758$ for the bound in
Theorem 3(a). -/
theorem thm3aBound_bounds :
    (2.02757 : ℝ) < 4 / Real.sqrt 21 + 2 / Real.sqrt 3 ∧
      4 / Real.sqrt 21 + 2 / Real.sqrt 3 < 2.02758 := by
  have h1_lo : (0.872871 : ℝ) < 4 / Real.sqrt 21 :=
    lt_div_sqrt_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1_hi : 4 / Real.sqrt 21 < (0.872872 : ℝ) :=
    div_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_lo : (1.154700 : ℝ) < 2 / Real.sqrt 3 :=
    lt_div_sqrt_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_hi : 2 / Real.sqrt 3 < (1.154701 : ℝ) :=
    div_sqrt_lt_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Numerical corollary of Theorem 3(a): if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$\|H_2(3)(f)\| \le 2.02758$. Proved under standard Lean axioms. -/
theorem thm_3a_norm_secondHankelDet_three_le_approx {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (ha2 : Complex.taylorCoeffZero f 2 = 0) :
    ‖secondHankelDet f 3‖ ≤ 2.02758 :=
  (thm_3a_norm_secondHankelDet_three_le hf ha2).trans thm3aBound_bounds.2.le

/-! ### Theorem 3(b): general upper bound on $\|H_2(3)(f)\|$ for $f \in \mathcal{S}$ -/

private lemma thm3b_real_bound {x y z w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hw0 : 0 ≤ w) (hsum : x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 ≤ 1) :
    6 * w + 12 * x * y * z + 3 * x ^ 2 * y ^ 2 + 6 * y ^ 3 +
      2 * x ^ 4 * y + 2 * x ^ 3 * z + x ^ 6 + 4 * z ^ 2 ≤ 93 / 20 := by
  have hx2_le : x ^ 2 ≤ 1 := by linarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
  have hx1 : x ≤ 1 := le_of_sq_le_sq_nonneg hx0 zero_le_one (by simpa using hx2_le)
  have hu0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hx2_le
  let s : ℝ := 1 - x ^ 2 / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hus : 1 - x ^ 2 ≤ s ^ 2 := by
    have hid : s ^ 2 - (1 - x ^ 2) = x ^ 4 / 4 := by dsimp [s]; ring
    linarith [show (0 : ℝ) ≤ x ^ 4 / 4 by positivity]
  have hy2 : 3 * y ^ 2 ≤ 1 - x ^ 2 := by linarith [sq_nonneg z, sq_nonneg w]
  have hz2 : 5 * z ^ 2 ≤ 1 - x ^ 2 := by linarith [sq_nonneg y, sq_nonneg w]
  have hw2 : 7 * w ^ 2 ≤ 1 - x ^ 2 := by linarith [sq_nonneg y, sq_nonneg z]
  have hb_w : 6 * w ≤ (23 / 10 : ℝ) * s := by
    refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
    have h1 : (6 * w) ^ 2 ≤ (36 / 7 : ℝ) * (1 - x ^ 2) := by
      rw [show (6 * w) ^ 2 = (36 / 7 : ℝ) * (7 * w ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hw2 (by norm_num)
    have h2 : (36 / 7 : ℝ) * (1 - x ^ 2) ≤ (529 / 100 : ℝ) * (1 - x ^ 2) :=
      mul_le_mul_of_nonneg_right (by norm_num) hu0
    have h3 : (529 / 100 : ℝ) * (1 - x ^ 2) ≤ (529 / 100 : ℝ) * s ^ 2 :=
      mul_le_mul_of_nonneg_left hus (by norm_num)
    linarith [show (529 / 100 : ℝ) * s ^ 2 = ((23 / 10 : ℝ) * s) ^ 2 by ring]
  have hb_xyz : 12 * x * y * z ≤ (8 / 5 : ℝ) * x * (1 - x ^ 2) := by
    have h12yz : 12 * y * z ≤ (8 / 5 : ℝ) * (1 - x ^ 2) := by
      refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
      have hyz_sum : 3 * y ^ 2 + 5 * z ^ 2 ≤ 1 - x ^ 2 := by linarith [sq_nonneg w]
      have h4prod : 60 * y ^ 2 * z ^ 2 ≤ (3 * y ^ 2 + 5 * z ^ 2) ^ 2 := by
        have hid : (3 * y ^ 2 + 5 * z ^ 2) ^ 2 - 60 * y ^ 2 * z ^ 2 =
            (3 * y ^ 2 - 5 * z ^ 2) ^ 2 := by ring
        linarith [sq_nonneg (3 * y ^ 2 - 5 * z ^ 2)]
      have hsum_sq : (3 * y ^ 2 + 5 * z ^ 2) ^ 2 ≤ (1 - x ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hyz_sum 2
      have h1 : (12 * y * z) ^ 2 ≤ (12 / 5 : ℝ) * (1 - x ^ 2) ^ 2 := by
        rw [show (12 * y * z) ^ 2 = (12 / 5 : ℝ) * (60 * y ^ 2 * z ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (h4prod.trans hsum_sq) (by norm_num)
      have h2 : (12 / 5 : ℝ) * (1 - x ^ 2) ^ 2 ≤ ((8 / 5 : ℝ) * (1 - x ^ 2)) ^ 2 := by
        rw [show ((8 / 5 : ℝ) * (1 - x ^ 2)) ^ 2 = (64 / 25 : ℝ) * (1 - x ^ 2) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h12yz hx0
    linarith [show x * (12 * y * z) = 12 * x * y * z by ring,
      show x * ((8 / 5 : ℝ) * (1 - x ^ 2)) = (8 / 5 : ℝ) * x * (1 - x ^ 2) by ring]
  have hb_x2y2 : 3 * x ^ 2 * y ^ 2 ≤ x ^ 2 * (1 - x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hy2 (sq_nonneg x)
    linarith [show x ^ 2 * (3 * y ^ 2) = 3 * x ^ 2 * y ^ 2 by ring]
  have hb_y3 : 6 * y ^ 3 ≤ (6 / 5 : ℝ) * (1 - x ^ 2) * s := by
    refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
    have hy6 : 27 * y ^ 6 ≤ (1 - x ^ 2) ^ 3 := by
      rw [show 27 * y ^ 6 = (3 * y ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (by positivity) hy2 3
    have h1 : (6 * y ^ 3) ^ 2 ≤ (4 / 3 : ℝ) * (1 - x ^ 2) ^ 3 := by
      rw [show (6 * y ^ 3) ^ 2 = (4 / 3 : ℝ) * (27 * y ^ 6) by ring]
      exact mul_le_mul_of_nonneg_left hy6 (by norm_num)
    have h2 : (4 / 3 : ℝ) * (1 - x ^ 2) ^ 3 ≤ (36 / 25 : ℝ) * (1 - x ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hu0 3)
    have h3 : (36 / 25 : ℝ) * (1 - x ^ 2) ^ 3 ≤
        ((6 / 5 : ℝ) * (1 - x ^ 2) * s) ^ 2 := by
      rw [show (1 - x ^ 2) ^ 3 = (1 - x ^ 2) ^ 2 * (1 - x ^ 2) by ring,
        show ((6 / 5 : ℝ) * (1 - x ^ 2) * s) ^ 2 = (36 / 25 : ℝ) * ((1 - x ^ 2) ^ 2 * s ^ 2) by
          ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hus (sq_nonneg _)) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hb_x4y : 2 * x ^ 4 * y ≤ (6 / 5 : ℝ) * x ^ 4 * s := by
    have h2y : 2 * y ≤ (6 / 5 : ℝ) * s := by
      refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
      have h1 : (2 * y) ^ 2 ≤ (4 / 3 : ℝ) * (1 - x ^ 2) := by
        rw [show (2 * y) ^ 2 = (4 / 3 : ℝ) * (3 * y ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hy2 (by norm_num)
      have h2 : (4 / 3 : ℝ) * (1 - x ^ 2) ≤ (36 / 25 : ℝ) * (1 - x ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hu0
      have h3 : (36 / 25 : ℝ) * (1 - x ^ 2) ≤ ((6 / 5 : ℝ) * s) ^ 2 := by
        rw [show ((6 / 5 : ℝ) * s) ^ 2 = (36 / 25 : ℝ) * s ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hus (by norm_num)
      exact h1.trans (h2.trans h3)
    have hmul := mul_le_mul_of_nonneg_left h2y (pow_nonneg hx0 4)
    linarith [show x ^ 4 * (2 * y) = 2 * x ^ 4 * y by ring,
      show x ^ 4 * ((6 / 5 : ℝ) * s) = (6 / 5 : ℝ) * x ^ 4 * s by ring]
  have hb_x3z : 2 * x ^ 3 * z ≤ (9 / 10 : ℝ) * x ^ 3 * s := by
    have h2z : 2 * z ≤ (9 / 10 : ℝ) * s := by
      refine le_of_sq_le_sq_nonneg (by positivity) (by positivity) ?_
      have h1 : (2 * z) ^ 2 ≤ (4 / 5 : ℝ) * (1 - x ^ 2) := by
        rw [show (2 * z) ^ 2 = (4 / 5 : ℝ) * (5 * z ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hz2 (by norm_num)
      have h2 : (4 / 5 : ℝ) * (1 - x ^ 2) ≤ (81 / 100 : ℝ) * (1 - x ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hu0
      have h3 : (81 / 100 : ℝ) * (1 - x ^ 2) ≤ ((9 / 10 : ℝ) * s) ^ 2 := by
        rw [show ((9 / 10 : ℝ) * s) ^ 2 = (81 / 100 : ℝ) * s ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left hus (by norm_num)
      exact h1.trans (h2.trans h3)
    have hmul := mul_le_mul_of_nonneg_left h2z (pow_nonneg hx0 3)
    linarith [show x ^ 3 * (2 * z) = 2 * x ^ 3 * z by ring,
      show x ^ 3 * ((9 / 10 : ℝ) * s) = (9 / 10 : ℝ) * x ^ 3 * s by ring]
  have hb_z2 : 4 * z ^ 2 ≤ (4 / 5 : ℝ) * (1 - x ^ 2) := by
    rw [show 4 * z ^ 2 = (4 / 5 : ℝ) * (5 * z ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hz2 (by norm_num)
  have hpoly :
      6 * w + 12 * x * y * z + 3 * x ^ 2 * y ^ 2 + 6 * y ^ 3 +
        2 * x ^ 4 * y + 2 * x ^ 3 * z + x ^ 6 + 4 * z ^ 2 ≤
      (23 / 10 : ℝ) * s + (8 / 5) * x * (1 - x ^ 2) + x ^ 2 * (1 - x ^ 2) +
        (6 / 5) * (1 - x ^ 2) * s + (6 / 5) * x ^ 4 * s + (9 / 10) * x ^ 3 * s +
        x ^ 6 + (4 / 5) * (1 - x ^ 2) := by
    linarith
  have hrem : (93 / 20 : ℝ) -
      ((23 / 10 : ℝ) * s + (8 / 5) * x * (1 - x ^ 2) + x ^ 2 * (1 - x ^ 2) +
        (6 / 5) * (1 - x ^ 2) * s + (6 / 5) * x ^ 4 * s + (9 / 10) * x ^ 3 * s +
        x ^ 6 + (4 / 5) * (1 - x ^ 2)) =
      (7 / 20) * (1 - x) ^ 6 + (1 / 2) * (1 - x) ^ 5 * x + (27 / 10) * (1 - x) ^ 3 * x ^ 3 +
        (141 / 20) * (1 - x) ^ 2 * x ^ 4 + (121 / 20) * (1 - x) * x ^ 5 +
        (29 / 20) * x ^ 6 := by
    dsimp [s]
    ring
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hrem_nn : 0 ≤ (7 / 20 : ℝ) * (1 - x) ^ 6 + (1 / 2) * (1 - x) ^ 5 * x +
      (27 / 10) * (1 - x) ^ 3 * x ^ 3 + (141 / 20) * (1 - x) ^ 2 * x ^ 4 +
      (121 / 20) * (1 - x) * x ^ 5 + (29 / 20) * x ^ 6 := by positivity
  linarith

/-- **Theorem 3(b)**: for every $f \in \mathcal{S}$,
$\|H_2(3)(f)\| \le 4.81$ (actually $\le 93 / 20 = 4.65$). Uses
`Complex.IsSchlicht.norm_taylorCoeffZero_three_le` to bound $\|a_3\| \le 3$ and
refines the termwise estimates in `main.tex:473-475` via AM-GM on $12 x y z$. -/
theorem thm_3b_norm_secondHankelDet_three_le_corrected {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖secondHankelDet f 3‖ ≤ 4.81 := by
  let ω := Complex.grunskyCoeff (oddSchlichtLift f hf)
  have ha3_le : ‖2 * ω 1 3 + 3 * ω 1 1 ^ 2‖ ≤ 3 := by
    rw [← lebedev_a3_eq hf]
    simpa using PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_le hf 3
  have hdet : secondHankelDet f 3 =
      2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6 - 4 * ω 1 5 ^ 2 :=
    secondHankelDet_three_eq_of_isSchlicht hf
  set x : ℝ := ‖ω 1 1‖
  set y : ℝ := ‖ω 1 3‖
  set z : ℝ := ‖ω 1 5‖
  set w : ℝ := ‖ω 1 7‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  have hsum : x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 ≤ 1 := by
    have h := odd_grunsky_sum_four_le_one hf
    change x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 ≤ 1 at h
    exact h
  have htri : ‖secondHankelDet f 3‖ ≤
      6 * w + 12 * x * y * z + 3 * x ^ 2 * y ^ 2 + 6 * y ^ 3 +
        2 * x ^ 4 * y + 2 * x ^ 3 * z + x ^ 6 + 4 * z ^ 2 := by
    rw [hdet]
    have ht1 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6 - 4 * ω 1 5 ^ 2‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6‖ + ‖4 * ω 1 5 ^ 2‖ := norm_sub_le _ _
    have ht2 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5 - ω 1 1 ^ 6‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5‖ + ‖ω 1 1 ^ 6‖ := norm_sub_le _ _
    have ht3 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3 +
        2 * ω 1 1 ^ 3 * ω 1 5‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3‖ +
        ‖2 * ω 1 1 ^ 3 * ω 1 5‖ := norm_add_le _ _
    have ht4 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3 - 2 * ω 1 1 ^ 4 * ω 1 3‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3‖ + ‖2 * ω 1 1 ^ 4 * ω 1 3‖ := norm_sub_le _ _
    have ht5 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2 + 6 * ω 1 3 ^ 3‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2‖ + ‖6 * ω 1 3 ^ 3‖ := norm_add_le _ _
    have ht6 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5 -
        3 * ω 1 1 ^ 2 * ω 1 3 ^ 2‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5‖ +
        ‖3 * ω 1 1 ^ 2 * ω 1 3 ^ 2‖ := norm_sub_le _ _
    have ht7 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7 - 12 * ω 1 1 * ω 1 3 * ω 1 5‖ ≤
        ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7‖ + ‖12 * ω 1 1 * ω 1 3 * ω 1 5‖ := norm_sub_le _ _
    have hn0 : ‖2 * (2 * ω 1 3 + 3 * ω 1 1 ^ 2) * ω 1 7‖ ≤ 6 * w := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hm := mul_le_mul_of_nonneg_right ha3_le hw0
      linarith
    have hn1 : ‖12 * ω 1 1 * ω 1 3 * ω 1 5‖ = 12 * x * y * z := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hn2 : ‖3 * ω 1 1 ^ 2 * ω 1 3 ^ 2‖ = 3 * x ^ 2 * y ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
    have hn3 : ‖6 * ω 1 3 ^ 3‖ = 6 * y ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have hn4 : ‖2 * ω 1 1 ^ 4 * ω 1 3‖ = 2 * x ^ 4 * y := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have hn5 : ‖2 * ω 1 1 ^ 3 * ω 1 5‖ = 2 * x ^ 3 * z := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have hn6 : ‖ω 1 1 ^ 6‖ = x ^ 6 := norm_pow _ _
    have hn7 : ‖4 * ω 1 5 ^ 2‖ = 4 * z ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
    linarith
  exact (htri.trans (thm3b_real_bound hx0 hy0 hz0 hw0 hsum)).trans (by norm_num)

/-- **Theorem 3(b)**: for every $f \in \mathcal{S}$,
$\|H_2(3)(f)\| \le 4.8986977$. -/
theorem thm_3b_norm_secondHankelDet_three_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖secondHankelDet f 3‖ ≤ 4.8986977 :=
  (thm_3b_norm_secondHankelDet_three_le_corrected hf).trans (by norm_num)

/-- Numerical corollary of Theorem 3(b): for every $f \in \mathcal{S}$,
$\|H_2(3)(f)\| \le 4.8986978$. -/
theorem thm_3b_norm_secondHankelDet_three_le_approx {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖secondHankelDet f 3‖ ≤ 4.8986978 :=
  (thm_3b_norm_secondHankelDet_three_le hf).trans (by norm_num)

/-! ### Joint non-vacuity witness for Theorem 3(a) and Theorem 3(b) -/

/-- Standing-hypothesis joint non-vacuity witness for Theorem 3(a) and Theorem 3(b):
`oddKoebeFun` belongs to $\mathcal{S}$ (`Complex.IsSchlicht`) and satisfies $a_2 = 0$, proved
strictly under standard Lean axioms. -/
theorem oddKoebeFun_isSchlicht_a2_zero :
    Complex.IsSchlicht oddKoebeFun ∧ Complex.taylorCoeffZero oddKoebeFun 2 = 0 :=
  ⟨isClassU_oddKoebeFun.isSchlicht, taylorCoeffZero_oddKoebeFun_even 1⟩

end Papers.arxiv_2212_06771
